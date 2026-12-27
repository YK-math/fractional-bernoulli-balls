module

public import FractionalBernoulli.Series

@[expose] public section

/-!
# The normal limit
-/

open MeasureTheory Filter Topology Set

namespace FractionalBernoulli

variable {s p a b : ℝ}

/-- `∫_{1-ε}^1 t^(b-1) (1-t)^(s-1) dt`, lower and upper bounds. -/
lemma tail_bounds (hs : 0 < s) (hb : 0 < b) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    min 1 ((1 - ε) ^ (b - 1)) * (ε ^ s / s) ≤ ∫ t in Ioo (1 - ε) 1, dens s b t ∧
      ∫ t in Ioo (1 - ε) 1, dens s b t ≤ max 1 ((1 - ε) ^ (b - 1)) * (ε ^ s / s) := by
  have e0 : ∫ t in Ioo (1 - ε) 1, (1 - t) ^ (s - 1) = ε ^ s / s := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (s - 1)) 1, sub_self, sub_sub_cancel,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hs.ne', sub_zero]
  have hsub : Ioo (1 - ε) 1 ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo_left (by linarith)
  have hi := (dens_integrable hs hb).mono_set hsub
  have hi1 : IntegrableOn (fun t : ℝ => (1 - t) ^ (s - 1)) (Ioo (1 - ε) 1) := by
    have := (dens_integrable (b := 1) hs one_pos).mono_set hsub
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioo
    simp [dens]
  have key : ∀ t ∈ Ioo (1 - ε) 1, min 1 ((1 - ε) ^ (b - 1)) ≤ t ^ (b - 1) ∧ t ^ (b - 1) ≤ max 1 ((1 - ε) ^ (b - 1)) := by
    intro t ht
    have t0 : 0 < 1 - ε := by linarith
    have t1 : 0 < t := t0.trans ht.1
    rcases le_total 0 (b - 1) with hb1 | hb1
    · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow t0.le ht.1.le hb1),
        (Real.rpow_le_one t1.le ht.2.le hb1).trans (le_max_left _ _)⟩
    · exact ⟨(min_le_left _ _).trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos t1 ht.2.le hb1),
        (Real.rpow_le_rpow_of_nonpos t0 ht.1.le hb1).trans (le_max_right _ _)⟩
  rw [← e0, ← integral_const_mul, ← integral_const_mul]
  constructor
  · refine setIntegral_mono_on (hi1.const_mul _) hi measurableSet_Ioo fun t ht => ?_
    exact mul_le_mul_of_nonneg_right (key t ht).1 (Real.rpow_nonneg (by linarith [ht.2]) _)
  · refine setIntegral_mono_on hi (hi1.const_mul _) measurableSet_Ioo fun t ht => ?_
    exact mul_le_mul_of_nonneg_right (key t ht).2 (Real.rpow_nonneg (by linarith [ht.2]) _)

/-- `ε(h) = 1 - a²/(a+h)²`. -/
noncomputable def ep (a h : ℝ) : ℝ := 1 - a ^ 2 / (a + h) ^ 2

lemma ep_mem (ha : 0 < a) {h : ℝ} (hh : 0 < h) : 0 < ep a h ∧ ep a h < 1 ∧ ep a h ≤ 2 / a * h := by
  have h1 : 0 < a + h := by linarith
  have h2 : a ^ 2 / (a + h) ^ 2 < 1 := (div_lt_one (by positivity)).2 (by nlinarith)
  refine ⟨by unfold ep; linarith, by unfold ep; have : 0 < a ^ 2 / (a + h) ^ 2 := by positivity
                                     linarith, ?_⟩
  have e : 2 / a * h - ep a h = h ^ 2 * (3 * a + 2 * h) / (a * (a + h) ^ 2) := by
    rw [ep]; field_simp; ring
  have : 0 ≤ h ^ 2 * (3 * a + 2 * h) / (a * (a + h) ^ 2) := by positivity
  linarith

lemma ep_lim (ha : 0 < a) : Tendsto (fun h => ep a h / h) (𝓝[>] 0) (𝓝 (2 / a)) := by
  have c : Tendsto (fun h : ℝ => (2 * a + h) / (a + h) ^ 2) (𝓝 0) (𝓝 ((2 * a + 0) / (a + 0) ^ 2)) := by
    have : ContinuousAt (fun h : ℝ => (2 * a + h) / (a + h) ^ 2) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simp [ha.ne']
    exact this
  have e : (2 * a + 0) / (a + 0) ^ 2 = 2 / a := by field_simp; ring
  rw [e] at c
  refine (c.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have h0 : (0:ℝ) < h := hh
  have h1 : 0 < a + h := by linarith
  rw [ep]; field_simp; ring

lemma ep_lim0 (ha : 0 < a) : Tendsto (ep a) (𝓝[>] 0) (𝓝 0) := by
  have c : ContinuousAt (ep a) 0 := by
    unfold ep
    exact ContinuousAt.sub (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [ha.ne']))
  have : ep a 0 = 0 := by rw [ep, add_zero, div_self (by positivity), sub_self]
  have c2 := c.tendsto
  rw [this] at c2
  exact c2.mono_left nhdsWithin_le_nhds

/-- The limit of one tail. -/
lemma tail_lim (hs : 0 < s) (hb : 0 < b) (ha : 0 < a) :
    Tendsto (fun h => (∫ t in Ioo (a ^ 2 / (a + h) ^ 2) 1, dens s b t) / h ^ s) (𝓝[>] 0) (𝓝 ((2 / a) ^ s / s)) := by
  have l1 : Tendsto (fun h => (1 - ep a h) ^ (b - 1)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun h => 1 - ep a h) (𝓝[>] 0) (𝓝 (1 - 0)) := tendsto_const_nhds.sub (ep_lim0 ha)
    rw [sub_zero] at this
    simpa using this.rpow_const (p := b - 1) (Or.inl one_ne_zero)
  have l2 : Tendsto (fun h => (ep a h / h) ^ s / s) (𝓝[>] 0) (𝓝 ((2 / a) ^ s / s)) :=
    ((ep_lim ha).rpow_const (Or.inr hs.le)).div_const s
  have lo := (tendsto_const_nhds (x := (1:ℝ)).min l1).mul l2
  have up := (tendsto_const_nhds (x := (1:ℝ)).max l1).mul l2
  rw [min_self, one_mul] at lo
  rw [max_self, one_mul] at up
  have e : ∀ h, 0 < h → a ^ 2 / (a + h) ^ 2 = 1 - ep a h := fun h _ => by rw [ep]; ring
  have dv : ∀ h, 0 < h → (ep a h / h) ^ s / s = (ep a h ^ s / s) / h ^ s := fun h hh => by
    rw [Real.div_rpow (ep_mem ha hh).1.le hh.le]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh : 0 < h := hh
    rw [e h hh, dv h hh, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (tail_bounds hs hb (ep_mem ha hh).1 (ep_mem ha hh).2.1).1 (by positivity)
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh : 0 < h := hh
    rw [e h hh, dv h hh, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (tail_bounds hs hb (ep_mem ha hh).1 (ep_mem ha hh).2.1).2 (by positivity)

/-- The weights `ℓ_m`. -/
noncomputable def ell (s p : ℝ) (m : ℕ) : ℝ := 2 ^ s / (s * Bt s (p + m))

/-- The normal coefficient. -/
noncomputable def Psi (s p a : ℝ) : ℝ := ∑' m, HH s p a m * (a ^ (2 * m) * (a ^ (-s) * ell s p m))

lemma normal_lim (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (ha1 : a < 1) :
    Tendsto (fun h => (∑' m, HH s p a m * (((a + h) ^ 2) ^ m *
      ((∫ t in Ioo (a ^ 2 / (a + h) ^ 2) 1, dens s (p + m) t) / Bt s (p + m)))) / h ^ s) (𝓝[>] 0) (𝓝 (Psi s p a)) := by
  obtain ⟨H0, HS, -⟩ := HH_props hs hs1 hp ha ha1
  have pm : ∀ m : ℕ, 0 < p + m := fun m => by positivity
  have a2 : a ^ 2 < 1 := by nlinarith
  obtain ⟨S, hS1, hS2⟩ := exists_between a2
  have S0 : 0 < S := lt_trans (by positivity) hS1
  set M := ∑' m, HH s p a m
  have HM : ∀ m, HH s p a m ≤ M := fun m => HS.le_tsum m fun j _ => H0 j
  have M0 : 0 ≤ M := tsum_nonneg H0
  simp only [← tsum_div_const]
  refine tendsto_tsum_of_dominated_convergence (bound := fun m : ℕ => M * (S ^ m * (2 * ((2 / a) ^ s / s) * (p + m))))
    ?_ ?_ ?_
  · have h1 := summable_geometric_of_lt_one S0.le hS2
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := S) (by rwa [Real.norm_of_nonneg S0.le])
    refine (((h1.mul_left p).add h2).mul_left (M * (2 * ((2 / a) ^ s / s)))).congr fun m => ?_
    simp only [pow_one]; ring
  · intro m
    have l1 := tail_lim (b := p + m) hs (pm m) ha
    have l2 : Tendsto (fun h : ℝ => ((a + h) ^ 2) ^ m) (𝓝[>] 0) (𝓝 (((a + 0) ^ 2) ^ m)) :=
      ((show Continuous fun h : ℝ => ((a + h) ^ 2) ^ m by fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
    have l3 := (l2.mul (l1.div_const (Bt s (p + m)))).const_mul (HH s p a m)
    have e : HH s p a m * (((a + 0) ^ 2) ^ m * ((2 / a) ^ s / s / Bt s (p + m))) =
        HH s p a m * (a ^ (2 * m) * (a ^ (-s) * ell s p m)) := by
      rw [add_zero, ell, Real.div_rpow zero_le_two ha.le, Real.rpow_neg ha.le, pow_mul]
      have := Bt_pos hs hs1 (pm m)
      field_simp
    rw [e] at l3
    refine l3.congr fun h => ?_
    ring
  · have ev1 : ∀ᶠ h in 𝓝[>] (0:ℝ), (a + h) ^ 2 < S := by
      have : Tendsto (fun h : ℝ => (a + h) ^ 2) (𝓝 0) (𝓝 ((a + 0) ^ 2)) := by
        exact (show Continuous fun h : ℝ => (a + h) ^ 2 by fun_prop).tendsto 0
      rw [add_zero] at this
      exact (this.mono_left nhdsWithin_le_nhds).eventually_lt_const hS1
    have ev2 : ∀ᶠ h in 𝓝[>] (0:ℝ), ep a h < 1 / 2 := (ep_lim0 ha).eventually_lt_const (by norm_num)
    filter_upwards [self_mem_nhdsWithin, ev1, ev2] with h hh h1 h2 m
    have hh : 0 < h := hh
    obtain ⟨e0, e1, e2⟩ := ep_mem ha hh
    have hB := Bt_pos hs hs1 (pm m)
    have eq1 : a ^ 2 / (a + h) ^ 2 = 1 - ep a h := by rw [ep]; ring
    have J0 : 0 ≤ ∫ t in Ioo (a ^ 2 / (a + h) ^ 2) 1, dens s (p + m) t :=
      setIntegral_nonneg measurableSet_Ioo fun t ht => dens_nonneg (lt_trans (by positivity) ht.1).le ht.2.le
    have hmax : max 1 ((1 - ep a h) ^ (p + m - 1)) ≤ 2 := by
      refine max_le (by norm_num) ?_
      have k0 : 0 < 1 - ep a h := by linarith
      calc (1 - ep a h) ^ (p + m - 1) ≤ (1 - ep a h) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge k0 (by linarith) (by linarith [pm m])
        _ = (1 - ep a h)⁻¹ := Real.rpow_neg_one _
        _ ≤ 2 := by rw [inv_le_comm₀ k0 (by norm_num)]; linarith
    have J1 : (∫ t in Ioo (a ^ 2 / (a + h) ^ 2) 1, dens s (p + m) t) ≤ 2 * ((2 / a) ^ s / s) * h ^ s := by
      rw [eq1]
      refine (tail_bounds hs (pm m) e0 e1).2.trans ?_
      have : ep a h ^ s ≤ (2 / a) ^ s * h ^ s := by
        rw [← Real.mul_rpow (by positivity) hh.le]; exact Real.rpow_le_rpow e0.le e2 hs.le
      calc _ ≤ 2 * ((2 / a) ^ s * h ^ s / s) := by gcongr
        _ = _ := by ring
    have B1 : 1 / Bt s (p + m) ≤ p + m := by
      rw [one_div_le hB (pm m)]; exact one_div_le_Bt hs hs1 (pm m)
    have hhs : 0 < h ^ s := Real.rpow_pos_of_pos hh s
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (H0 m) (mul_nonneg (by positivity) (div_nonneg J0 hB.le))) hhs.le),
      mul_div_assoc, mul_div_assoc]
    refine mul_le_mul (HM m) ?_ (by positivity) M0
    refine mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) h1.le m) ?_ (by positivity) (by positivity)
    rw [div_le_iff₀ hhs, div_eq_mul_one_div]
    calc _ ≤ (2 * ((2 / a) ^ s / s) * h ^ s) * (p + m) := mul_le_mul J1 B1 (by positivity) (by positivity)
      _ = _ := by ring

end FractionalBernoulli
