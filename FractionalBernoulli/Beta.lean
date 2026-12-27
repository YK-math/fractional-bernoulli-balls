module

public import FractionalBernoulli.Defs

@[expose] public section

/-!
# The stochastic matrix and its generating functions
-/

open MeasureTheory Filter Topology Set

namespace FractionalBernoulli

/-- The Taylor coefficients of `(1-t)^(s-1)`. -/
noncomputable def al (s : ℝ) (k : ℕ) : ℝ := Ring.choose ((1 - s) + k - 1) k

lemma al_zero (s : ℝ) : al s 0 = 1 := by simp [al]

lemma al_nonneg {s : ℝ} (hs : s < 1) (k : ℕ) : 0 ≤ al s k := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 - s) k
  have e : al s k = Ring.multichoose (1 - s) k := by
    rw [al, Ring.choose]; congr 1; ring
  rw [e]
  have h2 : 0 ≤ (ascPochhammer ℕ k).smeval (1 - s) := by
    rw [Polynomial.ascPochhammer_smeval_eq_eval]
    rcases Nat.eq_zero_or_pos k with rfl | _
    · simp
    · exact (ascPochhammer_pos k (1 - s) (by linarith)).le
  rw [← h, nsmul_eq_mul] at h2
  exact nonneg_of_mul_nonneg_right h2 (by positivity)

lemma al_hasSum {s t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    HasSum (fun k => al s k * t ^ k) ((1 - t) ^ (s - 1)) := by
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 - s)).hasSum (y := t)
    (by simpa [enorm_eq_nnnorm, ← NNReal.coe_lt_coe, abs_of_nonneg h0] using h1)
  have e : 1 / (1 - (0 + t)) ^ (1 - s) = (1 - t) ^ (s - 1) := by
    rw [zero_add, one_div, ← Real.rpow_neg (by linarith)]; congr 1; ring
  rw [e] at h
  convert h using 2 with k
  simp [FormalMultilinearSeries.ofScalars_apply_eq, al, smul_eq_mul, mul_comm]

/-- The Beta density. -/
noncomputable def dens (s b t : ℝ) : ℝ := t ^ (b - 1) * (1 - t) ^ (s - 1)

/-- The Beta function. -/
noncomputable def Bt (s b : ℝ) : ℝ := ∫ t in Ioo 0 1, dens s b t

variable {s b : ℝ}

lemma dens_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ dens s b t :=
  mul_nonneg (Real.rpow_nonneg h0 _) (Real.rpow_nonneg (by linarith) _)

lemma dens_integrable (hs : 0 < s) (hb : 0 < b) : IntegrableOn (dens s b) (Ioo 0 1) := by
  have h := Complex.betaIntegral_convergent (u := b) (v := s) (by simpa using hb) (by simpa using hs)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  refine h.norm.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_mul]
  have e1 : ‖(t : ℂ) ^ ((b : ℂ) - 1)‖ = t ^ (b - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1]; simp
  have e2 : ‖(1 - (t : ℂ)) ^ ((s : ℂ) - 1)‖ = (1 - t) ^ (s - 1) := by
    have : (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [ht.2])]; simp
  rw [e1, e2]; rfl

lemma one_div_le_Bt (hs : 0 < s) (hs1 : s < 1) (hb : 0 < b) : 1 / b ≤ Bt s b := by
  have e : ∫ t in Ioo (0:ℝ) 1, t ^ (b - 1) = 1 / b := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith))]
    simp [Real.zero_rpow hb.ne']
  rw [← e]
  have hi : IntegrableOn (fun t : ℝ => t ^ (b - 1)) (Ioo 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  refine setIntegral_mono_on hi (dens_integrable hs hb) measurableSet_Ioo fun t ht => ?_
  refine le_mul_of_one_le_right (Real.rpow_nonneg ht.1.le _) ?_
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith [ht.2]) (by linarith [ht.1]) (by linarith)

lemma Bt_pos (hs : 0 < s) (hs1 : s < 1) (hb : 0 < b) : 0 < Bt s b :=
  lt_of_lt_of_le (by positivity) (one_div_le_Bt hs hs1 hb)

lemma Bt_anti (hs : 0 < s) (hb : 0 < b) {b' : ℝ} (h : b ≤ b') : Bt s b' ≤ Bt s b := by
  refine setIntegral_mono_on (dens_integrable hs (hb.trans_le h)) (dens_integrable hs hb)
    measurableSet_Ioo fun t ht => ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith [ht.2]) _)
  exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith)

/-- `∫₀ˣ t^(b-1) (1-t)^(s-1) dt = Σ α_k x^(b+k)/(b+k)`, up to and including `x = 1`. -/
lemma dens_hasSum (hs : 0 < s) (hs1 : s < 1) (hb : 0 < b) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    HasSum (fun k : ℕ => al s k * (x ^ (b + k) / (b + k))) (∫ t in Ioo 0 x, dens s b t) := by
  have hsub : Ioo 0 x ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo_right hx1
  have hint := (dens_integrable hs hb).mono_set hsub
  let F : ℕ → ℝ → ℝ := fun k t => al s k * t ^ (b + k - 1)
  have hFi : ∀ k, IntegrableOn (F k) (Ioo 0 x) := fun k => by
    refine Integrable.const_mul ?_ _
    have : IntegrableOn (fun t : ℝ => t ^ (b + k - 1)) (Ioo 0 x) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le]
      exact intervalIntegral.intervalIntegrable_rpow' (by have : (0:ℝ) ≤ k := k.cast_nonneg; linarith)
    exact this
  have hFv : ∀ k, ∫ t in Ioo 0 x, F k t = al s k * (x ^ (b + k) / (b + k)) := fun k => by
    have hk : (0:ℝ) ≤ k := k.cast_nonneg
    simp only [F]
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith)]
    simp
  have hF0 : ∀ k, ∀ t ∈ Ioo 0 x, 0 ≤ F k t := fun k t ht =>
    mul_nonneg (al_nonneg hs1 k) (Real.rpow_nonneg ht.1.le _)
  have hs' : ∀ t ∈ Ioo 0 x, HasSum (fun k => F k t) (dens s b t) := fun t ht => by
    have := (al_hasSum (s := s) ht.1.le (ht.2.trans_le hx1)).mul_left (t ^ (b - 1))
    have e : (fun k => F k t) = fun k => t ^ (b - 1) * (al s k * t ^ k) := funext fun k => by
      simp only [F]
      rw [show b + (k:ℝ) - 1 = (b - 1) + k by ring, Real.rpow_add ht.1, Real.rpow_natCast]; ring
    rw [e]; exact this
  have hsum : Summable fun k => ∫ t in Ioo 0 x, ‖F k t‖ := by
    refine summable_of_sum_le (c := ∫ t in Ioo 0 x, dens s b t) (fun k => integral_nonneg fun t => norm_nonneg _) ?_
    intro u
    rw [← integral_finsetSum _ fun k _ => (hFi k).norm]
    refine setIntegral_mono_on (integrable_finsetSum _ fun k _ => (hFi k).norm) hint measurableSet_Ioo ?_
    intro t ht
    rw [Finset.sum_congr rfl fun k _ => Real.norm_of_nonneg (hF0 k t ht)]
    exact sum_le_hasSum u (fun k _ => hF0 k t ht) (hs' t ht)
  have := hasSum_integral_of_summable_integral_norm hFi hsum
  simp only [hFv] at this
  rwa [setIntegral_congr_fun measurableSet_Ioo fun t ht => (hs' t ht).tsum_eq] at this

/-- The stochastic matrix, with the row index replaced by the real number `b`. -/
noncomputable def C (s b : ℝ) (k : ℕ) : ℝ := al s k / ((b + k) * Bt s b)

lemma C_nonneg (hs : 0 < s) (hs1 : s < 1) (hb : 0 < b) (k : ℕ) : 0 ≤ C s b k :=
  div_nonneg (al_nonneg hs1 k) (mul_nonneg (by positivity) (Bt_pos hs hs1 hb).le)

lemma C_zero_pos (hs : 0 < s) (hs1 : s < 1) (hb : 0 < b) : 0 < C s b 0 := by
  have := Bt_pos hs hs1 hb
  rw [C, al_zero]; simp; positivity

lemma C_hasSum_dens (hs : 0 < s) (hs1 : s < 1) (hb : 0 < b) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    HasSum (fun k => C s b k * x ^ k) (x ^ (-b) * (∫ t in Ioo 0 x, dens s b t) / Bt s b) := by
  have h := ((dens_hasSum hs hs1 hb hx hx1).mul_left (x ^ (-b))).div_const (Bt s b)
  convert h using 2 with k
  have hB := Bt_pos hs hs1 hb
  have hk : (0:ℝ) < b + k := by positivity
  rw [Real.rpow_add hx, Real.rpow_natCast, Real.rpow_neg hx.le, C]
  have := (Real.rpow_pos_of_pos hx b).ne'
  field_simp

lemma C_hasSum_one (hs : 0 < s) (hs1 : s < 1) (hb : 0 < b) : HasSum (C s b) 1 := by
  have h := C_hasSum_dens hs hs1 hb one_pos le_rfl
  have e : ∫ t in Ioo 0 1, dens s b t = Bt s b := rfl
  rw [e, Real.one_rpow, one_mul, div_self (Bt_pos hs hs1 hb).ne'] at h
  simpa using h

lemma C_le_one (hs : 0 < s) (hs1 : s < 1) (hb : 0 < b) (k : ℕ) : C s b k ≤ 1 :=
  le_hasSum (C_hasSum_one hs hs1 hb) k fun j _ => C_nonneg hs hs1 hb j

/-- The generating function of a row. -/
noncomputable def F (s b t : ℝ) : ℝ := ∑' k, C s b k * t ^ k

lemma F_summable (hs : 0 < s) (hs1 : s < 1) (hb : 0 < b) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Summable fun k => C s b k * t ^ k :=
  (C_hasSum_one hs hs1 hb).summable.of_nonneg_of_le
    (fun k => mul_nonneg (C_nonneg hs hs1 hb k) (by positivity))
    fun k => mul_le_of_le_one_right (C_nonneg hs hs1 hb k) (pow_le_one₀ h0 h1)

lemma F_nonneg (hs : 0 < s) (hs1 : s < 1) (hb : 0 < b) {t : ℝ} (h0 : 0 ≤ t) : 0 ≤ F s b t :=
  tsum_nonneg fun k => mul_nonneg (C_nonneg hs hs1 hb k) (by positivity)

lemma F_one (hs : 0 < s) (hs1 : s < 1) (hb : 0 < b) : F s b 1 = 1 := by
  simpa [F] using (C_hasSum_one hs hs1 hb).tsum_eq

lemma F_le_one (hs : 0 < s) (hs1 : s < 1) (hb : 0 < b) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : F s b t ≤ 1 := by
  rw [← F_one hs hs1 hb]
  refine (F_summable hs hs1 hb h0 h1).tsum_le_tsum (fun k => ?_) (F_summable hs hs1 hb zero_le_one le_rfl)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 k) (C_nonneg hs hs1 hb k)

lemma F_zero (s b : ℝ) : F s b 0 = C s b 0 := by
  rw [F, tsum_eq_single 0 fun k hk => by simp [hk]]; simp

lemma F_eq (hs : 0 < s) (hs1 : s < 1) (hb : 0 < b) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    F s b x = x ^ (-b) * (∫ t in Ioo 0 x, dens s b t) / Bt s b :=
  (C_hasSum_dens hs hs1 hb hx hx1).tsum_eq

lemma F_continuousOn (hs : 0 < s) (hs1 : s < 1) (hb : 0 < b) : ContinuousOn (F s b) (Icc 0 1) := by
  refine continuousOn_tsum (u := C s b) (fun k => by fun_prop) (C_hasSum_one hs hs1 hb).summable ?_
  intro k t ht
  rw [Real.norm_of_nonneg (mul_nonneg (C_nonneg hs hs1 hb k) (pow_nonneg ht.1 k))]
  exact mul_le_of_le_one_right (C_nonneg hs hs1 hb k) (pow_le_one₀ ht.1 ht.2)

/-- `F` is Lipschitz on `[0,T]`, `T < 1`, uniformly in `b`. -/
lemma F_lipschitz (hs : 0 < s) (hs1 : s < 1) (hb : 0 < b) {T x y : ℝ} (hT : T < 1) (hx : 0 ≤ x) (hxT : x ≤ T)
    (hy : 0 ≤ y) (hyT : y ≤ T) : |F s b x - F s b y| ≤ (∑' k : ℕ, (k : ℝ) * T ^ (k - 1)) * |x - y| := by
  have hT0 : 0 ≤ T := hx.trans hxT
  have hS : Summable fun k : ℕ => (k : ℝ) * T ^ (k - 1) := by
    rw [← summable_nat_add_iff 1]
    have := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := T) (by rwa [Real.norm_of_nonneg hT0]))
    have h2 := summable_geometric_of_lt_one hT0 hT
    refine (this.add h2).congr fun k => ?_
    simp; ring
  rw [F, F, ← (F_summable hs hs1 hb hx (by linarith)).tsum_sub (F_summable hs hs1 hb hy (by linarith)), ← tsum_mul_right]
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (hS.mul_right _).hasSum fun k => ?_
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (C_nonneg hs hs1 hb k), Real.norm_eq_abs]
  have h1 : |x ^ k - y ^ k| ≤ |x - y| * k * T ^ (k - 1) := by
    refine (abs_pow_sub_pow_le x y k).trans ?_
    gcongr
    rw [abs_of_nonneg hx, abs_of_nonneg hy]; exact max_le hxT hyT
  calc C s b k * |x ^ k - y ^ k| ≤ 1 * |x ^ k - y ^ k| := by gcongr; exact C_le_one hs hs1 hb k
    _ ≤ _ := by rw [one_mul]; linarith

/-- The function that equals `q^(-b)` for `q ≥ 1` and `F(q)` for `q < 1`. -/
noncomputable def I (s b q : ℝ) : ℝ := if q ≤ 1 then F s b q else q ^ (-b)

/-- `I` as a positive superposition of the functions `(τ - q)₊^(s-1)`, `τ > 1`. -/
lemma I_superposition (hs : 0 < s) (hs1 : s < 1) (hb : 0 < b) {q : ℝ} (hq : 0 ≤ q) :
    IntegrableOn (fun τ : ℝ => τ ^ (-b - s) * (max (τ - q) 0) ^ (s - 1)) (Ioi 1) ∧
      ∫ τ in Ioi (1:ℝ), τ ^ (-b - s) * (max (τ - q) 0) ^ (s - 1) = Bt s b * I s b q := by
  have hB := Bt_pos hs hs1 hb
  rcases hq.eq_or_lt with rfl | hq
  · have e : EqOn (fun τ : ℝ => τ ^ (-b - 1)) (fun τ : ℝ => τ ^ (-b - s) * (max (τ - 0) 0) ^ (s - 1)) (Ioi 1) := by
      intro τ hτ
      have h : (0:ℝ) < τ := zero_lt_one.trans hτ
      simp only [sub_zero, max_eq_left h.le]
      rw [← Real.rpow_add h]; congr 1; ring
    refine ⟨(integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).congr_fun e measurableSet_Ioi, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_Ioi_rpow_of_lt (by linarith) one_pos,
      I, if_pos zero_le_one, F_zero, C, al_zero]
    simp; field_simp
  set S := Ioo 0 (min 1 q)
  let f : ℝ → ℝ := fun t => q / t
  let g : ℝ → ℝ := fun τ => τ ^ (-b - s) * (max (τ - q) 0) ^ (s - 1)
  have hd : ∀ t ∈ S, HasDerivWithinAt f (-(q / t ^ 2)) S t := fun t ht => by
    have := ((hasDerivAt_inv ht.1.ne').const_mul q).hasDerivWithinAt (s := S)
    convert this using 1
    · ext y; simp only [f]; rw [div_eq_mul_inv]
    · rw [mul_neg, div_eq_mul_inv]
  have hinj : InjOn f S := fun x hx y hy h => by
    simp only [f] at h
    have := hx.1.ne'; have := hy.1.ne'; field_simp at h; exact h.symm
  have him : f '' S = Ioi (max 1 q) := by
    ext τ; constructor
    · rintro ⟨t, ht, rfl⟩
      have h1 := lt_min_iff.1 ht.2
      refine max_lt ?_ ?_
      · exact (lt_div_iff₀ ht.1).2 (by linarith)
      · exact (lt_div_iff₀ ht.1).2 (mul_lt_of_lt_one_right hq h1.1)
    · intro h
      have h1 := max_lt_iff.1 (mem_Ioi.1 h)
      have h0 : 0 < τ := one_pos.trans h1.1
      refine ⟨q / τ, ⟨by positivity, lt_min ((div_lt_one h0).2 h1.2) (div_lt_self hq h1.1)⟩, ?_⟩
      simp only [f]; field_simp
  have hpt : ∀ t ∈ S, |-(q / t ^ 2)| • g (f t) = q ^ (-b) * dens s b t := fun t ht => by
    have h1 := lt_min_iff.1 ht.2
    have ht0 := ht.1
    have e1 : f t - q = q * (1 - t) * t⁻¹ := by simp only [f]; field_simp
    have h2 : 0 < 1 - t := by linarith
    simp only [g]
    rw [e1, max_eq_left (by positivity), abs_neg, abs_of_pos (by positivity), smul_eq_mul]
    simp only [f, dens]
    rw [div_eq_mul_inv q t, Real.mul_rpow hq.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hq.le h2.le, Real.inv_rpow ht0.le, Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le,
      ← Real.rpow_neg ht0.le, div_eq_mul_inv, ← Real.rpow_natCast t 2, ← Real.rpow_neg ht0.le]
    have a1 : q ^ (-b) = q ^ (1:ℝ) * q ^ (-b - s) * q ^ (s - 1) := by
      rw [← Real.rpow_add hq, ← Real.rpow_add hq]; congr 1; ring
    have a2 : t ^ (b - 1) = t ^ (-((2:ℕ):ℝ)) * t ^ (-(-b - s)) * t ^ (-(s - 1)) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; push_cast; ring
    rw [a1, a2, Real.rpow_one]; ring
  have hSi : IntegrableOn (fun t => q ^ (-b) * dens s b t) S :=
    ((dens_integrable hs hb).mono_set (Ioo_subset_Ioo_right (min_le_left _ _))).const_mul _
  have hi1 : IntegrableOn g (Ioi (max 1 q)) := by
    rw [← him, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hinj]
    exact hSi.congr_fun (fun t ht => (hpt t ht).symm) measurableSet_Ioo
  have hv1 : ∫ τ in Ioi (max 1 q), g τ = q ^ (-b) * ∫ t in S, dens s b t := by
    rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj,
      setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul]
  have hz : ∀ τ ∈ Ioi (1:ℝ) \ Ioi (max 1 q), g τ = 0 := fun τ hτ => by
    have h1 : ¬ (max 1 q < τ) := hτ.2
    have h2 : τ ≤ q := by
      by_contra h; exact h1 (max_lt hτ.1 (not_le.1 h))
    simp only [g]
    rw [max_eq_right (by linarith), Real.zero_rpow (by linarith), mul_zero]
  have hsub : Ioi (max 1 q) ⊆ Ioi (1:ℝ) := Ioi_subset_Ioi (le_max_left _ _)
  refine ⟨hi1.of_forall_sdiff_eq_zero measurableSet_Ioi hz, ?_⟩
  change ∫ τ in Ioi (1:ℝ), g τ = _
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub hz, hv1, I]
  split_ifs with h
  · rw [F_eq hs hs1 hb hq h]
    simp only [S]
    rw [min_eq_right h]; field_simp
  · simp only [S]
    rw [min_eq_left (not_le.1 h).le, ← Bt]; ring

end FractionalBernoulli
