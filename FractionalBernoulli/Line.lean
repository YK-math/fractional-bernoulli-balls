module

public import FractionalBernoulli.Defs

@[expose] public section

/-!
# The integral along a line

For `κ > 0` put `q(t) = κ - 2βt - t²`. The function `q(t)₊^s t^(-2s)` is an explicit primitive, and the remaining
integral is invariant under a translation after the substitution `t ↦ 1/t`.
-/

open MeasureTheory Filter Topology Set

namespace FractionalBernoulli

/-- The quadratic polynomial on a line. -/
def qd (κ β t : ℝ) : ℝ := κ - 2 * β * t - t ^ 2

/-- Its positive part to the power `s - 1`. -/
noncomputable def ml (s κ β t : ℝ) : ℝ := (max (qd κ β t) 0) ^ (s - 1)

variable {s κ β ρ : ℝ}

lemma ml_nonneg (t : ℝ) : 0 ≤ ml s κ β t := Real.rpow_nonneg (le_max_right _ _) _

lemma ml_measurable : Measurable (ml s κ β) := by
  unfold ml qd; fun_prop

lemma ml_of_nonpos (hs1 : s < 1) {t : ℝ} (h : qd κ β t ≤ 0) : ml s κ β t = 0 := by
  rw [ml, max_eq_right h, Real.zero_rpow (by linarith)]

/-- The positive root of `q`. -/
noncomputable def rt (κ β : ℝ) : ℝ := √(β ^ 2 + κ) - β

lemma qd_factor (hκ : 0 < κ) (t : ℝ) : qd κ β t = (rt κ β - t) * (t + rt κ (-β)) := by
  have h := Real.sq_sqrt (show 0 ≤ β ^ 2 + κ by positivity)
  simp only [rt, qd, neg_sq]; linear_combination -h

lemma rt_pos (hκ : 0 < κ) : 0 < rt κ β := by
  have : |β| < √(β ^ 2 + κ) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have := (le_abs_self β).trans_lt this
  simp only [rt]; linarith

lemma qd_pos (hκ : 0 < κ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < rt κ β) : 0 < qd κ β t := by
  rw [qd_factor hκ]; have := rt_pos (β := -β) hκ
  exact mul_pos (by linarith) (by linarith)

lemma qd_nonpos (hκ : 0 < κ) {t : ℝ} (h1 : rt κ β ≤ t) : qd κ β t ≤ 0 := by
  rw [qd_factor hκ]; have := rt_pos (β := -β) hκ; have := rt_pos (β := β) hκ
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

lemma linear_pos (hκ : 0 < κ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ rt κ β) : 0 < 2 * κ - 2 * β * t := by
  have h2 : 0 ≤ qd κ β t := by
    rw [qd_factor hκ]; have := rt_pos (β := -β) hκ
    exact mul_nonneg (by linarith) (by linarith)
  unfold qd at h2; nlinarith [sq_nonneg t]

/-- The primitive. -/
lemma line_primitive (hs : 0 < s) (hs1 : s < 1) (hκ : 0 < κ) (hρ : 0 < ρ) (hρ1 : ρ < rt κ β) :
    IntegrableOn (fun t => ml s κ β t * (2 * κ - 2 * β * t) * t ^ (-1 - 2 * s)) (Ioi ρ) ∧
      ∫ t in Ioi ρ, ml s κ β t * (2 * κ - 2 * β * t) * t ^ (-1 - 2 * s) =
        1 / s * (qd κ β ρ ^ s * ρ ^ (-2 * s)) := by
  set A := rt κ β
  let G : ℝ → ℝ := fun t => -(1 / s) * (qd κ β t ^ s * t ^ (-2 * s))
  let g : ℝ → ℝ := fun t => ml s κ β t * (2 * κ - 2 * β * t) * t ^ (-1 - 2 * s)
  have hc : ContinuousOn G (Icc ρ A) := by
    refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
    · refine ContinuousOn.rpow_const (by unfold qd; fun_prop) fun t _ => Or.inr hs.le
    · exact continuousOn_id.rpow_const fun t ht => Or.inl (hρ.trans_le ht.1).ne'
  have hd : ∀ t ∈ Ioo ρ A, HasDerivAt G (g t) t := fun t ht => by
    have ht0 : 0 < t := hρ.trans ht.1
    have hq := qd_pos hκ ht0.le ht.2
    have d1 : HasDerivAt (qd κ β) (-2 * β - 2 * t) t := by
      exact ((((hasDerivAt_id' t).const_mul (2 * β)).const_sub κ).sub (hasDerivAt_pow 2 t)).congr_deriv (by
        push_cast; ring)
    have d2 := (d1.rpow_const (p := s) (Or.inl hq.ne')).mul
      ((hasDerivAt_id t).rpow_const (p := -2 * s) (Or.inl ht0.ne'))
    have d3 := d2.const_mul (-(1 / s))
    refine d3.congr_deriv ?_
    simp only [g, ml, id, max_eq_left hq.le]
    have e1 : qd κ β t ^ s = qd κ β t ^ (s - 1) * qd κ β t := by
      rw [← Real.rpow_add_one hq.ne']; congr 1; ring
    have e2 : t ^ (-2 * s) = t ^ (-1 - 2 * s) * t := by
      rw [← Real.rpow_add_one ht0.ne']; congr 1; ring
    have e3 : t ^ (-2 * s - 1) = t ^ (-1 - 2 * s) := by congr 1; ring
    rw [e1, e2, e3]
    generalize qd κ β t ^ (s - 1) = X
    generalize t ^ (-1 - 2 * s) = Y
    simp only [qd]; field_simp; ring
  have hpos : ∀ t ∈ Ioo ρ A, 0 ≤ g t := fun t ht =>
    mul_nonneg (mul_nonneg (ml_nonneg t) (linear_pos hκ (hρ.trans ht.1).le ht.2.le).le)
      (Real.rpow_nonneg (hρ.trans ht.1).le _)
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd hpos
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρ1.le hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hρ1.le).2 hi)
  have hz : ∀ t ∈ Ioi ρ \ Ioc ρ A, g t = 0 := fun t ht => by
    have : A ≤ t := by
      by_contra h; exact ht.2 ⟨ht.1, (not_le.1 h).le⟩
    simp only [g]; rw [ml_of_nonpos hs1 (qd_nonpos hκ this)]; ring
  refine ⟨hi.of_forall_sdiff_eq_zero measurableSet_Ioi hz, ?_⟩
  change ∫ t in Ioi ρ, g t = _
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self hz,
    ← intervalIntegral.integral_of_le hρ1.le, hv]
  have : qd κ β A = 0 := by rw [qd_factor hκ]; simp [A]
  simp only [G]; rw [this, Real.zero_rpow hs.ne']; ring

/-- `v ↦ (κ v² - c)₊^(s-1)` with `c = 1 + β²/κ`. -/
noncomputable def ps (s κ β v : ℝ) : ℝ := (max (κ * v ^ 2 - (1 + β ^ 2 / κ)) 0) ^ (s - 1)

/-- The substitution `t = 1/(v + β/κ)`. -/
lemma line_subst (hκ : 0 < κ) (hρ : 0 < ρ) :
    (IntegrableOn (fun t => ml s κ β t * t ^ (-2 * s)) (Ioi ρ) ↔
      IntegrableOn (ps s κ β) (Ioo (-β / κ) (1 / ρ - β / κ))) ∧
    ∫ t in Ioi ρ, ml s κ β t * t ^ (-2 * s) = ∫ v in Ioo (-β / κ) (1 / ρ - β / κ), ps s κ β v := by
  let f : ℝ → ℝ := fun t => t⁻¹ - β / κ
  have hd : ∀ t ∈ Ioi ρ, HasDerivWithinAt f (-(t ^ 2)⁻¹) (Ioi ρ) t := fun t ht =>
    ((hasDerivAt_inv (hρ.trans ht).ne').sub_const _).hasDerivWithinAt
  have hinj : InjOn f (Ioi ρ) := fun x _ y _ h => by simpa [f] using h
  have him : f '' Ioi ρ = Ioo (-β / κ) (1 / ρ - β / κ) := by
    ext v; constructor
    · rintro ⟨t, ht, rfl⟩
      have h0 : 0 < t := hρ.trans ht
      have h1 : t⁻¹ < ρ⁻¹ := inv_strictAnti₀ hρ ht
      have h2 : 0 < t⁻¹ := inv_pos.2 h0
      refine ⟨?_, ?_⟩ <;> simp only [f, one_div, neg_div] <;> linarith
    · rintro ⟨h1, h2⟩
      rw [neg_div] at h1; rw [one_div] at h2
      have h3 : 0 < v + β / κ := by linarith
      refine ⟨(v + β / κ)⁻¹, ?_, by simp [f]⟩
      exact (lt_inv_comm₀ hρ h3).2 (by linarith)
  have hpt : ∀ t ∈ Ioi ρ, |-(t ^ 2)⁻¹| • ps s κ β (f t) = ml s κ β t * t ^ (-2 * s) := fun t ht => by
    have h0 : 0 < t := hρ.trans ht
    have e : κ * f t ^ 2 - (1 + β ^ 2 / κ) = qd κ β t * (t ^ 2)⁻¹ := by
      simp only [f, qd]; field_simp; ring
    have e2 : max (qd κ β t * (t ^ 2)⁻¹) 0 = max (qd κ β t) 0 * (t ^ 2)⁻¹ := by
      rw [max_mul_of_nonneg _ _ (by positivity), zero_mul]
    rw [ps, e, e2, Real.mul_rpow (le_max_right _ _) (by positivity), abs_neg, abs_of_pos (by positivity), smul_eq_mul,
      ml, Real.inv_rpow (by positivity), ← Real.rpow_natCast t 2, ← Real.rpow_mul h0.le, ← Real.rpow_neg h0.le,
      ← Real.rpow_neg h0.le]
    have : t ^ (-2 * s) = t ^ (-((2:ℕ):ℝ)) * t ^ (-(((2:ℕ):ℝ) * (s - 1))) := by
      rw [← Real.rpow_add h0]; congr 1; push_cast; ring
    rw [this]; ring
  constructor
  · rw [← him, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj]
    exact integrableOn_congr_fun (fun t ht => (hpt t ht).symm) measurableSet_Ioi
  · rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj]
    exact (setIntegral_congr_fun measurableSet_Ioi hpt).symm

/-- `ps` vanishes on `|v| ≤ |β|/κ`. -/
lemma ps_eq_zero (hs1 : s < 1) (hκ : 0 < κ) {v : ℝ} (h : |v| ≤ |β| / κ) : ps s κ β v = 0 := by
  have h2 : v ^ 2 ≤ (|β| / κ) ^ 2 := sq_le_sq' (by linarith [neg_abs_le v]) ((le_abs_self v).trans h)
  have h3 : κ * v ^ 2 ≤ β ^ 2 / κ := by
    calc κ * v ^ 2 ≤ κ * (|β| / κ) ^ 2 := by gcongr
      _ = β ^ 2 / κ := by rw [div_pow, sq_abs]; field_simp
  rw [ps, max_eq_right (by linarith), Real.zero_rpow (by linarith)]

lemma ps_neg (v : ℝ) : ps s κ (-β) v = ps s κ β v := by simp [ps]

/-- Integrability of both one-sided integrands. -/
lemma line_integrable (hs : 0 < s) (hs1 : s < 1) (hκ : 0 < κ) (hρ : 0 < ρ) (hρ1 : ρ < rt κ β) :
    IntegrableOn (fun t => ml s κ β t * t ^ (-1 - 2 * s)) (Ioi ρ) ∧
      IntegrableOn (fun t => ml s κ β t * t ^ (-2 * s)) (Ioi ρ) := by
  have h := (line_primitive hs hs1 hκ hρ hρ1).1
  have hlin : ∀ t, 0 < t → 0 ≤ qd κ β t → κ ≤ 2 * κ - 2 * β * t := fun t _ h => by
    unfold qd at h; nlinarith [sq_nonneg t]
  constructor
  · refine (h.const_mul (1 / κ)).mono' ((ml_measurable.mul (by fun_prop)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h0 : 0 < t := hρ.trans ht
    rw [Real.norm_of_nonneg (mul_nonneg (ml_nonneg t) (Real.rpow_nonneg h0.le _))]
    rcases le_total (qd κ β t) 0 with hq | hq
    · rw [ml_of_nonpos hs1 hq]; simp
    · have := hlin t h0 hq
      rw [show 1 / κ * (ml s κ β t * (2 * κ - 2 * β * t) * t ^ (-1 - 2 * s)) =
        ml s κ β t * t ^ (-1 - 2 * s) * ((2 * κ - 2 * β * t) / κ) by ring]
      exact le_mul_of_one_le_right (mul_nonneg (ml_nonneg t) (Real.rpow_nonneg h0.le _)) ((one_le_div hκ).2 this)
  · refine (h.const_mul (rt κ β / κ)).mono' ((ml_measurable.mul (by fun_prop)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h0 : 0 < t := hρ.trans ht
    rw [Real.norm_of_nonneg (mul_nonneg (ml_nonneg t) (Real.rpow_nonneg h0.le _))]
    rcases le_total (qd κ β t) 0 with hq | hq
    · rw [ml_of_nonpos hs1 hq]; simp
    rcases le_total (rt κ β) t with hA | hA
    · rw [ml_of_nonpos hs1 (qd_nonpos hκ hA)]; simp
    · have h1 := hlin t h0 hq
      have e : t ^ (-2 * s) = t ^ (-1 - 2 * s) * t := by
        rw [← Real.rpow_add_one h0.ne']; congr 1; ring
      rw [e, show rt κ β / κ * (ml s κ β t * (2 * κ - 2 * β * t) * t ^ (-1 - 2 * s)) =
        ml s κ β t * (t ^ (-1 - 2 * s) * (rt κ β * ((2 * κ - 2 * β * t) / κ))) by ring]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h0.le _)) (ml_nonneg t)
      exact hA.trans (le_mul_of_one_le_right (h0.le.trans hA) ((one_le_div hκ).2 h1))

/-- Second order expansion of `(1+u)^s`. -/
lemma rpow_expand (hs : 0 < s) (hs1 : s < 1) {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(1 + u) ^ s - 1 - s * u| ≤ 2 * u ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  have hp : 0 < 1 + u := by linarith
  have up : (1 + u) ^ s ≤ 1 + s * u := rpow_one_add_le_one_add_mul_self (by linarith) hs.le hs1.le
  have up2 : (1 + u) ^ (1 - s) ≤ 1 + (1 - s) * u :=
    rpow_one_add_le_one_add_mul_self (by linarith) (by linarith) (by linarith)
  have hpr : (1 + u) ^ s * (1 + u) ^ (1 - s) = 1 + u := by
    rw [← Real.rpow_add hp]; simp
  have h3 : 1 / 2 ≤ 1 + (1 - s) * u := by nlinarith
  have hX := Real.rpow_pos_of_pos hp s
  have lo : 1 + u ≤ (1 + u) ^ s * (1 + (1 - s) * u) := by
    calc 1 + u = _ := hpr.symm
      _ ≤ _ := by gcongr
  rw [abs_le]
  constructor
  · by_contra h
    have h4 : (1 + u) ^ s < 1 + s * u - 2 * u ^ 2 := by linarith
    have h5 := mul_lt_mul_of_pos_right h4 (show 0 < 1 + (1 - s) * u by linarith)
    have h6 : s * (1 - s) ≤ 1 := by nlinarith
    nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg u) (show 0 ≤ (1 + (1 - s) * u) * 2 - 1 by linarith),
      mul_nonneg (sq_nonneg u) (show 0 ≤ 1 - s * (1 - s) by linarith)]
  · nlinarith [sq_nonneg u]

/-- The difference of the two translated integrals. -/
lemma line_shift (hs : 0 < s) (hs1 : s < 1) (hκ : 0 < κ) (hβ : |β| ≤ 1) (hρ : 0 < ρ)
    (h1 : ρ < rt κ β) (h1' : ρ < rt κ (-β)) (h2 : 4 * ρ ≤ κ) (h3 : 8 * ρ ^ 2 ≤ κ) :
    |(∫ t in Ioi ρ, ml s κ β t * t ^ (-2 * s)) - ∫ t in Ioi ρ, ml s κ (-β) t * t ^ (-2 * s)| ≤
      2 * |β| / κ * (κ / (8 * ρ ^ 2)) ^ (s - 1) := by
  have i1 := (line_subst (s := s) (β := β) hκ hρ).1.1 (line_integrable hs hs1 hκ hρ h1).2
  have i2 := (line_subst (s := s) (β := -β) hκ hρ).1.1 (line_integrable hs hs1 hκ hρ h1').2
  rw [(line_subst hκ hρ).2, (line_subst hκ hρ).2]
  have hpsn : ps s κ (-β) = ps s κ β := funext ps_neg
  rw [hpsn] at i2 ⊢
  have hδ : |β / κ| ≤ 1 / (4 * ρ) := by
    rw [abs_div, abs_of_pos hκ, div_le_div_iff₀ hκ (by positivity)]
    nlinarith [abs_nonneg β]
  obtain ⟨hδ1, hδ2⟩ := abs_le.1 hδ
  have e14 : 1 / (4 * ρ) = 1 / ρ / 4 := by field_simp
  rw [e14] at hδ1 hδ2
  have hρi : 0 < 1 / ρ := by positivity
  set δ := β / κ with hδd
  have n1 : -β / κ = -δ := by rw [neg_div]
  have n2 : -(-β) / κ = δ := by rw [neg_neg]
  rw [n1] at i1 ⊢; rw [n2, n1] at i2; rw [n2]
  have j1 : IntervalIntegrable (ps s κ β) volume (-δ) (1 / ρ - δ) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).2 i1
  have j2 : IntervalIntegrable (ps s κ β) volume δ (1 / ρ - -δ) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).2 i2
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le (by linarith)]
  have hz : ∀ v ∈ uIoc (-δ) δ, ps s κ β v = 0 := fun v hv => by
    refine ps_eq_zero hs1 hκ ?_
    have : |v| ≤ |δ| := by
      have h := uIoc_subset_uIcc hv
      rcases le_total 0 δ with h0 | h0
      · rw [uIcc_of_le (by linarith)] at h
        rw [abs_of_nonneg h0]; exact abs_le.2 h
      · rw [uIcc_of_ge (by linarith)] at h
        rw [abs_of_nonpos h0]; exact abs_le.2 ⟨by linarith [h.1], h.2⟩
    rwa [hδd, abs_div, abs_of_pos hκ] at this
  have j3 : IntervalIntegrable (ps s κ β) volume (-δ) δ :=
    (IntervalIntegrable.congr (f := fun _ => (0:ℝ)) (fun v hv => (hz v hv).symm)) intervalIntegrable_const
  rw [intervalIntegral.integral_interval_sub_interval_comm j1 j2 j3]
  have z0 : ∫ v in (-δ)..δ, ps s κ β v = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) (ae_of_all _ hz)]; simp
  rw [z0, zero_sub, abs_neg, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (κ / (8 * ρ ^ 2)) ^ (s - 1)) ?_).trans ?_
  · intro v hv
    have hv' : 3 / 4 * (1 / ρ) ≤ v := by
      have h := (uIoc_subset_uIcc hv).1
      refine le_trans (le_inf ?_ ?_) h <;> linarith
    have e8 : κ / (8 * ρ ^ 2) = κ * (1 / ρ) ^ 2 / 8 := by field_simp
    have hl : κ / (8 * ρ ^ 2) ≤ κ * v ^ 2 - (1 + β ^ 2 / κ) := by
      have a1 : 1 ≤ κ * (1 / ρ) ^ 2 / 8 := by rw [← e8]; exact (one_le_div (by positivity)).2 h3
      have a2 : β ^ 2 / κ = κ * δ ^ 2 := by rw [hδd]; field_simp
      have a3 : δ ^ 2 ≤ (1 / ρ) ^ 2 / 16 := by nlinarith
      have a4 : (9:ℝ) / 16 * (1 / ρ) ^ 2 ≤ v ^ 2 := by nlinarith
      rw [a2, e8]
      nlinarith [mul_le_mul_of_nonneg_left a3 hκ.le, mul_le_mul_of_nonneg_left a4 hκ.le]
    have hp : 0 < κ / (8 * ρ ^ 2) := by positivity
    rw [ps, max_eq_left (hp.le.trans hl), Real.norm_of_nonneg (Real.rpow_nonneg (hp.le.trans hl) _)]
    exact Real.rpow_le_rpow_of_nonpos hp hl (by linarith)
  · rw [show 1 / ρ - -δ - (1 / ρ - δ) = 2 * δ by ring, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
    rw [abs_mul, hδd, abs_div, abs_of_pos hκ, abs_two, mul_div_assoc]

set_option maxHeartbeats 1000000 in
/-- **The line estimate.** The two-sided truncated integral of the profile along a line is `O(ρ^(2-2s))` times the
value at the centre, uniformly for `κ ≥ κ₀` and `|β| ≤ 1`. -/
lemma line_bound (hs : 0 < s) (hs1 : s < 1) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∃ K ρ₀ : ℝ, 0 ≤ K ∧ 0 < ρ₀ ∧ ∀ κ β ρ : ℝ, κ₀ ≤ κ → |β| ≤ 1 → 0 < ρ → ρ < ρ₀ →
      IntegrableOn (fun t => ml s κ β t * t ^ (-1 - 2 * s)) (Ioi ρ) ∧
      |∫ t in Ioi ρ, (ml s κ β t + ml s κ (-β) t - 2 * κ ^ (s - 1)) * t ^ (-1 - 2 * s)| ≤
        K * ρ ^ (2 - 2 * s) * κ ^ (s - 1) := by
  refine ⟨(2 / κ₀ + 36 / κ₀ ^ 2) / (2 * s) + 16 / κ₀ ^ 2, min 1 (min (κ₀ / 8) (κ₀ / 6)), by positivity, by positivity, ?_⟩
  intro κ β ρ hκ hβ hρ hρ0
  have r1 : ρ < 1 := hρ0.trans_le (min_le_left _ _)
  have r2 : ρ < κ₀ / 8 := hρ0.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hκ' : 0 < κ := hκ₀.trans_le hκ
  have hsq : ρ ^ 2 ≤ ρ := by nlinarith
  -- the values of `q` at `±ρ`
  have key : ∀ β : ℝ, |β| ≤ 1 → ρ < rt κ β ∧ |qd κ β ρ / κ - 1| ≤ 3 * ρ / κ := fun β hβ => by
    obtain ⟨b1, b2⟩ := abs_le.1 hβ
    have q1 : |qd κ β ρ - κ| ≤ 3 * ρ := by
      unfold qd; rw [abs_le]; constructor <;> nlinarith
    constructor
    · by_contra h
      have := qd_nonpos hκ' (not_lt.1 h)
      have := (abs_le.1 q1).1; linarith
    · rw [show qd κ β ρ / κ - 1 = (qd κ β ρ - κ) / κ by field_simp, abs_div, abs_of_pos hκ']
      gcongr
  have hβ' : |(-β)| ≤ 1 := by rwa [abs_neg]
  obtain ⟨h1, u1⟩ := key β hβ
  obtain ⟨h1', u2⟩ := key (-β) hβ'
  have I1 := line_integrable hs hs1 hκ' hρ h1
  have I2 := line_integrable hs hs1 hκ' hρ h1'
  refine ⟨I1.1, ?_⟩
  have Ic : IntegrableOn (fun t : ℝ => t ^ (-1 - 2 * s)) (Ioi ρ) := integrableOn_Ioi_rpow_of_lt (by linarith) hρ
  set P := ∫ t in Ioi ρ, ml s κ β t * t ^ (-1 - 2 * s)
  set P' := ∫ t in Ioi ρ, ml s κ (-β) t * t ^ (-1 - 2 * s)
  set Q := ∫ t in Ioi ρ, ml s κ β t * t ^ (-2 * s)
  set Q' := ∫ t in Ioi ρ, ml s κ (-β) t * t ^ (-2 * s)
  have rel : ∀ β : ℝ, ρ < rt κ β → 2 * κ * (∫ t in Ioi ρ, ml s κ β t * t ^ (-1 - 2 * s)) -
      2 * β * (∫ t in Ioi ρ, ml s κ β t * t ^ (-2 * s)) = 1 / s * (qd κ β ρ ^ s * ρ ^ (-2 * s)) := fun β h => by
    have I := line_integrable hs hs1 hκ' hρ h
    rw [← (line_primitive hs hs1 hκ' hρ h).2, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (I.1.const_mul _) (I.2.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have h0 : 0 < t := hρ.trans ht
    have e : t ^ (-2 * s) = t ^ (-1 - 2 * s) * t := by
      rw [← Real.rpow_add_one h0.ne']; congr 1; ring
    simp only [e]; ring
  have R := rel β h1
  have R' := rel (-β) h1'
  have eL : ∫ t in Ioi ρ, (ml s κ β t + ml s κ (-β) t - 2 * κ ^ (s - 1)) * t ^ (-1 - 2 * s) =
      P + P' - 2 * κ ^ (s - 1) * (ρ ^ (-2 * s) / (2 * s)) := by
    have : ∫ t in Ioi ρ, t ^ (-1 - 2 * s) = ρ ^ (-2 * s) / (2 * s) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) hρ, show -1 - 2 * s + 1 = -2 * s by ring]
      field_simp
    rw [← this, ← integral_const_mul]
    have e1 := integral_add I1.1 I2.1
    have e2 := integral_sub (I1.1.add I2.1) (Ic.const_mul (2 * κ ^ (s - 1)))
    simp only [Pi.add_apply] at e1 e2
    rw [← e1, ← e2]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    ring
  rw [eL]
  -- the expansion
  have hu : 3 * ρ / κ ≤ 1 / 2 := by
    rw [div_le_iff₀ hκ']
    have : ρ < κ₀ / 6 := hρ0.trans_le ((min_le_right _ _).trans (min_le_right _ _)); linarith
  set u := qd κ β ρ / κ - 1 with hud
  set v := qd κ (-β) ρ / κ - 1 with hvd
  have huv : u + v = -2 * ρ ^ 2 / κ := by
    rw [hud, hvd]; unfold qd; field_simp; ring
  have ex1 := rpow_expand hs hs1 (u1.trans hu)
  have ex2 := rpow_expand hs hs1 (u2.trans hu)
  have q1 : qd κ β ρ ^ s = κ ^ s * (1 + u) ^ s := by
    rw [← Real.mul_rpow hκ'.le (by linarith [(abs_le.1 (u1.trans hu)).1])]; congr 1; rw [hud]; field_simp; ring
  have q2 : qd κ (-β) ρ ^ s = κ ^ s * (1 + v) ^ s := by
    rw [← Real.mul_rpow hκ'.le (by linarith [(abs_le.1 (u2.trans hu)).1])]; congr 1; rw [hvd]; field_simp; ring
  have usq : ∀ w : ℝ, |w| ≤ 3 * ρ / κ → w ^ 2 ≤ 9 * ρ ^ 2 / κ ^ 2 := fun w hw => by
    have := sq_le_sq' (by linarith [neg_abs_le w]) ((le_abs_self w).trans hw)
    calc w ^ 2 ≤ (3 * ρ / κ) ^ 2 := this
      _ = _ := by ring
  have hb1 : |(1 + u) ^ s + (1 + v) ^ s - 2| ≤ (2 / κ₀ + 36 / κ₀ ^ 2) * ρ ^ 2 := by
    have a1 := usq u u1
    have a2 := usq v u2
    have a3 : 2 * ρ ^ 2 / κ ≤ 2 / κ₀ * ρ ^ 2 := by
      rw [div_mul_eq_mul_div]; gcongr
    have a4 : 9 * ρ ^ 2 / κ ^ 2 ≤ 9 / κ₀ ^ 2 * ρ ^ 2 := by
      rw [div_mul_eq_mul_div]; gcongr
    have a5 : s * (u + v) = -(s * (2 * ρ ^ 2 / κ)) := by rw [huv]; ring
    have a6 : 0 ≤ 2 * ρ ^ 2 / κ := by positivity
    have a7 : s * (2 * ρ ^ 2 / κ) ≤ 2 * ρ ^ 2 / κ := mul_le_of_le_one_left a6 hs1.le
    have a8 : 0 ≤ s * (2 * ρ ^ 2 / κ) := by positivity
    have a9 : 36 / κ₀ ^ 2 * ρ ^ 2 = 4 * (9 / κ₀ ^ 2 * ρ ^ 2) := by ring
    obtain ⟨c1, c2⟩ := abs_le.1 ex1
    obtain ⟨c3, c4⟩ := abs_le.1 ex2
    rw [abs_le, add_mul, a9]
    constructor <;> nlinarith
  have hQ := line_shift hs hs1 hκ' hβ hρ h1 h1' (by linarith) (by nlinarith)
  have hK : (κ / (8 * ρ ^ 2)) ^ (s - 1) ≤ 8 * ρ ^ (2 - 2 * s) * κ ^ (s - 1) := by
    rw [Real.div_rpow hκ'.le (by positivity), Real.mul_rpow (by norm_num) (by positivity), div_eq_mul_inv, mul_inv,
      ← Real.rpow_neg (by norm_num), ← Real.rpow_neg (by positivity), ← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le]
    have e1 : (8:ℝ) ^ (-(s - 1)) ≤ 8 := by
      calc (8:ℝ) ^ (-(s - 1)) ≤ 8 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 8 := Real.rpow_one _
    have e2 : ((2:ℕ):ℝ) * -(s - 1) = 2 - 2 * s := by push_cast; ring
    rw [e2, mul_comm]
    gcongr
  have eT : P + P' - 2 * κ ^ (s - 1) * (ρ ^ (-2 * s) / (2 * s)) =
      1 / (2 * s) * κ ^ (s - 1) * ρ ^ (-2 * s) * ((1 + u) ^ s + (1 + v) ^ s - 2) + β / κ * (Q - Q') := by
    have e0 : κ ^ s = κ ^ (s - 1) * κ := by rw [← Real.rpow_add_one hκ'.ne']; congr 1; ring
    rw [q1, e0] at R; rw [q2, e0] at R'
    have : 2 * κ * (P + P') = 1 / s * κ ^ (s - 1) * κ * ρ ^ (-2 * s) * ((1 + u) ^ s + (1 + v) ^ s) + 2 * β * (Q - Q') := by
      linear_combination R + R'
    have h2 : P + P' = (1 / s * κ ^ (s - 1) * κ * ρ ^ (-2 * s) * ((1 + u) ^ s + (1 + v) ^ s) + 2 * β * (Q - Q')) / (2 * κ) := by
      rw [eq_div_iff (by positivity)]; linarith
    rw [h2]; field_simp; ring
  rw [eT]
  refine (abs_add_le _ _).trans ?_
  have X := Real.rpow_nonneg hκ'.le (s - 1)
  have t1 : |1 / (2 * s) * κ ^ (s - 1) * ρ ^ (-2 * s) * ((1 + u) ^ s + (1 + v) ^ s - 2)| ≤
      (2 / κ₀ + 36 / κ₀ ^ 2) / (2 * s) * ρ ^ (2 - 2 * s) * κ ^ (s - 1) := by
    have e : ρ ^ (2 - 2 * s) = ρ ^ (-2 * s) * ρ ^ 2 := by
      rw [← Real.rpow_natCast ρ 2, ← Real.rpow_add hρ]; congr 1; push_cast; ring
    have Y := Real.rpow_nonneg hρ.le (-2 * s)
    rw [abs_mul, abs_of_nonneg (by positivity), e]
    calc _ ≤ 1 / (2 * s) * κ ^ (s - 1) * ρ ^ (-2 * s) * ((2 / κ₀ + 36 / κ₀ ^ 2) * ρ ^ 2) := by gcongr
      _ = _ := by ring
  have t2 : |β / κ * (Q - Q')| ≤ 16 / κ₀ ^ 2 * ρ ^ (2 - 2 * s) * κ ^ (s - 1) := by
    have Y := Real.rpow_nonneg hρ.le (2 - 2 * s)
    rw [abs_mul, abs_div, abs_of_pos hκ']
    calc |β| / κ * |Q - Q'| ≤ 1 / κ * (2 * 1 / κ * (8 * ρ ^ (2 - 2 * s) * κ ^ (s - 1))) := by
          refine mul_le_mul (by gcongr) (hQ.trans ?_) (abs_nonneg _) (by positivity)
          gcongr
      _ = 16 / κ ^ 2 * ρ ^ (2 - 2 * s) * κ ^ (s - 1) := by field_simp; ring
      _ ≤ _ := by gcongr
  calc _ ≤ _ := add_le_add t1 t2
    _ = _ := by ring

end FractionalBernoulli
