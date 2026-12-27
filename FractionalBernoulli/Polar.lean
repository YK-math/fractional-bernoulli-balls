module

public import FractionalBernoulli.Line

@[expose] public section

/-!
# Polar coordinates and the profile `(τ - |x|²)₊^(s-1)`
-/

open MeasureTheory Filter Topology Set Metric Module

namespace FractionalBernoulli

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma nontriv (hd : 2 ≤ d) : Nontrivial E := by
  haveI : NeZero d := ⟨by omega⟩
  haveI : Nonempty (Fin d) := ⟨0⟩
  infer_instance

/-- Polar coordinates for nonnegative functions. -/
lemma polar_lintegral (hd : 2 ≤ d) {G : E → ENNReal} (hG : Measurable G) :
    ∫⁻ z, G z = ∫⁻ θ : sphere (0 : E) 1, (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (d - 1)) * G (t • (θ : E)))
      ∂(volume : Measure E).toSphere := by
  haveI := nontriv hd
  have h := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have e1 : ∫⁻ z, G z = ∫⁻ z : ({(0 : E)}ᶜ : Set E), G z ∂((volume : Measure E).comap (↑)) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  have hm : Measurable fun p : sphere (0 : E) 1 × Ioi (0:ℝ) => G ((p.2 : ℝ) • (p.1 : E)) := by fun_prop
  have e2 : ∫⁻ z : ({(0 : E)}ᶜ : Set E), G z ∂((volume : Measure E).comap (↑)) =
      ∫⁻ p : sphere (0 : E) 1 × Ioi (0:ℝ), G ((p.2 : ℝ) • (p.1 : E))
        ∂((volume : Measure E).toSphere.prod (.volumeIoiPow (finrank ℝ E - 1))) := by
    rw [← h.lintegral_comp hm]
    refine lintegral_congr fun z => ?_
    congr 1
    have := congrArg Subtype.val ((homeomorphUnitSphereProd E).symm_apply_apply z)
    rw [homeomorphUnitSphereProd_symm_apply_coe] at this
    exact this.symm
  rw [e1, e2, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun θ => ?_
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  simp only [Pi.mul_apply, finrank_euclideanSpace, Fintype.card_fin]
  exact lintegral_subtype_comap measurableSet_Ioi fun t : ℝ => ENNReal.ofReal (t ^ (d - 1)) * G (t • (θ : E))

/-- Polar coordinates for integrable functions. -/
lemma polar_integral (hd : 2 ≤ d) {G : E → ℝ} (hG : Integrable G) :
    ∫ z, G z = ∫ θ : sphere (0 : E) 1, (∫ t in Ioi (0:ℝ), t ^ (d - 1) * G (t • (θ : E)))
      ∂(volume : Measure E).toSphere := by
  haveI := nontriv hd
  have h := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have e1 : ∫ z, G z = ∫ z : ({(0 : E)}ᶜ : Set E), G z ∂((volume : Measure E).comap (↑)) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl fun x => G x, restrict_compl_singleton]
  have e3 : ∀ z : ({(0 : E)}ᶜ : Set E), G z = (fun p : sphere (0 : E) 1 × Ioi (0:ℝ) => G ((p.2 : ℝ) • (p.1 : E)))
      (homeomorphUnitSphereProd E z) := fun z => by
    have := congrArg Subtype.val ((homeomorphUnitSphereProd E).symm_apply_apply z)
    rw [homeomorphUnitSphereProd_symm_apply_coe] at this
    exact congrArg G this.symm
  have e2 : ∫ z : ({(0 : E)}ᶜ : Set E), G z ∂((volume : Measure E).comap (↑)) =
      ∫ p : sphere (0 : E) 1 × Ioi (0:ℝ), G ((p.2 : ℝ) • (p.1 : E))
        ∂((volume : Measure E).toSphere.prod (.volumeIoiPow (finrank ℝ E - 1))) := by
    rw [← h.integral_comp (Homeomorph.measurableEmbedding _)]
    exact integral_congr_ae (ae_of_all _ e3)
  have hi : Integrable (fun p : sphere (0 : E) 1 × Ioi (0:ℝ) => G ((p.2 : ℝ) • (p.1 : E)))
      ((volume : Measure E).toSphere.prod (.volumeIoiPow (finrank ℝ E - 1))) := by
    rw [← h.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    have : Integrable (fun z : ({(0 : E)}ᶜ : Set E) => G z) ((volume : Measure E).comap (↑)) := by
      have := (integrableOn_iff_comap_subtypeVal (s := ({(0:E)}ᶜ)) (measurableSet_singleton _).compl).1
        (hG.integrableOn (μ := volume))
      exact this
    exact this.congr (ae_of_all _ e3)
  rw [e1, e2, integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only [Measure.volumeIoiPow, ENNReal.ofReal, finrank_euclideanSpace, Fintype.card_fin]
  rw [integral_withDensity_eq_integral_smul (by fun_prop),
    integral_subtype_comap measurableSet_Ioi fun a => Real.toNNReal (a ^ (d - 1)) • G (a • (θ : E))]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [NNReal.smul_def, smul_eq_mul]
  rw [Real.coe_toNNReal _ (pow_nonneg (mem_Ioi.1 ht).le _)]

/-- The kernel `|z|^(-d-2s)` cut off at radius `r`. -/
noncomputable def ker (s r : ℝ) (z : E) : ℝ := if r < ‖z‖ then ‖z‖ ^ (-(d + 2 * s)) else 0

lemma ker_nonneg (s r : ℝ) (z : E) : 0 ≤ ker s r z := by
  unfold ker; split_ifs <;> positivity

lemma ker_measurable (s r : ℝ) : Measurable (ker s r : E → ℝ) := by
  unfold ker
  exact Measurable.ite (measurableSet_lt measurable_const measurable_norm) (by fun_prop) measurable_const

lemma ker_neg (s r : ℝ) (z : E) : ker s r (-z) = ker s r z := by simp [ker]

lemma truncated_eq (s r : ℝ) (u : E → ℝ) (x : E) : truncated s r u x = ∫ z, (u (x + z) - u x) * ker s r z := by
  rw [truncated, ← integral_indicator (measurableSet_lt measurable_const measurable_norm)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [indicator, mem_setOf_eq, ker]
  split_ifs with h
  · rw [Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]
  · simp

/-- The kernel along a ray. -/
lemma ker_ray (hd : 2 ≤ d) {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) (θ : sphere (0 : E) 1) :
    t ^ (d - 1) * ker s r (t • (θ : E)) = (Ioi r).indicator (fun t => t ^ (-1 - 2 * s)) t := by
  have hn : ‖t • (θ : E)‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, mem_sphere_zero_iff_norm.1 θ.2, mul_one]
  simp only [ker, hn, indicator, mem_Ioi]
  split_ifs
  · rw [← Real.rpow_natCast, ← Real.rpow_add ht, Nat.cast_sub (by omega)]; congr 1; push_cast; ring
  · simp

lemma ker_integrable (hd : 2 ≤ d) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) : Integrable (ker s r : E → ℝ) := by
  haveI := nontriv hd
  refine ⟨(ker_measurable s r).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => ker_nonneg s r z),
    polar_lintegral hd (ker_measurable s r).ennreal_ofReal]
  have hI : IntegrableOn (fun t : ℝ => t ^ (-1 - 2 * s)) (Ioi r) := integrableOn_Ioi_rpow_of_lt (by linarith) hr
  have e : ∀ θ : sphere (0 : E) 1, ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (d - 1)) *
      ENNReal.ofReal (ker s r (t • (θ : E))) = ∫⁻ t in Ioi r, ENNReal.ofReal (t ^ (-1 - 2 * s)) := fun θ => by
    have : ∀ t ∈ Ioi (0:ℝ), ENNReal.ofReal (t ^ (d - 1)) * ENNReal.ofReal (ker s r (t • (θ : E))) =
        (Ioi r).indicator (fun t => ENNReal.ofReal (t ^ (-1 - 2 * s))) t := fun t ht => by
      rw [← ENNReal.ofReal_mul (pow_nonneg (mem_Ioi.1 ht).le _), ker_ray hd hr ht]
      simp only [indicator]; split_ifs <;> simp
    rw [setLIntegral_congr_fun measurableSet_Ioi this, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hr.le)]
  simp only [e, lintegral_const]
  refine ENNReal.mul_lt_top ?_ (measure_lt_top _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hI ?_]
  · exact ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hr.trans ht).le _

/-- The profile. -/
noncomputable def pr (s τ : ℝ) (x : E) : ℝ := (max (τ - ‖x‖ ^ 2) 0) ^ (s - 1)

lemma pr_nonneg (s τ : ℝ) (x : E) : 0 ≤ pr s τ x := Real.rpow_nonneg (le_max_right _ _) _

lemma pr_measurable (s τ : ℝ) : Measurable (pr s τ : E → ℝ) := by unfold pr; fun_prop

lemma pr_line {s τ : ℝ} (x : E) (θ : sphere (0 : E) 1) (t : ℝ) :
    pr s τ (x + t • (θ : E)) = ml s (τ - ‖x‖ ^ 2) (inner ℝ x (θ : E)) t := by
  have h1 : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.1 θ.2
  have : ‖x + t • (θ : E)‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x (θ : E) * t + t ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, h1, mul_one, Real.norm_eq_abs, sq_abs]; ring
  rw [pr, ml, qd, this]; congr 2; ring

/-- **The profile is harmonic inside the ball**, with a bound uniform in `τ ≥ 1`. -/
lemma pr_bound (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {x : E} (hx : ‖x‖ < 1) :
    ∃ K r₀ : ℝ, 0 ≤ K ∧ 0 < r₀ ∧ ∀ τ r : ℝ, 1 ≤ τ → 0 < r → r < r₀ →
      Integrable (fun z => pr s τ (x + z) * ker s r z) ∧
      |∫ z, (pr s τ (x + z) - pr s τ x) * ker s r z| ≤ K * r ^ (2 - 2 * s) * pr s τ x := by
  haveI := nontriv hd
  have hx2 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  obtain ⟨K, r₀, hK, hr₀, H⟩ := line_bound hs hs1 (show 0 < 1 - ‖x‖ ^ 2 by linarith)
  set σ := (volume : Measure E).toSphere.real univ
  refine ⟨K / 2 * σ, r₀, by positivity, hr₀, ?_⟩
  intro τ r hτ hr hr'
  set κ := τ - ‖x‖ ^ 2 with hκd
  have hκ : 0 < κ := by linarith
  have hβ : ∀ θ : sphere (0 : E) 1, |inner ℝ x (θ : E)| ≤ 1 := fun θ => by
    have := abs_real_inner_le_norm x (θ : E)
    rw [mem_sphere_zero_iff_norm.1 θ.2, mul_one] at this; linarith
  have prx : pr s τ x = κ ^ (s - 1) := by rw [pr, max_eq_left hκ.le]
  have Ic : IntegrableOn (fun t : ℝ => t ^ (-1 - 2 * s)) (Ioi r) := integrableOn_Ioi_rpow_of_lt (by linarith) hr
  set c := ∫ t in Ioi r, t ^ (-1 - 2 * s)
  -- a uniform bound for the one-sided integrals
  have one : ∀ β : ℝ, |β| ≤ 1 → ∫ t in Ioi r, ml s κ β t * t ^ (-1 - 2 * s) ≤
      K * r ^ (2 - 2 * s) * κ ^ (s - 1) + 2 * κ ^ (s - 1) * c := fun β hβ => by
    obtain ⟨i1, b1⟩ := H κ β r (by linarith) hβ hr hr'
    obtain ⟨i2, -⟩ := H κ (-β) r (by linarith) (by rwa [abs_neg]) hr hr'
    have e1 := integral_add i1 i2
    have e2 := integral_sub (i1.add i2) (Ic.const_mul (2 * κ ^ (s - 1)))
    simp only [Pi.add_apply] at e1 e2
    have e3 : ∫ t in Ioi r, (ml s κ β t + ml s κ (-β) t - 2 * κ ^ (s - 1)) * t ^ (-1 - 2 * s) =
        (∫ t in Ioi r, ml s κ β t * t ^ (-1 - 2 * s)) + (∫ t in Ioi r, ml s κ (-β) t * t ^ (-1 - 2 * s)) -
          2 * κ ^ (s - 1) * c := by
      rw [← integral_const_mul, ← e1, ← e2]
      exact integral_congr_ae (ae_of_all _ fun t => by ring)
    rw [e3] at b1
    have p2 : 0 ≤ ∫ t in Ioi r, ml s κ (-β) t * t ^ (-1 - 2 * s) :=
      setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (ml_nonneg t) (Real.rpow_nonneg (hr.trans ht).le _)
    linarith [(abs_le.1 b1).2]
  set B := K * r ^ (2 - 2 * s) * κ ^ (s - 1) + 2 * κ ^ (s - 1) * c
  have hm : Measurable fun z : E => pr s τ (x + z) * ker s r z :=
    ((pr_measurable s τ).comp (measurable_const_add x)).mul (ker_measurable s r)
  have ray : ∀ (θ : sphere (0 : E) 1), ∀ t ∈ Ioi (0:ℝ), t ^ (d - 1) * (pr s τ (x + t • (θ : E)) * ker s r (t • (θ : E))) =
      (Ioi r).indicator (fun t => ml s κ (inner ℝ x (θ : E)) t * t ^ (-1 - 2 * s)) t := fun θ t ht => by
    rw [pr_line, mul_left_comm, ker_ray hd hr ht]
    simp only [indicator]; split_ifs <;> simp [hκd]
  have hint : Integrable fun z : E => pr s τ (x + z) * ker s r z := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => mul_nonneg (pr_nonneg _ _ _) (ker_nonneg _ _ _)),
      polar_lintegral hd hm.ennreal_ofReal]
    have : ∀ θ : sphere (0 : E) 1, ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (d - 1)) *
        ENNReal.ofReal (pr s τ (x + t • (θ : E)) * ker s r (t • (θ : E))) ≤ ENNReal.ofReal B := fun θ => by
      have e : ∀ t ∈ Ioi (0:ℝ), ENNReal.ofReal (t ^ (d - 1)) *
          ENNReal.ofReal (pr s τ (x + t • (θ : E)) * ker s r (t • (θ : E))) =
          (Ioi r).indicator (fun t => ENNReal.ofReal (ml s κ (inner ℝ x (θ : E)) t * t ^ (-1 - 2 * s))) t := fun t ht => by
        rw [← ENNReal.ofReal_mul (pow_nonneg (mem_Ioi.1 ht).le _), ray θ t ht]
        simp only [indicator]; split_ifs <;> simp
      rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hr.le),
        ← ofReal_integral_eq_lintegral_ofReal (H κ _ r (by linarith) (hβ θ) hr hr').1]
      · exact ENNReal.ofReal_le_ofReal (one _ (hβ θ))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (ml_nonneg t) (Real.rpow_nonneg (hr.trans ht).le _)
    refine (lintegral_mono this).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  refine ⟨hint, ?_⟩
  -- symmetrize
  let G : E → ℝ := fun z => (pr s τ (x + z) + pr s τ (x + -z) - 2 * pr s τ x) * ker s r z
  have hker := ker_integrable (d := d) hd hs hr
  have hint' : Integrable fun z : E => pr s τ (x + -z) * ker s r z := by
    refine hint.comp_neg.congr (ae_of_all _ fun z => ?_)
    simp only [ker_neg]
  have hG : Integrable G := by
    refine ((hint.add hint').sub (hker.const_mul (2 * pr s τ x))).congr (ae_of_all _ fun z => ?_)
    simp only [G, Pi.add_apply, Pi.sub_apply]; ring
  have hsymm : ∫ z, G z = 2 * ∫ z, (pr s τ (x + z) - pr s τ x) * ker s r z := by
    have a1 : Integrable fun z : E => (pr s τ (x + z) - pr s τ x) * ker s r z := by
      refine (hint.sub (hker.const_mul (pr s τ x))).congr (ae_of_all _ fun z => ?_)
      simp only [Pi.sub_apply]; ring
    have a2 := integral_neg_eq_self (fun z : E => (pr s τ (x + z) - pr s τ x) * ker s r z) volume
    have a3 := integral_add a1 a1.comp_neg
    rw [a2] at a3
    rw [two_mul, ← a3]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [G, ker_neg]; ring
  have hbound : |∫ z, G z| ≤ K * r ^ (2 - 2 * s) * κ ^ (s - 1) * σ := by
    rw [polar_integral hd hG, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const (ae_of_all _ fun θ => ?_)
    rw [Real.norm_eq_abs]
    have e : ∀ t ∈ Ioi (0:ℝ), t ^ (d - 1) * G (t • (θ : E)) = (Ioi r).indicator (fun t =>
        (ml s κ (inner ℝ x (θ : E)) t + ml s κ (-inner ℝ x (θ : E)) t - 2 * κ ^ (s - 1)) * t ^ (-1 - 2 * s)) t :=
      fun t ht => by
        have n : pr s τ (x + -(t • (θ : E))) = ml s κ (-inner ℝ x (θ : E)) t := by
          rw [← neg_smul, pr_line, ml, ml]; congr 2; simp only [qd, hκd]; ring
        simp only [G]
        rw [n, pr_line, mul_left_comm, ker_ray hd hr ht, prx]
        simp only [indicator]; split_ifs <;> simp [hκd]
    rw [setIntegral_congr_fun measurableSet_Ioi e, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.2 (Ioi_subset_Ioi hr.le)]
    exact (H κ _ r (by linarith) (hβ θ) hr hr').2
  rw [hsymm, abs_mul, abs_two] at hbound
  rw [← prx] at hbound; linarith

end FractionalBernoulli
