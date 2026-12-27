module

public import FractionalBernoulli.Super

@[expose] public section

/-!
# The Kelvin transform preserves harmonicity
-/

open MeasureTheory Filter Topology Set Metric Module EuclideanGeometry

namespace FractionalBernoulli

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Inversion in the sphere of radius `‖x‖` around the origin. -/
noncomputable def iv (x z : E) : E := inversion 0 ‖x‖ z

lemma iv_iv {x : E} (hx : x ≠ 0) (z : E) : iv x (iv x z) = z := inversion_inversion _ (norm_ne_zero_iff.2 hx) z

lemma iv_ne {x z : E} (hx : x ≠ 0) (hz : z ≠ 0) : iv x z ≠ 0 := by
  rw [iv, Ne, inversion_eq_center (norm_ne_zero_iff.2 hx)]; exact hz

lemma iv_norm (x z : E) : ‖iv x z‖ = ‖x‖ ^ 2 / ‖z‖ := by
  have := dist_inversion_center (0 : E) z ‖x‖
  simpa [iv, dist_zero_right] using this

lemma iv_self {x : E} : iv x x = x := inversion_of_mem_sphere (by simp)

lemma iv_dist {x z : E} (hx : x ≠ 0) (hz : z ≠ 0) : ‖iv x z - x‖ = ‖x‖ / ‖z‖ * ‖z - x‖ := by
  have h := dist_inversion_inversion (c := (0 : E)) hz hx ‖x‖
  have h1 : inversion (0 : E) ‖x‖ x = x := iv_self
  rw [h1, dist_zero_right, dist_zero_right, dist_eq_norm, dist_eq_norm] at h
  rw [iv, h]
  have := norm_ne_zero_iff.2 hx
  have := norm_ne_zero_iff.2 hz
  field_simp

/-- The kernel around `x`. -/
noncomputable def T (s : ℝ) (x z : E) : ℝ := ‖z - x‖ ^ (-(d + 2 * s))

lemma T_nonneg (s : ℝ) (x z : E) : 0 ≤ T s x z := Real.rpow_nonneg (norm_nonneg _) _

/-- The conformal factor. -/
noncomputable def gf (s : ℝ) (x z : E) : ℝ := (‖x‖ / ‖z‖) ^ (d - 2 * s)

/-- The complement of a ball around `x`. -/
def ext (x : E) (r : ℝ) : Set E := {z | r < ‖z - x‖} \ {0}

/-- The image of `ext` under the inversion. -/
def Dr (x : E) (r : ℝ) : Set E := {z | r * ‖z‖ < ‖x‖ * ‖z - x‖} \ {0}

lemma ext_meas (x : E) (r : ℝ) : MeasurableSet (ext x r) :=
  (measurableSet_lt measurable_const (by fun_prop)).diff (measurableSet_singleton _)

lemma Dr_meas (x : E) (r : ℝ) : MeasurableSet (Dr x r) :=
  (measurableSet_lt (by fun_prop) (by fun_prop)).diff (measurableSet_singleton _)

lemma iv_mem {x z : E} (hx : x ≠ 0) (hz : z ≠ 0) (r : ℝ) : iv x z ∈ ext x r ↔ z ∈ Dr x r := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  simp only [ext, Dr, mem_diff, mem_setOf_eq, mem_singleton_iff, iv_ne hx hz, hz, not_false_eq_true, and_true,
    iv_dist hx hz]
  rw [div_mul_eq_mul_div, lt_div_iff₀ hz']

lemma iv_image {x : E} (hx : x ≠ 0) (r : ℝ) : iv x '' Dr x r = ext x r := by
  ext y; constructor
  · rintro ⟨z, hz, rfl⟩; exact (iv_mem hx hz.2 r).2 hz
  · intro hy
    exact ⟨iv x y, (iv_mem hx (iv_ne hx hy.2) r).1 (by rwa [iv_iv hx]), iv_iv hx y⟩

lemma iv_deriv {x z : E} (hz : z ≠ 0) :
    ∃ A : E →L[ℝ] E, HasFDerivAt (iv x) A z ∧ |A.det| = (‖x‖ / ‖z‖) ^ (2 * d) := by
  refine ⟨_, hasFDerivAt_inversion (c := (0 : E)) (R := ‖x‖) hz, ?_⟩
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, finrank_euclideanSpace,
    Fintype.card_fin, abs_mul, dist_zero_right]
  have : |LinearMap.det (((ℝ ∙ (z - 0))ᗮ.reflection : E →L[ℝ] E) : E →ₗ[ℝ] E)| = 1 := by
    have h := Submodule.det_reflection (ℝ ∙ (z - 0))ᗮ
    have h2 : |LinearMap.det (ℝ ∙ (z - 0))ᗮ.reflection.toLinearMap| = 1 := by rw [h]; simp
    exact h2
  rw [this, mul_one, abs_of_nonneg (by positivity), pow_mul]

/-- The Jacobian against the kernel. -/
lemma jac {s : ℝ} {x z : E} (hx : x ≠ 0) (hz : z ≠ 0) :
    (‖x‖ / ‖z‖) ^ (2 * d) * T s x (iv x z) = gf s x z * T s x z := by
  have h1 : 0 < ‖x‖ / ‖z‖ := div_pos (norm_pos_iff.2 hx) (norm_pos_iff.2 hz)
  rw [T, iv_dist hx hz, Real.mul_rpow h1.le (norm_nonneg _), ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add h1,
    gf, T]
  congr 2; push_cast; ring

lemma change {s : ℝ} {x : E} (hx : x ≠ 0) (r : ℝ) (φ : E → ℝ) :
    ∫ y in ext x r, φ y * T s x y = ∫ z in Dr x r, φ (iv x z) * gf s x z * T s x z := by
  choose! A hA hdet using fun z (hz : z ≠ 0) => iv_deriv (x := x) hz
  rw [← iv_image hx r, integral_image_eq_integral_abs_det_fderiv_smul volume (Dr_meas x r)
    (fun z hz => (hA z hz.2).hasFDerivWithinAt) (fun a _ b _ h => by rw [← iv_iv hx a, h, iv_iv hx])]
  refine setIntegral_congr_fun (Dr_meas x r) fun z hz => ?_
  simp only [smul_eq_mul]
  rw [hdet z hz.2, mul_left_comm, jac hx hz.2, mul_assoc]

lemma change_int {s : ℝ} {x : E} (hx : x ≠ 0) (r : ℝ) (φ : E → ℝ) (h : IntegrableOn (fun y => φ y * T s x y) (ext x r)) :
    IntegrableOn (fun z => φ (iv x z) * gf s x z * T s x z) (Dr x r) := by
  choose! A hA hdet using fun z (hz : z ≠ 0) => iv_deriv (x := x) hz
  rw [← iv_image hx r, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (Dr_meas x r)
    (fun z hz => (hA z hz.2).hasFDerivWithinAt) (fun a _ b _ h => by rw [← iv_iv hx a, h, iv_iv hx])] at h
  refine h.congr_fun (fun z hz => ?_) (Dr_meas x r)
  simp only [smul_eq_mul]
  rw [hdet z hz.2, mul_left_comm, jac hx hz.2, mul_assoc]

lemma T_int (hd : 2 ≤ d) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (x : E) : IntegrableOn (T s x) (ext x r) := by
  have h := (ker_integrable (d := d) hd hs hr).comp_sub_right x
  refine (h.integrableOn (s := ext x r)).congr_fun (fun z hz => ?_) (ext_meas x r)
  simp only [ker, T]; exact if_pos hz.1

lemma truncated_ext (hd : 2 ≤ d) (s r : ℝ) (u : E → ℝ) (x : E) :
    truncated s r u x = ∫ y in ext x r, (u y - u x) * T s x y := by
  haveI := nontriv hd
  have h := integral_add_left_eq_self (μ := (volume : Measure E)) (fun y => (u y - u x) * ker s r (y - x)) x
  simp only [add_sub_cancel_left] at h
  rw [truncated_eq, h, ext, setIntegral_congr_set (diff_null_ae_eq_self (measure_singleton (0 : E)))]
  rw [← integral_indicator (measurableSet_lt measurable_const (by fun_prop))]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [indicator, mem_setOf_eq, ker, T]
  split_ifs <;> simp

/-- Volume of a thin shell times the kernel: the two truncations differ by `O(r^(2-2s))`. -/
lemma shell (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {x : E} (hx : x ≠ 0) {φ : E → ℝ}
    (hφ : φ =O[𝓝 x] fun z => z - x) (hi : ∀ r, 0 < r → IntegrableOn (fun z => φ z * T s x z) (ext x r)) :
    Tendsto (fun r => (∫ z in Dr x r, φ z * T s x z) - ∫ z in ext x r, φ z * T s x z) (𝓝[>] 0) (𝓝 0) := by
  haveI := nontriv hd
  have hR : 0 < ‖x‖ := norm_pos_iff.2 hx
  set R := ‖x‖ with hRd
  obtain ⟨L, hL, hO⟩ := hφ.exists_pos
  rw [Asymptotics.isBigOWith_iff, Metric.eventually_nhds_iff] at hO
  obtain ⟨δ, hδ, hO⟩ := hO
  set ω := (volume : Measure E).real (ball 0 1)
  let M : ℝ := L * 2 ^ (d + 2 * s - 1) * ((4 / R) * d * 2 ^ (d - 1) * ω)
  refine squeeze_zero_norm' ?_ (rpow_tendsto_zero (show 0 < 2 - 2 * s by linarith) (2 * M))
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min (R / 4) (δ / 2) by positivity)] with r hr
  have hr0 : 0 < r := hr.1
  have hr1 : r < R / 4 := hr.2.trans_le (min_le_left _ _)
  have hr2 : r < δ / 2 := hr.2.trans_le (min_le_right _ _)
  have hq : r / R < 1 / 4 := by rw [div_lt_iff₀ hR]; linarith
  have hq0 : 0 < r / R := by positivity
  let S : Set E := closedBall x (r * (1 + 2 * (r / R))) \ ball x (r * (1 - 2 * (r / R)))
  have tri : ∀ z : E, ‖z‖ ≤ R + ‖z - x‖ ∧ R ≤ ‖z‖ + ‖z - x‖ := fun z =>
    ⟨by have := norm_add_le x (z - x); rwa [add_sub_cancel] at this,
     by have := norm_sub_le z (z - x); rwa [sub_sub_cancel] at this⟩
  have sub1 : Dr x r \ ext x r ⊆ S := by
    rintro z ⟨⟨hz, hz0⟩, hz2⟩
    have h1 : ‖z - x‖ ≤ r := by
      by_contra h; exact hz2 ⟨not_le.1 h, hz0⟩
    have h2 := (tri z).2
    have h3 : r * (1 - 2 * (r / R)) ≤ ‖z - x‖ := by
      have : r * (R - r) < R * ‖z - x‖ :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) hr0.le) hz
      have h4 : R * (r * (1 - 2 * (r / R))) = r * (R - 2 * r) := by field_simp
      nlinarith
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm]; nlinarith
    · rw [mem_ball, dist_eq_norm]; exact not_lt.2 h3
  have sub2 : ext x r \ Dr x r ⊆ S := by
    rintro z ⟨⟨hz, hz0⟩, hz2⟩
    have hz : r < ‖z - x‖ := hz
    have h1 : R * ‖z - x‖ ≤ r * ‖z‖ := by
      by_contra h; exact hz2 ⟨not_le.1 h, hz0⟩
    have h2 := (tri z).1
    have h5 : R * ‖z - x‖ ≤ r * (R + ‖z - x‖) := h1.trans (mul_le_mul_of_nonneg_left h2 hr0.le)
    have h6 : ‖z - x‖ ≤ 2 * r := by nlinarith
    have h3 : ‖z - x‖ ≤ r * (1 + 2 * (r / R)) := by
      have h4 : R * (r * (1 + 2 * (r / R))) = r * (R + 2 * r) := by field_simp
      have h7 : R * ‖z - x‖ ≤ r * (R + 2 * r) := h5.trans (mul_le_mul_of_nonneg_left (by linarith) hr0.le)
      nlinarith
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm]; exact h3
    · rw [mem_ball, dist_eq_norm]; exact not_lt.2 (by nlinarith)
  have hSfin : volume S < ⊤ := (measure_mono diff_subset).trans_lt measure_closedBall_lt_top
  have hSvol : (volume : Measure E).real S ≤ (4 / R) * d * 2 ^ (d - 1) * ω * r ^ (d + 1) := by
    have hbb : ball x (r * (1 - 2 * (r / R))) ⊆ closedBall x (r * (1 + 2 * (r / R))) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by nlinarith))
    have v1 : (volume : Measure E).real (closedBall x (r * (1 + 2 * (r / R)))) = (r * (1 + 2 * (r / R))) ^ d * ω := by
      have := Measure.addHaar_real_closedBall (volume : Measure E) x (show 0 ≤ r * (1 + 2 * (r / R)) by positivity)
      rwa [finrank_euclideanSpace, Fintype.card_fin] at this
    have v2 : (volume : Measure E).real (ball x (r * (1 - 2 * (r / R)))) = (r * (1 - 2 * (r / R))) ^ d * ω := by
      have := Measure.addHaar_real_closedBall (volume : Measure E) x
        (show 0 ≤ r * (1 - 2 * (r / R)) from mul_nonneg hr0.le (by linarith))
      rw [measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball, ← measureReal_def] at this
      rwa [finrank_euclideanSpace, Fintype.card_fin] at this
    rw [measureReal_diff hbb measurableSet_ball measure_closedBall_lt_top.ne, v1, v2, ← sub_mul, mul_pow, mul_pow, ← mul_sub]
    have ω0 : 0 ≤ ω := measureReal_nonneg
    have pw : (1 + 2 * (r / R)) ^ d - (1 - 2 * (r / R)) ^ d ≤ 4 * (r / R) * d * 2 ^ (d - 1) := by
      have h := abs_pow_sub_pow_le (1 + 2 * (r / R)) (1 - 2 * (r / R)) d
      refine (le_abs_self _).trans (h.trans ?_)
      have e1 : |1 + 2 * (r / R) - (1 - 2 * (r / R))| = 4 * (r / R) := by
        rw [show 1 + 2 * (r / R) - (1 - 2 * (r / R)) = 4 * (r / R) by ring, abs_of_pos (by positivity)]
      rw [e1]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) ?_ _) (by positivity)
      refine max_le ?_ ?_ <;> rw [abs_le] <;> constructor <;> linarith
    calc r ^ d * ((1 + 2 * (r / R)) ^ d - (1 - 2 * (r / R)) ^ d) * ω
        ≤ r ^ d * (4 * (r / R) * d * 2 ^ (d - 1)) * ω := by gcongr
      _ = _ := by rw [pow_succ]; ring
  have hpt : ∀ z ∈ S, ‖φ z * T s x z‖ ≤ L * 2 ^ (d + 2 * s - 1) * r ^ (1 - (d + 2 * s)) := by
    rintro z ⟨hz1, hz2⟩
    rw [mem_closedBall, dist_eq_norm] at hz1
    rw [mem_ball, dist_eq_norm, not_lt] at hz2
    have t1 : r / 2 ≤ ‖z - x‖ := by nlinarith
    have t0 : 0 < ‖z - x‖ := by linarith
    have t2 : ‖z - x‖ < δ := by nlinarith
    have p1 := hO (y := z) (by rwa [dist_eq_norm])
    rw [norm_mul, Real.norm_of_nonneg (T_nonneg s x z)]
    calc ‖φ z‖ * T s x z ≤ L * ‖z - x‖ * T s x z := mul_le_mul_of_nonneg_right p1 (T_nonneg s x z)
      _ = L * ‖z - x‖ ^ (1 - (d + 2 * s)) := by
          rw [T, mul_assoc]; congr 1
          nth_rw 1 [← Real.rpow_one ‖z - x‖]
          rw [← Real.rpow_add t0]; congr 1
      _ ≤ L * (r / 2) ^ (1 - (d + 2 * s)) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) t1 ?_) hL.le
          have : (2:ℝ) ≤ d := by exact_mod_cast hd
          linarith
      _ = _ := by
          rw [Real.div_rpow hr0.le (by norm_num), show (d + 2 * s - 1 : ℝ) = -(1 - (d + 2 * s)) by ring,
            Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
          field_simp
  have hS2 : ∀ A : Set E, A ⊆ S → ‖∫ z in A, φ z * T s x z‖ ≤ M * r ^ (2 - 2 * s) := fun A hA => by
    refine (norm_setIntegral_le_of_norm_le_const ((measure_mono hA).trans_lt hSfin) fun z hz => hpt z (hA hz)).trans ?_
    have m1 : (volume : Measure E).real A ≤ (volume : Measure E).real S := measureReal_mono hA hSfin.ne
    refine (mul_le_mul_of_nonneg_left (m1.trans hSvol) (by positivity)).trans (le_of_eq ?_)
    have : r ^ (2 - 2 * s) = r ^ (1 - (d + 2 * s)) * r ^ (d + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr0]; congr 1; push_cast; ring
    rw [this]; simp only [M]; ring
  have Dsub : Dr x r ⊆ ext x (r / 2) := by
    rintro z ⟨hz, hz0⟩
    refine ⟨?_, hz0⟩
    have hz : r * ‖z‖ < R * ‖z - x‖ := hz
    show r / 2 < ‖z - x‖
    by_contra h
    rw [not_lt] at h
    have := (tri z).2
    nlinarith
  have iD : IntegrableOn (fun z => φ z * T s x z) (Dr x r) := (hi _ (half_pos hr0)).mono_set Dsub
  have s1 := integral_inter_add_diff (ext_meas x r) iD
  have s2 := integral_inter_add_diff (Dr_meas x r) (hi r hr0)
  rw [inter_comm] at s2
  rw [← s1, ← s2, add_sub_add_left_eq_sub]
  refine (norm_sub_le _ _).trans ?_
  linarith [hS2 _ sub1, hS2 _ sub2]

lemma gf_iv {s : ℝ} {x z : E} (hx : x ≠ 0) (hz : z ≠ 0) : gf s x (iv x z) * gf s x z = 1 := by
  have h1 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h2 : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [gf, gf, iv_norm, ← Real.mul_rpow (by positivity) (by positivity)]
  have : ‖x‖ / (‖x‖ ^ 2 / ‖z‖) * (‖x‖ / ‖z‖) = 1 := by field_simp
  rw [this, Real.one_rpow]

lemma ext_sub_Dr {x : E} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) : ext x r ⊆ Dr x (min r ‖x‖ / 2) := by
  rintro z ⟨hz, hz0⟩
  refine ⟨?_, hz0⟩
  have hz : r < ‖z - x‖ := hz
  have hR : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h2 : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by have := norm_add_le x (z - x); rwa [add_sub_cancel] at this
  have m0 : 0 < min r ‖x‖ := lt_min hr hR
  have m1 := min_le_left r ‖x‖
  have m2 := min_le_right r ‖x‖
  show min r ‖x‖ / 2 * ‖z‖ < ‖x‖ * ‖z - x‖
  have a1 : min r ‖x‖ / 2 * ‖z‖ ≤ min r ‖x‖ / 2 * (‖x‖ + ‖z - x‖) := mul_le_mul_of_nonneg_left h2 (by positivity)
  nlinarith

/-- **Kelvin transform.** -/
lemma kelvin (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {x : E} (hx : x ≠ 0) {V U : E → ℝ} {M : ℝ}
    (hV : Continuous V) (hM : ∀ z, |V z| ≤ M) (hL : (fun z => V z - V x) =O[𝓝 x] fun z => z - x)
    (hU : ∀ z, z ≠ 0 → U z = gf s x z * V (iv x z)) (hUb : ∀ z, |U z| ≤ M) (hUc : Continuous U)
    (hh : FracHarmonicAt s V x) : FracHarmonicAt s U x := by
  have hR : 0 < ‖x‖ := norm_pos_iff.2 hx
  have bint : ∀ {W : E → ℝ}, Continuous W → (∀ z, |W z| ≤ M) → ∀ r, 0 < r →
      IntegrableOn (fun z => (W z - W x) * T s x z) (ext x r) := fun {W} hW hWM r hr => by
    refine (T_int hd hs hr x).bdd_mul (c := M + M) (by fun_prop) (ae_of_all _ fun z => ?_)
    exact (norm_sub_le _ _).trans (add_le_add (hWM z) (hWM x))
  have gx : gf s x x = 1 := by rw [gf, div_self hR.ne', Real.one_rpow]
  have gint : ∀ r, 0 < r → IntegrableOn (fun z => gf s x z * T s x z) (Dr x r) := fun r hr => by
    have := change_int (s := s) hx r (fun _ => 1) (by simpa using T_int hd hs hr x)
    simpa using this
  have gint' : ∀ r, 0 < r → IntegrableOn (fun z => (1 - gf s x z) * T s x z) (ext x r) := fun r hr => by
    have h1 := (gint (min r ‖x‖ / 2) (by positivity)).mono_set (ext_sub_Dr hx hr)
    refine ((T_int hd hs hr x).sub h1).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.sub_apply]; ring
  have gO : (fun z => 1 - gf s x z) =O[𝓝 x] fun z => z - x := by
    have hdiff : DifferentiableAt ℝ (fun z : E => gf s x z) x := by
      unfold gf
      have h1 : DifferentiableAt ℝ (fun t : ℝ => (‖x‖ / t) ^ (d - 2 * s)) ‖x‖ :=
        DifferentiableAt.rpow_const (f := fun t : ℝ => ‖x‖ / t)
          (DifferentiableAt.fun_div (differentiableAt_const _) differentiableAt_id hR.ne') (Or.inl (div_pos hR hR).ne')
      exact h1.comp x ((contDiffAt_norm ℝ hx).differentiableAt (n := 1) (by norm_num))
    have := hdiff.isBigO_sub.neg_left
    simpa only [gx, neg_sub] using this
  have sV := shell hd hs hs1 hx hL (bint hV hM)
  have sg := shell hd hs hs1 hx gO gint'
  -- the antisymmetry of the conformal factor
  have anti : ∀ r, ∫ z in ext x r, (1 - gf s x z) * T s x z = -∫ z in Dr x r, (1 - gf s x z) * T s x z := fun r => by
    rw [change hx r (fun z => 1 - gf s x z), ← integral_neg]
    refine setIntegral_congr_fun (Dr_meas x r) fun z hz => ?_
    rw [sub_mul, gf_iv hx hz.2]; ring
  have N0 : Tendsto (fun r => ∫ z in Dr x r, (1 - gf s x z) * T s x z) (𝓝[>] 0) (𝓝 0) := by
    have := sg.const_mul (1 / 2)
    rw [mul_zero] at this
    refine this.congr fun r => ?_
    rw [anti r]; ring
  have V0 : Tendsto (fun r => ∫ z in Dr x r, (V z - V x) * T s x z) (𝓝[>] 0) (𝓝 0) := by
    have := sV.add hh
    rw [add_zero] at this
    refine this.congr fun r => ?_
    rw [truncated_ext hd]; ring
  have tot := V0.add (N0.const_mul (V x))
  rw [mul_zero, add_zero] at tot
  refine tot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < ‖x‖ / 4 by positivity)] with r hr
  have Dsub : Dr x r ⊆ ext x (r / 2) := by
    rintro z ⟨hz, hz0⟩
    refine ⟨?_, hz0⟩
    have hz : r * ‖z‖ < ‖x‖ * ‖z - x‖ := hz
    show r / 2 < ‖z - x‖
    by_contra h
    rw [not_lt] at h
    have : ‖x‖ ≤ ‖z‖ + ‖z - x‖ := by have := norm_sub_le z (z - x); rwa [sub_sub_cancel] at this
    nlinarith [hr.1, hr.2]
  have hr2 := half_pos hr.1
  rw [truncated_ext hd, change hx r (fun y => U y - U x), ← integral_const_mul,
    ← integral_add ((bint hV hM _ hr2).mono_set Dsub) (((gint' _ hr2).mono_set Dsub).const_mul _)]
  refine setIntegral_congr_fun (Dr_meas x r) fun z hz => ?_
  have u1 : U (iv x z) * gf s x z = V z := by
    rw [hU _ (iv_ne hx hz.2), iv_iv hx, mul_right_comm, gf_iv hx hz.2, one_mul]
  have u2 : U x = V x := by rw [hU x hx, gx, one_mul, iv_self]
  linear_combination (-T s x z) * u1 + (gf s x z * T s x z) * u2

end FractionalBernoulli
