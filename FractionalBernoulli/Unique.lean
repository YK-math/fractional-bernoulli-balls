module

public import FractionalBernoulli.Super

@[expose] public section

/-!
# Maximum principle and uniqueness
-/

open MeasureTheory Filter Topology Set Metric Module

namespace FractionalBernoulli

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma ker_integral_pos (hd : 2 ≤ d) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) : 0 < ∫ z : E, ker s r z := by
  haveI := nontriv hd
  rw [integral_pos_iff_support_of_nonneg (fun z => ker_nonneg s r z) (ker_integrable hd hs hr)]
  have e : Function.support (ker s r : E → ℝ) = {z | r < ‖z‖} := by
    ext z
    simp only [Function.mem_support, ker, mem_setOf_eq, ne_eq, ite_eq_right_iff, Classical.not_imp]
    exact ⟨fun h => h.1, fun h => ⟨h, (Real.rpow_pos_of_pos (hr.trans h) _).ne'⟩⟩
  rw [e]
  refine (isOpen_lt continuous_const continuous_norm).measure_pos _ ?_
  obtain ⟨z, hz⟩ := NormedSpace.exists_lt_norm ℝ E r
  exact ⟨z, hz⟩

lemma truncated_sub (hd : 2 ≤ d) {s r M N : ℝ} (hs : 0 < s) (hr : 0 < r) {u v : E → ℝ} (hu : Continuous u)
    (hv : Continuous v) (hM : ∀ x, |u x| ≤ M) (hN : ∀ x, |v x| ≤ N) (x : E) :
    truncated s r (fun y => u y - v y) x = truncated s r u x - truncated s r v x := by
  rw [truncated_eq, truncated_eq, truncated_eq,
    ← integral_sub (diff_ker_integrable hd hs hr hu hM x) (diff_ker_integrable hd hs hr hv hN x)]
  exact integral_congr_ae (ae_of_all _ fun z => by ring)

lemma harmonic_sub (hd : 2 ≤ d) {s M N : ℝ} (hs : 0 < s) {u v : E → ℝ} (hu : Continuous u)
    (hv : Continuous v) (hM : ∀ x, |u x| ≤ M) (hN : ∀ x, |v x| ≤ N) {x : E} (h1 : FracHarmonicAt s u x)
    (h2 : FracHarmonicAt s v x) : FracHarmonicAt s (fun y => u y - v y) x := by
  have := Tendsto.sub h1 h2
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (truncated_sub hd hs hr hu hv hM hN x).symm

/-- **Maximum principle.** -/
lemma max_principle (hd : 2 ≤ d) {s M R : ℝ} (hs : 0 < s) (hR : 0 < R) {f : E → ℝ} {x₀ : E} (hf : Continuous f)
    (hM : ∀ x, |f x| ≤ M) (h0 : ∀ x ∉ ball x₀ R, f x = 0) (hh : ∀ x ∈ ball x₀ R, 0 < f x → FracHarmonicAt s f x)
    (x : E) : f x ≤ 0 := by
  by_contra hx
  rw [not_le] at hx
  obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall x₀ R).exists_isMaxOn ⟨x₀, mem_closedBall_self hR.le⟩ hf.continuousOn
  have hxb : x ∈ ball x₀ R := by
    by_contra h; rw [h0 x h] at hx; exact lt_irrefl _ hx
  have hy0 : 0 < f y := hx.trans_le (hmax (ball_subset_closedBall hxb))
  have hyb : y ∈ ball x₀ R := by
    by_contra h; rw [h0 y h] at hy0; exact lt_irrefl _ hy0
  have hle : ∀ z, f z ≤ f y := fun z => by
    by_cases hz : z ∈ ball x₀ R
    · exact hmax (ball_subset_closedBall hz)
    · rw [h0 z hz]; exact hy0.le
  have hk := ker_integral_pos (d := d) hd hs (show 0 < 2 * R by positivity)
  have bound : ∀ r ∈ Ioo 0 (2 * R), truncated s r f y ≤ -(f y * ∫ z : E, ker s (2 * R) z) := fun r hr => by
    rw [truncated_eq, ← integral_const_mul, ← integral_neg]
    refine integral_mono (diff_ker_integrable hd hs hr.1 hf hM y)
      ((ker_integrable hd hs (by positivity)).const_mul _).neg fun z => ?_
    simp only
    by_cases hz : 2 * R < ‖z‖
    · have hz0 : f (y + z) = 0 := by
        refine h0 _ fun h => ?_
        rw [mem_ball, dist_eq_norm] at h hyb
        have := norm_sub_le (y + z - x₀) (y - x₀)
        rw [show y + z - x₀ - (y - x₀) = z by abel] at this
        linarith
      rw [hz0, ker, ker, if_pos hz, if_pos (hr.2.trans hz)]
      linarith
    · have k0 : ker s (2 * R) z = 0 := if_neg hz
      rw [k0, mul_zero, neg_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hle (y + z)]) (ker_nonneg _ _ _)
  have lim := le_of_tendsto (hh y hyb hy0) (by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < 2 * R by positivity)] with r hr using bound r hr)
  nlinarith [mul_pos hy0 hk]

/-- **Uniqueness** of the potential for a given free boundary. -/
lemma solution_unique (hd : 2 ≤ d) {s R lam lam' ρ : ℝ} (hs : 0 < s) (hR : 0 < R) {x₀ : E} {u v : E → ℝ}
    (hu : IsSolution s x₀ R lam ρ u) (hv : IsSolution s x₀ R lam' ρ v) : u = v := by
  have ab : ∀ {w : E → ℝ} {l : ℝ}, IsSolution s x₀ R l ρ w → ∀ x, |w x| ≤ 1 := fun h x => by
    rw [abs_of_nonneg (h.mem_Icc x).1]; exact (h.mem_Icc x).2
  have key : ∀ {u v : E → ℝ} {l l' : ℝ}, IsSolution s x₀ R l ρ u → IsSolution s x₀ R l' ρ v → ∀ x, u x - v x ≤ 0 := by
    intro u v l l' hu hv
    refine max_principle hd (M := 1 + 1) (x₀ := x₀) hs hR (hu.continuous.sub hv.continuous)
      (fun x => (abs_sub _ _).trans (add_le_add (ab hu x) (ab hv x))) (fun x hx => ?_) fun x hx hp => ?_
    · rw [hu.eq_zero x hx, hv.eq_zero x hx, sub_zero]
    · have hx2 : x ∉ closedBall x₀ ρ := fun h => by
        rw [hu.eq_one x h, hv.eq_one x h, sub_self] at hp; exact lt_irrefl _ hp
      exact harmonic_sub hd hs hu.continuous hv.continuous (ab hu) (ab hv) (hu.harmonic x ⟨hx, hx2⟩)
        (hv.harmonic x ⟨hx, hx2⟩)
  funext x
  linarith [key hu hv x, key hv hu x]

end FractionalBernoulli
