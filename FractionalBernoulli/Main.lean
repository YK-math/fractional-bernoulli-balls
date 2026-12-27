module

public import FractionalBernoulli.Outer
public import FractionalBernoulli.Convex

@[expose] public section

/-!
# The theorems
-/

open MeasureTheory Filter Topology Set Metric Module

namespace FractionalBernoulli

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The potential for the balls `B(x₀, ρ)` and `B(x₀, R)`. -/
noncomputable def pot (s : ℝ) (x₀ : E) (R ρ : ℝ) (y : E) : ℝ := sol s (d / 2 - s) (ρ / R) (R⁻¹ • (y - x₀))

lemma pot_isSolution (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (x₀ : E) {R ρ : ℝ} (hρ : 0 < ρ) (hR : ρ < R) :
    IsSolution s x₀ R (R ^ (-s) * Psi s (d / 2 - s) (ρ / R)) ρ (pot s x₀ R ρ) := by
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) / 2 - s := by linarith
  have R0 : 0 < R := hρ.trans hR
  have a0 : 0 < ρ / R := by positivity
  have a1 : ρ / R < 1 := (div_lt_one R0).2 hR
  have nm : ∀ y : E, ‖R⁻¹ • (y - x₀)‖ = dist y x₀ / R := fun y => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), dist_eq_norm]; ring
  refine ⟨(sol_continuous hs hs1 hp a0 a1).comp (by fun_prop), fun x => sol_mem hs hs1 hp a0 a1 _, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_, fun P hP => ?_⟩
  · have h1 : FracHarmonicAt s (sol s (d / 2 - s) (ρ / R)) (R⁻¹ • (x - x₀)) := by
      refine sol_harmonic hd hs hs1 rfl a0 a1 ?_ ?_
      · rw [nm]; exact div_lt_div_of_pos_right (not_le.1 hx.2) R0
      · rw [nm, div_lt_one R0]; exact hx.1
    exact harmonic_translate (u := fun y => sol s (d / 2 - s) (ρ / R) (R⁻¹ • y)) x₀
      (harmonic_scale (inv_pos.2 R0) h1)
  · refine sol_eq_one hs hs1 hp a0 a1 ?_
    rw [nm]; exact div_le_div_of_nonneg_right hx R0.le
  · refine sol_eq_zero hs hs1 hp a0 a1 ?_
    rw [nm, one_le_div R0]; exact not_lt.1 hx
  · have t : Tendsto (fun h : ℝ => h / R) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun h : ℝ => h / R) (𝓝 0) (𝓝 (0 / R)) := (continuous_id.div_const R).tendsto 0
        rw [zero_div] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr using div_pos hr R0
    refine (((normal_lim hs hs1 hp a0 a1).comp t).const_mul (R ^ (-s))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show 0 < R - ρ by linarith)] with h hh
    have n2 : ‖R⁻¹ • (P + h • (ρ⁻¹ • (P - x₀)) - x₀)‖ = ρ / R + h / R := by
      have e : P + h • (ρ⁻¹ • (P - x₀)) - x₀ = (1 + h * ρ⁻¹) • (P - x₀) := by
        rw [add_smul, one_smul, mul_smul]; abel
      have h0 : 0 ≤ 1 + h * ρ⁻¹ := by have := hh.1; positivity
      have hP' : ‖P - x₀‖ = ρ := by rw [← dist_eq_norm]; exact hP
      rw [e, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg h0, hP']
      field_simp
    have le1 : ρ / R ≤ ‖R⁻¹ • (P + h • (ρ⁻¹ • (P - x₀)) - x₀)‖ := by
      rw [n2]; have := div_pos hh.1 R0; linarith
    have le2 : ‖R⁻¹ • (P + h • (ρ⁻¹ • (P - x₀)) - x₀)‖ ≤ 1 := by
      rw [n2, ← add_div, div_le_one R0]; linarith [hh.2]
    have key := (one_sub_sol hs hs1 hp a0 a1 le1 le2).tsum_eq
    rw [n2] at key
    simp only [Function.comp_apply]
    rw [key, pot, Real.div_rpow hh.1.le R0.le, Real.rpow_neg R0.le]
    have := Real.rpow_pos_of_pos R0 s
    have := Real.rpow_pos_of_pos hh.1 s
    field_simp

lemma lam_eq (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {x₀ : E} {R ρ lam : ℝ} (hρ : 0 < ρ) (hR : ρ < R)
    {u : E → ℝ} (hu : IsSolution s x₀ R lam ρ u) :
    lam = R ^ (-s) * Psi s (d / 2 - s) (ρ / R) ∧ u = pot s x₀ R ρ := by
  haveI := nontriv hd
  have hP := pot_isSolution hd hs hs1 x₀ hρ hR
  have e := solution_unique hd hs (hρ.trans hR) hu hP
  obtain ⟨P, hPm⟩ := NormedSpace.sphere_nonempty (x := x₀) (r := ρ) |>.2 hρ.le
  refine ⟨?_, e⟩
  subst e
  exact tendsto_nhds_unique (hu.normal P hPm) (hP.normal P hPm)

lemma ball_inj (hd : 2 ≤ d) (x₀ : E) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (h : ball x₀ r = ball x₀ r') : r = r' := by
  haveI := nontriv hd
  have key : ∀ {r r' : ℝ}, 0 < r → ball x₀ r = ball x₀ r' → r' ≤ r := fun {r r'} hr h => by
    by_contra hlt
    obtain ⟨P, hP⟩ := NormedSpace.sphere_nonempty (x := x₀) (r := r) |>.2 hr.le
    have h1 : P ∈ ball x₀ r' := by rw [mem_ball, mem_sphere.1 hP]; exact not_le.1 hlt
    rw [← h, mem_ball, mem_sphere.1 hP] at h1
    exact lt_irrefl _ h1
  exact le_antisymm (key hr' h.symm) (key hr h)

/-- **The potential of two concentric balls** and the coefficient at the inner sphere. -/
theorem exists_normal_coefficient (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ Ψ : ℝ → ℝ,
      (∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R ρ lam : ℝ), 0 < ρ → ρ < R →
        ((∃ u, IsSolution s x₀ R lam ρ u) ↔ lam = R ^ (-s) * Ψ (ρ / R)) ∧
        ∀ (lam' : ℝ) (u v : EuclideanSpace ℝ (Fin d) → ℝ), IsSolution s x₀ R lam ρ u → IsSolution s x₀ R lam' ρ v → u = v) ∧
      (∀ a ∈ Ioo (0 : ℝ) 1, 0 < Ψ a) ∧
      StrictConvexOn ℝ (Iio 0) (fun x => Real.log (Ψ (Real.exp x))) ∧
      Tendsto Ψ (𝓝[>] 0) atTop ∧ Tendsto Ψ (𝓝[<] 1) atTop := by
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) / 2 - s := by linarith
  refine ⟨Psi s (d / 2 - s), fun x₀ R ρ lam hρ hR => ⟨⟨?_, ?_⟩, fun lam' u v hu hv => ?_⟩,
    fun a ha => Psi_pos hs hs1 hp ha.1 ha.2, Psi_log_strict hs hs1 hp, Psi_atZero hs hs1 hp, Psi_atOne hs hs1 hp⟩
  · rintro ⟨u, hu⟩; exact (lam_eq hd hs hs1 hρ hR hu).1
  · rintro rfl; exact ⟨_, pot_isSolution hd hs hs1 x₀ hρ hR⟩
  · exact solution_unique hd hs (hρ.trans hR) hu hv

/-- **Exact number of concentric solutions.** -/
theorem encard_concentricSolutions (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R lam : ℝ), 0 < R →
      (lam < R ^ (-s) * Λ → (concentricSolutions s x₀ R lam).encard = 0) ∧
      (lam = R ^ (-s) * Λ → (concentricSolutions s x₀ R lam).encard = 1) ∧
      (R ^ (-s) * Λ < lam → (concentricSolutions s x₀ R lam).encard = 2) := by
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) / 2 - s := by linarith
  have pos : ∀ x < 0, 0 < Psi s (d / 2 - s) (Real.exp x) := fun x hx =>
    Psi_pos hs hs1 hp (Real.exp_pos x) (Real.exp_lt_one_iff.2 hx)
  have t0 : Tendsto (fun x => Real.log (Psi s (d / 2 - s) (Real.exp x))) atBot atTop := by
    refine Real.tendsto_log_atTop.comp ((Psi_atZero hs hs1 hp).comp ?_)
    exact tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_atBot, Eventually.of_forall fun x => Real.exp_pos x⟩
  have t1 : Tendsto (fun x => Real.log (Psi s (d / 2 - s) (Real.exp x))) (𝓝[<] 0) atTop := by
    refine Real.tendsto_log_atTop.comp ((Psi_atOne hs hs1 hp).comp ?_)
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := Real.continuous_exp.tendsto 0
      rw [Real.exp_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using Real.exp_lt_one_iff.2 hx
  obtain ⟨z, hz, H⟩ := count (Psi_log_strict hs hs1 hp) t0 t1
  refine ⟨Psi s (d / 2 - s) (Real.exp z), pos z hz, fun x₀ R lam hR => ?_⟩
  have Rs : 0 < R ^ (-s) := Real.rpow_pos_of_pos hR _
  -- the solutions correspond to the level set
  have im : concentricSolutions s x₀ R lam =
      (fun x => (ball x₀ (R * Real.exp x), pot s x₀ R (R * Real.exp x))) ''
        {x | x < 0 ∧ R ^ (-s) * Psi s (d / 2 - s) (Real.exp x) = lam} := by
    ext ⟨K, u⟩
    simp only [concentricSolutions, mem_setOf_eq, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨ρ, hρ, hρR, rfl, hu⟩
      obtain ⟨h1, h2⟩ := lam_eq hd hs hs1 hρ hρR hu
      have e : Real.exp (Real.log (ρ / R)) = ρ / R := Real.exp_log (by positivity)
      have e2 : R * (ρ / R) = ρ := by field_simp
      refine ⟨Real.log (ρ / R), ⟨Real.log_neg (by positivity) ((div_lt_one hR).2 hρR), ?_⟩, ?_, ?_⟩
      · rw [e]; exact h1.symm
      · rw [e, e2]
      · rw [e, e2]; exact h2.symm
    · rintro ⟨x, ⟨hx, rfl⟩, rfl, rfl⟩
      have h1 : 0 < R * Real.exp x := mul_pos hR (Real.exp_pos x)
      have h2 : R * Real.exp x < R := mul_lt_of_lt_one_right hR (Real.exp_lt_one_iff.2 hx)
      refine ⟨R * Real.exp x, h1, h2, rfl, ?_⟩
      have := pot_isSolution hd hs hs1 x₀ h1 h2
      rwa [mul_div_cancel_left₀ _ hR.ne'] at this
  have inj : InjOn (fun x => (ball x₀ (R * Real.exp x), pot s x₀ R (R * Real.exp x)))
      {x | x < 0 ∧ R ^ (-s) * Psi s (d / 2 - s) (Real.exp x) = lam} := fun x _ y _ h => by
    have := ball_inj hd x₀ (mul_pos hR (Real.exp_pos x)) (mul_pos hR (Real.exp_pos y)) (Prod.mk.inj h).1
    exact Real.exp_injective (mul_left_cancel₀ hR.ne' this)
  rw [im, inj.encard_image]
  rcases le_or_gt lam 0 with hl | hl
  · have hpz := mul_pos Rs (pos z hz)
    have em : {x | x < 0 ∧ R ^ (-s) * Psi s (d / 2 - s) (Real.exp x) = lam} = ∅ := by
      ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
      intro hx e; have := mul_pos Rs (pos x hx); linarith
    refine ⟨fun _ => by rw [em, encard_empty], fun h => ?_, fun h => ?_⟩ <;> linarith
  · have l0 : 0 < lam / R ^ (-s) := by positivity
    have lev : {x | x < 0 ∧ R ^ (-s) * Psi s (d / 2 - s) (Real.exp x) = lam} =
        {x | x < 0 ∧ Real.log (Psi s (d / 2 - s) (Real.exp x)) = Real.log (lam / R ^ (-s))} := by
      ext x; simp only [mem_setOf_eq]
      refine and_congr_right fun hx => ?_
      rw [Real.log_injOn_pos.eq_iff (pos x hx) l0, eq_div_iff Rs.ne', mul_comm]
    rw [lev]
    obtain ⟨h1, h2, h3⟩ := H (Real.log (lam / R ^ (-s)))
    refine ⟨fun h => ?_, fun h => h2 ?_, fun h => h3 ?_⟩
    · rw [h1, encard_empty]
      exact Real.log_lt_log l0 (by rwa [div_lt_iff₀ Rs, mul_comm])
    · rw [h, mul_div_cancel_left₀ _ Rs.ne']
    · exact Real.log_lt_log (pos z hz) (by rwa [lt_div_iff₀ Rs, mul_comm])

end FractionalBernoulli
