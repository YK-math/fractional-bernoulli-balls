module

public import Mathlib

@[expose] public section

/-!
# The interior Bernoulli problem for the fractional Laplacian in a ball: concentric solutions

Let `0 < s < 1`, `d ≥ 2`, and let `B(x₀, R)` be a ball in `ℝ^d`. We consider balls `K` with centre `x₀`, strictly inside
`B(x₀, R)`, and continuous `u : ℝ^d → [0,1]` with `(-Δ)^s u = 0` between the two spheres, `u = 1` on the closure of `K`,
`u = 0` outside `B(x₀, R)`, and `(1 - u(P + h ν)) / h^s → lam` as `h ↓ 0` at every point `P` of the boundary of `K`.
There is `Λ > 0` such that the number of pairs `(K, u)` is `0`, `1` or `2` according to `lam < R^(-s) Λ`,
`lam = R^(-s) Λ` or `lam > R^(-s) Λ`.
-/

open MeasureTheory Filter Topology Metric

namespace FractionalBernoulli

variable {d : ℕ}

/-- The integral of `(u(x+z) - u(x)) / |z|^(d+2s)` over `|z| > r`. -/
noncomputable def truncated (s r : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z in {z : EuclideanSpace ℝ (Fin d) | r < ‖z‖}, (u (x + z) - u x) / ‖z‖ ^ (d + 2 * s)

/-- `(-Δ)^s u(x) = 0`: the principal value integral that defines the fractional Laplacian converges to `0`. -/
def FracHarmonicAt (s : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  Tendsto (fun r => truncated s r u x) (𝓝[>] 0) (𝓝 0)

/-- `u` solves the interior Bernoulli problem in the ball `B(x₀, R)` with free boundary the sphere of radius `ρ`
around `x₀` and level `lam`. -/
structure IsSolution (s : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (R lam ρ : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    Prop where
  continuous : Continuous u
  mem_Icc : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1
  harmonic : ∀ x ∈ ball x₀ R \ closedBall x₀ ρ, FracHarmonicAt s u x
  eq_one : ∀ x ∈ closedBall x₀ ρ, u x = 1
  eq_zero : ∀ x ∉ ball x₀ R, u x = 0
  normal : ∀ P ∈ sphere x₀ ρ,
    Tendsto (fun h : ℝ => (1 - u (P + h • (ρ⁻¹ • (P - x₀)))) / h ^ s) (𝓝[>] 0) (𝓝 lam)

/-- The pairs `(K, u)` where `K` is a ball with centre `x₀`, strictly inside `B(x₀, R)`, and `u` solves the interior
Bernoulli problem with level `lam`. -/
def concentricSolutions (s : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (R lam : ℝ) :
    Set (Set (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d) → ℝ)) :=
  {p | ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ p.1 = ball x₀ ρ ∧ IsSolution s x₀ R lam ρ p.2}

/-! ### The theorems -/

/-- **The coefficient at the inner sphere.** There is a function `Ψ` on `(0,1)`, depending only on `d` and `s`, such that
for `0 < ρ < R` a solution with inner radius `ρ` exists exactly for the level `lam = R^(-s) Ψ(ρ/R)`, and the function `u`
is unique. `Ψ` is positive, `x ↦ log Ψ(e^x)` is strictly convex on `x < 0`, and `Ψ` tends to infinity at `0` and at `1`. -/
theorem exists_normal_coefficient (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ Ψ : ℝ → ℝ,
      (∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R ρ lam : ℝ), 0 < ρ → ρ < R →
        ((∃ u, IsSolution s x₀ R lam ρ u) ↔ lam = R ^ (-s) * Ψ (ρ / R)) ∧
        ∀ (lam' : ℝ) (u v : EuclideanSpace ℝ (Fin d) → ℝ),
          IsSolution s x₀ R lam ρ u → IsSolution s x₀ R lam' ρ v → u = v) ∧
      (∀ a ∈ Set.Ioo (0 : ℝ) 1, 0 < Ψ a) ∧
      StrictConvexOn ℝ (Set.Iio 0) (fun x => Real.log (Ψ (Real.exp x))) ∧
      Tendsto Ψ (𝓝[>] 0) atTop ∧ Tendsto Ψ (𝓝[<] 1) atTop := by
  sorry

/-- **The number of concentric solutions.** There is `Λ > 0`, depending only on `d` and `s`, such that in every ball
`B(x₀, R)` the number of pairs `(K, u)`, `K` a ball with centre `x₀`, is `0` for `lam < R^(-s) Λ`, `1` for
`lam = R^(-s) Λ`, and `2` for `lam > R^(-s) Λ`. -/
theorem encard_concentricSolutions (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R lam : ℝ), 0 < R →
      (lam < R ^ (-s) * Λ → (concentricSolutions s x₀ R lam).encard = 0) ∧
      (lam = R ^ (-s) * Λ → (concentricSolutions s x₀ R lam).encard = 1) ∧
      (R ^ (-s) * Λ < lam → (concentricSolutions s x₀ R lam).encard = 2) := by
  sorry

end FractionalBernoulli
