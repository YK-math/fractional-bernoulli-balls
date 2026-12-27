module

public import Mathlib

@[expose] public section

/-!
# The interior Bernoulli problem for the fractional Laplacian: definitions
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

end FractionalBernoulli
