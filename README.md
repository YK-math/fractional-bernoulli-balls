# Concentric solutions of the interior Bernoulli problem for the fractional Laplacian in a ball

A Lean 4 proof that the interior Bernoulli problem for `(-Δ)^s` in a ball of `ℝ^d`, `d ≥ 2`, `0 < s < 1`, has exactly
0, 1 or 2 solutions **whose free boundary is a sphere with the same centre**.

## Result

Let `B(x₀, R)` be a ball in `ℝ^d`. A concentric solution with level `lam` is a pair `(K, u)` where `K = B(x₀, ρ)`,
`0 < ρ < R`, and `u : ℝ^d → [0, 1]` is continuous with

- `(-Δ)^s u = 0` at every point between the two spheres,
- `u = 1` on the closure of `K` and `u = 0` outside `B(x₀, R)`,
- `(1 - u(P + h ν)) / h^s → lam` as `h ↓ 0`, for every `P` on the boundary of `K` with outer normal `ν`.

The theorems are in the namespace `FractionalBernoulli`.

- `encard_concentricSolutions`. There is `Λ > 0`, depending only on `d` and `s`, such that the number of concentric
  solutions is `0` for `lam < R^(-s) Λ`, `1` for `lam = R^(-s) Λ`, and `2` for `lam > R^(-s) Λ`.
- `exists_normal_coefficient`. There is a function `Ψ` on `(0, 1)`, depending only on `d` and `s`, such that a solution
  with inner radius `ρ` exists exactly when `lam = R^(-s) Ψ(ρ/R)`, and `u` is then unique. The function `Ψ` is positive,
  `x ↦ log Ψ(e^x)` is strictly convex on `x < 0`, and `Ψ` tends to infinity at `0` and at `1`.

Nothing about Poisson kernels, regularity, or potential theory is assumed. The harmonicity of `u` is proved from the
principal value integral.

## What is not proved

T. Kulczycki and J. Wszoła ([doi:10.1007/s13348-023-00417-5](https://doi.org/10.1007/s13348-023-00417-5), Conjecture 5.2)
conjecture the count 0, 1, 2 for **all** connected open sets `K` with `C^1` boundary.
**This repository does not prove that conjecture.** It treats only balls `K` with centre `x₀`. That every solution is of this
form is claimed in the informal note (Sections 4 to 6) and is **not verified here**. The note also claims that the second
derivative of `log Ψ(e^x)` is positive; only strict convexity is proved here.

## Relation to earlier work

- The problem and the conjecture are due to Kulczycki and Wszoła.
- For an interval, the exact count was obtained earlier, in a
  [report of the Tencent Hyra project](https://github.com/Tencent-Hunyuan/Hyra-results) (1 December 2026) and by H. Wu and Z. Wang,
  [Exact multiplicity for the interior Bernoulli problem for the fractional Laplacian on an interval](https://doi.org/10.5281/zenodo.25469805)
  (21 December 2026). The idea of iterating Poisson integrals to obtain convexity is already in the latter, which
  leaves the case of balls open.

A limited search in December 2026 found no earlier proof for balls and no earlier Lean formalization. MathSciNet and zbMATH
were not searched, and one deleted Zenodo record on a related topic could not be read. This does not establish priority.

## Statements in Lean

| Lean | Meaning |
|---|---|
| `truncated s r u x` | the integral of `(u(x+z) - u(x)) / ‖z‖^(d+2s)` over `‖z‖ > r` |
| `FracHarmonicAt s u x` | `truncated s r u x → 0` as `r ↓ 0`, that is `(-Δ)^s u(x) = 0` |
| `IsSolution s x₀ R lam ρ u` | `u` is the function of a solution with `K = B(x₀, ρ)` |
| `concentricSolutions s x₀ R lam` | the set of pairs `(K, u)` |

The positive normalizing constant of `(-Δ)^s` is omitted. This does not change the equation, whose right-hand side is `0`.

## Method

- **Harmonic functions.** `(τ - |x|²)₊^(s-1)` satisfies the equation in the unit ball for `τ ≥ 1`, with a quantitative bound
  uniform in `τ`. This is an integral along lines. (`Line.lean`, `Polar.lean`)
- **Inner functions.** Superposition in `τ` gives a family `I_b(|x|²)` of incomplete Beta type, for every `b > 0`.
  (`Beta.lean`, `Super.lean`)
- **Outer functions.** The Kelvin transform preserves the equation. (`Kelvin.lean`)
- **The potential.** `u` is a difference of an outer and an inner series. The coefficients come from iterating two
  nonnegative matrices, and the boundary values are exact identities of power series. (`Series.lean`, `Outer.lean`)
- **Uniqueness.** A maximum principle for the principal value integral. (`Unique.lean`)
- **The normal limit** is a series in the inner radius `a` with nonnegative coefficients. (`Normal.lean`)
- **Convexity and count.** Each coefficient times any power of `a` is convex in `log a`. This gives strict convexity of
  `log Ψ(e^x)`. (`Convex.lean`, `Main.lean`)

## Files

- `Challenge.lean`: the definitions and the statements, for reading.
- `Solution.lean`: the same statements, proved from the development.
- `FractionalBernoulli/`: the development, using only Mathlib. `Main.lean` contains the theorems.
- `comparator.json`, `formalization.yaml`: verification settings and metadata.

The proofs use only the axioms `propext`, `Quot.sound`, and `Classical.choice`; `native_decide` is
not used.

## How this was produced

Author and maintainer: Yoshitsugu Kojima
([ORCID 0009-0001-7629-4055](https://orcid.org/0009-0001-7629-4055)).

The theorems and an informal proof were generated with the AI system Astra 6.3. Claude Opus 5.6
(Anthropic) completed the argument, wrote the Lean statements and proofs, and prepared this
repository. No human expert has reviewed the work, and it has not been peer reviewed.

## Licence

Apache-2.0. See `LICENSE`.
