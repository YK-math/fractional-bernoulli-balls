module

public import FractionalBernoulli.Beta
public import FractionalBernoulli.Polar

@[expose] public section

/-!
# The inner functions `I_b(|x|²)` and their sums are harmonic in the unit ball
-/

open MeasureTheory Filter Topology Set Metric Module

namespace FractionalBernoulli

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {s b : ℝ}

lemma I_eq (hs : 0 < s) (hs1 : s < 1) (hb : 0 < b) (q : ℝ) : I s b q = F s b (min q 1) * (max q 1) ^ (-b) := by
  rw [I]; split_ifs with h
  · rw [min_eq_left h, max_eq_right h, Real.one_rpow, mul_one]
  · rw [min_eq_right (not_le.1 h).le, max_eq_left (not_le.1 h).le, F_one hs hs1 hb, one_mul]

lemma I_nonneg (hs : 0 < s) (hs1 : s < 1) (hb : 0 < b) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ I s b q := by
  rw [I_eq hs hs1 hb]
  exact mul_nonneg (F_nonneg hs hs1 hb (le_min hq zero_le_one)) (Real.rpow_nonneg (hq.trans (le_max_left _ _)) _)

lemma I_le_one (hs : 0 < s) (hs1 : s < 1) (hb : 0 < b) {q : ℝ} (hq : 0 ≤ q) : I s b q ≤ 1 := by
  rw [I_eq hs hs1 hb]
  exact mul_le_one₀ (F_le_one hs hs1 hb (le_min hq zero_le_one) (min_le_right _ _))
    (Real.rpow_nonneg (hq.trans (le_max_left _ _)) _)
    (Real.rpow_le_one_of_one_le_of_nonpos (le_max_right _ _) (by linarith))

/-- The inner function. -/
noncomputable def inn (s b : ℝ) (x : E) : ℝ := I s b (‖x‖ ^ 2)

lemma inn_nonneg (hs : 0 < s) (hs1 : s < 1) (hb : 0 < b) (x : E) : 0 ≤ inn s b x := I_nonneg hs hs1 hb (sq_nonneg _)
lemma inn_le_one (hs : 0 < s) (hs1 : s < 1) (hb : 0 < b) (x : E) : inn s b x ≤ 1 := I_le_one hs hs1 hb (sq_nonneg _)

lemma inn_continuous (hs : 0 < s) (hs1 : s < 1) (hb : 0 < b) : Continuous (inn s b : E → ℝ) := by
  have e : (inn s b : E → ℝ) = fun x => F s b (min (‖x‖ ^ 2) 1) * (max (‖x‖ ^ 2) 1) ^ (-b) :=
    funext fun x => I_eq hs hs1 hb _
  rw [e]
  refine Continuous.mul ((F_continuousOn hs hs1 hb).comp_continuous (by fun_prop)
    fun x => ⟨le_min (sq_nonneg _) zero_le_one, min_le_right _ _⟩) ?_
  exact Continuous.rpow_const (by fun_prop) fun x => Or.inl (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'

/-- A bounded continuous function is integrable against the truncated kernel. -/
lemma bdd_ker_integrable (hd : 2 ≤ d) (hs : 0 < s) {r M : ℝ} (hr : 0 < r) {u : E → ℝ} (hu : Continuous u)
    (hM : ∀ x, |u x| ≤ M) (x : E) : Integrable fun z : E => u (x + z) * ker s r z :=
  (ker_integrable hd hs hr).bdd_mul (c := M) (by fun_prop) (ae_of_all _ fun z => hM _)

lemma diff_ker_integrable (hd : 2 ≤ d) (hs : 0 < s) {r M : ℝ} (hr : 0 < r) {u : E → ℝ} (hu : Continuous u)
    (hM : ∀ x, |u x| ≤ M) (x : E) : Integrable fun z : E => (u (x + z) - u x) * ker s r z := by
  refine ((bdd_ker_integrable hd hs hr hu hM x).sub ((ker_integrable hd hs hr).const_mul (u x))).congr
    (ae_of_all _ fun z => ?_)
  simp only [Pi.sub_apply]; ring

/-- **The inner functions are harmonic in the unit ball**, uniformly in `b`. -/
lemma inn_bound (hd : 2 ≤ d) (hs : 0 < s) (hs1 : s < 1) {x : E} (hx : ‖x‖ < 1) :
    ∃ K r₀ : ℝ, 0 ≤ K ∧ 0 < r₀ ∧ ∀ b r : ℝ, 0 < b → 0 < r → r < r₀ →
      |truncated s r (inn s b) x| ≤ K * r ^ (2 - 2 * s) := by
  obtain ⟨K, r₀, hK, hr₀, H⟩ := pr_bound hd hs hs1 hx
  refine ⟨K, r₀, hK, hr₀, fun b r hb hr hr' => ?_⟩
  have hB := Bt_pos hs hs1 hb
  have sup : ∀ y : E, IntegrableOn (fun τ : ℝ => τ ^ (-b - s) * pr s τ y) (Ioi 1) ∧
      ∫ τ in Ioi (1:ℝ), τ ^ (-b - s) * pr s τ y = Bt s b * inn s b y := fun y =>
    I_superposition hs hs1 hb (sq_nonneg ‖y‖)
  have hker := ker_integrable (d := d) hd hs hr
  have hprm : Measurable fun p : E × ℝ => pr s p.2 (x + p.1) := by unfold pr; fun_prop
  have hprm' : Measurable fun p : E × ℝ => pr s p.2 x := by unfold pr; fun_prop
  have hkm : Measurable fun p : E × ℝ => ker s r p.1 := (ker_measurable s r).comp measurable_fst
  -- the two pieces of the double integral
  have f1 : Integrable (fun p : E × ℝ => p.2 ^ (-b - s) * pr s p.2 (x + p.1) * ker s r p.1)
      (volume.prod (volume.restrict (Ioi 1))) := by
    rw [integrable_prod_iff (by fun_prop)]
    refine ⟨ae_of_all _ fun z => (sup (x + z)).1.mul_const (ker s r z), ?_⟩
    refine ((bdd_ker_integrable hd hs hr (inn_continuous hs hs1 hb) (M := 1) (fun y => ?_) x).const_mul (Bt s b)).congr
      (ae_of_all _ fun z => ?_)
    · rw [abs_of_nonneg (inn_nonneg hs hs1 hb _)]; exact inn_le_one hs hs1 hb _
    · simp only
      rw [← mul_assoc, ← (sup (x + z)).2, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
      have : 0 < τ := one_pos.trans hτ
      exact (Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg this.le _) (pr_nonneg _ _ _))
        (ker_nonneg _ _ _))).symm
  have f2 : Integrable (fun p : E × ℝ => p.2 ^ (-b - s) * pr s p.2 x * ker s r p.1)
      (volume.prod (volume.restrict (Ioi 1))) := by
    refine (hker.mul_prod (sup x).1).congr (ae_of_all _ fun p => ?_)
    simp only; ring
  have f3 : Integrable (fun p : E × ℝ => p.2 ^ (-b - s) * ((pr s p.2 (x + p.1) - pr s p.2 x) * ker s r p.1))
      (volume.prod (volume.restrict (Ioi 1))) := by
    refine (f1.sub f2).congr (ae_of_all _ fun p => ?_)
    simp only [Pi.sub_apply]; ring
  have key : Bt s b * truncated s r (inn s b) x =
      ∫ τ in Ioi (1:ℝ), τ ^ (-b - s) * ∫ z, (pr s τ (x + z) - pr s τ x) * ker s r z := by
    have sw := integral_integral_swap (f := fun (z : E) (τ : ℝ) =>
      τ ^ (-b - s) * ((pr s τ (x + z) - pr s τ x) * ker s r z)) f3
    simp only [integral_const_mul] at sw
    rw [← sw, truncated_eq, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [← mul_assoc, mul_sub, ← (sup (x + z)).2, ← (sup x).2, ← integral_sub (sup (x + z)).1 (sup x).1,
      ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun τ => by ring)
  have bd : |Bt s b * truncated s r (inn s b) x| ≤ K * r ^ (2 - 2 * s) * (Bt s b * inn s b x) := by
    rw [key, ← (sup x).2, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((sup x).1.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have h0 : 0 ≤ τ ^ (-b - s) := Real.rpow_nonneg (one_pos.trans hτ).le _
    rw [norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs]
    calc _ ≤ τ ^ (-b - s) * (K * r ^ (2 - 2 * s) * pr s τ x) :=
          mul_le_mul_of_nonneg_left (H τ r (le_of_lt hτ) hr hr').2 h0
      _ = _ := by ring
  rw [abs_mul, abs_of_pos hB] at bd
  have h1 : K * r ^ (2 - 2 * s) * (Bt s b * inn s b x) ≤ Bt s b * (K * r ^ (2 - 2 * s)) := by
    have := mul_le_mul_of_nonneg_left (inn_le_one hs hs1 hb x)
      (show 0 ≤ K * r ^ (2 - 2 * s) * Bt s b by positivity)
    linarith
  exact le_of_mul_le_mul_left (bd.trans h1) hB

lemma rpow_tendsto_zero {e : ℝ} (he : 0 < e) (K : ℝ) : Tendsto (fun r : ℝ => K * r ^ e) (𝓝[>] 0) (𝓝 0) := by
  have : Tendsto (fun r : ℝ => r ^ e) (𝓝 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto
    rwa [Real.zero_rpow he.ne'] at this
  simpa using (this.mono_left nhdsWithin_le_nhds).const_mul K

/-- Sums of inner functions. -/
noncomputable def innS (s : ℝ) (g b : ℕ → ℝ) (x : E) : ℝ := ∑' k, g k * inn s (b k) x

section sums

variable {g : ℕ → ℝ} {bb : ℕ → ℝ}

lemma innS_term_abs (hs : 0 < s) (hs1 : s < 1) (hb : ∀ k, 0 < bb k) (hg : ∀ k, 0 ≤ g k) (k : ℕ) (x : E) :
    ‖g k * inn s (bb k) x‖ ≤ g k := by
  rw [Real.norm_of_nonneg (mul_nonneg (hg k) (inn_nonneg hs hs1 (hb k) x))]
  exact mul_le_of_le_one_right (hg k) (inn_le_one hs hs1 (hb k) x)

lemma innS_summable (hs : 0 < s) (hs1 : s < 1) (hb : ∀ k, 0 < bb k) (hg : ∀ k, 0 ≤ g k) (hS : Summable g) (x : E) :
    Summable fun k => g k * inn s (bb k) x :=
  Summable.of_norm_bounded hS fun k => innS_term_abs hs hs1 hb hg k x

lemma innS_continuous (hs : 0 < s) (hs1 : s < 1) (hb : ∀ k, 0 < bb k) (hg : ∀ k, 0 ≤ g k) (hS : Summable g) :
    Continuous (innS s g bb : E → ℝ) :=
  continuous_tsum (fun k => (inn_continuous hs hs1 (hb k)).const_mul _) hS
    fun k x => innS_term_abs hs hs1 hb hg k x

lemma innS_nonneg (hs : 0 < s) (hs1 : s < 1) (hb : ∀ k, 0 < bb k) (hg : ∀ k, 0 ≤ g k) (x : E) :
    0 ≤ innS s g bb x := tsum_nonneg fun k => mul_nonneg (hg k) (inn_nonneg hs hs1 (hb k) x)

lemma innS_abs_le (hs : 0 < s) (hs1 : s < 1) (hb : ∀ k, 0 < bb k) (hg : ∀ k, 0 ≤ g k) (hS : Summable g) (x : E) :
    |innS s g bb x| ≤ ∑' k, g k := by
  rw [abs_of_nonneg (innS_nonneg hs hs1 hb hg x)]
  exact (innS_summable hs hs1 hb hg hS x).tsum_le_tsum
    (fun k => mul_le_of_le_one_right (hg k) (inn_le_one hs hs1 (hb k) x)) hS

lemma innS_harmonic (hd : 2 ≤ d) (hs : 0 < s) (hs1 : s < 1) (hb : ∀ k, 0 < bb k) (hg : ∀ k, 0 ≤ g k)
    (hS : Summable g) {x : E} (hx : ‖x‖ < 1) : FracHarmonicAt s (innS s g bb) x := by
  obtain ⟨K, r₀, hK, hr₀, H⟩ := inn_bound hd hs hs1 hx
  refine squeeze_zero_norm' ?_ (rpow_tendsto_zero (show 0 < 2 - 2 * s by linarith) ((∑' k, g k) * K))
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  have hker := ker_integrable (d := d) hd hs hr.1
  have hle1 : ∀ k (y : E), |inn s (bb k) y| ≤ 1 := fun k y => by
    rw [abs_of_nonneg (inn_nonneg hs hs1 (hb k) y)]; exact inn_le_one hs hs1 (hb k) y
  have hi : ∀ k, Integrable fun z : E => g k * ((inn s (bb k) (x + z) - inn s (bb k) x) * ker s r z) := fun k =>
    (diff_ker_integrable hd hs hr.1 (inn_continuous hs hs1 (hb k)) (hle1 k) x).const_mul _
  have hsum : Summable fun k => ∫ z : E, ‖g k * ((inn s (bb k) (x + z) - inn s (bb k) x) * ker s r z)‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun z => norm_nonneg _) (fun k => ?_)
      (hS.mul_right (∫ z : E, ker s r z))
    rw [← integral_const_mul]
    refine integral_mono (hi k).norm (hker.const_mul _) fun z => ?_
    simp only
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hg k), Real.norm_of_nonneg (ker_nonneg s r z)]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (ker_nonneg s r z) ?_) (hg k)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [inn_nonneg hs hs1 (hb k) x, inn_nonneg hs hs1 (hb k) (x + z),
      inn_le_one hs hs1 (hb k) x, inn_le_one hs hs1 (hb k) (x + z)]
  have e := hasSum_integral_of_summable_integral_norm hi hsum
  have e2 : ∫ z : E, ∑' k, g k * ((inn s (bb k) (x + z) - inn s (bb k) x) * ker s r z) =
      truncated s r (innS s g bb) x := by
    rw [truncated_eq]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [innS]
    rw [← (innS_summable hs hs1 hb hg hS (x + z)).tsum_sub (innS_summable hs hs1 hb hg hS x), ← tsum_mul_right]
    exact tsum_congr fun k => by ring
  rw [e2] at e
  simp only [integral_const_mul, ← truncated_eq] at e
  rw [← e.tsum_eq]
  have hb2 : ∀ k, ‖g k * truncated s r (inn s (bb k)) x‖ ≤ g k * (K * r ^ (2 - 2 * s)) := fun k => by
    rw [norm_mul, Real.norm_of_nonneg (hg k)]
    exact mul_le_mul_of_nonneg_left (H _ r (hb k) hr.1 hr.2) (hg k)
  refine (tsum_of_norm_bounded (hS.mul_right _).hasSum hb2).trans (le_of_eq ?_)
  rw [tsum_mul_right]; ring

end sums

/-- Scaling. -/
lemma truncated_scale (s : ℝ) {c : ℝ} (hc : 0 < c) (r : ℝ) (u : E → ℝ) (x : E) :
    truncated s r (fun y => u (c • y)) x = c ^ (2 * s) * truncated s (c * r) u (c • x) := by
  rw [truncated_eq, truncated_eq]
  have h := Measure.integral_comp_smul (volume : Measure E) (fun z => (u (c • x + z) - u (c • x)) * ker s (c * r) z) c
  rw [finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (by positivity), smul_eq_mul] at h
  have e : ∀ z : E, (u (c • (x + z)) - u (c • x)) * ker s r z =
      c ^ (d + 2 * s) * ((u (c • x + c • z) - u (c • x)) * ker s (c * r) (c • z)) := fun z => by
    have k : ker s r z = c ^ (d + 2 * s) * ker s (c * r) (c • z) := by
      simp only [ker, norm_smul, Real.norm_of_nonneg hc.le, mul_lt_mul_iff_right₀ hc]
      split_ifs
      · rw [Real.mul_rpow hc.le (norm_nonneg _), ← mul_assoc, ← Real.rpow_add hc]; simp
      · simp
    rw [k, smul_add]; ring
  simp only [e]
  rw [integral_const_mul, h, ← mul_assoc]
  congr 1
  rw [Real.rpow_add hc, Real.rpow_natCast]
  field_simp

lemma harmonic_scale {s c : ℝ} (hc : 0 < c) {u : E → ℝ} {x : E} (h : FracHarmonicAt s u (c • x)) :
    FracHarmonicAt s (fun y => u (c • y)) x := by
  unfold FracHarmonicAt at *
  simp only [truncated_scale s hc]
  have t : Tendsto (fun r : ℝ => c * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun r : ℝ => c * r) (𝓝 0) (𝓝 (c * 0)) := (continuous_const_mul c).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hc hr
  simpa using (h.comp t).const_mul (c ^ (2 * s))

lemma harmonic_translate {s : ℝ} {u : E → ℝ} (x₀ : E) {x : E} (h : FracHarmonicAt s u (x - x₀)) :
    FracHarmonicAt s (fun y => u (y - x₀)) x := by
  unfold FracHarmonicAt truncated at *
  simpa only [add_sub_right_comm] using h

end FractionalBernoulli
