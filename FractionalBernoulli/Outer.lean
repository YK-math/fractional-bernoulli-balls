module

public import FractionalBernoulli.Kelvin
public import FractionalBernoulli.Unique
public import FractionalBernoulli.Series

@[expose] public section

/-!
# The potential of two concentric balls
-/

open MeasureTheory Filter Topology Set Metric Module

namespace FractionalBernoulli

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {s p a : ℝ}

/-- The outer functions, as functions of `q = |x|²`. -/
noncomputable def ee (s p a : ℝ) (m : ℕ) (q : ℝ) : ℝ :=
  (min q (a ^ 2)) ^ m * (a ^ 2 / max q (a ^ 2)) ^ p * F s (p + m) (a ^ 2 / max q (a ^ 2))

lemma tq (ha : 0 < a) (q : ℝ) : 0 < a ^ 2 / max q (a ^ 2) ∧ a ^ 2 / max q (a ^ 2) ≤ 1 := by
  have h1 : 0 < a ^ 2 := by positivity
  have h2 : 0 < max q (a ^ 2) := lt_max_of_lt_right h1
  exact ⟨div_pos h1 h2, (div_le_one h2).2 (le_max_right _ _)⟩

lemma ee_mem (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (ha1 : a < 1) (m : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ ee s p a m q ∧ ee s p a m q ≤ 1 := by
  obtain ⟨t0, t1⟩ := tq ha q
  have m0 : 0 ≤ min q (a ^ 2) := le_min hq (by positivity)
  have m1 : min q (a ^ 2) ≤ 1 := (min_le_right _ _).trans (pow_le_one₀ ha.le ha1.le)
  have pm : 0 < p + m := by positivity
  have f0 := F_nonneg hs hs1 pm t0.le
  have r0 := Real.rpow_nonneg t0.le p
  exact ⟨by unfold ee; positivity, mul_le_one₀ (mul_le_one₀ (pow_le_one₀ m0 m1) r0 (Real.rpow_le_one t0.le t1 hp.le))
    f0 (F_le_one hs hs1 pm t0.le t1)⟩

lemma ee_continuous (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (m : ℕ) : Continuous (ee s p a m) := by
  have hm : ∀ q : ℝ, max q (a ^ 2) ≠ 0 := fun q => (lt_max_of_lt_right (show 0 < a ^ 2 by positivity)).ne'
  have ct : Continuous fun q : ℝ => a ^ 2 / max q (a ^ 2) := continuous_const.div (by fun_prop) hm
  unfold ee
  refine (Continuous.mul (by fun_prop) (ct.rpow_const fun q => Or.inr hp.le)).mul
    ((F_continuousOn hs hs1 (by positivity)).comp_continuous ct fun q => ⟨(tq ha q).1.le, (tq ha q).2⟩)

/-- The outer functions through the inner ones. -/
lemma ee_eq (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (m : ℕ) {q : ℝ} (hq : 0 < q) :
    ee s p a m q = a ^ (2 * m) * (a ^ 2 / q) ^ p * I s (p + m) (a ^ 2 / q) := by
  have pm : 0 < p + m := by positivity
  have h1 : 0 < a ^ 2 := by positivity
  rcases le_or_gt (a ^ 2) q with h | h
  · rw [ee, min_eq_right h, max_eq_left h, I, if_pos ((div_le_one hq).2 h), ← pow_mul]
  · have t0 : 0 < a ^ 2 / q := by positivity
    rw [ee, min_eq_left h.le, max_eq_right h.le, div_self h1.ne', Real.one_rpow, F_one hs hs1 pm, I,
      if_neg (not_le.2 ((one_lt_div hq).2 h)), mul_one, mul_one, Real.rpow_neg t0.le, Real.rpow_add t0,
      Real.rpow_natCast, div_pow, pow_mul]
    have := Real.rpow_pos_of_pos t0 p
    field_simp

noncomputable def outS (s p a : ℝ) (x : E) : ℝ := ∑' m, HH s p a m * ee s p a m (‖x‖ ^ 2)

/-- The potential. -/
noncomputable def sol (s p a : ℝ) (x : E) : ℝ := outS s p a x - innS s (GG s p a) (fun k => p + k) x

section

variable (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (ha1 : a < 1)

include hs hs1 hp ha ha1

lemma outS_term (m : ℕ) (x : E) : ‖HH s p a m * ee s p a m (‖x‖ ^ 2)‖ ≤ HH s p a m := by
  have h := ee_mem hs hs1 hp ha ha1 m (sq_nonneg ‖x‖)
  have H := (HH_props hs hs1 hp ha ha1).1 m
  rw [Real.norm_of_nonneg (mul_nonneg H h.1)]
  exact mul_le_of_le_one_right H h.2

lemma outS_continuous : Continuous (outS s p a : E → ℝ) :=
  continuous_tsum (fun m => ((ee_continuous hs hs1 hp ha m).comp (by fun_prop)).const_mul _)
    (HH_props hs hs1 hp ha ha1).2.1 fun m x => outS_term hs hs1 hp ha ha1 m x

lemma outS_abs (x : E) : |outS s p a x| ≤ ∑' m, HH s p a m :=
  tsum_of_norm_bounded (HH_props hs hs1 hp ha ha1).2.1.hasSum fun m => outS_term hs hs1 hp ha ha1 m x

lemma sol_continuous : Continuous (sol s p a : E → ℝ) := by
  obtain ⟨G0, GS, -⟩ := GG_props hs hs1 hp ha ha1
  exact (outS_continuous hs hs1 hp ha ha1).sub (innS_continuous hs hs1 (fun k => by positivity) G0 GS)

omit ha1 hs hs1 hp in
lemma sq_le_of {x : E} (h : a ≤ ‖x‖) : a ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ ha.le h 2

/-- `outS` outside the small ball. -/
lemma outS_outer {x : E} (h : a ≤ ‖x‖) : outS s p a x = ∑' k : ℕ, GG s p a k * (‖x‖ ^ 2) ^ (-(p + k)) := by
  have h2 := sq_le_of ha h
  rw [← outer_sum hs hs1 hp ha ha1 h2]
  refine tsum_congr fun m => ?_
  rw [ee, min_eq_right h2, max_eq_left h2, pow_mul]

lemma sol_eq_one {x : E} (h : ‖x‖ ≤ a) : sol s p a x = 1 := by
  have h2 : ‖x‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have h3 : ‖x‖ ^ 2 ≤ 1 := h2.trans (pow_le_one₀ ha.le ha1.le)
  have e1 : outS s p a x = ∑' m, HH s p a m * (‖x‖ ^ 2) ^ m := by
    refine tsum_congr fun m => ?_
    rw [ee, min_eq_left h2, max_eq_right h2, div_self (by positivity), Real.one_rpow,
      F_one hs hs1 (by positivity), mul_one, mul_one]
  have e2 : innS s (GG s p a) (fun k => p + k) x = ∑' k, GG s p a k * F s (p + k) (‖x‖ ^ 2) :=
    tsum_congr fun k => by rw [inn, I, if_pos h3]
  rw [sol, e1, e2, inner_sum hs hs1 hp ha ha1 (sq_nonneg _) h3]; ring

lemma sol_eq_zero {x : E} (h : 1 ≤ ‖x‖) : sol s p a x = 0 := by
  have h3 : 1 ≤ ‖x‖ ^ 2 := one_le_pow₀ h
  rw [sol, outS_outer hs hs1 hp ha ha1 (ha1.le.trans h), sub_eq_zero]
  refine tsum_congr fun k => ?_
  rw [inn, I_eq hs hs1 (by positivity), min_eq_right h3, max_eq_left h3, F_one hs hs1 (by positivity), one_mul]

/-- One minus the potential, as a series of nonnegative terms. -/
lemma one_sub_sol {x : E} (h : a ≤ ‖x‖) (h' : ‖x‖ ≤ 1) :
    HasSum (fun m => HH s p a m * ((‖x‖ ^ 2) ^ m * ((∫ t in Ioo (a ^ 2 / ‖x‖ ^ 2) 1, dens s (p + m) t) / Bt s (p + m))))
      (1 - sol s p a x) := by
  obtain ⟨H0, HS, -⟩ := HH_props hs hs1 hp ha ha1
  have h3 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h'
  have h2 := sq_le_of ha h
  have hq0 : 0 < ‖x‖ ^ 2 := lt_of_lt_of_le (by positivity) h2
  have e2 : innS s (GG s p a) (fun k => p + k) x = ∑' k, GG s p a k * F s (p + k) (‖x‖ ^ 2) :=
    tsum_congr fun k => by rw [inn, I, if_pos h3]
  have s1 : Summable fun j => HH s p a j * (‖x‖ ^ 2) ^ j :=
    HS.of_nonneg_of_le (fun j => mul_nonneg (H0 j) (pow_nonneg hq0.le j))
      fun j => mul_le_of_le_one_right (H0 j) (pow_le_one₀ hq0.le h3)
  have s2 : Summable fun m => HH s p a m * ee s p a m (‖x‖ ^ 2) :=
    Summable.of_norm_bounded HS fun m => outS_term hs hs1 hp ha ha1 m x
  have e : 1 - sol s p a x = ∑' j, HH s p a j * (‖x‖ ^ 2) ^ j - outS s p a x := by
    rw [sol, e2, inner_sum hs hs1 hp ha ha1 hq0.le h3]; ring
  rw [e]
  refine (s1.hasSum.sub s2.hasSum).congr_fun fun m => ?_
  have pm : 0 < p + m := by positivity
  have t0 : 0 < a ^ 2 / ‖x‖ ^ 2 := by positivity
  have t1 : a ^ 2 / ‖x‖ ^ 2 ≤ 1 := (div_le_one hq0).2 h2
  have hB := Bt_pos hs hs1 pm
  have split : Bt s (p + m) = (∫ t in Ioo 0 (a ^ 2 / ‖x‖ ^ 2), dens s (p + m) t) +
      ∫ t in Ioo (a ^ 2 / ‖x‖ ^ 2) 1, dens s (p + m) t := by
    have hi := dens_integrable hs pm
    have hi' : IntegrableOn (dens s (p + m)) (Ioc 0 1) := (integrableOn_Ioc_iff_integrableOn_Ioo).2 hi
    rw [Bt, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hi'.mono_set (Ioc_subset_Ioc_right t1)) (hi'.mono_set (Ioc_subset_Ioc_left t0.le)),
      Ioc_union_Ioc_eq_Ioc t0.le t1]
  have e3 : ∫ t in Ioo (a ^ 2 / ‖x‖ ^ 2) 1, dens s (p + m) t =
      Bt s (p + m) - ∫ t in Ioo 0 (a ^ 2 / ‖x‖ ^ 2), dens s (p + m) t := by linarith
  rw [e3, ee_eq hs hs1 hp ha m hq0, I, if_pos t1, F_eq hs hs1 pm t0 t1, Real.rpow_neg t0.le, Real.rpow_add t0,
    Real.rpow_natCast, div_pow, pow_mul]
  have := Real.rpow_pos_of_pos t0 p
  field_simp

lemma sol_mem (x : E) : sol s p a x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨H0, HS, -⟩ := HH_props hs hs1 hp ha ha1
  obtain ⟨G0, GS, -⟩ := GG_props hs hs1 hp ha ha1
  rcases le_total ‖x‖ a with h | h
  · rw [sol_eq_one hs hs1 hp ha ha1 h]; simp
  rcases le_total 1 ‖x‖ with h' | h'
  · rw [sol_eq_zero hs hs1 hp ha ha1 h']; simp
  have h2 := sq_le_of ha h
  have hq0 : 0 < ‖x‖ ^ 2 := lt_of_lt_of_le (by positivity) h2
  have h3 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h'
  constructor
  · rw [sol, sub_nonneg]
    have s2 : Summable fun m => HH s p a m * ee s p a m (‖x‖ ^ 2) :=
      Summable.of_norm_bounded HS fun m => outS_term hs hs1 hp ha ha1 m x
    -- summability of the reflected series
    have s3 : Summable fun k : ℕ => GG s p a k * (‖x‖ ^ 2) ^ (-(p + k)) := by
      by_contra hns
      have z : outS s p a x = 0 := by rw [outS_outer hs hs1 hp ha ha1 h, tsum_eq_zero_of_not_summable hns]
      have h00 : 1 ≤ HH s p a 0 := by
        rw [HH_eq hs hs1 hp ha ha1 0, if_pos rfl]
        linarith [show 0 ≤ ∑' k, GG s p a k * K2 s p k 0 from tsum_nonneg fun k =>
          mul_nonneg (G0 k) (K2_nonneg hs hs1 hp k 0)]
      have pos : 0 < HH s p a 0 * ee s p a 0 (‖x‖ ^ 2) := by
        refine mul_pos (by linarith) ?_
        have hp0 : 0 < p + (0:ℕ) := by simpa using hp
        have t0 := (tq ha (‖x‖ ^ 2)).1
        have : 0 < F s (p + (0:ℕ)) (a ^ 2 / max (‖x‖ ^ 2) (a ^ 2)) := by
          refine (C_zero_pos hs hs1 hp0).trans_le ?_
          have := (F_summable hs hs1 hp0 t0.le (tq ha (‖x‖ ^ 2)).2).le_tsum 0
            fun j _ => mul_nonneg (C_nonneg hs hs1 hp0 j) (pow_nonneg t0.le j)
          simpa [F] using this
        rw [ee, pow_zero, one_mul]
        exact mul_pos (Real.rpow_pos_of_pos t0 _) this
      have := s2.le_tsum 0 fun j _ => mul_nonneg (H0 j) (ee_mem hs hs1 hp ha ha1 j hq0.le).1
      rw [← outS, z] at this
      linarith
    rw [outS_outer hs hs1 hp ha ha1 h]
    refine (innS_summable hs hs1 (fun k => by positivity) G0 GS x).tsum_le_tsum (fun k => ?_) s3
    refine mul_le_mul_of_nonneg_left ((inn_le_one hs hs1 (by positivity) x).trans ?_) (G0 k)
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hq0 h3 (by have : 0 < p + k := by positivity
                                                                 linarith)
  · have := (one_sub_sol hs hs1 hp ha ha1 h h').nonneg fun m => mul_nonneg (H0 m) (mul_nonneg (by positivity)
      (div_nonneg (setIntegral_nonneg measurableSet_Ioo fun t ht =>
        dens_nonneg (lt_trans (by positivity) ht.1).le ht.2.le) (Bt_pos hs hs1 (by positivity)).le))
    linarith

end

lemma innS_isBigO (hs : 0 < s) (hs1 : s < 1) {g bb : ℕ → ℝ} (hb : ∀ k, 0 < bb k) (hg : ∀ k, 0 ≤ g k)
    (hS : Summable g) {y : E} (hy : ‖y‖ < 1) :
    (fun z => innS s g bb z - innS s g bb y) =O[𝓝 y] fun z => z - y := by
  have hy2 : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
  obtain ⟨S, hS1, hS2⟩ := exists_between hy2
  set L := ∑' k : ℕ, (k : ℝ) * S ^ (k - 1)
  have O1 : (fun z : E => ‖z‖ ^ 2 - ‖y‖ ^ 2) =O[𝓝 y] fun z => z - y :=
    (show DifferentiableAt ℝ (fun z : E => ‖z‖ ^ 2) y from (differentiable_id.norm_sq ℝ) y).isBigO_sub
  refine Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_bound ((∑' k, g k) * L) ?_) O1
  have hn : ∀ᶠ z : E in 𝓝 y, ‖z‖ ^ 2 < S :=
    (show Continuous fun z : E => ‖z‖ ^ 2 by fun_prop).tendsto y |>.eventually_lt_const hS1
  filter_upwards [hn] with z hz
  simp only [innS]
  rw [← (innS_summable hs hs1 hb hg hS z).tsum_sub (innS_summable hs hs1 hb hg hS y), mul_assoc, ← tsum_mul_right]
  refine tsum_of_norm_bounded (hS.mul_right _).hasSum fun k => ?_
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hg k)]
  refine mul_le_mul_of_nonneg_left ?_ (hg k)
  rw [inn, inn, I, I, if_pos (hz.trans hS2).le, if_pos hy2.le]
  exact F_lipschitz hs hs1 (hb k) hS2 (sq_nonneg _) hz.le (sq_nonneg _) hS1.le

/-- **The outer part is harmonic outside the small ball.** -/
lemma outS_harmonic (hd : 2 ≤ d) (hs : 0 < s) (hs1 : s < 1) (hpd : p = d / 2 - s) (ha : 0 < a) (ha1 : a < 1)
    {x : E} (hx : a < ‖x‖) : FracHarmonicAt s (outS s p a) x := by
  have hp : 0 < p := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    rw [hpd]; linarith
  obtain ⟨H0, HS, -⟩ := HH_props hs hs1 hp ha ha1
  have hR : 0 < ‖x‖ := ha.trans hx
  have hx0 : x ≠ 0 := norm_pos_iff.1 hR
  set c : ℕ → ℝ := fun m => HH s p a m * (a ^ (2 * m) * (a / ‖x‖) ^ (2 * p)) with hc
  set κ := a / ‖x‖ ^ 2 with hκ
  have κ0 : 0 < κ := by positivity
  have q1 : a / ‖x‖ < 1 := (div_lt_one hR).2 hx
  have cn : ∀ m, 0 ≤ c m := fun m => mul_nonneg (H0 m) (by positivity)
  have cle : ∀ m, c m ≤ HH s p a m := fun m => mul_le_of_le_one_right (H0 m)
    (mul_le_one₀ (pow_le_one₀ ha.le ha1.le) (by positivity) (Real.rpow_le_one (by positivity) q1.le (by positivity)))
  have cS : Summable c := HS.of_nonneg_of_le cn cle
  have bp : ∀ m : ℕ, 0 < p + m := fun m => by positivity
  have hκx : ‖κ • x‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg κ0.le, hκ]
    have : a / ‖x‖ ^ 2 * ‖x‖ = a / ‖x‖ := by field_simp
    rwa [this]
  refine kelvin hd hs hs1 hx0 (V := fun z => innS s c (fun m => p + m) (κ • z)) (M := ∑' m, HH s p a m)
    ((innS_continuous hs hs1 bp cn cS).comp (continuous_const_smul κ))
    (fun z => (innS_abs_le hs hs1 bp cn cS _).trans (cS.tsum_le_tsum cle HS)) ?_ ?_
    (outS_abs hs hs1 hp ha ha1) (outS_continuous hs hs1 hp ha ha1)
    (harmonic_scale κ0 (innS_harmonic hd hs hs1 bp cn cS hκx))
  · have h := (innS_isBigO hs hs1 bp cn cS hκx).comp_tendsto ((continuous_const_smul κ).tendsto x)
    refine h.trans ?_
    have : (fun z : E => z - κ • x) ∘ (fun z => κ • z) = fun z => κ • (z - x) := by
      funext z; simp [smul_sub]
    rw [this]
    exact (Asymptotics.isBigO_refl _ _).const_smul_left κ
  · intro z hz
    have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
    simp only [innS, outS]
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have n1 : ‖κ • iv x z‖ ^ 2 = a ^ 2 / ‖z‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg κ0.le, iv_norm, hκ]; field_simp
    have n2 : gf s x z * (a / ‖x‖) ^ (2 * p) = (a ^ 2 / ‖z‖ ^ 2) ^ p := by
      rw [gf, show (d - 2 * s : ℝ) = 2 * p by rw [hpd]; ring, ← Real.mul_rpow (by positivity) (by positivity),
        ← div_pow, ← Real.rpow_two, ← Real.rpow_mul (by positivity)]
      congr 1; field_simp
    rw [ee_eq hs hs1 hp ha m (by positivity), inn, n1, ← n2]; simp only [hc]; ring

lemma sol_harmonic (hd : 2 ≤ d) (hs : 0 < s) (hs1 : s < 1) (hpd : p = d / 2 - s) (ha : 0 < a) (ha1 : a < 1)
    {x : E} (hx : a < ‖x‖) (hx1 : ‖x‖ < 1) : FracHarmonicAt s (sol s p a) x := by
  have hp : 0 < p := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    rw [hpd]; linarith
  obtain ⟨G0, GS, -⟩ := GG_props hs hs1 hp ha ha1
  have bp : ∀ m : ℕ, 0 < p + m := fun m => by positivity
  exact harmonic_sub hd hs (outS_continuous hs hs1 hp ha ha1) (innS_continuous hs hs1 bp G0 GS)
    (outS_abs hs hs1 hp ha ha1) (innS_abs_le hs hs1 bp G0 GS) (outS_harmonic hd hs hs1 hpd ha ha1 hx)
    (innS_harmonic hd hs hs1 bp G0 GS hx1)

end FractionalBernoulli
