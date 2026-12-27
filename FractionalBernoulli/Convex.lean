module

public import FractionalBernoulli.Normal

@[expose] public section

/-!
# Strict logarithmic convexity and blow-up of the normal coefficient
-/

open Filter Topology Set

namespace FractionalBernoulli

/-- `f` times every exponential is convex on the negative half line. -/
def LC (f : ℝ → ℝ) : Prop := ∀ c : ℝ, ConvexOn ℝ (Iio 0) fun x => f x * Real.exp (c * x)

def SLC (f : ℝ → ℝ) : Prop := ∀ c : ℝ, StrictConvexOn ℝ (Iio 0) fun x => f x * Real.exp (c * x)

lemma exp_strict {c : ℝ} (hc : c ≠ 0) : StrictConvexOn ℝ (Iio 0) fun x => Real.exp (c * x) := by
  refine ⟨convex_Iio 0, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have h := strictConvexOn_exp.2 (mem_univ (c * x)) (mem_univ (c * y)) (fun h => hxy (mul_left_cancel₀ hc h)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rwa [show c * (a * x + b * y) = a * (c * x) + b * (c * y) by ring]

lemma exp_conv (c : ℝ) : ConvexOn ℝ (Iio 0) fun x => Real.exp (c * x) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using convexOn_const (1:ℝ) (convex_Iio (0:ℝ))
  · exact (exp_strict hc).convexOn

lemma LC_one : LC fun _ => 1 := fun c => by simpa using exp_conv c

lemma LC.congr {f g : ℝ → ℝ} (h : LC f) (e : ∀ x < 0, f x = g x) : LC g := fun c =>
  (h c).congr fun x hx => by simp only [e x hx]

lemma LC.const_mul {f : ℝ → ℝ} (h : LC f) {k : ℝ} (hk : 0 ≤ k) : LC fun x => k * f x := fun c => by
  have := (h c).smul hk
  simpa only [smul_eq_mul, mul_assoc] using this

lemma LC.mul_exp {f : ℝ → ℝ} (h : LC f) (l : ℝ) : LC fun x => f x * Real.exp (l * x) := fun c => by
  have := h (l + c)
  simpa only [add_mul, Real.exp_add, mul_assoc] using this

lemma tsum_convex {F : ℕ → ℝ → ℝ} (h : ∀ i, ConvexOn ℝ (Iio 0) (F i)) (hs : ∀ x < 0, Summable fun i => F i x) :
    ConvexOn ℝ (Iio 0) fun x => ∑' i, F i x := by
  refine ⟨convex_Iio 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hz : a • x + b • y ∈ Iio (0:ℝ) := convex_Iio 0 hx hy ha hb hab
  simp only [smul_eq_mul] at hz ⊢
  rw [← tsum_mul_left, ← tsum_mul_left, ← ((hs x hx).mul_left a).tsum_add ((hs y hy).mul_left b)]
  exact (hs _ hz).tsum_le_tsum (fun i => by simpa using (h i).2 hx hy ha hb hab)
    (((hs x hx).mul_left a).add ((hs y hy).mul_left b))

lemma tsum_strict {F : ℕ → ℝ → ℝ} (h : ∀ i, ConvexOn ℝ (Iio 0) (F i)) (hs : ∀ x < 0, Summable fun i => F i x)
    (i₀ : ℕ) (h0 : StrictConvexOn ℝ (Iio 0) (F i₀)) : StrictConvexOn ℝ (Iio 0) fun x => ∑' i, F i x := by
  refine ⟨convex_Iio 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hz : a • x + b • y ∈ Iio (0:ℝ) := convex_Iio 0 hx hy ha.le hb.le hab
  simp only [smul_eq_mul] at hz ⊢
  rw [← tsum_mul_left, ← tsum_mul_left, ← ((hs x hx).mul_left a).tsum_add ((hs y hy).mul_left b)]
  exact Summable.tsum_lt_tsum (i := i₀) (fun i => by simpa using (h i).2 hx hy ha.le hb.le hab)
    (by simpa using h0.2 hx hy hxy ha hb hab) (hs _ hz) (((hs x hx).mul_left a).add ((hs y hy).mul_left b))

lemma LC.tsum {F : ℕ → ℝ → ℝ} (h : ∀ i, LC (F i)) (hs : ∀ x < 0, Summable fun i => F i x) :
    LC fun x => ∑' i, F i x := fun c => by
  simp only [← tsum_mul_right]
  exact tsum_convex (fun i => h i c) fun x hx => (hs x hx).mul_right _

/-- Strict convexity of the logarithm. -/
lemma SLC.log {f : ℝ → ℝ} (h : SLC f) (hf : ∀ x < 0, 0 < f x) : StrictConvexOn ℝ (Iio 0) fun x => Real.log (f x) := by
  refine ⟨convex_Iio 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hz : a • x + b • y ∈ Iio (0:ℝ) := convex_Iio 0 hx hy ha.le hb.le hab
  have hd : x - y ≠ 0 := sub_ne_zero.2 hxy
  set c := -(Real.log (f x) - Real.log (f y)) / (x - y) with hc
  have e : Real.log (f x) + c * x = Real.log (f y) + c * y := by
    have : c * (x - y) = -(Real.log (f x) - Real.log (f y)) := by rw [hc]; field_simp
    linarith
  have k := (h c).2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at k hz ⊢
  have ex : f x * Real.exp (c * x) = Real.exp (Real.log (f x) + c * x) := by rw [Real.exp_add, Real.exp_log (hf x hx)]
  have ey : f y * Real.exp (c * y) = Real.exp (Real.log (f x) + c * x) := by
    rw [e, Real.exp_add, Real.exp_log (hf y hy)]
  have ez : f (a * x + b * y) * Real.exp (c * (a * x + b * y)) =
      Real.exp (Real.log (f (a * x + b * y)) + c * (a * x + b * y)) := by rw [Real.exp_add, Real.exp_log (hf _ hz)]
  rw [ex, ey, ez, ← add_mul, hab, one_mul, Real.exp_lt_exp] at k
  have e2 : Real.log (f y) = Real.log (f x) + c * x - c * y := by linarith
  have hb' : b = 1 - a := by linarith
  rw [e2]; subst hb'; nlinarith

section

variable {s p : ℝ}

lemma hh_LC (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (n m : ℕ) : LC fun x => hh s p (Real.exp x) n m := by
  induction n generalizing m with
  | zero =>
    simp only [hh]
    split_ifs
    · exact LC_one
    · simpa using LC_one.const_mul le_rfl
  | succ n ih =>
    have pr := fun (x : ℝ) (hx : x < 0) =>
      hh_props hs hs1 hp (Real.exp_pos x) (Real.exp_le_one_iff.2 hx.le) n
    have k3 : ∀ k, ∑' j, K2 s p k j ≤ 1 := fun k => (K2_hasSum hs hs1 hp k).tsum_eq.le
    have g : ∀ k, LC fun x => push (hh s p (Real.exp x) n) (K1 s p (Real.exp x)) k := fun k => by
      refine LC.tsum (F := fun m x => hh s p (Real.exp x) n m * K1 s p (Real.exp x) m k) (fun m => ?_) fun x hx =>
        (push_props (pr x hx).1 (pr x hx).2.1 (K1_nonneg hs hs1 hp (Real.exp_pos x))
          (K1_summable hs hs1 hp (Real.exp_pos x) (Real.exp_le_one_iff.2 hx.le))
          (K1_tsum_le hs hs1 hp (Real.exp_pos x) (Real.exp_le_one_iff.2 hx.le))).1 k
      refine (((ih m).mul_exp (2 * (p + m + k))).const_mul (C_nonneg hs hs1 (show 0 < p + m by positivity) k)).congr
        fun x _ => ?_
      rw [K1, ← Real.exp_mul, mul_comm x]; ring
    refine LC.tsum (F := fun k x => push (hh s p (Real.exp x) n) (K1 s p (Real.exp x)) k * K2 s p k m) (fun k => ?_)
      fun x hx => ?_
    · exact ((g k).const_mul (K2_nonneg hs hs1 hp k m)).congr fun x _ => mul_comm _ _
    · have q := gg_props hs hs1 hp (Real.exp_pos x) (Real.exp_le_one_iff.2 hx.le) n
      exact (push_props q.1 q.2.1 (K2_nonneg hs hs1 hp) (fun k => (K2_hasSum hs hs1 hp k).summable) k3).1 m

lemma HH_LC (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (m : ℕ) : LC fun x => HH s p (Real.exp x) m :=
  LC.tsum (F := fun n x => hh s p (Real.exp x) n m) (fun n => hh_LC hs hs1 hp n m) fun x hx =>
    (HH_props hs hs1 hp (Real.exp_pos x) (Real.exp_lt_one_iff.2 hx)).2.2 m

lemma hh_one_zero (a : ℝ) : hh s p a 1 0 = ∑' k : ℕ, K1 s p a 0 k * K2 s p k 0 := by
  simp only [hh]
  refine tsum_congr fun k => ?_
  congr 1
  rw [push, tsum_eq_single 0 fun m hm => by simp [hm]]; simp

lemma HH_zero_SLC (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) : SLC fun x => HH s p (Real.exp x) 0 := by
  intro c
  have hS : ∀ x < 0, Summable fun n => hh s p (Real.exp x) n 0 * Real.exp (c * x) := fun x hx =>
    ((HH_props hs hs1 hp (Real.exp_pos x) (Real.exp_lt_one_iff.2 hx)).2.2 0).mul_right _
  simp only [HH, ← tsum_mul_right]
  rcases eq_or_ne c 0 with rfl | hc
  · refine tsum_strict (F := fun n x => hh s p (Real.exp x) n 0 * Real.exp (0 * x))
      (fun n => hh_LC hs hs1 hp n 0 0) hS 1 ?_
    simp only [zero_mul, Real.exp_zero, mul_one, hh_one_zero]
    have k3 : ∀ k, ∑' j, K2 s p k j ≤ 1 := fun k => (K2_hasSum hs hs1 hp k).tsum_eq.le
    have ee : ∀ (k : ℕ) x, K1 s p (Real.exp x) 0 k * K2 s p k 0 =
        (C s (p + (0:ℕ)) k * K2 s p k 0) * Real.exp (2 * (p + (0:ℕ) + k) * x) := fun k x => by
      rw [K1, ← Real.exp_mul, mul_comm x]; ring
    have hp0 : 0 < p + (0:ℕ) := by simpa using hp
    refine tsum_strict (F := fun k x => K1 s p (Real.exp x) 0 k * K2 s p k 0) (fun k => ?_) (fun x hx => ?_) 0 ?_
    · simp only [ee]
      exact (exp_conv _).smul (mul_nonneg (C_nonneg hs hs1 hp0 k) (K2_nonneg hs hs1 hp k 0))
    · exact (push_props (K1_nonneg hs hs1 hp (Real.exp_pos x) 0)
        (K1_summable hs hs1 hp (Real.exp_pos x) (Real.exp_le_one_iff.2 hx.le) 0) (K2_nonneg hs hs1 hp)
        (fun k => (K2_hasSum hs hs1 hp k).summable) k3).1 0
    · simp only [ee]
      have hk : 0 < C s (p + (0:ℕ)) 0 * K2 s p 0 0 := mul_pos (C_zero_pos hs hs1 hp0) (C_zero_pos hs hs1 hp0)
      have hst := exp_strict (c := 2 * (p + (0:ℕ) + (0:ℕ))) (by simp [hp.ne'])
      refine ⟨convex_Iio 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
      have := mul_lt_mul_of_pos_left (hst.2 hx hy hxy ha hb hab) hk
      simp only [smul_eq_mul] at this ⊢
      linarith
  · refine tsum_strict (F := fun n x => hh s p (Real.exp x) n 0 * Real.exp (c * x))
      (fun n => hh_LC hs hs1 hp n 0 c) hS 0 ?_
    simpa [hh] using exp_strict hc

variable {a : ℝ}

lemma ell_pos (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (m : ℕ) : 0 < ell s p m := by
  have := Bt_pos (b := p + m) hs hs1 (by positivity)
  unfold ell; positivity

lemma ell_ge (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (m : ℕ) : ell s p 0 ≤ ell s p m := by
  have h1 := Bt_pos (b := p + m) hs hs1 (by positivity)
  have h2 : Bt s (p + m) ≤ Bt s (p + (0:ℕ)) := Bt_anti hs (by simpa using hp) (by simp)
  unfold ell; gcongr

lemma ell_le (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (m : ℕ) : ell s p m ≤ 2 ^ s / s * (p + m) := by
  have pm : 0 < p + m := by positivity
  have hB := Bt_pos hs hs1 pm
  have B1 : 1 / Bt s (p + m) ≤ p + m := by
    rw [one_div_le hB pm]; exact one_div_le_Bt hs hs1 pm
  have e : ell s p m = 2 ^ s / s * (1 / Bt s (p + m)) := by unfold ell; field_simp
  rw [e]; exact mul_le_mul_of_nonneg_left B1 (by positivity)

lemma Psi_summable (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (ha1 : a < 1) :
    Summable fun m => HH s p a m * (a ^ (2 * m) * (a ^ (-s) * ell s p m)) := by
  obtain ⟨H0, HS, -⟩ := HH_props hs hs1 hp ha ha1
  have a0 : 0 < a ^ (-s) := Real.rpow_pos_of_pos ha _
  have a2 : a ^ 2 < 1 := by nlinarith
  have h1 := summable_geometric_of_lt_one (sq_nonneg a) a2
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := a ^ 2) (by rwa [Real.norm_of_nonneg (sq_nonneg a)])
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (H0 m) (by have := ell_pos hs hs1 hp m; positivity)) (fun m => ?_)
    (((h1.mul_left p).add h2).mul_left ((∑' m, HH s p a m) * (a ^ (-s) * (2 ^ s / s))))
  have hM : 0 ≤ ∑' m, HH s p a m := tsum_nonneg H0
  calc _ ≤ (∑' m, HH s p a m) * (a ^ (2 * m) * (a ^ (-s) * (2 ^ s / s * (p + m)))) := by
        refine mul_le_mul (HS.le_tsum m fun j _ => H0 j) ?_ (by have := ell_pos hs hs1 hp m; positivity) hM
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ell_le hs hs1 hp m) a0.le) (by positivity)
    _ = _ := by rw [pow_mul]; simp only [pow_one]; ring

lemma HH_zero_ge (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (ha1 : a < 1) : 1 ≤ HH s p a 0 := by
  rw [HH_eq hs hs1 hp ha ha1 0, if_pos rfl]
  linarith [show 0 ≤ ∑' k, GG s p a k * K2 s p k 0 from tsum_nonneg fun k =>
    mul_nonneg ((GG_props hs hs1 hp ha ha1).1 k) (K2_nonneg hs hs1 hp k 0)]

lemma Psi_ge (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (ha1 : a < 1) :
    a ^ (-s) * ell s p 0 ≤ Psi s p a := by
  obtain ⟨H0, HS, -⟩ := HH_props hs hs1 hp ha ha1
  have h := (Psi_summable hs hs1 hp ha ha1).le_tsum 0 fun m _ =>
    mul_nonneg (H0 m) (by have := ell_pos hs hs1 hp m; positivity)
  have l0 := ell_pos hs hs1 hp 0
  refine le_trans ?_ h
  have := mul_le_mul_of_nonneg_right (HH_zero_ge hs hs1 hp ha ha1)
    (show 0 ≤ a ^ (2 * 0) * (a ^ (-s) * ell s p 0) by positivity)
  simpa using this

lemma Psi_pos (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (ha1 : a < 1) : 0 < Psi s p a :=
  lt_of_lt_of_le (by have := ell_pos hs hs1 hp 0; positivity) (Psi_ge hs hs1 hp ha ha1)

/-- **Strict log-convexity in the logarithmic radius.** -/
lemma Psi_log_strict (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) :
    StrictConvexOn ℝ (Iio 0) fun x => Real.log (Psi s p (Real.exp x)) := by
  refine SLC.log (f := fun x => Psi s p (Real.exp x)) (fun c => ?_) fun x hx =>
    Psi_pos hs hs1 hp (Real.exp_pos x) (Real.exp_lt_one_iff.2 hx)
  have e : ∀ (m : ℕ) (x : ℝ), HH s p (Real.exp x) m * (Real.exp x ^ (2 * m) * (Real.exp x ^ (-s) * ell s p m)) *
      Real.exp (c * x) = ell s p m * (HH s p (Real.exp x) m * Real.exp ((2 * m - s + c) * x)) := fun m x => by
    rw [← Real.exp_mul, ← Real.exp_nat_mul,
      show (2 * m - s + c) * x = ((2 * m : ℕ) : ℝ) * x + (x * -s + c * x) by push_cast; ring, Real.exp_add,
      Real.exp_add]
    ring
  simp only [Psi, ← tsum_mul_right]
  refine tsum_strict (F := fun m x => HH s p (Real.exp x) m *
    (Real.exp x ^ (2 * m) * (Real.exp x ^ (-s) * ell s p m)) * Real.exp (c * x)) (fun m => ?_)
    (fun x hx => (Psi_summable hs hs1 hp (Real.exp_pos x) (Real.exp_lt_one_iff.2 hx)).mul_right _) 0 ?_
  · simp only [e]
    exact (HH_LC hs hs1 hp m _).smul (ell_pos hs hs1 hp m).le
  · simp only [e]
    refine ⟨convex_Iio 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have := mul_lt_mul_of_pos_left ((HH_zero_SLC hs hs1 hp (2 * (0:ℕ) - s + c)).2 hx hy hxy ha hb hab)
      (ell_pos hs hs1 hp 0)
    simp only [smul_eq_mul] at this ⊢
    linarith

lemma Psi_atZero (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) : Tendsto (Psi s p) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun a : ℝ => a ^ (-s) * ell s p 0) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith : -s < 0)).atTop_mul_const (ell_pos hs hs1 hp 0)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [Ioo_mem_nhdsGT one_pos] with a ha using Psi_ge hs hs1 hp ha.1 ha.2

lemma K1_mono (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (ha1 : a ≤ 1) (m k : ℕ) :
    K1 s p a m k ≤ K1 s p 1 m k := by
  unfold K1
  refine mul_le_mul_of_nonneg_left ?_ (C_nonneg hs hs1 (by positivity) k)
  rw [Real.one_rpow]; exact Real.rpow_le_one ha.le ha1 (by positivity)

lemma gg_mono_of (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (ha1 : a ≤ 1) (n : ℕ)
    (h : ∀ m, hh s p a n m ≤ hh s p 1 n m) (k : ℕ) : gg s p a n k ≤ gg s p 1 n k := by
  have h1 := hh_props hs hs1 hp ha ha1 n
  have h2 := hh_props hs hs1 hp one_pos le_rfl n
  exact ((push_props h1.1 h1.2.1 (K1_nonneg hs hs1 hp ha) (K1_summable hs hs1 hp ha ha1)
    (K1_tsum_le hs hs1 hp ha ha1)).1 k).tsum_le_tsum
    (fun m => mul_le_mul (h m) (K1_mono hs hs1 hp ha ha1 m k) (K1_nonneg hs hs1 hp ha m k) (h2.1 m))
    ((push_props h2.1 h2.2.1 (K1_nonneg hs hs1 hp one_pos) (K1_summable hs hs1 hp one_pos le_rfl)
      (K1_tsum_le hs hs1 hp one_pos le_rfl)).1 k)

lemma hh_mono (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (ha1 : a ≤ 1) (n m : ℕ) :
    hh s p a n m ≤ hh s p 1 n m := by
  induction n generalizing m with
  | zero => exact le_rfl
  | succ n ih =>
    have k3 : ∀ k, ∑' j, K2 s p k j ≤ 1 := fun k => (K2_hasSum hs hs1 hp k).tsum_eq.le
    have q1 := gg_props hs hs1 hp ha ha1 n
    have q2 := gg_props hs hs1 hp one_pos le_rfl n
    exact ((push_props q1.1 q1.2.1 (K2_nonneg hs hs1 hp) (fun k => (K2_hasSum hs hs1 hp k).summable) k3).1 m).tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_right (gg_mono_of hs hs1 hp ha ha1 n ih k) (K2_nonneg hs hs1 hp k m))
      ((push_props q2.1 q2.2.1 (K2_nonneg hs hs1 hp) (fun k => (K2_hasSum hs hs1 hp k).summable) k3).1 m)

lemma hh_tendsto (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (n m : ℕ) :
    Tendsto (fun a => hh s p a n m) (𝓝[<] 1) (𝓝 (hh s p 1 n m)) := by
  have ev : ∀ᶠ a in 𝓝[<] (1:ℝ), a ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT one_pos
  induction n generalizing m with
  | zero => exact tendsto_const_nhds
  | succ n ih =>
    have k3 : ∀ k, ∑' j, K2 s p k j ≤ 1 := fun k => (K2_hasSum hs hs1 hp k).tsum_eq.le
    have h2 := hh_props hs hs1 hp one_pos le_rfl n
    have q2 := gg_props hs hs1 hp one_pos le_rfl n
    have g : ∀ k, Tendsto (fun a => gg s p a n k) (𝓝[<] 1) (𝓝 (gg s p 1 n k)) := fun k => by
      refine tendsto_tsum_of_dominated_convergence (bound := fun m => hh s p 1 n m * K1 s p 1 m k)
        ((push_props h2.1 h2.2.1 (K1_nonneg hs hs1 hp one_pos) (K1_summable hs hs1 hp one_pos le_rfl)
          (K1_tsum_le hs hs1 hp one_pos le_rfl)).1 k) (fun m => (ih m).mul ?_) ?_
      · refine Tendsto.const_mul _ ?_
        exact ((Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)).tendsto).mono_left nhdsWithin_le_nhds
      · filter_upwards [ev] with a ha m
        have h1 := hh_props hs hs1 hp ha.1 ha.2.le n
        rw [Real.norm_of_nonneg (mul_nonneg (h1.1 m) (K1_nonneg hs hs1 hp ha.1 m k))]
        exact mul_le_mul (hh_mono hs hs1 hp ha.1 ha.2.le n m) (K1_mono hs hs1 hp ha.1 ha.2.le m k)
          (K1_nonneg hs hs1 hp ha.1 m k) (h2.1 m)
    refine tendsto_tsum_of_dominated_convergence (bound := fun k => gg s p 1 n k * K2 s p k m)
      ((push_props q2.1 q2.2.1 (K2_nonneg hs hs1 hp) (fun k => (K2_hasSum hs hs1 hp k).summable) k3).1 m)
      (fun k => (g k).mul_const _) ?_
    filter_upwards [ev] with a ha k
    have q1 := gg_props hs hs1 hp ha.1 ha.2.le n
    change ‖gg s p a n k * K2 s p k m‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (q1.1 k) (K2_nonneg hs hs1 hp k m))]
    exact mul_le_mul_of_nonneg_right (gg_mono_of hs hs1 hp ha.1 ha.2.le n (hh_mono hs hs1 hp ha.1 ha.2.le n) k)
      (K2_nonneg hs hs1 hp k m)

lemma hh_one_sum (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (n : ℕ) : ∑' m, hh s p 1 n m = 1 := by
  induction n with
  | zero => simpa [hh] using (hasSum_ite_eq 0 (1:ℝ)).tsum_eq
  | succ n ih =>
    have k3 : ∀ k, ∑' j, K2 s p k j ≤ 1 := fun k => (K2_hasSum hs hs1 hp k).tsum_eq.le
    have h2 := hh_props hs hs1 hp one_pos le_rfl n
    have q2 := gg_props hs hs1 hp one_pos le_rfl n
    have e1 := (push_props q2.1 q2.2.1 (K2_nonneg hs hs1 hp) (fun k => (K2_hasSum hs hs1 hp k).summable) k3).2.2
    have e2 := (push_props h2.1 h2.2.1 (K1_nonneg hs hs1 hp one_pos) (K1_summable hs hs1 hp one_pos le_rfl)
      (K1_tsum_le hs hs1 hp one_pos le_rfl)).2.2
    have e3 : ∀ m, ∑' k, K1 s p 1 m k = 1 := fun m => by
      simp only [K1, Real.one_rpow, mul_one]; exact (K2_hasSum hs hs1 hp m).tsum_eq
    simp only [e3, mul_one, ih] at e2
    simp only [(K2_hasSum hs hs1 hp _).tsum_eq, mul_one] at e1
    exact e1.trans e2

lemma Psi_atOne (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) : Tendsto (Psi s p) (𝓝[<] 1) atTop := by
  have l0 := ell_pos hs hs1 hp 0
  have ev : ∀ᶠ a in 𝓝[<] (1:ℝ), a ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT one_pos
  have half : ∀ n, ∀ᶠ a in 𝓝[<] (1:ℝ), 1 / 2 ≤ ∑' m, hh s p a n m * a ^ (2 * m) := fun n => by
    have h2 := hh_props hs hs1 hp one_pos le_rfl n
    have hs2 := h2.2.1.hasSum
    rw [hh_one_sum hs hs1 hp n] at hs2
    obtain ⟨F, hF⟩ := (hs2.eventually_const_lt (show (1/2:ℝ) < 1 by norm_num)).exists
    have t : Tendsto (fun a : ℝ => ∑ m ∈ F, hh s p a n m * a ^ (2 * m)) (𝓝[<] 1) (𝓝 (∑ m ∈ F, hh s p 1 n m * 1 ^ (2 * m))) :=
      tendsto_finsetSum _ fun m _ => (hh_tendsto hs hs1 hp n m).mul
        (((continuous_pow (2 * m)).tendsto 1).mono_left nhdsWithin_le_nhds)
    simp only [one_pow, mul_one] at t
    filter_upwards [t.eventually_const_lt hF, ev] with a h1 ha
    have hp1 := hh_props hs hs1 hp ha.1 ha.2.le n
    refine h1.le.trans (Summable.sum_le_tsum F (fun m _ => mul_nonneg (hp1.1 m) (by have := ha.1; positivity)) ?_)
    exact hp1.2.1.of_nonneg_of_le (fun m => mul_nonneg (hp1.1 m) (by have := ha.1; positivity))
      fun m => mul_le_of_le_one_right (hp1.1 m) (pow_le_one₀ ha.1.le ha.2.le)
  rw [tendsto_atTop]
  intro B
  obtain ⟨N, hN⟩ := exists_nat_ge (B / (ell s p 0 / 2))
  rw [div_le_iff₀ (by positivity)] at hN
  filter_upwards [(Filter.eventually_all_finset (Finset.range N)).2 fun n _ => half n, ev] with a h ha
  obtain ⟨H0, HS, Hs⟩ := HH_props hs hs1 hp ha.1 ha.2
  have hq := hh_props hs hs1 hp ha.1 ha.2.le
  have pw : ∀ m : ℕ, 0 ≤ a ^ (2 * m) := fun m => by have := ha.1; positivity
  have pw1 : ∀ m : ℕ, a ^ (2 * m) ≤ 1 := fun m => pow_le_one₀ ha.1.le ha.2.le
  have r1 : ∀ n, Summable fun m => hh s p a n m * a ^ (2 * m) := fun n =>
    (hq n).2.1.of_nonneg_of_le (fun m => mul_nonneg ((hq n).1 m) (pw m)) fun m =>
      mul_le_of_le_one_right ((hq n).1 m) (pw1 m)
  have r2 : ∀ n, 0 ≤ ∑' m, hh s p a n m * a ^ (2 * m) := fun n => tsum_nonneg fun m => mul_nonneg ((hq n).1 m) (pw m)
  have r3 : Summable fun n => ∑' m, hh s p a n m * a ^ (2 * m) :=
    (geo hp ha.1 ha.2).of_nonneg_of_le r2 fun n => ((r1 n).tsum_le_tsum
      (fun m => mul_le_of_le_one_right ((hq n).1 m) (pw1 m)) (hq n).2.1).trans (hq n).2.2
  have sw := (swap (f := fun n m => hh s p a n m * a ^ (2 * m)) (fun n m => mul_nonneg ((hq n).1 m) (pw m)) r1 r3).2.2
  simp only [tsum_mul_right] at sw
  have low : (N:ℝ) * (1 / 2) ≤ ∑' m, HH s p a m * a ^ (2 * m) := by
    have h3 : ∑ n ∈ Finset.range N, (1/2:ℝ) ≤ ∑ n ∈ Finset.range N, ∑' m, hh s p a n m * a ^ (2 * m) :=
      Finset.sum_le_sum fun n hn => h n hn
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
    exact (h3.trans (r3.sum_le_tsum _ fun n _ => r2 n)).trans sw.symm.le
  have HSa : Summable fun m => HH s p a m * a ^ (2 * m) :=
    HS.of_nonneg_of_le (fun m => mul_nonneg (H0 m) (pw m)) fun m => mul_le_of_le_one_right (H0 m) (pw1 m)
  have fin : (∑' m, HH s p a m * a ^ (2 * m)) * ell s p 0 ≤ Psi s p a := by
    rw [← tsum_mul_right]
    refine (HSa.mul_right _).tsum_le_tsum (fun m => ?_) (Psi_summable hs hs1 hp ha.1 ha.2)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pw m)) (H0 m)
    have one : 1 ≤ a ^ (-s) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ha.1 ha.2.le (by linarith)
    calc ell s p 0 ≤ 1 * ell s p m := by rw [one_mul]; exact ell_ge hs hs1 hp m
      _ ≤ _ := mul_le_mul_of_nonneg_right one (ell_pos hs hs1 hp m).le
  have := mul_le_mul_of_nonneg_right low l0.le
  linarith

end

/-- A strictly convex function on the half line that blows up at both ends takes each value `0`, `1` or `2` times. -/
lemma count {Φ : ℝ → ℝ} (hc : StrictConvexOn ℝ (Iio 0) Φ) (h1 : Tendsto Φ atBot atTop)
    (h2 : Tendsto Φ (𝓝[<] 0) atTop) : ∃ x₀ < 0, ∀ l, (l < Φ x₀ → {x | x < 0 ∧ Φ x = l} = ∅) ∧
      (l = Φ x₀ → {x | x < 0 ∧ Φ x = l}.encard = 1) ∧ (Φ x₀ < l → {x | x < 0 ∧ Φ x = l}.encard = 2) := by
  have hcont : ContinuousOn Φ (Iio 0) := by
    have := hc.convexOn.continuousOn_interior
    rwa [interior_Iio] at this
  obtain ⟨A, hA⟩ := (h1.eventually_ge_atTop (Φ (-1))).exists_forall_of_atBot
  obtain ⟨B, hB, hB2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset (a := (0:ℝ))).1 (h2.eventually_ge_atTop (Φ (-1)))
  have hB : B < 0 := hB
  set A' := min A (-1)
  set B' := max (B / 2) (-1)
  have B0 : B' < 0 := max_lt (by linarith) (by norm_num)
  have sub : Icc A' B' ⊆ Iio (0:ℝ) := fun x hx => lt_of_le_of_lt hx.2 B0
  have m1 : (-1:ℝ) ∈ Icc A' B' := ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨_, m1⟩ (hcont.mono sub)
  have hx0 : x₀ < 0 := sub hx₀
  have gmin : ∀ x < 0, Φ x₀ ≤ Φ x := fun x hx => by
    by_cases hx1 : x ∈ Icc A' B'
    · exact hmin hx1
    · have : Φ (-1) ≤ Φ x := by
        rcases lt_or_ge x A' with h | h
        · exact hA x (h.le.trans (min_le_left _ _))
        · have h3 : B' < x := not_le.1 fun h4 => hx1 ⟨h, h4⟩
          exact hB2 ⟨by linarith [le_max_left (B / 2) (-1)], hx⟩
      exact (hmin m1).trans this
  have three : ∀ x y z, x < y → y < z → z < 0 → ∀ l, Φ x = l → Φ z = l → Φ y < l := fun x y z hxy hyz hz l e1 e2 => by
    have hd : 0 < z - x := by linarith
    have := hc.2 (show x ∈ Iio (0:ℝ) from (hxy.trans hyz).trans hz) (show z ∈ Iio (0:ℝ) from hz) (by linarith : x < z).ne
      (div_pos (sub_pos.2 hyz) hd) (div_pos (sub_pos.2 hxy) hd) (by field_simp; ring)
    simp only [smul_eq_mul] at this
    rw [e1, e2, ← add_mul] at this
    have e3 : (z - y) / (z - x) * x + (y - x) / (z - x) * z = y := by field_simp; ring
    have e4 : (z - y) / (z - x) + (y - x) / (z - x) = 1 := by field_simp; ring
    rwa [e3, e4, one_mul] at this
  refine ⟨x₀, hx0, fun l => ⟨fun hl => ?_, fun hl => ?_, fun hl => ?_⟩⟩
  · ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
    intro hx e; exact absurd (gmin x hx) (by rw [e]; exact not_le.2 hl)
  · rw [encard_eq_one]
    refine ⟨x₀, ?_⟩
    ext x; simp only [mem_setOf_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hx, e⟩
      rcases lt_trichotomy x x₀ with h | h | h
      · exact absurd (three x ((x + x₀) / 2) x₀ (by linarith) (by linarith) hx0 l e hl.symm)
          (not_lt.2 (hl ▸ gmin _ (by linarith)))
      · exact h
      · exact absurd (three x₀ ((x₀ + x) / 2) x (by linarith) (by linarith) hx l hl.symm e)
          (not_lt.2 (hl ▸ gmin _ (by linarith)))
    · rintro rfl; exact ⟨hx0, hl.symm⟩
  · -- one solution on each side
    obtain ⟨u, hu1, hu2⟩ := ((h1.eventually_ge_atTop l).and (eventually_lt_atBot x₀)).exists
    obtain ⟨v, hv1, hv2⟩ := ((h2.eventually_ge_atTop l).and (Ioo_mem_nhdsLT hx0)).exists
    obtain ⟨x1, hx1, e1⟩ := intermediate_value_Icc' hu2.le (hcont.mono fun x hx => lt_of_le_of_lt hx.2 hx0) ⟨hl.le, hu1⟩
    obtain ⟨x2, hx2, e2⟩ := intermediate_value_Icc hv2.1.le (hcont.mono fun x hx => lt_of_le_of_lt hx.2 hv2.2) ⟨hl.le, hv1⟩
    have n1 : x1 < x₀ := lt_of_le_of_ne hx1.2 fun h => by rw [h] at e1; exact hl.ne e1
    have n2 : x₀ < x2 := lt_of_le_of_ne hx2.1 fun h => by rw [← h] at e2; exact hl.ne e2
    have hx20 : x2 < 0 := lt_of_le_of_lt hx2.2 hv2.2
    rw [encard_eq_two]
    refine ⟨x1, x2, (n1.trans n2).ne, ?_⟩
    ext x; simp only [mem_setOf_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hx, e⟩
      rcases lt_trichotomy x x1 with h | h | h
      · exact absurd e1 (three x x1 x2 h (n1.trans n2) hx20 l e e2).ne
      · exact Or.inl h
      · rcases lt_trichotomy x x2 with h' | h' | h'
        · exact absurd e (three x1 x x2 h h' hx20 l e1 e2).ne
        · exact Or.inr h'
        · exact absurd e2 (three x1 x2 x (n1.trans n2) h' hx l e1 e).ne
    · rintro (rfl | rfl)
      · exact ⟨n1.trans hx0, e1⟩
      · exact ⟨hx20, e2⟩

end FractionalBernoulli
