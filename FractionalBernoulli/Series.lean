module

public import FractionalBernoulli.Beta

@[expose] public section

/-!
# The two sequences of coefficients
-/

open Filter Topology Set

namespace FractionalBernoulli

lemma swap {f : ℕ → ℕ → ℝ} (hf : ∀ m k, 0 ≤ f m k) (h1 : ∀ m, Summable (f m))
    (h2 : Summable fun m => ∑' k, f m k) : (∀ k, Summable fun m => f m k) ∧ (Summable fun k => ∑' m, f m k) ∧
      ∑' k, ∑' m, f m k = ∑' m, ∑' k, f m k := by
  have hp : Summable (Function.uncurry f) := (summable_prod_of_nonneg (fun p => hf _ _)).2 ⟨h1, h2⟩
  have hq : Summable fun p : ℕ × ℕ => f p.2 p.1 := hp.prod_symm
  exact ⟨hq.prod_factor, hq.prod, hp.tsum_comm⟩

/-- Row vector times matrix. -/
noncomputable def push (u : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (k : ℕ) : ℝ := ∑' m, u m * K m k

section push

variable {u : ℕ → ℝ} {K : ℕ → ℕ → ℝ} {κ : ℝ}

lemma push_nonneg (hu : ∀ m, 0 ≤ u m) (hK : ∀ m k, 0 ≤ K m k) (k : ℕ) : 0 ≤ push u K k :=
  tsum_nonneg fun m => mul_nonneg (hu m) (hK m k)

lemma push_props (hu : ∀ m, 0 ≤ u m) (hS : Summable u) (hK : ∀ m k, 0 ≤ K m k) (hKs : ∀ m, Summable (K m))
    (hκ : ∀ m, ∑' k, K m k ≤ κ) : (∀ k, Summable fun m => u m * K m k) ∧ Summable (push u K) ∧
      ∑' k, push u K k = ∑' m, u m * ∑' k, K m k := by
  have h := swap (f := fun m k => u m * K m k) (fun m k => mul_nonneg (hu m) (hK m k)) (fun m => (hKs m).mul_left _)
    (by
      simp only [tsum_mul_left]
      exact (hS.mul_right κ).of_nonneg_of_le (fun m => mul_nonneg (hu m) (tsum_nonneg (hK m)))
        fun m => mul_le_mul_of_nonneg_left (hκ m) (hu m))
  simp only [tsum_mul_left] at h
  exact h

lemma push_le (hu : ∀ m, 0 ≤ u m) (hS : Summable u) (hK : ∀ m k, 0 ≤ K m k) (hKs : ∀ m, Summable (K m))
    (hκ : ∀ m, ∑' k, K m k ≤ κ) : ∑' k, push u K k ≤ κ * ∑' m, u m := by
  rw [(push_props hu hS hK hKs hκ).2.2, ← tsum_mul_left]
  have h1 : Summable fun m => u m * ∑' k, K m k :=
    (hS.mul_right κ).of_nonneg_of_le (fun m => mul_nonneg (hu m) (tsum_nonneg (hK m)))
      fun m => mul_le_mul_of_nonneg_left (hκ m) (hu m)
  refine h1.tsum_le_tsum (fun m => ?_) (hS.mul_left κ)
  rw [mul_comm κ]; exact mul_le_mul_of_nonneg_left (hκ m) (hu m)

end push

/-- The two matrices. -/
noncomputable def K1 (s p a : ℝ) (m k : ℕ) : ℝ := C s (p + m) k * a ^ (2 * (p + m + k))
noncomputable def K2 (s p : ℝ) (k j : ℕ) : ℝ := C s (p + k) j

/-- The iterates. -/
noncomputable def hh (s p a : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun m => if m = 0 then 1 else 0
  | n + 1 => push (push (hh s p a n) (K1 s p a)) (K2 s p)

noncomputable def gg (s p a : ℝ) (n : ℕ) : ℕ → ℝ := push (hh s p a n) (K1 s p a)

noncomputable def HH (s p a : ℝ) (m : ℕ) : ℝ := ∑' n, hh s p a n m
noncomputable def GG (s p a : ℝ) (k : ℕ) : ℝ := ∑' n, gg s p a n k

section

variable {s p a : ℝ}

lemma K2_nonneg (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (k j : ℕ) : 0 ≤ K2 s p k j :=
  C_nonneg hs hs1 (by positivity) j

lemma K2_hasSum (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (k : ℕ) : HasSum (K2 s p k) 1 :=
  C_hasSum_one hs hs1 (by positivity)

lemma K1_nonneg (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (m k : ℕ) : 0 ≤ K1 s p a m k :=
  mul_nonneg (C_nonneg hs hs1 (by positivity) k) (Real.rpow_nonneg ha.le _)

lemma K1_le (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (ha1 : a ≤ 1) (m k : ℕ) :
    K1 s p a m k ≤ K2 s p m k * a ^ (2 * p) := by
  refine mul_le_mul_of_nonneg_left ?_ (C_nonneg hs hs1 (by positivity) k)
  refine Real.rpow_le_rpow_of_exponent_ge ha ha1 ?_
  have : (0:ℝ) ≤ m := by positivity
  have : (0:ℝ) ≤ k := by positivity
  linarith

lemma K1_summable (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (ha1 : a ≤ 1) (m : ℕ) :
    Summable (K1 s p a m) :=
  ((K2_hasSum hs hs1 hp m).summable.mul_right _).of_nonneg_of_le (K1_nonneg hs hs1 hp ha m)
    (K1_le hs hs1 hp ha ha1 m)

lemma K1_tsum_le (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (ha1 : a ≤ 1) (m : ℕ) :
    ∑' k, K1 s p a m k ≤ a ^ (2 * p) := by
  have h := (K1_summable hs hs1 hp ha ha1 m).tsum_le_tsum (K1_le hs hs1 hp ha ha1 m)
    ((K2_hasSum hs hs1 hp m).summable.mul_right _)
  rwa [tsum_mul_right, (K2_hasSum hs hs1 hp m).tsum_eq, one_mul] at h

lemma hh_props (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (ha1 : a ≤ 1) (n : ℕ) :
    (∀ m, 0 ≤ hh s p a n m) ∧ Summable (hh s p a n) ∧ ∑' m, hh s p a n m ≤ (a ^ (2 * p)) ^ n := by
  induction n with
  | zero =>
    refine ⟨fun m => ?_, ?_, ?_⟩
    · simp only [hh]; split_ifs <;> norm_num
    · exact (hasSum_ite_eq 0 (1:ℝ)).summable
    · exact le_of_eq (by simpa [hh] using (hasSum_ite_eq 0 (1:ℝ)).tsum_eq)
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have g1 := push_nonneg h1 (K1_nonneg hs hs1 hp ha)
    have g2 := push_props h1 h2 (K1_nonneg hs hs1 hp ha) (K1_summable hs hs1 hp ha ha1) (K1_tsum_le hs hs1 hp ha ha1)
    have g3 := push_le h1 h2 (K1_nonneg hs hs1 hp ha) (K1_summable hs hs1 hp ha ha1) (K1_tsum_le hs hs1 hp ha ha1)
    have k3 : ∀ k, ∑' j, K2 s p k j ≤ 1 := fun k => (K2_hasSum hs hs1 hp k).tsum_eq.le
    refine ⟨push_nonneg g1 (K2_nonneg hs hs1 hp),
      (push_props g1 g2.2.1 (K2_nonneg hs hs1 hp) (fun k => (K2_hasSum hs hs1 hp k).summable) k3).2.1, ?_⟩
    refine (push_le g1 g2.2.1 (K2_nonneg hs hs1 hp) (fun k => (K2_hasSum hs hs1 hp k).summable) k3).trans ?_
    rw [one_mul, pow_succ, mul_comm]
    exact g3.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg ha.le _))

lemma gg_props (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (ha1 : a ≤ 1) (n : ℕ) :
    (∀ m, 0 ≤ gg s p a n m) ∧ Summable (gg s p a n) ∧ ∑' m, gg s p a n m ≤ a ^ (2 * p) * (a ^ (2 * p)) ^ n := by
  obtain ⟨h1, h2, h3⟩ := hh_props hs hs1 hp ha ha1 n
  exact ⟨push_nonneg h1 (K1_nonneg hs hs1 hp ha),
    (push_props h1 h2 (K1_nonneg hs hs1 hp ha) (K1_summable hs hs1 hp ha ha1) (K1_tsum_le hs hs1 hp ha ha1)).2.1,
    (push_le h1 h2 (K1_nonneg hs hs1 hp ha) (K1_summable hs hs1 hp ha ha1) (K1_tsum_le hs hs1 hp ha ha1)).trans
      (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg ha.le _))⟩

lemma geo (hp : 0 < p) (ha : 0 < a) (ha1 : a < 1) : Summable fun n : ℕ => (a ^ (2 * p)) ^ n :=
  summable_geometric_of_lt_one (Real.rpow_nonneg ha.le _) (Real.rpow_lt_one ha.le ha1 (by positivity))

lemma HH_props (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (ha1 : a < 1) :
    (∀ m, 0 ≤ HH s p a m) ∧ Summable (HH s p a) ∧ ∀ m, Summable fun n => hh s p a n m := by
  have h := hh_props hs hs1 hp ha ha1.le
  have := swap (f := hh s p a) (fun n => (h n).1) (fun n => (h n).2.1)
    ((geo hp ha ha1).of_nonneg_of_le (fun n => tsum_nonneg (h n).1) fun n => (h n).2.2)
  exact ⟨fun m => tsum_nonneg fun n => (h n).1 m, this.2.1, this.1⟩

lemma GG_props (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (ha1 : a < 1) :
    (∀ m, 0 ≤ GG s p a m) ∧ Summable (GG s p a) ∧ ∀ m, Summable fun n => gg s p a n m := by
  have h := gg_props hs hs1 hp ha ha1.le
  have := swap (f := gg s p a) (fun n => (h n).1) (fun n => (h n).2.1)
    (((geo hp ha ha1).mul_left _).of_nonneg_of_le (fun n => tsum_nonneg (h n).1) fun n => (h n).2.2)
  exact ⟨fun m => tsum_nonneg fun n => (h n).1 m, this.2.1, this.1⟩

lemma GG_eq (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (ha1 : a < 1) (k : ℕ) :
    GG s p a k = ∑' m, HH s p a m * K1 s p a m k := by
  have h := hh_props hs hs1 hp ha ha1.le
  have := swap (f := fun n m => hh s p a n m * K1 s p a m k)
    (fun n m => mul_nonneg ((h n).1 m) (K1_nonneg hs hs1 hp ha m k))
    (fun n => (push_props (h n).1 (h n).2.1 (K1_nonneg hs hs1 hp ha) (K1_summable hs hs1 hp ha ha1.le)
      (K1_tsum_le hs hs1 hp ha ha1.le)).1 k) ((GG_props hs hs1 hp ha ha1).2.2 k)
  have e := this.2.2
  simp only [tsum_mul_right] at e
  exact e.symm

lemma HH_eq (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (ha1 : a < 1) (j : ℕ) :
    HH s p a j = (if j = 0 then 1 else 0) + ∑' k, GG s p a k * K2 s p k j := by
  have g := gg_props hs hs1 hp ha ha1.le
  have k3 : ∀ k, ∑' j, K2 s p k j ≤ 1 := fun k => (K2_hasSum hs hs1 hp k).tsum_eq.le
  have hS := (HH_props hs hs1 hp ha ha1).2.2 j
  have := swap (f := fun n k => gg s p a n k * K2 s p k j)
    (fun n m => mul_nonneg ((g n).1 m) (K2_nonneg hs hs1 hp m j))
    (fun n => (push_props (g n).1 (g n).2.1 (K2_nonneg hs hs1 hp) (fun k => (K2_hasSum hs hs1 hp k).summable) k3).1 j)
    ((summable_nat_add_iff 1).2 hS)
  have e := this.2.2
  simp only [tsum_mul_right] at e
  rw [HH, hS.tsum_eq_zero_add]
  exact congrArg _ e.symm

/-- Inside the unit ball. -/
lemma inner_sum (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (ha1 : a < 1) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ∑' k, GG s p a k * F s (p + k) q = ∑' j, HH s p a j * q ^ j - 1 := by
  obtain ⟨G0, GS, -⟩ := GG_props hs hs1 hp ha ha1
  obtain ⟨H0, HS, -⟩ := HH_props hs hs1 hp ha ha1
  have pk : ∀ k : ℕ, 0 < p + k := fun k => by positivity
  have sw := swap (f := fun k j => GG s p a k * (C s (p + k) j * q ^ j))
    (fun k j => mul_nonneg (G0 k) (mul_nonneg (C_nonneg hs hs1 (pk k) j) (pow_nonneg h0 j)))
    (fun k => (F_summable hs hs1 (pk k) h0 h1).mul_left _) (by
      simp only [tsum_mul_left]
      exact GS.of_nonneg_of_le (fun k => mul_nonneg (G0 k) (F_nonneg hs hs1 (pk k) h0))
        fun k => mul_le_of_le_one_right (G0 k) (F_le_one hs hs1 (pk k) h0 h1))
  have e := sw.2.2
  simp only [tsum_mul_left] at e
  have hq : Summable fun j => HH s p a j * q ^ j :=
    HS.of_nonneg_of_le (fun j => mul_nonneg (H0 j) (pow_nonneg h0 j))
      fun j => mul_le_of_le_one_right (H0 j) (pow_le_one₀ h0 h1)
  have hδ : HasSum (fun j : ℕ => (if j = 0 then (1:ℝ) else 0) * q ^ j) 1 := by
    have h := hasSum_single (f := fun j : ℕ => (if j = 0 then (1:ℝ) else 0) * q ^ j) 0 fun j hj => by simp [hj]
    simpa using h
  refine e.symm.trans ?_
  rw [← hδ.tsum_eq, ← hq.tsum_sub hδ.summable]
  refine tsum_congr fun j => ?_
  rw [HH_eq hs hs1 hp ha ha1 j, ← sub_mul, add_sub_cancel_left, ← tsum_mul_right]
  exact tsum_congr fun k => by rw [K2]; ring

/-- Outside the ball of radius `a`. -/
lemma outer_sum (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (ha : 0 < a) (ha1 : a < 1) {q : ℝ} (hq : a ^ 2 ≤ q) :
    ∑' m, HH s p a m * (a ^ (2 * m) * (a ^ 2 / q) ^ p * F s (p + m) (a ^ 2 / q)) =
      ∑' k : ℕ, GG s p a k * q ^ (-(p + k)) := by
  obtain ⟨G0, GS, -⟩ := GG_props hs hs1 hp ha ha1
  obtain ⟨H0, HS, -⟩ := HH_props hs hs1 hp ha ha1
  have pk : ∀ k : ℕ, 0 < p + k := fun k => by positivity
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  set t := a ^ 2 / q with ht
  have t0 : 0 < t := by positivity
  have t1 : t ≤ 1 := (div_le_one hq0).2 hq
  have c0 : ∀ m : ℕ, 0 ≤ a ^ (2 * m) * t ^ p := fun m => mul_nonneg (by positivity) (Real.rpow_nonneg t0.le _)
  have c1 : ∀ m : ℕ, a ^ (2 * m) * t ^ p ≤ 1 := fun m =>
    mul_le_one₀ (pow_le_one₀ ha.le ha1.le) (Real.rpow_nonneg t0.le _) (Real.rpow_le_one t0.le t1 hp.le)
  have sw := swap (f := fun m k => HH s p a m * (a ^ (2 * m) * t ^ p * (C s (p + m) k * t ^ k)))
    (fun m k => mul_nonneg (H0 m) (mul_nonneg (c0 m) (mul_nonneg (C_nonneg hs hs1 (pk m) k) (pow_nonneg t0.le k))))
    (fun m => ((F_summable hs hs1 (pk m) t0.le t1).mul_left _).mul_left _) (by
      simp only [tsum_mul_left]
      exact HS.of_nonneg_of_le (fun m => mul_nonneg (H0 m) (mul_nonneg (c0 m) (F_nonneg hs hs1 (pk m) t0.le)))
        fun m => mul_le_of_le_one_right (H0 m) (mul_le_one₀ (c1 m) (F_nonneg hs hs1 (pk m) t0.le)
          (F_le_one hs hs1 (pk m) t0.le t1)))
  have e := sw.2.2
  simp only [tsum_mul_left] at e
  refine e.symm.trans (tsum_congr fun k => ?_)
  rw [GG_eq hs hs1 hp ha ha1 k, ← tsum_mul_right]
  refine tsum_congr fun m => ?_
  have e1 : a ^ (2 * (p + m + k)) = a ^ (2 * m) * ((a ^ 2) ^ p * (a ^ 2) ^ k) := by
    rw [show 2 * (p + m + k) = (2 * m : ℕ) + (2 * p + (2 * k : ℕ)) by push_cast; ring, Real.rpow_add ha,
      Real.rpow_add ha, Real.rpow_natCast, Real.rpow_natCast, pow_mul a 2 k, Real.rpow_mul ha.le, Real.rpow_two]
  rw [K1, e1, ht, Real.div_rpow (by positivity) hq0.le, div_pow, Real.rpow_neg hq0.le, Real.rpow_add hq0,
    Real.rpow_natCast]
  field_simp

end

end FractionalBernoulli
