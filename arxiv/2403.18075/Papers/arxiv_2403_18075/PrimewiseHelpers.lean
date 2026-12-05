module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Finite and Symmetric Euler
   Sums and Finite and Symmetric (Alternating) Multiple $T$-Values", arXiv:2403.18075 (v1),
   https://arxiv.org/abs/2403.18075, DOI: https://doi.org/10.3390/axioms13040210. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18075.Defs

/-!
# Primewise Tuple, `ZMod p` Rational Cast, and Bernoulli Polynomial Helpers

This module provides shared primewise summation, modular rational arithmetic (including
`zmodOf_neg`, `zmodOf_sub`, and `ratCast_zmod_eq_num_mul_den_inv`), and Bernoulli polynomial
evaluation lemmas over `ZMod p` used
in the small-weight evaluations of Jianqiang Zhao, *Finite and Symmetric Euler Sums and Finite and
Symmetric (Alternating) Multiple $T$-Values* (`arXiv:2403.18075v1`, *Axioms* 2024, 13(4), 210).
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta

section PrimewiseHelpers

/-- Equivalence between `DescBoundedTuple M 1` and `Finset.Icc 1 (M - 1)` for `1 ≤ M`. -/
def descBoundedTupleOneEquiv {M : ℕ} (hM : 1 ≤ M) :
    DescBoundedTuple M 1 ≃ Finset.Icc 1 (M - 1) where
  toFun n := ⟨n.1 0, Finset.mem_Icc.mpr ⟨(n.2.2 0).1, by have := (n.2.2 0).2; omega⟩⟩
  invFun k := ⟨fun _ ↦ k.1, fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne,
    fun _ ↦ ⟨(Finset.mem_Icc.mp k.2).1, Nat.lt_of_le_pred hM (Finset.mem_Icc.mp k.2).2⟩⟩
  left_inv n := Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i])
  right_inv _ := Subtype.ext rfl

/-- Depth-$1$ expansion of `descTruncatedEulerSum` over `Finset.Icc 1 (M - 1)`. -/
lemma descTruncatedEulerSum_singleton (K : Type*) [Field K] {M : ℕ} (hM : 1 ≤ M)
    (x : SignedIndex) :
    descTruncatedEulerSum K M [x] =
      ∑ k ∈ Finset.Icc 1 (M - 1),
        ((signedIndexRingSign K x) ^ k) / ((k : K) ^ (x.abs : ℕ)) := by
  rw [descTruncatedEulerSum_def, ← Finset.sum_coe_sort (Finset.Icc 1 (M - 1))]
  refine Fintype.sum_equiv (descBoundedTupleOneEquiv hM)
    (fun n : DescBoundedTuple M 1 ↦
      ∏ j : Fin 1, ((signedIndexRingSign K x) ^ (n.1 j)) / ((n.1 j : K) ^ (x.abs : ℕ)))
    (fun k : Finset.Icc 1 (M - 1) ↦
      ((signedIndexRingSign K x) ^ k.1) / ((k.1 : K) ^ (x.abs : ℕ))) fun n ↦ ?_
  rw [Fin.prod_univ_one]
  rfl

/-- Splitting a sum over `Finset.Icc 1 (2 * N)` into even and odd summands. -/
lemma sum_Icc_two_mul_even_odd {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    (∑ k ∈ Finset.Icc 1 (2 * N), f k) =
      (∑ j ∈ Finset.Icc 1 N, f (2 * j)) + (∑ j ∈ Finset.Icc 1 N, f (2 * j - 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : Finset.Icc 1 (2 * (N + 1)) =
        insert (2 * (N + 1)) (insert (2 * (N + 1) - 1) (Finset.Icc 1 (2 * N))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), ih,
      h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    abel

/-- Alternating sum over `Finset.Icc 1 (2 * N)` expressed via even half-indices minus the
full sum. -/
lemma sum_Icc_two_mul_neg_one_pow {R : Type*} [Ring R] (N : ℕ) (g : ℕ → R) :
    (∑ k ∈ Finset.Icc 1 (2 * N), (-1 : R) ^ k * g k) =
      2 * (∑ j ∈ Finset.Icc 1 N, g (2 * j)) - (∑ k ∈ Finset.Icc 1 (2 * N), g k) := by
  rw [sum_Icc_two_mul_even_odd N (fun k ↦ (-1 : R) ^ k * g k), sum_Icc_two_mul_even_odd N g]
  have hev : (∑ j ∈ Finset.Icc 1 N, (-1 : R) ^ (2 * j) * g (2 * j)) =
      ∑ j ∈ Finset.Icc 1 N, g (2 * j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(even_two_mul j).neg_one_pow, one_mul]
  have hodd : (∑ j ∈ Finset.Icc 1 N, (-1 : R) ^ (2 * j - 1) * g (2 * j - 1)) =
      -(∑ j ∈ Finset.Icc 1 N, g (2 * j - 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hsub : 2 * j - 1 = 2 * (j - 1) + 1 := by omega
    rw [hsub, pow_succ, (even_two_mul (j - 1)).neg_one_pow, one_mul, neg_mul, one_mul]
  rw [hev, hodd, two_mul]
  abel

lemma zmodOf_neg (M : ℕ) (x : ℚ) : Rat.zmodOf M (-x) = -Rat.zmodOf M x := by
  simp [Rat.zmodOf_def, neg_mul]

lemma zmodOf_sub {M : ℕ} {x y : ℚ} (hx : Rat.IsModIntegral M x)
    (hy : Rat.IsModIntegral M y) :
    Rat.zmodOf M (x - y) = Rat.zmodOf M x - Rat.zmodOf M y := by
  rw [sub_eq_add_neg, Rat.zmodOf_add hx hy.neg, zmodOf_neg, sub_eq_add_neg]

lemma zmodOf_mul {M : ℕ} {x y : ℚ} (hx : Rat.IsModIntegral M x)
    (hy : Rat.IsModIntegral M y) :
    Rat.zmodOf M (x * y) = Rat.zmodOf M x * Rat.zmodOf M y := by
  have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_ne_zero
  have hEq : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast; field_simp [hx0, hy0]
  rw [Rat.zmodOf_eq_intCast_mul_inv_of_eq_div (mul_ne_zero x.den_ne_zero y.den_ne_zero)
    (hx.mul_left hy) hEq]
  have huX : IsUnit (x.den : ZMod M) := by
    rw [← ZMod.coe_unitOfCoprime x.den hx]; exact Units.isUnit _
  have huY : IsUnit (y.den : ZMod M) := by
    rw [← ZMod.coe_unitOfCoprime y.den hy]; exact Units.isUnit _
  have hInvMul :
      ((x.den * y.den : ℕ) : ZMod M)⁻¹ = (x.den : ZMod M)⁻¹ * (y.den : ZMod M)⁻¹ := by
    apply (huX.mul huY).mul_left_cancel
    have hProdUnit : IsUnit (((x.den * y.den : ℕ) : ZMod M)) := by
      rw [Nat.cast_mul]; exact huX.mul huY
    have hL : (x.den : ZMod M) * (y.den : ZMod M) * ((x.den * y.den : ℕ) : ZMod M)⁻¹ = 1 := by
      simpa only [Nat.cast_mul] using ZMod.mul_inv_of_unit _ hProdUnit
    have hR : (x.den : ZMod M) * (y.den : ZMod M) *
        ((x.den : ZMod M)⁻¹ * (y.den : ZMod M)⁻¹) = 1 := by
      calc (x.den : ZMod M) * (y.den : ZMod M) * ((x.den : ZMod M)⁻¹ * (y.den : ZMod M)⁻¹)
          = ((x.den : ZMod M) * (x.den : ZMod M)⁻¹) *
              ((y.den : ZMod M) * (y.den : ZMod M)⁻¹) := by ring
        _ = 1 := by rw [ZMod.mul_inv_of_unit _ huX, ZMod.mul_inv_of_unit _ huY, mul_one]
    exact hL.trans hR.symm
  rw [hInvMul, Rat.zmodOf_def, Rat.zmodOf_def]
  push_cast; ring

/-- Cast a rational number $q$ with $q \cdot n = a$ ($n \in \mathbb{N}$, $p \nmid n$,
$a \in \mathbb{Z}$) into `ZMod p` as $(a : \mathrm{ZMod}\,p) \cdot (n : \mathrm{ZMod}\,p)^{-1}$,
without requiring `CharZero`. -/
lemma ratCast_zmod_of_mul_natCast {p n : ℕ} [Fact p.Prime] {q : ℚ} {a : ℤ}
    (hn : ¬ (p ∣ n)) (h : q * (n : ℚ) = (a : ℚ)) :
    (q : ZMod p) = (a : ZMod p) * ((n : ZMod p)⁻¹) := by
  have hQ : (q.num : ℚ) * (n : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hmul : (q * (q.den : ℚ)) * (n : ℚ) = (a : ℚ) * (q.den : ℚ) := by
      linear_combination (q.den : ℚ) * h
    rwa [Rat.mul_den_eq_num] at hmul
  have hZ : q.num * (n : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hQ
  have hmod := congr_arg (Int.cast : ℤ → ZMod p) hZ
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_natCast] at hmod
  have hn_ne : (n : ZMod p) ≠ 0 := fun h0 ↦ hn ((ZMod.natCast_eq_zero_iff n p).mp h0)
  have hqden_dvd_n : q.den ∣ n := by
    have hd1 : (q.den : ℤ) ∣ q.num * (n : ℤ) := ⟨a, hZ.trans (mul_comm a _)⟩
    have hd2 : q.den ∣ q.num.natAbs * n := by
      simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hd1
    exact q.reduced.symm.dvd_of_dvd_mul_left hd2
  have hden_zmod : (q.den : ZMod p) ≠ 0 := fun h0 ↦
    hn (dvd_trans ((ZMod.natCast_eq_zero_iff q.den p).mp h0) hqden_dvd_n)
  rw [Rat.cast_def, div_eq_mul_inv]
  apply mul_right_cancel₀ (mul_ne_zero hn_ne hden_zmod)
  calc
    (q.num : ZMod p) * ((q.den : ZMod p)⁻¹) * ((n : ZMod p) * (q.den : ZMod p))
        = ((q.num : ZMod p) * (n : ZMod p)) * ((q.den : ZMod p)⁻¹ * (q.den : ZMod p)) := by ring
    _ = ((a : ZMod p) * (q.den : ZMod p)) * 1 := by
          rw [hmod, inv_mul_cancel₀ hden_zmod]
    _ = (a : ZMod p) * ((n : ZMod p)⁻¹) * ((n : ZMod p) * (q.den : ZMod p)) := by
          rw [mul_one]
          calc
            (a : ZMod p) * (q.den : ZMod p)
                = (a : ZMod p) * (((n : ZMod p)⁻¹) * (n : ZMod p)) * (q.den : ZMod p) := by
                    rw [inv_mul_cancel₀ hn_ne, mul_one]
            _ = (a : ZMod p) * ((n : ZMod p)⁻¹) * ((n : ZMod p) * (q.den : ZMod p)) := by ring

/-- Cast a rational number $q$ into `ZMod p` as
$(q.\mathrm{num} : \mathrm{ZMod}\,p) \cdot (q.\mathrm{den} : \mathrm{ZMod}\,p)^{-1}$. -/
lemma ratCast_zmod_eq_num_mul_den_inv (p : ℕ) [Fact p.Prime] (q : ℚ) :
    (q : ZMod p) = (q.num : ZMod p) * ((q.den : ZMod p)⁻¹) := by
  rw [Rat.cast_def, div_eq_mul_inv]

/-- Odd-indexed Bernoulli polynomials vanish at $1/2$:
`(Polynomial.bernoulli (2 * k + 1)).eval (1 / 2 : ℚ) = 0`. -/
lemma bernoulli_eval_half_odd (k : ℕ) :
    (Polynomial.bernoulli (2 * k + 1)).eval (1 / 2 : ℚ) = 0 := by
  have h1 := bernoulliFun_eval_one_sub (k := 2 * k + 1) (x := (1 / 2 : ℝ))
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, (Nat.odd_iff.mpr (by omega)).neg_one_pow, neg_one_mul] at h1
  have h0 : bernoulliFun (2 * k + 1) (1 / 2 : ℝ) = 0 := by linarith
  rw [bernoulliFun, show (1 / 2 : ℝ) = algebraMap ℚ ℝ (1 / 2 : ℚ) by norm_num,
    Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at h0
  exact Rat.cast_injective (α := ℝ) (by simpa using h0)

/-- Even-indexed Bernoulli polynomials satisfy
`(2 : ℚ) ^ (2 * k) * (Polynomial.bernoulli (2 * k)).eval (1 / 2 : ℚ) =
  (2 - (2 : ℚ) ^ (2 * k)) * _root_.bernoulli (2 * k)`. -/
lemma two_pow_mul_bernoulli_eval_half_even (k : ℕ) :
    (2 : ℚ) ^ (2 * k) * (Polynomial.bernoulli (2 * k)).eval (1 / 2 : ℚ) =
      (2 - (2 : ℚ) ^ (2 * k)) * _root_.bernoulli (2 * k) := by
  have hdup := bernoulliFun_duplication (2 * k) 0
  rw [zero_div, zero_add, bernoulliFun_eval_zero, bernoulliFun,
    show (1 / 2 : ℝ) = algebraMap ℚ ℝ (1 / 2 : ℚ) by norm_num,
    Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at hdup
  have hR : (((2 : ℚ) ^ (2 * k) * (Polynomial.bernoulli (2 * k)).eval (1 / 2 : ℚ) : ℚ) : ℝ) =
      (((2 - (2 : ℚ) ^ (2 * k)) * _root_.bernoulli (2 * k) : ℚ) : ℝ) := by
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat,
      Rat.cast_pow, Rat.cast_ofNat]
    simp only [RingHom.algebraMap_toAlgebra, eq_ratCast] at hdup
    rcases k with _ | k
    · simp at hdup ⊢; linarith
    · have hpow : (2 : ℝ) ^ (2 * (k + 1)) = 2 * (2 : ℝ) ^ (2 * k + 1) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ']
      rw [hpow] at hdup ⊢
      linarith
  exact Rat.cast_injective hR

/-- `p`-integrality of `(Polynomial.bernoulli j).eval (1 / 2 : ℚ)` for `j + 1 < p` and `p ≠ 2`. -/
lemma isModIntegral_bernoulli_eval_half (p j : ℕ) [hp_fact : Fact p.Prime] (hp2 : p ≠ 2)
    (hjp : j + 1 < p) :
    Rat.IsModIntegral p ((Polynomial.bernoulli j).eval (1 / 2 : ℚ)) := by
  have hp : p.Prime := hp_fact.out
  rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h2_ndvd : ¬ (p ∣ 2) := fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega
    have h2r_unit : Nat.Coprime (2 ^ (r + r)) p :=
      ((hp.coprime_iff_not_dvd.mpr h2_ndvd).symm).pow_left _
    have hinv_int : Rat.IsModIntegral p (((2 ^ (r + r) : ℕ) : ℚ)⁻¹) :=
      (Rat.isModIntegral_and_dvd_num_of_eq_div (pow_ne_zero _ two_ne_zero) h2r_unit
        (a := 1) (by simp)).1
    have hB_ndvd : ¬ (p ∣ (_root_.bernoulli (r + r)).den) :=
      not_dvd_den_bernoulli_of_lt (by omega)
    have hB_int : Rat.IsModIntegral p (_root_.bernoulli (r + r)) :=
      Rat.isModIntegral_iff.mpr ((hp.coprime_iff_not_dvd.mpr hB_ndvd).symm)
    have heq : (Polynomial.bernoulli (r + r)).eval (1 / 2 : ℚ) =
        (((2 ^ (r + r) : ℕ) : ℚ)⁻¹) *
          ((2 - (2 : ℚ) ^ (r + r)) * _root_.bernoulli (r + r)) := by
      have h2rQ : ((2 ^ (r + r) : ℕ) : ℚ) ≠ 0 := by positivity
      have h2 := two_pow_mul_bernoulli_eval_half_even r
      rw [two_mul] at h2
      have h2pow : ((2 ^ (r + r) : ℕ) : ℚ) = (2 : ℚ) ^ (r + r) := by push_cast; rfl
      rw [h2pow]
      field_simp [h2rQ]; linarith
    rw [heq]
    exact hinv_int.mul (((Rat.isModIntegral_natCast p 2).sub
      ((Rat.isModIntegral_natCast p 2).pow _)).mul hB_int)
  · rw [bernoulli_eval_half_odd]
    exact Rat.isModIntegral_zero p

/-- Sum of `e`-th powers over `Finset.Icc 1 ((p - 1) / 2)` in `ZMod p` for odd prime `p`
and `1 ≤ e < 2 * (p - 1)`: equals `-(2 : ZMod p)⁻¹` when `e = p - 1`, and `0` when `e` is even
and `e ≠ p - 1`. -/
lemma sum_Icc_half_pow_zmod {p e : ℕ} [hp_fact : Fact p.Prime] (hp2 : p ≠ 2)
    (he1 : 1 ≤ e) (he2 : e < 2 * (p - 1)) :
    (∑ j ∈ Finset.Icc 1 ((p - 1) / 2), (j : ZMod p) ^ e) =
      if e = p - 1 then -((2 : ZMod p)⁻¹)
      else if Even e then 0
      else ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), (j : ZMod p) ^ e := by
  have hp : p.Prime := hp_fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd; omega
  split_ifs with he_eq he_ev
  · subst he_eq
    have h1 : ∀ j ∈ Finset.Icc 1 ((p - 1) / 2), (j : ZMod p) ^ (p - 1) = 1 := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjp : j < p := by have := (Finset.mem_Icc.mp hj).2; omega
      apply ZMod.pow_card_sub_one_eq_one
      intro h0
      have hd : p ∣ j := (ZMod.natCast_eq_zero_iff j p).mp h0
      have := Nat.le_of_dvd hj1 hd; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_one]
    have hp_eq : ((p - 1) / 2) * 2 + 1 = p := by omega
    have hcast := congr_arg (Nat.cast : ℕ → ZMod p) hp_eq
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_self] at hcast
    apply mul_right_cancel₀ h2ne
    rw [neg_mul, inv_mul_cancel₀ h2ne]
    linear_combination hcast
  · have hndvd : ¬ (p - 1 ∣ e) := by
      rintro ⟨c, hc⟩
      rcases eq_or_ne c 0 with rfl | hc0
      · omega
      · rcases eq_or_ne c 1 with rfl | hc1
        · omega
        · have hc2 : 2 ≤ c := by omega
          have : 2 * (p - 1) ≤ (p - 1) * c := calc
            2 * (p - 1) ≤ c * (p - 1) := Nat.mul_le_mul_right (p - 1) hc2
            _ = (p - 1) * c := Nat.mul_comm _ _
          omega
    have hfull : (∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod p) ^ e) = 0 := by
      have hbij : (∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod p) ^ e) =
          ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ e := by
        refine Finset.sum_bij
          (fun k hk ↦ Units.mk0 (k : ZMod p) (by
            intro h0
            have hd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
            have hk1 := (Finset.mem_Icc.mp hk).1
            have hkp := (Finset.mem_Icc.mp hk).2
            have := Nat.le_of_dvd hk1 hd; omega))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
          (fun u _ ↦ ?_)
          (fun _ _ ↦ rfl)
        · have hcast : (k₁ : ZMod p) = (k₂ : ZMod p) := congr_arg Units.val heq
          have hval := congr_arg ZMod.val hcast
          rwa [ZMod.val_natCast_of_lt (by have := (Finset.mem_Icc.mp hk₁).2; omega),
            ZMod.val_natCast_of_lt (by have := (Finset.mem_Icc.mp hk₂).2; omega)] at hval
        · refine ⟨(u : ZMod p).val,
            Finset.mem_Icc.mpr ⟨?_, by have := ZMod.val_lt (u : ZMod p); omega⟩, ?_⟩
          · by_contra h0
            have hval0 : (u : ZMod p).val = 0 := by omega
            exact Units.ne_zero u ((ZMod.val_eq_zero _).mp hval0)
          · ext; simp
      rw [hbij, FiniteField.sum_pow_units, ZMod.card, ite_eq_right hndvd]
    have hsplit : Finset.Icc 1 (p - 1) =
        Finset.Icc 1 ((p - 1) / 2) ∪ Finset.Icc ((p - 1) / 2 + 1) (p - 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj :
        Disjoint (Finset.Icc 1 ((p - 1) / 2)) (Finset.Icc ((p - 1) / 2 + 1) (p - 1)) := by
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      have h1 := (Finset.mem_Icc.mp hk₁).2; have h2 := (Finset.mem_Icc.mp hk₂).1; omega
    have hupper : (∑ k ∈ Finset.Icc ((p - 1) / 2 + 1) (p - 1), (k : ZMod p) ^ e) =
        ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), (j : ZMod p) ^ e := by
      refine Finset.sum_bij (fun k _ ↦ p - k)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).2; omega,
          by have := (Finset.mem_Icc.mp hk).1; omega⟩)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have h1 := (Finset.mem_Icc.mp hk₁).2; have h2 := (Finset.mem_Icc.mp hk₂).2; omega)
        (fun j hj ↦ ⟨p - j, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).2; omega,
          by have := (Finset.mem_Icc.mp hj).1; omega⟩,
          by have h2 := (Finset.mem_Icc.mp hj).1; have h3 := (Finset.mem_Icc.mp hj).2; omega⟩)
        (fun k hk ↦ ?_)
      have hkp : k ≤ p := by have := (Finset.mem_Icc.mp hk).2; omega
      rw [Nat.cast_sub hkp, ZMod.natCast_self, zero_sub, he_ev.neg_pow]
    rw [hsplit, Finset.sum_union hdisj, hupper, ← two_mul] at hfull
    exact mul_eq_zero.mp hfull |>.resolve_left h2ne
  · rfl

/-- Sum of `e`-th powers over `Finset.range n` in `ZMod p` for `e + 1 < p` via Bernoulli
polynomials:
`((e + 1 : ℕ) : ZMod p) * ∑ k ∈ Finset.range n, (k : ZMod p) ^ e =`
`∑ j ∈ Finset.range (e + 1), ((e + 1).choose j : ZMod p) * (_root_.bernoulli j : ZMod p) *`
`(n : ZMod p) ^ (e + 1 - j)`. -/
lemma sum_range_pow_zmod_bernoulli (p : ℕ) [hp_fact : Fact p.Prime] {e : ℕ}
    (hep : e + 1 < p) (n : ℕ) :
    ((e + 1 : ℕ) : ZMod p) * (∑ k ∈ Finset.range n, (k : ZMod p) ^ e) =
      ∑ j ∈ Finset.range (e + 1),
        ((e + 1).choose j : ZMod p) * (_root_.bernoulli j : ZMod p) *
          (n : ZMod p) ^ (e + 1 - j) := by
  have hp : p.Prime := hp_fact.out
  have hQ := Polynomial.sum_range_add_pow (R := ℚ) n e (0 : ℚ)
  simp only [zero_add, add_zero, Polynomial.aeval_def, Algebra.algebraMap_self,
    Polynomial.eval₂_id, RingHom.id_apply] at hQ
  have happ := Polynomial.aeval_bernoulli_add (R := ℚ) (e + 1) (0 : ℚ) (n : ℚ)
  simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
    zero_add] at happ
  rw [happ, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
    pow_zero, mul_one, add_sub_cancel_right] at hQ
  simp only [Polynomial.bernoulli_eval_zero] at hQ
  have he1_neQ : ((e : ℚ) + 1) ≠ 0 := by positivity
  have hcross : (((e + 1) * ∑ k ∈ Finset.range n, k ^ e : ℕ) : ℚ) =
      ∑ j ∈ Finset.range (e + 1),
        ((e + 1).choose j : ℚ) * _root_.bernoulli j * (n : ℚ) ^ (e + 1 - j) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    simp only [Nat.cast_pow]
    rw [hQ]
    field_simp [he1_neQ]
  have hcast := congr_arg (Rat.zmodOf p) hcross
  rw [Rat.zmodOf_natCast, Nat.cast_mul, Nat.cast_sum, Rat.zmodOf_sum] at hcast
  · simp only [Nat.cast_pow] at hcast
    rw [hcast]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < e + 1 := Finset.mem_range.mp hj
    have hB_ndvd : ¬ (p ∣ (_root_.bernoulli j).den) :=
      not_dvd_den_bernoulli_of_lt (by omega)
    have hB_int : Rat.IsModIntegral p (_root_.bernoulli j) :=
      Rat.isModIntegral_iff.mpr ((hp.coprime_iff_not_dvd.mpr hB_ndvd).symm)
    have hterm_eq : ((e + 1).choose j : ℚ) * _root_.bernoulli j * (n : ℚ) ^ (e + 1 - j) =
        _root_.bernoulli j * (((e + 1).choose j * n ^ (e + 1 - j) : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_pow]; ring
    rw [hterm_eq, zmodOf_mul hB_int (Rat.isModIntegral_natCast p _), Rat.zmodOf_natCast,
      Nat.cast_mul, Nat.cast_pow]
    change (_root_.bernoulli j : ZMod p) * _ = _
    ring
  · intro j hj
    have hj_lt : j < e + 1 := Finset.mem_range.mp hj
    have hB_ndvd : ¬ (p ∣ (_root_.bernoulli j).den) :=
      not_dvd_den_bernoulli_of_lt (by omega)
    have hB_int : Rat.IsModIntegral p (_root_.bernoulli j) :=
      Rat.isModIntegral_iff.mpr ((hp.coprime_iff_not_dvd.mpr hB_ndvd).symm)
    exact ((Rat.isModIntegral_natCast p _).mul hB_int).mul ((Rat.isModIntegral_natCast p n).pow _)

/-- Ascending binomial reflection modulo a prime $p$:
`((p - b).choose a : ZMod p) = (-1 : ZMod p) ^ a * ((b + a - 1).choose a : ZMod p)` for
`1 ≤ b`, `b + a < p`. -/
lemma choose_sub_prime_zmod {p a b : ℕ} [hp_fact : Fact p.Prime] (hb1 : 1 ≤ b)
    (hba : b + a < p) :
    ((p - b).choose a : ZMod p) = (-1 : ZMod p) ^ a * ((b + a - 1).choose a : ZMod p) := by
  have hp : p.Prime := hp_fact.out
  have ha_ndvd : ¬ (p ∣ a.factorial) := by
    induction a with
    | zero => exact hp.not_dvd_one
    | succ a ih =>
      rw [Nat.factorial_succ, hp.dvd_mul]
      rintro (h1 | h2)
      · have := Nat.le_of_dvd (by omega) h1; omega
      · exact ih (by omega) h2
  have ha_ne : (a.factorial : ZMod p) ≠ 0 := fun h0 ↦
    ha_ndvd ((ZMod.natCast_eq_zero_iff a.factorial p).mp h0)
  apply mul_left_cancel₀ ha_ne
  have h1 : (a.factorial : ZMod p) * ((p - b).choose a : ZMod p) =
      ∏ i ∈ Finset.range a, ((p - b - i : ℕ) : ZMod p) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have h2 : (a.factorial : ZMod p) * ((b + a - 1).choose a : ZMod p) =
      ∏ i ∈ Finset.range a, ((b + a - 1 - i : ℕ) : ZMod p) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hneg1 : (-1 : ZMod p) ^ a = ∏ _ ∈ Finset.range a, (-1 : ZMod p) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [h1, mul_left_comm, h2, hneg1, ← Finset.prod_mul_distrib]
  symm
  refine Finset.prod_bij (fun i _ ↦ a - 1 - i)
    (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
    (fun j hj ↦ ⟨a - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
      by have := Finset.mem_range.mp hj; omega⟩)
    (fun i hi ↦ ?_)
  have hi_lt : i < a := Finset.mem_range.mp hi
  have hsub1 : p - b - (a - 1 - i) = p - (b + a - 1 - i) := by omega
  have hle : b + a - 1 - i ≤ p := by omega
  rw [hsub1, Nat.cast_sub hle, ZMod.natCast_self, zero_sub, neg_one_mul]

/-- Signed-index addition multiplying signs and adding exponents:
$\mathrm{sgn}(x \oplus y) = \mathrm{sgn}(x)\mathrm{sgn}(y)$ and
$|x \oplus y| = |x| + |y|$. -/
def signedIndexAdd : SignedIndex → SignedIndex → SignedIndex
  | .pos a, .pos b => .pos ⟨a + b, Nat.add_pos_left a.2 _⟩
  | .pos a, .neg b => .neg ⟨a + b, Nat.add_pos_left a.2 _⟩
  | .neg a, .pos b => .neg ⟨a + b, Nat.add_pos_left a.2 _⟩
  | .neg a, .neg b => .pos ⟨a + b, Nat.add_pos_left a.2 _⟩

lemma signedIndexAdd_abs (x y : SignedIndex) :
    ((signedIndexAdd x y).abs : ℕ) = (x.abs : ℕ) + (y.abs : ℕ) := by
  cases x <;> cases y <;> rfl

lemma signedIndexRingSign_signedIndexAdd (R : Type*) [Ring R] (x y : SignedIndex) :
    signedIndexRingSign R (signedIndexAdd x y) =
      signedIndexRingSign R x * signedIndexRingSign R y := by
  cases x <;> cases y <;> simp [signedIndexAdd, signedIndexRingSign_def]

/-- Depth-$2$ reversal identity for finite Euler sums:
$\zeta_{\mathcal{A}}(x, y) = (\mathrm{sgn}(x)\mathrm{sgn}(y)(-1)^{|x|+|y|}) \bullet
  \zeta_{\mathcal{A}}(y, x)$. -/
theorem finiteEulerSum_pair_reverse (x y : SignedIndex) :
    finiteEulerSum [x, y] =
      ((signedIndexRingSign ℚ x * signedIndexRingSign ℚ y *
        (-1 : ℚ) ^ ((x.abs : ℕ) + (y.abs : ℕ)))) • finiteEulerSum [y, x] := by
  rw [finiteEulerSum_def, finiteEulerSum_def, rat_smul_mkKanekoZagier]
  refine mkKanekoZagier_eq_of_forall_odd_prime fun p hp2 ↦ ?_
  rcases p with ⟨p, hp⟩
  have : Fact p.Prime := ⟨hp⟩
  dsimp only at hp2
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  rw [descTruncatedEulerSum_def, descTruncatedEulerSum_def]
  have hlen1 : [x, y].length = 2 := rfl
  have hlen2 : [y, x].length = 2 := rfl
  let rev2 : DescBoundedTuple p [x, y].length ≃ DescBoundedTuple p [y, x].length :=
    { toFun := fun n ↦ ⟨fun j ↦ p - n.1 ⟨1 - j.1, by omega⟩,
        fun i j hij ↦ by
          have hi : i.1 < 2 := by omega
          have hj : j.1 < 2 := by omega
          have hlt : i.1 < j.1 := hij
          have h1 := n.2.1 (show (⟨1 - j.1, by omega⟩ : Fin [x, y].length) <
            ⟨1 - i.1, by omega⟩ by simp only [Fin.mk_lt_mk]; omega)
          have h2 := (n.2.2 ⟨1 - i.1, by omega⟩).2
          dsimp only; omega,
        fun j ↦ by
          have hj : j.1 < 2 := by omega
          have h1 := (n.2.2 ⟨1 - j.1, by omega⟩).1
          have h2 := (n.2.2 ⟨1 - j.1, by omega⟩).2
          dsimp only; omega⟩
      invFun := fun n ↦ ⟨fun j ↦ p - n.1 ⟨1 - j.1, by omega⟩,
        fun i j hij ↦ by
          have hi : i.1 < 2 := by omega
          have hj : j.1 < 2 := by omega
          have hlt : i.1 < j.1 := hij
          have h1 := n.2.1 (show (⟨1 - j.1, by omega⟩ : Fin [y, x].length) <
            ⟨1 - i.1, by omega⟩ by simp only [Fin.mk_lt_mk]; omega)
          have h2 := (n.2.2 ⟨1 - i.1, by omega⟩).2
          dsimp only; omega,
        fun j ↦ by
          have hj : j.1 < 2 := by omega
          have h1 := (n.2.2 ⟨1 - j.1, by omega⟩).1
          have h2 := (n.2.2 ⟨1 - j.1, by omega⟩).2
          dsimp only; omega⟩
      left_inv := fun n ↦ by
        ext j
        have hj : j.1 < 2 := by omega
        have h2 := (n.2.2 j).2
        dsimp only
        have hidx : (⟨1 - (1 - j.1), by omega⟩ : Fin [x, y].length) = j := by
          apply Fin.ext; dsimp only; omega
        rw [hidx]; omega
      right_inv := fun n ↦ by
        ext j
        have hj : j.1 < 2 := by omega
        have h2 := (n.2.2 j).2
        dsimp only
        have hidx : (⟨1 - (1 - j.1), by omega⟩ : Fin [y, x].length) = j := by
          apply Fin.ext; dsimp only; omega
        rw [hidx]; omega }
  refine Eq.trans (Fintype.sum_equiv rev2 _ (fun n : DescBoundedTuple p [y, x].length ↦
    ((signedIndexRingSign ℚ x * signedIndexRingSign ℚ y *
        (-1 : ℚ) ^ ((x.abs : ℕ) + (y.abs : ℕ)) : ℚ) : ZMod p) *
      ∏ j : Fin [y, x].length,
        ((signedIndexRingSign (ZMod p) [y, x][j]) ^ (n.1 j)) /
          ((n.1 j : ZMod p) ^ ([y, x][j].abs : ℕ))) fun n ↦ ?_) (Finset.mul_sum _ _ _).symm
  simp only [List.length_cons, List.length_nil]
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Fin.getElem_fin, Fin.zero_eta, Fin.val_zero, Nat.sub_zero, Fin.mk_one, Fin.val_one,
    Nat.sub_self, List.getElem_cons_zero, List.getElem_cons_succ, rev2, Equiv.coe_fn_mk]
  have hcast_coeff :
      ((signedIndexRingSign ℚ x * signedIndexRingSign ℚ y *
        (-1 : ℚ) ^ ((x.abs : ℕ) + (y.abs : ℕ)) : ℚ) : ZMod p) =
      signedIndexRingSign (ZMod p) x * signedIndexRingSign (ZMod p) y *
        (-1 : ZMod p) ^ ((x.abs : ℕ) + (y.abs : ℕ)) := by
    have hq : signedIndexRingSign ℚ x * signedIndexRingSign ℚ y *
        (-1 : ℚ) ^ ((x.abs : ℕ) + (y.abs : ℕ)) =
        ((signedIndexRingSign ℤ x * signedIndexRingSign ℤ y *
          (-1 : ℤ) ^ ((x.abs : ℕ) + (y.abs : ℕ)) : ℤ) : ℚ) := by
      cases x <;> cases y <;> simp [signedIndexRingSign_def]
    rw [hq, Rat.cast_intCast, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    cases x <;> cases y <;> simp [signedIndexRingSign_def]
  rw [hcast_coeff]
  have h0_lt : n.1 0 < p := (n.2.2 0).2
  have h1_lt : n.1 1 < p := (n.2.2 1).2
  rw [Nat.cast_sub h1_lt.le, Nat.cast_sub h0_lt.le, ZMod.natCast_self, zero_sub, zero_sub,
    neg_pow (n.1 1 : ZMod p), neg_pow (n.1 0 : ZMod p)]
  have hsgn_pow : ∀ (z : SignedIndex) (k : ℕ), k < p →
      (signedIndexRingSign (ZMod p) z) ^ (p - k) =
        signedIndexRingSign (ZMod p) z * (signedIndexRingSign (ZMod p) z) ^ k := by
    intro z k hkp
    cases z with
    | pos _ => simp [signedIndexRingSign_def]
    | neg _ =>
      simp only [signedIndexRingSign_def]
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hp_odd : Odd (p - (r + r)) := Nat.odd_iff.mpr (by omega)
        have hev_r : Even (r + r) := ⟨r, rfl⟩
        rw [hp_odd.neg_one_pow, hev_r.neg_one_pow, mul_one]
      · have hp_ev : Even (p - (2 * r + 1)) := Nat.even_iff.mpr (by omega)
        rw [hp_ev.neg_one_pow, (Nat.odd_iff.mpr (by omega)).neg_one_pow, mul_neg_one, neg_neg]
  rw [hsgn_pow y (n.1 1) h1_lt, hsgn_pow x (n.1 0) h0_lt]
  have hdiv_neg : ∀ (a b c : ZMod p), c ≠ 0 → a / (c * b) = c⁻¹ * (a / b) := by
    intro a b c hc; field_simp [hc]
  have hne1 : (-1 : ZMod p) ^ (x.abs : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hne2 : (-1 : ZMod p) ^ (y.abs : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hinv1 : ((-1 : ZMod p) ^ (x.abs : ℕ))⁻¹ = (-1 : ZMod p) ^ (x.abs : ℕ) := by
    rw [← inv_pow, inv_neg, inv_one]
  have hinv2 : ((-1 : ZMod p) ^ (y.abs : ℕ))⁻¹ = (-1 : ZMod p) ^ (y.abs : ℕ) := by
    rw [← inv_pow, inv_neg, inv_one]
  rw [hdiv_neg _ _ _ hne2, hdiv_neg _ _ _ hne1, hinv1, hinv2, pow_add]
  have hsx2 : (signedIndexRingSign (ZMod p) x) ^ 2 = 1 := by
    cases x <;> simp [signedIndexRingSign_def]
  have hsy2 : (signedIndexRingSign (ZMod p) y) ^ 2 = 1 := by
    cases y <;> simp [signedIndexRingSign_def]
  ring_nf
  rw [hsx2, hsy2, pow_mul', pow_mul']
  norm_num

/-- Depth-$1$ by depth-$1$ harmonic stuffle product for finite Euler sums:
$\zeta_{\mathcal{A}}(x) \zeta_{\mathcal{A}}(y) =
  \zeta_{\mathcal{A}}(x, y) + \zeta_{\mathcal{A}}(y, x) + \zeta_{\mathcal{A}}(x \oplus y)$. -/
theorem finiteEulerSum_singleton_mul_singleton (x y : SignedIndex) :
    finiteEulerSum [x] * finiteEulerSum [y] =
      finiteEulerSum [x, y] + finiteEulerSum [y, x] + finiteEulerSum [signedIndexAdd x y] := by
  rw [finiteEulerSum_def, finiteEulerSum_def, finiteEulerSum_def, finiteEulerSum_def]
  refine mkKanekoZagier_eq_of_forall_gt 0 fun p _ ↦ ?_
  rcases p with ⟨p, hp⟩
  have : Fact p.Prime := ⟨hp⟩
  change descTruncatedEulerSum (ZMod p) p [x] * descTruncatedEulerSum (ZMod p) p [y] =
    descTruncatedEulerSum (ZMod p) p [x, y] +
      descTruncatedEulerSum (ZMod p) p [y, x] +
      descTruncatedEulerSum (ZMod p) p [signedIndexAdd x y]
  rw [descTruncatedEulerSum_singleton (ZMod p) hp.pos x,
    descTruncatedEulerSum_singleton (ZMod p) hp.pos y,
    descTruncatedEulerSum_singleton (ZMod p) hp.pos (signedIndexAdd x y),
    descTruncatedEulerSum_def, descTruncatedEulerSum_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let f : ℕ → ZMod p :=
    fun k ↦ ((signedIndexRingSign (ZMod p) x) ^ k) / ((k : ZMod p) ^ (x.abs : ℕ))
  let g : ℕ → ZMod p :=
    fun k ↦ ((signedIndexRingSign (ZMod p) y) ^ k) / ((k : ZMod p) ^ (y.abs : ℕ))
  change (∑ k₁ ∈ Finset.Icc 1 (p - 1), ∑ k₂ ∈ Finset.Icc 1 (p - 1), f k₁ * g k₂) = _
  have hsplit_inner : ∀ k₁ ∈ Finset.Icc 1 (p - 1),
      (∑ k₂ ∈ Finset.Icc 1 (p - 1), f k₁ * g k₂) =
        (∑ k₂ ∈ (Finset.Icc 1 (p - 1)).filter (· < k₁), f k₁ * g k₂) +
        (∑ k₂ ∈ (Finset.Icc 1 (p - 1)).filter (k₁ < ·), f k₁ * g k₂) +
        f k₁ * g k₁ := by
    intro k₁ hk₁
    have hk1_lo : 1 ≤ k₁ := (Finset.mem_Icc.mp hk₁).1
    have hk1_hi : k₁ ≤ p - 1 := (Finset.mem_Icc.mp hk₁).2
    have hpart : Finset.Icc 1 (p - 1) =
        insert k₁ ((Finset.Icc 1 (p - 1)).filter (· < k₁) ∪
          (Finset.Icc 1 (p - 1)).filter (k₁ < ·)) := by
      ext k₂
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      omega
    have hnotMem : k₁ ∉ (Finset.Icc 1 (p - 1)).filter (· < k₁) ∪
        ((Finset.Icc 1 (p - 1)).filter (k₁ < ·)) := by
      simp only [Finset.mem_union, Finset.mem_filter]; omega
    have hdisj : Disjoint ((Finset.Icc 1 (p - 1)).filter (· < k₁))
        ((Finset.Icc 1 (p - 1)).filter (k₁ < ·)) := by
      rw [Finset.disjoint_left]
      intro k₂ h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_insert hnotMem, Finset.sum_union hdisj]
    ring
  rw [Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · have hp0 : 0 < p := hp.pos
      rw [← Finset.sum_coe_sort (Finset.Icc 1 (p - 1))]
      simp_rw [← Finset.sum_coe_sort ((Finset.Icc 1 (p - 1)).filter _)]
      let eGT : (Σ k₁ : Finset.Icc 1 (p - 1),
          ((Finset.Icc 1 (p - 1)).filter (· < k₁.1))) ≃
          DescBoundedTuple p [x, y].length :=
        { toFun := fun q ↦ ⟨fun i ↦ if i.1 = 0 then q.1.1 else q.2.1,
            fun i j hij ↦ by
              fin_cases i <;> fin_cases j
              all_goals simp only [Fin.mk_lt_mk, List.length_cons, List.length_nil, zero_add,
                one_ne_zero, ↓reduceIte] at hij ⊢
              all_goals try exact absurd hij (by omega)
              exact (Finset.mem_filter.mp q.2.2).2,
            fun i ↦ by
              fin_cases i
              · simp only [↓reduceIte]
                exact ⟨(Finset.mem_Icc.mp q.1.2).1,
                  by have := (Finset.mem_Icc.mp q.1.2).2; omega⟩
              · simp only [List.length_cons, List.length_nil, zero_add, one_ne_zero, ↓reduceIte]
                have hk2 := Finset.mem_Icc.mp (Finset.mem_filter.mp q.2.2).1
                exact ⟨hk2.1, by omega⟩⟩
          invFun := fun n ↦
            ⟨⟨n.1 0, Finset.mem_Icc.mpr ⟨(n.2.2 0).1, by have := (n.2.2 0).2; omega⟩⟩,
             ⟨n.1 1, Finset.mem_filter.mpr
               ⟨Finset.mem_Icc.mpr ⟨(n.2.2 1).1, by have := (n.2.2 1).2; omega⟩,
                n.2.1 (by decide : (0 : Fin 2) < 1)⟩⟩⟩
          left_inv := fun ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ ↦ rfl
          right_inv := fun n ↦ by
            ext i; fin_cases i <;> rfl }
      refine (Fintype.sum_sigma
        (fun q : Σ k₁ : Finset.Icc 1 (p - 1), ((Finset.Icc 1 (p - 1)).filter (· < k₁.1)) ↦
          f q.1.1 * g q.2.1)).symm.trans
        (Fintype.sum_equiv eGT (fun q ↦ f q.1.1 * g q.2.1) _ fun q ↦ ?_)
      simp [eGT, f, g, Fin.prod_univ_two, div_mul_div_comm]
    · have hp0 : 0 < p := hp.pos
      rw [← Finset.sum_coe_sort (Finset.Icc 1 (p - 1))]
      simp_rw [← Finset.sum_coe_sort ((Finset.Icc 1 (p - 1)).filter _)]
      let eLT : (Σ k₁ : Finset.Icc 1 (p - 1),
          ((Finset.Icc 1 (p - 1)).filter (k₁.1 < ·))) ≃
          DescBoundedTuple p [y, x].length :=
        { toFun := fun q ↦ ⟨fun i ↦ if i.1 = 0 then q.2.1 else q.1.1,
            fun i j hij ↦ by
              fin_cases i <;> fin_cases j
              all_goals simp only [Fin.mk_lt_mk, List.length_cons, List.length_nil, zero_add,
                one_ne_zero, ↓reduceIte] at hij ⊢
              all_goals try exact absurd hij (by omega)
              exact (Finset.mem_filter.mp q.2.2).2,
            fun i ↦ by
              fin_cases i
              · simp only [↓reduceIte]
                have hk2 := Finset.mem_Icc.mp (Finset.mem_filter.mp q.2.2).1
                exact ⟨hk2.1, by omega⟩
              · simp only [List.length_cons, List.length_nil, zero_add, one_ne_zero, ↓reduceIte]
                exact ⟨(Finset.mem_Icc.mp q.1.2).1,
                  by have := (Finset.mem_Icc.mp q.1.2).2; omega⟩⟩
          invFun := fun n ↦
            ⟨⟨n.1 1, Finset.mem_Icc.mpr ⟨(n.2.2 1).1, by have := (n.2.2 1).2; omega⟩⟩,
             ⟨n.1 0, Finset.mem_filter.mpr
               ⟨Finset.mem_Icc.mpr ⟨(n.2.2 0).1, by have := (n.2.2 0).2; omega⟩,
                n.2.1 (by decide : (0 : Fin 2) < 1)⟩⟩⟩
          left_inv := fun ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ ↦ rfl
          right_inv := fun n ↦ by
            ext i; fin_cases i <;> rfl }
      refine (Fintype.sum_sigma
        (fun q : Σ k₁ : Finset.Icc 1 (p - 1), ((Finset.Icc 1 (p - 1)).filter (k₁.1 < ·)) ↦
          f q.1.1 * g q.2.1)).symm.trans
        (Fintype.sum_equiv eLT (fun q ↦ f q.1.1 * g q.2.1) _ fun q ↦ ?_)
      simp [eLT, f, g, Fin.prod_univ_two, div_mul_div_comm, mul_comm]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [f, g, signedIndexRingSign_signedIndexAdd, signedIndexAdd_abs, mul_pow, pow_add,
      div_mul_div_comm]

end PrimewiseHelpers

end Papers.arxiv_2403_18075
