module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Nikolay Poluyanenko,
   Emanuele Frontoni, Marco Arnesano, Oleksii Smirnov, "Evolutionary Approach to S-box
   Generation: Optimizing Nonlinear Substitutions in Symmetric Ciphers", arXiv:2407.03510,
   https://arxiv.org/abs/2407.03510. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.Code.ReedMuller
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2407_03510.Defs

import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cryptographic Criteria for S-Boxes and Finite-Field Inversion Bounds

Formalizes the mathematical properties of S-box cryptographic criteria from Sections 3.1 and 3.2
of `arXiv:2407.03510` (`paper.md:66-135`), connecting them to
`CslibFrontier.Foundations.BooleanAnalysis.{Fourier,LowDegree,Mobius}` and
`CslibFrontier.Foundations.Data.Code.ReedMuller`.

## Main results

- `Papers.arxiv_2407_03510.walshHadamard_eq_two_pow_mul_fourierCoeff`: exact bridge between
  the S-box Walsh-Hadamard transform and `Cslib.BitString.fourierCoeff`.
- `Papers.arxiv_2407_03510.sum_walshHadamard_sq`: Parseval's identity for S-box component
  functions.
- `Papers.arxiv_2407_03510.nonlinearity_le_hammingDist_reedMuller` and
  `Papers.arxiv_2407_03510.exists_hammingDist_reedMuller_eq_nonlinearity`: exact equivalence
  between the Walsh-Hadamard nonlinearity formula (`paper.md:77`) and minimum Hamming distance to
  first-order Reed-Muller (affine) Boolean functions (`Cslib.Code.reedMuller (ZMod 2) n 1`).
- `Papers.arxiv_2407_03510.nonlinearity_le_bent_bound` and
  `Papers.arxiv_2407_03510.nonlinearity_le_118_of_isBalanced_eight`: bent and balanced
  nonlinearity upper bounds (including `NL(S) ≤ 118` for balanced `8 × 8` S-boxes).
- `Papers.arxiv_2407_03510.isBalanced_iff_bijective`,
  `Papers.arxiv_2407_03510.isBalanced_iff_walshHadamard_zero`: balancedness characterizations.
- `Papers.arxiv_2407_03510.even_differentialUniformity`,
  `Papers.arxiv_2407_03510.two_le_differentialUniformity`,
  `Papers.arxiv_2407_03510.differentialUniformity_symm`: differential uniformity properties.
- `Papers.arxiv_2407_03510.algebraicDegree_eq_sup_coord`,
  `Papers.arxiv_2407_03510.algebraicDegree_le_sub_one_of_isBalanced`: algebraic degree
  characterization and upper bound for balanced S-boxes.
- `Papers.arxiv_2407_03510.invSBox` and
  `Papers.arxiv_2407_03510.invSBox_differentialUniformity_le_four`: finite-field inversion
  S-boxes (AES family, `paper.md:25, 41, 125-127`) are bijective involutions with differential
  uniformity at most `4`.
-/

public section

namespace Papers.arxiv_2407_03510

open Finset

/-! ### 1. Private Helpers, Walsh-Hadamard Fourier Bridge, and Parseval's Identity -/

/-- `zmod2EquivBool` as an additive homomorphism from `ZMod 2` to the Boolean ring `Bool`. -/
private def zmod2AddHomBool : ZMod 2 →+ Bool where
  toFun := zmod2EquivBool
  map_zero' := zmod2EquivBool_zero
  map_add' a b := by
    rw [zmod2EquivBool_add]
    rfl

private theorem zmod2_vec_add_self {n : ℕ} (u : Fin n → ZMod 2) : u + u = 0 := by
  ext i
  rcases zmod2_eq_zero_or_one (u i) with h | h
  · simp [h]
  · change u i + u i = 0
    rw [h]
    decide

private theorem totalDegree_sum_le {σ R ι : Type*} [CommSemiring R] {s : Finset ι}
    {f : ι → MvPolynomial σ R} {d : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem totalDegree_prod_le {σ R ι : Type*} [CommSemiring R] {s : Finset ι}
    {f : ι → MvPolynomial σ R} :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private theorem even_card_of_involution {α : Type*} (s : Finset α)
    (f : α → α) (hmem : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x)
    (hne : ∀ x ∈ s, f x ≠ x) : Even s.card := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind m ih =>
    rcases Finset.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · rw [← hn]
      exact ⟨0, by simp⟩
    · let t := (s.erase x).erase (f x)
      have hfx_mem : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne x hx, hmem x hx⟩
      have hcard_t : t.card + 2 = s.card := by
        have h1 : t.card + 1 = (s.erase x).card := Finset.card_erase_add_one hfx_mem
        have h2 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
        omega
      have ht_even : Even t.card := by
        refine ih t.card (by omega) t ?_ ?_ ?_ rfl
        · intro y hy
          have hy_ne_fx : y ≠ f x := (Finset.mem_erase.mp hy).1
          have hy_er : y ∈ s.erase x := (Finset.mem_erase.mp hy).2
          have hy_ne_x : y ≠ x := (Finset.mem_erase.mp hy_er).1
          have hy_s : y ∈ s := (Finset.mem_erase.mp hy_er).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hy_s⟩⟩
          · intro hfy
            have := congrArg f hfy
            rw [hinv y hy_s, hinv x hx] at this
            exact hy_ne_x this
          · intro hfy
            have := congrArg f hfy
            rw [hinv y hy_s] at this
            exact hy_ne_fx this
        · intro y hy
          exact hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
        · intro y hy
          exact hne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      obtain ⟨k, hk⟩ := ht_even
      exact ⟨k + 1, by omega⟩

private theorem charTwo_two_eq_zero {K : Type*} [Semiring K] [Algebra (ZMod 2) K] :
    (2 : K) = 0 := by
  have hchar : (2 : ZMod 2) = 0 := by decide
  calc
    (2 : K) = algebraMap (ZMod 2) K 2 := (map_ofNat (algebraMap (ZMod 2) K) 2).symm
    _ = algebraMap (ZMod 2) K 0 := by rw [hchar]
    _ = 0 := map_zero _

/-- Translating dot product over `𝔽₂ⁿ` to `Cslib.parityOn` on `Cslib.BitString n`. -/
theorem zmod2EquivBool_dotProduct {n : ℕ} (a x : Fin n → ZMod 2) :
    zmod2EquivBool (a ⬝ᵥ x) = Cslib.parityOn (maskSupport a) (f2EquivBitString n x) := by
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ a i = 1) = maskSupport a := by
    ext i
    simp
  have hsum : a ⬝ᵥ x = ∑ i ∈ maskSupport a, x i := by
    unfold dotProduct
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ a i = 1)]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i ↦ a i = 1), a i * x i =
        ∑ i ∈ maskSupport a, x i := by
      rw [hfilt]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [mem_maskSupport_iff.mp hi, one_mul]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ a i = 1), a i * x i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : a i ≠ 1 := (Finset.mem_filter.mp hi).2
      rcases zmod2_eq_zero_or_one (a i) with h0 | h1
      · simp [h0]
      · exact absurd h1 hne
    rw [h1, h2, add_zero]
  rw [hsum, Cslib.parityOn_eq_sum]
  simp_rw [f2EquivBitString_apply]
  change zmod2AddHomBool (∑ i ∈ maskSupport a, x i) =
    ∑ i ∈ maskSupport a, zmod2AddHomBool (x i)
  exact map_sum zmod2AddHomBool x (maskSupport a)

/-- Sign of a single `ZMod 2` bit as `(-1 : ℝ) ^ a.val = Cslib.BitString.signVal`. -/
theorem neg_one_pow_zmod2_val_eq_signVal (a : ZMod 2) :
    (-1 : ℝ) ^ a.val = Cslib.BitString.signVal (zmod2EquivBool a) := by
  rw [zmod2_val_eq_toNat, Cslib.BitString.signVal_eq_neg_one_pow]

/-- Exact bridge between the S-box Walsh-Hadamard transform and `Cslib.BitString.fourierCoeff`. -/
theorem walshHadamard_eq_two_pow_mul_fourierCoeff {n m : ℕ} (S : SBox n m)
    (b : Fin m → ZMod 2) (a : Fin n → ZMod 2) :
    (walshHadamard S b a : ℝ) =
      (2 : ℝ) ^ n * Cslib.BitString.fourierCoeff
        (fun y : Cslib.BitString n ↦
          Cslib.BitString.signVal
            (zmod2EquivBool (componentFunc S b ((f2EquivBitString n).symm y))))
        (maskSupport a) := by
  rw [Cslib.BitString.fourierCoeff_eq_sum, Fintype.card_fin]
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  rw [mul_div_cancel₀ _ h2, walshHadamard_eq_sum, Int.cast_sum]
  refine Fintype.sum_equiv (f2EquivBitString n) _ _ fun x ↦ ?_
  rw [Int.cast_pow, Int.cast_neg, Int.cast_one, neg_one_pow_zmod2_val_eq_signVal,
    zmod2EquivBool_add, Cslib.BitString.signVal_xor, Cslib.BitString.chi_eq_signVal_parityOn,
    ← zmod2EquivBool_dotProduct a x, Equiv.symm_apply_apply, componentFunc_apply]

/-- Parseval's identity in `ℝ` for every component function of an S-box, derived directly from
`Cslib.BitString.sum_fourierCoeff_sq_signVal`. -/
theorem sum_walshHadamard_sq_real {n m : ℕ} (S : SBox n m) (b : Fin m → ZMod 2) :
    ∑ a : Fin n → ZMod 2, (walshHadamard S b a : ℝ) ^ 2 = (2 : ℝ) ^ (2 * n) := by
  have hparseval := Cslib.BitString.sum_fourierCoeff_sq_signVal
    (fun y : Cslib.BitString n ↦
      zmod2EquivBool (componentFunc S b ((f2EquivBitString n).symm y)))
  have hrew :
      ∑ a : Fin n → ZMod 2, (walshHadamard S b a : ℝ) ^ 2 =
        (2 : ℝ) ^ (2 * n) *
          ∑ U : Finset (Fin n),
            Cslib.BitString.fourierCoeff
              (fun y : Cslib.BitString n ↦
                Cslib.BitString.signVal
                  (zmod2EquivBool (componentFunc S b ((f2EquivBitString n).symm y)))) U ^ 2 := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (maskSupportEquiv n) _ _ fun a ↦ ?_
    rw [walshHadamard_eq_two_pow_mul_fourierCoeff, mul_pow, ← pow_mul, mul_comm n 2,
      maskSupportEquiv_apply]
  rw [hrew, hparseval, mul_one]

/-- Parseval's identity in `ℤ` for every component function of an S-box. -/
theorem sum_walshHadamard_sq {n m : ℕ} (S : SBox n m) (b : Fin m → ZMod 2) :
    ∑ a : Fin n → ZMod 2, walshHadamard S b a ^ 2 = (2 : ℤ) ^ (2 * n) := by
  have h := sum_walshHadamard_sq_real S b
  exact_mod_cast h

/-- For `e : Equiv.Perm (𝔽₂ⁿ)`, the Walsh-Hadamard transform of `e.symm` is the transpose of
that of `e`. -/
theorem walshHadamard_symm {n : ℕ} (e : Equiv.Perm (Fin n → ZMod 2))
    (b a : Fin n → ZMod 2) :
    walshHadamard (fun x ↦ e.symm x) b a = walshHadamard (fun x ↦ e x) a b := by
  rw [walshHadamard_eq_sum, walshHadamard_eq_sum]
  refine Fintype.sum_equiv e.symm _ _ fun x ↦ ?_
  rw [Equiv.apply_symm_apply, add_comm]

/-! ### 2. Nonlinearity, Hamming Distance to Affine Functions, and Upper Bounds -/

/-- First-order binary Reed-Muller codewords (`Cslib.Code.reedMuller (ZMod 2) n 1`) are exactly
the affine Boolean functions `x ↦ a ⬝ᵥ x + c`. -/
theorem mem_reedMuller_one_iff_affine {n : ℕ} {g : (Fin n → ZMod 2) → ZMod 2} :
    g ∈ Cslib.Code.reedMuller (ZMod 2) n 1 ↔
      ∃ (a : Fin n → ZMod 2) (c : ZMod 2), g = fun x ↦ a ⬝ᵥ x + c := by
  rw [Cslib.Code.mem_reedMuller]
  constructor
  · rintro ⟨P, hdeg, rfl⟩
    refine ⟨fun i ↦ P.coeff (Finsupp.single i 1), P.coeff 0, ?_⟩
    ext x
    rw [MvPolynomial.eval_eq']
    have hsplit : P.support ⊆ insert 0 (Finset.univ.image fun i : Fin n ↦ Finsupp.single i 1) := by
      intro d hd
      have hsum : d.sum (fun _ k ↦ k) ≤ 1 :=
        (Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ k ↦ k) hd).trans hdeg
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsum with h0 | h1
      · have hd0 : d = 0 := by
          ext i
          by_contra hi
          have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr hi
          have hle : d i ≤ d.sum (fun _ k ↦ k) :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
          have hpos : 0 < d i := Nat.pos_of_ne_zero hi
          omega
        exact Finset.mem_insert.mpr (Or.inl hd0)
      · have hne : d.support.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have : d.sum (fun _ k ↦ k) = 0 := by simp [Finsupp.sum, hempty]
          omega
        obtain ⟨i, hi⟩ := hne
        have hdi_pos : 1 ≤ d i :=
          Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
        have hdi_le : d i ≤ 1 := by
          have hle := Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _) hi
          exact hle.trans h1.le
        have hdi_eq : d i = 1 := le_antisymm hdi_le hdi_pos
        have hd_eq : d = Finsupp.single i 1 := by
          ext j
          by_cases hji : j = i
          · subst hji
            simp [hdi_eq]
          · rw [Finsupp.single_eq_of_ne hji]
            by_contra hj0
            have hjmem : j ∈ d.support := Finsupp.mem_support_iff.mpr hj0
            have hjpos : 1 ≤ d j := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hj0)
            have hpair : d i + d j ≤ d.sum (fun _ k ↦ k) := by
              have hsub : ({i, j} : Finset (Fin n)) ⊆ d.support := by
                intro k hk
                simp only [Finset.mem_insert, Finset.mem_singleton] at hk
                rcases hk with rfl | rfl <;> assumption
              have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k ↦ d k) hsub
                (fun _ _ _ ↦ Nat.zero_le _)
              rw [Finset.sum_pair (Ne.symm hji)] at this
              exact this
            omega
        exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hd_eq.symm⟩))
    rw [Finset.sum_subset hsplit (fun d _ hd ↦ by simp [MvPolynomial.notMem_support_iff.mp hd])]
    have h0_notMem :
        (0 : Fin n →₀ ℕ) ∉ Finset.univ.image (fun i : Fin n ↦ Finsupp.single i 1) := by
      simp [Finsupp.single_eq_zero]
    rw [Finset.sum_insert h0_notMem, add_comm]
    congr 1
    · rw [Finset.sum_image
        (fun i _ j _ hij ↦ (Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp hij)]
      unfold dotProduct
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hprod : (∏ j : Fin n, x j ^ (Finsupp.single i 1) j) = x i := by
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hji
          rw [Finsupp.single_eq_of_ne hji, pow_zero]
        · intro h
          exact absurd (Finset.mem_univ i) h
      rw [hprod]
    · simp
  · rintro ⟨a, c, rfl⟩
    refine ⟨MvPolynomial.C c + ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i, ?_, ?_⟩
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      refine totalDegree_sum_le fun i _ ↦ ?_
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    · ext x
      simp [dotProduct, add_comm]

/-- Relating a single Walsh-Hadamard coefficient `WHT_S(b, a)` to the Hamming distance between
`b ⬝ᵥ S` and the linear function `x ↦ a ⬝ᵥ x`. -/
theorem walshHadamard_eq_two_pow_sub_two_mul_hammingDist {n m : ℕ} (S : SBox n m)
    (b : Fin m → ZMod 2) (a : Fin n → ZMod 2) :
    walshHadamard S b a =
      (2 : ℤ) ^ n - 2 * (hammingDist (componentFunc S b) (fun x ↦ a ⬝ᵥ x) : ℤ) := by
  have hterm : ∀ x : Fin n → ZMod 2,
      (-1 : ℤ) ^ (b ⬝ᵥ S x + a ⬝ᵥ x).val =
        1 - 2 * (if componentFunc S b x ≠ a ⬝ᵥ x then (1 : ℤ) else 0) := by
    intro x
    simp only [componentFunc_apply]
    rcases zmod2_eq_zero_or_one (b ⬝ᵥ S x) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (a ⬝ᵥ x) with h2 | h2 <;>
      rw [h1, h2] <;> decide
  rw [walshHadamard_eq_sum]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole]
  simp [hammingDist]

/-- Relating `-WHT_S(b, a)` to the Hamming distance between `b ⬝ᵥ S` and the complemented affine
function `x ↦ a ⬝ᵥ x + 1`. -/
theorem neg_walshHadamard_eq_two_pow_sub_two_mul_hammingDist {n m : ℕ} (S : SBox n m)
    (b : Fin m → ZMod 2) (a : Fin n → ZMod 2) :
    -walshHadamard S b a =
      (2 : ℤ) ^ n - 2 * (hammingDist (componentFunc S b) (fun x ↦ a ⬝ᵥ x + 1) : ℤ) := by
  have hcompl :
      hammingDist (componentFunc S b) (fun x ↦ a ⬝ᵥ x) +
        hammingDist (componentFunc S b) (fun x ↦ a ⬝ᵥ x + 1) = 2 ^ n := by
    have hdisj :
        (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ componentFunc S b x ≠ a ⬝ᵥ x + 1) =
          (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ ¬ (componentFunc S b x ≠ a ⬝ᵥ x)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, componentFunc_apply]
      rcases zmod2_eq_zero_or_one (b ⬝ᵥ S x) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (a ⬝ᵥ x) with h2 | h2 <;>
        rw [h1, h2] <;> decide
    unfold hammingDist
    rw [hdisj, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have h1 := walshHadamard_eq_two_pow_sub_two_mul_hammingDist S b a
  have h2 : (hammingDist (componentFunc S b) (fun x ↦ a ⬝ᵥ x) : ℤ) +
      (hammingDist (componentFunc S b) (fun x ↦ a ⬝ᵥ x + 1) : ℤ) = (2 : ℤ) ^ n := by
    exact_mod_cast hcompl
  linarith

/-- For every nonzero component function `b ⬝ᵥ S` and every affine function
`g ∈ Cslib.Code.reedMuller (ZMod 2) n 1`, the S-box nonlinearity satisfies
`NL(S) ≤ hammingDist (b ⬝ᵥ S) g` (`paper.md:75-78`). -/
theorem nonlinearity_le_hammingDist_reedMuller {n m : ℕ} (hn : 1 ≤ n) (S : SBox n m)
    {b : Fin m → ZMod 2} (hb : b ≠ 0) {g : (Fin n → ZMod 2) → ZMod 2}
    (hg : g ∈ Cslib.Code.reedMuller (ZMod 2) n 1) :
    nonlinearity S ≤ (hammingDist (componentFunc S b) g : ℝ) := by
  obtain ⟨a, c, rfl⟩ := mem_reedMuller_one_iff_affine.mp hg
  have hle : ((walshHadamard S b a).natAbs : ℝ) ≤ (maxAbsWalsh S : ℝ) := by
    exact_mod_cast walshHadamard_natAbs_le_maxAbsWalsh S hb a
  have habs : |(walshHadamard S b a : ℝ)| ≤ (maxAbsWalsh S : ℝ) := by
    have hnat : ((walshHadamard S b a).natAbs : ℝ) = |(walshHadamard S b a : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rwa [hnat] at hle
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [nonlinearity_eq_sub]
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · have hW : (walshHadamard S b a : ℝ) =
        (2 : ℝ) ^ n - 2 * (hammingDist (componentFunc S b) (fun x ↦ a ⬝ᵥ x + 0) : ℝ) := by
      have h := walshHadamard_eq_two_pow_sub_two_mul_hammingDist S b a
      have hfun : (fun x : Fin n → ZMod 2 ↦ a ⬝ᵥ x + 0) = fun x ↦ a ⬝ᵥ x := by
        ext x; simp
      rw [hfun]
      exact_mod_cast h
    have hle1 : (walshHadamard S b a : ℝ) ≤ (maxAbsWalsh S : ℝ) :=
      (le_abs_self _).trans habs
    linarith
  · have hW : -(walshHadamard S b a : ℝ) =
        (2 : ℝ) ^ n - 2 * (hammingDist (componentFunc S b) (fun x ↦ a ⬝ᵥ x + 1) : ℝ) := by
      have h := neg_walshHadamard_eq_two_pow_sub_two_mul_hammingDist S b a
      exact_mod_cast h
    have hle2 : -(walshHadamard S b a : ℝ) ≤ (maxAbsWalsh S : ℝ) :=
      (neg_le_abs _).trans habs
    linarith

/-- For `1 ≤ n` and `1 ≤ m`, `nonlinearity S` is attained as the exact Hamming distance from
some nonzero component function `b ⬝ᵥ S` to some affine function
`g ∈ Cslib.Code.reedMuller (ZMod 2) n 1` (`paper.md:75-78`). -/
theorem exists_hammingDist_reedMuller_eq_nonlinearity {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (S : SBox n m) :
    ∃ b : Fin m → ZMod 2, b ≠ 0 ∧ ∃ g ∈ Cslib.Code.reedMuller (ZMod 2) n 1,
      (hammingDist (componentFunc S b) g : ℝ) = nonlinearity S := by
  obtain ⟨b, hb, a, hmax⟩ := exists_walshHadamard_natAbs_eq_maxAbsWalsh hm S
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [nonlinearity_eq_sub, ← hmax]
  by_cases hnonneg : 0 ≤ walshHadamard S b a
  · refine ⟨b, hb, fun x ↦ a ⬝ᵥ x,
      mem_reedMuller_one_iff_affine.mpr ⟨a, 0, by ext x; simp⟩, ?_⟩
    have hnat : ((walshHadamard S b a).natAbs : ℝ) = (walshHadamard S b a : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
        abs_of_nonneg (by exact_mod_cast hnonneg)]
    have hW : (walshHadamard S b a : ℝ) =
        (2 : ℝ) ^ n - 2 * (hammingDist (componentFunc S b) (fun x ↦ a ⬝ᵥ x) : ℝ) := by
      exact_mod_cast walshHadamard_eq_two_pow_sub_two_mul_hammingDist S b a
    linarith
  · refine ⟨b, hb, fun x ↦ a ⬝ᵥ x + 1, mem_reedMuller_one_iff_affine.mpr ⟨a, 1, rfl⟩, ?_⟩
    have hneg : walshHadamard S b a ≤ 0 := le_of_not_ge hnonneg
    have hnat : ((walshHadamard S b a).natAbs : ℝ) = -(walshHadamard S b a : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
        abs_of_nonpos (by exact_mod_cast hneg)]
    have hW : -(walshHadamard S b a : ℝ) =
        (2 : ℝ) ^ n - 2 * (hammingDist (componentFunc S b) (fun x ↦ a ⬝ᵥ x + 1) : ℝ) := by
      exact_mod_cast neg_walshHadamard_eq_two_pow_sub_two_mul_hammingDist S b a
    linarith

/-- For `1 ≤ n` and `1 ≤ m`, `nonlinearity S` is a nonnegative natural number. -/
theorem exists_nat_eq_nonlinearity {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (S : SBox n m) :
    ∃ k : ℕ, nonlinearity S = k := by
  obtain ⟨b, _, g, _, hg⟩ := exists_hammingDist_reedMuller_eq_nonlinearity hn hm S
  exact ⟨hammingDist (componentFunc S b) g, hg.symm⟩

/-- `nonlinearity S` is nonnegative whenever `1 ≤ n` and `1 ≤ m`. -/
theorem nonlinearity_nonneg {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (S : SBox n m) :
    0 ≤ nonlinearity S := by
  obtain ⟨k, hk⟩ := exists_nat_eq_nonlinearity hn hm S
  rw [hk]
  exact Nat.cast_nonneg k

/-- Parseval lower bound on the peak Walsh-Hadamard magnitude: `2 ^ n ≤ (maxAbsWalsh S) ^ 2`. -/
theorem two_pow_le_maxAbsWalsh_sq {n m : ℕ} (hm : 1 ≤ m) (S : SBox n m) :
    2 ^ n ≤ maxAbsWalsh S ^ 2 := by
  let b₀ : Fin m → ZMod 2 := fun _ ↦ 1
  have hb₀ : b₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h ⟨0, hm⟩)
  have hsum := sum_walshHadamard_sq S b₀
  have hbound : ∑ a : Fin n → ZMod 2, walshHadamard S b₀ a ^ 2 ≤
      (2 : ℤ) ^ n * (maxAbsWalsh S : ℤ) ^ 2 := by
    calc
      ∑ a : Fin n → ZMod 2, walshHadamard S b₀ a ^ 2
          ≤ ∑ _a : Fin n → ZMod 2, (maxAbsWalsh S : ℤ) ^ 2 := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            have hle : (walshHadamard S b₀ a).natAbs ≤ maxAbsWalsh S :=
              walshHadamard_natAbs_le_maxAbsWalsh S hb₀ a
            have hsq : ((walshHadamard S b₀ a).natAbs : ℤ) ^ 2 ≤ (maxAbsWalsh S : ℤ) ^ 2 := by
              gcongr
            simpa [Int.natAbs_sq] using hsq
      _ = (2 : ℤ) ^ n * (maxAbsWalsh S : ℤ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
              Fintype.card_fin, nsmul_eq_mul]
            norm_cast
  have hmul : (2 : ℤ) ^ n * (2 : ℤ) ^ n ≤ (2 : ℤ) ^ n * (maxAbsWalsh S : ℤ) ^ 2 := by
    rw [← pow_add, ← two_mul, ← hsum]
    exact hbound
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
  have hle_int : (2 : ℤ) ^ n ≤ (maxAbsWalsh S : ℤ) ^ 2 := le_of_mul_le_mul_left hmul h2pos
  exact_mod_cast hle_int

/-- Covering-radius (bent) upper bound on S-box nonlinearity:
`NL(S) ≤ 2^{n - 1} - 2^{n / 2 - 1}` for `1 ≤ m`. -/
theorem nonlinearity_le_bent_bound {n m : ℕ} (hm : 1 ≤ m) (S : SBox n m) :
    nonlinearity S ≤ (2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ ((n : ℝ) / 2 - 1) := by
  have hsq : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 ≤ (maxAbsWalsh S : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : ((n : ℝ) / 2) * (2 : ℕ) = (n : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    exact_mod_cast two_pow_le_maxAbsWalsh_sq hm S
  have hmax : (2 : ℝ) ^ ((n : ℝ) / 2) ≤ (maxAbsWalsh S : ℝ) := by
    nlinarith [sq_nonneg ((maxAbsWalsh S : ℝ) - (2 : ℝ) ^ ((n : ℝ) / 2)),
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((n : ℝ) / 2),
      Nat.cast_nonneg (α := ℝ) (maxAbsWalsh S)]
  have hdiv : (2 : ℝ) ^ ((n : ℝ) / 2 - 1) = (2 : ℝ) ^ ((n : ℝ) / 2) / 2 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  rw [nonlinearity_eq_sub, hdiv]
  linarith

/-- Specialization of the bent bound to `8 × 8` S-boxes: `NL(S) ≤ 120`. -/
theorem nonlinearity_le_120_eight (S : SBox 8 8) : nonlinearity S ≤ 120 := by
  have h := nonlinearity_le_bent_bound (n := 8) (m := 8) (by decide) S
  have h8 : ((2 : ℝ) ^ ((8 : ℕ) - 1) - (2 : ℝ) ^ (((8 : ℕ) : ℝ) / 2 - 1)) = 120 := by
    have hexp : ((8 : ℕ) : ℝ) / 2 - 1 = (3 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    norm_num
  linarith

/-! ### 3. Balancedness Characterizations and Balanced `8 × 8` Bound -/

/-- For an `n × m` S-box with `m ≤ n`, balancedness holds iff every output has preimage size
`2 ^ (n - m)` (`paper.md:88`). -/
theorem isBalanced_iff_card_fiber {n m : ℕ} (hmn : m ≤ n) (S : SBox n m) :
    IsBalanced S ↔
      ∀ y : Fin m → ZMod 2, (Finset.univ.filter fun x ↦ S x = y).card = 2 ^ (n - m) := by
  rw [isBalanced_iff]
  constructor
  · intro hbal y
    have hsum : ∑ y' : Fin m → ZMod 2, (Finset.univ.filter fun x ↦ S x = y').card = 2 ^ n := by
      rw [← Finset.card_biUnion (by
        intro y₁ _ y₂ _ hne
        exact Finset.disjoint_filter.mpr fun x _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂))]
      have hunion : (Finset.univ.biUnion fun y' : Fin m → ZMod 2 ↦
          Finset.univ.filter fun x ↦ S x = y') = Finset.univ := by
        ext x
        simp
      rw [hunion, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hconst : ∑ y' : Fin m → ZMod 2, (Finset.univ.filter fun x ↦ S x = y').card =
        2 ^ m * (Finset.univ.filter fun x ↦ S x = y).card := by
      have heq : ∀ y' ∈ (Finset.univ : Finset (Fin m → ZMod 2)),
          (Finset.univ.filter fun x ↦ S x = y').card =
            (Finset.univ.filter fun x ↦ S x = y).card := fun y' _ ↦ hbal y' y
      rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        ZMod.card, Fintype.card_fin, smul_eq_mul]
    have hmul : 2 ^ m * (Finset.univ.filter fun x ↦ S x = y).card = 2 ^ m * 2 ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_of_le hmn, ← hsum, hconst]
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  · intro hcard y₁ y₂
    rw [hcard y₁, hcard y₂]

/-- An `n × n` S-box is balanced if and only if it is bijective. -/
theorem isBalanced_iff_bijective {n : ℕ} (S : SBox n n) :
    IsBalanced S ↔ Function.Bijective S := by
  rw [isBalanced_iff_card_fiber le_rfl S, Nat.sub_self, pow_zero]
  constructor
  · intro hcard
    have hsurj : Function.Surjective S := by
      intro y
      have hpos : 0 < (Finset.univ.filter fun x ↦ S x = y).card := by rw [hcard y]; decide
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      exact ⟨x, (Finset.mem_filter.mp hx).2⟩
    exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  · intro hbij y
    obtain ⟨x₀, hx₀⟩ := hbij.surjective y
    have hfilt : (Finset.univ.filter fun x ↦ S x = y) = {x₀} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hx ↦ hbij.injective (hx.trans hx₀.symm), fun hx ↦ hx ▸ hx₀⟩
    rw [hfilt, Finset.card_singleton]

/-- Walsh-Hadamard criterion for balancedness (Carlet [8]): an `n × m` S-box `S` is balanced
if and only if `WHT_S(b, 0) = 0` for all nonzero output masks `b ∈ 𝔽₂ᵐ \ {0}`. -/
theorem isBalanced_iff_walshHadamard_zero {n m : ℕ} (S : SBox n m) :
    IsBalanced S ↔ ∀ b : Fin m → ZMod 2, b ≠ 0 → walshHadamard S b 0 = 0 := by
  let fib : Cslib.BitString m → ℝ := fun u ↦
    ((Finset.univ.filter fun x : Fin n → ZMod 2 ↦ S x = (f2EquivBitString m).symm u).card : ℝ)
  have hfib_fourier : ∀ b : Fin m → ZMod 2,
      (walshHadamard S b 0 : ℝ) =
        (2 : ℝ) ^ m * Cslib.BitString.fourierCoeff fib (maskSupport b) := by
    intro b
    rw [Cslib.BitString.fourierCoeff_eq_sum, Fintype.card_fin,
      mul_div_cancel₀ _ (pow_ne_zero m two_ne_zero), walshHadamard_eq_sum, Int.cast_sum]
    have hgroup :
        (∑ x : Fin n → ZMod 2,
            (((-1 : ℤ) ^ (b ⬝ᵥ S x + (0 : Fin n → ZMod 2) ⬝ᵥ x).val : ℤ) : ℝ)) =
          ∑ y : Fin m → ZMod 2,
            ((Finset.univ.filter fun x : Fin n → ZMod 2 ↦ S x = y).card : ℝ) *
              (-1 : ℝ) ^ (b ⬝ᵥ y).val := by
      have hpart := Finset.sum_fiberwise (Finset.univ : Finset (Fin n → ZMod 2)) S
        (fun x ↦ (((-1 : ℤ) ^ (b ⬝ᵥ S x + (0 : Fin n → ZMod 2) ⬝ᵥ x).val : ℤ) : ℝ))
      rw [← hpart]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hterm : ∀ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ S x = y),
          (((-1 : ℤ) ^ (b ⬝ᵥ S x + (0 : Fin n → ZMod 2) ⬝ᵥ x).val : ℤ) : ℝ) =
            (-1 : ℝ) ^ (b ⬝ᵥ y).val := by
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
        simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hgroup]
    refine Fintype.sum_equiv (f2EquivBitString m) _ _ fun y ↦ ?_
    simp only [fib, Equiv.symm_apply_apply]
    rw [neg_one_pow_zmod2_val_eq_signVal, zmod2EquivBool_dotProduct,
      Cslib.BitString.chi_eq_signVal_parityOn]
  constructor
  · intro hbal b hb
    rw [isBalanced_iff] at hbal
    have hconst : ∃ c : ℝ, fib = fun _ ↦ c := by
      refine ⟨fib (f2EquivBitString m 0), funext fun u ↦ ?_⟩
      simp only [fib, Equiv.symm_apply_apply]
      exact_mod_cast hbal ((f2EquivBitString m).symm u) 0
    obtain ⟨c, hc⟩ := hconst
    have hW : (walshHadamard S b 0 : ℝ) = 0 := by
      rw [hfib_fourier b, hc, Cslib.BitString.fourierCoeff_const]
      have hne : maskSupport b ≠ ∅ := fun h ↦ hb (maskSupport_eq_empty_iff.mp h)
      simp [hne]
    exact_mod_cast hW
  · intro hzero
    rw [isBalanced_iff]
    intro y₁ y₂
    have hcoeff : ∀ U : Finset (Fin m), U ≠ ∅ → Cslib.BitString.fourierCoeff fib U = 0 := by
      intro U hU
      let b : Fin m → ZMod 2 := (maskSupportEquiv m).symm U
      have hbU : maskSupport b = U := by
        rw [← maskSupportEquiv_apply]
        exact (maskSupportEquiv m).apply_symm_apply U
      have hb0 : b ≠ 0 := fun h ↦ hU (by rw [← hbU, maskSupport_eq_empty_iff]; exact h)
      have hW : (walshHadamard S b 0 : ℝ) = 0 := by exact_mod_cast hzero b hb0
      rw [hfib_fourier b, hbU] at hW
      exact (mul_eq_zero.mp hW).resolve_left (pow_ne_zero m two_ne_zero)
    have hfib_eq : ∀ u : Cslib.BitString m, fib u = Cslib.BitString.fourierCoeff fib ∅ := by
      intro u
      rw [← Cslib.BitString.sum_fourierCoeff_mul_chi fib u]
      rw [Finset.sum_eq_single (∅ : Finset (Fin m))]
      · simp
      · intro U _ hU
        rw [hcoeff U hU, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have heq : fib (f2EquivBitString m y₁) = fib (f2EquivBitString m y₂) := by
      rw [hfib_eq, hfib_eq]
    simp only [fib, Equiv.symm_apply_apply] at heq
    exact_mod_cast heq

/-- For a bijective `n × n` S-box, nonlinearity is invariant under inversion. -/
theorem nonlinearity_symm {n : ℕ} (e : Equiv.Perm (Fin n → ZMod 2)) :
    nonlinearity (fun x ↦ e.symm x) = nonlinearity (fun x ↦ e x) := by
  have hbal_e : IsBalanced (fun x ↦ e x) := (isBalanced_iff_bijective _).mpr e.bijective
  have hbal_s : IsBalanced (fun x ↦ e.symm x) := (isBalanced_iff_bijective _).mpr e.symm.bijective
  have hmax_le : ∀ (f : Equiv.Perm (Fin n → ZMod 2)),
      IsBalanced (fun x ↦ f x) → IsBalanced (fun x ↦ f.symm x) →
        maxAbsWalsh (fun x ↦ f.symm x) ≤ maxAbsWalsh (fun x ↦ f x) := by
    intro f hbf hbfs
    rw [maxAbsWalsh_le_iff]
    intro b hb a
    by_cases ha : a = 0
    · subst ha
      rw [(isBalanced_iff_walshHadamard_zero _).mp hbfs b hb]
      simp
    · rw [walshHadamard_symm f b a]
      exact walshHadamard_natAbs_le_maxAbsWalsh (fun x ↦ f x) ha b
  have hmax : maxAbsWalsh (fun x ↦ e.symm x) = maxAbsWalsh (fun x ↦ e x) :=
    le_antisymm (hmax_le e hbal_e hbal_s) (by simpa using hmax_le e.symm hbal_s hbal_e)
  rw [nonlinearity_eq_sub, nonlinearity_eq_sub, hmax]

/-- For a balanced S-box with `2 ≤ n`, every Walsh-Hadamard coefficient `WHT_S(b, a)` with
`b ≠ 0` is divisible by `4`. -/
theorem four_dvd_walshHadamard_of_isBalanced {n m : ℕ} (hn : 2 ≤ n) {S : SBox n m}
    (hbal : IsBalanced S) {b : Fin m → ZMod 2} (hb : b ≠ 0) (a : Fin n → ZMod 2) :
    (4 : ℤ) ∣ walshHadamard S b a := by
  by_cases ha : a = 0
  · subst ha
    rw [(isBalanced_iff_walshHadamard_zero S).mp hbal b hb]
    exact dvd_zero 4
  · have hW0 : walshHadamard S b 0 = 0 := (isBalanced_iff_walshHadamard_zero S).mp hbal b hb
    have hcomp_ones :
        (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ b ⬝ᵥ S x = 1).card = 2 ^ (n - 1) := by
      have h0 := walshHadamard_eq_two_pow_sub_two_mul_hammingDist S b 0
      rw [hW0] at h0
      have hhd : hammingDist (componentFunc S b) (fun x ↦ (0 : Fin n → ZMod 2) ⬝ᵥ x) =
          (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ b ⬝ᵥ S x = 1).card := by
        unfold hammingDist
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, componentFunc_apply,
          zero_dotProduct]
        rcases zmod2_eq_zero_or_one (b ⬝ᵥ S x) with h | h <;> simp [h]
      rw [hhd] at h0
      have hpow : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have heq : ((Finset.univ.filter fun x : Fin n → ZMod 2 ↦ b ⬝ᵥ S x = 1).card : ℤ) =
          (2 : ℤ) ^ (n - 1) := by linarith
      exact_mod_cast heq
    have hlin_ones :
        (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ a ⬝ᵥ x = 1).card = 2 ^ (n - 1) := by
      have hne : (maskSupport a).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr fun h ↦ ha (maskSupport_eq_empty_iff.mp h)
      have hcard := Cslib.card_filter_parityOn_eq hne true
      rw [Fintype.card_fin] at hcard
      have hbi : (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ a ⬝ᵥ x = 1).card =
          (Finset.univ.filter fun y : Cslib.BitString n ↦
            Cslib.parityOn (maskSupport a) y = true).card := by
        refine Finset.card_bij (fun x _ ↦ f2EquivBitString n x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rw [← zmod2EquivBool_dotProduct, hx, zmod2EquivBool_one]
        · intro x₁ _ x₂ _ h
          exact (f2EquivBitString n).injective h
        · intro y hy
          refine ⟨(f2EquivBitString n).symm y, ?_, Equiv.apply_symm_apply _ _⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          have h1 : zmod2EquivBool (a ⬝ᵥ (f2EquivBitString n).symm y) = true := by
            rw [zmod2EquivBool_dotProduct, Equiv.apply_symm_apply, hy]
          rcases zmod2_eq_zero_or_one (a ⬝ᵥ (f2EquivBitString n).symm y) with h0 | h1'
          · simp [h0] at h1
          · exact h1'
      rw [hbi, hcard]
    let A := Finset.univ.filter fun x : Fin n → ZMod 2 ↦ b ⬝ᵥ S x = 1
    let B := Finset.univ.filter fun x : Fin n → ZMod 2 ↦ a ⬝ᵥ x = 1
    have hdiff :
        (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ componentFunc S b x ≠ a ⬝ᵥ x) =
          symmDiff A B := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, componentFunc_apply,
        Finset.mem_symmDiff, A, B]
      rcases zmod2_eq_zero_or_one (b ⬝ᵥ S x) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (a ⬝ᵥ x) with h2 | h2 <;>
        simp [h1, h2]
    have hcard_sd : (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
      have h1 : (symmDiff A B).card = (A \ B).card + (B \ A).card := by
        rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
      have h2 := Finset.card_sdiff_add_card_inter A B
      have h3 := Finset.card_sdiff_add_card_inter B A
      rw [Finset.inter_comm] at h3
      omega
    have heven_hd : Even (hammingDist (componentFunc S b) (fun x ↦ a ⬝ᵥ x)) := by
      unfold hammingDist
      rw [hdiff]
      have hA : A.card = 2 ^ (n - 1) := hcomp_ones
      have hB : B.card = 2 ^ (n - 1) := hlin_ones
      refine ⟨2 ^ (n - 1) - (A ∩ B).card, ?_⟩
      omega
    obtain ⟨k, hk⟩ := heven_hd
    rw [walshHadamard_eq_two_pow_sub_two_mul_hammingDist, hk]
    have h4pow : (4 : ℤ) ∣ (2 : ℤ) ^ n := by
      refine ⟨(2 : ℤ) ^ (n - 2), ?_⟩
      have : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
      rw [this, ← pow_add, Nat.add_sub_of_le hn]
    have h4k : (4 : ℤ) ∣ 2 * ((k + k : ℕ) : ℤ) := by
      refine ⟨(k : ℤ), ?_⟩
      push_cast
      ring
    exact dvd_sub h4pow h4k

/-- Sharper nonlinearity bound for balanced `8 × 8` S-boxes: every balanced `8 × 8` S-box has
`NL(S) ≤ 118` (and an even integer nonlinearity). -/
theorem nonlinearity_le_118_of_isBalanced_eight {S : SBox 8 8} (hbal : IsBalanced S) :
    nonlinearity S ≤ 118 := by
  let b₀ : Fin 8 → ZMod 2 := fun _ ↦ 1
  have hb₀ : b₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h ⟨0, by decide⟩)
  have hsum := sum_walshHadamard_sq S b₀
  have hW0 : walshHadamard S b₀ 0 = 0 := (isBalanced_iff_walshHadamard_zero S).mp hbal b₀ hb₀
  have hsplit : ∑ a ∈ Finset.univ.erase (0 : Fin 8 → ZMod 2), walshHadamard S b₀ a ^ 2 =
      (2 : ℤ) ^ 16 := by
    have h := Finset.add_sum_erase Finset.univ (fun a : Fin 8 → ZMod 2 ↦ walshHadamard S b₀ a ^ 2)
      (Finset.mem_univ 0)
    rw [hW0, zero_pow (by decide), zero_add] at h
    simpa using h.trans hsum
  have hbound : (2 : ℤ) ^ 16 ≤ 255 * (maxAbsWalsh S : ℤ) ^ 2 := by
    rw [← hsplit]
    calc
      ∑ a ∈ Finset.univ.erase (0 : Fin 8 → ZMod 2), walshHadamard S b₀ a ^ 2
          ≤ ∑ _a ∈ Finset.univ.erase (0 : Fin 8 → ZMod 2), (maxAbsWalsh S : ℤ) ^ 2 := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            have hle := walshHadamard_natAbs_le_maxAbsWalsh S hb₀ a
            have hsq : ((walshHadamard S b₀ a).natAbs : ℤ) ^ 2 ≤ (maxAbsWalsh S : ℤ) ^ 2 := by
              gcongr
            simpa [Int.natAbs_sq] using hsq
      _ = 255 * (maxAbsWalsh S : ℤ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
            norm_num
  have h17 : 17 ≤ maxAbsWalsh S := by
    by_contra hlt
    have hle16 : maxAbsWalsh S ≤ 16 := by omega
    have hsq16 : (maxAbsWalsh S : ℤ) ^ 2 ≤ 16 ^ 2 := by
      have : (maxAbsWalsh S : ℤ) ≤ 16 := by exact_mod_cast hle16
      nlinarith
    linarith
  obtain ⟨b, hb, a, hmax⟩ := exists_walshHadamard_natAbs_eq_maxAbsWalsh (by decide) S
  have h4dvd : 4 ∣ maxAbsWalsh S := by
    rw [← hmax]
    have h4 := four_dvd_walshHadamard_of_isBalanced (by decide) hbal hb a
    exact Int.ofNat_dvd_left.mp h4
  have h20 : 20 ≤ maxAbsWalsh S := by
    obtain ⟨q, hq⟩ := h4dvd
    omega
  rw [nonlinearity_eq_sub]
  have h20r : (20 : ℝ) ≤ (maxAbsWalsh S : ℝ) := by exact_mod_cast h20
  norm_num
  linarith

/-! ### 4. Differential Uniformity Properties -/

/-- For every nonzero input difference `a ≠ 0`, `diffCount S a b` is even because `x ↦ x + a` is
a fixed-point-free involution on the solution set `{x : S(x) + S(x + a) = b}`. -/
theorem even_diffCount {n m : ℕ} (S : SBox n m) {a : Fin n → ZMod 2} (ha : a ≠ 0)
    (b : Fin m → ZMod 2) :
    Even (diffCount S a b) := by
  rw [diffCount_eq_card]
  refine even_card_of_involution _ (fun x : Fin n → ZMod 2 ↦ x + a) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [add_assoc, zmod2_vec_add_self, add_zero, add_comm]
    exact hx
  · intro x _
    rw [add_assoc, zmod2_vec_add_self, add_zero]
  · intro x _ hfix
    exact ha (add_eq_left.mp hfix)

/-- Differential uniformity is always even when `1 ≤ n`. -/
theorem even_differentialUniformity {n m : ℕ} (hn : 1 ≤ n) (S : SBox n m) :
    Even (differentialUniformity S) := by
  obtain ⟨a, ha, b, hmax⟩ := exists_diffCount_eq_differentialUniformity hn S
  rw [← hmax]
  exact even_diffCount S ha b

/-- The differential counts over all output differences `b ∈ 𝔽₂ᵐ` sum to `2 ^ n`. -/
theorem sum_diffCount_eq {n m : ℕ} (S : SBox n m) (a : Fin n → ZMod 2) :
    ∑ b : Fin m → ZMod 2, diffCount S a b = 2 ^ n := by
  simp_rw [diffCount_eq_card]
  rw [← Finset.card_biUnion (by
    intro b₁ _ b₂ _ hne
    exact Finset.disjoint_filter.mpr fun x _ h₁ h₂ ↦ hne (h₁.symm.trans h₂))]
  have hunion :
      (Finset.univ.biUnion fun b : Fin m → ZMod 2 ↦
        Finset.univ.filter fun x : Fin n → ZMod 2 ↦ S x + S (x + a) = b) = Finset.univ := by
    ext x
    simp
  rw [hunion, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- For every `n × m` S-box with `1 ≤ n`, differential uniformity is at least `2`. -/
theorem two_le_differentialUniformity {n m : ℕ} (hn : 1 ≤ n) (S : SBox n m) :
    2 ≤ differentialUniformity S := by
  let a : Fin n → ZMod 2 := fun _ ↦ 1
  have ha : a ≠ 0 := fun h ↦ one_ne_zero (congrFun h ⟨0, hn⟩)
  let b : Fin m → ZMod 2 := S 0 + S (0 + a)
  have hpos : 0 < diffCount S a b := by
    rw [diffCount_eq_card]
    exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨k, hk⟩ := even_diffCount S ha b
  have h2 : 2 ≤ diffCount S a b := by omega
  exact h2.trans (diffCount_le_differentialUniformity S ha b)

/-- Differential uniformity is at most `2 ^ n`. -/
theorem differentialUniformity_le_two_pow {n m : ℕ} (S : SBox n m) :
    differentialUniformity S ≤ 2 ^ n := by
  rw [differentialUniformity_le_iff]
  intro a _ b
  rw [diffCount_eq_card]
  calc
    (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ S x + S (x + a) = b).card
        ≤ (Finset.univ : Finset (Fin n → ZMod 2)).card := Finset.card_filter_le _ _
    _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- For a bijective `n × n` S-box, differential uniformity is invariant under inversion. -/
theorem differentialUniformity_symm {n : ℕ} (e : Equiv.Perm (Fin n → ZMod 2)) :
    differentialUniformity (fun x ↦ e.symm x) = differentialUniformity (fun x ↦ e x) := by
  have hdiff : ∀ (f : Equiv.Perm (Fin n → ZMod 2)) (a b : Fin n → ZMod 2),
      diffCount (fun x ↦ f.symm x) a b = diffCount (fun x ↦ f x) b a := by
    intro f a b
    rw [diffCount_eq_card, diffCount_eq_card]
    refine Finset.card_bij (fun x _ ↦ f.symm x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hxa : f.symm (x + a) = f.symm x + b := by
        have hsum := congrArg (fun t ↦ f.symm x + t) hx
        rw [← add_assoc, zmod2_vec_add_self, zero_add] at hsum
        exact hsum
      have happly := congrArg f hxa
      rw [Equiv.apply_symm_apply] at happly
      rw [← happly, Equiv.apply_symm_apply, ← add_assoc, zmod2_vec_add_self, zero_add]
    · intro x₁ _ x₂ _ h
      exact f.symm.injective h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨f y, ?_, Equiv.symm_apply_apply f y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hyb : f (y + b) = f y + a := by
        have hsum := congrArg (fun t ↦ f y + t) hy
        rw [← add_assoc, zmod2_vec_add_self, zero_add] at hsum
        exact hsum
      rw [Equiv.symm_apply_apply, ← hyb, Equiv.symm_apply_apply, ← add_assoc,
        zmod2_vec_add_self, zero_add]
  have hzero : ∀ (f : Equiv.Perm (Fin n → ZMod 2)) (a : Fin n → ZMod 2),
      a ≠ 0 → diffCount (fun x ↦ f x) a 0 = 0 := by
    intro f a ha
    rw [diffCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ h
    have hfx : f x = f (x + a) := by
      have hsum := congrArg (fun t ↦ f x + t) h
      rw [← add_assoc, zmod2_vec_add_self, zero_add, add_zero] at hsum
      exact hsum.symm
    exact ha (add_eq_left.mp (f.injective hfx).symm)
  have hle : ∀ (f : Equiv.Perm (Fin n → ZMod 2)),
      differentialUniformity (fun x ↦ f.symm x) ≤ differentialUniformity (fun x ↦ f x) := by
    intro f
    rw [differentialUniformity_le_iff]
    intro a ha b
    by_cases hb : b = 0
    · subst hb
      rw [hzero f.symm a ha]
      exact Nat.zero_le _
    · rw [hdiff f a b]
      exact diffCount_le_differentialUniformity (fun x ↦ f x) hb a
  exact le_antisymm (hle e) (by simpa using hle e.symm)

/-! ### 5. Algebraic Degree Characterizations and Balanced Upper Bound -/

/-- Exact bridge between `boolAlgDegree f ≤ d` and membership in `Cslib.BitString.lowDegree`. -/
theorem boolAlgDegree_le_iff_mem_lowDegree {k : ℕ} (f : (Fin k → ZMod 2) → ZMod 2) (d : ℕ) :
    boolAlgDegree f ≤ d ↔
      (fun y : Cslib.BitString k ↦ f ((f2EquivBitString k).symm y)) ∈
        Cslib.BitString.lowDegree (ZMod 2) (Fin k) d := by
  constructor
  · intro hdeg
    rw [boolAlgDegree_eq_totalDegree] at hdeg
    have heval := Cslib.BitString.eval_mem_lowDegree (R := ZMod 2) (anfPoly f) hdeg
    convert heval using 1
    ext y
    have hpt : (fun i ↦ Cslib.BitString.bitVal (ZMod 2) (y i)) = (f2EquivBitString k).symm y := by
      ext i; simp
    rw [hpt, eval_anfPoly]
  · intro hmem
    have hmob := Cslib.BitString.mem_lowDegree_iff_subsetMobius_eq_zero.mp hmem
    have hrecon :
        (fun y : Cslib.BitString k ↦ f ((f2EquivBitString k).symm y)) =
          ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun S ↦ #S ≤ d),
            Cslib.BitString.subsetMobius
              (fun T ↦ f ((f2EquivBitString k).symm fun i ↦ decide (i ∈ T))) S •
              Cslib.BitString.monomial (ZMod 2) S := by
      have hfull := Cslib.BitString.eq_sum_subsetMobius_smul_monomial
        (R := ZMod 2) (fun y : Cslib.BitString k ↦ f ((f2EquivBitString k).symm y))
      rw [hfull]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS ↦ ?_
      have hgt : d < #S := by
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
          not_le] at hS
        exact hS
      rw [hmob S hgt, zero_smul]
    let q : MvPolynomial (Fin k) (ZMod 2) :=
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun S ↦ #S ≤ d),
        MvPolynomial.C
          (Cslib.BitString.subsetMobius
            (fun T ↦ f ((f2EquivBitString k).symm fun i ↦ decide (i ∈ T))) S) *
          ∏ i ∈ S, MvPolynomial.X i
    have hprod_mon : ∀ S : Finset (Fin k),
        (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2))) =
          MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i 1) 1 := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp [MvPolynomial.monomial_zero']
      | cons i s his ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
    have hq_red : q ∈ MvPolynomial.restrictDegree (Fin k) (ZMod 2) 1 := by
      refine Submodule.sum_mem _ fun S _ ↦ ?_
      rw [hprod_mon S, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.mem_restrictDegree]
      intro c hc j
      have hceq : c = ∑ i ∈ S, Finsupp.single i 1 :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hc)
      rw [hceq]
      have hsum_j : (∑ i ∈ S, Finsupp.single i (1 : ℕ)) j =
          ∑ i ∈ S, (Finsupp.single i (1 : ℕ)) j :=
        map_sum (Finsupp.applyAddHom j) (fun i ↦ Finsupp.single i (1 : ℕ)) S
      rw [hsum_j]
      simp only [Finsupp.single_apply]
      by_cases hj : j ∈ S
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro h; exact absurd hj h
      · rw [Finset.sum_eq_zero]
        · decide
        · intro i hi
          have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
          simp [hij]
    have hq_eval : ∀ x : Fin k → ZMod 2, MvPolynomial.eval x q = f x := by
      intro x
      have h1 := congrFun hrecon (f2EquivBitString k x)
      simp only [Equiv.symm_apply_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
      rw [h1]
      simp only [q, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      congr 1
      rw [Cslib.BitString.monomial_apply]
      by_cases hS : ∀ i ∈ S, f2EquivBitString k x i = true
      · rw [ite_eq_left hS]
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hxi := hS i hi
        rw [f2EquivBitString_apply] at hxi
        rcases zmod2_eq_zero_or_one (x i) with h0 | h1'
        · simp [h0] at hxi
        · exact h1'
      · rw [ite_eq_right hS]
        push Not at hS
        obtain ⟨i, hiS, hxi⟩ := hS
        refine Finset.prod_eq_zero hiS ?_
        rw [f2EquivBitString_apply] at hxi
        rcases zmod2_eq_zero_or_one (x i) with h0 | h1'
        · exact h0
        · simp [h1'] at hxi
    have hanf : q = anfPoly f := eq_anfPoly_of_mem_restrictDegree hq_red hq_eval
    rw [boolAlgDegree_eq_totalDegree, ← hanf]
    refine totalDegree_sum_le fun S hS ↦ ?_
    have hScard : #S ≤ d := (Finset.mem_filter.mp hS).2
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine totalDegree_prod_le.trans ?_
    have hX : ∑ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2)).totalDegree = #S := by
      simp
    rw [hX]
    exact hScard

/-- A Boolean function has `boolAlgDegree f ≤ d` iff it equals the evaluation of some polynomial
of total degree at most `d` (i.e. lies in `Cslib.Code.reedMuller (ZMod 2) k d`). -/
theorem boolAlgDegree_le_iff_mem_reedMuller {k : ℕ} (f : (Fin k → ZMod 2) → ZMod 2) (d : ℕ) :
    boolAlgDegree f ≤ d ↔ f ∈ Cslib.Code.reedMuller (ZMod 2) k d := by
  rw [Cslib.Code.mem_reedMuller]
  constructor
  · intro hdeg
    rw [boolAlgDegree_eq_totalDegree] at hdeg
    exact ⟨anfPoly f, hdeg, funext (eval_anfPoly f)⟩
  · rintro ⟨P, hPdeg, rfl⟩
    rw [boolAlgDegree_le_iff_mem_lowDegree]
    have h := Cslib.BitString.eval_mem_lowDegree (R := ZMod 2) P hPdeg
    convert h using 1
    ext y
    have hpt : (fun i ↦ Cslib.BitString.bitVal (ZMod 2) (y i)) = (f2EquivBitString k).symm y := by
      ext i; simp
    rw [hpt]

/-- For any `n × m` S-box, the algebraic degree equals the maximum algebraic degree among its
`m` coordinate functions `x ↦ S x j` (`paper.md:84-87`). -/
theorem algebraicDegree_eq_sup_coord {n m : ℕ} (S : SBox n m) :
    algebraicDegree S = Finset.univ.sup fun j : Fin m ↦ boolAlgDegree (fun x ↦ S x j) := by
  apply le_antisymm
  · rw [algebraicDegree_le_iff]
    intro v _
    have hfilt : Finset.univ.filter (fun j : Fin m ↦ v j = 1) = maskSupport v := by
      ext j; simp
    have hcomp : componentFunc S v = ∑ j ∈ maskSupport v, fun x ↦ S x j := by
      ext x
      rw [componentFunc_apply, Finset.sum_apply]
      unfold dotProduct
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ v j = 1)]
      have h1 : ∑ j ∈ Finset.univ.filter (fun j ↦ v j = 1), v j * S x j =
          ∑ j ∈ maskSupport v, S x j := by
        rw [hfilt]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [mem_maskSupport_iff.mp hj, one_mul]
      have h2 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ v j = 1), v j * S x j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : v j ≠ 1 := (Finset.mem_filter.mp hj).2
        rcases zmod2_eq_zero_or_one (v j) with h0 | h1'
        · simp [h0]
        · exact absurd h1' hne
      rw [h1, h2, add_zero]
    rw [hcomp]
    induction (maskSupport v) using Finset.cons_induction with
    | empty => simp
    | cons j s hjs ih =>
      rw [Finset.sum_cons]
      refine (boolAlgDegree_add_le _ _).trans (max_le ?_ ih)
      exact Finset.le_sup (f := fun j : Fin m ↦ boolAlgDegree (fun x ↦ S x j)) (Finset.mem_univ j)
  · refine Finset.sup_le fun j _ ↦ ?_
    let v : Fin m → ZMod 2 := Pi.single j 1
    have hv : v ≠ 0 := fun h ↦ by
      have := congrFun h j
      simp [v] at this
    have hcomp : componentFunc S v = fun x ↦ S x j := by
      ext x
      rw [componentFunc_apply]
      unfold dotProduct
      rw [Finset.sum_eq_single j]
      · simp [v]
      · intro i _ hij
        simp [v, Pi.single_eq_of_ne hij]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [← hcomp]
    exact boolAlgDegree_componentFunc_le S hv

/-- Every balanced S-box `S : 𝔽₂ⁿ → 𝔽₂ᵐ` with `2 ≤ n` has algebraic degree at most `n - 1`. -/
theorem algebraicDegree_le_sub_one_of_isBalanced {n m : ℕ} (hn : 2 ≤ n) {S : SBox n m}
    (hbal : IsBalanced S) :
    algebraicDegree S ≤ n - 1 := by
  rw [algebraicDegree_le_iff]
  intro v hv
  rw [boolAlgDegree_le_iff_mem_lowDegree, Cslib.BitString.mem_lowDegree_iff_subsetMobius_eq_zero]
  intro U hU
  have hU_eq : U = Finset.univ := by
    have hle : #U ≤ n := by simpa using Finset.card_le_univ U
    have hcard : #U = (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    exact Finset.eq_univ_of_card U hcard
  subst hU_eq
  have hW0 : walshHadamard S v 0 = 0 := (isBalanced_iff_walshHadamard_zero S).mp hbal v hv
  have hones :
      (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ v ⬝ᵥ S x = 1).card = 2 ^ (n - 1) := by
    have h0 := walshHadamard_eq_two_pow_sub_two_mul_hammingDist S v 0
    rw [hW0] at h0
    have hhd : hammingDist (componentFunc S v) (fun x ↦ (0 : Fin n → ZMod 2) ⬝ᵥ x) =
        (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ v ⬝ᵥ S x = 1).card := by
      unfold hammingDist
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, componentFunc_apply,
        zero_dotProduct]
      rcases zmod2_eq_zero_or_one (v ⬝ᵥ S x) with h | h <;> simp [h]
    rw [hhd] at h0
    have hpow : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have heq : ((Finset.univ.filter fun x : Fin n → ZMod 2 ↦ v ⬝ᵥ S x = 1).card : ℤ) =
        (2 : ℤ) ^ (n - 1) := by linarith
    exact_mod_cast heq
  have hzsmul : ∀ (k : ℕ) (a : ZMod 2), ((-1 : ℤ) ^ k) • a = a := by
    intro k a
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_zsmul, ih, neg_one_zsmul]
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide
  unfold Cslib.BitString.subsetMobius
  rw [Finset.powerset_univ]
  simp_rw [hzsmul]
  have hbij :
      ∑ T : Finset (Fin n),
        componentFunc S v ((f2EquivBitString n).symm fun i ↦ decide (i ∈ T)) =
          ∑ x : Fin n → ZMod 2, v ⬝ᵥ S x := by
    refine Fintype.sum_equiv (maskSupportEquiv n).symm _ _ fun T ↦ ?_
    rw [componentFunc_apply]
    congr 2
    ext i
    simp only [f2EquivBitString_symm_apply, maskSupportEquiv_symm_apply]
    by_cases hi : i ∈ T <;> simp [hi]
  rw [hbij]
  have hsum_val :
      (∑ x : Fin n → ZMod 2, v ⬝ᵥ S x) =
        ((Finset.univ.filter fun x : Fin n → ZMod 2 ↦ v ⬝ᵥ S x = 1).card : ZMod 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n → ZMod 2 ↦ v ⬝ᵥ S x = 1)]
    have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ v ⬝ᵥ S x = 1), v ⬝ᵥ S x =
        ((Finset.univ.filter fun x : Fin n → ZMod 2 ↦ v ⬝ᵥ S x = 1).card : ZMod 2) := by
      have heq : ∀ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ v ⬝ᵥ S x = 1),
          v ⬝ᵥ S x = 1 := fun x hx ↦ (Finset.mem_filter.mp hx).2
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ ¬ v ⬝ᵥ S x = 1), v ⬝ᵥ S x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hne : v ⬝ᵥ S x ≠ 1 := (Finset.mem_filter.mp hx).2
      rcases zmod2_eq_zero_or_one (v ⬝ᵥ S x) with h0 | h1'
      · exact h0
      · exact absurd h1' hne
    rw [h1, h2, add_zero]
  rw [hsum_val, hones]
  have h2dvd : 2 ∣ 2 ^ (n - 1) := dvd_pow_self 2 (by omega)
  exact (ZMod.natCast_eq_zero_iff _ _).mpr h2dvd

/-! ### 6. Finite-Field Inversion S-Boxes (AES Family, Nyberg Differential Bound) -/

/-- The finite-field inversion S-box `x ↦ x⁻¹` (with `0⁻¹ = 0`) on an `n`-dimensional
`𝔽₂`-algebra field `K` transported along an `𝔽₂`-linear isomorphism
`e : K ≃ₗ[ZMod 2] (Fin n → ZMod 2)` (`paper.md:25, 41, 125-127`). -/
noncomputable def invSBox {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (e : K ≃ₗ[ZMod 2] (Fin n → ZMod 2)) : SBox n n :=
  fun x ↦ e ((e.symm x)⁻¹)

/-- Evaluation formula for `invSBox`. -/
@[simp]
theorem invSBox_apply {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (e : K ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (x : Fin n → ZMod 2) :
    invSBox e x = e ((e.symm x)⁻¹) := by rfl

/-- The finite-field inversion S-box is an involution. -/
theorem invSBox_involutive {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (e : K ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    Function.Involutive (invSBox e) := by
  intro x
  simp [invSBox]

/-- The finite-field inversion S-box is bijective. -/
theorem invSBox_bijective {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (e : K ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    Function.Bijective (invSBox e) :=
  (invSBox_involutive e).bijective

/-- The finite-field inversion S-box is balanced. -/
theorem invSBox_isBalanced {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (e : K ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    IsBalanced (invSBox e) :=
  (isBalanced_iff_bijective _).mpr (invSBox_bijective e)

/-- **Nyberg's theorem [27]**: every finite-field inversion S-box over a characteristic-2 finite
field `K ≅ 𝔽₂ⁿ` (including the `8 × 8` AES inversion map) has differential uniformity at most `4`
(`paper.md:41, 125-127`). -/
theorem invSBox_differentialUniformity_le_four {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (e : K ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    differentialUniformity (invSBox e) ≤ 4 := by
  classical
  have : Fintype K := Fintype.ofEquiv (Fin n → ZMod 2) e.toEquiv.symm
  have hadd_self : ∀ z : K, z + z = 0 := fun z ↦ by
    have := mul_eq_zero_of_left (charTwo_two_eq_zero (K := K)) z
    rwa [two_mul] at this
  have hneg_self : ∀ z : K, -z = z := fun z ↦ neg_eq_iff_add_eq_zero.mpr (hadd_self z)
  rw [differentialUniformity_le_iff]
  intro a ha b
  rw [diffCount_eq_card]
  let α : K := e.symm a
  let β : K := e.symm b
  have hα : α ≠ 0 := by
    intro h
    apply ha
    simpa [α] using congrArg e h
  have hbij :
      (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ invSBox e x + invSBox e (x + a) = b).card =
        (Finset.univ.filter fun u : K ↦ u⁻¹ + (u + α)⁻¹ = β).card := by
    refine Finset.card_bij (fun x _ ↦ e.symm x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have h1 := congrArg e.symm hx
      simpa [invSBox, map_add, α, β] using h1
    · intro x₁ _ x₂ _ h
      exact e.symm.injective h
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨e u, ?_, e.symm_apply_apply u⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 := congrArg e hu
      simpa [invSBox, map_add, α, β] using h1
  rw [hbij]
  let S₀ : Finset K := {0, α}
  let p : Polynomial K := Polynomial.C β * Polynomial.X ^ 2 + Polynomial.C (β * α) * Polynomial.X +
    Polynomial.C α
  have hsub :
      (Finset.univ.filter fun u : K ↦ u⁻¹ + (u + α)⁻¹ = β) ⊆ S₀ ∪ p.roots.toFinset := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    by_cases hu0 : u = 0
    · exact Finset.mem_union_left _ (by simp [S₀, hu0])
    · by_cases hua : u = α
      · exact Finset.mem_union_left _ (by simp [S₀, hua])
      · have hua0 : u + α ≠ 0 := by
          intro hsum
          have : u = -α := eq_neg_of_add_eq_zero_left hsum
          rw [hneg_self] at this
          exact hua this
        have hβ0 : β ≠ 0 := by
          intro hβ
          rw [hβ] at hu
          have heq : u⁻¹ = (u + α)⁻¹ := by
            have := eq_neg_of_add_eq_zero_left hu
            rwa [hneg_self] at this
          have huu := inv_injective heq
          exact hα (add_eq_left.mp huu.symm)
        have hmul := congrArg (fun t ↦ t * (u * (u + α))) hu
        have hlhs : (u⁻¹ + (u + α)⁻¹) * (u * (u + α)) = α := by
          field_simp [hu0, hua0]
          calc
            u + α + u = (u + u) + α := by ring
            _ = α := by rw [hadd_self, zero_add]
        have hroot : Polynomial.eval u p = 0 := by
          simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          have hrel : β * (u * (u + α)) = α := hmul.symm.trans hlhs
          calc
            β * u ^ 2 + β * α * u + α = β * (u * (u + α)) + α := by ring
            _ = α + α := by rw [hrel]
            _ = 0 := hadd_self α
        have hp0 : p ≠ 0 := by
          intro hp
          have h0 := congrArg (Polynomial.eval 0) hp
          simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by decide : 2 ≠ 0), mul_zero,
            zero_add, Polynomial.eval_zero] at h0
          exact hα h0
        exact Finset.mem_union_right _
          (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr hroot))
  have hpdeg : p.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  calc
    (Finset.univ.filter fun u : K ↦ u⁻¹ + (u + α)⁻¹ = β).card
        ≤ (S₀ ∪ p.roots.toFinset).card := Finset.card_le_card hsub
    _ ≤ S₀.card + p.roots.toFinset.card := Finset.card_union_le _ _
    _ ≤ 2 + p.roots.card := by
          gcongr
          · exact Finset.card_le_two
          · exact Multiset.toFinset_card_le _
    _ ≤ 2 + p.natDegree := by
          gcongr
          exact Polynomial.card_roots' p
    _ ≤ 4 := by omega

/-- Existence of an `𝔽₂`-linear isomorphism `GaloisField 2 n ≃ₗ[ZMod 2] (Fin n → ZMod 2)` for
every `n ≥ 1`, yielding a concrete `8 × 8` AES-family finite-field inversion S-box. -/
theorem exists_galoisField_linearEquiv (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (GaloisField 2 n ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :=
  ⟨(Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 n)
    (GaloisField.finrank 2 (by omega))).equivFun⟩

end Papers.arxiv_2407_03510

end
