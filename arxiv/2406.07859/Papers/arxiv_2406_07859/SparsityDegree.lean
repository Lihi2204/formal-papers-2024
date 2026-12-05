module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzan Byramji, Vatsal Jha, Chandrima
   Kayal, Rajat Mittal, "Relations between monotone complexity measures based on decision tree
   complexity", arXiv:2406.07859, https://arxiv.org/abs/2406.07859. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07859.Lifting
public import Papers.arxiv_2406_07859.SymmetricSparsity
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeGranularity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Sparsity-Degree Bounds, XOR-Shift Lifting, and Equivalence of `s(f)` vs `deg(f)`

This module formalizes Section 1 (`Theorem s(f)-deg`), Appendix C (`Claim` `fourierSparsity f ≤`
`4^{deg(f)}` and `Corollary cor:spar-deg` `spar(g) ≤ 8^{deg(g)}`), and the Appendix E input
XOR-shift lifting of classical separations to monotone complexity measures of Byramji, Jha, Kayal,
and Mittal (`arXiv:2406.07859`).

## Main results

* `fourierSparsity_le_four_pow_degree`: **Claim (Appendix C)** `fourierSparsity f ≤ 4 ^ (deg f)`.
* `sparsity_le_two_pow_degree_mul_fourierSparsity`, `sparsity_le_eight_pow_degree`:
  **Corollary `cor:spar-deg`** `spar(g) ≤ 2^{deg(g)} · fourierSparsity(g) ≤ 8^{deg(g)}`.
* `shiftFun` and invariance/lifting lemmas (Appendix E): XOR-shift preserves `s, bs, fbs, C, deg`
  and lifts any classical separation `M₁(f) ≥ Ω(M₂(f)^c)` to `mM₁(g) ≥ Ω(mM₂(g)^c)`.
* `sensitivity_le_const_mul_degree_rpow_of_mbs_le_log_sparsity_rpow` and
  `mbs_le_const_mul_clog_sparsity_rpow_of_sensitivity_le_degree_rpow`:
  **Theorem `s(f)-deg`** and its converse, establishing equivalence of `mbs(f) = O(log^α(spar f))`
  and `s(f) = O(deg(f)^α)`.
-/

public section

namespace Papers.arxiv_2406_07859

open Finset Cslib Cslib.BitString Cslib.QueryComplexity

/-! ### Appendix C: Fourier Sparsity and Polynomial Sparsity vs. Degree -/

/-- **Claim (Appendix C)** (`arXiv:2406.07859`, L1354):
for every Boolean function `f : {0, 1}^n → {0, 1}` read in `{-1, 1}`, its Fourier sparsity is at
most `4^{deg(f)}`. -/
theorem fourierSparsity_le_four_pow_degree {n : ℕ} (f : BooleanFunction n) :
    fourierSparsity f ≤ 4 ^ (QueryComplexity.degree f) := by
  classical
  set k := QueryComplexity.degree f
  have hf_mem : (fun x ↦ signVal (f x)) ∈ lowDegree ℝ (Fin n) k := by
    rw [signVal_comp_mem_lowDegree_iff, ← degree_le_iff_mem_lowDegree]
  have hgran : ∀ S ∈ fourierSupport f,
      (1 : ℝ) / (4 : ℝ) ^ (k - 1) ≤ fourierCoeff (fun x ↦ signVal (f x)) S ^ 2 := by
    intro S hS
    have hnz : fourierCoeff (fun x ↦ signVal (f x)) S ≠ 0 := mem_fourierSupport.mp hS
    obtain ⟨z, hz⟩ :=
      exists_fourierCoeff_signVal_eq_intCast_div_two_pow_of_mem_lowDegree f hf_mem S
    have hz_ne : z ≠ 0 := by
      intro hz0
      rw [hz0, Int.cast_zero, zero_div] at hz
      exact hnz hz
    have hz_sq : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
      have hz1 : (1 : ℤ) ≤ z ^ 2 := by
        rcases lt_or_gt_of_ne hz_ne with hlt | hgt <;> nlinarith
      exact_mod_cast hz1
    rw [hz, div_pow, show ((2 : ℝ) ^ (k - 1)) ^ 2 = (4 : ℝ) ^ (k - 1) by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    exact div_le_div_of_nonneg_right hz_sq (by positivity)
  have hsum_le : (fourierSparsity f : ℝ) / (4 : ℝ) ^ (k - 1) ≤ 1 := by
    calc (fourierSparsity f : ℝ) / (4 : ℝ) ^ (k - 1)
        = ∑ _S ∈ fourierSupport f, (1 : ℝ) / (4 : ℝ) ^ (k - 1) := by
          rw [fourierSparsity_eq_card_fourierSupport, Finset.sum_const, nsmul_eq_mul,
            mul_one_div]
      _ ≤ ∑ S ∈ fourierSupport f, fourierCoeff (fun x ↦ signVal (f x)) S ^ 2 :=
          Finset.sum_le_sum hgran
      _ ≤ ∑ S : Finset (Fin n), fourierCoeff (fun x ↦ signVal (f x)) S ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      _ = 1 := sum_fourierCoeff_sq_signVal f
  have hle_pred : fourierSparsity f ≤ 4 ^ (k - 1) := by
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (k - 1) := by positivity
    have hreal : (fourierSparsity f : ℝ) ≤ (4 : ℝ) ^ (k - 1) := by
      simpa using (div_le_iff₀ h4pos).mp hsum_le
    exact_mod_cast hreal
  exact hle_pred.trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k 1))

/-- Expansion of a Walsh character `χ_T(x) = ∏_{i ∈ T} (1 - 2 x_i)` into `{0, 1}`-monomials. -/
private theorem chi_eq_sum_powerset_monomial {n : ℕ} (T : Finset (Fin n)) (x : BitString n) :
    chi ℝ T x = ∑ S ∈ T.powerset, (-2 : ℝ) ^ S.card * monomial ℝ S x := by
  classical
  rw [chi_eq_prod_signVal]
  have hsign : ∀ i : Fin n, signVal (x i) = 1 - 2 * bitVal ℝ (x i) := fun i ↦ by
    cases x i <;> norm_num [signVal, bitVal]
  simp_rw [hsign]
  induction T using Finset.induction_on with
  | empty => simp [monomial_empty]
  | insert j T hj ih =>
    rw [Finset.prod_insert hj, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hmul : (1 - 2 * bitVal ℝ (x j)) *
            ∑ S ∈ T.powerset, (-2 : ℝ) ^ S.card * monomial ℝ S x =
            (∑ S ∈ T.powerset, (-2 : ℝ) ^ S.card * monomial ℝ S x) +
            ∑ S ∈ T.powerset,
              (-2 : ℝ) ^ (S.card + 1) * (bitVal ℝ (x j) * monomial ℝ S x) := by
          rw [sub_mul, one_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun S _ ↦ by rw [pow_succ]; ring
        rw [hmul]
        congr 1
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hjS : j ∉ S := fun h ↦ hj (Finset.mem_powerset.mp hS h)
        rw [Finset.card_insert_of_notMem hjS]
        congr 1
        rw [monomial, monomial, Finset.prod_insert hjS]
      · intro S₁ hS₁ S₂ hS₂ heq
        have hj1 : j ∉ S₁ := fun h ↦ hj (Finset.mem_powerset.mp hS₁ h)
        have hj2 : j ∉ S₂ := fun h ↦ hj (Finset.mem_powerset.mp hS₂ h)
        have := congrArg (fun U ↦ U.erase j) heq
        rwa [Finset.erase_insert hj1, Finset.erase_insert hj2] at this
    · rw [Finset.disjoint_left]
      intro U hU1 hU2
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hU2
      exact hj (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self j S))

/-- Intermediate sparsity bound (`arXiv:2406.07859`, Appendix C):
`spar(g) ≤ 2^{deg(g)} · fourierSparsity(g)`. -/
theorem sparsity_le_two_pow_degree_mul_fourierSparsity {n : ℕ} (g : BooleanFunction n) :
    sparsity g ≤ 2 ^ (QueryComplexity.degree g) * fourierSparsity g := by
  classical
  let c : Finset (Fin n) → ℝ := fun S ↦
    (if S = ∅ then (1 / 2 : ℝ) else 0) -
      (1 / 2 : ℝ) * (-2 : ℝ) ^ S.card *
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ S ⊆ T),
          fourierCoeff (fun y ↦ signVal (g y)) T
  have hcoeff : ∀ S, monomialCoeff g S = c S := by
    apply monomialCoeff_eq_of_eq_sum g c
    intro x
    have hbit : bitVal ℝ (g x) = (1 - signVal (g x)) / 2 := by
      cases g x <;> norm_num [bitVal, signVal]
    have hfour : signVal (g x) =
        ∑ T : Finset (Fin n), fourierCoeff (fun y ↦ signVal (g y)) T * chi ℝ T x :=
      (sum_fourierCoeff_mul_chi (fun y ↦ signVal (g y)) x).symm
    have hdouble : ∑ T : Finset (Fin n), fourierCoeff (fun y ↦ signVal (g y)) T * chi ℝ T x =
        ∑ S : Finset (Fin n),
          ((-2 : ℝ) ^ S.card *
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ S ⊆ T),
              fourierCoeff (fun y ↦ signVal (g y)) T) * monomial ℝ S x := by
      calc ∑ T : Finset (Fin n), fourierCoeff (fun y ↦ signVal (g y)) T * chi ℝ T x
          = ∑ T : Finset (Fin n),
              ∑ S ∈ T.powerset,
                fourierCoeff (fun y ↦ signVal (g y)) T *
                  ((-2 : ℝ) ^ S.card * monomial ℝ S x) := by
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            rw [chi_eq_sum_powerset_monomial T x, Finset.mul_sum]
        _ = ∑ T : Finset (Fin n),
              ∑ S : Finset (Fin n),
                if S ⊆ T then
                  fourierCoeff (fun y ↦ signVal (g y)) T *
                    ((-2 : ℝ) ^ S.card * monomial ℝ S x)
                else 0 := by
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            rw [← Finset.sum_filter]
            congr 1; ext S; simp
        _ = ∑ S : Finset (Fin n),
              ∑ T : Finset (Fin n),
                if S ⊆ T then
                  fourierCoeff (fun y ↦ signVal (g y)) T *
                    ((-2 : ℝ) ^ S.card * monomial ℝ S x)
                else 0 := Finset.sum_comm
        _ = ∑ S : Finset (Fin n),
              ((-2 : ℝ) ^ S.card *
                ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ S ⊆ T),
                  fourierCoeff (fun y ↦ signVal (g y)) T) * monomial ℝ S x := by
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [← Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun T _ ↦ by ring
    rw [hbit, hfour, hdouble]
    have hconst : (1 / 2 : ℝ) =
        ∑ S : Finset (Fin n), (if S = ∅ then (1 / 2 : ℝ) else 0) * monomial ℝ S x := by
      rw [Finset.sum_eq_single ∅]
      · simp [monomial_empty]
      · intro S _ hS; simp [hS]
      · simp
    calc (1 - ∑ S : Finset (Fin n),
            ((-2 : ℝ) ^ S.card *
              ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ S ⊆ T),
                fourierCoeff (fun y ↦ signVal (g y)) T) * monomial ℝ S x) / 2
        = (1 / 2 : ℝ) -
            ∑ S : Finset (Fin n),
              ((1 / 2 : ℝ) * (-2 : ℝ) ^ S.card *
                ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ S ⊆ T),
                  fourierCoeff (fun y ↦ signVal (g y)) T) * monomial ℝ S x := by
          rw [sub_div, Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl fun S _ ↦ by ring
      _ = (∑ S : Finset (Fin n), (if S = ∅ then (1 / 2 : ℝ) else 0) * monomial ℝ S x) -
            ∑ S : Finset (Fin n),
              ((1 / 2 : ℝ) * (-2 : ℝ) ^ S.card *
                ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ S ⊆ T),
                  fourierCoeff (fun y ↦ signVal (g y)) T) * monomial ℝ S x := by
          rw [← hconst]
      _ = ∑ S : Finset (Fin n), c S * monomial ℝ S x := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          dsimp only [c]; ring
  have hsub : monomialSupport g ⊆ (fourierSupport g).biUnion Finset.powerset := by
    intro S hS
    obtain ⟨hSne, hSnz⟩ := mem_monomialSupport.mp hS
    rw [hcoeff S] at hSnz
    have hsum_nz : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ S ⊆ T),
        fourierCoeff (fun y ↦ signVal (g y)) T ≠ 0 := by
      intro h0
      apply hSnz
      simp [c, hSne.ne_empty, h0]
    obtain ⟨T, hTmem, hTnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_nz
    exact Finset.mem_biUnion.mpr ⟨T, mem_fourierSupport.mpr hTnz,
      Finset.mem_powerset.mpr (Finset.mem_filter.mp hTmem).2⟩
  rw [sparsity_eq_card_monomialSupport, fourierSparsity_eq_card_fourierSupport]
  calc (monomialSupport g).card
      ≤ ((fourierSupport g).biUnion Finset.powerset).card := Finset.card_le_card hsub
    _ ≤ ∑ T ∈ fourierSupport g, T.powerset.card := Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ fourierSupport g, 2 ^ (QueryComplexity.degree g) := by
        refine Finset.sum_le_sum fun T hT ↦ ?_
        rw [Finset.card_powerset]
        exact Nat.pow_le_pow_right (by norm_num)
          (card_le_degree_of_fourierCoeff_ne_zero (mem_fourierSupport.mp hT))
    _ = 2 ^ (QueryComplexity.degree g) * (fourierSupport g).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Corollary `cor:spar-deg`** (`arXiv:2406.07859`, Appendix C):
for every Boolean function `g : {0, 1}^n → {0, 1}`, `spar(g) ≤ 8^{deg(g)}`. -/
theorem sparsity_le_eight_pow_degree {n : ℕ} (g : BooleanFunction n) :
    sparsity g ≤ 8 ^ (QueryComplexity.degree g) := by
  calc sparsity g
      ≤ 2 ^ (QueryComplexity.degree g) * fourierSparsity g :=
        sparsity_le_two_pow_degree_mul_fourierSparsity g
    _ ≤ 2 ^ (QueryComplexity.degree g) * 4 ^ (QueryComplexity.degree g) :=
        Nat.mul_le_mul_left _ (fourierSparsity_le_four_pow_degree g)
    _ = 8 ^ (QueryComplexity.degree g) := by rw [← mul_pow]; norm_num

/-! ### Input XOR-Shift and Classical-to-Monotone Separation Lifting (Appendix E) -/

/-- Bitwise XOR shift `(shiftFun w f)(x) := f(x ⊕ w)` (Section 1 / Appendix C & E). -/
def shiftFun {n : ℕ} (w : BitString n) (f : BooleanFunction n) : BooleanFunction n :=
  fun x ↦ f (x + w)

/-- Pointwise evaluation of `shiftFun`. -/
@[simp]
theorem shiftFun_apply {n : ℕ} (w : BitString n) (f : BooleanFunction n) (x : BitString n) :
    shiftFun w f x = f (x + w) := by
  rfl

/-- `shiftFun w` is an involution. -/
theorem shiftFun_shiftFun {n : ℕ} (w : BitString n) (f : BooleanFunction n) :
    shiftFun w (shiftFun w f) = f := by
  funext x
  simp only [shiftFun_apply]
  congr 1
  funext i
  change xor (xor (x i) (w i)) (w i) = x i
  cases x i <;> cases w i <;> rfl

/-- `flipBlock B` commutes with bitwise XOR translation. -/
private theorem flipBlock_add {n : ℕ} (B : Block n) (x w : BitString n) :
    flipBlock B x + w = flipBlock B (x + w) := by
  funext i
  by_cases hi : i ∈ B
  · change xor (flipBlock B x i) (w i) = flipBlock B (x + w) i
    rw [flipBlock_apply_of_mem hi, flipBlock_apply_of_mem hi]
    change xor (!(x i)) (w i) = !(xor (x i) (w i))
    cases x i <;> cases w i <;> rfl
  · change xor (flipBlock B x i) (w i) = flipBlock B (x + w) i
    rw [flipBlock_apply_of_notMem hi, flipBlock_apply_of_notMem hi]
    rfl

/-- `shiftFun` preserves coordinate sensitivity pointwise. -/
theorem isSensitiveCoord_shiftFun_iff {n : ℕ} (w : BitString n) (f : BooleanFunction n)
    (x : BitString n) (i : Fin n) :
    IsSensitiveCoord (shiftFun w f) x i ↔ IsSensitiveCoord f (x + w) i := by
  have hupd : Function.update x i (!x i) + w = Function.update (x + w) i (!(x + w) i) := by
    rw [← flipBlock_singleton, ← flipBlock_singleton, flipBlock_add]
  simp only [isSensitiveCoord_iff, shiftFun_apply, hupd]

/-- `shiftFun` preserves block sensitivity pointwise. -/
theorem isSensitiveBlock_shiftFun_iff {n : ℕ} (w : BitString n) (f : BooleanFunction n)
    (x : BitString n) (B : Block n) :
    IsSensitiveBlock (shiftFun w f) x B ↔ IsSensitiveBlock f (x + w) B := by
  simp only [isSensitiveBlock_iff, shiftFun_apply, flipBlock_add]

/-- `shiftFun` preserves certificates pointwise. -/
theorem isCertificate_shiftFun_iff {n : ℕ} (w : BitString n) (f : BooleanFunction n)
    (x : BitString n) (S : Finset (Fin n)) :
    IsCertificate (shiftFun w f) x S ↔ IsCertificate f (x + w) S := by
  constructor
  · intro h y hy
    have h1 := h (y + w) fun i hi ↦ by
      change xor (y i) (w i) = x i
      have := hy i hi
      change y i = xor (x i) (w i) at this
      rw [this]; cases x i <;> cases w i <;> rfl
    have hww : y + w + w = y := by
      funext i; change xor (xor (y i) (w i)) (w i) = y i
      cases y i <;> cases w i <;> rfl
    simpa [shiftFun_apply, hww] using h1
  · intro h y hy
    exact h (y + w) fun i hi ↦ by change xor (y i) (w i) = xor (x i) (w i); rw [hy i hi]

/-- Pointwise sensitivity of `shiftFun`. -/
theorem sensitivityAt_shiftFun {n : ℕ} (w : BitString n) (f : BooleanFunction n)
    (x : BitString n) : sensitivityAt (shiftFun w f) x = sensitivityAt f (x + w) := by
  simp only [sensitivityAt_eq_card_sensitiveCoords, sensitiveCoords_eq_filter]
  congr 1; ext i
  simp [isSensitiveCoord_shiftFun_iff]

/-- Pointwise block sensitivity of `shiftFun`. -/
theorem blockSensitivityAt_shiftFun {n : ℕ} (w : BitString n) (f : BooleanFunction n)
    (x : BitString n) :
    blockSensitivityAt (shiftFun w f) x = blockSensitivityAt f (x + w) := by
  classical
  have hfam : ∀ F : Finset (Block n),
      IsSensitiveFamily (shiftFun w f) x F ↔ IsSensitiveFamily f (x + w) F := fun F ↦ by
    simp only [isSensitiveFamily_iff, isSensitiveBlock_shiftFun_iff]
  refine le_antisymm ?_ ?_
  · have hne : (sensitiveFamilies (shiftFun w f) x).Nonempty :=
      ⟨∅, mem_sensitiveFamilies.mpr ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩⟩
    obtain ⟨F, hFmem, hFcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
    have hF := (hfam F).mp (mem_sensitiveFamilies.mp hFmem)
    rw [blockSensitivityAt_eq_sup, hFcard]
    exact card_le_blockSensitivityAt hF
  · have hne : (sensitiveFamilies f (x + w)).Nonempty :=
      ⟨∅, mem_sensitiveFamilies.mpr ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩⟩
    obtain ⟨F, hFmem, hFcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
    have hF := (hfam F).mpr (mem_sensitiveFamilies.mp hFmem)
    rw [blockSensitivityAt_eq_sup, hFcard]
    exact card_le_blockSensitivityAt hF

/-- Pointwise fractional block sensitivity of `shiftFun`. -/
theorem fractionalBlockSensitivityAt_shiftFun {n : ℕ} (w : BitString n) (f : BooleanFunction n)
    (x : BitString n) :
    fractionalBlockSensitivityAt (shiftFun w f) x = fractionalBlockSensitivityAt f (x + w) := by
  have hwt : ∀ b : Block n → ℝ,
      IsFractionalBlockWeight (shiftFun w f) x b ↔ IsFractionalBlockWeight f (x + w) b :=
    fun b ↦ by simp only [isFractionalBlockWeight_iff, isSensitiveBlock_shiftFun_iff]
  refine le_antisymm ?_ ?_
  · refine fractionalBlockSensitivityAt_le fun b hb ↦
      sum_le_fractionalBlockSensitivityAt ((hwt b).mp hb)
  · refine fractionalBlockSensitivityAt_le fun b hb ↦
      sum_le_fractionalBlockSensitivityAt ((hwt b).mpr hb)

/-- Pointwise certificate complexity of `shiftFun`. -/
theorem certificateComplexityAt_shiftFun {n : ℕ} (w : BitString n) (f : BooleanFunction n)
    (x : BitString n) :
    certificateComplexityAt (shiftFun w f) x = certificateComplexityAt f (x + w) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq f (x + w)
    exact (certificateComplexityAt_le ((isCertificate_shiftFun_iff w f x S).mpr hS)).trans_eq hScard
  · obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq (shiftFun w f) x
    exact (certificateComplexityAt_le ((isCertificate_shiftFun_iff w f x S).mp hS)).trans_eq hScard

/-- Global sensitivity is invariant under `shiftFun`. -/
theorem sensitivity_shiftFun {n : ℕ} (w : BitString n) (f : BooleanFunction n) :
    sensitivity (shiftFun w f) = sensitivity f := by
  have hle : ∀ (g : BooleanFunction n), sensitivity (shiftFun w g) ≤ sensitivity g := fun g ↦ by
    refine Finset.sup_le fun x _ ↦ ?_
    rw [sensitivityAt_shiftFun]
    exact sensitivityAt_le_sensitivity g (x + w)
  exact le_antisymm (hle f) (by simpa [shiftFun_shiftFun] using hle (shiftFun w f))

/-- Global block sensitivity is invariant under `shiftFun`. -/
theorem blockSensitivity_shiftFun {n : ℕ} (w : BitString n) (f : BooleanFunction n) :
    blockSensitivity (shiftFun w f) = blockSensitivity f := by
  have hle : ∀ (g : BooleanFunction n),
      blockSensitivity (shiftFun w g) ≤ blockSensitivity g := fun g ↦ by
    refine Finset.sup_le fun x _ ↦ ?_
    rw [blockSensitivityAt_shiftFun]
    exact blockSensitivityAt_le_blockSensitivity g (x + w)
  exact le_antisymm (hle f) (by simpa [shiftFun_shiftFun] using hle (shiftFun w f))

/-- Global fractional block sensitivity is invariant under `shiftFun`. -/
theorem fractionalBlockSensitivity_shiftFun {n : ℕ} (w : BitString n) (f : BooleanFunction n) :
    fractionalBlockSensitivity (shiftFun w f) = fractionalBlockSensitivity f := by
  have hle : ∀ (g : BooleanFunction n),
      fractionalBlockSensitivity (shiftFun w g) ≤ fractionalBlockSensitivity g := fun g ↦ by
    refine fractionalBlockSensitivity_le_iff.mpr fun x ↦ ?_
    rw [fractionalBlockSensitivityAt_shiftFun]
    exact fractionalBlockSensitivityAt_le_fractionalBlockSensitivity g (x + w)
  exact le_antisymm (hle f) (by simpa [shiftFun_shiftFun] using hle (shiftFun w f))

/-- Global certificate complexity is invariant under `shiftFun`. -/
theorem certificateComplexity_shiftFun {n : ℕ} (w : BitString n) (f : BooleanFunction n) :
    certificateComplexity (shiftFun w f) = certificateComplexity f := by
  have hle : ∀ (g : BooleanFunction n),
      certificateComplexity (shiftFun w g) ≤ certificateComplexity g := fun g ↦ by
    refine Finset.sup_le fun x _ ↦ ?_
    rw [certificateComplexityAt_shiftFun]
    exact certificateComplexityAt_le_certificateComplexity g (x + w)
  exact le_antisymm (hle f) (by simpa [shiftFun_shiftFun] using hle (shiftFun w f))

/-- Fourier / polynomial degree is invariant under `shiftFun`. -/
theorem degree_shiftFun {n : ℕ} (w : BitString n) (f : BooleanFunction n) :
    QueryComplexity.degree (shiftFun w f) = QueryComplexity.degree f := by
  have hle : ∀ (g : BooleanFunction n),
      QueryComplexity.degree (shiftFun w g) ≤ QueryComplexity.degree g := fun g ↦ by
    rw [degree_eq_totalDegree_signVal, degree_eq_totalDegree_signVal,
      totalDegree_le_iff_fourierCoeff_eq_zero]
    intro S hS
    change fourierCoeff (fun x ↦ signVal (g (x + w))) S = 0
    rw [fourierCoeff_comp_add (fun x ↦ signVal (g x)) w S]
    rw [totalDegree_le_iff_fourierCoeff_eq_zero.mp le_rfl S hS, mul_zero]
  exact le_antisymm (hle f) (by simpa [shiftFun_shiftFun] using hle (shiftFun w f))

/-- **Appendix E Separation Lifting** (`arXiv:2406.07859`, L1664):
for any `f` and input `w`, shifting `f` by `w` places `s(f, w), bs(f, w), fbs(f, w), C(f, w)` at
the all-zero input while preserving all global classical measures (hence upper-bounding every
monotone measure of `shiftFun w f` by the corresponding classical measure of `f`). -/
theorem shiftFun_monotone_lifting_summary {n : ℕ} (f : BooleanFunction n) (w : BitString n) :
    monotoneSensitivityAt (shiftFun w f) (fun _ ↦ false) = sensitivityAt f w ∧
    monotoneBlockSensitivityAt (shiftFun w f) (fun _ ↦ false) = blockSensitivityAt f w ∧
    fractionalMonotoneBlockSensitivityAt (shiftFun w f) (fun _ ↦ false) =
      fractionalBlockSensitivityAt f w ∧
    monotoneCertificateAt (shiftFun w f) (fun _ ↦ false) = certificateComplexityAt f w ∧
    monotoneSensitivity (shiftFun w f) ≤ sensitivity f ∧
    monotoneBlockSensitivity (shiftFun w f) ≤ blockSensitivity f ∧
    fractionalMonotoneBlockSensitivity (shiftFun w f) ≤ fractionalBlockSensitivity f ∧
    monotoneCertificate (shiftFun w f) ≤ certificateComplexity f := by
  have h0 : (fun _ : Fin n ↦ false) + w = w := by
    funext i; change xor false (w i) = w i; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [monotoneSensitivityAt_false, sensitivityAt_shiftFun, h0]
  · rw [monotoneBlockSensitivityAt_false, blockSensitivityAt_shiftFun, h0]
  · rw [fractionalMonotoneBlockSensitivityAt_false, fractionalBlockSensitivityAt_shiftFun, h0]
  · rw [monotoneCertificateAt_false, certificateComplexityAt_shiftFun, h0]
  · exact (monotoneSensitivity_le_sensitivity _).trans_eq (sensitivity_shiftFun w f)
  · exact (monotoneBlockSensitivity_le_blockSensitivity _).trans_eq (blockSensitivity_shiftFun w f)
  · exact (fractionalMonotoneBlockSensitivity_le_fractionalBlockSensitivity _).trans_eq
      (fractionalBlockSensitivity_shiftFun w f)
  · exact (monotoneCertificate_le_certificateComplexity _).trans_eq
      (certificateComplexity_shiftFun w f)

/-! ### Theorem `s(f)-deg` (Section 1 & Appendix C): Equivalence with `mbs ≤ O(log^α spar)` -/

/-- If `sparsity g ≤ 1`, then `sensitivityAt g (fun _ ↦ false) ≤ 1`. -/
private theorem sensitivityAt_false_le_one_of_sparsity_le_one {n : ℕ} {g : BooleanFunction n}
    (hsp : sparsity g ≤ 1) : sensitivityAt g (fun _ ↦ false) ≤ 1 := by
  classical
  by_contra hgt
  have h2 : 1 < (sensitiveCoords g (fun _ ↦ false)).card := by
    simpa [sensitivityAt_eq_card_sensitiveCoords] using hgt
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h2
  have hsi : IsSensitiveCoord g (fun _ ↦ false) i := (Finset.mem_filter.mp hi).2
  have hsj : IsSensitiveCoord g (fun _ ↦ false) j := (Finset.mem_filter.mp hj).2
  have hsing : ∀ t : Fin n, IsSensitiveCoord g (fun _ ↦ false) t → {t} ∈ monomialSupport g := by
    intro t ht
    refine mem_monomialSupport.mpr ⟨Finset.singleton_nonempty t, ?_⟩
    intro hzero
    have hval0 : bitVal ℝ (g (fun _ ↦ false)) = monomialCoeff g ∅ := by
      rw [bitVal_eq_sum_monomialCoeff, Finset.sum_eq_single ∅]
      · simp [monomial_empty]
      · intro S _ hS
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        have hm0 : monomial ℝ S (fun _ ↦ false) = 0 := by
          rw [monomial_apply]; simpa [Bool.false_eq_true] using ⟨a, ha⟩
        rw [hm0, mul_zero]
      · simp
    have hvalt : bitVal ℝ (g (Function.update (fun _ ↦ false) t true)) = monomialCoeff g ∅ := by
      rw [bitVal_eq_sum_monomialCoeff, Finset.sum_eq_single ∅]
      · simp [monomial_empty]
      · intro S _ hS
        by_cases hSt : S = {t}
        · rw [hSt, hzero, zero_mul]
        · have hex : ∃ a ∈ S, a ≠ t := by
            by_contra hall; push Not at hall
            apply hSt
            ext a
            simp only [Finset.mem_singleton]
            refine ⟨hall a, fun hat ↦ ?_⟩
            obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hS
            rw [hat, ← hall b hb]
            exact hb
          obtain ⟨a, haS, hat⟩ := hex
          have hm0 : monomial ℝ S (Function.update (fun _ ↦ false) t true) = 0 := by
            rw [monomial_apply]
            have hnot : ¬∀ u ∈ S, Function.update (fun _ : Fin n ↦ false) t true u = true :=
              fun hall ↦ by simpa [Function.update_of_ne hat] using hall a haS
            simp only [hnot, ↓reduceIte]
          rw [hm0, mul_zero]
      · simp
    rw [isSensitiveCoord_iff, Bool.not_false] at ht
    have hbit : bitVal ℝ (g (Function.update (fun _ ↦ false) t true)) =
        bitVal ℝ (g (fun _ ↦ false)) := by rw [hvalt, hval0]
    cases h1 : g (Function.update (fun _ ↦ false) t true) <;> cases h2 : g (fun _ ↦ false)
    · exact ht (h1.trans h2.symm)
    · rw [h1, h2] at hbit; norm_num [bitVal] at hbit
    · rw [h1, h2] at hbit; norm_num [bitVal] at hbit
    · exact ht (h1.trans h2.symm)
  have hcard : 2 ≤ (monomialSupport g).card := by
    have hne : ({i} : Finset (Fin n)) ≠ {j} := fun h ↦ hij (Finset.singleton_injective h)
    exact Finset.one_lt_card.mpr ⟨{i}, hsing i hsi, {j}, hsing j hsj, hne⟩
  rw [sparsity_eq_card_monomialSupport] at hsp
  omega

/-- **Theorem `s(f)-deg`** (`arXiv:2406.07859`, Section 1 & Appendix C):
if there exist `α, C : ℝ` such that `mbs(f) ≤ C · (log(spar(f)))^α` for every Boolean function `f`
with `2 ≤ spar(f)`, then there exists `C' > 0` such that `s(f) ≤ C' · (deg(f))^α` for every
Boolean function `f`. -/
theorem sensitivity_le_const_mul_degree_rpow_of_mbs_le_log_sparsity_rpow {α C : ℝ}
    (hbound : ∀ {n : ℕ} (f : BooleanFunction n), 2 ≤ sparsity f →
      (monotoneBlockSensitivity f : ℝ) ≤ C * (Real.log (sparsity f : ℝ)) ^ α) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {n : ℕ} (f : BooleanFunction n),
      (sensitivity f : ℝ) ≤ C' * (QueryComplexity.degree f : ℝ) ^ α := by
  -- Deduce `0 < C` and `0 ≤ α` automatically by testing `orFun k` (`k ≥ 2`).
  have hor_mbs : ∀ k : ℕ, monotoneBlockSensitivity (orFun k) = k := fun k ↦ by
    have h1 := monotoneSensitivity_le_monotoneBlockSensitivity (orFun k)
    have h2 := monotoneBlockSensitivity_le_monotoneCertificate (orFun k)
    rw [monotoneSensitivity_orFun] at h1
    rw [monotoneCertificate_orFun] at h2
    omega
  have hC_pos : 0 < C := by
    have hsp2 : sparsity (orFun 2) = 3 := by rw [sparsity_orFun]; norm_num
    have hb2 := hbound (orFun 2) (by omega)
    rw [hor_mbs 2, hsp2] at hb2
    push_cast at hb2
    have hlog3_pos : (0 : ℝ) < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    have hrpow_pos : 0 < (Real.log (3 : ℝ)) ^ α := Real.rpow_pos_of_pos hlog3_pos α
    nlinarith
  have hα_nn : 0 ≤ α := by
    by_contra hneg
    push Not at hneg
    obtain ⟨k, hk⟩ := exists_nat_gt (max (max C 2) (Real.exp 1))
    have hk2 : 2 ≤ k := by
      have : (2 : ℝ) < (k : ℝ) :=
        lt_of_le_of_lt ((le_max_right C 2).trans (le_max_left _ _)) hk
      exact_mod_cast this.le
    have hpow_ge : ∀ m : ℕ, 1 ≤ m → m ≤ 2 ^ m - 1 := by
      intro m
      induction m with
      | zero => omega
      | succ m ihm =>
        intro _
        cases m with
        | zero => norm_num
        | succ m =>
          have hprev := ihm (Nat.succ_le_succ (Nat.zero_le m))
          have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ 2 (by norm_num)
          rw [pow_succ]; omega
    have hsp : k ≤ sparsity (orFun k) := by
      rw [sparsity_orFun]; exact hpow_ge k (by omega)
    have hb := hbound (orFun k) (by omega)
    rw [hor_mbs k] at hb
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (sparsity (orFun k) : ℝ) := by
      have hexp_le : Real.exp 1 ≤ (sparsity (orFun k) : ℝ) := by
        have hke : Real.exp 1 < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
        have hks : (k : ℝ) ≤ (sparsity (orFun k) : ℝ) := by exact_mod_cast hsp
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (sparsity (orFun k) : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp_le
    have hrpow_le1 : (Real.log (sparsity (orFun k) : ℝ)) ^ α ≤ 1 := by
      calc (Real.log (sparsity (orFun k) : ℝ)) ^ α
          ≤ (Real.log (sparsity (orFun k) : ℝ)) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlog_ge1 hneg.le
        _ = 1 := Real.rpow_zero _
    have hkC : C < (k : ℝ) := lt_of_le_of_lt ((le_max_left C 2).trans (le_max_left _ _)) hk
    nlinarith
  refine ⟨max 1 (C * (Real.log 8) ^ α),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {n} f ↦ ?_⟩
  by_cases hs0 : sensitivity f = 0
  · rw [hs0, Nat.cast_zero]
    have h1 : (0 : ℝ) ≤ max 1 (C * (Real.log 8) ^ α) := le_trans zero_le_one (le_max_left _ _)
    exact mul_nonneg h1 (Real.rpow_nonneg (Nat.cast_nonneg _) α)
  -- Nonzero sensitivity implies `f` is nonconstant, hence `1 ≤ deg(f)`.
  obtain ⟨w, -, hw_eq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (BitString n))
    Finset.univ_nonempty (sensitivityAt f)
  have hsw : sensitivityAt f w = sensitivity f := hw_eq.symm
  have hnc : ∃ x y, f x ≠ f y := by
    have hpos : 0 < (sensitiveCoords f w).card := by
      rw [← sensitivityAt_eq_card_sensitiveCoords, hsw]; exact Nat.pos_of_ne_zero hs0
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨Function.update w i (!w i), w, (Finset.mem_filter.mp hi).2⟩
  have hdeg_pos : 1 ≤ QueryComplexity.degree f := by
    by_contra h0
    have hd0 : QueryComplexity.degree f = 0 := by omega
    have hsp0 : sparsity f = 0 := by
      rw [sparsity_eq_card_monomialSupport, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro S hS
      obtain ⟨hne, hnz⟩ := mem_monomialSupport.mp hS
      exact hnz (degree_le_iff_monomialCoeff_eq_zero.mp (le_of_eq hd0) S
        (Finset.card_pos.mpr hne))
    have := sparsity_pos_of_nonconstant hnc
    omega
  let g := shiftFun w f
  have hg_deg : QueryComplexity.degree g = QueryComplexity.degree f := degree_shiftFun w f
  have h0w : (fun _ : Fin n ↦ false) + w = w := by
    funext i; change xor false (w i) = w i; simp
  have hs_le_mbs : sensitivity f ≤ monotoneBlockSensitivity g := by
    calc sensitivity f = sensitivityAt f w := hsw.symm
      _ = sensitivityAt g (fun _ ↦ false) := by rw [sensitivityAt_shiftFun, h0w]
      _ = monotoneSensitivityAt g (fun _ ↦ false) := (monotoneSensitivityAt_false g).symm
      _ ≤ monotoneBlockSensitivityAt g (fun _ ↦ false) :=
          monotoneSensitivityAt_le_monotoneBlockSensitivityAt g _
      _ ≤ monotoneBlockSensitivity g := monotoneBlockSensitivityAt_le_monotoneBlockSensitivity g _
  by_cases hsp2 : 2 ≤ sparsity g
  · have hlog_le : Real.log (sparsity g : ℝ) ≤ (QueryComplexity.degree f : ℝ) * Real.log 8 := by
      have hsp_pos : (0 : ℝ) < (sparsity g : ℝ) := by exact_mod_cast (by omega : 0 < sparsity g)
      have h8 := sparsity_le_eight_pow_degree g
      have h8r : (sparsity g : ℝ) ≤ (8 : ℝ) ^ (QueryComplexity.degree g) := by exact_mod_cast h8
      calc Real.log (sparsity g : ℝ)
          ≤ Real.log ((8 : ℝ) ^ (QueryComplexity.degree g)) := Real.log_le_log hsp_pos h8r
        _ = (QueryComplexity.degree f : ℝ) * Real.log 8 := by rw [Real.log_pow, hg_deg]
    have hlog_nn : 0 ≤ Real.log (sparsity g : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ sparsity g))
    have hlog8_nn : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    calc (sensitivity f : ℝ)
        ≤ (monotoneBlockSensitivity g : ℝ) := by exact_mod_cast hs_le_mbs
      _ ≤ C * (Real.log (sparsity g : ℝ)) ^ α := hbound g hsp2
      _ ≤ C * ((QueryComplexity.degree f : ℝ) * Real.log 8) ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlog_nn hlog_le hα_nn) hC_pos.le
      _ = (C * (Real.log 8) ^ α) * (QueryComplexity.degree f : ℝ) ^ α := by
          rw [Real.mul_rpow (Nat.cast_nonneg _) hlog8_nn]; ring
      _ ≤ max 1 (C * (Real.log 8) ^ α) * (QueryComplexity.degree f : ℝ) ^ α :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg (Nat.cast_nonneg _) α)
  · have hsp1 : sparsity g ≤ 1 := by omega
    have hs1 : sensitivity f ≤ 1 := by
      rw [← hsw, ← h0w, ← sensitivityAt_shiftFun]
      exact sensitivityAt_false_le_one_of_sparsity_le_one hsp1
    have hdeg1 : (1 : ℝ) ≤ (QueryComplexity.degree f : ℝ) := by exact_mod_cast hdeg_pos
    have hrpow1 : (1 : ℝ) ≤ (QueryComplexity.degree f : ℝ) ^ α :=
      Real.one_le_rpow hdeg1 hα_nn
    calc (sensitivity f : ℝ) ≤ 1 := by exact_mod_cast hs1
      _ ≤ 1 * (QueryComplexity.degree f : ℝ) ^ α := by linarith
      _ ≤ max 1 (C * (Real.log 8) ^ α) * (QueryComplexity.degree f : ℝ) ^ α :=
          mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg (Nat.cast_nonneg _) α)

/-- Converse of **Theorem `s(f)-deg`** (`arXiv:2406.07859`, Section 1 & Appendix C):
if `s(f) ≤ C · (deg(f))^α` (`0 ≤ α`, `0 < C`) for every Boolean function `f`, then
`mbs(f) ≤ 4 · C · (Nat.clog 2 (2 · spar(f)))^α` (hence `O((log(spar(f)))^α)` for `2 ≤ spar(f)`). -/
theorem mbs_le_const_mul_clog_sparsity_rpow_of_sensitivity_le_degree_rpow {α C : ℝ}
    (hC : 0 < C) (hα : 0 ≤ α)
    (hsdeg : ∀ {n : ℕ} (f : BooleanFunction n),
      (sensitivity f : ℝ) ≤ C * (QueryComplexity.degree f : ℝ) ^ α)
    {n : ℕ} (f : BooleanFunction n) :
    (monotoneBlockSensitivity f : ℝ) ≤
      4 * C * (Nat.clog 2 (2 * sparsity f) : ℝ) ^ α := by
  obtain ⟨r, hA, hmbs_le, hdeg_le⟩ := exists_lowDegree_highSensitivity_of_mbs f
  have hle : (QueryComplexity.degree hA : ℝ) ≤ (Nat.clog 2 (2 * sparsity f) : ℝ) := by
    exact_mod_cast hdeg_le
  calc (monotoneBlockSensitivity f : ℝ)
      ≤ 4 * (sensitivity hA : ℝ) := by exact_mod_cast hmbs_le
    _ ≤ 4 * (C * (QueryComplexity.degree hA : ℝ) ^ α) :=
        mul_le_mul_of_nonneg_left (hsdeg hA) (by norm_num)
    _ ≤ 4 * (C * (Nat.clog 2 (2 * sparsity f) : ℝ) ^ α) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hle hα) hC.le)
          (by norm_num)
    _ = 4 * C * (Nat.clog 2 (2 * sparsity f) : ℝ) ^ α := by ring

end Papers.arxiv_2406_07859
