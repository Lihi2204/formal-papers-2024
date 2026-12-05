module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cunsheng Ding, Zhonghua Sun, Qianqian Yan,
   "The Support Designs of Several Families of Lifted Linear Codes", arXiv:2407.15104 (v3),
   https://arxiv.org/abs/2407.15104. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SupportDesign
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Papers.arxiv_2407_15104.LiftedSimplexHamming

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Data.Finset.Basic
import TauCeti.InformationTheory.Coding.MacWilliams.Basic

/-!
# Binary and Lifted $[15, 11, 3]$ Hamming Codes and Their Support $2$-Designs

This module formalizes Section 4.2, Example 26 (`main.tex:924–963`,
`arXiv:2407.15104v3`) of Cunsheng Ding, Zhonghua Sun, and Qianqian Yan, *The Support Designs of
Several Families of Lifted Linear Codes*, strictly under standard Lean axioms:

1. **Binary Hamming code $\mathcal{H}_{(2,4)}$**: parameters $[15, 11, 3]_2$, exact weight
   polynomial via MacWilliams duality on the $[15, 4, 8]_2$ constant-weight Simplex code, the
   repaired weight-$9$ coefficient $A_9 = 280$ (with counterexample against `main.tex:927`),
   binary $1$-to-$1$ block-codeword multiplicity, and all eleven support $2$-designs
   (`2-(15, 3, 1)` through `2-(15, 12, 22)` and complete `2-(15, 15, 1)`).
2. **Lifted Hamming code $\mathcal{H}_{(2,4)}(2 \mid 2^2)$**: parameters $[15, 11, 3]_4$ and exact
   weight polynomial for any quadratic field extension $K / \mathbb{F}_2$, the small-weight
   support-block classifications at weights $3$, $4$, and $5$ (`#B_5 = 483`), and the affine
   hyperplane machinery used in `LiftedHammingExamples.lean` to complete the $6 \le w \le 15$
   designs and $\mathbb{F}_4$ example summary.

## Source correspondence

* `main.tex` (`arXiv:2407.15104v3`, Section 4.2, Example 26,
  `924–963`):
  * Binary Hamming code $\mathcal{H}_{(2,4)}$: `binaryHammingCode_four_parameters`,
    `weightEnumerator_binarySimplexCode_four`, `weightPolynomial_binaryHammingCode_four`,
    `weightDistribution_binaryHammingCode_four`,
    `card_supportBlocks_eq_weightDistribution_zmod_two`,
    `binaryHammingCode_four_supportDesigns`, `binaryHammingCode_four_example`,
    `binaryHammingCode_four_weight9_erratum`.
  * Lifted Hamming code $\mathcal{H}_{(2,4)}(2 \mid 2^2)$ (parameters, weight polynomial, and
    weights $3, 4, 5$; weights $6 \le w \le 15$ and full design summary continue in
    `LiftedHammingExamples.lean`): `liftedHammingCode_two_four_two_parameters`,
    `weightPolynomial_liftedHammingCode_two_four_two`,
    `weightDistribution_liftedHammingCode_two_four_two`.

## Formalization Notes

* `main.tex:927`: the displayed weight enumerator of $\mathcal{H}_{(2,4)}$ prints `+ 9, 280z^9 +`
  instead of `+ 280z^9 +` (`binaryHammingCode_four_weight9_erratum`).
-/

public section

namespace Papers.arxiv_2407_15104

open Finset Function
open scoped BigOperators

section Example26

/-- Finite-type instance on `Projectivization (ZMod 2) (Fin 4 → ZMod 2)` for Example 26. -/
noncomputable local instance instFintypeProjZModTwoFour :
    Fintype (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) :=
  Fintype.ofFinite _

/-- Decidable equality instance on `Projectivization (ZMod 2) (Fin 4 → ZMod 2)`. -/
noncomputable local instance instDecidableEqProjZModTwoFour :
    DecidableEq (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) :=
  Classical.decEq _

/-- Abbreviation for `PG(3, \mathbb{F}_2) = Projectivization (ZMod 2) (Fin 4 → ZMod 2)`. -/
noncomputable abbrev P24 := Projectivization (ZMod 2) (Fin 4 → ZMod 2)
private noncomputable abbrev binSim4 := TauCeti.simplexCode (ZMod 2) (Fin 4 → ZMod 2)
/-- Abbreviation for the `[15, 11, 3]_2` binary Hamming code `\mathcal{H}_{(2,4)}`. -/
noncomputable abbrev binHam4 := TauCeti.projectiveHammingCode (ZMod 2) (Fin 4 → ZMod 2)

private noncomputable abbrev binHam4Poly : Polynomial ℤ :=
  1 + Polynomial.C (35 : ℤ) * Polynomial.X ^ 3 + Polynomial.C (105 : ℤ) * Polynomial.X ^ 4 +
    Polynomial.C (168 : ℤ) * Polynomial.X ^ 5 + Polynomial.C (280 : ℤ) * Polynomial.X ^ 6 +
    Polynomial.C (435 : ℤ) * Polynomial.X ^ 7 + Polynomial.C (435 : ℤ) * Polynomial.X ^ 8 +
    Polynomial.C (280 : ℤ) * Polynomial.X ^ 9 + Polynomial.C (168 : ℤ) * Polynomial.X ^ 10 +
    Polynomial.C (105 : ℤ) * Polynomial.X ^ 11 + Polynomial.C (35 : ℤ) * Polynomial.X ^ 12 +
    Polynomial.X ^ 15

/-- Weight polynomial of the lifted binary Hamming code `\mathcal{H}_{(2,4)}(2 \mid 2^2)`. -/
noncomputable abbrev liftHam4Poly : Polynomial ℤ :=
  1 + Polynomial.C (105 : ℤ) * Polynomial.X ^ 3 + Polynomial.C (315 : ℤ) * Polynomial.X ^ 4 +
    Polynomial.C (2394 : ℤ) * Polynomial.X ^ 5 + Polynomial.C (15750 : ℤ) * Polynomial.X ^ 6 +
    Polynomial.C (54855 : ℤ) * Polynomial.X ^ 7 + Polynomial.C (160695 : ℤ) * Polynomial.X ^ 8 +
    Polynomial.C (391020 : ℤ) * Polynomial.X ^ 9 + Polynomial.C (688212 : ℤ) * Polynomial.X ^ 10 +
    Polynomial.C (949095 : ℤ) * Polynomial.X ^ 11 + Polynomial.C (937965 : ℤ) * Polynomial.X ^ 12 +
    Polynomial.C (659610 : ℤ) * Polynomial.X ^ 13 + Polynomial.C (277830 : ℤ) * Polynomial.X ^ 14 +
    Polynomial.C (56457 : ℤ) * Polynomial.X ^ 15

/-! ### 1. Binary Hamming code $\mathcal{H}_{(2,4)}$ and its eleven support $2$-designs -/

lemma isTDesign_of_exists_and_card {V : Type*} [Fintype V] {B : Finset (Finset V)}
    {k b l : ℕ} (h : ∃ l', B.IsTDesign 2 15 k l') (hcard : #B = b)
    (hmul : b * k.choose 2 = l * (15 : ℕ).choose 2) :
    B.IsTDesign 2 15 k l := by
  obtain ⟨l', hl'⟩ := h
  have heq := hl'.card_mul_choose_eq
  rw [hcard] at heq
  have h15 : 0 < (15 : ℕ).choose 2 := by decide
  have hl_eq : l' = l := Nat.eq_of_mul_eq_mul_right h15 (heq.symm.trans hmul)
  rwa [hl_eq] at hl'

lemma card_projectivization_zmod_two_four : Fintype.card P24 = 15 := by
  have h := @ProjectiveReedMuller.card_projectivization_fin_eq_div (ZMod 2) _ _ 3
    instFintypeProjZModTwoFour
  rw [ZMod.card] at h
  exact h.trans (by decide)

private lemma binaryHamming_params :
    Fintype.card P24 = 15 ∧ Module.finrank (ZMod 2) binHam4 = 11 ∧
      (binHam4 : Set (P24 → ZMod 2)).hammingMinDist = 3 := by
  have hn := card_projectivization_zmod_two_four
  have h2 : 2 ≤ Module.finrank (ZMod 2) (Fin 4 → ZMod 2) := by
    rw [Module.finrank_fin_fun]; decide
  refine ⟨hn, ?_, TauCeti.hammingMinDist_projectiveHammingCode h2⟩
  rw [TauCeti.finrank_projectiveHammingCode, hn, Module.finrank_fin_fun]

/-- Parameters `[15, 11, 3]_2` of the binary Hamming code `H_{(2,4)}`. -/
theorem binaryHammingCode_four_parameters :
    ∃ _ : Fintype (Projectivization (ZMod 2) (Fin 4 → ZMod 2)),
      let H := TauCeti.projectiveHammingCode (ZMod 2) (Fin 4 → ZMod 2)
      Fintype.card (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) = 15 ∧
        Module.finrank (ZMod 2) H = 11 ∧
        (H : Set (Projectivization (ZMod 2) (Fin 4 → ZMod 2) → ZMod 2)).hammingMinDist = 3 :=
  ⟨instFintypeProjZModTwoFour, binaryHamming_params⟩

private lemma weightEnumerator_binarySimplex_aux :
    (binSim4 : Set (P24 → ZMod 2)).weightEnumerator =
      MvPolynomial.X 0 ^ 15 + 15 * MvPolynomial.X 0 ^ 7 * MvPolynomial.X 1 ^ 8 := by
  have hcardS : Nat.card binSim4 = 16 := by
    rw [TauCeti.natCard_simplexCode, ZMod.card, Module.finrank_fin_fun]; norm_num
  have hwt : ∀ x ∈ (binSim4 : Set (P24 → ZMod 2)), x ≠ 0 → hammingNorm x = 8 := fun x hx hx0 ↦
    by rw [TauCeti.hammingNorm_eq_of_mem_simplexCode hx hx0, ZMod.card, Module.finrank_fin_fun]
       norm_num
  have hwd : ∀ w : ℕ, (binSim4 : Set (P24 → ZMod 2)).weightDistribution w =
      if w = 0 then 1 else if w = 8 then 15 else 0 := fun w ↦ by
    rw [TauCeti.weightDistribution_eq_of_constant_weight (Set.toFinite _) binSim4.zero_mem hwt w,
      SetLike.coe_sort_coe, hcardS]
  rw [Set.weightEnumerator_def, card_projectivization_zmod_two_four]
  have hterm : ∀ w ∈ Finset.range (15 + 1),
      MvPolynomial.C (((binSim4 : Set (P24 → ZMod 2)).weightDistribution w : ℤ)) *
        MvPolynomial.X 0 ^ (15 - w) * MvPolynomial.X 1 ^ w =
      (if w = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ 15 else 0) +
        (if w = 8 then 15 * MvPolynomial.X 0 ^ 7 * MvPolynomial.X 1 ^ 8 else 0) := by
    intro w _; rw [hwd w]
    by_cases hw0 : w = 0
    · subst hw0; simp
    · by_cases hw8 : w = 8
      · subst hw8; simp [hw0]
      · simp [hw0, hw8]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

/-- Bivariate weight enumerator of the `[15, 4, 8]_2` binary Simplex code `S_{(2,4)}`. -/
theorem weightEnumerator_binarySimplexCode_four :
    ∃ _ : Fintype (Projectivization (ZMod 2) (Fin 4 → ZMod 2)),
      (TauCeti.simplexCode (ZMod 2) (Fin 4 → ZMod 2) :
        Set (Projectivization (ZMod 2) (Fin 4 → ZMod 2) → ZMod 2)).weightEnumerator =
        MvPolynomial.X 0 ^ 15 + 15 * MvPolynomial.X 0 ^ 7 * MvPolynomial.X 1 ^ 8 :=
  ⟨instFintypeProjZModTwoFour, weightEnumerator_binarySimplex_aux⟩

private lemma binaryHammingCode_four_poly_id :
    (1 + Polynomial.X : Polynomial ℤ) ^ 15 +
        15 * (1 + Polynomial.X) ^ 7 * (1 - Polynomial.X) ^ 8 = 16 * binHam4Poly := by
  simp only [binHam4Poly, Polynomial.C_ofNat]; ring

private lemma weightPolynomial_binaryHamming_aux :
    (binHam4 : Set (P24 → ZMod 2)).weightPolynomial = binHam4Poly := by
  have hmw := Submodule.natCard_mul_weightEnumerator_euclideanDual binSim4
  rw [TauCeti.euclideanDual_simplexCode] at hmw
  have hcardS : Nat.card binSim4 = 16 := by
    rw [TauCeti.natCard_simplexCode, ZMod.card, Module.finrank_fin_fun]; norm_num
  have hcardF : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hcardS, hcardF] at hmw
  have hev := TauCeti.aeval_macWilliams_identity hmw (A := Polynomial ℤ) 1 Polynomial.X
  erw [Set.aeval_weightEnumerator, weightEnumerator_binarySimplex_aux] at hev
  simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Nat.cast_ofNat, one_mul,
    show (2 : Polynomial ℤ) - 1 = 1 by ring] at hev
  rw [binaryHammingCode_four_poly_id] at hev
  exact mul_left_cancel₀ (by norm_num : (16 : Polynomial ℤ) ≠ 0) hev

/-- Exact univariate weight polynomial of the binary `[15, 11, 3]_2` Hamming code `H_{(2,4)}`
(repairing the `main.tex:927` typo at `z^9` from `9, 280z^9` to `280z^9`). -/
theorem weightPolynomial_binaryHammingCode_four :
    ∃ _ : Fintype (Projectivization (ZMod 2) (Fin 4 → ZMod 2)),
      (TauCeti.projectiveHammingCode (ZMod 2) (Fin 4 → ZMod 2) :
        Set (Projectivization (ZMod 2) (Fin 4 → ZMod 2) → ZMod 2)).weightPolynomial =
        1 + Polynomial.C (35 : ℤ) * Polynomial.X ^ 3 +
          Polynomial.C (105 : ℤ) * Polynomial.X ^ 4 + Polynomial.C (168 : ℤ) * Polynomial.X ^ 5 +
          Polynomial.C (280 : ℤ) * Polynomial.X ^ 6 + Polynomial.C (435 : ℤ) * Polynomial.X ^ 7 +
          Polynomial.C (435 : ℤ) * Polynomial.X ^ 8 + Polynomial.C (280 : ℤ) * Polynomial.X ^ 9 +
          Polynomial.C (168 : ℤ) * Polynomial.X ^ 10 +
          Polynomial.C (105 : ℤ) * Polynomial.X ^ 11 + Polynomial.C (35 : ℤ) * Polynomial.X ^ 12 +
          Polynomial.X ^ 15 :=
  ⟨instFintypeProjZModTwoFour, weightPolynomial_binaryHamming_aux⟩

private lemma weightDistribution_binaryHamming_aux :
    let H := (binHam4 : Set (P24 → ZMod 2))
    H.weightDistribution 3 = 35 ∧ H.weightDistribution 4 = 105 ∧
      H.weightDistribution 5 = 168 ∧ H.weightDistribution 6 = 280 ∧
      H.weightDistribution 7 = 435 ∧ H.weightDistribution 8 = 435 ∧
      H.weightDistribution 9 = 280 ∧ H.weightDistribution 10 = 168 ∧
      H.weightDistribution 11 = 105 ∧ H.weightDistribution 12 = 35 ∧
      H.weightDistribution 15 = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Nat.cast_inj (R := ℤ).mp (by
      rw [← Set.coeff_weightPolynomial, weightPolynomial_binaryHamming_aux]
      simp [binHam4Poly, Polynomial.coeff_X_pow, Polynomial.coeff_one])

/-- Explicit nonzero weight counts of the binary `[15, 11, 3]_2` Hamming code `H_{(2,4)}`. -/
theorem weightDistribution_binaryHammingCode_four :
    ∃ _ : Fintype (Projectivization (ZMod 2) (Fin 4 → ZMod 2)),
      let H := (TauCeti.projectiveHammingCode (ZMod 2) (Fin 4 → ZMod 2) :
        Set (Projectivization (ZMod 2) (Fin 4 → ZMod 2) → ZMod 2))
      H.weightDistribution 3 = 35 ∧ H.weightDistribution 4 = 105 ∧
        H.weightDistribution 5 = 168 ∧ H.weightDistribution 6 = 280 ∧
        H.weightDistribution 7 = 435 ∧ H.weightDistribution 8 = 435 ∧
        H.weightDistribution 9 = 280 ∧ H.weightDistribution 10 = 168 ∧
        H.weightDistribution 11 = 105 ∧ H.weightDistribution 12 = 35 ∧
        H.weightDistribution 15 = 1 :=
  ⟨instFintypeProjZModTwoFour, weightDistribution_binaryHamming_aux⟩

/-- Over `ZMod 2`, distinct codewords have distinct Hamming supports, so for every `k ≥ 1` the
support block count `#(C.supportBlocks k)` equals `C.weightDistribution k`. -/
theorem card_supportBlocks_eq_weightDistribution_zmod_two {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) {k : ℕ} (hk : 1 ≤ k) :
    #((C : Set (ι → ZMod 2)).supportBlocks k) = (C : Set (ι → ZMod 2)).weightDistribution k := by
  have h := C.card_supportBlocks_mul_pred_card_eq_weightDistribution hk
    fun c₁ _ c₂ _ hsupp _ ↦ ⟨1, by
      rw [one_smul]; ext j
      have hc1 : c₁ j = 0 ∨ c₁ j = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (c₁ j)
      have hc2 : c₂ j = 0 ∨ c₂ j = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (c₂ j)
      have hiff : c₁ j ≠ 0 ↔ c₂ j ≠ 0 := by
        simpa [Function.mem_hammingSupport] using Finset.ext_iff.mp hsupp j
      rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;> simp_all⟩
  rw [ZMod.card] at h
  simpa using h

lemma binaryHamming_designs_aux :
    let H := (binHam4 : Set (P24 → ZMod 2))
    (H.supportBlocks 3).IsTDesign 2 15 3 1 ∧ (H.supportBlocks 4).IsTDesign 2 15 4 6 ∧
      (H.supportBlocks 5).IsTDesign 2 15 5 16 ∧ (H.supportBlocks 6).IsTDesign 2 15 6 40 ∧
      (H.supportBlocks 7).IsTDesign 2 15 7 87 ∧ (H.supportBlocks 8).IsTDesign 2 15 8 116 ∧
      (H.supportBlocks 9).IsTDesign 2 15 9 96 ∧ (H.supportBlocks 10).IsTDesign 2 15 10 72 ∧
      (H.supportBlocks 11).IsTDesign 2 15 11 55 ∧ (H.supportBlocks 12).IsTDesign 2 15 12 22 ∧
      (H.supportBlocks 15).IsTDesign 2 15 15 1 ∧
      H.supportBlocks 15 = Finset.univ.powersetCard 15 := by
  set H := (binHam4 : Set (P24 → ZMod 2))
  have hn := card_projectivization_zmod_two_four
  have hwd := weightDistribution_binaryHamming_aux
  have hmk : ∀ {i b l : ℕ}, 2 ≤ i → H.weightDistribution i = b → b ≠ 0 →
      b * i.choose 2 = l * (15 : ℕ).choose 2 → (H.supportBlocks i).IsTDesign 2 15 i l := by
    intro i b l hi hb hne hmul
    have hsub := binHam4.supportBlocks_isTDesign_of_isMultiplyPretransitive
      ((pglPermSubgroup_le_coordPermMonomialAut_projectiveHammingCode (ZMod 2) 4).trans
        binHam4.coordPermMonomialAut_le_coordPermSemilinearAut)
      (ProjectiveReedMuller.isMultiplyPretransitive_two_pglPermSubgroup 4 (ZMod 2)) hi (hb ▸ hne)
    rw [hn] at hsub
    exact isTDesign_of_exists_and_card hsub
      (by rw [card_supportBlocks_eq_weightDistribution_zmod_two binHam4 (by omega), hb]) hmul
  have h15_eq : H.supportBlocks 15 = Finset.univ.powersetCard 15 := by
    refine Finset.eq_of_subset_of_card_le (Set.supportBlocks_subset_powersetCard H 15) ?_
    rw [card_supportBlocks_eq_weightDistribution_zmod_two binHam4 (by omega),
      hwd.2.2.2.2.2.2.2.2.2.2, Finset.card_powersetCard, Finset.card_univ, hn]
    decide
  refine ⟨hmk (by omega) hwd.1 (by decide) (by decide),
    hmk (by omega) hwd.2.1 (by decide) (by decide),
    hmk (by omega) hwd.2.2.1 (by decide) (by decide),
    hmk (by omega) hwd.2.2.2.1 (by decide) (by decide),
    hmk (by omega) hwd.2.2.2.2.1 (by decide) (by decide),
    hmk (by omega) hwd.2.2.2.2.2.1 (by decide) (by decide),
    hmk (by omega) hwd.2.2.2.2.2.2.1 (by decide) (by decide),
    hmk (by omega) hwd.2.2.2.2.2.2.2.1 (by decide) (by decide),
    hmk (by omega) hwd.2.2.2.2.2.2.2.2.1 (by decide) (by decide),
    hmk (by omega) hwd.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide),
    hmk (by omega) hwd.2.2.2.2.2.2.2.2.2.2 (by decide) (by decide), h15_eq⟩

/-- **All eleven support $2$-designs of $\mathcal{H}_{(2,4)}$** (Example 26, `main.tex:930–943`).
-/
theorem binaryHammingCode_four_supportDesigns :
    ∃ _ : Fintype (Projectivization (ZMod 2) (Fin 4 → ZMod 2)),
      let H := (TauCeti.projectiveHammingCode (ZMod 2) (Fin 4 → ZMod 2) :
        Set (Projectivization (ZMod 2) (Fin 4 → ZMod 2) → ZMod 2))
      (H.supportBlocks 3).IsTDesign 2 15 3 1 ∧ (H.supportBlocks 4).IsTDesign 2 15 4 6 ∧
        (H.supportBlocks 5).IsTDesign 2 15 5 16 ∧ (H.supportBlocks 6).IsTDesign 2 15 6 40 ∧
        (H.supportBlocks 7).IsTDesign 2 15 7 87 ∧ (H.supportBlocks 8).IsTDesign 2 15 8 116 ∧
        (H.supportBlocks 9).IsTDesign 2 15 9 96 ∧ (H.supportBlocks 10).IsTDesign 2 15 10 72 ∧
        (H.supportBlocks 11).IsTDesign 2 15 11 55 ∧ (H.supportBlocks 12).IsTDesign 2 15 12 22 ∧
        (H.supportBlocks 15).IsTDesign 2 15 15 1 ∧
        H.supportBlocks 15 = Finset.univ.powersetCard 15 :=
  ⟨instFintypeProjZModTwoFour, binaryHamming_designs_aux⟩

/-- **Complete Example 26 summary for the binary Hamming code $\mathcal{H}_{(2,4)}$**
(`main.tex:924–943`): `[15, 11, 3]_2` parameters, repaired weight polynomial, and all eleven
support $2$-designs. -/
theorem binaryHammingCode_four_example :
    ∃ _ : Fintype (Projectivization (ZMod 2) (Fin 4 → ZMod 2)),
      let H := TauCeti.projectiveHammingCode (ZMod 2) (Fin 4 → ZMod 2)
      let Hs := (H : Set (Projectivization (ZMod 2) (Fin 4 → ZMod 2) → ZMod 2))
      Fintype.card (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) = 15 ∧
        Module.finrank (ZMod 2) H = 11 ∧ Hs.hammingMinDist = 3 ∧
        Hs.weightPolynomial =
          1 + Polynomial.C (35 : ℤ) * Polynomial.X ^ 3 +
            Polynomial.C (105 : ℤ) * Polynomial.X ^ 4 + Polynomial.C (168 : ℤ) * Polynomial.X ^ 5 +
            Polynomial.C (280 : ℤ) * Polynomial.X ^ 6 + Polynomial.C (435 : ℤ) * Polynomial.X ^ 7 +
            Polynomial.C (435 : ℤ) * Polynomial.X ^ 8 + Polynomial.C (280 : ℤ) * Polynomial.X ^ 9 +
            Polynomial.C (168 : ℤ) * Polynomial.X ^ 10 +
            Polynomial.C (105 : ℤ) * Polynomial.X ^ 11 +
            Polynomial.C (35 : ℤ) * Polynomial.X ^ 12 + Polynomial.X ^ 15 ∧
        (Hs.supportBlocks 3).IsTDesign 2 15 3 1 ∧ (Hs.supportBlocks 4).IsTDesign 2 15 4 6 ∧
        (Hs.supportBlocks 5).IsTDesign 2 15 5 16 ∧ (Hs.supportBlocks 6).IsTDesign 2 15 6 40 ∧
        (Hs.supportBlocks 7).IsTDesign 2 15 7 87 ∧ (Hs.supportBlocks 8).IsTDesign 2 15 8 116 ∧
        (Hs.supportBlocks 9).IsTDesign 2 15 9 96 ∧ (Hs.supportBlocks 10).IsTDesign 2 15 10 72 ∧
        (Hs.supportBlocks 11).IsTDesign 2 15 11 55 ∧
        (Hs.supportBlocks 12).IsTDesign 2 15 12 22 ∧
        (Hs.supportBlocks 15).IsTDesign 2 15 15 1 ∧
        Hs.supportBlocks 15 = Finset.univ.powersetCard 15 :=
  ⟨instFintypeProjZModTwoFour, binaryHamming_params.1, binaryHamming_params.2.1,
    binaryHamming_params.2.2, weightPolynomial_binaryHamming_aux, binaryHamming_designs_aux.1,
    binaryHamming_designs_aux.2.1, binaryHamming_designs_aux.2.2.1,
    binaryHamming_designs_aux.2.2.2.1, binaryHamming_designs_aux.2.2.2.2.1,
    binaryHamming_designs_aux.2.2.2.2.2.1, binaryHamming_designs_aux.2.2.2.2.2.2.1,
    binaryHamming_designs_aux.2.2.2.2.2.2.2.1, binaryHamming_designs_aux.2.2.2.2.2.2.2.2.1,
    binaryHamming_designs_aux.2.2.2.2.2.2.2.2.2.1, binaryHamming_designs_aux.2.2.2.2.2.2.2.2.2.2.1,
    binaryHamming_designs_aux.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **Erratum counterexample for `main.tex:927`**: in $\mathcal{H}_{(2,4)}$, the weight-$9$
codeword count is `280` (neither `9280` nor `9` from `+ 9, 280z^9 +`). -/
theorem binaryHammingCode_four_weight9_erratum :
    ∃ _ : Fintype (Projectivization (ZMod 2) (Fin 4 → ZMod 2)),
      let H := (TauCeti.projectiveHammingCode (ZMod 2) (Fin 4 → ZMod 2) :
        Set (Projectivization (ZMod 2) (Fin 4 → ZMod 2) → ZMod 2))
      H.weightDistribution 9 = 280 ∧ H.weightDistribution 9 ≠ 9280 ∧
        H.weightDistribution 9 ≠ 9 :=
  have h9 := weightDistribution_binaryHamming_aux.2.2.2.2.2.2.1
  ⟨instFintypeProjZModTwoFour, h9, by rw [h9]; decide, by rw [h9]; decide⟩

/-! ### 2. Lifted Hamming code $\mathcal{H}_{(2,4)}(2 \mid 2^2)$: parameters & weight polynomial -/

private lemma liftedHammingCode_two_four_two_poly_id :
    (1 + 3 * Polynomial.X : Polynomial ℤ) ^ 15 +
        45 * (1 + 3 * Polynomial.X) ^ 7 * (1 - Polynomial.X) ^ 8 +
        210 * (1 + 3 * Polynomial.X) ^ 3 * (1 - Polynomial.X) ^ 12 = 256 * liftHam4Poly := by
  simp only [liftHam4Poly, Polynomial.C_ofNat]; ring

lemma liftedHamming_params_aux (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] (hdimK : Module.finrank (ZMod 2) K = 2) :
    Fintype.card K = 4 ∧ Fintype.card P24 = 15 ∧
      Module.finrank K (liftedCode K binHam4) = 11 ∧
      (liftedCode K binHam4 : Set (P24 → K)).hammingMinDist = 3 := by
  have hcardK : Fintype.card K = 4 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hdimK]; norm_num
  have hp := liftedHammingCode_parameters (ZMod 2) K (m := 4) (by omega)
  dsimp only at hp
  rw [ZMod.card] at hp
  exact ⟨hcardK, by simpa using hp.1, by simpa using hp.2.1, hp.2.2⟩

/-- Parameters `[15, 11, 3]_4` of the lifted Hamming code `H_{(2,4)}(2 | 2^2)`. -/
theorem liftedHammingCode_two_four_two_parameters (K : Type*) [Field K] [Fintype K]
    [DecidableEq K] [Algebra (ZMod 2) K] (hdimK : Module.finrank (ZMod 2) K = 2) :
    ∃ _ : Fintype (Projectivization (ZMod 2) (Fin 4 → ZMod 2)),
      let H := liftedCode K (TauCeti.projectiveHammingCode (ZMod 2) (Fin 4 → ZMod 2))
      Fintype.card K = 4 ∧ Fintype.card (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) = 15 ∧
        Module.finrank K H = 11 ∧
        (H : Set (Projectivization (ZMod 2) (Fin 4 → ZMod 2) → K)).hammingMinDist = 3 :=
  ⟨instFintypeProjZModTwoFour, liftedHamming_params_aux K hdimK⟩

lemma weightPolynomial_liftedHamming_aux (K : Type*) [Field K] [Finite K] [DecidableEq K]
    [Algebra (ZMod 2) K] (hdimK : Module.finrank (ZMod 2) K = 2) :
    (liftedCode K binHam4 : Set (P24 → K)).weightPolynomial = liftHam4Poly := by
  have hrat := weightPolynomial_liftedHammingCode_map_rat (ZMod 2) K (m := 4) (ℓ := 2)
    (by omega) hdimK
  dsimp only at hrat
  have hIcc12 : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  have hIcc11 : (Finset.Icc 1 1 : Finset ℕ) = {1} := by decide
  rw [card_projectivization_zmod_two_four, ZMod.card, hIcc12, Finset.sum_pair (by decide),
    hIcc11, Finset.prod_singleton] at hrat
  rw [hIcc12, Finset.prod_pair (by decide),
    show simplexWeight 2 4 1 = 8 by rw [simplexWeight_def]; decide,
    show simplexWeight 2 4 2 = 12 by rw [simplexWeight_def]; decide] at hrat
  norm_num at hrat
  have hidQ := congrArg (Polynomial.map (Int.castRingHom ℚ)) liftedHammingCode_two_four_two_poly_id
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_ofNat, eq_intCast,
    Int.cast_ofNat] at hidQ
  have hmul : (256 : Polynomial ℚ) *
      (liftedCode K binHam4 : Set (P24 → K)).weightPolynomial.map (Int.castRingHom ℚ) =
      (256 : Polynomial ℚ) * liftHam4Poly.map (Int.castRingHom ℚ) := by
    rw [hrat, ← mul_assoc]
    have h256 : (256 : Polynomial ℚ) * Polynomial.C (1 / 256 : ℚ) = 1 := by
      rw [← Polynomial.C_ofNat 256, ← Polynomial.C_mul]; norm_num
    rw [h256, one_mul]
    simp only [Polynomial.C_ofNat]
    rw [← add_assoc, hidQ]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_ofNat, eq_intCast, Int.cast_ofNat]
  exact Polynomial.map_injective _ Int.cast_injective
    (mul_left_cancel₀ (by norm_num : (256 : Polynomial ℚ) ≠ 0) hmul)

/-- Exact univariate weight polynomial of the lifted Hamming code `H_{(2,4)}(2 | 2^2)`. -/
theorem weightPolynomial_liftedHammingCode_two_four_two (K : Type*) [Field K] [Finite K]
    [DecidableEq K] [Algebra (ZMod 2) K] (hdimK : Module.finrank (ZMod 2) K = 2) :
    ∃ _ : Fintype (Projectivization (ZMod 2) (Fin 4 → ZMod 2)),
      (liftedCode K (TauCeti.projectiveHammingCode (ZMod 2) (Fin 4 → ZMod 2)) :
        Set (Projectivization (ZMod 2) (Fin 4 → ZMod 2) → K)).weightPolynomial =
        1 + Polynomial.C (105 : ℤ) * Polynomial.X ^ 3 +
          Polynomial.C (315 : ℤ) * Polynomial.X ^ 4 +
          Polynomial.C (2394 : ℤ) * Polynomial.X ^ 5 +
          Polynomial.C (15750 : ℤ) * Polynomial.X ^ 6 +
          Polynomial.C (54855 : ℤ) * Polynomial.X ^ 7 +
          Polynomial.C (160695 : ℤ) * Polynomial.X ^ 8 +
          Polynomial.C (391020 : ℤ) * Polynomial.X ^ 9 +
          Polynomial.C (688212 : ℤ) * Polynomial.X ^ 10 +
          Polynomial.C (949095 : ℤ) * Polynomial.X ^ 11 +
          Polynomial.C (937965 : ℤ) * Polynomial.X ^ 12 +
          Polynomial.C (659610 : ℤ) * Polynomial.X ^ 13 +
          Polynomial.C (277830 : ℤ) * Polynomial.X ^ 14 +
          Polynomial.C (56457 : ℤ) * Polynomial.X ^ 15 :=
  ⟨instFintypeProjZModTwoFour, weightPolynomial_liftedHamming_aux K hdimK⟩

lemma weightDistribution_liftedHamming_aux (K : Type*) [Field K] [Finite K]
    [DecidableEq K] [Algebra (ZMod 2) K] (hdimK : Module.finrank (ZMod 2) K = 2) :
    let H := (liftedCode K binHam4 : Set (P24 → K))
    H.weightDistribution 3 = 105 ∧ H.weightDistribution 4 = 315 ∧
      H.weightDistribution 5 = 2394 ∧ H.weightDistribution 6 = 15750 ∧
      H.weightDistribution 7 = 54855 ∧ H.weightDistribution 8 = 160695 ∧
      H.weightDistribution 9 = 391020 ∧ H.weightDistribution 10 = 688212 ∧
      H.weightDistribution 11 = 949095 ∧ H.weightDistribution 12 = 937965 ∧
      H.weightDistribution 13 = 659610 ∧ H.weightDistribution 14 = 277830 ∧
      H.weightDistribution 15 = 56457 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Nat.cast_inj (R := ℤ).mp (by
      rw [← Set.coeff_weightPolynomial, weightPolynomial_liftedHamming_aux K hdimK]
      simp [liftHam4Poly, Polynomial.coeff_X_pow, Polynomial.coeff_one])

/-- Explicit nonzero weight counts for `3 ≤ i ≤ 15` of `H_{(2,4)}(2 | 2^2)`. -/
theorem weightDistribution_liftedHammingCode_two_four_two (K : Type*) [Field K] [Finite K]
    [DecidableEq K] [Algebra (ZMod 2) K] (hdimK : Module.finrank (ZMod 2) K = 2) :
    ∃ _ : Fintype (Projectivization (ZMod 2) (Fin 4 → ZMod 2)),
      let H := (liftedCode K (TauCeti.projectiveHammingCode (ZMod 2) (Fin 4 → ZMod 2)) :
        Set (Projectivization (ZMod 2) (Fin 4 → ZMod 2) → K))
      H.weightDistribution 3 = 105 ∧ H.weightDistribution 4 = 315 ∧
        H.weightDistribution 5 = 2394 ∧ H.weightDistribution 6 = 15750 ∧
        H.weightDistribution 7 = 54855 ∧ H.weightDistribution 8 = 160695 ∧
        H.weightDistribution 9 = 391020 ∧ H.weightDistribution 10 = 688212 ∧
        H.weightDistribution 11 = 949095 ∧ H.weightDistribution 12 = 937965 ∧
        H.weightDistribution 13 = 659610 ∧ H.weightDistribution 14 = 277830 ∧
        H.weightDistribution 15 = 56457 :=
  ⟨instFintypeProjZModTwoFour, weightDistribution_liftedHamming_aux K hdimK⟩

/-! ### 3. Support-block classifications and exact counts for $\mathcal{H}_{(2,4)}(2 \mid 2^2)$ -/

lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x

lemma rep_mk_zmod_two (v : Fin 4 → ZMod 2) (hv : v ≠ 0) :
    (Projectivization.mk (ZMod 2) v hv).rep = v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 2) v hv
  have ha1 : a = 1 := Subsingleton.elim a 1
  simpa [ha1] using ha.symm

lemma rep_injective_zmod_two :
    Function.Injective (fun p : Projectivization (ZMod 2) (Fin 4 → ZMod 2) ↦ p.rep) :=
  fun p q h ↦ by rw [← p.mk_rep, ← q.mk_rep]; simp [h]

/-- Affine space `PG(3, \mathbb{F}_2) \setminus a^\perp` associated with nonzero
`a : Fin 4 → ZMod 2`. -/
noncomputable def aff (a : Fin 4 → ZMod 2) :
    Finset (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) :=
  Finset.univ.filter fun p ↦ a ⬝ᵥ p.rep ≠ 0

lemma mem_aff {a : Fin 4 → ZMod 2} {p : Projectivization (ZMod 2) (Fin 4 → ZMod 2)} :
    p ∈ aff a ↔ a ⬝ᵥ p.rep ≠ 0 := by
  simp [aff]

private lemma card_filter_rep (Q : (Fin 4 → ZMod 2) → Prop) [DecidablePred Q]
    [DecidablePred fun p : P24 ↦ Q p.rep] :
    #(Finset.univ.filter fun p : P24 ↦ Q p.rep) =
      #(Finset.univ.filter fun v : Fin 4 → ZMod 2 ↦ v ≠ 0 ∧ Q v) := by
  refine Finset.card_bij (fun p _ ↦ p.rep) ?_ (fun _ _ _ _ h ↦ rep_injective_zmod_two h) ?_
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨p.rep_ne_zero, hp⟩
  · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨Projectivization.mk (ZMod 2) v hv.1, ?_, rep_mk_zmod_two v hv.1⟩
    simp [rep_mk_zmod_two, hv.2]

private lemma sum_filter_rep (Q : (Fin 4 → ZMod 2) → Prop) [DecidablePred Q]
    [DecidablePred fun p : P24 ↦ Q p.rep] :
    ∑ p ∈ Finset.univ.filter (fun p : P24 ↦ Q p.rep), p.rep =
      ∑ v ∈ Finset.univ.filter (fun v : Fin 4 → ZMod 2 ↦ v ≠ 0 ∧ Q v), v := by
  refine Finset.sum_bij (fun p _ ↦ p.rep) ?_ (fun _ _ _ _ h ↦ rep_injective_zmod_two h) ?_
    fun _ _ ↦ rfl
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨p.rep_ne_zero, hp⟩
  · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨Projectivization.mk (ZMod 2) v hv.1, ?_, rep_mk_zmod_two v hv.1⟩
    simp [rep_mk_zmod_two, hv.2]

lemma card_aff {a : Fin 4 → ZMod 2} (ha : a ≠ 0) : #(aff a) = 8 := by
  rw [aff, card_filter_rep (fun v ↦ a ⬝ᵥ v ≠ 0)]
  exact (by decide : ∀ b : Fin 4 → ZMod 2, b ≠ 0 →
    #(Finset.univ.filter fun v : Fin 4 → ZMod 2 ↦ v ≠ 0 ∧ b ⬝ᵥ v ≠ 0) = 8) a ha

lemma card_compl_aff {a : Fin 4 → ZMod 2} (ha : a ≠ 0) : #((aff a)ᶜ) = 7 := by
  have h1 := Finset.card_compl (aff a)
  rw [card_projectivization_zmod_two_four, card_aff ha] at h1
  exact h1

lemma sum_aff_rep {a : Fin 4 → ZMod 2} (ha : a ≠ 0) : ∑ p ∈ aff a, p.rep = 0 := by
  rw [aff, sum_filter_rep (fun v ↦ a ⬝ᵥ v ≠ 0)]
  exact (by decide : ∀ b : Fin 4 → ZMod 2, b ≠ 0 →
    ∑ v ∈ Finset.univ.filter (fun v : Fin 4 → ZMod 2 ↦ v ≠ 0 ∧ b ⬝ᵥ v ≠ 0), v = 0) a ha

lemma card_inter_compl_aff {a b : Fin 4 → ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    #((aff a)ᶜ ∩ (aff b)ᶜ) = 3 := by
  have h : (aff a)ᶜ ∩ (aff b)ᶜ = Finset.univ.filter fun p ↦ a ⬝ᵥ p.rep = 0 ∧ b ⬝ᵥ p.rep = 0 :=
    by ext p; simp [mem_aff]
  rw [h, card_filter_rep (fun v ↦ a ⬝ᵥ v = 0 ∧ b ⬝ᵥ v = 0)]
  exact (by decide : ∀ a' b' : Fin 4 → ZMod 2, a' ≠ 0 → b' ≠ 0 → a' ≠ b' →
    #(Finset.univ.filter fun v : Fin 4 → ZMod 2 ↦
      v ≠ 0 ∧ (a' ⬝ᵥ v = 0 ∧ b' ⬝ᵥ v = 0)) = 3) a b ha hb hab

lemma card_inter_aff {a b : Fin 4 → ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    #(aff a ∩ aff b) = 4 := by
  have h : aff a ∩ aff b = Finset.univ.filter fun p ↦ a ⬝ᵥ p.rep ≠ 0 ∧ b ⬝ᵥ p.rep ≠ 0 := by
    ext p; simp [mem_aff]
  rw [h, card_filter_rep (fun v ↦ a ⬝ᵥ v ≠ 0 ∧ b ⬝ᵥ v ≠ 0)]
  exact (by decide : ∀ a' b' : Fin 4 → ZMod 2, a' ≠ 0 → b' ≠ 0 → a' ≠ b' →
    #(Finset.univ.filter fun v : Fin 4 → ZMod 2 ↦
      v ≠ 0 ∧ (a' ⬝ᵥ v ≠ 0 ∧ b' ⬝ᵥ v ≠ 0)) = 4) a b ha hb hab

/-- Predicate stating that the representatives of points in `S` sum to zero in `Fin 4 → ZMod 2`. -/
def isZeroSum (S : Finset P24) : Prop := ∑ p ∈ S, p.rep = 0

lemma isZeroSum_def (S : Finset P24) : isZeroSum S = (∑ p ∈ S, p.rep = 0) := by
  unfold isZeroSum; rfl

private noncomputable def suppInd (S : Finset P24) : P24 → ZMod 2 := fun p ↦ if p ∈ S then 1 else 0

private lemma hammingSupport_suppInd (S : Finset P24) : Function.hammingSupport (suppInd S) = S :=
  by ext p; simp [suppInd]

private lemma suppInd_hammingSupport (c : P24 → ZMod 2) :
    suppInd (Function.hammingSupport c) = c := by
  ext p; rcases zmod_two_eq_zero_or_one (c p) with h | h <;> simp [suppInd, h]

private lemma suppInd_mem_hamming_iff (S : Finset P24) : suppInd S ∈ binHam4 ↔ isZeroSum S := by
  rw [TauCeti.mem_projectiveHammingCode_iff, isZeroSum]
  have hsum : ∑ p : P24, suppInd S p • p.rep = ∑ p ∈ S, p.rep := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_congr rfl fun p hp ↦ by simp [suppInd, hp]
    · intro p _ hp; simp [suppInd, hp]
  rw [hsum]

private lemma mem_hamming_iff_isZeroSum {c : P24 → ZMod 2} :
    c ∈ binHam4 ↔ isZeroSum (Function.hammingSupport c) := by
  rw [← suppInd_mem_hamming_iff, suppInd_hammingSupport]

lemma isZeroSum_empty : isZeroSum ∅ := by simp [isZeroSum]

lemma isZeroSum_symmDiff {S₁ S₂ : Finset P24}
    (h₁ : isZeroSum S₁) (h₂ : isZeroSum S₂) : isZeroSum (symmDiff S₁ S₂) := by
  have hadd : suppInd (symmDiff S₁ S₂) = suppInd S₁ + suppInd S₂ := by
    ext p; simp only [Pi.add_apply, suppInd, Finset.mem_symmDiff]
    by_cases h1 : p ∈ S₁ <;> by_cases h2 : p ∈ S₂ <;> simp only [h1, h2, true_and,
      not_true_eq_false, false_and, or_false, false_or, ite_true, ite_false] <;> decide
  rw [← suppInd_mem_hamming_iff, hadd]
  exact binHam4.add_mem ((suppInd_mem_hamming_iff S₁).mpr h₁) ((suppInd_mem_hamming_iff S₂).mpr h₂)

lemma three_le_card_of_isZeroSum_ne_empty {S : Finset P24}
    (hS : isZeroSum S) (hne : S.Nonempty) : 3 ≤ #S := by
  have hmem := (suppInd_mem_hamming_iff S).mpr hS
  have hne0 : suppInd S ≠ 0 := fun h0 ↦ by
    have h := hammingSupport_suppInd S
    rw [h0, Function.hammingSupport_zero] at h
    exact hne.ne_empty h.symm
  have h3 := TauCeti.three_le_hammingNorm_of_mem_projectiveHammingCode hmem hne0
  rwa [← Function.card_hammingSupport, hammingSupport_suppInd] at h3

private lemma mem_supportBlocks_binaryHamming_iff {k : ℕ} {S : Finset P24} :
    S ∈ (binHam4 : Set (P24 → ZMod 2)).supportBlocks k ↔ #S = k ∧ isZeroSum S := by
  rw [Set.mem_supportBlocks]
  refine and_congr_right fun _ ↦ ⟨?_, fun hS ↦
    ⟨suppInd S, (suppInd_mem_hamming_iff S).mpr hS, hammingSupport_suppInd S⟩⟩
  rintro ⟨c, hc, rfl⟩
  exact mem_hamming_iff_isZeroSum.mp hc

lemma mem_supportBlocks_liftedHamming_iff (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod 2) K] (hdimK : Module.finrank (ZMod 2) K = 2) {k : ℕ} {S : Finset P24} :
    S ∈ (liftedCode K binHam4 : Set (P24 → K)).supportBlocks k ↔
      #S = k ∧ ∃ S₁ S₂ : Finset P24, isZeroSum S₁ ∧ isZeroSum S₂ ∧ S₁ ∪ S₂ = S := by
  have : Module.Finite (ZMod 2) K := Module.Finite.of_finite
  let b : Module.Basis (Fin 2) (ZMod 2) K := (Module.finBasis (ZMod 2) K).reindex (finCongr hdimK)
  rw [Set.mem_supportBlocks]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, hc, rfl⟩ := (mem_liftedCode_iff_basis b).mp hx
    refine ⟨Function.hammingSupport (c 0), Function.hammingSupport (c 1),
      mem_hamming_iff_isZeroSum.mp (hc 0), mem_hamming_iff_isZeroSum.mp (hc 1), ?_⟩
    rw [hammingSupport_sum_basis_smul_embedWord]
    ext p; simp [Fin.exists_fin_two]
  · rintro ⟨S₁, S₂, h1, h2, rfl⟩
    let c : Fin 2 → P24 → ZMod 2 := ![suppInd S₁, suppInd S₂]
    refine ⟨∑ i, b i • embedWord (ZMod 2) K (c i),
      (mem_liftedCode_iff_basis b).mpr ⟨c, fun i ↦ ?_, rfl⟩, ?_⟩
    · fin_cases i
      · exact (suppInd_mem_hamming_iff S₁).mpr h1
      · exact (suppInd_mem_hamming_iff S₂).mpr h2
    · rw [hammingSupport_sum_basis_smul_embedWord]
      ext p; simp [c, Fin.exists_fin_two, suppInd]

lemma supportBlocks_liftedHamming_three_eq (K : Type*) [Field K]
    [Algebra (ZMod 2) K] :
    (liftedCode K binHam4 : Set (P24 → K)).supportBlocks 3 =
      (binHam4 : Set (P24 → ZMod 2)).supportBlocks 3 := by
  have hd : (binHam4 : Set (P24 → ZMod 2)).hammingMinDist = 3 := binaryHamming_params.2.2
  simpa [hd] using supportBlocks_liftedCode_minDist K binHam4

lemma supportBlocks_liftedHamming_four_eq (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod 2) K] (hdimK : Module.finrank (ZMod 2) K = 2) :
    (liftedCode K binHam4 : Set (P24 → K)).supportBlocks 4 =
      (binHam4 : Set (P24 → ZMod 2)).supportBlocks 4 := by
  ext S
  rw [mem_supportBlocks_liftedHamming_iff K hdimK, mem_supportBlocks_binaryHamming_iff]
  refine and_congr_right fun hS ↦ ⟨?_, fun h ↦ ⟨S, ∅, h, isZeroSum_empty, Finset.union_empty S⟩⟩
  rintro ⟨S₁, S₂, h1, h2, rfl⟩
  by_cases h1e : S₁ = ∅
  · subst h1e; simpa using h2
  by_cases h2e : S₂ = ∅
  · subst h2e; simpa using h1
  have h1c := three_le_card_of_isZeroSum_ne_empty h1 (Finset.nonempty_iff_ne_empty.mpr h1e)
  have h2c := three_le_card_of_isZeroSum_ne_empty h2 (Finset.nonempty_iff_ne_empty.mpr h2e)
  have h1le : #S₁ ≤ 4 := (Finset.card_le_card Finset.subset_union_left).trans_eq hS
  have h2le : #S₂ ≤ 4 := (Finset.card_le_card Finset.subset_union_right).trans_eq hS
  by_cases h14 : #S₁ = 4
  · have hsub : S₁ ∪ S₂ = S₁ := (Finset.eq_of_subset_of_card_le Finset.subset_union_left
      (by omega)).symm
    rwa [hsub]
  by_cases h24 : #S₂ = 4
  · have hsub : S₁ ∪ S₂ = S₂ := (Finset.eq_of_subset_of_card_le Finset.subset_union_right
      (by omega)).symm
    rwa [hsub]
  have hu := Finset.card_union_add_card_inter S₁ S₂
  have hd := Finset.card_symmDiff_add_two_mul_card_inter S₁ S₂
  have hsd3 := three_le_card_of_isZeroSum_ne_empty (isZeroSum_symmDiff h1 h2)
    (Finset.card_pos.mp (by omega))
  omega

private noncomputable def pairUnionFive : Finset (Finset P24) :=
  (Finset.univ.powersetCard 5).filter fun S ↦
    ∃ S₁ ∈ (binHam4 : Set (P24 → ZMod 2)).supportBlocks 3,
    ∃ S₂ ∈ (binHam4 : Set (P24 → ZMod 2)).supportBlocks 3,
      #(S₁ ∩ S₂) = 1 ∧ S₁ ∪ S₂ = S

private lemma eq_of_isZeroSum_three_two_le_inter {A B : Finset P24}
    (hA : isZeroSum A) (hcA : #A = 3) (hB : isZeroSum B) (hcB : #B = 3) (h2 : 2 ≤ #(A ∩ B)) :
    A = B := by
  by_cases h3 : #(A ∩ B) = 3
  · exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))
  · have hle : #(A ∩ B) ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hcA
    have hd := Finset.card_symmDiff_add_two_mul_card_inter A B
    have hsd := three_le_card_of_isZeroSum_ne_empty (isZeroSum_symmDiff hA hB)
      (Finset.card_pos.mp (by omega))
    omega

private lemma weight3_subset_union_eq {S₁ S₂ T : Finset P24}
    (h1 : isZeroSum S₁) (hc1 : #S₁ = 3) (h2 : isZeroSum S₂) (hc2 : #S₂ = 3)
    (hT : isZeroSum T) (hcT : #T = 3) (hsub : T ⊆ S₁ ∪ S₂) : T = S₁ ∨ T = S₂ := by
  have hTu : T = (T ∩ S₁) ∪ (T ∩ S₂) := by
    ext p; simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun hp ↦ by
      rcases Finset.mem_union.mp (hsub hp) with h | h <;> [left; right] <;> exact ⟨hp, h⟩,
      fun h ↦ by rcases h with ⟨hp, _⟩ | ⟨hp, _⟩ <;> exact hp⟩
  have hcle := Finset.card_union_le (T ∩ S₁) (T ∩ S₂)
  rw [← hTu, hcT] at hcle
  rcases (by omega : 2 ≤ #(T ∩ S₁) ∨ 2 ≤ #(T ∩ S₂)) with h | h
  · left; exact eq_of_isZeroSum_three_two_le_inter hT hcT h1 hc1 h
  · right; exact eq_of_isZeroSum_three_two_le_inter hT hcT h2 hc2 h

private lemma supportBlocks_liftedHamming_five_decomp (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod 2) K] (hdimK : Module.finrank (ZMod 2) K = 2) :
    (liftedCode K binHam4 : Set (P24 → K)).supportBlocks 5 =
      (binHam4 : Set (P24 → ZMod 2)).supportBlocks 5 ∪ pairUnionFive ∧
      Disjoint ((binHam4 : Set (P24 → ZMod 2)).supportBlocks 5) pairUnionFive := by
  refine ⟨?_, ?_⟩
  · ext S
    rw [Finset.mem_union, mem_supportBlocks_liftedHamming_iff K hdimK,
      mem_supportBlocks_binaryHamming_iff]
    simp only [pairUnionFive, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, mem_supportBlocks_binaryHamming_iff]
    constructor
    · rintro ⟨hS, S₁, S₂, h1, h2, rfl⟩
      by_cases h1e : S₁ = ∅
      · left; subst h1e; exact ⟨hS, by simpa using h2⟩
      by_cases h2e : S₂ = ∅
      · left; subst h2e; exact ⟨hS, by simpa using h1⟩
      have h1c := three_le_card_of_isZeroSum_ne_empty h1 (Finset.nonempty_iff_ne_empty.mpr h1e)
      have h2c := three_le_card_of_isZeroSum_ne_empty h2 (Finset.nonempty_iff_ne_empty.mpr h2e)
      have h1le : #S₁ ≤ 5 := (Finset.card_le_card Finset.subset_union_left).trans_eq hS
      have h2le : #S₂ ≤ 5 := (Finset.card_le_card Finset.subset_union_right).trans_eq hS
      by_cases h15 : #S₁ = 5
      · left; have hsub : S₁ ∪ S₂ = S₁ := (Finset.eq_of_subset_of_card_le Finset.subset_union_left
          (by omega)).symm
        exact ⟨hS, by rwa [hsub]⟩
      by_cases h25 : #S₂ = 5
      · left; have hsub : S₁ ∪ S₂ = S₂ := (Finset.eq_of_subset_of_card_le Finset.subset_union_right
          (by omega)).symm
        exact ⟨hS, by rwa [hsub]⟩
      have hu := Finset.card_union_add_card_inter S₁ S₂
      have hd := Finset.card_symmDiff_add_two_mul_card_inter S₁ S₂
      rcases (by omega : #S₁ = 3 ∨ #S₁ = 4) with h1' | h1' <;>
        rcases (by omega : #S₂ = 3 ∨ #S₂ = 4) with h2' | h2'
      · right; exact ⟨hS, S₁, ⟨h1', h1⟩, S₂, ⟨h2', h2⟩, by omega, rfl⟩
      · right
        have hun : S₁ ∪ symmDiff S₁ S₂ = S₁ ∪ S₂ := by ext x; simp
        have hint : #(S₁ ∩ symmDiff S₁ S₂) = 1 := by
          have := Finset.card_union_add_card_inter S₁ (symmDiff S₁ S₂)
          rw [hun, hS, h1'] at this; omega
        exact ⟨hS, S₁, ⟨h1', h1⟩, symmDiff S₁ S₂, ⟨by omega, isZeroSum_symmDiff h1 h2⟩, hint, hun⟩
      · right
        have hun : S₂ ∪ symmDiff S₁ S₂ = S₁ ∪ S₂ := by ext x; simp
        have hint : #(S₂ ∩ symmDiff S₁ S₂) = 1 := by
          have := Finset.card_union_add_card_inter S₂ (symmDiff S₁ S₂)
          rw [hun, hS, h2'] at this; omega
        exact ⟨hS, S₂, ⟨h2', h2⟩, symmDiff S₁ S₂, ⟨by omega, isZeroSum_symmDiff h1 h2⟩, hint, hun⟩
      · exfalso
        have hsd3 := three_le_card_of_isZeroSum_ne_empty (isZeroSum_symmDiff h1 h2)
          (Finset.card_pos.mp (by omega))
        omega
    · rintro (⟨hS, h0⟩ | ⟨hS, S₁, ⟨_, h1⟩, S₂, ⟨_, h2⟩, _, rfl⟩)
      · exact ⟨hS, S, ∅, h0, isZeroSum_empty, Finset.union_empty S⟩
      · exact ⟨hS, S₁, S₂, h1, h2, rfl⟩
  · rw [Finset.disjoint_left]
    intro S h5 hU
    rw [mem_supportBlocks_binaryHamming_iff] at h5
    simp only [pairUnionFive, Finset.mem_filter, Finset.mem_powersetCard] at hU
    obtain ⟨⟨-, _⟩, S₁, hS1, S₂, -, _, rfl⟩ := hU
    obtain ⟨h1c, h1⟩ := mem_supportBlocks_binaryHamming_iff.mp hS1
    have hsd : symmDiff (S₁ ∪ S₂) S₁ = (S₁ ∪ S₂) \ S₁ := by
      ext x; simp [Finset.mem_symmDiff]; tauto
    have hcard : #((S₁ ∪ S₂) \ S₁) = 2 := by
      rw [Finset.card_sdiff_of_subset Finset.subset_union_left, h5.1, h1c]
    have h3 := three_le_card_of_isZeroSum_ne_empty (isZeroSum_symmDiff h5.2 h1)
      (Finset.card_pos.mp (by rw [hsd, hcard]; decide))
    rw [hsd, hcard] at h3; omega

private lemma card_pairUnionFive : #pairUnionFive = 315 := by
  set B3 := (binHam4 : Set (P24 → ZMod 2)).supportBlocks 3
  set Tord := (B3 ×ˢ B3).filter fun q ↦ #(q.1 ∩ q.2) = 1
  have hB3_des := binaryHamming_designs_aux.1
  have hpdeg : ∀ p : P24, #(B3.filter (p ∈ ·)) = 7 := fun p ↦ by
    have h := hB3_des.card_filter_mem_mul_eq (by decide) p
    change #(B3.filter (p ∈ ·)) * (3 - 1).choose (2 - 1) = 1 * (15 - 1).choose (2 - 1) at h
    rw [show (3 - 1 : ℕ).choose (2 - 1) = 2 by decide,
      show (15 - 1 : ℕ).choose (2 - 1) = 14 by decide] at h
    omega
  have hTord_eq : Tord = Finset.univ.biUnion (fun p : P24 ↦
      ((B3.filter (p ∈ ·)) ×ˢ (B3.filter (p ∈ ·))).filter fun q ↦ q.1 ≠ q.2) := by
    ext ⟨S₁, S₂⟩
    simp only [Tord, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, hint⟩
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hint
      have hp12 : p ∈ S₁ ∩ S₂ := by rw [hp]; simp
      rw [Finset.mem_inter] at hp12
      refine ⟨p, ⟨⟨⟨h1, hp12.1⟩, ⟨h2, hp12.2⟩⟩, fun heq ↦ ?_⟩⟩
      subst heq; rw [Finset.inter_self, (mem_supportBlocks_binaryHamming_iff.mp h1).1] at hint
      omega
    · rintro ⟨p, ⟨⟨h1, hp1⟩, ⟨h2, hp2⟩⟩, hne⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      obtain ⟨hc1, hz1⟩ := mem_supportBlocks_binaryHamming_iff.mp h1
      obtain ⟨hc2, hz2⟩ := mem_supportBlocks_binaryHamming_iff.mp h2
      have hpos : 0 < #(S₁ ∩ S₂) := Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr ⟨hp1, hp2⟩⟩
      by_contra hne1
      exact hne (eq_of_isZeroSum_three_two_le_inter hz1 hc1 hz2 hc2 (by omega))
  have hdisj : ((Finset.univ : Finset P24) : Set P24).PairwiseDisjoint
      (fun p ↦ ((B3.filter (p ∈ ·)) ×ˢ (B3.filter (p ∈ ·))).filter fun q ↦ q.1 ≠ q.2) := by
    intro p₁ _ p₂ _ hpne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨S₁, S₂⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
    have hsub : {p₁, p₂} ⊆ S₁ ∩ S₂ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨h1.1.1.2, h1.1.2.2⟩
      · exact Finset.mem_inter.mpr ⟨h2.1.1.2, h2.1.2.2⟩
    have h2le : 2 ≤ #(S₁ ∩ S₂) := by
      simpa [Finset.card_pair hpne] using Finset.card_le_card hsub
    obtain ⟨hc1, hz1⟩ := mem_supportBlocks_binaryHamming_iff.mp h1.1.1.1
    obtain ⟨hc2, hz2⟩ := mem_supportBlocks_binaryHamming_iff.mp h1.1.2.1
    exact h1.2 (eq_of_isZeroSum_three_two_le_inter hz1 hc1 hz2 hc2 h2le)
  have hcard_fp : ∀ p : P24,
      #(((B3.filter (p ∈ ·)) ×ˢ (B3.filter (p ∈ ·))).filter fun q ↦ q.1 ≠ q.2) = 42 := by
    intro p
    set A := B3.filter (p ∈ ·)
    have hsplit : ((A ×ˢ A).filter fun q ↦ q.1 ≠ q.2) ∪
        ((A ×ˢ A).filter fun q ↦ q.1 = q.2) = A ×ˢ A := by
      ext q; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj_q : Disjoint ((A ×ˢ A).filter fun q ↦ q.1 ≠ q.2)
        ((A ×ˢ A).filter fun q ↦ q.1 = q.2) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact h1.2 h2.2
    have hdiag : ((A ×ˢ A).filter fun q ↦ q.1 = q.2) = A.image (fun x ↦ (x, x)) := by
      ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.ext_iff]
      exact ⟨fun ⟨⟨hx, _⟩, hxy⟩ ↦ ⟨x, hx, rfl, hxy⟩,
        fun ⟨z, hz, hzx, hzy⟩ ↦ ⟨⟨hzx ▸ hz, hzy ▸ hz⟩, hzx.symm.trans hzy⟩⟩
    have hcard_diag : #((A ×ˢ A).filter fun q ↦ q.1 = q.2) = 7 := by
      rw [hdiag, Finset.card_image_of_injective _ (fun x y h ↦ (Prod.ext_iff.mp h).1), hpdeg p]
    have htot := Finset.card_union_of_disjoint hdisj_q
    rw [hsplit, Finset.card_product, hpdeg p, hcard_diag] at htot
    omega
  have hTord_card : #Tord = 630 := by
    rw [hTord_eq, Finset.card_biUnion hdisj]
    simp [hcard_fp, card_projectivization_zmod_two_four]
  have hmap : ∀ q ∈ Tord, q.1 ∪ q.2 ∈ pairUnionFive := by
    rintro ⟨S₁, S₂⟩ hq
    simp only [Tord, Finset.mem_filter, Finset.mem_product] at hq
    have hc1 := (mem_supportBlocks_binaryHamming_iff.mp hq.1.1).1
    have hc2 := (mem_supportBlocks_binaryHamming_iff.mp hq.1.2).1
    have hu := Finset.card_union_add_card_inter S₁ S₂
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by dsimp; omega⟩,
        S₁, hq.1.1, S₂, hq.1.2, hq.2, rfl⟩
  have hfib : ∀ S ∈ pairUnionFive, #(Tord.filter fun q ↦ q.1 ∪ q.2 = S) = 2 := by
    intro S hS
    simp only [pairUnionFive, Finset.mem_filter, Finset.mem_powersetCard] at hS
    obtain ⟨⟨-, _⟩, S₁, hB1, S₂, hB2, hint, rfl⟩ := hS
    obtain ⟨hc1, hz1⟩ := mem_supportBlocks_binaryHamming_iff.mp hB1
    obtain ⟨hc2, hz2⟩ := mem_supportBlocks_binaryHamming_iff.mp hB2
    have hne : S₁ ≠ S₂ := fun heq ↦ by rw [heq, Finset.inter_self, hc2] at hint; omega
    have heq_set : Tord.filter (fun q ↦ q.1 ∪ q.2 = S₁ ∪ S₂) = {(S₁, S₂), (S₂, S₁)} := by
      ext ⟨T₁, T₂⟩
      simp only [Finset.mem_filter, Tord, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton, Prod.ext_iff]
      constructor
      · rintro ⟨⟨⟨hT1, hT2⟩, hTint⟩, hTun⟩
        obtain ⟨hcT1, hzT1⟩ := mem_supportBlocks_binaryHamming_iff.mp hT1
        obtain ⟨hcT2, hzT2⟩ := mem_supportBlocks_binaryHamming_iff.mp hT2
        have hTne : T₁ ≠ T₂ := fun heq ↦ by rw [heq, Finset.inter_self, hcT2] at hTint; omega
        rcases weight3_subset_union_eq hz1 hc1 hz2 hc2 hzT1 hcT1
            (hTun ▸ Finset.subset_union_left) with rfl | rfl <;>
        rcases weight3_subset_union_eq hz1 hc1 hz2 hc2 hzT2 hcT2
            (hTun ▸ Finset.subset_union_right) with hT2' | hT2'
        · exact absurd hT2'.symm hTne
        · left; exact ⟨rfl, hT2'⟩
        · right; exact ⟨rfl, hT2'⟩
        · exact absurd hT2'.symm hTne
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨hB1, hB2⟩, hint⟩, rfl⟩
        · exact ⟨⟨⟨hB2, hB1⟩, by rwa [Finset.inter_comm]⟩, Finset.union_comm _ _⟩
    rw [heq_set, Finset.card_pair (fun h ↦ hne (Prod.ext_iff.mp h).1)]
  have hsum := Finset.card_eq_sum_card_fiberwise hmap
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hTord_card] at hsum
  omega

lemma card_supportBlocks_liftedHamming_five (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod 2) K] (hdimK : Module.finrank (ZMod 2) K = 2) :
    #((liftedCode K binHam4 : Set (P24 → K)).supportBlocks 5) = 483 := by
  obtain ⟨heq, hdisj⟩ := supportBlocks_liftedHamming_five_decomp K hdimK
  rw [heq, Finset.card_union_of_disjoint hdisj,
    card_supportBlocks_eq_weightDistribution_zmod_two _ (by decide),
    weightDistribution_binaryHamming_aux.2.2.1, card_pairUnionFive]

/-- Linear evaluation map `(S → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2)` summing `f p • p.1.rep`. -/
noncomputable def sumLin (S : Finset P24) :
    (S → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun f := ∑ p : S, f p • p.1.rep
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a f := by simp [Finset.smul_sum, smul_smul]

/-- Support subset of `S` associated with an indicator vector `f : S → ZMod 2`. -/
noncomputable def suppSub (S : Finset P24) (f : S → ZMod 2) : Finset P24 :=
  (Finset.univ.filter fun p : S ↦ f p ≠ 0).map ⟨Subtype.val, Subtype.val_injective⟩

lemma suppSub_subset (S : Finset P24) (f : S → ZMod 2) : suppSub S f ⊆ S := by
  intro q hq; rw [suppSub, Finset.mem_map] at hq; obtain ⟨p, _, rfl⟩ := hq; exact p.2

lemma mem_suppSub {S : Finset P24} {f : S → ZMod 2} {p : S} :
    p.1 ∈ suppSub S f ↔ f p ≠ 0 := by
  simp [suppSub]

lemma sum_rep_suppSub {S : Finset P24} (f : S → ZMod 2) :
    ∑ q ∈ suppSub S f, q.rep = sumLin S f := by
  rw [suppSub, Finset.sum_map, Finset.sum_filter]
  change (∑ x : S, if f x ≠ 0 then x.1.rep else 0) = ∑ p : S, f p • p.1.rep
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases zmod_two_eq_zero_or_one (f p) with h | h <;> simp [h]

lemma isZeroSum_suppSub {S : Finset P24} {f : S → ZMod 2}
    (hf : f ∈ LinearMap.ker (sumLin S)) : isZeroSum (suppSub S f) := by
  rw [isZeroSum, sum_rep_suppSub]; exact LinearMap.mem_ker.mp hf

lemma linearMap_eq_dotProduct (g : (Fin 4 → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (v : Fin 4 → ZMod 2) : g v = (fun i ↦ g (Pi.single i 1)) ⬝ᵥ v := by
  have hv : v = ∑ i : Fin 4, v i • Pi.single i (1 : ZMod 2) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp [dotProduct, map_smul, smul_eq_mul, mul_comm]

lemma dotProduct_sum_eq_zero_of_isZeroSum {T : Finset P24} (hT : isZeroSum T)
    (a : Fin 4 → ZMod 2) : ∑ p ∈ T, a ⬝ᵥ p.rep = 0 := by
  simp only [dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hsum : ∑ p ∈ T, p.rep i = 0 := by
    have := congrFun hT i; simpa [isZeroSum] using this
  rw [← Finset.mul_sum, hsum, mul_zero]

lemma exists_isZeroSum_mem_of_no_coloop {S : Finset P24} {p₀ : P24} (hp₀ : p₀ ∈ S)
    (hnc : ¬ ∃ a : Fin 4 → ZMod 2, a ≠ 0 ∧ #(S ∩ aff a) = 1) :
    ∃ T ⊆ S, isZeroSum T ∧ p₀ ∈ T := by
  by_contra hno
  set L := sumLin S
  set π : (S → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj ⟨p₀, hp₀⟩
  have hker : LinearMap.ker L ≤ LinearMap.ker π := fun f hf ↦ by
    rw [LinearMap.mem_ker] at hf ⊢
    by_contra hnz
    exact hno ⟨suppSub S f, suppSub_subset S f, isZeroSum_suppSub hf, mem_suppSub.mpr hnz⟩
  obtain ⟨Q, hQ⟩ := (LinearMap.range L).exists_isCompl
  let proj : (Fin 4 → ZMod 2) →ₗ[ZMod 2] LinearMap.range L :=
    LinearMap.linearProjOfIsCompl Q (LinearMap.range L).subtype Subtype.val_injective
      (by simpa using hQ)
  let g₀ : ((S → ZMod 2) ⧸ LinearMap.ker L) →ₗ[ZMod 2] ZMod 2 :=
    Submodule.liftQ (LinearMap.ker L) π hker
  let g : (Fin 4 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    g₀ ∘ₗ (L.quotKerEquivRange).symm.toLinearMap ∘ₗ proj
  let a : Fin 4 → ZMod 2 := fun i ↦ g (Pi.single i 1)
  have hdot : ∀ p : S, a ⬝ᵥ p.1.rep = if p = ⟨p₀, hp₀⟩ then 1 else 0 := fun p ↦ by
    rw [← linearMap_eq_dotProduct]
    have hL : L (Pi.single p (1 : ZMod 2)) = p.1.rep := by
      change ∑ p₁ : S, (Pi.single p (1 : ZMod 2) : S → ZMod 2) p₁ • p₁.1.rep = p.1.rep
      rw [Finset.sum_eq_single p (fun p₁ _ hne ↦ by simp [hne])
        (fun hmem ↦ absurd (Finset.mem_univ p) hmem), Pi.single_eq_same, one_smul]
    rw [← hL]
    dsimp [g]
    have hproj : proj (L (Pi.single p (1 : ZMod 2))) =
        ⟨L (Pi.single p (1 : ZMod 2)), LinearMap.mem_range_self L _⟩ :=
      LinearMap.linearProjOfIsCompl_apply_left Q (LinearMap.range L).subtype
        Subtype.val_injective (by simpa using hQ)
        ⟨L (Pi.single p (1 : ZMod 2)), LinearMap.mem_range_self L _⟩
    rw [hproj]
    have hq : (L.quotKerEquivRange).symm
        ⟨L (Pi.single p (1 : ZMod 2)), LinearMap.mem_range_self L _⟩ =
        Submodule.Quotient.mk (Pi.single p (1 : ZMod 2)) :=
      (L.quotKerEquivRange).symm_apply_apply (Submodule.Quotient.mk (Pi.single p (1 : ZMod 2)))
    rw [hq, Submodule.liftQ_apply]
    by_cases hp : p = ⟨p₀, hp₀⟩
    · subst hp; simp [π]
    · simp [π, hp, eq_comm]
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 := hdot ⟨p₀, hp₀⟩
    simp [h0] at h1
  have hS_inter : S ∩ aff a = {p₀} := by
    ext q
    simp only [Finset.mem_inter, mem_aff, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hqa⟩
      have hq' := hdot ⟨q, hq⟩
      by_cases hqp : q = p₀
      · exact hqp
      · have hne : (⟨q, hq⟩ : S) ≠ ⟨p₀, hp₀⟩ := fun h ↦ hqp (congrArg Subtype.val h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hq'
        exact absurd hq' hqa
    · intro hqp; subst hqp
      have h1 := hdot ⟨q, hp₀⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1
      exact ⟨hp₀, by rw [h1]; decide⟩
  exact hnc ⟨a, ha0, by rw [hS_inter, Finset.card_singleton]⟩

lemma card_inter_aff_cases {T : Finset P24} {a : Fin 4 → ZMod 2} (ha : a ≠ 0)
    (hT : isZeroSum T) (hsub : T ⊆ aff a) : #T = 0 ∨ #T = 4 ∨ #T = 8 := by
  have hsum := dotProduct_sum_eq_zero_of_isZeroSum hT a
  have h1 : ∑ p ∈ T, a ⬝ᵥ p.rep = (#T : ZMod 2) := by
    calc ∑ p ∈ T, a ⬝ᵥ p.rep
        = ∑ _p ∈ T, (1 : ZMod 2) := Finset.sum_congr rfl fun p hp ↦ by
            have ha1 := mem_aff.mp (hsub hp)
            rcases zmod_two_eq_zero_or_one (a ⬝ᵥ p.rep) with h | h
            · exact absurd h ha1
            · exact h
      _ = (#T : ZMod 2) := by simp
  rw [h1] at hsum
  have hdvd : 2 ∣ #T := (ZMod.natCast_eq_zero_iff #T 2).mp hsum
  have hle : #T ≤ 8 := (Finset.card_le_card hsub).trans_eq (card_aff ha)
  by_cases h0 : #T = 0
  · left; exact h0
  have h3 := three_le_card_of_isZeroSum_ne_empty hT (Finset.card_pos.mp (Nat.pos_of_ne_zero h0))
  have hne6 : #T ≠ 6 := fun h6 ↦ by
    have hdiff : symmDiff (aff a) T = aff a \ T := by
      ext p; simp only [Finset.mem_symmDiff, Finset.mem_sdiff]; exact ⟨fun h ↦ h.elim id
        fun h' ↦ absurd (hsub h'.1) h'.2, fun h ↦ Or.inl h⟩
    have hzd : isZeroSum (aff a \ T) := hdiff ▸ isZeroSum_symmDiff (sum_aff_rep ha) hT
    have hcd : #(aff a \ T) = 2 := by
      rw [Finset.card_sdiff_of_subset hsub, card_aff ha, h6]
    have h3' := three_le_card_of_isZeroSum_ne_empty hzd
      (Finset.card_pos.mp (by rw [hcd]; decide))
    omega
  omega

lemma mem_supportBlocks_liftedHamming_ge_six_mp (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod 2) K] (hdimK : Module.finrank (ZMod 2) K = 2) {w : ℕ}
    {S : Finset P24} (hS : S ∈ (liftedCode K binHam4 : Set (P24 → K)).supportBlocks w) :
    #S = w ∧ (¬ ∃ a : Fin 4 → ZMod 2, a ≠ 0 ∧ #(S ∩ aff a) = 1) ∧
      (w = 7 → ¬ ∃ a : Fin 4 → ZMod 2, a ≠ 0 ∧ S ⊆ aff a) := by
  obtain ⟨hcS, S₁, S₂, hz1, hz2, rfl⟩ := (mem_supportBlocks_liftedHamming_iff K hdimK).mp hS
  refine ⟨hcS, ?_, ?_⟩
  · rintro ⟨a, -, h1⟩
    obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp h1
    have hp_mem : p₀ ∈ (S₁ ∪ S₂) ∩ aff a := by rw [hp₀]; simp
    have hnot : ∀ {T : Finset P24}, isZeroSum T → T ⊆ S₁ ∪ S₂ → p₀ ∉ T :=
      fun {T} hT hsub hpT ↦ by
        have hTa : T ∩ aff a = {p₀} := by
          refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_inter.mpr
            ⟨hpT, (Finset.mem_inter.mp hp_mem).2⟩, fun q hq ↦ ?_⟩
          have hq' : q ∈ (S₁ ∪ S₂) ∩ aff a :=
            Finset.mem_inter.mpr ⟨hsub (Finset.mem_inter.mp hq).1, (Finset.mem_inter.mp hq).2⟩
          rw [hp₀, Finset.mem_singleton] at hq'; exact hq'
        have hsum := dotProduct_sum_eq_zero_of_isZeroSum hT a
        have hsplit : ∑ p ∈ T, a ⬝ᵥ p.rep = ∑ p ∈ T ∩ aff a, a ⬝ᵥ p.rep := by
          rw [← Finset.sum_subset Finset.inter_subset_left]
          intro q hq hqn
          have : q ∉ aff a := fun haq ↦ hqn (Finset.mem_inter.mpr ⟨hq, haq⟩)
          simpa [mem_aff] using this
        rw [hsplit, hTa, Finset.sum_singleton] at hsum
        exact mem_aff.mp (Finset.mem_inter.mp hp_mem).2 hsum
    have hp12 : p₀ ∈ S₁ ∪ S₂ := (Finset.mem_inter.mp hp_mem).1
    rcases Finset.mem_union.mp hp12 with h | h
    · exact hnot hz1 Finset.subset_union_left h
    · exact hnot hz2 Finset.subset_union_right h
  · rintro rfl ⟨a, ha, hsub⟩
    have hS1 : #S₁ = 0 ∨ #S₁ = 4 := by
      have := card_inter_aff_cases ha hz1 (Finset.subset_union_left.trans hsub)
      have hle : #S₁ ≤ 7 := (Finset.card_le_card Finset.subset_union_left).trans_eq hcS
      omega
    have hS2 : #S₂ = 0 ∨ #S₂ = 4 := by
      have := card_inter_aff_cases ha hz2 (Finset.subset_union_right.trans hsub)
      have hle : #S₂ ≤ 7 := (Finset.card_le_card Finset.subset_union_right).trans_eq hcS
      omega
    have hsdsub : symmDiff S₁ S₂ ⊆ aff a := fun p hp ↦ hsub <| by
      rw [Finset.mem_symmDiff] at hp; rw [Finset.mem_union]
      exact hp.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
    have hsd : #(symmDiff S₁ S₂) = 0 ∨ #(symmDiff S₁ S₂) = 4 := by
      have := card_inter_aff_cases ha (isZeroSum_symmDiff hz1 hz2) hsdsub
      have hle : #(symmDiff S₁ S₂) ≤ 7 := (Finset.card_le_card fun p hp ↦ by
        rw [Finset.mem_symmDiff] at hp; rw [Finset.mem_union]
        exact hp.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)).trans_eq hcS
      omega
    have hu := Finset.card_union_add_card_inter S₁ S₂
    have hd := Finset.card_symmDiff_add_two_mul_card_inter S₁ S₂
    omega

end Example26

end Papers.arxiv_2407_15104

end
