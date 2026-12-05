module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilson C. Bernardes, Blas M. Caraballo,
   Udayan B. Darji, Vinícius V. Fávaro, Alfred Peris, "Generalized hyperbolicity, stability and
   expansivity for operators on locally convex spaces", arXiv:2403.02843 (arXiv:2403.02843v2),
   https://arxiv.org/abs/2403.02843, DOI: https://doi.org/10.1016/j.jfa.2024.110696. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02843.WeightedShifts

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Topological Expansivity of Weighted Shifts on Köthe Sequence Spaces and Concrete Examples

This module formalizes the characterization of topological expansivity and topological positive
expansivity for bilateral weighted forward shifts on Köthe sequence spaces
$\lambda_p(A, \mathbb{Z})$ ($p \in \{0\} \cup [1, \infty)$) under standard Lean axioms, together
with the five concrete families of bilateral sequence spaces in Section 5 of Nilson C. Bernardes,
Blas M. Caraballo, Udayan B. Darji, Vinícius V. Fávaro, and Alfred Peris, *Generalized
hyperbolicity, stability and expansivity for operators on locally convex spaces*
(`arXiv:2403.02843v2`): $\ell^p(\mathbb{Z})$ and $c_0(\mathbb{Z})$, row-finite Köthe matrices
isomorphic to $\omega(\mathbb{Z})$, the space $s(\mathbb{Z})$ of rapidly decreasing sequences with
unbounded and two-parameter real power weights, and strictly positive weighted
$\ell^p(\mathbb{Z}, v)$ / $c_0(\mathbb{Z}, v)$ spaces.

## Main declarations

- **Köthe sequence space characterization**:
  `kotheBiWeightedForwardShift_positivelyExpansive_iff`,
  `kotheBiWeightedForwardShift_symm_positivelyExpansive_iff`,
  `kotheBiWeightedForwardShift_expansive_iff`,
  `kotheBiWeightedForwardShift_expansive_tfae`.
- **Constant-one Köthe matrix ($\ell^p(\mathbb{Z})$ and $c_0(\mathbb{Z})$)**:
  `fwDefined_constOne_iff_bddAbove`, `fwInvertible_constOne_iff_pos_lower_bound`,
  `constOne_biWeightedForwardShift_positivelyExpansive_iff`,
  `constOne_biWeightedForwardShift_symm_positivelyExpansive_iff`,
  `constOne_biWeightedForwardShift_expansive_iff`.
- **Row-finite Köthe matrices and $\omega(\mathbb{Z})$**:
  `rowFiniteKotheEquivOmega`, `rowFiniteKotheEquivOmega_intertwines_forwardShift`,
  `fwDefined_and_fwInvertible_of_finite_support`,
  `not_isExpansiveCLM_rowFiniteKothe_biWeightedForwardShift`,
  `finiteIntervalMatrix`, `isKotheMatrix_finiteIntervalMatrix`,
  `finite_support_finiteIntervalMatrix`,
  `not_isExpansiveCLM_omegaBiForwardShift`, `not_isExpansiveCLM_omegaBiBackwardShift`.
- **Rapidly decreasing sequences $s(\mathbb{Z})$**:
  `isKotheSeq_rapidlyDecreasing_iff_one`, `rapidlyDecreasingKotheEquivOne`,
  `rapidlyDecreasingKotheEquivOne_apply`, `rapidlyDecreasingKotheEquivOne_symm_apply`,
  `fwDefined_rapidlyDecreasing_of_poly_bound`,
  `fwInvertible_rapidlyDecreasing_of_inv_poly_bound`,
  `fwDefined_rapidlyDecreasing_of_bdd`, `fwInvertible_rapidlyDecreasing_of_pos_lower`,
  `rapidlyDecreasing_biWeightedForwardShift_positivelyExpansive_iff`,
  `rapidlyDecreasing_biWeightedForwardShift_symm_positivelyExpansive_iff`,
  `rapidlyDecreasing_biWeightedForwardShift_expansive_iff`,
  `sqrtWeight`, `fwDefined_rapidlyDecreasing_sqrtWeight`,
  `fwInvertible_rapidlyDecreasing_sqrtWeight`, `not_bddAbove_sqrtWeight`,
  `isPositivelyExpansiveCLM_rapidlyDecreasing_sqrtWeight`,
  `asymRpowWeight`, `asymRpowWeight_ne_zero`,
  `fwDefined_rapidlyDecreasing_asymRpowWeight`,
  `fwInvertible_rapidlyDecreasing_asymRpowWeight`,
  `isPositivelyExpansiveCLM_rapidlyDecreasing_asymRpowWeight`,
  `isPositivelyExpansiveCLM_rapidlyDecreasing_asymRpowWeight_symm`,
  `isPositivelyExpansiveCLM_rapidlyDecreasing_asymRpowWeight_and_symm`.
- **Weighted $\ell^p(\mathbb{Z}, v)$ and $c_0(\mathbb{Z}, v)$ spaces**:
  `posWeightMatrix`, `isKotheMatrix_posWeightMatrix`,
  `fwDefined_posWeightMatrix_iff`, `fwInvertible_posWeightMatrix_iff`,
  `posWeightMatrix_biWeightedForwardShift_positivelyExpansive_iff`,
  `posWeightMatrix_biWeightedForwardShift_symm_positivelyExpansive_iff`,
  `posWeightMatrix_biWeightedForwardShift_expansive_iff`.

## Source correspondence

Corresponds to Section 5 (`\label{TEWS}`, lines 2134–2252) of `Manuscript.tex`
(`arXiv:2403.02843v2`):
- Köthe sequence space review and forward shift invertibility (L2134–2166): imported from
  `PaperLib.Analysis.LocallyConvex.KotheSeqSpace.Shift`
  (`KotheSeqSpace.biForwardShift_wellDefined_iff`, `KotheSeqSpace.biForwardShift_invertible_iff`,
  `KotheSeqSpace.biWeightedForwardShiftCLE`).
- Corollary 45 (`\label{applkothe}`, L2168–2179):
  `kotheBiWeightedForwardShift_expansive_iff`, `kotheBiWeightedForwardShift_expansive_tfae`,
  `kotheBiWeightedForwardShift_positivelyExpansive_iff`,
  `kotheBiWeightedForwardShift_symm_positivelyExpansive_iff`.
- Example 46(i) (`\label{omegaZ}`, L2184–2194):
  `fwDefined_constOne_iff_bddAbove`, `fwInvertible_constOne_iff_pos_lower_bound`,
  `constOne_biWeightedForwardShift_expansive_iff`.
- Example 46(ii) (`\label{omegaZ}`, L2196–2210):
  `rowFiniteKotheEquivOmega`, `not_isExpansiveCLM_rowFiniteKothe_biWeightedForwardShift`,
  `not_isExpansiveCLM_omegaBiForwardShift`, `not_isExpansiveCLM_omegaBiBackwardShift`.
- Example 46(iii) (`\label{omegaZ}`, L2213–2229):
  `isKotheSeq_rapidlyDecreasing_iff_one`, `rapidlyDecreasingKotheEquivOne`,
  `fwDefined_rapidlyDecreasing_of_bdd`, `fwInvertible_rapidlyDecreasing_of_pos_lower`,
  `sqrtWeight`, `fwDefined_rapidlyDecreasing_sqrtWeight`,
  `fwInvertible_rapidlyDecreasing_sqrtWeight`, `not_bddAbove_sqrtWeight`,
  `rapidlyDecreasing_biWeightedForwardShift_positivelyExpansive_iff`,
  `rapidlyDecreasing_biWeightedForwardShift_symm_positivelyExpansive_iff`,
  `rapidlyDecreasing_biWeightedForwardShift_expansive_iff`,
  `isPositivelyExpansiveCLM_rapidlyDecreasing_sqrtWeight`.
- Example 46(iv) (`\label{omegaZ}`, L2232–2235):
  `asymRpowWeight`, `asymRpowWeight_ne_zero`,
  `fwDefined_rapidlyDecreasing_asymRpowWeight`,
  `fwInvertible_rapidlyDecreasing_asymRpowWeight`,
  `isPositivelyExpansiveCLM_rapidlyDecreasing_asymRpowWeight`,
  `isPositivelyExpansiveCLM_rapidlyDecreasing_asymRpowWeight_symm`,
  `isPositivelyExpansiveCLM_rapidlyDecreasing_asymRpowWeight_and_symm`.
- Example 46(v) (`\label{omegaZ}`, L2237–2251):
  `posWeightMatrix`, `isKotheMatrix_posWeightMatrix`,
  `fwDefined_posWeightMatrix_iff`, `fwInvertible_posWeightMatrix_iff`,
  `posWeightMatrix_biWeightedForwardShift_positivelyExpansive_iff`,
  `posWeightMatrix_biWeightedForwardShift_symm_positivelyExpansive_iff`,
  `posWeightMatrix_biWeightedForwardShift_expansive_iff`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2403_02843

/-! ### Section 1: Weighted Forward Shifts on Köthe Sequence Spaces $\lambda_p(A, \mathbb{Z})$ -/

section KotheWeightedShifts

attribute [local instance] KotheSeqSpace.isFrechetSequenceSpace KotheSeqSpace.hasBilateralBasisInt

variable {𝕜 : Type*} [RCLike 𝕜] {A : ℤ → ℕ → ℝ} {p : ℝ} [KotheSeqSpace.ValidParams A p]

private lemma kothe_isBiForwardInv {w : ℤ → 𝕜} (hw : ∀ j : ℤ, w j ≠ 0)
    (hFw : KotheSeqSpace.FwDefined A w) (hInv : KotheSeqSpace.FwInvertible A w) :
    SequenceSpace.IsBiForwardInv 𝕜 (KotheSeqSpace 𝕜 A p) w := fun x ↦
  ⟨KotheSeqSpace.biWeightedForwardShiftCLE w hw hFw hInv x, fun j ↦ by simp⟩

private lemma kothe_isBiForwardSymmInv {w : ℤ → 𝕜} (hw : ∀ j : ℤ, w j ≠ 0)
    (hFw : KotheSeqSpace.FwDefined A w) (hInv : KotheSeqSpace.FwInvertible A w) :
    SequenceSpace.IsBiForwardSymmInv 𝕜 (KotheSeqSpace 𝕜 A p) w := fun x ↦
  ⟨(KotheSeqSpace.biWeightedForwardShiftCLE w hw hFw hInv).symm x, fun j ↦ by simp⟩

private lemma kothe_biForwardShiftCLE_eq (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hFw : KotheSeqSpace.FwDefined A w) (hInv : KotheSeqSpace.FwInvertible A w) :
    KotheSeqSpace.biWeightedForwardShiftCLE (A := A) (p := p) w hw hFw hInv =
      SequenceSpace.biForwardShiftCLE w hw (kothe_isBiForwardInv hw hFw hInv)
        (kothe_isBiForwardSymmInv hw hFw hInv) :=
  DFunLike.ext _ _ fun x ↦ SequenceSpace.IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := ℤ) fun j ↦ by
    rw [SequenceSpace.coord_biForwardShiftCLE, KotheSeqSpace.seqCoord_apply,
      KotheSeqSpace.seqCoord_apply, KotheSeqSpace.biWeightedForwardShiftCLE_apply]

/-- Characterization of topological positive expansivity for an invertible bilateral weighted
forward shift $F_w$ on a Köthe sequence space $\lambda_p(A, \mathbb{Z})$. -/
theorem kotheBiWeightedForwardShift_positivelyExpansive_iff
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hFw : KotheSeqSpace.FwDefined A w) (hInv : KotheSeqSpace.FwInvertible A w) :
    Dynamics.IsPositivelyExpansiveCLM
        (KotheSeqSpace.biWeightedForwardShiftCLE (A := A) (p := p) w hw hFw hInv :
          KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p) ↔
      ∃ k : ℕ, ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
        val = A ((n : ℤ) + 1) k * ∏ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖w i‖} := by
  rw [kothe_biForwardShiftCLE_eq w hw hFw hInv, weightedBiForwardShift_positivelyExpansive_iff
    (KotheSeqSpace 𝕜 A p) (KotheSeqSpace.withSeminorms 𝕜 A p) KotheSeqSpace.monotone_seminorm w hw]
  refine exists_congr fun k ↦ not_congr ?_
  have hterm : ∀ n : ℕ,
      (∏ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖w i‖) *
        KotheSeqSpace.seminorm 𝕜 A p k
          (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := KotheSeqSpace 𝕜 A p) ((n : ℤ) + 1)) =
      A ((n : ℤ) + 1) k * ∏ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖w i‖ := fun n ↦ by
    rw [KotheSeqSpace.hasBilateralBasisInt_e, KotheSeqSpace.seminorm_single, norm_one, one_mul,
      mul_comm]
  simp_rw [hterm]

/-- Characterization of topological positive expansivity for the inverse $F_w^{-1}$ of an invertible
bilateral weighted forward shift on a Köthe sequence space $\lambda_p(A, \mathbb{Z})$. -/
theorem kotheBiWeightedForwardShift_symm_positivelyExpansive_iff
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hFw : KotheSeqSpace.FwDefined A w) (hInv : KotheSeqSpace.FwInvertible A w) :
    Dynamics.IsPositivelyExpansiveCLM
        ((KotheSeqSpace.biWeightedForwardShiftCLE (A := A) (p := p) w hw hFw hInv).symm :
          KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p) ↔
      ∃ k : ℕ, ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
        val = A (-(n : ℤ) + 1) k / ∏ i ∈ Finset.Icc (-(n : ℤ) + 1) 0, ‖w i‖} := by
  rw [kothe_biForwardShiftCLE_eq w hw hFw hInv, weightedBiForwardShift_symm_positivelyExpansive_iff
    (KotheSeqSpace 𝕜 A p) (KotheSeqSpace.withSeminorms 𝕜 A p) KotheSeqSpace.monotone_seminorm w hw]
  refine exists_congr fun k ↦ not_congr ?_
  have hterm : ∀ n : ℕ,
      (∏ i ∈ Finset.Icc (-(n : ℤ) + 1) 0, ‖w i‖)⁻¹ *
        KotheSeqSpace.seminorm 𝕜 A p k
          (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := KotheSeqSpace 𝕜 A p)
            (-(n : ℤ) + 1)) =
      A (-(n : ℤ) + 1) k / ∏ i ∈ Finset.Icc (-(n : ℤ) + 1) 0, ‖w i‖ := fun n ↦ by
    rw [KotheSeqSpace.hasBilateralBasisInt_e, KotheSeqSpace.seminorm_single, norm_one, one_mul,
      inv_mul_eq_div]
  simp_rw [hterm]

/-- **Characterization of topological expansivity for invertible bilateral weighted forward shifts
on Köthe sequence spaces** $\lambda_p(A, \mathbb{Z})$. -/
theorem kotheBiWeightedForwardShift_expansive_iff
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hFw : KotheSeqSpace.FwDefined A w) (hInv : KotheSeqSpace.FwInvertible A w) :
    Dynamics.IsExpansiveCLM
        (KotheSeqSpace.biWeightedForwardShiftCLE (A := A) (p := p) w hw hFw hInv) ↔
      ∃ k : ℕ,
        ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
          val = A ((n : ℤ) + 1) k * ∏ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖w i‖} ∨
        ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
          val = A (-(n : ℤ) + 1) k / ∏ i ∈ Finset.Icc (-(n : ℤ) + 1) 0, ‖w i‖} := by
  have htfae := weightedBiForwardShift_expansive_tfae (KotheSeqSpace 𝕜 A p)
    (KotheSeqSpace.withSeminorms 𝕜 A p) KotheSeqSpace.monotone_seminorm w hw
    (kothe_isBiForwardInv hw hFw hInv) (kothe_isBiForwardSymmInv hw hFw hInv)
  dsimp only at htfae
  have h13 : Dynamics.IsExpansiveCLM
      (KotheSeqSpace.biWeightedForwardShiftCLE (A := A) (p := p) w hw hFw hInv) ↔
      Dynamics.IsPositivelyExpansiveCLM
        (KotheSeqSpace.biWeightedForwardShiftCLE (A := A) (p := p) w hw hFw hInv :
          KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p) ∨
      Dynamics.IsPositivelyExpansiveCLM
        ((KotheSeqSpace.biWeightedForwardShiftCLE (A := A) (p := p) w hw hFw hInv).symm :
          KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p) := by
    rw [kothe_biForwardShiftCLE_eq w hw hFw hInv]
    exact htfae.out 1 3
  rw [h13, kotheBiWeightedForwardShift_positivelyExpansive_iff w hw hFw hInv,
    kotheBiWeightedForwardShift_symm_positivelyExpansive_iff w hw hFw hInv, exists_or]

/-- Three-way TFAE characterization of topological expansivity for invertible bilateral weighted
forward shifts on Köthe sequence spaces $\lambda_p(A, \mathbb{Z})$. -/
theorem kotheBiWeightedForwardShift_expansive_tfae
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hFw : KotheSeqSpace.FwDefined A w) (hInv : KotheSeqSpace.FwInvertible A w) :
    let F_w := KotheSeqSpace.biWeightedForwardShiftCLE (A := A) (p := p) w hw hFw hInv
    List.TFAE [
      Dynamics.IsExpansiveCLM F_w,
      ∃ k : ℕ,
        ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
          val = A ((n : ℤ) + 1) k * ∏ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖w i‖} ∨
        ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
          val = A (-(n : ℤ) + 1) k / ∏ i ∈ Finset.Icc (-(n : ℤ) + 1) 0, ‖w i‖},
      Dynamics.IsPositivelyExpansiveCLM (F_w : KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p) ∨
        Dynamics.IsPositivelyExpansiveCLM
          (F_w.symm : KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p) ] := by
  intro F_w
  tfae_have 1 ↔ 2 := kotheBiWeightedForwardShift_expansive_iff w hw hFw hInv
  tfae_have 2 ↔ 3 := by
    rw [exists_or, kotheBiWeightedForwardShift_positivelyExpansive_iff w hw hFw hInv,
      kotheBiWeightedForwardShift_symm_positivelyExpansive_iff w hw hFw hInv]
  tfae_finish

end KotheWeightedShifts

/-! ### Section 2: Constant-One Köthe Matrix ($\ell^p(\mathbb{Z})$ and $c_0(\mathbb{Z})$) -/

section ConstOneExamples

variable {𝕜 : Type*} [RCLike 𝕜]

/-- On `KotheSeqSpace.constOneMatrix ℤ` ($\ell^p(\mathbb{Z})$ and $c_0(\mathbb{Z})$), a sequence of
nonzero weights $w : \mathbb{Z} \to \mathbb{K}$ satisfies `FwDefined` if and only if
$\{\|w_j\| \mid j \in \mathbb{Z}\}$ is bounded above. -/
theorem fwDefined_constOne_iff_bddAbove {w : ℤ → 𝕜} (hw : ∀ j : ℤ, w j ≠ 0) :
    KotheSeqSpace.FwDefined (KotheSeqSpace.constOneMatrix ℤ) w ↔
      BddAbove (Set.range fun j : ℤ ↦ ‖w j‖) := by
  rw [KotheSeqSpace.fwDefined_iff_exists_le (KotheSeqSpace.isKotheMatrix_constOne ℤ).nonneg hw]
  simp only [KotheSeqSpace.constOneMatrix_apply, one_mul, mul_one]
  constructor
  · intro h
    obtain ⟨_, C, _, hle⟩ := h 0
    exact ⟨C, by rintro _ ⟨j, rfl⟩; exact hle j⟩
  · rintro ⟨C, hC⟩ _
    refine ⟨0, max C 0, le_max_right _ _, fun j ↦ ?_⟩
    exact (hC ⟨j, rfl⟩).trans (le_max_left _ _)

/-- On `KotheSeqSpace.constOneMatrix ℤ`, a sequence of nonzero weights $w$ satisfies `FwInvertible`
if and only if $\inf_{j \in \mathbb{Z}} \|w_j\| > 0$ (uniformly bounded away from zero). -/
theorem fwInvertible_constOne_iff_pos_lower_bound {w : ℤ → 𝕜} (hw : ∀ j : ℤ, w j ≠ 0) :
    KotheSeqSpace.FwInvertible (KotheSeqSpace.constOneMatrix ℤ) w ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ j : ℤ, δ ≤ ‖w j‖ := by
  rw [KotheSeqSpace.fwInvertible_iff_bwDefined_inv
    (KotheSeqSpace.isKotheMatrix_constOne ℤ).nonneg hw, KotheSeqSpace.bwDefined_constOne_iff]
  constructor
  · rintro ⟨M, hM, hle⟩
    have hMpos : 0 < M := by
      have h0 := hle 1
      simp only [sub_self, norm_inv] at h0
      have hw0 : 0 < ‖w 0‖ := norm_pos_iff.mpr (hw 0)
      by_contra! hle0
      have hM0 : M = 0 := le_antisymm hle0 hM
      rw [hM0] at h0
      exact not_lt_of_ge h0 (inv_pos.mpr hw0)
    refine ⟨M⁻¹, inv_pos.mpr hMpos, fun j ↦ ?_⟩
    have hj := hle (j + 1)
    simp only [add_sub_cancel_right, norm_inv] at hj
    exact (inv_le_comm₀ hMpos (norm_pos_iff.mpr (hw j))).mpr hj
  · rintro ⟨δ, hδ, hle⟩
    refine ⟨δ⁻¹, inv_nonneg.mpr hδ.le, fun j ↦ ?_⟩
    rw [norm_inv]
    exact inv_anti₀ hδ (hle (j - 1))

/-- Characterization of topological positive expansivity for $F_w$ on
`KotheSeqSpace 𝕜 (constOneMatrix ℤ) p` ($\ell^p(\mathbb{Z})$ for $1 \le p < \infty$ and
$c_0(\mathbb{Z})$ for $p = 0$). -/
theorem constOne_biWeightedForwardShift_positivelyExpansive_iff {p : ℝ}
    [KotheSeqSpace.ValidParams (KotheSeqSpace.constOneMatrix ℤ) p]
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hFw : KotheSeqSpace.FwDefined (KotheSeqSpace.constOneMatrix ℤ) w)
    (hInv : KotheSeqSpace.FwInvertible (KotheSeqSpace.constOneMatrix ℤ) w) :
    Dynamics.IsPositivelyExpansiveCLM
        (KotheSeqSpace.biWeightedForwardShiftCLE (A := KotheSeqSpace.constOneMatrix ℤ) (p := p)
          w hw hFw hInv : KotheSeqSpace 𝕜 (KotheSeqSpace.constOneMatrix ℤ) p →L[𝕜]
            KotheSeqSpace 𝕜 (KotheSeqSpace.constOneMatrix ℤ) p) ↔
      ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧ val = ∏ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖w i‖} := by
  rw [kotheBiWeightedForwardShift_positivelyExpansive_iff w hw hFw hInv]
  simp only [KotheSeqSpace.constOneMatrix_apply, one_mul, exists_const]

/-- Characterization of topological positive expansivity for $F_w^{-1}$ on
`KotheSeqSpace 𝕜 (constOneMatrix ℤ) p`. -/
theorem constOne_biWeightedForwardShift_symm_positivelyExpansive_iff {p : ℝ}
    [KotheSeqSpace.ValidParams (KotheSeqSpace.constOneMatrix ℤ) p]
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hFw : KotheSeqSpace.FwDefined (KotheSeqSpace.constOneMatrix ℤ) w)
    (hInv : KotheSeqSpace.FwInvertible (KotheSeqSpace.constOneMatrix ℤ) w) :
    Dynamics.IsPositivelyExpansiveCLM
        ((KotheSeqSpace.biWeightedForwardShiftCLE (A := KotheSeqSpace.constOneMatrix ℤ) (p := p)
          w hw hFw hInv).symm : KotheSeqSpace 𝕜 (KotheSeqSpace.constOneMatrix ℤ) p →L[𝕜]
            KotheSeqSpace 𝕜 (KotheSeqSpace.constOneMatrix ℤ) p) ↔
      ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
        val = (∏ i ∈ Finset.Icc (-(n : ℤ) + 1) 0, ‖w i‖)⁻¹} := by
  rw [kotheBiWeightedForwardShift_symm_positivelyExpansive_iff w hw hFw hInv]
  simp only [KotheSeqSpace.constOneMatrix_apply, one_div, exists_const]

/-- Characterization of topological expansivity for $F_w$ on
`KotheSeqSpace 𝕜 (constOneMatrix ℤ) p` ($\ell^p(\mathbb{Z})$ and $c_0(\mathbb{Z})$). -/
theorem constOne_biWeightedForwardShift_expansive_iff {p : ℝ}
    [KotheSeqSpace.ValidParams (KotheSeqSpace.constOneMatrix ℤ) p]
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hFw : KotheSeqSpace.FwDefined (KotheSeqSpace.constOneMatrix ℤ) w)
    (hInv : KotheSeqSpace.FwInvertible (KotheSeqSpace.constOneMatrix ℤ) w) :
    Dynamics.IsExpansiveCLM
        (KotheSeqSpace.biWeightedForwardShiftCLE (A := KotheSeqSpace.constOneMatrix ℤ) (p := p)
          w hw hFw hInv) ↔
      ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧ val = ∏ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖w i‖} ∨
      ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
        val = (∏ i ∈ Finset.Icc (-(n : ℤ) + 1) 0, ‖w i‖)⁻¹} := by
  rw [kotheBiWeightedForwardShift_expansive_iff w hw hFw hInv]
  simp only [KotheSeqSpace.constOneMatrix_apply, one_mul, one_div, exists_const]

end ConstOneExamples

/-! ### Section 3: Row-Finite Köthe Matrices and $\omega(\mathbb{Z})$ -/

section RowFiniteAndOmega

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma isKotheSeq_univ_of_finite_support {A : ℤ → ℕ → ℝ} {p : ℝ}
    [h : KotheSeqSpace.ValidParams A p]
    (hfin : ∀ k : ℕ, (KotheSeqSpace.support A k).Finite) (x : ℤ → 𝕜) :
    KotheSeqSpace.IsKotheSeq 𝕜 A p x := by
  rcases h.exponent_valid with rfl | hp1
  · rw [KotheSeqSpace.isKotheSeq_zero_iff]
    intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hfin k).compl_mem_cofinite] with j hj
    have h0 : A j k = 0 := by
      by_contra hne
      exact hj ((KotheSeqSpace.mem_support_iff_ne_zero h.isKotheMatrix).mpr hne)
    simp [h0]
  · rw [KotheSeqSpace.isKotheSeq_of_one_le_iff hp1]
    intro k
    have hp0 : p ≠ 0 := by linarith
    refine summable_of_ne_finset_zero (s := (hfin k).toFinset) fun j hj ↦ ?_
    have hj_not : j ∉ KotheSeqSpace.support A k := by simpa using hj
    have h0 : A j k = 0 := by
      by_contra hne
      exact hj_not ((KotheSeqSpace.mem_support_iff_ne_zero h.isKotheMatrix).mpr hne)
    simp [h0, Real.zero_rpow hp0]

/-- If every column support $I_k = \{j \in \mathbb{Z} \mid A_{j,k} > 0\}$ of a Köthe matrix $A$ is
finite, then $\lambda_p(A, \mathbb{Z})$ equals $\omega(\mathbb{Z}) = (\mathbb{Z} \to \mathbb{K})$ as
a topological vector space via coordinate evaluation. -/
noncomputable def rowFiniteKotheEquivOmega {A : ℤ → ℕ → ℝ} {p : ℝ}
    [h : KotheSeqSpace.ValidParams A p]
    (hfin : ∀ k : ℕ, (KotheSeqSpace.support A k).Finite) :
    KotheSeqSpace 𝕜 A p ≃L[𝕜] (ℤ → 𝕜) where
  toFun x j := x j
  invFun f := ⟨f, isKotheSeq_univ_of_finite_support hfin f⟩
  left_inv _ := KotheSeqSpace.ext_of_forall fun _ ↦ rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun :=
    continuous_pi fun j ↦ (KotheSeqSpace.coordCLM (𝕜 := 𝕜) (A := A) (p := p) j).continuous
  continuous_invFun := by
    let invLM : (ℤ → 𝕜) →ₗ[𝕜] KotheSeqSpace 𝕜 A p :=
      { toFun := fun f ↦ ⟨f, isKotheSeq_univ_of_finite_support hfin f⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hpi := withSeminorms_pi (𝕜 := 𝕜) (E := fun _ : ℤ ↦ 𝕜) fun _ ↦ norm_withSeminorms 𝕜 𝕜
    have hpi' : WithSeminorms (fun j : ℤ ↦ (normSeminorm 𝕜 𝕜).comp (LinearMap.proj j)) :=
      hpi.congr_equiv (Equiv.sigmaPUnit ℤ).symm
    refine hpi'.continuous_of_isBounded (KotheSeqSpace.withSeminorms 𝕜 A p) invLM fun k ↦ ?_
    let S : Finset ℤ := (hfin k).toFinset
    let C : ℝ := ∑ j ∈ S, A j k
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ h.isKotheMatrix.nonneg j k
    refine ⟨S, ⟨C, hC_nn⟩, fun f ↦ ?_⟩
    change KotheSeqSpace.seminorm 𝕜 A p k (invLM f) ≤
      C * (S.sup fun i : ℤ ↦ (normSeminorm 𝕜 𝕜).comp (LinearMap.proj i)) f
    have hf_eq : invLM f = ∑ j ∈ S, f j • KotheSeqSpace.single (A := A) (p := p) j (1 : 𝕜) +
        KotheSeqSpace.restrict (KotheSeqSpace.support A k)ᶜ (invLM f) := by
      classical
      refine KotheSeqSpace.ext_of_forall fun i ↦ ?_
      change f i = (∑ j ∈ S, f j • KotheSeqSpace.single (A := A) (p := p) j (1 : 𝕜) +
        KotheSeqSpace.restrict (KotheSeqSpace.support A k)ᶜ (invLM f) : KotheSeqSpace 𝕜 A p) i
      rw [KotheSeqSpace.coe_add, KotheSeqSpace.coe_sum, KotheSeqSpace.restrict_apply]
      split_ifs with hi
      · have hiS : i ∉ S := fun hmem ↦ hi ((Set.Finite.mem_toFinset (hfin k)).mp hmem)
        rw [Finset.sum_eq_zero, zero_add]
        · rfl
        · intro j hjS
          have hne : i ≠ j := fun hij ↦ hiS (hij ▸ hjS)
          change (f j • KotheSeqSpace.single (A := A) (p := p) j (1 : 𝕜) :
            KotheSeqSpace 𝕜 A p) i = 0
          simp [hne]
      · have hi_in : i ∈ KotheSeqSpace.support A k := not_not.mp hi
        have hiS : i ∈ S := (Set.Finite.mem_toFinset (hfin k)).mpr hi_in
        rw [add_zero, Finset.sum_eq_single i]
        · change f i = (f i • KotheSeqSpace.single (A := A) (p := p) i (1 : 𝕜) :
            KotheSeqSpace 𝕜 A p) i
          simp
        · intro j _ hji
          change (f j • KotheSeqSpace.single (A := A) (p := p) j (1 : 𝕜) :
            KotheSeqSpace 𝕜 A p) i = 0
          simp [hji.symm]
        · intro hiS'
          exact absurd hiS hiS'
    have hrest_zero : KotheSeqSpace.seminorm 𝕜 A p k
        (KotheSeqSpace.restrict (KotheSeqSpace.support A k)ᶜ (invLM f)) = 0 := by
      rcases h.exponent_valid with rfl | hp1
      · rw [KotheSeqSpace.seminorm_eq_iSup]
        refine le_antisymm (ciSup_le fun i ↦ ?_) (Real.iSup_nonneg fun i ↦
          mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg i k))
        classical
        rw [KotheSeqSpace.restrict_apply]
        by_cases hi : i ∈ KotheSeqSpace.support A k
        · simp [hi]
        · have h0 : A i k = 0 := by
            by_contra hne
            exact hi ((KotheSeqSpace.mem_support_iff_ne_zero h.isKotheMatrix).mpr hne)
          simp [h0]
      · have hp0 : p ≠ 0 := by linarith
        rw [KotheSeqSpace.seminorm_eq_tsum hp1]
        have htsum : (∑' i : ℤ,
            (‖KotheSeqSpace.restrict (KotheSeqSpace.support A k)ᶜ (invLM f) i‖ * A i k) ^ p) =
            0 := by
          have hterm0 : ∀ i : ℤ,
              (‖KotheSeqSpace.restrict (KotheSeqSpace.support A k)ᶜ (invLM f) i‖ * A i k) ^ p =
              0 := fun i ↦ by
            classical
            rw [KotheSeqSpace.restrict_apply]
            by_cases hi : i ∈ KotheSeqSpace.support A k
            · simp [hi, Real.zero_rpow hp0]
            · have h0 : A i k = 0 := by
                by_contra hne
                exact hi ((KotheSeqSpace.mem_support_iff_ne_zero h.isKotheMatrix).mpr hne)
              simp [h0, Real.zero_rpow hp0]
          simp [hterm0]
        rw [htsum, Real.zero_rpow (by positivity)]
    have hsum_le : KotheSeqSpace.seminorm 𝕜 A p k
        (∑ j ∈ S, f j • KotheSeqSpace.single (A := A) (p := p) j (1 : 𝕜)) ≤
        ∑ j ∈ S, KotheSeqSpace.seminorm 𝕜 A p k
          (f j • KotheSeqSpace.single (A := A) (p := p) j (1 : 𝕜)) := by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a t hat ih =>
        rw [Finset.sum_insert hat, Finset.sum_insert hat]
        exact (map_add_le_add (KotheSeqSpace.seminorm 𝕜 A p k) _ _).trans
          (add_le_add_right ih _)
    calc KotheSeqSpace.seminorm 𝕜 A p k (invLM f)
        ≤ KotheSeqSpace.seminorm 𝕜 A p k
            (∑ j ∈ S, f j • KotheSeqSpace.single (A := A) (p := p) j (1 : 𝕜)) +
          KotheSeqSpace.seminorm 𝕜 A p k
            (KotheSeqSpace.restrict (KotheSeqSpace.support A k)ᶜ (invLM f)) := by
          conv_lhs => rw [hf_eq]
          exact map_add_le_add _ _ _
      _ = KotheSeqSpace.seminorm 𝕜 A p k
            (∑ j ∈ S, f j • KotheSeqSpace.single (A := A) (p := p) j (1 : 𝕜)) := by
          rw [hrest_zero, add_zero]
      _ ≤ ∑ j ∈ S, KotheSeqSpace.seminorm 𝕜 A p k
            (f j • KotheSeqSpace.single (A := A) (p := p) j (1 : 𝕜)) := hsum_le
      _ = ∑ j ∈ S, ‖f j‖ * A j k := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul_eq_mul, KotheSeqSpace.seminorm_single, norm_one, one_mul]
      _ ≤ ∑ j ∈ S,
            (S.sup fun i : ℤ ↦ (normSeminorm 𝕜 𝕜).comp (LinearMap.proj i)) f * A j k := by
          refine Finset.sum_le_sum fun j hjS ↦ mul_le_mul_of_nonneg_right ?_
            (h.isKotheMatrix.nonneg j k)
          exact (Finset.le_sup
            (f := fun i : ℤ ↦ (normSeminorm 𝕜 𝕜).comp (LinearMap.proj i)) hjS) f
      _ = C * (S.sup fun i : ℤ ↦ (normSeminorm 𝕜 𝕜).comp (LinearMap.proj i)) f := by
          dsimp only [C]
          rw [← Finset.mul_sum, mul_comm]

@[simp, grind =]
theorem rowFiniteKotheEquivOmega_apply {A : ℤ → ℕ → ℝ} {p : ℝ} [KotheSeqSpace.ValidParams A p]
    (hfin : ∀ k : ℕ, (KotheSeqSpace.support A k).Finite) (x : KotheSeqSpace 𝕜 A p) (j : ℤ) :
    rowFiniteKotheEquivOmega hfin x j = x j := by rfl

/-- When every column support of $A$ is finite, every nonzero weight sequence $w$ satisfies both
`FwDefined A w` and `FwInvertible A w`. -/
theorem fwDefined_and_fwInvertible_of_finite_support {A : ℤ → ℕ → ℝ}
    (hA : KotheSeqSpace.IsKotheMatrix A) (hfin : ∀ k : ℕ, (KotheSeqSpace.support A k).Finite)
    {w : ℤ → 𝕜} (hw : ∀ j : ℤ, w j ≠ 0) :
    KotheSeqSpace.FwDefined A w ∧ KotheSeqSpace.FwInvertible A w := by
  rw [KotheSeqSpace.fwDefined_iff_exists_le hA.nonneg hw,
    KotheSeqSpace.fwInvertible_iff_bwDefined_inv hA.nonneg hw,
    KotheSeqSpace.bwDefined_iff_exists_le hA.nonneg (fun j ↦ inv_ne_zero (hw (j - 1)))]
  have hcover : ∀ s : Finset ℤ, ∃ m : ℕ, ↑s ⊆ KotheSeqSpace.support A m := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a t _ ih =>
      obtain ⟨m₁, hm₁⟩ := ih
      obtain ⟨m₂, hm₂⟩ := hA.exists_pos a
      refine ⟨max m₁ m₂, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨KotheSeqSpace.support_mono hA (le_max_right _ _) hm₂,
        hm₁.trans (KotheSeqSpace.support_mono hA (le_max_left _ _))⟩
  constructor
  · intro k
    classical
    let S : Finset ℤ := (hfin k).toFinset.image fun j ↦ j - 1
    obtain ⟨m, hm⟩ := hcover S
    let f₁ : ℤ → ℝ := fun i ↦ A (i + 1) k * ‖w i‖ / A i m
    have hf₁_nn : ∀ i ∈ S, 0 ≤ f₁ i := fun i _ ↦
      div_nonneg (mul_nonneg (hA.nonneg _ _) (norm_nonneg _)) (hA.nonneg _ _)
    let C : ℝ := ∑ i ∈ S, f₁ i
    have hC : 0 ≤ C := Finset.sum_nonneg hf₁_nn
    refine ⟨m, C, hC, fun j ↦ ?_⟩
    by_cases hj : j + 1 ∈ KotheSeqSpace.support A k
    · have hjS : j ∈ S := Finset.mem_image.mpr
        ⟨j + 1, (Set.Finite.mem_toFinset (hfin k)).mpr hj, by ring⟩
      have hpos : 0 < A j m := hm hjS
      have hle_sum : f₁ j ≤ C := Finset.single_le_sum hf₁_nn hjS
      exact (div_le_iff₀ hpos).mp hle_sum
    · have h0 : A (j + 1) k = 0 := by
        by_contra hne
        exact hj ((KotheSeqSpace.mem_support_iff_ne_zero hA).mpr hne)
      rw [h0, zero_mul]
      exact mul_nonneg hC (hA.nonneg j m)
  · intro k
    classical
    let S : Finset ℤ := (hfin k).toFinset.image fun j ↦ j + 1
    obtain ⟨m, hm⟩ := hcover S
    let f₂ : ℤ → ℝ := fun i ↦ A (i - 1) k * ‖(w (i - 1))⁻¹‖ / A i m
    have hf₂_nn : ∀ i ∈ S, 0 ≤ f₂ i := fun i _ ↦
      div_nonneg (mul_nonneg (hA.nonneg _ _) (norm_nonneg _)) (hA.nonneg _ _)
    let C : ℝ := ∑ i ∈ S, f₂ i
    have hC : 0 ≤ C := Finset.sum_nonneg hf₂_nn
    refine ⟨m, C, hC, fun j ↦ ?_⟩
    by_cases hj : j ∈ KotheSeqSpace.support A k
    · have hjS : j + 1 ∈ S := Finset.mem_image.mpr
        ⟨j, (Set.Finite.mem_toFinset (hfin k)).mpr hj, rfl⟩
      have hpos : 0 < A (j + 1) m := hm hjS
      have hle_sum : f₂ (j + 1) ≤ C := Finset.single_le_sum hf₂_nn hjS
      dsimp only [f₂] at hle_sum
      rw [add_sub_cancel_right] at hle_sum ⊢
      exact (div_le_iff₀ hpos).mp hle_sum
    · have h0 : A j k = 0 := by
        by_contra hne
        exact hj ((KotheSeqSpace.mem_support_iff_ne_zero hA).mpr hne)
      rw [h0, zero_mul]
      exact mul_nonneg hC (hA.nonneg (j + 1) m)

/-- `rowFiniteKotheEquivOmega` intertwines `KotheSeqSpace.biWeightedForwardShiftCLE` on
$\lambda_p(A, \mathbb{Z})$ with `omegaBiForwardShift` on $\omega(\mathbb{Z})$. -/
theorem rowFiniteKotheEquivOmega_intertwines_forwardShift {A : ℤ → ℕ → ℝ} {p : ℝ}
    [KotheSeqSpace.ValidParams A p] (hfin : ∀ k : ℕ, (KotheSeqSpace.support A k).Finite)
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hFw : KotheSeqSpace.FwDefined A w) (hInv : KotheSeqSpace.FwInvertible A w)
    (x : KotheSeqSpace 𝕜 A p) :
    rowFiniteKotheEquivOmega hfin (KotheSeqSpace.biWeightedForwardShiftCLE w hw hFw hInv x) =
      omegaBiForwardShift w hw (rowFiniteKotheEquivOmega hfin x) := by
  ext j
  simp

private lemma bddAbove_pos_set_of_eventually_zero {f : ℕ → ℝ} {N : ℕ}
    (h0 : ∀ n : ℕ, N ≤ n → f n = 0) :
    BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧ val = f n} := by
  refine ⟨max 0 ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ f), ?_⟩
  rintro _ ⟨n, _, rfl⟩
  by_cases hn : n < N
  · exact (Finset.le_sup' f (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  · rw [h0 n (not_lt.mp hn)]
    exact le_max_left _ _

/-- If every column support $I_k$ of a Köthe matrix $A$ is finite, then **no** invertible bilateral
weighted forward shift $F_w$ on $\lambda_p(A, \mathbb{Z})$ is topologically expansive. -/
theorem not_isExpansiveCLM_rowFiniteKothe_biWeightedForwardShift {A : ℤ → ℕ → ℝ} {p : ℝ}
    [h : KotheSeqSpace.ValidParams A p] (hfin : ∀ k : ℕ, (KotheSeqSpace.support A k).Finite)
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hFw : KotheSeqSpace.FwDefined A w) (hInv : KotheSeqSpace.FwInvertible A w) :
    ¬ Dynamics.IsExpansiveCLM
        (KotheSeqSpace.biWeightedForwardShiftCLE (A := A) (p := p) w hw hFw hInv) := by
  rw [kotheBiWeightedForwardShift_expansive_iff w hw hFw hInv]
  rintro ⟨k, hpos | hneg⟩
  · let S := (hfin k).toFinset
    refine hpos (bddAbove_pos_set_of_eventually_zero (N := S.sup fun j ↦ j.natAbs) fun n hn ↦ ?_)
    have hnot : (n : ℤ) + 1 ∉ KotheSeqSpace.support A k := fun hmem ↦ by
      have hmemS : (n : ℤ) + 1 ∈ S := (Set.Finite.mem_toFinset (hfin k)).mpr hmem
      have hle := Finset.le_sup (f := fun i : ℤ ↦ i.natAbs) hmemS
      omega
    have h0 : A ((n : ℤ) + 1) k = 0 := by
      by_contra hne
      exact hnot ((KotheSeqSpace.mem_support_iff_ne_zero h.isKotheMatrix).mpr hne)
    rw [h0, zero_mul]
  · let S := (hfin k).toFinset
    refine hneg (bddAbove_pos_set_of_eventually_zero
      (N := (S.sup fun j ↦ j.natAbs) + 2) fun n hn ↦ ?_)
    have hnot : -(n : ℤ) + 1 ∉ KotheSeqSpace.support A k := fun hmem ↦ by
      have hmemS : -(n : ℤ) + 1 ∈ S := (Set.Finite.mem_toFinset (hfin k)).mpr hmem
      have hle := Finset.le_sup (f := fun i : ℤ ↦ i.natAbs) hmemS
      omega
    have h0 : A (-(n : ℤ) + 1) k = 0 := by
      by_contra hne
      exact hnot ((KotheSeqSpace.mem_support_iff_ne_zero h.isKotheMatrix).mpr hne)
    rw [h0, zero_div]

/-- Concrete row-finite Köthe matrix $A_{j,k} = 1$ for $|j| \le k$ and $0$ otherwise on
$\mathbb{Z}$, realizing $\omega(\mathbb{Z})$ as $\lambda_1(A, \mathbb{Z})$. -/
def finiteIntervalMatrix (j : ℤ) (k : ℕ) : ℝ := if j.natAbs ≤ k then 1 else 0

@[simp, grind =]
theorem finiteIntervalMatrix_apply (j : ℤ) (k : ℕ) :
    finiteIntervalMatrix j k = if j.natAbs ≤ k then 1 else 0 := by rfl

/-- `finiteIntervalMatrix` is a Köthe matrix on $\mathbb{Z}$ with finite column supports. -/
theorem isKotheMatrix_finiteIntervalMatrix :
    KotheSeqSpace.IsKotheMatrix finiteIntervalMatrix := by
  refine ⟨fun j k ↦ by dsimp [finiteIntervalMatrix]; split_ifs <;> norm_num,
    fun j k m hkm ↦ ?_, fun j ↦ ⟨j.natAbs, by dsimp [finiteIntervalMatrix]; simp⟩⟩
  dsimp [finiteIntervalMatrix]
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact zero_le_one
  · exact le_rfl

/-- Every column support of `finiteIntervalMatrix` is finite. -/
theorem finite_support_finiteIntervalMatrix (k : ℕ) :
    (KotheSeqSpace.support finiteIntervalMatrix k).Finite := by
  refine (Finset.Icc (-(k : ℤ)) (k : ℤ)).finite_toSet.subset fun j hj ↦ ?_
  rw [KotheSeqSpace.mem_support_iff, finiteIntervalMatrix_apply] at hj
  have hle : j.natAbs ≤ k := by
    by_contra hgt
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt] at hj
    exact lt_irrefl 0 hj
  simp only [Finset.coe_Icc, Set.mem_Icc]
  omega

/-- No bilateral weighted forward shift `omegaBiForwardShift w hw` on $\omega(\mathbb{Z})$ is
topologically expansive, for any sequence of nonzero weights $w : \mathbb{Z} \to \mathbb{K}$. -/
theorem not_isExpansiveCLM_omegaBiForwardShift (w : ℤ → 𝕜) (hw : ∀ n : ℤ, w n ≠ 0) :
    ¬ Dynamics.IsExpansiveCLM (omegaBiForwardShift w hw) := by
  let _ : KotheSeqSpace.ValidParams finiteIntervalMatrix 1 :=
    ⟨isKotheMatrix_finiteIntervalMatrix, Or.inr le_rfl⟩
  obtain ⟨hFw, hInv⟩ := fwDefined_and_fwInvertible_of_finite_support
    isKotheMatrix_finiteIntervalMatrix finite_support_finiteIntervalMatrix hw
  have hconj := rowFiniteKotheEquivOmega_intertwines_forwardShift (p := 1)
    finite_support_finiteIntervalMatrix w hw hFw hInv
  rw [← Dynamics.isExpansiveCLM_iff_of_conjugate hconj]
  exact not_isExpansiveCLM_rowFiniteKothe_biWeightedForwardShift
    finite_support_finiteIntervalMatrix w hw hFw hInv

/-- Similarly, no bilateral weighted backward shift `omegaBiBackwardShift w hw` on
$\omega(\mathbb{Z})$ is topologically expansive. -/
theorem not_isExpansiveCLM_omegaBiBackwardShift (w : ℤ → 𝕜) (hw : ∀ n : ℤ, w n ≠ 0) :
    ¬ Dynamics.IsExpansiveCLM (omegaBiBackwardShift w hw) := by
  have heq : omegaBiBackwardShift w hw =
      (omegaBiForwardShift (fun n ↦ (w (n + 1))⁻¹) (fun n ↦ inv_ne_zero (hw (n + 1)))).symm := by
    rw [← omegaBiBackwardShift_symm_eq_forwardShift w hw, ContinuousLinearEquiv.symm_symm]
  rw [heq, Dynamics.isExpansiveCLM_symm_iff]
  exact not_isExpansiveCLM_omegaBiForwardShift _ _

end RowFiniteAndOmega

/-! ### Section 4: Rapidly Decreasing Sequences $s(\mathbb{Z})$ -/

section RapidlyDecreasingExamples

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma summable_inv_abs_add_one_sq :
    Summable fun j : ℤ ↦ ((|(j : ℝ)| + 1) ^ 2)⁻¹ := by
  have hnat : Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹ :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_pow_inv (p := 2) |>.mpr (by omega))).congr fun n ↦ by push_cast; rfl
  apply Summable.of_nat_of_neg
  · refine hnat.congr fun n ↦ ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · refine hnat.congr fun n ↦ ?_
    rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

private lemma inv_abs_add_one_sq_le_one (j : ℤ) : ((|(j : ℝ)| + 1) ^ 2)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by have := abs_nonneg (j : ℝ); nlinarith)

private lemma rapidlyDecreasingMatrix_eq_add_two_mul_inv_sq (j : ℤ) (k : ℕ) :
    KotheSeqSpace.rapidlyDecreasingMatrix j k =
      KotheSeqSpace.rapidlyDecreasingMatrix j (k + 2) * ((|(j : ℝ)| + 1) ^ 2)⁻¹ := by
  simp only [KotheSeqSpace.rapidlyDecreasingMatrix_apply]
  have hne : (|(j : ℝ)| + 1) ^ 2 ≠ 0 := by positivity
  rw [show k + 2 + 1 = (k + 1) + 2 by omega, pow_add _ (k + 1) 2, mul_inv_cancel_right₀ hne]

private lemma coord_mul_le_rapidlyDecreasing {p : ℝ}
    [KotheSeqSpace.ValidParams KotheSeqSpace.rapidlyDecreasingMatrix p] (k : ℕ)
    (x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p) (j : ℤ) :
    ‖x j‖ * KotheSeqSpace.rapidlyDecreasingMatrix j k ≤
      KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p (k + 2) x *
        ((|(j : ℝ)| + 1) ^ 2)⁻¹ := by
  rw [rapidlyDecreasingMatrix_eq_add_two_mul_inv_sq j k, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (KotheSeqSpace.norm_coord_mul_le_seminorm (k + 2) x j) (by positivity)

private lemma coord_rpow_le_rapidlyDecreasing {p : ℝ} (hp1 : 1 ≤ p) (k : ℕ)
    (y : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) (j : ℤ) :
    (‖y j‖ * KotheSeqSpace.rapidlyDecreasingMatrix j k) ^ p ≤
      (KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 (k + 2) y) ^ p *
        ((|(j : ℝ)| + 1) ^ 2)⁻¹ := by
  let S : ℝ := KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 (k + 2) y
  have hS_nn : 0 ≤ S := apply_nonneg _ _
  calc (‖y j‖ * KotheSeqSpace.rapidlyDecreasingMatrix j k) ^ p
      ≤ (S * ((|(j : ℝ)| + 1) ^ 2)⁻¹) ^ p :=
        Real.rpow_le_rpow
          (mul_nonneg (norm_nonneg _) (KotheSeqSpace.isKotheMatrix_rapidlyDecreasing.nonneg j k))
          (coord_mul_le_rapidlyDecreasing k y j) (by linarith)
    _ = S ^ p * (((|(j : ℝ)| + 1) ^ 2)⁻¹) ^ p := Real.mul_rpow hS_nn (by positivity)
    _ ≤ S ^ p * ((|(j : ℝ)| + 1) ^ 2)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hS_nn p)
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge (by positivity) (inv_abs_add_one_sq_le_one j) hp1

private lemma isKotheSeq_one_of_rapidlyDecreasing {p : ℝ}
    [KotheSeqSpace.ValidParams KotheSeqSpace.rapidlyDecreasingMatrix p]
    {x : ℤ → 𝕜} (hx : KotheSeqSpace.IsKotheSeq 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p x) :
    KotheSeqSpace.IsKotheSeq 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 x := by
  rw [KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl]
  intro k
  let x' : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p := ⟨x, hx⟩
  refine (summable_inv_abs_add_one_sq.mul_left
      (KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p (k + 2) x')).of_nonneg_of_le
    (fun j ↦ Real.rpow_nonneg
      (mul_nonneg (norm_nonneg _) (KotheSeqSpace.isKotheMatrix_rapidlyDecreasing.nonneg j k)) _)
    fun j ↦ by rw [Real.rpow_one]; exact coord_mul_le_rapidlyDecreasing k x' j

private lemma seminorm_one_le_of_rapidlyDecreasing {p : ℝ}
    [KotheSeqSpace.ValidParams KotheSeqSpace.rapidlyDecreasingMatrix p] (k : ℕ)
    (x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p) :
    KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 k
        ⟨x, isKotheSeq_one_of_rapidlyDecreasing x.mem⟩ ≤
      (∑' j : ℤ, ((|(j : ℝ)| + 1) ^ 2)⁻¹) *
        KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p (k + 2) x := by
  let y : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 :=
    ⟨x, isKotheSeq_one_of_rapidlyDecreasing x.mem⟩
  let S : ℝ := KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p (k + 2) x
  rw [KotheSeqSpace.seminorm_eq_tsum le_rfl k y, div_one, Real.rpow_one]
  have hy_sum := (KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mp y.mem k
  refine (hy_sum.tsum_le_tsum (fun j ↦ ?_) (summable_inv_abs_add_one_sq.mul_left S)).trans ?_
  · change (‖x j‖ * KotheSeqSpace.rapidlyDecreasingMatrix j k) ^ (1 : ℝ) ≤ _
    rw [Real.rpow_one]; exact coord_mul_le_rapidlyDecreasing k x j
  · rw [tsum_mul_left, mul_comm]

private lemma isKotheSeq_of_one_rapidlyDecreasing {p : ℝ}
    [h : KotheSeqSpace.ValidParams KotheSeqSpace.rapidlyDecreasingMatrix p]
    {y : ℤ → 𝕜} (hy : KotheSeqSpace.IsKotheSeq 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 y) :
    KotheSeqSpace.IsKotheSeq 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p y := by
  rcases h.exponent_valid with rfl | hp1
  · rw [KotheSeqSpace.isKotheSeq_zero_iff]; intro k
    exact (((KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mp hy k).congr
      fun j ↦ Real.rpow_one _).tendsto_cofinite_zero
  · rw [KotheSeqSpace.isKotheSeq_of_one_le_iff hp1]; intro k
    let y' : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 := ⟨y, hy⟩
    exact (summable_inv_abs_add_one_sq.mul_left
        ((KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 (k + 2) y') ^
          p)).of_nonneg_of_le
      (fun j ↦ Real.rpow_nonneg
        (mul_nonneg (norm_nonneg _) (KotheSeqSpace.isKotheMatrix_rapidlyDecreasing.nonneg j k)) _)
      (coord_rpow_le_rapidlyDecreasing hp1 k y')

private lemma seminorm_of_one_le_rapidlyDecreasing {p : ℝ}
    [KotheSeqSpace.ValidParams KotheSeqSpace.rapidlyDecreasingMatrix p] (hp1 : 1 ≤ p) (k : ℕ)
    (y : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) :
    KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p k
        ⟨y, isKotheSeq_of_one_rapidlyDecreasing y.mem⟩ ≤
      (∑' j : ℤ, ((|(j : ℝ)| + 1) ^ 2)⁻¹) ^ (1 / p) *
        KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 (k + 2) y := by
  let x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p :=
    ⟨y, isKotheSeq_of_one_rapidlyDecreasing y.mem⟩
  let C₂ : ℝ := ∑' j : ℤ, ((|(j : ℝ)| + 1) ^ 2)⁻¹
  have hC₂_nn : 0 ≤ C₂ := tsum_nonneg fun _ ↦ by positivity
  let S : ℝ := KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 (k + 2) y
  have hS_nn : 0 ≤ S := apply_nonneg _ _
  rw [KotheSeqSpace.seminorm_eq_tsum hp1 k x]
  have hx_sum := (KotheSeqSpace.isKotheSeq_of_one_le_iff hp1).mp x.mem k
  have htsum_le : ∑' j : ℤ, (‖x j‖ * KotheSeqSpace.rapidlyDecreasingMatrix j k) ^ p ≤
      S ^ p * C₂ :=
    (hx_sum.tsum_le_tsum (coord_rpow_le_rapidlyDecreasing hp1 k y)
      (summable_inv_abs_add_one_sq.mul_left (S ^ p))).trans_eq tsum_mul_left
  calc (∑' j : ℤ, (‖x j‖ * KotheSeqSpace.rapidlyDecreasingMatrix j k) ^ p) ^ (1 / p)
      ≤ (S ^ p * C₂) ^ (1 / p) :=
        Real.rpow_le_rpow (tsum_nonneg fun j ↦ Real.rpow_nonneg
          (mul_nonneg (norm_nonneg _) (KotheSeqSpace.isKotheMatrix_rapidlyDecreasing.nonneg j k)) _)
          htsum_le (by positivity)
    _ = (S ^ p) ^ (1 / p) * C₂ ^ (1 / p) := Real.mul_rpow (Real.rpow_nonneg hS_nn p) hC₂_nn
    _ = C₂ ^ (1 / p) * S := by
        rw [← Real.rpow_mul hS_nn, mul_one_div_cancel (by linarith), Real.rpow_one, mul_comm]

variable (𝕜) in
/-- For the rapidly decreasing Köthe matrix $A_{j,k} = (|j| + 1)^{k+1}$ on $\mathbb{Z}$ and every
valid exponent $p \in \{0\} \cup [1, \infty)$, the Köthe sequence membership predicate
`IsKotheSeq 𝕜 rapidlyDecreasingMatrix p` coincides with `IsKotheSeq 𝕜 rapidlyDecreasingMatrix 1`. -/
theorem isKotheSeq_rapidlyDecreasing_iff_one (p : ℝ)
    [KotheSeqSpace.ValidParams KotheSeqSpace.rapidlyDecreasingMatrix p] (x : ℤ → 𝕜) :
    KotheSeqSpace.IsKotheSeq 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p x ↔
      KotheSeqSpace.IsKotheSeq 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 x :=
  ⟨isKotheSeq_one_of_rapidlyDecreasing, isKotheSeq_of_one_rapidlyDecreasing⟩

variable (𝕜) in
/-- Canonical identity topological linear isomorphism
$\lambda_p(A, \mathbb{Z}) \simeq_L \lambda_1(A, \mathbb{Z}) = s(\mathbb{Z})$ for the rapidly
decreasing Köthe matrix $A_{j,k} = (|j| + 1)^{k+1}$ and any $p \in \{0\} \cup [1, \infty)$. -/
noncomputable def rapidlyDecreasingKotheEquivOne (p : ℝ)
    [h : KotheSeqSpace.ValidParams KotheSeqSpace.rapidlyDecreasingMatrix p] :
    KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p ≃L[𝕜]
      KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 where
  toFun x := ⟨x, isKotheSeq_one_of_rapidlyDecreasing x.mem⟩
  invFun y := ⟨y, isKotheSeq_of_one_rapidlyDecreasing y.mem⟩
  left_inv _ := KotheSeqSpace.ext_of_forall fun _ ↦ rfl
  right_inv _ := KotheSeqSpace.ext_of_forall fun _ ↦ rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by
    let f : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p →ₗ[𝕜]
        KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 :=
      { toFun := fun x ↦ ⟨x, isKotheSeq_one_of_rapidlyDecreasing x.mem⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let C₂ : ℝ := ∑' j : ℤ, ((|(j : ℝ)| + 1) ^ 2)⁻¹
    have hC₂ : 0 ≤ C₂ := tsum_nonneg fun _ ↦ by positivity
    refine (KotheSeqSpace.withSeminorms 𝕜
        KotheSeqSpace.rapidlyDecreasingMatrix p).continuous_of_isBounded
      (KotheSeqSpace.withSeminorms 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) f fun k ↦
        ⟨{k + 2}, C₂.toNNReal, fun x ↦ ?_⟩
    simp only [Seminorm.comp_apply, Finset.sup_singleton, FunLike.coe_smul, NNReal.smul_def,
      Real.coe_toNNReal C₂ hC₂]
    exact seminorm_one_le_of_rapidlyDecreasing k x
  continuous_invFun := by
    let g : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 →ₗ[𝕜]
        KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p :=
      { toFun := fun y ↦ ⟨y, isKotheSeq_of_one_rapidlyDecreasing y.mem⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    refine (KotheSeqSpace.withSeminorms 𝕜
        KotheSeqSpace.rapidlyDecreasingMatrix 1).continuous_of_isBounded
      (KotheSeqSpace.withSeminorms 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p) g fun k ↦ ?_
    rcases h.exponent_valid with rfl | hp1
    · refine ⟨{k}, 1, fun y ↦ ?_⟩
      simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
      change KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 0 k
          ⟨y, isKotheSeq_of_one_rapidlyDecreasing y.mem⟩ ≤
        KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 k y
      rw [KotheSeqSpace.seminorm_eq_iSup]
      exact Real.iSup_le (KotheSeqSpace.norm_coord_mul_le_seminorm k y) (apply_nonneg _ _)
    · let Cp : ℝ := (∑' j : ℤ, ((|(j : ℝ)| + 1) ^ 2)⁻¹) ^ (1 / p)
      have hCp : 0 ≤ Cp := Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _
      refine ⟨{k + 2}, Cp.toNNReal, fun y ↦ ?_⟩
      simp only [Seminorm.comp_apply, Finset.sup_singleton, FunLike.coe_smul, NNReal.smul_def,
        Real.coe_toNNReal Cp hCp]
      exact seminorm_of_one_le_rapidlyDecreasing hp1 k y

@[simp, grind =]
theorem rapidlyDecreasingKotheEquivOne_apply {p : ℝ}
    [KotheSeqSpace.ValidParams KotheSeqSpace.rapidlyDecreasingMatrix p]
    (x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p) (j : ℤ) :
    (rapidlyDecreasingKotheEquivOne 𝕜 p x :
      KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) j = x j := by rfl

@[simp, grind =]
theorem rapidlyDecreasingKotheEquivOne_symm_apply {p : ℝ}
    [KotheSeqSpace.ValidParams KotheSeqSpace.rapidlyDecreasingMatrix p]
    (y : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) (j : ℤ) :
    (rapidlyDecreasingKotheEquivOne 𝕜 p).symm y j = y j := by rfl

private lemma abs_cast_add_one_le_two_mul (j : ℤ) :
    (|((j + 1 : ℤ) : ℝ)| + 1) ≤ 2 * (|(j : ℝ)| + 1) := by
  have htri : |((j + 1 : ℤ) : ℝ)| ≤ |(j : ℝ)| + 1 := by
    rw [Int.cast_add, Int.cast_one]
    exact (abs_add_le (j : ℝ) 1).trans (by norm_num)
  have hnn : 0 ≤ |(j : ℝ)| := abs_nonneg _
  linarith

private lemma abs_cast_le_two_mul_add_one (j : ℤ) :
    (|(j : ℝ)| + 1) ≤ 2 * (|((j + 1 : ℤ) : ℝ)| + 1) := by
  have htri : |(j : ℝ)| ≤ |((j + 1 : ℤ) : ℝ)| + 1 := by
    have heq : (j : ℝ) = ((j + 1 : ℤ) : ℝ) + (-1 : ℝ) := by push_cast; ring
    rw [heq]
    exact (abs_add_le _ (-1)).trans (by norm_num)
  have hnn : 0 ≤ |((j + 1 : ℤ) : ℝ)| := abs_nonneg _
  linarith

/-- Sufficient condition for `FwDefined` on `rapidlyDecreasingMatrix` ($s(\mathbb{Z})$): any nonzero
weight sequence $w$ growing at most polynomially ($\|w_j\| \le C (|j| + 1)^d$) defines a continuous
forward shift on $s(\mathbb{Z})$. -/
theorem fwDefined_rapidlyDecreasing_of_poly_bound {w : ℤ → 𝕜} (hw : ∀ j : ℤ, w j ≠ 0)
    {d : ℕ} {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ j : ℤ, ‖w j‖ ≤ C * (|(j : ℝ)| + 1) ^ d) :
    KotheSeqSpace.FwDefined KotheSeqSpace.rapidlyDecreasingMatrix w := by
  rw [KotheSeqSpace.fwDefined_iff_exists_le KotheSeqSpace.isKotheMatrix_rapidlyDecreasing.nonneg hw]
  intro k
  refine ⟨k + d, C * (2 : ℝ) ^ (k + 1), by positivity, fun j ↦ ?_⟩
  simp only [KotheSeqSpace.rapidlyDecreasingMatrix_apply]
  have hj1 := abs_cast_add_one_le_two_mul j
  have hj_nn : (0 : ℝ) ≤ |((j + 1 : ℤ) : ℝ)| + 1 := by positivity
  have hpow : (|((j + 1 : ℤ) : ℝ)| + 1) ^ (k + 1) ≤
      (2 : ℝ) ^ (k + 1) * (|(j : ℝ)| + 1) ^ (k + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hj_nn hj1 (k + 1)
  calc (|((j + 1 : ℤ) : ℝ)| + 1) ^ (k + 1) * ‖w j‖
      ≤ ((2 : ℝ) ^ (k + 1) * (|(j : ℝ)| + 1) ^ (k + 1)) * (C * (|(j : ℝ)| + 1) ^ d) :=
        mul_le_mul hpow (hbd j) (norm_nonneg _) (by positivity)
    _ = C * (2 : ℝ) ^ (k + 1) * (|(j : ℝ)| + 1) ^ (k + d + 1) := by
        rw [show k + d + 1 = (k + 1) + d by omega, pow_add]
        ring

/-- Sufficient condition for `FwInvertible` on `rapidlyDecreasingMatrix` ($s(\mathbb{Z})$): any
nonzero weight sequence $w$ whose inverse grows at most polynomially
($\|w_j\|^{-1} \le C (|j| + 1)^d$) defines an invertible forward shift on $s(\mathbb{Z})$. -/
theorem fwInvertible_rapidlyDecreasing_of_inv_poly_bound {w : ℤ → 𝕜} (hw : ∀ j : ℤ, w j ≠ 0)
    {d : ℕ} {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ j : ℤ, ‖w j‖⁻¹ ≤ C * (|(j : ℝ)| + 1) ^ d) :
    KotheSeqSpace.FwInvertible KotheSeqSpace.rapidlyDecreasingMatrix w := by
  rw [KotheSeqSpace.fwInvertible_iff_bwDefined_inv
      KotheSeqSpace.isKotheMatrix_rapidlyDecreasing.nonneg hw,
    KotheSeqSpace.bwDefined_iff_exists_le KotheSeqSpace.isKotheMatrix_rapidlyDecreasing.nonneg
      (fun j ↦ inv_ne_zero (hw (j - 1)))]
  intro k
  refine ⟨k + d, C * (2 : ℝ) ^ (k + d + 1), by positivity, fun j ↦ ?_⟩
  simp only [KotheSeqSpace.rapidlyDecreasingMatrix_apply, norm_inv, add_sub_cancel_right]
  have hj1 := abs_cast_le_two_mul_add_one j
  have hj_nn : (0 : ℝ) ≤ |(j : ℝ)| + 1 := by positivity
  have hpow : (|(j : ℝ)| + 1) ^ (k + 1) ≤
      (2 : ℝ) ^ (k + 1) * (|((j + 1 : ℤ) : ℝ)| + 1) ^ (k + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hj_nn hj1 (k + 1)
  calc (|(j : ℝ)| + 1) ^ (k + 1) * ‖w j‖⁻¹
      ≤ ((2 : ℝ) ^ (k + 1) * (|((j + 1 : ℤ) : ℝ)| + 1) ^ (k + 1)) *
          (C * (|(j : ℝ)| + 1) ^ d) :=
        mul_le_mul hpow (hbd j) (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
    _ ≤ ((2 : ℝ) ^ (k + 1) * (|((j + 1 : ℤ) : ℝ)| + 1) ^ (k + 1)) *
          (C * (2 * (|((j + 1 : ℤ) : ℝ)| + 1)) ^ d) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj_nn hj1 d) hC) (by positivity)
    _ = C * (2 : ℝ) ^ (k + d + 1) * (|((j + 1 : ℤ) : ℝ)| + 1) ^ (k + d + 1) := by
        rw [mul_pow, show k + d + 1 = (k + 1) + d by omega, pow_add, pow_add]
        ring

/-- Every uniformly bounded nonzero weight sequence $w$ ($\sup_j \|w_j\| < \infty$) satisfies
`FwDefined` on `rapidlyDecreasingMatrix`. -/
theorem fwDefined_rapidlyDecreasing_of_bdd {w : ℤ → 𝕜} (hw : ∀ j : ℤ, w j ≠ 0)
    {M : ℝ} (hM : 0 ≤ M) (hle : ∀ j : ℤ, ‖w j‖ ≤ M) :
    KotheSeqSpace.FwDefined KotheSeqSpace.rapidlyDecreasingMatrix w :=
  fwDefined_rapidlyDecreasing_of_poly_bound (d := 0) hw hM fun j ↦ by simp [hle j]

/-- Every nonzero weight sequence $w$ uniformly bounded away from zero ($\inf_j \|w_j\| \ge \delta
> 0$) satisfies `FwInvertible` on `rapidlyDecreasingMatrix`. -/
theorem fwInvertible_rapidlyDecreasing_of_pos_lower {w : ℤ → 𝕜} (hw : ∀ j : ℤ, w j ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hle : ∀ j : ℤ, δ ≤ ‖w j‖) :
    KotheSeqSpace.FwInvertible KotheSeqSpace.rapidlyDecreasingMatrix w :=
  fwInvertible_rapidlyDecreasing_of_inv_poly_bound (d := 0) hw (inv_nonneg.mpr hδ.le) fun j ↦ by
    simpa only [pow_zero, mul_one] using inv_anti₀ hδ (hle j)

private lemma prod_Icc_neg_zero_eq (w : ℤ → 𝕜) {n : ℕ} (hn : 1 ≤ n) :
    ∏ i ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ) + 1) 0, ‖w i‖ =
      ‖w 0‖ * ∏ i ∈ Finset.Icc (-(n : ℤ)) (-1), ‖w i‖ := by
  have hsplit : Finset.Icc (-((n + 1 : ℕ) : ℤ) + 1) 0 =
      insert (0 : ℤ) (Finset.Icc (-(n : ℤ)) (-1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : (0 : ℤ) ∉ Finset.Icc (-(n : ℤ)) (-1) := by simp
  rw [hsplit, Finset.prod_insert hnot]

/-- Characterization of topological positive expansivity for $F_w$ on $s(\mathbb{Z})$
(`KotheSeqSpace 𝕜 rapidlyDecreasingMatrix p`): there exists $k \in \mathbb{N}$ such that
$\sup_{n \ge 1} (n^{k+1} \prod_{i=1}^n \|w_i\|) = \infty$. -/
theorem rapidlyDecreasing_biWeightedForwardShift_positivelyExpansive_iff {p : ℝ}
    [KotheSeqSpace.ValidParams KotheSeqSpace.rapidlyDecreasingMatrix p]
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hFw : KotheSeqSpace.FwDefined KotheSeqSpace.rapidlyDecreasingMatrix w)
    (hInv : KotheSeqSpace.FwInvertible KotheSeqSpace.rapidlyDecreasingMatrix w) :
    Dynamics.IsPositivelyExpansiveCLM
        (KotheSeqSpace.biWeightedForwardShiftCLE
          (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := p) w hw hFw hInv :
          KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p →L[𝕜]
            KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p) ↔
      ∃ k : ℕ, ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
        val = (n : ℝ) ^ (k + 1) * ∏ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖w i‖} := by
  rw [kotheBiWeightedForwardShift_positivelyExpansive_iff w hw hFw hInv]
  refine exists_congr fun k ↦ not_congr ?_
  have hterm : ∀ n : ℕ, KotheSeqSpace.rapidlyDecreasingMatrix ((n : ℤ) + 1) k =
      ((n : ℝ) + 2) ^ (k + 1) := fun n ↦ by
    rw [KotheSeqSpace.rapidlyDecreasingMatrix_apply]
    have habs : |(((n : ℤ) + 1 : ℤ) : ℝ)| = (n : ℝ) + 1 := by
      push_cast; exact abs_of_nonneg (by positivity)
    rw [habs]; ring
  simp_rw [hterm]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) (k + 1))
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans (hM ⟨n, hn, rfl⟩)
  · rintro ⟨M, hM⟩
    let B : ℝ := max M 0
    refine ⟨(3 : ℝ) ^ (k + 1) * B, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow : ((n : ℝ) + 2) ^ (k + 1) ≤ (3 : ℝ) ^ (k + 1) * (n : ℝ) ^ (k + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) (k + 1)
    calc ((n : ℝ) + 2) ^ (k + 1) * ∏ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖w i‖
        ≤ (3 : ℝ) ^ (k + 1) *
            ((n : ℝ) ^ (k + 1) * ∏ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖w i‖) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hpow (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      _ ≤ (3 : ℝ) ^ (k + 1) * B :=
          mul_le_mul_of_nonneg_left ((hM ⟨n, hn, rfl⟩).trans (le_max_left M 0)) (by positivity)

/-- Characterization of topological positive expansivity for $F_w^{-1}$ on $s(\mathbb{Z})$: there
exists $k \in \mathbb{N}$ such that
$\sup_{n \ge 1} (n^{k+1} / \prod_{i=-n}^{-1} \|w_i\|) = \infty$. -/
theorem rapidlyDecreasing_biWeightedForwardShift_symm_positivelyExpansive_iff {p : ℝ}
    [KotheSeqSpace.ValidParams KotheSeqSpace.rapidlyDecreasingMatrix p]
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hFw : KotheSeqSpace.FwDefined KotheSeqSpace.rapidlyDecreasingMatrix w)
    (hInv : KotheSeqSpace.FwInvertible KotheSeqSpace.rapidlyDecreasingMatrix w) :
    Dynamics.IsPositivelyExpansiveCLM
        ((KotheSeqSpace.biWeightedForwardShiftCLE
          (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := p) w hw hFw hInv).symm :
          KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p →L[𝕜]
            KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p) ↔
      ∃ k : ℕ, ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
        val = (n : ℝ) ^ (k + 1) / ∏ i ∈ Finset.Icc (-(n : ℤ)) (-1), ‖w i‖} := by
  rw [kotheBiWeightedForwardShift_symm_positivelyExpansive_iff w hw hFw hInv]
  refine exists_congr fun k ↦ not_congr ?_
  have hset : {val : ℝ | ∃ m : ℕ, 1 ≤ m ∧
      val = KotheSeqSpace.rapidlyDecreasingMatrix (-(m : ℤ) + 1) k /
        ∏ i ∈ Finset.Icc (-(m : ℤ) + 1) 0, ‖w i‖} =
    {val : ℝ | ∃ m : ℕ, 1 ≤ m ∧
      val = (m : ℝ) ^ (k + 1) / ∏ i ∈ Finset.Icc (-(m : ℤ) + 1) 0, ‖w i‖} := by
    ext val; simp only [Set.mem_ofPred_eq]
    refine exists_congr fun m ↦ and_congr_right fun hm ↦ ?_
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have habs : |((-(m : ℤ) + 1 : ℤ) : ℝ)| + 1 = (m : ℝ) := by
      push_cast; rw [abs_of_nonpos (by linarith)]; ring
    rw [KotheSeqSpace.rapidlyDecreasingMatrix_apply, habs]
  rw [hset]
  have hw0 : 0 < ‖w 0‖ := norm_pos_iff.mpr (hw 0)
  constructor
  · rintro ⟨M, hM⟩
    let B : ℝ := max M 0
    refine ⟨‖w 0‖ * B, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    let Q : ℝ := ∏ i ∈ Finset.Icc (-(n : ℤ)) (-1), ‖w i‖
    have hQ : 0 < Q := Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (hw i)
    have hraw : ((n + 1 : ℕ) : ℝ) ^ (k + 1) / (‖w 0‖ * Q) ≤ B := by
      simpa only [prod_Icc_neg_zero_eq w hn] using
        (hM ⟨n + 1, by omega, rfl⟩).trans (le_max_left M 0)
    calc (n : ℝ) ^ (k + 1) / Q
        ≤ ((n + 1 : ℕ) : ℝ) ^ (k + 1) / Q :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg n) (by push_cast; linarith) (k + 1)) hQ.le
      _ = ‖w 0‖ * (((n + 1 : ℕ) : ℝ) ^ (k + 1) / (‖w 0‖ * Q)) := by
          rw [mul_comm ‖w 0‖ Q, ← div_div, mul_div_cancel₀ _ hw0.ne']
      _ ≤ ‖w 0‖ * B := mul_le_mul_of_nonneg_left hraw hw0.le
  · rintro ⟨M, hM⟩
    let B : ℝ := max M 0
    refine ⟨max (1 / ‖w 0‖) ((2 : ℝ) ^ (k + 1) / ‖w 0‖ * B), ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    by_cases hm1 : m = 1
    · subst hm1
      simp only [Nat.cast_one, one_pow, neg_add_cancel, Finset.Icc_self, Finset.prod_singleton]
      exact le_max_left _ _
    · let n : ℕ := m - 1
      have hn : 1 ≤ n := by omega
      rw [show m = n + 1 by omega, prod_Icc_neg_zero_eq w hn]
      let Q : ℝ := ∏ i ∈ Finset.Icc (-(n : ℤ)) (-1), ‖w i‖
      have hQ : 0 < Q := Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (hw i)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpow : ((n + 1 : ℕ) : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) * (n : ℝ) ^ (k + 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) (k + 1)
      refine le_trans ?_ (le_max_right _ _)
      calc ((n + 1 : ℕ) : ℝ) ^ (k + 1) / (‖w 0‖ * Q)
          ≤ ((2 : ℝ) ^ (k + 1) * (n : ℝ) ^ (k + 1)) / (‖w 0‖ * Q) :=
            div_le_div_of_nonneg_right hpow (mul_pos hw0 hQ).le
        _ = (2 : ℝ) ^ (k + 1) / ‖w 0‖ * ((n : ℝ) ^ (k + 1) / Q) := (div_mul_div_comm _ _ _ _).symm
        _ ≤ (2 : ℝ) ^ (k + 1) / ‖w 0‖ * B :=
            mul_le_mul_of_nonneg_left ((hM ⟨n, hn, rfl⟩).trans (le_max_left M 0)) (by positivity)

/-- Characterization of topological expansivity for $F_w$ on $s(\mathbb{Z})$: there exists
$k \in \mathbb{N}$ such that either $\sup_{n \ge 1} (n^{k+1} \prod_{i=1}^n \|w_i\|) = \infty$ or
$\sup_{n \ge 1} (n^{k+1} / \prod_{i=-n}^{-1} \|w_i\|) = \infty$. -/
theorem rapidlyDecreasing_biWeightedForwardShift_expansive_iff {p : ℝ}
    [KotheSeqSpace.ValidParams KotheSeqSpace.rapidlyDecreasingMatrix p]
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hFw : KotheSeqSpace.FwDefined KotheSeqSpace.rapidlyDecreasingMatrix w)
    (hInv : KotheSeqSpace.FwInvertible KotheSeqSpace.rapidlyDecreasingMatrix w) :
    Dynamics.IsExpansiveCLM
        (KotheSeqSpace.biWeightedForwardShiftCLE
          (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := p) w hw hFw hInv) ↔
      ∃ k : ℕ,
        ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
          val = (n : ℝ) ^ (k + 1) * ∏ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖w i‖} ∨
        ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
          val = (n : ℝ) ^ (k + 1) / ∏ i ∈ Finset.Icc (-(n : ℤ)) (-1), ‖w i‖} := by
  have htfae := kotheBiWeightedForwardShift_expansive_tfae
    (𝕜 := 𝕜) (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := p) w hw hFw hInv
  dsimp only at htfae
  have h13 := htfae.out 1 3
  rw [h13, rapidlyDecreasing_biWeightedForwardShift_positivelyExpansive_iff,
    rapidlyDecreasing_biWeightedForwardShift_symm_positivelyExpansive_iff, exists_or]

private lemma not_bddAbove_pos_set_of_nat_le {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ f n) :
    ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧ val = f n} := by
  rintro ⟨M, hM⟩
  let n : ℕ := ⌈max M 0⌉₊ + 1
  have hval : f n ≤ M := hM ⟨n, by omega, rfl⟩
  have hge : (n : ℝ) ≤ f n := hf n (by omega)
  have hceil : M ≤ (⌈max M 0⌉₊ : ℝ) := (le_max_left M 0).trans (Nat.le_ceil _)
  have hn_cast : (n : ℝ) = (⌈max M 0⌉₊ : ℝ) + 1 := by push_cast [n]; rfl
  linarith

variable (𝕜) in
/-- The unbounded weight sequence $w_j = \sqrt{|j| + 1}$ in $\mathbb{K}$, defining a continuous
invertible weighted forward shift on $s(\mathbb{Z})$ that fails to be bounded on $\ell^p$ or
$c_0$. -/
noncomputable def sqrtWeight (j : ℤ) : 𝕜 :=
  algebraMap ℝ 𝕜 (Real.sqrt (|(j : ℝ)| + 1))

@[simp, grind =]
theorem sqrtWeight_apply (j : ℤ) :
    sqrtWeight 𝕜 j = algebraMap ℝ 𝕜 (Real.sqrt (|(j : ℝ)| + 1)) := by rfl

/-- Every value of `sqrtWeight 𝕜` has norm $\sqrt{|j| + 1} \ge 1$ and is nonzero. -/
theorem norm_sqrtWeight (j : ℤ) :
    ‖sqrtWeight 𝕜 j‖ = Real.sqrt (|(j : ℝ)| + 1) := by
  rw [sqrtWeight_apply, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem one_le_norm_sqrtWeight (j : ℤ) : 1 ≤ ‖sqrtWeight 𝕜 j‖ := by
  rw [norm_sqrtWeight]
  exact Real.one_le_sqrt.mpr (by linarith [abs_nonneg (j : ℝ)])

theorem sqrtWeight_ne_zero (j : ℤ) : sqrtWeight 𝕜 j ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (one_le_norm_sqrtWeight j))

/-- `sqrtWeight 𝕜` is unbounded ($\sup_j \|w_j\| = \infty$). -/
theorem not_bddAbove_sqrtWeight : ¬ BddAbove (Set.range fun j : ℤ ↦ ‖sqrtWeight 𝕜 j‖) := by
  rintro ⟨M, hM⟩
  let B : ℝ := max M 0
  obtain ⟨n, hn⟩ := exists_nat_gt (B ^ 2)
  have hle : ‖sqrtWeight 𝕜 (n : ℤ)‖ ≤ B := (hM ⟨(n : ℤ), rfl⟩).trans (le_max_left _ _)
  rw [norm_sqrtWeight, show |((n : ℤ) : ℝ)| = (n : ℝ) by simp] at hle
  have hsq : (n : ℝ) + 1 ≤ B ^ 2 := by
    calc (n : ℝ) + 1 = (Real.sqrt ((n : ℝ) + 1)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ B ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  linarith

/-- `sqrtWeight 𝕜` defines a continuous bilateral forward shift on $s(\mathbb{Z})$. -/
theorem fwDefined_rapidlyDecreasing_sqrtWeight :
    KotheSeqSpace.FwDefined KotheSeqSpace.rapidlyDecreasingMatrix (sqrtWeight 𝕜) := by
  refine fwDefined_rapidlyDecreasing_of_poly_bound (d := 1)
    sqrtWeight_ne_zero zero_le_one fun j ↦ ?_
  rw [norm_sqrtWeight, pow_one, one_mul]
  have hnn : 0 ≤ |(j : ℝ)| := abs_nonneg _
  exact (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩

/-- `sqrtWeight 𝕜` defines an invertible bilateral forward shift on $s(\mathbb{Z})$. -/
theorem fwInvertible_rapidlyDecreasing_sqrtWeight :
    KotheSeqSpace.FwInvertible KotheSeqSpace.rapidlyDecreasingMatrix (sqrtWeight 𝕜) :=
  fwInvertible_rapidlyDecreasing_of_pos_lower sqrtWeight_ne_zero zero_lt_one one_le_norm_sqrtWeight

/-- On $s(\mathbb{Z})$, the bilateral weighted forward shift $F_w$ with unbounded weight
$w = \text{sqrtWeight } \mathbb{K}$ is topologically positively expansive (hence topologically
expansive). -/
theorem isPositivelyExpansiveCLM_rapidlyDecreasing_sqrtWeight {p : ℝ}
    [KotheSeqSpace.ValidParams KotheSeqSpace.rapidlyDecreasingMatrix p] :
    Dynamics.IsPositivelyExpansiveCLM
      (KotheSeqSpace.biWeightedForwardShiftCLE (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := p)
        (sqrtWeight 𝕜) sqrtWeight_ne_zero fwDefined_rapidlyDecreasing_sqrtWeight
        fwInvertible_rapidlyDecreasing_sqrtWeight :
        KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p →L[𝕜]
          KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p) := by
  rw [rapidlyDecreasing_biWeightedForwardShift_positivelyExpansive_iff]
  refine ⟨0, not_bddAbove_pos_set_of_nat_le fun n _ ↦ ?_⟩
  rw [pow_one]
  exact le_mul_of_one_le_right (Nat.cast_nonneg n)
    (Finset.one_le_prod₀ fun i _ ↦ one_le_norm_sqrtWeight i)

variable (𝕜) in
/-- Two-parameter real power weight sequence on $\mathbb{Z}$ given by
$w_j = (|j| + 1)^r$ for $j \ge 1$ and $w_j = (|j| + 1)^{-l}$ for $j \le 0$. -/
noncomputable def asymRpowWeight (l r : ℝ) (j : ℤ) : 𝕜 :=
  algebraMap ℝ 𝕜 (if 1 ≤ j then (|(j : ℝ)| + 1) ^ r else (|(j : ℝ)| + 1) ^ (-l))

/-- Evaluation of `asymRpowWeight` on positive indices $j \ge 1$. -/
theorem asymRpowWeight_of_one_le (l r : ℝ) {j : ℤ} (hj : 1 ≤ j) :
    asymRpowWeight 𝕜 l r j = algebraMap ℝ 𝕜 ((|(j : ℝ)| + 1) ^ r) := by
  simp [asymRpowWeight, hj]

/-- Evaluation of `asymRpowWeight` on nonpositive indices $j \le 0$. -/
theorem asymRpowWeight_of_nonpos (l r : ℝ) {j : ℤ} (hj : j ≤ 0) :
    asymRpowWeight 𝕜 l r j = algebraMap ℝ 𝕜 ((|(j : ℝ)| + 1) ^ (-l)) := by
  rw [asymRpowWeight, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Norm of `asymRpowWeight` on positive indices $j \ge 1$. -/
theorem norm_asymRpowWeight_of_one_le (l r : ℝ) {j : ℤ} (hj : 1 ≤ j) :
    ‖asymRpowWeight 𝕜 l r j‖ = (|(j : ℝ)| + 1) ^ r := by
  rw [asymRpowWeight_of_one_le l r hj, RCLike.norm_ofReal,
    abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]

/-- Norm of `asymRpowWeight` on nonpositive indices $j \le 0$. -/
theorem norm_asymRpowWeight_of_nonpos (l r : ℝ) {j : ℤ} (hj : j ≤ 0) :
    ‖asymRpowWeight 𝕜 l r j‖ = (|(j : ℝ)| + 1) ^ (-l) := by
  rw [asymRpowWeight_of_nonpos l r hj, RCLike.norm_ofReal,
    abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]

/-- Every value of `asymRpowWeight 𝕜 l r` is nonzero. -/
theorem asymRpowWeight_ne_zero (l r : ℝ) (j : ℤ) : asymRpowWeight 𝕜 l r j ≠ 0 :=
  RCLike.ofReal_ne_zero.mpr (by split_ifs <;> positivity)

private lemma one_lt_norm_asymRpowWeight_of_one_le {l r : ℝ} (hr : 0 < r) {j : ℤ} (hj : 1 ≤ j) :
    1 < ‖asymRpowWeight 𝕜 l r j‖ := by
  rw [norm_asymRpowWeight_of_one_le l r hj]
  have habs : (1 : ℝ) ≤ |(j : ℝ)| := le_trans (by exact_mod_cast hj) (le_abs_self _)
  exact Real.one_lt_rpow (by linarith) hr

private lemma norm_asymRpowWeight_lt_one_of_neg {l r : ℝ} (hl : 0 < l) {j : ℤ} (hj : j ≤ -1) :
    ‖asymRpowWeight 𝕜 l r j‖ < 1 := by
  rw [norm_asymRpowWeight_of_nonpos l r (by omega)]
  have hj1 : (j : ℝ) ≤ -1 := by exact_mod_cast hj
  have habs : (1 : ℝ) ≤ |(j : ℝ)| := by rw [abs_of_nonpos (by linarith)]; linarith
  exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_lt_zero.mpr hl)

/-- `asymRpowWeight 𝕜 l r` defines a continuous bilateral forward shift on $s(\mathbb{Z})$. -/
theorem fwDefined_rapidlyDecreasing_asymRpowWeight (l r : ℝ) :
    KotheSeqSpace.FwDefined KotheSeqSpace.rapidlyDecreasingMatrix (asymRpowWeight 𝕜 l r) := by
  let d : ℕ := max ⌈r⌉₊ ⌈-l⌉₊
  refine fwDefined_rapidlyDecreasing_of_poly_bound (d := d)
    (asymRpowWeight_ne_zero l r) zero_le_one fun j ↦ ?_
  rw [one_mul, ← Real.rpow_natCast]
  have hj1 : 1 ≤ |(j : ℝ)| + 1 := by linarith [abs_nonneg (j : ℝ)]
  by_cases hj : 1 ≤ j
  · rw [norm_asymRpowWeight_of_one_le l r hj]
    exact Real.rpow_le_rpow_of_exponent_le hj1
      ((Nat.le_ceil r).trans (by exact_mod_cast le_max_left ⌈r⌉₊ ⌈-l⌉₊))
  · rw [norm_asymRpowWeight_of_nonpos l r (by omega)]
    exact Real.rpow_le_rpow_of_exponent_le hj1
      ((Nat.le_ceil (-l)).trans (by exact_mod_cast le_max_right ⌈r⌉₊ ⌈-l⌉₊))

/-- `asymRpowWeight 𝕜 l r` defines an invertible bilateral forward shift on $s(\mathbb{Z})$. -/
theorem fwInvertible_rapidlyDecreasing_asymRpowWeight (l r : ℝ) :
    KotheSeqSpace.FwInvertible KotheSeqSpace.rapidlyDecreasingMatrix (asymRpowWeight 𝕜 l r) := by
  let d : ℕ := max ⌈-r⌉₊ ⌈l⌉₊
  refine fwInvertible_rapidlyDecreasing_of_inv_poly_bound (d := d)
    (asymRpowWeight_ne_zero l r) zero_le_one fun j ↦ ?_
  rw [one_mul, ← Real.rpow_natCast]
  have hj0 : 0 ≤ |(j : ℝ)| + 1 := by positivity
  have hj1 : 1 ≤ |(j : ℝ)| + 1 := by linarith [abs_nonneg (j : ℝ)]
  by_cases hj : 1 ≤ j
  · rw [norm_asymRpowWeight_of_one_le l r hj, ← Real.rpow_neg hj0]
    exact Real.rpow_le_rpow_of_exponent_le hj1
      ((Nat.le_ceil (-r)).trans (by exact_mod_cast le_max_left ⌈-r⌉₊ ⌈l⌉₊))
  · rw [norm_asymRpowWeight_of_nonpos l r (by omega), ← Real.rpow_neg hj0, neg_neg]
    exact Real.rpow_le_rpow_of_exponent_le hj1
      ((Nat.le_ceil l).trans (by exact_mod_cast le_max_right ⌈-r⌉₊ ⌈l⌉₊))

/-- For $r > 0$, the bilateral weighted forward shift $F_w$ with weight `asymRpowWeight 𝕜 l r` on
$s(\mathbb{Z})$ is topologically positively expansive. -/
theorem isPositivelyExpansiveCLM_rapidlyDecreasing_asymRpowWeight {l r : ℝ} (hr : 0 < r) {p : ℝ}
    [KotheSeqSpace.ValidParams KotheSeqSpace.rapidlyDecreasingMatrix p] :
    Dynamics.IsPositivelyExpansiveCLM
      (KotheSeqSpace.biWeightedForwardShiftCLE (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := p)
        (asymRpowWeight 𝕜 l r) (asymRpowWeight_ne_zero l r)
        (fwDefined_rapidlyDecreasing_asymRpowWeight l r)
        (fwInvertible_rapidlyDecreasing_asymRpowWeight l r) :
        KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p →L[𝕜]
          KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p) := by
  rw [rapidlyDecreasing_biWeightedForwardShift_positivelyExpansive_iff]
  refine ⟨0, not_bddAbove_pos_set_of_nat_le fun n _ ↦ ?_⟩
  rw [pow_one]
  exact le_mul_of_one_le_right (Nat.cast_nonneg n) (Finset.one_le_prod₀ fun i hi ↦
    (one_lt_norm_asymRpowWeight_of_one_le hr (Finset.mem_Icc.mp hi).1).le)

/-- For $l > 0$, the inverse $F_w^{-1}$ of the bilateral weighted forward shift with weight
`asymRpowWeight 𝕜 l r` on $s(\mathbb{Z})$ is topologically positively expansive. -/
theorem isPositivelyExpansiveCLM_rapidlyDecreasing_asymRpowWeight_symm {l r : ℝ} (hl : 0 < l)
    {p : ℝ} [KotheSeqSpace.ValidParams KotheSeqSpace.rapidlyDecreasingMatrix p] :
    Dynamics.IsPositivelyExpansiveCLM
      ((KotheSeqSpace.biWeightedForwardShiftCLE (A := KotheSeqSpace.rapidlyDecreasingMatrix)
        (p := p) (asymRpowWeight 𝕜 l r) (asymRpowWeight_ne_zero l r)
        (fwDefined_rapidlyDecreasing_asymRpowWeight l r)
        (fwInvertible_rapidlyDecreasing_asymRpowWeight l r)).symm :
        KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p →L[𝕜]
          KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p) := by
  rw [rapidlyDecreasing_biWeightedForwardShift_symm_positivelyExpansive_iff]
  refine ⟨0, not_bddAbove_pos_set_of_nat_le fun n _ ↦ ?_⟩
  rw [pow_one, le_div_iff₀ (Finset.prod_pos fun i _ ↦
    norm_pos_iff.mpr (asymRpowWeight_ne_zero l r i))]
  exact mul_le_of_le_one_right (Nat.cast_nonneg n)
    (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦
      (norm_asymRpowWeight_lt_one_of_neg hl (Finset.mem_Icc.mp hi).2).le)

/-- For $l > 0$ and $r > 0$, both the bilateral weighted forward shift $F_w$ with weight
`asymRpowWeight 𝕜 l r` and its inverse $F_w^{-1}$ on $s(\mathbb{Z})$ are simultaneously
topologically positively expansive. -/
theorem isPositivelyExpansiveCLM_rapidlyDecreasing_asymRpowWeight_and_symm {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) {p : ℝ}
    [KotheSeqSpace.ValidParams KotheSeqSpace.rapidlyDecreasingMatrix p] :
    let F_w := KotheSeqSpace.biWeightedForwardShiftCLE
      (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := p) (asymRpowWeight 𝕜 l r)
      (asymRpowWeight_ne_zero l r) (fwDefined_rapidlyDecreasing_asymRpowWeight l r)
      (fwInvertible_rapidlyDecreasing_asymRpowWeight l r)
    Dynamics.IsPositivelyExpansiveCLM
        (F_w : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p →L[𝕜]
          KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p) ∧
      Dynamics.IsPositivelyExpansiveCLM
        (F_w.symm : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p →L[𝕜]
          KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix p) :=
  ⟨isPositivelyExpansiveCLM_rapidlyDecreasing_asymRpowWeight hr,
    isPositivelyExpansiveCLM_rapidlyDecreasing_asymRpowWeight_symm hl⟩

end RapidlyDecreasingExamples

/-! ### Section 5: Weighted $\ell^p(\mathbb{Z}, v)$ and $c_0(\mathbb{Z}, v)$ Spaces -/

section WeightedLpAndC0

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Constant-column Köthe matrix $A_{j,k} = v_j$ associated to a strictly positive weight sequence
$v : \mathbb{Z} \to \mathbb{R}$, realizing the Banach spaces $\ell^p(\mathbb{Z}, v)$ ($1 \le p <
\infty$) and $c_0(\mathbb{Z}, v)$ ($p = 0$). -/
def posWeightMatrix (v : ℤ → ℝ) (j : ℤ) (_ : ℕ) : ℝ := v j

@[simp, grind =]
theorem posWeightMatrix_apply (v : ℤ → ℝ) (j : ℤ) (k : ℕ) :
    posWeightMatrix v j k = v j := by rfl

/-- When $v_j > 0$ for all $j \in \mathbb{Z}$, `posWeightMatrix v` is a Köthe matrix on
$\mathbb{Z}$. -/
theorem isKotheMatrix_posWeightMatrix {v : ℤ → ℝ} (hv : ∀ j : ℤ, 0 < v j) :
    KotheSeqSpace.IsKotheMatrix (posWeightMatrix v) :=
  ⟨fun j _ ↦ (hv j).le, fun _ _ _ _ ↦ le_rfl, fun j ↦ ⟨0, hv j⟩⟩

/-- On $\ell^p(\mathbb{Z}, v)$ / $c_0(\mathbb{Z}, v)$ ($v_j > 0$), a nonzero weight sequence $w$
satisfies `FwDefined (posWeightMatrix v) w` if and only if
$\sup_{j \in \mathbb{Z}} \frac{v_{j+1}}{v_j} \|w_j\| < \infty$. -/
theorem fwDefined_posWeightMatrix_iff {v : ℤ → ℝ} (hv : ∀ j : ℤ, 0 < v j)
    {w : ℤ → 𝕜} (hw : ∀ j : ℤ, w j ≠ 0) :
    KotheSeqSpace.FwDefined (posWeightMatrix v) w ↔
      BddAbove (Set.range fun j : ℤ ↦ v (j + 1) / v j * ‖w j‖) := by
  rw [KotheSeqSpace.fwDefined_iff_exists_le (isKotheMatrix_posWeightMatrix hv).nonneg hw]
  simp only [posWeightMatrix_apply]
  constructor
  · intro h
    obtain ⟨_, C, _, hle⟩ := h 0
    refine ⟨C, ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [div_mul_eq_mul_div, div_le_iff₀ (hv j)]
    exact hle j
  · rintro ⟨C, hC⟩ _
    refine ⟨0, max C 0, le_max_right _ _, fun j ↦ ?_⟩
    have hj : v (j + 1) / v j * ‖w j‖ ≤ max C 0 := (hC ⟨j, rfl⟩).trans (le_max_left _ _)
    rwa [div_mul_eq_mul_div, div_le_iff₀ (hv j)] at hj

/-- On $\ell^p(\mathbb{Z}, v)$ / $c_0(\mathbb{Z}, v)$ ($v_j > 0$), a nonzero weight sequence $w$
satisfies `FwInvertible (posWeightMatrix v) w` if and only if
$\inf_{j \in \mathbb{Z}} \frac{v_{j+1}}{v_j} \|w_j\| > 0$. -/
theorem fwInvertible_posWeightMatrix_iff {v : ℤ → ℝ} (hv : ∀ j : ℤ, 0 < v j)
    {w : ℤ → 𝕜} (hw : ∀ j : ℤ, w j ≠ 0) :
    KotheSeqSpace.FwInvertible (posWeightMatrix v) w ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ j : ℤ, δ ≤ v (j + 1) / v j * ‖w j‖ := by
  rw [KotheSeqSpace.fwInvertible_iff_bwDefined_inv (isKotheMatrix_posWeightMatrix hv).nonneg hw,
    KotheSeqSpace.bwDefined_iff_exists_le (isKotheMatrix_posWeightMatrix hv).nonneg
      (fun j ↦ inv_ne_zero (hw (j - 1)))]
  simp only [posWeightMatrix_apply, norm_inv, add_sub_cancel_right]
  constructor
  · intro h
    obtain ⟨_, C, hC, hle⟩ := h 0
    have hCpos : 0 < C := by
      have h0 := hle 0
      have hpos : 0 < v 0 * ‖w 0‖⁻¹ := mul_pos (hv 0) (inv_pos.mpr (norm_pos_iff.mpr (hw 0)))
      by_contra! hle0
      have hC0 : C = 0 := le_antisymm hle0 hC
      rw [hC0, zero_mul] at h0
      linarith
    refine ⟨C⁻¹, inv_pos.mpr hCpos, fun j ↦ ?_⟩
    have hj := hle j
    have hw_pos : 0 < ‖w j‖ := norm_pos_iff.mpr (hw j)
    rw [div_mul_eq_mul_div, le_div_iff₀ (hv j)]
    calc C⁻¹ * v j = C⁻¹ * (v j * ‖w j‖⁻¹ * ‖w j‖) := by rw [inv_mul_cancel_right₀ hw_pos.ne']
      _ ≤ C⁻¹ * ((C * v (j + 1)) * ‖w j‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj hw_pos.le) (inv_nonneg.mpr hC)
      _ = v (j + 1) * ‖w j‖ := by rw [← mul_assoc, inv_mul_cancel_left₀ hCpos.ne']
  · rintro ⟨δ, hδ, hle⟩ _
    refine ⟨0, δ⁻¹, inv_nonneg.mpr hδ.le, fun j ↦ ?_⟩
    have hj := hle j
    have hw_pos : 0 < ‖w j‖ := norm_pos_iff.mpr (hw j)
    rw [div_mul_eq_mul_div, le_div_iff₀ (hv j)] at hj
    calc v j * ‖w j‖⁻¹ ≤ (δ⁻¹ * (v (j + 1) * ‖w j‖)) * ‖w j‖⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hw_pos.le)
          exact (le_inv_mul_iff₀ hδ).mpr (by linarith)
      _ = δ⁻¹ * v (j + 1) := by rw [mul_assoc, mul_inv_cancel_right₀ hw_pos.ne']

/-- Characterization of topological positive expansivity for $F_w$ on $\ell^p(\mathbb{Z}, v)$ /
$c_0(\mathbb{Z}, v)$ (`KotheSeqSpace 𝕜 (posWeightMatrix v) p`): since $v_1 > 0$ is a fixed scalar,
$F_w$ is topologically positively expansive iff
$\sup_{n \ge 1} (v_{n+1} \prod_{i=1}^n \|w_i\|) = \infty$. -/
theorem posWeightMatrix_biWeightedForwardShift_positivelyExpansive_iff
    (v : ℤ → ℝ) (p : ℝ) [KotheSeqSpace.ValidParams (posWeightMatrix v) p]
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hFw : KotheSeqSpace.FwDefined (posWeightMatrix v) w)
    (hInv : KotheSeqSpace.FwInvertible (posWeightMatrix v) w) :
    Dynamics.IsPositivelyExpansiveCLM
        (KotheSeqSpace.biWeightedForwardShiftCLE (A := posWeightMatrix v) (p := p) w hw hFw hInv :
          KotheSeqSpace 𝕜 (posWeightMatrix v) p →L[𝕜] KotheSeqSpace 𝕜 (posWeightMatrix v) p) ↔
      ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
        val = v ((n : ℤ) + 1) * ∏ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖w i‖} := by
  rw [kotheBiWeightedForwardShift_positivelyExpansive_iff w hw hFw hInv]
  simp only [posWeightMatrix_apply, exists_const]

/-- Characterization of topological positive expansivity for $F_w^{-1}$ on $\ell^p(\mathbb{Z}, v)$ /
$c_0(\mathbb{Z}, v)$: $F_w^{-1}$ is topologically positively expansive iff
$\sup_{n \ge 1} (v_{-n+1} / \prod_{i=-n+1}^0 \|w_i\|) = \infty$. -/
theorem posWeightMatrix_biWeightedForwardShift_symm_positivelyExpansive_iff
    (v : ℤ → ℝ) (p : ℝ) [KotheSeqSpace.ValidParams (posWeightMatrix v) p]
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hFw : KotheSeqSpace.FwDefined (posWeightMatrix v) w)
    (hInv : KotheSeqSpace.FwInvertible (posWeightMatrix v) w) :
    Dynamics.IsPositivelyExpansiveCLM
        ((KotheSeqSpace.biWeightedForwardShiftCLE
          (A := posWeightMatrix v) (p := p) w hw hFw hInv).symm :
          KotheSeqSpace 𝕜 (posWeightMatrix v) p →L[𝕜] KotheSeqSpace 𝕜 (posWeightMatrix v) p) ↔
      ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
        val = v (-(n : ℤ) + 1) / ∏ i ∈ Finset.Icc (-(n : ℤ) + 1) 0, ‖w i‖} := by
  rw [kotheBiWeightedForwardShift_symm_positivelyExpansive_iff w hw hFw hInv]
  simp only [posWeightMatrix_apply, exists_const]

/-- Characterization of topological expansivity for $F_w$ on $\ell^p(\mathbb{Z}, v)$ /
$c_0(\mathbb{Z}, v)$ (`KotheSeqSpace 𝕜 (posWeightMatrix v) p`). -/
theorem posWeightMatrix_biWeightedForwardShift_expansive_iff
    (v : ℤ → ℝ) (p : ℝ) [KotheSeqSpace.ValidParams (posWeightMatrix v) p]
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hFw : KotheSeqSpace.FwDefined (posWeightMatrix v) w)
    (hInv : KotheSeqSpace.FwInvertible (posWeightMatrix v) w) :
    Dynamics.IsExpansiveCLM
        (KotheSeqSpace.biWeightedForwardShiftCLE (A := posWeightMatrix v) (p := p) w hw hFw hInv) ↔
      ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
        val = v ((n : ℤ) + 1) * ∏ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖w i‖} ∨
      ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
        val = v (-(n : ℤ) + 1) / ∏ i ∈ Finset.Icc (-(n : ℤ) + 1) 0, ‖w i‖} := by
  rw [kotheBiWeightedForwardShift_expansive_iff w hw hFw hInv]
  simp only [posWeightMatrix_apply, exists_const]

end WeightedLpAndC0

end Papers.arxiv_2403_02843
