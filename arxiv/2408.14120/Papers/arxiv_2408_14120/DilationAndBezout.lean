module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Cristina Câmara, Jonathan R. Partington,
   "Kernels of paired operators and their adjoints", arXiv:2408.14120 (v2),
   https://arxiv.org/abs/2408.14120. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14120.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Toeplitz Dilations, Symmetries, Invertible-Symbol Equivalences, and Bézout Isomorphism

Establishes the Toeplitz and dual Toeplitz dilation compressions, Hilbert-space adjoint and
conjugation symmetries, normal-type equivalences and kernel isomorphisms for invertible symbols, and
the canonical linear mapping $\mathcal{J} : \ker \Sigma_{a,b} \to \ker S_{a,b}$ together with its
Bézout isomorphism.

## Main declarations

- Abstract paired operators and equivalences: `Papers.arxiv_2408_14120.abstractPairedOp`,
  `Papers.arxiv_2408_14120.abstractTransposedPairedOp`,
  `Papers.arxiv_2408_14120.abstractTransposedPairedOp_eq_factorization`,
  `Papers.arxiv_2408_14120.abstractTransposedPairedOp_eq_comm_factorization`.
- Toeplitz dilation compressions: `Papers.arxiv_2408_14120.toeplitz_eq_comp_pairedOp`,
  `Papers.arxiv_2408_14120.toeplitz_eq_comp_transposedPairedOp`,
  `Papers.arxiv_2408_14120.dualToeplitz_eq_comp_transposedPairedOp`.
- Adjoint and conjugation symmetries: `Papers.arxiv_2408_14120.adjoint_pairedOp`,
  `Papers.arxiv_2408_14120.adjoint_transposedPairedOp`, `Papers.arxiv_2408_14120.l2ConjFlip`,
  `Papers.arxiv_2408_14120.star_pairedOp_apply`.
- Invertible-symbol equivalences:
  `Papers.arxiv_2408_14120.exists_units_transposedPairedOp_eq_comp_pairedOp`,
  `Papers.arxiv_2408_14120.kerPairedEquivKerToeplitz`,
  `Papers.arxiv_2408_14120.kerTransposedEquivKerToeplitz`,
  `Papers.arxiv_2408_14120.kerTransposedEquivKerPaired`.
- Transposed-to-paired kernel map, Bézout isomorphism, symbol uniqueness, product defect formulas,
  and outer transposed-kernel witnesses:
  `Papers.arxiv_2408_14120.transposedToPairedKerMap`,
  `Papers.arxiv_2408_14120.transposedToPairedKerMap_injective`,
  `Papers.arxiv_2408_14120.transposedToPairedKerEquiv`,
  `Papers.arxiv_2408_14120.smul_ker_transposedPairedOp_eq_ker_pairedOp`,
  `Papers.arxiv_2408_14120.pairedOp_eq_zero_iff`,
  `Papers.arxiv_2408_14120.transposedPairedOp_eq_zero_iff`,
  `Papers.arxiv_2408_14120.pairedOp_eq_pairedOp_iff`,
  `Papers.arxiv_2408_14120.transposedPairedOp_eq_transposedPairedOp_iff`,
  `Papers.arxiv_2408_14120.pairedOp_comp_sub_pairedOp_mul`,
  `Papers.arxiv_2408_14120.transposedPairedOp_comp_sub_transposedPairedOp_mul`,
  `Papers.arxiv_2408_14120.exists_coanalyticOuter_of_ker_transposedPairedOp_ne_bot`,
  `Papers.arxiv_2408_14120.exists_outer_of_ker_transposedPairedOp_ne_bot`.

## Source correspondence

- M. Cristina Câmara and Jonathan R. Partington, *Kernels of paired operators and their adjoints*,
  `arXiv:2408.14120v2` (`main.tex`):
  - Section 1 (`\label{1.5}`–`\label{1.9}`, lines 180–186): `abstractPairedOp`,
    `abstractTransposedPairedOp`, `abstractTransposedPairedOp_eq_factorization`,
    `abstractTransposedPairedOp_eq_comm_factorization`, `toeplitz_eq_comp_pairedOp`,
    `toeplitz_eq_comp_transposedPairedOp`, `kerPairedEquivKerToeplitz`,
    `kerTransposedEquivKerToeplitz`, `kerTransposedEquivKerPaired`.
  - Section 2 (lines 204–219):
    `exists_units_transposedPairedOp_eq_comp_pairedOp`, `adjoint_pairedOp`,
    `adjoint_transposedPairedOp`, `star_pairedOp_apply`, `pairedOp_eq_zero_iff`,
    `transposedPairedOp_eq_zero_iff`, `pairedOp_eq_pairedOp_iff`,
    `transposedPairedOp_eq_transposedPairedOp_iff`, `pairedOp_comp_sub_pairedOp_mul`,
    `transposedPairedOp_comp_sub_transposedPairedOp_mul`, `transposedToPairedKerMap`,
    `transposedToPairedKerMap_injective`, `transposedToPairedKerEquiv`,
    `smul_ker_transposedPairedOp_eq_ker_pairedOp`.
  - Section 4:
    `exists_coanalyticOuter_of_ker_transposedPairedOp_ne_bot`,
    `exists_outer_of_ker_transposedPairedOp_ne_bot`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_14120

open Filter MeasureTheory Submodule TauCeti CircleHardy ContinuousLinearMap
open scoped ENNReal ComplexConjugate

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT

/-! ### 0. Abstract Banach-Space Paired Operators and Algebraic Factorizations -/

section AbstractPairedOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The abstract paired operator $S_{A,B} = A P + B (I - P)$ associated with bounded linear
operators $A, B \in \mathcal{L}(E)$ and an idempotent $P \in \mathcal{L}(E)$. -/
def abstractPairedOp (A B P : E →L[ℂ] E) : E →L[ℂ] E :=
  A ∘L P + B ∘L (ContinuousLinearMap.id ℂ E - P)

/-- Explicit operator formula for `abstractPairedOp`. -/
theorem abstractPairedOp_def (A B P : E →L[ℂ] E) :
    abstractPairedOp A B P = A ∘L P + B ∘L (ContinuousLinearMap.id ℂ E - P) := (rfl)

/-- Pointwise evaluation of `abstractPairedOp`. -/
@[simp] theorem abstractPairedOp_apply (A B P : E →L[ℂ] E) (x : E) :
    abstractPairedOp A B P x = A (P x) + B (x - P x) := by
  simp [abstractPairedOp_def]

/-- The abstract transposed paired operator $\Sigma_{A,B} = P A + (I - P) B$ associated with
bounded linear operators $A, B \in \mathcal{L}(E)$ and an idempotent $P \in \mathcal{L}(E)$. -/
def abstractTransposedPairedOp (A B P : E →L[ℂ] E) : E →L[ℂ] E :=
  P ∘L A + (ContinuousLinearMap.id ℂ E - P) ∘L B

/-- Explicit operator formula for `abstractTransposedPairedOp`. -/
theorem abstractTransposedPairedOp_def (A B P : E →L[ℂ] E) :
    abstractTransposedPairedOp A B P = P ∘L A + (ContinuousLinearMap.id ℂ E - P) ∘L B := (rfl)

/-- Pointwise evaluation of `abstractTransposedPairedOp`. -/
@[simp] theorem abstractTransposedPairedOp_apply (A B P : E →L[ℂ] E) (x : E) :
    abstractTransposedPairedOp A B P x = P (A x) + (B x - P (B x)) := by
  simp [abstractTransposedPairedOp_def]

/-- Unipotent invertibility of $I + P X (I - P)$ when $P^2 = P$. -/
theorem isUnit_id_add_proj_mul_compl {P : E →L[ℂ] E} (hP : P ∘L P = P) (X : E →L[ℂ] E) :
    IsUnit (ContinuousLinearMap.id ℂ E + P ∘L X ∘L (ContinuousLinearMap.id ℂ E - P)) := by
  let Q := ContinuousLinearMap.id ℂ E - P
  have hQP (z : E) : Q (P z) = 0 := by
    have hpz : P (P z) = P z := congrArg (fun T : E →L[ℂ] E ↦ T z) hP
    simp [Q, hpz]
  refine ⟨⟨ContinuousLinearMap.id ℂ E + P ∘L X ∘L Q,
    ContinuousLinearMap.id ℂ E - P ∘L X ∘L Q, ?_, ?_⟩, rfl⟩
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, add_apply, sub_apply,
      ContinuousLinearMap.id_apply, one_apply_eq_self, map_sub, hQP, map_zero]
    abel
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, add_apply, sub_apply,
      ContinuousLinearMap.id_apply, one_apply_eq_self, map_add, hQP, map_zero]
    abel

/-- Unipotent invertibility of $I - (I - P) X P$ when $P^2 = P$. -/
theorem isUnit_id_sub_compl_mul_proj {P : E →L[ℂ] E} (hP : P ∘L P = P) (X : E →L[ℂ] E) :
    IsUnit (ContinuousLinearMap.id ℂ E - (ContinuousLinearMap.id ℂ E - P) ∘L X ∘L P) := by
  let Q := ContinuousLinearMap.id ℂ E - P
  have hPQ (z : E) : P (Q z) = 0 := by
    have hpz : P (P z) = P z := congrArg (fun T : E →L[ℂ] E ↦ T z) hP
    simp [Q, hpz]
  refine ⟨⟨ContinuousLinearMap.id ℂ E - Q ∘L X ∘L P,
    ContinuousLinearMap.id ℂ E + Q ∘L X ∘L P, ?_, ?_⟩, rfl⟩
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, add_apply, sub_apply,
      ContinuousLinearMap.id_apply, one_apply_eq_self, map_add, hPQ, map_zero]
    abel
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, add_apply, sub_apply,
      ContinuousLinearMap.id_apply, one_apply_eq_self, map_sub, hPQ, map_zero]
    abel

/-- Normal-type equivalence factorization relating `abstractTransposedPairedOp A B P` to
`abstractPairedOp (B⁻¹) (A⁻¹) P` via invertible operators when $P^2 = P$ and $A, B$ are units. -/
theorem abstractTransposedPairedOp_eq_factorization (A B : (E →L[ℂ] E)ˣ) {P : E →L[ℂ] E}
    (hP : P ∘L P = P) :
    let Q := ContinuousLinearMap.id ℂ E - P
    abstractTransposedPairedOp (A : E →L[ℂ] E) (B : E →L[ℂ] E) P =
      ((ContinuousLinearMap.id ℂ E + P ∘L (A : E →L[ℂ] E) ∘L (↑B⁻¹ : E →L[ℂ] E) ∘L Q) ∘L
        (A : E →L[ℂ] E)) ∘L
      abstractPairedOp (↑B⁻¹ : E →L[ℂ] E) (↑A⁻¹ : E →L[ℂ] E) P ∘L
      ((ContinuousLinearMap.id ℂ E - Q ∘L (A : E →L[ℂ] E) ∘L (↑B⁻¹ : E →L[ℂ] E) ∘L P) ∘L
        (B : E →L[ℂ] E)) := by
  intro Q
  have hPid (x : E) : P (P x) = P x := congrArg (fun T : E →L[ℂ] E ↦ T x) hP
  have hPQ (x : E) : P (Q x) = 0 := by simp [Q, hPid]
  have hQQ (x : E) : Q (Q x) = Q x := by simp [Q, hPid]
  have hAA (x : E) : (A : E →L[ℂ] E) ((↑A⁻¹ : E →L[ℂ] E) x) = x :=
    congrArg (fun T : E →L[ℂ] E ↦ T x) A.mul_inv
  have hBB (x : E) : (↑B⁻¹ : E →L[ℂ] E) ((B : E →L[ℂ] E) x) = x :=
    congrArg (fun T : E →L[ℂ] E ↦ T x) B.inv_mul
  refine ContinuousLinearMap.ext fun x ↦ ?_
  let y := ((ContinuousLinearMap.id ℂ E - Q ∘L (A : E →L[ℂ] E) ∘L (↑B⁻¹ : E →L[ℂ] E) ∘L P) ∘L
    (B : E →L[ℂ] E)) x
  have hstep1 :
      abstractPairedOp (↑B⁻¹ : E →L[ℂ] E) (↑A⁻¹ : E →L[ℂ] E) P y =
        (↑B⁻¹ : E →L[ℂ] E) (P ((B : E →L[ℂ] E) x)) +
          (↑A⁻¹ : E →L[ℂ] E) (Q ((B : E →L[ℂ] E) x) -
            Q ((A : E →L[ℂ] E) ((↑B⁻¹ : E →L[ℂ] E) (P ((B : E →L[ℂ] E) x))))) := by
    rw [abstractPairedOp_def]
    change (↑B⁻¹ : E →L[ℂ] E) (P ((B : E →L[ℂ] E) x -
        Q ((A : E →L[ℂ] E) ((↑B⁻¹ : E →L[ℂ] E) (P ((B : E →L[ℂ] E) x)))))) +
      (↑A⁻¹ : E →L[ℂ] E) (Q ((B : E →L[ℂ] E) x -
        Q ((A : E →L[ℂ] E) ((↑B⁻¹ : E →L[ℂ] E) (P ((B : E →L[ℂ] E) x)))))) = _
    rw [map_sub, hPQ, sub_zero, map_sub, hQQ]
  symm
  change (ContinuousLinearMap.id ℂ E + P ∘L (A : E →L[ℂ] E) ∘L (↑B⁻¹ : E →L[ℂ] E) ∘L Q)
    ((A : E →L[ℂ] E) (abstractPairedOp (↑B⁻¹ : E →L[ℂ] E) (↑A⁻¹ : E →L[ℂ] E) P y)) = _
  rw [hstep1, map_add, hAA, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    map_add, map_sub, hQQ, hQQ]
  have hTarget :
      abstractTransposedPairedOp (A : E →L[ℂ] E) (B : E →L[ℂ] E) P x =
        P ((A : E →L[ℂ] E) ((↑B⁻¹ : E →L[ℂ] E) (P ((B : E →L[ℂ] E) x) + Q ((B : E →L[ℂ] E) x)))) +
          Q ((B : E →L[ℂ] E) x) := by
    have hPQsum : P ((B : E →L[ℂ] E) x) + Q ((B : E →L[ℂ] E) x) = (B : E →L[ℂ] E) x := by
      simp [Q]
    rw [hPQsum, hBB]
    simp [Q, abstractTransposedPairedOp_apply]
  rw [hTarget]
  simp only [Q, sub_apply, ContinuousLinearMap.id_apply, map_add, map_sub]
  abel

/-- Commuting-operator equivalence factorization relating `abstractTransposedPairedOp A B P`
directly to `abstractPairedOp A B P` when $P^2 = P$, $B$ is invertible, and $A B = B A$. -/
theorem abstractTransposedPairedOp_eq_comm_factorization (A : E →L[ℂ] E) (B : (E →L[ℂ] E)ˣ)
    {P : E →L[ℂ] E} (hP : P ∘L P = P) (hcomm : Commute A (B : E →L[ℂ] E)) :
    let Q := ContinuousLinearMap.id ℂ E - P
    abstractTransposedPairedOp A (B : E →L[ℂ] E) P =
      ((ContinuousLinearMap.id ℂ E + P ∘L A ∘L (↑B⁻¹ : E →L[ℂ] E) ∘L Q) ∘L (↑B⁻¹ : E →L[ℂ] E)) ∘L
      abstractPairedOp A (B : E →L[ℂ] E) P ∘L
      ((ContinuousLinearMap.id ℂ E - Q ∘L A ∘L (↑B⁻¹ : E →L[ℂ] E) ∘L P) ∘L (B : E →L[ℂ] E)) := by
  intro Q
  have hPid (x : E) : P (P x) = P x := congrArg (fun T : E →L[ℂ] E ↦ T x) hP
  have hPQ (x : E) : P (Q x) = 0 := by simp [Q, hPid]
  have hQQ (x : E) : Q (Q x) = Q x := by simp [Q, hPid]
  have hBinvA : (↑B⁻¹ : E →L[ℂ] E) ∘L A = A ∘L (↑B⁻¹ : E →L[ℂ] E) := by
    have h1 : (↑B⁻¹ : E →L[ℂ] E) * A * (B : E →L[ℂ] E) = A := by
      rw [mul_assoc, hcomm.eq, ← mul_assoc, Units.inv_mul, one_mul]
    have h2 := congrArg (· * (↑B⁻¹ : E →L[ℂ] E)) h1
    rwa [mul_assoc, Units.mul_inv, mul_one] at h2
  have hBAx (x : E) : (↑B⁻¹ : E →L[ℂ] E) (A x) = A ((↑B⁻¹ : E →L[ℂ] E) x) :=
    congrArg (fun T : E →L[ℂ] E ↦ T x) hBinvA
  have hBB (x : E) : (↑B⁻¹ : E →L[ℂ] E) ((B : E →L[ℂ] E) x) = x :=
    congrArg (fun T : E →L[ℂ] E ↦ T x) B.inv_mul
  refine ContinuousLinearMap.ext fun x ↦ ?_
  let y := ((ContinuousLinearMap.id ℂ E - Q ∘L A ∘L (↑B⁻¹ : E →L[ℂ] E) ∘L P) ∘L
    (B : E →L[ℂ] E)) x
  have hstep1 :
      abstractPairedOp A (B : E →L[ℂ] E) P y =
        A (P ((B : E →L[ℂ] E) x)) +
          (B : E →L[ℂ] E) (Q ((B : E →L[ℂ] E) x) -
            Q (A ((↑B⁻¹ : E →L[ℂ] E) (P ((B : E →L[ℂ] E) x))))) := by
    rw [abstractPairedOp_def]
    change A (P ((B : E →L[ℂ] E) x - Q (A ((↑B⁻¹ : E →L[ℂ] E) (P ((B : E →L[ℂ] E) x)))))) +
      (B : E →L[ℂ] E) (Q ((B : E →L[ℂ] E) x -
        Q (A ((↑B⁻¹ : E →L[ℂ] E) (P ((B : E →L[ℂ] E) x)))))) = _
    rw [map_sub, hPQ, sub_zero, map_sub, hQQ]
  symm
  change (ContinuousLinearMap.id ℂ E + P ∘L A ∘L (↑B⁻¹ : E →L[ℂ] E) ∘L Q)
    ((↑B⁻¹ : E →L[ℂ] E) (abstractPairedOp A (B : E →L[ℂ] E) P y)) = _
  rw [hstep1, map_add, hBB, hBAx, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    map_add, map_sub, hQQ, hQQ]
  have hTarget :
      abstractTransposedPairedOp A (B : E →L[ℂ] E) P x =
        P (A ((↑B⁻¹ : E →L[ℂ] E) (P ((B : E →L[ℂ] E) x) + Q ((B : E →L[ℂ] E) x)))) +
          Q ((B : E →L[ℂ] E) x) := by
    have hPQsum : P ((B : E →L[ℂ] E) x) + Q ((B : E →L[ℂ] E) x) = (B : E →L[ℂ] E) x := by
      simp [Q]
    rw [hPQsum, hBB]
    simp [Q, abstractTransposedPairedOp_apply]
  rw [hTarget]
  simp only [Q, sub_apply, ContinuousLinearMap.id_apply, map_add, map_sub]
  abel

end AbstractPairedOperators

/-- Agreement of `pairedOp a b` with `abstractPairedOp` for $P = P^+$. -/
theorem pairedOp_eq_abstractPairedOp (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    pairedOp a b = abstractPairedOp (Lp.multiplicationOperator (E := ℂ) a)
      (Lp.multiplicationOperator (E := ℂ) b) hardySubmodule.starProjection := by
  have hQ : ContinuousLinearMap.id ℂ L2T - hardySubmodule.starProjection =
      hardySubmoduleᗮ.starProjection :=
    sub_eq_of_eq_add' id_eq_starProjection_add.symm
  rw [abstractPairedOp_def, hQ, pairedOp_def]

/-- Agreement of `transposedPairedOp a b` with `abstractTransposedPairedOp` for $P = P^+$. -/
theorem transposedPairedOp_eq_abstractTransposedPairedOp
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    transposedPairedOp a b = abstractTransposedPairedOp (Lp.multiplicationOperator (E := ℂ) a)
      (Lp.multiplicationOperator (E := ℂ) b) hardySubmodule.starProjection := by
  have hQ : ContinuousLinearMap.id ℂ L2T - hardySubmodule.starProjection =
      hardySubmoduleᗮ.starProjection :=
    sub_eq_of_eq_add' id_eq_starProjection_add.symm
  rw [abstractTransposedPairedOp_def, hQ, transposedPairedOp_def]

/-! ### 1. Toeplitz Dilations, Adjoints, and Conjugation Symmetry -/

/-- Compression of $S_{a,b}$ to $H^2_+$ recovers the Toeplitz operator $T_a$. -/
theorem toeplitz_eq_comp_pairedOp (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    hardySubmodule.orthogonalProjectionOnto ∘L pairedOp a b ∘L hardySubmodule.subtypeL =
      toeplitz a := by
  ext f : 2
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    pairedOp_apply_of_mem_hardySubmodule a b f.property, coe_toeplitz_apply]
  rfl

/-- Compression of $\Sigma_{a,b}$ to $H^2_+$ recovers the Toeplitz operator $T_a$. -/
theorem toeplitz_eq_comp_transposedPairedOp (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    hardySubmodule.orthogonalProjectionOnto ∘L transposedPairedOp a b ∘L hardySubmodule.subtypeL =
      toeplitz a := by
  ext f : 2
  have h0 : hardySubmodule.starProjection (hardySubmoduleᗮ.starProjection (b • (f : L2T))) = 0 :=
    starProjection_eq_zero_iff.mpr (Submodule.starProjection_apply_mem _ _)
  have h1 : hardySubmodule.starProjection (hardySubmodule.starProjection (a • (f : L2T))) =
      hardySubmodule.starProjection (a • (f : L2T)) :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  change hardySubmodule.starProjection (transposedPairedOp a b (f : L2T)) =
    (toeplitz a f : L2T)
  rw [transposedPairedOp_apply, map_add, h1, h0, add_zero, coe_toeplitz_apply]

/-- Compression of $\Sigma_{a,b}$ to $H^2_-$ recovers the dual Toeplitz operator $\widetilde T_b$.
-/
theorem dualToeplitz_eq_comp_transposedPairedOp
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    hardySubmoduleᗮ.orthogonalProjectionOnto ∘L transposedPairedOp a b ∘L
      hardySubmoduleᗮ.subtypeL = dualToeplitz b := by
  ext f : 2
  have h0 : hardySubmoduleᗮ.starProjection (hardySubmodule.starProjection (a • (f : L2T))) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero (Submodule.starProjection_apply_mem _ _)
  have h1 : hardySubmoduleᗮ.starProjection (hardySubmoduleᗮ.starProjection (b • (f : L2T))) =
      hardySubmoduleᗮ.starProjection (b • (f : L2T)) :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  change hardySubmoduleᗮ.starProjection (transposedPairedOp a b (f : L2T)) =
    (dualToeplitz b f : L2T)
  rw [transposedPairedOp_apply, map_add, h0, h1, zero_add, coe_dualToeplitz_apply]

/-- The Hilbert-space adjoint of $S_{a,b}$ is $\Sigma_{\bar a, \bar b}$. -/
@[simp] theorem adjoint_pairedOp (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ContinuousLinearMap.adjoint (pairedOp a b) = transposedPairedOp (star a) (star b) := by
  have hp1 : ContinuousLinearMap.adjoint (hardySubmodule.starProjection : L2T →L[ℂ] L2T) =
      hardySubmodule.starProjection :=
    IsSelfAdjoint.adjoint_eq (isSelfAdjoint_starProjection hardySubmodule)
  have hp2 : ContinuousLinearMap.adjoint (hardySubmoduleᗮ.starProjection : L2T →L[ℂ] L2T) =
      hardySubmoduleᗮ.starProjection :=
    IsSelfAdjoint.adjoint_eq (isSelfAdjoint_starProjection hardySubmoduleᗮ)
  rw [pairedOp_def, map_add, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    hp1, hp2, Lp.adjoint_multiplicationOperator, Lp.adjoint_multiplicationOperator,
    transposedPairedOp_def]

/-- The Hilbert-space adjoint of $\Sigma_{a,b}$ is $S_{\bar a, \bar b}$. -/
@[simp] theorem adjoint_transposedPairedOp (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ContinuousLinearMap.adjoint (transposedPairedOp a b) = pairedOp (star a) (star b) := by
  have h := congrArg ContinuousLinearMap.adjoint (adjoint_pairedOp (star a) (star b))
  rw [ContinuousLinearMap.adjoint_adjoint, star_star, star_star] at h
  exact h.symm

/-- The ambient conjugate-linear involution $J f = \overline{z}\overline{f}$ on $L^2(\mathbb{T})$,
which swaps $H^2_+$ and $H^2_-$. -/
def l2ConjFlip (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
  fourierLp (T := 1) ∞ (-1) • star f

/-- Explicit formula for `l2ConjFlip`. -/
theorem l2ConjFlip_def (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    l2ConjFlip f = fourierLp (T := 1) ∞ (-1) • star f := (rfl)

private lemma fourierLp_mul_fourierLp (m n : ℤ) :
    (fourierLp (T := 1) ∞ m * fourierLp (T := 1) ∞ n : LinfT) = fourierLp (T := 1) ∞ (m + n) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul (fourierLp (T := 1) ∞ m) (fourierLp (T := 1) ∞ n),
    coeFn_fourierLp (T := 1) ∞ m, coeFn_fourierLp (T := 1) ∞ n,
    coeFn_fourierLp (T := 1) ∞ (m + n)] with t hmul hm hn hmn
  rw [hmul, Pi.mul_apply, hm, hn, hmn, fourier_add]

private lemma star_fourierLp_eq (n : ℤ) :
    star (fourierLp (T := 1) ∞ n) = fourierLp (T := 1) ∞ (-n) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (fourierLp (T := 1) ∞ n),
    coeFn_fourierLp (T := 1) ∞ n, coeFn_fourierLp (T := 1) ∞ (-n)] with t hst hn hnn
  rw [hst, Pi.star_apply, hn, hnn, RCLike.star_def, ← fourier_neg]

private lemma fourierLp_zero_eq_one : (fourierLp (T := 1) ∞ 0 : LinfT) = 1 := by
  apply Lp.ext
  filter_upwards [coeFn_fourierLp (T := 1) ∞ 0, Lp.coeFn_one (E := ℂ) (μ := μT)]
    with t h0 h1
  rw [h0, h1, Pi.one_apply, fourier_zero]

/-- `l2ConjFlip` is an involution on $L^2(\mathbb{T})$. -/
@[simp] theorem l2ConjFlip_involutive (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    l2ConjFlip (l2ConjFlip f) = f := by
  have hprod : (fourierLp (T := 1) ∞ (-1) * fourierLp (T := 1) ∞ 1 : LinfT) = 1 := by
    rw [fourierLp_mul_fourierLp, show (-1 : ℤ) + 1 = 0 by ring, fourierLp_zero_eq_one]
  rw [l2ConjFlip_def, l2ConjFlip_def, star_lpSMul, star_star, star_fourierLp_eq, neg_neg,
    lpSMul_lpSMul, hprod, one_lpSMul]

/-- `l2ConjFlip` preserves the $L^2(\mathbb{T})$ norm. -/
@[simp] theorem norm_l2ConjFlip (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    ‖l2ConjFlip f‖ = ‖f‖ := by
  have hle : ∀ g : L2T, ‖l2ConjFlip g‖ ≤ ‖g‖ := fun g ↦ by
    rw [l2ConjFlip_def, ← Lp.multiplicationOperator_apply]
    have hnorm1 : ‖fourierLp (T := 1) ∞ (-1)‖ = 1 :=
      (isCoanalyticInnerMultiplier_fourierLp_neg_natCast 1).norm_eq_one
    calc ‖Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)) (star g)‖
        ≤ ‖fourierLp (T := 1) ∞ (-1)‖ * ‖star g‖ :=
          Lp.norm_multiplicationOperator_apply_le (fourierLp (T := 1) ∞ (-1)) (star g)
      _ = ‖g‖ := by rw [hnorm1, one_mul, norm_star]
  have h2 := hle (l2ConjFlip f)
  rw [l2ConjFlip_involutive] at h2
  exact le_antisymm (hle f) h2

/-- `l2ConjFlip` swaps the analytic and coanalytic orthogonal projections. -/
theorem starProjection_l2ConjFlip (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    hardySubmodule.starProjection (l2ConjFlip f) =
      l2ConjFlip (hardySubmoduleᗮ.starProjection f) ∧
    hardySubmoduleᗮ.starProjection (l2ConjFlip f) =
      l2ConjFlip (hardySubmodule.starProjection f) := by
  let f_p : HardySpace := ⟨hardySubmodule.starProjection f, Submodule.starProjection_apply_mem _ f⟩
  let f_m : ↥hardySubmoduleᗮ :=
    ⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f⟩
  have hcm : (coanalyticConjFlip f_m : L2T) = l2ConjFlip (hardySubmoduleᗮ.starProjection f) := by
    rw [coe_coanalyticConjFlip, l2ConjFlip_def]
  have hcp : (coanalyticConjFlipSymm f_p : L2T) =
      l2ConjFlip (hardySubmodule.starProjection f) := by
    rw [coe_coanalyticConjFlipSymm, l2ConjFlip_def]
  have hsplit : l2ConjFlip f = (coanalyticConjFlip f_m : L2T) + (coanalyticConjFlipSymm f_p : L2T)
      := by
    conv_lhs => rw [← hardySubmodule.starProjection_add_starProjection_orthogonal f]
    rw [l2ConjFlip_def, star_add, lpSMul_add, add_comm, hcm, hcp, l2ConjFlip_def, l2ConjFlip_def]
  have hp1 : hardySubmodule.starProjection (coanalyticConjFlip f_m : L2T) =
      (coanalyticConjFlip f_m : L2T) :=
    Submodule.starProjection_eq_self_iff.mpr (coanalyticConjFlip f_m).property
  have hp2 : hardySubmodule.starProjection (coanalyticConjFlipSymm f_p : L2T) = 0 :=
    starProjection_eq_zero_iff.mpr (coanalyticConjFlipSymm f_p).property
  have hq1 : hardySubmoduleᗮ.starProjection (coanalyticConjFlip f_m : L2T) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero (coanalyticConjFlip f_m).property
  have hq2 : hardySubmoduleᗮ.starProjection (coanalyticConjFlipSymm f_p : L2T) =
      (coanalyticConjFlipSymm f_p : L2T) :=
    Submodule.starProjection_eq_self_iff.mpr (coanalyticConjFlipSymm f_p).property
  exact ⟨by rw [hsplit, map_add, hp1, hp2, add_zero, hcm],
    by rw [hsplit, map_add, hq1, hq2, zero_add, hcp]⟩

/-- Conjugation symmetry $\overline{S_{a,b} f} = z S_{\bar b, \bar a}(\bar z \bar f) =
z \Sigma_{b,a}^*(\bar z \bar f)$ in $L^2(\mathbb{T})$. -/
theorem star_pairedOp_apply (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    star (pairedOp a b f) =
      fourierLp (T := 1) ∞ 1 • pairedOp (star b) (star a) (l2ConjFlip f) ∧
    star (pairedOp a b f) =
      fourierLp (T := 1) ∞ 1 •
        ContinuousLinearMap.adjoint (transposedPairedOp b a) (l2ConjFlip f) := by
  have hz1 : ∀ g : L2T, fourierLp (T := 1) ∞ 1 • l2ConjFlip g = star g := fun g ↦ by
    have hprod : (fourierLp (T := 1) ∞ 1 * fourierLp (T := 1) ∞ (-1) : LinfT) = 1 := by
      rw [fourierLp_mul_fourierLp, show (1 : ℤ) + (-1) = 0 by ring, fourierLp_zero_eq_one]
    rw [l2ConjFlip_def, lpSMul_lpSMul, hprod, one_lpSMul]
  obtain ⟨hp, hq⟩ := starProjection_l2ConjFlip f
  have hmain : star (pairedOp a b f) =
      fourierLp (T := 1) ∞ 1 • pairedOp (star b) (star a) (l2ConjFlip f) := by
    rw [pairedOp_apply, pairedOp_apply, hp, hq, lpSMul_add,
      lpSMul_lpSMul, mul_comm (fourierLp (T := 1) ∞ 1) (star b), ← lpSMul_lpSMul, hz1,
      lpSMul_lpSMul, mul_comm (fourierLp (T := 1) ∞ 1) (star a), ← lpSMul_lpSMul, hz1,
      star_add, star_lpSMul, star_lpSMul, add_comm]
  exact ⟨hmain, by rw [adjoint_transposedPairedOp, hmain]⟩

/-! ### 2. Invertible-Symbol Equivalences and Kernel Isomorphisms -/

/-- Equivalence of $\Sigma_{a,b}$ and $S_{a,b}$ via invertible bounded linear operators when
$b \in (L^\infty(\mathbb{T}))^\times$. -/
theorem exists_units_transposedPairedOp_eq_comp_pairedOp
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (b : (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))ˣ) :
    ∃ E F : (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))ˣ,
      transposedPairedOp a (b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) =
        (E : _ →L[ℂ] _) ∘L pairedOp a (b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) ∘L
          (F : _ →L[ℂ] _) := by
  let P : L2T →L[ℂ] L2T := hardySubmodule.starProjection
  have hP : P ∘L P = P := ContinuousLinearMap.ext fun f ↦
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ f)
  let B : (L2T →L[ℂ] L2T)ˣ :=
    { val := Lp.multiplicationOperator (E := ℂ) (b : LinfT)
      inv := Lp.multiplicationOperator (E := ℂ) (↑b⁻¹ : LinfT)
      val_inv := ContinuousLinearMap.ext fun f ↦ by
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          Lp.multiplicationOperator_apply, Lp.multiplicationOperator_apply, lpSMul_lpSMul,
          b.mul_inv, one_lpSMul, one_apply_eq_self]
      inv_val := ContinuousLinearMap.ext fun f ↦ by
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          Lp.multiplicationOperator_apply, Lp.multiplicationOperator_apply, lpSMul_lpSMul,
          b.inv_mul, one_lpSMul, one_apply_eq_self] }
  have hcomm : Commute (Lp.multiplicationOperator (E := ℂ) a) (B : L2T →L[ℂ] L2T) :=
    ContinuousLinearMap.ext fun f ↦ by
      change Lp.multiplicationOperator (E := ℂ) a (Lp.multiplicationOperator (E := ℂ) (b : LinfT) f)
        = Lp.multiplicationOperator (E := ℂ) (b : LinfT) (Lp.multiplicationOperator (E := ℂ) a f)
      rw [Lp.multiplicationOperator_apply, Lp.multiplicationOperator_apply,
        Lp.multiplicationOperator_apply, Lp.multiplicationOperator_apply, lpSMul_lpSMul,
        lpSMul_lpSMul, mul_comm]
  obtain ⟨u₁, hu₁⟩ := isUnit_id_add_proj_mul_compl hP
    (Lp.multiplicationOperator (E := ℂ) a ∘L (↑B⁻¹ : L2T →L[ℂ] L2T))
  obtain ⟨u₂, hu₂⟩ := isUnit_id_sub_compl_mul_proj hP
    (Lp.multiplicationOperator (E := ℂ) a ∘L (↑B⁻¹ : L2T →L[ℂ] L2T))
  refine ⟨u₁ * B⁻¹, u₂ * B, ?_⟩
  rw [transposedPairedOp_eq_abstractTransposedPairedOp, pairedOp_eq_abstractPairedOp]
  have hfac := abstractTransposedPairedOp_eq_comm_factorization
    (Lp.multiplicationOperator (E := ℂ) a) B hP hcomm
  simpa [Units.val_mul, ContinuousLinearMap.mul_def, hu₁, hu₂, ContinuousLinearMap.comp_assoc]
    using hfac

/-- Linear isomorphism $\ker S_{a,b} \simeq_{\mathbb{C}} \ker T_{b^{-1} a}$ when $b$ is invertible
in $L^\infty(\mathbb{T})$. -/
def kerPairedEquivKerToeplitz
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (b : (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))ˣ) :
    ↥(LinearMap.ker (pairedOp a (b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))).toLinearMap) ≃ₗ[ℂ]
      ↥(LinearMap.ker
        (toeplitz ((↑b⁻¹ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) * a)).toLinearMap) where
  toFun φ := ⟨hardySubmodule.orthogonalProjectionOnto φ.1, by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    apply Subtype.ext
    rw [coe_toeplitz_apply, ZeroMemClass.coe_zero]
    have hker := mem_ker_pairedOp_iff.mp φ.2
    have hmul : ((↑b⁻¹ : LinfT) * a) • hardySubmodule.starProjection φ.1 =
        -hardySubmoduleᗮ.starProjection φ.1 := by
      have h1 := congrArg ((↑b⁻¹ : LinfT) • ·) (eq_neg_of_add_eq_zero_left hker)
      rwa [lpSMul_lpSMul, lpSMul_neg, lpSMul_lpSMul, b.inv_mul, one_lpSMul] at h1
    change hardySubmodule.starProjection
      (((↑b⁻¹ : LinfT) * a) • hardySubmodule.starProjection φ.1) = 0
    rw [hmul, map_neg, neg_eq_zero, starProjection_eq_zero_iff]
    exact Submodule.starProjection_apply_mem _ _⟩
  map_add' φ ψ := Subtype.ext (map_add _ φ.1 ψ.1)
  map_smul' c φ := Subtype.ext (map_smul _ c φ.1)
  invFun g := ⟨(g.1 : L2T) - hardySubmoduleᗮ.starProjection (((↑b⁻¹ : LinfT) * a) • (g.1 : L2T)),
    by
      rw [mem_ker_pairedOp_iff]
      have hgP : hardySubmodule.starProjection (((↑b⁻¹ : LinfT) * a) • (g.1 : L2T)) = 0 := by
        have hg0 : (toeplitz ((↑b⁻¹ : LinfT) * a) g.1 : L2T) = 0 := congrArg Subtype.val g.2
        rwa [coe_toeplitz_apply] at hg0
      have hsub_p : hardySubmodule.starProjection
          ((g.1 : L2T) - hardySubmoduleᗮ.starProjection (((↑b⁻¹ : LinfT) * a) • (g.1 : L2T))) =
          (g.1 : L2T) := by
        rw [map_sub, Submodule.starProjection_eq_self_iff.mpr g.1.property,
          starProjection_eq_zero_iff.mpr (Submodule.starProjection_apply_mem _ _),
          sub_zero]
      have hsub_q : hardySubmoduleᗮ.starProjection
          ((g.1 : L2T) - hardySubmoduleᗮ.starProjection (((↑b⁻¹ : LinfT) * a) • (g.1 : L2T))) =
          -(((↑b⁻¹ : LinfT) * a) • (g.1 : L2T)) := by
        have hq0 : hardySubmoduleᗮ.starProjection (g.1 : L2T) = 0 :=
          Submodule.starProjection_orthogonal_apply_eq_zero g.1.property
        have hq_id : hardySubmoduleᗮ.starProjection (((↑b⁻¹ : LinfT) * a) • (g.1 : L2T)) =
            ((↑b⁻¹ : LinfT) * a) • (g.1 : L2T) := by
          have := hardySubmodule.starProjection_add_starProjection_orthogonal
            (((↑b⁻¹ : LinfT) * a) • (g.1 : L2T))
          rwa [hgP, zero_add] at this
        rw [map_sub, hq0, zero_sub,
          Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _), hq_id]
      rw [hsub_p, hsub_q, lpSMul_neg, lpSMul_lpSMul, ← mul_assoc, b.mul_inv, one_mul,
        add_neg_cancel]⟩
  left_inv φ := Subtype.ext <| by
    have hker := mem_ker_pairedOp_iff.mp φ.2
    have hmul : ((↑b⁻¹ : LinfT) * a) • hardySubmodule.starProjection φ.1 =
        -hardySubmoduleᗮ.starProjection φ.1 := by
      have h1 := congrArg ((↑b⁻¹ : LinfT) • ·) (eq_neg_of_add_eq_zero_left hker)
      rwa [lpSMul_lpSMul, lpSMul_neg, lpSMul_lpSMul, b.inv_mul, one_lpSMul] at h1
    change hardySubmodule.starProjection φ.1 -
      hardySubmoduleᗮ.starProjection (((↑b⁻¹ : LinfT) * a) • hardySubmodule.starProjection φ.1) =
      φ.1
    rw [hmul, map_neg,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _),
      sub_neg_eq_add, hardySubmodule.starProjection_add_starProjection_orthogonal]
  right_inv g := Subtype.ext <| Subtype.ext <| by
    change hardySubmodule.starProjection
      ((g.1 : L2T) - hardySubmoduleᗮ.starProjection (((↑b⁻¹ : LinfT) * a) • (g.1 : L2T))) =
      (g.1 : L2T)
    rw [map_sub, Submodule.starProjection_eq_self_iff.mpr g.1.property,
      starProjection_eq_zero_iff.mpr (Submodule.starProjection_apply_mem _ _),
      sub_zero]

/-- Linear isomorphism $\ker \Sigma_{a,b} \simeq_{\mathbb{C}} \ker T_{b^{-1} a}$ given by
multiplication by $b$ when $b$ is invertible in $L^\infty(\mathbb{T})$. -/
def kerTransposedEquivKerToeplitz
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (b : (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))ˣ) :
    ↥(LinearMap.ker
      (transposedPairedOp a (b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))).toLinearMap) ≃ₗ[ℂ]
      ↥(LinearMap.ker
        (toeplitz ((↑b⁻¹ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) * a)).toLinearMap) where
  toFun ψ := ⟨⟨(b : LinfT) • ψ.1,
      starProjection_orthogonal_eq_zero_iff.mp (mem_ker_transposedPairedOp_iff.mp ψ.2).2⟩, by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    apply Subtype.ext
    rw [coe_toeplitz_apply, ZeroMemClass.coe_zero]
    change hardySubmodule.starProjection (((↑b⁻¹ : LinfT) * a) • ((b : LinfT) • ψ.1)) = 0
    have hmul : ((↑b⁻¹ : LinfT) * a) • ((b : LinfT) • ψ.1) = a • ψ.1 := by
      rw [lpSMul_lpSMul, mul_comm (↑b⁻¹ : LinfT) a, mul_assoc, b.inv_mul, mul_one]
    rw [hmul]
    exact (mem_ker_transposedPairedOp_iff.mp ψ.2).1⟩
  map_add' ψ₁ ψ₂ := Subtype.ext (Subtype.ext (lpSMul_add (b : LinfT) ψ₁.1 ψ₂.1))
  map_smul' c ψ := Subtype.ext (Subtype.ext (lpSMul_smul_scalar (b : LinfT) c ψ.1))
  invFun g := ⟨(↑b⁻¹ : LinfT) • (g.1 : L2T), by
    rw [mem_ker_transposedPairedOp_iff]
    have h1 : a • ((↑b⁻¹ : LinfT) • (g.1 : L2T)) = ((↑b⁻¹ : LinfT) * a) • (g.1 : L2T) := by
      rw [lpSMul_lpSMul, mul_comm]
    have h2 : (b : LinfT) • ((↑b⁻¹ : LinfT) • (g.1 : L2T)) = (g.1 : L2T) := by
      rw [lpSMul_lpSMul, b.mul_inv, one_lpSMul]
    have hgP : hardySubmodule.starProjection (((↑b⁻¹ : LinfT) * a) • (g.1 : L2T)) = 0 := by
      have hg0 : (toeplitz ((↑b⁻¹ : LinfT) * a) g.1 : L2T) = 0 := congrArg Subtype.val g.2
      rwa [coe_toeplitz_apply] at hg0
    exact ⟨by rw [h1, hgP], by rw [h2]; exact starProjection_orthogonal_eq_zero_iff.mpr g.1.2⟩⟩
  left_inv ψ := Subtype.ext <| by
    change (↑b⁻¹ : LinfT) • ((b : LinfT) • ψ.1) = ψ.1
    rw [lpSMul_lpSMul, b.inv_mul, one_lpSMul]
  right_inv g := Subtype.ext <| Subtype.ext <| by
    change (b : LinfT) • ((↑b⁻¹ : LinfT) • (g.1 : L2T)) = (g.1 : L2T)
    rw [lpSMul_lpSMul, b.mul_inv, one_lpSMul]

/-- Linear isomorphism $\ker \Sigma_{a,b} \simeq_{\mathbb{C}} \ker S_{a,b}$ when $b$ is invertible
in $L^\infty(\mathbb{T})$. -/
def kerTransposedEquivKerPaired
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (b : (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))ˣ) :
    ↥(LinearMap.ker
      (transposedPairedOp a (b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))).toLinearMap) ≃ₗ[ℂ]
      ↥(LinearMap.ker (pairedOp a (b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))).toLinearMap) :=
  (kerTransposedEquivKerToeplitz a b).trans (kerPairedEquivKerToeplitz a b).symm

/-! ### 3. Transposed-to-Paired Kernel Map $\mathcal{J}$ and Bézout Isomorphism -/

private lemma starProjection_sub_smul_of_mem_ker_transposed {a b : LinfT} {ψ : L2T}
    (hψ : ψ ∈ LinearMap.ker (transposedPairedOp a b).toLinearMap) :
    hardySubmodule.starProjection ((a - b) • ψ) = -(b • ψ) ∧
      hardySubmoduleᗮ.starProjection ((a - b) • ψ) = a • ψ := by
  obtain ⟨hp_a, hq_b⟩ := mem_ker_transposedPairedOp_iff.mp hψ
  have ha_orth : a • ψ ∈ hardySubmoduleᗮ := starProjection_eq_zero_iff.mp hp_a
  have hb_hardy : b • ψ ∈ hardySubmodule := starProjection_orthogonal_eq_zero_iff.mp hq_b
  exact ⟨by rw [sub_lpSMul, map_sub, hp_a, Submodule.starProjection_eq_self_iff.mpr hb_hardy,
      zero_sub],
    by rw [sub_lpSMul, map_sub, Submodule.starProjection_eq_self_iff.mpr ha_orth, hq_b, sub_zero]⟩

/-- The canonical linear map $\mathcal{J} : \ker \Sigma_{a,b} \to \ker S_{a,b}$ given by
$\mathcal{J}\psi = (a - b)\psi$. -/
def transposedToPairedKerMap (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ↥(LinearMap.ker (transposedPairedOp a b).toLinearMap) →ₗ[ℂ]
      ↥(LinearMap.ker (pairedOp a b).toLinearMap) where
  toFun ψ := ⟨(a - b) • ψ.1, by
    rw [mem_ker_pairedOp_iff]
    obtain ⟨hP, hQ⟩ := starProjection_sub_smul_of_mem_ker_transposed ψ.2
    rw [hP, hQ, lpSMul_neg, lpSMul_lpSMul, lpSMul_lpSMul, mul_comm a b, neg_add_cancel]⟩
  map_add' ψ₁ ψ₂ := Subtype.ext (lpSMul_add (a - b) ψ₁.1 ψ₂.1)
  map_smul' c ψ := Subtype.ext (lpSMul_smul_scalar (a - b) c ψ.1)

/-- Ambient evaluation of `transposedToPairedKerMap`. -/
@[simp] theorem coe_transposedToPairedKerMap_apply
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (ψ : ↥(LinearMap.ker (transposedPairedOp a b).toLinearMap)) :
    ((transposedToPairedKerMap a b ψ : ↥(LinearMap.ker (pairedOp a b).toLinearMap)) :
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) = (a - b) • ψ.1 := (rfl)

/-- For any pair with $a - b \ne 0$ almost everywhere (in particular, any nondegenerate pair),
$\mathcal{J} : \ker \Sigma_{a,b} \to \ker S_{a,b}$ is injective. -/
theorem transposedToPairedKerMap_injective
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), (a - b) t ≠ 0) :
    Function.Injective (transposedToPairedKerMap a b) := by
  intro ψ₁ ψ₂ h
  apply Subtype.ext
  rw [← sub_eq_zero]
  have h0 : (a - b) • (ψ₁.1 - ψ₂.1) = 0 := by
    have heq : (a - b) • ψ₁.1 = (a - b) • ψ₂.1 := congrArg Subtype.val h
    rw [lpSMul_sub, sub_eq_zero]
    exact heq
  rw [Lp.eq_zero_iff_ae_eq_zero] at h0 ⊢
  filter_upwards [hab, h0, Lp.coeFn_lpSMul (r := 2) (a - b) (ψ₁.1 - ψ₂.1)] with t hne hz hsm
  rw [hsm, Pi.smul_apply', smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hne

private lemma bezout_inv_mem_ker {a b a' b' : LinfT} (hbez : a * a' + b * b' = 1)
    {φ : L2T} (hφ : φ ∈ LinearMap.ker (pairedOp a b).toLinearMap) :
    a' • hardySubmoduleᗮ.starProjection φ - b' • hardySubmodule.starProjection φ ∈
      LinearMap.ker (transposedPairedOp a b).toLinearMap := by
  rw [mem_ker_transposedPairedOp_iff]
  have hker := mem_ker_pairedOp_iff.mp hφ
  have ha_inv : a • (a' • hardySubmoduleᗮ.starProjection φ -
      b' • hardySubmodule.starProjection φ) = hardySubmoduleᗮ.starProjection φ := by
    calc a • (a' • hardySubmoduleᗮ.starProjection φ - b' • hardySubmodule.starProjection φ)
        = (a * a') • hardySubmoduleᗮ.starProjection φ -
            b' • (a • hardySubmodule.starProjection φ) := by
          rw [lpSMul_sub, lpSMul_lpSMul, lpSMul_lpSMul, mul_comm a b', ← lpSMul_lpSMul b' a]
      _ = (a * a') • hardySubmoduleᗮ.starProjection φ -
            b' • (-(b • hardySubmoduleᗮ.starProjection φ)) := by
          rw [eq_neg_of_add_eq_zero_left hker]
      _ = (a * a' + b * b') • hardySubmoduleᗮ.starProjection φ := by
          rw [lpSMul_neg, sub_neg_eq_add, lpSMul_lpSMul, mul_comm b' b, ← add_lpSMul]
      _ = hardySubmoduleᗮ.starProjection φ := by rw [hbez, one_lpSMul]
  have hb_inv : b • (a' • hardySubmoduleᗮ.starProjection φ -
      b' • hardySubmodule.starProjection φ) = -hardySubmodule.starProjection φ := by
    calc b • (a' • hardySubmoduleᗮ.starProjection φ - b' • hardySubmodule.starProjection φ)
        = a' • (b • hardySubmoduleᗮ.starProjection φ) -
            (b * b') • hardySubmodule.starProjection φ := by
          rw [lpSMul_sub, lpSMul_lpSMul, lpSMul_lpSMul, mul_comm b a', ← lpSMul_lpSMul a' b]
      _ = a' • (-(a • hardySubmodule.starProjection φ)) -
            (b * b') • hardySubmodule.starProjection φ := by
          rw [eq_neg_of_add_eq_zero_right hker]
      _ = -((a * a' + b * b') • hardySubmodule.starProjection φ) := by
          rw [lpSMul_neg, lpSMul_lpSMul, mul_comm a' a, sub_eq_add_neg, ← neg_add, ← add_lpSMul]
      _ = -hardySubmodule.starProjection φ := by rw [hbez, one_lpSMul]
  refine ⟨?_, ?_⟩
  · rw [ha_inv, starProjection_eq_zero_iff]
    exact Submodule.starProjection_apply_mem _ _
  · rw [hb_inv, map_neg, neg_eq_zero]
    exact Submodule.starProjection_orthogonal_apply_eq_zero
      (Submodule.starProjection_apply_mem _ _)

/-- When $a a' + b b' = 1$ in $L^\infty(\mathbb{T})$, $\mathcal{J} : \ker \Sigma_{a,b} \to
\ker S_{a,b}$ is a linear isomorphism with explicit inverse $a' P^- - b' P^+$. -/
def transposedToPairedKerEquiv
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hbez : a * a' + b * b' = 1) :
    ↥(LinearMap.ker (transposedPairedOp a b).toLinearMap) ≃ₗ[ℂ]
      ↥(LinearMap.ker (pairedOp a b).toLinearMap) where
  toLinearMap := transposedToPairedKerMap a b
  invFun φ := ⟨a' • hardySubmoduleᗮ.starProjection φ.1 -
      b' • hardySubmodule.starProjection φ.1, bezout_inv_mem_ker hbez φ.2⟩
  left_inv ψ := Subtype.ext <| by
    obtain ⟨hP, hQ⟩ := starProjection_sub_smul_of_mem_ker_transposed ψ.2
    change a' • hardySubmoduleᗮ.starProjection ((a - b) • ψ.1) -
      b' • hardySubmodule.starProjection ((a - b) • ψ.1) = ψ.1
    rw [hQ, hP, lpSMul_neg, sub_neg_eq_add, lpSMul_lpSMul, lpSMul_lpSMul, mul_comm a' a,
      mul_comm b' b, ← add_lpSMul, hbez, one_lpSMul]
  right_inv φ := Subtype.ext <| by
    have hker := mem_ker_pairedOp_iff.mp φ.2
    change (a - b) • (a' • hardySubmoduleᗮ.starProjection φ.1 -
      b' • hardySubmodule.starProjection φ.1) = φ.1
    calc (a - b) • (a' • hardySubmoduleᗮ.starProjection φ.1 -
          b' • hardySubmodule.starProjection φ.1)
        = a • (a' • hardySubmoduleᗮ.starProjection φ.1 -
            b' • hardySubmodule.starProjection φ.1) -
          b • (a' • hardySubmoduleᗮ.starProjection φ.1 -
            b' • hardySubmodule.starProjection φ.1) := sub_lpSMul _ _ _
      _ = ((a * a') • hardySubmoduleᗮ.starProjection φ.1 +
            (b * b') • hardySubmoduleᗮ.starProjection φ.1) +
          ((a * a') • hardySubmodule.starProjection φ.1 +
            (b * b') • hardySubmodule.starProjection φ.1) := by
          rw [lpSMul_sub, lpSMul_sub, lpSMul_lpSMul, lpSMul_lpSMul, lpSMul_lpSMul, lpSMul_lpSMul]
          have h1 : (a * b') • hardySubmodule.starProjection φ.1 =
              -((b * b') • hardySubmoduleᗮ.starProjection φ.1) := by
            rw [mul_comm a b', ← lpSMul_lpSMul b' a, eq_neg_of_add_eq_zero_left hker, lpSMul_neg,
              lpSMul_lpSMul, mul_comm b' b]
          have h2 : (b * a') • hardySubmoduleᗮ.starProjection φ.1 =
              -((a * a') • hardySubmodule.starProjection φ.1) := by
            rw [mul_comm b a', ← lpSMul_lpSMul a' b, eq_neg_of_add_eq_zero_right hker, lpSMul_neg,
              lpSMul_lpSMul, mul_comm a' a]
          rw [h1, h2]
          abel
      _ = hardySubmodule.starProjection φ.1 + hardySubmoduleᗮ.starProjection φ.1 := by
          rw [← add_lpSMul, ← add_lpSMul, hbez, one_lpSMul, one_lpSMul, add_comm]
      _ = φ.1 := hardySubmodule.starProjection_add_starProjection_orthogonal φ.1

/-- Ambient evaluation of the inverse Bézout equivalence `a' P^- - b' P^+`. -/
@[simp] theorem coe_transposedToPairedKerEquiv_symm_apply
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hbez : a * a' + b * b' = 1)
    (φ : ↥(LinearMap.ker (pairedOp a b).toLinearMap)) :
    ((transposedToPairedKerEquiv hbez).symm φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      a' • hardySubmoduleᗮ.starProjection φ.1 - b' • hardySubmodule.starProjection φ.1 := (rfl)

/-- Submodule equality $(a - b) \ker \Sigma_{a,b} = \ker S_{a,b}$ when $a a' + b b' = 1$ in
$L^\infty(\mathbb{T})$. -/
theorem smul_ker_transposedPairedOp_eq_ker_pairedOp
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hbez : a * a' + b * b' = 1) :
    (LinearMap.ker (transposedPairedOp a b).toLinearMap).map
      (Lp.multiplicationOperator (E := ℂ) (a - b)).toLinearMap =
      LinearMap.ker (pairedOp a b).toLinearMap := by
  ext φ
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    change Lp.multiplicationOperator (E := ℂ) (a - b) ψ ∈ LinearMap.ker (pairedOp a b).toLinearMap
    rw [Lp.multiplicationOperator_apply]
    exact (transposedToPairedKerMap a b ⟨ψ, hψ⟩).2
  · intro hφ
    refine ⟨((transposedToPairedKerEquiv hbez).symm ⟨φ, hφ⟩).1,
      ((transposedToPairedKerEquiv hbez).symm ⟨φ, hφ⟩).2, ?_⟩
    change Lp.multiplicationOperator (E := ℂ) (a - b)
      ((transposedToPairedKerEquiv hbez).symm ⟨φ, hφ⟩).1 = φ
    rw [Lp.multiplicationOperator_apply]
    exact congrArg Subtype.val ((transposedToPairedKerEquiv hbez).apply_symm_apply ⟨φ, hφ⟩)

/-! ### 4. Symbol Uniqueness, Product Defect Identities, and Outer Transposed-Kernel Witnesses -/

/-- A paired operator $S_{a,b}$ is zero if and only if both symbols vanish ($a = b = 0$). -/
@[simp] theorem pairedOp_eq_zero_iff {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} :
    pairedOp a b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, pairedOp_zero_zero]⟩
  · have hT : toeplitz a = 0 := by
      rw [← toeplitz_eq_comp_pairedOp a b, h, ContinuousLinearMap.zero_comp,
        ContinuousLinearMap.comp_zero]
    exact toeplitz_injective (hT.trans (map_zero toeplitz).symm)
  · have hflip : pairedOp (star b) (star a) = 0 := by
      refine ContinuousLinearMap.ext fun f ↦ ?_
      have hsym := (star_pairedOp_apply a b (l2ConjFlip f)).1
      rw [l2ConjFlip_involutive, h, zero_apply, star_zero] at hsym
      have hmul := congrArg (fourierLp (T := 1) ∞ (-1) • ·) hsym.symm
      have hprod : (fourierLp (T := 1) ∞ (-1) * fourierLp (T := 1) ∞ 1 : LinfT) = 1 := by
        rw [fourierLp_mul_fourierLp, show (-1 : ℤ) + 1 = 0 by ring, fourierLp_zero_eq_one]
      rwa [lpSMul_zero, lpSMul_lpSMul, hprod, one_lpSMul] at hmul
    have hT : toeplitz (star b) = 0 := by
      rw [← toeplitz_eq_comp_pairedOp (star b) (star a), hflip, ContinuousLinearMap.zero_comp,
        ContinuousLinearMap.comp_zero]
    exact star_eq_zero.mp (toeplitz_injective (hT.trans (map_zero toeplitz).symm))

/-- A transposed paired operator $\Sigma_{a,b}$ is zero if and only if $a = b = 0$. -/
@[simp] theorem transposedPairedOp_eq_zero_iff {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} :
    transposedPairedOp a b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, transposedPairedOp_zero_zero]⟩
  have hadj : pairedOp (star a) (star b) = 0 := by
    rw [← adjoint_transposedPairedOp, h, map_zero]
  obtain ⟨ha, hb⟩ := pairedOp_eq_zero_iff.mp hadj
  exact ⟨star_eq_zero.mp ha, star_eq_zero.mp hb⟩

/-- Uniqueness of the symbol pair $(a,b)$ for paired operators $S_{a,b}$. -/
theorem pairedOp_eq_pairedOp_iff
    {a₁ b₁ a₂ b₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} :
    pairedOp a₁ b₁ = pairedOp a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  rw [← sub_eq_zero, ← pairedOp_sub, pairedOp_eq_zero_iff, sub_eq_zero, sub_eq_zero]

/-- Uniqueness of the symbol pair $(a,b)$ for transposed paired operators $\Sigma_{a,b}$. -/
theorem transposedPairedOp_eq_transposedPairedOp_iff
    {a₁ b₁ a₂ b₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} :
    transposedPairedOp a₁ b₁ = transposedPairedOp a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  rw [← sub_eq_zero, ← transposedPairedOp_sub, transposedPairedOp_eq_zero_iff, sub_eq_zero,
    sub_eq_zero]

/-- Product defect formula $S_{a,b} S_{\tilde a, \tilde b} - S_{a\tilde a, b\tilde b} =
(a - b)(P^+ \tilde b P^- - P^- \tilde a P^+)$. -/
theorem pairedOp_comp_sub_pairedOp_mul
    (a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    pairedOp a b ∘L pairedOp a' b' - pairedOp (a * a') (b * b') =
      Lp.multiplicationOperator (E := ℂ) (a - b) ∘L
        (hardySubmodule.starProjection ∘L Lp.multiplicationOperator (E := ℂ) b' ∘L
          hardySubmoduleᗮ.starProjection -
        hardySubmoduleᗮ.starProjection ∘L Lp.multiplicationOperator (E := ℂ) a' ∘L
          hardySubmodule.starProjection) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  let u := a' • hardySubmodule.starProjection f
  let v := b' • hardySubmoduleᗮ.starProjection f
  have hu : (a * a') • hardySubmodule.starProjection f =
      a • hardySubmodule.starProjection u + a • hardySubmoduleᗮ.starProjection u := by
    rw [← lpSMul_lpSMul a a', ← lpSMul_add,
      hardySubmodule.starProjection_add_starProjection_orthogonal]
  have hv : (b * b') • hardySubmoduleᗮ.starProjection f =
      b • hardySubmodule.starProjection v + b • hardySubmoduleᗮ.starProjection v := by
    rw [← lpSMul_lpSMul b b', ← lpSMul_add,
      hardySubmodule.starProjection_add_starProjection_orthogonal]
  have hlhs : (pairedOp a b ∘L pairedOp a' b' - pairedOp (a * a') (b * b')) f =
      (a • hardySubmodule.starProjection u + b • hardySubmoduleᗮ.starProjection u +
        (a • hardySubmodule.starProjection v + b • hardySubmoduleᗮ.starProjection v)) -
      ((a * a') • hardySubmodule.starProjection f +
        (b * b') • hardySubmoduleᗮ.starProjection f) := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply, pairedOp_apply, map_add]
    rfl
  have hrhs : (Lp.multiplicationOperator (E := ℂ) (a - b) ∘L
      (hardySubmodule.starProjection ∘L Lp.multiplicationOperator (E := ℂ) b' ∘L
        hardySubmoduleᗮ.starProjection -
      hardySubmoduleᗮ.starProjection ∘L Lp.multiplicationOperator (E := ℂ) a' ∘L
        hardySubmodule.starProjection)) f =
      (a - b) • (hardySubmodule.starProjection v - hardySubmoduleᗮ.starProjection u) := by
    simp only [ContinuousLinearMap.comp_apply, sub_apply, Lp.multiplicationOperator_apply, u, v]
  rw [hlhs, hrhs, hu, hv, lpSMul_sub, sub_lpSMul, sub_lpSMul]
  abel

/-- Product defect formula $\Sigma_{a,b} \Sigma_{\tilde a, \tilde b} -
\Sigma_{a\tilde a, b\tilde b} = (P^- b P^+ - P^+ a P^-)(\tilde a - \tilde b)I$. -/
theorem transposedPairedOp_comp_sub_transposedPairedOp_mul
    (a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    transposedPairedOp a b ∘L transposedPairedOp a' b' - transposedPairedOp (a * a') (b * b') =
      (hardySubmoduleᗮ.starProjection ∘L Lp.multiplicationOperator (E := ℂ) b ∘L
          hardySubmodule.starProjection -
        hardySubmodule.starProjection ∘L Lp.multiplicationOperator (E := ℂ) a ∘L
          hardySubmoduleᗮ.starProjection) ∘L
        Lp.multiplicationOperator (E := ℂ) (a' - b') := by
  have hp1 : ContinuousLinearMap.adjoint (hardySubmodule.starProjection : L2T →L[ℂ] L2T) =
      hardySubmodule.starProjection :=
    IsSelfAdjoint.adjoint_eq (isSelfAdjoint_starProjection hardySubmodule)
  have hp2 : ContinuousLinearMap.adjoint (hardySubmoduleᗮ.starProjection : L2T →L[ℂ] L2T) =
      hardySubmoduleᗮ.starProjection :=
    IsSelfAdjoint.adjoint_eq (isSelfAdjoint_starProjection hardySubmoduleᗮ)
  have hadj := congrArg ContinuousLinearMap.adjoint
    (pairedOp_comp_sub_pairedOp_mul (star a') (star b') (star a) (star b))
  simp only [map_sub, ContinuousLinearMap.adjoint_comp, adjoint_pairedOp,
    Lp.adjoint_multiplicationOperator, hp1, hp2, star_sub, star_mul', star_star, mul_comm a' a,
    mul_comm b' b] at hadj
  rw [hadj]
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, sub_apply]

private lemma smul_mem_hardySubmodule_of_mem {h : LinfT} (hh : h ∈ hardyMultiplierAlgebra)
    {g : L2T} (hg : g ∈ hardySubmodule) : h • g ∈ hardySubmodule := by
  have hcoe : (toeplitz h ⟨g, hg⟩ : L2T) = h • g :=
    (coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hh ⟨g, hg⟩).trans
      (Lp.multiplicationOperator_apply h g)
  rw [← hcoe]
  exact (toeplitz h ⟨g, hg⟩).2

private lemma smul_mem_orthogonal_of_mem_coanalytic {h : LinfT}
    (hh : h ∈ coanalyticMultiplierSubalgebra) {g : L2T} (hg : g ∈ hardySubmoduleᗮ) :
    h • g ∈ hardySubmoduleᗮ := by
  have h0 : dualHankel h = 0 :=
    (dualHankel_eq_zero_iff_star_mem_hardyMultiplierAlgebra h).mpr
      ((mem_coanalyticMultiplierSubalgebra_iff_star h).mp hh)
  have hcoe : h • g = (dualToeplitz h ⟨g, hg⟩ : L2T) := by
    have hsplit := coe_dualToeplitz_add_coe_dualHankel h ⟨g, hg⟩
    rw [h0, zero_apply, ZeroMemClass.coe_zero, add_zero] at hsplit
    exact hsplit.symm
  rw [hcoe]
  exact (dualToeplitz h ⟨g, hg⟩).2

/-- If $\ker \Sigma_{a,b} \ne \{0\}$ and $a \ne 0$ a.e., there exists $\phi \in \ker \Sigma_{a,b}$
such that $a \phi \in H^2_-$ is coanalytic outer. -/
theorem exists_coanalyticOuter_of_ker_transposedPairedOp_ne_bot
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥) :
    ∃ φ ∈ LinearMap.ker (transposedPairedOp a b).toLinearMap,
      ∃ ψ_m : ↥hardySubmoduleᗮ, IsCoanalyticOuterHardy ψ_m ∧
        a • φ = (ψ_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
  obtain ⟨φ₀, hφ₀_ker, hφ₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  obtain ⟨hp₀, hq₀⟩ := mem_ker_transposedPairedOp_iff.mp hφ₀_ker
  let g_m : ↥hardySubmoduleᗮ := ⟨a • φ₀, starProjection_eq_zero_iff.mp hp₀⟩
  have hg_ne : g_m ≠ 0 := fun h0 ↦ hφ₀_ne <| by
    have ha0 : a • φ₀ = 0 := congrArg Subtype.val h0
    rw [Lp.eq_zero_iff_ae_eq_zero] at ha0 ⊢
    filter_upwards [ha, ha0, Lp.coeFn_lpSMul (r := 2) a φ₀] with t hat hzt hsm
    rw [hsm, Pi.smul_apply', smul_eq_mul] at hzt
    exact (mul_eq_zero.mp hzt).resolve_left hat
  obtain ⟨I_m, ψ_m, hIm, hψ_outer, hfac⟩ := exists_coanalytic_inner_outer_factorization hg_ne
  have hIm_star_hardy : star I_m ∈ hardyMultiplierAlgebra :=
    (isCoanalyticInnerMultiplier_iff.mp hIm).mem_hardyMultiplierAlgebra
  have hIm_unit : star I_m * I_m = 1 := by
    apply Lp.ext
    filter_upwards [hIm.ae_norm_eq_one, Lp.coeFn_mul (star I_m) I_m, Lp.coeFn_star I_m,
      Lp.coeFn_one (E := ℂ) (μ := μT)] with t hn1 hmul hst h1
    rw [hmul, Pi.mul_apply, hst, Pi.star_apply, h1, Pi.one_apply, RCLike.star_def,
      Complex.conj_mul', hn1, Complex.ofReal_one, one_pow]
  let φ : L2T := star I_m • φ₀
  have h_aφ : a • φ = (ψ_m : L2T) := by
    change a • (star I_m • φ₀) = _
    rw [lpSMul_lpSMul, mul_comm a (star I_m), ← lpSMul_lpSMul]
    change star I_m • (g_m : L2T) = _
    rw [hfac, lpSMul_lpSMul, hIm_unit, one_lpSMul]
  have h_bφ : b • φ ∈ hardySubmodule := by
    change b • (star I_m • φ₀) ∈ hardySubmodule
    rw [lpSMul_lpSMul, mul_comm b (star I_m), ← lpSMul_lpSMul]
    exact smul_mem_hardySubmodule_of_mem hIm_star_hardy
      (starProjection_orthogonal_eq_zero_iff.mp hq₀)
  refine ⟨φ, mem_ker_transposedPairedOp_iff.mpr
    ⟨by rw [h_aφ, starProjection_eq_zero_iff]; exact ψ_m.2,
      starProjection_orthogonal_eq_zero_iff.mpr h_bφ⟩,
    ψ_m, hψ_outer, h_aφ⟩

/-- If $\ker \Sigma_{a,b} \ne \{0\}$ and $b \ne 0$ a.e., there exists
$\check\phi \in \ker \Sigma_{a,b}$ such that $b \check\phi \in H^2_+$ is outer. -/
theorem exists_outer_of_ker_transposedPairedOp_ne_bot
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥) :
    ∃ φ ∈ LinearMap.ker (transposedPairedOp a b).toLinearMap,
      ∃ ψ_p : HardySpace, IsOuterHardy ψ_p ∧
        b • φ = (ψ_p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
  obtain ⟨φ₀, hφ₀_ker, hφ₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  obtain ⟨hp₀, hq₀⟩ := mem_ker_transposedPairedOp_iff.mp hφ₀_ker
  let g_p : HardySpace := ⟨b • φ₀, starProjection_orthogonal_eq_zero_iff.mp hq₀⟩
  have hg_ne : g_p ≠ 0 := fun h0 ↦ hφ₀_ne <| by
    have hb0 : b • φ₀ = 0 := congrArg Subtype.val h0
    rw [Lp.eq_zero_iff_ae_eq_zero] at hb0 ⊢
    filter_upwards [hb, hb0, Lp.coeFn_lpSMul (r := 2) b φ₀] with t hbt hzt hsm
    rw [hsm, Pi.smul_apply', smul_eq_mul] at hzt
    exact (mul_eq_zero.mp hzt).resolve_left hbt
  obtain ⟨I_p, ψ_p, hIp, hψ_outer, hfac⟩ := exists_inner_outer_factorization hg_ne
  have hIp_star_coan : star I_p ∈ coanalyticMultiplierSubalgebra :=
    (mem_coanalyticMultiplierSubalgebra_iff_star (star I_p)).mpr
      (by rw [star_star]; exact hIp.mem_hardyMultiplierAlgebra)
  have hIp_unit : star I_p * I_p = 1 := by
    apply Lp.ext
    filter_upwards [hIp.ae_norm_eq_one, Lp.coeFn_mul (star I_p) I_p, Lp.coeFn_star I_p,
      Lp.coeFn_one (E := ℂ) (μ := μT)] with t hn1 hmul hst h1
    rw [hmul, Pi.mul_apply, hst, Pi.star_apply, h1, Pi.one_apply, RCLike.star_def,
      Complex.conj_mul', hn1, Complex.ofReal_one, one_pow]
  have hcoe_fac : (g_p : L2T) = I_p • (ψ_p : L2T) := by
    rw [hfac, coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hIp.mem_hardyMultiplierAlgebra,
      Lp.multiplicationOperator_apply]
  let φ : L2T := star I_p • φ₀
  have h_bφ : b • φ = (ψ_p : L2T) := by
    change b • (star I_p • φ₀) = _
    rw [lpSMul_lpSMul, mul_comm b (star I_p), ← lpSMul_lpSMul]
    change star I_p • (g_p : L2T) = _
    rw [hcoe_fac, lpSMul_lpSMul, hIp_unit, one_lpSMul]
  have h_aφ : a • φ ∈ hardySubmoduleᗮ := by
    change a • (star I_p • φ₀) ∈ hardySubmoduleᗮ
    rw [lpSMul_lpSMul, mul_comm a (star I_p), ← lpSMul_lpSMul]
    exact smul_mem_orthogonal_of_mem_coanalytic hIp_star_coan (starProjection_eq_zero_iff.mp hp₀)
  refine ⟨φ, mem_ker_transposedPairedOp_iff.mpr
    ⟨starProjection_eq_zero_iff.mpr h_aφ,
      by rw [h_bφ, starProjection_orthogonal_eq_zero_iff]; exact ψ_p.2⟩,
    ψ_p, hψ_outer, h_bφ⟩

end Papers.arxiv_2408_14120
