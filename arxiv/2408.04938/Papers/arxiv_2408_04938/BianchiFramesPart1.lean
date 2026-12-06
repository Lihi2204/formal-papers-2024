module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbert W. Scholtens, Marcello Seri, Holger
   Waalkens, Rien van de Weygaert, "Fundamental Cosmic Anisotropy and its Ramifications I:
   Killing vector fields and constructing their metric", arXiv:2408.04938 (v4),
   https://arxiv.org/abs/2408.04938. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Bianchi.Defs
public import Papers.arxiv_2408_04938.BianchiFramesBase

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Table 1 Invariant Frames: Bianchi Types I through VI_h (Section 2, Part 1)

Formalization of the Table 1 invariant frame formulas, commutator proofs,
normalization identities, and Frobenius PDE integrability for Bianchi types `I`, `II`, `III`,
`IV` (with the adjusted equation `ξ_3(r) = 1`), `V`, and `VI_h` (`h ≠ 0, 1`) in Section 2 of
Scholtens, Seri, Waalkens, and van de Weygaert, *Fundamental Cosmic Anisotropy and its
Ramifications I: Killing vector fields and constructing their metric* (`arXiv:2408.04938v4`).

## Main declarations

* **Bianchi I**: `bianchiIMatrix`, `bianchiIMatrix_det`, `isUnit_bianchiIMatrix_det`,
  `structConst_eq_bianchiI_iff`, `commute_bianchiI`, `table2BianchiIInvariantFrame`,
  `table2BianchiIInvariantFrame_structConst`.
* **Bianchi II**: `bianchiIIMatrix`, `bianchiIIMatrix_det`, `isUnit_bianchiIIMatrix_det`,
  `structConst_eq_bianchiII_iff`, `commute_bianchiII`, `table2BianchiIIInvariantFrame`,
  `table2BianchiIIInvariantFrame_normalized`, `table2BianchiIIInvariantFrame_structConst`,
  `bianchiII_pde_integrability`.
* **Bianchi III**: `bianchiIIIMatrix`, `bianchiIIIMatrix_det`, `isUnit_bianchiIIIMatrix_det`,
  `structConst_eq_bianchiIII_iff`, `commute_bianchiIII`, `table2BianchiIIIInvariantFrame`,
  `table2BianchiIIIInvariantFrame_normalized`, `table2BianchiIIIInvariantFrame_structConst`,
  `bianchiIII_pde_integrability`.
* **Bianchi IV (adjusted `ξ_3(r) = 1`)**: `bianchiIVMatrix`, `bianchiIVMatrix_det`,
  `isUnit_bianchiIVMatrix_det`, `structConst_eq_bianchiIV_iff`, `commute_bianchiIV`,
  `table2BianchiIVInvariantFrame`, `table2BianchiIVInvariantFrame_normalized`,
  `table2BianchiIVInvariantFrame_structConst`, `bianchiIV_pde_integrability`.
* **Bianchi V**: `bianchiVMatrix`, `bianchiVMatrix_det`, `isUnit_bianchiVMatrix_det`,
  `structConst_eq_bianchiV_iff`, `commute_bianchiV`, `table2BianchiVInvariantFrame`,
  `table2BianchiVInvariantFrame_normalized`, `table2BianchiVInvariantFrame_structConst`,
  `bianchiV_pde_integrability`.
* **Bianchi VI_h (`h ≠ 0, 1`)**: `bianchiVIMatrix`, `bianchiVIMatrix_det`,
  `isUnit_bianchiVIMatrix_det`, `structConst_eq_bianchiVI_iff`, `commute_bianchiVI`,
  `table2BianchiVIInvariantFrame`, `table2BianchiVIInvariantFrame_normalized`,
  `table2BianchiVIInvariantFrame_structConst`, `bianchiVI_pde_integrability`.

## Source correspondence

* `results.tex`:
  * Section 2 Table 1 (`\label{tab:forms}`, lines 46--51): Bianchi types `I` through `VI_h`.

## Formalization Notes

* In `results.tex:49` (Table 1, Bianchi IV), the printed relation
  `ξ_3(r) = e^r` is replaced by `ξ_3(r) = 1` in `commute_bianchiIV`,
  `table2BianchiIVInvariantFrame`, and `bianchiIV_pde_integrability`. The universal disproof of
  `ξ_3(r) = e^r` and a concrete 3D realization appear in `BianchiFrames.lean`.
-/

public section

noncomputable section

open LieAlgebra Manifold Module TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2408_04938

private lemma hasFDerivAt_triple_mul_const_q (h p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ h * t.2.1) (tripleLinear 0 h 0) (p₀, q₀, r₀) :=
  ((hasFDerivAt_const h (p₀, q₀, r₀)).mul (hasFDerivAt_triple_q p₀ q₀ r₀)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp)

private lemma hasFDerivAt_triple_add_pq (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ t.1 + t.2.1) (tripleLinear 1 1 0) (p₀, q₀, r₀) :=
  ((hasFDerivAt_triple_p p₀ q₀ r₀).add (hasFDerivAt_triple_q p₀ q₀ r₀)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp)

private lemma structConst_eq_table2_of_triples
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [Nonempty M]
    (P : PreKLA I M) (T : BianchiTable2Type)
    (h01 : ∃ x, mlieBracket I (P.ξ 0) (P.ξ 1) x = ∑ c, T.structConst 0 1 c • P.ξ c x)
    (h02 : ∃ x, mlieBracket I (P.ξ 0) (P.ξ 2) x = ∑ c, T.structConst 0 2 c • P.ξ c x)
    (h12 : ∃ x, mlieBracket I (P.ξ 1) (P.ξ 2) x = ∑ c, T.structConst 1 2 c • P.ξ c x) :
    P.structConst = T.structConst := by
  have extract {a b : Fin 3} (hx : ∃ x, mlieBracket I (P.ξ a) (P.ξ b) x =
      ∑ c, T.structConst a b c • P.ξ c x) (c : Fin 3) :
      P.structConst a b c = T.structConst a b c := by
    obtain ⟨x, hx⟩ := hx
    have hbr := (P.bracket_eq a b x).symm.trans hx
    have hrepr := congrArg (fun v ↦ (P.frameAt x).repr v c) hbr
    simp_rw [map_sum, map_smul, ← P.frameAt_apply x, Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one] at hrepr
    simpa [Finset.sum_apply', Finsupp.single_apply] using hrepr
  have h01' := extract h01
  have h02' := extract h02
  have h12' := extract h12
  funext a b c
  match a, b with
  | 0, 0 | 1, 1 | 2, 2 => rw [structConst_self P, T.structConst_self]
  | 0, 1 => exact h01' c
  | 0, 2 => exact h02' c
  | 1, 2 => exact h12' c
  | 1, 0 => rw [structConst_antisymm P 1 0 c, h01' c, T.structConst_antisymm 0 1 c]
  | 2, 0 => rw [structConst_antisymm P 2 0 c, h02' c, T.structConst_antisymm 0 2 c]
  | 2, 1 => rw [structConst_antisymm P 2 1 c, h12' c, T.structConst_antisymm 1 2 c]

/-! ### 1. Bianchi Type I -/

section BianchiI

private lemma bianchiI_structConst_val (a b c : Fin 3) :
    BianchiTable2Type.I.structConst a b c = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- Table 1 coefficient matrix for Bianchi I (`results.tex:46`): the `3 × 3` identity matrix. -/
def bianchiIMatrix (_ _ _ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := 1

theorem bianchiIMatrix_def :
    bianchiIMatrix = fun _ _ _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl

@[simp, grind =] theorem bianchiIMatrix_apply (p q r : ℝ) (i b : Fin 3) :
    bianchiIMatrix p q r i b = if i = b then 1 else 0 := by
  simp [bianchiIMatrix, Matrix.one_apply]

theorem bianchiIMatrix_zero : bianchiIMatrix 0 0 0 = 1 := by rfl

theorem bianchiIMatrix_det (p q r : ℝ) : (bianchiIMatrix p q r).det = 1 :=
  Matrix.det_one

theorem isUnit_bianchiIMatrix_det (p q r : ℝ) : IsUnit (bianchiIMatrix p q r).det := by
  rw [bianchiIMatrix_det]; exact isUnit_one

theorem contDiff_bianchiIMatrix (i b : Fin 3) :
    ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ bianchiIMatrix t.1 t.2.1 t.2.2 i b) := by
  simpa [bianchiIMatrix] using contDiff_const

private def bianchiIMzero : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ _ _ ↦ !![0, 0, 0; 0, 0, 0; 0, 0, 0]

@[simp] private lemma bianchiIMzero_apply (p q r : ℝ) (i b : Fin 3) :
    bianchiIMzero p q r i b = 0 := by
  fin_cases i <;> fin_cases b <;> rfl

private lemma hasFDerivAt_bianchiIMatrix (i b : Fin 3) (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ bianchiIMatrix t.1 t.2.1 t.2.2 i b)
      (tripleLinear (bianchiIMzero p₀ q₀ r₀ i b) (bianchiIMzero p₀ q₀ r₀ i b)
        (bianchiIMzero p₀ q₀ r₀ i b)) (p₀, q₀, r₀) := by
  simpa [bianchiIMatrix] using
    hasFDerivAt_triple_const ((1 : Matrix (Fin 3) (Fin 3) ℝ) i b) p₀ q₀ r₀

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem structConst_eq_bianchiI_iff [Nonempty M] (P : PreKLA I M) :
    P.structConst = BianchiTable2Type.I.structConst ↔
      ∀ x, mlieBracket I (P.ξ 0) (P.ξ 1) x = 0 ∧
        mlieBracket I (P.ξ 0) (P.ξ 2) x = 0 ∧ mlieBracket I (P.ξ 1) (P.ξ 2) x = 0 := by
  constructor
  · intro h x; simp [P.bracket_eq, h, bianchiI_structConst_val]
  · intro h
    obtain ⟨x₀⟩ := ‹Nonempty M›
    have hx := h x₀
    refine structConst_eq_table2_of_triples P .I ⟨x₀, ?_⟩ ⟨x₀, ?_⟩ ⟨x₀, ?_⟩ <;>
      simp [hx, bianchiI_structConst_val]

/-- Table 1 commutator verification for Bianchi I (`results.tex:46`): `[ξ_a, X_i] = 0` for
`X_i = ξ_i`. -/
theorem commute_bianchiI [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.I.structConst) (p q r : M → ℝ)
    (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r) (a i : Fin 3) (x : M) :
    mlieBracket I (P.ξ a)
      (table2Section P p q r hp hq hr bianchiIMatrix contDiff_bianchiIMatrix i) x = 0 := by
  refine ((commute_table2Section_iff P p q r hp hq hr bianchiIMatrix
    bianchiIMzero bianchiIMzero bianchiIMzero
    contDiff_bianchiIMatrix hasFDerivAt_bianchiIMatrix a i).mpr fun b y ↦ ?_) x
  fin_cases a <;> fin_cases i <;> fin_cases b <;>
    simp [hC, bianchiI_structConst_val, -mvfderiv_apply_eq_mfderiv_apply]

/-- Table 1 invariant frame for Bianchi I (`results.tex:46`). -/
def table2BianchiIInvariantFrame [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.I.structConst) : InvariantFrame P :=
  table2InvariantFrameAlg P (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    contMDiff_const contMDiff_const contMDiff_const bianchiIMatrix
    bianchiIMzero bianchiIMzero bianchiIMzero
    contDiff_bianchiIMatrix isUnit_bianchiIMatrix_det hasFDerivAt_bianchiIMatrix
    fun a i b y ↦ by
      fin_cases a <;> fin_cases i <;> fin_cases b <;>
        simp [hC, bianchiI_structConst_val, -mvfderiv_apply_eq_mfderiv_apply]

@[simp, grind =] theorem table2BianchiIInvariantFrame_X [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.I.structConst) (i : Fin 3) :
    (table2BianchiIInvariantFrame P hC).X i = P.ξ i := by
  rw [table2BianchiIInvariantFrame, table2InvariantFrameAlg_X]
  ext x; simp

theorem table2BianchiIInvariantFrame_structConst [FiniteDimensional ℝ E] [PreconnectedSpace M]
    (P : PreKLA I M) (hC : P.structConst = BianchiTable2Type.I.structConst) (x₀ : M)
    (i j : Fin 3) (x : M) :
    mlieBracket I ((table2BianchiIInvariantFrame P hC).X i)
      ((table2BianchiIInvariantFrame P hC).X j) x =
      ∑ k : Fin 3, (-BianchiTable2Type.I.structConst i j k) •
        (table2BianchiIInvariantFrame P hC).X k x := by
  simpa [hC] using invariantFrame_structConst P (table2BianchiIInvariantFrame P hC) x₀
    (fun k ↦ by simp) i j x

end BianchiI

/-! ### 2. Bianchi Type II -/

section BianchiII

private lemma bianchiII_structConst_val (a b c : Fin 3) :
    BianchiTable2Type.II.structConst a b c =
      ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
        ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]],
        ![![0, 0, 0], ![-1, 0, 0], ![0, 0, 0]]] a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- Table 1 coefficient matrix for Bianchi II (`results.tex:47`):
`X_1 = ξ_1`, `X_2 = r ξ_1 + ξ_2`, `X_3 = -q ξ_1 + ξ_3` (0-indexed). -/
def bianchiIIMatrix (_ q r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; r, 1, 0; -q, 0, 1]

theorem bianchiIIMatrix_def :
    bianchiIIMatrix = fun _ q r : ℝ ↦ !![1, 0, 0; r, 1, 0; -q, 0, 1] := by rfl

@[simp, grind =] theorem bianchiIIMatrix_apply (p q r : ℝ) (i b : Fin 3) :
    bianchiIIMatrix p q r i b = ![![1, 0, 0], ![r, 1, 0], ![-q, 0, 1]] i b := by
  rfl

theorem bianchiIIMatrix_zero : bianchiIIMatrix 0 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem bianchiIIMatrix_det (p q r : ℝ) : (bianchiIIMatrix p q r).det = 1 := by
  rw [bianchiIIMatrix, Matrix.det_fin_three]; simp

theorem isUnit_bianchiIIMatrix_det (p q r : ℝ) : IsUnit (bianchiIIMatrix p q r).det := by
  rw [bianchiIIMatrix_det]; exact isUnit_one

theorem contDiff_bianchiIIMatrix (i b : Fin 3) :
    ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ bianchiIIMatrix t.1 t.2.1 t.2.2 i b) := by
  fin_cases i <;> fin_cases b <;> dsimp [bianchiIIMatrix]
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_coordR
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_coordQ.neg
  · exact contDiff_const
  · exact contDiff_const

private def bianchiIIMq : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ _ _ ↦ !![0, 0, 0; 0, 0, 0; -1, 0, 0]

private def bianchiIIMr : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ _ _ ↦ !![0, 0, 0; 1, 0, 0; 0, 0, 0]

private lemma hasFDerivAt_bianchiIIMatrix (i b : Fin 3) (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ bianchiIIMatrix t.1 t.2.1 t.2.2 i b)
      (tripleLinear (bianchiIMzero p₀ q₀ r₀ i b) (bianchiIIMq p₀ q₀ r₀ i b)
        (bianchiIIMr p₀ q₀ r₀ i b)) (p₀, q₀, r₀) := by
  fin_cases i <;> fin_cases b <;> dsimp [bianchiIIMatrix, bianchiIMzero, bianchiIIMq, bianchiIIMr]
  · exact hasFDerivAt_triple_const 1 p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 0 p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 0 p₀ q₀ r₀
  · exact hasFDerivAt_triple_r p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 1 p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 0 p₀ q₀ r₀
  · exact hasFDerivAt_triple_neg_q p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 0 p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 1 p₀ q₀ r₀

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem structConst_eq_bianchiII_iff [Nonempty M] (P : PreKLA I M) :
    P.structConst = BianchiTable2Type.II.structConst ↔
      ∀ x, mlieBracket I (P.ξ 0) (P.ξ 1) x = 0 ∧
        mlieBracket I (P.ξ 0) (P.ξ 2) x = 0 ∧ mlieBracket I (P.ξ 1) (P.ξ 2) x = P.ξ 0 x := by
  constructor
  · intro h x; simp [P.bracket_eq, h, bianchiII_structConst_val, Fin.sum_univ_three]
  · intro h
    obtain ⟨x₀⟩ := ‹Nonempty M›
    have hx := h x₀
    refine structConst_eq_table2_of_triples P .II ⟨x₀, ?_⟩ ⟨x₀, ?_⟩ ⟨x₀, ?_⟩ <;>
      simp [hx, bianchiII_structConst_val, Fin.sum_univ_three]

/-- Table 1 commutator verification for Bianchi II (`results.tex:47`): `[ξ_a, X_i] = 0` when `q, r`
satisfy `ξ(q) = (0, 1, 0)` and `ξ(r) = (0, 0, 1)`. -/
theorem commute_bianchiII [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.II.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, 1, 0] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a) (a i : Fin 3) (x : M) :
    mlieBracket I (P.ξ a)
      (table2Section P p q r hp hq hr bianchiIIMatrix contDiff_bianchiIIMatrix i) x = 0 := by
  refine ((commute_table2Section_iff P p q r hp hq hr bianchiIIMatrix
    bianchiIMzero bianchiIIMq bianchiIIMr
    contDiff_bianchiIIMatrix hasFDerivAt_bianchiIIMatrix a i).mpr fun b y ↦ ?_) x
  rw [hq_pde a y, hr_pde a y]
  fin_cases a <;> fin_cases i <;> fin_cases b <;>
    simp [hC, bianchiII_structConst_val, Fin.sum_univ_three, bianchiIIMq, bianchiIIMr,
      -mvfderiv_apply_eq_mfderiv_apply]

/-- Table 1 invariant frame for Bianchi II (`results.tex:47`). -/
def table2BianchiIIInvariantFrame [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.II.structConst)
    (q r : M → ℝ) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q) (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, 1, 0] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a) : InvariantFrame P :=
  table2InvariantFrameAlg P (fun _ ↦ 0) q r contMDiff_const hq hr bianchiIIMatrix
    bianchiIMzero bianchiIIMq bianchiIIMr
    contDiff_bianchiIIMatrix isUnit_bianchiIIMatrix_det hasFDerivAt_bianchiIIMatrix
    fun a i b y ↦ by
      rw [hq_pde a y, hr_pde a y]
      fin_cases a <;> fin_cases i <;> fin_cases b <;>
        simp [hC, bianchiII_structConst_val, Fin.sum_univ_three, bianchiIIMq, bianchiIIMr,
          -mvfderiv_apply_eq_mfderiv_apply]

@[simp, grind =] theorem table2BianchiIIInvariantFrame_X [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.II.structConst)
    (q r : M → ℝ) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q) (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, 1, 0] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a) (i : Fin 3) :
    (table2BianchiIIInvariantFrame P hC q r hq hr hq_pde hr_pde).X i =
      table2Section P (fun _ ↦ 0) q r contMDiff_const hq hr
        bianchiIIMatrix contDiff_bianchiIIMatrix i :=
  table2InvariantFrameAlg_X ..

theorem table2BianchiIIInvariantFrame_normalized [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.II.structConst)
    (q r : M → ℝ) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q) (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, 1, 0] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a)
    {x₀ : M} (hq0 : q x₀ = 0) (hr0 : r x₀ = 0) (i : Fin 3) :
    (table2BianchiIIInvariantFrame P hC q r hq hr hq_pde hr_pde).X i x₀ = P.ξ i x₀ := by
  rw [table2BianchiIIInvariantFrame_X]
  exact table2Section_normalized P (fun _ ↦ 0) q r contMDiff_const hq hr
    bianchiIIMatrix contDiff_bianchiIIMatrix bianchiIIMatrix_zero rfl hq0 hr0 i

theorem table2BianchiIIInvariantFrame_structConst [FiniteDimensional ℝ E] [PreconnectedSpace M]
    (P : PreKLA I M) (hC : P.structConst = BianchiTable2Type.II.structConst)
    (q r : M → ℝ) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q) (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, 1, 0] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a)
    {x₀ : M} (hq0 : q x₀ = 0) (hr0 : r x₀ = 0) (i j : Fin 3) (x : M) :
    mlieBracket I ((table2BianchiIIInvariantFrame P hC q r hq hr hq_pde hr_pde).X i)
      ((table2BianchiIIInvariantFrame P hC q r hq hr hq_pde hr_pde).X j) x =
      ∑ k : Fin 3, (-BianchiTable2Type.II.structConst i j k) •
        (table2BianchiIIInvariantFrame P hC q r hq hr hq_pde hr_pde).X k x := by
  simpa [hC] using invariantFrame_structConst P
    (table2BianchiIIInvariantFrame P hC q r hq hr hq_pde hr_pde) x₀
    (table2BianchiIIInvariantFrame_normalized P hC q r hq hr hq_pde hr_pde hq0 hr0) i j x

/-- Frobenius PDE integrability for Bianchi II (`results.tex:47`). -/
theorem bianchiII_pde_integrability (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.II.structConst) (a b : Fin 3) (x : M) :
    (∑ c : Fin 3, P.structConst a b c * ![(0 : ℝ), 1, 0] c =
      mvfderiv I (fun _ ↦ ![(0 : ℝ), 1, 0] b) x (P.ξ a x) -
        mvfderiv I (fun _ ↦ ![(0 : ℝ), 1, 0] a) x (P.ξ b x)) ∧
    (∑ c : Fin 3, P.structConst a b c * ![(0 : ℝ), 0, 1] c =
      mvfderiv I (fun _ ↦ ![(0 : ℝ), 0, 1] b) x (P.ξ a x) -
        mvfderiv I (fun _ ↦ ![(0 : ℝ), 0, 1] a) x (P.ξ b x)) := by
  constructor <;>
    · rw [mvfderiv_const, mvfderiv_const, zero_apply, zero_apply, sub_zero]
      fin_cases a <;> fin_cases b <;>
        simp [hC, bianchiII_structConst_val, Fin.sum_univ_three]

end BianchiII

/-! ### 3. Bianchi Type III -/

section BianchiIII

private lemma bianchiIII_structConst_val (a b c : Fin 3) :
    BianchiTable2Type.III.structConst a b c =
      ![![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]],
        ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
        ![![-1, 0, 0], ![0, 0, 0], ![0, 0, 0]]] a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- Table 1 coefficient matrix for Bianchi III (`results.tex:48`):
`X_1 = e^r ξ_1`, `X_2 = ξ_2`, `X_3 = -p ξ_1 + ξ_3` (0-indexed). -/
def bianchiIIIMatrix (p _ r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.exp r, 0, 0; 0, 1, 0; -p, 0, 1]

theorem bianchiIIIMatrix_def :
    bianchiIIIMatrix = fun p _ r : ℝ ↦ !![Real.exp r, 0, 0; 0, 1, 0; -p, 0, 1] := by rfl

@[simp, grind =] theorem bianchiIIIMatrix_apply (p q r : ℝ) (i b : Fin 3) :
    bianchiIIIMatrix p q r i b = ![![Real.exp r, 0, 0], ![0, 1, 0], ![-p, 0, 1]] i b := by
  rfl

theorem bianchiIIIMatrix_zero : bianchiIIIMatrix 0 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem bianchiIIIMatrix_det (p q r : ℝ) : (bianchiIIIMatrix p q r).det = Real.exp r := by
  rw [bianchiIIIMatrix, Matrix.det_fin_three]; simp

theorem isUnit_bianchiIIIMatrix_det (p q r : ℝ) : IsUnit (bianchiIIIMatrix p q r).det := by
  rw [bianchiIIIMatrix_det]; exact (Real.exp_pos r).ne'.isUnit

theorem contDiff_bianchiIIIMatrix (i b : Fin 3) :
    ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ bianchiIIIMatrix t.1 t.2.1 t.2.2 i b) := by
  fin_cases i <;> fin_cases b <;> dsimp [bianchiIIIMatrix]
  · exact Real.contDiff_exp.comp contDiff_coordR
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_coordP.neg
  · exact contDiff_const
  · exact contDiff_const

private def bianchiIIIMp : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ _ _ ↦ !![0, 0, 0; 0, 0, 0; -1, 0, 0]

private def bianchiIIIMr : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ _ r ↦ !![Real.exp r, 0, 0; 0, 0, 0; 0, 0, 0]

private lemma hasFDerivAt_bianchiIIIMatrix (i b : Fin 3) (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ bianchiIIIMatrix t.1 t.2.1 t.2.2 i b)
      (tripleLinear (bianchiIIIMp p₀ q₀ r₀ i b) (bianchiIMzero p₀ q₀ r₀ i b)
        (bianchiIIIMr p₀ q₀ r₀ i b)) (p₀, q₀, r₀) := by
  fin_cases i <;> fin_cases b <;>
    dsimp [bianchiIIIMatrix, bianchiIIIMp, bianchiIMzero, bianchiIIIMr]
  · simpa using hasFDerivAt_triple_exp_mul_r 1 p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 0 p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 0 p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 0 p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 1 p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 0 p₀ q₀ r₀
  · exact hasFDerivAt_triple_neg_p p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 0 p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 1 p₀ q₀ r₀

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem structConst_eq_bianchiIII_iff [Nonempty M] (P : PreKLA I M) :
    P.structConst = BianchiTable2Type.III.structConst ↔
      ∀ x, mlieBracket I (P.ξ 0) (P.ξ 1) x = 0 ∧
        mlieBracket I (P.ξ 0) (P.ξ 2) x = P.ξ 0 x ∧ mlieBracket I (P.ξ 1) (P.ξ 2) x = 0 := by
  constructor
  · intro h x; simp [P.bracket_eq, h, bianchiIII_structConst_val, Fin.sum_univ_three]
  · intro h
    obtain ⟨x₀⟩ := ‹Nonempty M›
    have hx := h x₀
    refine structConst_eq_table2_of_triples P .III ⟨x₀, ?_⟩ ⟨x₀, ?_⟩ ⟨x₀, ?_⟩ <;>
      simp [hx, bianchiIII_structConst_val, Fin.sum_univ_three]

/-- Table 1 commutator verification for Bianchi III (`results.tex:48`): `[ξ_a, X_i] = 0` when `p, r`
satisfy `ξ(p) = (1, 0, p)` and `ξ(r) = (0, 0, 1)`. -/
theorem commute_bianchiIII [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.III.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a) (a i : Fin 3) (x : M) :
    mlieBracket I (P.ξ a)
      (table2Section P p q r hp hq hr bianchiIIIMatrix contDiff_bianchiIIIMatrix i) x = 0 := by
  refine ((commute_table2Section_iff P p q r hp hq hr bianchiIIIMatrix bianchiIIIMp
    bianchiIMzero bianchiIIIMr
    contDiff_bianchiIIIMatrix hasFDerivAt_bianchiIIIMatrix a i).mpr fun b y ↦ ?_) x
  rw [hp_pde a y, hr_pde a y]
  fin_cases a <;> fin_cases i <;> fin_cases b <;>
    simp [hC, bianchiIII_structConst_val, Fin.sum_univ_three, bianchiIIIMp, bianchiIIIMr,
      -mvfderiv_apply_eq_mfderiv_apply]

/-- Table 1 invariant frame for Bianchi III (`results.tex:48`). -/
def table2BianchiIIIInvariantFrame [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.III.structConst)
    (p r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a) : InvariantFrame P :=
  table2InvariantFrameAlg P p (fun _ ↦ 0) r hp contMDiff_const hr bianchiIIIMatrix
    bianchiIIIMp bianchiIMzero bianchiIIIMr
    contDiff_bianchiIIIMatrix isUnit_bianchiIIIMatrix_det hasFDerivAt_bianchiIIIMatrix
    fun a i b y ↦ by
      rw [hp_pde a y, hr_pde a y]
      fin_cases a <;> fin_cases i <;> fin_cases b <;>
        simp [hC, bianchiIII_structConst_val, Fin.sum_univ_three, bianchiIIIMp, bianchiIIIMr,
          -mvfderiv_apply_eq_mfderiv_apply]

@[simp, grind =] theorem table2BianchiIIIInvariantFrame_X [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.III.structConst)
    (p r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a) (i : Fin 3) :
    (table2BianchiIIIInvariantFrame P hC p r hp hr hp_pde hr_pde).X i =
      table2Section P p (fun _ ↦ 0) r hp contMDiff_const hr
        bianchiIIIMatrix contDiff_bianchiIIIMatrix i :=
  table2InvariantFrameAlg_X ..

theorem table2BianchiIIIInvariantFrame_normalized [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.III.structConst)
    (p r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a)
    {x₀ : M} (hp0 : p x₀ = 0) (hr0 : r x₀ = 0) (i : Fin 3) :
    (table2BianchiIIIInvariantFrame P hC p r hp hr hp_pde hr_pde).X i x₀ = P.ξ i x₀ := by
  rw [table2BianchiIIIInvariantFrame_X]
  exact table2Section_normalized P p (fun _ ↦ 0) r hp contMDiff_const hr
    bianchiIIIMatrix contDiff_bianchiIIIMatrix bianchiIIIMatrix_zero hp0 rfl hr0 i

theorem table2BianchiIIIInvariantFrame_structConst [FiniteDimensional ℝ E] [PreconnectedSpace M]
    (P : PreKLA I M) (hC : P.structConst = BianchiTable2Type.III.structConst)
    (p r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a)
    {x₀ : M} (hp0 : p x₀ = 0) (hr0 : r x₀ = 0) (i j : Fin 3) (x : M) :
    mlieBracket I ((table2BianchiIIIInvariantFrame P hC p r hp hr hp_pde hr_pde).X i)
      ((table2BianchiIIIInvariantFrame P hC p r hp hr hp_pde hr_pde).X j) x =
      ∑ k : Fin 3, (-BianchiTable2Type.III.structConst i j k) •
        (table2BianchiIIIInvariantFrame P hC p r hp hr hp_pde hr_pde).X k x := by
  simpa [hC] using invariantFrame_structConst P
    (table2BianchiIIIInvariantFrame P hC p r hp hr hp_pde hr_pde) x₀
    (table2BianchiIIIInvariantFrame_normalized P hC p r hp hr hp_pde hr_pde hp0 hr0) i j x

/-- Frobenius PDE integrability for Bianchi III (`results.tex:48`). -/
theorem bianchiIII_pde_integrability (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.III.structConst)
    (p : M → ℝ) (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x] a)
    (a b : Fin 3) (x : M) :
    (∑ c : Fin 3, P.structConst a b c * ![(1 : ℝ), 0, p x] c =
      mvfderiv I (fun y ↦ ![(1 : ℝ), 0, p y] b) x (P.ξ a x) -
        mvfderiv I (fun y ↦ ![(1 : ℝ), 0, p y] a) x (P.ξ b x)) ∧
    (∑ c : Fin 3, P.structConst a b c * ![(0 : ℝ), 0, 1] c =
      mvfderiv I (fun _ ↦ ![(0 : ℝ), 0, (1 : ℝ)] b) x (P.ξ a x) -
        mvfderiv I (fun _ ↦ ![(0 : ℝ), 0, (1 : ℝ)] a) x (P.ξ b x)) := by
  constructor
  · fin_cases a <;> fin_cases b <;>
      simp [hC, bianchiIII_structConst_val, Fin.sum_univ_three, mvfderiv_const, hp_pde]
  · rw [mvfderiv_const, mvfderiv_const, zero_apply, zero_apply, sub_zero]
    fin_cases a <;> fin_cases b <;>
      simp [hC, bianchiIII_structConst_val, Fin.sum_univ_three]

end BianchiIII

/-! ### 4. Bianchi Type IV (Repaired `ξ_3(r) = 1`) -/

section BianchiIV

private lemma bianchiIV_structConst_val (a b c : Fin 3) :
    BianchiTable2Type.IV.structConst a b c =
      ![![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]],
        ![![0, 0, 0], ![0, 0, 0], ![1, 1, 0]],
        ![![-1, 0, 0], ![-1, -1, 0], ![0, 0, 0]]] a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- Table 1 coefficient matrix for Bianchi IV (`results.tex:49`):
`X_1 = e^r ξ_1`, `X_2 = r e^r ξ_1 + e^r ξ_2`, `X_3 = -(p + q) ξ_1 - q ξ_2 + ξ_3` (0-indexed). -/
def bianchiIVMatrix (p q r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.exp r, 0, 0; r * Real.exp r, Real.exp r, 0; -(p + q), -q, 1]

theorem bianchiIVMatrix_def :
    bianchiIVMatrix = fun p q r : ℝ ↦
      !![Real.exp r, 0, 0; r * Real.exp r, Real.exp r, 0; -(p + q), -q, 1] := by rfl

@[simp, grind =] theorem bianchiIVMatrix_apply (p q r : ℝ) (i b : Fin 3) :
    bianchiIVMatrix p q r i b =
      ![![Real.exp r, 0, 0], ![r * Real.exp r, Real.exp r, 0], ![-(p + q), -q, 1]] i b := by
  rfl

theorem bianchiIVMatrix_zero : bianchiIVMatrix 0 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem bianchiIVMatrix_det (p q r : ℝ) : (bianchiIVMatrix p q r).det = Real.exp (2 * r) := by
  rw [bianchiIVMatrix, Matrix.det_fin_three]; simp [← Real.exp_add, two_mul]

theorem isUnit_bianchiIVMatrix_det (p q r : ℝ) : IsUnit (bianchiIVMatrix p q r).det := by
  rw [bianchiIVMatrix_det]; exact (Real.exp_pos _).ne'.isUnit

theorem contDiff_bianchiIVMatrix (i b : Fin 3) :
    ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ bianchiIVMatrix t.1 t.2.1 t.2.2 i b) := by
  fin_cases i <;> fin_cases b <;> dsimp [bianchiIVMatrix]
  · exact Real.contDiff_exp.comp contDiff_coordR
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_coordR.mul (Real.contDiff_exp.comp contDiff_coordR)
  · exact Real.contDiff_exp.comp contDiff_coordR
  · exact contDiff_const
  · exact (contDiff_coordP.add contDiff_coordQ).neg
  · exact contDiff_coordQ.neg
  · exact contDiff_const

private def bianchiIVMp : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ _ _ ↦ !![0, 0, 0; 0, 0, 0; -1, 0, 0]

private def bianchiIVMq : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ _ _ ↦ !![0, 0, 0; 0, 0, 0; -1, -1, 0]

private def bianchiIVMr : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ _ r ↦ !![Real.exp r, 0, 0; (1 + r) * Real.exp r, Real.exp r, 0; 0, 0, 0]

private lemma hasFDerivAt_bianchiIVMatrix (i b : Fin 3) (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ bianchiIVMatrix t.1 t.2.1 t.2.2 i b)
      (tripleLinear (bianchiIVMp p₀ q₀ r₀ i b) (bianchiIVMq p₀ q₀ r₀ i b)
        (bianchiIVMr p₀ q₀ r₀ i b)) (p₀, q₀, r₀) := by
  fin_cases i <;> fin_cases b <;> dsimp [bianchiIVMatrix, bianchiIVMp, bianchiIVMq, bianchiIVMr]
  · simpa using hasFDerivAt_triple_exp_mul_r 1 p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 0 p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 0 p₀ q₀ r₀
  · exact hasFDerivAt_triple_r_exp_r p₀ q₀ r₀
  · simpa using hasFDerivAt_triple_exp_mul_r 1 p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 0 p₀ q₀ r₀
  · exact hasFDerivAt_triple_neg_add_pq p₀ q₀ r₀
  · exact hasFDerivAt_triple_neg_q p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 1 p₀ q₀ r₀

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem structConst_eq_bianchiIV_iff [Nonempty M] (P : PreKLA I M) :
    P.structConst = BianchiTable2Type.IV.structConst ↔
      ∀ x, mlieBracket I (P.ξ 0) (P.ξ 1) x = 0 ∧
        mlieBracket I (P.ξ 0) (P.ξ 2) x = P.ξ 0 x ∧
        mlieBracket I (P.ξ 1) (P.ξ 2) x = P.ξ 0 x + P.ξ 1 x := by
  constructor
  · intro h x; simp [P.bracket_eq, h, bianchiIV_structConst_val, Fin.sum_univ_three]
  · intro h
    obtain ⟨x₀⟩ := ‹Nonempty M›
    have hx := h x₀
    refine structConst_eq_table2_of_triples P .IV ⟨x₀, ?_⟩ ⟨x₀, ?_⟩ ⟨x₀, ?_⟩ <;>
      simp [hx, bianchiIV_structConst_val, Fin.sum_univ_three]

/-- Repaired Table 1 commutator verification for Bianchi IV (`results.tex:49`, with `ξ_3(r) = 1`
replacing `ξ_3(r) = e^r`): `[ξ_a, X_i] = 0`. -/
theorem commute_bianchiIV [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.IV.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x + q x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, 1, q x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a) (a i : Fin 3) (x : M) :
    mlieBracket I (P.ξ a)
      (table2Section P p q r hp hq hr bianchiIVMatrix contDiff_bianchiIVMatrix i) x = 0 := by
  refine commute_table2Section_of_pde P p q r hp hq hr bianchiIVMatrix
    bianchiIVMp bianchiIVMq bianchiIVMr contDiff_bianchiIVMatrix hasFDerivAt_bianchiIVMatrix
    (fun a p₀ q₀ _ ↦ ![1, 0, p₀ + q₀] a) (fun a _ q₀ _ ↦ ![0, 1, q₀] a)
    (fun a _ _ _ ↦ ![0, 0, 1] a) hp_pde hq_pde hr_pde ?_ a i x
  intro p₀ q₀ r₀ a i b
  fin_cases a <;> fin_cases i <;> fin_cases b <;>
    simp [hC, bianchiIV_structConst_val, Fin.sum_univ_three,
      bianchiIVMp, bianchiIVMq, bianchiIVMr] <;> ring

/-- Repaired Table 1 invariant frame for Bianchi IV (`results.tex:49`, with `ξ_3(r) = 1`). -/
def table2BianchiIVInvariantFrame [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.IV.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x + q x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, 1, q x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a) : InvariantFrame P :=
  table2InvariantFrame P p q r hp hq hr bianchiIVMatrix bianchiIVMp bianchiIVMq bianchiIVMr
    contDiff_bianchiIVMatrix isUnit_bianchiIVMatrix_det hasFDerivAt_bianchiIVMatrix
    (fun a p₀ q₀ _ ↦ ![1, 0, p₀ + q₀] a) (fun a _ q₀ _ ↦ ![0, 1, q₀] a)
    (fun a _ _ _ ↦ ![0, 0, 1] a) hp_pde hq_pde hr_pde
    fun p₀ q₀ r₀ a i b ↦ by
      fin_cases a <;> fin_cases i <;> fin_cases b <;>
        simp [hC, bianchiIV_structConst_val, Fin.sum_univ_three,
          bianchiIVMp, bianchiIVMq, bianchiIVMr] <;> ring

@[simp, grind =] theorem table2BianchiIVInvariantFrame_X [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.IV.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x + q x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, 1, q x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a) (i : Fin 3) :
    (table2BianchiIVInvariantFrame P hC p q r hp hq hr hp_pde hq_pde hr_pde).X i =
      table2Section P p q r hp hq hr bianchiIVMatrix contDiff_bianchiIVMatrix i :=
  table2InvariantFrame_X ..

theorem table2BianchiIVInvariantFrame_normalized [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.IV.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x + q x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, 1, q x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a)
    {x₀ : M} (hp0 : p x₀ = 0) (hq0 : q x₀ = 0) (hr0 : r x₀ = 0) (i : Fin 3) :
    (table2BianchiIVInvariantFrame P hC p q r hp hq hr hp_pde hq_pde hr_pde).X i x₀ =
      P.ξ i x₀ := by
  rw [table2BianchiIVInvariantFrame_X]
  exact table2Section_normalized P p q r hp hq hr bianchiIVMatrix contDiff_bianchiIVMatrix
    bianchiIVMatrix_zero hp0 hq0 hr0 i

theorem table2BianchiIVInvariantFrame_structConst [FiniteDimensional ℝ E] [PreconnectedSpace M]
    (P : PreKLA I M) (hC : P.structConst = BianchiTable2Type.IV.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x + q x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, 1, q x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a)
    {x₀ : M} (hp0 : p x₀ = 0) (hq0 : q x₀ = 0) (hr0 : r x₀ = 0) (i j : Fin 3) (x : M) :
    mlieBracket I ((table2BianchiIVInvariantFrame P hC p q r hp hq hr hp_pde hq_pde hr_pde).X i)
      ((table2BianchiIVInvariantFrame P hC p q r hp hq hr hp_pde hq_pde hr_pde).X j) x =
      ∑ k : Fin 3, (-BianchiTable2Type.IV.structConst i j k) •
        (table2BianchiIVInvariantFrame P hC p q r hp hq hr hp_pde hq_pde hr_pde).X k x := by
  simpa [hC] using invariantFrame_structConst P
    (table2BianchiIVInvariantFrame P hC p q r hp hq hr hp_pde hq_pde hr_pde) x₀
    (table2BianchiIVInvariantFrame_normalized P hC p q r hp hq hr hp_pde hq_pde hr_pde
      hp0 hq0 hr0) i j x

/-- Frobenius PDE integrability for the repaired Bianchi IV PDE system (`ξ_3(r) = 1`). -/
theorem bianchiIV_pde_integrability (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.IV.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x + q x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, 1, q x] a)
    (a b : Fin 3) (x : M) :
    (∑ c : Fin 3, P.structConst a b c * ![1, 0, p x + q x] c =
      mvfderiv I (fun y ↦ ![1, 0, p y + q y] b) x (P.ξ a x) -
        mvfderiv I (fun y ↦ ![1, 0, p y + q y] a) x (P.ξ b x)) ∧
    (∑ c : Fin 3, P.structConst a b c * ![0, 1, q x] c =
      mvfderiv I (fun y ↦ ![0, 1, q y] b) x (P.ξ a x) -
        mvfderiv I (fun y ↦ ![0, 1, q y] a) x (P.ξ b x)) ∧
    (∑ c : Fin 3, P.structConst a b c * ![(0 : ℝ), 0, 1] c =
      mvfderiv I (fun _ ↦ ![(0 : ℝ), 0, (1 : ℝ)] b) x (P.ξ a x) -
        mvfderiv I (fun _ ↦ ![(0 : ℝ), 0, (1 : ℝ)] a) x (P.ξ b x)) := by
  have hpq (k : Fin 3) : mvfderiv I (fun y ↦ p y + q y) x (P.ξ k x) =
      ![1, 0, p x + q x] k + ![0, 1, q x] k := by
    have hcomp := mvfderiv_triple_comp (F := fun u v _ ↦ u + v)
      (hp.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))
      (hr.mdifferentiableAt (by simp)) (hasFDerivAt_triple_add_pq (p x) (q x) (r x)) (P.ξ k x)
    rw [hp_pde k x, hq_pde k x, one_mul, one_mul, zero_mul, add_zero] at hcomp
    exact hcomp
  refine ⟨?_, ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;>
      simp [hC, bianchiIV_structConst_val, Fin.sum_univ_three, mvfderiv_const, hpq]
  · fin_cases a <;> fin_cases b <;>
      simp [hC, bianchiIV_structConst_val, Fin.sum_univ_three, mvfderiv_const, hq_pde]
  · rw [mvfderiv_const, mvfderiv_const, zero_apply, zero_apply, sub_zero]
    fin_cases a <;> fin_cases b <;>
      simp [hC, bianchiIV_structConst_val, Fin.sum_univ_three]

end BianchiIV

/-! ### 5. Bianchi Type V -/

section BianchiV

private lemma bianchiV_structConst_val (a b c : Fin 3) :
    BianchiTable2Type.V.structConst a b c =
      ![![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]],
        ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]],
        ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 0]]] a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- Table 1 coefficient matrix for Bianchi V (`results.tex:50`):
`X_1 = e^r ξ_1`, `X_2 = e^r ξ_2`, `X_3 = -p ξ_1 - q ξ_2 + ξ_3` (0-indexed). -/
def bianchiVMatrix (p q r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.exp r, 0, 0; 0, Real.exp r, 0; -p, -q, 1]

theorem bianchiVMatrix_def :
    bianchiVMatrix = fun p q r : ℝ ↦
      !![Real.exp r, 0, 0; 0, Real.exp r, 0; -p, -q, 1] := by rfl

@[simp, grind =] theorem bianchiVMatrix_apply (p q r : ℝ) (i b : Fin 3) :
    bianchiVMatrix p q r i b =
      ![![Real.exp r, 0, 0], ![0, Real.exp r, 0], ![-p, -q, 1]] i b := by rfl

theorem bianchiVMatrix_zero : bianchiVMatrix 0 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem bianchiVMatrix_det (p q r : ℝ) : (bianchiVMatrix p q r).det = Real.exp (2 * r) := by
  rw [bianchiVMatrix, Matrix.det_fin_three]; simp [← Real.exp_add, two_mul]

theorem isUnit_bianchiVMatrix_det (p q r : ℝ) : IsUnit (bianchiVMatrix p q r).det := by
  rw [bianchiVMatrix_det]; exact (Real.exp_pos _).ne'.isUnit

theorem contDiff_bianchiVMatrix (i b : Fin 3) :
    ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ bianchiVMatrix t.1 t.2.1 t.2.2 i b) := by
  fin_cases i <;> fin_cases b <;> dsimp [bianchiVMatrix]
  · exact Real.contDiff_exp.comp contDiff_coordR
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact Real.contDiff_exp.comp contDiff_coordR
  · exact contDiff_const
  · exact contDiff_coordP.neg
  · exact contDiff_coordQ.neg
  · exact contDiff_const

private def bianchiVMp : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ _ _ ↦ !![0, 0, 0; 0, 0, 0; -1, 0, 0]

private def bianchiVMq : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ _ _ ↦ !![0, 0, 0; 0, 0, 0; 0, -1, 0]

private def bianchiVMr : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ _ r ↦ !![Real.exp r, 0, 0; 0, Real.exp r, 0; 0, 0, 0]

private lemma hasFDerivAt_bianchiVMatrix (i b : Fin 3) (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ bianchiVMatrix t.1 t.2.1 t.2.2 i b)
      (tripleLinear (bianchiVMp p₀ q₀ r₀ i b) (bianchiVMq p₀ q₀ r₀ i b)
        (bianchiVMr p₀ q₀ r₀ i b)) (p₀, q₀, r₀) := by
  fin_cases i <;> fin_cases b <;> dsimp [bianchiVMatrix, bianchiVMp, bianchiVMq, bianchiVMr]
  · simpa using hasFDerivAt_triple_exp_mul_r 1 p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 0 p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 0 p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 0 p₀ q₀ r₀
  · simpa using hasFDerivAt_triple_exp_mul_r 1 p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 0 p₀ q₀ r₀
  · exact hasFDerivAt_triple_neg_p p₀ q₀ r₀
  · exact hasFDerivAt_triple_neg_q p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 1 p₀ q₀ r₀

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem structConst_eq_bianchiV_iff [Nonempty M] (P : PreKLA I M) :
    P.structConst = BianchiTable2Type.V.structConst ↔
      ∀ x, mlieBracket I (P.ξ 0) (P.ξ 1) x = 0 ∧
        mlieBracket I (P.ξ 0) (P.ξ 2) x = P.ξ 0 x ∧
        mlieBracket I (P.ξ 1) (P.ξ 2) x = P.ξ 1 x := by
  constructor
  · intro h x; simp [P.bracket_eq, h, bianchiV_structConst_val, Fin.sum_univ_three]
  · intro h
    obtain ⟨x₀⟩ := ‹Nonempty M›
    have hx := h x₀
    refine structConst_eq_table2_of_triples P .V ⟨x₀, ?_⟩ ⟨x₀, ?_⟩ ⟨x₀, ?_⟩ <;>
      simp [hx, bianchiV_structConst_val, Fin.sum_univ_three]

/-- Table 1 commutator verification for Bianchi V (`results.tex:50`). -/
theorem commute_bianchiV [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.V.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, 1, q x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a) (a i : Fin 3) (x : M) :
    mlieBracket I (P.ξ a)
      (table2Section P p q r hp hq hr bianchiVMatrix contDiff_bianchiVMatrix i) x = 0 := by
  refine commute_table2Section_of_pde P p q r hp hq hr bianchiVMatrix
    bianchiVMp bianchiVMq bianchiVMr contDiff_bianchiVMatrix hasFDerivAt_bianchiVMatrix
    (fun a p₀ _ _ ↦ ![1, 0, p₀] a) (fun a _ q₀ _ ↦ ![0, 1, q₀] a)
    (fun a _ _ _ ↦ ![0, 0, 1] a) hp_pde hq_pde hr_pde ?_ a i x
  intro p₀ q₀ r₀ a i b
  fin_cases a <;> fin_cases i <;> fin_cases b <;>
    simp [hC, bianchiV_structConst_val, Fin.sum_univ_three,
      bianchiVMp, bianchiVMq, bianchiVMr]

/-- Table 1 invariant frame for Bianchi V (`results.tex:50`). -/
def table2BianchiVInvariantFrame [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.V.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, 1, q x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a) : InvariantFrame P :=
  table2InvariantFrame P p q r hp hq hr bianchiVMatrix bianchiVMp bianchiVMq bianchiVMr
    contDiff_bianchiVMatrix isUnit_bianchiVMatrix_det hasFDerivAt_bianchiVMatrix
    (fun a p₀ _ _ ↦ ![1, 0, p₀] a) (fun a _ q₀ _ ↦ ![0, 1, q₀] a)
    (fun a _ _ _ ↦ ![0, 0, 1] a) hp_pde hq_pde hr_pde
    fun p₀ q₀ r₀ a i b ↦ by
      fin_cases a <;> fin_cases i <;> fin_cases b <;>
        simp [hC, bianchiV_structConst_val, Fin.sum_univ_three,
          bianchiVMp, bianchiVMq, bianchiVMr]

@[simp, grind =] theorem table2BianchiVInvariantFrame_X [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.V.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, 1, q x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a) (i : Fin 3) :
    (table2BianchiVInvariantFrame P hC p q r hp hq hr hp_pde hq_pde hr_pde).X i =
      table2Section P p q r hp hq hr bianchiVMatrix contDiff_bianchiVMatrix i :=
  table2InvariantFrame_X ..

theorem table2BianchiVInvariantFrame_normalized [FiniteDimensional ℝ E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.V.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, 1, q x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a)
    {x₀ : M} (hp0 : p x₀ = 0) (hq0 : q x₀ = 0) (hr0 : r x₀ = 0) (i : Fin 3) :
    (table2BianchiVInvariantFrame P hC p q r hp hq hr hp_pde hq_pde hr_pde).X i x₀ =
      P.ξ i x₀ := by
  rw [table2BianchiVInvariantFrame_X]
  exact table2Section_normalized P p q r hp hq hr bianchiVMatrix contDiff_bianchiVMatrix
    bianchiVMatrix_zero hp0 hq0 hr0 i

theorem table2BianchiVInvariantFrame_structConst [FiniteDimensional ℝ E] [PreconnectedSpace M]
    (P : PreKLA I M) (hC : P.structConst = BianchiTable2Type.V.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, 1, q x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a)
    {x₀ : M} (hp0 : p x₀ = 0) (hq0 : q x₀ = 0) (hr0 : r x₀ = 0) (i j : Fin 3) (x : M) :
    mlieBracket I ((table2BianchiVInvariantFrame P hC p q r hp hq hr hp_pde hq_pde hr_pde).X i)
      ((table2BianchiVInvariantFrame P hC p q r hp hq hr hp_pde hq_pde hr_pde).X j) x =
      ∑ k : Fin 3, (-BianchiTable2Type.V.structConst i j k) •
        (table2BianchiVInvariantFrame P hC p q r hp hq hr hp_pde hq_pde hr_pde).X k x := by
  simpa [hC] using invariantFrame_structConst P
    (table2BianchiVInvariantFrame P hC p q r hp hq hr hp_pde hq_pde hr_pde) x₀
    (table2BianchiVInvariantFrame_normalized P hC p q r hp hq hr hp_pde hq_pde hr_pde
      hp0 hq0 hr0) i j x

/-- Frobenius PDE integrability for Bianchi V (`results.tex:50`). -/
theorem bianchiV_pde_integrability (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.V.structConst)
    (p q : M → ℝ)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, 1, q x] a)
    (a b : Fin 3) (x : M) :
    (∑ c : Fin 3, P.structConst a b c * ![1, 0, p x] c =
      mvfderiv I (fun y ↦ ![1, 0, p y] b) x (P.ξ a x) -
        mvfderiv I (fun y ↦ ![1, 0, p y] a) x (P.ξ b x)) ∧
    (∑ c : Fin 3, P.structConst a b c * ![0, 1, q x] c =
      mvfderiv I (fun y ↦ ![0, 1, q y] b) x (P.ξ a x) -
        mvfderiv I (fun y ↦ ![0, 1, q y] a) x (P.ξ b x)) ∧
    (∑ c : Fin 3, P.structConst a b c * ![(0 : ℝ), 0, 1] c =
      mvfderiv I (fun _ ↦ ![(0 : ℝ), 0, (1 : ℝ)] b) x (P.ξ a x) -
        mvfderiv I (fun _ ↦ ![(0 : ℝ), 0, (1 : ℝ)] a) x (P.ξ b x)) := by
  refine ⟨?_, ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;>
      simp [hC, bianchiV_structConst_val, Fin.sum_univ_three, mvfderiv_const, hp_pde]
  · fin_cases a <;> fin_cases b <;>
      simp [hC, bianchiV_structConst_val, Fin.sum_univ_three, mvfderiv_const, hq_pde]
  · rw [mvfderiv_const, mvfderiv_const, zero_apply, zero_apply, sub_zero]
    fin_cases a <;> fin_cases b <;>
      simp [hC, bianchiV_structConst_val, Fin.sum_univ_three]

end BianchiV

/-! ### 6. Bianchi Type VI_h (`h ≠ 0, 1`) -/

section BianchiVI

private lemma bianchiVI_structConst_val (h : ℝ) (hh0 : h ≠ 0) (hh1 : h ≠ 1) (a b c : Fin 3) :
    (BianchiTable2Type.VI h hh0 hh1).structConst a b c =
      ![![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]],
        ![![0, 0, 0], ![0, 0, 0], ![0, h, 0]],
        ![![-1, 0, 0], ![0, -h, 0], ![0, 0, 0]]] a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- Table 1 coefficient matrix for Bianchi `VI_h` (`results.tex:51`):
`X_1 = e^r ξ_1`, `X_2 = e^{hr} ξ_2`, `X_3 = -p ξ_1 - q ξ_2 + ξ_3` (0-indexed). -/
def bianchiVIMatrix (h p q r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.exp r, 0, 0; 0, Real.exp (h * r), 0; -p, -q, 1]

theorem bianchiVIMatrix_def (h : ℝ) :
    bianchiVIMatrix h = fun p q r : ℝ ↦
      !![Real.exp r, 0, 0; 0, Real.exp (h * r), 0; -p, -q, 1] := by rfl

@[simp, grind =] theorem bianchiVIMatrix_apply (h p q r : ℝ) (i b : Fin 3) :
    bianchiVIMatrix h p q r i b =
      ![![Real.exp r, 0, 0], ![0, Real.exp (h * r), 0], ![-p, -q, 1]] i b := by rfl

theorem bianchiVIMatrix_zero (h : ℝ) : bianchiVIMatrix h 0 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem bianchiVIMatrix_det (h p q r : ℝ) :
    (bianchiVIMatrix h p q r).det = Real.exp ((h + 1) * r) := by
  rw [bianchiVIMatrix, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring_nf
  rw [← Real.exp_add]
  congr 1; ring

theorem isUnit_bianchiVIMatrix_det (h p q r : ℝ) : IsUnit (bianchiVIMatrix h p q r).det := by
  rw [bianchiVIMatrix_det]; exact (Real.exp_pos _).ne'.isUnit

theorem contDiff_bianchiVIMatrix (h : ℝ) (i b : Fin 3) :
    ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ bianchiVIMatrix h t.1 t.2.1 t.2.2 i b) := by
  fin_cases i <;> fin_cases b <;> dsimp [bianchiVIMatrix]
  · exact Real.contDiff_exp.comp contDiff_coordR
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_coordR)
  · exact contDiff_const
  · exact contDiff_coordP.neg
  · exact contDiff_coordQ.neg
  · exact contDiff_const

private def bianchiVIMp : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ _ _ ↦ !![0, 0, 0; 0, 0, 0; -1, 0, 0]

private def bianchiVIMq : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ _ _ ↦ !![0, 0, 0; 0, 0, 0; 0, -1, 0]

private def bianchiVIMr (h : ℝ) : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ _ r ↦ !![Real.exp r, 0, 0; 0, h * Real.exp (h * r), 0; 0, 0, 0]

private lemma hasFDerivAt_bianchiVIMatrix (h : ℝ) (i b : Fin 3) (p₀ q₀ r₀ : ℝ) :
    HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ bianchiVIMatrix h t.1 t.2.1 t.2.2 i b)
      (tripleLinear (bianchiVIMp p₀ q₀ r₀ i b) (bianchiVIMq p₀ q₀ r₀ i b)
        (bianchiVIMr h p₀ q₀ r₀ i b)) (p₀, q₀, r₀) := by
  fin_cases i <;> fin_cases b <;> dsimp [bianchiVIMatrix, bianchiVIMp, bianchiVIMq, bianchiVIMr]
  · simpa using hasFDerivAt_triple_exp_mul_r 1 p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 0 p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 0 p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 0 p₀ q₀ r₀
  · exact hasFDerivAt_triple_exp_mul_r h p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 0 p₀ q₀ r₀
  · exact hasFDerivAt_triple_neg_p p₀ q₀ r₀
  · exact hasFDerivAt_triple_neg_q p₀ q₀ r₀
  · exact hasFDerivAt_triple_const 1 p₀ q₀ r₀

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem structConst_eq_bianchiVI_iff [Nonempty M] (P : PreKLA I M) {h : ℝ}
    (hh0 : h ≠ 0) (hh1 : h ≠ 1) :
    P.structConst = (BianchiTable2Type.VI h hh0 hh1).structConst ↔
      ∀ x, mlieBracket I (P.ξ 0) (P.ξ 1) x = 0 ∧
        mlieBracket I (P.ξ 0) (P.ξ 2) x = P.ξ 0 x ∧
        mlieBracket I (P.ξ 1) (P.ξ 2) x = h • P.ξ 1 x := by
  constructor
  · intro hc x; simp [P.bracket_eq, hc, bianchiVI_structConst_val, Fin.sum_univ_three]
  · intro hc
    obtain ⟨x₀⟩ := ‹Nonempty M›
    have hx := hc x₀
    refine structConst_eq_table2_of_triples P (.VI h hh0 hh1) ⟨x₀, ?_⟩ ⟨x₀, ?_⟩ ⟨x₀, ?_⟩ <;>
      simp [hx, bianchiVI_structConst_val, Fin.sum_univ_three]

/-- Table 1 commutator verification for Bianchi `VI_h` (`results.tex:51`). -/
theorem commute_bianchiVI [FiniteDimensional ℝ E] (P : PreKLA I M) {h : ℝ}
    (hh0 : h ≠ 0) (hh1 : h ≠ 1)
    (hC : P.structConst = (BianchiTable2Type.VI h hh0 hh1).structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, h, h * q x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a) (a i : Fin 3) (x : M) :
    mlieBracket I (P.ξ a)
      (table2Section P p q r hp hq hr (bianchiVIMatrix h) (contDiff_bianchiVIMatrix h) i) x =
      0 := by
  refine commute_table2Section_of_pde P p q r hp hq hr (bianchiVIMatrix h)
    bianchiVIMp bianchiVIMq (bianchiVIMr h) (contDiff_bianchiVIMatrix h)
    (hasFDerivAt_bianchiVIMatrix h)
    (fun a p₀ _ _ ↦ ![1, 0, p₀] a) (fun a _ q₀ _ ↦ ![0, h, h * q₀] a)
    (fun a _ _ _ ↦ ![0, 0, 1] a) hp_pde hq_pde hr_pde ?_ a i x
  intro p₀ q₀ r₀ a i b
  fin_cases a <;> fin_cases i <;> fin_cases b <;>
    simp [hC, bianchiVI_structConst_val, Fin.sum_univ_three,
      bianchiVIMp, bianchiVIMq, bianchiVIMr]

/-- Table 1 invariant frame for Bianchi `VI_h` (`results.tex:51`). -/
def table2BianchiVIInvariantFrame [FiniteDimensional ℝ E] (P : PreKLA I M) {h : ℝ}
    (hh0 : h ≠ 0) (hh1 : h ≠ 1)
    (hC : P.structConst = (BianchiTable2Type.VI h hh0 hh1).structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, h, h * q x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a) : InvariantFrame P :=
  table2InvariantFrame P p q r hp hq hr (bianchiVIMatrix h) bianchiVIMp bianchiVIMq
    (bianchiVIMr h) (contDiff_bianchiVIMatrix h) (isUnit_bianchiVIMatrix_det h)
    (hasFDerivAt_bianchiVIMatrix h)
    (fun a p₀ _ _ ↦ ![1, 0, p₀] a) (fun a _ q₀ _ ↦ ![0, h, h * q₀] a)
    (fun a _ _ _ ↦ ![0, 0, 1] a) hp_pde hq_pde hr_pde
    fun p₀ q₀ r₀ a i b ↦ by
      fin_cases a <;> fin_cases i <;> fin_cases b <;>
        simp [hC, bianchiVI_structConst_val, Fin.sum_univ_three,
          bianchiVIMp, bianchiVIMq, bianchiVIMr]

@[simp, grind =] theorem table2BianchiVIInvariantFrame_X [FiniteDimensional ℝ E] (P : PreKLA I M)
    {h : ℝ} (hh0 : h ≠ 0) (hh1 : h ≠ 1)
    (hC : P.structConst = (BianchiTable2Type.VI h hh0 hh1).structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, h, h * q x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a) (i : Fin 3) :
    (table2BianchiVIInvariantFrame P hh0 hh1 hC p q r hp hq hr hp_pde hq_pde hr_pde).X i =
      table2Section P p q r hp hq hr (bianchiVIMatrix h) (contDiff_bianchiVIMatrix h) i :=
  table2InvariantFrame_X ..

theorem table2BianchiVIInvariantFrame_normalized [FiniteDimensional ℝ E] (P : PreKLA I M)
    {h : ℝ} (hh0 : h ≠ 0) (hh1 : h ≠ 1)
    (hC : P.structConst = (BianchiTable2Type.VI h hh0 hh1).structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, h, h * q x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a)
    {x₀ : M} (hp0 : p x₀ = 0) (hq0 : q x₀ = 0) (hr0 : r x₀ = 0) (i : Fin 3) :
    (table2BianchiVIInvariantFrame P hh0 hh1 hC p q r hp hq hr hp_pde hq_pde hr_pde).X i x₀ =
      P.ξ i x₀ := by
  rw [table2BianchiVIInvariantFrame_X]
  exact table2Section_normalized P p q r hp hq hr (bianchiVIMatrix h)
    (contDiff_bianchiVIMatrix h) (bianchiVIMatrix_zero h) hp0 hq0 hr0 i

theorem table2BianchiVIInvariantFrame_structConst [FiniteDimensional ℝ E] [PreconnectedSpace M]
    (P : PreKLA I M) {h : ℝ} (hh0 : h ≠ 0) (hh1 : h ≠ 1)
    (hC : P.structConst = (BianchiTable2Type.VI h hh0 hh1).structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, h, h * q x] a)
    (hr_pde : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, 1] a)
    {x₀ : M} (hp0 : p x₀ = 0) (hq0 : q x₀ = 0) (hr0 : r x₀ = 0) (i j : Fin 3) (x : M) :
    mlieBracket I
      ((table2BianchiVIInvariantFrame P hh0 hh1 hC p q r hp hq hr hp_pde hq_pde hr_pde).X i)
      ((table2BianchiVIInvariantFrame P hh0 hh1 hC p q r hp hq hr hp_pde hq_pde hr_pde).X j) x =
      ∑ k : Fin 3, (-(BianchiTable2Type.VI h hh0 hh1).structConst i j k) •
        (table2BianchiVIInvariantFrame P hh0 hh1 hC p q r
          hp hq hr hp_pde hq_pde hr_pde).X k x := by
  simpa [hC] using invariantFrame_structConst P
    (table2BianchiVIInvariantFrame P hh0 hh1 hC p q r hp hq hr hp_pde hq_pde hr_pde) x₀
    (table2BianchiVIInvariantFrame_normalized P hh0 hh1 hC p q r hp hq hr
      hp_pde hq_pde hr_pde hp0 hq0 hr0) i j x

/-- Frobenius PDE integrability for Bianchi `VI_h` (`results.tex:51`). -/
theorem bianchiVI_pde_integrability (P : PreKLA I M) {h : ℝ} (hh0 : h ≠ 0) (hh1 : h ≠ 1)
    (hC : P.structConst = (BianchiTable2Type.VI h hh0 hh1).structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, p x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, h, h * q x] a)
    (a b : Fin 3) (x : M) :
    (∑ c : Fin 3, P.structConst a b c * ![1, 0, p x] c =
      mvfderiv I (fun y ↦ ![1, 0, p y] b) x (P.ξ a x) -
        mvfderiv I (fun y ↦ ![1, 0, p y] a) x (P.ξ b x)) ∧
    (∑ c : Fin 3, P.structConst a b c * ![0, h, h * q x] c =
      mvfderiv I (fun y ↦ ![0, h, h * q y] b) x (P.ξ a x) -
        mvfderiv I (fun y ↦ ![0, h, h * q y] a) x (P.ξ b x)) ∧
    (∑ c : Fin 3, P.structConst a b c * ![(0 : ℝ), 0, 1] c =
      mvfderiv I (fun _ ↦ ![(0 : ℝ), 0, (1 : ℝ)] b) x (P.ξ a x) -
        mvfderiv I (fun _ ↦ ![(0 : ℝ), 0, (1 : ℝ)] a) x (P.ξ b x)) := by
  have hhq (k : Fin 3) : mvfderiv I (fun y ↦ h * q y) x (P.ξ k x) = h * ![0, h, h * q x] k := by
    have hcomp := mvfderiv_triple_comp (F := fun _ v _ ↦ h * v)
      (hp.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))
      (hr.mdifferentiableAt (by simp))
      (hasFDerivAt_triple_mul_const_q h (p x) (q x) (r x)) (P.ξ k x)
    rw [hq_pde k x, zero_mul, zero_mul, zero_add, add_zero] at hcomp
    exact hcomp
  refine ⟨?_, ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;>
      simp [hC, bianchiVI_structConst_val, Fin.sum_univ_three, mvfderiv_const, hp_pde]
  · fin_cases a <;> fin_cases b <;>
      simp [hC, bianchiVI_structConst_val, Fin.sum_univ_three, mvfderiv_const, hhq]
  · rw [mvfderiv_const, mvfderiv_const, zero_apply, zero_apply, sub_zero]
    fin_cases a <;> fin_cases b <;>
      simp [hC, bianchiVI_structConst_val, Fin.sum_univ_three]

end BianchiVI

end Papers.arxiv_2408_04938

end
