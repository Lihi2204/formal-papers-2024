module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Priyabrata Bag, Azad Rohilla, and Harsh Trivedi, "Quantum $U$-channels on $S$-spaces",
arXiv:2404.18160v1, https://arxiv.org/abs/2404.18160. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.CStarAlgebra.Stinespring
public import PaperLib.Analysis.NormaloidOperator.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder

import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# $S$-Spaces, $U$-Adjoints, $U$-Positivity, and Completely $(U_1, U_2)$-Positive Maps

Foundational definitions and basic operator-algebraic API for Szafraniec's $S$-spaces
$(\mathcal{H}, U)$ (a complex Hilbert space $\mathcal{H}$ equipped with a fundamental unitary
$U \in \mathcal{U}(B(\mathcal{H}))$), Krein spaces via `ContinuousLinearMap.IsSymmetryOperator`
($J = J^* = J^{-1}$), the indefinite sesquilinear form $[x, y]_U = \langle x, U y \rangle$, the
$U$-adjoint $V^{\#} = U V^* U^*$, $U$-positivity, matrix amplifications $(\mathcal{H}^l, U^l)$,
completely $(U_1, U_2)$-positive and completely $(U_1, U_2)$-co-positive maps, and bundled
Stinespring $U$-dilations.

## Main declarations

- `Papers.«arxiv-2404.18160».kreinInner`, `Papers.«arxiv-2404.18160».jAdjoint`,
  `Papers.«arxiv-2404.18160».kreinInner_apply_left`: Krein-space indefinite form
  $[x, y]_J = \langle J x, y \rangle$ and $J$-adjoint $V^{\natural} = J V^* J$ for symmetry
  operators (`ContinuousLinearMap.IsSymmetryOperator`).
- `Papers.«arxiv-2404.18160».sInner`, `Papers.«arxiv-2404.18160».sInnerVec`,
  `Papers.«arxiv-2404.18160».uAdjoint`, `Papers.«arxiv-2404.18160».uAdjointCross`,
  `Papers.«arxiv-2404.18160».sInner_apply_right`: the indefinite sesquilinear forms
  $[x, y]_U = \langle x, U y \rangle$ and $[\mathbf{h}, \mathbf{k}]_{U^n} = \sum_j [h_j, k_j]_U$,
  and $U$-adjoint $V^{\#} = U V^* U^*$ satisfying $[x, V y]_U = [V^{\#} x, y]_U$.
- `Papers.«arxiv-2404.18160».IsUPositive`, `Papers.«arxiv-2404.18160».isUPositive_iff_sInner`:
  $U$-positivity $0 \le U^* V$ and its quadratic-form equivalence $\forall h,\, 0 \le [V h, h]_U$.
- `Papers.«arxiv-2404.18160».diagUnitary`, `Papers.«arxiv-2404.18160».IsUlPositive`,
  `Papers.«arxiv-2404.18160».isUlPositive_iff_sInnerVec`: diagonal amplification
  $U^l = I_l \otimes U$ in `CStarMatrix (Fin l) (Fin l) (H →L[ℂ] H)` and $U^l$-positivity.
- `Papers.«arxiv-2404.18160».IsU1U2Positive`,
  `Papers.«arxiv-2404.18160».IsCompletelyUPositive`, `Papers.«arxiv-2404.18160».IsUPositiveMap`,
  `Papers.«arxiv-2404.18160».IsUCP`, `Papers.«arxiv-2404.18160».IsLCoUPositive`,
  `Papers.«arxiv-2404.18160».IsCompletelyCoUPositive`, `Papers.«arxiv-2404.18160».IsUPPT`,
  `Papers.«arxiv-2404.18160».IsCompletelyUCoPositive`, `Papers.«arxiv-2404.18160».IsUPPTMap`,
  `Papers.«arxiv-2404.18160».IsCompletelyPositive.toLinearMap_toCompletelyPositiveMap`,
  `Papers.«arxiv-2404.18160».isU1U2HermitianLit_iff`,
  `Papers.«arxiv-2404.18160».isU1U2Hermitian_iff`: positivity, complete positivity, complete
  co-positivity, PPT, and Hermitian compatibility predicates on $S$-spaces.
- `Papers.«arxiv-2404.18160».uTwist`, `Papers.«arxiv-2404.18160».uUntwist`: the inverse
  linear-map correspondences $\psi(X) = U_2 \phi(U_1^* X)$ and $\phi(X) = U_2^* \psi(U_1 X)$
  together with their matrix amplification formulas.
- `Papers.«arxiv-2404.18160».UStinespringDilation`: bundled Stinespring $U$-dilation tuple
  $(\mathcal{H}, \pi, R)$ for Section 2.

## Source correspondence

All references are to `main.tex` (`arXiv:2404.18160v1`):
- Section 1 (Definitions 1.1–1.4, lines 138–170): `ContinuousLinearMap.IsSymmetryOperator`,
  `kreinInner`, `jAdjoint`, `kreinInner_apply_left`, `sInner`, `uAdjoint`, `sInner_apply_right`.
- Section 1.1 (lines 176–208, Definitions 1.5 and `\label{def1}`): `sInnerVec`, `diagUnitary`,
  `IsUPositive`, `isUPositive_iff_sInner`, `IsUlPositive`, `isUlPositive_iff_sInnerVec`,
  `IsU1U2HermitianLit`, `IsU1U2Positive`, `IsCompletelyUPositive`, `IsUPositiveMap`, `IsUCP`.
- Section 2 (lines 225–229, `\label{2.2}`, and Definition 2.5, lines 304–312): `uTwist`,
  `uUntwist`, `map_uTwist_eq`, `map_uUntwist_eq`, `transpose_map_uTwist_eq`,
  `transpose_map_uUntwist_eq`, `IsLCoUPositive`, `IsCompletelyCoUPositive`, `IsUPPT`,
  `IsCompletelyUCoPositive`, `IsUPPTMap`, `UStinespringDilation`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace

namespace Papers.arxiv_2404_18160

/-! ### Krein spaces and $J$-adjoints (Definitions 1.1–1.2) -/

section KreinInner

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The indefinite Krein inner product $[x, y]_J := \langle J x, y \rangle_{\mathbb{C}}$
associated with an operator $J \in B(\mathcal{K})$ (Definition 1.1). -/
def kreinInner (J : K →L[ℂ] K) (x y : K) : ℂ :=
  ⟪J x, y⟫_ℂ

/-- Definitional formula for `kreinInner`. -/
theorem kreinInner_def (J : K →L[ℂ] K) (x y : K) :
    kreinInner J x y = ⟪J x, y⟫_ℂ :=
  by rfl

/-- Evaluation of `kreinInner`. -/
@[simp, grind =]
theorem kreinInner_apply (J : K →L[ℂ] K) (x y : K) :
    kreinInner J x y = ⟪J x, y⟫_ℂ :=
  by rfl

end KreinInner

section KreinSpace

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Every symmetry operator $J$ satisfies $J^2 = 1$. -/
theorem isSymmetryOperator_mul_self {J : K →L[ℂ] K} (hJ : J.IsSymmetryOperator) :
    J * J = 1 := by
  have h1 := ((ContinuousLinearMap.isSymmetryOperator_iff J).mp hJ)
  calc
    J * J = star J * J := by rw [h1.1.star_eq]
    _ = 1 := Unitary.coe_star_mul_self ⟨J, h1.2⟩

/-- The $J$-adjoint $V^{\natural} := J V^* J$ of $V \in B(\mathcal{K})$ (Definition 1.2). -/
def jAdjoint (J V : K →L[ℂ] K) : K →L[ℂ] K :=
  J * star V * J

/-- Definitional formula for `jAdjoint`. -/
theorem jAdjoint_def (J V : K →L[ℂ] K) :
    jAdjoint J V = J * star V * J :=
  by rfl

/-- Evaluation of `jAdjoint`. -/
@[simp, grind =]
theorem jAdjoint_apply (J V : K →L[ℂ] K) (x : K) :
    jAdjoint J V x = J (V.adjoint (J x)) :=
  by rfl

/-- For a symmetry operator $J$, the $J$-adjoint $V^{\natural} = J V^* J$ satisfies
$[V x, y]_J = [x, V^{\natural} y]_J$ for all $x, y \in \mathcal{K}$ (Definition 1.2). -/
theorem kreinInner_apply_left {J : K →L[ℂ] K} (hJ : J.IsSymmetryOperator)
    (V : K →L[ℂ] K) (x y : K) :
    kreinInner J (V x) y = kreinInner J x (jAdjoint J V y) := by
  have hJsa : IsSelfAdjoint J := ((ContinuousLinearMap.isSymmetryOperator_iff J).mp hJ).1
  have hJadj : J.adjoint = J := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hJsa.star_eq]
  have hJsq : J * J = 1 := isSymmetryOperator_mul_self hJ
  have hJJ : ∀ z : K, J (J z) = z := fun z ↦ by
    have := DFunLike.congr_fun hJsq z
    simpa [mul_apply_eq_comp] using this
  simp only [kreinInner_apply, jAdjoint_apply]
  calc
    ⟪J (V x), y⟫_ℂ = ⟪V x, J.adjoint y⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_right J (V x) y).symm
    _ = ⟪V x, J y⟫_ℂ := by rw [hJadj]
    _ = ⟪x, V.adjoint (J y)⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_right V x (J y)).symm
    _ = ⟪J (J x), V.adjoint (J y)⟫_ℂ := by rw [hJJ x]
    _ = ⟪J x, J.adjoint (V.adjoint (J y))⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_right J (J x) (V.adjoint (J y))).symm
    _ = ⟪J x, J (V.adjoint (J y))⟫_ℂ := by rw [hJadj]

end KreinSpace

/-! ### $S$-spaces, indefinite form $[\cdot, \cdot]_U$, and $U$-adjoints (Definitions 1.3–1.4) -/

section SInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The indefinite sesquilinear form $[x, y]_U := \langle x, U y \rangle_{\mathbb{C}}$ on a
complex Hilbert space $\mathcal{H}$ induced by a bounded operator $U \in B(\mathcal{H})$
(Definition 1.3; when $U$ is unitary, $(\mathcal{H}, U)$ is an $S$-space). -/
def sInner (U : H →L[ℂ] H) (x y : H) : ℂ :=
  ⟪x, U y⟫_ℂ

/-- Definitional formula for `sInner`. -/
theorem sInner_def (U : H →L[ℂ] H) (x y : H) :
    sInner U x y = ⟪x, U y⟫_ℂ :=
  by rfl

/-- Evaluation of `sInner`. -/
@[simp, grind =]
theorem sInner_apply (U : H →L[ℂ] H) (x y : H) :
    sInner U x y = ⟪x, U y⟫_ℂ :=
  by rfl

/-- The $n$-fold indefinite sesquilinear form
$[\mathbf{h}, \mathbf{k}]_{U^n} := \sum_{j=1}^{n} [h_j, k_j]_U =
\sum_{j=1}^{n} \langle h_j, U k_j \rangle_{\mathbb{C}}$ on $\mathcal{H}^n$ induced by
$U \in B(\mathcal{H})$ (Section 1.1, lines 178–180). -/
def sInnerVec (U : H →L[ℂ] H) {n : ℕ} (h k : Fin n → H) : ℂ :=
  ∑ j : Fin n, sInner U (h j) (k j)

/-- Definitional formula for `sInnerVec`. -/
theorem sInnerVec_def (U : H →L[ℂ] H) {n : ℕ} (h k : Fin n → H) :
    sInnerVec U h k = ∑ j : Fin n, sInner U (h j) (k j) :=
  by rfl

/-- Evaluation of `sInnerVec`. -/
@[simp, grind =]
theorem sInnerVec_apply (U : H →L[ℂ] H) {n : ℕ} (h k : Fin n → H) :
    sInnerVec U h k = ∑ j : Fin n, ⟪h j, U (k j)⟫_ℂ :=
  by rfl

end SInner

section SSpaceDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The $U$-adjoint $V^{\#} := U V^* U^*$ of a bounded operator $V \in B(\mathcal{H})$ with
respect to a fundamental unitary $U \in \mathcal{U}(B(\mathcal{H}))$ (Definition 1.4). -/
def uAdjoint (U : unitary (H →L[ℂ] H)) (V : H →L[ℂ] H) : H →L[ℂ] H :=
  (U : H →L[ℂ] H) * star V * star (U : H →L[ℂ] H)

/-- Definitional formula for `uAdjoint`. -/
theorem uAdjoint_def (U : unitary (H →L[ℂ] H)) (V : H →L[ℂ] H) :
    uAdjoint U V = (U : H →L[ℂ] H) * star V * star (U : H →L[ℂ] H) :=
  by rfl

/-- Evaluation of `uAdjoint`. -/
@[simp, grind =]
theorem uAdjoint_apply (U : unitary (H →L[ℂ] H)) (V : H →L[ℂ] H) (x : H) :
    uAdjoint U V x = (U : H →L[ℂ] H) (V.adjoint ((U : H →L[ℂ] H).adjoint x)) :=
  by rfl

/-- Unitary cancellation $(U^*)(U x) = x$ for $U \in \mathcal{U}(B(\mathcal{H}))$. -/
@[simp]
theorem unitary_star_apply_apply (U : unitary (H →L[ℂ] H)) (x : H) :
    (U : H →L[ℂ] H).adjoint ((U : H →L[ℂ] H) x) = x := by
  have h := DFunLike.congr_fun (Unitary.coe_star_mul_self U) x
  simpa [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint] using h

/-- Unitary cancellation $U (U^* x) = x$ for $U \in \mathcal{U}(B(\mathcal{H}))$. -/
@[simp]
theorem unitary_apply_star_apply (U : unitary (H →L[ℂ] H)) (x : H) :
    (U : H →L[ℂ] H) ((U : H →L[ℂ] H).adjoint x) = x := by
  have h := DFunLike.congr_fun (Unitary.coe_mul_star_self U) x
  simpa [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint] using h

/-- For a fundamental unitary $U$, the $U$-adjoint $V^{\#} = U V^* U^*$ satisfies
$[x, V y]_U = [V^{\#} x, y]_U$ for all $x, y \in \mathcal{H}$ (Definition 1.4). -/
theorem sInner_apply_right (U : unitary (H →L[ℂ] H)) (V : H →L[ℂ] H) (x y : H) :
    sInner (U : H →L[ℂ] H) x (V y) = sInner (U : H →L[ℂ] H) (uAdjoint U V x) y := by
  simp only [sInner_apply, uAdjoint_apply]
  calc
    ⟪x, (U : H →L[ℂ] H) (V y)⟫_ℂ = ⟪(U : H →L[ℂ] H).adjoint x, V y⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left (U : H →L[ℂ] H) (V y) x).symm
    _ = ⟪V.adjoint ((U : H →L[ℂ] H).adjoint x), y⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left V y ((U : H →L[ℂ] H).adjoint x)).symm
    _ = ⟪(U : H →L[ℂ] H).adjoint ((U : H →L[ℂ] H) (V.adjoint ((U : H →L[ℂ] H).adjoint x))),
          y⟫_ℂ := by
      rw [unitary_star_apply_apply]
    _ = ⟪(U : H →L[ℂ] H) (V.adjoint ((U : H →L[ℂ] H).adjoint x)), (U : H →L[ℂ] H) y⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_left (U : H →L[ℂ] H) _ _

/-- The $U$-adjoint of the identity operator is the identity operator. -/
@[simp]
theorem uAdjoint_one (U : unitary (H →L[ℂ] H)) :
    uAdjoint U 1 = 1 := by
  simp [uAdjoint_def]

/-- The $U$-adjoint reverses multiplication: $(V W)^{\#} = W^{\#} V^{\#}$. -/
theorem uAdjoint_mul (U : unitary (H →L[ℂ] H)) (V W : H →L[ℂ] H) :
    uAdjoint U (V * W) = uAdjoint U W * uAdjoint U V := by
  simp only [uAdjoint_def, star_mul, mul_assoc]
  have h : star (U : H →L[ℂ] H) * ((U : H →L[ℂ] H) * (star V * star (U : H →L[ℂ] H))) =
      star V * star (U : H →L[ℂ] H) := by
    rw [← mul_assoc (star (U : H →L[ℂ] H)), Unitary.coe_star_mul_self, one_mul]
  rw [h]

/-- Cross-space $U$-adjoint $R^{\#_{1,2}} := U_2 R^* U_1^*$ for a bounded operator
$R : \mathcal{H}_2 \to \mathcal{H}_1$ between two $S$-spaces $(\mathcal{H}_1, U_1)$ and
$(\mathcal{H}_2, U_2)$. -/
def uAdjointCross {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (R : H₂ →L[ℂ] H₁) : H₁ →L[ℂ] H₂ :=
  (U₂ : H₂ →L[ℂ] H₂).comp (R.adjoint.comp (U₁ : H₁ →L[ℂ] H₁).adjoint)

/-- Definitional formula for `uAdjointCross`. -/
theorem uAdjointCross_def {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (R : H₂ →L[ℂ] H₁) :
    uAdjointCross U₁ U₂ R =
      (U₂ : H₂ →L[ℂ] H₂).comp (R.adjoint.comp (U₁ : H₁ →L[ℂ] H₁).adjoint) :=
  by rfl

/-- Pointwise evaluation of `uAdjointCross`. -/
@[simp, grind =]
theorem uAdjointCross_apply {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (R : H₂ →L[ℂ] H₁) (x : H₁) :
    uAdjointCross U₁ U₂ R x = (U₂ : H₂ →L[ℂ] H₂) (R.adjoint ((U₁ : H₁ →L[ℂ] H₁).adjoint x)) :=
  by rfl

/-- When $H_1 = H_2$ and $U_1 = U_2$, `uAdjointCross` coincides with `uAdjoint`. -/
@[simp]
theorem uAdjointCross_self (U : unitary (H →L[ℂ] H)) (R : H →L[ℂ] H) :
    uAdjointCross U U R = uAdjoint U R := by
  ext x
  rfl

end SSpaceDefs

/-! ### $U$-positivity and matrix amplifications (Section 1.1, Definitions 1.5–1.6) -/

section UPositivity

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- A bounded operator $V \in B(\mathcal{H})$ is **$U$-positive** ($V \in B(\mathcal{H})^{U+}$)
if $U^* V \ge 0$ in the C⋆-algebraic (equivalently Hilbert-space positive operator) order
(Definition 1.5). -/
def IsUPositive (U : unitary (H →L[ℂ] H)) (V : H →L[ℂ] H) : Prop :=
  0 ≤ star (U : H →L[ℂ] H) * V

/-- Unfolding characterization of `IsUPositive` in the operator order. -/
@[simp, grind =]
theorem isUPositive_iff (U : unitary (H →L[ℂ] H)) (V : H →L[ℂ] H) :
    IsUPositive U V ↔ 0 ≤ star (U : H →L[ℂ] H) * V :=
  Iff.rfl

/-- Characterization of $U$-positivity via `ContinuousLinearMap.IsPositive` on $U^* V$. -/
theorem isUPositive_iff_isPositive (U : unitary (H →L[ℂ] H)) (V : H →L[ℂ] H) :
    IsUPositive U V ↔ (star (U : H →L[ℂ] H) * V).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive

/-- Characterization of $U$-positivity via the indefinite inner product
$0 \le [V h, h]_U = \langle V h, U h \rangle_{\mathbb{C}}$ for all $h \in \mathcal{H}$
(Definition 1.5; over $\mathbb{C}$, nonnegativity of the quadratic form in the complex partial
order automatically implies self-adjointness of $U^* V$). -/
theorem isUPositive_iff_sInner (U : unitary (H →L[ℂ] H)) (V : H →L[ℂ] H) :
    IsUPositive U V ↔ ∀ h : H, 0 ≤ sInner (U : H →L[ℂ] H) (V h) h := by
  rw [isUPositive_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  refine forall_congr' fun h ↦ ?_
  have hinner : ⟪(star (U : H →L[ℂ] H) * V) h, h⟫_ℂ = sInner (U : H →L[ℂ] H) (V h) h := by
    rw [sInner_apply, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  rw [hinner, Complex.nonneg_iff]
  constructor
  · rintro ⟨hre, hnonneg⟩
    refine ⟨hnonneg, ?_⟩
    have him := congrArg Complex.im hre
    simpa using him
  · rintro ⟨hnonneg, him⟩
    exact ⟨Complex.ext rfl (by simpa using him), hnonneg⟩

/-- For $V \ge 0$, the product $U V$ is $U$-positive. -/
theorem isUPositive_unitary_mul {U : unitary (H →L[ℂ] H)} {V : H →L[ℂ] H} (hV : 0 ≤ V) :
    IsUPositive U ((U : H →L[ℂ] H) * V) := by
  rw [isUPositive_iff, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
  exact hV

/-- Left multiplication by $U$ matches $U$-positivity with ordinary positivity:
$U V$ is $U$-positive if and only if $V \ge 0$. -/
theorem isUPositive_unitary_mul_iff (U : unitary (H →L[ℂ] H)) (V : H →L[ℂ] H) :
    IsUPositive U ((U : H →L[ℂ] H) * V) ↔ 0 ≤ V := by
  rw [isUPositive_iff, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]

/-- The fundamental unitary $U$ itself is $U$-positive (since $U^* U = 1 \ge 0$). -/
theorem isUPositive_self (U : unitary (H →L[ℂ] H)) :
    IsUPositive U (U : H →L[ℂ] H) := by
  rw [isUPositive_iff, Unitary.coe_star_mul_self]
  exact zero_le_one

/-- The diagonal matrix amplification $U^l = I_l \otimes U = \mathrm{diag}(U, \dots, U)$ in
`CStarMatrix (Fin l) (Fin l) (H →L[ℂ] H)` (Section 1.1). -/
def diagUnitary (U : unitary (H →L[ℂ] H)) (l : ℕ) :
    CStarMatrix (Fin l) (Fin l) (H →L[ℂ] H) :=
  CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin l ↦ (U : H →L[ℂ] H))

/-- Definitional formula for `diagUnitary`. -/
theorem diagUnitary_def (U : unitary (H →L[ℂ] H)) (l : ℕ) :
    diagUnitary U l = CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin l ↦ (U : H →L[ℂ] H)) :=
  by rfl

/-- Entrywise evaluation of `diagUnitary`. -/
@[simp, grind =]
theorem diagUnitary_apply (U : unitary (H →L[ℂ] H)) (l : ℕ) (i j : Fin l) :
    diagUnitary U l i j = if i = j then (U : H →L[ℂ] H) else 0 := by
  simp [diagUnitary_def, Matrix.diagonal_apply]

/-- Adjoint of `diagUnitary U l`: $(U^l)^* = \mathrm{diag}(U^*, \dots, U^*)$. -/
@[simp, grind =]
theorem star_diagUnitary_apply (U : unitary (H →L[ℂ] H)) (l : ℕ) (i j : Fin l) :
    (star (diagUnitary U l)) i j = if i = j then star (U : H →L[ℂ] H) else 0 := by
  rw [CStarMatrix.star_apply, diagUnitary_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- `diagUnitary U l` is a unitary element of `CStarMatrix (Fin l) (Fin l) (H →L[ℂ] H)`. -/
@[simp]
theorem star_diagUnitary_mul_self (U : unitary (H →L[ℂ] H)) (l : ℕ) :
    star (diagUnitary U l) * diagUnitary U l = 1 := by
  ext i j
  rw [CStarMatrix.mul_apply, Finset.sum_eq_single i]
  · simp only [star_diagUnitary_apply, diagUnitary_apply, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · intro k _ hki
    simp [star_diagUnitary_apply, hki.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- `diagUnitary U l` satisfies $U^l (U^l)^* = 1$. -/
@[simp]
theorem diagUnitary_mul_star_self (U : unitary (H →L[ℂ] H)) (l : ℕ) :
    diagUnitary U l * star (diagUnitary U l) = 1 := by
  ext i j
  rw [CStarMatrix.mul_apply, Finset.sum_eq_single i]
  · simp only [diagUnitary_apply, star_diagUnitary_apply, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · intro k _ hki
    simp [diagUnitary_apply, hki.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Left multiplication by `diagUnitary U l` acts entrywise by left multiplication by $U$. -/
@[simp, grind =]
theorem diagUnitary_mul_apply (U : unitary (H →L[ℂ] H)) {l : ℕ}
    (V : CStarMatrix (Fin l) (Fin l) (H →L[ℂ] H)) (i j : Fin l) :
    (diagUnitary U l * V) i j = (U : H →L[ℂ] H) * V i j := by
  rw [CStarMatrix.mul_apply, Finset.sum_eq_single i]
  · simp [diagUnitary_apply]
  · intro k _ hki; simp [diagUnitary_apply, hki.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Left multiplication by `star (diagUnitary U l)` acts entrywise by left multiplication by
$U^*$. -/
@[simp, grind =]
theorem star_diagUnitary_mul_apply (U : unitary (H →L[ℂ] H)) {l : ℕ}
    (V : CStarMatrix (Fin l) (Fin l) (H →L[ℂ] H)) (i j : Fin l) :
    (star (diagUnitary U l) * V) i j = star (U : H →L[ℂ] H) * V i j := by
  rw [CStarMatrix.mul_apply, Finset.sum_eq_single i]
  · simp [star_diagUnitary_apply]
  · intro k _ hki; simp [star_diagUnitary_apply, hki.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Right multiplication by `diagUnitary U l` acts entrywise by right multiplication by $U$. -/
@[simp, grind =]
theorem mul_diagUnitary_apply (U : unitary (H →L[ℂ] H)) {l : ℕ}
    (V : CStarMatrix (Fin l) (Fin l) (H →L[ℂ] H)) (i j : Fin l) :
    (V * diagUnitary U l) i j = V i j * (U : H →L[ℂ] H) := by
  rw [CStarMatrix.mul_apply, Finset.sum_eq_single j]
  · simp [diagUnitary_apply]
  · intro k _ hkj; simp [diagUnitary_apply, hkj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- A block operator matrix $V \in M_l(B(\mathcal{H}))$ is **$U^l$-positive**
($V \in M_l(B(\mathcal{H}))^{U+}$) if $(U^l)^* V \ge 0$ in `CStarMatrix (Fin l) (Fin l) (H →L[ℂ] H)`
(Definition 1.5 / Definition 1.6(2)). -/
def IsUlPositive (U : unitary (H →L[ℂ] H)) {l : ℕ}
    (V : CStarMatrix (Fin l) (Fin l) (H →L[ℂ] H)) : Prop :=
  0 ≤ star (diagUnitary U l) * V

/-- Unfolding characterization of `IsUlPositive`. -/
@[simp, grind =]
theorem isUlPositive_iff (U : unitary (H →L[ℂ] H)) {l : ℕ}
    (V : CStarMatrix (Fin l) (Fin l) (H →L[ℂ] H)) :
    IsUlPositive U V ↔ 0 ≤ star (diagUnitary U l) * V :=
  Iff.rfl

/-- $U^l V$ is $U^l$-positive if and only if $V \ge 0$. -/
theorem isUlPositive_diagUnitary_mul_iff (U : unitary (H →L[ℂ] H)) {l : ℕ}
    (V : CStarMatrix (Fin l) (Fin l) (H →L[ℂ] H)) :
    IsUlPositive U (diagUnitary U l * V) ↔ 0 ≤ V := by
  rw [isUlPositive_iff, ← mul_assoc, star_diagUnitary_mul_self, one_mul]

/-- The $l$-fold indefinite inner product on $\mathcal{H}^l$ matches the block quadratic form
$\sum_{i,j} \langle (U^* V_{ij}) h_j, h_i \rangle_{\mathbb{C}} =
\sum_{i,j} [V_{ij} h_j, h_i]_U$. -/
theorem sum_sInner_eq_sum_inner_star_diagUnitary_mul (U : unitary (H →L[ℂ] H)) {l : ℕ}
    (V : CStarMatrix (Fin l) (Fin l) (H →L[ℂ] H)) (h : Fin l → H) :
    ∑ i : Fin l, ∑ j : Fin l, sInner (U : H →L[ℂ] H) (V i j (h j)) (h i) =
      ∑ i : Fin l, ∑ j : Fin l, ⟪(star (diagUnitary U l) * V) i j (h j), h i⟫_ℂ := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sInner_apply, star_diagUnitary_mul_apply, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- Quadratic-form characterization of $U^l$-positivity:
$V \in M_l(B(\mathcal{H}))^{U+}$ if and only if
$0 \le \sum_{i,j} [V_{ij} h_j, h_i]_U$ for all $\mathbf{h} \in \mathcal{H}^l$
(Section 1.1, lines 183 and 202). -/
theorem isUlPositive_iff_sInnerVec (U : unitary (H →L[ℂ] H)) {l : ℕ}
    (V : CStarMatrix (Fin l) (Fin l) (H →L[ℂ] H)) :
    IsUlPositive U V ↔
      ∀ h : Fin l → H,
        0 ≤ ∑ i : Fin l, ∑ j : Fin l, sInner (U : H →L[ℂ] H) (V i j (h j)) (h i) := by
  rw [isUlPositive_iff, CStarMatrix.nonneg_iff_forall_sum_nonneg]
  set M := star (diagUnitary U l) * V
  constructor
  · intro hM h
    rw [sum_sInner_eq_sum_inner_star_diagUnitary_mul]
    by_cases hH : ∃ u : H, u ≠ 0
    · obtain ⟨u, hu⟩ := hH
      let u₀ : H := (‖u‖⁻¹ : ℂ) • u
      have hu₀ : ‖u₀‖ = 1 := by
        simp [u₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
      have hinner_u₀ : ⟪u₀, u₀⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hu₀]; simp
      let x : Fin l → (H →L[ℂ] H) := fun i ↦ InnerProductSpace.rankOne ℂ (h i) u₀
      have hpos : (∑ i : Fin l, ∑ j : Fin l, star (x i) * M i j * x j).IsPositive :=
        ContinuousLinearMap.nonneg_iff_isPositive.mp (hM x)
      have hval := ((ContinuousLinearMap.isPositive_iff_complex _).mp hpos) u₀
      have hterm :
          ⟪(∑ i : Fin l, ∑ j : Fin l, star (x i) * M i j * x j) u₀, u₀⟫_ℂ =
            ∑ i : Fin l, ∑ j : Fin l, ⟪M i j (h j), h i⟫_ℂ := by
        simp only [FunLike.coe_sum, Finset.sum_apply, sum_inner, mul_apply_eq_comp,
          ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne, x]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [InnerProductSpace.rankOne_apply, hinner_u₀, one_smul, inner_smul_left,
          mul_one]
        exact inner_conj_symm (M i j (h j)) (h i)
      rw [← hterm]
      have him :
          (0 : ℝ) = (⟪(∑ i : Fin l, ∑ j : Fin l, star (x i) * M i j * x j) u₀, u₀⟫_ℂ).im := by
        simpa using congrArg Complex.im hval.1
      exact Complex.nonneg_iff.mpr ⟨hval.2, him⟩
    · have hzero : ∀ v : H, v = 0 := fun v ↦ by
        by_contra hv; exact hH ⟨v, hv⟩
      simp [hzero]
  · intro hs x
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    intro u
    have hq := hs fun i ↦ x i u
    rw [sum_sInner_eq_sum_inner_star_diagUnitary_mul] at hq
    have hinner :
        ⟪(∑ i : Fin l, ∑ j : Fin l, star (x i) * M i j * x j) u, u⟫_ℂ =
          ∑ i : Fin l, ∑ j : Fin l, ⟪M i j (x j u), x i u⟫_ℂ := by
      simp only [FunLike.coe_sum, Finset.sum_apply, sum_inner, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact ContinuousLinearMap.adjoint_inner_left (x i) u (M i j (x j u))
    have hqM : 0 ≤ ∑ i : Fin l, ∑ j : Fin l, ⟪M i j (x j u), x i u⟫_ℂ := hq
    rw [← hinner] at hqM
    rcases Complex.nonneg_iff.mp hqM with ⟨hre, him⟩
    exact ⟨Complex.ext rfl (by simpa using him), hre⟩

/-! ### $(U_1, U_2)$-positive, $(U_1, U_2)$-CP, and $(U_1, U_2)$-co-positive maps -/

/-- A linear map $\psi : B(\mathcal{H}_1) \to B(\mathcal{H}_2)$ is **$(U_1, U_2)$-positive** if
it maps $U_1$-positive operators into $U_2$-positive operators (Definition 1.6(1)). -/
def IsU1U2Positive (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) : Prop :=
  ∀ V : H₁ →L[ℂ] H₁, IsUPositive U₁ V → IsUPositive U₂ (ψ V)

/-- Unfolding characterization of `IsU1U2Positive`. -/
@[simp, grind =]
theorem isU1U2Positive_iff (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    IsU1U2Positive U₁ U₂ ψ ↔ ∀ V, IsUPositive U₁ V → IsUPositive U₂ (ψ V) :=
  Iff.rfl

/-- A linear map $\psi : B(\mathcal{H}_1) \to B(\mathcal{H}_2)$ is
**completely $(U_1, U_2)$-positive** ($(U_1, U_2)$-CP) if for every $l \in \mathbb{N}$ its
$l$-fold amplification $\psi^{(l)} = \mathrm{id}_l \otimes \psi$ maps $U_1^l$-positive block
matrices into $U_2^l$-positive block matrices (Definition 1.6(2)). -/
def IsCompletelyUPositive (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) : Prop :=
  ∀ (l : ℕ) (V : CStarMatrix (Fin l) (Fin l) (H₁ →L[ℂ] H₁)),
    IsUlPositive U₁ V → IsUlPositive U₂ (V.map ψ)

/-- Unfolding characterization of `IsCompletelyUPositive`. -/
@[simp, grind =]
theorem isCompletelyUPositive_iff (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    IsCompletelyUPositive U₁ U₂ ψ ↔
      ∀ (l : ℕ) (V : CStarMatrix (Fin l) (Fin l) (H₁ →L[ℂ] H₁)),
        IsUlPositive U₁ V → IsUlPositive U₂ (V.map ψ) :=
  Iff.rfl

/-- On a single $S$-space $(\mathcal{H}, U)$, a linear map
$\psi : B(\mathcal{H}) \to B(\mathcal{H})$ is **$U$-positive** if it is $(U, U)$-positive
(Definition 1.6(3)). -/
def IsUPositiveMap (U : unitary (H →L[ℂ] H)) (ψ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) : Prop :=
  IsU1U2Positive U U ψ

/-- Unfolding characterization of `IsUPositiveMap`. -/
@[simp, grind =]
theorem isUPositiveMap_iff (U : unitary (H →L[ℂ] H)) (ψ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) :
    IsUPositiveMap U ψ ↔ IsU1U2Positive U U ψ :=
  Iff.rfl

/-- On a single $S$-space $(\mathcal{H}, U)$, a linear map
$\psi : B(\mathcal{H}) \to B(\mathcal{H})$ is **completely $U$-positive** ($U$-CP) if it is
$(U, U)$-CP (Definition 1.6(3)). -/
def IsUCP (U : unitary (H →L[ℂ] H)) (ψ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) : Prop :=
  IsCompletelyUPositive U U ψ

/-- Unfolding characterization of `IsUCP`. -/
@[simp, grind =]
theorem isUCP_iff (U : unitary (H →L[ℂ] H)) (ψ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) :
    IsUCP U ψ ↔ IsCompletelyUPositive U U ψ :=
  Iff.rfl

/-- Standard complete positivity of a linear map $\phi : B(\mathcal{H}_1) \to B(\mathcal{H}_2)$:
for every $l \in \mathbb{N}$ and every positive block matrix $V \ge 0$ in
$M_l(B(\mathcal{H}_1))$, $V.\mathrm{map}\,\phi \ge 0$. -/
def IsCompletelyPositive (φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) : Prop :=
  ∀ (l : ℕ) (V : CStarMatrix (Fin l) (Fin l) (H₁ →L[ℂ] H₁)), 0 ≤ V → 0 ≤ V.map φ

/-- Unfolding characterization of `IsCompletelyPositive`. -/
@[simp, grind =]
theorem isCompletelyPositive_iff (φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    IsCompletelyPositive φ ↔
      ∀ (l : ℕ) (V : CStarMatrix (Fin l) (Fin l) (H₁ →L[ℂ] H₁)), 0 ≤ V → 0 ≤ V.map φ :=
  Iff.rfl

/-- Upgrade a completely positive linear map to a bundled `CompletelyPositiveMap`. -/
def IsCompletelyPositive.toCompletelyPositiveMap {φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)}
    (hφ : IsCompletelyPositive φ) : (H₁ →L[ℂ] H₁) →CP (H₂ →L[ℂ] H₂) where
  toLinearMap := φ
  map_cstarMatrix_nonneg' := hφ

/-- Evaluation of `IsCompletelyPositive.toCompletelyPositiveMap`. -/
@[simp, grind =]
theorem IsCompletelyPositive.toCompletelyPositiveMap_apply
    {φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)} (hφ : IsCompletelyPositive φ) (X : H₁ →L[ℂ] H₁) :
    hφ.toCompletelyPositiveMap X = φ X :=
  by rfl

/-- Underlying linear map of `IsCompletelyPositive.toCompletelyPositiveMap`. -/
@[simp]
theorem IsCompletelyPositive.toLinearMap_toCompletelyPositiveMap
    {φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)} (hφ : IsCompletelyPositive φ) :
    (hφ.toCompletelyPositiveMap).toLinearMap = φ :=
  by rfl

/-- A linear map $\psi : B(\mathcal{H}_1) \to B(\mathcal{H}_2)$ is
**$l$-$(U_1, U_2)$-co-positive** if $\tau_l \otimes \psi$ maps $U_1^l$-positive block matrices to
$U_2^l$-positive block matrices, where $\tau_l$ is block matrix transposition
(Definition 2.4(1)). -/
def IsLCoUPositive (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂)) (l : ℕ)
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) : Prop :=
  ∀ V : CStarMatrix (Fin l) (Fin l) (H₁ →L[ℂ] H₁),
    IsUlPositive U₁ V → IsUlPositive U₂ (V.map ψ).transpose

/-- Unfolding characterization of `IsLCoUPositive`. -/
@[simp, grind =]
theorem isLCoUPositive_iff (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂)) (l : ℕ)
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    IsLCoUPositive U₁ U₂ l ψ ↔
      ∀ V : CStarMatrix (Fin l) (Fin l) (H₁ →L[ℂ] H₁),
        IsUlPositive U₁ V → IsUlPositive U₂ (V.map ψ).transpose :=
  Iff.rfl

/-- A linear map $\psi : B(\mathcal{H}_1) \to B(\mathcal{H}_2)$ is
**completely $(U_1, U_2)$-co-positive** if it is $l$-$(U_1, U_2)$-co-positive for every
$l \in \mathbb{N}$ (Definition 2.4(2)). -/
def IsCompletelyCoUPositive (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) : Prop :=
  ∀ l : ℕ, IsLCoUPositive U₁ U₂ l ψ

/-- Unfolding characterization of `IsCompletelyCoUPositive`. -/
@[simp, grind =]
theorem isCompletelyCoUPositive_iff (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    IsCompletelyCoUPositive U₁ U₂ ψ ↔ ∀ l : ℕ, IsLCoUPositive U₁ U₂ l ψ :=
  Iff.rfl

/-- Standard complete co-positivity of a linear map $\phi : B(\mathcal{H}_1) \to B(\mathcal{H}_2)$:
for every $l \in \mathbb{N}$ and $V \ge 0$ in $M_l(B(\mathcal{H}_1))$,
$(\tau_l \otimes \phi)(V) = (V.\mathrm{map}\,\phi)^{\mathsf{T}} \ge 0$. -/
def IsCompletelyCoPositive (φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) : Prop :=
  ∀ (l : ℕ) (V : CStarMatrix (Fin l) (Fin l) (H₁ →L[ℂ] H₁)),
    0 ≤ V → 0 ≤ (V.map φ).transpose

/-- Unfolding characterization of `IsCompletelyCoPositive`. -/
@[simp, grind =]
theorem isCompletelyCoPositive_iff (φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    IsCompletelyCoPositive φ ↔
      ∀ (l : ℕ) (V : CStarMatrix (Fin l) (Fin l) (H₁ →L[ℂ] H₁)),
        0 ≤ V → 0 ≤ (V.map φ).transpose :=
  Iff.rfl

/-- A linear map $\psi : B(\mathcal{H}_1) \to B(\mathcal{H}_2)$ is **$(U_1, U_2)$-PPT** if it is
both completely $(U_1, U_2)$-positive and completely $(U_1, U_2)$-co-positive
(Definition 2.4(3)). -/
def IsUPPT (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) : Prop :=
  IsCompletelyUPositive U₁ U₂ ψ ∧ IsCompletelyCoUPositive U₁ U₂ ψ

/-- Unfolding characterization of `IsUPPT`. -/
@[simp, grind =]
theorem isUPPT_iff (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    IsUPPT U₁ U₂ ψ ↔ IsCompletelyUPositive U₁ U₂ ψ ∧ IsCompletelyCoUPositive U₁ U₂ ψ :=
  Iff.rfl

/-- On a single $S$-space $(\mathcal{H}, U)$, a linear map
$\psi : B(\mathcal{H}) \to B(\mathcal{H})$ is **completely $U$-co-positive** if it is
completely $(U, U)$-co-positive (Definition 2.4(4)). -/
def IsCompletelyUCoPositive (U : unitary (H →L[ℂ] H)) (ψ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) : Prop :=
  IsCompletelyCoUPositive U U ψ

/-- Unfolding characterization of `IsCompletelyUCoPositive`. -/
@[simp, grind =]
theorem isCompletelyUCoPositive_iff (U : unitary (H →L[ℂ] H))
    (ψ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) :
    IsCompletelyUCoPositive U ψ ↔ IsCompletelyCoUPositive U U ψ :=
  Iff.rfl

/-- On a single $S$-space $(\mathcal{H}, U)$, a linear map
$\psi : B(\mathcal{H}) \to B(\mathcal{H})$ is **$U$-positive partial transpose** ($U$-PPT) if it is
$(U, U)$-PPT (Definition 2.4(4)). -/
def IsUPPTMap (U : unitary (H →L[ℂ] H)) (ψ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) : Prop :=
  IsUPPT U U ψ

/-- Unfolding characterization of `IsUPPTMap`. -/
@[simp, grind =]
theorem isUPPTMap_iff (U : unitary (H →L[ℂ] H)) (ψ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) :
    IsUPPTMap U ψ ↔ IsUPPT U U ψ :=
  Iff.rfl

/-- The literal $(U_1, U_2)$-Hermitian condition written in Definition 1.6 (line 195),
$\psi(U_1 V^* U_1^*) = U_2 \psi(V^*) U_2^*$, recorded separately so that its discrepancy with
completely $(U_1, U_2)$-positive maps for non-self-adjoint unitaries can be verified explicitly. -/
def IsU1U2HermitianLit (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) : Prop :=
  ∀ V : H₁ →L[ℂ] H₁,
    ψ ((U₁ : H₁ →L[ℂ] H₁) * star V * star (U₁ : H₁ →L[ℂ] H₁)) =
      (U₂ : H₂ →L[ℂ] H₂) * ψ (star V) * star (U₂ : H₂ →L[ℂ] H₂)

/-- Unfolding characterization of `IsU1U2HermitianLit`. -/
@[simp, grind =]
theorem isU1U2HermitianLit_iff (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    IsU1U2HermitianLit U₁ U₂ ψ ↔
      ∀ V : H₁ →L[ℂ] H₁,
        ψ ((U₁ : H₁ →L[ℂ] H₁) * star V * star (U₁ : H₁ →L[ℂ] H₁)) =
          (U₂ : H₂ →L[ℂ] H₂) * ψ (star V) * star (U₂ : H₂ →L[ℂ] H₂) :=
  Iff.rfl

/-- The canonical adjoint-compatibility identity satisfied by every $(U_1, U_2)$-CP map
$\psi(X) = U_2 \phi(U_1^* X)$: $\psi(U_1 V^* U_1) = U_2 \psi(V)^* U_2$. -/
def IsU1U2Hermitian (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) : Prop :=
  ∀ V : H₁ →L[ℂ] H₁,
    ψ ((U₁ : H₁ →L[ℂ] H₁) * star V * (U₁ : H₁ →L[ℂ] H₁)) =
      (U₂ : H₂ →L[ℂ] H₂) * star (ψ V) * (U₂ : H₂ →L[ℂ] H₂)

/-- Unfolding characterization of `IsU1U2Hermitian`. -/
@[simp, grind =]
theorem isU1U2Hermitian_iff (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    IsU1U2Hermitian U₁ U₂ ψ ↔
      ∀ V : H₁ →L[ℂ] H₁,
        ψ ((U₁ : H₁ →L[ℂ] H₁) * star V * (U₁ : H₁ →L[ℂ] H₁)) =
          (U₂ : H₂ →L[ℂ] H₂) * star (ψ V) * (U₂ : H₂ →L[ℂ] H₂) :=
  Iff.rfl

/-! ### The $U$-twist correspondence $\psi(X) = U_2 \phi(U_1^* X)$ -/

/-- The twisted linear map $\psi(X) := U_2 \phi(U_1^* X)$ associated with
$\phi : B(\mathcal{H}_1) \to B(\mathcal{H}_2)$ and fundamental unitaries $U_1, U_2$
(Section 2, line 225). -/
def uTwist (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂) where
  toFun X := (U₂ : H₂ →L[ℂ] H₂) * φ (star (U₁ : H₁ →L[ℂ] H₁) * X)
  map_add' X Y := by simp [mul_add]
  map_smul' c X := by simp

/-- Definitional formula for `uTwist`. -/
theorem uTwist_def (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    ⇑(uTwist U₁ U₂ φ) = fun X ↦ (U₂ : H₂ →L[ℂ] H₂) * φ (star (U₁ : H₁ →L[ℂ] H₁) * X) :=
  by rfl

/-- Pointwise evaluation of `uTwist`. -/
@[simp, grind =]
theorem uTwist_apply (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) (X : H₁ →L[ℂ] H₁) :
    uTwist U₁ U₂ φ X = (U₂ : H₂ →L[ℂ] H₂) * φ (star (U₁ : H₁ →L[ℂ] H₁) * X) :=
  by rfl

/-- The inverse untwisted linear map $\phi(X) := U_2^* \psi(U_1 X)$ associated with
$\psi : B(\mathcal{H}_1) \to B(\mathcal{H}_2)$ and fundamental unitaries $U_1, U_2$
(Section 2, line 228). -/
def uUntwist (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂) where
  toFun X := star (U₂ : H₂ →L[ℂ] H₂) * ψ ((U₁ : H₁ →L[ℂ] H₁) * X)
  map_add' X Y := by simp [mul_add]
  map_smul' c X := by simp

/-- Definitional formula for `uUntwist`. -/
theorem uUntwist_def (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    ⇑(uUntwist U₁ U₂ ψ) = fun X ↦ star (U₂ : H₂ →L[ℂ] H₂) * ψ ((U₁ : H₁ →L[ℂ] H₁) * X) :=
  by rfl

/-- Pointwise evaluation of `uUntwist`. -/
@[simp, grind =]
theorem uUntwist_apply (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) (X : H₁ →L[ℂ] H₁) :
    uUntwist U₁ U₂ ψ X = star (U₂ : H₂ →L[ℂ] H₂) * ψ ((U₁ : H₁ →L[ℂ] H₁) * X) :=
  by rfl

/-- `uUntwist` is left-inverse to `uTwist`. -/
@[simp]
theorem uUntwist_uTwist (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    uUntwist U₁ U₂ (uTwist U₁ U₂ φ) = φ := by
  ext X h
  simp only [uUntwist_apply, uTwist_apply, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]

/-- `uTwist` is left-inverse to `uUntwist`. -/
@[simp]
theorem uTwist_uUntwist (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    uTwist U₁ U₂ (uUntwist U₁ U₂ ψ) = ψ := by
  ext X h
  simp only [uTwist_apply, uUntwist_apply, ← mul_assoc,
    Unitary.mul_star_self_of_mem U₁.2, Unitary.mul_star_self_of_mem U₂.2, one_mul]

/-- Matrix amplification identity for `uTwist`:
$(uTwist\ U_1\ U_2\ \phi)^{(l)}(V) = U_2^l \cdot \phi^{(l)}((U_1^l)^* V)$ (Section 2, line 227). -/
theorem map_uTwist_eq (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) {l : ℕ}
    (V : CStarMatrix (Fin l) (Fin l) (H₁ →L[ℂ] H₁)) :
    V.map (uTwist U₁ U₂ φ) = diagUnitary U₂ l * (star (diagUnitary U₁ l) * V).map φ := by
  ext i j
  simp [CStarMatrix.map_apply, diagUnitary_mul_apply, star_diagUnitary_mul_apply, uTwist_apply]

/-- Matrix amplification identity for `uUntwist`:
$(uUntwist\ U_1\ U_2\ \psi)^{(l)}(V) = (U_2^l)^* \cdot \psi^{(l)}(U_1^l V)$
(Section 2, line 228). -/
theorem map_uUntwist_eq (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) {l : ℕ}
    (V : CStarMatrix (Fin l) (Fin l) (H₁ →L[ℂ] H₁)) :
    V.map (uUntwist U₁ U₂ ψ) = star (diagUnitary U₂ l) * (diagUnitary U₁ l * V).map ψ := by
  ext i j
  simp [CStarMatrix.map_apply, star_diagUnitary_mul_apply, diagUnitary_mul_apply, uUntwist_apply]

/-- Transposed matrix amplification identity for `uTwist`:
$(\tau_l \otimes \psi)(V) = U_2^l \cdot (\tau_l \otimes \phi)((U_1^l)^* V)$ (Proposition 2.6). -/
theorem transpose_map_uTwist_eq (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) {l : ℕ}
    (V : CStarMatrix (Fin l) (Fin l) (H₁ →L[ℂ] H₁)) :
    (V.map (uTwist U₁ U₂ φ)).transpose =
      diagUnitary U₂ l * ((star (diagUnitary U₁ l) * V).map φ).transpose := by
  ext i j
  simp [CStarMatrix.transpose_apply, CStarMatrix.map_apply, diagUnitary_mul_apply,
    star_diagUnitary_mul_apply, uTwist_apply]

/-- Transposed matrix amplification identity for `uUntwist`:
$(\tau_l \otimes \phi)(V) = (U_2^l)^* \cdot (\tau_l \otimes \psi)(U_1^l V)$ (Proposition 2.6). -/
theorem transpose_map_uUntwist_eq (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) {l : ℕ}
    (V : CStarMatrix (Fin l) (Fin l) (H₁ →L[ℂ] H₁)) :
    (V.map (uUntwist U₁ U₂ ψ)).transpose =
      star (diagUnitary U₂ l) * ((diagUnitary U₁ l * V).map ψ).transpose := by
  ext i j
  simp [CStarMatrix.transpose_apply, CStarMatrix.map_apply, star_diagUnitary_mul_apply,
    diagUnitary_mul_apply, uUntwist_apply]

end UPositivity

section UStinespringDilationDefs

universe u v w

/-- A bundled **Stinespring $U$-dilation** of a linear map
$\psi : B(\mathcal{H}_1) \to B(\mathcal{H}_2)$ between $S$-spaces $(\mathcal{H}_1, U_1)$ and
$(\mathcal{H}_2, U_2)$ (Theorem 2.2): a complex Hilbert space $\mathcal{H}$, a unital
$\star$-representation $\pi : B(\mathcal{H}_1) \to B(\mathcal{H})$ with fundamental unitary
$U = \pi(U_1)$, and a bounded operator $R : \mathcal{H}_2 \to \mathcal{H}$ such that
$\psi(V) = R^{\#} \pi(V) R$ with $R^{\#} = U_2 R^* U^*$. -/
structure UStinespringDilation {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) : Type (max (w + 1) u v) where
  /-- Dilation Hilbert space $\mathcal{H}$. -/
  Space : Type w
  /-- Normed additive commutative group on `Space`. -/
  [instNormedAddCommGroup : NormedAddCommGroup Space]
  /-- Complex inner product on `Space`. -/
  [instInnerProductSpace : InnerProductSpace ℂ Space]
  /-- Completeness of `Space`. -/
  [instCompleteSpace : CompleteSpace Space]
  /-- Unital $\star$-representation $\pi : B(\mathcal{H}_1) \to B(\mathcal{H})$. -/
  rep : (H₁ →L[ℂ] H₁) →⋆ₐ[ℂ] (Space →L[ℂ] Space)
  /-- Bounded dilation operator $R : \mathcal{H}_2 \to \mathcal{H}$. -/
  op : H₂ →L[ℂ] Space
  /-- Representation identity $\psi(V) = (U_2 R^* \pi(U_1)^*) \pi(V) R$ for all $V$. -/
  dilate_eq :
    ∀ V : H₁ →L[ℂ] H₁,
      ψ V = ((U₂ : H₂ →L[ℂ] H₂).comp (op.adjoint.comp (rep (U₁ : H₁ →L[ℂ] H₁)).adjoint)).comp
        ((rep V).comp op)

attribute [scoped instance] UStinespringDilation.instNormedAddCommGroup
  UStinespringDilation.instInnerProductSpace UStinespringDilation.instCompleteSpace

namespace UStinespringDilation

/-- The induced fundamental unitary $U = \pi(U_1) \in \mathcal{U}(B(\mathcal{H}))$ on the dilation
space `D.Space`. -/
def fundUnitary {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {U₁ : unitary (H₁ →L[ℂ] H₁)} {U₂ : unitary (H₂ →L[ℂ] H₂)}
    {ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)}
    (D : UStinespringDilation.{u, v, w} U₁ U₂ ψ) : unitary (D.Space →L[ℂ] D.Space) :=
  ⟨D.rep (U₁ : H₁ →L[ℂ] H₁), by
    rw [Unitary.mem_iff, ← map_star, ← map_mul, ← map_mul, Unitary.coe_star_mul_self,
      Unitary.mul_star_self_of_mem U₁.2, map_one]
    exact ⟨rfl, rfl⟩⟩

/-- Value of `D.fundUnitary` is `D.rep U₁`. -/
@[simp]
theorem coe_fundUnitary {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {U₁ : unitary (H₁ →L[ℂ] H₁)} {U₂ : unitary (H₂ →L[ℂ] H₂)}
    {ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)}
    (D : UStinespringDilation.{u, v, w} U₁ U₂ ψ) :
    (D.fundUnitary : D.Space →L[ℂ] D.Space) = D.rep (U₁ : H₁ →L[ℂ] H₁) :=
  by rfl

/-- The cross-space $U$-adjoint $R^{\#} = U_2 R^* U^*$ for a `UStinespringDilation`. -/
def opUAdjoint {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {U₁ : unitary (H₁ →L[ℂ] H₁)} {U₂ : unitary (H₂ →L[ℂ] H₂)}
    {ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)}
    (D : UStinespringDilation.{u, v, w} U₁ U₂ ψ) : D.Space →L[ℂ] H₂ :=
  uAdjointCross D.fundUnitary U₂ D.op

/-- `D.dilate_eq` rewritten using `D.opUAdjoint`: $\psi(V) = R^{\#} \pi(V) R$. -/
@[simp, grind =]
theorem opUAdjoint_comp_rep_comp_op {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {U₁ : unitary (H₁ →L[ℂ] H₁)} {U₂ : unitary (H₂ →L[ℂ] H₂)}
    {ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)}
    (D : UStinespringDilation.{u, v, w} U₁ U₂ ψ) (V : H₁ →L[ℂ] H₁) :
    D.opUAdjoint.comp ((D.rep V).comp D.op) = ψ V :=
  (D.dilate_eq V).symm

end UStinespringDilation

end UStinespringDilationDefs

end Papers.arxiv_2404_18160

