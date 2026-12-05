module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistuhler, "Linear Degeneracy in
   a Class of Nonlinear Second-Order Hyperbolic Systems", arXiv:2406.00719 (v1),
   https://arxiv.org/abs/2406.00719. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2406_00719.LinearDispersion

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Quasisemilinear Second-Order Systems and Proposition 1 (Linear Degeneracy)

Formalizes Section 3 (`main.tex:327-440`) of Heinrich Freistühler,
*Linear Degeneracy in a Class of Nonlinear Second-Order Hyperbolic Systems*
(`arXiv:2406.00719v1`): quasisemilinear second-order systems `\eqref{sosn}`, pointwise
semi-strict definite hyperbolicity, the $(d+2)n$-dimensional first-order formulation
`\eqref{fosn}`/`\eqref{fosnb}`, $C^2 \to C^1$ PDE solution lifting, non-zero and zero mode
decompositions (`\eqref{eqkern}`, `\eqref{nonzeromode}`), Proposition 1 (all smooth modes of
`\eqref{fosn}` are linearly degenerate, proved unconditionally without assuming continuity of
the principal coefficients), and a discontinuous-coefficient sharpness counterexample for weak
modes lacking a smooth local frame.

## Main declarations

- **State & system types**: `QuasiIdx`, `QuasiState`, `quasiU`, `zeroEndStateLin`,
  `uOnlyStateLin`, `QuasisemilinearSecondOrderSystem`, `QuasisemilinearSecondOrderSystem.freeze`,
  `QuasisemilinearSecondOrderSystem.IsPointwiseSSDH`,
  `QuasisemilinearSecondOrderSystem.HasContinuousCoeffs`.
- **First-order PDE counterpart & $C^2 \to C^1$ reduction**:
  `QuasisemilinearSecondOrderSystem.quasiA0`, `QuasisemilinearSecondOrderSystem.quasiAk`,
  `QuasisemilinearSecondOrderSystem.quasiDirMat`, `QuasisemilinearSecondOrderSystem.quasiPencil`,
  `QuasisemilinearSecondOrderSystem.quasiH`, `SatisfiesSecondOrderQuasi`, `quasiLiftSolution`,
  `SatisfiesFirstOrderQuasiSystem`, `secondOrder_implies_firstOrder`.
- **Mode classification**: `ker_quasiPencil_of_ne_zero`, `ker_quasiPencil_zero`,
  `finrank_ker_quasiPencil_zero`.
- **Proposition 1 & weak-mode sharpness**: `IsSmoothQuasiModeOn`, `IsWeakQuasiModeOn`,
  `IsLinearlyDegenerateModeOn`, `linearlyDegenerate_at_nonzero_speed`,
  `lam_locally_const_fiber_of_ne_zero`, `lam_eventually_zero_of_smooth_mode`,
  `proposition_1_linearly_degenerate`, `lam_eventually_zero_of_zero`,
  `proposition_1_of_hasContinuousCoeffs`, `discontinuousCounterSystem`,
  `isWeakQuasiModeOn_discontinuousCounterSystem`,
  `not_isSmoothQuasiModeOn_discontinuousCounterSystem`,
  `not_linearlyDegenerate_discontinuousCounterSystem`.

## Source correspondence

- `main.tex` (`arXiv:2406.00719v1`):
  - Section 3 (`main.tex:327-440`), eqs. `\eqref{sosn}`, `\eqref{fosn}`, `\eqref{fosnb}`,
    `\eqref{eqkern}`, `\eqref{nonzeromode}`, Proposition 1 (`\begin{prop}...\end{prop}`).
-/

public section

namespace Papers.arxiv_2406_00719

open Matrix Polynomial
open scoped ContDiff

/-! ### Section 3.1: $(d+2)n$ State Space and Canonical Projections -/

section StateSpaces

/-- Index type for $\mathcal{V} = (P, Q_1, \dots, Q_d, U) \in \mathbb{R}^{(d+2)n}$. -/
abbrev QuasiIdx (d n : ℕ) : Type := FirstOrderIdx d n ⊕ Fin n

/-- State space $\mathbb{R}^n \times (\mathbb{R}^n)^d \times \mathbb{R}^n$ of the first-order
counterpart $\mathcal{A}^0(\mathcal{V})\mathcal{V}_t +
\mathcal{A}^k(\mathcal{V})\mathcal{V}_{x^k} = \mathcal{H}(\mathcal{V})$. -/
abbrev QuasiState (d n : ℕ) : Type := QuasiIdx d n → ℝ

/-- Exact state-space dimension: `Fintype.card (QuasiIdx d n) = (d + 2) * n`. -/
lemma card_quasiIdx (d n : ℕ) : Fintype.card (QuasiIdx d n) = (d + 2) * n := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- For $n > 0$, the `(d + 2)n` dimension of `QuasiState d n` differs from `(d + 1)n`. -/
lemma card_quasiIdx_ne (d n : ℕ) (hn : 0 < n) :
    Fintype.card (QuasiIdx d n) ≠ (d + 1) * n := by
  rw [card_quasiIdx]
  intro h
  have hlt : (d + 1) * n < (d + 2) * n := by nlinarith
  exact hlt.ne' h

/-- Continuous linear projection $\mathcal{V} \mapsto U$ onto the last $n$ components. -/
def quasiU (d n : ℕ) : QuasiState d n →L[ℝ] (Fin n → ℝ) where
  toFun v i := v (Sum.inr i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_apply (Sum.inr i)

@[simp]
lemma quasiU_apply (d n : ℕ) (v : QuasiState d n) (i : Fin n) :
    quasiU d n v i = v (Sum.inr i) := by rfl

/-- Linear embedding $w \mapsto (w, 0)$ of `FirstOrderState d n` into `QuasiState d n`. -/
def zeroEndStateLin (d n : ℕ) : FirstOrderState d n →ₗ[ℝ] QuasiState d n where
  toFun w := Sum.elim w 0
  map_add' _ _ := by ext a; rcases a with a | i <;> simp
  map_smul' _ _ := by ext a; rcases a with a | i <;> simp

@[simp]
lemma zeroEndStateLin_inl (d n : ℕ) (w : FirstOrderState d n) (a : FirstOrderIdx d n) :
    zeroEndStateLin d n w (Sum.inl a) = w a := by rfl

@[simp]
lemma zeroEndStateLin_inr (d n : ℕ) (w : FirstOrderState d n) (i : Fin n) :
    zeroEndStateLin d n w (Sum.inr i) = 0 := by rfl

@[simp]
lemma quasiU_zeroEndStateLin (d n : ℕ) (w : FirstOrderState d n) :
    quasiU d n (zeroEndStateLin d n w) = 0 := by
  ext i
  simp

lemma zeroEndStateLin_injective (d n : ℕ) : Function.Injective (zeroEndStateLin d n) := by
  intro w₁ w₂ h
  ext a
  have ha := congrFun h (Sum.inl a)
  simpa using ha

/-- Linear embedding $y \mapsto (0, y)$ of $\mathbb{R}^n$ into `QuasiState d n`. -/
def uOnlyStateLin (d n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] QuasiState d n where
  toFun y := Sum.elim 0 y
  map_add' _ _ := by ext a; rcases a with a | i <;> simp
  map_smul' _ _ := by ext a; rcases a with a | i <;> simp

@[simp]
lemma uOnlyStateLin_inl (d n : ℕ) (y : Fin n → ℝ) (a : FirstOrderIdx d n) :
    uOnlyStateLin d n y (Sum.inl a) = 0 := by rfl

@[simp]
lemma uOnlyStateLin_inr (d n : ℕ) (y : Fin n → ℝ) (i : Fin n) :
    uOnlyStateLin d n y (Sum.inr i) = y i := by rfl

lemma uOnlyStateLin_injective (d n : ℕ) : Function.Injective (uOnlyStateLin d n) := by
  intro y₁ y₂ h
  ext i
  have hi := congrFun h (Sum.inr i)
  simpa using hi

end StateSpaces

/-! ### Section 3.2: Quasisemilinear Second-Order Systems and Pointwise SSDH -/

/-- Quasisemilinear second-order system
$B^{00}(U) U_{tt} + C^j(U) U_{tx^j} + B^{jk}(U) U_{x^j x^k} = H(U, U_t, U_x)$
on a state domain $\mathcal{U} \subseteq \mathbb{R}^n$. -/
@[ext]
structure QuasisemilinearSecondOrderSystem (d n : ℕ) where
  /-- State domain $\mathcal{U} \subseteq \mathbb{R}^n$ where $U$ ranges. -/
  Udom : Set (Fin n → ℝ)
  /-- Coefficient matrix $B^{00}(U)$ of $U_{tt}$. -/
  B00 : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- Coefficient matrices $C^j(U)$ ($j = 1, \dots, d$) of $U_{tx^j}$. -/
  C : (Fin n → ℝ) → Fin d → Matrix (Fin n) (Fin n) ℝ
  /-- Coefficient matrices $B^{jk}(U)$ ($j, k = 1, \dots, d$) of $U_{x^j x^k}$. -/
  B : (Fin n → ℝ) → Fin d → Fin d → Matrix (Fin n) (Fin n) ℝ
  /-- Lower-order source term $H(U, P, Q)$. -/
  H : (Fin n → ℝ) → (Fin n → ℝ) → (Fin d → Fin n → ℝ) → Fin n → ℝ

section QuasiSystemAPI

variable {d n : ℕ} (S : QuasisemilinearSecondOrderSystem d n)

/-- Frozen constant-coefficient linear second-order operator at a state $U^* \in \mathbb{R}^n$. -/
def QuasisemilinearSecondOrderSystem.freeze (U : Fin n → ℝ) : LinearSecondOrderSystem d n where
  B00 := S.B00 U
  C := S.C U
  B := S.B U

@[simp]
lemma QuasisemilinearSecondOrderSystem.freeze_B00 (U : Fin n → ℝ) :
    (S.freeze U).B00 = S.B00 U := by rfl

@[simp]
lemma QuasisemilinearSecondOrderSystem.freeze_C (U : Fin n → ℝ) :
    (S.freeze U).C = S.C U := by rfl

@[simp]
lemma QuasisemilinearSecondOrderSystem.freeze_B (U : Fin n → ℝ) :
    (S.freeze U).B = S.B U := by rfl

/-- Pointwise semi-strict definite hyperbolicity: every frozen linear operator at
$U^* \in \mathcal{U}$ is semi-strictly definitely hyperbolic. -/
def QuasisemilinearSecondOrderSystem.IsPointwiseSSDH : Prop :=
  ∀ U ∈ S.Udom, (S.freeze U).IsSemiStrictlyDefinitelyHyperbolic

lemma QuasisemilinearSecondOrderSystem.isPointwiseSSDH_iff :
    S.IsPointwiseSSDH ↔ ∀ U ∈ S.Udom, (S.freeze U).IsSemiStrictlyDefinitelyHyperbolic := Iff.rfl

/-- Continuity of the principal coefficients $B^{00}, C^j, B^{jk}$ on $\mathcal{U}$. -/
def QuasisemilinearSecondOrderSystem.HasContinuousCoeffs : Prop :=
  ContinuousOn S.B00 S.Udom ∧
    (∀ j : Fin d, ContinuousOn (fun U ↦ S.C U j) S.Udom) ∧
    ∀ j k : Fin d, ContinuousOn (fun U ↦ S.B U j k) S.Udom

lemma QuasisemilinearSecondOrderSystem.hasContinuousCoeffs_iff :
    S.HasContinuousCoeffs ↔
      ContinuousOn S.B00 S.Udom ∧
        (∀ j : Fin d, ContinuousOn (fun U ↦ S.C U j) S.Udom) ∧
        ∀ j k : Fin d, ContinuousOn (fun U ↦ S.B U j k) S.Udom := Iff.rfl

/-- Domain $\{(P, Q_1, \dots, Q_d, U) : U \in \mathcal{U}\}$ in `QuasiState d n`. -/
def QuasisemilinearSecondOrderSystem.quasiDomain : Set (QuasiState d n) :=
  {v | quasiU d n v ∈ S.Udom}

@[simp]
lemma QuasisemilinearSecondOrderSystem.mem_quasiDomain_iff {v : QuasiState d n} :
    v ∈ S.quasiDomain ↔ quasiU d n v ∈ S.Udom := Iff.rfl

lemma QuasisemilinearSecondOrderSystem.isOpen_quasiDomain (hUdom : IsOpen S.Udom) :
    IsOpen S.quasiDomain :=
  hUdom.preimage (quasiU d n).continuous

/-- Block matrix $\mathcal{A}^0(\mathcal{V}) = \mathrm{diag}(B^{00}(U), I, \dots, I, I)$ of the
first-order counterpart. -/
def QuasisemilinearSecondOrderSystem.quasiA0 (v : QuasiState d n) :
    Matrix (QuasiIdx d n) (QuasiIdx d n) ℝ :=
  Matrix.fromBlocks (S.freeze (quasiU d n v)).A0 0 0 1

lemma QuasisemilinearSecondOrderSystem.quasiA0_def :
    S.quasiA0 = fun v ↦ Matrix.fromBlocks (S.freeze (quasiU d n v)).A0 0 0 1 := by rfl

/-- Spatial coefficient matrix $\mathcal{A}^k(\mathcal{V})$ ($k = 1, \dots, d$) of the
first-order counterpart. -/
def QuasisemilinearSecondOrderSystem.quasiAk (v : QuasiState d n) (k : Fin d) :
    Matrix (QuasiIdx d n) (QuasiIdx d n) ℝ :=
  Matrix.fromBlocks ((S.freeze (quasiU d n v)).Ak k) 0 0 0

lemma QuasisemilinearSecondOrderSystem.quasiAk_def :
    S.quasiAk = fun v k ↦ Matrix.fromBlocks ((S.freeze (quasiU d n v)).Ak k) 0 0 0 := by rfl

/-- Directional matrix $\mathcal{A}(\mathcal{V}, \boldsymbol{\xi}) = \sum_{k=1}^d \xi_k
\mathcal{A}^k(\mathcal{V})$. -/
def QuasisemilinearSecondOrderSystem.quasiDirMat (v : QuasiState d n)
    (ξ : EuclideanSpace ℝ (Fin d)) : Matrix (QuasiIdx d n) (QuasiIdx d n) ℝ :=
  ∑ k : Fin d, ξ k • S.quasiAk v k

lemma QuasisemilinearSecondOrderSystem.quasiDirMat_def :
    S.quasiDirMat = fun v ξ ↦ ∑ k : Fin d, ξ k • S.quasiAk v k := by rfl

@[simp]
lemma QuasisemilinearSecondOrderSystem.quasiDirMat_apply (v : QuasiState d n)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    S.quasiDirMat v ξ = ∑ k : Fin d, ξ k • S.quasiAk v k := by rfl

/-- Characteristic matrix pencil $\xi_0 \mathcal{A}^0(\mathcal{V}) +
\mathcal{A}(\mathcal{V}, \boldsymbol{\xi})$ of the first-order counterpart. -/
def QuasisemilinearSecondOrderSystem.quasiPencil (v : QuasiState d n) (ξ₀ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : Matrix (QuasiIdx d n) (QuasiIdx d n) ℝ :=
  ξ₀ • S.quasiA0 v + S.quasiDirMat v ξ

lemma QuasisemilinearSecondOrderSystem.quasiPencil_def :
    S.quasiPencil = fun v ξ₀ ξ ↦ ξ₀ • S.quasiA0 v + S.quasiDirMat v ξ := by rfl

@[simp]
lemma QuasisemilinearSecondOrderSystem.quasiPencil_apply (v : QuasiState d n) (ξ₀ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    S.quasiPencil v ξ₀ ξ = ξ₀ • S.quasiA0 v + S.quasiDirMat v ξ := by rfl

/-- Explicit $2 \times 2$ block decomposition of $\xi_0 \mathcal{A}^0(\mathcal{V}) +
\mathcal{A}(\mathcal{V}, \boldsymbol{\xi})$. -/
lemma QuasisemilinearSecondOrderSystem.quasiPencil_eq_fromBlocks (v : QuasiState d n) (ξ₀ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    S.quasiPencil v ξ₀ ξ =
      Matrix.fromBlocks ((S.freeze (quasiU d n v)).firstOrderPencil ξ₀ ξ) 0 0
        (ξ₀ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [S.quasiPencil_apply, S.quasiA0_def, S.quasiDirMat_apply]
  dsimp only
  simp only [S.quasiAk_def, LinearSecondOrderSystem.firstOrderPencil_apply,
    LinearSecondOrderSystem.firstOrderDirMat_apply]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rcases a with a | i <;> rcases b with b | j <;>
    simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Source vector $\mathcal{H}(\mathcal{V}) = (H(U, P, Q), 0, \dots, 0, P)$ of the first-order
counterpart. -/
def QuasisemilinearSecondOrderSystem.quasiH (v : QuasiState d n) : QuasiState d n :=
  Sum.elim
    (Sum.elim
      (S.H (quasiU d n v) (fun i ↦ v (Sum.inl (Sum.inl i)))
        (fun j i ↦ v (Sum.inl (Sum.inr (j, i)))))
      0)
    (fun i ↦ v (Sum.inl (Sum.inl i)))

@[simp]
lemma QuasisemilinearSecondOrderSystem.quasiH_inl_inl (v : QuasiState d n) (i : Fin n) :
    S.quasiH v (Sum.inl (Sum.inl i)) =
      S.H (quasiU d n v) (fun l ↦ v (Sum.inl (Sum.inl l)))
        (fun j l ↦ v (Sum.inl (Sum.inr (j, l)))) i := by rfl

@[simp]
lemma QuasisemilinearSecondOrderSystem.quasiH_inl_inr (v : QuasiState d n) (j : Fin d)
    (i : Fin n) :
    S.quasiH v (Sum.inl (Sum.inr (j, i))) = 0 := by rfl

@[simp]
lemma QuasisemilinearSecondOrderSystem.quasiH_inr (v : QuasiState d n) (i : Fin n) :
    S.quasiH v (Sum.inr i) = v (Sum.inl (Sum.inl i)) := by rfl

end QuasiSystemAPI

/-! ### Section 3.3: $C^2 \to C^1$ First-Order PDE Reduction -/

section PDEReduction

variable {d n : ℕ} (S : QuasisemilinearSecondOrderSystem d n)

/-- Classical $C^2$ solution predicate for the quasisemilinear second-order PDE
$B^{00}(U) U_{tt} + C^j(U) U_{tx^j} + B^{jk}(U) U_{x^j x^k} = H(U, U_t, U_x)$ on an open
spacetime set $D \subseteq \mathbb{R} \times \mathbb{R}^d$. -/
def QuasisemilinearSecondOrderSystem.SatisfiesSecondOrderQuasi
    (D : Set (ℝ × (Fin d → ℝ))) (U : (ℝ × (Fin d → ℝ)) → Fin n → ℝ) : Prop :=
  IsOpen D ∧ ∀ p ∈ D, U p ∈ S.Udom ∧ ContDiffAt ℝ 2 U p ∧
    (S.B00 (U p)).mulVec (fderiv ℝ (fun q ↦ fderiv ℝ U q (1, 0)) p (1, 0)) +
      ∑ j : Fin d, (S.C (U p) j).mulVec
        (fderiv ℝ (fun q ↦ fderiv ℝ U q (0, Pi.single j 1)) p (1, 0)) +
      ∑ j : Fin d, ∑ k : Fin d, (S.B (U p) j k).mulVec
        (fderiv ℝ (fun q ↦ fderiv ℝ U q (0, Pi.single j 1)) p (0, Pi.single k 1)) =
      S.H (U p) (fderiv ℝ U p (1, 0)) (fun j ↦ fderiv ℝ U p (0, Pi.single j 1))

@[simp]
lemma QuasisemilinearSecondOrderSystem.satisfiesSecondOrderQuasi_iff
    {D : Set (ℝ × (Fin d → ℝ))} {U : (ℝ × (Fin d → ℝ)) → Fin n → ℝ} :
    S.SatisfiesSecondOrderQuasi D U ↔
      IsOpen D ∧ ∀ p ∈ D, U p ∈ S.Udom ∧ ContDiffAt ℝ 2 U p ∧
        (S.B00 (U p)).mulVec (fderiv ℝ (fun q ↦ fderiv ℝ U q (1, 0)) p (1, 0)) +
          ∑ j : Fin d, (S.C (U p) j).mulVec
            (fderiv ℝ (fun q ↦ fderiv ℝ U q (0, Pi.single j 1)) p (1, 0)) +
          ∑ j : Fin d, ∑ k : Fin d, (S.B (U p) j k).mulVec
            (fderiv ℝ (fun q ↦ fderiv ℝ U q (0, Pi.single j 1)) p (0, Pi.single k 1)) =
          S.H (U p) (fderiv ℝ U p (1, 0)) (fun j ↦ fderiv ℝ U p (0, Pi.single j 1)) := Iff.rfl

/-- First-order lifted field $\mathcal{V} = (U_t, U_{x^1}, \dots, U_{x^d}, U)$ associated to a
differentiable spacetime field $U$. -/
noncomputable def quasiLiftSolution (U : (ℝ × (Fin d → ℝ)) → Fin n → ℝ)
    (p : ℝ × (Fin d → ℝ)) : QuasiState d n :=
  Sum.elim
    (Sum.elim (fderiv ℝ U p (1, 0))
      (Function.uncurry fun j ↦ fderiv ℝ U p (0, Pi.single j 1)))
    (U p)

@[simp]
lemma quasiLiftSolution_inl_inl (U : (ℝ × (Fin d → ℝ)) → Fin n → ℝ)
    (p : ℝ × (Fin d → ℝ)) (i : Fin n) :
    quasiLiftSolution U p (Sum.inl (Sum.inl i)) = fderiv ℝ U p (1, 0) i := by rfl

@[simp]
lemma quasiLiftSolution_inl_inr (U : (ℝ × (Fin d → ℝ)) → Fin n → ℝ)
    (p : ℝ × (Fin d → ℝ)) (j : Fin d) (i : Fin n) :
    quasiLiftSolution U p (Sum.inl (Sum.inr (j, i))) =
      fderiv ℝ U p (0, Pi.single j 1) i := by rfl

@[simp]
lemma quasiLiftSolution_inr (U : (ℝ × (Fin d → ℝ)) → Fin n → ℝ)
    (p : ℝ × (Fin d → ℝ)) (i : Fin n) :
    quasiLiftSolution U p (Sum.inr i) = U p i := by rfl

/-- Classical first-order solution predicate for
$\mathcal{A}^0(\mathcal{V})\mathcal{V}_t + \mathcal{A}^k(\mathcal{V})\mathcal{V}_{x^k} =
\mathcal{H}(\mathcal{V})$ on $D$. -/
def QuasisemilinearSecondOrderSystem.SatisfiesFirstOrderQuasiSystem
    (D : Set (ℝ × (Fin d → ℝ))) (V : (ℝ × (Fin d → ℝ)) → QuasiState d n) : Prop :=
  IsOpen D ∧ ∀ p ∈ D, V p ∈ S.quasiDomain ∧ DifferentiableAt ℝ V p ∧
    (S.quasiA0 (V p)).mulVec (fderiv ℝ V p (1, 0)) +
      ∑ k : Fin d, (S.quasiAk (V p) k).mulVec (fderiv ℝ V p (0, Pi.single k 1)) =
      S.quasiH (V p)

private lemma fderiv_comp_dir_apply
    {U : (ℝ × (Fin d → ℝ)) → Fin n → ℝ} {p : ℝ × (Fin d → ℝ)}
    (hfU : ContDiffAt ℝ 2 U p) (e v : ℝ × (Fin d → ℝ)) (i : Fin n) :
    DifferentiableAt ℝ (fun q ↦ fderiv ℝ U q e i) p ∧
      fderiv ℝ (fun q ↦ fderiv ℝ U q e i) p v = (fderiv ℝ (fderiv ℝ U) p v e) i := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ U) p :=
    hfU.fderiv_right_succ.differentiableAt one_ne_zero
  have hclm : DifferentiableAt ℝ (fun q ↦ fderiv ℝ U q e) p :=
    hdf.clm_apply (differentiableAt_const e)
  have hcomp : DifferentiableAt ℝ (fun q ↦ fderiv ℝ U q e i) p := by
    change DifferentiableAt ℝ (fun q ↦ ContinuousLinearMap.proj (R := ℝ) i (fderiv ℝ U q e)) p
    exact (ContinuousLinearMap.proj (R := ℝ) i).differentiableAt.comp p hclm
  refine ⟨hcomp, ?_⟩
  have hfd : fderiv ℝ (fun q ↦ fderiv ℝ U q e) p = (fderiv ℝ (fderiv ℝ U) p).flip e := by
    have h1 := fderiv_clm_apply hdf (differentiableAt_const e)
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add] at h1
    exact h1
  rw [fderiv_apply hclm i, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hfd]
  rfl

private lemma quasiA0_mulVec_inl_inl (v w : QuasiState d n) (i : Fin n) :
    (S.quasiA0 v).mulVec w (Sum.inl (Sum.inl i)) =
      (S.B00 (quasiU d n v)).mulVec (fun l ↦ w (Sum.inl (Sum.inl l))) i := by
  rw [S.quasiA0_def]
  dsimp only
  rw [LinearSecondOrderSystem.A0_def]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma quasiA0_mulVec_inl_inr (v w : QuasiState d n) (j : Fin d) (i : Fin n) :
    (S.quasiA0 v).mulVec w (Sum.inl (Sum.inr (j, i))) = w (Sum.inl (Sum.inr (j, i))) := by
  rw [S.quasiA0_def]
  dsimp only
  rw [LinearSecondOrderSystem.A0_def]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

private lemma quasiA0_mulVec_inr (v w : QuasiState d n) (i : Fin n) :
    (S.quasiA0 v).mulVec w (Sum.inr i) = w (Sum.inr i) := by
  rw [S.quasiA0_def]
  dsimp only
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

private lemma quasiAk_mulVec_inl_inl (v w : QuasiState d n) (k : Fin d) (i : Fin n) :
    (S.quasiAk v k).mulVec w (Sum.inl (Sum.inl i)) =
      (S.C (quasiU d n v) k).mulVec (fun l ↦ w (Sum.inl (Sum.inl l))) i +
        ∑ j : Fin d, (S.B (quasiU d n v) j k).mulVec
          (fun l ↦ w (Sum.inl (Sum.inr (j, l)))) i := by
  rw [S.quasiAk_def]
  dsimp only
  rw [LinearSecondOrderSystem.Ak_def]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) rfl ?_
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [LinearSecondOrderSystem.AkTopRight_apply]
  rfl

private lemma quasiAk_mulVec_inl_inr (v w : QuasiState d n) (k j : Fin d) (i : Fin n) :
    (S.quasiAk v k).mulVec w (Sum.inl (Sum.inr (j, i))) =
      if j = k then -w (Sum.inl (Sum.inl i)) else 0 := by
  rw [S.quasiAk_def]
  dsimp only
  rw [LinearSecondOrderSystem.Ak_def]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, negKroneckerBotLeft_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl; simp [Ne.symm hl]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp [hjk]

private lemma quasiAk_mulVec_inr (v w : QuasiState d n) (k : Fin d) (i : Fin n) :
    (S.quasiAk v k).mulVec w (Sum.inr i) = 0 := by
  rw [S.quasiAk_def]
  dsimp only
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Every classical $C^2$ solution $U$ of the quasisemilinear second-order PDE yields a classical
$C^1$ solution $\mathcal{V} = (U_t, U_{x^1}, \dots, U_{x^d}, U)$ of the first-order system
$\mathcal{A}^0(\mathcal{V})\mathcal{V}_t + \mathcal{A}^k(\mathcal{V})\mathcal{V}_{x^k} =
\mathcal{H}(\mathcal{V})$, using Schwarz symmetry of mixed second derivatives. -/
theorem QuasisemilinearSecondOrderSystem.secondOrder_implies_firstOrder
    {D : Set (ℝ × (Fin d → ℝ))} {U : (ℝ × (Fin d → ℝ)) → Fin n → ℝ}
    (hU : S.SatisfiesSecondOrderQuasi D U) :
    S.SatisfiesFirstOrderQuasiSystem D (quasiLiftSolution U) ∧
      ∀ p ∈ D, ContDiffAt ℝ 1 (quasiLiftSolution U) p := by
  rcases hU with ⟨hD, hp⟩
  have hcont : ∀ p ∈ D, ContDiffAt ℝ 1 (quasiLiftSolution U) p := by
    intro p hpD
    have hfU : ContDiffAt ℝ 2 U p := (hp p hpD).2.1
    have hfdf : ContDiffAt ℝ 1 (fderiv ℝ U) p := hfU.fderiv_right_succ
    rw [contDiffAt_pi]
    intro a
    rcases a with (i | ⟨j, i⟩) | i
    · change ContDiffAt ℝ 1
        (fun q ↦ ContinuousLinearMap.proj (R := ℝ) i (fderiv ℝ U q (1, 0))) p
      exact ((ContinuousLinearMap.proj (R := ℝ) i).contDiff (n := 1)).contDiffAt.comp p
        (hfdf.clm_apply contDiffAt_const)
    · change ContDiffAt ℝ 1
        (fun q ↦ ContinuousLinearMap.proj (R := ℝ) i (fderiv ℝ U q (0, Pi.single j 1))) p
      exact ((ContinuousLinearMap.proj (R := ℝ) i).contDiff (n := 1)).contDiffAt.comp p
        (hfdf.clm_apply contDiffAt_const)
    · change ContDiffAt ℝ 1 (fun q ↦ ContinuousLinearMap.proj (R := ℝ) i (U q)) p
      exact ((ContinuousLinearMap.proj (R := ℝ) i).contDiff (n := 1)).contDiffAt.comp p
        (hfU.of_le (by norm_num))
  refine ⟨⟨hD, ?_⟩, hcont⟩
  intro p hpD
  rcases hp p hpD with ⟨hUdom, hfU, hpde⟩
  have huq : quasiU d n (quasiLiftSolution U p) = U p := by ext l; rfl
  have hdom : quasiLiftSolution U p ∈ S.quasiDomain := by
    rw [S.mem_quasiDomain_iff, huq]
    exact hUdom
  have hdiffV : DifferentiableAt ℝ (quasiLiftSolution U) p :=
    (hcont p hpD).differentiableAt one_ne_zero
  have hdiffU : DifferentiableAt ℝ U p := hfU.differentiableAt (by norm_num)
  have hsymm : IsSymmSndFDerivAt ℝ U p := hfU.isSymmSndFDerivAt (by simp)
  have hfd_inl_inl : ∀ (v : ℝ × (Fin d → ℝ)) (i : Fin n),
      fderiv ℝ (quasiLiftSolution U) p v (Sum.inl (Sum.inl i)) =
        fderiv ℝ (fun q ↦ fderiv ℝ U q (1, 0)) p v i := by
    intro v i
    have h1 : fderiv ℝ (quasiLiftSolution U) p v (Sum.inl (Sum.inl i)) =
        fderiv ℝ (fun q ↦ quasiLiftSolution U q (Sum.inl (Sum.inl i))) p v :=
      (congrArg (· v) (fderiv_apply hdiffV (Sum.inl (Sum.inl i)))).symm
    have h2 : fderiv ℝ (fun q ↦ quasiLiftSolution U q (Sum.inl (Sum.inl i))) p v =
        (fderiv ℝ (fderiv ℝ U) p v (1, 0)) i := by
      simpa only [quasiLiftSolution_inl_inl] using (fderiv_comp_dir_apply hfU (1, 0) v i).2
    have h3 : fderiv ℝ (fun q ↦ fderiv ℝ U q (1, 0)) p v =
        fderiv ℝ (fderiv ℝ U) p v (1, 0) := by
      have hdf : DifferentiableAt ℝ (fderiv ℝ U) p :=
        hfU.fderiv_right_succ.differentiableAt one_ne_zero
      have h' := fderiv_clm_apply hdf (differentiableAt_const (1, 0))
      simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add] at h'
      rw [h']
      rfl
    rw [h1, h2, h3]
  have hfd_inl_inr : ∀ (v : ℝ × (Fin d → ℝ)) (j : Fin d) (i : Fin n),
      fderiv ℝ (quasiLiftSolution U) p v (Sum.inl (Sum.inr (j, i))) =
        fderiv ℝ (fun q ↦ fderiv ℝ U q (0, Pi.single j 1)) p v i := by
    intro v j i
    have h1 : fderiv ℝ (quasiLiftSolution U) p v (Sum.inl (Sum.inr (j, i))) =
        fderiv ℝ (fun q ↦ quasiLiftSolution U q (Sum.inl (Sum.inr (j, i)))) p v :=
      (congrArg (· v) (fderiv_apply hdiffV (Sum.inl (Sum.inr (j, i))))).symm
    have h2 : fderiv ℝ (fun q ↦ quasiLiftSolution U q (Sum.inl (Sum.inr (j, i)))) p v =
        (fderiv ℝ (fderiv ℝ U) p v (0, Pi.single j 1)) i := by
      simpa only [quasiLiftSolution_inl_inr] using
        (fderiv_comp_dir_apply hfU (0, Pi.single j 1) v i).2
    have h3 : fderiv ℝ (fun q ↦ fderiv ℝ U q (0, Pi.single j 1)) p v =
        fderiv ℝ (fderiv ℝ U) p v (0, Pi.single j 1) := by
      have hdf : DifferentiableAt ℝ (fderiv ℝ U) p :=
        hfU.fderiv_right_succ.differentiableAt one_ne_zero
      have h' := fderiv_clm_apply hdf (differentiableAt_const (0, Pi.single j 1))
      simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add] at h'
      rw [h']
      rfl
    rw [h1, h2, h3]
  have hfd_inr : ∀ (v : ℝ × (Fin d → ℝ)) (i : Fin n),
      fderiv ℝ (quasiLiftSolution U) p v (Sum.inr i) = fderiv ℝ U p v i := by
    intro v i
    have h1 : fderiv ℝ (quasiLiftSolution U) p v (Sum.inr i) =
        fderiv ℝ (fun q ↦ quasiLiftSolution U q (Sum.inr i)) p v :=
      (congrArg (· v) (fderiv_apply hdiffV (Sum.inr i))).symm
    have h2 : fderiv ℝ (fun q ↦ U q i) p v = fderiv ℝ U p v i :=
      congrArg (· v) (fderiv_apply hdiffU i)
    rw [h1]
    simpa only [quasiLiftSolution_inr] using h2
  have hsymm_mix : ∀ (j : Fin d) (i : Fin n),
      fderiv ℝ (fun q ↦ fderiv ℝ U q (1, 0)) p (0, Pi.single j 1) i =
        fderiv ℝ (fun q ↦ fderiv ℝ U q (0, Pi.single j 1)) p (1, 0) i := by
    intro j i
    have hdf : DifferentiableAt ℝ (fderiv ℝ U) p :=
      hfU.fderiv_right_succ.differentiableAt one_ne_zero
    have h1 : fderiv ℝ (fun q ↦ fderiv ℝ U q (1, 0)) p (0, Pi.single j 1) =
        fderiv ℝ (fderiv ℝ U) p (0, Pi.single j 1) (1, 0) := by
      have h' := fderiv_clm_apply hdf (differentiableAt_const (1, 0))
      simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add] at h'
      rw [h']; rfl
    have h2 : fderiv ℝ (fun q ↦ fderiv ℝ U q (0, Pi.single j 1)) p (1, 0) =
        fderiv ℝ (fderiv ℝ U) p (1, 0) (0, Pi.single j 1) := by
      have h' := fderiv_clm_apply hdf (differentiableAt_const (0, Pi.single j 1))
      simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add] at h'
      rw [h']; rfl
    rw [h1, h2, hsymm.eq (0, Pi.single j 1) (1, 0)]
  refine ⟨hdom, hdiffV, ?_⟩
  ext a
  rcases a with (i | ⟨j, i⟩) | i
  · have hpdei := congrFun hpde i
    rw [Pi.add_apply, Finset.sum_apply, quasiA0_mulVec_inl_inl]
    simp_rw [quasiAk_mulVec_inl_inl]
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    have hB00e :
        (S.B00 (quasiU d n (quasiLiftSolution U p))).mulVec
            (fun l ↦ fderiv ℝ (quasiLiftSolution U) p (1, 0) (Sum.inl (Sum.inl l))) i =
          (S.B00 (U p)).mulVec (fderiv ℝ (fun q ↦ fderiv ℝ U q (1, 0)) p (1, 0)) i := by
      rw [huq]
      congr 1
      ext l
      exact hfd_inl_inl (1, 0) l
    have hCe :
        (∑ k : Fin d, (S.C (quasiU d n (quasiLiftSolution U p)) k).mulVec
            (fun l ↦ fderiv ℝ (quasiLiftSolution U) p (0, Pi.single k 1)
              (Sum.inl (Sum.inl l))) i) =
          ∑ j : Fin d, (S.C (U p) j).mulVec
            (fderiv ℝ (fun q ↦ fderiv ℝ U q (0, Pi.single j 1)) p (1, 0)) i := by
      rw [huq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      ext l
      rw [hfd_inl_inl (0, Pi.single j 1) l, hsymm_mix j l]
    have hBe :
        (∑ j : Fin d, ∑ k : Fin d, (S.B (quasiU d n (quasiLiftSolution U p)) j k).mulVec
            (fun l ↦ fderiv ℝ (quasiLiftSolution U) p (0, Pi.single k 1)
              (Sum.inl (Sum.inr (j, l)))) i) =
          ∑ j : Fin d, ∑ k : Fin d, (S.B (U p) j k).mulVec
            (fderiv ℝ (fun q ↦ fderiv ℝ U q (0, Pi.single j 1)) p (0, Pi.single k 1)) i := by
      rw [huq]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      ext l
      exact hfd_inl_inr (0, Pi.single k 1) j l
    rw [hB00e, hCe, hBe, ← add_assoc, S.quasiH_inl_inl, huq]
    simpa [Pi.add_apply, Finset.sum_apply, quasiLiftSolution_inl_inl,
      quasiLiftSolution_inl_inr] using hpdei
  · rw [Pi.add_apply, Finset.sum_apply, quasiA0_mulVec_inl_inr]
    simp_rw [quasiAk_mulVec_inl_inr]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, hfd_inl_inr (1, 0) j i, hfd_inl_inl (0, Pi.single j 1) i,
        hsymm_mix j i, add_neg_cancel, S.quasiH_inl_inr]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [Pi.add_apply, Finset.sum_apply, quasiA0_mulVec_inr]
    simp_rw [quasiAk_mulVec_inr, Finset.sum_const_zero, add_zero, hfd_inr (1, 0) i,
      S.quasiH_inr, quasiLiftSolution_inl_inl]

end PDEReduction

/-! ### Section 3.4: Non-Zero and Zero Mode Decompositions -/

section ModeDecompositions

variable {d n : ℕ} (S : QuasisemilinearSecondOrderSystem d n)

/-- For $\xi_0 \neq 0$, the kernel of $\xi_0 \mathcal{A}^0(\mathcal{V}) +
\mathcal{A}(\mathcal{V}, \boldsymbol{\xi})$ equals $\bar X(\xi_0, \boldsymbol{\xi}; U) \times
\{0\}$. -/
theorem QuasisemilinearSecondOrderSystem.ker_quasiPencil_of_ne_zero (v : QuasiState d n)
    {ξ₀ : ℝ} (hξ₀ : ξ₀ ≠ 0) (ξ : EuclideanSpace ℝ (Fin d)) :
    LinearMap.ker (S.quasiPencil v ξ₀ ξ).mulVecLin =
      ((S.freeze (quasiU d n v)).liftedAmplitudeSpace ξ₀ ξ).map (zeroEndStateLin d n) := by
  rw [← (S.freeze (quasiU d n v)).ker_firstOrderPencil_eq_liftedAmplitude hξ₀ ξ]
  ext w
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_map]
  rw [S.quasiPencil_eq_fromBlocks]
  constructor
  · intro hw
    have hwinr : ∀ i : Fin n, w (Sum.inr i) = 0 := by
      intro i
      have hrow := congrFun hw (Sum.inr i)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.zero_apply] at hrow
      rw [Finset.sum_eq_single i] at hrow
      · simp only [↓reduceIte, mul_one] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left hξ₀
      · intro l _ hl; simp [Ne.symm hl]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    let wfo : FirstOrderState d n := fun a ↦ w (Sum.inl a)
    have hwfo :
        wfo ∈ LinearMap.ker ((S.freeze (quasiU d n v)).firstOrderPencil ξ₀ ξ).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext a
      have hrow := congrFun hw (Sum.inl a)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        Pi.zero_apply] at hrow
      simpa [Matrix.mulVec, dotProduct, wfo] using hrow
    refine ⟨wfo, hwfo, ?_⟩
    ext x
    rcases x with a | i
    · simp [wfo]
    · simp [hwinr i]
  · rintro ⟨wfo, hwfo, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hwfo
    ext x
    rcases x with a | i
    · have ha := congrFun hwfo a
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, zeroEndStateLin_inl, zeroEndStateLin_inr, mul_zero,
        Finset.sum_const_zero, add_zero, Pi.zero_apply]
      simpa [Matrix.mulVec, dotProduct] using ha
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Every vector $w \in \ker(\xi_0 \mathcal{A}^0(\mathcal{V}) +
\mathcal{A}(\mathcal{V}, \boldsymbol{\xi}))$ with $\xi_0 \neq 0$ has vanishing $U$-component
(`quasiU d n w = 0`). -/
theorem QuasisemilinearSecondOrderSystem.quasiU_eq_zero_of_mem_ker_of_ne_zero
    {v w : QuasiState d n} {ξ₀ : ℝ} (hξ₀ : ξ₀ ≠ 0) {ξ : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ LinearMap.ker (S.quasiPencil v ξ₀ ξ).mulVecLin) :
    quasiU d n w = 0 := by
  rw [S.ker_quasiPencil_of_ne_zero v hξ₀ ξ, Submodule.mem_map] at hw
  rcases hw with ⟨wfo, _, rfl⟩
  exact quasiU_zeroEndStateLin d n wfo

/-- Zero-mode space decomposition:
$\mathcal{R}_0(\mathcal{V}, \boldsymbol{\xi}) = (R_0(U, \boldsymbol{\xi}) \times \{0\}) +
(\{0\} \times \mathbb{R}^n)$. -/
theorem QuasisemilinearSecondOrderSystem.ker_quasiPencil_zero (v : QuasiState d n)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    LinearMap.ker (S.quasiPencil v 0 ξ).mulVecLin =
      ((S.freeze (quasiU d n v)).zeroModeSpace ξ).map (zeroEndStateLin d n) ⊔
        LinearMap.range (uOnlyStateLin d n) := by
  ext w
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_sup, S.quasiPencil_eq_fromBlocks]
  constructor
  · intro hw
    let wfo : FirstOrderState d n := fun a ↦ w (Sum.inl a)
    let y : Fin n → ℝ := fun i ↦ w (Sum.inr i)
    have hwfo :
        zeroEndStateLin d n wfo ∈
          ((S.freeze (quasiU d n v)).zeroModeSpace ξ).map (zeroEndStateLin d n) := by
      refine Submodule.mem_map.mpr ⟨wfo, ?_, rfl⟩
      rw [LinearSecondOrderSystem.mem_zeroModeSpace_iff]
      ext a
      have hrow := congrFun hw (Sum.inl a)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        LinearSecondOrderSystem.firstOrderPencil_apply, zero_smul, zero_add,
        Pi.zero_apply] at hrow
      simpa [Matrix.mulVec, dotProduct, wfo] using hrow
    have hy : uOnlyStateLin d n y ∈ LinearMap.range (uOnlyStateLin d n) :=
      LinearMap.mem_range_self _ y
    refine ⟨zeroEndStateLin d n wfo, hwfo, uOnlyStateLin d n y, hy, ?_⟩
    ext x
    rcases x with a | i <;> simp [wfo, y]
  · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rw [Submodule.mem_map] at hw₁
    rw [LinearMap.mem_range] at hw₂
    rcases hw₁ with ⟨wfo, hwfo, rfl⟩
    rcases hw₂ with ⟨y, rfl⟩
    rw [LinearSecondOrderSystem.mem_zeroModeSpace_iff] at hwfo
    ext x
    rcases x with a | i
    · have ha := congrFun hwfo a
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, zeroEndStateLin_inl,
        uOnlyStateLin_inl, add_zero, zeroEndStateLin_inr, uOnlyStateLin_inr,
        LinearSecondOrderSystem.firstOrderPencil_apply, zero_smul, Pi.zero_apply]
      simpa [Matrix.mulVec, dotProduct] using ha
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Dimension of the zero-mode space $\mathcal{R}_0(\mathcal{V}, \boldsymbol{\xi})$ equals
$dn = (d - 1)n + n$ under semi-strict definite hyperbolicity at $U$ for every
$\boldsymbol{\xi} \in S^{d-1}$. -/
theorem QuasisemilinearSecondOrderSystem.finrank_ker_quasiPencil_zero
    (v : QuasiState d n)
    (hU : (S.freeze (quasiU d n v)).IsSemiStrictlyDefinitelyHyperbolic)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Module.finrank ℝ (LinearMap.ker (S.quasiPencil v 0 ξ).mulVecLin) = d * n := by
  have hd : 1 ≤ d := one_le_of_mem_sphere hξ
  rw [S.ker_quasiPencil_zero v ξ]
  set A := ((S.freeze (quasiU d n v)).zeroModeSpace ξ).map (zeroEndStateLin d n)
  set B := LinearMap.range (uOnlyStateLin d n)
  have hdisj : Disjoint A B := by
    rw [Submodule.disjoint_def]
    intro w hwA hwB
    rcases Submodule.mem_map.mp hwA with ⟨wfo, _, rfl⟩
    rcases LinearMap.mem_range.mp hwB with ⟨y, hy⟩
    ext x
    rcases x with a | i
    · have ha := congrFun hy (Sum.inl a)
      simpa using ha.symm
    · simp
  have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hdim_sup
  have hdimA : Module.finrank ℝ A = (d - 1) * n := by
    rw [← (Submodule.equivMapOfInjective (zeroEndStateLin d n) (zeroEndStateLin_injective d n)
        ((S.freeze (quasiU d n v)).zeroModeSpace ξ)).finrank_eq]
    exact (S.freeze (quasiU d n v)).finrank_zeroModeSpace hU hξ
  have hdimB : Module.finrank ℝ B = n := by
    have hker : LinearMap.ker (uOnlyStateLin d n) = ⊥ :=
      LinearMap.ker_eq_bot.mpr (uOnlyStateLin_injective d n)
    have hr := LinearMap.finrank_range_add_finrank_ker (uOnlyStateLin d n)
    rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hr
    exact hr
  rw [hdim_sup, hdimA, hdimB]
  calc (d - 1) * n + n = (d - 1 + 1) * n := by ring
    _ = d * n := by rw [Nat.sub_add_cancel hd]

end ModeDecompositions

/-! ### Section 3.5: Linear Degeneracy of Smooth and Weak Modes -/

section Proposition1

variable {d n : ℕ} (S : QuasisemilinearSecondOrderSystem d n)

/-- Weak mode $(\lambda, \mathcal{R})$ of the first-order counterpart in direction
$\boldsymbol{\xi}$ on an open neighborhood $\mathcal{V}^* \subseteq$ `S.quasiDomain`, requiring
differentiability of $\lambda$ alone and $\{0\} \neq \mathcal{R}(v) =
\ker(-\lambda(v)\mathcal{A}^0(v) + \mathcal{A}(v, \boldsymbol{\xi}))$ pointwise on
$\mathcal{V}^*$. -/
def QuasisemilinearSecondOrderSystem.IsWeakQuasiModeOn (Vstar : Set (QuasiState d n))
    (ξ : EuclideanSpace ℝ (Fin d)) (lam : QuasiState d n → ℝ)
    (R : QuasiState d n → Submodule ℝ (QuasiState d n)) : Prop :=
  IsOpen Vstar ∧ Vstar ⊆ S.quasiDomain ∧
    (∀ v ∈ Vstar, DifferentiableAt ℝ lam v) ∧
    ∀ v ∈ Vstar, R v ≠ ⊥ ∧
      R v = LinearMap.ker ((-lam v) • S.quasiA0 v + S.quasiDirMat v ξ).mulVecLin

@[simp]
lemma QuasisemilinearSecondOrderSystem.isWeakQuasiModeOn_iff {Vstar : Set (QuasiState d n)}
    {ξ : EuclideanSpace ℝ (Fin d)} {lam : QuasiState d n → ℝ}
    {R : QuasiState d n → Submodule ℝ (QuasiState d n)} :
    S.IsWeakQuasiModeOn Vstar ξ lam R ↔
      IsOpen Vstar ∧ Vstar ⊆ S.quasiDomain ∧
        (∀ v ∈ Vstar, DifferentiableAt ℝ lam v) ∧
        ∀ v ∈ Vstar, R v ≠ ⊥ ∧
          R v = LinearMap.ker ((-lam v) • S.quasiA0 v + S.quasiDirMat v ξ).mulVecLin := Iff.rfl

/-- Smooth mode $(\lambda, \mathcal{R})$ of the first-order counterpart in direction
$\boldsymbol{\xi}$ on an open neighborhood $\mathcal{V}^* \subseteq$ `S.quasiDomain`: the speed
$\lambda$ is $C^\infty$ smooth on $\mathcal{V}^*$, $\{0\} \neq \mathcal{R}(v) =
\ker(-\lambda(v)\mathcal{A}^0(v) + \mathcal{A}(v, \boldsymbol{\xi}))$ for all
$v \in \mathcal{V}^*$, and around every $v_0 \in \mathcal{V}^*$ the eigenspace bundle
$\mathcal{R}$ admits a local $C^\infty$ basis frame $(r_1, \dots, r_m)$. -/
def QuasisemilinearSecondOrderSystem.IsSmoothQuasiModeOn (Vstar : Set (QuasiState d n))
    (ξ : EuclideanSpace ℝ (Fin d)) (lam : QuasiState d n → ℝ)
    (R : QuasiState d n → Submodule ℝ (QuasiState d n)) : Prop :=
  IsOpen Vstar ∧ Vstar ⊆ S.quasiDomain ∧
    ContDiffOn ℝ ∞ lam Vstar ∧
    (∀ v ∈ Vstar, R v ≠ ⊥ ∧
      R v = LinearMap.ker ((-lam v) • S.quasiA0 v + S.quasiDirMat v ξ).mulVecLin) ∧
    ∀ v₀ ∈ Vstar, ∃ O : Set (QuasiState d n), ∃ m : ℕ,
      ∃ r : Fin m → QuasiState d n → QuasiState d n,
        IsOpen O ∧ v₀ ∈ O ∧ O ⊆ Vstar ∧
        (∀ i : Fin m, ContDiffOn ℝ ∞ (r i) O) ∧
        ∀ v ∈ O, LinearIndependent ℝ (fun i ↦ r i v) ∧
          Submodule.span ℝ (Set.range fun i ↦ r i v) = R v

@[simp]
lemma QuasisemilinearSecondOrderSystem.isSmoothQuasiModeOn_iff {Vstar : Set (QuasiState d n)}
    {ξ : EuclideanSpace ℝ (Fin d)} {lam : QuasiState d n → ℝ}
    {R : QuasiState d n → Submodule ℝ (QuasiState d n)} :
    S.IsSmoothQuasiModeOn Vstar ξ lam R ↔
      IsOpen Vstar ∧ Vstar ⊆ S.quasiDomain ∧
        ContDiffOn ℝ ∞ lam Vstar ∧
        (∀ v ∈ Vstar, R v ≠ ⊥ ∧
          R v = LinearMap.ker ((-lam v) • S.quasiA0 v + S.quasiDirMat v ξ).mulVecLin) ∧
        ∀ v₀ ∈ Vstar, ∃ O : Set (QuasiState d n), ∃ m : ℕ,
          ∃ r : Fin m → QuasiState d n → QuasiState d n,
            IsOpen O ∧ v₀ ∈ O ∧ O ⊆ Vstar ∧
            (∀ i : Fin m, ContDiffOn ℝ ∞ (r i) O) ∧
            ∀ v ∈ O, LinearIndependent ℝ (fun i ↦ r i v) ∧
              Submodule.span ℝ (Set.range fun i ↦ r i v) = R v := Iff.rfl

/-- Every smooth mode $(\lambda, \mathcal{R})$ is in particular a weak mode with differentiable
speed $\lambda$ on $\mathcal{V}^*$. -/
lemma QuasisemilinearSecondOrderSystem.IsSmoothQuasiModeOn.toIsWeakQuasiModeOn
    {S : QuasisemilinearSecondOrderSystem d n}
    {Vstar : Set (QuasiState d n)} {ξ : EuclideanSpace ℝ (Fin d)}
    {lam : QuasiState d n → ℝ} {R : QuasiState d n → Submodule ℝ (QuasiState d n)}
    (hm : S.IsSmoothQuasiModeOn Vstar ξ lam R) :
    S.IsWeakQuasiModeOn Vstar ξ lam R := by
  rcases hm with ⟨hopen, hsub, hlam, hker, _⟩
  exact ⟨hopen, hsub, fun v hv ↦
    (hlam.contDiffAt (hopen.mem_nhds hv)).differentiableAt (by simp), hker⟩

/-- Linear degeneracy of a mode $(\lambda, \mathcal{R})$ on $\mathcal{V}^*$: every directional
derivative $D_v \lambda(v)[w]$ vanishes for all $v \in \mathcal{V}^*$ and $w \in \mathcal{R}(v)$.
-/
def IsLinearlyDegenerateModeOn (Vstar : Set (QuasiState d n)) (lam : QuasiState d n → ℝ)
    (R : QuasiState d n → Submodule ℝ (QuasiState d n)) : Prop :=
  ∀ v ∈ Vstar, ∀ w ∈ R v, fderiv ℝ lam v w = 0

@[simp]
lemma isLinearlyDegenerateModeOn_iff {Vstar : Set (QuasiState d n)}
    {lam : QuasiState d n → ℝ} {R : QuasiState d n → Submodule ℝ (QuasiState d n)} :
    IsLinearlyDegenerateModeOn Vstar lam R ↔
      ∀ v ∈ Vstar, ∀ w ∈ R v, fderiv ℝ lam v w = 0 := Iff.rfl

private lemma nonzero_speed_neg_isRoot_of_mode {v : QuasiState d n}
    {ξ : EuclideanSpace ℝ (Fin d)}
    {lamv : ℝ} (hlam : lamv ≠ 0) {Rv : Submodule ℝ (QuasiState d n)}
    (hRne : Rv ≠ ⊥)
    (hReq : Rv = LinearMap.ker ((-lamv) • S.quasiA0 v + S.quasiDirMat v ξ).mulVecLin) :
    ((S.freeze (quasiU d n v)).dispersionPoly ξ).IsRoot (-lamv) := by
  have hxi0 : -lamv ≠ 0 := neg_ne_zero.mpr hlam
  rw [← S.quasiPencil_apply v (-lamv) ξ, S.ker_quasiPencil_of_ne_zero v hxi0 ξ] at hReq
  have hLne : (S.freeze (quasiU d n v)).liftedAmplitudeSpace (-lamv) ξ ≠ ⊥ := by
    intro hbot
    apply hRne
    rw [hReq, hbot, Submodule.map_bot]
  have hXne : (S.freeze (quasiU d n v)).amplitudeSpace (-lamv) ξ ≠ ⊥ := by
    intro hbot
    apply hLne
    rw [LinearSecondOrderSystem.liftedAmplitudeSpace_def]
    dsimp only
    rw [hbot, Submodule.map_bot]
  obtain ⟨x, hxmem, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hXne
  rw [LinearSecondOrderSystem.mem_amplitudeSpace_iff] at hxmem
  have hdet : ((S.freeze (quasiU d n v)).pencil (-lamv) ξ).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hxne, hxmem⟩
  rw [Polynomial.IsRoot, LinearSecondOrderSystem.eval_dispersionPoly]
  exact hdet

/-- Along any direction $w$ with vanishing $U$-component (`quasiU d n w = 0`), a differentiable
mode speed $\lambda$ is locally constant near any point $v_0 \in \mathcal{V}^*$ where
$\lambda(v_0) \neq 0$, without requiring continuity of $B^{00}, C^j, B^{jk}$. -/
theorem QuasisemilinearSecondOrderSystem.lam_locally_const_fiber_of_ne_zero
    {Vstar : Set (QuasiState d n)} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {lam : QuasiState d n → ℝ} {R : QuasiState d n → Submodule ℝ (QuasiState d n)}
    (hSSDH : S.IsPointwiseSSDH) (hm : S.IsWeakQuasiModeOn Vstar ξ lam R)
    {v₀ w : QuasiState d n} (hv₀ : v₀ ∈ Vstar) (hlam₀ : lam v₀ ≠ 0) (hwU : quasiU d n w = 0) :
    ∀ᶠ t : ℝ in nhds 0, lam (v₀ + t • w) = lam v₀ := by
  classical
  rcases hm with ⟨hopen, hsub, hdiff, hmode⟩
  let U₀ := quasiU d n v₀
  have hU₀dom : U₀ ∈ S.Udom := hsub hv₀
  have hU₀ssdh := hSSDH U₀ hU₀dom
  let p := (S.freeze U₀).dispersionPoly ξ
  have hp0 : p ≠ 0 := by
    intro h0
    have hev := hU₀ssdh.eval_zero_ne_zero hξ
    rw [show (S.freeze U₀).dispersionPoly ξ = p from rfl, h0, Polynomial.eval_zero] at hev
    exact hev rfl
  let S₀ : Finset ℝ := p.roots.toFinset.erase (-lam v₀)
  have hcont_line : ContinuousAt (fun t : ℝ ↦ -lam (v₀ + t • w)) 0 := by
    have hcontv : ContinuousAt (fun t : ℝ ↦ v₀ + t • w) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hlam_at : ContinuousAt lam v₀ := (hdiff v₀ hv₀).continuousAt
    exact (hlam_at.comp_of_eq hcontv (by simp)).neg
  have hne0 : ∀ᶠ t : ℝ in nhds 0, -lam (v₀ + t • w) ≠ 0 :=
    hcont_line.eventually_ne (by simpa using neg_ne_zero.mpr hlam₀)
  have hneS : ∀ᶠ t : ℝ in nhds 0, ∀ r ∈ S₀, -lam (v₀ + t • w) ≠ r := by
    rw [Finset.eventually_all]
    intro r hr
    have hrne : -lam v₀ ≠ r := by
      intro heq
      rw [← heq] at hr
      exact Finset.notMem_erase _ _ hr
    exact hcont_line.eventually_ne (by simpa using hrne)
  have hinV : ∀ᶠ t : ℝ in nhds 0, v₀ + t • w ∈ Vstar := by
    have hcontv : ContinuousAt (fun t : ℝ ↦ v₀ + t • w) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    exact hcontv.eventually (hopen.mem_nhds (by simpa using hv₀))
  filter_upwards [hne0, hneS, hinV] with t ht0 htS htV
  have htlam : lam (v₀ + t • w) ≠ 0 := neg_ne_zero.mp ht0
  have hUt : quasiU d n (v₀ + t • w) = U₀ := by
    simp [U₀, map_add, map_smul, hwU]
  obtain ⟨htRne, htReq⟩ := hmode (v₀ + t • w) htV
  have hroot :
      ((S.freeze (quasiU d n (v₀ + t • w))).dispersionPoly ξ).IsRoot (-lam (v₀ + t • w)) :=
    nonzero_speed_neg_isRoot_of_mode S htlam htRne htReq
  rw [hUt] at hroot
  have hmem : -lam (v₀ + t • w) ∈ p.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr hroot)
  by_contra hneq
  have hne_neg : -lam (v₀ + t • w) ≠ -lam v₀ := fun h ↦ hneq (neg_inj.mp h)
  exact htS (-lam (v₀ + t • w)) (Finset.mem_erase.mpr ⟨hne_neg, hmem⟩) rfl

/-- At any point $v_0 \in \mathcal{V}^*$ with $\lambda(v_0) \neq 0$, linear degeneracy holds
without requiring continuity of $B^{00}, C^j, B^{jk}$. -/
theorem QuasisemilinearSecondOrderSystem.linearlyDegenerate_at_nonzero_speed
    {Vstar : Set (QuasiState d n)} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {lam : QuasiState d n → ℝ} {R : QuasiState d n → Submodule ℝ (QuasiState d n)}
    (hSSDH : S.IsPointwiseSSDH) (hm : S.IsWeakQuasiModeOn Vstar ξ lam R)
    {v₀ : QuasiState d n} (hv₀ : v₀ ∈ Vstar) (hlam₀ : lam v₀ ≠ 0) :
    ∀ w ∈ R v₀, fderiv ℝ lam v₀ w = 0 := by
  intro w hw
  have hReq := (hm.2.2.2 v₀ hv₀).2
  rw [hReq, ← S.quasiPencil_apply v₀ (-lam v₀) ξ] at hw
  have hwU : quasiU d n w = 0 :=
    S.quasiU_eq_zero_of_mem_ker_of_ne_zero (neg_ne_zero.mpr hlam₀) hw
  have hconst : ∀ᶠ t : ℝ in nhds 0, lam (v₀ + t • w) = lam v₀ :=
    S.lam_locally_const_fiber_of_ne_zero hξ hSSDH hm hv₀ hlam₀ hwU
  have hγ : HasDerivAt (fun t : ℝ ↦ v₀ + t • w) w 0 := by
    have hsm : HasDerivAt (fun t : ℝ ↦ t • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    exact (hasDerivAt_const (0 : ℝ) v₀).add hsm |>.congr_deriv (by simp) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hf0 : HasFDerivAt lam (fderiv ℝ lam v₀) (v₀ + (0 : ℝ) • w) := by
    simpa using (hm.2.2.1 v₀ hv₀).hasFDerivAt
  have hd1 : HasDerivAt (fun t : ℝ ↦ lam (v₀ + t • w)) (fderiv ℝ lam v₀ w) 0 :=
    hf0.comp_hasDerivAt 0 hγ
  have hd2 : HasDerivAt (fun t : ℝ ↦ lam (v₀ + t • w)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (lam v₀)).congr_of_eventuallyEq hconst
  exact hd1.unique hd2

/-- Any smooth mode $(\lambda, \mathcal{R})$ whose speed vanishes at $v_0 \in \mathcal{V}^*$ has
$\lambda = 0$ on a full neighborhood of $v_0$ (hence $D\lambda(v_0) = 0$), unconditionally and
without any regularity assumption on the principal coefficients $B^{00}, C^j, B^{jk}$: a local
smooth section of $\mathcal{R}$ taking the value $(0, \dots, 0, \mathbf{1})$ at $v_0$ has
non-vanishing $U$-component near $v_0$, which forces $\lambda(v) = 0$ since every non-zero-speed
kernel vector has vanishing $U$-component. -/
theorem QuasisemilinearSecondOrderSystem.lam_eventually_zero_of_smooth_mode
    {Vstar : Set (QuasiState d n)} {ξ : EuclideanSpace ℝ (Fin d)}
    {lam : QuasiState d n → ℝ} {R : QuasiState d n → Submodule ℝ (QuasiState d n)}
    (hm : S.IsSmoothQuasiModeOn Vstar ξ lam R)
    {v₀ : QuasiState d n} (hv₀ : v₀ ∈ Vstar) (hlam₀ : lam v₀ = 0) :
    (∀ᶠ v in nhds v₀, lam v = 0) ∧ fderiv ℝ lam v₀ = 0 := by
  rcases hm with ⟨_, _, _, hker, hframe⟩
  have hn : 0 < n := by
    refine Nat.pos_of_ne_zero fun hn0 ↦ ?_
    subst hn0
    have hzero : ∀ w : QuasiState d 0, w = 0 := fun w ↦ by
      ext a
      rcases a with (i | ⟨_, i⟩) | i <;> exact Fin.elim0 i
    apply (hker v₀ hv₀).1
    ext w
    simp [hzero w]
  let i₀ : Fin n := ⟨0, hn⟩
  let u₀ : QuasiState d n := uOnlyStateLin d n (fun _ ↦ 1)
  have hu₀ : u₀ ∈ R v₀ := by
    rw [(hker v₀ hv₀).2, ← S.quasiPencil_apply v₀ (-lam v₀) ξ, hlam₀, neg_zero,
      S.ker_quasiPencil_zero]
    exact Submodule.mem_sup_right (LinearMap.mem_range_self _ _)
  obtain ⟨O, m, r, hO, hv₀O, hOV, hr_smooth, hr_frame⟩ := hframe v₀ hv₀
  have hu₀_span : u₀ ∈ Submodule.span ℝ (Set.range fun i ↦ r i v₀) := by
    rw [(hr_frame v₀ hv₀O).2]
    exact hu₀
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu₀_span
  let W : QuasiState d n → QuasiState d n := fun v ↦ ∑ i : Fin m, c i • r i v
  have hO_nhds : O ∈ nhds v₀ := hO.mem_nhds hv₀O
  have hcontW : ContinuousAt W v₀ :=
    tendsto_finsetSum _ fun i _ ↦
      (continuousAt_const : ContinuousAt (fun _ ↦ c i) v₀).smul
        (((hr_smooth i).contDiffAt hO_nhds).continuousAt)
  let projU₀ : QuasiState d n →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) i₀).comp (quasiU d n)
  have hcont_coord : ContinuousAt (fun v ↦ projU₀ (W v)) v₀ :=
    projU₀.continuous.continuousAt.comp hcontW
  have hval₀ : projU₀ (W v₀) ≠ 0 := by
    have hWv₀ : W v₀ = u₀ := hc
    simp [projU₀, hWv₀, u₀]
  have hev_nz : ∀ᶠ v in nhds v₀, projU₀ (W v) ≠ 0 := hcont_coord.eventually_ne hval₀
  have hev_zero : ∀ᶠ v in nhds v₀, lam v = 0 := by
    filter_upwards [hO_nhds, hev_nz] with v hvO hvnz
    by_contra hlamv
    have hWv_span : W v ∈ Submodule.span ℝ (Set.range fun i ↦ r i v) :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c, rfl⟩
    have hWv_ker : W v ∈ LinearMap.ker (S.quasiPencil v (-lam v) ξ).mulVecLin := by
      rw [S.quasiPencil_apply, ← (hker v (hOV hvO)).2, ← (hr_frame v hvO).2]
      exact hWv_span
    have hUzero : quasiU d n (W v) = 0 :=
      S.quasiU_eq_zero_of_mem_ker_of_ne_zero (neg_ne_zero.mpr hlamv) hWv_ker
    exact hvnz (by simp [projU₀, hUzero])
  refine ⟨hev_zero, ?_⟩
  have hconst : (fun _ : QuasiState d n ↦ (0 : ℝ)) =ᶠ[nhds v₀] lam :=
    hev_zero.mono fun _ h ↦ h.symm
  rw [← hconst.fderiv_eq]
  simp

/-- Under pointwise semi-strict definite hyperbolicity, every smooth mode $(\lambda, \mathcal{R})$
of the $(d+2)n$-dimensional first-order counterpart of a quasisemilinear second-order hyperbolic
system is linearly degenerate. -/
theorem QuasisemilinearSecondOrderSystem.proposition_1_linearly_degenerate
    {Vstar : Set (QuasiState d n)} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hSSDH : S.IsPointwiseSSDH)
    {lam : QuasiState d n → ℝ} {R : QuasiState d n → Submodule ℝ (QuasiState d n)}
    (hm : S.IsSmoothQuasiModeOn Vstar ξ lam R) :
    IsLinearlyDegenerateModeOn Vstar lam R := by
  intro v hv w hw
  by_cases hlam : lam v = 0
  · have hfd := (S.lam_eventually_zero_of_smooth_mode hm hv hlam).2
    simp [hfd]
  · exact S.linearlyDegenerate_at_nonzero_speed hξ hSSDH hm.toIsWeakQuasiModeOn hv hlam w hw

/-- Under coefficient continuity on the open domain $\mathcal{U}$, a weak mode speed $\lambda$
vanishing at $v_0 \in \mathcal{V}^*$ vanishes on a full neighborhood of $v_0$, hence
`fderiv ℝ lam v₀ = 0`. -/
theorem QuasisemilinearSecondOrderSystem.lam_eventually_zero_of_zero
    {Vstar : Set (QuasiState d n)} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hUdom : IsOpen S.Udom) (hSSDH : S.IsPointwiseSSDH) (hcont : S.HasContinuousCoeffs)
    {lam : QuasiState d n → ℝ} {R : QuasiState d n → Submodule ℝ (QuasiState d n)}
    (hm : S.IsWeakQuasiModeOn Vstar ξ lam R) {v₀ : QuasiState d n} (hv₀ : v₀ ∈ Vstar)
    (hlam₀ : lam v₀ = 0) :
    (∀ᶠ v in nhds v₀, lam v = 0) ∧ fderiv ℝ lam v₀ = 0 := by
  rcases hm with ⟨hopen, hsub, hdiff, hmode⟩
  rcases hcont with ⟨hB00, hC, hB⟩
  have hU₀ : quasiU d n v₀ ∈ S.Udom := hsub hv₀
  have hU₀_nhds : S.Udom ∈ nhds (quasiU d n v₀) := hUdom.mem_nhds hU₀
  have hB00v : ContinuousAt (fun v ↦ S.B00 (quasiU d n v)) v₀ :=
    (hB00.continuousAt hU₀_nhds).comp (quasiU d n).continuous.continuousAt
  have hCv : ∀ j : Fin d, ContinuousAt (fun v ↦ S.C (quasiU d n v) j) v₀ := fun j ↦
    ((hC j).continuousAt hU₀_nhds).comp (quasiU d n).continuous.continuousAt
  have hBv : ∀ j k : Fin d, ContinuousAt (fun v ↦ S.B (quasiU d n v) j k) v₀ := fun j k ↦
    ((hB j k).continuousAt hU₀_nhds).comp (quasiU d n).continuous.continuousAt
  have hlamv : ContinuousAt lam v₀ := (hdiff v₀ hv₀).continuousAt
  let detFn : QuasiState d n → ℝ := fun v ↦
    ((S.freeze (quasiU d n v)).pencil (-lam v) ξ).det
  have hcont_pen : ContinuousAt (fun v ↦ (S.freeze (quasiU d n v)).pencil (-lam v) ξ) v₀ := by
    have hpen_eq : (fun v ↦ (S.freeze (quasiU d n v)).pencil (-lam v) ξ) =
        fun v ↦ ((-lam v) ^ 2) • S.B00 (quasiU d n v) +
          (-lam v) • (∑ j : Fin d, ξ j • S.C (quasiU d n v) j) +
          ∑ j : Fin d, ∑ k : Fin d, (ξ j * ξ k) • S.B (quasiU d n v) j k := by
      ext1 v
      simp [LinearSecondOrderSystem.pencil_apply, LinearSecondOrderSystem.CMat_apply,
        LinearSecondOrderSystem.BMat_apply]
    rw [hpen_eq]
    have h1 : ContinuousAt (fun v ↦ ((-lam v) ^ 2) • S.B00 (quasiU d n v)) v₀ :=
      (hlamv.neg.pow 2).smul hB00v
    have h2 : ContinuousAt (fun v ↦ (-lam v) • (∑ j : Fin d, ξ j • S.C (quasiU d n v) j)) v₀ :=
      hlamv.neg.smul (tendsto_finsetSum _ fun j _ ↦
        (continuousAt_const (y := ξ j) : ContinuousAt (fun _ ↦ ξ j) v₀).smul (hCv j))
    have h3 : ContinuousAt
        (fun v ↦ ∑ j : Fin d, ∑ k : Fin d, (ξ j * ξ k) • S.B (quasiU d n v) j k) v₀ :=
      tendsto_finsetSum _ fun j _ ↦
        tendsto_finsetSum _ fun k _ ↦
          (continuousAt_const (y := ξ j * ξ k) :
            ContinuousAt (fun _ ↦ ξ j * ξ k) v₀).smul (hBv j k)
    exact (h1.add h2).add h3
  have hcont_det : ContinuousAt detFn v₀ :=
    (Continuous.matrix_det continuous_id).continuousAt.comp hcont_pen
  have hdet0 : detFn v₀ ≠ 0 := by
    have hBmat : ((S.freeze (quasiU d n v₀)).BMat ξ).det ≠ 0 :=
      (hSSDH _ hU₀).det_BMat_ne_zero hξ
    simpa [detFn, hlam₀, LinearSecondOrderSystem.pencil_apply] using hBmat
  have hev_det : ∀ᶠ v in nhds v₀, detFn v ≠ 0 := hcont_det.eventually_ne hdet0
  have hev_V : ∀ᶠ v in nhds v₀, v ∈ Vstar := hopen.mem_nhds hv₀
  have hev_zero : ∀ᶠ v in nhds v₀, lam v = 0 := by
    filter_upwards [hev_det, hev_V] with v hv_det hv_V
    by_contra hlamv
    obtain ⟨hRne, hReq⟩ := hmode v hv_V
    have hroot : ((S.freeze (quasiU d n v)).dispersionPoly ξ).IsRoot (-lam v) :=
      nonzero_speed_neg_isRoot_of_mode S hlamv hRne hReq
    rw [Polynomial.IsRoot, LinearSecondOrderSystem.eval_dispersionPoly] at hroot
    exact hv_det hroot
  refine ⟨hev_zero, ?_⟩
  have hconst : (fun _ : QuasiState d n ↦ (0 : ℝ)) =ᶠ[nhds v₀] lam :=
    hev_zero.mono fun _ h ↦ h.symm
  rw [← hconst.fderiv_eq]
  simp

/-- Companion linear-degeneracy theorem for weak modes (`IsWeakQuasiModeOn`, where no smooth
local frame for $\mathcal{R}$ is assumed) under continuity of the principal coefficients on the
open state domain $\mathcal{U}$. -/
theorem QuasisemilinearSecondOrderSystem.proposition_1_of_hasContinuousCoeffs
    {Vstar : Set (QuasiState d n)} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hUdom : IsOpen S.Udom) (hSSDH : S.IsPointwiseSSDH) (hcont : S.HasContinuousCoeffs)
    {lam : QuasiState d n → ℝ} {R : QuasiState d n → Submodule ℝ (QuasiState d n)}
    (hm : S.IsWeakQuasiModeOn Vstar ξ lam R) :
    IsLinearlyDegenerateModeOn Vstar lam R := by
  intro v hv w hw
  by_cases hlam : lam v = 0
  · have hfd := (S.lam_eventually_zero_of_zero hξ hUdom hSSDH hcont hm hv hlam).2
    simp [hfd]
  · exact S.linearlyDegenerate_at_nonzero_speed hξ hSSDH hm hv hlam w hw

end Proposition1

section DiscontinuousSharpnessCounterexample

/-- Sharpness counterexample ($d = n = 1$) for weak modes without a smooth local frame, with
$B^{00}(U) = -1$, $C^1(U) = 0$, and discontinuous $B^{11}(U) = 1$ at $U = 0$ and $U^2$ for
$U \neq 0$: pointwise semi-strict definite hyperbolicity holds at every $U \in \mathbb{R}$, yet
the weak mode $\lambda(P, Q, U) = U$ fails linear degeneracy at $U = 0$. -/
noncomputable def discontinuousCounterSystem : QuasisemilinearSecondOrderSystem 1 1 where
  Udom := Set.univ
  B00 _ := -1
  C _ _ := 0
  B U _ _ := Matrix.of fun _ _ ↦ if U 0 = 0 then (1 : ℝ) else (U 0) ^ 2
  H _ _ _ := 0

private lemma discontinuousCounterSystem_coeff_pos (U : Fin 1 → ℝ) :
    0 < (if U 0 = 0 then (1 : ℝ) else (U 0) ^ 2) := by
  split_ifs with h
  · norm_num
  · exact sq_pos_of_ne_zero h

private lemma sphere_fin1_sq_eq_one
    {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    ξ 0 ^ 2 = 1 := by
  have hnorm : ‖ξ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hξ
  have hs := EuclideanSpace.norm_sq_eq ξ
  rw [hnorm, one_pow, Fin.sum_univ_one] at hs
  simpa [Real.norm_eq_abs, sq_abs] using hs.symm

private lemma discontinuousCounterSystem_dispersionPoly (U : Fin 1 → ℝ)
    {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    (discontinuousCounterSystem.freeze U).dispersionPoly ξ =
      negQuadPoly 1 0 (if U 0 = 0 then (1 : ℝ) else (U 0) ^ 2) := by
  have hsq : ξ 0 ^ 2 = 1 := sphere_fin1_sq_eq_one hξ
  rw [LinearSecondOrderSystem.dispersionPoly_def]
  dsimp only
  have hpen : (discontinuousCounterSystem.freeze U).polyPencil ξ =
      Matrix.diagonal (fun _ : Fin 1 ↦
        negQuadPoly 1 0 (if U 0 = 0 then (1 : ℝ) else (U 0) ^ 2)) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    have hBe : (discontinuousCounterSystem.freeze U).BMat ξ 0 0 =
        if U 0 = 0 then (1 : ℝ) else (U 0) ^ 2 := by
      rw [LinearSecondOrderSystem.BMat_apply]
      simp only [QuasisemilinearSecondOrderSystem.freeze_B, discontinuousCounterSystem,
        Fin.sum_univ_one, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [← pow_two, hsq, one_mul]
    have hCe : (discontinuousCounterSystem.freeze U).CMat ξ 0 0 = 0 := by
      simp [discontinuousCounterSystem, LinearSecondOrderSystem.CMat_apply]
    have hB00e : (discontinuousCounterSystem.freeze U).B00 0 0 = -1 := by
      simp [discontinuousCounterSystem]
    rw [LinearSecondOrderSystem.polyPencil_apply, hB00e, hCe, hBe, Matrix.diagonal_apply_eq,
      negQuadPoly_def]
    simp
  rw [hpen, Matrix.det_diagonal, Fin.prod_univ_one]

/-- `discontinuousCounterSystem` is pointwise semi-strictly definitely hyperbolic at every
$U \in \mathbb{R}$. -/
theorem isPointwiseSSDH_discontinuousCounterSystem :
    discontinuousCounterSystem.IsPointwiseSSDH := by
  intro U _
  let c : ℝ := if U 0 = 0 then 1 else (U 0) ^ 2
  have hc : 0 < c := discontinuousCounterSystem_coeff_pos U
  have hB00 : (-(discontinuousCounterSystem.freeze U).B00).PosDef := by
    have heq : -(discontinuousCounterSystem.freeze U).B00 = 1 := by
      simp [discontinuousCounterSystem]
    rw [heq]
    exact Matrix.PosDef.one
  let r₁ := (0 + √(0 ^ 2 + 4 * 1 * c)) / (2 * 1)
  let r₂ := (0 - √(0 ^ 2 + 4 * 1 * c)) / (2 * 1)
  have hne : r₁ ≠ r₂ := negQuadPoly_roots_ne zero_lt_one hc
  have hnd : ({r₁, r₂} : Multiset ℝ).Nodup := by
    simp [Multiset.nodup_cons, hne]
  have hr : (negQuadPoly 1 0 c).roots = {r₁, r₂} :=
    negQuadPoly_roots zero_lt_one hc
  rw [LinearSecondOrderSystem.isSemiStrictlyDefinitelyHyperbolic_iff]
  refine ⟨hB00, ?_, ?_, ?_⟩
  · intro ξ hξ
    rw [discontinuousCounterSystem_dispersionPoly U hξ]
    refine ⟨negQuadPoly_natDegree zero_lt_one hc, negQuadPoly_splits zero_lt_one hc, ?_⟩
    change (negQuadPoly 1 0 c).eval 0 ≠ 0
    simp [hc.ne']
  · intro ξ hξ η hη
    have hm : ∀ ζ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        polyRootMultiplicities ((discontinuousCounterSystem.freeze U).dispersionPoly ζ) =
          {1, 1} := by
      intro ζ hζ
      rw [discontinuousCounterSystem_dispersionPoly U hζ, polyRootMultiplicities_def]
      dsimp only
      change Multiset.map (negQuadPoly 1 0 c).rootMultiplicity (negQuadPoly 1 0 c).roots.dedup =
        {1, 1}
      rw [hr, Multiset.dedup_eq_self.mpr hnd]
      have hmem : ∀ x ∈ ({r₁, r₂} : Multiset ℝ),
          (negQuadPoly 1 0 c).rootMultiplicity x = 1 := by
        intro x hx
        rw [← Polynomial.count_roots, hr]
        exact Multiset.count_eq_one_of_mem hnd hx
      rw [Multiset.map_congr rfl hmem]
      simp
    rw [hm ξ hξ, hm η hη]
  · intro ξ hξ ξ₀ hroot
    rw [discontinuousCounterSystem_dispersionPoly U hξ] at hroot ⊢
    change (negQuadPoly 1 0 c).IsRoot ξ₀ at hroot
    have hmem : ξ₀ ∈ (negQuadPoly 1 0 c).roots :=
      (Polynomial.mem_roots (negQuadPoly_ne_zero hc)).mpr hroot
    rw [hr] at hmem
    have hm1 : (negQuadPoly 1 0 c).rootMultiplicity ξ₀ = 1 := by
      rw [← Polynomial.count_roots, hr]
      exact Multiset.count_eq_one_of_mem hnd hmem
    rw [hm1]
    have hev0 : (negQuadPoly 1 0 c).eval ξ₀ = 0 := hroot
    have hpen : (discontinuousCounterSystem.freeze U).pencil ξ₀ ξ = 0 := by
      have hsq : ξ 0 ^ 2 = 1 := sphere_fin1_sq_eq_one hξ
      refine Matrix.ext fun i j ↦ ?_
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      have hBe : (discontinuousCounterSystem.freeze U).BMat ξ 0 0 = c := by
        rw [LinearSecondOrderSystem.BMat_apply]
        simp only [QuasisemilinearSecondOrderSystem.freeze_B, discontinuousCounterSystem,
          Fin.sum_univ_one, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        rw [← pow_two, hsq, one_mul]
      have hCe : (discontinuousCounterSystem.freeze U).CMat ξ 0 0 = 0 := by
        simp [discontinuousCounterSystem, LinearSecondOrderSystem.CMat_apply]
      have hB00e : (discontinuousCounterSystem.freeze U).B00 0 0 = -1 := by
        simp [discontinuousCounterSystem]
      rw [LinearSecondOrderSystem.pencil_apply, Matrix.add_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hB00e, hCe, hBe]
      rw [eval_negQuadPoly] at hev0
      change -(1 * ξ₀ ^ 2) + 0 * ξ₀ + c = 0 at hev0
      change ξ₀ ^ 2 * -1 + ξ₀ * 0 + c = 0
      linarith [hev0]
    rw [LinearSecondOrderSystem.amplitudeSpace_def]
    dsimp only
    rw [congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ Module.finrank ℝ (LinearMap.ker M.mulVecLin))
      hpen]
    have hker0 : LinearMap.ker (0 : Matrix (Fin 1) (Fin 1) ℝ).mulVecLin = ⊤ := by
      ext x
      simp
    rw [hker0, finrank_top, Module.finrank_fin_fun]

/-- Linear speed function $\lambda(P, Q, U) = U_0$ used in the discontinuous-$B$ sharpness
counterexample. -/
noncomputable def counterModeLam : QuasiState 1 1 → ℝ :=
  fun v ↦ quasiU 1 1 v 0

/-- Associated mode space $\ker(-\lambda(v)\mathcal{A}^0(v) + \mathcal{A}(v, \boldsymbol{\xi}))$
of `discontinuousCounterSystem`. -/
noncomputable def counterModeSpace (ξ : EuclideanSpace ℝ (Fin 1)) (v : QuasiState 1 1) :
    Submodule ℝ (QuasiState 1 1) :=
  LinearMap.ker
    ((-counterModeLam v) • discontinuousCounterSystem.quasiA0 v +
      discontinuousCounterSystem.quasiDirMat v ξ).mulVecLin

/-- $(\lambda, \mathcal{R})$ with $\lambda(P, Q, U) = U_0$ is a weak mode everywhere on
$\mathbb{R}^3$ for `discontinuousCounterSystem`. -/
theorem isWeakQuasiModeOn_discontinuousCounterSystem
    {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    discontinuousCounterSystem.IsWeakQuasiModeOn
      Set.univ ξ counterModeLam (counterModeSpace ξ) := by
  have hsq : ξ 0 ^ 2 = 1 := sphere_fin1_sq_eq_one hξ
  let L : QuasiState 1 1 →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) 0).comp (quasiU 1 1)
  have hlam_eq : counterModeLam = L := rfl
  refine ⟨isOpen_univ, fun _ _ ↦ Set.mem_univ _, ?_, ?_⟩
  · intro v _
    rw [hlam_eq]
    exact L.differentiableAt
  · intro v _
    refine ⟨?_, rfl⟩
    rw [counterModeSpace, ← discontinuousCounterSystem.quasiPencil_apply v (-counterModeLam v) ξ]
    by_cases hv : v (Sum.inr 0) = 0
    · have h0 : counterModeLam v = 0 := by simp [counterModeLam, hv]
      rw [h0, neg_zero, discontinuousCounterSystem.ker_quasiPencil_zero]
      intro hbot
      have hmem : uOnlyStateLin 1 1 (fun _ ↦ 1) ∈
          ((discontinuousCounterSystem.freeze (quasiU 1 1 v)).zeroModeSpace ξ).map
            (zeroEndStateLin 1 1) ⊔ LinearMap.range (uOnlyStateLin 1 1) :=
        Submodule.mem_sup_right (LinearMap.mem_range_self _ _)
      rw [hbot, Submodule.mem_bot] at hmem
      have hi := congrFun hmem (Sum.inr 0)
      simp at hi
    · have hlam_ne : counterModeLam v ≠ 0 := by simpa [counterModeLam] using hv
      have hxi0 : -counterModeLam v ≠ 0 := neg_ne_zero.mpr hlam_ne
      rw [discontinuousCounterSystem.ker_quasiPencil_of_ne_zero v hxi0 ξ]
      have hx : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈
          (discontinuousCounterSystem.freeze (quasiU 1 1 v)).amplitudeSpace
            (-counterModeLam v) ξ := by
        rw [LinearSecondOrderSystem.mem_amplitudeSpace_iff]
        ext i
        fin_cases i
        simp [LinearSecondOrderSystem.pencil_apply, LinearSecondOrderSystem.CMat_apply,
          LinearSecondOrderSystem.BMat_apply, discontinuousCounterSystem, counterModeLam, hv,
          Matrix.mulVec, dotProduct]
        nlinarith [hsq]
      intro hbot
      have hmem : zeroEndStateLin 1 1
          (liftAmplitudeLin (-counterModeLam v) ξ (fun _ ↦ 1)) ∈
            ((discontinuousCounterSystem.freeze (quasiU 1 1 v)).liftedAmplitudeSpace
              (-counterModeLam v) ξ).map (zeroEndStateLin 1 1) := by
        refine Submodule.mem_map_of_mem ?_
        rw [LinearSecondOrderSystem.mem_liftedAmplitudeSpace_iff]
        exact ⟨fun _ ↦ 1, hx, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have hi := congrFun hmem (Sum.inl (Sum.inl 0))
      simp [hxi0] at hi

/-- Continuity of principal coefficients is sharp for weak modes lacking a smooth local frame:
`discontinuousCounterSystem` is pointwise semi-strictly definitely hyperbolic on
$\mathcal{U} = \mathbb{R}$, yet the weak mode `(counterModeLam, counterModeSpace ξ)` fails linear
degeneracy at $v = 0$. -/
theorem not_linearlyDegenerate_discontinuousCounterSystem
    {ξ : EuclideanSpace ℝ (Fin 1)} :
    ¬ IsLinearlyDegenerateModeOn Set.univ counterModeLam (counterModeSpace ξ) := by
  intro hld
  let w : QuasiState 1 1 := uOnlyStateLin 1 1 (fun _ ↦ 1)
  have hw : w ∈ counterModeSpace ξ 0 := by
    rw [counterModeSpace, ← discontinuousCounterSystem.quasiPencil_apply 0 (-counterModeLam 0) ξ]
    have h0 : -counterModeLam 0 = 0 := by simp [counterModeLam]
    rw [h0, discontinuousCounterSystem.ker_quasiPencil_zero]
    exact Submodule.mem_sup_right (LinearMap.mem_range_self _ _)
  have hderiv0 := hld 0 (Set.mem_univ _) w hw
  let L : QuasiState 1 1 →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) 0).comp (quasiU 1 1)
  have hlam_eq : counterModeLam = L := rfl
  rw [hlam_eq, L.fderiv] at hderiv0
  have hL : L w = 1 := by simp [L, w]
  change L w = 0 at hderiv0
  linarith

/-- Consequently, `(counterModeLam, counterModeSpace ξ)` does not admit a local smooth frame
around $v = 0$: its eigenspace jumps from the $(P, Q)$-plane for $U_0 \neq 0$ to the $U$-axis at
$U_0 = 0$, so `IsSmoothQuasiModeOn` fails. -/
theorem not_isSmoothQuasiModeOn_discontinuousCounterSystem
    {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    ¬ discontinuousCounterSystem.IsSmoothQuasiModeOn
        Set.univ ξ counterModeLam (counterModeSpace ξ) := fun hm ↦
  not_linearlyDegenerate_discontinuousCounterSystem
    (discontinuousCounterSystem.proposition_1_linearly_degenerate hξ
      isPointwiseSSDH_discontinuousCounterSystem hm)

end DiscontinuousSharpnessCounterexample

end Papers.arxiv_2406_00719
