module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Delplancke, Kris Thielemans,
   Matthias J. Ehrhardt, "Accelerated Convergent Motion Compensated Image Reconstruction",
   arXiv:2410.10503 (v1), https://arxiv.org/abs/2410.10503. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Motion-Compensated Image Reconstruction Variational Model

Formalizes Section 2.1 (`summary.tex:373-378`) of Delplancke, Thielemans, and Ehrhardt
(`arXiv:2410.10503v1`): the gated forward model $A_i = A D_i$, stacked multi-gate operator
$(A_1, \dots, A_N) : X \toL[\mathbb{R}] \mathrm{PiLp}\,2\,(\mathrm{Fin}\,N \to Y)$, variational
objective $O(x) = g(x) + \sum_{i=1}^N f_i(A_i x)$ with $f_i(y) = N^{-1}\|y - d_i\|^2$ and
$g(x) = \alpha\|x\|^2$, exact Legendre–Fenchel conjugates $f_i^*(y^*) = \langle y^*, d_i \rangle
+ \frac{N}{4}\|y^*\|^2$, strong convexity moduli $\mu_g = 2\alpha$ and $\mu_{f_i^*} = N/2$,
closed-form proximal operators, and primal–dual saddle-point existence and uniqueness.

## Main declarations

- Gate & stacked forward operators: `gateOp`, `stackedGateOp`, `norm_gateOp_of_unitary`,
  `norm_gateOp_le_stackedGateOp`, `norm_stackedGateOp_sq_le_sum`,
  `norm_stackedGateOp_sq_of_norm_preserving`.
- Objective, regularizer & data fidelity: `tikhonovReg`, `gateDataFidelity`, `mcirObjective`,
  `tikhonovRegEReal`, `gateDataFidelityEReal`.
- Fenchel conjugates & strong convexity: `gateDataFidelityConj`, `gateDataFidelityConjEReal`,
  `fenchelConjugate_gateDataFidelityEReal`, `strongConvexOn_tikhonovReg`,
  `strongConvexOn_gateDataFidelityConj`, `strongConvex_modulus_prod`.
- Closed-form proximal maps & saddle points: `proximalMap_tikhonovRegEReal`,
  `proximalMap_gateDataFidelityConjEReal`, `IsMCIRSaddlePoint`, `isMCIRSaddlePoint_iff`,
  `IsMCIRSaddlePoint.eq_of_isMCIRSaddlePoint`, `existsUnique_isMCIRSaddlePoint`.

## Source correspondence

- `summary.tex:374-378` (Section 2.1): `gateOp`, `stackedGateOp`, `tikhonovReg`,
  `gateDataFidelity`, `mcirObjective`, `gateDataFidelityConj`, `strongConvex_modulus_prod`,
  `IsMCIRSaddlePoint`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_10503

/-! ### 1. Gated and Stacked Forward Operators -/

section ForwardOperators

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Gate forward operator $A_i = A \circ D_i : X \toL[\mathbb{R}] Y$ composing a forward
operator $A$ with the displacement operator $D_i$ of gate $i$. -/
@[expose] noncomputable def gateOp {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X))
    (i : Fin N) : X →L[ℝ] Y :=
  A.comp (D i)

/-- Definitional formula for `gateOp`. -/
theorem gateOp_def {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (i : Fin N) :
    gateOp A D i = A.comp (D i) := rfl

/-- Evaluation formula for `gateOp`. -/
@[simp, grind =]
theorem gateOp_apply {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (i : Fin N) (x : X) :
    gateOp A D i x = A (D i x) := rfl

/-- When displacement $D_i$ is a surjective linear isometry ($\|D_i x\| = \|x\|$),
$\|A_i\| = \|A\|$. -/
theorem norm_gateOp_of_unitary {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (i : Fin N)
    (hD_iso : ∀ x : X, ‖D i x‖ = ‖x‖) (hD_surj : Function.Surjective (D i)) :
    ‖gateOp A D i‖ = ‖A‖ := by
  have hle : ‖gateOp A D i‖ ≤ ‖A‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
    calc ‖A (D i x)‖ ≤ ‖A‖ * ‖D i x‖ := A.le_opNorm (D i x)
      _ = ‖A‖ * ‖x‖ := by rw [hD_iso x]
  have hge : ‖A‖ ≤ ‖gateOp A D i‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hD_surj y
    calc ‖A (D i x)‖ = ‖gateOp A D i x‖ := rfl
      _ ≤ ‖gateOp A D i‖ * ‖x‖ := (gateOp A D i).le_opNorm x
      _ = ‖gateOp A D i‖ * ‖D i x‖ := by rw [hD_iso x]
  exact le_antisymm hle hge

/-- Stacked multi-gate forward operator $(A_1, \dots, A_N) : X \toL[\mathbb{R}]
\mathrm{PiLp}\,2\,(\mathrm{Fin}\,N \to Y)$ mapping $x \mapsto (A_i x)_{i \in \mathrm{Fin}\,N}$. -/
@[expose] noncomputable def stackedGateOp {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) :
    X →L[ℝ] PiLp 2 (fun _ : Fin N ↦ Y) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ Y)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ gateOp A D i)

/-- Definitional formula for `stackedGateOp`. -/
theorem stackedGateOp_def {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) :
    stackedGateOp A D =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ Y)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ gateOp A D i) := rfl

/-- Coordinate evaluation of `stackedGateOp`. -/
@[simp, grind =]
theorem stackedGateOp_apply_ofLp {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X))
    (x : X) (i : Fin N) :
    (stackedGateOp A D x).ofLp i = gateOp A D i x := rfl

/-- Squared norm of `stackedGateOp A D x` in `PiLp 2`. -/
theorem norm_stackedGateOp_apply_sq {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (x : X) :
    ‖stackedGateOp A D x‖ ^ 2 = ∑ i : Fin N, ‖gateOp A D i x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [stackedGateOp_apply_ofLp]

/-- Adjoint evaluation of `stackedGateOp`: $\mathbf{A}^* y = \sum_{i} A_i^* y_i$. -/
theorem adjoint_stackedGateOp_apply [CompleteSpace X] [CompleteSpace Y]
    {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X))
    (y : PiLp 2 (fun _ : Fin N ↦ Y)) :
    ContinuousLinearMap.adjoint (stackedGateOp A D) y =
      ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (y.ofLp i) := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [stackedGateOp_apply_ofLp, ContinuousLinearMap.adjoint_inner_left]

/-- Each individual gate norm is bounded by the stacked operator norm:
$\|A_i\| \le \|(A_1, \dots, A_N)\|$. -/
theorem norm_gateOp_le_stackedGateOp {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X))
    (i : Fin N) :
    ‖gateOp A D i‖ ≤ ‖stackedGateOp A D‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hsingle : ‖gateOp A D i x‖ ^ 2 ≤ ‖stackedGateOp A D x‖ ^ 2 := by
    rw [norm_stackedGateOp_apply_sq]
    exact Finset.single_le_sum (f := fun j ↦ ‖gateOp A D j x‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hle_norm : ‖gateOp A D i x‖ ≤ ‖stackedGateOp A D x‖ := by
    nlinarith [norm_nonneg (gateOp A D i x), norm_nonneg (stackedGateOp A D x)]
  exact hle_norm.trans ((stackedGateOp A D).le_opNorm x)

/-- Upper bound on the squared stacked operator norm:
$\|(A_1, \dots, A_N)\|^2 \le \sum_{i=1}^N \|A_i\|^2$. -/
theorem norm_stackedGateOp_sq_le_sum {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) :
    ‖stackedGateOp A D‖ ^ 2 ≤ ∑ i : Fin N, ‖gateOp A D i‖ ^ 2 := by
  have hbound : ‖stackedGateOp A D‖ ≤ Real.sqrt (∑ i : Fin N, ‖gateOp A D i‖ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    have hsq : ‖stackedGateOp A D x‖ ^ 2 ≤
        (Real.sqrt (∑ i : Fin N, ‖gateOp A D i‖ ^ 2) * ‖x‖) ^ 2 := by
      rw [norm_stackedGateOp_apply_sq, mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := (gateOp A D i).le_opNorm x
      nlinarith [norm_nonneg (gateOp A D i x), norm_nonneg (gateOp A D i), norm_nonneg x]
    nlinarith [norm_nonneg (stackedGateOp A D x),
      mul_nonneg (Real.sqrt_nonneg (∑ i : Fin N, ‖gateOp A D i‖ ^ 2)) (norm_nonneg x)]
  calc ‖stackedGateOp A D‖ ^ 2
      ≤ (Real.sqrt (∑ i : Fin N, ‖gateOp A D i‖ ^ 2)) ^ 2 := by
        nlinarith [norm_nonneg (stackedGateOp A D),
          Real.sqrt_nonneg (∑ i : Fin N, ‖gateOp A D i‖ ^ 2)]
    _ = ∑ i : Fin N, ‖gateOp A D i‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact stacked operator norm when each $A_i$ preserves $\|A x\|$:
$\|(A_1, \dots, A_N)\|^2 = N \|A\|^2$. -/
theorem norm_stackedGateOp_sq_of_norm_preserving {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (hpres : ∀ i : Fin N, ∀ x : X, ‖A (D i x)‖ = ‖A x‖) :
    ‖stackedGateOp A D‖ ^ 2 = (N : ℝ) * ‖A‖ ^ 2 := by
  have hnorm_eq : ∀ x : X, ‖stackedGateOp A D x‖ = Real.sqrt (N : ℝ) * ‖A x‖ := by
    intro x
    have hsq : ‖stackedGateOp A D x‖ ^ 2 = (Real.sqrt (N : ℝ) * ‖A x‖) ^ 2 := by
      rw [norm_stackedGateOp_apply_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      simp [hpres]
    nlinarith [norm_nonneg (stackedGateOp A D x),
      mul_nonneg (Real.sqrt_nonneg (N : ℝ)) (norm_nonneg (A x))]
  have hop : ‖stackedGateOp A D‖ = Real.sqrt (N : ℝ) * ‖A‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      rw [hnorm_eq x, mul_assoc]
      exact mul_le_mul_of_nonneg_left (A.le_opNorm x) (Real.sqrt_nonneg _)
    · by_cases hN : N = 0
      · subst hN; simp
      · have hpos : 0 < Real.sqrt (N : ℝ) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
        have hle_div : ‖A‖ ≤ ‖stackedGateOp A D‖ / Real.sqrt (N : ℝ) := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
          rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm, ← hnorm_eq x]
          exact (stackedGateOp A D).le_opNorm x
        rw [mul_comm]
        exact (le_div_iff₀ hpos).mp hle_div
  rw [hop, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]

end ForwardOperators

/-! ### 2. Variational Model, Conjugates & Strong Convexity -/

section ObjectiveDefs

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- Tikhonov quadratic regularizer $g(x) = \alpha \|x\|^2$. -/
@[expose] def tikhonovReg (α : ℝ) (x : X) : ℝ :=
  α * ‖x‖ ^ 2

/-- Definitional formula for `tikhonovReg`. -/
theorem tikhonovReg_def (α : ℝ) (x : X) : tikhonovReg α x = α * ‖x‖ ^ 2 := rfl

/-- Evaluation formula for `tikhonovReg`. -/
@[simp, grind =]
theorem tikhonovReg_apply (α : ℝ) (x : X) : tikhonovReg α x = α * ‖x‖ ^ 2 := rfl

/-- Extended-real lift of `tikhonovReg`. -/
@[expose] def tikhonovRegEReal (α : ℝ) (x : X) : EReal :=
  (tikhonovReg α x : EReal)

/-- Definitional formula for `tikhonovRegEReal`. -/
theorem tikhonovRegEReal_def (α : ℝ) (x : X) :
    tikhonovRegEReal α x = ((α * ‖x‖ ^ 2 : ℝ) : EReal) := rfl

/-- Evaluation formula for `tikhonovRegEReal`. -/
@[simp, grind =]
theorem tikhonovRegEReal_apply (α : ℝ) (x : X) :
    tikhonovRegEReal α x = ((α * ‖x‖ ^ 2 : ℝ) : EReal) := rfl

/-- Gate data-fidelity functional $f_i(y) = N^{-1} \|y - d_i\|^2$ on $Y$. -/
@[expose] noncomputable def gateDataFidelity (N : ℕ) (d : Fin N → Y) (i : Fin N) (y : Y) : ℝ :=
  (N : ℝ)⁻¹ * ‖y - d i‖ ^ 2

/-- Definitional formula for `gateDataFidelity`. -/
theorem gateDataFidelity_def (N : ℕ) (d : Fin N → Y) (i : Fin N) (y : Y) :
    gateDataFidelity N d i y = (N : ℝ)⁻¹ * ‖y - d i‖ ^ 2 := rfl

/-- Evaluation formula for `gateDataFidelity`. -/
@[simp, grind =]
theorem gateDataFidelity_apply (N : ℕ) (d : Fin N → Y) (i : Fin N) (y : Y) :
    gateDataFidelity N d i y = (N : ℝ)⁻¹ * ‖y - d i‖ ^ 2 := rfl

/-- Extended-real lift of `gateDataFidelity`. -/
@[expose] noncomputable def gateDataFidelityEReal (N : ℕ) (d : Fin N → Y) (i : Fin N) (y : Y) :
    EReal :=
  (gateDataFidelity N d i y : EReal)

/-- Definitional formula for `gateDataFidelityEReal`. -/
theorem gateDataFidelityEReal_def (N : ℕ) (d : Fin N → Y) (i : Fin N) (y : Y) :
    gateDataFidelityEReal N d i y = (((N : ℝ)⁻¹ * ‖y - d i‖ ^ 2 : ℝ) : EReal) := rfl

/-- Evaluation formula for `gateDataFidelityEReal`. -/
@[simp, grind =]
theorem gateDataFidelityEReal_apply (N : ℕ) (d : Fin N → Y) (i : Fin N) (y : Y) :
    gateDataFidelityEReal N d i y = (((N : ℝ)⁻¹ * ‖y - d i‖ ^ 2 : ℝ) : EReal) := rfl

end ObjectiveDefs

section ObjectiveFull

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Motion-compensated image reconstruction variational objective
$O(x) = g(x) + \sum_{i=1}^N f_i(A_i x) = \alpha \|x\|^2 + \sum_{i=1}^N N^{-1}\|A_i x - d_i\|^2$. -/
@[expose] noncomputable def mcirObjective (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) (x : X) : ℝ :=
  tikhonovReg α x + ∑ i : Fin N, gateDataFidelity N d i (gateOp A D i x)

/-- Definitional formula for `mcirObjective`. -/
theorem mcirObjective_def (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X))
    (d : Fin N → Y) (x : X) :
    mcirObjective α A D d x =
      tikhonovReg α x + ∑ i : Fin N, gateDataFidelity N d i (gateOp A D i x) := rfl

end ObjectiveFull

section ConjugatesAndStrongConvexity

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Explicit Fenchel conjugate of $f_i(y) = N^{-1}\|y - d_i\|^2$:
$f_i^*(y^*) = \langle y^*, d_i \rangle + \frac{N}{4} \|y^*\|^2$. -/
@[expose] noncomputable def gateDataFidelityConj (N : ℕ) (d : Fin N → Y) (i : Fin N)
    (yStar : Y) : ℝ :=
  ⟪yStar, d i⟫ + ((N : ℝ) / 4) * ‖yStar‖ ^ 2

/-- Definitional formula for `gateDataFidelityConj`. -/
theorem gateDataFidelityConj_def (N : ℕ) (d : Fin N → Y) (i : Fin N) (yStar : Y) :
    gateDataFidelityConj N d i yStar = ⟪yStar, d i⟫ + ((N : ℝ) / 4) * ‖yStar‖ ^ 2 := rfl

/-- Evaluation formula for `gateDataFidelityConj`. -/
@[simp, grind =]
theorem gateDataFidelityConj_apply (N : ℕ) (d : Fin N → Y) (i : Fin N) (yStar : Y) :
    gateDataFidelityConj N d i yStar = ⟪yStar, d i⟫ + ((N : ℝ) / 4) * ‖yStar‖ ^ 2 := rfl

/-- Extended-real lift of `gateDataFidelityConj`. -/
@[expose] noncomputable def gateDataFidelityConjEReal (N : ℕ) (d : Fin N → Y) (i : Fin N)
    (yStar : Y) : EReal :=
  (gateDataFidelityConj N d i yStar : EReal)

/-- Definitional formula for `gateDataFidelityConjEReal`. -/
theorem gateDataFidelityConjEReal_def (N : ℕ) (d : Fin N → Y) (i : Fin N) (yStar : Y) :
    gateDataFidelityConjEReal N d i yStar =
      ((⟪yStar, d i⟫ + ((N : ℝ) / 4) * ‖yStar‖ ^ 2 : ℝ) : EReal) := rfl

/-- Evaluation formula for `gateDataFidelityConjEReal`. -/
@[simp, grind =]
theorem gateDataFidelityConjEReal_apply (N : ℕ) (d : Fin N → Y) (i : Fin N) (yStar : Y) :
    gateDataFidelityConjEReal N d i yStar =
      ((⟪yStar, d i⟫ + ((N : ℝ) / 4) * ‖yStar‖ ^ 2 : ℝ) : EReal) := rfl

/-- Exact Legendre–Fenchel conjugate identity for $N > 0$:
`TauCeti.fenchelConjugate (innerₗ Y) (gateDataFidelityEReal N d i) yStar =
gateDataFidelityConjEReal N d i yStar`. -/
theorem fenchelConjugate_gateDataFidelityEReal {N : ℕ} (hN : 0 < N) (d : Fin N → Y) (i : Fin N)
    (yStar : Y) :
    TauCeti.fenchelConjugate (innerₗ Y) (gateDataFidelityEReal N d i) yStar =
      gateDataFidelityConjEReal N d i yStar := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNe : (N : ℝ) ≠ 0 := hNpos.ne'
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (B := innerₗ Y) fun y ↦ ?_
    rw [innerₗ_apply_apply, gateDataFidelityEReal_apply, gateDataFidelityConjEReal_apply,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    set u : Y := y - d i
    have hy : y = d i + u := by simp [u]
    rw [hy, inner_add_left]
    have hquad : 0 ≤ (N : ℝ)⁻¹ * ‖u - ((N : ℝ) / 2) • yStar‖ ^ 2 := by positivity
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs] at hquad
    have hlin : ⟪d i, yStar⟫ + ⟪u, yStar⟫ - (N : ℝ)⁻¹ * ‖u‖ ^ 2 =
        ⟪yStar, d i⟫ + ((N : ℝ) / 4) * ‖yStar‖ ^ 2 -
          ((N : ℝ)⁻¹ * ‖u‖ ^ 2 - 2 * ((N : ℝ)⁻¹ * ((N : ℝ) / 2)) * ⟪u, yStar⟫ +
            (N : ℝ)⁻¹ * (((N : ℝ) / 2) ^ 2 * ‖yStar‖ ^ 2)) := by
      rw [real_inner_comm (d i) yStar]
      field_simp [hNe]
      ring
    linarith [show (N : ℝ)⁻¹ * (‖u‖ ^ 2 - 2 * (((N : ℝ) / 2) * ⟪u, yStar⟫) +
        ((N : ℝ) / 2) ^ 2 * ‖yStar‖ ^ 2) =
      (N : ℝ)⁻¹ * ‖u‖ ^ 2 - 2 * ((N : ℝ)⁻¹ * ((N : ℝ) / 2)) * ⟪u, yStar⟫ +
        (N : ℝ)⁻¹ * (((N : ℝ) / 2) ^ 2 * ‖yStar‖ ^ 2) by ring]
  · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ Y) (gateDataFidelityEReal N d i)
      (d i + ((N : ℝ) / 2) • yStar) yStar
    rw [innerₗ_apply_apply, gateDataFidelityEReal_apply, ← EReal.coe_sub] at hsub
    have hval : ⟪d i + ((N : ℝ) / 2) • yStar, yStar⟫ -
        (N : ℝ)⁻¹ * ‖d i + ((N : ℝ) / 2) • yStar - d i‖ ^ 2 =
        gateDataFidelityConj N d i yStar := by
      rw [add_sub_cancel_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, gateDataFidelityConj_apply,
        real_inner_comm (d i) yStar]
      field_simp [hNe]
      ring
    rwa [hval] at hsub

/-- $g(x) = \alpha \|x\|^2$ is $(2\alpha)$-strongly convex on `univ` for $0 \le \alpha$. -/
theorem strongConvexOn_tikhonovReg {α : ℝ} (hα : 0 ≤ α) :
    StrongConvexOn (univ : Set X) (2 * α) (tikhonovReg α) := by
  have _ := hα
  rw [strongConvexOn_iff_convex]
  have hfun : (fun x : X ↦ tikhonovReg α x - 2 * α / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
    ext x; simp only [tikhonovReg_apply]; ring
  rw [hfun]
  exact convexOn_const 0 convex_univ

/-- $f_i^*(y^*) = \langle y^*, d_i \rangle + \frac{N}{4} \|y^*\|^2$ is $(N/2)$-strongly convex on
`univ`. -/
theorem strongConvexOn_gateDataFidelityConj (N : ℕ) (d : Fin N → Y) (i : Fin N) :
    StrongConvexOn (univ : Set Y) ((N : ℝ) / 2) (gateDataFidelityConj N d i) := by
  rw [strongConvexOn_iff_convex]
  have hfun : (fun yStar : Y ↦ gateDataFidelityConj N d i yStar - (N : ℝ) / 2 / 2 * ‖yStar‖ ^ 2) =
      fun yStar ↦ ⟪yStar, d i⟫ := by
    ext yStar; simp only [gateDataFidelityConj_apply]; ring
  rw [hfun]
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [inner_add_left, real_inner_smul_left]
  ring_nf
  exact le_rfl

/-- Product of strong convexity moduli of $g$ and $f_i^*$:
$\mu_g \cdot \mu_{f_i^*} = (2\alpha) \cdot (N/2) = \alpha N$. -/
theorem strongConvex_modulus_prod (α : ℝ) (N : ℕ) :
    (2 * α) * ((N : ℝ) / 2) = α * (N : ℝ) := by
  ring

/-! ### 3. Closed-Form Proximal Operators & Primal–Dual Saddle Points -/

omit [InnerProductSpace ℝ X] in
private lemma tikhonovRegEReal_proper (α : ℝ) :
    TauCeti.IsProper (tikhonovRegEReal α : X → EReal) :=
  TauCeti.isProper_coe (tikhonovReg α)

private lemma tikhonovRegEReal_convex {α : ℝ} (hα : 0 ≤ α) :
    Convex ℝ {p : X × ℝ | tikhonovRegEReal α p.1 ≤ (p.2 : EReal)} := by
  have hconv : ConvexOn ℝ univ (tikhonovReg α) :=
    strongConvexOn_zero.mp ((strongConvexOn_tikhonovReg (X := X) hα).mono (by linarith))
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hp hq ⊢
  have hp' : tikhonovReg α p.1 ≤ p.2 := EReal.coe_le_coe_iff.mp hp
  have hq' : tikhonovReg α q.1 ≤ q.2 := EReal.coe_le_coe_iff.mp hq
  refine EReal.coe_le_coe_iff.mpr ?_
  calc tikhonovReg α (a • p.1 + b • q.1)
      ≤ a * tikhonovReg α p.1 + b * tikhonovReg α q.1 := hconv.2 trivial trivial ha hb hab
    _ ≤ a * p.2 + b * q.2 := by nlinarith

omit [InnerProductSpace ℝ X] in
private lemma tikhonovRegEReal_lsc (α : ℝ) :
    LowerSemicontinuous (tikhonovRegEReal α : X → EReal) :=
  (continuous_coe_real_ereal.comp
    (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous

private lemma gateDataFidelityConjEReal_proper (N : ℕ) (d : Fin N → Y) (i : Fin N) :
    TauCeti.IsProper (gateDataFidelityConjEReal N d i : Y → EReal) :=
  TauCeti.isProper_coe (gateDataFidelityConj N d i)

private lemma gateDataFidelityConjEReal_convex (N : ℕ) (d : Fin N → Y) (i : Fin N) :
    Convex ℝ {p : Y × ℝ | gateDataFidelityConjEReal N d i p.1 ≤ (p.2 : EReal)} := by
  have hconv : ConvexOn ℝ univ (gateDataFidelityConj N d i) :=
    strongConvexOn_zero.mp ((strongConvexOn_gateDataFidelityConj N d i).mono (by positivity))
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hp hq ⊢
  have hp' : gateDataFidelityConj N d i p.1 ≤ p.2 := EReal.coe_le_coe_iff.mp hp
  have hq' : gateDataFidelityConj N d i q.1 ≤ q.2 := EReal.coe_le_coe_iff.mp hq
  refine EReal.coe_le_coe_iff.mpr ?_
  calc gateDataFidelityConj N d i (a • p.1 + b • q.1)
      ≤ a * gateDataFidelityConj N d i p.1 + b * gateDataFidelityConj N d i q.1 :=
        hconv.2 trivial trivial ha hb hab
    _ ≤ a * p.2 + b * q.2 := by nlinarith

private lemma gateDataFidelityConjEReal_lsc (N : ℕ) (d : Fin N → Y) (i : Fin N) :
    LowerSemicontinuous (gateDataFidelityConjEReal N d i : Y → EReal) := by
  have hcont : Continuous (gateDataFidelityConj N d i) :=
    (continuous_id.inner continuous_const).add (continuous_const.mul (continuous_norm.pow 2))
  exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous

/-- Explicit subdifferential characterization for $g(x) = \alpha\|x\|^2$:
$v \in \partial g(x) \iff v = (2\alpha) \cdot x$ when $0 \le \alpha$. -/
theorem mem_subdifferential_tikhonovRegEReal_iff {α : ℝ} (hα : 0 ≤ α) (x v : X) :
    v ∈ TauCeti.subdifferential (innerₗ X) (tikhonovRegEReal α) x ↔ v = (2 * α) • x := by
  rw [TauCeti.mem_subdifferential_iff]
  simp only [tikhonovRegEReal_apply, innerₗ_apply_apply]
  constructor
  · rintro ⟨_, _, h⟩
    set w : X := v - (2 * α) • x
    set t : ℝ := (2 * α + 1)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr (by linarith)
    have hv : v = w + (2 * α) • x := (sub_add_cancel v ((2 * α) • x)).symm
    have h1 := h (x + t • w)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    rw [hv, add_sub_cancel_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
    have hn1 : α * ‖x + t • w‖ ^ 2 =
        α * ‖x‖ ^ 2 + 2 * α * t * ⟪w, x⟫ + α * t ^ 2 * ‖w‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, real_inner_comm x w]; ring
    rw [hn1] at h1
    have hsum : t * (1 - α * t) * ‖w‖ ^ 2 ≤ 0 := by linarith
    have hcoeff : 0 < t * (1 - α * t) := by
      have hαt : α * t < 1 := by
        have hmul : α * t = α / (2 * α + 1) := div_eq_mul_inv α (2 * α + 1)
        rw [hmul, div_lt_one (by linarith)]
        linarith
      positivity
    have hw_norm : ‖w‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw_norm))
  · rintro rfl
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, inner_sub_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hsq : 0 ≤ α * ‖z - x‖ ^ 2 := by positivity
    rw [norm_sub_sq_real] at hsq
    linarith

/-- Explicit subdifferential characterization for $f_i^*(y^*) = \langle y^*, d_i \rangle +
\frac{N}{4}\|y^*\|^2$: $u \in \partial f_i^*(y^*) \iff u = d_i + \frac{N}{2} y^*$. -/
theorem mem_subdifferential_gateDataFidelityConjEReal_iff (N : ℕ) (d : Fin N → Y) (i : Fin N)
    (yStar u : Y) :
    u ∈ TauCeti.subdifferential (innerₗ Y) (gateDataFidelityConjEReal N d i) yStar ↔
      u = d i + ((N : ℝ) / 2) • yStar := by
  rw [TauCeti.mem_subdifferential_iff]
  simp only [gateDataFidelityConjEReal_apply, innerₗ_apply_apply]
  constructor
  · rintro ⟨_, _, h⟩
    set w : Y := u - (d i + ((N : ℝ) / 2) • yStar)
    set t : ℝ := ((N : ℝ) + 1)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr (by positivity)
    have hu : u = w + d i + ((N : ℝ) / 2) • yStar := by
      rw [add_assoc, sub_add_cancel]
    have h1 := h (yStar + t • w)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    rw [hu, add_sub_cancel_left, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (d i) yStar, real_inner_comm (d i) w] at h1
    have hn1 : ((N : ℝ) / 4) * ‖yStar + t • w‖ ^ 2 =
        ((N : ℝ) / 4) * ‖yStar‖ ^ 2 + ((N : ℝ) / 2) * t * ⟪w, yStar⟫ +
          ((N : ℝ) / 4) * t ^ 2 * ‖w‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, real_inner_comm yStar w]; ring
    rw [hn1] at h1
    have hsum : t * (1 - ((N : ℝ) / 4) * t) * ‖w‖ ^ 2 ≤ 0 := by linarith
    have hcoeff : 0 < t * (1 - ((N : ℝ) / 4) * t) := by
      have hNt : ((N : ℝ) / 4) * t < 1 := by
        have hmul : ((N : ℝ) / 4) * t = ((N : ℝ) / 4) / ((N : ℝ) + 1) :=
          div_eq_mul_inv ((N : ℝ) / 4) ((N : ℝ) + 1)
        rw [hmul, div_lt_one (by positivity)]
        linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
      positivity
    have hw_norm : ‖w‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw_norm))
  · rintro rfl
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, inner_sub_left, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hsq : 0 ≤ ((N : ℝ) / 4) * ‖z - yStar‖ ^ 2 := by positivity
    rw [norm_sub_sq_real] at hsq
    linarith

/-- Closed-form proximal operator of $\tau g$ for $g(x) = \alpha\|x\|^2$ ($\alpha \ge 0, \tau > 0$):
$\mathrm{prox}_{\tau g}(x) = (1 + 2\tau\alpha)^{-1} x$. -/
theorem proximalMap_tikhonovRegEReal [CompleteSpace X] {α : ℝ} (hα : 0 ≤ α) {τ : ℝ≥0} (hτ : 0 < τ)
    (x : X) :
    TauCeti.proximalMap (tikhonovRegEReal α) τ x =
      (1 + 2 * (τ : ℝ) * α)⁻¹ • x := by
  have hden : 0 < 1 + 2 * (τ : ℝ) * α := by positivity
  have hne : 1 + 2 * (τ : ℝ) * α ≠ 0 := hden.ne'
  have hτ_ne : (τ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hτ).ne'
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (tikhonovRegEReal_proper α)
    (tikhonovRegEReal_convex hα) (tikhonovRegEReal_lsc α) hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (tikhonovRegEReal_proper α)
      (tikhonovRegEReal_convex hα) hτ,
    mem_subdifferential_tikhonovRegEReal_iff hα]
  refine ext_inner_right ℝ fun w ↦ ?_
  simp only [inner_sub_left, real_inner_smul_left]
  field_simp [hne, hτ_ne]
  ring

/-- Closed-form proximal operator of $\sigma f_i^*$ ($\sigma > 0$):
$\mathrm{prox}_{\sigma f_i^*}(y) = (1 + \sigma N / 2)^{-1} (y - \sigma d_i)$. -/
theorem proximalMap_gateDataFidelityConjEReal [CompleteSpace Y] (N : ℕ) (d : Fin N → Y)
    (i : Fin N) {σ : ℝ≥0} (hσ : 0 < σ) (y : Y) :
    TauCeti.proximalMap (gateDataFidelityConjEReal N d i) σ y =
      (1 + (σ : ℝ) * (N : ℝ) / 2)⁻¹ • (y - (σ : ℝ) • d i) := by
  have hden : 0 < 1 + (σ : ℝ) * (N : ℝ) / 2 := by positivity
  have hne : 1 + (σ : ℝ) * (N : ℝ) / 2 ≠ 0 := hden.ne'
  have hσ_ne : (σ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hσ).ne'
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (gateDataFidelityConjEReal_proper N d i)
    (gateDataFidelityConjEReal_convex N d i) (gateDataFidelityConjEReal_lsc N d i) hσ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
      (gateDataFidelityConjEReal_proper N d i) (gateDataFidelityConjEReal_convex N d i) hσ,
    mem_subdifferential_gateDataFidelityConjEReal_iff]
  refine ext_inner_right ℝ fun w ↦ ?_
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
  field_simp [hne, hσ_ne]
  ring

end ConjugatesAndStrongConvexity

section SaddlePoint

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Primal–dual saddle point $(x^*, y^*) \in X \times \mathrm{PiLp}\,2\,(\mathrm{Fin}\,N \to Y)$
for the motion-compensated variational problem (`summary.tex:378, 396`):
$-\sum_{i=1}^N A_i^* y_i^* \in \partial g(x^*)$ and $A_i x^* \in \partial f_i^*(y_i^*)$
for every gate $i \in \mathrm{Fin}\,N$. -/
def IsMCIRSaddlePoint (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X))
    (d : Fin N → Y) (xStar : X) (yStar : PiLp 2 (fun _ : Fin N ↦ Y)) : Prop :=
  -(∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (yStar.ofLp i)) ∈
    TauCeti.subdifferential (innerₗ X) (tikhonovRegEReal α) xStar ∧
  ∀ i : Fin N, gateOp A D i xStar ∈
    TauCeti.subdifferential (innerₗ Y) (gateDataFidelityConjEReal N d i) (yStar.ofLp i)

/-- Definitional formula for `IsMCIRSaddlePoint`. -/
theorem isMCIRSaddlePoint_def (α : ℝ) {N : ℕ} (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X))
    (d : Fin N → Y) (xStar : X) (yStar : PiLp 2 (fun _ : Fin N ↦ Y)) :
    IsMCIRSaddlePoint α A D d xStar yStar ↔
      -(∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (yStar.ofLp i)) ∈
        TauCeti.subdifferential (innerₗ X) (tikhonovRegEReal α) xStar ∧
      ∀ i : Fin N, gateOp A D i xStar ∈
        TauCeti.subdifferential (innerₗ Y) (gateDataFidelityConjEReal N d i) (yStar.ofLp i) :=
  Iff.rfl

/-- Algebraic KKT characterization of `IsMCIRSaddlePoint` for $0 \le \alpha$. -/
@[simp, grind =]
theorem isMCIRSaddlePoint_iff {α : ℝ} (hα : 0 ≤ α) {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) (xStar : X)
    (yStar : PiLp 2 (fun _ : Fin N ↦ Y)) :
    IsMCIRSaddlePoint α A D d xStar yStar ↔
      ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (yStar.ofLp i) + (2 * α) • xStar = 0 ∧
      ∀ i : Fin N, gateOp A D i xStar = d i + ((N : ℝ) / 2) • yStar.ofLp i := by
  rw [isMCIRSaddlePoint_def, mem_subdifferential_tikhonovRegEReal_iff hα]
  simp only [mem_subdifferential_gateDataFidelityConjEReal_iff, neg_eq_iff_add_eq_zero]

/-- Uniqueness of the primal–dual saddle point when $\alpha > 0$ and $N > 0$. -/
theorem IsMCIRSaddlePoint.eq_of_isMCIRSaddlePoint {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 0 < N)
    {A : X →L[ℝ] Y} {D : Fin N → (X →L[ℝ] X)} {d : Fin N → Y}
    {x₁ x₂ : X} {y₁ y₂ : PiLp 2 (fun _ : Fin N ↦ Y)}
    (h₁ : IsMCIRSaddlePoint α A D d x₁ y₁) (h₂ : IsMCIRSaddlePoint α A D d x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  rw [isMCIRSaddlePoint_iff hα.le] at h₁ h₂
  have hsum_adj :
      ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (y₁.ofLp i - y₂.ofLp i) +
        (2 * α) • (x₁ - x₂) = 0 := by
    have hdiff := congrArg₂ (· - ·) h₁.1 h₂.1
    rw [sub_zero] at hdiff
    calc ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (y₁.ofLp i - y₂.ofLp i) +
          (2 * α) • (x₁ - x₂)
        = (∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (y₁.ofLp i) + (2 * α) • x₁) -
            (∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (y₂.ofLp i) +
              (2 * α) • x₂) := by
          simp only [map_sub, smul_sub, Finset.sum_sub_distrib]
          abel
      _ = 0 := hdiff
  have hy_eq : ∀ i : Fin N, gateOp A D i (x₁ - x₂) = ((N : ℝ) / 2) • (y₁.ofLp i - y₂.ofLp i) := by
    intro i
    have hdiff := congrArg₂ (· - ·) (h₁.2 i) (h₂.2 i)
    rw [← map_sub, add_sub_add_left_eq_sub, ← smul_sub] at hdiff
    exact hdiff
  have hinner_zero :
      ⟪∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (y₁.ofLp i - y₂.ofLp i) +
        (2 * α) • (x₁ - x₂), x₁ - x₂⟫ = 0 := by
    rw [hsum_adj, inner_zero_left]
  rw [inner_add_left, sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq] at hinner_zero
  have hsum_inner :
      ∑ i : Fin N, ⟪ContinuousLinearMap.adjoint (gateOp A D i) (y₁.ofLp i - y₂.ofLp i), x₁ - x₂⟫ =
        ((N : ℝ) / 2) * ∑ i : Fin N, ‖y₁.ofLp i - y₂.ofLp i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, hy_eq i, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  rw [hsum_inner] at hinner_zero
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hx_norm : ‖x₁ - x₂‖ ^ 2 = 0 := by
    have hsum_nn : 0 ≤ ∑ i : Fin N, ‖y₁.ofLp i - y₂.ofLp i‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [sq_nonneg ‖x₁ - x₂‖]
  have hx : x₁ = x₂ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx_norm))
  refine ⟨hx, ?_⟩
  ext i
  have hscaled : ((N : ℝ) / 2) • (y₁.ofLp i - y₂.ofLp i) = 0 := by
    rw [← hy_eq i, hx, sub_self, map_zero]
  have hhalf_ne : ((N : ℝ) / 2) ≠ 0 := by positivity
  exact sub_eq_zero.mp ((smul_eq_zero.mp hscaled).resolve_left hhalf_ne)

/-- Existence and uniqueness of the primal–dual saddle point $(x^*, y^*)$ for $\alpha > 0$
and $N > 0$ via Lax–Milgram on the coercive normal-equation bilinear form
$B(u, v) = \alpha \langle u, v \rangle + N^{-1} \sum_{i=1}^N \langle A_i u, A_i v \rangle$. -/
theorem existsUnique_isMCIRSaddlePoint {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y) :
    ∃! p : X × PiLp 2 (fun _ : Fin N ↦ Y), IsMCIRSaddlePoint α A D d p.1 p.2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hNpos.ne'
  let B : X →L[ℝ] X →L[ℝ] ℝ :=
    α • innerSL ℝ + (N : ℝ)⁻¹ • ∑ i : Fin N, (innerSL ℝ).bilinearComp (gateOp A D i) (gateOp A D i)
  have hB_apply : ∀ u v : X,
      B u v = α * ⟪u, v⟫ + (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪gateOp A D i u, gateOp A D i v⟫ := by
    intro u v
    simp only [B, add_apply, smul_apply, sum_apply,
      ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, smul_eq_mul]
    rw [innerSL_apply_apply]
  have hB_coercive : IsCoercive B := by
    refine ⟨α, hα, fun u ↦ ?_⟩
    rw [hB_apply, real_inner_self_eq_norm_sq]
    have hsum_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪gateOp A D i u, gateOp A D i u⟫ := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
      rw [real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    nlinarith [sq_nonneg ‖u‖]
  let f₀ : X := (N : ℝ)⁻¹ • ∑ i : Fin N, ContinuousLinearMap.adjoint (gateOp A D i) (d i)
  let xStar : X := hB_coercive.solutionOfInner f₀
  let yStar : PiLp 2 (fun _ : Fin N ↦ Y) :=
    WithLp.toLp 2 fun i ↦ ((2 : ℝ) / (N : ℝ)) • (gateOp A D i xStar - d i)
  have hs_ex : IsMCIRSaddlePoint α A D d xStar yStar := by
    rw [isMCIRSaddlePoint_iff hα.le]
    refine ⟨?_, ?_⟩
    · refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_zero_left, inner_add_left, sum_inner, real_inner_smul_left]
      have hsol : B xStar v = ⟪f₀, v⟫ := hB_coercive.apply_solutionOfInner_eq_inner f₀ v
      have hinner_f₀ : ⟪f₀, v⟫ =
          (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪gateOp A D i v, d i⟫ := by
        dsimp only [f₀]
        rw [real_inner_smul_left, sum_inner]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
      have hsum_y :
          ∑ i : Fin N, ⟪ContinuousLinearMap.adjoint (gateOp A D i) (yStar.ofLp i), v⟫ =
            ((2 : ℝ) / (N : ℝ)) *
              (∑ i : Fin N, ⟪gateOp A D i xStar, gateOp A D i v⟫ -
                ∑ i : Fin N, ⟪gateOp A D i v, d i⟫) := by
        dsimp only [yStar]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left, inner_sub_left,
          real_inner_comm (gateOp A D i v) (gateOp A D i xStar),
          real_inner_comm (d i) (gateOp A D i v)]
      rw [hsum_y]
      have hscale :
          ((2 : ℝ) / (N : ℝ)) *
            (∑ i : Fin N, ⟪gateOp A D i xStar, gateOp A D i v⟫ -
              ∑ i : Fin N, ⟪gateOp A D i v, d i⟫) +
          (2 * α) * ⟪xStar, v⟫ = 2 * (B xStar v - ⟪f₀, v⟫) := by
        rw [hB_apply, hinner_f₀]
        field_simp [hN_ne]
        ring
      rw [hscale, hsol, sub_self, mul_zero]
    · intro i
      dsimp only [yStar]
      rw [smul_smul]
      have hmul : ((N : ℝ) / 2) * ((2 : ℝ) / (N : ℝ)) = 1 := by field_simp [hN_ne]
      rw [hmul, one_smul, add_sub_cancel]
  refine ⟨⟨xStar, yStar⟩, hs_ex, ?_⟩
  rintro ⟨x', y'⟩ h'
  have heq := h'.eq_of_isMCIRSaddlePoint hα hN hs_ex
  exact Prod.ext heq.1 heq.2

end SaddlePoint

end Papers.arxiv_2410_10503
