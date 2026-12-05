module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yexin Li, Ping Jiang, Haochen Li, "A novel
   directly energy-preserving method for charged particle dynamics", arXiv:2403.17322 (v1),
   https://arxiv.org/abs/2403.17322, DOI: https://doi.org/10.1016/j.cam.2024.115869. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17322.BenchmarkFields
public import Papers.arxiv_2403_17322.CIDGScheme

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Source Discrepancy Counterexamples and Repaired Formulations

Self-contained counterexamples on canonical phase-space and Euclidean vector-field carriers,
paired with repaired formulations, for the three mathematical statement discrepancies in
`arXiv:2403.17322v1` (`DG-20240228.tex`).

## Main declarations

- **Remark 3.2 half-step ordering**: `bilinearPotential`, `contDiff_bilinearPotential`,
  `differentiable_bilinearPotential`, `grad_bilinearPotential`,
  `coordIncDiscreteGrad_bilinearPotential`, `isRemark32RepairedStep_bilinearPotential_iff`,
  `cidgCStep_bilinearPotential_iff`, `existsUnique_cidgCStep_bilinearPotential`,
  `isRemark32LiteralStep_bilinearPotential_iff`,
  `existsUnique_isRemark32LiteralStep_bilinearPotential`, `remark32_literal_not_equiv_cidgCStep`.
- **Subsection 4.1 vector potential**: `contDiffOn_staticVecPotential`,
  `staticVecPotentialLiteral_eq_smul`, `contDiffOn_staticVecPotentialLiteral`,
  `curl3D_staticVecPotentialLiteral`, `curl3D_staticVecPotentialLiteral_eq_staticMagField_iff`,
  `staticMagField_initPos`, `curl3D_staticVecPotentialLiteral_initPos`,
  `curl3D_staticVecPotentialLiteral_ne_staticMagField`.
- **Subsection 4.3 tokamak vector potential**: `tokamakVecPotentialLiteral_eq_add`,
  `contDiffOn_tokamakVecPotential`, `contDiffOn_tokamakVecPotentialLiteral`,
  `curl3D_tokamakVecPotentialLiteral`, `curl3D_tokamakVecPotentialLiteral_sub_tokamakMagField`,
  `curl3D_tokamakVecPotentialLiteral_ne_tokamakMagField`,
  `curl3D_tokamakVecPotentialLiteral_initPos`, `tokamakMagField_initPos`,
  `curl3D_tokamakVecPotentialLiteral_initPos_ne`.

## Source correspondence

From `arXiv:2403.17322v1`, `DG-20240228.tex`:
- Remark 3.2 (`\label{remark:2}`, L324–350): `bilinearPotential`, `cidgCStep_bilinearPotential_iff`,
  `isRemark32LiteralStep_bilinearPotential_iff`, `remark32_literal_not_equiv_cidgCStep`.
- Subsection 4.1 (`\label{sec:5s1}`, `\eqref{eq:5s1}`, L376–379):
  `contDiffOn_staticVecPotentialLiteral`, `curl3D_staticVecPotentialLiteral`,
  `curl3D_staticVecPotentialLiteral_initPos`, `curl3D_staticVecPotentialLiteral_ne_staticMagField`.
- Subsection 4.3 (`\label{sec:5s3}`, `\eqref{eq:5s4}`, L498–508):
  `contDiffOn_tokamakVecPotentialLiteral`, `curl3D_tokamakVecPotentialLiteral`,
  `curl3D_tokamakVecPotentialLiteral_ne_tokamakMagField`,
  `curl3D_tokamakVecPotentialLiteral_initPos_ne`.

## Formalization Notes

1. Remark 3.2 (L324–350) swaps the discrete-gradient arguments in both half-steps relative to
   `\eqref{eq:4s5}`–`\eqref{eq:4s6}`, realizing $\Phi^*_{h/2} \circ \Phi_{h/2}$ rather than CIDG-C
   ($\Phi_{h/2} \circ \Phi^*_{h/2}$); on `bilinearPotential` with $\mathbf{B} = 0$ and $h = 2$, the
   two schemes have distinct unique global steps from $((0, 0, 0), (1, 2, 0))$.
2. Subsection 4.1 (L379) prints $\mathbf{A} = \frac{R^2}{3} R \mathbf{e}_\xi$, whose curl is
   $\frac{4}{3} R^2 \mathbf{e}_z$ rather than $R \mathbf{e}_z$ (`staticVecPotential` drops the
   extra factor $R$).
3. Subsection 4.3 (`\eqref{eq:5s4}`, L500) prints $+\frac{\ln R}{2}\mathbf{e}_z$, whose curl
   cancels the toroidal components of `\eqref{eq:5s5}` everywhere off the $z$-axis
   (`tokamakVecPotential` uses $-\frac{\ln R}{2}\mathbf{e}_z$).
-/

public section

namespace Papers.arxiv_2403_17322

open PaperLib
open Dynamics NumericalAnalysis
open scoped ContDiff Matrix Topology

/-! ### Discrepancy 1: Remark 3.2 half-step ordering on a smooth non-separable potential -/

section Remark32Discrepancy

/-- Smooth non-separable polynomial scalar potential $U(x_0, x_1, x_2) = x_0 x_1$ on
`Fin 3 → ℝ`. -/
def bilinearPotential (x : Fin 3 → ℝ) : ℝ := x 0 * x 1
theorem bilinearPotential_def (x : Fin 3 → ℝ) : bilinearPotential x = x 0 * x 1 := by rfl
@[simp, grind =] theorem bilinearPotential_apply (x : Fin 3 → ℝ) :
    bilinearPotential x = x 0 * x 1 := by rfl

/-- `bilinearPotential` is $C^\infty$ on all of `Fin 3 → ℝ`. -/
theorem contDiff_bilinearPotential : ContDiff ℝ ⊤ bilinearPotential :=
  (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1)

/-- `bilinearPotential` is differentiable on all of `Fin 3 → ℝ`. -/
theorem differentiable_bilinearPotential : Differentiable ℝ bilinearPotential :=
  contDiff_bilinearPotential.differentiable (by simp)

/-- Exact Euclidean gradient $\nabla U(\mathbf{x}) = (x_1, x_0, 0)^\top$ of
`bilinearPotential`. -/
theorem grad_bilinearPotential (x : Fin 3 → ℝ) :
    grad bilinearPotential x = ![x 1, x 0, 0] := by
  have hc (j : Fin 3) : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y j) x :=
    differentiableAt_apply (𝕜 := ℝ) j x
  funext i; rw [grad_apply, funext bilinearPotential_def, partialDeriv_mul i (hc 0) (hc 1)]
  match i with
  | 0 =>
    rw [partialDeriv_coord_self, partialDeriv_coord_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    dsimp; ring
  | 1 =>
    rw [partialDeriv_coord_of_ne (by decide : (1 : Fin 3) ≠ 0), partialDeriv_coord_self]
    dsimp; ring
  | 2 =>
    rw [partialDeriv_coord_of_ne (by decide : (2 : Fin 3) ≠ 0),
      partialDeriv_coord_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    dsimp; ring

/-- Unconditional coordinate increment discrete gradient of `bilinearPotential`: for all
$\mathbf{a}, \mathbf{b} \in \mathbb{R}^3$,
$\bar{\nabla} U(\mathbf{a}, \mathbf{b}) = (b_1, a_0, 0)^\top$, which depends asymmetrically on
$(\mathbf{a}, \mathbf{b})$ whenever $a_0 \neq b_0$ or $a_1 \neq b_1$. -/
theorem coordIncDiscreteGrad_bilinearPotential (a b : Fin 3 → ℝ) :
    coordIncDiscreteGrad bilinearPotential a b = ![b 1, a 0, 0] := by
  funext i; by_cases hab : a i = b i
  · rw [coordIncDiscreteGrad_apply_of_eq _ hab, ← grad_apply, grad_bilinearPotential]
    match i with
    | 0 => simp [coordIncPrefix_apply]
    | 1 => simp [coordIncPrefix_apply]
    | 2 => simp [coordIncPrefix_apply]
  · rw [coordIncDiscreteGrad_apply_of_ne _ hab]
    have hne : a i - b i ≠ 0 := sub_ne_zero.mpr hab
    match i with
    | 0 =>
      dsimp [bilinearPotential, coordIncPrefixSucc_apply, coordIncPrefix_apply]
      rw [show a 0 * b 1 - b 0 * b 1 = (a 0 - b 0) * b 1 by ring, mul_div_cancel_left₀ _ hne]
    | 1 =>
      dsimp [bilinearPotential, coordIncPrefixSucc_apply, coordIncPrefix_apply]
      rw [show a 0 * a 1 - a 0 * b 1 = a 0 * (a 1 - b 1) by ring, mul_div_cancel_right₀ _ hne]
    | 2 => dsimp [bilinearPotential, coordIncPrefixSucc_apply, coordIncPrefix_apply]; ring

private lemma lorentzMagMatrix_zero_mulVec (x u : Fin 3 → ℝ) :
    (lorentzMagMatrix (0 : (Fin 3 → ℝ) → Fin 3 → ℝ) x).mulVec u = 0 := by
  rw [lorentzMagMatrix_mulVec]; funext i; match i with | 0 => simp | 1 => simp | 2 => simp

/-- Unique global solution of `IsRemark32RepairedStep` for `B = 0`, `U = bilinearPotential`,
`h = 2` ($\tau = 1$) from $(\mathbf{x}_0, \mathbf{v}_0) = ((0, 0, 0), (1, 2, 0))$:
$(\mathbf{x}_1, \mathbf{v}_1) = ((-2, 5, 0), (-3, 4, 0))$. -/
theorem isRemark32RepairedStep_bilinearPotential_iff (x₁ v₁ : Fin 3 → ℝ) :
    IsRemark32RepairedStep 0 bilinearPotential 2 ![0, 0, 0] ![1, 2, 0] x₁ v₁ ↔
      x₁ = ![-2, 5, 0] ∧ v₁ = ![-3, 4, 0] := by
  rw [isRemark32RepairedStep_def]
  simp only [lorentzMagMatrix_zero_mulVec, zero_sub, coordIncDiscreteGrad_bilinearPotential]
  constructor
  · rintro ⟨x, v, hx1, hv1, hx2, hv2⟩
    have hx10 := congrFun hx1 0; have hx11 := congrFun hx1 1; have hx12 := congrFun hx1 2
    have hv10 := congrFun hv1 0; have hv11 := congrFun hv1 1; have hv12 := congrFun hv1 2
    have hx20 := congrFun hx2 0; have hx21 := congrFun hx2 1; have hx22 := congrFun hx2 2
    have hv20 := congrFun hv2 0; have hv21 := congrFun hv2 1; have hv22 := congrFun hv2 2
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at hx10 hx11 hx12 hv10 hv11 hv12 hx20 hx21 hx22 hv20 hv21 hv22
    constructor
    · funext i; match i with | 0 => dsimp; linarith | 1 => dsimp; linarith | 2 => dsimp; linarith
    · funext i; match i with | 0 => dsimp; linarith | 1 => dsimp; linarith | 2 => dsimp; linarith
  · rintro ⟨rfl, rfl⟩; refine ⟨![0, 2, 0], ![-1, 2, 0], ?_, ?_, ?_, ?_⟩
    · funext i; match i with | 0 => norm_num | 1 => norm_num | 2 => norm_num
    · funext i; match i with | 0 => norm_num | 1 => norm_num | 2 => norm_num
    · funext i; match i with | 0 => norm_num | 1 => norm_num | 2 => norm_num
    · funext i; match i with | 0 => norm_num | 1 => norm_num | 2 => norm_num

/-- Unique global solvability of `cidgCStep 0 bilinearPotential 2` from
`phaseEquiv (![0, 0, 0], ![1, 2, 0])` on all of `Fin 6 → ℝ`: the unique step is
`phaseEquiv (![-2, 5, 0], ![-3, 4, 0])`. -/
theorem cidgCStep_bilinearPotential_iff (z' : Fin 6 → ℝ) :
    cidgCStep 0 bilinearPotential 2 (phaseEquiv (![0, 0, 0], ![1, 2, 0])) z' ↔
      z' = phaseEquiv (![-2, 5, 0], ![-3, 4, 0]) := by
  obtain ⟨⟨x₁, v₁⟩, rfl⟩ := phaseEquiv.surjective z'
  rw [cidgCStep_phaseEquiv_iff_repaired differentiable_bilinearPotential,
    isRemark32RepairedStep_bilinearPotential_iff, phaseEquiv.injective.eq_iff, Prod.mk.injEq]

/-- Existence and uniqueness of the global `cidgCStep` successor for `B = 0`,
`U = bilinearPotential`, `h = 2` from `phaseEquiv (![0, 0, 0], ![1, 2, 0])`. -/
theorem existsUnique_cidgCStep_bilinearPotential :
    ∃! z' : Fin 6 → ℝ,
      cidgCStep 0 bilinearPotential 2 (phaseEquiv (![0, 0, 0], ![1, 2, 0])) z' :=
  ⟨phaseEquiv (![-2, 5, 0], ![-3, 4, 0]), (cidgCStep_bilinearPotential_iff _).mpr rfl,
    fun z' hz' ↦ (cidgCStep_bilinearPotential_iff z').mp hz'⟩

/-- Unique global solvability of `IsRemark32LiteralStep 0 bilinearPotential 2` from
`(![0, 0, 0], ![1, 2, 0])` on all of `(Fin 3 → ℝ) × (Fin 3 → ℝ)`: the unique literal step is
`x₁ = ![1, 2, 0]` and `v₁ = ![-1, 0, 0]`. -/
theorem isRemark32LiteralStep_bilinearPotential_iff (x₁ v₁ : Fin 3 → ℝ) :
    IsRemark32LiteralStep 0 bilinearPotential 2 ![0, 0, 0] ![1, 2, 0] x₁ v₁ ↔
      x₁ = ![1, 2, 0] ∧ v₁ = ![-1, 0, 0] := by
  rw [isRemark32LiteralStep_def]
  simp only [lorentzMagMatrix_zero_mulVec, zero_sub, coordIncDiscreteGrad_bilinearPotential]
  constructor
  · rintro ⟨x, v, hx1, hv1, hx2, hv2⟩
    have hx10 := congrFun hx1 0; have hx11 := congrFun hx1 1; have hx12 := congrFun hx1 2
    have hv10 := congrFun hv1 0; have hv11 := congrFun hv1 1; have hv12 := congrFun hv1 2
    have hx20 := congrFun hx2 0; have hx21 := congrFun hx2 1; have hx22 := congrFun hx2 2
    have hv20 := congrFun hv2 0; have hv21 := congrFun hv2 1; have hv22 := congrFun hv2 2
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at hx10 hx11 hx12 hv10 hv11 hv12 hx20 hx21 hx22 hv20 hv21 hv22
    constructor
    · funext i; match i with | 0 => dsimp; linarith | 1 => dsimp; linarith | 2 => dsimp; linarith
    · funext i; match i with | 0 => dsimp; linarith | 1 => dsimp; linarith | 2 => dsimp; linarith
  · rintro ⟨rfl, rfl⟩; refine ⟨![1, 3 / 2, 0], ![1, 1, 0], ?_, ?_, ?_, ?_⟩
    · funext i; match i with | 0 => norm_num | 1 => norm_num | 2 => norm_num
    · funext i; match i with | 0 => norm_num | 1 => norm_num | 2 => norm_num
    · funext i; match i with | 0 => norm_num | 1 => norm_num | 2 => norm_num
    · funext i; match i with | 0 => norm_num | 1 => norm_num | 2 => norm_num

/-- Existence and uniqueness of the global `IsRemark32LiteralStep` successor for `B = 0`,
`U = bilinearPotential`, `h = 2` from `(![0, 0, 0], ![1, 2, 0])`. -/
theorem existsUnique_isRemark32LiteralStep_bilinearPotential :
    ∃! p : (Fin 3 → ℝ) × (Fin 3 → ℝ),
      IsRemark32LiteralStep 0 bilinearPotential 2 ![0, 0, 0] ![1, 2, 0] p.1 p.2 := by
  refine ⟨(![1, 2, 0], ![-1, 0, 0]),
    (isRemark32LiteralStep_bilinearPotential_iff _ _).mpr ⟨rfl, rfl⟩, fun ⟨x₁, v₁⟩ hp ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := (isRemark32LiteralStep_bilinearPotential_iff x₁ v₁).mp hp; rfl

/-- Under smooth (`ContDiff ℝ ⊤`) fields `B = 0` and `U = bilinearPotential`, both `cidgCStep`
and `IsRemark32LiteralStep` admit unique global steps at `h = 2` from `(![0, 0, 0], ![1, 2, 0])`,
their unique successors disagree (`![-2, 5, 0] ≠ ![1, 2, 0]`), and `cidgCStep` is therefore not
equivalent to `IsRemark32LiteralStep`, whereas `IsRemark32RepairedStep` coincides with `cidgCStep`
for every magnetic field `B` and differentiable scalar potential `U`. -/
theorem remark32_literal_not_equiv_cidgCStep :
    ContDiff ℝ ⊤ (0 : (Fin 3 → ℝ) → Fin 3 → ℝ) ∧
    ContDiff ℝ ⊤ bilinearPotential ∧
    (∃! z' : Fin 6 → ℝ,
      cidgCStep 0 bilinearPotential 2 (phaseEquiv (![0, 0, 0], ![1, 2, 0])) z') ∧
    (∃! p : (Fin 3 → ℝ) × (Fin 3 → ℝ),
      IsRemark32LiteralStep 0 bilinearPotential 2 ![0, 0, 0] ![1, 2, 0] p.1 p.2) ∧
    (![-2, 5, 0] : Fin 3 → ℝ) ≠ ![1, 2, 0] ∧
    ¬ (cidgCStep 0 bilinearPotential 2 (phaseEquiv (![0, 0, 0], ![1, 2, 0]))
        (phaseEquiv (![-2, 5, 0], ![-3, 4, 0])) ↔
      IsRemark32LiteralStep 0 bilinearPotential 2 ![0, 0, 0] ![1, 2, 0]
        ![-2, 5, 0] ![-3, 4, 0]) ∧
    (∀ (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (U : (Fin 3 → ℝ) → ℝ), Differentiable ℝ U →
      ∀ (h : ℝ) (x₀ v₀ x₁ v₁ : Fin 3 → ℝ),
        cidgCStep B U h (phaseEquiv (x₀, v₀)) (phaseEquiv (x₁, v₁)) ↔
          IsRemark32RepairedStep B U h x₀ v₀ x₁ v₁) := by
  have hne : (![-2, 5, 0] : Fin 3 → ℝ) ≠ ![1, 2, 0] := fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0
  refine ⟨contDiff_const, contDiff_bilinearPotential, existsUnique_cidgCStep_bilinearPotential,
    existsUnique_isRemark32LiteralStep_bilinearPotential, hne, ?_,
    fun _ _ hU h x₀ v₀ x₁ v₁ ↦ cidgCStep_phaseEquiv_iff_repaired hU h x₀ v₀ x₁ v₁⟩
  rw [cidgCStep_bilinearPotential_iff, isRemark32LiteralStep_bilinearPotential_iff]
  exact fun hiff ↦ hne (hiff.mp rfl).1

end Remark32Discrepancy

/-! ### Shared cylindrical regularity and vector-calculus helpers -/

section CylindricalHelpers

private lemma cylRadius_ne_zero_of_mem {x : Fin 3 → ℝ} (hx : x ∈ offZAxis) : cylRadius x ≠ 0 :=
  (cylRadius_pos_of_mem_offZAxis hx).ne'

private lemma contDiffOn_cylBasisR : ContDiffOn ℝ ⊤ cylBasisR offZAxis := by
  rw [contDiffOn_pi]; intro i
  have hc (j : Fin 3) : ContDiffOn ℝ ⊤ (fun x : Fin 3 → ℝ ↦ x j) offZAxis :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j).contDiffOn
  rw [funext fun x ↦ cylBasisR_apply x i]; match i with
  | 0 => exact (hc 0).div contDiffOn_cylRadius fun _ hx ↦ cylRadius_ne_zero_of_mem hx
  | 1 => exact (hc 1).div contDiffOn_cylRadius fun _ hx ↦ cylRadius_ne_zero_of_mem hx
  | 2 => exact contDiffOn_const

private lemma contDiffOn_cylBasisXi : ContDiffOn ℝ ⊤ cylBasisXi offZAxis := by
  rw [contDiffOn_pi]; intro i
  have hc (j : Fin 3) : ContDiffOn ℝ ⊤ (fun x : Fin 3 → ℝ ↦ x j) offZAxis :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j).contDiffOn
  rw [funext fun x ↦ cylBasisXi_apply x i]; match i with
  | 0 => exact (hc 1).neg.div contDiffOn_cylRadius fun _ hx ↦ cylRadius_ne_zero_of_mem hx
  | 1 => exact (hc 0).div contDiffOn_cylRadius fun _ hx ↦ cylRadius_ne_zero_of_mem hx
  | 2 => exact contDiffOn_const

private lemma curl3D_add_of_differentiableAt {F G : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : Fin 3 → ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    curl3D (fun y ↦ F y + G y) x = curl3D F x + curl3D G x := by
  have hFi : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ F y i) x := differentiableAt_pi.mp hF
  have hGi : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ G y i) x := differentiableAt_pi.mp hG
  funext i; match i with
  | 0 =>
    simp only [curl3D_apply_zero, Pi.add_apply]
    rw [partialDeriv_add 1 (hFi 2) (hGi 2), partialDeriv_add 2 (hFi 1) (hGi 1)]; ring
  | 1 =>
    simp only [curl3D_apply_one, Pi.add_apply]
    rw [partialDeriv_add 2 (hFi 0) (hGi 0), partialDeriv_add 0 (hFi 2) (hGi 2)]; ring
  | 2 =>
    simp only [curl3D_apply_two, Pi.add_apply]
    rw [partialDeriv_add 0 (hFi 1) (hGi 1), partialDeriv_add 1 (hFi 0) (hGi 0)]; ring

end CylindricalHelpers

/-! ### Discrepancy 2: Extra radial factor in the static vector potential -/

section StaticVecPotentialDiscrepancy

/-- Repaired cylindrical vector potential `staticVecPotential` is $C^\infty$ on `offZAxis`. -/
theorem contDiffOn_staticVecPotential : ContDiffOn ℝ ⊤ staticVecPotential offZAxis := by
  rw [funext staticVecPotential_def]
  exact ((contDiffOn_cylRadius.pow 2).div_const 3).smul contDiffOn_cylBasisXi

/-- Pointwise relation
$\mathbf{A}_{\mathrm{lit}}(\mathbf{x}) = R(\mathbf{x}) \mathbf{A}(\mathbf{x})$ between
`staticVecPotentialLiteral` and `staticVecPotential`. -/
theorem staticVecPotentialLiteral_eq_smul (x : Fin 3 → ℝ) :
    staticVecPotentialLiteral x = cylRadius x • staticVecPotential x := by
  rw [staticVecPotentialLiteral_def, staticVecPotential_def, smul_smul, mul_comm]

/-- Literal cylindrical vector potential `staticVecPotentialLiteral`
($\mathbf{A}_{\mathrm{lit}} = \frac{R^2}{3} R \mathbf{e}_\xi$) is $C^\infty$ on `offZAxis`. -/
theorem contDiffOn_staticVecPotentialLiteral :
    ContDiffOn ℝ ⊤ staticVecPotentialLiteral offZAxis := by
  rw [funext staticVecPotentialLiteral_eq_smul]
  exact contDiffOn_cylRadius.smul contDiffOn_staticVecPotential

/-- Exact curl of `staticVecPotentialLiteral` on `offZAxis`:
$\nabla \times \left(\frac{R^2}{3} R \mathbf{e}_\xi\right) = \frac{4}{3} R^2 \mathbf{e}_z$. -/
theorem curl3D_staticVecPotentialLiteral {x : Fin 3 → ℝ} (hx : x ∈ offZAxis) :
    curl3D staticVecPotentialLiteral x = ((4 / 3 : ℝ) * cylRadius x ^ 2) • basisZ := by
  have hdR : DifferentiableAt ℝ cylRadius x :=
    (contDiffOn_cylRadius.contDiffAt (isOpen_offZAxis.mem_nhds hx)).differentiableAt (by simp)
  have hdA : DifferentiableAt ℝ staticVecPotential x :=
    (contDiffOn_staticVecPotential.contDiffAt
      (isOpen_offZAxis.mem_nhds hx)).differentiableAt (by simp)
  have hR : cylRadius x ≠ 0 := cylRadius_ne_zero_of_mem hx
  rw [funext staticVecPotentialLiteral_eq_smul, curl3D_smul hdR hdA, grad_cylRadius hx,
    curl3D_staticVecPotential hx, staticVecPotential_def, staticMagField_def]
  funext i; match i with
  | 0 => simp [cylBasisR_def, cylBasisXi_def, basisZ_def]
  | 1 => simp [cylBasisR_def, cylBasisXi_def, basisZ_def]
  | 2 =>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, crossProduct_apply_two, cylBasisR_def,
      cylBasisXi_def, basisZ_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hR]; linarith [cylRadius_sq x]

/-- On `offZAxis`, `curl3D staticVecPotentialLiteral x` agrees with `staticMagField x`
($R \mathbf{e}_z$) if and only if $R(\mathbf{x}) = 3 / 4$. -/
theorem curl3D_staticVecPotentialLiteral_eq_staticMagField_iff {x : Fin 3 → ℝ}
    (hx : x ∈ offZAxis) :
    curl3D staticVecPotentialLiteral x = staticMagField x ↔ cylRadius x = 3 / 4 := by
  have hRpos : 0 < cylRadius x := cylRadius_pos_of_mem_offZAxis hx
  rw [curl3D_staticVecPotentialLiteral hx, staticMagField_def]
  refine ⟨fun h ↦ ?_, fun hR ↦ ?_⟩
  · have h2 := congrFun h 2
    simp only [Pi.smul_apply, smul_eq_mul, basisZ_two, mul_one] at h2
    have hfac : cylRadius x * ((4 / 3 : ℝ) * cylRadius x - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hR0 | hlin <;> linarith
  · rw [hR]; funext i; match i with
    | 0 => norm_num [basisZ_def] | 1 => norm_num [basisZ_def] | 2 => norm_num [basisZ_def]

/-- Value of `staticMagField` at the static-field initial position `staticInitPos = ![0, 1, 0]`:
$\mathbf{B}(\mathbf{x}_0) = (0, 0, 1)^\top$. -/
theorem staticMagField_initPos : staticMagField staticInitPos = ![0, 0, 1] := by
  rw [staticMagField_def, cylRadius_staticInitPos, one_smul, basisZ_def]

/-- Curl of `staticVecPotentialLiteral` at `staticInitPos = ![0, 1, 0]`:
$(\nabla \times \mathbf{A}_{\mathrm{lit}})(\mathbf{x}_0) = (0, 0, 4 / 3)^\top$. -/
theorem curl3D_staticVecPotentialLiteral_initPos :
    curl3D staticVecPotentialLiteral staticInitPos = ![0, 0, 4 / 3] := by
  rw [curl3D_staticVecPotentialLiteral staticInitPos_mem_offZAxis, cylRadius_staticInitPos]
  funext i; match i with
  | 0 => norm_num [basisZ_def] | 1 => norm_num [basisZ_def] | 2 => norm_num [basisZ_def]

/-- Counterexample at `staticInitPos = ![0, 1, 0]`: the curl of `staticVecPotentialLiteral`
disagrees with `staticMagField` ($(0, 0, 4 / 3) \neq (0, 0, 1)$), whereas the repaired
`staticVecPotential` satisfies `curl3D staticVecPotential x = staticMagField x` everywhere on
`offZAxis`. -/
theorem curl3D_staticVecPotentialLiteral_ne_staticMagField :
    curl3D staticVecPotentialLiteral staticInitPos ≠ staticMagField staticInitPos := by
  rw [curl3D_staticVecPotentialLiteral_initPos, staticMagField_initPos]
  exact fun h ↦ by have h2 := congrFun h 2; norm_num at h2

end StaticVecPotentialDiscrepancy

/-! ### Discrepancy 3: Vertical-component sign in the tokamak vector potential -/

section TokamakVecPotentialDiscrepancy

/-- Pointwise relation
$\mathbf{A}_{\mathrm{lit}}(\mathbf{x}) = \mathbf{A}(\mathbf{x}) + (\ln R(\mathbf{x})) \mathbf{e}_z$
between `tokamakVecPotentialLiteral` (`+\frac{\ln R}{2}\mathbf{e}_z`) and repaired
`tokamakVecPotential` (`-\frac{\ln R}{2}\mathbf{e}_z`). -/
theorem tokamakVecPotentialLiteral_eq_add (x : Fin 3 → ℝ) :
    tokamakVecPotentialLiteral x =
      tokamakVecPotential x + Real.log (cylRadius x) • basisZ := by
  rw [tokamakVecPotentialLiteral_def, tokamakVecPotential_def]; ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Repaired tokamak vector potential `tokamakVecPotential` is $C^\infty$ on `offZAxis`. -/
theorem contDiffOn_tokamakVecPotential : ContDiffOn ℝ ⊤ tokamakVecPotential offZAxis := by
  have hc (j : Fin 3) : ContDiffOn ℝ ⊤ (fun x : Fin 3 → ℝ ↦ x j) offZAxis :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j).contDiffOn
  have h2R : ContDiffOn ℝ ⊤ (fun x ↦ 2 * cylRadius x) offZAxis :=
    contDiffOn_const.mul contDiffOn_cylRadius
  have h4R : ContDiffOn ℝ ⊤ (fun x ↦ 4 * cylRadius x) offZAxis :=
    contDiffOn_const.mul contDiffOn_cylRadius
  have h2R_ne (x : Fin 3 → ℝ) (hx : x ∈ offZAxis) : 2 * cylRadius x ≠ 0 :=
    mul_ne_zero two_ne_zero (cylRadius_ne_zero_of_mem hx)
  have h4R_ne (x : Fin 3 → ℝ) (hx : x ∈ offZAxis) : 4 * cylRadius x ≠ 0 :=
    mul_ne_zero (by norm_num) (cylRadius_ne_zero_of_mem hx)
  have hcoefR : ContDiffOn ℝ ⊤ (fun x ↦ x 2 / (2 * cylRadius x)) offZAxis :=
    (hc 2).div h2R h2R_ne
  have hcoefXi : ContDiffOn ℝ ⊤
      (fun x ↦ ((1 - cylRadius x) ^ 2 + x 2 ^ 2) / (4 * cylRadius x)) offZAxis :=
    (((contDiffOn_const.sub contDiffOn_cylRadius).pow 2).add ((hc 2).pow 2)).div h4R h4R_ne
  have hlog : ContDiffOn ℝ ⊤ (fun x ↦ Real.log (cylRadius x) / 2) offZAxis :=
    (contDiffOn_cylRadius.log fun _ hx ↦ cylRadius_ne_zero_of_mem hx).div_const 2
  rw [funext tokamakVecPotential_def]
  exact ((hcoefR.smul contDiffOn_cylBasisR).add (hcoefXi.smul contDiffOn_cylBasisXi)).sub
    (hlog.smul contDiffOn_const)

/-- Literal tokamak vector potential `tokamakVecPotentialLiteral` is $C^\infty$ on `offZAxis`. -/
theorem contDiffOn_tokamakVecPotentialLiteral :
    ContDiffOn ℝ ⊤ tokamakVecPotentialLiteral offZAxis := by
  have hlog : ContDiffOn ℝ ⊤ (fun x ↦ Real.log (cylRadius x)) offZAxis :=
    contDiffOn_cylRadius.log fun _ hx ↦ cylRadius_ne_zero_of_mem hx
  rw [funext tokamakVecPotentialLiteral_eq_add]
  exact contDiffOn_tokamakVecPotential.add (hlog.smul contDiffOn_const)

private lemma curl3D_log_cylRadius_basisZ {x : Fin 3 → ℝ} (hx : x ∈ offZAxis) :
    curl3D (fun y ↦ Real.log (cylRadius y) • basisZ) x =
      ![x 1 / cylRadius x ^ 2, -x 0 / cylRadius x ^ 2, 0] := by
  have hR : cylRadius x ≠ 0 := cylRadius_ne_zero_of_mem hx
  have hdR : DifferentiableAt ℝ cylRadius x :=
    (contDiffOn_cylRadius.contDiffAt (isOpen_offZAxis.mem_nhds hx)).differentiableAt (by simp)
  have hlog : HasDerivAt Real.log (cylRadius x)⁻¹ (cylRadius x) := Real.hasDerivAt_log hR
  have hdLog : DifferentiableAt ℝ (fun y ↦ Real.log (cylRadius y)) x :=
    hlog.differentiableAt.comp x hdR
  rw [curl3D_smul hdLog (differentiableAt_const basisZ), curl3D_const, smul_zero, add_zero]
  have hp (i : Fin 3) : partialDeriv i (fun y ↦ Real.log (cylRadius y)) x =
      (cylRadius x)⁻¹ * partialDeriv i cylRadius x := by
    simpa only [Function.comp_def, hlog.deriv] using
      partialDeriv_comp_real (g := Real.log) (f := cylRadius) i hlog.differentiableAt hdR
  funext i; match i with
  | 0 =>
    simp only [crossProduct_apply_zero, grad_apply, hp 1, hp 2, partialDeriv_cylRadius hx,
      basisZ_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hR]; ring
  | 1 =>
    simp only [crossProduct_apply_one, grad_apply, hp 0, hp 2, partialDeriv_cylRadius hx,
      basisZ_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hR]; ring
  | 2 =>
    simp only [crossProduct_apply_two, basisZ_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, sub_self]

/-- Exact curl of `tokamakVecPotentialLiteral` (with $+\frac{\ln R}{2}\mathbf{e}_z$) on
`offZAxis`: adding $\nabla \times ((\ln R)\mathbf{e}_z) = (x_1 / R^2, -x_0 / R^2, 0)^\top$ to
`tokamakMagField` cancels the toroidal field terms $\mp x_1 / R^2, \pm x_0 / R^2$. -/
theorem curl3D_tokamakVecPotentialLiteral {x : Fin 3 → ℝ} (hx : x ∈ offZAxis) :
    curl3D tokamakVecPotentialLiteral x =
      ![-(x 0 * x 2) / (2 * cylRadius x ^ 2),
        -(x 1 * x 2) / (2 * cylRadius x ^ 2),
        (cylRadius x - 1) / (2 * cylRadius x)] := by
  have hR : cylRadius x ≠ 0 := cylRadius_ne_zero_of_mem hx
  have hdA : DifferentiableAt ℝ tokamakVecPotential x :=
    (contDiffOn_tokamakVecPotential.contDiffAt
      (isOpen_offZAxis.mem_nhds hx)).differentiableAt (by simp)
  have hdL : DifferentiableAt ℝ (fun y ↦ Real.log (cylRadius y) • basisZ) x :=
    (((contDiffOn_cylRadius.log fun _ hy ↦ cylRadius_ne_zero_of_mem hy).smul
      contDiffOn_const).contDiffAt (isOpen_offZAxis.mem_nhds hx)).differentiableAt (by simp)
  rw [funext tokamakVecPotentialLiteral_eq_add, curl3D_add_of_differentiableAt hdA hdL,
    curl3D_tokamakVecPotential hx, curl3D_log_cylRadius_basisZ hx, tokamakMagField_def]
  funext i; match i with
  | 0 => dsimp; field_simp [hR]; ring
  | 1 => dsimp; field_simp [hR]; ring
  | 2 => dsimp; ring

/-- Exact curl residual on `offZAxis` between `tokamakVecPotentialLiteral` and `tokamakMagField`:
$(\nabla \times \mathbf{A}_{\mathrm{lit}})(\mathbf{x}) - \mathbf{B}(\mathbf{x}) =
(x_1 / R^2, -x_0 / R^2, 0)^\top$. -/
theorem curl3D_tokamakVecPotentialLiteral_sub_tokamakMagField {x : Fin 3 → ℝ}
    (hx : x ∈ offZAxis) :
    curl3D tokamakVecPotentialLiteral x - tokamakMagField x =
      ![x 1 / cylRadius x ^ 2, -x 0 / cylRadius x ^ 2, 0] := by
  have hR : cylRadius x ≠ 0 := cylRadius_ne_zero_of_mem hx
  rw [curl3D_tokamakVecPotentialLiteral hx, tokamakMagField_def]
  funext i; match i with
  | 0 => dsimp; field_simp [hR]; ring
  | 1 => dsimp; field_simp [hR]; ring
  | 2 => dsimp; ring

/-- Everywhere on `offZAxis`, the curl of `tokamakVecPotentialLiteral` disagrees with
`tokamakMagField`. -/
theorem curl3D_tokamakVecPotentialLiteral_ne_tokamakMagField {x : Fin 3 → ℝ}
    (hx : x ∈ offZAxis) :
    curl3D tokamakVecPotentialLiteral x ≠ tokamakMagField x := by
  intro heq
  have hsub : curl3D tokamakVecPotentialLiteral x - tokamakMagField x = 0 := sub_eq_zero.mpr heq
  rw [curl3D_tokamakVecPotentialLiteral_sub_tokamakMagField hx] at hsub
  have hR2 : cylRadius x ^ 2 ≠ 0 := pow_ne_zero 2 (cylRadius_ne_zero_of_mem hx)
  have hx1 : x 1 = 0 := (div_eq_zero_iff.mp (congrFun hsub 0)).resolve_right hR2
  have hx0 : x 0 = 0 := neg_eq_zero.mp ((div_eq_zero_iff.mp (congrFun hsub 1)).resolve_right hR2)
  exact mem_offZAxis_iff.mp hx (by rw [hx0, hx1]; ring)

/-- Curl of `tokamakVecPotentialLiteral` at `tokamakInitPos = ![21 / 20, 0, 0]`:
$(\nabla \times \mathbf{A}_{\mathrm{lit}})(\mathbf{x}_0) = (0, 0, 1 / 42)^\top$. -/
theorem curl3D_tokamakVecPotentialLiteral_initPos :
    curl3D tokamakVecPotentialLiteral tokamakInitPos = ![0, 0, 1 / 42] := by
  rw [curl3D_tokamakVecPotentialLiteral tokamakInitPos_mem_offZAxis,
    cylRadius_tokamakInitPos, tokamakInitPos_def]
  ext i; fin_cases i <;> norm_num

/-- Cartesian tokamak magnetic field `tokamakMagField` at `tokamakInitPos = ![21 / 20, 0, 0]`:
$\mathbf{B}(\mathbf{x}_0) = (0, 20 / 21, 1 / 42)^\top$. -/
theorem tokamakMagField_initPos :
    tokamakMagField tokamakInitPos = ![0, 20 / 21, 1 / 42] := by
  rw [tokamakMagField_def, cylRadius_tokamakInitPos, tokamakInitPos_def]
  ext i; fin_cases i <;> norm_num

/-- Concrete evaluation at `tokamakInitPos = ![21 / 20, 0, 0]`: the toroidal $y$-component of
`curl3D tokamakVecPotentialLiteral tokamakInitPos` vanishes whereas
`tokamakMagField tokamakInitPos 1 = 20 / 21`, so the printed curl disagrees with
`tokamakMagField` while the repaired `tokamakVecPotential` satisfies
`curl3D tokamakVecPotential tokamakInitPos = tokamakMagField tokamakInitPos`. -/
theorem curl3D_tokamakVecPotentialLiteral_initPos_ne :
    curl3D tokamakVecPotentialLiteral tokamakInitPos 1 = 0 ∧
    tokamakMagField tokamakInitPos 1 = 20 / 21 ∧
    curl3D tokamakVecPotentialLiteral tokamakInitPos ≠ tokamakMagField tokamakInitPos ∧
    curl3D tokamakVecPotential tokamakInitPos = tokamakMagField tokamakInitPos := by
  refine ⟨by rw [curl3D_tokamakVecPotentialLiteral_initPos]; rfl,
    by rw [tokamakMagField_initPos]; rfl,
    curl3D_tokamakVecPotentialLiteral_ne_tokamakMagField tokamakInitPos_mem_offZAxis,
    curl3D_tokamakVecPotential tokamakInitPos_mem_offZAxis⟩

end TokamakVecPotentialDiscrepancy

end Papers.arxiv_2403_17322
