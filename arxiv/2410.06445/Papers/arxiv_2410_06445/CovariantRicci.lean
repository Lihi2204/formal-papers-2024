module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Issa Allassane Kaboye, Mamadou Ciss, Abdoul
   Salam Diallo, "On a family of Einstein like Walker metrics", arXiv:2410.06445v1
   (arXiv:2410.06445), https://arxiv.org/abs/2410.06445v1,
   DOI: https://doi.org/10.22098/jfga.2025.16924.1150. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06445.Curvature

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Covariant Derivative of the Ricci Tensor and Coordinate Gray Characterizations

This module formalizes under standard Lean axioms the Levi-Civita covariant derivative
$\nabla \rho$ of the Ricci tensor of the four-dimensional Walker metric family $g_a$ on open
submanifolds $O \subseteq (\mathrm{Fin}\,4 \to \mathbb{R})$, together with coordinate-frame
characterizations of Gray's Einstein-like classes $\mathcal{P}$, $\mathcal{A}$, and $\mathcal{B}$,
the contracted second Bianchi identity, and Gray's inclusion hierarchy on $(O, g_a)$.

## Main declarations

- `Papers.arxiv_2410_06445.derivRicciTensor_walkerMetric_eq_christoffel`: the coordinate formula
  $(\nabla_{\partial_i} \rho)_{jk} = \partial_i(\rho_{jk}) - \sum_m \Gamma^m_{ij} \rho_{mk} -
  \sum_m \Gamma^m_{ik} \rho_{jm}$ on $(O, g_a)$.
- `Papers.arxiv_2410_06445.walkerEvalSym7`, `walkerDerivRicciEntry`,
  `walkerDerivRicciEntry_comm`, `derivRicciTensor_walkerMetric_coordField`,
  `derivRicciTensor_walkerMetricUniv_coordField`, `contDiffOn_walkerDerivRicciEntry`, and
  `differentiableAt_walkerDerivRicciEntry`: the explicit $4 \times 4 \times 4$ coordinate table of
  $(\nabla_{\partial_i} \rho)_{jk}$, its symmetry in $(j, k)$, the master coordinate theorem, and
  smoothness on $O$.
- `Papers.arxiv_2410_06445.derivRicciTensor_null_block`, `derivRicciTensor_i_0_0`,
  `derivRicciTensor_i_0_1`, `derivRicciTensor_i_1_0`, and `derivRicciTensor_i_1_1`:
  vanishing of $(\nabla_{\partial_i} \rho)_{jk}$ whenever both $j, k$ lie in the parallel null
  distribution $\{\partial_1, \partial_2\}$.
- `Papers.arxiv_2410_06445.derivRicciTensor_0_0_2` through `derivRicciTensor_3_3_3`:
  all twenty-four displayed non-zero component formulas for $(\nabla_{\partial_i} \rho)_{jk}$,
  together with the four additional generically non-zero upper-triangular components
  `derivRicciTensor_0_1_2`, `derivRicciTensor_1_0_2`, `derivRicciTensor_1_0_3`, and
  `derivRicciTensor_1_1_2`.
- `Papers.arxiv_2410_06445.derivRicciTensor_omitted_components_ne_zero_counterexample`:
  explicit smooth cubic polynomial $a(x) = x_1^2 x_2 + x_1 x_2^2$ on $\mathbb{R}^4$ for which all
  four omitted upper-triangular components evaluate to $1 \neq 0$ at the origin.
- `Papers.arxiv_2410_06445.isRicciParallelMetric_walkerMetric_iff`,
  `isCyclicRicciParallelMetric_walkerMetric_iff`, and `isRicciCodazziMetric_walkerMetric_iff`:
  coordinate-frame characterizations of classes $\mathcal{P}$, $\mathcal{A}$, and $\mathcal{B}$
  on $(O, g_a)$ in terms of `walkerDerivRicciEntry`.
- `Papers.arxiv_2410_06445.sum_walkerInvMatrix_walkerDerivRicciEntry_trace`,
  `two_mul_sum_walkerInvMatrix_walkerDerivRicciEntry_div`,
  `IsEinsteinMetric.isRicciParallelMetric_walkerMetric`,
  `IsCyclicRicciParallelMetric.hasConstScalarCurvature_walkerMetric`,
  `IsRicciCodazziMetric.hasConstScalarCurvature_walkerMetric`,
  `IsRicciParallelMetric.hasConstScalarCurvature_walkerMetric`,
  `IsEinsteinMetric.hasConstScalarCurvature_walkerMetric`, and `gray_hierarchy_walkerMetric`:
  the contracted second Bianchi identity $2\,\mathrm{div}\,\rho = d\tau$, Schur's theorem
  $\mathcal{E} \subseteq \mathcal{P}$, and the Gray inclusion chain $\mathcal{E} \subseteq
  \mathcal{P} = \mathcal{A} \cap \mathcal{B} \subseteq \mathcal{A} \cup \mathcal{B} \subseteq
  \mathcal{C}$ on connected Walker four-manifolds $(O, g_a)$.

## Source correspondence

`main.tex` (`arXiv:2410.06445v1`):
- Section 1 (lines 84–94): inclusions $\mathcal{E} \subset \mathcal{P} \subset \mathcal{C}$ and
  $\mathcal{P} \subset \mathcal{A}, \mathcal{B} \subset \mathcal{C}$.
- Section 2 (lines 260–267): coordinate expansion of $(\nabla_{\partial_i} \rho)_{jk}$.
- Section 2, Proposition 2.2 (lines 270–310): component formulas for the covariant derivative
  $\nabla \rho$ of $g_a$.
- Section 3, `\label{eq32}`–`\label{eq35}` (lines 361–448): coordinate-frame criteria for
  Ricci-parallel ($\mathcal{P}$), cyclic-Ricci parallel ($\mathcal{A}$), and Ricci-Codazzi
  ($\mathcal{B}$) Walker metrics.

## Formalization Notes

- **Section 2, Proposition 2.2 (`arXiv:2410.06445v1`, `main.tex` lines 270–310)**:
  Proposition 2.2 states that the non-zero components of $\nabla \rho$ for the Walker metric $g_a$
  are given by the twenty-four displayed equations on lines 274–308. All twenty-four displayed
  equations hold identically (`derivRicciTensor_0_0_2` through `derivRicciTensor_3_3_3`), while
  four additional upper-triangular ($j \le k$) components are also generically non-zero when $a$
  depends nonlinearly on $(x_1, x_2)$:
  $(\nabla_{\partial_1} \rho)_{23} = \frac{1}{2} a_{112}$ (`derivRicciTensor_0_1_2`),
  $(\nabla_{\partial_2} \rho)_{13} = \frac{1}{2} a_{112}$ (`derivRicciTensor_1_0_2`),
  $(\nabla_{\partial_2} \rho)_{14} = \frac{1}{2} a_{122}$ (`derivRicciTensor_1_0_3`), and
  $(\nabla_{\partial_2} \rho)_{23} = \frac{1}{2} a_{122}$ (`derivRicciTensor_1_1_2`).
  For the smooth cubic defining function $a(x) = x_1^2 x_2 + x_1 x_2^2$ on $\mathbb{R}^4$, all
  four omitted components equal $1 \neq 0$ at $x = 0$
  (`derivRicciTensor_omitted_components_ne_zero_counterexample`). When $a$ is affine in
  $(x_1, x_2)$ as in Section 3, $a_{112} = a_{122} = 0$, so these four components
  vanish there.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TopologicalSpace
  VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2410_06445

private theorem forall_fin4 {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i := by
  intro i; rcases i with ⟨_ | _ | _ | _ | i, hi⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · omega

private theorem differentiableAt_of_contDiffOn {f : (Fin 4 → ℝ) → ℝ} {s : Set (Fin 4 → ℝ)}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {x : Fin 4 → ℝ} (hx : x ∈ s) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)

/-! ### 1. Coordinate Christoffel formula for $(\nabla_{\partial_i} \rho)_{jk}$ -/

/-- **Coordinate Christoffel formula for $(\nabla_{\partial_i} \rho)_{jk}$** on `walkerMetric`:
$(\nabla_{\partial_i} \rho)(\partial_j, \partial_k) = \partial_i(\rho_{jk}) -
\sum_m \Gamma^m_{ij} \rho_{mk} - \sum_m \Gamma^m_{ik} \rho_{jm}$. In
`CovariantDerivative.derivRicciTensor`, the differentiation direction occupies the third slot, so
`derivRicciTensor x (coordField O j x) (coordField O k x) (coordField O i x)` evaluates
$(\nabla_{\partial_i} \rho)(\partial_j, \partial_k)$. -/
theorem derivRicciTensor_walkerMetric_eq_christoffel (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) (x : O) (i j k : Fin 4) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
        (coordField O j x) (coordField O k x) (coordField O i x) =
      pderiv1 (fun y ↦ walkerRicciEntry a y j k) i x.1 -
        ∑ m : Fin 4, walkerChristoffel a x.1 i j m * walkerRicciEntry a x.1 m k -
        ∑ m : Fin 4, walkerChristoffel a x.1 i k m * walkerRicciEntry a x.1 j m := by
  let cov := (walkerMetric O a ha).leviCivitaConnection
  rw [cov.derivRicciTensor_apply (mdifferentiableAt_coordField O j x)
      (mdifferentiableAt_coordField O k x) (coordField O i x),
    show (fun y : O ↦ cov.ricciTensor y (coordField O j y) (coordField O k y)) =
        fun y : O ↦ walkerRicciEntry a y.1 j k from
      funext fun y ↦ ricciTensor_walkerMetric_coordField O a ha y j k,
    mvfderiv_comp_subtype_coordField O (differentiableAt_walkerRicciEntry O.isOpen ha x.2 j k) i]
  change pderiv1 (fun y ↦ walkerRicciEntry a y j k) i x.1 -
      cov.ricciTensor x ((walkerMetric O a ha).leviCivitaConnection (coordField O j) x
        (coordField O i x)) (coordField O k x) -
      cov.ricciTensor x (coordField O j x)
        ((walkerMetric O a ha).leviCivitaConnection (coordField O k) x (coordField O i x)) = _
  rw [leviCivita_coordField O a ha x i j, leviCivita_coordField O a ha x i k]
  simp only [cov, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    ricciTensor_walkerMetric_coordField]

/-! ### 2. Explicit $4 \times 4 \times 4$ coordinate table `walkerDerivRicciEntry` -/

/-- Symmetric evaluation of seven upper-triangular matrix entries
$(r_{02}, r_{03}, r_{12}, r_{13}, r_{22}, r_{23}, r_{33})$ on indices
$(j, k) \in \mathrm{Fin}\,4 \times \mathrm{Fin}\,4$, vanishing on the null block
$j, k \in \{0, 1\}$. -/
def walkerEvalSym7 (j k : Fin 4) (r02 r03 r12 r13 r22 r23 r33 : ℝ) : ℝ :=
  match j.val, k.val with
  | 0, 2 => r02 | 2, 0 => r02 | 0, 3 => r03 | 3, 0 => r03
  | 1, 2 => r12 | 2, 1 => r12 | 1, 3 => r13 | 3, 1 => r13
  | 2, 2 => r22 | 2, 3 => r23 | 3, 2 => r23 | 3, 3 => r33
  | _, _ => 0

/-- Definitional unfolding of `walkerEvalSym7`. -/
theorem walkerEvalSym7_def (j k : Fin 4) (r02 r03 r12 r13 r22 r23 r33 : ℝ) :
    walkerEvalSym7 j k r02 r03 r12 r13 r22 r23 r33 =
      match j.val, k.val with
      | 0, 2 => r02 | 2, 0 => r02 | 0, 3 => r03 | 3, 0 => r03
      | 1, 2 => r12 | 2, 1 => r12 | 1, 3 => r13 | 3, 1 => r13
      | 2, 2 => r22 | 2, 3 => r23 | 3, 2 => r23 | 3, 3 => r33
      | _, _ => 0 := by rfl

/-- Symmetry of `walkerEvalSym7` in its index arguments $(j, k)$. -/
theorem walkerEvalSym7_comm (j k : Fin 4) (r02 r03 r12 r13 r22 r23 r33 : ℝ) :
    walkerEvalSym7 j k r02 r03 r12 r13 r22 r23 r33 =
      walkerEvalSym7 k j r02 r03 r12 r13 r22 r23 r33 := by
  revert k; revert j; refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl

private theorem walkerEvalSym7_null (j k : Fin 4) (hj : j.val < 2) (hk : k.val < 2)
    (r02 r03 r12 r13 r22 r23 r33 : ℝ) :
    walkerEvalSym7 j k r02 r03 r12 r13 r22 r23 r33 = 0 := by
  revert hj hk; revert k; revert j
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    intro hj hk <;> first | rfl | omega

/-- Explicit $4 \times 4 \times 4$ coordinate table for $(\nabla_{\partial_i} \rho)_{jk}(x)$ of
the Walker metric $g_a$ in standard coordinates $(x_1, x_2, x_3, x_4)$, symmetric in $(j, k)$. -/
def walkerDerivRicciEntry (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (i j k : Fin 4) : ℝ :=
  match i.val with
  | 0 => walkerEvalSym7 j k
      ((1 / 2) * pderiv3 a 0 0 0 x) ((1 / 2) * pderiv3 a 0 1 0 x)
      ((1 / 2) * pderiv3 a 0 0 1 x) ((1 / 2) * pderiv3 a 0 1 1 x)
      ((1 / 2) * (2 * pderiv1 a 1 x * pderiv2 a 0 1 x + a x * pderiv3 a 0 0 0 x +
        pderiv1 a 0 x * pderiv2 a 1 1 x + a x * pderiv3 a 1 1 0 x - 2 * pderiv3 a 1 3 0 x))
      ((1 / 2) * (pderiv3 a 0 3 0 x + pderiv3 a 1 2 0 x -
        2 * pderiv1 a 0 x * pderiv2 a 0 1 x - pderiv1 a 1 x * pderiv2 a 0 0 x))
      ((1 / 2) * (3 * pderiv1 a 0 x * pderiv2 a 0 0 x + a x * pderiv3 a 0 0 0 x -
        2 * pderiv3 a 0 2 0 x + a x * pderiv3 a 0 1 1 x))
  | 1 => walkerEvalSym7 j k
      ((1 / 2) * pderiv3 a 0 0 1 x) ((1 / 2) * pderiv3 a 0 1 1 x)
      ((1 / 2) * pderiv3 a 0 1 1 x) ((1 / 2) * pderiv3 a 1 1 1 x)
      ((1 / 2) * (2 * pderiv1 a 1 x * pderiv2 a 1 1 x + a x * pderiv3 a 0 0 1 x +
        pderiv1 a 1 x * pderiv2 a 1 1 x + a x * pderiv3 a 1 1 1 x - 2 * pderiv3 a 1 3 1 x))
      ((1 / 2) * (-2 * pderiv1 a 1 x * pderiv2 a 0 1 x - pderiv1 a 0 x * pderiv2 a 1 1 x +
        pderiv3 a 0 3 1 x + pderiv3 a 1 2 1 x))
      ((1 / 2) * (2 * pderiv1 a 0 x * pderiv2 a 0 1 x + pderiv1 a 1 x * pderiv2 a 0 0 x +
        a x * pderiv3 a 0 0 1 x - 2 * pderiv3 a 0 2 1 x + a x * pderiv3 a 1 1 1 x))
  | 2 => walkerEvalSym7 j k
      ((1 / 4) * (2 * pderiv3 a 0 0 2 x + pderiv1 a 1 x * pderiv2 a 0 1 x))
      ((1 / 4) * (2 * pderiv3 a 0 1 2 x - pderiv1 a 0 x * pderiv2 a 0 1 x))
      ((1 / 4) * (2 * pderiv3 a 0 1 2 x - pderiv1 a 1 x * pderiv2 a 0 0 x +
        pderiv1 a 0 x * pderiv2 a 0 1 x + pderiv1 a 1 x * pderiv2 a 1 1 x))
      ((1 / 4) * (2 * pderiv3 a 1 1 2 x - pderiv1 a 1 x * pderiv2 a 0 1 x))
      ((1 / 2) * (3 * pderiv1 a 1 x * pderiv2 a 1 2 x + a x * pderiv3 a 0 0 2 x +
        pderiv1 a 2 x * pderiv2 a 1 1 x + a x * pderiv3 a 1 1 2 x - 2 * pderiv3 a 1 3 2 x -
        a x * pderiv1 a 1 x * pderiv2 a 0 1 x + pderiv1 a 3 x * pderiv2 a 0 1 x +
        a x * pderiv1 a 0 x * pderiv2 a 1 1 x - 2 * pderiv1 a 0 x * pderiv2 a 1 3 x +
        pderiv1 a 1 x * pderiv2 a 0 3 x))
      ((1 / 4) * (-4 * pderiv1 a 1 x * pderiv2 a 0 2 x - pderiv1 a 0 x * pderiv2 a 1 2 x +
        2 * pderiv3 a 0 3 2 x + 2 * pderiv3 a 1 2 2 x - 2 * pderiv1 a 2 x * pderiv2 a 0 1 x -
        a x * pderiv1 a 0 x * pderiv2 a 0 1 x + pderiv1 a 3 x * pderiv2 a 1 1 x +
        pderiv1 a 0 x * pderiv2 a 0 3 x + a x * pderiv1 a 1 x * pderiv2 a 0 0 x -
        pderiv1 a 3 x * pderiv2 a 0 0 x))
      ((1 / 2) * (2 * pderiv1 a 0 x * pderiv2 a 0 2 x + pderiv1 a 2 x * pderiv2 a 0 0 x +
        a x * pderiv3 a 0 0 2 x - 2 * pderiv3 a 0 2 2 x + a x * pderiv3 a 1 1 2 x -
        pderiv1 a 3 x * pderiv2 a 0 1 x))
  | _ => walkerEvalSym7 j k
      ((1 / 4) * (2 * pderiv3 a 0 0 3 x - pderiv1 a 0 x * pderiv2 a 0 1 x))
      ((1 / 4) * (2 * pderiv3 a 0 1 3 x - pderiv1 a 0 x * pderiv2 a 1 1 x +
        pderiv1 a 0 x * pderiv2 a 0 0 x + pderiv1 a 1 x * pderiv2 a 0 1 x))
      ((1 / 4) * (2 * pderiv3 a 0 1 3 x - pderiv1 a 1 x * pderiv2 a 0 1 x))
      ((1 / 4) * (2 * pderiv3 a 1 1 3 x + pderiv1 a 0 x * pderiv2 a 0 1 x))
      ((1 / 2) * (2 * pderiv1 a 1 x * pderiv2 a 1 3 x + a x * pderiv3 a 0 0 3 x +
        pderiv1 a 3 x * pderiv2 a 1 1 x + a x * pderiv3 a 1 1 3 x -
        2 * pderiv3 a 1 3 3 x - pderiv1 a 2 x * pderiv2 a 0 1 x))
      ((1 / 4) * (-pderiv1 a 1 x * pderiv2 a 0 3 x - 4 * pderiv1 a 0 x * pderiv2 a 1 3 x +
        2 * pderiv3 a 0 3 3 x + 2 * pderiv3 a 1 2 3 x - 2 * pderiv1 a 3 x * pderiv2 a 0 1 x -
        pderiv1 a 2 x * pderiv2 a 1 1 x + pderiv1 a 2 x * pderiv2 a 0 0 x -
        a x * pderiv1 a 1 x * pderiv2 a 0 1 x + a x * pderiv1 a 0 x * pderiv2 a 1 1 x +
        pderiv1 a 1 x * pderiv2 a 1 2 x))
      ((1 / 2) * (3 * pderiv1 a 0 x * pderiv2 a 0 3 x + pderiv1 a 3 x * pderiv2 a 0 0 x +
        a x * pderiv3 a 0 0 3 x - 2 * pderiv3 a 0 2 3 x + a x * pderiv3 a 1 1 3 x -
        a x * pderiv1 a 0 x * pderiv2 a 0 1 x + pderiv1 a 2 x * pderiv2 a 0 1 x +
        pderiv1 a 0 x * pderiv2 a 1 2 x + a x * pderiv1 a 1 x * pderiv2 a 0 0 x -
        2 * pderiv1 a 1 x * pderiv2 a 0 2 x))

/-- Definitional unfolding of `walkerDerivRicciEntry`. -/
theorem walkerDerivRicciEntry_def (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (i j k : Fin 4) :
    walkerDerivRicciEntry a x i j k =
      match i.val with
      | 0 => walkerEvalSym7 j k
          ((1 / 2) * pderiv3 a 0 0 0 x) ((1 / 2) * pderiv3 a 0 1 0 x)
          ((1 / 2) * pderiv3 a 0 0 1 x) ((1 / 2) * pderiv3 a 0 1 1 x)
          ((1 / 2) * (2 * pderiv1 a 1 x * pderiv2 a 0 1 x + a x * pderiv3 a 0 0 0 x +
            pderiv1 a 0 x * pderiv2 a 1 1 x + a x * pderiv3 a 1 1 0 x - 2 * pderiv3 a 1 3 0 x))
          ((1 / 2) * (pderiv3 a 0 3 0 x + pderiv3 a 1 2 0 x -
            2 * pderiv1 a 0 x * pderiv2 a 0 1 x - pderiv1 a 1 x * pderiv2 a 0 0 x))
          ((1 / 2) * (3 * pderiv1 a 0 x * pderiv2 a 0 0 x + a x * pderiv3 a 0 0 0 x -
            2 * pderiv3 a 0 2 0 x + a x * pderiv3 a 0 1 1 x))
      | 1 => walkerEvalSym7 j k
          ((1 / 2) * pderiv3 a 0 0 1 x) ((1 / 2) * pderiv3 a 0 1 1 x)
          ((1 / 2) * pderiv3 a 0 1 1 x) ((1 / 2) * pderiv3 a 1 1 1 x)
          ((1 / 2) * (2 * pderiv1 a 1 x * pderiv2 a 1 1 x + a x * pderiv3 a 0 0 1 x +
            pderiv1 a 1 x * pderiv2 a 1 1 x + a x * pderiv3 a 1 1 1 x - 2 * pderiv3 a 1 3 1 x))
          ((1 / 2) * (-2 * pderiv1 a 1 x * pderiv2 a 0 1 x - pderiv1 a 0 x * pderiv2 a 1 1 x +
            pderiv3 a 0 3 1 x + pderiv3 a 1 2 1 x))
          ((1 / 2) * (2 * pderiv1 a 0 x * pderiv2 a 0 1 x + pderiv1 a 1 x * pderiv2 a 0 0 x +
            a x * pderiv3 a 0 0 1 x - 2 * pderiv3 a 0 2 1 x + a x * pderiv3 a 1 1 1 x))
      | 2 => walkerEvalSym7 j k
          ((1 / 4) * (2 * pderiv3 a 0 0 2 x + pderiv1 a 1 x * pderiv2 a 0 1 x))
          ((1 / 4) * (2 * pderiv3 a 0 1 2 x - pderiv1 a 0 x * pderiv2 a 0 1 x))
          ((1 / 4) * (2 * pderiv3 a 0 1 2 x - pderiv1 a 1 x * pderiv2 a 0 0 x +
            pderiv1 a 0 x * pderiv2 a 0 1 x + pderiv1 a 1 x * pderiv2 a 1 1 x))
          ((1 / 4) * (2 * pderiv3 a 1 1 2 x - pderiv1 a 1 x * pderiv2 a 0 1 x))
          ((1 / 2) * (3 * pderiv1 a 1 x * pderiv2 a 1 2 x + a x * pderiv3 a 0 0 2 x +
            pderiv1 a 2 x * pderiv2 a 1 1 x + a x * pderiv3 a 1 1 2 x - 2 * pderiv3 a 1 3 2 x -
            a x * pderiv1 a 1 x * pderiv2 a 0 1 x + pderiv1 a 3 x * pderiv2 a 0 1 x +
            a x * pderiv1 a 0 x * pderiv2 a 1 1 x - 2 * pderiv1 a 0 x * pderiv2 a 1 3 x +
            pderiv1 a 1 x * pderiv2 a 0 3 x))
          ((1 / 4) * (-4 * pderiv1 a 1 x * pderiv2 a 0 2 x - pderiv1 a 0 x * pderiv2 a 1 2 x +
            2 * pderiv3 a 0 3 2 x + 2 * pderiv3 a 1 2 2 x - 2 * pderiv1 a 2 x * pderiv2 a 0 1 x -
            a x * pderiv1 a 0 x * pderiv2 a 0 1 x + pderiv1 a 3 x * pderiv2 a 1 1 x +
            pderiv1 a 0 x * pderiv2 a 0 3 x + a x * pderiv1 a 1 x * pderiv2 a 0 0 x -
            pderiv1 a 3 x * pderiv2 a 0 0 x))
          ((1 / 2) * (2 * pderiv1 a 0 x * pderiv2 a 0 2 x + pderiv1 a 2 x * pderiv2 a 0 0 x +
            a x * pderiv3 a 0 0 2 x - 2 * pderiv3 a 0 2 2 x + a x * pderiv3 a 1 1 2 x -
            pderiv1 a 3 x * pderiv2 a 0 1 x))
      | _ => walkerEvalSym7 j k
          ((1 / 4) * (2 * pderiv3 a 0 0 3 x - pderiv1 a 0 x * pderiv2 a 0 1 x))
          ((1 / 4) * (2 * pderiv3 a 0 1 3 x - pderiv1 a 0 x * pderiv2 a 1 1 x +
            pderiv1 a 0 x * pderiv2 a 0 0 x + pderiv1 a 1 x * pderiv2 a 0 1 x))
          ((1 / 4) * (2 * pderiv3 a 0 1 3 x - pderiv1 a 1 x * pderiv2 a 0 1 x))
          ((1 / 4) * (2 * pderiv3 a 1 1 3 x + pderiv1 a 0 x * pderiv2 a 0 1 x))
          ((1 / 2) * (2 * pderiv1 a 1 x * pderiv2 a 1 3 x + a x * pderiv3 a 0 0 3 x +
            pderiv1 a 3 x * pderiv2 a 1 1 x + a x * pderiv3 a 1 1 3 x -
            2 * pderiv3 a 1 3 3 x - pderiv1 a 2 x * pderiv2 a 0 1 x))
          ((1 / 4) * (-pderiv1 a 1 x * pderiv2 a 0 3 x - 4 * pderiv1 a 0 x * pderiv2 a 1 3 x +
            2 * pderiv3 a 0 3 3 x + 2 * pderiv3 a 1 2 3 x - 2 * pderiv1 a 3 x * pderiv2 a 0 1 x -
            pderiv1 a 2 x * pderiv2 a 1 1 x + pderiv1 a 2 x * pderiv2 a 0 0 x -
            a x * pderiv1 a 1 x * pderiv2 a 0 1 x + a x * pderiv1 a 0 x * pderiv2 a 1 1 x +
            pderiv1 a 1 x * pderiv2 a 1 2 x))
          ((1 / 2) * (3 * pderiv1 a 0 x * pderiv2 a 0 3 x + pderiv1 a 3 x * pderiv2 a 0 0 x +
            a x * pderiv3 a 0 0 3 x - 2 * pderiv3 a 0 2 3 x + a x * pderiv3 a 1 1 3 x -
            a x * pderiv1 a 0 x * pderiv2 a 0 1 x + pderiv1 a 2 x * pderiv2 a 0 1 x +
            pderiv1 a 0 x * pderiv2 a 1 2 x + a x * pderiv1 a 1 x * pderiv2 a 0 0 x -
            2 * pderiv1 a 1 x * pderiv2 a 0 2 x)) := by rfl

/-- Symmetry of `walkerDerivRicciEntry` in its Ricci indices $(j, k)$. -/
theorem walkerDerivRicciEntry_comm (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (i j k : Fin 4) :
    walkerDerivRicciEntry a x i j k = walkerDerivRicciEntry a x i k j := by
  revert i; refine forall_fin4 ?_ ?_ ?_ ?_ <;> exact walkerEvalSym7_comm j k _ _ _ _ _ _ _

/-- Vanishing of `walkerDerivRicciEntry` on the parallel null block $j, k \in \{0, 1\}$. -/
theorem walkerDerivRicciEntry_null_block (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (i j k : Fin 4)
    (hj : j.val < 2) (hk : k.val < 2) :
    walkerDerivRicciEntry a x i j k = 0 := by
  revert i; refine forall_fin4 ?_ ?_ ?_ ?_ <;> exact walkerEvalSym7_null j k hj hk _ _ _ _ _ _ _

@[simp, grind =] theorem walkerDerivRicciEntry_i_0_0 (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (i : Fin 4) : walkerDerivRicciEntry a x i 0 0 = 0 :=
  walkerDerivRicciEntry_null_block a x i 0 0 (by decide) (by decide)

@[simp, grind =] theorem walkerDerivRicciEntry_i_0_1 (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (i : Fin 4) : walkerDerivRicciEntry a x i 0 1 = 0 :=
  walkerDerivRicciEntry_null_block a x i 0 1 (by decide) (by decide)

@[simp, grind =] theorem walkerDerivRicciEntry_i_1_0 (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (i : Fin 4) : walkerDerivRicciEntry a x i 1 0 = 0 :=
  walkerDerivRicciEntry_null_block a x i 1 0 (by decide) (by decide)

@[simp, grind =] theorem walkerDerivRicciEntry_i_1_1 (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (i : Fin 4) : walkerDerivRicciEntry a x i 1 1 = 0 :=
  walkerDerivRicciEntry_null_block a x i 1 1 (by decide) (by decide)

/-! ### 3. Master coordinate theorem and smoothness of `walkerDerivRicciEntry` -/

private theorem diffAt_add {f g : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ f y + g y) x := hf.add hg
private theorem diffAt_sub {f g : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ f y - g y) x := hf.sub hg
private theorem diffAt_mul {f g : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ f y * g y) x := hf.mul hg
private theorem diffAt_neg {f : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℝ (fun y ↦ -f y) x := hf.neg

private theorem ricciTensor_1_0 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.ricciTensor x
      (coordField O 1 x) (coordField O 0 x) = 0 := by
  rw [ricciTensor_walkerMetric_comm, ricciTensor_0_1]
private theorem ricciTensor_2_0 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.ricciTensor x
      (coordField O 2 x) (coordField O 0 x) = (1 / 2) * pderiv2 a 0 0 x.1 := by
  rw [ricciTensor_walkerMetric_comm, ricciTensor_0_2]
private theorem ricciTensor_3_0 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.ricciTensor x
      (coordField O 3 x) (coordField O 0 x) = (1 / 2) * pderiv2 a 0 1 x.1 := by
  rw [ricciTensor_walkerMetric_comm, ricciTensor_0_3]
private theorem ricciTensor_2_1 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.ricciTensor x
      (coordField O 2 x) (coordField O 1 x) = (1 / 2) * pderiv2 a 0 1 x.1 := by
  rw [ricciTensor_walkerMetric_comm, ricciTensor_1_2]
private theorem ricciTensor_3_1 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.ricciTensor x
      (coordField O 3 x) (coordField O 1 x) = (1 / 2) * pderiv2 a 1 1 x.1 := by
  rw [ricciTensor_walkerMetric_comm, ricciTensor_1_3]
private theorem ricciTensor_3_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.ricciTensor x
      (coordField O 3 x) (coordField O 2 x) =
      (1 / 2) * (-pderiv1 a 0 x.1 * pderiv1 a 1 x.1 + pderiv2 a 0 3 x.1 + pderiv2 a 1 2 x.1) := by
  rw [ricciTensor_walkerMetric_comm, ricciTensor_2_3]

private theorem pderiv1_ricci_2_2 {O : Opens (Fin 4 → ℝ)} {a : (Fin 4 → ℝ) → ℝ}
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i : Fin 4) :
    pderiv1 (fun y ↦ (1 / 2) * (pderiv1 a 1 y ^ 2 + a y * pderiv2 a 0 0 y +
        a y * pderiv2 a 1 1 y - 2 * pderiv2 a 1 3 y)) i x.1 =
      (1 / 2) * (2 * pderiv1 a 1 x.1 * pderiv2 a 1 i x.1 +
        pderiv1 a i x.1 * pderiv2 a 0 0 x.1 + a x.1 * pderiv3 a 0 0 i x.1 +
        pderiv1 a i x.1 * pderiv2 a 1 1 x.1 + a x.1 * pderiv3 a 1 1 i x.1 -
        2 * pderiv3 a 1 3 i x.1) := by
  have had := differentiableAt_of_contDiffOn O.isOpen ha x.2
  have ha1 := differentiableAt_pderiv1 O.isOpen ha x.2 1
  have ha00 := differentiableAt_pderiv2 O.isOpen ha x.2 0 0
  have ha11 := differentiableAt_pderiv2 O.isOpen ha x.2 1 1
  have ha13 := differentiableAt_pderiv2 O.isOpen ha x.2 1 3
  have hsq : (fun y ↦ pderiv1 a 1 y ^ 2) = fun y ↦ pderiv1 a 1 y * pderiv1 a 1 y :=
    funext fun y ↦ sq (pderiv1 a 1 y)
  have hd_sq : DifferentiableAt ℝ (fun y ↦ pderiv1 a 1 y ^ 2) x.1 := ha1.pow 2
  have hd_m3 : DifferentiableAt ℝ (fun y ↦ 2 * pderiv2 a 1 3 y) x.1 := ha13.const_mul 2
  rw [pderiv1_smul,
    pderiv1_sub (diffAt_add (diffAt_add hd_sq (diffAt_mul had ha00)) (diffAt_mul had ha11)) hd_m3,
    pderiv1_add (diffAt_add hd_sq (diffAt_mul had ha00)) (diffAt_mul had ha11),
    pderiv1_add hd_sq (diffAt_mul had ha00), hsq, pderiv1_mul ha1 ha1, pderiv1_mul had ha00,
    pderiv1_mul had ha11, pderiv1_smul, ← pderiv2_apply, ← pderiv3_apply, ← pderiv3_apply,
    ← pderiv3_apply]
  ring

private theorem pderiv1_ricci_2_3 {O : Opens (Fin 4 → ℝ)} {a : (Fin 4 → ℝ) → ℝ}
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i : Fin 4) :
    pderiv1 (fun y ↦ (1 / 2) * (-pderiv1 a 0 y * pderiv1 a 1 y + pderiv2 a 0 3 y +
        pderiv2 a 1 2 y)) i x.1 =
      (1 / 2) * (-pderiv2 a 0 i x.1 * pderiv1 a 1 x.1 -
        pderiv1 a 0 x.1 * pderiv2 a 1 i x.1 + pderiv3 a 0 3 i x.1 + pderiv3 a 1 2 i x.1) := by
  have ha0 := differentiableAt_pderiv1 O.isOpen ha x.2 0
  have ha1 := differentiableAt_pderiv1 O.isOpen ha x.2 1
  have ha03 := differentiableAt_pderiv2 O.isOpen ha x.2 0 3
  have ha12 := differentiableAt_pderiv2 O.isOpen ha x.2 1 2
  have hd_m := diffAt_mul (diffAt_neg ha0) ha1
  rw [pderiv1_smul, pderiv1_add (diffAt_add hd_m ha03) ha12, pderiv1_add hd_m ha03,
    pderiv1_mul (diffAt_neg ha0) ha1, pderiv1_neg, ← pderiv2_apply, ← pderiv2_apply,
    ← pderiv3_apply, ← pderiv3_apply]
  ring

private theorem pderiv1_ricci_3_3 {O : Opens (Fin 4 → ℝ)} {a : (Fin 4 → ℝ) → ℝ}
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i : Fin 4) :
    pderiv1 (fun y ↦ (1 / 2) * (pderiv1 a 0 y ^ 2 + a y * pderiv2 a 0 0 y -
        2 * pderiv2 a 0 2 y + a y * pderiv2 a 1 1 y)) i x.1 =
      (1 / 2) * (2 * pderiv1 a 0 x.1 * pderiv2 a 0 i x.1 +
        pderiv1 a i x.1 * pderiv2 a 0 0 x.1 + a x.1 * pderiv3 a 0 0 i x.1 -
        2 * pderiv3 a 0 2 i x.1 + pderiv1 a i x.1 * pderiv2 a 1 1 x.1 +
        a x.1 * pderiv3 a 1 1 i x.1) := by
  have had := differentiableAt_of_contDiffOn O.isOpen ha x.2
  have ha0 := differentiableAt_pderiv1 O.isOpen ha x.2 0
  have ha00 := differentiableAt_pderiv2 O.isOpen ha x.2 0 0
  have ha02 := differentiableAt_pderiv2 O.isOpen ha x.2 0 2
  have ha11 := differentiableAt_pderiv2 O.isOpen ha x.2 1 1
  have hsq : (fun y ↦ pderiv1 a 0 y ^ 2) = fun y ↦ pderiv1 a 0 y * pderiv1 a 0 y :=
    funext fun y ↦ sq (pderiv1 a 0 y)
  have hd_sq : DifferentiableAt ℝ (fun y ↦ pderiv1 a 0 y ^ 2) x.1 := ha0.pow 2
  have hd_m2 : DifferentiableAt ℝ (fun y ↦ 2 * pderiv2 a 0 2 y) x.1 := ha02.const_mul 2
  rw [pderiv1_smul,
    pderiv1_add (diffAt_sub (diffAt_add hd_sq (diffAt_mul had ha00)) hd_m2) (diffAt_mul had ha11),
    pderiv1_sub (diffAt_add hd_sq (diffAt_mul had ha00)) hd_m2,
    pderiv1_add hd_sq (diffAt_mul had ha00), hsq, pderiv1_mul ha0 ha0, pderiv1_mul had ha00,
    pderiv1_smul, pderiv1_mul had ha11, ← pderiv2_apply, ← pderiv3_apply, ← pderiv3_apply,
    ← pderiv3_apply]
  ring

private theorem ricci_null (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (y : O) (p q : Fin 4) (hp : p.val < 2) (hq : q.val < 2) :
    (walkerMetric O a ha).leviCivitaConnection.ricciTensor y
      (coordField O p y) (coordField O q y) = 0 := by
  revert hp hq; revert q; revert p
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> intro hp hq <;>
    first
    | exact ricciTensor_0_0 O a ha y
    | exact ricciTensor_0_1 O a ha y
    | exact ricciTensor_1_0 O a ha y
    | exact ricciTensor_1_1 O a ha y
    | omega

private theorem ricci_cov_null_left (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i j k : Fin 4) (hj : j.val < 2) (hk : k.val < 2) :
    (walkerMetric O a ha).leviCivitaConnection.ricciTensor x
        ((walkerMetric O a ha).leviCivitaConnection (coordField O j) x (coordField O i x))
        (coordField O k x) = 0 := by
  have h0 := ricci_null O a ha x 0 k (by decide) hk
  have h1 := ricci_null O a ha x 1 k (by decide) hk
  revert hj; revert i; revert j
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> intro hj <;> (try omega)
  · rw [leviCivita_coordField_0_0, map_zero, LinearMap.zero_apply]
  · rw [leviCivita_coordField_1_0, map_zero, LinearMap.zero_apply]
  · rw [leviCivita_coordField_2_0, map_smul, LinearMap.smul_apply, smul_eq_mul, h0, mul_zero]
  · rw [leviCivita_coordField_3_0, map_smul, LinearMap.smul_apply, smul_eq_mul, h1, mul_zero]
  · rw [leviCivita_coordField_0_1, map_zero, LinearMap.zero_apply]
  · rw [leviCivita_coordField_1_1, map_zero, LinearMap.zero_apply]
  · rw [leviCivita_coordField_2_1, map_smul, LinearMap.smul_apply, smul_eq_mul, h0, mul_zero]
  · rw [leviCivita_coordField_3_1, map_smul, LinearMap.smul_apply, smul_eq_mul, h1, mul_zero]

private theorem derivRicci_null_aux (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i j k : Fin 4) (hj : j.val < 2) (hk : k.val < 2) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
        (coordField O j x) (coordField O k x) (coordField O i x) = 0 := by
  rw [(walkerMetric O a ha).leviCivitaConnection.derivRicciTensor_apply
      (mdifferentiableAt_coordField O j x) (mdifferentiableAt_coordField O k x) (coordField O i x),
    show (fun y : O ↦ (walkerMetric O a ha).leviCivitaConnection.ricciTensor y
        (coordField O j y) (coordField O k y)) = fun _ ↦ (0 : ℝ) from
      funext fun y ↦ ricci_null O a ha y j k hj hk,
    mvfderiv_const, zero_apply, ricci_cov_null_left O a ha x i j k hj hk,
    ricciTensor_walkerMetric_comm O a ha x (coordField O j x),
    ricci_cov_null_left O a ha x i k j hk hj, sub_zero, sub_zero]

private theorem val_0 : (0 : Fin 4).val = 0 := rfl
private theorem val_1 : (1 : Fin 4).val = 1 := rfl
private theorem val_2 : (2 : Fin 4).val = 2 := rfl
private theorem val_3 : (3 : Fin 4).val = 3 := rfl

private theorem derivRicci_pair_0_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i : Fin 4) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
        (coordField O 0 x) (coordField O 2 x) (coordField O i x) =
      walkerDerivRicciEntry a x.1 i 0 2 := by
  rw [(walkerMetric O a ha).leviCivitaConnection.derivRicciTensor_apply
      (mdifferentiableAt_coordField O 0 x) (mdifferentiableAt_coordField O 2 x) (coordField O i x),
    funext fun y ↦ ricciTensor_0_2 O a ha y, mvfderiv_comp_subtype_coordField O
      ((differentiableAt_pderiv2 O.isOpen ha x.2 0 0).const_mul (1 / 2)) i,
    pderiv1_smul, ← pderiv3_apply]
  revert i; refine forall_fin4 ?_ ?_ ?_ ?_
  all_goals
    dsimp only [walkerDerivRicciEntry, walkerEvalSym7, val_0, val_1, val_2, val_3]
    simp only [leviCivita_coordField_0_0, leviCivita_coordField_0_2, leviCivita_coordField_1_0,
      leviCivita_coordField_1_2, leviCivita_coordField_2_0, leviCivita_coordField_2_2,
      leviCivita_coordField_3_0, leviCivita_coordField_3_2, map_zero, map_add, map_sub,
      map_smul, LinearMap.zero_apply, LinearMap.smul_apply, smul_eq_mul, ricciTensor_0_0,
      ricciTensor_0_1, ricciTensor_0_2, ricciTensor_0_3, ricciTensor_1_2]
    ring

private theorem derivRicci_pair_0_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i : Fin 4) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
        (coordField O 0 x) (coordField O 3 x) (coordField O i x) =
      walkerDerivRicciEntry a x.1 i 0 3 := by
  rw [(walkerMetric O a ha).leviCivitaConnection.derivRicciTensor_apply
      (mdifferentiableAt_coordField O 0 x) (mdifferentiableAt_coordField O 3 x) (coordField O i x),
    funext fun y ↦ ricciTensor_0_3 O a ha y, mvfderiv_comp_subtype_coordField O
      ((differentiableAt_pderiv2 O.isOpen ha x.2 0 1).const_mul (1 / 2)) i,
    pderiv1_smul, ← pderiv3_apply]
  revert i; refine forall_fin4 ?_ ?_ ?_ ?_
  all_goals
    dsimp only [walkerDerivRicciEntry, walkerEvalSym7, val_0, val_1, val_2, val_3]
    simp only [leviCivita_coordField_0_0, leviCivita_coordField_0_3, leviCivita_coordField_1_0,
      leviCivita_coordField_1_3, leviCivita_coordField_2_0, leviCivita_coordField_2_3,
      leviCivita_coordField_3_0, leviCivita_coordField_3_3, map_zero, map_add, map_sub,
      map_smul, LinearMap.zero_apply, LinearMap.smul_apply, smul_eq_mul, ricciTensor_0_0,
      ricciTensor_0_1, ricciTensor_0_2, ricciTensor_0_3, ricciTensor_1_3]
    ring

private theorem derivRicci_pair_1_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i : Fin 4) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
        (coordField O 1 x) (coordField O 2 x) (coordField O i x) =
      walkerDerivRicciEntry a x.1 i 1 2 := by
  rw [(walkerMetric O a ha).leviCivitaConnection.derivRicciTensor_apply
      (mdifferentiableAt_coordField O 1 x) (mdifferentiableAt_coordField O 2 x) (coordField O i x),
    funext fun y ↦ ricciTensor_1_2 O a ha y, mvfderiv_comp_subtype_coordField O
      ((differentiableAt_pderiv2 O.isOpen ha x.2 0 1).const_mul (1 / 2)) i,
    pderiv1_smul, ← pderiv3_apply]
  revert i; refine forall_fin4 ?_ ?_ ?_ ?_
  · rw [pderiv3_swap_second_third O.isOpen ha x.2 0 1 0]
    dsimp only [walkerDerivRicciEntry, walkerEvalSym7, val_0, val_1, val_2]
    simp only [leviCivita_coordField_0_1, leviCivita_coordField_0_2, map_zero, map_smul,
      LinearMap.zero_apply, smul_eq_mul, ricciTensor_1_0]
    ring
  all_goals
    dsimp only [walkerDerivRicciEntry, walkerEvalSym7, val_1, val_2, val_3]
    simp only [leviCivita_coordField_1_1, leviCivita_coordField_1_2, leviCivita_coordField_2_1,
      leviCivita_coordField_2_2, leviCivita_coordField_3_1, leviCivita_coordField_3_2, map_zero,
      map_add, map_sub, map_smul, LinearMap.zero_apply, LinearMap.smul_apply, smul_eq_mul,
      ricciTensor_0_2, ricciTensor_1_0, ricciTensor_1_1, ricciTensor_1_2, ricciTensor_1_3]
    ring

private theorem derivRicci_pair_1_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i : Fin 4) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
        (coordField O 1 x) (coordField O 3 x) (coordField O i x) =
      walkerDerivRicciEntry a x.1 i 1 3 := by
  rw [(walkerMetric O a ha).leviCivitaConnection.derivRicciTensor_apply
      (mdifferentiableAt_coordField O 1 x) (mdifferentiableAt_coordField O 3 x) (coordField O i x),
    funext fun y ↦ ricciTensor_1_3 O a ha y, mvfderiv_comp_subtype_coordField O
      ((differentiableAt_pderiv2 O.isOpen ha x.2 1 1).const_mul (1 / 2)) i,
    pderiv1_smul, ← pderiv3_apply]
  revert i; refine forall_fin4 ?_ ?_ ?_ ?_
  · rw [pderiv3_swap_first_third O.isOpen ha x.2 1 1 0]
    dsimp only [walkerDerivRicciEntry, walkerEvalSym7, val_0, val_1, val_3]
    simp only [leviCivita_coordField_0_1, leviCivita_coordField_0_3, map_zero, map_smul,
      LinearMap.zero_apply, smul_eq_mul, ricciTensor_1_1]
    ring
  all_goals
    dsimp only [walkerDerivRicciEntry, walkerEvalSym7, val_1, val_2, val_3]
    simp only [leviCivita_coordField_1_1, leviCivita_coordField_1_3, leviCivita_coordField_2_1,
      leviCivita_coordField_2_3, leviCivita_coordField_3_1, leviCivita_coordField_3_3, map_zero,
      map_add, map_sub, map_smul, LinearMap.zero_apply, LinearMap.smul_apply, smul_eq_mul,
      ricciTensor_0_3, ricciTensor_1_0, ricciTensor_1_1, ricciTensor_1_2, ricciTensor_1_3]
    ring

private theorem derivRicci_pair_2_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i : Fin 4) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
        (coordField O 2 x) (coordField O 2 x) (coordField O i x) =
      walkerDerivRicciEntry a x.1 i 2 2 := by
  have hd : DifferentiableAt ℝ (fun z ↦ (1 / 2) * (pderiv1 a 1 z ^ 2 + a z * pderiv2 a 0 0 z +
      a z * pderiv2 a 1 1 z - 2 * pderiv2 a 1 3 z)) x.1 :=
    (((((differentiableAt_pderiv1 O.isOpen ha x.2 1).pow 2).add
      ((differentiableAt_of_contDiffOn O.isOpen ha x.2).mul
        (differentiableAt_pderiv2 O.isOpen ha x.2 0 0))).add
      ((differentiableAt_of_contDiffOn O.isOpen ha x.2).mul
        (differentiableAt_pderiv2 O.isOpen ha x.2 1 1))).sub
      ((differentiableAt_pderiv2 O.isOpen ha x.2 1 3).const_mul 2)).const_mul (1 / 2)
  rw [(walkerMetric O a ha).leviCivitaConnection.derivRicciTensor_apply
      (mdifferentiableAt_coordField O 2 x) (mdifferentiableAt_coordField O 2 x) (coordField O i x),
    funext fun y ↦ ricciTensor_2_2 O a ha y, mvfderiv_comp_subtype_coordField O hd i,
    pderiv1_ricci_2_2 ha x i]
  revert i; refine forall_fin4 ?_ ?_ ?_ ?_
  · rw [pderiv2_comm O.isOpen ha x.2 1 0]
    dsimp only [walkerDerivRicciEntry, walkerEvalSym7, val_0, val_2]
    simp only [leviCivita_coordField_0_2, map_smul, LinearMap.smul_apply, smul_eq_mul,
      ricciTensor_0_2, ricciTensor_2_0]; ring
  all_goals
    dsimp only [walkerDerivRicciEntry, walkerEvalSym7, val_1, val_2, val_3]
    simp only [leviCivita_coordField_1_2, leviCivita_coordField_2_2, leviCivita_coordField_3_2,
      map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, ricciTensor_0_2, ricciTensor_1_2, ricciTensor_2_0, ricciTensor_2_1,
      ricciTensor_2_2, ricciTensor_2_3, ricciTensor_3_2]; ring

private theorem derivRicci_pair_2_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i : Fin 4) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
        (coordField O 2 x) (coordField O 3 x) (coordField O i x) =
      walkerDerivRicciEntry a x.1 i 2 3 := by
  have hd : DifferentiableAt ℝ (fun z ↦ (1 / 2) * (-pderiv1 a 0 z * pderiv1 a 1 z +
      pderiv2 a 0 3 z + pderiv2 a 1 2 z)) x.1 :=
    ((((differentiableAt_pderiv1 O.isOpen ha x.2 0).neg.mul
      (differentiableAt_pderiv1 O.isOpen ha x.2 1)).add
      (differentiableAt_pderiv2 O.isOpen ha x.2 0 3)).add
      (differentiableAt_pderiv2 O.isOpen ha x.2 1 2)).const_mul (1 / 2)
  rw [(walkerMetric O a ha).leviCivitaConnection.derivRicciTensor_apply
      (mdifferentiableAt_coordField O 2 x) (mdifferentiableAt_coordField O 3 x) (coordField O i x),
    funext fun y ↦ ricciTensor_2_3 O a ha y, mvfderiv_comp_subtype_coordField O hd i,
    pderiv1_ricci_2_3 ha x i]
  revert i; refine forall_fin4 ?_ ?_ ?_ ?_
  · rw [pderiv2_comm O.isOpen ha x.2 1 0]
    dsimp only [walkerDerivRicciEntry, walkerEvalSym7, val_0, val_2, val_3]
    simp only [leviCivita_coordField_0_2, leviCivita_coordField_0_3, map_smul,
      LinearMap.smul_apply, smul_eq_mul, ricciTensor_0_3, ricciTensor_2_1]; ring
  all_goals
    dsimp only [walkerDerivRicciEntry, walkerEvalSym7, val_1, val_2, val_3]
    simp only [leviCivita_coordField_1_2, leviCivita_coordField_1_3, leviCivita_coordField_2_2,
      leviCivita_coordField_2_3, leviCivita_coordField_3_2, leviCivita_coordField_3_3, map_add,
      map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, ricciTensor_0_3, ricciTensor_1_3, ricciTensor_2_0, ricciTensor_2_1,
      ricciTensor_2_2, ricciTensor_2_3, ricciTensor_3_3]; ring

private theorem derivRicci_pair_3_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i : Fin 4) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
        (coordField O 3 x) (coordField O 3 x) (coordField O i x) =
      walkerDerivRicciEntry a x.1 i 3 3 := by
  have hd : DifferentiableAt ℝ (fun z ↦ (1 / 2) * (pderiv1 a 0 z ^ 2 + a z * pderiv2 a 0 0 z -
      2 * pderiv2 a 0 2 z + a z * pderiv2 a 1 1 z)) x.1 :=
    (((((differentiableAt_pderiv1 O.isOpen ha x.2 0).pow 2).add
      ((differentiableAt_of_contDiffOn O.isOpen ha x.2).mul
        (differentiableAt_pderiv2 O.isOpen ha x.2 0 0))).sub
      ((differentiableAt_pderiv2 O.isOpen ha x.2 0 2).const_mul 2)).add
      ((differentiableAt_of_contDiffOn O.isOpen ha x.2).mul
        (differentiableAt_pderiv2 O.isOpen ha x.2 1 1))).const_mul (1 / 2)
  rw [(walkerMetric O a ha).leviCivitaConnection.derivRicciTensor_apply
      (mdifferentiableAt_coordField O 3 x) (mdifferentiableAt_coordField O 3 x) (coordField O i x),
    funext fun y ↦ ricciTensor_3_3 O a ha y, mvfderiv_comp_subtype_coordField O hd i,
    pderiv1_ricci_3_3 ha x i]
  revert i; refine forall_fin4 ?_ ?_ ?_ ?_
  · rw [pderiv3_swap_first_third O.isOpen ha x.2 1 1 0]
    dsimp only [walkerDerivRicciEntry, walkerEvalSym7, val_0, val_3]
    simp only [leviCivita_coordField_0_3, map_smul, LinearMap.smul_apply, smul_eq_mul,
      ricciTensor_1_3, ricciTensor_3_1]; ring
  all_goals
    dsimp only [walkerDerivRicciEntry, walkerEvalSym7, val_1, val_2, val_3]
    simp only [leviCivita_coordField_1_3, leviCivita_coordField_2_3, leviCivita_coordField_3_3,
      map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, ricciTensor_0_3, ricciTensor_1_3, ricciTensor_2_3, ricciTensor_3_0,
      ricciTensor_3_1, ricciTensor_3_2, ricciTensor_3_3]; ring

private theorem derivRicci_le (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i j k : Fin 4) (hjk : j ≤ k) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
        (coordField O j x) (coordField O k x) (coordField O i x) =
      walkerDerivRicciEntry a x.1 i j k := by
  revert hjk; revert k; revert j
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> intro hjk <;> (try omega)
  · rw [derivRicci_null_aux O a ha x i 0 0 (by decide) (by decide), walkerDerivRicciEntry_i_0_0]
  · rw [derivRicci_null_aux O a ha x i 0 1 (by decide) (by decide), walkerDerivRicciEntry_i_0_1]
  · exact derivRicci_pair_0_2 O a ha x i
  · exact derivRicci_pair_0_3 O a ha x i
  · rw [derivRicci_null_aux O a ha x i 1 1 (by decide) (by decide), walkerDerivRicciEntry_i_1_1]
  · exact derivRicci_pair_1_2 O a ha x i
  · exact derivRicci_pair_1_3 O a ha x i
  · exact derivRicci_pair_2_2 O a ha x i
  · exact derivRicci_pair_2_3 O a ha x i
  · exact derivRicci_pair_3_3 O a ha x i

/-- **Master coordinate theorem for $\nabla \rho$ of `walkerMetric`**:
$(\nabla_{\partial_i} \rho)(\partial_j, \partial_k) =
\mathrm{walkerDerivRicciEntry}\,a\,x\,i\,j\,k$ for all $i, j, k \in \mathrm{Fin}\,4$. -/
theorem derivRicciTensor_walkerMetric_coordField (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) (x : O) (i j k : Fin 4) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
        (coordField O j x) (coordField O k x) (coordField O i x) =
      walkerDerivRicciEntry a x.1 i j k := by
  rcases le_total j k with hjk | hkj
  · exact derivRicci_le O a ha x i j k hjk
  · rw [derivRicciTensor_leviCivita_comm (walkerMetric O a ha) x (coordField O j x)
        (coordField O k x) (coordField O i x), walkerDerivRicciEntry_comm a x.1 i j k]
    exact derivRicci_le O a ha x i k j hkj

private theorem derivRicciTensor_congr_metric
    {O : Opens (Fin 4 → ℝ)} {g₁ g₂ : TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := O)} (h : g₁ = g₂) :
    g₁.leviCivitaConnection.derivRicciTensor = g₂.leviCivitaConnection.derivRicciTensor := by
  subst h; rfl

/-- Coordinate evaluation of `derivRicciTensor` on the global Walker metric
`walkerMetricUniv a ha`. -/
theorem derivRicciTensor_walkerMetricUniv_coordField (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiff ℝ ∞ a) (x : (⊤ : Opens (Fin 4 → ℝ))) (i j k : Fin 4) :
    (walkerMetricUniv a ha).leviCivitaConnection.derivRicciTensor x
        (coordField ⊤ j x) (coordField ⊤ k x) (coordField ⊤ i x) =
      walkerDerivRicciEntry a x.1 i j k := by
  rw [derivRicciTensor_congr_metric (walkerMetricUniv_def a ha)]
  exact derivRicciTensor_walkerMetric_coordField ⊤ a ha.contDiffOn x i j k

/-- Smoothness of `walkerDerivRicciEntry` on any open set $s$ where $a$ is smooth. -/
theorem contDiffOn_walkerDerivRicciEntry {a : (Fin 4 → ℝ) → ℝ} {s : Set (Fin 4 → ℝ)}
    (hs : IsOpen s) (ha : ContDiffOn ℝ ∞ a s) (i j k : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ walkerDerivRicciEntry a x i j k) s := by
  let O : Opens (Fin 4 → ℝ) := ⟨s, hs⟩
  have h1 := ContDiffOn.pderiv1 hs (contDiffOn_walkerRicciEntry hs ha j k) i
  have h2 : ContDiffOn ℝ ∞
      (fun x ↦ ∑ m : Fin 4, walkerChristoffel a x i j m * walkerRicciEntry a x m k) s :=
    ContDiffOn.sum fun m _ ↦
      (contDiffOn_walkerChristoffel hs ha i j m).mul (contDiffOn_walkerRicciEntry hs ha m k)
  have h3 : ContDiffOn ℝ ∞
      (fun x ↦ ∑ m : Fin 4, walkerChristoffel a x i k m * walkerRicciEntry a x j m) s :=
    ContDiffOn.sum fun m _ ↦
      (contDiffOn_walkerChristoffel hs ha i k m).mul (contDiffOn_walkerRicciEntry hs ha j m)
  refine ((h1.sub h2).sub h3).congr fun x hx ↦ ?_
  let p : O := ⟨x, hx⟩
  exact (derivRicciTensor_walkerMetric_coordField O a ha p i j k).symm.trans
    (derivRicciTensor_walkerMetric_eq_christoffel O a ha p i j k)

/-- Differentiability of `walkerDerivRicciEntry` at any point of an open set where $a$ is
smooth. -/
theorem differentiableAt_walkerDerivRicciEntry {a : (Fin 4 → ℝ) → ℝ} {s : Set (Fin 4 → ℝ)}
    (hs : IsOpen s) (ha : ContDiffOn ℝ ∞ a s) {x : Fin 4 → ℝ} (hx : x ∈ s) (i j k : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ walkerDerivRicciEntry a y i j k) x :=
  differentiableAt_of_contDiffOn hs (contDiffOn_walkerDerivRicciEntry hs ha i j k) hx

/-! ### 4. Null-block vanishing, all 24 displayed components, and 4 omitted components -/

/-- Vanishing of $(\nabla_{\partial_i} \rho)_{jk} = 0$ whenever $j, k \in \{0, 1\}$ lie in the
parallel null distribution $\{\partial_1, \partial_2\}$. -/
theorem derivRicciTensor_null_block (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i j k : Fin 4) (hj : j.val < 2) (hk : k.val < 2) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
        (coordField O j x) (coordField O k x) (coordField O i x) = 0 := by
  rw [derivRicciTensor_walkerMetric_coordField, walkerDerivRicciEntry_null_block a x.1 i j k hj hk]

/-- Null-block component $(\nabla_{\partial_{i+1}} \rho)_{11} = 0$ for all $i : \mathrm{Fin}\,4$. -/
theorem derivRicciTensor_i_0_0 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i : Fin 4) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 0 x) (coordField O 0 x) (coordField O i x) = 0 :=
  derivRicciTensor_null_block O a ha x i 0 0 (by decide) (by decide)

/-- Null-block component $(\nabla_{\partial_{i+1}} \rho)_{12} = 0$ for all $i : \mathrm{Fin}\,4$. -/
theorem derivRicciTensor_i_0_1 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i : Fin 4) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 0 x) (coordField O 1 x) (coordField O i x) = 0 :=
  derivRicciTensor_null_block O a ha x i 0 1 (by decide) (by decide)

/-- Null-block component $(\nabla_{\partial_{i+1}} \rho)_{21} = 0$ for all $i : \mathrm{Fin}\,4$. -/
theorem derivRicciTensor_i_1_0 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i : Fin 4) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 1 x) (coordField O 0 x) (coordField O i x) = 0 :=
  derivRicciTensor_null_block O a ha x i 1 0 (by decide) (by decide)

/-- Null-block component $(\nabla_{\partial_{i+1}} \rho)_{22} = 0$ for all $i : \mathrm{Fin}\,4$. -/
theorem derivRicciTensor_i_1_1 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i : Fin 4) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 1 x) (coordField O 1 x) (coordField O i x) = 0 :=
  derivRicciTensor_null_block O a ha x i 1 1 (by decide) (by decide)

/-- Component $(\nabla_{\partial_1} \rho)_{13} = \frac{1}{2} a_{111}$. -/
theorem derivRicciTensor_0_0_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 0 x) (coordField O 2 x) (coordField O 0 x) = (1 / 2) * pderiv3 a 0 0 0 x.1 :=
  derivRicciTensor_walkerMetric_coordField O a ha x 0 0 2

/-- Component $(\nabla_{\partial_3} \rho)_{13} = \frac{1}{4}(2 a_{113} + a_2 a_{12})$. -/
theorem derivRicciTensor_2_0_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 0 x) (coordField O 2 x) (coordField O 2 x) =
      (1 / 4) * (2 * pderiv3 a 0 0 2 x.1 + pderiv1 a 1 x.1 * pderiv2 a 0 1 x.1) :=
  derivRicciTensor_walkerMetric_coordField O a ha x 2 0 2

/-- Component $(\nabla_{\partial_1} \rho)_{14} = \frac{1}{2} a_{121}$. -/
theorem derivRicciTensor_0_0_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 0 x) (coordField O 3 x) (coordField O 0 x) = (1 / 2) * pderiv3 a 0 1 0 x.1 :=
  derivRicciTensor_walkerMetric_coordField O a ha x 0 0 3

/-- Component $(\nabla_{\partial_4} \rho)_{13} = \frac{1}{4}(2 a_{114} - a_1 a_{12})$. -/
theorem derivRicciTensor_3_0_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 0 x) (coordField O 2 x) (coordField O 3 x) =
      (1 / 4) * (2 * pderiv3 a 0 0 3 x.1 - pderiv1 a 0 x.1 * pderiv2 a 0 1 x.1) :=
  derivRicciTensor_walkerMetric_coordField O a ha x 3 0 2

/-- Component $(\nabla_{\partial_3} \rho)_{14} = \frac{1}{4}(2 a_{123} - a_1 a_{12})$. -/
theorem derivRicciTensor_2_0_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 0 x) (coordField O 3 x) (coordField O 2 x) =
      (1 / 4) * (2 * pderiv3 a 0 1 2 x.1 - pderiv1 a 0 x.1 * pderiv2 a 0 1 x.1) :=
  derivRicciTensor_walkerMetric_coordField O a ha x 2 0 3

/-- Component $(\nabla_{\partial_4} \rho)_{14} =
\frac{1}{4}(2 a_{124} - a_1 a_{22} + a_1 a_{11} + a_2 a_{12})$. -/
theorem derivRicciTensor_3_0_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 0 x) (coordField O 3 x) (coordField O 3 x) =
      (1 / 4) * (2 * pderiv3 a 0 1 3 x.1 - pderiv1 a 0 x.1 * pderiv2 a 1 1 x.1 +
        pderiv1 a 0 x.1 * pderiv2 a 0 0 x.1 + pderiv1 a 1 x.1 * pderiv2 a 0 1 x.1) :=
  derivRicciTensor_walkerMetric_coordField O a ha x 3 0 3

/-- Component $(\nabla_{\partial_3} \rho)_{23} =
\frac{1}{4}(2 a_{123} - a_2 a_{11} + a_1 a_{12} + a_2 a_{22})$. -/
theorem derivRicciTensor_2_1_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 1 x) (coordField O 2 x) (coordField O 2 x) =
      (1 / 4) * (2 * pderiv3 a 0 1 2 x.1 - pderiv1 a 1 x.1 * pderiv2 a 0 0 x.1 +
        pderiv1 a 0 x.1 * pderiv2 a 0 1 x.1 + pderiv1 a 1 x.1 * pderiv2 a 1 1 x.1) :=
  derivRicciTensor_walkerMetric_coordField O a ha x 2 1 2

/-- Component $(\nabla_{\partial_1} \rho)_{24} = \frac{1}{2} a_{122}$. -/
theorem derivRicciTensor_0_1_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 1 x) (coordField O 3 x) (coordField O 0 x) = (1 / 2) * pderiv3 a 0 1 1 x.1 :=
  derivRicciTensor_walkerMetric_coordField O a ha x 0 1 3

/-- Component $(\nabla_{\partial_2} \rho)_{24} = \frac{1}{2} a_{222}$. -/
theorem derivRicciTensor_1_1_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 1 x) (coordField O 3 x) (coordField O 1 x) = (1 / 2) * pderiv3 a 1 1 1 x.1 :=
  derivRicciTensor_walkerMetric_coordField O a ha x 1 1 3

/-- Component $(\nabla_{\partial_3} \rho)_{24} = \frac{1}{4}(2 a_{223} - a_2 a_{12})$. -/
theorem derivRicciTensor_2_1_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 1 x) (coordField O 3 x) (coordField O 2 x) =
      (1 / 4) * (2 * pderiv3 a 1 1 2 x.1 - pderiv1 a 1 x.1 * pderiv2 a 0 1 x.1) :=
  derivRicciTensor_walkerMetric_coordField O a ha x 2 1 3

/-- Component $(\nabla_{\partial_4} \rho)_{24} = \frac{1}{4}(2 a_{224} + a_1 a_{12})$. -/
theorem derivRicciTensor_3_1_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 1 x) (coordField O 3 x) (coordField O 3 x) =
      (1 / 4) * (2 * pderiv3 a 1 1 3 x.1 + pderiv1 a 0 x.1 * pderiv2 a 0 1 x.1) :=
  derivRicciTensor_walkerMetric_coordField O a ha x 3 1 3

/-- Component $(\nabla_{\partial_4} \rho)_{23} = \frac{1}{4}(2 a_{124} - a_2 a_{12})$. -/
theorem derivRicciTensor_3_1_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 1 x) (coordField O 2 x) (coordField O 3 x) =
      (1 / 4) * (2 * pderiv3 a 0 1 3 x.1 - pderiv1 a 1 x.1 * pderiv2 a 0 1 x.1) :=
  derivRicciTensor_walkerMetric_coordField O a ha x 3 1 2

/-- Component $(\nabla_{\partial_1} \rho)_{33} =
\frac{1}{2}(2 a_2 a_{12} + a a_{111} + a_1 a_{22} + a a_{221} - 2 a_{241})$. -/
theorem derivRicciTensor_0_2_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 2 x) (coordField O 2 x) (coordField O 0 x) =
      (1 / 2) * (2 * pderiv1 a 1 x.1 * pderiv2 a 0 1 x.1 + a x.1 * pderiv3 a 0 0 0 x.1 +
        pderiv1 a 0 x.1 * pderiv2 a 1 1 x.1 + a x.1 * pderiv3 a 1 1 0 x.1 -
        2 * pderiv3 a 1 3 0 x.1) :=
  derivRicciTensor_walkerMetric_coordField O a ha x 0 2 2

/-- Component $(\nabla_{\partial_2} \rho)_{33} =
\frac{1}{2}(2 a_2 a_{22} + a a_{112} + a_2 a_{22} + a a_{222} - 2 a_{242})$. -/
theorem derivRicciTensor_1_2_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 2 x) (coordField O 2 x) (coordField O 1 x) =
      (1 / 2) * (2 * pderiv1 a 1 x.1 * pderiv2 a 1 1 x.1 + a x.1 * pderiv3 a 0 0 1 x.1 +
        pderiv1 a 1 x.1 * pderiv2 a 1 1 x.1 + a x.1 * pderiv3 a 1 1 1 x.1 -
        2 * pderiv3 a 1 3 1 x.1) :=
  derivRicciTensor_walkerMetric_coordField O a ha x 1 2 2

/-- Component $(\nabla_{\partial_3} \rho)_{33} =
\frac{1}{2}(3 a_2 a_{23} + a a_{113} + a_3 a_{22} + a a_{223} - 2 a_{243} - a a_2 a_{12} +
a_4 a_{12} + a a_1 a_{22} - 2 a_1 a_{24} + a_2 a_{14})$. -/
theorem derivRicciTensor_2_2_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 2 x) (coordField O 2 x) (coordField O 2 x) =
      (1 / 2) * (3 * pderiv1 a 1 x.1 * pderiv2 a 1 2 x.1 + a x.1 * pderiv3 a 0 0 2 x.1 +
        pderiv1 a 2 x.1 * pderiv2 a 1 1 x.1 + a x.1 * pderiv3 a 1 1 2 x.1 -
        2 * pderiv3 a 1 3 2 x.1 - a x.1 * pderiv1 a 1 x.1 * pderiv2 a 0 1 x.1 +
        pderiv1 a 3 x.1 * pderiv2 a 0 1 x.1 + a x.1 * pderiv1 a 0 x.1 * pderiv2 a 1 1 x.1 -
        2 * pderiv1 a 0 x.1 * pderiv2 a 1 3 x.1 + pderiv1 a 1 x.1 * pderiv2 a 0 3 x.1) :=
  derivRicciTensor_walkerMetric_coordField O a ha x 2 2 2

/-- Component $(\nabla_{\partial_4} \rho)_{33} =
\frac{1}{2}(2 a_2 a_{24} + a a_{114} + a_4 a_{22} + a a_{224} - 2 a_{244} - a_3 a_{12})$. -/
theorem derivRicciTensor_3_2_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 2 x) (coordField O 2 x) (coordField O 3 x) =
      (1 / 2) * (2 * pderiv1 a 1 x.1 * pderiv2 a 1 3 x.1 + a x.1 * pderiv3 a 0 0 3 x.1 +
        pderiv1 a 3 x.1 * pderiv2 a 1 1 x.1 + a x.1 * pderiv3 a 1 1 3 x.1 -
        2 * pderiv3 a 1 3 3 x.1 - pderiv1 a 2 x.1 * pderiv2 a 0 1 x.1) :=
  derivRicciTensor_walkerMetric_coordField O a ha x 3 2 2

/-- Component $(\nabla_{\partial_1} \rho)_{34} =
\frac{1}{2}(a_{141} + a_{231} - 2 a_1 a_{12} - a_2 a_{11})$. -/
theorem derivRicciTensor_0_2_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 2 x) (coordField O 3 x) (coordField O 0 x) =
      (1 / 2) * (pderiv3 a 0 3 0 x.1 + pderiv3 a 1 2 0 x.1 -
        2 * pderiv1 a 0 x.1 * pderiv2 a 0 1 x.1 - pderiv1 a 1 x.1 * pderiv2 a 0 0 x.1) :=
  derivRicciTensor_walkerMetric_coordField O a ha x 0 2 3

/-- Component $(\nabla_{\partial_2} \rho)_{34} =
\frac{1}{2}(-2 a_2 a_{12} - a_1 a_{22} + a_{142} + a_{232})$. -/
theorem derivRicciTensor_1_2_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 2 x) (coordField O 3 x) (coordField O 1 x) =
      (1 / 2) * (-2 * pderiv1 a 1 x.1 * pderiv2 a 0 1 x.1 -
        pderiv1 a 0 x.1 * pderiv2 a 1 1 x.1 + pderiv3 a 0 3 1 x.1 + pderiv3 a 1 2 1 x.1) :=
  derivRicciTensor_walkerMetric_coordField O a ha x 1 2 3

/-- Component $(\nabla_{\partial_3} \rho)_{34} =
\frac{1}{4}(-4 a_2 a_{13} - a_1 a_{23} + 2 a_{143} + 2 a_{233} - 2 a_3 a_{12} - a a_1 a_{12} +
a_4 a_{22} + a_1 a_{14} + a a_2 a_{11} - a_4 a_{11})$. -/
theorem derivRicciTensor_2_2_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 2 x) (coordField O 3 x) (coordField O 2 x) =
      (1 / 4) * (-4 * pderiv1 a 1 x.1 * pderiv2 a 0 2 x.1 -
        pderiv1 a 0 x.1 * pderiv2 a 1 2 x.1 + 2 * pderiv3 a 0 3 2 x.1 +
        2 * pderiv3 a 1 2 2 x.1 - 2 * pderiv1 a 2 x.1 * pderiv2 a 0 1 x.1 -
        a x.1 * pderiv1 a 0 x.1 * pderiv2 a 0 1 x.1 + pderiv1 a 3 x.1 * pderiv2 a 1 1 x.1 +
        pderiv1 a 0 x.1 * pderiv2 a 0 3 x.1 + a x.1 * pderiv1 a 1 x.1 * pderiv2 a 0 0 x.1 -
        pderiv1 a 3 x.1 * pderiv2 a 0 0 x.1) :=
  derivRicciTensor_walkerMetric_coordField O a ha x 2 2 3

/-- Component $(\nabla_{\partial_4} \rho)_{34} =
\frac{1}{4}(-a_2 a_{14} - 4 a_1 a_{24} + 2 a_{144} + 2 a_{234} - 2 a_4 a_{12} - a_3 a_{22} +
a_3 a_{11} - a a_2 a_{12} + a a_1 a_{22} + a_2 a_{23})$. -/
theorem derivRicciTensor_3_2_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 2 x) (coordField O 3 x) (coordField O 3 x) =
      (1 / 4) * (-pderiv1 a 1 x.1 * pderiv2 a 0 3 x.1 -
        4 * pderiv1 a 0 x.1 * pderiv2 a 1 3 x.1 + 2 * pderiv3 a 0 3 3 x.1 +
        2 * pderiv3 a 1 2 3 x.1 - 2 * pderiv1 a 3 x.1 * pderiv2 a 0 1 x.1 -
        pderiv1 a 2 x.1 * pderiv2 a 1 1 x.1 + pderiv1 a 2 x.1 * pderiv2 a 0 0 x.1 -
        a x.1 * pderiv1 a 1 x.1 * pderiv2 a 0 1 x.1 +
        a x.1 * pderiv1 a 0 x.1 * pderiv2 a 1 1 x.1 + pderiv1 a 1 x.1 * pderiv2 a 1 2 x.1) :=
  derivRicciTensor_walkerMetric_coordField O a ha x 3 2 3

/-- Component $(\nabla_{\partial_1} \rho)_{44} =
\frac{1}{2}(3 a_1 a_{11} + a a_{111} - 2 a_{131} + a a_{122})$. -/
theorem derivRicciTensor_0_3_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 3 x) (coordField O 3 x) (coordField O 0 x) =
      (1 / 2) * (3 * pderiv1 a 0 x.1 * pderiv2 a 0 0 x.1 + a x.1 * pderiv3 a 0 0 0 x.1 -
        2 * pderiv3 a 0 2 0 x.1 + a x.1 * pderiv3 a 0 1 1 x.1) :=
  derivRicciTensor_walkerMetric_coordField O a ha x 0 3 3

/-- Component $(\nabla_{\partial_2} \rho)_{44} =
\frac{1}{2}(2 a_1 a_{12} + a_2 a_{11} + a a_{112} - 2 a_{132} + a a_{222})$. -/
theorem derivRicciTensor_1_3_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 3 x) (coordField O 3 x) (coordField O 1 x) =
      (1 / 2) * (2 * pderiv1 a 0 x.1 * pderiv2 a 0 1 x.1 +
        pderiv1 a 1 x.1 * pderiv2 a 0 0 x.1 + a x.1 * pderiv3 a 0 0 1 x.1 -
        2 * pderiv3 a 0 2 1 x.1 + a x.1 * pderiv3 a 1 1 1 x.1) :=
  derivRicciTensor_walkerMetric_coordField O a ha x 1 3 3

/-- Component $(\nabla_{\partial_3} \rho)_{44} =
\frac{1}{2}(2 a_1 a_{13} + a_3 a_{11} + a a_{113} - 2 a_{133} + a a_{223} - a_4 a_{12})$. -/
theorem derivRicciTensor_2_3_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 3 x) (coordField O 3 x) (coordField O 2 x) =
      (1 / 2) * (2 * pderiv1 a 0 x.1 * pderiv2 a 0 2 x.1 +
        pderiv1 a 2 x.1 * pderiv2 a 0 0 x.1 + a x.1 * pderiv3 a 0 0 2 x.1 -
        2 * pderiv3 a 0 2 2 x.1 + a x.1 * pderiv3 a 1 1 2 x.1 -
        pderiv1 a 3 x.1 * pderiv2 a 0 1 x.1) :=
  derivRicciTensor_walkerMetric_coordField O a ha x 2 3 3

/-- Component $(\nabla_{\partial_4} \rho)_{44} =
\frac{1}{2}(3 a_1 a_{14} + a_4 a_{11} + a a_{114} - 2 a_{134} + a a_{224} - a a_1 a_{12} +
a_3 a_{12} + a_1 a_{23} + a a_2 a_{11} - 2 a_2 a_{13})$. -/
theorem derivRicciTensor_3_3_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 3 x) (coordField O 3 x) (coordField O 3 x) =
      (1 / 2) * (3 * pderiv1 a 0 x.1 * pderiv2 a 0 3 x.1 +
        pderiv1 a 3 x.1 * pderiv2 a 0 0 x.1 + a x.1 * pderiv3 a 0 0 3 x.1 -
        2 * pderiv3 a 0 2 3 x.1 + a x.1 * pderiv3 a 1 1 3 x.1 -
        a x.1 * pderiv1 a 0 x.1 * pderiv2 a 0 1 x.1 + pderiv1 a 2 x.1 * pderiv2 a 0 1 x.1 +
        pderiv1 a 0 x.1 * pderiv2 a 1 2 x.1 + a x.1 * pderiv1 a 1 x.1 * pderiv2 a 0 0 x.1 -
        2 * pderiv1 a 1 x.1 * pderiv2 a 0 2 x.1) :=
  derivRicciTensor_walkerMetric_coordField O a ha x 3 3 3

/-- Upper-triangular component $(\nabla_{\partial_1} \rho)_{23} = \frac{1}{2} a_{112}$. -/
theorem derivRicciTensor_0_1_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 1 x) (coordField O 2 x) (coordField O 0 x) = (1 / 2) * pderiv3 a 0 0 1 x.1 :=
  derivRicciTensor_walkerMetric_coordField O a ha x 0 1 2

/-- Upper-triangular component $(\nabla_{\partial_2} \rho)_{13} = \frac{1}{2} a_{112}$. -/
theorem derivRicciTensor_1_0_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 0 x) (coordField O 2 x) (coordField O 1 x) = (1 / 2) * pderiv3 a 0 0 1 x.1 :=
  derivRicciTensor_walkerMetric_coordField O a ha x 1 0 2

/-- Upper-triangular component $(\nabla_{\partial_2} \rho)_{14} = \frac{1}{2} a_{122}$. -/
theorem derivRicciTensor_1_0_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 0 x) (coordField O 3 x) (coordField O 1 x) = (1 / 2) * pderiv3 a 0 1 1 x.1 :=
  derivRicciTensor_walkerMetric_coordField O a ha x 1 0 3

/-- Upper-triangular component $(\nabla_{\partial_2} \rho)_{23} = \frac{1}{2} a_{122}$. -/
theorem derivRicciTensor_1_1_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
      (coordField O 1 x) (coordField O 2 x) (coordField O 1 x) = (1 / 2) * pderiv3 a 0 1 1 x.1 :=
  derivRicciTensor_walkerMetric_coordField O a ha x 1 1 2

/-! ### 5. Cubic polynomial witness for the four additional upper-triangular components -/

/-- Concrete smooth cubic defining function $a(x) = x_1^2 x_2 + x_1 x_2^2$ on $\mathbb{R}^4$
witnessing that the four upper-triangular covariant-Ricci components
$(\nabla_{\partial_1} \rho)_{23}$, $(\nabla_{\partial_2} \rho)_{13}$,
$(\nabla_{\partial_2} \rho)_{14}$, and $(\nabla_{\partial_2} \rho)_{23}$ all evaluate to $1 \neq 0$
at $x = 0$. -/
theorem derivRicciTensor_omitted_components_ne_zero_counterexample :
    let a : (Fin 4 → ℝ) → ℝ := fun x ↦ x 0 ^ 2 * x 1 + x 0 * x 1 ^ 2
    have ha : ContDiff ℝ ∞ a :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff.pow 2).mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff).add
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff.mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff.pow 2))
    let g := walkerMetricUniv a ha
    let x0 : (⊤ : Opens (Fin 4 → ℝ)) := ⟨0, trivial⟩
    g.leviCivitaConnection.derivRicciTensor x0
        (coordField ⊤ 1 x0) (coordField ⊤ 2 x0) (coordField ⊤ 0 x0) = 1 ∧
      g.leviCivitaConnection.derivRicciTensor x0
        (coordField ⊤ 0 x0) (coordField ⊤ 2 x0) (coordField ⊤ 1 x0) = 1 ∧
      g.leviCivitaConnection.derivRicciTensor x0
        (coordField ⊤ 0 x0) (coordField ⊤ 3 x0) (coordField ⊤ 1 x0) = 1 ∧
      g.leviCivitaConnection.derivRicciTensor x0
        (coordField ⊤ 1 x0) (coordField ⊤ 2 x0) (coordField ⊤ 1 x0) = 1 ∧
      g.leviCivitaConnection.derivRicciTensor x0
        (coordField ⊤ 1 x0) (coordField ⊤ 2 x0) (coordField ⊤ 0 x0) ≠ 0 ∧
      g.leviCivitaConnection.derivRicciTensor x0
        (coordField ⊤ 0 x0) (coordField ⊤ 2 x0) (coordField ⊤ 1 x0) ≠ 0 ∧
      g.leviCivitaConnection.derivRicciTensor x0
        (coordField ⊤ 0 x0) (coordField ⊤ 3 x0) (coordField ⊤ 1 x0) ≠ 0 ∧
      g.leviCivitaConnection.derivRicciTensor x0
        (coordField ⊤ 1 x0) (coordField ⊤ 2 x0) (coordField ⊤ 1 x0) ≠ 0 := by
  intro a ha g x0
  have hd0 (y : Fin 4 → ℝ) : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ z 0) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).differentiableAt
  have hd1 (y : Fin 4 → ℝ) : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ z 1) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).differentiableAt
  have hp0 : pderiv1 a 0 = fun y ↦ 2 * y 0 * y 1 + y 1 ^ 2 := by
    ext y
    have ha_eq : a = fun z ↦ (z 0 * z 0) * z 1 + z 0 * (z 1 * z 1) :=
      funext fun z ↦ by dsimp [a]; ring
    rw [ha_eq, pderiv1_add (diffAt_mul (diffAt_mul (hd0 y) (hd0 y)) (hd1 y))
        (diffAt_mul (hd0 y) (diffAt_mul (hd1 y) (hd1 y))),
      pderiv1_mul (diffAt_mul (hd0 y) (hd0 y)) (hd1 y), pderiv1_mul (hd0 y) (hd0 y),
      pderiv1_mul (hd0 y) (diffAt_mul (hd1 y) (hd1 y)), pderiv1_mul (hd1 y) (hd1 y),
      pderiv1_coord_self, pderiv1_coord_ne (by decide)]; ring
  have h1 : (fun z : Fin 4 → ℝ ↦ 2 * z 0 * z 1) = fun z ↦ (2 * z 0) * z 1 :=
    funext fun z ↦ by ring
  have h2 : (fun z : Fin 4 → ℝ ↦ z 1 ^ 2) = fun z ↦ z 1 * z 1 := funext fun z ↦ sq (z 1)
  have hd_l (y : Fin 4 → ℝ) : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ 2 * z 0 * z 1) y := by
    rw [h1]; exact diffAt_mul ((hd0 y).const_mul 2) (hd1 y)
  have hd_r (y : Fin 4 → ℝ) : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ z 1 ^ 2) y := (hd1 y).pow 2
  have hp00 : pderiv2 a 0 0 = fun y ↦ 2 * y 1 := by
    ext y; rw [pderiv2_apply, hp0, pderiv1_add (hd_l y) (hd_r y), h1,
      pderiv1_mul ((hd0 y).const_mul 2) (hd1 y), pderiv1_smul, h2, pderiv1_mul (hd1 y) (hd1 y),
      pderiv1_coord_self, pderiv1_coord_ne (by decide)]; ring
  have hp001 (y : Fin 4 → ℝ) : pderiv3 a 0 0 1 y = 2 := by
    rw [pderiv3_apply, hp00, pderiv1_smul, pderiv1_coord_self]; ring
  have hp01 : pderiv2 a 0 1 = fun y ↦ 2 * y 0 + 2 * y 1 := by
    ext y; rw [pderiv2_apply, hp0, pderiv1_add (hd_l y) (hd_r y), h1,
      pderiv1_mul ((hd0 y).const_mul 2) (hd1 y), pderiv1_smul, h2, pderiv1_mul (hd1 y) (hd1 y),
      pderiv1_coord_self, pderiv1_coord_ne (by decide)]; ring
  have hp011 (y : Fin 4 → ℝ) : pderiv3 a 0 1 1 y = 2 := by
    rw [pderiv3_apply, hp01, pderiv1_add ((hd0 y).const_mul 2) ((hd1 y).const_mul 2),
      pderiv1_smul, pderiv1_smul, pderiv1_coord_self, pderiv1_coord_ne (by decide)]; ring
  have hv1 : g.leviCivitaConnection.derivRicciTensor x0
      (coordField ⊤ 1 x0) (coordField ⊤ 2 x0) (coordField ⊤ 0 x0) = 1 := by
    dsimp only [g]; rw [derivRicciTensor_walkerMetricUniv_coordField]
    dsimp only [walkerDerivRicciEntry, walkerEvalSym7, val_0, val_1, val_2]; rw [hp001]; norm_num
  have hv2 : g.leviCivitaConnection.derivRicciTensor x0
      (coordField ⊤ 0 x0) (coordField ⊤ 2 x0) (coordField ⊤ 1 x0) = 1 := by
    dsimp only [g]; rw [derivRicciTensor_walkerMetricUniv_coordField]
    dsimp only [walkerDerivRicciEntry, walkerEvalSym7, val_0, val_1, val_2]; rw [hp001]; norm_num
  have hv3 : g.leviCivitaConnection.derivRicciTensor x0
      (coordField ⊤ 0 x0) (coordField ⊤ 3 x0) (coordField ⊤ 1 x0) = 1 := by
    dsimp only [g]; rw [derivRicciTensor_walkerMetricUniv_coordField]
    dsimp only [walkerDerivRicciEntry, walkerEvalSym7, val_0, val_1, val_3]; rw [hp011]; norm_num
  have hv4 : g.leviCivitaConnection.derivRicciTensor x0
      (coordField ⊤ 1 x0) (coordField ⊤ 2 x0) (coordField ⊤ 1 x0) = 1 := by
    dsimp only [g]; rw [derivRicciTensor_walkerMetricUniv_coordField]
    dsimp only [walkerDerivRicciEntry, walkerEvalSym7, val_1, val_2]; rw [hp011]; norm_num
  exact ⟨hv1, hv2, hv3, hv4, by simp [hv1], by simp [hv2], by simp [hv3], by simp [hv4]⟩

/-! ### 6. Coordinate-frame characterizations of Gray classes $\mathcal{P}$, $\mathcal{A}$, and
$\mathcal{B}$ on `walkerMetric` -/

private theorem derivRicciTensor_walkerMetric_expand (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) (x : O)
    (u v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x v w u =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        openTangentToModel O x u i * openTangentToModel O x v j *
          openTangentToModel O x w k * walkerDerivRicciEntry a x.1 i j k := by
  let T := (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor x
  change T v w u = _
  conv_lhs => rw [eq_sum_coordField O x u]
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]; conv_lhs => rw [eq_sum_coordField O x v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [eq_sum_coordField O x w]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : T (coordField O j x) (coordField O k x) (coordField O i x) =
      walkerDerivRicciEntry a x.1 i j k :=
    derivRicciTensor_walkerMetric_coordField O a ha x i j k
  rw [hc]; ring

/-- **Coordinate-frame characterization of Ricci-parallel Walker metrics (class $\mathcal{P}$)**:
`walkerMetric O a ha` has parallel Ricci tensor if and only if
`walkerDerivRicciEntry a x i j k = 0` for every $x \in O$ and $i, j, k \in \mathrm{Fin}\,4$. -/
theorem isRicciParallelMetric_walkerMetric_iff (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) :
    IsRicciParallelMetric (walkerMetric O a ha) ↔
      ∀ x ∈ O, ∀ i j k : Fin 4, walkerDerivRicciEntry a x i j k = 0 := by
  rw [isRicciParallelMetric_def]
  refine ⟨fun h x hx i j k ↦ ?_, fun h p u v w ↦ ?_⟩
  · have hp := h ⟨x, hx⟩ (coordField O i ⟨x, hx⟩) (coordField O j ⟨x, hx⟩) (coordField O k ⟨x, hx⟩)
    rwa [derivRicciTensor_walkerMetric_coordField] at hp
  · rw [derivRicciTensor_walkerMetric_expand]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    rw [h p.1 p.2 i j k, mul_zero]

/-- **Coordinate-frame characterization of cyclic-Ricci parallel Walker metrics (class
$\mathcal{A}$)**: `walkerMetric O a ha` belongs to class $\mathcal{A}$ if and only if
$(\nabla_{\partial_i} \rho)_{jk} + (\nabla_{\partial_j} \rho)_{ki} +
(\nabla_{\partial_k} \rho)_{ij} = 0$ at every $x \in O$ and for all
$i, j, k \in \mathrm{Fin}\,4$. -/
theorem isCyclicRicciParallelMetric_walkerMetric_iff (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) :
    IsCyclicRicciParallelMetric (walkerMetric O a ha) ↔
      ∀ x ∈ O, ∀ i j k : Fin 4,
        walkerDerivRicciEntry a x i j k + walkerDerivRicciEntry a x j k i +
          walkerDerivRicciEntry a x k i j = 0 := by
  rw [isCyclicRicciParallelMetric_iff]
  refine ⟨fun h x hx i j k ↦ ?_, fun h p u v w ↦ ?_⟩
  · let p : O := ⟨x, hx⟩
    simpa only [derivRicciTensor_walkerMetric_coordField] using
      h p (coordField O i p) (coordField O j p) (coordField O k p)
  · let cu := openTangentToModel O p u
    let cv := openTangentToModel O p v
    let cw := openTangentToModel O p w
    have h1 := derivRicciTensor_walkerMetric_expand O a ha p u v w
    have h2 : (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor p w u v =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
          cu i * cv j * cw k * walkerDerivRicciEntry a p.1 j k i :=
      (derivRicciTensor_walkerMetric_expand O a ha p v w u).trans <|
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans <|
          Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by dsimp [cu, cv, cw]; ring
    have h3 : (walkerMetric O a ha).leviCivitaConnection.derivRicciTensor p u v w =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
          cu i * cv j * cw k * walkerDerivRicciEntry a p.1 k i j :=
      (derivRicciTensor_walkerMetric_expand O a ha p w u v).trans <|
        Finset.sum_comm.trans <| (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans <|
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by dsimp [cu, cv, cw]; ring
    rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hcyc := h p.1 p.2 i j k; dsimp [cu, cv, cw]
    calc
      openTangentToModel O p u i * openTangentToModel O p v j *
            openTangentToModel O p w k * walkerDerivRicciEntry a p.1 i j k +
          openTangentToModel O p u i * openTangentToModel O p v j *
            openTangentToModel O p w k * walkerDerivRicciEntry a p.1 j k i +
          openTangentToModel O p u i * openTangentToModel O p v j *
            openTangentToModel O p w k * walkerDerivRicciEntry a p.1 k i j =
        openTangentToModel O p u i * openTangentToModel O p v j *
          openTangentToModel O p w k *
          (walkerDerivRicciEntry a p.1 i j k + walkerDerivRicciEntry a p.1 j k i +
            walkerDerivRicciEntry a p.1 k i j) := by ring
      _ = 0 := by rw [hcyc, mul_zero]

/-- **Coordinate-frame characterization of Ricci-Codazzi Walker metrics (class $\mathcal{B}$)**:
`walkerMetric O a ha` belongs to class $\mathcal{B}$ if and only if
`walkerDerivRicciEntry a x i j k = walkerDerivRicciEntry a x j i k` at every $x \in O$ and for all
$i, j, k \in \mathrm{Fin}\,4$. -/
theorem isRicciCodazziMetric_walkerMetric_iff (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) :
    IsRicciCodazziMetric (walkerMetric O a ha) ↔
      ∀ x ∈ O, ∀ i j k : Fin 4,
        walkerDerivRicciEntry a x i j k = walkerDerivRicciEntry a x j i k := by
  rw [isRicciCodazziMetric_def]
  refine ⟨fun h x hx i j k ↦ ?_, fun h p u v w ↦ ?_⟩
  · let p : O := ⟨x, hx⟩
    simpa only [derivRicciTensor_walkerMetric_coordField] using
      h p (coordField O i p) (coordField O j p) (coordField O k p)
  · rw [derivRicciTensor_walkerMetric_expand O a ha p u v w,
      derivRicciTensor_walkerMetric_expand O a ha p v u w,
      Finset.sum_comm (f := fun j i ↦ ∑ k : Fin 4,
        openTangentToModel O p v j * openTangentToModel O p u i *
          openTangentToModel O p w k * walkerDerivRicciEntry a p.1 j i k)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h p.1 p.2 i j k]; ring

/-! ### 7. Contracted second Bianchi identity and Gray hierarchy on Walker metrics -/

/-- **Metric trace of $\nabla_{\partial_k} \rho$**: on $(O, g_a)$, contracting
`walkerDerivRicciEntry a x k i j` against `walkerInvMatrix (a x) i j` yields
$\partial_k(a_{11} + a_{22})(x) = a_{11k}(x) + a_{22k}(x)$. -/
theorem sum_walkerInvMatrix_walkerDerivRicciEntry_trace {O : Opens (Fin 4 → ℝ)}
    {a : (Fin 4 → ℝ) → ℝ} (ha : ContDiffOn ℝ ∞ a O) {x : Fin 4 → ℝ} (hx : x ∈ O) (k : Fin 4) :
    (∑ i : Fin 4, ∑ j : Fin 4, walkerInvMatrix (a x) i j * walkerDerivRicciEntry a x k i j) =
      pderiv3 a 0 0 k x + pderiv3 a 1 1 k x := by
  have hs0 : pderiv3 a 0 1 1 x = pderiv3 a 1 1 0 x :=
    pderiv3_swap_first_third O.isOpen ha hx 0 1 1
  revert k; refine forall_fin4 ?_ ?_ ?_ ?_
  · simp only [Fin.sum_univ_four, walkerInvMatrix_def, walkerDerivRicciEntry_def,
      walkerEvalSym7_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, val_0, val_1, val_2, val_3, hs0]; ring
  all_goals
    simp only [Fin.sum_univ_four, walkerInvMatrix_def, walkerDerivRicciEntry_def,
      walkerEvalSym7_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, val_0, val_1, val_2, val_3]; ring

/-- **Contracted second Bianchi identity ($2\,\mathrm{div}\,\rho = d\tau$) on $(O, g_a)$**:
twice the divergence $\sum_{i, j} g^{ij} (\nabla_{\partial_i} \rho)_{jk}$ equals
$\partial_k(a_{11} + a_{22})(x) = a_{11k}(x) + a_{22k}(x)$. -/
theorem two_mul_sum_walkerInvMatrix_walkerDerivRicciEntry_div {O : Opens (Fin 4 → ℝ)}
    {a : (Fin 4 → ℝ) → ℝ} (ha : ContDiffOn ℝ ∞ a O) {x : Fin 4 → ℝ} (hx : x ∈ O) (k : Fin 4) :
    2 * (∑ i : Fin 4, ∑ j : Fin 4, walkerInvMatrix (a x) i j * walkerDerivRicciEntry a x i j k) =
      pderiv3 a 0 0 k x + pderiv3 a 1 1 k x := by
  have hs011 : pderiv3 a 0 1 1 x = pderiv3 a 1 1 0 x :=
    pderiv3_swap_first_third O.isOpen ha hx 0 1 1
  have hs130 : pderiv3 a 1 3 0 x = pderiv3 a 0 1 3 x :=
    (pderiv3_swap_first_third O.isOpen ha hx 1 3 0).trans
      (pderiv3_swap_second_third O.isOpen ha hx 0 3 1)
  have hs031 : pderiv3 a 0 3 1 x = pderiv3 a 0 1 3 x :=
    pderiv3_swap_second_third O.isOpen ha hx 0 3 1
  have hs121 : pderiv3 a 1 2 1 x = pderiv3 a 1 1 2 x :=
    pderiv3_swap_second_third O.isOpen ha hx 1 2 1
  have hs010 : pderiv3 a 0 1 0 x = pderiv3 a 0 0 1 x :=
    pderiv3_swap_second_third O.isOpen ha hx 0 1 0
  have hs030 : pderiv3 a 0 3 0 x = pderiv3 a 0 0 3 x :=
    pderiv3_swap_second_third O.isOpen ha hx 0 3 0
  have hs120 : pderiv3 a 1 2 0 x = pderiv3 a 0 1 2 x :=
    (pderiv3_swap_first_third O.isOpen ha hx 1 2 0).trans
      (pderiv3_swap_second_third O.isOpen ha hx 0 2 1)
  have hs021 : pderiv3 a 0 2 1 x = pderiv3 a 0 1 2 x :=
    pderiv3_swap_second_third O.isOpen ha hx 0 2 1
  revert k; refine forall_fin4 ?_ ?_ ?_ ?_
  all_goals
    simp only [Fin.sum_univ_four, walkerInvMatrix_def, walkerDerivRicciEntry_def,
      walkerEvalSym7_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, val_0, val_1, val_2, val_3, hs011, hs130, hs031, hs121, hs010,
      hs030, hs120, hs021]; ring

private theorem pderiv1_walkerScalar_eq {O : Opens (Fin 4 → ℝ)} {a : (Fin 4 → ℝ) → ℝ}
    (ha : ContDiffOn ℝ ∞ a O) {x : Fin 4 → ℝ} (hx : x ∈ O) (k : Fin 4) :
    pderiv1 (fun y ↦ pderiv2 a 0 0 y + pderiv2 a 1 1 y) k x =
      pderiv3 a 0 0 k x + pderiv3 a 1 1 k x := by
  rw [pderiv1_add (differentiableAt_pderiv2 O.isOpen ha hx 0 0)
    (differentiableAt_pderiv2 O.isOpen ha hx 1 1) k, ← pderiv3_apply, ← pderiv3_apply]

private theorem hasConstScalarCurvature_walkerMetric_of_pderiv3_eq_zero {O : Opens (Fin 4 → ℝ)}
    {a : (Fin 4 → ℝ) → ℝ} (ha : ContDiffOn ℝ ∞ a O) (hconn : IsPreconnected (O : Set (Fin 4 → ℝ)))
    (h0 : ∀ x ∈ O, ∀ k : Fin 4, pderiv3 a 0 0 k x + pderiv3 a 1 1 k x = 0) :
    HasConstScalarCurvature (walkerMetric O a ha) := by
  let τ : (Fin 4 → ℝ) → ℝ := fun y ↦ pderiv2 a 0 0 y + pderiv2 a 1 1 y
  have hdiff : DifferentiableOn ℝ τ O :=
    ((ContDiffOn.pderiv2 O.isOpen ha 0 0).add
      (ContDiffOn.pderiv2 O.isOpen ha 1 1)).differentiableOn (by simp)
  have hfd : (O : Set (Fin 4 → ℝ)).EqOn (fderiv ℝ τ) 0 := fun x hx ↦ by
    ext v
    rw [Pi.zero_apply, zero_apply, fderiv_eq_sum_pderiv1]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [pderiv1_walkerScalar_eq ha hx k, h0 x hx k, mul_zero]
  rw [hasConstScalarCurvature_def]
  intro p q
  rw [scalarCurvature_walkerMetric, scalarCurvature_walkerMetric]
  exact O.isOpen.is_const_of_fderiv_eq_zero hconn hdiff hfd p.2 q.2

private theorem walkerDerivRicciEntry_eq_of_isEinsteinMetric {O : Opens (Fin 4 → ℝ)}
    {a : (Fin 4 → ℝ) → ℝ} (ha : ContDiffOn ℝ ∞ a O)
    (hE : IsEinsteinMetric (walkerMetric O a ha)) {x : Fin 4 → ℝ} (hx : x ∈ O) (i j k : Fin 4) :
    walkerDerivRicciEntry a x i j k =
      ((pderiv3 a 0 0 i x + pderiv3 a 1 1 i x) / 4) * walkerGramMatrix (a x) j k := by
  let p : O := ⟨x, hx⟩
  let σ : (Fin 4 → ℝ) → ℝ := fun y ↦ (1 / 4 : ℝ) * (pderiv2 a 0 0 y + pderiv2 a 1 1 y)
  have hric : ∀ {y : Fin 4 → ℝ}, y ∈ O → ∀ u v : Fin 4,
      walkerRicciEntry a y u v = σ y * walkerGramMatrix (a y) u v := fun {y} hy u v ↦ by
    have he := (isEinsteinMetric_iff_apply _).mp hE ⟨y, hy⟩
      (coordField O u ⟨y, hy⟩) (coordField O v ⟨y, hy⟩)
    rw [einsteinTensor_walkerMetric_coordField, walkerEinsteinEntry_def] at he
    dsimp only [σ]; linarith
  have hda : DifferentiableAt ℝ a x := differentiableAt_of_contDiffOn O.isOpen ha hx
  have hdg : DifferentiableAt ℝ (fun y ↦ walkerGramMatrix (a y) j k) x := by
    revert j k; refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_
    all_goals
      simp only [walkerGramMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      first | exact differentiableAt_const _ | exact hda
  have hpg : pderiv1 (fun y ↦ walkerGramMatrix (a y) j k) i x =
      pderiv1 a i x * (walkerGramMatrix 1 j k - walkerGramMatrix 0 j k) := by
    revert j k; refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp [walkerGramMatrix_def, pderiv1_const]
  have hev : (fun y ↦ walkerRicciEntry a y j k) =ᶠ[𝓝 x]
      fun y ↦ σ y * walkerGramMatrix (a y) j k := by
    filter_upwards [O.isOpen.mem_nhds hx] with y hy using hric hy j k
  have hdσ : DifferentiableAt ℝ σ x :=
    ((differentiableAt_pderiv2 O.isOpen ha hx 0 0).add
      (differentiableAt_pderiv2 O.isOpen ha hx 1 1)).const_mul (1 / 4 : ℝ)
  have hpσ : pderiv1 σ i x = (pderiv3 a 0 0 i x + pderiv3 a 1 1 i x) / 4 := by
    dsimp only [σ]; rw [pderiv1_smul, pderiv1_walkerScalar_eq ha hx i]; ring
  let cov := (walkerMetric O a ha).leviCivitaConnection
  have hlhs : walkerDerivRicciEntry a x i j k =
      ((pderiv3 a 0 0 i x + pderiv3 a 1 1 i x) / 4 * walkerGramMatrix (a x) j k +
        σ x * (pderiv1 a i x * (walkerGramMatrix 1 j k - walkerGramMatrix 0 j k))) -
      cov.ricciTensor p (cov (coordField O j) p (coordField O i p)) (coordField O k p) -
      cov.ricciTensor p (coordField O j p) (cov (coordField O k) p (coordField O i p)) := by
    have h1 := (derivRicciTensor_walkerMetric_coordField O a ha p i j k).symm
    rw [cov.derivRicciTensor_apply (mdifferentiableAt_coordField O j p)
        (mdifferentiableAt_coordField O k p) (coordField O i p),
      show (fun y : O ↦ cov.ricciTensor y (coordField O j y) (coordField O k y)) =
          fun y : O ↦ walkerRicciEntry a y.1 j k from
        funext fun y ↦ ricciTensor_walkerMetric_coordField O a ha y j k,
      mvfderiv_comp_subtype_coordField O
        (differentiableAt_walkerRicciEntry O.isOpen ha p.2 j k) i] at h1
    change walkerDerivRicciEntry a x i j k = pderiv1 (fun y ↦ walkerRicciEntry a y j k) i x -
        cov.ricciTensor p (cov (coordField O j) p (coordField O i p)) (coordField O k p) -
        cov.ricciTensor p (coordField O j p) (cov (coordField O k) p (coordField O i p)) at h1
    rw [pderiv1_congr_of_eventuallyEq hev i, pderiv1_mul hdσ hdg i, hpσ, hpg] at h1; exact h1
  have hpval : (p : Fin 4 → ℝ) = x := rfl
  rw [hlhs]; clear hlhs hev hdg hpσ hpg; revert i j k
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    refine forall_fin4 ?_ ?_ ?_ ?_
  all_goals
    simp only [cov, leviCivita_coordField_0_0, leviCivita_coordField_0_1, leviCivita_coordField_1_0,
      leviCivita_coordField_1_1, leviCivita_coordField_0_2, leviCivita_coordField_2_0,
      leviCivita_coordField_0_3, leviCivita_coordField_3_0, leviCivita_coordField_1_2,
      leviCivita_coordField_2_1, leviCivita_coordField_1_3, leviCivita_coordField_3_1,
      leviCivita_coordField_2_2, leviCivita_coordField_2_3, leviCivita_coordField_3_2,
      leviCivita_coordField_3_3, map_zero, map_add, map_sub, map_smul, LinearMap.zero_apply,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      ricciTensor_walkerMetric_coordField, hpval, hric hx, walkerGramMatrix_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- **Schur's theorem for Walker metrics ($\mathcal{E} \subseteq \mathcal{P}$)**: every Einstein
four-dimensional Walker metric `walkerMetric O a ha` has parallel Ricci tensor. -/
theorem IsEinsteinMetric.isRicciParallelMetric_walkerMetric {O : Opens (Fin 4 → ℝ)}
    {a : (Fin 4 → ℝ) → ℝ} {ha : ContDiffOn ℝ ∞ a O}
    (hE : IsEinsteinMetric (walkerMetric O a ha)) :
    IsRicciParallelMetric (walkerMetric O a ha) := by
  rw [isRicciParallelMetric_walkerMetric_iff]; intro x hx i j k
  have hzero (m : Fin 4) : pderiv3 a 0 0 m x + pderiv3 a 1 1 m x = 0 := by
    have hdiv := two_mul_sum_walkerInvMatrix_walkerDerivRicciEntry_div ha hx m
    have hsub : (∑ p : Fin 4, ∑ q : Fin 4,
          walkerInvMatrix (a x) p q * walkerDerivRicciEntry a x p q m) =
        (pderiv3 a 0 0 m x + pderiv3 a 1 1 m x) / 4 := by
      simp_rw [walkerDerivRicciEntry_eq_of_isEinsteinMetric ha hE hx _ _ m]
      fin_cases m <;> simp [Fin.sum_univ_four, walkerInvMatrix_def, walkerGramMatrix_def] <;> ring
    linarith
  rw [walkerDerivRicciEntry_eq_of_isEinsteinMetric ha hE hx i j k, hzero i, zero_div, zero_mul]

/-- **Cyclic-Ricci parallel Walker metrics have constant scalar curvature ($\mathcal{A} \subseteq
\mathcal{C}$)** on any connected open set $O \subseteq \mathbb{R}^4$. -/
theorem IsCyclicRicciParallelMetric.hasConstScalarCurvature_walkerMetric {O : Opens (Fin 4 → ℝ)}
    {a : (Fin 4 → ℝ) → ℝ} {ha : ContDiffOn ℝ ∞ a O} (hconn : IsPreconnected (O : Set (Fin 4 → ℝ)))
    (hA : IsCyclicRicciParallelMetric (walkerMetric O a ha)) :
    HasConstScalarCurvature (walkerMetric O a ha) := by
  have hcyc := (isCyclicRicciParallelMetric_walkerMetric_iff O a ha).mp hA
  refine hasConstScalarCurvature_walkerMetric_of_pderiv3_eq_zero ha hconn fun x hx k ↦ ?_
  have hsum : (∑ i : Fin 4, ∑ j : Fin 4, walkerInvMatrix (a x) i j *
      (walkerDerivRicciEntry a x i j k + walkerDerivRicciEntry a x j k i +
        walkerDerivRicciEntry a x k i j)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by rw [hcyc x hx i j k, mul_zero]
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  have hmid : (∑ i : Fin 4, ∑ j : Fin 4,
        walkerInvMatrix (a x) i j * walkerDerivRicciEntry a x j k i) =
      ∑ i : Fin 4, ∑ j : Fin 4, walkerInvMatrix (a x) i j * walkerDerivRicciEntry a x i j k := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(isSymm_walkerInvMatrix (a x)).apply i j, walkerDerivRicciEntry_comm a x j k i]
  have htr := sum_walkerInvMatrix_walkerDerivRicciEntry_trace ha hx k
  have hdiv := two_mul_sum_walkerInvMatrix_walkerDerivRicciEntry_div ha hx k; linarith

/-- **Ricci-Codazzi Walker metrics have constant scalar curvature ($\mathcal{B} \subseteq
\mathcal{C}$)** on any connected open set $O \subseteq \mathbb{R}^4$. -/
theorem IsRicciCodazziMetric.hasConstScalarCurvature_walkerMetric {O : Opens (Fin 4 → ℝ)}
    {a : (Fin 4 → ℝ) → ℝ} {ha : ContDiffOn ℝ ∞ a O} (hconn : IsPreconnected (O : Set (Fin 4 → ℝ)))
    (hB : IsRicciCodazziMetric (walkerMetric O a ha)) :
    HasConstScalarCurvature (walkerMetric O a ha) := by
  have hcod := (isRicciCodazziMetric_walkerMetric_iff O a ha).mp hB
  refine hasConstScalarCurvature_walkerMetric_of_pderiv3_eq_zero ha hconn fun x hx k ↦ ?_
  have heq : (∑ i : Fin 4, ∑ j : Fin 4,
        walkerInvMatrix (a x) i j * walkerDerivRicciEntry a x i j k) =
      ∑ i : Fin 4, ∑ j : Fin 4, walkerInvMatrix (a x) i j * walkerDerivRicciEntry a x k i j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [walkerDerivRicciEntry_comm a x i j k, hcod x hx i k j, walkerDerivRicciEntry_comm a x k i j]
  have htr := sum_walkerInvMatrix_walkerDerivRicciEntry_trace ha hx k
  have hdiv := two_mul_sum_walkerInvMatrix_walkerDerivRicciEntry_div ha hx k; linarith

/-- **Ricci-parallel Walker metrics have constant scalar curvature ($\mathcal{P} \subseteq
\mathcal{C}$)** on any connected open set $O \subseteq \mathbb{R}^4$. -/
theorem IsRicciParallelMetric.hasConstScalarCurvature_walkerMetric {O : Opens (Fin 4 → ℝ)}
    {a : (Fin 4 → ℝ) → ℝ} {ha : ContDiffOn ℝ ∞ a O} (hconn : IsPreconnected (O : Set (Fin 4 → ℝ)))
    (hP : IsRicciParallelMetric (walkerMetric O a ha)) :
    HasConstScalarCurvature (walkerMetric O a ha) :=
  hP.isCyclicRicciParallelMetric.hasConstScalarCurvature_walkerMetric hconn

/-- **Einstein Walker metrics have constant scalar curvature ($\mathcal{E} \subseteq
\mathcal{C}$)** on any connected open set $O \subseteq \mathbb{R}^4$. -/
theorem IsEinsteinMetric.hasConstScalarCurvature_walkerMetric {O : Opens (Fin 4 → ℝ)}
    {a : (Fin 4 → ℝ) → ℝ} {ha : ContDiffOn ℝ ∞ a O} (hconn : IsPreconnected (O : Set (Fin 4 → ℝ)))
    (hE : IsEinsteinMetric (walkerMetric O a ha)) :
    HasConstScalarCurvature (walkerMetric O a ha) :=
  hE.isRicciParallelMetric_walkerMetric.hasConstScalarCurvature_walkerMetric hconn

/-- **Gray's full inclusion hierarchy on connected four-dimensional Walker manifolds $(O, g_a)$**:
$\mathcal{E} \subseteq \mathcal{P} = \mathcal{A} \cap \mathcal{B} \subseteq \mathcal{A} \cup
\mathcal{B} \subseteq \mathcal{C}$. -/
theorem gray_hierarchy_walkerMetric (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (hconn : IsPreconnected (O : Set (Fin 4 → ℝ))) :
    let g := walkerMetric O a ha
    (IsEinsteinMetric g → IsRicciParallelMetric g) ∧
      (IsRicciParallelMetric g ↔ IsCyclicRicciParallelMetric g ∧ IsRicciCodazziMetric g) ∧
      ((IsCyclicRicciParallelMetric g ∨ IsRicciCodazziMetric g) → HasConstScalarCurvature g) := by
  intro g
  exact ⟨fun hE ↦ hE.isRicciParallelMetric_walkerMetric,
    isRicciParallelMetric_iff_cyclic_and_codazzi g,
    fun h ↦ h.elim (fun hA ↦ hA.hasConstScalarCurvature_walkerMetric hconn)
      (fun hB ↦ hB.hasConstScalarCurvature_walkerMetric hconn)⟩

end Papers.arxiv_2410_06445

end
