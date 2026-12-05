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

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.Riemannian.SemiSymmetricConnection
public import Papers.arxiv_2410_06445.WalkerMetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi

import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Riemann Curvature, Ricci Tensor, Scalar Curvature, and Gray Classes of Walker Metrics

This module formalizes under standard Lean axioms the curvature theory and intrinsic Gray
Einstein-like classes for smooth pseudo-Riemannian manifolds and for the four-dimensional Walker
metric family $g_a$ on open submanifolds $O \subseteq (\mathrm{Fin}\,4 \to \mathbb{R})$.

## Main declarations

- `Papers.arxiv_2410_06445.riemannFour`, `riemannFour_antisymm_left`,
  `riemannFour_antisymm_right`, `riemannFour_cyclic`, `riemannFour_swap_pairs`:
  the metric-lowered $(0, 4)$ Riemann curvature tensor $R(u, v, w, z) = g(\mathcal{R}(u, v)w, z)$
  on any smooth nondegenerate pseudo-Riemannian manifold and its algebraic symmetries.
- `Papers.arxiv_2410_06445.walkerRiemannEntry`,
  `curvatureTensor_walkerMetric_eq_christoffel`, `riemannFour_walkerMetric_coordField`,
  `curvatureTensor_walkerMetric_coordField`, and component theorems `riemannFour_0_2_0_2` through
  `riemannFour_2_3_2_3`, `riemannFour_0_1`, `riemannFour_0_3_1_2`:
  the $(1, 3)$ and $(0, 4)$ curvature tensors of `walkerMetric O a ha` in the coordinate frame.
- `Papers.arxiv_2410_06445.walkerRicciEntry`, `contDiffOn_walkerRicciEntry`,
  `differentiableAt_walkerRicciEntry`, `ricciTensor_walkerMetric_coordField`,
  `ricciTensor_walkerMetric_comm`, `ricciTensor_0_2` through `ricciTensor_3_3`, and
  `scalarCurvature_walkerMetric`:
  the Ricci tensor components $\rho_{ij}$ and scalar curvature $\tau = a_{11} + a_{22}$ of $g_a$.
- `Papers.arxiv_2410_06445.einsteinTensor`, `IsEinsteinMetric`, `IsRicciParallelMetric`,
  `IsCyclicRicciParallelMetric`, `IsRicciCodazziMetric`, `HasConstScalarCurvature`, and
  `isRicciParallelMetric_iff_cyclic_and_codazzi`:
  intrinsic definitions of Gray's classes $\mathcal{E}, \mathcal{P}, \mathcal{A}, \mathcal{B},
  \mathcal{C}$ on arbitrary smooth pseudo-Riemannian manifolds and the identity
  $\mathcal{P} = \mathcal{A} \cap \mathcal{B}$.
- `Papers.arxiv_2410_06445.walkerEinsteinEntry`, `einsteinTensor_walkerMetric_coordField`,
  `einsteinTensor_0_2` through `einsteinTensor_3_3`, and `isEinsteinMetric_walkerMetric_iff`:
  the Einstein tensor $\mathcal{F} = \rho - \frac{\tau}{4} g_a$ and equivalence between the
  Einstein condition on $(O, g_a)$ and the five-equation second-order PDE system on $a$.

## Source correspondence

`main.tex` (`arXiv:2410.06445v1`):
- Section 1 (lines 84–94) and Section 3 (`\label{eq32}`–`\label{eq35}`, lines 362–453):
  Gray's classes $\mathcal{E}, \mathcal{P}, \mathcal{A}, \mathcal{B}, \mathcal{C}$ and the
  relation $\mathcal{P} = \mathcal{A} \cap \mathcal{B}$.
- Section 2, `\label{eq23}` (lines 150–171): the $(1, 3)$ and $(0, 4)$ curvature tensors of $g_a$.
- Section 2, `\label{eq24}` (lines 172–188): the Ricci tensor $\rho_{ij}$ and scalar curvature
  $\tau = a_{11} + a_{22}$ of $g_a$.
- Section 2 (lines 189–206): the Einstein tensor $\mathcal{F}$ and the five-PDE characterization
  of Einstein Walker metrics $g_a$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TopologicalSpace
  VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2410_06445

private theorem differentiableAt_of_contDiffOn {f : (Fin 4 → ℝ) → ℝ} {s : Set (Fin 4 → ℝ)}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {x : Fin 4 → ℝ} (hx : x ∈ s) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)

/-! ### 1. Intrinsic `(0, 4)` Riemann curvature tensor and symmetries -/

section IntrinsicRiemannFour

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smoothness instance for the Levi-Civita connection of any smooth nondegenerate metric. -/
scoped instance instContMDiffCovariantDerivativeLeviCivita
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

variable [T2Space M]

/-- The metric-lowered $(0, 4)$ Riemann curvature tensor
$R(u, v, w, z) = g(\mathcal{R}(u, v)w, z)$ of the Levi-Civita connection of a smooth nondegenerate
metric $g$. -/
def riemannFour (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u v w z : TangentSpace I x) : ℝ :=
  g x (g.leviCivitaConnection.curvatureTensor x u v w) z

/-- Definitional unfolding of `riemannFour`. -/
theorem riemannFour_def (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u v w z : TangentSpace I x) :
    riemannFour g x u v w z = g x (g.leviCivitaConnection.curvatureTensor x u v w) z := by rfl

/-- Antisymmetry of `riemannFour` in its first pair of tangent arguments. -/
theorem riemannFour_antisymm_left
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u v w z : TangentSpace I x) :
    riemannFour g x v u w z = -riemannFour g x u v w z := by
  rw [riemannFour_def, riemannFour_def, g.leviCivitaConnection.curvatureTensor_antisymm x v u,
    LinearMap.neg_apply, map_neg, neg_apply]

/-- `riemannFour` vanishes when its first two tangent arguments coincide. -/
@[simp]
theorem riemannFour_self_left
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u w z : TangentSpace I x) :
    riemannFour g x u u w z = 0 := by
  rw [riemannFour_def, g.leviCivitaConnection.curvatureTensor_self, LinearMap.zero_apply,
    map_zero, zero_apply]

/-- Antisymmetry of `riemannFour` in its second pair of tangent arguments. -/
theorem riemannFour_antisymm_right
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u v w z : TangentSpace I x) :
    riemannFour g x u v z w = -riemannFour g x u v w z := by
  rw [riemannFour_def, riemannFour_def,
    g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_eq_neg x u v z w,
    g.apply_comm x z]

/-- `riemannFour` vanishes when its last two tangent arguments coincide. -/
@[simp]
theorem riemannFour_self_right
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u v w : TangentSpace I x) :
    riemannFour g x u v w w = 0 := by
  have h := riemannFour_antisymm_right g x u v w w
  linarith

/-- **First Bianchi cyclic identity** for `riemannFour` in its first three tangent arguments. -/
theorem riemannFour_cyclic
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u v w z : TangentSpace I x) :
    riemannFour g x u v w z + riemannFour g x v w u z + riemannFour g x w u v z = 0 := by
  have hcyc := g.leviCivitaConnection.curvatureTensor_cyclic_eq_zero
    g.isLeviCivitaConnection_leviCivitaConnection.torsion x u v w
  simpa only [riemannFour_def, map_add, add_apply, map_zero, zero_apply] using
    congrArg (fun q ↦ g x q z) hcyc

/-- **Pair-interchange symmetry** of `riemannFour`: $R(u, v, w, z) = R(w, z, u, v)$. -/
theorem riemannFour_swap_pairs
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u v w z : TangentSpace I x) :
    riemannFour g x u v w z = riemannFour g x w z u v :=
  g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.apply_curvatureTensor_swap_pairs
    g.isLeviCivitaConnection_leviCivitaConnection.torsion x u v w z

end IntrinsicRiemannFour

/-! ### 2. `(1, 3)` and `(0, 4)` Riemann curvature tensor of `walkerMetric` -/

/-- Coordinate $(1, 3)$ curvature tensor of `walkerMetric O a ha` expressed via Christoffel
symbols and their partial derivatives. -/
theorem curvatureTensor_walkerMetric_eq_christoffel (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) (x : O) (i j k : Fin 4) :
    (walkerMetric O a ha).leviCivitaConnection.curvatureTensor x
        (coordField O i x) (coordField O j x) (coordField O k x) =
      ∑ m : Fin 4,
        (pderiv1 (fun z ↦ walkerChristoffel a z j k m) i x.1 -
          pderiv1 (fun z ↦ walkerChristoffel a z i k m) j x.1 +
          ∑ l : Fin 4, (walkerChristoffel a x.1 j k l * walkerChristoffel a x.1 i l m -
            walkerChristoffel a x.1 i k l * walkerChristoffel a x.1 j l m)) •
          coordField O m x := by
  let cov := (walkerMetric O a ha).leviCivitaConnection
  rw [cov.curvatureTensor_apply x (contMDiff_coordField O i) (contMDiff_coordField O j)
      (contMDiff_coordField O k),
    curvatureOperator_apply, mlieBracket_coordField, map_zero, sub_zero]
  change (walkerMetric O a ha).leviCivitaConnection
      (fun y ↦ (walkerMetric O a ha).leviCivitaConnection (coordField O k) y (coordField O j y))
      x (coordField O i x) -
    (walkerMetric O a ha).leviCivitaConnection
      (fun y ↦ (walkerMetric O a ha).leviCivitaConnection (coordField O k) y (coordField O i y))
      x (coordField O j x) = _
  rw [leviCivita_leviCivita_coordField, leviCivita_leviCivita_coordField, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← sub_smul]
  congr 1
  rw [Finset.sum_sub_distrib]
  ring

private def fin4Sel (a0 a1 a2 a3 : ℝ) (i : Fin 4) : ℝ :=
  match i.val with
  | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3

@[simp] private theorem fin4Sel_0 (a0 a1 a2 a3 : ℝ) : fin4Sel a0 a1 a2 a3 0 = a0 := rfl
@[simp] private theorem fin4Sel_1 (a0 a1 a2 a3 : ℝ) : fin4Sel a0 a1 a2 a3 1 = a1 := rfl
@[simp] private theorem fin4Sel_2 (a0 a1 a2 a3 : ℝ) : fin4Sel a0 a1 a2 a3 2 = a2 := rfl
@[simp] private theorem fin4Sel_3 (a0 a1 a2 a3 : ℝ) : fin4Sel a0 a1 a2 a3 3 = a3 := rfl

private def gramTable (r : ℝ) (i j : Fin 4) : ℝ :=
  fin4Sel (fin4Sel 0 0 1 0 j) (fin4Sel 0 0 0 1 j) (fin4Sel 1 0 r 0 j) (fin4Sel 0 1 0 r j) i

private def invTable (r : ℝ) (i j : Fin 4) : ℝ :=
  match i.val, j.val with
  | 0, 0 => -r | 1, 1 => -r
  | 0, 2 => 1 | 2, 0 => 1 | 1, 3 => 1 | 3, 1 => 1
  | _, _ => 0

private theorem walkerGramMatrix_eq_gramTable (r : ℝ) (i j : Fin 4) :
    walkerGramMatrix r i j = gramTable r i j := by
  rw [walkerGramMatrix_def]
  rcases i with ⟨_ | _ | _ | _ | i, hi⟩ <;> (try omega) <;>
    rcases j with ⟨_ | _ | _ | _ | j, hj⟩ <;> (try omega) <;> rfl

private theorem walkerInvMatrix_eq_invTable (r : ℝ) (i j : Fin 4) :
    walkerInvMatrix r i j = invTable r i j := by
  rw [walkerInvMatrix_def]
  rcases i with ⟨_ | _ | _ | _ | i, hi⟩ <;> (try omega) <;>
    rcases j with ⟨_ | _ | _ | _ | j, hj⟩ <;> (try omega) <;> rfl

private theorem forall_fin4 {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i := by
  intro i; rcases i with ⟨_ | _ | _ | _ | i, hi⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · omega

private theorem forall_fin4_lt {P : Fin 4 → Fin 4 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3)
    (h12 : P 1 2) (h13 : P 1 3) (h23 : P 2 3) :
    ∀ i j : Fin 4, i < j → P i j := by
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> intro h <;>
    first | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23 | omega

/-- Skew-symmetric evaluation of a five-component active Walker bivector vector on indices
$(p, q) \in \mathrm{Fin}\,4 \times \mathrm{Fin}\,4$. -/
def walkerEvalBiv (p q : Fin 4) (c0 c1 c2 c3 c4 : ℝ) : ℝ :=
  match p.val, q.val with
  | 0, 2 => c0 | 2, 0 => -c0
  | 0, 3 => c1 | 3, 0 => -c1
  | 1, 2 => c2 | 2, 1 => -c2
  | 1, 3 => c3 | 3, 1 => -c3
  | 2, 3 => c4 | 3, 2 => -c4
  | _, _ => 0

private theorem walkerEvalBiv_eq_sel (p q : Fin 4) (c0 c1 c2 c3 c4 : ℝ) :
    walkerEvalBiv p q c0 c1 c2 c3 c4 =
      fin4Sel (fin4Sel 0 0 c0 c1 q) (fin4Sel 0 0 c2 c3 q)
        (fin4Sel (-c0) (-c2) 0 c4 q) (fin4Sel (-c1) (-c3) (-c4) 0 q) p := by
  revert p q
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl

private theorem walkerEvalBiv_swap (p q : Fin 4) (c0 c1 c2 c3 c4 : ℝ) :
    walkerEvalBiv q p c0 c1 c2 c3 c4 = -walkerEvalBiv p q c0 c1 c2 c3 c4 := by
  rcases p with ⟨_ | _ | _ | _ | p, hp⟩ <;> (try omega) <;>
    rcases q with ⟨_ | _ | _ | _ | q, hq⟩ <;> (try omega) <;>
    simp [walkerEvalBiv]

private theorem walkerEvalBiv_neg (p q : Fin 4) (c0 c1 c2 c3 c4 : ℝ) :
    walkerEvalBiv p q (-c0) (-c1) (-c2) (-c3) (-c4) = -walkerEvalBiv p q c0 c1 c2 c3 c4 := by
  rcases p with ⟨_ | _ | _ | _ | p, hp⟩ <;> (try omega) <;>
    rcases q with ⟨_ | _ | _ | _ | q, hq⟩ <;> (try omega) <;>
    simp [walkerEvalBiv]

/-- Explicit coordinate table $R_{ijkl}(x)$ of the $(0, 4)$ Riemann curvature tensor of the Walker
metric $g_a$ in standard coordinates $(x_1, x_2, x_3, x_4)$. -/
def walkerRiemannEntry (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (i j k l : Fin 4) : ℝ :=
  let r1313 := (1 / 2) * pderiv2 a 0 0 x
  let r1323 := (1 / 2) * pderiv2 a 0 1 x
  let r1334 := (1 / 4) * (pderiv1 a 0 x * pderiv1 a 1 x - 2 * pderiv2 a 0 3 x)
  let r1434 := (1 / 4) * (2 * pderiv2 a 0 2 x - pderiv1 a 0 x ^ 2)
  let r2323 := (1 / 2) * pderiv2 a 1 1 x
  let r2334 := (1 / 4) * (pderiv1 a 1 x ^ 2 - 2 * pderiv2 a 1 3 x)
  let r2434 := (1 / 4) * (2 * pderiv2 a 1 2 x - pderiv1 a 0 x * pderiv1 a 1 x)
  let r3434 := (1 / 4) * (2 * pderiv2 a 2 2 x + 2 * pderiv2 a 3 3 x -
    a x * pderiv1 a 0 x ^ 2 - a x * pderiv1 a 1 x ^ 2)
  walkerEvalBiv i j
    (walkerEvalBiv k l r1313 0 r1323 0 r1334)
    (walkerEvalBiv k l 0 r1313 0 r1323 r1434)
    (walkerEvalBiv k l r1323 0 r2323 0 r2334)
    (walkerEvalBiv k l 0 r1323 0 r2323 r2434)
    (walkerEvalBiv k l r1334 r1434 r2334 r2434 r3434)

/-- Definitional unfolding of `walkerRiemannEntry`. -/
theorem walkerRiemannEntry_def (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (i j k l : Fin 4) :
    walkerRiemannEntry a x i j k l =
      let r1313 := (1 / 2) * pderiv2 a 0 0 x
      let r1323 := (1 / 2) * pderiv2 a 0 1 x
      let r1334 := (1 / 4) * (pderiv1 a 0 x * pderiv1 a 1 x - 2 * pderiv2 a 0 3 x)
      let r1434 := (1 / 4) * (2 * pderiv2 a 0 2 x - pderiv1 a 0 x ^ 2)
      let r2323 := (1 / 2) * pderiv2 a 1 1 x
      let r2334 := (1 / 4) * (pderiv1 a 1 x ^ 2 - 2 * pderiv2 a 1 3 x)
      let r2434 := (1 / 4) * (2 * pderiv2 a 1 2 x - pderiv1 a 0 x * pderiv1 a 1 x)
      let r3434 := (1 / 4) * (2 * pderiv2 a 2 2 x + 2 * pderiv2 a 3 3 x -
        a x * pderiv1 a 0 x ^ 2 - a x * pderiv1 a 1 x ^ 2)
      walkerEvalBiv i j
        (walkerEvalBiv k l r1313 0 r1323 0 r1334)
        (walkerEvalBiv k l 0 r1313 0 r1323 r1434)
        (walkerEvalBiv k l r1323 0 r2323 0 r2334)
        (walkerEvalBiv k l 0 r1323 0 r2323 r2434)
        (walkerEvalBiv k l r1334 r1434 r2334 r2434 r3434) := by rfl

/-- Antisymmetry of `walkerRiemannEntry` in `(i, j)`. -/
theorem walkerRiemannEntry_antisymm_left (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (i j k l : Fin 4) :
    walkerRiemannEntry a x j i k l = -walkerRiemannEntry a x i j k l :=
  walkerEvalBiv_swap i j _ _ _ _ _

/-- Diagonal vanishing of `walkerRiemannEntry` in `(i, i)`. -/
@[simp]
theorem walkerRiemannEntry_self_left (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (i k l : Fin 4) :
    walkerRiemannEntry a x i i k l = 0 := by
  have h := walkerRiemannEntry_antisymm_left a x i i k l
  linarith

/-- Antisymmetry of `walkerRiemannEntry` in `(k, l)`. -/
theorem walkerRiemannEntry_antisymm_right (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (i j k l : Fin 4) :
    walkerRiemannEntry a x i j l k = -walkerRiemannEntry a x i j k l := by
  dsimp only [walkerRiemannEntry]
  simp only [walkerEvalBiv_swap k l, walkerEvalBiv_neg]

/-- Diagonal vanishing of `walkerRiemannEntry` in `(k, k)`. -/
@[simp]
theorem walkerRiemannEntry_self_right (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (i j k : Fin 4) :
    walkerRiemannEntry a x i j k k = 0 := by
  have h := walkerRiemannEntry_antisymm_right a x i j k k
  linarith

/-- Pair-interchange symmetry of `walkerRiemannEntry`:
`walkerRiemannEntry a x i j k l = walkerRiemannEntry a x k l i j`. -/
theorem walkerRiemannEntry_swap_pairs (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (i j k l : Fin 4) :
    walkerRiemannEntry a x i j k l = walkerRiemannEntry a x k l i j := by
  have hlt : ∀ p q : Fin 4, p < q → ∀ r s : Fin 4, r < s →
      walkerRiemannEntry a x p q r s = walkerRiemannEntry a x r s p q := by
    refine forall_fin4_lt ?_ ?_ ?_ ?_ ?_ ?_ <;>
      refine forall_fin4_lt ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
  rcases lt_trichotomy i j with hij | rfl | hji
  · rcases lt_trichotomy k l with hkl | rfl | hlk
    · exact hlt i j hij k l hkl
    · simp
    · rw [walkerRiemannEntry_antisymm_right a x i j l k,
        walkerRiemannEntry_antisymm_left a x l k i j, hlt i j hij l k hlk]
  · simp
  · rcases lt_trichotomy k l with hkl | rfl | hlk
    · rw [walkerRiemannEntry_antisymm_left a x j i k l,
        walkerRiemannEntry_antisymm_right a x k l j i, hlt j i hji k l hkl]
    · simp
    · rw [walkerRiemannEntry_antisymm_left a x j i k l,
        walkerRiemannEntry_antisymm_right a x j i l k,
        walkerRiemannEntry_antisymm_left a x l k i j,
        walkerRiemannEntry_antisymm_right a x l k j i, hlt j i hji l k hlk]

private def christoffelTable (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (i j k : Fin 4) : ℝ :=
  fin4Sel
    (fin4Sel 0 0 (fin4Sel ((1 / 2) * pderiv1 a 0 x) 0 0 0 k)
      (fin4Sel 0 ((1 / 2) * pderiv1 a 0 x) 0 0 k) j)
    (fin4Sel 0 0 (fin4Sel ((1 / 2) * pderiv1 a 1 x) 0 0 0 k)
      (fin4Sel 0 ((1 / 2) * pderiv1 a 1 x) 0 0 k) j)
    (fin4Sel (fin4Sel ((1 / 2) * pderiv1 a 0 x) 0 0 0 k)
      (fin4Sel ((1 / 2) * pderiv1 a 1 x) 0 0 0 k)
      (fin4Sel ((1 / 2) * (a x * pderiv1 a 0 x + pderiv1 a 2 x))
        ((1 / 2) * (a x * pderiv1 a 1 x - pderiv1 a 3 x))
        (-(1 / 2) * pderiv1 a 0 x) (-(1 / 2) * pderiv1 a 1 x) k)
      (fin4Sel ((1 / 2) * pderiv1 a 3 x) ((1 / 2) * pderiv1 a 2 x) 0 0 k) j)
    (fin4Sel (fin4Sel 0 ((1 / 2) * pderiv1 a 0 x) 0 0 k)
      (fin4Sel 0 ((1 / 2) * pderiv1 a 1 x) 0 0 k)
      (fin4Sel ((1 / 2) * pderiv1 a 3 x) ((1 / 2) * pderiv1 a 2 x) 0 0 k)
      (fin4Sel ((1 / 2) * (a x * pderiv1 a 0 x - pderiv1 a 2 x))
        ((1 / 2) * (a x * pderiv1 a 1 x + pderiv1 a 3 x))
        (-(1 / 2) * pderiv1 a 0 x) (-(1 / 2) * pderiv1 a 1 x) k) j) i

private def spderiv2 (a : (Fin 4 → ℝ) → ℝ) (p q : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  fin4Sel
    (fin4Sel (pderiv2 a 0 0 x) (pderiv2 a 0 1 x) (pderiv2 a 0 2 x) (pderiv2 a 0 3 x) q)
    (fin4Sel (pderiv2 a 0 1 x) (pderiv2 a 1 1 x) (pderiv2 a 1 2 x) (pderiv2 a 1 3 x) q)
    (fin4Sel (pderiv2 a 0 2 x) (pderiv2 a 1 2 x) (pderiv2 a 2 2 x) (pderiv2 a 2 3 x) q)
    (fin4Sel (pderiv2 a 0 3 x) (pderiv2 a 1 3 x) (pderiv2 a 2 3 x) (pderiv2 a 3 3 x) q) p

private theorem pderiv2_eq_spderiv2 {O : Opens (Fin 4 → ℝ)} {a : (Fin 4 → ℝ) → ℝ}
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (p q : Fin 4) :
    pderiv2 a p q x.1 = spderiv2 a p q x.1 := by
  revert p q
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    first | rfl | exact pderiv2_comm O.isOpen ha x.2 _ _

private def christoffelDerivTable (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (i j k m : Fin 4) : ℝ :=
  fin4Sel
    (fin4Sel 0 0 (fin4Sel ((1 / 2) * spderiv2 a 0 i x) 0 0 0 m)
      (fin4Sel 0 ((1 / 2) * spderiv2 a 0 i x) 0 0 m) k)
    (fin4Sel 0 0 (fin4Sel ((1 / 2) * spderiv2 a 1 i x) 0 0 0 m)
      (fin4Sel 0 ((1 / 2) * spderiv2 a 1 i x) 0 0 m) k)
    (fin4Sel (fin4Sel ((1 / 2) * spderiv2 a 0 i x) 0 0 0 m)
      (fin4Sel ((1 / 2) * spderiv2 a 1 i x) 0 0 0 m)
      (fin4Sel
        ((1 / 2) * (pderiv1 a i x * pderiv1 a 0 x + a x * spderiv2 a 0 i x + spderiv2 a 2 i x))
        ((1 / 2) * (pderiv1 a i x * pderiv1 a 1 x + a x * spderiv2 a 1 i x - spderiv2 a 3 i x))
        (-(1 / 2) * spderiv2 a 0 i x) (-(1 / 2) * spderiv2 a 1 i x) m)
      (fin4Sel ((1 / 2) * spderiv2 a 3 i x) ((1 / 2) * spderiv2 a 2 i x) 0 0 m) k)
    (fin4Sel (fin4Sel 0 ((1 / 2) * spderiv2 a 0 i x) 0 0 m)
      (fin4Sel 0 ((1 / 2) * spderiv2 a 1 i x) 0 0 m)
      (fin4Sel ((1 / 2) * spderiv2 a 3 i x) ((1 / 2) * spderiv2 a 2 i x) 0 0 m)
      (fin4Sel
        ((1 / 2) * (pderiv1 a i x * pderiv1 a 0 x + a x * spderiv2 a 0 i x - spderiv2 a 2 i x))
        ((1 / 2) * (pderiv1 a i x * pderiv1 a 1 x + a x * spderiv2 a 1 i x + spderiv2 a 3 i x))
        (-(1 / 2) * spderiv2 a 0 i x) (-(1 / 2) * spderiv2 a 1 i x) m) k) j

private theorem coordBasis_repr_sum_smul (O : Opens (Fin 4 → ℝ)) (x : O)
    (f : Fin 4 → ℝ) (m : Fin 4) :
    (coordBasis O x).repr (∑ k : Fin 4, f k • coordField O k x) m = f m := by
  rw [Fin.sum_univ_four]
  rcases m with ⟨_ | _ | _ | _ | m, hm⟩ <;> (try omega) <;> simp

private theorem walkerChristoffel_eq_christoffelTable {O : Opens (Fin 4 → ℝ)}
    {a : (Fin 4 → ℝ) → ℝ} (ha : ContDiffOn ℝ ∞ a O) {z : Fin 4 → ℝ} (hz : z ∈ O)
    (i j m : Fin 4) :
    walkerChristoffel a z i j m = christoffelTable a z i j m := by
  let y : O := ⟨z, hz⟩
  have hrepr :
      (coordBasis O y).repr
          ((walkerMetric O a ha).leviCivitaConnection (coordField O j) y (coordField O i y)) m =
        walkerChristoffel a z i j m := by
    rw [leviCivita_coordField, coordBasis_repr_sum_smul]
  rw [← hrepr]; clear hrepr; revert i j m
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_
  · refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [christoffelTable]
  · refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [christoffelTable]
  · rw [leviCivita_coordField_0_2]; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [christoffelTable, y]
  · rw [leviCivita_coordField_0_3]; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [christoffelTable, y]
  · refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [christoffelTable]
  · refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [christoffelTable]
  · rw [leviCivita_coordField_1_2]; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [christoffelTable, y]
  · rw [leviCivita_coordField_1_3]; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [christoffelTable, y]
  · rw [leviCivita_coordField_2_0]; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [christoffelTable, y]
  · rw [leviCivita_coordField_2_1]; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [christoffelTable, y]
  · rw [leviCivita_coordField_2_2]; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [christoffelTable, y]
  · rw [leviCivita_coordField_2_3]; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [christoffelTable, y]
  · rw [leviCivita_coordField_3_0]; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [christoffelTable, y]
  · rw [leviCivita_coordField_3_1]; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [christoffelTable, y]
  · rw [leviCivita_coordField_3_2]; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [christoffelTable, y]
  · rw [leviCivita_coordField_3_3]; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [christoffelTable, y]

private theorem pderiv1_half_mul_add {O : Opens (Fin 4 → ℝ)} {a : (Fin 4 → ℝ) → ℝ}
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (p q i : Fin 4) :
    pderiv1 (fun z ↦ (1 / 2) * (a z * pderiv1 a p z + pderiv1 a q z)) i x.1 =
      (1 / 2) * (pderiv1 a i x.1 * pderiv1 a p x.1 + a x.1 * spderiv2 a p i x.1 +
        spderiv2 a q i x.1) := by
  have had : DifferentiableAt ℝ a x.1 := differentiableAt_of_contDiffOn O.isOpen ha x.2
  have hpd : DifferentiableAt ℝ (pderiv1 a p) x.1 := differentiableAt_pderiv1 O.isOpen ha x.2 p
  have hqd : DifferentiableAt ℝ (pderiv1 a q) x.1 := differentiableAt_pderiv1 O.isOpen ha x.2 q
  have hmul : DifferentiableAt ℝ (fun z ↦ a z * pderiv1 a p z) x.1 := had.mul hpd
  rw [pderiv1_smul, pderiv1_add hmul hqd, pderiv1_mul had hpd, ← pderiv2_apply, ← pderiv2_apply,
    pderiv2_eq_spderiv2 ha x p i, pderiv2_eq_spderiv2 ha x q i]

private theorem pderiv1_half_mul_sub {O : Opens (Fin 4 → ℝ)} {a : (Fin 4 → ℝ) → ℝ}
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (p q i : Fin 4) :
    pderiv1 (fun z ↦ (1 / 2) * (a z * pderiv1 a p z - pderiv1 a q z)) i x.1 =
      (1 / 2) * (pderiv1 a i x.1 * pderiv1 a p x.1 + a x.1 * spderiv2 a p i x.1 -
        spderiv2 a q i x.1) := by
  have had : DifferentiableAt ℝ a x.1 := differentiableAt_of_contDiffOn O.isOpen ha x.2
  have hpd : DifferentiableAt ℝ (pderiv1 a p) x.1 := differentiableAt_pderiv1 O.isOpen ha x.2 p
  have hqd : DifferentiableAt ℝ (pderiv1 a q) x.1 := differentiableAt_pderiv1 O.isOpen ha x.2 q
  have hmul : DifferentiableAt ℝ (fun z ↦ a z * pderiv1 a p z) x.1 := had.mul hpd
  rw [pderiv1_smul, pderiv1_sub hmul hqd, pderiv1_mul had hpd, ← pderiv2_apply, ← pderiv2_apply,
    pderiv2_eq_spderiv2 ha x p i, pderiv2_eq_spderiv2 ha x q i]

private theorem pderiv1_const_mul_pderiv1 {O : Opens (Fin 4 → ℝ)} {a : (Fin 4 → ℝ) → ℝ}
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (c : ℝ) (p i : Fin 4) :
    pderiv1 (fun y ↦ c * pderiv1 a p y) i x.1 = c * spderiv2 a p i x.1 := by
  rw [pderiv1_smul, ← pderiv2_apply, pderiv2_eq_spderiv2 ha x p i]

private theorem pderiv1_walkerChristoffel_eq {O : Opens (Fin 4 → ℝ)} {a : (Fin 4 → ℝ) → ℝ}
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i j k m : Fin 4) :
    pderiv1 (fun z ↦ walkerChristoffel a z j k m) i x.1 =
      christoffelDerivTable a x.1 i j k m := by
  have heq : pderiv1 (fun z ↦ walkerChristoffel a z j k m) i x.1 =
      pderiv1 (fun z ↦ christoffelTable a z j k m) i x.1 := by
    refine pderiv1_congr_of_eventuallyEq ?_ i
    filter_upwards [O.isOpen.mem_nhds x.2] with z hz
    exact walkerChristoffel_eq_christoffelTable ha hz j k m
  rw [heq]; clear heq; revert j k m
  refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    first
    | exact pderiv1_const 0 i x.1
    | exact pderiv1_const_mul_pderiv1 ha x _ _ i
    | exact pderiv1_half_mul_add ha x _ _ i
    | exact pderiv1_half_mul_sub ha x _ _ i

private theorem riemannFour_walkerMetric_lt (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i j k l : Fin 4) (hij : i < j) (hkl : k < l) :
    riemannFour (walkerMetric O a ha) x (coordField O i x) (coordField O j x)
        (coordField O k x) (coordField O l x) =
      walkerRiemannEntry a x.1 i j k l := by
  rw [riemannFour_def, curvatureTensor_walkerMetric_eq_christoffel]
  simp only [map_sum, sum_apply, map_smul, smul_apply, walkerMetric_coordField, smul_eq_mul,
    pderiv1_walkerChristoffel_eq ha x, walkerChristoffel_eq_christoffelTable ha x.2,
    walkerGramMatrix_eq_gramTable]
  simp only [Fin.sum_univ_four, walkerRiemannEntry, walkerEvalBiv_eq_sel]
  revert k l hkl; revert i j hij
  refine forall_fin4_lt ?_ ?_ ?_ ?_ ?_ ?_ <;>
    refine forall_fin4_lt ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · dsimp only [christoffelDerivTable, spderiv2, christoffelTable, gramTable,
        fin4Sel_0, fin4Sel_1, fin4Sel_2, fin4Sel_3]
      ring

/-- **Full $(0, 4)$ Riemann curvature tensor of `walkerMetric` in the coordinate frame**:
$R_{ijkl} = g_a(\mathcal{R}(\partial_i, \partial_j)\partial_k, \partial_l)$ equals
`walkerRiemannEntry a x.1 i j k l` for all $i, j, k, l \in \mathrm{Fin}\,4$. -/
theorem riemannFour_walkerMetric_coordField (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i j k l : Fin 4) :
    riemannFour (walkerMetric O a ha) x (coordField O i x) (coordField O j x)
        (coordField O k x) (coordField O l x) =
      walkerRiemannEntry a x.1 i j k l := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rcases lt_trichotomy k l with hkl | rfl | hlk
    · exact riemannFour_walkerMetric_lt O a ha x i j k l hij hkl
    · simp
    · rw [riemannFour_antisymm_right, walkerRiemannEntry_antisymm_right,
        riemannFour_walkerMetric_lt O a ha x i j l k hij hlk]
  · simp
  · rcases lt_trichotomy k l with hkl | rfl | hlk
    · rw [riemannFour_antisymm_left, walkerRiemannEntry_antisymm_left,
        riemannFour_walkerMetric_lt O a ha x j i k l hji hkl]
    · simp
    · rw [riemannFour_antisymm_left, riemannFour_antisymm_right,
        walkerRiemannEntry_antisymm_left, walkerRiemannEntry_antisymm_right,
        riemannFour_walkerMetric_lt O a ha x j i l k hji hlk]

/-- **Full $(1, 3)$ curvature tensor of `walkerMetric` in the coordinate frame**, obtained by
raising the fourth index of `walkerRiemannEntry` via `walkerInvMatrix`. -/
theorem curvatureTensor_walkerMetric_coordField (O : Opens (Fin 4 → ℝ))
    (a : (Fin 4 → ℝ) → ℝ) (ha : ContDiffOn ℝ ∞ a O) (x : O) (i j k : Fin 4) :
    (walkerMetric O a ha).leviCivitaConnection.curvatureTensor x
        (coordField O i x) (coordField O j x) (coordField O k x) =
      ∑ m : Fin 4,
        (∑ l : Fin 4, walkerRiemannEntry a x.1 i j k l * walkerInvMatrix (a x.1) l m) •
          coordField O m x := by
  let g := walkerMetric O a ha
  let lhs := g.leviCivitaConnection.curvatureTensor x
    (coordField O i x) (coordField O j x) (coordField O k x)
  let rhs := ∑ m : Fin 4,
    (∑ l : Fin 4, walkerRiemannEntry a x.1 i j k l * walkerInvMatrix (a x.1) l m) •
      coordField O m x
  suffices h : ∀ p : Fin 4, g x lhs (coordField O p x) = g x rhs (coordField O p x) by
    rw [← sub_eq_zero]
    refine (g.nondegenerate x).1 (lhs - rhs) fun w ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, eq_sum_coordField O x w, map_sum]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [map_smul, ContinuousLinearMap.map_sub, sub_apply, h p, sub_self, smul_zero]
  intro p
  have hlhs : g x lhs (coordField O p x) = walkerRiemannEntry a x.1 i j k p :=
    riemannFour_walkerMetric_coordField O a ha x i j k p
  rw [hlhs]
  simp only [rhs, g, map_sum, sum_apply, map_smul, smul_apply, walkerMetric_coordField,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hmul (l : Fin 4) :
      ∑ m : Fin 4, walkerRiemannEntry a x.1 i j k l * walkerInvMatrix (a x.1) l m *
          walkerGramMatrix (a x.1) m p =
        walkerRiemannEntry a x.1 i j k l *
          (walkerInvMatrix (a x.1) * walkerGramMatrix (a x.1)) l p := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [hmul, walkerInvMatrix_mul_walkerGramMatrix, Matrix.one_apply]
  simp

/-- Component $R_{1313} = \frac{1}{2} a_{11}$ of the $(0, 4)$ curvature tensor of $g_a$. -/
theorem riemannFour_0_2_0_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    riemannFour (walkerMetric O a ha) x (coordField O 0 x) (coordField O 2 x)
        (coordField O 0 x) (coordField O 2 x) = (1 / 2) * pderiv2 a 0 0 x.1 :=
  riemannFour_walkerMetric_coordField O a ha x 0 2 0 2

/-- Component $R_{1323} = \frac{1}{2} a_{12}$ of the $(0, 4)$ curvature tensor of $g_a$. -/
theorem riemannFour_0_2_1_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    riemannFour (walkerMetric O a ha) x (coordField O 0 x) (coordField O 2 x)
        (coordField O 1 x) (coordField O 2 x) = (1 / 2) * pderiv2 a 0 1 x.1 :=
  riemannFour_walkerMetric_coordField O a ha x 0 2 1 2

/-- Component $R_{1424} = \frac{1}{2} a_{12}$ of the $(0, 4)$ curvature tensor of $g_a$. -/
theorem riemannFour_0_3_1_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    riemannFour (walkerMetric O a ha) x (coordField O 0 x) (coordField O 3 x)
        (coordField O 1 x) (coordField O 3 x) = (1 / 2) * pderiv2 a 0 1 x.1 :=
  riemannFour_walkerMetric_coordField O a ha x 0 3 1 3

/-- Component $R_{1334} = \frac{1}{4}(a_1 a_2 - 2 a_{14})$ of the $(0, 4)$ curvature tensor of
$g_a$. -/
theorem riemannFour_0_2_2_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    riemannFour (walkerMetric O a ha) x (coordField O 0 x) (coordField O 2 x)
        (coordField O 2 x) (coordField O 3 x) =
      (1 / 4) * (pderiv1 a 0 x.1 * pderiv1 a 1 x.1 - 2 * pderiv2 a 0 3 x.1) :=
  riemannFour_walkerMetric_coordField O a ha x 0 2 2 3

/-- Component $R_{1414} = \frac{1}{2} a_{11}$ of the $(0, 4)$ curvature tensor of $g_a$. -/
theorem riemannFour_0_3_0_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    riemannFour (walkerMetric O a ha) x (coordField O 0 x) (coordField O 3 x)
        (coordField O 0 x) (coordField O 3 x) = (1 / 2) * pderiv2 a 0 0 x.1 :=
  riemannFour_walkerMetric_coordField O a ha x 0 3 0 3

/-- Component $R_{1434} = \frac{1}{4}(2 a_{13} - a_1^2)$ of the $(0, 4)$ curvature tensor of
$g_a$. -/
theorem riemannFour_0_3_2_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    riemannFour (walkerMetric O a ha) x (coordField O 0 x) (coordField O 3 x)
        (coordField O 2 x) (coordField O 3 x) =
      (1 / 4) * (2 * pderiv2 a 0 2 x.1 - pderiv1 a 0 x.1 ^ 2) :=
  riemannFour_walkerMetric_coordField O a ha x 0 3 2 3

/-- Component $R_{2323} = \frac{1}{2} a_{22}$ of the $(0, 4)$ curvature tensor of $g_a$. -/
theorem riemannFour_1_2_1_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    riemannFour (walkerMetric O a ha) x (coordField O 1 x) (coordField O 2 x)
        (coordField O 1 x) (coordField O 2 x) = (1 / 2) * pderiv2 a 1 1 x.1 :=
  riemannFour_walkerMetric_coordField O a ha x 1 2 1 2

/-- Component $R_{2334} = \frac{1}{4}(a_2^2 - 2 a_{24})$ of the $(0, 4)$ curvature tensor of
$g_a$. -/
theorem riemannFour_1_2_2_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    riemannFour (walkerMetric O a ha) x (coordField O 1 x) (coordField O 2 x)
        (coordField O 2 x) (coordField O 3 x) =
      (1 / 4) * (pderiv1 a 1 x.1 ^ 2 - 2 * pderiv2 a 1 3 x.1) :=
  riemannFour_walkerMetric_coordField O a ha x 1 2 2 3

/-- Component $R_{2424} = \frac{1}{2} a_{22}$ of the $(0, 4)$ curvature tensor of $g_a$. -/
theorem riemannFour_1_3_1_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    riemannFour (walkerMetric O a ha) x (coordField O 1 x) (coordField O 3 x)
        (coordField O 1 x) (coordField O 3 x) = (1 / 2) * pderiv2 a 1 1 x.1 :=
  riemannFour_walkerMetric_coordField O a ha x 1 3 1 3

/-- Component $R_{2434} = \frac{1}{4}(2 a_{23} - a_1 a_2)$ of the $(0, 4)$ curvature tensor of
$g_a$. -/
theorem riemannFour_1_3_2_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    riemannFour (walkerMetric O a ha) x (coordField O 1 x) (coordField O 3 x)
        (coordField O 2 x) (coordField O 3 x) =
      (1 / 4) * (2 * pderiv2 a 1 2 x.1 - pderiv1 a 0 x.1 * pderiv1 a 1 x.1) :=
  riemannFour_walkerMetric_coordField O a ha x 1 3 2 3

/-- Component $R_{3434} = \frac{1}{4}(2 a_{33} + 2 a_{44} - a a_1^2 - a a_2^2)$ of the $(0, 4)$
curvature tensor of $g_a$. -/
theorem riemannFour_2_3_2_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    riemannFour (walkerMetric O a ha) x (coordField O 2 x) (coordField O 3 x)
        (coordField O 2 x) (coordField O 3 x) =
      (1 / 4) * (2 * pderiv2 a 2 2 x.1 + 2 * pderiv2 a 3 3 x.1 -
        a x.1 * pderiv1 a 0 x.1 ^ 2 - a x.1 * pderiv1 a 1 x.1 ^ 2) :=
  riemannFour_walkerMetric_coordField O a ha x 2 3 2 3

/-- Vanishing of $R_{12kl} = 0$ on the parallel null plane $\{\partial_1, \partial_2\}$ for all
$k, l \in \mathrm{Fin}\,4$. -/
theorem riemannFour_0_1 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (k l : Fin 4) :
    riemannFour (walkerMetric O a ha) x (coordField O 0 x) (coordField O 1 x)
        (coordField O k x) (coordField O l x) = 0 :=
  riemannFour_walkerMetric_coordField O a ha x 0 1 k l

/-- Vanishing of the mixed component $R_{1423} = 0$. -/
theorem riemannFour_0_3_1_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    riemannFour (walkerMetric O a ha) x (coordField O 0 x) (coordField O 3 x)
        (coordField O 1 x) (coordField O 2 x) = 0 :=
  riemannFour_walkerMetric_coordField O a ha x 0 3 1 2

/-- Vanishing of the mixed component $R_{1314} = 0$. -/
theorem riemannFour_0_2_0_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    riemannFour (walkerMetric O a ha) x (coordField O 0 x) (coordField O 2 x)
        (coordField O 0 x) (coordField O 3 x) = 0 :=
  riemannFour_walkerMetric_coordField O a ha x 0 2 0 3

/-- Vanishing of the mixed component $R_{1324} = 0$. -/
theorem riemannFour_0_2_1_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    riemannFour (walkerMetric O a ha) x (coordField O 0 x) (coordField O 2 x)
        (coordField O 1 x) (coordField O 3 x) = 0 :=
  riemannFour_walkerMetric_coordField O a ha x 0 2 1 3

/-- Vanishing of the mixed component $R_{2324} = 0$. -/
theorem riemannFour_1_2_1_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    riemannFour (walkerMetric O a ha) x (coordField O 1 x) (coordField O 2 x)
        (coordField O 1 x) (coordField O 3 x) = 0 :=
  riemannFour_walkerMetric_coordField O a ha x 1 2 1 3

/-! ### 3. Ricci tensor and scalar curvature of `walkerMetric` -/

/-- Symmetric evaluation of the six independent Walker Ricci entries on indices
$(i, j) \in \mathrm{Fin}\,4 \times \mathrm{Fin}\,4$. -/
def walkerEvalSym (i j : Fin 4) (r02 r03 r13 r22 r23 r33 : ℝ) : ℝ :=
  match i.val, j.val with
  | 0, 2 => r02 | 2, 0 => r02
  | 0, 3 => r03 | 3, 0 => r03 | 1, 2 => r03 | 2, 1 => r03
  | 1, 3 => r13 | 3, 1 => r13
  | 2, 2 => r22
  | 2, 3 => r23 | 3, 2 => r23
  | 3, 3 => r33
  | _, _ => 0

/-- Explicit symmetric $4 \times 4$ coordinate table $\rho_{ij}(x)$ of the Ricci tensor of the
Walker metric $g_a$ in standard coordinates $(x_1, x_2, x_3, x_4)$. -/
def walkerRicciEntry (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  walkerEvalSym i j
    ((1 / 2) * pderiv2 a 0 0 x)
    ((1 / 2) * pderiv2 a 0 1 x)
    ((1 / 2) * pderiv2 a 1 1 x)
    ((1 / 2) * (pderiv1 a 1 x ^ 2 + a x * pderiv2 a 0 0 x + a x * pderiv2 a 1 1 x -
      2 * pderiv2 a 1 3 x))
    ((1 / 2) * (-pderiv1 a 0 x * pderiv1 a 1 x + pderiv2 a 0 3 x + pderiv2 a 1 2 x))
    ((1 / 2) * (pderiv1 a 0 x ^ 2 + a x * pderiv2 a 0 0 x - 2 * pderiv2 a 0 2 x +
      a x * pderiv2 a 1 1 x))

/-- Definitional unfolding of `walkerRicciEntry`. -/
theorem walkerRicciEntry_def (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    walkerRicciEntry a x i j =
      walkerEvalSym i j
        ((1 / 2) * pderiv2 a 0 0 x)
        ((1 / 2) * pderiv2 a 0 1 x)
        ((1 / 2) * pderiv2 a 1 1 x)
        ((1 / 2) * (pderiv1 a 1 x ^ 2 + a x * pderiv2 a 0 0 x + a x * pderiv2 a 1 1 x -
          2 * pderiv2 a 1 3 x))
        ((1 / 2) * (-pderiv1 a 0 x * pderiv1 a 1 x + pderiv2 a 0 3 x + pderiv2 a 1 2 x))
        ((1 / 2) * (pderiv1 a 0 x ^ 2 + a x * pderiv2 a 0 0 x - 2 * pderiv2 a 0 2 x +
          a x * pderiv2 a 1 1 x)) := by rfl

/-- Symmetry of `walkerRicciEntry` in `(i, j)`. -/
theorem walkerRicciEntry_comm (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    walkerRicciEntry a x i j = walkerRicciEntry a x j i := by
  rcases i with ⟨_ | _ | _ | _ | i, hi⟩ <;> (try omega) <;>
    rcases j with ⟨_ | _ | _ | _ | j, hj⟩ <;> (try omega) <;> rfl

/-- Smoothness of `walkerRicciEntry` on any open set $s$ where $a$ is smooth. -/
theorem contDiffOn_walkerRicciEntry {a : (Fin 4 → ℝ) → ℝ} {s : Set (Fin 4 → ℝ)}
    (hs : IsOpen s) (ha : ContDiffOn ℝ ∞ a s) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ walkerRicciEntry a x i j) s := by
  have ha0 := ContDiffOn.pderiv1 hs ha 0
  have ha1 := ContDiffOn.pderiv1 hs ha 1
  have ha00 := ContDiffOn.pderiv2 hs ha 0 0
  have ha01 := ContDiffOn.pderiv2 hs ha 0 1
  have ha02 := ContDiffOn.pderiv2 hs ha 0 2
  have ha03 := ContDiffOn.pderiv2 hs ha 0 3
  have ha11 := ContDiffOn.pderiv2 hs ha 1 1
  have ha12 := ContDiffOn.pderiv2 hs ha 1 2
  have ha13 := ContDiffOn.pderiv2 hs ha 1 3
  have hc22 : ContDiffOn ℝ ∞ (fun x ↦ (1 / 2) * (pderiv1 a 1 x ^ 2 + a x * pderiv2 a 0 0 x +
      a x * pderiv2 a 1 1 x - 2 * pderiv2 a 1 3 x)) s :=
    contDiffOn_const.mul ((((ha1.pow 2).add (ha.mul ha00)).add (ha.mul ha11)).sub
      (contDiffOn_const.mul ha13))
  have hc23 : ContDiffOn ℝ ∞ (fun x ↦ (1 / 2) * (-pderiv1 a 0 x * pderiv1 a 1 x +
      pderiv2 a 0 3 x + pderiv2 a 1 2 x)) s :=
    contDiffOn_const.mul (((ha0.neg.mul ha1).add ha03).add ha12)
  have hc33 : ContDiffOn ℝ ∞ (fun x ↦ (1 / 2) * (pderiv1 a 0 x ^ 2 + a x * pderiv2 a 0 0 x -
      2 * pderiv2 a 0 2 x + a x * pderiv2 a 1 1 x)) s :=
    contDiffOn_const.mul ((((ha0.pow 2).add (ha.mul ha00)).sub
      (contDiffOn_const.mul ha02)).add (ha.mul ha11))
  rcases i with ⟨_ | _ | _ | _ | i, hi⟩ <;> (try omega) <;>
    rcases j with ⟨_ | _ | _ | _ | j, hj⟩ <;> (try omega) <;>
    dsimp [-pderiv2_apply, walkerRicciEntry, walkerEvalSym]
  all_goals
    first
    | exact contDiffOn_const
    | exact contDiffOn_const.mul ha00
    | exact contDiffOn_const.mul ha01
    | exact contDiffOn_const.mul ha11
    | exact hc22
    | exact hc23
    | exact hc33

/-- Differentiability of `walkerRicciEntry` at any point of an open set where $a$ is smooth. -/
theorem differentiableAt_walkerRicciEntry {a : (Fin 4 → ℝ) → ℝ} {s : Set (Fin 4 → ℝ)}
    (hs : IsOpen s) (ha : ContDiffOn ℝ ∞ a s) {x : Fin 4 → ℝ} (hx : x ∈ s) (i j : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ walkerRicciEntry a y i j) x :=
  differentiableAt_of_contDiffOn hs (contDiffOn_walkerRicciEntry hs ha i j) hx

/-- **Ricci tensor of `walkerMetric` in the coordinate frame**:
$\rho(\partial_i, \partial_j) = \mathrm{walkerRicciEntry}\,a\,x\,i\,j$ for all
$i, j \in \mathrm{Fin}\,4$. -/
theorem ricciTensor_walkerMetric_coordField (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i j : Fin 4) :
    (walkerMetric O a ha).leviCivitaConnection.ricciTensor x
        (coordField O i x) (coordField O j x) =
      walkerRicciEntry a x.1 i j := by
  rw [(walkerMetric O a ha).leviCivitaConnection.ricciTensor_eq_sum x (coordBasis O x)]
  simp only [coordBasis_apply, curvatureTensor_walkerMetric_coordField, coordBasis_repr_sum_smul,
    walkerInvMatrix_eq_invTable]
  simp only [Fin.sum_univ_four]
  (rcases i with ⟨_ | _ | _ | _ | i, hi⟩ <;> (try omega) <;>
    rcases j with ⟨_ | _ | _ | _ | j, hj⟩ <;> (try omega) <;>
    simp [-pderiv2_apply, walkerRiemannEntry, walkerEvalBiv, walkerRicciEntry, walkerEvalSym,
      invTable]) <;> ring

/-- Symmetry of the Ricci tensor of `walkerMetric O a ha` on arbitrary tangent vectors. -/
theorem ricciTensor_walkerMetric_comm (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (walkerMetric O a ha).leviCivitaConnection.ricciTensor x u v =
      (walkerMetric O a ha).leviCivitaConnection.ricciTensor x v u :=
  (walkerMetric O a ha).isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x u v

/-- Vanishing Ricci component $\rho_{11} = 0$. -/
theorem ricciTensor_0_0 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.ricciTensor x
        (coordField O 0 x) (coordField O 0 x) = 0 :=
  ricciTensor_walkerMetric_coordField O a ha x 0 0

/-- Vanishing Ricci component $\rho_{12} = 0$. -/
theorem ricciTensor_0_1 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.ricciTensor x
        (coordField O 0 x) (coordField O 1 x) = 0 :=
  ricciTensor_walkerMetric_coordField O a ha x 0 1

/-- Vanishing Ricci component $\rho_{22} = 0$. -/
theorem ricciTensor_1_1 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.ricciTensor x
        (coordField O 1 x) (coordField O 1 x) = 0 :=
  ricciTensor_walkerMetric_coordField O a ha x 1 1

/-- Ricci component $\rho_{13} = \frac{1}{2} a_{11}$. -/
theorem ricciTensor_0_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.ricciTensor x
        (coordField O 0 x) (coordField O 2 x) = (1 / 2) * pderiv2 a 0 0 x.1 :=
  ricciTensor_walkerMetric_coordField O a ha x 0 2

/-- Ricci component $\rho_{14} = \frac{1}{2} a_{12}$. -/
theorem ricciTensor_0_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.ricciTensor x
        (coordField O 0 x) (coordField O 3 x) = (1 / 2) * pderiv2 a 0 1 x.1 :=
  ricciTensor_walkerMetric_coordField O a ha x 0 3

/-- Ricci component $\rho_{23} = \frac{1}{2} a_{12}$. -/
theorem ricciTensor_1_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.ricciTensor x
        (coordField O 1 x) (coordField O 2 x) = (1 / 2) * pderiv2 a 0 1 x.1 :=
  ricciTensor_walkerMetric_coordField O a ha x 1 2

/-- Ricci component $\rho_{24} = \frac{1}{2} a_{22}$. -/
theorem ricciTensor_1_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.ricciTensor x
        (coordField O 1 x) (coordField O 3 x) = (1 / 2) * pderiv2 a 1 1 x.1 :=
  ricciTensor_walkerMetric_coordField O a ha x 1 3

/-- Ricci component $\rho_{33} = \frac{1}{2}(a_2^2 + a a_{11} + a a_{22} - 2 a_{24})$. -/
theorem ricciTensor_2_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.ricciTensor x
        (coordField O 2 x) (coordField O 2 x) =
      (1 / 2) * (pderiv1 a 1 x.1 ^ 2 + a x.1 * pderiv2 a 0 0 x.1 + a x.1 * pderiv2 a 1 1 x.1 -
        2 * pderiv2 a 1 3 x.1) :=
  ricciTensor_walkerMetric_coordField O a ha x 2 2

/-- Ricci component $\rho_{34} = \frac{1}{2}(-a_1 a_2 + a_{14} + a_{23})$. -/
theorem ricciTensor_2_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.ricciTensor x
        (coordField O 2 x) (coordField O 3 x) =
      (1 / 2) * (-pderiv1 a 0 x.1 * pderiv1 a 1 x.1 + pderiv2 a 0 3 x.1 + pderiv2 a 1 2 x.1) :=
  ricciTensor_walkerMetric_coordField O a ha x 2 3

/-- Ricci component $\rho_{44} = \frac{1}{2}(a_1^2 + a a_{11} - 2 a_{13} + a a_{22})$. -/
theorem ricciTensor_3_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).leviCivitaConnection.ricciTensor x
        (coordField O 3 x) (coordField O 3 x) =
      (1 / 2) * (pderiv1 a 0 x.1 ^ 2 + a x.1 * pderiv2 a 0 0 x.1 - 2 * pderiv2 a 0 2 x.1 +
        a x.1 * pderiv2 a 1 1 x.1) :=
  ricciTensor_walkerMetric_coordField O a ha x 3 3

/-- **Scalar curvature formula for `walkerMetric`**: $\tau = a_{11} + a_{22}$ everywhere on $O$. -/
theorem scalarCurvature_walkerMetric (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    (walkerMetric O a ha).scalarCurvature (walkerMetric O a ha).leviCivitaConnection x =
      pderiv2 a 0 0 x.1 + pderiv2 a 1 1 x.1 := by
  let g := walkerMetric O a ha
  let d : Fin 4 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := fun j ↦
    ∑ k : Fin 4, walkerInvMatrix (a x.1) k j • coordField O k x
  have hd : ∀ i j : Fin 4, (g x).toBilinForm (coordBasis O x i) (d j) =
      if i = j then 1 else 0 := by
    intro i j
    simp only [ContinuousLinearMap.toBilinForm_apply, coordBasis_apply, d, map_sum, map_smul,
      g, walkerMetric_coordField, smul_eq_mul]
    have hmul : ∑ k : Fin 4, walkerInvMatrix (a x.1) k j * walkerGramMatrix (a x.1) i k =
        (walkerGramMatrix (a x.1) * walkerInvMatrix (a x.1)) i j := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hmul, walkerGramMatrix_mul_walkerInvMatrix, Matrix.one_apply]
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.scalarCurvature_def,
    LinearMap.BilinForm.metricTrace_eq_sum_of_dual (g.symm x) (g.nondegenerate x) _
      (coordBasis O x) d hd]
  simp only [coordBasis_apply, d, map_sum, map_smul, smul_eq_mul,
    ricciTensor_walkerMetric_coordField, walkerInvMatrix_eq_invTable]
  simp only [Fin.sum_univ_four]
  simp [-pderiv2_apply, invTable, walkerRicciEntry, walkerEvalSym]
  ring

/-! ### 4. Intrinsic Gray Einstein-like classes ($\mathcal{E}, \mathcal{P}, \mathcal{A},
\mathcal{B}, \mathcal{C}$) -/

section GrayClasses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- The **traceless Ricci / Einstein-type tensor** $\mathcal{F} = \rho - \frac{\tau}{n} g$ on any
smooth nondegenerate pseudo-Riemannian manifold $(M, g)$ of model dimension $n$. In dimension $4$
this equals $\rho - \frac{\tau}{4} g$. -/
def einsteinTensor (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (g.leviCivitaConnection.ricciTensor x).toContinuousBilinearMap -
    (g.scalarCurvature g.leviCivitaConnection x / (Module.finrank ℝ E : ℝ)) • g x

/-- Definitional unfolding of `einsteinTensor`. -/
theorem einsteinTensor_def (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) :
    einsteinTensor g x =
      (g.leviCivitaConnection.ricciTensor x).toContinuousBilinearMap -
        (g.scalarCurvature g.leviCivitaConnection x / (Module.finrank ℝ E : ℝ)) • g x := by rfl

/-- Pointwise evaluation of `einsteinTensor`. -/
@[simp, grind =]
theorem einsteinTensor_apply (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u v : TangentSpace I x) :
    einsteinTensor g x u v =
      g.leviCivitaConnection.ricciTensor x u v -
        (g.scalarCurvature g.leviCivitaConnection x / (Module.finrank ℝ E : ℝ)) * g x u v := by
  simp [einsteinTensor_def, LinearMap.toContinuousBilinearMap_apply]

/-- Symmetry of `einsteinTensor`. -/
theorem einsteinTensor_comm (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u v : TangentSpace I x) :
    einsteinTensor g x u v = einsteinTensor g x v u := by
  rw [einsteinTensor_apply, einsteinTensor_apply,
    g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x u v, g.apply_comm x u v]

/-- In nonzero dimension, `einsteinTensor g x` is metric-traceless with respect to `g x`. -/
theorem metricTrace_einsteinTensor
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E ≠ 0) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (einsteinTensor g x).toBilinForm = 0 := by
  have hcast : (Module.finrank ℝ (TangentSpace I x) : ℝ) = (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast
      (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I : M → Type _) x)
        |>.toLinearEquiv.finrank_eq
  have hne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdim
  have hform : (einsteinTensor g x).toBilinForm =
      g.leviCivitaConnection.ricciTensor x -
        (g.scalarCurvature g.leviCivitaConnection x / (Module.finrank ℝ E : ℝ)) •
          (g x).toBilinForm := by
    ext u v
    simp
  rw [hform, LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self, hcast, div_mul_cancel₀ _ hne,
    ← TauCeti.Manifold.ContMDiffNondegenerateMetric.scalarCurvature_def, sub_self]

/-- In dimension $4$, `einsteinTensor` evaluates as $\rho(u, v) - \frac{\tau}{4} g(u, v)$. -/
theorem einsteinTensor_apply_of_finrank_eq_four
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) (x : M) (u v : TangentSpace I x) :
    einsteinTensor g x u v =
      g.leviCivitaConnection.ricciTensor x u v -
        (g.scalarCurvature g.leviCivitaConnection x / 4) * g x u v := by
  rw [einsteinTensor_apply, hdim]
  norm_num

/-- On any four-dimensional Walker manifold, `einsteinTensor` evaluates as
$\rho(u, v) - \frac{\tau}{4} g(u, v)$. -/
theorem einsteinTensor_apply_of_isWalkerMetric
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : IsWalkerMetric g) (x : M) (u v : TangentSpace I x) :
    einsteinTensor g x u v =
      g.leviCivitaConnection.ricciTensor x u v -
        (g.scalarCurvature g.leviCivitaConnection x / 4) * g x u v :=
  einsteinTensor_apply_of_finrank_eq_four g (hg.finrank_eq_four x) x u v

/-- **Class $\mathcal{E}$ (Einstein pseudo-Riemannian metric)**: the traceless Ricci tensor
`einsteinTensor g` vanishes identically on $M$. -/
def IsEinsteinMetric (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∀ x : M, einsteinTensor g x = 0

/-- Definitional unfolding of `IsEinsteinMetric`. -/
theorem isEinsteinMetric_def
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsEinsteinMetric g ↔ ∀ x : M, einsteinTensor g x = 0 := Iff.rfl

/-- Pointwise evaluation characterization of `IsEinsteinMetric`. -/
theorem isEinsteinMetric_iff_apply
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsEinsteinMetric g ↔ ∀ (x : M) (u v : TangentSpace I x), einsteinTensor g x u v = 0 :=
  ⟨fun h x u v ↦ by simp [h x], fun h x ↦ by ext u v; exact h x u v⟩

/-- Characterization of `IsEinsteinMetric` directly in terms of $\rho = \frac{\tau}{n} g$. -/
theorem isEinsteinMetric_iff_ricciTensor_eq
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsEinsteinMetric g ↔
      ∀ (x : M) (u v : TangentSpace I x),
        g.leviCivitaConnection.ricciTensor x u v =
          (g.scalarCurvature g.leviCivitaConnection x / (Module.finrank ℝ E : ℝ)) * g x u v := by
  rw [isEinsteinMetric_iff_apply]
  refine forall_congr' fun x ↦ forall₂_congr fun u v ↦ ?_
  rw [einsteinTensor_apply, sub_eq_zero]

/-- **Class $\mathcal{P}$ (Ricci-parallel pseudo-Riemannian metric)**: the Levi-Civita covariant
derivative of the Ricci tensor vanishes identically, $(\nabla_u \rho)(v, w) = 0$. -/
def IsRicciParallelMetric
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x), g.leviCivitaConnection.derivRicciTensor x v w u = 0

/-- Definitional unfolding of `IsRicciParallelMetric`. -/
theorem isRicciParallelMetric_def
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsRicciParallelMetric g ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        g.leviCivitaConnection.derivRicciTensor x v w u = 0 := Iff.rfl

/-- Equivalence between `IsRicciParallelMetric g` and `TauCeti.Manifold.IsParallelBilin` applied to
the Ricci tensor of `g.leviCivitaConnection`. -/
theorem isRicciParallelMetric_iff_isParallelBilin
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsRicciParallelMetric g ↔
      TauCeti.Manifold.IsParallelBilin g.leviCivitaConnection
        (fun x ↦ (g.leviCivitaConnection.ricciTensor x).toContinuousBilinearMap) := by
  simp only [isRicciParallelMetric_def, TauCeti.Manifold.isParallelBilin_iff,
    CovariantDerivative.derivRicciTensor_def]

/-- Characterization of `IsRicciParallelMetric` by vanishing of the tensor field
`derivRicciTensor`. -/
theorem isRicciParallelMetric_iff_derivRicciTensor_eq_zero
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsRicciParallelMetric g ↔ ∀ x : M, g.leviCivitaConnection.derivRicciTensor x = 0 :=
  ⟨fun h x ↦ by ext v w u; exact h x u v w, fun h x u v w ↦ by simp [h x]⟩

/-- **Class $\mathcal{A}$ (cyclic-Ricci parallel / Killing-Ricci pseudo-Riemannian metric)**:
$(\nabla_u \rho)(v, w) + (\nabla_v \rho)(w, u) + (\nabla_w \rho)(u, v) = 0$ everywhere on $M$. -/
def IsCyclicRicciParallelMetric
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  g.leviCivitaConnection.IsCyclicRicciParallel

/-- Definitional unfolding of `IsCyclicRicciParallelMetric`. -/
theorem isCyclicRicciParallelMetric_def
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsCyclicRicciParallelMetric g ↔ g.leviCivitaConnection.IsCyclicRicciParallel := Iff.rfl

/-- Cyclic-sum characterization of `IsCyclicRicciParallelMetric`. -/
theorem isCyclicRicciParallelMetric_iff
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsCyclicRicciParallelMetric g ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        g.leviCivitaConnection.derivRicciTensor x v w u +
          g.leviCivitaConnection.derivRicciTensor x w u v +
          g.leviCivitaConnection.derivRicciTensor x u v w = 0 := by
  rw [isCyclicRicciParallelMetric_def, CovariantDerivative.isCyclicRicciParallel_iff]

/-- Equivalence between Gray's class $\mathcal{A}$ (`IsCyclicRicciParallelMetric`) and diagonal
Ricci parallelism (`IsDiagRicciParallel`), i.e., the Killing-tensor condition
$(\nabla_u \rho)(u, u) = 0$. -/
theorem isCyclicRicciParallelMetric_iff_isDiagRicciParallel
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsCyclicRicciParallelMetric g ↔ g.leviCivitaConnection.IsDiagRicciParallel :=
  CovariantDerivative.isCyclicRicciParallel_iff_isDiagRicciParallel_of_symm
    g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm

/-- Pointwise diagonal characterization $(\nabla_u \rho)(u, u) = 0$ of Gray's class
$\mathcal{A}$. -/
theorem isCyclicRicciParallelMetric_iff_diag
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsCyclicRicciParallelMetric g ↔
      ∀ (x : M) (u : TangentSpace I x), g.leviCivitaConnection.derivRicciTensor x u u u = 0 := by
  rw [isCyclicRicciParallelMetric_iff_isDiagRicciParallel,
    CovariantDerivative.isDiagRicciParallel_iff]

/-- **Class $\mathcal{B}$ (Ricci-Codazzi pseudo-Riemannian metric)**: the Ricci tensor satisfies
the Codazzi equation $(\nabla_u \rho)(v, w) = (\nabla_v \rho)(u, w)$ everywhere on $M$. -/
def IsRicciCodazziMetric
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x),
    g.leviCivitaConnection.derivRicciTensor x v w u =
      g.leviCivitaConnection.derivRicciTensor x u w v

/-- Definitional unfolding of `IsRicciCodazziMetric`. -/
theorem isRicciCodazziMetric_def
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsRicciCodazziMetric g ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        g.leviCivitaConnection.derivRicciTensor x v w u =
          g.leviCivitaConnection.derivRicciTensor x u w v := Iff.rfl

/-- **Class $\mathcal{C}$ (constant scalar curvature)**: the scalar curvature $\tau$ of $g$ is
constant across $M$. -/
def HasConstScalarCurvature
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∀ x y : M,
    g.scalarCurvature g.leviCivitaConnection x = g.scalarCurvature g.leviCivitaConnection y

/-- Definitional unfolding of `HasConstScalarCurvature`. -/
theorem hasConstScalarCurvature_def
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) :
    HasConstScalarCurvature g ↔
      ∀ x y : M,
        g.scalarCurvature g.leviCivitaConnection x =
          g.scalarCurvature g.leviCivitaConnection y := Iff.rfl

/-- Every scalar-flat pseudo-Riemannian metric has constant scalar curvature (belongs to class
$\mathcal{C}$). -/
theorem hasConstScalarCurvature_of_isScalarFlat
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    (h : g.IsScalarFlat g.leviCivitaConnection) :
    HasConstScalarCurvature g := fun x y ↦ by
  have hs := (g.isScalarFlat_iff g.leviCivitaConnection).mp h
  rw [hs x, hs y]

/-- Symmetry of the Levi-Civita covariant derivative of the Ricci tensor in its two Ricci slots:
$(\nabla_w \rho)(u, v) = (\nabla_w \rho)(v, u)$. -/
theorem derivRicciTensor_leviCivita_comm
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u v w : TangentSpace I x) :
    g.leviCivitaConnection.derivRicciTensor x u v w =
      g.leviCivitaConnection.derivRicciTensor x v u w := by
  rw [CovariantDerivative.derivRicciTensor_def]
  exact DFunLike.congr_fun
    (g.leviCivitaConnection.derivBilinearTensor_apply_comm
      (fun y a b ↦ g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm y a b) u v) w

/-- **Gray's intersection theorem ($\mathcal{P} = \mathcal{A} \cap \mathcal{B}$)**: a smooth
pseudo-Riemannian metric has parallel Ricci tensor if and only if it is both cyclic-Ricci parallel
and Ricci-Codazzi. -/
theorem isRicciParallelMetric_iff_cyclic_and_codazzi
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsRicciParallelMetric g ↔ IsCyclicRicciParallelMetric g ∧ IsRicciCodazziMetric g := by
  rw [isCyclicRicciParallelMetric_iff]
  constructor
  · intro hp
    refine ⟨fun x u v w ↦ ?_, fun x u v w ↦ ?_⟩
    · rw [hp x u v w, hp x v w u, hp x w u v]
      ring
    · rw [hp x u v w, hp x v u w]
  · rintro ⟨hA, hB⟩ x u v w
    have hcyc := hA x u v w
    have h1 : g.leviCivitaConnection.derivRicciTensor x w u v =
        g.leviCivitaConnection.derivRicciTensor x v w u := by
      rw [derivRicciTensor_leviCivita_comm g x w u v, ← hB x u v w]
    have h2 : g.leviCivitaConnection.derivRicciTensor x u v w =
        g.leviCivitaConnection.derivRicciTensor x v w u := by
      rw [hB x w u v, derivRicciTensor_leviCivita_comm g x w v u]
    linarith

/-- Every Ricci-parallel metric is cyclic-Ricci parallel ($\mathcal{P} \subseteq \mathcal{A}$). -/
theorem IsRicciParallelMetric.isCyclicRicciParallelMetric
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    (h : IsRicciParallelMetric g) : IsCyclicRicciParallelMetric g :=
  ((isRicciParallelMetric_iff_cyclic_and_codazzi g).mp h).1

/-- Every Ricci-parallel metric is Ricci-Codazzi ($\mathcal{P} \subseteq \mathcal{B}$). -/
theorem IsRicciParallelMetric.isRicciCodazziMetric
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    (h : IsRicciParallelMetric g) : IsRicciCodazziMetric g :=
  ((isRicciParallelMetric_iff_cyclic_and_codazzi g).mp h).2

/-- Any Einstein pseudo-Riemannian metric with constant scalar curvature has parallel Ricci tensor
($\mathcal{E} \cap \mathcal{C} \subseteq \mathcal{P}$). -/
theorem IsEinsteinMetric.isRicciParallelMetric_of_hasConstScalarCurvature
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hE : IsEinsteinMetric g) (hC : HasConstScalarCurvature g) :
    IsRicciParallelMetric g := by
  intro x u v w
  let μ : ℝ := g.scalarCurvature g.leviCivitaConnection x / (Module.finrank ℝ E : ℝ)
  have hric : (fun y : M ↦ (g.leviCivitaConnection.ricciTensor y).toContinuousBilinearMap) =
      fun y : M ↦ μ • g y := by
    funext y
    ext a b
    have hy := (isEinsteinMetric_iff_ricciTensor_eq g).mp hE y a b
    rw [hC y x] at hy
    simpa [LinearMap.toContinuousBilinearMap_apply, μ] using hy
  rw [CovariantDerivative.derivRicciTensor_def, hric]
  have hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ (μ • g y) (σ y) (τ y)) x := by
    intro σ τ hσ hτ
    have hfn : (fun y ↦ (μ • g y) (σ y) (τ y)) = fun y ↦ μ * g y (σ y) (τ y) :=
      funext fun y ↦ by simp
    rw [hfn]
    exact mdifferentiableAt_const.mul (g.mdifferentiableAt_apply hσ hτ)
  have hpair : (fun y ↦ (μ • g y) (extend E v y) (extend E w y)) =
      fun y ↦ μ * g y (extend E v y) (extend E w y) := funext fun y ↦ by simp
  rw [g.leviCivitaConnection.derivBilinearTensor_apply_eq_extend hb, hpair,
    mvfderiv_fun_mul mdifferentiableAt_const
      (g.mdifferentiableAt_apply (mdifferentiableAt_extend I E v)
        (mdifferentiableAt_extend I E w))]
  simp only [mvfderiv_const, add_apply, smul_apply, smul_eq_mul, zero_apply, mul_zero, add_zero,
    extend_apply_self]
  rw [g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
      (mdifferentiableAt_extend I E v) (mdifferentiableAt_extend I E w) u]
  simp only [extend_apply_self]
  ring

/-- Any scalar-flat Einstein pseudo-Riemannian metric has parallel Ricci tensor. -/
theorem IsEinsteinMetric.isRicciParallelMetric_of_isScalarFlat
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hE : IsEinsteinMetric g) (hS : g.IsScalarFlat g.leviCivitaConnection) :
    IsRicciParallelMetric g :=
  hE.isRicciParallelMetric_of_hasConstScalarCurvature (hasConstScalarCurvature_of_isScalarFlat hS)

end GrayClasses

/-! ### 5. Einstein tensor and five-PDE Einstein characterization of `walkerMetric` -/

/-- Pointwise evaluation of `einsteinTensor` on `walkerMetric O a ha`:
$\mathcal{F}(u, v) = \rho(u, v) - \frac{\tau}{4} g_a(u, v)$. -/
theorem einsteinTensor_walkerMetric_apply (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    einsteinTensor (walkerMetric O a ha) x u v =
      (walkerMetric O a ha).leviCivitaConnection.ricciTensor x u v -
        ((walkerMetric O a ha).scalarCurvature (walkerMetric O a ha).leviCivitaConnection x / 4) *
          walkerMetric O a ha x u v :=
  einsteinTensor_apply_of_isWalkerMetric (isWalkerMetric_walkerMetric O a ha) x u v

/-- Explicit symmetric $4 \times 4$ coordinate table $\mathcal{F}_{ij}(x)$ of the Einstein tensor
of the Walker metric $g_a$. -/
def walkerEinsteinEntry (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  walkerRicciEntry a x i j -
    ((pderiv2 a 0 0 x + pderiv2 a 1 1 x) / 4) * walkerGramMatrix (a x) i j

/-- Definitional unfolding of `walkerEinsteinEntry`. -/
theorem walkerEinsteinEntry_def (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    walkerEinsteinEntry a x i j =
      walkerRicciEntry a x i j -
        ((pderiv2 a 0 0 x + pderiv2 a 1 1 x) / 4) * walkerGramMatrix (a x) i j := by rfl

/-- Symmetry of `walkerEinsteinEntry` in `(i, j)`. -/
theorem walkerEinsteinEntry_comm (a : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    walkerEinsteinEntry a x i j = walkerEinsteinEntry a x j i := by
  rw [walkerEinsteinEntry_def, walkerEinsteinEntry_def, walkerRicciEntry_comm,
    (isSymm_walkerGramMatrix (a x)).apply i j]

/-- **Einstein tensor of `walkerMetric` in the coordinate frame**:
$\mathcal{F}(\partial_i, \partial_j) = \mathrm{walkerEinsteinEntry}\,a\,x\,i\,j$ for all
$i, j \in \mathrm{Fin}\,4$. -/
theorem einsteinTensor_walkerMetric_coordField (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i j : Fin 4) :
    einsteinTensor (walkerMetric O a ha) x (coordField O i x) (coordField O j x) =
      walkerEinsteinEntry a x.1 i j := by
  rw [einsteinTensor_walkerMetric_apply, ricciTensor_walkerMetric_coordField,
    scalarCurvature_walkerMetric, walkerMetric_coordField, walkerEinsteinEntry_def]

private theorem einsteinTensor_coordField_eq (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) (i j : Fin 4) :
    einsteinTensor (walkerMetric O a ha) x (coordField O i x) (coordField O j x) =
      walkerRicciEntry a x.1 i j -
        ((pderiv2 a 0 0 x.1 + pderiv2 a 1 1 x.1) / 4) * gramTable (a x.1) i j := by
  rw [einsteinTensor_walkerMetric_coordField, walkerEinsteinEntry_def,
    walkerGramMatrix_eq_gramTable]

/-- Vanishing Einstein tensor component $\mathcal{F}_{11} = 0$. -/
theorem einsteinTensor_0_0 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    einsteinTensor (walkerMetric O a ha) x (coordField O 0 x) (coordField O 0 x) = 0 := by
  rw [einsteinTensor_coordField_eq]
  simp [-pderiv2_apply, walkerRicciEntry, walkerEvalSym, gramTable]

/-- Vanishing Einstein tensor component $\mathcal{F}_{12} = 0$. -/
theorem einsteinTensor_0_1 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    einsteinTensor (walkerMetric O a ha) x (coordField O 0 x) (coordField O 1 x) = 0 := by
  rw [einsteinTensor_coordField_eq]
  simp [-pderiv2_apply, walkerRicciEntry, walkerEvalSym, gramTable]

/-- Vanishing Einstein tensor component $\mathcal{F}_{22} = 0$. -/
theorem einsteinTensor_1_1 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    einsteinTensor (walkerMetric O a ha) x (coordField O 1 x) (coordField O 1 x) = 0 := by
  rw [einsteinTensor_coordField_eq]
  simp [-pderiv2_apply, walkerRicciEntry, walkerEvalSym, gramTable]

/-- Einstein tensor component $\mathcal{F}_{13} = \frac{1}{4}(a_{11} - a_{22})$. -/
theorem einsteinTensor_0_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    einsteinTensor (walkerMetric O a ha) x (coordField O 0 x) (coordField O 2 x) =
      (1 / 4) * (pderiv2 a 0 0 x.1 - pderiv2 a 1 1 x.1) := by
  rw [einsteinTensor_coordField_eq]
  simp [-pderiv2_apply, walkerRicciEntry, walkerEvalSym, gramTable]; ring

/-- Einstein tensor component $\mathcal{F}_{24} = -\frac{1}{4}(a_{11} - a_{22})$. -/
theorem einsteinTensor_1_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    einsteinTensor (walkerMetric O a ha) x (coordField O 1 x) (coordField O 3 x) =
      -(1 / 4) * (pderiv2 a 0 0 x.1 - pderiv2 a 1 1 x.1) := by
  rw [einsteinTensor_coordField_eq]
  simp [-pderiv2_apply, walkerRicciEntry, walkerEvalSym, gramTable]; ring

/-- Antisymmetry relation $\mathcal{F}_{13} = -\mathcal{F}_{24}$ between off-diagonal null
pairings. -/
theorem einsteinTensor_0_2_eq_neg_1_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    einsteinTensor (walkerMetric O a ha) x (coordField O 0 x) (coordField O 2 x) =
      -einsteinTensor (walkerMetric O a ha) x (coordField O 1 x) (coordField O 3 x) := by
  rw [einsteinTensor_0_2, einsteinTensor_1_3]; ring

/-- Einstein tensor component $\mathcal{F}_{14} = \frac{1}{2} a_{12}$. -/
theorem einsteinTensor_0_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    einsteinTensor (walkerMetric O a ha) x (coordField O 0 x) (coordField O 3 x) =
      (1 / 2) * pderiv2 a 0 1 x.1 := by
  rw [einsteinTensor_coordField_eq]
  simp [-pderiv2_apply, walkerRicciEntry, walkerEvalSym, gramTable]

/-- Einstein tensor component $\mathcal{F}_{23} = \frac{1}{2} a_{12}$. -/
theorem einsteinTensor_1_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    einsteinTensor (walkerMetric O a ha) x (coordField O 1 x) (coordField O 2 x) =
      (1 / 2) * pderiv2 a 0 1 x.1 := by
  rw [einsteinTensor_coordField_eq]
  simp [-pderiv2_apply, walkerRicciEntry, walkerEvalSym, gramTable]

/-- Einstein tensor component
$\mathcal{F}_{33} = \frac{1}{4}(2 a_2^2 + a a_{11} + a a_{22} - 4 a_{24})$. -/
theorem einsteinTensor_2_2 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    einsteinTensor (walkerMetric O a ha) x (coordField O 2 x) (coordField O 2 x) =
      (1 / 4) * (2 * pderiv1 a 1 x.1 ^ 2 + a x.1 * pderiv2 a 0 0 x.1 +
        a x.1 * pderiv2 a 1 1 x.1 - 4 * pderiv2 a 1 3 x.1) := by
  rw [einsteinTensor_coordField_eq]
  simp [-pderiv2_apply, walkerRicciEntry, walkerEvalSym, gramTable]; ring

/-- Einstein tensor component $\mathcal{F}_{34} = \frac{1}{2}(-a_1 a_2 + a_{14} + a_{23})$. -/
theorem einsteinTensor_2_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    einsteinTensor (walkerMetric O a ha) x (coordField O 2 x) (coordField O 3 x) =
      (1 / 2) * (-pderiv1 a 0 x.1 * pderiv1 a 1 x.1 + pderiv2 a 0 3 x.1 + pderiv2 a 1 2 x.1) := by
  rw [einsteinTensor_coordField_eq]
  simp [-pderiv2_apply, walkerRicciEntry, walkerEvalSym, gramTable]

/-- Einstein tensor component
$\mathcal{F}_{44} = \frac{1}{4}(2 a_1^2 + a a_{11} - 4 a_{13} + a a_{22})$. -/
theorem einsteinTensor_3_3 (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) (x : O) :
    einsteinTensor (walkerMetric O a ha) x (coordField O 3 x) (coordField O 3 x) =
      (1 / 4) * (2 * pderiv1 a 0 x.1 ^ 2 + a x.1 * pderiv2 a 0 0 x.1 -
        4 * pderiv2 a 0 2 x.1 + a x.1 * pderiv2 a 1 1 x.1) := by
  rw [einsteinTensor_coordField_eq]
  simp [-pderiv2_apply, walkerRicciEntry, walkerEvalSym, gramTable]; ring

private theorem continuousBilinear_eq_zero_iff_coordField (O : Opens (Fin 4 → ℝ)) (x : O)
    (B : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ) :
    B = 0 ↔ ∀ i j : Fin 4, B (coordField O i x) (coordField O j x) = 0 := by
  refine ⟨fun h i j ↦ by simp [h], fun h ↦ ?_⟩
  ext u v
  rw [eq_sum_coordField O x u, eq_sum_coordField O x v]
  simp [map_sum, map_smul, h]

/-- **Five-PDE characterization of Einstein Walker metrics $g_a$**: `walkerMetric O a ha` is
Einstein ($\mathcal{F} = 0$) if and only if $a$ satisfies the five second-order PDEs
$a_{11} - a_{22} = 0$, $a_{12} = 0$, $2 a_2^2 + a a_{11} + a a_{22} - 4 a_{24} = 0$,
$a_1 a_2 - a_{14} - a_{23} = 0$, and $2 a_1^2 + a a_{11} + a a_{22} - 4 a_{13} = 0$ at every
point of $O$. -/
theorem isEinsteinMetric_walkerMetric_iff (O : Opens (Fin 4 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (ha : ContDiffOn ℝ ∞ a O) :
    IsEinsteinMetric (walkerMetric O a ha) ↔
      ∀ x ∈ O,
        pderiv2 a 0 0 x - pderiv2 a 1 1 x = 0 ∧
        pderiv2 a 0 1 x = 0 ∧
        2 * pderiv1 a 1 x ^ 2 + a x * pderiv2 a 0 0 x + a x * pderiv2 a 1 1 x -
          4 * pderiv2 a 1 3 x = 0 ∧
        pderiv1 a 0 x * pderiv1 a 1 x - pderiv2 a 0 3 x - pderiv2 a 1 2 x = 0 ∧
        2 * pderiv1 a 0 x ^ 2 + a x * pderiv2 a 0 0 x + a x * pderiv2 a 1 1 x -
          4 * pderiv2 a 0 2 x = 0 := by
  rw [isEinsteinMetric_def]
  simp_rw [continuousBilinear_eq_zero_iff_coordField]
  constructor
  · intro h x hx
    let p : O := ⟨x, hx⟩
    have h02 := h p 0 2; rw [einsteinTensor_0_2] at h02
    have h03 := h p 0 3; rw [einsteinTensor_0_3] at h03
    have h22 := h p 2 2; rw [einsteinTensor_2_2] at h22
    have h23 := h p 2 3; rw [einsteinTensor_2_3] at h23
    have h33 := h p 3 3; rw [einsteinTensor_3_3] at h33
    change _ = 0 at h02 h03 h22 h23 h33
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro h p
    obtain ⟨h1, h2, h3, h4, h5⟩ := h p.1 p.2
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_
    · exact einsteinTensor_0_0 O a ha p
    · exact einsteinTensor_0_1 O a ha p
    · rw [einsteinTensor_0_2]; linarith
    · rw [einsteinTensor_0_3]; linarith
    · rw [einsteinTensor_comm, einsteinTensor_0_1]
    · exact einsteinTensor_1_1 O a ha p
    · rw [einsteinTensor_1_2]; linarith
    · rw [einsteinTensor_1_3]; linarith
    · rw [einsteinTensor_comm, einsteinTensor_0_2]; linarith
    · rw [einsteinTensor_comm, einsteinTensor_1_2]; linarith
    · rw [einsteinTensor_2_2]; linarith
    · rw [einsteinTensor_2_3]; linarith
    · rw [einsteinTensor_comm, einsteinTensor_0_3]; linarith
    · rw [einsteinTensor_comm, einsteinTensor_1_3]; linarith
    · rw [einsteinTensor_comm, einsteinTensor_2_3]; linarith
    · rw [einsteinTensor_3_3]; linarith

private theorem pderiv2_const (c : ℝ) (i j : Fin 4) (x : Fin 4 → ℝ) :
    pderiv2 (fun _ ↦ c) i j x = 0 := by
  rw [pderiv2_apply, show pderiv1 (fun _ ↦ c) i = fun _ ↦ 0 from funext (pderiv1_const c i),
    pderiv1_const]

/-- Positive witness: every Walker metric with constant defining function $a(x) = c$ is Einstein,
Ricci-parallel, cyclic-Ricci parallel, Ricci-Codazzi, and scalar-flat. -/
theorem isEinsteinMetric_walkerMetric_const (O : Opens (Fin 4 → ℝ)) (c : ℝ) :
    IsEinsteinMetric (walkerMetric O (fun _ ↦ c) contDiffOn_const) ∧
      IsRicciParallelMetric (walkerMetric O (fun _ ↦ c) contDiffOn_const) ∧
      (walkerMetric O (fun _ ↦ c) contDiffOn_const).IsScalarFlat
        (walkerMetric O (fun _ ↦ c) contDiffOn_const).leviCivitaConnection := by
  have hE : IsEinsteinMetric (walkerMetric O (fun _ ↦ c) contDiffOn_const) := by
    rw [isEinsteinMetric_walkerMetric_iff]
    intro x _
    simp only [pderiv2_const, pderiv1_const]
    refine ⟨by ring, trivial, by ring, by ring, by ring⟩
  have hS : (walkerMetric O (fun _ ↦ c) contDiffOn_const).IsScalarFlat
      (walkerMetric O (fun _ ↦ c) contDiffOn_const).leviCivitaConnection := by
    rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.isScalarFlat_iff]
    intro x
    rw [scalarCurvature_walkerMetric, pderiv2_const, pderiv2_const, add_zero]
  exact ⟨hE, hE.isRicciParallelMetric_of_isScalarFlat hS, hS⟩

/-- Negative witness: the quadratic defining function $a(x) = x_1^2$ on $\mathbb{R}^4$ has
non-vanishing scalar curvature $\tau = 2$ and is not Einstein. -/
theorem not_isEinsteinMetric_walkerMetricUniv_sq :
    let a : (Fin 4 → ℝ) → ℝ := fun x ↦ x 0 ^ 2
    have ha : ContDiff ℝ ∞ a :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff.pow 2
    (∀ x : (⊤ : Opens (Fin 4 → ℝ)),
      (walkerMetricUniv a ha).scalarCurvature (walkerMetricUniv a ha).leviCivitaConnection x = 2) ∧
    ¬ IsEinsteinMetric (walkerMetricUniv a ha) := by
  intro a ha
  have hp1 (y : Fin 4 → ℝ) : pderiv1 a 0 y = 2 * y 0 := by
    have hd : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ z 0) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).differentiableAt
    have hsq : a = fun z ↦ z 0 * z 0 := funext fun z ↦ sq (z 0)
    rw [hsq, pderiv1_mul hd hd, pderiv1_coord_self]
    ring
  have hp00 (y : Fin 4 → ℝ) : pderiv2 a 0 0 y = 2 := by
    rw [pderiv2_apply, show pderiv1 a 0 = fun z ↦ 2 * z 0 from funext hp1, pderiv1_smul,
      pderiv1_coord_self]
    ring
  have hp1_1 (y : Fin 4 → ℝ) : pderiv1 a 1 y = 0 := by
    have hd : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ z 0) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).differentiableAt
    have hsq : a = fun z ↦ z 0 * z 0 := funext fun z ↦ sq (z 0)
    rw [hsq, pderiv1_mul hd hd, pderiv1_coord_ne (by decide)]
    ring
  have hp11 (y : Fin 4 → ℝ) : pderiv2 a 1 1 y = 0 := by
    rw [pderiv2_apply, show pderiv1 a 1 = fun _ ↦ 0 from funext hp1_1, pderiv1_const]
  refine ⟨fun x ↦ ?_, fun hE ↦ ?_⟩
  · rw [walkerMetricUniv_def, scalarCurvature_walkerMetric, hp00, hp11]
    ring
  · rw [walkerMetricUniv_def, isEinsteinMetric_walkerMetric_iff] at hE
    have h0 := (hE 0 (by trivial)).1
    rw [hp00, hp11] at h0
    norm_num at h0

end Papers.arxiv_2410_06445

end
