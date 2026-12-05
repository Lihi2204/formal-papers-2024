module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu,
Stanley Osher, and Wuchen Li, "Efficient Computation of Mean field Control based
Barycenters from Reaction-Diffusion Systems", arXiv:2404.01586 (v1),
https://arxiv.org/abs/2404.01586v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Papers.arxiv_2404_01586.DomainCalculus
public import Papers.arxiv_2404_01586.StoichiometryMobility
public import Papers.arxiv_2404_01586.FiniteElementSpaces

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Composite Gauss-Legendre Spacetime Quadrature and Nodal Finite Element Basis

Formalizes the composite tensor-product Gauss-Legendre spacetime and spatial quadrature rules,
polynomial and finite element bilinear pairing exactness, cell-supported nodal Gauss-Legendre
basis functions, `ℝ`-linear nodal equivalences, and discrete saddle-point Lagrangian of
`arXiv:2404.01586v1` (Section 3.1). All declarations depend only on standard Lean axioms.

## Main declarations

* `TimeQuadIdx`, `SpaceQuadIdx`, `timeQuadNode`, `timeQuadWeight`, `spaceQuadNode`,
  `spaceQuadWeight`, `discreteSpatialIntegral`, `discreteSpacetimeIntegral`,
  `discreteSpacetimeScalarPairing`, `discreteSpacetimeVecPairing`, `discreteTerminalPairing`,
  `discreteInitialPairing`.
* `discreteSpatialIntegral_eq_integral_of_cellwise_poly`,
  `discreteSpacetimeIntegral_eq_spacetimeBoxIntegral_of_cellwise_poly`,
  `discreteSpacetimeScalarPairing_eq_spacetimeBoxIntegral`,
  `discreteSpacetimeScalarPairing_deriv_time_eq_spacetimeBoxIntegral`,
  `discreteSpacetimeVecPairing_euclidGrad_eq_spacetimeBoxIntegral`,
  `discreteSpatialIntegral_mul_slice_eq_sliceBoxPairing`.
* `temporalGLBasis`, `spatialGLBasis`, `spatialFENodalEquiv`, `spacetimeFENodalEquiv`,
  `discreteMFCAction`, `discreteMFCLagrangian`.

## Source correspondence

* `arXiv:2404.01586v1`, Section 3.1, eqs. `(3.2)`, `(3.3a)`–`(3.3c)`, `(3.4)`–`(3.7)`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2404_01586

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Polynomial Topology

private lemma openTimeCell_subset_partCoordCell (T : ℝ) (N_T : ℕ) (m : Fin N_T) :
    openTimeCell T N_T m ⊆ partCoordCell 0 T N_T m := fun _ ht ↦ by
  rw [openTimeCell_def, timeGridPoint_def, timeGridPoint_def, timeStep_def] at ht
  exact open_subset_partCoordCell 0 T N_T m (by simpa using ht)
private lemma partCoordCell_subset_timeCell (T : ℝ) (N_T : ℕ) (m : Fin N_T) :
    partCoordCell 0 T N_T m ⊆ timeCell T N_T m := fun _ ht ↦ by
  have hc := partCoordCell_subset_closed 0 T N_T m ht
  rw [timeCell_def, timeGridPoint_def, timeGridPoint_def, timeStep_def]; simpa using hc
private lemma restrict_partCoordCell_eq_timeCell (T : ℝ) (N_T : ℕ) (m : Fin N_T) :
    volume.restrict (partCoordCell 0 T N_T m) = volume.restrict (timeCell T N_T m) := by
  have h : timeCell T N_T m = Set.Icc (0 + m.val * ((T - 0) / N_T))
      (0 + (m.val + 1 : ℕ) * ((T - 0) / N_T)) := by simp [timeCell_def, timeGridPoint_def]
  rw [h, restrict_partCoordCell_eq_Icc]

/-! ### 1. Composite Tensor-Product Gauss-Legendre Quadrature Nodes, Weights, and Pairings -/

section QuadratureRules
variable {d : ℕ} {T : ℝ} {a b : Fin d → ℝ} {N_T : ℕ} {M : Fin d → ℕ} {deg : ℕ}

/-- Composite temporal Gauss-Legendre quadrature index `Fin N_T × Fin (deg + 1)`. -/
abbrev TimeQuadIdx (N_T deg : ℕ) : Type := Fin N_T × Fin (deg + 1)
theorem card_timeQuadIdx (N_T deg : ℕ) :
    Fintype.card (TimeQuadIdx N_T deg) = N_T * (deg + 1) := by simp [TimeQuadIdx]
/-- Composite spatial Gauss-Legendre quadrature index pairing cell and local node tuples. -/
abbrev SpaceQuadIdx (M : Fin d → ℕ) (deg : ℕ) : Type :=
  ((r : Fin d) → Fin (M r)) × (Fin d → Fin (deg + 1))
theorem card_spaceQuadIdx (M : Fin d → ℕ) (deg : ℕ) :
    Fintype.card (SpaceQuadIdx M deg) = numSpaceCells M * (deg + 1) ^ d := by
  rw [Fintype.card_prod, card_spaceCellIdx, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Composite temporal Gauss-Legendre quadrature node on `[0, T]`. -/
def timeQuadNode (T : ℝ) (N_T deg : ℕ) (idx : TimeQuadIdx N_T deg) : ℝ :=
  timeGridPoint T N_T idx.1.val + timeStep T N_T * Quadrature.gaussLegendreUnitNodes deg idx.2
theorem timeQuadNode_def (T : ℝ) (N_T deg : ℕ) (idx : TimeQuadIdx N_T deg) :
    timeQuadNode T N_T deg idx = timeGridPoint T N_T idx.1.val +
      timeStep T N_T * Quadrature.gaussLegendreUnitNodes deg idx.2 := by rfl
theorem timeQuadNode_mem_openTimeCell (hT : 0 < T) (hNT : 1 ≤ N_T) (idx : TimeQuadIdx N_T deg) :
    timeQuadNode T N_T deg idx ∈ openTimeCell T N_T idx.1 := by
  have hξ := Quadrature.gaussLegendreUnitNodes_mem_Ioo deg idx.2
  rw [mem_openTimeCell_iff, timeQuadNode_def, timeGridPoint_def, timeGridPoint_def, Nat.cast_add,
    Nat.cast_one]
  exact ⟨lt_add_of_pos_right _ (mul_pos (timeStep_pos hT hNT) hξ.1),
    by nlinarith [timeStep_pos hT hNT, hξ.2]⟩
theorem timeQuadNode_mem_partCoordCell (hT : 0 < T) (hNT : 1 ≤ N_T) (idx : TimeQuadIdx N_T deg) :
    timeQuadNode T N_T deg idx ∈ partCoordCell 0 T N_T idx.1 :=
  openTimeCell_subset_partCoordCell T N_T idx.1 (timeQuadNode_mem_openTimeCell hT hNT idx)
theorem timeQuadNode_mem_Icc (hT : 0 < T) (hNT : 1 ≤ N_T) (idx : TimeQuadIdx N_T deg) :
    timeQuadNode T N_T deg idx ∈ Set.Icc 0 T :=
  iUnion_partCoordCell_eq_Icc hT.le hNT ▸
    mem_iUnion.mpr ⟨_, timeQuadNode_mem_partCoordCell hT hNT _⟩
theorem injective_timeQuadNode (hT : 0 < T) (hNT : 1 ≤ N_T) :
    Function.Injective (timeQuadNode T N_T deg) := fun i₁ i₂ hEq ↦ by
  have hcell : i₁.1 = i₂.1 := by
    by_contra hne; exact Set.disjoint_left.mp (pairwise_disjoint_partCoordCell hT.le hne)
      (timeQuadNode_mem_partCoordCell hT hNT i₁) (hEq ▸ timeQuadNode_mem_partCoordCell hT hNT i₂)
  refine Prod.ext hcell (Quadrature.injective_gaussLegendreUnitNodes deg ?_)
  rw [timeQuadNode_def, timeQuadNode_def, hcell] at hEq
  exact mul_left_cancel₀ (timeStep_pos hT hNT).ne' (add_left_cancel hEq)

/-- Composite temporal Gauss-Legendre quadrature weight scaled by `timeStep T N_T`. -/
def timeQuadWeight (T : ℝ) (N_T deg : ℕ) (idx : TimeQuadIdx N_T deg) : ℝ :=
  timeStep T N_T * (Quadrature.gaussLegendreUnitRule deg).weights idx.2
theorem timeQuadWeight_def (T : ℝ) (N_T deg : ℕ) (idx : TimeQuadIdx N_T deg) :
    timeQuadWeight T N_T deg idx =
      timeStep T N_T * (Quadrature.gaussLegendreUnitRule deg).weights idx.2 := by rfl
theorem timeQuadWeight_pos (hT : 0 < T) (hNT : 1 ≤ N_T) (idx : TimeQuadIdx N_T deg) :
    0 < timeQuadWeight T N_T deg idx :=
  mul_pos (timeStep_pos hT hNT) ((Quadrature.UnitRule.isPositive_iff
    (Q := Quadrature.gaussLegendreUnitRule deg)).mp
    (Quadrature.isPositive_gaussLegendreUnitRule deg) idx.2)
theorem sum_timeQuadWeight (T : ℝ) (deg : ℕ) (hNT : 1 ≤ N_T) :
    ∑ idx : TimeQuadIdx N_T deg, timeQuadWeight T N_T deg idx = T := by
  rw [Fintype.sum_prod_type]; simp only [timeQuadWeight_def, ← Finset.mul_sum,
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule deg).sum_weights, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, timeStep_apply,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega) : (N_T : ℝ) ≠ 0)]

/-- Composite tensor-product spatial Gauss-Legendre quadrature node on `boxDomain a b`. -/
def spaceQuadNode (a b : Fin d → ℝ) (M : Fin d → ℕ) (deg : ℕ) (idx : SpaceQuadIdx M deg) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun r ↦ spaceCellLower a b M idx.1 r +
  spaceStep a b M r * Quadrature.gaussLegendreUnitNodes deg (idx.2 r)
theorem spaceQuadNode_def (a b : Fin d → ℝ) (M : Fin d → ℕ) (deg : ℕ) (idx : SpaceQuadIdx M deg) :
    spaceQuadNode a b M deg idx = WithLp.toLp 2 fun r ↦ spaceCellLower a b M idx.1 r +
      spaceStep a b M r * Quadrature.gaussLegendreUnitNodes deg (idx.2 r) := by rfl
@[simp, grind =] theorem spaceQuadNode_apply (a b : Fin d → ℝ) (M : Fin d → ℕ) (deg : ℕ)
    (idx : SpaceQuadIdx M deg) (r : Fin d) : spaceQuadNode a b M deg idx r =
      spaceCellLower a b M idx.1 r +
        spaceStep a b M r * Quadrature.gaussLegendreUnitNodes deg (idx.2 r) := by rfl
theorem spaceQuadNode_mem_openSpaceCell (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r)
    (idx : SpaceQuadIdx M deg) : spaceQuadNode a b M deg idx ∈ openSpaceCell a b M idx.1 :=
  mem_openSpaceCell_iff.mpr fun r ↦ by
    have hξ := Quadrature.gaussLegendreUnitNodes_mem_Ioo deg (idx.2 r)
    have hsub := spaceCellUpper_sub_spaceCellLower a b M idx.1 r
    rw [spaceQuadNode_apply, Set.mem_Ioo]; exact ⟨lt_add_of_pos_right _
      (mul_pos (spaceStep_pos hab hM r) hξ.1), by nlinarith [spaceStep_pos hab hM r, hξ.2, hsub]⟩
theorem spaceQuadNode_mem_partSpaceCell (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r)
    (idx : SpaceQuadIdx M deg) : spaceQuadNode a b M deg idx ∈ partSpaceCell a b M idx.1 :=
  openSpaceCell_subset_partSpaceCell a b M idx.1 (spaceQuadNode_mem_openSpaceCell hab hM idx)
theorem spaceQuadNode_mem_boxDomain (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r)
    (idx : SpaceQuadIdx M deg) : spaceQuadNode a b M deg idx ∈ boxDomain a b :=
  iUnion_partSpaceCell_eq_boxDomain (fun r ↦ (hab r).le) hM ▸
    mem_iUnion.mpr ⟨idx.1, spaceQuadNode_mem_partSpaceCell hab hM idx⟩
theorem injective_spaceQuadNode (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r) :
    Function.Injective (spaceQuadNode a b M deg) := fun j₁ j₂ hEq ↦ by
  have hcell : j₁.1 = j₂.1 := by
    by_contra hne; exact Set.disjoint_left.mp
      (pairwise_disjoint_partSpaceCell (fun r ↦ (hab r).le) hne)
      (spaceQuadNode_mem_partSpaceCell hab hM j₁)
      (hEq ▸ spaceQuadNode_mem_partSpaceCell hab hM j₂)
  refine Prod.ext hcell (funext fun r ↦ Quadrature.injective_gaussLegendreUnitNodes deg ?_)
  have hr := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x r) hEq
  rw [spaceQuadNode_apply, spaceQuadNode_apply, hcell] at hr
  exact mul_left_cancel₀ (spaceStep_pos hab hM r).ne' (add_left_cancel hr)

/-- Composite tensor-product spatial Gauss-Legendre quadrature weight. -/
def spaceQuadWeight (a b : Fin d → ℝ) (M : Fin d → ℕ) (deg : ℕ) (idx : SpaceQuadIdx M deg) : ℝ :=
  ∏ r : Fin d, (spaceStep a b M r * (Quadrature.gaussLegendreUnitRule deg).weights (idx.2 r))
theorem spaceQuadWeight_def (a b : Fin d → ℝ) (M : Fin d → ℕ) (deg : ℕ)
    (idx : SpaceQuadIdx M deg) : spaceQuadWeight a b M deg idx = ∏ r : Fin d,
      (spaceStep a b M r * (Quadrature.gaussLegendreUnitRule deg).weights (idx.2 r)) := by rfl
theorem spaceQuadWeight_pos (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r)
    (idx : SpaceQuadIdx M deg) : 0 < spaceQuadWeight a b M deg idx :=
  Finset.prod_pos fun r _ ↦ mul_pos (spaceStep_pos hab hM r)
    ((Quadrature.UnitRule.isPositive_iff (Q := Quadrature.gaussLegendreUnitRule deg)).mp
      (Quadrature.isPositive_gaussLegendreUnitRule deg) (idx.2 r))
theorem sum_spaceQuadWeight (a b : Fin d → ℝ) (deg : ℕ) (hM : ∀ r, 1 ≤ M r) :
    ∑ idx : SpaceQuadIdx M deg, spaceQuadWeight a b M deg idx = ∏ r : Fin d, (b r - a r) := by
  rw [Fintype.sum_prod_type]
  have hinner (n : (r : Fin d) → Fin (M r)) :
      (∑ q : Fin d → Fin (deg + 1), spaceQuadWeight a b M deg (n, q)) =
        ∏ r : Fin d, spaceStep a b M r := by
    simp only [spaceQuadWeight_def, ← Fintype.prod_sum fun r qr ↦
      spaceStep a b M r * (Quadrature.gaussLegendreUnitRule deg).weights qr]
    exact Finset.prod_congr rfl fun r _ ↦ by
      rw [← Finset.mul_sum, (Quadrature.isExactOfDegree_gaussLegendreUnitRule deg).sum_weights,
        mul_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, card_spaceCellIdx, numSpaceCells_def,
    nsmul_eq_mul, Nat.cast_prod, ← Finset.prod_mul_distrib, spaceStep_apply]
  exact Finset.prod_congr rfl fun r _ ↦
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hM r)))

/-- Composite Gauss-Legendre discrete spatial integral on `boxDomain a b`. -/
def discreteSpatialIntegral (a b : Fin d → ℝ) (M : Fin d → ℕ) (deg : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ j : SpaceQuadIdx M deg, spaceQuadWeight a b M deg j * g (spaceQuadNode a b M deg j)
theorem discreteSpatialIntegral_def (a b : Fin d → ℝ) (M : Fin d → ℕ) (deg : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : discreteSpatialIntegral a b M deg g =
      ∑ j : SpaceQuadIdx M deg, spaceQuadWeight a b M deg j * g (spaceQuadNode a b M deg j) := by
  rfl

/-- Composite Gauss-Legendre discrete spacetime integral on `[0, T] × boxDomain a b`. -/
def discreteSpacetimeIntegral (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ i : TimeQuadIdx N_T deg, ∑ j : SpaceQuadIdx M deg, timeQuadWeight T N_T deg i *
    spaceQuadWeight a b M deg j * f (timeQuadNode T N_T deg i) (spaceQuadNode a b M deg j)
theorem discreteSpacetimeIntegral_def (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ)
    (deg : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    discreteSpacetimeIntegral T a b N_T M deg f = ∑ i : TimeQuadIdx N_T deg,
      ∑ j : SpaceQuadIdx M deg, timeQuadWeight T N_T deg i * spaceQuadWeight a b M deg j *
        f (timeQuadNode T N_T deg i) (spaceQuadNode a b M deg j) := by rfl
theorem discreteSpacetimeIntegral_eq_sum_discreteSpatialIntegral (T : ℝ) (a b : Fin d → ℝ)
    (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    discreteSpacetimeIntegral T a b N_T M deg f = ∑ i : TimeQuadIdx N_T deg,
      timeQuadWeight T N_T deg i *
        discreteSpatialIntegral a b M deg (f (timeQuadNode T N_T deg i)) := by
  simp only [discreteSpacetimeIntegral_def, discreteSpatialIntegral_def,
    Finset.mul_sum, mul_assoc]

/-- Discrete spacetime `L^2` scalar bilinear pairing via Gauss-Legendre quadrature. -/
def discreteSpacetimeScalarPairing (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ)
    (f g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦ f t x * g t x)
theorem discreteSpacetimeScalarPairing_def (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ)
    (deg : ℕ) (f g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    discreteSpacetimeScalarPairing T a b N_T M deg f g =
      discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦ f t x * g t x) := by rfl

/-- Discrete spacetime Euclidean vector-field inner-product pairing via quadrature. -/
def discreteSpacetimeVecPairing (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ)
    (u v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦ ⟪u t x, v t x⟫_ℝ)
theorem discreteSpacetimeVecPairing_def (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ)
    (deg : ℕ) (u v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    discreteSpacetimeVecPairing T a b N_T M deg u v =
      discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦ ⟪u t x, v t x⟫_ℝ) := by rfl

/-- Discrete terminal boundary pairing of `\varrho_h` against `\sum_s \phi_s(T, \cdot)`. -/
def discreteTerminalPairing {N : ℕ} (T : ℝ) (a b : Fin d → ℝ) (M : Fin d → ℕ) (deg : ℕ)
    (ϱ_h : EuclideanSpace ℝ (Fin d) → ℝ) (φ_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  discreteSpatialIntegral a b M deg (fun x ↦ ϱ_h x * ∑ s : Fin N, φ_h s T x)
theorem discreteTerminalPairing_def {N : ℕ} (T : ℝ) (a b : Fin d → ℝ) (M : Fin d → ℕ) (deg : ℕ)
    (ϱ_h : EuclideanSpace ℝ (Fin d) → ℝ) (φ_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    discreteTerminalPairing T a b M deg ϱ_h φ_h =
      discreteSpatialIntegral a b M deg (fun x ↦ ϱ_h x * ∑ s : Fin N, φ_h s T x) := by rfl

/-- Discrete initial boundary pairing of `\rho^0_h` against `\phi_h(0, \cdot)`. -/
def discreteInitialPairing {N : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (deg : ℕ)
    (ρ0_h : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  discreteSpatialIntegral a b M deg (fun x ↦ ∑ s : Fin N, ρ0_h s x * φ_h s 0 x)
theorem discreteInitialPairing_def {N : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (deg : ℕ)
    (ρ0_h : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    discreteInitialPairing a b M deg ρ0_h φ_h =
      discreteSpatialIntegral a b M deg (fun x ↦ ∑ s : Fin N, ρ0_h s x * φ_h s 0 x) := by rfl
end QuadratureRules

/-! ### 2. Polynomial Exactness on $Q^{2\mathrm{deg}+1}$ and Exactness of FEM Bilinear Pairings -/

section PolynomialExactness
variable {d : ℕ} {T : ℝ} {a b : Fin d → ℝ} {N_T : ℕ} {M : Fin d → ℕ} {deg : ℕ}

private lemma gl_sum_eq_setIntegral_Icc {c h : ℝ} (hh : 0 ≤ h) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * deg + 1) :
    (∑ q : Fin (deg + 1), h * (Quadrature.gaussLegendreUnitRule deg).weights q *
      p.eval (c + h * Quadrature.gaussLegendreUnitNodes deg q)) =
      ∫ s in Set.Icc c (c + h), p.eval s := by
  have hex := (Quadrature.isExactOfDegree_gaussLegendreUnitRule deg).evalInterval_poly c h hp
  rw [Quadrature.UnitRule.evalInterval_apply, Quadrature.gaussLegendreUnitRule_nodes, smul_eq_mul,
    Finset.mul_sum] at hex
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith),
    ← hex]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [smul_eq_mul]; ring

private lemma setIntegral_boxDomain_prod_eq_prod (c₀ c₁ : Fin d → ℝ) (f : Fin d → ℝ → ℝ) :
    (∫ x in boxDomain c₀ c₁, ∏ r : Fin d, f r (x r)) =
      ∏ r : Fin d, ∫ s in Set.Icc (c₀ r) (c₁ r), f r s := by
  have hemb : MeasurableEmbedding (@WithLp.toLp 2 (Fin d → ℝ)) :=
    MeasurableEquiv.coe_toLp (p := 2) (X := Fin d → ℝ) ▸
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' boxDomain c₀ c₁ =
      Set.univ.pi (fun r : Fin d ↦ Set.Icc (c₀ r) (c₁ r)) := by
    ext y; simp only [mem_preimage, mem_boxDomain_iff, mem_pi, mem_univ, forall_true_left]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).setIntegral_preimage_emb hemb _ (boxDomain c₀ c₁),
    hpre, volume_pi, Measure.restrict_pi_pi]; exact integral_fintype_prod_eq_prod f

private lemma integrableOn_spaceCell_of_mem_coordPolySubmodule {k_x : Fin d → ℕ}
    (n : (r : Fin d) → Fin (M r)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ FiniteElement.coordPolySubmodule k_x) : IntegrableOn f (spaceCell a b M n) :=
  (FiniteElement.contDiff_of_mem_coordPolySubmodule hf).continuous.continuousOn
    |>.integrableOn_compact (spaceCell_def a b M n ▸ isCompact_boxDomain _ _)

private lemma exists_poly_of_linear_on_spacetimeCoordPolySubmodule {d₀ : ℕ} {k_x : Fin d → ℕ}
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (hadd : ∀ f₁ ∈ FiniteElement.coordPolySubmodule k_x,
      ∀ f₂ ∈ FiniteElement.coordPolySubmodule k_x, L (f₁ + f₂) = L f₁ + L f₂)
    (hsmul : ∀ (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ),
      f ∈ FiniteElement.coordPolySubmodule k_x → L (c • f) = c * L f)
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ spacetimeCoordPolySubmodule d₀ k_x) :
    ∃ q : ℝ[X], q.natDegree ≤ d₀ ∧ ∀ t, L (p t) = q.eval t := by
  rw [spacetimeCoordPolySubmodule_def] at hp
  refine Submodule.span_induction ?_ ⟨0, by simp, fun _ ↦ ?_⟩
    (fun f₁ f₂ hf₁ hf₂ ⟨q₁, hq₁, he₁⟩ ⟨q₂, hq₂, he₂⟩ ↦ ?_)
    (fun c f hf ⟨q, hq, he⟩ ↦ ?_) hp
  · rintro _ ⟨α₀, α, h₀, hα, rfl⟩
    refine ⟨Polynomial.C (L (FiniteElement.monomialFun α)) * Polynomial.X ^ α₀,
      (Polynomial.natDegree_C_mul_le _ _).trans (by simpa using h₀), fun t ↦ ?_⟩
    dsimp only; rw [show (fun x ↦ t ^ α₀ * FiniteElement.monomialFun α x) =
      (t ^ α₀) • FiniteElement.monomialFun α from rfl,
      hsmul _ _ (FiniteElement.monomialFun_mem_coordPolySubmodule hα)]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_comm _ _
  · have h0 := hsmul 0 0 (Submodule.zero_mem _); rw [zero_smul, zero_mul] at h0; simpa using h0
  · rw [← spacetimeCoordPolySubmodule_def] at hf₁ hf₂
    refine ⟨q₁ + q₂, (Polynomial.natDegree_add_le q₁ q₂).trans (max_le hq₁ hq₂), fun t ↦ ?_⟩
    simpa [he₁ t, he₂ t] using
      hadd (f₁ t) (slice_mem_coordPolySubmodule hf₁ t) (f₂ t) (slice_mem_coordPolySubmodule hf₂ t)
  · rw [← spacetimeCoordPolySubmodule_def] at hf
    refine ⟨Polynomial.C c * q, (Polynomial.natDegree_C_mul_le c q).trans hq, fun t ↦ ?_⟩
    simpa [he t] using hsmul c (f t) (slice_mem_coordPolySubmodule hf t)

private lemma cell_quad_eq_integral_of_mem_coordPolySubmodule (hab : ∀ r, a r ≤ b r)
    (n : (r : Fin d) → Fin (M r)) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ FiniteElement.coordPolySubmodule (fun _ ↦ 2 * deg + 1)) :
    (∑ q : Fin d → Fin (deg + 1),
      spaceQuadWeight a b M deg (n, q) * p (spaceQuadNode a b M deg (n, q))) =
      ∫ x in spaceCell a b M n, p x := by
  rw [FiniteElement.coordPolySubmodule_def] at hp
  refine Submodule.span_induction ?_ (by simp) (fun f₁ f₂ hf₁ hf₂ h₁ h₂ ↦ ?_)
    (fun c f _ hf ↦ ?_) hp
  · rintro _ ⟨α, hα, rfl⟩
    simp only [spaceQuadWeight_def, FiniteElement.monomialFun_def, spaceQuadNode_apply,
      ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum fun r qr ↦ spaceStep a b M r *
      (Quadrature.gaussLegendreUnitRule deg).weights qr *
      (spaceCellLower a b M n r + spaceStep a b M r * Quadrature.gaussLegendreUnitNodes deg qr) ^
        α r, spaceCell_def, setIntegral_boxDomain_prod_eq_prod _ _ (fun r s ↦ s ^ α r)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hstep : 0 ≤ spaceStep a b M r := by
      rw [spaceStep_def]; exact div_nonneg (sub_nonneg.mpr (hab r)) (Nat.cast_nonneg (M r))
    have hup : spaceCellUpper a b M n r = spaceCellLower a b M n r + spaceStep a b M r := by
      linarith [spaceCellUpper_sub_spaceCellLower a b M n r]
    have hgl := gl_sum_eq_setIntegral_Icc (c := spaceCellLower a b M n r) hstep
      (p := Polynomial.X ^ α r) (by simpa using hα r)
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at hgl; rw [hup, hgl]
  · rw [← FiniteElement.coordPolySubmodule_def] at hf₁ hf₂
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h₁, h₂]
    exact (integral_add (integrableOn_spaceCell_of_mem_coordPolySubmodule n hf₁)
      (integrableOn_spaceCell_of_mem_coordPolySubmodule n hf₂)).symm
  · simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, hf,
      integral_const_mul]

/-- Composite spatial Gauss-Legendre exactness on cellwise coordinate-degree `2 * deg + 1`
polynomials. -/
theorem discreteSpatialIntegral_eq_integral_of_cellwise_poly (hab : ∀ r, a r ≤ b r)
    (hM : ∀ r, 1 ≤ M r) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {P : ((r : Fin d) → Fin (M r)) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : ∀ n, P n ∈ FiniteElement.coordPolySubmodule (fun _ ↦ 2 * deg + 1))
    (heq : ∀ n, ∀ x ∈ partSpaceCell a b M n, g x = P n x) :
    discreteSpatialIntegral a b M deg g = ∫ x in boxDomain a b, g x := by
  by_cases hdeg : ∃ r, a r = b r
  · obtain ⟨r₀, hr₀⟩ := hdeg
    have hw0 (j : SpaceQuadIdx M deg) : spaceQuadWeight a b M deg j = 0 :=
      spaceQuadWeight_def a b M deg j ▸
        Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [spaceStep_apply, hr₀])
    have hvol0 : volume (boxDomain a b) = 0 := by
      rw [volume_boxDomain hab, ENNReal.ofReal_eq_zero]
      exact le_of_eq (Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀]))
    rw [discreteSpatialIntegral_def, Finset.sum_eq_zero fun j _ ↦ by rw [hw0 j, zero_mul],
      Measure.restrict_eq_zero.mpr hvol0, integral_zero_measure]
  · push Not at hdeg; have hab_lt : ∀ r, a r < b r := fun r ↦ lt_of_le_of_ne (hab r) (hdeg r)
    rw [discreteSpatialIntegral_def, Fintype.sum_prod_type, setIntegral_boxDomain_eq_sum_spaceCell
      hab hM (integrableOn_boxDomain_of_cellwise_poly hab hM hP heq)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_congr rfl fun q _ ↦ by
        rw [heq n _ (spaceQuadNode_mem_partSpaceCell hab_lt hM (n, q))],
      ← restrict_partSpaceCell_eq_spaceCell,
      setIntegral_congr_fun (measurableSet_partSpaceCell a b M n) (heq n),
      restrict_partSpaceCell_eq_spaceCell,
      cell_quad_eq_integral_of_mem_coordPolySubmodule hab n (hP n)]

/-- Composite spacetime Gauss-Legendre exactness on cellwise coordinate-degree `2 * deg + 1`
spacetime polynomials. -/
theorem discreteSpacetimeIntegral_eq_spacetimeBoxIntegral_of_cellwise_poly (hT : 0 ≤ T)
    (hNT : 1 ≤ N_T) (hab : ∀ r, a r ≤ b r) (hM : ∀ r, 1 ≤ M r)
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Fin N_T × ((r : Fin d) → Fin (M r)) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : ∀ idx, P idx ∈ spacetimeCoordPolySubmodule (2 * deg + 1) (fun _ ↦ 2 * deg + 1))
    (heq : ∀ idx, ∀ t ∈ partCoordCell 0 T N_T idx.1, ∀ x ∈ partSpaceCell a b M idx.2,
      F t x = P idx t x) :
    discreteSpacetimeIntegral T a b N_T M deg F = spacetimeBoxIntegral T a b F := by
  by_cases hT0 : T = 0
  · subst hT0; have hvol0 : volume (Set.Icc (0 : ℝ) 0) = 0 := by simp
    rw [discreteSpacetimeIntegral_def, Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        by simp [timeQuadWeight_def, timeStep_apply],
      spacetimeBoxIntegral_def, Measure.restrict_eq_zero.mpr hvol0, integral_zero_measure]
  · have hT_pos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
    have hint_F : IntegrableOn (fun t ↦ ∫ x in boxDomain a b, F t x) (Set.Icc 0 T) := by
      have hp := integrableOn_spacetimeBox_of_cellwise_poly hT hNT hab hM hP heq
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hp
      exact hp.integral_prod_left
    rw [discreteSpacetimeIntegral_eq_sum_discreteSpatialIntegral, Fintype.sum_prod_type,
      spacetimeBoxIntegral_def, setIntegral_Icc_eq_sum_timeCell hT hNT hint_F]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    choose q hq_deg hq_eq using fun n : (r : Fin d) → Fin (M r) ↦
      exists_poly_of_linear_on_spacetimeCoordPolySubmodule (fun f ↦ ∫ x in spaceCell a b M n, f x)
        (fun _ hf₁ _ hf₂ ↦ integral_add (integrableOn_spaceCell_of_mem_coordPolySubmodule n hf₁)
          (integrableOn_spaceCell_of_mem_coordPolySubmodule n hf₂))
        (fun c f _ ↦ integral_const_mul c f) (hP (m, n))
    let Q : ℝ[X] := ∑ n : (r : Fin d) → Fin (M r), q n
    have hQ_deg : Q.natDegree ≤ 2 * deg + 1 :=
      (Polynomial.natDegree_sum_le Finset.univ q).trans (Finset.sup_le fun n _ ↦ hq_deg n)
    have hF_Q {t : ℝ} (ht : t ∈ partCoordCell 0 T N_T m) :
        (∫ x in boxDomain a b, F t x) = Q.eval t := by
      have hPt (n : (r : Fin d) → Fin (M r)) := slice_mem_coordPolySubmodule (hP (m, n)) t
      have hQeval : Q.eval t = ∑ n : (r : Fin d) → Fin (M r), (q n).eval t :=
        map_sum (Polynomial.evalRingHom t) q Finset.univ
      rw [setIntegral_boxDomain_eq_sum_spaceCell hab hM
        (integrableOn_boxDomain_of_cellwise_poly hab hM hPt (fun n ↦ heq (m, n) t ht)), hQeval]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← restrict_partSpaceCell_eq_spaceCell,
        setIntegral_congr_fun (measurableSet_partSpaceCell a b M n) (heq (m, n) t ht),
        restrict_partSpaceCell_eq_spaceCell, hq_eq n t]
    have hend : timeGridPoint T N_T (m.val + 1) = timeGridPoint T N_T m.val + timeStep T N_T := by
      rw [timeGridPoint_def, timeGridPoint_def, Nat.cast_add, Nat.cast_one]; ring
    rw [← restrict_partCoordCell_eq_timeCell,
      setIntegral_congr_fun (measurableSet_partCoordCell 0 T N_T m) (fun _ ht ↦ hF_Q ht),
      restrict_partCoordCell_eq_timeCell, timeCell_def, hend,
      ← gl_sum_eq_setIntegral_Icc (timeStep_pos hT_pos hNT).le hQ_deg]
    refine Finset.sum_congr rfl fun qt _ ↦ ?_
    have ht_q := timeQuadNode_mem_partCoordCell hT_pos hNT (m, qt)
    rw [discreteSpatialIntegral_eq_integral_of_cellwise_poly hab hM
      (fun n ↦ slice_mem_coordPolySubmodule (hP (m, n)) _) (fun n ↦ heq (m, n) _ ht_q),
      hF_Q ht_q, timeQuadWeight_def, timeQuadNode_def]

private lemma discreteSpacetimeIntegral_eq_of_openCell_poly (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r) {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Fin N_T × ((r : Fin d) → Fin (M r)) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : ∀ idx, P idx ∈ spacetimeCoordPolySubmodule (2 * deg + 1) (fun _ ↦ 2 * deg + 1))
    (heq : ∀ m n, ∀ t ∈ openTimeCell T N_T m, ∀ x ∈ openSpaceCell a b M n,
      F t x = P (m, n) t x) :
    discreteSpacetimeIntegral T a b N_T M deg F = spacetimeBoxIntegral T a b F := by
  let G (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    ∑ m : Fin N_T, (partCoordCell 0 T N_T m).indicator
      (fun s ↦ ∑ n : (r : Fin d) → Fin (M r), (partSpaceCell a b M n).indicator (P (m, n) s) x) t
  have hG (idx : Fin N_T × ((r : Fin d) → Fin (M r))) {t : ℝ}
      (ht : t ∈ partCoordCell 0 T N_T idx.1) {x : EuclideanSpace ℝ (Fin d)}
      (hx : x ∈ partSpaceCell a b M idx.2) : G t x = P idx t x := by
    dsimp only [G]
    rw [Finset.sum_eq_single idx.1 (fun m' _ hne ↦ Set.indicator_of_notMem
        (Set.disjoint_left.mp (pairwise_disjoint_partCoordCell hT.le hne.symm) ht) _)
        (fun h ↦ absurd (Finset.mem_univ _) h), Set.indicator_of_mem ht,
      Finset.sum_eq_single idx.2 (fun n' _ hne ↦ Set.indicator_of_notMem (Set.disjoint_left.mp
        (pairwise_disjoint_partSpaceCell (fun r ↦ (hab r).le) hne.symm) hx) _)
        (fun h ↦ absurd (Finset.mem_univ _) h), Set.indicator_of_mem hx]
  have hFG (m : Fin N_T) (n : (r : Fin d) → Fin (M r)) {t : ℝ} (ht : t ∈ openTimeCell T N_T m)
      {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openSpaceCell a b M n) : F t x = G t x := by
    rw [heq m n t ht x hx, hG (m, n) (openTimeCell_subset_partCoordCell T N_T m ht)
      (openSpaceCell_subset_partSpaceCell a b M n hx)]
  have hdisc : discreteSpacetimeIntegral T a b N_T M deg F =
      discreteSpacetimeIntegral T a b N_T M deg G := by
    rw [discreteSpacetimeIntegral_def, discreteSpacetimeIntegral_def]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hFG i.1 j.1 (timeQuadNode_mem_openTimeCell hT hNT i)
        (spaceQuadNode_mem_openSpaceCell hab hM j)]
  have hcont : spacetimeBoxIntegral T a b F = spacetimeBoxIntegral T a b G := by
    rw [spacetimeBoxIntegral_def, spacetimeBoxIntegral_def]
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
    filter_upwards [ae_mem_openTimeCell hT.le hNT] with t ht ht_Icc; obtain ⟨m, hm⟩ := ht ht_Icc
    refine integral_congr_ae ((ae_restrict_iff' (measurableSet_boxDomain a b)).mpr ?_)
    filter_upwards [ae_mem_openSpaceCell (fun r ↦ (hab r).le) hM] with x hx hx_box
    obtain ⟨n, hn⟩ := hx hx_box; exact hFG m n hm hn
  rw [hdisc, hcont]; exact discreteSpacetimeIntegral_eq_spacetimeBoxIntegral_of_cellwise_poly
    hT.le hNT (fun r ↦ (hab r).le) hM hP fun idx _ ht _ hx ↦ hG idx ht hx

/-- Exactness of the discrete spacetime `L^2` scalar pairing. -/
theorem discreteSpacetimeScalarPairing_eq_spacetimeBoxIntegral (hT : 0 ≤ T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r ≤ b r) (hM : ∀ r, 1 ≤ M r) {w φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : w ∈ spacetimeFESpaceW T a b N_T M deg)
    (hφ : φ ∈ spacetimeFESpaceV T a b N_T M (deg + 1)) :
    discreteSpacetimeScalarPairing T a b N_T M deg w φ =
      spacetimeBoxIntegral T a b (fun t x ↦ w t x * φ t x) := by
  choose pw hpw heqw using fun idx : Fin N_T × ((r : Fin d) → Fin (M r)) ↦
    (mem_spacetimeFESpaceW_iff.mp hw).2 idx.1 idx.2
  choose pφ hpφ heqφ using fun idx : Fin N_T × ((r : Fin d) → Fin (M r)) ↦
    (mem_spacetimeFESpaceV_iff.mp hφ).2 idx.1 idx.2
  refine discreteSpacetimeIntegral_eq_spacetimeBoxIntegral_of_cellwise_poly hT hNT hab hM
    (P := fun idx t x ↦ pw idx t x * pφ idx t x)
    (fun idx ↦ spacetimeCoordPolySubmodule_mono (by omega) (fun _ ↦ by dsimp; omega)
      (mul_mem_spacetimeCoordPolySubmodule (hpw idx) (hpφ idx))) fun idx t ht x hx ↦ ?_
  rw [heqw idx t ht x hx, heqφ idx t (partCoordCell_subset_timeCell T N_T idx.1 ht) x
    (partSpaceCell_subset_spaceCell a b M idx.2 hx)]

/-- Exactness of the discrete temporal-derivative FEM pairing. -/
theorem discreteSpacetimeScalarPairing_deriv_time_eq_spacetimeBoxIntegral (hT : 0 < T)
    (hNT : 1 ≤ N_T) (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r)
    {w φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hw : w ∈ spacetimeFESpaceW T a b N_T M deg)
    (hφ : φ ∈ spacetimeFESpaceV T a b N_T M (deg + 1)) :
    discreteSpacetimeScalarPairing T a b N_T M deg w (fun t x ↦ deriv (fun s ↦ φ s x) t) =
      spacetimeBoxIntegral T a b (fun t x ↦ w t x * deriv (fun s ↦ φ s x) t) := by
  choose pw hpw heqw using fun idx : Fin N_T × ((r : Fin d) → Fin (M r)) ↦
    (mem_spacetimeFESpaceW_iff.mp hw).2 idx.1 idx.2
  choose pφ hpφ heqφ using fun idx : Fin N_T × ((r : Fin d) → Fin (M r)) ↦
    (mem_spacetimeFESpaceV_iff.mp hφ).2 idx.1 idx.2
  refine discreteSpacetimeIntegral_eq_of_openCell_poly hT hNT hab hM
    (P := fun idx t x ↦ pw idx t x * deriv (fun s ↦ pφ idx s x) t)
    (fun idx ↦ spacetimeCoordPolySubmodule_mono (by omega) (fun _ ↦ by dsimp; omega)
      (mul_mem_spacetimeCoordPolySubmodule (hpw idx)
        (deriv_time_mem_spacetimeCoordPolySubmodule (hpφ idx)))) fun m n t ht x hx ↦ ?_
  have hopen : IsOpen (openTimeCell T N_T m) := openTimeCell_def T N_T m ▸ isOpen_Ioo
  have hxp := openSpaceCell_subset_partSpaceCell a b M n hx
  have hder : deriv (fun s ↦ φ s x) t = deriv (fun s ↦ pφ (m, n) s x) t :=
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨openTimeCell T N_T m,
      hopen.mem_nhds ht, fun s hs ↦ heqφ (m, n) s
        (partCoordCell_subset_timeCell T N_T m (openTimeCell_subset_partCoordCell T N_T m hs))
        x (partSpaceCell_subset_spaceCell a b M n hxp)⟩)
  dsimp only; rw [heqw (m, n) t (openTimeCell_subset_partCoordCell T N_T m ht) x hxp, hder]

/-- Exactness of the discrete vector-flux Euclidean gradient pairing. -/
theorem discreteSpacetimeVecPairing_euclidGrad_eq_spacetimeBoxIntegral (hT : 0 < T)
    (hNT : 1 ≤ N_T) (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r)
    {m_h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hm_h : ∀ r : Fin d, (fun t x ↦ m_h t x r) ∈ spacetimeFESpaceW T a b N_T M deg)
    (hφ : φ ∈ spacetimeFESpaceV T a b N_T M (deg + 1)) :
    discreteSpacetimeVecPairing T a b N_T M deg m_h (fun t x ↦ euclidGrad (φ t) x) =
      spacetimeBoxIntegral T a b (fun t x ↦ ⟪m_h t x, euclidGrad (φ t) x⟫_ℝ) := by
  choose pw hpw heqw using fun (r : Fin d) (idx : Fin N_T × ((j : Fin d) → Fin (M j))) ↦
    (mem_spacetimeFESpaceW_iff.mp (hm_h r)).2 idx.1 idx.2
  choose pφ hpφ heqφ using fun idx : Fin N_T × ((j : Fin d) → Fin (M j)) ↦
    (mem_spacetimeFESpaceV_iff.mp hφ).2 idx.1 idx.2
  refine discreteSpacetimeIntegral_eq_of_openCell_poly hT hNT hab hM
    (P := fun idx t x ↦ ∑ r : Fin d, pw r idx t x * euclidGrad (pφ idx t) x r)
    (fun idx ↦ ?_) fun m n t ht x hx ↦ ?_
  · have hsum : (fun t x ↦ ∑ r : Fin d, pw r idx t x * euclidGrad (pφ idx t) x r) =
        ∑ r : Fin d, fun t x ↦ pw r idx t x * euclidGrad (pφ idx t) x r := by ext t x; simp
    rw [hsum]; refine Submodule.sum_mem _ fun r _ ↦ spacetimeCoordPolySubmodule_mono (by omega)
      (fun j ↦ by by_cases hj : j = r <;> simp [hj] <;> omega)
      (mul_mem_spacetimeCoordPolySubmodule (hpw r idx)
        (euclidGrad_mem_spacetimeCoordPolySubmodule (hpφ idx) r))
  · have ht_p := openTimeCell_subset_partCoordCell T N_T m ht
    have hopen : IsOpen (openSpaceCell a b M n) :=
      openSpaceCell_def a b M n ▸ isOpen_openBoxDomain _ _
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hgrad : euclidGrad (φ t) x r = euclidGrad (pφ (m, n) t) x r := by
      rw [euclidGrad_apply, euclidGrad_apply]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single r 1))
        (Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨openSpaceCell a b M n, hopen.mem_nhds hx, fun y hy ↦ heqφ (m, n) t
            (partCoordCell_subset_timeCell T N_T m ht_p) y (partSpaceCell_subset_spaceCell a b M n
              (openSpaceCell_subset_partSpaceCell a b M n hy))⟩))
    rw [RCLike.inner_apply, conj_trivial, mul_comm,
      heqw r (m, n) t ht_p x (openSpaceCell_subset_partSpaceCell a b M n hx), hgrad]

/-- Exactness of spatial slice pairings at any `t₀ ∈ [0, T]`. -/
theorem discreteSpatialIntegral_mul_slice_eq_sliceBoxPairing {t₀ : ℝ} (hT : 0 ≤ T)
    (hNT : 1 ≤ N_T) (hab : ∀ r, a r ≤ b r) (hM : ∀ r, 1 ≤ M r)
    {ϱ_h : EuclideanSpace ℝ (Fin d) → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hϱ : ϱ_h ∈ spatialFESpaceM a b M deg)
    (hφ : φ ∈ spacetimeFESpaceV T a b N_T M (deg + 1)) (ht₀ : t₀ ∈ Set.Icc 0 T) :
    discreteSpatialIntegral a b M deg (fun x ↦ ϱ_h x * φ t₀ x) =
      sliceBoxPairing a b ϱ_h (φ t₀) := by
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := iUnion_timeCell_eq_Icc hT hNT ▸ ht₀
  choose pϱ hpϱ heqϱ using (mem_spatialFESpaceM_iff.mp hϱ).2
  choose pφ hpφ heqφ using (mem_spacetimeFESpaceV_iff.mp hφ).2 m
  rw [sliceBoxPairing_def]; exact discreteSpatialIntegral_eq_integral_of_cellwise_poly hab hM
    (P := fun n x ↦ pϱ n x * pφ n t₀ x)
    (fun n ↦ coordPolySubmodule_mono (fun _ ↦ by dsimp; omega)
      (mul_mem_coordPolySubmodule (hpϱ n) (slice_mem_coordPolySubmodule (hpφ n) t₀)))
    fun n x hx ↦ by rw [heqϱ n x hx, heqφ n t₀ hm x (partSpaceCell_subset_spaceCell a b M n hx)]
theorem discreteSpatialIntegral_mul_terminal_eq_sliceBoxPairing (hT : 0 ≤ T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r ≤ b r) (hM : ∀ r, 1 ≤ M r) {ϱ_h : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hϱ : ϱ_h ∈ spatialFESpaceM a b M deg)
    (hφ : φ ∈ spacetimeFESpaceV T a b N_T M (deg + 1)) :
    discreteSpatialIntegral a b M deg (fun x ↦ ϱ_h x * φ T x) = sliceBoxPairing a b ϱ_h (φ T) :=
  discreteSpatialIntegral_mul_slice_eq_sliceBoxPairing hT hNT hab hM hϱ hφ (right_mem_Icc.mpr hT)
theorem discreteSpatialIntegral_mul_initial_eq_sliceBoxPairing (hT : 0 ≤ T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r ≤ b r) (hM : ∀ r, 1 ≤ M r) {ρ0 : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hρ0 : ρ0 ∈ spatialFESpaceM a b M deg)
    (hφ : φ ∈ spacetimeFESpaceV T a b N_T M (deg + 1)) :
    discreteSpatialIntegral a b M deg (fun x ↦ ρ0 x * φ 0 x) = sliceBoxPairing a b ρ0 (φ 0) :=
  discreteSpatialIntegral_mul_slice_eq_sliceBoxPairing hT hNT hab hM hρ0 hφ (left_mem_Icc.mpr hT)
theorem discreteTerminalPairing_eq_sum_sliceBoxPairing {N : ℕ} (hT : 0 ≤ T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r ≤ b r) (hM : ∀ r, 1 ≤ M r) {ϱ_h : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hϱ : ϱ_h ∈ spatialFESpaceM a b M deg)
    (hφ : ∀ s, φ_h s ∈ spacetimeFESpaceV T a b N_T M (deg + 1)) :
    discreteTerminalPairing T a b M deg ϱ_h φ_h =
      ∑ s : Fin N, sliceBoxPairing a b ϱ_h (φ_h s T) := by
  simp only [discreteTerminalPairing_def, discreteSpatialIntegral_def, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ ↦
    discreteSpatialIntegral_mul_terminal_eq_sliceBoxPairing hT hNT hab hM hϱ (hφ s)
theorem discreteInitialPairing_eq_sum_sliceBoxPairing {N : ℕ} (hT : 0 ≤ T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r ≤ b r) (hM : ∀ r, 1 ≤ M r) {ρ0_h : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ0 : ∀ s, ρ0_h s ∈ spatialFESpaceM a b M deg)
    (hφ : ∀ s, φ_h s ∈ spacetimeFESpaceV T a b N_T M (deg + 1)) :
    discreteInitialPairing a b M deg ρ0_h φ_h =
      ∑ s : Fin N, sliceBoxPairing a b (ρ0_h s) (φ_h s 0) := by
  simp only [discreteInitialPairing_def, discreteSpatialIntegral_def, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ ↦
    discreteSpatialIntegral_mul_initial_eq_sliceBoxPairing hT hNT hab hM (hρ0 s) (hφ s)
end PolynomialExactness

/-! ### 3. Nodal Gauss-Legendre Basis, Linear Equivalences, and Discrete MFC Lagrangian -/

section NodalBasisAndEquiv
variable {d : ℕ} {T : ℝ} {a b : Fin d → ℝ} {N_T : ℕ} {M : Fin d → ℕ} {deg : ℕ}

private lemma natDegree_lagrange_basis_le (ξ : Fin (deg + 1) → ℝ) (q : Fin (deg + 1)) :
    (Lagrange.basis Finset.univ ξ q).natDegree ≤ deg := by
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ q),
    ← Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ q)]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Lagrange.natDegree_nodal, Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ,
    Fintype.card_fin]; omega

private lemma eval_lagrange_basis_eq_ite {ξ : Fin (deg + 1) → ℝ} (hξ : Function.Injective ξ)
    (q q' : Fin (deg + 1)) : (Lagrange.basis Finset.univ ξ q).eval (ξ q') =
      if q = q' then 1 else 0 := by
  split_ifs with h
  · exact h ▸ Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ q)
  · exact Lagrange.eval_basis_of_ne h (Finset.mem_univ q')

/-- Cell-supported nodal temporal Gauss-Legendre basis function on `partCoordCell 0 T N_T i.1`. -/
def temporalGLBasis (T : ℝ) (N_T deg : ℕ) (i : TimeQuadIdx N_T deg) : ℝ → ℝ :=
  Set.indicator (partCoordCell 0 T N_T i.1) fun t ↦
    (Lagrange.basis Finset.univ (fun q ↦ timeQuadNode T N_T deg (i.1, q)) i.2).eval t
theorem temporalGLBasis_def (T : ℝ) (N_T deg : ℕ) (i : TimeQuadIdx N_T deg) :
    temporalGLBasis T N_T deg i = Set.indicator (partCoordCell 0 T N_T i.1) fun t ↦
      (Lagrange.basis Finset.univ (fun q ↦ timeQuadNode T N_T deg (i.1, q)) i.2).eval t := by rfl
theorem temporalGLBasis_of_mem {i : TimeQuadIdx N_T deg} {t : ℝ}
    (ht : t ∈ partCoordCell 0 T N_T i.1) : temporalGLBasis T N_T deg i t =
      (Lagrange.basis Finset.univ (fun q ↦ timeQuadNode T N_T deg (i.1, q)) i.2).eval t :=
  Set.indicator_of_mem ht _
theorem temporalGLBasis_of_notMem {i : TimeQuadIdx N_T deg} {t : ℝ}
    (ht : t ∉ partCoordCell 0 T N_T i.1) : temporalGLBasis T N_T deg i t = 0 :=
  Set.indicator_of_notMem ht _

/-- Kronecker-delta nodal property of `temporalGLBasis`. -/
@[simp, grind =] theorem temporalGLBasis_timeQuadNode (hT : 0 < T) (hNT : 1 ≤ N_T)
    (i i' : TimeQuadIdx N_T deg) :
    temporalGLBasis T N_T deg i (timeQuadNode T N_T deg i') = if i = i' then 1 else 0 := by
  rcases i with ⟨m, q⟩; rcases i' with ⟨m', q'⟩
  by_cases hm : m = m'
  · subst hm
    have hinj : Function.Injective (fun k : Fin (deg + 1) ↦ timeQuadNode T N_T deg (m, k)) :=
      fun _ _ h ↦ congrArg Prod.snd (injective_timeQuadNode hT hNT h)
    rw [temporalGLBasis_of_mem (T := T) (deg := deg) (i := (m, q))
      (timeQuadNode_mem_partCoordCell hT hNT (m, q')), eval_lagrange_basis_eq_ite hinj q q']; simp
  · rw [temporalGLBasis_of_notMem (T := T) (deg := deg) (i := (m, q))
      (Set.disjoint_left.mp (pairwise_disjoint_partCoordCell hT.le (Ne.symm hm))
        (timeQuadNode_mem_partCoordCell hT hNT (m', q')))]; simp [hm]

/-- Cell-supported nodal tensor-product spatial Gauss-Legendre basis function. -/
def spatialGLBasis (a b : Fin d → ℝ) (M : Fin d → ℕ) (deg : ℕ) (j : SpaceQuadIdx M deg) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  Set.indicator (partSpaceCell a b M j.1) fun x ↦ ∏ r : Fin d, (Lagrange.basis Finset.univ
    (fun q ↦ spaceCellLower a b M j.1 r +
      spaceStep a b M r * Quadrature.gaussLegendreUnitNodes deg q) (j.2 r)).eval (x r)
theorem spatialGLBasis_def (a b : Fin d → ℝ) (M : Fin d → ℕ) (deg : ℕ) (j : SpaceQuadIdx M deg) :
    spatialGLBasis a b M deg j = Set.indicator (partSpaceCell a b M j.1) fun x ↦
      ∏ r : Fin d, (Lagrange.basis Finset.univ (fun q ↦ spaceCellLower a b M j.1 r +
        spaceStep a b M r * Quadrature.gaussLegendreUnitNodes deg q) (j.2 r)).eval (x r) := by rfl
theorem spatialGLBasis_of_mem {j : SpaceQuadIdx M deg} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ partSpaceCell a b M j.1) : spatialGLBasis a b M deg j x =
      ∏ r : Fin d, (Lagrange.basis Finset.univ (fun q ↦ spaceCellLower a b M j.1 r +
        spaceStep a b M r * Quadrature.gaussLegendreUnitNodes deg q) (j.2 r)).eval (x r) :=
  Set.indicator_of_mem hx _
theorem spatialGLBasis_of_notMem {j : SpaceQuadIdx M deg} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ partSpaceCell a b M j.1) : spatialGLBasis a b M deg j x = 0 :=
  Set.indicator_of_notMem hx _

private lemma injective_spaceCellCoordNode (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r)
    (n : (r : Fin d) → Fin (M r)) (r : Fin d) :
    Function.Injective fun k : Fin (deg + 1) ↦
      spaceCellLower a b M n r + spaceStep a b M r * Quadrature.gaussLegendreUnitNodes deg k :=
  fun _ _ h ↦ Quadrature.injective_gaussLegendreUnitNodes deg
    (mul_left_cancel₀ (spaceStep_pos hab hM r).ne' (add_left_cancel h))

/-- Kronecker-delta nodal property of `spatialGLBasis`. -/
@[simp, grind =] theorem spatialGLBasis_spaceQuadNode (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r)
    (j j' : SpaceQuadIdx M deg) :
    spatialGLBasis a b M deg j (spaceQuadNode a b M deg j') = if j = j' then 1 else 0 := by
  rcases j with ⟨n, q⟩; rcases j' with ⟨n', q'⟩
  by_cases hn : n = n'
  · subst hn; rw [spatialGLBasis_of_mem (a := a) (b := b) (deg := deg) (j := (n, q))
      (spaceQuadNode_mem_partSpaceCell hab hM (n, q'))]
    simp_rw [spaceQuadNode_apply,
      eval_lagrange_basis_eq_ite (injective_spaceCellCoordNode hab hM n _) (q _) (q' _)]
    by_cases hq : q = q'
    · subst hq; simp
    · obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hq
      simp only [Prod.mk.injEq, true_and, hq, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
  · rw [spatialGLBasis_of_notMem (a := a) (b := b) (deg := deg) (j := (n, q))
      (Set.disjoint_left.mp (pairwise_disjoint_partSpaceCell (fun r ↦ (hab r).le) (Ne.symm hn))
        (spaceQuadNode_mem_partSpaceCell hab hM (n', q')))]; simp [hn]

theorem spatialGLBasis_mem_spatialFESpaceM (hab : ∀ r, a r ≤ b r) (hM : ∀ r, 1 ≤ M r)
    (j : SpaceQuadIdx M deg) : spatialGLBasis a b M deg j ∈ spatialFESpaceM a b M deg := by
  rw [mem_spatialFESpaceM_iff]
  refine ⟨fun x hx ↦ spatialGLBasis_of_notMem fun h ↦ hx (iUnion_partSpaceCell_eq_boxDomain hab hM
    ▸ mem_iUnion.mpr ⟨j.1, h⟩), fun n ↦ ?_⟩
  by_cases hnj : n = j.1
  · subst hnj; exact ⟨_, prod_eval_mem_coordPolySubmodule fun r ↦
      natDegree_lagrange_basis_le _ (j.2 r), fun _ hx ↦ spatialGLBasis_of_mem hx⟩
  · exact ⟨0, Submodule.zero_mem _, fun _ hx ↦ spatialGLBasis_of_notMem
      (Set.disjoint_left.mp (pairwise_disjoint_partSpaceCell hab hnj) hx)⟩

theorem temporalGLBasis_mul_spatialGLBasis_mem_spacetimeFESpaceW (hT : 0 ≤ T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r ≤ b r) (hM : ∀ r, 1 ≤ M r) (i : TimeQuadIdx N_T deg)
    (j : SpaceQuadIdx M deg) :
    (fun t x ↦ temporalGLBasis T N_T deg i t * spatialGLBasis a b M deg j x) ∈
      spacetimeFESpaceW T a b N_T M deg := by
  rw [mem_spacetimeFESpaceW_iff]; refine ⟨fun t x hout ↦ ?_, fun m n ↦ ?_⟩
  · rcases hout with ht | hx
    · rw [temporalGLBasis_of_notMem fun h ↦ ht (iUnion_partCoordCell_eq_Icc hT hNT ▸
        mem_iUnion.mpr ⟨i.1, h⟩), zero_mul]
    · rw [spatialGLBasis_of_notMem fun h ↦ hx (iUnion_partSpaceCell_eq_boxDomain hab hM ▸
        mem_iUnion.mpr ⟨j.1, h⟩), mul_zero]
  · by_cases hmi : m = i.1
    · by_cases hnj : n = j.1
      · subst hmi; subst hnj
        exact ⟨_, mul_eval_mem_spacetimeCoordPolySubmodule (natDegree_lagrange_basis_le _ i.2)
          (prod_eval_mem_coordPolySubmodule fun r ↦ natDegree_lagrange_basis_le _ (j.2 r)),
          fun _ ht _ hx ↦ by rw [temporalGLBasis_of_mem ht, spatialGLBasis_of_mem hx]⟩
      · exact ⟨0, Submodule.zero_mem _, fun _ _ _ hx ↦ by rw [spatialGLBasis_of_notMem
          (Set.disjoint_left.mp (pairwise_disjoint_partSpaceCell hab hnj) hx), mul_zero]; rfl⟩
    · exact ⟨0, Submodule.zero_mem _, fun _ ht _ _ ↦ by rw [temporalGLBasis_of_notMem
        (Set.disjoint_left.mp (pairwise_disjoint_partCoordCell hT hmi) ht), zero_mul]; rfl⟩

private lemma eq_sum_prod_lagrange_of_mem_coordPolySubmodule
    {ξ : Fin d → Fin (deg + 1) → ℝ} (hξ : ∀ r, Function.Injective (ξ r))
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ FiniteElement.coordPolySubmodule (fun _ ↦ deg)) (x : EuclideanSpace ℝ (Fin d)) :
    p x = ∑ q : Fin d → Fin (deg + 1), p (WithLp.toLp 2 fun r ↦ ξ r (q r)) *
      ∏ r : Fin d, (Lagrange.basis Finset.univ (ξ r) (q r)).eval (x r) := by
  rw [FiniteElement.coordPolySubmodule_def] at hp
  refine Submodule.span_induction ?_ (by simp)
    (fun f₁ f₂ _ _ h₁ h₂ ↦ by simp only [Pi.add_apply, h₁, h₂, add_mul, Finset.sum_add_distrib])
    (fun c f _ hf ↦ by simp only [Pi.smul_apply, smul_eq_mul, hf, mul_assoc, ← Finset.mul_sum]) hp
  rintro _ ⟨α, hα, rfl⟩
  simp only [FiniteElement.monomialFun_def, ← Finset.prod_mul_distrib, ← Fintype.prod_sum fun r
    qr ↦ (ξ r qr) ^ α r * (Lagrange.basis Finset.univ (ξ r) qr).eval (x r)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hrec := Lagrange.nodalReconstruct_eval_poly (hξ r) (p := Polynomial.X ^ α r)
    (by simpa using hα r) (x r)
  rw [Lagrange.nodalReconstruct_apply] at hrec; simpa [smul_eq_mul, mul_comm] using hrec.symm

/-- Spatial Gauss-Legendre nodal expansion for `v_h ∈ spatialFESpaceM a b M deg`. -/
theorem eq_sum_spatialGLBasis_of_mem_spatialFESpaceM (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r)
    {v_h : EuclideanSpace ℝ (Fin d) → ℝ} (hv : v_h ∈ spatialFESpaceM a b M deg) :
    v_h = ∑ j : SpaceQuadIdx M deg,
      v_h (spaceQuadNode a b M deg j) • spatialGLBasis a b M deg j := by
  ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ boxDomain a b
  · obtain ⟨_, ⟨n, rfl⟩, hn⟩ := iUnion_partSpaceCell_eq_boxDomain (fun r ↦ (hab r).le) hM ▸ hx
    rw [Fintype.sum_prod_type, Finset.sum_eq_single n (fun n' _ hne ↦ Finset.sum_eq_zero fun _ _ ↦
      by rw [spatialGLBasis_of_notMem (Set.disjoint_left.mp
        (pairwise_disjoint_partSpaceCell (fun r ↦ (hab r).le) hne.symm) hn), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ n) h)]
    obtain ⟨p, hp, heq⟩ := (mem_spatialFESpaceM_iff.mp hv).2 n
    rw [heq x hn, eq_sum_prod_lagrange_of_mem_coordPolySubmodule
      (injective_spaceCellCoordNode hab hM n) hp x]
    refine Finset.sum_congr rfl fun qx _ ↦ ?_
    rw [spatialGLBasis_of_mem (j := (n, qx)) hn]
    exact congrArg (· * _) (heq _ (spaceQuadNode_mem_partSpaceCell hab hM (n, qx))).symm
  · rw [(mem_spatialFESpaceM_iff.mp hv).1 x hx, Finset.sum_eq_zero fun j _ ↦ ?_]
    rw [spatialGLBasis_of_notMem fun h ↦ hx (iUnion_partSpaceCell_eq_boxDomain
      (fun r ↦ (hab r).le) hM ▸ mem_iUnion.mpr ⟨j.1, h⟩), mul_zero]

private lemma eq_sum_temporalGLBasis_of_cellwise_poly (hT : 0 < T) (hNT : 1 ≤ N_T) {g : ℝ → ℝ}
    (hout : ∀ t ∉ Set.Icc 0 T, g t = 0) {q : Fin N_T → ℝ[X]} (hq : ∀ m, (q m).natDegree ≤ deg)
    (heq : ∀ m, ∀ t ∈ partCoordCell 0 T N_T m, g t = (q m).eval t) (t : ℝ) :
    g t = ∑ i : TimeQuadIdx N_T deg,
      g (timeQuadNode T N_T deg i) * temporalGLBasis T N_T deg i t := by
  by_cases ht : t ∈ Set.Icc 0 T
  · obtain ⟨_, ⟨m, rfl⟩, hm⟩ := iUnion_partCoordCell_eq_Icc hT.le hNT ▸ ht
    rw [Fintype.sum_prod_type, Finset.sum_eq_single m (fun m' _ hne ↦ Finset.sum_eq_zero fun _ _ ↦
      by rw [temporalGLBasis_of_notMem (Set.disjoint_left.mp
        (pairwise_disjoint_partCoordCell hT.le hne.symm) hm), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ m) h)]
    have hinj : Function.Injective fun qt : Fin (deg + 1) ↦ timeQuadNode T N_T deg (m, qt) :=
      fun _ _ h ↦ congrArg Prod.snd (injective_timeQuadNode hT hNT h)
    have hrec := Lagrange.nodalReconstruct_eval_poly hinj (hq m) t
    rw [Lagrange.nodalReconstruct_apply] at hrec; rw [heq m t hm, ← hrec]
    exact Finset.sum_congr rfl fun qt _ ↦ by
      rw [temporalGLBasis_of_mem (i := (m, qt)) hm,
        heq m _ (timeQuadNode_mem_partCoordCell hT hNT (m, qt)), smul_eq_mul, mul_comm]
  · rw [hout t ht, Finset.sum_eq_zero fun i _ ↦ ?_]
    rw [temporalGLBasis_of_notMem fun h ↦ ht (iUnion_partCoordCell_eq_Icc hT.le hNT ▸
      mem_iUnion.mpr ⟨i.1, h⟩), mul_zero]

/-- Spacetime Gauss-Legendre nodal expansion for `w_h ∈ spacetimeFESpaceW T a b N_T M deg`. -/
theorem eq_sum_temporalGLBasis_mul_spatialGLBasis_of_mem_spacetimeFESpaceW (hT : 0 < T)
    (hNT : 1 ≤ N_T) (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r)
    {w_h : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hw : w_h ∈ spacetimeFESpaceW T a b N_T M deg) :
    w_h = ∑ i : TimeQuadIdx N_T deg, ∑ j : SpaceQuadIdx M deg,
      w_h (timeQuadNode T N_T deg i) (spaceQuadNode a b M deg j) •
        (fun t x ↦ temporalGLBasis T N_T deg i t * spatialGLBasis a b M deg j x) := by
  have hslice (t : ℝ) : w_h t ∈ spatialFESpaceM a b M deg := by
    rw [mem_spatialFESpaceM_iff]
    refine ⟨fun x hx ↦ (mem_spacetimeFESpaceW_iff.mp hw).1 t x (Or.inr hx), fun n ↦ ?_⟩
    by_cases ht : t ∈ Set.Icc 0 T
    · obtain ⟨_, ⟨m, rfl⟩, hm⟩ := iUnion_partCoordCell_eq_Icc hT.le hNT ▸ ht
      obtain ⟨p, hp, heq⟩ := (mem_spacetimeFESpaceW_iff.mp hw).2 m n
      exact ⟨p t, slice_mem_coordPolySubmodule hp t, heq t hm⟩
    · exact ⟨0, Submodule.zero_mem _,
        fun x _ ↦ (mem_spacetimeFESpaceW_iff.mp hw).1 t x (Or.inl ht)⟩
  ext t x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsx := congrFun (eq_sum_spatialGLBasis_of_mem_spatialFESpaceM hab hM (hslice t)) x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsx; rw [hsx, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  choose p hp heq using fun m : Fin N_T ↦ (mem_spacetimeFESpaceW_iff.mp hw).2 m j.1
  choose q hq hqe using fun m : Fin N_T ↦ exists_poly_of_linear_on_spacetimeCoordPolySubmodule
    (fun f ↦ f (spaceQuadNode a b M deg j)) (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (hp m)
  rw [eq_sum_temporalGLBasis_of_cellwise_poly hT hNT
    (fun s hs ↦ (mem_spacetimeFESpaceW_iff.mp hw).1 s _ (Or.inl hs)) hq
    (fun m s hs ↦ (heq m s hs _ (spaceQuadNode_mem_partSpaceCell hab hM j)).trans (hqe m s)) t,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Spatial Gauss-Legendre nodal linear equivalence on `spatialFESpaceM a b M deg`. -/
def spatialFENodalEquiv (deg : ℕ) (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r) :
    spatialFESpaceM a b M deg ≃ₗ[ℝ] (SpaceQuadIdx M deg → ℝ) where
  toFun v j := v.1 (spaceQuadNode a b M deg j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨∑ j : SpaceQuadIdx M deg, c j • spatialGLBasis a b M deg j,
    Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ (c j) (spatialGLBasis_mem_spatialFESpaceM (fun r ↦ (hab r).le) hM j)⟩
  left_inv v := Subtype.ext (eq_sum_spatialGLBasis_of_mem_spatialFESpaceM hab hM v.2).symm
  right_inv c := by ext j'; simp [Finset.sum_apply, spatialGLBasis_spaceQuadNode hab hM]
@[simp, grind =] theorem spatialFENodalEquiv_apply (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r)
    (v : spatialFESpaceM a b M deg) (j : SpaceQuadIdx M deg) :
    spatialFENodalEquiv deg hab hM v j = v.1 (spaceQuadNode a b M deg j) := by rfl
@[simp, grind =] theorem spatialFENodalEquiv_symm_apply (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r)
    (c : SpaceQuadIdx M deg → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ((spatialFENodalEquiv deg hab hM).symm c).1 x =
      ∑ j : SpaceQuadIdx M deg, c j * spatialGLBasis a b M deg j x := by
  simp [spatialFENodalEquiv, Finset.sum_apply]

/-- Spacetime Gauss-Legendre nodal linear equivalence on `spacetimeFESpaceW T a b N_T M deg`. -/
def spacetimeFENodalEquiv (deg : ℕ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hab : ∀ r, a r < b r)
    (hM : ∀ r, 1 ≤ M r) :
    spacetimeFESpaceW T a b N_T M deg ≃ₗ[ℝ] (TimeQuadIdx N_T deg → SpaceQuadIdx M deg → ℝ) where
  toFun w i j := w.1 (timeQuadNode T N_T deg i) (spaceQuadNode a b M deg j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨∑ i : TimeQuadIdx N_T deg, ∑ j : SpaceQuadIdx M deg,
      c i j • (fun t x ↦ temporalGLBasis T N_T deg i t * spatialGLBasis a b M deg j x),
    Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (c i j)
      (temporalGLBasis_mul_spatialGLBasis_mem_spacetimeFESpaceW hT.le hNT
        (fun r ↦ (hab r).le) hM i j)⟩
  left_inv w := Subtype.ext
    (eq_sum_temporalGLBasis_mul_spatialGLBasis_of_mem_spacetimeFESpaceW hT hNT hab hM w.2).symm
  right_inv c := by
    ext i' j'; simp [Finset.sum_apply, temporalGLBasis_timeQuadNode hT hNT,
      spatialGLBasis_spaceQuadNode hab hM]
@[simp, grind =] theorem spacetimeFENodalEquiv_apply (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r) (w : spacetimeFESpaceW T a b N_T M deg)
    (i : TimeQuadIdx N_T deg) (j : SpaceQuadIdx M deg) :
    spacetimeFENodalEquiv deg hT hNT hab hM w i j =
      w.1 (timeQuadNode T N_T deg i) (spaceQuadNode a b M deg j) := by rfl
@[simp, grind =] theorem spacetimeFENodalEquiv_symm_apply (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r)
    (c : TimeQuadIdx N_T deg → SpaceQuadIdx M deg → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ((spacetimeFENodalEquiv deg hT hNT hab hM).symm c).1 t x =
      ∑ i : TimeQuadIdx N_T deg, ∑ j : SpaceQuadIdx M deg,
        c i j * (temporalGLBasis T N_T deg i t * spatialGLBasis a b M deg j x) := by
  simp [spacetimeFENodalEquiv, Finset.sum_apply]
end NodalBasisAndEquiv

section DiscreteMFCFunctional
variable {d N : ℕ}

/-- Discrete multi-species mean-field control action `H_h(\underline{u}_h)`. -/
def discreteMFCAction (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    (ρ_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  discreteSpacetimeIntegral T a b N_T M deg fun t x ↦ ∑ s : Fin N,
    (‖m_h s t x‖ ^ 2 / (2 * V₁ s (ρ_h s t x)) +
      (s_h s t x) ^ 2 / (2 * V₂ s (ρ_h s t x) (ρ_h (cycNext s) t x)) - F s (ρ_h s t x))
theorem discreteMFCAction_def (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    (ρ_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    discreteMFCAction T a b N_T M deg V₁ V₂ F ρ_h m_h s_h =
      discreteSpacetimeIntegral T a b N_T M deg fun t x ↦ ∑ s : Fin N,
        (‖m_h s t x‖ ^ 2 / (2 * V₁ s (ρ_h s t x)) +
          (s_h s t x) ^ 2 / (2 * V₂ s (ρ_h s t x) (ρ_h (cycNext s) t x)) -
          F s (ρ_h s t x)) := by rfl
theorem discreteMFCAction_onsagerBoltzmann (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ)
    (deg : ℕ) (α : ℝ) (β : Fin N → ℝ) (ρ_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    discreteMFCAction T a b N_T M deg (fun _ ↦ onsagerDriftMobility)
        (fun _ ↦ onsagerReactionMobility α) (fun s ↦ boltzmannPotentialDensity (β s))
        ρ_h m_h s_h = discreteSpacetimeIntegral T a b N_T M deg fun t x ↦
        onsagerBoltzmannDensity α β
          (fun s ↦ ρ_h s t x, fun s ↦ m_h s t x, fun s ↦ s_h s t x) := by
  rw [discreteMFCAction_def]; simp only [onsagerBoltzmannDensity_apply]

/-- Discrete finite element saddle-point Lagrangian for the multi-species MFC barycenter
problem. -/
def discreteMFCLagrangian (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    (ρ0_h : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (ϱ_h : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  discreteMFCAction T a b N_T M deg V₁ V₂ F ρ_h m_h s_h -
    (∑ s : Fin N, (discreteSpacetimeScalarPairing T a b N_T M deg (ρ_h s)
        (fun t x ↦ deriv (fun τ ↦ φ_h s τ x) t) +
      discreteSpacetimeVecPairing T a b N_T M deg (m_h s) (fun t x ↦ euclidGrad (φ_h s t) x) +
      discreteSpacetimeScalarPairing T a b N_T M deg (s_h s)
        (fun t x ↦ cycDiff (fun r ↦ φ_h r t x) s))) +
    discreteTerminalPairing T a b M deg ϱ_h φ_h - discreteInitialPairing a b M deg ρ0_h φ_h
theorem discreteMFCLagrangian_def (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    (ρ0_h : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (ϱ_h : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    discreteMFCLagrangian T a b N_T M deg V₁ V₂ F ρ0_h ρ_h m_h s_h ϱ_h φ_h =
      discreteMFCAction T a b N_T M deg V₁ V₂ F ρ_h m_h s_h -
        (∑ s : Fin N, (discreteSpacetimeScalarPairing T a b N_T M deg (ρ_h s)
            (fun t x ↦ deriv (fun τ ↦ φ_h s τ x) t) +
          discreteSpacetimeVecPairing T a b N_T M deg (m_h s) (fun t x ↦ euclidGrad (φ_h s t) x) +
          discreteSpacetimeScalarPairing T a b N_T M deg (s_h s)
            (fun t x ↦ cycDiff (fun r ↦ φ_h r t x) s))) +
        discreteTerminalPairing T a b M deg ϱ_h φ_h -
        discreteInitialPairing a b M deg ρ0_h φ_h := by rfl

/-- Exact agreement of all linear PDE and boundary duality pairings in `discreteMFCLagrangian`
with the continuous `spacetimeBoxIntegral` and `sliceBoxPairing` forms. -/
theorem discreteMFCLagrangian_eq_action_sub_continuous {T : ℝ} {a b : Fin d → ℝ} {N_T : ℕ}
    {M : Fin d → ℕ} {deg : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T) (hab : ∀ r, a r < b r)
    (hM : ∀ r, 1 ≤ M r) (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    {ρ0_h : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ_h s_h φ_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m_h : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ϱ_h : EuclideanSpace ℝ (Fin d) → ℝ} (hρ0 : ∀ s, ρ0_h s ∈ spatialFESpaceM a b M deg)
    (hρ : ∀ s, ρ_h s ∈ spacetimeFESpaceW T a b N_T M deg)
    (hm : ∀ s r, (fun t x ↦ m_h s t x r) ∈ spacetimeFESpaceW T a b N_T M deg)
    (hs : ∀ s, s_h s ∈ spacetimeFESpaceW T a b N_T M deg)
    (hϱ : ϱ_h ∈ spatialFESpaceM a b M deg)
    (hφ : ∀ s, φ_h s ∈ spacetimeFESpaceV T a b N_T M (deg + 1)) :
    discreteMFCLagrangian T a b N_T M deg V₁ V₂ F ρ0_h ρ_h m_h s_h ϱ_h φ_h =
      discreteMFCAction T a b N_T M deg V₁ V₂ F ρ_h m_h s_h -
        (∑ s : Fin N,
          (spacetimeBoxIntegral T a b (fun t x ↦ ρ_h s t x * deriv (fun τ ↦ φ_h s τ x) t) +
            spacetimeBoxIntegral T a b (fun t x ↦ ⟪m_h s t x, euclidGrad (φ_h s t) x⟫_ℝ) +
            spacetimeBoxIntegral T a b (fun t x ↦ s_h s t x * cycDiff (fun r ↦ φ_h r t x) s))) +
        (∑ s : Fin N, sliceBoxPairing a b ϱ_h (φ_h s T)) -
        ∑ s : Fin N, sliceBoxPairing a b (ρ0_h s) (φ_h s 0) := by
  rw [discreteMFCLagrangian_def,
    discreteTerminalPairing_eq_sum_sliceBoxPairing hT.le hNT (fun r ↦ (hab r).le) hM hϱ hφ,
    discreteInitialPairing_eq_sum_sliceBoxPairing hT.le hNT (fun r ↦ (hab r).le) hM hρ0 hφ]
  congr 3; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hdiff : (fun t x ↦ cycDiff (fun r ↦ φ_h r t x) s) ∈
      spacetimeFESpaceV T a b N_T M (deg + 1) := by
    have heq : (fun t x ↦ cycDiff (fun r ↦ φ_h r t x) s) = φ_h s - φ_h (cycNext s) := by
      ext t x; simp [cycDiff_apply]
    exact heq ▸ Submodule.sub_mem _ (hφ s) (hφ (cycNext s))
  rw [discreteSpacetimeScalarPairing_deriv_time_eq_spacetimeBoxIntegral hT hNT hab hM
      (hρ s) (hφ s),
    discreteSpacetimeVecPairing_euclidGrad_eq_spacetimeBoxIntegral hT hNT hab hM (hm s) (hφ s),
    discreteSpacetimeScalarPairing_eq_spacetimeBoxIntegral hT.le hNT (fun r ↦ (hab r).le) hM
      (hs s) hdiff]
end DiscreteMFCFunctional
end Papers.arxiv_2404_01586
