module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyao Xu, Dennis Gläser, "An extension of
   the box method discrete fracture model (Box-DFM) to include low-permeable barriers with
   minimal additional degrees of freedom", arXiv:2404.18338 (v1),
   https://arxiv.org/abs/2404.18338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.BarycentricBox
public import Papers.arxiv_2404_18338.BrokenSpace
public import Papers.arxiv_2404_18338.BarrierJumps

/-!
# Extended Box-DFM Schemes, Hackbusch Identity (Lemma A.1), and Conservation

Formalizes the discrete box-method finite-volume schemes from Xu and Gläser
(`arXiv:2404.18338v1`, Section 3 and Appendix A): the bulk dual-box flux `bulkBoxFlux` and
its exact finite-element equivalence `bulkBoxFlux_eq_bulkFEMForm` (Lemma A.1, `\eqref{eq:SPD_Eq}`),
the low-permeable barrier flux `barrierBoxFlux` and symmetric barrier bilinear form
`barrierBilinForm`, the high-permeable fracture flux `fractureBoxFlux` and FEM-DFM equivalence
`fractureBoxFlux_eq_fractureFEMForm` (Remark 3.2), the discrete schemes `\eqref{eq:Box0}`,
`\eqref{eq:BoxF}`, `\eqref{eq:BoxB}`, and `\eqref{eq:BoxFB}`, reduction to the traditional Box
and Box-DFM schemes without barriers and on undivided/tip boxes, and global discrete mass
conservation, proved entirely under standard Lean axioms.

## Main declarations

* `bulkBoxFlux`, `bulkFEMForm`, `bulkBoxFlux_eq_bulkFEMForm`, `bulkBoxFlux_const_eq_bulkFEMForm`,
  `bulkBoxFlux_brokenP1_eq_bulkFEMForm`, `sum_mul_bulkBoxFlux_eq_bulkFEMForm`,
  `sum_bulkBoxFlux_eq_zero`.
* `barrierBoxFlux`, `barrierBilinForm`, `sum_mul_barrierBoxFlux_eq_barrierBilinForm`,
  `barrierBoxFlux_eq_barrierBilinForm`, `barrierBilinForm_symm`, `barrierBoxFlux_empty`,
  `barrierBoxFlux_eq_zero_of_undivided`, `sum_barrierBoxFlux_eq_zero`.
* `fractureBoxFlux`, `fractureFEMForm`, `sum_mul_fractureBoxFlux_eq_fractureFEMForm`,
  `fractureBoxFlux_eq_fractureFEMForm`, `fractureFEMForm_symm`, `sum_fractureBoxFlux_eq_zero`.
* `SatisfiesBox0`, `SatisfiesBoxF`, `SatisfiesBoxB`, `SatisfiesBoxFB`,
  `satisfiesBoxB_empty_iff_satisfiesBox0`, `satisfiesBoxFB_empty_iff_satisfiesBoxF`,
  `boxB_eq_box0_at_undivided`, `global_conservation_boxB`, `global_conservation_boxFB`.

## Source correspondence

* `main.tex` (`arXiv:2404.18338v1`): Section 3.1, Section 3.2, and Appendix A (Lemma A.1).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_18338

open FiniteElement NumericalAnalysis.FiniteVolume
open scoped InnerProductSpace

local notation "Vec2" => EuclideanSpace ℝ (Fin 2)
local notation "Tri2" => Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))

section BoxSchemes

variable {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
variable (hmesh : IsConformingMesh Ω mesh σ Q) (barriers : Finset (Tri2 × Fin 3))

/-! ### 1. Bulk Dual-Box Flux and Lemma A.1 (`eq:SPD_Eq`) -/

/-- Outward-sign-negated bulk dual-box flux `-∫_{∂B_i \ Γ} K_m ∇v · n ds` assembled over all
triangles incident to extended dual node `i`, for a cellwise constant permeability tensor `K`. -/
def bulkBoxFlux (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (i : ExtendedNode hmesh barriers) (v : ExtendedNode hmesh barriers → ℝ) : ℝ :=
  -∑ T ∈ mesh.attach, ∑ k : Fin 3,
    if cornerNode hmesh barriers ⟨(T.1, k), T.2⟩ = i then
      dualBoxCellFluxField T.1 k
        (fun _ ↦ Matrix.toEuclideanLin (K T.1) (cellGrad hmesh barriers v T.1 T.2))
    else 0

theorem bulkBoxFlux_def (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (i : ExtendedNode hmesh barriers) (v : ExtendedNode hmesh barriers → ℝ) :
    bulkBoxFlux hmesh barriers K i v =
      -∑ T ∈ mesh.attach, ∑ k : Fin 3,
        if cornerNode hmesh barriers ⟨(T.1, k), T.2⟩ = i then
          dualBoxCellFluxField T.1 k
            (fun _ ↦ Matrix.toEuclideanLin (K T.1) (cellGrad hmesh barriers v T.1 T.2))
        else 0 := by rfl

/-- Elementwise finite-element stiffness bilinear form `∑_{T ∈ 𝒯} ∫_T ⟨K_m ∇v, ∇w⟩ dx dy`
for nodal vectors `v, w` on the extended dual nodes. -/
def bulkFEMForm (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (v w : ExtendedNode hmesh barriers → ℝ) : ℝ :=
  ∑ T ∈ mesh.attach, ∫ _ in T.1.closedInterior,
    ⟪Matrix.toEuclideanLin (K T.1) (cellGrad hmesh barriers v T.1 T.2),
      cellGrad hmesh barriers w T.1 T.2⟫_ℝ

theorem bulkFEMForm_def (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (v w : ExtendedNode hmesh barriers → ℝ) :
    bulkFEMForm hmesh barriers K v w =
      ∑ T ∈ mesh.attach, ∫ _ in T.1.closedInterior,
        ⟪Matrix.toEuclideanLin (K T.1) (cellGrad hmesh barriers v T.1 T.2),
          cellGrad hmesh barriers w T.1 T.2⟫_ℝ := by rfl

/-- Exact area-weighted expression for `bulkFEMForm`. -/
theorem bulkFEMForm_eq_sum_triArea (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (v w : ExtendedNode hmesh barriers → ℝ) :
    bulkFEMForm hmesh barriers K v w =
      ∑ T ∈ mesh.attach, triArea T.1 *
        ⟪Matrix.toEuclideanLin (K T.1) (cellGrad hmesh barriers v T.1 T.2),
          cellGrad hmesh barriers w T.1 T.2⟫_ℝ := by
  rw [bulkFEMForm_def]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, volume_real_closedInterior_eq_triArea]

/-- Lemma A.1 (`eq:SPD_Eq`) for cellwise constant permeability tensors `K`:
`∑_{T ∈ 𝒯} ∫_T ⟨K_m ∇v, ∇φ_i⟩ dx dy = -∫_{∂B_i \ Γ} K_m ∇v · n ds`. -/
theorem bulkBoxFlux_eq_bulkFEMForm (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (i : ExtendedNode hmesh barriers) (v : ExtendedNode hmesh barriers → ℝ) :
    bulkBoxFlux hmesh barriers K i v =
      bulkFEMForm hmesh barriers K v (lagrangeBasisVec hmesh barriers i) := by
  rw [bulkBoxFlux_def, bulkFEMForm_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases hex : ∃ k : Fin 3, cornerNode hmesh barriers ⟨(T.1, k), T.2⟩ = i
  · obtain ⟨k, hk⟩ := hex
    have hsum :
        (∑ j : Fin 3,
          if cornerNode hmesh barriers ⟨(T.1, j), T.2⟩ = i then
            dualBoxCellFluxField T.1 j
              (fun _ ↦ Matrix.toEuclideanLin (K T.1) (cellGrad hmesh barriers v T.1 T.2))
          else 0) =
        dualBoxCellFluxField T.1 k
          (fun _ ↦ Matrix.toEuclideanLin (K T.1) (cellGrad hmesh barriers v T.1 T.2)) := by
      refine (Finset.sum_eq_single k (fun j _ hj ↦ ?_) (fun h ↦ (h (Finset.mem_univ k)).elim)).trans
        (by simp [hk])
      have hne : cornerNode hmesh barriers ⟨(T.1, j), T.2⟩ ≠ i := fun heq ↦
        hj (cornerNode_inj_on_triangle hmesh barriers T.2 (heq.trans hk.symm))
      simp [hne]
    rw [hsum, cellGrad_lagrangeBasisVec_of_mem hmesh barriers hk, cellGrad_def]
    exact (setIntegral_permeability_affineGrad_eq_neg_dualBoxCellFlux T.1 k (K T.1)
      (cellAffine hmesh barriers v T.1 T.2)).symm
  · push Not at hex
    simp [hex, cellGrad_lagrangeBasisVec_of_notMem hmesh barriers hex]

/-- Constant-permeability specialization of Lemma A.1 (`eq:SPD_Eq`). -/
theorem bulkBoxFlux_const_eq_bulkFEMForm (K₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (i : ExtendedNode hmesh barriers) (v : ExtendedNode hmesh barriers → ℝ) :
    bulkBoxFlux hmesh barriers (fun _ ↦ K₀) i v =
      bulkFEMForm hmesh barriers (fun _ ↦ K₀) v (lagrangeBasisVec hmesh barriers i) :=
  bulkBoxFlux_eq_bulkFEMForm hmesh barriers (fun _ ↦ K₀) i v

/-- Broken-space formulation of Lemma A.1 (`eq:SPD_Eq`) stated directly for `v ∈ brokenP1Submodule`
via the canonical nodal isomorphism `brokenP1Equiv`. -/
theorem bulkBoxFlux_brokenP1_eq_bulkFEMForm (hbar : IsBarrierSet hmesh barriers)
    (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ) (i : ExtendedNode hmesh barriers)
    (v : brokenP1Submodule Ω mesh barriers) :
    bulkBoxFlux hmesh barriers K i ((brokenP1Equiv hmesh barriers hbar).symm v) =
      bulkFEMForm hmesh barriers K ((brokenP1Equiv hmesh barriers hbar).symm v)
        ((brokenP1Equiv hmesh barriers hbar).symm (lagrangeBasisFun hmesh barriers i)) := by
  have hphi : (brokenP1Equiv hmesh barriers hbar).symm (lagrangeBasisFun hmesh barriers i) =
      lagrangeBasisVec hmesh barriers i := by
    rw [lagrangeBasisFun_def, ← brokenP1Equiv_apply hmesh barriers hbar,
      LinearEquiv.symm_apply_apply]
  rw [hphi]
  exact bulkBoxFlux_eq_bulkFEMForm hmesh barriers K i _

@[simp] theorem bulkFEMForm_zero_left (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (w : ExtendedNode hmesh barriers → ℝ) : bulkFEMForm hmesh barriers K 0 w = 0 := by
  simp [bulkFEMForm_eq_sum_triArea]

@[simp] theorem bulkFEMForm_zero_right (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (v : ExtendedNode hmesh barriers → ℝ) : bulkFEMForm hmesh barriers K v 0 = 0 := by
  simp [bulkFEMForm_eq_sum_triArea]

theorem bulkFEMForm_add_left (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (v₁ v₂ w : ExtendedNode hmesh barriers → ℝ) :
    bulkFEMForm hmesh barriers K (v₁ + v₂) w =
      bulkFEMForm hmesh barriers K v₁ w + bulkFEMForm hmesh barriers K v₂ w := by
  simp only [bulkFEMForm_eq_sum_triArea, cellGrad_add, map_add, inner_add_left, mul_add,
    Finset.sum_add_distrib]

theorem bulkFEMForm_add_right (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (v w₁ w₂ : ExtendedNode hmesh barriers → ℝ) :
    bulkFEMForm hmesh barriers K v (w₁ + w₂) =
      bulkFEMForm hmesh barriers K v w₁ + bulkFEMForm hmesh barriers K v w₂ := by
  simp only [bulkFEMForm_eq_sum_triArea, cellGrad_add, inner_add_right, mul_add,
    Finset.sum_add_distrib]

theorem bulkFEMForm_smul_left (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ)
    (v w : ExtendedNode hmesh barriers → ℝ) :
    bulkFEMForm hmesh barriers K (c • v) w = c * bulkFEMForm hmesh barriers K v w := by
  simp only [bulkFEMForm_eq_sum_triArea, cellGrad_smul, map_smul, real_inner_smul_left,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_; ring

theorem bulkFEMForm_smul_right (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ)
    (v w : ExtendedNode hmesh barriers → ℝ) :
    bulkFEMForm hmesh barriers K v (c • w) = c * bulkFEMForm hmesh barriers K v w := by
  simp only [bulkFEMForm_eq_sum_triArea, cellGrad_smul, real_inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_; ring

theorem bulkFEMForm_sum_left {ι : Type*} (s : Finset ι) (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (f : ι → ExtendedNode hmesh barriers → ℝ) (w : ExtendedNode hmesh barriers → ℝ) :
    bulkFEMForm hmesh barriers K (∑ a ∈ s, f a) w =
      ∑ a ∈ s, bulkFEMForm hmesh barriers K (f a) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, bulkFEMForm_add_left, ih, Finset.sum_insert ha]

theorem bulkFEMForm_sum_right {ι : Type*} (s : Finset ι) (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (v : ExtendedNode hmesh barriers → ℝ) (f : ι → ExtendedNode hmesh barriers → ℝ) :
    bulkFEMForm hmesh barriers K v (∑ a ∈ s, f a) =
      ∑ a ∈ s, bulkFEMForm hmesh barriers K v (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, bulkFEMForm_add_right, ih, Finset.sum_insert ha]

@[simp] theorem bulkBoxFlux_zero (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (i : ExtendedNode hmesh barriers) : bulkBoxFlux hmesh barriers K i 0 = 0 := by
  rw [bulkBoxFlux_eq_bulkFEMForm, bulkFEMForm_zero_left]

theorem bulkBoxFlux_add (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (i : ExtendedNode hmesh barriers) (v₁ v₂ : ExtendedNode hmesh barriers → ℝ) :
    bulkBoxFlux hmesh barriers K i (v₁ + v₂) =
      bulkBoxFlux hmesh barriers K i v₁ + bulkBoxFlux hmesh barriers K i v₂ := by
  simp only [bulkBoxFlux_eq_bulkFEMForm, bulkFEMForm_add_left]

theorem bulkBoxFlux_smul (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (i : ExtendedNode hmesh barriers) (c : ℝ) (v : ExtendedNode hmesh barriers → ℝ) :
    bulkBoxFlux hmesh barriers K i (c • v) = c * bulkBoxFlux hmesh barriers K i v := by
  simp only [bulkBoxFlux_eq_bulkFEMForm, bulkFEMForm_smul_left]

theorem bulkBoxFlux_sum {ι : Type*} (s : Finset ι) (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (i : ExtendedNode hmesh barriers) (f : ι → ExtendedNode hmesh barriers → ℝ) :
    bulkBoxFlux hmesh barriers K i (∑ a ∈ s, f a) =
      ∑ a ∈ s, bulkBoxFlux hmesh barriers K i (f a) := by
  simp only [bulkBoxFlux_eq_bulkFEMForm, bulkFEMForm_sum_left]

/-- Weighted sum of bulk dual-box fluxes equals the elementwise FEM bilinear form. -/
theorem sum_mul_bulkBoxFlux_eq_bulkFEMForm (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (u v : ExtendedNode hmesh barriers → ℝ) :
    ∑ i : ExtendedNode hmesh barriers, u i * bulkBoxFlux hmesh barriers K i v =
      bulkFEMForm hmesh barriers K v u := by
  calc
    ∑ i : ExtendedNode hmesh barriers, u i * bulkBoxFlux hmesh barriers K i v
        = ∑ i : ExtendedNode hmesh barriers,
            bulkFEMForm hmesh barriers K v (u i • lagrangeBasisVec hmesh barriers i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [bulkBoxFlux_eq_bulkFEMForm, bulkFEMForm_smul_right]
    _ = bulkFEMForm hmesh barriers K v
          (∑ i : ExtendedNode hmesh barriers, u i • lagrangeBasisVec hmesh barriers i) := by
          rw [bulkFEMForm_sum_right]
    _ = bulkFEMForm hmesh barriers K v u := by
          rw [← eq_sum_smul_lagrangeBasisVec hmesh barriers u]

/-- Global bulk flux conservation: summing `bulkBoxFlux` over all extended dual boxes yields `0`.
-/
theorem sum_bulkBoxFlux_eq_zero (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (v : ExtendedNode hmesh barriers → ℝ) :
    ∑ i : ExtendedNode hmesh barriers, bulkBoxFlux hmesh barriers K i v = 0 := by
  have h := sum_mul_bulkBoxFlux_eq_bulkFEMForm hmesh barriers K (fun _ ↦ 1) v
  simp only [one_mul, bulkFEMForm_eq_sum_triArea, cellGrad_const, inner_zero_right, mul_zero,
    Finset.sum_const_zero] at h
  exact h

/-- Symmetry of `bulkFEMForm` when the cellwise permeability tensors `K T` are symmetric. -/
theorem bulkFEMForm_symm {K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hK : ∀ T ∈ mesh, (K T).IsSymm) (v w : ExtendedNode hmesh barriers → ℝ) :
    bulkFEMForm hmesh barriers K v w = bulkFEMForm hmesh barriers K w v := by
  rw [bulkFEMForm_eq_sum_triArea, bulkFEMForm_eq_sum_triArea]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  congr 1
  have hsym : ∀ x y : Vec2,
      ⟪Matrix.toEuclideanLin (K T.1) x, y⟫_ℝ = ⟪Matrix.toEuclideanLin (K T.1) y, x⟫_ℝ := by
    intro x y
    have hdot : ∀ a b : Vec2,
        ⟪Matrix.toEuclideanLin (K T.1) a, b⟫_ℝ =
          dotProduct b.ofLp (Matrix.mulVec (K T.1) a.ofLp) := by
      intro a b
      rw [PiLp.inner_apply, dotProduct]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      simp [Matrix.toLpLin_apply, RCLike.inner_apply]
    rw [hdot x y, hdot y x, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (hK T.1 T.2).eq, dotProduct_comm]
  exact hsym _ _

/-! ### 2. Low-Permeable Barrier Flux and Symmetric Barrier Bilinear Form -/

/-- Barrier flux term `-∫_{∂B_i ∩ Γ} κ (v⁺ - v⁻) ds` on extended dual box `B_i`, computed from
the exact parameterized half-edge line integrals along all oriented barrier facets incident to `i`.
-/
def barrierBoxFlux (hbar : IsBarrierSet hmesh barriers) (κ : Tri2 × Fin 3 → ℝ)
    (i : ExtendedNode hmesh barriers) (v : ExtendedNode hmesh barriers → ℝ) : ℝ :=
  -∑ p ∈ barriers.attach,
    let hp : p.1 ∈ interiorMeshFacets Ω mesh := hbar.subset_interior p.2
    let L := edgeLength p.1.1 p.1.2
    let js := jumpStart hmesh barriers p.1 hp v
    let je := jumpEnd hmesh barriers p.1 hp v
    κ p.1 *
      ((if insideStartNode hmesh barriers p.1 hp = i then
          halfEdgeIntegralLeft L js je
        else 0) +
       (if insideEndNode hmesh barriers p.1 hp = i then
          halfEdgeIntegralRight L js je
        else 0))

theorem barrierBoxFlux_def (hbar : IsBarrierSet hmesh barriers) (κ : Tri2 × Fin 3 → ℝ)
    (i : ExtendedNode hmesh barriers) (v : ExtendedNode hmesh barriers → ℝ) :
    barrierBoxFlux hmesh barriers hbar κ i v =
      -∑ p ∈ barriers.attach,
        let hp : p.1 ∈ interiorMeshFacets Ω mesh := hbar.subset_interior p.2
        let L := edgeLength p.1.1 p.1.2
        let js := jumpStart hmesh barriers p.1 hp v
        let je := jumpEnd hmesh barriers p.1 hp v
        κ p.1 *
          ((if insideStartNode hmesh barriers p.1 hp = i then
              halfEdgeIntegralLeft L js je
            else 0) +
           (if insideEndNode hmesh barriers p.1 hp = i then
              halfEdgeIntegralRight L js je
            else 0)) := by rfl

/-- Symmetric barrier-jump bilinear form assembled over oriented barrier facets (with factor `1/2`
accounting for the two orientations `{p, interiorPartner p}` of each undirected barrier edge). -/
def barrierBilinForm (hbar : IsBarrierSet hmesh barriers) (κ : Tri2 × Fin 3 → ℝ)
    (u v : ExtendedNode hmesh barriers → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p ∈ barriers.attach,
    let hp : p.1 ∈ interiorMeshFacets Ω mesh := hbar.subset_interior p.2
    κ p.1 * edgeLength p.1.1 p.1.2 *
      ((3 / 8 : ℝ) * (jumpStart hmesh barriers p.1 hp u * jumpStart hmesh barriers p.1 hp v +
          jumpEnd hmesh barriers p.1 hp u * jumpEnd hmesh barriers p.1 hp v) +
        (1 / 8 : ℝ) * (jumpStart hmesh barriers p.1 hp u * jumpEnd hmesh barriers p.1 hp v +
          jumpEnd hmesh barriers p.1 hp u * jumpStart hmesh barriers p.1 hp v))

theorem barrierBilinForm_def (hbar : IsBarrierSet hmesh barriers) (κ : Tri2 × Fin 3 → ℝ)
    (u v : ExtendedNode hmesh barriers → ℝ) :
    barrierBilinForm hmesh barriers hbar κ u v =
      (1 / 2 : ℝ) * ∑ p ∈ barriers.attach,
        let hp : p.1 ∈ interiorMeshFacets Ω mesh := hbar.subset_interior p.2
        κ p.1 * edgeLength p.1.1 p.1.2 *
          ((3 / 8 : ℝ) * (jumpStart hmesh barriers p.1 hp u * jumpStart hmesh barriers p.1 hp v +
              jumpEnd hmesh barriers p.1 hp u * jumpEnd hmesh barriers p.1 hp v) +
            (1 / 8 : ℝ) * (jumpStart hmesh barriers p.1 hp u * jumpEnd hmesh barriers p.1 hp v +
              jumpEnd hmesh barriers p.1 hp u * jumpStart hmesh barriers p.1 hp v)) := by rfl

/-- Symmetry of the barrier-jump bilinear form. -/
theorem barrierBilinForm_symm (hbar : IsBarrierSet hmesh barriers) (κ : Tri2 × Fin 3 → ℝ)
    (u v : ExtendedNode hmesh barriers → ℝ) :
    barrierBilinForm hmesh barriers hbar κ u v = barrierBilinForm hmesh barriers hbar κ v u := by
  rw [barrierBilinForm_def, barrierBilinForm_def]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

@[simp] theorem barrierBilinForm_zero_left (hbar : IsBarrierSet hmesh barriers)
    (κ : Tri2 × Fin 3 → ℝ) (v : ExtendedNode hmesh barriers → ℝ) :
    barrierBilinForm hmesh barriers hbar κ 0 v = 0 := by
  simp [barrierBilinForm_def]

@[simp] theorem barrierBilinForm_zero_right (hbar : IsBarrierSet hmesh barriers)
    (κ : Tri2 × Fin 3 → ℝ) (u : ExtendedNode hmesh barriers → ℝ) :
    barrierBilinForm hmesh barriers hbar κ u 0 = 0 := by
  simp [barrierBilinForm_def]

theorem barrierBilinForm_add_right (hbar : IsBarrierSet hmesh barriers) (κ : Tri2 × Fin 3 → ℝ)
    (u v₁ v₂ : ExtendedNode hmesh barriers → ℝ) :
    barrierBilinForm hmesh barriers hbar κ u (v₁ + v₂) =
      barrierBilinForm hmesh barriers hbar κ u v₁ +
        barrierBilinForm hmesh barriers hbar κ u v₂ := by
  simp only [barrierBilinForm_def, jumpStart_add, jumpEnd_add, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_; ring

theorem barrierBilinForm_smul_right (hbar : IsBarrierSet hmesh barriers) (κ : Tri2 × Fin 3 → ℝ)
    (c : ℝ) (u v : ExtendedNode hmesh barriers → ℝ) :
    barrierBilinForm hmesh barriers hbar κ u (c • v) =
      c * barrierBilinForm hmesh barriers hbar κ u v := by
  simp only [barrierBilinForm_def, jumpStart_smul, jumpEnd_smul]
  conv_rhs => rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_; ring

theorem barrierBilinForm_sum_right {ι : Type*} (s : Finset ι)
    (hbar : IsBarrierSet hmesh barriers) (κ : Tri2 × Fin 3 → ℝ)
    (u : ExtendedNode hmesh barriers → ℝ) (f : ι → ExtendedNode hmesh barriers → ℝ) :
    barrierBilinForm hmesh barriers hbar κ u (∑ a ∈ s, f a) =
      ∑ a ∈ s, barrierBilinForm hmesh barriers hbar κ u (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, barrierBilinForm_add_right, ih, Finset.sum_insert ha]

/-- Weighted sum of barrier box fluxes equals the symmetric barrier bilinear form whenever the
barrier transmissibility `κ` is partner-symmetric (`κ (interiorPartner p) = κ p`). -/
theorem sum_mul_barrierBoxFlux_eq_barrierBilinForm (hbar : IsBarrierSet hmesh barriers)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    (u v : ExtendedNode hmesh barriers → ℝ) :
    ∑ i : ExtendedNode hmesh barriers, u i * barrierBoxFlux hmesh barriers hbar κ i v =
      barrierBilinForm hmesh barriers hbar κ u v := by
  let F : { p // p ∈ barriers } → ℝ := fun p ↦
    let hp : p.1 ∈ interiorMeshFacets Ω mesh := hbar.subset_interior p.2
    κ p.1 * edgeLength p.1.1 p.1.2 *
      (u (insideStartNode hmesh barriers p.1 hp) *
          (3 / 8 * jumpStart hmesh barriers p.1 hp v + 1 / 8 * jumpEnd hmesh barriers p.1 hp v) +
       u (insideEndNode hmesh barriers p.1 hp) *
          (1 / 8 * jumpStart hmesh barriers p.1 hp v + 3 / 8 * jumpEnd hmesh barriers p.1 hp v))
  have hcollapse :
      ∑ i : ExtendedNode hmesh barriers, u i * barrierBoxFlux hmesh barriers hbar κ i v =
        -∑ p ∈ barriers.attach, F p := by
    simp_rw [barrierBoxFlux_def, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [halfEdgeIntegralLeft_eq, halfEdgeIntegralRight_eq, mul_add, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, F]
    ring
  let σp : { p // p ∈ barriers } → { p // p ∈ barriers } :=
    fun p ↦ ⟨hmesh.interiorPartner p.1, hbar.partner_mem p.2⟩
  have hσ_inv : Function.Involutive σp := fun p ↦
    Subtype.ext (hmesh.interiorPartner_interiorPartner (hbar.subset_interior p.2))
  have hsum_eq : ∑ p ∈ barriers.attach, F p = ∑ p ∈ barriers.attach, F (σp p) :=
    Finset.sum_bij (fun p _ ↦ σp p) (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ hσ_inv.injective h)
      (fun q _ ↦ ⟨σp q, Finset.mem_attach _ _, hσ_inv q⟩)
      (fun p _ ↦ congrArg F (hσ_inv p).symm)
  rw [hcollapse, barrierBilinForm_def]
  have havg : -∑ p ∈ barriers.attach, F p =
      (1 / 2 : ℝ) * ∑ p ∈ barriers.attach, -(F p + F (σp p)) := by
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← hsum_eq]; ring
  rw [havg]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp : p.1 ∈ interiorMeshFacets Ω mesh := hbar.subset_interior p.2
  have hlen := edgeLength_interiorPartner hmesh hp
  have hκp := hκ p.1 p.2
  dsimp only [F, σp]
  rw [hκp, hlen]
  rcases partner_start_end_cases hmesh barriers hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    simp only [jumpStart_def, jumpEnd_def, h1, h2, h3, h4] <;> ring

/-- Representation of `barrierBoxFlux` on box `i` as evaluation of the symmetric bilinear form
`barrierBilinForm` against the Lagrange basis vector `lagrangeBasisVec i`. -/
theorem barrierBoxFlux_eq_barrierBilinForm (hbar : IsBarrierSet hmesh barriers)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    (i : ExtendedNode hmesh barriers) (v : ExtendedNode hmesh barriers → ℝ) :
    barrierBoxFlux hmesh barriers hbar κ i v =
      barrierBilinForm hmesh barriers hbar κ (lagrangeBasisVec hmesh barriers i) v := by
  have h := sum_mul_barrierBoxFlux_eq_barrierBilinForm hmesh barriers hbar hκ
    (lagrangeBasisVec hmesh barriers i) v
  simpa [lagrangeBasisVec_apply] using h

@[simp] theorem barrierBoxFlux_zero (hbar : IsBarrierSet hmesh barriers) (κ : Tri2 × Fin 3 → ℝ)
    (i : ExtendedNode hmesh barriers) : barrierBoxFlux hmesh barriers hbar κ i 0 = 0 := by
  simp [barrierBoxFlux_def]

theorem barrierBoxFlux_add (hbar : IsBarrierSet hmesh barriers) {κ : Tri2 × Fin 3 → ℝ}
    (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    (i : ExtendedNode hmesh barriers) (v₁ v₂ : ExtendedNode hmesh barriers → ℝ) :
    barrierBoxFlux hmesh barriers hbar κ i (v₁ + v₂) =
      barrierBoxFlux hmesh barriers hbar κ i v₁ + barrierBoxFlux hmesh barriers hbar κ i v₂ := by
  simp only [barrierBoxFlux_eq_barrierBilinForm hmesh barriers hbar hκ, barrierBilinForm_add_right]

theorem barrierBoxFlux_smul (hbar : IsBarrierSet hmesh barriers) {κ : Tri2 × Fin 3 → ℝ}
    (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    (i : ExtendedNode hmesh barriers) (c : ℝ) (v : ExtendedNode hmesh barriers → ℝ) :
    barrierBoxFlux hmesh barriers hbar κ i (c • v) =
      c * barrierBoxFlux hmesh barriers hbar κ i v := by
  simp only [barrierBoxFlux_eq_barrierBilinForm hmesh barriers hbar hκ, barrierBilinForm_smul_right]

theorem barrierBoxFlux_sum {ι : Type*} (s : Finset ι) (hbar : IsBarrierSet hmesh barriers)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    (i : ExtendedNode hmesh barriers) (f : ι → ExtendedNode hmesh barriers → ℝ) :
    barrierBoxFlux hmesh barriers hbar κ i (∑ a ∈ s, f a) =
      ∑ a ∈ s, barrierBoxFlux hmesh barriers hbar κ i (f a) := by
  simp only [barrierBoxFlux_eq_barrierBilinForm hmesh barriers hbar hκ, barrierBilinForm_sum_right]

/-- Without barriers (`barriers = ∅`), the barrier box flux vanishes identically. -/
@[simp] theorem barrierBoxFlux_empty (κ : Tri2 × Fin 3 → ℝ)
    (i : ExtendedNode hmesh ∅) (v : ExtendedNode hmesh ∅ → ℝ) :
    barrierBoxFlux hmesh ∅ (isBarrierSet_empty hmesh) κ i v = 0 := by
  simp [barrierBoxFlux_def]

/-- On any undivided box `B_i` — including both non-barrier vertices and barrier tips where both
sides of every incident barrier edge belong to the same extended node `i` — the barrier flux
vanishes identically. -/
theorem barrierBoxFlux_eq_zero_of_undivided (hbar : IsBarrierSet hmesh barriers)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    {i : ExtendedNode hmesh barriers}
    (hundiv : ∀ p (hp : p ∈ barriers),
      (insideStartNode hmesh barriers p (hbar.subset_interior hp) = i ↔
        outsideStartNode hmesh barriers p (hbar.subset_interior hp) = i) ∧
      (insideEndNode hmesh barriers p (hbar.subset_interior hp) = i ↔
        outsideEndNode hmesh barriers p (hbar.subset_interior hp) = i))
    (v : ExtendedNode hmesh barriers → ℝ) :
    barrierBoxFlux hmesh barriers hbar κ i v = 0 := by
  rw [barrierBoxFlux_eq_barrierBilinForm hmesh barriers hbar hκ, barrierBilinForm_def]
  have hzero : ∀ p ∈ barriers.attach,
      jumpStart hmesh barriers p.1 (hbar.subset_interior p.2)
        (lagrangeBasisVec hmesh barriers i) = 0 ∧
      jumpEnd hmesh barriers p.1 (hbar.subset_interior p.2)
        (lagrangeBasisVec hmesh barriers i) = 0 := fun p _ ↦ by
    obtain ⟨hs, he⟩ := hundiv p.1 p.2
    rw [jumpStart_lagrangeBasisVec, jumpEnd_lagrangeBasisVec]
    constructor <;> split_ifs <;> simp_all
  have hsum : (∑ p ∈ barriers.attach,
      let hp : p.1 ∈ interiorMeshFacets Ω mesh := hbar.subset_interior p.2
      κ p.1 * edgeLength p.1.1 p.1.2 *
        ((3 / 8 : ℝ) * (jumpStart hmesh barriers p.1 hp (lagrangeBasisVec hmesh barriers i) *
            jumpStart hmesh barriers p.1 hp v +
            jumpEnd hmesh barriers p.1 hp (lagrangeBasisVec hmesh barriers i) *
            jumpEnd hmesh barriers p.1 hp v) +
          (1 / 8 : ℝ) * (jumpStart hmesh barriers p.1 hp (lagrangeBasisVec hmesh barriers i) *
            jumpEnd hmesh barriers p.1 hp v +
            jumpEnd hmesh barriers p.1 hp (lagrangeBasisVec hmesh barriers i) *
            jumpStart hmesh barriers p.1 hp v))) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    obtain ⟨h1, h2⟩ := hzero p hp
    simp [h1, h2]
  rw [hsum, mul_zero]

/-- Global barrier flux conservation: summing `barrierBoxFlux` over all extended dual boxes yields
`0` for any partner-symmetric barrier transmissibility `κ`. -/
theorem sum_barrierBoxFlux_eq_zero (hbar : IsBarrierSet hmesh barriers)
    {κ : Tri2 × Fin 3 → ℝ} (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    (v : ExtendedNode hmesh barriers → ℝ) :
    ∑ i : ExtendedNode hmesh barriers, barrierBoxFlux hmesh barriers hbar κ i v = 0 := by
  have h := sum_mul_barrierBoxFlux_eq_barrierBilinForm hmesh barriers hbar hκ (fun _ ↦ 1) v
  simp only [one_mul, barrierBilinForm_def, jumpStart_const, jumpEnd_const, zero_mul, add_zero,
    mul_zero, Finset.sum_const_zero] at h
  exact h

/-! ### 3. High-Permeable Fracture Flux and Box-DFM / FEM-DFM Equivalence (Remark 3.2) -/

/-- High-permeable fracture flux contribution `-∑_j a k_f ∂v/∂ν_j (x_j^F)` on extended dual box
`B_i`, assembled over a symmetric set of interior fracture facets `fractures` with aperture-times-
permeability weight `α` (factor `1/2` accounting for the two orientations of each undirected edge).
-/
def fractureBoxFlux (fractures : Finset (Tri2 × Fin 3)) (hfrac : IsBarrierSet hmesh fractures)
    (α : Tri2 × Fin 3 → ℝ) (i : ExtendedNode hmesh barriers)
    (v : ExtendedNode hmesh barriers → ℝ) : ℝ :=
  -((1 / 2 : ℝ) * ∑ p ∈ fractures.attach,
    let hp : p.1 ∈ interiorMeshFacets Ω mesh := hfrac.subset_interior p.2
    let L := edgeLength p.1.1 p.1.2
    let is := insideStartNode hmesh barriers p.1 hp
    let ie := insideEndNode hmesh barriers p.1 hp
    α p.1 *
      ((if is = i then (v ie - v is) / L else 0) +
       (if ie = i then (v is - v ie) / L else 0)))

theorem fractureBoxFlux_def (fractures : Finset (Tri2 × Fin 3))
    (hfrac : IsBarrierSet hmesh fractures) (α : Tri2 × Fin 3 → ℝ)
    (i : ExtendedNode hmesh barriers) (v : ExtendedNode hmesh barriers → ℝ) :
    fractureBoxFlux hmesh barriers fractures hfrac α i v =
      -((1 / 2 : ℝ) * ∑ p ∈ fractures.attach,
        let hp : p.1 ∈ interiorMeshFacets Ω mesh := hfrac.subset_interior p.2
        let L := edgeLength p.1.1 p.1.2
        let is := insideStartNode hmesh barriers p.1 hp
        let ie := insideEndNode hmesh barriers p.1 hp
        α p.1 *
          ((if is = i then (v ie - v is) / L else 0) +
           (if ie = i then (v is - v ie) / L else 0))) := by rfl

/-- One-dimensional tangential FEM-DFM bilinear form `∑_{e ∈ ℰ^F} ∫_e a k_f (∂_τ u)(∂_τ v) ds`
assembled over oriented fracture facets (with factor `1/2` per undirected edge). -/
def fractureFEMForm (fractures : Finset (Tri2 × Fin 3)) (hfrac : IsBarrierSet hmesh fractures)
    (α : Tri2 × Fin 3 → ℝ) (u v : ExtendedNode hmesh barriers → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p ∈ fractures.attach,
    let hp : p.1 ∈ interiorMeshFacets Ω mesh := hfrac.subset_interior p.2
    let L := edgeLength p.1.1 p.1.2
    let is := insideStartNode hmesh barriers p.1 hp
    let ie := insideEndNode hmesh barriers p.1 hp
    α p.1 * ((u ie - u is) / L) * ((v ie - v is) / L) * L

theorem fractureFEMForm_def (fractures : Finset (Tri2 × Fin 3))
    (hfrac : IsBarrierSet hmesh fractures) (α : Tri2 × Fin 3 → ℝ)
    (u v : ExtendedNode hmesh barriers → ℝ) :
    fractureFEMForm hmesh barriers fractures hfrac α u v =
      (1 / 2 : ℝ) * ∑ p ∈ fractures.attach,
        let hp : p.1 ∈ interiorMeshFacets Ω mesh := hfrac.subset_interior p.2
        let L := edgeLength p.1.1 p.1.2
        let is := insideStartNode hmesh barriers p.1 hp
        let ie := insideEndNode hmesh barriers p.1 hp
        α p.1 * ((u ie - u is) / L) * ((v ie - v is) / L) * L := by rfl

/-- Symmetry of the fracture FEM-DFM bilinear form. -/
theorem fractureFEMForm_symm (fractures : Finset (Tri2 × Fin 3))
    (hfrac : IsBarrierSet hmesh fractures) (α : Tri2 × Fin 3 → ℝ)
    (u v : ExtendedNode hmesh barriers → ℝ) :
    fractureFEMForm hmesh barriers fractures hfrac α u v =
      fractureFEMForm hmesh barriers fractures hfrac α v u := by
  rw [fractureFEMForm_def, fractureFEMForm_def]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_; ring

@[simp] theorem fractureFEMForm_zero_right (fractures : Finset (Tri2 × Fin 3))
    (hfrac : IsBarrierSet hmesh fractures) (α : Tri2 × Fin 3 → ℝ)
    (u : ExtendedNode hmesh barriers → ℝ) :
    fractureFEMForm hmesh barriers fractures hfrac α u 0 = 0 := by
  simp [fractureFEMForm_def]

theorem fractureFEMForm_add_right (fractures : Finset (Tri2 × Fin 3))
    (hfrac : IsBarrierSet hmesh fractures) (α : Tri2 × Fin 3 → ℝ)
    (u v₁ v₂ : ExtendedNode hmesh barriers → ℝ) :
    fractureFEMForm hmesh barriers fractures hfrac α u (v₁ + v₂) =
      fractureFEMForm hmesh barriers fractures hfrac α u v₁ +
        fractureFEMForm hmesh barriers fractures hfrac α u v₂ := by
  simp only [fractureFEMForm_def, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_; ring

theorem fractureFEMForm_smul_right (fractures : Finset (Tri2 × Fin 3))
    (hfrac : IsBarrierSet hmesh fractures) (α : Tri2 × Fin 3 → ℝ)
    (c : ℝ) (u v : ExtendedNode hmesh barriers → ℝ) :
    fractureFEMForm hmesh barriers fractures hfrac α u (c • v) =
      c * fractureFEMForm hmesh barriers fractures hfrac α u v := by
  simp only [fractureFEMForm_def, Pi.smul_apply, smul_eq_mul]
  conv_rhs => rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_; ring

theorem fractureFEMForm_sum_right {ι : Type*} (s : Finset ι)
    (fractures : Finset (Tri2 × Fin 3)) (hfrac : IsBarrierSet hmesh fractures)
    (α : Tri2 × Fin 3 → ℝ) (u : ExtendedNode hmesh barriers → ℝ)
    (f : ι → ExtendedNode hmesh barriers → ℝ) :
    fractureFEMForm hmesh barriers fractures hfrac α u (∑ a ∈ s, f a) =
      ∑ a ∈ s, fractureFEMForm hmesh barriers fractures hfrac α u (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, fractureFEMForm_add_right, ih, Finset.sum_insert ha]

/-- Remark 3.2 (`rm:1`): weighted sum of Box-DFM fracture fluxes equals the 1D FEM-DFM bilinear
form `∑_{e ∈ ℰ^F} ∫_e a k_f (∂_τ u)(∂_τ v) ds`. -/
theorem sum_mul_fractureBoxFlux_eq_fractureFEMForm (fractures : Finset (Tri2 × Fin 3))
    (hfrac : IsBarrierSet hmesh fractures) (α : Tri2 × Fin 3 → ℝ)
    (u v : ExtendedNode hmesh barriers → ℝ) :
    ∑ i : ExtendedNode hmesh barriers,
        u i * fractureBoxFlux hmesh barriers fractures hfrac α i v =
      fractureFEMForm hmesh barriers fractures hfrac α u v := by
  simp_rw [fractureBoxFlux_def, mul_neg, Finset.sum_neg_distrib, ← mul_assoc, Finset.mul_sum]
  rw [Finset.sum_comm, fractureFEMForm_def, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hL : edgeLength p.1.1 p.1.2 ≠ 0 := (edgeLength_pos p.1.1 p.1.2).ne'
  simp only [mul_assoc, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  field_simp [hL]
  ring

/-- Exact equivalence between the Box-DFM fracture flux and the FEM-DFM fracture stiffness entry
(Remark 3.2, `rm:1`). -/
theorem fractureBoxFlux_eq_fractureFEMForm (fractures : Finset (Tri2 × Fin 3))
    (hfrac : IsBarrierSet hmesh fractures) (α : Tri2 × Fin 3 → ℝ)
    (i : ExtendedNode hmesh barriers) (v : ExtendedNode hmesh barriers → ℝ) :
    fractureBoxFlux hmesh barriers fractures hfrac α i v =
      fractureFEMForm hmesh barriers fractures hfrac α (lagrangeBasisVec hmesh barriers i) v := by
  have h := sum_mul_fractureBoxFlux_eq_fractureFEMForm hmesh barriers fractures hfrac α
    (lagrangeBasisVec hmesh barriers i) v
  simpa [lagrangeBasisVec_apply] using h

theorem fractureBoxFlux_sum {ι : Type*} (s : Finset ι) (fractures : Finset (Tri2 × Fin 3))
    (hfrac : IsBarrierSet hmesh fractures) (α : Tri2 × Fin 3 → ℝ)
    (i : ExtendedNode hmesh barriers) (f : ι → ExtendedNode hmesh barriers → ℝ) :
    fractureBoxFlux hmesh barriers fractures hfrac α i (∑ a ∈ s, f a) =
      ∑ a ∈ s, fractureBoxFlux hmesh barriers fractures hfrac α i (f a) := by
  simp only [fractureBoxFlux_eq_fractureFEMForm, fractureFEMForm_sum_right]

theorem fractureBoxFlux_smul (fractures : Finset (Tri2 × Fin 3))
    (hfrac : IsBarrierSet hmesh fractures) (α : Tri2 × Fin 3 → ℝ)
    (i : ExtendedNode hmesh barriers) (c : ℝ) (v : ExtendedNode hmesh barriers → ℝ) :
    fractureBoxFlux hmesh barriers fractures hfrac α i (c • v) =
      c * fractureBoxFlux hmesh barriers fractures hfrac α i v := by
  simp only [fractureBoxFlux_eq_fractureFEMForm, fractureFEMForm_smul_right]

/-- Global fracture flux conservation: summing `fractureBoxFlux` over all extended boxes gives `0`.
-/
theorem sum_fractureBoxFlux_eq_zero (fractures : Finset (Tri2 × Fin 3))
    (hfrac : IsBarrierSet hmesh fractures) (α : Tri2 × Fin 3 → ℝ)
    (v : ExtendedNode hmesh barriers → ℝ) :
    ∑ i : ExtendedNode hmesh barriers,
        fractureBoxFlux hmesh barriers fractures hfrac α i v = 0 := by
  have h := sum_mul_fractureBoxFlux_eq_fractureFEMForm hmesh barriers fractures hfrac α
    (fun _ ↦ 1) v
  simp only [one_mul, fractureFEMForm_def, sub_self, zero_div, mul_zero, zero_mul,
    Finset.sum_const_zero] at h
  exact h

/-! ### 4. Discrete Box-DFM Schemes, Reduction Without Barriers, and Global Conservation -/

/-- Classical vertex-centered box scheme (`eq:Box0`) on a barrier-free mesh. -/
def SatisfiesBox0 (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (rhs p : ExtendedNode hmesh ∅ → ℝ) : Prop :=
  ∀ i : ExtendedNode hmesh ∅, bulkBoxFlux hmesh ∅ K i p = rhs i

theorem satisfiesBox0_iff (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (rhs p : ExtendedNode hmesh ∅ → ℝ) :
    SatisfiesBox0 hmesh K rhs p ↔ ∀ i, bulkBoxFlux hmesh ∅ K i p = rhs i := Iff.rfl

/-- Traditional Box-DFM scheme (`eq:BoxF`) for porous media with high-permeable fractures. -/
def SatisfiesBoxF (fractures : Finset (Tri2 × Fin 3)) (hfrac : IsBarrierSet hmesh fractures)
    (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ) (α : Tri2 × Fin 3 → ℝ)
    (rhs p : ExtendedNode hmesh ∅ → ℝ) : Prop :=
  ∀ i : ExtendedNode hmesh ∅,
    bulkBoxFlux hmesh ∅ K i p + fractureBoxFlux hmesh ∅ fractures hfrac α i p = rhs i

theorem satisfiesBoxF_iff (fractures : Finset (Tri2 × Fin 3))
    (hfrac : IsBarrierSet hmesh fractures) (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (α : Tri2 × Fin 3 → ℝ) (rhs p : ExtendedNode hmesh ∅ → ℝ) :
    SatisfiesBoxF hmesh fractures hfrac K α rhs p ↔
      ∀ i, bulkBoxFlux hmesh ∅ K i p + fractureBoxFlux hmesh ∅ fractures hfrac α i p = rhs i :=
  Iff.rfl

/-- Extended Box-DFM scheme (`eq:BoxB`) for porous media with low-permeable barriers. -/
def SatisfiesBoxB (hbar : IsBarrierSet hmesh barriers)
    (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ) (κ : Tri2 × Fin 3 → ℝ)
    (rhs p : ExtendedNode hmesh barriers → ℝ) : Prop :=
  ∀ i : ExtendedNode hmesh barriers,
    bulkBoxFlux hmesh barriers K i p + barrierBoxFlux hmesh barriers hbar κ i p = rhs i

theorem satisfiesBoxB_iff (hbar : IsBarrierSet hmesh barriers)
    (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ) (κ : Tri2 × Fin 3 → ℝ)
    (rhs p : ExtendedNode hmesh barriers → ℝ) :
    SatisfiesBoxB hmesh barriers hbar K κ rhs p ↔
      ∀ i, bulkBoxFlux hmesh barriers K i p + barrierBoxFlux hmesh barriers hbar κ i p = rhs i :=
  Iff.rfl

/-- Combined extended Box-DFM scheme (`eq:BoxFB`) for fracture and barrier networks. -/
def SatisfiesBoxFB (hbar : IsBarrierSet hmesh barriers)
    (fractures : Finset (Tri2 × Fin 3)) (hfrac : IsBarrierSet hmesh fractures)
    (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ) (α κ : Tri2 × Fin 3 → ℝ)
    (rhs p : ExtendedNode hmesh barriers → ℝ) : Prop :=
  ∀ i : ExtendedNode hmesh barriers,
    bulkBoxFlux hmesh barriers K i p +
      fractureBoxFlux hmesh barriers fractures hfrac α i p +
      barrierBoxFlux hmesh barriers hbar κ i p = rhs i

theorem satisfiesBoxFB_iff (hbar : IsBarrierSet hmesh barriers)
    (fractures : Finset (Tri2 × Fin 3)) (hfrac : IsBarrierSet hmesh fractures)
    (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ) (α κ : Tri2 × Fin 3 → ℝ)
    (rhs p : ExtendedNode hmesh barriers → ℝ) :
    SatisfiesBoxFB hmesh barriers hbar fractures hfrac K α κ rhs p ↔
      ∀ i, bulkBoxFlux hmesh barriers K i p +
        fractureBoxFlux hmesh barriers fractures hfrac α i p +
        barrierBoxFlux hmesh barriers hbar κ i p = rhs i :=
  Iff.rfl

/-- In the absence of barriers, the extended scheme `eq:BoxB` is identical to `eq:Box0`. -/
theorem satisfiesBoxB_empty_iff_satisfiesBox0 (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (κ : Tri2 × Fin 3 → ℝ) (rhs p : ExtendedNode hmesh ∅ → ℝ) :
    SatisfiesBoxB hmesh ∅ (isBarrierSet_empty hmesh) K κ rhs p ↔
      SatisfiesBox0 hmesh K rhs p := by
  simp [satisfiesBoxB_iff, satisfiesBox0_iff]

/-- In the absence of barriers, the combined scheme `eq:BoxFB` is identical to the traditional
Box-DFM `eq:BoxF`. -/
theorem satisfiesBoxFB_empty_iff_satisfiesBoxF (fractures : Finset (Tri2 × Fin 3))
    (hfrac : IsBarrierSet hmesh fractures) (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ)
    (α κ : Tri2 × Fin 3 → ℝ) (rhs p : ExtendedNode hmesh ∅ → ℝ) :
    SatisfiesBoxFB hmesh ∅ (isBarrierSet_empty hmesh) fractures hfrac K α κ rhs p ↔
      SatisfiesBoxF hmesh fractures hfrac K α rhs p := by
  simp [satisfiesBoxFB_iff, satisfiesBoxF_iff]

/-- On any undivided box (non-barrier vertex or barrier tip), the `eq:BoxB` equation reduces to
the unfractured box equation `bulkBoxFlux = rhs`. -/
theorem boxB_eq_box0_at_undivided (hbar : IsBarrierSet hmesh barriers)
    (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ) {κ : Tri2 × Fin 3 → ℝ}
    (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    {rhs p : ExtendedNode hmesh barriers → ℝ}
    (hsol : SatisfiesBoxB hmesh barriers hbar K κ rhs p)
    {i : ExtendedNode hmesh barriers}
    (hundiv : ∀ q (hq : q ∈ barriers),
      (insideStartNode hmesh barriers q (hbar.subset_interior hq) = i ↔
        outsideStartNode hmesh barriers q (hbar.subset_interior hq) = i) ∧
      (insideEndNode hmesh barriers q (hbar.subset_interior hq) = i ↔
        outsideEndNode hmesh barriers q (hbar.subset_interior hq) = i)) :
    bulkBoxFlux hmesh barriers K i p = rhs i := by
  have hi := hsol i
  rwa [barrierBoxFlux_eq_zero_of_undivided hmesh barriers hbar hκ hundiv p, add_zero] at hi

/-- Global discrete mass conservation for `eq:BoxB`: internal bulk and barrier fluxes cancel
identically across all extended dual boxes. -/
theorem global_conservation_boxB (hbar : IsBarrierSet hmesh barriers)
    (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ) {κ : Tri2 × Fin 3 → ℝ}
    (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    {rhs p : ExtendedNode hmesh barriers → ℝ}
    (hsol : SatisfiesBoxB hmesh barriers hbar K κ rhs p) :
    ∑ i : ExtendedNode hmesh barriers, rhs i = 0 := by
  have hsum : ∑ i : ExtendedNode hmesh barriers, rhs i =
      (∑ i : ExtendedNode hmesh barriers, bulkBoxFlux hmesh barriers K i p) +
        (∑ i : ExtendedNode hmesh barriers, barrierBoxFlux hmesh barriers hbar κ i p) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (hsol i).symm
  rw [hsum, sum_bulkBoxFlux_eq_zero, sum_barrierBoxFlux_eq_zero hmesh barriers hbar hκ, add_zero]

/-- Global discrete mass conservation for `eq:BoxFB`: internal bulk, fracture, and barrier fluxes
cancel identically across all extended dual boxes. -/
theorem global_conservation_boxFB (hbar : IsBarrierSet hmesh barriers)
    (fractures : Finset (Tri2 × Fin 3)) (hfrac : IsBarrierSet hmesh fractures)
    (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ) (α : Tri2 × Fin 3 → ℝ) {κ : Tri2 × Fin 3 → ℝ}
    (hκ : ∀ p ∈ barriers, κ (hmesh.interiorPartner p) = κ p)
    {rhs p : ExtendedNode hmesh barriers → ℝ}
    (hsol : SatisfiesBoxFB hmesh barriers hbar fractures hfrac K α κ rhs p) :
    ∑ i : ExtendedNode hmesh barriers, rhs i = 0 := by
  have hsum : ∑ i : ExtendedNode hmesh barriers, rhs i =
      (∑ i : ExtendedNode hmesh barriers, bulkBoxFlux hmesh barriers K i p) +
        (∑ i : ExtendedNode hmesh barriers,
          fractureBoxFlux hmesh barriers fractures hfrac α i p) +
        (∑ i : ExtendedNode hmesh barriers, barrierBoxFlux hmesh barriers hbar κ i p) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (hsol i).symm
  rw [hsum, sum_bulkBoxFlux_eq_zero, sum_fractureBoxFlux_eq_zero,
    sum_barrierBoxFlux_eq_zero hmesh barriers hbar hκ, add_zero, add_zero]

end BoxSchemes

end Papers.arxiv_2404_18338

end
