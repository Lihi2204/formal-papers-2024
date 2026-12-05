module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samy Abbes, "Convergence of distributions
   on paths", arXiv:2410.01863, https://arxiv.org/abs/2410.01863, DOI:
   https://doi.org/10.1007/978-3-031-43587-4_1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01863.BlockGrowth
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# Recursive Computation of the Residual Matrix and Subexponential Degree

Formalizes Theorem 4.4 (`thr:1`), the §4.2 recursive residual-matrix computation steps
(repaired Case 1b with reachable tail `T*`, together with Case 1a and Case 2), and repaired
Corollary 4.5 (`cor:3`, Rothblum's minimal-polynomial multiplicity equals height) from
`2024-FCT-arxiv.tex`.

## Main declarations

* Theorem 4.4 (`thr:1`):
  `WeightedDigraph.residualOrder_eq_height`,
  `WeightedDigraph.subexpDegree_eq_height_sub_one`,
  `WeightedDigraph.residualMatrix_pos_iff_exists_dominantChain`.
* §4.2 Recursive computation:
  `WeightedDigraph.recursive_residual_case_lt`,
  `WeightedDigraph.recursive_residual_case_eq`,
  `WeightedDigraph.recursive_residual_case_succ`.
* Corollary 4.5 (`cor:3`, repaired):
  `WeightedDigraph.minpoly_rootMultiplicity_spectralRadius_eq_height`,
  `WeightedDigraph.genEigenspaceIndexRho_eq_height`.
-/

public section

open Filter Matrix Polynomial Topology
open scoped BigOperators

namespace Papers.arxiv_2410_01863

namespace WeightedDigraph

/-! ### 1. Limit, matrix, and residual-triple helpers -/

section PrivateHelpers

variable {V : Type*}

private theorem nhdsWithin_Ioo_neBot' {r : ℝ} (hr : 0 < r) :
    (nhdsWithin r (Set.Ioo 0 r)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hr.ne]; exact ⟨hr.le, le_rfl⟩)

private theorem mul_lt_one_of_mem_Ioo_inv {r s : ℝ} (hr : 0 < r) (hs : s ∈ Set.Ioo 0 r⁻¹) :
    s * r < 1 := by
  have h1 := mul_lt_mul_of_pos_right hs.2 hr
  rwa [inv_mul_cancel₀ hr.ne'] at h1

private theorem tendsto_finset_sum_aux {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {a : ι → β}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem tendsto_one_sub_mul_pow_zero' {r : ℝ} (hr : r ≠ 0) {d : ℕ} (hd : d ≠ 0) :
    Tendsto (fun s : ℝ ↦ (1 - r⁻¹ * s) ^ d) (nhdsWithin r (Set.Ioo 0 r)) (𝓝 0) := by
  have hc : Continuous fun s : ℝ ↦ (1 - r⁻¹ * s) ^ d :=
    (continuous_const.sub (continuous_const.mul continuous_id)).pow d
  have ht : Tendsto (fun s : ℝ ↦ (1 - r⁻¹ * s) ^ d) (𝓝 r) (𝓝 0) := by
    simpa [inv_mul_cancel₀ hr, zero_pow hd] using (hc.continuousAt (x := r)).tendsto
  exact ht.mono_left nhdsWithin_le_nhds

private theorem matrix_eq_inv_of_mul_eq_one' [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (hAB : A * B = 1) : B = A⁻¹ := by
  have hunit : IsUnit A.det :=
    (left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hAB, Matrix.det_one])).isUnit
  calc B = (A⁻¹ * A) * B := by rw [Matrix.nonsing_inv_mul A hunit, Matrix.one_mul]
    _ = A⁻¹ := by rw [Matrix.mul_assoc, hAB, Matrix.mul_one]

private theorem tendsto_growthMatrix_of_spectralRadius_lt [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} {r : ℝ} (hr : 0 < r) (hW_lt : W.spectralRadius < r) :
    Tendsto W.growthMatrix (nhdsWithin r⁻¹ (Set.Ioo 0 r⁻¹)) (𝓝 (W.growthMatrix r⁻¹)) := by
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
  have hlt : r⁻¹ * W.spectralRadius < 1 := by
    have h := mul_lt_mul_of_pos_left hW_lt hr_inv
    rwa [inv_mul_cancel₀ hr.ne'] at h
  have hdet : (1 - r⁻¹ • W.adjMatrix).det ≠ 0 := left_ne_zero_of_mul_eq_one <| by
    rw [← Matrix.det_mul, W.one_sub_smul_mul_growthMatrix hr_inv.le hlt, Matrix.det_one]
  have hcont_sub : ContinuousAt (fun s : ℝ ↦ 1 - s • W.adjMatrix) r⁻¹ :=
    (continuous_const.sub (continuous_id.smul continuous_const)).continuousAt
  have hcont_inv : ContinuousAt (Inv.inv : Matrix V V ℝ → Matrix V V ℝ)
      (1 - r⁻¹ • W.adjMatrix) :=
    continuousAt_matrix_inv (1 - r⁻¹ • W.adjMatrix)
      (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)
  have heq_r : (1 - r⁻¹ • W.adjMatrix)⁻¹ = W.growthMatrix r⁻¹ :=
    (matrix_eq_inv_of_mul_eq_one' (W.one_sub_smul_mul_growthMatrix hr_inv.le hlt)).symm
  have htend : Tendsto (fun s : ℝ ↦ (1 - s • W.adjMatrix)⁻¹)
      (nhdsWithin r⁻¹ (Set.Ioo 0 r⁻¹)) (𝓝 (W.growthMatrix r⁻¹)) := by
    rw [← heq_r]
    exact (hcont_inv.tendsto.comp hcont_sub.tendsto).mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_lt : s * W.spectralRadius < 1 :=
    (mul_le_mul_of_nonneg_left hW_lt.le hs.1.le).trans_lt (mul_lt_one_of_mem_Ioo_inv hr hs)
  exact (matrix_eq_inv_of_mul_eq_one' (W.one_sub_smul_mul_growthMatrix hs.1.le hs_lt)).symm

private theorem tendsto_pow_sub_smul_growthMatrix_eq_zero_of_lt_sr [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} {r : ℝ} (hr : 0 < r) (hW_lt : W.spectralRadius < r)
    {k : ℕ} (hk : 0 < k) :
    Tendsto (fun s : ℝ ↦ (1 - r * s) ^ k • W.growthMatrix s)
      (nhdsWithin r⁻¹ (Set.Ioo 0 r⁻¹)) (𝓝 0) := by
  simpa [inv_inv] using (tendsto_one_sub_mul_pow_zero' (inv_ne_zero hr.ne') hk.ne').smul
    (tendsto_growthMatrix_of_spectralRadius_lt hr hW_lt)

private theorem tendsto_pow_sub_smul_growthMatrix_eq_zero_of_order_lt [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) {k : ℕ} (hk : W.residualOrder < k) :
    Tendsto (fun s : ℝ ↦ (1 - W.spectralRadius * s) ^ k • W.growthMatrix s)
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 0) :=
  tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦ by
    simpa [Matrix.smul_apply, smul_eq_mul] using
      tendsto_pow_sub_mul_growthMatrix_entry_eq_zero_of_lt hρ hk x y

private theorem tendsto_matrix_mul {α β γ : Type*} [Fintype β] {l : Filter ℝ}
    {f : ℝ → Matrix α β ℝ} {g : ℝ → Matrix β γ ℝ} {A : Matrix α β ℝ} {B : Matrix β γ ℝ}
    (hf : Tendsto f l (𝓝 A)) (hg : Tendsto g l (𝓝 B)) :
    Tendsto (fun s ↦ f s * g s) l (𝓝 (A * B)) := by
  refine tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦ ?_
  simp only [Matrix.mul_apply]
  refine tendsto_finset_sum_aux Finset.univ fun z _ ↦ ?_
  exact ((continuous_id.matrix_elem x z).continuousAt.tendsto.comp hf).mul
    ((continuous_id.matrix_elem z y).continuousAt.tendsto.comp hg)

private theorem tendsto_matrix_elem {α β : Type*} {l : Filter ℝ} {f : ℝ → Matrix α β ℝ}
    {A : Matrix α β ℝ} (hf : Tendsto f l (𝓝 A)) (a : α) (b : β) :
    Tendsto (fun s ↦ f s a b) l (𝓝 (A a b)) :=
  (continuous_id.matrix_elem a b).continuousAt.tendsto.comp hf

private theorem tendsto_matrix_elem_zero {α β : Type*} {l : Filter ℝ} {f : ℝ → Matrix α β ℝ}
    (hf : Tendsto f l (𝓝 0)) (a : α) (b : β) :
    Tendsto (fun s ↦ f s a b) l (𝓝 0) := by
  simpa using tendsto_matrix_elem hf a b

private theorem tendsto_pow_add_smul_zero {α β : Type*} {r : ℝ} (hr : r ≠ 0) {k m : ℕ}
    (hk : k ≠ 0) {f : ℝ → Matrix α β ℝ} {A : Matrix α β ℝ}
    (hf : Tendsto (fun s : ℝ ↦ (1 - r * s) ^ m • f s) (nhdsWithin r⁻¹ (Set.Ioo 0 r⁻¹)) (𝓝 A)) :
    Tendsto (fun s : ℝ ↦ (1 - r * s) ^ (k + m) • f s)
      (nhdsWithin r⁻¹ (Set.Ioo 0 r⁻¹)) (𝓝 0) := by
  have hpow0 : Tendsto (fun s : ℝ ↦ (1 - r * s) ^ k) (nhdsWithin r⁻¹ (Set.Ioo 0 r⁻¹)) (𝓝 0) := by
    simpa [inv_inv] using tendsto_one_sub_mul_pow_zero' (inv_ne_zero hr) hk
  refine (by simpa using hpow0.smul hf : Tendsto (fun s : ℝ ↦
      (1 - r * s) ^ k • ((1 - r * s) ^ m • f s))
    (nhdsWithin r⁻¹ (Set.Ioo 0 r⁻¹)) (𝓝 0)).congr fun s ↦ by rw [smul_smul, ← pow_add]

private theorem smul_mul_adj_mul_smul_apply {α β : Type*} [Fintype α] [Fintype β]
    (c₁ c₂ s : ℝ) (M₁ : Matrix α α ℝ) (X : Matrix α β ℝ) (M₂ : Matrix β β ℝ) (a : α) (b : β) :
    (c₁ * c₂) * (s * (M₁ * X * M₂) a b) =
      s * (((c₁ • M₁) * X * (c₂ • M₂)) a b) := by
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

private theorem eq_of_isResidualTriple [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {h : ℕ} {Θ : Matrix V V ℝ}
    (htrip : W.IsResidualTriple W.spectralRadius⁻¹ h Θ) :
    W.residualOrder = h ∧ W.residualMatrix = Θ := by
  obtain ⟨_, _, hpu⟩ := existsUnique_isResidualTriple hρ
  have h12 := (hpu (W.spectralRadius⁻¹, W.residualOrder, W.residualMatrix)
    (isResidualTriple_residualMatrix hρ)).trans (hpu (W.spectralRadius⁻¹, h, Θ) htrip).symm
  exact ⟨congrArg (fun q ↦ q.2.1) h12, congrArg (fun q ↦ q.2.2) h12⟩

private theorem subdigraph_accessClass_residual_props [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) {D : Set V} [Fintype D]
    (hD : W.IsAccessClass D) (hD_ρ : (W.subdigraph D).spectralRadius = W.spectralRadius) :
    (W.subdigraph D).residualOrder = 1 ∧
      (∀ x y : D, 0 < (W.subdigraph D).residualMatrix x y) ∧
      Tendsto (fun s : ℝ ↦ (1 - W.spectralRadius * s) ^ 1 • (W.subdigraph D).growthMatrix s)
        (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹))
        (𝓝 (W.subdigraph D).residualMatrix) := by
  let WD := W.subdigraph D
  have hWD_ρ : 0 < WD.spectralRadius := hD_ρ.symm ▸ hρ
  have hconn : WD.IsStronglyConnected := isStronglyConnected_subdigraph_of_isAccessClass hD
  have _ : Nonempty D := hD.nonempty.to_subtype
  have humb : WD.IsUmbrella :=
    IsStronglyConnected.isUmbrella hconn (adjMatrix_ne_zero_of_pos_spectralRadius hWD_ρ).2
  have hord : WD.residualOrder = 1 :=
    augmentedUmbrella_residualOrder_eq_one humb.isAugmentedUmbrella
  have hpos : ∀ x y : D, 0 < WD.residualMatrix x y := fun x y ↦ by
    rw [umbrella_residualMatrix_pos_iff humb x y]
    exact ⟨(WD.isStronglyConnected_def).mp hconn x y, Set.univ,
      (isBasicClass_iff_eq_univ_of_isStronglyConnected hconn Set.univ).mpr rfl, Set.mem_univ y⟩
  have hlim : Tendsto (fun s : ℝ ↦ (1 - W.spectralRadius * s) ^ 1 • WD.growthMatrix s)
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 WD.residualMatrix) := by
    have h0 := WD.tendsto_residualMatrix hWD_ρ
    rw [show WD.spectralRadius = W.spectralRadius from hD_ρ,
      show WD.residualOrder = 1 from hord] at h0
    exact h0
  exact ⟨hord, hpos, hlim⟩

private theorem pos_inv_mul_triple_iff {α β : Type*} [Fintype α] [Fintype β]
    {M₁ : Matrix α α ℝ} {X : Matrix α β ℝ} {M₂ : Matrix β β ℝ} {r : ℝ} (hr : 0 < r)
    (hM₁_pos : ∀ a b : α, 0 < M₁ a b) (hX_nn : ∀ a b, 0 ≤ X a b)
    (hM₂_nn : ∀ u v : β, 0 ≤ M₂ u v) (x : α) (y : β) :
    0 < r * (M₁ * X * M₂) x y ↔ ∃ d : α, ∃ u : β, 0 < X d u ∧ 0 < M₂ u y := by
  have hM₁X_nn : ∀ z, 0 ≤ (M₁ * X) x z := fun z ↦ by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun d _ ↦ mul_nonneg (hM₁_pos x d).le (hX_nn d z)
  rw [mul_pos_iff_of_pos_left hr, Matrix.mul_apply,
    Finset.sum_pos_iff_of_nonneg fun z _ ↦ mul_nonneg (hM₁X_nn z) (hM₂_nn z y)]
  constructor
  · rintro ⟨u, _, hu⟩
    have h1 : 0 < (M₁ * X) x u := pos_of_mul_pos_left hu (hM₂_nn u y)
    have h2 : 0 < M₂ u y := pos_of_mul_pos_right hu (hM₁X_nn u)
    rw [Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg fun d _ ↦
      mul_nonneg (hM₁_pos x d).le (hX_nn d u)] at h1
    obtain ⟨d, _, hd⟩ := h1
    exact ⟨d, u, pos_of_mul_pos_right hd (hM₁_pos x d).le, h2⟩
  · rintro ⟨d, u, hdu, hu⟩
    refine ⟨u, Finset.mem_univ u, mul_pos ?_ hu⟩
    rw [Matrix.mul_apply]
    exact Finset.sum_pos' (fun d' _ ↦ mul_nonneg (hM₁_pos x d').le (hX_nn d' u))
      ⟨d, Finset.mem_univ d, mul_pos (hM₁_pos x d) hdu⟩

private theorem reachableFromInCompl_spectralRadius_eq_of_subset [Fintype V]
    {W : WeightedDigraph V} {D B₂ : Set V} [Fintype (Dᶜ : Set V)]
    [Fintype (W.reachableFromInCompl D)]
    (hDc_ρ : (W.subdigraph Dᶜ).spectralRadius = W.spectralRadius)
    (hB₂_basic : W.IsBasicClass B₂) (hB₂_T : B₂ ⊆ W.reachableFromCompl D) :
    ((W.subdigraph Dᶜ).subdigraph (W.reachableFromInCompl D)).spectralRadius =
      W.spectralRadius := by
  classical
  let WDc := W.subdigraph Dᶜ
  let Tstar := W.reachableFromInCompl D
  let WT := WDc.subdigraph Tstar
  let C₂ : Set Tstar := {u : Tstar | u.1.1 ∈ B₂}
  let _ : Fintype B₂ := Fintype.ofFinite _
  let _ : Fintype C₂ := Fintype.ofFinite _
  let eC : C₂ ≃ B₂ :=
    ⟨fun u ↦ ⟨u.1.1.1, u.2⟩,
     fun v ↦ ⟨⟨⟨v.1, ((W.mem_reachableFromCompl_iff D v.1).mp (hB₂_T v.2)).1⟩,
       (W.mem_reachableFromInCompl_iff D _).mpr
         ((W.mem_reachableFromCompl_iff D v.1).mp (hB₂_T v.2)).2⟩, v.2⟩,
     fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext rfl)), fun _ ↦ Subtype.ext rfl⟩
  have hC₂_sr : (WT.subdigraph C₂).spectralRadius = W.spectralRadius := by
    rw [spectralRadius_eq_of_equiv (W₂ := W.subdigraph B₂) eC
      fun _ _ ↦ by simp [eC, subdigraph_weight, WT, WDc]]
    exact ((W.isBasicClass_iff_of_fintype B₂).mp hB₂_basic).2
  exact le_antisymm ((WDc.spectralRadius_subdigraph_le Tstar).trans hDc_ρ.le)
    (hC₂_sr ▸ WT.spectralRadius_subdigraph_le C₂)

private theorem exists_nonzero_prod_of_height_succ_aux [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) {D : Set V} [Fintype D]
    [Fintype (Dᶜ : Set V)] (hD : W.IsAccessClass D) (hfin : W.IsFinalSet Dᶜ)
    (hD_ρ : (W.subdigraph D).spectralRadius = W.spectralRadius)
    (hDc_ρ : (W.subdigraph Dᶜ).spectralRadius = W.spectralRadius)
    (hh : W.height = (W.subdigraph Dᶜ).height + 1)
    (ih_Dc : ∀ u v : (Dᶜ : Set V), 0 < (W.subdigraph Dᶜ).residualMatrix u v ↔
      ∃ L' : List (Set (Dᶜ : Set V)), (W.subdigraph Dᶜ).IsDominantChain L' ∧
        (∃ C₁ ∈ L'.head?, ∃ a ∈ C₁, (W.subdigraph Dᶜ).HasAccess u a) ∧
        (∃ Ch ∈ L'.getLast?, ∃ b ∈ Ch, (W.subdigraph Dᶜ).HasAccess b v)) :
    (W.subdigraph D).residualMatrix *
      (Matrix.of fun (a : D) (b : (Dᶜ : Set V)) ↦ W.adjMatrix a.1 b.1) *
      (W.subdigraph Dᶜ).residualMatrix ≠ 0 := by
  let WD := W.subdigraph D
  let WDc := W.subdigraph Dᶜ
  have hDc_pos : 0 < WDc.spectralRadius := hDc_ρ.symm ▸ hρ
  obtain ⟨_, hWD_pos, _⟩ := subdigraph_accessClass_residual_props hρ hD hD_ρ
  obtain ⟨_, L, hLdom⟩ := height_pos_of_spectralRadius_pos hρ
  obtain ⟨hL, hlen⟩ := (W.isDominantChain_def L).mp hLdom
  cases L with
  | nil => exact absurd rfl ((W.isBasicChain_def []).mp hL).1
  | cons B₁ t =>
    have hB₁D : B₁ = D := by
      by_contra hne
      have hB₁_acc := ((W.isBasicClass_def B₁).mp
        (((W.isBasicChain_def _).mp hL).2.1 B₁ (by simp))).1
      have hB₁_sub : B₁ ⊆ Dᶜ := fun z hz hzD ↦ hne (hB₁_acc.eq_of_mem_of_mem hD hz hzD)
      have hpre := isBasicChain_preimage_of_isFinalSet hfin hDc_ρ hL
        (basicChain_subset_of_isFinalSet_of_head hfin hL rfl hB₁_sub)
      have hle := hpre.length_le_height
      simp only [List.length_map, hlen, hh] at hle
      omega
    rw [hB₁D] at hL
    cases t with
    | nil =>
      have h1 : 1 ≤ WDc.height := (height_pos_of_spectralRadius_pos hDc_pos).1
      simp only [List.length_singleton] at hlen; dsimp only [WDc] at h1; omega
    | cons B₂ t' =>
      obtain ⟨_, hbasic, hch⟩ := (W.isBasicChain_def _).mp hL
      rw [List.isChain_cons_cons] at hch
      have htL : W.IsBasicChain (B₂ :: t') := (W.isBasicChain_def _).mpr
        ⟨by simp, fun C hC ↦ hbasic C (List.mem_cons_of_mem D hC), hch.2⟩
      have hB₂_acc := ((W.isBasicClass_def B₂).mp (hbasic B₂ (by simp))).1
      have hB₂_sub : B₂ ⊆ Dᶜ := fun z hz hzD ↦ hch.1.1 (hB₂_acc.eq_of_mem_of_mem hD hz hzD).symm
      have hsub := basicChain_subset_of_isFinalSet_of_head hfin htL rfl hB₂_sub
      let L' := (B₂ :: t').map (fun B ↦ (Subtype.val ⁻¹' B : Set (Dᶜ : Set V)))
      have hL' : WDc.IsBasicChain L' := isBasicChain_preimage_of_isFinalSet hfin hDc_ρ htL hsub
      have hL'len : L'.length = WDc.height := by
        simp only [L', List.length_map, List.length_cons, WDc] at hlen ⊢; omega
      have hL'dom : WDc.IsDominantChain L' := (WDc.isDominantChain_def L').mpr ⟨hL', hL'len⟩
      obtain ⟨d₀, hd₀, b₂, hb₂, hd₀b₂⟩ := (W.classAccess_def D B₂).mp hch.1.2
      have hb₂_Dc : b₂ ∈ Dᶜ := hB₂_sub hb₂
      obtain ⟨d, hd, u, hu, hdu, hub₂⟩ := exists_edge_cross_of_hasAccess hd₀ hb₂_Dc hd₀b₂
      obtain ⟨Ch, hCh⟩ : ∃ Ch, L'.getLast? = some Ch :=
        Option.isSome_iff_exists.mp (by simp [L'])
      have hCh_acc := ((WDc.isBasicClass_def Ch).mp
        (((WDc.isBasicChain_def L').mp hL').2.1 Ch (List.mem_of_getLast? hCh))).1
      obtain ⟨y₀, hy₀⟩ := hCh_acc.nonempty
      have hu_res : 0 < WDc.residualMatrix ⟨u, hu⟩ y₀ :=
        (ih_Dc ⟨u, hu⟩ y₀).mpr ⟨L', hL'dom,
          ⟨Subtype.val ⁻¹' B₂, by simp [L'], ⟨b₂, hb₂_Dc⟩, hb₂,
            (hasAccess_subdigraph_of_isFinalSet hfin).mpr hub₂⟩,
          ⟨Ch, hCh, y₀, hy₀, WDc.hasAccess_refl y₀⟩⟩
      let X : Matrix D (Dᶜ : Set V) ℝ := Matrix.of fun a b ↦ W.adjMatrix a.1 b.1
      have hdu_pos : 0 < X ⟨d, hd⟩ ⟨u, hu⟩ :=
        (congrArg (0 < ·) ((Matrix.of_apply (fun (a : D) (b : (Dᶜ : Set V)) ↦
          W.adjMatrix a.1 b.1) ⟨d, hd⟩ ⟨u, hu⟩).trans (W.adjMatrix_apply d u))).mpr
          ((W.edge_iff d u).mp hdu)
      have hpos_ent : 0 < W.spectralRadius⁻¹ * (WD.residualMatrix * X * WDc.residualMatrix)
          ⟨d, hd⟩ y₀ :=
        (pos_inv_mul_triple_iff (M₁ := WD.residualMatrix) (X := X) (M₂ := WDc.residualMatrix)
          (inv_pos.mpr hρ) hWD_pos (fun a b ↦ W.adjMatrix_nonneg a.1 b.1)
          (fun a b ↦ WDc.residualMatrix_nonneg hDc_pos a b) ⟨d, hd⟩ y₀).mpr
          ⟨⟨d, hd⟩, ⟨u, hu⟩, hdu_pos, hu_res⟩
      intro hzero
      change WD.residualMatrix * X * WDc.residualMatrix = 0 at hzero
      rw [hzero, Matrix.zero_apply, mul_zero] at hpos_ent
      exact lt_irrefl 0 hpos_ent

end PrivateHelpers

/-! ### 2. Block residual identities for Case 1a, Case 1b (`T*`), and Case 2 -/

section BlockResidualCases

variable {V : Type*}

/-- **§4.2 Case 1a** (`ρ(D) < ρ(W)`): peeling a subset `D` with final complement `Dᶜ` and
strictly smaller spectral radius `ρ(D) < ρ(W)` yields
`W.residualOrder = (W.subdigraph Dᶜ).residualOrder` and block residual matrix
`[[0, ρ⁻¹ H_D(ρ⁻¹) X Θ_{Dᶜ}], [0, Θ_{Dᶜ}]]`. -/
theorem recursive_residual_case_lt [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {D : Set V} [Fintype D] [Fintype (Dᶜ : Set V)]
    (hfin : W.IsFinalSet Dᶜ) (hD_lt : (W.subdigraph D).spectralRadius < W.spectralRadius) :
    let WD := W.subdigraph D
    let WDc := W.subdigraph Dᶜ
    let X : Matrix D (Dᶜ : Set V) ℝ := Matrix.of fun a b ↦ W.adjMatrix a.1 b.1
    WDc.spectralRadius = W.spectralRadius ∧
      W.residualOrder = WDc.residualOrder ∧
      W.residualMatrix.reindex (sumComplEquiv D).symm (sumComplEquiv D).symm =
        Matrix.fromBlocks 0
          (W.spectralRadius⁻¹ • (WD.growthMatrix W.spectralRadius⁻¹ * X * WDc.residualMatrix))
          0 WDc.residualMatrix ∧
      (∀ x y : D, W.residualMatrix x.1 y.1 = 0) ∧
      (∀ (x : (Dᶜ : Set V)) (y : D), W.residualMatrix x.1 y.1 = 0) ∧
      (∀ x y : (Dᶜ : Set V), W.residualMatrix x.1 y.1 = WDc.residualMatrix x y) ∧
      (∀ (x : D) (y : (Dᶜ : Set V)),
        W.residualMatrix x.1 y.1 =
          W.spectralRadius⁻¹ * (WD.growthMatrix W.spectralRadius⁻¹ * X * WDc.residualMatrix) x y)
    := by
  let WD := W.subdigraph D
  let WDc := W.subdigraph Dᶜ
  let X : Matrix D (Dᶜ : Set V) ℝ := Matrix.of fun a b ↦ W.adjMatrix a.1 b.1
  have hmax := spectralRadius_eq_max_of_isFinalSet_compl hfin
  have hDc_ρ : WDc.spectralRadius = W.spectralRadius := by
    rcases le_total WD.spectralRadius WDc.spectralRadius with hle | hle
    · rw [max_eq_right hle] at hmax; exact hmax.symm
    · exfalso; rw [max_eq_left hle] at hmax; linarith
  have hDc_pos : 0 < WDc.spectralRadius := hDc_ρ.symm ▸ hρ
  set h := WDc.residualOrder
  have hh_pos : 0 < h := WDc.residualOrder_pos hDc_pos
  have : (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)).NeBot :=
    nhdsWithin_Ioo_neBot' (inv_pos.mpr hρ)
  let B : Matrix (D ⊕ (Dᶜ : Set V)) (D ⊕ (Dᶜ : Set V)) ℝ :=
    Matrix.fromBlocks 0
      (W.spectralRadius⁻¹ • (WD.growthMatrix W.spectralRadius⁻¹ * X * WDc.residualMatrix))
      0 WDc.residualMatrix
  let Θ : Matrix V V ℝ := B.reindex (sumComplEquiv D) (sumComplEquiv D)
  have hΘ_nn : ∀ x y : V, 0 ≤ Θ x y := fun x y ↦ by
    have hρ_inv : 0 ≤ W.spectralRadius⁻¹ := (inv_pos.mpr hρ).le
    have hD_lt' : W.spectralRadius⁻¹ * WD.spectralRadius < 1 := by
      have h1 := mul_lt_mul_of_pos_left hD_lt (inv_pos.mpr hρ); rwa [inv_mul_cancel₀ hρ.ne'] at h1
    have hB_nn : ∀ i j : D ⊕ (Dᶜ : Set V), 0 ≤ B i j := by
      rintro (i | i) (j | j)
      · simp [B]
      · simp only [B, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
        refine mul_nonneg hρ_inv (Finset.sum_nonneg fun c _ ↦ mul_nonneg
          (Finset.sum_nonneg fun d _ ↦ mul_nonneg
            (WD.growthMatrix_nonneg hρ_inv hD_lt' i d) (W.adjMatrix_nonneg d.1 c.1))
          (WDc.residualMatrix_nonneg hDc_pos c j))
      · simp [B]
      · exact WDc.residualMatrix_nonneg hDc_pos i j
    simpa [Θ, Matrix.reindex_apply, Matrix.submatrix_apply] using
      hB_nn ((sumComplEquiv D).symm x) ((sumComplEquiv D).symm y)
  have hΘ_ne : Θ ≠ 0 := by
    intro h0; apply WDc.residualMatrix_ne_zero hDc_pos; ext i j
    have h1 := congrFun₂ h0 ((sumComplEquiv D) (Sum.inr i)) ((sumComplEquiv D) (Sum.inr j))
    simp only [Θ, B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₂₂] at h1
    exact h1
  have hD_lim_zero : Tendsto (fun s : ℝ ↦ (1 - W.spectralRadius * s) ^ h • WD.growthMatrix s)
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 0) :=
    tendsto_pow_sub_smul_growthMatrix_eq_zero_of_lt_sr hρ hD_lt hh_pos
  have hD_lim_H : Tendsto WD.growthMatrix
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹))
      (𝓝 (WD.growthMatrix W.spectralRadius⁻¹)) :=
    tendsto_growthMatrix_of_spectralRadius_lt hρ hD_lt
  have hDc_lim : Tendsto (fun s : ℝ ↦ (1 - W.spectralRadius * s) ^ h • WDc.growthMatrix s)
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 WDc.residualMatrix) := by
    have h0 := WDc.tendsto_residualMatrix hDc_pos
    rwa [show WDc.spectralRadius = W.spectralRadius from hDc_ρ] at h0
  have htop_lim : Tendsto (fun s : ℝ ↦
      s • (WD.growthMatrix s * X * ((1 - W.spectralRadius * s) ^ h • WDc.growthMatrix s)))
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹))
      (𝓝 (W.spectralRadius⁻¹ • (WD.growthMatrix W.spectralRadius⁻¹ * X * WDc.residualMatrix))) :=
    (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).smul
      (tendsto_matrix_mul (tendsto_matrix_mul hD_lim_H tendsto_const_nhds) hDc_lim)
  have hlim : Tendsto (fun s : ℝ ↦ (1 - (W.spectralRadius⁻¹)⁻¹ * s) ^ h • W.growthMatrix s)
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 Θ) := by
    refine tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦ ?_
    simp only [inv_inv, Matrix.smul_apply, smul_eq_mul]
    rw [show x = (sumComplEquiv D) ((sumComplEquiv D).symm x) by simp,
      show y = (sumComplEquiv D) ((sumComplEquiv D).symm y) by simp]
    cases hsx : (sumComplEquiv D).symm x with
    | inl a =>
      cases hsy : (sumComplEquiv D).symm y with
      | inl b =>
        simp only [Θ, B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, sumComplEquiv_apply_inl]
        refine (tendsto_matrix_elem_zero hD_lim_zero a b).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hg := (growthMatrix_of_isFinalSet_compl hfin hs.1.le
          (mul_lt_one_of_mem_Ioo_inv hρ hs)).1 a b
        rw [Matrix.smul_apply, smul_eq_mul, hg]
      | inr b =>
        simp only [Θ, B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        simp only [Matrix.fromBlocks_apply₁₂, sumComplEquiv_apply_inl, sumComplEquiv_apply_inr]
        refine (tendsto_matrix_elem htop_lim a b).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hg := (growthMatrix_of_isFinalSet_compl hfin hs.1.le
          (mul_lt_one_of_mem_Ioo_inv hρ hs)).2.2.2 a b
        rw [hg]
        simpa only [Matrix.smul_apply, smul_eq_mul, one_smul, one_mul] using
          (smul_mul_adj_mul_smul_apply 1 ((1 - W.spectralRadius * s) ^ h) s
            (WD.growthMatrix s) X (WDc.growthMatrix s) a b).symm
    | inr a =>
      cases hsy : (sumComplEquiv D).symm y with
      | inl b =>
        simp only [Θ, B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, sumComplEquiv_apply_inr,
          sumComplEquiv_apply_inl]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [(growthMatrix_of_isFinalSet_compl hfin hs.1.le
          (mul_lt_one_of_mem_Ioo_inv hρ hs)).2.1 a b, mul_zero]
      | inr b =>
        simp only [Θ, B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        simp only [Matrix.fromBlocks_apply₂₂, sumComplEquiv_apply_inr]
        refine (tendsto_matrix_elem hDc_lim a b).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hg := (growthMatrix_of_isFinalSet_compl hfin hs.1.le
          (mul_lt_one_of_mem_Ioo_inv hρ hs)).2.2.1 a b
        rw [Matrix.smul_apply, smul_eq_mul, hg]
  obtain ⟨hord, hmat⟩ := eq_of_isResidualTriple hρ
    ((W.isResidualTriple_def _ _ _).mpr ⟨inv_pos.mpr hρ, hh_pos, hΘ_nn, hΘ_ne, hlim⟩)
  have hre : W.residualMatrix.reindex (sumComplEquiv D).symm (sumComplEquiv D).symm = B := by
    rw [hmat]; ext i j; simp only [Θ, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.symm_apply_apply]
  refine ⟨hDc_ρ, hord, hre, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply, B] using congrFun₂ hre (.inl x) (.inl y)
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply, B] using congrFun₂ hre (.inr x) (.inl y)
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply, B, WDc] using
      congrFun₂ hre (.inr x) (.inr y)
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply, B, WD, WDc, X] using
      congrFun₂ hre (.inl x) (.inr y)

private theorem isResidualTriple_case_eq [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {D : Set V} [Fintype D] [Fintype (Dᶜ : Set V)]
    [Fintype (W.reachableFromInCompl D)]
    (hD : W.IsAccessClass D) (hfin : W.IsFinalSet Dᶜ)
    (hD_ρ : (W.subdigraph D).spectralRadius = W.spectralRadius)
    (hDc_ρ : (W.subdigraph Dᶜ).spectralRadius = W.spectralRadius)
    (hord2 : 2 ≤ (W.subdigraph Dᶜ).residualOrder)
    (hWT : ((W.subdigraph Dᶜ).subdigraph (W.reachableFromInCompl D)).spectralRadius <
        W.spectralRadius ∨
      (((W.subdigraph Dᶜ).subdigraph (W.reachableFromInCompl D)).spectralRadius =
          W.spectralRadius ∧
        ((W.subdigraph Dᶜ).subdigraph (W.reachableFromInCompl D)).residualOrder ≤
          (W.subdigraph Dᶜ).residualOrder - 1)) :
    let WD := W.subdigraph D
    let WDc := W.subdigraph Dᶜ
    let Tstar := W.reachableFromInCompl D
    let WT := WDc.subdigraph Tstar
    let A : Matrix D Tstar ℝ := Matrix.of fun d u ↦ W.adjMatrix d.1 u.1.1
    let e3 : (D ⊕ ((Tstarᶜ : Set (Dᶜ : Set V)) ⊕ Tstar)) ≃ V :=
      (Equiv.sumCongr (Equiv.refl D) (complSumEquiv Tstar)).trans (sumComplEquiv D)
    W.residualOrder = WDc.residualOrder ∧
      (∀ x y : D, W.residualMatrix x.1 y.1 = 0) ∧
      (∀ (x : (Dᶜ : Set V)) (y : D), W.residualMatrix x.1 y.1 = 0) ∧
      (∀ x y : (Dᶜ : Set V), W.residualMatrix x.1 y.1 = WDc.residualMatrix x y) ∧
      (∀ (x : D) (y : (Dᶜ : Set V)), y ∉ Tstar → W.residualMatrix x.1 y.1 = 0) ∧
      ((WT.spectralRadius < W.spectralRadius ∨ WT.residualOrder < WDc.residualOrder - 1) →
        W.residualMatrix.reindex e3.symm e3.symm =
          Matrix.fromBlocks 0
            (Matrix.fromCols (0 : Matrix D (Tstarᶜ : Set (Dᶜ : Set V)) ℝ) (0 : Matrix D Tstar ℝ))
            0 (WDc.residualMatrix.reindex (complSumEquiv Tstar).symm (complSumEquiv Tstar).symm) ∧
        ∀ (x : D) (u : Tstar), W.residualMatrix x.1 u.1.1 = 0) ∧
      ((WT.spectralRadius = W.spectralRadius ∧ WT.residualOrder = WDc.residualOrder - 1) →
        W.residualMatrix.reindex e3.symm e3.symm =
          Matrix.fromBlocks 0
            (Matrix.fromCols (0 : Matrix D (Tstarᶜ : Set (Dᶜ : Set V)) ℝ)
              (W.spectralRadius⁻¹ • (WD.residualMatrix * A * WT.residualMatrix)))
            0 (WDc.residualMatrix.reindex (complSumEquiv Tstar).symm (complSumEquiv Tstar).symm) ∧
        ∀ (x : D) (u : Tstar),
          W.residualMatrix x.1 u.1.1 =
            W.spectralRadius⁻¹ * (WD.residualMatrix * A * WT.residualMatrix) x u) := by
  let WD := W.subdigraph D
  let WDc := W.subdigraph Dᶜ
  let Tstar := W.reachableFromInCompl D
  let Tbar : Set (Dᶜ : Set V) := Tstarᶜ
  let WT := WDc.subdigraph Tstar
  let A : Matrix D Tstar ℝ := Matrix.of fun d u ↦ W.adjMatrix d.1 u.1.1
  let e3 : (D ⊕ (Tbar ⊕ Tstar)) ≃ V :=
    (Equiv.sumCongr (Equiv.refl D) (complSumEquiv Tstar)).trans (sumComplEquiv D)
  have hDc_pos : 0 < WDc.spectralRadius := hDc_ρ.symm ▸ hρ
  set h := WDc.residualOrder
  have _ : Decidable (WT.spectralRadius = W.spectralRadius ∧ WT.residualOrder = h - 1) :=
    Classical.propDecidable _
  have hh_pos : 0 < h := lt_of_lt_of_le (by omega) hord2
  have : (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)).NeBot :=
    nhdsWithin_Ioo_neBot' (inv_pos.mpr hρ)
  obtain ⟨_, _, hWD_lim⟩ := subdigraph_accessClass_residual_props hρ hD hD_ρ
  have hDc_lim : Tendsto (fun s : ℝ ↦ (1 - W.spectralRadius * s) ^ h • WDc.growthMatrix s)
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 WDc.residualMatrix) := by
    have h0 := WDc.tendsto_residualMatrix hDc_pos
    rwa [show WDc.spectralRadius = W.spectralRadius from hDc_ρ] at h0
  let Y : Matrix D Tstar ℝ :=
    if hcond : WT.spectralRadius = W.spectralRadius ∧ WT.residualOrder = h - 1 then
      W.spectralRadius⁻¹ • (WD.residualMatrix * A * WT.residualMatrix)
    else 0
  have hY_nn : ∀ (x : D) (u : Tstar), 0 ≤ Y x u := fun x u ↦ by
    dsimp only [Y]
    split_ifs with hcond
    · have hWT_pos : 0 < WT.spectralRadius := hcond.1.symm ▸ hρ
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      refine mul_nonneg (inv_pos.mpr hρ).le (Finset.sum_nonneg fun v _ ↦ mul_nonneg
        (Finset.sum_nonneg fun d _ ↦ mul_nonneg
          (WD.residualMatrix_nonneg (hD_ρ.symm ▸ hρ) x d) (W.adjMatrix_nonneg d.1 v.1.1))
        (WT.residualMatrix_nonneg hWT_pos v u))
    · simp
  have hY_lim : Tendsto (fun s : ℝ ↦
      s • (((1 - W.spectralRadius * s) ^ 1 • WD.growthMatrix s) * A *
        ((1 - W.spectralRadius * s) ^ (h - 1) • WT.growthMatrix s)))
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 Y) := by
    have hWT_tail : Tendsto (fun s : ℝ ↦ (1 - W.spectralRadius * s) ^ (h - 1) • WT.growthMatrix s)
        (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹))
        (𝓝 (if WT.spectralRadius = W.spectralRadius ∧ WT.residualOrder = h - 1 then
          WT.residualMatrix else 0)) := by
      rcases hWT with hWT_lt | ⟨hWT_ρ, hWT_ord⟩
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc.1 (ne_of_lt hWT_lt)]
        exact tendsto_pow_sub_smul_growthMatrix_eq_zero_of_lt_sr hρ hWT_lt (by omega)
      · rcases lt_or_eq_of_le hWT_ord with hlt | heq
        · rw [ite_eq_right_iff.mpr fun hc ↦ by dsimp only [WT, WDc, Tstar] at hc; omega]
          have h0 := tendsto_pow_sub_smul_growthMatrix_eq_zero_of_order_lt (hWT_ρ.symm ▸ hρ) hlt
          rwa [show WT.spectralRadius = W.spectralRadius from hWT_ρ] at h0
        · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hWT_ρ, heq⟩ hnot]
          have h0 := WT.tendsto_residualMatrix (hWT_ρ.symm ▸ hρ)
          rwa [show WT.spectralRadius = W.spectralRadius from hWT_ρ,
            show WT.residualOrder = h - 1 from heq] at h0
    have hlim' := (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).smul
      (tendsto_matrix_mul (tendsto_matrix_mul hWD_lim (tendsto_const_nhds (x := A))) hWT_tail)
    dsimp only [Y]; split_ifs with hcond <;> simpa [hcond] using hlim'
  let B : Matrix (D ⊕ (Tbar ⊕ Tstar)) (D ⊕ (Tbar ⊕ Tstar)) ℝ :=
    Matrix.fromBlocks 0 (Matrix.fromCols (0 : Matrix D Tbar ℝ) Y) 0
      (WDc.residualMatrix.reindex (complSumEquiv Tstar).symm (complSumEquiv Tstar).symm)
  let Θ : Matrix V V ℝ := B.reindex e3 e3
  have hΘ_nn : ∀ x y : V, 0 ≤ Θ x y := fun x y ↦ by
    have hB_nn : ∀ i j : D ⊕ (Tbar ⊕ Tstar), 0 ≤ B i j := by
      rintro (i | i) (j | (j | j)) <;> try (simp [B]; done)
      · simpa [B] using hY_nn i j
      · simp only [B, Matrix.fromBlocks_apply₂₂, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_symm]; exact WDc.residualMatrix_nonneg hDc_pos _ _
      · simp only [B, Matrix.fromBlocks_apply₂₂, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_symm]; exact WDc.residualMatrix_nonneg hDc_pos _ _
    simpa [Θ, Matrix.reindex_apply, Matrix.submatrix_apply] using hB_nn (e3.symm x) (e3.symm y)
  have hΘ_ne : Θ ≠ 0 := by
    intro h0; apply WDc.residualMatrix_ne_zero hDc_pos; ext i j
    have h1 := congrFun₂ h0 (e3 (Sum.inr ((complSumEquiv Tstar).symm i)))
      (e3 (Sum.inr ((complSumEquiv Tstar).symm j)))
    simp only [Θ, B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₂₂, Equiv.symm_symm, Equiv.apply_symm_apply] at h1
    exact h1
  have hWD_zero : Tendsto (fun s : ℝ ↦ (1 - W.spectralRadius * s) ^ h • WD.growthMatrix s)
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 0) := by
    rw [show h = (h - 1) + 1 by omega]; exact tendsto_pow_add_smul_zero hρ.ne' (by omega) hWD_lim
  have hlim : Tendsto (fun s : ℝ ↦ (1 - (W.spectralRadius⁻¹)⁻¹ * s) ^ h • W.growthMatrix s)
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 Θ) := by
    refine tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦ ?_
    simp only [inv_inv, Matrix.smul_apply, smul_eq_mul]
    rw [show x = e3 (e3.symm x) by simp, show y = e3 (e3.symm y) by simp]
    cases hsx : e3.symm x with
    | inl a =>
      cases hsy : e3.symm y with
      | inl b =>
        simp only [Θ, B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, e3, Equiv.trans_apply,
          Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, sumComplEquiv_apply_inl]
        refine (tendsto_matrix_elem_zero hWD_zero a b).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hg := (growthMatrix_of_isFinalSet_compl hfin hs.1.le
          (mul_lt_one_of_mem_Ioo_inv hρ hs)).1 a b
        rw [Matrix.smul_apply, smul_eq_mul, hg]
      | inr b =>
        cases b with
        | inl w =>
          simp only [Θ, B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
          simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromCols_apply_inl, Matrix.zero_apply,
            e3, Tbar, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
            Equiv.refl_apply, sumComplEquiv_apply_inl, sumComplEquiv_apply_inr,
            complSumEquiv_apply_inl]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s hs
          rw [growthMatrix_entry_eq_zero_of_not_mem_reachableFromInCompl hfin hs.1.le
            (mul_lt_one_of_mem_Ioo_inv hρ hs) (x := a) (y := w.1)
            (w.2 : w.1 ∉ W.reachableFromInCompl D), mul_zero]
        | inr u =>
          simp only [Θ, B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
          simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromCols_apply_inr, e3, Tbar,
            Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
            sumComplEquiv_apply_inl, sumComplEquiv_apply_inr, complSumEquiv_apply_inr]
          refine (tendsto_matrix_elem hY_lim a u).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hg := growthMatrix_entry_eq_reachableFromInCompl hfin hs.1.le
            (mul_lt_one_of_mem_Ioo_inv hρ hs) a u
          have hpow : (1 - W.spectralRadius * s) ^ h =
              (1 - W.spectralRadius * s) ^ 1 * (1 - W.spectralRadius * s) ^ (h - 1) := by
            rw [← pow_add, show 1 + (h - 1) = h by omega]
          rw [hg, hpow]
          simpa only [Matrix.smul_apply, smul_eq_mul] using
            (smul_mul_adj_mul_smul_apply ((1 - W.spectralRadius * s) ^ 1)
              ((1 - W.spectralRadius * s) ^ (h - 1)) s
              (WD.growthMatrix s) A (WT.growthMatrix s) a u).symm
    | inr a =>
      cases hsy : e3.symm y with
      | inl b =>
        simp only [Θ, B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, e3, Equiv.trans_apply,
          Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
          sumComplEquiv_apply_inl, sumComplEquiv_apply_inr]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [(growthMatrix_of_isFinalSet_compl hfin hs.1.le
          (mul_lt_one_of_mem_Ioo_inv hρ hs)).2.1 (complSumEquiv Tstar a) b, mul_zero]
      | inr b =>
        simp only [Θ, B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.fromBlocks_apply₂₂, Equiv.symm_symm]
        rw [show e3 (.inr a) = (complSumEquiv Tstar a).1 by simp [e3],
          show e3 (.inr b) = (complSumEquiv Tstar b).1 by simp [e3]]
        refine (tendsto_matrix_elem hDc_lim (complSumEquiv Tstar a)
          (complSumEquiv Tstar b)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hg := (growthMatrix_of_isFinalSet_compl hfin hs.1.le
          (mul_lt_one_of_mem_Ioo_inv hρ hs)).2.2.1 (complSumEquiv Tstar a)
          (complSumEquiv Tstar b)
        rw [Matrix.smul_apply, smul_eq_mul, hg]
  obtain ⟨hord, hmat⟩ := eq_of_isResidualTriple hρ
    ((W.isResidualTriple_def _ _ _).mpr ⟨inv_pos.mpr hρ, hh_pos, hΘ_nn, hΘ_ne, hlim⟩)
  have hre : W.residualMatrix.reindex e3.symm e3.symm = B := by
    rw [hmat]; ext i j; simp only [Θ, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.symm_apply_apply]
  refine ⟨hord, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y hy ↦ ?_,
    fun hzero ↦ ?_, fun hnz ↦ ?_⟩
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply, B, e3] using
      congrFun₂ hre (.inl x) (.inl y)
  · have h1 := congrFun₂ hre (.inr ((complSumEquiv Tstar).symm x)) (.inl y)
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, B, e3] using h1
  · have h1 := congrFun₂ hre (.inr ((complSumEquiv Tstar).symm x))
      (.inr ((complSumEquiv Tstar).symm y))
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, B, e3, WDc] using h1
  · have h1 := congrFun₂ hre (.inl x) (.inr (.inl ⟨y, hy⟩))
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, B, e3, Tbar] using h1
  · have hY0 : Y = 0 := by
      dsimp only [Y]; split_ifs with hc
      · exfalso; rcases hzero with hlt | hlt
        · exact ne_of_lt hlt hc.1
        · have h_eq : WT.residualOrder = WDc.residualOrder - 1 := hc.2
          change WT.residualOrder < WDc.residualOrder - 1 at hlt; omega
      · rfl
    refine ⟨by simpa [B, hY0, e3, Tbar, Tstar, WDc] using hre, fun x u ↦ ?_⟩
    have h1 := congrFun₂ hre (.inl x) (.inr (.inr u))
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, B, e3, hY0, Tbar, Tstar] using h1
  · have hY1 : Y = W.spectralRadius⁻¹ • (WD.residualMatrix * A * WT.residualMatrix) := by
      dsimp only [Y]; split_ifs with hc
      · rfl
      · exfalso; exact hc hnz
    refine ⟨by simpa [B, hY1, e3, Tbar, Tstar, WD, WDc, WT, A] using hre, fun x u ↦ ?_⟩
    have h1 := congrFun₂ hre (.inl x) (.inr (.inr u))
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, B, e3, hY1, Tbar, Tstar, WD, WT, A]
      using h1

private theorem isResidualTriple_case_succ [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {D : Set V} [Fintype D] [Fintype (Dᶜ : Set V)]
    (hD : W.IsAccessClass D) (hfin : W.IsFinalSet Dᶜ)
    (hD_ρ : (W.subdigraph D).spectralRadius = W.spectralRadius)
    (hDc_ρ : (W.subdigraph Dᶜ).spectralRadius = W.spectralRadius)
    (hne_prod : (W.subdigraph D).residualMatrix *
      (Matrix.of fun (a : D) (b : (Dᶜ : Set V)) ↦ W.adjMatrix a.1 b.1) *
      (W.subdigraph Dᶜ).residualMatrix ≠ 0) :
    let WD := W.subdigraph D
    let WDc := W.subdigraph Dᶜ
    let X : Matrix D (Dᶜ : Set V) ℝ := Matrix.of fun a b ↦ W.adjMatrix a.1 b.1
    W.residualOrder = WDc.residualOrder + 1 ∧
      W.residualMatrix.reindex (sumComplEquiv D).symm (sumComplEquiv D).symm =
        Matrix.fromBlocks 0
          (W.spectralRadius⁻¹ • (WD.residualMatrix * X * WDc.residualMatrix)) 0 0 ∧
      (∀ x y : D, W.residualMatrix x.1 y.1 = 0) ∧
      (∀ (x : (Dᶜ : Set V)) (y : D), W.residualMatrix x.1 y.1 = 0) ∧
      (∀ x y : (Dᶜ : Set V), W.residualMatrix x.1 y.1 = 0) ∧
      (∀ (x : D) (y : (Dᶜ : Set V)),
        W.residualMatrix x.1 y.1 =
          W.spectralRadius⁻¹ * (WD.residualMatrix * X * WDc.residualMatrix) x y) := by
  let WD := W.subdigraph D
  let WDc := W.subdigraph Dᶜ
  let X : Matrix D (Dᶜ : Set V) ℝ := Matrix.of fun a b ↦ W.adjMatrix a.1 b.1
  have hDc_pos : 0 < WDc.spectralRadius := hDc_ρ.symm ▸ hρ
  set h' := WDc.residualOrder
  have hh'_pos : 0 < h' := WDc.residualOrder_pos hDc_pos
  have : (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)).NeBot :=
    nhdsWithin_Ioo_neBot' (inv_pos.mpr hρ)
  obtain ⟨_, _, hWD_lim⟩ := subdigraph_accessClass_residual_props hρ hD hD_ρ
  have hDc_lim : Tendsto (fun s : ℝ ↦ (1 - W.spectralRadius * s) ^ h' • WDc.growthMatrix s)
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 WDc.residualMatrix) := by
    have h0 := WDc.tendsto_residualMatrix hDc_pos
    rwa [show WDc.spectralRadius = W.spectralRadius from hDc_ρ] at h0
  let B : Matrix (D ⊕ (Dᶜ : Set V)) (D ⊕ (Dᶜ : Set V)) ℝ :=
    Matrix.fromBlocks 0 (W.spectralRadius⁻¹ • (WD.residualMatrix * X * WDc.residualMatrix)) 0 0
  let Θ : Matrix V V ℝ := B.reindex (sumComplEquiv D) (sumComplEquiv D)
  have hΘ_nn : ∀ x y : V, 0 ≤ Θ x y := fun x y ↦ by
    have hB_nn : ∀ i j : D ⊕ (Dᶜ : Set V), 0 ≤ B i j := by
      rintro (i | i) (j | j) <;> try (simp [B]; done)
      simp only [B, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      refine mul_nonneg (inv_pos.mpr hρ).le (Finset.sum_nonneg fun c _ ↦ mul_nonneg
        (Finset.sum_nonneg fun d _ ↦ mul_nonneg
          (WD.residualMatrix_nonneg (hD_ρ.symm ▸ hρ) i d) (W.adjMatrix_nonneg d.1 c.1))
        (WDc.residualMatrix_nonneg hDc_pos c j))
    simpa [Θ, Matrix.reindex_apply, Matrix.submatrix_apply] using
      hB_nn ((sumComplEquiv D).symm x) ((sumComplEquiv D).symm y)
  have hΘ_ne : Θ ≠ 0 := by
    intro h0; apply hne_prod; ext i j
    have h1 := congrFun₂ h0 ((sumComplEquiv D) (Sum.inl i)) ((sumComplEquiv D) (Sum.inr j))
    simp only [Θ, B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hρ.ne')
  have hWD_zero : Tendsto (fun s : ℝ ↦ (1 - W.spectralRadius * s) ^ (h' + 1) • WD.growthMatrix s)
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 0) :=
    tendsto_pow_add_smul_zero hρ.ne' hh'_pos.ne' hWD_lim
  have hDc_zero : Tendsto (fun s : ℝ ↦ (1 - W.spectralRadius * s) ^ (h' + 1) • WDc.growthMatrix s)
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 0) := by
    rw [add_comm h' 1]; exact tendsto_pow_add_smul_zero hρ.ne' Nat.one_ne_zero hDc_lim
  have htop_lim : Tendsto (fun s : ℝ ↦
      s • (((1 - W.spectralRadius * s) ^ 1 • WD.growthMatrix s) * X *
        ((1 - W.spectralRadius * s) ^ h' • WDc.growthMatrix s)))
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹))
      (𝓝 (W.spectralRadius⁻¹ • (WD.residualMatrix * X * WDc.residualMatrix))) :=
    (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).smul
      (tendsto_matrix_mul (tendsto_matrix_mul hWD_lim (tendsto_const_nhds (x := X))) hDc_lim)
  have hlim : Tendsto (fun s : ℝ ↦
      (1 - (W.spectralRadius⁻¹)⁻¹ * s) ^ (h' + 1) • W.growthMatrix s)
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 Θ) := by
    refine tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦ ?_
    simp only [inv_inv, Matrix.smul_apply, smul_eq_mul]
    rw [show x = (sumComplEquiv D) ((sumComplEquiv D).symm x) by simp,
      show y = (sumComplEquiv D) ((sumComplEquiv D).symm y) by simp]
    cases hsx : (sumComplEquiv D).symm x with
    | inl a =>
      cases hsy : (sumComplEquiv D).symm y with
      | inl b =>
        simp only [Θ, B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, sumComplEquiv_apply_inl]
        refine (tendsto_matrix_elem_zero hWD_zero a b).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hg := (growthMatrix_of_isFinalSet_compl hfin hs.1.le
          (mul_lt_one_of_mem_Ioo_inv hρ hs)).1 a b
        rw [Matrix.smul_apply, smul_eq_mul, hg]
      | inr b =>
        simp only [Θ, B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        simp only [Matrix.fromBlocks_apply₁₂, sumComplEquiv_apply_inl, sumComplEquiv_apply_inr]
        refine (tendsto_matrix_elem htop_lim a b).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hg := (growthMatrix_of_isFinalSet_compl hfin hs.1.le
          (mul_lt_one_of_mem_Ioo_inv hρ hs)).2.2.2 a b
        rw [hg, add_comm h' 1, pow_add]
        simpa only [Matrix.smul_apply, smul_eq_mul] using
          (smul_mul_adj_mul_smul_apply ((1 - W.spectralRadius * s) ^ 1)
            ((1 - W.spectralRadius * s) ^ h') s
            (WD.growthMatrix s) X (WDc.growthMatrix s) a b).symm
    | inr a =>
      cases hsy : (sumComplEquiv D).symm y with
      | inl b =>
        simp only [Θ, B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, sumComplEquiv_apply_inr,
          sumComplEquiv_apply_inl]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [(growthMatrix_of_isFinalSet_compl hfin hs.1.le
          (mul_lt_one_of_mem_Ioo_inv hρ hs)).2.1 a b, mul_zero]
      | inr b =>
        simp only [Θ, B, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, sumComplEquiv_apply_inr]
        refine (tendsto_matrix_elem_zero hDc_zero a b).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hg := (growthMatrix_of_isFinalSet_compl hfin hs.1.le
          (mul_lt_one_of_mem_Ioo_inv hρ hs)).2.2.1 a b
        rw [Matrix.smul_apply, smul_eq_mul, hg]
  obtain ⟨hord, hmat⟩ := eq_of_isResidualTriple hρ
    ((W.isResidualTriple_def _ _ _).mpr ⟨inv_pos.mpr hρ, Nat.succ_pos h', hΘ_nn, hΘ_ne, hlim⟩)
  have hre : W.residualMatrix.reindex (sumComplEquiv D).symm (sumComplEquiv D).symm = B := by
    rw [hmat]; ext i j; simp only [Θ, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.symm_apply_apply]
  refine ⟨hord, hre, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply, B] using congrFun₂ hre (.inl x) (.inl y)
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply, B] using congrFun₂ hre (.inr x) (.inl y)
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply, B] using congrFun₂ hre (.inr x) (.inr y)
  · simpa [Matrix.reindex_apply, Matrix.submatrix_apply, B, WD, WDc, X] using
      congrFun₂ hre (.inl x) (.inr y)

end BlockResidualCases

/-! ### 3. Theorem 4.4 (`thr:1`) -/

section Theorem4_4

variable {V : Type*}

universe u

private theorem theorem_4_4_induct :
    ∀ (n : ℕ) {V : Type u} [Fintype V] [DecidableEq V] (W : WeightedDigraph V),
      Fintype.card V = n → 0 < W.spectralRadius →
      W.residualOrder = W.height ∧
        ∀ x y : V, 0 < W.residualMatrix x y ↔
          ∃ L : List (Set V), W.IsDominantChain L ∧
            (∃ B₁ ∈ L.head?, ∃ a ∈ B₁, W.HasAccess x a) ∧
            (∃ Bh ∈ L.getLast?, ∃ b ∈ Bh, W.HasAccess b y) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ W hcard hρ
    by_cases hh1 : W.height = 1
    · obtain ⟨_, hord, _, hpos⟩ := residualMatrix_of_height_eq_one hρ hh1
      refine ⟨hord.trans hh1.symm, fun x y ↦ ?_⟩
      rw [hpos x y, ← exists_dominantChain_iff_of_height_eq_one hh1 x y]
    · have hh_ge2 : 2 ≤ W.height := by have h1 := (height_pos_of_spectralRadius_pos hρ).1; omega
      have : Nonempty V := (adjMatrix_ne_zero_of_pos_spectralRadius hρ).1
      obtain ⟨D, hD, hfin⟩ := exists_minimal_accessClass W
      obtain ⟨d₀, hd₀⟩ := hD.nonempty
      let _ : Fintype D := Fintype.ofFinite _
      let _ : Fintype (Dᶜ : Set V) := Fintype.ofFinite _
      let _ : Fintype (W.reachableFromInCompl D) := Fintype.ofFinite _
      have hcard_Dc : Fintype.card (Dᶜ : Set V) < n := by
        have hD_pos : 0 < Fintype.card D := Fintype.card_pos_iff.mpr ⟨⟨d₀, hd₀⟩⟩
        have hcard_sum : Fintype.card D + Fintype.card (Dᶜ : Set V) = n := by
          rw [← hcard, ← Fintype.card_sum]
          exact Fintype.card_congr (sumComplEquiv D)
        omega
      let WD := W.subdigraph D
      let WDc := W.subdigraph Dᶜ
      have hDc_ρ : WDc.spectralRadius = W.spectralRadius :=
        minimal_accessClass_compl_spectralRadius_eq hρ hh_ge2 hD hfin
      have hDc_pos : 0 < WDc.spectralRadius := hDc_ρ.symm ▸ hρ
      obtain ⟨ih_Dc_ord, ih_Dc_pos⟩ := ih (Fintype.card (Dᶜ : Set V)) hcard_Dc WDc rfl hDc_pos
      have h_height_bounds := height_le_succ_subdigraph_compl hD hfin hDc_ρ
      have hy_in_D : ∀ x y : V, y ∈ D → ((0 : ℝ) < 0 ↔
          ∃ L : List (Set V), W.IsDominantChain L ∧
            (∃ B₁ ∈ L.head?, ∃ a ∈ B₁, W.HasAccess x a) ∧
            (∃ Bh ∈ L.getLast?, ∃ b ∈ Bh, W.HasAccess b y)) := fun x y hyD ↦
        ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun ⟨_, hLdom, _, ⟨_, hBh, _, hb, hby⟩⟩ ↦
          False.elim (not_exists_dominantChain_last_access_of_isFinalSet_compl
            hh_ge2 hD hfin hyD hLdom hBh hb hby)⟩
      rcases lt_or_eq_of_le (W.spectralRadius_subdigraph_le D) with hD_lt | hD_ρ
      · -- Case 1a: ρ(D) < ρ(W)
        have hD_not_basic : ¬ W.IsBasicClass D := fun hDb ↦
          ne_of_lt hD_lt ((W.isBasicClass_iff_of_fintype D).mp hDb).2
        have h_height_eq : W.height = WDc.height := by
          refine le_antisymm ?_ h_height_bounds.1
          obtain ⟨_, L, hLdom⟩ := height_pos_of_spectralRadius_pos hρ
          obtain ⟨hL, hlen⟩ := (W.isDominantChain_def L).mp hLdom
          cases L with
          | nil => exact absurd rfl ((W.isBasicChain_def []).mp hL).1
          | cons B₁ t =>
            have hB₁_basic := ((W.isBasicChain_def _).mp hL).2.1 B₁ (by simp)
            have hB₁_acc := ((W.isBasicClass_def B₁).mp hB₁_basic).1
            have hB₁_sub : B₁ ⊆ Dᶜ := fun z hz hzD ↦
              hD_not_basic ((hB₁_acc.eq_of_mem_of_mem hD hz hzD) ▸ hB₁_basic)
            have hpre := isBasicChain_preimage_of_isFinalSet hfin hDc_ρ hL
              (basicChain_subset_of_isFinalSet_of_head hfin hL rfl hB₁_sub)
            have hle := hpre.length_le_height
            simp only [List.length_map, hlen] at hle
            exact hle
        obtain ⟨_, hord_lt, _, hDD, hDcD, hDcDc, hDDc⟩ :=
          recursive_residual_case_lt hρ hfin hD_lt
        refine ⟨hord_lt.trans (ih_Dc_ord.trans h_height_eq.symm), fun x y ↦ ?_⟩
        by_cases hxD : x ∈ D
        · by_cases hyD : y ∈ D
          · rw [hDD ⟨x, hxD⟩ ⟨y, hyD⟩]; exact hy_in_D x y hyD
          · rw [hDDc ⟨x, hxD⟩ ⟨y, hyD⟩]
            have hρ_inv : 0 < W.spectralRadius⁻¹ := inv_pos.mpr hρ
            have hD_lt' : W.spectralRadius⁻¹ * WD.spectralRadius < 1 := by
              have h1 := mul_lt_mul_of_pos_left hD_lt hρ_inv; rwa [inv_mul_cancel₀ hρ.ne'] at h1
            have hWD_pos : ∀ a b : D, 0 < WD.growthMatrix W.spectralRadius⁻¹ a b :=
              growthMatrix_pos_of_isStronglyConnected
                (isStronglyConnected_subdigraph_of_isAccessClass hD) hρ_inv hD_lt'
            rw [pos_inv_mul_triple_iff
              (M₁ := (W.subdigraph D).growthMatrix W.spectralRadius⁻¹)
              (X := Matrix.of fun (a : D) (b : (Dᶜ : Set V)) ↦ W.adjMatrix a.1 b.1)
              (M₂ := (W.subdigraph Dᶜ).residualMatrix)
              hρ_inv hWD_pos (fun a b ↦ W.adjMatrix_nonneg a.1 b.1)
              (fun a b ↦ WDc.residualMatrix_nonneg hDc_pos a b)]
            constructor
            · rintro ⟨d, u, hdu_adj, hu_res⟩
              have hdu : W.Edge d.1 u.1 :=
                (W.edge_iff d.1 u.1).mpr (by simpa [adjMatrix_apply] using hdu_adj)
              obtain ⟨L', hL'dom, ⟨C₁, hC₁, a, ha, hua⟩, ⟨Ch, hCh, b, hb, hby⟩⟩ :=
                (ih_Dc_pos u ⟨y, hyD⟩).mp hu_res
              obtain ⟨hL', hL'len⟩ := (WDc.isDominantChain_def L').mp hL'dom
              let L := L'.map (Subtype.val '' ·)
              have hxd : W.HasAccess x d.1 :=
                ((W.communicates_def x d.1).mp ((W.mem_accessClass_iff x d.1).mp
                  (hD.eq_accessClass hxD ▸ d.2))).1
              exact ⟨L, (W.isDominantChain_def L).mpr
                ⟨isBasicChain_subdigraph_map_of_isFinalSet hfin hDc_ρ hL',
                  by simp [L, hL'len, h_height_eq]⟩,
                ⟨Subtype.val '' C₁,
                  (by dsimp only [L]; rw [List.head?_map]; exact Option.mem_map_of_mem _ hC₁),
                  a.1, ⟨a, ha, rfl⟩, (hxd.trans (W.hasAccess_of_edge hdu)).trans
                    ((hasAccess_subdigraph_of_isFinalSet hfin).mp hua)⟩,
                ⟨Subtype.val '' Ch,
                  (by dsimp only [L]; rw [List.getLast?_map]; exact Option.mem_map_of_mem _ hCh),
                  b.1, ⟨b, hb, rfl⟩, (hasAccess_subdigraph_of_isFinalSet hfin).mp hby⟩⟩
            · rintro ⟨L, hLdom, ⟨B₁, hB₁, a, ha, hxa⟩, ⟨Bh, hBh, b, hb, hby⟩⟩
              obtain ⟨hL, hlen⟩ := (W.isDominantChain_def L).mp hLdom
              have hB₁_basic := ((W.isBasicChain_def L).mp hL).2.1 B₁ (List.mem_of_head? hB₁)
              have hB₁_acc := ((W.isBasicClass_def B₁).mp hB₁_basic).1
              have hB₁_sub : B₁ ⊆ Dᶜ := fun z hz hzD ↦
                hD_not_basic ((hB₁_acc.eq_of_mem_of_mem hD hz hzD) ▸ hB₁_basic)
              have hsub := basicChain_subset_of_isFinalSet_of_head hfin hL hB₁ hB₁_sub
              have haDc : a ∈ Dᶜ := hsub B₁ (List.mem_of_head? hB₁) ha
              obtain ⟨d, hd, u, hu, hdu, hua⟩ := exists_edge_cross_of_hasAccess hxD haDc hxa
              let L' := L.map (fun B ↦ (Subtype.val ⁻¹' B : Set (Dᶜ : Set V)))
              have hL'dom : WDc.IsDominantChain L' := (WDc.isDominantChain_def L').mpr
                ⟨isBasicChain_preimage_of_isFinalSet hfin hDc_ρ hL hsub,
                  by simp [L', hlen, h_height_eq]⟩
              have hbDc : b ∈ Dᶜ := hsub Bh (List.mem_of_getLast? hBh) hb
              refine ⟨⟨d, hd⟩, ⟨u, hu⟩, by simpa [adjMatrix_apply] using (W.edge_iff d u).mp hdu,
                (ih_Dc_pos ⟨u, hu⟩ ⟨y, hyD⟩).mpr ⟨L', hL'dom,
                  ⟨Subtype.val ⁻¹' B₁,
                    (by dsimp only [L']; rw [List.head?_map]; exact Option.mem_map_of_mem _ hB₁),
                    ⟨a, haDc⟩, ha, (hasAccess_subdigraph_of_isFinalSet hfin).mpr hua⟩,
                  ⟨Subtype.val ⁻¹' Bh,
                    (by dsimp only [L']; rw [List.getLast?_map]; exact Option.mem_map_of_mem _ hBh),
                    ⟨b, hbDc⟩, hb, (hasAccess_subdigraph_of_isFinalSet hfin).mpr hby⟩⟩⟩
        · by_cases hyD : y ∈ D
          · rw [hDcD ⟨x, hxD⟩ ⟨y, hyD⟩]; exact hy_in_D x y hyD
          · rw [hDcDc ⟨x, hxD⟩ ⟨y, hyD⟩, ih_Dc_pos ⟨x, hxD⟩ ⟨y, hyD⟩]
            exact exists_dominantChain_subdigraph_compl_iff hfin hDc_ρ h_height_eq
              ⟨x, hxD⟩ ⟨y, hyD⟩
      · -- Case 1b or Case 2: ρ(D) = ρ(W)
        have hD_basic : W.IsBasicClass D := (W.isBasicClass_iff_of_fintype D).mpr ⟨hD, hD_ρ⟩
        rcases eq_or_lt_of_le h_height_bounds.1 with h_eq_case | h_lt_case
        · -- Case 1b: W.height = WDc.height (repaired with T*)
          have h_height_eq : W.height = WDc.height := h_eq_case.symm
          have hDc_ord2 : 2 ≤ WDc.residualOrder := by rw [ih_Dc_ord, ← h_height_eq]; exact hh_ge2
          let Tstar := W.reachableFromInCompl D
          let WT := WDc.subdigraph Tstar
          have hcard_WT : Fintype.card Tstar < n := (Fintype.card_subtype_le _).trans_lt hcard_Dc
          have hTfin_in : WDc.IsFinalSet Tstar := isFinalSet_reachableFrom_in_compl W D
          have hWT_cond : WT.spectralRadius < W.spectralRadius ∨
              (WT.spectralRadius = W.spectralRadius ∧
                WT.residualOrder ≤ WDc.residualOrder - 1) := by
            rcases lt_or_eq_of_le ((WDc.spectralRadius_subdigraph_le Tstar).trans hDc_ρ.le) with
                hlt | hWT_ρ
            · exact Or.inl hlt
            · obtain ⟨ih_WT_ord, _⟩ := ih (Fintype.card Tstar) hcard_WT WT rfl (hWT_ρ.symm ▸ hρ)
              have hWT_h_lt : WT.height + 1 ≤ W.height ∧ WT.height < W.height :=
                height_subdigraph_reachableFrom_in_compl_lt hρ hD hfin
                  (fun {_} ↦ by convert hD_ρ) hWT_ρ
              refine Or.inr ⟨hWT_ρ, ?_⟩
              rw [ih_WT_ord, ih_Dc_ord, ← h_height_eq]; omega
          obtain ⟨hord_eq, hDD, hDcD, hDcDc, hDnotT, hcase_zero, hcase_pos⟩ :=
            isResidualTriple_case_eq hρ hD hfin hD_ρ hDc_ρ hDc_ord2 hWT_cond
          refine ⟨hord_eq.trans (ih_Dc_ord.trans h_height_eq.symm), fun x y ↦ ?_⟩
          by_cases hxD : x ∈ D
          · by_cases hyD : y ∈ D
            · rw [hDD ⟨x, hxD⟩ ⟨y, hyD⟩]; exact hy_in_D x y hyD
            · by_cases hyT : (⟨y, hyD⟩ : (Dᶜ : Set V)) ∈ Tstar
              · have h_chain_info : ∀ (L : List (Set V)), W.IsDominantChain L →
                    ∀ B₁ ∈ L.head?, (∃ a ∈ B₁, W.HasAccess x a) →
                    B₁ = D ∧ ∃ B₂ t', L = D :: B₂ :: t' ∧
                      WT.spectralRadius = W.spectralRadius ∧ WT.height ≥ W.height - 1 := by
                  intro L hLdom B₁ hB₁ ⟨a, ha, hxa⟩
                  obtain ⟨hL, hlen⟩ := (W.isDominantChain_def L).mp hLdom
                  have hB₁D : B₁ = D := by
                    by_contra hne
                    have hDL : W.IsBasicChain (D :: L) := by
                      obtain ⟨hneL, hbasicL, hchL⟩ := (W.isBasicChain_def L).mp hL
                      cases L with
                      | nil => exact absurd rfl hneL
                      | cons B₀ t =>
                        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hB₁
                        rw [← hB₁] at hne
                        refine (W.isBasicChain_def _).mpr ⟨by simp, fun C hC ↦ ?_, ?_⟩
                        · rcases List.mem_cons.mp hC with rfl | hC'
                          · exact hD_basic
                          · exact hbasicL C hC'
                        · exact List.isChain_cons_cons.mpr ⟨⟨Ne.symm hne,
                            (W.classAccess_def D B₀).mpr ⟨x, hxD, a, hB₁.symm ▸ ha, hxa⟩⟩, hchL⟩
                    have hle := hDL.length_le_height
                    simp only [List.length_cons, hlen] at hle; omega
                  cases L with
                  | nil => exact absurd rfl ((W.isBasicChain_def []).mp hL).1
                  | cons B₀ t =>
                    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hB₁
                    rw [hB₁] at hL ⊢; rw [hB₁D] at hL ⊢
                    cases t with
                    | nil => simp only [List.length_singleton] at hlen; omega
                    | cons B₂ t' =>
                      obtain ⟨_, hbasic, hch⟩ := (W.isBasicChain_def _).mp hL
                      rw [List.isChain_cons_cons] at hch
                      have htL : W.IsBasicChain (B₂ :: t') := (W.isBasicChain_def _).mpr
                        ⟨by simp, fun C hC ↦ hbasic C (List.mem_cons_of_mem D hC), hch.2⟩
                      have hB₂_basic := hbasic B₂ (by simp)
                      have hB₂_acc := ((W.isBasicClass_def B₂).mp hB₂_basic).1
                      have hB₂_sub : B₂ ⊆ Dᶜ := fun z hz hzD ↦
                        hch.1.1 (hB₂_acc.eq_of_mem_of_mem hD hz hzD).symm
                      obtain ⟨d₀, hd₀, b₂, hb₂, hd₀b₂⟩ := (W.classAccess_def D B₂).mp hch.1.2
                      have hB₂_T : B₂ ⊆ W.reachableFromCompl D :=
                        subset_of_isAccessClass_inter_isFinalSet
                          (isFinalSet_reachableFromCompl hfin) hB₂_acc hb₂
                          ((W.mem_reachableFromCompl_iff D b₂).mpr ⟨hB₂_sub hb₂, d₀, hd₀, hd₀b₂⟩)
                      have hWT_ρ_eq := reachableFromInCompl_spectralRadius_eq_of_subset
                        hDc_ρ hB₂_basic hB₂_T
                      refine ⟨rfl, B₂, t', rfl, hWT_ρ_eq, ?_⟩
                      have hsub_Dc := basicChain_subset_of_isFinalSet_of_head hfin htL rfl hB₂_sub
                      have ht_Dc := isBasicChain_preimage_of_isFinalSet hfin hDc_ρ htL hsub_Dc
                      have hsub_T := basicChain_subset_of_isFinalSet_of_head hTfin_in ht_Dc rfl
                        (fun u hu ↦ (W.mem_reachableFromInCompl_iff D u).mpr
                          ((W.mem_reachableFromCompl_iff D u.1).mp (hB₂_T hu)).2)
                      have ht_T := isBasicChain_preimage_of_isFinalSet hTfin_in
                        (hWT_ρ_eq.trans hDc_ρ.symm) ht_Dc hsub_T
                      have hle := ht_T.length_le_height
                      simp only [List.length_map, List.length_cons] at hle hlen
                      dsimp only [WT]; omega
                rcases lt_or_eq_of_le ((WDc.spectralRadius_subdigraph_le Tstar).trans hDc_ρ.le) with
                    hWT_lt | hWT_ρ
                · rw [(hcase_zero (Or.inl hWT_lt)).2 ⟨x, hxD⟩ ⟨⟨y, hyD⟩, hyT⟩]
                  exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0),
                    fun ⟨L, hLdom, ⟨B₁, hB₁, a, ha, hxa⟩, _⟩ ↦ False.elim <| by
                      obtain ⟨_, _, _, _, hρ_eq, _⟩ := h_chain_info L hLdom B₁ hB₁ ⟨a, ha, hxa⟩
                      exact ne_of_lt hWT_lt hρ_eq⟩
                · obtain ⟨ih_WT_ord, ih_WT_pos⟩ :=
                    ih (Fintype.card Tstar) hcard_WT WT rfl (hWT_ρ.symm ▸ hρ)
                  have hWT_h_le : WT.height + 1 ≤ W.height ∧ WT.height < W.height :=
                    height_subdigraph_reachableFrom_in_compl_lt hρ hD hfin
                      (fun {_} ↦ by convert hD_ρ) hWT_ρ
                  rcases lt_or_eq_of_le (show WT.height ≤ W.height - 1 by omega) with
                      hWT_h_lt | hWT_h_eq
                  · have hord_lt : WT.residualOrder < WDc.residualOrder - 1 := by
                      rw [ih_WT_ord, ih_Dc_ord, ← h_height_eq]; exact hWT_h_lt
                    rw [(hcase_zero (Or.inr hord_lt)).2 ⟨x, hxD⟩ ⟨⟨y, hyD⟩, hyT⟩]
                    exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0),
                      fun ⟨L, hLdom, ⟨B₁, hB₁, a, ha, hxa⟩, _⟩ ↦ False.elim <| by
                        obtain ⟨_, _, _, _, _, hge⟩ := h_chain_info L hLdom B₁ hB₁ ⟨a, ha, hxa⟩
                        omega⟩
                  · have hWT_ord_eq : WT.residualOrder = WDc.residualOrder - 1 := by
                      rw [ih_WT_ord, ih_Dc_ord, ← h_height_eq]; exact hWT_h_eq
                    rw [(hcase_pos ⟨hWT_ρ, hWT_ord_eq⟩).2 ⟨x, hxD⟩ ⟨⟨y, hyD⟩, hyT⟩]
                    have hρ_inv : 0 < W.spectralRadius⁻¹ := inv_pos.mpr hρ
                    have hWT_pos : 0 < WT.spectralRadius := hWT_ρ.symm ▸ hρ
                    have hWT_Dc_ρ : WT.spectralRadius = WDc.spectralRadius := hWT_ρ.trans hDc_ρ.symm
                    obtain ⟨_, hWD_pos, _⟩ := subdigraph_accessClass_residual_props hρ hD hD_ρ
                    rw [pos_inv_mul_triple_iff
                      (M₁ := (W.subdigraph D).residualMatrix)
                      (X := Matrix.of fun (d : D) (u : W.reachableFromInCompl D) ↦
                        W.adjMatrix d.1 u.1.1)
                      (M₂ := ((W.subdigraph Dᶜ).subdigraph
                        (W.reachableFromInCompl D)).residualMatrix)
                      hρ_inv hWD_pos (fun a b ↦ W.adjMatrix_nonneg a.1 b.1.1)
                      (fun a b ↦ WT.residualMatrix_nonneg hWT_pos a b)]
                    constructor
                    · rintro ⟨d, v, hdv_adj, hv_res⟩
                      have hdv : W.Edge d.1 v.1.1 :=
                        (W.edge_iff d.1 v.1.1).mpr (by simpa [adjMatrix_apply] using hdv_adj)
                      obtain ⟨L', hL'dom, ⟨C₁, hC₁, a, ha, hva⟩, ⟨Ch, hCh, b, hb, hby⟩⟩ :=
                        (ih_WT_pos v ⟨⟨y, hyD⟩, hyT⟩).mp hv_res
                      obtain ⟨hL', hL'len⟩ := (WT.isDominantChain_def L').mp hL'dom
                      let L_Dc := L'.map (Subtype.val '' ·)
                      have hL_Dc := isBasicChain_subdigraph_map_of_isFinalSet hTfin_in hWT_Dc_ρ hL'
                      let L_W := D :: L_Dc.map (Subtype.val '' ·)
                      have hL_W_tail := isBasicChain_subdigraph_map_of_isFinalSet hfin hDc_ρ hL_Dc
                      obtain ⟨_, hbasic_tail, hch_tail⟩ := (W.isBasicChain_def _).mp hL_W_tail
                      have hL_W : W.IsBasicChain L_W := by
                        cases hL'_eq : L' with
                        | nil => exact absurd hL'_eq ((WT.isBasicChain_def L').mp hL').1
                        | cons C₁₀ t' =>
                          rw [hL'_eq] at hC₁
                          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hC₁
                          rw [hC₁] at hL'_eq
                          refine (W.isBasicChain_def L_W).mpr ⟨by simp [L_W], fun B hB ↦ ?_, ?_⟩
                          · rcases List.mem_cons.mp hB with rfl | hB'
                            · exact hD_basic
                            · exact hbasic_tail B hB'
                          · dsimp only [L_W, L_Dc]; rw [hL'_eq, List.map_cons, List.map_cons]
                            refine List.isChain_cons_cons.mpr
                              ⟨⟨fun hEq ↦ a.1.2 ((congrArg (fun S : Set V ↦ a.1.1 ∈ S) hEq).mpr
                                  ⟨a.1, ⟨a, ha, rfl⟩, rfl⟩),
                                (W.classAccess_def D _).mpr ⟨d.1, d.2, a.1.1,
                                  ⟨a.1, ⟨a, ha, rfl⟩, rfl⟩, (W.hasAccess_of_edge hdv).trans
                                    ((hasAccess_subdigraph_of_isFinalSet hfin).mp
                                      ((hasAccess_subdigraph_of_isFinalSet hTfin_in).mp hva))⟩⟩,
                                by simpa [L_Dc, hL'_eq] using hch_tail⟩
                      have hne' : L_Dc.map (Subtype.val '' ·) ≠ [] := by
                        cases hL'_eq : L' with
                        | nil => exact absurd hL'_eq ((WT.isBasicChain_def L').mp hL').1
                        | cons _ _ => simp [L_Dc, hL'_eq]
                      have hlast_W : L_W.getLast? = (L_Dc.map (Subtype.val '' ·)).getLast? := by
                        dsimp only [L_W]
                        cases h : L_Dc.map (Subtype.val '' ·) with
                        | nil => exact absurd h hne' | cons _ _ => rfl
                      have hCh_W : Subtype.val '' (Subtype.val '' Ch) ∈ L_W.getLast? :=
                        hlast_W ▸ by
                          dsimp only [L_Dc]; rw [List.getLast?_map, List.getLast?_map]
                          exact Option.mem_map_of_mem _ (Option.mem_map_of_mem _ hCh)
                      exact ⟨L_W, (W.isDominantChain_def L_W).mpr ⟨hL_W, by
                          simp only [L_W, L_Dc, List.length_cons, List.length_map, hL'len, hWT_h_eq]
                          omega⟩, ⟨D, by simp [L_W], x, hxD, W.hasAccess_refl x⟩,
                        ⟨Subtype.val '' (Subtype.val '' Ch), hCh_W, b.1.1, ⟨b.1, ⟨b, hb, rfl⟩, rfl⟩,
                          (hasAccess_subdigraph_of_isFinalSet hfin).mp
                            ((hasAccess_subdigraph_of_isFinalSet hTfin_in).mp hby)⟩⟩
                    · rintro ⟨L, hLdom, ⟨B₁, hB₁, a, ha, hxa⟩, ⟨Bh, hBh, b, hb, hby⟩⟩
                      obtain ⟨hB₁D, B₂, t', rfl, _, _⟩ := h_chain_info L hLdom B₁ hB₁ ⟨a, ha, hxa⟩
                      obtain ⟨hL, hlen⟩ := (W.isDominantChain_def _).mp hLdom
                      obtain ⟨_, hbasic, hch⟩ := (W.isBasicChain_def _).mp hL
                      rw [List.isChain_cons_cons] at hch
                      have htL : W.IsBasicChain (B₂ :: t') := (W.isBasicChain_def _).mpr
                        ⟨by simp, fun C hC ↦ hbasic C (List.mem_cons_of_mem D hC), hch.2⟩
                      have hB₂_acc := ((W.isBasicClass_def B₂).mp (hbasic B₂ (by simp))).1
                      have hB₂_sub : B₂ ⊆ Dᶜ := fun z hz hzD ↦
                        hch.1.1 (hB₂_acc.eq_of_mem_of_mem hD hz hzD).symm
                      obtain ⟨d₀, hd₀, a₂, ha₂, hd₀a₂⟩ := (W.classAccess_def D B₂).mp hch.1.2
                      have ha₂_Dc : a₂ ∈ Dᶜ := hB₂_sub ha₂
                      obtain ⟨d, hd, v, hv, hdv, hva₂⟩ :=
                        exists_edge_cross_of_hasAccess hd₀ ha₂_Dc hd₀a₂
                      have hvT : (⟨v, hv⟩ : (Dᶜ : Set V)) ∈ Tstar :=
                        (W.mem_reachableFromInCompl_iff D ⟨v, hv⟩).mpr
                          ⟨d, hd, W.hasAccess_of_edge hdv⟩
                      have hB₂_T : B₂ ⊆ W.reachableFromCompl D :=
                        subset_of_isAccessClass_inter_isFinalSet
                          (isFinalSet_reachableFromCompl hfin) hB₂_acc ha₂
                          ((W.mem_reachableFromCompl_iff D a₂).mpr ⟨ha₂_Dc, d₀, hd₀, hd₀a₂⟩)
                      have hsub_Dc := basicChain_subset_of_isFinalSet_of_head hfin htL rfl hB₂_sub
                      have ht_Dc := isBasicChain_preimage_of_isFinalSet hfin hDc_ρ htL hsub_Dc
                      have hsub_T := basicChain_subset_of_isFinalSet_of_head hTfin_in ht_Dc rfl
                        (fun u hu ↦ (W.mem_reachableFromInCompl_iff D u).mpr
                          ((W.mem_reachableFromCompl_iff D u.1).mp (hB₂_T hu)).2)
                      let L' :=
                        ((B₂ :: t').map (fun B ↦ (Subtype.val ⁻¹' B : Set (Dᶜ : Set V)))).map
                          (fun C ↦ (Subtype.val ⁻¹' C : Set Tstar))
                      have hL'dom : WT.IsDominantChain L' := (WT.isDominantChain_def L').mpr
                        ⟨isBasicChain_preimage_of_isFinalSet hTfin_in hWT_Dc_ρ ht_Dc hsub_T,
                          by simp only [L', List.length_map, List.length_cons] at hlen ⊢; omega⟩
                      have hBh_tail : Bh ∈ (B₂ :: t').getLast? := by simpa using hBh
                      have hb_Dc : b ∈ Dᶜ := hsub_Dc Bh (List.mem_of_getLast? hBh_tail) hb
                      have hb_T : (⟨b, hb_Dc⟩ : (Dᶜ : Set V)) ∈ Tstar := hsub_T _
                        (List.mem_map_of_mem (List.mem_of_getLast? hBh_tail)) hb
                      refine ⟨⟨d, hd⟩, ⟨⟨v, hv⟩, hvT⟩,
                        by simpa [adjMatrix_apply] using (W.edge_iff d v).mp hdv,
                        (ih_WT_pos ⟨⟨v, hv⟩, hvT⟩ ⟨⟨y, hyD⟩, hyT⟩).mpr ⟨L', hL'dom,
                          ⟨Subtype.val ⁻¹' (Subtype.val ⁻¹' B₂), by simp [L'],
                            ⟨⟨a₂, ha₂_Dc⟩, (W.mem_reachableFromInCompl_iff D ⟨a₂, ha₂_Dc⟩).mpr
                              ((W.mem_reachableFromCompl_iff D a₂).mp (hB₂_T ha₂)).2⟩, ha₂,
                            (hasAccess_subdigraph_of_isFinalSet hTfin_in).mpr
                              ((hasAccess_subdigraph_of_isFinalSet hfin).mpr hva₂)⟩,
                          ⟨Subtype.val ⁻¹' (Subtype.val ⁻¹' Bh), (by
                              dsimp only [L']; rw [List.getLast?_map, List.getLast?_map]
                              exact Option.mem_map_of_mem _ (Option.mem_map_of_mem _ hBh_tail)),
                            ⟨⟨b, hb_Dc⟩, hb_T⟩, hb,
                            (hasAccess_subdigraph_of_isFinalSet hTfin_in).mpr
                              ((hasAccess_subdigraph_of_isFinalSet hfin).mpr hby)⟩⟩⟩
              · rw [hDnotT ⟨x, hxD⟩ ⟨y, hyD⟩ hyT]
                refine ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), ?_⟩
                rintro ⟨L, hLdom, ⟨B₁, hB₁, a, ha, hxa⟩, ⟨Bh, hBh, b, hb, hby⟩⟩
                obtain ⟨hL, _⟩ := (W.isDominantChain_def L).mp hLdom
                exact False.elim (hyT ((W.mem_reachableFromInCompl_iff D ⟨y, hyD⟩).mpr
                  ⟨x, hxD, (hxa.trans (hasAccess_of_isBasicChain hL hB₁ hBh ha hb)).trans hby⟩))
          · by_cases hyD : y ∈ D
            · rw [hDcD ⟨x, hxD⟩ ⟨y, hyD⟩]; exact hy_in_D x y hyD
            · rw [hDcDc ⟨x, hxD⟩ ⟨y, hyD⟩, ih_Dc_pos ⟨x, hxD⟩ ⟨y, hyD⟩]
              exact exists_dominantChain_subdigraph_compl_iff hfin hDc_ρ h_height_eq
                ⟨x, hxD⟩ ⟨y, hyD⟩
        · -- Case 2: W.height = WDc.height + 1
          have h_height_succ : W.height = WDc.height + 1 := by
            have hlt : WDc.height < W.height := h_lt_case
            have hle : W.height ≤ WDc.height + 1 := h_height_bounds.2; omega
          have h_head_eq_D : ∀ (L : List (Set V)), W.IsDominantChain L →
              ∃ B₂ t', L = D :: B₂ :: t' := by
            intro L hLdom
            obtain ⟨hL, hlen⟩ := (W.isDominantChain_def L).mp hLdom
            cases L with
            | nil => exact absurd rfl ((W.isBasicChain_def []).mp hL).1
            | cons B₁ t =>
              have hB₁D : B₁ = D := by
                by_contra hne
                have hB₁_acc := ((W.isBasicClass_def B₁).mp
                  (((W.isBasicChain_def _).mp hL).2.1 B₁ (by simp))).1
                have hB₁_sub : B₁ ⊆ Dᶜ := fun z hz hzD ↦
                  hne (hB₁_acc.eq_of_mem_of_mem hD hz hzD)
                have hpre := isBasicChain_preimage_of_isFinalSet hfin hDc_ρ hL
                  (basicChain_subset_of_isFinalSet_of_head hfin hL rfl hB₁_sub)
                have hle := hpre.length_le_height
                simp only [List.length_map, hlen, h_height_succ] at hle; omega
              subst hB₁D
              cases t with
              | nil => simp only [List.length_singleton] at hlen; omega
              | cons B₂ t' => exact ⟨B₂, t', rfl⟩
          have hne_prod := exists_nonzero_prod_of_height_succ_aux hρ hD hfin hD_ρ hDc_ρ
            h_height_succ ih_Dc_pos
          obtain ⟨hord_succ, _, hDD, hDcD, hDcDc, hDDc⟩ :=
            isResidualTriple_case_succ hρ hD hfin hD_ρ hDc_ρ hne_prod
          refine ⟨by rw [hord_succ, ih_Dc_ord, h_height_succ], fun x y ↦ ?_⟩
          by_cases hxD : x ∈ D
          · by_cases hyD : y ∈ D
            · rw [hDD ⟨x, hxD⟩ ⟨y, hyD⟩]; exact hy_in_D x y hyD
            · rw [hDDc ⟨x, hxD⟩ ⟨y, hyD⟩]
              have hρ_inv : 0 < W.spectralRadius⁻¹ := inv_pos.mpr hρ
              obtain ⟨_, hWD_pos, _⟩ := subdigraph_accessClass_residual_props hρ hD hD_ρ
              rw [pos_inv_mul_triple_iff
                (M₁ := (W.subdigraph D).residualMatrix)
                (X := Matrix.of fun (a : D) (b : (Dᶜ : Set V)) ↦ W.adjMatrix a.1 b.1)
                (M₂ := (W.subdigraph Dᶜ).residualMatrix)
                hρ_inv hWD_pos (fun a b ↦ W.adjMatrix_nonneg a.1 b.1)
                (fun a b ↦ WDc.residualMatrix_nonneg hDc_pos a b)]
              constructor
              · rintro ⟨d, u, hdu_adj, hu_res⟩
                have hdu : W.Edge d.1 u.1 :=
                  (W.edge_iff d.1 u.1).mpr (by simpa [adjMatrix_apply] using hdu_adj)
                obtain ⟨L', hL'dom, ⟨C₁, hC₁, a, ha, hua⟩, ⟨Ch, hCh, b, hb, hby⟩⟩ :=
                  (ih_Dc_pos u ⟨y, hyD⟩).mp hu_res
                obtain ⟨hL', hL'len⟩ := (WDc.isDominantChain_def L').mp hL'dom
                let L_tail := L'.map (Subtype.val '' ·)
                have hL_tail := isBasicChain_subdigraph_map_of_isFinalSet hfin hDc_ρ hL'
                obtain ⟨_, hbasic_tail, hch_tail⟩ := (W.isBasicChain_def _).mp hL_tail
                let L := D :: L_tail
                have hL : W.IsBasicChain L := by
                  cases hL'_eq : L' with
                  | nil => exact absurd hL'_eq ((WDc.isBasicChain_def L').mp hL').1
                  | cons C₁₀ t₀ =>
                    rw [hL'_eq] at hC₁
                    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hC₁
                    rw [hC₁] at hL'_eq
                    refine (W.isBasicChain_def L).mpr ⟨by simp [L], fun B hB ↦ ?_, ?_⟩
                    · rcases List.mem_cons.mp hB with rfl | hB'
                      · exact hD_basic
                      · exact hbasic_tail B hB'
                    · dsimp only [L, L_tail]; rw [hL'_eq, List.map_cons]
                      refine List.isChain_cons_cons.mpr ⟨⟨fun hEq ↦
                          a.2 ((congrArg (fun S : Set V ↦ a.1 ∈ S) hEq).mpr ⟨a, ha, rfl⟩),
                        (W.classAccess_def D _).mpr ⟨d.1, d.2, a.1, ⟨a, ha, rfl⟩,
                          (W.hasAccess_of_edge hdu).trans
                            ((hasAccess_subdigraph_of_isFinalSet hfin).mp hua)⟩⟩,
                        by simpa [L_tail, hL'_eq] using hch_tail⟩
                have hne' : L_tail ≠ [] := by
                  cases hL'_eq : L' with
                  | nil => exact absurd hL'_eq ((WDc.isBasicChain_def L').mp hL').1
                  | cons _ _ => simp [L_tail, hL'_eq]
                have hlast_L : L.getLast? = L_tail.getLast? := by
                  dsimp only [L]
                  cases h : L_tail with | nil => exact absurd h hne' | cons _ _ => rfl
                have hCh_tail : Subtype.val '' Ch ∈ L.getLast? := hlast_L ▸ by
                  rw [show L_tail = _ from rfl, List.getLast?_map]
                  exact Option.mem_map_of_mem _ hCh
                exact ⟨L, (W.isDominantChain_def L).mpr
                    ⟨hL, by simp [L, L_tail, hL'len, h_height_succ]⟩,
                  ⟨D, by simp [L], x, hxD, W.hasAccess_refl x⟩,
                  ⟨Subtype.val '' Ch, hCh_tail, b.1, ⟨b, hb, rfl⟩,
                    (hasAccess_subdigraph_of_isFinalSet hfin).mp hby⟩⟩
              · rintro ⟨L, hLdom, _, ⟨Bh, hBh, b, hb, hby⟩⟩
                obtain ⟨B₂, t', rfl⟩ := h_head_eq_D L hLdom
                obtain ⟨hL, hlen⟩ := (W.isDominantChain_def _).mp hLdom
                obtain ⟨_, hbasic, hch⟩ := (W.isBasicChain_def _).mp hL
                rw [List.isChain_cons_cons] at hch
                have htL : W.IsBasicChain (B₂ :: t') := (W.isBasicChain_def _).mpr
                  ⟨by simp, fun C hC ↦ hbasic C (List.mem_cons_of_mem D hC), hch.2⟩
                have hB₂_acc := ((W.isBasicClass_def B₂).mp (hbasic B₂ (by simp))).1
                have hB₂_sub : B₂ ⊆ Dᶜ := fun z hz hzD ↦
                  hch.1.1 (hB₂_acc.eq_of_mem_of_mem hD hz hzD).symm
                have hsub := basicChain_subset_of_isFinalSet_of_head hfin htL rfl hB₂_sub
                let L' := (B₂ :: t').map (fun B ↦ (Subtype.val ⁻¹' B : Set (Dᶜ : Set V)))
                have hL'dom : WDc.IsDominantChain L' := (WDc.isDominantChain_def L').mpr
                  ⟨isBasicChain_preimage_of_isFinalSet hfin hDc_ρ htL hsub,
                    by simp only [L', List.length_map, List.length_cons] at hlen ⊢; omega⟩
                obtain ⟨d₀, hd₀, b₂, hb₂, hd₀b₂⟩ := (W.classAccess_def D B₂).mp hch.1.2
                have hb₂_Dc : b₂ ∈ Dᶜ := hB₂_sub hb₂
                obtain ⟨d, hd, u, hu, hdu, hub₂⟩ :=
                  exists_edge_cross_of_hasAccess hd₀ hb₂_Dc hd₀b₂
                have hBh_tail : Bh ∈ (B₂ :: t').getLast? := by simpa using hBh
                have hb_Dc : b ∈ Dᶜ := hsub Bh (List.mem_of_getLast? hBh_tail) hb
                refine ⟨⟨d, hd⟩, ⟨u, hu⟩,
                  by simpa [adjMatrix_apply] using (W.edge_iff d u).mp hdu,
                  (ih_Dc_pos ⟨u, hu⟩ ⟨y, hyD⟩).mpr ⟨L', hL'dom,
                    ⟨Subtype.val ⁻¹' B₂, by simp [L'], ⟨b₂, hb₂_Dc⟩, hb₂,
                      (hasAccess_subdigraph_of_isFinalSet hfin).mpr hub₂⟩,
                    ⟨Subtype.val ⁻¹' Bh, (by
                        rw [show L' = _ from rfl, List.getLast?_map]
                        exact Option.mem_map_of_mem _ hBh_tail),
                      ⟨b, hb_Dc⟩, hb, (hasAccess_subdigraph_of_isFinalSet hfin).mpr hby⟩⟩⟩
          · by_cases hyD : y ∈ D
            · rw [hDcD ⟨x, hxD⟩ ⟨y, hyD⟩]; exact hy_in_D x y hyD
            · rw [hDcDc ⟨x, hxD⟩ ⟨y, hyD⟩]
              refine ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), ?_⟩
              rintro ⟨L, hLdom, ⟨B₁, hB₁, a, ha, hxa⟩, _⟩
              obtain ⟨B₂, t', rfl⟩ := h_head_eq_D L hLdom
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hB₁
              rw [← hB₁] at ha
              exact False.elim (((W.isFinalSet_def Dᶜ).mp hfin x hxD a hxa) ha)

/-- **Theorem 4.4 (`thr:1`, part 1)**: for every finite weighted digraph `W` of positive spectral
radius, the residual order equals `W.height`. -/
theorem residualOrder_eq_height [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) : W.residualOrder = W.height :=
  (theorem_4_4_induct (Fintype.card V) W rfl hρ).1

/-- **Theorem 4.4 (`thr:1`, part 1)**: for every finite weighted digraph `W` of positive spectral
radius, the subexponential degree equals `W.height - 1`. -/
theorem subexpDegree_eq_height_sub_one [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) : W.subexpDegree = W.height - 1 := by
  rw [W.subexpDegree_def, residualOrder_eq_height hρ]

/-- **Theorem 4.4 (`thr:1`, part 2)**: `W.residualMatrix x y > 0` if and only if there exists a
dominant chain `(L₁, …, L_h)` of basic access classes such that `x ⇒ L₁` and `L_h ⇒ y`. -/
theorem residualMatrix_pos_iff_exists_dominantChain [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) (x y : V) :
    0 < W.residualMatrix x y ↔
      ∃ L : List (Set V), W.IsDominantChain L ∧
        (∃ B₁ ∈ L.head?, ∃ a ∈ B₁, W.HasAccess x a) ∧
        (∃ Bh ∈ L.getLast?, ∃ b ∈ Bh, W.HasAccess b y) :=
  (theorem_4_4_induct (Fintype.card V) W rfl hρ).2 x y

end Theorem4_4

/-! ### 4. §4.2 Recursive computation (Cases 1b and 2) and Corollary 4.5 (`cor:3`, repaired) -/

section RecursiveAndCorollary

variable {V : Type*}

/-- **§4.2 Case 1b (repaired with `T*`)**: peeling a basic minimal access class `D` when
`2 ≤ W.height` and `W.height = (W.subdigraph Dᶜ).height`, using the final reachable tail
`T* = W.reachableFromInCompl D` in `Dᶜ` (`2024-FCT-arxiv.tex`, eq. `(15)`–`(16)`). -/
theorem recursive_residual_case_eq [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) (hh2 : 2 ≤ W.height) {D : Set V} [Fintype D] [Fintype (Dᶜ : Set V)]
    [Fintype (W.reachableFromInCompl D)]
    (hD : W.IsAccessClass D) (hfin : W.IsFinalSet Dᶜ)
    (hD_ρ : (W.subdigraph D).spectralRadius = W.spectralRadius)
    (hDc_ρ : (W.subdigraph Dᶜ).spectralRadius = W.spectralRadius)
    (hh : W.height = (W.subdigraph Dᶜ).height) :
    let WD := W.subdigraph D
    let WDc := W.subdigraph Dᶜ
    let Tstar := W.reachableFromInCompl D
    let WT := WDc.subdigraph Tstar
    let A : Matrix D Tstar ℝ := Matrix.of fun d u ↦ W.adjMatrix d.1 u.1.1
    let e3 : (D ⊕ ((Tstarᶜ : Set (Dᶜ : Set V)) ⊕ Tstar)) ≃ V :=
      (Equiv.sumCongr (Equiv.refl D) (complSumEquiv Tstar)).trans (sumComplEquiv D)
    W.residualOrder = WDc.residualOrder ∧
      (∀ x y : D, W.residualMatrix x.1 y.1 = 0) ∧
      (∀ (x : (Dᶜ : Set V)) (y : D), W.residualMatrix x.1 y.1 = 0) ∧
      (∀ x y : (Dᶜ : Set V), W.residualMatrix x.1 y.1 = WDc.residualMatrix x y) ∧
      (∀ (x : D) (y : (Dᶜ : Set V)), y ∉ Tstar → W.residualMatrix x.1 y.1 = 0) ∧
      ((WT.spectralRadius < W.spectralRadius ∨ WT.height < W.height - 1) →
        W.residualMatrix.reindex e3.symm e3.symm =
          Matrix.fromBlocks 0
            (Matrix.fromCols (0 : Matrix D (Tstarᶜ : Set (Dᶜ : Set V)) ℝ) (0 : Matrix D Tstar ℝ))
            0 (WDc.residualMatrix.reindex (complSumEquiv Tstar).symm (complSumEquiv Tstar).symm) ∧
        ∀ (x : D) (u : Tstar), W.residualMatrix x.1 u.1.1 = 0) ∧
      ((WT.spectralRadius = W.spectralRadius ∧ WT.height = W.height - 1) →
        W.residualMatrix.reindex e3.symm e3.symm =
          Matrix.fromBlocks 0
            (Matrix.fromCols (0 : Matrix D (Tstarᶜ : Set (Dᶜ : Set V)) ℝ)
              (W.spectralRadius⁻¹ • (WD.residualMatrix * A * WT.residualMatrix)))
            0 (WDc.residualMatrix.reindex (complSumEquiv Tstar).symm (complSumEquiv Tstar).symm) ∧
        ∀ (x : D) (u : Tstar),
          W.residualMatrix x.1 u.1.1 =
            W.spectralRadius⁻¹ * (WD.residualMatrix * A * WT.residualMatrix) x u) := by
  classical
  let WD := W.subdigraph D
  let WDc := W.subdigraph Dᶜ
  let Tstar := W.reachableFromInCompl D
  let WT := WDc.subdigraph Tstar
  have hDc_pos : 0 < WDc.spectralRadius := hDc_ρ.symm ▸ hρ
  have hDc_ord : WDc.residualOrder = WDc.height := residualOrder_eq_height hDc_pos
  have hord2 : 2 ≤ WDc.residualOrder := by rw [hDc_ord, ← hh]; exact hh2
  have hWT : WT.spectralRadius < W.spectralRadius ∨
      (WT.spectralRadius = W.spectralRadius ∧ WT.residualOrder ≤ WDc.residualOrder - 1) := by
    rcases lt_or_eq_of_le ((WDc.spectralRadius_subdigraph_le Tstar).trans hDc_ρ.le) with
        hlt | hWT_ρ
    · exact Or.inl hlt
    · have hWT_ord : WT.residualOrder = WT.height := residualOrder_eq_height (hWT_ρ.symm ▸ hρ)
      have hWT_lt : WT.height + 1 ≤ W.height ∧ WT.height < W.height :=
        height_subdigraph_reachableFrom_in_compl_lt hρ hD hfin (fun {_} ↦ by convert hD_ρ) hWT_ρ
      refine Or.inr ⟨hWT_ρ, ?_⟩
      rw [hWT_ord, hDc_ord, ← hh]; omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    isResidualTriple_case_eq hρ hD hfin hD_ρ hDc_ρ hord2 hWT
  refine ⟨h1, h2, h3, h4, h5, fun hc ↦ ?_, fun hc ↦ h7 ?_⟩
  · rcases hc with hlt | hlt
    · exact h6 (Or.inl hlt)
    · rcases lt_or_eq_of_le ((WDc.spectralRadius_subdigraph_le Tstar).trans hDc_ρ.le) with
        hsr_lt | hWT_ρ
      · exact h6 (Or.inl hsr_lt)
      · exact h6 (Or.inr (by
          rw [residualOrder_eq_height (hWT_ρ.symm ▸ hρ), hDc_ord, ← hh]; exact hlt))
  · refine ⟨hc.1, ?_⟩
    rw [residualOrder_eq_height (hc.1.symm ▸ hρ), hDc_ord, ← hh]; exact hc.2

/-- **§4.2 Case 2**: peeling a basic minimal access class `D` when
`W.height = (W.subdigraph Dᶜ).height + 1` yields
`W.residualOrder = (W.subdigraph Dᶜ).residualOrder + 1`
and block residual matrix `[[0, ρ⁻¹ Π_D X Θ_{Dᶜ}], [0, 0]]`. -/
theorem recursive_residual_case_succ [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {D : Set V} [Fintype D] [Fintype (Dᶜ : Set V)]
    (hD : W.IsAccessClass D) (hfin : W.IsFinalSet Dᶜ)
    (hD_ρ : (W.subdigraph D).spectralRadius = W.spectralRadius)
    (hDc_ρ : (W.subdigraph Dᶜ).spectralRadius = W.spectralRadius)
    (hh : W.height = (W.subdigraph Dᶜ).height + 1) :
    let WD := W.subdigraph D
    let WDc := W.subdigraph Dᶜ
    let X : Matrix D (Dᶜ : Set V) ℝ := Matrix.of fun a b ↦ W.adjMatrix a.1 b.1
    W.residualOrder = WDc.residualOrder + 1 ∧
      W.residualMatrix.reindex (sumComplEquiv D).symm (sumComplEquiv D).symm =
        Matrix.fromBlocks 0
          (W.spectralRadius⁻¹ • (WD.residualMatrix * X * WDc.residualMatrix)) 0 0 ∧
      (∀ x y : D, W.residualMatrix x.1 y.1 = 0) ∧
      (∀ (x : (Dᶜ : Set V)) (y : D), W.residualMatrix x.1 y.1 = 0) ∧
      (∀ x y : (Dᶜ : Set V), W.residualMatrix x.1 y.1 = 0) ∧
      (∀ (x : D) (y : (Dᶜ : Set V)),
        W.residualMatrix x.1 y.1 =
          W.spectralRadius⁻¹ * (WD.residualMatrix * X * WDc.residualMatrix) x y) := by
  classical
  have hDc_pos : 0 < (W.subdigraph Dᶜ).spectralRadius := hDc_ρ.symm ▸ hρ
  have hne_prod := exists_nonzero_prod_of_height_succ_aux hρ hD hfin hD_ρ hDc_ρ hh
    ((W.subdigraph Dᶜ).residualMatrix_pos_iff_exists_dominantChain hDc_pos)
  exact isResidualTriple_case_succ hρ hD hfin hD_ρ hDc_ρ hne_prod

/-- **Corollary 4.5 (`cor:3`, repaired — Rothblum's index theorem)**: for any finite weighted
digraph `W` of positive spectral radius, the multiplicity of `ρ(W)` as a root of the minimal
polynomial of `W.complexLin` equals `W.height`. -/
theorem minpoly_rootMultiplicity_spectralRadius_eq_height [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) :
    (minpoly ℂ W.complexLin).rootMultiplicity (W.spectralRadius : ℂ) = W.height := by
  rw [← residualOrder_eq_minpoly_rootMultiplicity hρ, residualOrder_eq_height hρ]

/-- **Corollary 4.5 (`cor:3`, index form)**: for any finite weighted digraph `W` of positive
spectral radius, the generalized eigenspace index (ascent) at `ρ(W)` equals `W.height`. -/
theorem genEigenspaceIndexRho_eq_height [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) :
    W.genEigenspaceIndexRho = W.height := by
  rw [← residualOrder_eq_genEigenspaceIndexRho hρ, residualOrder_eq_height hρ]

end RecursiveAndCorollary

end WeightedDigraph

end Papers.arxiv_2410_01863
