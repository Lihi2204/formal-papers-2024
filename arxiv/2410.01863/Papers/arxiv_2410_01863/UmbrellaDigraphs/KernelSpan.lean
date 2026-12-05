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

public import Papers.arxiv_2410_01863.UmbrellaDigraphs.Basic

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Eigenspace Bases and Positive Eigenvectors for Augmented Umbrella Digraphs

Establishes linear independence and full `ρ(W)`-eigenspace span of the canonical right and left
eigenvector families `WeightedDigraph.rightBasicEigenvector` and
`WeightedDigraph.leftBasicEigenvector`, together with the positivity characterization for umbrella
digraphs (`thr:2` items 2–3 and `thr:3` items 2–3 of `2024-FCT-arxiv.tex`).

## Main declarations

* Linear independence and full kernel span:
  `WeightedDigraph.linearIndependent_rightBasicEigenvector`,
  `WeightedDigraph.linearIndependent_leftBasicEigenvector`,
  `WeightedDigraph.span_rightBasicEigenvector_eq_ker`,
  `WeightedDigraph.span_leftBasicEigenvector_eq_ker`.
* Umbrella positivity characterization:
  `WeightedDigraph.exists_basicClass_hasAccess_of_isUmbrella`,
  `WeightedDigraph.forall_pos_sum_smul_rightBasicEigenvector_iff`.
-/

public section

open Filter Matrix Topology
open scoped BigOperators

namespace Papers.arxiv_2410_01863

namespace WeightedDigraph

section KernelSpan

variable {V : Type*}

private theorem sum_split_compl' [Fintype V] (S : Set V) [Fintype S] [Fintype (Sᶜ : Set V)]
    (f : V → ℝ) :
    (∑ x : V, f x) = (∑ x : S, f x.1) + ∑ x : (Sᶜ : Set V), f x.1 := by
  classical
  rw [← Fintype.sum_equiv (Equiv.Set.sumCompl S) _ f (fun _ ↦ rfl), Fintype.sum_sum_type]
  simp [Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr]

private theorem mem_of_hasAccess_between_basic [Fintype V] {W : WeightedDigraph V}
    {D : Set V} (hD : W.IsBasicClass D) {a b x : V} (ha : a ∈ D) (hb : b ∈ D)
    (hax : W.HasAccess a x) (hxb : W.HasAccess x b) : x ∈ D := by
  have hacc := ((W.isBasicClass_def D).mp hD).1
  have hba : W.HasAccess b a :=
    ((W.communicates_def a b).mp ((W.mem_accessClass_iff a b).mp
      (hacc.eq_accessClass ha ▸ hb))).2
  rw [hacc.eq_accessClass ha, mem_accessClass_iff, communicates_def]
  exact ⟨hax, hxb.trans hba⟩

private theorem not_hasAccess_basic_nonBasic_basic' [Fintype V] {W : WeightedDigraph V}
    (haug : W.IsAugmentedUmbrella) {D₁ D₂ : Set V} (hD₁ : W.IsBasicClass D₁)
    (hD₂ : W.IsBasicClass D₂) {a t b : V} (ha : a ∈ D₁) (ht : t ∈ W.nonBasicComplement)
    (hb : b ∈ D₂) (hat : W.HasAccess a t) (htb : W.HasAccess t b) : False := by
  have hDeq : D₁ = D₂ := ((W.isAugmentedUmbrella_def).mp haug).2 D₁ D₂ hD₁ hD₂
    ((W.classAccess_def D₁ D₂).mpr ⟨a, ha, b, hb, hat.trans htb⟩)
  subst hDeq
  exact (W.mem_nonBasicComplement_iff t).mp ht
    ⟨D₁, hD₁, mem_of_hasAccess_between_basic hD₁ ha hb hat htb⟩

private theorem weight_eq_zero_of_basic_ne' [Fintype V] {W : WeightedDigraph V}
    (haug : W.IsAugmentedUmbrella) {D₁ D₂ : Set V} (hD₁ : W.IsBasicClass D₁)
    (hD₂ : W.IsBasicClass D₂) (hne : D₁ ≠ D₂) {a b : V} (ha : a ∈ D₁) (hb : b ∈ D₂) :
    W.weight a b = 0 := by
  refine le_antisymm (not_lt.mp fun hpos ↦ hne ?_) (W.weight_nonneg a b)
  exact ((W.isAugmentedUmbrella_def).mp haug).2 D₁ D₂ hD₁ hD₂
    ((W.classAccess_def D₁ D₂).mpr ⟨a, ha, b, hb,
      W.hasAccess_of_edge ((W.edge_iff a b).mpr hpos)⟩)

private theorem eq_zero_of_subdigraph_mulVec_eq [Fintype V]
    {W : WeightedDigraph V} {S : Set V} [Fintype S]
    (hSρ : (W.subdigraph S).spectralRadius < W.spectralRadius)
    {u : S → ℝ} (hu : (W.subdigraph S).adjMatrix *ᵥ u = W.spectralRadius • u) : u = 0 := by
  classical
  by_contra hu0
  let uℂ : S → ℂ := fun x ↦ (u x : ℂ)
  have huℂ0 : uℂ ≠ 0 := fun h ↦ hu0 (funext fun x ↦ Complex.ofReal_injective (congrFun h x))
  have hAuℂ : ((W.subdigraph S).adjMatrix.map Complex.ofReal) *ᵥ uℂ =
      (W.spectralRadius : ℂ) • uℂ := by
    ext x
    have hx := congrArg Complex.ofReal (congrFun hu x)
    simpa [uℂ, Matrix.mulVec, dotProduct, Complex.ofReal_sum] using hx
  have hspec : (W.spectralRadius : ℂ) ∈
      spectrum ℂ ((W.subdigraph S).adjMatrix.map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨uℂ, huℂ0, hAuℂ⟩
  have hle : (‖(W.spectralRadius : ℂ)‖₊ : ENNReal) ≤
      _root_.spectralRadius ℂ ((W.subdigraph S).adjMatrix.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun z
      (_ : z ∈ spectrum ℂ ((W.subdigraph S).adjMatrix.map Complex.ofReal)) ↦ (‖z‖₊ : ENNReal))
      (W.spectralRadius : ℂ) hspec
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot, ← spectralRadius_def] at hle
  have hnn : (‖(W.spectralRadius : ℂ)‖₊ : ENNReal) = ENNReal.ofReal W.spectralRadius := by
    rw [ENNReal.ofReal_eq_coe_nnreal W.spectralRadius_nonneg]
    congr 1; ext; simp [Real.norm_of_nonneg W.spectralRadius_nonneg]
  have hle_real := (ENNReal.ofReal_le_ofReal_iff (W.subdigraph S).spectralRadius_nonneg).mp
    (hnn ▸ hle)
  linarith

private theorem eq_zero_of_vecMul_subdigraph_eq [Fintype V]
    {W : WeightedDigraph V} {S : Set V} [Fintype S]
    (hSρ : (W.subdigraph S).spectralRadius < W.spectralRadius)
    {u : S → ℝ} (hu : u ᵥ* (W.subdigraph S).adjMatrix = W.spectralRadius • u) : u = 0 := by
  classical
  by_contra hu0
  let uℂ : S → ℂ := fun x ↦ (u x : ℂ)
  have huℂ0 : uℂ ≠ 0 := fun h ↦ hu0 (funext fun x ↦ Complex.ofReal_injective (congrFun h x))
  have hAu : (W.subdigraph S).adjMatrixᵀ *ᵥ u = W.spectralRadius • u := by
    rwa [Matrix.mulVec_transpose]
  have hAuℂ : (((W.subdigraph S).adjMatrix.map Complex.ofReal)ᵀ) *ᵥ uℂ =
      (W.spectralRadius : ℂ) • uℂ := by
    ext x
    have hx := congrArg Complex.ofReal (congrFun hAu x)
    simpa [uℂ, Matrix.mulVec, dotProduct, Complex.ofReal_sum] using hx
  have hspec : (W.spectralRadius : ℂ) ∈
      spectrum ℂ (((W.subdigraph S).adjMatrix.map Complex.ofReal)ᵀ) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨uℂ, huℂ0, hAuℂ⟩
  have hle : (‖(W.spectralRadius : ℂ)‖₊ : ENNReal) ≤
      _root_.spectralRadius ℂ (((W.subdigraph S).adjMatrix.map Complex.ofReal)ᵀ) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun z
      (_ : z ∈ spectrum ℂ (((W.subdigraph S).adjMatrix.map Complex.ofReal)ᵀ)) ↦ (‖z‖₊ : ENNReal))
      (W.spectralRadius : ℂ) hspec
  rw [Matrix.spectralRadius_transpose, ← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot,
    ← spectralRadius_def] at hle
  have hnn : (‖(W.spectralRadius : ℂ)‖₊ : ENNReal) = ENNReal.ofReal W.spectralRadius := by
    rw [ENNReal.ofReal_eq_coe_nnreal W.spectralRadius_nonneg]
    congr 1; ext; simp [Real.norm_of_nonneg W.spectralRadius_nonneg]
  have hle_real := (ENNReal.ofReal_le_ofReal_iff (W.subdigraph S).spectralRadius_nonneg).mp
    (hnn ▸ hle)
  linarith

theorem linearIndependent_rightBasicEigenvector [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella) :
    LinearIndependent ℝ
      (fun D : W.basicClassFinset ↦ W.rightBasicEigenvector D.1) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c hc D₀ ↦ ?_
  have hdot : W.leftBasicEigenvector D₀.1 ⬝ᵥ
      (∑ D : W.basicClassFinset, c D • W.rightBasicEigenvector D.1) = 0 := by
    rw [hc, dotProduct_zero]
  rw [dotProduct_sum] at hdot
  have hD₀ : W.IsBasicClass D₀.1 := (W.mem_basicClassFinset_iff D₀.1).mp D₀.2
  have hsingle : (∑ D : W.basicClassFinset,
      W.leftBasicEigenvector D₀.1 ⬝ᵥ (c D • W.rightBasicEigenvector D.1)) = c D₀ := by
    rw [Finset.sum_eq_single D₀]
    · simp [dotProduct_smul, leftBasicEigenvector_dotProduct_rightBasicEigenvector haug hD₀ hD₀]
    · intro D _ hne
      have hD : W.IsBasicClass D.1 := (W.mem_basicClassFinset_iff D.1).mp D.2
      have hne' : D₀.1 ≠ D.1 := fun heq ↦ hne (Subtype.ext heq.symm)
      rw [dotProduct_smul, smul_eq_mul,
        leftBasicEigenvector_dotProduct_rightBasicEigenvector haug hD₀ hD,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ D₀) hmem
  linarith

theorem linearIndependent_leftBasicEigenvector [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella) :
    LinearIndependent ℝ
      (fun D : W.basicClassFinset ↦ W.leftBasicEigenvector D.1) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c hc D₀ ↦ ?_
  have hdot : (∑ D : W.basicClassFinset, c D • W.leftBasicEigenvector D.1) ⬝ᵥ
      W.rightBasicEigenvector D₀.1 = 0 := by
    rw [hc, zero_dotProduct]
  rw [sum_dotProduct] at hdot
  have hD₀ : W.IsBasicClass D₀.1 := (W.mem_basicClassFinset_iff D₀.1).mp D₀.2
  have hsingle : (∑ D : W.basicClassFinset,
      (c D • W.leftBasicEigenvector D.1) ⬝ᵥ W.rightBasicEigenvector D₀.1) = c D₀ := by
    rw [Finset.sum_eq_single D₀]
    · simp [smul_dotProduct, leftBasicEigenvector_dotProduct_rightBasicEigenvector haug hD₀ hD₀]
    · intro D _ hne
      have hD : W.IsBasicClass D.1 := (W.mem_basicClassFinset_iff D.1).mp D.2
      have hne' : D.1 ≠ D₀.1 := fun heq ↦ hne (Subtype.ext heq)
      rw [smul_dotProduct, smul_eq_mul,
        leftBasicEigenvector_dotProduct_rightBasicEigenvector haug hD hD₀,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ D₀) hmem
  linarith

private theorem subdigraph_rightBasicEigenvector_mulVec [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella) {D : Set V} [Fintype D]
    (hD : W.IsBasicClass D) :
    (W.subdigraph D).adjMatrix *ᵥ (fun x : D ↦ W.rightBasicEigenvector D x.1) =
      W.spectralRadius • (fun x : D ↦ W.rightBasicEigenvector D x.1) := by
  classical
  have hρ : 0 < W.spectralRadius := ((W.isAugmentedUmbrella_def).mp haug).1
  ext x
  have hx := congrFun (adjMatrix_mulVec_rightBasicEigenvector haug hD) x.1
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
  rw [sum_split_compl' D] at hx
  have hcompl0 : (∑ y : (Dᶜ : Set V), W.weight x.1 y.1 * W.rightBasicEigenvector D y.1) = 0 :=
    Finset.sum_eq_zero fun y _ ↦ by
      by_cases hw0 : W.weight x.1 y.1 = 0
      · rw [hw0, zero_mul]
      · have hr0 : W.rightBasicEigenvector D y.1 = 0 := by
          refine le_antisymm (not_lt.mp fun hpos ↦ y.2 ?_) (rightBasicEigenvector_nonneg hρ hD y.1)
          obtain ⟨b, hbD, hyb⟩ := (rightBasicEigenvector_pos_iff haug hD y.1).mp hpos
          have hxy := W.hasAccess_of_edge
            ((W.edge_iff x.1 y.1).mpr (lt_of_le_of_ne (W.weight_nonneg x.1 y.1) (Ne.symm hw0)))
          exact mem_of_hasAccess_between_basic hD x.2 hbD hxy hyb
        rw [hr0, mul_zero]
  rw [hcompl0, add_zero] at hx
  simpa [subdigraph_adjMatrix, Matrix.submatrixClass_apply, adjMatrix_apply] using hx

private theorem subdigraph_leftBasicEigenvector_vecMul [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella) {D : Set V} [Fintype D]
    (hD : W.IsBasicClass D) :
    (W.subdigraph D).adjMatrixᵀ *ᵥ (fun y : D ↦ W.leftBasicEigenvector D y.1) =
      W.spectralRadius • (fun y : D ↦ W.leftBasicEigenvector D y.1) := by
  classical
  have hρ : 0 < W.spectralRadius := ((W.isAugmentedUmbrella_def).mp haug).1
  ext y
  have hy := congrFun (leftBasicEigenvector_vecMul_adjMatrix haug hD) y.1
  simp only [Matrix.vecMul, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul] at hy ⊢
  rw [sum_split_compl' D] at hy
  have hcompl0 : (∑ x : (Dᶜ : Set V), W.leftBasicEigenvector D x.1 * W.weight x.1 y.1) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      by_cases hw0 : W.weight x.1 y.1 = 0
      · rw [hw0, mul_zero]
      · have hl0 : W.leftBasicEigenvector D x.1 = 0 := by
          refine le_antisymm (not_lt.mp fun hpos ↦ x.2 ?_) (leftBasicEigenvector_nonneg hρ hD x.1)
          obtain ⟨b, hbD, hbx⟩ := (leftBasicEigenvector_pos_iff haug hD x.1).mp hpos
          have hxy := W.hasAccess_of_edge
            ((W.edge_iff x.1 y.1).mpr (lt_of_le_of_ne (W.weight_nonneg x.1 y.1) (Ne.symm hw0)))
          exact mem_of_hasAccess_between_basic hD hbD y.2 hbx hxy
        rw [hl0, zero_mul]
  rw [hcompl0, add_zero] at hy
  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, subdigraph_adjMatrix,
    Matrix.submatrixClass_apply, adjMatrix_apply, mul_comm] using hy

private theorem exists_isBasicClass_of_not_mem_nonBasicComplement [Fintype V]
    {W : WeightedDigraph V} {x : V} (hx : x ∉ W.nonBasicComplement) :
    ∃ D : Set V, W.IsBasicClass D ∧ x ∈ D := by
  by_contra hno
  exact hx ((W.mem_nonBasicComplement_iff x).mpr hno)

private theorem sum_basicClass_left_mul_right_eq_one [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella) {D : Set V} [Fintype D]
    (hD : W.IsBasicClass D) :
    (∑ x : D, W.leftBasicEigenvector D x.1 * W.rightBasicEigenvector D x.1) = 1 := by
  classical
  have hρ : 0 < W.spectralRadius := ((W.isAugmentedUmbrella_def).mp haug).1
  have hdot := leftBasicEigenvector_dotProduct_rightBasicEigenvector haug hD hD
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), dotProduct, sum_split_compl' D] at hdot
  have hcompl0 : (∑ x : (Dᶜ : Set V),
      W.leftBasicEigenvector D x.1 * W.rightBasicEigenvector D x.1) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      by_cases hl0 : W.leftBasicEigenvector D x.1 = 0
      · rw [hl0, zero_mul]
      · have hr0 : W.rightBasicEigenvector D x.1 = 0 := by
          refine le_antisymm (not_lt.mp fun hrpos ↦ x.2 ?_) (rightBasicEigenvector_nonneg hρ hD x.1)
          have hlpos := lt_of_le_of_ne (leftBasicEigenvector_nonneg hρ hD x.1) (Ne.symm hl0)
          obtain ⟨a, haD, hax⟩ := (leftBasicEigenvector_pos_iff haug hD x.1).mp hlpos
          obtain ⟨b, hbD, hxb⟩ := (rightBasicEigenvector_pos_iff haug hD x.1).mp hrpos
          exact mem_of_hasAccess_between_basic hD haD hbD hax hxb
        rw [hr0, mul_zero]
  rw [hcompl0, add_zero] at hdot
  exact hdot

theorem span_rightBasicEigenvector_eq_ker [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella) :
    Submodule.span ℝ (Set.range fun D : W.basicClassFinset ↦ W.rightBasicEigenvector D.1) =
      LinearMap.ker (W.adjMatrix.toLin' - (W.spectralRadius • (1 : Module.End ℝ (V → ℝ)))) := by
  classical
  have hρ : 0 < W.spectralRadius := ((W.isAugmentedUmbrella_def).mp haug).1
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨D, rfl⟩
    have hD : W.IsBasicClass D.1 := (W.mem_basicClassFinset_iff D.1).mp D.2
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply,
      LinearMap.smul_apply, one_apply_eq_self, adjMatrix_mulVec_rightBasicEigenvector haug hD,
      sub_self]
  · intro u hu
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.smul_apply,
      one_apply_eq_self, sub_eq_zero] at hu
    set proj : V → ℝ := ∑ D : W.basicClassFinset,
      (W.leftBasicEigenvector D.1 ⬝ᵥ u) • W.rightBasicEigenvector D.1
    have hproj_mem : proj ∈ Submodule.span ℝ
        (Set.range fun D : W.basicClassFinset ↦ W.rightBasicEigenvector D.1) :=
      Submodule.sum_mem _ fun D _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, rfl⟩)
    suffices hdiff0 : u - proj = 0 by
      have hu_eq : u = proj := sub_eq_zero.mp hdiff0
      rw [hu_eq]; exact hproj_mem
    set w : V → ℝ := u - proj
    have hw_eig : W.adjMatrix *ᵥ w = W.spectralRadius • w := by
      have hproj_eig : W.adjMatrix *ᵥ proj = W.spectralRadius • proj := by
        simp only [proj, Matrix.mulVec_sum, Matrix.mulVec_smul]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun D _ ↦ ?_
        rw [adjMatrix_mulVec_rightBasicEigenvector haug ((W.mem_basicClassFinset_iff D.1).mp D.2),
          smul_comm]
      rw [Matrix.mulVec_sub, hu, hproj_eig, smul_sub]
    have hw_dot : ∀ D : W.basicClassFinset, W.leftBasicEigenvector D.1 ⬝ᵥ w = 0 := fun D₀ ↦ by
      have hD₀ : W.IsBasicClass D₀.1 := (W.mem_basicClassFinset_iff D₀.1).mp D₀.2
      rw [dotProduct_sub, dotProduct_sum]
      have hsum : (∑ D : W.basicClassFinset, W.leftBasicEigenvector D₀.1 ⬝ᵥ
          ((W.leftBasicEigenvector D.1 ⬝ᵥ u) • W.rightBasicEigenvector D.1)) =
          W.leftBasicEigenvector D₀.1 ⬝ᵥ u := by
        rw [Finset.sum_eq_single D₀]
        · rw [dotProduct_smul, smul_eq_mul,
            leftBasicEigenvector_dotProduct_rightBasicEigenvector haug hD₀ hD₀,
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
        · intro D _ hne
          have hD : W.IsBasicClass D.1 := (W.mem_basicClassFinset_iff D.1).mp D.2
          have hne' : D₀.1 ≠ D.1 := fun heq ↦ hne (Subtype.ext heq.symm)
          rw [dotProduct_smul, smul_eq_mul,
            leftBasicEigenvector_dotProduct_rightBasicEigenvector haug hD₀ hD,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ D₀) hmem
      rw [hsum, sub_self]
    let S : Set V := {x : V | ¬ ∃ D : Set V, W.IsBasicClass D ∧ ∃ b ∈ D, W.HasAccess x b}
    have hS_sub : S ⊆ W.nonBasicComplement := fun x hx ↦
      (W.mem_nonBasicComplement_iff x).mpr fun ⟨D, hD, hxD⟩ ↦
        hx ⟨D, hD, x, hxD, W.hasAccess_refl x⟩
    have hwS_eq : (W.subdigraph S).adjMatrix *ᵥ (fun x : S ↦ w x.1) =
        W.spectralRadius • (fun x : S ↦ w x.1) := by
      ext x
      have hx := congrFun hw_eig x.1
      simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
      rw [sum_split_compl' S] at hx
      have hcompl0 : (∑ y : (Sᶜ : Set V), W.weight x.1 y.1 * w y.1) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by
          have hyS : ∃ D : Set V, W.IsBasicClass D ∧ ∃ b ∈ D, W.HasAccess y.1 b := by
            by_contra hno; exact y.2 hno
          obtain ⟨D, hD, b, hbD, hyb⟩ := hyS
          have hw0 : W.weight x.1 y.1 = 0 := by
            refine le_antisymm (not_lt.mp fun hpos ↦ x.2 ?_) (W.weight_nonneg x.1 y.1)
            exact ⟨D, hD, b, hbD, (W.hasAccess_of_edge ((W.edge_iff x.1 y.1).mpr hpos)).trans hyb⟩
          rw [hw0, zero_mul]
      rw [hcompl0, add_zero] at hx
      simpa [subdigraph_adjMatrix, Matrix.submatrixClass_apply, adjMatrix_apply] using hx
    have hwS : ∀ x ∈ S, w x = 0 := fun x hx ↦ congrFun (eq_zero_of_subdigraph_mulVec_eq
      (spectralRadius_subdigraph_lt_of_subset_nonBasicComplement hρ hS_sub) hwS_eq) ⟨x, hx⟩
    have hwD : ∀ {D : Set V}, W.IsBasicClass D → ∀ x ∈ D, w x = 0 := by
      intro D hD
      have hD_fin : D ∈ W.basicClassFinset := (W.mem_basicClassFinset_iff D).mpr hD
      have hDacc := ((W.isBasicClass_def D).mp hD).1
      let _ : Nonempty D := hDacc.nonempty.to_subtype
      have hDρ : (W.subdigraph D).spectralRadius = W.spectralRadius :=
        ((W.isBasicClass_iff_of_fintype D).mp hD).2
      have hirr : (W.subdigraph D).adjMatrix.IsIrreducible :=
        isIrreducible_subdigraph_of_pos_spectralRadius hDacc (hDρ.symm ▸ hρ)
      have hwD_eig : (W.subdigraph D).adjMatrix *ᵥ (fun x : D ↦ w x.1) =
          W.spectralRadius • (fun x : D ↦ w x.1) := by
        ext x
        have hx := congrFun hw_eig x.1
        simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
        rw [sum_split_compl' D] at hx
        have hcompl0 : (∑ y : (Dᶜ : Set V), W.weight x.1 y.1 * w y.1) = 0 :=
          Finset.sum_eq_zero fun y _ ↦ by
            by_cases hyT : y.1 ∈ W.nonBasicComplement
            · by_cases hyS : y.1 ∈ S
              · rw [hwS y.1 hyS, mul_zero]
              · have hy_notS : ∃ D', W.IsBasicClass D' ∧ ∃ b ∈ D', W.HasAccess y.1 b := by
                  by_contra hno; exact hyS hno
                obtain ⟨D', hD', b, hbD', hyb⟩ := hy_notS
                have hw0 : W.weight x.1 y.1 = 0 := by
                  refine le_antisymm (not_lt.mp fun hpos ↦ ?_) (W.weight_nonneg x.1 y.1)
                  exact not_hasAccess_basic_nonBasic_basic' haug hD hD' x.2 hyT hbD'
                    (W.hasAccess_of_edge ((W.edge_iff x.1 y.1).mpr hpos)) hyb
                rw [hw0, zero_mul]
            · obtain ⟨D', hD', hyD'⟩ := exists_isBasicClass_of_not_mem_nonBasicComplement hyT
              have hne : D ≠ D' := fun heq ↦ y.2 (heq ▸ hyD')
              rw [weight_eq_zero_of_basic_ne' haug hD hD' hne x.2 hyD', zero_mul]
        rw [hcompl0, add_zero] at hx
        simpa [subdigraph_adjMatrix, Matrix.submatrixClass_apply, adjMatrix_apply] using hx
      obtain ⟨c, hc⟩ := hirr.exists_eq_smul_of_mulVec_eq_smul
        (fun x : D ↦ rightBasicEigenvector_pos_of_mem hρ hD x.2)
        (subdigraph_rightBasicEigenvector_mulVec haug hD) hwD_eig
      have hc0 : c = 0 := by
        have hdot0 := hw_dot ⟨D, hD_fin⟩
        rw [dotProduct, sum_split_compl' D] at hdot0
        have hcompl0 : (∑ y : (Dᶜ : Set V), W.leftBasicEigenvector D y.1 * w y.1) = 0 :=
          Finset.sum_eq_zero fun y _ ↦ by
            by_cases hl0 : W.leftBasicEigenvector D y.1 = 0
            · rw [hl0, zero_mul]
            · have hl_pos := lt_of_le_of_ne (leftBasicEigenvector_nonneg hρ hD y.1) (Ne.symm hl0)
              obtain ⟨b, hbD, hby⟩ := (leftBasicEigenvector_pos_iff haug hD y.1).mp hl_pos
              have hyS : y.1 ∈ S := fun ⟨D', hD', b', hb'D', hyb'⟩ ↦ by
                have hDeq := ((W.isAugmentedUmbrella_def).mp haug).2 D D' hD hD'
                  ((W.classAccess_def D D').mpr ⟨b, hbD, b', hb'D', hby.trans hyb'⟩)
                subst hDeq
                exact y.2 (mem_of_hasAccess_between_basic hD hbD hb'D' hby hyb')
              rw [hwS y.1 hyS, mul_zero]
        rw [hcompl0, add_zero] at hdot0
        have hDsum : (∑ y : D, W.leftBasicEigenvector D y.1 * w y.1) = c := by
          calc (∑ y : D, W.leftBasicEigenvector D y.1 * w y.1)
              = ∑ y : D, W.leftBasicEigenvector D y.1 * (c * W.rightBasicEigenvector D y.1) := by
                  refine Finset.sum_congr rfl fun y _ ↦ ?_
                  rw [show w y.1 = c * W.rightBasicEigenvector D y.1 from congrFun hc y]
            _ = c * ∑ y : D, W.leftBasicEigenvector D y.1 * W.rightBasicEigenvector D y.1 := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring
            _ = c := by rw [sum_basicClass_left_mul_right_eq_one haug hD, mul_one]
        linarith
      intro x hxD
      simpa [hc0] using congrFun hc ⟨x, hxD⟩
    have hwT_eq : (W.subdigraph W.nonBasicComplement).adjMatrix *ᵥ
        (fun x : W.nonBasicComplement ↦ w x.1) =
        W.spectralRadius • (fun x : W.nonBasicComplement ↦ w x.1) := by
      ext x
      have hx := congrFun hw_eig x.1
      simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
      rw [sum_split_compl' W.nonBasicComplement] at hx
      have hcompl0 : (∑ y : (W.nonBasicComplementᶜ : Set V), W.weight x.1 y.1 * w y.1) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by
          obtain ⟨D, hD, hyD⟩ := exists_isBasicClass_of_not_mem_nonBasicComplement y.2
          rw [hwD hD y.1 hyD, mul_zero]
      rw [hcompl0, add_zero] at hx
      simpa [subdigraph_adjMatrix, Matrix.submatrixClass_apply, adjMatrix_apply] using hx
    have hwT := eq_zero_of_subdigraph_mulVec_eq
      (spectralRadius_subdigraph_nonBasicComplement_lt hρ) hwT_eq
    ext x
    by_cases hxT : x ∈ W.nonBasicComplement
    · exact congrFun hwT ⟨x, hxT⟩
    · obtain ⟨D, hD, hxD⟩ := exists_isBasicClass_of_not_mem_nonBasicComplement hxT
      exact hwD hD x hxD

theorem span_leftBasicEigenvector_eq_ker [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella) :
    Submodule.span ℝ (Set.range fun D : W.basicClassFinset ↦ W.leftBasicEigenvector D.1) =
      LinearMap.ker (W.adjMatrixᵀ.toLin' - (W.spectralRadius • (1 : Module.End ℝ (V → ℝ)))) := by
  classical
  have hρ : 0 < W.spectralRadius := ((W.isAugmentedUmbrella_def).mp haug).1
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨D, rfl⟩
    have hD : W.IsBasicClass D.1 := (W.mem_basicClassFinset_iff D.1).mp D.2
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply,
      LinearMap.smul_apply, one_apply_eq_self, Matrix.mulVec_transpose,
      leftBasicEigenvector_vecMul_adjMatrix haug hD, sub_self]
  · intro u hu
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.smul_apply,
      one_apply_eq_self, Matrix.mulVec_transpose, sub_eq_zero] at hu
    set proj : V → ℝ := ∑ D : W.basicClassFinset,
      (u ⬝ᵥ W.rightBasicEigenvector D.1) • W.leftBasicEigenvector D.1
    have hproj_mem : proj ∈ Submodule.span ℝ
        (Set.range fun D : W.basicClassFinset ↦ W.leftBasicEigenvector D.1) :=
      Submodule.sum_mem _ fun D _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, rfl⟩)
    suffices hdiff0 : u - proj = 0 by
      have hu_eq : u = proj := sub_eq_zero.mp hdiff0
      rw [hu_eq]; exact hproj_mem
    set w : V → ℝ := u - proj
    have hw_eig : w ᵥ* W.adjMatrix = W.spectralRadius • w := by
      have hproj_eig : proj ᵥ* W.adjMatrix = W.spectralRadius • proj := by
        rw [← Matrix.mulVec_transpose]
        simp only [proj, Matrix.mulVec_sum, Matrix.mulVec_smul]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun D _ ↦ ?_
        rw [Matrix.mulVec_transpose,
          leftBasicEigenvector_vecMul_adjMatrix haug ((W.mem_basicClassFinset_iff D.1).mp D.2),
          smul_comm]
      rw [Matrix.sub_vecMul, hu, hproj_eig, smul_sub]
    have hw_dot : ∀ D : W.basicClassFinset, w ⬝ᵥ W.rightBasicEigenvector D.1 = 0 := fun D₀ ↦ by
      have hD₀ : W.IsBasicClass D₀.1 := (W.mem_basicClassFinset_iff D₀.1).mp D₀.2
      rw [sub_dotProduct, sum_dotProduct]
      have hsum : (∑ D : W.basicClassFinset,
          ((u ⬝ᵥ W.rightBasicEigenvector D.1) • W.leftBasicEigenvector D.1) ⬝ᵥ
            W.rightBasicEigenvector D₀.1) = u ⬝ᵥ W.rightBasicEigenvector D₀.1 := by
        rw [Finset.sum_eq_single D₀]
        · rw [smul_dotProduct, smul_eq_mul,
            leftBasicEigenvector_dotProduct_rightBasicEigenvector haug hD₀ hD₀,
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
        · intro D _ hne
          have hD : W.IsBasicClass D.1 := (W.mem_basicClassFinset_iff D.1).mp D.2
          have hne' : D.1 ≠ D₀.1 := fun heq ↦ hne (Subtype.ext heq)
          rw [smul_dotProduct, smul_eq_mul,
            leftBasicEigenvector_dotProduct_rightBasicEigenvector haug hD hD₀,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ D₀) hmem
      rw [hsum, sub_self]
    let S' : Set V := {y : V | ¬ ∃ D : Set V, W.IsBasicClass D ∧ ∃ b ∈ D, W.HasAccess b y}
    have hS'_sub : S' ⊆ W.nonBasicComplement := fun y hy ↦
      (W.mem_nonBasicComplement_iff y).mpr fun ⟨D, hD, hyD⟩ ↦
        hy ⟨D, hD, y, hyD, W.hasAccess_refl y⟩
    have hwS'_eq : (fun y : S' ↦ w y.1) ᵥ* (W.subdigraph S').adjMatrix =
        W.spectralRadius • (fun y : S' ↦ w y.1) := by
      ext y
      have hy := congrFun hw_eig y.1
      simp only [Matrix.vecMul, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul] at hy ⊢
      rw [sum_split_compl' S'] at hy
      have hcompl0 : (∑ x : (S'ᶜ : Set V), w x.1 * W.weight x.1 y.1) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          have hxS : ∃ D : Set V, W.IsBasicClass D ∧ ∃ b ∈ D, W.HasAccess b x.1 := by
            by_contra hno; exact x.2 hno
          obtain ⟨D, hD, b, hbD, hbx⟩ := hxS
          have hw0 : W.weight x.1 y.1 = 0 := by
            refine le_antisymm (not_lt.mp fun hpos ↦ y.2 ?_) (W.weight_nonneg x.1 y.1)
            exact ⟨D, hD, b, hbD, hbx.trans (W.hasAccess_of_edge ((W.edge_iff x.1 y.1).mpr hpos))⟩
          rw [hw0, mul_zero]
      rw [hcompl0, add_zero] at hy
      simpa [subdigraph_adjMatrix, Matrix.submatrixClass_apply, adjMatrix_apply] using hy
    have hwS' : ∀ y ∈ S', w y = 0 := fun y hy ↦ congrFun (eq_zero_of_vecMul_subdigraph_eq
      (spectralRadius_subdigraph_lt_of_subset_nonBasicComplement hρ hS'_sub) hwS'_eq) ⟨y, hy⟩
    have hwD : ∀ {D : Set V}, W.IsBasicClass D → ∀ y ∈ D, w y = 0 := by
      intro D hD
      have hD_fin : D ∈ W.basicClassFinset := (W.mem_basicClassFinset_iff D).mpr hD
      have hDacc := ((W.isBasicClass_def D).mp hD).1
      let _ : Nonempty D := hDacc.nonempty.to_subtype
      have hDρ : (W.subdigraph D).spectralRadius = W.spectralRadius :=
        ((W.isBasicClass_iff_of_fintype D).mp hD).2
      have hirr : (W.subdigraph D).adjMatrix.IsIrreducible :=
        isIrreducible_subdigraph_of_pos_spectralRadius hDacc (hDρ.symm ▸ hρ)
      have hwD_w : (W.subdigraph D).adjMatrixᵀ *ᵥ (fun y : D ↦ w y.1) =
          W.spectralRadius • (fun y : D ↦ w y.1) := by
        ext y
        have hy := congrFun hw_eig y.1
        simp only [Matrix.vecMul, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul] at hy ⊢
        rw [sum_split_compl' D] at hy
        have hcompl0 : (∑ x : (Dᶜ : Set V), w x.1 * W.weight x.1 y.1) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by
            by_cases hxT : x.1 ∈ W.nonBasicComplement
            · by_cases hxS : x.1 ∈ S'
              · rw [hwS' x.1 hxS, zero_mul]
              · have hx_notS : ∃ D', W.IsBasicClass D' ∧ ∃ b ∈ D', W.HasAccess b x.1 := by
                  by_contra hno; exact hxS hno
                obtain ⟨D', hD', b, hbD', hbx⟩ := hx_notS
                have hw0' : W.weight x.1 y.1 = 0 := by
                  refine le_antisymm (not_lt.mp fun hpos ↦ ?_) (W.weight_nonneg x.1 y.1)
                  exact not_hasAccess_basic_nonBasic_basic' haug hD' hD hbD' hxT y.2 hbx
                    (W.hasAccess_of_edge ((W.edge_iff x.1 y.1).mpr hpos))
                rw [hw0', mul_zero]
            · obtain ⟨D', hD', hxD'⟩ := exists_isBasicClass_of_not_mem_nonBasicComplement hxT
              have hne : D' ≠ D := fun heq ↦ x.2 (heq ▸ hxD')
              rw [weight_eq_zero_of_basic_ne' haug hD' hD hne hxD' y.2, mul_zero]
        rw [hcompl0, add_zero] at hy
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, subdigraph_adjMatrix,
          Matrix.submatrixClass_apply, adjMatrix_apply, mul_comm] using hy
      obtain ⟨c, hc⟩ := hirr.transpose.exists_eq_smul_of_mulVec_eq_smul
        (fun y : D ↦ leftBasicEigenvector_pos_of_mem hρ hD y.2)
        (subdigraph_leftBasicEigenvector_vecMul haug hD) hwD_w
      have hc0 : c = 0 := by
        have hdot0 := hw_dot ⟨D, hD_fin⟩
        rw [dotProduct, sum_split_compl' D] at hdot0
        have hcompl0 : (∑ x : (Dᶜ : Set V), w x.1 * W.rightBasicEigenvector D x.1) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by
            by_cases hr0 : W.rightBasicEigenvector D x.1 = 0
            · rw [hr0, mul_zero]
            · have hr_pos := lt_of_le_of_ne (rightBasicEigenvector_nonneg hρ hD x.1) (Ne.symm hr0)
              obtain ⟨b, hbD, hxb⟩ := (rightBasicEigenvector_pos_iff haug hD x.1).mp hr_pos
              have hxS : x.1 ∈ S' := fun ⟨D', hD', b', hb'D', hb'x⟩ ↦ by
                have hDeq := ((W.isAugmentedUmbrella_def).mp haug).2 D' D hD' hD
                  ((W.classAccess_def D' D).mpr ⟨b', hb'D', b, hbD, hb'x.trans hxb⟩)
                subst hDeq
                exact x.2 (mem_of_hasAccess_between_basic hD hb'D' hbD hb'x hxb)
              rw [hwS' x.1 hxS, zero_mul]
        rw [hcompl0, add_zero] at hdot0
        have hDsum : (∑ x : D, w x.1 * W.rightBasicEigenvector D x.1) = c := by
          calc (∑ x : D, w x.1 * W.rightBasicEigenvector D x.1)
              = ∑ x : D, (c * W.leftBasicEigenvector D x.1) * W.rightBasicEigenvector D x.1 := by
                  refine Finset.sum_congr rfl fun x _ ↦ ?_
                  rw [show w x.1 = c * W.leftBasicEigenvector D x.1 from congrFun hc x]
            _ = c * ∑ x : D, W.leftBasicEigenvector D x.1 * W.rightBasicEigenvector D x.1 := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
            _ = c := by rw [sum_basicClass_left_mul_right_eq_one haug hD, mul_one]
        linarith
      intro y hyD
      simpa [hc0] using congrFun hc ⟨y, hyD⟩
    have hwT_eq : (fun y : W.nonBasicComplement ↦ w y.1) ᵥ*
        (W.subdigraph W.nonBasicComplement).adjMatrix =
        W.spectralRadius • (fun y : W.nonBasicComplement ↦ w y.1) := by
      ext y
      have hy := congrFun hw_eig y.1
      simp only [Matrix.vecMul, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul] at hy ⊢
      rw [sum_split_compl' W.nonBasicComplement] at hy
      have hcompl0 : (∑ x : (W.nonBasicComplementᶜ : Set V), w x.1 * W.weight x.1 y.1) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          obtain ⟨D, hD, hxD⟩ := exists_isBasicClass_of_not_mem_nonBasicComplement x.2
          rw [hwD hD x.1 hxD, zero_mul]
      rw [hcompl0, add_zero] at hy
      simpa [subdigraph_adjMatrix, Matrix.submatrixClass_apply, adjMatrix_apply] using hy
    have hwT := eq_zero_of_vecMul_subdigraph_eq
      (spectralRadius_subdigraph_nonBasicComplement_lt hρ) hwT_eq
    ext y
    by_cases hyT : y ∈ W.nonBasicComplement
    · exact congrFun hwT ⟨y, hyT⟩
    · obtain ⟨D, hD, hyD⟩ := exists_isBasicClass_of_not_mem_nonBasicComplement hyT
      exact hwD hD y hyD

private theorem exists_isFinalClass_accessible' [Finite V] (W : WeightedDigraph V) (x : V) :
    ∃ D : Set V, W.IsFinalClass D ∧ ∃ b ∈ D, W.HasAccess x b := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S : Finset V := (W.accessibleVertices x).toFinset
  have hS : S.Nonempty := ⟨x, Set.mem_toFinset.mpr (W.self_mem_accessibleVertices x)⟩
  obtain ⟨z, hzS, hmin⟩ := Finset.exists_min_image S
    (fun v : V ↦ (W.accessibleVertices v).toFinset.card) hS
  have hxz : W.HasAccess x z := by simpa [S] using hzS
  refine ⟨W.accessClass z, isFinalClass_iff_isFinalSet.mpr ⟨W.isAccessClass_accessClass z,
    (isFinalSet_def _ _).mpr fun a ha y hay ↦ ?_⟩, z, W.mem_accessClass_self z, hxz⟩
  have hza : W.HasAccess z a := ((communicates_def W z a).mp ((mem_accessClass_iff W z a).mp ha)).1
  have hzy : W.HasAccess z y := hza.trans hay
  have hyS : y ∈ S := Set.mem_toFinset.mpr ((W.mem_accessibleVertices_iff x y).mpr (hxz.trans hzy))
  have hsub : (W.accessibleVertices y).toFinset ⊆ (W.accessibleVertices z).toFinset := fun w hw ↦ by
    simp only [Set.mem_toFinset, mem_accessibleVertices_iff] at hw ⊢; exact hzy.trans hw
  have heq := Finset.eq_of_subset_of_card_le hsub (hmin y hyS)
  have hzmem : z ∈ (W.accessibleVertices y).toFinset := by
    rw [heq, Set.mem_toFinset, mem_accessibleVertices_iff]; exact W.hasAccess_refl z
  rw [Set.mem_toFinset, mem_accessibleVertices_iff] at hzmem
  exact (mem_accessClass_iff W z y).mpr ((communicates_def W z y).mpr ⟨hzy, hzmem⟩)

theorem exists_basicClass_hasAccess_of_isUmbrella [Fintype V] {W : WeightedDigraph V}
    (hW : W.IsUmbrella) (x : V) :
    ∃ D ∈ W.basicClassFinset, ∃ b ∈ D, W.HasAccess x b := by
  obtain ⟨D, hDfin, b, hbD, hxb⟩ := exists_isFinalClass_accessible' W x
  have hD : W.IsBasicClass D := (((W.isUmbrella_def).mp hW).2 D).mpr hDfin
  exact ⟨D, (W.mem_basicClassFinset_iff D).mpr hD, b, hbD, hxb⟩

theorem forall_pos_sum_smul_rightBasicEigenvector_iff [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hW : W.IsUmbrella) (α : W.basicClassFinset → ℝ) :
    (∀ x : V, 0 < (∑ D : W.basicClassFinset, α D • W.rightBasicEigenvector D.1) x) ↔
      ∀ D : W.basicClassFinset, 0 < α D := by
  classical
  have haug : W.IsAugmentedUmbrella := hW.isAugmentedUmbrella
  have hρ : 0 < W.spectralRadius := ((W.isUmbrella_def).mp hW).1
  constructor
  · intro hpos D₀
    have hD₀ : W.IsBasicClass D₀.1 := (W.mem_basicClassFinset_iff D₀.1).mp D₀.2
    obtain ⟨x, hxD₀⟩ := ((W.isBasicClass_def D₀.1).mp hD₀).1.nonempty
    have hx := hpos x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx
    rw [Finset.sum_eq_single D₀] at hx
    · exact pos_of_mul_pos_left hx (rightBasicEigenvector_pos_of_mem hρ hD₀ hxD₀).le
    · intro D _ hne
      have hD : W.IsBasicClass D.1 := (W.mem_basicClassFinset_iff D.1).mp D.2
      have hne' : D₀.1 ≠ D.1 := fun heq ↦ hne (Subtype.ext heq.symm)
      rw [rightBasicEigenvector_eq_zero_of_mem_basic hρ hD hD₀ hne' hxD₀, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ D₀) hmem
  · intro hα x
    obtain ⟨D₀, hD₀_fin, b, hbD₀, hxb⟩ := exists_basicClass_hasAccess_of_isUmbrella hW x
    have hD₀ : W.IsBasicClass D₀ := (W.mem_basicClassFinset_iff D₀).mp hD₀_fin
    have hpos₀ : 0 < α ⟨D₀, hD₀_fin⟩ * W.rightBasicEigenvector D₀ x :=
      mul_pos (hα ⟨D₀, hD₀_fin⟩) ((rightBasicEigenvector_pos_iff haug hD₀ x).mpr ⟨b, hbD₀, hxb⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine lt_of_lt_of_le hpos₀ (Finset.single_le_sum
      (f := fun D : W.basicClassFinset ↦ α D * W.rightBasicEigenvector D.1 x)
      (fun D _ ↦ mul_nonneg (hα D).le
        (rightBasicEigenvector_nonneg hρ ((W.mem_basicClassFinset_iff D.1).mp D.2) x))
      (Finset.mem_univ (⟨D₀, hD₀_fin⟩ : W.basicClassFinset)))

end KernelSpan

end WeightedDigraph

end Papers.arxiv_2410_01863
