/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Kakol, Arkady Leiderman, "On the
   product of Weak Asplund locally convex spaces", arXiv:2412.10221,
   https://arxiv.org/abs/2412.10221v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.Asplund.OpenSurjectionFactor
public import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
public import PaperLib.Analysis.SequenceSpace.UnilateralShift.Basic
public import PaperLib.Topology.Baire.SigmaProduct
public import Papers.arxiv_2412_10221.Equivalence

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Products of Weak Asplund and Asplund Locally Convex Spaces

This module formalizes Sections 2 and 3 (`\label{Application}` and `\label{Questions}`) of
Jerzy Kąkol and Arkady Leiderman, *"On the product of Weak Asplund locally convex spaces"*
(`arXiv:2412.10221v1`), together with concrete intended-domain witnesses.

## Main declarations

- `prop_1`: $E \times Y$ is $\mathrm{WASP}$ for every separable Baire TVS $E$
  and every separable Fréchet space $Y$.
- `fact_1`, `fact_2`: bounded convex functions on a vector space are constant, and local dense
  $G_\delta$ subsets glue across an open cover of a Baire space.
- `theorem_1`: $E \times \prod_{\alpha \in A} F_\alpha$ is $\mathrm{WASP}$
  for every separable Baire locally convex space $E$ and any family of separable Fréchet spaces.
- `theorem_2`: $\prod_{\alpha \in A} E_\alpha$ is $\mathrm{ASP}$ iff each
  Banach factor $E_\alpha$ is $\mathrm{ASP}$.
- `theorem_map`: Eyland–Sharp open-map factor theorem for Fréchet spaces.
- `SigmaProductLCS`, `prop_P1`, `prop_P2`: counterparts for
  linear $\Sigma$-products of separable Fréchet spaces and Asplund Banach spaces.
- `ProblemProduct1`, `EylandSharpConjecture40`,
  `ProblemProduct2ASP`, `ProblemProduct2WASP`,
  `problemProduct2_of_baireSpace`, `ProblemProduct3ASP`, `ProblemProduct3WASP`,
  `problemProduct3_of_frechet`, and
  `remark_lee_quotient_counterexample`.
-/

namespace Papers.arxiv_2412_10221

public section

open Bornology Filter Function Set Topology
open scoped Pointwise NNReal ENNReal

private lemma exists_open_convex_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {U : Set E} (hUo : IsOpen U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ G : Set E, IsOpen G ∧ Convex ℝ G ∧ x₀ ∈ G ∧ G ⊆ U := by
  have h0 : (fun x : E ↦ x₀ + x) ⁻¹' U ∈ 𝓝 (0 : E) := by
    refine (continuous_const_add x₀).continuousAt.preimage_mem_nhds ?_
    simpa using hUo.mem_nhds hx₀
  rcases (LocallyConvexSpace.convex_open_basis_zero ℝ E).mem_iff.mp h0 with
    ⟨S, ⟨h0S, hSo, hSc⟩, hSU⟩
  refine ⟨(fun x : E ↦ -x₀ + x) ⁻¹' S, hSo.preimage (continuous_const_add (-x₀)),
    fun x hx y hy a b ha hb hab ↦ ?_, by simpa using h0S, fun x hx ↦ ?_⟩
  · have h1 : -x₀ + (a • x + b • y) = a • (-x₀ + x) + b • (-x₀ + y) := by
      calc -x₀ + (a • x + b • y) = (a + b) • (-x₀) + (a • x + b • y) := by rw [hab, one_smul]
        _ = a • (-x₀ + x) + b • (-x₀ + y) := by rw [add_smul, smul_add, smul_add]; abel
    change -x₀ + (a • x + b • y) ∈ S
    rw [h1]
    exact hSc hx hy ha hb hab
  · have h2 := hSU hx
    simpa [add_neg_cancel_left] using h2

section ProductTheorems

/-- **Proposition 2.1**: Let $E$ be a separable Baire topological linear space.
Then for every separable Fréchet space $Y$, the product $E \times Y$ is $\mathrm{WASP}$. -/
theorem prop_1 (E Y : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [TopologicalSpace.SeparableSpace E]
    [BaireSpace E] [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y]
    [hY : IsFrechetSpace ℝ Y] [TopologicalSpace.SeparableSpace Y] :
    IsWeakAsplundTVS (E × Y) := by
  have := hY.isUniformAddGroup
  have : TopologicalSpace.IsCompletelyPseudoMetrizableSpace Y :=
    hY.isCompletelyMetrizableSpace.toIsCompletelyPseudoMetrizableSpace
  have : BaireSpace (E × Y) := BaireSpace.prod_of_completelyPseudoMetrizable
  exact IsWeakAsplundTVS.of_separableSpace_baireSpace (E × Y)

/-- **Fact 1 (Section 2, proof of Theorem 2.2)**: Every bounded convex real-valued function on a
real vector space is constant. -/
theorem fact_1 {X : Type*} [AddCommGroup X] [Module ℝ X] {f : X → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hbdd : Bornology.IsBounded (Set.range f)) :
    ∀ x y : X, f x = f y :=
  hf.eq_const_of_isBounded hbdd

/-- **Fact 2 (Section 2, proof of Theorem 2.2; Fabian 1997, Proposition 1.3.2)**: Let $Z$ be a
Baire topological space, $\mathcal{U}$ an open cover of $Z$, and $\Omega \subseteq Z$ such that
for every $U \in \mathcal{U}$, $U \cap \Omega$ contains a dense $G_\delta$ subset of $U$. Then
$\Omega$ contains a dense $G_\delta$ subset of $Z$. -/
theorem fact_2 {Z : Type*} [TopologicalSpace Z] [BaireSpace Z]
    (𝒰 : Set (Set Z)) (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cov : ⋃₀ 𝒰 = Set.univ)
    (Ω : Set Z)
    (hloc : ∀ U ∈ 𝒰, ∃ G : Set U, IsGδ G ∧ Dense G ∧ (Subtype.val '' G) ⊆ U ∩ Ω) :
    ∃ G : Set Z, IsGδ G ∧ Dense G ∧ G ⊆ Ω :=
  exists_isGδ_dense_subset_of_open_cover h𝒰_open h𝒰_cov fun U hU ↦
    let ⟨G, hGδ, hGd, hGsub⟩ := hloc U hU
    ⟨G, hGδ, hGd, fun x hx ↦ (hGsub ⟨x, hx, rfl⟩).2⟩

/-- **Theorem 2.2**: Let $E$ be a separable Baire locally convex space and
let $Y = \prod_{\alpha \in A} F_\alpha$ be the Cartesian product of any family of separable
Fréchet spaces. Then the product $E \times Y$ is $\mathrm{WASP}$. -/
theorem theorem_1 (E : Type*) {A : Type*} (F : A → Type*)
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    [BaireSpace E]
    [∀ α, AddCommGroup (F α)] [∀ α, Module ℝ (F α)] [∀ α, UniformSpace (F α)]
    [∀ α, IsFrechetSpace ℝ (F α)] [∀ α, TopologicalSpace.SeparableSpace (F α)] :
    IsWeakAsplundLCS (E × ∀ α, F α) := by
  classical
  have : ∀ α, IsUniformAddGroup (F α) := fun α ↦
    (‹∀ α, IsFrechetSpace ℝ (F α)› α).isUniformAddGroup
  have : ∀ α, LocallyConvexSpace ℝ (F α) := fun _ ↦
    IsFrechetSpace.locallyConvexSpace (𝕜 := ℝ)
  have hF_cpm : ∀ α, TopologicalSpace.IsCompletelyPseudoMetrizableSpace (F α) := fun α ↦
    (‹∀ α, IsFrechetSpace ℝ (F α)›
      α).isCompletelyMetrizableSpace.toIsCompletelyPseudoMetrizableSpace
  have hZ_baire : BaireSpace (E × ∀ α, F α) := BaireSpace.prod_pi_of_completelyPseudoMetrizable
  refine isWeakAsplundTVS_iff_forall_univ.mpr fun f hf_cont hf_conv ↦ ?_
  let Z := E × ∀ α, F α
  let Ω : Set Z := {z : Z | TVSGateauxDifferentiableAt ℝ f z}
  refine exists_isGδ_dense_subset_of_forall_exists_open (Ω := Ω) fun z₀ ↦ ?_
  have hf_at : ContinuousAt f z₀ := hf_cont.continuousAt
  have hfb : {y : ℝ | |y - f z₀| < 1} ∈ 𝓝 (f z₀) := by
    simpa [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds (f z₀) zero_lt_one
  obtain ⟨W, hW_sub, hW_open, hz₀W⟩ := mem_nhds_iff.mp (hf_at.preimage_mem_nhds hfb)
  obtain ⟨G₀, U_prod, hG₀_open, hU_prod_open, hz₀G₀, hz₀U_prod, hGU_sub⟩ :=
    isOpen_prod_iff.mp hW_open z₀.1 z₀.2 hz₀W
  obtain ⟨G, hG_open, hG_conv, hz₀G, hGG₀⟩ := exists_open_convex_subset hG₀_open hz₀G₀
  obtain ⟨S, u₀, hu₀, hSu₀⟩ := isOpen_pi_iff.mp hU_prod_open z₀.2 hz₀U_prod
  have hconv_u : ∀ i : A, ∃ u_i : Set (F i), i ∈ S →
      IsOpen u_i ∧ Convex ℝ u_i ∧ z₀.2 i ∈ u_i ∧ u_i ⊆ u₀ i := fun i ↦ by
    by_cases hi : i ∈ S
    · obtain ⟨u_i, h1, h2, h3, h4⟩ := exists_open_convex_subset (hu₀ i hi).1 (hu₀ i hi).2
      exact ⟨u_i, fun _ ↦ ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨Set.univ, fun h ↦ (hi h).elim⟩
  choose u hu_spec using hconv_u
  let DS : Set (E × ∀ i : S, F i.1) :=
    {w | w.1 ∈ G ∧ ∀ i : S, w.2 i ∈ u i.1}
  have hDS_eq : DS = (Prod.fst ⁻¹' G) ∩ (Prod.snd ⁻¹' Set.pi Set.univ fun i : S ↦ u i.1) :=
    Set.ext fun w ↦ by simp [DS]
  have hDS_open : IsOpen DS :=
    hDS_eq ▸ (hG_open.preimage continuous_fst).inter
      ((isOpen_set_pi finite_univ fun (i : S) _ ↦ (hu_spec i.1 i.2).1).preimage continuous_snd)
  have hDS_conv : Convex ℝ DS := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦
    ⟨hG_conv hw₁.1 hw₂.1 ha hb hab,
     fun i ↦ (hu_spec i.1 i.2).2.1 (hw₁.2 i) (hw₂.2 i) ha hb hab⟩
  let πS : Z →L[ℝ] E × ∀ i : S, F i.1 :=
    { toFun := fun z ↦ (z.1, fun i ↦ z.2 i.1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_fst.prodMk
        (continuous_pi fun i ↦ (continuous_apply i.1).comp continuous_snd) }
  let σS : (E × ∀ i : S, F i.1) →L[ℝ] Z :=
    { toFun := fun w ↦ (w.1, fun α ↦ if hα : α ∈ S then w.2 ⟨α, hα⟩ else 0)
      map_add' := fun w₁ w₂ ↦ Prod.ext rfl (funext fun α ↦ by
        change (if hα : α ∈ S then w₁.2 ⟨α, hα⟩ + w₂.2 ⟨α, hα⟩ else (0 : F α)) =
          (if hα : α ∈ S then w₁.2 ⟨α, hα⟩ else (0 : F α)) +
            (if hα : α ∈ S then w₂.2 ⟨α, hα⟩ else (0 : F α))
        split_ifs <;> simp)
      map_smul' := fun c w ↦ Prod.ext rfl (funext fun α ↦ by
        change (if hα : α ∈ S then c • w.2 ⟨α, hα⟩ else (0 : F α)) =
          c • (if hα : α ∈ S then w.2 ⟨α, hα⟩ else (0 : F α))
        split_ifs <;> simp)
      cont := continuous_fst.prodMk (continuous_pi fun α ↦ by
        split_ifs with hα
        · exact (continuous_apply (⟨α, hα⟩ : S)).comp continuous_snd
        · exact continuous_const) }
  let Tail := ∀ j : {j : A // j ∉ S}, F j.1
  let τS : Tail → Z := fun t ↦ (0, fun α ↦ if hα : α ∈ S then 0 else t ⟨α, hα⟩)
  have hτS_cont : Continuous τS := continuous_const.prodMk (continuous_pi fun α ↦ by
    split_ifs with hα
    · exact continuous_const
    · exact continuous_apply (⟨α, hα⟩ : {j // j ∉ S}))
  let Cyl : Set Z := πS ⁻¹' DS
  have hCyl_open : IsOpen Cyl := hDS_open.preimage πS.continuous
  have hz₀_Cyl : z₀ ∈ Cyl := ⟨hz₀G, fun i ↦ (hu_spec i.1 i.2).2.2.1⟩
  have hCyl_W : Cyl ⊆ W := fun z hz ↦
    hGU_sub ⟨hGG₀ hz.1, hSu₀ fun α hα ↦ (hu_spec α hα).2.2.2 (hz.2 ⟨α, hα⟩)⟩
  have hσ_mem : ∀ w ∈ DS, σS w ∈ Cyl := fun w hw ↦
    ⟨hw.1, fun i : S ↦ by simpa [πS, σS, i.2] using hw.2 i⟩
  have hfact : EqOn (fun z ↦ f (σS (πS z))) f Cyl := fun z hz ↦ by
    let merge : Tail → Z := fun t ↦ (z.1, fun α ↦ if hα : α ∈ S then z.2 α else t ⟨α, hα⟩)
    have hm_Cyl : ∀ t, merge t ∈ Cyl := fun t ↦
      ⟨hz.1, fun i : S ↦ by simpa [πS, merge, i.2] using hz.2 i⟩
    have hg_conv : ConvexOn ℝ Set.univ (fun t : Tail ↦ f (merge t)) :=
      ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ by
        have hcomb : merge (a • t₁ + b • t₂) = a • merge t₁ + b • merge t₂ :=
          Prod.ext
            (by change z.1 = a • z.1 + b • z.1; rw [← add_smul, hab, one_smul])
            (funext fun α ↦ by
              change (if hα : α ∈ S then z.2 α else a • t₁ ⟨α, hα⟩ + b • t₂ ⟨α, hα⟩) =
                a • (if hα : α ∈ S then z.2 α else t₁ ⟨α, hα⟩) +
                b • (if hα : α ∈ S then z.2 α else t₂ ⟨α, hα⟩)
              split_ifs with hα
              · rw [← add_smul, hab, one_smul]
              · rfl)
        simpa only [smul_eq_mul, hcomb] using hf_conv.2 (mem_univ _) (mem_univ _) ha hb hab⟩
    have hg_bdd : Bornology.IsBounded (Set.range fun t : Tail ↦ f (merge t)) :=
      (Metric.isBounded_ball (x := f z₀) (r := 1)).subset <|
        forall_mem_range.mpr fun t ↦ by
          simpa [Metric.mem_ball, Real.dist_eq] using hW_sub (hCyl_W (hm_Cyl t))
    have hconst := fact_1 hg_conv hg_bdd 0 (fun j ↦ z.2 j.1)
    have hm0 : merge 0 = σS (πS z) := Prod.ext rfl (funext fun _ ↦ rfl)
    have hmz : merge (fun j ↦ z.2 j.1) = z :=
      Prod.ext rfl (funext fun _ ↦ by dsimp [merge]; split_ifs <;> rfl)
    simpa only [hm0, hmz] using hconst
  have : IsFrechetSpace ℝ (∀ i : S, F i.1) := IsFrechetSpace.pi
  have : IsWeakAsplundTVS (E × ∀ i : S, F i.1) := prop_1 E (∀ i : S, F i.1)
  obtain ⟨GS, hGSδ, hGSd, hGS⟩ := IsWeakAsplundTVS.exists_dense_isGδ_tvsGateauxDifferentiableAt
    hDS_open ⟨πS z₀, hz₀_Cyl⟩ hDS_conv
    (hf_cont.comp σS.continuous).continuousOn
    ((hf_conv.comp_linearMap σS.toLinearMap).subset (fun _ _ ↦ mem_univ _) hDS_conv)
  let eCyl : Cyl ≃ₜ DS × Tail :=
    { toFun := fun z ↦ (⟨πS z.1, z.2⟩, fun j ↦ z.1.2 j.1)
      invFun := fun p ↦
        ⟨σS p.1.1 + τS p.2,
          ⟨by change p.1.1.1 + 0 ∈ G; rw [add_zero]; exact p.1.2.1,
           fun i ↦ by
             change (if hα : i.1 ∈ S then p.1.1.2 ⟨i.1, hα⟩ else 0) +
               (if hα : i.1 ∈ S then 0 else p.2 ⟨i.1, hα⟩) ∈ u i.1
             simp [i.2, p.1.2.2 i]⟩⟩
      left_inv := fun z ↦ Subtype.ext <| Prod.ext
        (by change z.1.1 + 0 = z.1.1; exact add_zero _)
        (funext fun α ↦ by
          change (if hα : α ∈ S then z.1.2 α else 0) +
            (if hα : α ∈ S then 0 else z.1.2 α) = z.1.2 α
          split_ifs <;> simp)
      right_inv := fun ⟨w, t⟩ ↦ Prod.ext
        (Subtype.ext <| Prod.ext
          (by change w.1.1 + 0 = w.1.1; exact add_zero _)
          (funext fun i : S ↦ by
            change (if hα : i.1 ∈ S then w.1.2 ⟨i.1, hα⟩ else 0) +
              (if hα : i.1 ∈ S then 0 else t ⟨i.1, hα⟩) = w.1.2 i
            simp [i.2]))
        (funext fun j : {j : A // j ∉ S} ↦ by
          change (if hα : j.1 ∈ S then w.1.2 ⟨j.1, hα⟩ else 0) +
            (if hα : j.1 ∈ S then 0 else t ⟨j.1, hα⟩) = t j
          simp [j.2])
      continuous_toFun :=
        ((πS.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_pi fun j ↦
            (continuous_apply j.1).comp (continuous_snd.comp continuous_subtype_val))
      continuous_invFun := Continuous.subtype_mk
        ((σS.continuous.comp (continuous_subtype_val.comp continuous_fst)).add
          (hτS_cont.comp continuous_snd)) _ }
  let πCyl : Cyl → DS := Prod.fst ∘ eCyl
  refine ⟨Cyl, hCyl_open, hz₀_Cyl, πCyl ⁻¹' GS,
    hGSδ.preimage (continuous_fst.comp eCyl.continuous),
    hGSd.preimage (isOpenMap_fst.comp eCyl.isOpenMap), fun y hy ↦ ?_⟩
  exact ((hGS (πCyl y) hy).comp_continuousLinearMap πS).congr_of_isOpen hfact hCyl_open y.2

/-- **Theorem 2.3**: Let $\{E_\alpha : \alpha \in A\}$ be any family of
Banach spaces. Then the product $Y = \prod_{\alpha \in A} E_\alpha$ is an $\mathrm{ASP}$ locally
convex space if and only if each $E_\alpha$ is $\mathrm{ASP}$. -/
theorem theorem_2 {A : Type*} (E : A → Type*)
    [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)] [∀ α, CompleteSpace (E α)] :
    IsAsplundLCS (∀ α, E α) ↔ ∀ α, IsAsplundLCS (E α) := by
  classical
  refine ⟨fun hpi β ↦ ?_, fun hE ↦ IsAsplundTVS.pi_of_banach⟩
  let πβ : (∀ α, E α) →L[ℝ] E β := ContinuousLinearMap.proj β
  have hcov : πβ.IsBoundCovering := fun B hB ↦ by
    refine ⟨Pi.single β '' B, ?_,
      fun y hy ↦ ⟨Pi.single β y, mem_image_of_mem _ hy, Pi.single_eq_same β y⟩⟩
    rw [Bornology.isVonNBounded_pi_iff]
    intro α
    by_cases hα : α = β
    · subst hα
      refine hB.subset ?_
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa using hy
    · refine (Bornology.isVonNBounded_singleton (0 : E α)).subset ?_
      rintro _ ⟨_, ⟨y, _, rfl⟩, rfl⟩
      simp [Pi.single_eq_of_ne hα]
  refine IsAsplundTVS.of_isAsplundSpace <|
    VariationalAnalysis.isAsplundSpace_of_forall_continuous_seminorm_exists_differentiableAt
      fun q hq ↦ ?_
  let p : Seminorm ℝ (∀ α, E α) := q.comp πβ.toLinearMap
  have hp_cont : Continuous p := hq.comp πβ.continuous
  obtain ⟨G, -, hGd, hG⟩ := (isAsplundTVS_iff_forall_univ.mp hpi p hp_cont p.convexOn_univ)
  obtain ⟨x₀, -, hx₀⟩ := hGd.inter_open_nonempty univ isOpen_univ ⟨0, mem_univ 0⟩
  have hdiff_β : BornDifferentiableAt ℝ q (πβ x₀) :=
    (bornDifferentiableAt_comp_iff_of_isBoundCovering (isOpenMap_eval β)
      (Function.surjective_eval β) hcov).mp (hG x₀ hx₀)
  exact ⟨πβ x₀, bornDifferentiableAt_iff_differentiableAt.mp hdiff_β⟩

/-- **Theorem 2.4 (`\label{theorem_map}`, Eyland–Sharp 1991, Theorem 1.3)**: Let $X$ be a Fréchet
space, $Y$ a regular real topological linear space, and $T : X \to Y$ a continuous, linear, open,
and surjective mapping.
(1) If $X$ is $\mathrm{WASP}$, then so is $Y$.
(2) If $T$ is also bound covering and $X$ is $\mathrm{ASP}$, then so is $Y$. -/
theorem theorem_map {X Y : Type*} [AddCommGroup X] [Module ℝ X] [UniformSpace X]
    [IsFrechetSpace ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]
    (T : X →L[ℝ] Y) (hopen : IsOpenMap T) (hsurj : Function.Surjective T) :
    (IsWeakAsplundTVS X → IsWeakAsplundTVS Y) ∧
      (T.IsBoundCovering → IsAsplundTVS X → IsAsplundTVS Y) :=
  ⟨fun _ ↦ IsWeakAsplundTVS.of_frechet_isOpenMap_surjective T hopen hsurj,
   fun hcov _ ↦ IsAsplundTVS.of_frechet_isOpenMap_surjective_isBoundCovering T hopen hsurj hcov⟩

/-- The linear $\Sigma$-product of a family $\{E_\alpha : \alpha \in A\}$ of locally convex
spaces with base point $0$, consisting of all $x \in \prod_{\alpha \in A} E_\alpha$ with
countable support $\{ \alpha \in A : x_\alpha \ne 0 \}$, endowed with the induced locally convex
topology. -/
abbrev SigmaProductLCS {A : Type*} (E : A → Type*)
    [∀ α, AddCommMonoid (E α)] [∀ α, Module ℝ (E α)] : Submodule ℝ (∀ α, E α) :=
  Submodule.sigmaProduct ℝ E

/-- **Proposition 2.5**: Let $E$ be a separable Baire locally convex space and let
$Y = \Sigma_{\alpha \in A} F_\alpha$ be the $\Sigma$-product of any family of separable Fréchet
spaces. Then the product $E \times Y$ is $\mathrm{WASP}$. -/
theorem prop_P1 (E : Type*) {A : Type*} (F : A → Type*)
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    [BaireSpace E]
    [∀ α, AddCommGroup (F α)] [∀ α, Module ℝ (F α)] [∀ α, UniformSpace (F α)]
    [∀ α, IsFrechetSpace ℝ (F α)] [∀ α, TopologicalSpace.SeparableSpace (F α)] :
    IsWeakAsplundLCS (E × SigmaProductLCS F) := by
  classical
  have : ∀ α, IsUniformAddGroup (F α) := fun α ↦
    (‹∀ α, IsFrechetSpace ℝ (F α)› α).isUniformAddGroup
  have : ∀ α, LocallyConvexSpace ℝ (F α) := fun _ ↦ IsFrechetSpace.locallyConvexSpace (𝕜 := ℝ)
  have hF_cpm : ∀ α, TopologicalSpace.IsCompletelyPseudoMetrizableSpace (F α) := fun α ↦
    (‹∀ α, IsFrechetSpace ℝ (F α)›
      α).isCompletelyMetrizableSpace.toIsCompletelyPseudoMetrizableSpace
  have hZ_baire : BaireSpace (E × SigmaProductLCS F) :=
    Submodule.baireSpace_prod_sigmaProduct_of_completelyPseudoMetrizable
  refine isWeakAsplundTVS_iff_forall_univ.mpr fun f hf_cont hf_conv ↦ ?_
  let Y := SigmaProductLCS F
  let Z := E × Y
  let Ω : Set Z := {z : Z | TVSGateauxDifferentiableAt ℝ f z}
  refine exists_isGδ_dense_subset_of_forall_exists_open (Ω := Ω) fun z₀ ↦ ?_
  have hf_at : ContinuousAt f z₀ := hf_cont.continuousAt
  have hfb : {y : ℝ | |y - f z₀| < 1} ∈ 𝓝 (f z₀) := by
    simpa [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds (f z₀) zero_lt_one
  obtain ⟨W, hW_sub, hW_open, hz₀W⟩ := mem_nhds_iff.mp (hf_at.preimage_mem_nhds hfb)
  obtain ⟨G₀, U_sig, hG₀_open, hU_sig_open, hz₀G₀, hz₀U_sig, hGU_sub⟩ :=
    isOpen_prod_iff.mp hW_open z₀.1 z₀.2 hz₀W
  obtain ⟨G, hG_open, hG_conv, hz₀G, hGG₀⟩ := exists_open_convex_subset hG₀_open hz₀G₀
  obtain ⟨U_prod, hU_prod_open, hU_eq⟩ := isOpen_induced_iff.mp hU_sig_open
  have hz₀U_prod : (z₀.2 : ∀ α, F α) ∈ U_prod := (Set.ext_iff.mp hU_eq z₀.2).mpr hz₀U_sig
  obtain ⟨S, u₀, hu₀, hSu₀⟩ := isOpen_pi_iff.mp hU_prod_open (z₀.2 : ∀ α, F α) hz₀U_prod
  have hconv_u : ∀ i : A, ∃ u_i : Set (F i), i ∈ S →
      IsOpen u_i ∧ Convex ℝ u_i ∧ (z₀.2 : ∀ α, F α) i ∈ u_i ∧ u_i ⊆ u₀ i := fun i ↦ by
    by_cases hi : i ∈ S
    · obtain ⟨u_i, h1, h2, h3, h4⟩ := exists_open_convex_subset (hu₀ i hi).1 (hu₀ i hi).2
      exact ⟨u_i, fun _ ↦ ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨Set.univ, fun h ↦ (hi h).elim⟩
  choose u hu_spec using hconv_u
  let DS : Set (E × ∀ i : S, F i.1) :=
    {w | w.1 ∈ G ∧ ∀ i : S, w.2 i ∈ u i.1}
  have hDS_open : IsOpen DS := by
    have heq : DS = (Prod.fst ⁻¹' G) ∩ (Prod.snd ⁻¹' Set.pi Set.univ fun i : S ↦ u i.1) :=
      Set.ext fun w ↦ by simp [DS]
    exact heq ▸ (hG_open.preimage continuous_fst).inter
      ((isOpen_set_pi finite_univ fun (i : S) _ ↦ (hu_spec i.1 i.2).1).preimage continuous_snd)
  have hDS_conv : Convex ℝ DS := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦
    ⟨hG_conv hw₁.1 hw₂.1 ha hb hab,
     fun i ↦ (hu_spec i.1 i.2).2.1 (hw₁.2 i) (hw₂.2 i) ha hb hab⟩
  let πS : Z →L[ℝ] E × ∀ i : S, F i.1 :=
    (ContinuousLinearMap.id ℝ E).prodMap
      (ContinuousLinearMap.pi fun i : S ↦ Submodule.sigmaProductProj ℝ F i.1)
  have hσ_mem_sig : ∀ w : ∀ i : S, F i.1,
      (fun α ↦ if hα : α ∈ S then w ⟨α, hα⟩ else 0) ∈ Y := fun w ↦
    S.countable_toSet.mono fun α hα ↦ by
      dsimp only [Set.mem_ofPred_eq] at hα
      split_ifs at hα with hS
      · exact hS
      · exact (hα rfl).elim
  let σS : (E × ∀ i : S, F i.1) →L[ℝ] Z :=
    { toFun := fun w ↦ (w.1, ⟨fun α ↦ if hα : α ∈ S then w.2 ⟨α, hα⟩ else 0, hσ_mem_sig w.2⟩)
      map_add' := fun w₁ w₂ ↦ Prod.ext rfl (Subtype.ext <| funext fun α ↦ by
        change (if hα : α ∈ S then w₁.2 ⟨α, hα⟩ + w₂.2 ⟨α, hα⟩ else (0 : F α)) =
          (if hα : α ∈ S then w₁.2 ⟨α, hα⟩ else (0 : F α)) +
            (if hα : α ∈ S then w₂.2 ⟨α, hα⟩ else (0 : F α))
        split_ifs <;> simp)
      map_smul' := fun c w ↦ Prod.ext rfl (Subtype.ext <| funext fun α ↦ by
        change (if hα : α ∈ S then c • w.2 ⟨α, hα⟩ else (0 : F α)) =
          c • (if hα : α ∈ S then w.2 ⟨α, hα⟩ else (0 : F α))
        split_ifs <;> simp)
      cont := continuous_fst.prodMk (Continuous.subtype_mk (continuous_pi fun α ↦ by
        split_ifs with hα
        · exact (continuous_apply (⟨α, hα⟩ : S)).comp continuous_snd
        · exact continuous_const) _) }
  let Tail := SigmaProductLCS (fun j : {j : A // j ∉ S} ↦ F j.1)
  have hτ_mem_sig : ∀ t : Tail,
      (fun α ↦ if hα : α ∈ S then 0 else t.1 ⟨α, hα⟩) ∈ Y := fun t ↦
    (t.2.image Subtype.val).mono fun α hα ↦ by
      dsimp only [Set.mem_ofPred_eq] at hα
      split_ifs at hα with hS
      · exact (hα rfl).elim
      · exact ⟨⟨α, hS⟩, hα, rfl⟩
  let τS : Tail → Z := fun t ↦
    (0, ⟨fun α ↦ if hα : α ∈ S then 0 else t.1 ⟨α, hα⟩, hτ_mem_sig t⟩)
  have hτS_cont : Continuous τS := continuous_const.prodMk (Continuous.subtype_mk
    (continuous_pi fun α ↦ by
      split_ifs with hα
      · exact continuous_const
      · exact (continuous_apply (⟨α, hα⟩ : {j // j ∉ S})).comp continuous_subtype_val) _)
  let Cyl : Set Z := πS ⁻¹' DS
  have hCyl_open : IsOpen Cyl := hDS_open.preimage πS.continuous
  have hz₀_Cyl : z₀ ∈ Cyl := ⟨hz₀G, fun i ↦ (hu_spec i.1 i.2).2.2.1⟩
  have hCyl_W : Cyl ⊆ W := fun z hz ↦
    hGU_sub ⟨hGG₀ hz.1, (Set.ext_iff.mp hU_eq z.2).mp
      (hSu₀ fun α hα ↦ (hu_spec α hα).2.2.2 (hz.2 ⟨α, hα⟩))⟩
  have hfact : EqOn (fun z ↦ f (σS (πS z))) f Cyl := fun z hz ↦ by
    let merge : Tail → Z := fun t ↦
      (z.1, ⟨fun α ↦ if hα : α ∈ S then (z.2 : ∀ β, F β) α else t.1 ⟨α, hα⟩,
        (z.2.2.union (t.2.image Subtype.val)).mono fun α hα ↦ by
          dsimp only [Set.mem_ofPred_eq] at hα
          split_ifs at hα with hS
          · exact Or.inl hα
          · exact Or.inr ⟨⟨α, hS⟩, hα, rfl⟩⟩)
    have hm_Cyl : ∀ t, merge t ∈ Cyl := fun t ↦
      ⟨hz.1, fun i : S ↦ by
        change (if hα : i.1 ∈ S then (z.2 : ∀ β, F β) i.1 else t.1 ⟨i.1, hα⟩) ∈ u i.1
        rw [dite_eq_left i.2]
        exact hz.2 i⟩
    have hg_conv : ConvexOn ℝ Set.univ (fun t : Tail ↦ f (merge t)) :=
      ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ by
        have hcomb : merge (a • t₁ + b • t₂) = a • merge t₁ + b • merge t₂ :=
          Prod.ext
            (by change z.1 = a • z.1 + b • z.1; rw [← add_smul, hab, one_smul])
            (Subtype.ext <| funext fun α ↦ by
              change (if hα : α ∈ S then (z.2 : ∀ β, F β) α
                else a • t₁.1 ⟨α, hα⟩ + b • t₂.1 ⟨α, hα⟩) =
                a • (if hα : α ∈ S then (z.2 : ∀ β, F β) α else t₁.1 ⟨α, hα⟩) +
                b • (if hα : α ∈ S then (z.2 : ∀ β, F β) α else t₂.1 ⟨α, hα⟩)
              split_ifs with hα
              · rw [← add_smul, hab, one_smul]
              · rfl)
        simpa only [smul_eq_mul, hcomb] using hf_conv.2 (mem_univ _) (mem_univ _) ha hb hab⟩
    have hg_bdd : Bornology.IsBounded (Set.range fun t : Tail ↦ f (merge t)) :=
      (Metric.isBounded_ball (x := f z₀) (r := 1)).subset <|
        forall_mem_range.mpr fun t ↦ by
          simpa [Metric.mem_ball, Real.dist_eq] using hW_sub (hCyl_W (hm_Cyl t))
    let tailProj : Tail :=
      ⟨fun j ↦ (z.2 : ∀ α, F α) j.1, z.2.2.preimage (hf := Subtype.val_injective)⟩
    have hconst := fact_1 hg_conv hg_bdd 0 tailProj
    have hm0 : merge 0 = σS (πS z) := Prod.ext rfl (Subtype.ext <| funext fun _ ↦ rfl)
    have hmz : merge tailProj = z :=
      Prod.ext rfl (Subtype.ext <| funext fun α ↦ by
        change (if hα : α ∈ S then (z.2 : ∀ β, F β) α else (z.2 : ∀ β, F β) α) = _
        split_ifs <;> rfl)
    simpa only [hm0, hmz] using hconst
  have : IsFrechetSpace ℝ (∀ i : S, F i.1) := IsFrechetSpace.pi
  have : IsWeakAsplundTVS (E × ∀ i : S, F i.1) := prop_1 E (∀ i : S, F i.1)
  obtain ⟨GS, hGSδ, hGSd, hGS⟩ := IsWeakAsplundTVS.exists_dense_isGδ_tvsGateauxDifferentiableAt
    hDS_open ⟨πS z₀, hz₀_Cyl⟩ hDS_conv
    (hf_cont.comp σS.continuous).continuousOn
    ((hf_conv.comp_linearMap σS.toLinearMap).subset (fun _ _ ↦ mem_univ _) hDS_conv)
  let eCyl : Cyl ≃ₜ DS × Tail :=
    { toFun := fun z ↦
        (⟨πS z.1, z.2⟩, ⟨fun j ↦ (z.1.2 : ∀ α, F α) j.1,
          z.1.2.2.preimage (hf := Subtype.val_injective)⟩)
      invFun := fun p ↦
        ⟨σS p.1.1 + τS p.2,
          ⟨by change p.1.1.1 + 0 ∈ G; rw [add_zero]; exact p.1.2.1,
           fun i : S ↦ by
             change (if hα : i.1 ∈ S then p.1.1.2 ⟨i.1, hα⟩ else 0) +
               (if hα : i.1 ∈ S then 0 else p.2.1 ⟨i.1, hα⟩) ∈ u i.1
             simp [i.2, p.1.2.2 i]⟩⟩
      left_inv := fun z ↦ Subtype.ext <| Prod.ext
        (by change z.1.1 + 0 = z.1.1; exact add_zero _)
        (Subtype.ext <| funext fun α ↦ by
          change (if hα : α ∈ S then (z.1.2 : ∀ β, F β) α else 0) +
            (if hα : α ∈ S then 0 else (z.1.2 : ∀ β, F β) α) = (z.1.2 : ∀ β, F β) α
          split_ifs <;> simp)
      right_inv := fun ⟨w, t⟩ ↦ Prod.ext
        (Subtype.ext <| Prod.ext
          (by change w.1.1 + 0 = w.1.1; exact add_zero _)
          (funext fun i : S ↦ by
            change (if hα : i.1 ∈ S then w.1.2 ⟨i.1, hα⟩ else 0) +
              (if hα : i.1 ∈ S then 0 else t.1 ⟨i.1, hα⟩) = w.1.2 i
            simp [i.2]))
        (Subtype.ext <| funext fun j : {j : A // j ∉ S} ↦ by
          change (if hα : j.1 ∈ S then w.1.2 ⟨j.1, hα⟩ else 0) +
            (if hα : j.1 ∈ S then 0 else t.1 ⟨j.1, hα⟩) = t.1 j
          simp [j.2])
      continuous_toFun :=
        ((πS.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
          (Continuous.subtype_mk (continuous_pi fun j ↦
            (continuous_apply j.1).comp
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))) _)
      continuous_invFun := Continuous.subtype_mk
        ((σS.continuous.comp (continuous_subtype_val.comp continuous_fst)).add
          (hτS_cont.comp continuous_snd)) _ }
  let πCyl : Cyl → DS := Prod.fst ∘ eCyl
  refine ⟨Cyl, hCyl_open, hz₀_Cyl, πCyl ⁻¹' GS,
    hGSδ.preimage (continuous_fst.comp eCyl.continuous),
    hGSd.preimage (isOpenMap_fst.comp eCyl.isOpenMap), fun y hy ↦ ?_⟩
  exact ((hGS (πCyl y) hy).comp_continuousLinearMap πS).congr_of_isOpen hfact hCyl_open y.2

/-- **Proposition 2.6**: Let $\{E_\alpha : \alpha \in A\}$ be any family of
Banach spaces. Then the $\Sigma$-product $Y = \Sigma_{\alpha \in A} E_\alpha$ is an
$\mathrm{ASP}$ locally convex space if and only if each $E_\alpha$ is $\mathrm{ASP}$. -/
theorem prop_P2 {A : Type*} (E : A → Type*)
    [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)] [∀ α, CompleteSpace (E α)] :
    IsAsplundLCS (SigmaProductLCS E) ↔ ∀ α, IsAsplundLCS (E α) := by
  classical
  constructor
  · intro hsig β
    let πβ : SigmaProductLCS E →L[ℝ] E β := Submodule.sigmaProductProj ℝ E β
    have hcov : πβ.IsBoundCovering := fun B hB ↦ by
      obtain ⟨B', hB', hB'_eq⟩ := Submodule.exists_isVonNBounded_sigmaProduct_image_proj_eq hB
      exact ⟨B', hB', hB'_eq.symm.subset⟩
    refine IsAsplundTVS.of_isAsplundSpace <|
      VariationalAnalysis.isAsplundSpace_of_forall_continuous_seminorm_exists_differentiableAt
        fun q hq ↦ ?_
    let p : Seminorm ℝ (SigmaProductLCS E) := q.comp πβ.toLinearMap
    have hp_cont : Continuous p := hq.comp πβ.continuous
    obtain ⟨G, -, hGd, hG⟩ := (isAsplundTVS_iff_forall_univ.mp hsig p hp_cont p.convexOn_univ)
    obtain ⟨y₀, -, hy₀⟩ := hGd.inter_open_nonempty univ isOpen_univ ⟨0, mem_univ 0⟩
    have hdiff_β : BornDifferentiableAt ℝ q (πβ y₀) :=
      (bornDifferentiableAt_comp_iff_of_isBoundCovering
        (Submodule.isOpenMap_sigmaProductProj (R := ℝ) (E := E) β)
        (Submodule.surjective_sigmaProductProj (R := ℝ) (E := E) β) hcov).mp (hG y₀ hy₀)
    exact ⟨πβ y₀, bornDifferentiableAt_iff_differentiableAt.mp hdiff_β⟩
  · intro hE
    have hY_baire : BaireSpace (SigmaProductLCS E) := inferInstance
    refine isAsplundTVS_iff_forall_univ.mpr fun f hf_cont hf_conv ↦ ?_
    let Y := SigmaProductLCS E
    let Ω : Set Y := {y : Y | BornDifferentiableAt ℝ f y}
    refine exists_isGδ_dense_subset_of_forall_exists_open (Ω := Ω) fun y₀ ↦ ?_
    have hf_at : ContinuousAt f y₀ := hf_cont.continuousAt
    have hfb : {r : ℝ | |r - f y₀| < 1} ∈ 𝓝 (f y₀) := by
      simpa [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds (f y₀) zero_lt_one
    obtain ⟨W, hW_sub, hW_open, hy₀W⟩ := mem_nhds_iff.mp (hf_at.preimage_mem_nhds hfb)
    obtain ⟨U_prod, hU_prod_open, hU_eq⟩ := isOpen_induced_iff.mp hW_open
    have hy₀U_prod : (y₀ : ∀ α, E α) ∈ U_prod := (Set.ext_iff.mp hU_eq y₀).mpr hy₀W
    obtain ⟨S, u, hu, hSu⟩ := isOpen_pi_iff.mp hU_prod_open (y₀ : ∀ α, E α) hy₀U_prod
    have hball : ∀ i : A, ∃ r > 0, (i ∈ S → Metric.ball (y₀.1 i) r ⊆ u i) := fun i ↦ by
      by_cases hi : i ∈ S
      · obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.mp (hu i hi).1 (y₀.1 i) (hu i hi).2
        exact ⟨r, hr, fun _ ↦ hru⟩
      · exact ⟨1, zero_lt_one, fun h ↦ (hi h).elim⟩
    choose r hr_pos hr_sub using hball
    let DS : Set (∀ i : S, E i.1) := {w | ∀ i : S, w i ∈ Metric.ball (y₀.1 i.1) (r i.1)}
    have hDS_open : IsOpen DS := by
      have heq : DS = Set.pi Set.univ fun i : S ↦ Metric.ball (y₀.1 i.1) (r i.1) :=
        Set.ext fun w ↦ by simp [DS]
      exact heq ▸ isOpen_set_pi finite_univ fun (i : S) _ ↦ Metric.isOpen_ball
    have hDS_conv : Convex ℝ DS := fun w₁ hw₁ w₂ hw₂ a b ha hb hab i ↦
      (convex_ball (y₀.1 i.1) (r i.1)) (hw₁ i) (hw₂ i) ha hb hab
    let πS : Y →L[ℝ] ∀ i : S, E i.1 :=
      ContinuousLinearMap.pi fun i : S ↦ Submodule.sigmaProductProj ℝ E i.1
    have hσ_mem_sig : ∀ w : ∀ i : S, E i.1,
        (fun α ↦ if hα : α ∈ S then w ⟨α, hα⟩ else 0) ∈ Y := fun w ↦
      S.countable_toSet.mono fun α hα ↦ by
        dsimp only [Set.mem_ofPred_eq] at hα
        split_ifs at hα with hS
        · exact hS
        · exact (hα rfl).elim
    let σS : (∀ i : S, E i.1) →L[ℝ] Y :=
      { toFun := fun w ↦ ⟨fun α ↦ if hα : α ∈ S then w ⟨α, hα⟩ else 0, hσ_mem_sig w⟩
        map_add' := fun w₁ w₂ ↦ Subtype.ext <| funext fun α ↦ by
          change (if hα : α ∈ S then (w₁ ⟨α, hα⟩ : E α) + w₂ ⟨α, hα⟩ else (0 : E α)) =
            (if hα : α ∈ S then w₁ ⟨α, hα⟩ else (0 : E α)) +
              (if hα : α ∈ S then w₂ ⟨α, hα⟩ else (0 : E α))
          split_ifs <;> simp
        map_smul' := fun c w ↦ Subtype.ext <| funext fun α ↦ by
          change (if hα : α ∈ S then c • (w ⟨α, hα⟩ : E α) else (0 : E α)) =
            c • (if hα : α ∈ S then w ⟨α, hα⟩ else (0 : E α))
          split_ifs <;> simp
        cont := Continuous.subtype_mk (continuous_pi fun α ↦ by
          split_ifs with hα
          · exact continuous_apply (⟨α, hα⟩ : S)
          · exact continuous_const) _ }
    let Tail := SigmaProductLCS (fun j : {j : A // j ∉ S} ↦ E j.1)
    have hτ_mem_sig : ∀ t : Tail,
        (fun α ↦ if hα : α ∈ S then 0 else t.1 ⟨α, hα⟩) ∈ Y := fun t ↦
      (t.2.image Subtype.val).mono fun α hα ↦ by
        dsimp only [Set.mem_ofPred_eq] at hα
        split_ifs at hα with hS
        · exact (hα rfl).elim
        · exact ⟨⟨α, hS⟩, hα, rfl⟩
    let τS : Tail → Y := fun t ↦
      ⟨fun α ↦ if hα : α ∈ S then 0 else t.1 ⟨α, hα⟩, hτ_mem_sig t⟩
    have hτS_cont : Continuous τS := Continuous.subtype_mk
      (continuous_pi fun α ↦ by
        split_ifs with hα
        · exact continuous_const
        · exact (continuous_apply (⟨α, hα⟩ : {j // j ∉ S})).comp continuous_subtype_val) _
    let Cyl : Set Y := πS ⁻¹' DS
    have hCyl_open : IsOpen Cyl := hDS_open.preimage πS.continuous
    have hy₀_Cyl : y₀ ∈ Cyl := fun i : S ↦ Metric.mem_ball_self (hr_pos i.1)
    have hCyl_W : Cyl ⊆ W := fun y hy ↦
      (Set.ext_iff.mp hU_eq y).mp (hSu fun α hα ↦ hr_sub α hα (hy ⟨α, hα⟩))
    have hfact : EqOn (fun y ↦ f (σS (πS y))) f Cyl := fun y hy ↦ by
      let merge : Tail → Y := fun t ↦
        ⟨fun α ↦ if hα : α ∈ S then (y : ∀ β, E β) α else t.1 ⟨α, hα⟩,
          (y.2.union (t.2.image Subtype.val)).mono fun α hα ↦ by
            dsimp only [Set.mem_ofPred_eq] at hα
            split_ifs at hα with hS
            · exact Or.inl hα
            · exact Or.inr ⟨⟨α, hS⟩, hα, rfl⟩⟩
      have hm_Cyl : ∀ t : Tail, merge t ∈ Cyl := fun t i ↦ by
        change (if hα : i.1 ∈ S then (y : ∀ β, E β) i.1 else t.1 ⟨i.1, hα⟩) ∈
          Metric.ball (y₀.1 i.1) (r i.1)
        simp only [i.2, ↓reduceDIte]
        exact hy i
      have hg_conv : ConvexOn ℝ Set.univ (fun t : Tail ↦ f (merge t)) :=
        ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ by
          have hcomb : merge (a • t₁ + b • t₂) = a • merge t₁ + b • merge t₂ :=
            Subtype.ext <| funext fun α ↦ by
              change (if hα : α ∈ S then (y : ∀ β, E β) α
                else a • t₁.1 ⟨α, hα⟩ + b • t₂.1 ⟨α, hα⟩) =
                a • (if hα : α ∈ S then (y : ∀ β, E β) α else t₁.1 ⟨α, hα⟩) +
                b • (if hα : α ∈ S then (y : ∀ β, E β) α else t₂.1 ⟨α, hα⟩)
              split_ifs with hα
              · rw [← add_smul, hab, one_smul]
              · rfl
          simpa only [smul_eq_mul, hcomb] using hf_conv.2 (mem_univ _) (mem_univ _) ha hb hab⟩
      have hg_bdd : Bornology.IsBounded (Set.range fun t : Tail ↦ f (merge t)) :=
        (Metric.isBounded_ball (x := f y₀) (r := 1)).subset <|
          forall_mem_range.mpr fun t ↦ by
            simpa [Metric.mem_ball, Real.dist_eq] using hW_sub (hCyl_W (hm_Cyl t))
      let tailProj : Tail :=
        ⟨fun j ↦ (y : ∀ α, E α) j.1, y.2.preimage (hf := Subtype.val_injective)⟩
      have hconst := fact_1 hg_conv hg_bdd 0 tailProj
      have hm0 : merge 0 = σS (πS y) := Subtype.ext <| funext fun _ ↦ rfl
      have hmy : merge tailProj = y :=
        Subtype.ext <| funext fun α ↦ by
          change (if hα : α ∈ S then (y : ∀ β, E β) α else (y : ∀ β, E β) α) = _
          split_ifs <;> rfl
      simpa only [hm0, hmy] using hconst
    have : IsAsplundTVS (∀ i : S, E i.1) := IsAsplundTVS.pi_of_finite_banach
    obtain ⟨GS, hGSδ, hGSd, hGS⟩ := IsAsplundTVS.exists_dense_isGδ_bornDifferentiableAt
      hDS_open ⟨πS y₀, hy₀_Cyl⟩ hDS_conv
      (hf_cont.comp σS.continuous).continuousOn
      ((hf_conv.comp_linearMap σS.toLinearMap).subset (fun _ _ ↦ mem_univ _) hDS_conv)
    let eCyl : Cyl ≃ₜ DS × Tail :=
      { toFun := fun y ↦
          (⟨πS y.1, y.2⟩, ⟨fun j ↦ (y.1 : ∀ α, E α) j.1,
            y.1.2.preimage (hf := Subtype.val_injective)⟩)
        invFun := fun p ↦
          ⟨σS p.1.1 + τS p.2, fun i : S ↦ by
            change (if hα : i.1 ∈ S then p.1.1 ⟨i.1, hα⟩ else 0) +
              (if hα : i.1 ∈ S then 0 else p.2.1 ⟨i.1, hα⟩) ∈ Metric.ball (y₀.1 i.1) (r i.1)
            simp [i.2, p.1.2 i]⟩
        left_inv := fun y ↦ Subtype.ext <| Subtype.ext <| funext fun α ↦ by
          change (if hα : α ∈ S then (y.1 : ∀ β, E β) α else 0) +
            (if hα : α ∈ S then 0 else (y.1 : ∀ β, E β) α) = (y.1 : ∀ β, E β) α
          split_ifs <;> simp
        right_inv := fun ⟨w, t⟩ ↦ Prod.ext
          (Subtype.ext <| funext fun i : S ↦ by
            change (if hα : i.1 ∈ S then w.1 ⟨i.1, hα⟩ else 0) +
              (if hα : i.1 ∈ S then 0 else t.1 ⟨i.1, hα⟩) = w.1 i
            simp [i.2])
          (Subtype.ext <| funext fun j : {j : A // j ∉ S} ↦ by
            change (if hα : j.1 ∈ S then w.1 ⟨j.1, hα⟩ else 0) +
              (if hα : j.1 ∈ S then 0 else t.1 ⟨j.1, hα⟩) = t.1 j
            simp [j.2])
        continuous_toFun :=
          ((πS.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
            (Continuous.subtype_mk (continuous_pi fun j ↦
              (continuous_apply j.1).comp
                (continuous_subtype_val.comp continuous_subtype_val)) _)
        continuous_invFun := Continuous.subtype_mk
          ((σS.continuous.comp (continuous_subtype_val.comp continuous_fst)).add
            (hτS_cont.comp continuous_snd)) _ }
    let πCyl : Cyl → DS := Prod.fst ∘ eCyl
    refine ⟨Cyl, hCyl_open, hy₀_Cyl, πCyl ⁻¹' GS,
      hGSδ.preimage (continuous_fst.comp eCyl.continuous),
      hGSd.preimage (isOpenMap_fst.comp eCyl.isOpenMap), fun y hy ↦ ?_⟩
    exact ((hGS (πCyl y) hy).comp_continuousLinearMap πS).congr_of_isOpen hfact hCyl_open y.2

end ProductTheorems

section OpenQuestionsAndRemarks

/-- **Question 3.1**: Let $E$ be a Hausdorff locally convex space.
If $E$ is Asplund, is $E \times \mathbb{R}$ also Asplund? (Open problem.) -/
def ProblemProduct1 : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E],
    IsAsplundLCS E → IsAsplundLCS (E × ℝ)

/-- **Eyland–Sharp Conjecture 4.0 (1992; Section 3, following `\label{problem_product1}`)**:
Let $E$ be a Hausdorff Baire locally convex space. If $E$ is Asplund, is $E \times \mathbb{R}$ also
Asplund? (Open conjecture.) -/
def EylandSharpConjecture40 : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    [BaireSpace E],
    IsAsplundLCS E → IsAsplundLCS (E × ℝ)

/-- A positive answer to Question 3.1 implies Eyland–Sharp Conjecture 4.0. -/
theorem problemProduct1_implies_eylandSharpConjecture40 :
    ProblemProduct1 → EylandSharpConjecture40 :=
  fun h E _ _ _ _ _ _ _ _ hE ↦ h E hE

/-- **Question 3.2, Asplund part**: Let $E$ be a Hausdorff locally
convex space. If $E \times \mathbb{R}$ is Asplund, is $E$ Asplund? (Open in general; known for
Baire locally convex spaces by Eyland–Sharp 1992.) -/
def ProblemProduct2ASP : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E],
    IsAsplundLCS (E × ℝ) → IsAsplundLCS E

/-- **Question 3.2, Weak Asplund part**: Let $E$ be a Hausdorff locally
convex space. If $E \times \mathbb{R}$ is Weak Asplund, is $E$ Weak Asplund? (Open in general;
known for Baire locally convex spaces by Eyland–Sharp 1992.) -/
def ProblemProduct2WASP : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E],
    IsWeakAsplundLCS (E × ℝ) → IsWeakAsplundLCS E

/-- **Positive resolution of Question 3.2 for Baire locally convex spaces (Section 3,
Eyland–Sharp 1992)**: If $E$ is a Baire locally convex space and $E \times \mathbb{R}$ is Asplund
(respectively, Weak Asplund), then $E$ is Asplund (respectively, Weak Asplund). -/
theorem problemProduct2_of_baireSpace (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [BaireSpace E] :
    (IsAsplundLCS (E × ℝ) → IsAsplundLCS E) ∧
      (IsWeakAsplundLCS (E × ℝ) → IsWeakAsplundLCS E) := by
  let inlR : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
  let fstR : E × ℝ →L[ℝ] E := ContinuousLinearMap.fst ℝ E ℝ
  have hku : ∀ {D : Set E} (hDo : IsOpen D) (P : E × ℝ → Prop),
      (∀ (x : E) (r : ℝ), P (x, r) → P (x, 0)) →
      (∃ G' : Set (D ×ˢ (Set.univ : Set ℝ)), IsGδ G' ∧ Dense G' ∧ ∀ p ∈ G', P p.1) →
      ∃ G : Set D, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, P (x.1, 0) := by
    intro D hDo P hshift ⟨G', hG'δ, hG'd, hG'⟩
    have : BaireSpace D := hDo.baireSpace
    obtain ⟨u, hu_open, hG'_eq⟩ := hG'δ.eq_iInter_nat
    obtain ⟨ℬ, hℬ_cnt, -, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis ℝ
    let ℬ₀ : Set (Set ℝ) := {B ∈ ℬ | B.Nonempty}
    have hℬ₀_cnt : ℬ₀.Countable := hℬ_cnt.mono fun _ h ↦ h.1
    let W : ℕ × ℬ₀ → Set D := fun p ↦
      {x : D | ∃ r ∈ p.2.1, (⟨(x.1, r), ⟨x.2, trivial⟩⟩ : D ×ˢ Set.univ) ∈ u p.1}
    have hW_open : ∀ p : ℕ × ℬ₀, IsOpen (W p) := fun p ↦ by
      obtain ⟨U_amb, hU_open, hU_eq⟩ := isOpen_induced_iff.mp (hu_open p.1)
      rw [isOpen_induced_iff]
      refine ⟨Prod.fst '' (U_amb ∩ (D ×ˢ p.2.1)),
        isOpenMap_fst _ (hU_open.inter (hDo.prod (hℬ_basis.isOpen p.2.2.1))), Set.ext fun x ↦ ?_⟩
      simp only [mem_preimage, mem_image, mem_inter_iff, mem_prod, W]
      refine ⟨fun ⟨q, ⟨hpU, hpD, hpB⟩, hpx⟩ ↦ ⟨q.2, hpB,
        (Set.ext_iff.mp hU_eq ⟨(x.1, q.2), ⟨x.2, trivial⟩⟩).mp
          (by rcases q with ⟨q1, q2⟩; cases hpx; exact hpU)⟩,
        fun ⟨r, hrB, hru⟩ ↦ ⟨(x.1, r),
          ⟨(Set.ext_iff.mp hU_eq ⟨(x.1, r), ⟨x.2, trivial⟩⟩).mpr hru, x.2, hrB⟩, rfl⟩⟩
    have hW_dense : ∀ p : ℕ × ℬ₀, Dense (W p) := fun p ↦ by
      rw [dense_iff_inter_open]
      intro O hOo hOne
      obtain ⟨O_amb, hO_open, hO_eq⟩ := isOpen_induced_iff.mp hOo
      obtain ⟨x₀, hx₀O⟩ := hOne
      obtain ⟨r₀, hr₀B⟩ := p.2.2.2
      let Q_amb : Set (E × ℝ) := (O_amb ∩ D) ×ˢ p.2.1
      have hQ_open : IsOpen Q_amb :=
        (hO_open.inter hDo).prod (hℬ_basis.isOpen p.2.2.1)
      have hQ_ne : Q_amb.Nonempty :=
        ⟨(x₀.1, r₀), ⟨(Set.ext_iff.mp hO_eq x₀).mpr hx₀O, x₀.2⟩, hr₀B⟩
      let Q_sub : Set (D ×ˢ (Set.univ : Set ℝ)) := Subtype.val ⁻¹' Q_amb
      have hQ_sub_ne : Q_sub.Nonempty := by
        obtain ⟨q, hqQ⟩ := hQ_ne
        exact ⟨⟨q, ⟨hqQ.1.2, trivial⟩⟩, hqQ⟩
      obtain ⟨z, hzQ, hzu⟩ := (hG'd.mono (hG'_eq ▸ iInter_subset u p.1)).inter_open_nonempty
        Q_sub (hQ_open.preimage continuous_subtype_val) hQ_sub_ne
      refine ⟨⟨z.1.1, z.2.1⟩, ?_, z.1.2, hzQ.2, by simpa using hzu⟩
      exact (Set.ext_iff.mp hO_eq ⟨z.1.1, z.2.1⟩).mp hzQ.1.1
    have hcnt_B : Countable ℬ₀ := hℬ₀_cnt.to_subtype
    refine ⟨⋂ p : ℕ × ℬ₀, W p,
      IsGδ.iInter fun p ↦ (hW_open p).isGδ,
      dense_iInter_of_isOpen hW_open hW_dense,
      fun x hx ↦ ?_⟩
    let S : ℕ → Set ℝ := fun n ↦
      {r : ℝ | (⟨(x.1, r), ⟨x.2, trivial⟩⟩ : D ×ˢ Set.univ) ∈ u n}
    have hS_open : ∀ n, IsOpen (S n) := fun n ↦
      (hu_open n).preimage (Continuous.subtype_mk (continuous_const.prodMk continuous_id) _)
    have hS_dense : ∀ n, Dense (S n) := fun n ↦ by
      rw [hℬ_basis.dense_iff]
      intro B hB hBne
      obtain ⟨r, hrB, hru⟩ := mem_iInter.mp hx (n, ⟨B, hB, hBne⟩)
      exact ⟨r, hrB, hru⟩
    obtain ⟨r, hr⟩ := (dense_iInter_of_isOpen_nat hS_open hS_dense).nonempty
    have hzG' : (⟨(x.1, r), ⟨x.2, trivial⟩⟩ : D ×ˢ Set.univ) ∈ G' := by
      rw [hG'_eq, mem_iInter]
      exact fun n ↦ mem_iInter.mp hr n
    exact hshift x.1 r (hG' _ hzG')
  refine ⟨fun hprod ↦ ⟨fun {D} hDo hDne hDc {f} hf_cont hf_conv ↦ ?_⟩,
    fun hprod ↦ ⟨fun {D} hDo hDne hDc {f} hf_cont hf_conv ↦ ?_⟩⟩
  · have hD_prod_open : IsOpen (D ×ˢ (Set.univ : Set ℝ)) := hDo.prod isOpen_univ
    have hD_prod_ne : (D ×ˢ (Set.univ : Set ℝ)).Nonempty :=
      ⟨(hDne.some, 0), hDne.some_mem, mem_univ 0⟩
    have hD_prod_conv : Convex ℝ (D ×ˢ (Set.univ : Set ℝ)) := hDc.prod convex_univ
    have hf_prod_cont : ContinuousOn (fun q : E × ℝ ↦ f q.1) (D ×ˢ Set.univ) :=
      hf_cont.comp continuousOn_fst mapsTo_fst_prod
    have hf_prod_conv : ConvexOn ℝ (D ×ˢ Set.univ) (fun q : E × ℝ ↦ f q.1) :=
      (hf_conv.comp_linearMap fstR.toLinearMap).subset (fun p hp ↦ hp.1) hD_prod_conv
    have hG' := @IsAsplundTVS.exists_dense_isGδ_bornDifferentiableAt (E × ℝ) _ _ _ hprod
      (D ×ˢ Set.univ) hD_prod_open hD_prod_ne hD_prod_conv
      (fun q : E × ℝ ↦ f q.1) hf_prod_cont hf_prod_conv
    obtain ⟨G, hGδ, hGd, hG⟩ := hku hDo
      (fun p : E × ℝ ↦ BornDifferentiableAt ℝ (fun q : E × ℝ ↦ f q.1) p)
      (fun x r hr ↦ by
        have hpt : (x, r) + -((0 : E), r) = (x, 0) := by
          rw [Prod.neg_mk, Prod.mk_add_mk, neg_zero, add_zero, add_neg_cancel]
        have hpt_back : (x, r) = ((x, r) + -((0 : E), r)) + ((0 : E), r) := by
          rw [Prod.neg_mk, Prod.mk_add_mk, Prod.mk_add_mk, neg_zero, add_zero, add_zero,
            neg_add_cancel_right]
        have hr0 : BornDifferentiableAt ℝ (fun q : E × ℝ ↦ f q.1)
            (((x, r) + -((0 : E), r)) + ((0 : E), r)) :=
          hpt_back ▸ hr
        have hr' : BornDifferentiableAt ℝ (fun q : E × ℝ ↦ f q.1) ((x, r) + -((0 : E), r)) :=
          (hr0.comp_add_right (f := fun q : E × ℝ ↦ f q.1) ((0 : E), r)).congr_of_isOpen
            (fun q _ ↦ by dsimp only; rw [Prod.fst_add, add_zero]) isOpen_univ (mem_univ _)
        exact hpt ▸ hr') hG'
    refine ⟨G, hGδ, hGd, fun x hx ↦ ?_⟩
    exact ((hG x hx).comp_continuousLinearMap inlR).congr_of_isOpen
      (fun _ _ ↦ rfl) isOpen_univ (mem_univ x)
  · have hD_prod_open : IsOpen (D ×ˢ (Set.univ : Set ℝ)) := hDo.prod isOpen_univ
    have hD_prod_ne : (D ×ˢ (Set.univ : Set ℝ)).Nonempty :=
      ⟨(hDne.some, 0), hDne.some_mem, mem_univ 0⟩
    have hD_prod_conv : Convex ℝ (D ×ˢ (Set.univ : Set ℝ)) := hDc.prod convex_univ
    have hf_prod_cont : ContinuousOn (fun q : E × ℝ ↦ f q.1) (D ×ˢ Set.univ) :=
      hf_cont.comp continuousOn_fst mapsTo_fst_prod
    have hf_prod_conv : ConvexOn ℝ (D ×ˢ Set.univ) (fun q : E × ℝ ↦ f q.1) :=
      (hf_conv.comp_linearMap fstR.toLinearMap).subset (fun p hp ↦ hp.1) hD_prod_conv
    have hG' := @IsWeakAsplundTVS.exists_dense_isGδ_tvsGateauxDifferentiableAt (E × ℝ) _ _ _ hprod
      (D ×ˢ Set.univ) hD_prod_open hD_prod_ne hD_prod_conv
      (fun q : E × ℝ ↦ f q.1) hf_prod_cont hf_prod_conv
    obtain ⟨G, hGδ, hGd, hG⟩ := hku hDo
      (fun p : E × ℝ ↦ TVSGateauxDifferentiableAt ℝ (fun q : E × ℝ ↦ f q.1) p)
      (fun x r hr ↦ by
        obtain ⟨L, hL⟩ := hr
        refine ⟨L, fun v ↦ ?_⟩
        have hv := hL v
        rw [hasTVSDirDerivAt_iff_tendsto_inv_smul_sub] at hv ⊢
        exact hv.congr fun t ↦ by simp [Prod.add_def, Prod.smul_def]) hG'
    refine ⟨G, hGδ, hGd, fun x hx ↦ ?_⟩
    exact ((hG x hx).comp_continuousLinearMap inlR).congr_of_isOpen
      (fun _ _ ↦ rfl) isOpen_univ (mem_univ x)

/-- **Question 3.3, Asplund part**: Let $E$ and $F$ be locally convex
spaces. If $E \times F$ is Asplund, is $E$ Asplund? (Open in general; known for Fréchet spaces.) -/
def ProblemProduct3ASP : Prop :=
  ∀ (E F : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F],
    IsAsplundLCS (E × F) → IsAsplundLCS E

/-- **Question 3.3, Weak Asplund part**: Let $E$ and $F$ be locally
convex spaces. If $E \times F$ is Weak Asplund, is $E$ Weak Asplund? (Open in general; known for
Fréchet spaces.) -/
def ProblemProduct3WASP : Prop :=
  ∀ (E F : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F],
    IsWeakAsplundLCS (E × F) → IsWeakAsplundLCS E

/-- **Positive resolution of Question 3.3 for Fréchet spaces (Section 3, via Theorem 2.4
`\label{theorem_map}`)**: If $E$ and $F$ are Fréchet spaces and $E \times F$ is Asplund
(respectively, Weak Asplund), then $E$ is Asplund (respectively, Weak Asplund). -/
theorem problemProduct3_of_frechet (E F : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [hE : IsFrechetSpace ℝ E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [hF : IsFrechetSpace ℝ F] :
    (IsAsplundLCS (E × F) → IsAsplundLCS E) ∧
      (IsWeakAsplundLCS (E × F) → IsWeakAsplundLCS E) := by
  have : IsFrechetSpace ℝ (E × F) := IsFrechetSpace.prod
  have := hE.isUniformAddGroup
  exact ⟨fun _ ↦ (theorem_map (ContinuousLinearMap.fst ℝ E F) isOpenMap_fst
      (fun x ↦ ⟨(x, 0), rfl⟩)).2 (ContinuousLinearMap.isBoundCovering_fst ℝ E F) inferInstance,
    fun _ ↦ (theorem_map (ContinuousLinearMap.fst ℝ E F) isOpenMap_fst
      (fun x ↦ ⟨(x, 0), rfl⟩)).1 inferInstance⟩

/-- **Remark 3.4 (`\label{remark}`, counterexample to the quotient dual-separability claim in
Wu–Wang–Cheng–Lee 1996, Theorem 7.1)**: Let $E = \mathbb{N} \to_0 \mathbb{R}$ endowed with its
finest locally convex topology. Then $E$ is a Hausdorff locally convex space whose strong dual
$E^*$ is separable, yet there exists a continuous seminorm $p$ on $E$ with kernel
$E_0 = \{x \in E : p(x) = 0\}$ such that the quotient normed space $E_p = E / E_0$ (equipped with
$\bar{p}(x + E_0) = p(x)$) has non-separable strong dual $(E_p)^*$. -/
theorem remark_lee_quotient_counterexample :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : TopologicalSpace E)
      (_ : IsTopologicalAddGroup E) (_ : ContinuousSMul ℝ E) (_ : LocallyConvexSpace ℝ E)
      (_ : T2Space E),
      TopologicalSpace.SeparableSpace (StrongDual ℝ E) ∧
        ∃ (p : Seminorm ℝ E) (E₀ : Submodule ℝ E) (Ep : Type)
          (_ : NormedAddCommGroup Ep) (_ : NormedSpace ℝ Ep) (π : E →ₗ[ℝ] Ep),
          (∀ x : E, x ∈ E₀ ↔ p x = 0) ∧
            Continuous p ∧
            Function.Surjective π ∧
            LinearMap.ker π = E₀ ∧
            (∀ x : E, ‖π x‖ = p x) ∧
            ¬ TopologicalSpace.SeparableSpace (StrongDual ℝ Ep) := by
  classical
  let E : Type := ℕ →₀ ℝ
  let t_fin : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
  have hcont_lin : ∀ (F : Type) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
      [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
      (L : E →ₗ[ℝ] F), @Continuous E F t_fin inferInstance L := fun _ _ _ _ _ _ _ L ↦
    TauCeti.FinestLocallyConvexTopology.continuous L
  let p : Seminorm ℝ E :=
    { toFun := fun x ↦ x.sum fun _ r ↦ |r|
      map_zero' := by simp
      add_le' := fun x y ↦ by
        let s : Finset ℕ := x.support ∪ y.support
        rw [Finsupp.sum_of_support_subset _ Finsupp.support_add _ (fun _ _ ↦ abs_zero),
          Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (fun _ _ ↦ abs_zero),
          Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (fun _ _ ↦ abs_zero),
          ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)
      neg' := fun x ↦ by rw [Finsupp.sum_neg_index (fun _ ↦ abs_zero)]; simp
      smul' := fun c x ↦ by
        rw [Real.norm_eq_abs, Finsupp.sum_smul_index' (fun _ ↦ abs_zero), Finsupp.mul_sum]
        simp only [smul_eq_mul, abs_mul] }
  let fam : SeminormFamily ℝ E Unit := fun _ ↦ p
  let t_l1 : TopologicalSpace E := fam.moduleFilterBasis.topology
  have hwp : WithSeminorms (topology := t_l1) fam := ⟨rfl⟩
  have h_l1_add : @IsTopologicalAddGroup E t_l1 _ := hwp.isTopologicalAddGroup
  have h_l1_smul : @ContinuousSMul ℝ E _ _ t_l1 := hwp.continuousSMul
  have h_l1_lcs : @LocallyConvexSpace ℝ E _ _ _ _ t_l1 := hwp.toLocallyConvexSpace
  have hle_top : t_fin ≤ t_l1 :=
    @TauCeti.FinestLocallyConvexTopology.le E _ _ t_l1 h_l1_add h_l1_smul h_l1_lcs
  have hp_cont : @Continuous E ℝ t_fin inferInstance p :=
    @Continuous.comp _ _ _ t_fin t_l1 inferInstance id p (hwp.continuous_seminorm ())
      ((@continuous_id_iff_le _ t_fin t_l1).mpr hle_top)
  let _ : TopologicalSpace E := t_fin
  have hT2 : T2Space E :=
    ⟨fun {x y} hxy ↦ by
      obtain ⟨i, hi⟩ : ∃ i : ℕ, x i ≠ y i := by
        by_contra! hall; exact hxy (Finsupp.ext hall)
      let ev : E →ₗ[ℝ] ℝ :=
        { toFun := fun z ↦ z i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := t2_separation hi
      exact ⟨ev ⁻¹' U, ev ⁻¹' V,
        hUo.preimage (hcont_lin ℝ ev),
        hVo.preimage (hcont_lin ℝ ev),
        hxU, hyV, hdisj.preimage ev⟩⟩
  let E₀ : Submodule ℝ E :=
    { carrier := {x : E | p x = 0}
      zero_mem' := map_zero p
      add_mem' := fun {x y} hx hy ↦
        le_antisymm ((map_add_le_add p x y).trans (by rw [hx, hy, add_zero])) (apply_nonneg p _)
      smul_mem' := fun c {x} hx ↦ by
        change p (c • x) = 0
        rw [map_smul_eq_mul, hx, mul_zero] }
  have hE₀_iff : ∀ x : E, x ∈ E₀ ↔ p x = 0 := fun _ ↦ Iff.rfl
  have hE₀_bot : E₀ = ⊥ := by
    let _ : Norm E := ⟨fun x ↦ p x⟩
    let l1Core : NormedSpace.Core ℝ E :=
      { norm_nonneg := fun x ↦ apply_nonneg p x
        norm_smul := fun c x ↦ map_smul_eq_mul p c x
        norm_triangle := fun x y ↦ map_add_le_add p x y
        norm_eq_zero_iff := fun x ↦ by
          refine ⟨fun hx ↦ Finsupp.ext fun i ↦ ?_, fun h ↦ by subst h; exact map_zero p⟩
          by_contra hi
          have hpos : 0 < |x i| := abs_pos.mpr hi
          have hle : |x i| ≤ p x :=
            Finset.single_le_sum (f := fun j ↦ |x j|) (fun _ _ ↦ abs_nonneg _)
              (Finsupp.mem_support_iff.mpr hi)
          change p x = 0 at hx
          linarith }
    let l1Norm : NormedAddCommGroup E := NormedAddCommGroup.ofCore l1Core
    ext x
    simp only [hE₀_iff, Submodule.mem_bot]
    exact @norm_eq_zero E l1Norm.toNormedAddGroup x
  have hE₀_eq_zero : ∀ y : E, y ∈ E₀ ↔ y = 0 := fun y ↦ by
    rw [← Submodule.mem_bot (R := ℝ), ← hE₀_bot]
  have hbdd_supp : ∀ B : Set E, Bornology.IsVonNBounded ℝ B →
      ∃ N : ℕ, ∀ x ∈ B, x.support ⊆ Finset.range N := by
    intro B hB
    by_contra! hall
    have hstep : ∀ (k : ℕ) (prev : Fin k → E × ℕ),
        ∃ p_pair : E × ℕ, p_pair.1 ∈ B ∧ p_pair.1 p_pair.2 ≠ 0 ∧
          (∀ j : Fin k, (prev j).2 < p_pair.2 ∧ ∀ m ∈ (prev j).1.support, m < p_pair.2) :=
      fun k prev ↦ by
        let M_idx : ℕ := Finset.univ.sup fun j : Fin k ↦ (prev j).2
        let M_sup : ℕ := Finset.univ.sup fun j : Fin k ↦ (prev j).1.support.sup id
        let N : ℕ := max M_idx M_sup + 1
        obtain ⟨x, hxB, hxN⟩ := hall N
        obtain ⟨n, hnsupp, hnrange⟩ := Finset.not_subset.mp hxN
        have hNn : N ≤ n := by
          by_contra hlt; exact hnrange (Finset.mem_range.mpr (by omega))
        refine ⟨(x, n), hxB, Finsupp.mem_support_iff.mp hnsupp, fun j ↦ ⟨?_, fun m hm ↦ ?_⟩⟩
        · have hj : (prev j).2 ≤ M_idx :=
            Finset.le_sup (f := fun i : Fin k ↦ (prev i).2) (Finset.mem_univ j)
          omega
        · have hm1 : m ≤ (prev j).1.support.sup id := Finset.le_sup (f := id) hm
          have hm2 : (prev j).1.support.sup id ≤ M_sup :=
            Finset.le_sup (f := fun i : Fin k ↦ (prev i).1.support.sup id) (Finset.mem_univ j)
          omega
    let build : ∀ k : ℕ, {f : Fin k → E × ℕ //
        (∀ j : Fin k, (f j).1 ∈ B ∧ (f j).1 (f j).2 ≠ 0) ∧
        (∀ (i j : Fin k), i < j →
          (f i).2 < (f j).2 ∧ ∀ m ∈ (f i).1.support, m < (f j).2)} :=
      Nat.rec ⟨Fin.elim0, ⟨fun j ↦ j.elim0, fun i ↦ i.elim0⟩⟩ fun k prev ↦ by
        let next := (hstep k prev.1).choose
        have hnext := (hstep k prev.1).choose_spec
        refine ⟨Fin.snoc prev.1 next, ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩⟩
        · refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp only [Fin.snoc_last]; exact ⟨hnext.1, hnext.2.1⟩
          · simp only [Fin.snoc_castSucc]; exact prev.2.1 i
        · by_cases hjk : j.1 = k
          · have hj_eq : j = Fin.last k := Fin.ext hjk
            have hik : i.1 < k := by have := Fin.lt_def.mp hij; omega
            have hi_eq : i = (⟨i.1, hik⟩ : Fin k).castSucc := rfl
            rw [hj_eq, hi_eq, Fin.snoc_last, Fin.snoc_castSucc]
            exact hnext.2.2 ⟨i.1, hik⟩
          · have hjk_lt : j.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) hjk
            have hik_lt : i.1 < k := Nat.lt_trans (Fin.lt_def.mp hij) hjk_lt
            have hj_eq : j = (⟨j.1, hjk_lt⟩ : Fin k).castSucc := rfl
            have hi_eq : i = (⟨i.1, hik_lt⟩ : Fin k).castSucc := rfl
            rw [hj_eq, hi_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact prev.2.2 ⟨i.1, hik_lt⟩ ⟨j.1, hjk_lt⟩ hij
    have hbuild_cast : ∀ (k : ℕ) (i : Fin k), (build (k + 1)).1 i.castSucc = (build k).1 i := by
      intro k i
      dsimp only [build]
      exact Fin.snoc_castSucc _ _ _
    have hbuild_eq : ∀ (k m : ℕ) (hk : k < m) (i : Fin k),
        (build m).1 ⟨i.1, Nat.lt_trans i.2 hk⟩ = (build k).1 i := by
      intro k m hk
      induction m with
      | zero => omega
      | succ m ih =>
        intro i
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · have hidx : (⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_of_lt hlt)⟩ : Fin (m + 1)) =
              (⟨i.1, Nat.lt_trans i.2 hlt⟩ : Fin m).castSucc := rfl
          rw [hidx, hbuild_cast, ih hlt]
        · exact hbuild_cast k i
    let xseq : ℕ → E := fun k ↦ ((build (k + 1)).1 (Fin.last k)).1
    let nseq : ℕ → ℕ := fun k ↦ ((build (k + 1)).1 (Fin.last k)).2
    have hxseq_B : ∀ k, xseq k ∈ B := fun k ↦ ((build (k + 1)).2.1 (Fin.last k)).1
    have hxseq_ne : ∀ k, xseq k (nseq k) ≠ 0 := fun k ↦ ((build (k + 1)).2.1 (Fin.last k)).2
    have hnseq_mono : StrictMono nseq := fun a b hab ↦ by
      have h1 : (build (b + 1)).1 ⟨a, Nat.lt_succ_of_lt hab⟩ = (build (a + 1)).1 (Fin.last a) :=
        hbuild_eq (a + 1) (b + 1) (Nat.succ_lt_succ hab) (Fin.last a)
      have hlt : (⟨a, Nat.lt_succ_of_lt hab⟩ : Fin (b + 1)) < Fin.last b := hab
      have h2 := ((build (b + 1)).2.2 _ _ hlt).1
      simpa [nseq, h1] using h2
    have hxseq_zero_above : ∀ a b : ℕ, a < b → xseq a (nseq b) = 0 := fun a b hab ↦ by
      have h1 : (build (b + 1)).1 ⟨a, Nat.lt_succ_of_lt hab⟩ = (build (a + 1)).1 (Fin.last a) :=
        hbuild_eq (a + 1) (b + 1) (Nat.succ_lt_succ hab) (Fin.last a)
      have hlt : (⟨a, Nat.lt_succ_of_lt hab⟩ : Fin (b + 1)) < Fin.last b := hab
      have h2 := ((build (b + 1)).2.2 _ _ hlt).2
      rw [h1] at h2
      by_contra hne
      exact (lt_irrefl (nseq b)) (h2 (nseq b) (Finsupp.mem_support_iff.mpr hne))
    let c_val : ℕ → ℝ := WellFounded.fix Nat.lt_wfRel.wf fun k rec ↦
      ((k + 1 : ℝ) - ∑ j ∈ Finset.range k,
        if hj : j < k then rec j hj * xseq k (nseq j) else 0) / xseq k (nseq k)
    have hc_val_eq : ∀ k : ℕ, c_val k =
        ((k + 1 : ℝ) - ∑ j ∈ Finset.range k, c_val j * xseq k (nseq j)) / xseq k (nseq k) :=
      fun k ↦ by
        dsimp only [c_val]
        rw [WellFounded.fix_eq]
        congr 2
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [dite_eq_left (Finset.mem_range.mp hj)]
    let c : ℕ → ℝ := fun m ↦ if hm : ∃ k : ℕ, nseq k = m then c_val hm.choose else 0
    have hc_nseq : ∀ k : ℕ, c (nseq k) = c_val k := fun k ↦ by
      have hex : ∃ j : ℕ, nseq j = nseq k := ⟨k, rfl⟩
      dsimp only [c]
      rw [dite_eq_left hex]
      exact congrArg c_val (hnseq_mono.injective hex.choose_spec)
    let φ_lin : E →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x.sum fun m r ↦ c m * r
        map_add' := fun x y ↦ by
          rw [Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _)]
        map_smul' := fun a x ↦ by
          rw [Finsupp.sum_smul_index' (fun _ ↦ mul_zero _), smul_eq_mul, Finsupp.mul_sum]
          refine Finsupp.sum_congr fun m _ ↦ ?_
          dsimp only [RingHom.id_apply, smul_eq_mul]
          ring }
    let φ : StrongDual ℝ E := ⟨φ_lin, hcont_lin ℝ φ_lin⟩
    have hφ_eval : ∀ k : ℕ, φ (xseq k) = (k + 1 : ℝ) := fun k ↦ by
      change (xseq k).sum (fun m r ↦ c m * r) = (k + 1 : ℝ)
      let S_k : Finset ℕ := (xseq k).support ∪ (Finset.range (k + 1)).image nseq
      have hsub1 : (xseq k).support ⊆ S_k := Finset.subset_union_left
      rw [Finsupp.sum_of_support_subset _ hsub1 _ (fun _ _ ↦ mul_zero _)]
      have hsplit : ∑ m ∈ S_k, c m * xseq k m =
          ∑ m ∈ (Finset.range (k + 1)).image nseq, c m * xseq k m := by
        refine (Finset.sum_subset Finset.subset_union_right fun m hmS hmNot ↦ ?_).symm
        have hc0 : c m = 0 := by
          dsimp only [c]; rw [dite_eq_right]
          rintro ⟨j, rfl⟩
          rcases le_or_gt j k with hjk | hjk
          · exact hmNot
              (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjk), rfl⟩)
          · have hmem_supp : nseq j ∈ (xseq k).support := by
              rcases Finset.mem_union.mp hmS with hs | hi
              · exact hs
              · exact (hmNot hi).elim
            exact Finsupp.mem_support_iff.mp hmem_supp (hxseq_zero_above k j hjk)
        simp [hc0]
      rw [hsplit, Finset.sum_image (fun a _ b _ hab ↦ hnseq_mono.injective hab),
        Finset.sum_range_succ]
      simp_rw [hc_nseq]
      rw [hc_val_eq k, div_mul_cancel₀ _ (hxseq_ne k)]
      ring
    have hφ_bdd : Bornology.IsVonNBounded ℝ (φ '' B) := hB.image φ
    obtain ⟨R, hR⟩ := absorbs_iff_norm.mp (hφ_bdd (Metric.ball_mem_nhds 0 zero_lt_one))
    let R₁ : ℝ := max R 1
    have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have hR₁_norm : R ≤ ‖R₁‖ := by
      rw [Real.norm_eq_abs, abs_of_pos hR₁_pos]
      exact le_max_left R 1
    obtain ⟨k, hk⟩ := exists_nat_gt R₁
    have hmem_im : φ (xseq k) ∈ φ '' B := mem_image_of_mem φ (hxseq_B k)
    obtain ⟨y, hy_ball, hy_eq⟩ := hR R₁ hR₁_norm hmem_im
    dsimp only at hy_eq
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy_ball
    have hle : |φ (xseq k)| < R₁ := by
      simpa [← hy_eq, smul_eq_mul, abs_mul, abs_of_pos hR₁_pos] using
        mul_lt_mul_of_pos_left hy_ball hR₁_pos
    rw [hφ_eval k, abs_of_pos (by positivity)] at hle
    linarith
  let Ψ : (ℕ → ℝ) → StrongDual ℝ E := fun a ↦
    ⟨{ toFun := fun x ↦ x.sum fun i r ↦ a i * r
       map_add' := fun x y ↦
         Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _)
       map_smul' := fun r x ↦ by
         rw [Finsupp.sum_smul_index' (fun _ ↦ mul_zero _), smul_eq_mul, Finsupp.mul_sum]
         refine Finsupp.sum_congr fun i _ ↦ ?_
         dsimp only [RingHom.id_apply, smul_eq_mul]
         ring },
     hcont_lin ℝ _⟩
  have hΨ_surj : Function.Surjective Ψ := fun L ↦ by
    refine ⟨fun i ↦ L (Finsupp.single i 1), ContinuousLinearMap.ext fun x ↦ ?_⟩
    change (x.sum fun i r ↦ L (Finsupp.single i 1) * r) = L x
    refine Finsupp.induction_linear x (by simp) (fun f g hf hg ↦ by
      rw [Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _),
        map_add, hf, hg]) fun i r ↦ ?_
    rw [Finsupp.sum_single_index (mul_zero _), mul_comm,
      ← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  let Ψ_add : (ℕ → ℝ) →+ StrongDual ℝ E :=
    { toFun := Ψ
      map_zero' := ContinuousLinearMap.ext fun x ↦ by simp [Ψ]
      map_add' := fun a b ↦ ContinuousLinearMap.ext fun x ↦ by
        change (x.sum fun i r ↦ (a i + b i) * r) =
          (x.sum fun i r ↦ a i * r) + (x.sum fun i r ↦ b i * r)
        simp only [add_mul, Finsupp.sum_add] }
  have hΨ_cont : Continuous Ψ := by
    refine continuous_of_continuousAt_zero Ψ_add ?_
    rw [ContinuousAt, map_zero]
    refine ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff.mpr ?_
    rintro ⟨B, V⟩ ⟨hB, hV⟩
    dsimp only at hB hV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨N, hN⟩ := hbdd_supp B hB
    have hcoord_bdd : ∀ i : Fin N, ∃ M : ℝ, 0 < M ∧ ∀ x ∈ B, |x i.1| ≤ M := fun i ↦ by
      let ev : E →L[ℝ] ℝ :=
        ⟨{ toFun := fun x ↦ x i.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
          hcont_lin ℝ _⟩
      have hev_bdd : Bornology.IsVonNBounded ℝ (ev '' B) := hB.image ev
      obtain ⟨R, hR⟩ := absorbs_iff_norm.mp (hev_bdd (Metric.ball_mem_nhds 0 zero_lt_one))
      let M : ℝ := max R 1
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
      have hM_norm : R ≤ ‖M‖ := by
        rw [Real.norm_eq_abs, abs_of_pos hM_pos]
        exact le_max_left R 1
      refine ⟨M, hM_pos, fun x hx ↦ ?_⟩
      obtain ⟨y, hy_ball, hy_eq⟩ := hR M hM_norm (mem_image_of_mem ev hx)
      dsimp only at hy_eq
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy_ball
      have hle : |ev x| < M := by
        simpa [← hy_eq, smul_eq_mul, abs_mul, abs_of_pos hM_pos] using
          mul_lt_mul_of_pos_left hy_ball hM_pos
      exact hle.le
    choose M hM_pos hM_le using hcoord_bdd
    let Mmax : ℝ := ∑ i : Fin N, M i + 1
    have hMmax_pos : 0 < Mmax := by
      have h0 : (0 : ℝ) ≤ ∑ i : Fin N, M i := Finset.sum_nonneg fun i _ ↦ (hM_pos i).le
      linarith
    let δ : ℝ := ε / ((N : ℝ) * Mmax + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    let U : Set (ℕ → ℝ) := Set.pi (↑(Finset.range N)) fun _ ↦ Metric.ball 0 δ
    have hU_nhds : U ∈ 𝓝 (0 : ℕ → ℝ) :=
      (isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ Metric.isOpen_ball).mem_nhds
        fun _ _ ↦ Metric.mem_ball_self hδ
    refine mem_of_superset hU_nhds fun a ha x hxB ↦ hball ?_
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    change |x.sum fun i r ↦ a i * r| < ε
    rw [Finsupp.sum_of_support_subset x (hN x hxB) _ (fun _ _ ↦ mul_zero _)]
    have hsum_le : |∑ i ∈ Finset.range N, a i * x i| ≤
        ∑ i ∈ Finset.range N, δ * Mmax := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      rw [abs_mul]
      have hai : |a i| ≤ δ := by
        have hmem := ha i (Finset.mem_coe.mpr hi)
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at hmem
        exact hmem.le
      have hxi : |x i| ≤ Mmax := by
        let idx : Fin N := ⟨i, Finset.mem_range.mp hi⟩
        have h1 : |x i| ≤ M idx := hM_le idx x hxB
        have h2 : M idx ≤ ∑ j : Fin N, M j :=
          Finset.single_le_sum (fun j _ ↦ (hM_pos j).le) (Finset.mem_univ idx)
        linarith
      exact mul_le_mul hai hxi (abs_nonneg _) hδ.le
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
    have hlt : (N : ℝ) * (δ * Mmax) < ε := by
      dsimp only [δ]
      have hmul : (N : ℝ) * (ε / ((N : ℝ) * Mmax + 1) * Mmax) =
          ((N : ℝ) * Mmax * ε) / ((N : ℝ) * Mmax + 1) := by ring
      rw [hmul, div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) * Mmax + 1)]
      nlinarith
    exact hsum_le.trans_lt hlt
  have hDual_sep : TopologicalSpace.SeparableSpace (StrongDual ℝ E) :=
    hΨ_surj.denseRange.separableSpace hΨ_cont
  let Ep : Type := E ⧸ E₀
  let qEquiv : Ep ≃ₗ[ℝ] E := Submodule.quotEquivOfEqBot E₀ hE₀_bot
  let π : E →ₗ[ℝ] Ep := E₀.mkQ
  let qPair : Σ' (n : NormedAddCommGroup Ep), @NormedSpace ℝ Ep _ n.toSeminormedAddCommGroup := by
    let _ : Norm Ep := ⟨fun q ↦ p (qEquiv q)⟩
    let qCore : NormedSpace.Core ℝ Ep :=
      { norm_nonneg := fun q ↦ apply_nonneg p (qEquiv q)
        norm_smul := fun c q ↦ by
          change p (qEquiv (c • q)) = ‖c‖ * p (qEquiv q)
          rw [map_smul, map_smul_eq_mul]
        norm_triangle := fun q₁ q₂ ↦ by
          change p (qEquiv (q₁ + q₂)) ≤ p (qEquiv q₁) + p (qEquiv q₂)
          rw [map_add]
          exact map_add_le_add p _ _
        norm_eq_zero_iff := fun q ↦ by
          change p (qEquiv q) = 0 ↔ q = 0
          have hp0 : p (qEquiv q) = 0 ↔ qEquiv q = 0 :=
            (hE₀_iff (qEquiv q)).symm.trans (hE₀_eq_zero (qEquiv q))
          exact hp0.trans (map_eq_zero_iff qEquiv qEquiv.injective) }
    let n : NormedAddCommGroup Ep := NormedAddCommGroup.ofCore qCore
    exact ⟨n, @NormedSpace.ofCore ℝ Ep _ n.toSeminormedAddCommGroup _ qCore⟩
  let qNorm : NormedAddCommGroup Ep := qPair.1
  let qSpace : @NormedSpace ℝ Ep _ qNorm.toSeminormedAddCommGroup := qPair.2
  have hπ_surj : Function.Surjective π := Submodule.mkQ_surjective E₀
  have hπ_ker : LinearMap.ker π = E₀ := Submodule.ker_mkQ E₀
  have hq_norm_mk : ∀ x : E, @norm Ep qNorm.toNorm (π x) = p x := fun x ↦
    congrArg p (Submodule.quotEquivOfEqBot_apply_mk E₀ hE₀_bot x)
  refine ⟨E, inferInstance, inferInstance, ‹TopologicalSpace E›, inferInstance, inferInstance,
    inferInstance, hT2, hDual_sep, p, E₀, Ep, qNorm, qSpace, π, hE₀_iff, hp_cont,
    hπ_surj, hπ_ker, hq_norm_mk, fun hsep ↦ ?_⟩
  let _ : TopologicalSpace Ep := qNorm.toUniformSpace.toTopologicalSpace
  let _ : PseudoMetricSpace Ep := qNorm.toPseudoMetricSpace
  let _ : NormedAddCommGroup Ep := qNorm
  let _ : NormedSpace ℝ Ep := qSpace
  let φ_sign : (ℕ → Bool) → StrongDual ℝ Ep := fun s ↦
    LinearMap.mkContinuous
      ({ toFun := fun q ↦ (qEquiv q).sum fun n r ↦ (if s n then (1 : ℝ) else -1) * r
         map_add' := fun q₁ q₂ ↦ by
           rw [map_add, Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _)]
         map_smul' := fun a q ↦ by
           rw [map_smul, Finsupp.sum_smul_index' (fun n ↦ mul_zero (if s n then (1 : ℝ) else -1)),
             smul_eq_mul, Finsupp.mul_sum]
           refine Finsupp.sum_congr fun n _ ↦ ?_
           dsimp only [RingHom.id_apply, smul_eq_mul]
           ring } : Ep →ₗ[ℝ] ℝ)
      1 fun q ↦ by
        rw [one_mul, Real.norm_eq_abs]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        change |(qEquiv q).sum fun n r ↦ (if s n then (1 : ℝ) else -1) * r| ≤
          (qEquiv q).sum fun _ r ↦ |r|
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
        rw [abs_mul]
        split_ifs <;> simp
  have hdist_ge : ∀ s t : ℕ → Bool, s ≠ t → 2 ≤ ‖φ_sign s - φ_sign t‖ := fun s t hst ↦ by
    obtain ⟨n, hn⟩ := Function.ne_iff.mp hst
    let u : Ep := qEquiv.symm (Finsupp.single n 1)
    have hu_norm : ‖u‖ = 1 := by
      change p (qEquiv (qEquiv.symm (Finsupp.single n 1))) = 1
      rw [LinearEquiv.apply_symm_apply]
      change (Finsupp.single n (1 : ℝ)).sum (fun _ r ↦ |r|) = 1
      simp
    have hu_diff : |(φ_sign s - φ_sign t) u| = 2 := by
      rw [sub_apply]
      change |(qEquiv u).sum (fun m r ↦ (if s m then (1 : ℝ) else -1) * r) -
        (qEquiv u).sum (fun m r ↦ (if t m then (1 : ℝ) else -1) * r)| = 2
      have hqu : qEquiv u = Finsupp.single n 1 := qEquiv.apply_symm_apply _
      rw [hqu, Finsupp.sum_single_index (mul_zero _), Finsupp.sum_single_index (mul_zero _)]
      cases hsn : s n <;> cases htn : t n
      · exact (hn (hsn.trans htn.symm)).elim
      · norm_num
      · norm_num
      · exact (hn (hsn.trans htn.symm)).elim
    have hle := (φ_sign s - φ_sign t).le_opNorm u
    rw [hu_norm, mul_one, Real.norm_eq_abs, hu_diff] at hle
    exact hle
  obtain ⟨D, hD_cnt, hD_dense⟩ := hsep
  let pick : (ℕ → Bool) → StrongDual ℝ Ep := fun s ↦
    (hD_dense.inter_open_nonempty (Metric.ball (φ_sign s) 1) Metric.isOpen_ball
      (Metric.nonempty_ball.mpr zero_lt_one)).choose
  have hpick_mem : ∀ s, pick s ∈ Metric.ball (φ_sign s) 1 ∩ D := fun s ↦
    (hD_dense.inter_open_nonempty (Metric.ball (φ_sign s) 1) Metric.isOpen_ball
      (Metric.nonempty_ball.mpr zero_lt_one)).choose_spec
  have hpick_inj : Function.Injective pick := fun s t heq ↦ by
    by_contra hst
    have h1 : dist (pick s) (φ_sign s) < 1 := (hpick_mem s).1
    have h2 : dist (pick t) (φ_sign t) < 1 := (hpick_mem t).1
    rw [heq] at h1
    have h3 : dist (φ_sign s) (φ_sign t) < 2 := by
      have htri := dist_triangle_left (φ_sign s) (φ_sign t) (pick t)
      linarith
    rw [dist_eq_norm] at h3
    linarith [hdist_ge s t hst]
  have : Countable D := hD_cnt.to_subtype
  obtain ⟨idx, hidx_inj⟩ := Countable.exists_injective_nat D
  let g : (ℕ → Bool) → ℕ := fun s ↦ idx ⟨pick s, (hpick_mem s).2⟩
  have hg_inj : Function.Injective g := fun s t h ↦
    hpick_inj (congrArg Subtype.val (hidx_inj h))
  let s_diag : ℕ → Bool := fun n ↦ if h : ∃ s : ℕ → Bool, g s = n then !h.choose n else false
  have hex_diag : ∃ s : ℕ → Bool, g s = g s_diag := ⟨s_diag, rfl⟩
  have hdiag_eval : s_diag (g s_diag) = !s_diag (g s_diag) := by
    have hchoose : hex_diag.choose = s_diag := hg_inj hex_diag.choose_spec
    calc s_diag (g s_diag)
        = if h : ∃ s : ℕ → Bool, g s = g s_diag then !h.choose (g s_diag) else false := rfl
      _ = !hex_diag.choose (g s_diag) := dite_eq_left hex_diag
      _ = !s_diag (g s_diag) := by rw [hchoose]
  cases hb : s_diag (g s_diag) <;> simp [hb] at hdiag_eval

/-- **Joint non-vacuity on genuine infinite-dimensional non-metrizable intended-domain spaces**:
Taking $E = \ell^1(\mathbb{N})$ (a separable Baire Banach space that is $\mathrm{WASP}$ yet not
$\mathrm{ASP}$) and $Y = \Sigma_{t \in \mathbb{R}} \ell^2(\mathbb{N})$ (an uncountable linear
$\Sigma$-product of separable infinite-dimensional Asplund Hilbert spaces), all hypotheses of
Theorem 2.2, Proposition 2.5, and Proposition 2.6 hold jointly, yielding `IsWeakAsplundLCS (E ×
Y)` and `IsAsplundLCS Y`. -/
theorem joint_intended_domain_nonvacuity :
    let E := lp (fun _ : ℕ ↦ ℝ) 1
    let Y := SigmaProductLCS (fun _ : ℝ ↦ lp (fun _ : ℕ ↦ ℝ) 2)
    Nontrivial E ∧ Nontrivial Y ∧ ¬ IsAsplundLCS E ∧
      IsWeakAsplundLCS (E × Y) ∧ IsAsplundLCS Y := by
  have hE_sep : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) :=
    SequenceSpace.separableSpace_lp_nat ℝ 1 ENNReal.one_ne_top
  have hH_sep : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    SequenceSpace.separableSpace_lp_nat ℝ 2 (by norm_num)
  have hH_asp : IsAsplundLCS (lp (fun _ : ℕ ↦ ℝ) 2) :=
    IsAsplundTVS.of_hilbert (lp (fun _ : ℕ ↦ ℝ) 2)
  have hE_nt : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 1) :=
    ⟨0, lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 1, fun h ↦ by
      have h0 := congr_fun (congr_arg Subtype.val h.symm) 0; simp at h0⟩
  have hY_nt : Nontrivial (SigmaProductLCS (fun _ : ℝ ↦ lp (fun _ : ℕ ↦ ℝ) 2)) :=
    Submodule.nontrivial_sigmaProduct_of_exists_nontrivial
      ⟨(0 : ℝ), ⟨0, lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1, fun h ↦ by
        have h0 := congr_fun (congr_arg Subtype.val h.symm) 0; simp at h0⟩⟩
  exact ⟨hE_nt, hY_nt, not_isAsplundTVS_l1,
    prop_P1 (lp (fun _ : ℕ ↦ ℝ) 1) (fun _ : ℝ ↦ lp (fun _ : ℕ ↦ ℝ) 2),
    (prop_P2 (fun _ : ℝ ↦ lp (fun _ : ℕ ↦ ℝ) 2)).mpr fun _ ↦ hH_asp⟩

end OpenQuestionsAndRemarks

end

end Papers.arxiv_2412_10221
