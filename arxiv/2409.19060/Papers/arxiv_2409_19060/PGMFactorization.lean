module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payel Bhattacharjee, Ravi Tandon, "CURATE:
   Scaling-up Differentially Private Causal Graph Discovery", arXiv:2409.19060 (v1),
   https://arxiv.org/abs/2409.19060. Original paper copyright (c) 2024 Payel Bhattacharjee,
   Ravi Tandon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.GraphicalModel.BayesianNetwork
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod

namespace Papers.arxiv_2409_19060

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal

public section

/-!
# Measure-Theoretic Bayesian Network Factorization and Directed Global Markov Property

Develops parent-conditioned density factorizations (`IsCondDensityFamily`,
`HasMeasureBayesianFactorization`) over arbitrary measurable feature spaces `∀ v : V, α v`
(covering continuous, discrete, and mixed distributions) and proves normalization and the
directed global Markov property (`HasMeasureBayesianFactorization.isDirectedGlobalMarkov`) for
Section 2, Definition 1 of Bhattacharjee and Tandon (2024), *CURATE: Scaling-up Differentially
Private Causal Graph Discovery* (`arXiv:2409.19060v1`).
-/

section MeasureBayesianFactorization

variable {V : Type*} {α : V → Type*}

/-- A family `K` of parent-conditioned conditional densities on `D` with respect to product
reference measures `ν : ∀ v : V, Measure (α v)` (e.g., Lebesgue `volume` for continuous
features or `Measure.count` for discrete features): each `K v` is jointly measurable in
`(parentConfig, x_v)` and integrates to `1` over `α v` with respect to `ν v`. -/
def IsCondDensityFamily [∀ v, MeasurableSpace (α v)]
    (D : Digraph V) (ν : ∀ v : V, Measure (α v))
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ≥0∞) : Prop :=
  (∀ v : V, Measurable (Function.uncurry (K v))) ∧
    ∀ (v : V) (u : ∀ w : D.inNeighborSet v, α w.1), ∫⁻ a : α v, K v u a ∂(ν v) = 1

lemma isCondDensityFamily_def [∀ v, MeasurableSpace (α v)]
    (D : Digraph V) (ν : ∀ v : V, Measure (α v))
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ≥0∞) :
    IsCondDensityFamily D ν K =
      ((∀ v : V, Measurable (Function.uncurry (K v))) ∧
        ∀ (v : V) (u : ∀ w : D.inNeighborSet v, α w.1),
          ∫⁻ a : α v, K v u a ∂(ν v) = 1) := by rfl

lemma isCondDensityFamily_iff [∀ v, MeasurableSpace (α v)]
    (D : Digraph V) (ν : ∀ v : V, Measure (α v))
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ≥0∞) :
    IsCondDensityFamily D ν K ↔
      (∀ v : V, Measurable (Function.uncurry (K v))) ∧
        ∀ (v : V) (u : ∀ w : D.inNeighborSet v, α w.1),
          ∫⁻ a : α v, K v u a ∂(ν v) = 1 := by rfl

/-- Product Bayesian network density `∏ v, K v (x|_{Pa(v)}) (x v)` over `∀ v : V, α v`. -/
noncomputable def bayesianJointDensity [Fintype V] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ≥0∞)
    (x : ∀ v : V, α v) : ℝ≥0∞ :=
  ∏ v : V, K v (fun w ↦ x w.1) (x v)

lemma bayesianJointDensity_def [Fintype V] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ≥0∞)
    (x : ∀ v : V, α v) :
    bayesianJointDensity D K x = ∏ v : V, K v (fun w ↦ x w.1) (x v) := by rfl

@[simp]
lemma bayesianJointDensity_apply [Fintype V] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ≥0∞)
    (x : ∀ v : V, α v) :
    bayesianJointDensity D K x = ∏ v : V, K v (fun w ↦ x w.1) (x v) := by rfl

/-- A joint measure `P` on arbitrary measurable feature spaces `∀ v : V, α v` admits a
Bayesian network density factorization over `D` if `P` has density
`∏ v, K v (x|_{Pa(v)}) (x v)` with respect to some `σ`-finite product reference measure
`Measure.pi ν` (covering continuous, discrete, and mixed distributions). -/
def HasMeasureBayesianFactorization [Fintype V] [∀ v, MeasurableSpace (α v)]
    (D : Digraph V) (P : Measure (∀ v : V, α v)) : Prop :=
  ∃ (ν : ∀ v : V, Measure (α v)) (_ : ∀ v : V, SigmaFinite (ν v))
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ≥0∞),
    IsCondDensityFamily D ν K ∧
      P = (Measure.pi ν).withDensity (bayesianJointDensity D K)

lemma hasMeasureBayesianFactorization_def [Fintype V] [∀ v, MeasurableSpace (α v)]
    (D : Digraph V) (P : Measure (∀ v : V, α v)) :
    HasMeasureBayesianFactorization D P =
      (∃ (ν : ∀ v : V, Measure (α v)) (_ : ∀ v : V, SigmaFinite (ν v))
        (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ≥0∞),
        IsCondDensityFamily D ν K ∧
          P = (Measure.pi ν).withDensity (bayesianJointDensity D K)) := by rfl

lemma hasMeasureBayesianFactorization_iff [Fintype V] [∀ v, MeasurableSpace (α v)]
    (D : Digraph V) (P : Measure (∀ v : V, α v)) :
    HasMeasureBayesianFactorization D P ↔
      ∃ (ν : ∀ v : V, Measure (α v)) (_ : ∀ v : V, SigmaFinite (ν v))
        (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ≥0∞),
        IsCondDensityFamily D ν K ∧
          P = (Measure.pi ν).withDensity (bayesianJointDensity D K) := by rfl

private lemma measurable_condDensityFactor [∀ v, MeasurableSpace (α v)]
    {D : Digraph V} {ν : ∀ v : V, Measure (α v)}
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ≥0∞}
    (hK : IsCondDensityFamily D ν K) (v : V) :
    Measurable (fun x : ∀ w : V, α w ↦ K v (fun w ↦ x w.1) (x v)) :=
  (hK.1 v).comp (Measurable.prodMk
    (measurable_pi_iff.mpr fun w ↦ measurable_pi_apply w.1) (measurable_pi_apply v))

private lemma measurable_bayesianJointDensity [Fintype V] [∀ v, MeasurableSpace (α v)]
    {D : Digraph V} {ν : ∀ v : V, Measure (α v)}
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ≥0∞}
    (hK : IsCondDensityFamily D ν K) :
    Measurable (bayesianJointDensity D K) := by
  change Measurable (fun x : ∀ w : V, α w ↦ ∏ v : V, K v (fun w ↦ x w.1) (x v))
  exact Finset.measurable_prod Finset.univ fun v _ ↦ measurable_condDensityFactor hK v

private def restrictCondDensity {D : Digraph V} {U : Set V} (hU : D.IsAncestral U)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ≥0∞) :
    ∀ u : U, (∀ w : (D.induce U).inNeighborSet u, α w.1.1) → α u.1 → ℝ≥0∞ :=
  fun u pa a ↦ K u.1
    (fun w ↦ pa ⟨⟨w.1, hU (Digraph.mem_inNeighborSet_iff.mp w.2) u.2⟩,
      Digraph.mem_inNeighborSet_iff.mpr (Digraph.induce_adj.mpr
        (Digraph.mem_inNeighborSet_iff.mp w.2))⟩)
    a

private lemma isCondDensityFamily_restrict [∀ v, MeasurableSpace (α v)]
    {D : Digraph V} {U : Set V} (hU : D.IsAncestral U)
    {ν : ∀ v : V, Measure (α v)}
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ≥0∞}
    (hK : IsCondDensityFamily D ν K) :
    IsCondDensityFamily (D.induce U) (fun u : U ↦ ν u.1) (restrictCondDensity hU K) := by
  refine ⟨fun u ↦ ?_, fun u pa ↦ hK.2 u.1 _⟩
  exact (hK.1 u.1).comp (Measurable.prodMk
    (measurable_pi_iff.mpr fun w ↦
      (measurable_pi_apply
        (⟨⟨w.1, hU (Digraph.mem_inNeighborSet_iff.mp w.2) u.2⟩,
          Digraph.mem_inNeighborSet_iff.mpr (Digraph.induce_adj.mpr
            (Digraph.mem_inNeighborSet_iff.mp w.2))⟩ :
          (D.induce U).inNeighborSet u)).comp measurable_fst)
    measurable_snd)

private lemma lintegral_bayesianJointDensity_compl_eq_one_aux :
    ∀ (k : ℕ) {V : Type*} [Fintype V] {α : V → Type*} [∀ v, MeasurableSpace (α v)]
      {D : Digraph V}, D.IsAcyclic →
      ∀ {ν : ∀ v : V, Measure (α v)} [∀ v, SigmaFinite (ν v)]
        {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ≥0∞},
        IsCondDensityFamily D ν K →
        ∀ {U : Set V} [DecidablePred (· ∈ U)], D.IsAncestral U →
          Fintype.card (Uᶜ : Set V) = k →
          ∀ (y : ∀ u : U, α u.1),
      ∫⁻ z : (∀ w : (Uᶜ : Set V), α w.1),
        ∏ w : (Uᶜ : Set V),
          K w.1
            (fun p ↦
              (MeasurableEquiv.piEquivPiSubtypeProd α (fun v ↦ v ∈ U)).symm (y, z) p.1)
            (z w) ∂(Measure.pi fun w : (Uᶜ : Set V) ↦ ν w.1) = 1
  | 0, V, _, α, _, D, hD, ν, _, K, hK, U, _, hU, hk, y => by
    have hempty : IsEmpty (Uᶜ : Set V) := Fintype.card_eq_zero_iff.mp hk
    have hprod : (fun z : (∀ w : (Uᶜ : Set V), α w.1) ↦
        ∏ w : (Uᶜ : Set V),
          K w.1
            (fun p ↦
              (MeasurableEquiv.piEquivPiSubtypeProd α (fun v ↦ v ∈ U)).symm (y, z) p.1)
            (z w)) = fun _ ↦ 1 := by
      funext z; rw [Finset.univ_eq_empty_iff.mpr hempty, Finset.prod_empty]
    rw [hprod, lintegral_const, Measure.pi_univ]; simp
  | k + 1, V, _, α, _, D, hD, ν, _, K, hK, U, hdecU, hU, hk, y => by
    have hne : Nonempty (Uᶜ : Set V) := Fintype.card_pos_iff.mp (by omega)
    let T : Finset V := Finset.univ.filter (fun v : V ↦ v ∉ U)
    have hTne : T.Nonempty := ⟨hne.some.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.some.2⟩⟩
    have htrans : IsTrans V (Relation.TransGen D.Adj) :=
      ⟨fun _ _ _ ↦ Relation.TransGen.trans⟩
    have hirrefl : Std.Irrefl (Relation.TransGen D.Adj) := ⟨fun v hv ↦ hD v hv⟩
    have hwf : WellFounded (Relation.TransGen D.Adj) :=
      Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen D.Adj)
    let s : V := hwf.min T hTne
    have hsT : s ∈ T := hwf.min_mem T hTne
    have hs_not_U : s ∉ U := (Finset.mem_filter.mp hsT).2
    have hpa_s : D.inNeighborSet s ⊆ U := by
      intro t ht; by_contra htU
      exact hwf.not_lt_min T (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htU⟩))
        (Relation.TransGen.single (Digraph.mem_inNeighborSet_iff.mp ht))
    let : DecidableEq V := Classical.decEq V
    let U' : Set V := insert s U
    have hU' : D.IsAncestral U' := by
      intro u v huv hv
      rcases hv with rfl | hv
      · exact Or.inr (hpa_s (Digraph.mem_inNeighborSet_iff.mp huv))
      · exact Or.inr (hU huv hv)
    let eS := MeasurableEquiv.piEquivPiSubtypeProd (fun w : (Uᶜ : Set V) ↦ α w.1)
      (fun w ↦ w.1 = s)
    let w₀ : (Uᶜ : Set V) := ⟨s, hs_not_U⟩
    let eHead : (∀ w : {w : (Uᶜ : Set V) // w.1 = s}, α w.1.1) ≃ᵐ α s :=
      { toFun := fun f ↦ f ⟨w₀, rfl⟩
        invFun := fun a w ↦ cast (congrArg α w.2.symm) a
        left_inv := fun f ↦ funext fun w ↦ by
          have hw : w = ⟨w₀, rfl⟩ := Subtype.ext (Subtype.ext w.2)
          subst hw; rfl
        right_inv := fun _ ↦ rfl
        measurable_toFun := measurable_pi_apply (⟨w₀, rfl⟩ : {w : (Uᶜ : Set V) // w.1 = s})
        measurable_invFun := measurable_pi_iff.mpr fun w ↦ by
          have hw : w = ⟨w₀, rfl⟩ := Subtype.ext (Subtype.ext w.2)
          subst hw; exact measurable_id }
    have hmp_head : MeasurePreserving eHead
        (Measure.pi fun w : {w : (Uᶜ : Set V) // w.1 = s} ↦ ν w.1.1) (ν s) := by
      refine ⟨eHead.measurable, Measure.ext fun A hA ↦ ?_⟩
      rw [Measure.map_apply eHead.measurable hA]
      have hpre : eHead ⁻¹' A =
          Set.univ.pi (fun w ↦ cast (congrArg (fun t ↦ Set (α t)) w.2.symm) A) := by
        ext f; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, eHead,
          MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        exact ⟨fun hf w ↦ by
            have hw : w = ⟨w₀, rfl⟩ := Subtype.ext (Subtype.ext w.2); subst hw; exact hf,
          fun hf ↦ hf ⟨w₀, rfl⟩⟩
      rw [hpre, Measure.pi_pi, Finset.prod_eq_single (⟨w₀, rfl⟩ : {w : (Uᶜ : Set V) // w.1 = s})
        (fun b _ hb ↦ (hb (Subtype.ext (Subtype.ext b.2))).elim)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rfl
    let tailEquiv : {w : (Uᶜ : Set V) // w.1 ≠ s} ≃ (U'ᶜ : Set V) :=
      { toFun := fun w ↦ ⟨w.1.1, fun hw ↦ hw.elim w.2 w.1.2⟩
        invFun := fun w ↦ ⟨⟨w.1, fun hw ↦ w.2 (Or.inr hw)⟩, fun hws ↦ w.2 (Or.inl hws)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hk' : Fintype.card (U'ᶜ : Set V) = k := by
      have hsum := Fintype.card_subtype_compl (fun w : (Uᶜ : Set V) ↦ w.1 = s)
      have hcard1 : Fintype.card {w : (Uᶜ : Set V) // w.1 = s} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨w₀, rfl⟩, fun w ↦ Subtype.ext (Subtype.ext w.2)⟩
      have hcard_ne : Fintype.card {w : (Uᶜ : Set V) // w.1 ≠ s} =
          Fintype.card {w : (Uᶜ : Set V) // ¬ w.1 = s} := Fintype.card_congr (Equiv.refl _)
      rw [← Fintype.card_congr tailEquiv, hcard_ne, hsum, hcard1, hk]
      omega
    let eTail : (∀ w : {w : (Uᶜ : Set V) // w.1 ≠ s}, α w.1.1) ≃ᵐ
        (∀ w : (U'ᶜ : Set V), α w.1) :=
      { toFun := fun f w ↦ f (tailEquiv.symm w)
        invFun := fun g w ↦ g (tailEquiv w)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        measurable_toFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
        measurable_invFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _ }
    have hmp_tail : MeasurePreserving eTail
        (Measure.pi fun w : {w : (Uᶜ : Set V) // w.1 ≠ s} ↦ ν w.1.1)
        (Measure.pi fun w : (U'ᶜ : Set V) ↦ ν w.1) := by
      refine ⟨eTail.measurable, (Measure.pi_eq fun S hS ↦ ?_).symm⟩
      rw [Measure.map_apply eTail.measurable (MeasurableSet.univ_pi hS)]
      have hpre : eTail ⁻¹' (Set.univ.pi S) =
          Set.univ.pi (fun w : {w : (Uᶜ : Set V) // w.1 ≠ s} ↦ S (tailEquiv w)) := by
        ext f
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, eTail,
          MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        exact ⟨fun hf w ↦ hf (tailEquiv w), fun hf w ↦ hf (tailEquiv.symm w)⟩
      rw [hpre, Measure.pi_pi]
      exact Fintype.prod_equiv tailEquiv _ _ fun _ ↦ rfl
    let eAll := eS.trans (eHead.prodCongr eTail)
    have hmp_all : MeasurePreserving eAll
        (Measure.pi fun w : (Uᶜ : Set V) ↦ ν w.1)
        ((ν s).prod (Measure.pi fun w : (U'ᶜ : Set V) ↦ ν w.1)) :=
      (hmp_head.prod hmp_tail).comp (measurePreserving_piEquivPiSubtypeProd _ _)
    let eU := MeasurableEquiv.piEquivPiSubtypeProd α (fun v ↦ v ∈ U)
    let eU' := MeasurableEquiv.piEquivPiSubtypeProd α (fun v ↦ v ∈ U')
    have heAll_head : ∀ a z', eAll.symm (a, z') w₀ = a := fun a z' ↦
      congr_arg Prod.fst (eAll.apply_symm_apply (a, z'))
    have heAll_tail : ∀ a z' (w : {w : (Uᶜ : Set V) // w.1 ≠ s}),
        eAll.symm (a, z') w.1 = z' (tailEquiv w) := fun a z' w ↦
      congr_fun (congr_arg Prod.snd (eAll.apply_symm_apply (a, z'))) (tailEquiv w)
    have heU_in : ∀ (y0 : ∀ u : U, α u.1) z (v : V) (hv : v ∈ U),
        eU.symm (y0, z) v = y0 ⟨v, hv⟩ := fun y0 z v hv ↦
      congr_fun (congr_arg Prod.fst (eU.apply_symm_apply (y0, z))) ⟨v, hv⟩
    have heU_out : ∀ (y0 : ∀ u : U, α u.1) z (v : V) (hv : v ∉ U),
        eU.symm (y0, z) v = z ⟨v, hv⟩ := fun y0 z v hv ↦
      congr_fun (congr_arg Prod.snd (eU.apply_symm_apply (y0, z))) ⟨v, hv⟩
    have heU'_in : ∀ (y0 : ∀ u : U', α u.1) z (v : V) (hv : v ∈ U'),
        eU'.symm (y0, z) v = y0 ⟨v, hv⟩ := fun y0 z v hv ↦
      congr_fun (congr_arg Prod.fst (eU'.apply_symm_apply (y0, z))) ⟨v, hv⟩
    have heU'_out : ∀ (y0 : ∀ u : U', α u.1) z (v : V) (hv : v ∉ U'),
        eU'.symm (y0, z) v = z ⟨v, hv⟩ := fun y0 z v hv ↦
      congr_fun (congr_arg Prod.snd (eU'.apply_symm_apply (y0, z))) ⟨v, hv⟩
    let extY : α s → (∀ u : U', α u.1) := fun a u ↦
      if hu : u.1 = s then cast (congrArg α hu.symm) a
      else y ⟨u.1, by rcases u.2 with h | hmem; exacts [(hu h).elim, hmem]⟩
    have hcomb_eq : ∀ (a : α s) (z' : ∀ w : (U'ᶜ : Set V), α w.1),
        eU.symm (y, eAll.symm (a, z')) = eU'.symm (extY a, z') := by
      intro a z'; funext v
      by_cases hvU : v ∈ U
      · have hvs : v ≠ s := fun hvs ↦ hs_not_U (hvs ▸ hvU)
        rw [heU_in _ _ v hvU, heU'_in _ _ v (Or.inr hvU)]
        simp [extY, hvs]
      · by_cases hvs : v = s
        · subst hvs
          rw [heU_out _ _ s hvU, heU'_in _ _ s (Or.inl rfl)]
          change eAll.symm (a, z') w₀ = _
          rw [heAll_head]
          simp [extY]
        · have hvU' : v ∉ U' := fun h ↦ h.elim hvs hvU
          rw [heU_out _ _ v hvU, heU'_out _ _ v hvU']
          exact heAll_tail a z' ⟨⟨v, hvU⟩, hvs⟩
    let g : α s × (∀ w : (U'ᶜ : Set V), α w.1) → ℝ≥0∞ := fun p ↦
      K s (fun q ↦ y ⟨q.1, hpa_s q.2⟩) p.1 *
        ∏ w : (U'ᶜ : Set V), K w.1 (fun q ↦ eU'.symm (extY p.1, p.2) q.1) (p.2 w)
    have hfun_eq : ∀ z : ∀ w : (Uᶜ : Set V), α w.1,
        (∏ w : (Uᶜ : Set V),
          K w.1 (fun q ↦ eU.symm (y, z) q.1) (z w)) = g (eAll z) := by
      intro z
      obtain ⟨⟨a, z'⟩, rfl⟩ : ∃ p, eAll.symm p = z := ⟨eAll z, eAll.symm_apply_apply z⟩
      simp only [eAll.apply_symm_apply, g]
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun w : (Uᶜ : Set V) ↦ w.1 = s)]
      congr 1
      · rw [Finset.prod_eq_single (⟨w₀, rfl⟩ : {w : (Uᶜ : Set V) // w.1 = s})
          (fun b _ hb ↦ (hb (Subtype.ext (Subtype.ext b.2))).elim)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        have hpa_eq : (fun q : D.inNeighborSet w₀.1 ↦
            eU.symm (y, eAll.symm (a, z')) q.1) =
            fun q : D.inNeighborSet w₀.1 ↦ y ⟨q.1, hpa_s q.2⟩ :=
          funext fun q ↦ heU_in _ _ q.1 (hpa_s q.2)
        rw [hpa_eq, heAll_head]
      · refine Fintype.prod_equiv tailEquiv _ _ fun w ↦ ?_
        rw [hcomb_eq a z', heAll_tail a z' w]
        rfl
    have hg_meas : Measurable g := by
      have hm1 : Measurable (fun p : α s × (∀ w : (U'ᶜ : Set V), α w.1) ↦
          K s (fun q ↦ y ⟨q.1, hpa_s q.2⟩) p.1) :=
        (hK.1 s).comp (measurable_const.prodMk measurable_fst)
      have hm_comb : Measurable (fun p : α s × (∀ w : (U'ᶜ : Set V), α w.1) ↦
          eU'.symm (extY p.1, p.2)) := by
        refine measurable_pi_iff.mpr fun v ↦ ?_
        by_cases hvU : v ∈ U
        · have hvs : v ≠ s := fun hvs ↦ hs_not_U (hvs ▸ hvU)
          have hconst : (fun p : α s × (∀ w : (U'ᶜ : Set V), α w.1) ↦
              eU'.symm (extY p.1, p.2) v) = fun _ ↦ y ⟨v, hvU⟩ := funext fun p ↦ by
            rw [heU'_in _ _ v (Or.inr hvU)]; simp [extY, hvs]
          rw [hconst]; exact measurable_const
        · by_cases hvs : v = s
          · subst hvs
            have heq : (fun p : α s × (∀ w : (U'ᶜ : Set V), α w.1) ↦
                eU'.symm (extY p.1, p.2) s) = fun p ↦ p.1 := funext fun p ↦ by
              rw [heU'_in _ _ s (Or.inl rfl)]; simp [extY]
            rw [heq]; exact measurable_fst
          · have hvU' : v ∉ U' := fun h ↦ h.elim hvs hvU
            have heq : (fun p : α s × (∀ w : (U'ᶜ : Set V), α w.1) ↦
                eU'.symm (extY p.1, p.2) v) = fun p ↦ p.2 ⟨v, hvU'⟩ := funext fun p ↦
              heU'_out _ _ v hvU'
            rw [heq]; exact (measurable_pi_apply _).comp measurable_snd
      have hm2 : Measurable (fun p : α s × (∀ w : (U'ᶜ : Set V), α w.1) ↦
          ∏ w : (U'ᶜ : Set V),
            K w.1 (fun q ↦ eU'.symm (extY p.1, p.2) q.1) (p.2 w)) :=
        Finset.measurable_prod (Finset.univ : Finset (U'ᶜ : Set V)) fun w _ ↦
          (hK.1 w.1).comp (Measurable.prodMk
            (measurable_pi_iff.mpr fun q ↦ (measurable_pi_apply q.1).comp hm_comb)
            ((measurable_pi_apply w).comp measurable_snd))
      exact hm1.mul hm2
    have hfun_eq' : (fun z : ∀ w : (Uᶜ : Set V), α w.1 ↦
        ∏ w : (Uᶜ : Set V),
          K w.1
            (fun p ↦ (MeasurableEquiv.piEquivPiSubtypeProd α (fun v ↦ v ∈ U)).symm (y, z) p.1)
            (z w)) = fun z ↦ g (eAll z) :=
      funext fun z ↦ by dsimp only [eU] at hfun_eq; exact hfun_eq z
    rw [hfun_eq', hmp_all.lintegral_comp hg_meas, lintegral_prod _ hg_meas.aemeasurable]
    have hinner : ∀ a : α s,
        (∫⁻ z' : ∀ w : (U'ᶜ : Set V), α w.1, g (a, z')
          ∂(Measure.pi fun w : (U'ᶜ : Set V) ↦ ν w.1)) =
        K s (fun q ↦ y ⟨q.1, hpa_s q.2⟩) a := by
      intro a; dsimp only [g]
      rw [lintegral_const_mul _ (Finset.measurable_prod _ fun w _ ↦ by
        have hcomb_a :=
          eU'.symm.measurable.comp ((measurable_const (a := extY a)).prodMk measurable_id)
        exact (hK.1 w.1).comp (Measurable.prodMk
          (measurable_pi_iff.mpr fun q ↦ (measurable_pi_apply q.1).comp hcomb_a)
          (measurable_pi_apply w))),
        lintegral_bayesianJointDensity_compl_eq_one_aux k hD hK hU' hk' (extY a), mul_one]
    simp_rw [hinner]; exact hK.2 s _

/-- Every measure admitting a Bayesian network density factorization over an acyclic digraph `D`
is a probability measure. -/
theorem HasMeasureBayesianFactorization.isProbabilityMeasure
    [Fintype V] [∀ v, MeasurableSpace (α v)] {D : Digraph V} {P : Measure (∀ v : V, α v)}
    (hfac : HasMeasureBayesianFactorization D P) (hD : D.IsAcyclic) :
    IsProbabilityMeasure P := by
  classical
  rcases hfac with ⟨ν, hν, K, hK, rfl⟩
  refine ⟨?_⟩
  rw [withDensity_apply (bayesianJointDensity D K) MeasurableSet.univ, setLIntegral_univ]
  have hU : D.IsAncestral (∅ : Set V) := fun _ _ _ hv ↦ hv
  have hk : Fintype.card ((∅ : Set V)ᶜ : Set V) = Fintype.card V := by
    let eqv : ((∅ : Set V)ᶜ : Set V) ≃ V :=
      ⟨Subtype.val, fun v ↦ ⟨v, Set.notMem_empty v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact Fintype.card_congr eqv
  let e0 := MeasurableEquiv.piEquivPiSubtypeProd α (fun v : V ↦ v ∈ (∅ : Set V))
  let y0 : ∀ u : (∅ : Set V), α u.1 := fun u ↦ u.2.elim
  have he0_out : ∀ z (w : ((∅ : Set V)ᶜ : Set V)), e0.symm (y0, z) w.1 = z w := fun z w ↦
    congr_fun (congr_arg Prod.snd (e0.apply_symm_apply (y0, z))) w
  let eEmpty : (∀ w : ((∅ : Set V)ᶜ : Set V), α w.1) ≃ᵐ (∀ v : V, α v) :=
    { toFun := fun z ↦ e0.symm (y0, z)
      invFun := fun x w ↦ x w.1
      left_inv := fun z ↦ funext fun w ↦ he0_out z w
      right_inv := fun x ↦ e0.injective (Prod.ext (funext fun u ↦ u.2.elim) rfl)
      measurable_toFun :=
        e0.symm.measurable.comp ((measurable_const (a := y0)).prodMk measurable_id)
      measurable_invFun := measurable_pi_iff.mpr fun w ↦ measurable_pi_apply w.1 }
  have hmp_empty : MeasurePreserving eEmpty
      (Measure.pi fun w : ((∅ : Set V)ᶜ : Set V) ↦ ν w.1) (Measure.pi ν) := by
    refine ⟨eEmpty.measurable, (Measure.pi_eq fun S hS ↦ ?_).symm⟩
    rw [Measure.map_apply eEmpty.measurable (MeasurableSet.univ_pi hS)]
    have hpre : eEmpty ⁻¹' (Set.univ.pi S) =
        Set.univ.pi (fun w : ((∅ : Set V)ᶜ : Set V) ↦ S w.1) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, eEmpty,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      exact ⟨fun hz w ↦ he0_out z w ▸ hz w.1,
        fun hz v ↦ (he0_out z ⟨v, Set.notMem_empty v⟩).symm ▸ hz ⟨v, Set.notMem_empty v⟩⟩
    rw [hpre, Measure.pi_pi]
    let eqv : ((∅ : Set V)ᶜ : Set V) ≃ V :=
      ⟨Subtype.val, fun v ↦ ⟨v, Set.notMem_empty v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact Fintype.prod_equiv eqv _ _ fun _ ↦ rfl
  rw [← hmp_empty.lintegral_comp (measurable_bayesianJointDensity hK)]
  have haux := lintegral_bayesianJointDensity_compl_eq_one_aux (Fintype.card V) hD hK hU hk y0
  have heq : (fun z : (∀ w : ((∅ : Set V)ᶜ : Set V), α w.1) ↦
      bayesianJointDensity D K (eEmpty z)) = fun z ↦
      ∏ w : ((∅ : Set V)ᶜ : Set V),
        K w.1 (fun p ↦ e0.symm (y0, z) p.1) (z w) := by
    funext z
    dsimp only [eEmpty, bayesianJointDensity]
    let eqv : ((∅ : Set V)ᶜ : Set V) ≃ V :=
      ⟨Subtype.val, fun v ↦ ⟨v, Set.notMem_empty v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    refine (Fintype.prod_equiv eqv _ _ fun w ↦ ?_).symm
    simp only [eqv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [he0_out z w]
  rw [heq]
  exact haux

private lemma map_withDensity_bayesianJointDensity_induce [Fintype V]
    [∀ v, MeasurableSpace (α v)]
    {D : Digraph V} (hD : D.IsAcyclic)
    {ν : ∀ v : V, Measure (α v)} [∀ v, SigmaFinite (ν v)]
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ≥0∞}
    (hK : IsCondDensityFamily D ν K) {U : Set V} [DecidablePred (· ∈ U)]
    (hU : D.IsAncestral U) :
    ((Measure.pi ν).withDensity (bayesianJointDensity D K)).map
        (fun x (u : U) ↦ x u.1) =
      (Measure.pi fun u : U ↦ ν u.1).withDensity
        (bayesianJointDensity (D.induce U) (restrictCondDensity hU K)) := by
  have hm_proj : Measurable (fun x : ∀ v, α v ↦ fun u : U ↦ x u.1) :=
    measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hm_proj hs,
    withDensity_apply (bayesianJointDensity D K) (hm_proj hs), withDensity_apply _ hs]
  let eU := MeasurableEquiv.piEquivPiSubtypeProd α (fun v ↦ v ∈ U)
  have heU_in : ∀ (y : ∀ u : U, α u.1) z (v : V) (hv : v ∈ U),
      eU.symm (y, z) v = y ⟨v, hv⟩ := fun y z v hv ↦
    congr_fun (congr_arg Prod.fst (eU.apply_symm_apply (y, z))) ⟨v, hv⟩
  have heU_out : ∀ (y : ∀ u : U, α u.1) z (v : V) (hv : v ∉ U),
      eU.symm (y, z) v = z ⟨v, hv⟩ := fun y z v hv ↦
    congr_fun (congr_arg Prod.snd (eU.apply_symm_apply (y, z))) ⟨v, hv⟩
  have hmp_eU := measurePreserving_piEquivPiSubtypeProd ν (fun v ↦ v ∈ U)
  have hpre : (fun x : ∀ v, α v ↦ fun u : U ↦ x u.1) ⁻¹' s = eU ⁻¹' (s ×ˢ Set.univ) := by
    ext x; simp [eU, MeasurableEquiv.piEquivPiSubtypeProd]
  rw [hpre, ← lintegral_indicator (hmp_eU.measurable (hs.prod MeasurableSet.univ))]
  have hcomp : (eU ⁻¹' (s ×ˢ Set.univ)).indicator (bayesianJointDensity D K) =
      fun x ↦ (s ×ˢ Set.univ).indicator (bayesianJointDensity D K ∘ eU.symm) (eU x) := by
    ext x; by_cases hx : eU x ∈ s ×ˢ Set.univ <;> simp [hx]
  rw [hcomp, hmp_eU.lintegral_comp
    (((measurable_bayesianJointDensity hK).comp eU.symm.measurable).indicator
      (hs.prod MeasurableSet.univ)),
    lintegral_indicator (hs.prod MeasurableSet.univ),
    setLIntegral_prod _
      ((measurable_bayesianJointDensity hK).comp eU.symm.measurable).aemeasurable]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  have hsplit : ∀ z : ∀ w : (Uᶜ : Set V), α w.1,
      bayesianJointDensity D K (eU.symm (y, z)) =
        bayesianJointDensity (D.induce U) (restrictCondDensity hU K) y *
          ∏ w : (Uᶜ : Set V), K w.1 (fun p ↦ eU.symm (y, z) p.1) (z w) := by
    intro z; dsimp only [bayesianJointDensity]
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : V ↦ v ∈ U)]
    congr 1
    · refine Finset.prod_congr rfl fun u _ ↦ ?_
      have hx_u : eU.symm (y, z) u.1 = y u := heU_in y z u.1 u.2
      have hpa : (fun w : D.inNeighborSet u.1 ↦ eU.symm (y, z) w.1) =
          fun w : D.inNeighborSet u.1 ↦
            y ⟨w.1, hU (Digraph.mem_inNeighborSet_iff.mp w.2) u.2⟩ :=
        funext fun w : D.inNeighborSet u.1 ↦
          heU_in y z w.1 (hU (Digraph.mem_inNeighborSet_iff.mp w.2) u.2)
      rw [hx_u, hpa]; rfl
    · refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [heU_out y z w.1 w.2]
  dsimp only [Function.comp_apply]
  simp_rw [hsplit]
  have hcompl : ∫⁻ z : (∀ w : {w : V // w ∉ U}, α w.1),
      ∏ w : {w : V // w ∉ U}, K w.1 (fun p ↦ eU.symm (y, z) p.1) (z w)
        ∂(Measure.pi fun w : {w : V // w ∉ U} ↦ ν w.1) = 1 :=
    lintegral_bayesianJointDensity_compl_eq_one_aux
      (Fintype.card (Uᶜ : Set V)) hD hK hU rfl y
  rw [setLIntegral_univ, lintegral_const_mul _ (Finset.measurable_prod _ fun w _ ↦ by
    have hcomb := eU.symm.measurable.comp ((measurable_const (a := y)).prodMk measurable_id)
    exact (hK.1 w.1).comp (Measurable.prodMk
      (measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.1).comp hcomb)
      (measurable_pi_apply w)))]
  refine (congrArg (bayesianJointDensity (D.induce U) (restrictCondDensity hU K) y * ·)
    ?_).trans (mul_one _)
  convert hcompl

private lemma subsigmaCondIndep_comap_of_map
    {Ω Ω' : Type*} {m' m₁ m₂ : MeasurableSpace Ω'}
    [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {π : Ω → Ω'} (hπ : Measurable π)
    (hm' : m' ≤ mΩ') (hm₁ : m₁ ≤ mΩ') (hm₂ : m₂ ≤ mΩ')
    (hCI : SubsigmaCondIndep m' m₁ m₂ (P.map π)) :
    SubsigmaCondIndep (m'.comap π) (m₁.comap π) (m₂.comap π) P := by
  have : IsProbabilityMeasure (P.map π) := inferInstance
  have hm'p : m'.comap π ≤ mΩ := (MeasurableSpace.comap_mono hm').trans hπ.comap_le
  have hmap_ce : ∀ {s : Set Ω'}, MeasurableSet s →
      P[(π ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | m'.comap π] =ᵐ[P]
        fun x ↦ ((P.map π)[s.indicator (fun _ ↦ (1 : ℝ)) | m']) (π x) := by
    intro s hs
    let g' := (P.map π)[s.indicator (fun _ ↦ (1 : ℝ)) | m']
    have hg'_m : StronglyMeasurable[m'] g' := stronglyMeasurable_condExp
    have hg_int : Integrable (fun x ↦ g' (π x)) P :=
      (integrable_map_measure (hg'_m.mono hm').aestronglyMeasurable
        hπ.aemeasurable).mp integrable_condExp
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm'p
      ((integrable_const (1 : ℝ)).indicator (hπ hs))
      (fun u _ _ ↦ hg_int.integrableOn) ?_
      ((hg'_m.comp_measurable (comap_measurable π)).aestronglyMeasurable)).symm
    rintro u ⟨r, hr, rfl⟩ _
    have hint_f : AEStronglyMeasurable (s.indicator (fun _ ↦ (1 : ℝ))) (P.map π) :=
      (stronglyMeasurable_const.indicator hs).aestronglyMeasurable
    have hcomp : ∀ x, s.indicator (fun _ ↦ (1 : ℝ)) (π x) =
        (π ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
      by_cases hx : π x ∈ s <;> simp [hx]
    simp_rw [← hcomp]
    rw [← setIntegral_map (hm' r hr) (hg'_m.mono hm').aestronglyMeasurable hπ.aemeasurable,
      ← setIntegral_map (hm' r hr) hint_f hπ.aemeasurable]
    exact setIntegral_condExp hm' ((integrable_const (1 : ℝ)).indicator hs) hr
  rintro t₁ ⟨s₁, hs₁, rfl⟩ t₂ ⟨s₂, hs₂, rfl⟩
  have h1 := hmap_ce (hm₁ s₁ hs₁)
  have h2 := hmap_ce (hm₂ s₂ hs₂)
  have h12 : P[(π ⁻¹' s₁ ∩ π ⁻¹' s₂).indicator (fun _ ↦ (1 : ℝ)) | m'.comap π] =ᵐ[P]
      fun x ↦ ((P.map π)[(s₁ ∩ s₂).indicator (fun _ ↦ (1 : ℝ)) | m']) (π x) := by
    simpa only [Set.preimage_inter] using hmap_ce ((hm₁ s₁ hs₁).inter (hm₂ s₂ hs₂))
  have hci' := ae_of_ae_map hπ.aemeasurable (hCI hs₁ hs₂)
  have hmul : (fun x ↦ ((P.map π)[s₁.indicator (fun _ ↦ (1 : ℝ)) | m'] *
      (P.map π)[s₂.indicator (fun _ ↦ (1 : ℝ)) | m']) (π x)) =ᵐ[P]
      P[(π ⁻¹' s₁).indicator (fun _ ↦ (1 : ℝ)) | m'.comap π] *
        P[(π ⁻¹' s₂).indicator (fun _ ↦ (1 : ℝ)) | m'.comap π] := by
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [Pi.mul_apply] at hx1 hx2 ⊢
    rw [hx1, hx2]
  exact (h12.trans hci').trans hmul

private lemma blockSigma_eq_comap_domRestrict {V' : Type*} {β : V' → Type*}
    [∀ v, MeasurableSpace (β v)] (S : Set V') :
    blockSigma (fun v (x : ∀ w, β w) ↦ x v) S =
      MeasurableSpace.comap (S.domRestrict (π := β)) MeasurableSpace.pi :=
  blockSigma_eq_comap_restrict (fun v (x : ∀ w, β w) ↦ x v) S

private lemma blockCondIndep_of_density_prod
    {U : Type*} [Fintype U] {β : U → Type*} [∀ u, MeasurableSpace (β u)]
    {ν : ∀ u, Measure (β u)} [∀ u, SigmaFinite (ν u)]
    {P : Measure (∀ u, β u)} [IsProbabilityMeasure P]
    {F H : (∀ u, β u) → ℝ≥0∞} (hF_m : Measurable F) (hH_m : Measurable H)
    {U_A U_B C : Set U} (hAB : Disjoint U_A U_B) (hAC : Disjoint U_A C)
    (hBC : Disjoint U_B C) (hcov : U_A ∪ U_B ∪ C = Set.univ)
    (hF_dep : DependsOn F (U_A ∪ C)) (hH_dep : DependsOn H (U_B ∪ C))
    (hP : P = (Measure.pi ν).withDensity (fun y ↦ F y * H y)) :
    blockCondIndep (fun u (y : ∀ w, β w) ↦ y u) P U_A U_B C := by
  classical
  have hne : Nonempty (∀ u, β u) := Measure.nonempty_of_neZero P
  let y₀ : ∀ u, β u := Classical.arbitrary _
  let eC := MeasurableEquiv.piEquivPiSubtypeProd β (fun u ↦ u ∈ C)
  let eAB := MeasurableEquiv.piEquivPiSubtypeProd (fun u : (Cᶜ : Set U) ↦ β u.1)
    (fun u ↦ u.1 ∈ U_A)
  let eqA : {u : (Cᶜ : Set U) // u.1 ∈ U_A} ≃ U_A :=
    ⟨fun u ↦ ⟨u.1.1, u.2⟩, fun u ↦ ⟨⟨u.1, Set.disjoint_left.mp hAC u.2⟩, u.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eqB : {u : (Cᶜ : Set U) // u.1 ∉ U_A} ≃ U_B :=
    ⟨fun u ↦ ⟨u.1.1, by
        have hmem : u.1.1 ∈ U_A ∪ U_B ∪ C := hcov ▸ Set.mem_univ u.1.1
        rcases hmem with (hA | hB) | hC
        · exact (u.2 hA).elim
        · exact hB
        · exact (u.1.2 hC).elim⟩,
      fun u ↦ ⟨⟨u.1, Set.disjoint_left.mp hBC u.2⟩, Set.disjoint_right.mp hAB u.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eA : (∀ u : {u : (Cᶜ : Set U) // u.1 ∈ U_A}, β u.1.1) ≃ᵐ (∀ u : U_A, β u.1) :=
    ⟨⟨fun f u ↦ f (eqA.symm u), fun g u ↦ g (eqA u), fun _ ↦ rfl, fun _ ↦ rfl⟩,
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _,
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _⟩
  let eB : (∀ u : {u : (Cᶜ : Set U) // u.1 ∉ U_A}, β u.1.1) ≃ᵐ (∀ u : U_B, β u.1) :=
    ⟨⟨fun f u ↦ f (eqB.symm u), fun g u ↦ g (eqB u), fun _ ↦ rfl, fun _ ↦ rfl⟩,
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _,
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _⟩
  let e3 : (∀ u, β u) ≃ᵐ
      (∀ u : C, β u.1) × ((∀ u : U_A, β u.1) × (∀ u : U_B, β u.1)) :=
    eC.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (eAB.trans (eA.prodCongr eB)))
  have he3_apply : ∀ y, e3 y = (C.domRestrict y, (U_A.domRestrict y, U_B.domRestrict y)) :=
    fun _ ↦ rfl
  have he3_C : ∀ x_C x_A x_B (u : U) (hu : u ∈ C),
      e3.symm (x_C, x_A, x_B) u = x_C ⟨u, hu⟩ := fun x_C x_A x_B u hu ↦ by
    have h := congr_fun (congr_arg Prod.fst (e3.apply_symm_apply (x_C, x_A, x_B))) ⟨u, hu⟩
    simpa [he3_apply, Set.domRestrict] using h
  have he3_A : ∀ x_C x_A x_B (u : U) (hu : u ∈ U_A),
      e3.symm (x_C, x_A, x_B) u = x_A ⟨u, hu⟩ := fun x_C x_A x_B u hu ↦ by
    have h := congr_fun (congr_arg Prod.fst
      (congr_arg Prod.snd (e3.apply_symm_apply (x_C, x_A, x_B)))) ⟨u, hu⟩
    simpa [he3_apply, Set.domRestrict] using h
  have he3_B : ∀ x_C x_A x_B (u : U) (hu : u ∈ U_B),
      e3.symm (x_C, x_A, x_B) u = x_B ⟨u, hu⟩ := fun x_C x_A x_B u hu ↦ by
    have h := congr_fun (congr_arg Prod.snd
      (congr_arg Prod.snd (e3.apply_symm_apply (x_C, x_A, x_B)))) ⟨u, hu⟩
    simpa [he3_apply, Set.domRestrict] using h
  let μC : Measure (∀ u : C, β u.1) := Measure.pi fun u : C ↦ ν u.1
  let μA : Measure (∀ u : U_A, β u.1) := Measure.pi fun u : U_A ↦ ν u.1
  let μB : Measure (∀ u : U_B, β u.1) := Measure.pi fun u : U_B ↦ ν u.1
  have hmp_eA : MeasurePreserving eA
      (Measure.pi fun u : {u : (Cᶜ : Set U) // u.1 ∈ U_A} ↦ ν u.1.1) μA := by
    refine ⟨eA.measurable, (Measure.pi_eq fun S hS ↦ ?_).symm⟩
    rw [Measure.map_apply eA.measurable (MeasurableSet.univ_pi hS)]
    have hpre : eA ⁻¹' (Set.univ.pi S) = Set.univ.pi fun u ↦ S (eqA u) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, eA,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      exact ⟨fun hf u ↦ hf (eqA u), fun hf u ↦ hf (eqA.symm u)⟩
    rw [hpre, Measure.pi_pi]; exact Fintype.prod_equiv eqA _ _ fun _ ↦ rfl
  have hmp_eB : MeasurePreserving eB
      (Measure.pi fun u : {u : (Cᶜ : Set U) // u.1 ∉ U_A} ↦ ν u.1.1) μB := by
    refine ⟨eB.measurable, (Measure.pi_eq fun S hS ↦ ?_).symm⟩
    rw [Measure.map_apply eB.measurable (MeasurableSet.univ_pi hS)]
    have hpre : eB ⁻¹' (Set.univ.pi S) = Set.univ.pi fun u ↦ S (eqB u) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, eB,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      exact ⟨fun hf u ↦ hf (eqB u), fun hf u ↦ hf (eqB.symm u)⟩
    rw [hpre, Measure.pi_pi]; exact Fintype.prod_equiv eqB _ _ fun _ ↦ rfl
  have hmp_e3 : MeasurePreserving e3 (Measure.pi ν) (μC.prod (μA.prod μB)) :=
    ((MeasurePreserving.id μC).prod
      ((hmp_eA.prod hmp_eB).comp (measurePreserving_piEquivPiSubtypeProd _ _))).comp
      (measurePreserving_piEquivPiSubtypeProd ν (fun u ↦ u ∈ C))
  have hdom_m : ∀ T : Set U, Measurable (T.domRestrict (π := β)) := fun T ↦
    measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1
  let F0 : (∀ u : C, β u.1) × (∀ u : U_A, β u.1) → ℝ≥0∞ :=
    fun p ↦ F (e3.symm (p.1, p.2, U_B.domRestrict y₀))
  let H0 : (∀ u : C, β u.1) × (∀ u : U_B, β u.1) → ℝ≥0∞ :=
    fun p ↦ H (e3.symm (p.1, U_A.domRestrict y₀, p.2))
  have hF0_m : Measurable F0 := hF_m.comp (e3.symm.measurable.comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  have hH0_m : Measurable H0 := hH_m.comp (e3.symm.measurable.comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  have hF_eq : ∀ x_C x_A x_B, F (e3.symm (x_C, x_A, x_B)) = F0 (x_C, x_A) := by
    intro x_C x_A x_B; refine hF_dep fun u hu ↦ ?_
    rcases hu with huA | huC
    · rw [he3_A _ _ _ u huA, he3_A _ _ _ u huA]
    · rw [he3_C _ _ _ u huC, he3_C _ _ _ u huC]
  have hH_eq : ∀ x_C x_A x_B, H (e3.symm (x_C, x_A, x_B)) = H0 (x_C, x_B) := by
    intro x_C x_A x_B; refine hH_dep fun u hu ↦ ?_
    rcases hu with huB | huC
    · rw [he3_B _ _ _ u huB, he3_B _ _ _ u huB]
    · rw [he3_C _ _ _ u huC, he3_C _ _ _ u huC]
  have hmeas_int : ∀ {s_C : Set (∀ u : C, β u.1)} {s_A : Set (∀ u : U_A, β u.1)}
      {s_B : Set (∀ u : U_B, β u.1)},
      MeasurableSet s_C → MeasurableSet s_A → MeasurableSet s_B →
      P (C.domRestrict ⁻¹' s_C ∩ (U_A.domRestrict ⁻¹' s_A ∩ U_B.domRestrict ⁻¹' s_B)) =
        ∫⁻ x_C in s_C,
          (∫⁻ x_A in s_A, F0 (x_C, x_A) ∂μA) * (∫⁻ x_B in s_B, H0 (x_C, x_B) ∂μB) ∂μC := by
    intro s_C s_A s_B hsC hsA hsB
    rw [hP, withDensity_apply _ ((hdom_m C hsC).inter ((hdom_m U_A hsA).inter (hdom_m U_B hsB)))]
    have hpre : C.domRestrict ⁻¹' s_C ∩
        (U_A.domRestrict ⁻¹' s_A ∩ U_B.domRestrict ⁻¹' s_B) =
        e3 ⁻¹' (s_C ×ˢ (s_A ×ˢ s_B)) := by
      ext y; simp [he3_apply]
    rw [hpre, ← lintegral_indicator (hmp_e3.measurable (hsC.prod (hsA.prod hsB)))]
    have hcomp : (e3 ⁻¹' (s_C ×ˢ (s_A ×ˢ s_B))).indicator (fun y ↦ F y * H y) =
        fun y ↦ (s_C ×ˢ (s_A ×ˢ s_B)).indicator ((F * H) ∘ e3.symm) (e3 y) := by
      ext y; by_cases hy : e3 y ∈ s_C ×ˢ (s_A ×ˢ s_B) <;> simp [hy]
    rw [hcomp, hmp_e3.lintegral_comp
      (((hF_m.mul hH_m).comp e3.symm.measurable).indicator (hsC.prod (hsA.prod hsB))),
      lintegral_indicator (hsC.prod (hsA.prod hsB)),
      setLIntegral_prod _ ((hF_m.mul hH_m).comp e3.symm.measurable).aemeasurable]
    refine setLIntegral_congr_fun hsC fun x_C _ ↦ ?_
    rw [setLIntegral_prod (fun p ↦ ((F * H) ∘ e3.symm) (x_C, p))
      ((hF_m.mul hH_m).comp (e3.symm.measurable.comp
        ((measurable_const (a := x_C)).prodMk measurable_id))).aemeasurable]
    have hinner : ∀ x_A,
        (∫⁻ x_B in s_B, F (e3.symm (x_C, x_A, x_B)) * H (e3.symm (x_C, x_A, x_B)) ∂μB) =
        F0 (x_C, x_A) * ∫⁻ x_B in s_B, H0 (x_C, x_B) ∂μB := fun x_A ↦ by
      simp_rw [hF_eq x_C x_A, hH_eq x_C x_A]
      exact lintegral_const_mul _ (hH0_m.comp ((measurable_const (a := x_C)).prodMk measurable_id))
    dsimp only [Function.comp_apply, Pi.mul_apply]
    simp_rw [hinner]
    exact lintegral_mul_const _ (hF0_m.comp ((measurable_const (a := x_C)).prodMk measurable_id))
  let ZA : (∀ u : C, β u.1) → ℝ≥0∞ := fun x_C ↦ ∫⁻ x_A, F0 (x_C, x_A) ∂μA
  let ZB : (∀ u : C, β u.1) → ℝ≥0∞ := fun x_C ↦ ∫⁻ x_B, H0 (x_C, x_B) ∂μB
  have hZA_m : Measurable ZA := hF0_m.lintegral_prod_right'
  have hZB_m : Measurable ZB := hH0_m.lintegral_prod_right'
  have htot : ∫⁻ x_C, ZA x_C * ZB x_C ∂μC = 1 := by
    have h1 := hmeas_int MeasurableSet.univ MeasurableSet.univ MeasurableSet.univ
    simp only [Set.preimage_univ, Set.inter_univ, setLIntegral_univ] at h1
    rw [← h1]; exact measure_univ
  have hZ_lt_top : ∀ᵐ x_C ∂μC, ZA x_C * ZB x_C < ⊤ :=
    ae_lt_top (hZA_m.mul hZB_m) (by rw [htot]; exact ENNReal.one_lt_top.ne)
  have hmC : blockSigma (fun u (y : ∀ w, β w) ↦ y u) C ≤ MeasurableSpace.pi :=
    blockSigma_le C fun u _ ↦ measurable_pi_apply u
  rintro t₁ ht₁ t₂ ht₂
  rw [blockSigma_eq_comap_domRestrict U_A] at ht₁
  rw [blockSigma_eq_comap_domRestrict U_B] at ht₂
  rcases ht₁ with ⟨s_A, hsA, rfl⟩
  rcases ht₂ with ⟨s_B, hsB, rfl⟩
  let NA : (∀ u : C, β u.1) → ℝ≥0∞ := fun x_C ↦ ∫⁻ x_A in s_A, F0 (x_C, x_A) ∂μA
  let NB : (∀ u : C, β u.1) → ℝ≥0∞ := fun x_C ↦ ∫⁻ x_B in s_B, H0 (x_C, x_B) ∂μB
  have hNA_m : Measurable NA := by
    have hfun : NA = fun x_C ↦ ∫⁻ x_A, s_A.indicator (fun a ↦ F0 (x_C, a)) x_A ∂μA := by
      funext x_C; exact (lintegral_indicator hsA (fun a ↦ F0 (x_C, a))).symm
    have hind : (fun p : (∀ u : C, β u.1) × (∀ u : U_A, β u.1) ↦
        s_A.indicator (fun a ↦ F0 (p.1, a)) p.2) = (Set.univ ×ˢ s_A).indicator F0 := by
      ext ⟨x_C, x_A⟩; by_cases ha : x_A ∈ s_A <;> simp [ha]
    have hm_ind : Measurable (fun p : (∀ u : C, β u.1) × (∀ u : U_A, β u.1) ↦
        s_A.indicator (fun a ↦ F0 (p.1, a)) p.2) :=
      hind ▸ hF0_m.indicator (MeasurableSet.univ.prod hsA)
    rw [hfun]
    exact hm_ind.lintegral_prod_right'
  have hNB_m : Measurable NB := by
    have hfun : NB = fun x_C ↦ ∫⁻ x_B, s_B.indicator (fun b ↦ H0 (x_C, b)) x_B ∂μB := by
      funext x_C; exact (lintegral_indicator hsB (fun b ↦ H0 (x_C, b))).symm
    have hind : (fun p : (∀ u : C, β u.1) × (∀ u : U_B, β u.1) ↦
        s_B.indicator (fun b ↦ H0 (p.1, b)) p.2) = (Set.univ ×ˢ s_B).indicator H0 := by
      ext ⟨x_C, x_B⟩; by_cases hb : x_B ∈ s_B <;> simp [hb]
    have hm_ind : Measurable (fun p : (∀ u : C, β u.1) × (∀ u : U_B, β u.1) ↦
        s_B.indicator (fun b ↦ H0 (p.1, b)) p.2) :=
      hind ▸ hH0_m.indicator (MeasurableSet.univ.prod hsB)
    rw [hfun]
    exact hm_ind.lintegral_prod_right'
  let qA : (∀ u : C, β u.1) → ℝ := fun x_C ↦ (NA x_C / ZA x_C).toReal
  let qB : (∀ u : C, β u.1) → ℝ := fun x_C ↦ (NB x_C / ZB x_C).toReal
  have hqA_m : Measurable qA := (hNA_m.div hZA_m).ennreal_toReal
  have hqB_m : Measurable qB := (hNB_m.div hZB_m).ennreal_toReal
  have hqA_bd : ∀ x_C, qA x_C ∈ Set.Icc (0 : ℝ) 1 := fun x_C ↦
    ⟨ENNReal.toReal_nonneg, (ENNReal.toReal_mono ENNReal.one_ne_top <|
      ENNReal.div_le_of_le_mul <| by
        rw [one_mul]; exact setLIntegral_le_lintegral _ _).trans_eq ENNReal.toReal_one⟩
  have hqB_bd : ∀ x_C, qB x_C ∈ Set.Icc (0 : ℝ) 1 := fun x_C ↦
    ⟨ENNReal.toReal_nonneg, (ENNReal.toReal_mono ENNReal.one_ne_top <|
      ENNReal.div_le_of_le_mul <| by
        rw [one_mul]; exact setLIntegral_le_lintegral _ _).trans_eq ENNReal.toReal_one⟩
  have hce_gen : ∀ (q : (∀ u : C, β u.1) → ℝ) (N_fn : (∀ u : C, β u.1) → ℝ≥0∞)
      (hq_m : Measurable q) (hq_bd : ∀ x_C, q x_C ∈ Set.Icc (0 : ℝ) 1)
      (t : Set (∀ u, β u)) (ht_m : MeasurableSet t)
      (hN_ae : ∀ᵐ x_C ∂μC, ENNReal.ofReal (q x_C) * (ZA x_C * ZB x_C) = N_fn x_C)
      (hP_eq : ∀ {s_C : Set (∀ u : C, β u.1)}, MeasurableSet s_C →
        P (C.domRestrict ⁻¹' s_C ∩ t) = ∫⁻ x_C in s_C, N_fn x_C ∂μC),
      (fun y ↦ q (C.domRestrict y)) =ᵐ[P] P[t.indicator (fun _ ↦ (1 : ℝ)) |
        blockSigma (fun u (y : ∀ w, β w) ↦ y u) C] := by
    intro q N_fn hq_m hq_bd t ht_m hN_ae hP_eq
    refine ae_eq_condExp_of_forall_setIntegral_eq hmC
      ((integrable_const (1 : ℝ)).indicator ht_m)
      (fun u _ _ ↦ (Integrable.of_mem_Icc 0 1
        (hq_m.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)).aemeasurable
        (ae_of_all _ fun y ↦ hq_bd _)).integrableOn)
      ?_ ?_
    · intro u hu _
      rw [blockSigma_eq_comap_domRestrict] at hu
      rcases hu with ⟨s_C, hsC, rfl⟩
      have hnonneg : ∀ y, 0 ≤ q (C.domRestrict y) := fun y ↦ (hq_bd _).1
      have hsm : AEStronglyMeasurable (fun y ↦ q (C.domRestrict y))
          (P.restrict (C.domRestrict ⁻¹' s_C)) :=
        (hq_m.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)).aestronglyMeasurable
      rw [setIntegral_indicator ht_m, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, hP_eq hsC,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg) hsm]
      congr 1
      have hcomp_m : Measurable (fun y ↦ ENNReal.ofReal (q (C.domRestrict y))) :=
        ENNReal.measurable_ofReal.comp
          (hq_m.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
      rw [hP, setLIntegral_withDensity_eq_setLIntegral_mul (Measure.pi ν)
        (f := fun y ↦ F y * H y) (hF_m.mul hH_m) hcomp_m (hdom_m C hsC)]
      have hpre : C.domRestrict ⁻¹' s_C = e3 ⁻¹' (s_C ×ˢ Set.univ) := by
        ext y; simp [he3_apply]
      rw [hpre, ← lintegral_indicator (hmp_e3.measurable (hsC.prod MeasurableSet.univ))]
      let g_ind : (∀ u, β u) → ℝ≥0∞ :=
        fun y ↦ ENNReal.ofReal (q (C.domRestrict y)) * (F y * H y)
      have hg_ind_m : Measurable g_ind := hcomp_m.mul (hF_m.mul hH_m)
      have hcomp : (e3 ⁻¹' (s_C ×ˢ Set.univ)).indicator
          ((fun y ↦ F y * H y) * fun y ↦ ENNReal.ofReal (q (C.domRestrict y))) =
          fun y ↦ (s_C ×ˢ Set.univ).indicator (g_ind ∘ e3.symm) (e3 y) := by
        ext y; by_cases hy : e3 y ∈ s_C ×ˢ Set.univ <;> simp [g_ind, hy, mul_comm]
      rw [hcomp, hmp_e3.lintegral_comp
        ((hg_ind_m.comp e3.symm.measurable).indicator (hsC.prod MeasurableSet.univ)),
        lintegral_indicator (hsC.prod MeasurableSet.univ),
        setLIntegral_prod _ (hg_ind_m.comp e3.symm.measurable).aemeasurable]
      refine setLIntegral_congr_fun_ae hsC ?_
      filter_upwards [hN_ae] with x_C hx _
      rw [setLIntegral_univ]
      dsimp only [Function.comp_apply]
      rw [lintegral_prod (fun p : (∀ u : U_A, β u.1) × (∀ u : U_B, β u.1) ↦
          g_ind (e3.symm (x_C, p)))
        ((hg_ind_m.comp (e3.symm.measurable.comp
          ((measurable_const (a := x_C)).prodMk measurable_id)))).aemeasurable]
      have hdom : ∀ x_A x_B,
          ENNReal.ofReal (q (C.domRestrict (e3.symm (x_C, x_A, x_B)))) = ENNReal.ofReal (q x_C) :=
        fun x_A x_B ↦ by
          have : C.domRestrict (e3.symm (x_C, x_A, x_B)) = x_C :=
            congr_arg Prod.fst (e3.apply_symm_apply (x_C, x_A, x_B))
          rw [this]
      have hmul_ab : (∫⁻ x_A, ∫⁻ x_B, g_ind (e3.symm (x_C, x_A, x_B)) ∂μB ∂μA) =
          ENNReal.ofReal (q x_C) * (ZA x_C * ZB x_C) := by
        dsimp only [g_ind]
        simp_rw [hdom, hF_eq x_C, hH_eq x_C]
        have hF_mA : Measurable (fun x_A ↦ F0 (x_C, x_A)) :=
          hF0_m.comp (measurable_const.prodMk measurable_id)
        have hH_mB : Measurable (fun x_B ↦ H0 (x_C, x_B)) :=
          hH0_m.comp (measurable_const.prodMk measurable_id)
        have hinner_b : ∀ x_A,
            (∫⁻ x_B, ENNReal.ofReal (q x_C) * (F0 (x_C, x_A) * H0 (x_C, x_B)) ∂μB) =
            ENNReal.ofReal (q x_C) * (F0 (x_C, x_A) * ZB x_C) := fun x_A ↦ by
          rw [lintegral_const_mul _ (hH_mB.const_mul _), lintegral_const_mul _ hH_mB]
        simp_rw [hinner_b, lintegral_const_mul _ (hF_mA.mul_const _),
          lintegral_mul_const _ hF_mA]
        rfl
      exact hmul_ab.trans hx
    · rw [blockSigma_eq_comap_domRestrict]
      exact (hq_m.comp (comap_measurable C.domRestrict)).stronglyMeasurable.aestronglyMeasurable
  have hN_A_ae : ∀ᵐ x_C ∂μC, ENNReal.ofReal (qA x_C) * (ZA x_C * ZB x_C) = NA x_C * ZB x_C := by
    filter_upwards [hZ_lt_top] with x_C hx_top
    by_cases hZB0 : ZB x_C = 0
    · simp [hZB0]
    · have hZA_top : ZA x_C ≠ ⊤ := fun htop ↦ by
        rw [htop, ENNReal.top_mul hZB0] at hx_top; exact (lt_irrefl ⊤) hx_top
      by_cases hZA0 : ZA x_C = 0
      · have hNA0 : NA x_C = 0 := le_antisymm (setLIntegral_le_lintegral _ _ |>.trans_eq hZA0)
          zero_le
        simp [hZA0, hNA0]
      · have hdiv_top : NA x_C / ZA x_C ≠ ⊤ := ne_of_lt <| lt_of_le_of_lt
          (ENNReal.div_le_of_le_mul (by simpa using setLIntegral_le_lintegral _ _))
          ENNReal.one_lt_top
        rw [ENNReal.ofReal_toReal hdiv_top, ← mul_assoc (NA x_C / ZA x_C) (ZA x_C) (ZB x_C),
          ENNReal.div_mul_cancel hZA0 hZA_top]
  have hN_B_ae : ∀ᵐ x_C ∂μC, ENNReal.ofReal (qB x_C) * (ZA x_C * ZB x_C) = ZA x_C * NB x_C := by
    filter_upwards [hZ_lt_top] with x_C hx_top
    by_cases hZA0 : ZA x_C = 0
    · simp [hZA0]
    · have hZB_top : ZB x_C ≠ ⊤ := fun htop ↦ by
        rw [htop, ENNReal.mul_top hZA0] at hx_top; exact (lt_irrefl ⊤) hx_top
      by_cases hZB0 : ZB x_C = 0
      · have hNB0 : NB x_C = 0 := le_antisymm (setLIntegral_le_lintegral _ _ |>.trans_eq hZB0)
          zero_le
        simp [hZB0, hNB0]
      · have hdiv_top : NB x_C / ZB x_C ≠ ⊤ := ne_of_lt <| lt_of_le_of_lt
          (ENNReal.div_le_of_le_mul (by simpa using setLIntegral_le_lintegral _ _))
          ENNReal.one_lt_top
        rw [ENNReal.ofReal_toReal hdiv_top, mul_left_comm (NB x_C / ZB x_C) (ZA x_C) (ZB x_C),
          ENNReal.div_mul_cancel hZB0 hZB_top]
  have hN_AB_ae : ∀ᵐ x_C ∂μC,
      ENNReal.ofReal (qA x_C * qB x_C) * (ZA x_C * ZB x_C) = NA x_C * NB x_C := by
    filter_upwards [hZ_lt_top] with x_C hx_top
    by_cases hZA0 : ZA x_C = 0
    · have hNA0 : NA x_C = 0 := le_antisymm (setLIntegral_le_lintegral _ _ |>.trans_eq hZA0)
        zero_le
      simp [hZA0, hNA0]
    · by_cases hZB0 : ZB x_C = 0
      · have hNB0 : NB x_C = 0 := le_antisymm (setLIntegral_le_lintegral _ _ |>.trans_eq hZB0)
          zero_le
        simp [hZB0, hNB0]
      · have hZA_top : ZA x_C ≠ ⊤ := fun htop ↦ by
          rw [htop, ENNReal.top_mul hZB0] at hx_top; exact (lt_irrefl ⊤) hx_top
        have hZB_top : ZB x_C ≠ ⊤ := fun htop ↦ by
          rw [htop, ENNReal.mul_top hZA0] at hx_top; exact (lt_irrefl ⊤) hx_top
        have hdivA : NA x_C / ZA x_C ≠ ⊤ := ne_of_lt <| lt_of_le_of_lt
          (ENNReal.div_le_of_le_mul (by simpa using setLIntegral_le_lintegral _ _))
          ENNReal.one_lt_top
        have hdivB : NB x_C / ZB x_C ≠ ⊤ := ne_of_lt <| lt_of_le_of_lt
          (ENNReal.div_le_of_le_mul (by simpa using setLIntegral_le_lintegral _ _))
          ENNReal.one_lt_top
        rw [ENNReal.ofReal_mul (hqA_bd x_C).1, ENNReal.ofReal_toReal hdivA,
          ENNReal.ofReal_toReal hdivB]
        calc ((NA x_C / ZA x_C) * (NB x_C / ZB x_C)) * (ZA x_C * ZB x_C)
            = ((NA x_C / ZA x_C) * ZA x_C) * ((NB x_C / ZB x_C) * ZB x_C) := by ring
          _ = NA x_C * NB x_C := by
            rw [ENNReal.div_mul_cancel hZA0 hZA_top, ENNReal.div_mul_cancel hZB0 hZB_top]
  have hce1 := hce_gen qA (fun x_C ↦ NA x_C * ZB x_C) hqA_m hqA_bd
    (U_A.domRestrict ⁻¹' s_A) (hdom_m U_A hsA) hN_A_ae (fun {s_C} hsC ↦ by
      have h1 := hmeas_int hsC hsA MeasurableSet.univ
      dsimp only [NA, ZB]
      simpa only [Set.preimage_univ, Set.inter_univ, setLIntegral_univ] using h1)
  have hce2 := hce_gen qB (fun x_C ↦ ZA x_C * NB x_C) hqB_m hqB_bd
    (U_B.domRestrict ⁻¹' s_B) (hdom_m U_B hsB) hN_B_ae (fun {s_C} hsC ↦ by
      have h1 := hmeas_int hsC MeasurableSet.univ hsB
      dsimp only [ZA, NB]
      simpa only [Set.preimage_univ, Set.univ_inter, setLIntegral_univ] using h1)
  have hce12 := hce_gen (fun x_C ↦ qA x_C * qB x_C) (fun x_C ↦ NA x_C * NB x_C)
    (hqA_m.mul hqB_m) (fun x_C ↦ ⟨mul_nonneg (hqA_bd x_C).1 (hqB_bd x_C).1,
      by nlinarith [(hqA_bd x_C).1, (hqA_bd x_C).2, (hqB_bd x_C).1, (hqB_bd x_C).2]⟩)
    (U_A.domRestrict ⁻¹' s_A ∩ U_B.domRestrict ⁻¹' s_B)
    ((hdom_m U_A hsA).inter (hdom_m U_B hsB))
    hN_AB_ae (fun {s_C} hsC ↦ hmeas_int hsC hsA hsB)
  refine hce12.symm.trans ?_
  filter_upwards [hce1, hce2] with y hy1 hy2
  simp only [Pi.mul_apply] at hy1 hy2 ⊢
  rw [← hy1, ← hy2]

private lemma exists_reach_partition_of_separates {V : Type*} {G : SimpleGraph V}
    {A B C : Set V} (hAC : Disjoint A C) (hBC : Disjoint B C) (hsep : G.SetSeparates A B C) :
    ∃ U_A U_B : Set V, A ⊆ U_A ∧ B ⊆ U_B ∧ Disjoint U_A U_B ∧ Disjoint U_A C ∧
      Disjoint U_B C ∧ U_A ∪ U_B ∪ C = Set.univ ∧ ∀ Q : Finset V, G.IsClique (Q : Set V) →
        (Q : Set V) ⊆ U_A ∪ C ∨ (Q : Set V) ⊆ U_B ∪ C := by
  let U_A : Set V := {w : V | w ∉ C ∧ ∃ a ∈ A, ∃ γ : G.Walk a w, ∀ z ∈ γ.support, z ∉ C}
  let U_B : Set V := (Set.univ \ C) \ U_A
  have hA_sub : A ⊆ U_A := fun a ha ↦ ⟨Set.disjoint_left.mp hAC ha, a, ha, .nil, fun z hz ↦ by
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ Set.disjoint_left.mp hAC ha⟩
  have hB_sub : B ⊆ U_B := fun b hb ↦ ⟨⟨trivial, Set.disjoint_left.mp hBC hb⟩,
    fun ⟨_, _, ha, γ, hγ⟩ ↦ let ⟨z, hz, hzC⟩ := SimpleGraph.setSeparates_iff.mp hsep ha hb γ
      hγ z hz hzC⟩
  have hAB_disj : Disjoint U_A U_B := Set.disjoint_sdiff_right
  have hcov : U_A ∪ U_B ∪ C = Set.univ := by
    ext w; simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hwC : w ∈ C
    · exact Or.inr hwC
    · by_cases hwA : w ∈ U_A; exacts [Or.inl (Or.inl hwA), Or.inl (Or.inr ⟨⟨trivial, hwC⟩, hwA⟩)]
  have hno_edge : ∀ ⦃u v : V⦄, u ∈ U_A → v ∈ U_B → ¬ G.Adj u v := by
    rintro u v ⟨-, a, ha, γ, hγ⟩ ⟨⟨-, hvC⟩, hvA⟩ hadj
    refine hvA ⟨hvC, a, ha, γ.append hadj.toWalk, fun z hz ↦ ?_⟩
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with hzγ | hzv
    · exact hγ z hzγ
    · simp only [SimpleGraph.Adj.support_toWalk, List.mem_cons, List.not_mem_nil,
        or_false] at hzv
      exact hzv.elim (fun hzu ↦ hγ z (hzu ▸ γ.end_mem_support)) (fun hzv' ↦ hzv' ▸ hvC)
  refine ⟨U_A, U_B, hA_sub, hB_sub, hAB_disj, Set.disjoint_left.mpr fun _ hw ↦ hw.1,
    Set.disjoint_left.mpr fun _ hw ↦ hw.1.2, hcov, fun Q hQ ↦ ?_⟩
  by_cases hQA : (Q : Set V) ⊆ U_A ∪ C
  · exact Or.inl hQA
  · refine Or.inr fun u huQ ↦ ?_
    obtain ⟨v, hvQ, hvAC⟩ := Set.not_subset.mp hQA
    have hvB : v ∈ U_B := by
      rcases (hcov.symm ▸ Set.mem_univ v : v ∈ U_A ∪ U_B ∪ C) with (hvA | hvB) | hvC
      exacts [(hvAC (Or.inl hvA)).elim, hvB, (hvAC (Or.inr hvC)).elim]
    rcases (hcov.symm ▸ Set.mem_univ u : u ∈ U_A ∪ U_B ∪ C) with (huA | huB) | huC
    · exact (hno_edge huA hvB
        (hQ huQ hvQ fun h ↦ Set.disjoint_left.mp hAB_disj huA (h ▸ hvB))).elim
    · exact Or.inl huB
    · exact Or.inr huC

/-- **Measure-theoretic Lauritzen–Verma–Pearl directed global Markov theorem**:
every measure admitting a Bayesian network density factorization over a finite acyclic digraph `D`
satisfies `IsDirectedGlobalMarkov D (blockCondIndep (fun v x ↦ x v) P)` over arbitrary
measurable feature spaces `∀ v : V, α v`. -/
theorem HasMeasureBayesianFactorization.isDirectedGlobalMarkov
    [Fintype V] [∀ v, MeasurableSpace (α v)] {D : Digraph V} {P : Measure (∀ v : V, α v)}
    (hfac : HasMeasureBayesianFactorization D P) (hD : D.IsAcyclic) :
    IsDirectedGlobalMarkov D (blockCondIndep (fun v (x : ∀ w, α w) ↦ x v) P) := by
  classical
  have : IsProbabilityMeasure P := hfac.isProbabilityMeasure hD
  rcases hfac with ⟨ν, hν, K, hK, rfl⟩
  intro A B C hAB hAC hBC hDSep
  let U : Set V := D.ancestralClosure (A ∪ B ∪ C)
  have hU_anc : D.IsAncestral U := D.isAncestral_ancestralClosure (A ∪ B ∪ C)
  have hK_U := isCondDensityFamily_restrict hU_anc hK
  let K_U := restrictCondDensity hU_anc K
  let P_U : Measure (∀ u : U, α u.1) :=
    (Measure.pi fun u : U ↦ ν u.1).withDensity (bayesianJointDensity (D.induce U) K_U)
  have hproj_m : Measurable (U.domRestrict (π := α)) :=
    measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1
  have hmap_eq : ((Measure.pi ν).withDensity (bayesianJointDensity D K)).map
      (U.domRestrict (π := α)) = P_U :=
    map_withDensity_bayesianJointDensity_induce hD hK hU_anc
  have : IsProbabilityMeasure P_U := by
    rw [← hmap_eq]; infer_instance
  let A' : Set U := Subtype.val ⁻¹' A
  let B' : Set U := Subtype.val ⁻¹' B
  let C' : Set U := Subtype.val ⁻¹' C
  have hsep_M : (D.induce U).moralGraph.SetSeparates A' B' C' :=
    (hD.dSeparated_iff_separates_moralGraph_induce_ancestralClosure A B C).mp hDSep
  obtain ⟨U_A, U_B, hA'_sub, hB'_sub, hUAB, hUAC, hUBC, hcov, hQsplit⟩ :=
    exists_reach_partition_of_separates (hAC.preimage Subtype.val)
      (hBC.preimage Subtype.val) hsep_M
  let SA : Finset U := Finset.univ.filter fun u : U ↦
    (insert u ((D.induce U).inNeighborSet u) : Set U) ⊆ U_A ∪ C'
  let F : (∀ u : U, α u.1) → ℝ≥0∞ :=
    fun y ↦ ∏ u ∈ SA, K_U u (fun w ↦ y w.1) (y u)
  let H : (∀ u : U, α u.1) → ℝ≥0∞ :=
    fun y ↦ ∏ u ∈ (Finset.univ : Finset U) \ SA, K_U u (fun w ↦ y w.1) (y u)
  have hfactor_m : ∀ u : U,
      Measurable (fun y : ∀ u : U, α u.1 ↦ K_U u (fun w ↦ y w.1) (y u)) := by
    intro u
    change Measurable (Function.uncurry (restrictCondDensity hU_anc K u) ∘
      fun y : ∀ u : U, α u.1 ↦ (fun w : (D.induce U).inNeighborSet u ↦ y w.1, y u))
    exact (hK_U.1 u).comp
      ((measurable_pi_iff.mpr fun w ↦ measurable_pi_apply w.1).prodMk (measurable_pi_apply u))
  have hF_m : Measurable F := Finset.measurable_prod SA fun u _ ↦ hfactor_m u
  have hH_m : Measurable H := Finset.measurable_prod _ fun u _ ↦ hfactor_m u
  have hF_dep : DependsOn F (U_A ∪ C') := by
    intro y₁ y₂ hy
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    have hsub : insert u ((D.induce U).inNeighborSet u) ⊆ U_A ∪ C' := (Finset.mem_filter.mp hu).2
    have h1 : (fun w : (D.induce U).inNeighborSet u ↦ y₁ w.1) =
        fun w : (D.induce U).inNeighborSet u ↦ y₂ w.1 :=
      funext fun w : (D.induce U).inNeighborSet u ↦ hy w.1 (hsub (Or.inr w.2))
    have h2 : y₁ u = y₂ u := hy u (hsub (Or.inl rfl))
    rw [h1, h2]
  have hH_dep : DependsOn H (U_B ∪ C') := by
    intro y₁ y₂ hy
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    have hnot : ¬ (insert u ((D.induce U).inNeighborSet u) ⊆ U_A ∪ C') :=
      fun h ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
    let Q : Finset U := insert u (Finset.univ.filter fun w : U ↦ (D.induce U).Adj w u)
    have hQ_coe : (Q : Set U) = insert u ((D.induce U).inNeighborSet u) := by
      ext w; simp [Q, Digraph.mem_inNeighborSet_iff]
    have hQ_cl : (D.induce U).moralGraph.IsClique (Q : Set U) := by
      rw [hQ_coe]; exact (D.induce U).isClique_moralGraph_insert_inNeighborSet u
    have hsub : insert u ((D.induce U).inNeighborSet u) ⊆ U_B ∪ C' := by
      rw [← hQ_coe]
      exact (hQsplit Q hQ_cl).resolve_left (by rwa [hQ_coe])
    have h1 : (fun w : (D.induce U).inNeighborSet u ↦ y₁ w.1) =
        fun w : (D.induce U).inNeighborSet u ↦ y₂ w.1 :=
      funext fun w : (D.induce U).inNeighborSet u ↦ hy w.1 (hsub (Or.inr w.2))
    have h2 : y₁ u = y₂ u := hy u (hsub (Or.inl rfl))
    rw [h1, h2]
  have hP_U : P_U = (Measure.pi fun u : U ↦ ν u.1).withDensity (fun y ↦ F y * H y) := by
    dsimp only [P_U]; congr 1; funext y; dsimp only [bayesianJointDensity, F, H]
    exact (Finset.prod_sdiff (Finset.filter_subset _ _)).symm.trans (mul_comm _ _)
  have hCI_U : blockCondIndep (fun u (y : ∀ w : U, α w.1) ↦ y u) P_U A' B' C' :=
    (isSemiGraphoid_blockCondIndep fun u ↦ measurable_pi_apply u).mono hA'_sub hB'_sub
      (blockCondIndep_of_density_prod hF_m hH_m hUAB hUAC hUBC hcov hF_dep hH_dep hP_U)
  have hABC_U : A ∪ B ∪ C ⊆ U := D.subset_ancestralClosure (A ∪ B ∪ C)
  have hA_U : A ⊆ U := (Set.subset_union_left.trans Set.subset_union_left).trans hABC_U
  have hB_U : B ⊆ U := (Set.subset_union_right.trans Set.subset_union_left).trans hABC_U
  have hC_U : C ⊆ U := Set.subset_union_right.trans hABC_U
  have hblock_comap : ∀ {S : Set V}, S ⊆ U →
      blockSigma (fun v (x : ∀ w, α w) ↦ x v) S =
        (blockSigma (fun u (y : ∀ w : U, α w.1) ↦ y u) (Subtype.val ⁻¹' S)).comap
          (U.domRestrict (π := α)) := by
    intro S hSU
    rw [blockSigma_eq_comap_domRestrict, blockSigma_eq_comap_domRestrict,
      MeasurableSpace.comap_comp]
    let eqS : S ≃ (Subtype.val ⁻¹' S : Set U) :=
      { toFun := fun x ↦ ⟨⟨x.1, hSU x.2⟩, x.2⟩
        invFun := fun y ↦ ⟨y.1.1, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eS : (∀ x : S, α x.1) ≃ᵐ (∀ y : (Subtype.val ⁻¹' S : Set U), α y.1.1) :=
      { toFun := fun f y ↦ f (eqS.symm y)
        invFun := fun g x ↦ g (eqS x)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        measurable_toFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
        measurable_invFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _ }
    have hcomp_eq : ((Subtype.val ⁻¹' S : Set U).domRestrict (π := fun u : U ↦ α u.1)) ∘
        (U.domRestrict (π := α)) = eS ∘ (S.domRestrict (π := α)) := rfl
    have hpi_comap : (MeasurableSpace.pi : MeasurableSpace
        (∀ y : (Subtype.val ⁻¹' S : Set U), α y.1.1)).comap eS = MeasurableSpace.pi :=
      le_antisymm eS.measurable.comap_le (by
        have h := MeasurableSpace.comap_mono (g := eS) eS.symm.measurable.comap_le
        have he : (⇑eS.symm ∘ ⇑eS) = id := funext fun _ ↦ rfl
        rw [MeasurableSpace.comap_comp, he, MeasurableSpace.comap_id] at h
        exact h)
    rw [hcomp_eq, ← MeasurableSpace.comap_comp, hpi_comap]
  rw [blockCondIndep_def, hblock_comap hC_U, hblock_comap hA_U, hblock_comap hB_U]
  refine subsigmaCondIndep_comap_of_map hproj_m
    (blockSigma_le _ fun u _ ↦ measurable_pi_apply u)
    (blockSigma_le _ fun u _ ↦ measurable_pi_apply u)
    (blockSigma_le _ fun u _ ↦ measurable_pi_apply u) ?_
  rwa [hmap_eq]

end MeasureBayesianFactorization

end

end Papers.arxiv_2409_19060

