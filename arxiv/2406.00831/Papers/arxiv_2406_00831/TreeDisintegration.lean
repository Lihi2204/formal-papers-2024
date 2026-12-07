module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Percolation games on rooted, edge-weighted random trees",
   arXiv:2406.00831, https://arxiv.org/abs/2406.00831v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00831.TreeMeasureBase

import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Root–Children Disintegration of Edge-Weighted Galton–Watson Measures

This module proves the root–children disintegration identities for `gwEdgeWeightedMeasure`: the
root degree `t.1 []`, depth-one edge weights `k ↦ t.2 [k]`, and root-weight-erased shifted child
subtrees `k ↦ eraseRootWeight (shiftSubtree [k] t)` are mutually independent with their canonical
product laws.

## Main declarations

- `Papers.arxiv_2406_00831.infinitePi_prod_infinitePi_map_zip`: product-to-`infinitePi`
  zipping law for probability measures.
- `Papers.arxiv_2406_00831.gwEdgeWeightedMeasure_map_root_shift`: three-factor root degree,
  depth-one weights, and shifted child subtrees disintegration theorem.
- `Papers.arxiv_2406_00831.gwEdgeWeightedMeasure_map_root_pair`: paired root degree and i.i.d.
  child-weight/subtree disintegration theorem.

## Source correspondence

- `arXiv:2406.00831v2`, Section 6.2: root–children independence and recursive disintegration of the
  edge-weighted Galton–Watson tree measure.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2406_00831

section RootDisintegration

/-- Zipping the product of two `Measure.infinitePi` measures yields the `Measure.infinitePi` of
the coordinatewise product measures. -/
theorem infinitePi_prod_infinitePi_map_zip {ι : Type*} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : ι → Measure α) (ν : ι → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map
        (fun p : (ι → α) × (ι → β) ↦ fun i ↦ (p.1 i, p.2 i)) =
      Measure.infinitePi (fun i ↦ (μ i).prod (ν i)) := by
  let zip : (ι → α) × (ι → β) → (ι → α × β) := fun p i ↦ (p.1 i, p.2 i)
  have hzip : Measurable zip :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  refine ((Measure.isProjectiveLimit_infinitePi (fun i ↦ (μ i).prod (ν i))).unique fun s ↦
    ?_).symm
  have hcomp : s.restrict ∘ zip =
      (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm ∘
        Prod.map s.restrict s.restrict := by
    ext ⟨f, g⟩ i <;> rfl
  have hm_res_a : Measurable (s.restrict : (ι → α) → (s → α)) := by fun_prop
  have hm_res_b : Measurable (s.restrict : (ι → β) → (s → β)) := by fun_prop
  have hm_res_ab : Measurable (s.restrict : (ι → α × β) → (s → α × β)) := by fun_prop
  rw [Measure.map_map hm_res_ab hzip, hcomp,
    ← Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm.measurable
      (hm_res_a.prodMap hm_res_b),
    ← Measure.map_prod_map _ _ hm_res_a hm_res_b,
    Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  exact (measurePreserving_arrowProdEquivProdArrow α β s
    (fun i : s ↦ μ i) (fun i : s ↦ ν i)).symm.map_eq

private lemma prod_prod_map_reorder {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) (μ₄ : Measure δ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure μ₃] [IsProbabilityMeasure μ₄] :
    ((μ₁.prod μ₂).prod (μ₃.prod μ₄)).map
        (fun p : (α × β) × (γ × δ) ↦ (p.1.1, p.2.1, (p.1.2, p.2.2))) =
      μ₁.prod (μ₃.prod (μ₂.prod μ₄)) := by
  have hmid : (μ₂.prod (μ₃.prod μ₄)).map (fun q : β × (γ × δ) ↦ (q.2.1, (q.1, q.2.2))) =
      μ₃.prod (μ₂.prod μ₄) := by
    let e₁ := MeasurableEquiv.prodAssoc (α := β) (β := γ) (γ := δ)
    let e₂ := MeasurableEquiv.prodAssoc (α := γ) (β := β) (γ := δ)
    have hs1 : (μ₂.prod (μ₃.prod μ₄)).map e₁.symm = (μ₂.prod μ₃).prod μ₄ := by
      rw [← Measure.prodAssoc_prod (μ := μ₂) (ν := μ₃) (τ := μ₄),
        Measure.map_map e₁.symm.measurable e₁.measurable]
      simp [e₁]
    have hcomp : (fun q : β × (γ × δ) ↦ (q.2.1, (q.1, q.2.2))) =
        e₂ ∘ Prod.map Prod.swap id ∘ e₁.symm := by
      ext ⟨b, c, d⟩ <;> rfl
    rw [hcomp, ← Measure.map_map e₂.measurable
        ((measurable_swap.prodMap measurable_id).comp e₁.symm.measurable),
      ← Measure.map_map (measurable_swap.prodMap measurable_id) e₁.symm.measurable,
      hs1, ← Measure.map_prod_map _ _ measurable_swap measurable_id,
      Measure.prod_swap, Measure.map_id, Measure.prodAssoc_prod]
  have hfull : (fun p : (α × β) × (γ × δ) ↦ (p.1.1, p.2.1, (p.1.2, p.2.2))) =
      Prod.map id (fun q : β × (γ × δ) ↦ (q.2.1, (q.1, q.2.2))) ∘
        MeasurableEquiv.prodAssoc := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;> rfl
  have hm_mid : Measurable (fun q : β × (γ × δ) ↦ (q.2.1, (q.1, q.2.2))) :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  rw [hfull, ← Measure.map_map (measurable_id.prodMap hm_mid) MeasurableEquiv.prodAssoc.measurable,
    Measure.prodAssoc_prod, ← Measure.map_prod_map _ _ measurable_id hm_mid, Measure.map_id, hmid]

private lemma infinitePi_edgeWeight_map_root_shift {pm1 p0 p1 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1) :
    (Measure.infinitePi (fun _ : List ℕ ↦ edgeWeightMeasure pm1 p0 p1)).map
        (fun w : List ℕ → ℤ ↦ (fun k : ℕ ↦ w [k],
          fun k : ℕ ↦ fun u : List ℕ ↦ if u = [] then 0 else w ([k] ++ u))) =
      (Measure.infinitePi (fun _ : ℕ ↦ edgeWeightMeasure pm1 p0 p1)).prod
        (Measure.infinitePi (fun _ : ℕ ↦
          (Measure.infinitePi (fun _ : List ℕ ↦ edgeWeightMeasure pm1 p0 p1)).map
            (fun w u ↦ if u = [] then 0 else w u))) := by
  have := isProbabilityMeasure_edgeWeightMeasure hpm1 hp0 hp1 hsum
  let ν := edgeWeightMeasure pm1 p0 p1
  let W := Measure.infinitePi (fun _ : List ℕ ↦ ν)
  let w₁ : (List ℕ → ℤ) → (ℕ → ℤ) := fun w k ↦ w [k]
  let w₂ : (List ℕ → ℤ) → (ℕ → List ℕ → ℤ) :=
    fun w k u ↦ if u = [] then 0 else w ([k] ++ u)
  let Z : List ℕ → (List ℕ → ℤ) → ℤ := fun u w ↦ w u
  have hZ : iIndepFun Z W :=
    iIndepFun_infinitePi (P := fun _ : List ℕ ↦ ν) (X := fun _ z ↦ z) (fun _ ↦ measurable_id)
  let B₁ : Set (List ℕ) := {u | u.length = 1}
  let B₂ : Set (List ℕ) := {u | 2 ≤ u.length}
  have hdisj : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun u hu1 hu2 ↦ by
    simp only [B₁, B₂, Set.mem_ofPred_eq] at hu1 hu2; omega
  have hw₁_meas : Measurable[TauCeti.Probability.blockSigma Z B₁] w₁ :=
    @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma Z B₁) _ _ fun k ↦
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := B₁) (by simp [B₁])
  have hw₂_meas : Measurable[TauCeti.Probability.blockSigma Z B₂] w₂ :=
    @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma Z B₂) _ _ fun k ↦
      @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma Z B₂) _ _ fun u ↦ by
        by_cases hu : u = []
        · simp only [w₂, hu, ↓reduceIte]
          exact @measurable_const ℤ (List ℕ → ℤ) inferInstance
            (TauCeti.Probability.blockSigma Z B₂) 0
        · simp only [w₂, hu, ↓reduceIte]
          have hlen : 2 ≤ ([k] ++ u).length := by
            have hpos : 0 < u.length := List.length_pos_iff.mpr hu
            simp only [List.length_append, List.length_singleton]
            omega
          exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := B₂) hlen
  have hind : IndepFun w₁ w₂ W :=
    TauCeti.Probability.indepFun_of_measurable_blockSigma
      (hZ.precomp Subtype.val_injective) (fun u _ ↦ measurable_pi_apply u)
      hdisj hw₁_meas hw₂_meas
  have hm₁ : Measurable w₁ := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply [k]
  have hm₂ : Measurable w₂ := measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun u ↦ by
    by_cases hu : u = []
    · simp only [w₂, hu, ↓reduceIte]; exact measurable_const
    · simp only [w₂, hu, ↓reduceIte]; exact measurable_pi_apply ([k] ++ u)
  rw [hind.map_prod_eq_prod_map_map hm₁.aemeasurable hm₂.aemeasurable]
  have hmap₁ : W.map w₁ = Measure.infinitePi (fun _ : ℕ ↦ ν) :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List ℕ ↦ ν)
      (f := fun k : ℕ ↦ ([k] : List ℕ)) (fun _ _ h ↦ (List.singleton_inj.mp h))
  have hpair_inj : Function.Injective (fun p : ℕ × List ℕ ↦ [p.1] ++ p.2) := by
    rintro ⟨k₁, u₁⟩ ⟨k₂, u₂⟩ h
    simp only [List.singleton_append, List.cons.injEq] at h
    exact Prod.ext h.1 h.2
  let f₂ : (List ℕ → ℤ) → (ℕ → List ℕ → ℤ) := fun w k u ↦ w ([k] ++ u)
  have hf₂ : Measurable f₂ := measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun u ↦
    measurable_pi_apply ([k] ++ u)
  have hcurry : W.map f₂ = Measure.infinitePi (fun _ : ℕ ↦ W) := by
    have hcomp : f₂ = MeasurableEquiv.curry ℕ (List ℕ) ℤ ∘
        (fun (w : List ℕ → ℤ) (p : ℕ × List ℕ) ↦ w ([p.1] ++ p.2)) := by rfl
    rw [hcomp, ← Measure.map_map (MeasurableEquiv.curry ℕ (List ℕ) ℤ).measurable
        (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply ([p.1] ++ p.2)),
      Measure.map_infinitePi_infinitePi_of_inj hpair_inj]
    exact Measure.infinitePi_map_curry (fun _ _ ↦ ν)
  let er : (List ℕ → ℤ) → (List ℕ → ℤ) := fun w u ↦ if u = [] then 0 else w u
  have her : Measurable er := measurable_pi_iff.mpr fun u ↦ by
    by_cases hu : u = []
    · simp only [er, hu, ↓reduceIte]; exact measurable_const
    · simp only [er, hu, ↓reduceIte]; exact measurable_pi_apply u
  let g₂ : (ℕ → List ℕ → ℤ) → (ℕ → List ℕ → ℤ) := fun g k ↦ er (g k)
  have hg₂ : Measurable g₂ := measurable_pi_iff.mpr fun k ↦ her.comp (measurable_pi_apply k)
  have hmap₂ : W.map w₂ = Measure.infinitePi (fun _ : ℕ ↦ W.map er) := by
    have hcomp : w₂ = g₂ ∘ f₂ := rfl
    rw [hcomp, ← Measure.map_map hg₂ hf₂, hcurry,
      Measure.infinitePi_map_pi (fun _ : ℕ ↦ W) (fun _ ↦ her)]
  rw [hmap₁, hmap₂]

/-- **Root–children disintegration** of `gwEdgeWeightedMeasure`: the root degree `t.1 []`,
depth-one edge weights `k ↦ t.2 [k]`, and root-weight-erased shifted child subtrees
`k ↦ eraseRootWeight (shiftSubtree [k] t)` are independent with laws `χ`,
`Measure.infinitePi (fun _ ↦ edgeWeightMeasure pm1 p0 p1)`, and
`Measure.infinitePi (fun _ ↦ (gwEdgeWeightedMeasure χ pm1 p0 p1).map eraseRootWeight)`. -/
theorem gwEdgeWeightedMeasure_map_root_shift (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {pm1 p0 p1 : ℝ} (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1) :
    (gwEdgeWeightedMeasure χ pm1 p0 p1).map
        (fun t : (List ℕ → ℕ) × (List ℕ → ℤ) ↦
          (t.1 [], (fun k : ℕ ↦ t.2 [k]),
            (fun k : ℕ ↦ eraseRootWeight (shiftSubtree [k] t)))) =
      χ.prod ((Measure.infinitePi fun _ : ℕ ↦ edgeWeightMeasure pm1 p0 p1).prod
        (Measure.infinitePi fun _ : ℕ ↦
          (gwEdgeWeightedMeasure χ pm1 p0 p1).map eraseRootWeight)) := by
  have := isProbabilityMeasure_edgeWeightMeasure hpm1 hp0 hp1 hsum
  let ν := edgeWeightMeasure pm1 p0 p1
  let W := Measure.infinitePi (fun _ : List ℕ ↦ ν)
  let er : (List ℕ → ℤ) → (List ℕ → ℤ) := fun w u ↦ if u = [] then 0 else w u
  have her : Measurable er := measurable_pi_iff.mpr fun u ↦ by
    by_cases hu : u = []
    · simp only [er, hu, ↓reduceIte]; exact measurable_const
    · simp only [er, hu, ↓reduceIte]; exact measurable_pi_apply u
  let ωSplit : (List ℕ → ℕ) → ℕ × (ℕ → List ℕ → ℕ) :=
    fun ω ↦ (ω [], fun k : ℕ ↦ ProbabilityTheory.ulamHarrisShift [k] ω)
  let wSplit : (List ℕ → ℤ) → (ℕ → ℤ) × (ℕ → List ℕ → ℤ) :=
    fun w ↦ (fun k : ℕ ↦ w [k], fun k : ℕ ↦ fun u : List ℕ ↦ if u = [] then 0 else w ([k] ++ u))
  have hmω : Measurable ωSplit :=
    (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun k ↦ measurable_ulamHarrisShift [k])
  have hmw : Measurable wSplit :=
    (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply [k]).prodMk
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun u ↦ by
        by_cases hu : u = []
        · simp only [hu, ↓reduceIte]; exact measurable_const
        · simp only [hu, ↓reduceIte]; exact measurable_pi_apply ([k] ++ u))
  let zip : (ℕ → List ℕ → ℕ) × (ℕ → List ℕ → ℤ) → (ℕ → (List ℕ → ℕ) × (List ℕ → ℤ)) :=
    fun p k ↦ (p.1 k, p.2 k)
  have hzip : Measurable zip :=
    measurable_pi_iff.mpr fun k ↦
      ((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd)
  let reord : (ℕ × (ℕ → List ℕ → ℕ)) × ((ℕ → ℤ) × (ℕ → List ℕ → ℤ)) →
      ℕ × (ℕ → ℤ) × ((ℕ → List ℕ → ℕ) × (ℕ → List ℕ → ℤ)) :=
    fun p ↦ (p.1.1, p.2.1, (p.1.2, p.2.2))
  have hreord : Measurable reord :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  have hcomp : (fun t : (List ℕ → ℕ) × (List ℕ → ℤ) ↦
      (t.1 [], (fun k : ℕ ↦ t.2 [k]),
        (fun k : ℕ ↦ eraseRootWeight (shiftSubtree [k] t)))) =
      Prod.map id (Prod.map id zip) ∘ reord ∘ Prod.map ωSplit wSplit := by
    ext t <;> simp [eraseRootWeight_def, shiftSubtree_def, ωSplit, wSplit, zip, reord]
  rw [gwEdgeWeightedMeasure_def, hcomp,
    ← Measure.map_map (measurable_id.prodMap (measurable_id.prodMap hzip))
      (hreord.comp (hmω.prodMap hmw)),
    ← Measure.map_map hreord (hmω.prodMap hmw),
    ← Measure.map_prod_map _ _ hmω hmw,
    ProbabilityTheory.gwTreeMeasure_map_root_shift χ,
    infinitePi_edgeWeight_map_root_shift hpm1 hp0 hp1 hsum,
    prod_prod_map_reorder,
    ← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap hzip),
    Measure.map_id,
    ← Measure.map_prod_map _ _ measurable_id hzip,
    Measure.map_id,
    infinitePi_prod_infinitePi_map_zip (fun _ : ℕ ↦ ProbabilityTheory.gwTreeMeasure χ)
      (fun _ : ℕ ↦ W.map er)]
  congr 2
  refine congrArg Measure.infinitePi (funext fun _ ↦ ?_)
  have herase : eraseRootWeight = Prod.map id er := by
    ext t u <;> simp [eraseRootWeight_def, er]
  rw [herase, ← Measure.map_id (μ := ProbabilityTheory.gwTreeMeasure χ),
    Measure.map_prod_map _ _ measurable_id her, Measure.map_id]

/-- Paired version of `gwEdgeWeightedMeasure_map_root_shift`: the root degree `t.1 []` and the
i.i.d. child pairs `k ↦ (t.2 [k], eraseRootWeight (shiftSubtree [k] t))` are independent. -/
theorem gwEdgeWeightedMeasure_map_root_pair (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {pm1 p0 p1 : ℝ} (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1) :
    (gwEdgeWeightedMeasure χ pm1 p0 p1).map
        (fun t : (List ℕ → ℕ) × (List ℕ → ℤ) ↦
          (t.1 [], fun k : ℕ ↦ (t.2 [k], eraseRootWeight (shiftSubtree [k] t)))) =
      χ.prod (Measure.infinitePi fun _ : ℕ ↦
        (edgeWeightMeasure pm1 p0 p1).prod
          ((gwEdgeWeightedMeasure χ pm1 p0 p1).map eraseRootWeight)) := by
  have := isProbabilityMeasure_edgeWeightMeasure hpm1 hp0 hp1 hsum
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  let zip : (ℕ → ℤ) × (ℕ → (List ℕ → ℕ) × (List ℕ → ℤ)) →
      (ℕ → ℤ × ((List ℕ → ℕ) × (List ℕ → ℤ))) := fun p k ↦ (p.1 k, p.2 k)
  have hzip : Measurable zip :=
    measurable_pi_iff.mpr fun k ↦
      ((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd)
  have hm_root : Measurable (fun t : (List ℕ → ℕ) × (List ℕ → ℤ) ↦
      (t.1 [], (fun k : ℕ ↦ t.2 [k]),
        (fun k : ℕ ↦ eraseRootWeight (shiftSubtree [k] t)))) :=
    ((measurable_pi_apply []).comp measurable_fst).prodMk
      ((measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply [k]).comp measurable_snd).prodMk
        (measurable_pi_iff.mpr fun k ↦
          measurable_eraseRootWeight.comp (measurable_shiftSubtree [k])))
  have hcomp : (fun t : (List ℕ → ℕ) × (List ℕ → ℤ) ↦
      (t.1 [], fun k : ℕ ↦ (t.2 [k], eraseRootWeight (shiftSubtree [k] t)))) =
      Prod.map id zip ∘ (fun t ↦
        (t.1 [], (fun k : ℕ ↦ t.2 [k]),
          (fun k : ℕ ↦ eraseRootWeight (shiftSubtree [k] t)))) := by rfl
  rw [hcomp, ← Measure.map_map (measurable_id.prodMap hzip) hm_root,
    gwEdgeWeightedMeasure_map_root_shift χ hpm1 hp0 hp1 hsum,
    ← Measure.map_prod_map _ _ measurable_id hzip, Measure.map_id,
    infinitePi_prod_infinitePi_map_zip]

end RootDisintegration

end Papers.arxiv_2406_00831
