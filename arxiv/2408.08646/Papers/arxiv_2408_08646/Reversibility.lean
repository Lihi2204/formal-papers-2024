module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Piccioni, Jacek Wesołowski,
   "Reversible Markov kernels and involutions on product spaces", arXiv:2408.08646,
   https://arxiv.org/abs/2408.08646v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.arxiv_2408_08646.Basic

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Constructions.Polish.Graph

/-!
# Reversibility and Measure-Preserving Involutions

This module formalizes Section 3 of Mauro Piccioni and Jacek Wesołowski,
*Reversible Markov kernels and involutions on product spaces* (`arXiv:2408.08646`), relating
`μ`-reversibility of a random-function kernel `randFunKernel f hf ν` to invariance of the product
measure `μ.prod ν` under the canonical involutive augmentation `augmentationMap f = (f,
augmentationFun f)`.

1. **General measurable spaces**: on arbitrary measurable spaces `(𝒳, 𝒰)`, `μ`-reversibility
   implies invariance of `μ.prod ν` under `augmentationMap f` once three measurability conditions
   hold—measurability of the fixed locus `{p | f p = p.1}`, measurability of the off-diagonal
   uniquely accessible set `uniqueAccessibleSet f \ {p | p.1 = p.2}`, and measurability of the
   partial inverse `uniqueWitness f` on that set (`measurable_augmentationFun_of_measurable`,
   `prop_twobasic_of_measurable`, `cor_fgf_of_measurable`, `cor_fgf_exists_of_measurable`).
2. **Standard Borel spaces**: when `𝒳` and `𝒰` are `StandardBorelSpace`s, all three auxiliary
   measurability conditions follow automatically from `hf : Measurable f` and the diagonal
   condition via Lusin–Souslin (`TauCeti.MeasureTheory.Constructions.Polish.Graph`), yielding the
   theorems `measurable_augmentationFun_of_standardBorel`, `prop_twobasic`, `cor_fgf`, and
   `cor_fgf_exists` under standard Lean axioms.
3. **Non-standard measurable space counterexample**: equipping `ℝ` with the countable–cocountable
   `σ`-algebra (`CocountableReal`), `𝒰 = Bool` with weights `(3/4, 1/4)`, and
   `f (x, u) = if u then x + 1 else x - 1` satisfies every standing hypothesis including
   measurability of `augmentationFun f (x, u) = !u` and `μ`-reversibility for the `0`–`1`
   cocountable probability measure, yet preserves no product probability measure `μ'.prod ν`
   (`prop_twobasic_general_counterexample`, `cor_fgf_general_counterexample`).
4. **Ultra-discrete KdV probability measures**: explicit truncated and semi-infinite geometric
   probability measures `kdvMu θ ℓ` and `kdvNu θ ℓ` on `ℤ` (for `0 < θ < 1` and `ℓ : ℕ`) whose
   product is preserved by `(kdvF, kdvG₁)` (`kdv_map_g1_eq`, yielding `isReversible_kdvF`) but
   not by `(kdvF, kdvG₂)` (`kdv_map_g2_ne`).

## Main declarations

* `Papers.arxiv_2408_08646.accessibleSet_symmetric_of_involutive`,
  `Papers.arxiv_2408_08646.measurable_augmentationFun_of_measurable`,
  `Papers.arxiv_2408_08646.prop_twobasic_of_measurable`,
  `Papers.arxiv_2408_08646.cor_fgf_of_measurable`, and
  `Papers.arxiv_2408_08646.cor_fgf_exists_of_measurable`: necessity of symmetry, general-space
  measurability, product-measure invariance, and equivalence with reversibility.
* `Papers.arxiv_2408_08646.measurable_augmentationFun_of_standardBorel`,
  `Papers.arxiv_2408_08646.prop_twobasic`,
  `Papers.arxiv_2408_08646.cor_fgf`, and
  `Papers.arxiv_2408_08646.cor_fgf_exists`: unconditional standard Borel theorems.
* `Papers.arxiv_2408_08646.CocountableReal`,
  `Papers.arxiv_2408_08646.cocountableProb`,
  `Papers.arxiv_2408_08646.cocountableNu`,
  `Papers.arxiv_2408_08646.cocountableF`,
  `Papers.arxiv_2408_08646.prop_twobasic_general_counterexample`, and
  `Papers.arxiv_2408_08646.cor_fgf_general_counterexample`: non-standard measurable space
  counterexample.
* `Papers.arxiv_2408_08646.kdvMu`,
  `Papers.arxiv_2408_08646.kdvNu`,
  `Papers.arxiv_2408_08646.kdv_map_g1_eq`,
  `Papers.arxiv_2408_08646.isReversible_kdvF`, and
  `Papers.arxiv_2408_08646.kdv_map_g2_ne`: ultra-discrete KdV probability measures on `ℤ`.

## Source correspondence

* Section 2 (`KdV`): `accessibleSet_symmetric_of_involutive`.
* Section 3 (`twobasic`): `measurable_augmentationFun_of_measurable`,
  `prop_twobasic_of_measurable`, `measurable_augmentationFun_of_standardBorel`, `prop_twobasic`,
  and `prop_twobasic_general_counterexample`.
* Section 3 (`fgf`): `cor_fgf_of_measurable`, `cor_fgf_exists_of_measurable`, `cor_fgf`,
  `cor_fgf_exists`, and `cor_fgf_general_counterexample`.
* Section 3 (ultra-discrete KdV probability measures): `kdvZFin`, `kdvZInf`, `kdvMu`, `kdvNu`,
  `kdv_map_g1_eq`, `isReversible_kdvF`, and `kdv_map_g2_ne`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2408_08646

/-! ### Section 3: Reversibility implies product-measure invariance -/

section AugmentationIdentity

variable {𝒳 𝒰 : Type*}

/-- On the fixed-first-coordinate locus `f p = p.1`, the canonical augmentation returns `p.2`,
even when `(p.1, p.1) ∈ uniqueAccessibleSet f`. -/
theorem augmentationFun_of_fst_eq (f : 𝒳 × 𝒰 → 𝒳) {p : 𝒳 × 𝒰} (hp : f p = p.1) :
    augmentationFun f p = p.2 := by
  by_cases h : (f p, p.1) ∈ uniqueAccessibleSet f
  · rw [augmentationFun_of_mem h, uniqueWitness_eq_iff]
    have heq : (f p, p.2) = p := Prod.ext hp rfl
    rwa [heq]
  · exact augmentationFun_of_notMem h

/-- On the fixed-first-coordinate locus `f p = p.1`, `augmentationMap f` acts as the identity. -/
theorem augmentationMap_eq_self_of_fst_eq (f : 𝒳 × 𝒰 → 𝒳) {p : 𝒳 × 𝒰} (hp : f p = p.1) :
    augmentationMap f p = p :=
  Prod.ext hp (augmentationFun_of_fst_eq f hp)

/-- Under the basic construction hypotheses, `augmentationMap f` preserves the fixed locus
`{p : 𝒳 × 𝒰 | f p = p.1}`. -/
theorem preimage_augmentationMap_fst_eq {f : 𝒳 × 𝒰 → 𝒳}
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2}) :
    augmentationMap f ⁻¹' {p : 𝒳 × 𝒰 | f p = p.1} = {p : 𝒳 × 𝒰 | f p = p.1} := by
  ext p
  have hfst : f (augmentationMap f p) = p.1 :=
    congrArg Prod.fst (involutive_augmentationMap hSymm hDiag p)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [hfst]
  exact eq_comm

/-- Existence of an involutive augmentation `(f, g)` forces `accessibleSet f` to be symmetric. -/
theorem accessibleSet_symmetric_of_involutive {f : 𝒳 × 𝒰 → 𝒳} {g : 𝒳 × 𝒰 → 𝒰}
    (hg : Function.Involutive (fun p ↦ (f p, g p))) :
    ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f := by
  rintro x y ⟨u, hu⟩
  change f (x, u) = y at hu
  exact ⟨g (x, u), hu ▸ congrArg Prod.fst (hg (x, u))⟩

private theorem fst_pair_mem_offDiag_unique {f : 𝒳 × 𝒰 → 𝒳}
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {p : 𝒳 × 𝒰} (hp : f p ≠ p.1) :
    (p.1, f p) ∈ uniqueAccessibleSet f \ {q : 𝒳 × 𝒳 | q.1 = q.2} := by
  have hne : p.1 ≠ f p := hp.symm
  have hacc : (p.1, f p) ∈ accessibleSet f := ⟨p.2, rfl⟩
  refine ⟨?_, hne⟩
  by_contra hnot
  exact hne (hDiag ⟨hacc, hnot⟩)

private theorem swap_pair_mem_offDiag_unique {f : 𝒳 × 𝒰 → 𝒳}
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {p : 𝒳 × 𝒰} (hp : f p ≠ p.1) :
    (f p, p.1) ∈ uniqueAccessibleSet f \ {q : 𝒳 × 𝒳 | q.1 = q.2} :=
  ⟨uniqueAccessibleSet_symmetric hSymm hDiag p.1 (f p)
    (fst_pair_mem_offDiag_unique hDiag hp).1, hp⟩

end AugmentationIdentity

section GeneralMeasurableSpace

variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]

/-- On general measurable spaces, `augmentationFun f` is measurable provided the fixed locus,
the off-diagonal uniquely accessible set, and `uniqueWitness f` on the off-diagonal uniquely
accessible set are measurable. -/
theorem measurable_augmentationFun_of_measurable {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    (hF : MeasurableSet {p : 𝒳 × 𝒰 | f p = p.1})
    (hU : MeasurableSet (uniqueAccessibleSet f \ {p : 𝒳 × 𝒳 | p.1 = p.2}))
    (hσ : Measurable
      (fun q : ↥(uniqueAccessibleSet f \ {p : 𝒳 × 𝒳 | p.1 = p.2}) ↦
        uniqueWitness f q.2.1)) :
    Measurable (augmentationFun f) := by
  intro A hA
  let F : Set (𝒳 × 𝒰) := {p | f p = p.1}
  let U₀ : Set (𝒳 × 𝒳) := uniqueAccessibleSet f \ {p : 𝒳 × 𝒳 | p.1 = p.2}
  let σ₀ : U₀ → 𝒰 := fun q ↦ uniqueWitness f q.2.1
  let S_A : Set (𝒳 × 𝒳) := (↑) '' (σ₀ ⁻¹' A)
  have hS_A : MeasurableSet S_A :=
    (MeasurableEmbedding.subtype_coe hU).measurableSet_image.2 (hσ hA)
  have hpiece1 : MeasurableSet (Prod.snd ⁻¹' A ∩ F) := (measurable_snd hA).inter hF
  have hpiece2 : MeasurableSet ((fun p : 𝒳 × 𝒰 ↦ (f p, p.1)) ⁻¹' S_A) :=
    hS_A.preimage (hf.prodMk measurable_fst)
  have heq : augmentationFun f ⁻¹' A =
      (Prod.snd ⁻¹' A ∩ F) ∪ ((fun p : 𝒳 × 𝒰 ↦ (f p, p.1)) ⁻¹' S_A) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, S_A,
      Set.mem_image, Subtype.exists, Prod.exists]
    by_cases hp : f p = p.1
    · refine ⟨fun h ↦ Or.inl ⟨?_, hp⟩, ?_⟩
      · rwa [augmentationFun_of_fst_eq f hp] at h
      · rintro (⟨h, -⟩ | ⟨a, b, hab, -, heq_pair⟩)
        · rwa [augmentationFun_of_fst_eq f hp]
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq_pair
          exact absurd hp hab.2
    · have hmem : (f p, p.1) ∈ U₀ := swap_pair_mem_offDiag_unique hSymm hDiag hp
      refine ⟨fun h ↦ Or.inr ⟨f p, p.1, hmem, ?_, rfl⟩, ?_⟩
      · change uniqueWitness f hmem.1 ∈ A
        rwa [← augmentationFun_of_mem hmem.1]
      · rintro (⟨-, hfp⟩ | ⟨a, b, hab, hσ_mem, heq_pair⟩)
        · exact absurd hfp hp
        · obtain ⟨rfl, rfl⟩ : a = f p ∧ b = p.1 := Prod.mk.inj heq_pair
          change uniqueWitness f hab.1 ∈ A at hσ_mem
          rwa [augmentationFun_of_mem hab.1]
  rw [heq]
  exact hpiece1.union hpiece2

/-- On general measurable spaces, if `randFunKernel f hf ν` is `μ`-reversible and the three
measurability conditions hold, then `augmentationMap f` preserves `μ.prod ν`. -/
theorem prop_twobasic_of_measurable {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    (hF : MeasurableSet {p : 𝒳 × 𝒰 | f p = p.1})
    (hU : MeasurableSet (uniqueAccessibleSet f \ {p : 𝒳 × 𝒳 | p.1 = p.2}))
    (hσ : Measurable
      (fun q : ↥(uniqueAccessibleSet f \ {p : 𝒳 × 𝒳 | p.1 = p.2}) ↦
        uniqueWitness f q.2.1))
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) :
    (μ.prod ν).map (augmentationMap f) = μ.prod ν := by
  have hgf : Measurable (augmentationFun f) :=
    measurable_augmentationFun_of_measurable hf hSymm hDiag hF hU hσ
  have hH : Measurable (augmentationMap f) := hf.prodMk hgf
  have hmap_eq : (μ.prod ν).map (fun p : 𝒳 × 𝒰 ↦ (p.1, f p)) =
      (μ.prod ν).map (fun p : 𝒳 × 𝒰 ↦ (f p, p.1)) :=
    (isReversible_randFunKernel_iff hf).1 hrev
  let F : Set (𝒳 × 𝒰) := {p | f p = p.1}
  let U₀ : Set (𝒳 × 𝒳) := uniqueAccessibleSet f \ {p : 𝒳 × 𝒳 | p.1 = p.2}
  let ψ : U₀ → 𝒳 × 𝒰 := fun q ↦ (q.1.1, uniqueWitness f q.2.1)
  have hψ : Measurable ψ := (measurable_fst.comp measurable_subtype_coe).prodMk hσ
  ext B hB
  rw [Measure.map_apply hH hB, ← measure_inter_add_sdiff (augmentationMap f ⁻¹' B) hF,
    ← measure_inter_add_sdiff B hF]
  have hF_piece : augmentationMap f ⁻¹' B ∩ F = B ∩ F := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, F]
    constructor
    · rintro ⟨hpB, hpF⟩
      rw [augmentationMap_eq_self_of_fst_eq f hpF] at hpB
      exact ⟨hpB, hpF⟩
    · rintro ⟨hpB, hpF⟩
      rw [augmentationMap_eq_self_of_fst_eq f hpF]
      exact ⟨hpB, hpF⟩
  let S_B : Set (𝒳 × 𝒳) := (↑) '' (ψ ⁻¹' B)
  have hS_B : MeasurableSet S_B :=
    (MeasurableEmbedding.subtype_coe hU).measurableSet_image.2 (hψ hB)
  have hpre_fwd : (fun p : 𝒳 × 𝒰 ↦ (p.1, f p)) ⁻¹' S_B = B \ F := by
    ext p
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_ofPred_eq, F, S_B, Set.mem_image,
      Subtype.exists, Prod.exists, ψ]
    constructor
    · rintro ⟨a, b, hab, hψB, heq⟩
      obtain ⟨rfl, rfl⟩ : a = p.1 ∧ b = f p := Prod.mk.inj heq
      have hw : uniqueWitness f hab.1 = p.2 := (uniqueWitness_eq_iff f hab.1 p.2).2 rfl
      change (p.1, uniqueWitness f hab.1) ∈ B at hψB
      rw [hw] at hψB
      exact ⟨hψB, fun h ↦ hab.2 h.symm⟩
    · rintro ⟨hpB, hpF⟩
      have hmem : (p.1, f p) ∈ U₀ := fst_pair_mem_offDiag_unique hDiag hpF
      refine ⟨p.1, f p, hmem, ?_, rfl⟩
      have hw : uniqueWitness f hmem.1 = p.2 := (uniqueWitness_eq_iff f hmem.1 p.2).2 rfl
      change (p.1, uniqueWitness f hmem.1) ∈ B
      rwa [hw]
  have hpre_rev : (fun p : 𝒳 × 𝒰 ↦ (f p, p.1)) ⁻¹' S_B = augmentationMap f ⁻¹' B \ F := by
    ext p
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_ofPred_eq, F, S_B, Set.mem_image,
      Subtype.exists, Prod.exists, ψ]
    constructor
    · rintro ⟨a, b, hab, hψB, heq⟩
      obtain ⟨rfl, rfl⟩ : a = f p ∧ b = p.1 := Prod.mk.inj heq
      change (f p, uniqueWitness f hab.1) ∈ B at hψB
      rw [← augmentationFun_of_mem hab.1] at hψB
      exact ⟨by simpa [augmentationMap_apply] using hψB, hab.2⟩
    · rintro ⟨hpB, hpF⟩
      have hmem : (f p, p.1) ∈ U₀ := swap_pair_mem_offDiag_unique hSymm hDiag hpF
      refine ⟨f p, p.1, hmem, ?_, rfl⟩
      change (f p, uniqueWitness f hmem.1) ∈ B
      rw [← augmentationFun_of_mem hmem.1]
      simpa [augmentationMap_apply] using hpB
  have hFc_piece : (μ.prod ν) (augmentationMap f ⁻¹' B \ F) = (μ.prod ν) (B \ F) := by
    rw [← hpre_rev, ← hpre_fwd, ← Measure.map_apply (hf.prodMk measurable_fst) hS_B,
      ← Measure.map_apply (measurable_fst.prodMk hf) hS_B, hmap_eq]
  rw [hF_piece, hFc_piece]

/-- Equivalence between invariance of `μ.prod ν` under `augmentationMap f` and `μ`-reversibility
of `randFunKernel f hf ν` on general measurable spaces under the three measurability hypotheses. -/
theorem cor_fgf_of_measurable {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    (hF : MeasurableSet {p : 𝒳 × 𝒰 | f p = p.1})
    (hU : MeasurableSet (uniqueAccessibleSet f \ {p : 𝒳 × 𝒳 | p.1 = p.2}))
    (hσ : Measurable
      (fun q : ↥(uniqueAccessibleSet f \ {p : 𝒳 × 𝒳 | p.1 = p.2}) ↦
        uniqueWitness f q.2.1))
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ.prod ν).map (augmentationMap f) = μ.prod ν ↔ (randFunKernel f hf ν).IsReversible μ := by
  have hgf : Measurable (augmentationFun f) :=
    measurable_augmentationFun_of_measurable hf hSymm hDiag hF hU hσ
  constructor
  · intro hmp
    refine isReversible_randFunKernel_of_involutive_measurePreserving hf hgf
      (involutive_augmentationMap hSymm hDiag) ?_
    have heq : (fun p ↦ (f p, augmentationFun f p)) = augmentationMap f :=
      funext fun p ↦ (augmentationMap_apply f p).symm
    rw [heq]
    exact hmp
  · exact prop_twobasic_of_measurable hf hSymm hDiag hF hU hσ

/-- Existential form of the invariance–reversibility equivalence on general measurable spaces under
the three measurability hypotheses. -/
theorem cor_fgf_exists_of_measurable {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    (hF : MeasurableSet {p : 𝒳 × 𝒰 | f p = p.1})
    (hU : MeasurableSet (uniqueAccessibleSet f \ {p : 𝒳 × 𝒳 | p.1 = p.2}))
    (hσ : Measurable
      (fun q : ↥(uniqueAccessibleSet f \ {p : 𝒳 × 𝒳 | p.1 = p.2}) ↦
        uniqueWitness f q.2.1))
    {ν : Measure 𝒰} [IsFiniteMeasure ν] :
    (∃ μ : Measure 𝒳, IsProbabilityMeasure μ ∧
      (μ.prod ν).map (augmentationMap f) = μ.prod ν) ↔
    (∃ μ : Measure 𝒳, IsProbabilityMeasure μ ∧ (randFunKernel f hf ν).IsReversible μ) :=
  ⟨fun ⟨μ, hμ, hmp⟩ ↦
      ⟨μ, hμ, (cor_fgf_of_measurable hf hSymm hDiag hF hU hσ).1 hmp⟩,
    fun ⟨μ, hμ, hrev⟩ ↦
      ⟨μ, hμ, (cor_fgf_of_measurable hf hSymm hDiag hF hU hσ).2 hrev⟩⟩

end GeneralMeasurableSpace

section StandardBorelSpace

private def offDiagGraph {𝒳 𝒰 : Type*} (f : 𝒳 × 𝒰 → 𝒳) : Set ((𝒳 × 𝒳) × 𝒰) :=
  {q | q.1.1 ≠ q.1.2 ∧ f (q.1.1, q.2) = q.1.2}

private theorem injOn_fst_offDiagGraph {𝒳 𝒰 : Type*} {f : 𝒳 × 𝒰 → 𝒳}
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2}) :
    Set.InjOn Prod.fst (offDiagGraph f) := by
  intro q₁ hq₁ q₂ hq₂ hfst
  have hne : q₁.1.1 ≠ q₁.1.2 := hq₁.1
  have hacc : (q₁.1.1, q₁.1.2) ∈ accessibleSet f := ⟨q₁.2, hq₁.2⟩
  have huniq : (q₁.1.1, q₁.1.2) ∈ uniqueAccessibleSet f := by
    by_contra hnot
    exact hne (hDiag ⟨hacc, hnot⟩)
  rcases huniq with ⟨u, -, hu_uniq⟩
  have hu1 : q₁.2 = u := hu_uniq q₁.2 hq₁.2
  have hq2' : f (q₁.1.1, q₂.2) = q₁.1.2 := by
    simpa [hfst] using hq₂.2
  have hu2 : q₂.2 = u := hu_uniq q₂.2 hq2'
  exact Prod.ext hfst (hu1.trans hu2.symm)

private theorem image_fst_offDiagGraph {𝒳 𝒰 : Type*} {f : 𝒳 × 𝒰 → 𝒳}
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2}) :
    Prod.fst '' offDiagGraph f = uniqueAccessibleSet f \ {p : 𝒳 × 𝒳 | p.1 = p.2} := by
  ext ⟨x, y⟩
  simp only [Set.mem_image, offDiagGraph, Set.mem_ofPred_eq, Prod.exists, Set.mem_sdiff,
    mem_uniqueAccessibleSet_iff]
  constructor
  · rintro ⟨a, b, u, ⟨hne, hfu⟩, heq⟩
    obtain ⟨rfl, rfl⟩ : a = x ∧ b = y := Prod.mk.inj heq
    refine ⟨?_, hne⟩
    by_contra hnot
    have hacc : (a, b) ∈ accessibleSet f := ⟨u, hfu⟩
    exact hne (hDiag ⟨hacc, hnot⟩)
  · rintro ⟨⟨u, hu, -⟩, hne⟩
    exact ⟨x, y, u, ⟨hne, hu⟩, rfl⟩

section MeasurableSetFstEq

variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [MeasurableSpace 𝒰]

private theorem measurableSet_offDiagGraph {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f) :
    MeasurableSet (offDiagGraph f) := by
  have h1 : MeasurableSet {q : (𝒳 × 𝒳) × 𝒰 | q.1.1 ≠ q.1.2} :=
    (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst)).compl
  have h2 : MeasurableSet {q : (𝒳 × 𝒳) × 𝒰 | f (q.1.1, q.2) = q.1.2} :=
    measurableSet_eq_fun
      (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (measurable_snd.comp measurable_fst)
  exact h1.inter h2

/-- On standard Borel spaces, the fixed-first-coordinate locus `{p : 𝒳 × 𝒰 | f p = p.1}` of a
measurable map `f` is measurable. -/
theorem measurableSet_fst_eq_of_standardBorel {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f) :
    MeasurableSet {p : 𝒳 × 𝒰 | f p = p.1} :=
  measurableSet_eq_fun hf measurable_fst

end MeasurableSetFstEq

variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳]
  [MeasurableSpace 𝒰] [StandardBorelSpace 𝒰]

/-- On standard Borel spaces, the off-diagonal uniquely accessible set
`uniqueAccessibleSet f \ {p : 𝒳 × 𝒳 | p.1 = p.2}` is measurable by Lusin–Souslin. -/
theorem measurableSet_offDiag_uniqueAccessibleSet_of_standardBorel {f : 𝒳 × 𝒰 → 𝒳}
    (hf : Measurable f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2}) :
    MeasurableSet (uniqueAccessibleSet f \ {p : 𝒳 × 𝒳 | p.1 = p.2}) := by
  have hG : MeasurableSet (offDiagGraph f) := measurableSet_offDiagGraph hf
  have hinj : Set.InjOn Prod.fst (offDiagGraph f) := injOn_fst_offDiagGraph hDiag
  have hemb : MeasurableEmbedding ((offDiagGraph f).domRestrict Prod.fst) :=
    hG.measurableEmbedding_domRestrict_fst hinj
  have hrange : Set.range ((offDiagGraph f).domRestrict Prod.fst) =
      uniqueAccessibleSet f \ {p : 𝒳 × 𝒳 | p.1 = p.2} := by
    rw [← image_fst_offDiagGraph hDiag]
    ext p
    simp
  rw [← hrange]
  exact hemb.measurableSet_range

/-- On standard Borel spaces, the unique witness `uniqueWitness f` is measurable on the
off-diagonal uniquely accessible set via `Set.InjOn.measurable_graphValue`. -/
theorem measurable_uniqueWitness_offDiag_of_standardBorel {f : 𝒳 × 𝒰 → 𝒳}
    (hf : Measurable f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2}) :
    Measurable
      (fun q : ↥(uniqueAccessibleSet f \ {p : 𝒳 × 𝒳 | p.1 = p.2}) ↦
        uniqueWitness f q.2.1) := by
  have hG : MeasurableSet (offDiagGraph f) := measurableSet_offDiagGraph hf
  have hinj : Set.InjOn Prod.fst (offDiagGraph f) := injOn_fst_offDiagGraph hDiag
  have hgv : Measurable hinj.graphValue := hinj.measurable_graphValue hG
  have himg : Prod.fst '' offDiagGraph f = uniqueAccessibleSet f \ {p : 𝒳 × 𝒳 | p.1 = p.2} :=
    image_fst_offDiagGraph hDiag
  let coerce : ↥(uniqueAccessibleSet f \ {p : 𝒳 × 𝒳 | p.1 = p.2}) →
      ↥(Prod.fst '' offDiagGraph f) := fun q ↦ ⟨q.1, (Set.ext_iff.1 himg q.1).2 q.2⟩
  have hcoerce : Measurable coerce := measurable_subtype_coe.subtype_mk
  have heq : (fun q : ↥(uniqueAccessibleSet f \ {p : 𝒳 × 𝒳 | p.1 = p.2}) ↦
      uniqueWitness f q.2.1) = hinj.graphValue ∘ coerce := by
    ext q
    rw [Function.comp_apply, uniqueWitness_eq_iff]
    have hmem := hinj.graphValue_mem (coerce q)
    exact hmem.2
  rw [heq]
  exact hgv.comp hcoerce

/-- On standard Borel spaces, the canonical augmentation `augmentationFun f` is automatically
measurable under `hf`, symmetry of `accessibleSet f`, and the diagonal condition. -/
theorem measurable_augmentationFun_of_standardBorel {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2}) :
    Measurable (augmentationFun f) :=
  measurable_augmentationFun_of_measurable hf hSymm hDiag
    (measurableSet_fst_eq_of_standardBorel hf)
    (measurableSet_offDiag_uniqueAccessibleSet_of_standardBorel hf hDiag)
    (measurable_uniqueWitness_offDiag_of_standardBorel hf hDiag)

/-- On standard Borel spaces, if `randFunKernel f hf ν` is `μ`-reversible and `f` satisfies the
basic construction assumptions, then the involutive augmentation `augmentationMap f` preserves
`μ.prod ν`. -/
theorem prop_twobasic {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hrev : (randFunKernel f hf ν).IsReversible μ) :
    (μ.prod ν).map (augmentationMap f) = μ.prod ν :=
  prop_twobasic_of_measurable hf hSymm hDiag
    (measurableSet_fst_eq_of_standardBorel hf)
    (measurableSet_offDiag_uniqueAccessibleSet_of_standardBorel hf hDiag)
    (measurable_uniqueWitness_offDiag_of_standardBorel hf hDiag) hrev

/-- On standard Borel spaces, `augmentationMap f` preserves `μ.prod ν` if and only if
`randFunKernel f hf ν` is `μ`-reversible. -/
theorem cor_fgf {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {μ : Measure 𝒳} {ν : Measure 𝒰} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ.prod ν).map (augmentationMap f) = μ.prod ν ↔ (randFunKernel f hf ν).IsReversible μ :=
  cor_fgf_of_measurable hf hSymm hDiag
    (measurableSet_fst_eq_of_standardBorel hf)
    (measurableSet_offDiag_uniqueAccessibleSet_of_standardBorel hf hDiag)
    (measurable_uniqueWitness_offDiag_of_standardBorel hf hDiag)

/-- On standard Borel spaces, there exists a probability measure `μ` making `augmentationMap f`
preserve `μ.prod ν` if and only if there exists a probability measure `μ` making
`randFunKernel f hf ν` `μ`-reversible. -/
theorem cor_fgf_exists {f : 𝒳 × 𝒰 → 𝒳} (hf : Measurable f)
    (hSymm : ∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f)
    (hDiag : accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2})
    {ν : Measure 𝒰} [IsFiniteMeasure ν] :
    (∃ μ : Measure 𝒳, IsProbabilityMeasure μ ∧
      (μ.prod ν).map (augmentationMap f) = μ.prod ν) ↔
    (∃ μ : Measure 𝒳, IsProbabilityMeasure μ ∧ (randFunKernel f hf ν).IsReversible μ) :=
  cor_fgf_exists_of_measurable hf hSymm hDiag
    (measurableSet_fst_eq_of_standardBorel hf)
    (measurableSet_offDiag_uniqueAccessibleSet_of_standardBorel hf hDiag)
    (measurable_uniqueWitness_offDiag_of_standardBorel hf hDiag)

end StandardBorelSpace

/-! ### Non-standard measurable space counterexample -/

section NonStandardCounterexample

/-- Copy of `ℝ` equipped with the countable–cocountable `σ`-algebra. -/
@[ext]
structure CocountableReal where
  /-- Underlying real number. -/
  val : ℝ

/-- Equiv identifying `CocountableReal` with `ℝ`. -/
def cocountableRealEquiv : CocountableReal ≃ ℝ where
  toFun := CocountableReal.val
  invFun := CocountableReal.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- `CocountableReal` is inhabited by `⟨0⟩`. -/
instance : Nonempty CocountableReal := ⟨⟨0⟩⟩

/-- Countable–cocountable `σ`-algebra on `CocountableReal`. -/
instance : MeasurableSpace CocountableReal where
  MeasurableSet' s := s.Countable ∨ sᶜ.Countable
  measurableSet_empty := Or.inl Set.countable_empty
  measurableSet_compl s hs := by
    rw [compl_compl]
    exact hs.symm
  measurableSet_iUnion f hf := by
    by_cases hall : ∀ i, (f i).Countable
    · exact Or.inl (Set.countable_iUnion hall)
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hcomp : (f i₀)ᶜ.Countable := (hf i₀).resolve_left hi₀
      have hsub : (⋃ i, f i)ᶜ ⊆ (f i₀)ᶜ := Set.compl_subset_compl.2 (Set.subset_iUnion f i₀)
      exact Or.inr (hcomp.mono hsub)

/-- Measurability in `CocountableReal` characterizes countable or cocountable sets. -/
@[simp]
theorem measurableSet_cocountableReal_iff {s : Set CocountableReal} :
    MeasurableSet s ↔ s.Countable ∨ sᶜ.Countable :=
  Iff.rfl

/-- Singletons are countable and hence measurable in `CocountableReal`. -/
instance : MeasurableSingletonClass CocountableReal where
  measurableSet_singleton x := Or.inl (Set.countable_singleton x)

private theorem uncountable_cocountableReal : Uncountable CocountableReal :=
  Uncountable.of_equiv ℝ cocountableRealEquiv.symm

private theorem not_countable_univ_cocountableReal :
    ¬ (Set.univ : Set CocountableReal).Countable := by
  have := uncountable_cocountableReal
  exact Set.not_countable_univ

/-- Countable additivity of the `0`–`1` countable–cocountable set function on
`CocountableReal`. -/
theorem cocountableProb_mU (f : ℕ → Set CocountableReal)
    (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise fun i j ↦ Disjoint (f i) (f j)) :
    (@ite ℝ≥0∞ ((⋃ i, f i).Countable) (Classical.propDecidable _) 0 1) =
    ∑' i, @ite ℝ≥0∞ ((f i).Countable) (Classical.propDecidable _) 0 1 := by
  classical
  have hatmost : ∀ i j, i ≠ j → ¬ (f i).Countable → (f j).Countable := by
    intro i j hij hni
    by_contra hnj
    have hci : (f i)ᶜ.Countable := (hf i).resolve_left hni
    have hcj : (f j)ᶜ.Countable := (hf j).resolve_left hnj
    have hunion : ((f i)ᶜ ∪ (f j)ᶜ).Countable := hci.union hcj
    have hne : (f i)ᶜ ∪ (f j)ᶜ ≠ Set.univ := by
      intro heq
      apply not_countable_univ_cocountableReal
      simpa [heq] using hunion
    have hex : ∃ x : CocountableReal, x ∉ (f i)ᶜ ∪ (f j)ᶜ := by
      by_contra hnone
      push Not at hnone
      exact hne (Set.eq_univ_iff_forall.2 hnone)
    obtain ⟨x, hx⟩ := hex
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hx
    exact (hd hij).le_bot hx
  by_cases hall : ∀ i, (f i).Countable
  · have hu : (⋃ i, f i).Countable := Set.countable_iUnion hall
    simp [hu, hall]
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hnu : ¬ (⋃ i, f i).Countable := fun hc ↦
      hi₀ (hc.mono (Set.subset_iUnion f i₀))
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h hnu)]
    symm
    refine (tsum_eq_single i₀ fun j hj ↦ ?_).trans ?_
    · exact ite_eq_left_iff.2 fun h ↦ absurd (hatmost i₀ j hj.symm hi₀) h
    · exact ite_eq_right_iff.2 fun h ↦ absurd h hi₀

/-- The `0`–`1` countable–cocountable probability measure on `CocountableReal`. -/
noncomputable def cocountableProb : Measure CocountableReal :=
  Measure.ofMeasurable
    (fun s _ ↦ @ite ℝ≥0∞ (s.Countable) (Classical.propDecidable _) 0 1)
    ((@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).2 fun h ↦
      absurd Set.countable_empty h)
    (fun f hf hd ↦ cocountableProb_mU f hf hd)

/-- Evaluates `cocountableProb` on a countable set. -/
@[simp]
theorem cocountableProb_apply_of_countable {s : Set CocountableReal} (hs : s.Countable) :
    cocountableProb s = 0 := by
  classical
  have hm : MeasurableSet s := Or.inl hs
  rw [cocountableProb, Measure.ofMeasurable_apply s hm]
  exact ite_eq_left_iff.2 fun h ↦ absurd hs h

/-- Evaluates `cocountableProb` on an uncountable measurable set. -/
theorem cocountableProb_apply_of_not_countable {s : Set CocountableReal}
    (hs : MeasurableSet s) (hnc : ¬ s.Countable) :
    cocountableProb s = 1 := by
  classical
  rw [cocountableProb, Measure.ofMeasurable_apply s hs]
  exact ite_eq_right_iff.2 fun h ↦ absurd h hnc

/-- `cocountableProb` is a probability measure on `CocountableReal`. -/
instance isProbabilityMeasure_cocountableProb : IsProbabilityMeasure cocountableProb where
  measure_univ :=
    cocountableProb_apply_of_not_countable MeasurableSet.univ not_countable_univ_cocountableReal

/-- Biased two-point probability measure `(3/4) δ_true + (1/4) δ_false` on `Bool`. -/
noncomputable def cocountableNu : Measure Bool :=
  (3 / 4 : ℝ≥0∞) • Measure.dirac true + (1 / 4 : ℝ≥0∞) • Measure.dirac false

/-- Definitional expansion of `cocountableNu`. -/
theorem cocountableNu_def :
    cocountableNu =
      (3 / 4 : ℝ≥0∞) • Measure.dirac true + (1 / 4 : ℝ≥0∞) • Measure.dirac false :=
  rfl

/-- `cocountableNu` is a probability measure on `Bool`. -/
instance isProbabilityMeasure_cocountableNu : IsProbabilityMeasure cocountableNu where
  measure_univ := by
    simp only [cocountableNu, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.add_div, show (3 + 1 : ℝ≥0∞) = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]

/-- Shift random function `(x, u) ↦ if u then x + 1 else x - 1` on `CocountableReal × Bool`. -/
noncomputable def cocountableF (p : CocountableReal × Bool) : CocountableReal :=
  ⟨if p.2 then p.1.val + 1 else p.1.val - 1⟩

/-- Definitional expansion of `cocountableF`. -/
theorem cocountableF_def (p : CocountableReal × Bool) :
    cocountableF p = ⟨if p.2 then p.1.val + 1 else p.1.val - 1⟩ :=
  rfl

/-- Component-wise formula for `cocountableF`. -/
@[simp, grind =]
theorem cocountableF_apply (x : CocountableReal) (b : Bool) :
    cocountableF (x, b) = ⟨if b then x.val + 1 else x.val - 1⟩ :=
  rfl

private def cocountableShiftEquiv (c : ℝ) : CocountableReal ≃ CocountableReal where
  toFun x := ⟨x.val + c⟩
  invFun x := ⟨x.val - c⟩
  left_inv x := CocountableReal.ext (by ring)
  right_inv x := CocountableReal.ext (by ring)

private theorem measurable_cocountable_equiv (e : CocountableReal ≃ CocountableReal) :
    Measurable e := by
  intro s hs
  rw [measurableSet_cocountableReal_iff] at hs ⊢
  rcases hs with hc | hcc
  · exact Or.inl (hc.preimage e.injective)
  · rw [← Set.preimage_compl]
    exact Or.inr (hcc.preimage e.injective)

/-- `cocountableF` is measurable with respect to the product `σ`-algebra on
`CocountableReal × Bool`. -/
theorem measurable_cocountableF : Measurable cocountableF := by
  intro s hs
  let sTrue : Set CocountableReal := (cocountableShiftEquiv 1) ⁻¹' s
  let sFalse : Set CocountableReal := (cocountableShiftEquiv (-1)) ⁻¹' s
  have ht : MeasurableSet sTrue := measurable_cocountable_equiv (cocountableShiftEquiv 1) hs
  have hf : MeasurableSet sFalse := measurable_cocountable_equiv (cocountableShiftEquiv (-1)) hs
  have hpre : cocountableF ⁻¹' s =
      (sTrue ×ˢ ({true} : Set Bool)) ∪ (sFalse ×ˢ ({false} : Set Bool)) := by
    ext ⟨x, b⟩
    cases b <;>
      simp [cocountableF, sTrue, sFalse, cocountableShiftEquiv, sub_eq_add_neg]
  rw [hpre]
  exact (ht.prod (measurableSet_singleton true)).union (hf.prod (measurableSet_singleton false))

/-- `accessibleSet cocountableF` is symmetric. -/
theorem accessibleSet_cocountableF_symm :
    ∀ x y : CocountableReal, (x, y) ∈ accessibleSet cocountableF →
      (y, x) ∈ accessibleSet cocountableF := by
  intro x y ⟨b, hb⟩
  cases b
  · refine ⟨true, CocountableReal.ext ?_⟩
    have hval := congrArg CocountableReal.val hb
    simp only [cocountableF, ite_true, ite_false, Bool.false_eq_true] at hval ⊢
    linarith
  · refine ⟨false, CocountableReal.ext ?_⟩
    have hval := congrArg CocountableReal.val hb
    simp only [cocountableF, ite_true, ite_false, Bool.false_eq_true] at hval ⊢
    linarith

/-- Every accessible pair for `cocountableF` is uniquely accessible. -/
theorem accessibleSet_diff_uniqueAccessibleSet_cocountableF :
    accessibleSet cocountableF \ uniqueAccessibleSet cocountableF ⊆
      {p : CocountableReal × CocountableReal | p.1 = p.2} := by
  rintro ⟨x, y⟩ ⟨⟨b, hb⟩, hnot⟩
  exfalso
  apply hnot
  refine ⟨b, hb, fun b' hb' ↦ ?_⟩
  cases b <;> cases b'
  · rfl
  · exfalso
    have h1 := congrArg CocountableReal.val hb
    have h2 := congrArg CocountableReal.val hb'
    simp only [cocountableF, ite_true, ite_false, Bool.false_eq_true] at h1 h2
    linarith
  · exfalso
    have h1 := congrArg CocountableReal.val hb
    have h2 := congrArg CocountableReal.val hb'
    simp only [cocountableF, ite_true, ite_false, Bool.false_eq_true] at h1 h2
    linarith
  · rfl

/-- Explicit formula `augmentationFun cocountableF (x, u) = !u`. -/
theorem augmentationFun_cocountableF (p : CocountableReal × Bool) :
    augmentationFun cocountableF p = !p.2 := by
  have hacc : (cocountableF p, p.1) ∈ accessibleSet cocountableF :=
    accessibleSet_cocountableF_symm p.1 (cocountableF p) ⟨p.2, rfl⟩
  have huniq : (cocountableF p, p.1) ∈ uniqueAccessibleSet cocountableF := by
    by_contra hnot
    have heq : cocountableF p = p.1 :=
      accessibleSet_diff_uniqueAccessibleSet_cocountableF ⟨hacc, hnot⟩
    have hval := congrArg CocountableReal.val heq
    cases hb : p.2 <;> simp [cocountableF, hb] at hval
  rw [augmentationFun_of_mem huniq, uniqueWitness_eq_iff]
  cases hb : p.2 <;> exact CocountableReal.ext (by simp [cocountableF, hb])

/-- `augmentationFun cocountableF` is measurable despite the failure of standard Borelness. -/
theorem measurable_augmentationFun_cocountableF : Measurable (augmentationFun cocountableF) := by
  have heq : augmentationFun cocountableF = fun p : CocountableReal × Bool ↦ !p.2 :=
    funext augmentationFun_cocountableF
  rw [heq]
  exact Measurable.of_discrete.comp measurable_snd

/-- The fixed-first-coordinate locus of `cocountableF` is empty, hence measurable. -/
theorem measurableSet_fixed_cocountableF :
    MeasurableSet {p : CocountableReal × Bool | cocountableF p = p.1} := by
  have hemp : {p : CocountableReal × Bool | cocountableF p = p.1} = ∅ := by
    ext ⟨x, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have hval := congrArg CocountableReal.val h
    cases b <;> simp [cocountableF] at hval
  rw [hemp]
  exact MeasurableSet.empty

private theorem cocountable_countable_preimage_shifts {S : Set CocountableReal} (hS : S.Countable) :
    {x : CocountableReal | ⟨x.val + 1⟩ ∈ S ∨ ⟨x.val - 1⟩ ∈ S}.Countable := by
  have h1 : {x : CocountableReal | ⟨x.val + 1⟩ ∈ S}.Countable :=
    hS.preimage (cocountableShiftEquiv 1).injective
  have h2_eq : {x : CocountableReal | ⟨x.val - 1⟩ ∈ S} = (cocountableShiftEquiv (-1)) ⁻¹' S := by
    ext x
    simp [cocountableShiftEquiv, sub_eq_add_neg]
  have h2 : {x : CocountableReal | ⟨x.val - 1⟩ ∈ S}.Countable := by
    rw [h2_eq]
    exact hS.preimage (cocountableShiftEquiv (-1)).injective
  exact h1.union h2

private theorem cocountable_uncountable_inter_shifts {A B : Set CocountableReal}
    (hAm : MeasurableSet A) (hAn : ¬ A.Countable) (hBm : MeasurableSet B) (hBn : ¬ B.Countable) :
    ¬ {x : CocountableReal | x ∈ A ∧ ⟨x.val + 1⟩ ∈ B ∧ ⟨x.val - 1⟩ ∈ B}.Countable ∧
      MeasurableSet {x : CocountableReal | x ∈ A ∧ ⟨x.val + 1⟩ ∈ B ∧ ⟨x.val - 1⟩ ∈ B} := by
  let C : Set CocountableReal := {x | x ∈ A ∧ ⟨x.val + 1⟩ ∈ B ∧ ⟨x.val - 1⟩ ∈ B}
  have hAc : Aᶜ.Countable := hAm.resolve_left hAn
  have hBc : Bᶜ.Countable := hBm.resolve_left hBn
  have hB1 : {x : CocountableReal | ⟨x.val + 1⟩ ∈ Bᶜ}.Countable :=
    hBc.preimage (cocountableShiftEquiv 1).injective
  have hB2_eq : {x : CocountableReal | ⟨x.val - 1⟩ ∈ Bᶜ} =
      (cocountableShiftEquiv (-1)) ⁻¹' Bᶜ := by
    ext x
    simp [cocountableShiftEquiv, sub_eq_add_neg]
  have hB2 : {x : CocountableReal | ⟨x.val - 1⟩ ∈ Bᶜ}.Countable := by
    rw [hB2_eq]
    exact hBc.preimage (cocountableShiftEquiv (-1)).injective
  have hCc : Cᶜ.Countable := by
    have hsub : Cᶜ ⊆ Aᶜ ∪ ({x : CocountableReal | ⟨x.val + 1⟩ ∈ Bᶜ} ∪
        {x : CocountableReal | ⟨x.val - 1⟩ ∈ Bᶜ}) := by
      intro x hx
      simp only [C, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and] at hx
      by_cases hxa : x ∈ A
      · by_cases hxb1 : ⟨x.val + 1⟩ ∈ B
        · exact Or.inr (Or.inr (hx hxa hxb1))
        · exact Or.inr (Or.inl hxb1)
      · exact Or.inl hxa
    exact (hAc.union (hB1.union hB2)).mono hsub
  refine ⟨fun hC ↦ not_countable_univ_cocountableReal ?_, Or.inr hCc⟩
  rw [← Set.union_compl_self C]
  exact hC.union hCc

private theorem cocountable_fwd_map_eq :
    (cocountableProb.prod cocountableNu).map (fun p : CocountableReal × Bool ↦
        (p.1, cocountableF p)) =
      cocountableProb.prod cocountableProb := by
  have hm : Measurable (fun p : CocountableReal × Bool ↦ (p.1, cocountableF p)) :=
    measurable_fst.prodMk measurable_cocountableF
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.map_apply hm (hA.prod hB), Measure.prod_prod]
  by_cases hAc : A.Countable
  · have hsub : (fun p : CocountableReal × Bool ↦ (p.1, cocountableF p)) ⁻¹' (A ×ˢ B) ⊆
        A ×ˢ Set.univ := fun p hp ↦ ⟨hp.1, trivial⟩
    have hle : (cocountableProb.prod cocountableNu)
        ((fun p : CocountableReal × Bool ↦ (p.1, cocountableF p)) ⁻¹' (A ×ˢ B)) ≤ 0 := by
      calc (cocountableProb.prod cocountableNu)
            ((fun p : CocountableReal × Bool ↦ (p.1, cocountableF p)) ⁻¹' (A ×ˢ B))
          ≤ (cocountableProb.prod cocountableNu) (A ×ˢ Set.univ) := measure_mono hsub
        _ = cocountableProb A * cocountableNu Set.univ := Measure.prod_prod A Set.univ
        _ = 0 := by simp [cocountableProb_apply_of_countable hAc]
    rw [le_zero_iff.1 hle, cocountableProb_apply_of_countable hAc, zero_mul]
  · by_cases hBc : B.Countable
    · let B' : Set CocountableReal := {x | ⟨x.val + 1⟩ ∈ B ∨ ⟨x.val - 1⟩ ∈ B}
      have hB' : B'.Countable := cocountable_countable_preimage_shifts hBc
      have hsub : (fun p : CocountableReal × Bool ↦ (p.1, cocountableF p)) ⁻¹' (A ×ˢ B) ⊆
          B' ×ˢ Set.univ := by
        rintro ⟨x, b⟩ ⟨-, hfb⟩
        refine ⟨?_, trivial⟩
        cases b
        · exact Or.inr (by simpa [cocountableF] using hfb)
        · exact Or.inl (by simpa [cocountableF] using hfb)
      have hle : (cocountableProb.prod cocountableNu)
          ((fun p : CocountableReal × Bool ↦ (p.1, cocountableF p)) ⁻¹' (A ×ˢ B)) ≤ 0 := by
        calc (cocountableProb.prod cocountableNu)
              ((fun p : CocountableReal × Bool ↦ (p.1, cocountableF p)) ⁻¹' (A ×ˢ B))
            ≤ (cocountableProb.prod cocountableNu) (B' ×ˢ Set.univ) := measure_mono hsub
          _ = cocountableProb B' * cocountableNu Set.univ := Measure.prod_prod B' Set.univ
          _ = 0 := by simp [cocountableProb_apply_of_countable hB']
      rw [le_zero_iff.1 hle, cocountableProb_apply_of_countable hBc, mul_zero]
    · obtain ⟨hCnc, hCm⟩ := cocountable_uncountable_inter_shifts hA hAc hB hBc
      let C : Set CocountableReal := {x | x ∈ A ∧ ⟨x.val + 1⟩ ∈ B ∧ ⟨x.val - 1⟩ ∈ B}
      have hsub : C ×ˢ Set.univ ⊆
          (fun p : CocountableReal × Bool ↦ (p.1, cocountableF p)) ⁻¹' (A ×ˢ B) := by
        rintro ⟨x, b⟩ ⟨hx, -⟩
        dsimp only [C] at hx
        cases b <;> simp [cocountableF, hx.1, hx.2.1, hx.2.2]
      have hge : 1 ≤ (cocountableProb.prod cocountableNu)
          ((fun p : CocountableReal × Bool ↦ (p.1, cocountableF p)) ⁻¹' (A ×ˢ B)) := by
        calc (1 : ℝ≥0∞)
            = cocountableProb C * cocountableNu Set.univ := by
                rw [cocountableProb_apply_of_not_countable hCm hCnc, measure_univ, mul_one]
          _ = (cocountableProb.prod cocountableNu) (C ×ˢ Set.univ) := (Measure.prod_prod C _).symm
          _ ≤ (cocountableProb.prod cocountableNu)
                ((fun p : CocountableReal × Bool ↦ (p.1, cocountableF p)) ⁻¹' (A ×ˢ B)) :=
              measure_mono hsub
      have hle : (cocountableProb.prod cocountableNu)
          ((fun p : CocountableReal × Bool ↦ (p.1, cocountableF p)) ⁻¹' (A ×ˢ B)) ≤ 1 := by
        calc (cocountableProb.prod cocountableNu) _
            ≤ (cocountableProb.prod cocountableNu) Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      rw [le_antisymm hle hge, cocountableProb_apply_of_not_countable hA hAc,
        cocountableProb_apply_of_not_countable hB hBc, mul_one]

private theorem cocountable_rev_map_eq :
    (cocountableProb.prod cocountableNu).map (fun p : CocountableReal × Bool ↦
        (cocountableF p, p.1)) =
      cocountableProb.prod cocountableProb := by
  have hm : Measurable (fun p : CocountableReal × Bool ↦ (cocountableF p, p.1)) :=
    measurable_cocountableF.prodMk measurable_fst
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.map_apply hm (hA.prod hB), Measure.prod_prod]
  by_cases hBc : B.Countable
  · have hsub : (fun p : CocountableReal × Bool ↦ (cocountableF p, p.1)) ⁻¹' (A ×ˢ B) ⊆
        B ×ˢ Set.univ := fun p hp ↦ ⟨hp.2, trivial⟩
    have hle : (cocountableProb.prod cocountableNu)
        ((fun p : CocountableReal × Bool ↦ (cocountableF p, p.1)) ⁻¹' (A ×ˢ B)) ≤ 0 := by
      calc (cocountableProb.prod cocountableNu)
            ((fun p : CocountableReal × Bool ↦ (cocountableF p, p.1)) ⁻¹' (A ×ˢ B))
          ≤ (cocountableProb.prod cocountableNu) (B ×ˢ Set.univ) := measure_mono hsub
        _ = cocountableProb B * cocountableNu Set.univ := Measure.prod_prod B Set.univ
        _ = 0 := by simp [cocountableProb_apply_of_countable hBc]
    rw [le_zero_iff.1 hle, cocountableProb_apply_of_countable hBc, mul_zero]
  · by_cases hAc : A.Countable
    · let A' : Set CocountableReal := {x | ⟨x.val + 1⟩ ∈ A ∨ ⟨x.val - 1⟩ ∈ A}
      have hA' : A'.Countable := cocountable_countable_preimage_shifts hAc
      have hsub : (fun p : CocountableReal × Bool ↦ (cocountableF p, p.1)) ⁻¹' (A ×ˢ B) ⊆
          A' ×ˢ Set.univ := by
        rintro ⟨x, b⟩ ⟨hfa, -⟩
        refine ⟨?_, trivial⟩
        cases b
        · exact Or.inr (by simpa [cocountableF] using hfa)
        · exact Or.inl (by simpa [cocountableF] using hfa)
      have hle : (cocountableProb.prod cocountableNu)
          ((fun p : CocountableReal × Bool ↦ (cocountableF p, p.1)) ⁻¹' (A ×ˢ B)) ≤ 0 := by
        calc (cocountableProb.prod cocountableNu)
              ((fun p : CocountableReal × Bool ↦ (cocountableF p, p.1)) ⁻¹' (A ×ˢ B))
            ≤ (cocountableProb.prod cocountableNu) (A' ×ˢ Set.univ) := measure_mono hsub
          _ = cocountableProb A' * cocountableNu Set.univ := Measure.prod_prod A' Set.univ
          _ = 0 := by simp [cocountableProb_apply_of_countable hA']
      rw [le_zero_iff.1 hle, cocountableProb_apply_of_countable hAc, zero_mul]
    · obtain ⟨hCnc, hCm⟩ := cocountable_uncountable_inter_shifts hB hBc hA hAc
      let C : Set CocountableReal := {x | x ∈ B ∧ ⟨x.val + 1⟩ ∈ A ∧ ⟨x.val - 1⟩ ∈ A}
      have hsub : C ×ˢ Set.univ ⊆
          (fun p : CocountableReal × Bool ↦ (cocountableF p, p.1)) ⁻¹' (A ×ˢ B) := by
        rintro ⟨x, b⟩ ⟨hx, -⟩
        dsimp only [C] at hx
        cases b <;> simp [cocountableF, hx.1, hx.2.1, hx.2.2]
      have hge : 1 ≤ (cocountableProb.prod cocountableNu)
          ((fun p : CocountableReal × Bool ↦ (cocountableF p, p.1)) ⁻¹' (A ×ˢ B)) := by
        calc (1 : ℝ≥0∞)
            = cocountableProb C * cocountableNu Set.univ := by
                rw [cocountableProb_apply_of_not_countable hCm hCnc, measure_univ, mul_one]
          _ = (cocountableProb.prod cocountableNu) (C ×ˢ Set.univ) := (Measure.prod_prod C _).symm
          _ ≤ (cocountableProb.prod cocountableNu)
                ((fun p : CocountableReal × Bool ↦ (cocountableF p, p.1)) ⁻¹' (A ×ˢ B)) :=
              measure_mono hsub
      have hle : (cocountableProb.prod cocountableNu)
          ((fun p : CocountableReal × Bool ↦ (cocountableF p, p.1)) ⁻¹' (A ×ˢ B)) ≤ 1 := by
        calc (cocountableProb.prod cocountableNu) _
            ≤ (cocountableProb.prod cocountableNu) Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      rw [le_antisymm hle hge, cocountableProb_apply_of_not_countable hA hAc,
        cocountableProb_apply_of_not_countable hB hBc, mul_one]

/-- The random-function kernel generated by `cocountableF` and `cocountableNu` is
`cocountableProb`-reversible. -/
theorem isReversible_cocountableF :
    (randFunKernel cocountableF measurable_cocountableF cocountableNu).IsReversible
      cocountableProb := by
  rw [isReversible_randFunKernel_iff measurable_cocountableF, cocountable_fwd_map_eq,
    cocountable_rev_map_eq]

/-- No probability measure `μ'` on `CocountableReal` makes `μ'.prod cocountableNu` invariant
under `augmentationMap cocountableF`. -/
theorem cocountableF_not_measurePreserving (μ' : Measure CocountableReal)
    [IsProbabilityMeasure μ'] :
    (μ'.prod cocountableNu).map (augmentationMap cocountableF) ≠ μ'.prod cocountableNu := by
  intro heq
  have hm : Measurable (augmentationMap cocountableF) :=
    measurable_cocountableF.prodMk measurable_augmentationFun_cocountableF
  let S : Set (CocountableReal × Bool) := Set.univ ×ˢ ({true} : Set Bool)
  have hS : MeasurableSet S := MeasurableSet.univ.prod (measurableSet_singleton true)
  have hpre : augmentationMap cocountableF ⁻¹' S = Set.univ ×ˢ ({false} : Set Bool) := by
    ext ⟨x, b⟩
    cases b <;> simp [S, augmentationMap_apply, augmentationFun_cocountableF]
  have hval := congrArg (fun m : Measure (CocountableReal × Bool) ↦ m S) heq
  rw [Measure.map_apply hm hS, hpre, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul,
    one_mul] at hval
  have hfalse : cocountableNu ({false} : Set Bool) = 1 / 4 := by
    simp [cocountableNu]
  have htrue : cocountableNu ({true} : Set Bool) = 3 / 4 := by
    simp [cocountableNu]
  rw [hfalse, htrue] at hval
  have hcongr := congrArg ENNReal.toReal hval
  norm_num at hcongr

/-- Counterexample showing that without auxiliary measurability of the off-diagonal uniquely
accessible set and witness, reversibility and measurability of `augmentationFun f` do not imply
invariance of `μ.prod ν` under `augmentationMap f` on general measurable spaces. -/
theorem prop_twobasic_general_counterexample :
    ∃ (𝒳 𝒰 : Type) (_ : MeasurableSpace 𝒳) (_ : MeasurableSpace 𝒰)
      (f : 𝒳 × 𝒰 → 𝒳) (hf : Measurable f)
      (μ : Measure 𝒳) (ν : Measure 𝒰),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        (∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f) ∧
        (accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2}) ∧
        MeasurableSet {p : 𝒳 × 𝒰 | f p = p.1} ∧
        Measurable (augmentationFun f) ∧
        (randFunKernel f hf ν).IsReversible μ ∧
        (μ.prod ν).map (augmentationMap f) ≠ μ.prod ν :=
  ⟨CocountableReal, Bool, inferInstance, inferInstance, cocountableF, measurable_cocountableF,
    cocountableProb, cocountableNu, isProbabilityMeasure_cocountableProb,
    isProbabilityMeasure_cocountableNu, accessibleSet_cocountableF_symm,
    accessibleSet_diff_uniqueAccessibleSet_cocountableF, measurableSet_fixed_cocountableF,
    measurable_augmentationFun_cocountableF, isReversible_cocountableF,
    cocountableF_not_measurePreserving cocountableProb⟩

/-- Counterexample showing that on general measurable spaces, existence of a reversible probability
measure `μ` for `randFunKernel f hf ν` need not imply existence of any product probability
measure `μ'.prod ν` preserved by `augmentationMap f`. -/
theorem cor_fgf_general_counterexample :
    ∃ (𝒳 𝒰 : Type) (_ : MeasurableSpace 𝒳) (_ : MeasurableSpace 𝒰)
      (f : 𝒳 × 𝒰 → 𝒳) (hf : Measurable f) (ν : Measure 𝒰),
      IsProbabilityMeasure ν ∧
        (∀ x y, (x, y) ∈ accessibleSet f → (y, x) ∈ accessibleSet f) ∧
        (accessibleSet f \ uniqueAccessibleSet f ⊆ {p | p.1 = p.2}) ∧
        MeasurableSet {p : 𝒳 × 𝒰 | f p = p.1} ∧
        Measurable (augmentationFun f) ∧
        (∃ μ : Measure 𝒳, IsProbabilityMeasure μ ∧ (randFunKernel f hf ν).IsReversible μ) ∧
        ¬ ∃ μ : Measure 𝒳, IsProbabilityMeasure μ ∧
          (μ.prod ν).map (augmentationMap f) = μ.prod ν :=
  ⟨CocountableReal, Bool, inferInstance, inferInstance, cocountableF, measurable_cocountableF,
    cocountableNu, isProbabilityMeasure_cocountableNu, accessibleSet_cocountableF_symm,
    accessibleSet_diff_uniqueAccessibleSet_cocountableF, measurableSet_fixed_cocountableF,
    measurable_augmentationFun_cocountableF,
    ⟨cocountableProb, isProbabilityMeasure_cocountableProb, isReversible_cocountableF⟩,
    fun ⟨μ, _, hmp⟩ ↦ cocountableF_not_measurePreserving μ hmp⟩

end NonStandardCounterexample

/-! ### Section 3: Ultra-discrete KdV probability measures on `ℤ` -/

section KdVMeasures

/-- Finite normalizing constant `Z(θ, -ℓ, ℓ) = ∑_{i=-ℓ}^{ℓ} θ^i`. -/
noncomputable def kdvZFin (θ : ℝ) (ℓ : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, θ ^ i

/-- Definitional expansion of `kdvZFin`. -/
theorem kdvZFin_def (θ : ℝ) (ℓ : ℕ) :
    kdvZFin θ ℓ = ∑ i ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, θ ^ i :=
  rfl

/-- Positivity of `kdvZFin θ ℓ` for `0 < θ`. -/
theorem kdvZFin_pos {θ : ℝ} (hθ : 0 < θ) (ℓ : ℕ) : 0 < kdvZFin θ ℓ := by
  rw [kdvZFin_def]
  refine Finset.sum_pos (fun i _ ↦ zpow_pos hθ i) ⟨0, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩
  · exact Int.neg_nonpos_of_nonneg (Nat.cast_nonneg ℓ)
  · exact Nat.cast_nonneg ℓ

/-- Infinite normalizing constant `Z(θ, -ℓ, +∞) = θ^(-ℓ) / (1 - θ)`. -/
noncomputable def kdvZInf (θ : ℝ) (ℓ : ℕ) : ℝ :=
  θ ^ (-(ℓ : ℤ)) / (1 - θ)

/-- Definitional expansion of `kdvZInf`. -/
theorem kdvZInf_def (θ : ℝ) (ℓ : ℕ) : kdvZInf θ ℓ = θ ^ (-(ℓ : ℤ)) / (1 - θ) :=
  rfl

/-- Positivity of `kdvZInf θ ℓ` for `0 < θ < 1`. -/
theorem kdvZInf_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ℓ : ℕ) : 0 < kdvZInf θ ℓ :=
  div_pos (zpow_pos hθ0 _) (sub_pos.2 hθ1)

/-- The geometric series `∑_{u ≥ -ℓ} θ^u` converges to `kdvZInf θ ℓ`. -/
theorem hasSum_kdvZInf {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ℓ : ℕ) :
    HasSum (fun u : Set.Ici (-(ℓ : ℤ)) ↦ θ ^ (u : ℤ)) (kdvZInf θ ℓ) := by
  have hgeom : HasSum (fun k : ℕ ↦ θ ^ (-(ℓ : ℤ)) * θ ^ k) (θ ^ (-(ℓ : ℤ)) * (1 - θ)⁻¹) :=
    (hasSum_geometric_of_lt_one hθ0.le hθ1).mul_left (θ ^ (-(ℓ : ℤ)))
  let e : ℕ ≃ Set.Ici (-(ℓ : ℤ)) :=
    { toFun := fun k ↦ ⟨-(ℓ : ℤ) + (k : ℤ), Set.mem_Ici.2 (by omega)⟩
      invFun := fun u ↦ (u.1 + (ℓ : ℤ)).toNat
      left_inv := fun k ↦ by
        dsimp only
        rw [show -(ℓ : ℤ) + (k : ℤ) + (ℓ : ℤ) = (k : ℤ) by ring, Int.toNat_natCast]
      right_inv := fun u ↦ Subtype.ext (by
        have hu : -(ℓ : ℤ) ≤ u.1 := Set.mem_Ici.1 u.2
        dsimp only
        rw [Int.toNat_of_nonneg (by omega)]
        omega) }
  rw [kdvZInf_def, div_eq_mul_inv, ← e.hasSum_iff]
  refine hgeom.congr_fun fun k ↦ ?_
  have hval : ((e k : Set.Ici (-(ℓ : ℤ))) : ℤ) = -(ℓ : ℤ) + (k : ℤ) := rfl
  dsimp only [Function.comp_apply]
  rw [hval, zpow_add₀ hθ0.ne', zpow_natCast]

/-- Point mass weights for `kdvMu θ ℓ` on `ℤ`. -/
noncomputable def kdvMuWeight (θ : ℝ) (ℓ : ℕ) (x : ℤ) : ℝ :=
  if x ∈ Set.Icc (-(ℓ : ℤ)) ℓ then θ ^ x / kdvZFin θ ℓ else 0

/-- Definitional expansion of `kdvMuWeight`. -/
theorem kdvMuWeight_def (θ : ℝ) (ℓ : ℕ) (x : ℤ) :
    kdvMuWeight θ ℓ x = if x ∈ Set.Icc (-(ℓ : ℤ)) ℓ then θ ^ x / kdvZFin θ ℓ else 0 :=
  rfl

/-- Nonnegativity of `kdvMuWeight θ ℓ`. -/
theorem kdvMuWeight_nonneg {θ : ℝ} (hθ0 : 0 < θ) (ℓ : ℕ) (x : ℤ) : 0 ≤ kdvMuWeight θ ℓ x := by
  rw [kdvMuWeight_def]
  split_ifs
  · exact div_nonneg (zpow_nonneg hθ0.le x) (kdvZFin_pos hθ0 ℓ).le
  · exact le_rfl

/-- The weights `kdvMuWeight θ ℓ` sum to `1` over `ℤ`. -/
theorem hasSum_kdvMuWeight {θ : ℝ} (hθ0 : 0 < θ) (ℓ : ℕ) :
    HasSum (kdvMuWeight θ ℓ) 1 := by
  have hsum : HasSum (kdvMuWeight θ ℓ) (∑ i ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, kdvMuWeight θ ℓ i) := by
    refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    simp [kdvMuWeight_def, Set.mem_Icc, hi]
  have hval : ∑ i ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, kdvMuWeight θ ℓ i = 1 := by
    calc ∑ i ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, kdvMuWeight θ ℓ i
        = ∑ i ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, θ ^ i / kdvZFin θ ℓ := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp only [Finset.mem_Icc] at hi
            simp [kdvMuWeight_def, Set.mem_Icc, hi]
      _ = (∑ i ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, θ ^ i) / kdvZFin θ ℓ := (Finset.sum_div _ _ _).symm
      _ = kdvZFin θ ℓ / kdvZFin θ ℓ := rfl
      _ = 1 := div_self (kdvZFin_pos hθ0 ℓ).ne'
  rwa [hval] at hsum

/-- Point mass weights for `kdvNu θ ℓ` on `ℤ`. -/
noncomputable def kdvNuWeight (θ : ℝ) (ℓ : ℕ) (u : ℤ) : ℝ :=
  if -(ℓ : ℤ) ≤ u then θ ^ u / kdvZInf θ ℓ else 0

/-- Definitional expansion of `kdvNuWeight`. -/
theorem kdvNuWeight_def (θ : ℝ) (ℓ : ℕ) (u : ℤ) :
    kdvNuWeight θ ℓ u = if -(ℓ : ℤ) ≤ u then θ ^ u / kdvZInf θ ℓ else 0 :=
  rfl

/-- Nonnegativity of `kdvNuWeight θ ℓ`. -/
theorem kdvNuWeight_nonneg {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ℓ : ℕ) (u : ℤ) :
    0 ≤ kdvNuWeight θ ℓ u := by
  rw [kdvNuWeight_def]
  split_ifs
  · exact div_nonneg (zpow_nonneg hθ0.le u) (kdvZInf_pos hθ0 hθ1 ℓ).le
  · exact le_rfl

/-- The weights `kdvNuWeight θ ℓ` sum to `1` over `ℤ`. -/
theorem hasSum_kdvNuWeight {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ℓ : ℕ) :
    HasSum (kdvNuWeight θ ℓ) 1 := by
  have hZ : kdvZInf θ ℓ ≠ 0 := (kdvZInf_pos hθ0 hθ1 ℓ).ne'
  have hsub : HasSum (fun u : Set.Ici (-(ℓ : ℤ)) ↦ kdvNuWeight θ ℓ (u : ℤ)) 1 := by
    have hs := (hasSum_kdvZInf hθ0 hθ1 ℓ).div_const (kdvZInf θ ℓ)
    rw [div_self hZ] at hs
    refine hs.congr_fun fun u ↦ ?_
    have hu : -(ℓ : ℤ) ≤ (u : ℤ) := u.2
    simp [kdvNuWeight_def, hu]
  rw [← (Function.Injective.hasSum_iff Subtype.coe_injective ?_)]
  · exact hsub
  · intro u hu
    simp only [Set.mem_range, Subtype.exists, Set.mem_Ici, exists_prop, exists_eq_right] at hu
    simp [kdvNuWeight_def, hu]

/-- Truncated geometric probability measure `μ_{θ, ℓ}` on `ℤ` supported on `{-ℓ, ..., ℓ}`. -/
noncomputable def kdvMu (θ : ℝ) (ℓ : ℕ) : Measure ℤ :=
  Measure.sum fun x : ℤ ↦ ENNReal.ofReal (kdvMuWeight θ ℓ x) • Measure.dirac x

/-- Definitional expansion of `kdvMu`. -/
theorem kdvMu_def (θ : ℝ) (ℓ : ℕ) :
    kdvMu θ ℓ = Measure.sum fun x : ℤ ↦ ENNReal.ofReal (kdvMuWeight θ ℓ x) • Measure.dirac x :=
  rfl

/-- Semi-infinite geometric probability measure `ν_{θ, ℓ}` on `ℤ` supported on
`{-ℓ, -ℓ + 1, ...}`. -/
noncomputable def kdvNu (θ : ℝ) (ℓ : ℕ) : Measure ℤ :=
  Measure.sum fun u : ℤ ↦ ENNReal.ofReal (kdvNuWeight θ ℓ u) • Measure.dirac u

/-- Definitional expansion of `kdvNu`. -/
theorem kdvNu_def (θ : ℝ) (ℓ : ℕ) :
    kdvNu θ ℓ = Measure.sum fun u : ℤ ↦ ENNReal.ofReal (kdvNuWeight θ ℓ u) • Measure.dirac u :=
  rfl

/-- Singleton mass of `kdvMu θ ℓ` at `x : ℤ`. -/
@[simp]
theorem kdvMu_singleton (θ : ℝ) (ℓ : ℕ) (x : ℤ) :
    kdvMu θ ℓ {x} = ENNReal.ofReal (kdvMuWeight θ ℓ x) := by
  rw [kdvMu_def, Measure.sum_apply _ (measurableSet_singleton x)]
  refine (tsum_eq_single x fun y hy ↦ ?_).trans ?_
  · simp [hy.symm]
  · simp

/-- Singleton mass of `kdvNu θ ℓ` at `u : ℤ`. -/
@[simp]
theorem kdvNu_singleton (θ : ℝ) (ℓ : ℕ) (u : ℤ) :
    kdvNu θ ℓ {u} = ENNReal.ofReal (kdvNuWeight θ ℓ u) := by
  rw [kdvNu_def, Measure.sum_apply _ (measurableSet_singleton u)]
  refine (tsum_eq_single u fun y hy ↦ ?_).trans ?_
  · simp [hy.symm]
  · simp

/-- For `0 < θ`, `kdvMu θ ℓ` is a probability measure on `ℤ`. -/
theorem isProbabilityMeasure_kdvMu {θ : ℝ} (hθ0 : 0 < θ) (ℓ : ℕ) :
    IsProbabilityMeasure (kdvMu θ ℓ) :=
  (hasSum_kdvMuWeight hθ0 ℓ).isProbabilityMeasure_sum_dirac (kdvMuWeight_nonneg hθ0 ℓ)

/-- For `0 < θ < 1`, `kdvNu θ ℓ` is a probability measure on `ℤ`. -/
theorem isProbabilityMeasure_kdvNu {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ℓ : ℕ) :
    IsProbabilityMeasure (kdvNu θ ℓ) :=
  (hasSum_kdvNuWeight hθ0 hθ1 ℓ).isProbabilityMeasure_sum_dirac (kdvNuWeight_nonneg hθ0 hθ1 ℓ)

private theorem kdv_support_invariance (ℓ : ℕ) (p : ℤ × ℤ) :
    (-(ℓ : ℤ) ≤ kdvF p ∧ kdvF p ≤ ℓ ∧ -(ℓ : ℤ) ≤ kdvG₁ p) ↔
      (-(ℓ : ℤ) ≤ p.1 ∧ p.1 ≤ ℓ ∧ -(ℓ : ℤ) ≤ p.2) := by
  have hhalf : ∀ q : ℤ × ℤ, -(ℓ : ℤ) ≤ q.1 ∧ q.1 ≤ ℓ ∧ -(ℓ : ℤ) ≤ q.2 →
      -(ℓ : ℤ) ≤ kdvF q ∧ kdvF q ≤ ℓ ∧ -(ℓ : ℤ) ≤ kdvG₁ q := by
    rintro ⟨x, u⟩ ⟨hx1, hx2, hu⟩
    rw [kdvF_eq_min, kdvG₁_apply]
    omega
  refine ⟨fun h ↦ ?_, hhalf p⟩
  have h1 : kdvF (kdvF p, kdvG₁ p) = p.1 := congrArg Prod.fst (involutive_kdvG₁ p)
  have h2 : kdvG₁ (kdvF p, kdvG₁ p) = p.2 := congrArg Prod.snd (involutive_kdvG₁ p)
  have h' := hhalf (kdvF p, kdvG₁ p) h
  rwa [h1, h2] at h'

/-- The canonical ultra-discrete KdV involution `(kdvF, kdvG₁)` preserves the product measure
`(kdvMu θ ℓ).prod (kdvNu θ ℓ)`. -/
theorem kdv_map_g1_eq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ℓ : ℕ) :
    ((kdvMu θ ℓ).prod (kdvNu θ ℓ)).map (fun p ↦ (kdvF p, kdvG₁ p)) =
      (kdvMu θ ℓ).prod (kdvNu θ ℓ) := by
  have hmu := isProbabilityMeasure_kdvMu hθ0 ℓ
  have hnu := isProbabilityMeasure_kdvNu hθ0 hθ1 ℓ
  let H₁ : ℤ × ℤ → ℤ × ℤ := fun p ↦ (kdvF p, kdvG₁ p)
  have hpre : ∀ q : ℤ × ℤ, H₁ ⁻¹' {q} = {H₁ q} := by
    intro q
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h ▸ (involutive_kdvG₁ p).symm, fun h ↦ h ▸ involutive_kdvG₁ q⟩
  refine Measure.ext_of_singleton fun q ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton q), hpre q,
    ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.prod_prod, kdvMu_singleton, kdvNu_singleton, kdvMu_singleton, kdvNu_singleton,
    ← ENNReal.ofReal_mul (kdvMuWeight_nonneg hθ0 ℓ _),
    ← ENNReal.ofReal_mul (kdvMuWeight_nonneg hθ0 ℓ _)]
  congr 1
  simp only [kdvMuWeight_def, kdvNuWeight_def, Set.mem_Icc]
  by_cases hq : -(ℓ : ℤ) ≤ q.1 ∧ q.1 ≤ ℓ ∧ -(ℓ : ℤ) ≤ q.2
  · have hHq : -(ℓ : ℤ) ≤ kdvF q ∧ kdvF q ≤ ℓ ∧ -(ℓ : ℤ) ≤ kdvG₁ q :=
      (kdv_support_invariance ℓ q).2 hq
    simp only [hq.1, hq.2.1, hq.2.2, hHq.1, hHq.2.1, hHq.2.2, and_self, ↓reduceIte]
    have hsum : kdvF q + kdvG₁ q = q.1 + q.2 := by
      rcases q with ⟨x, u⟩
      rw [kdvF_apply, kdvG₁_apply]
      ring
    rw [div_mul_div_comm, div_mul_div_comm, ← zpow_add₀ hθ0.ne', ← zpow_add₀ hθ0.ne', hsum]
  · have hHq : ¬ (-(ℓ : ℤ) ≤ kdvF q ∧ kdvF q ≤ ℓ ∧ -(ℓ : ℤ) ≤ kdvG₁ q) := by
      rwa [kdv_support_invariance ℓ q]
    by_cases hx : -(ℓ : ℤ) ≤ kdvF q ∧ kdvF q ≤ ℓ <;>
      by_cases hy : -(ℓ : ℤ) ≤ q.1 ∧ q.1 ≤ ℓ
    · have hu1 : ¬ (-(ℓ : ℤ) ≤ kdvG₁ q) := fun h ↦ hHq ⟨hx.1, hx.2, h⟩
      have hu2 : ¬ (-(ℓ : ℤ) ≤ q.2) := fun h ↦ hq ⟨hy.1, hy.2, h⟩
      simp [hx, hy, hu1, hu2]
    · have hu1 : ¬ (-(ℓ : ℤ) ≤ kdvG₁ q) := fun h ↦ hHq ⟨hx.1, hx.2, h⟩
      simp [hx, hy, hu1]
    · have hu2 : ¬ (-(ℓ : ℤ) ≤ q.2) := fun h ↦ hq ⟨hy.1, hy.2, h⟩
      simp [hx, hy, hu2]
    · simp [hx, hy]

/-- The random-function kernel generated by `kdvF` and `kdvNu θ ℓ` is `kdvMu θ ℓ`-reversible. -/
theorem isReversible_kdvF {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ℓ : ℕ) :
    (randFunKernel kdvF Measurable.of_discrete (kdvNu θ ℓ)).IsReversible (kdvMu θ ℓ) := by
  have hnu := isProbabilityMeasure_kdvNu hθ0 hθ1 ℓ
  exact isReversible_randFunKernel_of_involutive_measurePreserving Measurable.of_discrete
    Measurable.of_discrete involutive_kdvG₁ (kdv_map_g1_eq hθ0 hθ1 ℓ)

/-- The non-canonical ultra-discrete KdV involution `(kdvF, kdvG₂)` does not preserve
`(kdvMu θ ℓ).prod (kdvNu θ ℓ)` (for every `ℓ : ℕ`, in particular `0 < ℓ` and positive even `ℓ`),
as witnessed by comparing the point mass at `(0, 1)` with its preimage `(0, 2)`. -/
theorem kdv_map_g2_ne {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ℓ : ℕ) :
    ((kdvMu θ ℓ).prod (kdvNu θ ℓ)).map (fun p ↦ (kdvF p, kdvG₂ p)) ≠
      (kdvMu θ ℓ).prod (kdvNu θ ℓ) := by
  intro heq
  let H₂ : ℤ × ℤ → ℤ × ℤ := fun p ↦ (kdvF p, kdvG₂ p)
  have h01_img : H₂ (0, 1) = (0, 2) := by
    simp [H₂, kdvF_apply, kdvG₂_apply]
  have h02_img : H₂ (0, 2) = (0, 1) := by
    simp [H₂, kdvF_apply, kdvG₂_apply]
  have hpre : H₂ ⁻¹' {(0, 1)} = {(0, 2)} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      have h' : H₂ (H₂ p) = H₂ (0, 1) := congrArg H₂ h
      have hinv : H₂ (H₂ p) = p := involutive_kdvG₂ p
      rw [hinv, h01_img] at h'
      exact h'
    · rintro rfl
      exact h02_img
  have hval := congrArg (fun m : Measure (ℤ × ℤ) ↦ m {(0, 1)}) heq
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), hpre,
    ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.prod_prod, kdvMu_singleton, kdvNu_singleton, kdvNu_singleton] at hval
  have hneg : -(ℓ : ℤ) ≤ 0 := Int.neg_nonpos_of_nonneg (Nat.cast_nonneg ℓ)
  have hpos : (0 : ℤ) ≤ ℓ := Nat.cast_nonneg ℓ
  have h1 : -(ℓ : ℤ) ≤ 1 := by omega
  have h2 : -(ℓ : ℤ) ≤ 2 := by omega
  have hmu0 : 0 < kdvMuWeight θ ℓ 0 := by
    simp only [kdvMuWeight_def, Set.mem_Icc, hneg, hpos, and_self, ↓reduceIte]
    exact div_pos (zpow_pos hθ0 0) (kdvZFin_pos hθ0 ℓ)
  have hnu1 : kdvNuWeight θ ℓ 1 = θ / kdvZInf θ ℓ := by
    simp [kdvNuWeight_def, h1]
  have hnu2 : kdvNuWeight θ ℓ 2 = θ ^ 2 / kdvZInf θ ℓ := by
    simp [kdvNuWeight_def, h2]
  have hZ : 0 < kdvZInf θ ℓ := kdvZInf_pos hθ0 hθ1 ℓ
  have hlt : kdvNuWeight θ ℓ 2 < kdvNuWeight θ ℓ 1 := by
    rw [hnu1, hnu2]
    refine div_lt_div_of_pos_right ?_ hZ
    nlinarith
  have hlt_prod : kdvMuWeight θ ℓ 0 * kdvNuWeight θ ℓ 2 <
      kdvMuWeight θ ℓ 0 * kdvNuWeight θ ℓ 1 :=
    mul_lt_mul_of_pos_left hlt hmu0
  have hnonneg2 : 0 ≤ kdvMuWeight θ ℓ 0 * kdvNuWeight θ ℓ 2 :=
    mul_nonneg hmu0.le (kdvNuWeight_nonneg hθ0 hθ1 ℓ 2)
  have hnonneg1 : 0 ≤ kdvMuWeight θ ℓ 0 * kdvNuWeight θ ℓ 1 :=
    mul_nonneg hmu0.le (kdvNuWeight_nonneg hθ0 hθ1 ℓ 1)
  have hne_real : kdvMuWeight θ ℓ 0 * kdvNuWeight θ ℓ 2 ≠
      kdvMuWeight θ ℓ 0 * kdvNuWeight θ ℓ 1 := hlt_prod.ne
  rw [← ENNReal.ofReal_mul hmu0.le, ← ENNReal.ofReal_mul hmu0.le] at hval
  exact hne_real ((ENNReal.ofReal_eq_ofReal_iff hnonneg2 hnonneg1).1 hval)

end KdVMeasures

end Papers.arxiv_2408_08646
