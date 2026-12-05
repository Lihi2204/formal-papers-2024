module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram Bogart, Santiago Morales,
   "Improved Upper Bounds on Key Invariants of Erdős-Rényi Numerical Semigroups",
   arXiv:2411.13767, https://arxiv.org/abs/2411.13767. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13767.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-Cutoff Integrability, Tail Estimates, and Infinite-Cutoff Expectation Limits

Complete proofs under standard Lean axioms of finite-support cylinder independence, bounded-`M`
discrete integrability and deterministic invariant bounds, consecutive-pair exponential tail
estimates, integrability under the unconstrained model `S(p)` (`unconstrainedErSemigroupMeasure p`),
and the infinite-cutoff expectation limit identities `lim_{M → ∞} E[·(S(M, p))] = E[·(S(p))]` from
Section 1 of Bogart and Morales, *Improved Upper Bounds on Key Invariants of Erdős-Rényi Numerical
Semigroups* (`arXiv:2411.13767`). Constant-probability rational bounds live in
`DeLoeraConstantProb`, and threshold regimes for `S(M, p(M))` live in `DeLoeraThresholds`.

## Main declarations

- `measurableSet_of_inter_finset_iff`, `unconstrainedEr_real_inter_of_disjoint`,
  `unconstrainedEr_real_biInter_of_disjoint`,
  `erGenerator_real_eq_unconstrained_of_support_subset`: measurability, finite-support independence,
  and cutoff-projection probability identities for generator events.
- `integrable_of_erGeneratorMeasure`, `integral_erGeneratorMeasure_eq_sum`,
  `integrable_of_erSemigroupMeasure`, `integral_erSemigroupMeasure_eq`,
  `embeddingDimension_closure_le_of_subset_Icc`, `sSup_aperySet_closure_le_mul_of_subset_Icc`,
  `frobeniusNat_closure_le_sq_of_subset_Icc`, `numericalGenus_closure_le_sq_of_subset_Icc`:
  discrete integrability and deterministic invariant bounds on `S(M, p)`.
- `ae_isNumericalSemigroup_unconstrainedErGeneratorMeasure`,
  `unconstrainedErSemigroupMeasure_real_isNumericalSemigroup`,
  `closure_eq_closure_inter_Icc_of_frobeniusNat`: almost-sure numerical-semigroup generation under
  `S(p)` and deterministic finite-window stabilization.
- `integrable_frobeniusNat_unconstrained`, `integrable_numericalGenus_unconstrained`,
  `integrable_embeddingDimension_unconstrained`, `tendsto_integral_frobeniusNat_erSemigroup`,
  `tendsto_integral_numericalGenus_erSemigroup`, `tendsto_integral_embeddingDimension_erSemigroup`:
  integrability on `S(p)` and `M → ∞` expectation limit identities `lim_{M → ∞} E[·(S(M, p))] =
  E[·(S(p))]` (along with `p(M) → c` convergence in `tendsto_integral_*_erSemigroup_of_tendsto`).

## Source correspondence

Source paper: `paper.tex` (`arXiv:2411.13767`).
- Section 1 (`lines 135–145`, `180–186`): bounded model `S(M, p)`, unconstrained model `S(p)`, and
  `M → ∞` expectation limit identities (`tendsto_integral_*_erSemigroup`), supporting constant-`p`
  rational bounds in `DeLoeraConstantProb` (`lines 163–170`) and threshold behavior in
  `DeLoeraThresholds` (`lines 148–156`).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2411_13767

/-! ### 1. Finite-Support Cylinder Independence, Discrete Integrability, and Bounded-`M` Bounds -/

private def cylAtom (U D : Finset ℕ) : Set (Set ℕ) :=
  {A : Set ℕ | (∀ i ∈ D, i ∈ A) ∧ (∀ j ∈ U \ D, j ∉ A)}

private lemma mem_cylAtom_iff_inter_eq {U D : Finset ℕ} (hDU : D ⊆ U) (A : Set ℕ) :
    A ∈ cylAtom U D ↔ A ∩ (U : Set ℕ) = (D : Set ℕ) := by
  simp only [cylAtom, Set.mem_ofPred_eq, Finset.mem_sdiff]
  refine ⟨fun ⟨hD, hU⟩ ↦ Set.ext fun x ↦ ⟨fun ⟨hxA, hxU⟩ ↦
      by_contra fun hxD ↦ hU x ⟨hxU, hxD⟩ hxA, fun hxD ↦ ⟨hD x hxD, hDU hxD⟩⟩,
    fun hEq ↦ ⟨fun i hi ↦ ?_, fun j ⟨hjU, hjD⟩ hjA ↦ ?_⟩⟩
  · have hi' : i ∈ (D : Set ℕ) := hi; rw [← hEq] at hi'; exact hi'.1
  · have hj' : j ∈ A ∩ (U : Set ℕ) := ⟨hjA, hjU⟩; rw [hEq] at hj'; exact hjD hj'

private lemma measurableSet_cylAtom (U D : Finset ℕ) : MeasurableSet (cylAtom U D) :=
  measurableSet_setOfPred.mpr <|
    (Measurable.forall fun i ↦ measurable_const.imp (measurable_set_mem i)).and
      (Measurable.forall fun j ↦ measurable_const.imp (measurable_set_notMem j))

private lemma disjoint_cylAtom {U D₁ D₂ : Finset ℕ} (h1 : D₁ ⊆ U) (h2 : D₂ ⊆ U) (hne : D₁ ≠ D₂) :
    Disjoint (cylAtom U D₁) (cylAtom U D₂) :=
  Set.disjoint_left.mpr fun A hA1 hA2 ↦ hne <| Finset.coe_injective <|
    ((mem_cylAtom_iff_inter_eq h1 A).mp hA1).symm.trans ((mem_cylAtom_iff_inter_eq h2 A).mp hA2)

private lemma eq_biUnion_cylAtom {U : Finset ℕ} {E : Set (Set ℕ)} [DecidablePred (· ∈ E)]
    (hE : ∀ A : Set ℕ, A ∈ E ↔ A ∩ (U : Set ℕ) ∈ E) :
    E = ⋃ D ∈ U.powerset.filter (fun D : Finset ℕ ↦ (D : Set ℕ) ∈ E), cylAtom U D := by
  classical
  ext A; simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun hAE ↦ ?_, fun ⟨D, ⟨hDU, hDE⟩, hAcyl⟩ ↦
    (hE A).mpr (((mem_cylAtom_iff_inter_eq hDU A).mp hAcyl).symm ▸ hDE)⟩
  let D : Finset ℕ := U.filter (· ∈ A)
  have hcoe : (D : Set ℕ) = A ∩ (U : Set ℕ) := by ext x; simp [D, and_comm]
  exact ⟨D, ⟨Finset.filter_subset _ _, hcoe ▸ (hE A).mp hAE⟩,
    (mem_cylAtom_iff_inter_eq (Finset.filter_subset _ _) A).mpr hcoe.symm⟩

/-- Any generator event `E : Set (Set ℕ)` determined by intersection with a finite set `U` is
measurable. -/
theorem measurableSet_of_inter_finset_iff {U : Finset ℕ} {E : Set (Set ℕ)}
    (hE : ∀ A : Set ℕ, A ∈ E ↔ A ∩ (U : Set ℕ) ∈ E) : MeasurableSet E := by
  classical
  exact eq_biUnion_cylAtom hE ▸ Finset.measurableSet_biUnion _ fun D _ ↦ measurableSet_cylAtom U D

private lemma unconstrainedEr_real_cylAtom {U D : Finset ℕ} (hU : ∀ x ∈ U, 1 ≤ x) (hDU : D ⊆ U)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (unconstrainedErGeneratorMeasure p).real (cylAtom U D) =
      p ^ D.card * (1 - p) ^ (U \ D).card :=
  unconstrainedErGeneratorMeasure_real_cylinder (fun i hi ↦ hU i (hDU hi))
    (fun j hj ↦ hU j (Finset.sdiff_subset hj)) disjoint_sdiff_self_right hp

private lemma cylAtom_inter_cylAtom {U₁ U₂ D₁ D₂ : Finset ℕ}
    (h1 : D₁ ⊆ U₁) (h2 : D₂ ⊆ U₂) (hdisj : Disjoint U₁ U₂) :
    cylAtom U₁ D₁ ∩ cylAtom U₂ D₂ = cylAtom (U₁ ∪ U₂) (D₁ ∪ D₂) := by
  have hd := Finset.disjoint_left.mp hdisj
  ext A
  rw [Set.mem_inter_iff, mem_cylAtom_iff_inter_eq h1, mem_cylAtom_iff_inter_eq h2,
    mem_cylAtom_iff_inter_eq (Finset.union_subset_union h1 h2), Finset.coe_union, Finset.coe_union,
    Set.inter_union_distrib_left]
  refine ⟨fun ⟨hA1, hA2⟩ ↦ by rw [hA1, hA2], fun hU ↦ ⟨?_, ?_⟩⟩
  · ext x; have hx := Set.ext_iff.mp hU x
    simp only [Set.mem_union, Set.mem_inter_iff, Finset.mem_coe] at hx ⊢
    exact ⟨fun ⟨hxA, hx1⟩ ↦ (hx.mp (Or.inl ⟨hxA, hx1⟩)).resolve_right fun hxD2 ↦ hd hx1 (h2 hxD2),
      fun hxD1 ↦ ⟨(hx.mpr (Or.inl hxD1)).elim And.left And.left, h1 hxD1⟩⟩
  · ext x; have hx := Set.ext_iff.mp hU x
    simp only [Set.mem_union, Set.mem_inter_iff, Finset.mem_coe] at hx ⊢
    exact ⟨fun ⟨hxA, hx2⟩ ↦ (hx.mp (Or.inr ⟨hxA, hx2⟩)).resolve_left fun hxD1 ↦ hd (h1 hxD1) hx2,
      fun hxD2 ↦ ⟨(hx.mpr (Or.inr hxD2)).elim And.left And.left, h2 hxD2⟩⟩

/-- Finite-support independence under `unconstrainedErGeneratorMeasure p` (`p ∈ [0, 1]`): two events
determined by disjoint positive-integer finite supports `U₁` and `U₂` have multiplicative
probability. -/
theorem unconstrainedEr_real_inter_of_disjoint {U₁ U₂ : Finset ℕ}
    (hU₁ : ∀ x ∈ U₁, 1 ≤ x) (hU₂ : ∀ x ∈ U₂, 1 ≤ x) (hdisj : Disjoint U₁ U₂)
    {E₁ E₂ : Set (Set ℕ)}
    (hE₁ : ∀ A : Set ℕ, A ∈ E₁ ↔ A ∩ (U₁ : Set ℕ) ∈ E₁)
    (hE₂ : ∀ A : Set ℕ, A ∈ E₂ ↔ A ∩ (U₂ : Set ℕ) ∈ E₂)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (unconstrainedErGeneratorMeasure p).real (E₁ ∩ E₂) =
      (unconstrainedErGeneratorMeasure p).real E₁ *
        (unconstrainedErGeneratorMeasure p).real E₂ := by
  classical
  have hd := Finset.disjoint_left.mp hdisj
  let S₁ := U₁.powerset.filter (fun D : Finset ℕ ↦ (D : Set ℕ) ∈ E₁)
  let S₂ := U₂.powerset.filter (fun D : Finset ℕ ↦ (D : Set ℕ) ∈ E₂)
  have hsub₁ {D} (hD : D ∈ S₁) : D ⊆ U₁ := Finset.mem_powerset.mp (Finset.mem_of_mem_filter D hD)
  have hsub₂ {D} (hD : D ∈ S₂) : D ⊆ U₂ := Finset.mem_powerset.mp (Finset.mem_of_mem_filter D hD)
  have h1_eq : E₁ = ⋃ D ∈ S₁, cylAtom U₁ D := eq_biUnion_cylAtom hE₁
  have h2_eq : E₂ = ⋃ D ∈ S₂, cylAtom U₂ D := eq_biUnion_cylAtom hE₂
  have h12_eq : E₁ ∩ E₂ = ⋃ q ∈ S₁ ×ˢ S₂, cylAtom (U₁ ∪ U₂) (q.1 ∪ q.2) := by
    ext A; rw [Set.mem_inter_iff, h1_eq, h2_eq]
    simp only [Set.mem_iUnion, Finset.mem_product, Prod.exists]
    exact ⟨fun ⟨⟨D₁, hD₁, hA1⟩, ⟨D₂, hD₂, hA2⟩⟩ ↦ ⟨D₁, D₂, ⟨hD₁, hD₂⟩,
        cylAtom_inter_cylAtom (hsub₁ hD₁) (hsub₂ hD₂) hdisj ▸ Set.mem_inter hA1 hA2⟩,
      fun ⟨D₁, D₂, ⟨hD₁, hD₂⟩, hA12⟩ ↦ by
        rw [← cylAtom_inter_cylAtom (hsub₁ hD₁) (hsub₂ hD₂) hdisj] at hA12
        exact ⟨⟨D₁, hD₁, hA12.1⟩, ⟨D₂, hD₂, hA12.2⟩⟩⟩
  have hpair₁ : (S₁ : Set (Finset ℕ)).PairwiseDisjoint (cylAtom U₁) :=
    fun _ h1 _ h2 hne ↦ disjoint_cylAtom (hsub₁ h1) (hsub₁ h2) hne
  have hpair₂ : (S₂ : Set (Finset ℕ)).PairwiseDisjoint (cylAtom U₂) :=
    fun _ h1 _ h2 hne ↦ disjoint_cylAtom (hsub₂ h1) (hsub₂ h2) hne
  have hpair₁₂ : ((S₁ ×ˢ S₂ : Finset _) : Set _).PairwiseDisjoint
      (fun q : Finset ℕ × Finset ℕ ↦ cylAtom (U₁ ∪ U₂) (q.1 ∪ q.2)) := by
    rintro ⟨D₁, E₁'⟩ h1 ⟨D₂, E₂'⟩ h2 hne
    obtain ⟨hD₁, hE₁'⟩ := Finset.mem_product.mp h1
    obtain ⟨hD₂, hE₂'⟩ := Finset.mem_product.mp h2
    refine disjoint_cylAtom (Finset.union_subset_union (hsub₁ hD₁) (hsub₂ hE₁'))
      (Finset.union_subset_union (hsub₁ hD₂) (hsub₂ hE₂')) fun hEq ↦ hne (Prod.ext ?_ ?_)
    · ext x; have hx := Finset.ext_iff.mp hEq x; simp only [Finset.mem_union] at hx
      exact ⟨fun h ↦ (hx.mp (Or.inl h)).resolve_right fun h' ↦ hd (hsub₁ hD₁ h) (hsub₂ hE₂' h'),
        fun h ↦ (hx.mpr (Or.inl h)).resolve_right fun h' ↦ hd (hsub₁ hD₂ h) (hsub₂ hE₁' h')⟩
    · ext x; have hx := Finset.ext_iff.mp hEq x; simp only [Finset.mem_union] at hx
      exact ⟨fun h ↦ (hx.mp (Or.inr h)).resolve_left fun h' ↦ hd (hsub₁ hD₂ h') (hsub₂ hE₁' h),
        fun h ↦ (hx.mpr (Or.inr h)).resolve_left fun h' ↦ hd (hsub₁ hD₁ h') (hsub₂ hE₂' h)⟩
  rw [h12_eq, measureReal_biUnion_finset hpair₁₂ (fun _ _ ↦ measurableSet_cylAtom _ _),
    h1_eq, measureReal_biUnion_finset hpair₁ (fun _ _ ↦ measurableSet_cylAtom _ _),
    h2_eq, measureReal_biUnion_finset hpair₂ (fun _ _ ↦ measurableSet_cylAtom _ _),
    Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun D₁ hD₁ ↦ Finset.sum_congr rfl fun D₂ hD₂ ↦ ?_
  have hU12 : ∀ x ∈ U₁ ∪ U₂, 1 ≤ x := fun x hx ↦ (Finset.mem_union.mp hx).elim (hU₁ x) (hU₂ x)
  have hsdiff : (U₁ ∪ U₂) \ (D₁ ∪ D₂) = (U₁ \ D₁) ∪ (U₂ \ D₂) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hxU, hxD⟩ ↦ hxU.elim (fun h1x ↦ Or.inl ⟨h1x, fun h ↦ hxD (Or.inl h)⟩)
        (fun h2x ↦ Or.inr ⟨h2x, fun h ↦ hxD (Or.inr h)⟩),
      fun h ↦ h.elim (fun ⟨h1x, hd1⟩ ↦ ⟨Or.inl h1x, fun hc ↦ hc.elim hd1
          fun hd2 ↦ hd h1x (hsub₂ hD₂ hd2)⟩)
        (fun ⟨h2x, hd2⟩ ↦ ⟨Or.inr h2x, fun hc ↦ hc.elim
          (fun hd1 ↦ hd (hsub₁ hD₁ hd1) h2x) hd2⟩)⟩
  rw [unconstrainedEr_real_cylAtom hU12 (Finset.union_subset_union (hsub₁ hD₁) (hsub₂ hD₂)) hp,
    unconstrainedEr_real_cylAtom hU₁ (hsub₁ hD₁) hp,
    unconstrainedEr_real_cylAtom hU₂ (hsub₂ hD₂) hp,
    Finset.card_union_of_disjoint (Disjoint.mono (hsub₁ hD₁) (hsub₂ hD₂) hdisj), hsdiff,
    Finset.card_union_of_disjoint (Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj),
    pow_add, pow_add]
  ring

/-- Finite-family independence under `unconstrainedErGeneratorMeasure p` (`p ∈ [0, 1]`): the
intersection of finitely many events supported on pairwise disjoint positive-integer finite sets has
probability equal to the product of their probabilities. -/
theorem unconstrainedEr_real_biInter_of_disjoint {ι : Type*} (s : Finset ι)
    (U : ι → Finset ℕ) (E : ι → Set (Set ℕ))
    (hU : ∀ i ∈ s, ∀ x ∈ U i, 1 ≤ x) (hdisj : (s : Set ι).PairwiseDisjoint U)
    (hE : ∀ i ∈ s, ∀ A : Set ℕ, A ∈ E i ↔ A ∩ (U i : Set ℕ) ∈ E i)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (unconstrainedErGeneratorMeasure p).real (⋂ i ∈ s, E i) =
      ∏ i ∈ s, (unconstrainedErGeneratorMeasure p).real (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha]
    have hU_s : ∀ i ∈ s, ∀ x ∈ U i, 1 ≤ x := fun i hi ↦ hU i (Finset.mem_insert_of_mem hi)
    have hE_s : ∀ i ∈ s, ∀ A : Set ℕ, A ∈ E i ↔ A ∩ (U i : Set ℕ) ∈ E i :=
      fun i hi ↦ hE i (Finset.mem_insert_of_mem hi)
    let V : Finset ℕ := s.biUnion U
    have hV : ∀ x ∈ V, 1 ≤ x := fun x hx ↦
      let ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx; hU_s i hi x hxi
    have hdisj_aV : Disjoint (U a) V := (Finset.disjoint_biUnion_right (U a) s U).2 fun i hi ↦
      hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun hEq ↦ ha (hEq ▸ hi))
    have hEs_supp : ∀ A : Set ℕ, (A ∈ ⋂ i ∈ s, E i) ↔ (A ∩ (V : Set ℕ) ∈ ⋂ i ∈ s, E i) := by
      intro A; simp only [Set.mem_iInter]
      refine forall₂_congr fun i hi ↦ ?_
      have hinter : A ∩ (V : Set ℕ) ∩ (U i : Set ℕ) = A ∩ (U i : Set ℕ) := by
        rw [Set.inter_assoc, Set.inter_eq_right.mpr fun x hx ↦ Finset.mem_biUnion.mpr ⟨i, hi, hx⟩]
      rw [hE_s i hi A, hE_s i hi (A ∩ (V : Set ℕ)), hinter]
    rw [unconstrainedEr_real_inter_of_disjoint (hU a (Finset.mem_insert_self a s)) hV hdisj_aV
      (hE a (Finset.mem_insert_self a s)) hEs_supp hp,
      ih hU_s (hdisj.subset (Finset.subset_insert a s)) hE_s]

/-- Any event `E : Set (Set ℕ)` determined by a finite set `U ⊆ {1, …, M}` has identical real
probability under `erGeneratorMeasure M p` and `unconstrainedErGeneratorMeasure p`. -/
theorem erGenerator_real_eq_unconstrained_of_support_subset {M : ℕ} {U : Finset ℕ}
    (hUM : (U : Set ℕ) ⊆ Set.Icc 1 M) {E : Set (Set ℕ)}
    (hE : ∀ A : Set ℕ, A ∈ E ↔ A ∩ (U : Set ℕ) ∈ E) (p : ℝ) :
    (erGeneratorMeasure M p).real E = (unconstrainedErGeneratorMeasure p).real E := by
  rw [← map_inter_Icc_unconstrainedErGeneratorMeasure M p,
    map_measureReal_apply (by fun_prop) (measurableSet_of_inter_finset_iff hE)]
  congr 1; ext A; simp only [Set.mem_preimage]
  have hinter : A ∩ Set.Icc 1 M ∩ (U : Set ℕ) = A ∩ (U : Set ℕ) := by
    rw [Set.inter_assoc, Set.inter_eq_right.mpr hUM]
  rw [hE (A ∩ Set.Icc 1 M), hinter, ← hE A]

private lemma map_inter_Icc_erGeneratorMeasure {N M : ℕ} (hNM : N ≤ M) (p : ℝ) :
    (erGeneratorMeasure M p).map (fun A : Set ℕ ↦ A ∩ Set.Icc 1 N) = erGeneratorMeasure N p := by
  rw [← map_inter_Icc_unconstrainedErGeneratorMeasure M p,
    ← map_inter_Icc_unconstrainedErGeneratorMeasure N p,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext A x; simp only [Function.comp_apply, Set.mem_inter_iff, Set.mem_Icc]
  exact ⟨fun ⟨⟨hxA, h1, _⟩, _, h2⟩ ↦ ⟨hxA, h1, h2⟩,
    fun ⟨hxA, h1, h2⟩ ↦ ⟨⟨hxA, h1, h2.trans hNM⟩, h1, h2⟩⟩

private lemma ae_mem_powerset_erGeneratorMeasure (M : ℕ) (p : ℝ) :
    ∀ᵐ A ∂erGeneratorMeasure M p, ∃ D ∈ (Finset.Icc 1 M).powerset, A = (D : Set ℕ) := by
  rw [erGeneratorMeasure_def]
  filter_upwards [ProbabilityTheory.setBernoulli_ae_subset] with A hA
  classical
  refine ⟨(Finset.Icc 1 M).filter (· ∈ A), Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
  ext x; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun hx ↦ ⟨Set.mem_Icc.mp (hA hx), hx⟩, fun hx ↦ hx.2⟩

private lemma integrable_finsetSum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every real-valued function `g : Set ℕ → ℝ` is integrable under `erGeneratorMeasure M p`. -/
theorem integrable_of_erGeneratorMeasure (M : ℕ) (p : ℝ) (g : Set ℕ → ℝ) :
    Integrable g (erGeneratorMeasure M p) := by
  classical
  let g₀ : Set ℕ → ℝ := fun A ↦ ∑ D ∈ (Finset.Icc 1 M).powerset,
    ({(D : Set ℕ)} : Set (Set ℕ)).indicator (fun _ : Set ℕ ↦ g (D : Set ℕ)) A
  have hg₀ : Integrable g₀ (erGeneratorMeasure M p) :=
    integrable_finsetSum_aux (Finset.Icc 1 M).powerset fun D _ ↦
      (integrable_const (g (D : Set ℕ))).indicator (measurableSet_singleton _)
  refine hg₀.congr ?_
  filter_upwards [ae_mem_powerset_erGeneratorMeasure M p] with A ⟨D₀, hD₀, hAEq⟩
  subst hAEq; simp only [g₀]; rw [Finset.sum_eq_single D₀]
  · simp
  · exact fun D _ hne ↦ Set.indicator_of_notMem
      (fun hEq ↦ hne (Finset.coe_injective (Set.mem_singleton_iff.mp hEq).symm)) _
  · exact fun hnot ↦ (hnot hD₀).elim

/-- Explicit finite-sum evaluation of `∫ A, g A ∂erGeneratorMeasure M p`. -/
theorem integral_erGeneratorMeasure_eq_sum (M : ℕ) (p : ℝ) (g : Set ℕ → ℝ) :
    ∫ A, g A ∂erGeneratorMeasure M p =
      ∑ D ∈ (Finset.Icc 1 M).powerset,
        g (D : Set ℕ) * (erGeneratorMeasure M p).real {(D : Set ℕ)} := by
  classical
  let g₀ : Set ℕ → ℝ := fun A ↦ ∑ D ∈ (Finset.Icc 1 M).powerset,
    ({(D : Set ℕ)} : Set (Set ℕ)).indicator (fun _ : Set ℕ ↦ g (D : Set ℕ)) A
  have hae : g =ᵐ[erGeneratorMeasure M p] g₀ := by
    filter_upwards [ae_mem_powerset_erGeneratorMeasure M p] with A ⟨D₀, hD₀, hAEq⟩
    subst hAEq; symm; simp only [g₀]; rw [Finset.sum_eq_single D₀]
    · simp
    · exact fun D _ hne ↦ Set.indicator_of_notMem
        (fun hEq ↦ hne (Finset.coe_injective (Set.mem_singleton_iff.mp hEq).symm)) _
    · exact fun hnot ↦ (hnot hD₀).elim
  rw [integral_congr_ae hae]; dsimp only [g₀]
  rw [integral_finsetSum (Finset.Icc 1 M).powerset fun D _ ↦
    (integrable_const (g (D : Set ℕ))).indicator (measurableSet_singleton _)]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul, mul_comm]

/-- Every real-valued function `f : AddSubmonoid ℕ → ℝ` is integrable under
`erSemigroupMeasure M p`. -/
theorem integrable_of_erSemigroupMeasure (M : ℕ) (p : ℝ) (f : AddSubmonoid ℕ → ℝ) :
    Integrable f (erSemigroupMeasure M p) := by
  classical
  let F : Finset (AddSubmonoid ℕ) :=
    (Finset.Icc 1 M).powerset.image fun D : Finset ℕ ↦ AddSubmonoid.closure (D : Set ℕ)
  let f₀ : AddSubmonoid ℕ → ℝ := fun S ↦
    ∑ T ∈ F, ({T} : Set (AddSubmonoid ℕ)).indicator (fun _ : AddSubmonoid ℕ ↦ f T) S
  have hf₀ : Integrable f₀ (erSemigroupMeasure M p) :=
    integrable_finsetSum_aux F fun T _ ↦
      (integrable_const (f T)).indicator (measurableSet_singleton T)
  have hF_meas : MeasurableSet (F : Set (AddSubmonoid ℕ)) := F.finite_toSet.countable.measurableSet
  have hae_S : ∀ᵐ S ∂erSemigroupMeasure M p, S ∈ F := by
    rw [erSemigroupMeasure_def]
    exact (ae_map_iff measurable_addSubmonoid_closure.aemeasurable hF_meas).2 <| by
      filter_upwards [ae_mem_powerset_erGeneratorMeasure M p] with A ⟨D, hD, hAEq⟩
      subst hAEq
      exact Finset.mem_coe.mpr
        (Finset.mem_image_of_mem (fun D : Finset ℕ ↦ AddSubmonoid.closure (D : Set ℕ)) hD)
  refine hf₀.congr ?_
  filter_upwards [hae_S] with S hS; simp only [f₀]
  rw [Finset.sum_eq_single S]
  · simp
  · exact fun T _ hne ↦ Set.indicator_of_notMem (fun h ↦ hne (Set.mem_singleton_iff.mp h).symm) _
  · exact fun hnot ↦ (hnot hS).elim

/-- Pushforward expectation identity `∫ S, f S ∂erSemigroupMeasure M p =
∫ A, f (AddSubmonoid.closure A) ∂erGeneratorMeasure M p` valid for every `f : AddSubmonoid ℕ → ℝ`.
-/
theorem integral_erSemigroupMeasure_eq (M : ℕ) (p : ℝ) (f : AddSubmonoid ℕ → ℝ) :
    ∫ S, f S ∂erSemigroupMeasure M p =
      ∫ A, f (AddSubmonoid.closure A) ∂erGeneratorMeasure M p := by
  classical
  let F : Finset (AddSubmonoid ℕ) :=
    (Finset.Icc 1 M).powerset.image fun D : Finset ℕ ↦ AddSubmonoid.closure (D : Set ℕ)
  let f₀ : AddSubmonoid ℕ → ℝ := fun S ↦
    ∑ T ∈ F, ({T} : Set (AddSubmonoid ℕ)).indicator (fun _ : AddSubmonoid ℕ ↦ f T) S
  have hf₀_meas : Measurable f₀ :=
    Finset.measurable_sum _ fun T _ ↦ measurable_const.indicator (measurableSet_singleton T)
  have hae_A : (fun A ↦ f (AddSubmonoid.closure A)) =ᵐ[erGeneratorMeasure M p]
      fun A ↦ f₀ (AddSubmonoid.closure A) := by
    filter_upwards [ae_mem_powerset_erGeneratorMeasure M p] with A ⟨D, hD, hAEq⟩
    subst hAEq; symm; simp only [f₀]
    rw [Finset.sum_eq_single (AddSubmonoid.closure (D : Set ℕ))]
    · simp
    · exact fun T _ hne ↦ Set.indicator_of_notMem (fun h ↦ hne (Set.mem_singleton_iff.mp h).symm) _
    · exact fun hnot ↦ (hnot (Finset.mem_image.mpr ⟨D, hD, rfl⟩)).elim
  have hF_meas : MeasurableSet (F : Set (AddSubmonoid ℕ)) := F.finite_toSet.countable.measurableSet
  have hae_F : ∀ᵐ S ∂erSemigroupMeasure M p, S ∈ F := by
    rw [erSemigroupMeasure_def]
    exact (ae_map_iff measurable_addSubmonoid_closure.aemeasurable hF_meas).2 <| by
      filter_upwards [ae_mem_powerset_erGeneratorMeasure M p] with A ⟨D, hD, hAEq⟩
      subst hAEq
      exact Finset.mem_coe.mpr
        (Finset.mem_image_of_mem (fun D : Finset ℕ ↦ AddSubmonoid.closure (D : Set ℕ)) hD)
  have hae_S : f =ᵐ[erSemigroupMeasure M p] f₀ := by
    filter_upwards [hae_F] with S hS; symm; simp only [f₀]; rw [Finset.sum_eq_single S]
    · simp
    · exact fun T _ hne ↦ Set.indicator_of_notMem (fun h ↦ hne (Set.mem_singleton_iff.mp h).symm) _
    · exact fun hnot ↦ (hnot hS).elim
  rw [integral_congr_ae hae_S, erSemigroupMeasure_def,
    integral_map measurable_addSubmonoid_closure.aemeasurable hf₀_meas.aestronglyMeasurable,
    ← integral_congr_ae hae_A]

/-- Every submonoid generated by `A ⊆ Set.Icc 1 M` has embedding dimension at most `M`. -/
theorem embeddingDimension_closure_le_of_subset_Icc {M : ℕ} {A : Set ℕ} (hA : A ⊆ Set.Icc 1 M) :
    (AddSubmonoid.closure A).embeddingDimension ≤ M := by
  have hcard : (Set.Icc 1 M).ncard = M := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
  rw [AddSubmonoid.embeddingDimension_def, ← hcard]
  exact Set.ncard_le_ncard
    ((AddSubmonoid.minimalGenerators_subset_of_closure_eq rfl).trans hA) (Set.finite_Icc 1 M)

/-- Every element of `AddSubmonoid.closure A` can be written as the sum of a list of elements of
`A`. -/
theorem exists_list_sum_eq_of_mem_closure {A : Set ℕ} {s : ℕ}
    (hs : s ∈ AddSubmonoid.closure A) : ∃ L : List ℕ, (∀ x ∈ L, x ∈ A) ∧ L.sum = s :=
  AddSubmonoid.closure_induction (fun g hg ↦ ⟨[g], by simp [hg], by simp⟩) ⟨[], by simp, rfl⟩
    (fun _ _ _ _ ⟨L₁, hL₁, hs₁⟩ ⟨L₂, hL₂, hs₂⟩ ↦
      ⟨L₁ ++ L₂, fun x hx ↦ (List.mem_append.mp hx).elim (hL₁ x) (hL₂ x), by
        rw [List.sum_append, hs₁, hs₂]⟩) hs

private lemma exists_short_list_modEq {A : Set ℕ} {m : ℕ} (hm : 0 < m)
    (L : List ℕ) (hL : ∀ x ∈ L, x ∈ A) :
    ∃ L' : List ℕ, (∀ x ∈ L', x ∈ A) ∧ L'.length < m ∧ L'.sum ≡ L.sum [MOD m] := by
  generalize hn : L.length = n
  induction n using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    by_cases hlt : n < m
    · exact ⟨L, hL, hn ▸ hlt, Nat.ModEq.refl _⟩
    · have : NeZero m := ⟨hm.ne'⟩
      let f : Fin (L.length + 1) → Fin m := fun i ↦ ⟨(L.take i.1).sum % m, Nat.mod_lt _ hm⟩
      have hcard : Fintype.card (Fin m) < Fintype.card (Fin (L.length + 1)) := by
        simp only [Fintype.card_fin]; omega
      obtain ⟨i, j, hij_ne, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hstep : ∀ a b : Fin (L.length + 1), a < b → f a = f b →
          ∃ L' : List ℕ, (∀ x ∈ L', x ∈ A) ∧ L'.length < m ∧ L'.sum ≡ L.sum [MOD m] := by
        intro a b hab hfab
        let L₁ : List ℕ := L.take a.1 ++ L.drop b.1
        have hL₁_mem : ∀ x ∈ L₁, x ∈ A := fun x hx ↦ (List.mem_append.mp hx).elim
          (fun h ↦ hL x (List.mem_of_mem_take h)) (fun h ↦ hL x (List.mem_of_mem_drop h))
        have hL₁_len : L₁.length < n := by
          simp only [L₁, List.length_append, List.length_take_of_le (Nat.le_of_lt_succ a.2),
            List.length_drop]
          have : a.1 < b.1 := hab; have := Nat.le_of_lt_succ b.2; omega
        have hmod : (L.take a.1).sum ≡ (L.take b.1).sum [MOD m] := by
          simpa [Nat.ModEq, f] using congrArg Fin.val hfab
        have hsum_mod : L₁.sum ≡ L.sum [MOD m] := by
          rw [show L₁.sum = (L.take a.1).sum + (L.drop b.1).sum from List.sum_append,
            ← List.sum_take_add_sum_drop L b.1]
          exact hmod.add_right _
        obtain ⟨L', hL'A, hL'len, hL'mod⟩ := ih L₁.length hL₁_len L₁ hL₁_mem rfl
        exact ⟨L', hL'A, hL'len, hL'mod.trans hsum_mod⟩
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hstep i j hij hfij
      · exact (hij_ne rfl).elim
      · exact hstep j i hji hfij.symm

/-- The sum of any list of elements of `A` belongs to `AddSubmonoid.closure A`. -/
theorem list_sum_mem_closure {A : Set ℕ} {L : List ℕ} (hL : ∀ x ∈ L, x ∈ A) :
    L.sum ∈ AddSubmonoid.closure A := by
  induction L with
  | nil => exact AddSubmonoid.zero_mem _
  | cons x xs ih =>
    rw [List.sum_cons]
    exact AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure (hL x List.mem_cons_self))
      (ih fun y hy ↦ hL y (List.mem_cons_of_mem x hy))

private lemma list_sum_le_length_mul {M : ℕ} {L : List ℕ} (hL : ∀ x ∈ L, x ≤ M) :
    L.sum ≤ L.length * M := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons, add_mul, one_mul, add_comm (xs.length * M)]
    exact Nat.add_le_add (hL x List.mem_cons_self)
      (ih fun y hy ↦ hL y (List.mem_cons_of_mem x hy))

/-- For any `S = AddSubmonoid.closure A` with `A ⊆ Set.Icc 1 M` and positive `m ∈ S`, every
element of `S.aperySet m` is at most `(m - 1) * M`. -/
theorem sSup_aperySet_closure_le_mul_of_subset_Icc {M m : ℕ} {A : Set ℕ}
    (hA : A ⊆ Set.Icc 1 M) (hm : m ∈ AddSubmonoid.closure A) (hm_pos : 0 < m) :
    sSup ((AddSubmonoid.closure A).aperySet m) ≤ (m - 1) * M := by
  refine csSup_le ⟨0, AddSubmonoid.zero_mem_aperySet _ hm_pos⟩ fun w hw ↦ ?_
  obtain ⟨L, hLA, hLsum⟩ := exists_list_sum_eq_of_mem_closure hw.1
  obtain ⟨L', hL'A, hL'len, hL'mod⟩ := exists_short_list_modEq hm_pos L hLA
  have hw_le : w ≤ L'.sum := ((AddSubmonoid.mem_aperySet_iff_isLeast hm hm_pos).mp hw).2
    ⟨list_sum_mem_closure hL'A, hLsum ▸ hL'mod⟩
  exact hw_le.trans ((list_sum_le_length_mul fun x hx ↦ (Set.mem_Icc.mp (hA (hL'A x hx))).2).trans
    (Nat.mul_le_mul_right M (by omega)))

/-- Every submonoid generated by `A ⊆ Set.Icc 1 M` has `frobeniusNat ≤ M ^ 2`. -/
theorem frobeniusNat_closure_le_sq_of_subset_Icc {M : ℕ} {A : Set ℕ} (hA : A ⊆ Set.Icc 1 M) :
    frobeniusNat (AddSubmonoid.closure A) ≤ M ^ 2 := by
  by_cases hS : (AddSubmonoid.closure A).IsNumericalSemigroup
  · by_cases hemp : A.Nonempty
    · obtain ⟨m, hmA⟩ := hemp
      have hm_Icc := Set.mem_Icc.mp (hA hmA)
      have hmS : m ∈ AddSubmonoid.closure A := AddSubmonoid.subset_closure hmA
      rw [frobeniusNat_eq_sSup_aperySet_sub hS hmS hm_Icc.1]
      have hsup := sSup_aperySet_closure_le_mul_of_subset_Icc hA hmS hm_Icc.1
      have hmul : (m - 1) * M ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right M (by omega)
      omega
    · rw [Set.not_nonempty_iff_eq_empty.mp hemp, AddSubmonoid.closure_empty] at hS
      have hinf : ((⊥ : AddSubmonoid ℕ) : Set ℕ)ᶜ.Infinite :=
        (Set.Ici_infinite 1).mono fun n hn ↦ by
          simp only [Set.mem_compl_iff, SetLike.mem_coe, AddSubmonoid.mem_bot]
          have : 1 ≤ n := hn; omega
      exact (hinf ((AddSubmonoid.isNumericalSemigroup_def _).mp hS)).elim
  · rw [frobeniusNat_of_not_isNumericalSemigroup hS]; exact Nat.zero_le _

/-- Every submonoid generated by `A ⊆ Set.Icc 1 M` has `numericalGenus ≤ M ^ 2`. -/
theorem numericalGenus_closure_le_sq_of_subset_Icc {M : ℕ} {A : Set ℕ} (hA : A ⊆ Set.Icc 1 M) :
    (AddSubmonoid.closure A).numericalGenus ≤ M ^ 2 :=
  (numericalGenus_le_frobeniusNat _).trans (frobeniusNat_closure_le_sq_of_subset_Icc hA)

/-! ### 2. Consecutive-Pair Exponential Tails, Unconstrained Integrability, and `M → ∞` Limits -/

private lemma measureReal_compl_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {E : Set α} (hE : MeasurableSet E) :
    μ.real Eᶜ = 1 - μ.real E := by
  have h1 := measureReal_union (μ := μ) disjoint_compl_right hE.compl
  have huniv : μ.real Set.univ = 1 := by simp [measureReal_def]
  rw [Set.union_compl_self, huniv] at h1; linarith

private def pairEvent (k : ℕ) : Set (Set ℕ) := {A : Set ℕ | 2 * k ∈ A ∧ 2 * k + 1 ∈ A}
private def pairComplEvent (k : ℕ) : Set (Set ℕ) := (pairEvent k)ᶜ
private def noPairUpTo (K : ℕ) : Set (Set ℕ) := ⋂ j ∈ Finset.Icc 1 K, pairComplEvent j
private def firstPairEvent (k : ℕ) : Set (Set ℕ) := noPairUpTo (k - 1) ∩ pairEvent k

private lemma pairEvent_supp (k : ℕ) (A : Set ℕ) :
    A ∈ pairEvent k ↔ A ∩ (({2 * k, 2 * k + 1} : Finset ℕ) : Set ℕ) ∈ pairEvent k := by
  simp [pairEvent]

private lemma pairComplEvent_supp (k : ℕ) (A : Set ℕ) :
    A ∈ pairComplEvent k ↔ A ∩ (({2 * k, 2 * k + 1} : Finset ℕ) : Set ℕ) ∈ pairComplEvent k := by
  simp [pairComplEvent, pairEvent]

private lemma noPairUpTo_supp (K : ℕ) (A : Set ℕ) :
    A ∈ noPairUpTo K ↔ A ∩ (Finset.Icc 1 (2 * K + 1) : Set ℕ) ∈ noPairUpTo K := by
  simp only [noPairUpTo, Set.mem_iInter, Finset.mem_Icc, pairComplEvent, Set.mem_compl_iff,
    pairEvent, Set.mem_ofPred_eq, Finset.coe_Icc, Set.mem_inter_iff]
  refine forall₂_congr fun j hj ↦ not_congr ?_
  have h1 : 1 ≤ 2 * j ∧ 2 * j ≤ 2 * K + 1 := by omega
  have h2 : 1 ≤ 2 * j + 1 ∧ 2 * j + 1 ≤ 2 * K + 1 := by omega
  simp [h1, h2]

private lemma firstPairEvent_supp {k : ℕ} (hk : 1 ≤ k) (A : Set ℕ) :
    A ∈ firstPairEvent k ↔ A ∩ (Finset.Icc 1 (2 * k + 1) : Set ℕ) ∈ firstPairEvent k := by
  simp only [firstPairEvent, Set.mem_inter_iff]
  have hsub : (Finset.Icc 1 (2 * (k - 1) + 1) : Set ℕ) ⊆ (Finset.Icc 1 (2 * k + 1) : Set ℕ) := by
    simp only [Finset.coe_Icc]; exact Set.Icc_subset_Icc_right (by omega)
  have hinter : A ∩ (Finset.Icc 1 (2 * k + 1) : Set ℕ) ∩
      (Finset.Icc 1 (2 * (k - 1) + 1) : Set ℕ) =
      A ∩ (Finset.Icc 1 (2 * (k - 1) + 1) : Set ℕ) := by
    rw [Set.inter_assoc, Set.inter_eq_right.mpr hsub]
  rw [noPairUpTo_supp (k - 1) A,
    noPairUpTo_supp (k - 1) (A ∩ (Finset.Icc 1 (2 * k + 1) : Set ℕ)), hinter]
  refine and_congr_right fun _ ↦ ?_
  simp only [pairEvent, Set.mem_ofPred_eq, Finset.coe_Icc, Set.mem_inter_iff, Set.mem_Icc]
  have h1 : 1 ≤ 2 * k ∧ 2 * k ≤ 2 * k + 1 := by omega
  have h2 : 1 ≤ 2 * k + 1 ∧ 2 * k + 1 ≤ 2 * k + 1 := by omega
  simp [h1, h2]

private lemma measurableSet_pairEvent (k : ℕ) : MeasurableSet (pairEvent k) :=
  measurableSet_of_inter_finset_iff (pairEvent_supp k)
private lemma measurableSet_noPairUpTo (K : ℕ) : MeasurableSet (noPairUpTo K) :=
  measurableSet_of_inter_finset_iff (noPairUpTo_supp K)
private lemma measurableSet_firstPairEvent (k : ℕ) : MeasurableSet (firstPairEvent k) :=
  (measurableSet_noPairUpTo (k - 1)).inter (measurableSet_pairEvent k)

private lemma unconstrainedEr_real_pairEvent {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (unconstrainedErGeneratorMeasure p).real (pairEvent k) = p ^ 2 := by
  have hEq : pairEvent k = {A : Set ℕ | (∀ i ∈ ({2 * k, 2 * k + 1} : Finset ℕ), i ∈ A) ∧
      (∀ j ∈ (∅ : Finset ℕ), j ∉ A)} := by ext A; simp [pairEvent]
  rw [hEq, unconstrainedErGeneratorMeasure_real_cylinder
    (fun x hx ↦ by simp at hx; omega) (by simp) (by simp) hp, Finset.card_pair (by omega)]; simp

private lemma unconstrainedEr_real_noPairUpTo (K : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (unconstrainedErGeneratorMeasure p).real (noPairUpTo K) = (1 - p ^ 2) ^ K := by
  rw [noPairUpTo, unconstrainedEr_real_biInter_of_disjoint (Finset.Icc 1 K)
    (fun j ↦ {2 * j, 2 * j + 1}) pairComplEvent
    (fun j hj x hx ↦ by simp at hj hx; omega)
    (fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by simp at hx1 hx2; omega)
    (fun j _ ↦ pairComplEvent_supp j) hp]
  have hcongr : ∏ j ∈ Finset.Icc 1 K, (unconstrainedErGeneratorMeasure p).real (pairComplEvent j) =
      ∏ _j ∈ Finset.Icc 1 K, (1 - p ^ 2) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [pairComplEvent, measureReal_compl_prob _ (measurableSet_pairEvent j),
        unconstrainedEr_real_pairEvent (Finset.mem_Icc.mp hj).1 hp]
  rw [hcongr, Finset.prod_const, Nat.card_Icc]; simp

private lemma unconstrainedEr_real_firstPairEvent {k : ℕ} (hk : 1 ≤ k)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (unconstrainedErGeneratorMeasure p).real (firstPairEvent k) =
      (1 - p ^ 2) ^ (k - 1) * p ^ 2 := by
  rw [firstPairEvent, unconstrainedEr_real_inter_of_disjoint
    (U₁ := Finset.Icc 1 (2 * (k - 1) + 1)) (U₂ := {2 * k, 2 * k + 1})
    (fun x hx ↦ (Finset.mem_Icc.mp hx).1) (fun x hx ↦ by simp at hx; omega)
    (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by have := Finset.mem_Icc.mp hx1; simp at hx2; omega)
    (noPairUpTo_supp (k - 1)) (pairEvent_supp k) hp,
    unconstrainedEr_real_noPairUpTo (k - 1) hp, unconstrainedEr_real_pairEvent hk hp]

private lemma pairwiseDisjoint_firstPairEvent :
    (Set.Ici 1 : Set ℕ).PairwiseDisjoint firstPairEvent := by
  intro k₁ hk₁ k₂ hk₂ hne
  change Disjoint (firstPairEvent k₁) (firstPairEvent k₂)
  rw [Set.disjoint_left]; intro A hA1 hA2
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact (Set.mem_iInter₂.mp hA2.1 k₁ (Finset.mem_Icc.mpr ⟨hk₁, by omega⟩)) hA1.2
  · exact hne rfl
  · exact (Set.mem_iInter₂.mp hA1.1 k₂ (Finset.mem_Icc.mpr ⟨hk₂, by omega⟩)) hA2.2

private lemma disjoint_firstPairEvent_noPairUpTo {k K : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    Disjoint (firstPairEvent k) (noPairUpTo K) :=
  Set.disjoint_left.mpr fun _ hA1 hA2 ↦
    (Set.mem_iInter₂.mp hA2 k (Finset.mem_Icc.mpr ⟨hk1, hkK⟩)) hA1.2

private lemma univ_eq_biUnion_firstPairEvent_union_noPairUpTo (K : ℕ) :
    (Set.univ : Set (Set ℕ)) = (⋃ k ∈ Finset.Icc 1 K, firstPairEvent k) ∪ noPairUpTo K := by
  induction K with
  | zero => simp [noPairUpTo]
  | succ K ih =>
    have hstep : noPairUpTo K = firstPairEvent (K + 1) ∪ noPairUpTo (K + 1) := by
      ext A; simp only [firstPairEvent, Nat.add_sub_cancel, Set.mem_union, Set.mem_inter_iff]
      have hs : A ∈ noPairUpTo (K + 1) ↔ A ∈ noPairUpTo K ∧ A ∈ pairComplEvent (K + 1) := by
        simp only [noPairUpTo, Set.mem_iInter, Finset.mem_Icc]
        exact ⟨fun h ↦ ⟨fun j hj ↦ h j ⟨hj.1, by omega⟩, h (K + 1) ⟨by omega, le_rfl⟩⟩,
          fun ⟨hK, hlast⟩ j hj ↦ (eq_or_lt_of_le hj.2).elim (fun h ↦ h ▸ hlast)
            (fun hlt ↦ hK j ⟨hj.1, by omega⟩)⟩
      rw [hs, pairComplEvent, Set.mem_compl_iff]; tauto
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.set_biUnion_insert]; rw [hstep] at ih
    ext A; have hA := (Set.ext_iff.mp ih A).mp (Set.mem_univ A)
    simp only [Set.mem_union] at hA ⊢; exact ⟨fun _ ↦ by tauto, fun _ ↦ Set.mem_univ A⟩

private lemma measure_compl_iUnion_firstPairEvent_eq_zero {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    unconstrainedErGeneratorMeasure p ((⋃ n : ℕ, firstPairEvent (n + 1))ᶜ) = 0 := by
  let S := (⋃ n : ℕ, firstPairEvent (n + 1))ᶜ
  have hsub : ∀ K : ℕ, S ⊆ noPairUpTo K := fun K A hA ↦ by
    rcases (univ_eq_biUnion_firstPairEvent_union_noPairUpTo K ▸ Set.mem_univ A) with hm | hno
    · simp only [Set.mem_iUnion, Finset.mem_Icc] at hm
      obtain ⟨k, ⟨hk1, _⟩, hAk⟩ := hm
      exact (hA (Set.mem_iUnion.mpr ⟨k - 1, by rwa [Nat.sub_add_cancel hk1]⟩)).elim
    · exact hno
  have h1p2 : |1 - p ^ 2| < 1 := by rw [abs_lt]; constructor <;> nlinarith [hp.1, hp.2]
  have hle_zero : (unconstrainedErGeneratorMeasure p).real S ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h1p2) ?_
    filter_upwards with K
    rw [← unconstrainedEr_real_noPairUpTo K ⟨hp.1.le, hp.2.le⟩]
    exact measureReal_mono (hsub K)
  exact (measureReal_eq_zero_iff (h := measure_ne_top _ _)).mp
    (le_antisymm hle_zero measureReal_nonneg)

/-- Under `unconstrainedErGeneratorMeasure p` for `p ∈ (0, 1)`, `AddSubmonoid.closure A` is almost
everywhere a numerical semigroup. -/
theorem ae_isNumericalSemigroup_unconstrainedErGeneratorMeasure {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∀ᵐ A ∂unconstrainedErGeneratorMeasure p, (AddSubmonoid.closure A).IsNumericalSemigroup := by
  rw [ae_iff]
  refine measure_mono_null (fun A hA ↦ ?_) (measure_compl_iUnion_firstPairEvent_eq_zero hp)
  simp only [Set.mem_compl_iff, Set.mem_iUnion] at hA ⊢
  rintro ⟨n, hn⟩
  exact hA (frobeniusNat_lt_four_mul_sq_of_mem_consecutive (Nat.succ_pos n)
    (AddSubmonoid.subset_closure hn.2.1) (AddSubmonoid.subset_closure hn.2.2)).1

/-- For `p ∈ (0, 1)`, `unconstrainedErSemigroupMeasure p` assigns probability `1` to numerical
semigroups. -/
theorem unconstrainedErSemigroupMeasure_real_isNumericalSemigroup {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    (unconstrainedErSemigroupMeasure p).real {S : AddSubmonoid ℕ | S.IsNumericalSemigroup} = 1 := by
  rw [unconstrainedErSemigroupMeasure_def,
    map_measureReal_apply measurable_addSubmonoid_closure measurableSet_isNumericalSemigroup]
  have hcompl : (unconstrainedErGeneratorMeasure p).real
      ((AddSubmonoid.closure ⁻¹' {S : AddSubmonoid ℕ | S.IsNumericalSemigroup})ᶜ) = 0 :=
    (measureReal_eq_zero_iff (h := measure_ne_top _ _)).mpr
      (ae_iff.mp (ae_isNumericalSemigroup_unconstrainedErGeneratorMeasure hp))
  linarith [measureReal_compl_prob (unconstrainedErGeneratorMeasure p)
    (measurableSet_isNumericalSemigroup.preimage measurable_addSubmonoid_closure)]

/-- Deterministic finite-window stabilization: if `S_N = AddSubmonoid.closure (A ∩ Set.Icc 1 N)` is
a numerical semigroup with `2 * frobeniusNat S_N + 1 ≤ N`, then every `B : Set ℕ` agreeing with `A`
on `Set.Icc 1 N` generates `AddSubmonoid.closure B = S_N`. -/
theorem closure_eq_closure_inter_Icc_of_frobeniusNat {A B : Set ℕ} {N : ℕ}
    (hS_N : (AddSubmonoid.closure (A ∩ Set.Icc 1 N)).IsNumericalSemigroup)
    (hF_N : 2 * frobeniusNat (AddSubmonoid.closure (A ∩ Set.Icc 1 N)) + 1 ≤ N)
    (hAB : B ∩ Set.Icc 1 N = A ∩ Set.Icc 1 N) :
    AddSubmonoid.closure B = AddSubmonoid.closure (A ∩ Set.Icc 1 N) := by
  have hle : AddSubmonoid.closure (A ∩ Set.Icc 1 N) ≤ AddSubmonoid.closure B := by
    rw [← hAB]; exact AddSubmonoid.closure_mono Set.inter_subset_left
  have hS : (AddSubmonoid.closure B).IsNumericalSemigroup := isNumericalSemigroup_of_le hle hS_N
  have hF_le : frobeniusNat (AddSubmonoid.closure B) ≤
      frobeniusNat (AddSubmonoid.closure (A ∩ Set.Icc 1 N)) := frobeniusNat_anti hle hS_N
  have hmin : (AddSubmonoid.closure B).minimalGenerators ⊆ A ∩ Set.Icc 1 N := by
    rw [← hAB]
    exact (minimalGenerators_subset_inter_Icc_two_mul_frobeniusNat_add_one rfl hS).trans
      (Set.inter_subset_inter_right B (Set.Icc_subset_Icc_right (by omega)))
  exact le_antisymm
    ((AddSubmonoid.closure_minimalGenerators _).symm.le.trans (AddSubmonoid.closure_mono hmin)) hle

private lemma summable_eight_succ_sq_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ (8 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k) := by
  have hr_norm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  refine ((((summable_pow_mul_geometric_of_norm_lt_one 2 hr_norm).add
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm).mul_left 2)).add
    (summable_geometric_of_lt_one hr0 hr1)).mul_left 8).congr fun k ↦ by push_cast; ring

private lemma tendsto_sq_mul_geom_half_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun M : ℕ ↦ (M : ℝ) ^ 2 * r ^ ((M - 1) / 2)) atTop (𝓝 0) := by
  have hr_norm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  have h_seq : Tendsto (fun k : ℕ ↦ (16 : ℝ) * ((k : ℝ) ^ 2 * r ^ k)) atTop (𝓝 0) := by
    simpa using ((summable_pow_mul_geometric_of_norm_lt_one 2 hr_norm).tendsto_atTop_zero).const_mul
      (16 : ℝ)
  have h_div : Tendsto (fun M : ℕ ↦ (M - 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b + 1, fun M hM ↦ by omega⟩
  refine squeeze_zero' (Eventually.of_forall fun M ↦ by positivity) ?_ (h_seq.comp h_div)
  filter_upwards [eventually_ge_atTop 3] with M hM
  dsimp only [Function.comp_apply]
  have hle_cast : (M : ℝ) ≤ 4 * (((M - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ _)
  have hsq : (M : ℝ) ^ 2 ≤ 16 * (((M - 1) / 2 : ℕ) : ℝ) ^ 2 := by nlinarith
  exact (mul_le_mul_of_nonneg_right hsq (pow_nonneg hr0 _)).trans_eq (by ring)

private lemma invariant_le_eight_sq_on_firstPairEvent {Φ : AddSubmonoid ℕ → ℕ}
    (hΦ_F : ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup → Φ S ≤ 2 * frobeniusNat S + 1)
    {k : ℕ} (hk : 1 ≤ k) {A : Set ℕ} (hA : A ∈ firstPairEvent k) :
    Φ (AddSubmonoid.closure A) ≤ 8 * k ^ 2 := by
  have hfrob := frobeniusNat_lt_four_mul_sq_of_mem_consecutive hk
    (AddSubmonoid.subset_closure hA.2.1) (AddSubmonoid.subset_closure hA.2.2)
  have := hΦ_F _ hfrob.1; omega

private lemma integrable_and_tail_unconstrained {Φ : AddSubmonoid ℕ → ℕ}
    (hΦ_meas : Measurable Φ)
    (hΦ_F : ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup → Φ S ≤ 2 * frobeniusNat S + 1)
    {c : ℝ} (hc : c ∈ Set.Ioo 0 1) :
    Integrable (fun S : AddSubmonoid ℕ ↦ (Φ S : ℝ)) (unconstrainedErSemigroupMeasure c) ∧
      ∀ K₀ : ℕ, ∀ B : Set (Set ℕ), MeasurableSet B → B ⊆ noPairUpTo K₀ →
        ∫ A in B, (Φ (AddSubmonoid.closure A) : ℝ) ∂unconstrainedErGeneratorMeasure c ≤
          ∑' m : ℕ, (8 : ℝ) * ((m + K₀ + 1 : ℕ) : ℝ) ^ 2 * (1 - c ^ 2) ^ (m + K₀) := by
  let μ := unconstrainedErGeneratorMeasure c
  let φ : Set ℕ → ℝ := fun A ↦ (Φ (AddSubmonoid.closure A) : ℝ)
  have hΦR_meas : Measurable (fun S : AddSubmonoid ℕ ↦ (Φ S : ℝ)) :=
    (Measurable.of_discrete (f := Nat.cast)).comp hΦ_meas
  have hφ_meas : Measurable φ := hΦR_meas.comp measurable_addSubmonoid_closure
  have h1c2_0 : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have h1c2_1 : 1 - c ^ 2 < 1 := by nlinarith [hc.1, hc.2]
  have hsum_all := summable_eight_succ_sq_geom h1c2_0 h1c2_1
  let U_all := ⋃ n : ℕ, firstPairEvent (n + 1)
  have hU_null : μ U_allᶜ = 0 := measure_compl_iUnion_firstPairEvent_eq_zero hc
  have hpair_disj : Pairwise fun m n : ℕ ↦
      Disjoint (firstPairEvent (m + 1)) (firstPairEvent (n + 1)) :=
    fun m n _ ↦ pairwiseDisjoint_firstPairEvent (Nat.succ_pos m) (Nat.succ_pos n) (by omega)
  have hterm_bound : ∀ n : ℕ, ∫⁻ A in firstPairEvent (n + 1), ENNReal.ofReal (φ A) ∂μ ≤
      ENNReal.ofReal ((8 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 * (1 - c ^ 2) ^ n) := by
    intro n
    have hpt : ∀ A ∈ firstPairEvent (n + 1),
        ENNReal.ofReal (φ A) ≤ ENNReal.ofReal ((8 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) := fun A hA ↦
      ENNReal.ofReal_le_ofReal (by
        dsimp only [φ]
        exact_mod_cast invariant_le_eight_sq_on_firstPairEvent hΦ_F (Nat.succ_pos n) hA)
    calc ∫⁻ A in firstPairEvent (n + 1), ENNReal.ofReal (φ A) ∂μ
        ≤ ∫⁻ _A in firstPairEvent (n + 1),
            ENNReal.ofReal ((8 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) ∂μ :=
          setLIntegral_mono' (measurableSet_firstPairEvent _) hpt
      _ = ENNReal.ofReal ((8 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) * μ (firstPairEvent (n + 1)) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal ((8 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 * μ.real (firstPairEvent (n + 1))) := by
          rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((8 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 * (1 - c ^ 2) ^ n) := by
          apply ENNReal.ofReal_le_ofReal
          rw [unconstrainedEr_real_firstPairEvent (by omega) ⟨hc.1.le, hc.2.le⟩, Nat.add_sub_cancel]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (pow_nonneg h1c2_0 n) (by nlinarith [hc.1, hc.2]))
            (by positivity)
  have hlint_lt : ∫⁻ A, ‖φ A‖ₑ ∂μ < ⊤ := by
    have hnorm : ∀ A, ‖φ A‖ₑ = ENNReal.ofReal (φ A) := fun A ↦
      Real.eNorm_eq_ofReal (Nat.cast_nonneg _)
    simp_rw [hnorm]
    have hU_meas : MeasurableSet U_all :=
      MeasurableSet.iUnion fun n ↦ measurableSet_firstPairEvent (n + 1)
    rw [← lintegral_add_compl _ hU_meas, setLIntegral_measure_zero _ _ hU_null, add_zero,
      lintegral_iUnion (fun n ↦ measurableSet_firstPairEvent (n + 1)) hpair_disj]
    exact ((tsum_le_tsum hterm_bound).trans_eq
      (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_all).symm).trans_lt
      ENNReal.ofReal_lt_top
  have hint_φ : Integrable φ μ := ⟨hφ_meas.aestronglyMeasurable, hlint_lt⟩
  have hint_S : Integrable (fun S : AddSubmonoid ℕ ↦ (Φ S : ℝ))
      (unconstrainedErSemigroupMeasure c) := by
    rw [unconstrainedErSemigroupMeasure_def]
    exact (integrable_map_measure hΦR_meas.aestronglyMeasurable
      measurable_addSubmonoid_closure.aemeasurable).mpr hint_φ
  refine ⟨hint_S, fun K₀ B _ hB_sub ↦ ?_⟩
  have hsum_tail : Summable
      (fun m : ℕ ↦ (8 : ℝ) * ((m + K₀ + 1 : ℕ) : ℝ) ^ 2 * (1 - c ^ 2) ^ (m + K₀)) := by
    simpa [Nat.add_assoc, Nat.add_comm K₀] using (summable_nat_add_iff K₀).mpr hsum_all
  have hB_cover : B ∩ U_all ⊆ ⋃ m : ℕ, firstPairEvent (m + K₀ + 1) := by
    rintro A ⟨hAB, hAU⟩; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hAU
    have hge : K₀ ≤ n := by_contra fun hlt ↦ Set.disjoint_left.mp
      (disjoint_firstPairEvent_noPairUpTo (Nat.succ_pos n) (by omega)) hn (hB_sub hAB)
    exact Set.mem_iUnion.mpr ⟨n - K₀, by rwa [Nat.sub_add_cancel hge]⟩
  have hBU_eq : (B ∩ U_all : Set (Set ℕ)) =ᵐ[μ] B := by
    filter_upwards [ae_iff.mpr hU_null] with A hAU; simp [hAU]
  rw [← setIntegral_congr_set hBU_eq,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
      hφ_meas.aestronglyMeasurable]
  have hle_lint : ∫⁻ A in B ∩ U_all, ENNReal.ofReal (φ A) ∂μ ≤
      ENNReal.ofReal
        (∑' m : ℕ, (8 : ℝ) * ((m + K₀ + 1 : ℕ) : ℝ) ^ 2 * (1 - c ^ 2) ^ (m + K₀)) :=
    ((lintegral_mono_set hB_cover).trans (lintegral_iUnion_le _ _)).trans <|
      (tsum_le_tsum fun m ↦ hterm_bound (m + K₀)).trans_eq
        (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum_tail).symm
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_lint).trans_eq
    (ENNReal.toReal_ofReal (tsum_nonneg fun m ↦ by positivity))

private def stabEvent (N : ℕ) : Set (Set ℕ) :=
  {A : Set ℕ | (AddSubmonoid.closure (A ∩ Set.Icc 1 N)).IsNumericalSemigroup ∧
    2 * frobeniusNat (AddSubmonoid.closure (A ∩ Set.Icc 1 N)) + 1 ≤ N}

private lemma stabEvent_supp (N : ℕ) (A : Set ℕ) :
    A ∈ stabEvent N ↔ A ∩ (Finset.Icc 1 N : Set ℕ) ∈ stabEvent N := by
  simp only [stabEvent, Set.mem_ofPred_eq, Finset.coe_Icc, Set.inter_assoc, Set.inter_self]

private lemma measurableSet_stabEvent (N : ℕ) : MeasurableSet (stabEvent N) :=
  measurableSet_of_inter_finset_iff (stabEvent_supp N)

private lemma compl_stabEvent_subset_noPairUpTo (K₀ : ℕ) :
    (stabEvent (8 * K₀ ^ 2 + 1))ᶜ ⊆ noPairUpTo K₀ := by
  intro A hA
  simp only [noPairUpTo, Set.mem_iInter, Finset.mem_Icc, pairComplEvent, Set.mem_compl_iff,
    pairEvent, Set.mem_ofPred_eq]
  rintro j ⟨hj1, hjK⟩ ⟨h2j, h2j1⟩; apply hA
  have h1 : 2 * j ∈ A ∩ Set.Icc 1 (8 * K₀ ^ 2 + 1) := ⟨h2j, by omega, by nlinarith⟩
  have h2 : 2 * j + 1 ∈ A ∩ Set.Icc 1 (8 * K₀ ^ 2 + 1) := ⟨h2j1, by omega, by nlinarith⟩
  have hfrob := frobeniusNat_lt_four_mul_sq_of_mem_consecutive hj1
    (AddSubmonoid.subset_closure h1) (AddSubmonoid.subset_closure h2)
  exact ⟨hfrob.1, by nlinarith [hfrob.2.2]⟩

private lemma tendsto_finsetSum_aux {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_integral_invariant_of_tendsto {Φ : AddSubmonoid ℕ → ℕ}
    (hΦ_meas : Measurable Φ)
    (hΦ_M : ∀ M : ℕ, ∀ A : Set ℕ, A ⊆ Set.Icc 1 M → Φ (AddSubmonoid.closure A) ≤ M ^ 2)
    (hΦ_F : ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup → Φ S ≤ 2 * frobeniusNat S + 1)
    {p : ℕ → ℝ} {c : ℝ} (hc : c ∈ Set.Ioo 0 1) (hp : Tendsto p atTop (𝓝 c)) :
    Tendsto (fun M : ℕ ↦ ∫ S, (Φ S : ℝ) ∂erSemigroupMeasure M (p M)) atTop
      (𝓝 (∫ S, (Φ S : ℝ) ∂unconstrainedErSemigroupMeasure c)) := by
  classical
  obtain ⟨hint_S, htail_c⟩ := integrable_and_tail_unconstrained hΦ_meas hΦ_F hc
  have hΦR_meas : Measurable (fun S : AddSubmonoid ℕ ↦ (Φ S : ℝ)) :=
    (Measurable.of_discrete (f := Nat.cast)).comp hΦ_meas
  let φ : Set ℕ → ℝ := fun A ↦ (Φ (AddSubmonoid.closure A) : ℝ)
  have hφ_meas : Measurable φ := hΦR_meas.comp measurable_addSubmonoid_closure
  have hint_φc : Integrable φ (unconstrainedErGeneratorMeasure c) :=
    (integrable_map_measure hΦR_meas.aestronglyMeasurable
      measurable_addSubmonoid_closure.aemeasurable).mp
      (unconstrainedErSemigroupMeasure_def c ▸ hint_S)
  rw [unconstrainedErSemigroupMeasure_def,
    integral_map measurable_addSubmonoid_closure.aemeasurable hΦR_meas.aestronglyMeasurable]
  let c₀ : ℝ := c / 2
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; linarith [hc.1]
  have hc₀_lt_c : c₀ < c := by dsimp [c₀]; linarith [hc.1]
  let r₀ : ℝ := 1 - c₀ ^ 2
  have hr₀_0 : 0 ≤ r₀ := by dsimp [r₀, c₀]; nlinarith [hc.1, hc.2]
  have hr₀_1 : r₀ < 1 := by dsimp [r₀, c₀]; nlinarith [hc.1, hc.2]
  have hsum_r₀ := summable_eight_succ_sq_geom hr₀_0 hr₀_1
  have htend_tail : Tendsto
      (fun K₀ : ℕ ↦ ∑' m : ℕ, (8 : ℝ) * ((m + K₀ + 1 : ℕ) : ℝ) ^ 2 * r₀ ^ (m + K₀))
      atTop (𝓝 0) := by
    have hsplit : ∀ K₀ : ℕ,
        (∑' m : ℕ, (8 : ℝ) * ((m + K₀ + 1 : ℕ) : ℝ) ^ 2 * r₀ ^ (m + K₀)) =
          (∑' k : ℕ, (8 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 * r₀ ^ k) -
            ∑ k ∈ Finset.range K₀, (8 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 * r₀ ^ k := fun K₀ ↦ by
      have h := hsum_r₀.sum_add_tsum_nat_add K₀
      have hcongr : (∑' i : ℕ, (8 : ℝ) * ((i + K₀ + 1 : ℕ) : ℝ) ^ 2 * r₀ ^ (i + K₀)) =
          ∑' i : ℕ, (8 : ℝ) * ((i + (K₀ + 1) : ℕ) : ℝ) ^ 2 * r₀ ^ (i + K₀) :=
        tsum_congr fun i ↦ by rw [Nat.add_assoc]
      linarith
    simp_rw [hsplit]
    have hsub := tendsto_const_nhds (x := ∑' k : ℕ, (8 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 * r₀ ^ k).sub
      hsum_r₀.tendsto_sum_tsum_nat
    simpa [sub_self] using hsub
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp htend_tail (ε / 4) (by positivity)
  let K₀ : ℕ := max K₁ 1
  have hK₀_tail : ∑' m : ℕ, (8 : ℝ) * ((m + K₀ + 1 : ℕ) : ℝ) ^ 2 * r₀ ^ (m + K₀) < ε / 4 := by
    have hd := hK₁ K₀ (le_max_left _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun m ↦ by positivity)] at hd
  let N : ℕ := 8 * K₀ ^ 2 + 1
  let h_ind : Set ℕ → ℝ := (stabEvent N).indicator φ
  have hh_meas : Measurable h_ind := hφ_meas.indicator (measurableSet_stabEvent N)
  have hh_loc : ∀ A : Set ℕ, h_ind A = h_ind (A ∩ Set.Icc 1 N) := fun A ↦ by
    dsimp only [h_ind]
    by_cases hA : A ∈ stabEvent N
    · have hAN : A ∩ Set.Icc 1 N ∈ stabEvent N := by
        simpa [Finset.coe_Icc] using (stabEvent_supp N A).mp hA
      rw [Set.indicator_of_mem hA, Set.indicator_of_mem hAN]; dsimp only [φ]; congr 2
      exact closure_eq_closure_inter_Icc_of_frobeniusNat hA.1 hA.2 rfl
    · have hAN : A ∩ Set.Icc 1 N ∉ stabEvent N := fun h ↦
        hA ((stabEvent_supp N A).mpr (by simpa [Finset.coe_Icc] using h))
      rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hAN]
  have hhead_eq_sum : ∀ q : ℝ, q ∈ Set.Icc 0 1 → ∫ B, h_ind B ∂erGeneratorMeasure N q =
      ∑ D ∈ (Finset.Icc 1 N).powerset,
        h_ind (D : Set ℕ) * (q ^ D.card * (1 - q) ^ (N - D.card)) := by
    intro q hq; rw [integral_erGeneratorMeasure_eq_sum]
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    have hsub : (D : Set ℕ) ⊆ Set.Icc 1 N := by
      rw [← Finset.coe_Icc]; exact Finset.coe_subset.mpr (Finset.mem_powerset.mp hD)
    have hcard_Icc : (Set.Icc 1 N).ncard = N := by
      rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
    rw [erGeneratorMeasure_def,
      ProbabilityTheory.setBernoulli_real_singleton (probClamp q) hsub (Set.finite_Icc 1 N),
      coe_probClamp_of_mem_Icc hq, Set.ncard_sdiff' hsub (Set.finite_Icc 1 N), hcard_Icc,
      Set.ncard_coe_finset]
  have hhead_M : ∀ M : ℕ, N ≤ M → ∀ q : ℝ,
      ∫ A in stabEvent N, φ A ∂erGeneratorMeasure M q = ∫ B, h_ind B ∂erGeneratorMeasure N q := by
    intro M hNM q
    rw [← integral_indicator (measurableSet_stabEvent N), ← map_inter_Icc_erGeneratorMeasure hNM q,
      integral_map (by fun_prop) hh_meas.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall hh_loc)
  have hhead_c : ∫ A in stabEvent N, φ A ∂unconstrainedErGeneratorMeasure c =
      ∫ B, h_ind B ∂erGeneratorMeasure N c := by
    rw [← integral_indicator (measurableSet_stabEvent N),
      ← map_inter_Icc_unconstrainedErGeneratorMeasure N c,
      integral_map (by fun_prop) hh_meas.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall hh_loc)
  have htend_sum := tendsto_finsetSum_aux (Finset.Icc 1 N).powerset
    (f := fun D M ↦ h_ind (D : Set ℕ) * ((p M) ^ D.card * (1 - p M) ^ (N - D.card)))
    (a := fun D ↦ h_ind (D : Set ℕ) * (c ^ D.card * (1 - c) ^ (N - D.card)))
    fun D _ ↦ tendsto_const_nhds.mul
      ((hp.pow D.card).mul ((tendsto_const_nhds.sub hp).pow (N - D.card)))
  have hp_mem : ∀ᶠ M in atTop, c₀ ≤ p M ∧ p M ≤ 1 := by
    filter_upwards [hp.eventually (Ioo_mem_nhds hc₀_lt_c hc.2)] with M hM using ⟨hM.1.le, hM.2.le⟩
  obtain ⟨M₁, hM₁_head⟩ := Metric.tendsto_atTop.mp htend_sum (ε / 4) (by positivity)
  obtain ⟨M₂, hM₂_sq⟩ := Metric.tendsto_atTop.mp (tendsto_sq_mul_geom_half_sub hr₀_0 hr₀_1)
    (ε / 4) (by positivity)
  obtain ⟨M₃, hM₃_p⟩ := eventually_atTop.mp hp_mem
  refine ⟨max (max N M₁) (max M₂ M₃), fun M hM ↦ ?_⟩
  have hNM : N ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hM₁ : M₁ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hM₂ : M₂ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  obtain ⟨hp_ge, hp_le1⟩ := hM₃_p M ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hp_Icc : p M ∈ Set.Icc 0 1 := ⟨hc₀_pos.le.trans hp_ge, hp_le1⟩
  rw [integral_erSemigroupMeasure_eq,
    ← integral_add_compl (measurableSet_stabEvent N) (integrable_of_erGeneratorMeasure M (p M) φ),
    ← integral_add_compl (measurableSet_stabEvent N) hint_φc]
  have hd_head : |∫ A in stabEvent N, φ A ∂erGeneratorMeasure M (p M) -
      ∫ A in stabEvent N, φ A ∂unconstrainedErGeneratorMeasure c| < ε / 4 := by
    rw [hhead_M M hNM (p M), hhead_c, hhead_eq_sum (p M) hp_Icc,
      hhead_eq_sum c ⟨hc.1.le, hc.2.le⟩, ← Real.dist_eq]
    exact hM₁_head M hM₁
  have htail_c_nn : 0 ≤ ∫ A in (stabEvent N)ᶜ, φ A ∂unconstrainedErGeneratorMeasure c :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have htail_c_lt : ∫ A in (stabEvent N)ᶜ, φ A ∂unconstrainedErGeneratorMeasure c < ε / 4 := by
    have h1c_nn : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
    have h1c_le_r0 : 1 - c ^ 2 ≤ r₀ := by dsimp [r₀, c₀]; nlinarith [hc.1]
    have hsum_r₀_tail : Summable
        (fun m : ℕ ↦ (8 : ℝ) * ((m + K₀ + 1 : ℕ) : ℝ) ^ 2 * r₀ ^ (m + K₀)) := by
      simpa [Nat.add_assoc, Nat.add_comm K₀] using (summable_nat_add_iff K₀).mpr hsum_r₀
    have hsum_c_tail : Summable
        (fun m : ℕ ↦ (8 : ℝ) * ((m + K₀ + 1 : ℕ) : ℝ) ^ 2 * (1 - c ^ 2) ^ (m + K₀)) :=
      Summable.of_nonneg_of_le (fun m ↦ by positivity)
        (fun m ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1c_nn h1c_le_r0 _) (by positivity))
        hsum_r₀_tail
    exact ((htail_c K₀ (stabEvent N)ᶜ (measurableSet_stabEvent N).compl
      (compl_stabEvent_subset_noPairUpTo K₀)).trans
      (hsum_c_tail.tsum_le_tsum (fun m ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ h1c_nn h1c_le_r0 _) (by positivity)) hsum_r₀_tail)).trans_lt hK₀_tail
  have htail_M_nn : 0 ≤ ∫ A in (stabEvent N)ᶜ, φ A ∂erGeneratorMeasure M (p M) :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have htail_M_lt : ∫ A in (stabEvent N)ᶜ, φ A ∂erGeneratorMeasure M (p M) < ε / 2 := by
    let KM : ℕ := (M - 1) / 2
    let dom : Set ℕ → ℝ := fun A ↦
      (∑ k ∈ Finset.Icc (K₀ + 1) KM,
        (firstPairEvent k).indicator (fun _ : Set ℕ ↦ (8 : ℝ) * (k : ℝ) ^ 2) A) +
      (noPairUpTo KM).indicator (fun _ : Set ℕ ↦ (M : ℝ) ^ 2) A
    have hae_le : ((stabEvent N)ᶜ).indicator φ ≤ᵐ[erGeneratorMeasure M (p M)] dom := by
      rw [erGeneratorMeasure_def]
      filter_upwards [ProbabilityTheory.setBernoulli_ae_subset] with A hA_sub
      have hdom_nn : ∀ k,
          0 ≤ (firstPairEvent k).indicator (fun _ : Set ℕ ↦ (8 : ℝ) * (k : ℝ) ^ 2) A :=
        fun k ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) A
      have hno_nn : 0 ≤ (noPairUpTo KM).indicator (fun _ : Set ℕ ↦ (M : ℝ) ^ 2) A :=
        Set.indicator_nonneg (fun _ _ ↦ by positivity) A
      by_cases hA : A ∈ stabEvent N
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hA)]
        exact add_nonneg (Finset.sum_nonneg fun k _ ↦ hdom_nn k) hno_nn
      · rw [Set.indicator_of_mem (Set.mem_compl hA)]
        have hnoK₀ : A ∈ noPairUpTo K₀ := compl_stabEvent_subset_noPairUpTo K₀ hA
        rcases (univ_eq_biUnion_firstPairEvent_union_noPairUpTo KM ▸ Set.mem_univ A) with hm | hnoKM
        · simp only [Set.mem_iUnion, Finset.mem_Icc] at hm
          obtain ⟨k, ⟨hk1, hkKM⟩, hAk⟩ := hm
          have hk_gt : K₀ + 1 ≤ k := by_contra fun hle ↦ Set.disjoint_left.mp
            (disjoint_firstPairEvent_noPairUpTo hk1 (by omega)) hAk hnoK₀
          have hφ_le : φ A ≤ (8 : ℝ) * (k : ℝ) ^ 2 := by
            dsimp only [φ]
            exact_mod_cast invariant_le_eight_sq_on_firstPairEvent hΦ_F hk1 hAk
          have hsingle : (8 : ℝ) * (k : ℝ) ^ 2 ≤ ∑ j ∈ Finset.Icc (K₀ + 1) KM,
              (firstPairEvent j).indicator (fun _ : Set ℕ ↦ (8 : ℝ) * (j : ℝ) ^ 2) A := by
            calc (8 : ℝ) * (k : ℝ) ^ 2
                = (firstPairEvent k).indicator (fun _ : Set ℕ ↦ (8 : ℝ) * (k : ℝ) ^ 2) A :=
                  (Set.indicator_of_mem hAk (fun _ : Set ℕ ↦ (8 : ℝ) * (k : ℝ) ^ 2)).symm
              _ ≤ ∑ j ∈ Finset.Icc (K₀ + 1) KM,
                    (firstPairEvent j).indicator (fun _ : Set ℕ ↦ (8 : ℝ) * (j : ℝ) ^ 2) A :=
                  Finset.single_le_sum (fun j _ ↦ hdom_nn j) (Finset.mem_Icc.mpr ⟨hk_gt, hkKM⟩)
          exact hφ_le.trans (hsingle.trans (le_add_of_nonneg_right hno_nn))
        · have hφ_le : φ A ≤ (M : ℝ) ^ 2 := by dsimp only [φ]; exact_mod_cast hΦ_M M A hA_sub
          have hno_eq : (noPairUpTo KM).indicator (fun _ : Set ℕ ↦ (M : ℝ) ^ 2) A = (M : ℝ) ^ 2 :=
            Set.indicator_of_mem hnoKM _
          linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.Icc (K₀ + 1) KM) ↦ hdom_nn j]
    have h1p_le_r0 : 1 - (p M) ^ 2 ≤ r₀ := by dsimp [r₀]; nlinarith [hp_ge, hc₀_pos]
    have h1p_nn : 0 ≤ 1 - (p M) ^ 2 := by nlinarith [hp_Icc.1, hp_Icc.2]
    have hint_le := integral_mono_ae (integrable_of_erGeneratorMeasure M (p M) _)
      (integrable_of_erGeneratorMeasure M (p M) _) hae_le
    rw [integral_indicator (measurableSet_stabEvent N).compl] at hint_le
    have hdom_eval : ∫ A, dom A ∂erGeneratorMeasure M (p M) ≤
        (∑ k ∈ Finset.Icc (K₀ + 1) KM, (8 : ℝ) * (k : ℝ) ^ 2 * r₀ ^ (k - 1)) +
          (M : ℝ) ^ 2 * r₀ ^ KM := by
      dsimp only [dom]
      rw [integral_add (integrable_of_erGeneratorMeasure _ _ _)
          (integrable_of_erGeneratorMeasure _ _ _),
        integral_finsetSum _ fun k _ ↦ integrable_of_erGeneratorMeasure _ _ _,
        integral_indicator_const _ (measurableSet_noPairUpTo KM), smul_eq_mul]
      refine add_le_add (Finset.sum_le_sum fun k hk ↦ ?_) ?_
      · have hk_Icc := Finset.mem_Icc.mp hk
        have hk1 : 1 ≤ k := by omega
        have hkM : 2 * k + 1 ≤ M := by dsimp [KM] at hk_Icc; omega
        rw [integral_indicator_const _ (measurableSet_firstPairEvent k), smul_eq_mul, mul_comm,
          erGenerator_real_eq_unconstrained_of_support_subset
            (by simp only [Finset.coe_Icc]; exact Set.Icc_subset_Icc_right hkM)
            (firstPairEvent_supp hk1),
          unconstrainedEr_real_firstPairEvent hk1 hp_Icc]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_right (pow_nonneg h1p_nn _) (by nlinarith [hp_Icc.1, hp_Icc.2])).trans
            (pow_le_pow_left₀ h1p_nn h1p_le_r0 _)) (by positivity)
      · have hKMM : 2 * KM + 1 ≤ M := by dsimp [KM]; omega
        rw [mul_comm, erGenerator_real_eq_unconstrained_of_support_subset
            (by simp only [Finset.coe_Icc]; exact Set.Icc_subset_Icc_right hKMM)
            (noPairUpTo_supp KM),
          unconstrainedEr_real_noPairUpTo KM hp_Icc]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1p_nn h1p_le_r0 _) (by positivity)
    have hsum_le_tsum : ∑ k ∈ Finset.Icc (K₀ + 1) KM, (8 : ℝ) * (k : ℝ) ^ 2 * r₀ ^ (k - 1) ≤
        ∑' m : ℕ, (8 : ℝ) * ((m + K₀ + 1 : ℕ) : ℝ) ^ 2 * r₀ ^ (m + K₀) := by
      have hsum_r₀_tail : Summable
          (fun m : ℕ ↦ (8 : ℝ) * ((m + K₀ + 1 : ℕ) : ℝ) ^ 2 * r₀ ^ (m + K₀)) := by
        simpa [Nat.add_assoc, Nat.add_comm K₀] using (summable_nat_add_iff K₀).mpr hsum_r₀
      by_cases hleK : K₀ + 1 ≤ KM
      · have hbij : ∑ k ∈ Finset.Icc (K₀ + 1) KM, (8 : ℝ) * (k : ℝ) ^ 2 * r₀ ^ (k - 1) =
            ∑ m ∈ Finset.range (KM - K₀),
              (8 : ℝ) * ((m + K₀ + 1 : ℕ) : ℝ) ^ 2 * r₀ ^ (m + K₀) := by
          refine Finset.sum_bij (fun k _ ↦ k - (K₀ + 1))
            (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
            (fun k₁ hk₁ k₂ hk₂ hEq ↦ by
              have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
            (fun m hm ↦ ⟨m + K₀ + 1, Finset.mem_Icc.mpr ⟨by omega,
              by have := Finset.mem_range.mp hm; omega⟩, by omega⟩)
            fun k hk ↦ ?_
          have := Finset.mem_Icc.mp hk
          rw [show k - (K₀ + 1) + K₀ + 1 = k by omega, show k - (K₀ + 1) + K₀ = k - 1 by omega]
        exact hbij ▸ hsum_r₀_tail.sum_le_tsum _ fun m _ ↦ by positivity
      · rw [Finset.Icc_eq_empty hleK, Finset.sum_empty]; exact tsum_nonneg fun m ↦ by positivity
    have hM2_lt : (M : ℝ) ^ 2 * r₀ ^ KM < ε / 4 := by
      have hd := hM₂_sq M hM₂
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    linarith
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [abs_lt.mp hd_head]

private lemma embeddingDimension_le_two_mul_frobeniusNat_add_one {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : S.embeddingDimension ≤ 2 * frobeniusNat S + 1 := by
  by_cases htop : S = ⊤
  · subst htop; simp
  · exact (embeddingDimension_le_two_mul_frobeniusNat htop hS).trans (by omega)

/-- For every `p ∈ (0, 1)`, `frobeniusNat` is integrable under
`unconstrainedErSemigroupMeasure p`. -/
theorem integrable_frobeniusNat_unconstrained {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Integrable (fun S : AddSubmonoid ℕ ↦ (frobeniusNat S : ℝ))
      (unconstrainedErSemigroupMeasure p) :=
  (integrable_and_tail_unconstrained measurable_frobeniusNat (fun _ _ ↦ by omega) hp).1

/-- For every `p ∈ (0, 1)`, `AddSubmonoid.numericalGenus` is integrable under
`unconstrainedErSemigroupMeasure p`. -/
theorem integrable_numericalGenus_unconstrained {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Integrable (fun S : AddSubmonoid ℕ ↦ (S.numericalGenus : ℝ))
      (unconstrainedErSemigroupMeasure p) :=
  (integrable_and_tail_unconstrained measurable_numericalGenus
    (fun S _ ↦ (numericalGenus_le_frobeniusNat S).trans (by omega)) hp).1

/-- For every `p ∈ (0, 1)`, `AddSubmonoid.embeddingDimension` is integrable under
`unconstrainedErSemigroupMeasure p`. -/
theorem integrable_embeddingDimension_unconstrained {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Integrable (fun S : AddSubmonoid ℕ ↦ (S.embeddingDimension : ℝ))
      (unconstrainedErSemigroupMeasure p) :=
  (integrable_and_tail_unconstrained measurable_embeddingDimension
    (fun _ hS ↦ embeddingDimension_le_two_mul_frobeniusNat_add_one hS) hp).1

/-- General `M → ∞` Frobenius expectation convergence along any sequence `p(M) → c ∈ (0, 1)`. -/
theorem tendsto_integral_frobeniusNat_erSemigroup_of_tendsto {p : ℕ → ℝ} {c : ℝ}
    (hc : c ∈ Set.Ioo 0 1) (hp : Tendsto p atTop (𝓝 c)) :
    Tendsto (fun M : ℕ ↦ ∫ S, (frobeniusNat S : ℝ) ∂erSemigroupMeasure M (p M)) atTop
      (𝓝 (∫ S, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure c)) :=
  tendsto_integral_invariant_of_tendsto measurable_frobeniusNat
    (fun _ _ hA ↦ frobeniusNat_closure_le_sq_of_subset_Icc hA) (fun _ _ ↦ by omega) hc hp

/-- General `M → ∞` genus expectation convergence along any sequence `p(M) → c ∈ (0, 1)`. -/
theorem tendsto_integral_numericalGenus_erSemigroup_of_tendsto {p : ℕ → ℝ} {c : ℝ}
    (hc : c ∈ Set.Ioo 0 1) (hp : Tendsto p atTop (𝓝 c)) :
    Tendsto (fun M : ℕ ↦ ∫ S, (S.numericalGenus : ℝ) ∂erSemigroupMeasure M (p M)) atTop
      (𝓝 (∫ S, (S.numericalGenus : ℝ) ∂unconstrainedErSemigroupMeasure c)) :=
  tendsto_integral_invariant_of_tendsto measurable_numericalGenus
    (fun _ _ hA ↦ numericalGenus_closure_le_sq_of_subset_Icc hA)
    (fun S _ ↦ (numericalGenus_le_frobeniusNat S).trans (by omega)) hc hp

/-- General `M → ∞` embedding-dimension expectation convergence along any `p(M) → c ∈ (0, 1)`. -/
theorem tendsto_integral_embeddingDimension_erSemigroup_of_tendsto {p : ℕ → ℝ} {c : ℝ}
    (hc : c ∈ Set.Ioo 0 1) (hp : Tendsto p atTop (𝓝 c)) :
    Tendsto (fun M : ℕ ↦ ∫ S, (S.embeddingDimension : ℝ) ∂erSemigroupMeasure M (p M)) atTop
      (𝓝 (∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure c)) :=
  tendsto_integral_invariant_of_tendsto measurable_embeddingDimension
    (fun M _ hA ↦ (embeddingDimension_closure_le_of_subset_Icc hA).trans
      (by rw [sq]; exact Nat.le_mul_self M))
    (fun _ hS ↦ embeddingDimension_le_two_mul_frobeniusNat_add_one hS) hc hp

/-- Infinite-cutoff Frobenius expectation identity: for constant `p ∈ (0, 1)`,
`lim_{M → ∞} E[F(S(M, p))] = E[F(S(p))]`. -/
theorem tendsto_integral_frobeniusNat_erSemigroup {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Tendsto (fun M : ℕ ↦ ∫ S, (frobeniusNat S : ℝ) ∂erSemigroupMeasure M p) atTop
      (𝓝 (∫ S, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p)) :=
  tendsto_integral_frobeniusNat_erSemigroup_of_tendsto hp tendsto_const_nhds

/-- Infinite-cutoff genus expectation identity: for constant `p ∈ (0, 1)`,
`lim_{M → ∞} E[g(S(M, p))] = E[g(S(p))]`. -/
theorem tendsto_integral_numericalGenus_erSemigroup {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Tendsto (fun M : ℕ ↦ ∫ S, (S.numericalGenus : ℝ) ∂erSemigroupMeasure M p) atTop
      (𝓝 (∫ S, (S.numericalGenus : ℝ) ∂unconstrainedErSemigroupMeasure p)) :=
  tendsto_integral_numericalGenus_erSemigroup_of_tendsto hp tendsto_const_nhds

/-- Infinite-cutoff embedding-dimension expectation identity: for constant `p ∈ (0, 1)`,
`lim_{M → ∞} E[e(S(M, p))] = E[e(S(p))]`. -/
theorem tendsto_integral_embeddingDimension_erSemigroup {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Tendsto (fun M : ℕ ↦ ∫ S, (S.embeddingDimension : ℝ) ∂erSemigroupMeasure M p) atTop
      (𝓝 (∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure p)) :=
  tendsto_integral_embeddingDimension_erSemigroup_of_tendsto hp tendsto_const_nhds

end Papers.arxiv_2411_13767
