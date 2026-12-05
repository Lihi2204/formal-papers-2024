module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianle Jiang, Yuhao Zhang, "Edge Arrival
   Online Matching: The Power of Free Disposal on Acyclic Graphs", arXiv:2410.21727,
   https://arxiv.org/abs/2410.21727. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21727.Rounding

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lossless Randomized Rounding on Forests

This module completes Section 3.2 of Jiang–Zhang (`arXiv:2410.21727`) by proving Lemma
`lem:rounding2` (`main.tex:318-329`): every `c`-competitive fractional online matching algorithm
on forests satisfying the isolated-edge (`x(e) = 1`) and non-trivial merge
(`x_t(u, v) ≤ (1 - x_{t-1}(u)) (1 - x_{t-1}(v))`) conditions rounds losslessly to a
`c`-competitive randomized integral algorithm.

## Main definitions

* `Papers.arxiv_2410_21727.matchMergeKernel`: non-trivial merge step kernel.
* `Papers.arxiv_2410_21727.matchTrivialMerge1Kernel`: merge of a 1-edge tree with a larger tree.
* `Papers.arxiv_2410_21727.matchTrivialMerge2Kernel`: merge of two 1-edge trees.
* `Papers.arxiv_2410_21727.roundForestAlg`: stepwise randomized rounding on forests.

## Main results

* `Papers.arxiv_2410_21727.prob_both_unmatched_of_factorizes`: independence of unmatched
  endpoints across distinct forest components.
* `Papers.arxiv_2410_21727.rounding_forest`: Lemma `lem:rounding2`.
-/

open scoped BigOperators ENNReal

public section

namespace Papers.arxiv_2410_21727

variable {V : Type*}

/-! ### Independence of endpoints in distinct forest components -/

section ForestIndependence

private theorem closedColoring_reachable {L : List (Sym2 V)} (u : V) :
    IsClosedColoring L
      (fun w ↦ by
        classical
        exact decide ((graphOfEdges L).Reachable u w)) := by
  rw [isClosedColoring_iff]
  intro a b hab
  by_cases ha : (graphOfEdges L).Reachable u a
  · have hb : (graphOfEdges L).Reachable u b := ha.trans hab.reachable
    simp [ha, hb]
  · have hb : ¬ (graphOfEdges L).Reachable u b := fun hb ↦ ha (hb.trans hab.symm.reachable)
    simp [ha, hb]

/-- Under component-wise factorization, two vertices in distinct components of `L` are unmatched
independently, with joint probability `(1 - x(u)) (1 - x(v))`. -/
theorem prob_both_unmatched_of_factorizes [DecidableEq V] {L : List (Sym2 V)}
    (hL : IsSimpleArrival L) {μ : PMF (Finset (Sym2 V))}
    (hM : ∀ M ∈ μ.support, IsEdgeMatching L M)
    (hfac : ComponentFactorizes L μ)
    {u v : V} (hnot : ¬ (graphOfEdges L).Reachable u v) :
    ∑ M ∈ L.toFinset.powerset,
        (if vertMatched M u = false ∧ vertMatched M v = false then (μ M).toReal else 0) =
      (1 - incidentSum L (edgeProb μ) u) * (1 - incidentSum L (edgeProb μ) v) := by
  let S : V → Bool := fun w ↦ by
    classical
    exact decide ((graphOfEdges L).Reachable u w)
  have hS : IsClosedColoring L S := closedColoring_reachable u
  have hSu : S u = true := by simp [S]
  have hSv : S v = false := by simp [S, hnot]
  have hsupp : ∀ M ∈ μ.support, M ⊆ L.toFinset := fun M hMs a ha ↦
    List.mem_toFinset.mpr ((hM M hMs).mem_edges a ha)
  set μT := μ.map (restrictSide S true)
  set μF := μ.map (restrictSide S false)
  set ET := restrictSide S true L.toFinset
  set EF := restrictSide S false L.toFinset
  have hsuppT : ∀ A ∈ μT.support, A ⊆ ET := by
    intro A hA; rw [PMF.mem_support_map_iff] at hA
    obtain ⟨M, hMs, rfl⟩ := hA; exact restrictSide_mono S true (hsupp M hMs)
  have hsuppF : ∀ B ∈ μF.support, B ⊆ EF := by
    intro B hB; rw [PMF.mem_support_map_iff] at hB
    obtain ⟨M, hMs, rfl⟩ := hB; exact restrictSide_mono S false (hsupp M hMs)
  have hsumT : ∑ A ∈ ET.powerset, (μT A).toReal = 1 := sum_powerset_pmf_eq_one hsuppT
  have hsumF : ∑ B ∈ EF.powerset, (μF B).toReal = 1 := sum_powerset_pmf_eq_one hsuppF
  have hAT : ∀ A ∈ ET.powerset, ∀ e ∈ A, ∀ w ∈ e.toFinset, S w = true := fun _ hA _ he ↦
    (mem_restrictSide_iff.mp (Finset.mem_powerset.mp hA he)).2
  have hBF : ∀ B ∈ EF.powerset, ∀ e ∈ B, ∀ w ∈ e.toFinset, S w = false := fun _ hB _ he ↦
    (mem_restrictSide_iff.mp (Finset.mem_powerset.mp hB he)).2
  have hfac_ab : ∀ A ∈ ET.powerset, ∀ B ∈ EF.powerset,
      (μ (A ∪ B)).toReal = (μT A).toReal * (μF B).toReal := fun A hA B hB ↦ by
    rw [componentFactorizes_iff.mp hfac S hS A B (hAT A hA) (hBF B hB), ENNReal.toReal_mul]
  have hsplit_uv :
      ∑ M ∈ L.toFinset.powerset,
          (if vertMatched M u = false ∧ vertMatched M v = false then (μ M).toReal else 0) =
        (∑ A ∈ ET.powerset, if vertMatched A u = false then (μT A).toReal else 0) *
        (∑ B ∈ EF.powerset, if vertMatched B v = false then (μF B).toReal else 0) := by
    rw [sum_powerset_split hL hS, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hvu := vertMatched_union_of_side S true hSu (hBF B hB) (M₁ := A)
    have hvv : vertMatched (A ∪ B) v = vertMatched B v := by
      rw [Finset.union_comm]; exact vertMatched_union_of_side S false hSv (hAT A hA)
    rw [hvu, hvv, hfac_ab A hA B hB]; cases vertMatched A u <;> cases vertMatched B v <;> simp
  have hu_eq :
      ∑ A ∈ ET.powerset, (if vertMatched A u = false then (μT A).toReal else 0) =
        1 - incidentSum L (edgeProb μ) u := by
    rw [← prob_vertMatched_false hM u, sum_powerset_split hL hS]
    have hrew : ∑ A ∈ ET.powerset, ∑ B ∈ EF.powerset,
          (if vertMatched (A ∪ B) u = false then (μ (A ∪ B)).toReal else 0) =
        (∑ A ∈ ET.powerset, if vertMatched A u = false then (μT A).toReal else 0) *
        (∑ B ∈ EF.powerset, (μF B).toReal) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun A hA ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B hB ↦ ?_
      rw [vertMatched_union_of_side S true hSu (hBF B hB), hfac_ab A hA B hB]
      cases vertMatched A u <;> simp
    rw [hrew, hsumF, mul_one]
  have hv_eq :
      ∑ B ∈ EF.powerset, (if vertMatched B v = false then (μF B).toReal else 0) =
        1 - incidentSum L (edgeProb μ) v := by
    rw [← prob_vertMatched_false hM v, sum_powerset_split hL hS]
    have hrew : ∑ A ∈ ET.powerset, ∑ B ∈ EF.powerset,
          (if vertMatched (A ∪ B) v = false then (μ (A ∪ B)).toReal else 0) =
        (∑ A ∈ ET.powerset, (μT A).toReal) *
        (∑ B ∈ EF.powerset, if vertMatched B v = false then (μF B).toReal else 0) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun A hA ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B hB ↦ ?_
      have hvv : vertMatched (A ∪ B) v = vertMatched B v := by
        rw [Finset.union_comm]; exact vertMatched_union_of_side S false hSv (hAT A hA)
      rw [hvv, hfac_ab A hA B hB]; cases vertMatched B v <;> simp
    rw [hrew, hsumT, one_mul]
  rw [hsplit_uv, hu_eq, hv_eq]

end ForestIndependence

/-! ### Non-trivial merge kernel -/

section NonTrivialMerge

/-- Matching step kernel for a non-trivial merging edge `e = s(u, v)` connecting two trees of
size at least 2. -/
noncomputable def matchMergeKernel [DecidableEq V] (e : Sym2 V) (u v : V) (μu μv γ : ℝ)
    (M : Finset (Sym2 V)) : PMF (Finset (Sym2 V)) :=
  if vertMatched M u || vertMatched M v then
    PMF.pure M
  else
    (coinPMF (safeDiv γ ((1 - μu) * (1 - μv)))).map (fun take ↦ if take then insert e M else M)

theorem matchMergeKernel_support_subset [DecidableEq V] (e : Sym2 V) (u v : V) (μu μv γ : ℝ)
    (M M' : Finset (Sym2 V)) (hM' : M' ∈ (matchMergeKernel e u v μu μv γ M).support) :
    M' ⊆ insert e M := by
  unfold matchMergeKernel at hM'
  cases hvm : (vertMatched M u || vertMatched M v)
  · simp only [hvm, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hM'
    obtain ⟨b, _, rfl⟩ := hM'
    cases b
    · exact Finset.subset_insert e M
    · exact Finset.Subset.rfl
  · simp only [hvm, ↓reduceIte, PMF.mem_support_pure_iff] at hM'
    rw [hM']; exact Finset.subset_insert e M

theorem matchMergeKernel_support_matching [DecidableEq V] {L : List (Sym2 V)}
    {e : Sym2 V} {u v : V} (heq : e = s(u, v)) (huv : u ≠ v) (μu μv γ : ℝ)
    {M M' : Finset (Sym2 V)} (hM : IsEdgeMatching L M)
    (hM' : M' ∈ (matchMergeKernel e u v μu μv γ M).support) :
    IsEdgeMatching (L ++ [e]) M' := by
  subst heq
  unfold matchMergeKernel at hM'
  cases hvm : (vertMatched M u || vertMatched M v)
  · simp only [hvm, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hM'
    have hvm' := Bool.or_eq_false_iff.mp hvm
    obtain ⟨b, _, rfl⟩ := hM'
    cases b
    · exact hM.mono fun _ he ↦ List.mem_append_left _ he
    · exact isEdgeMatching_insert hM huv hvm'.1 hvm'.2
  · simp only [hvm, ↓reduceIte, PMF.mem_support_pure_iff] at hM'
    rw [hM']; exact hM.mono fun _ he ↦ List.mem_append_left _ he

theorem edgeProb_matchMergeKernel_old [DecidableEq V] {L : List (Sym2 V)}
    {μ : PMF (Finset (Sym2 V))} (hM : ∀ M ∈ μ.support, IsEdgeMatching L M)
    {e e' : Sym2 V} (hne : e' ≠ e) (u v : V) (μu μv γ : ℝ) :
    edgeProb (μ.bind (matchMergeKernel e u v μu μv γ)) e' = edgeProb μ e' := by
  have hsupp : ∀ M ∈ μ.support, M ⊆ L.toFinset := fun M hMs a ha ↦
    List.mem_toFinset.mpr ((hM M hMs).mem_edges a ha)
  rw [edgeProb_bind_eq_sum hsupp, edgeProb_eq_sum_powerset hsupp]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have h1 : edgeProb (matchMergeKernel e u v μu μv γ M) e' = if e' ∈ M then 1 else 0 := by
    unfold matchMergeKernel
    cases hvm : (vertMatched M u || vertMatched M v)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [edgeProb_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply]
      by_cases he' : e' ∈ M
      · have hpre : (fun take : Bool ↦ if take then insert e M else M) ⁻¹'
            {M' | e' ∈ M'} = Set.univ := by
          ext b; cases b <;> simp [he']
        rw [hpre, PMF.toOuterMeasure_apply, Set.indicator_univ, (coinPMF _).tsum_coe]; simp [he']
      · have hpre : (fun take : Bool ↦ if take then insert e M else M) ⁻¹'
            {M' | e' ∈ M'} = ∅ := by
          ext b; cases b <;> simp [he', hne]
        rw [hpre]; simp [he']
    · simp only [↓reduceIte]
      exact edgeProb_pure M e'
  rw [h1]; by_cases hm : e' ∈ M <;> simp [hm]

theorem edgeProb_matchMergeKernel_new [DecidableEq V] {L : List (Sym2 V)}
    (hL : IsSimpleArrival L) {μ : PMF (Finset (Sym2 V))}
    (hM : ∀ M ∈ μ.support, IsEdgeMatching L M) (hfac : ComponentFactorizes L μ)
    {e : Sym2 V} {u v : V} (heq : e = s(u, v))
    (hnot : ¬ (graphOfEdges L).Reachable u v) (he_notL : e ∉ L)
    {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hprod : γ ≤ (1 - incidentSum L (edgeProb μ) u) * (1 - incidentSum L (edgeProb μ) v)) :
    edgeProb (μ.bind (matchMergeKernel e u v
      (incidentSum L (edgeProb μ) u) (incidentSum L (edgeProb μ) v) γ)) e = γ := by
  subst heq
  have hsupp : ∀ M ∈ μ.support, M ⊆ L.toFinset := fun M hMs a ha ↦
    List.mem_toFinset.mpr ((hM M hMs).mem_edges a ha)
  set μu := incidentSum L (edgeProb μ) u
  set μv := incidentSum L (edgeProb μ) v
  have hmu_le : μu ≤ 1 := (isFractionalMatching_edgeProb hM).incident_le_one u
  have hmv_le : μv ≤ 1 := (isFractionalMatching_edgeProb hM).incident_le_one v
  have hd_nn : 0 ≤ (1 - μu) * (1 - μv) := mul_nonneg (by linarith) (by linarith)
  set p := safeDiv γ ((1 - μu) * (1 - μv))
  have hp0 : 0 ≤ p := safeDiv_nonneg hγ0 hd_nn
  have hp1 : p ≤ 1 := safeDiv_le_one hd_nn hprod
  rw [edgeProb_bind_eq_sum hsupp]
  have hterm : ∑ M ∈ L.toFinset.powerset,
      (μ M).toReal * edgeProb (matchMergeKernel s(u, v) u v μu μv γ M) s(u, v) =
      p * ∑ M ∈ L.toFinset.powerset,
        if vertMatched M u = false ∧ vertMatched M v = false then (μ M).toReal else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    by_cases hMs : M ∈ μ.support
    · have hnotM : s(u, v) ∉ M := fun hm ↦ he_notL ((hM M hMs).mem_edges _ hm)
      unfold matchMergeKernel
      cases huM : vertMatched M u <;> cases hvM : vertMatched M v
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, and_self]
        rw [edgeProb_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply]
        have hpre : (fun take : Bool ↦ if take then insert s(u, v) M else M) ⁻¹'
            {M' | s(u, v) ∈ M'} = {true} := by
          ext b; cases b <;> simp [hnotM]
        rw [hpre, PMF.toOuterMeasure_apply_singleton, coinPMF_true_toReal hp0 hp1]
        ring
      · simp only [Bool.false_or, ↓reduceIte, Bool.true_eq_false, and_false, mul_zero]
        rw [edgeProb_pure]; simp [hnotM]
      · simp only [Bool.true_or, ↓reduceIte, Bool.true_eq_false, false_and, mul_zero]
        rw [edgeProb_pure]; simp [hnotM]
      · simp only [Bool.true_or, ↓reduceIte, Bool.true_eq_false, and_self, mul_zero]
        rw [edgeProb_pure]; simp [hnotM]
    · have h0 : μ M = 0 := by
        by_contra hne; exact hMs ((μ.mem_support_iff M).mpr hne)
      simp [h0]
  rw [hterm, prob_both_unmatched_of_factorizes hL hM hfac hnot]
  exact safeDiv_mul_cancel hγ0 hprod

theorem componentFactorizes_matchMerge [DecidableEq V]
    {L : List (Sym2 V)} (hL : IsSimpleArrival L)
    {μ : PMF (Finset (Sym2 V))} (hsupp : ∀ M ∈ μ.support, M ⊆ L.toFinset)
    (hfac : ComponentFactorizes L μ)
    {e : Sym2 V} {u v : V} (heq : e = s(u, v)) (huv : u ≠ v) (μu μv γ : ℝ) :
    ComponentFactorizes (L ++ [e]) (μ.bind (matchMergeKernel e u v μu μv γ)) := by
  subst heq
  refine componentFactorizes_of_local_kernel hL hsupp hfac fun S hSL' ↦ ?_
  obtain ⟨hSL, hSuv⟩ := local_action_insert_kernel huv S hSL'
  refine ⟨hSL, ?_⟩
  cases hSu : S u
  · right
    have hSv : S v = false := hSuv.symm.trans hSu
    intro M₁ M₂ _ _ h1T h2F
    have hvu : vertMatched (M₁ ∪ M₂) u = vertMatched M₂ u := by
      rw [Finset.union_comm]; exact vertMatched_union_of_side S false hSu h1T
    have hvv : vertMatched (M₁ ∪ M₂) v = vertMatched M₂ v := by
      rw [Finset.union_comm]; exact vertMatched_union_of_side S false hSv h1T
    refine ⟨?_, fun A hA a ha z hz ↦ ?_⟩
    · unfold matchMergeKernel
      rw [hvu, hvv]
      cases hvm : (vertMatched M₂ u || vertMatched M₂ v)
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_comp]
        congr 1; funext b; cases b
        · rfl
        · simp [Finset.union_insert]
      · simp only [↓reduceIte, PMF.pure_map]
    · rcases Finset.mem_insert.mp (matchMergeKernel_support_subset _ _ _ _ _ _ M₂ A hA ha)
        with rfl | ha2
      · rw [Sym2.mem_toFinset, Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
      · exact h2F a ha2 z hz
  · left
    have hSv : S v = true := hSuv.symm.trans hSu
    intro M₁ M₂ _ _ h1T h2F
    have hvu : vertMatched (M₁ ∪ M₂) u = vertMatched M₁ u :=
      vertMatched_union_of_side S true hSu h2F
    have hvv : vertMatched (M₁ ∪ M₂) v = vertMatched M₁ v :=
      vertMatched_union_of_side S true hSv h2F
    refine ⟨?_, fun A hA a ha z hz ↦ ?_⟩
    · unfold matchMergeKernel
      rw [hvu, hvv]
      cases hvm : (vertMatched M₁ u || vertMatched M₁ v)
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_comp]
        congr 1; funext b; cases b
        · rfl
        · simp [Finset.insert_union]
      · simp only [↓reduceIte, PMF.pure_map]
    · rcases Finset.mem_insert.mp (matchMergeKernel_support_subset _ _ _ _ _ _ M₁ A hA ha)
        with rfl | ha1
      · rw [Sym2.mem_toFinset, Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
      · exact h1T a ha1 z hz

end NonTrivialMerge

/-! ### Trivial merge kernels (involving one or two 1-edge trees) -/

section TrivialMerges

/-- Merge kernel when `e = s(u, v)` connects an isolated edge `e₁` (containing `u`, currently
matched with probability 1) to a non-isolated vertex `v`. -/
noncomputable def matchTrivialMerge1Kernel [DecidableEq V] (e e₁ : Sym2 V) (v : V)
    (μv γ lam₁ : ℝ) (M : Finset (Sym2 V)) : PMF (Finset (Sym2 V)) :=
  if vertMatched M v then
    (coinPMF (safeDiv lam₁ (1 - γ))).map (fun keep ↦ if keep then M else M.erase e₁)
  else
    (coinPMF (safeDiv γ (1 - μv))).bind fun take ↦
      if take then PMF.pure (insert e (M.erase e₁))
      else (coinPMF (safeDiv lam₁ (1 - γ))).map (fun keep ↦ if keep then M else M.erase e₁)

theorem matchTrivialMerge1Kernel_support_subset [DecidableEq V] (e e₁ : Sym2 V) (v : V)
    (μv γ lam₁ : ℝ) (M M' : Finset (Sym2 V))
    (hM' : M' ∈ (matchTrivialMerge1Kernel e e₁ v μv γ lam₁ M).support) :
    M' ⊆ insert e M := by
  unfold matchTrivialMerge1Kernel at hM'
  cases hvv : vertMatched M v
  · simp only [hvv, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_bind_iff] at hM'
    obtain ⟨take, _, htake⟩ := hM'
    cases take
    · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at htake
      obtain ⟨keep, _, rfl⟩ := htake
      cases keep
      · exact (Finset.erase_subset e₁ M).trans (Finset.subset_insert e M)
      · exact Finset.subset_insert e M
    · simp only [↓reduceIte, PMF.mem_support_pure_iff] at htake
      rw [htake]; exact Finset.insert_subset_insert e (Finset.erase_subset e₁ M)
  · simp only [hvv, ↓reduceIte, PMF.mem_support_map_iff] at hM'
    obtain ⟨keep, _, rfl⟩ := hM'
    cases keep
    · exact (Finset.erase_subset e₁ M).trans (Finset.subset_insert e M)
    · exact Finset.subset_insert e M

theorem matchTrivialMerge1Kernel_support_matching [DecidableEq V] {L : List (Sym2 V)}
    {e e₁ : Sym2 V} {u v : V} (heq : e = s(u, v)) (huv : u ≠ v)
    (hu₁ : u ∈ e₁) (hiso₁ : IsIsolatedEdge L e₁) (μv γ lam₁ : ℝ)
    {M M' : Finset (Sym2 V)} (hM : IsEdgeMatching L M)
    (hM' : M' ∈ (matchTrivialMerge1Kernel e e₁ v μv γ lam₁ M).support) :
    IsEdgeMatching (L ++ [e]) M' := by
  subst heq
  unfold matchTrivialMerge1Kernel at hM'
  cases hvv : vertMatched M v
  · simp only [hvv, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_bind_iff] at hM'
    obtain ⟨take, _, htake⟩ := hM'
    cases take
    · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at htake
      obtain ⟨keep, _, rfl⟩ := htake
      cases keep
      · exact (hM.subset (Finset.erase_subset e₁ M)).mono fun _ ha ↦ List.mem_append_left _ ha
      · exact hM.mono fun _ ha ↦ List.mem_append_left _ ha
    · simp only [↓reduceIte, PMF.mem_support_pure_iff] at htake
      rw [htake]
      have hMe : IsEdgeMatching L (M.erase e₁) := hM.subset (Finset.erase_subset e₁ M)
      have hu_un : vertMatched (M.erase e₁) u = false := by
        rw [vertMatched_eq_false_iff]
        intro a ha hua
        have hne : a ≠ e₁ := (Finset.mem_erase.mp ha).1
        have haL : a ∈ L := hM.mem_edges a (Finset.mem_erase.mp ha).2
        exact hiso₁.disjoint_other a haL hne u hu₁ hua
      have hv_un : vertMatched (M.erase e₁) v = false := by
        rw [vertMatched_eq_false_iff]
        intro a ha hva
        exact vertMatched_eq_false_iff.mp hvv a (Finset.mem_erase.mp ha).2 hva
      exact isEdgeMatching_insert hMe huv hu_un hv_un
  · simp only [hvv, ↓reduceIte, PMF.mem_support_map_iff] at hM'
    obtain ⟨keep, _, rfl⟩ := hM'
    cases keep
    · exact (hM.subset (Finset.erase_subset e₁ M)).mono fun _ ha ↦ List.mem_append_left _ ha
    · exact hM.mono fun _ ha ↦ List.mem_append_left _ ha

private theorem edgeProb_keepMap_self [DecidableEq V] (e₁ : Sym2 V) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {M : Finset (Sym2 V)} (he₁ : e₁ ∈ M) :
    edgeProb ((coinPMF q).map (fun keep : Bool ↦ if keep then M else M.erase e₁)) e₁ = q := by
  rw [edgeProb_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply]
  have hpre : (fun keep : Bool ↦ if keep then M else M.erase e₁) ⁻¹' {M' | e₁ ∈ M'} = {true} := by
    ext b; cases b <;> simp [he₁]
  rw [hpre, PMF.toOuterMeasure_apply_singleton, coinPMF_true_toReal hq0 hq1]

private theorem edgeProb_keepMap_other [DecidableEq V] {e₁ e' : Sym2 V} (hne : e' ≠ e₁)
    (q : ℝ) (M : Finset (Sym2 V)) :
    edgeProb ((coinPMF q).map (fun keep : Bool ↦ if keep then M else M.erase e₁)) e' =
      if e' ∈ M then 1 else 0 := by
  rw [edgeProb_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply]
  by_cases hm : e' ∈ M
  · have hpre : (fun keep : Bool ↦ if keep then M else M.erase e₁) ⁻¹' {M' | e' ∈ M'} =
        Set.univ := by
      ext b; cases b <;> simp [hm, hne]
    rw [hpre, PMF.toOuterMeasure_apply, Set.indicator_univ, (coinPMF q).tsum_coe]; simp [hm]
  · have hpre : (fun keep : Bool ↦ if keep then M else M.erase e₁) ⁻¹' {M' | e' ∈ M'} = ∅ := by
      ext b; cases b <;> simp [hm]
    rw [hpre]; simp [hm]

private theorem edgeProb_bind_coinPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : Bool → PMF (Finset (Sym2 V))) (e : Sym2 V) :
    edgeProb ((coinPMF p).bind f) e = p * edgeProb (f true) e + (1 - p) * edgeProb (f false) e := by
  rw [edgeProb_eq_toOuterMeasure, PMF.toOuterMeasure_bind_apply, tsum_fintype, Fintype.sum_bool]
  rw [ENNReal.toReal_add
    (ENNReal.mul_ne_top ((coinPMF p).apply_ne_top true)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _))
    (ENNReal.mul_ne_top ((coinPMF p).apply_ne_top false)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _))]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, coinPMF_true_toReal hp0 hp1,
    coinPMF_false_toReal hp0 hp1, edgeProb_eq_toOuterMeasure, edgeProb_eq_toOuterMeasure]

theorem edgeProb_matchTrivialMerge1Kernel_old [DecidableEq V] {L : List (Sym2 V)}
    {μ : PMF (Finset (Sym2 V))} (hM : ∀ M ∈ μ.support, IsEdgeMatching L M)
    {e e₁ e' : Sym2 V} (hne : e' ≠ e) (hne₁ : e' ≠ e₁) (v : V)
    {μv γ lam₁ : ℝ} (hγ0 : 0 ≤ γ) (hμv : μv + γ ≤ 1) :
    edgeProb (μ.bind (matchTrivialMerge1Kernel e e₁ v μv γ lam₁)) e' = edgeProb μ e' := by
  have hsupp : ∀ M ∈ μ.support, M ⊆ L.toFinset := fun M hMs a ha ↦
    List.mem_toFinset.mpr ((hM M hMs).mem_edges a ha)
  have h1sub : 0 ≤ 1 - μv := by linarith
  have hp0 : 0 ≤ safeDiv γ (1 - μv) := safeDiv_nonneg hγ0 h1sub
  have hp1 : safeDiv γ (1 - μv) ≤ 1 := safeDiv_le_one h1sub (by linarith)
  rw [edgeProb_bind_eq_sum hsupp, edgeProb_eq_sum_powerset hsupp]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have h1 : edgeProb (matchTrivialMerge1Kernel e e₁ v μv γ lam₁ M) e' =
      if e' ∈ M then 1 else 0 := by
    unfold matchTrivialMerge1Kernel
    cases hvv : vertMatched M v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [edgeProb_bind_coinPMF _ hp0 hp1]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [edgeProb_pure, edgeProb_keepMap_other hne₁]
      by_cases hm : e' ∈ M
      · simp [hm, hne, hne₁]
      · simp [hm, hne]
    · simp only [↓reduceIte]
      exact edgeProb_keepMap_other hne₁ _ M
  rw [h1]; by_cases hm : e' ∈ M <;> simp [hm]

theorem edgeProb_matchTrivialMerge1Kernel_new [DecidableEq V] {L : List (Sym2 V)}
    {μ : PMF (Finset (Sym2 V))} (hM : ∀ M ∈ μ.support, IsEdgeMatching L M)
    {e e₁ : Sym2 V} (he_notL : e ∉ L) (hne : e ≠ e₁) (v : V)
    {γ lam₁ : ℝ} (hγ0 : 0 ≤ γ) (hfeas_v : incidentSum L (edgeProb μ) v + γ ≤ 1) :
    edgeProb (μ.bind (matchTrivialMerge1Kernel e e₁ v (incidentSum L (edgeProb μ) v) γ lam₁)) e =
      γ := by
  have hsupp : ∀ M ∈ μ.support, M ⊆ L.toFinset := fun M hMs a ha ↦
    List.mem_toFinset.mpr ((hM M hMs).mem_edges a ha)
  set μv := incidentSum L (edgeProb μ) v
  have h1sub : 0 ≤ 1 - μv := by linarith
  set p := safeDiv γ (1 - μv)
  have hp0 : 0 ≤ p := safeDiv_nonneg hγ0 h1sub
  have hp1 : p ≤ 1 := safeDiv_le_one h1sub (by linarith)
  rw [edgeProb_bind_eq_sum hsupp]
  have hterm : ∑ M ∈ L.toFinset.powerset,
      (μ M).toReal * edgeProb (matchTrivialMerge1Kernel e e₁ v μv γ lam₁ M) e =
      p * ∑ M ∈ L.toFinset.powerset, if vertMatched M v = false then (μ M).toReal else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    by_cases hMs : M ∈ μ.support
    · have hnotM : e ∉ M := fun hm ↦ he_notL ((hM M hMs).mem_edges _ hm)
      unfold matchTrivialMerge1Kernel
      cases hvv : vertMatched M v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [edgeProb_bind_coinPMF _ hp0 hp1]
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [edgeProb_pure, edgeProb_keepMap_other hne]
        simp [hnotM, mul_comm]
      · simp only [↓reduceIte, Bool.true_eq_false, mul_zero]
        rw [edgeProb_keepMap_other hne]
        simp [hnotM]
    · have h0 : μ M = 0 := by
        by_contra hne'; exact hMs ((μ.mem_support_iff M).mpr hne')
      simp [h0]
  rw [hterm, prob_vertMatched_false hM v]
  exact safeDiv_mul_cancel hγ0 (by linarith)

theorem edgeProb_matchTrivialMerge1Kernel_iso [DecidableEq V] {L : List (Sym2 V)}
    {μ : PMF (Finset (Sym2 V))} (hM : ∀ M ∈ μ.support, IsEdgeMatching L M)
    {e e₁ : Sym2 V} (hne : e ≠ e₁) (he₁_one : edgeProb μ e₁ = 1) (v : V)
    {γ lam₁ : ℝ} (hγ0 : 0 ≤ γ) (hlam₁0 : 0 ≤ lam₁)
    (hfeas_v : incidentSum L (edgeProb μ) v + γ ≤ 1) (hfeas_u : lam₁ + γ ≤ 1) :
    edgeProb (μ.bind (matchTrivialMerge1Kernel e e₁ v (incidentSum L (edgeProb μ) v) γ lam₁)) e₁ =
      lam₁ := by
  have hsupp : ∀ M ∈ μ.support, M ⊆ L.toFinset := fun M hMs a ha ↦
    List.mem_toFinset.mpr ((hM M hMs).mem_edges a ha)
  have he₁_supp : ∀ M ∈ μ.support, e₁ ∈ M := mem_support_of_edgeProb_eq_one hsupp he₁_one
  set μv := incidentSum L (edgeProb μ) v
  have h1sub : 0 ≤ 1 - μv := by linarith
  set p := safeDiv γ (1 - μv)
  have hp0 : 0 ≤ p := safeDiv_nonneg hγ0 h1sub
  have hp1 : p ≤ 1 := safeDiv_le_one h1sub (by linarith)
  have h1γ : 0 ≤ 1 - γ := by linarith
  set q := safeDiv lam₁ (1 - γ)
  have hq0 : 0 ≤ q := safeDiv_nonneg hlam₁0 h1γ
  have hq1 : q ≤ 1 := safeDiv_le_one h1γ (by linarith)
  rw [edgeProb_bind_eq_sum hsupp]
  have hterm : ∑ M ∈ L.toFinset.powerset,
      (μ M).toReal * edgeProb (matchTrivialMerge1Kernel e e₁ v μv γ lam₁ M) e₁ =
      q * ((∑ M ∈ L.toFinset.powerset, if vertMatched M v = true then (μ M).toReal else 0) +
        (1 - p) * (∑ M ∈ L.toFinset.powerset,
          if vertMatched M v = false then (μ M).toReal else 0)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    by_cases hMs : M ∈ μ.support
    · have he₁M : e₁ ∈ M := he₁_supp M hMs
      unfold matchTrivialMerge1Kernel
      cases hvv : vertMatched M v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [edgeProb_bind_coinPMF _ hp0 hp1]
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [edgeProb_pure, edgeProb_keepMap_self e₁ hq0 hq1 he₁M]
        have hnot_er : e₁ ∉ insert e (M.erase e₁) := by simp [hne.symm]
        simp [hnot_er]; ring
      · simp only [↓reduceIte, Bool.true_eq_false]
        rw [edgeProb_keepMap_self e₁ hq0 hq1 he₁M]; ring
    · have h0 : μ M = 0 := by
        by_contra hne'; exact hMs ((μ.mem_support_iff M).mpr hne')
      simp [h0]
  rw [hterm, prob_vertMatched_true hM v, prob_vertMatched_false hM v]
  have hp_mul : p * (1 - μv) = γ := safeDiv_mul_cancel hγ0 (by linarith)
  have hinner : μv + (1 - p) * (1 - μv) = 1 - γ := by linarith
  rw [hinner, mul_comm q (1 - γ)]
  exact (mul_comm (1 - γ) q).trans (safeDiv_mul_cancel hlam₁0 (by linarith))

private theorem closedColoring_same_on_edge {L : List (Sym2 V)} {S : V → Bool}
    (hL : IsSimpleArrival L) (hS : IsClosedColoring L S)
    {a : Sym2 V} (ha : a ∈ L) {u w : V} (hu : u ∈ a) (hw : w ∈ a) :
    S w = S u := by
  classical
  rcases side_of_mem_closed hL hS ha with hT | hF
  · rw [hT w (Sym2.mem_toFinset.mpr hw), hT u (Sym2.mem_toFinset.mpr hu)]
  · rw [hF w (Sym2.mem_toFinset.mpr hw), hF u (Sym2.mem_toFinset.mpr hu)]

private theorem erase_union_left [DecidableEq V] {M₁ M₂ : Finset (Sym2 V)} {e : Sym2 V}
    (hnot2 : e ∉ M₂) : (M₁ ∪ M₂).erase e = M₁.erase e ∪ M₂ := by
  ext a; simp only [Finset.mem_erase, Finset.mem_union]
  constructor
  · rintro ⟨hne, h1 | h2⟩
    · exact Or.inl ⟨hne, h1⟩
    · exact Or.inr h2
  · rintro (⟨hne, h1⟩ | h2)
    · exact ⟨hne, Or.inl h1⟩
    · exact ⟨fun h ↦ hnot2 (h ▸ h2), Or.inr h2⟩

private theorem erase_union_right [DecidableEq V] {M₁ M₂ : Finset (Sym2 V)} {e : Sym2 V}
    (hnot1 : e ∉ M₁) : (M₁ ∪ M₂).erase e = M₁ ∪ M₂.erase e := by
  rw [Finset.union_comm, erase_union_left hnot1, Finset.union_comm]

theorem componentFactorizes_matchTrivialMerge1 [DecidableEq V]
    {L : List (Sym2 V)} (hL : IsSimpleArrival L)
    {μ : PMF (Finset (Sym2 V))} (hsupp : ∀ M ∈ μ.support, M ⊆ L.toFinset)
    (hfac : ComponentFactorizes L μ)
    {e e₁ : Sym2 V} {u v : V} (heq : e = s(u, v)) (huv : u ≠ v)
    (hu₁ : u ∈ e₁) (he₁L : e₁ ∈ L) (μv γ lam₁ : ℝ) :
    ComponentFactorizes (L ++ [e]) (μ.bind (matchTrivialMerge1Kernel e e₁ v μv γ lam₁)) := by
  subst heq
  refine componentFactorizes_of_local_kernel hL hsupp hfac fun S hSL' ↦ ?_
  obtain ⟨hSL, hSuv⟩ := local_action_insert_kernel huv S hSL'
  refine ⟨hSL, ?_⟩
  have he₁_col : ∀ w ∈ e₁.toFinset, S w = S u := fun w hw ↦
    closedColoring_same_on_edge hL hSL he₁L hu₁ (Sym2.mem_toFinset.mp hw)
  cases hSu : S u
  · right
    have hSv : S v = false := hSuv.symm.trans hSu
    intro M₁ M₂ _ _ h1T h2F
    have hnot1 : e₁ ∉ M₁ := by
      intro hm
      have hT := h1T e₁ hm u (Sym2.mem_toFinset.mpr hu₁)
      rw [hSu] at hT; exact Bool.noConfusion hT
    have hvv : vertMatched (M₁ ∪ M₂) v = vertMatched M₂ v := by
      rw [Finset.union_comm]; exact vertMatched_union_of_side S false hSv h1T
    refine ⟨?_, fun A hA a ha z hz ↦ ?_⟩
    · unfold matchTrivialMerge1Kernel
      rw [hvv]
      cases vertMatched M₂ v
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_bind]
        congr 1; funext take; cases take
        · simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_comp]
          congr 1; funext keep; cases keep
          · simp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte]
            exact erase_union_right hnot1
          · rfl
        · simp only [↓reduceIte, PMF.pure_map]
          rw [erase_union_right hnot1, Finset.union_insert]
      · simp only [↓reduceIte, PMF.map_comp]
        congr 1; funext keep; cases keep
        · simp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte]
          exact erase_union_right hnot1
        · rfl
    · rcases Finset.mem_insert.mp
        (matchTrivialMerge1Kernel_support_subset _ _ _ _ _ _ M₂ A hA ha) with rfl | ha2
      · rw [Sym2.mem_toFinset, Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
      · exact h2F a ha2 z hz
  · left
    have hSv : S v = true := hSuv.symm.trans hSu
    intro M₁ M₂ _ _ h1T h2F
    have hnot2 : e₁ ∉ M₂ := by
      intro hm
      have hF := h2F e₁ hm u (Sym2.mem_toFinset.mpr hu₁)
      rw [hSu] at hF; exact Bool.noConfusion hF
    have hvv : vertMatched (M₁ ∪ M₂) v = vertMatched M₁ v :=
      vertMatched_union_of_side S true hSv h2F
    refine ⟨?_, fun A hA a ha z hz ↦ ?_⟩
    · unfold matchTrivialMerge1Kernel
      rw [hvv]
      cases vertMatched M₁ v
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_bind]
        congr 1; funext take; cases take
        · simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_comp]
          congr 1; funext keep; cases keep
          · simp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte]
            exact erase_union_left hnot2
          · rfl
        · simp only [↓reduceIte, PMF.pure_map]
          rw [erase_union_left hnot2, Finset.insert_union]
      · simp only [↓reduceIte, PMF.map_comp]
        congr 1; funext keep; cases keep
        · simp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte]
          exact erase_union_left hnot2
        · rfl
    · rcases Finset.mem_insert.mp
        (matchTrivialMerge1Kernel_support_subset _ _ _ _ _ _ M₁ A hA ha) with rfl | ha1
      · rw [Sym2.mem_toFinset, Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
      · exact h1T a ha1 z hz

/-- Merge kernel when `e = s(u, v)` connects two isolated edges `e₁` (containing `u`) and `e₂`
(containing `v`), both currently matched with probability 1. -/
noncomputable def matchTrivialMerge2Kernel [DecidableEq V] (e e₁ e₂ : Sym2 V)
    (γ lam₁ lam₂ : ℝ) (M : Finset (Sym2 V)) : PMF (Finset (Sym2 V)) :=
  (coinPMF γ).bind fun take ↦
    if take then PMF.pure (insert e ((M.erase e₁).erase e₂))
    else (coinPMF (safeDiv lam₁ (1 - γ))).bind fun k₁ ↦
      (coinPMF (safeDiv lam₂ (1 - γ))).map fun k₂ ↦
        let M₁ := if k₁ then M else M.erase e₁
        if k₂ then M₁ else M₁.erase e₂

theorem matchTrivialMerge2Kernel_support_subset [DecidableEq V] (e e₁ e₂ : Sym2 V)
    (γ lam₁ lam₂ : ℝ) (M M' : Finset (Sym2 V))
    (hM' : M' ∈ (matchTrivialMerge2Kernel e e₁ e₂ γ lam₁ lam₂ M).support) :
    M' ⊆ insert e M := by
  unfold matchTrivialMerge2Kernel at hM'
  rw [PMF.mem_support_bind_iff] at hM'
  obtain ⟨take, _, htake⟩ := hM'
  cases take
  · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_bind_iff] at htake
    obtain ⟨k₁, _, hk₁⟩ := htake
    rw [PMF.mem_support_map_iff] at hk₁
    obtain ⟨k₂, _, rfl⟩ := hk₁
    cases k₁ <;> cases k₂
    · exact ((Finset.erase_subset e₂ _).trans (Finset.erase_subset e₁ M)).trans
        (Finset.subset_insert e M)
    · exact (Finset.erase_subset e₁ M).trans (Finset.subset_insert e M)
    · exact (Finset.erase_subset e₂ M).trans (Finset.subset_insert e M)
    · exact Finset.subset_insert e M
  · simp only [↓reduceIte, PMF.mem_support_pure_iff] at htake
    rw [htake]
    exact Finset.insert_subset_insert e
      ((Finset.erase_subset e₂ _).trans (Finset.erase_subset e₁ M))

theorem matchTrivialMerge2Kernel_support_matching [DecidableEq V] {L : List (Sym2 V)}
    {e e₁ e₂ : Sym2 V} {u v : V} (heq : e = s(u, v)) (huv : u ≠ v)
    (hu₁ : u ∈ e₁) (hv₂ : v ∈ e₂)
    (hiso₁ : IsIsolatedEdge L e₁) (hiso₂ : IsIsolatedEdge L e₂)
    (γ lam₁ lam₂ : ℝ) {M M' : Finset (Sym2 V)} (hM : IsEdgeMatching L M)
    (hM' : M' ∈ (matchTrivialMerge2Kernel e e₁ e₂ γ lam₁ lam₂ M).support) :
    IsEdgeMatching (L ++ [e]) M' := by
  subst heq
  unfold matchTrivialMerge2Kernel at hM'
  rw [PMF.mem_support_bind_iff] at hM'
  obtain ⟨take, _, htake⟩ := hM'
  cases take
  · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_bind_iff] at htake
    obtain ⟨k₁, _, hk₁⟩ := htake
    rw [PMF.mem_support_map_iff] at hk₁
    obtain ⟨k₂, _, rfl⟩ := hk₁
    have hsub : (if k₂ then (if k₁ then M else M.erase e₁)
        else (if k₁ then M else M.erase e₁).erase e₂) ⊆ M := by
      cases k₁ <;> cases k₂
      · exact (Finset.erase_subset e₂ _).trans (Finset.erase_subset e₁ M)
      · exact Finset.erase_subset e₁ M
      · exact Finset.erase_subset e₂ M
      · exact Finset.Subset.rfl
    exact (hM.subset hsub).mono fun _ ha ↦ List.mem_append_left _ ha
  · simp only [↓reduceIte, PMF.mem_support_pure_iff] at htake
    rw [htake]
    have hsub : (M.erase e₁).erase e₂ ⊆ M :=
      (Finset.erase_subset e₂ _).trans (Finset.erase_subset e₁ M)
    have hMe : IsEdgeMatching L ((M.erase e₁).erase e₂) := hM.subset hsub
    have hu_un : vertMatched ((M.erase e₁).erase e₂) u = false := by
      rw [vertMatched_eq_false_iff]
      intro a ha hua
      have ha1 := (Finset.mem_erase.mp ha).2
      exact hiso₁.disjoint_other a (hM.mem_edges a (Finset.mem_erase.mp ha1).2)
        (Finset.mem_erase.mp ha1).1 u hu₁ hua
    have hv_un : vertMatched ((M.erase e₁).erase e₂) v = false := by
      rw [vertMatched_eq_false_iff]
      intro a ha hva
      exact hiso₂.disjoint_other a (hM.mem_edges a (hsub ha))
        (Finset.mem_erase.mp ha).1 v hv₂ hva
    exact isEdgeMatching_insert hMe huv hu_un hv_un

private theorem edgeProb_doubleKeep_eq [DecidableEq V] {e₁ e₂ : Sym2 V} (hne12 : e₁ ≠ e₂)
    {q₁ q₂ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1)
    (M : Finset (Sym2 V)) (e' : Sym2 V) :
    edgeProb ((coinPMF q₁).bind fun k₁ ↦ (coinPMF q₂).map fun k₂ ↦
        let M₁ := if k₁ then M else M.erase e₁
        if k₂ then M₁ else M₁.erase e₂) e' =
      if e' = e₁ then (if e₁ ∈ M then q₁ else 0)
      else if e' = e₂ then (if e₂ ∈ M then q₂ else 0)
      else (if e' ∈ M then 1 else 0) := by
  rw [edgeProb_bind_coinPMF q₁ hq₁0 hq₁1]
  simp only [↓reduceIte, Bool.false_eq_true]
  by_cases h1 : e' = e₁
  · subst h1
    rw [edgeProb_keepMap_other hne12, edgeProb_keepMap_other hne12]
    simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte, mul_zero,
      add_zero]
    by_cases hm : e' ∈ M <;> simp [hm]
  · by_cases h2 : e' = e₂
    · subst h2
      simp only [h1, ↓reduceIte]
      by_cases hm : e' ∈ M
      · have hm' : e' ∈ M.erase e₁ := Finset.mem_erase.mpr ⟨h1, hm⟩
        rw [edgeProb_keepMap_self e' hq₂0 hq₂1 hm, edgeProb_keepMap_self e' hq₂0 hq₂1 hm']
        simp only [hm, ↓reduceIte]; ring
      · have hm' : e' ∉ M.erase e₁ := fun h ↦ hm (Finset.mem_erase.mp h).2
        have h0 : ∀ X : Finset (Sym2 V), e' ∉ X →
            edgeProb ((coinPMF q₂).map fun k₂ : Bool ↦ if k₂ then X else X.erase e') e' = 0 := by
          intro X hX
          rw [edgeProb_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply]
          have hpre : (fun k₂ : Bool ↦ if k₂ then X else X.erase e') ⁻¹' {A | e' ∈ A} = ∅ := by
            ext b; cases b <;> simp [hX]
          rw [hpre]; simp
        rw [h0 M hm, h0 (M.erase e₁) hm']
        simp [hm]
    · simp only [h1, h2, ↓reduceIte]
      rw [edgeProb_keepMap_other h2, edgeProb_keepMap_other h2]
      by_cases hm : e' ∈ M
      · simp [hm, h1]
      · simp [hm]

theorem edgeProb_matchTrivialMerge2Kernel [DecidableEq V] {L : List (Sym2 V)}
    {μ : PMF (Finset (Sym2 V))} (hM : ∀ M ∈ μ.support, IsEdgeMatching L M)
    {e e₁ e₂ : Sym2 V} (he_notL : e ∉ L) (hne1 : e ≠ e₁) (hne2 : e ≠ e₂) (hne12 : e₁ ≠ e₂)
    (he₁_one : edgeProb μ e₁ = 1) (he₂_one : edgeProb μ e₂ = 1)
    {γ lam₁ lam₂ : ℝ} (hγ0 : 0 ≤ γ) (hlam₁0 : 0 ≤ lam₁) (hlam₂0 : 0 ≤ lam₂)
    (hfeas1 : lam₁ + γ ≤ 1) (hfeas2 : lam₂ + γ ≤ 1) (e' : Sym2 V) :
    edgeProb (μ.bind (matchTrivialMerge2Kernel e e₁ e₂ γ lam₁ lam₂)) e' =
      if e' = e then γ
      else if e' = e₁ then lam₁
      else if e' = e₂ then lam₂
      else edgeProb μ e' := by
  have hsupp : ∀ M ∈ μ.support, M ⊆ L.toFinset := fun M hMs a ha ↦
    List.mem_toFinset.mpr ((hM M hMs).mem_edges a ha)
  have he₁_supp := mem_support_of_edgeProb_eq_one hsupp he₁_one
  have he₂_supp := mem_support_of_edgeProb_eq_one hsupp he₂_one
  have hγ1 : γ ≤ 1 := by linarith
  have h1γ : 0 ≤ 1 - γ := by linarith
  set q₁ := safeDiv lam₁ (1 - γ)
  set q₂ := safeDiv lam₂ (1 - γ)
  have hq₁0 : 0 ≤ q₁ := safeDiv_nonneg hlam₁0 h1γ
  have hq₁1 : q₁ ≤ 1 := safeDiv_le_one h1γ (by linarith)
  have hq₂0 : 0 ≤ q₂ := safeDiv_nonneg hlam₂0 h1γ
  have hq₂1 : q₂ ≤ 1 := safeDiv_le_one h1γ (by linarith)
  rw [edgeProb_bind_eq_sum hsupp]
  have htot := sum_powerset_pmf_eq_one hsupp
  by_cases h0 : e' = e
  · subst h0
    simp only [↓reduceIte]
    have hterm : ∑ M ∈ L.toFinset.powerset,
        (μ M).toReal * edgeProb (matchTrivialMerge2Kernel e' e₁ e₂ γ lam₁ lam₂ M) e' =
        ∑ M ∈ L.toFinset.powerset, (μ M).toReal * γ := by
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      by_cases hMs : M ∈ μ.support
      · have hnotM : e' ∉ M := fun hm ↦ he_notL ((hM M hMs).mem_edges _ hm)
        unfold matchTrivialMerge2Kernel
        rw [edgeProb_bind_coinPMF γ hγ0 hγ1]
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [edgeProb_pure, edgeProb_doubleKeep_eq hne12 hq₁0 hq₁1 hq₂0 hq₂1 M e']
        simp [hne1, hne2, hnotM]
      · have hzero : μ M = 0 := by
          by_contra hne'; exact hMs ((μ.mem_support_iff M).mpr hne')
        simp [hzero]
    rw [hterm, ← Finset.sum_mul, htot, one_mul]
  · by_cases h1 : e' = e₁
    · subst h1
      simp only [h0, ↓reduceIte]
      have hterm : ∑ M ∈ L.toFinset.powerset,
          (μ M).toReal * edgeProb (matchTrivialMerge2Kernel e e' e₂ γ lam₁ lam₂ M) e' =
          ∑ M ∈ L.toFinset.powerset, (μ M).toReal * ((1 - γ) * q₁) := by
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        by_cases hMs : M ∈ μ.support
        · have hm₁ : e' ∈ M := he₁_supp M hMs
          unfold matchTrivialMerge2Kernel
          rw [edgeProb_bind_coinPMF γ hγ0 hγ1]
          simp only [↓reduceIte, Bool.false_eq_true]
          rw [edgeProb_pure, edgeProb_doubleKeep_eq hne12 hq₁0 hq₁1 hq₂0 hq₂1 M e']
          have hnot_ins : e' ∉ insert e ((M.erase e').erase e₂) := by simp [h0]
          simp [hnot_ins, hm₁]
        · have hzero : μ M = 0 := by
            by_contra hne'; exact hMs ((μ.mem_support_iff M).mpr hne')
          simp [hzero]
      rw [hterm, ← Finset.sum_mul, htot, one_mul, mul_comm (1 - γ) q₁]
      exact safeDiv_mul_cancel hlam₁0 (by linarith)
    · by_cases h2 : e' = e₂
      · subst h2
        simp only [h0, h1, ↓reduceIte]
        have hterm : ∑ M ∈ L.toFinset.powerset,
            (μ M).toReal * edgeProb (matchTrivialMerge2Kernel e e₁ e' γ lam₁ lam₂ M) e' =
            ∑ M ∈ L.toFinset.powerset, (μ M).toReal * ((1 - γ) * q₂) := by
          refine Finset.sum_congr rfl fun M _ ↦ ?_
          by_cases hMs : M ∈ μ.support
          · have hm₂ : e' ∈ M := he₂_supp M hMs
            unfold matchTrivialMerge2Kernel
            rw [edgeProb_bind_coinPMF γ hγ0 hγ1]
            simp only [↓reduceIte, Bool.false_eq_true]
            rw [edgeProb_pure, edgeProb_doubleKeep_eq hne12 hq₁0 hq₁1 hq₂0 hq₂1 M e']
            have hnot_ins : e' ∉ insert e ((M.erase e₁).erase e') := by simp [h0]
            simp [hnot_ins, h1, hm₂]
          · have hzero : μ M = 0 := by
              by_contra hne'; exact hMs ((μ.mem_support_iff M).mpr hne')
            simp [hzero]
        rw [hterm, ← Finset.sum_mul, htot, one_mul, mul_comm (1 - γ) q₂]
        exact safeDiv_mul_cancel hlam₂0 (by linarith)
      · simp only [h0, h1, h2, ↓reduceIte]
        rw [edgeProb_eq_sum_powerset hsupp]
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        unfold matchTrivialMerge2Kernel
        rw [edgeProb_bind_coinPMF γ hγ0 hγ1]
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [edgeProb_pure, edgeProb_doubleKeep_eq hne12 hq₁0 hq₁1 hq₂0 hq₂1 M e']
        by_cases hm : e' ∈ M
        · simp [hm, h0, h1, h2]
        · simp [hm, h0, h1, h2]

theorem componentFactorizes_matchTrivialMerge2 [DecidableEq V]
    {L : List (Sym2 V)} (hL : IsSimpleArrival L)
    {μ : PMF (Finset (Sym2 V))} (hsupp : ∀ M ∈ μ.support, M ⊆ L.toFinset)
    (hfac : ComponentFactorizes L μ)
    {e e₁ e₂ : Sym2 V} {u v : V} (heq : e = s(u, v)) (huv : u ≠ v)
    (hu₁ : u ∈ e₁) (hv₂ : v ∈ e₂) (γ lam₁ lam₂ : ℝ) :
    ComponentFactorizes (L ++ [e]) (μ.bind (matchTrivialMerge2Kernel e e₁ e₂ γ lam₁ lam₂)) := by
  subst heq
  refine componentFactorizes_of_local_kernel hL hsupp hfac fun S hSL' ↦ ?_
  obtain ⟨hSL, hSuv⟩ := local_action_insert_kernel huv S hSL'
  refine ⟨hSL, ?_⟩
  cases hSu : S u
  · right
    have hSv : S v = false := hSuv.symm.trans hSu
    intro M₁ M₂ _ _ h1T h2F
    have hnot1 : e₁ ∉ M₁ := by
      intro hm
      have hT := h1T e₁ hm u (Sym2.mem_toFinset.mpr hu₁)
      rw [hSu] at hT; exact Bool.noConfusion hT
    have hnot2 : e₂ ∉ M₁ := by
      intro hm
      have hT := h1T e₂ hm v (Sym2.mem_toFinset.mpr hv₂)
      rw [hSv] at hT; exact Bool.noConfusion hT
    refine ⟨?_, fun A hA a ha z hz ↦ ?_⟩
    · unfold matchTrivialMerge2Kernel
      rw [PMF.map_bind]
      congr 1; funext take; cases take
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_bind]
        congr 1; funext k₁
        rw [PMF.map_comp]
        congr 1; funext k₂
        cases k₁ <;> cases k₂ <;> simp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte]
        · rw [erase_union_right hnot1, erase_union_right hnot2]
        · rw [erase_union_right hnot1]
        · rw [erase_union_right hnot2]
      · simp only [↓reduceIte, PMF.pure_map]
        rw [erase_union_right hnot1, erase_union_right hnot2, Finset.union_insert]
    · rcases Finset.mem_insert.mp
        (matchTrivialMerge2Kernel_support_subset _ _ _ _ _ _ M₂ A hA ha) with rfl | ha2
      · rw [Sym2.mem_toFinset, Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
      · exact h2F a ha2 z hz
  · left
    have hSv : S v = true := hSuv.symm.trans hSu
    intro M₁ M₂ _ _ h1T h2F
    have hnot1 : e₁ ∉ M₂ := by
      intro hm
      have hF := h2F e₁ hm u (Sym2.mem_toFinset.mpr hu₁)
      rw [hSu] at hF; exact Bool.noConfusion hF
    have hnot2 : e₂ ∉ M₂ := by
      intro hm
      have hF := h2F e₂ hm v (Sym2.mem_toFinset.mpr hv₂)
      rw [hSv] at hF; exact Bool.noConfusion hF
    refine ⟨?_, fun A hA a ha z hz ↦ ?_⟩
    · unfold matchTrivialMerge2Kernel
      rw [PMF.map_bind]
      congr 1; funext take; cases take
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_bind]
        congr 1; funext k₁
        rw [PMF.map_comp]
        congr 1; funext k₂
        cases k₁ <;> cases k₂ <;> simp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte]
        · rw [erase_union_left hnot1, erase_union_left hnot2]
        · rw [erase_union_left hnot1]
        · rw [erase_union_left hnot2]
      · simp only [↓reduceIte, PMF.pure_map]
        rw [erase_union_left hnot1, erase_union_left hnot2, Finset.insert_union]
    · rcases Finset.mem_insert.mp
        (matchTrivialMerge2Kernel_support_subset _ _ _ _ _ _ M₁ A hA ha) with rfl | ha1
      · rw [Sym2.mem_toFinset, Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
      · exact h1T a ha1 z hz

end TrivialMerges

/-! ### Forest lossless randomized rounding (Lemma `lem:rounding2`) -/

section ForestRoundingAlg

private theorem exists_forest_endpoints {L : List (Sym2 V)} {e : Sym2 V}
    (hLe : IsForestArrival (L ++ [e])) :
    ∃ u v, e = s(u, v) ∧ u ≠ v ∧ ¬ (graphOfEdges L).Reachable u v := by
  induction e using Sym2.ind with
  | _ u v =>
    have h := hLe.not_reachable_of_append_singleton
    exact ⟨u, v, rfl, h.1, h.2.2⟩

private theorem isolated_not_mem_other {L : List (Sym2 V)} {u v : V}
    (hnot : ¬ (graphOfEdges L).Reachable u v)
    {e₁ : Sym2 V} (hu₁ : u ∈ e₁) (hiso₁ : IsIsolatedEdge L e₁) :
    v ∉ e₁ := by
  intro hv₁
  by_cases huv : u = v
  · subst huv; exact hnot (SimpleGraph.Reachable.refl u)
  · have hsub : e₁ = s(u, v) := Sym2.eq_of_ne_mem huv hu₁ hv₁ (by simp) (by simp)
    exact hnot (graphOfEdges_adj.mpr ⟨huv, hsub ▸ hiso₁.mem⟩).reachable

private theorem not_mem_of_not_reachable {L : List (Sym2 V)} {u v : V}
    (huv : u ≠ v) (hnot : ¬ (graphOfEdges L).Reachable u v) :
    s(u, v) ∉ L := fun hm ↦ hnot (graphOfEdges_adj.mpr ⟨huv, hm⟩).reachable

/-- Stepwise randomized rounding of a forest fractional algorithm (Section 3.2,
`lem:rounding2`). -/
noncomputable def roundForestAlg [DecidableEq V]
    (A : FracOnlineAlg V IsForestArrival) : RandOnlineAlg V IsForestArrival where
  step L e M := by
    classical
    exact
      if h : ∃ u v, e = s(u, v) ∧ u ≠ v ∧ ¬ (graphOfEdges L).Reachable u v then
        let u := h.choose
        let v := h.choose_spec.choose
        let xOld := A.frac L
        let xNew := A.frac (L ++ [e])
        if v ∉ activeVerts L then
          (disposeListKernel xOld xNew L M).bind
            (matchGrowingKernel e u v (incidentSum L xNew u) (xNew e))
        else if u ∉ activeVerts L then
          (disposeListKernel xOld xNew L M).bind
            (matchGrowingKernel e v u (incidentSum L xNew v) (xNew e))
        else if h1 : ∃ e₁, u ∈ e₁ ∧ IsIsolatedEdge L e₁ then
          let e₁ := h1.choose
          if h2 : ∃ e₂, v ∈ e₂ ∧ IsIsolatedEdge L e₂ then
            let e₂ := h2.choose
            (disposeListKernel xOld xNew (L.filter (fun a ↦ a ≠ e₁ ∧ a ≠ e₂)) M).bind
              (matchTrivialMerge2Kernel e e₁ e₂ (xNew e) (xNew e₁) (xNew e₂))
          else
            (disposeListKernel xOld xNew (L.filter (fun a ↦ a ≠ e₁)) M).bind
              (matchTrivialMerge1Kernel e e₁ v (incidentSum L xNew v) (xNew e) (xNew e₁))
        else if h2 : ∃ e₂, v ∈ e₂ ∧ IsIsolatedEdge L e₂ then
          let e₂ := h2.choose
          (disposeListKernel xOld xNew (L.filter (fun a ↦ a ≠ e₂)) M).bind
            (matchTrivialMerge1Kernel e e₂ u (incidentSum L xNew u) (xNew e) (xNew e₂))
        else
          (disposeListKernel xOld xNew L M).bind
            (matchMergeKernel e u v (incidentSum L xNew u) (incidentSum L xNew v) (xNew e))
      else
        PMF.pure M
  step_matching L e M hLe hM M' hM' := by
    have hf := exists_forest_endpoints hLe
    dsimp only at hM'
    simp only [hf, ↓reduceDIte] at hM'
    set u := hf.choose; set v := hf.choose_spec.choose
    have heq : e = s(u, v) := hf.choose_spec.choose_spec.1
    have huv : u ≠ v := hf.choose_spec.choose_spec.2.1
    by_cases hv : hf.choose_spec.choose ∉ activeVerts L
    · rw [ite_eq_left hv, PMF.mem_support_bind_iff] at hM'
      obtain ⟨M₁, hM₁, hM₂⟩ := hM'
      exact matchGrowingKernel_support_matching heq huv _ _
        (hM.subset (disposeListKernel_support_subset _ _ _ M M₁ hM₁)) hM₂
    · rw [ite_eq_right hv] at hM'
      by_cases hu : hf.choose ∉ activeVerts L
      · rw [ite_eq_left hu, PMF.mem_support_bind_iff] at hM'
        obtain ⟨M₁, hM₁, hM₂⟩ := hM'
        exact matchGrowingKernel_support_matching (heq.trans Sym2.eq_swap) huv.symm _ _
          (hM.subset (disposeListKernel_support_subset _ _ _ M M₁ hM₁)) hM₂
      · rw [ite_eq_right hu] at hM'
        by_cases h1 : ∃ e₁, hf.choose ∈ e₁ ∧ IsIsolatedEdge L e₁
        · rw [dite_eq_left h1] at hM'
          by_cases h2 : ∃ e₂, hf.choose_spec.choose ∈ e₂ ∧ IsIsolatedEdge L e₂
          · rw [dite_eq_left h2, PMF.mem_support_bind_iff] at hM'
            obtain ⟨M₁, hM₁, hM₂⟩ := hM'
            exact matchTrivialMerge2Kernel_support_matching heq huv
              h1.choose_spec.1 h2.choose_spec.1 h1.choose_spec.2 h2.choose_spec.2 _ _ _
              (hM.subset (disposeListKernel_support_subset _ _ _ M M₁ hM₁)) hM₂
          · rw [dite_eq_right h2, PMF.mem_support_bind_iff] at hM'
            obtain ⟨M₁, hM₁, hM₂⟩ := hM'
            exact matchTrivialMerge1Kernel_support_matching heq huv
              h1.choose_spec.1 h1.choose_spec.2 _ _ _
              (hM.subset (disposeListKernel_support_subset _ _ _ M M₁ hM₁)) hM₂
        · rw [dite_eq_right h1] at hM'
          by_cases h2 : ∃ e₂, hf.choose_spec.choose ∈ e₂ ∧ IsIsolatedEdge L e₂
          · rw [dite_eq_left h2, PMF.mem_support_bind_iff] at hM'
            obtain ⟨M₁, hM₁, hM₂⟩ := hM'
            exact matchTrivialMerge1Kernel_support_matching (heq.trans Sym2.eq_swap) huv.symm
              h2.choose_spec.1 h2.choose_spec.2 _ _ _
              (hM.subset (disposeListKernel_support_subset _ _ _ M M₁ hM₁)) hM₂
          · rw [dite_eq_right h2, PMF.mem_support_bind_iff] at hM'
            obtain ⟨M₁, hM₁, hM₂⟩ := hM'
            exact matchMergeKernel_support_matching heq huv _ _ _
              (hM.subset (disposeListKernel_support_subset _ _ _ M M₁ hM₁)) hM₂
  step_disposal L e M _ _ M' hM' := by
    dsimp only at hM'
    by_cases hf : ∃ u v, e = s(u, v) ∧ u ≠ v ∧ ¬ (graphOfEdges L).Reachable u v
    · simp only [hf, ↓reduceDIte] at hM'
      split_ifs at hM'
      all_goals rw [PMF.mem_support_bind_iff] at hM'; obtain ⟨M₁, hM₁, hM₂⟩ := hM'
      · exact (matchTrivialMerge2Kernel_support_subset _ _ _ _ _ _ M₁ M' hM₂).trans
          (Finset.insert_subset_insert e (disposeListKernel_support_subset _ _ _ M M₁ hM₁))
      · exact (matchTrivialMerge1Kernel_support_subset _ _ _ _ _ _ M₁ M' hM₂).trans
          (Finset.insert_subset_insert e (disposeListKernel_support_subset _ _ _ M M₁ hM₁))
      · exact (matchTrivialMerge1Kernel_support_subset _ _ _ _ _ _ M₁ M' hM₂).trans
          (Finset.insert_subset_insert e (disposeListKernel_support_subset _ _ _ M M₁ hM₁))
      · exact (matchMergeKernel_support_subset _ _ _ _ _ _ M₁ M' hM₂).trans
          (Finset.insert_subset_insert e (disposeListKernel_support_subset _ _ _ M M₁ hM₁))
      · exact (matchGrowingKernel_support_subset _ _ _ _ _ M₁ M' hM₂).trans
          (Finset.insert_subset_insert e (disposeListKernel_support_subset _ _ _ M M₁ hM₁))
      · exact (matchGrowingKernel_support_subset _ _ _ _ _ M₁ M' hM₂).trans
          (Finset.insert_subset_insert e (disposeListKernel_support_subset _ _ _ M M₁ hM₁))
    · simp only [hf, ↓reduceDIte, PMF.mem_support_pure_iff] at hM'
      rw [hM']; exact Finset.subset_insert e M

private theorem step_growing_invariant [DecidableEq V]
    {L : List (Sym2 V)} (hL : IsForestArrival L) {e : Sym2 V} {u v : V}
    (heq : e = s(u, v)) (huv : u ≠ v)
    (hv : v ∉ activeVerts L)
    {μ : PMF (Finset (Sym2 V))}
    (hM_L : ∀ M ∈ μ.support, IsEdgeMatching L M)
    (hfac : ComponentFactorizes L μ)
    {xOld xNew : Sym2 V → ℝ}
    (hfeasOld : IsFractionalMatching L xOld)
    (hfeasNew : IsFractionalMatching (L ++ [e]) xNew)
    (hdisp : ∀ a ∈ L, xNew a ≤ xOld a)
    (hmarg : ∀ a, edgeProb μ a = xOld a) :
    let μ' := (μ.bind (disposeListKernel xOld xNew L)).bind
      (matchGrowingKernel e u v (incidentSum L xNew u) (xNew e))
    (∀ a, edgeProb μ' a = xNew a) ∧ ComponentFactorizes (L ++ [e]) μ' := by
  intro μ'
  have hsupp_L : ∀ M ∈ μ.support, M ⊆ L.toFinset := fun M hMs a ha ↦
    List.mem_toFinset.mpr ((hM_L M hMs).mem_edges a ha)
  set μ₁ := μ.bind (disposeListKernel xOld xNew L)
  have hM₁ : ∀ M ∈ μ₁.support, IsEdgeMatching L M := fun M hM ↦ by
    rw [PMF.mem_support_bind_iff] at hM; obtain ⟨M₀, hM₀, hd⟩ := hM
    exact (hM_L M₀ hM₀).subset (disposeListKernel_support_subset _ _ L M₀ M hd)
  have hsupp₁ : ∀ M ∈ μ₁.support, M ⊆ L.toFinset := fun M hMs a ha ↦
    List.mem_toFinset.mpr ((hM₁ M hMs).mem_edges a ha)
  have hfac₁ : ComponentFactorizes L μ₁ :=
    componentFactorizes_disposeList hL.simple hsupp_L hfac xOld xNew fun _ ha ↦ ha
  have hmarg₁ : ∀ a, edgeProb μ₁ a = if a ∈ L then xNew a else 0 := fun a ↦ by
    rw [edgeProb_disposeListKernel hsupp_L hL.simple.nodup (fun x _ ↦ hfeasNew.nonneg x)
      hdisp (fun x _ ↦ hmarg x)]
    by_cases ha : a ∈ L
    · simp [ha]
    · simp [ha, hmarg a, hfeasOld.zero_of_notMem a ha]
  have hμu_eq : incidentSum L (edgeProb μ₁) u = incidentSum L xNew u :=
    incidentSum_congr fun a ha _ ↦ by simp [hmarg₁ a, ha]
  refine ⟨fun e' ↦ ?_, componentFactorizes_matchGrowing hL.simple hsupp₁ hfac₁ heq huv _ _⟩
  by_cases he' : e' = e
  · subst e'
    have he_notL : e ∉ L := fun hmem ↦ hv (mem_activeVerts_iff.mpr ⟨e, hmem, by rw [heq]; simp⟩)
    have hfeas_u : incidentSum L (edgeProb μ₁) u + xNew e ≤ 1 := by
      rw [hμu_eq, ← incidentSum_append_singleton he_notL _ (by rw [heq]; simp)]
      exact hfeasNew.incident_le_one u
    change edgeProb (μ₁.bind (matchGrowingKernel e u v (incidentSum L xNew u) (xNew e))) e = xNew e
    rw [← hμu_eq]
    exact edgeProb_matchGrowingKernel_new hM₁ heq hv (hfeasNew.nonneg _) hfeas_u
  · change edgeProb (μ₁.bind (matchGrowingKernel e u v (incidentSum L xNew u) (xNew e))) e' =
      xNew e'
    rw [edgeProb_matchGrowingKernel_old hM₁ he', hmarg₁ e']
    by_cases he'L : e' ∈ L
    · simp [he'L]
    · simp only [he'L, ↓reduceIte]; symm
      exact hfeasNew.zero_of_notMem e' (by simp [he'L, he'])

private theorem pair_le_one_of_feasible [DecidableEq V] {L : List (Sym2 V)}
    {e e₁ : Sym2 V} {w : V} {x : Sym2 V → ℝ} (hfeas : IsFractionalMatching (L ++ [e]) x)
    (he_notL : e ∉ L) (he₁L : e₁ ∈ L) (hw₁ : w ∈ e₁) (hwe : w ∈ e) :
    x e₁ + x e ≤ 1 := by
  have hle1 : x e₁ ≤ incidentSum L x w := by
    rw [incidentSum_eq_sum]
    exact Finset.single_le_sum (f := x) (fun a _ ↦ hfeas.nonneg a)
      (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he₁L, hw₁⟩)
  have htot := hfeas.incident_le_one w
  rw [incidentSum_append_singleton he_notL _ hwe] at htot; linarith

private theorem step_trivialMerge1_invariant [DecidableEq V]
    {L : List (Sym2 V)} (hL : IsForestArrival L) {e e₁ : Sym2 V} {u v : V}
    (heq : e = s(u, v)) (huv : u ≠ v)
    (hnot : ¬ (graphOfEdges L).Reachable u v)
    (hu₁ : u ∈ e₁) (hiso₁ : IsIsolatedEdge L e₁)
    {μ : PMF (Finset (Sym2 V))}
    (hM_L : ∀ M ∈ μ.support, IsEdgeMatching L M)
    (hfac : ComponentFactorizes L μ)
    {xOld xNew : Sym2 V → ℝ}
    (hfeasOld : IsFractionalMatching L xOld)
    (hfeasNew : IsFractionalMatching (L ++ [e]) xNew)
    (hdisp : ∀ a ∈ L, xNew a ≤ xOld a)
    (hmarg : ∀ a, edgeProb μ a = xOld a)
    (he₁_one : xOld e₁ = 1) :
    let μ' := (μ.bind (disposeListKernel xOld xNew (L.filter (fun a ↦ a ≠ e₁)))).bind
      (matchTrivialMerge1Kernel e e₁ v (incidentSum L xNew v) (xNew e) (xNew e₁))
    (∀ a, edgeProb μ' a = xNew a) ∧ ComponentFactorizes (L ++ [e]) μ' := by
  intro μ'
  have hsupp_L : ∀ M ∈ μ.support, M ⊆ L.toFinset := fun M hMs a ha ↦
    List.mem_toFinset.mpr ((hM_L M hMs).mem_edges a ha)
  have he_notL : e ∉ L := heq ▸ not_mem_of_not_reachable huv hnot
  have hne : e ≠ e₁ := fun h ↦ he_notL (h ▸ hiso₁.mem)
  have hv_not_e₁ : v ∉ e₁ := isolated_not_mem_other hnot hu₁ hiso₁
  set es := L.filter (fun a ↦ a ≠ e₁)
  set μ₁ := μ.bind (disposeListKernel xOld xNew es)
  have hM₁ : ∀ M ∈ μ₁.support, IsEdgeMatching L M := fun M hM ↦ by
    rw [PMF.mem_support_bind_iff] at hM; obtain ⟨M₀, hM₀, hd⟩ := hM
    exact (hM_L M₀ hM₀).subset (disposeListKernel_support_subset _ _ es M₀ M hd)
  have hsupp₁ : ∀ M ∈ μ₁.support, M ⊆ L.toFinset := fun M hMs a ha ↦
    List.mem_toFinset.mpr ((hM₁ M hMs).mem_edges a ha)
  have hfac₁ : ComponentFactorizes L μ₁ :=
    componentFactorizes_disposeList hL.simple hsupp_L hfac xOld xNew
      fun a ha ↦ (List.mem_filter.mp ha).1
  have hmarg₁ : ∀ a, edgeProb μ₁ a =
      if a = e₁ then 1 else if a ∈ L then xNew a else 0 := fun a ↦ by
    rw [edgeProb_disposeListKernel hsupp_L (hL.simple.nodup.filter _)
      (fun x _ ↦ hfeasNew.nonneg x)
      (fun x hx ↦ hdisp x (List.mem_filter.mp hx).1)
      (fun x _ ↦ hmarg x)]
    by_cases ha1 : a = e₁
    · subst ha1; simp [hmarg a, he₁_one]
    · by_cases haL : a ∈ L
      · simp [ha1, haL]
      · simp [ha1, haL, hmarg a, hfeasOld.zero_of_notMem a haL]
  have hμv_eq : incidentSum L (edgeProb μ₁) v = incidentSum L xNew v := by
    refine incidentSum_congr fun a ha hva ↦ ?_
    have hne' : a ≠ e₁ := fun h ↦ hv_not_e₁ (h ▸ hva)
    simp [hmarg₁ a, hne', ha]
  have hfeas_v : incidentSum L (edgeProb μ₁) v + xNew e ≤ 1 := by
    rw [hμv_eq, ← incidentSum_append_singleton he_notL _ (by rw [heq]; simp)]
    exact hfeasNew.incident_le_one v
  have hfeas_u : xNew e₁ + xNew e ≤ 1 :=
    pair_le_one_of_feasible hfeasNew he_notL hiso₁.mem hu₁ (by rw [heq]; simp)
  refine ⟨fun e' ↦ ?_,
    componentFactorizes_matchTrivialMerge1 hL.simple hsupp₁ hfac₁ heq huv hu₁ hiso₁.mem _ _ _⟩
  by_cases he' : e' = e
  · subst e'
    change edgeProb (μ₁.bind (matchTrivialMerge1Kernel e e₁ v (incidentSum L xNew v) (xNew e)
      (xNew e₁))) e = xNew e
    rw [← hμv_eq]
    exact edgeProb_matchTrivialMerge1Kernel_new hM₁ he_notL hne v (hfeasNew.nonneg _) hfeas_v
  · by_cases he'1 : e' = e₁
    · subst e'
      change edgeProb (μ₁.bind (matchTrivialMerge1Kernel e e₁ v (incidentSum L xNew v) (xNew e)
        (xNew e₁))) e₁ = xNew e₁
      rw [← hμv_eq]
      exact edgeProb_matchTrivialMerge1Kernel_iso hM₁ hne (by simp [hmarg₁ e₁]) v
        (hfeasNew.nonneg _) (hfeasNew.nonneg _) hfeas_v hfeas_u
    · change edgeProb (μ₁.bind (matchTrivialMerge1Kernel e e₁ v (incidentSum L xNew v) (xNew e)
        (xNew e₁))) e' = xNew e'
      rw [edgeProb_matchTrivialMerge1Kernel_old hM₁ he' he'1 v (hfeasNew.nonneg _)
        (hμv_eq ▸ hfeas_v), hmarg₁ e']
      simp only [he'1, ↓reduceIte]
      by_cases he'L : e' ∈ L
      · simp [he'L]
      · simp only [he'L, ↓reduceIte]; symm
        exact hfeasNew.zero_of_notMem e' (by simp [he'L, he'])

private theorem step_trivialMerge2_invariant [DecidableEq V]
    {L : List (Sym2 V)} (hL : IsForestArrival L) {e e₁ e₂ : Sym2 V} {u v : V}
    (heq : e = s(u, v)) (huv : u ≠ v)
    (hnot : ¬ (graphOfEdges L).Reachable u v)
    (hu₁ : u ∈ e₁) (hv₂ : v ∈ e₂)
    (hiso₁ : IsIsolatedEdge L e₁) (hiso₂ : IsIsolatedEdge L e₂)
    {μ : PMF (Finset (Sym2 V))}
    (hM_L : ∀ M ∈ μ.support, IsEdgeMatching L M)
    (hfac : ComponentFactorizes L μ)
    {xOld xNew : Sym2 V → ℝ}
    (hfeasOld : IsFractionalMatching L xOld)
    (hfeasNew : IsFractionalMatching (L ++ [e]) xNew)
    (hdisp : ∀ a ∈ L, xNew a ≤ xOld a)
    (hmarg : ∀ a, edgeProb μ a = xOld a)
    (he₁_one : xOld e₁ = 1) (he₂_one : xOld e₂ = 1) :
    let μ' := (μ.bind (disposeListKernel xOld xNew (L.filter (fun a ↦ a ≠ e₁ ∧ a ≠ e₂)))).bind
      (matchTrivialMerge2Kernel e e₁ e₂ (xNew e) (xNew e₁) (xNew e₂))
    (∀ a, edgeProb μ' a = xNew a) ∧ ComponentFactorizes (L ++ [e]) μ' := by
  intro μ'
  have hsupp_L : ∀ M ∈ μ.support, M ⊆ L.toFinset := fun M hMs a ha ↦
    List.mem_toFinset.mpr ((hM_L M hMs).mem_edges a ha)
  have he_notL : e ∉ L := heq ▸ not_mem_of_not_reachable huv hnot
  have hne1 : e ≠ e₁ := fun h ↦ he_notL (h ▸ hiso₁.mem)
  have hne2 : e ≠ e₂ := fun h ↦ he_notL (h ▸ hiso₂.mem)
  have hne12 : e₁ ≠ e₂ := fun h ↦ isolated_not_mem_other hnot hu₁ hiso₁ (h ▸ hv₂)
  set es := L.filter (fun a ↦ a ≠ e₁ ∧ a ≠ e₂)
  set μ₁ := μ.bind (disposeListKernel xOld xNew es)
  have hM₁ : ∀ M ∈ μ₁.support, IsEdgeMatching L M := fun M hM ↦ by
    rw [PMF.mem_support_bind_iff] at hM; obtain ⟨M₀, hM₀, hd⟩ := hM
    exact (hM_L M₀ hM₀).subset (disposeListKernel_support_subset _ _ es M₀ M hd)
  have hsupp₁ : ∀ M ∈ μ₁.support, M ⊆ L.toFinset := fun M hMs a ha ↦
    List.mem_toFinset.mpr ((hM₁ M hMs).mem_edges a ha)
  have hfac₁ : ComponentFactorizes L μ₁ :=
    componentFactorizes_disposeList hL.simple hsupp_L hfac xOld xNew
      fun a ha ↦ (List.mem_filter.mp ha).1
  have hmarg₁ : ∀ a, edgeProb μ₁ a =
      if a = e₁ ∨ a = e₂ then 1 else if a ∈ L then xNew a else 0 := fun a ↦ by
    rw [edgeProb_disposeListKernel hsupp_L (hL.simple.nodup.filter _)
      (fun x _ ↦ hfeasNew.nonneg x)
      (fun x hx ↦ hdisp x (List.mem_filter.mp hx).1)
      (fun x _ ↦ hmarg x)]
    by_cases ha1 : a = e₁
    · subst ha1; simp [hmarg a, he₁_one]
    · by_cases ha2 : a = e₂
      · subst ha2; simp [hmarg a, he₂_one]
      · by_cases haL : a ∈ L
        · simp [ha1, ha2, haL]
        · simp [ha1, ha2, haL, hmarg a, hfeasOld.zero_of_notMem a haL]
  have hfeas1 : xNew e₁ + xNew e ≤ 1 :=
    pair_le_one_of_feasible hfeasNew he_notL hiso₁.mem hu₁ (by rw [heq]; simp)
  have hfeas2 : xNew e₂ + xNew e ≤ 1 :=
    pair_le_one_of_feasible hfeasNew he_notL hiso₂.mem hv₂ (by rw [heq]; simp)
  refine ⟨fun e' ↦ ?_,
    componentFactorizes_matchTrivialMerge2 hL.simple hsupp₁ hfac₁ heq huv hu₁ hv₂ _ _ _⟩
  change edgeProb (μ₁.bind (matchTrivialMerge2Kernel e e₁ e₂ (xNew e) (xNew e₁) (xNew e₂))) e' =
    xNew e'
  rw [edgeProb_matchTrivialMerge2Kernel hM₁ he_notL hne1 hne2 hne12
    (by simp [hmarg₁ e₁]) (by simp [hmarg₁ e₂])
    (hfeasNew.nonneg _) (hfeasNew.nonneg _) (hfeasNew.nonneg _) hfeas1 hfeas2]
  by_cases h0 : e' = e
  · simp [h0]
  · by_cases h1 : e' = e₁
    · subst h1; simp [hne1.symm]
    · by_cases h2 : e' = e₂
      · subst h2; simp [hne2.symm, hne12.symm]
      · simp only [h0, h1, h2, ↓reduceIte, hmarg₁ e', or_self]
        by_cases he'L : e' ∈ L
        · simp [he'L]
        · simp only [he'L, ↓reduceIte]; symm
          exact hfeasNew.zero_of_notMem e' (by simp [he'L, h0])

private theorem step_nonTrivialMerge_invariant [DecidableEq V]
    {L : List (Sym2 V)} (hL : IsForestArrival L) {e : Sym2 V} {u v : V}
    (heq : e = s(u, v)) (huv : u ≠ v)
    (hnot : ¬ (graphOfEdges L).Reachable u v)
    {μ : PMF (Finset (Sym2 V))}
    (hM_L : ∀ M ∈ μ.support, IsEdgeMatching L M)
    (hfac : ComponentFactorizes L μ)
    {xOld xNew : Sym2 V → ℝ}
    (hfeasOld : IsFractionalMatching L xOld)
    (hfeasNew : IsFractionalMatching (L ++ [e]) xNew)
    (hdisp : ∀ a ∈ L, xNew a ≤ xOld a)
    (hmarg : ∀ a, edgeProb μ a = xOld a)
    (hprod : xNew e ≤ (1 - incidentSum L xNew u) * (1 - incidentSum L xNew v)) :
    let μ' := (μ.bind (disposeListKernel xOld xNew L)).bind
      (matchMergeKernel e u v (incidentSum L xNew u) (incidentSum L xNew v) (xNew e))
    (∀ a, edgeProb μ' a = xNew a) ∧ ComponentFactorizes (L ++ [e]) μ' := by
  intro μ'
  have hsupp_L : ∀ M ∈ μ.support, M ⊆ L.toFinset := fun M hMs a ha ↦
    List.mem_toFinset.mpr ((hM_L M hMs).mem_edges a ha)
  have he_notL : e ∉ L := heq ▸ not_mem_of_not_reachable huv hnot
  set μ₁ := μ.bind (disposeListKernel xOld xNew L)
  have hM₁ : ∀ M ∈ μ₁.support, IsEdgeMatching L M := fun M hM ↦ by
    rw [PMF.mem_support_bind_iff] at hM; obtain ⟨M₀, hM₀, hd⟩ := hM
    exact (hM_L M₀ hM₀).subset (disposeListKernel_support_subset _ _ L M₀ M hd)
  have hsupp₁ : ∀ M ∈ μ₁.support, M ⊆ L.toFinset := fun M hMs a ha ↦
    List.mem_toFinset.mpr ((hM₁ M hMs).mem_edges a ha)
  have hfac₁ : ComponentFactorizes L μ₁ :=
    componentFactorizes_disposeList hL.simple hsupp_L hfac xOld xNew fun _ ha ↦ ha
  have hmarg₁ : ∀ a, edgeProb μ₁ a = if a ∈ L then xNew a else 0 := fun a ↦ by
    rw [edgeProb_disposeListKernel hsupp_L hL.simple.nodup (fun x _ ↦ hfeasNew.nonneg x)
      hdisp (fun x _ ↦ hmarg x)]
    by_cases ha : a ∈ L
    · simp [ha]
    · simp [ha, hmarg a, hfeasOld.zero_of_notMem a ha]
  have hμu_eq : incidentSum L (edgeProb μ₁) u = incidentSum L xNew u :=
    incidentSum_congr fun a ha _ ↦ by simp [hmarg₁ a, ha]
  have hμv_eq : incidentSum L (edgeProb μ₁) v = incidentSum L xNew v :=
    incidentSum_congr fun a ha _ ↦ by simp [hmarg₁ a, ha]
  refine ⟨fun e' ↦ ?_, componentFactorizes_matchMerge hL.simple hsupp₁ hfac₁ heq huv _ _ _⟩
  by_cases he' : e' = e
  · subst e'
    change edgeProb (μ₁.bind (matchMergeKernel e u v (incidentSum L xNew u)
      (incidentSum L xNew v) (xNew e))) e = xNew e
    rw [← hμu_eq, ← hμv_eq]
    exact edgeProb_matchMergeKernel_new hL.simple hM₁ hfac₁ heq hnot he_notL
      (hfeasNew.nonneg _) (by rwa [hμu_eq, hμv_eq])
  · change edgeProb (μ₁.bind (matchMergeKernel e u v (incidentSum L xNew u)
      (incidentSum L xNew v) (xNew e))) e' = xNew e'
    rw [edgeProb_matchMergeKernel_old hM₁ he', hmarg₁ e']
    by_cases he'L : e' ∈ L
    · simp [he'L]
    · simp only [he'L, ↓reduceIte]; symm
      exact hfeasNew.zero_of_notMem e' (by simp [he'L, he'])

theorem roundForestAlg_invariant [DecidableEq V]
    (A : FracOnlineAlg V IsForestArrival)
    (h_iso : ∀ L, IsForestArrival L → ∀ e, IsIsolatedEdge L e → A.frac L e = 1)
    (h_merge : ∀ L u v, IsForestArrival (L ++ [s(u, v)]) → IsNonTrivialMerge L u v →
      A.frac (L ++ [s(u, v)]) s(u, v) ≤
        (1 - incidentSum L (A.frac (L ++ [s(u, v)])) u) *
        (1 - incidentSum L (A.frac (L ++ [s(u, v)])) v)) :
    ∀ L, IsForestArrival L →
      (∀ e, edgeProb ((roundForestAlg A).run L) e = A.frac L e) ∧
      ComponentFactorizes L ((roundForestAlg A).run L) := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro hnil
    rw [(roundForestAlg A).run_nil]
    refine ⟨fun e ↦ ?_, componentFactorizes_pure_empty⟩
    have h0 : A.frac [] e = 0 := (A.feasible [] hnil).zero_of_notMem e (by simp)
    rw [h0, edgeProb_pure]; simp
  | append_singleton L e ih =>
    intro hLe
    have hL : IsForestArrival L := hLe.of_append_singleton
    obtain ⟨ih_marg, ih_fac⟩ := ih hL
    have hpre : ∀ (L₁ : List (Sym2 V)) (e₁ : Sym2 V),
        IsForestArrival (L₁ ++ [e₁]) → IsForestArrival L₁ := fun _ _ h ↦ h.of_append_singleton
    have hM_L := (roundForestAlg A).support_run_isMatching hpre L hL
    have hf := exists_forest_endpoints hLe
    set u := hf.choose
    set v := hf.choose_spec.choose
    have heq : e = s(u, v) := hf.choose_spec.choose_spec.1
    have huv : u ≠ v := hf.choose_spec.choose_spec.2.1
    have hnot : ¬ (graphOfEdges L).Reachable u v := hf.choose_spec.choose_spec.2.2
    rw [(roundForestAlg A).run_append_singleton]
    by_cases hv : v ∉ activeVerts L
    · have hstep : ((roundForestAlg A).run L).bind ((roundForestAlg A).step L e) =
          (((roundForestAlg A).run L).bind
            (disposeListKernel (A.frac L) (A.frac (L ++ [e])) L)).bind
              (matchGrowingKernel e u v (incidentSum L (A.frac (L ++ [e])) u)
                (A.frac (L ++ [e]) e)) := by
        rw [PMF.bind_bind]; congr 1; funext M
        dsimp only [roundForestAlg]; simp only [hf, ↓reduceDIte]
        have hv' : hf.choose_spec.choose ∉ activeVerts L := hv
        rw [ite_eq_left hv']
      rw [hstep]
      exact step_growing_invariant hL heq huv hv hM_L ih_fac (A.feasible L hL)
        (A.feasible _ hLe) (A.disposal L e hLe) ih_marg
    · by_cases hu : u ∉ activeVerts L
      · have hstep : ((roundForestAlg A).run L).bind ((roundForestAlg A).step L e) =
            (((roundForestAlg A).run L).bind
              (disposeListKernel (A.frac L) (A.frac (L ++ [e])) L)).bind
                (matchGrowingKernel e v u (incidentSum L (A.frac (L ++ [e])) v)
                  (A.frac (L ++ [e]) e)) := by
          rw [PMF.bind_bind]; congr 1; funext M
          dsimp only [roundForestAlg]; simp only [hf, ↓reduceDIte]
          have hv' : ¬ hf.choose_spec.choose ∉ activeVerts L := hv
          have hu' : hf.choose ∉ activeVerts L := hu
          rw [ite_eq_right hv', ite_eq_left hu']
        rw [hstep]
        exact step_growing_invariant hL (heq.trans Sym2.eq_swap) huv.symm hu hM_L ih_fac
          (A.feasible L hL) (A.feasible _ hLe) (A.disposal L e hLe) ih_marg
      · by_cases h1 : ∃ e₁, u ∈ e₁ ∧ IsIsolatedEdge L e₁
        · by_cases h2 : ∃ e₂, v ∈ e₂ ∧ IsIsolatedEdge L e₂
          · have hstep : ((roundForestAlg A).run L).bind ((roundForestAlg A).step L e) =
                (((roundForestAlg A).run L).bind
                  (disposeListKernel (A.frac L) (A.frac (L ++ [e]))
                    (L.filter (fun a ↦ a ≠ h1.choose ∧ a ≠ h2.choose)))).bind
                    (matchTrivialMerge2Kernel e h1.choose h2.choose
                      (A.frac (L ++ [e]) e) (A.frac (L ++ [e]) h1.choose)
                      (A.frac (L ++ [e]) h2.choose)) := by
              rw [PMF.bind_bind]; congr 1; funext M
              dsimp only [roundForestAlg]; simp only [hf, ↓reduceDIte]
              have hv' : ¬ hf.choose_spec.choose ∉ activeVerts L := hv
              have hu' : ¬ hf.choose ∉ activeVerts L := hu
              have h1' : ∃ e₁, hf.choose ∈ e₁ ∧ IsIsolatedEdge L e₁ := h1
              have h2' : ∃ e₂, hf.choose_spec.choose ∈ e₂ ∧ IsIsolatedEdge L e₂ := h2
              rw [ite_eq_right hv', ite_eq_right hu', dite_eq_left h1', dite_eq_left h2']
            rw [hstep]
            exact step_trivialMerge2_invariant hL heq huv hnot h1.choose_spec.1
              h2.choose_spec.1 h1.choose_spec.2 h2.choose_spec.2 hM_L ih_fac (A.feasible L hL)
              (A.feasible _ hLe) (A.disposal L e hLe) ih_marg
              (h_iso L hL _ h1.choose_spec.2) (h_iso L hL _ h2.choose_spec.2)
          · have hstep : ((roundForestAlg A).run L).bind ((roundForestAlg A).step L e) =
                (((roundForestAlg A).run L).bind
                  (disposeListKernel (A.frac L) (A.frac (L ++ [e]))
                    (L.filter (fun a ↦ a ≠ h1.choose)))).bind
                    (matchTrivialMerge1Kernel e h1.choose v (incidentSum L (A.frac (L ++ [e])) v)
                      (A.frac (L ++ [e]) e) (A.frac (L ++ [e]) h1.choose)) := by
              rw [PMF.bind_bind]; congr 1; funext M
              dsimp only [roundForestAlg]; simp only [hf, ↓reduceDIte]
              have hv' : ¬ hf.choose_spec.choose ∉ activeVerts L := hv
              have hu' : ¬ hf.choose ∉ activeVerts L := hu
              have h1' : ∃ e₁, hf.choose ∈ e₁ ∧ IsIsolatedEdge L e₁ := h1
              have h2' : ¬ ∃ e₂, hf.choose_spec.choose ∈ e₂ ∧ IsIsolatedEdge L e₂ := h2
              rw [ite_eq_right hv', ite_eq_right hu', dite_eq_left h1', dite_eq_right h2']
            rw [hstep]
            exact step_trivialMerge1_invariant hL heq huv hnot h1.choose_spec.1
              h1.choose_spec.2 hM_L ih_fac (A.feasible L hL) (A.feasible _ hLe)
              (A.disposal L e hLe) ih_marg (h_iso L hL _ h1.choose_spec.2)
        · by_cases h2 : ∃ e₂, v ∈ e₂ ∧ IsIsolatedEdge L e₂
          · have hstep : ((roundForestAlg A).run L).bind ((roundForestAlg A).step L e) =
                (((roundForestAlg A).run L).bind
                  (disposeListKernel (A.frac L) (A.frac (L ++ [e]))
                    (L.filter (fun a ↦ a ≠ h2.choose)))).bind
                    (matchTrivialMerge1Kernel e h2.choose u (incidentSum L (A.frac (L ++ [e])) u)
                      (A.frac (L ++ [e]) e) (A.frac (L ++ [e]) h2.choose)) := by
              rw [PMF.bind_bind]; congr 1; funext M
              dsimp only [roundForestAlg]; simp only [hf, ↓reduceDIte]
              have hv' : ¬ hf.choose_spec.choose ∉ activeVerts L := hv
              have hu' : ¬ hf.choose ∉ activeVerts L := hu
              have h1' : ¬ ∃ e₁, hf.choose ∈ e₁ ∧ IsIsolatedEdge L e₁ := h1
              have h2' : ∃ e₂, hf.choose_spec.choose ∈ e₂ ∧ IsIsolatedEdge L e₂ := h2
              rw [ite_eq_right hv', ite_eq_right hu', dite_eq_right h1', dite_eq_left h2']
            rw [hstep]
            exact step_trivialMerge1_invariant hL (heq.trans Sym2.eq_swap) huv.symm
              (fun h ↦ hnot h.symm) h2.choose_spec.1 h2.choose_spec.2 hM_L ih_fac
              (A.feasible L hL) (A.feasible _ hLe) (A.disposal L e hLe) ih_marg
              (h_iso L hL _ h2.choose_spec.2)
          · have hstep : ((roundForestAlg A).run L).bind ((roundForestAlg A).step L e) =
                (((roundForestAlg A).run L).bind
                  (disposeListKernel (A.frac L) (A.frac (L ++ [e])) L)).bind
                    (matchMergeKernel e u v (incidentSum L (A.frac (L ++ [e])) u)
                      (incidentSum L (A.frac (L ++ [e])) v) (A.frac (L ++ [e]) e)) := by
              rw [PMF.bind_bind]; congr 1; funext M
              dsimp only [roundForestAlg]; simp only [hf, ↓reduceDIte]
              have hv' : ¬ hf.choose_spec.choose ∉ activeVerts L := hv
              have hu' : ¬ hf.choose ∉ activeVerts L := hu
              have h1' : ¬ ∃ e₁, hf.choose ∈ e₁ ∧ IsIsolatedEdge L e₁ := h1
              have h2' : ¬ ∃ e₂, hf.choose_spec.choose ∈ e₂ ∧ IsIsolatedEdge L e₂ := h2
              rw [ite_eq_right hv', ite_eq_right hu', dite_eq_right h1', dite_eq_right h2']
            rw [hstep]
            have hntm : IsNonTrivialMerge L u v :=
              ⟨not_not.mp hu, not_not.mp hv, h1, h2⟩
            have hprod : A.frac (L ++ [e]) e ≤
                (1 - incidentSum L (A.frac (L ++ [e])) u) *
                (1 - incidentSum L (A.frac (L ++ [e])) v) := by
              have hLe' : IsForestArrival (L ++ [s(u, v)]) := heq ▸ hLe
              have hp := h_merge L u v hLe' hntm
              rwa [← heq] at hp
            exact step_nonTrivialMerge_invariant hL heq huv hnot hM_L ih_fac
              (A.feasible L hL) (A.feasible _ hLe) (A.disposal L e hLe) ih_marg hprod

/-- Lemma `lem:rounding2` (`main.tex:318-329`): For online MCM with free disposal on Forests, any
`c`-competitive fractional algorithm that assigns `1` to every isolated edge and satisfies
`x_t(u, v) ≤ (1 - x_{t-1}(u)) (1 - x_{t-1}(v))` at every non-trivial merge step yields a
`c`-competitive randomized integral algorithm. -/
theorem rounding_forest [DecidableEq V] {c : ℝ}
    (A : FracOnlineAlg V IsForestArrival) (hA : A.IsCompetitive c)
    (h_iso : ∀ L, IsForestArrival L → ∀ e, IsIsolatedEdge L e → A.frac L e = 1)
    (h_merge : ∀ L u v, IsForestArrival (L ++ [s(u, v)]) → IsNonTrivialMerge L u v →
      A.frac (L ++ [s(u, v)]) s(u, v) ≤
        (1 - incidentSum L (A.frac (L ++ [s(u, v)])) u) *
        (1 - incidentSum L (A.frac (L ++ [s(u, v)])) v)) :
    ∃ R : RandOnlineAlg V IsForestArrival, R.IsCompetitive c := by
  refine ⟨roundForestAlg A, ?_⟩
  rw [RandOnlineAlg.isCompetitive_iff]
  intro L hL M hM
  have hpre : ∀ (L₁ : List (Sym2 V)) (e₁ : Sym2 V),
      IsForestArrival (L₁ ++ [e₁]) → IsForestArrival L₁ := fun _ _ h ↦ h.of_append_singleton
  have hsupp : ∀ M' ∈ ((roundForestAlg A).run L).support, M' ⊆ L.toFinset :=
    fun M' hM' a ha ↦ List.mem_toFinset.mpr
      (((roundForestAlg A).support_run_isMatching hpre L hL M' hM').mem_edges a ha)
  rw [expectedMatchingCard_eq_sum_edgeProb hsupp]
  have heq : ∑ e ∈ L.toFinset, edgeProb ((roundForestAlg A).run L) e = fracCard L (A.frac L) := by
    rw [fracCard_eq_sum]
    exact Finset.sum_congr rfl fun e _ ↦ (roundForestAlg_invariant A h_iso h_merge L hL).1 e
  rw [heq]
  exact (FracOnlineAlg.isCompetitive_iff.mp hA) L hL M hM

end ForestRoundingAlg

end Papers.arxiv_2410_21727

end
