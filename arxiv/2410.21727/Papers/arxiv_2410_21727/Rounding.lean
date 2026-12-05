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

public import Papers.arxiv_2410_21727.OnlineAlgs

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lossless Randomized Rounding for Growing Trees and Component Factorization

Formalization of Section 3 (`sec:framework`, `main.tex:230-316`) of *Edge Arrival Online Matching:
The Power of Free Disposal on Acyclic Graphs* (`arXiv:2410.21727`), together with the
component-factorization primitives used by forest rounding in `ForestRounding.lean`.

## Main definitions

* `safeDiv`, `coinPMF`, `vertMatched`, `disposeOneKernel`, `disposeListKernel`,
  `matchGrowingKernel`: Basic randomized disposal and growing-edge rounding kernels.
* `roundGrowingTreeAlg`, `roundWeightedGrowingTreeAlg`: Lossless randomized rounding schemes
  for unweighted and weighted growing trees.
* `restrictSide`, `IsClosedColoring`, `ComponentFactorizes`: Component-wise product distribution
  invariant across connected components of a forest.

## Main results

* `rounding_growingTree` (`lem:rounding1`, `main.tex:310-316`): Any `c`-competitive fractional
  algorithm for online MCM on Growing Trees yields a `c`-competitive randomized algorithm.
* `rounding_weightedGrowingTree` (`lem:rounding1`, weighted + ordinal): Any `c`-competitive
  ordinal fractional algorithm for online MWM on Growing Trees yields a `c`-competitive ordinal
  randomized algorithm.
* `componentFactorizes_of_local_kernel`, `componentFactorizes_disposeList`,
  `componentFactorizes_matchGrowing`: Component-wise product preservation lemmas.
-/

public section

namespace Papers.arxiv_2410_21727

open scoped BigOperators ENNReal

section CoinAndHelpers

variable {V : Type*}

/-- Safe real division returning `0` when the denominator is `0`. -/
noncomputable def safeDiv (a b : ℝ) : ℝ :=
  if b = 0 then 0 else a / b

theorem safeDiv_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ safeDiv a b := by
  unfold safeDiv
  by_cases hz : b = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte]; exact div_nonneg ha hb

theorem safeDiv_le_one {a b : ℝ} (hb : 0 ≤ b) (hab : a ≤ b) : safeDiv a b ≤ 1 := by
  unfold safeDiv
  by_cases hz : b = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte]
    exact (div_le_one (lt_of_le_of_ne hb (Ne.symm hz))).mpr hab

theorem safeDiv_mul_cancel {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    safeDiv a b * b = a := by
  unfold safeDiv
  by_cases hz : b = 0
  · simp only [hz, ↓reduceIte, mul_zero]; linarith
  · simp only [hz, ↓reduceIte]; exact div_mul_cancel₀ a hz

/-- Clamp a real number `p` into `[0, 1]` as a non-negative real `ℝ≥0`. -/
noncomputable def clampProb (p : ℝ) : NNReal :=
  ⟨max 0 (min 1 p), le_max_left _ _⟩

theorem clampProb_le_one (p : ℝ) : clampProb p ≤ 1 := by
  change max 0 (min 1 p) ≤ (1 : ℝ)
  exact max_le zero_le_one (min_le_left _ _)

theorem clampProb_coe_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (clampProb p : ℝ) = p := by
  change max 0 (min 1 p) = p
  rw [min_eq_right hp1, max_eq_right hp0]

/-- Bernoulli distribution on `Bool` with success probability clamped to `[0, 1]`. -/
noncomputable def coinPMF (p : ℝ) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then (clampProb p : ℝ≥0∞) else 1 - (clampProb p : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    exact add_tsub_cancel_of_le (by exact_mod_cast clampProb_le_one p))

theorem coinPMF_true_toReal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (coinPMF p true).toReal = p := by
  unfold coinPMF
  rw [PMF.ofFintype_apply]
  simp only [↓reduceIte, ENNReal.coe_toReal]
  exact clampProb_coe_eq hp0 hp1

theorem coinPMF_false_toReal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (coinPMF p false).toReal = 1 - p := by
  unfold coinPMF
  rw [PMF.ofFintype_apply]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ENNReal.toReal_sub_of_le (by exact_mod_cast clampProb_le_one p) ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, ENNReal.coe_toReal]
  rw [clampProb_coe_eq hp0 hp1]

/-- Boolean indicator of whether vertex `v` is incident to any edge in matching `M`. -/
def vertMatched [DecidableEq V] (M : Finset (Sym2 V)) (v : V) : Bool :=
  decide (∃ e ∈ M, v ∈ e)

theorem vertMatched_eq_true_iff [DecidableEq V] {M : Finset (Sym2 V)} {v : V} :
    vertMatched M v = true ↔ ∃ e ∈ M, v ∈ e := by
  simp [vertMatched]

theorem vertMatched_eq_false_iff [DecidableEq V] {M : Finset (Sym2 V)} {v : V} :
    vertMatched M v = false ↔ ∀ e ∈ M, v ∉ e := by
  simp [vertMatched]

theorem isEdgeMatching_insert [DecidableEq V] {L : List (Sym2 V)} {M : Finset (Sym2 V)}
    {u v : V} (hM : IsEdgeMatching L M) (huv : u ≠ v)
    (hu : vertMatched M u = false) (hv : vertMatched M v = false) :
    IsEdgeMatching (L ++ [s(u, v)]) (insert s(u, v) M) := by
  rw [vertMatched_eq_false_iff] at hu hv
  have hnd : ¬ (s(u, v)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv
  refine ⟨fun e he ↦ ?_, fun e he ↦ ?_, fun e₁ h1 e₂ h2 hne w hw1 hw2 ↦ ?_⟩
  · rcases Finset.mem_insert.mp he with rfl | heM
    · simp
    · exact List.mem_append_left _ (hM.mem_edges e heM)
  · rcases Finset.mem_insert.mp he with rfl | heM
    · exact hnd
    · exact hM.not_isDiag e heM
  · rcases Finset.mem_insert.mp h1 with rfl | h1M <;>
      rcases Finset.mem_insert.mp h2 with rfl | h2M
    · exact hne rfl
    · rcases Sym2.mem_iff.mp hw1 with rfl | rfl
      · exact hu e₂ h2M hw2
      · exact hv e₂ h2M hw2
    · rcases Sym2.mem_iff.mp hw2 with rfl | rfl
      · exact hu e₁ h1M hw1
      · exact hv e₁ h1M hw1
    · exact hM.disjoint e₁ h1M e₂ h2M hne w hw1 hw2

theorem sum_powerset_pmf_eq_one {S : Finset (Sym2 V)}
    {μ : PMF (Finset (Sym2 V))} (hsupp : ∀ M ∈ μ.support, M ⊆ S) :
    ∑ M ∈ S.powerset, (μ M).toReal = 1 := by
  classical
  rw [← ENNReal.toReal_sum (fun M _ ↦ μ.apply_ne_top M)]
  have h1 : ∑ M ∈ S.powerset, μ M = 1 := by
    rw [← μ.tsum_coe, tsum_eq_sum (s := S.powerset)]
    intro M hnot
    by_contra hne
    exact hnot (Finset.mem_powerset.mpr (hsupp M ((μ.mem_support_iff M).mpr hne)))
  rw [h1, ENNReal.toReal_one]

theorem edgeProb_bind_eq_sum {S : Finset (Sym2 V)}
    {μ : PMF (Finset (Sym2 V))} (hsupp : ∀ M ∈ μ.support, M ⊆ S)
    (K : Finset (Sym2 V) → PMF (Finset (Sym2 V))) (e : Sym2 V) :
    edgeProb (μ.bind K) e = ∑ M ∈ S.powerset, (μ M).toReal * edgeProb (K M) e := by
  classical
  rw [edgeProb_eq_toOuterMeasure, PMF.toOuterMeasure_bind_apply]
  have htsum : (∑' M, μ M * (K M).toOuterMeasure {M' | e ∈ M'}) =
      ∑ M ∈ S.powerset, μ M * (K M).toOuterMeasure {M' | e ∈ M'} := by
    rw [tsum_eq_sum (s := S.powerset)]
    intro M hnot
    have h0 : μ M = 0 := by
      by_contra hne
      exact hnot (Finset.mem_powerset.mpr (hsupp M ((μ.mem_support_iff M).mpr hne)))
    simp [h0]
  rw [htsum, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun M _ ↦ by rw [ENNReal.toReal_mul, edgeProb_eq_toOuterMeasure]
  · intro M _
    exact ENNReal.mul_ne_top (μ.apply_ne_top M)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)

theorem prob_vertMatched_true [DecidableEq V] {L : List (Sym2 V)}
    {μ : PMF (Finset (Sym2 V))} (hM : ∀ M ∈ μ.support, IsEdgeMatching L M) (v : V) :
    ∑ M ∈ L.toFinset.powerset, (if vertMatched M v then (μ M).toReal else 0) =
      incidentSum L (edgeProb μ) v := by
  have hsupp : ∀ M ∈ μ.support, M ⊆ L.toFinset := fun M hMs e he ↦
    List.mem_toFinset.mpr ((hM M hMs).mem_edges e he)
  rw [incidentSum_eq_sum]
  have h1 : ∀ e ∈ L.toFinset.filter (v ∈ ·),
      edgeProb μ e = ∑ M ∈ L.toFinset.powerset, if e ∈ M then (μ M).toReal else 0 :=
    fun e _ ↦ edgeProb_eq_sum_powerset hsupp e
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases hMs : M ∈ μ.support
  · by_cases hvm : vertMatched M v = true
    · obtain ⟨e₀, he₀M, hve₀⟩ := vertMatched_eq_true_iff.mp hvm
      have he₀_filt : e₀ ∈ L.toFinset.filter (v ∈ ·) :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((hM M hMs).mem_edges e₀ he₀M), hve₀⟩
      simp only [hvm, ↓reduceIte]
      rw [Finset.sum_eq_single e₀]
      · simp [he₀M]
      · intro e' he' hne
        have hnot : e' ∉ M := fun he'M ↦
          (hM M hMs).disjoint e' he'M e₀ he₀M hne v (Finset.mem_filter.mp he').2 hve₀
        simp [hnot]
      · intro habs; exact absurd he₀_filt habs
    · have hvmf : vertMatched M v = false := Bool.eq_false_iff.mpr hvm
      have hnone := vertMatched_eq_false_iff.mp hvmf
      simp only [hvmf, Bool.false_eq_true, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun e' he' ↦ ?_
      have hnot : e' ∉ M := fun he'M ↦ hnone e' he'M (Finset.mem_filter.mp he').2
      simp [hnot]
  · have h0 : μ M = 0 := by
      by_contra hne; exact hMs ((μ.mem_support_iff M).mpr hne)
    simp [h0]

theorem prob_vertMatched_false [DecidableEq V] {L : List (Sym2 V)}
    {μ : PMF (Finset (Sym2 V))} (hM : ∀ M ∈ μ.support, IsEdgeMatching L M) (v : V) :
    ∑ M ∈ L.toFinset.powerset, (if vertMatched M v = false then (μ M).toReal else 0) =
      1 - incidentSum L (edgeProb μ) v := by
  have hsupp : ∀ M ∈ μ.support, M ⊆ L.toFinset := fun M hMs e he ↦
    List.mem_toFinset.mpr ((hM M hMs).mem_edges e he)
  have htot := sum_powerset_pmf_eq_one hsupp
  have htrue := prob_vertMatched_true hM v
  have hsplit : ∑ M ∈ L.toFinset.powerset, (μ M).toReal =
      (∑ M ∈ L.toFinset.powerset, if vertMatched M v = true then (μ M).toReal else 0) +
      (∑ M ∈ L.toFinset.powerset, if vertMatched M v = false then (μ M).toReal else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    cases vertMatched M v <;> simp
  linarith

theorem mem_support_of_edgeProb_eq_one {S : Finset (Sym2 V)}
    {μ : PMF (Finset (Sym2 V))} (hsupp : ∀ M ∈ μ.support, M ⊆ S)
    {e : Sym2 V} (h1 : edgeProb μ e = 1) :
    ∀ M ∈ μ.support, e ∈ M := by
  classical
  intro M hMs
  by_contra hnot
  have hsum := sum_powerset_pmf_eq_one hsupp
  rw [edgeProb_eq_sum_powerset hsupp] at h1
  have hdiff : ∑ X ∈ S.powerset, ((μ X).toReal - if e ∈ X then (μ X).toReal else 0) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, h1, sub_self]
  have hnn : ∀ X ∈ S.powerset, 0 ≤ (μ X).toReal - if e ∈ X then (μ X).toReal else 0 := by
    intro X _
    by_cases hX : e ∈ X
    · simp [hX]
    · simp [hX, ENNReal.toReal_nonneg]
  have hM0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff M
    (Finset.mem_powerset.mpr (hsupp M hMs))
  simp only [hnot, ↓reduceIte, sub_zero] at hM0
  have hpos : 0 < (μ M).toReal :=
    ENNReal.toReal_pos ((μ.mem_support_iff M).mp hMs) (μ.apply_ne_top M)
  linarith

end CoinAndHelpers

section DisposalAndGrowing

variable {V : Type*}

/-- Independently retain edge `e` with probability `q`, or discard it with probability `1 - q`. -/
noncomputable def disposeOneKernel [DecidableEq V] (e : Sym2 V) (q : ℝ)
    (M : Finset (Sym2 V)) : PMF (Finset (Sym2 V)) :=
  if e ∈ M then
    (coinPMF q).map (fun keep : Bool ↦ if keep then M else M.erase e)
  else
    PMF.pure M

theorem disposeOneKernel_support_subset [DecidableEq V] (e : Sym2 V) (q : ℝ)
    (M M' : Finset (Sym2 V)) (hM' : M' ∈ (disposeOneKernel e q M).support) :
    M' ⊆ M := by
  unfold disposeOneKernel at hM'
  by_cases he : e ∈ M
  · simp only [he, ↓reduceIte, PMF.mem_support_map_iff] at hM'
    obtain ⟨b, _, rfl⟩ := hM'
    cases b
    · exact Finset.erase_subset e M
    · exact Finset.Subset.rfl
  · simp only [he, ↓reduceIte, PMF.mem_support_pure_iff] at hM'
    subst hM'; exact Finset.Subset.rfl

private theorem edgeProb_disposeOneKernel_self [DecidableEq V] (e : Sym2 V) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (M : Finset (Sym2 V)) :
    edgeProb (disposeOneKernel e q M) e = if e ∈ M then q else 0 := by
  unfold disposeOneKernel
  by_cases he : e ∈ M
  · simp only [he, ↓reduceIte]
    rw [edgeProb_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply]
    have hpre : (fun keep : Bool ↦ if keep then M else M.erase e) ⁻¹' {M' | e ∈ M'} = {true} := by
      ext b; cases b <;> simp [he]
    rw [hpre, PMF.toOuterMeasure_apply_singleton]
    exact coinPMF_true_toReal hq0 hq1
  · simp only [he, ↓reduceIte]
    rw [edgeProb_pure]; simp [he]

private theorem edgeProb_disposeOneKernel_ne [DecidableEq V] {e e' : Sym2 V} (hne : e' ≠ e)
    (q : ℝ) (M : Finset (Sym2 V)) :
    edgeProb (disposeOneKernel e q M) e' = if e' ∈ M then 1 else 0 := by
  unfold disposeOneKernel
  by_cases he : e ∈ M
  · simp only [he, ↓reduceIte]
    rw [edgeProb_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply]
    by_cases he' : e' ∈ M
    · have hpre : (fun keep : Bool ↦ if keep then M else M.erase e) ⁻¹'
          {M' | e' ∈ M'} = Set.univ := by
        ext b; cases b <;> simp [he', hne]
      rw [hpre, PMF.toOuterMeasure_apply, Set.indicator_univ, (coinPMF q).tsum_coe]; simp [he']
    · have hpre : (fun keep : Bool ↦ if keep then M else M.erase e) ⁻¹' {M' | e' ∈ M'} = ∅ := by
        ext b; cases b <;> simp [he']
      rw [hpre]; simp [he']
  · simp only [he, ↓reduceIte]
    exact edgeProb_pure M e'

/-- Sequential independent disposal over a list of edges `es`, reducing each `e ∈ es` from
`xOld e` to `xNew e`. -/
noncomputable def disposeListKernel [DecidableEq V]
    (xOld xNew : Sym2 V → ℝ) : List (Sym2 V) → Finset (Sym2 V) → PMF (Finset (Sym2 V))
  | [], M => PMF.pure M
  | e :: rest, M =>
      (disposeOneKernel e (safeDiv (xNew e) (xOld e)) M).bind (disposeListKernel xOld xNew rest)

theorem disposeListKernel_support_subset [DecidableEq V]
    (xOld xNew : Sym2 V → ℝ) (es : List (Sym2 V)) (M M' : Finset (Sym2 V))
    (hM' : M' ∈ (disposeListKernel xOld xNew es M).support) :
    M' ⊆ M := by
  induction es generalizing M with
  | nil =>
    rw [disposeListKernel, PMF.mem_support_pure_iff] at hM'
    subst hM'; exact Finset.Subset.rfl
  | cons e rest ih =>
    rw [disposeListKernel, PMF.mem_support_bind_iff] at hM'
    obtain ⟨M₁, hM₁, hM'⟩ := hM'
    exact (ih M₁ hM').trans (disposeOneKernel_support_subset e _ M M₁ hM₁)

theorem edgeProb_disposeListKernel [DecidableEq V]
    {S : Finset (Sym2 V)} {μ : PMF (Finset (Sym2 V))}
    (hsupp : ∀ M ∈ μ.support, M ⊆ S)
    {xOld xNew : Sym2 V → ℝ} {es : List (Sym2 V)} (hnodup : es.Nodup)
    (h0 : ∀ e ∈ es, 0 ≤ xNew e) (hle : ∀ e ∈ es, xNew e ≤ xOld e)
    (hmarg : ∀ e ∈ es, edgeProb μ e = xOld e) (e' : Sym2 V) :
    edgeProb (μ.bind (disposeListKernel xOld xNew es)) e' =
      if e' ∈ es then xNew e' else edgeProb μ e' := by
  induction es generalizing μ with
  | nil => simp [disposeListKernel]
  | cons e rest ih =>
    rw [List.nodup_cons] at hnodup
    have hbind : μ.bind (disposeListKernel xOld xNew (e :: rest)) =
        (μ.bind (disposeOneKernel e (safeDiv (xNew e) (xOld e)))).bind
          (disposeListKernel xOld xNew rest) := by
      simp [disposeListKernel, PMF.bind_bind]
    rw [hbind]
    set q := safeDiv (xNew e) (xOld e)
    have hxOld_nn : 0 ≤ xOld e := (h0 e (by simp)).trans (hle e (by simp))
    have hq0 : 0 ≤ q := safeDiv_nonneg (h0 e (by simp)) hxOld_nn
    have hq1 : q ≤ 1 := safeDiv_le_one hxOld_nn (hle e (by simp))
    have hsupp1 : ∀ M' ∈ (μ.bind (disposeOneKernel e q)).support, M' ⊆ S := by
      intro M' hM'
      rw [PMF.mem_support_bind_iff] at hM'
      obtain ⟨M, hM, h1⟩ := hM'
      exact (disposeOneKernel_support_subset e q M M' h1).trans (hsupp M hM)
    have hstep_self : edgeProb (μ.bind (disposeOneKernel e q)) e = xNew e := by
      rw [edgeProb_bind_eq_sum hsupp]
      have hrew : ∑ M ∈ S.powerset, (μ M).toReal * edgeProb (disposeOneKernel e q M) e =
          q * ∑ M ∈ S.powerset, if e ∈ M then (μ M).toReal else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        rw [edgeProb_disposeOneKernel_self e hq0 hq1]
        by_cases hm : e ∈ M
        · simp [hm]; ring
        · simp [hm]
      rw [hrew, ← edgeProb_eq_sum_powerset hsupp, hmarg e (by simp)]
      exact safeDiv_mul_cancel (h0 e (by simp)) (hle e (by simp))
    have hstep_ne : ∀ a, a ≠ e →
        edgeProb (μ.bind (disposeOneKernel e q)) a = edgeProb μ a := by
      intro a hne
      rw [edgeProb_bind_eq_sum hsupp, edgeProb_eq_sum_powerset hsupp]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [edgeProb_disposeOneKernel_ne hne q]
      by_cases hm : a ∈ M <;> simp [hm]
    rw [ih hsupp1 hnodup.2 (fun a ha ↦ h0 a (by simp [ha])) (fun a ha ↦ hle a (by simp [ha]))
      (fun a ha ↦ by
        rw [hstep_ne a (fun heq ↦ hnodup.1 (heq ▸ ha))]
        exact hmarg a (by simp [ha]))]
    by_cases he' : e' = e
    · subst he'
      simp [hnodup.1, hstep_self]
    · simp only [List.mem_cons, he', false_or]
      by_cases hr : e' ∈ rest
      · simp [hr]
      · simp [hr, hstep_ne e' he']

/-- Matching step for a growing edge (or isolated edge) `e = s(u, v)`. -/
noncomputable def matchGrowingKernel [DecidableEq V] (e : Sym2 V) (u v : V) (μu γ : ℝ)
    (M : Finset (Sym2 V)) : PMF (Finset (Sym2 V)) :=
  if vertMatched M u || vertMatched M v then
    PMF.pure M
  else
    (coinPMF (safeDiv γ (1 - μu))).map (fun take : Bool ↦ if take then insert e M else M)

theorem matchGrowingKernel_support_subset [DecidableEq V] (e : Sym2 V) (u v : V) (μu γ : ℝ)
    (M M' : Finset (Sym2 V)) (hM' : M' ∈ (matchGrowingKernel e u v μu γ M).support) :
    M' ⊆ insert e M := by
  unfold matchGrowingKernel at hM'
  cases hvm : (vertMatched M u || vertMatched M v)
  · simp only [hvm, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hM'
    obtain ⟨b, _, rfl⟩ := hM'
    cases b
    · exact Finset.subset_insert e M
    · exact Finset.Subset.rfl
  · simp only [hvm, ↓reduceIte, PMF.mem_support_pure_iff] at hM'
    rw [hM']; exact Finset.subset_insert e M

theorem matchGrowingKernel_support_matching [DecidableEq V] {L : List (Sym2 V)}
    {e : Sym2 V} {u v : V} (heq : e = s(u, v)) (huv : u ≠ v) (μu γ : ℝ) {M M' : Finset (Sym2 V)}
    (hM : IsEdgeMatching L M)
    (hM' : M' ∈ (matchGrowingKernel e u v μu γ M).support) :
    IsEdgeMatching (L ++ [e]) M' := by
  subst heq
  unfold matchGrowingKernel at hM'
  cases hvm : (vertMatched M u || vertMatched M v)
  · simp only [hvm, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hM'
    have hvm' := Bool.or_eq_false_iff.mp hvm
    obtain ⟨b, _, rfl⟩ := hM'
    cases b
    · exact hM.mono fun _ he ↦ List.mem_append_left _ he
    · exact isEdgeMatching_insert hM huv hvm'.1 hvm'.2
  · simp only [hvm, ↓reduceIte, PMF.mem_support_pure_iff] at hM'
    rw [hM']; exact hM.mono fun _ he ↦ List.mem_append_left _ he

theorem edgeProb_matchGrowingKernel_old [DecidableEq V] {L : List (Sym2 V)}
    {μ : PMF (Finset (Sym2 V))} (hM : ∀ M ∈ μ.support, IsEdgeMatching L M)
    {e e' : Sym2 V} (hne : e' ≠ e) (u v : V) (μu γ : ℝ) :
    edgeProb (μ.bind (matchGrowingKernel e u v μu γ)) e' = edgeProb μ e' := by
  have hsupp : ∀ M ∈ μ.support, M ⊆ L.toFinset := fun M hMs a ha ↦
    List.mem_toFinset.mpr ((hM M hMs).mem_edges a ha)
  rw [edgeProb_bind_eq_sum hsupp, edgeProb_eq_sum_powerset hsupp]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have h1 : edgeProb (matchGrowingKernel e u v μu γ M) e' = if e' ∈ M then 1 else 0 := by
    unfold matchGrowingKernel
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

theorem edgeProb_matchGrowingKernel_new [DecidableEq V] {L : List (Sym2 V)}
    {μ : PMF (Finset (Sym2 V))} (hM : ∀ M ∈ μ.support, IsEdgeMatching L M)
    {e : Sym2 V} {u v : V} (heq : e = s(u, v)) (hv : v ∉ activeVerts L)
    {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hfeas : incidentSum L (edgeProb μ) u + γ ≤ 1) :
    edgeProb (μ.bind (matchGrowingKernel e u v (incidentSum L (edgeProb μ) u) γ)) e = γ := by
  subst heq
  have hsupp : ∀ M ∈ μ.support, M ⊆ L.toFinset := fun M hMs a ha ↦
    List.mem_toFinset.mpr ((hM M hMs).mem_edges a ha)
  set μu := incidentSum L (edgeProb μ) u
  set p := safeDiv γ (1 - μu)
  have h1sub : 0 ≤ 1 - μu := by linarith
  have hp0 : 0 ≤ p := safeDiv_nonneg hγ0 h1sub
  have hp1 : p ≤ 1 := safeDiv_le_one h1sub (by linarith)
  rw [edgeProb_bind_eq_sum hsupp]
  have hterm : ∑ M ∈ L.toFinset.powerset,
      (μ M).toReal * edgeProb (matchGrowingKernel s(u, v) u v μu γ M) s(u, v) =
      p * ∑ M ∈ L.toFinset.powerset,
        if vertMatched M u = false then (μ M).toReal else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    by_cases hMs : M ∈ μ.support
    · have hvM : vertMatched M v = false := by
        rw [vertMatched_eq_false_iff]
        intro e' he' hve'
        exact hv (mem_activeVerts_iff.mpr ⟨e', (hM M hMs).mem_edges e' he', hve'⟩)
      have hnot : s(u, v) ∉ M := fun hmem ↦
        hv (mem_activeVerts_iff.mpr ⟨s(u, v), (hM M hMs).mem_edges _ hmem, by simp⟩)
      unfold matchGrowingKernel
      rw [hvM, Bool.or_false]
      cases huM : vertMatched M u with
      | true =>
        simp only [↓reduceIte, Bool.true_eq_false, mul_zero]
        rw [edgeProb_pure]; simp [hnot]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [edgeProb_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply]
        have hpre : (fun take : Bool ↦ if take then insert s(u, v) M else M) ⁻¹'
            {M' | s(u, v) ∈ M'} = {true} := by
          ext b; cases b <;> simp [hnot]
        rw [hpre, PMF.toOuterMeasure_apply_singleton, coinPMF_true_toReal hp0 hp1]
        ring
    · have h0 : μ M = 0 := by
        by_contra hne; exact hMs ((μ.mem_support_iff M).mpr hne)
      simp [h0]
  rw [hterm, prob_vertMatched_false hM u]
  exact safeDiv_mul_cancel hγ0 (by linarith)

private theorem exists_grow_endpoints {L : List (Sym2 V)} {e : Sym2 V}
    (hLe : IsGrowingTreeArrival (L ++ [e])) :
    ∃ u v, e = s(u, v) ∧ u ≠ v ∧ v ∉ activeVerts L := by
  by_cases hnil : L = []
  · subst hnil
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by
        have := hLe.simple.not_isDiag s(u, v) (by simp)
        simpa [Sym2.mk_isDiag_iff] using this
      exact ⟨u, v, rfl, huv, by simp⟩
  · have hpos : 0 < L.length := List.length_pos_iff.mpr hnil
    obtain ⟨u, v, heq, hu, hv⟩ := hLe.grow L.length hpos (by simp)
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton] at heq
    rw [List.take_left] at hu hv
    exact ⟨u, v, heq, fun h ↦ hv (h ▸ hu), hv⟩

/-- Stepwise randomized rounding of a growing-tree fractional algorithm (Section 3.2,
`lem:rounding1`). -/
noncomputable def roundGrowingTreeAlg [DecidableEq V]
    (A : FracOnlineAlg V IsGrowingTreeArrival) : RandOnlineAlg V IsGrowingTreeArrival where
  step L e M := by
    classical
    exact
      if h : ∃ u v, e = s(u, v) ∧ u ≠ v ∧ v ∉ activeVerts L then
        let u := h.choose
        let v := h.choose_spec.choose
        let xOld := A.frac L
        let xNew := A.frac (L ++ [e])
        (disposeListKernel xOld xNew L M).bind
          (matchGrowingKernel e u v (incidentSum L xNew u) (xNew e))
      else
        PMF.pure M
  step_matching L e M hLe hM M' hM' := by
    have hgt := exists_grow_endpoints hLe
    dsimp only at hM'
    simp only [hgt, ↓reduceDIte, PMF.mem_support_bind_iff] at hM'
    obtain ⟨M₁, hM₁, hM₂⟩ := hM'
    have hM₁_match : IsEdgeMatching L M₁ :=
      hM.subset (disposeListKernel_support_subset _ _ L M M₁ hM₁)
    have heq := hgt.choose_spec.choose_spec.1
    have huv := hgt.choose_spec.choose_spec.2.1
    exact matchGrowingKernel_support_matching heq huv _ _ hM₁_match hM₂
  step_disposal L e M _ _ M' hM' := by
    dsimp only at hM'
    by_cases hgt : ∃ u v, e = s(u, v) ∧ u ≠ v ∧ v ∉ activeVerts L
    · simp only [hgt, ↓reduceDIte, PMF.mem_support_bind_iff] at hM'
      obtain ⟨M₁, hM₁, hM₂⟩ := hM'
      have h1 := disposeListKernel_support_subset _ _ L M M₁ hM₁
      have h2 := matchGrowingKernel_support_subset e _ _ _ _ M₁ M' hM₂
      exact h2.trans (Finset.insert_subset_insert e h1)
    · simp only [hgt, ↓reduceDIte, PMF.mem_support_pure_iff] at hM'
      rw [hM']; exact Finset.subset_insert e M

theorem roundGrowingTreeAlg_marginal [DecidableEq V]
    (A : FracOnlineAlg V IsGrowingTreeArrival) :
    ∀ L, IsGrowingTreeArrival L → ∀ e, edgeProb ((roundGrowingTreeAlg A).run L) e = A.frac L e := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro hnil e
    have h0 : A.frac [] e = 0 := (A.feasible [] hnil).zero_of_notMem e (by simp)
    rw [h0, (roundGrowingTreeAlg A).run_nil, edgeProb_pure]
    simp
  | append_singleton L e ih =>
    intro hLe e'
    have hL : IsGrowingTreeArrival L := hLe.of_append_singleton
    have hpre : ∀ (L₁ : List (Sym2 V)) (e₁ : Sym2 V),
        IsGrowingTreeArrival (L₁ ++ [e₁]) → IsGrowingTreeArrival L₁ :=
      fun _ _ h ↦ h.of_append_singleton
    have hM_L := (roundGrowingTreeAlg A).support_run_isMatching hpre L hL
    have hsupp_L : ∀ M ∈ ((roundGrowingTreeAlg A).run L).support, M ⊆ L.toFinset :=
      fun M hMs a ha ↦ List.mem_toFinset.mpr ((hM_L M hMs).mem_edges a ha)
    have hgt := exists_grow_endpoints hLe
    rw [(roundGrowingTreeAlg A).run_append_singleton]
    have hstep_eq : ((roundGrowingTreeAlg A).run L).bind ((roundGrowingTreeAlg A).step L e) =
        (((roundGrowingTreeAlg A).run L).bind
          (disposeListKernel (A.frac L) (A.frac (L ++ [e])) L)).bind
            (matchGrowingKernel e hgt.choose hgt.choose_spec.choose
              (incidentSum L (A.frac (L ++ [e])) hgt.choose) (A.frac (L ++ [e]) e)) := by
      rw [PMF.bind_bind]; congr 1; funext M
      dsimp [roundGrowingTreeAlg]; simp only [hgt, ↓reduceDIte]
    rw [hstep_eq]
    set u := hgt.choose
    set v := hgt.choose_spec.choose
    have heq : e = s(u, v) := hgt.choose_spec.choose_spec.1
    have hv : v ∉ activeVerts L := hgt.choose_spec.choose_spec.2.2
    set μ₁ := ((roundGrowingTreeAlg A).run L).bind
      (disposeListKernel (A.frac L) (A.frac (L ++ [e])) L)
    have hM₁ : ∀ M ∈ μ₁.support, IsEdgeMatching L M := fun M hM ↦ by
      rw [PMF.mem_support_bind_iff] at hM; obtain ⟨M₀, hM₀, hd⟩ := hM
      exact (hM_L M₀ hM₀).subset (disposeListKernel_support_subset _ _ L M₀ M hd)
    have hmarg₁ : ∀ a, edgeProb μ₁ a = if a ∈ L then A.frac (L ++ [e]) a else 0 := fun a ↦ by
      rw [edgeProb_disposeListKernel hsupp_L hL.simple.nodup
        (fun x _ ↦ (A.feasible _ hLe).nonneg x)
        (fun x hx ↦ A.disposal L e hLe x hx)
        (fun x _ ↦ ih hL x)]
      by_cases ha : a ∈ L
      · simp [ha]
      · simp [ha, ih hL a, (A.feasible L hL).zero_of_notMem a ha]
    have hμu_eq : incidentSum L (edgeProb μ₁) u = incidentSum L (A.frac (L ++ [e])) u :=
      incidentSum_congr fun a ha _ ↦ by simp [hmarg₁ a, ha]
    by_cases he' : e' = e
    · subst e'
      have he_notL : e ∉ L := fun hmem ↦
        hv (mem_activeVerts_iff.mpr ⟨e, hmem, by rw [heq]; simp⟩)
      have hfeas_u : incidentSum L (edgeProb μ₁) u + A.frac (L ++ [e]) e ≤ 1 := by
        rw [hμu_eq, ← incidentSum_append_singleton he_notL _ (by rw [heq]; simp)]
        exact (A.feasible (L ++ [e]) hLe).incident_le_one u
      rw [← hμu_eq]
      exact edgeProb_matchGrowingKernel_new hM₁ heq hv ((A.feasible _ hLe).nonneg _) hfeas_u
    · rw [edgeProb_matchGrowingKernel_old hM₁ he', hmarg₁ e']
      by_cases he'L : e' ∈ L
      · simp [he'L]
      · simp only [he'L, ↓reduceIte]; symm
        exact (A.feasible (L ++ [e]) hLe).zero_of_notMem e' (by simp [he'L, he'])

/-- Lemma `lem:rounding1` (`main.tex:310-316`): For online MCM with free disposal on Growing
Trees, every `c`-competitive fractional algorithm yields a `c`-competitive randomized algorithm. -/
theorem rounding_growingTree [DecidableEq V] {c : ℝ}
    (A : FracOnlineAlg V IsGrowingTreeArrival) (hA : A.IsCompetitive c) :
    ∃ R : RandOnlineAlg V IsGrowingTreeArrival, R.IsCompetitive c := by
  refine ⟨roundGrowingTreeAlg A, ?_⟩
  rw [RandOnlineAlg.isCompetitive_iff]
  intro L hL M hM
  have hpre : ∀ (L₁ : List (Sym2 V)) (e₁ : Sym2 V),
      IsGrowingTreeArrival (L₁ ++ [e₁]) → IsGrowingTreeArrival L₁ :=
    fun _ _ h ↦ h.of_append_singleton
  have hsupp : ∀ M' ∈ ((roundGrowingTreeAlg A).run L).support, M' ⊆ L.toFinset :=
    fun M' hM' a ha ↦ List.mem_toFinset.mpr
      (((roundGrowingTreeAlg A).support_run_isMatching hpre L hL M' hM').mem_edges a ha)
  rw [expectedMatchingCard_eq_sum_edgeProb hsupp]
  have heq : ∑ e ∈ L.toFinset, edgeProb ((roundGrowingTreeAlg A).run L) e =
      fracCard L (A.frac L) := by
    rw [fracCard_eq_sum]
    exact Finset.sum_congr rfl fun e _ ↦ roundGrowingTreeAlg_marginal A L hL e
  rw [heq]
  exact (FracOnlineAlg.isCompetitive_iff.mp hA) L hL M hM

/-- Weighted growing-tree lossless rounding (also preserving ordinality). -/
noncomputable def roundWeightedGrowingTreeAlg [DecidableEq V]
    (A : WeightedFracOnlineAlg V IsWeightedGrowingTreeArrival) :
    WeightedRandOnlineAlg V IsWeightedGrowingTreeArrival where
  step L p M := by
    classical
    exact
      if h : ∃ u v, p.1 = s(u, v) ∧ u ≠ v ∧ v ∉ activeVerts (arrivalEdges L) then
        let u := h.choose
        let v := h.choose_spec.choose
        let xOld := A.frac L
        let xNew := A.frac (L ++ [p])
        (disposeListKernel xOld xNew (arrivalEdges L) M).bind
          (matchGrowingKernel p.1 u v (incidentSum (arrivalEdges L) xNew u) (xNew p.1))
      else
        PMF.pure M
  step_matching L p M hLp hM M' hM' := by
    have hgtA : IsGrowingTreeArrival (arrivalEdges L ++ [p.1]) := by
      simpa [arrivalEdges_append, arrivalEdges_singleton] using hLp.growingTree
    have hgt := exists_grow_endpoints hgtA
    dsimp only at hM'
    simp only [hgt, ↓reduceDIte, PMF.mem_support_bind_iff] at hM'
    obtain ⟨M₁, hM₁, hM₂⟩ := hM'
    have hM₁_match : IsEdgeMatching (arrivalEdges L) M₁ :=
      hM.subset (disposeListKernel_support_subset _ _ (arrivalEdges L) M M₁ hM₁)
    have heq := hgt.choose_spec.choose_spec.1
    have huv := hgt.choose_spec.choose_spec.2.1
    rw [arrivalEdges_append, arrivalEdges_singleton]
    exact matchGrowingKernel_support_matching heq huv _ _ hM₁_match hM₂
  step_disposal L p M _ _ M' hM' := by
    dsimp only at hM'
    by_cases hgt : ∃ u v, p.1 = s(u, v) ∧ u ≠ v ∧ v ∉ activeVerts (arrivalEdges L)
    · simp only [hgt, ↓reduceDIte, PMF.mem_support_bind_iff] at hM'
      obtain ⟨M₁, hM₁, hM₂⟩ := hM'
      have h1 := disposeListKernel_support_subset _ _ (arrivalEdges L) M M₁ hM₁
      have h2 := matchGrowingKernel_support_subset p.1 _ _ _ _ M₁ M' hM₂
      exact h2.trans (Finset.insert_subset_insert p.1 h1)
    · simp only [hgt, ↓reduceDIte, PMF.mem_support_pure_iff] at hM'
      rw [hM']; exact Finset.subset_insert p.1 M

theorem roundWeightedGrowingTreeAlg_isOrdinal [DecidableEq V]
    (A : WeightedFracOnlineAlg V IsWeightedGrowingTreeArrival) (hord : A.IsOrdinal) :
    (roundWeightedGrowingTreeAlg A).IsOrdinal := by
  rw [WeightedRandOnlineAlg.isOrdinal_iff]
  intro L₁
  induction L₁ using List.reverseRecOn with
  | nil =>
    intro L₂ _ _ hsame
    have hnil2 : L₂ = [] := List.length_eq_zero_iff.mp hsame.length_eq.symm
    rw [hnil2]
  | append_singleton pre₁ p₁ ih =>
    intro L₂ h1 h2 hsame
    cases L₂ using List.reverseRecOn with
    | nil =>
      have := hsame.length_eq
      simp at this
    | append_singleton pre₂ p₂ =>
      have hlen_p1 : pre₁.length = pre₂.length := by
        have := hsame.length_eq
        simpa using this
      have htake1 : (pre₁ ++ [p₁]).take pre₁.length = pre₁ := List.take_left
      have htake2 : (pre₂ ++ [p₂]).take pre₁.length = pre₂ := by
        rw [hlen_p1]; exact List.take_left
      have hpre1 : IsWeightedGrowingTreeArrival pre₁ := htake1 ▸ h1.take pre₁.length
      have hpre2 : IsWeightedGrowingTreeArrival pre₂ := htake2 ▸ h2.take pre₁.length
      have hsame_pre : SameWeightOrder pre₁ pre₂ := htake1 ▸ htake2 ▸ hsame.take pre₁.length
      have hrun_eq := ih pre₂ hpre1 hpre2 hsame_pre
      have hedges_pre : arrivalEdges pre₁ = arrivalEdges pre₂ := hsame_pre.edges_eq
      have hp_eq : p₁.1 = p₂.1 := by
        have hfull := hsame.edges_eq
        rw [arrivalEdges_append, arrivalEdges_append, hedges_pre] at hfull
        simpa [arrivalEdges_singleton] using List.append_cancel_left hfull
      have hord' := WeightedFracOnlineAlg.isOrdinal_iff.mp hord
      have hfrac_pre : A.frac pre₁ = A.frac pre₂ := hord' pre₁ pre₂ hpre1 hpre2 hsame_pre
      have hfrac_full : A.frac (pre₁ ++ [p₁]) = A.frac (pre₂ ++ [p₂]) :=
        hord' (pre₁ ++ [p₁]) (pre₂ ++ [p₂]) h1 h2 hsame
      rw [(roundWeightedGrowingTreeAlg A).run_append_singleton,
        (roundWeightedGrowingTreeAlg A).run_append_singleton, hrun_eq]
      congr 1; funext M
      dsimp [roundWeightedGrowingTreeAlg]
      have hcongr : ∀ (E₁ E₂ : List (Sym2 V)) (e₁ e₂ : Sym2 V) (x₁ x₂ y₁ y₂ : Sym2 V → ℝ),
          E₁ = E₂ → e₁ = e₂ → x₁ = x₂ → y₁ = y₂ →
          (by
            classical
            exact
              if h : ∃ u v, e₁ = s(u, v) ∧ u ≠ v ∧ v ∉ activeVerts E₁ then
                (disposeListKernel x₁ y₁ E₁ M).bind
                  (matchGrowingKernel e₁ h.choose h.choose_spec.choose
                    (incidentSum E₁ y₁ h.choose) (y₁ e₁))
              else PMF.pure M) =
          (by
            classical
            exact
              if h : ∃ u v, e₂ = s(u, v) ∧ u ≠ v ∧ v ∉ activeVerts E₂ then
                (disposeListKernel x₂ y₂ E₂ M).bind
                  (matchGrowingKernel e₂ h.choose h.choose_spec.choose
                    (incidentSum E₂ y₂ h.choose) (y₂ e₂))
              else PMF.pure M) := by
        rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
      exact hcongr _ _ _ _ _ _ _ _ hedges_pre hp_eq hfrac_pre hfrac_full

theorem roundWeightedGrowingTreeAlg_marginal [DecidableEq V]
    (A : WeightedFracOnlineAlg V IsWeightedGrowingTreeArrival) :
    ∀ L, IsWeightedGrowingTreeArrival L →
      ∀ e, edgeProb ((roundWeightedGrowingTreeAlg A).run L) e = A.frac L e := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro hnil e
    have h0 : A.frac [] e = 0 := (A.feasible [] hnil).zero_of_notMem e (by simp)
    rw [h0, (roundWeightedGrowingTreeAlg A).run_nil, edgeProb_pure]
    simp
  | append_singleton L p ih =>
    intro hLp e'
    have hL : IsWeightedGrowingTreeArrival L := hLp.of_append_singleton
    have hpre : ∀ (L₁ : List (Sym2 V × ℝ)) (p₁ : Sym2 V × ℝ),
        IsWeightedGrowingTreeArrival (L₁ ++ [p₁]) → IsWeightedGrowingTreeArrival L₁ :=
      fun _ _ h ↦ h.of_append_singleton
    have hM_L := (roundWeightedGrowingTreeAlg A).support_run_isMatching hpre L hL
    have hsupp_L : ∀ M ∈ ((roundWeightedGrowingTreeAlg A).run L).support,
        M ⊆ (arrivalEdges L).toFinset :=
      fun M hMs a ha ↦ List.mem_toFinset.mpr ((hM_L M hMs).mem_edges a ha)
    have hgtA : IsGrowingTreeArrival (arrivalEdges L ++ [p.1]) := by
      simpa [arrivalEdges_append, arrivalEdges_singleton] using hLp.growingTree
    have hgt := exists_grow_endpoints hgtA
    rw [(roundWeightedGrowingTreeAlg A).run_append_singleton]
    have hstep_eq :
        ((roundWeightedGrowingTreeAlg A).run L).bind ((roundWeightedGrowingTreeAlg A).step L p) =
          (((roundWeightedGrowingTreeAlg A).run L).bind
            (disposeListKernel (A.frac L) (A.frac (L ++ [p])) (arrivalEdges L))).bind
              (matchGrowingKernel p.1 hgt.choose hgt.choose_spec.choose
                (incidentSum (arrivalEdges L) (A.frac (L ++ [p])) hgt.choose)
                (A.frac (L ++ [p]) p.1)) := by
      rw [PMF.bind_bind]; congr 1; funext M
      dsimp [roundWeightedGrowingTreeAlg]; simp only [hgt, ↓reduceDIte]
    rw [hstep_eq]
    set u := hgt.choose
    set v := hgt.choose_spec.choose
    have heq : p.1 = s(u, v) := hgt.choose_spec.choose_spec.1
    have hv : v ∉ activeVerts (arrivalEdges L) := hgt.choose_spec.choose_spec.2.2
    set μ₁ := ((roundWeightedGrowingTreeAlg A).run L).bind
      (disposeListKernel (A.frac L) (A.frac (L ++ [p])) (arrivalEdges L))
    have hM₁ : ∀ M ∈ μ₁.support, IsEdgeMatching (arrivalEdges L) M := fun M hM ↦ by
      rw [PMF.mem_support_bind_iff] at hM; obtain ⟨M₀, hM₀, hd⟩ := hM
      exact (hM_L M₀ hM₀).subset (disposeListKernel_support_subset _ _ (arrivalEdges L) M₀ M hd)
    have hmarg₁ : ∀ a, edgeProb μ₁ a = if a ∈ arrivalEdges L then A.frac (L ++ [p]) a else 0 := by
      intro a
      rw [edgeProb_disposeListKernel hsupp_L hL.growingTree.simple.nodup
        (fun x _ ↦ (A.feasible _ hLp).nonneg x)
        (fun x hx ↦ A.disposal L p hLp x hx)
        (fun x _ ↦ ih hL x)]
      by_cases ha : a ∈ arrivalEdges L
      · simp [ha]
      · simp [ha, ih hL a, (A.feasible L hL).zero_of_notMem a ha]
    have hμu_eq : incidentSum (arrivalEdges L) (edgeProb μ₁) u =
        incidentSum (arrivalEdges L) (A.frac (L ++ [p])) u :=
      incidentSum_congr fun a ha _ ↦ by simp [hmarg₁ a, ha]
    by_cases he' : e' = p.1
    · subst e'
      have he_notL : p.1 ∉ arrivalEdges L := fun hmem ↦
        hv (mem_activeVerts_iff.mpr ⟨p.1, hmem, by rw [heq]; simp⟩)
      have hfeas_u : incidentSum (arrivalEdges L) (edgeProb μ₁) u + A.frac (L ++ [p]) p.1 ≤ 1 := by
        rw [hμu_eq, ← incidentSum_append_singleton he_notL _ (by rw [heq]; simp)]
        have htot := (A.feasible (L ++ [p]) hLp).incident_le_one u
        rwa [arrivalEdges_append, arrivalEdges_singleton] at htot
      rw [← hμu_eq]
      exact edgeProb_matchGrowingKernel_new hM₁ heq hv ((A.feasible _ hLp).nonneg _) hfeas_u
    · rw [edgeProb_matchGrowingKernel_old hM₁ he', hmarg₁ e']
      by_cases he'L : e' ∈ arrivalEdges L
      · simp [he'L]
      · simp only [he'L, ↓reduceIte]; symm
        exact (A.feasible (L ++ [p]) hLp).zero_of_notMem e'
          (by simp [arrivalEdges_append, arrivalEdges_singleton, he'L, he'])

/-- Weighted & ordinal version of Lemma `lem:rounding1`: any `c`-competitive ordinal fractional
algorithm for MWM on Growing Trees yields a `c`-competitive ordinal randomized algorithm. -/
theorem rounding_weightedGrowingTree [DecidableEq V] {c : ℝ}
    (A : WeightedFracOnlineAlg V IsWeightedGrowingTreeArrival)
    (hA : A.IsCompetitive c) (hord : A.IsOrdinal) :
    ∃ R : WeightedRandOnlineAlg V IsWeightedGrowingTreeArrival,
      R.IsCompetitive c ∧ R.IsOrdinal := by
  refine ⟨roundWeightedGrowingTreeAlg A, ?_, roundWeightedGrowingTreeAlg_isOrdinal A hord⟩
  rw [WeightedRandOnlineAlg.isCompetitive_iff]
  intro L hL M hM
  have hpre : ∀ (L₁ : List (Sym2 V × ℝ)) (p₁ : Sym2 V × ℝ),
      IsWeightedGrowingTreeArrival (L₁ ++ [p₁]) → IsWeightedGrowingTreeArrival L₁ :=
    fun _ _ h ↦ h.of_append_singleton
  have hsupp : ∀ M' ∈ ((roundWeightedGrowingTreeAlg A).run L).support,
      M' ⊆ (arrivalEdges L).toFinset :=
    fun M' hM' a ha ↦ List.mem_toFinset.mpr
      (((roundWeightedGrowingTreeAlg A).support_run_isMatching hpre L hL M' hM').mem_edges a ha)
  rw [expectedMatchingWeight_eq_sum_edgeProb hsupp]
  have heq : ∑ e ∈ (arrivalEdges L).toFinset,
      edgeProb ((roundWeightedGrowingTreeAlg A).run L) e * edgeWeight L e =
      fracWeight L (A.frac L) := by
    rw [fracWeight_eq_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [roundWeightedGrowingTreeAlg_marginal A L hL e]
  rw [heq]
  exact (WeightedFracOnlineAlg.isCompetitive_iff.mp hA) L hL M hM

end DisposalAndGrowing

section ComponentFactorization

variable {V : Type*}

/-- Edge `e` is an isolated edge (1-edge connected component) in `L` if `e ∈ L` and no other edge
in `L` shares a vertex with `e`. -/
structure IsIsolatedEdge (L : List (Sym2 V)) (e : Sym2 V) : Prop where
  /-- The edge arrived in `L`. -/
  mem : e ∈ L
  /-- No other edge in `L` shares an endpoint with `e`. -/
  disjoint_other : ∀ e' ∈ L, e' ≠ e → ∀ v, v ∈ e → v ∉ e'

/-- An edge `s(u, v)` is a non-trivial merging edge for forest `L` if both `u` and `v` are already
active in `L` and neither belongs to an isolated (1-edge) tree. -/
structure IsNonTrivialMerge (L : List (Sym2 V)) (u v : V) : Prop where
  /-- Endpoint `u` is already active in `L`. -/
  u_active : u ∈ activeVerts L
  /-- Endpoint `v` is already active in `L`. -/
  v_active : v ∈ activeVerts L
  /-- Endpoint `u` is not in a single-edge tree. -/
  u_not_isolated : ¬ ∃ e₁, u ∈ e₁ ∧ IsIsolatedEdge L e₁
  /-- Endpoint `v` is not in a single-edge tree. -/
  v_not_isolated : ¬ ∃ e₂, v ∈ e₂ ∧ IsIsolatedEdge L e₂

/-- Restrict a matching `M` to edges whose endpoints all satisfy `S v = b`. -/
def restrictSide [DecidableEq V] (S : V → Bool) (b : Bool) (M : Finset (Sym2 V)) :
    Finset (Sym2 V) :=
  M.filter (fun e ↦ ∀ v ∈ e.toFinset, S v = b)

theorem mem_restrictSide_iff [DecidableEq V] {S : V → Bool} {b : Bool}
    {M : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ restrictSide S b M ↔ e ∈ M ∧ ∀ v ∈ e.toFinset, S v = b := by
  simp [restrictSide]

theorem restrictSide_subset [DecidableEq V] (S : V → Bool) (b : Bool) (M : Finset (Sym2 V)) :
    restrictSide S b M ⊆ M :=
  Finset.filter_subset _ _

theorem restrictSide_mono [DecidableEq V] (S : V → Bool) (b : Bool)
    {M₁ M₂ : Finset (Sym2 V)} (h : M₁ ⊆ M₂) :
    restrictSide S b M₁ ⊆ restrictSide S b M₂ :=
  Finset.filter_subset_filter _ h

/-- A Boolean vertex partition `S` respects connected components of `graphOfEdges L`. -/
def IsClosedColoring (L : List (Sym2 V)) (S : V → Bool) : Prop :=
  ∀ u v, (graphOfEdges L).Adj u v → S u = S v

theorem isClosedColoring_iff {L : List (Sym2 V)} {S : V → Bool} :
    IsClosedColoring L S ↔ ∀ u v, (graphOfEdges L).Adj u v → S u = S v := by rfl

theorem side_of_mem_closed [DecidableEq V] {L : List (Sym2 V)} {S : V → Bool}
    (hL : IsSimpleArrival L) (hS : IsClosedColoring L S)
    {e : Sym2 V} (he : e ∈ L) :
    (∀ v ∈ e.toFinset, S v = true) ∨ (∀ v ∈ e.toFinset, S v = false) := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hL.not_isDiag s(u, v) he
    have hSuv : S u = S v := (isClosedColoring_iff.mp hS) u v (graphOfEdges_adj.mpr ⟨huv, he⟩)
    cases hSu : S u
    · right
      intro w hw
      rw [Sym2.mem_toFinset, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact hSu
      · exact hSuv.symm.trans hSu
    · left
      intro w hw
      rw [Sym2.mem_toFinset, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact hSu
      · exact hSuv.symm.trans hSu

theorem union_restrictSide [DecidableEq V] {L : List (Sym2 V)} {S : V → Bool}
    (hL : IsSimpleArrival L) (hS : IsClosedColoring L S)
    {M : Finset (Sym2 V)} (hsub : M ⊆ L.toFinset) :
    restrictSide S true M ∪ restrictSide S false M = M := by
  ext e
  simp only [Finset.mem_union, mem_restrictSide_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro he
    rcases side_of_mem_closed hL hS (List.mem_toFinset.mp (hsub he)) with ht | hf
    · exact Or.inl ⟨he, ht⟩
    · exact Or.inr ⟨he, hf⟩

theorem restrictSide_union_left [DecidableEq V] (S : V → Bool)
    {M₁ M₂ : Finset (Sym2 V)}
    (h₁ : ∀ e ∈ M₁, ∀ v ∈ e.toFinset, S v = true)
    (h₂ : ∀ e ∈ M₂, ∀ v ∈ e.toFinset, S v = false) :
    restrictSide S true (M₁ ∪ M₂) = M₁ := by
  ext e
  simp only [mem_restrictSide_iff, Finset.mem_union]
  constructor
  · rintro ⟨h1 | h2, ht⟩
    · exact h1
    · exfalso
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e)
      have hT := ht v hv; have hF := h₂ e h2 v hv; rw [hT] at hF; exact Bool.noConfusion hF
  · intro he; exact ⟨Or.inl he, h₁ e he⟩

theorem restrictSide_union_right [DecidableEq V] (S : V → Bool)
    {M₁ M₂ : Finset (Sym2 V)}
    (h₁ : ∀ e ∈ M₁, ∀ v ∈ e.toFinset, S v = true)
    (h₂ : ∀ e ∈ M₂, ∀ v ∈ e.toFinset, S v = false) :
    restrictSide S false (M₁ ∪ M₂) = M₂ := by
  ext e
  simp only [mem_restrictSide_iff, Finset.mem_union]
  constructor
  · rintro ⟨h1 | h2, hf⟩
    · exfalso
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e)
      have hT := h₁ e h1 v hv; have hF := hf v hv; rw [hT] at hF; exact Bool.noConfusion hF
    · exact h2
  · intro he; exact ⟨Or.inr he, h₂ e he⟩

/-- Component-wise product distribution invariant: for every component-respecting partition
`S : V → Bool` of `graphOfEdges L`, the matching distribution `μ` factors as the product of its
restrictions to the `true`-side and `false`-side. -/
def ComponentFactorizes [DecidableEq V] (L : List (Sym2 V)) (μ : PMF (Finset (Sym2 V))) : Prop :=
  ∀ (S : V → Bool), IsClosedColoring L S →
    ∀ M₁ M₂ : Finset (Sym2 V),
      (∀ e ∈ M₁, ∀ v ∈ e.toFinset, S v = true) →
      (∀ e ∈ M₂, ∀ v ∈ e.toFinset, S v = false) →
      μ (M₁ ∪ M₂) = (μ.map (restrictSide S true)) M₁ * (μ.map (restrictSide S false)) M₂

theorem componentFactorizes_iff [DecidableEq V] {L : List (Sym2 V)}
    {μ : PMF (Finset (Sym2 V))} :
    ComponentFactorizes L μ ↔
      ∀ (S : V → Bool), IsClosedColoring L S →
        ∀ M₁ M₂ : Finset (Sym2 V),
          (∀ e ∈ M₁, ∀ v ∈ e.toFinset, S v = true) →
          (∀ e ∈ M₂, ∀ v ∈ e.toFinset, S v = false) →
          μ (M₁ ∪ M₂) = (μ.map (restrictSide S true)) M₁ * (μ.map (restrictSide S false)) M₂ := by
  rfl

theorem componentFactorizes_pure_empty [DecidableEq V] :
    ComponentFactorizes ([] : List (Sym2 V)) (PMF.pure ∅) := by
  intro S _ M₁ M₂ _ _
  rw [PMF.pure_map, PMF.pure_map]
  simp only [restrictSide, Finset.filter_empty, PMF.pure_apply]
  by_cases h1 : M₁ = ∅ <;> by_cases h2 : M₂ = ∅ <;> simp [h1, h2]

theorem sum_powerset_split [DecidableEq V] {β : Type*} [AddCommMonoid β]
    {L : List (Sym2 V)} {S : V → Bool}
    (hL : IsSimpleArrival L) (hS : IsClosedColoring L S)
    (f : Finset (Sym2 V) → β) :
    ∑ M ∈ L.toFinset.powerset, f M =
      ∑ A ∈ (restrictSide S true L.toFinset).powerset,
        ∑ B ∈ (restrictSide S false L.toFinset).powerset, f (A ∪ B) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun M _ ↦ (restrictSide S true M, restrictSide S false M))
    (fun M hM ↦ ?_) (fun M₁ h1 M₂ h2 heq ↦ ?_) (fun p hp ↦ ?_) (fun M hM ↦ ?_)
  · rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
    have hsub := Finset.mem_powerset.mp hM
    exact ⟨restrictSide_mono S true hsub, restrictSide_mono S false hsub⟩
  · have h1s := Finset.mem_powerset.mp h1
    have h2s := Finset.mem_powerset.mp h2
    have hfst : restrictSide S true M₁ = restrictSide S true M₂ := congrArg Prod.fst heq
    have hsnd : restrictSide S false M₁ = restrictSide S false M₂ := congrArg Prod.snd heq
    rw [← union_restrictSide hL hS h1s, ← union_restrictSide hL hS h2s, hfst, hsnd]
  · rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    have h1 : ∀ e ∈ p.1, ∀ v ∈ e.toFinset, S v = true := fun e he ↦
      (mem_restrictSide_iff.mp (hp.1 he)).2
    have h2 : ∀ e ∈ p.2, ∀ v ∈ e.toFinset, S v = false := fun e he ↦
      (mem_restrictSide_iff.mp (hp.2 he)).2
    refine ⟨p.1 ∪ p.2, Finset.mem_powerset.mpr (Finset.union_subset
      (hp.1.trans (restrictSide_subset S true _)) (hp.2.trans (restrictSide_subset S false _))), ?_⟩
    exact Prod.ext (restrictSide_union_left S h1 h2) (restrictSide_union_right S h1 h2)
  · rw [union_restrictSide hL hS (Finset.mem_powerset.mp hM)]

private theorem componentFactorizes_of_local_kernel_true [DecidableEq V]
    {L : List (Sym2 V)} (hL : IsSimpleArrival L)
    {μ : PMF (Finset (Sym2 V))} (hsupp : ∀ M ∈ μ.support, M ⊆ L.toFinset)
    (hfac : ComponentFactorizes L μ)
    {S : V → Bool} (hSL : IsClosedColoring L S)
    {K : Finset (Sym2 V) → PMF (Finset (Sym2 V))}
    (hKloc : ∀ M₁ M₂ : Finset (Sym2 V),
      M₁ ⊆ L.toFinset → M₂ ⊆ L.toFinset →
      (∀ e ∈ M₁, ∀ v ∈ e.toFinset, S v = true) →
      (∀ e ∈ M₂, ∀ v ∈ e.toFinset, S v = false) →
      K (M₁ ∪ M₂) = (K M₁).map (· ∪ M₂) ∧
      (∀ M₁' ∈ (K M₁).support, ∀ e ∈ M₁', ∀ v ∈ e.toFinset, S v = true)) :
    ∀ M₁' M₂' : Finset (Sym2 V),
      (∀ e ∈ M₁', ∀ v ∈ e.toFinset, S v = true) →
      (∀ e ∈ M₂', ∀ v ∈ e.toFinset, S v = false) →
      (μ.bind K) (M₁' ∪ M₂') =
        ((μ.bind K).map (restrictSide S true)) M₁' *
        ((μ.bind K).map (restrictSide S false)) M₂' := by
  intro M₁' M₂' h₁' h₂'
  set μT := μ.map (restrictSide S true)
  set μF := μ.map (restrictSide S false)
  set ET := restrictSide S true L.toFinset
  set EF := restrictSide S false L.toFinset
  have h1_supp : ∀ M ∈ μ.support, restrictSide S true M ⊆ L.toFinset := fun M hM ↦
    (restrictSide_subset S true M).trans (hsupp M hM)
  have h2_supp : ∀ M ∈ μ.support, restrictSide S false M ⊆ L.toFinset := fun M hM ↦
    (restrictSide_subset S false M).trans (hsupp M hM)
  have hT_side : ∀ M, ∀ e ∈ restrictSide S true M, ∀ v ∈ e.toFinset, S v = true :=
    fun _ _ he ↦ (mem_restrictSide_iff.mp he).2
  have hF_side : ∀ M, ∀ e ∈ restrictSide S false M, ∀ v ∈ e.toFinset, S v = false :=
    fun _ _ he ↦ (mem_restrictSide_iff.mp he).2
  have hmapF : (μ.bind K).map (restrictSide S false) = μF := by
    rw [PMF.map_bind]
    ext M₂
    rw [PMF.bind_apply, PMF.map_apply]
    refine tsum_congr fun M ↦ ?_
    by_cases hMs : M ∈ μ.support
    · have hdecomp := (union_restrictSide hL hSL (hsupp M hMs)).symm
      obtain ⟨hKm, hKts⟩ := hKloc (restrictSide S true M) (restrictSide S false M)
        (h1_supp M hMs) (h2_supp M hMs) (hT_side M) (hF_side M)
      have hkm' : (K M).map (restrictSide S false) = PMF.pure (restrictSide S false M) := by
        conv_lhs => rw [hdecomp, hKm]
        rw [PMF.map_comp]
        ext X
        rw [PMF.map_apply, PMF.pure_apply]
        refine Eq.trans
          (b := ∑' A, if X = restrictSide S false M then K (restrictSide S true M) A else 0)
          (tsum_congr fun A ↦ ?_) ?_
        · by_cases hA : A ∈ (K (restrictSide S true M)).support
          · simp only [Function.comp_apply, restrictSide_union_right S (hKts A hA) (hF_side M)]
          · have h0 : K (restrictSide S true M) A = 0 := by
              by_contra hne
              exact hA (((K (restrictSide S true M)).mem_support_iff A).mpr hne)
            simp [h0]
        · by_cases hX : X = restrictSide S false M
          · simp [hX, (K (restrictSide S true M)).tsum_coe]
          · simp [hX]
      rw [hkm', PMF.pure_apply]
      by_cases hEq : M₂ = restrictSide S false M <;> simp [hEq]
    · have h0 : μ M = 0 := by
        by_contra hne; exact hMs ((μ.mem_support_iff M).mpr hne)
      simp [h0]
  have hmapT : (μ.bind K).map (restrictSide S true) = μT.bind K := by
    rw [PMF.map_bind, PMF.bind_map]
    ext M₁
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun M ↦ ?_
    by_cases hMs : M ∈ μ.support
    · have hdecomp := (union_restrictSide hL hSL (hsupp M hMs)).symm
      obtain ⟨hKm, hKts⟩ := hKloc (restrictSide S true M) (restrictSide S false M)
        (h1_supp M hMs) (h2_supp M hMs) (hT_side M) (hF_side M)
      have hkm' : (K M).map (restrictSide S true) = K (restrictSide S true M) := by
        conv_lhs => rw [hdecomp, hKm]
        rw [PMF.map_comp]
        ext X
        rw [PMF.map_apply]
        refine Eq.trans
          (b := ∑' A, if X = A then K (restrictSide S true M) A else (0 : ℝ≥0∞))
          (tsum_congr fun A ↦ ?_) (by simp)
        · by_cases hA : A ∈ (K (restrictSide S true M)).support
          · simp only [Function.comp_apply, restrictSide_union_left S (hKts A hA) (hF_side M)]
          · have h0 : K (restrictSide S true M) A = 0 := by
              by_contra hne
              exact hA (((K (restrictSide S true M)).mem_support_iff A).mpr hne)
            simp [h0]
      rw [hkm']; rfl
    · have h0 : μ M = 0 := by
        by_contra hne; exact hMs ((μ.mem_support_iff M).mpr hne)
      simp [h0]
  rw [hmapT, hmapF, PMF.bind_apply, PMF.bind_apply]
  have hLHS_fin : ∑' M, μ M * K M (M₁' ∪ M₂') =
      ∑ M ∈ L.toFinset.powerset, μ M * K M (M₁' ∪ M₂') := by
    rw [tsum_eq_sum (s := L.toFinset.powerset)]
    intro M hnot
    have h0 : μ M = 0 := by
      by_contra hne
      exact hnot (Finset.mem_powerset.mpr (hsupp M ((μ.mem_support_iff M).mpr hne)))
    simp [h0]
  have hRHS_fin : ∑' A, μT A * K A M₁' = ∑ A ∈ ET.powerset, μT A * K A M₁' := by
    rw [tsum_eq_sum (s := ET.powerset)]
    intro A hnot
    have h0 : μT A = 0 := by
      by_contra hne
      have hAs : A ∈ μT.support := (μT.mem_support_iff A).mpr hne
      rw [PMF.mem_support_map_iff] at hAs
      obtain ⟨M, hMs, rfl⟩ := hAs
      exact hnot (Finset.mem_powerset.mpr (restrictSide_mono S true (hsupp M hMs)))
    simp [h0]
  rw [hLHS_fin, hRHS_fin, sum_powerset_split hL hSL, Finset.sum_mul]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAs : A ⊆ L.toFinset := (Finset.mem_powerset.mp hA).trans (restrictSide_subset S true _)
  have hAT : ∀ e ∈ A, ∀ v ∈ e.toFinset, S v = true := fun e he ↦
    (mem_restrictSide_iff.mp (Finset.mem_powerset.mp hA he)).2
  have hterm : ∀ B ∈ EF.powerset,
      μ (A ∪ B) * K (A ∪ B) (M₁' ∪ M₂') =
        if B = M₂' then μT A * K A M₁' * μF M₂' else 0 := by
    intro B hB
    have hBs : B ⊆ L.toFinset := (Finset.mem_powerset.mp hB).trans (restrictSide_subset S false _)
    have hBF : ∀ e ∈ B, ∀ v ∈ e.toFinset, S v = false := fun e he ↦
      (mem_restrictSide_iff.mp (Finset.mem_powerset.mp hB he)).2
    obtain ⟨hKm, hKts⟩ := hKloc A B hAs hBs hAT hBF
    rw [componentFactorizes_iff.mp hfac S hSL A B hAT hBF, hKm]
    by_cases hBeq : B = M₂'
    · subst hBeq
      simp only [↓reduceIte]
      have hKeq : (PMF.map (fun x ↦ x ∪ B) (K A)) (M₁' ∪ B) = K A M₁' := by
        rw [PMF.map_apply]
        refine Eq.trans (b := ∑' X, if M₁' = X then K A X else (0 : ℝ≥0∞))
          (tsum_congr fun X ↦ ?_) (by simp)
        by_cases hXs : X ∈ (K A).support
        · have hiff : M₁' ∪ B = X ∪ B ↔ M₁' = X := by
            constructor
            · intro h
              have := congrArg (restrictSide S true) h
              rwa [restrictSide_union_left S h₁' hBF,
                restrictSide_union_left S (hKts X hXs) hBF] at this
            · intro h; rw [h]
          by_cases hX : M₁' = X <;> simp [hiff, hX]
        · have h0 : K A X = 0 := by
            by_contra hne; exact hXs (((K A).mem_support_iff X).mpr hne)
          simp [h0]
      rw [hKeq]; change μT A * μF B * K A M₁' = μT A * K A M₁' * μF B; ring
    · simp only [hBeq, ↓reduceIte]
      have hK0 : (PMF.map (fun x ↦ x ∪ B) (K A)) (M₁' ∪ M₂') = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro X
        by_cases hXs : X ∈ (K A).support
        · have hne : M₁' ∪ M₂' ≠ X ∪ B := by
            intro h
            have := congrArg (restrictSide S false) h
            rw [restrictSide_union_right S h₁' h₂',
              restrictSide_union_right S (hKts X hXs) hBF] at this
            exact hBeq this.symm
          simp [hne]
        · have h0 : K A X = 0 := by
            by_contra hne; exact hXs (((K A).mem_support_iff X).mpr hne)
          simp [h0]
      rw [hK0, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hM₂' : M₂' ∈ EF.powerset
  · rw [Finset.sum_ite_eq' EF.powerset M₂']; simp [hM₂']
  · have h0 : μF M₂' = 0 := by
      by_contra hne
      have hMs : M₂' ∈ μF.support := (μF.mem_support_iff M₂').mpr hne
      rw [PMF.mem_support_map_iff] at hMs
      obtain ⟨M, hM, rfl⟩ := hMs
      exact hM₂' (Finset.mem_powerset.mpr (restrictSide_mono S false (hsupp M hM)))
    rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun B hB ↦ ?_
    have hne : B ≠ M₂' := fun heq ↦ hM₂' (heq ▸ hB)
    simp [hne]

theorem componentFactorizes_of_local_kernel [DecidableEq V]
    {L L' : List (Sym2 V)} (hL : IsSimpleArrival L)
    {μ : PMF (Finset (Sym2 V))} (hsupp : ∀ M ∈ μ.support, M ⊆ L.toFinset)
    (hfac : ComponentFactorizes L μ)
    {K : Finset (Sym2 V) → PMF (Finset (Sym2 V))}
    (hKlocal : ∀ (S : V → Bool), IsClosedColoring L' S →
      IsClosedColoring L S ∧
      ((∀ M₁ M₂ : Finset (Sym2 V), M₁ ⊆ L.toFinset → M₂ ⊆ L.toFinset →
          (∀ e ∈ M₁, ∀ v ∈ e.toFinset, S v = true) →
          (∀ e ∈ M₂, ∀ v ∈ e.toFinset, S v = false) →
          K (M₁ ∪ M₂) = (K M₁).map (· ∪ M₂) ∧
          (∀ M₁' ∈ (K M₁).support, ∀ e ∈ M₁', ∀ v ∈ e.toFinset, S v = true)) ∨
       (∀ M₁ M₂ : Finset (Sym2 V), M₁ ⊆ L.toFinset → M₂ ⊆ L.toFinset →
          (∀ e ∈ M₁, ∀ v ∈ e.toFinset, S v = true) →
          (∀ e ∈ M₂, ∀ v ∈ e.toFinset, S v = false) →
          K (M₁ ∪ M₂) = (K M₂).map (M₁ ∪ ·) ∧
          (∀ M₂' ∈ (K M₂).support, ∀ e ∈ M₂', ∀ v ∈ e.toFinset, S v = false)))) :
    ComponentFactorizes L' (μ.bind K) := by
  intro S hSL' M₁' M₂' h₁' h₂'
  obtain ⟨hSL, htrue | hfalse⟩ := hKlocal S hSL'
  · exact componentFactorizes_of_local_kernel_true hL hsupp hfac hSL htrue M₁' M₂' h₁' h₂'
  · let S' : V → Bool := fun v ↦ !(S v)
    have hSL_flip : IsClosedColoring L S' := fun u v huv ↦ by
      simp [S', (isClosedColoring_iff.mp hSL) u v huv]
    have hKloc_flip : ∀ M₁ M₂ : Finset (Sym2 V), M₁ ⊆ L.toFinset → M₂ ⊆ L.toFinset →
        (∀ e ∈ M₁, ∀ v ∈ e.toFinset, S' v = true) →
        (∀ e ∈ M₂, ∀ v ∈ e.toFinset, S' v = false) →
        K (M₁ ∪ M₂) = (K M₁).map (· ∪ M₂) ∧
        (∀ M₁' ∈ (K M₁).support, ∀ e ∈ M₁', ∀ v ∈ e.toFinset, S' v = true) := by
      intro M₁ M₂ h1s h2s h1t h2f
      have h1f : ∀ e ∈ M₁, ∀ v ∈ e.toFinset, S v = false := by
        intro e he v hv; simpa [S'] using h1t e he v hv
      have h2t : ∀ e ∈ M₂, ∀ v ∈ e.toFinset, S v = true := by
        intro e he v hv; simpa [S'] using h2f e he v hv
      obtain ⟨hKm, hKts⟩ := hfalse M₂ M₁ h2s h1s h2t h1f
      refine ⟨?_, fun A hA e he v hv ↦ by simp [S', hKts A hA e he v hv]⟩
      rw [Finset.union_comm, hKm]
      congr 1; funext A; exact Finset.union_comm M₂ A
    have hres := componentFactorizes_of_local_kernel_true hL hsupp hfac hSL_flip hKloc_flip
      M₂' M₁'
      (fun e he v hv ↦ by simp [S', h₂' e he v hv])
      (fun e he v hv ↦ by simp [S', h₁' e he v hv])
    have hrT : restrictSide S' true = restrictSide S false := by
      funext M; ext e; simp [restrictSide, S']
    have hrF : restrictSide S' false = restrictSide S true := by
      funext M; ext e; simp [restrictSide, S']
    rw [Finset.union_comm, hres, hrT, hrF, mul_comm]

theorem componentFactorizes_disposeList [DecidableEq V]
    {L : List (Sym2 V)} (hL : IsSimpleArrival L)
    {μ : PMF (Finset (Sym2 V))} (hsupp : ∀ M ∈ μ.support, M ⊆ L.toFinset)
    (hfac : ComponentFactorizes L μ)
    (xOld xNew : Sym2 V → ℝ) {es : List (Sym2 V)} (hes : ∀ e ∈ es, e ∈ L) :
    ComponentFactorizes L (μ.bind (disposeListKernel xOld xNew es)) := by
  induction es generalizing μ with
  | nil => simpa [disposeListKernel] using hfac
  | cons e rest ih =>
    have hbind : μ.bind (disposeListKernel xOld xNew (e :: rest)) =
        (μ.bind (disposeOneKernel e (safeDiv (xNew e) (xOld e)))).bind
          (disposeListKernel xOld xNew rest) := by
      simp [disposeListKernel, PMF.bind_bind]
    rw [hbind]
    set q := safeDiv (xNew e) (xOld e)
    have hsupp1 : ∀ M' ∈ (μ.bind (disposeOneKernel e q)).support, M' ⊆ L.toFinset := by
      intro M' hM'
      rw [PMF.mem_support_bind_iff] at hM'
      obtain ⟨M, hM, h1⟩ := hM'
      exact (disposeOneKernel_support_subset e q M M' h1).trans (hsupp M hM)
    have hfac1 : ComponentFactorizes L (μ.bind (disposeOneKernel e q)) := by
      refine componentFactorizes_of_local_kernel hL hsupp hfac fun S hSL ↦ ⟨hSL, ?_⟩
      rcases side_of_mem_closed hL hSL (hes e (by simp)) with heT | heF
      · left
        intro M₁ M₂ _ _ h1T h2F
        have hnot2 : e ∉ M₂ := by
          intro hm
          obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e)
          have hT := heT v hv; have hF := h2F e hm v hv; rw [hT] at hF; exact Bool.noConfusion hF
        refine ⟨?_, fun A hA a ha v hv ↦
            h1T a (disposeOneKernel_support_subset e q M₁ A hA ha) v hv⟩
        unfold disposeOneKernel
        by_cases he1 : e ∈ M₁
        · have heU : e ∈ M₁ ∪ M₂ := Finset.mem_union_left M₂ he1
          simp only [heU, he1, ↓reduceIte, PMF.map_comp]
          congr 1; funext b; cases b
          · simp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte]
            ext a; simp only [Finset.mem_erase, Finset.mem_union]
            constructor
            · rintro ⟨hne, h1 | h2⟩
              · exact Or.inl ⟨hne, h1⟩
              · exact Or.inr h2
            · rintro (⟨hne, h1⟩ | h2)
              · exact ⟨hne, Or.inl h1⟩
              · exact ⟨fun heq ↦ hnot2 (heq ▸ h2), Or.inr h2⟩
          · rfl
        · have heU : e ∉ M₁ ∪ M₂ := by simp [he1, hnot2]
          simp only [heU, he1, ↓reduceIte, PMF.pure_map]
      · right
        intro M₁ M₂ _ _ h1T h2F
        have hnot1 : e ∉ M₁ := by
          intro hm
          obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e)
          have hF := heF v hv; have hT := h1T e hm v hv; rw [hT] at hF; exact Bool.noConfusion hF
        refine ⟨?_, fun A hA a ha v hv ↦
            h2F a (disposeOneKernel_support_subset e q M₂ A hA ha) v hv⟩
        unfold disposeOneKernel
        by_cases he2 : e ∈ M₂
        · have heU : e ∈ M₁ ∪ M₂ := Finset.mem_union_right M₁ he2
          simp only [heU, he2, ↓reduceIte, PMF.map_comp]
          congr 1; funext b; cases b
          · simp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte]
            ext a; simp only [Finset.mem_erase, Finset.mem_union]
            constructor
            · rintro ⟨hne, h1 | h2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨hne, h2⟩
            · rintro (h1 | ⟨hne, h2⟩)
              · exact ⟨fun heq ↦ hnot1 (heq ▸ h1), Or.inl h1⟩
              · exact ⟨hne, Or.inr h2⟩
          · rfl
        · have heU : e ∉ M₁ ∪ M₂ := by simp [hnot1, he2]
          simp only [heU, he2, ↓reduceIte, PMF.pure_map]
    exact ih hsupp1 hfac1 (fun a ha ↦ hes a (by simp [ha]))

theorem local_action_insert_kernel {L : List (Sym2 V)} {u v : V} (huv : u ≠ v)
    (S : V → Bool) (hSL' : IsClosedColoring (L ++ [s(u, v)]) S) :
    IsClosedColoring L S ∧ S u = S v := by
  refine ⟨fun a b hab ↦ (isClosedColoring_iff.mp hSL') a b
      (graphOfEdges_adj.mpr ⟨(graphOfEdges_adj.mp hab).1,
        List.mem_append_left _ (graphOfEdges_adj.mp hab).2⟩),
    (isClosedColoring_iff.mp hSL') u v (graphOfEdges_adj.mpr ⟨huv, by simp⟩)⟩

theorem vertMatched_union_of_side [DecidableEq V] (S : V → Bool) (b : Bool)
    {M₁ M₂ : Finset (Sym2 V)} {w : V} (hSw : S w = b)
    (hother : ∀ e ∈ M₂, ∀ z ∈ e.toFinset, S z = !b) :
    vertMatched (M₁ ∪ M₂) w = vertMatched M₁ w := by
  simp only [vertMatched, decide_eq_decide]
  constructor
  · rintro ⟨a, ha, hwa⟩
    rcases Finset.mem_union.mp ha with h1 | h2
    · exact ⟨a, h1, hwa⟩
    · exfalso
      have h1 := hother a h2 w (Sym2.mem_toFinset.mpr hwa)
      rw [hSw] at h1; cases b <;> exact Bool.noConfusion h1
  · rintro ⟨a, h1, hwa⟩; exact ⟨a, Finset.mem_union_left M₂ h1, hwa⟩

theorem componentFactorizes_matchGrowing [DecidableEq V]
    {L : List (Sym2 V)} (hL : IsSimpleArrival L)
    {μ : PMF (Finset (Sym2 V))} (hsupp : ∀ M ∈ μ.support, M ⊆ L.toFinset)
    (hfac : ComponentFactorizes L μ)
    {e : Sym2 V} {u v : V} (heq : e = s(u, v)) (huv : u ≠ v) (μu γ : ℝ) :
    ComponentFactorizes (L ++ [e]) (μ.bind (matchGrowingKernel e u v μu γ)) := by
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
    · unfold matchGrowingKernel
      rw [hvu, hvv]
      cases hvm : (vertMatched M₂ u || vertMatched M₂ v)
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_comp]
        congr 1; funext b; cases b
        · rfl
        · simp [Finset.union_insert]
      · simp only [↓reduceIte, PMF.pure_map]
    · rcases Finset.mem_insert.mp (matchGrowingKernel_support_subset _ _ _ _ _ M₂ A hA ha)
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
    · unfold matchGrowingKernel
      rw [hvu, hvv]
      cases hvm : (vertMatched M₁ u || vertMatched M₁ v)
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_comp]
        congr 1; funext b; cases b
        · rfl
        · simp [Finset.insert_union]
      · simp only [↓reduceIte, PMF.pure_map]
    · rcases Finset.mem_insert.mp (matchGrowingKernel_support_subset _ _ _ _ _ M₁ A hA ha)
        with rfl | ha1
      · rw [Sym2.mem_toFinset, Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
      · exact h1T a ha1 z hz

end ComponentFactorization

end Papers.arxiv_2410_21727

end
