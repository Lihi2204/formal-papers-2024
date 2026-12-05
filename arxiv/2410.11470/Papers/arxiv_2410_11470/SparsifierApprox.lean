module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bhattacharya, Martín Costa, Ermiya
   Farokhnejad, Silvio Lattanzi, Nikos Parotsidis, "Almost Optimal Fully Dynamic $k$-Center
   Clustering with Recourse", arXiv:2410.11470, https://arxiv.org/abs/2410.11470. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2410_11470.AlmostCover
public import Papers.arxiv_2410_11470.Defs
public import Papers.arxiv_2410_11470.SparsifierCore
public import Papers.arxiv_2410_11470.SparsifierMarkov
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Probability `4`-Approximation of `Sparsifier` (`lem:apprx-spars`)

This module proves Lemma `lem:apprx-spars` of `arXiv:2410.11470` (Section 3.3.1): across all
`T + 1` time steps simultaneously, `Sparsifier` maintains a `4`-approximate sparsifier
(`cl(U_t, V_t) ≤ 2 μ_k^1(V_t) ≤ 4 Opt_k(V_t)`) with failure probability at most
`(T + 1) * natLog43 k n * (1 - almostCoverSuccessProb)^M`, and at most `N^{-c}` when
`M = Θ(log N)`.

## Main definitions

* `Papers.arxiv_2410_11470.boostedFailENNReal`: single-call boosted failure probability in `ℝ≥0∞`.
* `Papers.arxiv_2410_11470.TraceAllGood`: predicate that every state in a trace has good layers.

## Main results

* `buildSuffixPMF_bad_prob_le`: single-reconstruction failure probability bound.
* `runSparsifierPMF_not_allGood_prob_le`: full-trace failure probability bound.
* `sparsifier_approx_whp`, `sparsifier_approx_whp_poly`: Lemma `lem:apprx-spars`.
-/

public section

namespace Papers.arxiv_2410_11470

open scoped BigOperators ENNReal NNReal symmDiff

section HighProbabilityApprox

variable {V : Type*} [MetricSpace V] [LinearOrder V]

/-- Single-call boosted failure probability `(1 - almostCoverSuccessProb)^M` in `ℝ≥0∞`. -/
noncomputable def boostedFailENNReal (M : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - almostCoverSuccessProb) ^ M)

theorem boostedFailENNReal_toReal (M : ℕ) :
    (boostedFailENNReal M).toReal = (1 - almostCoverSuccessProb) ^ M := by
  unfold boostedFailENNReal
  have hnn : 0 ≤ (1 - almostCoverSuccessProb) ^ M :=
    pow_nonneg (sub_nonneg.2 almostCoverSuccessProb_lt_one.le) M
  exact ENNReal.toReal_ofReal hnn

/-- Generic union bound for `PMF.bind` in `ℝ≥0∞`: if `p` hits bad prefix `A` with probability
`≤ q₁`, and every `a ∈ p.support \ A` hits bad outcome `E` under `f a` with probability `≤ q₂`,
then `p.bind f` hits `E` with probability `≤ q₁ + q₂`. -/
private theorem pmf_toOuterMeasure_bind_union {α β : Type*} (p : PMF α) (f : α → PMF β)
    (A : Set α) (E : Set β) {q₁ q₂ : ℝ≥0∞}
    (hA : p.toOuterMeasure A ≤ q₁)
    (hF : ∀ a ∈ p.support, a ∉ A → (f a).toOuterMeasure E ≤ q₂) :
    (p.bind f).toOuterMeasure E ≤ q₁ + q₂ := by
  rw [PMF.toOuterMeasure_bind_apply]
  have hpt : ∀ a : α, p a * (f a).toOuterMeasure E ≤ p a * A.indicator 1 a + p a * q₂ := by
    intro a
    by_cases h0 : p a = 0
    · simp [h0]
    · have ha_supp : a ∈ p.support := (PMF.mem_support_iff p a).2 h0
      by_cases haA : a ∈ A
      · rw [Set.indicator_of_mem haA, Pi.one_apply, mul_one]
        have hle1 : (f a).toOuterMeasure E ≤ 1 := Cslib.Probability.PMF.toOuterMeasure_le_one _ _
        exact (mul_le_mul_of_nonneg_left hle1 bot_le).trans (by rw [mul_one]; exact le_self_add)
      · rw [Set.indicator_of_notMem haA, mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_left (hF a ha_supp haA) bot_le
  calc ∑' a, p a * (f a).toOuterMeasure E
      ≤ ∑' a, (p a * A.indicator 1 a + p a * q₂) := tsum_le_tsum hpt
    _ = (∑' a, p a * A.indicator 1 a) + (∑' a, p a * q₂) := tsum_add
    _ = p.toOuterMeasure A + (∑' a, p a) * q₂ := by
        rw [← Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, ENNReal.tsum_mul_right]
    _ = p.toOuterMeasure A + q₂ := by rw [p.tsum_coe, one_mul]
    _ ≤ q₁ + q₂ := add_le_add hA le_rfl

private theorem boostedAlmostCoverPMF_bad_prob_le {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    {W : Finset V} (hW : W.Nonempty) :
    (boostedAlmostCoverPMF k M hM W hW).toOuterMeasure
      {res | ¬ (clusterCost res.1 res.2.2 ≤ (muCover k (1 / 2) W : ℝ≥0∞))} ≤
      boostedFailENNReal M := by
  have : Nonempty ↥W := ⟨⟨hW.choose, hW.choose_spec⟩⟩
  rw [boostedAlmostCoverPMF_toOuterMeasure]
  unfold boostedFailENNReal
  have hle := boostedAlmostCover_fail_prob_le hk hM hW
  have hne : (Cslib.Probability.PMF.uniformOfFintype (Fin M → Fin (2 * k) → ↥W)).toOuterMeasure
      (boostedAlmostCover hM ⁻¹'
        {res | ¬ (clusterCost res.1 res.2.2 ≤ (muCover k (1 / 2) W : ℝ≥0∞))}) ≠ ⊤ :=
    Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
  have hnn : 0 ≤ (1 - almostCoverSuccessProb) ^ M :=
    pow_nonneg (sub_nonneg.2 almostCoverSuccessProb_lt_one.le) M
  exact (ENNReal.le_ofReal_iff_toReal_le hne hnn).2 hle

/-- Probability that `buildSuffixPMF` produces any bad layer is at most
`natLog43 k |W| * (1 - almostCoverSuccessProb)^M`. -/
theorem buildSuffixPMF_bad_prob_le {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (W : Finset V) :
    (buildSuffixPMF k M hM W).toOuterMeasure {res | ¬ (∀ L ∈ res.1, L.IsGood k)} ≤
      (natLog43 k W.card : ℝ≥0∞) * boostedFailENNReal M := by
  induction hn : W.card using Nat.strongRecOn generalizing W with
  | ind n ih =>
    subst hn
    by_cases hgt : 16 * k < W.card
    · rw [buildSuffixPMF_of_gt hM hgt]
      have hW : W.Nonempty := Finset.card_pos.1 (by omega)
      let badHead : Set (Finset V × Finset V × Finset V) :=
        {ac | ¬ (clusterCost ac.1 ac.2.2 ≤ (muCover k (1 / 2) W : ℝ≥0∞))}
      have hhead : (boostedAlmostCoverPMF k M hM W hW).toOuterMeasure badHead ≤
          boostedFailENNReal M := boostedAlmostCoverPMF_bad_prob_le hk hM hW
      have hbind := pmf_toOuterMeasure_bind_union (boostedAlmostCoverPMF k M hM W hW)
        (fun res =>
          if res.2.1.card < W.card then
            (buildSuffixPMF k M hM res.2.1).map fun tail =>
              (mkSparsifierLayer W res.1 res.2.2 :: tail.1, tail.2.1,
                boostedAlmostCoverWork k M W + tail.2.2)
          else
            PMF.pure ([], W, boostedAlmostCoverWork k M W))
        badHead {res | ¬ (∀ L ∈ res.1, L.IsGood k)} hhead
        (fun ac hac_supp hac_good => by
          have hgood_ac : clusterCost ac.1 ac.2.2 ≤ (muCover k (1 / 2) W : ℝ≥0∞) := by
            simpa [badHead] using hac_good
          obtain ⟨samps, rfl⟩ := mem_support_boostedAlmostCoverPMF_iff.1 hac_supp
          obtain ⟨m, hm_eq⟩ := boostedAlmostCover_eq_some_run hM samps
          have hcomp := almostCover_components (samps m)
          set S := sampleCenters (samps m)
          set C := almostCoverSet S W
          have h3 : (boostedAlmostCover hM samps).2.1 = W \ C := by rw [hm_eq]; exact hcomp.2.2
          have hCcard : C.card = (W.card + 3) / 4 := almostCoverSet_card S hW
          have hrem_card : (boostedAlmostCover hM samps).2.1.card = W.card - (W.card + 3) / 4 := by
            rw [h3, Finset.card_sdiff, Finset.inter_eq_left.2 (almostCoverSet_subset S W), hCcard]
          have hlt : (boostedAlmostCover hM samps).2.1.card < W.card := by omega
          rw [ite_eq_left hlt, PMF.toOuterMeasure_map_apply]
          have hsub : (fun tail : List (SparsifierLayer V) × Finset V × ℕ =>
                (mkSparsifierLayer W (boostedAlmostCover hM samps).1
                  (boostedAlmostCover hM samps).2.2 :: tail.1,
                 tail.2.1, boostedAlmostCoverWork k M W + tail.2.2)) ⁻¹'
              {res | ¬ (∀ L ∈ res.1, L.IsGood k)} ⊆
              {tail | ¬ (∀ L ∈ tail.1, L.IsGood k)} := by
            intro tail hbad htail_good
            apply hbad
            intro L hL
            rcases List.mem_cons.1 hL with rfl | hLtail
            · exact mkSparsifierLayer_isGood_of_cost_le hgood_ac
            · exact htail_good L hLtail
          have hmono := MeasureTheory.OuterMeasure.mono
            (buildSuffixPMF k M hM (boostedAlmostCover hM samps).2.1).toOuterMeasure hsub
          have hih := ih (boostedAlmostCover hM samps).2.1.card hlt _ rfl
          rw [hrem_card] at hih
          exact hmono.trans hih)
      refine hbind.trans ?_
      rw [natLog43_of_gt hgt, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    · rw [buildSuffixPMF_of_le hM (by omega), PMF.toOuterMeasure_pure_apply]
      have hnot : (([], W, 0) : List (SparsifierLayer V) × Finset V × ℕ) ∉
          {res | ¬ (∀ L ∈ res.1, L.IsGood k)} := by simp
      rw [ite_eq_right hnot]
      exact bot_le

private theorem stepSparsifierPMF_bad_prob_le {k M n : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    {st : SparsifierState V} (hv : st.Valid k) (hgood : st.AllLayersGood k)
    {upd : DynamicUpdate V} (hcard_next : (applyUpdate st.currV upd).card ≤ n) :
    (stepSparsifierPMF k M hM st upd).toOuterMeasure
      {rec | ¬ rec.postState.AllLayersGood k} ≤
      (natLog43 k n : ℝ≥0∞) * boostedFailENNReal M := by
  set stLazy := st.lazyStep upd
  have hgood_lazy : stLazy.AllLayersGood k := st.lazyStep_allLayersGood hgood upd
  cases htrig : stLazy.triggerIdx with
  | none =>
    have h0 := stepSparsifierPMF_toOuterMeasure_of_none (k := k) hM htrig
      (E := {rec | ¬ rec.postState.AllLayersGood k}) (fun rec hpost hbad => by
        exact hbad (hpost.symm ▸ hgood_lazy))
    rw [h0]
    exact bot_le
  | some j =>
    have hts := triggerIdx_some_spec htrig
    have hUj_le_n : (stLazy.layerU j).card ≤ n := by
      have hj_le : j ≤ st.layers.length := by
        have hlen : stLazy.layers.length = st.layers.length := st.lazyStep_layers_length upd
        rcases hts.1 with hlt | ⟨_, rfl⟩ <;> omega
      have hsub : st.layerU j ⊆ st.currV := by
        rw [← st.layerU_zero]; exact hv.layerU_antitone (Nat.zero_le j) hj_le
      have hsub_lazy : stLazy.layerU j ⊆ applyUpdate st.currV upd := by
        rw [st.lazyStep_layerU upd j]
        cases upd with
        | insert x =>
          rw [applyUpdate_insert, applyUpdate_insert]
          exact Finset.insert_subset_insert x hsub
        | delete x =>
          rw [applyUpdate_delete, applyUpdate_delete]
          exact Finset.erase_subset_erase x hsub
      exact (Finset.card_le_card hsub_lazy).trans hcard_next
    have hle := stepSparsifierPMF_toOuterMeasure_of_some (k := k) hM htrig
      (E := {rec | ¬ rec.postState.AllLayersGood k})
      (F := {res | ¬ (∀ L ∈ res.1, L.IsGood k)})
      (fun res rec hlayers hbad hres_good => by
        apply hbad
        rw [SparsifierState.allLayersGood_iff]
        intro L hL
        rw [hlayers, List.mem_append] at hL
        rcases hL with htake | hres
        · exact (stLazy.allLayersGood_iff.1 hgood_lazy) L (List.mem_of_mem_take htake)
        · exact hres_good L hres)
    have hbd := buildSuffixPMF_bad_prob_le hk hM (stLazy.layerU j)
    have hlog_mono : (natLog43 k (stLazy.layerU j).card : ℝ≥0∞) ≤ (natLog43 k n : ℝ≥0∞) := by
      exact_mod_cast natLog43_mono k hUj_le_n
    exact (hle.trans hbd).trans (mul_le_mul_of_nonneg_right hlog_mono bot_le)

/-- Every state along a trace satisfies `AllLayersGood k`. -/
def TraceAllGood (k : ℕ) (tr : SparsifierTrace V) : Prop :=
  ∀ t ≤ tr.steps.length, (tr.stateAt t).AllLayersGood k

omit [LinearOrder V] in
theorem traceAllGood_iff {k : ℕ} (tr : SparsifierTrace V) :
    TraceAllGood k tr ↔ ∀ t ≤ tr.steps.length, (tr.stateAt t).AllLayersGood k :=
  Iff.rfl

private theorem runSparsifierStepsPMF_bad_prob_le {k M n : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    (σ : List (DynamicUpdate V)) (st : SparsifierState V)
    (hv : st.Valid k) (hgood : st.AllLayersGood k) (hvalid : ValidUpdateSeq st.currV σ)
    (hn : ∀ t ≤ σ.length, (spaceAt st.currV σ t).card ≤ n) :
    (runSparsifierStepsPMF k M hM st σ).toOuterMeasure
      {recs | ¬ TraceAllGood k ⟨st, recs⟩} ≤
      (σ.length : ℝ≥0∞) * ((natLog43 k n : ℝ≥0∞) * boostedFailENNReal M) := by
  induction σ generalizing st with
  | nil =>
    rw [runSparsifierStepsPMF_nil, PMF.toOuterMeasure_pure_apply]
    have hgood0 : TraceAllGood k ⟨st, []⟩ := fun t ht => by
      have ht0 : t = 0 := by simpa using ht
      subst ht0; simpa using hgood
    have hnot : ([] : List (SparsifierStepRec V)) ∉ {recs | ¬ TraceAllGood k ⟨st, recs⟩} :=
      by simpa using hgood0
    rw [ite_eq_right hnot]
    exact bot_le
  | cons u us ih =>
    rw [runSparsifierStepsPMF_cons]
    have hvu : ValidUpdate st.currV u := by
      have := hvalid.valid_at (t := 0) (by simp)
      simpa [spaceAt_zero] using this
    have hcard1 : (applyUpdate st.currV u).card ≤ n := by
      have h1 := hn 1 (by simp)
      have hsp := spaceAt_succ st.currV (u :: us) (t := 0) (by simp)
      simp only [spaceAt_zero, List.getElem_cons_zero] at hsp
      rwa [hsp] at h1
    have hstep_bad := stepSparsifierPMF_bad_prob_le hk hM hv hgood hcard1
    have hbind := pmf_toOuterMeasure_bind_union (stepSparsifierPMF k M hM st u)
      (fun rec => (runSparsifierStepsPMF k M hM rec.postState us).map fun tl => rec :: tl)
      {rec | ¬ rec.postState.AllLayersGood k}
      {recs | ¬ TraceAllGood k ⟨st, recs⟩}
      hstep_bad
      (fun rec hrec_supp hrec_good => by
        have hpost_good : rec.postState.AllLayersGood k := by simpa using hrec_good
        obtain ⟨hr_pre, hstep⟩ := stepSparsifierPMF_spec hk hM hv hvu hrec_supp
        have hpost_cv : rec.postState.currV = applyUpdate st.currV u := by
          rw [hstep.post_currV, hr_pre]
        have hvalid_tl : ValidUpdateSeq rec.postState.currV us := hpost_cv ▸ hvalid.tail
        have hn_tl : ∀ t ≤ us.length, (spaceAt rec.postState.currV us t).card ≤ n := by
          intro t ht
          have hsp : spaceAt rec.postState.currV us t = spaceAt st.currV (u :: us) (t + 1) := by
            rw [hpost_cv]
            clear hstep hpost_cv hvalid_tl hn hvalid hcard1 hstep_bad ih hgood hv
            induction t with
            | zero =>
              have h1 := spaceAt_succ st.currV (u :: us) (t := 0) (by simp)
              simpa [spaceAt_zero] using h1.symm
            | succ r ihr =>
              have hr : r < us.length := by omega
              have hr1 : r + 1 < (u :: us).length := by simpa using hr
              rw [spaceAt_succ _ us hr, spaceAt_succ st.currV (u :: us) hr1, ihr (by omega)]
              rfl
          rw [hsp]
          exact hn (t + 1) (by simpa using ht)
        rw [PMF.toOuterMeasure_map_apply]
        have hsub : (fun tl : List (SparsifierStepRec V) => rec :: tl) ⁻¹'
            {recs | ¬ TraceAllGood k ⟨st, recs⟩} ⊆
            {tl | ¬ TraceAllGood k ⟨rec.postState, tl⟩} := by
          intro tl hbad htl_good
          apply hbad
          intro t ht
          cases t with
          | zero => simpa using hgood
          | succ s =>
            have hs : s ≤ tl.length := by simpa using ht
            have hgs := htl_good s hs
            cases s with
            | zero =>
              have h1 := SparsifierTrace.stateAt_succ_of_lt ⟨st, rec :: tl⟩ (s := 0) (by simp)
              simpa [h1] using hgs
            | succ s' =>
              have hs' : s' < tl.length := by omega
              have h1 := SparsifierTrace.stateAt_succ_of_lt ⟨st, rec :: tl⟩ (s := s' + 1)
                (by simpa using hs')
              have h2 := SparsifierTrace.stateAt_succ_of_lt ⟨rec.postState, tl⟩ hs'
              simpa [h1, h2] using hgs
        have hmono := MeasureTheory.OuterMeasure.mono
          (runSparsifierStepsPMF k M hM rec.postState us).toOuterMeasure hsub
        exact hmono.trans (ih rec.postState hstep.post_valid hpost_good hvalid_tl hn_tl))
    refine hbind.trans ?_
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [add_mul, one_mul, add_comm]

/-- Probability that `runSparsifierPMF` produces a trace failing `TraceAllGood k` is at most
`(T + 1) * natLog43 k n * (1 - almostCoverSuccessProb)^M`. -/
theorem runSparsifierPMF_not_allGood_prob_le {k M n : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    {W₀ : Finset V} {σ : List (DynamicUpdate V)} (hvalid : ValidUpdateSeq W₀ σ)
    (hn : ∀ t ≤ σ.length, (spaceAt W₀ σ t).card ≤ n) :
    ((runSparsifierPMF k M hM W₀ σ).toOuterMeasure {tr | ¬ TraceAllGood k tr}).toReal ≤
      (((σ.length + 1) * natLog43 k n : ℕ) : ℝ) * (1 - almostCoverSuccessProb) ^ M := by
  have hinit_bad : (initSparsifierPMF k M hM W₀).toOuterMeasure
      {st₀ | ¬ st₀.AllLayersGood k} ≤ (natLog43 k n : ℝ≥0∞) * boostedFailENNReal M := by
    rw [initSparsifierPMF_toOuterMeasure]
    have h0 : W₀.card ≤ n := by simpa [spaceAt_zero] using hn 0 (Nat.zero_le _)
    have hlog_mono : (natLog43 k W₀.card : ℝ≥0∞) ≤ (natLog43 k n : ℝ≥0∞) := by
      exact_mod_cast natLog43_mono k h0
    have hset : ((fun res : List (SparsifierLayer V) × Finset V × ℕ =>
        ({ layers := res.1, topSet := res.2.1, topOld := res.2.1,
           topCount := 0 } : SparsifierState V)) ⁻¹' {st₀ | ¬ st₀.AllLayersGood k}) =
        {res | ¬ (∀ L ∈ res.1, L.IsGood k)} := by
      ext res; simp [SparsifierState.allLayersGood_iff]
    rw [hset]
    exact (buildSuffixPMF_bad_prob_le hk hM W₀).trans
      (mul_le_mul_of_nonneg_right hlog_mono bot_le)
  have henn : (runSparsifierPMF k M hM W₀ σ).toOuterMeasure {tr | ¬ TraceAllGood k tr} ≤
      (((σ.length + 1) * natLog43 k n : ℕ) : ℝ≥0∞) * boostedFailENNReal M := by
    rw [runSparsifierPMF_toOuterMeasure]
    have hbind := pmf_toOuterMeasure_bind_union (initSparsifierPMF k M hM W₀)
      (fun st₀ => (runSparsifierStepsPMF k M hM st₀ σ).map fun recs => ⟨st₀, recs⟩)
      {st₀ | ¬ st₀.AllLayersGood k}
      {tr | ¬ TraceAllGood k tr}
      hinit_bad
      (fun st₀ hst₀_supp hst₀_good => by
        have hg₀ : st₀.AllLayersGood k := by simpa using hst₀_good
        obtain ⟨hv₀, hcv₀, _⟩ := initSparsifierPMF_spec hk hM W₀ hst₀_supp
        rw [PMF.toOuterMeasure_map_apply]
        have hvalid' : ValidUpdateSeq st₀.currV σ := hcv₀.symm ▸ hvalid
        have hn' : ∀ t ≤ σ.length, (spaceAt st₀.currV σ t).card ≤ n := by
          intro t ht; rw [hcv₀]; exact hn t ht
        exact runSparsifierStepsPMF_bad_prob_le hk hM σ st₀ hv₀ hg₀ hvalid' hn')
    refine hbind.trans ?_
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_mul, mul_assoc, add_comm]
  have hne : (((σ.length + 1) * natLog43 k n : ℕ) : ℝ≥0∞) * boostedFailENNReal M ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.ofReal_ne_top)
  have hreal := ENNReal.toReal_mono hne henn
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, boostedFailENNReal_toReal] at hreal
  exact hreal

/-- **Lemma `lem:apprx-spars`** (Section 3.3.1): across all `T + 1` time steps simultaneously, the
probability that `Sparsifier` fails to maintain a `4`-approximation (`cl(U_t, V_t) ≤ 4 Opt_k(V_t)`)
— or even `cl(U_t, V_t) ≤ 2 μ_k^1(V_t)` — is at most
`(T + 1) * natLog43 k n * (1 - almostCoverSuccessProb)^M`. -/
theorem sparsifier_approx_whp {k M n : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    {W₀ : Finset V} {σ : List (DynamicUpdate V)} (hvalid : ValidUpdateSeq W₀ σ)
    (hn : ∀ t ≤ σ.length, (spaceAt W₀ σ t).card ≤ n) :
    ((runSparsifierPMF k M hM W₀ σ).toOuterMeasure
      {tr | ¬ (∀ t ≤ σ.length,
        clusterCost (tr.stateAt t).outputU (spaceAt W₀ σ t) ≤
          2 * (muCover k 1 (spaceAt W₀ σ t) : ℝ≥0∞) ∧
        clusterCost (tr.stateAt t).outputU (spaceAt W₀ σ t) ≤
          4 * optKCenter k (spaceAt W₀ σ t))}).toReal ≤
      (((σ.length + 1) * natLog43 k n : ℕ) : ℝ) * (1 - almostCoverSuccessProb) ^ M := by
  let E := {tr : SparsifierTrace V | ¬ (∀ t ≤ σ.length,
    clusterCost (tr.stateAt t).outputU (spaceAt W₀ σ t) ≤
      2 * (muCover k 1 (spaceAt W₀ σ t) : ℝ≥0∞) ∧
    clusterCost (tr.stateAt t).outputU (spaceAt W₀ σ t) ≤
      4 * optKCenter k (spaceAt W₀ σ t))}
  have hle : (runSparsifierPMF k M hM W₀ σ).toOuterMeasure E ≤
      (runSparsifierPMF k M hM W₀ σ).toOuterMeasure {tr | ¬ TraceAllGood k tr} := by
    rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
      Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    refine tsum_le_tsum fun tr => ?_
    by_cases h0 : (runSparsifierPMF k M hM W₀ σ) tr = 0
    · simp [h0]
    · have hsupp : tr ∈ (runSparsifierPMF k M hM W₀ σ).support :=
        (PMF.mem_support_iff _ tr).2 h0
      have htv := runSparsifierPMF_traceValid hk hM hvalid hsupp
      by_cases htrE : tr ∈ E
      · have hnotGood : tr ∈ {tr | ¬ TraceAllGood k tr} := by
          intro hgood
          apply htrE
          intro t ht
          obtain ⟨hv_t, hcv_t⟩ := htv.stateAt_valid_and_currV t ht
          have hg_t := hgood t (by rw [htv.steps_len]; exact ht)
          have h4 := sparsifier_four_approx_of_allGood hk hv_t hg_t
          rwa [hcv_t] at h4
        rw [Set.indicator_of_mem htrE, Set.indicator_of_mem hnotGood]
      · rw [Set.indicator_of_notMem htrE, mul_zero]
        exact bot_le
  have hreal := ENNReal.toReal_mono
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hle
  exact hreal.trans (runSparsifierPMF_not_allGood_prob_le hk hM hvalid hn)

/-- Explicit polynomial `w.h.p.` calibration of `lem:apprx-spars`: choosing
`M ≥ (c + 2) * log N / (-log (1 - almostCoverSuccessProb))` (i.e., `M = Θ(log N)`) drives the
simultaneous failure probability across all `T + 1` steps down to at most `N^{-c}`. -/
theorem sparsifier_approx_whp_poly {k M n N : ℕ} {c : ℝ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    (hN : 2 ≤ N) {W₀ : Finset V} {σ : List (DynamicUpdate V)} (hvalid : ValidUpdateSeq W₀ σ)
    (hn : ∀ t ≤ σ.length, (spaceAt W₀ σ t).card ≤ n)
    (hT : (((σ.length + 1) * natLog43 k n : ℕ) : ℝ) ≤ (N : ℝ) ^ 2)
    (hM_log : (c + 2) * Real.log (N : ℝ) ≤ (M : ℝ) * (-Real.log (1 - almostCoverSuccessProb))) :
    ((runSparsifierPMF k M hM W₀ σ).toOuterMeasure
      {tr | ¬ (∀ t ≤ σ.length,
        clusterCost (tr.stateAt t).outputU (spaceAt W₀ σ t) ≤
          4 * optKCenter k (spaceAt W₀ σ t))}).toReal ≤ (N : ℝ) ^ (-c) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h1mp_pos : 0 < 1 - almostCoverSuccessProb := sub_pos.2 almostCoverSuccessProb_lt_one
  have hsub : {tr : SparsifierTrace V | ¬ (∀ t ≤ σ.length,
        clusterCost (tr.stateAt t).outputU (spaceAt W₀ σ t) ≤
          4 * optKCenter k (spaceAt W₀ σ t))} ⊆
      {tr | ¬ (∀ t ≤ σ.length,
        clusterCost (tr.stateAt t).outputU (spaceAt W₀ σ t) ≤
          2 * (muCover k 1 (spaceAt W₀ σ t) : ℝ≥0∞) ∧
        clusterCost (tr.stateAt t).outputU (spaceAt W₀ σ t) ≤
          4 * optKCenter k (spaceAt W₀ σ t))} := by
    intro tr hbad hall
    exact hbad fun t ht => (hall t ht).2
  have hmono := ENNReal.toReal_mono
    (Cslib.Probability.PMF.toOuterMeasure_ne_top (runSparsifierPMF k M hM W₀ σ) _)
    (MeasureTheory.OuterMeasure.mono (runSparsifierPMF k M hM W₀ σ).toOuterMeasure hsub)
  have hwhp := hmono.trans (sparsifier_approx_whp hk hM hvalid hn)
  have hpow_le : (1 - almostCoverSuccessProb) ^ M ≤ (N : ℝ) ^ (-(c + 2)) := by
    rw [Real.rpow_def_of_pos hNpos]
    have hlhs : (1 - almostCoverSuccessProb) ^ M =
        Real.exp ((M : ℝ) * Real.log (1 - almostCoverSuccessProb)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log h1mp_pos, Real.rpow_natCast]
    rw [hlhs]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have hN2_mul : (N : ℝ) ^ 2 * (N : ℝ) ^ (-(c + 2)) = (N : ℝ) ^ (-c) := by
    rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hNpos]
    congr 1; push_cast; ring
  have hnn : 0 ≤ (1 - almostCoverSuccessProb) ^ M := pow_nonneg h1mp_pos.le M
  have hN2_nn : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  calc _ ≤ (((σ.length + 1) * natLog43 k n : ℕ) : ℝ) * (1 - almostCoverSuccessProb) ^ M := hwhp
    _ ≤ (N : ℝ) ^ 2 * (1 - almostCoverSuccessProb) ^ M := mul_le_mul_of_nonneg_right hT hnn
    _ ≤ (N : ℝ) ^ 2 * (N : ℝ) ^ (-(c + 2)) := mul_le_mul_of_nonneg_left hpow_le hN2_nn
    _ = (N : ℝ) ^ (-c) := hN2_mul

end HighProbabilityApprox

end Papers.arxiv_2410_11470
