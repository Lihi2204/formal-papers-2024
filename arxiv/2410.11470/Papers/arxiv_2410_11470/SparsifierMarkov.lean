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
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Sparsifier Markov Execution and Support Invariants (`sec:sparsifier-full`)

This module formalizes the randomized `PMF`-based dynamic execution of `Sparsifier` (Algorithm 1
of `arXiv:2410.11470`): `boostedAlmostCoverPMF`, `buildSuffixPMF`, `initSparsifierPMF`,
`stepSparsifierPMF`, and `runSparsifierPMF`, and proves that 100% of traces in the support satisfy
all structural representation invariants (`TraceValid`).

## Main definitions

* `Papers.arxiv_2410_11470.natLog43`: exact quarter-reduction depth from `m` down to `≤ 16k`.
* `Papers.arxiv_2410_11470.boostedAlmostCoverPMF`: `PMF` of a single boosted `AlmostCover` call.
* `Papers.arxiv_2410_11470.buildSuffixPMF`: `PMF` implementing the `Reconstruct` loop.
* `Papers.arxiv_2410_11470.SparsifierStepRec`, `Papers.arxiv_2410_11470.SparsifierTrace`:
  per-step and full-stream execution traces.
* `Papers.arxiv_2410_11470.runSparsifierPMF`: `PMF` over execution traces on update stream `σ`.

## Main results

* `natLog43_bound`: `(4/3)^{natLog43 k m} ≤ max 1 (m / (12k))` and `≤ 4 log(max 1 (m/k))`.
* `buildSuffixPMF_spec`: every outcome in the support of `buildSuffixPMF` satisfies
  `BuildSuffixSpec` (depth, layer validity, `O(k M |W|)` work).
* `runSparsifierPMF_traceValid`: every trace in the support of `runSparsifierPMF` satisfies
  `TraceValid`.
-/

public section

namespace Papers.arxiv_2410_11470

open scoped BigOperators ENNReal NNReal symmDiff

section NatLog43

/-- Exact number of `AlmostCover` quarter-reduction steps from cardinality `m` down to `≤ 16k`. -/
def natLog43 (k : ℕ) : ℕ → ℕ
  | m =>
    if h : 16 * k < m then
      1 + natLog43 k (m - (m + 3) / 4)
    else
      0
termination_by m => m
decreasing_by omega

theorem natLog43_of_le {k m : ℕ} (h : m ≤ 16 * k) : natLog43 k m = 0 := by
  rw [natLog43]
  exact dite_eq_right (by omega)

theorem natLog43_of_gt {k m : ℕ} (h : 16 * k < m) :
    natLog43 k m = 1 + natLog43 k (m - (m + 3) / 4) := by
  rw [natLog43]
  exact dite_eq_left h

theorem natLog43_mono (k : ℕ) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    natLog43 k m₁ ≤ natLog43 k m₂ := by
  induction m₂ using Nat.strongRecOn generalizing m₁ with
  | ind m₂ ih =>
    by_cases h1 : 16 * k < m₁
    · have h2 : 16 * k < m₂ := lt_of_lt_of_le h1 hle
      rw [natLog43_of_gt h1, natLog43_of_gt h2]
      have hsub : m₁ - (m₁ + 3) / 4 ≤ m₂ - (m₂ + 3) / 4 := by omega
      have hlt : m₂ - (m₂ + 3) / 4 < m₂ := by omega
      exact Nat.add_le_add_left (ih _ hlt hsub) 1
    · rw [natLog43_of_le (by omega)]
      exact Nat.zero_le _

theorem natLog43_bound {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (4 / 3 : ℝ) ^ natLog43 k m ≤ max 1 ((m : ℝ) / (12 * (k : ℝ))) ∧
    (natLog43 k m : ℝ) ≤ 4 * Real.log (max 1 ((m : ℝ) / (k : ℝ))) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hpow : (4 / 3 : ℝ) ^ natLog43 k m ≤ max 1 ((m : ℝ) / (12 * (k : ℝ))) := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases hgt : 16 * k < m
      · rw [natLog43_of_gt hgt, pow_add, pow_one]
        set r := m - (m + 3) / 4
        have hrlt : r < m := by omega
        have hr_le : 4 * r ≤ 3 * m := by omega
        have hr_ge : 12 * k ≤ r := by omega
        have hih := ih r hrlt
        have hr_div : (1 : ℝ) ≤ (r : ℝ) / (12 * (k : ℝ)) := by
          rw [one_le_div (by positivity)]
          exact_mod_cast hr_ge
        rw [max_eq_right hr_div] at hih
        have hmul : (4 / 3 : ℝ) * ((r : ℝ) / (12 * (k : ℝ))) ≤ (m : ℝ) / (12 * (k : ℝ)) := by
          have hr_r : (4 : ℝ) * (r : ℝ) ≤ (3 : ℝ) * (m : ℝ) := by exact_mod_cast hr_le
          have h43 : (4 / 3 : ℝ) * (r : ℝ) ≤ (m : ℝ) := by linarith
          have hpos12 : (0 : ℝ) < 12 * (k : ℝ) := by positivity
          calc (4 / 3 : ℝ) * ((r : ℝ) / (12 * (k : ℝ)))
              = ((4 / 3 : ℝ) * (r : ℝ)) / (12 * (k : ℝ)) := by ring
            _ ≤ (m : ℝ) / (12 * (k : ℝ)) := div_le_div_of_nonneg_right h43 hpos12.le
        exact (mul_le_mul_of_nonneg_left hih (by positivity)).trans
          (hmul.trans (le_max_right _ _))
      · rw [natLog43_of_le (by omega), pow_zero]
        exact le_max_left _ _
  have hlog : (natLog43 k m : ℝ) ≤ 4 * Real.log (max 1 ((m : ℝ) / (k : ℝ))) := by
    have hbase : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < (4 / 3 : ℝ))
      norm_num at h
      exact h
    have hpow2 : (4 / 3 : ℝ) ^ natLog43 k m ≤ max 1 ((m : ℝ) / (k : ℝ)) := by
      refine hpow.trans (max_le_max_left 1 ?_)
      have hnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      rw [div_le_div_iff₀ (by positivity) hkpos]
      nlinarith
    have hlog_pow : Real.log ((4 / 3 : ℝ) ^ natLog43 k m) ≤
        Real.log (max 1 ((m : ℝ) / (k : ℝ))) :=
      Real.log_le_log (by positivity) hpow2
    rw [Real.log_pow] at hlog_pow
    have hmul : (natLog43 k m : ℝ) * (1 / 4 : ℝ) ≤ (natLog43 k m : ℝ) * Real.log (4 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg _)
    linarith
  exact ⟨hpow, hlog⟩

end NatLog43

section SparsifierMarkov

variable {V : Type*} [MetricSpace V] [LinearOrder V]

/-- `PMF` distribution of a single `M`-fold boosted `AlmostCover(W)` call. -/
noncomputable def boostedAlmostCoverPMF (k M : ℕ) (hM : 1 ≤ M) (W : Finset V) (hW : W.Nonempty) :
    PMF (Finset V × Finset V × Finset V) :=
  have : Nonempty ↥W := ⟨⟨hW.choose, hW.choose_spec⟩⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin M → Fin (2 * k) → ↥W)).map
    (boostedAlmostCover hM)

theorem boostedAlmostCoverPMF_toOuterMeasure (k M : ℕ) (hM : 1 ≤ M) (W : Finset V) (hW : W.Nonempty)
    (E : Set (Finset V × Finset V × Finset V)) :
    have : Nonempty ↥W := ⟨⟨hW.choose, hW.choose_spec⟩⟩
    (boostedAlmostCoverPMF k M hM W hW).toOuterMeasure E =
      (Cslib.Probability.PMF.uniformOfFintype (Fin M → Fin (2 * k) → ↥W)).toOuterMeasure
        (boostedAlmostCover hM ⁻¹' E) := by
  have : Nonempty ↥W := ⟨⟨hW.choose, hW.choose_spec⟩⟩
  unfold boostedAlmostCoverPMF
  exact PMF.toOuterMeasure_map_apply _ _ _

theorem mem_support_boostedAlmostCoverPMF_iff {k M : ℕ} {hM : 1 ≤ M} {W : Finset V}
    {hW : W.Nonempty} {res : Finset V × Finset V × Finset V} :
    res ∈ (boostedAlmostCoverPMF k M hM W hW).support ↔
      ∃ samps : Fin M → Fin (2 * k) → ↥W, boostedAlmostCover hM samps = res := by
  have : Nonempty ↥W := ⟨⟨hW.choose, hW.choose_spec⟩⟩
  unfold boostedAlmostCoverPMF
  rw [PMF.mem_support_map_iff]
  constructor
  · rintro ⟨samps, _, rfl⟩; exact ⟨samps, rfl⟩
  · rintro ⟨samps, rfl⟩
    refine ⟨samps, ?_, rfl⟩
    rw [PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFintype_apply]
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)

/-- Recursive `PMF` implementing the `Reconstruct` loop (Algorithm 1, Lines 8–16): repeatedly runs
`boostedAlmostCoverPMF` while `|W| > 16k`, returning `(newLayers, newTopSet, reconWork)`. -/
noncomputable def buildSuffixPMF (k M : ℕ) (hM : 1 ≤ M) (W : Finset V) :
    PMF (List (SparsifierLayer V) × Finset V × ℕ) :=
  if hgt : 16 * k < W.card then
    have hW : W.Nonempty := Finset.card_pos.1 (by omega)
    (boostedAlmostCoverPMF k M hM W hW).bind fun res =>
      if hlt : res.2.1.card < W.card then
        (buildSuffixPMF k M hM res.2.1).map fun tail =>
          (mkSparsifierLayer W res.1 res.2.2 :: tail.1, tail.2.1,
            boostedAlmostCoverWork k M W + tail.2.2)
      else
        PMF.pure ([], W, boostedAlmostCoverWork k M W)
  else
    PMF.pure ([], W, 0)
termination_by W.card

theorem buildSuffixPMF_of_le {k M : ℕ} (hM : 1 ≤ M) {W : Finset V} (hle : W.card ≤ 16 * k) :
    buildSuffixPMF k M hM W = PMF.pure ([], W, 0) := by
  rw [buildSuffixPMF]
  exact dite_eq_right (by omega)

theorem buildSuffixPMF_of_gt {k M : ℕ} (hM : 1 ≤ M) {W : Finset V} (hgt : 16 * k < W.card) :
    buildSuffixPMF k M hM W =
      (boostedAlmostCoverPMF k M hM W (Finset.card_pos.1 (by omega))).bind fun res =>
        if res.2.1.card < W.card then
          (buildSuffixPMF k M hM res.2.1).map fun tail =>
            (mkSparsifierLayer W res.1 res.2.2 :: tail.1, tail.2.1,
              boostedAlmostCoverWork k M W + tail.2.2)
        else
          PMF.pure ([], W, boostedAlmostCoverWork k M W) := by
  rw [buildSuffixPMF]
  exact dite_eq_left hgt

/-- Structural properties satisfied by EVERY outcome in the support of `buildSuffixPMF`. -/
structure BuildSuffixSpec (k M : ℕ) (W : Finset V)
    (res : List (SparsifierLayer V) × Finset V × ℕ) : Prop where
  depth_eq : res.1.length = natLog43 k W.card
  currV_eq : (match res.1 with | L :: _ => L.currU | [] => res.2.1) = W
  top_le : res.2.1.card ≤ 16 * k
  last_oldU_le : ∀ (h : 0 < res.1.length),
    (res.1[res.1.length - 1]'(by omega)).oldU.card ≤ 22 * k
  layer_valid : ∀ (i : ℕ) (hi : i < res.1.length),
    (res.1[i]).ValidAt k (match res.1[i + 1]? with | some L => L.currU | none => res.2.1)
  layer_count_zero : ∀ (i : ℕ) (hi : i < res.1.length), (res.1[i]).count = 0
  work_le : res.2.2 ≤ 4 * M * (2 * k + 1) * W.card

private theorem mkSparsifierLayer_validAt {k : ℕ} (hk : 1 ≤ k) {W : Finset V}
    (hgt : 16 * k < W.card) {S C : Finset V}
    (hSW : S ⊆ W) (hScard : S.card ≤ 2 * k) (hSne : S.Nonempty)
    (hCeq : C = almostCoverSet S W) :
    (mkSparsifierLayer W S C).ValidAt k (W \ C) := by
  classical
  have hSsubC : S ⊆ C := hCeq ▸ subset_almostCoverSet_of_card_le hSW hScard hgt
  have hCsubW : C ⊆ W := hCeq ▸ almostCoverSet_subset S W
  have hqle : 4 * (W \ C).card ≤ 3 * W.card := hCeq ▸ card_sdiff_almostCoverSet_le S W
  have hqge : 3 * W.card ≤ 4 * (W \ C).card + 3 :=
    hCeq ▸ card_sdiff_almostCoverSet_ge S (by omega)
  have hf := mkSparsifierLayer_fields W S C
  refine
    { oldS_sub_oldC := by rw [hf.2.2.1, hf.2.2.2.1]; exact hSsubC
      oldC_sub_oldU := by rw [hf.2.2.2.1, hf.2.1]; exact hCsubW
      oldS_card := by rw [hf.2.2.1]; exact hScard
      oldS_nonempty := by rw [hf.2.2.1]; exact hSne
      oldU_gt := by rw [hf.2.1]; exact hgt
      quarter_le := by rw [hf.2.1, hf.2.2.2.1]; exact hqle
      alive_sub_oldC := by rw [hf.2.2.2.2.1, hf.2.2.2.1]
      next_sub_curr := by rw [hf.1]; exact Finset.sdiff_subset
      alive_eq_sdiff := by
        rw [hf.2.2.2.2.1, hf.1]
        ext z
        simp only [Finset.mem_sdiff, not_and, not_not]
        exact ⟨fun hz => ⟨hCsubW hz, fun _ => hz⟩, fun ⟨hzW, hz⟩ => hz hzW⟩
      rep_outside := fun c hc => by
        rw [hf.2.2.1] at hc
        exact mkSparsifierLayer_rep_of_notMem hc
      rep_some := fun c hc s' hrep => by
        rw [hf.2.2.1] at hc
        rw [mkSparsifierLayer_rep_of_mem hc, Option.some.injEq] at hrep
        subst hrep
        rw [hf.2.2.2.2.1]
        exact ⟨hSsubC hc, Or.inl rfl⟩
      rep_none := fun c hc hrep => by
        rw [hf.2.2.1] at hc
        rw [mkSparsifierLayer_rep_of_mem hc] at hrep
        simp at hrep
      drift := by rw [hf.1, hf.2.1, hf.2.2.2.2.2]; simp
      upper_decay := by rw [hf.1, hf.2.2.2.2.2]; simpa using hqle
      lower_decay := by rw [hf.1, hf.2.2.2.2.2]; simpa using hqge }

theorem buildSuffixPMF_spec {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (W : Finset V)
    {res : List (SparsifierLayer V) × Finset V × ℕ}
    (hmem : res ∈ (buildSuffixPMF k M hM W).support) :
    BuildSuffixSpec k M W res := by
  induction hn : W.card using Nat.strongRecOn generalizing W res with
  | ind n ih =>
    subst hn
    rw [buildSuffixPMF] at hmem
    split_ifs at hmem with hgt
    · rw [PMF.mem_support_bind_iff] at hmem
      obtain ⟨ac, hac_supp, hmem2⟩ := hmem
      unfold boostedAlmostCoverPMF at hac_supp
      rw [PMF.mem_support_map_iff] at hac_supp
      obtain ⟨samps, _, rfl⟩ := hac_supp
      obtain ⟨m, hm_eq⟩ := boostedAlmostCover_eq_some_run hM samps
      have hcomp := almostCover_components (samps m)
      have h1 : (boostedAlmostCover hM samps).1 = sampleCenters (samps m) := by
        rw [hm_eq]; exact hcomp.1
      have h2 : (boostedAlmostCover hM samps).2.2 =
          almostCoverSet (sampleCenters (samps m)) W := by
        rw [hm_eq]; exact hcomp.2.1
      have h3 : (boostedAlmostCover hM samps).2.1 =
          W \ almostCoverSet (sampleCenters (samps m)) W := by
        rw [hm_eq]; exact hcomp.2.2
      set S := sampleCenters (samps m)
      set C := almostCoverSet S W
      have hWne : W.Nonempty := Finset.card_pos.1 (by omega)
      have hCcard : C.card = (W.card + 3) / 4 := almostCoverSet_card S hWne
      have hrem_card : (W \ C).card = W.card - (W.card + 3) / 4 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 (almostCoverSet_subset S W), hCcard]
      have hlt : (boostedAlmostCover hM samps).2.1.card < W.card := by
        rw [h3, hrem_card]; omega
      rw [dite_eq_left hlt, PMF.mem_support_map_iff] at hmem2
      obtain ⟨⟨tl, ttop, twork⟩, htail_supp, rfl⟩ := hmem2
      have hih := ih (boostedAlmostCover hM samps).2.1.card hlt _ htail_supp rfl
      set L0 := mkSparsifierLayer W (boostedAlmostCover hM samps).1
        (boostedAlmostCover hM samps).2.2
      have hL0f := mkSparsifierLayer_fields W (boostedAlmostCover hM samps).1
        (boostedAlmostCover hM samps).2.2
      have hlv0 : L0.ValidAt k (boostedAlmostCover hM samps).2.1 := by
        dsimp only [L0]
        rw [h1, h2, h3]
        exact mkSparsifierLayer_validAt hk hgt (sampleCenters_subset _)
          (sampleCenters_card_le _) (sampleCenters_nonempty hk _) rfl
      refine
        { depth_eq := by
            simp only [List.length_cons]
            have hd := hih.depth_eq
            rw [hd, h3, hrem_card, natLog43_of_gt hgt]
            omega
          currV_eq := hL0f.1
          top_le := hih.top_le
          last_oldU_le := fun _ => by
            cases tl with
            | nil =>
              simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self,
                List.getElem_cons_zero]
              rw [hL0f.2.1]
              have hrem_le_16 : (W \ C).card ≤ 16 * k := by
                have hc : ttop = (boostedAlmostCover hM samps).2.1 := hih.currV_eq
                rw [← h3, ← hc]
                exact hih.top_le
              have hge := card_sdiff_almostCoverSet_ge S (by omega : 16 ≤ W.card)
              omega
            | cons L' Ls' =>
              have hpos : 0 < (L' :: Ls').length := by simp
              have heq := hih.last_oldU_le hpos
              simpa using heq
          layer_valid := fun i hi => by
            cases i with
            | zero =>
              dsimp only [List.getElem_cons_zero, List.getElem?_cons_succ]
              cases tl with
              | nil =>
                have hc : ttop = (boostedAlmostCover hM samps).2.1 := hih.currV_eq
                simpa [hc] using hlv0
              | cons L' Ls' =>
                have hc : L'.currU = (boostedAlmostCover hM samps).2.1 := hih.currV_eq
                simpa [hc] using hlv0
            | succ r =>
              dsimp only [List.getElem_cons_succ, List.getElem?_cons_succ]
              exact hih.layer_valid r (by simpa using hi)
          layer_count_zero := fun i hi => by
            cases i with
            | zero => exact hL0f.2.2.2.2.2
            | succ r => exact hih.layer_count_zero r (by simpa using hi)
          work_le := by
            have hq : 4 * (boostedAlmostCover hM samps).2.1.card ≤ 3 * W.card := by
              rw [h3]; exact card_sdiff_almostCoverSet_le S W
            have hw : twork ≤ 4 * M * (2 * k + 1) * (boostedAlmostCover hM samps).2.1.card :=
              hih.work_le
            change M * ((2 * k + 1) * W.card) + twork ≤ 4 * M * (2 * k + 1) * W.card
            have hstep_mul : M * (2 * k + 1) * (4 * (boostedAlmostCover hM samps).2.1.card) ≤
                M * (2 * k + 1) * (3 * W.card) :=
              Nat.mul_le_mul_left _ hq
            have hrearr1 : 4 * M * (2 * k + 1) * (boostedAlmostCover hM samps).2.1.card =
                M * (2 * k + 1) * (4 * (boostedAlmostCover hM samps).2.1.card) := by ring
            have hrearr2 : M * ((2 * k + 1) * W.card) + M * (2 * k + 1) * (3 * W.card) =
                4 * M * (2 * k + 1) * W.card := by ring
            omega }
    · rw [PMF.mem_support_pure_iff] at hmem
      subst hmem
      exact
        { depth_eq := by
            dsimp only [List.length_nil]
            exact (natLog43_of_le (by omega : W.card ≤ 16 * k)).symm
          currV_eq := rfl
          top_le := by dsimp only; omega
          last_oldU_le := fun h => by simp at h
          layer_valid := fun _ hi => by simp at hi
          layer_count_zero := fun _ hi => by simp at hi
          work_le := Nat.zero_le _ }

/-- Initial sparsifier state distribution on `W₀`. -/
noncomputable def initSparsifierPMF (k M : ℕ) (hM : 1 ≤ M) (W₀ : Finset V) :
    PMF (SparsifierState V) :=
  (buildSuffixPMF k M hM W₀).map fun res =>
    { layers := res.1
      topSet := res.2.1
      topOld := res.2.1
      topCount := 0 }

theorem initSparsifierPMF_toOuterMeasure (k M : ℕ) (hM : 1 ≤ M) (W₀ : Finset V)
    (E : Set (SparsifierState V)) :
    (initSparsifierPMF k M hM W₀).toOuterMeasure E =
      (buildSuffixPMF k M hM W₀).toOuterMeasure
        ((fun res : List (SparsifierLayer V) × Finset V × ℕ =>
          ({ layers := res.1, topSet := res.2.1, topOld := res.2.1,
             topCount := 0 } : SparsifierState V)) ⁻¹' E) := by
  unfold initSparsifierPMF
  exact PMF.toOuterMeasure_map_apply _ _ _

/-- Record of a single dynamic update step of `Sparsifier`. -/
structure SparsifierStepRec (V : Type*) where
  /-- State immediately before the update. -/
  preState : SparsifierState V
  /-- Intermediate state immediately after lazy update, before reconstruction. -/
  lazyState : SparsifierState V
  /-- State immediately after optional reconstruction. -/
  postState : SparsifierState V
  /-- Triggering layer index, or `none` if no reconstruction occurred. -/
  trigger : Option ℕ
  /-- Output recourse of the lazy phase. -/
  lazyRec : ℕ
  /-- Output recourse of the reconstruction phase. -/
  reconRec : ℕ
  /-- Total output recourse `|preState.outputU ∆ postState.outputU|`. -/
  totalRec : ℕ
  /-- Operational work of the lazy phase. -/
  lazyWork : ℕ
  /-- Operational work of the reconstruction phase. -/
  reconWork : ℕ
  /-- Total operational work `lazyWork + reconWork`. -/
  totalWork : ℕ

/-- Complete execution trace of `Sparsifier` on an update sequence. -/
structure SparsifierTrace (V : Type*) where
  /-- Initial state on `W₀`. -/
  initState : SparsifierState V
  /-- Per-step records for updates `0, ..., T - 1`. -/
  steps : List (SparsifierStepRec V)

/-- State at step `t` (`0 ≤ t ≤ steps.length`) of a trace. -/
def SparsifierTrace.stateAt (tr : SparsifierTrace V) (t : ℕ) : SparsifierState V :=
  match t with
  | 0 => tr.initState
  | s + 1 =>
    match tr.steps[s]? with
    | some rec => rec.postState
    | none => tr.initState

omit [MetricSpace V] [LinearOrder V] in
@[simp]
theorem SparsifierTrace.stateAt_zero (tr : SparsifierTrace V) :
    tr.stateAt 0 = tr.initState := by rfl

omit [MetricSpace V] [LinearOrder V] in
theorem SparsifierTrace.stateAt_succ_of_lt (tr : SparsifierTrace V) {s : ℕ}
    (hs : s < tr.steps.length) :
    tr.stateAt (s + 1) = (tr.steps[s]).postState := by
  cases tr
  simp [SparsifierTrace.stateAt, List.getElem?_eq_getElem hs]

/-- Single dynamic transition of `Sparsifier` (lazy update followed by optional `Reconstruct`). -/
noncomputable def stepSparsifierPMF (k M : ℕ) (hM : 1 ≤ M) (st : SparsifierState V)
    (upd : DynamicUpdate V) : PMF (SparsifierStepRec V) := by
  classical
  let stLazy := st.lazyStep upd
  let lRec := (st.outputU ∆ stLazy.outputU).card
  let lWork := st.lazyWork
  exact match stLazy.triggerIdx with
  | none =>
    PMF.pure
      { preState := st
        lazyState := stLazy
        postState := stLazy
        trigger := none
        lazyRec := lRec
        reconRec := 0
        totalRec := lRec
        lazyWork := lWork
        reconWork := 0
        totalWork := lWork }
  | some j =>
    (buildSuffixPMF k M hM (stLazy.layerU j)).map fun res =>
      let stPost : SparsifierState V :=
        { layers := stLazy.layers.take j ++ res.1
          topSet := res.2.1
          topOld := res.2.1
          topCount := 0 }
      let rRec := (stLazy.outputU ∆ stPost.outputU).card
      { preState := st
        lazyState := stLazy
        postState := stPost
        trigger := some j
        lazyRec := lRec
        reconRec := rRec
        totalRec := (st.outputU ∆ stPost.outputU).card
        lazyWork := lWork
        reconWork := res.2.2
        totalWork := lWork + res.2.2 }

/-- Auxiliary recursive `PMF` generating step records forward from a starting state `st`. -/
noncomputable def runSparsifierStepsPMF (k M : ℕ) (hM : 1 ≤ M) (st : SparsifierState V) :
    List (DynamicUpdate V) → PMF (List (SparsifierStepRec V))
  | [] => PMF.pure []
  | u :: us =>
    (stepSparsifierPMF k M hM st u).bind fun rec =>
      (runSparsifierStepsPMF k M hM rec.postState us).map fun tail => rec :: tail

theorem stepSparsifierPMF_toOuterMeasure_of_none {k M : ℕ} (hM : 1 ≤ M) {st : SparsifierState V}
    {upd : DynamicUpdate V} (htrig : (st.lazyStep upd).triggerIdx = none)
    {E : Set (SparsifierStepRec V)} (hnot : ∀ rec, rec.postState = st.lazyStep upd → rec ∉ E) :
    (stepSparsifierPMF k M hM st upd).toOuterMeasure E = 0 := by
  classical
  unfold stepSparsifierPMF
  simp only [htrig, PMF.toOuterMeasure_pure_apply]
  exact ite_eq_right (hnot _ rfl)

theorem stepSparsifierPMF_toOuterMeasure_of_some {k M : ℕ} (hM : 1 ≤ M) {st : SparsifierState V}
    {upd : DynamicUpdate V} {j : ℕ} (htrig : (st.lazyStep upd).triggerIdx = some j)
    {E : Set (SparsifierStepRec V)} {F : Set (List (SparsifierLayer V) × Finset V × ℕ)}
    (hsub : ∀ res : List (SparsifierLayer V) × Finset V × ℕ,
      ∀ rec : SparsifierStepRec V,
        rec.postState.layers = (st.lazyStep upd).layers.take j ++ res.1 →
        rec ∈ E → res ∈ F) :
    (stepSparsifierPMF k M hM st upd).toOuterMeasure E ≤
      (buildSuffixPMF k M hM ((st.lazyStep upd).layerU j)).toOuterMeasure F := by
  classical
  unfold stepSparsifierPMF
  simp only [htrig, PMF.toOuterMeasure_map_apply]
  exact MeasureTheory.OuterMeasure.mono _ fun res hres => hsub res _ rfl hres

theorem runSparsifierStepsPMF_nil (k M : ℕ) (hM : 1 ≤ M) (st : SparsifierState V) :
    runSparsifierStepsPMF k M hM st [] = PMF.pure [] := by rfl

theorem runSparsifierStepsPMF_cons (k M : ℕ) (hM : 1 ≤ M) (st : SparsifierState V)
    (u : DynamicUpdate V) (us : List (DynamicUpdate V)) :
    runSparsifierStepsPMF k M hM st (u :: us) =
      (stepSparsifierPMF k M hM st u).bind fun rec =>
        (runSparsifierStepsPMF k M hM rec.postState us).map fun tail => rec :: tail := by rfl

/-- Full `PMF` over execution traces of `Sparsifier` on initial space `W₀` and update stream `σ`.
-/
noncomputable def runSparsifierPMF (k M : ℕ) (hM : 1 ≤ M) (W₀ : Finset V)
    (σ : List (DynamicUpdate V)) : PMF (SparsifierTrace V) :=
  (initSparsifierPMF k M hM W₀).bind fun st₀ =>
    (runSparsifierStepsPMF k M hM st₀ σ).map fun recs => ⟨st₀, recs⟩

theorem runSparsifierPMF_toOuterMeasure (k M : ℕ) (hM : 1 ≤ M) (W₀ : Finset V)
    (σ : List (DynamicUpdate V)) (E : Set (SparsifierTrace V)) :
    (runSparsifierPMF k M hM W₀ σ).toOuterMeasure E =
      ((initSparsifierPMF k M hM W₀).bind fun st₀ =>
        (runSparsifierStepsPMF k M hM st₀ σ).map fun recs => ⟨st₀, recs⟩).toOuterMeasure E := by
  rfl

/-- Stepwise trace validity invariant holding on 100% of the support of `runSparsifierPMF`. -/
structure StepRecValid (k M : ℕ) (rec : SparsifierStepRec V) (upd : DynamicUpdate V) : Prop where
  pre_valid : rec.preState.Valid k
  lazy_eq : rec.lazyState = rec.preState.lazyStep upd
  post_valid : rec.postState.Valid k
  post_currV : rec.postState.currV = applyUpdate rec.preState.currV upd
  trigger_eq : rec.trigger = rec.lazyState.triggerIdx
  lazyRec_le : rec.lazyRec ≤ 2
  totalRec_eq : rec.totalRec = (rec.preState.outputU ∆ rec.postState.outputU).card
  totalRec_le : rec.totalRec ≤ rec.lazyRec + rec.reconRec
  lazyWork_eq : rec.lazyWork = rec.preState.lazyWork
  totalWork_eq : rec.totalWork = rec.lazyWork + rec.reconWork
  no_trigger : rec.trigger = none →
    rec.postState = rec.lazyState ∧ rec.reconRec = 0 ∧ rec.reconWork = 0
  on_trigger : ∀ j, rec.trigger = some j →
    (j < rec.lazyState.layers.length ∨ (rec.lazyState.layers = [] ∧ j = 0)) ∧
    (4 * rec.lazyState.layerCount j ≥ (rec.lazyState.layerU j).card) ∧
    (∀ i < j, 4 * rec.lazyState.layerCount i < (rec.lazyState.layerU i).card) ∧
    (rec.postState.layers.take j = rec.lazyState.layers.take j) ∧
    (rec.postState.layers.length = j + natLog43 k (rec.lazyState.layerU j).card) ∧
    (rec.reconWork ≤ 4 * M * (2 * k + 1) * (rec.lazyState.layerU j).card) ∧
    (rec.reconRec ≤
      if rec.lazyState.layers = [] ∧ (rec.lazyState.layerU 0).card ≤ 16 * k then 0
      else 2 * k * ((rec.lazyState.layers.length - j) +
        (rec.postState.layers.length - j)) + 56 * k) ∧
    (rec.postState.layerCount j = 0) ∧
    (∀ i, j ≤ i → i ≤ rec.postState.layers.length → rec.postState.layerCount i = 0)

/-- Global trace invariant over a valid update sequence `σ`. -/
structure TraceValid (k M : ℕ) (W₀ : Finset V) (σ : List (DynamicUpdate V))
    (tr : SparsifierTrace V) : Prop where
  init_valid : tr.initState.Valid k
  init_currV : tr.initState.currV = W₀
  init_counts_zero : ∀ i ≤ tr.initState.layers.length, tr.initState.layerCount i = 0
  steps_len : tr.steps.length = σ.length
  chain : ∀ (t : ℕ) (ht : t < σ.length),
    (tr.steps[t]'(by omega)).preState = tr.stateAt t ∧
    StepRecValid k M (tr.steps[t]'(by omega)) (σ[t])

omit [MetricSpace V] in
private theorem mem_foldr_currS_iff (Ls : List (SparsifierLayer V)) (T : Finset V) (z : V) :
    z ∈ (Ls.map SparsifierLayer.currS).foldr (· ∪ ·) T ↔ (∃ L ∈ Ls, z ∈ L.currS) ∨ z ∈ T := by
  classical
  induction Ls with
  | nil => simp
  | cons L rest ih =>
    simp only [List.map_cons, List.foldr_cons, Finset.mem_union, List.mem_cons,
      exists_eq_or_imp]
    rw [ih, or_assoc]

omit [MetricSpace V] in
private theorem card_foldr_currS_le (k : ℕ) (Ls : List (SparsifierLayer V)) (T : Finset V)
    (hle : ∀ L ∈ Ls, L.currS.card ≤ 2 * k) :
    ((Ls.map SparsifierLayer.currS).foldr (· ∪ ·) T).card ≤ 2 * k * Ls.length + T.card := by
  classical
  induction Ls with
  | nil => simp
  | cons L rest ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have h1 := hle L List.mem_cons_self
    have h2 := ih fun L' hL' => hle L' (List.mem_cons_of_mem L hL')
    have hu := Finset.card_union_le L.currS ((rest.map SparsifierLayer.currS).foldr (· ∪ ·) T)
    have hmul : 2 * k * (rest.length + 1) = 2 * k * rest.length + 2 * k := by ring
    omega

private abbrev spliceState (stLazy : SparsifierState V) (j : ℕ)
    (res : List (SparsifierLayer V) × Finset V × ℕ) : SparsifierState V :=
  { layers := stLazy.layers.take j ++ res.1
    topSet := res.2.1
    topOld := res.2.1
    topCount := 0 }

omit [MetricSpace V] [LinearOrder V] in
private theorem trigger_take_length {stLazy : SparsifierState V} {j : ℕ}
    (hj : j < stLazy.layers.length ∨ (stLazy.layers = [] ∧ j = 0)) :
    j ≤ stLazy.layers.length ∧ (stLazy.layers.take j).length = j := by
  have hj_le : j ≤ stLazy.layers.length := by
    rcases hj with hlt | ⟨_, rfl⟩
    · exact le_of_lt hlt
    · exact Nat.zero_le _
  exact ⟨hj_le, by rw [List.length_take, Nat.min_eq_left hj_le]⟩

private theorem reconRec_le_of_splice {k M : ℕ} {stLazy : SparsifierState V}
    {j : ℕ} {res : List (SparsifierLayer V) × Finset V × ℕ}
    (hts : (j < stLazy.layers.length ∨ (stLazy.layers = [] ∧ j = 0)) ∧
      (4 * stLazy.layerCount j ≥ (stLazy.layerU j).card) ∧
      (∀ i < j, 4 * stLazy.layerCount i < (stLazy.layerU i).card))
    (hlazy_layer : ∀ (i : ℕ) (hi : i < stLazy.layers.length),
      (stLazy.layers[i]).ValidAt k (stLazy.layerU (i + 1)))
    (htop_lazy : stLazy.topSet.card ≤ 40 * k)
    (hsp : BuildSuffixSpec k M (stLazy.layerU j) res) :
    let stPost : SparsifierState V := spliceState stLazy j res
    (stLazy.outputU ∆ stPost.outputU).card ≤
      if stLazy.layers = [] ∧ (stLazy.layerU 0).card ≤ 16 * k then 0
      else 2 * k * ((stLazy.layers.length - j) + (stPost.layers.length - j)) + 56 * k := by
  classical
  dsimp only
  set stPost : SparsifierState V := spliceState stLazy j res
  obtain ⟨hj_le, htake_len⟩ := trigger_take_length hts.1
  split_ifs with htriv
  · obtain ⟨hnil, hle16⟩ := htriv
    have hj0 : j = 0 := by rcases hts.1 with h | ⟨_, h⟩ <;> [simp [hnil] at h; exact h]
    subst hj0
    have hr0 : res.1 = [] := List.eq_nil_of_length_eq_zero (by
      rw [hsp.depth_eq, natLog43_of_le hle16])
    have htop_eq : res.2.1 = stLazy.topSet := by
      have hcv := hsp.currV_eq
      have hlu0 : stLazy.layerU 0 = stLazy.topSet :=
        stLazy.layerU_of_ge (by simp [hnil])
      simpa [hr0, hlu0] using hcv
    have hout_eq : stPost.outputU = stLazy.outputU := by
      ext z
      simp [SparsifierState.mem_outputU_iff, stPost, hnil, hr0, htop_eq]
    rw [hout_eq, symmDiff_self]
    simp
  · let oldSuf : Finset V :=
      ((stLazy.layers.drop j).map SparsifierLayer.currS).foldr (· ∪ ·) stLazy.topSet
    let newSuf : Finset V := (res.1.map SparsifierLayer.currS).foldr (· ∪ ·) res.2.1
    have hsub : stLazy.outputU ∆ stPost.outputU ⊆ oldSuf ∪ newSuf := by
      intro z hz
      have hpref : ∀ L ∈ stLazy.layers.take j, L ∈ stLazy.layers ∧ L ∈ stPost.layers :=
        fun L hL => ⟨List.mem_of_mem_take hL, List.mem_append_left res.1 hL⟩
      rcases Finset.mem_symmDiff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Finset.mem_union_left _ ((mem_foldr_currS_iff _ _ z).2 ?_)
        rcases (stLazy.mem_outputU_iff z).1 h1 with ⟨L, hL, hzS⟩ | hzT
        · have hsplit : stLazy.layers = stLazy.layers.take j ++ stLazy.layers.drop j :=
            (List.take_append_drop j stLazy.layers).symm
          rw [hsplit, List.mem_append] at hL
          rcases hL with htake | hdrop
          · exact absurd ((stPost.mem_outputU_iff z).2
              (Or.inl ⟨L, (hpref L htake).2, hzS⟩)) h2
          · exact Or.inl ⟨L, hdrop, hzS⟩
        · exact Or.inr hzT
      · refine Finset.mem_union_right _ ((mem_foldr_currS_iff _ _ z).2 ?_)
        rcases (stPost.mem_outputU_iff z).1 h1 with ⟨L, hL, hzS⟩ | hzT
        · simp only [stPost, List.mem_append] at hL
          rcases hL with htake | hres
          · exact absurd ((stLazy.mem_outputU_iff z).2
              (Or.inl ⟨L, (hpref L htake).1, hzS⟩)) h2
          · exact Or.inl ⟨L, hres, hzS⟩
        · exact Or.inr hzT
    have hold_le : oldSuf.card ≤ 2 * k * (stLazy.layers.length - j) + 40 * k := by
      have h1 : oldSuf.card ≤ 2 * k * (stLazy.layers.drop j).length + stLazy.topSet.card :=
        card_foldr_currS_le k (stLazy.layers.drop j) stLazy.topSet fun L hL => by
          have hLm : L ∈ stLazy.layers := List.mem_of_mem_drop hL
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hLm
          exact (hlazy_layer i hi).currS_card_le_two_mul
      rw [List.length_drop] at h1
      omega
    have hnew_le : newSuf.card ≤ 2 * k * (stPost.layers.length - j) + 16 * k := by
      have h1 : newSuf.card ≤ 2 * k * res.1.length + res.2.1.card :=
        card_foldr_currS_le k res.1 res.2.1 fun L hL => by
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hL
          exact (hsp.layer_valid r hr).currS_card_le_two_mul
      have hlen_eq : res.1.length = stPost.layers.length - j := by
        simp only [stPost, List.length_append, htake_len]; omega
      rw [hlen_eq] at h1
      have htop_new := hsp.top_le
      omega
    have hmul_add : 2 * k * ((stLazy.layers.length - j) + (stPost.layers.length - j)) =
        2 * k * (stLazy.layers.length - j) + 2 * k * (stPost.layers.length - j) := by ring
    have hcard_u : (stLazy.outputU ∆ stPost.outputU).card ≤ oldSuf.card + newSuf.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    change (stLazy.outputU ∆ stPost.outputU).card ≤
      2 * k * ((stLazy.layers.length - j) + (stPost.layers.length - j)) + 56 * k
    omega

private theorem postState_valid_of_splice {k M : ℕ} (hk : 1 ≤ k) {stLazy : SparsifierState V}
    {j : ℕ} {res : List (SparsifierLayer V) × Finset V × ℕ}
    (hts : (j < stLazy.layers.length ∨ (stLazy.layers = [] ∧ j = 0)) ∧
      (4 * stLazy.layerCount j ≥ (stLazy.layerU j).card) ∧
      (∀ i < j, 4 * stLazy.layerCount i < (stLazy.layerU i).card))
    (hlazy_layer : ∀ (i : ℕ) (hi : i < stLazy.layers.length),
      (stLazy.layers[i]).ValidAt k (stLazy.layerU (i + 1)))
    (hsp : BuildSuffixSpec k M (stLazy.layerU j) res) :
    let stPost : SparsifierState V := spliceState stLazy j res
    stPost.Valid k ∧
    (∀ i ≤ j, stPost.layerU i = stLazy.layerU i) := by
  dsimp only
  set stPost : SparsifierState V := spliceState stLazy j res
  obtain ⟨hj_le, htake_len⟩ := trigger_take_length hts.1
  have hpost_len : stPost.layers.length = j + res.1.length := by
    simp [stPost, htake_len]
  have hpost_layerU_ge : ∀ r, stPost.layerU (j + r) =
      match res.1[r]? with | some L => L.currU | none => res.2.1 := by
    intro r
    by_cases hr : r < res.1.length
    · have hlt : j + r < stPost.layers.length := by omega
      rw [stPost.layerU_of_lt hlt, List.getElem?_eq_getElem hr]
      simp only [stPost]
      rw [List.getElem_append_right (by omega)]
      simp [htake_len]
    · have hge : stPost.layers.length ≤ j + r := by omega
      rw [stPost.layerU_of_ge hge, List.getElem?_eq_none (by omega : res.1.length ≤ r)]
  have hpost_layerU_le : ∀ i ≤ j, stPost.layerU i = stLazy.layerU i := by
    intro i hi
    rcases lt_or_eq_of_le hi with hlt | rfl
    · have hi' : i < (stLazy.layers.take j).length := by omega
      have hiP : i < stPost.layers.length := by omega
      have hiL : i < stLazy.layers.length := lt_of_lt_of_le hlt hj_le
      rw [stPost.layerU_of_lt hiP, stLazy.layerU_of_lt hiL]
      simp only [stPost]
      rw [List.getElem_append_left hi', List.getElem_take]
    · have h0 := hpost_layerU_ge 0
      rw [Nat.add_zero] at h0
      rw [h0]
      cases hres1 : res.1 with
      | nil =>
        have hcv := hsp.currV_eq
        simp only [hres1] at hcv
        exact hcv
      | cons L' Ls' =>
        have hcv := hsp.currV_eq
        simp only [hres1] at hcv
        exact hcv
  refine ⟨?_, hpost_layerU_le⟩
  refine
    { layer_valid := fun i hi => by
        by_cases hij : i < j
        · have hi' : i < (stLazy.layers.take j).length := by omega
          have hiL : i < stLazy.layers.length := lt_of_lt_of_le hij hj_le
          have hget : stPost.layers[i] = stLazy.layers[i] := by
            simp only [stPost]
            rw [List.getElem_append_left hi', List.getElem_take]
          rw [hget, hpost_layerU_le (i + 1) (by omega)]
          exact hlazy_layer i hiL
        · have hr : i - j < res.1.length := by omega
          have hget : stPost.layers[i] = res.1[i - j] := by
            simp only [stPost]
            rw [List.getElem_append_right (by omega)]
            congr 1; omega
          have hnext : stPost.layerU (i + 1) =
              match res.1[(i - j) + 1]? with | some L => L.currU | none => res.2.1 := by
            have hidx : i + 1 = j + ((i - j) + 1) := by omega
            rw [hidx, hpost_layerU_ge]
          rw [hget, hnext]
          exact hsp.layer_valid (i - j) hr
      layer_count_lt := fun i hi => by
        by_cases hij : i < j
        · have hi' : i < (stLazy.layers.take j).length := by omega
          have hiL : i < stLazy.layers.length := lt_of_lt_of_le hij hj_le
          have hget : stPost.layers[i] = stLazy.layers[i] := by
            simp only [stPost]
            rw [List.getElem_append_left hi', List.getElem_take]
          rw [hget]
          have hlt := hts.2.2 i hij
          rwa [stLazy.layerCount_of_lt hiL, stLazy.layerU_of_lt hiL] at hlt
        · have hr : i - j < res.1.length := by omega
          have hget : stPost.layers[i] = res.1[i - j] := by
            simp only [stPost]
            rw [List.getElem_append_right (by omega)]
            congr 1; omega
          rw [hget]
          have hz := hsp.layer_count_zero (i - j) hr
          have hlv := hsp.layer_valid (i - j) hr
          have hgt := hlv.oldU_gt
          have hdr := hlv.drift
          have hce : (res.1[i - j]).currU = (res.1[i - j]).oldU := by
            rw [hz] at hdr
            exact symmDiff_eq_bot.1 (Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hdr))
          rw [hz, hce]; omega
      last_oldU_le := fun hpos => by
        by_cases hrne : 0 < res.1.length
        · have hge_take : (stLazy.layers.take j).length ≤ stPost.layers.length - 1 := by omega
          have hsub_eq : stPost.layers.length - 1 - (stLazy.layers.take j).length =
              res.1.length - 1 := by omega
          have hget : stPost.layers[stPost.layers.length - 1] = res.1[res.1.length - 1] := by
            simp only [stPost]
            rw [List.getElem_append_right hge_take]
            congr 1
          rw [hget]
          exact (hsp.last_oldU_le hrne).trans (by omega)
        · have hr0 : res.1.length = 0 := by omega
          have hjpos : 0 < j := by omega
          have hj1L : j - 1 < stLazy.layers.length := by omega
          have hlt_take : stPost.layers.length - 1 < (stLazy.layers.take j).length := by omega
          have hidx_eq : stPost.layers.length - 1 = j - 1 := by omega
          have hget : stPost.layers[stPost.layers.length - 1] = stLazy.layers[j - 1] := by
            simp only [stPost]
            rw [List.getElem_append_left hlt_take, List.getElem_take]
            congr 1
          rw [hget]
          have hlv := hlazy_layer (j - 1) hj1L
          have hcnt_lt : 4 * (stLazy.layers[j - 1]).count <
              (stLazy.layers[j - 1]).currU.card := by
            have hlt := hts.2.2 (j - 1) (by omega)
            rwa [stLazy.layerCount_of_lt hj1L, stLazy.layerU_of_lt hj1L] at hlt
          have hU_le : (stLazy.layerU j).card ≤ 16 * k := by
            have hnil : res.1 = [] := List.eq_nil_of_length_eq_zero hr0
            have hcv := hsp.currV_eq
            simp only [hnil] at hcv
            rw [← hcv]
            exact hsp.top_le
          have hlow := hlv.lower_decay
          have hadd1 : (j - 1) + 1 = j := by omega
          rw [hadd1] at hlow
          have hdr := hlv.drift
          have hcard_diff : (stLazy.layers[j - 1]).oldU.card ≤
              (stLazy.layers[j - 1]).currU.card +
                ((stLazy.layers[j - 1]).currU ∆ (stLazy.layers[j - 1]).oldU).card := by
            have hsub : (stLazy.layers[j - 1]).oldU ⊆ (stLazy.layers[j - 1]).currU ∪
                ((stLazy.layers[j - 1]).currU ∆ (stLazy.layers[j - 1]).oldU) := by
              intro z hz
              by_cases hc : z ∈ (stLazy.layers[j - 1]).currU
              · exact Finset.mem_union_left _ hc
              · exact Finset.mem_union_right _ (Finset.mem_symmDiff.2 (Or.inr ⟨hz, hc⟩))
            exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          omega
      topOld_le := fun _ => hsp.top_le
      top_drift := fun _ => by simp [stPost]
      top_count_lt := fun _ => Or.inl rfl }

theorem initSparsifierPMF_spec {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (W₀ : Finset V)
    {st₀ : SparsifierState V} (hmem : st₀ ∈ (initSparsifierPMF k M hM W₀).support) :
    st₀.Valid k ∧ st₀.currV = W₀ ∧
    (∀ i ≤ st₀.layers.length, st₀.layerCount i = 0) := by
  unfold initSparsifierPMF at hmem
  rw [PMF.mem_support_map_iff] at hmem
  obtain ⟨res, hres_supp, rfl⟩ := hmem
  have hs := buildSuffixPMF_spec hk hM W₀ hres_supp
  set st₀ : SparsifierState V :=
    { layers := res.1, topSet := res.2.1, topOld := res.2.1, topCount := 0 }
  have hlen₀ : st₀.layers.length = res.1.length := rfl
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · refine
      { layer_valid := fun i hi => by
          have hlv := hs.layer_valid i hi
          have hnext : st₀.layerU (i + 1) =
              match res.1[i + 1]? with | some L => L.currU | none => res.2.1 := by
            by_cases hlt : i + 1 < res.1.length
            · rw [st₀.layerU_of_lt hlt, List.getElem?_eq_getElem hlt]
            · rw [st₀.layerU_of_ge (by omega : st₀.layers.length ≤ i + 1),
                List.getElem?_eq_none (by omega : res.1.length ≤ i + 1)]
          rw [hnext]
          exact hlv
        layer_count_lt := fun i hi => by
          have hz := hs.layer_count_zero i hi
          have hlv := hs.layer_valid i hi
          have hgt := hlv.oldU_gt
          have hdr := hlv.drift
          have hce : (res.1[i]).currU = (res.1[i]).oldU := by
            rw [hz] at hdr
            exact symmDiff_eq_bot.1 (Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hdr))
          rw [hz, hce]; omega
        last_oldU_le := fun h => (hs.last_oldU_le h).trans (by omega)
        topOld_le := fun _ => hs.top_le
        top_drift := fun _ => by simp [st₀]
        top_count_lt := fun _ => Or.inl rfl }
  · rw [← st₀.layerU_zero]
    cases hres1 : res.1 with
    | nil =>
      rw [st₀.layerU_of_ge (by simp [st₀, hres1])]
      have hcv := hs.currV_eq
      simpa [hres1] using hcv
    | cons L' Ls' =>
      rw [st₀.layerU_of_lt (by simp [st₀, hres1])]
      have hcv := hs.currV_eq
      simpa [st₀, hres1] using hcv
  · by_cases hlt : i < res.1.length
    · rw [st₀.layerCount_of_lt hlt]
      exact hs.layer_count_zero i hlt
    · rw [st₀.layerCount_of_ge (by omega : st₀.layers.length ≤ i)]

theorem stepSparsifierPMF_spec {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    {st : SparsifierState V} (hv : st.Valid k) {upd : DynamicUpdate V}
    (hvu : ValidUpdate st.currV upd) {rec : SparsifierStepRec V}
    (hmem : rec ∈ (stepSparsifierPMF k M hM st upd).support) :
    rec.preState = st ∧ StepRecValid k M rec upd := by
  classical
  set stLazy := st.lazyStep upd
  have hlazy_layer : ∀ (i : ℕ) (hi : i < stLazy.layers.length),
      (stLazy.layers[i]).ValidAt k (stLazy.layerU (i + 1)) :=
    fun i hi => st.lazyStep_layer_valid hv hvu i hi
  have hlRec_le : (st.outputU ∆ stLazy.outputU).card ≤ 2 := by
    cases upd with
    | insert x => exact (lazyStep_insert_recourse_le st x).trans (by norm_num)
    | delete x => exact lazyStep_delete_recourse_le hv x
  unfold stepSparsifierPMF at hmem
  cases htrig : stLazy.triggerIdx with
  | none =>
    simp only [stLazy, htrig, PMF.mem_support_pure_iff] at hmem
    subst hmem
    refine ⟨rfl,
      { pre_valid := hv
        lazy_eq := rfl
        post_valid := st.lazyStep_valid_of_no_trigger hv hvu htrig
        post_currV := st.lazyStep_currV upd
        trigger_eq := htrig.symm
        lazyRec_le := hlRec_le
        totalRec_eq := by rfl
        totalRec_le := by dsimp only; omega
        lazyWork_eq := rfl
        totalWork_eq := by dsimp only; omega
        no_trigger := fun _ => ⟨rfl, rfl, rfl⟩
        on_trigger := fun _ h => by simp at h }⟩
  | some j =>
    simp only [stLazy, htrig, PMF.mem_support_map_iff] at hmem
    obtain ⟨res, hres_supp, rfl⟩ := hmem
    have hts := triggerIdx_some_spec htrig
    have hsp := buildSuffixPMF_spec hk hM (stLazy.layerU j) hres_supp
    have htop_lazy : stLazy.topSet.card ≤ 40 * k := st.lazyStep_topSet_card_le hk hv upd
    obtain ⟨hpost_valid, hpost_layerU_le⟩ := postState_valid_of_splice hk hts hlazy_layer hsp
    have hreconRec_le := reconRec_le_of_splice hts hlazy_layer htop_lazy hsp
    obtain ⟨hj_le, htake_len⟩ := trigger_take_length hts.1
    set stPost : SparsifierState V := spliceState stLazy j res
    have hpost_count_ge : ∀ i, j ≤ i → stPost.layerCount i = 0 := by
      intro i hij
      by_cases hlt : i < stPost.layers.length
      · rw [stPost.layerCount_of_lt hlt]
        have hr : i - j < res.1.length := by
          simp only [stPost, List.length_append, htake_len] at hlt; omega
        have hget : stPost.layers[i] = res.1[i - j] := by
          simp only [stPost]
          rw [List.getElem_append_right (by omega)]
          congr 1; omega
        rw [hget]
        exact hsp.layer_count_zero (i - j) hr
      · rw [stPost.layerCount_of_ge (by omega : stPost.layers.length ≤ i)]
    have htri : (st.outputU ∆ stPost.outputU).card ≤
        (st.outputU ∆ stLazy.outputU).card + (stLazy.outputU ∆ stPost.outputU).card := by
      have hsub : st.outputU ∆ stPost.outputU ⊆
          (st.outputU ∆ stLazy.outputU) ∪ (stLazy.outputU ∆ stPost.outputU) := by
        intro z hz
        simp only [Finset.mem_union, Finset.mem_symmDiff] at hz ⊢
        by_cases hmid : z ∈ stLazy.outputU <;> tauto
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    refine ⟨rfl,
      { pre_valid := hv
        lazy_eq := rfl
        post_valid := hpost_valid
        post_currV := by
          dsimp only
          rw [← stPost.layerU_zero, hpost_layerU_le 0 (Nat.zero_le j),
            stLazy.layerU_zero, st.lazyStep_currV upd]
        trigger_eq := htrig.symm
        lazyRec_le := hlRec_le
        totalRec_eq := by rfl
        totalRec_le := htri
        lazyWork_eq := rfl
        totalWork_eq := rfl
        no_trigger := fun h => by simp at h
        on_trigger := fun j' hj' => by
          dsimp only at hj' ⊢
          simp only [Option.some.injEq] at hj'
          subst hj'
          refine ⟨hts.1, hts.2.1, hts.2.2, ?_, ?_, hsp.work_le, hreconRec_le,
            hpost_count_ge j le_rfl, fun i hij _ => hpost_count_ge i hij⟩
          · simp [stLazy, List.take_append_of_le_length (le_of_eq htake_len.symm)]
          · simp [stLazy, htake_len, hsp.depth_eq] }⟩

/-- Every trace in the support of `runSparsifierPMF` satisfies `TraceValid`. -/
theorem runSparsifierPMF_traceValid {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    {W₀ : Finset V} {σ : List (DynamicUpdate V)} (hvalid : ValidUpdateSeq W₀ σ)
    {tr : SparsifierTrace V} (hmem : tr ∈ (runSparsifierPMF k M hM W₀ σ).support) :
    TraceValid k M W₀ σ tr := by
  unfold runSparsifierPMF at hmem
  rw [PMF.mem_support_bind_iff] at hmem
  obtain ⟨st₀, hst₀, hmem2⟩ := hmem
  rw [PMF.mem_support_map_iff] at hmem2
  obtain ⟨recs, hrecs, rfl⟩ := hmem2
  obtain ⟨hv₀, hcv₀, hcz₀⟩ := initSparsifierPMF_spec hk hM W₀ hst₀
  have hgo : ∀ (us' : List (DynamicUpdate V)) (st : SparsifierState V)
      (rs : List (SparsifierStepRec V)),
      st.Valid k → ValidUpdateSeq st.currV us' →
      rs ∈ (runSparsifierStepsPMF k M hM st us').support →
      ∃ hlen : rs.length = us'.length,
      (∀ (t : ℕ) (ht : t < us'.length),
        (rs[t]'(hlen.symm ▸ ht)).preState = (⟨st, rs⟩ : SparsifierTrace V).stateAt t ∧
        StepRecValid k M (rs[t]'(hlen.symm ▸ ht)) (us'[t])) := by
    intro us'
    induction us' with
    | nil =>
      intro st rs _ _ hrs
      rw [runSparsifierStepsPMF, PMF.mem_support_pure_iff] at hrs
      subst hrs
      exact ⟨rfl, fun _ ht => by simp at ht⟩
    | cons v vs ih =>
      intro st rs hv hvs hrs
      rw [runSparsifierStepsPMF, PMF.mem_support_bind_iff] at hrs
      obtain ⟨r, hr_supp, hrs2⟩ := hrs
      rw [PMF.mem_support_map_iff] at hrs2
      obtain ⟨tl, htl_supp, rfl⟩ := hrs2
      have hv_head : ValidUpdate st.currV v := by
        have := hvs.valid_at (t := 0) (by simp)
        simpa [spaceAt_zero] using this
      obtain ⟨hr_pre, hstep⟩ := stepSparsifierPMF_spec hk hM hv hv_head hr_supp
      have hvs_tail : ValidUpdateSeq r.postState.currV vs := by
        rw [hstep.post_currV, hr_pre]
        exact hvs.tail
      obtain ⟨hlen_tl, hchain_tl⟩ := ih r.postState tl hstep.post_valid hvs_tail htl_supp
      refine ⟨by simp [hlen_tl], fun t ht => ?_⟩
      cases t with
      | zero => exact ⟨hr_pre, hstep⟩
      | succ s =>
        have hs : s < vs.length := by simpa using ht
        obtain ⟨hpre_s, hstep_s⟩ := hchain_tl s hs
        refine ⟨?_, hstep_s⟩
        cases s with
        | zero => simpa [SparsifierTrace.stateAt] using hpre_s
        | succ s' =>
          have hs' : s' < tl.length := by omega
          simpa [SparsifierTrace.stateAt, List.getElem?_eq_getElem hs'] using hpre_s
  have hvs0 : ValidUpdateSeq st₀.currV σ := hcv₀.symm ▸ hvalid
  obtain ⟨hlen, hchain⟩ := hgo σ st₀ recs hv₀ hvs0 hrecs
  exact ⟨hv₀, hcv₀, hcz₀, hlen, hchain⟩

theorem TraceValid.stateAt_valid_and_currV {k M : ℕ} {W₀ : Finset V}
    {σ : List (DynamicUpdate V)} {tr : SparsifierTrace V} (htv : TraceValid k M W₀ σ tr) :
    ∀ t ≤ σ.length,
      (tr.stateAt t).Valid k ∧ (tr.stateAt t).currV = spaceAt W₀ σ t := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨htv.init_valid, by simpa [SparsifierTrace.stateAt, spaceAt_zero] using htv.init_currV⟩
  | succ s ih =>
    intro hle
    have hs : s < σ.length := by omega
    obtain ⟨_, hcv_s⟩ := ih (by omega)
    obtain ⟨hpre, hstep⟩ := htv.chain s hs
    have hslen : s < tr.steps.length := by rw [htv.steps_len]; exact hs
    have hst : tr.stateAt (s + 1) = (tr.steps[s]'hslen).postState := by
      simp [SparsifierTrace.stateAt, List.getElem?_eq_getElem hslen]
    rw [hst]
    refine ⟨hstep.post_valid, ?_⟩
    rw [hstep.post_currV, hpre, hcv_s, spaceAt_succ W₀ σ hs]

end SparsifierMarkov

end Papers.arxiv_2410_11470
