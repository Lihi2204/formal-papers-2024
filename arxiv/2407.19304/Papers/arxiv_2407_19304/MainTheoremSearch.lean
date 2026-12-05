module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Buchin, Maike Buchin, Joachim
   Gudmundsson, Aleksandr Popov, Sampson Wong, "Map-Matching Queries under Fréchet Distance on
   Low-Density Spanners", arXiv:2407.19304, https://arxiv.org/abs/2407.19304. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19304.MainTheoremZero

import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Synchronized Parallel Binary-Search Bracketing and Coarse 12-Approximate Bottleneck DP

This module provides the strongly-polynomial search components for **Theorem 1 (`thm:main`)** of
`arXiv:2407.19304`:

* `parallelBinaryBracket`: synchronized parallel binary search across `K` monotone sequences of
  length `N` in `Nat.log 2 N + 1` rounds, making `O(log N · log K)` oracle calls and
  `O(K log K log N)` sorting comparisons (`parallelBinaryBracket_spec`,
  `parallelBinaryBracketSteps_le`).
* `pl3_locate_eq_of_mem_iff` and `ldDS_queryEdges_eq_of_bracket`: uniqueness of deepest 3D dyadic
  box lookup across any open `r`-interval containing no pre-sorted box `z`-boundary.
* `coarsePairParam`, `coarseSegCost`, `coarseDP`: radius-independent closed-form `3`-approximation
  for fixed-endpoint subsegment alignment and layered bottleneck DP yielding
  `opt ≤ R_coarse ≤ 12 opt` (`coarseDP_sound`, `coarseDP_le_twelve`, `coarseDPSteps_le`).
-/

public section

open scoped unitInterval

namespace Papers.arxiv_2407_19304

/-! ### Synchronized parallel binary-search bracketing across `K` monotone sequences -/

/-- State of synchronized parallel binary search across `K` monotone sequences. -/
structure ParState (K : ℕ) where
  /-- Current lower search index for each sequence. -/
  lo : Fin K → ℕ
  /-- Current exclusive upper search index for each sequence. -/
  hi : Fin K → ℕ
  /-- Running lower bracket (`0 ≤ a < opt`). -/
  a : ℝ
  /-- Running upper bracket (`b = coe r → dec r = true`). -/
  b : WithTop ℝ

/-- Sorted active midpoints emitted by one synchronized parallel binary-search round. -/
noncomputable def parallelMids {K : ℕ} (seqs : Fin K → ℕ → ℝ) (st : ParState K) : List ℝ := by
  classical
  let active := (Finset.univ : Finset (Fin K)).toList.filter fun i ↦ decide (st.lo i < st.hi i)
  let raw := active.map fun i ↦ seqs i ((st.lo i + st.hi i) / 2)
  exact raw.mergeSort fun x y ↦ decide (x ≤ y)

/-- One round of synchronized parallel binary search across `K` monotone sequences. -/
noncomputable def parallelRound {K : ℕ} (dec : ℝ → Bool) (seqs : Fin K → ℕ → ℝ)
    (st : ParState K) : ParState K := by
  classical
  let sorted := parallelMids seqs st
  let br := approxBracket dec (fun k ↦ sorted.getD k 0) sorted.length
  exact
    { lo := fun i ↦
        if st.lo i < st.hi i then
          if seqs i ((st.lo i + st.hi i) / 2) ≤ br.1 then (st.lo i + st.hi i) / 2 + 1 else st.lo i
        else st.lo i
      hi := fun i ↦
        if st.lo i < st.hi i then
          if seqs i ((st.lo i + st.hi i) / 2) ≤ br.1 then st.hi i else (st.lo i + st.hi i) / 2
        else st.hi i
      a := max st.a br.1
      b := min st.b br.2 }

/-- Step count of one synchronized parallel binary-search round: `O(K log K)` sort comparisons plus
`approxBracketCalls` oracle calls. -/
noncomputable def parallelRoundSteps {K : ℕ} (dec : ℝ → Bool) (decSteps : ℝ → ℕ)
    (seqs : Fin K → ℕ → ℝ) (st : ParState K) : ℕ :=
  let sorted := parallelMids seqs st
  (K + 1) * (Nat.log 2 (K + 1) + 1) +
    approxBracketCalls dec (fun k ↦ sorted.getD k 0) sorted.length *
      ((Finset.range sorted.length).sup fun k ↦ decSteps (sorted.getD k 0))

/-- Execute `R` rounds of synchronized parallel binary search starting from state `st`. -/
noncomputable def parallelRun {K : ℕ} (dec : ℝ → Bool) (seqs : Fin K → ℕ → ℝ) :
    ℕ → ParState K → ParState K
  | 0, st => st
  | r + 1, st => parallelRun dec seqs r (parallelRound dec seqs st)

/-- Total steps across `R` rounds of synchronized parallel binary search. -/
noncomputable def parallelRunSteps {K : ℕ} (dec : ℝ → Bool) (decSteps : ℝ → ℕ)
    (seqs : Fin K → ℕ → ℝ) : ℕ → ParState K → ℕ
  | 0, _ => 0
  | r + 1, st =>
    parallelRoundSteps dec decSteps seqs st +
      parallelRunSteps dec decSteps seqs r (parallelRound dec seqs st)

/-- Initial state for `K` sequences of length `N`. -/
def parallelInit (K N : ℕ) : ParState K :=
  { lo := fun _ ↦ 0, hi := fun _ ↦ N, a := 0, b := ⊤ }

/-- Synchronized parallel binary-search bracketing across `K` monotone arrays of length `N`. -/
noncomputable def parallelBinaryBracket {K : ℕ} (dec : ℝ → Bool) (seqs : Fin K → ℕ → ℝ)
    (N : ℕ) : ℝ × WithTop ℝ :=
  let st := parallelRun dec seqs (Nat.log 2 N + 1) (parallelInit K N)
  (st.a, st.b)

/-- Total step count of `parallelBinaryBracket`. -/
noncomputable def parallelBinaryBracketSteps {K : ℕ} (dec : ℝ → Bool) (decSteps : ℝ → ℕ)
    (seqs : Fin K → ℕ → ℝ) (N : ℕ) : ℕ :=
  parallelRunSteps dec decSteps seqs (Nat.log 2 N + 1) (parallelInit K N)

private theorem parallelMids_length_le {K : ℕ} (seqs : Fin K → ℕ → ℝ) (st : ParState K) :
    (parallelMids seqs st).length ≤ K := by
  classical
  unfold parallelMids
  rw [List.length_mergeSort, List.length_map]
  calc ((Finset.univ : Finset (Fin K)).toList.filter
          fun i ↦ decide (st.lo i < st.hi i)).length
      ≤ (Finset.univ : Finset (Fin K)).toList.length := List.length_filter_le _ _
    _ = K := by simp

private theorem parallelMids_sorted {K : ℕ} (seqs : Fin K → ℕ → ℝ) (st : ParState K) :
    (parallelMids seqs st).Pairwise (· ≤ ·) := by
  classical
  unfold parallelMids
  let leB : ℝ → ℝ → Bool := fun x y ↦ decide (x ≤ y)
  have htr : ∀ a b c, leB a b = true → leB b c = true → leB a c = true :=
    fun _ _ _ h1 h2 ↦ decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2))
  have htot : ∀ a b, (leB a b || leB b a) = true := fun a b ↦ by
    rcases le_total a b with h | h <;> simp [leB, h]
  exact (List.pairwise_mergeSort htr htot _).imp fun h ↦ of_decide_eq_true h

private theorem mem_parallelMids_of_lt {K : ℕ} (seqs : Fin K → ℕ → ℝ) (st : ParState K)
    {i : Fin K} (h : st.lo i < st.hi i) :
    seqs i ((st.lo i + st.hi i) / 2) ∈ parallelMids seqs st := by
  classical
  unfold parallelMids
  rw [List.mem_mergeSort, List.mem_map]
  refine ⟨i, List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ i), decide_eq_true h⟩, rfl⟩

private theorem parallelRound_inv {K : ℕ} (dec : ℝ → Bool) (seqs : Fin K → ℕ → ℝ) (N : ℕ)
    (hmono : ∀ i : Fin K, ∀ a b, a ≤ b → b < N → seqs i a ≤ seqs i b)
    {opt α : ℝ} (hopt : 0 < opt)
    (hdec_neg : ∀ r : ℝ, r ≤ 0 → dec r = false)
    (hdec_yes : ∀ r : ℝ, 0 < r → opt ≤ r → dec r = true)
    (hdec_no : ∀ r : ℝ, 0 < r → dec r = true → opt ≤ (1 + α) * r)
    (st : ParState K) {W : ℕ}
    (hbounds : ∀ i : Fin K, st.lo i ≤ st.hi i ∧ st.hi i ≤ N ∧ st.hi i - st.lo i ≤ W)
    (hlo_inv : ∀ i : Fin K, ∀ k < st.lo i, seqs i k ≤ st.a)
    (hhi_inv : ∀ i : Fin K, ∀ k, st.hi i ≤ k → k < N → st.b ≤ (seqs i k : WithTop ℝ))
    (ha_nn : 0 ≤ st.a) (ha_lt : st.a < opt)
    (hb_spec : ∀ b : ℝ, st.b = (b : WithTop ℝ) → 0 < b ∧ dec b = true ∧ opt ≤ (1 + α) * b) :
    let st' := parallelRound dec seqs st
    (∀ i : Fin K, st'.lo i ≤ st'.hi i ∧ st'.hi i ≤ N ∧ st'.hi i - st'.lo i ≤ W / 2) ∧
    (∀ i : Fin K, ∀ k < st'.lo i, seqs i k ≤ st'.a) ∧
    (∀ i : Fin K, ∀ k, st'.hi i ≤ k → k < N → st'.b ≤ (seqs i k : WithTop ℝ)) ∧
    0 ≤ st'.a ∧ st'.a < opt ∧
    (∀ b : ℝ, st'.b = (b : WithTop ℝ) → 0 < b ∧ dec b = true ∧ opt ≤ (1 + α) * b) := by
  classical
  set sorted := parallelMids seqs st
  have hpw := parallelMids_sorted seqs st
  have hget_mono : ∀ a b, a ≤ b → b < sorted.length → sorted.getD a 0 ≤ sorted.getD b 0 := by
    intro a b hab hb
    have h1 : sorted.getD a 0 = sorted[a]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have h2 : sorted.getD b 0 = sorted[b]'hb := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
    rw [h1, h2]
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact List.pairwise_iff_getElem.mp hpw a b (lt_trans hlt hb) hb hlt
    · exact le_rfl
  have hbr := (approxBracket_spec dec (fun k ↦ sorted.getD k 0) sorted.length hget_mono
    hopt hdec_neg hdec_yes hdec_no).2
  set br := approxBracket dec (fun k ↦ sorted.getD k 0) sorted.length
  dsimp only [parallelRound]
  refine ⟨?_, ?_, ?_, le_trans ha_nn (le_max_left _ _), max_lt ha_lt hbr.2.1, ?_⟩
  · intro i
    have ⟨hli, hhiN, hdiff⟩ := hbounds i
    by_cases hlt : st.lo i < st.hi i
    · simp only [hlt, ↓reduceIte]
      split_ifs
      · refine ⟨by omega, hhiN, by omega⟩
      · refine ⟨by omega, by omega, by omega⟩
    · simp only [hlt, ↓reduceIte]
      exact ⟨hli, hhiN, by omega⟩
  · intro i k hk
    have ⟨hli, hhiN, _⟩ := hbounds i
    by_cases hlt : st.lo i < st.hi i
    · simp only [hlt, ↓reduceIte] at hk
      split_ifs at hk with hmid
      · have hmid_lt : (st.lo i + st.hi i) / 2 < N := by omega
        exact le_trans (hmono i k ((st.lo i + st.hi i) / 2) (by omega) hmid_lt)
          (le_trans hmid (le_max_right _ _))
      · exact le_trans (hlo_inv i k hk) (le_max_left _ _)
    · simp only [hlt, ↓reduceIte] at hk
      exact le_trans (hlo_inv i k hk) (le_max_left _ _)
  · intro i k hk hkN
    have ⟨hli, hhiN, _⟩ := hbounds i
    by_cases hlt : st.lo i < st.hi i
    · simp only [hlt, ↓reduceIte] at hk
      split_ifs at hk with hmid
      · exact le_trans (min_le_left _ _) (hhi_inv i k hk hkN)
      · have hmem := mem_parallelMids_of_lt seqs st hlt
        obtain ⟨idx, hidx, hgi⟩ := List.mem_iff_getElem.mp hmem
        have hget : sorted.getD idx 0 = seqs i ((st.lo i + st.hi i) / 2) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, hgi]
        rcases hbr.2.2.2 idx hidx with hle | hge
        · rw [hget] at hle; exact absurd hle hmid
        · rw [hget] at hge
          exact le_trans (min_le_right _ _)
            (le_trans hge (WithTop.coe_le_coe.mpr (hmono i _ k hk hkN)))
    · simp only [hlt, ↓reduceIte] at hk
      exact le_trans (min_le_left _ _) (hhi_inv i k hk hkN)
  · intro b hb
    rcases min_cases st.b br.2 with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin] at hb; exact hb_spec b hb
    · rw [hmin] at hb; exact hbr.2.2.1 b hb

/-- Correctness of `parallelBinaryBracket`: after `Nat.log 2 N + 1` rounds, every entry of every
sequence lies outside the open bracket `(br.1, br.2)`. -/
theorem parallelBinaryBracket_spec {K : ℕ} (dec : ℝ → Bool) (seqs : Fin K → ℕ → ℝ) (N : ℕ)
    (hmono : ∀ i : Fin K, ∀ a b, a ≤ b → b < N → seqs i a ≤ seqs i b)
    {opt α : ℝ} (hopt : 0 < opt)
    (hdec_neg : ∀ r : ℝ, r ≤ 0 → dec r = false)
    (hdec_yes : ∀ r : ℝ, 0 < r → opt ≤ r → dec r = true)
    (hdec_no : ∀ r : ℝ, 0 < r → dec r = true → opt ≤ (1 + α) * r) :
    let br := parallelBinaryBracket dec seqs N
    0 ≤ br.1 ∧ br.1 < opt ∧
    (∀ b : ℝ, br.2 = (b : WithTop ℝ) → 0 < b ∧ dec b = true ∧ opt ≤ (1 + α) * b) ∧
    (∀ i : Fin K, ∀ k < N, seqs i k ≤ br.1 ∨ br.2 ≤ (seqs i k : WithTop ℝ)) := by
  have hrun : ∀ R (st : ParState K) (W : ℕ),
      (∀ i : Fin K, st.lo i ≤ st.hi i ∧ st.hi i ≤ N ∧ st.hi i - st.lo i ≤ W) →
      (∀ i : Fin K, ∀ k < st.lo i, seqs i k ≤ st.a) →
      (∀ i : Fin K, ∀ k, st.hi i ≤ k → k < N → st.b ≤ (seqs i k : WithTop ℝ)) →
      0 ≤ st.a → st.a < opt →
      (∀ b : ℝ, st.b = (b : WithTop ℝ) → 0 < b ∧ dec b = true ∧ opt ≤ (1 + α) * b) →
      let stF := parallelRun dec seqs R st
      (∀ i : Fin K, stF.lo i ≤ stF.hi i ∧ stF.hi i ≤ N ∧ stF.hi i - stF.lo i ≤ W / 2 ^ R) ∧
      (∀ i : Fin K, ∀ k < stF.lo i, seqs i k ≤ stF.a) ∧
      (∀ i : Fin K, ∀ k, stF.hi i ≤ k → k < N → stF.b ≤ (seqs i k : WithTop ℝ)) ∧
      0 ≤ stF.a ∧ stF.a < opt ∧
      (∀ b : ℝ, stF.b = (b : WithTop ℝ) → 0 < b ∧ dec b = true ∧ opt ≤ (1 + α) * b) := by
    intro R
    induction R with
    | zero =>
      intro st W h1 h2 h3 h4 h5 h6
      exact ⟨fun i ↦ by simpa [parallelRun] using h1 i, h2, h3, h4, h5, h6⟩
    | succ r ih =>
      intro st W h1 h2 h3 h4 h5 h6
      have hstep := parallelRound_inv dec seqs N hmono hopt hdec_neg hdec_yes hdec_no st
        h1 h2 h3 h4 h5 h6
      have hres := ih (parallelRound dec seqs st) (W / 2) hstep.1 hstep.2.1 hstep.2.2.1
        hstep.2.2.2.1 hstep.2.2.2.2.1 hstep.2.2.2.2.2
      have hdiv : W / 2 / 2 ^ r = W / 2 ^ (r + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      simpa only [parallelRun, hdiv] using hres
  have hfin := hrun (Nat.log 2 N + 1) (parallelInit K N) N
    (fun _ ↦ ⟨Nat.zero_le _, le_rfl, by simp [parallelInit]⟩)
    (fun _ k hk ↦ absurd hk (Nat.not_lt_zero k))
    (fun _ k hk hkN ↦ absurd hk (not_le.mpr hkN))
    le_rfl hopt (fun b hb ↦ absurd hb WithTop.top_ne_coe)
  rcases hfin with ⟨hbds, hlo, hhi, ha0, halt, hbs⟩
  refine ⟨ha0, halt, hbs, fun i k hkN ↦ ?_⟩
  have hdiv0 : N / 2 ^ (Nat.log 2 N + 1) = 0 := by
    by_cases hN0 : N = 0
    · simp [hN0]
    · exact Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by norm_num) N)
  have hdiff0 : (parallelRun dec seqs (Nat.log 2 N + 1) (parallelInit K N)).hi i -
      (parallelRun dec seqs (Nat.log 2 N + 1) (parallelInit K N)).lo i = 0 := by
    have := (hbds i).2.2; rw [hdiv0] at this; omega
  have heq : (parallelRun dec seqs (Nat.log 2 N + 1) (parallelInit K N)).lo i =
      (parallelRun dec seqs (Nat.log 2 N + 1) (parallelInit K N)).hi i := by
    have := (hbds i).1; omega
  by_cases hlt : k < (parallelRun dec seqs (Nat.log 2 N + 1) (parallelInit K N)).lo i
  · exact Or.inl (hlo i k hlt)
  · exact Or.inr (hhi i k (by omega) hkN)

/-- Step bound for `parallelBinaryBracket`: at most
`(Nat.log 2 N + 1) * ((K + 1) + T) * (Nat.log 2 (K + 1) + 1)` steps when each oracle call costs
at most `T`. -/
theorem parallelBinaryBracketSteps_le {K : ℕ} (dec : ℝ → Bool) (decSteps : ℝ → ℕ)
    (seqs : Fin K → ℕ → ℝ) (N : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hstep : ∀ r : ℝ, (decSteps r : ℝ) ≤ T) :
    (parallelBinaryBracketSteps dec decSteps seqs N : ℝ) ≤
      ((Nat.log 2 N + 1 : ℕ) : ℝ) * (((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) +
        T)) := by
  have hround : ∀ st : ParState K, (parallelRoundSteps dec decSteps seqs st : ℝ) ≤
      ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + T) := by
    intro st
    unfold parallelRoundSteps
    set sorted := parallelMids seqs st
    have hlen : sorted.length ≤ K := parallelMids_length_le seqs st
    have hcalls : approxBracketCalls dec (fun k ↦ sorted.getD k 0) sorted.length ≤
        Nat.log 2 (K + 1) + 1 :=
      le_trans (approxBracketCalls_le _ _ _)
        (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
    have hsup : (((Finset.range sorted.length).sup fun k ↦ decSteps (sorted.getD k 0) : ℕ) : ℝ) ≤
      T := by
      by_cases hne : (Finset.range sorted.length).Nonempty
      · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup (Finset.range sorted.length) hne
          (fun k ↦ decSteps (sorted.getD k 0))
        rw [hk]; exact hstep _
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp [hT]
    have hcallsR : (approxBracketCalls dec (fun k ↦ sorted.getD k 0) sorted.length : ℝ) ≤
        ((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast hcalls
    have hprod := mul_le_mul hcallsR hsup (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    nlinarith
  have hrun : ∀ R st, (parallelRunSteps dec decSteps seqs R st : ℝ) ≤
      (R : ℝ) * (((Nat.log 2 (K + 1) + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + T)) := by
    intro R
    induction R with
    | zero => intro _; simp [parallelRunSteps]
    | succ r ih =>
      intro st
      unfold parallelRunSteps
      rw [Nat.cast_add, Nat.cast_succ]
      have hr := hround st
      have hih := ih (parallelRound dec seqs st)
      linarith
  exact hrun (Nat.log 2 N + 1) (parallelInit K N)

/-! ### Uniqueness of deepest 3D dyadic box lookup across threshold-free intervals -/

/-- If two points in `ℝ^d` lie in the exact same subset of a finite dyadic-box family `F`, then
`DyadicPointLoc.build F` returns the exact same deepest box for both points. -/
theorem dyadicPointLoc_locate_eq_of_mem_iff {d : ℕ} (F : Finset (DyadicBox d))
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    (hiff : ∀ B ∈ F, B.mem x₁ ↔ B.mem x₂) :
    (DyadicPointLoc.build F).locate x₁ = (DyadicPointLoc.build F).locate x₂ := by
  have h1 := (DyadicPointLoc.build_spec F).2.2.1 x₁
  have h2 := (DyadicPointLoc.build_spec F).2.2.1 x₂
  cases hl1 : (DyadicPointLoc.build F).locate x₁ with
  | none =>
    cases hl2 : (DyadicPointLoc.build F).locate x₂ with
    | none => rfl
    | some B₂ =>
      rw [hl1, DyadicTree.isDeepestIn_none_iff] at h1
      rw [hl2, DyadicTree.isDeepestIn_some_iff] at h2
      exact absurd ((hiff B₂ h2.1).mpr h2.2.1) (h1 B₂ h2.1)
  | some B₁ =>
    cases hl2 : (DyadicPointLoc.build F).locate x₂ with
    | none =>
      rw [hl1, DyadicTree.isDeepestIn_some_iff] at h1
      rw [hl2, DyadicTree.isDeepestIn_none_iff] at h2
      exact absurd ((hiff B₁ h1.1).mp h1.2.1) (h2 B₁ h1.1)
    | some B₂ =>
      rw [hl1, DyadicTree.isDeepestIn_some_iff] at h1
      rw [hl2, DyadicTree.isDeepestIn_some_iff] at h2
      have hsc1 : B₁.scale ≤ B₂.scale := h1.2.2 B₂ h2.1 ((hiff B₂ h2.1).mpr h2.2.1)
      have hsc2 : B₂.scale ≤ B₁.scale := h2.2.2 B₁ h1.1 ((hiff B₁ h1.1).mp h1.2.1)
      have hsc : B₁.scale = B₂.scale := le_antisymm hsc1 hsc2
      have hpar := DyadicBox.parent_eq_of_mem (le_of_eq hsc) h1.2.1 ((hiff B₂ h2.1).mpr h2.2.1)
      rw [← hsc, DyadicBox.parent_self] at hpar
      exact congrArg some hpar

/-- If no `z`-boundary `(B.coord 2) * B.side / 2` or `(B.coord 2 + 1) * B.side / 2` of any box
`B ∈ ds.ldDS.boxes` lies strictly between `aStar` and `bStar`, then `ds.ldDS.queryEdges ⟨q, 2r⟩`
is constant over `r ∈ (aStar, bStar)` for every `q : Point2`. -/
theorem ldDS_queryEdges_eq_of_bracket {V : Type*} [Fintype V] [DecidableEq V]
    {P : GeometricGraph V} {hconn : P.graph.Connected} {t eps : ℝ}
    (ds : MapMatchingDS P hconn t eps)
    (hpl3_eq : ds.ldDS.pl3 = DyadicPointLoc.build ds.ldDS.boxes)
    {aStar : ℝ} {bStar : WithTop ℝ}
    (hz_cov : ∀ B ∈ ds.ldDS.boxes,
      (((B.coord 2 : ℝ) * B.side / 2 ≤ aStar ∨
          bStar ≤ (((B.coord 2 : ℝ) * B.side / 2 : ℝ) : WithTop ℝ)) ∧
       (((B.coord 2 + 1 : ℤ) : ℝ) * B.side / 2 ≤ aStar ∨
          bStar ≤ ((((B.coord 2 + 1 : ℤ) : ℝ) * B.side / 2 : ℝ) : WithTop ℝ))))
    {r₁ r₂ : ℝ} (ha1 : aStar < r₁) (hb1 : (r₁ : WithTop ℝ) < bStar)
    (ha2 : aStar < r₂) (hb2 : (r₂ : WithTop ℝ) < bStar) (q : Point2) :
    ds.ldDS.queryEdges ⟨q, 2 * r₁⟩ = ds.ldDS.queryEdges ⟨q, 2 * r₂⟩ := by
  rw [LowDensityDS.queryEdges_eq, LowDensityDS.queryEdges_eq, hpl3_eq]
  suffices hloc : (DyadicPointLoc.build ds.ldDS.boxes).locate (mkPt3 (q 0) (q 1) (2 * r₁)) =
      (DyadicPointLoc.build ds.ldDS.boxes).locate (mkPt3 (q 0) (q 1) (2 * r₂)) by
    simp only [hloc]
  refine dyadicPointLoc_locate_eq_of_mem_iff ds.ldDS.boxes fun B hB ↦ ?_
  rw [DyadicBox.mem_iff, DyadicBox.mem_iff]
  refine forall_congr' fun idx ↦ ?_
  fin_cases idx
  · simp [mkPt3_apply_zero]
  · simp [mkPt3_apply_one]
  · change ((B.coord 2 : ℝ) * B.side ≤ mkPt3 (q 0) (q 1) (2 * r₁) 2 ∧
        mkPt3 (q 0) (q 1) (2 * r₁) 2 < ((B.coord 2 + 1 : ℤ) : ℝ) * B.side) ↔
      ((B.coord 2 : ℝ) * B.side ≤ mkPt3 (q 0) (q 1) (2 * r₂) 2 ∧
        mkPt3 (q 0) (q 1) (2 * r₂) 2 < ((B.coord 2 + 1 : ℤ) : ℝ) * B.side)
    simp only [mkPt3_apply_two]
    obtain ⟨hlo_c, hhi_c⟩ := hz_cov B hB
    have hlo_iff : (B.coord 2 : ℝ) * B.side ≤ 2 * r₁ ↔ (B.coord 2 : ℝ) * B.side ≤ 2 * r₂ := by
      rcases hlo_c with hle | hge
      · exact iff_of_true (by linarith) (by linarith)
      · have h1' : r₁ < (B.coord 2 : ℝ) * B.side / 2 :=
          WithTop.coe_lt_coe.mp (lt_of_lt_of_le hb1 hge)
        have h2' : r₂ < (B.coord 2 : ℝ) * B.side / 2 :=
          WithTop.coe_lt_coe.mp (lt_of_lt_of_le hb2 hge)
        exact iff_of_false (by linarith) (by linarith)
    have hhi_iff : 2 * r₁ < ((B.coord 2 + 1 : ℤ) : ℝ) * B.side ↔
        2 * r₂ < ((B.coord 2 + 1 : ℤ) : ℝ) * B.side := by
      rcases hhi_c with hle | hge
      · exact iff_of_false (by linarith) (by linarith)
      · have h1' : r₁ < ((B.coord 2 + 1 : ℤ) : ℝ) * B.side / 2 :=
          WithTop.coe_lt_coe.mp (lt_of_lt_of_le hb1 hge)
        have h2' : r₂ < ((B.coord 2 + 1 : ℤ) : ℝ) * B.side / 2 :=
          WithTop.coe_lt_coe.mp (lt_of_lt_of_le hb2 hge)
        exact iff_of_true (by linarith) (by linarith)
    exact and_congr hlo_iff hhi_iff

/-! ### Radius-independent closed-form 3-approximation and coarse bottleneck DP (`opt ≤ R ≤
  12 opt`) -/

/-- Radius-independent closed-form pair `(a, b) ∈ [0, 1]²` (`a ≤ b`) approximating the optimal
subsegment alignment of a walk from `u` to `v` against segment `p q` within factor `3`. -/
noncomputable def coarsePairParam (u v p q : Point2) : unitInterval × unitInterval :=
  let tu := segProjParam u p q
  let tv := segProjParam v p q
  if tu ≤ tv then (tu, tv)
  else
    let m : unitInterval :=
      ⟨((tu : ℝ) + (tv : ℝ)) / 2,
        ⟨by linarith [tu.2.1, tv.2.1], by linarith [tu.2.2, tv.2.2]⟩⟩
    (m, m)

theorem coarsePairParam_le (u v p q : Point2) :
    (coarsePairParam u v p q).1 ≤ (coarsePairParam u v p q).2 := by
  unfold coarsePairParam
  dsimp only
  split_ifs with h
  · exact h
  · exact le_rfl

private theorem dist_segmentCurve_eq (p q : Point2) (a b : unitInterval) :
    dist (segmentCurve p q a) (segmentCurve p q b) = |(a : ℝ) - (b : ℝ)| * dist p q := by
  have hsq : dist (segmentCurve p q a) (segmentCurve p q b) ^ 2 =
      (|(a : ℝ) - (b : ℝ)| * dist p q) ^ 2 := by
    rw [mul_pow, sq_abs, dist_sq_eq_point2, dist_sq_eq_point2,
      segmentCurve_apply, segmentCurve_apply,
      AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have h1 : 0 ≤ dist (segmentCurve p q a) (segmentCurve p q b) := dist_nonneg
  have h2 : 0 ≤ |(a : ℝ) - (b : ℝ)| * dist p q := by positivity
  nlinarith

/-- Core `3`-approximation property of `coarsePairParam`: if a walk `π : u ↝ v` aligns to some
subsegment `seg[t₁, t₂]` (`t₁ ≤ t₂`) within distance `R`, then the radius-independent pair
`(a, b) = coarsePairParam (P.pos u) (P.pos v) p q` satisfies `dist u (seg a) ≤ 3 * R`,
`dist v (seg b) ≤ 3 * R`, and `d_F(π, seg[a, b]) ≤ 3 * R`. -/
theorem coarsePairParam_approx {V : Type*} (P : GeometricGraph V) {u v : V}
    (π : P.graph.Walk u v) (p q : Point2) {t₁ t₂ : unitInterval} (ht12 : t₁ ≤ t₂) {R : ℝ}
    (hu : dist (P.pos u) (segmentCurve p q t₁) ≤ R)
    (hv : dist (P.pos v) (segmentCurve p q t₂) ≤ R)
    (hπ : frechetDist (PolygonalCurve.ofWalk P π).eval
      (segmentCurve (segmentCurve p q t₁) (segmentCurve p q t₂)) ≤ R) :
    let ab := coarsePairParam (P.pos u) (P.pos v) p q
    dist (P.pos u) (segmentCurve p q ab.1) ≤ 3 * R ∧
    dist (P.pos v) (segmentCurve p q ab.2) ≤ 3 * R ∧
    frechetDist (PolygonalCurve.ofWalk P π).eval
      (segmentCurve (segmentCurve p q ab.1) (segmentCurve p q ab.2)) ≤ 3 * R := by
  have hR_nn : 0 ≤ R := le_trans dist_nonneg hu
  set tu := segProjParam (P.pos u) p q
  set tv := segProjParam (P.pos v) p q
  have hd_t1_tu : dist (segmentCurve p q t₁) (segmentCurve p q tu) ≤ R := by
    rw [dist_segmentCurve_eq]
    exact le_trans (abs_sub_segProjParam_mul_dist_le (P.pos u) p q t₁) hu
  have hd_t2_tv : dist (segmentCurve p q t₂) (segmentCurve p q tv) ≤ R := by
    rw [dist_segmentCurve_eq]
    exact le_trans (abs_sub_segProjParam_mul_dist_le (P.pos v) p q t₂) hv
  have hclose : ∀ (a b : unitInterval),
      dist (segmentCurve p q t₁) (segmentCurve p q a) ≤ 2 * R →
      dist (segmentCurve p q t₂) (segmentCurve p q b) ≤ 2 * R →
      dist (P.pos u) (segmentCurve p q a) ≤ 3 * R ∧
      dist (P.pos v) (segmentCurve p q b) ≤ 3 * R ∧
      frechetDist (PolygonalCurve.ofWalk P π).eval
        (segmentCurve (segmentCurve p q a) (segmentCurve p q b)) ≤ 3 * R := by
    intro a b ha hb
    refine ⟨le_trans (dist_triangle _ (segmentCurve p q t₁) _) (by linarith),
      le_trans (dist_triangle _ (segmentCurve p q t₂) _) (by linarith), ?_⟩
    have htr := frechetDist_triangle
      (PolygonalCurve.continuous_eval (PolygonalCurve.ofWalk P π))
      (continuous_segmentCurve (segmentCurve p q t₁) (segmentCurve p q t₂))
      (continuous_segmentCurve (segmentCurve p q a) (segmentCurve p q b))
    rw [frechetDist_segmentCurve] at htr
    linarith [max_le ha hb]
  unfold coarsePairParam
  dsimp only
  split_ifs with hle
  · exact hclose tu tv (by linarith) (by linarith)
  · push Not at hle
    have htv_lt : (tv : ℝ) < (tu : ℝ) := hle
    let m : unitInterval :=
      ⟨((tu : ℝ) + (tv : ℝ)) / 2,
        ⟨by linarith [tu.2.1, tv.2.1], by linarith [tu.2.2, tv.2.2]⟩⟩
    have hdiff_le : ((tu : ℝ) - (tv : ℝ)) * dist p q ≤ 2 * R := by
      have h1 : (tu : ℝ) - (t₁ : ℝ) ≤ |(t₁ : ℝ) - (tu : ℝ)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      have h2 : (t₂ : ℝ) - (tv : ℝ) ≤ |(t₂ : ℝ) - (tv : ℝ)| := le_abs_self _
      have h3 : (tu : ℝ) - (tv : ℝ) ≤ |(t₁ : ℝ) - (tu : ℝ)| + |(t₂ : ℝ) - (tv : ℝ)| := by
        have ht12' : (t₁ : ℝ) ≤ (t₂ : ℝ) := ht12
        linarith
      have hmul := mul_le_mul_of_nonneg_right h3 (dist_nonneg (x := p) (y := q))
      rw [add_mul] at hmul
      have hu' := le_trans (abs_sub_segProjParam_mul_dist_le (P.pos u) p q t₁) hu
      have hv' := le_trans (abs_sub_segProjParam_mul_dist_le (P.pos v) p q t₂) hv
      linarith
    have htu_m : dist (segmentCurve p q tu) (segmentCurve p q m) ≤ R := by
      rw [dist_segmentCurve_eq]
      have habs : |(tu : ℝ) - (m : ℝ)| = ((tu : ℝ) - (tv : ℝ)) / 2 := by
        change |(tu : ℝ) - ((tu : ℝ) + (tv : ℝ)) / 2| = ((tu : ℝ) - (tv : ℝ)) / 2
        rw [show (tu : ℝ) - ((tu : ℝ) + (tv : ℝ)) / 2 = ((tu : ℝ) - (tv : ℝ)) / 2 by ring]
        exact abs_of_nonneg (by linarith)
      rw [habs]; linarith
    have htv_m : dist (segmentCurve p q tv) (segmentCurve p q m) ≤ R := by
      rw [dist_segmentCurve_eq]
      have habs : |(tv : ℝ) - (m : ℝ)| = ((tu : ℝ) - (tv : ℝ)) / 2 := by
        change |(tv : ℝ) - ((tu : ℝ) + (tv : ℝ)) / 2| = ((tu : ℝ) - (tv : ℝ)) / 2
        rw [show (tv : ℝ) - ((tu : ℝ) + (tv : ℝ)) / 2 = -(((tu : ℝ) - (tv : ℝ)) / 2) by ring,
          abs_neg]
        exact abs_of_nonneg (by linarith)
      rw [habs]; linarith
    exact hclose m m
      (le_trans (dist_triangle _ (segmentCurve p q tu) _) (by linarith))
      (le_trans (dist_triangle _ (segmentCurve p q tv) _) (by linarith))

namespace MapMatchingDS

variable {V : Type*} [Fintype V] [DecidableEq V] {P : GeometricGraph V}
  {hconn : P.graph.Connected} {t eps : ℝ}

/-- Radius-independent coarse candidate set at query point `q` and probe radius `r`:
cluster vertices + edge orthogonal projections `edgeProjPoint` of `queryEdges`. -/
noncomputable def coarseCandSet (ds : MapMatchingDS P hconn t eps) (q : Point2) (r : ℝ) :
    Finset (SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) := by
  classical
  exact ((ds.ldDS.clusterDS.query ((Square2D.mk q (2 * r)).scale 2)).image
      SimpleGraph.MetricGraph.vertex) ∪
    ((ds.ldDS.queryEdges ⟨q, 2 * r⟩).image (edgeProjPoint P hconn q))

theorem coarseCandSet_congr (ds : MapMatchingDS P hconn t eps) (q : Point2) {r₁ r₂ : ℝ}
    (hc : ds.ldDS.clusterDS.query ((Square2D.mk q (2 * r₁)).scale 2) =
      ds.ldDS.clusterDS.query ((Square2D.mk q (2 * r₂)).scale 2))
    (he : ds.ldDS.queryEdges ⟨q, 2 * r₁⟩ = ds.ldDS.queryEdges ⟨q, 2 * r₂⟩) :
    ds.coarseCandSet q r₁ = ds.coarseCandSet q r₂ := by
  classical
  simp only [coarseCandSet, hc, he]

/-- Coarse segment bottleneck weight between candidate points `x` and `y` along `p q`. -/
noncomputable def coarseSegCost (ds : MapMatchingDS P hconn t eps) (p q : Point2)
    (x y : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) : WithTop ℝ := by
  classical
  let direct : WithTop ℝ :=
    if SameEdge x y then (max (dist (P.embed hconn x) p) (dist (P.embed hconn y) q) : ℝ)
    else ⊤
  let viaWalk : WithTop ℝ :=
    minOverFinset (endpointsFinset x) fun u ↦
      minOverFinset (endpointsFinset y) fun v ↦
        let ab := coarsePairParam (P.pos u) (P.pos v) p q
        let ep := max (max (dist (P.embed hconn x) p) (dist (P.embed hconn y) q))
          (max (dist (P.pos u) (segmentCurve p q ab.1))
               (dist (P.pos v) (segmentCurve p q ab.2)))
        max (ep : WithTop ℝ)
          (ds.gridDS.query u v (segmentCurve p q ab.1) (segmentCurve p q ab.2))
  exact min direct viaWalk

/-- Layered bottleneck DP value for reaching candidate `y` at query vertex `j`. -/
noncomputable def coarseDPLayer (ds : MapMatchingDS P hconn t eps) (Q : PolygonalCurve Point2)
    (rMid : ℝ) : ∀ j : ℕ, j ≤ Q.numSegs →
      SimpleGraph.MetricGraph (P.toWeightedGraph hconn) → WithTop ℝ
  | 0, _, y => (dist (P.embed hconn y) (Q.vert ⟨0, Nat.zero_lt_succ _⟩) : ℝ)
  | j + 1, hj, y =>
    minOverFinset (ds.coarseCandSet (Q.vert ⟨j, by omega⟩) rMid) fun x ↦
      max (ds.coarseDPLayer Q rMid j (Nat.le_of_succ_le hj) x)
        (ds.coarseSegCost (Q.vert ⟨j, by omega⟩) (Q.vert ⟨j + 1, Nat.lt_succ_of_le hj⟩) x y)

/-- Coarse bottleneck DP estimate for `minMetricGraphFrechet P hconn Q.eval` at probe radius `rMid`.
-/
noncomputable def coarseDP (ds : MapMatchingDS P hconn t eps) (Q : PolygonalCurve Point2)
    (rMid : ℝ) : WithTop ℝ :=
  minOverFinset (ds.coarseCandSet (Q.vert ⟨Q.numSegs, Nat.lt_succ_self _⟩) rMid) fun y ↦
    ds.coarseDPLayer Q rMid Q.numSegs le_rfl y

/-- Exact step count of `coarseDP ds Q rMid`. -/
noncomputable def coarseDPSteps (ds : MapMatchingDS P hconn t eps) (Q : PolygonalCurve Point2)
    (rMid : ℝ) : ℕ :=
  (∑ j : Fin (Q.numSegs + 1),
    (ds.ldDS.querySteps ⟨Q.vert j, 2 * rMid⟩ + (ds.coarseCandSet (Q.vert j) rMid).card)) +
  ∑ j : Fin Q.numSegs,
    ∑ x ∈ ds.coarseCandSet (Q.vert j.castSucc) rMid,
      ∑ y ∈ ds.coarseCandSet (Q.vert j.succ) rMid, ds.segFeasibleSteps x y

end MapMatchingDS

private theorem coarseSegCost_sound {V : Type*} [Fintype V] [DecidableEq V]
    {P : GeometricGraph V} {hconn : P.graph.Connected} {t eps : ℝ}
    (ds : MapMatchingDS P hconn t eps)
    (hgrid_lo : ∀ (u v : V) (p q : Point2),
      minWalkFrechet P u v (segmentCurve p q) ≤ ds.gridDS.query u v p q)
    {p q : Point2} {x y : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)} {R : ℝ}
    (hcost : ds.coarseSegCost p q x y ≤ (R : WithTop ℝ)) :
    ∃ γ : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
      Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      frechetDist (P.embed hconn ∘ γ) (segmentCurve p q) ≤ R := by
  classical
  unfold MapMatchingDS.coarseSegCost at hcost
  rcases min_le_iff.mp hcost with hdir | hwalk
  · split_ifs at hdir with hsame
    · rw [WithTop.coe_le_coe] at hdir
      obtain ⟨η, hc, h0η, h1η, hemb⟩ := exists_curve_of_sameEdge P hconn hsame
      refine ⟨η, hc, h0η, h1η, ?_⟩
      rw [hemb, frechetDist_segmentCurve]
      exact hdir
    · exact absurd hdir (not_le_of_gt (WithTop.coe_lt_top R))
  · let f : V → WithTop ℝ := fun u ↦ minOverFinset (endpointsFinset y) fun v ↦
      let ab := coarsePairParam (P.pos u) (P.pos v) p q
      let ep := max (max (dist (P.embed hconn x) p) (dist (P.embed hconn y) q))
        (max (dist (P.pos u) (segmentCurve p q ab.1))
             (dist (P.pos v) (segmentCurve p q ab.2)))
      max (ep : WithTop ℝ)
        (ds.gridDS.query u v (segmentCurve p q ab.1) (segmentCurve p q ab.2))
    cases hval : minOverFinset (endpointsFinset x) f with
    | top =>
      change minOverFinset (endpointsFinset x) f ≤ (R : WithTop ℝ) at hwalk
      rw [hval] at hwalk
      exact absurd hwalk (not_le_of_gt (WithTop.coe_lt_top R))
    | coe w =>
      change minOverFinset (endpointsFinset x) f ≤ (R : WithTop ℝ) at hwalk
      rw [hval, WithTop.coe_le_coe] at hwalk
      obtain ⟨u, hu, hvu⟩ := exists_eq_of_minOverFinset_eq_coe hval
      obtain ⟨v, hv, hterm⟩ := exists_eq_of_minOverFinset_eq_coe hvu
      have hterm_le := (le_of_eq hterm).trans (WithTop.coe_le_coe.mpr hwalk)
      set ab := coarsePairParam (P.pos u) (P.pos v) p q
      rcases max_le_iff.mp hterm_le with ⟨hep, hq⟩
      rw [WithTop.coe_le_coe] at hep
      have hxp : dist (P.embed hconn x) p ≤ R :=
        le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hep)
      have hyq : dist (P.embed hconn y) q ≤ R :=
        le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hep)
      have hup : dist (P.pos u) (segmentCurve p q ab.1) ≤ R :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hep)
      have hvq : dist (P.pos v) (segmentCurve p q ab.2) ≤ R :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hep)
      have hmw : minWalkFrechet P u v (segmentCurve (segmentCurve p q ab.1)
          (segmentCurve p q ab.2)) ≤ (R : WithTop ℝ) :=
        le_trans (hgrid_lo u v _ _) hq
      obtain ⟨π, -, hπ_eq⟩ := exists_optimal_isPath_segment P (hconn u v)
        (segmentCurve p q ab.1) (segmentCurve p q ab.2)
      rw [hπ_eq, WithTop.coe_le_coe] at hmw
      exact exists_curve_segment_of_walk P hconn
        (mem_endpointsFinset_iff.mp hu) (mem_endpointsFinset_iff.mp hv)
        p q (coarsePairParam_le (P.pos u) (P.pos v) p q) hxp hyq hup hvq π hmw

/-- Soundness of `coarseDP`: `minMetricGraphFrechet P hconn Q.eval ≤ ds.coarseDP Q rMid`. -/
theorem coarseDP_sound {V : Type*} [Fintype V] [DecidableEq V]
    {P : GeometricGraph V} {hconn : P.graph.Connected} {t eps : ℝ}
    (ds : MapMatchingDS P hconn t eps)
    (hgrid_lo : ∀ (u v : V) (p q : Point2),
      minWalkFrechet P u v (segmentCurve p q) ≤ ds.gridDS.query u v p q)
    (Q : PolygonalCurve Point2) (rMid : ℝ) :
    (minMetricGraphFrechet P hconn Q.eval : WithTop ℝ) ≤ ds.coarseDP Q rMid := by
  classical
  cases hdp : ds.coarseDP Q rMid with
  | top => exact le_top
  | coe R =>
    rw [WithTop.coe_le_coe]
    obtain ⟨yL, -, hyL⟩ := exists_eq_of_minOverFinset_eq_coe hdp
    by_cases hm0 : Q.numSegs = 0
    · have hlayer_eq : ∀ {a b : ℕ} (ha : a ≤ Q.numSegs) (hb : b ≤ Q.numSegs),
          a = b → ds.coarseDPLayer Q rMid a ha yL = ds.coarseDPLayer Q rMid b hb yL := by
        rintro a _ ha hb rfl; rfl
      have hy0 : ds.coarseDPLayer Q rMid 0 (Nat.zero_le _) yL = (R : WithTop ℝ) := by
        rw [hlayer_eq le_rfl (Nat.zero_le _) hm0] at hyL
        exact hyL
      simp only [MapMatchingDS.coarseDPLayer, WithTop.coe_eq_coe] at hy0
      refine le_trans (minMetricGraphFrechet_le P hconn Q.eval (fun _ ↦ yL) continuous_const) ?_
      refine frechetDist_le_of_reparam (hy0 ▸ dist_nonneg) isReparam_id isReparam_id fun u ↦ ?_
      simp only [id_eq, Function.comp_apply, PolygonalCurve.eval_of_numSegs_zero Q hm0]
      exact le_of_eq hy0
    · have hm_pos : 0 < Q.numSegs := Nat.pos_of_ne_zero hm0
      have hchain : ∀ k (hk : k ≤ Q.numSegs),
          ∀ y, ds.coarseDPLayer Q rMid k hk y ≤ (R : WithTop ℝ) →
            ∃ xs : Fin (k + 1) → SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
              xs ⟨k, Nat.lt_succ_self k⟩ = y ∧
              dist (P.embed hconn (xs ⟨0, Nat.zero_lt_succ k⟩)) (Q.vert ⟨0, Nat.zero_lt_succ _⟩) ≤
                R ∧
              ∀ j : Fin k, ds.coarseSegCost (Q.vert ⟨j.1, by omega⟩)
                (Q.vert ⟨j.1 + 1, by omega⟩) (xs j.castSucc) (xs j.succ) ≤ (R : WithTop ℝ) := by
        intro k
        induction k with
        | zero =>
          intro _ y hy
          simp only [MapMatchingDS.coarseDPLayer, WithTop.coe_le_coe] at hy
          exact ⟨fun _ ↦ y, rfl, hy, fun j ↦ Fin.elim0 j⟩
        | succ k ih =>
          intro hk y hy
          unfold MapMatchingDS.coarseDPLayer at hy
          cases hmin : minOverFinset (ds.coarseCandSet (Q.vert ⟨k, by omega⟩) rMid) (fun x ↦
              max (ds.coarseDPLayer Q rMid k (Nat.le_of_succ_le hk) x)
                (ds.coarseSegCost (Q.vert ⟨k, by omega⟩)
                  (Q.vert ⟨k + 1, Nat.lt_succ_of_le hk⟩) x y)) with
          | top =>
            rw [hmin] at hy; exact absurd hy (not_le_of_gt (WithTop.coe_lt_top R))
          | coe w =>
            rw [hmin, WithTop.coe_le_coe] at hy
            obtain ⟨xp, -, hxp_eq⟩ := exists_eq_of_minOverFinset_eq_coe hmin
            have hxp_le : max (ds.coarseDPLayer Q rMid k (Nat.le_of_succ_le hk) xp)
                (ds.coarseSegCost (Q.vert ⟨k, by omega⟩)
                  (Q.vert ⟨k + 1, Nat.lt_succ_of_le hk⟩) xp y) ≤ (R : WithTop ℝ) := by
              rw [hxp_eq]; exact WithTop.coe_le_coe.mpr hy
            rcases max_le_iff.mp hxp_le with ⟨hdp_p, hseg_p⟩
            obtain ⟨xsp, hlast, h0p, hfp⟩ := ih (Nat.le_of_succ_le hk) xp hdp_p
            let xs : Fin (k + 2) → SimpleGraph.MetricGraph (P.toWeightedGraph hconn) := fun i ↦
              if hlt : i.1 ≤ k then xsp ⟨i.1, Nat.lt_succ_of_le hlt⟩ else y
            refine ⟨xs, by simp [xs], by simpa [xs] using h0p, fun j ↦ ?_⟩
            by_cases hj : j.1 < k
            · simp only [xs, Fin.val_castSucc, Fin.val_succ, show j.1 ≤ k by omega,
                show j.1 + 1 ≤ k by omega, ↓reduceDIte]
              exact hfp ⟨j.1, hj⟩
            · have hjeq : j.1 = k := by omega
              simp only [xs, Fin.val_castSucc, Fin.val_succ, show j.1 ≤ k by omega,
                show ¬ j.1 + 1 ≤ k by omega, ↓reduceDIte]
              have hl' : xsp ⟨j.1, Nat.lt_succ_of_le (by omega)⟩ = xp := by simpa [hjeq] using hlast
              rw [hl']; simpa [hjeq] using hseg_p
      obtain ⟨xs, -, h0d, hxs_c⟩ := hchain Q.numSegs le_rfl yL (le_of_eq hyL)
      have hR_nn : 0 ≤ R := le_trans dist_nonneg h0d
      have hseg : ∀ j : Fin Q.numSegs,
          ∃ γ : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
            Continuous γ ∧ γ 0 = xs j.castSucc ∧ γ 1 = xs j.succ ∧
            frechetDist (P.embed hconn ∘ γ)
              (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ)) ≤ R := fun j ↦
        coarseSegCost_sound ds hgrid_lo (hxs_c j)
      choose γs hc h0s h1s hfr using hseg
      obtain ⟨γ, hγc, hγfr⟩ := polygonalCurve_glue P hconn Q hm_pos xs γs hc h0s h1s hR_nn hfr
      exact le_trans (minMetricGraphFrechet_le P hconn Q.eval γ hγc) hγfr

/-- `12`-approximation upper bound for `coarseDP` when `coarseCandSet` at `rMid` agrees with `opt`
on all vertices of `Q`. -/
theorem coarseDP_le_twelve {V : Type*} [Fintype V] [DecidableEq V]
    {P : GeometricGraph V} {hconn : P.graph.Connected} {t eps : ℝ} (h0 : 0 < eps)
    (ds : MapMatchingDS P hconn t eps)
    (hgrid_hi : ∀ (u v : V) (p q : Point2) (d : ℝ),
      minWalkFrechet P u v (segmentCurve p q) = (d : WithTop ℝ) →
      ds.gridDS.query u v p q ≤ (((1 + epsEff eps / 4) * d : ℝ) : WithTop ℝ))
    (hclus_cov : ∀ S : Square2D, 0 < S.halfSide →
      ∀ v : V, P.pos v ∈ S.toSet →
        ∃ z ∈ ds.ldDS.clusterDS.query S, P.vertexDist v z ≤ ((epsEff eps / 16) / 4) * S.halfSide)
    (hld_edges : ∀ S : Square2D, 0 < S.halfSide →
      ∀ e ∈ P.graph.edgeSet, (epsEff eps / 16) * S.halfSide ≤ P.edgeLength e →
      (P.edgeSegment e ∩ S.toSet).Nonempty → e ∈ ds.ldDS.queryEdges S)
    (Q : PolygonalCurve Point2) {rMid : ℝ}
    (hopt_pos : 0 < minMetricGraphFrechet P hconn Q.eval)
    (hset_eq : ∀ j : Fin (Q.numSegs + 1),
      ds.coarseCandSet (Q.vert j) rMid =
        ds.coarseCandSet (Q.vert j) (minMetricGraphFrechet P hconn Q.eval)) :
    ds.coarseDP Q rMid ≤ ((12 * minMetricGraphFrechet P hconn Q.eval : ℝ) : WithTop ℝ) := by
  classical
  set opt := minMetricGraphFrechet P hconn Q.eval
  set δ := epsEff eps
  have hδ0 : 0 < δ := epsEff_pos h0
  have hδ1 : δ ≤ 1 / 2 := epsEff_le_half eps
  -- Helper: `coarseCandSet q opt` covers every metric-graph point within `(17 / 16) * opt` of `q`
  have hcov_coarse : ∀ (q : Point2) (p : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)),
      dist (P.embed hconn p) q ≤ (17 / 16) * opt →
      ∃ z ∈ ds.coarseCandSet q opt, dist p z ≤ (17 / 16) * opt := by
    intro q p hpq
    set S := Square2D.mk q (2 * opt)
    have hS_pos : 0 < S.halfSide := by change 0 < 2 * opt; positivity
    have hS2_pos : 0 < (S.scale 2).halfSide := by rw [Square2D.scale_halfSide]; positivity
    have hpS : P.embed hconn p ∈ S.toSet := by
      rw [Square2D.mem_toSet_iff]
      exact ⟨le_trans (abs_sub_le_dist_point2 _ _ 0) (by linarith),
        le_trans (abs_sub_le_dist_point2 _ _ 1) (by linarith)⟩
    have hvert : ∀ v : V, P.pos v ∈ (S.scale 2).toSet →
        ∃ z ∈ ds.coarseCandSet q opt,
          dist (SimpleGraph.MetricGraph.vertex v :
            SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) z ≤ (δ / 16) * opt := by
      intro v hv
      obtain ⟨z₀, hz₀, hdz⟩ := hclus_cov (S.scale 2) hS2_pos v hv
      refine ⟨SimpleGraph.MetricGraph.vertex z₀, ?_, ?_⟩
      · unfold MapMatchingDS.coarseCandSet
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z₀, hz₀, rfl⟩)
      · rw [SimpleGraph.MetricGraph.dist_vertex, GeometricGraph.toWeightedGraph_graph]
        have hw : (P.toWeightedGraph hconn).weight = P.edgeLength :=
          funext (P.toWeightedGraph_weight hconn)
        rw [hw]
        have hvd : SimpleGraph.vertexDist P.graph P.edgeLength v z₀ ≤ P.vertexDist v z₀ := by
          obtain ⟨π, -, hπ⟩ := P.exists_isPath_walkLength_eq_vertexDist (hconn v z₀)
          rw [← hπ]
          have hwl : ∀ {a b : V} (w : P.graph.Walk a b),
              P.walkLength w = SimpleGraph.walkLength P.edgeLength w := by
            intro a b w
            induction w with
            | nil => simp
            | cons h q ih => simp [ih]
          rw [hwl π]
          exact SimpleGraph.vertexDist_le (fun _ _ _ ↦ P.edgeLength_nonneg _) π
        rw [Square2D.scale_halfSide] at hdz
        change P.vertexDist v z₀ ≤ ((δ / 16) / 4) * (2 * (2 * opt)) at hdz
        linarith
    induction p using SimpleGraph.MetricGraph.ind_simple with
    | vertex v =>
      rw [P.embed_vertex] at hpS
      have hv2 : P.pos v ∈ (S.scale 2).toSet := by
        rw [Square2D.mem_toSet_iff] at hpS ⊢
        simp only [Square2D.scale_center, Square2D.scale_halfSide]
        exact ⟨by linarith [hpS.1], by linarith [hpS.2]⟩
      obtain ⟨z, hz, hdz⟩ := hvert v hv2
      exact ⟨z, hz, by nlinarith⟩
    | edgePoint d s =>
      by_cases hlong : (δ / 16) * S.halfSide ≤ P.edgeLength d.edge
      · have he_mem : d.edge ∈ ds.ldDS.queryEdges S := hld_edges S hS_pos d.edge d.adj hlong
          ⟨P.embed hconn (SimpleGraph.MetricGraph.edgePoint d s), by
            rw [P.embed_edgePoint, ← segmentCurve_apply]
            change segmentCurve (P.pos d.fst) (P.pos d.snd) s ∈ P.edgeSegment s(d.fst, d.snd)
            rw [P.edgeSegment_mk]; exact segmentCurve_mem_segment _ _ _, hpS⟩
        refine ⟨edgeProjPoint P hconn q d.edge, ?_, ?_⟩
        · unfold MapMatchingDS.coarseCandSet
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d.edge, he_mem, rfl⟩)
        · rw [dist_comm]
          exact le_trans (dist_edgeProjPoint_le P hconn q d s) hpq
      · push Not at hlong
        have hwt : (P.toWeightedGraph hconn).weight d.edge = P.edgeLength d.edge :=
          P.toWeightedGraph_weight hconn d.edge
        have hlen_lt : P.edgeLength d.edge < (δ / 8) * opt := by
          change (δ / 16) * (2 * opt) > P.edgeLength d.edge at hlong; linarith
        have hnear : ∃ v : V, P.pos v ∈ (S.scale 2).toSet ∧
            dist (SimpleGraph.MetricGraph.edgePoint d s)
              (SimpleGraph.MetricGraph.vertex v :
                SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) ≤ (δ / 16) * opt := by
          rcases le_total (s : ℝ) (1 / 2) with hs | hs
          · refine ⟨d.fst, ?_, ?_⟩
            · have hd : dist (SimpleGraph.MetricGraph.edgePoint d s)
                  (SimpleGraph.MetricGraph.vertex d.fst :
                    SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) ≤ (δ / 16) * opt := by
                rw [← SimpleGraph.MetricGraph.edgePoint_zero d]
                have h2' := SimpleGraph.MetricGraph.dist_edgePoint_self_le d s 0
                rw [hwt] at h2'
                have habs : |(s : ℝ) - ((0 : unitInterval) : ℝ)| = (s : ℝ) := by
                  simp [abs_of_nonneg s.2.1]
                rw [habs] at h2'
                nlinarith [P.edgeLength_nonneg d.edge, s.2.1]
              have hdp : dist (P.pos d.fst)
                (P.embed hconn (SimpleGraph.MetricGraph.edgePoint d s)) ≤
                  2 * opt := by
                have h2' := P.dist_embed_le hconn (SimpleGraph.MetricGraph.edgePoint d s)
                  (SimpleGraph.MetricGraph.vertex d.fst)
                rw [P.embed_vertex, dist_comm] at h2'; nlinarith
              rw [Square2D.mem_toSet_iff] at hpS ⊢
              simp only [Square2D.scale_center, Square2D.scale_halfSide]
              have hx0 := le_trans (abs_sub_le_dist_point2 _ _ 0) hdp
              have hx1 := le_trans (abs_sub_le_dist_point2 _ _ 1) hdp
              have hp0 : |P.embed hconn (SimpleGraph.MetricGraph.edgePoint d s) 0 - q 0| ≤
                  2 * opt := hpS.1
              have hp1 : |P.embed hconn (SimpleGraph.MetricGraph.edgePoint d s) 1 - q 1| ≤
                  2 * opt := hpS.2
              exact ⟨le_trans (abs_sub_le _ _ _) (by linarith),
                le_trans (abs_sub_le _ _ _) (by linarith)⟩
            · rw [← SimpleGraph.MetricGraph.edgePoint_zero d]
              have h2' := SimpleGraph.MetricGraph.dist_edgePoint_self_le d s 0
              rw [hwt] at h2'
              have habs : |(s : ℝ) - ((0 : unitInterval) : ℝ)| = (s : ℝ) := by
                simp [abs_of_nonneg s.2.1]
              rw [habs] at h2'
              nlinarith [P.edgeLength_nonneg d.edge, s.2.1]
          · refine ⟨d.snd, ?_, ?_⟩
            · have hd : dist (SimpleGraph.MetricGraph.edgePoint d s)
                  (SimpleGraph.MetricGraph.vertex d.snd :
                    SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) ≤ (δ / 16) * opt := by
                rw [← SimpleGraph.MetricGraph.edgePoint_one d]
                have h2' := SimpleGraph.MetricGraph.dist_edgePoint_self_le d s 1
                rw [hwt] at h2'
                have habs : |(s : ℝ) - ((1 : unitInterval) : ℝ)| = 1 - (s : ℝ) := by
                  rw [abs_sub_comm]; simp [abs_of_nonneg (sub_nonneg.mpr s.2.2)]
                rw [habs] at h2'
                nlinarith [P.edgeLength_nonneg d.edge, s.2.2]
              have hdp : dist (P.pos d.snd)
                (P.embed hconn (SimpleGraph.MetricGraph.edgePoint d s)) ≤
                  2 * opt := by
                have h2' := P.dist_embed_le hconn (SimpleGraph.MetricGraph.edgePoint d s)
                  (SimpleGraph.MetricGraph.vertex d.snd)
                rw [P.embed_vertex, dist_comm] at h2'; nlinarith
              rw [Square2D.mem_toSet_iff] at hpS ⊢
              simp only [Square2D.scale_center, Square2D.scale_halfSide]
              have hx0 := le_trans (abs_sub_le_dist_point2 _ _ 0) hdp
              have hx1 := le_trans (abs_sub_le_dist_point2 _ _ 1) hdp
              have hp0 : |P.embed hconn (SimpleGraph.MetricGraph.edgePoint d s) 0 - q 0| ≤
                  2 * opt := hpS.1
              have hp1 : |P.embed hconn (SimpleGraph.MetricGraph.edgePoint d s) 1 - q 1| ≤
                  2 * opt := hpS.2
              exact ⟨le_trans (abs_sub_le _ _ _) (by linarith),
                le_trans (abs_sub_le _ _ _) (by linarith)⟩
            · rw [← SimpleGraph.MetricGraph.edgePoint_one d]
              have h2' := SimpleGraph.MetricGraph.dist_edgePoint_self_le d s 1
              rw [hwt] at h2'
              have habs : |(s : ℝ) - ((1 : unitInterval) : ℝ)| = 1 - (s : ℝ) := by
                rw [abs_sub_comm]; simp [abs_of_nonneg (sub_nonneg.mpr s.2.2)]
              rw [habs] at h2'
              nlinarith [P.edgeLength_nonneg d.edge, s.2.2]
        obtain ⟨v, hv, hdv⟩ := hnear
        obtain ⟨z, hz, hdz⟩ := hvert v hv
        exact ⟨z, hz,
          le_trans (dist_triangle _ (SimpleGraph.MetricGraph.vertex v) z) (by nlinarith)⟩
  obtain ⟨γ, hγc, hγfr⟩ := exists_curve_of_minMetricGraphFrechet_lt P hconn Q.eval
    (show opt < (17 / 16) * opt by linarith)
  by_cases hm0 : Q.numSegs = 0
  · have hd0 : dist (P.embed hconn (γ 0)) (Q.vert ⟨0, Nat.zero_lt_succ _⟩) ≤ (17 / 16) * opt := by
      have h := frechetDist_endpoints_le_left ((continuous_embed P hconn).comp hγc)
        (PolygonalCurve.continuous_eval Q)
      rw [Function.comp_apply, PolygonalCurve.eval_zero] at h
      exact le_trans h hγfr.le
    obtain ⟨z, hz, hdz⟩ := hcov_coarse (Q.vert ⟨0, Nat.zero_lt_succ _⟩) (γ 0) hd0
    rw [← hset_eq ⟨0, Nat.zero_lt_succ _⟩] at hz
    have hze : dist (P.embed hconn z) (Q.vert ⟨0, Nat.zero_lt_succ _⟩) ≤ 12 * opt := by
      have h1' := P.dist_embed_le hconn (γ 0) z
      rw [dist_comm (P.embed hconn (γ 0)) (P.embed hconn z)] at h1'
      have htri := dist_triangle (P.embed hconn z) (P.embed hconn (γ 0))
        (Q.vert ⟨0, Nat.zero_lt_succ _⟩)
      linarith
    have hlayer_eq : ∀ {a b : ℕ} (ha : a ≤ Q.numSegs) (hb : b ≤ Q.numSegs),
        a = b → ds.coarseDPLayer Q rMid a ha z = ds.coarseDPLayer Q rMid b hb z := by
      rintro a _ ha hb rfl; rfl
    have hz' : z ∈ ds.coarseCandSet (Q.vert ⟨Q.numSegs, Nat.lt_succ_self _⟩) rMid := by
      have hidx : (⟨Q.numSegs, Nat.lt_succ_self _⟩ : Fin (Q.numSegs + 1)) =
          ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hm0
      rwa [hidx]
    unfold MapMatchingDS.coarseDP
    refine le_trans (minOverFinset_le hz') ?_
    rw [hlayer_eq le_rfl (Nat.zero_le _) hm0]
    simp only [MapMatchingDS.coarseDPLayer, WithTop.coe_le_coe]
    exact hze
  · have hm_pos : 0 < Q.numSegs := Nat.pos_of_ne_zero hm0
    obtain ⟨xs, γs, hxs_d, hγs⟩ := polygonalCurve_split P hconn Q hm_pos γ hγc hγfr
    have hcov_all : ∀ j : Fin (Q.numSegs + 1),
        ∃ z ∈ ds.coarseCandSet (Q.vert j) rMid, dist (xs j) z ≤ (17 / 16) * opt := fun j ↦ by
      obtain ⟨z, hz, hdz⟩ := hcov_coarse (Q.vert j) (xs j) (hxs_d j)
      exact ⟨z, (hset_eq j).symm ▸ hz, hdz⟩
    choose zs hzs_mem hzs_dist using hcov_all
    have hzs_emb : ∀ j : Fin (Q.numSegs + 1),
        dist (P.embed hconn (zs j)) (Q.vert j) ≤ (17 / 8) * opt := fun j ↦ by
      have h1' := P.dist_embed_le hconn (xs j) (zs j)
      rw [dist_comm (P.embed hconn (xs j)) (P.embed hconn (zs j))] at h1'
      have htri := dist_triangle (P.embed hconn (zs j)) (P.embed hconn (xs j)) (Q.vert j)
      linarith [hxs_d j, hzs_dist j]
    have hseg_le : ∀ j : Fin Q.numSegs,
        ds.coarseSegCost (Q.vert j.castSucc) (Q.vert j.succ) (zs j.castSucc) (zs j.succ) ≤
          ((12 * opt : ℝ) : WithTop ℝ) := by
      intro j
      obtain ⟨η₁, hc1, h10, h11, hd1⟩ :=
        exists_geodesic_curve P hconn (xs j.castSucc) (zs j.castSucc)
      let η₁rev : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn) :=
        fun s ↦ η₁ (unitInterval.symm s)
      have hc_symm : Continuous (unitInterval.symm : unitInterval → unitInterval) :=
        Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
      obtain ⟨η₂, hc2, h20, h21, hd2⟩ := exists_geodesic_curve P hconn (xs j.succ) (zs j.succ)
      obtain ⟨hcγ, hγ0, hγ1, hγfr⟩ := hγs j
      obtain ⟨γ', hcγ', hγ'0, hγ'1, hγ'fr⟩ :=
        frechetDist_metric_extend_segment_le P hconn (hc1.comp hc_symm) hcγ hc2
          (show η₁rev 0 = zs j.castSucc by simp only [η₁rev, unitInterval.symm_zero, h11])
          (show η₁rev 1 = xs j.castSucc by simp only [η₁rev, unitInterval.symm_one, h10])
          hγ0 hγ1 h20 h21
          (Q.vert j.castSucc) (Q.vert j.succ) (by positivity) hγfr
          (fun s ↦ le_trans (hd1 (unitInterval.symm s)) (hzs_dist j.castSucc))
          (fun s ↦ le_trans (hd2 s) (hzs_dist j.succ))
      set R1 := (9 / 4) * opt
      have hlt_R1 : frechetDist (P.embed hconn ∘ γ')
          (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ)) < R1 :=
        lt_of_le_of_lt hγ'fr (by dsimp only [R1]; linarith)
      obtain ⟨h0d, h1d, hdec⟩ := metricGraph_segment_decompose P hconn γ' hcγ'
        (Q.vert j.castSucc) (Q.vert j.succ) hlt_R1
      rw [hγ'0] at h0d hdec
      rw [hγ'1] at h1d hdec
      unfold MapMatchingDS.coarseSegCost
      rcases hdec with hsame | ⟨u, v, t₁, t₂, hu_end, hv_end, ht12, hu_d, hv_d, hmw⟩
      · refine le_trans (min_le_left _ _) ?_
        simp only [hsame, ↓reduceIte, WithTop.coe_le_coe]
        exact le_trans (max_le h0d h1d) (by dsimp only [R1]; linarith)
      · refine le_trans (min_le_right _ _) ?_
        refine le_trans (minOverFinset_le (mem_endpointsFinset_iff.mpr hu_end)) ?_
        refine le_trans (minOverFinset_le (mem_endpointsFinset_iff.mpr hv_end)) ?_
        obtain ⟨π, -, hπ_eq⟩ := exists_optimal_isPath_segment P (hconn u v)
          (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) t₁)
          (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) t₂)
        rw [hπ_eq, WithTop.coe_le_coe] at hmw
        have ⟨hau, hbv, h3R⟩ := coarsePairParam_approx P π (Q.vert j.castSucc) (Q.vert j.succ)
          ht12 hu_d hv_d hmw
        set ab := coarsePairParam (P.pos u) (P.pos v) (Q.vert j.castSucc) (Q.vert j.succ)
        refine max_le ?_ ?_
        · rw [WithTop.coe_le_coe]
          dsimp only [R1] at h0d h1d hau hbv
          exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
        · obtain ⟨π', -, hπ'_eq⟩ := exists_optimal_isPath_segment P (hconn u v)
            (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) ab.1)
            (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) ab.2)
          set d' := frechetDist (PolygonalCurve.ofWalk P π').eval
            (segmentCurve (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) ab.1)
              (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) ab.2))
          have hd'_le : d' ≤ 3 * R1 := by
            have h1' : (d' : WithTop ℝ) ≤ ((3 * R1 : ℝ) : WithTop ℝ) := by
              rw [← hπ'_eq]
              exact le_trans (minWalkFrechet_le P π _) (WithTop.coe_le_coe.mpr h3R)
            exact WithTop.coe_le_coe.mp h1'
          have hq_le := hgrid_hi u v _ _ d' hπ'_eq
          change ds.gridDS.query u v _ _ ≤ (((1 + δ / 4) * d' : ℝ) : WithTop ℝ) at hq_le
          refine le_trans hq_le (WithTop.coe_le_coe.mpr ?_)
          dsimp only [R1] at hd'_le
          nlinarith
    have hlayer : ∀ k (hk : k ≤ Q.numSegs),
        ds.coarseDPLayer Q rMid k hk (zs ⟨k, Nat.lt_succ_of_le hk⟩) ≤
          ((12 * opt : ℝ) : WithTop ℝ) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [MapMatchingDS.coarseDPLayer, WithTop.coe_le_coe]
        linarith [hzs_emb ⟨0, Nat.zero_lt_succ _⟩]
      | succ k ih =>
        intro hk
        unfold MapMatchingDS.coarseDPLayer
        refine le_trans (minOverFinset_le (hzs_mem ⟨k, by omega⟩)) ?_
        exact max_le (ih (Nat.le_of_succ_le hk)) (hseg_le ⟨k, by omega⟩)
    exact le_trans (minOverFinset_le (hzs_mem ⟨Q.numSegs, Nat.lt_succ_self _⟩))
      (hlayer Q.numSegs le_rfl)

theorem coarseDPSteps_le {V : Type*} [Fintype V] [DecidableEq V]
    {P : GeometricGraph V} {hconn : P.graph.Connected}
    {lam : ℕ} (hlam : 1 ≤ lam) {t eps : ℝ} (ht : 1 ≤ t) (h0 : 0 < eps) (h1 : eps < 1)
    (hn : 2 ≤ Fintype.card V)
    (ds : MapMatchingDS P hconn t eps)
    (hgrid_st : ∀ u v : V,
      (ds.gridDS.querySteps u v : ℝ) ≤
        9 * 10 ^ 7 * (((8 * lam : ℕ) : ℝ) / (epsEff eps / 4)) * Real.sqrt P.complexity)
    (hclus_card : ∀ S : Square2D, 0 < S.halfSide →
      ((ds.ldDS.clusterDS.query S).card : ℝ) ≤ 82 * (t / ((epsEff eps / 16) / 4)) ^ 2)
    (hld_ecard : ∀ S : Square2D, 0 < S.halfSide →
      ((ds.ldDS.queryEdges S).card : ℝ) ≤
        4320000 * (lam : ℝ) / (epsEff eps / 16) ^ 2)
    (hld_st : ∀ S : Square2D, 0 < S.halfSide →
      (ds.ldDS.querySteps S : ℝ) ≤
        40 * ((Nat.log 2 (16 * P.complexity + 9) + 1 : ℕ) : ℝ) +
          650000 * (t / (epsEff eps / 16)) ^ 2 + 30240000 * (lam : ℝ) / (epsEff eps / 16) ^ 3)
    (Q : PolygonalCurve Point2) {rMid : ℝ} (hr : 0 < rMid) :
    (ds.coarseDPSteps Q rMid : ℝ) ≤
      10 ^ 35 * phi lam t eps * ((lam : ℝ) / eps) * (Q.numVerts : ℝ) * Real.sqrt P.complexity := by
  classical
  set δ := epsEff eps
  have hδ0 : 0 < δ := epsEff_pos h0
  have hcomp_ge1 : 1 ≤ P.complexity := by rw [GeometricGraph.complexity_eq]; omega
  have hsqrt_ge1 : 1 ≤ Real.sqrt P.complexity := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    have : (1 : ℝ) ≤ (P.complexity : ℝ) := by exact_mod_cast hcomp_ge1
    linarith
  have hlamR : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have h1e : 1 ≤ 1 / eps := (one_le_div h0).mpr h1.le
  have hlam_e : 1 ≤ (lam : ℝ) / eps := by
    rw [div_eq_mul_one_div]; exact one_le_mul_of_one_le_of_one_le hlamR h1e
  have hinv := one_div_epsEff_le h0 h1
  set B := (lam : ℝ) / eps ^ 3 + t ^ 2 / eps ^ 2
  have hB_ge1 : 1 ≤ B := by
    have h1e3 : 1 ≤ (1 / eps) ^ 3 := one_le_pow₀ h1e
    have hterm : 1 ≤ (lam : ℝ) / eps ^ 3 := by
      rw [show (lam : ℝ) / eps ^ 3 = (lam : ℝ) * (1 / eps) ^ 3 by ring]
      exact one_le_mul_of_one_le_of_one_le hlamR h1e3
    have hnn : 0 ≤ t ^ 2 / eps ^ 2 := by positivity
    dsimp only [B]; linarith
  have hB_sq : B ^ 2 = phi lam t eps := (phi_eq lam t eps).symm
  have hphi_nn : 0 ≤ phi lam t eps := by rw [← hB_sq]; positivity
  have hB_le_phi : B ≤ phi lam t eps := by rw [← hB_sq]; nlinarith
  have hcc_card : ∀ q : Point2, ((ds.coarseCandSet q rMid).card : ℝ) ≤ 10 ^ 12 * B := by
    intro q
    have hnat : (ds.coarseCandSet q rMid).card ≤
        (ds.ldDS.clusterDS.query ((Square2D.mk q (2 * rMid)).scale 2)).card +
          (ds.ldDS.queryEdges ⟨q, 2 * rMid⟩).card := by
      unfold MapMatchingDS.coarseCandSet
      exact le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    have hR : ((ds.coarseCandSet q rMid).card : ℝ) ≤
        ((ds.ldDS.clusterDS.query ((Square2D.mk q (2 * rMid)).scale 2)).card : ℝ) +
          ((ds.ldDS.queryEdges ⟨q, 2 * rMid⟩).card : ℝ) := by exact_mod_cast hnat
    have h1c := hclus_card ((Square2D.mk q (2 * rMid)).scale 2)
      (by rw [Square2D.scale_halfSide]; change 0 < 2 * (2 * rMid); positivity)
    change ((ds.ldDS.clusterDS.query ((Square2D.mk q (2 * rMid)).scale 2)).card : ℝ) ≤
      82 * (t / ((δ / 16) / 4)) ^ 2 at h1c
    have h2c := hld_ecard ⟨q, 2 * rMid⟩ (by change 0 < 2 * rMid; positivity)
    change ((ds.ldDS.queryEdges ⟨q, 2 * rMid⟩).card : ℝ) ≤
      4320000 * (lam : ℝ) / (δ / 16) ^ 2 at h2c
    rw [mul_div_assoc] at h2c
    have hsq : (1 / δ) ^ 2 ≤ (2 / eps) ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
    have hte2 : (t / ((δ / 16) / 4)) ^ 2 ≤ 16384 * (t ^ 2 / eps ^ 2) := by
      have h1' : (t / ((δ / 16) / 4)) ^ 2 = 4096 * t ^ 2 * (1 / δ) ^ 2 := by ring
      have h2' : 4096 * t ^ 2 * (2 / eps) ^ 2 = 16384 * (t ^ 2 / eps ^ 2) := by ring
      rw [h1']; linarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4096 * t ^ 2 by positivity)]
    have hle2 : (lam : ℝ) / (δ / 16) ^ 2 ≤ 1024 * ((lam : ℝ) / eps ^ 3) := by
      have h1' : (lam : ℝ) / (δ / 16) ^ 2 = 256 * (lam : ℝ) * (1 / δ) ^ 2 := by ring
      have h2' : 256 * (lam : ℝ) * (1 / δ) ^ 2 ≤ 1024 * ((lam : ℝ) / eps ^ 2) := by
        have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 256 * (lam : ℝ) by positivity)
        linarith [show 256 * (lam : ℝ) * (2 / eps) ^ 2 = 1024 * ((lam : ℝ) / eps ^ 2) by ring]
      have h3' : (lam : ℝ) / eps ^ 2 ≤ (lam : ℝ) / eps ^ 3 := by
        rw [show (lam : ℝ) / eps ^ 3 = ((lam : ℝ) / eps ^ 2) * (1 / eps) by ring]
        exact le_mul_of_one_le_right (by positivity) h1e
      linarith
    have hnn1 : 0 ≤ t ^ 2 / eps ^ 2 := by positivity
    have hnn2 : 0 ≤ (lam : ℝ) / eps ^ 3 := by positivity
    dsimp only [B]; linarith
  have hldSt_le : ∀ q : Point2, (ds.ldDS.querySteps ⟨q, 2 * rMid⟩ : ℝ) ≤
      10 ^ 12 * B * Real.sqrt P.complexity := by
    intro q
    have hs := hld_st ⟨q, 2 * rMid⟩ (by change 0 < 2 * rMid; positivity)
    change (ds.ldDS.querySteps ⟨q, 2 * rMid⟩ : ℝ) ≤
      40 * ((Nat.log 2 (16 * P.complexity + 9) + 1 : ℕ) : ℝ) +
        650000 * (t / (δ / 16)) ^ 2 + 30240000 * (lam : ℝ) / (δ / 16) ^ 3 at hs
    rw [mul_div_assoc] at hs
    have hlog := log_le_eight_sqrt P.complexity hcomp_ge1
    have hsq : (1 / δ) ^ 2 ≤ (2 / eps) ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
    have hcu : (1 / δ) ^ 3 ≤ (2 / eps) ^ 3 := pow_le_pow_left₀ (by positivity) hinv 3
    have hte2 : (t / (δ / 16)) ^ 2 ≤ 1024 * (t ^ 2 / eps ^ 2) := by
      have h1' : (t / (δ / 16)) ^ 2 = 256 * t ^ 2 * (1 / δ) ^ 2 := by ring
      have h2' : 256 * t ^ 2 * (2 / eps) ^ 2 = 1024 * (t ^ 2 / eps ^ 2) := by ring
      rw [h1']; linarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 256 * t ^ 2 by positivity)]
    have hle3 : (lam : ℝ) / (δ / 16) ^ 3 ≤ 32768 * ((lam : ℝ) / eps ^ 3) := by
      have h1' : (lam : ℝ) / (δ / 16) ^ 3 = 4096 * (lam : ℝ) * (1 / δ) ^ 3 := by ring
      have h2' : 4096 * (lam : ℝ) * (2 / eps) ^ 3 = 32768 * ((lam : ℝ) / eps ^ 3) := by ring
      rw [h1']; linarith [mul_le_mul_of_nonneg_left hcu (show 0 ≤ 4096 * (lam : ℝ) by positivity)]
    have hnn1 : 0 ≤ t ^ 2 / eps ^ 2 := by positivity
    have hnn2 : 0 ≤ (lam : ℝ) / eps ^ 3 := by positivity
    have hB_mul : B ≤ B * Real.sqrt P.complexity := le_mul_of_one_le_right (by positivity) hsqrt_ge1
    have hlog_mul : Real.sqrt P.complexity ≤ B * Real.sqrt P.complexity :=
      le_mul_of_one_le_left (Real.sqrt_nonneg _) hB_ge1
    dsimp only [B] at hB_mul hlog_mul ⊢; linarith
  have hseg_each : ∀ x y : SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
      (ds.segFeasibleSteps x y : ℝ) ≤
        2.5 * 10 ^ 10 * ((lam : ℝ) / eps) * Real.sqrt P.complexity := by
    intro x y
    rw [MapMatchingDS.segFeasibleSteps_eq]
    push_cast
    have hgrid_each : ∀ u v : V, (ds.gridDS.querySteps u v : ℝ) ≤
        6 * 10 ^ 9 * ((lam : ℝ) / eps) * Real.sqrt P.complexity := by
      intro u v
      have hg := hgrid_st u v
      change (ds.gridDS.querySteps u v : ℝ) ≤
        9 * 10 ^ 7 * (((8 * lam : ℕ) : ℝ) / (δ / 4)) * Real.sqrt P.complexity at hg
      have h1' : (((8 * lam : ℕ) : ℝ) / (δ / 4)) = 32 * (lam : ℝ) * (1 / δ) := by push_cast; ring
      have h2' : 32 * (lam : ℝ) * (1 / δ) ≤ 64 * ((lam : ℝ) / eps) := by
        have := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 32 * (lam : ℝ) by positivity)
        linarith [show 32 * (lam : ℝ) * (2 / eps) = 64 * ((lam : ℝ) / eps) by ring]
      rw [h1'] at hg
      have hmul := mul_le_mul_of_nonneg_right h2' (Real.sqrt_nonneg P.complexity)
      have hnn : 0 ≤ ((lam : ℝ) / eps) * Real.sqrt P.complexity := by positivity
      linarith
    have hsum : (∑ u ∈ endpointsFinset x, ∑ v ∈ endpointsFinset y,
          (ds.gridDS.querySteps u v : ℝ)) ≤
        4 * (6 * 10 ^ 9 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) := by
      calc ∑ u ∈ endpointsFinset x, ∑ v ∈ endpointsFinset y, (ds.gridDS.querySteps u v : ℝ)
          ≤ ∑ _u ∈ endpointsFinset x, ∑ _v ∈ endpointsFinset y,
              (6 * 10 ^ 9 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hgrid_each u v
        _ = ((endpointsFinset x).card : ℝ) * ((endpointsFinset y).card : ℝ) *
              (6 * 10 ^ 9 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ (2 * 2) * (6 * 10 ^ 9 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) := by
            have hx2 : ((endpointsFinset x).card : ℝ) ≤ 2 := by
              exact_mod_cast card_endpointsFinset_le_two x
            have hy2 : ((endpointsFinset y).card : ℝ) ≤ 2 := by
              exact_mod_cast card_endpointsFinset_le_two y
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hx2 hy2 (Nat.cast_nonneg _) (by norm_num)) (by positivity)
        _ = 4 * (6 * 10 ^ 9 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) := by ring
    have h1_le : (1 : ℝ) ≤ ((lam : ℝ) / eps) * Real.sqrt P.complexity :=
      one_le_mul_of_one_le_of_one_le hlam_e hsqrt_ge1
    linarith
  have hsum1 : (∑ j : Fin (Q.numSegs + 1),
        ((ds.ldDS.querySteps ⟨Q.vert j, 2 * rMid⟩ : ℝ) +
          ((ds.coarseCandSet (Q.vert j) rMid).card : ℝ))) ≤
      2 * 10 ^ 12 * (Q.numVerts : ℝ) * B * Real.sqrt P.complexity := by
    calc ∑ j : Fin (Q.numSegs + 1),
            ((ds.ldDS.querySteps ⟨Q.vert j, 2 * rMid⟩ : ℝ) +
              ((ds.coarseCandSet (Q.vert j) rMid).card : ℝ))
        ≤ ∑ _j : Fin (Q.numSegs + 1), (2 * 10 ^ 12 * B * Real.sqrt P.complexity) :=
          Finset.sum_le_sum fun j _ ↦ by
            have h1' := hldSt_le (Q.vert j)
            have h2' := hcc_card (Q.vert j)
            have hB_mul : B ≤ B * Real.sqrt P.complexity :=
              le_mul_of_one_le_right (by positivity) hsqrt_ge1
            linarith
      _ = (Q.numVerts : ℝ) * (2 * 10 ^ 12 * B * Real.sqrt P.complexity) := by
          simp [PolygonalCurve.numVerts_eq]
      _ = 2 * 10 ^ 12 * (Q.numVerts : ℝ) * B * Real.sqrt P.complexity := by ring
  have hsum2 : (∑ j : Fin Q.numSegs,
        ∑ x ∈ ds.coarseCandSet (Q.vert j.castSucc) rMid,
          ∑ y ∈ ds.coarseCandSet (Q.vert j.succ) rMid, (ds.segFeasibleSteps x y : ℝ)) ≤
      2.5 * 10 ^ 34 * phi lam t eps * ((lam : ℝ) / eps) * (Q.numVerts : ℝ) *
        Real.sqrt P.complexity := by
    have hseg_le : (Q.numSegs : ℝ) ≤ (Q.numVerts : ℝ) := by
      rw [PolygonalCurve.numVerts_eq]; exact_mod_cast Nat.le_succ Q.numSegs
    calc ∑ j : Fin Q.numSegs,
            ∑ x ∈ ds.coarseCandSet (Q.vert j.castSucc) rMid,
              ∑ y ∈ ds.coarseCandSet (Q.vert j.succ) rMid, (ds.segFeasibleSteps x y : ℝ)
        ≤ ∑ _j : Fin Q.numSegs,
            (2.5 * 10 ^ 34 * phi lam t eps * ((lam : ℝ) / eps) * Real.sqrt P.complexity) :=
          Finset.sum_le_sum fun j _ ↦ by
            calc ∑ x ∈ ds.coarseCandSet (Q.vert j.castSucc) rMid,
                    ∑ y ∈ ds.coarseCandSet (Q.vert j.succ) rMid, (ds.segFeasibleSteps x y : ℝ)
                ≤ ∑ _x ∈ ds.coarseCandSet (Q.vert j.castSucc) rMid,
                    ∑ _y ∈ ds.coarseCandSet (Q.vert j.succ) rMid,
                      (2.5 * 10 ^ 10 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) :=
                  Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hseg_each x y
              _ = ((ds.coarseCandSet (Q.vert j.castSucc) rMid).card : ℝ) *
                    ((ds.coarseCandSet (Q.vert j.succ) rMid).card : ℝ) *
                    (2.5 * 10 ^ 10 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) := by
                  simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
              _ ≤ ((10 ^ 12 * B) * (10 ^ 12 * B)) *
                    (2.5 * 10 ^ 10 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul (hcc_card _) (hcc_card _) (Nat.cast_nonneg _) (by positivity))
                    (by positivity)
              _ = 2.5 * 10 ^ 34 * phi lam t eps * ((lam : ℝ) / eps) * Real.sqrt P.complexity := by
                  rw [← hB_sq]; ring
      _ = (Q.numSegs : ℝ) *
            (2.5 * 10 ^ 34 * phi lam t eps * ((lam : ℝ) / eps) * Real.sqrt P.complexity) := by simp
      _ ≤ (Q.numVerts : ℝ) *
            (2.5 * 10 ^ 34 * phi lam t eps * ((lam : ℝ) / eps) * Real.sqrt P.complexity) :=
          mul_le_mul_of_nonneg_right hseg_le (by positivity)
      _ = 2.5 * 10 ^ 34 * phi lam t eps * ((lam : ℝ) / eps) * (Q.numVerts : ℝ) *
            Real.sqrt P.complexity := by ring
  have hsum1_scale : 2 * 10 ^ 12 * (Q.numVerts : ℝ) * B * Real.sqrt P.complexity ≤
      2 * 10 ^ 12 * phi lam t eps * ((lam : ℝ) / eps) * (Q.numVerts : ℝ) *
        Real.sqrt P.complexity := by
    have h1' : B ≤ phi lam t eps * ((lam : ℝ) / eps) :=
      le_trans hB_le_phi (le_mul_of_one_le_right (by positivity) hlam_e)
    have h2' := mul_le_mul_of_nonneg_right h1'
      (show 0 ≤ 2 * 10 ^ 12 * (Q.numVerts : ℝ) * Real.sqrt P.complexity by positivity)
    linarith
  unfold MapMatchingDS.coarseDPSteps
  push_cast
  have hnn_rhs : 0 ≤ phi lam t eps * ((lam : ℝ) / eps) * (Q.numVerts : ℝ) *
      Real.sqrt P.complexity := by positivity
  linarith

end Papers.arxiv_2407_19304
