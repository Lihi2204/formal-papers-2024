module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walaa Asakly and Noor Kezil,
   "Counting symmetric and non-symmetric peaks in a set partition", arXiv:2401.01687 (v3),
   https://arxiv.org/abs/2401.01687. Original paper copyright (c) 2024 Walaa Asakly and
   Noor Kezil, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2401_01687.PeakStats

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Bijective Combinatorial Proofs of Corollary 1 and Corollary 2

Formalizes the purely combinatorial proofs in Sections 2.2 (`main.tex`, lines 183–193) and 3.2
(`main.tex`, lines 263–269) of Walaa Asakly and Noor Kezil, *Counting symmetric and non-symmetric
peaks in a set partition* (`arXiv:2401.01687v3`), independently of formal power series:

- **Record peaks (`recordSymPeakFinset`, `recordNonSymPeakFinset`)**: deleting the letter at
  $\ell + 2$ after a record peak $\pi_\ell \pi_{\ell + 1} \pi_{\ell + 2}$ gives a bijection with
  positive-index records of $P_{n - 1, k}$ (yielding $(k - 1) S_{n - 1, k}$ symmetric peaks and
  $\binom{k - 1}{2} S_{n - 1, k}$ non-symmetric peaks).
- **Non-record peaks (`nonRecordSymPeakFinset`, `nonRecordNonSymPeakFinset`)**: decomposing
  $\pi = \pi'' j \alpha \beta$ at the first occurrence of the prefix maximum $j$ over
  $1, \dots, \ell + 1$ gives a bijection with pairs $(\alpha, \pi'' j \beta) \in [j]^i \times
  P_{n - i, k}$ whose suffix of length $3$ in $\alpha$ is a symmetric (resp. non-symmetric) peak.
- **Joint-hypothesis non-vacuity witnesses**: explicit multi-block set partitions simultaneously
  inhabiting record and non-record symmetric and non-symmetric peak classes.
-/

@[expose] public section

namespace Papers.arxiv_2401_01687

open Finset

/-! ### 1. Subword cut/splice operations preserving restricted growth -/

/-- Delete the length-`i` subword `w[p + 1 .. p + i]` from `w : Fin n → Fin k`. -/
def cutAfter {n k : ℕ} (p i : ℕ) (hpi : p + i < n) (w : Fin n → Fin k)
    (s : Fin (n - i)) : Fin k :=
  if s.val ≤ p then w ⟨s.val, by omega⟩ else w ⟨s.val + i, by omega⟩

/-- Splice `α : Fin i → Fin k` immediately after index `p` in `v : Fin (n - i) → Fin k`. -/
def spliceAfter {n i k : ℕ} (p : ℕ) (hpi : p + i < n) (α : Fin i → Fin k)
    (v : Fin (n - i) → Fin k) (t : Fin n) : Fin k :=
  if _ : t.val ≤ p then v ⟨t.val, by omega⟩
  else if _ : t.val ≤ p + i then α ⟨t.val - (p + 1), by omega⟩
  else v ⟨t.val - i, by omega⟩

private lemma cutAfter_spliceAfter {n i k : ℕ} (p : ℕ) (hpi : p + i < n) (α : Fin i → Fin k)
    (v : Fin (n - i) → Fin k) :
    cutAfter p i hpi (spliceAfter p hpi α v) = v := by
  funext s
  dsimp only [cutAfter, spliceAfter]
  by_cases hs : s.val ≤ p
  · simp [hs]
  · have h1 : ¬ s.val + i ≤ p := by omega
    have h2 : ¬ s.val + i ≤ p + i := by omega
    simp only [hs, ↓reduceIte, h1, h2, ↓reduceDIte]
    congr 1
    ext
    dsimp
    omega

private lemma spliceAfter_cutAfter {n i k : ℕ} (p : ℕ) (hpi : p + i < n) (w : Fin n → Fin k) :
    spliceAfter p hpi (fun s : Fin i ↦ w ⟨p + 1 + s.val, by omega⟩) (cutAfter p i hpi w) = w := by
  funext t
  dsimp only [cutAfter, spliceAfter]
  by_cases h1 : t.val ≤ p
  · simp [h1]
  · by_cases h2 : t.val ≤ p + i
    · simp only [h1, h2, ↓reduceDIte]
      congr 1
      ext
      dsimp
      omega
    · have h3 : ¬ t.val - i ≤ p := by omega
      simp only [h1, h2, ↓reduceDIte, h3, ↓reduceIte]
      congr 1
      ext
      dsimp
      omega

private lemma isRestrictedGrowth_cutAfter {n i k : ℕ} {p : ℕ} (hpi : p + i < n)
    {w : Fin n → Fin k} (hw : IsRestrictedGrowth w)
    (hcov : ∀ s : Fin i, ∃ j₀ : Fin n, j₀.val ≤ p ∧ w j₀ = w ⟨p + 1 + s.val, by omega⟩) :
    IsRestrictedGrowth (cutAfter p i hpi w) := by
  have hback : ∀ j : Fin n, ∃ t : Fin (n - i),
      cutAfter p i hpi w t = w j ∧
        (∀ s : Fin (n - i),
          j.val < (if s.val ≤ p then s.val else s.val + i) → t < s) := fun j ↦ by
    by_cases hj1 : j.val ≤ p
    · refine ⟨⟨j.val, by omega⟩, by simp [cutAfter, hj1], fun s hs ↦ ?_⟩
      change j.val < s.val
      split_ifs at hs <;> omega
    · by_cases hj2 : j.val ≤ p + i
      · obtain ⟨j₀, hj₀_le, hj₀_eq⟩ := hcov ⟨j.val - (p + 1), by omega⟩
        have hidx : (⟨p + 1 + (j.val - (p + 1)), by omega⟩ : Fin n) = j :=
          Fin.ext (by dsimp; omega)
        refine ⟨⟨j₀.val, by omega⟩, ?_, fun s hs ↦ ?_⟩
        · rw [hidx] at hj₀_eq
          simpa [cutAfter, hj₀_le] using hj₀_eq
        · change j₀.val < s.val
          split_ifs at hs <;> omega
      · refine ⟨⟨j.val - i, by omega⟩, ?_, fun s hs ↦ ?_⟩
        · have hgt : ¬ j.val - i ≤ p := by omega
          simp only [cutAfter, hgt, ↓reduceIte]
          congr 1
          ext
          dsimp
          omega
        · change j.val - i < s.val
          split_ifs at hs <;> omega
  refine ⟨fun c ↦ ?_, fun s c hc ↦ ?_⟩
  · obtain ⟨j, hj⟩ := hw.1 c
    obtain ⟨t, ht, -⟩ := hback j
    exact ⟨t, ht.trans hj⟩
  · let pos : Fin n := ⟨if s.val ≤ p then s.val else s.val + i, by split_ifs <;> omega⟩
    have hval : cutAfter p i hpi w s = w pos := by
      dsimp only [cutAfter, pos]
      split_ifs <;> rfl
    obtain ⟨j, hj_lt, hj_eq⟩ := hw.2 pos c (hval ▸ hc)
    obtain ⟨t, ht_eq, ht_lt⟩ := hback j
    exact ⟨t, ht_lt s hj_lt, ht_eq.trans hj_eq⟩

private lemma isRestrictedGrowth_spliceAfter {n i k : ℕ} {p : ℕ} (hpi : p + i < n)
    {α : Fin i → Fin k} {v : Fin (n - i) → Fin k} (hv : IsRestrictedGrowth v)
    (hcov : ∀ s : Fin i, ∃ j₀ : Fin (n - i), j₀.val ≤ p ∧ v j₀ = α s) :
    IsRestrictedGrowth (spliceAfter p hpi α v) := by
  refine ⟨fun c ↦ ?_, fun t c hc ↦ ?_⟩
  · obtain ⟨j, hj⟩ := hv.1 c
    by_cases hjp : j.val ≤ p
    · exact ⟨⟨j.val, by omega⟩, by simpa [spliceAfter, hjp] using hj⟩
    · refine ⟨⟨j.val + i, by omega⟩, ?_⟩
      have h1 : ¬ j.val + i ≤ p := by omega
      have h2 : ¬ j.val + i ≤ p + i := by omega
      simp only [spliceAfter, h1, h2, ↓reduceDIte]
      convert hj using 2
      ext
      dsimp
      omega
  · by_cases ht1 : t.val ≤ p
    · simp only [spliceAfter, ht1, ↓reduceDIte] at hc
      obtain ⟨j, hj_lt, hj_eq⟩ := hv.2 ⟨t.val, by omega⟩ c hc
      have hjp : j.val ≤ p := by change j.val < t.val at hj_lt; omega
      exact ⟨⟨j.val, by omega⟩, hj_lt, by simpa [spliceAfter, hjp] using hj_eq⟩
    · by_cases ht2 : t.val ≤ p + i
      · simp only [spliceAfter, ht1, ht2, ↓reduceDIte] at hc
        obtain ⟨j₀, hj₀_le, hj₀_eq⟩ := hcov ⟨t.val - (p + 1), by omega⟩
        obtain ⟨j, hj_lt, hj_eq⟩ := hv.2 j₀ c (hj₀_eq.symm ▸ hc)
        have hjp : j.val ≤ p := by change j.val < j₀.val at hj_lt; omega
        exact ⟨⟨j.val, by omega⟩, by change j.val < t.val; omega,
          by simpa [spliceAfter, hjp] using hj_eq⟩
      · simp only [spliceAfter, ht1, ht2, ↓reduceDIte] at hc
        obtain ⟨j, hj_lt, hj_eq⟩ := hv.2 ⟨t.val - i, by omega⟩ c hc
        change j.val < t.val - i at hj_lt
        by_cases hjp : j.val ≤ p
        · exact ⟨⟨j.val, by omega⟩, by change j.val < t.val; omega,
            by simpa [spliceAfter, hjp] using hj_eq⟩
        · refine ⟨⟨j.val + i, by omega⟩, by change j.val + i < t.val; omega, ?_⟩
          have h1 : ¬ j.val + i ≤ p := by omega
          have h2 : ¬ j.val + i ≤ p + i := by omega
          simp only [spliceAfter, h1, h2, ↓reduceDIte]
          convert hj_eq using 2
          ext
          dsimp
          omega

/-! ### 2. Record and non-record peak sets on RGFs -/

/-- Record symmetric peaks $(w, \ell)$ with $w \in \mathrm{rgfFinset}\, n\, k$. -/
def recordSymPeakFinset (n k : ℕ) : Finset ((Fin n → Fin k) × Fin (n - 2)) :=
  ((rgfFinset n k) ×ˢ univ).filter fun wl ↦
    wordIsSymPeakAt wl.1 wl.2.val ∧ wordIsRecordAt wl.1 ⟨wl.2.val + 1, by omega⟩

/-- Non-record symmetric peaks $(w, \ell)$ with $w \in \mathrm{rgfFinset}\, n\, k$. -/
def nonRecordSymPeakFinset (n k : ℕ) : Finset ((Fin n → Fin k) × Fin (n - 2)) :=
  ((rgfFinset n k) ×ˢ univ).filter fun wl ↦
    wordIsSymPeakAt wl.1 wl.2.val ∧ ¬ wordIsRecordAt wl.1 ⟨wl.2.val + 1, by omega⟩

/-- Record non-symmetric peaks $(w, \ell)$ with $w \in \mathrm{rgfFinset}\, n\, k$. -/
def recordNonSymPeakFinset (n k : ℕ) : Finset ((Fin n → Fin k) × Fin (n - 2)) :=
  ((rgfFinset n k) ×ˢ univ).filter fun wl ↦
    wordIsNonSymPeakAt wl.1 wl.2.val ∧ wordIsRecordAt wl.1 ⟨wl.2.val + 1, by omega⟩

/-- Non-record non-symmetric peaks $(w, \ell)$ with $w \in \mathrm{rgfFinset}\, n\, k$. -/
def nonRecordNonSymPeakFinset (n k : ℕ) : Finset ((Fin n → Fin k) × Fin (n - 2)) :=
  ((rgfFinset n k) ×ˢ univ).filter fun wl ↦
    wordIsNonSymPeakAt wl.1 wl.2.val ∧ ¬ wordIsRecordAt wl.1 ⟨wl.2.val + 1, by omega⟩

/-- Partitioning total symmetric peaks in `rgfFinset n k` into record and non-record peaks. -/
theorem sum_wordSymPeakCount_rgfFinset_eq_record_add_nonRecord (n k : ℕ) :
    (∑ w ∈ rgfFinset n k, wordSymPeakCount w) =
      #(recordSymPeakFinset n k) + #(nonRecordSymPeakFinset n k) := by
  have hdisj : Disjoint (recordSymPeakFinset n k) (nonRecordSymPeakFinset n k) :=
    disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1.2
  rw [← card_union_of_disjoint hdisj]
  have hunion : recordSymPeakFinset n k ∪ nonRecordSymPeakFinset n k =
      ((rgfFinset n k) ×ˢ univ).filter fun wl : (Fin n → Fin k) × Fin (n - 2) ↦
        wordIsSymPeakAt wl.1 wl.2.val := by
    ext wl
    simp only [recordSymPeakFinset, nonRecordSymPeakFinset, mem_union, mem_filter]
    tauto
  rw [hunion, card_filter, sum_product]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [← card_filter, wordSymPeakCount_eq_card_fin]
  refine congrArg Finset.card (Finset.ext fun l ↦ ?_)
  rw [mem_filter, mem_filter, wordIsSymPeakAt_def]
  dsimp only
  exact ⟨fun ⟨hu, hp⟩ ↦ ⟨hu, by omega, hp⟩, fun ⟨hu, _, hp⟩ ↦ ⟨hu, hp⟩⟩

/-- Partitioning total non-symmetric peaks in `rgfFinset n k` into record and non-record peaks. -/
theorem sum_wordNonSymPeakCount_rgfFinset_eq_record_add_nonRecord (n k : ℕ) :
    (∑ w ∈ rgfFinset n k, wordNonSymPeakCount w) =
      #(recordNonSymPeakFinset n k) + #(nonRecordNonSymPeakFinset n k) := by
  have hdisj : Disjoint (recordNonSymPeakFinset n k) (nonRecordNonSymPeakFinset n k) :=
    disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1.2
  rw [← card_union_of_disjoint hdisj]
  have hunion : recordNonSymPeakFinset n k ∪ nonRecordNonSymPeakFinset n k =
      ((rgfFinset n k) ×ˢ univ).filter fun wl : (Fin n → Fin k) × Fin (n - 2) ↦
        wordIsNonSymPeakAt wl.1 wl.2.val := by
    refine Finset.ext fun wl ↦ ?_
    simp only [recordNonSymPeakFinset, nonRecordNonSymPeakFinset, mem_union, mem_filter]
    tauto
  rw [hunion, card_filter, sum_product]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [← card_filter, wordNonSymPeakCount_eq_card_fin]
  refine congrArg Finset.card (Finset.ext fun l ↦ ?_)
  rw [mem_filter, mem_filter, wordIsNonSymPeakAt_def]
  dsimp only
  exact ⟨fun ⟨hu, hp⟩ ↦ ⟨hu, by omega, hp⟩, fun ⟨hu, _, hp⟩ ↦ ⟨hu, hp⟩⟩

/-! ### 3. Bijective enumeration of record symmetric and non-symmetric peaks -/

/-- Bijective count of record symmetric peaks in $P_{n, k}$ (`main.tex`, Section 2.2, line 190):
`#(recordSymPeakFinset n k) = (k - 1) * (n - 1).stirlingSecond k`. -/
theorem card_recordSymPeakFinset (n k : ℕ) :
    #(recordSymPeakFinset n k) = (k - 1) * (n - 1).stirlingSecond k := by
  rcases lt_or_ge n 3 with hn3 | hn3
  · have hemp : recordSymPeakFinset n k = ∅ := by
      ext ⟨_, l⟩
      exact Fin.elim0 (l.cast (by omega : n - 2 = 0))
    rw [hemp, card_empty]
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · rcases k with _ | k'
      · simp
      · simp
    · rcases k with _ | k'
      · simp
      · simp
    · rcases k with _ | _ | k'
      · simp
      · simp
      · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : 1 < k' + 2), mul_zero]
  · let Target : Finset ((Fin (n - 1) → Fin k) × Fin (n - 1)) :=
      ((rgfFinset (n - 1) k) ×ˢ univ).filter fun ur ↦
        0 < ur.2.val ∧ wordIsRecordAt ur.1 ur.2
    have hbij : #(recordSymPeakFinset n k) = #Target := by
      refine card_bij
        (fun wl _ ↦ (cutAfter (wl.2.val + 1) 1 (by omega) wl.1, ⟨wl.2.val + 1, by omega⟩))
        ?_ ?_ ?_
      · rintro ⟨w, l⟩ hwl
        simp only [recordSymPeakFinset, mem_filter, mem_product, mem_rgfFinset, mem_univ,
          and_true] at hwl
        obtain ⟨hw, ⟨_, _, hlt2, _⟩, hrec⟩ := hwl
        have hu_rgf : IsRestrictedGrowth (cutAfter (l.val + 1) 1 (by omega) w) := by
          refine isRestrictedGrowth_cutAfter (by omega) hw fun s ↦ ?_
          have hs0 : s.val = 0 := by omega
          simp only [hs0, add_zero]
          obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := hw.2 ⟨l.val + 1, by omega⟩ (w ⟨l.val + 2, by omega⟩) hlt2
          exact ⟨j₀, by change j₀.val < l.val + 1 at hj₀_lt; omega, hj₀_eq⟩
        simp only [Target, mem_filter, mem_product, mem_rgfFinset, mem_univ, and_true]
        refine ⟨hu_rgf, Nat.succ_pos l.val, fun j hj ↦ ?_⟩
        change j.val < l.val + 1 at hj
        simp only [cutAfter, show j.val ≤ l.val + 1 by omega, le_rfl, ↓reduceIte]
        exact hrec ⟨j.val, by omega⟩ hj
      · rintro ⟨w₁, l₁⟩ h₁ ⟨w₂, l₂⟩ h₂ heq
        simp only [Prod.ext_iff, Fin.ext_iff] at heq
        obtain ⟨hu_eq, hl_val⟩ := heq
        have hl_eq : l₁ = l₂ := Fin.ext (Nat.succ.inj hl_val)
        subst hl_eq
        simp only [recordSymPeakFinset, mem_filter, mem_product, mem_univ, and_true] at h₁ h₂
        obtain ⟨_, ⟨_, _, _, heq₁⟩, _⟩ := h₁
        obtain ⟨_, ⟨_, _, _, heq₂⟩, _⟩ := h₂
        refine congrArg (·, l₁) ?_
        have hcut1 := spliceAfter_cutAfter (l₁.val + 1) (i := 1) (by omega) w₁
        have hcut2 := spliceAfter_cutAfter (l₁.val + 1) (i := 1) (by omega) w₂
        rw [← hcut1, ← hcut2, hu_eq]
        refine congrArg (fun f ↦ spliceAfter (l₁.val + 1) _ f _) (funext fun s ↦ ?_)
        have hs0 : s.val = 0 := by omega
        simp only [hs0, add_zero, ← heq₁, ← heq₂]
        have h0 := congrFun hu_eq ⟨l₁.val, by omega⟩
        simpa [cutAfter, show l₁.val ≤ l₁.val + 1 by omega] using h0
      · rintro ⟨u, r⟩ hur
        simp only [Target, mem_filter, mem_product, mem_rgfFinset, mem_univ, and_true] at hur
        obtain ⟨hu, hr_pos, hrec⟩ := hur
        let l : Fin (n - 2) := ⟨r.val - 1, by omega⟩
        have hrl : l.val + 1 = r.val := by dsimp [l]; omega
        let a : Fin k := u ⟨l.val, by omega⟩
        have ha_lt : a < u r := hrec ⟨l.val, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        let w := spliceAfter (l.val + 1) (i := 1) (by omega) (fun _ ↦ a) u
        have hw_rgf : IsRestrictedGrowth w :=
          isRestrictedGrowth_spliceAfter (by omega) hu fun _ ↦ by
            obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := hu.2 r a ha_lt
            exact ⟨j₀, by change j₀.val < r.val at hj₀_lt; omega, hj₀_eq⟩
        refine ⟨(w, l), ?_, ?_⟩
        · simp only [recordSymPeakFinset, mem_filter, mem_product, mem_rgfFinset, mem_univ,
            and_true]
          have hw0 : w ⟨l.val, by omega⟩ = a := by
            simp [w, spliceAfter, show l.val ≤ l.val + 1 by omega, a]
          have hw1 : w ⟨l.val + 1, by omega⟩ = u r := by
            simp only [w, spliceAfter, le_rfl, ↓reduceDIte]
            congr 1
            exact Fin.ext hrl
          have hw2 : w ⟨l.val + 2, by omega⟩ = a := by
            have h1 : ¬ l.val + 2 ≤ l.val + 1 := by omega
            simp [w, spliceAfter, h1]
          refine ⟨hw_rgf, ⟨by omega, ?_, ?_, ?_⟩, fun j hj ↦ ?_⟩
          · rw [hw0, hw1]
            exact ha_lt
          · rw [hw2, hw1]
            exact ha_lt
          · rw [hw0, hw2]
          · change j.val < l.val + 1 at hj
            have hle : j.val ≤ l.val + 1 := by omega
            simp only [w, spliceAfter, hle, ↓reduceDIte, hw1]
            exact hrec ⟨j.val, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        · refine Prod.ext (cutAfter_spliceAfter (l.val + 1) (by omega) (fun _ ↦ a) u) ?_
          exact Fin.ext hrl
    rw [hbij, card_filter, sum_product]
    have hinner : ∀ u ∈ rgfFinset (n - 1) k,
        (∑ r : Fin (n - 1), if 0 < r.val ∧ wordIsRecordAt u r then 1 else 0) = k - 1 :=
      fun u hu ↦ by
        rw [← card_filter]
        exact card_filter_pos_wordIsRecordAt (mem_rgfFinset.mp hu)
    rw [sum_congr rfl hinner, sum_const, card_rgfFinset, smul_eq_mul, mul_comm]

private lemma sum_fin_val (m : ℕ) : (∑ b : Fin m, b.val) = m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Bijective count of record non-symmetric peaks in $P_{n, k}$ (`main.tex`, Section 3.2, line 266):
`#(recordNonSymPeakFinset n k) = (k - 1).choose 2 * (n - 1).stirlingSecond k`. -/
theorem card_recordNonSymPeakFinset (n k : ℕ) :
    #(recordNonSymPeakFinset n k) = (k - 1).choose 2 * (n - 1).stirlingSecond k := by
  rcases lt_or_ge n 3 with hn3 | hn3
  · have hemp : recordNonSymPeakFinset n k = ∅ := by
      ext ⟨_, l⟩
      exact Fin.elim0 (l.cast (by omega : n - 2 = 0))
    rw [hemp, card_empty]
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · rcases k with _ | k'
      · simp
      · simp
    · rcases k with _ | k'
      · simp
      · simp
    · rcases k with _ | _ | _ | k'
      · simp
      · simp
      · simp
      · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : 1 < k' + 3), mul_zero]
  · let Target : Finset (((Fin (n - 1) → Fin k) × Fin (n - 1)) × Fin k) :=
      (((rgfFinset (n - 1) k) ×ˢ univ) ×ˢ univ).filter fun ura ↦
        0 < ura.1.2.val ∧
          wordIsRecordAt ura.1.1 ura.1.2 ∧ ura.2 < ura.1.1 ura.1.2 ∧
            ura.2 ≠ ura.1.1 ⟨ura.1.2.val - 1, by have := ura.1.2.isLt; omega⟩
    have hbij : #(recordNonSymPeakFinset n k) = #Target := by
      refine card_bij
        (fun wl _ ↦
          ((cutAfter (wl.2.val + 1) 1 (by omega) wl.1, ⟨wl.2.val + 1, by omega⟩),
            wl.1 ⟨wl.2.val + 2, by omega⟩))
        ?_ ?_ ?_
      · rintro ⟨w, l⟩ hwl
        simp only [recordNonSymPeakFinset, mem_filter, mem_product, mem_rgfFinset, mem_univ,
          and_true] at hwl
        obtain ⟨hw, ⟨_, _, hlt2, hne⟩, hrec⟩ := hwl
        have hu_rgf : IsRestrictedGrowth (cutAfter (l.val + 1) 1 (by omega) w) := by
          refine isRestrictedGrowth_cutAfter (by omega) hw fun s ↦ ?_
          have hs0 : s.val = 0 := by omega
          simp only [hs0, add_zero]
          obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := hw.2 ⟨l.val + 1, by omega⟩ (w ⟨l.val + 2, by omega⟩) hlt2
          exact ⟨j₀, by change j₀.val < l.val + 1 at hj₀_lt; omega, hj₀_eq⟩
        simp only [Target, mem_filter, mem_product, mem_rgfFinset, mem_univ, and_true]
        refine ⟨hu_rgf, Nat.succ_pos l.val, fun j hj ↦ ?_, ?_, ?_⟩
        · change j.val < l.val + 1 at hj
          simp only [cutAfter, show j.val ≤ l.val + 1 by omega, le_rfl, ↓reduceIte]
          exact hrec ⟨j.val, by omega⟩ hj
        · simpa [cutAfter] using hlt2
        · simpa [cutAfter, show l.val ≤ l.val + 1 by omega] using hne.symm
      · rintro ⟨w₁, l₁⟩ h₁ ⟨w₂, l₂⟩ h₂ heq
        simp only [Prod.ext_iff, Fin.ext_iff] at heq
        obtain ⟨⟨hu_eq, hl_val⟩, ha_val⟩ := heq
        have hl_eq : l₁ = l₂ := Fin.ext (Nat.succ.inj hl_val)
        subst hl_eq
        refine congrArg (·, l₁) ?_
        have hcut1 := spliceAfter_cutAfter (l₁.val + 1) (i := 1) (by omega) w₁
        have hcut2 := spliceAfter_cutAfter (l₁.val + 1) (i := 1) (by omega) w₂
        rw [← hcut1, ← hcut2, hu_eq]
        refine congrArg (fun f ↦ spliceAfter (l₁.val + 1) _ f _) (funext fun s ↦ ?_)
        have hs0 : s.val = 0 := by omega
        apply Fin.ext
        simpa [hs0] using ha_val
      · rintro ⟨⟨u, r⟩, a⟩ hura
        simp only [Target, mem_filter, mem_product, mem_rgfFinset, mem_univ, and_true] at hura
        obtain ⟨hu, hr_pos, hrec, ha_lt, ha_ne⟩ := hura
        let l : Fin (n - 2) := ⟨r.val - 1, by omega⟩
        have hrl : l.val + 1 = r.val := by dsimp [l]; omega
        let w := spliceAfter (l.val + 1) (i := 1) (by omega) (fun _ ↦ a) u
        have hw_rgf : IsRestrictedGrowth w :=
          isRestrictedGrowth_spliceAfter (by omega) hu fun _ ↦ by
            obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := hu.2 r a ha_lt
            exact ⟨j₀, by change j₀.val < r.val at hj₀_lt; omega, hj₀_eq⟩
        refine ⟨(w, l), ?_, ?_⟩
        · simp only [recordNonSymPeakFinset, mem_filter, mem_product, mem_rgfFinset, mem_univ,
            and_true]
          have hw0 : w ⟨l.val, by omega⟩ = u ⟨r.val - 1, by omega⟩ := by
            simp [w, spliceAfter, show l.val ≤ l.val + 1 by omega, l]
          have hw1 : w ⟨l.val + 1, by omega⟩ = u r := by
            simp only [w, spliceAfter, le_rfl, ↓reduceDIte]
            congr 1
            exact Fin.ext hrl
          have hw2 : w ⟨l.val + 2, by omega⟩ = a := by
            have h1 : ¬ l.val + 2 ≤ l.val + 1 := by omega
            simp [w, spliceAfter, h1]
          refine ⟨hw_rgf, ⟨by omega, ?_, ?_, ?_⟩, fun j hj ↦ ?_⟩
          · rw [hw0, hw1]
            exact hrec ⟨r.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
          · rw [hw2, hw1]
            exact ha_lt
          · rw [hw0, hw2]
            exact ha_ne.symm
          · change j.val < l.val + 1 at hj
            have hle : j.val ≤ l.val + 1 := by omega
            simp only [w, spliceAfter, hle, ↓reduceDIte, hw1]
            exact hrec ⟨j.val, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        · refine Prod.ext (Prod.ext
            (cutAfter_spliceAfter (l.val + 1) (by omega) (fun _ ↦ a) u) (Fin.ext hrl)) ?_
          have h1 : ¬ l.val + 2 ≤ l.val + 1 := by omega
          simp [w, spliceAfter, h1]
    rw [hbij]
    rcases k with _ | m'
    · have hemp : rgfFinset (n - 1) 0 = ∅ := by
        ext u
        simp only [mem_rgfFinset, notMem_empty, iff_false]
        intro _
        exact Fin.elim0 (u ⟨0, by omega⟩)
      simp [Target, hemp]
    · rw [card_filter, sum_product]
      simp_rw [sum_product]
      have hper_u : ∀ u ∈ rgfFinset (n - 1) (m' + 1),
          (∑ r : Fin (n - 1), ∑ a : Fin (m' + 1),
            if 0 < r.val ∧ wordIsRecordAt u r ∧ a < u r ∧
                a ≠ u ⟨r.val - 1, by omega⟩ then 1 else 0) = m'.choose 2 := fun u hu ↦ by
        have hu_rgf := mem_rgfFinset.mp hu
        have hpos_img : univ.filter (fun r : Fin (n - 1) ↦ 0 < r.val ∧ wordIsRecordAt u r) =
            univ.image (fun b : Fin m' ↦ firstOcc hu_rgf b.succ) := by
          ext r
          simp only [mem_filter, mem_univ, true_and, mem_image]
          refine ⟨fun ⟨hr_pos, hrec⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
          · have hfo := (wordIsRecordAt_iff_eq_firstOcc hu_rgf r).mp hrec
            rcases eq_or_ne (u r) ⟨0, Nat.succ_pos m'⟩ with hu0 | hne0
            · have h0 : firstOcc hu_rgf ⟨0, Nat.succ_pos m'⟩ = ⟨0, by omega⟩ :=
                le_antisymm (firstOcc_le_of_eq hu_rgf
                  (hu_rgf.apply_zero (by omega) (Nat.succ_pos m')))
                  (Fin.mk_le_mk.mpr (Nat.zero_le _))
              rw [hu0, h0] at hfo
              have hr0 : r.val = 0 := (congrArg Fin.val hfo).symm
              omega
            · have hpos : 0 < (u r).val := Nat.pos_of_ne_zero fun hz ↦ hne0 (Fin.ext hz)
              have hur_lt := (u r).isLt
              refine ⟨⟨(u r).val - 1, by omega⟩, ?_⟩
              have hs : (⟨(u r).val - 1, by omega⟩ : Fin m').succ = u r :=
                Fin.ext (by dsimp; omega)
              rw [hs]
              exact hfo
          · subst hb
            have hle := le_val_firstOcc hu_rgf b.succ
            simp only [Fin.val_succ] at hle
            exact ⟨by omega,
              (wordIsRecordAt_iff_eq_firstOcc hu_rgf _).mpr (by rw [apply_firstOcc hu_rgf])⟩
        have hsplit_r : ∀ r : Fin (n - 1),
            (∑ a : Fin (m' + 1),
              if 0 < r.val ∧ wordIsRecordAt u r ∧ a < u r ∧
                  a ≠ u ⟨r.val - 1, by omega⟩ then 1 else 0) =
              if 0 < r.val ∧ wordIsRecordAt u r then (u r).val - 1 else 0 := fun r ↦ by
          by_cases hr : 0 < r.val ∧ wordIsRecordAt u r
          · simp only [hr.1, hr.2, true_and, ↓reduceIte, ← card_filter]
            have hprev_lt : u ⟨r.val - 1, by omega⟩ < u r :=
              hr.2 ⟨r.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
            have hset_a : univ.filter (fun a : Fin (m' + 1) ↦
                  a < u r ∧ a ≠ u ⟨r.val - 1, by omega⟩) =
                (univ.filter (fun a : Fin (m' + 1) ↦ a < u r)).erase
                  (u ⟨r.val - 1, by omega⟩) := by
              ext a
              simp [and_comm]
            have hcard_lt : #(univ.filter (fun a : Fin (m' + 1) ↦ a < u r)) = (u r).val := by
              rw [show univ.filter (fun a : Fin (m' + 1) ↦ a < u r) = Iio (u r) by
                ext a; simp, Fin.card_Iio]
            have hmem_lt : u ⟨r.val - 1, by omega⟩ ∈
                univ.filter (fun a : Fin (m' + 1) ↦ a < u r) :=
              mem_filter.mpr ⟨mem_univ _, hprev_lt⟩
            rw [hset_a, card_erase_of_mem hmem_lt, hcard_lt]
          · have hzero : ∀ a : Fin (m' + 1),
                (if 0 < r.val ∧ wordIsRecordAt u r ∧ a < u r ∧
                  a ≠ u ⟨r.val - 1, by omega⟩ then 1 else 0) = 0 := fun a ↦ by
              split_ifs with h
              · exact absurd ⟨h.1, h.2.1⟩ hr
              · rfl
            simp [hr, hzero]
        simp_rw [hsplit_r]
        have hsum_flt : (∑ r : Fin (n - 1),
              if 0 < r.val ∧ wordIsRecordAt u r then (u r).val - 1 else 0) =
            ∑ r ∈ univ.filter (fun r : Fin (n - 1) ↦ 0 < r.val ∧ wordIsRecordAt u r),
              ((u r).val - 1) := by
          rw [sum_filter]
        have hinj : Function.Injective (fun b : Fin m' ↦ firstOcc hu_rgf b.succ) :=
          fun _ _ h ↦ Fin.succ_inj.mp ((strictMono_firstOcc hu_rgf).injective h)
        rw [hsum_flt, hpos_img, sum_image (fun _ _ _ _ h ↦ hinj h)]
        simp_rw [apply_firstOcc hu_rgf, Fin.val_succ, Nat.add_sub_cancel]
        exact sum_fin_val m'
      rw [sum_congr rfl hper_u, sum_const, card_rgfFinset, smul_eq_mul, mul_comm]
      rfl

/-! ### 4. Bijective enumeration of non-record peaks ($\pi = \pi'' j \alpha \beta$) -/

private lemma card_nonRecord_flanked_peaks (n k jmin : ℕ) (hjmin_pos : 1 ≤ jmin)
    (P : ∀ j, Fin j → Fin j → Fin j → Prop) [∀ j a b c, Decidable (P j a b c)]
    (hP_cast : ∀ {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) (a b c : Fin j₁),
      P j₂ ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩ ↔ P j₁ a b c)
    (hP_peak : ∀ {j : ℕ} {a b c : Fin j}, P j a b c → a < b ∧ c < b)
    (hjmin : ∀ {j : ℕ} {a b c : Fin j}, P j a b c → jmin ≤ j) :
    #(((rgfFinset n k) ×ˢ univ).filter fun wl : (Fin n → Fin k) × Fin (n - 2) ↦
        P k (wl.1 ⟨wl.2.val, by omega⟩) (wl.1 ⟨wl.2.val + 1, by omega⟩)
          (wl.1 ⟨wl.2.val + 2, by omega⟩) ∧
          ¬ wordIsRecordAt wl.1 ⟨wl.2.val + 1, by omega⟩) =
      ∑ j ∈ Icc jmin k, ∑ i ∈ Icc 3 (n - k),
        #(univ.filter fun t : Fin j × Fin j × Fin j ↦ P j t.1 t.2.1 t.2.2) *
          j ^ (i - 3) * (n - i).stirlingSecond k := by
  let S := ((rgfFinset n k) ×ˢ univ).filter fun wl : (Fin n → Fin k) × Fin (n - 2) ↦
    P k (wl.1 ⟨wl.2.val, by omega⟩) (wl.1 ⟨wl.2.val + 1, by omega⟩)
      (wl.1 ⟨wl.2.val + 2, by omega⟩) ∧
      ¬ wordIsRecordAt wl.1 ⟨wl.2.val + 1, by omega⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hempS : S = ∅ := by
      ext ⟨_, l⟩
      exact Fin.elim0 l
    simp [S, hempS]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hempS : S = ∅ := by
      ext ⟨w, _⟩
      exact Fin.elim0 (w ⟨0, hn_pos⟩)
    have hempJ : Icc jmin 0 = ∅ := by
      ext j
      simp only [mem_Icc, notMem_empty, iff_false]
      omega
    simp [S, hempS, hempJ]
  let prefMax (w : Fin n → Fin k) (l : Fin (n - 2)) : Fin k :=
    (Iic (⟨l.val + 1, by omega⟩ : Fin n)).sup' nonempty_Iic w
  let jiOf (wl : (Fin n → Fin k) × Fin (n - 2)) : ℕ × ℕ :=
    if hw : IsRestrictedGrowth wl.1 then
      ((prefMax wl.1 wl.2).val + 1, wl.2.val + 2 - (firstOcc hw (prefMax wl.1 wl.2)).val)
    else (0, 0)
  have hwl_props : ∀ {w : Fin n → Fin k} {l : Fin (n - 2)} (hw : IsRestrictedGrowth w)
      (hPk : P k (w ⟨l.val, by omega⟩) (w ⟨l.val + 1, by omega⟩) (w ⟨l.val + 2, by omega⟩))
      (hnrec : ¬ wordIsRecordAt w ⟨l.val + 1, by omega⟩),
      let M := prefMax w l
      let p := firstOcc hw M
      p.val + 1 ≤ l.val ∧
        (∀ s : Fin (l.val + 2 - p.val), (w ⟨p.val + 1 + s.val, by omega⟩).val < M.val + 1) := by
    intro w l hw hPk hnrec M p
    have hle1 : w ⟨l.val + 1, by omega⟩ ≤ M :=
      le_sup' w (mem_Iic.mpr (le_rfl : (⟨l.val + 1, by omega⟩ : Fin n) ≤ ⟨l.val + 1, by omega⟩))
    obtain ⟨hlt1, hlt2⟩ := hP_peak hPk
    obtain ⟨t₀, ht₀, hsup⟩ := exists_mem_eq_sup' nonempty_Iic w
      (s := Iic (⟨l.val + 1, by omega⟩ : Fin n))
    have hp_le_l1 : p.val ≤ l.val + 1 :=
      le_trans (firstOcc_le_of_eq hw hsup.symm) (Fin.le_iff_val_le_val.mp (mem_Iic.mp ht₀))
    have hp_ne_l1 : p.val ≠ l.val + 1 := fun heq ↦ hnrec fun j hj ↦ by
      have hjp : j < p := lt_of_lt_of_eq hj (Fin.ext heq.symm)
      have hltM : w j < M := lt_of_lt_firstOcc hw hjp
      have hMl1 : w ⟨l.val + 1, by omega⟩ = M := by
        rw [← apply_firstOcc hw M]
        congr 1
        exact Fin.ext heq.symm
      exact hMl1 ▸ hltM
    have hp_ne_l : p.val ≠ l.val := fun heq ↦ by
      have hwlM : w ⟨l.val, by omega⟩ = M := by
        rw [← apply_firstOcc hw M]
        congr 1
        exact Fin.ext heq.symm
      exact not_lt_of_ge (hwlM ▸ hle1) hlt1
    have hp_lt_l : p.val + 1 ≤ l.val := by omega
    refine ⟨hp_lt_l, fun s ↦ Nat.lt_succ_of_le ?_⟩
    change (w ⟨p.val + 1 + s.val, by omega⟩).val ≤ M.val
    by_cases hs_end : p.val + 1 + s.val ≤ l.val + 1
    · exact le_sup' w (mem_Iic.mpr (Fin.le_iff_val_le_val.mpr hs_end))
    · have heq2 : (⟨p.val + 1 + s.val, by omega⟩ : Fin n) = ⟨l.val + 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq2]
      exact hlt2.le.trans hle1
  have hmaps : ∀ wl ∈ S, jiOf wl ∈ Icc jmin k ×ˢ Icc 3 (n - k) := fun ⟨w, l⟩ hwl ↦ by
    simp only [S, mem_filter, mem_product, mem_rgfFinset, mem_univ, and_true] at hwl
    obtain ⟨hw, hPk, hnrec⟩ := hwl
    obtain ⟨hp_lt_l, hs_lt⟩ := hwl_props hw hPk hnrec
    set M := prefMax w l with hM_def
    set p := firstOcc hw M with hp_def
    set i := l.val + 2 - p.val with hi_def
    have hpi : p.val + i < n := by
      have := l.isLt
      omega
    have hcov : ∀ s : Fin i, ∃ j₀ : Fin n, j₀.val ≤ p.val ∧
        w j₀ = w ⟨p.val + 1 + s.val, by omega⟩ := fun s ↦ by
      have hs_le : w ⟨p.val + 1 + s.val, by omega⟩ ≤ M := Nat.le_of_lt_succ (hs_lt s)
      exact ⟨firstOcc hw (w ⟨p.val + 1 + s.val, by omega⟩),
        (firstOcc hw).monotone hs_le, apply_firstOcc hw _⟩
    have hv_rgf : IsRestrictedGrowth (cutAfter p.val i hpi w) :=
      isRestrictedGrowth_cutAfter hpi hw hcov
    have hk_le : k ≤ n - i := by
      have hlast := le_val_firstOcc hv_rgf ⟨k - 1, by omega⟩
      dsimp only at hlast
      have hlt := (firstOcc hv_rgf ⟨k - 1, by omega⟩).isLt
      omega
    have hi3 : 3 ≤ i := by omega
    have hi_nk : i ≤ n - k := by
      have := l.isLt
      omega
    have hle1 : w ⟨l.val + 1, by omega⟩ ≤ M :=
      le_sup' w (mem_Iic.mpr (le_rfl : (⟨l.val + 1, by omega⟩ : Fin n) ≤ ⟨l.val + 1, by omega⟩))
    obtain ⟨hlt1, hlt2⟩ := hP_peak hPk
    have hPj : P (M.val + 1)
        ⟨(w ⟨l.val, by omega⟩).val, Nat.lt_succ_of_le (hlt1.le.trans hle1)⟩
        ⟨(w ⟨l.val + 1, by omega⟩).val, Nat.lt_succ_of_le hle1⟩
        ⟨(w ⟨l.val + 2, by omega⟩).val, Nat.lt_succ_of_le (hlt2.le.trans hle1)⟩ :=
      (hP_cast (Nat.succ_le_of_lt M.isLt) _ _ _).mp hPk
    simp only [jiOf, hw, ↓reduceDIte, ← hM_def, ← hp_def, ← hi_def, mem_product, mem_Icc]
    exact ⟨⟨hjmin hPj, Nat.succ_le_of_lt M.isLt⟩, ⟨hi3, hi_nk⟩⟩
  change #S = _
  rw [card_eq_sum_card_fiberwise hmaps, sum_product]
  refine sum_congr rfl fun j hj ↦ sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hj_min, hj_le⟩ := mem_Icc.mp hj
  obtain ⟨hi3, hi_le⟩ := mem_Icc.mp hi
  have hj_pos : 1 ≤ j := hjmin_pos.trans hj_min
  let M₀ : Fin k := ⟨j - 1, by omega⟩
  let AlphaSet : Finset (Fin i → Fin j) := univ.filter fun α ↦
    P j (α ⟨i - 3, by omega⟩) (α ⟨i - 2, by omega⟩) (α ⟨i - 1, by omega⟩)
  let Target := AlphaSet ×ˢ rgfFinset (n - i) k
  let fwd (wl : (Fin n → Fin k) × Fin (n - 2)) : (Fin i → Fin j) × (Fin (n - i) → Fin k) :=
    if hli : i ≤ wl.2.val + 2 then
      (fun s ↦
        if hs : (wl.1 ⟨wl.2.val + 2 - i + 1 + s.val, by
            have := wl.2.isLt; have := s.isLt; omega⟩).val < j then
          ⟨(wl.1 ⟨wl.2.val + 2 - i + 1 + s.val, by
            have := wl.2.isLt; have := s.isLt; omega⟩).val, hs⟩
        else ⟨0, hj_pos⟩,
       cutAfter (wl.2.val + 2 - i) i (by have := wl.2.isLt; omega) wl.1)
    else (fun _ ↦ ⟨0, hj_pos⟩, fun _ ↦ M₀)
  have hfwd_val : ∀ {w : Fin n → Fin k} {l : Fin (n - 2)}
      (hwl : (w, l) ∈ S.filter fun wl ↦ jiOf wl = (j, i)),
      ∃ (hw : IsRestrictedGrowth w) (hpi : (firstOcc hw M₀).val + i < n),
        let p := firstOcc hw M₀
        p.val + 1 ≤ l.val ∧ l.val + 2 - p.val = i ∧ i ≤ l.val + 2 ∧ l.val + 2 - i = p.val ∧
          (∀ s : Fin i, ((fwd (w, l)).1 s).val =
            (w ⟨p.val + 1 + s.val, by have := s.isLt; omega⟩).val) ∧
          (fwd (w, l)).2 = cutAfter p.val i hpi w := by
    intro w l hwl
    obtain ⟨hS, hji_raw⟩ := mem_filter.mp hwl
    simp only [S, mem_filter, mem_product, mem_rgfFinset, mem_univ, and_true] at hS
    obtain ⟨hw, hPk, hnrec⟩ := hS
    simp only [jiOf, hw, ↓reduceDIte, Prod.ext_iff] at hji_raw
    have hM_eq : prefMax w l = M₀ := Fin.ext (by dsimp [M₀]; omega)
    have hpv : (firstOcc hw M₀).val = (firstOcc hw (prefMax w l)).val :=
      congrArg Fin.val (congrArg (firstOcc hw) hM_eq.symm)
    obtain ⟨hp_lt_l, hs_lt⟩ := hwl_props hw hPk hnrec
    rw [← hpv] at hp_lt_l
    have hi_eq : l.val + 2 - (firstOcc hw M₀).val = i := by omega
    have hli : i ≤ l.val + 2 := by omega
    have hp0 : l.val + 2 - i = (firstOcc hw M₀).val := by omega
    have hpi : (firstOcc hw M₀).val + i < n := by
      have := l.isLt
      omega
    refine ⟨hw, hpi, hp_lt_l, hi_eq, hli, hp0, fun s ↦ ?_, ?_⟩
    · simp only [fwd, hli, ↓reduceDIte]
      have hidx : (⟨l.val + 2 - i + 1 + s.val, by have := l.isLt; have := s.isLt; omega⟩ : Fin n) =
          ⟨(firstOcc hw (prefMax w l)).val + 1 + s.val, by have := s.isLt; omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hs' := hs_lt ⟨s.val, by omega⟩
      have hs_j : (w ⟨l.val + 2 - i + 1 + s.val, by
          have := l.isLt; have := s.isLt; omega⟩).val < j :=
        (congrArg (fun idx ↦ (w idx).val) hidx).trans_lt (hs'.trans_eq hji_raw.1)
      simp only [hs_j, ↓reduceDIte]
      congr 2
      ext
      dsimp
      omega
    · simp only [fwd, hli, ↓reduceDIte]
      ext s
      simp only [cutAfter, hp0]
  have hbij : #(S.filter fun wl ↦ jiOf wl = (j, i)) = #Target := by
    refine card_bij (fun wl _ ↦ fwd wl) ?_ ?_ ?_
    · rintro ⟨w, l⟩ hwl
      obtain ⟨hw, hpi, hp_lt_l, hi_eq, -, -, hα_val, hv_val⟩ := hfwd_val hwl
      obtain ⟨hS, -⟩ := mem_filter.mp hwl
      simp only [S, mem_filter, mem_product, mem_rgfFinset, mem_univ, and_true] at hS
      obtain ⟨_, hPk, hnrec⟩ := hS
      obtain ⟨_, hs_lt⟩ := hwl_props hw hPk hnrec
      set p := firstOcc hw M₀
      simp only [Target, AlphaSet, mem_product, mem_filter, mem_univ, true_and, mem_rgfFinset]
      refine ⟨?_, ?_⟩
      · rw [← hP_cast hj_le]
        have he0 : (⟨((fwd (w, l)).1 ⟨i - 3, by omega⟩).val,
            ((fwd (w, l)).1 ⟨i - 3, by omega⟩).isLt.trans_le hj_le⟩ : Fin k) =
            w ⟨l.val, by omega⟩ := by
          apply Fin.ext
          dsimp only
          rw [hα_val ⟨i - 3, by omega⟩]
          congr 2
          ext
          dsimp
          omega
        have he1 : (⟨((fwd (w, l)).1 ⟨i - 2, by omega⟩).val,
            ((fwd (w, l)).1 ⟨i - 2, by omega⟩).isLt.trans_le hj_le⟩ : Fin k) =
            w ⟨l.val + 1, by omega⟩ := by
          apply Fin.ext
          dsimp only
          rw [hα_val ⟨i - 2, by omega⟩]
          congr 2
          ext
          dsimp
          omega
        have he2 : (⟨((fwd (w, l)).1 ⟨i - 1, by omega⟩).val,
            ((fwd (w, l)).1 ⟨i - 1, by omega⟩).isLt.trans_le hj_le⟩ : Fin k) =
            w ⟨l.val + 2, by omega⟩ := by
          apply Fin.ext
          dsimp only
          rw [hα_val ⟨i - 1, by omega⟩]
          congr 2
          ext
          dsimp
          omega
        rw [he0, he1, he2]
        exact hPk
      · rw [hv_val]
        have hM_eq : prefMax w l = M₀ := by
          have hji_raw := (mem_filter.mp hwl).2
          simp only [jiOf, hw, ↓reduceDIte, Prod.ext_iff] at hji_raw
          exact Fin.ext (by dsimp [M₀]; omega)
        have hpv : p.val = (firstOcc hw (prefMax w l)).val :=
          congrArg Fin.val (congrArg (firstOcc hw) hM_eq.symm)
        refine isRestrictedGrowth_cutAfter hpi hw fun s ↦ ?_
        have hs_le : w ⟨p.val + 1 + s.val, by omega⟩ ≤ M₀ := by
          have hs' := hs_lt ⟨s.val, by omega⟩
          have hidx : (⟨(firstOcc hw (prefMax w l)).val + 1 + s.val, by omega⟩ : Fin n) =
              ⟨p.val + 1 + s.val, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx, hM_eq] at hs'
          exact Nat.le_of_lt_succ hs'
        exact ⟨firstOcc hw _, (firstOcc hw).monotone hs_le, apply_firstOcc hw _⟩
    · rintro ⟨w₁, l₁⟩ h₁ ⟨w₂, l₂⟩ h₂ heq
      obtain ⟨hα_eq, hv_eq⟩ := Prod.ext_iff.mp heq
      obtain ⟨hw₁, hpi₁, hp₁_lt, hi₁, -, -, hα₁_val, hv₁_val⟩ := hfwd_val h₁
      obtain ⟨hw₂, hpi₂, hp₂_lt, hi₂, -, -, hα₂_val, hv₂_val⟩ := hfwd_val h₂
      set p₁ := firstOcc hw₁ M₀
      set p₂ := firstOcc hw₂ M₀
      set v₁ := cutAfter p₁.val i hpi₁ w₁
      set v₂ := cutAfter p₂.val i hpi₂ w₂
      have hv_eq' : v₁ = v₂ := by rwa [hv₁_val, hv₂_val] at hv_eq
      have hp₁_val : ∀ s : Fin (n - i), s.val < p₁.val → v₁ s < M₀ := fun s hs ↦ by
        simp only [v₁, cutAfter, show s.val ≤ p₁.val by omega, ↓reduceIte]
        exact lt_of_lt_firstOcc hw₁ (Fin.mk_lt_mk.mpr hs)
      have hp₁_at : v₁ ⟨p₁.val, by omega⟩ = M₀ := by
        simp only [v₁, cutAfter, le_rfl, ↓reduceIte]
        exact apply_firstOcc hw₁ M₀
      have hp₂_val : ∀ s : Fin (n - i), s.val < p₂.val → v₂ s < M₀ := fun s hs ↦ by
        simp only [v₂, cutAfter, show s.val ≤ p₂.val by omega, ↓reduceIte]
        exact lt_of_lt_firstOcc hw₂ (Fin.mk_lt_mk.mpr hs)
      have hp₂_at : v₂ ⟨p₂.val, by omega⟩ = M₀ := by
        simp only [v₂, cutAfter, le_rfl, ↓reduceIte]
        exact apply_firstOcc hw₂ M₀
      have hp_same : p₁.val = p₂.val := by
        rcases lt_trichotomy p₁.val p₂.val with hlt | heq_p | hgt
        · have := hp₂_val ⟨p₁.val, by omega⟩ hlt
          rw [← hv_eq', hp₁_at] at this
          exact absurd this (lt_irrefl M₀)
        · exact heq_p
        · have := hp₁_val ⟨p₂.val, by omega⟩ hgt
          rw [hv_eq', hp₂_at] at this
          exact absurd this (lt_irrefl M₀)
      have hl_eq : l₁ = l₂ := Fin.ext (by omega)
      subst hl_eq
      refine congrArg (·, l₁) ?_
      have hcut1 := spliceAfter_cutAfter p₁.val (i := i) hpi₁ w₁
      have hcut2 := spliceAfter_cutAfter p₂.val (i := i) hpi₂ w₂
      refine (hcut1.symm.trans ?_).trans hcut2
      funext t
      by_cases ht1 : t.val ≤ p₁.val
      · have ht1' : t.val ≤ p₂.val := by omega
        simp only [spliceAfter, ht1, ht1', ↓reduceDIte]
        exact congrFun hv_eq' ⟨t.val, by omega⟩
      · have ht1' : ¬ t.val ≤ p₂.val := by omega
        by_cases ht2 : t.val ≤ p₁.val + i
        · have ht2' : t.val ≤ p₂.val + i := by omega
          simp only [spliceAfter, ht1, ht1', ht2, ht2', ↓reduceDIte]
          let s : Fin i := ⟨t.val - (p₁.val + 1), by omega⟩
          have hs := congrArg Fin.val (congrFun hα_eq s)
          rw [hα₁_val s, hα₂_val s] at hs
          apply Fin.ext
          have hid1 : (⟨p₁.val + 1 + s.val, by have := s.isLt; omega⟩ : Fin n) =
              ⟨p₁.val + 1 + (t.val - (p₁.val + 1)), by omega⟩ := rfl
          have hid2 : (⟨p₂.val + 1 + s.val, by have := s.isLt; omega⟩ : Fin n) =
              ⟨p₂.val + 1 + (t.val - (p₂.val + 1)), by omega⟩ :=
            Fin.ext (by dsimp [s]; omega)
          rwa [hid1, hid2] at hs
        · have ht2' : ¬ t.val ≤ p₂.val + i := by omega
          simp only [spliceAfter, ht1, ht1', ht2, ht2', ↓reduceDIte]
          exact congrFun hv_eq' ⟨t.val - i, by omega⟩
    · rintro ⟨α, v⟩ hαv
      simp only [Target, AlphaSet, mem_product, mem_filter, mem_univ, true_and,
        mem_rgfFinset] at hαv
      obtain ⟨hPα, hv⟩ := hαv
      set p := firstOcc hv M₀
      have hpi : p.val + i < n := by
        have := p.isLt
        omega
      let αk : Fin i → Fin k := fun s ↦ ⟨(α s).val, (α s).isLt.trans_le hj_le⟩
      let w := spliceAfter p.val hpi αk v
      let l : Fin (n - 2) := ⟨p.val + i - 2, by omega⟩
      have hw_rgf : IsRestrictedGrowth w := by
        refine isRestrictedGrowth_spliceAfter hpi hv fun s ↦ ?_
        have hs_le : αk s ≤ M₀ := by
          change (α s).val ≤ j - 1
          have := (α s).isLt
          omega
        exact ⟨firstOcc hv (αk s), (firstOcc hv).monotone hs_le, apply_firstOcc hv _⟩
      have hw_pk : P k (w ⟨l.val, by omega⟩) (w ⟨l.val + 1, by omega⟩)
          (w ⟨l.val + 2, by omega⟩) := by
        have hw0 : w ⟨l.val, by omega⟩ = αk ⟨i - 3, by omega⟩ := by
          have h1 : ¬ l.val ≤ p.val := by dsimp [l]; omega
          have h2 : l.val ≤ p.val + i := by dsimp [l]; omega
          simp only [w, spliceAfter, h1, h2, ↓reduceDIte]
          congr 1
          ext
          dsimp [l]
          omega
        have hw1 : w ⟨l.val + 1, by omega⟩ = αk ⟨i - 2, by omega⟩ := by
          have h1 : ¬ l.val + 1 ≤ p.val := by dsimp [l]; omega
          have h2 : l.val + 1 ≤ p.val + i := by dsimp [l]; omega
          simp only [w, spliceAfter, h1, h2, ↓reduceDIte]
          congr 1
          ext
          dsimp [l]
          omega
        have hw2 : w ⟨l.val + 2, by omega⟩ = αk ⟨i - 1, by omega⟩ := by
          have h1 : ¬ l.val + 2 ≤ p.val := by dsimp [l]; omega
          have h2 : l.val + 2 ≤ p.val + i := by dsimp [l]; omega
          simp only [w, spliceAfter, h1, h2, ↓reduceDIte]
          congr 1
          ext
          dsimp [l]
          omega
        rw [hw0, hw1, hw2]
        exact (hP_cast hj_le _ _ _).mpr hPα
      have hwp : w ⟨p.val, by omega⟩ = M₀ := by
        simp only [w, spliceAfter, le_rfl, ↓reduceDIte]
        exact apply_firstOcc hv M₀
      have hw_le_M₀ : ∀ t : Fin n, t.val ≤ l.val + 1 → w t ≤ M₀ := fun t ht ↦ by
        by_cases ht1 : t.val ≤ p.val
        · rcases ht1.eq_or_lt with heq | hlt
          · have hteq : t = ⟨p.val, by omega⟩ := Fin.ext heq
            rw [hteq, hwp]
          · simp only [w, spliceAfter, ht1, ↓reduceDIte]
            exact (lt_of_lt_firstOcc hv (Fin.mk_lt_mk.mpr hlt)).le
        · have ht2 : t.val ≤ p.val + i := by dsimp [l] at ht; omega
          simp only [w, spliceAfter, ht1, ht2, ↓reduceDIte]
          change (α _).val ≤ j - 1
          have := (α ⟨t.val - (p.val + 1), by omega⟩).isLt
          omega
      have hnrec : ¬ wordIsRecordAt w ⟨l.val + 1, by omega⟩ := fun hrec ↦ by
        have hlt := hrec ⟨p.val, by omega⟩ (Fin.mk_lt_mk.mpr (by dsimp [l]; omega))
        rw [hwp] at hlt
        exact not_lt_of_ge (hw_le_M₀ ⟨l.val + 1, by omega⟩ le_rfl) hlt
      have hM_eq : prefMax w l = M₀ := by
        refine le_antisymm (sup'_le nonempty_Iic w fun t ht ↦
          hw_le_M₀ t (Fin.le_iff_val_le_val.mp (mem_Iic.mp ht))) ?_
        rw [← hwp]
        exact le_sup' w (mem_Iic.mpr (Fin.mk_le_mk.mpr (by dsimp [l]; omega)))
      have hfo_eq : firstOcc hw_rgf M₀ = ⟨p.val, by omega⟩ := by
        refine le_antisymm (firstOcc_le_of_eq hw_rgf hwp) ?_
        by_contra hlt
        push Not at hlt
        change (firstOcc hw_rgf M₀).val < p.val at hlt
        have hval := apply_firstOcc hw_rgf M₀
        have hle : (firstOcc hw_rgf M₀).val ≤ p.val := hlt.le
        simp only [w, spliceAfter, hle, ↓reduceDIte] at hval
        exact (lt_of_lt_firstOcc hv (Fin.mk_lt_mk.mpr hlt)).ne hval
      have hji : jiOf (w, l) = (j, i) := by
        simp only [jiOf, hw_rgf, ↓reduceDIte, hM_eq, hfo_eq, Prod.ext_iff]
        dsimp [M₀, l]
        omega
      have hmem_wl : (w, l) ∈ S.filter fun wl ↦ jiOf wl = (j, i) :=
        mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_rgfFinset.mpr hw_rgf, mem_univ l⟩, hw_pk, hnrec⟩, hji⟩
      obtain ⟨hw', _hpi', -, -, -, -, hα'_val, hv'_val⟩ := hfwd_val hmem_wl
      have hpv' : (firstOcc hw' M₀).val = p.val := by
        have hfo' : firstOcc hw' M₀ = firstOcc hw_rgf M₀ := rfl
        rw [hfo', hfo_eq]
      refine ⟨(w, l), hmem_wl, Prod.ext_iff.mpr ⟨funext fun s ↦ ?_, ?_⟩⟩
      · apply Fin.ext
        rw [hα'_val s]
        have hidx : (⟨(firstOcc hw' M₀).val + 1 + s.val, by have := s.isLt; omega⟩ : Fin n) =
            ⟨p.val + 1 + s.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]
        have h1 : ¬ p.val + 1 + s.val ≤ p.val := by omega
        have h2 : p.val + 1 + s.val ≤ p.val + i := by omega
        simp only [w, spliceAfter, h1, h2, ↓reduceDIte]
        change (α ⟨p.val + 1 + s.val - (p.val + 1), _⟩).val = (α s).val
        congr 2
        ext
        dsimp
        omega
      · rw [hv'_val]
        ext s
        simp only [cutAfter, hpv']
        exact congrArg Fin.val (congrFun (cutAfter_spliceAfter p.val hpi αk v) s)
  rw [hbij, card_product, card_rgfFinset]
  congr 1
  have hα_card := card_words_with_triple_pred (n := i) (k := j) ⟨i - 3, by omega⟩ (P j)
  rw [← hα_card]
  refine congrArg Finset.card (Finset.ext fun α ↦ ?_)
  simp only [AlphaSet, mem_filter, mem_univ, true_and]
  have h1 : (⟨i - 3 + 1, by omega⟩ : Fin i) = ⟨i - 2, by omega⟩ := Fin.ext (by dsimp; omega)
  have h2 : (⟨i - 3 + 2, by omega⟩ : Fin i) = ⟨i - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [h1, h2]

/-- Bijective count of non-record symmetric peaks in $P_{n, k}$ (`main.tex`, Section 2.2,
line 192). -/
theorem card_nonRecordSymPeakFinset (n k : ℕ) :
    #(nonRecordSymPeakFinset n k) =
      ∑ j ∈ Icc 2 k, j.choose 2 * ∑ i ∈ Icc 3 (n - k), j ^ (i - 3) * (n - i).stirlingSecond k := by
  have heq : nonRecordSymPeakFinset n k =
      ((rgfFinset n k) ×ˢ univ).filter fun wl : (Fin n → Fin k) × Fin (n - 2) ↦
        (wl.1 ⟨wl.2.val, by omega⟩ < wl.1 ⟨wl.2.val + 1, by omega⟩ ∧
          wl.1 ⟨wl.2.val + 2, by omega⟩ < wl.1 ⟨wl.2.val + 1, by omega⟩ ∧
          wl.1 ⟨wl.2.val, by omega⟩ = wl.1 ⟨wl.2.val + 2, by omega⟩) ∧
          ¬ wordIsRecordAt wl.1 ⟨wl.2.val + 1, by omega⟩ := by
    refine Finset.ext fun wl ↦ ?_
    rw [nonRecordSymPeakFinset, mem_filter, mem_filter, wordIsSymPeakAt_def]
    exact ⟨fun ⟨h1, ⟨_, hp⟩, h2⟩ ↦ ⟨h1, hp, h2⟩,
      fun ⟨h1, hp, h2⟩ ↦ ⟨h1, ⟨by omega, hp⟩, h2⟩⟩
  rw [heq, card_nonRecord_flanked_peaks n k 2 (by omega)
    (fun _ a b c ↦ a < b ∧ c < b ∧ a = c)
    (fun _ _ _ _ ↦ by simp [Fin.ext_iff])
    (fun h ↦ ⟨h.1, h.2.1⟩)
    (fun {j a b _} h ↦ by
      have hab : a.val < b.val := h.1
      have hb := b.isLt
      omega)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [card_symPeak_triples_fin, mul_assoc]

/-- Bijective count of non-record non-symmetric peaks in $P_{n, k}$ (`main.tex`, Section 3.2,
line 268). -/
theorem card_nonRecordNonSymPeakFinset (n k : ℕ) :
    #(nonRecordNonSymPeakFinset n k) =
      2 * ∑ j ∈ Icc 3 k, j.choose 3 *
        ∑ i ∈ Icc 3 (n - k), j ^ (i - 3) * (n - i).stirlingSecond k := by
  have heq : nonRecordNonSymPeakFinset n k =
      ((rgfFinset n k) ×ˢ univ).filter fun wl : (Fin n → Fin k) × Fin (n - 2) ↦
        (wl.1 ⟨wl.2.val, by omega⟩ < wl.1 ⟨wl.2.val + 1, by omega⟩ ∧
          wl.1 ⟨wl.2.val + 2, by omega⟩ < wl.1 ⟨wl.2.val + 1, by omega⟩ ∧
          wl.1 ⟨wl.2.val, by omega⟩ ≠ wl.1 ⟨wl.2.val + 2, by omega⟩) ∧
          ¬ wordIsRecordAt wl.1 ⟨wl.2.val + 1, by omega⟩ := by
    refine Finset.ext fun wl ↦ ?_
    rw [nonRecordNonSymPeakFinset, mem_filter, mem_filter, wordIsNonSymPeakAt_def]
    exact ⟨fun ⟨h1, ⟨_, hp⟩, h2⟩ ↦ ⟨h1, hp, h2⟩,
      fun ⟨h1, hp, h2⟩ ↦ ⟨h1, ⟨by omega, hp⟩, h2⟩⟩
  rw [heq, card_nonRecord_flanked_peaks n k 3 (by omega)
    (fun _ a b c ↦ a < b ∧ c < b ∧ a ≠ c)
    (fun _ _ _ _ ↦ by simp [Fin.ext_iff])
    (fun h ↦ ⟨h.1, h.2.1⟩)
    (fun {j a b c} h ↦ by
      have hab : a.val < b.val := h.1
      have hcb : c.val < b.val := h.2.1
      have hac : a.val ≠ c.val := fun hv ↦ h.2.2 (Fin.ext hv)
      have hb := b.isLt
      omega)]
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [card_nonSymPeak_triples_fin, mul_assoc]

/-! ### 5. Combinatorial proofs of Corollary 1 and Corollary 2 and non-vacuity witnesses -/

/-- Purely combinatorial bijective proof of **Corollary 1** (`\label{cor1}`, `main.tex`,
Section 2.2, lines 183–193), independent of generating functions. -/
theorem sum_symPeakCount_combinatorial (n k : ℕ) :
    (∑ P ∈ setPartitionsIcc n k, symPeakCount P) =
      (k - 1) * (n - 1).stirlingSecond k +
        ∑ j ∈ Icc 2 k, j.choose 2 *
          ∑ i ∈ Icc 3 (n - k), j ^ (i - 3) * (n - i).stirlingSecond k := by
  calc (∑ P ∈ setPartitionsIcc n k, symPeakCount P)
      = ∑ w ∈ rgfFinset n k, wordSymPeakCount w := sum_setPartitionsIcc_symPeakCount n k id
    _ = (k - 1) * (n - 1).stirlingSecond k +
          ∑ j ∈ Icc 2 k, j.choose 2 *
            ∑ i ∈ Icc 3 (n - k), j ^ (i - 3) * (n - i).stirlingSecond k := by
        rw [sum_wordSymPeakCount_rgfFinset_eq_record_add_nonRecord,
          card_recordSymPeakFinset, card_nonRecordSymPeakFinset]

/-- Purely combinatorial bijective proof of **Corollary 2** (`\label{cor2}`, `main.tex`,
Section 3.2, lines 263–269), independent of generating functions. -/
theorem sum_nonSymPeakCount_combinatorial (n k : ℕ) :
    (∑ P ∈ setPartitionsIcc n k, nonSymPeakCount P) =
      (k - 1).choose 2 * (n - 1).stirlingSecond k +
        2 * ∑ j ∈ Icc 3 k, j.choose 3 *
          ∑ i ∈ Icc 3 (n - k), j ^ (i - 3) * (n - i).stirlingSecond k := by
  calc (∑ P ∈ setPartitionsIcc n k, nonSymPeakCount P)
      = ∑ w ∈ rgfFinset n k, wordNonSymPeakCount w := sum_setPartitionsIcc_nonSymPeakCount n k id
    _ = (k - 1).choose 2 * (n - 1).stirlingSecond k +
          2 * ∑ j ∈ Icc 3 k, j.choose 3 *
            ∑ i ∈ Icc 3 (n - k), j ^ (i - 3) * (n - i).stirlingSecond k := by
        rw [sum_wordNonSymPeakCount_rgfFinset_eq_record_add_nonRecord,
          card_recordNonSymPeakFinset, card_nonRecordNonSymPeakFinset]

/-- Joint-hypothesis non-vacuity witness for $P_{9, 3}$: canonical word `121323121`
(`![0, 1, 0, 2, 1, 2, 0, 1, 0] : Fin 9 → Fin 3`), containing a record symmetric peak at `0`, a
record non-symmetric peak at `2`, a non-record non-symmetric peak at `4`, and a non-record
symmetric peak at `6`. -/
def witnessRGFAllFourPeakTypes : Fin 9 → Fin 3 := ![0, 1, 0, 2, 1, 2, 0, 1, 0]

/-- Non-vacuity witness: `witnessRGFAllFourPeakTypes` belongs to $P_{9, 3}$ (`rgfFinset 9 3`) and
simultaneously inhabits all four combinatorial peak classes (`recordSymPeakFinset 9 3`,
`nonRecordSymPeakFinset 9 3`, `recordNonSymPeakFinset 9 3`, and `nonRecordNonSymPeakFinset 9 3`),
with positive total symmetric and non-symmetric peak counts across $P_{6, 3}$. -/
theorem nonvacuity_all_four_peak_classes :
    witnessRGFAllFourPeakTypes ∈ rgfFinset 9 3 ∧
      (witnessRGFAllFourPeakTypes, ⟨0, by omega⟩) ∈ recordSymPeakFinset 9 3 ∧
      (witnessRGFAllFourPeakTypes, ⟨2, by omega⟩) ∈ recordNonSymPeakFinset 9 3 ∧
      (witnessRGFAllFourPeakTypes, ⟨4, by omega⟩) ∈ nonRecordNonSymPeakFinset 9 3 ∧
      (witnessRGFAllFourPeakTypes, ⟨6, by omega⟩) ∈ nonRecordSymPeakFinset 9 3 ∧
      (∑ P ∈ setPartitionsIcc 6 3, symPeakCount P) = 54 ∧
      (∑ P ∈ setPartitionsIcc 6 3, nonSymPeakCount P) = 27 := by
  simp only [recordSymPeakFinset, nonRecordSymPeakFinset, recordNonSymPeakFinset,
    nonRecordNonSymPeakFinset, mem_filter, mem_product, mem_rgfFinset, mem_univ, and_true]
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rw [sum_symPeakCount_combinatorial]
    decide
  · rw [sum_nonSymPeakCount_combinatorial]
    decide

end Papers.arxiv_2401_01687

