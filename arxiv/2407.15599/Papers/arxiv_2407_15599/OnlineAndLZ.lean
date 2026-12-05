module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Whittington, "Online String
   Attractors", arXiv:2407.15599, https://arxiv.org/abs/2407.15599. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2407_15599.Lazy

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sum
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Optimality of `Lazy`, Equivalence to Lempel–Ziv, and `O(log n)`-Competitiveness

Formalizes:
* **Definition (Lempel–Ziv Factorization)** (`main.tex:165-183`): self-referencing novel LZ
  factorization `IsSelfRefNovelLZ` (and `lzSelfRefNovelSize`).
* **Theorem `theorem:greedy`** (`main.tex:240-253`): pointwise optimality of `Lazy` among all
  deterministic online algorithms for the `k`-attractor, string attractor, and sharp `k`-attractor
  problems, together with strict cost separation from any non-equivalent algorithm.
* **Theorem `theorem:lzonline`** (`main.tex:262-269`): exact equivalence between `Lazy` for the
  online string attractor problem and the unique self-referencing, novel Lempel–Ziv factorization.
* **Theorem `theorem:strcomp`** (`main.tex:529-531`): unconditional `O(log n)`-competitiveness
  of `Lazy` (and `O(γ* log(n / γ*))` phrase bound) proved directly under standard Lean axioms via
  dyadic window counting and Lemma `lemma:RelSubCom`.

## Main definitions

* `Papers.arxiv_2407_15599.HasEarlierOccurrence`: `u` has at least two occurrences in `h ++ u`
  (self-referencing source, `main.tex:166-167`).
* `Papers.arxiv_2407_15599.IsSelfRefNovelLZ`: predicate characterizing the self-referencing,
  novel Lempel–Ziv factorization (`main.tex:165-183`).
* `Papers.arxiv_2407_15599.lazyStringPhrases`: the phrase sequence produced by splitting `T` at
  each `Lazy` marking (plus the final unmarked suffix if nonempty).

## Main results

* `Papers.arxiv_2407_15599.card_lazyKAttractor_le_of_isValidKAttractor`,
  `Papers.arxiv_2407_15599.isCompetitiveK_lazyKAlg_of_isValid`,
  `Papers.arxiv_2407_15599.exists_strictly_higher_cost_of_ne_lazyK`,
  `Papers.arxiv_2407_15599.card_lazyStringAttractor_le_of_isValidStringAttractor`,
  `Papers.arxiv_2407_15599.exists_strictly_higher_cost_of_ne_lazyString`,
  `Papers.arxiv_2407_15599.card_lazySharpKAttractor_le_of_isValidSharpKAttractor`,
  `Papers.arxiv_2407_15599.exists_strictly_higher_cost_of_ne_lazySharpK`:
  Theorem `theorem:greedy` (`main.tex:240-253`).
* `Papers.arxiv_2407_15599.isSelfRefNovelLZ_lazyStringPhrases`,
  `Papers.arxiv_2407_15599.isSelfRefNovelLZ_unique`,
  `Papers.arxiv_2407_15599.card_lazyStringAttractor_le_length_lazyStringPhrases`:
  Theorem `theorem:lzonline` (`main.tex:262-269`).
* `Papers.arxiv_2407_15599.card_lazyStringAttractor_le_log`,
  `Papers.arxiv_2407_15599.card_lazyStringAttractor_le_real_log`,
  `Papers.arxiv_2407_15599.card_lazyStringAttractor_le_log_div_opt`:
  Theorem `theorem:strcomp` (`main.tex:529-531`).
-/

public section

namespace Papers.arxiv_2407_15599

section GreedyOptimality

variable {α : Type*} [DecidableEq α]

private theorem card_lazyKAttractor_le_of_prefix_valid {k : ℕ} {A : OnlineAttractorAlg α}
    {T : List α} (hA : ∀ m < T.length, IsKAttractor k (T.take (m + 1)) (A.run (T.take (m + 1)))) :
    (lazyKAttractor k T).card ≤ (A.run T).card := by
  classical
  let a : ℕ → ℕ := fun m ↦ match (lazyKState k T m).2 with
    | none => m + 1 - k
    | some j => max (j + 1) (m + 1 - k)
  have hex : ∀ m ∈ lazyKAttractor k T, ∃ p ∈ A.run T, a m ≤ p ∧ p ≤ m := by
    intro m hm
    have hm_lt : m < T.length := ((lazyKState_inv k T T.length).1 m hm).2
    have hnov := lazyKState_mem_novel hm_lt hm
    have hk1 : 1 ≤ k := hnov.1
    have ha_le : a m ≤ m := hnov.2.2.1
    have hlen_k : m + 1 - a m ≤ k := hnov.2.2.2.1
    have hnot_inf : ¬ (subword T (a m) (m + 1 - a m) <:+: T.take m) := hnov.2.2.2.2.2
    have hvalid := (isKAttractor_iff.mp (hA m hm_lt)).2
    let w := subword T (a m) (m + 1 - a m)
    have hw_occ : IsOccurrence T w (a m) := isOccurrence_subword (by omega)
    have hw_len : w.length = m + 1 - a m := subword_length (by omega)
    have hw_inf : w <:+: T.take (m + 1) := (hw_occ.take (by omega)).isInfix
    obtain ⟨i, hi_occ, p, hp_run, hip, hpi⟩ := hvalid w (by omega) (by omega) hw_inf
    obtain ⟨hi_T, hi_le⟩ := hi_occ.of_take
    have hi_end : i + w.length = m + 1 := by
      by_contra hne
      exact hnot_inf (hi_T.take (by omega)).isInfix
    have hi_eq : i = a m := by omega
    rw [A.run_take] at hp_run
    exact ⟨p, (Finset.mem_filter.mp hp_run).1, by omega, by omega⟩
  choose f hf_mem hf_lo hf_hi using fun m (hm : m ∈ lazyKAttractor k T) ↦ hex m hm
  let g : ℕ → ℕ := fun m ↦ if hm : m ∈ lazyKAttractor k T then f m hm else 0
  refine Finset.card_le_card_of_injOn g (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ hEq ↦ ?_)
  · have hm' : m ∈ lazyKAttractor k T := hm
    simp only [g, hm', ↓reduceDIte]
    exact hf_mem m hm'
  · have hm₁' : m₁ ∈ lazyKAttractor k T := hm₁
    have hm₂' : m₂ ∈ lazyKAttractor k T := hm₂
    simp only [g, hm₁', hm₂', ↓reduceDIte] at hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm₂_lt : m₂ < T.length := ((lazyKState_inv k T T.length).1 m₂ hm₂').2
      have hnov₂ := lazyKState_mem_novel hm₂_lt hm₂'
      have hm₁_prev : m₁ ∈ (lazyKState k T m₂).1 := by
        rw [← lazyKState_filter_lt k T hm₂_lt.le]
        exact Finset.mem_filter.mpr ⟨hm₁', hlt⟩
      have hm₁_lt_a₂ : m₁ < a m₂ := hnov₂.2.2.2.2.1 m₁ hm₁_prev
      have h1 := hf_hi m₁ hm₁'
      have h2 := hf_lo m₂ hm₂'
      omega
    · have hm₁_lt : m₁ < T.length := ((lazyKState_inv k T T.length).1 m₁ hm₁').2
      have hnov₁ := lazyKState_mem_novel hm₁_lt hm₁'
      have hm₂_prev : m₂ ∈ (lazyKState k T m₁).1 := by
        rw [← lazyKState_filter_lt k T hm₁_lt.le]
        exact Finset.mem_filter.mpr ⟨hm₂', hgt⟩
      have hm₂_lt_a₁ : m₂ < a m₁ := hnov₁.2.2.2.2.1 m₂ hm₂_prev
      have h1 := hf_lo m₁ hm₁'
      have h2 := hf_hi m₂ hm₂'
      omega

/-- **Theorem `theorem:greedy` (`main.tex:240-251`), pointwise cost optimality**: on every input
string `T`, `Lazy` marks at most as many positions as any valid deterministic online `k`-attractor
algorithm `A`. -/
theorem card_lazyKAttractor_le_of_isValidKAttractor {k : ℕ} {A : OnlineAttractorAlg α}
    (hA : A.IsValidKAttractor k) (T : List α) :
    (lazyKAttractor k T).card ≤ (A.run T).card :=
  card_lazyKAttractor_le_of_prefix_valid fun m _ ↦
    OnlineAttractorAlg.isValidKAttractor_iff.mp hA (T.take (m + 1))

/-- **Theorem `theorem:greedy` (`main.tex:240-251`)**: no deterministic online algorithm for the
`k`-attractor problem has a better competitive ratio than `Lazy`. -/
theorem isCompetitiveK_lazyKAlg_of_isValid {k : ℕ} {c : ℝ} {A : OnlineAttractorAlg α}
    (hA : A.IsValidKAttractor k) (hc : IsCompetitiveK k c A) :
    IsCompetitiveK k c (lazyKAlg (α := α) k) := by
  rw [isCompetitiveK_iff] at hc ⊢
  obtain ⟨a, ha, hbound⟩ := hc
  refine ⟨a, ha, fun T ↦ ?_⟩
  rw [lazyKAlg_run]
  have hnat : (lazyKAttractor k T).card ≤ (A.run T).card :=
    card_lazyKAttractor_le_of_isValidKAttractor hA T
  have hle : ((lazyKAttractor k T).card : ℝ) ≤ ((A.run T).card : ℝ) := by exact_mod_cast hnat
  exact hle.trans (hbound T)

/-- **Theorem `theorem:greedy` (`main.tex:240-251`)**, strict competitiveness variant. -/
theorem isStrictlyCompetitiveK_lazyKAlg_of_isValid {k : ℕ} {c : ℝ} {A : OnlineAttractorAlg α}
    (hA : A.IsValidKAttractor k) (hc : IsStrictlyCompetitiveK k c A) :
    IsStrictlyCompetitiveK k c (lazyKAlg (α := α) k) := by
  rw [isStrictlyCompetitiveK_iff] at hc ⊢
  intro T
  rw [lazyKAlg_run]
  have hnat : (lazyKAttractor k T).card ≤ (A.run T).card :=
    card_lazyKAttractor_le_of_isValidKAttractor hA T
  have hle : ((lazyKAttractor k T).card : ℝ) ≤ ((A.run T).card : ℝ) := by exact_mod_cast hnat
  exact hle.trans (hc T)

private lemma exists_min_symmDiff {s t : Finset ℕ} (hne : s ≠ t) :
    ∃ y, y ∈ (s \ t) ∪ (t \ s) ∧ s.filter (· < y) = t.filter (· < y) := by
  let S := (s \ t) ∪ (t \ s)
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
      Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (Finset.Subset.antisymm hemp.1 hemp.2)
  refine ⟨S.min' hSne, Finset.min'_mem S hSne, ?_⟩
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hps, hpy⟩
    refine ⟨?_, hpy⟩
    by_contra hpt
    exact absurd hpy (not_lt.mpr (Finset.min'_le S p
      (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hps, hpt⟩))))
  · rintro ⟨hpt, hpy⟩
    refine ⟨?_, hpy⟩
    by_contra hps
    exact absurd hpy (not_lt.mpr (Finset.min'_le S p
      (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hpt, hps⟩))))

omit [DecidableEq α] in
private lemma mem_run_take_of_ne {A : OnlineAttractorAlg α} {T : List α} {p y : ℕ}
    (hp_run : p ∈ A.run (T.take (y + 1))) (hy_not_A : y ∉ A.run T) :
    p ∈ A.run (T.take y) := by
  rw [A.run_take] at hp_run ⊢
  obtain ⟨hpA, hpy1⟩ := Finset.mem_filter.mp hp_run
  refine Finset.mem_filter.mpr ⟨hpA, ?_⟩
  by_contra hge
  exact hy_not_A ((show p = y by omega) ▸ hpA)

private lemma card_filter_lt_succ_of_not_mem_mem {s t : Finset ℕ} {y : ℕ}
    (hfilt : t.filter (· < y) = s.filter (· < y)) (hys : y ∉ s) (hyt : y ∈ t) :
    (s.filter (· < y + 1)).card < (t.filter (· < y + 1)).card := by
  have hs_eq : s.filter (· < y + 1) = s.filter (· < y) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hps, hpy1⟩
      refine ⟨hps, ?_⟩
      by_contra hge
      exact hys ((show p = y by omega) ▸ hps)
    · rintro ⟨hps, hpy⟩
      exact ⟨hps, by omega⟩
  have ht_eq : t.filter (· < y + 1) = insert y (t.filter (· < y)) := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨hpt, hpy1⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hpy1) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hpt, hlt⟩
    · rintro (rfl | ⟨hpt, hlt⟩)
      · exact ⟨hyt, Nat.lt_succ_self _⟩
      · exact ⟨hpt, by omega⟩
  have hy_not_filt : y ∉ t.filter (· < y) := by simp
  rw [hs_eq, ← hfilt, ht_eq, Finset.card_insert_of_notMem hy_not_filt]
  exact Nat.lt_succ_self _

/-- **Theorem `theorem:greedy` (`main.tex:240-251`), strict separation**: for every valid
deterministic online `k`-attractor algorithm `A` that is not equivalent to `Lazy`, there is an
instance `T'` on which `A` incurs strictly higher cost than `Lazy`. -/
theorem exists_strictly_higher_cost_of_ne_lazyK {k : ℕ} {A : OnlineAttractorAlg α}
    (hA : A.IsValidKAttractor k) (hne : ∃ T : List α, A.run T ≠ lazyKAttractor k T) :
    ∃ T' : List α, (lazyKAttractor k T').card < (A.run T').card := by
  obtain ⟨T, hTne⟩ := hne
  obtain ⟨y, hyS, hfilt⟩ := exists_min_symmDiff hTne
  have hagree : A.run (T.take y) = lazyKAttractor k (T.take y) := by
    rw [A.run_take, lazyKAttractor_take]
    exact hfilt
  have hy_not_L : y ∉ lazyKAttractor k T := by
    intro hyL
    have hy_not_A : y ∉ A.run T := by
      rcases Finset.mem_union.mp hyS with h1 | h2
      · exact absurd hyL (Finset.mem_sdiff.mp h1).2
      · exact (Finset.mem_sdiff.mp h2).2
    have hy_lt : y < T.length := ((lazyKState_inv k T T.length).1 y hyL).2
    have hnov := lazyKState_mem_novel hy_lt hyL
    let start := match (lazyKState k T y).2 with
      | none => y + 1 - k
      | some j => max (j + 1) (y + 1 - k)
    have hk1 : 1 ≤ k := hnov.1
    have ha_le : start ≤ y := hnov.2.2.1
    have hlen_k : y + 1 - start ≤ k := hnov.2.2.2.1
    have hprev_lt : ∀ p ∈ (lazyKState k T y).1, p < start := hnov.2.2.2.2.1
    have hnot_inf : ¬ (subword T start (y + 1 - start) <:+: T.take y) := hnov.2.2.2.2.2
    let w := subword T start (y + 1 - start)
    have hw_occ : IsOccurrence T w start := isOccurrence_subword (by omega)
    have hw_len : w.length = y + 1 - start := subword_length (by omega)
    have hvalid := (isKAttractor_iff.mp (OnlineAttractorAlg.isValidKAttractor_iff.mp hA
      (T.take (y + 1)))).2
    obtain ⟨i, hi_occ, p, hp_run, hip, hpi⟩ :=
      hvalid w (by omega) (by omega) (hw_occ.take (by omega)).isInfix
    obtain ⟨hi_T, hi_le⟩ := hi_occ.of_take
    have hi_end : i + w.length = y + 1 := by
      by_contra hne'
      exact hnot_inf (hi_T.take (by omega)).isInfix
    have hi_eq : i = start := by omega
    have hp_prev : p ∈ (lazyKState k T y).1 := by
      have hp_take : p ∈ A.run (T.take y) := mem_run_take_of_ne hp_run hy_not_A
      rw [hagree, lazyKAttractor_take] at hp_take
      simpa [lazyKAttractor_eq_state, lazyKState_filter_lt k T hy_lt.le] using hp_take
    have hp_lt_start : p < start := hprev_lt p hp_prev
    omega
  have hyA : y ∈ A.run T := by
    rcases Finset.mem_union.mp hyS with h1 | h2
    · exact (Finset.mem_sdiff.mp h1).1
    · exact absurd (Finset.mem_sdiff.mp h2).1 hy_not_L
  refine ⟨T.take (y + 1), ?_⟩
  rw [lazyKAttractor_take, A.run_take]
  exact card_filter_lt_succ_of_not_mem_mem hfilt hy_not_L hyA

/-- **Theorem `theorem:greedy` (`main.tex:253`), online string attractor variant**: pointwise
optimality of `lazyStringAttractor`. -/
theorem card_lazyStringAttractor_le_of_isValidStringAttractor {A : OnlineAttractorAlg α}
    (hA : A.IsValidStringAttractor) (T : List α) :
    (lazyStringAttractor T).card ≤ (A.run T).card := by
  rw [← lazyKAttractor_length_eq_lazyStringAttractor]
  refine card_lazyKAttractor_le_of_prefix_valid fun m _ ↦ ?_
  have hstr := OnlineAttractorAlg.isValidStringAttractor_iff.mp hA (T.take (m + 1))
  rw [isStringAttractor_iff] at hstr
  rw [isKAttractor_iff]
  exact ⟨hstr.1, fun w hw1 _ hinf ↦ hstr.2 w hw1 hinf⟩

/-- **Theorem `theorem:greedy` (`main.tex:253`), online string attractor strict separation**. -/
theorem exists_strictly_higher_cost_of_ne_lazyString {A : OnlineAttractorAlg α}
    (hA : A.IsValidStringAttractor) (hne : ∃ T : List α, A.run T ≠ lazyStringAttractor T) :
    ∃ T' : List α, (lazyStringAttractor T').card < (A.run T').card := by
  obtain ⟨T, hTne⟩ := hne
  obtain ⟨y, hyS, hfilt⟩ := exists_min_symmDiff hTne
  have hagree : A.run (T.take y) = lazyStringAttractor (T.take y) := by
    rw [A.run_take, lazyStringAttractor_take]
    exact hfilt
  have hy_not_L : y ∉ lazyStringAttractor T := by
    intro hyL
    have hy_not_A : y ∉ A.run T := by
      rcases Finset.mem_union.mp hyS with h1 | h2
      · exact absurd hyL (Finset.mem_sdiff.mp h1).2
      · exact (Finset.mem_sdiff.mp h2).2
    have hy_lt : y < T.length := ((lazyStringState_inv T T.length).1 y hyL).2
    have hnov := lazyStringState_mem_novel hy_lt hyL
    let start := match (lazyStringState T y).2 with
      | none => 0
      | some j => j + 1
    have ha_le : start ≤ y := hnov.2.1
    have hprev_lt : ∀ p ∈ (lazyStringState T y).1, p < start := hnov.2.2.1
    have hnot_inf : ¬ (subword T start (y + 1 - start) <:+: T.take y) := hnov.2.2.2
    let w := subword T start (y + 1 - start)
    have hw_occ : IsOccurrence T w start := isOccurrence_subword (by omega)
    have hw_len : w.length = y + 1 - start := subword_length (by omega)
    have hvalid := (isStringAttractor_iff.mp (OnlineAttractorAlg.isValidStringAttractor_iff.mp hA
      (T.take (y + 1)))).2
    obtain ⟨i, hi_occ, p, hp_run, hip, hpi⟩ :=
      hvalid w (by omega) (hw_occ.take (by omega)).isInfix
    obtain ⟨hi_T, hi_le⟩ := hi_occ.of_take
    have hi_end : i + w.length = y + 1 := by
      by_contra hne'
      exact hnot_inf (hi_T.take (by omega)).isInfix
    have hi_eq : i = start := by omega
    have hp_prev : p ∈ (lazyStringState T y).1 := by
      have hp_take : p ∈ A.run (T.take y) := mem_run_take_of_ne hp_run hy_not_A
      rw [hagree, lazyStringAttractor_take] at hp_take
      simpa [lazyStringAttractor_eq_state, lazyStringState_filter_lt T hy_lt.le] using hp_take
    have hp_lt_start : p < start := hprev_lt p hp_prev
    omega
  have hyA : y ∈ A.run T := by
    rcases Finset.mem_union.mp hyS with h1 | h2
    · exact (Finset.mem_sdiff.mp h1).1
    · exact absurd (Finset.mem_sdiff.mp h2).1 hy_not_L
  refine ⟨T.take (y + 1), ?_⟩
  rw [lazyStringAttractor_take, A.run_take]
  exact card_filter_lt_succ_of_not_mem_mem hfilt hy_not_L hyA

/-- **Theorem `theorem:greedy` (`main.tex:253`), online sharp `k`-attractor variant**: pointwise
optimality of `lazySharpKAttractor`. -/
theorem card_lazySharpKAttractor_le_of_isValidSharpKAttractor {k : ℕ} {A : OnlineAttractorAlg α}
    (hA : A.IsValidSharpKAttractor k) (T : List α) :
    (lazySharpKAttractor k T).card ≤ (A.run T).card := by
  classical
  have hex : ∀ m ∈ lazySharpKAttractor k T, ∃ p ∈ A.run T, m + 1 - k ≤ p ∧ p ≤ m := by
    intro m hm
    have hm_lt : m < T.length := ((lazySharpKState_inv k T T.length).1 m hm).2
    have hnov := lazySharpKState_mem_novel hm_lt hm
    have hk1 : 1 ≤ k := hnov.1
    have hkm : k ≤ m + 1 := hnov.2.2.1
    have hnot_inf : ¬ (subword T (m + 1 - k) k <:+: T.take m) := hnov.2.2.2.2
    have hvalid := (isSharpKAttractor_iff.mp (OnlineAttractorAlg.isValidSharpKAttractor_iff.mp hA
      (T.take (m + 1)))).2
    let w := subword T (m + 1 - k) k
    have hw_occ : IsOccurrence T w (m + 1 - k) := isOccurrence_subword (by omega)
    have hw_len : w.length = k := subword_length (by omega)
    obtain ⟨i, hi_occ, p, hp_run, hip, hpi⟩ :=
      hvalid w (by omega) hw_len (hw_occ.take (by omega)).isInfix
    obtain ⟨hi_T, hi_le⟩ := hi_occ.of_take
    have hi_end : i + w.length = m + 1 := by
      by_contra hne
      exact hnot_inf (hi_T.take (by omega)).isInfix
    rw [A.run_take] at hp_run
    exact ⟨p, (Finset.mem_filter.mp hp_run).1, by omega, by omega⟩
  choose f hf_mem hf_lo hf_hi using fun m (hm : m ∈ lazySharpKAttractor k T) ↦ hex m hm
  let g : ℕ → ℕ := fun m ↦ if hm : m ∈ lazySharpKAttractor k T then f m hm else 0
  refine Finset.card_le_card_of_injOn g (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ hEq ↦ ?_)
  · have hm' : m ∈ lazySharpKAttractor k T := hm
    simp only [g, hm', ↓reduceDIte]
    exact hf_mem m hm'
  · have hm₁' : m₁ ∈ lazySharpKAttractor k T := hm₁
    have hm₂' : m₂ ∈ lazySharpKAttractor k T := hm₂
    simp only [g, hm₁', hm₂', ↓reduceDIte] at hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm₂_lt : m₂ < T.length := ((lazySharpKState_inv k T T.length).1 m₂ hm₂').2
      have hnov₂ := lazySharpKState_mem_novel hm₂_lt hm₂'
      have hm₁_prev : m₁ ∈ (lazySharpKState k T m₂).1 := by
        rw [← lazySharpKState_filter_lt k T hm₂_lt.le]
        exact Finset.mem_filter.mpr ⟨hm₁', hlt⟩
      have hm₁_lt : m₁ < m₂ + 1 - k := hnov₂.2.2.2.1 m₁ hm₁_prev
      have h1 := hf_hi m₁ hm₁'
      have h2 := hf_lo m₂ hm₂'
      omega
    · have hm₁_lt : m₁ < T.length := ((lazySharpKState_inv k T T.length).1 m₁ hm₁').2
      have hnov₁ := lazySharpKState_mem_novel hm₁_lt hm₁'
      have hm₂_prev : m₂ ∈ (lazySharpKState k T m₁).1 := by
        rw [← lazySharpKState_filter_lt k T hm₁_lt.le]
        exact Finset.mem_filter.mpr ⟨hm₂', hgt⟩
      have hm₂_lt : m₂ < m₁ + 1 - k := hnov₁.2.2.2.1 m₂ hm₂_prev
      have h1 := hf_lo m₁ hm₁'
      have h2 := hf_hi m₂ hm₂'
      omega

/-- **Theorem `theorem:greedy` (`main.tex:253`), sharp `k`-attractor competitiveness**. -/
theorem isCompetitiveSharpK_lazySharpKAlg_of_isValid {k : ℕ} {c : ℝ} {A : OnlineAttractorAlg α}
    (hA : A.IsValidSharpKAttractor k) (hc : IsCompetitiveSharpK k c A) :
    IsCompetitiveSharpK k c (lazySharpKAlg (α := α) k) := by
  rw [isCompetitiveSharpK_iff] at hc ⊢
  obtain ⟨a, ha, hbound⟩ := hc
  refine ⟨a, ha, fun T ↦ ?_⟩
  rw [lazySharpKAlg_run]
  have hnat : (lazySharpKAttractor k T).card ≤ (A.run T).card :=
    card_lazySharpKAttractor_le_of_isValidSharpKAttractor hA T
  have hle : ((lazySharpKAttractor k T).card : ℝ) ≤ ((A.run T).card : ℝ) := by exact_mod_cast hnat
  exact hle.trans (hbound T)

/-- **Theorem `theorem:greedy` (`main.tex:253`), sharp `k`-attractor strict separation**. -/
theorem exists_strictly_higher_cost_of_ne_lazySharpK {k : ℕ} {A : OnlineAttractorAlg α}
    (hA : A.IsValidSharpKAttractor k) (hne : ∃ T : List α, A.run T ≠ lazySharpKAttractor k T) :
    ∃ T' : List α, (lazySharpKAttractor k T').card < (A.run T').card := by
  obtain ⟨T, hTne⟩ := hne
  obtain ⟨y, hyS, hfilt⟩ := exists_min_symmDiff hTne
  have hagree : A.run (T.take y) = lazySharpKAttractor k (T.take y) := by
    rw [A.run_take, lazySharpKAttractor_take]
    exact hfilt
  have hy_not_L : y ∉ lazySharpKAttractor k T := by
    intro hyL
    have hy_not_A : y ∉ A.run T := by
      rcases Finset.mem_union.mp hyS with h1 | h2
      · exact absurd hyL (Finset.mem_sdiff.mp h1).2
      · exact (Finset.mem_sdiff.mp h2).2
    have hy_lt : y < T.length := ((lazySharpKState_inv k T T.length).1 y hyL).2
    have hnov := lazySharpKState_mem_novel hy_lt hyL
    have hk1 : 1 ≤ k := hnov.1
    have hky : k ≤ y + 1 := hnov.2.2.1
    have hprev_lt : ∀ p ∈ (lazySharpKState k T y).1, p < y + 1 - k := hnov.2.2.2.1
    have hnot_inf : ¬ (subword T (y + 1 - k) k <:+: T.take y) := hnov.2.2.2.2
    let w := subword T (y + 1 - k) k
    have hw_occ : IsOccurrence T w (y + 1 - k) := isOccurrence_subword (by omega)
    have hw_len : w.length = k := subword_length (by omega)
    have hvalid := (isSharpKAttractor_iff.mp (OnlineAttractorAlg.isValidSharpKAttractor_iff.mp hA
      (T.take (y + 1)))).2
    obtain ⟨i, hi_occ, p, hp_run, hip, hpi⟩ :=
      hvalid w (by omega) hw_len (hw_occ.take (by omega)).isInfix
    obtain ⟨hi_T, hi_le⟩ := hi_occ.of_take
    have hi_end : i + w.length = y + 1 := by
      by_contra hne'
      exact hnot_inf (hi_T.take (by omega)).isInfix
    have hp_prev : p ∈ (lazySharpKState k T y).1 := by
      have hp_take : p ∈ A.run (T.take y) := mem_run_take_of_ne hp_run hy_not_A
      rw [hagree, lazySharpKAttractor_take] at hp_take
      simpa [lazySharpKAttractor_eq_state, lazySharpKState_filter_lt k T hy_lt.le] using hp_take
    have hp_lt_start : p < y + 1 - k := hprev_lt p hp_prev
    omega
  have hyA : y ∈ A.run T := by
    rcases Finset.mem_union.mp hyS with h1 | h2
    · exact (Finset.mem_sdiff.mp h1).1
    · exact absurd (Finset.mem_sdiff.mp h2).1 hy_not_L
  refine ⟨T.take (y + 1), ?_⟩
  rw [lazySharpKAttractor_take, A.run_take]
  exact card_filter_lt_succ_of_not_mem_mem hfilt hy_not_L hyA

end GreedyOptimality

section LempelZivEquivalence

variable {α : Type*}

/-- `u` has an earlier (possibly self-referencing) occurrence in `h ++ u`: either `u = []` or
`u` occurs in `h ++ u` starting at some position strictly before `h.length` (`main.tex:165-174`). -/
def HasEarlierOccurrence (h u : List α) : Prop :=
  u = [] ∨ u <:+: (h ++ u).take (h.length + u.length - 1)

theorem hasEarlierOccurrence_nil (h : List α) : HasEarlierOccurrence h [] := Or.inl rfl

theorem hasEarlierOccurrence_iff {h u : List α} :
    HasEarlierOccurrence h u ↔ u = [] ∨ u <:+: (h ++ u).take (h.length + u.length - 1) :=
  Iff.rfl

theorem HasEarlierOccurrence.of_prefix {h u v : List α} (hu : HasEarlierOccurrence h u)
    (hvu : v <+: u) : HasEarlierOccurrence h v := by
  rcases eq_or_ne v [] with rfl | hv
  · exact Or.inl rfl
  · rcases hu with rfl | hinf
    · exact absurd (List.prefix_nil.mp hvu) hv
    · right
      rw [isInfix_take_iff_exists_isOccurrence] at hinf ⊢
      obtain ⟨p, hp, hple⟩ := hinf
      have hv_pos : 1 ≤ v.length := List.length_pos_iff.mpr hv
      have hvu_len : v.length ≤ u.length := hvu.length_le
      have hp_lt : p < h.length := by omega
      have hpv : IsOccurrence (h ++ v) v p := by
        obtain ⟨t, rfl⟩ := hvu
        have hpref : IsOccurrence (h ++ (v ++ t)) v p := hp.of_prefix (List.prefix_append v t)
        have hlen_t : p + v.length ≤ (h ++ v).length := by simp; omega
        rw [isOccurrence_iff]
        refine ⟨hlen_t, ?_⟩
        rw [← List.append_assoc] at hpref
        have hsub := (isOccurrence_iff.mp hpref).2
        rwa [subword_append_left hlen_t] at hsub
      exact ⟨p, hpv, by omega⟩

/-- Auxiliary predicate for a valid self-referencing, novel Lempel–Ziv factorization starting after
already-parsed prefix `h` (`main.tex:165-183`): each phrase `u` is nonempty, its proper prefix
`u.dropLast` has an earlier occurrence in `h ++ u.dropLast`, and every non-final phrase `u` is
novel (has no earlier occurrence in `h ++ u`). -/
def IsSelfRefNovelLZFrom : List α → List (List α) → Prop
  | _, [] => True
  | h, u :: ws =>
    u ≠ [] ∧ HasEarlierOccurrence h u.dropLast ∧
      (ws ≠ [] → ¬ HasEarlierOccurrence h u) ∧
      IsSelfRefNovelLZFrom (h ++ u) ws

/-- **Definition (Self-referencing, novel Lempel–Ziv factorization, `main.tex:165-183`)**:
`ps` is the self-referencing, novel LZ factorization of `T` if `ps.flatten = T`, every phrase is
nonempty, each phrase `f_i` has its proper prefix `f_i.dropLast` appearing earlier in `f_1 … f_i`,
and every non-final phrase `f_i` has only one occurrence in `f_1 … f_i`. -/
def IsSelfRefNovelLZ (T : List α) (ps : List (List α)) : Prop :=
  ps.flatten = T ∧ IsSelfRefNovelLZFrom [] ps

theorem isSelfRefNovelLZ_iff {T : List α} {ps : List (List α)} :
    IsSelfRefNovelLZ T ps ↔ ps.flatten = T ∧ IsSelfRefNovelLZFrom [] ps :=
  Iff.rfl

private theorem isSelfRefNovelLZFrom_append :
    ∀ (h : List α) (ps qs : List (List α)),
      IsSelfRefNovelLZFrom h (ps ++ qs) ↔
        IsSelfRefNovelLZFrom h ps ∧
        (qs ≠ [] → ∀ i (hi : i < ps.length),
          ¬ HasEarlierOccurrence (h ++ (ps.take i).flatten) ps[i]) ∧
        IsSelfRefNovelLZFrom (h ++ ps.flatten) qs
  | h, [], qs => by simp [IsSelfRefNovelLZFrom]
  | h, u :: ps, qs => by
    simp only [List.cons_append, IsSelfRefNovelLZFrom, List.flatten_cons, ← List.append_assoc]
    rw [isSelfRefNovelLZFrom_append (h ++ u) ps qs]
    constructor
    · rintro ⟨hu, hdrop, hnov, hps, hnr, hqs⟩
      refine ⟨⟨hu, hdrop, fun hpsne ↦ hnov (by simp [hpsne]), hps⟩, fun hqsne i hi ↦ ?_, hqs⟩
      cases i with
      | zero => simpa using hnov (by simp [hqsne])
      | succ i =>
        have h' := hnr hqsne i (by simp at hi; omega)
        simpa [List.take_succ_cons, List.flatten_cons, List.append_assoc] using h'
    · rintro ⟨⟨hu, hdrop, hnov, hps⟩, hnr, hqs⟩
      refine ⟨hu, hdrop, fun hne ↦ ?_, hps, fun hqsne i hi ↦ ?_, hqs⟩
      · rcases eq_or_ne qs [] with rfl | hqsne
        · exact hnov (by simpa using hne)
        · have h0 := hnr hqsne 0 (Nat.zero_lt_succ _)
          simp only [List.take_zero, List.flatten_nil, List.append_nil,
            List.getElem_cons_zero] at h0
          exact h0
      · have h' := hnr hqsne (i + 1) (by simp; omega)
        simpa [List.take_succ_cons, List.flatten_cons, List.append_assoc] using h'

/-- Uniqueness of the self-referencing, novel Lempel–Ziv factorization (`main.tex:165-183`). -/
theorem isSelfRefNovelLZFrom_unique :
    ∀ (h : List α) (ps qs : List (List α)),
      ps.flatten = qs.flatten →
      IsSelfRefNovelLZFrom h ps →
      IsSelfRefNovelLZFrom h qs →
      ps = qs
  | _, [], [], _, _, _ => rfl
  | _, [], v :: _, hflat, _, ⟨hv, _, _, _⟩ => by
    simp only [List.flatten_nil, List.flatten_cons] at hflat
    exact absurd (List.append_eq_nil_iff.mp hflat.symm).1 hv
  | _, u :: _, [], hflat, ⟨hu, _, _, _⟩, _ => by
    simp only [List.flatten_nil, List.flatten_cons] at hflat
    exact absurd (List.append_eq_nil_iff.mp hflat).1 hu
  | h, u :: ps, v :: qs, hflat, ⟨hu, hudrop, hunov, hps⟩, ⟨hv, hvdrop, hvnov, hqs⟩ => by
    simp only [List.flatten_cons] at hflat
    have huv : u = v := by
      rcases lt_trichotomy u.length v.length with hlt | heq | hgt
      · have hu_pre_v : u <+: v := by
          have h1 : u <+: v ++ qs.flatten := ⟨ps.flatten, hflat⟩
          have h2 : v <+: v ++ qs.flatten := List.prefix_append _ _
          exact List.prefix_of_prefix_length_le h1 h2 hlt.le
        have hu_pre_drop : u <+: v.dropLast := by
          have h1 : v.dropLast <+: v := List.dropLast_prefix v
          exact List.prefix_of_prefix_length_le hu_pre_v h1
            (by rw [List.length_dropLast]; omega)
        have hu_rep : HasEarlierOccurrence h u := hvdrop.of_prefix hu_pre_drop
        have hps_ne : ps ≠ [] := by
          intro h0
          rw [h0, List.flatten_nil, List.append_nil] at hflat
          have := congrArg List.length hflat
          simp at this
          omega
        exact absurd hu_rep (hunov hps_ne)
      · exact (List.append_inj hflat heq).1
      · have hv_pre_u : v <+: u := by
          have h1 : v <+: u ++ ps.flatten := ⟨qs.flatten, hflat.symm⟩
          have h2 : u <+: u ++ ps.flatten := List.prefix_append _ _
          exact List.prefix_of_prefix_length_le h1 h2 hgt.le
        have hv_pre_drop : v <+: u.dropLast := by
          have h1 : u.dropLast <+: u := List.dropLast_prefix u
          exact List.prefix_of_prefix_length_le hv_pre_u h1
            (by rw [List.length_dropLast]; omega)
        have hv_rep : HasEarlierOccurrence h v := hudrop.of_prefix hv_pre_drop
        have hqs_ne : qs ≠ [] := by
          intro h0
          rw [h0, List.flatten_nil, List.append_nil] at hflat
          have := congrArg List.length hflat
          simp at this
          omega
        exact absurd hv_rep (hvnov hqs_ne)
    subst huv
    congr 1
    exact isSelfRefNovelLZFrom_unique (h ++ u) ps qs (List.append_cancel_left hflat) hps hqs

/-- The self-referencing, novel Lempel–Ziv factorization of `T` is unique. -/
theorem isSelfRefNovelLZ_unique {T : List α} {ps qs : List (List α)}
    (hp : IsSelfRefNovelLZ T ps) (hq : IsSelfRefNovelLZ T qs) : ps = qs :=
  isSelfRefNovelLZFrom_unique [] ps qs (hp.1.trans hq.1.symm) hp.2 hq.2

section DecidableLZ

variable [DecidableEq α]

/-- Accumulator `(completedNovelPhrases, currentStart)` tracking the novel LZ phrases as `Lazy`
scans `T` from left to right. -/
@[expose] def lazyStringPhrasesAux (T : List α) : ℕ → List (List α) × ℕ
  | 0 => ([], 0)
  | m + 1 =>
    let st := lazyStringPhrasesAux T m
    if m < T.length then
      let w := subword T st.2 (m + 1 - st.2)
      if w <:+: T.take m then st
      else (st.1 ++ [w], m + 1)
    else st

/-- The Lempel–Ziv phrases induced by `Lazy` on `T`: every completed novel phrase ending at a
`Lazy` marking, followed by the final unmarked suffix if nonempty (`main.tex:262-269`). -/
@[expose] def lazyStringPhrases (T : List α) : List (List α) :=
  let st := lazyStringPhrasesAux T T.length
  if st.2 < T.length then st.1 ++ [subword T st.2 (T.length - st.2)] else st.1

private theorem lazyStringPhrasesAux_inv (T : List α) :
    ∀ m ≤ T.length,
      let st := lazyStringPhrasesAux T m
      st.2 = (match (lazyStringState T m).2 with | none => 0 | some j => j + 1) ∧
      st.1.length = (lazyStringState T m).1.card ∧
      st.2 ≤ m ∧
      st.1.flatten = T.take st.2 ∧
      IsSelfRefNovelLZFrom [] st.1 ∧
      (∀ i (hi : i < st.1.length),
        ¬ HasEarlierOccurrence (st.1.take i).flatten st.1[i]) ∧
      HasEarlierOccurrence (T.take st.2) (subword T st.2 (m - st.2)) := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨rfl, rfl, le_rfl, rfl, trivial, fun _ hi ↦ absurd hi (Nat.not_lt_zero _), ?_⟩
    simpa [lazyStringPhrasesAux] using hasEarlierOccurrence_nil (α := α) []
  | succ m ih =>
    obtain ⟨hstart, hcard, hle, hflat, hlz, hnonrep, hrep⟩ := ih (by omega)
    have hmT : m < T.length := by omega
    have hinv_m := lazyStringState_inv T m
    set s := (lazyStringPhrasesAux T m).2
    set ps := (lazyStringPhrasesAux T m).1
    set w := subword T s (m + 1 - s)
    have hw_len : w.length = m + 1 - s := subword_length (by omega)
    have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    have htake_eq : T.take s ++ w = T.take (m + 1) :=
      (take_eq_take_append_subword T (by omega)).symm
    have htake_len : (T.take s).length = s := List.length_take_of_le (by omega)
    have hstepP : lazyStringPhrasesAux T (m + 1) =
        if w <:+: T.take m then (ps, s) else (ps ++ [w], m + 1) := by
      simp [lazyStringPhrasesAux, hmT, ps, s, w]
    have hstepS : lazyStringState T (m + 1) =
        if w <:+: T.take m then lazyStringState T m
        else (insert m (lazyStringState T m).1, some m) := by
      rw [lazyStringState_succ]
      simp only [hmT, ↓reduceIte]
      cases h2 : (lazyStringState T m).2 with
      | none =>
        rw [h2] at hstart
        simp only [hstart, w]
      | some j =>
        rw [h2] at hstart
        simp only [hstart, w]
    dsimp only
    rw [hstepP, hstepS]
    by_cases hinf : w <:+: T.take m
    · simp only [hinf, ↓reduceIte]
      refine ⟨hstart, hcard, by omega, hflat, hlz, hnonrep, ?_⟩
      right
      rw [htake_eq, htake_len, hw_len, show s + (m + 1 - s) - 1 = m by omega,
        List.take_take, Nat.min_eq_left (Nat.le_succ m)]
      exact hinf
    · simp only [hinf, ↓reduceIte]
      have hm_not : m ∉ (lazyStringState T m).1 := fun h ↦
        Nat.lt_irrefl m (hinv_m.1 m h).1
      have hw_dropLast : w.dropLast = subword T s (m - s) := by
        rw [List.dropLast_eq_take, hw_len, show m + 1 - s - 1 = m - s by omega]
        exact subword_take_le T s (by omega)
      have hrep_drop : HasEarlierOccurrence (T.take s) w.dropLast := by
        rw [hw_dropLast]; exact hrep
      have hnot_rep : ¬ HasEarlierOccurrence (T.take s) w := by
        rintro (h0 | hinf')
        · exact hw_ne h0
        · rw [htake_eq, htake_len, hw_len, show s + (m + 1 - s) - 1 = m by omega,
            List.take_take, Nat.min_eq_left (Nat.le_succ m)] at hinf'
          exact hinf hinf'
      refine ⟨trivial, ?_, le_rfl, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, List.length_singleton, hcard, Finset.card_insert_of_notMem hm_not]
      · rw [List.flatten_append, List.flatten_singleton, hflat, htake_eq]
      · rw [isSelfRefNovelLZFrom_append, List.nil_append, hflat]
        refine ⟨hlz, fun _ i hi ↦ by simpa using hnonrep i hi, ?_⟩
        exact ⟨hw_ne, hrep_drop, fun h0 ↦ absurd rfl h0, trivial⟩
      · intro i hi
        rw [List.length_append, List.length_singleton] at hi
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · rw [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt]
          exact hnonrep i hlt
        · rw [List.take_left, List.getElem_append_right le_rfl]
          simpa [hflat] using hnot_rep
      · simpa using hasEarlierOccurrence_nil (α := α) (T.take (m + 1))

/-- **Theorem `theorem:lzonline` (`main.tex:262-269`)**: `lazyStringPhrases T` is the (unique)
self-referencing, novel Lempel–Ziv factorization of `T`. -/
theorem isSelfRefNovelLZ_lazyStringPhrases (T : List α) :
    IsSelfRefNovelLZ T (lazyStringPhrases T) := by
  obtain ⟨_, _, hle, hflat, hlz, hnonrep, hrep⟩ := lazyStringPhrasesAux_inv T T.length le_rfl
  set st := lazyStringPhrasesAux T T.length
  unfold lazyStringPhrases
  change IsSelfRefNovelLZ T
    (if st.2 < T.length then st.1 ++ [subword T st.2 (T.length - st.2)] else st.1)
  by_cases hlt : st.2 < T.length
  · simp only [hlt, ↓reduceIte]
    set u := subword T st.2 (T.length - st.2)
    have hu_len : u.length = T.length - st.2 := subword_length (by omega)
    have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hflat_all : (st.1 ++ [u]).flatten = T := by
      rw [List.flatten_append, List.flatten_singleton, hflat]
      have h1 : T.take st.2 ++ subword T st.2 (T.length - st.2) = T.take T.length :=
        (take_eq_take_append_subword T hlt.le).symm
      simpa using h1
    refine ⟨hflat_all, ?_⟩
    rw [isSelfRefNovelLZFrom_append, List.nil_append, hflat]
    exact ⟨hlz, fun _ i hi ↦ by simpa using hnonrep i hi,
      ⟨hu_ne, hrep.of_prefix (List.dropLast_prefix u), fun h0 ↦ absurd rfl h0, trivial⟩⟩
  · simp only [hlt, ↓reduceIte]
    have heq : st.2 = T.length := by omega
    exact ⟨by rw [hflat, heq, List.take_length], hlz⟩

/-- **Theorem `theorem:lzonline` (`main.tex:262-269`), exact size relation**: for the unique
self-referencing, novel Lempel–Ziv factorization `ps` of `T`, `|Lazy(T)| ≤ |ps| ≤ |Lazy(T)| + 1`,
with equality `|Lazy(T)| = |ps|` when the final phrase is novel (or `T = []`). -/
theorem card_lazyStringAttractor_le_of_isSelfRefNovelLZ {T : List α} {ps : List (List α)}
    (hps : IsSelfRefNovelLZ T ps) :
    (lazyStringAttractor T).card ≤ ps.length ∧ ps.length ≤ (lazyStringAttractor T).card + 1 := by
  have heq : ps = lazyStringPhrases T :=
    isSelfRefNovelLZ_unique hps (isSelfRefNovelLZ_lazyStringPhrases T)
  subst heq
  obtain ⟨_, hcard, _, _, _, _, _⟩ := lazyStringPhrasesAux_inv T T.length le_rfl
  rw [lazyStringPhrases, lazyStringAttractor_eq_state, ← hcard]
  split_ifs
  · simp
  · omega

end DecidableLZ

end LempelZivEquivalence

section UnrestrictedCompetitiveness

variable {α : Type*} [DecidableEq α]

private theorem dyadic_bucket_bound (T : List α) {Γ : Finset ℕ} (hΓ : IsStringAttractor T Γ)
    (t : ℕ) :
    let start : ℕ → ℕ := fun m ↦ match (lazyStringState T m).2 with
      | none => 0
      | some j => j + 1
    let W := (lazyStringAttractor T).filter (fun m ↦ 2 ^ t ≤ m + 1 - start m ∧
      m + 1 - start m < 2 ^ (t + 1))
    W.card ≤ 3 * Γ.card + 3 := by
  intro start W
  let WLeft := W.filter (fun m ↦ m + 1 < 3 * 2 ^ t)
  let WRight := W.filter (fun m ↦ T.length < m + 2 ^ t)
  let WMid := W.filter (fun m ↦ 3 * 2 ^ t ≤ m + 1 ∧ m + 2 ^ t ≤ T.length)
  have hcov : W ⊆ WLeft ∪ (WRight ∪ WMid) := by
    intro m hm
    by_cases h1 : m + 1 < 3 * 2 ^ t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h1⟩)
    · by_cases h2 : T.length < m + 2 ^ t
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hm, by omega, by omega⟩))
  have hgap : ∀ m₁ ∈ lazyStringAttractor T, ∀ m₂ ∈ lazyStringAttractor T, m₁ < m₂ →
      m₁ < start m₂ := by
    intro m₁ hm₁ m₂ hm₂ hlt
    have hm₂_lt : m₂ < T.length := ((lazyStringState_inv T T.length).1 m₂ hm₂).2
    have hnov₂ := lazyStringState_mem_novel hm₂_lt hm₂
    have hm₁_prev : m₁ ∈ (lazyStringState T m₂).1 := by
      rw [← lazyStringState_filter_lt T hm₂_lt.le]
      exact Finset.mem_filter.mpr ⟨hm₁, hlt⟩
    exact hnov₂.2.2.1 m₁ hm₁_prev
  have hLeft : WLeft.card ≤ 2 := by
    have hdisj : (WLeft : Set ℕ).PairwiseDisjoint (fun m ↦ Finset.Icc (start m) m) := by
      intro m₁ hm₁ m₂ hm₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_Icc] at hx₁ hx₂
      have hm₁_mem : m₁ ∈ lazyStringAttractor T :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hm₁).1).1
      have hm₂_mem : m₂ ∈ lazyStringAttractor T :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hm₂).1).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hgap m₁ hm₁_mem m₂ hm₂_mem hlt; omega
      · have := hgap m₂ hm₂_mem m₁ hm₁_mem hgt; omega
    have hsub : WLeft.biUnion (fun m ↦ Finset.Icc (start m) m) ⊆ Finset.range (3 * 2 ^ t - 1) := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨m, hm, hxm⟩ := hx
      have hm_lt : m + 1 < 3 * 2 ^ t := (Finset.mem_filter.mp hm).2
      rw [Finset.mem_Icc] at hxm
      rw [Finset.mem_range]
      omega
    have hsum_ge : WLeft.card * 2 ^ t ≤
        (WLeft.biUnion (fun m ↦ Finset.Icc (start m) m)).card := by
      rw [Finset.card_biUnion hdisj]
      calc
        WLeft.card * 2 ^ t = ∑ _ ∈ WLeft, 2 ^ t := by simp
        _ ≤ ∑ m ∈ WLeft, (Finset.Icc (start m) m).card := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hmW : m ∈ W := (Finset.mem_filter.mp hm).1
          have hlen : 2 ^ t ≤ m + 1 - start m := (Finset.mem_filter.mp hmW).2.1
          have hm_mem : m ∈ lazyStringAttractor T := (Finset.mem_filter.mp hmW).1
          have hm_lt : m < T.length := ((lazyStringState_inv T T.length).1 m hm_mem).2
          have hstart_le : start m ≤ m := (lazyStringState_mem_novel hm_lt hm_mem).2.1
          rw [Nat.card_Icc]
          omega
    have hcard_le : (WLeft.biUnion (fun m ↦ Finset.Icc (start m) m)).card ≤ 3 * 2 ^ t - 1 := by
      simpa using Finset.card_le_card hsub
    have h2pos : 0 < 2 ^ t := Nat.two_pow_pos t
    have hmul : WLeft.card * 2 ^ t < 3 * 2 ^ t := by omega
    have hlt3 : WLeft.card < 3 := (Nat.mul_lt_mul_right h2pos).mp hmul
    omega
  have hRight : WRight.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
    by_contra hne
    have h1W : m₁ ∈ W := (Finset.mem_filter.mp hm₁).1
    have h2W : m₂ ∈ W := (Finset.mem_filter.mp hm₂).1
    have h1L : m₁ ∈ lazyStringAttractor T := (Finset.mem_filter.mp h1W).1
    have h2L : m₂ ∈ lazyStringAttractor T := (Finset.mem_filter.mp h2W).1
    have h1_ltT : m₁ < T.length := ((lazyStringState_inv T T.length).1 m₁ h1L).2
    have h2_ltT : m₂ < T.length := ((lazyStringState_inv T T.length).1 m₂ h2L).2
    have h1R : T.length < m₁ + 2 ^ t := (Finset.mem_filter.mp hm₁).2
    have h2R : T.length < m₂ + 2 ^ t := (Finset.mem_filter.mp hm₂).2
    have h1len : 2 ^ t ≤ m₁ + 1 - start m₁ := (Finset.mem_filter.mp h1W).2.1
    have h2len : 2 ^ t ≤ m₂ + 1 - start m₂ := (Finset.mem_filter.mp h2W).2.1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hgap m₁ h1L m₂ h2L hlt; omega
    · have := hgap m₂ h2L m₁ h1L hgt; omega
  have hMid : WMid.card ≤ 3 * Γ.card := by
    let L := 3 * 2 ^ t
    have hLpos : 1 ≤ L := by have := Nat.two_pow_pos t; omega
    let S := WMid ×ˢ Finset.range (2 ^ t)
    let f : ℕ × ℕ → List α := fun ms ↦ subword T (ms.1 + ms.2 + 1 - L) L
    have hmaps : ∀ ms ∈ S, f ms ∈ distinctSubwords L T := by
      intro ms hms
      obtain ⟨hm, hs⟩ := Finset.mem_product.mp hms
      have hm_bnds := (Finset.mem_filter.mp hm).2
      have hs_lt : ms.2 < 2 ^ t := Finset.mem_range.mp hs
      rw [mem_distinctSubwords_iff]
      exact ⟨subword_length (by omega), subword_isInfix T _ L⟩
    have hinj : Set.InjOn f S := by
      intro p₁ hp₁ p₂ hp₂ hEq
      obtain ⟨hm₁, hs₁⟩ := Finset.mem_product.mp hp₁
      obtain ⟨hm₂, hs₂⟩ := Finset.mem_product.mp hp₂
      have hm₁W := (Finset.mem_filter.mp hm₁).1
      have hm₂W := (Finset.mem_filter.mp hm₂).1
      have hm₁L := (Finset.mem_filter.mp hm₁W).1
      have hm₂L := (Finset.mem_filter.mp hm₂W).1
      have hs₁_lt : p₁.2 < 2 ^ t := Finset.mem_range.mp hs₁
      have hs₂_lt : p₂.2 < 2 ^ t := Finset.mem_range.mp hs₂
      have hlen₁ := (Finset.mem_filter.mp hm₁W).2
      have hlen₂ := (Finset.mem_filter.mp hm₂W).2
      have hcontra : ∀ (m₁ s₁ m₂ s₂ : ℕ),
          m₁ ∈ WMid → s₁ < 2 ^ t → m₂ ∈ WMid → s₂ < 2 ^ t →
          m₁ + s₁ < m₂ + s₂ →
          subword T (m₁ + s₁ + 1 - L) L = subword T (m₂ + s₂ + 1 - L) L → False := by
        intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ he_lt hsubEq
        have ha₁_bnds := (Finset.mem_filter.mp ha₁).2
        have ha₂_bnds := (Finset.mem_filter.mp ha₂).2
        have ha₂W := (Finset.mem_filter.mp ha₂).1
        have ha₂L := (Finset.mem_filter.mp ha₂W).1
        have ha₂_len := (Finset.mem_filter.mp ha₂W).2
        have ha₂_ltT : a₂ < T.length := ((lazyStringState_inv T T.length).1 a₂ ha₂L).2
        have hnov₂ := lazyStringState_mem_novel ha₂_ltT ha₂L
        set ℓ := a₂ + 1 - start a₂
        have hℓ_lt : ℓ < 2 ^ (t + 1) := ha₂_len.2
        have h2pow : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
        have hslice₂ := subword_eq_subword_of_eq (T := T) (i := a₂ + b₂ + 1 - L) (l := L)
          (a := L - b₂ - ℓ) (b := ℓ) (by omega) (by omega)
        have hslice₁ := subword_eq_subword_of_eq (T := T) (i := a₁ + b₁ + 1 - L) (l := L)
          (a := L - b₂ - ℓ) (b := ℓ) (by omega) (by omega)
        have hidx₂ : a₂ + b₂ + 1 - L + (L - b₂ - ℓ) = start a₂ := by
          have := hnov₂.2.1; omega
        rw [hidx₂] at hslice₂
        have hw_eq : subword T (a₁ + b₁ + 1 - L + (L - b₂ - ℓ)) ℓ = subword T (start a₂) ℓ := by
          rw [← hslice₁, hsubEq, hslice₂]
        have hocc_early : IsOccurrence T (subword T (start a₂) ℓ)
            (a₁ + b₁ + 1 - L + (L - b₂ - ℓ)) := by
          rw [← hw_eq]
          exact isOccurrence_subword (by omega)
        have hend_lt : a₁ + b₁ + 1 - L + (L - b₂ - ℓ) + (subword T (start a₂) ℓ).length ≤ a₂ := by
          rw [subword_length (by omega)]; omega
        exact hnov₂.2.2.2 (hocc_early.take hend_lt).isInfix
      by_contra hne
      have he_ne : p₁.1 + p₁.2 ≠ p₂.1 + p₂.2 := by
        rcases eq_or_ne p₁.1 p₂.1 with hm_eq | hm_ne
        · intro heq; exact hne (Prod.ext hm_eq (by omega))
        · rcases lt_or_gt_of_ne hm_ne with hlt | hgt
          · have := hgap p₁.1 hm₁L p₂.1 hm₂L hlt; omega
          · have := hgap p₂.1 hm₂L p₁.1 hm₁L hgt; omega
      rcases lt_or_gt_of_ne he_ne with hlt | hgt
      · exact hcontra p₁.1 p₁.2 p₂.1 p₂.2 hm₁ hs₁_lt hm₂ hs₂_lt hlt hEq
      · exact hcontra p₂.1 p₂.2 p₁.1 p₁.2 hm₂ hs₂_lt hm₁ hs₁_lt hgt hEq.symm
    have hcard_S : WMid.card * 2 ^ t ≤ (distinctSubwords L T).card := by
      have h1 : (S.image f).card ≤ (distinctSubwords L T).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      rw [Finset.card_image_of_injOn hinj] at h1
      simpa [S, Finset.card_product] using h1
    by_cases hLT : L ≤ T.length
    · have hrel : (distinctSubwords L T).card ≤ L * Γ.card :=
        card_distinctSubwords_le_mul_card_of_isSharpKAttractor hLpos
          ((isStringAttractor_iff_isKAttractor.mp hΓ).toSharp hLT)
      have hmul : WMid.card * 2 ^ t ≤ (3 * Γ.card) * 2 ^ t := by
        have : L * Γ.card = (3 * Γ.card) * 2 ^ t := by simp only [L]; ring
        omega
      exact Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos t)
    · have hemp : WMid = ∅ := by
        ext m
        simp only [WMid, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hmW hge
        have hmL := (Finset.mem_filter.mp hmW).1
        have hm_lt := ((lazyStringState_inv T T.length).1 m hmL).2
        omega
      simp [hemp]
  calc
    W.card ≤ (WLeft ∪ (WRight ∪ WMid)).card := Finset.card_le_card hcov
    _ ≤ WLeft.card + (WRight ∪ WMid).card := Finset.card_union_le _ _
    _ ≤ WLeft.card + (WRight.card + WMid.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ 2 + (1 + 3 * Γ.card) := by omega
    _ = 3 * Γ.card + 3 := by omega

/-- **Theorem `theorem:strcomp` (`main.tex:529-531`)**, sharper Kociumaka–Navarro–Prezza form
proved unconditionally under standard Lean axioms:
`|Lazy(T)| ≤ (6 · ⌊log₂(|T| / γ*)⌋ + 7) · γ*`. -/
theorem card_lazyStringAttractor_le_log_div_opt (T : List α) (hT : T ≠ []) :
    (lazyStringAttractor T).card ≤
      (6 * Nat.log 2 (T.length / minStringAttractorSize T) + 7) * minStringAttractorSize T := by
  obtain ⟨Γ, hΓ, hΓ_card⟩ := exists_minStringAttractor T
  have hγ_pos : 1 ≤ Γ.card := by
    rw [hΓ_card]; exact one_le_minStringAttractorSize hT
  rw [← hΓ_card]
  let start : ℕ → ℕ := fun m ↦ match (lazyStringState T m).2 with
    | none => 0
    | some j => j + 1
  set B := T.length / Γ.card with hB_def
  let Small := (lazyStringAttractor T).filter (fun m ↦ m + 1 - start m ≤ B)
  let Large := (lazyStringAttractor T).filter (fun m ↦ B < m + 1 - start m)
  have hsplit : (lazyStringAttractor T).card = Small.card + Large.card := by
    have hdisj : Disjoint Small Large := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : Small ∪ Large = lazyStringAttractor T := by
      ext m
      simp only [Small, Large, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hle : m + 1 - start m ≤ B
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, by omega⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hgap : ∀ m₁ ∈ lazyStringAttractor T, ∀ m₂ ∈ lazyStringAttractor T, m₁ < m₂ →
      m₁ < start m₂ := by
    intro m₁ hm₁ m₂ hm₂ hlt
    have hm₂_lt : m₂ < T.length := ((lazyStringState_inv T T.length).1 m₂ hm₂).2
    have hnov₂ := lazyStringState_mem_novel hm₂_lt hm₂
    have hm₁_prev : m₁ ∈ (lazyStringState T m₂).1 := by
      rw [← lazyStringState_filter_lt T hm₂_lt.le]
      exact Finset.mem_filter.mpr ⟨hm₁, hlt⟩
    exact hnov₂.2.2.1 m₁ hm₁_prev
  have hLarge : Large.card ≤ Γ.card := by
    have hdisj : (Large : Set ℕ).PairwiseDisjoint (fun m ↦ Finset.Icc (start m) m) := by
      intro m₁ hm₁ m₂ hm₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_Icc] at hx₁ hx₂
      have h1 := (Finset.mem_filter.mp hm₁).1
      have h2 := (Finset.mem_filter.mp hm₂).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hgap m₁ h1 m₂ h2 hlt; omega
      · have := hgap m₂ h2 m₁ h1 hgt; omega
    have hsub : Large.biUnion (fun m ↦ Finset.Icc (start m) m) ⊆ Finset.range T.length := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨m, hm, hxm⟩ := hx
      have hm_lt : m < T.length := ((lazyStringState_inv T T.length).1 m
        (Finset.mem_filter.mp hm).1).2
      rw [Finset.mem_Icc] at hxm
      rw [Finset.mem_range]
      omega
    have hsum_ge :
        Large.card * (B + 1) ≤ (Large.biUnion (fun m ↦ Finset.Icc (start m) m)).card := by
      rw [Finset.card_biUnion hdisj]
      calc
        Large.card * (B + 1) = ∑ _ ∈ Large, (B + 1) := by simp
        _ ≤ ∑ m ∈ Large, (Finset.Icc (start m) m).card := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hbig : B < m + 1 - start m := (Finset.mem_filter.mp hm).2
          have hmL := (Finset.mem_filter.mp hm).1
          have hm_lt : m < T.length := ((lazyStringState_inv T T.length).1 m hmL).2
          have hst := (lazyStringState_mem_novel hm_lt hmL).2.1
          rw [Nat.card_Icc]
          omega
    have hcard_le : (Large.biUnion (fun m ↦ Finset.Icc (start m) m)).card ≤ T.length := by
      simpa using Finset.card_le_card hsub
    have hdiv_lt : T.length < (B + 1) * Γ.card := by
      have hmod := Nat.div_add_mod T.length Γ.card
      have hmod_lt : T.length % Γ.card < Γ.card := Nat.mod_lt _ hγ_pos
      have hmulB : (B + 1) * Γ.card = Γ.card * B + Γ.card := by ring
      rw [← hB_def] at hmod
      omega
    have hmul_lt : Large.card * (B + 1) < Γ.card * (B + 1) := by
      have : Γ.card * (B + 1) = (B + 1) * Γ.card := Nat.mul_comm _ _
      omega
    exact ((Nat.mul_lt_mul_right (Nat.succ_pos B)).mp hmul_lt).le
  have hSmall : Small.card ≤ (6 * Nat.log 2 B + 6) * Γ.card := by
    let bucket : ℕ → Finset ℕ := fun t ↦
      (lazyStringAttractor T).filter (fun m ↦ 2 ^ t ≤ m + 1 - start m ∧
        m + 1 - start m < 2 ^ (t + 1))
    have hsub : Small ⊆ (Finset.range (Nat.log 2 B + 1)).biUnion bucket := by
      intro m hm
      obtain ⟨hmL, hleB⟩ := Finset.mem_filter.mp hm
      have hm_lt : m < T.length := ((lazyStringState_inv T T.length).1 m hmL).2
      have hst : start m ≤ m := (lazyStringState_mem_novel hm_lt hmL).2.1
      have hlen_pos : 1 ≤ m + 1 - start m := by omega
      rw [Finset.mem_biUnion]
      refine ⟨Nat.log 2 (m + 1 - start m), Finset.mem_range.mpr ?_,
        Finset.mem_filter.mpr ⟨hmL, ?_, ?_⟩⟩
      · exact Nat.lt_succ_of_le (Nat.log_mono_right hleB)
      · exact Nat.pow_log_le_self 2 (by omega)
      · exact Nat.lt_pow_succ_log_self (by decide) _
    calc
      Small.card ≤ ((Finset.range (Nat.log 2 B + 1)).biUnion bucket).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ t ∈ Finset.range (Nat.log 2 B + 1), (bucket t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ Finset.range (Nat.log 2 B + 1), (6 * Γ.card) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have hb := dyadic_bucket_bound T hΓ t
        change (bucket t).card ≤ 3 * Γ.card + 3 at hb
        omega
      _ = (Nat.log 2 B + 1) * (6 * Γ.card) := by simp
      _ = (6 * Nat.log 2 B + 6) * Γ.card := by ring
  have hcomb : Small.card + Large.card ≤ (6 * Nat.log 2 B + 7) * Γ.card := by
    have : (6 * Nat.log 2 B + 7) * Γ.card = (6 * Nat.log 2 B + 6) * Γ.card + Γ.card := by ring
    omega
  rw [hsplit]
  exact hcomb

/-- **Theorem `theorem:strcomp` (`main.tex:529-531`)**, integer `Nat.log` form:
for every nonempty string `T`, `|Lazy(T)| ≤ (6 · ⌊log₂ |T|⌋ + 7) · γ*(T)`. -/
theorem card_lazyStringAttractor_le_log (T : List α) (hT : T ≠ []) :
    (lazyStringAttractor T).card ≤
      (6 * Nat.log 2 T.length + 7) * minStringAttractorSize T := by
  have h := card_lazyStringAttractor_le_log_div_opt T hT
  have hlog : Nat.log 2 (T.length / minStringAttractorSize T) ≤ Nat.log 2 T.length :=
    Nat.log_mono_right (Nat.div_le_self _ _)
  exact h.trans (Nat.mul_le_mul_right _ (by omega))

/-- **Theorem `theorem:strcomp` (`main.tex:529-531`)**, real `O(log n)`-competitiveness form:
there is a universal constant `C > 0` (`C = 13 / Real.log 2`) such that for every string `T` of
length `n ≥ 2`, `|Lazy(T)| ≤ C · log(n) · γ*(T)`. -/
theorem card_lazyStringAttractor_le_real_log :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : List α), 2 ≤ T.length →
      ((lazyStringAttractor T).card : ℝ) ≤
        C * Real.log (T.length : ℝ) * (minStringAttractorSize T : ℝ) := by
  refine ⟨13 / Real.log 2, div_pos (by norm_num) (Real.log_pos (by norm_num)), fun T hT2 ↦ ?_⟩
  have hTne : T ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hnat : ((lazyStringAttractor T).card : ℝ) ≤
      ((6 * Nat.log 2 T.length + 7 : ℕ) : ℝ) * (minStringAttractorSize T : ℝ) := by
    exact_mod_cast card_lazyStringAttractor_le_log T hTne
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge_one : (1 : ℝ) ≤ (Nat.log 2 T.length : ℝ) := by
    have : 1 ≤ Nat.log 2 T.length := by
      rw [Nat.le_log_iff_pow_le (by decide) (by omega)]
      simpa using hT2
    exact_mod_cast this
  have hpow_le : ((2 : ℝ) ^ Nat.log 2 T.length) ≤ (T.length : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : T.length ≠ 0)
  have hlog_le : (Nat.log 2 T.length : ℝ) * Real.log 2 ≤ Real.log (T.length : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hpow_le
    rwa [Real.log_pow] at h1
  have hnatlog_le : (Nat.log 2 T.length : ℝ) ≤ Real.log (T.length : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr hlog_le
  have hlog_div_ge : (1 : ℝ) ≤ Real.log (T.length : ℝ) / Real.log 2 :=
    hlog_ge_one.trans hnatlog_le
  have hcoeff : ((6 * Nat.log 2 T.length + 7 : ℕ) : ℝ) ≤
      (13 / Real.log 2) * Real.log (T.length : ℝ) := by
    push_cast
    have hrew : (13 / Real.log 2) * Real.log (T.length : ℝ) =
        13 * (Real.log (T.length : ℝ) / Real.log 2) := by ring
    rw [hrew]
    linarith
  calc
    ((lazyStringAttractor T).card : ℝ)
        ≤ ((6 * Nat.log 2 T.length + 7 : ℕ) : ℝ) * (minStringAttractorSize T : ℝ) := hnat
    _ ≤ (13 / Real.log 2) * Real.log (T.length : ℝ) * (minStringAttractorSize T : ℝ) := by
      gcongr

end UnrestrictedCompetitiveness

end Papers.arxiv_2407_15599
