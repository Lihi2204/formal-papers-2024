module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashob Kumar Roy, Md Hasibul Haque Moon, Md
   Mahmudur Rahman, Chowdhury Farhan Ahmed, Carson K. Leung, "Mining Sequential Patterns in
   Uncertain Databases Using Hierarchical Index Structure", arXiv:2404.01347,
   https://arxiv.org/abs/2404.01347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Defs
public import Papers.arxiv_2404_01347.Database
public import Papers.arxiv_2404_01347.Defs
public import Papers.arxiv_2404_01347.Projection
public import Papers.arxiv_2404_01347.UpperBounds
public import Papers.arxiv_2404_01347.USeqTrie

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# `FUSP` and `InUSP`: Static and Incremental Uncertain Sequential Pattern Mining

Formalization of Section 3.2 (`FUSP`, `main.tex:387-400`) and Section 3.3 (`InUSP`,
`main.tex:403-425`) of Roy et al. (`arXiv:2404.01347`).

## Main definitions

- `preprocessSeq`, `preprocessDB`: Section 3.2 Step 1 suffix-maximum preprocessing of uncertain
  sequences (`main.tex:394-395`).
- `maxTotalItems`, `canonicalNextSteps`, `fuspCandidates`, `fuspCandidateTrie`,
  `fuspVerifiedTrie`, `fusp`: the `FUSP` PrefixSpan-like pattern-growth mining algorithm with
  `wExpSup^{cap}` pruning, `USeq-Trie` candidate storage, and exact `SupCalc` verification
  (`main.tex:387-400`).
- `semiMinWES`, `localMinWES`, `InUSPState`, `InUSPValid`, `inUSPInit`, `inUSPStep`,
  `sfsOnlyStep`, `InUSPDominates`: the `InUSP` incremental mining algorithm maintaining `FS`,
  `SFS`, and `PFS` with local mining `LFS` on each increment `ΔDB`, alongside the `SFS`-only
  baseline (`WIncSpan'`).

## Main results

- `preprocessSeq_items_eq`, `preprocessSeq_prob_ge`, `preprocessSeq_first_eq_suffixMax`:
  soundness of suffix-maximum preprocessing.
- `fusp_sound_and_complete`: exact soundness (zero false positives) and completeness (zero false
  negatives) of `FUSP` under nonnegative item weights and positive threshold.
- `inUSPInit_valid`, `inUSPInit_exact`, `inUSPStep_valid`, `inUSPStep_zero_false_positives`,
  `inUSPStep_exact_survivor`, `inUSPStep_partition`: invariants, exactness on continuous
  survivors, zero false positives, and disjoint `FS`/`SFS`/`PFS` partitioning of `InUSP`.
- `inUSPStep_dominates_sfsOnly`, `inUSP_strictly_captures_emerging_pattern`: dominance of `InUSP`
  over `SFS`-only incremental mining and a concrete 2-increment witness where `PFS` captures an
  emerging globally frequent pattern missed by `SFS`-only mining (`main.tex:405-408, 585`).
-/

public section

namespace Papers.arxiv_2404_01347

universe u

/-! ### Section 3.2 Step 1: Suffix-Maximum Sequence Preprocessing (`main.tex:394-395`) -/

section Preprocess

variable {ι : Type u}

/-- Maximum existential probability of item `i` across events at index `≥ t` in `S`. -/
public noncomputable def suffixMaxProb (S : UncertainSeq ι) (t : ℕ) (i : ι) : ℝ :=
  listMaxReal ((S.events.drop t).map (fun e ↦ e.prob i))

/-- `suffixMaxProb` is nonnegative. -/
public theorem suffixMaxProb_nonneg (S : UncertainSeq ι) (t : ℕ) (i : ι) :
    0 ≤ suffixMaxProb S t i :=
  listMaxReal_nonneg _

/-- `suffixMaxProb` is at most `1`. -/
public theorem suffixMaxProb_le_one (S : UncertainSeq ι) (t : ℕ) (i : ι) :
    suffixMaxProb S t i ≤ 1 := by
  apply listMaxReal_le zero_le_one
  intro x hx
  rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
  exact e.prob_le_one i

/-- Event-level probability at position `t` is bounded above by `suffixMaxProb S t i`. -/
public theorem prob_le_suffixMaxProb (S : UncertainSeq ι) {t : ℕ} (ht : t < S.events.length)
    (i : ι) : (S.events[t]).prob i ≤ suffixMaxProb S t i := by
  apply le_listMaxReal
  apply List.mem_map.mpr
  refine ⟨S.events[t], ?_, rfl⟩
  have hmem : S.events[t] ∈ S.events.drop t := by
    have h0 : 0 < (S.events.drop t).length := by simp [ht]
    have hget : (S.events.drop t)[0]'h0 = S.events[t] := by simp
    rw [← hget]
    exact List.getElem_mem h0
  exact hmem

/-- Preprocessed event at index `t` of `S`: keeps the same support items while replacing each
present item's probability by `suffixMaxProb S t i`. -/
private noncomputable def preprocessEvent (S : UncertainSeq ι) (t : ℕ)
    (e : UncertainEvent ι) : UncertainEvent ι where
  prob := by
    classical
    exact Finsupp.onFinset e.items (fun i ↦ if i ∈ e.items then suffixMaxProb S t i else 0)
      (fun i hi ↦ by
        by_contra hnot
        simp [hnot] at hi)
  prob_nonneg i := by
    classical
    simp only [Finsupp.onFinset_apply]
    split_ifs
    · exact suffixMaxProb_nonneg S t i
    · exact le_refl 0
  prob_le_one i := by
    classical
    simp only [Finsupp.onFinset_apply]
    split_ifs
    · exact suffixMaxProb_le_one S t i
    · exact zero_le_one

private theorem preprocessEvent_prob_mem (S : UncertainSeq ι) (t : ℕ) {e : UncertainEvent ι}
    {i : ι} (hi : i ∈ e.items) :
    (preprocessEvent S t e).prob i = suffixMaxProb S t i := by
  classical
  simp [preprocessEvent, hi]

private theorem preprocessEvent_prob_notMem (S : UncertainSeq ι) (t : ℕ) {e : UncertainEvent ι}
    {i : ι} (hi : i ∉ e.items) :
    (preprocessEvent S t e).prob i = 0 := by
  classical
  simp [preprocessEvent, hi]

/-- **Section 3.2 Step 1 preprocessing (`preprocessSeq`, `main.tex:394-395`)**:
replaces each item's probability at position `t` in `S` with the maximum of its probabilities
across positions `≥ t` in `S`. -/
public noncomputable def preprocessSeq (S : UncertainSeq ι) : UncertainSeq ι where
  events := (List.finRange S.events.length).map fun t ↦ preprocessEvent S t.val (S.events[t])

/-- Database-wide preprocessing applying `preprocessSeq` to every sequence in `DB`. -/
public noncomputable def preprocessDB (DB : UncertainDB ι) : UncertainDB ι :=
  DB.map preprocessSeq

/-- `preprocessSeq` preserves sequence length. -/
@[simp]
public theorem preprocessSeq_length (S : UncertainSeq ι) :
    (preprocessSeq S).events.length = S.events.length := by
  simp [preprocessSeq]

/-- `preprocessSeq` preserves the itemset of every event. -/
public theorem preprocessSeq_items_eq (S : UncertainSeq ι) (t : Fin S.events.length) :
    ((preprocessSeq S).events[t.val]'(by simp)).items = (S.events[t]).items := by
  ext i
  rw [← UncertainEvent.prob_pos_iff, ← UncertainEvent.prob_pos_iff]
  have hget : (preprocessSeq S).events[t.val]'(by simp) =
      preprocessEvent S t.val (S.events[t]) := by
    simp [preprocessSeq]
  rw [hget]
  by_cases hi : i ∈ (S.events[t]).items
  · rw [preprocessEvent_prob_mem S t.val hi]
    constructor
    · intro _; exact (UncertainEvent.prob_pos_iff _ _).mpr hi
    · intro hpos
      exact lt_of_lt_of_le hpos (prob_le_suffixMaxProb S t.isLt i)
  · rw [preprocessEvent_prob_notMem S t.val hi]
    simp only [lt_self_iff_false, false_iff, not_lt]
    have h0 : (S.events[t]).prob i = 0 := by
      by_contra hne
      have hpos : 0 < (S.events[t]).prob i :=
        lt_of_le_of_ne ((S.events[t]).prob_nonneg i) (Ne.symm hne)
      exact hi ((UncertainEvent.prob_pos_iff _ _).mp hpos)
    rw [h0]

/-- `preprocessSeq` never decreases any event-item probability. -/
public theorem preprocessSeq_prob_ge (S : UncertainSeq ι) (t : Fin S.events.length) (i : ι) :
    (S.events[t]).prob i ≤ ((preprocessSeq S).events[t.val]'(by simp)).prob i := by
  have hget : (preprocessSeq S).events[t.val]'(by simp) =
      preprocessEvent S t.val (S.events[t]) := by
    simp [preprocessSeq]
  rw [hget]
  by_cases hi : i ∈ (S.events[t]).items
  · rw [preprocessEvent_prob_mem S t.val hi]
    exact prob_le_suffixMaxProb S t.isLt i
  · rw [preprocessEvent_prob_notMem S t.val hi]
    have h0 : (S.events[t]).prob i = 0 := by
      by_contra hne
      exact hi ((UncertainEvent.prob_pos_iff _ _).mp
        (lt_of_le_of_ne ((S.events[t]).prob_nonneg i) (Ne.symm hne)))
    rw [h0]

/-- **Preprocessing lookup property (`main.tex:394`)**: at the first event `t₀ ≥ k` containing
item `i`, the preprocessed probability equals the suffix maximum `suffixMaxProb S k i` from `k`
onwards (allowing `O(1)` lookup on the first match instead of scanning the entire suffix). -/
public theorem preprocessSeq_first_eq_suffixMax (S : UncertainSeq ι) {i : ι} {k : ℕ}
    {t₀ : Fin S.events.length} (hkt : k ≤ t₀.val) (hi : i ∈ (S.events[t₀]).items)
    (hfirst : ∀ j : Fin S.events.length, k ≤ j.val → j.val < t₀.val → i ∉ (S.events[j]).items) :
    ((preprocessSeq S).events[t₀.val]'(by simp)).prob i = suffixMaxProb S k i := by
  have hget : (preprocessSeq S).events[t₀.val]'(by simp) =
      preprocessEvent S t₀.val (S.events[t₀]) := by
    simp [preprocessSeq]
  rw [hget, preprocessEvent_prob_mem S t₀.val hi]
  unfold suffixMaxProb
  apply le_antisymm
  · apply listMaxReal_le (listMaxReal_nonneg _)
    intro x hx
    rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
    obtain ⟨r, hr, hget_e⟩ := List.getElem_of_mem he
    rw [List.getElem_drop] at hget_e
    have hlt : t₀.val + r < S.events.length := by
      rw [List.length_drop] at hr; omega
    have hmem_k : S.events[t₀.val + r]'hlt ∈ S.events.drop k := by
      have hidx : (t₀.val - k + r) < (S.events.drop k).length := by
        rw [List.length_drop]; omega
      have hget_k : (S.events.drop k)[t₀.val - k + r]'hidx = S.events[t₀.val + r]'hlt := by
        rw [List.getElem_drop]; congr 1; omega
      rw [← hget_k]
      exact List.getElem_mem hidx
    rw [← hget_e]
    exact le_listMaxReal (List.mem_map.mpr ⟨_, hmem_k, rfl⟩)
  · apply listMaxReal_le (listMaxReal_nonneg _)
    intro x hx
    rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
    obtain ⟨r, hr, hget_e⟩ := List.getElem_of_mem he
    rw [List.getElem_drop] at hget_e
    have hlt : k + r < S.events.length := by
      rw [List.length_drop] at hr; omega
    by_cases hlt_t : k + r < t₀.val
    · have hnot : i ∉ (S.events[k + r]'hlt).items :=
        hfirst ⟨k + r, hlt⟩ (Nat.le_add_right k r) hlt_t
      have h0 : (S.events[k + r]'hlt).prob i = 0 := by
        by_contra hne
        exact hnot ((UncertainEvent.prob_pos_iff _ _).mp
          (lt_of_le_of_ne ((S.events[k + r]'hlt).prob_nonneg i) (Ne.symm hne)))
      rw [← hget_e, h0]
      exact listMaxReal_nonneg _
    · have hge_t : t₀.val ≤ k + r := Nat.le_of_not_lt hlt_t
      have hmem_t : S.events[k + r]'hlt ∈ S.events.drop t₀.val := by
        have hidx : (k + r - t₀.val) < (S.events.drop t₀.val).length := by
          rw [List.length_drop]; omega
        have hget_t : (S.events.drop t₀.val)[k + r - t₀.val]'hidx = S.events[k + r]'hlt := by
          rw [List.getElem_drop]; congr 1; omega
        rw [← hget_t]
        exact List.getElem_mem hidx
      rw [← hget_e]
      exact le_listMaxReal (List.mem_map.mpr ⟨_, hmem_t, rfl⟩)

end Preprocess

/-! ### Section 3.2: `FUSP` Pattern-Growth Mining Algorithm (`main.tex:387-400`) -/

section FUSP

variable {ι : Type u} [LinearOrder ι]

/-- Maximum total item count `max_{S ∈ DB} S.totalItems` across all sequences in `DB`.
Provides a strict termination depth bound for prefix growth, since every pattern occurring in
`DB` has `itemLength ≤ maxTotalItems DB`. -/
public def maxTotalItems (DB : UncertainDB ι) : ℕ :=
  (DB.map UncertainSeq.totalItems).foldr max 0

omit [LinearOrder ι] in
/-- Every sequence `S ∈ DB` has `S.totalItems ≤ maxTotalItems DB`. -/
public theorem totalItems_le_maxTotalItems {DB : UncertainDB ι} {S : UncertainSeq ι}
    (hS : S ∈ DB) : S.totalItems ≤ maxTotalItems DB := by
  unfold maxTotalItems
  induction DB with
  | nil => simp at hS
  | cons S₀ rest ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hS with rfl | hrest
    · exact le_max_left _ _
    · exact le_trans (ih hrest) (le_max_right _ _)

/-- Every pattern occurring in some `S ∈ DB` has `α.itemLength ≤ maxTotalItems DB` and
`α.itemsFinset ⊆ dbItems DB`. -/
public theorem itemLength_and_items_of_occursIn {DB : UncertainDB ι} {S : UncertainSeq ι}
    (hS : S ∈ DB) {α : Pattern ι} (hocc : S.OccursIn α) :
    α.itemLength ≤ maxTotalItems DB ∧ α.itemsFinset ⊆ dbItems DB := by
  refine ⟨le_trans (UncertainSeq.itemLength_le_totalItems_of_occursIn hocc)
    (totalItems_le_maxTotalItems hS), ?_⟩
  intro i hi
  rw [Pattern.mem_itemsFinset_iff] at hi
  rcases hi with ⟨e, he, hie⟩
  obtain ⟨f, _, hsubf⟩ := (S.occursIn_iff_exists_strictMono α).mp hocc
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem he
  have hisub : e ⊆ (S.events[f ⟨k, hk⟩]).items := by
    have := hsubf ⟨k, hk⟩
    change α.events[k]'hk ⊆ (S.events[f ⟨k, hk⟩]).items at this
    rwa [hkeq] at this
  exact (mem_dbItems_iff DB i).mpr ⟨S, hS, S.events[f ⟨k, hk⟩], List.getElem_mem _, hisub hie⟩

/-- Canonical one-step extensions (`i-extension` and `s-extension`) of prefix `α` using items from
`dbItems DB` sorted in ascending order (Section 3.2 Steps 3–4, `main.tex:397-398`). -/
public def canonicalNextSteps (DB : UncertainDB ι) (α : Pattern ι) : List (ExtStep ι) :=
  let items := (dbItems DB).sort (· ≤ ·)
  let sSteps := items.map fun i ↦ (⟨.sExt, i⟩ : ExtStep ι)
  let iSteps :=
    match α.lastEvent with
    | none => []
    | some lastEv =>
      (items.filter fun i ↦ decide (∀ x ∈ lastEv, x < i)).map fun i ↦ (⟨.iExt, i⟩ : ExtStep ι)
  iSteps ++ sSteps

/-- Every step emitted by `canonicalNextSteps DB α` for a nonempty pattern `β` whose items lie
in `dbItems DB` includes `β.lastStep?` from `β.init`. -/
public theorem lastStep_mem_canonicalNextSteps {DB : UncertainDB ι} {β : Pattern ι}
    {s : ExtStep ι} (hs : β.lastStep? = some s) (hsub : β.itemsFinset ⊆ dbItems DB) :
    s ∈ canonicalNextSteps DB β.init := by
  have hs_item : s.item ∈ dbItems DB := by
    apply hsub
    rw [Pattern.mem_itemsFinset_iff]
    cases hkind : s.kind with
    | sExt =>
      have hs_eq : s = ⟨.sExt, s.item⟩ := by cases s; cases hkind; rfl
      rw [hs_eq] at hs
      have hev : β.events = β.init.events ++ [{s.item}] := by
        conv_lhs => rw [← Pattern.init_extend_lastStep hs]
        exact Pattern.events_extend_sExt β.init s.item
      exact ⟨{s.item}, by rw [hev]; simp, Finset.mem_singleton_self _⟩
    | iExt =>
      have hs_eq : s = ⟨.iExt, s.item⟩ := by cases s; cases hkind; rfl
      rw [hs_eq] at hs
      obtain ⟨hne_init, _⟩ := Pattern.lt_of_lastStep_iExt hs
      have hne_init' : β.init.events ≠ [] := (Pattern.nonempty_iff β.init).mp hne_init
      cases hrev : β.init.events.reverse with
      | nil => exact (hne_init' (List.reverse_eq_nil_iff.mp hrev)).elim
      | cons lastEv revInit =>
        have hinit_ev : β.init.events = revInit.reverse ++ [lastEv] := by
          have := congrArg List.reverse hrev; simpa using this
        have hβ_ev : β.events = revInit.reverse ++ [insert s.item lastEv] := by
          conv_lhs => rw [← Pattern.init_extend_lastStep hs]
          exact Pattern.events_extend_iExt β.init s.item revInit.reverse lastEv hinit_ev
        exact ⟨insert s.item lastEv, by rw [hβ_ev]; simp, Finset.mem_insert_self _ _⟩
  have hmem_sort : s.item ∈ (dbItems DB).sort (· ≤ ·) := (Finset.mem_sort _).mpr hs_item
  unfold canonicalNextSteps
  simp only [List.mem_append]
  cases hkind : s.kind with
  | sExt =>
    right
    have hs_eq : s = ⟨.sExt, s.item⟩ := by cases s; cases hkind; rfl
    rw [hs_eq]
    exact List.mem_map.mpr ⟨s.item, hmem_sort, rfl⟩
  | iExt =>
    left
    have hs_eq : s = ⟨.iExt, s.item⟩ := by cases s; cases hkind; rfl
    rw [hs_eq] at hs ⊢
    obtain ⟨hne_init, hlt_all⟩ := Pattern.lt_of_lastStep_iExt hs
    have hne_init' : β.init.events ≠ [] := (Pattern.nonempty_iff β.init).mp hne_init
    cases hlast : β.init.lastEvent with
    | none =>
      rw [Pattern.lastEvent_eq] at hlast
      exact (hne_init' (List.getLast?_eq_none_iff.mp hlast)).elim
    | some lastEv =>
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨s.item, ⟨hmem_sort, hlt_all lastEv hlast⟩, rfl⟩

/-- Recursive PrefixSpan-like candidate generation with `wExpSup^{cap}` pruning
(Section 3.2 Steps 3–4, `main.tex:397-398`). -/
private noncomputable def fuspGrow (DB : UncertainDB ι) (w : ι → ℝ) (threshold : ℝ) :
    ℕ → Pattern ι → List (Pattern ι)
  | 0, _ => []
  | fuel + 1, α =>
    (canonicalNextSteps DB α).flatMap fun step ↦
      let β := α.extend step
      by
        classical
        exact if threshold ≤ wExpSupCap DB w β then
          β :: fuspGrow DB w threshold fuel β
        else []

/-- Candidate patterns generated by `FUSP` Phase 1 using `wExpSup^{cap}` pruning. -/
public noncomputable def fuspCandidates (DB : UncertainDB ι) (w : ι → ℝ) (threshold : ℝ) :
    List (Pattern ι) :=
  fuspGrow DB w threshold (maxTotalItems DB) Pattern.empty

/-- Zero-initialized `USeq-Trie` storing all `FUSP` Phase 1 candidates (`main.tex:397`). -/
public noncomputable def fuspCandidateTrie (DB : UncertainDB ι) (w : ι → ℝ) (threshold : ℝ) :
    USeqTrie ι :=
  USeqTrie.ofPatterns (fuspCandidates DB w threshold)

/-- `USeq-Trie` after Phase 2 exact `SupCalc` database scan (`main.tex:399`). -/
public noncomputable def fuspVerifiedTrie (DB : UncertainDB ι) (w : ι → ℝ) (threshold : ℝ) :
    USeqTrie ι :=
  USeqTrie.supCalcDB DB w (fuspCandidateTrie DB w threshold)

/-- **`FUSP` Algorithm** (Section 3.2, `main.tex:387-400`):
1. Generates candidates via prefix-extension growth pruned by `wExpSup^{cap}(β) ≥ threshold`;
2. Inserts candidates into a `USeq-Trie`;
3. Runs `SupCalc` over `DB` to compute exact `WES`;
4. Extracts frequent patterns (`WES ≥ threshold`) in `O(N)` time, removing all false positives. -/
public noncomputable def fusp (DB : UncertainDB ι) (w : ι → ℝ) (threshold : ℝ) :
    List (Pattern ι) :=
  ((fuspVerifiedTrie DB w threshold).extractFrequent threshold).map Prod.fst

/-- Every candidate emitted by `fuspGrow` is nonempty and passes the `wExpSup^{cap}` pruning
condition. -/
private theorem fuspGrow_mem_props (DB : UncertainDB ι) (w : ι → ℝ) (threshold : ℝ) :
    ∀ (fuel : ℕ) (α γ : Pattern ι),
      γ ∈ fuspGrow DB w threshold fuel α →
      γ.Nonempty ∧ threshold ≤ wExpSupCap DB w γ
  | 0, _, _, h => by simp [fuspGrow] at h
  | fuel + 1, α, γ, h => by
    classical
    simp only [fuspGrow, List.mem_flatMap] at h
    rcases h with ⟨step, _, hmem⟩
    split_ifs at hmem with hcap
    · rcases List.mem_cons.mp hmem with rfl | hrec
      · exact ⟨Pattern.extend_nonempty α step, hcap⟩
      · exact fuspGrow_mem_props DB w threshold fuel (α.extend step) γ hrec
    · simp at hmem

/-- Every candidate produced by `fuspCandidates` is nonempty and satisfies
`threshold ≤ wExpSupCap DB w α`. -/
public theorem fuspCandidates_props (DB : UncertainDB ι) (w : ι → ℝ) (threshold : ℝ)
    {α : Pattern ι} (h : α ∈ fuspCandidates DB w threshold) :
    α.Nonempty ∧ threshold ≤ wExpSupCap DB w α :=
  fuspGrow_mem_props DB w threshold (maxTotalItems DB) Pattern.empty α h

/-- Prefix completeness lemma for `fuspGrow`: if `α` extends `pref` by `n` steps (`1 ≤ n ≤ fuel`),
all items of `α` lie in `dbItems DB`, and every intermediate prefix `β` (`pref ≺ β ≼ α`) satisfies
`threshold ≤ wExpSupCap DB w β`, then `α ∈ fuspGrow DB w threshold fuel pref`. -/
private theorem mem_fuspGrow_of_prefixExt (DB : UncertainDB ι) (w : ι → ℝ) (threshold : ℝ) :
    ∀ (fuel : ℕ) (pref α : Pattern ι) (tail : List (ExtStep ι)),
      tail ≠ [] →
      tail.length ≤ fuel →
      α.toSteps = pref.toSteps ++ tail →
      α.itemsFinset ⊆ dbItems DB →
      (∀ β : Pattern ι, β.Nonempty → β.IsPrefixExt α → threshold ≤ wExpSupCap DB w β) →
      α ∈ fuspGrow DB w threshold fuel pref
  | 0, _, _, tail, hne, hlen, _, _, _ => by
    have : 0 < tail.length := List.length_pos_iff.mpr hne
    omega
  | fuel + 1, pref, α, tail, hne, hlen, hsteps, hsub, hcap => by
    classical
    cases tail with
    | nil => exact (hne rfl).elim
    | cons s rest =>
      have hcan_α : Pattern.IsCanonicalSteps α.toSteps := Pattern.isCanonicalSteps_toSteps α
      have hcan_next : Pattern.IsCanonicalSteps (pref.toSteps ++ [s]) := by
        apply Pattern.isCanonicalSteps_of_prefix (s := α.toSteps)
        · rw [hsteps]; exact ⟨rest, by simp⟩
        · exact hcan_α
      let β := pref.extend s
      have hβ_ts : β.toSteps = pref.toSteps ++ [s] :=
        Pattern.toSteps_extend_of_canonical pref s hcan_next
      have hβ_ne : β.Nonempty := Pattern.extend_nonempty pref s
      have hβ_pref : β.IsPrefixExt α := by
        rw [Pattern.isPrefixExt_iff, hβ_ts, hsteps]
        exact ⟨rest, by simp⟩
      have hβ_last : β.lastStep? = some s := by
        rw [Pattern.lastStep?_eq, hβ_ts, List.getLast?_append_of_ne_nil _ (by simp)]
        simp
      have hβ_init : β.init = pref := by
        apply Pattern.toSteps_injective
        have h1 := Pattern.toSteps_eq_init_append hβ_last
        rw [hβ_ts] at h1
        exact (List.append_inj_left' h1 rfl).symm
      have hβ_items : β.itemsFinset ⊆ dbItems DB := by
        intro x hx
        apply hsub
        rw [Pattern.mem_itemsFinset_iff] at hx ⊢
        rcases hx with ⟨e, he, hxe⟩
        have hsubseq : β.IsSubsequence α := hβ_pref.isSubsequence
        rw [Pattern.isSubsequence_iff] at hsubseq
        have hex : ∀ {l₁ l₂ : List (Finset ι)},
            List.SublistForall₂ (· ⊆ ·) l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, a ⊆ b := by
          intro l₁ l₂ hsl
          induction hsl with
          | nil => intro _ ha; simp at ha
          | cons hab _ ihs =>
            intro a ha
            rcases List.mem_cons.mp ha with rfl | hrest
            · exact ⟨_, List.mem_cons_self, hab⟩
            · rcases ihs a hrest with ⟨b, hb, hsub'⟩
              exact ⟨b, List.mem_cons_of_mem _ hb, hsub'⟩
          | cons_right _ ihs =>
            intro a ha
            rcases ihs a ha with ⟨b, hb, hsub'⟩
            exact ⟨b, List.mem_cons_of_mem _ hb, hsub'⟩
        obtain ⟨e', he', hee'⟩ := hex hsubseq e he
        exact ⟨e', he', hee' hxe⟩
      have hs_mem : s ∈ canonicalNextSteps DB pref := by
        rw [← hβ_init]
        exact lastStep_mem_canonicalNextSteps hβ_last hβ_items
      have hβ_cap : threshold ≤ wExpSupCap DB w β := hcap β hβ_ne hβ_pref
      simp only [fuspGrow, List.mem_flatMap]
      refine ⟨s, hs_mem, ?_⟩
      split_ifs with hcond
      · cases rest with
        | nil =>
          have hα_eq : α = β := Pattern.toSteps_injective (by rw [hsteps, hβ_ts])
          rw [hα_eq]
          exact List.mem_cons_self
        | cons s₂ rest₂ =>
          apply List.mem_cons_of_mem
          have hlen' : (s₂ :: rest₂).length ≤ fuel := by
            simp only [List.length_cons] at hlen ⊢; omega
          have hsteps' : α.toSteps = β.toSteps ++ (s₂ :: rest₂) := by
            rw [hsteps, hβ_ts, List.append_assoc]; rfl
          exact mem_fuspGrow_of_prefixExt DB w threshold fuel β α (s₂ :: rest₂)
            (by simp) hlen' hsteps' hsub hcap
      · exact (hcond hβ_cap).elim

/-- **`FUSP` Soundness and Completeness** (Section 3.2, `main.tex:387-400`, combining
Repaired Lemma 4 and `SupCalc` exactness):
under nonnegative item weights and any positive threshold `threshold > 0`, `fusp DB w threshold`
returns **precisely** the nonempty patterns `α` with `WES DB w α ≥ threshold` — achieving
zero false positives and zero false negatives. -/
public theorem fusp_sound_and_complete (DB : UncertainDB ι) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {threshold : ℝ} (hthresh : 0 < threshold) (α : Pattern ι) :
    α ∈ fusp DB w threshold ↔ α.Nonempty ∧ threshold ≤ WES DB w α := by
  unfold fusp fuspVerifiedTrie fuspCandidateTrie
  rw [USeqTrie.mem_extractFrequent_supCalcDB_iff DB w
    (USeqTrie.wellFormed_ofPatterns _) (USeqTrie.allZero_ofPatterns _)]
  constructor
  · rintro ⟨hne, _, hge⟩
    exact ⟨hne, hge⟩
  · rintro ⟨hne, hge⟩
    refine ⟨hne, ?_, hge⟩
    apply USeqTrie.contains_ofPatterns_of_mem
    have hexp_pos : 0 < expSup DB α := by
      by_contra hle
      have h0 : expSup DB α = 0 := le_antisymm (not_lt.mp hle) (expSup_nonneg DB α)
      have hwes0 : WES DB w α = 0 := by rw [wes_eq, h0, zero_mul]
      linarith
    obtain ⟨S, hS, hSocc⟩ := exists_occursIn_of_expSup_pos hexp_pos
    obtain ⟨hlen_le, hitems_sub⟩ := itemLength_and_items_of_occursIn hS hSocc
    have hts_ne : α.toSteps ≠ [] := (Pattern.toSteps_ne_nil_iff α).mpr hne
    have hts_len : α.toSteps.length ≤ maxTotalItems DB := by
      rw [Pattern.length_toSteps]; exact hlen_le
    exact mem_fuspGrow_of_prefixExt DB w threshold (maxTotalItems DB) Pattern.empty α α.toSteps
      hts_ne hts_len (by simp [Pattern.toSteps_empty]) hitems_sub fun β _ hpref ↦
        le_trans hge (wes_le_wExpSupCap_of_prefixExt DB hw hpref)

/-- Specialization of `fusp_sound_and_complete` to the paper's `minWES` threshold
(`main.tex:259, 396`). -/
public theorem fusp_minWES_sound_and_complete (DB : UncertainDB ι) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {minSup wgtFct : ℝ} (hpos : 0 < minWES DB w minSup wgtFct)
    (α : Pattern ι) :
    α ∈ fusp DB w (minWES DB w minSup wgtFct) ↔
      α.Nonempty ∧ minWES DB w minSup wgtFct ≤ WES DB w α :=
  fusp_sound_and_complete DB hw hpos α

end FUSP

/-! ### Section 3.3: `InUSP` Incremental Mining Algorithm (`main.tex:403-425`) -/

section InUSP

variable {ι : Type u}

/-- Semi-frequent threshold `minWES' = minWES * μ` (`main.tex:404`). -/
public def semiMinWES (minWESVal μ : ℝ) : ℝ := minWESVal * μ

/-- Equation for `semiMinWES`. -/
public theorem semiMinWES_eq (minWESVal μ : ℝ) : semiMinWES minWESVal μ = minWESVal * μ := by rfl

/-- Local frequent threshold `LWES = γ * μ * min_sup * |ΔDB| * WAM(ΔDB) * wgtFct`
(`main.tex:407`). -/
public noncomputable def localMinWES [DecidableEq ι] (ΔDB : UncertainDB ι) (w : ι → ℝ)
    (γ μ minSup wgtFct : ℝ) : ℝ :=
  γ * μ * minSup * (ΔDB.length : ℝ) * WAM ΔDB w * wgtFct

/-- State maintained by `InUSP` across database increments (Section 3.3, `main.tex:408-425`):
the accumulated `WES` values stored in the `FS ∪ SFS` and `PFS` `USeq-Trie`s, together with
the three classified pattern sets `FS`, `SFS`, and `PFS`. -/
public structure InUSPState (ι : Type u) where
  /-- Currently tracked accumulated `WES` value for each retained pattern (`none` if deleted). -/
  tracked : Pattern ι → Option ℝ
  /-- Globally frequent sequences (`FS`). -/
  fs : Set (Pattern ι)
  /-- Semi-frequent sequences (`SFS`). -/
  sfs : Set (Pattern ι)
  /-- Promising frequent sequences (`PFS`). -/
  pfs : Set (Pattern ι)

/-- Soundness invariant of an `InUSPState` with respect to cumulative database `DB` and weights
`w`: every tracked pattern is nonempty, has tracked value in `[0, WES DB w α]`, and `FS ∪ SFS ∪ PFS`
consists strictly of tracked patterns, with every `α ∈ FS` having tracked value `≥ minWES` when
classified at `minWES`. -/
public def InUSPValid (DB : UncertainDB ι) (w : ι → ℝ) (st : InUSPState ι) : Prop :=
  (∀ α v, st.tracked α = some v → α.Nonempty ∧ 0 ≤ v ∧ v ≤ WES DB w α) ∧
    (∀ α, α ∈ st.fs ∨ α ∈ st.sfs ∨ α ∈ st.pfs → (st.tracked α).isSome)

/-- Initial `InUSP` phase on initial database `DB₀` (`main.tex:408`):
runs `FUSP` once with threshold `minWES'₀ = minWES₀ * μ` to initialize `FS` and `SFS`, with
`PFS` initially empty. -/
public noncomputable def inUSPInit [LinearOrder ι] (DB₀ : UncertainDB ι) (w : ι → ℝ)
    (minWES₀ μ : ℝ) : InUSPState ι := by
  classical
  let sfsMin := semiMinWES minWES₀ μ
  let initFound := fusp DB₀ w sfsMin
  let tr : Pattern ι → Option ℝ :=
    fun α ↦ if α ∈ initFound then some (WES DB₀ w α) else none
  exact
    { tracked := tr
      fs := {α | ∃ v, tr α = some v ∧ minWES₀ ≤ v}
      sfs := {α | ∃ v, tr α = some v ∧ sfsMin ≤ v ∧ v < minWES₀}
      pfs := ∅ }

/-- Single incremental update step of `InUSP` on increment `ΔDB` (Section 3.3 Steps 1–5,
`main.tex:410-425`):
1. Mines locally frequent sequences `LFS = fusp ΔDB w lwes` solely on `ΔDB`;
2. Updates tracked `WES_α` by adding `WES ΔDB w α` (as computed by `SupCalc` over `ΔDB`),
   deleting patterns whose updated `WES_α < lwes`;
3. Admits newly discovered patterns `α ∈ LFS` with their local `WES ΔDB w α`;
4. Classifies all retained patterns into `FS'`, `SFS'`, and `PFS'` against `minWES₁`,
   `minWES'₁`, and `lwes`. -/
public noncomputable def inUSPStep [LinearOrder ι] (st : InUSPState ι) (ΔDB : UncertainDB ι)
    (w : ι → ℝ) (minWES₁ minWES'₁ lwes : ℝ) : InUSPState ι := by
  classical
  let lfs := fusp ΔDB w lwes
  let tr : Pattern ι → Option ℝ := fun α ↦
    match st.tracked α with
    | some v =>
      let v' := v + WES ΔDB w α
      if lwes ≤ v' then some v' else none
    | none =>
      if α ∈ lfs then some (WES ΔDB w α) else none
  exact
    { tracked := tr
      fs := {α | ∃ v, tr α = some v ∧ minWES₁ ≤ v}
      sfs := {α | ∃ v, tr α = some v ∧ minWES'₁ ≤ v ∧ v < minWES₁}
      pfs := {α | ∃ v, tr α = some v ∧ lwes ≤ v ∧ v < minWES'₁} }

/-- `SFS`-only incremental baseline (`WIncSpan'` / `IncSpan`-style buffering without `PFS` or
local `LFS` mining on `ΔDB`, `main.tex:404-408, 585`): updates tracked patterns by adding
`WES ΔDB w α` and discards any pattern dropping below `minWES'₁`. -/
public noncomputable def sfsOnlyStep (st : InUSPState ι) (ΔDB : UncertainDB ι)
    (w : ι → ℝ) (minWES₁ minWES'₁ : ℝ) : InUSPState ι := by
  classical
  let tr : Pattern ι → Option ℝ := fun α ↦
    match st.tracked α with
    | some v =>
      let v' := v + WES ΔDB w α
      if minWES'₁ ≤ v' then some v' else none
    | none => none
  exact
    { tracked := tr
      fs := {α | ∃ v, tr α = some v ∧ minWES₁ ≤ v}
      sfs := {α | ∃ v, tr α = some v ∧ minWES'₁ ≤ v ∧ v < minWES₁}
      pfs := ∅ }

/-- Dominance relation between incremental states: `st₂` tracks every pattern tracked by `st₁`
with an accumulated `WES` estimate at least as large. -/
public def InUSPDominates (st₁ st₂ : InUSPState ι) : Prop :=
  ∀ α v₁, st₁.tracked α = some v₁ → ∃ v₂, st₂.tracked α = some v₂ ∧ v₁ ≤ v₂

/-- `InUSPDominates` is reflexive. -/
public theorem inUSPDominates_refl (st : InUSPState ι) : InUSPDominates st st :=
  fun _ v₁ hv ↦ ⟨v₁, hv, le_refl v₁⟩

/-- **Initial `InUSP` validity and exactness** (`main.tex:408`):
when `0 < minWES₀ * μ` and `minWES₀ * μ ≤ minWES₀`, `inUSPInit` is valid and produces exact
`FS`, exact `SFS`, and empty `PFS`. -/
public theorem inUSPInit_exact [LinearOrder ι] (DB₀ : UncertainDB ι) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {minWES₀ μ : ℝ} (hsfs_pos : 0 < semiMinWES minWES₀ μ)
    (hμ : semiMinWES minWES₀ μ ≤ minWES₀) :
    let st := inUSPInit DB₀ w minWES₀ μ
    InUSPValid DB₀ w st ∧
      (∀ α, α ∈ st.fs ↔ α.Nonempty ∧ minWES₀ ≤ WES DB₀ w α) ∧
      (∀ α, α ∈ st.sfs ↔
        α.Nonempty ∧ semiMinWES minWES₀ μ ≤ WES DB₀ w α ∧ WES DB₀ w α < minWES₀) ∧
      st.pfs = ∅ := by
  classical
  dsimp only [inUSPInit]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, rfl⟩
  · intro α v hv
    dsimp only at hv
    split_ifs at hv with hmem
    have hv_eq : v = WES DB₀ w α := (Option.some.inj hv).symm
    obtain ⟨hne, _⟩ := (fusp_sound_and_complete DB₀ hw hsfs_pos α).mp hmem
    exact ⟨hne, hv_eq ▸ wes_nonneg hw DB₀ α, le_of_eq hv_eq⟩
  · intro α hmem
    rcases hmem with ⟨v, hv, _⟩ | ⟨v, hv, _⟩ | hbot
    · simp [hv]
    · simp [hv]
    · exact hbot.elim
  · intro α
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, hge⟩
      split_ifs at hv with hmem
      have hv_eq : v = WES DB₀ w α := (Option.some.inj hv).symm
      obtain ⟨hne, _⟩ := (fusp_sound_and_complete DB₀ hw hsfs_pos α).mp hmem
      exact ⟨hne, hv_eq ▸ hge⟩
    · rintro ⟨hne, hge⟩
      have hmem : α ∈ fusp DB₀ w (semiMinWES minWES₀ μ) :=
        (fusp_sound_and_complete DB₀ hw hsfs_pos α).mpr ⟨hne, le_trans hμ hge⟩
      exact ⟨WES DB₀ w α, by simp [hmem], hge⟩
  · intro α
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, hge, hlt⟩
      split_ifs at hv with hmem
      have hv_eq : v = WES DB₀ w α := (Option.some.inj hv).symm
      obtain ⟨hne, _⟩ := (fusp_sound_and_complete DB₀ hw hsfs_pos α).mp hmem
      exact ⟨hne, hv_eq ▸ hge, hv_eq ▸ hlt⟩
    · rintro ⟨hne, hge, hlt⟩
      have hmem : α ∈ fusp DB₀ w (semiMinWES minWES₀ μ) :=
        (fusp_sound_and_complete DB₀ hw hsfs_pos α).mpr ⟨hne, hge⟩
      exact ⟨WES DB₀ w α, by simp [hmem], hge, hlt⟩

/-- **`InUSP` step validity and zero false positives** (`main.tex:410-425`):
for every database increment `ΔDB`, nonnegative weights `w`, and positive local threshold
`lwes > 0`, `inUSPStep` preserves `InUSPValid` against `DB ++ ΔDB` and produces zero false
positives in `FS'` (every `α ∈ FS'` truly has `WES (DB ++ ΔDB) w α ≥ minWES₁`). -/
public theorem inUSPStep_valid [LinearOrder ι] {DB : UncertainDB ι} {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {st : InUSPState ι} (hval : InUSPValid DB w st)
    (ΔDB : UncertainDB ι) {minWES₁ minWES'₁ lwes : ℝ} (hlwes : 0 < lwes) :
    let st' := inUSPStep st ΔDB w minWES₁ minWES'₁ lwes
    InUSPValid (DB ++ ΔDB) w st' ∧
      (∀ α ∈ st'.fs, α.Nonempty ∧ minWES₁ ≤ WES (DB ++ ΔDB) w α) := by
  classical
  have htr : ∀ α v, (inUSPStep st ΔDB w minWES₁ minWES'₁ lwes).tracked α = some v →
      α.Nonempty ∧ 0 ≤ v ∧ v ≤ WES (DB ++ ΔDB) w α := by
    intro α v hv
    dsimp only [inUSPStep] at hv
    cases hprev : st.tracked α with
    | some v₀ =>
      rw [hprev] at hv
      dsimp only at hv
      split_ifs at hv with hge
      have hv_eq : v = v₀ + WES ΔDB w α := (Option.some.inj hv).symm
      obtain ⟨hne, hv0_nn, hv0_le⟩ := hval.1 α v₀ hprev
      refine ⟨hne, ?_, ?_⟩
      · rw [hv_eq]; exact add_nonneg hv0_nn (wes_nonneg hw ΔDB α)
      · rw [hv_eq, wes_append]; linarith
    | none =>
      rw [hprev] at hv
      dsimp only at hv
      split_ifs at hv with hmem
      have hv_eq : v = WES ΔDB w α := (Option.some.inj hv).symm
      obtain ⟨hne, _⟩ := (fusp_sound_and_complete ΔDB hw hlwes α).mp hmem
      refine ⟨hne, ?_, ?_⟩
      · rw [hv_eq]; exact wes_nonneg hw ΔDB α
      · rw [hv_eq, wes_append]; linarith [wes_nonneg hw DB α]
  refine ⟨⟨htr, ?_⟩, ?_⟩
  · intro α hmem
    dsimp only [inUSPStep] at hmem ⊢
    rcases hmem with ⟨v, hv, _⟩ | ⟨v, hv, _⟩ | ⟨v, hv, _⟩ <;> simp [hv]
  · intro α hfs
    rcases hfs with ⟨v, hv, hge⟩
    obtain ⟨hne, _, hv_le⟩ := htr α v hv
    exact ⟨hne, le_trans hge hv_le⟩

/-- **Exact tracking for continuous survivors**: if `α` was tracked with its exact cumulative
`WES DB w α` and survives `lwes ≤ WES (DB ++ ΔDB) w α`, then `inUSPStep` tracks its exact
new cumulative `WES (DB ++ ΔDB) w α`. -/
public theorem inUSPStep_exact_survivor [LinearOrder ι] {DB ΔDB : UncertainDB ι} {w : ι → ℝ}
    {st : InUSPState ι} {α : Pattern ι} {minWES₁ minWES'₁ lwes : ℝ}
    (hexact : st.tracked α = some (WES DB w α))
    (hsurv : lwes ≤ WES (DB ++ ΔDB) w α) :
    (inUSPStep st ΔDB w minWES₁ minWES'₁ lwes).tracked α = some (WES (DB ++ ΔDB) w α) := by
  classical
  dsimp only [inUSPStep]
  rw [hexact]
  dsimp only
  rw [← wes_append]
  simp [hsurv]

/-- Any pattern with `tracked α = some v` in `inUSPStep` and `minWES₁ ≤ v` belongs to `fs`. -/
public theorem mem_inUSPStep_fs_of_tracked [LinearOrder ι] {st : InUSPState ι}
    {ΔDB : UncertainDB ι} {w : ι → ℝ} {minWES₁ minWES'₁ lwes v : ℝ} {α : Pattern ι}
    (htr : (inUSPStep st ΔDB w minWES₁ minWES'₁ lwes).tracked α = some v)
    (hge : minWES₁ ≤ v) :
    α ∈ (inUSPStep st ΔDB w minWES₁ minWES'₁ lwes).fs :=
  ⟨v, htr, hge⟩

/-- In `inUSPInit`, every pattern discovered by `fusp` at `semiMinWES minWES₀ μ` is tracked with
its exact initial `WES DB₀ w α`. -/
public theorem inUSPInit_tracked_of_mem [LinearOrder ι] {DB₀ : UncertainDB ι} {w : ι → ℝ}
    {minWES₀ μ : ℝ} {α : Pattern ι} (hmem : α ∈ fusp DB₀ w (semiMinWES minWES₀ μ)) :
    (inUSPInit DB₀ w minWES₀ μ).tracked α = some (WES DB₀ w α) := by
  classical
  dsimp only [inUSPInit]
  simp [hmem]

/-- **Disjoint classification partition** (`main.tex:417-424`):
when `minWES'₁ ≤ minWES₁` and `0 < lwes`, `FS'`, `SFS'`, and `PFS'` are pairwise
disjoint and their union is precisely the set of all tracked patterns in `st'`. -/
public theorem inUSPStep_partition [LinearOrder ι] (st : InUSPState ι) (ΔDB : UncertainDB ι)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {minWES₁ minWES'₁ lwes : ℝ}
    (hlwes : 0 < lwes) (h₂ : minWES'₁ ≤ minWES₁) :
    let st' := inUSPStep st ΔDB w minWES₁ minWES'₁ lwes
    Disjoint st'.fs st'.sfs ∧ Disjoint st'.fs st'.pfs ∧ Disjoint st'.sfs st'.pfs ∧
      st'.fs ∪ st'.sfs ∪ st'.pfs = {α | (st'.tracked α).isSome} := by
  classical
  dsimp only [inUSPStep]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro α ⟨v₁, hv₁, hge₁⟩ ⟨v₂, hv₂, _, hlt₂⟩
    rw [hv₁] at hv₂; cases hv₂; linarith
  · rw [Set.disjoint_left]
    rintro α ⟨v₁, hv₁, hge₁⟩ ⟨v₂, hv₂, _, hlt₂⟩
    rw [hv₁] at hv₂; cases hv₂; linarith
  · rw [Set.disjoint_left]
    rintro α ⟨v₁, hv₁, hge₁, _⟩ ⟨v₂, hv₂, _, hlt₂⟩
    rw [hv₁] at hv₂; cases hv₂; linarith
  · ext α
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ((⟨v, hv, _⟩ | ⟨v, hv, _⟩) | ⟨v, hv, _⟩) <;> simp [hv]
    · intro his
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp his
      have hv_ge : lwes ≤ v := by
        cases hprev : st.tracked α with
        | some v₀ =>
          rw [hprev] at hv; dsimp only at hv
          split_ifs at hv with hge
          cases hv; exact hge
        | none =>
          rw [hprev] at hv; dsimp only at hv
          split_ifs at hv with hmem
          cases hv
          exact ((fusp_sound_and_complete ΔDB hw hlwes α).mp hmem).2
      by_cases hge1 : minWES₁ ≤ v
      · left; left; exact ⟨v, hv, hge1⟩
      · by_cases hge2 : minWES'₁ ≤ v
        · left; right; exact ⟨v, hv, hge2, lt_of_not_ge hge1⟩
        · right; exact ⟨v, hv, hv_ge, lt_of_not_ge hge2⟩

/-- **`InUSP` dominates `SFS`-only incremental mining (`WIncSpan'`, `main.tex:405-408, 585`)**:
whenever `st₁ ≼ st₂` and `lwes ≤ minWES'₁`, one step of `InUSP` dominates one step of
`sfsOnlyStep`, and in particular every frequent pattern found by `sfsOnlyStep` is also found
by `InUSP` (`FS_sfsOnly ⊆ FS_InUSP`). -/
public theorem inUSPStep_dominates_sfsOnly [LinearOrder ι] {st₁ st₂ : InUSPState ι}
    (hdom : InUSPDominates st₁ st₂) (ΔDB : UncertainDB ι) (w : ι → ℝ)
    {minWES₁ minWES'₁ lwes : ℝ} (hl : lwes ≤ minWES'₁) :
    let s1 := sfsOnlyStep st₁ ΔDB w minWES₁ minWES'₁
    let s2 := inUSPStep st₂ ΔDB w minWES₁ minWES'₁ lwes
    InUSPDominates s1 s2 ∧ s1.fs ⊆ s2.fs := by
  classical
  have hdom' : InUSPDominates (sfsOnlyStep st₁ ΔDB w minWES₁ minWES'₁)
      (inUSPStep st₂ ΔDB w minWES₁ minWES'₁ lwes) := by
    intro α v₁ hv₁
    dsimp only [sfsOnlyStep] at hv₁
    cases hp1 : st₁.tracked α with
    | none => rw [hp1] at hv₁; simp at hv₁
    | some u₁ =>
      rw [hp1] at hv₁; dsimp only at hv₁
      split_ifs at hv₁ with hge₁
      have hv₁_eq : v₁ = u₁ + WES ΔDB w α := (Option.some.inj hv₁).symm
      obtain ⟨u₂, hp2, hu_le⟩ := hdom α u₁ hp1
      have hge₂ : lwes ≤ u₂ + WES ΔDB w α := by linarith
      refine ⟨u₂ + WES ΔDB w α, ?_, by linarith⟩
      dsimp only [inUSPStep]
      rw [hp2]; dsimp only
      simp [hge₂]
  refine ⟨hdom', ?_⟩
  intro α hfs
  rcases hfs with ⟨v₁, hv₁, hge₁⟩
  obtain ⟨v₂, hv₂, hle⟩ := hdom' α v₁ hv₁
  exact ⟨v₂, hv₂, le_trans hge₁ hle⟩

/-- **Strict capture of newly emerging patterns by `InUSP` over `SFS`-only mining**
(formalizing Case (a) of Section 3.3, `main.tex:406-408`):
there exist an initial database `DB₀`, two increments `ΔDB₁`, `ΔDB₂`, weights `w` in `(0, 1]`,
thresholds `0 < lwes < minWES' < minWES`, and a pattern `α` initially absent from `DB₀` such that:
- `α` is captured into `PFS` after `ΔDB₁` via `LFS` and promoted into `FS` after `ΔDB₂` by `InUSP`;
- the `SFS`-only baseline (`WIncSpan'`) misses `α` completely (`α ∉ FS₂`), even though
  `WES (DB₀ ++ ΔDB₁ ++ ΔDB₂) w α ≥ minWES`. -/
public theorem inUSP_strictly_captures_emerging_pattern :
    ∃ (DB₀ ΔDB₁ ΔDB₂ : UncertainDB ℕ) (w : ℕ → ℝ) (α : Pattern ℕ)
      (minWES₀ μ minWES₁ minWES'₁ lwes₁ minWES₂ minWES'₂ lwes₂ : ℝ),
      (∀ i, 0 < w i ∧ w i ≤ 1) ∧
      0 < lwes₁ ∧ lwes₁ < minWES'₁ ∧ minWES'₁ < minWES₁ ∧
      0 < lwes₂ ∧ lwes₂ < minWES'₂ ∧ minWES'₂ < minWES₂ ∧
      α.Nonempty ∧
      minWES₂ ≤ WES (DB₀ ++ ΔDB₁ ++ ΔDB₂) w α ∧
      let st₀ := inUSPInit DB₀ w minWES₀ μ
      let in1 := inUSPStep st₀ ΔDB₁ w minWES₁ minWES'₁ lwes₁
      let in2 := inUSPStep in1 ΔDB₂ w minWES₂ minWES'₂ lwes₂
      let sf1 := sfsOnlyStep st₀ ΔDB₁ w minWES₁ minWES'₁
      let sf2 := sfsOnlyStep sf1 ΔDB₂ w minWES₂ minWES'₂
      α ∈ in1.pfs ∧ α ∈ in2.fs ∧ α ∉ sf2.fs := by
  classical
  let e0 : UncertainEvent ℕ :=
    { prob := Finsupp.single 0 1
      prob_nonneg := fun j ↦ by
        by_cases h : j = 0
        · subst h; simp
        · simp [Finsupp.single_eq_of_ne h]
      prob_le_one := fun j ↦ by
        by_cases h : j = 0
        · subst h; simp
        · simp [Finsupp.single_eq_of_ne h] }
  let e1 : UncertainEvent ℕ :=
    { prob := Finsupp.single 1 1
      prob_nonneg := fun j ↦ by
        by_cases h : j = 1
        · subst h; simp
        · simp [Finsupp.single_eq_of_ne h]
      prob_le_one := fun j ↦ by
        by_cases h : j = 1
        · subst h; simp
        · simp [Finsupp.single_eq_of_ne h] }
  let S0 : UncertainSeq ℕ := ⟨[e0]⟩
  let S1 : UncertainSeq ℕ := ⟨[e1]⟩
  let DB₀ : UncertainDB ℕ := [S0]
  let ΔDB₁ : UncertainDB ℕ := [S1]
  let ΔDB₂ : UncertainDB ℕ := [S1]
  let w : ℕ → ℝ := fun _ ↦ 1
  let α : Pattern ℕ := Pattern.singleton 1
  have hw : ∀ i, 0 < w i ∧ w i ≤ 1 := fun _ ↦ ⟨zero_lt_one, le_refl 1⟩
  have hwnn : ∀ i, 0 ≤ w i := fun _ ↦ zero_le_one
  have hα_ne : α.Nonempty := by rw [Pattern.nonempty_iff]; simp [α]
  have hsw : sWeight w α = 1 := by rw [sWeight_eq]; simp [α, w]
  have he0_items : e0.items = {0} := by
    ext j
    rw [← UncertainEvent.prob_pos_iff, Finset.mem_singleton]
    by_cases h : j = 0
    · subst h; simp [e0]
    · simp [e0, Finsupp.single_eq_of_ne h, h]
  have hnot_occ0 : ¬ S0.OccursIn α := by
    intro hocc
    obtain ⟨f, _, hsub⟩ := (S0.occursIn_iff_exists_strictMono α).mp hocc
    have h0 := hsub ⟨0, by simp [α]⟩
    have hlen0 : S0.events.length = 1 := rfl
    have hf0 : (f ⟨0, by simp [α]⟩).val = 0 := by
      have := (f ⟨0, by simp [α]⟩).isLt
      omega
    have h1 : ({1} : Finset ℕ) ⊆ e0.items := by
      simpa [α, S0, hf0] using h0
    rw [he0_items] at h1
    have h10 : (1 : ℕ) ∈ ({0} : Finset ℕ) := h1 (Finset.mem_singleton_self 1)
    simp at h10
  have hwes0 : WES DB₀ w α = 0 := by
    rw [wes_eq, expSup_eq_zero_of_not_occurs]
    · exact zero_mul _
    · intro S hS; simp only [DB₀, List.mem_singleton] at hS; subst hS; exact hnot_occ0
  have hwes1 : WES ΔDB₁ w α = 1 := by
    rw [wes_eq, hsw, mul_one, expSup_eq]
    simp only [ΔDB₁, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    apply le_antisymm (S1.maxPrSeq_le_one α)
    let f : Fin α.events.length → Fin S1.events.length := fun _ ↦ ⟨0, by simp [S1]⟩
    have hf : StrictMono f := fun a b hab ↦ by
      have ha : a.val < 1 := by simpa [α] using a.isLt
      have hb : b.val < 1 := by simpa [α] using b.isLt
      have hlt : a.val < b.val := hab
      omega
    have hemb : S1.embProb α f = 1 := by
      rw [S1.embProb_eq]
      let k0 : Fin α.events.length := ⟨0, by simp [α]⟩
      have huniv : (Finset.univ : Finset (Fin α.events.length)) = {k0} := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        apply Fin.ext
        have hk : k.val < 1 := by simpa [α] using k.isLt
        change k.val = 0
        omega
      rw [huniv, Finset.prod_singleton]
      have hev : α.events[k0] = {1} := by simp [α, k0]
      have hse : S1.events[f k0] = e1 := rfl
      rw [hev, hse, UncertainEvent.eventProb_singleton]
      simp [e1]
    rw [← hemb]
    exact S1.embProb_le_maxPrSeq α hf
  have hwes_tot : WES (DB₀ ++ ΔDB₁ ++ ΔDB₂) w α = 2 := by
    rw [wes_append, wes_append, hwes0, hwes1]
    norm_num
  refine ⟨DB₀, ΔDB₁, ΔDB₂, w, α,
    2, (3 / 4 : ℝ), 2, (3 / 2 : ℝ), (1 / 2 : ℝ), 2, (3 / 2 : ℝ), (1 / 2 : ℝ),
    hw, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hα_ne, by linarith, ?_⟩
  dsimp only
  have hst0_none : (inUSPInit DB₀ w 2 (3 / 4)).tracked α = none := by
    dsimp only [inUSPInit]
    have hnot : α ∉ fusp DB₀ w (semiMinWES 2 (3 / 4)) := by
      rw [fusp_sound_and_complete DB₀ hwnn (by unfold semiMinWES; norm_num)]
      intro h
      have hge := h.2
      rw [hwes0] at hge
      unfold semiMinWES at hge
      norm_num at hge
    simp [hnot]
  have hmem_lfs : α ∈ fusp ΔDB₁ w (1 / 2) :=
    (fusp_sound_and_complete ΔDB₁ hwnn (by norm_num) α).mpr ⟨hα_ne, by linarith⟩
  have hin1_tr :
      (inUSPStep (inUSPInit DB₀ w 2 (3 / 4)) ΔDB₁ w 2 (3 / 2) (1 / 2)).tracked α = some 1 := by
    dsimp only [inUSPStep]
    rw [hst0_none]
    simp only [hmem_lfs, ↓reduceIte, hwes1]
  have hin1_pfs : α ∈ (inUSPStep (inUSPInit DB₀ w 2 (3 / 4)) ΔDB₁ w 2 (3 / 2) (1 / 2)).pfs :=
    ⟨1, hin1_tr, by norm_num, by norm_num⟩
  have hin2_tr :
      (inUSPStep (inUSPStep (inUSPInit DB₀ w 2 (3 / 4)) ΔDB₁ w 2 (3 / 2) (1 / 2))
        ΔDB₂ w 2 (3 / 2) (1 / 2)).tracked α = some 2 := by
    suffices ∀ st : InUSPState ℕ, st.tracked α = some 1 →
        (inUSPStep st ΔDB₂ w 2 (3 / 2) (1 / 2)).tracked α = some 2 from this _ hin1_tr
    intro st hst
    dsimp only [inUSPStep]
    rw [hst]
    have hwes2 : WES ΔDB₂ w α = 1 := hwes1
    rw [hwes2]
    norm_num
  have hin2_fs :
      α ∈ (inUSPStep (inUSPStep (inUSPInit DB₀ w 2 (3 / 4)) ΔDB₁ w 2 (3 / 2) (1 / 2))
        ΔDB₂ w 2 (3 / 2) (1 / 2)).fs :=
    ⟨2, hin2_tr, le_refl 2⟩
  have hsf1_none : (sfsOnlyStep (inUSPInit DB₀ w 2 (3 / 4)) ΔDB₁ w 2 (3 / 2)).tracked α = none := by
    dsimp only [sfsOnlyStep]
    rw [hst0_none]
  have hsf2_not :
      α ∉ (sfsOnlyStep (sfsOnlyStep (inUSPInit DB₀ w 2 (3 / 4)) ΔDB₁ w 2 (3 / 2))
        ΔDB₂ w 2 (3 / 2)).fs := by
    rintro ⟨v, hv, _⟩
    dsimp only at hv
    rw [hsf1_none] at hv
    simp at hv
  exact ⟨hin1_pfs, hin2_fs, hsf2_not⟩

end InUSP

end Papers.arxiv_2404_01347
