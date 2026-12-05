module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Guyot, "On state complexity for
   subword-closed languages", arXiv:2407.10355, https://arxiv.org/abs/2407.10355. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10355.Defs
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Root Operators on Upward-Closed Languages

This module formalizes Section 2.1 and the dividing-set lower bounds of Appendix A of Jérôme Guyot,
*On state complexity for subword-closed languages* (`arXiv:2407.10355`,
`main.tex:375-431, 1153-1218`).

## Main definitions

- `wordPow`: word power `x^k` (`(List.replicate k x).flatten`)
- `rootLang`, `sqrtLang`, `starRootLang`: `k`-th root `√[k]{L}`, square root `√L`, and
  union of positive roots `√[*]{L}` (`main.tex:379-386`)
- `restrictEmb`, `sqrtDividingSet`, `sqrtDividingRec`: recursive dividing-set family `ℱ_m` for
  `√(↑(V_m))` (`main.tex:1169-1218`)

## Main results

- `isUpwardClosed_rootLang`, `isUpwardClosed_starRootLang`: root operators preserve upward
  closedness (`main.tex:395`)
- `two_pow_le_quotientComplexity_rootLang_upClosure` (`k ≥ 2`) and
  `two_pow_le_quotientComplexity_starRootLang_upClosure`: exponential `2^n` lower bounds,
  together with `quotientComplexity_rootLang_one_upClosure` showing `k = 1` gives `n + 1`
  (`main.tex:412`)
- `leftQuotient_rootLang_upClosure_ne_of_inter_ne`: refined differing-alphabet quotient separation
  with extra-letter counterexample `quotient_diff_alph_sqrt_counterexample` (`main.tex:1153`)
- `isDividingSet_sqrt_step`, `sqrtDividingSet_spec`, and
  `better_dividing_set_counterexample`: inductive dividing-set construction (`main.tex:1169`)
- `pell_lower_bound_quotientComplexity_sqrt_upClosure`: `(1/√2 - 1/4)(√2 + 1)^n` lower bound
  (`main.tex:1205`)
-/

public section

namespace Papers.arxiv_2407_10355

open scoped List

variable {α : Type*}

/-! ### Word powers and root operators (`main.tex:379-399`) -/

/-- The `k`-fold concatenation `x^k` of a word `x`. -/
def wordPow (x : List α) (k : ℕ) : List α :=
  (List.replicate k x).flatten

/-- `x^0 = []`. -/
@[simp]
theorem wordPow_zero (x : List α) : wordPow x 0 = [] := by
  simp [wordPow]

/-- `x^(k + 1) = x ++ x^k`. -/
@[simp]
theorem wordPow_succ (x : List α) (k : ℕ) : wordPow x (k + 1) = x ++ wordPow x k := by
  simp only [wordPow, List.replicate_succ, List.flatten_cons]

/-- `x^1 = x`. -/
theorem wordPow_one (x : List α) : wordPow x 1 = x := by
  simp

/-- `x^2 = x ++ x`. -/
theorem wordPow_two (x : List α) : wordPow x 2 = x ++ x := by
  simp

/-- `x^(m + n) = x^m ++ x^n`. -/
theorem wordPow_add (x : List α) (m n : ℕ) : wordPow x (m + n) = wordPow x m ++ wordPow x n := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, ih, List.append_assoc]

/-- Length of `wordPow x k`. -/
@[simp]
theorem length_wordPow (x : List α) (k : ℕ) : (wordPow x k).length = k * x.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wordPow_succ, List.length_append, ih, Nat.succ_mul]
    omega

/-- Monotonicity of `wordPow` in the word under `(<+)`. -/
theorem wordPow_sublist_of_sublist {x y : List α} (h : x <+ y) (k : ℕ) :
    wordPow x k <+ wordPow y k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wordPow_succ, wordPow_succ]
    exact h.append ih

/-- Monotonicity of `wordPow` in the exponent under `(<+)`. -/
theorem wordPow_sublist_wordPow_of_le (x : List α) {m n : ℕ} (h : m ≤ n) :
    wordPow x m <+ wordPow x n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [wordPow_add]
  exact List.sublist_append_left _ _

/-- Letters occurring in `wordPow x k` for `k ≥ 1` are exactly the letters of `x`. -/
theorem mem_wordPow_iff {x : List α} {k : ℕ} {c : α} :
    c ∈ wordPow x k ↔ k ≠ 0 ∧ c ∈ x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wordPow_succ, List.mem_append, ih]
    constructor
    · rintro (hc | ⟨-, hc⟩) <;> exact ⟨Nat.succ_ne_zero k, hc⟩
    · rintro ⟨-, hc⟩
      exact Or.inl hc

/-- Filtering commutes with `wordPow`. -/
theorem filter_wordPow (p : α → Bool) (x : List α) (k : ℕ) :
    (wordPow x k).filter p = wordPow (x.filter p) k := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.filter_append, ih]

/-- Definition (`main.tex:379-386`): the `k`-th root `√[k]{L} = { x | x^k ∈ L }`. -/
def rootLang (k : ℕ) (L : Language α) : Language α :=
  { x | wordPow x k ∈ L }

/-- Definition (`main.tex:385`): the square root `√L = √[2]{L}`. -/
def sqrtLang (L : Language α) : Language α :=
  rootLang 2 L

/-- Definition (`main.tex:379-386`): the star root `√[*]{L} = ⋃_{k ≥ 1} √[k]{L}`. -/
def starRootLang (L : Language α) : Language α :=
  { x | ∃ k ≥ 1, wordPow x k ∈ L }

/-- Membership in `rootLang k L`. -/
@[simp]
theorem mem_rootLang {k : ℕ} {L : Language α} {x : List α} :
    x ∈ rootLang k L ↔ wordPow x k ∈ L :=
  Iff.rfl

/-- Membership in `sqrtLang L`. -/
@[simp]
theorem mem_sqrtLang {L : Language α} {x : List α} :
    x ∈ sqrtLang L ↔ x ++ x ∈ L := by
  simp [sqrtLang]

/-- Membership in `starRootLang L`. -/
@[simp]
theorem mem_starRootLang {L : Language α} {x : List α} :
    x ∈ starRootLang L ↔ ∃ k ≥ 1, wordPow x k ∈ L :=
  Iff.rfl

/-- Proposition (`main.tex:395-399`): if `L` is upward closed, then `√[k]{L}` is upward closed. -/
theorem isUpwardClosed_rootLang {L : Language α} (hL : IsUpwardClosed L) (k : ℕ) :
    IsUpwardClosed (rootLang k L) := by
  rw [isUpwardClosed_iff]
  intro x y hyx hy
  exact hL.superlist (wordPow_sublist_of_sublist hyx k) hy

/-- Proposition (`main.tex:395-399`): if `L` is upward closed, then `√[*]{L}` is upward closed. -/
theorem isUpwardClosed_starRootLang {L : Language α} (hL : IsUpwardClosed L) :
    IsUpwardClosed (starRootLang L) := by
  rw [isUpwardClosed_iff]
  rintro x y hyx ⟨k, hk, hy⟩
  exact ⟨k, hk, hL.superlist (wordPow_sublist_of_sublist hyx k) hy⟩

/-! ### Finite quotient sets for languages depending only on finitely many letters -/

/-- Filtering out letters not appearing in `w` preserves `w <+ u`. -/
theorem sublist_filter_iff_of_subset {w u : List α} (p : α → Bool)
    (hp : ∀ c ∈ w, p c = true) : w <+ u.filter p ↔ w <+ u := by
  constructor
  · intro h
    exact h.trans List.filter_sublist
  · intro h
    have hw : w.filter p = w := List.filter_eq_self.mpr hp
    rw [← hw]
    exact h.filter p

/-- Any upward-closed language `L` whose membership is invariant under filtering to a finite set
`S` has finitely many left quotients (without requiring `[Finite α]`). -/
theorem finite_quotientSet_of_filter_invariant [DecidableEq α] {L : Language α} (S : Finset α)
    (hL : IsUpwardClosed L)
    (hinv : ∀ x : List α, x ∈ L ↔ x.filter (fun c ↦ decide (c ∈ S)) ∈ L) :
    (quotientSet L).Finite := by
  let p : α → Bool := fun c ↦ decide (c ∈ S)
  let proj : List α → List S := fun x ↦
    x.filterMap fun c ↦ if h : c ∈ S then some ⟨c, h⟩ else none
  have hmap_proj : ∀ x : List α, (proj x).map Subtype.val = x.filter p := by
    intro x
    induction x with
    | nil => rfl
    | cons a x ih =>
      by_cases ha : a ∈ S
      · simp [proj, p, ha, ih]
      · simp [proj, p, ha, ih]
  have hproj_append : ∀ x y : List α, proj (x ++ y) = proj x ++ proj y := by
    intro x y
    apply List.map_injective_iff.mpr Subtype.val_injective
    rw [List.map_append, hmap_proj, hmap_proj, hmap_proj, List.filter_append]
  let L' : Language S := { u | u.map Subtype.val ∈ L }
  have hL'_up : IsUpwardClosed L' := by
    rw [isUpwardClosed_iff]
    intro u v hvu hv
    exact hL.superlist (hvu.map Subtype.val) hv
  have hL'_reg : L'.IsRegular := isRegular_of_isUpwardClosed hL'_up
  have hfin' : (quotientSet L').Finite := finite_quotientSet_of_isRegular hL'_reg
  have hpull : ∀ x : List α, L.leftQuotient x = { y | proj y ∈ L'.leftQuotient (proj x) } := by
    intro x
    ext y
    change x ++ y ∈ L ↔ (proj x ++ proj y).map Subtype.val ∈ L
    rw [← hproj_append, hmap_proj]
    exact hinv (x ++ y)
  have hsub : quotientSet L ⊆ (fun R : Language S ↦ ({ y : List α | proj y ∈ R } : Language α)) ''
      quotientSet L' := by
    rintro _ hR
    rcases mem_quotientSet.mp hR with ⟨x, rfl⟩
    exact ⟨L'.leftQuotient (proj x), mem_quotientSet.mpr ⟨proj x, rfl⟩, (hpull x).symm⟩
  exact (hfin'.image _).subset hsub

/-- `√[k]{↑(w)}` has finitely many left quotients over any alphabet `α`. -/
theorem finite_quotientSet_rootLang_upClosure (k : ℕ) (w : List α) :
    (quotientSet (rootLang k (upClosure ({w} : Language α)))).Finite := by
  classical
  refine finite_quotientSet_of_filter_invariant w.toFinset
    (isUpwardClosed_rootLang (isUpwardClosed_upClosure _) k) fun x ↦ ?_
  simp only [mem_rootLang, mem_upClosure_singleton]
  rw [← filter_wordPow]
  exact (sublist_filter_iff_of_subset _ fun c hc ↦ decide_eq_true (List.mem_toFinset.mpr hc)).symm

/-- `√[*]{↑(w)}` has finitely many left quotients over any alphabet `α`. -/
theorem finite_quotientSet_starRootLang_upClosure (w : List α) :
    (quotientSet (starRootLang (upClosure ({w} : Language α)))).Finite := by
  classical
  refine finite_quotientSet_of_filter_invariant w.toFinset
    (isUpwardClosed_starRootLang (isUpwardClosed_upClosure _)) fun x ↦ ?_
  simp only [mem_starRootLang, mem_upClosure_singleton]
  constructor <;> rintro ⟨k, hk, hsub⟩ <;> refine ⟨k, hk, ?_⟩
  · rw [← filter_wordPow]
    exact (sublist_filter_iff_of_subset _
      fun c hc ↦ decide_eq_true (List.mem_toFinset.mpr hc)).mpr hsub
  · rw [← filter_wordPow] at hsub
    exact (sublist_filter_iff_of_subset _
      fun c hc ↦ decide_eq_true (List.mem_toFinset.mpr hc)).mp hsub

/-! ### Differing-alphabet separation and `2^n` lower bound (`main.tex:412-428, 1153-1167`) -/

/-- Key letter-removal separation lemma: if `c ∈ V_n` occurs in `v` but not in `w`, then letting
`x` be `V_n` with `c` removed yields `V_n <+ (v ++ x)^k` for all `k ≥ 2` and `¬(V_n <+ (w ++ x)^k)`
for all `k : ℕ`. -/
theorem exists_sep_of_mem_distinctWord {n : ℕ} (a : Fin n ↪ α) {v w : List α} {c : α}
    (hcV : c ∈ distinctWord a) (hcv : c ∈ v) (hcw : c ∉ w) :
    ∃ x : List α,
      (∀ k ≥ 2, distinctWord a <+ wordPow (v ++ x) k) ∧
      (∀ k : ℕ, ¬(distinctWord a <+ wordPow (w ++ x) k)) := by
  rcases List.append_of_mem hcV with ⟨u₁, u₂, hEq⟩
  have hnd : (u₁ ++ c :: u₂).Nodup := hEq ▸ nodup_distinctWord a
  have hc_not_u₁ : c ∉ u₁ := by
    intro h
    rw [List.nodup_append] at hnd
    exact hnd.2.2 c h c List.mem_cons_self rfl
  have hc_not_u₂ : c ∉ u₂ := by
    rw [List.nodup_append] at hnd
    exact (List.nodup_cons.mp hnd.2.1).1
  refine ⟨u₁ ++ u₂, ?_, ?_⟩
  · intro k hk
    have h2 : distinctWord a <+ wordPow (v ++ (u₁ ++ u₂)) 2 := by
      rw [hEq, wordPow_two]
      have h1 : u₁ <+ v ++ (u₁ ++ u₂) :=
        (List.sublist_append_left u₁ u₂).trans (List.sublist_append_right v (u₁ ++ u₂))
      have h2' : [c] <+ v := List.singleton_sublist.mpr hcv
      have h3 : u₂ <+ u₁ ++ u₂ := List.sublist_append_right u₁ u₂
      have h4 : c :: u₂ <+ v ++ (u₁ ++ u₂) := by
        simpa using h2'.append h3
      exact h1.append h4
    exact h2.trans (wordPow_sublist_wordPow_of_le _ hk)
  · intro k hsub
    have hmem : c ∈ wordPow (w ++ (u₁ ++ u₂)) k := hsub.subset hcV
    rcases mem_wordPow_iff.mp hmem with ⟨-, hmem'⟩
    simp only [List.mem_append] at hmem'
    rcases hmem' with h | h | h
    · exact hcw h
    · exact hc_not_u₁ h
    · exact hc_not_u₂ h

/-- Sharp Proposition `quotient_diff_alph_sqrt` (`main.tex:1153-1157`): if `v` and `w` disagree on
the letters of `V_n`, then for every `k ≥ 2`, `√[k]{↑(V_n)} / v ≠ √[k]{↑(V_n)} / w`, and
similarly for `√[*]{↑(V_n)}`. -/
theorem leftQuotient_rootLang_upClosure_ne_of_inter_ne {n : ℕ} (a : Fin n ↪ α)
    {v w : List α}
    (hne : wordAlphabet v ∩ wordAlphabet (distinctWord a) ≠
      wordAlphabet w ∩ wordAlphabet (distinctWord a)) :
    (∀ k ≥ 2,
      (rootLang k (upClosure ({distinctWord a} : Language α))).leftQuotient v ≠
      (rootLang k (upClosure ({distinctWord a} : Language α))).leftQuotient w) ∧
    ((starRootLang (upClosure ({distinctWord a} : Language α))).leftQuotient v ≠
      (starRootLang (upClosure ({distinctWord a} : Language α))).leftQuotient w) := by
  have hex : ∃ c ∈ distinctWord a, (c ∈ v ∧ c ∉ w) ∨ (c ∈ w ∧ c ∉ v) := by
    by_contra h
    push Not at h
    apply hne
    ext c
    simp only [Set.mem_inter_iff, mem_wordAlphabet]
    constructor
    · rintro ⟨hcv, hcV⟩
      exact ⟨(h c hcV).1 hcv, hcV⟩
    · rintro ⟨hcw, hcV⟩
      exact ⟨(h c hcV).2 hcw, hcV⟩
  rcases hex with ⟨c, hcV, ⟨hcv, hcw⟩ | ⟨hcw, hcv⟩⟩
  · rcases exists_sep_of_mem_distinctWord a hcV hcv hcw with ⟨x, hpos, hneg⟩
    refine ⟨fun k hk heq ↦ ?_, fun heq ↦ ?_⟩
    · have hx : x ∈ (rootLang k (upClosure ({distinctWord a} : Language α))).leftQuotient v := by
        rw [Language.mem_leftQuotient, mem_rootLang, mem_upClosure_singleton]
        exact hpos k hk
      rw [heq, Language.mem_leftQuotient, mem_rootLang, mem_upClosure_singleton] at hx
      exact hneg k hx
    · have hx : x ∈ (starRootLang (upClosure ({distinctWord a} : Language α))).leftQuotient v := by
        rw [Language.mem_leftQuotient, mem_starRootLang]
        exact ⟨2, by omega, mem_upClosure_singleton.mpr (hpos 2 le_rfl)⟩
      rw [heq, Language.mem_leftQuotient, mem_starRootLang] at hx
      rcases hx with ⟨k, -, hk⟩
      exact hneg k (mem_upClosure_singleton.mp hk)
  · rcases exists_sep_of_mem_distinctWord a hcV hcw hcv with ⟨x, hpos, hneg⟩
    refine ⟨fun k hk heq ↦ ?_, fun heq ↦ ?_⟩
    · have hx : x ∈ (rootLang k (upClosure ({distinctWord a} : Language α))).leftQuotient w := by
        rw [Language.mem_leftQuotient, mem_rootLang, mem_upClosure_singleton]
        exact hpos k hk
      rw [← heq, Language.mem_leftQuotient, mem_rootLang, mem_upClosure_singleton] at hx
      exact hneg k hx
    · have hx : x ∈ (starRootLang (upClosure ({distinctWord a} : Language α))).leftQuotient w := by
        rw [Language.mem_leftQuotient, mem_starRootLang]
        exact ⟨2, by omega, mem_upClosure_singleton.mpr (hpos 2 le_rfl)⟩
      rw [← heq, Language.mem_leftQuotient, mem_starRootLang] at hx
      rcases hx with ⟨k, -, hk⟩
      exact hneg k (mem_upClosure_singleton.mp hk)

/-- Corollary (`main.tex:1153-1157`) for words over `Σ(V_n)`: if `Σ(v), Σ(w) ⊆ Σ(V_n)` and
`Σ(v) ≠ Σ(w)`, then `√(↑(V_n)) / v ≠ √(↑(V_n)) / w`. -/
theorem leftQuotient_sqrt_upClosure_ne_of_alphabet_ne {n : ℕ} (a : Fin n ↪ α)
    {v w : List α}
    (hv : wordAlphabet v ⊆ wordAlphabet (distinctWord a))
    (hw : wordAlphabet w ⊆ wordAlphabet (distinctWord a))
    (hne : wordAlphabet v ≠ wordAlphabet w) :
    (sqrtLang (upClosure ({distinctWord a} : Language α))).leftQuotient v ≠
      (sqrtLang (upClosure ({distinctWord a} : Language α))).leftQuotient w := by
  have hinter : wordAlphabet v ∩ wordAlphabet (distinctWord a) ≠
      wordAlphabet w ∩ wordAlphabet (distinctWord a) := by
    rwa [Set.inter_eq_left.mpr hv, Set.inter_eq_left.mpr hw]
  exact (leftQuotient_rootLang_upClosure_ne_of_inter_ne a hinter).1 2 le_rfl

/-- Counterexample showing why `quotient_diff_alph_sqrt` (`main.tex:1153-1157`) requires the
differing letter to belong to `Σ(V_n)`: over `Fin 2` with `V_1 = [0]`, `[1]` and `[]` have
different alphabets yet identical quotients in `√(↑(V_1))`. -/
theorem quotient_diff_alph_sqrt_counterexample :
    let a : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩
    wordAlphabet ([1] : List (Fin 2)) ≠ wordAlphabet ([] : List (Fin 2)) ∧
      (sqrtLang (upClosure ({distinctWord a} : Language (Fin 2)))).leftQuotient [1] =
        (sqrtLang (upClosure ({distinctWord a} : Language (Fin 2)))).leftQuotient [] := by
  intro a
  have hVa : distinctWord a = [0] := by
    rw [distinctWord_eq_ofFn]
    rfl
  refine ⟨?_, ?_⟩
  · intro h
    have : (1 : Fin 2) ∈ wordAlphabet ([] : List (Fin 2)) :=
      h ▸ (mem_wordAlphabet.mpr (List.mem_singleton_self 1))
    simp at this
  · ext y
    simp only [Language.mem_leftQuotient, mem_sqrtLang, mem_upClosure_singleton, hVa,
      List.nil_append, List.singleton_sublist, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ((h | h) | (h | h))
      · exact absurd h (by decide)
      · exact Or.inl h
      · exact absurd h (by decide)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

/-- Two subwords of a duplicate-free word with the same set of letters are equal. -/
theorem eq_of_sublist_of_wordAlphabet_eq {u v w : List α} (hw : w.Nodup)
    (hu : u <+ w) (hv : v <+ w) (halph : wordAlphabet u = wordAlphabet v) : u = v := by
  induction hw generalizing u v with
  | nil =>
    rw [List.sublist_nil.mp hu, List.sublist_nil.mp hv]
  | @cons c l hcl _ ih =>
    cases hu with
    | cons _ hu' =>
      cases hv with
      | cons _ hv' =>
        exact ih hu' hv' halph
      | cons_cons _ hv' =>
        exfalso
        have hc : c ∈ wordAlphabet u := halph ▸ mem_wordAlphabet.mpr List.mem_cons_self
        exact hcl c (hu'.subset (mem_wordAlphabet.mp hc)) rfl
    | cons_cons _ hu' =>
      cases hv with
      | cons _ hv' =>
        exfalso
        have hc : c ∈ wordAlphabet v := halph ▸ mem_wordAlphabet.mpr List.mem_cons_self
        exact hcl c (hv'.subset (mem_wordAlphabet.mp hc)) rfl
      | cons_cons _ hv' =>
        congr 1
        refine ih hu' hv' ?_
        ext x
        simp only [mem_wordAlphabet]
        have hmem := Set.ext_iff.mp halph x
        simp only [mem_wordAlphabet, List.mem_cons] at hmem
        constructor
        · intro hx
          have hxc : x ≠ c := fun heq ↦ hcl x (hu'.subset hx) heq.symm
          exact (hmem.mp (Or.inr hx)).resolve_left hxc
        · intro hx
          have hxc : x ≠ c := fun heq ↦ hcl x (hv'.subset hx) heq.symm
          exact (hmem.mpr (Or.inr hx)).resolve_left hxc

/-- Sharp Proposition `prop-2-n-quotients` (`main.tex:412-415`): for any `k ≥ 2`,
`κ(√[k]{↑(V_n)}) ≥ 2^n`. -/
theorem two_pow_le_quotientComplexity_rootLang_upClosure {n : ℕ} (a : Fin n ↪ α)
    {k : ℕ} (hk : 2 ≤ k) :
    2 ^ n ≤ quotientComplexity (rootLang k (upClosure ({distinctWord a} : Language α))) := by
  classical
  let V := distinctWord a
  let F : Finset (List α) := V.sublists'.toFinset
  have hnd_sub : V.sublists'.Nodup := nodup_sublists'_of_nodup (nodup_distinctWord a)
  have hFcard : Nat.card (F : Set (List α)) = 2 ^ n := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd_sub,
      List.length_sublists', length_distinctWord]
  have hdiv : IsDividingSet (rootLang k (upClosure ({V} : Language α))) (F : Set (List α)) := by
    rw [isDividingSet_iff]
    intro u hu v hv hne
    have hu' : u <+ V := List.mem_sublists'.mp (List.mem_toFinset.mp hu)
    have hv' : v <+ V := List.mem_sublists'.mp (List.mem_toFinset.mp hv)
    have halph : wordAlphabet u ≠ wordAlphabet v := fun heq ↦
      hne (eq_of_sublist_of_wordAlphabet_eq (nodup_distinctWord a) hu' hv' heq)
    have hinter : wordAlphabet u ∩ wordAlphabet V ≠ wordAlphabet v ∩ wordAlphabet V := by
      rwa [Set.inter_eq_left.mpr (wordAlphabet_subset_of_sublist hu'),
        Set.inter_eq_left.mpr (wordAlphabet_subset_of_sublist hv')]
    exact (leftQuotient_rootLang_upClosure_ne_of_inter_ne a hinter).1 k hk
  rw [← hFcard]
  exact dividingSet_card_le_quotientComplexity (finite_quotientSet_rootLang_upClosure k V) hdiv

/-- Second part of Proposition `prop-2-n-quotients` (`main.tex:412-415`):
`κ(√[*]{↑(V_n)}) ≥ 2^n`. -/
theorem two_pow_le_quotientComplexity_starRootLang_upClosure {n : ℕ} (a : Fin n ↪ α) :
    2 ^ n ≤ quotientComplexity (starRootLang (upClosure ({distinctWord a} : Language α))) := by
  classical
  let V := distinctWord a
  let F : Finset (List α) := V.sublists'.toFinset
  have hnd_sub : V.sublists'.Nodup := nodup_sublists'_of_nodup (nodup_distinctWord a)
  have hFcard : Nat.card (F : Set (List α)) = 2 ^ n := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd_sub,
      List.length_sublists', length_distinctWord]
  have hdiv : IsDividingSet (starRootLang (upClosure ({V} : Language α))) (F : Set (List α)) := by
    rw [isDividingSet_iff]
    intro u hu v hv hne
    have hu' : u <+ V := List.mem_sublists'.mp (List.mem_toFinset.mp hu)
    have hv' : v <+ V := List.mem_sublists'.mp (List.mem_toFinset.mp hv)
    have halph : wordAlphabet u ≠ wordAlphabet v := fun heq ↦
      hne (eq_of_sublist_of_wordAlphabet_eq (nodup_distinctWord a) hu' hv' heq)
    have hinter : wordAlphabet u ∩ wordAlphabet V ≠ wordAlphabet v ∩ wordAlphabet V := by
      rwa [Set.inter_eq_left.mpr (wordAlphabet_subset_of_sublist hu'),
        Set.inter_eq_left.mpr (wordAlphabet_subset_of_sublist hv')]
    exact (leftQuotient_rootLang_upClosure_ne_of_inter_ne a hinter).2
  rw [← hFcard]
  exact dividingSet_card_le_quotientComplexity (finite_quotientSet_starRootLang_upClosure V) hdiv

/-- Exact state complexity of `↑(w)` for any word `w`: `κ(↑(w)) = |w| + 1`. -/
theorem quotientComplexity_upClosure_singleton (w : List α) :
    quotientComplexity (upClosure ({w} : Language α)) = w.length + 1 := by
  have hquot : ∀ x : List α, ∃ k ≤ w.length,
      (upClosure ({w} : Language α)).leftQuotient x = upClosure ({w.drop k} : Language α) := by
    intro x
    classical
    let S : Finset ℕ := (Finset.range (w.length + 1)).filter fun k ↦ w.take k <+ x
    have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨by simp, List.nil_sublist _⟩⟩
    let k := S.max' hSne
    have hkmem : k ∈ S := Finset.max'_mem S hSne
    have hk_le : k ≤ w.length :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hkmem).1)
    have hk_sub : w.take k <+ x := (Finset.mem_filter.mp hkmem).2
    refine ⟨k, hk_le, ?_⟩
    ext y
    simp only [Language.mem_leftQuotient, mem_upClosure_singleton]
    constructor
    · intro hxy
      rcases List.sublist_append_iff.mp hxy with ⟨u, v, huv, hux, hvy⟩
      have hu_len : u.length ≤ k := by
        have hu_le : u.length ≤ w.length := by
          have := congrArg List.length huv
          simp only [List.length_append] at this
          omega
        have hu_take : u = w.take u.length := by
          rw [huv, List.take_left]
        have hu_mem : u.length ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hu_le), hu_take ▸ hux⟩
        exact Finset.le_max' S u.length hu_mem
      have hdrop : w.drop k <+ v := by
        have hv_eq : v = w.drop u.length := by
          rw [huv, List.drop_left]
        rw [hv_eq, ← Nat.add_sub_of_le hu_len, ← List.drop_drop]
        exact List.drop_sublist (k - u.length) (w.drop u.length)
      exact hdrop.trans hvy
    · intro hy
      rw [← List.take_append_drop k w]
      exact hk_sub.append hy
  have htake : ∀ k ≤ w.length,
      (upClosure ({w} : Language α)).leftQuotient (w.take k) =
        upClosure ({w.drop k} : Language α) := by
    intro k hk
    ext y
    simp only [Language.mem_leftQuotient, mem_upClosure_singleton]
    constructor
    · intro hxy
      rcases List.sublist_append_iff.mp hxy with ⟨u, v, huv, hux, hvy⟩
      have hu_len : u.length ≤ k := by
        have := hux.length_le
        rwa [List.length_take_of_le hk] at this
      have hdrop : w.drop k <+ v := by
        have hv_eq : v = w.drop u.length := by
          rw [huv, List.drop_left]
        rw [hv_eq, ← Nat.add_sub_of_le hu_len, ← List.drop_drop]
        exact List.drop_sublist (k - u.length) (w.drop u.length)
      exact hdrop.trans hvy
    · intro hy
      conv_lhs => rw [← List.take_append_drop k w]
      exact (List.Sublist.refl _).append hy
  have hRange : quotientSet (upClosure ({w} : Language α)) =
      Set.range fun k : Fin (w.length + 1) ↦ upClosure ({w.drop k.1} : Language α) := by
    ext R
    rw [mem_quotientSet]
    constructor
    · rintro ⟨x, rfl⟩
      rcases hquot x with ⟨k, hk, hEq⟩
      exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, hEq.symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨w.take k.1, htake k.1 (Nat.lt_succ_iff.mp k.2)⟩
  have hinj : Function.Injective
      (fun k : Fin (w.length + 1) ↦ upClosure ({w.drop k.1} : Language α)) := by
    intro i j hij
    have hEq : upClosure ({w.drop i.1} : Language α) = upClosure ({w.drop j.1} : Language α) := hij
    have h₁ : w.drop j.1 <+ w.drop i.1 := by
      have : w.drop i.1 ∈ upClosure ({w.drop j.1} : Language α) := by
        rw [← hEq]
        exact mem_upClosure_singleton.mpr (List.Sublist.refl _)
      exact mem_upClosure_singleton.mp this
    have h₂ : w.drop i.1 <+ w.drop j.1 := by
      have : w.drop j.1 ∈ upClosure ({w.drop i.1} : Language α) := by
        rw [hEq]
        exact mem_upClosure_singleton.mpr (List.Sublist.refl _)
      exact mem_upClosure_singleton.mp this
    have hlen₁ := h₁.length_le
    have hlen₂ := h₂.length_le
    simp only [List.length_drop] at hlen₁ hlen₂
    exact Fin.ext (by omega)
  rw [quotientComplexity_eq_ncard, hRange, Set.ncard_range_of_injective hinj,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Counterexample for Proposition `prop-2-n-quotients` (`main.tex:412-415`) at `k = 1`:
for all `n`, `κ(√[1]{↑(V_n)}) = n + 1`, which is strictly smaller than `2^n` whenever `n ≥ 2`. -/
theorem quotientComplexity_rootLang_one_upClosure {n : ℕ} (a : Fin n ↪ α) :
    quotientComplexity (rootLang 1 (upClosure ({distinctWord a} : Language α))) = n + 1 := by
  have hEq : rootLang 1 (upClosure ({distinctWord a} : Language α)) =
      upClosure ({distinctWord a} : Language α) := by
    ext x
    simp
  rw [hEq, quotientComplexity_upClosure_singleton, length_distinctWord]

/-- Concrete `k = 1, n = 2` counterexample showing `κ(√[1]{↑(V_2)}) = 3 < 4 = 2^2`. -/
theorem prop_2_n_quotients_counterexample_k_eq_one :
    let a : Fin 2 ↪ Fin 2 := (Equiv.refl (Fin 2)).toEmbedding
    quotientComplexity (rootLang 1 (upClosure ({distinctWord a} : Language (Fin 2)))) = 3 ∧
      quotientComplexity (rootLang 1 (upClosure ({distinctWord a} : Language (Fin 2)))) <
        2 ^ 2 := by
  intro a
  rw [quotientComplexity_rootLang_one_upClosure]
  omega

/-! ### Improved `2.41^n` lower bound via recursive dividing sets (`main.tex:1169-1218`) -/

/-- Restricting a letter embedding `a : Fin N ↪ α` to its first `m ≤ N` letters. -/
def restrictEmb {N : ℕ} (a : Fin N ↪ α) {m : ℕ} (hm : m ≤ N) : Fin m ↪ α :=
  ⟨fun i ↦ a ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj (a.injective h))⟩

/-- `distinctWord` of `restrictEmb` extends by appending the next letter `a ⟨m, hm⟩`. -/
theorem distinctWord_restrictEmb_succ {N : ℕ} (a : Fin N ↪ α) {m : ℕ} (hm : m + 1 ≤ N) :
    distinctWord (restrictEmb a hm) =
      distinctWord (restrictEmb a (Nat.le_of_succ_le hm)) ++ [a ⟨m, hm⟩] := by
  rw [distinctWord_eq_ofFn, distinctWord_eq_ofFn, List.ofFn_succ', List.concat_eq_append]
  rfl

/-- `distinctWord (restrictEmb a le_rfl) = distinctWord a`. -/
theorem distinctWord_restrictEmb_refl {N : ℕ} (a : Fin N ↪ α) :
    distinctWord (restrictEmb a le_rfl) = distinctWord a := by
  rw [distinctWord_eq_ofFn, distinctWord_eq_ofFn]
  rfl

/-- Dropping occurrences of a fresh letter `c ∉ w` from the interior of `u` when `u` ends with
`c`: `w ++ [c] <+ u ++ [c] ↔ w <+ u.filter (· ≠ c)`. -/
private theorem sublist_append_singleton_filter {w u : List α} {c : α} [DecidableEq α]
    (hcw : c ∉ w) :
    w ++ [c] <+ u ++ [c] ↔ w <+ u.filter (· ≠ c) := by
  constructor
  · intro h
    rcases exists_split_of_append_sublist h with ⟨j, hj, hwj, hcj⟩
    have hj_le : j ≤ u.length := by
      by_contra hgt
      have hj_eq : j = u.length + 1 := by
        simp only [List.length_append, List.length_singleton] at hj
        omega
      subst hj_eq
      rw [List.drop_eq_nil_of_le (by simp)] at hcj
      exact List.not_mem_nil (hcj.subset List.mem_cons_self)
    rw [List.take_append_of_le_length hj_le] at hwj
    exact (sublist_filter_iff_of_subset (fun x ↦ decide (x ≠ c))
      (fun x hx ↦ decide_eq_true fun heq ↦ hcw (heq ▸ hx))).mpr (hwj.trans (List.take_sublist j u))
  · intro h
    have h' : w <+ u := h.trans List.filter_sublist
    exact h'.append (List.Sublist.refl [c])

/-- Filtering a separating witness `z` to `Σ(V_m)` preserves separation in `√(↑(V_m))`. -/
private theorem exists_sep_subset_alphabet {m : ℕ} (a : Fin m ↪ α) {u v : List α}
    (hu : wordAlphabet u ⊆ wordAlphabet (distinctWord a))
    (hv : wordAlphabet v ⊆ wordAlphabet (distinctWord a))
    (hne : (sqrtLang (upClosure ({distinctWord a} : Language α))).leftQuotient u ≠
      (sqrtLang (upClosure ({distinctWord a} : Language α))).leftQuotient v) :
    ∃ z : List α, wordAlphabet z ⊆ wordAlphabet (distinctWord a) ∧
      ((distinctWord a <+ (u ++ z) ++ (u ++ z) ∧ ¬(distinctWord a <+ (v ++ z) ++ (v ++ z))) ∨
       (¬(distinctWord a <+ (u ++ z) ++ (u ++ z)) ∧ distinctWord a <+ (v ++ z) ++ (v ++ z))) := by
  classical
  have hex : ∃ z : List α,
      (distinctWord a <+ (u ++ z) ++ (u ++ z) ∧ ¬(distinctWord a <+ (v ++ z) ++ (v ++ z))) ∨
      (¬(distinctWord a <+ (u ++ z) ++ (u ++ z)) ∧ distinctWord a <+ (v ++ z) ++ (v ++ z)) := by
    by_contra h
    push Not at h
    apply hne
    ext z
    specialize h z
    simp only [Language.mem_leftQuotient, mem_sqrtLang, mem_upClosure_singleton]
    tauto
  rcases hex with ⟨z, hz⟩
  let p : α → Bool := fun c ↦ decide (c ∈ distinctWord a)
  have hu_f : u.filter p = u := List.filter_eq_self.mpr fun c hc ↦
    decide_eq_true (mem_wordAlphabet.mp (hu (mem_wordAlphabet.mpr hc)))
  have hv_f : v.filter p = v := List.filter_eq_self.mpr fun c hc ↦
    decide_eq_true (mem_wordAlphabet.mp (hv (mem_wordAlphabet.mpr hc)))
  have hpV : ∀ c ∈ distinctWord a, p c = true := fun c hc ↦ decide_eq_true hc
  refine ⟨z.filter p, fun c hc ↦ mem_wordAlphabet.mpr
    (of_decide_eq_true (List.mem_filter.mp (mem_wordAlphabet.mp hc)).2), ?_⟩
  have huf : ((u ++ z) ++ (u ++ z)).filter p = (u ++ z.filter p) ++ (u ++ z.filter p) := by
    simp [List.filter_append, hu_f]
  have hvf : ((v ++ z) ++ (v ++ z)).filter p = (v ++ z.filter p) ++ (v ++ z.filter p) := by
    simp [List.filter_append, hv_f]
  rw [← huf, sublist_filter_iff_of_subset p hpV, ← hvf, sublist_filter_iff_of_subset p hpV]
  exact hz

/-- Sharp Proposition `better_dividing_set_sqrt_down` (`main.tex:1169-1203`): inductive step
constructing a dividing set for `√(↑(V_{m+2}))` from dividing sets `F₁` for `√(↑(V_m))` and `F₂`
for `√(↑(V_{m+1}))`. -/
theorem isDividingSet_sqrt_step {N m : ℕ} (a : Fin N ↪ α) (hm : m + 2 ≤ N)
    {F₁ F₂ : Set (List α)}
    (hF₂_div : IsDividingSet
      (sqrtLang (upClosure ({distinctWord (restrictEmb a (by omega : m + 1 ≤ N))} : Language α)))
      F₂)
    (hF₁_alph : ∀ w ∈ F₁, wordAlphabet w ⊆
      wordAlphabet (distinctWord (restrictEmb a (by omega : m ≤ N))))
    (hF₂_alph : ∀ w ∈ F₂, wordAlphabet w ⊆
      wordAlphabet (distinctWord (restrictEmb a (by omega : m + 1 ≤ N))))
    (hF₁_sub : ∀ w ∈ F₁, w ≠ distinctWord (restrictEmb a (by omega : m ≤ N)) →
      ¬(distinctWord (restrictEmb a (by omega : m ≤ N)) <+ w))
    (hstep : (fun u ↦ u ++ [a ⟨m, by omega⟩]) '' F₁ ⊆ F₂) :
    IsDividingSet (sqrtLang (upClosure ({distinctWord (restrictEmb a hm)} : Language α)))
      (F₂ ∪ (fun u ↦ u ++ [a ⟨m + 1, by omega⟩]) '' F₂ ∪
        (fun u ↦ a ⟨m + 1, by omega⟩ :: u ++ [a ⟨m, by omega⟩]) ''
          (F₁ \ {distinctWord (restrictEmb a (by omega : m ≤ N))})) := by
  classical
  let a₀ : Fin m ↪ α := restrictEmb a (by omega)
  let a₁ : Fin (m + 1) ↪ α := restrictEmb a (by omega)
  let a₂ : Fin (m + 2) ↪ α := restrictEmb a hm
  let V₀ := distinctWord a₀
  let V₁ := distinctWord a₁
  let V₂ := distinctWord a₂
  let c₁ := a ⟨m, by omega⟩
  let c₂ := a ⟨m + 1, by omega⟩
  have hV₁ : V₁ = V₀ ++ [c₁] := distinctWord_restrictEmb_succ a (by omega)
  have hV₂ : V₂ = V₁ ++ [c₂] := distinctWord_restrictEmb_succ a hm
  have hc₂_not_V₁ : c₂ ∉ V₁ := by
    intro h
    rcases (mem_distinctWord a₁).mp h with ⟨i, hi⟩
    have := Fin.mk.inj (a.injective hi)
    omega
  have hc₁_not_V₀ : c₁ ∉ V₀ := by
    intro h
    rcases (mem_distinctWord a₀).mp h with ⟨i, hi⟩
    have := Fin.mk.inj (a.injective hi)
    omega
  have hc₂_not_V₀ : c₂ ∉ V₀ := fun h ↦ hc₂_not_V₁ (hV₁ ▸ List.mem_append_left [c₁] h)
  have hc₂_ne_c₁ : c₂ ≠ c₁ := fun h ↦ by
    have := Fin.mk.inj (a.injective h)
    omega
  have hc₂_in_V₂ : c₂ ∈ V₂ := by
    rw [hV₂]
    exact List.mem_append_right _ List.mem_cons_self
  have hsep_not_c₂ : ∀ {u v : List α}, c₂ ∉ u → c₂ ∈ v →
      (sqrtLang (upClosure ({V₂} : Language α))).leftQuotient u ≠
      (sqrtLang (upClosure ({V₂} : Language α))).leftQuotient v := by
    intro u v hu hv
    apply (leftQuotient_rootLang_upClosure_ne_of_inter_ne a₂ _).1 2 le_rfl
    intro heq
    have : c₂ ∈ wordAlphabet u ∩ wordAlphabet V₂ :=
      heq ▸ ⟨mem_wordAlphabet.mpr hv, mem_wordAlphabet.mpr hc₂_in_V₂⟩
    exact hu (mem_wordAlphabet.mp this.1)
  have hfilt_c₂ : ∀ (w : List α), wordAlphabet w ⊆ wordAlphabet V₁ →
      w.filter (· ≠ c₂) = w := fun w hw ↦
    List.filter_eq_self.mpr fun x hx ↦
      decide_eq_true fun heq ↦ hc₂_not_V₁ (heq ▸ mem_wordAlphabet.mp (hw (mem_wordAlphabet.mpr hx)))
  have hlift₁ : ∀ {u v u' v' : List α},
      u' ∈ F₂ → v' ∈ F₂ → u' ≠ v' →
      u.filter (· ≠ c₂) = u' → v.filter (· ≠ c₂) = v' →
      (sqrtLang (upClosure ({V₂} : Language α))).leftQuotient u ≠
      (sqrtLang (upClosure ({V₂} : Language α))).leftQuotient v := by
    intro u v u' v' hu' hv' hne hu_f hv_f heq
    rcases exists_sep_subset_alphabet a₁ (hF₂_alph u' hu') (hF₂_alph v' hv')
      (isDividingSet_iff.mp hF₂_div hu' hv' hne) with ⟨z, hz_alph, ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩⟩
    · have hz_f : z.filter (· ≠ c₂) = z := hfilt_c₂ z hz_alph
      have hmem : z ++ [c₂] ∈ (sqrtLang (upClosure ({V₂} : Language α))).leftQuotient u := by
        simp only [Language.mem_leftQuotient, mem_sqrtLang, mem_upClosure_singleton]
        rw [hV₂, show (u ++ (z ++ [c₂])) ++ (u ++ (z ++ [c₂])) =
            (u ++ z ++ [c₂] ++ u ++ z) ++ [c₂] by simp [List.append_assoc]]
        rw [sublist_append_singleton_filter hc₂_not_V₁]
        simp only [List.filter_append, hu_f, hz_f, List.filter_cons, ne_eq, not_true_eq_false,
          decide_false, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
        simpa [List.append_assoc] using hpos
      rw [heq] at hmem
      simp only [Language.mem_leftQuotient, mem_sqrtLang, mem_upClosure_singleton] at hmem
      rw [hV₂, show (v ++ (z ++ [c₂])) ++ (v ++ (z ++ [c₂])) =
          (v ++ z ++ [c₂] ++ v ++ z) ++ [c₂] by simp [List.append_assoc]] at hmem
      rw [sublist_append_singleton_filter hc₂_not_V₁] at hmem
      simp only [List.filter_append, hv_f, hz_f, List.filter_cons, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil] at hmem
      exact hneg (by simpa [List.append_assoc] using hmem)
    · have hz_f : z.filter (· ≠ c₂) = z := hfilt_c₂ z hz_alph
      have hmem : z ++ [c₂] ∈ (sqrtLang (upClosure ({V₂} : Language α))).leftQuotient v := by
        simp only [Language.mem_leftQuotient, mem_sqrtLang, mem_upClosure_singleton]
        rw [hV₂, show (v ++ (z ++ [c₂])) ++ (v ++ (z ++ [c₂])) =
            (v ++ z ++ [c₂] ++ v ++ z) ++ [c₂] by simp [List.append_assoc]]
        rw [sublist_append_singleton_filter hc₂_not_V₁]
        simp only [List.filter_append, hv_f, hz_f, List.filter_cons, ne_eq, not_true_eq_false,
          decide_false, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
        simpa [List.append_assoc] using hpos
      rw [← heq] at hmem
      simp only [Language.mem_leftQuotient, mem_sqrtLang, mem_upClosure_singleton] at hmem
      rw [hV₂, show (u ++ (z ++ [c₂])) ++ (u ++ (z ++ [c₂])) =
          (u ++ z ++ [c₂] ++ u ++ z) ++ [c₂] by simp [List.append_assoc]] at hmem
      rw [sublist_append_singleton_filter hc₂_not_V₁] at hmem
      simp only [List.filter_append, hu_f, hz_f, List.filter_cons, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil] at hmem
      exact hneg (by simpa [List.append_assoc] using hmem)
  have hCB_eq : ∀ {x'' : List α}, x'' ∈ F₁ → x'' ≠ V₀ →
      (sqrtLang (upClosure ({V₂} : Language α))).leftQuotient (c₂ :: x'' ++ [c₁]) ≠
      (sqrtLang (upClosure ({V₂} : Language α))).leftQuotient ((x'' ++ [c₁]) ++ [c₂]) := by
    intro x'' hx'' hx''ne heq
    have hx''_alph : wordAlphabet x'' ⊆ wordAlphabet V₀ := hF₁_alph x'' hx''
    have hV₀_not : ¬(V₀ <+ x'') := hF₁_sub x'' hx'' hx''ne
    have hin : V₀ ∈ (sqrtLang (upClosure ({V₂} : Language α))).leftQuotient
        ((x'' ++ [c₁]) ++ [c₂]) := by
      simp only [Language.mem_leftQuotient, mem_sqrtLang, mem_upClosure_singleton]
      rw [hV₂, hV₁]
      have h1 : V₀ <+ x'' ++ [c₁] ++ [c₂] ++ V₀ := List.sublist_append_right _ V₀
      have h2 : [c₁] ++ [c₂] <+ x'' ++ [c₁] ++ [c₂] ++ V₀ := by
        have h' := ((List.sublist_append_right x'' [c₁]).append (List.Sublist.refl [c₂])).trans
          (List.sublist_append_left (x'' ++ [c₁] ++ [c₂]) V₀)
        simp only [List.append_assoc] at h' ⊢
        exact h'
      have h12 := h1.append h2
      simp only [List.append_assoc] at h12 ⊢
      exact h12
    rw [← heq] at hin
    simp only [Language.mem_leftQuotient, mem_sqrtLang, mem_upClosure_singleton] at hin
    rw [hV₂] at hin
    rcases exists_split_of_append_sublist hin with ⟨j, hj, hV₁_take, hc₂_drop⟩
    let P := c₂ :: x'' ++ [c₁] ++ V₀
    have hP_eq : ((c₂ :: x'' ++ [c₁]) ++ V₀) ++ ((c₂ :: x'' ++ [c₁]) ++ V₀) = P ++ P := by
      simp [P, List.append_assoc]
    rw [hP_eq] at hj hV₁_take hc₂_drop
    have hc₂_not_tail : c₂ ∉ x'' ++ [c₁] ++ V₀ := by
      intro hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with (h | h) | h
      · exact hc₂_not_V₀ (mem_wordAlphabet.mp (hx''_alph (mem_wordAlphabet.mpr h)))
      · exact hc₂_ne_c₁ h
      · exact hc₂_not_V₀ h
    have hj_le : j ≤ P.length := by
      by_contra hgt
      have hdrop_sub : (P ++ P).drop j <+ x'' ++ [c₁] ++ V₀ := by
        have h1 : (P ++ P).drop j = P.drop (j - P.length) := by
          rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
        rw [h1]
        have hpos : 1 ≤ j - P.length := by omega
        have hdrop1 : P.drop 1 = x'' ++ [c₁] ++ V₀ := rfl
        rw [← Nat.add_sub_of_le hpos, ← List.drop_drop, hdrop1]
        exact List.drop_sublist _ _
      exact hc₂_not_tail (hdrop_sub.subset (hc₂_drop.subset List.mem_cons_self))
    have hV₁_P : V₁ <+ P := by
      rw [List.take_append_of_le_length hj_le] at hV₁_take
      exact hV₁_take.trans (List.take_sublist j P)
    rw [hV₁] at hV₁_P
    rcases exists_split_of_append_sublist hV₁_P with ⟨r, hr, hV₀_take, hc₁_drop⟩
    have hr_le : r ≤ (c₂ :: x'').length := by
      by_contra hgt
      have hdrop_sub : P.drop r <+ V₀ := by
        have hP_split : P = (c₂ :: x'' ++ [c₁]) ++ V₀ := by simp [P, List.append_assoc]
        have hlen : (c₂ :: x'' ++ [c₁]).length ≤ r := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hgt ⊢
          omega
        rw [hP_split, List.drop_append, List.drop_eq_nil_of_le hlen, List.nil_append]
        exact List.drop_sublist _ _
      exact hc₁_not_V₀ (hdrop_sub.subset (hc₁_drop.subset List.mem_cons_self))
    have hV₀_cx : V₀ <+ c₂ :: x'' := by
      have hP_split : P = (c₂ :: x'') ++ ([c₁] ++ V₀) := by simp [P, List.append_assoc]
      rw [hP_split, List.take_append_of_le_length hr_le] at hV₀_take
      exact hV₀_take.trans (List.take_sublist r _)
    have hV₀_x : V₀ <+ x'' := by
      have hf := (sublist_filter_iff_of_subset (fun c ↦ decide (c ≠ c₂))
        (fun c hc ↦ decide_eq_true fun h ↦ hc₂_not_V₀ (h ▸ hc))).mpr hV₀_cx
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte] at hf
      exact hf.trans List.filter_sublist
    exact hV₀_not hV₀_x
  rw [isDividingSet_iff]
  intro u hu v hv hne
  rcases hu with (huA | ⟨u', hu', rfl⟩) | ⟨u'', ⟨hu'', hu''ne⟩, rfl⟩ <;>
  rcases hv with (hvA | ⟨v', hv', rfl⟩) | ⟨v'', ⟨hv'', hv''ne⟩, rfl⟩
  · exact hlift₁ huA hvA hne (hfilt_c₂ u (hF₂_alph u huA)) (hfilt_c₂ v (hF₂_alph v hvA))
  · exact hsep_not_c₂ (fun h ↦ hc₂_not_V₁ (mem_wordAlphabet.mp (hF₂_alph u huA
      (mem_wordAlphabet.mpr h)))) (List.mem_append_right _ List.mem_cons_self)
  · exact hsep_not_c₂ (fun h ↦ hc₂_not_V₁ (mem_wordAlphabet.mp (hF₂_alph u huA
      (mem_wordAlphabet.mpr h)))) List.mem_cons_self
  · exact (hsep_not_c₂ (fun h ↦ hc₂_not_V₁ (mem_wordAlphabet.mp (hF₂_alph v hvA
      (mem_wordAlphabet.mpr h)))) (List.mem_append_right _ List.mem_cons_self)).symm
  · have hu'ne : u' ≠ v' := fun h ↦ hne (h ▸ rfl)
    refine hlift₁ hu' hv' hu'ne ?_ ?_
    · dsimp only; rw [List.filter_append, hfilt_c₂ u' (hF₂_alph u' hu')]; simp [c₂]
    · dsimp only; rw [List.filter_append, hfilt_c₂ v' (hF₂_alph v' hv')]; simp [c₂]
  · have hv''_in : v'' ++ [c₁] ∈ F₂ := hstep ⟨v'', hv'', rfl⟩
    by_cases hEq' : u' = v'' ++ [c₁]
    · subst hEq'
      exact (hCB_eq hv'' hv''ne).symm
    · refine hlift₁ hu' hv''_in hEq' ?_ ?_
      · dsimp only; rw [List.filter_append, hfilt_c₂ u' (hF₂_alph u' hu')]; simp [c₂]
      · have h1 : v''.filter (· ≠ c₂) = v'' := hfilt_c₂ v''
          (fun x hx ↦ mem_wordAlphabet.mpr
            (hV₁ ▸ List.mem_append_left [c₁] (mem_wordAlphabet.mp (hF₁_alph v'' hv'' hx))))
        dsimp only; rw [List.filter_append, List.filter_cons, h1]; simp [c₂, c₁, hc₂_ne_c₁.symm]
  · exact (hsep_not_c₂ (fun h ↦ hc₂_not_V₁ (mem_wordAlphabet.mp (hF₂_alph v hvA
      (mem_wordAlphabet.mpr h)))) List.mem_cons_self).symm
  · have hu''_in : u'' ++ [c₁] ∈ F₂ := hstep ⟨u'', hu'', rfl⟩
    by_cases hEq' : u'' ++ [c₁] = v'
    · subst hEq'
      exact hCB_eq hu'' hu''ne
    · refine hlift₁ hu''_in hv' hEq' ?_ ?_
      · have h1 : u''.filter (· ≠ c₂) = u'' := hfilt_c₂ u''
          (fun x hx ↦ mem_wordAlphabet.mpr
            (hV₁ ▸ List.mem_append_left [c₁] (mem_wordAlphabet.mp (hF₁_alph u'' hu'' hx))))
        dsimp only; rw [List.filter_append, List.filter_cons, h1]; simp [c₂, c₁, hc₂_ne_c₁.symm]
      · dsimp only; rw [List.filter_append, hfilt_c₂ v' (hF₂_alph v' hv')]; simp [c₂]
  · have hu''ne_v'' : u'' ≠ v'' := fun h ↦ hne (h ▸ rfl)
    have hu''_in : u'' ++ [c₁] ∈ F₂ := hstep ⟨u'', hu'', rfl⟩
    have hv''_in : v'' ++ [c₁] ∈ F₂ := hstep ⟨v'', hv'', rfl⟩
    have hne' : u'' ++ [c₁] ≠ v'' ++ [c₁] := fun h ↦ hu''ne_v'' (List.append_inj_left' h rfl)
    refine hlift₁ hu''_in hv''_in hne' ?_ ?_
    · have h1 : u''.filter (· ≠ c₂) = u'' := hfilt_c₂ u''
        (fun x hx ↦ mem_wordAlphabet.mpr
          (hV₁ ▸ List.mem_append_left [c₁] (mem_wordAlphabet.mp (hF₁_alph u'' hu'' hx))))
      dsimp only; rw [List.filter_append, List.filter_cons, h1]; simp [c₂, c₁, hc₂_ne_c₁.symm]
    · have h1 : v''.filter (· ≠ c₂) = v'' := hfilt_c₂ v''
        (fun x hx ↦ mem_wordAlphabet.mpr
          (hV₁ ▸ List.mem_append_left [c₁] (mem_wordAlphabet.mp (hF₁_alph v'' hv'' hx))))
      dsimp only; rw [List.filter_append, List.filter_cons, h1]; simp [c₂, c₁, hc₂_ne_c₁.symm]

/-- Counterexample showing that Proposition `better_dividing_set_sqrt_down` (`main.tex:1169-1175`)
fails for arbitrary maximal-size dividing sets: over `Fin 3`, `F₁ = {[], [0, 0]}` and
`F₂ = {[], [0], [1], [0, 1]}` are maximal-size dividing sets for `√(↑([0]))` and `√(↑([0, 1]))`,
yet `[2, 0, 0, 1]` and `[0, 1, 2]` yield the same quotient `⊤` in `√(↑([0, 1, 2]))`. -/
theorem better_dividing_set_counterexample :
    let a : Fin 3 ↪ Fin 3 := (Equiv.refl (Fin 3)).toEmbedding
    let F₁ : Set (List (Fin 3)) := {[], [0, 0]}
    let F₂ : Set (List (Fin 3)) := {[], [0], [1], [0, 1]}
    let F₃ : Set (List (Fin 3)) :=
      F₂ ∪ (fun u ↦ u ++ [2]) '' F₂ ∪ (fun u ↦ 2 :: u ++ [1]) '' (F₁ \ {[0]})
    IsDividingSet (sqrtLang (upClosure ({[0]} : Language (Fin 3)))) F₁ ∧
      Nat.card F₁ = quotientComplexity (sqrtLang (upClosure ({[0]} : Language (Fin 3)))) ∧
      IsDividingSet (sqrtLang (upClosure ({[0, 1]} : Language (Fin 3)))) F₂ ∧
      Nat.card F₂ = quotientComplexity (sqrtLang (upClosure ({[0, 1]} : Language (Fin 3)))) ∧
      ¬IsDividingSet (sqrtLang (upClosure ({distinctWord a} : Language (Fin 3)))) F₃ := by
  intro a F₁ F₂ F₃
  have hsqrt1 : ∀ w : List (Fin 3),
      w ∈ sqrtLang (upClosure ({[0]} : Language (Fin 3))) ↔ (0 : Fin 3) ∈ w := by
    intro w
    simp only [mem_sqrtLang, mem_upClosure_singleton, List.singleton_sublist, List.mem_append,
      or_self]
  have hsqrt2 : ∀ w : List (Fin 3),
      w ∈ sqrtLang (upClosure ({[0, 1]} : Language (Fin 3))) ↔
        (0 : Fin 3) ∈ w ∧ (1 : Fin 3) ∈ w := by
    intro w
    simp only [mem_sqrtLang, mem_upClosure_singleton]
    constructor
    · intro h
      have h0 : (0 : Fin 3) ∈ w ++ w := h.subset (by simp)
      have h1 : (1 : Fin 3) ∈ w ++ w := h.subset (by simp)
      simp only [List.mem_append, or_self] at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      exact (List.singleton_sublist.mpr h0).append (List.singleton_sublist.mpr h1)
  have hF₁_div : IsDividingSet (sqrtLang (upClosure ({[0]} : Language (Fin 3)))) F₁ := by
    rw [isDividingSet_iff]
    intro u hu v hv hne heq
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact hne rfl
    · have hmem : ([] : List (Fin 3)) ∈
          (sqrtLang (upClosure ({[0]} : Language (Fin 3)))).leftQuotient [0, 0] := by
        rw [Language.mem_leftQuotient, hsqrt1]; simp
      rw [← heq, Language.mem_leftQuotient, hsqrt1] at hmem
      simp at hmem
    · have hmem : ([] : List (Fin 3)) ∈
          (sqrtLang (upClosure ({[0]} : Language (Fin 3)))).leftQuotient [0, 0] := by
        rw [Language.mem_leftQuotient, hsqrt1]; simp
      rw [heq, Language.mem_leftQuotient, hsqrt1] at hmem
      simp at hmem
    · exact hne rfl
  let a₂ : Fin 2 ↪ Fin 3 := restrictEmb a (by omega)
  have hV₂ : distinctWord a₂ = [0, 1] := by
    rw [distinctWord_eq_ofFn]
    rfl
  have hV₃ : distinctWord a = [0, 1, 2] := by
    rw [distinctWord_eq_ofFn]
    rfl
  refine ⟨hF₁_div, ?_, ?_, ?_, ?_⟩
  · have hcard₁ : Nat.card F₁ = 2 := by
      have : F₁ = (({[], [0, 0]} : Finset (List (Fin 3))) : Set (List (Fin 3))) := by simp [F₁]
      rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      decide
    have hκ₁ : quotientComplexity (sqrtLang (upClosure ({[0]} : Language (Fin 3)))) = 2 := by
      apply le_antisymm
      · have hsub : quotientSet (sqrtLang (upClosure ({[0]} : Language (Fin 3)))) ⊆
            { (sqrtLang (upClosure ({[0]} : Language (Fin 3)))).leftQuotient [],
              (sqrtLang (upClosure ({[0]} : Language (Fin 3)))).leftQuotient [0] } := by
          rintro _ hR
          rcases mem_quotientSet.mp hR with ⟨x, rfl⟩
          by_cases h0 : (0 : Fin 3) ∈ x
          · right
            ext y
            simp only [Language.mem_leftQuotient, hsqrt1, List.mem_append, List.mem_singleton]
            tauto
          · left
            ext y
            simp only [Language.mem_leftQuotient, hsqrt1, List.mem_append, List.not_mem_nil,
              false_or]
            tauto
        rw [quotientComplexity_eq_ncard]
        calc
          (quotientSet (sqrtLang (upClosure ({[0]} : Language (Fin 3))))).ncard
              ≤ ({ (sqrtLang (upClosure ({[0]} : Language (Fin 3)))).leftQuotient [],
                   (sqrtLang (upClosure ({[0]} : Language (Fin 3)))).leftQuotient [0] } :
                  Set (Language (Fin 3))).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
      · have hle : Nat.card F₁ ≤
            quotientComplexity (sqrtLang (upClosure ({[0]} : Language (Fin 3)))) :=
          dividingSet_card_le_quotientComplexity
            (finite_quotientSet_rootLang_upClosure 2 [0]) hF₁_div
        omega
    omega
  · rw [isDividingSet_iff]
    intro u hu v hv hne
    rw [← hV₂]
    apply leftQuotient_sqrt_upClosure_ne_of_alphabet_ne a₂
    · rcases hu with rfl | rfl | rfl | rfl <;>
        (intro c hc; rw [mem_wordAlphabet] at hc ⊢; rw [hV₂]; simp_all)
    · rcases hv with rfl | rfl | rfl | rfl <;>
        (intro c hc; rw [mem_wordAlphabet] at hc ⊢; rw [hV₂]; simp_all)
    · rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl hne
        | (intro h; have h0 := Set.ext_iff.mp h 0; have h1 := Set.ext_iff.mp h 1;
            simp only [mem_wordAlphabet] at h0 h1; simp_all)
  · have hcard₂ : Nat.card F₂ = 4 := by
      have : F₂ = (({[], [0], [1], [0, 1]} : Finset (List (Fin 3))) : Set (List (Fin 3))) := by
        simp [F₂]
      rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      decide
    have hκ₂ : quotientComplexity (sqrtLang (upClosure ({[0, 1]} : Language (Fin 3)))) = 4 := by
      apply le_antisymm
      · have hsub : quotientSet (sqrtLang (upClosure ({[0, 1]} : Language (Fin 3)))) ⊆
            (sqrtLang (upClosure ({[0, 1]} : Language (Fin 3)))).leftQuotient '' F₂ := by
          rintro _ hR
          rcases mem_quotientSet.mp hR with ⟨x, rfl⟩
          by_cases h0 : (0 : Fin 3) ∈ x <;> by_cases h1 : (1 : Fin 3) ∈ x
          · refine ⟨[0, 1], by simp [F₂], ?_⟩
            ext y; simp only [Language.mem_leftQuotient, hsqrt2, List.mem_append]; simp [h0, h1]
          · refine ⟨[0], by simp [F₂], ?_⟩
            ext y; simp only [Language.mem_leftQuotient, hsqrt2, List.mem_append]; simp [h0, h1]
          · refine ⟨[1], by simp [F₂], ?_⟩
            ext y; simp only [Language.mem_leftQuotient, hsqrt2, List.mem_append]; simp [h0, h1]
          · refine ⟨[], by simp [F₂], ?_⟩
            ext y; simp only [Language.mem_leftQuotient, hsqrt2, List.mem_append]; simp [h0, h1]
        rw [quotientComplexity_eq_ncard]
        have hF₂fin : F₂.Finite := Set.toFinite F₂
        calc
          (quotientSet (sqrtLang (upClosure ({[0, 1]} : Language (Fin 3))))).ncard
              ≤ ((sqrtLang (upClosure ({[0, 1]} : Language (Fin 3)))).leftQuotient '' F₂).ncard :=
            Set.ncard_le_ncard hsub (hF₂fin.image _)
          _ ≤ F₂.ncard := Set.ncard_image_le hF₂fin
          _ = 4 := by rwa [← Nat.card_coe_set_eq]
      · rw [← hV₂]
        have hlb := two_pow_le_quotientComplexity_rootLang_upClosure a₂ (k := 2) le_rfl
        simpa [sqrtLang] using hlb
    omega
  · intro hdiv
    have hmem₁ : ([2, 0, 0, 1] : List (Fin 3)) ∈ F₃ :=
      Or.inr ⟨[0, 0], ⟨Or.inr rfl, by decide⟩, rfl⟩
    have hmem₂ : ([0, 1, 2] : List (Fin 3)) ∈ F₃ :=
      Or.inl (Or.inr ⟨[0, 1], Or.inr (Or.inr (Or.inr rfl)), rfl⟩)
    apply (isDividingSet_iff.mp hdiv) hmem₁ hmem₂ (by decide)
    ext y
    simp only [Language.mem_leftQuotient, mem_sqrtLang, mem_upClosure_singleton, hV₃]
    have hL : ([0, 1, 2] : List (Fin 3)) <+ ([2, 0, 0, 1] ++ y) ++ ([2, 0, 0, 1] ++ y) := by
      have hsub : ([0, 1, 2] : List (Fin 3)) <+ [2, 0, 0, 1] ++ [2, 0, 0, 1] := by decide
      exact hsub.trans ((List.sublist_append_left [2, 0, 0, 1] y).append
        (List.sublist_append_left [2, 0, 0, 1] y))
    have hR : ([0, 1, 2] : List (Fin 3)) <+ ([0, 1, 2] ++ y) ++ ([0, 1, 2] ++ y) :=
      (List.sublist_append_left [0, 1, 2] y).trans (List.sublist_append_left _ _)
    exact iff_of_true hL hR

/-- Recursive dividing-set family `ℱ_m` for `√(↑(V_m))` (`main.tex:1169-1218`). -/
noncomputable def sqrtDividingSet {N : ℕ} (a : Fin N ↪ α) : (m : ℕ) → m ≤ N → Finset (List α)
  | 0, _ => {[]}
  | 1, hm => by
    classical
    exact {[], [a ⟨0, hm⟩]}
  | m + 2, hm => by
    classical
    let F₀ := sqrtDividingSet a m (by omega)
    let F₁ := sqrtDividingSet a (m + 1) (by omega)
    let V₀ := distinctWord (restrictEmb a (by omega : m ≤ N))
    exact F₁ ∪ F₁.image (fun u ↦ u ++ [a ⟨m + 1, hm⟩]) ∪
      (F₀.erase V₀).image (fun u ↦ a ⟨m + 1, hm⟩ :: u ++ [a ⟨m, by omega⟩])

/-- Linear recurrence sequence `f 0 = 1, f 1 = 2, f (n + 2) = 2 * f (n + 1) + f n - 1`. -/
def sqrtDividingRec : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => 2 * sqrtDividingRec (n + 1) + sqrtDividingRec n - 1

/-- Structural invariants of `sqrtDividingSet`: alphabet bound, `Nodup` of words, membership of
`V_m`, step inclusion, dividing-set property, and exact cardinality `sqrtDividingRec m`. -/
theorem sqrtDividingSet_spec {N : ℕ} (a : Fin N ↪ α) (m : ℕ) (hm : m ≤ N) :
    (∀ w ∈ sqrtDividingSet a m hm,
      wordAlphabet w ⊆ wordAlphabet (distinctWord (restrictEmb a hm)) ∧ w.Nodup) ∧
    distinctWord (restrictEmb a hm) ∈ sqrtDividingSet a m hm ∧
    (∀ (k : ℕ) (hk : k + 1 = m),
      (fun u ↦ u ++ [a ⟨k, by omega⟩]) '' (sqrtDividingSet a k (by omega) : Set (List α)) ⊆
        (sqrtDividingSet a m hm : Set (List α))) ∧
    IsDividingSet (sqrtLang (upClosure ({distinctWord (restrictEmb a hm)} : Language α)))
      (sqrtDividingSet a m hm : Set (List α)) ∧
    (sqrtDividingSet a m hm).card = sqrtDividingRec m := by
  classical
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 =>
      have hV0 : distinctWord (restrictEmb a hm) = [] := by
        rw [distinctWord_eq_ofFn]
        rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rw [sqrtDividingSet, Finset.mem_singleton] at hw
        subst hw
        exact ⟨by rw [wordAlphabet_nil]; exact Set.empty_subset _, List.nodup_nil⟩
      · simp [sqrtDividingSet, hV0]
      · intro k hk; omega
      · rw [isDividingSet_iff]
        intro u hu v hv hne
        rw [Finset.mem_coe, sqrtDividingSet, Finset.mem_singleton] at hu hv
        exact absurd (hu.trans hv.symm) hne
      · rfl
    | 1 =>
      have hV1 : distinctWord (restrictEmb a hm) = [a ⟨0, hm⟩] := by
        rw [distinctWord_eq_ofFn]
        rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro w hw
        have hw' : w = [] ∨ w = [a ⟨0, hm⟩] := by simpa [sqrtDividingSet] using hw
        rcases hw' with rfl | rfl
        · exact ⟨by rw [wordAlphabet_nil]; exact Set.empty_subset _, List.nodup_nil⟩
        · exact ⟨by rw [hV1], List.nodup_singleton _⟩
      · simp [sqrtDividingSet, hV1]
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        rintro _ ⟨u, hu, rfl⟩
        rw [Finset.mem_coe, sqrtDividingSet, Finset.mem_singleton] at hu
        subst hu
        simp [sqrtDividingSet]
      · rw [isDividingSet_iff]
        intro u hu v hv hne
        have hu' : u = [] ∨ u = [a ⟨0, hm⟩] := by simpa [sqrtDividingSet] using hu
        have hv' : v = [] ∨ v = [a ⟨0, hm⟩] := by simpa [sqrtDividingSet] using hv
        apply leftQuotient_sqrt_upClosure_ne_of_alphabet_ne (restrictEmb a hm)
        · rcases hu' with rfl | rfl <;> simp [hV1]
        · rcases hv' with rfl | rfl <;> simp [hV1]
        · rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
          · exact absurd rfl hne
          · intro h; have := Set.ext_iff.mp h (a ⟨0, hm⟩); simp at this
          · intro h; have := Set.ext_iff.mp h (a ⟨0, hm⟩); simp at this
          · exact absurd rfl hne
      · simp only [sqrtDividingSet, sqrtDividingRec]
        rw [Finset.card_pair]
        simp
    | m + 2 =>
      rcases ih m (by omega) (by omega) with ⟨h0_alph, h0_V, _, _, h0_card⟩
      rcases ih (m + 1) (by omega) (by omega) with ⟨h1_alph, h1_V, h1_step, h1_div, h1_card⟩
      let F₀ := sqrtDividingSet a m (by omega)
      let F₁ := sqrtDividingSet a (m + 1) (by omega)
      let V₀ := distinctWord (restrictEmb a (by omega : m ≤ N))
      let V₁ := distinctWord (restrictEmb a (by omega : m + 1 ≤ N))
      let V₂ := distinctWord (restrictEmb a hm)
      let c₁ := a ⟨m, by omega⟩
      let c₂ := a ⟨m + 1, hm⟩
      have hV₁ : V₁ = V₀ ++ [c₁] := distinctWord_restrictEmb_succ a (by omega)
      have hV₂ : V₂ = V₁ ++ [c₂] := distinctWord_restrictEmb_succ a hm
      have hc₂_not_V₁ : c₂ ∉ V₁ := by
        intro h
        rcases (mem_distinctWord (restrictEmb a (by omega : m + 1 ≤ N))).mp h with ⟨i, hi⟩
        have := Fin.mk.inj (a.injective hi)
        omega
      have hc₁_not_V₀ : c₁ ∉ V₀ := by
        intro h
        rcases (mem_distinctWord (restrictEmb a (by omega : m ≤ N))).mp h with ⟨i, hi⟩
        have := Fin.mk.inj (a.injective hi)
        omega
      have hc₂_not_V₀ : c₂ ∉ V₀ := fun h ↦ hc₂_not_V₁ (hV₁ ▸ List.mem_append_left [c₁] h)
      have hc₂_ne_c₁ : c₂ ≠ c₁ := fun h ↦ by
        have := Fin.mk.inj (a.injective h)
        omega
      have hdef : sqrtDividingSet a (m + 2) hm =
          F₁ ∪ F₁.image (fun u ↦ u ++ [c₂]) ∪
            (F₀.erase V₀).image (fun u ↦ c₂ :: u ++ [c₁]) := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rw [hdef] at hw
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase] at hw
        rcases hw with (hw | ⟨u, hu, rfl⟩) | ⟨u, ⟨-, hu⟩, rfl⟩
        · refine ⟨fun x hx ↦ mem_wordAlphabet.mpr ?_, (h1_alph w hw).2⟩
          change x ∈ V₂
          rw [hV₂]
          exact List.mem_append_left [c₂] (mem_wordAlphabet.mp ((h1_alph w hw).1 hx))
        · refine ⟨?_, ?_⟩
          · intro x hx
            rw [mem_wordAlphabet]
            change x ∈ V₂
            rw [hV₂]
            simp only [mem_wordAlphabet, List.mem_append, List.mem_singleton] at hx ⊢
            rcases hx with hx | rfl
            · exact Or.inl (mem_wordAlphabet.mp ((h1_alph u hu).1 (mem_wordAlphabet.mpr hx)))
            · exact Or.inr rfl
          · rw [List.nodup_append]
            refine ⟨(h1_alph u hu).2, List.nodup_singleton c₂, ?_⟩
            intro x hx y hy hxy
            rw [List.mem_singleton] at hy
            subst hy hxy
            exact hc₂_not_V₁ (mem_wordAlphabet.mp ((h1_alph u hu).1 (mem_wordAlphabet.mpr hx)))
        · refine ⟨?_, ?_⟩
          · intro x hx
            rw [mem_wordAlphabet]
            change x ∈ V₂
            rw [hV₂, hV₁]
            simp only [mem_wordAlphabet, List.mem_cons, List.mem_append,
              List.not_mem_nil, or_false] at hx ⊢
            rcases hx with (rfl | hx) | rfl
            · exact Or.inr rfl
            · exact Or.inl (Or.inl (mem_wordAlphabet.mp
                ((h0_alph u hu).1 (mem_wordAlphabet.mpr hx))))
            · exact Or.inl (Or.inr rfl)
          · rw [List.cons_append, List.nodup_cons]
            refine ⟨?_, ?_⟩
            · simp only [List.mem_append, List.mem_singleton, not_or]
              exact ⟨fun h ↦ hc₂_not_V₀ (mem_wordAlphabet.mp
                ((h0_alph u hu).1 (mem_wordAlphabet.mpr h))), hc₂_ne_c₁⟩
            · rw [List.nodup_append]
              refine ⟨(h0_alph u hu).2, List.nodup_singleton c₁, ?_⟩
              intro x hx y hy hxy
              rw [List.mem_singleton] at hy
              subst hy hxy
              exact hc₁_not_V₀ (mem_wordAlphabet.mp ((h0_alph u hu).1 (mem_wordAlphabet.mpr hx)))
      · rw [hdef]
        change V₂ ∈ F₁ ∪ F₁.image (fun u ↦ u ++ [c₂]) ∪
          (F₀.erase V₀).image (fun u ↦ c₂ :: u ++ [c₁])
        rw [hV₂]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1_V))
      · intro k hk
        have hkm : k = m + 1 := by omega
        subst hkm
        rintro _ ⟨u, hu, rfl⟩
        rw [Finset.mem_coe, hdef]
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hu)))
      · have hcoe : (sqrtDividingSet a (m + 2) hm : Set (List α)) =
            (F₁ : Set (List α)) ∪ (fun u ↦ u ++ [c₂]) '' (F₁ : Set (List α)) ∪
              (fun u ↦ c₂ :: u ++ [c₁]) '' ((F₀ : Set (List α)) \ {V₀}) := by
          rw [hdef]
          simp [Finset.coe_union, Finset.coe_image, Finset.coe_erase, Set.union_assoc]
        rw [hcoe]
        refine isDividingSet_sqrt_step a hm h1_div
          (fun w hw ↦ (h0_alph w hw).1) (fun w hw ↦ (h1_alph w hw).1) ?_ (h1_step m rfl)
        intro w hw hwne hsub
        have hlen : w.length ≤ m := by
          have hsub' : w.toFinset ⊆ V₀.toFinset := fun x hx ↦
            List.mem_toFinset.mpr
              (mem_wordAlphabet.mp ((h0_alph w hw).1 (mem_wordAlphabet.mpr
                (List.mem_toFinset.mp hx))))
          have hle := Finset.card_le_card hsub'
          rw [List.toFinset_card_of_nodup (h0_alph w hw).2,
            List.toFinset_card_of_nodup (nodup_distinctWord _), length_distinctWord] at hle
          exact hle
        have hlenV : (distinctWord (restrictEmb a (by omega : m ≤ N))).length = m :=
          length_distinctWord _
        have hsub_len : (distinctWord (restrictEmb a (by omega : m ≤ N))).length ≤ w.length :=
          hsub.length_le
        exact hwne (hsub.eq_of_length (by omega)).symm
      · rw [hdef]
        have hdisjAB : Disjoint F₁ (F₁.image (fun u ↦ u ++ [c₂])) := by
          rw [Finset.disjoint_left]
          intro w hwA hwB
          rcases Finset.mem_image.mp hwB with ⟨u, -, rfl⟩
          exact hc₂_not_V₁ (mem_wordAlphabet.mp ((h1_alph _ hwA).1
            (mem_wordAlphabet.mpr (List.mem_append_right _ List.mem_cons_self))))
        have hdisjABC : Disjoint (F₁ ∪ F₁.image (fun u ↦ u ++ [c₂]))
            ((F₀.erase V₀).image (fun u ↦ c₂ :: u ++ [c₁])) := by
          rw [Finset.disjoint_left]
          intro w hwAB hwC
          rcases Finset.mem_image.mp hwC with ⟨u, -, rfl⟩
          rcases Finset.mem_union.mp hwAB with hwA | hwB
          · exact hc₂_not_V₁ (mem_wordAlphabet.mp ((h1_alph _ hwA).1
              (mem_wordAlphabet.mpr List.mem_cons_self)))
          · rcases Finset.mem_image.mp hwB with ⟨v, -, hv⟩
            have hlast : (v ++ [c₂]).getLast? = ((c₂ :: u) ++ [c₁]).getLast? :=
              congrArg List.getLast? (by simpa [List.cons_append] using hv)
            simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_singleton, Option.some.injEq] at hlast
            exact hc₂_ne_c₁ hlast
        rw [Finset.card_union_of_disjoint hdisjABC, Finset.card_union_of_disjoint hdisjAB]
        have hinjB : Function.Injective (fun u : List α ↦ u ++ [c₂]) :=
          fun _ _ h ↦ List.append_inj_left' h rfl
        have hinjC : Function.Injective (fun u : List α ↦ c₂ :: u ++ [c₁]) := by
          intro x y h
          have h' : x ++ [c₁] = y ++ [c₁] := (List.cons.inj h).2
          exact List.append_inj_left' h' rfl
        rw [Finset.card_image_of_injective _ hinjB, Finset.card_image_of_injective _ hinjC,
          Finset.card_erase_of_mem h0_V, h1_card, h0_card]
        have hpos₀ : 1 ≤ sqrtDividingRec m := by
          cases m with
          | zero => simp [sqrtDividingRec]
          | succ k =>
            have : 0 < (sqrtDividingSet a (k + 1) (by omega)).card := Finset.card_pos.mpr ⟨_, h0_V⟩
            omega
        simp only [sqrtDividingRec]
        omega

/-- Exact closed form for `sqrtDividingRec n` (`main.tex:1215`). -/
theorem sqrtDividingRec_closed_form (n : ℕ) :
    (sqrtDividingRec n : ℝ) =
      (1 : ℝ) / 2 + ((1 + Real.sqrt 2) / 4) * (Real.sqrt 2 + 1) ^ n +
        ((1 - Real.sqrt 2) / 4) * (1 - Real.sqrt 2) ^ n := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp only [sqrtDividingRec, Nat.cast_one, pow_zero, mul_one]
      ring
    | 1 =>
      simp only [sqrtDividingRec, Nat.cast_ofNat, pow_one]
      ring_nf
      rw [hs2]
      ring
    | n + 2 =>
      have hpos : 1 ≤ sqrtDividingRec n := by
        cases n with
        | zero => simp [sqrtDividingRec]
        | succ k =>
          have h1 : sqrtDividingRec (k + 1) =
              (sqrtDividingSet (Equiv.refl (Fin (k + 1))).toEmbedding (k + 1) le_rfl).card :=
            (sqrtDividingSet_spec _ (k + 1) le_rfl).2.2.2.2.symm
          have h2 : 0 < (sqrtDividingSet (Equiv.refl (Fin (k + 1))).toEmbedding
              (k + 1) le_rfl).card := Finset.card_pos.mpr ⟨_, (sqrtDividingSet_spec _ _ _).2.1⟩
          omega
      have hrec : (sqrtDividingRec (n + 2) : ℝ) =
          2 * (sqrtDividingRec (n + 1) : ℝ) + (sqrtDividingRec n : ℝ) - 1 := by
        simp only [sqrtDividingRec]
        have hle : 1 ≤ 2 * sqrtDividingRec (n + 1) + sqrtDividingRec n := by omega
        rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul]
        norm_num
      rw [hrec, ih (n + 1) (by omega), ih n (by omega)]
      have hroot₁ : (Real.sqrt 2 + 1) ^ (n + 2) =
          2 * (Real.sqrt 2 + 1) ^ (n + 1) + (Real.sqrt 2 + 1) ^ n := by
        have hq : (Real.sqrt 2 + 1) ^ 2 = 2 * (Real.sqrt 2 + 1) + 1 := by
          ring_nf; rw [hs2]; ring
        calc
          (Real.sqrt 2 + 1) ^ (n + 2) = (Real.sqrt 2 + 1) ^ n * (Real.sqrt 2 + 1) ^ 2 := by
            rw [pow_add]
          _ = (Real.sqrt 2 + 1) ^ n * (2 * (Real.sqrt 2 + 1) + 1) := by rw [hq]
          _ = 2 * (Real.sqrt 2 + 1) ^ (n + 1) + (Real.sqrt 2 + 1) ^ n := by
            rw [pow_succ]; ring
      have hroot₂ : (1 - Real.sqrt 2) ^ (n + 2) =
          2 * (1 - Real.sqrt 2) ^ (n + 1) + (1 - Real.sqrt 2) ^ n := by
        have hq : (1 - Real.sqrt 2) ^ 2 = 2 * (1 - Real.sqrt 2) + 1 := by
          ring_nf; rw [hs2]; ring
        calc
          (1 - Real.sqrt 2) ^ (n + 2) = (1 - Real.sqrt 2) ^ n * (1 - Real.sqrt 2) ^ 2 := by
            rw [pow_add]
          _ = (1 - Real.sqrt 2) ^ n * (2 * (1 - Real.sqrt 2) + 1) := by rw [hq]
          _ = 2 * (1 - Real.sqrt 2) ^ (n + 1) + (1 - Real.sqrt 2) ^ n := by
            rw [pow_succ]; ring
      rw [hroot₁, hroot₂]
      ring

/-- Proposition (`main.tex:1205-1218`): for every `n ≥ 1`,
`κ(√(↑(V_n))) ≥ (1/√2 - 1/4)(√2 + 1)^n` and `κ(√(↑(V_n))) ≥ 0.46 * (2.41)^n`. -/
theorem pell_lower_bound_quotientComplexity_sqrt_upClosure {n : ℕ} (a : Fin n ↪ α) (_ : 1 ≤ n) :
    (1 / Real.sqrt 2 - 1 / 4) * (Real.sqrt 2 + 1) ^ n ≤
      (quotientComplexity (sqrtLang (upClosure ({distinctWord a} : Language α))) : ℝ) ∧
    ((46 : ℝ) / 100) * ((241 : ℝ) / 100) ^ n ≤
      (quotientComplexity (sqrtLang (upClosure ({distinctWord a} : Language α))) : ℝ) := by
  have hspec := sqrtDividingSet_spec a n le_rfl
  rw [distinctWord_restrictEmb_refl] at hspec
  have hdiv_le : sqrtDividingRec n ≤
      quotientComplexity (sqrtLang (upClosure ({distinctWord a} : Language α))) := by
    have hcard : Nat.card (sqrtDividingSet a n le_rfl : Set (List α)) = sqrtDividingRec n := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hspec.2.2.2.2]
    rw [← hcard]
    exact dividingSet_card_le_quotientComplexity
      (finite_quotientSet_rootLang_upClosure 2 (distinctWord a)) hspec.2.2.2.1
  have hle_real : (sqrtDividingRec n : ℝ) ≤
      (quotientComplexity (sqrtLang (upClosure ({distinctWord a} : Language α))) : ℝ) := by
    exact_mod_cast hdiv_le
  have hs_lo : (141 : ℝ) / 100 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs_hi : Real.sqrt 2 < (142 : ℝ) / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs_pos : (0 : ℝ) < Real.sqrt 2 := by linarith
  have hrem_abs : |((1 - Real.sqrt 2) / 4) * (1 - Real.sqrt 2) ^ n| ≤ 1 / 2 := by
    have h1 : |1 - Real.sqrt 2| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hpow : |(1 - Real.sqrt 2) ^ n| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) h1
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hcoeff : |1 - Real.sqrt 2| / 4 ≤ 1 / 2 := by linarith
    calc
      (|1 - Real.sqrt 2| / 4) * |(1 - Real.sqrt 2) ^ n|
          ≤ (|1 - Real.sqrt 2| / 4) * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ 1 / 2 := by linarith
  have hmain : ((1 + Real.sqrt 2) / 4) * (Real.sqrt 2 + 1) ^ n ≤ (sqrtDividingRec n : ℝ) := by
    rw [sqrtDividingRec_closed_form]
    have := (abs_le.mp hrem_abs).1
    linarith
  have hbase_pos : (0 : ℝ) ≤ (Real.sqrt 2 + 1) ^ n := by positivity
  constructor
  · have hcoeff : 1 / Real.sqrt 2 - 1 / 4 ≤ (1 + Real.sqrt 2) / 4 := by
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hdiv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
        rw [div_eq_div_iff hs_pos.ne' (by norm_num)]
        linarith
      rw [hdiv]
      linarith
    exact ((mul_le_mul_of_nonneg_right hcoeff hbase_pos).trans hmain).trans hle_real
  · have hcoeff : (46 : ℝ) / 100 ≤ (1 + Real.sqrt 2) / 4 := by linarith
    have hbase : ((241 : ℝ) / 100) ^ n ≤ (Real.sqrt 2 + 1) ^ n :=
      pow_le_pow_left₀ (by norm_num) (by linarith) n
    have hmul : ((46 : ℝ) / 100) * ((241 : ℝ) / 100) ^ n ≤
        ((1 + Real.sqrt 2) / 4) * (Real.sqrt 2 + 1) ^ n :=
      mul_le_mul hcoeff hbase (by positivity) (by positivity)
    exact (hmul.trans hmain).trans hle_real

end Papers.arxiv_2407_10355

end
