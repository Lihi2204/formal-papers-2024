module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samanyu Ganesh, Lanxuan Xia, Bole Ying,
   "More results on stack-sorting for set partitions", arXiv:2408.05377 (v1),
   https://arxiv.org/abs/2408.05377v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2408_05377.StackSort

import Mathlib.Algebra.Field.Rat
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith

/-!
# Multiple-Pattern-Avoiding Stack-Sorting Maps and Open Conjectures

This module formalizes, under standard Lean axioms, the necessity of avoiding $aba$ for eventual
stack-sortability under single- and multiple-pattern deterministic stack-sorting maps, the
characterization and enumeration of $1$-stack-sortable set partitions under $\phi_{\{aba, aab\}}$,
and the open conjectures on maximum preimages and image bounds in Ganesh, Xia, and Ying
(`arXiv:2408.05377v1`).

## Main declarations
- `Papers.arxiv_2408_05377.phiPatternBTT`, `Papers.arxiv_2408_05377.phiMultiPatternBTT`,
  `Papers.arxiv_2408_05377.phiPatternBTT_eq_phiPattern_reverse`,
  `Papers.arxiv_2408_05377.phiMultiPatternBTT_eq_phiMultiPattern_map_reverse`,
  `Papers.arxiv_2408_05377.phiMultiPatternBTT_aba_aab`: bottom-to-top pattern orientation duality.
- `Papers.arxiv_2408_05377.phiMultiPattern_aba_or_abab`,
  `Papers.arxiv_2408_05377.exists_unsortable_alphabetSeqs_phiMultiPattern`,
  `Papers.arxiv_2408_05377.exists_unsortable_alphabetSeqs_phiPattern`,
  `Papers.arxiv_2408_05377.submultisetSeqs`,
  `Papers.arxiv_2408_05377.submultisetSeqs_unsortable_phiMultiPattern`: necessity of avoiding
  $aba$ across alphabet and sub-multiset sequence sets.
- `Papers.arxiv_2408_05377.phiAbaBaa_cons_append_replicate`,
  `Papers.arxiv_2408_05377.isSortedSockSeq_phiAbaBaa_iff`,
  `Papers.arxiv_2408_05377.sortableAbaBaaSeqs`, `Papers.arxiv_2408_05377.sortableAbaBaaBySocks`,
  `Papers.arxiv_2408_05377.card_sortableAbaBaaSeqs`,
  `Papers.arxiv_2408_05377.sortableAbaBaaSeqs_two`,
  `Papers.arxiv_2408_05377.card_sortableAbaBaaBySocks`: recursive structure and $2^{n-1}$ and
  $\binom{n-1}{r-1}$ enumeration of $1$-stack-sortable set partitions under `phiAbaBaa`.
- `Papers.arxiv_2408_05377.MaxPreimagesConsAbaGFConjecture`,
  `Papers.arxiv_2408_05377.coeff_three_consAbaGF_ne_maxPreimages`,
  `Papers.arxiv_2408_05377.staircaseSeq`,
  `Papers.arxiv_2408_05377.MaxPreimagesAbaStaircaseConjecture`,
  `Papers.arxiv_2408_05377.ImageConsAbaBellBoundConjecture`: `Prop` definitions of the three open
  conjectures in `future_directions.tex` with unconditional checks on small lengths.

## Source correspondence
- Proposition 2.2 (`\label{Xiaproposition2.2}`, `nutsandbolts.tex:23-25`):
  `exists_unsortable_alphabetSeqs_phiPattern`, `exists_unsortable_alphabetSeqs_phiPatternBTT`,
  `submultisetSeqs_unsortable_phiPattern`.
- Theorem 5.1 (`\label{multpat}`, `proofs3.tex:5-13`): `phiMultiPattern_aba_or_abab`,
  `exists_unsortable_alphabetSeqs_phiMultiPattern`,
  `exists_unsortable_alphabetSeqs_phiMultiPatternBTT`, `submultisetSeqs_unsortable_phiMultiPattern`.
- Theorem 5.2 (`\label{gnrfct}`, `proofs3.tex:19-25`), Example 5.3 (`proofs3.tex:27-29`), and
  Theorem 5.4 (`\label{rfm}`, `proofs3.tex:33-39`): `isSortedSockSeq_phiAbaBaa_iff`,
  `card_sortableAbaBaaSeqs`, `sortableAbaBaaSeqs_two`, `card_sortableAbaBaaBySocks`.
- Conjectures 6.1–6.3 (`future_directions.tex:5-17`): `MaxPreimagesConsAbaGFConjecture`,
  `MaxPreimagesAbaStaircaseConjecture`, `ImageConsAbaBellBoundConjecture`.

## Formalization Notes
In `arXiv:2408.05377v1`: (1) Proposition 2.2 (`nutsandbolts.tex:23-25`) and Theorem 5.1
(`proofs3.tex:5-13`) hold unconditionally on `alphabetSeqs`, whereas on fixed-multiset
`multisetSeqs M` they have counterexamples (`multisetSeqs_counterexample_single_aa`,
`multisetSeqs_counterexample_multi_four`, `multisetSeqs_counterexample_multi_four_btt`);
(2) Theorems 5.2 and 5.4 (`proofs3.tex:19-39`) use bottom-to-top stack pattern orientation
(`phiAbaBaa` = `phiMultiPatternBTT [patAba, patAab]`), while top-to-bottom `phiAbaAab` gives
$s(3) = 5 \neq 2^{3-1}$ (`card_sortableAbaAabSeqs_three_ne`); (3) Theorem 5.4 (`proofs3.tex:34,38`)
prints $\binom{n}{r-1}$ while proving $\binom{n-1}{r-1}$
(`card_sortableAbaBaaBySocks_two_two_ne_choose`); (4) Conjecture 6.1 (`future_directions.tex:5-7`)
includes an extra factor of $x$ in the numerator $\frac{2x}{1 - 2x + \sqrt{1 - 4x^3}}$, so
$[x^3] F(x) = 1 \neq 2 = \mathrm{maxPreimages}(\phi_{\overline{aba}}, 3)$
(`coeff_three_consAbaGF_ne_maxPreimages`) while $[x^{n+1}] F(x)$ matches (`coeff_consAbaGF_small`).
-/

@[expose] public section

namespace Papers.arxiv_2408_05377

open scoped List

/-! ### 1. Computable Fuel Mirror and Bottom-to-Top Orientation Duality -/

/-- Decidability of `IsKStackSortable φ k p` over any alphabet with decidable equality. -/
instance instDecidableIsKStackSortable {α : Type*} [DecidableEq α]
    (φ : List α → List α) (k : ℕ) (p : List α) : Decidable (IsKStackSortable φ k p) :=
  decidable_of_iff (IsSortedSockSeq (φ^[k] p)) isKStackSortable_def.symm

private lemma stackSortRun_eq {α : Type*} (forbidden : List α → Bool) (p : List α) :
    stackSortRun forbidden p = stackSortStep forbidden p [] [] := rfl

private def stackSortStepFuel {α : Type*} (forbidden : List α → Bool) :
    ℕ → List α → List α → List α → List α
  | 0, _, stack, out => out ++ stack
  | _ + 1, [], stack, out => out ++ stack
  | k + 1, x :: xs, [], out => stackSortStepFuel forbidden k xs [x] out
  | k + 1, x :: xs, t :: ts, out =>
    if forbidden (x :: t :: ts) then stackSortStepFuel forbidden k (x :: xs) ts (out ++ [t])
    else stackSortStepFuel forbidden k xs (x :: t :: ts) out

private lemma stackSortStep_eq_fuel {α : Type*} (forbidden : List α → Bool)
    (inp stack out : List α) : ∀ {fuel : ℕ}, 2 * inp.length + stack.length ≤ fuel →
      stackSortStep forbidden inp stack out = stackSortStepFuel forbidden fuel inp stack out := by
  fun_induction stackSortStep forbidden inp stack out with
  | case1 stack out => intro fuel _; cases fuel <;> rfl
  | case2 x xs out ih =>
    rintro (_ | k) hfuel; · simp at hfuel
    exact ih (by simp at hfuel ⊢; omega)
  | case3 x xs t ts out h ih =>
    rintro (_ | k) hfuel; · simp at hfuel
    dsimp only [stackSortStepFuel]; rw [ite_eq_left h]; exact ih (by simp at hfuel ⊢; omega)
  | case4 x xs t ts out h ih =>
    rintro (_ | k) hfuel; · simp at hfuel
    dsimp only [stackSortStepFuel]; rw [ite_eq_right h]; exact ih (by simp at hfuel ⊢; omega)

private lemma stackSortStep_nil {α : Type*} (forbidden : List α → Bool) (stack out : List α) :
    stackSortStep forbidden [] stack out = out ++ stack :=
  stackSortStep_eq_fuel forbidden [] stack out (fuel := stack.length + 1) (by simp)

private lemma stackSortStep_cons_nil {α : Type*} (forbidden : List α → Bool)
    (x : α) (xs out : List α) :
    stackSortStep forbidden (x :: xs) [] out = stackSortStep forbidden xs [x] out := by
  rw [stackSortStep_eq_fuel forbidden (x :: xs) [] out (fuel := 2 * xs.length + 2) (by simp; omega),
    stackSortStep_eq_fuel forbidden xs [x] out (fuel := 2 * xs.length + 1) (by simp)]; rfl

private lemma stackSortStep_cons_cons {α : Type*} (forbidden : List α → Bool)
    (x : α) (xs : List α) (t : α) (ts out : List α) :
    stackSortStep forbidden (x :: xs) (t :: ts) out =
      if forbidden (x :: t :: ts) then stackSortStep forbidden (x :: xs) ts (out ++ [t])
      else stackSortStep forbidden xs (x :: t :: ts) out := by
  let fuel := 2 * xs.length + ts.length + 2
  rw [stackSortStep_eq_fuel forbidden (x :: xs) (t :: ts) out (fuel := fuel + 1)
    (by simp [fuel]; omega)]; dsimp only [stackSortStepFuel]; split_ifs with h
  · exact (stackSortStep_eq_fuel forbidden (x :: xs) ts (out ++ [t]) (fuel := fuel)
      (by simp [fuel]; omega)).symm
  · exact (stackSortStep_eq_fuel forbidden xs (x :: t :: ts) out (fuel := fuel)
      (by simp [fuel]; omega)).symm

private def stdRunFuel (forbidden : List ℕ → Bool) (p : List ℕ) : List ℕ :=
  standardize (stackSortStepFuel forbidden (2 * p.length) p [] [])

private lemma stdMap_stackSortRun_eq (forbidden : List ℕ → Bool) :
    stdMap (stackSortRun forbidden) = stdRunFuel forbidden := by
  funext p; rw [stdMap_def, stackSortRun_eq,
    stackSortStep_eq_fuel forbidden p [] [] (fuel := 2 * p.length) (by simp)]; rfl

/-- Deterministic subsequence-pattern-avoiding stack-sorting map reading stack patterns from bottom
to top: pushing `x` onto `stack` is forbidden whenever `(x :: stack).reverse` contains `σ`. -/
def phiPatternBTT {α β : Type*} [DecidableEq α] [DecidableEq β] (σ : List β) (p : List α) :
    List α := stackSortRun (fun w ↦ containsSockPatternBool w.reverse σ) p

/-- Deterministic multiple-pattern-avoiding stack-sorting map reading stack patterns from bottom to
top: pushing `x` onto `stack` is forbidden whenever `(x :: stack).reverse` contains some `σ ∈ S`. -/
def phiMultiPatternBTT {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : List (List β)) (p : List α) : List α :=
  stackSortRun (fun w ↦ S.any fun σ ↦ containsSockPatternBool w.reverse σ) p

theorem phiPatternBTT_def {α β : Type*} [DecidableEq α] [DecidableEq β] (σ : List β) (p : List α) :
    phiPatternBTT σ p = stackSortRun (fun w ↦ containsSockPatternBool w.reverse σ) p := rfl

theorem phiMultiPatternBTT_def {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : List (List β)) (p : List α) : phiMultiPatternBTT S p =
      stackSortRun (fun w ↦ S.any fun σ ↦ containsSockPatternBool w.reverse σ) p := rfl

/-- Avoiding `σ` read from bottom to top is identical to avoiding `σ.reverse` from top to bottom. -/
@[simp, grind =] theorem phiPatternBTT_eq_phiPattern_reverse {α β : Type*}
    [DecidableEq α] [DecidableEq β] (σ : List β) (p : List α) :
    phiPatternBTT σ p = phiPattern σ.reverse p := by
  rw [phiPatternBTT_def, phiPattern_def]; congr 1; funext w; exact Bool.eq_iff_iff.2 (by
    rw [containsSockPatternBool_eq_true_iff, containsSockPatternBool_eq_true_iff,
      containsSockPattern_reverse_iff])

/-- Avoiding `S` read from bottom to top is identical to avoiding `S.map List.reverse` from top to
bottom. -/
@[simp, grind =] theorem phiMultiPatternBTT_eq_phiMultiPattern_map_reverse {α β : Type*}
    [DecidableEq α] [DecidableEq β] (S : List (List β)) (p : List α) :
    phiMultiPatternBTT S p = phiMultiPattern (S.map List.reverse) p := by
  rw [phiMultiPatternBTT_def, phiMultiPattern_def]; congr 1; funext w; exact Bool.eq_iff_iff.2 (by
    simp only [List.any_map, List.any_eq_true, Function.comp_apply,
      containsSockPatternBool_eq_true_iff, containsSockPattern_reverse_iff])

/-- Reversing `patAab` (`[0, 0, 1]`) yields `patBaa` (`[1, 0, 0]`). -/
theorem patAab_reverse : patAab.reverse = patBaa := by
  rw [patAab_def, patBaa_def]; rfl

/-- Avoiding `[patAba, patAab]` read from bottom to top coincides with `phiAbaBaa`. -/
theorem phiMultiPatternBTT_aba_aab {α : Type*} [DecidableEq α] (p : List α) :
    phiMultiPatternBTT [patAba, patAab] p = phiAbaBaa p := by
  rw [phiMultiPatternBTT_eq_phiMultiPattern_map_reverse, List.map_cons, List.map_cons,
    List.map_nil, patAba_reverse, patAab_reverse, ← phiAbaBaa_def]

/-- Avoiding a singleton pattern list `[σ]` is identical to `phiPattern σ`. -/
@[simp, grind =] theorem phiMultiPattern_singleton {α β : Type*} [DecidableEq α] [DecidableEq β]
    (σ : List β) (p : List α) : phiMultiPattern [σ] p = phiPattern σ p := by
  rw [phiMultiPattern_def, phiPattern_def]; congr 1; funext w; simp

/-! ### 2. Necessity of Avoiding `aba` for Eventual Stack-Sortability -/

/-- Any pattern not of the form $a^i b a^j$ is in particular not order-isomorphic to `patAba`. -/
theorem not_orderIsoSock_patAba_of_not_isAbaPowerPattern {β : Type*} [DecidableEq β]
    {σ : List β} (hσ : ¬ IsAbaPowerPattern σ) : ¬ OrderIsoSock σ patAba := fun hiso ↦
  hσ (hiso.isAbaPowerPattern_iff.2 isAbaPowerPattern_patAba)

/-- Reversing a pattern preserves `IsAbaPowerPattern`. -/
@[simp, grind =]
theorem isAbaPowerPattern_reverse_iff {β : Type*} {σ : List β} :
    IsAbaPowerPattern σ.reverse ↔ IsAbaPowerPattern σ := by
  have haux : ∀ τ : List β, IsAbaPowerPattern τ → IsAbaPowerPattern τ.reverse := by
    rintro τ ⟨a, b, i, j, hab, hi, hj, rfl⟩
    exact ⟨a, b, j, i, hab, hj, hi, by simp [List.append_assoc]⟩
  exact ⟨fun h ↦ by simpa using haux σ.reverse h, haux σ⟩

private lemma multiForb_congr_orderIso {α α' β : Type*}
    [DecidableEq α] [DecidableEq α'] [DecidableEq β]
    (G : List (List β)) {w₁ : List α} {w₂ : List α'} (hw : OrderIsoSock w₁ w₂) :
    (G.any fun σ ↦ containsSockPatternBool w₁ σ) =
      (G.any fun σ ↦ containsSockPatternBool w₂ σ) :=
  Bool.eq_iff_iff.2 (by
    simp only [List.any_eq_true, containsSockPatternBool_eq_true_iff]
    exact exists_congr fun σ ↦ and_congr_right fun _ ↦
      hw.containsSockPattern_iff (OrderIsoSock.refl σ))

private lemma sublist_patAba_cases {s : List ℕ} (hs : s <+ [0, 1, 0]) :
    (∃ t ∈ ([1, 0] : List ℕ).sublists, OrderIsoSock s t) ∨ s = [0, 0] ∨ s = patAba := by
  have hmem : s ∈ ([0, 1, 0] : List ℕ).sublists := List.mem_sublists.2 hs
  clear hs; revert s; decide

private lemma multiForb_double_zero_of_aba {β : Type*} [DecidableEq β]
    {G : List (List β)} (hG : ∀ σ ∈ G, ¬ OrderIsoSock σ patAba)
    (h10 : (G.any fun σ ↦ containsSockPatternBool ([1, 0] : List ℕ) σ) = false)
    (h010 : (G.any fun σ ↦ containsSockPatternBool ([0, 1, 0] : List ℕ) σ) = true) :
    ∃ σ ∈ G, OrderIsoSock ([0, 0] : List ℕ) σ := by
  simp only [List.any_eq_true, containsSockPatternBool_eq_true_iff, containsSockPattern_def] at h010
  obtain ⟨σ, hσG, s, hs_sub, hiso⟩ := h010
  rcases sublist_patAba_cases hs_sub with ⟨t, ht_mem, hst⟩ | rfl | rfl
  · exfalso
    have ht_forb : (G.any fun τ ↦ containsSockPatternBool ([1, 0] : List ℕ) τ) = true := by
      simp only [List.any_eq_true, containsSockPatternBool_eq_true_iff, containsSockPattern_def]
      exact ⟨σ, hσG, t, List.mem_sublists.1 ht_mem, hst.symm.trans hiso⟩
    rw [h10] at ht_forb; exact Bool.false_ne_true ht_forb
  · exact ⟨σ, hσG, hiso⟩
  · exact absurd hiso.symm (hG σ hσG)

private lemma phiMultiPattern_aba_fixed_of_cases {β : Type*} [DecidableEq β] {G : List (List β)}
    (h : (G.any fun σ ↦ containsSockPatternBool ([1, 0] : List ℕ) σ) = true ∨
      (¬ (G.any fun σ ↦ containsSockPatternBool ([1, 0] : List ℕ) σ) = true ∧
        ¬ (G.any fun σ ↦ containsSockPatternBool ([0, 1, 0] : List ℕ) σ) = true)) :
    phiMultiPattern G [0, 1, 0] = [0, 1, 0] := by
  let forb : List ℕ → Bool := fun w ↦ G.any fun σ ↦ containsSockPatternBool w σ
  rw [phiMultiPattern_def, stackSortRun_eq]
  change stackSortStep forb [0, 1, 0] [] [] = [0, 1, 0]
  rcases h with h10 | ⟨h10, h010⟩
  · have h01 : forb [0, 1] = true := (multiForb_congr_orderIso G (by decide)).trans h10
    rw [stackSortStep_cons_nil, stackSortStep_cons_cons, ite_eq_left h10, List.nil_append,
      stackSortStep_cons_nil, stackSortStep_cons_cons, ite_eq_left h01,
      stackSortStep_cons_nil, stackSortStep_nil]; rfl
  · rw [stackSortStep_cons_nil, stackSortStep_cons_cons, ite_eq_right h10,
      stackSortStep_cons_cons, ite_eq_right h010, stackSortStep_nil]; rfl

/-- Core fixed-point/period-2 lemma for multiple-pattern stack-sorting: if no pattern in `G` is
order-isomorphic to `patAba`, then either `phiMultiPattern G` fixes `[0, 1, 0]`, or it maps
`[0, 1, 0, 1]` to `[1, 0, 1, 0]`. -/
theorem phiMultiPattern_aba_or_abab {β : Type*} [DecidableEq β]
    {G : List (List β)} (hG : ∀ σ ∈ G, ¬ OrderIsoSock σ patAba) :
    phiMultiPattern G [0, 1, 0] = [0, 1, 0] ∨
      phiMultiPattern G [0, 1, 0, 1] = [1, 0, 1, 0] := by
  let forb : List ℕ → Bool := fun w ↦ G.any fun σ ↦ containsSockPatternBool w σ
  by_cases h10 : forb [1, 0] = true
  · exact Or.inl (phiMultiPattern_aba_fixed_of_cases (Or.inl h10))
  · by_cases h010 : forb [0, 1, 0] = true
    · right
      obtain ⟨σ, hσG, hiso00⟩ := multiForb_double_zero_of_aba hG (Bool.eq_false_iff.2 h10) h010
      have h00 : forb [0, 0] = true := by
        simp only [forb, List.any_eq_true, containsSockPatternBool_eq_true_iff,
          containsSockPattern_def]
        exact ⟨σ, hσG, [0, 0], List.Sublist.refl _, hiso00⟩
      rw [phiMultiPattern_def, stackSortRun_eq]
      change stackSortStep forb [0, 1, 0, 1] [] [] = [1, 0, 1, 0]
      rw [stackSortStep_cons_nil, stackSortStep_cons_cons, ite_eq_right h10,
        stackSortStep_cons_cons, ite_eq_left h010, List.nil_append,
        stackSortStep_cons_cons, ite_eq_left h00,
        stackSortStep_cons_nil, stackSortStep_cons_cons, ite_eq_right h10, stackSortStep_nil]
      rfl
    · exact Or.inl (phiMultiPattern_aba_fixed_of_cases (Or.inr ⟨h10, h010⟩))

private lemma not_isEventuallySortable_of_fixed {α : Type*} {φ : List α → List α} {p : List α}
    (hfix : φ p = p) (hunsort : ¬ IsSortedSockSeq p) : ¬ IsEventuallySortable φ p := by
  rw [isEventuallySortable_def]
  rintro ⟨k, hk⟩; exact hunsort (Function.iterate_fixed hfix k ▸ isKStackSortable_def.1 hk)

private lemma not_isEventuallySortable_abab {β : Type*} [DecidableEq β]
    {G : List (List β)} (h : phiMultiPattern G [0, 1, 0, 1] = [1, 0, 1, 0]) :
    ¬ IsEventuallySortable (stdMap (phiMultiPattern G)) [0, 1, 0, 1] ∧
      ¬ IsEventuallySortable (phiMultiPattern G) [0, 1, 0, 1] := by
  have hunsort0 : ¬ IsSortedSockSeq ([0, 1, 0, 1] : List ℕ) := by decide
  have hunsort1 : ¬ IsSortedSockSeq ([1, 0, 1, 0] : List ℕ) := by decide
  have hstd_fix : stdMap (phiMultiPattern G) [0, 1, 0, 1] = [0, 1, 0, 1] := by
    rw [stdMap_def, h]; decide
  have hsw : phiMultiPattern G [1, 0, 1, 0] = [0, 1, 0, 1] := by
    let sw : ℕ → ℕ := fun x ↦ 1 - x
    have hinj : Set.InjOn sw {x | x ∈ ([0, 1, 0, 1] : List ℕ)} := by
      intro a ha b hb hab
      simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        simp [sw] at hab ⊢
    have hmap := phiMultiPattern_map_of_injOn G hinj
    change phiMultiPattern G [1, 0, 1, 0] = (phiMultiPattern G [0, 1, 0, 1]).map sw at hmap
    rw [h] at hmap; exact hmap
  refine ⟨not_isEventuallySortable_of_fixed hstd_fix hunsort0, ?_⟩
  have htwo : ∀ k : ℕ,
      (phiMultiPattern G)^[k] [0, 1, 0, 1] = [0, 1, 0, 1] ∨
        (phiMultiPattern G)^[k] [0, 1, 0, 1] = [1, 0, 1, 0] := fun k ↦ by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hk | hk
      · rw [hk, h]; exact Or.inr rfl
      · rw [hk, hsw]; exact Or.inl rfl
  rw [isEventuallySortable_def]; rintro ⟨k, hk⟩
  rcases htwo k with hk' | hk'
  · exact hunsort0 (hk' ▸ isKStackSortable_def.1 hk)
  · exact hunsort1 (hk' ▸ isKStackSortable_def.1 hk)

private lemma isSortedSockSeq_of_card_toFinset_le_one {α : Type*} [DecidableEq α]
    {p : List α} (hcard : p.toFinset.card ≤ 1) : IsSortedSockSeq p := by
  rw [isSortedSockSeq_def]; intro i j k hi hj hk _
  exact Finset.card_le_one.1 hcard _ (List.mem_toFinset.2 (List.getElem_mem _))
    _ (List.mem_toFinset.2 (List.getElem_mem _))

/-- The set of standardized sequences over a `k`-sock alphabet contains an unsorted sequence if and
only if `2 ≤ k`. -/
theorem exists_unsorted_alphabetSeqs_iff {k : ℕ} :
    (∃ n, ∃ q ∈ alphabetSeqs k n, ¬ IsSortedSockSeq q) ↔ 2 ≤ k := by
  refine ⟨fun ⟨_, q, hq, hunsort⟩ ↦ ?_, fun hk ↦ ⟨3, [0, 1, 0], mem_alphabetSeqs.2 ⟨rfl, by decide,
    ?_⟩, by decide⟩⟩
  · by_contra hlt
    exact hunsort (isSortedSockSeq_of_card_toFinset_le_one
      ((mem_alphabetSeqs.1 hq).2.2.trans (by omega)))
  · have hc : ([0, 1, 0] : List ℕ).toFinset.card = 2 := by decide
    omega

/-- Stronger alphabet-set necessity theorem: if an alphabet of `k` socks admits an unsorted
sequence and no pattern in `G` is order-isomorphic to `patAba`, then some unsorted sequence in
`alphabetSeqs k n` (`n = 3` or `n = 4`) is never sorted by `phiMultiPattern G`. -/
theorem exists_unsortable_alphabetSeqs_phiMultiPattern_of_not_orderIsoSock
    {β : Type*} [DecidableEq β] {k : ℕ} {G : List (List β)}
    (hk : ∃ n, ∃ q ∈ alphabetSeqs k n, ¬ IsSortedSockSeq q)
    (hG : ∀ σ ∈ G, ¬ OrderIsoSock σ patAba) :
    ∃ n, ∃ p ∈ alphabetSeqs k n, ¬ IsSortedSockSeq p ∧
      ¬ IsEventuallySortable (stdMap (phiMultiPattern G)) p ∧
      ¬ IsEventuallySortable (phiMultiPattern G) p := by
  have hk2 : 2 ≤ k := exists_unsorted_alphabetSeqs_iff.1 hk
  rcases phiMultiPattern_aba_or_abab hG with hfix | habab
  · have hc : ([0, 1, 0] : List ℕ).toFinset.card = 2 := by decide
    have hunsort : ¬ IsSortedSockSeq ([0, 1, 0] : List ℕ) := by decide
    have hstd_fix : stdMap (phiMultiPattern G) [0, 1, 0] = [0, 1, 0] := by
      rw [stdMap_def, hfix]; decide
    exact ⟨3, [0, 1, 0], mem_alphabetSeqs.2 ⟨rfl, by decide, by omega⟩, hunsort,
      not_isEventuallySortable_of_fixed hstd_fix hunsort,
      not_isEventuallySortable_of_fixed hfix hunsort⟩
  · have hc : ([0, 1, 0, 1] : List ℕ).toFinset.card = 2 := by decide
    have hnot := not_isEventuallySortable_abab habab
    exact ⟨4, [0, 1, 0, 1], mem_alphabetSeqs.2 ⟨rfl, by decide, by omega⟩,
      by decide, hnot.1, hnot.2⟩

/-- Necessity of an $a^i b a^j$ pattern for multiple-pattern stack-sorting over an alphabet of `k`
socks admitting unsorted sequences. -/
theorem exists_unsortable_alphabetSeqs_phiMultiPattern {β : Type*} [DecidableEq β] {k : ℕ}
    {G : List (List β)} (hk : ∃ n, ∃ q ∈ alphabetSeqs k n, ¬ IsSortedSockSeq q)
    (hG : ∀ σ ∈ G, ¬ IsAbaPowerPattern σ) :
    ∃ n, ∃ p ∈ alphabetSeqs k n, ¬ IsSortedSockSeq p ∧
      ¬ IsEventuallySortable (stdMap (phiMultiPattern G)) p ∧
      ¬ IsEventuallySortable (phiMultiPattern G) p :=
  exists_unsortable_alphabetSeqs_phiMultiPattern_of_not_orderIsoSock hk fun σ hσ ↦
    not_orderIsoSock_patAba_of_not_isAbaPowerPattern (hG σ hσ)

/-- Bottom-to-top counterpart of `exists_unsortable_alphabetSeqs_phiMultiPattern`. -/
theorem exists_unsortable_alphabetSeqs_phiMultiPatternBTT {β : Type*} [DecidableEq β] {k : ℕ}
    {G : List (List β)} (hk : ∃ n, ∃ q ∈ alphabetSeqs k n, ¬ IsSortedSockSeq q)
    (hG : ∀ σ ∈ G, ¬ IsAbaPowerPattern σ) :
    ∃ n, ∃ p ∈ alphabetSeqs k n, ¬ IsSortedSockSeq p ∧
      ¬ IsEventuallySortable (stdMap (phiMultiPatternBTT G)) p ∧
      ¬ IsEventuallySortable (phiMultiPatternBTT G) p := by
  rw [show (phiMultiPatternBTT G : List ℕ → List ℕ) = phiMultiPattern (G.map List.reverse) from
    funext fun p ↦ phiMultiPatternBTT_eq_phiMultiPattern_map_reverse G p]
  refine exists_unsortable_alphabetSeqs_phiMultiPattern hk fun τ hτ hc ↦ ?_
  obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hτ
  exact hG σ hσ (isAbaPowerPattern_reverse_iff.1 hc)

/-- Single-pattern necessity of $a^i b a^j$ over an alphabet admitting unsorted sequences. -/
theorem exists_unsortable_alphabetSeqs_phiPattern {β : Type*} [DecidableEq β] {k : ℕ} {σ : List β}
    (hk : ∃ n, ∃ q ∈ alphabetSeqs k n, ¬ IsSortedSockSeq q) (hσ : ¬ IsAbaPowerPattern σ) :
    ∃ n, ∃ p ∈ alphabetSeqs k n, ¬ IsSortedSockSeq p ∧
      ¬ IsEventuallySortable (stdMap (phiPattern σ)) p ∧
      ¬ IsEventuallySortable (phiPattern σ) p := by
  rw [show (phiPattern σ : List ℕ → List ℕ) = phiMultiPattern [σ] from
    funext fun p ↦ (phiMultiPattern_singleton σ p).symm]
  exact exists_unsortable_alphabetSeqs_phiMultiPattern hk fun τ hτ ↦ List.mem_singleton.1 hτ ▸ hσ

/-- Bottom-to-top single-pattern counterpart of `exists_unsortable_alphabetSeqs_phiPattern`. -/
theorem exists_unsortable_alphabetSeqs_phiPatternBTT {β : Type*} [DecidableEq β] {k : ℕ}
    {σ : List β} (hk : ∃ n, ∃ q ∈ alphabetSeqs k n, ¬ IsSortedSockSeq q)
    (hσ : ¬ IsAbaPowerPattern σ) :
    ∃ n, ∃ p ∈ alphabetSeqs k n, ¬ IsSortedSockSeq p ∧
      ¬ IsEventuallySortable (stdMap (phiPatternBTT σ)) p ∧
      ¬ IsEventuallySortable (phiPatternBTT σ) p := by
  rw [show (phiPatternBTT σ : List ℕ → List ℕ) = phiPattern σ.reverse from
    funext fun p ↦ phiPatternBTT_eq_phiPattern_reverse σ p]
  exact exists_unsortable_alphabetSeqs_phiPattern hk fun hc ↦
    hσ (isAbaPowerPattern_reverse_iff.1 hc)

/-- Computable finite set of standardized sock sequences formed from sub-multisets of `M`. -/
def submultisetSeqs {α : Type*} [DecidableEq α] (M : Multiset α) : Finset (List ℕ) :=
  M.powerset.toFinset.biUnion multisetSeqs

theorem submultisetSeqs_def {α : Type*} [DecidableEq α] (M : Multiset α) :
    submultisetSeqs M = M.powerset.toFinset.biUnion multisetSeqs := rfl

@[simp, grind =] theorem mem_submultisetSeqs {α : Type*} [DecidableEq α] {M : Multiset α}
    {p : List ℕ} :
    p ∈ submultisetSeqs M ↔ ∃ w : List α, Multiset.ofList w ≤ M ∧ standardize w = p := by
  simp only [submultisetSeqs, Finset.mem_biUnion, Multiset.mem_toFinset, Multiset.mem_powerset,
    mem_multisetSeqs]
  exact ⟨fun ⟨N, hN, w, hw, hstd⟩ ↦ ⟨w, hw ▸ hN, hstd⟩,
    fun ⟨w, hw, hstd⟩ ↦ ⟨Multiset.ofList w, hw, w, rfl, hstd⟩⟩

/-- If `submultisetSeqs M` is not entirely sorted, then `[0, 1, 0] ∈ submultisetSeqs M`. -/
theorem patAba_mem_submultisetSeqs_of_exists_unsorted {α : Type*} [DecidableEq α] {M : Multiset α}
    (hM : ∃ q ∈ submultisetSeqs M, ¬ IsSortedSockSeq q) : [0, 1, 0] ∈ submultisetSeqs M := by
  obtain ⟨q, hq, hunsort⟩ := hM; obtain ⟨w, hwM, rfl⟩ := mem_submultisetSeqs.1 hq
  have hw_unsort : ¬ IsSortedSockSeq w := fun hw ↦ hunsort ((isSortedSockSeq_standardize w).2 hw)
  have hpat : ContainsSockPattern w patAba := by
    by_contra hnot; exact hw_unsort (isSortedSockSeq_iff_not_containsSockPattern_patAba.2 hnot)
  obtain ⟨s, hs_sub, hiso⟩ := containsSockPattern_def.1 hpat
  exact mem_submultisetSeqs.2 ⟨s, (Multiset.coe_le.2 hs_sub.subperm).trans hwM,
    (orderIsoSock_def.1 hiso).trans standardize_patAba⟩

/-- Sub-multiset necessity theorem when no pattern in `G` is order-isomorphic to `aba` or `aa`. -/
theorem submultisetSeqs_unsortable_phiMultiPattern_of_not_orderIsoSock
    {α β : Type*} [DecidableEq α] [DecidableEq β] {M : Multiset α} {G : List (List β)}
    (hM : ∃ q ∈ submultisetSeqs M, ¬ IsSortedSockSeq q)
    (hG : ∀ σ ∈ G, ¬ OrderIsoSock σ patAba ∧ ¬ OrderIsoSock σ [0, 0]) :
    [0, 1, 0] ∈ submultisetSeqs M ∧ ¬ IsSortedSockSeq ([0, 1, 0] : List ℕ) ∧
      ¬ IsEventuallySortable (stdMap (phiMultiPattern G)) [0, 1, 0] ∧
      ¬ IsEventuallySortable (phiMultiPattern G) [0, 1, 0] := by
  have hfix : phiMultiPattern G [0, 1, 0] = [0, 1, 0] := by
    by_cases h10 : (G.any fun σ ↦ containsSockPatternBool ([1, 0] : List ℕ) σ) = true
    · exact phiMultiPattern_aba_fixed_of_cases (Or.inl h10)
    · refine phiMultiPattern_aba_fixed_of_cases (Or.inr ⟨h10, fun h010 ↦ ?_⟩)
      obtain ⟨σ, hσG, hiso00⟩ := multiForb_double_zero_of_aba
        (fun τ hτ ↦ (hG τ hτ).1) (Bool.eq_false_iff.2 h10) h010
      exact (hG σ hσG).2 hiso00.symm
  have hstd_fix : stdMap (phiMultiPattern G) [0, 1, 0] = [0, 1, 0] := by
    rw [stdMap_def, hfix]; decide
  have hunsort : ¬ IsSortedSockSeq ([0, 1, 0] : List ℕ) := by decide
  exact ⟨patAba_mem_submultisetSeqs_of_exists_unsorted hM, hunsort,
    not_isEventuallySortable_of_fixed hstd_fix hunsort,
    not_isEventuallySortable_of_fixed hfix hunsort⟩

/-- Sub-multiset necessity theorem for patterns with at least two distinct socks avoiding
$a^i b a^j$. -/
theorem submultisetSeqs_unsortable_phiMultiPattern
    {α β : Type*} [DecidableEq α] [DecidableEq β] {M : Multiset α} {G : List (List β)}
    (hM : ∃ q ∈ submultisetSeqs M, ¬ IsSortedSockSeq q)
    (hG : ∀ σ ∈ G, ¬ IsAbaPowerPattern σ ∧ 2 ≤ σ.toFinset.card) :
    [0, 1, 0] ∈ submultisetSeqs M ∧ ¬ IsSortedSockSeq ([0, 1, 0] : List ℕ) ∧
      ¬ IsEventuallySortable (stdMap (phiMultiPattern G)) [0, 1, 0] ∧
      ¬ IsEventuallySortable (phiMultiPattern G) [0, 1, 0] := by
  refine submultisetSeqs_unsortable_phiMultiPattern_of_not_orderIsoSock hM fun σ hσ ↦
    ⟨not_orderIsoSock_patAba_of_not_isAbaPowerPattern (hG σ hσ).1, fun hiso00 ↦ ?_⟩
  have hcard : σ.toFinset.card = 1 := by
    rw [← card_toFinset_standardize σ, orderIsoSock_def.1 hiso00]; decide
  have h2 := (hG σ hσ).2; omega

/-- Single-pattern sub-multiset necessity corollary for patterns with at least two socks. -/
theorem submultisetSeqs_unsortable_phiPattern
    {α β : Type*} [DecidableEq α] [DecidableEq β] {M : Multiset α} {σ : List β}
    (hM : ∃ q ∈ submultisetSeqs M, ¬ IsSortedSockSeq q)
    (hσ : ¬ IsAbaPowerPattern σ) (hcard : 2 ≤ σ.toFinset.card) :
    [0, 1, 0] ∈ submultisetSeqs M ∧ ¬ IsSortedSockSeq ([0, 1, 0] : List ℕ) ∧
      ¬ IsEventuallySortable (stdMap (phiPattern σ)) [0, 1, 0] ∧
      ¬ IsEventuallySortable (phiPattern σ) [0, 1, 0] := by
  rw [show (phiPattern σ : List ℕ → List ℕ) = phiMultiPattern [σ] from
    funext fun p ↦ (phiMultiPattern_singleton σ p).symm]
  exact submultisetSeqs_unsortable_phiMultiPattern hM fun τ hτ ↦
    List.mem_singleton.1 hτ ▸ ⟨hσ, hcard⟩

private lemma count_eq_countP_range {α : Type*} [DecidableEq α] (u : List α) (y : α) :
    u.count y = (List.range u.length).countP fun j ↦ decide (u[j]? = some y) := by
  induction u with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map,
      List.count_cons, ih]
    have h2 : ((List.range bs.length).countP
        ((fun j ↦ decide ((b :: bs)[j]? = some y)) ∘ Nat.succ)) =
        (List.range bs.length).countP (fun j ↦ decide (bs[j]? = some y)) := rfl
    rw [h2]; by_cases h : b = y <;> simp [h]

private lemma mem_multisetSeqs_ofList_props {w₀ : List ℕ} {p : List ℕ}
    (hp : p ∈ multisetSeqs (Multiset.ofList w₀)) :
    p ∈ standardizedSeqs w₀.length ∧ p.toFinset.card = w₀.toFinset.card ∧
      ∀ x ∈ p, ∃ a ∈ w₀, p.count x = w₀.count a := by
  obtain ⟨w, hwM, rfl⟩ := mem_multisetSeqs.1 hp; have hw : w ~ w₀ := Quotient.exact hwM
  have hto : w.toFinset = w₀.toFinset := by ext a; simp [hw.mem_iff]
  refine ⟨mem_standardizedSeqs.2 ⟨(length_standardize w).trans hw.length_eq,
      isStandardized_standardize w⟩,
    (card_toFinset_standardize w).trans (congrArg Finset.card hto), fun x hx ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; have hiw : i < w.length := by simpa using hi
  refine ⟨w[i]'hiw, hw.mem_iff.1 (List.getElem_mem hiw), ?_⟩
  rw [← hw.count_eq, count_eq_countP_range, count_eq_countP_range, length_standardize]
  refine List.countP_congr fun j hj ↦ ?_
  have hjw : j < w.length := List.mem_range.1 hj
  have hjs : j < (standardize w).length := by simpa using hjw
  simp only [decide_eq_true_eq, List.getElem?_eq_getElem hjs, List.getElem?_eq_getElem hjw,
    Option.some.injEq]
  exact getElem_standardize_eq_iff w hjw hiw

private lemma not_isAbaPowerPattern_of_card_gt_two {β : Type*} [DecidableEq β]
    {σ : List β} (hcard : 2 < σ.toFinset.card) : ¬ IsAbaPowerPattern σ := by
  rw [isAbaPowerPattern_def]; rintro ⟨a, b, i, j, _, _, _, rfl⟩
  have hsub : (List.replicate i a ++ [b] ++ List.replicate j a).toFinset ⊆ {a, b} := fun x hx ↦ by
    simp only [List.mem_toFinset, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hx with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> tauto
  have hle : (List.replicate i a ++ [b] ++ List.replicate j a).toFinset.card ≤ 2 :=
    (Finset.card_le_card hsub).trans ((Finset.card_insert_le a {b}).trans (by simp))
  omega

/-- Fixed-multiset counterexample for single-pattern avoidance: `σ = [0, 0]` avoids $a^i b a^j$
and `[0, 1, 0] ∈ multisetSeqs {0, 0, 1}` is unsorted, yet every element of `multisetSeqs {0, 0, 1}`
is eventually sortable under `phiPattern [0, 0]`. -/
theorem multisetSeqs_counterexample_single_aa :
    let M : Multiset ℕ := Multiset.ofList [0, 0, 1]
    ¬ IsAbaPowerPattern ([0, 0] : List ℕ) ∧ [0, 1, 0] ∈ multisetSeqs M ∧
      ¬ IsSortedSockSeq ([0, 1, 0] : List ℕ) ∧
      (∀ p ∈ multisetSeqs M, ¬ IsSortedSockSeq p →
        IsKStackSortable (stdMap (phiPattern [0, 0])) 1 p) ∧
      (∀ p ∈ multisetSeqs M, ∃ k, 1 ≤ k ∧ IsKStackSortable (stdMap (phiPattern [0, 0])) k p) ∧
      (∀ p ∈ multisetSeqs M, IsEventuallySortable (stdMap (phiPattern [0, 0])) p) := by
  dsimp only
  have hnot_pow : ¬ IsAbaPowerPattern ([0, 0] : List ℕ) := by
    rw [isAbaPowerPattern_def]; rintro ⟨_, _, i, j, _, hi, hj, heq⟩
    have hlen := congrArg List.length heq
    simp only [List.length_cons, List.length_nil, List.length_append, List.length_replicate] at hlen
    omega
  rw [show stdMap (phiPattern ([0, 0] : List ℕ)) =
    stdRunFuel (fun s ↦ containsSockPatternBool s ([0, 0] : List ℕ)) from by
    rw [show (phiPattern ([0, 0] : List ℕ) : List ℕ → List ℕ) = _ from
      funext fun p ↦ phiPattern_def _ p, stdMap_stackSortRun_eq]]
  let S3 := (standardizedSeqs 3).filter fun q ↦ q.toFinset.card = 2
  have hsub : ∀ p ∈ multisetSeqs (Multiset.ofList [0, 0, 1]), p ∈ S3 := fun p hp ↦
    Finset.mem_filter.2 ⟨(mem_multisetSeqs_ofList_props hp).1,
      (mem_multisetSeqs_ofList_props hp).2.1.trans (by decide)⟩
  have hS3_one : ∀ p ∈ S3, ¬ IsSortedSockSeq p →
      IsKStackSortable (stdRunFuel (fun s ↦ containsSockPatternBool s ([0, 0] : List ℕ))) 1 p := by
    decide
  have hS3_pos : ∀ p ∈ S3, ∃ k ∈ Finset.Icc 1 3,
      IsKStackSortable (stdRunFuel (fun s ↦ containsSockPatternBool s ([0, 0] : List ℕ))) k p := by
    decide
  refine ⟨hnot_pow, mem_multisetSeqs.2 ⟨[0, 1, 0], Quotient.sound (by decide), by decide⟩,
    by decide, fun p hp ↦ hS3_one p (hsub p hp), fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨k, hk_mem, hk_sort⟩ := hS3_pos p (hsub p hp)
    exact ⟨k, (Finset.mem_Icc.1 hk_mem).1, hk_sort⟩
  · obtain ⟨k, _, hk_sort⟩ := hS3_pos p (hsub p hp); exact ⟨k, hk_sort⟩

private lemma pair_three_socks_not_abaPower {σ₁ σ₂ : List ℕ}
    (h₁ : σ₁.toFinset.card = 3) (h₂ : σ₂.toFinset.card = 3) :
    ∀ σ ∈ [σ₁, σ₂], ¬ IsAbaPowerPattern σ ∧ σ.toFinset.card = 3 := fun σ hσ ↦ by
  rcases List.mem_cons.1 hσ with rfl | hσ'
  · exact ⟨not_isAbaPowerPattern_of_card_gt_two (by omega), h₁⟩
  · rw [List.mem_singleton.1 hσ']; exact ⟨not_isAbaPowerPattern_of_card_gt_two (by omega), h₂⟩

/-- Fixed-multiset counterexample for multiple-pattern avoidance: for
`G = [[0, 1, 0, 2], [0, 1, 2, 0]]` and `M = {0, 0, 1, 1, 2}`, `multisetSeqs M` contains unsorted
sequences yet every sequence in `multisetSeqs M` is $2$-stack-sortable. -/
theorem multisetSeqs_counterexample_multi_four :
    let G : List (List ℕ) := [[0, 1, 0, 2], [0, 1, 2, 0]]
    let M : Multiset ℕ := Multiset.ofList [0, 0, 1, 1, 2]
    (∀ σ ∈ G, ¬ IsAbaPowerPattern σ ∧ σ.toFinset.card = 3) ∧
      (∃ q ∈ multisetSeqs M, ¬ IsSortedSockSeq q) ∧
      (∀ p ∈ multisetSeqs M, IsKStackSortable (stdMap (phiMultiPattern G)) 2 p) := by
  dsimp only; let G : List (List ℕ) := [[0, 1, 0, 2], [0, 1, 2, 0]]
  rw [show stdMap (phiMultiPattern G) =
    stdRunFuel (fun s ↦ G.any fun σ ↦ containsSockPatternBool s σ) from by
    rw [show (phiMultiPattern G : List ℕ → List ℕ) = _ from
      funext fun p ↦ phiMultiPattern_def G p, stdMap_stackSortRun_eq]]
  let S5 := (standardizedSeqs 5).filter fun q ↦
    q.toFinset.card = 3 ∧ q.all fun x ↦ decide (q.count x ≤ 2)
  have hcnt_w : ∀ a ∈ ([0, 0, 1, 1, 2] : List ℕ), ([0, 0, 1, 1, 2] : List ℕ).count a ≤ 2 := by
    decide
  have hsub : ∀ p ∈ multisetSeqs (Multiset.ofList [0, 0, 1, 1, 2]), p ∈ S5 := fun p hp ↦ by
    obtain ⟨h1, h2, h3⟩ := mem_multisetSeqs_ofList_props hp
    refine Finset.mem_filter.2 ⟨h1, h2.trans (by decide), List.all_eq_true.2 fun x hx ↦ ?_⟩
    obtain ⟨a, ha, hcnt⟩ := h3 x hx; simp [hcnt, hcnt_w a ha]
  have hS5_sort : ∀ p ∈ S5,
      IsKStackSortable (stdRunFuel (fun s ↦ G.any fun σ ↦ containsSockPatternBool s σ)) 2 p := by
    decide
  exact ⟨pair_three_socks_not_abaPower (by decide) (by decide),
    ⟨[0, 1, 0, 1, 2], mem_multisetSeqs.2 ⟨[0, 1, 0, 1, 2], Quotient.sound (by decide), by decide⟩,
      by decide⟩, fun p hp ↦ hS5_sort p (hsub p hp)⟩

/-- Bottom-to-top counterpart of `multisetSeqs_counterexample_multi_four`. -/
theorem multisetSeqs_counterexample_multi_four_btt :
    let G_btt : List (List ℕ) := [[2, 0, 1, 0], [0, 1, 2, 0]]
    let M : Multiset ℕ := Multiset.ofList [0, 0, 1, 1, 2]
    (∀ σ ∈ G_btt, ¬ IsAbaPowerPattern σ ∧ σ.toFinset.card = 3) ∧
      (∃ q ∈ multisetSeqs M, ¬ IsSortedSockSeq q) ∧
      (∀ p ∈ multisetSeqs M, IsKStackSortable (stdMap (phiMultiPatternBTT G_btt)) 2 p) := by
  dsimp only; have hce := multisetSeqs_counterexample_multi_four; dsimp only at hce
  rw [show (phiMultiPatternBTT ([[2, 0, 1, 0], [0, 1, 2, 0]] : List (List ℕ)) :
      List ℕ → List ℕ) = phiMultiPattern ([[0, 1, 0, 2], [0, 1, 2, 0]] : List (List ℕ)) from by
    funext p; rw [phiMultiPatternBTT_eq_phiMultiPattern_map_reverse]
    refine phiMultiPattern_congr_patterns ?_ ?_ p
    · intro σ₁ h1
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · exact ⟨[0, 1, 0, 2], List.mem_cons_self, rfl⟩
      · exact ⟨[0, 1, 2, 0], List.mem_cons_of_mem _ List.mem_cons_self, by decide⟩
    · intro σ₂ h2; rcases List.mem_cons.1 h2 with rfl | h2'
      · exact ⟨[0, 1, 0, 2], List.mem_cons_self, rfl⟩
      · rw [List.mem_singleton.1 h2']
        exact ⟨[0, 2, 1, 0], List.mem_cons_of_mem _ List.mem_cons_self, by decide⟩]
  exact ⟨pair_three_socks_not_abaPower (by decide) (by decide), hce.2.1, hce.2.2⟩

/-! ### 3. Structural Characterization and Enumeration for $\phi_{\{aba, aab\}}$ -/

private def forbAbaBaa {α : Type*} [DecidableEq α] (w : List α) : Bool :=
  [patAba, patBaa].any fun σ ↦ containsSockPatternBool w σ

private lemma phiAbaBaa_eq_step {α : Type*} [DecidableEq α] (p : List α) :
    phiAbaBaa p = stackSortStep forbAbaBaa p [] [] := by
  rw [phiAbaBaa_def, phiMultiPattern_def, stackSortRun_eq]; rfl

private lemma orderIsoSock_patBaa_iff {α : Type*} [DecidableEq α] {s : List α} :
    OrderIsoSock s patBaa ↔ ∃ b a : α, b ≠ a ∧ s = [b, a, a] := by
  have hbaa : OrderIsoSock patBaa patAbb := by decide
  rw [show (OrderIsoSock s patBaa ↔ OrderIsoSock s patAbb) from
    ⟨fun h ↦ h.trans hbaa, fun h ↦ h.trans hbaa.symm⟩, orderIsoSock_patAbb_iff]

private lemma forbAbaBaa_eq_true_iff {α : Type*} [DecidableEq α] {w : List α} :
    forbAbaBaa w = true ↔
      ∃ s : List α, s <+ w ∧
        ((∃ a b : α, a ≠ b ∧ s = [a, b, a]) ∨ (∃ b a : α, b ≠ a ∧ s = [b, a, a])) := by
  simp only [forbAbaBaa, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    containsSockPatternBool_eq_true_iff, containsSockPattern_def,
    orderIsoSock_patAba_iff, orderIsoSock_patBaa_iff]
  exact ⟨by rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩); exacts [⟨s, hs, Or.inl h⟩, ⟨s, hs, Or.inr h⟩],
    by rintro ⟨s, hs, h | h⟩; exacts [Or.inl ⟨s, hs, h⟩, Or.inr ⟨s, hs, h⟩]⟩

private lemma forbAbaBaa_of_length_le_two {α : Type*} [DecidableEq α] {w : List α}
    (hw : w.length ≤ 2) : forbAbaBaa w = false := by
  rw [Bool.eq_false_iff]; rintro htrue
  obtain ⟨s, hs, (⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩)⟩ := forbAbaBaa_eq_true_iff.1 htrue <;>
    { have hlen := hs.length_le; simp at hlen; omega }

private lemma forbAbaBaa_replicate {α : Type*} [DecidableEq α] (n : ℕ) (x : α) :
    forbAbaBaa (List.replicate n x) = false := by
  rw [Bool.eq_false_iff]; rintro htrue
  obtain ⟨s, hs, (⟨a, b, hab, rfl⟩ | ⟨b, a, hba, rfl⟩)⟩ := forbAbaBaa_eq_true_iff.1 htrue
  · exact hab ((List.eq_of_mem_replicate (hs.subset (by simp))).trans
      (List.eq_of_mem_replicate (hs.subset (by simp))).symm)
  · exact hba ((List.eq_of_mem_replicate (hs.subset (by simp))).trans
      (List.eq_of_mem_replicate (hs.subset (by simp))).symm)

private lemma forbAbaBaa_append_singleton_of_notMem {α : Type*} [DecidableEq α]
    {u : List α} {x : α} (hux : x ∉ u) : forbAbaBaa (u ++ [x]) = forbAbaBaa u := by
  apply Bool.eq_iff_iff.2; rw [forbAbaBaa_eq_true_iff, forbAbaBaa_eq_true_iff]
  refine ⟨?_, fun ⟨s, hs, hpat⟩ ↦ ⟨s, hs.trans (List.sublist_append_left u [x]), hpat⟩⟩
  rintro ⟨s, hs, hpat⟩
  obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ := List.sublist_append_iff.1 hs
  rcases List.sublist_singleton.1 hs₂ with rfl | rfl
  · exact ⟨s₁, by simpa using hs₁, by simpa using hpat⟩
  · exfalso
    rcases hpat with ⟨a, b, _, heq⟩ | ⟨b, a, _, heq⟩
    · have hlen := congrArg List.length heq
      rcases s₁ with _ | ⟨c, _ | ⟨d, _ | _⟩⟩ <;> simp at hlen
      simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq; exact hux (hs₁.subset List.mem_cons_self)
    · have hlen := congrArg List.length heq
      rcases s₁ with _ | ⟨c, _ | ⟨d, _ | _⟩⟩ <;> simp at hlen
      simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact hux (hs₁.subset (List.mem_cons_of_mem _ List.mem_cons_self))

private lemma stackSortStep_append_out {α : Type*} (forbidden : List α → Bool)
    (inp stack out prefixOut : List α) :
    stackSortStep forbidden inp stack (prefixOut ++ out) =
      prefixOut ++ stackSortStep forbidden inp stack out := by
  fun_induction stackSortStep forbidden inp stack out with
  | case1 stack out => simp [stackSortStep_nil]
  | case2 x xs out ih => rw [stackSortStep_cons_nil]; exact ih
  | case3 x xs t ts out h ih => rw [stackSortStep_cons_cons, ite_eq_left h, List.append_assoc, ih]
  | case4 x xs t ts out h ih => rw [stackSortStep_cons_cons, ite_eq_right h, ih]

private lemma sublist_stackSortStep_out_stack {α : Type*} (forbidden : List α → Bool)
    (inp stack out : List α) : out ++ stack <+ stackSortStep forbidden inp stack out := by
  fun_induction stackSortStep forbidden inp stack out with
  | case1 stack out => exact List.Sublist.refl _
  | case2 x xs out ih => rw [List.append_nil]; exact (List.sublist_append_left out [x]).trans ih
  | case3 x xs t ts out _ ih => simpa [List.append_assoc] using ih
  | case4 x xs t ts out _ ih =>
    exact (List.Sublist.append_left (List.sublist_cons_self x (t :: ts)) out).trans ih

private lemma stackSortStep_forbAbaBaa_pop_to_singleton {α : Type*} [DecidableEq α]
    (xs u : List α) (x : α) (out : List α) (hux : x ∉ u) :
    stackSortStep forbAbaBaa (x :: xs) (u ++ [x]) out =
      stackSortStep forbAbaBaa (x :: xs) [x] (out ++ u) := by
  induction u generalizing out with
  | nil => simp
  | cons t ts ih =>
    have hxt : x ≠ t := fun h ↦ hux (h ▸ List.mem_cons_self)
    have hforb : forbAbaBaa (x :: t :: (ts ++ [x])) = true :=
      forbAbaBaa_eq_true_iff.2 ⟨[x, t, x],
        List.cons_sublist_cons.2 (List.cons_sublist_cons.2 (by simp)), Or.inl ⟨x, t, hxt, rfl⟩⟩
    change stackSortStep forbAbaBaa (x :: xs) (t :: (ts ++ [x])) out = _
    rw [stackSortStep_cons_cons, ite_eq_left hforb]
    simpa [List.append_assoc] using ih (out ++ [t]) (fun h ↦ hux (List.mem_cons_of_mem _ h))

private lemma stackSortStep_forbAbaBaa_block_singleton {α : Type*} [DecidableEq α]
    (x : α) (rest : List α) (hrest : rest = [] ∨ ∃ rest', rest = x :: rest')
    (inp u out : List α) (hinp : x ∉ inp) (hu : x ∉ u) :
    stackSortStep forbAbaBaa (inp ++ rest) (u ++ [x]) out =
      stackSortStep forbAbaBaa rest [x] (out ++ stackSortStep forbAbaBaa inp u []) := by
  have haux : ∀ n : ℕ, ∀ inp u out : List α, 2 * inp.length + u.length = n →
      x ∉ inp → x ∉ u → stackSortStep forbAbaBaa (inp ++ rest) (u ++ [x]) out =
        stackSortStep forbAbaBaa rest [x] (out ++ stackSortStep forbAbaBaa inp u []) := by
    intro n; refine Nat.strong_induction_on n fun n ih inp u out hn hinp hu ↦ ?_
    cases inp with
    | nil =>
      rw [stackSortStep_nil, List.nil_append, List.nil_append]
      rcases hrest with rfl | ⟨rest', rfl⟩
      · rw [stackSortStep_nil, stackSortStep_nil, List.append_assoc]
      · exact stackSortStep_forbAbaBaa_pop_to_singleton rest' u x out hu
    | cons y ys =>
      have hyx : y ≠ x := fun h ↦ hinp (h ▸ List.mem_cons_self)
      have hysx : x ∉ ys := fun h ↦ hinp (List.mem_cons_of_mem _ h)
      cases u with
      | nil =>
        have hforb : forbAbaBaa [y, x] = false := forbAbaBaa_of_length_le_two (by simp)
        rw [List.cons_append, List.nil_append, stackSortStep_cons_cons,
          ite_eq_right (by simp [hforb]), stackSortStep_cons_nil]
        exact ih _ (by simp at hn ⊢; omega) ys [y] out rfl hysx (by simp [hyx.symm])
      | cons t ts =>
        have htsx : x ∉ ts := fun h ↦ hu (List.mem_cons_of_mem _ h)
        have hnot : x ∉ y :: t :: ts := by
          simp only [List.mem_cons, not_or]
          exact ⟨hyx.symm, fun h ↦ hu (h ▸ List.mem_cons_self), htsx⟩
        have hfeq : forbAbaBaa (y :: t :: (ts ++ [x])) = forbAbaBaa (y :: t :: ts) :=
          forbAbaBaa_append_singleton_of_notMem (u := y :: t :: ts) hnot
        rw [List.cons_append, List.cons_append]
        by_cases h : forbAbaBaa (y :: t :: ts) = true
        · rw [stackSortStep_cons_cons, ite_eq_left (hfeq.trans h), stackSortStep_cons_cons,
            ite_eq_left h]
          have hstep := ih _ (by simp at hn ⊢; omega) (y :: ys) ts (out ++ [t]) rfl hinp htsx
          have hout := stackSortStep_append_out forbAbaBaa (y :: ys) ts [] [t]
          simp only [List.append_nil] at hout; rwa [List.append_assoc, ← hout] at hstep
        · have h' : ¬ forbAbaBaa (y :: t :: (ts ++ [x])) = true := by rwa [hfeq]
          rw [stackSortStep_cons_cons, ite_eq_right h', stackSortStep_cons_cons, ite_eq_right h]
          exact ih _ (by simp at hn ⊢; omega) ys (y :: t :: ts) out rfl hysx hnot
  exact haux _ inp u out rfl hinp hu

private lemma stackSortStep_forbAbaBaa_replicate_prefix {α : Type*} [DecidableEq α]
    (x : α) (l m : ℕ) (xs out : List α) :
    stackSortStep forbAbaBaa (List.replicate l x ++ xs) (List.replicate m x) out =
      stackSortStep forbAbaBaa xs (List.replicate (l + m) x) out := by
  induction l generalizing m with
  | zero => simp
  | succ l ih =>
    cases m with
    | zero =>
      simp only [List.replicate_zero, List.replicate_succ, List.cons_append, Nat.add_zero]
      rw [stackSortStep_cons_nil]; simpa [Nat.add_comm 1 l, List.replicate_succ] using ih 1
    | succ m =>
      have hforb : forbAbaBaa (x :: x :: List.replicate m x) = false := by
        simpa [List.replicate_succ] using forbAbaBaa_replicate (m + 2) x
      simp only [List.replicate_succ, List.cons_append]
      rw [stackSortStep_cons_cons, ite_eq_right (by simp [hforb])]
      have h := ih (m + 2); rw [List.replicate_succ, List.replicate_succ] at h
      simpa [show l + (m + 2) = l + 1 + (m + 1) by omega] using h

private lemma stackSortStep_forbAbaBaa_pop_replicate {α : Type*} [DecidableEq α]
    (x y : α) (hyx : y ≠ x) (ys : List α) (k : ℕ) (out : List α) :
    stackSortStep forbAbaBaa (y :: ys) (List.replicate (k + 2) x) out =
      stackSortStep forbAbaBaa ys [y, x] (out ++ List.replicate (k + 1) x) := by
  induction k generalizing out with
  | zero =>
    have hforb1 : forbAbaBaa [y, x, x] = true :=
      forbAbaBaa_eq_true_iff.2 ⟨[y, x, x], List.Sublist.refl _, Or.inr ⟨y, x, hyx, rfl⟩⟩
    have hforb2 : forbAbaBaa [y, x] = false := forbAbaBaa_of_length_le_two (by simp)
    change stackSortStep forbAbaBaa (y :: ys) [x, x] out =
      stackSortStep forbAbaBaa ys [y, x] (out ++ [x])
    rw [stackSortStep_cons_cons, ite_eq_left hforb1, stackSortStep_cons_cons,
      ite_eq_right (by simp [hforb2])]
  | succ k ih =>
    have hforb : forbAbaBaa (y :: x :: x :: List.replicate (k + 1) x) = true :=
      forbAbaBaa_eq_true_iff.2 ⟨[y, x, x], List.cons_sublist_cons.2
        (List.cons_sublist_cons.2 (List.cons_sublist_cons.2 (List.nil_sublist _))),
        Or.inr ⟨y, x, hyx, rfl⟩⟩
    change stackSortStep forbAbaBaa (y :: ys) (x :: x :: List.replicate (k + 1) x) out = _
    rw [stackSortStep_cons_cons, ite_eq_left hforb]
    simpa [List.replicate_succ, List.append_assoc, List.replicate_succ'] using ih (out ++ [x])

/-- Exact evaluation of `phiAbaBaa` on `x :: s ++ List.replicate l x` when `x ∉ s`: the single
leading `x` sits transparently at the bottom of the stack while `s` is processed, then collects the
trailing `l` copies of `x`. -/
theorem phiAbaBaa_cons_append_replicate {α : Type*} [DecidableEq α]
    (x : α) (s : List α) (hsx : x ∉ s) (l : ℕ) :
    phiAbaBaa (x :: s ++ List.replicate l x) = phiAbaBaa s ++ List.replicate (l + 1) x := by
  rw [phiAbaBaa_eq_step, phiAbaBaa_eq_step, List.cons_append, stackSortStep_cons_nil]
  have hblk := stackSortStep_forbAbaBaa_block_singleton x (List.replicate l x)
    (by cases l with | zero => exact Or.inl rfl | succ l' => exact Or.inr ⟨_, rfl⟩)
    s [] [] hsx (by simp)
  simp only [List.nil_append] at hblk; rw [hblk]
  simpa [stackSortStep_nil] using stackSortStep_forbAbaBaa_replicate_prefix x l 1 []
    (stackSortStep forbAbaBaa s [] [])

private lemma isSortedSockSeq_append_of_disjoint {α : Type*}
    {u v : List α} (hu : IsSortedSockSeq u) (hv : IsSortedSockSeq v)
    (hdisj : ∀ a ∈ u, a ∉ v) : IsSortedSockSeq (u ++ v) := by
  rw [isSortedSockSeq_def]; intro i j k hi hj hk hik
  by_cases hku : k < u.length
  · have hiu : i < u.length := lt_trans (lt_trans hi hj) hku
    rw [List.getElem_append_left hiu, List.getElem_append_left (lt_trans hj hku)]
    exact @hu i j k hi hj hku (by
      rwa [List.getElem_append_left hiu, List.getElem_append_left hku] at hik)
  · have hku' : u.length ≤ k := not_lt.1 hku
    have hiu' : u.length ≤ i := by
      by_contra hiu_lt
      have hiu : i < u.length := lt_of_not_ge hiu_lt
      have hmem_u : (u ++ v)[i]'(lt_trans (lt_trans hi hj) hk) ∈ u := by
        rw [List.getElem_append_left hiu]; exact List.getElem_mem hiu
      have hmem_v : (u ++ v)[k]'hk ∈ v := by
        rw [List.getElem_append_right hku']
        exact List.getElem_mem (by rw [List.length_append] at hk; omega)
      exact hdisj _ hmem_u (hik ▸ hmem_v)
    rw [List.getElem_append_right hiu', List.getElem_append_right (le_trans hiu' hi.le)]
    exact @hv (i - u.length) (j - u.length) (k - u.length) (by omega) (by omega)
      (by rw [List.length_append] at hk; omega)
      (by rwa [List.getElem_append_right hiu', List.getElem_append_right hku'] at hik)

private lemma list_split_around_elem {α : Type*} (x : α) (xs : List α) :
    (∃ (s : List α) (l : ℕ), x ∉ s ∧ xs = s ++ List.replicate l x) ∨
      (∃ (s : List α) (k : ℕ) (z : α) (zs : List α),
        x ∉ s ∧ z ≠ x ∧ xs = s ++ List.replicate (k + 1) x ++ z :: zs) := by
  classical
  induction xs with
  | nil => exact Or.inl ⟨[], 0, by simp, rfl⟩
  | cons a rest ih =>
    rcases ih with ⟨s, l, hsx, rfl⟩ | ⟨s, k, z, zs, hsx, hzx, rfl⟩
    · by_cases hax : a = x
      · subst hax
        cases s with
        | nil => exact Or.inl ⟨[], l + 1, by simp, by simp [List.replicate_succ]⟩
        | cons w ws =>
          exact Or.inr ⟨[], 0, w, ws ++ List.replicate l a, by simp,
            fun h ↦ hsx (h ▸ List.mem_cons_self), by simp⟩
      · exact Or.inl ⟨a :: s, l, by simp [Ne.symm hax, hsx], rfl⟩
    · by_cases hax : a = x
      · subst hax
        cases s with
        | nil => exact Or.inr ⟨[], k + 1, z, zs, by simp, hzx, by simp [List.replicate_succ]⟩
        | cons w ws =>
          exact Or.inr ⟨[], 0, w, ws ++ List.replicate (k + 1) a ++ z :: zs, by simp,
            fun h ↦ hsx (h ▸ List.mem_cons_self), by simp [List.append_assoc]⟩
      · exact Or.inr ⟨a :: s, k, z, zs, by simp [Ne.symm hax, hsx], hzx, by simp⟩

/-- Structural characterization of $1$-stack-sortable sequences under `phiAbaBaa`: a nonempty
sequence `p` has sorted image `phiAbaBaa p` if and only if `p = x :: s ++ List.replicate l x` with
`x ∉ s` and `phiAbaBaa s` sorted. -/
theorem isSortedSockSeq_phiAbaBaa_iff {α : Type*} [DecidableEq α] {p : List α} (hp : p ≠ []) :
    IsSortedSockSeq (phiAbaBaa p) ↔
      ∃ (x : α) (s : List α) (l : ℕ),
        x ∉ s ∧ IsSortedSockSeq (phiAbaBaa s) ∧ p = x :: s ++ List.replicate l x := by
  constructor
  · intro hsort
    cases p with
    | nil => exact absurd rfl hp
    | cons x xs =>
      rcases list_split_around_elem x xs with ⟨s, l, hsx, rfl⟩ | ⟨s, k, z, zs, hsx, hzx, rfl⟩
      · have heval := phiAbaBaa_cons_append_replicate x s hsx l
        rw [List.cons_append] at heval; rw [heval] at hsort
        exact ⟨x, s, l, hsx, hsort.sublist (List.sublist_append_left _ _), by simp⟩
      · exfalso
        have hrun : phiAbaBaa (x :: (s ++ List.replicate (k + 1) x ++ z :: zs)) =
            stackSortStep forbAbaBaa zs [z, x] (phiAbaBaa s ++ List.replicate (k + 1) x) := by
          rw [phiAbaBaa_eq_step, phiAbaBaa_eq_step, stackSortStep_cons_nil, List.append_assoc]
          have hblk := stackSortStep_forbAbaBaa_block_singleton x
            (List.replicate (k + 1) x ++ z :: zs)
            (Or.inr ⟨List.replicate k x ++ z :: zs, by simp [List.replicate_succ]⟩)
            s [] [] hsx (by simp)
          simp only [List.nil_append] at hblk; rw [hblk]
          change stackSortStep forbAbaBaa (List.replicate (k + 1) x ++ z :: zs)
            (List.replicate 1 x) (stackSortStep forbAbaBaa s [] []) = _
          rw [stackSortStep_forbAbaBaa_replicate_prefix x (k + 1) 1 (z :: zs)]
          exact stackSortStep_forbAbaBaa_pop_replicate x z hzx zs k _
        have hsub₁ := sublist_stackSortStep_out_stack forbAbaBaa zs [z, x]
          (phiAbaBaa s ++ List.replicate (k + 1) x)
        rw [← hrun] at hsub₁
        have hsub_x : [x] <+ phiAbaBaa s ++ List.replicate (k + 1) x :=
          (List.cons_sublist_cons.2 (List.nil_sublist (List.replicate k x))).trans
            (by simp [List.replicate_succ])
        have haba : ContainsSockPattern
            (phiAbaBaa (x :: (s ++ List.replicate (k + 1) x ++ z :: zs))) patAba :=
          containsSockPattern_def.2 ⟨[x, z, x],
            (List.Sublist.append hsub_x (List.Sublist.refl [z, x])).trans hsub₁,
            orderIsoSock_patAba_iff.2 ⟨x, z, hzx.symm, rfl⟩⟩
        exact isSortedSockSeq_iff_not_containsSockPattern_patAba.1 hsort haba
  · rintro ⟨x, s, l, hsx, hs_sort, rfl⟩
    rw [phiAbaBaa_cons_append_replicate x s hsx l]
    refine isSortedSockSeq_append_of_disjoint hs_sort (isSortedSockSeq_replicate (l + 1) x) ?_
    intro a ha hx_rep
    exact hsx (List.eq_of_mem_replicate hx_rep ▸ (phiAbaBaa_perm s).mem_iff.1 ha)

/-- Finite set of standardized sock sequences (set partitions) of length `n` that are
$1$-stack-sortable under `stdMap phiAbaBaa`. -/
def sortableAbaBaaSeqs (n : ℕ) : Finset (List ℕ) :=
  (standardizedSeqs n).filter fun p ↦ IsKStackSortable (stdMap phiAbaBaa) 1 p

/-- Finite set of standardized sock sequences of length `n` with `r` distinct socks that are
$1$-stack-sortable under `stdMap phiAbaBaa`. -/
def sortableAbaBaaBySocks (n r : ℕ) : Finset (List ℕ) :=
  (sortableAbaBaaSeqs n).filter fun p ↦ p.toFinset.card = r

theorem sortableAbaBaaSeqs_def (n : ℕ) : sortableAbaBaaSeqs n =
    (standardizedSeqs n).filter fun p ↦ IsKStackSortable (stdMap phiAbaBaa) 1 p := rfl

theorem sortableAbaBaaBySocks_def (n r : ℕ) :
    sortableAbaBaaBySocks n r = (sortableAbaBaaSeqs n).filter fun p ↦ p.toFinset.card = r := rfl

@[simp, grind =] theorem mem_sortableAbaBaaSeqs {n : ℕ} {p : List ℕ} :
    p ∈ sortableAbaBaaSeqs n ↔ p ∈ standardizedSeqs n ∧ IsSortedSockSeq (phiAbaBaa p) := by
  rw [sortableAbaBaaSeqs_def, Finset.mem_filter, isKStackSortable_def, Function.iterate_one,
    stdMap_def, isSortedSockSeq_standardize]

@[simp, grind =] theorem mem_sortableAbaBaaBySocks {n r : ℕ} {p : List ℕ} :
    p ∈ sortableAbaBaaBySocks n r ↔ p ∈ sortableAbaBaaSeqs n ∧ p.toFinset.card = r := by
  simp [sortableAbaBaaBySocks]

/-- Bottom-to-top equivalence: `sortableAbaBaaSeqs n` coincides with the $1$-stack-sortable
set partitions under `stdMap (phiMultiPatternBTT [patAba, patAab])`. -/
theorem sortableAbaBaaSeqs_eq_filter_btt (n : ℕ) :
    sortableAbaBaaSeqs n = (standardizedSeqs n).filter
      fun p ↦ IsKStackSortable (stdMap (phiMultiPatternBTT [patAba, patAab])) 1 p := by
  rw [show (phiMultiPatternBTT [patAba, patAab] : List ℕ → List ℕ) = phiAbaBaa from
    funext fun p ↦ phiMultiPatternBTT_aba_aab p, sortableAbaBaaSeqs_def]

/-- Canonical standardized lifting operation prepending `0`, shifting `s` by `+ 1`, and appending
`l` trailing copies of `0`. -/
def liftZeroSeq (l : ℕ) (s : List ℕ) : List ℕ := 0 :: s.map (· + 1) ++ List.replicate l 0

theorem liftZeroSeq_def (l : ℕ) (s : List ℕ) :
    liftZeroSeq l s = 0 :: s.map (· + 1) ++ List.replicate l 0 := rfl

@[simp, grind =] theorem length_liftZeroSeq (l : ℕ) (s : List ℕ) :
    (liftZeroSeq l s).length = s.length + 1 + l := by simp [liftZeroSeq]; omega

@[simp, grind =] theorem card_toFinset_liftZeroSeq (l : ℕ) (s : List ℕ) :
    (liftZeroSeq l s).toFinset.card = s.toFinset.card + 1 := by
  have hto : (liftZeroSeq l s).toFinset = insert 0 (s.toFinset.image (· + 1)) := by
    ext x; simp only [liftZeroSeq, List.cons_append, List.mem_toFinset, List.mem_cons,
      List.mem_append, List.mem_map, List.mem_replicate, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨a, ha, rfl⟩ | ⟨_, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨a, ha, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
  rw [hto, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ Nat.succ_injective]

private lemma getElem_liftZeroSeq_succ {l : ℕ} {s : List ℕ} {i : ℕ} (hi : i < s.length)
    (hi1 : i + 1 < (liftZeroSeq l s).length) : (liftZeroSeq l s)[i + 1]'hi1 = s[i]'hi + 1 := by
  simp only [liftZeroSeq, List.cons_append, List.getElem_cons_succ]
  rw [List.getElem_append_left (by simpa using hi), List.getElem_map]

private lemma isStandardized_liftZeroSeq_iff {l : ℕ} {s : List ℕ} :
    IsStandardized (liftZeroSeq l s) ↔ IsStandardized s := by
  rw [isStandardized_iff_rgf, isStandardized_iff_rgf]
  have hlen : (liftZeroSeq l s).length = 1 + s.length + l := by simp [liftZeroSeq]; omega
  constructor
  · intro h i hi m hm
    have hi1 : i + 1 < (liftZeroSeq l s).length := by omega
    have hgi1 := getElem_liftZeroSeq_succ hi hi1
    obtain ⟨j, hj, hgj⟩ := h (i + 1) hi1 (m + 1) (by omega)
    rcases j with _ | j'
    · simp [liftZeroSeq] at hgj
    · have hj' : j' < i := Nat.lt_of_succ_lt_succ hj
      have hgj' := getElem_liftZeroSeq_succ (lt_trans hj' hi) (lt_trans hj hi1)
      exact ⟨j', hj', by omega⟩
  · intro hs i hi m hm
    rcases i with _ | i'
    · simp [liftZeroSeq] at hm
    · by_cases hi_s : i' < s.length
      · have hgi := getElem_liftZeroSeq_succ hi_s hi
        rcases m with _ | m'
        · exact ⟨0, Nat.zero_lt_succ i', by simp [liftZeroSeq]⟩
        · obtain ⟨j', hj', hgj'⟩ := hs i' hi_s m' (by omega)
          refine ⟨j' + 1, Nat.succ_lt_succ hj', ?_⟩
          rw [getElem_liftZeroSeq_succ (lt_trans hj' hi_s) (lt_trans (Nat.succ_lt_succ hj') hi),
            hgj']
      · have hgi0 : (liftZeroSeq l s)[i' + 1]'hi = 0 := by
          simp only [liftZeroSeq, List.cons_append, List.getElem_cons_succ]
          rw [List.getElem_append_right (by simpa using not_lt.1 hi_s)]; simp
        omega

private lemma filter_ne_zero_liftZeroSeq (l : ℕ) (s : List ℕ) :
    (liftZeroSeq l s).filter (· ≠ 0) = s.map (· + 1) := by
  have hrep : (List.replicate l (0 : ℕ)).filter (· ≠ 0) = [] := by
    induction l with
    | zero => rfl
    | succ l ih => rw [List.replicate_succ, List.filter_cons_of_neg (by simp), ih]
  have hmap : (s.map (· + 1)).filter (· ≠ 0) = s.map (· + 1) :=
    List.filter_eq_self.2 fun x hx ↦ by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx; simp
  rw [liftZeroSeq, List.cons_append, List.filter_cons_of_neg (by simp), List.filter_append,
    hmap, hrep, List.append_nil]

private lemma liftZeroSeq_injective (l : ℕ) : Function.Injective (liftZeroSeq l) := fun s₁ s₂ h ↦ by
  have hf := congrArg (List.filter (· ≠ 0)) h
  rw [filter_ne_zero_liftZeroSeq, filter_ne_zero_liftZeroSeq] at hf
  exact List.map_injective_iff.2 Nat.succ_injective hf

private lemma liftZeroSeq_mem_iff {n m : ℕ} (hm : m < n) {s : List ℕ} :
    liftZeroSeq (n - 1 - m) s ∈ sortableAbaBaaSeqs n ↔ s ∈ sortableAbaBaaSeqs m := by
  rw [mem_sortableAbaBaaSeqs, mem_sortableAbaBaaSeqs, mem_standardizedSeqs, mem_standardizedSeqs,
    length_liftZeroSeq, isStandardized_liftZeroSeq_iff]
  have hnot0 : 0 ∉ s.map (· + 1) := by simp
  have hphi := phiAbaBaa_cons_append_replicate 0 (s.map (· + 1)) hnot0 (n - 1 - m)
  change phiAbaBaa (liftZeroSeq (n - 1 - m) s) =
    phiAbaBaa (s.map (· + 1)) ++ List.replicate (n - 1 - m + 1) 0 at hphi
  have hsort_iff : IsSortedSockSeq (phiAbaBaa (liftZeroSeq (n - 1 - m) s)) ↔
      IsSortedSockSeq (phiAbaBaa s) := by
    rw [hphi]; constructor
    · intro h
      have h1 : IsSortedSockSeq (phiAbaBaa (s.map (· + 1))) :=
        h.sublist (List.sublist_append_left _ _)
      rwa [phiAbaBaa_map_of_injOn Nat.succ_injective.injOn,
        isSortedSockSeq_map_of_injective Nat.succ_injective] at h1
    · intro hs
      have hs' : IsSortedSockSeq (phiAbaBaa (s.map (· + 1))) := by
        rwa [phiAbaBaa_map_of_injOn Nat.succ_injective.injOn,
          isSortedSockSeq_map_of_injective Nat.succ_injective]
      refine isSortedSockSeq_append_of_disjoint hs' (isSortedSockSeq_replicate _ 0) ?_
      intro a ha h0; exact hnot0 (List.eq_of_mem_replicate h0 ▸ (phiAbaBaa_perm _).mem_iff.1 ha)
  rw [hsort_iff]
  exact ⟨fun ⟨⟨hlen, hstd⟩, hs⟩ ↦ ⟨⟨by omega, hstd⟩, hs⟩,
    fun ⟨⟨rfl, hstd⟩, hs⟩ ↦ ⟨⟨by omega, hstd⟩, hs⟩⟩

/-- Canonical recursive decomposition of `sortableAbaBaaSeqs (n + 1)` into disjoint images of
`sortableAbaBaaSeqs m` for `0 ≤ m ≤ n`. -/
theorem sortableAbaBaaSeqs_succ_eq_biUnion (n : ℕ) :
    sortableAbaBaaSeqs (n + 1) = (Finset.range (n + 1)).biUnion fun m ↦
      (sortableAbaBaaSeqs m).image (liftZeroSeq (n - m)) := by
  ext p; rw [Finset.mem_biUnion]; constructor
  · intro hp
    obtain ⟨hp_std_mem, hp_sort⟩ := mem_sortableAbaBaaSeqs.1 hp
    obtain ⟨hp_len, hp_std⟩ := mem_standardizedSeqs.1 hp_std_mem
    have hp_ne : p ≠ [] := by intro hnil; simp [hnil] at hp_len
    obtain ⟨x, s', l, hs'x, _, hp_eq⟩ := (isSortedSockSeq_phiAbaBaa_iff hp_ne).1 hp_sort
    have hx0 : x = 0 := by
      have hle := hp_std.getElem_le_self (by omega : 0 < p.length)
      have h0 : p[0]'(by omega) = x := by simp [hp_eq]
      omega
    subst hx0
    let s := s'.map (· - 1)
    have hs_map : s.map (· + 1) = s' := by
      rw [List.map_map]; refine (List.map_congr_left fun a ha ↦ ?_).trans (List.map_id s')
      have hne0 : a ≠ 0 := fun h ↦ hs'x (h ▸ ha); simp; omega
    have hlen' := congrArg List.length hp_eq
    simp only [List.cons_append, List.length_cons, List.length_append, List.length_replicate,
      hp_len] at hlen'
    have hsl : s.length = s'.length := List.length_map _
    have hp_lift : p = liftZeroSeq (n - s.length) s := by
      rw [hp_eq, ← hs_map, show l = n - s.length by omega]; rfl
    have hp' : liftZeroSeq ((n + 1) - 1 - s.length) s ∈ sortableAbaBaaSeqs (n + 1) := by
      simpa [← hp_lift] using hp
    exact ⟨s.length, Finset.mem_range.2 (by omega), Finset.mem_image.2
      ⟨s, (liftZeroSeq_mem_iff (n := n + 1) (m := s.length) (by omega)).1 hp', hp_lift.symm⟩⟩
  · rintro ⟨m, hm, hp_img⟩; obtain ⟨s, hs_mem, rfl⟩ := Finset.mem_image.1 hp_img
    exact (liftZeroSeq_mem_iff (n := n + 1) (m := m) (Finset.mem_range.1 hm)).2 hs_mem

private lemma card_biUnion_liftZeroSeq (n : ℕ) (F : ℕ → Finset (List ℕ))
    (hF : ∀ m, ∀ s ∈ F m, s.length = m) :
    ((Finset.range (n + 1)).biUnion fun m ↦ (F m).image (liftZeroSeq (n - m))).card =
      ∑ m ∈ Finset.range (n + 1), (F m).card := by
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun m _ ↦ Finset.card_image_of_injective _ (liftZeroSeq_injective _)
  · intro m₁ _ m₂ _ hne; refine Finset.disjoint_left.2 fun p hp₁ hp₂ ↦ hne ?_
    obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.1 hp₁
    obtain ⟨s₂, hs₂, heq⟩ := Finset.mem_image.1 hp₂
    have hf := congrArg (fun l ↦ (l.filter (· ≠ 0)).length) heq
    rw [filter_ne_zero_liftZeroSeq, filter_ne_zero_liftZeroSeq, List.length_map, List.length_map,
      hF m₁ s₁ hs₁, hF m₂ s₂ hs₂] at hf; exact hf.symm

private lemma card_sortableAbaBaaSeqs_succ_eq_sum (n : ℕ) :
    (sortableAbaBaaSeqs (n + 1)).card =
      ∑ m ∈ Finset.range (n + 1), (sortableAbaBaaSeqs m).card := by
  rw [sortableAbaBaaSeqs_succ_eq_biUnion]
  exact card_biUnion_liftZeroSeq n sortableAbaBaaSeqs fun m s hs ↦
    (mem_standardizedSeqs.1 (mem_sortableAbaBaaSeqs.1 hs).1).1

@[simp, grind =] theorem sortableAbaBaaSeqs_zero : sortableAbaBaaSeqs 0 = {[]} := by
  ext p; simp only [mem_sortableAbaBaaSeqs, standardizedSeqs_zero, Finset.mem_singleton,
    and_iff_left_iff_imp]; rintro rfl; rw [phiAbaBaa_def, phiMultiPattern_nil]
  exact isSortedSockSeq_nil

/-- The empty standardized sequence makes `(sortableAbaBaaSeqs 0).card = 1`. -/
theorem card_sortableAbaBaaSeqs_zero : (sortableAbaBaaSeqs 0).card = 1 := by
  rw [sortableAbaBaaSeqs_zero, Finset.card_singleton]

private lemma card_sortableAbaBaaSeqs_succ (n : ℕ) :
    (sortableAbaBaaSeqs (n + 1)).card = 2 ^ n := by
  induction n with
  | zero => rw [card_sortableAbaBaaSeqs_succ_eq_sum, Finset.sum_range_one,
      card_sortableAbaBaaSeqs_zero, pow_zero]
  | succ n ih => rw [card_sortableAbaBaaSeqs_succ_eq_sum, Finset.sum_range_succ,
      ← card_sortableAbaBaaSeqs_succ_eq_sum, ih, pow_succ]; omega

/-- Exact count of $1$-stack-sortable standardized sock sequences (set partitions) of length
`n ≥ 1` under `stdMap phiAbaBaa`: `(sortableAbaBaaSeqs n).card = 2 ^ (n - 1)`. -/
theorem card_sortableAbaBaaSeqs {n : ℕ} (hn : 1 ≤ n) :
    (sortableAbaBaaSeqs n).card = 2 ^ (n - 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩; simpa using card_sortableAbaBaaSeqs_succ m

/-- Bottom-to-top formulation of `card_sortableAbaBaaSeqs`. -/
theorem card_sortableMultiPatternBTT_aba_aab {n : ℕ} (hn : 1 ≤ n) :
    ((standardizedSeqs n).filter
        (fun p ↦ IsKStackSortable (stdMap (phiMultiPatternBTT [patAba, patAab])) 1 p)).card =
      2 ^ (n - 1) := by rw [← sortableAbaBaaSeqs_eq_filter_btt]; exact card_sortableAbaBaaSeqs hn

/-- Explicit listing of the two $1$-stack-sortable standardized sequences of length `2` under
`stdMap phiAbaBaa`: `[0, 0]` (`aa`) and `[0, 1]` (`ab`). -/
theorem sortableAbaBaaSeqs_two : sortableAbaBaaSeqs 2 = {[0, 0], [0, 1]} := by
  have h1 : sortableAbaBaaSeqs 1 = {[0]} := by
    rw [sortableAbaBaaSeqs_succ_eq_biUnion 0, Finset.range_one, Finset.singleton_biUnion,
      sortableAbaBaaSeqs_zero]; ext p; simp [liftZeroSeq]
  rw [sortableAbaBaaSeqs_succ_eq_biUnion 1, Finset.range_add_one, Finset.range_one,
    Finset.biUnion_insert, Finset.singleton_biUnion, h1, sortableAbaBaaSeqs_zero]
  ext p; simp [liftZeroSeq, or_comm]

/-- There are `2` $1$-stack-sortable standardized sequences of length `2` under
`stdMap phiAbaBaa`. -/
theorem card_sortableAbaBaaSeqs_two : (sortableAbaBaaSeqs 2).card = 2 :=
  card_sortableAbaBaaSeqs (by decide)

private lemma sortableAbaBaaBySocks_zero_left (r : ℕ) :
    (sortableAbaBaaBySocks 0 r).card = if r = 0 then 1 else 0 := by
  rcases r with _ | r'
  · have h : sortableAbaBaaBySocks 0 0 = {[]} := by ext p; simp [mem_sortableAbaBaaBySocks]
    rw [h]; simp
  · have h : sortableAbaBaaBySocks 0 (r' + 1) = ∅ := by
      ext p; simp only [mem_sortableAbaBaaBySocks, sortableAbaBaaSeqs_zero, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]; rintro rfl; simp
    rw [h]; simp

private lemma sortableAbaBaaBySocks_succ_zero (n : ℕ) :
    sortableAbaBaaBySocks (n + 1) 0 = ∅ := by
  ext p; simp only [mem_sortableAbaBaaBySocks, Finset.notMem_empty, iff_false, not_and]
  intro hp hcard
  have hlen := (mem_standardizedSeqs.1 (mem_sortableAbaBaaSeqs.1 hp).1).1
  have hnil : p = [] := (List.toFinset_eq_empty_iff p).1 (Finset.card_eq_zero.1 hcard)
  simp [hnil] at hlen

private lemma card_sortableAbaBaaBySocks_succ_succ_eq_sum (n r : ℕ) :
    (sortableAbaBaaBySocks (n + 1) (r + 1)).card =
      ∑ m ∈ Finset.range (n + 1), (sortableAbaBaaBySocks m r).card := by
  have hbi : sortableAbaBaaBySocks (n + 1) (r + 1) = (Finset.range (n + 1)).biUnion fun m ↦
      (sortableAbaBaaBySocks m r).image (liftZeroSeq (n - m)) := by
    ext p; rw [mem_sortableAbaBaaBySocks, sortableAbaBaaSeqs_succ_eq_biUnion, Finset.mem_biUnion,
      Finset.mem_biUnion]; constructor
    · rintro ⟨⟨m, hm, hp_img⟩, hcard⟩; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hp_img
      rw [card_toFinset_liftZeroSeq] at hcard
      exact ⟨m, hm, Finset.mem_image.2 ⟨s, mem_sortableAbaBaaBySocks.2 ⟨hs, by omega⟩, rfl⟩⟩
    · rintro ⟨m, hm, hp_img⟩; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hp_img
      obtain ⟨hs_seq, hs_card⟩ := mem_sortableAbaBaaBySocks.1 hs
      exact ⟨⟨m, hm, Finset.mem_image.2 ⟨s, hs_seq, rfl⟩⟩, by
        rw [card_toFinset_liftZeroSeq, hs_card]⟩
  rw [hbi]; exact card_biUnion_liftZeroSeq n (fun m ↦ sortableAbaBaaBySocks m r) fun m s hs ↦
    (mem_standardizedSeqs.1 (mem_sortableAbaBaaSeqs.1 (mem_sortableAbaBaaBySocks.1 hs).1).1).1

private lemma card_sortableAbaBaaBySocks_succ_succ (n r : ℕ) :
    (sortableAbaBaaBySocks (n + 1) (r + 1)).card = Nat.choose n r := by
  induction n generalizing r with
  | zero =>
    rw [card_sortableAbaBaaBySocks_succ_succ_eq_sum, Finset.sum_range_one,
      sortableAbaBaaBySocks_zero_left]; rcases r with _ | r' <;> simp
  | succ n ih =>
    rw [card_sortableAbaBaaBySocks_succ_succ_eq_sum, Finset.sum_range_succ,
      ← card_sortableAbaBaaBySocks_succ_succ_eq_sum, ih r]
    rcases r with _ | r'
    · rw [sortableAbaBaaBySocks_succ_zero, Finset.card_empty, add_zero,
        Nat.choose_zero_right, Nat.choose_zero_right]
    · rw [ih r', add_comm, ← Nat.choose_succ_succ]

/-- Exact refinement by distinct sock count: for `1 ≤ n` and `1 ≤ r`, the number of
$1$-stack-sortable standardized sock sequences of length `n` with `r` distinct socks under
`stdMap phiAbaBaa` equals `Nat.choose (n - 1) (r - 1)`. -/
theorem card_sortableAbaBaaBySocks {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (sortableAbaBaaBySocks n r).card = Nat.choose (n - 1) (r - 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨n', rfl⟩
  rcases Nat.exists_eq_add_of_le' hr with ⟨r', rfl⟩
  simpa using card_sortableAbaBaaBySocks_succ_succ n' r'

/-- Bottom-to-top formulation of `card_sortableAbaBaaBySocks`. -/
theorem card_sortableMultiPatternBTTBySocks_aba_aab {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (((standardizedSeqs n).filter
        (fun p ↦ IsKStackSortable (stdMap (phiMultiPatternBTT [patAba, patAab])) 1 p)).filter
        (fun p ↦ p.toFinset.card = r)).card = Nat.choose (n - 1) (r - 1) := by
  rw [← sortableAbaBaaSeqs_eq_filter_btt, ← sortableAbaBaaBySocks_def]
  exact card_sortableAbaBaaBySocks hn hr

/-- Under top-to-bottom pattern reading (`phiAbaAab`), all `5` standardized sequences of length `3`
are $1$-stack-sortable (`5 ≠ 2 ^ (3 - 1)`). -/
theorem card_sortableAbaAabSeqs_three :
    ((standardizedSeqs 3).filter (fun p ↦ IsKStackSortable (stdMap phiAbaAab) 1 p)).card = 5 := by
  rw [show stdMap (phiAbaAab : List ℕ → List ℕ) =
    stdRunFuel (fun s ↦ [patAba, patAab].any fun σ ↦ containsSockPatternBool s σ) from by
    rw [show (phiAbaAab : List ℕ → List ℕ) = _ from
      funext fun p ↦ by rw [phiAbaAab_def, phiMultiPattern_def], stdMap_stackSortRun_eq]]; decide

/-- Under literal top-to-bottom `phiAbaAab`, the number of $1$-stack-sortable standardized
sequences of length `3` is `5`, disproving `2 ^ (3 - 1) = 4` under top-to-bottom orientation. -/
theorem card_sortableAbaAabSeqs_three_ne :
    ((standardizedSeqs 3).filter (fun p ↦ IsKStackSortable (stdMap phiAbaAab) 1 p)).card ≠
      2 ^ (3 - 1) := by rw [card_sortableAbaAabSeqs_three]; decide

/-- Counterexample to `Nat.choose n (r - 1)` at `n = 2, r = 2`. -/
theorem card_sortableAbaBaaBySocks_two_two_ne_choose :
    (sortableAbaBaaBySocks 2 2).card ≠ Nat.choose 2 (2 - 1) := by
  rw [card_sortableAbaBaaBySocks (by decide) (by decide)]; decide

/-! ### 4. Open Conjectures on Maximum Preimages and Image Bounds -/

private lemma stdMap_phiConsAba_eq_fuel : stdMap (phiConsAba : List ℕ → List ℕ) =
    stdRunFuel (fun s ↦ containsConsSockPatternBool s patAba) := by
  rw [show (phiConsAba : List ℕ → List ℕ) = _ from
    funext fun p ↦ by rw [phiConsAba_def, phiConsPattern_def], stdMap_stackSortRun_eq]

private lemma stdMap_phiAba_eq_fuel : stdMap (phiAba : List ℕ → List ℕ) =
    stdRunFuel (fun s ↦ containsSockPatternBool s patAba) := by
  rw [show (phiAba : List ℕ → List ℕ) = _ from
    funext fun p ↦ by rw [phiAba_def, phiPattern_def], stdMap_stackSortRun_eq]

/-- Open conjecture that $\frac{2X}{1 - 2X + \sqrt{1 - 4X^3}}$ in `PowerSeries ℚ` encodes
`maxPreimages (stdMap phiConsAba) n` as `[X^{n+1}] F` for all `n ≥ 1`. -/
def MaxPreimagesConsAbaGFConjecture : Prop :=
  ∃ S F : PowerSeries ℚ, PowerSeries.constantCoeff S = 1 ∧
    S ^ 2 = 1 - 4 * PowerSeries.X ^ 3 ∧ (1 - 2 * PowerSeries.X + S) * F = 2 * PowerSeries.X ∧
    ∀ n ≥ 1, PowerSeries.coeff (n + 1) F = (maxPreimages (stdMap phiConsAba) n : ℚ)

theorem maxPreimagesConsAbaGFConjecture_def : MaxPreimagesConsAbaGFConjecture ↔
    ∃ S F : PowerSeries ℚ, PowerSeries.constantCoeff S = 1 ∧
      S ^ 2 = 1 - 4 * PowerSeries.X ^ 3 ∧ (1 - 2 * PowerSeries.X + S) * F = 2 * PowerSeries.X ∧
      ∀ n ≥ 1, PowerSeries.coeff (n + 1) F = (maxPreimages (stdMap phiConsAba) n : ℚ) := Iff.rfl

/-- Unconditional existence of `S, F : PowerSeries ℚ` satisfying the algebraic equations of
$\frac{2X}{1 - 2X + \sqrt{1 - 4X^3}}$, constructed via the Catalan series. -/
theorem exists_powerSeries_consAbaGF :
    ∃ S F : PowerSeries ℚ, PowerSeries.constantCoeff S = 1 ∧
      S ^ 2 = 1 - 4 * PowerSeries.X ^ 3 ∧ (1 - 2 * PowerSeries.X + S) * F = 2 * PowerSeries.X := by
  let cQ : PowerSeries ℚ := PowerSeries.map (Nat.castRingHom ℚ) PowerSeries.catalanSeries
  have hcQ_eq : cQ ^ 2 * PowerSeries.X + 1 = cQ := by
    simpa [cQ] using congrArg (PowerSeries.map (Nat.castRingHom ℚ))
      PowerSeries.catalanSeries_sq_mul_X_add_one
  let S₀ : PowerSeries ℚ := 1 - 2 * PowerSeries.X * cQ
  have hS₀_sq : S₀ ^ 2 = 1 - 4 * PowerSeries.X := by
    calc
      S₀ ^ 2 = 1 - 4 * PowerSeries.X * (cQ - cQ ^ 2 * PowerSeries.X) := by dsimp only [S₀]; ring
      _ = 1 - 4 * PowerSeries.X * 1 := by rw [(eq_sub_of_add_eq' hcQ_eq).symm]
      _ = 1 - 4 * PowerSeries.X := by ring
  let S : PowerSeries ℚ := PowerSeries.expand 3 (by decide) S₀
  have hS_const : PowerSeries.constantCoeff S = 1 := by simp [S, S₀]
  have hS_sq : S ^ 2 = 1 - 4 * PowerSeries.X ^ 3 := by
    calc
      S ^ 2 = PowerSeries.expand 3 (by decide) (S₀ ^ 2) := (map_pow _ _ 2).symm
      _ = PowerSeries.expand 3 (by decide) (1 - 4 * PowerSeries.X) := by rw [hS₀_sq]
      _ = 1 - 4 * PowerSeries.X ^ 3 := by
        simp [map_sub, map_one, map_mul, map_ofNat, PowerSeries.expand_X]
  let D : PowerSeries ℚ := 1 - 2 * PowerSeries.X + S
  have hD_const : PowerSeries.constantCoeff D ≠ 0 := by simp [D, hS_const]
  refine ⟨S, 2 * PowerSeries.X * D⁻¹, hS_const, hS_sq, ?_⟩
  calc
    D * (2 * PowerSeries.X * D⁻¹) = 2 * PowerSeries.X * (D * D⁻¹) := by ring
    _ = 2 * PowerSeries.X * 1 := by rw [PowerSeries.mul_inv_cancel D hD_const]
    _ = 2 * PowerSeries.X := mul_one _

private lemma antidiagonal_sum_small {R : Type*} [AddCommMonoid R] (f : ℕ × ℕ → R) :
    (∑ p ∈ Finset.antidiagonal 0, f p = f (0, 0)) ∧
      (∑ p ∈ Finset.antidiagonal 1, f p = f (0, 1) + f (1, 0)) ∧
      (∑ p ∈ Finset.antidiagonal 2, f p = f (0, 2) + f (1, 1) + f (2, 0)) ∧
      (∑ p ∈ Finset.antidiagonal 3, f p = f (0, 3) + f (1, 2) + f (2, 1) + f (3, 0)) ∧
      (∑ p ∈ Finset.antidiagonal 4, f p =
        f (0, 4) + f (1, 3) + f (2, 2) + f (3, 1) + f (4, 0)) := by
  have a0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
  have a1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have a2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have a3 : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  have a4 : Finset.antidiagonal 4 = {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} := by decide
  exact ⟨by rw [a0]; simp, by rw [a1]; simp, by rw [a2]; simp [add_assoc],
    by rw [a3]; simp [add_assoc], by rw [a4]; simp [add_assoc]⟩

/-- Unconditional verification of the initial coefficients (`n = 1, 2, 3`) of any `S, F`
satisfying the generating function equations of `MaxPreimagesConsAbaGFConjecture`. -/
theorem coeff_consAbaGF_small {S F : PowerSeries ℚ}
    (hS0 : PowerSeries.constantCoeff S = 1) (hS2 : S ^ 2 = 1 - 4 * PowerSeries.X ^ 3)
    (hF : (1 - 2 * PowerSeries.X + S) * F = 2 * PowerSeries.X) :
    PowerSeries.coeff 2 F = (maxPreimages (stdMap phiConsAba) 1 : ℚ) ∧
      PowerSeries.coeff 3 F = (maxPreimages (stdMap phiConsAba) 2 : ℚ) ∧
      PowerSeries.coeff 4 F = (maxPreimages (stdMap phiConsAba) 3 : ℚ) := by
  have hs0 : PowerSeries.coeff 0 S = 1 := by rwa [PowerSeries.coeff_zero_eq_constantCoeff]
  have hsq (k : ℕ) : PowerSeries.coeff k (S * S) =
      PowerSeries.coeff k (1 - 4 * PowerSeries.X ^ 3) := by rw [← sq, hS2]
  have hs1 : PowerSeries.coeff 1 S = 0 := by
    have h := hsq 1; rw [PowerSeries.coeff_mul, (antidiagonal_sum_small _).2.1] at h
    simp [hs0, PowerSeries.coeff_one, PowerSeries.coeff_X_pow] at h; linarith
  have hs2 : PowerSeries.coeff 2 S = 0 := by
    have h := hsq 2; rw [PowerSeries.coeff_mul, (antidiagonal_sum_small _).2.2.1] at h
    simp [hs0, hs1, PowerSeries.coeff_one, PowerSeries.coeff_X_pow] at h; linarith
  have hs3 : PowerSeries.coeff 3 S = -2 := by
    have h := hsq 3; rw [PowerSeries.coeff_mul, (antidiagonal_sum_small _).2.2.2.1] at h
    simp [hs0, hs1, hs2, PowerSeries.coeff_one, PowerSeries.coeff_X_pow] at h; linarith
  have hs4 : PowerSeries.coeff 4 S = 0 := by
    have h := hsq 4; rw [PowerSeries.coeff_mul, (antidiagonal_sum_small _).2.2.2.2] at h
    simp [hs0, hs1, hs2, hs3, PowerSeries.coeff_one, PowerSeries.coeff_X_pow] at h; linarith
  let D : PowerSeries ℚ := 1 - 2 * PowerSeries.X + S
  have hDF (k : ℕ) : PowerSeries.coeff k (D * F) = PowerSeries.coeff k (2 * PowerSeries.X) := by
    dsimp only [D]; rw [hF]
  have hf0 : PowerSeries.coeff 0 F = 0 := by
    have h := hDF 0; rw [PowerSeries.coeff_mul, (antidiagonal_sum_small _).1] at h
    simp [D, hS0, PowerSeries.coeff_X] at h; rwa [PowerSeries.coeff_zero_eq_constantCoeff]
  have hf1 : PowerSeries.coeff 1 F = 1 := by
    have h := hDF 1; rw [PowerSeries.coeff_mul, (antidiagonal_sum_small _).2.1] at h
    simp [D, hS0, hs1, hf0, PowerSeries.coeff_one, PowerSeries.coeff_X] at h; linarith
  have hf2 : PowerSeries.coeff 2 F = 1 := by
    have h := hDF 2; rw [PowerSeries.coeff_mul, (antidiagonal_sum_small _).2.2.1] at h
    simp [D, hS0, hs1, hs2, hf0, hf1, PowerSeries.coeff_one, PowerSeries.coeff_X] at h; linarith
  have hf3 : PowerSeries.coeff 3 F = 1 := by
    have h := hDF 3; rw [PowerSeries.coeff_mul, (antidiagonal_sum_small _).2.2.2.1] at h
    simp [D, hS0, hs1, hs2, hs3, hf0, hf1, hf2, PowerSeries.coeff_one, PowerSeries.coeff_X] at h
    linarith
  have hf4 : PowerSeries.coeff 4 F = 2 := by
    have h := hDF 4; rw [PowerSeries.coeff_mul, (antidiagonal_sum_small _).2.2.2.2] at h
    simp [D, hS0, hs1, hs2, hs3, hs4, hf0, hf1, hf2, hf3, PowerSeries.coeff_one,
      PowerSeries.coeff_X] at h; linarith
  rw [stdMap_phiConsAba_eq_fuel]
  have hm1 : maxPreimages (stdRunFuel (fun s ↦ containsConsSockPatternBool s patAba)) 1 = 1 := by
    decide
  have hm2 : maxPreimages (stdRunFuel (fun s ↦ containsConsSockPatternBool s patAba)) 2 = 1 := by
    decide
  have hm3 : maxPreimages (stdRunFuel (fun s ↦ containsConsSockPatternBool s patAba)) 3 = 2 := by
    decide
  simp [hf2, hf3, hf4, hm1, hm2, hm3]

/-- Disproof of the unshifted coefficient identity `[X^3] F = maxPreimages (stdMap phiConsAba) 3`:
for any `S, F : PowerSeries ℚ` representing $\frac{2X}{1 - 2X + \sqrt{1 - 4X^3}}$, `[X^3] F = 1`
whereas `maxPreimages (stdMap phiConsAba) 3 = 2` (`= [X^4] F`). -/
theorem coeff_three_consAbaGF_ne_maxPreimages {S F : PowerSeries ℚ}
    (hS0 : PowerSeries.constantCoeff S = 1) (hS2 : S ^ 2 = 1 - 4 * PowerSeries.X ^ 3)
    (hF : (1 - 2 * PowerSeries.X + S) * F = 2 * PowerSeries.X) :
    PowerSeries.coeff 3 F ≠ (maxPreimages (stdMap phiConsAba) 3 : ℚ) := by
  have hc := (coeff_consAbaGF_small hS0 hS2 hF).2.1
  rw [hc, stdMap_phiConsAba_eq_fuel]
  have hm2 : maxPreimages (stdRunFuel (fun s ↦ containsConsSockPatternBool s patAba)) 2 = 1 := by
    decide
  have hm3 : maxPreimages (stdRunFuel (fun s ↦ containsConsSockPatternBool s patAba)) 3 = 2 := by
    decide
  simp [hm2, hm3]

/-- Canonical staircase standardized sock sequence $a_1^1 a_2^2 \cdots a_n^n$ (`0^1 1^2 ...
(n-1)^n`) of triangular length `n * (n + 1) / 2`. -/
def staircaseSeq (n : ℕ) : List ℕ := (List.range n).flatMap fun i ↦ List.replicate (i + 1) i

theorem staircaseSeq_def (n : ℕ) :
    staircaseSeq n = (List.range n).flatMap fun i ↦ List.replicate (i + 1) i := rfl

@[simp, grind =] theorem staircaseSeq_zero : staircaseSeq 0 = [] := rfl

/-- Step identity appending `n + 1` copies of `n` to `staircaseSeq n`. -/
theorem staircaseSeq_succ (n : ℕ) :
    staircaseSeq (n + 1) = staircaseSeq n ++ List.replicate (n + 1) n := by
  simp [staircaseSeq, List.range_succ]

@[simp, grind =] theorem length_staircaseSeq (n : ℕ) :
    (staircaseSeq n).length = n * (n + 1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [staircaseSeq_succ, List.length_append, ih, List.length_replicate,
      show (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) by ring,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

@[simp, grind =] theorem toFinset_staircaseSeq (n : ℕ) :
    (staircaseSeq n).toFinset = Finset.range n := by
  ext x; simp only [staircaseSeq, List.mem_toFinset, List.mem_flatMap, List.mem_range,
    List.mem_replicate, Finset.mem_range]
  exact ⟨fun ⟨i, hi, _, hxi⟩ ↦ hxi ▸ hi, fun hx ↦ ⟨x, hx, by simp⟩⟩

private lemma isStandardized_append_replicate {q : List ℕ} {x : ℕ} (m : ℕ)
    (hq : IsStandardized q) (hx : x ≤ q.toFinset.card) :
    IsStandardized (q ++ List.replicate m x) := by
  induction m with
  | zero => simpa using hq
  | succ m ih =>
    have hsub : q.toFinset ⊆ (q ++ List.replicate m x).toFinset := fun a ha ↦
      List.mem_toFinset.2 (List.mem_append_left _ (List.mem_toFinset.1 ha))
    rw [List.replicate_succ', ← List.append_assoc, isStandardized_append_singleton_iff]
    exact ⟨ih, hx.trans (Finset.card_le_card hsub)⟩

@[simp] theorem isStandardized_staircaseSeq (n : ℕ) : IsStandardized (staircaseSeq n) := by
  induction n with
  | zero => exact isStandardized_nil
  | succ n ih =>
    rw [staircaseSeq_succ]; refine isStandardized_append_replicate (n + 1) ih ?_
    rw [toFinset_staircaseSeq, Finset.card_range]

/-- `staircaseSeq n` belongs to `standardizedSeqs (n * (n + 1) / 2)`. -/
theorem staircaseSeq_mem_standardizedSeqs (n : ℕ) :
    staircaseSeq n ∈ standardizedSeqs (n * (n + 1) / 2) :=
  mem_standardizedSeqs.2 ⟨length_staircaseSeq n, isStandardized_staircaseSeq n⟩

/-- Open conjecture that among all standardized sock sequences of triangular length
`n * (n + 1) / 2` (`n ≥ 1`), `staircaseSeq n` maximizes the number of preimages under
`stdMap phiAba`. -/
def MaxPreimagesAbaStaircaseConjecture : Prop :=
  ∀ n ≥ 1, ∀ q ∈ standardizedSeqs (n * (n + 1) / 2),
    (preimageFinset (stdMap phiAba) q).card ≤
      (preimageFinset (stdMap phiAba) (staircaseSeq n)).card

theorem maxPreimagesAbaStaircaseConjecture_def :
    MaxPreimagesAbaStaircaseConjecture ↔ ∀ n ≥ 1, ∀ q ∈ standardizedSeqs (n * (n + 1) / 2),
      (preimageFinset (stdMap phiAba) q).card ≤
        (preimageFinset (stdMap phiAba) (staircaseSeq n)).card := Iff.rfl

/-- `MaxPreimagesAbaStaircaseConjecture` is equivalent to `staircaseSeq n` achieving
`maxPreimages (stdMap phiAba) (n * (n + 1) / 2)` for every `n ≥ 1`. -/
theorem maxPreimagesAbaStaircaseConjecture_iff_eq_maxPreimages :
    MaxPreimagesAbaStaircaseConjecture ↔ ∀ n ≥ 1,
      (preimageFinset (stdMap phiAba) (staircaseSeq n)).card =
        maxPreimages (stdMap phiAba) (n * (n + 1) / 2) := by
  rw [maxPreimagesAbaStaircaseConjecture_def]; constructor
  · intro h n hn; rw [maxPreimages_def]
    exact le_antisymm
      (Finset.le_sup (f := fun q ↦ (preimageFinset (stdMap phiAba) q).card)
        (staircaseSeq_mem_standardizedSeqs n))
      (Finset.sup_le (h n hn))
  · intro h n hn q hq; rw [h n hn, maxPreimages_def]
    exact Finset.le_sup (f := fun r ↦ (preimageFinset (stdMap phiAba) r).card) hq

/-- Unconditional verification of `MaxPreimagesAbaStaircaseConjecture` for `n = 1` and `n = 2`. -/
theorem preimageFinset_staircaseSeq_eq_maxPreimages_small :
    (preimageFinset (stdMap phiAba) (staircaseSeq 1)).card =
        maxPreimages (stdMap phiAba) (1 * (1 + 1) / 2) ∧
      (preimageFinset (stdMap phiAba) (staircaseSeq 2)).card =
        maxPreimages (stdMap phiAba) (2 * (2 + 1) / 2) := by
  rw [stdMap_phiAba_eq_fuel]; decide

/-- Open conjecture that for every `n ≥ 1`, the number of set partitions of length `n` in the image
of `stdMap phiConsAba` is at most `2 * Nat.bell (n - 1)`. -/
def ImageConsAbaBellBoundConjecture : Prop :=
  ∀ n ≥ 1, (imageFinset (stdMap phiConsAba) n).card ≤ 2 * Nat.bell (n - 1)

theorem imageConsAbaBellBoundConjecture_def : ImageConsAbaBellBoundConjecture ↔
    ∀ n ≥ 1, (imageFinset (stdMap phiConsAba) n).card ≤ 2 * Nat.bell (n - 1) := Iff.rfl

/-- Unconditional verification of `ImageConsAbaBellBoundConjecture` for `1 ≤ n ≤ 4`. -/
theorem imageConsAba_card_le_two_mul_bell_small {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    (imageFinset (stdMap phiConsAba) n).card ≤ 2 * Nat.bell (n - 1) := by
  rw [← card_standardizedSeqs (n - 1), stdMap_phiConsAba_eq_fuel]
  rcases n with _ | _ | _ | _ | _ | n <;> try omega
  all_goals decide

end Papers.arxiv_2408_05377
