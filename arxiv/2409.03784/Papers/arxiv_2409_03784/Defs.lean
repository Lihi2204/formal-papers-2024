module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy S. Freedman, "N-Way Joint Mutual
   Exclusion Does Not Imply Any Pairwise Mutual Exclusion for Propositions", arXiv:2409.03784,
   https://arxiv.org/abs/2409.03784. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Order.BooleanAlgebra.Set

/-!
# Definitions for N-Way Joint vs. Pairwise Mutual Exclusion (`arXiv:2409.03784`)

Core definitions and semantic API lemmas for Roy S. Freedman,
*"N-Way Joint Mutual Exclusion Does Not Imply Any Pairwise Mutual Exclusion for Propositions"*
(`arXiv:2409.03784`, Sections 1–4).

An `N`-ary proposition is represented on the canonical `Cslib.BooleanFunction N` carrier
(`(Fin N → Bool) → Bool`), which carries Mathlib's pointwise `BooleanAlgebra` structure
(`⊥` = identically false `0`, `⊤` = identically true `1`, `⊓` = conjunction, `⊔` = disjunction,
`ᶜ` = negation). Syntactic DNF bridges connect the e-term construction directly to
`Cslib.Logic.PL.Term` and `Cslib.Logic.PL.DNF`.

## Main definitions

- `Papers.arxiv_2409_03784.propVar`: the `i`-th propositional variable `Aᵢ`.
- `Papers.arxiv_2409_03784.minterm`: the minterm corresponding to a truth-table row `x`.
- `Papers.arxiv_2409_03784.exclusionSet`: the exclusion set `Eⱼ` (eq. (2), `paper.md:120`).
- `Papers.arxiv_2409_03784.eTerm`: the tableau e-term `t(j, k)` (eq. (3), `paper.md:127`).
- `Papers.arxiv_2409_03784.eTermSet`: the set `Hⱼ` of e-terms for `Eⱼ` (eq. (4), `paper.md:133`).
- `Papers.arxiv_2409_03784.counterexampleProp`: the proposition `Pⱼ` (eq. (5), `paper.md:139`).
- `Papers.arxiv_2409_03784.singleNegMinterm`, `Papers.arxiv_2409_03784.doubleNegMinterm`:
  the single-negation and double-negation minterms appearing in eqs. (6)–(13).
- `Papers.arxiv_2409_03784.eTermSyntax`, `Papers.arxiv_2409_03784.counterexampleDNF`:
  syntactic `Cslib.Logic.PL.Term` and `Cslib.Logic.PL.DNF` representations of `t(j, k)` and `Pⱼ`.
- `Papers.arxiv_2409_03784.support`, `Papers.arxiv_2409_03784.supportOrderIso`:
  the Boolean algebra isomorphism `Cslib.BooleanFunction N ≃o Set (Cslib.BitString N)`
  connecting propositions to sets of events (Section 1, `paper.md:49-51`).
- `Papers.arxiv_2409_03784.coinEventOneHead`,
  `Papers.arxiv_2409_03784.coinEventNSubTwoHeads`:
  the `N`-coin toss events of Section 4 (`paper.md:235-256`).
-/

public section

namespace Papers.arxiv_2409_03784

open Cslib
open Cslib.Logic.PL

/-- The `i`-th propositional variable `Aᵢ : {0, 1}ᴺ → {0, 1}` (Section 1–2, `paper.md:17, 55`). -/
def propVar (N : ℕ) (i : Fin N) : BooleanFunction N :=
  fun a ↦ a i

/-- Evaluation of `propVar N i` on a bitstring assignment `a`. -/
theorem propVar_apply {N : ℕ} (i : Fin N) (a : BitString N) :
    propVar N i a = a i := by rfl

/-- Evaluation of a finite conjunction of Boolean functions at an input assignment `a`. -/
theorem finset_inf_apply_eq_true_iff {ι : Type*} {N : ℕ} (S : Finset ι)
    (F : ι → BooleanFunction N) (a : BitString N) :
    S.inf F a = true ↔ ∀ i ∈ S, F i a = true := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.inf_insert, Pi.inf_apply]
    cases hfi : F i a <;> cases hs : s.inf F a <;> simp_all

/-- Evaluation of a finite disjunction of Boolean functions at an input assignment `a`. -/
theorem finset_sup_apply_eq_true_iff {ι : Type*} {N : ℕ} (S : Finset ι)
    (F : ι → BooleanFunction N) (a : BitString N) :
    S.sup F a = true ↔ ∃ i ∈ S, F i a = true := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.sup_insert, Pi.sup_apply]
    cases hfi : F i a <;> cases hs : s.sup F a <;> simp_all

/-- A Boolean function is nonzero (`≠ ⊥`) iff it evaluates to `true` on some input row. -/
theorem booleanFunction_ne_bot_iff {N : ℕ} (P : BooleanFunction N) :
    P ≠ ⊥ ↔ ∃ a : BitString N, P a = true := by
  constructor
  · intro hne
    by_contra h
    push Not at h
    apply hne
    funext a
    exact Bool.eq_false_iff.mpr (h a)
  · rintro ⟨a, ha⟩ hbot
    have hfalse : P a = false := congrFun hbot a
    rw [ha] at hfalse
    cases hfalse

/-- A Boolean function is zero (`= ⊥`) iff it evaluates to `false` on every input row. -/
theorem booleanFunction_eq_bot_iff {N : ℕ} (P : BooleanFunction N) :
    P = ⊥ ↔ ∀ a : BitString N, P a = false := by
  constructor
  · intro h a
    exact congrFun h a
  · intro h
    funext a
    exact h a

/-- The minterm corresponding to truth-table row `x : BitString N` (Section 2, `paper.md:59`):
the conjunction of `Aᵢ` where `x i = true` and `Aᵢ'` where `x i = false`. -/
def minterm {N : ℕ} (x : BitString N) : BooleanFunction N :=
  Finset.univ.inf fun i ↦ if x i then propVar N i else (propVar N i)ᶜ

/-- A minterm for row `x` evaluates to `true` on `a` iff `a = x`. -/
theorem minterm_eq_true_iff {N : ℕ} (x a : BitString N) :
    minterm x a = true ↔ a = x := by
  unfold minterm
  rw [finset_inf_apply_eq_true_iff]
  constructor
  · intro h
    funext i
    have hi := h i (Finset.mem_univ i)
    cases hx : x i <;> simpa [propVar, hx] using hi
  · rintro rfl i _
    cases ha : a i <;> simp [propVar, ha]

/-- Every minterm is nonzero. -/
theorem minterm_ne_bot {N : ℕ} (x : BitString N) : minterm x ≠ ⊥ :=
  (booleanFunction_ne_bot_iff _).mpr ⟨x, (minterm_eq_true_iff x x).mpr rfl⟩

/-- Distinct minterms are pairwise mutually exclusive (Section 2, `paper.md:59`). -/
theorem minterm_inf_eq_bot_of_ne {N : ℕ} {x y : BitString N} (hxy : x ≠ y) :
    minterm x ⊓ minterm y = ⊥ := by
  rw [booleanFunction_eq_bot_iff]
  intro a
  by_contra ha
  have hat : (minterm x ⊓ minterm y) a = true := Bool.eq_true_of_not_eq_false ha
  have h1 : minterm x a = true ∧ minterm y a = true := by
    simpa [Pi.inf_apply] using hat
  have hx : a = x := (minterm_eq_true_iff x a).mp h1.1
  have hy : a = y := (minterm_eq_true_iff y a).mp h1.2
  exact hxy (hx.symm.trans hy)

/-- Every `N`-ary Boolean function equals the disjunction of the minterms for its `true` rows
(disjunctive normal form / sum of products, Section 2, `paper.md:59`). -/
theorem eq_sup_minterm {N : ℕ} (P : BooleanFunction N) :
    P = (Finset.univ.filter fun x : BitString N ↦ P x = true).sup minterm := by
  funext a
  apply Bool.eq_iff_iff.mpr
  rw [finset_sup_apply_eq_true_iff]
  constructor
  · intro ha
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩, (minterm_eq_true_iff a a).mpr rfl⟩
  · rintro ⟨x, hx, hax⟩
    have hEq : a = x := (minterm_eq_true_iff x a).mp hax
    rw [hEq]
    exact (Finset.mem_filter.mp hx).2

/-- Exclusion set `Eⱼ = {A₁, ..., Âⱼ, ..., Aₙ}` represented as the index set `univ.erase j`
(Section 3, eq. (2), `paper.md:120`). -/
def exclusionSet (N : ℕ) (j : Fin N) : Finset (Fin N) :=
  Finset.univ.erase j

/-- Membership characterization for `exclusionSet`. -/
@[simp]
theorem mem_exclusionSet {N : ℕ} {j r : Fin N} :
    r ∈ exclusionSet N j ↔ r ≠ j := by
  simp [exclusionSet]

/-- Each exclusion set `Eⱼ` has `N - 1` elements (`paper.md:117`). -/
@[simp]
theorem card_exclusionSet {N : ℕ} (j : Fin N) :
    (exclusionSet N j).card = N - 1 := by
  simp [exclusionSet]

/-- The tableau e-term `t(j, k) = A₁ ⋯ Âⱼ ⋯ Aₖ' ⋯ Aₙ` (Section 3, eq. (3) and Figure 2,
`paper.md:127, 173`): conjunction over `Eⱼ` with `Aₖ` negated and all other variables positive.
Intended for off-diagonal pairs `j ≠ k`. -/
def eTerm (N : ℕ) (j k : Fin N) : BooleanFunction N :=
  (exclusionSet N j).inf fun r ↦ if r = k then (propVar N r)ᶜ else propVar N r

/-- Semantic characterization of an off-diagonal e-term `t(j, k)` (`j ≠ k`). -/
theorem eTerm_eq_true_iff {N : ℕ} {j k : Fin N} (hjk : j ≠ k) (a : BitString N) :
    eTerm N j k a = true ↔ a k = false ∧ ∀ r : Fin N, r ≠ j → r ≠ k → a r = true := by
  unfold eTerm
  rw [finset_inf_apply_eq_true_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hk := h k (mem_exclusionSet.mpr hjk.symm)
      simpa [propVar] using hk
    · intro r hrj hrk
      have hr := h r (mem_exclusionSet.mpr hrj)
      simpa [propVar, hrk] using hr
  · rintro ⟨hak, hrest⟩ r hr
    have hrj : r ≠ j := mem_exclusionSet.mp hr
    by_cases hrk : r = k
    · subst hrk
      simpa [propVar] using hak
    · simpa [propVar, hrk] using hrest r hrj hrk

/-- `eTerm N j k` does not depend on the excluded variable `Aⱼ` (`paper.md:124, 152`). -/
theorem eTerm_update_self {N : ℕ} (j k : Fin N) (a : BitString N) (b : Bool) :
    eTerm N j k (Function.update a j b) = eTerm N j k a := by
  apply Bool.eq_iff_iff.mpr
  unfold eTerm
  rw [finset_inf_apply_eq_true_iff, finset_inf_apply_eq_true_iff]
  constructor <;> intro h r hr
  · have hrj : r ≠ j := mem_exclusionSet.mp hr
    have h' := h r hr
    by_cases hrk : r = k
    · subst hrk
      simpa only [ite_true, Pi.compl_apply, propVar, Function.update_of_ne hrj] using h'
    · simpa only [hrk, ite_false, propVar, Function.update_of_ne hrj] using h'
  · have hrj : r ≠ j := mem_exclusionSet.mp hr
    have h' := h r hr
    by_cases hrk : r = k
    · subst hrk
      simpa only [ite_true, Pi.compl_apply, propVar, Function.update_of_ne hrj] using h'
    · simpa only [hrk, ite_false, propVar, Function.update_of_ne hrj] using h'

/-- Every off-diagonal e-term `t(j, k)` (`j ≠ k`) is nonzero. -/
theorem eTerm_ne_bot {N : ℕ} {j k : Fin N} (hjk : j ≠ k) :
    eTerm N j k ≠ ⊥ := by
  rw [booleanFunction_ne_bot_iff]
  refine ⟨Function.update (fun _ ↦ true) k false, ?_⟩
  rw [eTerm_eq_true_iff hjk]
  refine ⟨by simp, fun r _ hrk ↦ ?_⟩
  simp [Function.update_of_ne hrk]

/-- The set `Hⱼ` of all e-terms for the exclusion set `Eⱼ` (Section 3, eq. (4), `paper.md:133`). -/
def eTermSet (N : ℕ) (j : Fin N) : Finset (BooleanFunction N) :=
  (exclusionSet N j).image (eTerm N j)

/-- Membership characterization for `eTermSet N j`. -/
theorem mem_eTermSet {N : ℕ} {j : Fin N} {f : BooleanFunction N} :
    f ∈ eTermSet N j ↔ ∃ k : Fin N, k ≠ j ∧ eTerm N j k = f := by
  simp [eTermSet]

/-- The counterexample proposition `Pⱼ` formed as the disjunction of all e-terms in `Hⱼ`
(Section 3, eq. (5), `paper.md:139`). -/
def counterexampleProp (N : ℕ) (j : Fin N) : BooleanFunction N :=
  (exclusionSet N j).sup (eTerm N j)

/-- `counterexampleProp N j` equals the disjunction over the e-term set `Hⱼ` (eq. (5)). -/
theorem counterexampleProp_eq_sup_eTermSet {N : ℕ} (j : Fin N) :
    counterexampleProp N j = (eTermSet N j).sup id := by
  unfold counterexampleProp eTermSet
  rw [Finset.sup_image]
  rfl

/-- Semantic characterization of `counterexampleProp N j`. -/
theorem counterexampleProp_eq_true_iff {N : ℕ} (j : Fin N) (a : BitString N) :
    counterexampleProp N j a = true ↔ ∃ k : Fin N, k ≠ j ∧ eTerm N j k a = true := by
  unfold counterexampleProp
  rw [finset_sup_apply_eq_true_iff]
  simp

/-- Each `Pⱼ` excludes the variable `Aⱼ` (`paper.md:152`). -/
theorem counterexampleProp_update_self {N : ℕ} (j : Fin N) (a : BitString N) (b : Bool) :
    counterexampleProp N j (Function.update a j b) = counterexampleProp N j a := by
  apply Bool.eq_iff_iff.mpr
  rw [counterexampleProp_eq_true_iff, counterexampleProp_eq_true_iff]
  constructor
  · rintro ⟨k, hkj, hk⟩
    rw [eTerm_update_self] at hk
    exact ⟨k, hkj, hk⟩
  · rintro ⟨k, hkj, hk⟩
    refine ⟨k, hkj, ?_⟩
    rw [eTerm_update_self]
    exact hk

/-- Combinatorial characterization of `Pⱼ`: `Pⱼ(a) = true` iff among the `N - 1` variables in
`Eⱼ`, exactly one variable evaluates to `false` (equivalently `N - 2` evaluate to `true`). -/
theorem counterexampleProp_eq_true_iff_card_false {N : ℕ} (j : Fin N) (a : BitString N) :
    counterexampleProp N j a = true ↔
      ((exclusionSet N j).filter fun r ↦ a r = false).card = 1 := by
  rw [counterexampleProp_eq_true_iff, Finset.card_eq_one]
  constructor
  · rintro ⟨k, hkj, hk⟩
    have hke := (eTerm_eq_true_iff hkj.symm a).mp hk
    refine ⟨k, ?_⟩
    ext r
    simp only [Finset.mem_filter, mem_exclusionSet, Finset.mem_singleton]
    constructor
    · rintro ⟨hrj, har⟩
      by_contra hrk
      have ht := hke.2 r hrj hrk
      rw [ht] at har
      cases har
    · rintro rfl
      exact ⟨hkj, hke.1⟩
  · rintro ⟨k, hset⟩
    have hkmem : k ∈ (exclusionSet N j).filter fun r ↦ a r = false := by
      rw [hset]
      exact Finset.mem_singleton_self k
    have ⟨hkj, hak⟩ : k ≠ j ∧ a k = false := by
      simpa using hkmem
    refine ⟨k, hkj, (eTerm_eq_true_iff hkj.symm a).mpr ⟨hak, fun r hrj hrk ↦ ?_⟩⟩
    by_contra har
    have harf : a r = false := Bool.eq_false_iff.mpr har
    have hrmem : r ∈ (exclusionSet N j).filter fun r ↦ a r = false :=
      Finset.mem_filter.mpr ⟨mem_exclusionSet.mpr hrj, harf⟩
    rw [hset, Finset.mem_singleton] at hrmem
    exact hrk hrmem

/-- Equivalent Hamming-weight characterization of `Pⱼ` (via `Cslib.BitString.weight` on `Eⱼ`):
`Pⱼ(a) = true` iff the count of `true` bits among `Eⱼ` is `N - 2` (for `2 ≤ N`). -/
theorem counterexampleProp_eq_true_iff_card_true {N : ℕ} (hN : 2 ≤ N) (j : Fin N)
    (a : BitString N) :
    counterexampleProp N j a = true ↔
      ((exclusionSet N j).filter fun r ↦ a r = true).card = N - 2 := by
  rw [counterexampleProp_eq_true_iff_card_false]
  have hsum :
      ((exclusionSet N j).filter fun r ↦ a r = true).card +
        ((exclusionSet N j).filter fun r ↦ a r = false).card = N - 1 := by
    have hdisj : Disjoint
        ((exclusionSet N j).filter fun r ↦ a r = true)
        ((exclusionSet N j).filter fun r ↦ a r = false) := by
      rw [Finset.disjoint_filter]
      intro r _ ht hf
      rw [ht] at hf
      cases hf
    have hunion :
        ((exclusionSet N j).filter fun r ↦ a r = true) ∪
          ((exclusionSet N j).filter fun r ↦ a r = false) = exclusionSet N j := by
      ext r
      simp only [Finset.mem_union, Finset.mem_filter]
      cases a r <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_exclusionSet]
  omega

/-- Decidable evaluation formula for `counterexampleProp N j` on concrete bitstrings. -/
theorem counterexampleProp_apply_eq_decide {N : ℕ} (j : Fin N) (a : BitString N) :
    counterexampleProp N j a =
      decide (((Finset.univ.erase j).filter fun r ↦ a r = false).card = 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [counterexampleProp_eq_true_iff_card_false, decide_eq_true_eq]
  rfl

/-- Syntactic `Cslib.Logic.PL.Term` representation of the e-term `t(j, k)` as a conjunction of
literals over `Fin N`. -/
def eTermSyntax (N : ℕ) (j k : Fin N) : Term (Fin N) :=
  ((List.finRange N).erase j).map fun r ↦ (r, decide (r ≠ k))

/-- Syntactic `Cslib.Logic.PL.DNF` representation of `Pⱼ` as a disjunction of `eTermSyntax`
terms (Section 2–3, eq. (5)). -/
def counterexampleDNF (N : ℕ) (j : Fin N) : DNF (Fin N) :=
  ((List.finRange N).erase j).map fun k ↦ eTermSyntax N j k

/-- Evaluating the syntactic `eTermSyntax N j k` reproduces `eTerm N j k` on every assignment. -/
theorem eval_eTermSyntax {N : ℕ} {j k : Fin N} (hjk : j ≠ k) (a : BitString N) :
    Term.eval a (eTermSyntax N j k) = eTerm N j k a := by
  apply Bool.eq_iff_iff.mpr
  rw [Term.eval_eq_true_iff, eTerm_eq_true_iff hjk]
  simp only [eTermSyntax, List.mem_map, (List.nodup_finRange N).mem_erase_iff,
    List.mem_finRange, and_true, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h
    refine ⟨?_, fun r hrj hrk ↦ ?_⟩
    · simpa using h k hjk.symm
    · simpa [hrk] using h r hrj
  · rintro ⟨hak, hrest⟩ r hrj
    by_cases hrk : r = k
    · subst hrk
      simpa using hak
    · simpa [hrk] using hrest r hrj hrk

/-- Evaluating the syntactic `counterexampleDNF N j` reproduces `counterexampleProp N j`. -/
theorem eval_counterexampleDNF {N : ℕ} (j : Fin N) (a : BitString N) :
    DNF.eval a (counterexampleDNF N j) = counterexampleProp N j a := by
  apply Bool.eq_iff_iff.mpr
  rw [DNF.eval_eq_true_iff, counterexampleProp_eq_true_iff]
  simp only [counterexampleDNF, List.mem_map, (List.nodup_finRange N).mem_erase_iff,
    List.mem_finRange, and_true]
  constructor
  · rintro ⟨t, ⟨k, hkj, rfl⟩, ht⟩
    exact ⟨k, hkj, by rwa [← eval_eTermSyntax hkj.symm a]⟩
  · rintro ⟨k, hkj, hk⟩
    exact ⟨eTermSyntax N j k, ⟨k, hkj, rfl⟩, by rwa [eval_eTermSyntax hkj.symm a]⟩

/-- The single-negation minterm `A₁ A₂ ⋯ Aⱼ' ⋯ Aₙ` appearing in eqs. (6), (7), (11), (12), (13). -/
def singleNegMinterm (N : ℕ) (j : Fin N) : BooleanFunction N :=
  Finset.univ.inf fun r ↦ if r = j then (propVar N r)ᶜ else propVar N r

/-- Characterization of when `singleNegMinterm N j` evaluates to `true`. -/
theorem singleNegMinterm_eq_true_iff {N : ℕ} (j : Fin N) (a : BitString N) :
    singleNegMinterm N j a = true ↔ a j = false ∧ ∀ r : Fin N, r ≠ j → a r = true := by
  unfold singleNegMinterm
  rw [finset_inf_apply_eq_true_iff]
  constructor
  · intro h
    refine ⟨?_, fun r hrj ↦ ?_⟩
    · simpa [propVar] using h j (Finset.mem_univ j)
    · simpa [propVar, hrj] using h r (Finset.mem_univ r)
  · rintro ⟨haj, hrest⟩ r _
    by_cases hrj : r = j
    · subst hrj
      simpa [propVar] using haj
    · simpa [propVar, hrj] using hrest r hrj

/-- `singleNegMinterm N j` is the minterm for the bitstring with `false` only at `j`. -/
theorem singleNegMinterm_eq_minterm {N : ℕ} (j : Fin N) :
    singleNegMinterm N j = minterm (Function.update (fun _ ↦ true) j false) := by
  funext a
  apply Bool.eq_iff_iff.mpr
  rw [singleNegMinterm_eq_true_iff, minterm_eq_true_iff]
  constructor
  · rintro ⟨haj, hrest⟩
    funext r
    by_cases hrj : r = j
    · subst hrj
      simp [haj]
    · simp [Function.update_of_ne hrj, hrest r hrj]
  · rintro rfl
    refine ⟨by simp, fun r hrj ↦ ?_⟩
    simp [Function.update_of_ne hrj]

/-- Every `singleNegMinterm N j` is nonzero. -/
theorem singleNegMinterm_ne_bot {N : ℕ} (j : Fin N) :
    singleNegMinterm N j ≠ ⊥ := by
  rw [singleNegMinterm_eq_minterm]
  exact minterm_ne_bot _

/-- Distinct single-negation minterms have zero conjunction (used in eq. (13), `paper.md:225`). -/
theorem singleNegMinterm_inf_eq_bot {N : ℕ} {j k : Fin N} (hjk : j ≠ k) :
    singleNegMinterm N j ⊓ singleNegMinterm N k = ⊥ := by
  rw [singleNegMinterm_eq_minterm, singleNegMinterm_eq_minterm]
  apply minterm_inf_eq_bot_of_ne
  intro heq
  have hval := congrFun heq j
  simp [Function.update_of_ne hjk] at hval

/-- The double-negation minterm `A₁ A₂ ⋯ Aⱼ' ⋯ Aₘ' ⋯ Aₙ` appearing in eqs. (9) and (10). -/
def doubleNegMinterm (N : ℕ) (j m : Fin N) : BooleanFunction N :=
  Finset.univ.inf fun r ↦ if r = j ∨ r = m then (propVar N r)ᶜ else propVar N r

/-- Characterization of when `doubleNegMinterm N j m` evaluates to `true`. -/
theorem doubleNegMinterm_eq_true_iff {N : ℕ} (j m : Fin N) (a : BitString N) :
    doubleNegMinterm N j m a = true ↔
      a j = false ∧ a m = false ∧ ∀ r : Fin N, r ≠ j → r ≠ m → a r = true := by
  unfold doubleNegMinterm
  rw [finset_inf_apply_eq_true_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, fun r hrj hrm ↦ ?_⟩
    · simpa [propVar] using h j (Finset.mem_univ j)
    · simpa [propVar] using h m (Finset.mem_univ m)
    · simpa [propVar, hrj, hrm] using h r (Finset.mem_univ r)
  · rintro ⟨haj, ham, hrest⟩ r _
    by_cases hrm : r = j ∨ r = m
    · rcases hrm with rfl | rfl
      · simpa [propVar] using haj
      · simpa [propVar] using ham
    · push Not at hrm
      simpa [propVar, hrm.1, hrm.2] using hrest r hrm.1 hrm.2

/-- Every `doubleNegMinterm N j m` is nonzero (`paper.md:195`). -/
theorem doubleNegMinterm_ne_bot {N : ℕ} (j m : Fin N) :
    doubleNegMinterm N j m ≠ ⊥ := by
  rw [booleanFunction_ne_bot_iff]
  refine ⟨fun r ↦ decide (r ≠ j ∧ r ≠ m), ?_⟩
  rw [doubleNegMinterm_eq_true_iff]
  refine ⟨by simp, by simp, fun r hrj hrm ↦ by simp [hrj, hrm]⟩

/-- Support (truth set) of an `N`-ary proposition as an event in the sample space `BitString N`
(Section 1, `paper.md:49-51`). -/
def support {N : ℕ} (P : BooleanFunction N) : Set (BitString N) :=
  {a | P a = true}

/-- Membership characterization for `support P`. -/
@[simp]
theorem mem_support {N : ℕ} {P : BooleanFunction N} {a : BitString N} :
    a ∈ support P ↔ P a = true := by rfl

/-- `support` sends `⊥` to `∅`. -/
@[simp]
theorem support_bot {N : ℕ} : support (⊥ : BooleanFunction N) = ∅ := by
  ext a
  simp

/-- `support` sends `⊤` to `Set.univ`. -/
@[simp]
theorem support_top {N : ℕ} : support (⊤ : BooleanFunction N) = Set.univ := by
  ext a
  simp

/-- `support` maps conjunction `⊓` to set intersection `∩`. -/
@[simp]
theorem support_inf {N : ℕ} (P Q : BooleanFunction N) :
    support (P ⊓ Q) = support P ∩ support Q := by
  ext a
  simp [Pi.inf_apply]

/-- `support` maps disjunction `⊔` to set union `∪`. -/
@[simp]
theorem support_sup {N : ℕ} (P Q : BooleanFunction N) :
    support (P ⊔ Q) = support P ∪ support Q := by
  ext a
  simp [Pi.sup_apply]

/-- `support` maps negation `ᶜ` to set complement `ᶜ`. -/
@[simp]
theorem support_compl {N : ℕ} (P : BooleanFunction N) :
    support Pᶜ = (support P)ᶜ := by
  ext a
  simp [Pi.compl_apply]

/-- `support` maps finite conjunctions to finite intersections. -/
@[simp]
theorem support_finset_inf {ι : Type*} {N : ℕ} (S : Finset ι) (F : ι → BooleanFunction N) :
    support (S.inf F) = ⋂ i ∈ S, support (F i) := by
  ext a
  rw [mem_support, finset_inf_apply_eq_true_iff]
  simp

/-- `support` maps finite disjunctions to finite unions. -/
@[simp]
theorem support_finset_sup {ι : Type*} {N : ℕ} (S : Finset ι) (F : ι → BooleanFunction N) :
    support (S.sup F) = ⋃ i ∈ S, support (F i) := by
  ext a
  rw [mem_support, finset_sup_apply_eq_true_iff]
  simp

/-- A proposition is zero iff its event support is empty. -/
theorem support_eq_empty_iff {N : ℕ} (P : BooleanFunction N) :
    support P = ∅ ↔ P = ⊥ := by
  rw [Set.eq_empty_iff_forall_notMem, booleanFunction_eq_bot_iff]
  simp

/-- A proposition is nonzero iff its event support is nonempty. -/
theorem support_nonempty_iff {N : ℕ} (P : BooleanFunction N) :
    (support P).Nonempty ↔ P ≠ ⊥ := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, support_eq_empty_iff]

/-- Order (hence Boolean algebra) isomorphism between `N`-ary Boolean functions and subsets of
`BitString N` (Section 1, `paper.md:49-51`). -/
noncomputable def supportOrderIso (N : ℕ) : BooleanFunction N ≃o Set (BitString N) where
  toFun := support
  invFun S a := by
    classical
    exact decide (a ∈ S)
  left_inv P := by
    classical
    funext a
    cases hpa : P a <;> simp [support, hpa]
  right_inv S := by
    classical
    ext a
    simp [support]
  map_rel_iff' {P Q} := by
    constructor
    · intro h a
      cases hpa : P a with
      | false => simp
      | true =>
        have ha : Q a = true := mem_support.mp (h (by simpa using hpa))
        simp [ha]
    · intro h a ha
      have hle := h a
      have hpa : P a = true := ha
      rw [hpa] at hle
      simpa using Bool.eq_true_of_true_le hle

/-- In the `N`-coin tossing model (Section 4, `paper.md:235, 255`) with Head encoded by `false`
(`0`) and Tail by `true` (`1`), group `j : Fin N` omits coin `j.rev` (index `N - j + 1` in
1-based numbering). `coinEventOneHead N j` is the event that coin-toss group `j` shows
exactly one Head (`false`) — equivalently `N - 2` Tails (`true`). -/
def coinEventOneHead (N : ℕ) (j : Fin N) : Set (BitString N) :=
  {a | ((exclusionSet N j.rev).filter fun r ↦ a r = false).card = 1}

/-- Membership characterization for `coinEventOneHead`. -/
theorem mem_coinEventOneHead {N : ℕ} {j : Fin N} {a : BitString N} :
    a ∈ coinEventOneHead N j ↔
      ((exclusionSet N j.rev).filter fun r ↦ a r = false).card = 1 := by rfl

/-- `coinEventNSubTwoHeads N j` is the event (stated literally at `paper.md:255`) that
coin-toss group `j` (omitting coin `j.rev`) shows exactly `N - 2` Heads (`false`). -/
def coinEventNSubTwoHeads (N : ℕ) (j : Fin N) : Set (BitString N) :=
  {a | ((exclusionSet N j.rev).filter fun r ↦ a r = false).card = N - 2}

/-- Membership characterization for `coinEventNSubTwoHeads`. -/
theorem mem_coinEventNSubTwoHeads {N : ℕ} {j : Fin N} {a : BitString N} :
    a ∈ coinEventNSubTwoHeads N j ↔
      ((exclusionSet N j.rev).filter fun r ↦ a r = false).card = N - 2 := by rfl

/-- Membership characterization for `coinEventNSubTwoHeads` in terms of `Finset.univ.erase`. -/
theorem mem_coinEventNSubTwoHeads_erase {N : ℕ} {j : Fin N} {a : BitString N} :
    a ∈ coinEventNSubTwoHeads N j ↔
      ((Finset.univ.erase j.rev).filter fun r ↦ a r = false).card = N - 2 := by rfl

end Papers.arxiv_2409_03784
