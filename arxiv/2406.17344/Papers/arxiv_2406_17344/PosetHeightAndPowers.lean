module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Keller, Anna Muranova, "Recurrence
   and transience for non-Archimedean and directed graphs", arXiv:2406.17344,
   https://arxiv.org/abs/2406.17344, DOI: https://doi.org/10.1002/mana.70040. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.IsRealClosed.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2406_17344.OrderedFieldGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Poset Chains, Finite Poset Height, Countable Rational Embeddings, and Rational Powers

This module develops the order-theoretic and real-closed ordered-field prerequisites used to
realize finite and countable directed Markov transition matrices from weighted graphs over
non-Archimedean ordered fields:

1. **Poset chains and finite poset height**:
   strict chains (`IsPosetChain`), weak chains (`IsWeakPosetChain`), contraction of weak chains to
   strict chains, finiteness and upper bounds on strict chain lengths in a finite poset, the height
   function `posetHeight` (`posetHeight_eq_sSup`), attainment of `posetHeight` by a strict chain
   starting at a minimal element (`exists_isPosetChain_posetHeight`), characterization of minimal
   elements by height zero (`posetHeight_eq_zero_iff_isMin`), and strict monotonicity
   `posetHeight_strictMono`.
2. **Countable posets embed strictly into `ℚ`**:
   every countable partially ordered set admits a strictly order-preserving map into `ℚ`
   (`exists_strictOrderHom_rat`, together with `monotone_of_strictOrder_rat` and
   `exists_strictOrderHom_and_monotone_rat`), proved uniformly for empty, finite, and countably
   infinite posets by strong recursion along an injection into `ℕ`.
3. **Positive `d`-th roots and rational powers in real closed ordered fields**:
   existence and uniqueness of positive `d`-th roots (`existsUnique_pos_nthRoot`, `posNthRoot`),
   the rational power operation `rcRatPow`, algebraic laws (`rcRatPow_add`, `rcRatPow_neg`,
   `rcRatPow_sub`, `rcRatPow_strictMono`), and non-Archimedean asymptotic scaling for infinitely
   large bases (`isInfinitelyLarge_rcRatPow_of_pos`, `isInfinitesimal_rcRatPow_of_neg`,
   `asympLt_rcRatPow_of_lt`).

## Main declarations

- `IsPosetChain`, `IsWeakPosetChain`, `IsPosetChain.snoc`, `IsPosetChain.cons`,
  `IsWeakPosetChain.exists_isPosetChain`
- `posetHeight`, `posetHeight_eq_sSup`, `posetChainLengths_nonempty`, `posetChainLengths_bddAbove`,
  `posetChainLengths_finite`, `exists_isPosetChain_posetHeight`, `posetHeight_eq_zero_iff_isMin`,
  `posetHeight_strictMono`, `posetHeight_mono`
- `exists_strictOrderHom_rat`, `monotone_of_strictOrder_rat`,
  `exists_strictOrderHom_and_monotone_rat`
- `existsUnique_pos_nthRoot`, `posNthRoot`, `rcRatPow`, `rcRatPow_pos`, `rcRatPow_zero`,
  `rcRatPow_one`, `rcRatPow_natCast`, `rcRatPow_intCast`, `rcRatPow_add`, `rcRatPow_neg`,
  `rcRatPow_sub`, `rcRatPow_strictMono`
- `isInfinitelyLarge_rcRatPow_of_pos`, `isInfinitesimal_rcRatPow_of_neg`, `asympLt_rcRatPow_of_lt`

## Source correspondence

- `main.tex` (`arXiv:2406.17344`, Section 3.3, lines 786–892):
  - Lines 788–795 (poset chains and finite poset height `h(a)`): `IsPosetChain`,
    `IsWeakPosetChain`, `posetHeight`, `exists_isPosetChain_posetHeight`,
    `posetHeight_eq_zero_iff_isMin`, `posetHeight_strictMono`.
  - Lines 864–877 (`\label{lemma:mappingDinf}`, strict order-preserving map `h_∞ : A → ℚ` on a
    countable poset): `exists_strictOrderHom_rat`, `exists_strictOrderHom_and_monotone_rat`.
  - Line 890 (rational powers in real closed non-Archimedean ordered fields):
    `existsUnique_pos_nthRoot`, `posNthRoot`, `rcRatPow`, `isInfinitelyLarge_rcRatPow_of_pos`,
    `isInfinitesimal_rcRatPow_of_neg`, `asympLt_rcRatPow_of_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_17344

open Polynomial

/-! ### Poset chains and height on finite partially ordered sets -/

section PosetChains

variable {A : Type*} [PartialOrder A]

/-- A strict poset chain of length `n` from `a` to `b` is a strictly increasing tuple
`γ : Fin (n + 1) → A` with `γ 0 = a` and `γ (Fin.last n) = b`. -/
def IsPosetChain (a b : A) {n : ℕ} (γ : Fin (n + 1) → A) : Prop :=
  γ 0 = a ∧ γ (Fin.last n) = b ∧ StrictMono γ

theorem isPosetChain_def (a b : A) {n : ℕ} (γ : Fin (n + 1) → A) :
    IsPosetChain a b γ = (γ 0 = a ∧ γ (Fin.last n) = b ∧ StrictMono γ) := by rfl

@[simp, grind =]
theorem isPosetChain_iff {a b : A} {n : ℕ} {γ : Fin (n + 1) → A} :
    IsPosetChain a b γ ↔ γ 0 = a ∧ γ (Fin.last n) = b ∧ StrictMono γ := by rfl

/-- Starting endpoint of a strict poset chain. -/
theorem IsPosetChain.first {a b : A} {n : ℕ} {γ : Fin (n + 1) → A} (hγ : IsPosetChain a b γ) :
    γ 0 = a := hγ.1

/-- Ending endpoint of a strict poset chain. -/
theorem IsPosetChain.last {a b : A} {n : ℕ} {γ : Fin (n + 1) → A} (hγ : IsPosetChain a b γ) :
    γ (Fin.last n) = b := hγ.2.1

/-- Strict monotonicity of a strict poset chain. -/
theorem IsPosetChain.strictMono {a b : A} {n : ℕ} {γ : Fin (n + 1) → A}
    (hγ : IsPosetChain a b γ) : StrictMono γ := hγ.2.2

/-- The endpoints of any strict poset chain satisfy `a ≤ b`. -/
theorem IsPosetChain.le {a b : A} {n : ℕ} {γ : Fin (n + 1) → A} (hγ : IsPosetChain a b γ) :
    a ≤ b := by
  rw [← hγ.first, ← hγ.last]
  exact hγ.strictMono.monotone (Fin.zero_le _)

/-- A strict poset chain of positive length `n > 0` witnesses `a < b`. -/
theorem IsPosetChain.lt_of_pos {a b : A} {n : ℕ} {γ : Fin (n + 1) → A}
    (hγ : IsPosetChain a b γ) (hn : 0 < n) : a < b := by
  rw [← hγ.first, ← hγ.last]
  exact hγ.strictMono (Fin.lt_def.mpr hn)

/-- The constant tuple of length `0` is a strict poset chain from `a` to `a`. -/
theorem isPosetChain_const (a : A) : IsPosetChain a a (fun _ : Fin 1 ↦ a) :=
  ⟨rfl, rfl, fun i j hij ↦ by have := Fin.lt_def.mp hij; omega⟩

/-- Appending `b` to a strict chain ending at `a` when `a < b` yields a strict chain of length
`n + 1` ending at `b`. -/
theorem IsPosetChain.snoc {x a b : A} {n : ℕ} {γ : Fin (n + 1) → A}
    (hγ : IsPosetChain x a γ) (hab : a < b) :
    IsPosetChain x b (Fin.snoc γ b) := by
  refine ⟨by simp [hγ.first], by simp, fun i j hij ↦ ?_⟩
  induction i using Fin.lastCases with
  | last => exact absurd hij (not_lt_of_ge (Fin.le_last j))
  | cast i' =>
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact (hγ.strictMono.monotone (Fin.le_last i')).trans_lt (hγ.last.symm ▸ hab)
    | cast j' =>
      simp only [Fin.snoc_castSucc]
      exact hγ.strictMono (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- Prepending `y` to a strict chain starting at `x` when `y < x` yields a strict chain of length
`n + 1` starting at `y`. -/
theorem IsPosetChain.cons {y x a : A} {n : ℕ} {γ : Fin (n + 1) → A}
    (hyx : y < x) (hγ : IsPosetChain x a γ) :
    IsPosetChain y a (Fin.cons y γ) := by
  have hlast : (Fin.cons y γ : Fin (n + 2) → A) (Fin.last (n + 1)) = a := by
    rw [← Fin.succ_last, Fin.cons_succ]
    exact hγ.last
  refine ⟨by simp, hlast, fun i j hij ↦ ?_⟩
  induction j using Fin.cases with
  | zero => exact absurd hij (Fin.not_lt_zero i)
  | succ j' =>
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact (hyx.trans_eq hγ.first.symm).trans_le (hγ.strictMono.monotone (Fin.zero_le j'))
    | succ i' =>
      simp only [Fin.cons_succ]
      exact hγ.strictMono (Fin.succ_lt_succ_iff.mp hij)

/-- A weak poset chain of length `n` from `a` to `b` is a monotone tuple `γ : Fin (n + 1) → A`
with `γ 0 = a` and `γ (Fin.last n) = b`. -/
def IsWeakPosetChain (a b : A) {n : ℕ} (γ : Fin (n + 1) → A) : Prop :=
  γ 0 = a ∧ γ (Fin.last n) = b ∧ Monotone γ

theorem isWeakPosetChain_def (a b : A) {n : ℕ} (γ : Fin (n + 1) → A) :
    IsWeakPosetChain a b γ = (γ 0 = a ∧ γ (Fin.last n) = b ∧ Monotone γ) := by rfl

@[simp, grind =]
theorem isWeakPosetChain_iff {a b : A} {n : ℕ} {γ : Fin (n + 1) → A} :
    IsWeakPosetChain a b γ ↔ γ 0 = a ∧ γ (Fin.last n) = b ∧ Monotone γ := by rfl

/-- Every strict poset chain is a weak poset chain. -/
theorem IsPosetChain.isWeakPosetChain {a b : A} {n : ℕ} {γ : Fin (n + 1) → A}
    (hγ : IsPosetChain a b γ) : IsWeakPosetChain a b γ :=
  ⟨hγ.first, hγ.last, hγ.strictMono.monotone⟩

/-- Every weak poset chain from `a` to `b` of length `n` contracts (by removing repeated adjacent
elements) to a strict poset chain from `a` to `b` of length at most `n`. -/
theorem IsWeakPosetChain.exists_isPosetChain {a b : A} {n : ℕ} {γ : Fin (n + 1) → A}
    (hγ : IsWeakPosetChain a b γ) :
    ∃ m ≤ n, ∃ δ : Fin (m + 1) → A, IsPosetChain a b δ := by
  induction n generalizing b with
  | zero =>
    refine ⟨0, le_rfl, γ, hγ.1, hγ.2.1, fun i j hij ↦ by have := Fin.lt_def.mp hij; omega⟩
  | succ n ih =>
    let γ' : Fin (n + 1) → A := γ ∘ Fin.castSucc
    let c : A := γ' (Fin.last n)
    have hγ' : IsWeakPosetChain a c γ' :=
      ⟨hγ.1, rfl, hγ.2.2.comp (Fin.strictMono_castSucc.monotone)⟩
    obtain ⟨m, hmn, δ, hδ⟩ := ih hγ'
    have hcb : c ≤ b := hγ.2.1 ▸ hγ.2.2 (Fin.le_last (Fin.castSucc (Fin.last n)))
    rcases hcb.eq_or_lt with rfl | hlt
    · exact ⟨m, hmn.trans (Nat.le_succ n), δ, hδ⟩
    · exact ⟨m + 1, Nat.succ_le_succ hmn, Fin.snoc δ b, hδ.snoc hlt⟩

/-- The set of lengths of strict poset chains ending at `a` is always nonempty (`0` is attained by
the constant chain at `a`). -/
theorem posetChainLengths_nonempty (a : A) :
    {n : ℕ | ∃ (x : A) (γ : Fin (n + 1) → A), IsPosetChain x a γ}.Nonempty :=
  ⟨0, a, fun _ ↦ a, isPosetChain_const a⟩

/-- In a finite poset `A`, any strict poset chain of length `n` satisfies `n + 1 ≤ Nat.card A`. -/
theorem IsPosetChain.length_add_one_le_card [Finite A] {x a : A} {n : ℕ} {γ : Fin (n + 1) → A}
    (hγ : IsPosetChain x a γ) : n + 1 ≤ Nat.card A := by
  simpa using Nat.card_le_card_of_injective γ hγ.strictMono.injective

/-- In a finite poset `A`, the set of strict chain lengths ending at `a` is bounded above by
`Nat.card A`. -/
theorem posetChainLengths_bddAbove [Finite A] (a : A) :
    BddAbove {n : ℕ | ∃ (x : A) (γ : Fin (n + 1) → A), IsPosetChain x a γ} :=
  ⟨Nat.card A, fun _ ⟨_, _, hγ⟩ ↦ (Nat.le_succ _).trans hγ.length_add_one_le_card⟩

/-- In a finite poset `A`, the set of strict chain lengths ending at `a` is finite. -/
theorem posetChainLengths_finite [Finite A] (a : A) :
    {n : ℕ | ∃ (x : A) (γ : Fin (n + 1) → A), IsPosetChain x a γ}.Finite :=
  (Set.finite_le_nat (Nat.card A)).subset fun _ ⟨_, _, hγ⟩ ↦
    (Nat.le_succ _).trans hγ.length_add_one_le_card

/-- The height `h(a)` of an element `a` in a finite poset `A`, equal to the supremum of the
lengths of strict chains in `A` ending at `a`. -/
noncomputable def posetHeight [Finite A] (a : A) : ℕ :=
  (posetChainLengths_finite a).toFinset.sup id

theorem posetHeight_def [Finite A] (a : A) :
    posetHeight a = (posetChainLengths_finite a).toFinset.sup id := by rfl

/-- The height `posetHeight a` coincides with the supremum `sSup` of lengths of strict chains in
`A` ending at `a`. -/
theorem posetHeight_eq_sSup [Finite A] (a : A) :
    posetHeight a = sSup {n : ℕ | ∃ (x : A) (γ : Fin (n + 1) → A), IsPosetChain x a γ} := by
  rw [posetHeight_def]
  refine le_antisymm
    (Finset.sup_le fun n hn ↦
      le_csSup (posetChainLengths_bddAbove a) ((posetChainLengths_finite a).mem_toFinset.mp hn))
    (csSup_le (posetChainLengths_nonempty a) fun n hn ↦
      Finset.le_sup (f := id) ((posetChainLengths_finite a).mem_toFinset.mpr hn))

/-- Every strict poset chain ending at `a` has length at most `posetHeight a`. -/
theorem le_posetHeight_of_isPosetChain [Finite A] {x a : A} {n : ℕ} {γ : Fin (n + 1) → A}
    (hγ : IsPosetChain x a γ) : n ≤ posetHeight a := by
  rw [posetHeight_eq_sSup]
  exact le_csSup (posetChainLengths_bddAbove a) ⟨x, γ, hγ⟩

/-- In a finite poset `A`, `posetHeight a` is attained by a strict chain starting at a minimal
element `x` of `A` and ending at `a`. -/
theorem exists_isPosetChain_posetHeight [Finite A] (a : A) :
    ∃ (x : A) (γ : Fin (posetHeight a + 1) → A), IsMin x ∧ IsPosetChain x a γ := by
  have hmem : posetHeight a ∈ {n : ℕ | ∃ (x : A) (γ : Fin (n + 1) → A), IsPosetChain x a γ} := by
    rw [posetHeight_eq_sSup]
    exact Nat.sSup_mem (posetChainLengths_nonempty a) (posetChainLengths_bddAbove a)
  obtain ⟨x, γ, hγ⟩ := hmem
  refine ⟨x, γ, ?_, hγ⟩
  by_contra hnotMin
  obtain ⟨y, hyx⟩ := not_isMin_iff.mp hnotMin
  have hle := le_posetHeight_of_isPosetChain (hγ.cons hyx)
  omega

/-- An element `a` of a finite poset has height `0` if and only if `a` is minimal in `A`. -/
theorem posetHeight_eq_zero_iff_isMin [Finite A] {a : A} :
    posetHeight a = 0 ↔ IsMin a := by
  refine ⟨fun h0 ↦ ?_, fun hmin ↦ ?_⟩
  · by_contra hnotMin
    obtain ⟨y, hya⟩ := not_isMin_iff.mp hnotMin
    have h1 := le_posetHeight_of_isPosetChain ((isPosetChain_const a).cons hya)
    omega
  · obtain ⟨x, γ, _, hγ⟩ := exists_isPosetChain_posetHeight a
    have hxa : x = a := le_antisymm hγ.le (hmin hγ.le)
    by_contra hne
    have hlt : x < a := hγ.lt_of_pos (Nat.pos_of_ne_zero hne)
    exact hlt.ne hxa

/-- In a finite poset `A`, `posetHeight` is strictly order-preserving: `a < b` implies
`posetHeight a < posetHeight b`. -/
theorem posetHeight_strictMono [Finite A] {a b : A} (hab : a < b) :
    posetHeight a < posetHeight b := by
  obtain ⟨x, γ, _, hγ⟩ := exists_isPosetChain_posetHeight a
  exact Nat.lt_of_succ_le (le_posetHeight_of_isPosetChain (hγ.snoc hab))

/-- In a finite poset `A`, `posetHeight` is monotone: `a ≤ b` implies
`posetHeight a ≤ posetHeight b`. -/
theorem posetHeight_mono [Finite A] {a b : A} (hab : a ≤ b) :
    posetHeight a ≤ posetHeight b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (posetHeight_strictMono hlt).le

end PosetChains

/-! ### Strict order-preserving embeddings of countable posets into `ℚ` -/

section CountablePosetRatEmbedding

/-- Chooses a rational number strictly above every element of `L` and strictly below every element
of `R` whenever `∀ l ∈ L, ∀ r ∈ R, l < r`. -/
private def ratBetweenFinsets (L R : Finset ℚ) : ℚ :=
  if hL : L.Nonempty then
    if hR : R.Nonempty then (L.max' hL + R.min' hR) / 2
    else L.max' hL + 1
  else
    if hR : R.Nonempty then R.min' hR - 1
    else 0

private lemma lt_ratBetweenFinsets {L R : Finset ℚ} (hsep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    {l : ℚ} (hl : l ∈ L) : l < ratBetweenFinsets L R := by
  have hL : L.Nonempty := ⟨l, hl⟩
  have hmax : l ≤ L.max' hL := L.le_max' l hl
  simp only [ratBetweenFinsets, hL, ↓reduceDIte]
  split_ifs with hR
  · have hlt : L.max' hL < R.min' hR := hsep _ (L.max'_mem hL) _ (R.min'_mem hR)
    linarith
  · linarith

private lemma ratBetweenFinsets_lt {L R : Finset ℚ} (hsep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    {r : ℚ} (hr : r ∈ R) : ratBetweenFinsets L R < r := by
  have hR : R.Nonempty := ⟨r, hr⟩
  have hmin : R.min' hR ≤ r := R.min'_le r hr
  simp only [ratBetweenFinsets, hR, ↓reduceDIte]
  split_ifs with hL
  · have hlt : L.max' hL < R.min' hR := hsep _ (L.max'_mem hL) _ (R.min'_mem hR)
    linarith
  · linarith

private noncomputable def posetRatStep {A : Type*} [PartialOrder A] (enc : A → ℕ)
    (n : ℕ) (f : ∀ m, m < n → ℚ) : ℚ := by
  classical
  exact if hex : ∃ a : A, enc a = n then
    let a := hex.choose
    let L : Finset ℚ :=
      (Finset.univ.filter fun i : Fin n ↦ ∃ b : A, enc b = i.1 ∧ b < a).image
        fun i ↦ f i.1 i.2
    let R : Finset ℚ :=
      (Finset.univ.filter fun i : Fin n ↦ ∃ b : A, enc b = i.1 ∧ a < b).image
        fun i ↦ f i.1 i.2
    ratBetweenFinsets L R
  else 0

private noncomputable def posetRatSeq {A : Type*} [PartialOrder A] (enc : A → ℕ) (n : ℕ) : ℚ :=
  WellFounded.fix Nat.lt_wfRel.wf (posetRatStep enc) n

private lemma posetRatSeq_eq {A : Type*} [PartialOrder A] (enc : A → ℕ) (n : ℕ) :
    posetRatSeq enc n = posetRatStep enc n (fun m _ ↦ posetRatSeq enc m) :=
  WellFounded.fix_eq Nat.lt_wfRel.wf (posetRatStep enc) n

private lemma posetRatSeq_lt_of_lt_bound {A : Type*} [PartialOrder A] {enc : A → ℕ}
    (henc : Function.Injective enc) :
    ∀ (N : ℕ) ⦃m₁ m₂ : ℕ⦄, m₁ < N → m₂ < N →
      ∀ ⦃b₁ b₂ : A⦄, enc b₁ = m₁ → enc b₂ = m₂ → b₁ < b₂ →
        posetRatSeq enc m₁ < posetRatSeq enc m₂ := by
  classical
  intro N
  induction N with
  | zero => intro m₁ _ hm₁; omega
  | succ N ih =>
    intro m₁ m₂ hm₁ hm₂ b₁ b₂ hb₁ hb₂ hlt
    have hne : m₁ ≠ m₂ := fun h ↦ hlt.ne (henc (hb₁.trans (h.trans hb₂.symm)))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm₁ with hm₁N | hm₁_eq
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hm₂ with hm₂N | hm₂_eq
      · exact ih hm₁N hm₂N hb₁ hb₂ hlt
      · subst hm₂_eq
        have hex : ∃ a : A, enc a = m₂ := ⟨b₂, hb₂⟩
        have ha_eq : hex.choose = b₂ := henc (hex.choose_spec.trans hb₂.symm)
        rw [posetRatSeq_eq enc m₂]
        simp only [posetRatStep, hex, ↓reduceDIte]
        apply lt_ratBetweenFinsets
        · rintro l hl r hr
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
          obtain ⟨c₁, hc₁, hc₁a⟩ := (Finset.mem_filter.mp hi).2
          obtain ⟨c₂, hc₂, hac₂⟩ := (Finset.mem_filter.mp hj).2
          exact ih i.2 j.2 hc₁ hc₂ (hc₁a.trans hac₂)
        · refine Finset.mem_image.mpr ⟨⟨m₁, hm₁N⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            rfl⟩
          exact ⟨b₁, hb₁, ha_eq.symm ▸ hlt⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hm₂ with hm₂N | hm₂_eq
      · subst hm₁_eq
        have hex : ∃ a : A, enc a = m₁ := ⟨b₁, hb₁⟩
        have ha_eq : hex.choose = b₁ := henc (hex.choose_spec.trans hb₁.symm)
        rw [posetRatSeq_eq enc m₁]
        simp only [posetRatStep, hex, ↓reduceDIte]
        apply ratBetweenFinsets_lt
        · rintro l hl r hr
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
          obtain ⟨c₁, hc₁, hc₁a⟩ := (Finset.mem_filter.mp hi).2
          obtain ⟨c₂, hc₂, hac₂⟩ := (Finset.mem_filter.mp hj).2
          exact ih i.2 j.2 hc₁ hc₂ (hc₁a.trans hac₂)
        · refine Finset.mem_image.mpr ⟨⟨m₂, hm₂N⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            rfl⟩
          exact ⟨b₂, hb₂, ha_eq.symm ▸ hlt⟩
      · exact absurd (hm₁_eq.trans hm₂_eq.symm) hne

/-- Every countable partially ordered set `A` admits a strictly order-preserving map `h : A → ℚ`,
i.e., `a < b → h a < h b` for all `a, b : A`. -/
theorem exists_strictOrderHom_rat (A : Type*) [PartialOrder A] [Countable A] :
    ∃ h : A → ℚ, ∀ ⦃a b : A⦄, a < b → h a < h b := by
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat A
  refine ⟨fun a ↦ posetRatSeq enc (enc a), fun a b hab ↦ ?_⟩
  exact posetRatSeq_lt_of_lt_bound henc (max (enc a) (enc b) + 1)
    (Nat.lt_succ_of_le (le_max_left _ _))
    (Nat.lt_succ_of_le (le_max_right _ _)) rfl rfl hab

/-- Any strictly order-preserving map `h : A → ℚ` on a partial order `A` is monotone
(`a ≤ b → h a ≤ h b`). -/
theorem monotone_of_strictOrder_rat {A : Type*} [PartialOrder A] {h : A → ℚ}
    (hh : ∀ ⦃a b : A⦄, a < b → h a < h b) : Monotone h := by
  intro a b hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (hh hlt).le

/-- Every countable partially ordered set `A` admits a map `h : A → ℚ` that is both strictly
order-preserving (`a < b → h a < h b`) and monotone (`a ≤ b → h a ≤ h b`). -/
theorem exists_strictOrderHom_and_monotone_rat (A : Type*) [PartialOrder A] [Countable A] :
    ∃ h : A → ℚ, (∀ ⦃a b : A⦄, a < b → h a < h b) ∧ Monotone h := by
  obtain ⟨h, hh⟩ := exists_strictOrderHom_rat A
  exact ⟨h, hh, monotone_of_strictOrder_rat hh⟩

end CountablePosetRatEmbedding

/-! ### Positive `d`-th roots and rational powers in real closed ordered fields -/

section RealClosedRationalPowers

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- In a real closed ordered field `K`, every positive element `x > 0` admits a unique positive
`d`-th root `y > 0` with `y ^ d = x` for every `d > 0`. -/
theorem existsUnique_pos_nthRoot {x : K} (hx : 0 < x) {d : ℕ} (hd : 0 < d) :
    ∃! y : K, 0 < y ∧ y ^ d = x := by
  have hivt : ∀ (p : K[X]) {a b : K}, a < b → p.eval a < 0 → 0 < p.eval b →
      ∃ c ∈ Set.Ioo a b, p.eval c = 0 :=
    ((IsRealClosed.ordered_tfae K).out 1 4).mp ‹IsRealClosed K›
  have h1x : (1 : K) < 1 + x := by linarith
  have hp0 : (X ^ d - C x).eval (0 : K) < 0 := by
    simp [zero_pow hd.ne', hx]
  have hp1 : 0 < (X ^ d - C x).eval (1 + x) := by
    have hpow : 1 + x ≤ (1 + x) ^ d := by
      simpa using pow_le_pow_right₀ h1x.le hd
    simp only [eval_sub, eval_pow, eval_X, eval_C]
    linarith
  obtain ⟨y, hyIoo, hy0⟩ := hivt (X ^ d - C x) (by linarith : (0 : K) < 1 + x) hp0 hp1
  have hy_pow : y ^ d = x := sub_eq_zero.mp (by simpa using hy0)
  refine ⟨y, ⟨hyIoo.1, hy_pow⟩, fun z ⟨hz_pos, hz_pow⟩ ↦ ?_⟩
  rcases lt_trichotomy z y with hlt | rfl | hgt
  · exact absurd (hz_pow.trans hy_pow.symm) (pow_lt_pow_left₀ hlt hz_pos.le hd.ne').ne
  · rfl
  · exact absurd (hy_pow.trans hz_pow.symm) (pow_lt_pow_left₀ hgt hyIoo.1.le hd.ne').ne

/-- The unique positive `d`-th root of `x > 0` in a real closed ordered field `K` when `d > 0`
(defaulting to `1` when `d = 0` and `0` when `x ≤ 0`). -/
noncomputable def posNthRoot (x : K) (d : ℕ) : K :=
  if hx : 0 < x then
    if hd : 0 < d then (existsUnique_pos_nthRoot hx hd).choose else 1
  else 0

theorem posNthRoot_def (x : K) (d : ℕ) :
    posNthRoot x d =
      if hx : 0 < x then
        if hd : 0 < d then (existsUnique_pos_nthRoot hx hd).choose else 1
      else 0 := by rfl

/-- `posNthRoot x d` is positive for `0 < x` and `0 < d`. -/
theorem posNthRoot_pos {x : K} (hx : 0 < x) {d : ℕ} (hd : 0 < d) :
    0 < posNthRoot x d := by
  simp only [posNthRoot_def, hx, hd, ↓reduceDIte]
  exact (existsUnique_pos_nthRoot hx hd).choose_spec.1.1

/-- `(posNthRoot x d) ^ d = x` for `0 < x` and `0 < d`. -/
theorem posNthRoot_pow {x : K} (hx : 0 < x) {d : ℕ} (hd : 0 < d) :
    (posNthRoot x d) ^ d = x := by
  simp only [posNthRoot_def, hx, hd, ↓reduceDIte]
  exact (existsUnique_pos_nthRoot hx hd).choose_spec.1.2

/-- Uniqueness of `posNthRoot x d`: any `y > 0` with `y ^ d = x` equals `posNthRoot x d`. -/
theorem posNthRoot_unique {x y : K} (hx : 0 < x) {d : ℕ} (hd : 0 < d)
    (hy : 0 < y) (hyp : y ^ d = x) : y = posNthRoot x d := by
  simp only [posNthRoot_def, hx, hd, ↓reduceDIte]
  exact (existsUnique_pos_nthRoot hx hd).choose_spec.2 y ⟨hy, hyp⟩

/-- The `1`-st positive root of `x > 0` is `x`. -/
@[simp]
theorem posNthRoot_one_right {x : K} (hx : 0 < x) : posNthRoot x 1 = x :=
  (posNthRoot_unique hx one_pos hx (pow_one x)).symm

private lemma posNthRoot_mul_pow {x : K} (hx : 0 < x) {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    (posNthRoot x (d * k)) ^ k = posNthRoot x d := by
  have hdk : 0 < d * k := mul_pos hd hk
  refine posNthRoot_unique hx hd (pow_pos (posNthRoot_pos hx hdk) k) ?_
  rw [← pow_mul, Nat.mul_comm k d, posNthRoot_pow hx hdk]

/-- Rational power `x ^ q` in a real closed ordered field `K`, defined as
`(posNthRoot x q.den) ^ q.num` for `0 < x` and `0` for `x ≤ 0`. -/
noncomputable def rcRatPow (x : K) (q : ℚ) : K :=
  if 0 < x then (posNthRoot x q.den) ^ q.num else 0

theorem rcRatPow_def (x : K) (q : ℚ) :
    rcRatPow x q = if 0 < x then (posNthRoot x q.den) ^ q.num else 0 := by rfl

/-- Unfolding `rcRatPow x q` for `0 < x`. -/
theorem rcRatPow_of_pos {x : K} (hx : 0 < x) (q : ℚ) :
    rcRatPow x q = (posNthRoot x q.den) ^ q.num := by simp [rcRatPow_def, hx]

/-- For `x ≤ 0`, `rcRatPow x q = 0`. -/
theorem rcRatPow_of_nonpos {x : K} (hx : x ≤ 0) (q : ℚ) :
    rcRatPow x q = 0 := by simp [rcRatPow_def, not_lt.mpr hx]

/-- Representation of `rcRatPow x (m / d)` over any positive denominator `d > 0`, independent of
reduced form. -/
private lemma rcRatPow_div_int_nat {x : K} (hx : 0 < x) (m : ℤ) {d : ℕ} (hd : 0 < d) :
    rcRatPow x ((m : ℚ) / (d : ℚ)) = (posNthRoot x d) ^ m := by
  set q : ℚ := (m : ℚ) / (d : ℚ)
  have hqd : (q.num : ℚ) / (q.den : ℚ) = (m : ℚ) / (d : ℚ) := Rat.num_div_den q
  have hdenQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hcrossQ : (q.num : ℚ) * (d : ℚ) = (m : ℚ) * (q.den : ℚ) :=
    (div_eq_div_iff hdenQ hdQ).mp hqd
  have hcross : q.num * (d : ℤ) = m * (q.den : ℤ) := by exact_mod_cast hcrossQ
  let u : K := posNthRoot x (q.den * d)
  have hu1 : posNthRoot x q.den = u ^ d := (posNthRoot_mul_pow hx q.den_pos hd).symm
  have hu2 : posNthRoot x d = u ^ q.den := by
    have h := (posNthRoot_mul_pow hx hd q.den_pos).symm
    rwa [Nat.mul_comm d q.den] at h
  rw [rcRatPow_of_pos hx q, hu1, hu2, ← zpow_natCast u d, ← zpow_natCast u q.den,
    ← zpow_mul, ← zpow_mul]
  exact congrArg (u ^ ·) (by linarith)

/-- Rational powers of a positive element `x > 0` are strictly positive. -/
theorem rcRatPow_pos {x : K} (hx : 0 < x) (q : ℚ) : 0 < rcRatPow x q := by
  rw [rcRatPow_of_pos hx]
  exact zpow_pos (posNthRoot_pos hx q.den_pos) q.num

/-- Rational powers of a positive element `x > 0` are nonzero. -/
theorem rcRatPow_ne_zero {x : K} (hx : 0 < x) (q : ℚ) : rcRatPow x q ≠ 0 :=
  (rcRatPow_pos hx q).ne'

/-- `x ^ (0 : ℚ) = 1` for `0 < x`. -/
@[simp]
theorem rcRatPow_zero {x : K} (hx : 0 < x) : rcRatPow x 0 = 1 := by
  simp [rcRatPow_of_pos hx]

/-- `x ^ (1 : ℚ) = x` for `0 < x`. -/
@[simp]
theorem rcRatPow_one {x : K} (hx : 0 < x) : rcRatPow x 1 = x := by
  simpa [posNthRoot_one_right hx] using rcRatPow_div_int_nat hx 1 one_pos

/-- Compatibility of `rcRatPow` with natural-number exponents for `0 < x`. -/
theorem rcRatPow_natCast {x : K} (hx : 0 < x) (n : ℕ) : rcRatPow x n = x ^ n := by
  simpa [posNthRoot_one_right hx] using rcRatPow_div_int_nat hx (n : ℤ) one_pos

/-- Compatibility of `rcRatPow` with integer exponents for `0 < x`. -/
theorem rcRatPow_intCast {x : K} (hx : 0 < x) (z : ℤ) : rcRatPow x z = x ^ z := by
  simpa [posNthRoot_one_right hx] using rcRatPow_div_int_nat hx z one_pos

/-- Addition of rational exponents: `x ^ (q₁ + q₂) = x ^ q₁ * x ^ q₂` for `0 < x`. -/
theorem rcRatPow_add {x : K} (hx : 0 < x) (q₁ q₂ : ℚ) :
    rcRatPow x (q₁ + q₂) = rcRatPow x q₁ * rcRatPow x q₂ := by
  let d : ℕ := q₁.den * q₂.den
  have hd : 0 < d := mul_pos q₁.den_pos q₂.den_pos
  have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_pos.ne'
  have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_pos.ne'
  have hq₁ : q₁ = ((q₁.num * q₂.den : ℤ) : ℚ) / (d : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q₁]
    push_cast [d]
    field_simp [hd1, hd2]
  have hq₂ : q₂ = ((q₂.num * q₁.den : ℤ) : ℚ) / (d : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q₂]
    push_cast [d]
    field_simp [hd1, hd2]
  have hq₁₂ : q₁ + q₂ = ((q₁.num * q₂.den + q₂.num * q₁.den : ℤ) : ℚ) / (d : ℚ) := by
    rw [congrArg₂ (· + ·) hq₁ hq₂, ← add_div, Int.cast_add]
  rw [hq₁₂, rcRatPow_div_int_nat hx _ hd, zpow_add₀ (posNthRoot_pos hx hd).ne',
    ← rcRatPow_div_int_nat hx _ hd, ← rcRatPow_div_int_nat hx _ hd, ← hq₁, ← hq₂]

/-- Negation of rational exponents: `x ^ (-q) = (x ^ q)⁻¹` for `0 < x`. -/
theorem rcRatPow_neg {x : K} (hx : 0 < x) (q : ℚ) :
    rcRatPow x (-q) = (rcRatPow x q)⁻¹ := by
  rw [rcRatPow_of_pos hx, rcRatPow_of_pos hx, Rat.neg_den, Rat.neg_num, zpow_neg]

/-- Subtraction of rational exponents: `x ^ (q₁ - q₂) = x ^ q₁ / x ^ q₂` for `0 < x`. -/
theorem rcRatPow_sub {x : K} (hx : 0 < x) (q₁ q₂ : ℚ) :
    rcRatPow x (q₁ - q₂) = rcRatPow x q₁ / rcRatPow x q₂ := by
  rw [sub_eq_add_neg, rcRatPow_add hx, rcRatPow_neg hx, div_eq_mul_inv]

/-- Raising `rcRatPow x q` to a natural power `n` multiplies the exponent by `n`. -/
theorem rcRatPow_mul_natCast {x : K} (hx : 0 < x) (q : ℚ) (n : ℕ) :
    (rcRatPow x q) ^ n = rcRatPow x (q * n) := by
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one, mul_add, mul_one, rcRatPow_add hx]

/-- Raising `rcRatPow x q` to an integer power `z` multiplies the exponent by `z`. -/
theorem rcRatPow_mul_intCast {x : K} (hx : 0 < x) (q : ℚ) (z : ℤ) :
    (rcRatPow x q) ^ z = rcRatPow x (q * z) := by
  cases z with
  | ofNat n =>
    simpa using rcRatPow_mul_natCast hx q n
  | negSucc n =>
    rw [zpow_negSucc, rcRatPow_mul_natCast hx q (n + 1), ← rcRatPow_neg hx]
    congr 1
    push_cast
    ring

/-- For `1 < x` and `0 < q`, `1 < rcRatPow x q`. -/
theorem one_lt_rcRatPow_of_pos {x : K} (hx : 1 < x) {q : ℚ} (hq : 0 < q) :
    1 < rcRatPow x q := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  have hroot : 1 < posNthRoot x q.den := by
    by_contra hle
    push Not at hle
    have hpow : (posNthRoot x q.den) ^ q.den ≤ 1 :=
      pow_le_one₀ (posNthRoot_pos hx0 q.den_pos).le hle
    rw [posNthRoot_pow hx0 q.den_pos] at hpow
    exact hx.not_ge hpow
  rw [rcRatPow_of_pos hx0]
  exact one_lt_zpow₀ hroot hnum

/-- Strict monotonicity of `q ↦ rcRatPow x q` for `1 < x`. -/
theorem rcRatPow_strictMono {x : K} (hx : 1 < x) {q₁ q₂ : ℚ} (hq : q₁ < q₂) :
    rcRatPow x q₁ < rcRatPow x q₂ := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have h1 : 1 < rcRatPow x (q₂ - q₁) := one_lt_rcRatPow_of_pos hx (sub_pos.mpr hq)
  calc rcRatPow x q₁ = 1 * rcRatPow x q₁ := (one_mul _).symm
    _ < rcRatPow x (q₂ - q₁) * rcRatPow x q₁ :=
      mul_lt_mul_of_pos_right h1 (rcRatPow_pos hx0 q₁)
    _ = rcRatPow x q₂ := by rw [← rcRatPow_add hx0, sub_add_cancel]

/-- Monotonicity of `q ↦ rcRatPow x q` for `1 ≤ x`. -/
theorem rcRatPow_mono {x : K} (hx : 1 ≤ x) {q₁ q₂ : ℚ} (hq : q₁ ≤ q₂) :
    rcRatPow x q₁ ≤ rcRatPow x q₂ := by
  rcases hq.eq_or_lt with rfl | hq_lt
  · exact le_rfl
  · rcases hx.eq_or_lt with rfl | hx_lt
    · have hroot1 : ∀ d : ℕ, 0 < d → posNthRoot (1 : K) d = 1 :=
        fun d hd ↦ (posNthRoot_unique one_pos hd one_pos (one_pow d)).symm
      simp [rcRatPow_of_pos one_pos, hroot1 _ q₁.den_pos, hroot1 _ q₂.den_pos]
    · exact (rcRatPow_strictMono hx_lt hq_lt).le

/-- Positive rational powers of a positive infinitely large element are infinitely large. -/
theorem isInfinitelyLarge_rcRatPow_of_pos {x : K} (hx : 0 < x) (hL : IsInfinitelyLarge x)
    {q : ℚ} (hq : 0 < q) : IsInfinitelyLarge (rcRatPow x q) := by
  have hLx := isInfinitelyLarge_iff.mp hL
  have hx1 : 1 < x := by simpa [abs_of_pos hx] using hLx 1
  have hy_pos : 0 < rcRatPow x q := rcRatPow_pos hx q
  rw [isInfinitelyLarge_iff]
  intro n
  rw [abs_of_pos hy_pos]
  by_contra hle
  push Not at hle
  have hpow_le : (rcRatPow x q) ^ q.den ≤ ((n ^ q.den : ℕ) : K) := by
    simpa using pow_le_pow_left₀ hy_pos.le hle q.den
  have hq_mul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  have hpow_eq : (rcRatPow x q) ^ q.den = rcRatPow x (q.num : ℚ) := by
    rw [rcRatPow_mul_natCast hx q q.den, hq_mul]
  have hx_le : x ≤ rcRatPow x (q.num : ℚ) := by
    have h1q : (1 : ℚ) ≤ (q.num : ℚ) := by
      exact_mod_cast Int.add_one_le_iff.mpr (Rat.num_pos.mpr hq)
    simpa [rcRatPow_one hx] using rcRatPow_mono hx1.le h1q
  have hbad : x ≤ ((n ^ q.den : ℕ) : K) := hx_le.trans (hpow_eq ▸ hpow_le)
  have hgt : ((n ^ q.den : ℕ) : K) < x := by simpa [abs_of_pos hx] using hLx (n ^ q.den)
  exact hgt.not_ge hbad

/-- Negative rational powers of a positive infinitely large element are infinitesimal. -/
theorem isInfinitesimal_rcRatPow_of_neg {x : K} (hx : 0 < x) (hL : IsInfinitelyLarge x)
    {q : ℚ} (hq : q < 0) : IsInfinitesimal (rcRatPow x q) := by
  rw [isInfinitesimal_iff_isInfinitelyLarge_inv (rcRatPow_ne_zero hx q), ← rcRatPow_neg hx q]
  exact isInfinitelyLarge_rcRatPow_of_pos hx hL (neg_pos.mpr hq)

/-- For a positive infinitely large element `x` and `q₁ < q₂`, `rcRatPow x q₁ ≪ rcRatPow x q₂`. -/
theorem asympLt_rcRatPow_of_lt {x : K} (hx : 0 < x) (hL : IsInfinitelyLarge x)
    {q₁ q₂ : ℚ} (hq : q₁ < q₂) : AsympLt (rcRatPow x q₁) (rcRatPow x q₂) := by
  have hy₁ : 0 < rcRatPow x q₁ := rcRatPow_pos hx q₁
  have hy₂ : 0 < rcRatPow x q₂ := rcRatPow_pos hx q₂
  rw [asympLt_iff_div hy₁ hy₂]
  intro c hc
  have hinf := isInfinitesimal_rcRatPow_of_neg hx hL (sub_neg.mpr hq)
  have hlt := (isInfinitesimal_iff_forall_rat_pos.mp hinf) c hc
  rwa [rcRatPow_sub hx q₁ q₂, abs_of_pos (div_pos hy₁ hy₂)] at hlt

end RealClosedRationalPowers

end Papers.arxiv_2406_17344

end
