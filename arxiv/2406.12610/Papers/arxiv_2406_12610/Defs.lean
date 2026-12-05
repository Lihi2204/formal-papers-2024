module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Cerbai, Anders Claesson, Bruce E.
   Sagan, "Modified difference ascent sequences and Fishburn structures", arXiv:2406.12610,
   https://arxiv.org/abs/2406.12610, DOI: https://doi.org/10.1016/j.disc.2025.114719. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ParkingFunction.InversionSequence
public import PaperLib.Combinatorics.PermutationPattern.TopStatistics
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Set.Lattice.Indexed

/-!
# Preliminaries: Difference Ascent Sequences and the Hat Modification

This module formalizes Section 2 and the opening definitions of Section 3 of Giulio Cerbai,
Anders Claesson, and Bruce E. Sagan, *Modified difference ascent sequences and Fishburn
structures*, `arXiv:2406.12610` (`mda.tex`, lines 840–1226),
under standard Lean axioms.

1-indexed positive-integer sequences $a_1 \dots a_n \in [n]^n$ are represented on `Fin n` via
$a_{i+1} = \alpha(i) + 1$, with endofunctions modeled by `EndSeq n := Fin n → Fin n` and
subdiagonal inversion sequences bridged to `Combinatorics.InversionSequence n`.

## Main declarations

- `EndSeq`, `endToNatSeq`, `invToNatSeq`, `invToEndSeq`, `IsInversionSeq`,
  `inversionSeqEquivEnd`, `prefixSeq`, `initSeq`, `snocSeq`: endofunction sequences,
  inversion-sequence bridges, prefixes, and right-appending operations.
- `IsDAscentAt`, `dAscSet`, `dAscCount`, `IsDAscentSeq`, `isDAscentSeq_mono`, `DAscentSeq`,
  `dAscentSeqSuccEquiv`: $d$-ascent positions, sets, counts, $d$-ascent sequences, monotonicity
  in $d$, and recursive step decomposition.
- `IsDAscentSeq.isInversionSeq`, `DAscentSeq.toInversionSeq`,
  `IsInversionSeq.isDAscentSeq_of_le`, `endSeq_inversion_eq_iUnion_dAscent`,
  `isInversionSeq_iff_exists_isDAscentSeq`, `card_dAscentSeq_of_le`,
  `card_dAscentSeq_add_three`: comparison with inversion sequences and exact cardinalities for
  $n \le d + 2$ and $n = d + 3$.
- `modStep`, `modSteps`, `dAscList`, `dHatSeq`, `liftGe`, `dHatSeq_zero_len`,
  `dHatSeq_snocSeq_zero`, `dHatSeq_snocSeq_succ`, `dHatSeq_last`: the hat modification operator
  $\hat{\phantom{a}}_d$ and its recursive snoc expansion.

## Source correspondence

- `mda.tex`, Section 2 & beginning of Section 3:
  - `\label{chain_dasc}`: `dAscSet_mono`, `dAscCount_mono`, `isDAscentSeq_mono`.
  - `\label{dasc_iff_invseq}`: `IsDAscentSeq.isInversionSeq`, `DAscentSeq.toInversionSeq`,
    `endSeq_inversion_eq_iUnion_dAscent`, `isInversionSeq_iff_exists_isDAscentSeq`.
  - `\label{card_d+3}`: `IsInversionSeq.isDAscentSeq_of_le`, `card_dAscentSeq_of_le`,
    `card_dAscentSeq_add_three`.
  - `\label{notation1}`: `modStep`, `modSteps`, `dAscList`, `dHatSeq`, `liftGe`,
    `dHatSeq_zero_len`, `dHatSeq_snocSeq_zero`, `dHatSeq_snocSeq_succ`, `dHatSeq_last`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_12610

open Combinatorics

/-! ### Endofunctions, inversion sequences, prefixes, and snoc -/

/-- Endofunctions `[n] → [n]` in 0-indexed coordinates `Fin n → Fin n`. -/
abbrev EndSeq (n : ℕ) : Type := Fin n → Fin n

/-- Underlying `ℕ`-valued sequence of an endofunction `α : EndSeq n`. -/
def endToNatSeq {n : ℕ} (α : EndSeq n) : Fin n → ℕ := fun i ↦ (α i : ℕ)
theorem endToNatSeq_def {n : ℕ} (α : EndSeq n) : endToNatSeq α = fun i ↦ (α i : ℕ) := by rfl
@[simp, grind =] theorem endToNatSeq_apply {n : ℕ} (α : EndSeq n) (i : Fin n) :
    endToNatSeq α i = (α i : ℕ) := by rfl
/-- Passing from `EndSeq n` to `Fin n → ℕ` via `endToNatSeq` is injective. -/
theorem endToNatSeq_injective {n : ℕ} : Function.Injective (endToNatSeq (n := n)) :=
  fun _ _ h ↦ funext fun i ↦ Fin.ext (by simpa only [endToNatSeq_apply] using congrFun h i)

/-- Underlying `ℕ`-valued sequence of `α : Combinatorics.InversionSequence n`. -/
def invToNatSeq {n : ℕ} (α : Combinatorics.InversionSequence n) : Fin n → ℕ := fun i ↦ (α i : ℕ)
theorem invToNatSeq_def {n : ℕ} (α : Combinatorics.InversionSequence n) :
    invToNatSeq α = fun i ↦ (α i : ℕ) := by rfl
@[simp, grind =] theorem invToNatSeq_apply {n : ℕ} (α : Combinatorics.InversionSequence n)
    (i : Fin n) : invToNatSeq α i = (α i : ℕ) := by rfl
/-- Passing from `InversionSequence n` to `Fin n → ℕ` via `invToNatSeq` is injective. -/
theorem invToNatSeq_injective {n : ℕ} : Function.Injective (invToNatSeq (n := n)) :=
  fun _ _ h ↦ funext fun i ↦ Fin.ext (by simpa only [invToNatSeq_apply] using congrFun h i)

/-- Canonical embedding of `Combinatorics.InversionSequence n` into `EndSeq n`. -/
def invToEndSeq {n : ℕ} (α : Combinatorics.InversionSequence n) : EndSeq n :=
  fun i ↦ ⟨(α i : ℕ), Nat.lt_of_le_of_lt (α.val_le_coe i) i.isLt⟩
theorem invToEndSeq_def {n : ℕ} (α : Combinatorics.InversionSequence n) :
    invToEndSeq α = fun i ↦ ⟨(α i : ℕ), Nat.lt_of_le_of_lt (α.val_le_coe i) i.isLt⟩ := by rfl
@[simp, grind =] theorem val_invToEndSeq_apply {n : ℕ} (α : Combinatorics.InversionSequence n)
    (i : Fin n) : (invToEndSeq α i : ℕ) = (α i : ℕ) := by rfl
@[simp, grind =] theorem endToNatSeq_invToEndSeq {n : ℕ}
    (α : Combinatorics.InversionSequence n) : endToNatSeq (invToEndSeq α) = invToNatSeq α := by rfl
/-- `invToEndSeq` is injective. -/
theorem invToEndSeq_injective {n : ℕ} : Function.Injective (invToEndSeq (n := n)) :=
  fun _ _ h ↦ funext fun i ↦ Fin.ext (by
    simpa only [val_invToEndSeq_apply] using congrArg (fun f : EndSeq n ↦ (f i : ℕ)) h)

/-- Predicate stating that `α : Fin n → ℕ` is a subdiagonal (inversion) sequence (`α i ≤ i`). -/
def IsInversionSeq {n : ℕ} (α : Fin n → ℕ) : Prop := ∀ i : Fin n, α i ≤ i.val
theorem isInversionSeq_def {n : ℕ} (α : Fin n → ℕ) :
    IsInversionSeq α = (∀ i : Fin n, α i ≤ i.val) := by rfl
@[simp, grind =] theorem isInversionSeq_iff {n : ℕ} {α : Fin n → ℕ} :
    IsInversionSeq α ↔ ∀ i : Fin n, α i ≤ i.val := by rfl
/-- Computable decidability of `IsInversionSeq`. -/
instance instDecidablePredIsInversionSeq {n : ℕ} : DecidablePred (IsInversionSeq (n := n)) :=
  fun α ↦ decidable_of_iff (∀ i : Fin n, α i ≤ i.val) isInversionSeq_iff.symm
/-- Every `InversionSequence n` satisfies `IsInversionSeq` via `invToNatSeq`. -/
theorem isInversionSeq_invToNatSeq {n : ℕ} (α : Combinatorics.InversionSequence n) :
    IsInversionSeq (invToNatSeq α) := isInversionSeq_iff.mpr fun i ↦ α.val_le_coe i

/-- Canonical equivalence between `Combinatorics.InversionSequence n` and subdiagonal
endofunctions `{α : EndSeq n // IsInversionSeq (endToNatSeq α)}`. -/
def inversionSeqEquivEnd (n : ℕ) :
    Combinatorics.InversionSequence n ≃ {α : EndSeq n // IsInversionSeq (endToNatSeq α)} where
  toFun α := ⟨invToEndSeq α, by rw [endToNatSeq_invToEndSeq]; exact isInversionSeq_invToNatSeq α⟩
  invFun α :=
    Combinatorics.InversionSequence.ofBound (endToNatSeq α.1) (isInversionSeq_iff.mp α.2)
  left_inv _ := funext fun _ ↦ Fin.ext (by simp)
  right_inv _ := Subtype.ext (funext fun _ ↦ Fin.ext (by simp))
@[simp, grind =] theorem inversionSeqEquivEnd_apply (n : ℕ)
    (α : Combinatorics.InversionSequence n) : (inversionSeqEquivEnd n α).1 = invToEndSeq α := by rfl
@[simp, grind =] theorem inversionSeqEquivEnd_symm_apply (n : ℕ)
    (α : {α : EndSeq n // IsInversionSeq (endToNatSeq α)}) (i : Fin n) :
    ((inversionSeqEquivEnd n).symm α i : ℕ) = (α.1 i : ℕ) := by rfl

/-- Length-`k` prefix of a sequence `α : Fin n → ℕ` for `k ≤ n`. -/
def prefixSeq {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : Fin n → ℕ) : Fin k → ℕ :=
  fun i ↦ α ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩
theorem prefixSeq_def {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : Fin n → ℕ) :
    prefixSeq k hk α = fun i ↦ α ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ := by rfl
@[simp, grind =] theorem prefixSeq_apply {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : Fin n → ℕ)
    (i : Fin k) : prefixSeq k hk α i = α ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ := by rfl
@[simp] theorem prefixSeq_prefixSeq {n k j : ℕ} (hj : j ≤ k) (hk : k ≤ n) (α : Fin n → ℕ) :
    prefixSeq j hj (prefixSeq k hk α) = prefixSeq j (hj.trans hk) α := by rfl
/-- Any prefix of an inversion sequence is an inversion sequence. -/
theorem IsInversionSeq.prefixSeq {n k : ℕ} (hk : k ≤ n) {α : Fin n → ℕ} (h : IsInversionSeq α) :
    IsInversionSeq (prefixSeq k hk α) :=
  isInversionSeq_iff.mpr fun i ↦ by
    simpa only [prefixSeq_apply] using
      isInversionSeq_iff.mp h ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩

/-- Initial length-`n` prefix of `α : Fin (n + 1) → ℕ` obtained by dropping the last entry. -/
def initSeq {n : ℕ} (α : Fin (n + 1) → ℕ) : Fin n → ℕ := fun i ↦ α i.castSucc
theorem initSeq_def {n : ℕ} (α : Fin (n + 1) → ℕ) : initSeq α = fun i ↦ α i.castSucc := by rfl
@[simp, grind =] theorem initSeq_apply {n : ℕ} (α : Fin (n + 1) → ℕ) (i : Fin n) :
    initSeq α i = α i.castSucc := by rfl

/-- Append a final coordinate `a` to `β : Fin n → ℕ`. -/
def snocSeq {n : ℕ} (β : Fin n → ℕ) (a : ℕ) : Fin (n + 1) → ℕ := Fin.snoc β a
theorem snocSeq_def {n : ℕ} (β : Fin n → ℕ) (a : ℕ) : snocSeq β a = Fin.snoc β a := by rfl
@[simp, grind =] theorem snocSeq_castSucc {n : ℕ} (β : Fin n → ℕ) (a : ℕ) (i : Fin n) :
    snocSeq β a i.castSucc = β i := by simp [snocSeq_def]
@[simp, grind =] theorem snocSeq_last {n : ℕ} (β : Fin n → ℕ) (a : ℕ) :
    snocSeq β a (Fin.last n) = a := by simp [snocSeq_def]
@[simp] theorem initSeq_snocSeq {n : ℕ} (β : Fin n → ℕ) (a : ℕ) :
    initSeq (snocSeq β a) = β := funext fun i ↦ by simp
@[simp] theorem snocSeq_initSeq_last {n : ℕ} (α : Fin (n + 1) → ℕ) :
    snocSeq (initSeq α) (α (Fin.last n)) = α :=
  funext (Fin.lastCases (snocSeq_last _ _) (fun i ↦ snocSeq_castSucc _ _ i))
@[simp] theorem prefixSeq_snocSeq_of_le {n k : ℕ} (hk : k ≤ n) (β : Fin n → ℕ) (a : ℕ) :
    prefixSeq k (Nat.le_succ_of_le hk) (snocSeq β a) = prefixSeq k hk β := by
  funext i
  have hidx : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ_of_le hk)⟩ : Fin (n + 1)) =
      (⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ : Fin n).castSucc := rfl
  rw [prefixSeq_apply, hidx, snocSeq_castSucc, prefixSeq_apply]

/-! ### Difference $d$-ascents and $d$-ascent sequences -/

/-- Position `i : Fin n` is a `d`-ascent of `α` if `i = 0` or `α (i - 1) < α i + d`
(corresponding to 1-indexed $i = 1$ or $a_i > a_{i-1} - d$). -/
def IsDAscentAt (d : ℕ) {n : ℕ} (α : Fin n → ℕ) (i : Fin n) : Prop :=
  i.val = 0 ∨ ∃ h : 0 < i.val, α ⟨i.val - 1, (Nat.sub_lt h Nat.one_pos).trans i.isLt⟩ < α i + d
theorem isDAscentAt_def (d : ℕ) {n : ℕ} (α : Fin n → ℕ) (i : Fin n) :
    IsDAscentAt d α i ↔ i.val = 0 ∨
      ∃ h : 0 < i.val, α ⟨i.val - 1, (Nat.sub_lt h Nat.one_pos).trans i.isLt⟩ < α i + d := by rfl

/-- Computable decidability of `IsDAscentAt`. -/
instance instDecidableIsDAscentAt (d : ℕ) {n : ℕ} (α : Fin n → ℕ) (i : Fin n) :
    Decidable (IsDAscentAt d α i) :=
  if h0 : i.val = 0 then isTrue ((isDAscentAt_def d α i).mpr (Or.inl h0))
  else
    have hp : 0 < i.val := Nat.pos_of_ne_zero h0
    decidable_of_iff (α ⟨i.val - 1, (Nat.sub_lt hp Nat.one_pos).trans i.isLt⟩ < α i + d)
      ⟨fun hlt ↦ (isDAscentAt_def d α i).mpr (Or.inr ⟨hp, hlt⟩),
       fun h ↦ ((isDAscentAt_def d α i).mp h).elim (fun h0' ↦ absurd h0' h0) fun ⟨_, hlt⟩ ↦ hlt⟩

@[simp] theorem isDAscentAt_zero (d : ℕ) {n : ℕ} (α : Fin (n + 1) → ℕ) :
    IsDAscentAt d α 0 := (isDAscentAt_def d α 0).mpr (Or.inl rfl)
theorem isDAscentAt_of_val_eq_zero (d : ℕ) {n : ℕ} (α : Fin n → ℕ) {i : Fin n} (hi : i.val = 0) :
    IsDAscentAt d α i := (isDAscentAt_def d α i).mpr (Or.inl hi)

/-- Characterization of `IsDAscentAt` at a successor index `j.succ`. -/
@[simp, grind =] theorem isDAscentAt_succ {d n : ℕ} {α : Fin (n + 1) → ℕ} (j : Fin n) :
    IsDAscentAt d α j.succ ↔ α j.castSucc < α j.succ + d := by
  rw [isDAscentAt_def]
  simp only [Fin.val_succ, Nat.succ_ne_zero, false_or, Nat.zero_lt_succ, Nat.add_sub_cancel,
    exists_true_left]
  rfl

/-- For `d = 0`, `IsDAscentAt 0 α j.succ` reduces to strict ascent `α j.castSucc < α j.succ`. -/
theorem isDAscentAt_zero_d_succ {n : ℕ} {α : Fin (n + 1) → ℕ} (j : Fin n) :
    IsDAscentAt 0 α j.succ ↔ α j.castSucc < α j.succ := by rw [isDAscentAt_succ, Nat.add_zero]
/-- For `d = 1`, `IsDAscentAt 1 α j.succ` reduces to weak ascent `α j.castSucc ≤ α j.succ`. -/
theorem isDAscentAt_one_d_succ {n : ℕ} {α : Fin (n + 1) → ℕ} (j : Fin n) :
    IsDAscentAt 1 α j.succ ↔ α j.castSucc ≤ α j.succ := by rw [isDAscentAt_succ, Nat.lt_succ_iff]

/-- Monotonicity of `IsDAscentAt` in the parameter `d`. -/
theorem IsDAscentAt.mono {d₁ d₂ n : ℕ} (hd : d₁ ≤ d₂) {α : Fin n → ℕ} {i : Fin n}
    (h : IsDAscentAt d₁ α i) : IsDAscentAt d₂ α i := by
  rw [isDAscentAt_def] at h ⊢
  exact h.elim Or.inl fun ⟨hp, hlt⟩ ↦
    Or.inr ⟨hp, Nat.lt_of_lt_of_le hlt (Nat.add_le_add_left hd _)⟩

@[simp] theorem isDAscentAt_snocSeq_castSucc (d : ℕ) {n : ℕ} (β : Fin n → ℕ) (a : ℕ) (i : Fin n) :
    IsDAscentAt d (snocSeq β a) i.castSucc ↔ IsDAscentAt d β i := by
  rw [isDAscentAt_def, isDAscentAt_def]
  constructor <;> rintro (h0 | ⟨hp, hlt⟩)
  · exact Or.inl h0
  · refine Or.inr ⟨hp, ?_⟩
    have hprev : (⟨i.castSucc.val - 1, (Nat.sub_lt hp Nat.one_pos).trans i.castSucc.isLt⟩ :
        Fin (n + 1)) = (⟨i.val - 1, (Nat.sub_lt hp Nat.one_pos).trans i.isLt⟩ : Fin n).castSucc :=
      rfl
    simpa only [hprev, snocSeq_castSucc] using hlt
  · exact Or.inl h0
  · refine Or.inr ⟨hp, ?_⟩
    have hprev : (⟨i.castSucc.val - 1, (Nat.sub_lt hp Nat.one_pos).trans i.castSucc.isLt⟩ :
        Fin (n + 1)) = (⟨i.val - 1, (Nat.sub_lt hp Nat.one_pos).trans i.isLt⟩ : Fin n).castSucc :=
      rfl
    simpa only [hprev, snocSeq_castSucc] using hlt

theorem isDAscentAt_snocSeq_last_zero (d : ℕ) (β : Fin 0 → ℕ) (a : ℕ) :
    IsDAscentAt d (snocSeq β a) (Fin.last 0) := isDAscentAt_zero d (snocSeq β a)
@[simp] theorem isDAscentAt_snocSeq_last_succ (d : ℕ) {m : ℕ} (β : Fin (m + 1) → ℕ) (a : ℕ) :
    IsDAscentAt d (snocSeq β a) (Fin.last (m + 1)) ↔ β (Fin.last m) < a + d := by
  change IsDAscentAt d (snocSeq β a) (Fin.last m).succ ↔ _
  rw [isDAscentAt_succ, snocSeq_castSucc, Fin.succ_last, snocSeq_last]

/-- The finset $\mathrm{Asc}_d(\alpha)$ of `d`-ascent positions of `α : Fin n → ℕ`. -/
def dAscSet (d : ℕ) {n : ℕ} (α : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter (IsDAscentAt d α)
theorem dAscSet_def (d : ℕ) {n : ℕ} (α : Fin n → ℕ) :
    dAscSet d α = Finset.univ.filter (IsDAscentAt d α) := by rfl
@[simp, grind =] theorem mem_dAscSet_iff {d n : ℕ} {α : Fin n → ℕ} {i : Fin n} :
    i ∈ dAscSet d α ↔ IsDAscentAt d α i := by simp [dAscSet_def]
@[simp] theorem dAscSet_zero_len (d : ℕ) (α : Fin 0 → ℕ) : dAscSet d α = ∅ :=
  Finset.eq_empty_of_isEmpty _
@[simp] theorem dAscSet_one_len (d : ℕ) (α : Fin 1 → ℕ) : dAscSet d α = {0} := by
  ext i; fin_cases i; simp
/-- Monotonicity of `dAscSet` in `d`. -/
theorem dAscSet_mono {d₁ d₂ n : ℕ} (h : d₁ ≤ d₂) {α : Fin n → ℕ} : dAscSet d₁ α ⊆ dAscSet d₂ α :=
  fun _ hi ↦ mem_dAscSet_iff.mpr ((mem_dAscSet_iff.mp hi).mono h)
/-- Explicit `dAscSet` of `snocSeq β a` when `n = 0`. -/
theorem dAscSet_snocSeq_zero (d : ℕ) (β : Fin 0 → ℕ) (a : ℕ) : dAscSet d (snocSeq β a) = {0} :=
  dAscSet_one_len d (snocSeq β a)

/-- Explicit `dAscSet` of `snocSeq β a` for a nonempty sequence `β : Fin (m + 1) → ℕ`. -/
theorem dAscSet_snocSeq_succ (d : ℕ) {m : ℕ} (β : Fin (m + 1) → ℕ) (a : ℕ) :
    dAscSet d (snocSeq β a) =
      if β (Fin.last m) < a + d then
        insert (Fin.last (m + 1)) ((dAscSet d β).map Fin.castSuccEmb)
      else (dAscSet d β).map Fin.castSuccEmb := by
  ext k
  refine Fin.lastCases ?_ ?_ k
  · split_ifs with hlt <;> simp [isDAscentAt_snocSeq_last_succ, hlt]
  · intro i; split_ifs with hlt <;> simp [Fin.castSucc_ne_last]

/-- The `d`-ascent count $\mathrm{asc}_d(\alpha) = |\mathrm{Asc}_d(\alpha)|$. -/
def dAscCount (d : ℕ) {n : ℕ} (α : Fin n → ℕ) : ℕ := (dAscSet d α).card
theorem dAscCount_def (d : ℕ) {n : ℕ} (α : Fin n → ℕ) : dAscCount d α = (dAscSet d α).card := by
  rfl
@[simp] theorem dAscCount_zero (d : ℕ) (α : Fin 0 → ℕ) : dAscCount d α = 0 := by
  simp [dAscCount_def]
@[simp] theorem dAscCount_one (d : ℕ) (α : Fin 1 → ℕ) : dAscCount d α = 1 := by
  simp [dAscCount_def]
/-- Every sequence of length `n` has at most `n` `d`-ascents. -/
theorem dAscCount_le (d : ℕ) {n : ℕ} (α : Fin n → ℕ) : dAscCount d α ≤ n := by
  simpa [dAscCount_def] using (dAscSet d α).card_le_univ
/-- Every nonempty sequence has at least one `d`-ascent (witnessed by index `0`). -/
theorem dAscCount_pos {d n : ℕ} {α : Fin n → ℕ} (hn : 0 < n) : 0 < dAscCount d α :=
  Finset.card_pos.mpr ⟨⟨0, hn⟩, mem_dAscSet_iff.mpr (isDAscentAt_of_val_eq_zero d α rfl)⟩
/-- Monotonicity of `dAscCount` in `d`. -/
theorem dAscCount_mono {d₁ d₂ n : ℕ} (h : d₁ ≤ d₂) {α : Fin n → ℕ} :
    dAscCount d₁ α ≤ dAscCount d₂ α := Finset.card_le_card (dAscSet_mono h)

/-- Explicit recursive formula for `dAscCount d (snocSeq β a)` on nonempty `β`. -/
theorem dAscCount_snocSeq_succ (d : ℕ) {m : ℕ} (β : Fin (m + 1) → ℕ) (a : ℕ) :
    dAscCount d (snocSeq β a) = dAscCount d β + if β (Fin.last m) < a + d then 1 else 0 := by
  rw [dAscCount_def, dAscSet_snocSeq_succ]
  have hnotMem : Fin.last (m + 1) ∉ (dAscSet d β).map Fin.castSuccEmb := by
    simp [Fin.castSucc_ne_last]
  split_ifs with hlt
  · rw [Finset.card_insert_of_notMem hnotMem, Finset.card_map, dAscCount_def, Nat.add_comm]
  · rw [Finset.card_map, dAscCount_def]; rfl

/-- Recursive formula for `dAscCount d (snocSeq β a)` for general `n`. -/
theorem dAscCount_snocSeq (d : ℕ) {n : ℕ} (β : Fin n → ℕ) (a : ℕ) :
    dAscCount d (snocSeq β a) =
      dAscCount d β + if IsDAscentAt d (snocSeq β a) (Fin.last n) then 1 else 0 := by
  rcases n with _ | m
  · simp
  · rw [dAscCount_snocSeq_succ]; simp only [isDAscentAt_snocSeq_last_succ]

/-- Bridge to `Equiv.Perm.ascentCount`: for `π : Equiv.Perm (Fin (n + 1))`, the `0`-ascent count
equals `π.ascentCount + 1` (accounting for index `0`). -/
theorem dAscCount_zero_d_perm {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    dAscCount 0 (fun i ↦ (π i : ℕ)) = π.ascentCount + 1 := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ π j.castSucc < π j.succ
  have hd : dAscSet 0 (fun i ↦ (π i : ℕ)) = insert 0 (S.map (Fin.succEmb n)) := by
    ext k; refine Fin.cases (by simp) (fun j ↦ by simp [S]) k
  have hp : π.ascentSet = S.map Fin.castSuccEmb := by
    ext k
    refine Fin.lastCases (by simp [Fin.castSucc_ne_last])
      (fun j ↦ by rw [Equiv.Perm.castSucc_mem_ascentSet_iff]; simp [S]) k
  have h0 : (0 : Fin (n + 1)) ∉ S.map (Fin.succEmb n) := by simp
  rw [dAscCount_def, hd, Finset.card_insert_of_notMem h0, Finset.card_map,
    Equiv.Perm.ascentCount_def, hp, Finset.card_map, Nat.add_comm]

/-- A sequence `α : Fin n → ℕ` is a `d`-ascent sequence if every coordinate `α i` is bounded
above by the `d`-ascent count of its strict prefix of length `i.val`
(corresponding to 1-indexed $a_i \le 1 + \mathrm{asc}_d(\alpha_{i-1})$). -/
def IsDAscentSeq (d : ℕ) {n : ℕ} (α : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, α i ≤ dAscCount d (prefixSeq i.val (Nat.le_of_lt i.isLt) α)
theorem isDAscentSeq_def (d : ℕ) {n : ℕ} (α : Fin n → ℕ) :
    IsDAscentSeq d α ↔
      ∀ i : Fin n, α i ≤ dAscCount d (prefixSeq i.val (Nat.le_of_lt i.isLt) α) := by rfl

/-- Computable decidability of `IsDAscentSeq`. -/
instance instDecidablePredIsDAscentSeq (d : ℕ) {n : ℕ} :
    DecidablePred (IsDAscentSeq d (n := n)) :=
  fun α ↦ decidable_of_iff
    (∀ i : Fin n, α i ≤ dAscCount d (prefixSeq i.val (Nat.le_of_lt i.isLt) α))
    (isDAscentSeq_def d α).symm

@[simp] theorem isDAscentSeq_zero_len (d : ℕ) (α : Fin 0 → ℕ) : IsDAscentSeq d α :=
  (isDAscentSeq_def d α).mpr fun i ↦ i.elim0

/-- Recursive characterization of `IsDAscentSeq` on `snocSeq β a`. -/
@[simp, grind =] theorem isDAscentSeq_snocSeq_iff {d n : ℕ} {β : Fin n → ℕ} {a : ℕ} :
    IsDAscentSeq d (snocSeq β a) ↔ IsDAscentSeq d β ∧ a ≤ dAscCount d β := by
  rw [isDAscentSeq_def, isDAscentSeq_def]
  have hp : prefixSeq n (Nat.le_of_lt (Fin.last n).isLt) (snocSeq β a) = β := by
    rw [prefixSeq_snocSeq_of_le le_rfl]; exact funext fun _ ↦ rfl
  constructor
  · intro h
    exact ⟨fun i ↦ by simpa only [Fin.val_castSucc, snocSeq_castSucc,
        prefixSeq_snocSeq_of_le (Nat.le_of_lt i.isLt)] using h i.castSucc,
      by simpa only [Fin.val_last, snocSeq_last, hp] using h (Fin.last n)⟩
  · rintro ⟨hβ, ha⟩ k
    refine Fin.lastCases (by simpa only [Fin.val_last, snocSeq_last, hp] using ha) (fun i ↦ ?_) k
    simpa only [Fin.val_castSucc, snocSeq_castSucc,
      prefixSeq_snocSeq_of_le (Nat.le_of_lt i.isLt)] using hβ i

/-- The initial entry of a nonempty `d`-ascent sequence is always `0` (1-indexed $a_1 = 1$). -/
theorem isDAscentSeq_apply_zero {d n : ℕ} {α : Fin n → ℕ} {hn : 0 < n} (h : IsDAscentSeq d α) :
    α ⟨0, hn⟩ = 0 := by
  have h0 := (isDAscentSeq_def d α).mp h ⟨0, hn⟩
  rw [dAscCount_zero] at h0; exact Nat.eq_zero_of_le_zero h0

/-- Any prefix of a `d`-ascent sequence is a `d`-ascent sequence. -/
theorem IsDAscentSeq.prefixSeq {d n k : ℕ} (hk : k ≤ n) {α : Fin n → ℕ} (h : IsDAscentSeq d α) :
    IsDAscentSeq d (prefixSeq k hk α) := by
  rw [isDAscentSeq_def] at h ⊢
  exact fun i ↦ by
    simpa only [prefixSeq_apply, prefixSeq_prefixSeq] using h ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩

/-- Inclusion chain $\mathcal{A}_{d_1} \subseteq \mathcal{A}_{d_2}$ for `d₁ ≤ d₂`. -/
theorem isDAscentSeq_mono {d₁ d₂ n : ℕ} (hd : d₁ ≤ d₂) {α : Fin n → ℕ} (h : IsDAscentSeq d₁ α) :
    IsDAscentSeq d₂ α := by
  rw [isDAscentSeq_def] at h ⊢; exact fun i ↦ (h i).trans (dAscCount_mono hd)

/-- Every `d`-ascent sequence is an inversion sequence (`α i ≤ i`). -/
theorem IsDAscentSeq.isInversionSeq {d n : ℕ} {α : Fin n → ℕ} (h : IsDAscentSeq d α) :
    IsInversionSeq α := by
  rw [isDAscentSeq_def] at h; exact isInversionSeq_iff.mpr fun i ↦ (h i).trans (dAscCount_le d _)

/-- The carrier $\mathcal{A}_{d, n}$ of `d`-ascent sequences of length `n`, defined as a subtype
of `EndSeq n` without pre-baking the inversion-sequence bound. -/
@[expose] def DAscentSeq (d n : ℕ) : Type := {α : EndSeq n // IsDAscentSeq d (endToNatSeq α)}
/-- Finite enumeration of `DAscentSeq d n`. -/
instance instFintypeDAscentSeq (d n : ℕ) : Fintype (DAscentSeq d n) :=
  inferInstanceAs (Fintype {α : EndSeq n // IsDAscentSeq d (endToNatSeq α)})
/-- Decidable equality on `DAscentSeq d n`. -/
instance instDecidableEqDAscentSeq (d n : ℕ) : DecidableEq (DAscentSeq d n) :=
  inferInstanceAs (DecidableEq {α : EndSeq n // IsDAscentSeq d (endToNatSeq α)})

namespace DAscentSeq

/-- Underlying `ℕ`-sequence of `α : DAscentSeq d n`. -/
def toNatSeq {d n : ℕ} (α : DAscentSeq d n) : Fin n → ℕ := endToNatSeq α.1
theorem toNatSeq_def {d n : ℕ} (α : DAscentSeq d n) : α.toNatSeq = endToNatSeq α.1 := by rfl
@[simp, grind =] theorem toNatSeq_apply {d n : ℕ} (α : DAscentSeq d n) (i : Fin n) :
    α.toNatSeq i = (α.1 i : ℕ) := by rfl
/-- Extensionality of `DAscentSeq d n` via `toNatSeq`. -/
@[ext] theorem ext {d n : ℕ} {α₁ α₂ : DAscentSeq d n} (h : α₁.toNatSeq = α₂.toNatSeq) : α₁ = α₂ :=
  Subtype.ext (endToNatSeq_injective (by simpa only [toNatSeq_def] using h))

/-- Canonical injection from `DAscentSeq d n` into `Combinatorics.InversionSequence n`. -/
def toInversionSeq {d n : ℕ} (α : DAscentSeq d n) : Combinatorics.InversionSequence n :=
  Combinatorics.InversionSequence.ofBound (endToNatSeq α.1)
    (isInversionSeq_iff.mp α.2.isInversionSeq)
theorem toInversionSeq_def {d n : ℕ} (α : DAscentSeq d n) :
    α.toInversionSeq = Combinatorics.InversionSequence.ofBound (endToNatSeq α.1)
      (isInversionSeq_iff.mp α.2.isInversionSeq) := by rfl
@[simp, grind =] theorem val_toInversionSeq_apply {d n : ℕ} (α : DAscentSeq d n) (i : Fin n) :
    (α.toInversionSeq i : ℕ) = (α.1 i : ℕ) := by rfl
/-- `DAscentSeq.toInversionSeq` is injective. -/
theorem toInversionSeq_injective {d n : ℕ} :
    Function.Injective (toInversionSeq (d := d) (n := n)) :=
  fun _ _ h ↦ ext (funext fun i ↦ by
    simpa using congrArg (fun ρ : Combinatorics.InversionSequence n ↦ (ρ i : ℕ)) h)

end DAscentSeq

/-- Recursive decomposition $\mathcal{A}_{d, n+1} \simeq \sum_{\beta \in \mathcal{A}_{d,n}}
\{0, \dots, \mathrm{asc}_d(\beta)\}$ splitting a length-$(n+1)$ `d`-ascent sequence into its
`n`-prefix and bounded last coordinate. -/
def dAscentSeqSuccEquiv (d n : ℕ) :
    DAscentSeq d (n + 1) ≃ Σ β : DAscentSeq d n, Fin (dAscCount d (endToNatSeq β.1) + 1) where
  toFun α :=
    let hinit : IsDAscentSeq d (initSeq (endToNatSeq α.1)) := by
      have hsnoc := α.2
      rw [← snocSeq_initSeq_last (endToNatSeq α.1), isDAscentSeq_snocSeq_iff] at hsnoc
      exact hsnoc.1
    let β : DAscentSeq d n :=
      ⟨fun i ↦ ⟨(α.1 i.castSucc : ℕ),
        Nat.lt_of_le_of_lt (isInversionSeq_iff.mp hinit.isInversionSeq i) i.isLt⟩,
       by simpa [endToNatSeq_def, initSeq_def] using hinit⟩
    have hlast : (α.1 (Fin.last n) : ℕ) < dAscCount d (endToNatSeq β.1) + 1 := by
      have hsnoc := α.2
      rw [← snocSeq_initSeq_last (endToNatSeq α.1), isDAscentSeq_snocSeq_iff] at hsnoc
      have hβ : endToNatSeq β.1 = initSeq (endToNatSeq α.1) := funext fun i ↦ by simp [β]
      rw [hβ]; exact Nat.lt_succ_of_le hsnoc.2
    ⟨β, ⟨(α.1 (Fin.last n) : ℕ), hlast⟩⟩
  invFun p :=
    let γ : Fin (n + 1) → ℕ := snocSeq (endToNatSeq p.1.1) p.2.val
    have hγ : IsDAscentSeq d γ :=
      isDAscentSeq_snocSeq_iff.mpr ⟨p.1.2, Nat.le_of_lt_succ p.2.isLt⟩
    ⟨fun k ↦ ⟨γ k, Nat.lt_of_le_of_lt (isInversionSeq_iff.mp hγ.isInversionSeq k) k.isLt⟩,
     by simpa [endToNatSeq_def] using hγ⟩
  left_inv α := Subtype.ext (funext (Fin.lastCases (Fin.ext (by simp))
    (fun i ↦ Fin.ext (by simp))))
  right_inv p := by
    dsimp only
    refine Sigma.ext (Subtype.ext (funext fun i ↦ Fin.ext (by simp)))
      ((Fin.heq_ext_iff ?_).mpr (by simp))
    congr 3; exact funext fun i ↦ Fin.ext (by simp)

@[simp, grind =] theorem endToNatSeq_fst_dAscentSeqSuccEquiv (d n : ℕ) (α : DAscentSeq d (n + 1)) :
    endToNatSeq (dAscentSeqSuccEquiv d n α).1.1 = initSeq (endToNatSeq α.1) := by rfl
@[simp, grind =] theorem val_snd_dAscentSeqSuccEquiv (d n : ℕ) (α : DAscentSeq d (n + 1)) :
    ((dAscentSeqSuccEquiv d n α).2 : ℕ) = (α.1 (Fin.last n) : ℕ) := by rfl
@[simp, grind =] theorem endToNatSeq_dAscentSeqSuccEquiv_symm (d n : ℕ)
    (p : Σ β : DAscentSeq d n, Fin (dAscCount d (endToNatSeq β.1) + 1)) :
    endToNatSeq ((dAscentSeqSuccEquiv d n).symm p).1 =
      snocSeq (endToNatSeq p.1.1) p.2.val := by rfl

/-! ### Comparison with inversion sequences and exact cardinalities -/

/-- Every inversion sequence of length `k ≤ d + 1` has every position as a `d`-ascent. -/
theorem dAscSet_eq_univ_of_isInversionSeq {d k : ℕ} {γ : Fin k → ℕ} (hinv : IsInversionSeq γ)
    (hk : k ≤ d + 1) : dAscSet d γ = Finset.univ := by
  ext j
  simp only [mem_dAscSet_iff, Finset.mem_univ, iff_true, isDAscentAt_def]
  by_cases hj : j.val = 0
  · exact Or.inl hj
  · refine Or.inr ⟨Nat.pos_of_ne_zero hj, ?_⟩
    have hprev : γ ⟨j.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hj) Nat.one_pos).trans j.isLt⟩ ≤
        j.val - 1 := isInversionSeq_iff.mp hinv
      ⟨j.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hj) Nat.one_pos).trans j.isLt⟩
    have hjlt : j.val < k := j.isLt
    omega

/-- Every inversion sequence of length `k ≤ d + 1` has `dAscCount d γ = k`. -/
theorem dAscCount_eq_of_isInversionSeq {d k : ℕ} {γ : Fin k → ℕ} (hinv : IsInversionSeq γ)
    (hk : k ≤ d + 1) : dAscCount d γ = k := by
  rw [dAscCount_def, dAscSet_eq_univ_of_isInversionSeq hinv hk, Finset.card_univ, Fintype.card_fin]

/-- Every inversion sequence of length `n ≤ d + 2` is a `d`-ascent sequence. -/
theorem IsInversionSeq.isDAscentSeq_of_le {d n : ℕ} {α : Fin n → ℕ} (hinv : IsInversionSeq α)
    (hn : n ≤ d + 2) : IsDAscentSeq d α := by
  rw [isDAscentSeq_def]; intro i
  rw [dAscCount_eq_of_isInversionSeq (hinv.prefixSeq _) (by omega)]
  exact isInversionSeq_iff.mp hinv i

/-- Existential characterization $\mathcal{I} = \bigcup_{d \ge 0} \mathcal{A}_d$: a sequence is an
inversion sequence if and only if it is a `d`-ascent sequence for some `d`. -/
theorem isInversionSeq_iff_exists_isDAscentSeq {n : ℕ} (α : Fin n → ℕ) :
    IsInversionSeq α ↔ ∃ d : ℕ, IsDAscentSeq d α :=
  ⟨fun h ↦ ⟨n, h.isDAscentSeq_of_le (Nat.le_add_right n 2)⟩, fun ⟨_, hd⟩ ↦ hd.isInversionSeq⟩

/-- Set-theoretic union identity $\mathcal{I}_n = \bigcup_{d \ge 0} \mathcal{A}_{d, n}$ inside
`EndSeq n`. -/
theorem endSeq_inversion_eq_iUnion_dAscent (n : ℕ) :
    {α : EndSeq n | IsInversionSeq (endToNatSeq α)} =
      ⋃ d : ℕ, {α : EndSeq n | IsDAscentSeq d (endToNatSeq α)} := by
  ext α; change IsInversionSeq (endToNatSeq α) ↔ _
  rw [isInversionSeq_iff_exists_isDAscentSeq]; simp

/-- When `n ≤ d + 2`, `# DAscentSeq d n = n!`. -/
theorem card_dAscentSeq_of_le (d n : ℕ) (hn : n ≤ d + 2) :
    Fintype.card (DAscentSeq d n) = n.factorial := by
  let invF (ρ : Combinatorics.InversionSequence n) : DAscentSeq d n :=
    ⟨invToEndSeq ρ, by
      rw [endToNatSeq_invToEndSeq]; exact (isInversionSeq_invToNatSeq ρ).isDAscentSeq_of_le hn⟩
  let e : DAscentSeq d n ≃ Combinatorics.InversionSequence n :=
    { toFun := DAscentSeq.toInversionSeq, invFun := invF
      left_inv := fun α ↦ Subtype.ext (funext fun i ↦ Fin.ext (by simp [invF]))
      right_inv := fun ρ ↦ funext fun i ↦ Fin.ext (by
        rw [DAscentSeq.val_toInversionSeq_apply]; simp [invF]) }
  exact (Fintype.card_congr e).trans (Combinatorics.InversionSequence.card n)

private theorem not_isDAscentSeq_iff_last_three {d : ℕ} {α : Fin (d + 3) → ℕ}
    (hinv : IsInversionSeq α) :
    ¬ IsDAscentSeq d α ↔
      α ⟨d, by omega⟩ = d ∧ α ⟨d + 1, by omega⟩ = 0 ∧ α ⟨d + 2, by omega⟩ = d + 2 := by
  have hsnoc : prefixSeq (d + 2) (by omega) α =
      snocSeq (prefixSeq (d + 1) (by omega) α) (α ⟨d + 1, by omega⟩) :=
    funext (Fin.lastCases (by rw [snocSeq_last]; rfl) (fun _ ↦ by rw [snocSeq_castSucc]; rfl))
  have hcnt : dAscCount d (prefixSeq (d + 2) (by omega) α) =
      (d + 1) + if α ⟨d, by omega⟩ < α ⟨d + 1, by omega⟩ + d then 1 else 0 := by
    rw [hsnoc, dAscCount_snocSeq_succ,
      dAscCount_eq_of_isInversionSeq (hinv.prefixSeq _) le_rfl, prefixSeq_apply]; rfl
  constructor
  · intro hnot
    have hfail : dAscCount d (prefixSeq (d + 2) (by omega) α) < α ⟨d + 2, by omega⟩ := by
      by_contra hle
      refine hnot ((isDAscentSeq_def d α).mpr fun i ↦ ?_)
      by_cases hi : i.val ≤ d + 1
      · rw [dAscCount_eq_of_isInversionSeq (hinv.prefixSeq _) hi]
        exact isInversionSeq_iff.mp hinv i
      · have hilt := i.isLt
        have heq : i = ⟨d + 2, by omega⟩ := Fin.ext (by simp; omega)
        rw [heq]; exact Nat.not_lt.mp hle
    have hd0 := isInversionSeq_iff.mp hinv ⟨d, by omega⟩
    have hd2 := isInversionSeq_iff.mp hinv ⟨d + 2, by omega⟩
    dsimp only at hd0 hd2
    rw [hcnt] at hfail; split_ifs at hfail with hlt <;> omega
  · rintro ⟨hd0, hd1, hd2⟩ h
    have hle := (isDAscentSeq_def d α).mp h ⟨d + 2, by omega⟩
    change α ⟨d + 2, by omega⟩ ≤ dAscCount d (prefixSeq (d + 2) (by omega) α) at hle
    rw [hcnt, hd0, hd1, hd2] at hle; split_ifs at hle <;> omega

/-- Exact cardinality `# DAscentSeq d (d + 3) = (d + 3)! - d!`: among the `(d + 3)!` inversion
sequences of length `d + 3`, precisely `d!` fail `IsDAscentSeq d` (those ending in `d, 0, d + 2`
with an arbitrary length-`d` inversion prefix). -/
theorem card_dAscentSeq_add_three (d : ℕ) :
    Fintype.card (DAscentSeq d (d + 3)) = (d + 3).factorial - d.factorial := by
  let P : Combinatorics.InversionSequence (d + 3) → Prop := fun ρ ↦ IsDAscentSeq d (invToNatSeq ρ)
  let invGood (ρ : {ρ : Combinatorics.InversionSequence (d + 3) // P ρ}) : DAscentSeq d (d + 3) :=
    ⟨invToEndSeq ρ.1, by rw [endToNatSeq_invToEndSeq]; exact ρ.2⟩
  have eGood : DAscentSeq d (d + 3) ≃ {ρ : Combinatorics.InversionSequence (d + 3) // P ρ} :=
    { toFun := fun α ↦ ⟨α.toInversionSeq, by
        have h : invToNatSeq α.toInversionSeq = endToNatSeq α.1 := funext fun _ ↦ by simp
        dsimp only [P]; rw [h]; exact α.2⟩
      invFun := invGood
      left_inv := fun α ↦ Subtype.ext (funext fun i ↦ Fin.ext (by simp [invGood]))
      right_inv := fun ρ ↦ Subtype.ext (funext fun i ↦ Fin.ext (by
        rw [DAscentSeq.val_toInversionSeq_apply]; simp [invGood])) }
  let mkBad (β : Combinatorics.InversionSequence d) : Combinatorics.InversionSequence (d + 3) :=
    fun i ↦
      have hilt := i.isLt
      if hi : i.val < d then ⟨(β ⟨i.val, hi⟩ : ℕ), (β ⟨i.val, hi⟩).isLt⟩
      else if h2 : i.val = d then ⟨d, by omega⟩
      else if h3 : i.val = d + 1 then ⟨0, by omega⟩
      else ⟨d + 2, by omega⟩
  have hval (β : Combinatorics.InversionSequence d) (i : Fin (d + 3)) :
      (mkBad β i : ℕ) = if hi : i.val < d then (β ⟨i.val, hi⟩ : ℕ)
        else if i.val = d then d else if i.val = d + 1 then 0 else d + 2 := by
    dsimp only [mkBad]; split_ifs <;> rfl
  let toBad (ρ : {ρ : Combinatorics.InversionSequence (d + 3) // ¬ P ρ}) :
      Combinatorics.InversionSequence d :=
    fun i ↦ ⟨(ρ.1 ⟨i.val, by omega⟩ : ℕ), (ρ.1 ⟨i.val, by omega⟩).isLt⟩
  have eBad : {ρ : Combinatorics.InversionSequence (d + 3) // ¬ P ρ} ≃
      Combinatorics.InversionSequence d :=
    { toFun := toBad
      invFun := fun β ↦ ⟨mkBad β, (not_isDAscentSeq_iff_last_three
        (isInversionSeq_invToNatSeq _)).mpr (by
          refine ⟨?_, ?_, ?_⟩ <;> simp only [invToNatSeq_apply, hval] <;> split_ifs <;> omega)⟩
      left_inv := fun ρ ↦ by
        obtain ⟨hd0, hd1, hd2⟩ :=
          (not_isDAscentSeq_iff_last_three (isInversionSeq_invToNatSeq ρ.1)).mp ρ.2
        rw [invToNatSeq_apply] at hd0 hd1 hd2
        refine Subtype.ext (funext fun i ↦ Fin.ext ?_)
        change (mkBad (toBad ρ) i : ℕ) = (ρ.1 i : ℕ)
        rw [hval (toBad ρ) i]; have hilt := i.isLt
        split_ifs with h1 h2 h3
        · rfl
        · have hi : i = ⟨d, by omega⟩ := Fin.ext (by simp [h2]); rw [hi, hd0]
        · have hi : i = ⟨d + 1, by omega⟩ := Fin.ext (by simp [h3]); rw [hi, hd1]
        · have hi : i = ⟨d + 2, by omega⟩ := Fin.ext (by simp; omega); rw [hi, hd2]
      right_inv := fun β ↦ funext fun i ↦ Fin.ext (by
        change (mkBad β ⟨i.val, _⟩ : ℕ) = (β i : ℕ)
        rw [hval β ⟨i.val, _⟩]; simp only [Fin.val_mk]
        split_ifs with hi <;> first | rfl | exact absurd i.isLt hi) }
  have hsum : Fintype.card {ρ : Combinatorics.InversionSequence (d + 3) // P ρ} +
      Fintype.card {ρ : Combinatorics.InversionSequence (d + 3) // ¬ P ρ} =
      Fintype.card (Combinatorics.InversionSequence (d + 3)) := by
    rw [Fintype.card_subtype, Fintype.card_subtype]; exact Finset.card_filter_add_card_filter_not P
  rw [Fintype.card_congr eGood]
  rw [Fintype.card_congr eBad, Combinatorics.InversionSequence.card d,
    Combinatorics.InversionSequence.card (d + 3)] at hsum
  omega

/-! ### The hat modification operator `modStep`, `liftGe`, and `dHatSeq` -/

/-- Single-index hat modification $M(\alpha, j)$ incrementing entries strictly left of `j` that
are at least `α j`. -/
def modStep {n : ℕ} (α : Fin n → ℕ) (j : Fin n) : Fin n → ℕ :=
  fun i ↦ α i + if i < j ∧ α j ≤ α i then 1 else 0
theorem modStep_def {n : ℕ} (α : Fin n → ℕ) (j : Fin n) :
    modStep α j = fun i ↦ α i + if i < j ∧ α j ≤ α i then 1 else 0 := by rfl
@[simp, grind =] theorem modStep_apply {n : ℕ} (α : Fin n → ℕ) (j i : Fin n) :
    modStep α j i = α i + if i < j ∧ α j ≤ α i then 1 else 0 := by rfl

/-- Iterated hat modification $M(\alpha, j_1, \dots, j_k)$ along a list of indices. -/
def modSteps {n : ℕ} (α : Fin n → ℕ) (js : List (Fin n)) : Fin n → ℕ := js.foldl modStep α
theorem modSteps_def {n : ℕ} (α : Fin n → ℕ) (js : List (Fin n)) :
    modSteps α js = js.foldl modStep α := by rfl
@[simp, grind =] theorem modSteps_nil {n : ℕ} (α : Fin n → ℕ) : modSteps α [] = α := by rfl
@[simp, grind =] theorem modSteps_cons {n : ℕ} (α : Fin n → ℕ) (j : Fin n) (js : List (Fin n)) :
    modSteps α (j :: js) = modSteps (modStep α j) js := by rfl
@[simp, grind =] theorem modSteps_append {n : ℕ} (α : Fin n → ℕ) (js₁ js₂ : List (Fin n)) :
    modSteps α (js₁ ++ js₂) = modSteps (modSteps α js₁) js₂ := by simp [modSteps_def]

/-- Strictly increasing list of `d`-ascent positions of `α : Fin n → ℕ`. -/
def dAscList (d : ℕ) {n : ℕ} (α : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).filter (fun i ↦ decide (IsDAscentAt d α i))
theorem dAscList_def (d : ℕ) {n : ℕ} (α : Fin n → ℕ) :
    dAscList d α = (List.finRange n).filter (fun i ↦ decide (IsDAscentAt d α i)) := by rfl
@[simp] theorem toFinset_dAscList (d : ℕ) {n : ℕ} (α : Fin n → ℕ) :
    (dAscList d α).toFinset = dAscSet d α := by ext i; simp [dAscList_def]
/-- `dAscList d α` is strictly increasing. -/
theorem pairwise_lt_dAscList (d : ℕ) {n : ℕ} (α : Fin n → ℕ) :
    (dAscList d α).Pairwise (· < ·) := by
  rw [dAscList_def]; exact (List.pairwise_lt_finRange n).filter _
@[simp] theorem length_dAscList (d : ℕ) {n : ℕ} (α : Fin n → ℕ) :
    (dAscList d α).length = dAscCount d α := by
  rw [dAscCount_def, ← toFinset_dAscList, List.toFinset_card_of_nodup]
  exact (pairwise_lt_dAscList d α).imp ne_of_lt

/-- The `d`-hat operator $\hat{\phantom{a}}_d(\alpha) = M(\alpha, \mathrm{Asc}_d(\alpha))$. -/
def dHatSeq (d : ℕ) {n : ℕ} (α : Fin n → ℕ) : Fin n → ℕ := modSteps α (dAscList d α)
theorem dHatSeq_def (d : ℕ) {n : ℕ} (α : Fin n → ℕ) :
    dHatSeq d α = modSteps α (dAscList d α) := by rfl

/-- Threshold-increment operator $\beta^+$ adding `1` to every coordinate of `β` that is `≥ a`. -/
def liftGe (a : ℕ) {n : ℕ} (β : Fin n → ℕ) : Fin n → ℕ := fun i ↦ β i + if a ≤ β i then 1 else 0
theorem liftGe_def (a : ℕ) {n : ℕ} (β : Fin n → ℕ) :
    liftGe a β = fun i ↦ β i + if a ≤ β i then 1 else 0 := by rfl
@[simp, grind =] theorem liftGe_apply (a : ℕ) {n : ℕ} (β : Fin n → ℕ) (i : Fin n) :
    liftGe a β i = β i + if a ≤ β i then 1 else 0 := by rfl
/-- `liftGe a` is injective on sequences of any length `n`. -/
theorem liftGe_injective (a : ℕ) {n : ℕ} : Function.Injective (liftGe a (n := n)) := by
  intro β₁ β₂ h; funext i
  have hi := congrFun h i; simp only [liftGe_apply] at hi; split_ifs at hi <;> omega
/-- Every coordinate of `liftGe a β` avoids the threshold value `a`. -/
theorem liftGe_ne (a : ℕ) {n : ℕ} (β : Fin n → ℕ) (i : Fin n) : liftGe a β i ≠ a := by
  rw [liftGe_apply]; split_ifs <;> omega
/-- `liftGe a` preserves strict coordinatewise inequalities. -/
theorem liftGe_lt_iff {a n : ℕ} {β : Fin n → ℕ} {i j : Fin n} :
    liftGe a β i < liftGe a β j ↔ β i < β j := by simp only [liftGe_apply]; split_ifs <;> omega
/-- `liftGe a` preserves weak coordinatewise inequalities. -/
theorem liftGe_le_iff {a n : ℕ} {β : Fin n → ℕ} {i j : Fin n} :
    liftGe a β i ≤ liftGe a β j ↔ β i ≤ β j := by simp only [liftGe_apply]; split_ifs <;> omega

private theorem finRange_succ_eq_snoc (n : ℕ) :
    List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_finRange]
  by_cases hlt : i < n
  · rw [List.getElem_append_left (by simpa using hlt)]; simp
  · have hi : i = n := by simp at hi₁; omega
    subst hi; rw [List.getElem_append_right (by simp)]; simp [Fin.last]

private theorem modStep_snocSeq_castSucc {n : ℕ} (γ : Fin n → ℕ) (a : ℕ) (j : Fin n) :
    modStep (snocSeq γ a) j.castSucc = snocSeq (modStep γ j) a :=
  funext (Fin.lastCases
    (by simp [modStep_apply, show ¬ Fin.last n < j.castSucc from not_lt_of_ge (Fin.le_last _)])
    (fun _ ↦ by simp [modStep_apply]))

private theorem modSteps_snocSeq_map_castSucc {n : ℕ} (γ : Fin n → ℕ) (a : ℕ)
    (js : List (Fin n)) :
    modSteps (snocSeq γ a) (js.map Fin.castSucc) = snocSeq (modSteps γ js) a := by
  induction js generalizing γ with
  | nil => rw [List.map_nil, modSteps_nil, modSteps_nil]
  | cons j js ih => simp only [List.map_cons, modSteps_cons, modStep_snocSeq_castSucc, ih]

private theorem modStep_snocSeq_last {n : ℕ} (γ : Fin n → ℕ) (a : ℕ) :
    modStep (snocSeq γ a) (Fin.last n) = snocSeq (liftGe a γ) a :=
  funext (Fin.lastCases (by simp [modStep_apply])
    (fun _ ↦ by simp [modStep_apply, liftGe_apply, Fin.castSucc_lt_last]))

/-- `dHatSeq` on the empty sequence `Fin 0 → ℕ` is the identity. -/
@[simp] theorem dHatSeq_zero_len (d : ℕ) (α : Fin 0 → ℕ) : dHatSeq d α = α :=
  Subsingleton.elim _ _

/-- `dHatSeq` on a singleton sequence `snocSeq β a` (`β : Fin 0 → ℕ`) leaves it unchanged. -/
@[simp] theorem dHatSeq_snocSeq_zero (d a : ℕ) (β : Fin 0 → ℕ) :
    dHatSeq d (snocSeq β a) = snocSeq β a := by
  funext k; fin_cases k; simp [dHatSeq_def, dAscList_def, List.finRange_succ, modStep_apply]

/-- Recursive snoc formula for `dHatSeq` on `snocSeq β a` with `β : Fin (m + 1) → ℕ`:
if `β (Fin.last m) < a + d` (1-indexed $a > b - d$), then $\widehat{\beta a} = \hat{\beta}^+ a$;
otherwise $\widehat{\beta a} = \hat{\beta} a$. -/
theorem dHatSeq_snocSeq_succ (d : ℕ) {m : ℕ} (β : Fin (m + 1) → ℕ) (a : ℕ) :
    dHatSeq d (snocSeq β a) =
      if β (Fin.last m) < a + d then snocSeq (liftGe a (dHatSeq d β)) a
      else snocSeq (dHatSeq d β) a := by
  have hlist : dAscList d (snocSeq β a) =
      if β (Fin.last m) < a + d then (dAscList d β).map Fin.castSucc ++ [Fin.last (m + 1)]
      else (dAscList d β).map Fin.castSucc := by
    rw [dAscList_def, finRange_succ_eq_snoc (m + 1), List.filter_append]
    have hmap : ((List.finRange (m + 1)).map Fin.castSucc).filter
        (fun i ↦ decide (IsDAscentAt d (snocSeq β a) i)) = (dAscList d β).map Fin.castSucc := by
      rw [List.filter_map, dAscList_def]; congr 1
      exact List.filter_congr fun i _ ↦ by simp [Function.comp]
    rw [hmap]; split_ifs with hlt <;> simp [isDAscentAt_snocSeq_last_succ, hlt]
  rw [dHatSeq_def, hlist]
  split_ifs with hlt
  · rw [modSteps_append, modSteps_snocSeq_map_castSucc, ← dHatSeq_def,
      modSteps_cons, modSteps_nil, modStep_snocSeq_last]
  · rw [modSteps_snocSeq_map_castSucc, ← dHatSeq_def]

/-- `dHatSeq` always preserves the final coordinate of a nonempty sequence. -/
@[simp] theorem dHatSeq_last (d : ℕ) {m : ℕ} (α : Fin (m + 1) → ℕ) :
    dHatSeq d α (Fin.last m) = α (Fin.last m) := by
  conv_lhs => rw [← snocSeq_initSeq_last α]
  rcases m with _ | k
  · rw [dHatSeq_snocSeq_zero, snocSeq_last]
  · rw [dHatSeq_snocSeq_succ]; split_ifs <;> simp

end Papers.arxiv_2406_12610
