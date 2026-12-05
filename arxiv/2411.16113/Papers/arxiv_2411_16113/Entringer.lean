module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira M. Gessel, "Counting up-up-or-down-down
   permutations", arXiv:2411.16113, https://arxiv.org/abs/2411.16113. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AlternatingPerm.Basic
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Papers.arxiv_2411_16113.Basic
public import Papers.arxiv_2411_16113.SeidelArrays

import Mathlib.Algebra.Module.Rat
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Entringer Numbers and Bivariate Exponential Generating Function for Alternating Permutations

This module formalizes Example 1 of Section 3 (`\eqref{e-alt}`) from Ira M. Gessel,
"Counting up-up-or-down-down permutations" (`arXiv:2411.16113`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Down-up alternating sequences `IsAltDownUpSeq`, Entringer permutations `entringerPerms m n`
  ($a_0 > a_1 < a_2 > \cdots$ on `{-m, …, n}` ending at `0`), counts `entringerCount m n`, and
  the bijection `entringerCount_eq_card_isDownUp` to `Equiv.Perm.IsDownUp` via
  `centeredSplitOrderIso` (`Basic.lean`).
- Boundary evaluations `entringerCount_zero_zero`, `entringerCount_zero_even`,
  `entringerCount_zero_odd` (via `Nat.eulerZigzag`), and the Seidel–Entringer recurrences
  `entringerCount_even_step` and `entringerCount_odd_step`.
- The bivariate exponential generating function `entringerEGF R` over any commutative
  `ℚ`-algebra `R`, the coupled differential system for its even and odd total-degree parts under
  `diffOp`, and the generating function identities `entringerEGF_mul_cos`,
  `entringerEGF_eq_mul_inv`, and `entringerEGF_eq_div`:
  $$\sum_{m,n \ge 0} E(m, n) \frac{x^m}{m!} \frac{y^n}{n!}
    = \frac{\cos y + \sin y}{\cos(x + y)}.$$
- Concrete small evaluations of `entringerCount m n` for $m + n \le 3$.

## Main declarations

* `IsAltDownUpSeq`, `entringerPerms`, `entringerCount`, `entringerCount_eq_card_isDownUp`:
  centered alternating permutations ending at `0` and their cardinality bridge to
  `Equiv.Perm.IsDownUp`.
* `entringerCount_zero_zero`, `entringerCount_zero_even`, `entringerCount_zero_odd`,
  `entringerCount_even_step`, `entringerCount_odd_step`: boundary values and Seidel–Entringer
  recurrences.
* `entringerEGF`, `diffOp_evenPart_entringerEGF`, `diffOp_oddPart_entringerEGF`,
  `eq_zero_of_diffOp_pair`: bivariate EGF and coupled differential system.
* `entringerEGF_mul_cos`, `isUnit_cos_subst_add`, `entringerEGF_eq_mul_inv`,
  `entringerEGF_eq_div`: bivariate EGF identity `\eqref{e-alt}`.

## Source correspondence

* `up-up-or-down-down.tex`:
  * Section 3, Example 1 (`L311-L319`), Equation `\eqref{e-alt}` (`L315-L316`):
    `entringerPerms`, `entringerCount`, `entringerEGF`, `entringerEGF_mul_cos`,
    `entringerEGF_eq_mul_inv`, `entringerEGF_eq_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_16113

open scoped Nat PowerSeries

attribute [local instance] Equiv.Perm.instDecidablePredIsDownUp

/-! ### Alternating sequences and Entringer numbers -/

section AlternatingSequences

/-- A finite sequence `a : Fin k → α` is down-up alternating (`a₀ > a₁ < a₂ > ⋯`) if for
every `j` with `j + 1 < k`, `a (j + 1) < a j` when `Even j` and `a j < a (j + 1)` when `Odd j`. -/
def IsAltDownUpSeq {k : ℕ} {α : Type*} [LT α] (a : Fin k → α) : Prop :=
  ∀ j : ℕ, ∀ hj : j + 1 < k,
    if Even j then a ⟨j + 1, hj⟩ < a ⟨j, by omega⟩ else a ⟨j, by omega⟩ < a ⟨j + 1, hj⟩

/-- Definitional characterization of `IsAltDownUpSeq`. -/
theorem isAltDownUpSeq_def {k : ℕ} {α : Type*} [LT α] (a : Fin k → α) :
    IsAltDownUpSeq a ↔
      ∀ j : ℕ, ∀ hj : j + 1 < k,
        if Even j then a ⟨j + 1, hj⟩ < a ⟨j, by omega⟩ else a ⟨j, by omega⟩ < a ⟨j + 1, hj⟩ :=
  Iff.rfl

/-- Simp characterization of `IsAltDownUpSeq`. -/
@[simp]
theorem isAltDownUpSeq_iff {k : ℕ} {α : Type*} [LT α] (a : Fin k → α) :
    IsAltDownUpSeq a ↔
      ∀ j : ℕ, ∀ hj : j + 1 < k,
        if Even j then a ⟨j + 1, hj⟩ < a ⟨j, by omega⟩ else a ⟨j, by omega⟩ < a ⟨j + 1, hj⟩ :=
  Iff.rfl

/-- Computable decidability of `IsAltDownUpSeq`. -/
instance instDecidablePredIsAltDownUpSeq {k : ℕ} {α : Type*} [LT α] [DecidableLT α] :
    DecidablePred (IsAltDownUpSeq (k := k) (α := α)) := fun a ↦
  decidable_of_iff
    (∀ j : Fin (k - 1),
      if Even j.val then a ⟨j.val + 1, by omega⟩ < a ⟨j.val, by omega⟩
      else a ⟨j.val, by omega⟩ < a ⟨j.val + 1, by omega⟩)
    ⟨fun h ↦ (isAltDownUpSeq_iff a).mpr fun j hj ↦ h ⟨j, by omega⟩,
     fun h j ↦ (isAltDownUpSeq_iff a).mp h j.val (by omega)⟩

/-- Postcomposition by a strictly monotone map on a linear order preserves and reflects
`IsAltDownUpSeq`. -/
theorem isAltDownUpSeq_comp_strictMono {k : ℕ} {α β : Type*} [LinearOrder α] [Preorder β]
    {f : α → β} (hf : StrictMono f) (a : Fin k → α) :
    IsAltDownUpSeq (f ∘ a) ↔ IsAltDownUpSeq a := by
  simp only [isAltDownUpSeq_iff, Function.comp_apply]
  refine forall₂_congr fun j hj ↦ ?_
  by_cases he : Even j <;> simp [he, hf.lt_iff_lt]

private lemma isAltDownUpSeq_perm_iff {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    IsAltDownUpSeq (⇑σ) ↔ σ.IsDownUp := by
  rw [isAltDownUpSeq_iff, Equiv.Perm.isDownUp_iff]

/-- The finset of down-up alternating bijections
`Fin (m + n + 1) ≃ Finset.Icc (-(m : ℤ)) n` whose last entry equals `0`. -/
def entringerPerms (m n : ℕ) : Finset (Fin (m + n + 1) ≃ Finset.Icc (-(m : ℤ)) n) :=
  Finset.univ.filter fun a ↦
    IsAltDownUpSeq (fun i ↦ (a i : ℤ)) ∧ (a (Fin.last (m + n)) : ℤ) = 0

/-- Definitional characterization of `entringerPerms`. -/
theorem entringerPerms_def (m n : ℕ) :
    entringerPerms m n =
      Finset.univ.filter fun a ↦
        IsAltDownUpSeq (fun i ↦ (a i : ℤ)) ∧ (a (Fin.last (m + n)) : ℤ) = 0 := by
  rw [entringerPerms]

/-- Membership characterization of `entringerPerms`. -/
@[simp]
theorem mem_entringerPerms_iff {m n : ℕ}
    (a : Fin (m + n + 1) ≃ Finset.Icc (-(m : ℤ)) n) :
    a ∈ entringerPerms m n ↔
      IsAltDownUpSeq (fun i ↦ (a i : ℤ)) ∧ (a (Fin.last (m + n)) : ℤ) = 0 := by
  simp [entringerPerms_def]

/-- The Entringer number `entringerCount m n`: the number of down-up alternating permutations
of `{-m, …, n}` ending at `0`. -/
def entringerCount (m n : ℕ) : ℕ :=
  (entringerPerms m n).card

/-- Definitional characterization of `entringerCount`. -/
theorem entringerCount_def (m n : ℕ) :
    entringerCount m n = (entringerPerms m n).card := by
  rw [entringerCount]

/-- Bridge expressing `entringerCount m n` as the number of down-up permutations
`σ : Equiv.Perm (Fin (m + n + 1))` whose last entry is `m`. -/
theorem entringerCount_eq_card_isDownUp (m n : ℕ) :
    entringerCount m n =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + n + 1)) ↦
        σ.IsDownUp ∧ (σ (Fin.last (m + n)) : ℕ) = m).card := by
  rw [entringerCount_def]
  refine Finset.card_bij
    (fun a _ ↦ a.trans (centeredSplitOrderIso m n).toEquiv.symm) ?_ ?_ ?_
  · intro a ha
    obtain ⟨hseq, hlast⟩ := (mem_entringerPerms_iff a).mp ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rw [← isAltDownUpSeq_perm_iff]
      have hcomp : (⇑(a.trans (centeredSplitOrderIso m n).toEquiv.symm)) =
          (fun x : Finset.Icc (-(m : ℤ)) n ↦ (centeredSplitOrderIso m n).symm x) ∘ (⇑a) := rfl
      have hmono :
          StrictMono (fun x : Finset.Icc (-(m : ℤ)) n ↦ (centeredSplitOrderIso m n).symm x) :=
        (centeredSplitOrderIso m n).symm.strictMono
      have hval : StrictMono (fun x : Finset.Icc (-(m : ℤ)) n ↦ (x : ℤ)) := fun _ _ h ↦ h
      have h1 := (isAltDownUpSeq_comp_strictMono hmono (⇑a)).mpr
        ((isAltDownUpSeq_comp_strictMono hval (⇑a)).mp hseq)
      simpa [hcomp] using h1
    · have hval :
          (((a.trans (centeredSplitOrderIso m n).toEquiv.symm) (Fin.last (m + n)) :
              Fin (m + n + 1)) : ℤ) =
            (a (Fin.last (m + n)) : ℤ) + m := by
        change (((centeredSplitOrderIso m n).symm (a (Fin.last (m + n))) :
            Fin (m + n + 1)) : ℤ) = _
        exact coe_centeredSplitOrderIso_symm_apply m n _
      rw [hlast, zero_add] at hval
      omega
  · intro a₁ _ a₂ _ heq
    exact Equiv.ext fun i ↦ (centeredSplitOrderIso m n).toEquiv.symm.injective
      (by simpa [Equiv.trans_apply] using Equiv.congr_fun heq i)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    obtain ⟨hσ_du, hσ_last⟩ := hσ
    refine ⟨σ.trans (centeredSplitOrderIso m n).toEquiv, ?_, ?_⟩
    · rw [mem_entringerPerms_iff]
      constructor
      · have hmono :
            StrictMono (fun i : Fin (m + n + 1) ↦ (centeredSplitOrderIso m n i : ℤ)) := by
          intro i j hij
          simp only [centeredSplitOrderIso_apply]
          omega
        exact (isAltDownUpSeq_comp_strictMono hmono (⇑σ)).mpr
          ((isAltDownUpSeq_perm_iff σ).mpr hσ_du)
      · simp [Equiv.trans_apply, hσ_last]
    · ext i
      simp [Equiv.trans_apply]

end AlternatingSequences

/-! ### Boundary values and Seidel–Entringer recurrences -/

section BoundaryAndRecurrences

private noncomputable def insertLastPerm {N : ℕ} (m : Fin (N + 2))
    (τ : Equiv.Perm (Fin (N + 1))) : Equiv.Perm (Fin (N + 2)) :=
  Equiv.ofBijective (Fin.lastCases m fun i ↦ m.succAbove (τ i))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro x y hxy
      rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last y with ⟨j, rfl⟩ | rfl
      · simp only [Fin.lastCases_castSucc] at hxy
        exact congrArg Fin.castSucc (τ.injective (m.succAbove_right_injective hxy))
      · simp only [Fin.lastCases_castSucc, Fin.lastCases_last] at hxy
        exact absurd hxy (Fin.succAbove_ne m (τ i))
      · simp only [Fin.lastCases_castSucc, Fin.lastCases_last] at hxy
        exact absurd hxy.symm (Fin.succAbove_ne m (τ j))
      · rfl, rfl⟩)

private lemma insertLastPerm_castSucc {N : ℕ} (m : Fin (N + 2))
    (τ : Equiv.Perm (Fin (N + 1))) (i : Fin (N + 1)) :
    insertLastPerm m τ i.castSucc = m.succAbove (τ i) := by
  rw [insertLastPerm, Equiv.ofBijective_apply, Fin.lastCases_castSucc]

private lemma insertLastPerm_last {N : ℕ} (m : Fin (N + 2))
    (τ : Equiv.Perm (Fin (N + 1))) :
    insertLastPerm m τ (Fin.last (N + 1)) = m := by
  rw [insertLastPerm, Equiv.ofBijective_apply, Fin.lastCases_last]

private lemma insertLastPerm_injective {N : ℕ} (m : Fin (N + 2)) :
    Function.Injective (insertLastPerm m) := by
  intro τ₁ τ₂ h
  ext i
  have h1 := congrArg (fun σ : Equiv.Perm (Fin (N + 2)) ↦ σ i.castSucc) h
  rw [insertLastPerm_castSucc, insertLastPerm_castSucc] at h1
  exact congrArg Fin.val (m.succAbove_right_injective h1)

private lemma exists_insertLastPerm {N : ℕ} (m : Fin (N + 2))
    (σ : Equiv.Perm (Fin (N + 2))) (hlast : σ (Fin.last (N + 1)) = m) :
    ∃ τ : Equiv.Perm (Fin (N + 1)), insertLastPerm m τ = σ := by
  have hne : ∀ i : Fin (N + 1), (σ i.castSucc).val ≠ m.val := fun i h ↦ by
    have heq : σ i.castSucc = σ (Fin.last (N + 1)) := (Fin.ext h).trans hlast.symm
    exact absurd (σ.injective heq) (Fin.castSucc_ne_last i)
  let g : Fin (N + 1) → Fin (N + 1) := fun i ↦
    if h : (σ i.castSucc).val < m.val then ⟨(σ i.castSucc).val, by omega⟩
    else ⟨(σ i.castSucc).val - 1, by omega⟩
  have hsucc : ∀ i : Fin (N + 1), m.succAbove (g i) = σ i.castSucc := fun i ↦ by
    have hnei := hne i
    dsimp only [g]
    split_ifs with hlt
    · have hc : (⟨(σ i.castSucc).val, by omega⟩ : Fin (N + 1)).castSucc < m := by
        change (σ i.castSucc).val < m.val; exact hlt
      rw [Fin.succAbove_of_castSucc_lt _ _ hc]; rfl
    · have hle : m ≤ (⟨(σ i.castSucc).val - 1, by omega⟩ : Fin (N + 1)).castSucc := by
        change m.val ≤ (σ i.castSucc).val - 1; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      ext; dsimp; omega
  have hinj : Function.Injective g := fun i j hij ↦ by
    have h1 : σ i.castSucc = σ j.castSucc := by rw [← hsucc i, ← hsucc j, hij]
    exact Fin.castSucc_injective _ (σ.injective h1)
  refine ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩), ?_⟩
  ext x
  by_cases hx : x.val = N + 1
  · have hx' : x = Fin.last (N + 1) := Fin.ext hx
    rw [hx', insertLastPerm_last, hlast]
  · have hx' : x = (⟨x.val, by omega⟩ : Fin (N + 1)).castSucc := rfl
    rw [hx', insertLastPerm_castSucc]
    change (m.succAbove (g ⟨x.val, by omega⟩) : ℕ) = _
    rw [hsucc]

private lemma lt_succAbove_iff {N : ℕ} (m : Fin (N + 2)) (x : Fin (N + 1)) :
    m < m.succAbove x ↔ m.val ≤ x.val := by
  by_cases hx : x.castSucc < m
  · rw [Fin.succAbove_of_castSucc_lt _ _ hx]
    have hx' : x.val < m.val := hx
    exact iff_of_false (not_lt_of_gt hx) (by omega)
  · have hle : m ≤ x.castSucc := le_of_not_gt hx
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    have hle' : m.val ≤ x.val := hle
    exact iff_of_true (by change m.val < x.val + 1; omega) hle'

private lemma succAbove_lt_iff {N : ℕ} (m : Fin (N + 2)) (x : Fin (N + 1)) :
    m.succAbove x < m ↔ x.val < m.val := by
  by_cases hx : x.castSucc < m
  · rw [Fin.succAbove_of_castSucc_lt _ _ hx]
    exact iff_of_true hx hx
  · have hle : m ≤ x.castSucc := le_of_not_gt hx
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    have hle' : m.val ≤ x.val := hle
    exact iff_of_false (by change ¬ x.val + 1 < m.val; omega) (by omega)

private lemma isDownUp_insertLastPerm_iff {N : ℕ} (m : Fin (N + 2))
    (τ : Equiv.Perm (Fin (N + 1))) :
    (insertLastPerm m τ).IsDownUp ↔
      τ.IsDownUp ∧
        if Even N then m.val ≤ (τ (Fin.last N)).val else (τ (Fin.last N)).val < m.val := by
  rw [Equiv.Perm.isDownUp_iff, Equiv.Perm.isDownUp_iff]
  have hcast : ∀ i : ℕ, ∀ hi : i < N + 1,
      insertLastPerm m τ ⟨i, by omega⟩ = m.succAbove (τ ⟨i, hi⟩) := fun i hi ↦ by
    change insertLastPerm m τ (⟨i, hi⟩ : Fin (N + 1)).castSucc = _
    rw [insertLastPerm_castSucc]
  have hlast_eq : (⟨N + 1, by omega⟩ : Fin (N + 2)) = Fin.last (N + 1) := rfl
  have hN_eq : (⟨N, by omega⟩ : Fin (N + 1)) = Fin.last N := rfl
  constructor
  · intro h
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have h' := h j (by omega)
      rw [hcast j (by omega), hcast (j + 1) hj] at h'
      by_cases he : Even j <;> simpa [he, Fin.succAbove_lt_succAbove_iff] using h'
    · have h' := h N (by omega)
      rw [hlast_eq, insertLastPerm_last, hcast N (by omega), hN_eq] at h'
      by_cases hN : Even N
      · rw [ite_eq_left hN] at h' ⊢; exact (lt_succAbove_iff m _).mp h'
      · rw [ite_eq_right hN] at h' ⊢; exact (succAbove_lt_iff m _).mp h'
  · rintro ⟨hτ, hlast⟩ j hj
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj_lt | hj_eq
    · have h' := hτ j hj_lt
      rw [hcast j (by omega), hcast (j + 1) hj_lt]
      by_cases he : Even j <;> simpa [he, Fin.succAbove_lt_succAbove_iff] using h'
    · have hjN : j = N := by omega
      subst j
      rw [hlast_eq, insertLastPerm_last, hcast N (by omega), hN_eq]
      by_cases hN : Even N
      · rw [ite_eq_left hN] at hlast ⊢; exact (lt_succAbove_iff m _).mpr hlast
      · rw [ite_eq_right hN] at hlast ⊢; exact (succAbove_lt_iff m _).mpr hlast

private lemma card_isDownUp_filter_last_succ {N : ℕ} (m : Fin (N + 2)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (N + 2)) ↦
        σ.IsDownUp ∧ (σ (Fin.last (N + 1)) : ℕ) = m.val).card =
      (Finset.univ.filter fun τ : Equiv.Perm (Fin (N + 1)) ↦
        τ.IsDownUp ∧
          if Even N then m.val ≤ (τ (Fin.last N)).val
          else (τ (Fin.last N)).val < m.val).card := by
  symm
  refine Finset.card_bij (fun τ _ ↦ insertLastPerm m τ) ?_
    (fun _ _ _ _ h ↦ insertLastPerm_injective m h) ?_
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact ⟨(isDownUp_insertLastPerm_iff m τ).mpr hτ, by rw [insertLastPerm_last]⟩
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    obtain ⟨τ, rfl⟩ := exists_insertLastPerm m σ (Fin.ext hσ.2)
    exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isDownUp_insertLastPerm_iff m τ).mp hσ.1⟩, rfl⟩

/-- Base evaluation: `entringerCount 0 0 = 1`. -/
theorem entringerCount_zero_zero : entringerCount 0 0 = 1 := by
  rw [entringerCount_eq_card_isDownUp]
  have huniv :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (0 + 0 + 1)) ↦
        σ.IsDownUp ∧ (σ (Fin.last (0 + 0)) : ℕ) = 0) = Finset.univ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨fun j hj ↦ by omega, by have hlt := (σ (Fin.last 0)).isLt; omega⟩
  rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  decide

/-- Vanishing on the `m = 0` edge at positive even `n`: `entringerCount 0 (2 * k) = 0` for
`1 ≤ k`. -/
theorem entringerCount_zero_even {k : ℕ} (hk : 1 ≤ k) : entringerCount 0 (2 * k) = 0 := by
  rw [entringerCount_eq_card_isDownUp, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  have hodd : ¬ Even (2 * k - 1) := by
    rw [Nat.not_even_iff_odd]
    exact ⟨k - 1, by omega⟩
  have hstep := (Equiv.Perm.isDownUp_iff σ).mp hσ.1 (2 * k - 1) (by omega)
  rw [ite_eq_right hodd] at hstep
  have hfin : (⟨2 * k - 1 + 1, by omega⟩ : Fin (0 + 2 * k + 1)) = Fin.last (0 + 2 * k) := by
    ext; dsimp; omega
  rw [hfin] at hstep
  have hlt : (σ ⟨2 * k - 1, by omega⟩ : ℕ) < (σ (Fin.last (0 + 2 * k)) : ℕ) := hstep
  rw [hσ.2] at hlt
  omega

private lemma entringerCount_eq_card_filter_last {N m : ℕ} (hm : m ≤ N + 1) :
    entringerCount m (N + 1 - m) =
      (Finset.univ.filter fun τ : Equiv.Perm (Fin (N + 1)) ↦
        τ.IsDownUp ∧
          if Even N then m ≤ (τ (Fin.last N)).val
          else (τ (Fin.last N)).val < m).card := by
  rw [entringerCount_eq_card_isDownUp]
  have hsubst : ∀ {a b : ℕ} (hab : a = b),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (a + 1)) ↦
        σ.IsDownUp ∧ (σ (Fin.last a) : ℕ) = m).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (b + 1)) ↦
        σ.IsDownUp ∧ (σ (Fin.last b) : ℕ) = m).card := by
    rintro a _ rfl; rfl
  rw [hsubst (Nat.add_sub_of_le hm)]
  exact card_isDownUp_filter_last_succ (⟨m, by omega⟩ : Fin (N + 2))

/-- Identification of the `m = 0` edge at odd `n` with the Euler zigzag numbers:
`entringerCount 0 (2 * k + 1) = Nat.eulerZigzag (2 * k + 1)`. -/
theorem entringerCount_zero_odd (k : ℕ) :
    entringerCount 0 (2 * k + 1) = Nat.eulerZigzag (2 * k + 1) := by
  have h := entringerCount_eq_card_filter_last (N := 2 * k) (m := 0) (by omega)
  rw [Nat.sub_zero] at h
  have hev : Even (2 * k) := even_two_mul k
  have hfilt :
      (Finset.univ.filter fun τ : Equiv.Perm (Fin (2 * k + 1)) ↦
        τ.IsDownUp ∧
          if Even (2 * k) then 0 ≤ (τ (Fin.last (2 * k))).val
          else (τ (Fin.last (2 * k))).val < 0) =
      Equiv.Perm.downUpPerms (2 * k + 1) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hev, ↓reduceIte,
      Nat.zero_le, and_true, Equiv.Perm.mem_downUpPerms_iff]
  rw [h, hfilt, Equiv.Perm.card_downUpPerms_eq_card_upDownPerms, Nat.eulerZigzag_def]

/-- Seidel–Entringer recurrence for odd `a + b`:
`entringerCount (a + 1) b - entringerCount a (b + 1) = entringerCount a b`. -/
theorem entringerCount_even_step {a b : ℕ} (ho : Odd (a + b)) :
    (entringerCount (a + 1) b : ℤ) - entringerCount a (b + 1) = entringerCount a b := by
  have hnot : ¬ Even (a + b) := Nat.not_even_iff_odd.mpr ho
  have h1 := entringerCount_eq_card_filter_last (N := a + b) (m := a + 1) (by omega)
  have h2 := entringerCount_eq_card_filter_last (N := a + b) (m := a) (by omega)
  rw [show a + b + 1 - (a + 1) = b by omega] at h1
  rw [show a + b + 1 - a = b + 1 by omega] at h2
  simp only [ite_eq_right hnot] at h1 h2
  have hsplit :
      (Finset.univ.filter fun τ : Equiv.Perm (Fin (a + b + 1)) ↦
        τ.IsDownUp ∧ (τ (Fin.last (a + b))).val < a + 1) =
      (Finset.univ.filter fun τ : Equiv.Perm (Fin (a + b + 1)) ↦
        τ.IsDownUp ∧ (τ (Fin.last (a + b))).val < a) ∪
      (Finset.univ.filter fun τ : Equiv.Perm (Fin (a + b + 1)) ↦
        τ.IsDownUp ∧ (τ (Fin.last (a + b)) : ℕ) = a) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ← and_or_left]
    exact and_congr_right fun _ ↦ by omega
  have hdisj :
      Disjoint
        (Finset.univ.filter fun τ : Equiv.Perm (Fin (a + b + 1)) ↦
          τ.IsDownUp ∧ (τ (Fin.last (a + b))).val < a)
        (Finset.univ.filter fun τ : Equiv.Perm (Fin (a + b + 1)) ↦
          τ.IsDownUp ∧ (τ (Fin.last (a + b)) : ℕ) = a) := by
    rw [Finset.disjoint_left]
    intro τ hτ1 hτ2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ1 hτ2
    have hlt : (τ (Fin.last (a + b)) : ℕ) < a := hτ1.2
    have heq : (τ (Fin.last (a + b)) : ℕ) = a := hτ2.2
    omega
  have hnat : entringerCount (a + 1) b = entringerCount a (b + 1) + entringerCount a b := by
    rw [h1, h2, hsplit, Finset.card_union_of_disjoint hdisj, entringerCount_eq_card_isDownUp a b]
  omega

/-- Seidel–Entringer recurrence for even `a + b`:
`entringerCount a (b + 1) - entringerCount (a + 1) b = entringerCount a b`. -/
theorem entringerCount_odd_step {a b : ℕ} (he : Even (a + b)) :
    (entringerCount a (b + 1) : ℤ) - entringerCount (a + 1) b = entringerCount a b := by
  have h1 := entringerCount_eq_card_filter_last (N := a + b) (m := a) (by omega)
  have h2 := entringerCount_eq_card_filter_last (N := a + b) (m := a + 1) (by omega)
  rw [show a + b + 1 - a = b + 1 by omega] at h1
  rw [show a + b + 1 - (a + 1) = b by omega] at h2
  simp only [ite_eq_left he] at h1 h2
  have hsplit :
      (Finset.univ.filter fun τ : Equiv.Perm (Fin (a + b + 1)) ↦
        τ.IsDownUp ∧ a ≤ (τ (Fin.last (a + b))).val) =
      (Finset.univ.filter fun τ : Equiv.Perm (Fin (a + b + 1)) ↦
        τ.IsDownUp ∧ a + 1 ≤ (τ (Fin.last (a + b))).val) ∪
      (Finset.univ.filter fun τ : Equiv.Perm (Fin (a + b + 1)) ↦
        τ.IsDownUp ∧ (τ (Fin.last (a + b)) : ℕ) = a) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ← and_or_left]
    exact and_congr_right fun _ ↦ by omega
  have hdisj :
      Disjoint
        (Finset.univ.filter fun τ : Equiv.Perm (Fin (a + b + 1)) ↦
          τ.IsDownUp ∧ a + 1 ≤ (τ (Fin.last (a + b))).val)
        (Finset.univ.filter fun τ : Equiv.Perm (Fin (a + b + 1)) ↦
          τ.IsDownUp ∧ (τ (Fin.last (a + b)) : ℕ) = a) := by
    rw [Finset.disjoint_left]
    intro τ hτ1 hτ2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ1 hτ2
    have hle : a + 1 ≤ (τ (Fin.last (a + b)) : ℕ) := hτ1.2
    have heq : (τ (Fin.last (a + b)) : ℕ) = a := hτ2.2
    omega
  have hnat : entringerCount a (b + 1) = entringerCount (a + 1) b + entringerCount a b := by
    rw [h1, h2, hsplit, Finset.card_union_of_disjoint hdisj, entringerCount_eq_card_isDownUp a b]
  omega

end BoundaryAndRecurrences

/-! ### Bivariate exponential generating function for Entringer numbers -/

section GeneratingFunction

private lemma hasSubst_zero_X {R : Type*} [CommRing R] :
    MvPowerSeries.HasSubst (![0, PowerSeries.X] : Fin 2 → PowerSeries R) :=
  MvPowerSeries.HasSubst.zero_X (i := ())

private lemma hasSubst_X_zero {R : Type*} [CommRing R] :
    MvPowerSeries.HasSubst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) :=
  MvPowerSeries.HasSubst.X_zero (i := ())

private lemma hasSubst_X_add_X {R : Type*} [CommRing R] :
    PowerSeries.HasSubst
      (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (by simp)

private lemma derivative_sin_eq {R : Type*} [CommRing R] [Algebra ℚ R] :
    d⁄dX (PowerSeries.sin R) = PowerSeries.cos R := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.sin, PowerSeries.cos,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hodd : ¬ Even (m + m + 1) := Nat.not_even_iff_odd.mpr ⟨m, by omega⟩
    have hev : Even (m + m) := ⟨m, rfl⟩
    rw [ite_eq_right hodd, ite_eq_left hev, show (m + m + 1) / 2 = m by omega,
      show (m + m) / 2 = m by omega,
      show ((m + m : ℕ) + 1 : R) = algebraMap ℚ R ((m + m : ℕ) + 1 : ℚ) by simp, ← map_mul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    have h1 : ((m + m : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    have h2 : ((m + m)! : ℚ) ≠ 0 := by positivity
    field_simp
  · have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
    have hodd : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
    rw [ite_eq_left hev, ite_eq_right hodd, zero_mul]

private lemma derivative_cos_eq {R : Type*} [CommRing R] [Algebra ℚ R] :
    d⁄dX (PowerSeries.cos R) = -PowerSeries.sin R := by
  ext n
  rw [PowerSeries.coeff_derivative, map_neg, PowerSeries.cos, PowerSeries.sin,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hodd : ¬ Even (m + m + 1) := Nat.not_even_iff_odd.mpr ⟨m, by omega⟩
    have hev : Even (m + m) := ⟨m, rfl⟩
    rw [ite_eq_right hodd, ite_eq_left hev, zero_mul, neg_zero]
  · have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
    have hodd : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
    rw [ite_eq_left hev, ite_eq_right hodd, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1) / 2 = m by omega,
      show ((2 * m + 1 : ℕ) + 1 : R) = algebraMap ℚ R ((2 * m + 1 : ℕ) + 1 : ℚ) by
        simp only [map_add, map_natCast, map_one],
      ← map_mul, ← map_neg]
    congr 1
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    have h1 : ((2 * m + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    have h2 : ((2 * m + 1)! : ℚ) ≠ 0 := by positivity
    field_simp

/-- The bivariate exponential generating function of the Entringer numbers:
`∑_{m,n ≥ 0} entringerCount m n * x^m / m! * y^n / n!`. -/
noncomputable def entringerEGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPowerSeries (Fin 2) R :=
  egf2D (fun m n ↦ (entringerCount m n : R))

/-- Definitional formula for `entringerEGF`. -/
theorem entringerEGF_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    entringerEGF R = egf2D (fun m n ↦ (entringerCount m n : R)) := by
  rw [entringerEGF]

/-- Coefficient extraction for `entringerEGF`. -/
@[simp, grind =]
theorem coeff_entringerEGF (R : Type*) [CommRing R] [Algebra ℚ R] (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (entringerEGF R) =
      algebraMap ℚ R (1 / ((d 0)! * (d 1)! : ℚ)) * (entringerCount (d 0) (d 1) : R) := by
  rw [entringerEGF_def, coeff_egf2D]

private lemma evenPart_entringerEGF_eq_egf2D (R : Type*) [CommRing R] [Algebra ℚ R] :
    evenPart (entringerEGF R) =
      egf2D (fun m n ↦ if Even (m + n) then (entringerCount m n : R) else 0) := by
  ext d
  rw [coeff_evenPart, coeff_entringerEGF, coeff_egf2D]
  by_cases he : Even (d 0 + d 1) <;> simp [he]

private lemma oddPart_entringerEGF_eq_egf2D (R : Type*) [CommRing R] [Algebra ℚ R] :
    oddPart (entringerEGF R) =
      egf2D (fun m n ↦ if Odd (m + n) then (entringerCount m n : R) else 0) := by
  ext d
  rw [coeff_oddPart, coeff_entringerEGF, coeff_egf2D]
  by_cases ho : Odd (d 0 + d 1) <;> simp [ho]

/-- Action of `diffOp = ∂₀ - ∂₁` on the even total-degree part of `entringerEGF R`:
`diffOp (evenPart (entringerEGF R)) = oddPart (entringerEGF R)`. -/
theorem diffOp_evenPart_entringerEGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    diffOp (evenPart (entringerEGF R)) = oddPart (entringerEGF R) := by
  rw [evenPart_entringerEGF_eq_egf2D, oddPart_entringerEGF_eq_egf2D, diffOp_egf2D]
  congr 1
  funext a b
  rcases Nat.even_or_odd (a + b) with he | ho
  · have h1 : ¬ Even (a + 1 + b) := by
      rw [Nat.not_even_iff_odd]; obtain ⟨k, hk⟩ := he; exact ⟨k, by omega⟩
    have h2 : ¬ Even (a + (b + 1)) := by
      rw [Nat.not_even_iff_odd]; obtain ⟨k, hk⟩ := he; exact ⟨k, by omega⟩
    have h3 : ¬ Odd (a + b) := Nat.not_odd_iff_even.mpr he
    simp [h1, h2, h3]
  · have h1 : Even (a + 1 + b) := by obtain ⟨k, hk⟩ := ho; exact ⟨k + 1, by omega⟩
    have h2 : Even (a + (b + 1)) := by obtain ⟨k, hk⟩ := ho; exact ⟨k + 1, by omega⟩
    simp only [h1, ↓reduceIte, h2, ho]
    have hstep := congrArg (Int.cast (R := R)) (entringerCount_even_step ho)
    push_cast at hstep
    exact hstep

/-- Action of `diffOp = ∂₀ - ∂₁` on the odd total-degree part of `entringerEGF R`:
`diffOp (oddPart (entringerEGF R)) = -evenPart (entringerEGF R)`. -/
theorem diffOp_oddPart_entringerEGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    diffOp (oddPart (entringerEGF R)) = -evenPart (entringerEGF R) := by
  rw [oddPart_entringerEGF_eq_egf2D, evenPart_entringerEGF_eq_egf2D, diffOp_egf2D]
  ext d
  rw [map_neg, coeff_egf2D, coeff_egf2D, ← mul_neg]
  congr 1
  rcases Nat.even_or_odd (d 0 + d 1) with he | ho
  · have h1 : Odd (d 0 + 1 + d 1) := by obtain ⟨k, hk⟩ := he; exact ⟨k, by omega⟩
    have h2 : Odd (d 0 + (d 1 + 1)) := by obtain ⟨k, hk⟩ := he; exact ⟨k, by omega⟩
    simp only [h1, ↓reduceIte, h2, he]
    have hstep := congrArg (Int.cast (R := R)) (entringerCount_odd_step he)
    push_cast at hstep
    linear_combination -hstep
  · have h1 : ¬ Odd (d 0 + 1 + d 1) := by
      rw [Nat.not_odd_iff_even]; obtain ⟨k, hk⟩ := ho; exact ⟨k + 1, by omega⟩
    have h2 : ¬ Odd (d 0 + (d 1 + 1)) := by
      rw [Nat.not_odd_iff_even]; obtain ⟨k, hk⟩ := ho; exact ⟨k + 1, by omega⟩
    have h3 : ¬ Even (d 0 + d 1) := Nat.not_even_iff_odd.mpr ho
    simp [h1, h2, h3]

/-- Uniqueness for the coupled hyperbolic differential system `diffOp H₁ = H₂`,
`diffOp H₂ = -H₁` with vanishing boundary values at `x = 0` (`![0, PowerSeries.X]`). -/
theorem eq_zero_of_diffOp_pair {R : Type*} [CommRing R] [Algebra ℚ R]
    {H₁ H₂ : MvPowerSeries (Fin 2) R}
    (h₁ : diffOp H₁ = H₂) (h₂ : diffOp H₂ = -H₁)
    (hinit₁ : MvPowerSeries.subst (![0, PowerSeries.X] : Fin 2 → PowerSeries R) H₁ = 0)
    (hinit₂ : MvPowerSeries.subst (![0, PowerSeries.X] : Fin 2 → PowerSeries R) H₂ = 0) :
    H₁ = 0 ∧ H₂ = 0 := by
  have hcoeff : ∀ i j : ℕ,
      MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) H₁ = 0 ∧
        MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) H₂ = 0 := by
    intro i
    induction i with
    | zero =>
      intro j
      simp only [Finsupp.single_zero, zero_add]
      rw [← MvPowerSeries.coeff_subst_zero_X, ← MvPowerSeries.coeff_subst_zero_X,
        hinit₁, hinit₂, map_zero]
      exact ⟨rfl, rfl⟩
    | succ i ih =>
      intro j
      let d : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
      have hd0 : d + Finsupp.single 0 1 = Finsupp.single 0 (i + 1) + Finsupp.single 1 j := by
        ext s; fin_cases s <;> simp [d]
      have hd1 : d + Finsupp.single 1 1 = Finsupp.single 0 i + Finsupp.single 1 (j + 1) := by
        ext s; fin_cases s <;> simp [d]
      have hi_val : d 0 = i := by simp [d]
      have hunit : ((i : R) + 1) * algebraMap ℚ R (1 / ((i + 1 : ℕ) : ℚ)) = 1 := by
        have hcast : ((i : R) + 1) = algebraMap ℚ R ((i + 1 : ℕ) : ℚ) := by
          rw [Nat.cast_add, Nat.cast_one, map_add, map_natCast (algebraMap ℚ R),
            map_one (algebraMap ℚ R)]
        rw [hcast, ← map_mul, mul_one_div_cancel (by positivity), map_one]
      have hc1 := congrArg (MvPowerSeries.coeff d) h₁
      rw [coeff_diffOp, hd0, hd1, hi_val, (ih (j + 1)).1, (ih j).2, zero_mul, sub_zero] at hc1
      have hmul1 := congrArg (· * algebraMap ℚ R (1 / ((i + 1 : ℕ) : ℚ))) hc1
      rw [zero_mul, mul_assoc, hunit, mul_one] at hmul1
      have hc2 := congrArg (MvPowerSeries.coeff d) h₂
      rw [coeff_diffOp, map_neg, hd0, hd1, hi_val, (ih (j + 1)).2, (ih j).1, zero_mul, sub_zero,
        neg_zero] at hc2
      have hmul2 := congrArg (· * algebraMap ℚ R (1 / ((i + 1 : ℕ) : ℚ))) hc2
      rw [zero_mul, mul_assoc, hunit, mul_one] at hmul2
      exact ⟨hmul1, hmul2⟩
  constructor
  · ext d
    have hd : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) :=
      Finsupp.ext fun s ↦ by fin_cases s <;> simp
    rw [hd, (hcoeff (d 0) (d 1)).1, map_zero]
  · ext d
    have hd : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) :=
      Finsupp.ext fun s ↦ by fin_cases s <;> simp
    rw [hd, (hcoeff (d 0) (d 1)).2, map_zero]

private lemma diffOp_subst_X1 {R : Type*} [CommRing R] (f : PowerSeries R) :
    diffOp (f.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)) =
      -(d⁄dX f).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) := by
  have hx1 : PowerSeries.HasSubst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) :=
    PowerSeries.HasSubst.X 1
  rw [diffOp_apply, PowerSeries.pderiv_subst hx1, PowerSeries.pderiv_subst hx1,
    MvPowerSeries.pderiv_X_of_ne (by decide), MvPowerSeries.pderiv_X_self, mul_zero, mul_one,
    zero_sub]

private lemma subst_zero_X_subst_X1 {R : Type*} [CommRing R] (f : PowerSeries R) :
    MvPowerSeries.subst (![0, PowerSeries.X] : Fin 2 → PowerSeries R)
      (f.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)) = f := by
  rw [MvPowerSeries.subst_powerSeriesSubst hasSubst_zero_X (PowerSeries.HasSubst.X 1),
    MvPowerSeries.subst_X hasSubst_zero_X]
  simp [PowerSeries.X_subst]

private lemma subst_zero_X_subst_add {R : Type*} [CommRing R] (f : PowerSeries R) :
    MvPowerSeries.subst (![0, PowerSeries.X] : Fin 2 → PowerSeries R)
      (f.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)) = f := by
  rw [MvPowerSeries.subst_powerSeriesSubst hasSubst_zero_X hasSubst_X_add_X,
    MvPowerSeries.subst_add hasSubst_zero_X, MvPowerSeries.subst_X hasSubst_zero_X,
    MvPowerSeries.subst_X hasSubst_zero_X]
  simp [PowerSeries.X_subst]

private lemma subst_zero_X_evenPart_entringerEGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPowerSeries.subst (![0, PowerSeries.X] : Fin 2 → PowerSeries R)
      (evenPart (entringerEGF R)) = 1 := by
  ext n
  rw [MvPowerSeries.coeff_subst_zero_X, coeff_evenPart, coeff_entringerEGF]
  rcases n with _ | n
  · simp [entringerCount_zero_zero]
  · rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
    simp only [Finsupp.single_apply, one_ne_zero, ↓reduceIte, zero_add]
    rcases Nat.even_or_odd (n + 1) with he | ho
    · rcases he with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by omega
      have hn : n + 1 = 2 * k := by omega
      rw [ite_eq_left ⟨k, hk⟩, hn, entringerCount_zero_even hk1, Nat.cast_zero, mul_zero]
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho)]

private lemma entringerCount_odd_zero (k : ℕ) : entringerCount (2 * k + 1) 0 = 0 := by
  rw [entringerCount_eq_card_isDownUp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ hσ
  have hstep := (Equiv.Perm.isDownUp_iff σ).mp hσ.1 (2 * k) (by omega)
  rw [ite_eq_left (even_two_mul k)] at hstep
  have hlast : (σ ⟨2 * k + 1, by omega⟩ : ℕ) = 2 * k + 1 := by
    simpa [Fin.last] using hσ.2
  have hlt : 2 * k + 1 < (σ ⟨2 * k, by omega⟩ : ℕ) := by
    simpa [hlast] using Fin.lt_def.mp hstep
  have hbound := (σ ⟨2 * k, by omega⟩).isLt
  omega

private lemma subst_X_zero_oddPart_entringerEGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPowerSeries.subst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R)
      (oddPart (entringerEGF R)) = 0 := by
  ext n
  rw [MvPowerSeries.coeff_subst_X_zero, coeff_oddPart, coeff_entringerEGF,
    map_zero (PowerSeries.coeff n)]
  simp only [Finsupp.single_apply, zero_ne_one, ↓reduceIte, add_zero]
  rcases Nat.even_or_odd n with he | ho
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr he)]
  · obtain ⟨k, rfl⟩ := ho
    rw [ite_eq_left (odd_two_mul_add_one k), entringerCount_odd_zero, Nat.cast_zero, mul_zero]

private lemma eq_zero_of_diffOp_pair_mixed {R : Type*} [CommRing R] [Algebra ℚ R]
    {H₁ H₂ : MvPowerSeries (Fin 2) R}
    (h₁ : diffOp H₁ = H₂) (h₂ : diffOp H₂ = -H₁)
    (hinit₁ : MvPowerSeries.subst (![0, PowerSeries.X] : Fin 2 → PowerSeries R) H₁ = 0)
    (hinit₂ : MvPowerSeries.subst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) H₂ = 0) :
    H₁ = 0 ∧ H₂ = 0 := by
  have hdeg : ∀ n i j : ℕ, i + j = n →
      MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) H₁ = 0 ∧
        MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) H₂ = 0 := by
    intro n
    induction n with
    | zero =>
      intro i j hij
      have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst hi; subst hj
      simp only [Finsupp.single_zero, add_zero]
      have hc1 : MvPowerSeries.coeff (Finsupp.single 1 0) H₁ = 0 := by
        rw [← MvPowerSeries.coeff_subst_zero_X, hinit₁, map_zero]
      have hc2 : MvPowerSeries.coeff (Finsupp.single 0 0) H₂ = 0 := by
        rw [← MvPowerSeries.coeff_subst_X_zero, hinit₂, map_zero]
      simpa only [Finsupp.single_zero] using And.intro hc1 hc2
    | succ n ih =>
      have hH1 : ∀ i : ℕ, i ≤ n + 1 →
          MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 (n + 1 - i)) H₁ = 0 := by
        intro i
        induction i with
        | zero =>
          intro _
          simp only [Finsupp.single_zero, zero_add, Nat.sub_zero]
          rw [← MvPowerSeries.coeff_subst_zero_X, hinit₁, map_zero]
        | succ i ihi =>
          intro hi_le
          let j : ℕ := n - i
          have hj_eq : n + 1 - (i + 1) = j := by omega
          have hj1_eq : n + 1 - i = j + 1 := by omega
          rw [hj_eq]
          let d : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
          have hd0 : d + Finsupp.single 0 1 = Finsupp.single 0 (i + 1) + Finsupp.single 1 j := by
            ext s; fin_cases s <;> simp [d]
          have hd1 : d + Finsupp.single 1 1 = Finsupp.single 0 i + Finsupp.single 1 (j + 1) := by
            ext s; fin_cases s <;> simp [d]
          have hi_val : d 0 = i := by simp [d]
          have hunit : ((i : R) + 1) * algebraMap ℚ R (1 / ((i + 1 : ℕ) : ℚ)) = 1 := by
            have hcast : ((i : R) + 1) = algebraMap ℚ R ((i + 1 : ℕ) : ℚ) := by
              rw [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
            rw [hcast, ← map_mul, mul_one_div_cancel (by positivity), map_one]
          have hc := congrArg (MvPowerSeries.coeff d) h₁
          have hprev : MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 (j + 1)) H₁ =
              0 := by
            rw [← hj1_eq]; exact ihi (by omega)
          have hrhs : MvPowerSeries.coeff d H₂ = 0 := (ih i j (by omega)).2
          rw [coeff_diffOp, hd0, hd1, hi_val, hprev, hrhs, zero_mul, sub_zero] at hc
          have hmul := congrArg (· * algebraMap ℚ R (1 / ((i + 1 : ℕ) : ℚ))) hc
          rwa [zero_mul, mul_assoc, hunit, mul_one] at hmul
      have hH2 : ∀ j : ℕ, j ≤ n + 1 →
          MvPowerSeries.coeff (Finsupp.single 0 (n + 1 - j) + Finsupp.single 1 j) H₂ = 0 := by
        intro j
        induction j with
        | zero =>
          intro _
          simp only [Finsupp.single_zero, add_zero, Nat.sub_zero]
          rw [← MvPowerSeries.coeff_subst_X_zero, hinit₂, map_zero]
        | succ j ihj =>
          intro hj_le
          let i : ℕ := n - j
          have hi_eq : n + 1 - (j + 1) = i := by omega
          have hi1_eq : n + 1 - j = i + 1 := by omega
          rw [hi_eq]
          let d : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
          have hd0 : d + Finsupp.single 0 1 = Finsupp.single 0 (i + 1) + Finsupp.single 1 j := by
            ext s; fin_cases s <;> simp [d]
          have hd1 : d + Finsupp.single 1 1 = Finsupp.single 0 i + Finsupp.single 1 (j + 1) := by
            ext s; fin_cases s <;> simp [d]
          have hj_val : d 1 = j := by simp [d]
          have hunit : ((j : R) + 1) * algebraMap ℚ R (1 / ((j + 1 : ℕ) : ℚ)) = 1 := by
            have hcast : ((j : R) + 1) = algebraMap ℚ R ((j + 1 : ℕ) : ℚ) := by
              rw [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
            rw [hcast, ← map_mul, mul_one_div_cancel (by positivity), map_one]
          have hc := congrArg (MvPowerSeries.coeff d) h₂
          have hprev : MvPowerSeries.coeff (Finsupp.single 0 (i + 1) + Finsupp.single 1 j) H₂ =
              0 := by
            rw [← hi1_eq]; exact ihj (by omega)
          have hrhs : MvPowerSeries.coeff d H₁ = 0 := (ih i j (by omega)).1
          rw [coeff_diffOp, map_neg, hd0, hd1, hj_val, hprev, hrhs, zero_mul, zero_sub,
            neg_zero, neg_eq_zero] at hc
          have hmul := congrArg (· * algebraMap ℚ R (1 / ((j + 1 : ℕ) : ℚ))) hc
          rwa [zero_mul, mul_assoc, hunit, mul_one] at hmul
      intro i j hij
      exact ⟨by simpa [show n + 1 - i = j by omega] using hH1 i (by omega),
        by simpa [show n + 1 - j = i by omega] using hH2 j (by omega)⟩
  constructor
  · ext d
    have hd : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) :=
      Finsupp.ext fun s ↦ by fin_cases s <;> simp
    rw [hd, (hdeg (d 0 + d 1) (d 0) (d 1) rfl).1, map_zero]
  · ext d
    have hd : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) :=
      Finsupp.ext fun s ↦ by fin_cases s <;> simp
    rw [hd, (hdeg (d 0 + d 1) (d 0) (d 1) rfl).2, map_zero]

/-- **Bivariate generating function identity `\eqref{e-alt}`** (product form): over any
commutative `ℚ`-algebra `R`,
`entringerEGF R * cos (X 0 + X 1) = cos (X 1) + sin (X 1)`. -/
theorem entringerEGF_mul_cos (R : Type*) [CommRing R] [Algebra ℚ R] :
    entringerEGF R *
        (PowerSeries.cos R).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1) =
      (PowerSeries.cos R).subst (MvPowerSeries.X 1) +
        (PowerSeries.sin R).subst (MvPowerSeries.X 1) := by
  let C12 : MvPowerSeries (Fin 2) R :=
    (PowerSeries.cos R).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1)
  let H₁ : MvPowerSeries (Fin 2) R :=
    C12 * evenPart (entringerEGF R) - (PowerSeries.cos R).subst (MvPowerSeries.X 1)
  let H₂ : MvPowerSeries (Fin 2) R :=
    C12 * oddPart (entringerEGF R) - (PowerSeries.sin R).subst (MvPowerSeries.X 1)
  have hd1 : diffOp H₁ = H₂ := by
    dsimp only [H₁, H₂, C12]
    rw [map_sub, Derivation.leibniz, diffOp_subst_add, smul_zero, add_zero,
      diffOp_evenPart_entringerEGF, diffOp_subst_X1, derivative_cos_eq,
      ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X 1), map_neg,
      PowerSeries.coe_substAlgHom, neg_neg, smul_eq_mul]
  have hd2 : diffOp H₂ = -H₁ := by
    dsimp only [H₁, H₂, C12]
    rw [map_sub, Derivation.leibniz, diffOp_subst_add, smul_zero, add_zero,
      diffOp_oddPart_entringerEGF, diffOp_subst_X1, derivative_sin_eq,
      smul_eq_mul, mul_neg]
    ring
  have hinit1 :
      MvPowerSeries.subst (![0, PowerSeries.X] : Fin 2 → PowerSeries R) H₁ = 0 := by
    dsimp only [H₁, C12]
    rw [MvPowerSeries.subst_sub hasSubst_zero_X, MvPowerSeries.subst_mul hasSubst_zero_X,
      subst_zero_X_subst_add, subst_zero_X_evenPart_entringerEGF, subst_zero_X_subst_X1,
      mul_one, sub_self]
  have hinit2 :
      MvPowerSeries.subst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) H₂ = 0 := by
    dsimp only [H₂, C12]
    rw [MvPowerSeries.subst_sub hasSubst_X_zero, MvPowerSeries.subst_mul hasSubst_X_zero,
      subst_X_zero_oddPart_entringerEGF, mul_zero, zero_sub,
      MvPowerSeries.subst_powerSeriesSubst hasSubst_X_zero (PowerSeries.HasSubst.X 1),
      MvPowerSeries.subst_X hasSubst_X_zero]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    have hsin0 : PowerSeries.constantCoeff (PowerSeries.sin R) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.sin, PowerSeries.coeff_mk]
      simp
    rw [PowerSeries.subst_zero_of_constantCoeff_zero hsin0, neg_zero]
  obtain ⟨hH1, hH2⟩ := eq_zero_of_diffOp_pair_mixed hd1 hd2 hinit1 hinit2
  have heven : C12 * evenPart (entringerEGF R) = (PowerSeries.cos R).subst (MvPowerSeries.X 1) :=
    sub_eq_zero.mp hH1
  have hodd : C12 * oddPart (entringerEGF R) = (PowerSeries.sin R).subst (MvPowerSeries.X 1) :=
    sub_eq_zero.mp hH2
  calc
    entringerEGF R * C12 = C12 * (evenPart (entringerEGF R) + oddPart (entringerEGF R)) := by
      rw [evenPart_add_oddPart, mul_comm]
    _ = C12 * evenPart (entringerEGF R) + C12 * oddPart (entringerEGF R) := mul_add _ _ _
    _ = (PowerSeries.cos R).subst (MvPowerSeries.X 1) +
          (PowerSeries.sin R).subst (MvPowerSeries.X 1) := by
      rw [heven, hodd]

/-- Invertibility of `cos (X 0 + X 1)` in `MvPowerSeries (Fin 2) R`. -/
theorem isUnit_cos_subst_add (R : Type*) [CommRing R] [Algebra ℚ R] :
    IsUnit
      ((PowerSeries.cos R).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 :
        MvPowerSeries (Fin 2) R)) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by simp)]
  have hcc : PowerSeries.constantCoeff (PowerSeries.cos R) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.cos, PowerSeries.coeff_mk]
    simp
  rw [hcc, map_one]
  exact isUnit_one

/-- **Bivariate generating function identity `\eqref{e-alt}`** (unit-inverse form over any
commutative `ℚ`-algebra `R`):
`entringerEGF R = (cos (X 1) + sin (X 1)) * Ring.inverse (cos (X 0 + X 1))`. -/
theorem entringerEGF_eq_mul_inv (R : Type*) [CommRing R] [Algebra ℚ R] :
    entringerEGF R =
      ((PowerSeries.cos R).subst (MvPowerSeries.X 1) +
        (PowerSeries.sin R).subst (MvPowerSeries.X 1)) *
        Ring.inverse ((PowerSeries.cos R).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1)) := by
  rw [← entringerEGF_mul_cos R, mul_assoc,
    Ring.mul_inverse_cancel _ (isUnit_cos_subst_add R), mul_one]

/-- **Bivariate generating function identity `\eqref{e-alt}`** (field-inverse form over any
field `K` of characteristic zero):
`entringerEGF K = (cos (X 1) + sin (X 1)) * (cos (X 0 + X 1))⁻¹`. -/
theorem entringerEGF_eq_div {K : Type*} [Field K] [Algebra ℚ K] :
    entringerEGF K =
      ((PowerSeries.cos K).subst (MvPowerSeries.X 1) +
        (PowerSeries.sin K).subst (MvPowerSeries.X 1)) *
        ((PowerSeries.cos K).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1))⁻¹ := by
  have hne :
      MvPowerSeries.constantCoeff
        ((PowerSeries.cos K).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 :
          MvPowerSeries (Fin 2) K)) ≠ 0 :=
    (isUnit_cos_subst_add K).map MvPowerSeries.constantCoeff |>.ne_zero
  rw [← entringerEGF_mul_cos K, mul_assoc, MvPowerSeries.mul_inv_cancel _ hne, mul_one]

end GeneratingFunction

/-! ### Concrete small values and non-vacuity witnesses -/

section SmallValues

/-- Concrete evaluation: `entringerCount 0 1 = 1`. -/
theorem entringerCount_zero_one : entringerCount 0 1 = 1 := by
  simpa using entringerCount_zero_odd 0

/-- Concrete evaluation: `entringerCount 1 0 = 0`. -/
theorem entringerCount_one_zero : entringerCount 1 0 = 0 := by
  have h01 := entringerCount_zero_one
  have h00 := entringerCount_zero_zero
  have hstep := entringerCount_odd_step (a := 0) (b := 0) Even.zero
  norm_num at hstep
  omega

/-- Concrete evaluation: `entringerCount 0 2 = 0`. -/
theorem entringerCount_zero_two : entringerCount 0 2 = 0 :=
  entringerCount_zero_even (k := 1) le_rfl

/-- Concrete evaluation: `entringerCount 1 1 = 1`. -/
theorem entringerCount_one_one : entringerCount 1 1 = 1 := by
  have h01 := entringerCount_zero_one
  have h02 := entringerCount_zero_two
  have hstep := entringerCount_even_step (a := 0) (b := 1) ⟨0, rfl⟩
  norm_num at hstep
  omega

/-- Concrete evaluation: `entringerCount 2 0 = 1`. -/
theorem entringerCount_two_zero : entringerCount 2 0 = 1 := by
  have h10 := entringerCount_one_zero
  have h11 := entringerCount_one_one
  have hstep := entringerCount_even_step (a := 1) (b := 0) ⟨0, rfl⟩
  norm_num at hstep
  omega

/-- Concrete evaluation: `entringerCount 1 2 = 2`. -/
theorem entringerCount_one_two : entringerCount 1 2 = 2 := by
  have h03 : entringerCount 0 3 = 2 := by
    simpa [Nat.eulerZigzag_three] using entringerCount_zero_odd 1
  have h02 := entringerCount_zero_two
  have hstep := entringerCount_odd_step (a := 0) (b := 2) ⟨1, rfl⟩
  norm_num at hstep
  omega

/-- Concrete evaluation: `entringerCount 2 1 = 1`. -/
theorem entringerCount_two_one : entringerCount 2 1 = 1 := by
  have h12 := entringerCount_one_two
  have h11 := entringerCount_one_one
  have hstep := entringerCount_odd_step (a := 1) (b := 1) ⟨1, rfl⟩
  norm_num at hstep
  omega

/-- Non-vacuity witness: there exists a down-up alternating sequence on `Fin 3 → ℤ`. -/
theorem exists_isAltDownUpSeq : ∃ a : Fin 3 → ℤ, IsAltDownUpSeq a :=
  ⟨![1, -1, 0], by
    rw [isAltDownUpSeq_iff]
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp⟩

/-- Non-tautology witness: there exists a sequence on `Fin 3 → ℤ` that is not down-up
alternating. -/
theorem exists_not_isAltDownUpSeq : ∃ a : Fin 3 → ℤ, ¬ IsAltDownUpSeq a :=
  ⟨![0, 1, 2], fun h ↦ absurd ((isAltDownUpSeq_iff _).mp h 0 (by omega)) (by simp)⟩

end SmallValues

end Papers.arxiv_2411_16113
