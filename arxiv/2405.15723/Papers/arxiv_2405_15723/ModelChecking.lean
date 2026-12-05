module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Abate, Mirco Giacobbe, Yannik
   Schnitzer, "Bisimulation Learning", arXiv:2405.15723, https://arxiv.org/abs/2405.15723.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15723.TransitionSystem

import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith

/-!
# Model Checking for $\mathrm{LTL}_{\setminus \bigcirc}$ and Theorem 1

This module formalizes Section 3.1 of Abate, Giacobbe, and Schnitzer, *Bisimulation Learning*
(`arXiv:2405.15723`, `main.tex`), including:

- Syntax and trajectory/system satisfaction semantics of $\mathrm{LTL}_{\setminus \bigcirc}$
  (`main.tex:378-396`), with derived temporal operators `eventually` ($\lozenge$) and
  `globally` ($\square$).
- Block-boundary stutter equivalence of observation traces and full stutter-invariance of
  $\mathrm{LTL}_{\setminus \bigcirc}$.
- The general Baier–Katoen preservation theorem (`main.tex:413-415`): every divergence-sensitive
  stutter-insensitive bisimulation on any (possibly nondeterministic) labelled transition system
  preserves all $\mathrm{LTL}_{\setminus \bigcirc}$ formulas.
- **Theorem 1** (`thm:divsens`, `main.tex:407-419`): every stutter-insensitive bisimulation on a
  deterministic labelled transition system preserves all $\mathrm{LTL}_{\setminus \bigcirc}$
  formulas.
- **Remark 1** (`fig:ctxnondet`, `main.tex:422-461`): the 3-state nondeterministic counterexample
  showing Theorem 1 fails without determinism / divergence-sensitivity.

## Main definitions

- `LTLFormula`: Formulas of $\mathrm{LTL}_{\setminus \bigcirc}$ (`top`, `atom`, `and`, `not`,
  `untilOp`), together with `eventually` and `globally`.
- `LTLFormula.SatTrace`: Trace satisfaction at position `i : ℕ`.
- `LabelledTransitionSystem.SatTraj` and `LabelledTransitionSystem.Satisfies`: Trajectory and
  system satisfaction (`M ⊨ φ`).
- `StutterEquiv`: Block-based stutter equivalence of infinite observation traces.

## Main results

- `satTrace_zero_iff_of_stutterEquiv`: Stutter-equivalent traces satisfy the same
  $\mathrm{LTL}_{\setminus \bigcirc}$ formulas.
- `satisfies_iff_quotient_of_divergenceSensitive`: Preservation of
  $\mathrm{LTL}_{\setminus \bigcirc}$ under divergence-sensitive stutter-insensitive
  bisimulations on arbitrary transition systems.
- `satisfies_iff_quotient_of_deterministic`: **Theorem 1** (`thm:divsens`).
- `nondetCounterexample_satisfies_eventually_red` and
  `nondetCounterexample_quotient_not_satisfies_eventually_red`: **Remark 1** (`fig:ctxnondet`).
-/

public section

namespace Papers.arxiv_2405_15723

universe u v

/-- Formulas of Linear Temporal Logic without the *next* operator
($\mathrm{LTL}_{\setminus \bigcirc}$) over a type of atomic propositions `AP`
(`main.tex:378-381`). -/
inductive LTLFormula (AP : Type v) : Type v
  /-- The constant formula `true`. -/
  | top : LTLFormula AP
  /-- An atomic proposition `p ∈ AP`. -/
  | atom (p : AP) : LTLFormula AP
  /-- Conjunction `φ₁ ∧ φ₂`. -/
  | and (φ₁ φ₂ : LTLFormula AP) : LTLFormula AP
  /-- Negation `¬ φ`. -/
  | not (φ : LTLFormula AP) : LTLFormula AP
  /-- Until operator `φ₁ U φ₂`. -/
  | untilOp (φ₁ φ₂ : LTLFormula AP) : LTLFormula AP

namespace LTLFormula

variable {AP : Type v}

/-- Derived temporal operator *eventually* (`◇ φ := true U φ`, `main.tex:395`). -/
def eventually (φ : LTLFormula AP) : LTLFormula AP :=
  .untilOp .top φ

/-- Derived temporal operator *globally* (`□ φ := ¬ ◇ ¬ φ`, `main.tex:395`). -/
def globally (φ : LTLFormula AP) : LTLFormula AP :=
  .not (eventually (.not φ))

/-- Trace satisfaction `w, i ⊨ φ` for an observation trace `w : ℕ → Set AP` at position `i : ℕ`
(`main.tex:383-391`). -/
def SatTrace (w : ℕ → Set AP) (i : ℕ) : LTLFormula AP → Prop
  | .top => True
  | .atom p => p ∈ w i
  | .and φ₁ φ₂ => SatTrace w i φ₁ ∧ SatTrace w i φ₂
  | .not φ => ¬ SatTrace w i φ
  | .untilOp φ₁ φ₂ =>
      ∃ k : ℕ, i ≤ k ∧ SatTrace w k φ₂ ∧ ∀ j : ℕ, i ≤ j → j < k → SatTrace w j φ₁

@[simp]
theorem satTrace_top (w : ℕ → Set AP) (i : ℕ) : SatTrace w i .top ↔ True := by
  simp only [SatTrace]

@[simp]
theorem satTrace_atom (w : ℕ → Set AP) (i : ℕ) (p : AP) :
    SatTrace w i (.atom p) ↔ p ∈ w i := by
  simp only [SatTrace]

@[simp]
theorem satTrace_and (w : ℕ → Set AP) (i : ℕ) (φ₁ φ₂ : LTLFormula AP) :
    SatTrace w i (.and φ₁ φ₂) ↔ SatTrace w i φ₁ ∧ SatTrace w i φ₂ := by
  simp only [SatTrace]

@[simp]
theorem satTrace_not (w : ℕ → Set AP) (i : ℕ) (φ : LTLFormula AP) :
    SatTrace w i (.not φ) ↔ ¬ SatTrace w i φ := by
  simp only [SatTrace]

theorem satTrace_untilOp_iff (w : ℕ → Set AP) (i : ℕ) (φ₁ φ₂ : LTLFormula AP) :
    SatTrace w i (.untilOp φ₁ φ₂) ↔
      ∃ k : ℕ, i ≤ k ∧ SatTrace w k φ₂ ∧ ∀ j : ℕ, i ≤ j → j < k → SatTrace w j φ₁ := by
  simp only [SatTrace]

/-- Characterization of `◇ φ` on a trace: `φ` holds at some position `k ≥ i`. -/
theorem satTrace_eventually_iff (w : ℕ → Set AP) (i : ℕ) (φ : LTLFormula AP) :
    SatTrace w i (eventually φ) ↔ ∃ k : ℕ, i ≤ k ∧ SatTrace w k φ := by
  rw [eventually, satTrace_untilOp_iff]
  constructor
  · rintro ⟨k, hik, hk, _⟩
    exact ⟨k, hik, hk⟩
  · rintro ⟨k, hik, hk⟩
    exact ⟨k, hik, hk, fun _ _ _ ↦ trivial⟩

/-- Characterization of `□ φ` on a trace: `φ` holds at all positions `k ≥ i`. -/
theorem satTrace_globally_iff (w : ℕ → Set AP) (i : ℕ) (φ : LTLFormula AP) :
    SatTrace w i (globally φ) ↔ ∀ k : ℕ, i ≤ k → SatTrace w k φ := by
  rw [globally, satTrace_not, satTrace_eventually_iff]
  push Not
  simp only [satTrace_not, Classical.not_not]

/-- Shifting a trace by `d` shifts satisfaction indices by `d`. -/
theorem satTrace_shift (w : ℕ → Set AP) (d : ℕ) (φ : LTLFormula AP) :
    ∀ i : ℕ, SatTrace (fun k ↦ w (k + d)) i φ ↔ SatTrace w (i + d) φ := by
  induction φ with
  | top => intro _; simp only [satTrace_top]
  | atom p => intro _; simp only [satTrace_atom]
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro i
    simp only [satTrace_and, ih₁ i, ih₂ i]
  | not φ ih =>
    intro i
    simp only [satTrace_not, ih i]
  | untilOp φ₁ φ₂ ih₁ ih₂ =>
    intro i
    rw [satTrace_untilOp_iff, satTrace_untilOp_iff]
    constructor
    · rintro ⟨k, hik, hk, hall⟩
      refine ⟨k + d, Nat.add_le_add_right hik d, (ih₂ k).mp hk, fun j hij hjk ↦ ?_⟩
      have hj_ge : d ≤ j := le_trans (Nat.le_add_left d i) hij
      have hsub : j - d + d = j := Nat.sub_add_cancel hj_ge
      have h1 : i ≤ j - d := by omega
      have h2 : j - d < k := by omega
      have hsat := (ih₁ (j - d)).mp (hall (j - d) h1 h2)
      rwa [hsub] at hsat
    · rintro ⟨k, hik, hk, hall⟩
      have hk_ge : d ≤ k := le_trans (Nat.le_add_left d i) hik
      have hksub : k - d + d = k := Nat.sub_add_cancel hk_ge
      refine ⟨k - d, by omega, (ih₂ (k - d)).mpr (by rwa [hksub]), fun j hij hjk ↦ ?_⟩
      exact (ih₁ j).mpr (hall (j + d) (Nat.add_le_add_right hij d) (by omega))

end LTLFormula

/-- Two observation traces `w₁, w₂ : ℕ → Set AP` are stutter-equivalent if there exist strictly
increasing block-boundary sequences `m, n : ℕ → ℕ` starting at `0` such that `w₁` on
`[m r, m (r + 1))` agrees pointwise with `w₂` on `[n r, n (r + 1))` for every `r : ℕ`. -/
def StutterEquiv {AP : Type v} (w₁ w₂ : ℕ → Set AP) : Prop :=
  ∃ m n : ℕ → ℕ,
    m 0 = 0 ∧ n 0 = 0 ∧ StrictMono m ∧ StrictMono n ∧
    ∀ r i j : ℕ, m r ≤ i → i < m (r + 1) → n r ≤ j → j < n (r + 1) → w₁ i = w₂ j

/-- Every natural number `i` belongs to a unique block `[m r, m (r + 1))` of a strictly increasing
sequence `m : ℕ → ℕ` with `m 0 = 0`. -/
private theorem exists_block {m : ℕ → ℕ} (hm0 : m 0 = 0) (hm : StrictMono m) (i : ℕ) :
    ∃ r : ℕ, m r ≤ i ∧ i < m (r + 1) := by
  classical
  have hex : ∃ r : ℕ, i < m (r + 1) :=
    ⟨i, Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (hm.id_le (i + 1))⟩
  have hr_lt : i < m (Nat.find hex + 1) := Nat.find_spec hex
  have hr_le : m (Nat.find hex) ≤ i := by
    rcases hreq : Nat.find hex with _ | r'
    · rw [hm0]
      exact Nat.zero_le i
    · by_contra hlt
      push Not at hlt
      have hlt_find : r' < Nat.find hex := by omega
      exact Nat.find_min hex hlt_find hlt
  exact ⟨Nat.find hex, hr_le, hr_lt⟩

/-- Block index ordering: if `i < m (r' + 1)` and `m r ≤ i`, then `r ≤ r'`. -/
private theorem block_le_of_lt {m : ℕ → ℕ} (hm : StrictMono m) {r r' i : ℕ}
    (hlo : m r ≤ i) (hhi : i < m (r' + 1)) : r ≤ r' := by
  by_contra hgt
  push Not at hgt
  have hle : r' + 1 ≤ r := hgt
  have hmle : m (r' + 1) ≤ m r := hm.monotone hle
  omega

/-- Auxiliary forward direction of stutter-invariance for `untilOp`. -/
private theorem satTrace_untilOp_of_blockEquiv {AP : Type v} {w₁ w₂ : ℕ → Set AP}
    {m n : ℕ → ℕ} (hm0 : m 0 = 0) (hn0 : n 0 = 0) (hm : StrictMono m) (hn : StrictMono n)
    {φ₁ φ₂ : LTLFormula AP}
    (ih₁ : ∀ r i j, m r ≤ i → i < m (r + 1) → n r ≤ j → j < n (r + 1) →
      (φ₁.SatTrace w₁ i ↔ φ₁.SatTrace w₂ j))
    (ih₂ : ∀ r i j, m r ≤ i → i < m (r + 1) → n r ≤ j → j < n (r + 1) →
      (φ₂.SatTrace w₁ i ↔ φ₂.SatTrace w₂ j))
    {r i j : ℕ} (hi_lo : m r ≤ i) (hi_hi : i < m (r + 1))
    (hj_lo : n r ≤ j) (hj_hi : j < n (r + 1))
    (h : (LTLFormula.untilOp φ₁ φ₂).SatTrace w₁ i) :
    (LTLFormula.untilOp φ₁ φ₂).SatTrace w₂ j := by
  rw [LTLFormula.satTrace_untilOp_iff] at h ⊢
  rcases h with ⟨k, hik, hk₂, hall₁⟩
  obtain ⟨r', hr'_lo, hr'_hi⟩ := exists_block hm0 hm k
  have hrr' : r ≤ r' := block_le_of_lt hm (le_trans hi_lo hik) hr'_hi
  rcases eq_or_lt_of_le hrr' with rfl | hlt
  · refine ⟨j, le_refl j, (ih₂ r k j hr'_lo hr'_hi hj_lo hj_hi).mp hk₂, fun l hjl hlj ↦ ?_⟩
    omega
  · have hnr'_gt : j < n r' := lt_of_lt_of_le hj_hi (hn.monotone (Nat.succ_le_of_lt hlt))
    refine ⟨n r', le_of_lt hnr'_gt, ?_, fun l hjl hlr' ↦ ?_⟩
    · exact (ih₂ r' k (n r') hr'_lo hr'_hi (le_refl _) (hn (Nat.lt_succ_self r'))).mp hk₂
    · obtain ⟨r'', hr''_lo, hr''_hi⟩ := exists_block hn0 hn l
      have hr_le_r'' : r ≤ r'' := block_le_of_lt hn (le_trans hj_lo hjl) hr''_hi
      have hr''_lt_r' : r'' < r' := by
        by_contra hge
        push Not at hge
        have : n r' ≤ n r'' := hn.monotone hge
        omega
      rcases eq_or_lt_of_le hr_le_r'' with rfl | hr_lt_r''
      · have hik_lt : i < k := lt_of_lt_of_le hi_hi (le_trans (hm.monotone hlt) hr'_lo)
        exact (ih₁ r i l hi_lo hi_hi hr''_lo hr''_hi).mp (hall₁ i (le_refl i) hik_lt)
      · have hi_le_mr'' : i ≤ m r'' :=
          le_of_lt (lt_of_lt_of_le hi_hi (hm.monotone (Nat.succ_le_of_lt hr_lt_r'')))
        have hmr''_lt_k : m r'' < k :=
          lt_of_lt_of_le (hm (Nat.lt_succ_self r''))
            (le_trans (hm.monotone (Nat.succ_le_of_lt hr''_lt_r')) hr'_lo)
        have hsat := hall₁ (m r'') hi_le_mr'' hmr''_lt_k
        exact (ih₁ r'' (m r'') l (le_refl _) (hm (Nat.lt_succ_self r'')) hr''_lo hr''_hi).mp hsat

/-- Full blockwise stutter-invariance of $\mathrm{LTL}_{\setminus \bigcirc}$ formulas. -/
theorem satTrace_iff_of_blockEquiv {AP : Type v} {w₁ w₂ : ℕ → Set AP}
    {m n : ℕ → ℕ} (hm0 : m 0 = 0) (hn0 : n 0 = 0) (hm : StrictMono m) (hn : StrictMono n)
    (heq : ∀ r i j : ℕ, m r ≤ i → i < m (r + 1) → n r ≤ j → j < n (r + 1) → w₁ i = w₂ j)
    (φ : LTLFormula AP) :
    ∀ r i j : ℕ, m r ≤ i → i < m (r + 1) → n r ≤ j → j < n (r + 1) →
      (φ.SatTrace w₁ i ↔ φ.SatTrace w₂ j) := by
  induction φ with
  | top => intro _ _ _ _ _ _ _; simp only [LTLFormula.satTrace_top]
  | atom p =>
    intro r i j hi_lo hi_hi hj_lo hj_hi
    simp only [LTLFormula.satTrace_atom, heq r i j hi_lo hi_hi hj_lo hj_hi]
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro r i j hi_lo hi_hi hj_lo hj_hi
    simp only [LTLFormula.satTrace_and,
      ih₁ r i j hi_lo hi_hi hj_lo hj_hi, ih₂ r i j hi_lo hi_hi hj_lo hj_hi]
  | not φ ih =>
    intro r i j hi_lo hi_hi hj_lo hj_hi
    simp only [LTLFormula.satTrace_not, ih r i j hi_lo hi_hi hj_lo hj_hi]
  | untilOp φ₁ φ₂ ih₁ ih₂ =>
    intro r i j hi_lo hi_hi hj_lo hj_hi
    constructor
    · exact satTrace_untilOp_of_blockEquiv hm0 hn0 hm hn ih₁ ih₂ hi_lo hi_hi hj_lo hj_hi
    · exact satTrace_untilOp_of_blockEquiv hn0 hm0 hn hm
        (fun r' j' i' hj1 hj2 hi1 hi2 ↦ (ih₁ r' i' j' hi1 hi2 hj1 hj2).symm)
        (fun r' j' i' hj1 hj2 hi1 hi2 ↦ (ih₂ r' i' j' hi1 hi2 hj1 hj2).symm)
        hj_lo hj_hi hi_lo hi_hi

/-- Stutter-equivalent observation traces satisfy the same $\mathrm{LTL}_{\setminus \bigcirc}$
formulas at index `0`. -/
theorem satTrace_zero_iff_of_stutterEquiv {AP : Type v} {w₁ w₂ : ℕ → Set AP}
    (hse : StutterEquiv w₁ w₂) (φ : LTLFormula AP) :
    φ.SatTrace w₁ 0 ↔ φ.SatTrace w₂ 0 := by
  rcases hse with ⟨m, n, hm0, hn0, hm, hn, heq⟩
  have hm1 : 0 < m 1 := by
    have := hm (Nat.zero_lt_one)
    rwa [hm0] at this
  have hn1 : 0 < n 1 := by
    have := hn (Nat.zero_lt_one)
    rwa [hn0] at this
  exact satTrace_iff_of_blockEquiv hm0 hn0 hm hn heq φ 0 0 0
    (by rw [hm0]) hm1 (by rw [hn0]) hn1

namespace LabelledTransitionSystem

variable {S : Type u} {AP : Type v}

/-- Trajectory satisfaction `τ, i ⊨ φ` in a labelled transition system `M`
(`main.tex:383-391`). -/
def SatTraj (M : LabelledTransitionSystem S AP) (τ : ℕ → S) (i : ℕ)
    (φ : LTLFormula AP) : Prop :=
  φ.SatTrace (fun k ↦ M.label (τ k)) i

/-- Characterization of `SatTraj`. -/
theorem satTraj_iff (M : LabelledTransitionSystem S AP) (τ : ℕ → S) (i : ℕ)
    (φ : LTLFormula AP) :
    M.SatTraj τ i φ ↔ φ.SatTrace (fun k ↦ M.label (τ k)) i :=
  Iff.rfl

/-- System satisfaction `M ⊨ φ`: every infinite initialised trajectory `τ` of `M` satisfies
`τ, 0 ⊨ φ` (`main.tex:392-393`). -/
def Satisfies (M : LabelledTransitionSystem S AP) (φ : LTLFormula AP) : Prop :=
  ∀ τ : ℕ → S, M.IsInitTrajectory τ → M.SatTraj τ 0 φ

/-- Characterization of `Satisfies`. -/
theorem satisfies_iff (M : LabelledTransitionSystem S AP) (φ : LTLFormula AP) :
    M.Satisfies φ ↔ ∀ τ : ℕ → S, M.IsInitTrajectory τ → M.SatTraj τ 0 φ :=
  Iff.rfl

/-- Next class-change index along a trajectory `τ` under partition `r`: returns the least `j > i`
where `Quotient.mk r (τ j) ≠ Quotient.mk r (τ i)` if one exists, and `i + 1` otherwise. -/
private noncomputable def nextChange (r : Setoid S) (τ : ℕ → S) (i : ℕ) : ℕ := by
  classical
  exact if h : ∃ j : ℕ, i < j ∧ Quotient.mk r (τ j) ≠ Quotient.mk r (τ i) then
    Nat.find h
  else
    i + 1

private theorem lt_nextChange (r : Setoid S) (τ : ℕ → S) (i : ℕ) :
    i < nextChange r τ i := by
  classical
  unfold nextChange
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact Nat.lt_succ_self i

private theorem nextChange_const {r : Setoid S} {τ : ℕ → S} {i k : ℕ}
    (hik : i ≤ k) (hk : k < nextChange r τ i) :
    Quotient.mk r (τ k) = Quotient.mk r (τ i) := by
  classical
  rcases eq_or_lt_of_le hik with rfl | hlt
  · rfl
  · unfold nextChange at hk
    split_ifs at hk with h
    · by_contra hne
      exact Nat.find_min h hk ⟨hlt, hne⟩
    · omega

/-- Every initialised infinite trajectory of `M` projects to a stutter-equivalent initialised
infinite trajectory of `M/≃` for any label-preserving partition `r`. -/
private theorem exists_quotient_traj_of_concrete (M : LabelledTransitionSystem S AP)
    (r : Setoid S) (hlp : M.IsLabelPreserving r) {τ : ℕ → S} (hτ : M.IsInitTrajectory τ) :
    ∃ σ : ℕ → Quotient r,
      (M.quotient r hlp).IsInitTrajectory σ ∧
      StutterEquiv (fun i ↦ M.label (τ i)) (fun i ↦ (M.quotient r hlp).label (σ i)) := by
  classical
  let m : ℕ → ℕ := fun k ↦ (nextChange r τ)^[k] 0
  have hm0 : m 0 = 0 := rfl
  have hm_succ : ∀ k, m (k + 1) = nextChange r τ (m k) := fun k ↦
    Function.iterate_succ_apply' _ _ _
  have hm_strict : StrictMono m := strictMono_nat_of_lt_succ fun k ↦ by
    rw [hm_succ]
    exact lt_nextChange r τ (m k)
  let σ : ℕ → Quotient r := fun k ↦ Quotient.mk r (τ (m k))
  have hinit : σ 0 ∈ (M.quotient r hlp).init := by
    rw [M.quotient_toTransitionSystem, TransitionSystem.mem_quotient_init_iff_exists]
    exact ⟨τ 0, hτ.mem_init, rfl⟩
  have htraj : (M.quotient r hlp).IsTrajectory σ := by
    rw [TransitionSystem.isTrajectory_iff]
    intro k
    rw [M.quotient_toTransitionSystem]
    have hmk_next : m (k + 1) = nextChange r τ (m k) := hm_succ k
    by_cases hchg : ∃ j : ℕ, m k < j ∧ Quotient.mk r (τ j) ≠ Quotient.mk r (τ (m k))
    · have hspec : m k < m (k + 1) ∧ Quotient.mk r (τ (m (k + 1))) ≠ Quotient.mk r (τ (m k)) := by
        rw [hmk_next]
        unfold nextChange
        split_ifs
        exact Nat.find_spec hchg
      have hne : σ k ≠ σ (k + 1) := hspec.2.symm
      rw [M.toTransitionSystem.mem_quotient_trans_of_ne r hne]
      have hpos : 0 < m (k + 1) := lt_of_le_of_lt (Nat.zero_le _) hspec.1
      let prev : ℕ := m (k + 1) - 1
      have hprev_eq : prev + 1 = m (k + 1) := Nat.sub_add_cancel hpos
      have hprev_lo : m k ≤ prev := by omega
      have hprev_hi : prev < nextChange r τ (m k) := by omega
      have hprev_cls : Quotient.mk r (τ prev) = σ k := nextChange_const hprev_lo hprev_hi
      have hstep : τ (m (k + 1)) ∈ M.trans (τ prev) := by
        rw [← hprev_eq]
        exact hτ.isTrajectory.step prev
      exact ⟨τ prev, hprev_cls, τ (m (k + 1)), hstep, rfl⟩
    · have hconst : ∀ j : ℕ, m k ≤ j → Quotient.mk r (τ j) = Quotient.mk r (τ (m k)) := by
        intro j hj
        rcases eq_or_lt_of_le hj with rfl | hlt
        · rfl
        · by_contra hne
          exact hchg ⟨j, hlt, hne⟩
      have hnext_eq : m (k + 1) = m k + 1 := by
        rw [hmk_next]
        unfold nextChange
        split_ifs
        rfl
      have hσeq : σ (k + 1) = σ k := by
        change Quotient.mk r (τ (m (k + 1))) = Quotient.mk r (τ (m k))
        rw [hnext_eq]
        exact hconst (m k + 1) (Nat.le_succ _)
      rw [hσeq, M.toTransitionSystem.mem_quotient_trans_self_iff r]
      refine ⟨τ (m k), rfl, ?_⟩
      rw [TransitionSystem.isDivergent_iff]
      refine ⟨fun i ↦ τ (i + m k), by simp only [Nat.zero_add],
        hτ.isTrajectory.shift (m k), fun i ↦ ?_⟩
      exact Quotient.exact (hconst (i + m k) (Nat.le_add_left _ _))
  refine ⟨σ, (TransitionSystem.isInitTrajectory_iff _ _).mpr ⟨hinit, htraj⟩,
    m, id, hm0, rfl, hm_strict, strictMono_id, ?_⟩
  intro k i j hi_lo hi_hi hj_lo hj_hi
  have hjk : j = k := by
    change k ≤ j at hj_lo
    change j < k + 1 at hj_hi
    omega
  subst hjk
  dsimp only
  change M.label (τ i) = (M.quotient r hlp).label (Quotient.mk r (τ (m j)))
  rw [M.quotient_label_mk]
  have hcls : Quotient.mk r (τ i) = Quotient.mk r (τ (m j)) := by
    rw [hm_succ] at hi_hi
    exact nextChange_const hi_lo hi_hi
  exact hlp.eq (Quotient.exact hcls)

/-- Data for lifting one step `R → Q` of a quotient trajectory to a non-empty finite
concrete trajectory segment staying in `R` until its endpoint in `Q`. -/
private structure LiftedStep (M : LabelledTransitionSystem S AP) (r : Setoid S)
    (R Q : Quotient r) (u : S) where
  /-- Length minus 1 (so the segment has `extraLen + 1 ≥ 1` transitions). -/
  extraLen : ℕ
  /-- Finite trajectory `path : Fin (extraLen + 2) → S`. -/
  path : Fin (extraLen + 2) → S
  /-- Validity as a finite trajectory of `M`. -/
  isValid : M.IsFiniteTrajectory path
  /-- Starts at `u`. -/
  start_eq : path 0 = u
  /-- All intermediate states (before the last) belong to `R`. -/
  stay_in_src : ∀ i : Fin (extraLen + 1), Quotient.mk r (path i.castSucc) = R
  /-- The final state belongs to `Q`. -/
  end_in_dst : Quotient.mk r (path ⟨extraLen + 1, Nat.lt_succ_self _⟩) = Q

/-- Construct a `LiftedStep` from any concrete state `u ∈ R` across a quotient edge
`Q ∈ (M/≃).trans R` when `r` is a divergence-sensitive stutter-insensitive bisimulation. -/
private noncomputable def liftQuotientStep {M : LabelledTransitionSystem S AP} {r : Setoid S}
    (hbis : M.IsStutterInsensitiveBisimulation r) (hdiv : M.IsDivergenceSensitive r)
    {R Q : Quotient r} (hQ : Q ∈ (M.toTransitionSystem.quotient r).trans R)
    (u : S) (hu : Quotient.mk r u = R) : LiftedStep M r R Q u := by
  classical
  have hex : Nonempty (LiftedStep M r R Q u) := by
    by_cases hRQ : R = Q
    · subst hRQ
      rw [M.toTransitionSystem.mem_quotient_trans_self_iff r] at hQ
      rcases hQ with ⟨s, hsR, hsdiv⟩
      have hsu : r s u := Quotient.exact (hsR.trans hu.symm)
      have hudiv : M.IsDivergent r u := hdiv.of_rel hsu hsdiv
      rw [TransitionSystem.isDivergent_iff] at hudiv
      rcases hudiv with ⟨τ, h0, hτ, hstay⟩
      let p : Fin 2 → S := fun i ↦ if i.val = 0 then u else τ 1
      refine ⟨⟨0, p, ?_, rfl, ?_, ?_⟩⟩
      · rw [TransitionSystem.isFiniteTrajectory_iff]
        intro ⟨i, hi⟩
        have hi0 : i = 0 := Nat.lt_one_iff.mp hi
        subst hi0
        have hstep := hτ.step 0
        rw [h0] at hstep
        exact hstep
      · intro ⟨i, hi⟩
        have hi0 : i = 0 := Nat.lt_one_iff.mp hi
        subst hi0
        exact hu
      · exact (Quotient.sound (hstay 1)).trans hu
    · rw [M.toTransitionSystem.mem_quotient_trans_of_ne r hRQ] at hQ
      rcases hQ with ⟨s, hsR, s', hs'mem, hs'Q⟩
      have hsu : r s u := Quotient.exact (hsR.trans hu.symm)
      have hsne : ¬ r s s' := fun h ↦ hRQ (hsR.symm.trans ((Quotient.sound h).trans hs'Q))
      obtain ⟨k, τ, hτ, h0, hstay, hend⟩ :=
        ((M.isStutterInsensitiveBisimulation_iff r).mp hbis).2 hsu hs'mem hsne
      have hkpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · exfalso
          have h0' : τ ⟨0, Nat.lt_succ_self 0⟩ = u := h0
          rw [h0'] at hend
          exact hsne (r.trans hsu hend)
        · exact hpos
      let d : ℕ := k - 1
      have hdk : d + 1 = k := Nat.sub_add_cancel hkpos
      let p : Fin (d + 2) → S := fun i ↦ τ ⟨i.val, by omega⟩
      refine ⟨⟨d, p, ?_, ?_, ?_, ?_⟩⟩
      · rw [TransitionSystem.isFiniteTrajectory_iff]
        intro ⟨i, hi⟩
        exact hτ.step ⟨i, by omega⟩
      · exact h0
      · intro ⟨i, hi⟩
        have hst := hstay ⟨i, by omega⟩
        exact (Quotient.sound hst).trans hsR
      · have hlast : p ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ = τ ⟨k, Nat.lt_succ_self k⟩ := by
          change τ ⟨d + 1, _⟩ = τ ⟨k, _⟩
          congr 1
          exact Fin.ext hdk
        rw [hlast]
        exact (Quotient.sound hend).trans hs'Q
  exact Classical.choice hex

/-- Sequence of concrete anchor states `anchor k ∈ σ k` obtained by iteratively lifting
each quotient transition step. -/
private noncomputable def liftAnchor {M : LabelledTransitionSystem S AP} {r : Setoid S}
    (hbis : M.IsStutterInsensitiveBisimulation r) (hdiv : M.IsDivergenceSensitive r)
    {σ : ℕ → Quotient r}
    (hσ_step : ∀ k : ℕ, σ (k + 1) ∈ (M.toTransitionSystem.quotient r).trans (σ k))
    (s₀ : S) (hs₀ : Quotient.mk r s₀ = σ 0) :
    ∀ k : ℕ, { u : S // Quotient.mk r u = σ k }
  | 0 => ⟨s₀, hs₀⟩
  | k + 1 =>
    let prev := liftAnchor hbis hdiv hσ_step s₀ hs₀ k
    let blk := liftQuotientStep hbis hdiv (hσ_step k) prev.1 prev.2
    ⟨blk.path ⟨blk.extraLen + 1, Nat.lt_succ_self _⟩, blk.end_in_dst⟩

/-- Cumulative block lengths along a lifted quotient trajectory. -/
private noncomputable def liftOffset {M : LabelledTransitionSystem S AP} {r : Setoid S}
    (hbis : M.IsStutterInsensitiveBisimulation r) (hdiv : M.IsDivergenceSensitive r)
    {σ : ℕ → Quotient r}
    (hσ_step : ∀ k : ℕ, σ (k + 1) ∈ (M.toTransitionSystem.quotient r).trans (σ k))
    (s₀ : S) (hs₀ : Quotient.mk r s₀ = σ 0) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let prev := liftAnchor hbis hdiv hσ_step s₀ hs₀ k
    let blk := liftQuotientStep hbis hdiv (hσ_step k) prev.1 prev.2
    liftOffset hbis hdiv hσ_step s₀ hs₀ k + (blk.extraLen + 1)

/-- Every initialised infinite trajectory of `M/≃` lifts to a stutter-equivalent initialised
infinite trajectory of `M` when `r` is a divergence-sensitive stutter-insensitive bisimulation. -/
private theorem exists_concrete_traj_of_quotient (M : LabelledTransitionSystem S AP)
    (r : Setoid S) (hbis : M.IsStutterInsensitiveBisimulation r)
    (hdiv : M.IsDivergenceSensitive r) {σ : ℕ → Quotient r}
    (hσ : (M.quotient r hbis.isLabelPreserving).IsInitTrajectory σ) :
    ∃ τ : ℕ → S,
      M.IsInitTrajectory τ ∧
      StutterEquiv (fun i ↦ M.label (τ i))
        (fun i ↦ (M.quotient r hbis.isLabelPreserving).label (σ i)) := by
  classical
  have hinit0 : ∃ s ∈ M.init, Quotient.mk r s = σ 0 := by
    have h := hσ.mem_init
    rw [M.quotient_toTransitionSystem, TransitionSystem.mem_quotient_init_iff_exists] at h
    exact h
  let s₀ : S := hinit0.choose
  have hs₀_init : s₀ ∈ M.init := hinit0.choose_spec.1
  have hs₀_cls : Quotient.mk r s₀ = σ 0 := hinit0.choose_spec.2
  have hσ_step : ∀ k : ℕ, σ (k + 1) ∈ (M.toTransitionSystem.quotient r).trans (σ k) := by
    intro k
    have h := hσ.isTrajectory.step k
    rwa [M.quotient_toTransitionSystem] at h
  let anchor := liftAnchor hbis hdiv hσ_step s₀ hs₀_cls
  let block : ∀ k : ℕ, LiftedStep M r (σ k) (σ (k + 1)) (anchor k).1 :=
    fun k ↦ liftQuotientStep hbis hdiv (hσ_step k) (anchor k).1 (anchor k).2
  have hblock_end : ∀ k : ℕ,
      (block k).path ⟨(block k).extraLen + 1, Nat.lt_succ_self _⟩ = (anchor (k + 1)).1 :=
    fun _ ↦ rfl
  let m := liftOffset hbis hdiv hσ_step s₀ hs₀_cls
  have hm0 : m 0 = 0 := rfl
  have hm_succ : ∀ k : ℕ, m (k + 1) = m k + ((block k).extraLen + 1) := fun _ ↦ rfl
  have hm_strict : StrictMono m := strictMono_nat_of_lt_succ fun k ↦ by
    rw [hm_succ]
    omega
  have huniq : ∀ i k₁ k₂ : ℕ,
      m k₁ ≤ i → i < m (k₁ + 1) → m k₂ ≤ i → i < m (k₂ + 1) → k₁ = k₂ := by
    intro i k₁ k₂ h1a h1b h2a h2b
    exact le_antisymm (block_le_of_lt hm_strict h1a h2b) (block_le_of_lt hm_strict h2a h1b)
  let blkIdx : ℕ → ℕ := fun i ↦ (exists_block hm0 hm_strict i).choose
  have hblk_lo : ∀ i : ℕ, m (blkIdx i) ≤ i := fun i ↦ (exists_block hm0 hm_strict i).choose_spec.1
  have hblk_hi : ∀ i : ℕ, i < m (blkIdx i + 1) :=
    fun i ↦ (exists_block hm0 hm_strict i).choose_spec.2
  have hblk_eq : ∀ {i k : ℕ}, m k ≤ i → i < m (k + 1) → blkIdx i = k :=
    fun hlo hhi ↦ huniq _ _ _ (hblk_lo _) (hblk_hi _) hlo hhi
  let τ : ℕ → S := fun i ↦
    (block (blkIdx i)).path ⟨i - m (blkIdx i), by
      have hhi := hblk_hi i
      rw [hm_succ] at hhi
      omega⟩
  have hτ_at : ∀ {i k : ℕ} (hlo : m k ≤ i) (hhi : i < m (k + 1)),
      τ i = (block k).path ⟨i - m k, by rw [hm_succ] at hhi; omega⟩ := by
    intro i k hlo hhi
    have hk : blkIdx i = k := hblk_eq hlo hhi
    dsimp only [τ]
    generalize_proofs hpf
    revert hpf
    rw [hk]
    intro _
    rfl
  have hτ0 : τ 0 = s₀ := by
    have h0lt : 0 < m 1 := by
      rw [hm_succ, hm0]
      omega
    rw [hτ_at (le_refl 0) h0lt]
    have hidx0 : (⟨0 - m 0, by rw [hm_succ] at h0lt; omega⟩ : Fin ((block 0).extraLen + 2)) = 0 :=
      Fin.ext (by simp [hm0])
    rw [hidx0]
    exact (block 0).start_eq
  have hτ_traj : M.IsTrajectory τ := by
    rw [TransitionSystem.isTrajectory_iff]
    intro i
    let k := blkIdx i
    have hlo : m k ≤ i := hblk_lo i
    have hhi : i < m (k + 1) := hblk_hi i
    have hτi := hτ_at hlo hhi
    have hstep_valid :
        (block k).path ⟨(i - m k) + 1, by rw [hm_succ] at hhi; omega⟩ ∈
          M.trans ((block k).path ⟨i - m k, by rw [hm_succ] at hhi; omega⟩) :=
      (block k).isValid.step ⟨i - m k, by rw [hm_succ] at hhi; omega⟩
    rw [← hτi] at hstep_valid
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hhi) with hlt_next | heq_next
    · have hτi1 := hτ_at (le_trans hlo (Nat.le_succ i)) hlt_next
      have hidx : i + 1 - m k = (i - m k) + 1 := by omega
      have hEq :
          τ (i + 1) = (block k).path ⟨(i - m k) + 1, by rw [hm_succ] at hhi; omega⟩ := by
        rw [hτi1]
        congr 1
        exact Fin.ext hidx
      rwa [hEq]
    · have heq_next' : i + 1 = m (k + 1) := heq_next
      have hnext_hi : i + 1 < m (k + 2) := by
        rw [heq_next', hm_succ (k + 1)]
        omega
      have hτi1 := hτ_at (le_of_eq heq_next'.symm) hnext_hi
      have hsub0 : i + 1 - m (k + 1) = 0 := by omega
      have hτi1_eq : τ (i + 1) = (anchor (k + 1)).1 := by
        rw [hτi1]
        have : (⟨i + 1 - m (k + 1), by rw [hm_succ] at hnext_hi; omega⟩ :
            Fin ((block (k + 1)).extraLen + 2)) = 0 := Fin.ext hsub0
        rw [this]
        exact (block (k + 1)).start_eq
      have hlast_idx : (i - m k) + 1 = (block k).extraLen + 1 := by
        rw [hm_succ] at heq_next'
        omega
      have hlast_eq :
          (block k).path ⟨(i - m k) + 1, by rw [hm_succ] at hhi; omega⟩ =
            (anchor (k + 1)).1 := by
        rw [← hblock_end k]
        congr 1
        exact Fin.ext hlast_idx
      rw [hτi1_eq, ← hlast_eq]
      exact hstep_valid
  refine ⟨τ, (TransitionSystem.isInitTrajectory_iff _ _).mpr ⟨by rw [hτ0]; exact hs₀_init, hτ_traj⟩,
    m, id, hm0, rfl, hm_strict, strictMono_id, ?_⟩
  intro k i j hi_lo hi_hi hj_lo hj_hi
  have hjk : j = k := by
    change k ≤ j at hj_lo
    change j < k + 1 at hj_hi
    omega
  subst hjk
  dsimp only
  rw [hτ_at hi_lo hi_hi]
  have hcls :
      Quotient.mk r ((block j).path ⟨i - m j, by rw [hm_succ] at hi_hi; omega⟩) = σ j :=
    (block j).stay_in_src ⟨i - m j, by rw [hm_succ] at hi_hi; omega⟩
  have hlab := M.quotient_label_mk r hbis.isLabelPreserving
    ((block j).path ⟨i - m j, by rw [hm_succ] at hi_hi; omega⟩)
  rw [hcls] at hlab
  exact hlab.symm

/-- General Baier–Katoen preservation theorem (`main.tex:413-415`): any divergence-sensitive
stutter-insensitive bisimulation `r` on any (possibly nondeterministic) labelled transition system
`M` preserves satisfaction of every $\mathrm{LTL}_{\setminus \bigcirc}$ formula. -/
theorem satisfies_iff_quotient_of_divergenceSensitive (M : LabelledTransitionSystem S AP)
    (r : Setoid S) (hbis : M.IsStutterInsensitiveBisimulation r)
    (hdiv : M.IsDivergenceSensitive r) (φ : LTLFormula AP) :
    M.Satisfies φ ↔ (M.quotient r hbis.isLabelPreserving).Satisfies φ := by
  constructor
  · intro hM σ hσ
    obtain ⟨τ, hτ, hse⟩ := exists_concrete_traj_of_quotient M r hbis hdiv hσ
    exact (satTrace_zero_iff_of_stutterEquiv hse φ).mp (hM τ hτ)
  · intro hQ τ hτ
    obtain ⟨σ, hσ, hse⟩ := exists_quotient_traj_of_concrete M r hbis.isLabelPreserving hτ
    exact (satTrace_zero_iff_of_stutterEquiv hse φ).mpr (hQ σ hσ)

/-- **Theorem 1** (`thm:divsens`, `main.tex:407-419`): Let `M` be a deterministic labelled
transition system. If `r` is a stutter-insensitive bisimulation on `M`, then `M ⊨ φ` iff
`M/r ⊨ φ` for every $\mathrm{LTL}_{\setminus \bigcirc}$ formula `φ`. -/
theorem satisfies_iff_quotient_of_deterministic (M : LabelledTransitionSystem S AP)
    (hdet : M.IsDeterministic) (r : Setoid S)
    (hbis : M.IsStutterInsensitiveBisimulation r) (φ : LTLFormula AP) :
    M.Satisfies φ ↔ (M.quotient r hbis.isLabelPreserving).Satisfies φ :=
  satisfies_iff_quotient_of_divergenceSensitive M r hbis
    (isDivergenceSensitive_of_stutterInsensitiveBisimulation hdet hbis) φ

end LabelledTransitionSystem

/-! ## Remark 1 (`fig:ctxnondet`): Nondeterministic Counterexample -/

/-- States of the 3-state nondeterministic counterexample in Remark 1 (`fig:ctxnondet`,
`main.tex:422-461`). -/
inductive NondetState
  /-- Blue state with self-loop and transition to `s₂`. -/
  | s0
  /-- Initial blue state transitioning only to `s₂`. -/
  | s1
  /-- Red absorbing state. -/
  | s2
  deriving DecidableEq

/-- Atomic propositions of Remark 1 (`fig:ctxnondet`). -/
inductive NondetAP
  /-- Blue observation. -/
  | blue
  /-- Red observation. -/
  | red
  deriving DecidableEq

/-- The 3-state nondeterministic labelled transition system `M` of Remark 1
(`fig:ctxnondet`, `main.tex:429-443`). -/
def nondetCounterexampleTS : LabelledTransitionSystem NondetState NondetAP where
  init := {NondetState.s1}
  trans
    | .s0 => {.s0, .s2}
    | .s1 => {.s2}
    | .s2 => {.s2}
  nonblocking := by
    intro s
    cases s
    · exact ⟨.s0, Or.inl rfl⟩
    · exact ⟨.s2, rfl⟩
    · exact ⟨.s2, rfl⟩
  label
    | .s0 => {.blue}
    | .s1 => {.blue}
    | .s2 => {.red}

/-- The partition `≃` on `nondetCounterexampleTS` grouping `{s0, s1}` and `{s2}`
(`fig:ctxnondet`, dashed edge). -/
def nondetCounterexampleSetoid : Setoid NondetState :=
  Setoid.ker (fun s : NondetState ↦ match s with | .s0 => false | .s1 => false | .s2 => true)

/-- `nondetCounterexampleTS` is not deterministic (`s0` transitions to both `s0` and `s2`). -/
theorem nondetCounterexample_not_deterministic :
    ¬ nondetCounterexampleTS.IsDeterministic := by
  intro hdet
  have hsub := (TransitionSystem.isDeterministic_iff_subsingleton _).mp hdet .s0
  have h0 : NondetState.s0 ∈ nondetCounterexampleTS.trans .s0 := Or.inl rfl
  have h2 : NondetState.s2 ∈ nondetCounterexampleTS.trans .s0 := Or.inr rfl
  have heq := hsub h0 h2
  cases heq

/-- Helper constructing a 1-step finite trajectory in `nondetCounterexampleTS` from `t` to `s2`. -/
private theorem nondet_step_to_s2 {s t : NondetState} (hst : nondetCounterexampleSetoid s t)
    (ht : NondetState.s2 ∈ nondetCounterexampleTS.trans t) :
    ∃ (k : ℕ) (τ : Fin (k + 1) → NondetState),
      nondetCounterexampleTS.IsFiniteTrajectory τ ∧
      τ 0 = t ∧
      (∀ i : Fin k, nondetCounterexampleSetoid (τ i.castSucc) s) ∧
      nondetCounterexampleSetoid (τ ⟨k, Nat.lt_succ_self k⟩) .s2 := by
  refine ⟨1, fun i ↦ if i.val = 0 then t else .s2, ?_, rfl, ?_, rfl⟩
  · rw [TransitionSystem.isFiniteTrajectory_iff]
    intro ⟨i, hi⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    exact ht
  · intro ⟨i, hi⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    exact nondetCounterexampleSetoid.symm hst

/-- The partition `nondetCounterexampleSetoid` is a stutter-insensitive bisimulation on
`nondetCounterexampleTS` (Remark 1, `fig:ctxnondet`). -/
theorem nondetCounterexample_isStutterInsensitiveBisimulation :
    nondetCounterexampleTS.IsStutterInsensitiveBisimulation nondetCounterexampleSetoid := by
  rw [LabelledTransitionSystem.isStutterInsensitiveBisimulation_iff]
  refine ⟨?_, ?_⟩
  · rw [LabelledTransitionSystem.isLabelPreserving_iff]
    intro s t hst
    cases s <;> cases t <;> first | rfl | cases hst
  · intro s s' t hst hs' hne
    cases s
    · rcases hs' with rfl | rfl
      · exact absurd rfl hne
      · cases t
        · exact nondet_step_to_s2 hst (Or.inr rfl)
        · exact nondet_step_to_s2 hst rfl
        · cases hst
    · cases hs'
      cases t
      · exact nondet_step_to_s2 hst (Or.inr rfl)
      · exact nondet_step_to_s2 hst rfl
      · cases hst
    · cases hs'
      exact absurd rfl hne

/-- The partition `nondetCounterexampleSetoid` is not divergence-sensitive (`s0` diverges
while `s1` does not; Remark 1, `fig:ctxnondet`). -/
theorem nondetCounterexample_not_divergenceSensitive :
    ¬ nondetCounterexampleTS.IsDivergenceSensitive nondetCounterexampleSetoid := by
  intro hdiv
  have hs0_traj : nondetCounterexampleTS.IsTrajectory (fun _ ↦ .s0) :=
    (TransitionSystem.isTrajectory_iff _ _).mpr (fun _ ↦ Or.inl rfl)
  have hs0_div : nondetCounterexampleTS.IsDivergent nondetCounterexampleSetoid .s0 :=
    (TransitionSystem.isDivergent_iff _ _ _).mpr ⟨fun _ ↦ .s0, rfl, hs0_traj, fun _ ↦ rfl⟩
  have hs1_div : nondetCounterexampleTS.IsDivergent nondetCounterexampleSetoid .s1 :=
    hdiv.of_rel (rfl : nondetCounterexampleSetoid .s0 .s1) hs0_div
  rw [TransitionSystem.isDivergent_iff] at hs1_div
  rcases hs1_div with ⟨τ, h0, hτ, hstay⟩
  have h1 : τ 1 = .s2 := by
    have := hτ.step 0
    rw [h0] at this
    exact this
  have hrel : nondetCounterexampleSetoid (τ 1) .s1 := hstay 1
  rw [h1] at hrel
  cases hrel

/-- In Remark 1 (`fig:ctxnondet`), `M ⊨ ◇ red` holds because every initialised trajectory starts
at `s1` and enters `s2` at step `1`. -/
theorem nondetCounterexample_satisfies_eventually_red :
    nondetCounterexampleTS.Satisfies (LTLFormula.eventually (.atom .red)) := by
  intro τ hτ
  rw [LabelledTransitionSystem.satTraj_iff, LTLFormula.satTrace_eventually_iff]
  have h0 : τ 0 = .s1 := hτ.mem_init
  have h1 : τ 1 = .s2 := by
    have := hτ.isTrajectory.step 0
    rw [h0] at this
    exact this
  refine ⟨1, Nat.zero_le 1, ?_⟩
  rw [LTLFormula.satTrace_atom, h1]
  rfl

/-- In Remark 1 (`fig:ctxnondet`), `M/≃ ⊭ ◇ red` because the quotient class `R = {s0, s1}`
has a self-loop induced by the divergent state `s0`. -/
theorem nondetCounterexample_quotient_not_satisfies_eventually_red :
    ¬ (nondetCounterexampleTS.quotient nondetCounterexampleSetoid
        nondetCounterexample_isStutterInsensitiveBisimulation.isLabelPreserving).Satisfies
      (LTLFormula.eventually (.atom .red)) := by
  intro hQ
  let Q := nondetCounterexampleTS.quotient nondetCounterexampleSetoid
    nondetCounterexample_isStutterInsensitiveBisimulation.isLabelPreserving
  let R : Quotient nondetCounterexampleSetoid := Quotient.mk nondetCounterexampleSetoid .s1
  have hR_init : R ∈ Q.init := by
    rw [LabelledTransitionSystem.quotient_toTransitionSystem,
      TransitionSystem.mem_quotient_init_iff_exists]
    exact ⟨.s1, rfl, rfl⟩
  have hR_loop : R ∈ Q.trans R := by
    rw [LabelledTransitionSystem.quotient_toTransitionSystem,
      TransitionSystem.mem_quotient_trans_self_iff]
    have hs0_traj : nondetCounterexampleTS.IsTrajectory (fun _ ↦ .s0) :=
      (TransitionSystem.isTrajectory_iff _ _).mpr (fun _ ↦ Or.inl rfl)
    refine ⟨.s0, Quotient.sound (rfl : nondetCounterexampleSetoid .s0 .s1), ?_⟩
    exact (TransitionSystem.isDivergent_iff _ _ _).mpr ⟨fun _ ↦ .s0, rfl, hs0_traj, fun _ ↦ rfl⟩
  have hR_traj : Q.IsInitTrajectory (fun _ ↦ R) :=
    (TransitionSystem.isInitTrajectory_iff _ _).mpr
      ⟨hR_init, (TransitionSystem.isTrajectory_iff _ _).mpr (fun _ ↦ hR_loop)⟩
  have hsat := hQ (fun _ ↦ R) hR_traj
  rw [LabelledTransitionSystem.satTraj_iff, LTLFormula.satTrace_eventually_iff] at hsat
  rcases hsat with ⟨k, _, hk⟩
  rw [LTLFormula.satTrace_atom] at hk
  change NondetAP.red ∈ Q.label (Quotient.mk nondetCounterexampleSetoid .s1) at hk
  rw [LabelledTransitionSystem.quotient_label_mk] at hk
  cases hk

end Papers.arxiv_2405_15723
