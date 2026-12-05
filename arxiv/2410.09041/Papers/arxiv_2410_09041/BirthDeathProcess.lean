module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Beckman, Heyrim Cho, Linh Huynh,
   "Inferring birth versus death dynamics for ecological interactions in stochastic
   heterogeneous populations", arXiv:2410.09041 (v1), https://arxiv.org/abs/2410.09041v1, DOI:
   https://doi.org/10.1007/s11538-025-01477-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# General $n$-Type Birth-Death Processes and Infinitesimal Transition Probabilities

Continuous-time Markov birth-death processes with $n$ interacting subpopulations on $\mathbb{Z}^n$,
state-dependent birth and death rates $(\lambda_k, \mu_k)_{k=1}^n$, total outgoing transition rates
$\eta_{\mathrm{total}}$, finite-box continuous-time Markov jump realizations via
`ProbabilityTheory.jumpGenerator` and `ProbabilityTheory.jumpSemigroup`, and the small-$\Delta t$
infinitesimal transition probability expansion.

## Main declarations

* `Papers.arxiv_2410_09041.unitStep`, `Papers.arxiv_2410_09041.IsNonnegState`: standard basis
  unit step vectors $\boldsymbol{e}_k \in \mathbb{Z}^n$ and nonnegative population count states.
* `Papers.arxiv_2410_09041.BirthDeathRates`,
  `Papers.arxiv_2410_09041.constBirthDeathRates`,
  `Papers.arxiv_2410_09041.twoTypeConstBirthDeathRates`,
  `Papers.arxiv_2410_09041.totalRate`, `Papers.arxiv_2410_09041.totalRate_fin_two`:
  state-dependent birth and death rate structure, total outgoing rate $\eta_{\mathrm{total}}$, and
  two-type expansion.
* `Papers.arxiv_2410_09041.BoxState`, `Papers.arxiv_2410_09041.boxToInt`,
  `Papers.arxiv_2410_09041.boxSucc`, `Papers.arxiv_2410_09041.boxPred`,
  `Papers.arxiv_2410_09041.boxJumpKernel`, `Papers.arxiv_2410_09041.boxRateMatrix`,
  `Papers.arxiv_2410_09041.boxSemigroup`: finite-box state space $\{0, \dots, M\}^n$,
  nearest-neighbor birth/death transitions, jump rate kernel, conservative generator matrix, and
  Markov transition semigroup.
* `Papers.arxiv_2410_09041.isLittleO_boxSemigroup_self`,
  `Papers.arxiv_2410_09041.isLittleO_boxSemigroup_boxSucc`,
  `Papers.arxiv_2410_09041.isLittleO_boxSemigroup_boxPred`,
  `Papers.arxiv_2410_09041.isLittleO_boxSemigroup_other`,
  `Papers.arxiv_2410_09041.HasInfinitesimalBirthDeathExpansion`,
  `Papers.arxiv_2410_09041.hasInfinitesimalBirthDeathExpansion_box`,
  `Papers.arxiv_2410_09041.twoTypeConstBirthDeathRates_box_witness`: infinitesimal
  transition probability expansion as $\Delta t \to 0^+$ and two-type benchmark instantiation.

## Source correspondence

- `revised_unmarked_May2025.tex`:
  Section 2.1 and Figure 1.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter
open scoped Topology

namespace Papers.arxiv_2410_09041

/-! ### State space and unit step vectors -/

/-- The $k$-th standard unit step vector $\boldsymbol{e}_k \in \mathbb{Z}^n$. -/
def unitStep {n : ℕ} (k : Fin n) : Fin n → ℤ := fun j ↦ if j = k then 1 else 0

/-- Definitional expansion of `unitStep`. -/
theorem unitStep_def {n : ℕ} (k : Fin n) :
    unitStep k = fun j ↦ if j = k then 1 else 0 := rfl

/-- Evaluating `unitStep k` at its own coordinate yields `1`. -/
@[simp]
theorem unitStep_self {n : ℕ} (k : Fin n) : unitStep k k = 1 := by
  simp [unitStep]

/-- Evaluating `unitStep k` at any distinct coordinate `j ≠ k` yields `0`. -/
@[simp]
theorem unitStep_ne {n : ℕ} {j k : Fin n} (h : j ≠ k) : unitStep k j = 0 := by
  simp [unitStep, h]

/-- Every unit step vector is nonzero. -/
@[simp]
theorem unitStep_ne_zero {n : ℕ} (k : Fin n) : unitStep k ≠ 0 := by
  intro h
  have hk := congr_fun h k
  simp at hk

/-- Injectivity of the standard unit step map `k ↦ unitStep k`. -/
@[simp]
theorem unitStep_inj {n : ℕ} {j k : Fin n} : unitStep j = unitStep k ↔ j = k := by
  constructor
  · intro h
    have hj := congr_fun h j
    by_cases hjk : j = k
    · exact hjk
    · simp [hjk] at hj
  · rintro rfl
    rfl

/-- Adding a unit step vector changes the state. -/
theorem add_unitStep_ne_self {n : ℕ} (x : Fin n → ℤ) (k : Fin n) : x + unitStep k ≠ x := by
  intro h
  have hk := congr_fun h k
  simp at hk

/-- Subtracting a unit step vector changes the state. -/
theorem sub_unitStep_ne_self {n : ℕ} (x : Fin n → ℤ) (k : Fin n) : x - unitStep k ≠ x := by
  intro h
  have hk := congr_fun h k
  simp at hk

/-- Adding a unit step vector never equals subtracting a unit step vector. -/
@[simp]
theorem add_unitStep_ne_sub_unitStep {n : ℕ} (x : Fin n → ℤ) (j k : Fin n) :
    x + unitStep j ≠ x - unitStep k := by
  intro h
  have hj := congr_fun h j
  by_cases hjk : j = k
  · subst hjk
    simp at hj
    omega
  · simp [hjk] at hj

/-- Injectivity of adding a unit step vector from a base state `x`. -/
theorem add_unitStep_inj {n : ℕ} (x : Fin n → ℤ) (j k : Fin n) :
    x + unitStep j = x + unitStep k ↔ j = k := by
  simp

/-- Injectivity of subtracting a unit step vector from a base state `x`. -/
theorem sub_unitStep_inj {n : ℕ} (x : Fin n → ℤ) (j k : Fin n) :
    x - unitStep j = x - unitStep k ↔ j = k := by
  simp

/-- Predicate asserting that all subpopulation counts of `x : Fin n → ℤ` are nonnegative. -/
def IsNonnegState {n : ℕ} (x : Fin n → ℤ) : Prop := ∀ k, 0 ≤ x k

/-- Definitional expansion of `IsNonnegState`. -/
theorem isNonnegState_def {n : ℕ} (x : Fin n → ℤ) :
    IsNonnegState x = (∀ k, 0 ≤ x k) := rfl

/-- Characterization of `IsNonnegState` via coordinatewise nonnegativity. -/
@[simp, grind =]
theorem isNonnegState_iff {n : ℕ} (x : Fin n → ℤ) :
    IsNonnegState x ↔ ∀ k, 0 ≤ x k := Iff.rfl

/-- Birth of an individual of type `k` preserves nonnegativity of the state. -/
theorem isNonnegState_add_unitStep {n : ℕ} {x : Fin n → ℤ} (hx : IsNonnegState x) (k : Fin n) :
    IsNonnegState (x + unitStep k) := by
  intro j
  by_cases hjk : j = k
  · subst hjk
    simp only [Pi.add_apply, unitStep_self]
    linarith [hx j]
  · simp [hjk, hx j]

/-- Death of an individual of type `k` preserves nonnegativity when `x k ≠ 0`. -/
theorem isNonnegState_sub_unitStep {n : ℕ} {x : Fin n → ℤ} (hx : IsNonnegState x)
    {k : Fin n} (hk : x k ≠ 0) : IsNonnegState (x - unitStep k) := by
  intro j
  by_cases hjk : j = k
  · subst hjk
    simp only [Pi.sub_apply, unitStep_self]
    have hxj := hx j
    omega
  · simp [hjk, hx j]

/-! ### Birth-death rate functions and total outgoing transition rate -/

/-- State-dependent birth and death transition rates $(\lambda_k, \mu_k)_{k=1}^n$ on $\mathbb{Z}^n$,
requiring nonnegativity of all rates and vanishing death rate $\mu_k(\boldsymbol{N}) = 0$
whenever $N_k = 0$. -/
@[ext]
structure BirthDeathRates (n : ℕ) where
  /-- State-dependent birth transition rate $\lambda_k(\boldsymbol{N})$ for subtype $k$. -/
  birthRate : (Fin n → ℤ) → Fin n → ℝ
  /-- State-dependent death transition rate $\mu_k(\boldsymbol{N})$ for subtype $k$. -/
  deathRate : (Fin n → ℤ) → Fin n → ℝ
  birthRate_nonneg : ∀ x k, 0 ≤ birthRate x k
  deathRate_nonneg : ∀ x k, 0 ≤ deathRate x k
  deathRate_eq_zero_of_zero : ∀ x k, x k = 0 → deathRate x k = 0

/-- Pointwise nonnegativity of birth rates. -/
@[simp]
theorem birthRate_nonneg_apply {n : ℕ} (rates : BirthDeathRates n) (x : Fin n → ℤ) (k : Fin n) :
    0 ≤ rates.birthRate x k :=
  rates.birthRate_nonneg x k

/-- Pointwise nonnegativity of death rates. -/
@[simp]
theorem deathRate_nonneg_apply {n : ℕ} (rates : BirthDeathRates n) (x : Fin n → ℤ) (k : Fin n) :
    0 ≤ rates.deathRate x k :=
  rates.deathRate_nonneg x k

/-- Vanishing of the death rate of species `k` when its population count is zero. -/
@[simp]
theorem deathRate_apply_zero {n : ℕ} (rates : BirthDeathRates n) (x : Fin n → ℤ) (k : Fin n)
    (hx : x k = 0) : rates.deathRate x k = 0 :=
  rates.deathRate_eq_zero_of_zero x k hx

/-- Constant-rate birth-death process on $\mathbb{Z}^n$ with zero death rate on empty
subpopulations. -/
noncomputable def constBirthDeathRates {n : ℕ} (b d : Fin n → ℝ)
    (hb : ∀ k, 0 ≤ b k) (hd : ∀ k, 0 ≤ d k) : BirthDeathRates n where
  birthRate := fun _ k ↦ b k
  deathRate := fun x k ↦ if x k = 0 then 0 else d k
  birthRate_nonneg := fun _ k ↦ hb k
  deathRate_nonneg := fun x k ↦ by split_ifs; exacts [le_rfl, hd k]
  deathRate_eq_zero_of_zero := fun _ k hx ↦ by simp [hx]

/-- Evaluation of the birth rate of `constBirthDeathRates`. -/
@[simp]
theorem constBirthDeathRates_birthRate {n : ℕ} (b d : Fin n → ℝ)
    (hb : ∀ k, 0 ≤ b k) (hd : ∀ k, 0 ≤ d k) (x : Fin n → ℤ) (k : Fin n) :
    (constBirthDeathRates b d hb hd).birthRate x k = b k := rfl

/-- Evaluation of the death rate of `constBirthDeathRates`. -/
@[simp]
theorem constBirthDeathRates_deathRate {n : ℕ} (b d : Fin n → ℝ)
    (hb : ∀ k, 0 ≤ b k) (hd : ∀ k, 0 ≤ d k) (x : Fin n → ℤ) (k : Fin n) :
    (constBirthDeathRates b d hb hd).deathRate x k = if x k = 0 then 0 else d k := rfl

/-- Total outgoing transition rate
$\eta_{\mathrm{total}}(\boldsymbol{N}) = \sum_{k=1}^n (\lambda_k(\boldsymbol{N}) +
\mu_k(\boldsymbol{N}))$. -/
noncomputable def totalRate {n : ℕ} (rates : BirthDeathRates n) (x : Fin n → ℤ) : ℝ :=
  ∑ k : Fin n, (rates.birthRate x k + rates.deathRate x k)

/-- Definitional expansion of `totalRate`. -/
theorem totalRate_def {n : ℕ} (rates : BirthDeathRates n) (x : Fin n → ℤ) :
    totalRate rates x = ∑ k : Fin n, (rates.birthRate x k + rates.deathRate x k) := rfl

/-- Nonnegativity of the total outgoing transition rate. -/
theorem totalRate_nonneg {n : ℕ} (rates : BirthDeathRates n) (x : Fin n → ℤ) :
    0 ≤ totalRate rates x :=
  Finset.sum_nonneg fun k _ ↦ add_nonneg (rates.birthRate_nonneg x k) (rates.deathRate_nonneg x k)

/-- Explicit four-transition expansion of `totalRate` for $n = 2$ subpopulations. -/
theorem totalRate_fin_two (rates : BirthDeathRates 2) (x : Fin 2 → ℤ) :
    totalRate rates x =
      (rates.birthRate x 0 + rates.deathRate x 0) + (rates.birthRate x 1 + rates.deathRate x 1) :=
  Fin.sum_univ_two _

/-- Non-degenerate two-type constant-rate birth-death benchmark with strictly positive birth
and death rates on both subtypes. -/
noncomputable def twoTypeConstBirthDeathRates : BirthDeathRates 2 :=
  constBirthDeathRates ![2, 3] ![1, 4]
    (fun k ↦ by fin_cases k <;> norm_num)
    (fun k ↦ by fin_cases k <;> norm_num)

/-- At any state with both subpopulations nonzero, `twoTypeConstBirthDeathRates` has strictly
positive total transition rate `10`. -/
theorem twoTypeConstBirthDeathRates_totalRate_pos {x : Fin 2 → ℤ}
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) :
    totalRate twoTypeConstBirthDeathRates x = 10 ∧
      0 < totalRate twoTypeConstBirthDeathRates x := by
  rw [totalRate_fin_two]
  simp [twoTypeConstBirthDeathRates, hx0, hx1]
  norm_num

/-! ### Finite-box continuous-time Markov jump realization -/

/-- Bounded state space $\{0, \dots, M\}^n$ for finite-state Markov jump truncation. -/
abbrev BoxState (n M : ℕ) : Type := Fin n → Fin (M + 1)

/-- Canonical embedding of a finite-box state into $\mathbb{Z}^n$. -/
def boxToInt {n M : ℕ} (x : BoxState n M) : Fin n → ℤ := fun k ↦ (x k : ℤ)

/-- Definitional expansion of `boxToInt`. -/
theorem boxToInt_def {n M : ℕ} (x : BoxState n M) :
    boxToInt x = fun k ↦ (x k : ℤ) := rfl

/-- Coordinatewise evaluation of `boxToInt`. -/
@[simp, grind =]
theorem boxToInt_apply {n M : ℕ} (x : BoxState n M) (k : Fin n) :
    boxToInt x k = (x k : ℤ) := rfl

/-- Injectivity of the box-to-lattice embedding `boxToInt`. -/
theorem boxToInt_injective {n M : ℕ} : Function.Injective (boxToInt (n := n) (M := M)) := by
  intro x y h
  ext k
  exact Int.ofNat.inj (congr_fun h k)

/-- Characterization of equality after `boxToInt`. -/
@[simp]
theorem boxToInt_inj {n M : ℕ} (x y : BoxState n M) : boxToInt x = boxToInt y ↔ x = y :=
  boxToInt_injective.eq_iff

/-- Every embedded box state has nonnegative coordinates. -/
theorem isNonnegState_boxToInt {n M : ℕ} (x : BoxState n M) : IsNonnegState (boxToInt x) :=
  fun k ↦ Int.natCast_nonneg (x k)

/-- Incrementing coordinate `k` of a box state when `(x k : ℕ) < M`. -/
def boxSucc {n M : ℕ} (x : BoxState n M) (k : Fin n) (hk : (x k : ℕ) < M) : BoxState n M :=
  Function.update x k ⟨(x k : ℕ) + 1, Nat.succ_lt_succ hk⟩

/-- Decrementing coordinate `k` of a box state when `0 < (x k : ℕ)`. -/
def boxPred {n M : ℕ} (x : BoxState n M) (k : Fin n) (hk : 0 < (x k : ℕ)) : BoxState n M :=
  Function.update x k
    ⟨(x k : ℕ) - 1, Nat.lt_trans (Nat.pred_lt (Nat.pos_iff_ne_zero.mp hk)) (x k).isLt⟩

/-- Embedding `boxSucc x k hk` into $\mathbb{Z}^n$ shifts `boxToInt x` by `+ unitStep k`. -/
theorem boxToInt_boxSucc {n M : ℕ} (x : BoxState n M) (k : Fin n) (hk : (x k : ℕ) < M) :
    boxToInt (boxSucc x k hk) = boxToInt x + unitStep k := by
  ext j
  by_cases hjk : j = k
  · subst hjk
    simp [boxSucc, Nat.cast_add]
  · simp [boxSucc, hjk]

/-- Embedding `boxPred x k hk` into $\mathbb{Z}^n$ shifts `boxToInt x` by `- unitStep k`. -/
theorem boxToInt_boxPred {n M : ℕ} (x : BoxState n M) (k : Fin n) (hk : 0 < (x k : ℕ)) :
    boxToInt (boxPred x k hk) = boxToInt x - unitStep k := by
  ext j
  by_cases hjk : j = k
  · subst hjk
    simp only [boxToInt_apply, boxPred, Function.update_self, Pi.sub_apply, unitStep_self]
    omega
  · simp [boxPred, hjk]

/-- Birth step `boxSucc x k hk` is distinct from `x`. -/
@[simp]
theorem boxSucc_ne_self {n M : ℕ} (x : BoxState n M) (k : Fin n) (hk : (x k : ℕ) < M) :
    boxSucc x k hk ≠ x := by
  intro h
  exact add_unitStep_ne_self (boxToInt x) k (by rw [← boxToInt_boxSucc x k hk, h])

/-- Death step `boxPred x k hk` is distinct from `x`. -/
@[simp]
theorem boxPred_ne_self {n M : ℕ} (x : BoxState n M) (k : Fin n) (hk : 0 < (x k : ℕ)) :
    boxPred x k hk ≠ x := by
  intro h
  exact sub_unitStep_ne_self (boxToInt x) k (by rw [← boxToInt_boxPred x k hk, h])

/-- A birth step never equals a death step from the same box state `x`. -/
@[simp]
theorem boxSucc_ne_boxPred {n M : ℕ} (x : BoxState n M) (j k : Fin n)
    (hj : (x j : ℕ) < M) (hk : 0 < (x k : ℕ)) :
    boxSucc x j hj ≠ boxPred x k hk := by
  intro h
  exact add_unitStep_ne_sub_unitStep (boxToInt x) j k
    (by rw [← boxToInt_boxSucc x j hj, ← boxToInt_boxPred x k hk, h])

/-- Symmetric form of `boxSucc_ne_boxPred`. -/
@[simp]
theorem boxPred_ne_boxSucc {n M : ℕ} (x : BoxState n M) (j k : Fin n)
    (hj : 0 < (x j : ℕ)) (hk : (x k : ℕ) < M) :
    boxPred x j hj ≠ boxSucc x k hk :=
  (boxSucc_ne_boxPred x k j hk hj).symm

/-- Injectivity of `boxSucc` in the species index `k`. -/
@[simp]
theorem boxSucc_inj {n M : ℕ} {x : BoxState n M} {j k : Fin n}
    {hj : (x j : ℕ) < M} {hk : (x k : ℕ) < M} :
    boxSucc x j hj = boxSucc x k hk ↔ j = k := by
  constructor
  · intro h
    exact (add_unitStep_inj (boxToInt x) j k).mp
      (by rw [← boxToInt_boxSucc x j hj, ← boxToInt_boxSucc x k hk, h])
  · rintro rfl
    rfl

/-- Injectivity of `boxPred` in the species index `k`. -/
@[simp]
theorem boxPred_inj {n M : ℕ} {x : BoxState n M} {j k : Fin n}
    {hj : 0 < (x j : ℕ)} {hk : 0 < (x k : ℕ)} :
    boxPred x j hj = boxPred x k hk ↔ j = k := by
  constructor
  · intro h
    exact (sub_unitStep_inj (boxToInt x) j k).mp
      (by rw [← boxToInt_boxPred x j hj, ← boxToInt_boxPred x k hk, h])
  · rintro rfl
    rfl

/-- Nearest-neighbor continuous-time jump rate kernel on `BoxState n M`. -/
noncomputable def boxJumpKernel {n M : ℕ} (rates : BirthDeathRates n)
    (x y : BoxState n M) : ℝ :=
  ∑ k : Fin n,
    ((if h : (x k : ℕ) < M then
        if y = boxSucc x k h then rates.birthRate (boxToInt x) k else 0
      else 0) +
     (if h : 0 < (x k : ℕ) then
        if y = boxPred x k h then rates.deathRate (boxToInt x) k else 0
      else 0))

/-- Definitional expansion of `boxJumpKernel`. -/
theorem boxJumpKernel_def {n M : ℕ} (rates : BirthDeathRates n) (x y : BoxState n M) :
    boxJumpKernel rates x y =
      ∑ k : Fin n,
        ((if h : (x k : ℕ) < M then
            if y = boxSucc x k h then rates.birthRate (boxToInt x) k else 0
          else 0) +
         (if h : 0 < (x k : ℕ) then
            if y = boxPred x k h then rates.deathRate (boxToInt x) k else 0
          else 0)) := rfl

/-- Pointwise nonnegativity of `boxJumpKernel`. -/
theorem boxJumpKernel_nonneg {n M : ℕ} (rates : BirthDeathRates n) (x y : BoxState n M) :
    0 ≤ boxJumpKernel rates x y := by
  refine Finset.sum_nonneg fun k _ ↦ add_nonneg ?_ ?_
  · split_ifs
    · exact rates.birthRate_nonneg _ _
    · exact le_rfl
    · exact le_rfl
  · split_ifs
    · exact rates.deathRate_nonneg _ _
    · exact le_rfl
    · exact le_rfl

/-- `boxJumpKernel rates` has nonnegative off-diagonal entries. -/
theorem hasNonnegOffDiag_boxJumpKernel {n M : ℕ} (rates : BirthDeathRates n) :
    ProbabilityTheory.HasNonnegOffDiag (boxJumpKernel (M := M) rates) :=
  ProbabilityTheory.hasNonnegOffDiag_of_nonneg (boxJumpKernel_nonneg rates)

/-- Any state `y` that is neither a `boxSucc` nor a `boxPred` neighbor of `x` has jump rate `0`. -/
theorem boxJumpKernel_eq_zero_of_ne {n M : ℕ} (rates : BirthDeathRates n) {x y : BoxState n M}
    (hsucc : ∀ (k : Fin n) (h : (x k : ℕ) < M), y ≠ boxSucc x k h)
    (hpred : ∀ (k : Fin n) (h : 0 < (x k : ℕ)), y ≠ boxPred x k h) :
    boxJumpKernel rates x y = 0 := by
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hb : (if h : (x k : ℕ) < M then
      if y = boxSucc x k h then rates.birthRate (boxToInt x) k else 0 else 0) = 0 := by
    split_ifs with hlt heq
    · exact absurd heq (hsucc k hlt)
    · rfl
    · rfl
  have hd : (if h : 0 < (x k : ℕ) then
      if y = boxPred x k h then rates.deathRate (boxToInt x) k else 0 else 0) = 0 := by
    split_ifs with hpos heq
    · exact absurd heq (hpred k hpos)
    · rfl
    · rfl
  rw [hb, hd, add_zero]

/-- Diagonal entries of `boxJumpKernel` vanish identically. -/
@[simp]
theorem boxJumpKernel_self {n M : ℕ} (rates : BirthDeathRates n) (x : BoxState n M) :
    boxJumpKernel rates x x = 0 :=
  boxJumpKernel_eq_zero_of_ne rates
    (fun k h ↦ (boxSucc_ne_self x k h).symm)
    (fun k h ↦ (boxPred_ne_self x k h).symm)

/-- Transition rate from `x` to `boxSucc x k hlt` equals $\lambda_k(x)$. -/
theorem boxJumpKernel_boxSucc {n M : ℕ} (rates : BirthDeathRates n)
    (x : BoxState n M) (k : Fin n) (hlt : (x k : ℕ) < M) :
    boxJumpKernel rates x (boxSucc x k hlt) = rates.birthRate (boxToInt x) k := by
  rw [boxJumpKernel_def, Finset.sum_eq_single k]
  · simp [hlt]
  · intro j _ hjk
    have hb : (if h : (x j : ℕ) < M then
        if boxSucc x k hlt = boxSucc x j h then rates.birthRate (boxToInt x) j else 0
        else 0) = 0 := by
      split_ifs with h heq
      · exact absurd (boxSucc_inj.mp heq).symm hjk
      · rfl
      · rfl
    have hd : (if h : 0 < (x j : ℕ) then
        if boxSucc x k hlt = boxPred x j h then rates.deathRate (boxToInt x) j else 0
        else 0) = 0 := by
      split_ifs with h heq
      · exact absurd heq (boxSucc_ne_boxPred x k j hlt h)
      · rfl
      · rfl
    rw [hb, hd, add_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Transition rate from `x` to `boxPred x k hpos` equals $\mu_k(x)$. -/
theorem boxJumpKernel_boxPred {n M : ℕ} (rates : BirthDeathRates n)
    (x : BoxState n M) (k : Fin n) (hpos : 0 < (x k : ℕ)) :
    boxJumpKernel rates x (boxPred x k hpos) = rates.deathRate (boxToInt x) k := by
  rw [boxJumpKernel_def, Finset.sum_eq_single k]
  · simp [hpos]
  · intro j _ hjk
    have hb : (if h : (x j : ℕ) < M then
        if boxPred x k hpos = boxSucc x j h then rates.birthRate (boxToInt x) j else 0
        else 0) = 0 := by
      split_ifs with h heq
      · exact absurd heq (boxPred_ne_boxSucc x k j hpos h)
      · rfl
      · rfl
    have hd : (if h : 0 < (x j : ℕ) then
        if boxPred x k hpos = boxPred x j h then rates.deathRate (boxToInt x) j else 0
        else 0) = 0 := by
      split_ifs with h heq
      · exact absurd (boxPred_inj.mp heq).symm hjk
      · rfl
      · rfl
    rw [hb, hd, add_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- At any interior box state `x`, the sum of outgoing rates equals
`totalRate rates (boxToInt x)`. -/
theorem sum_boxJumpKernel_interior {n M : ℕ} (rates : BirthDeathRates n)
    {x : BoxState n M} (hx : ∀ k, 0 < (x k : ℕ) ∧ (x k : ℕ) < M) :
    ∑ y : BoxState n M, boxJumpKernel rates x y = totalRate rates (boxToInt x) := by
  simp_rw [boxJumpKernel_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_add_distrib]
  have hb : (∑ y : BoxState n M, if h : (x k : ℕ) < M then
      if y = boxSucc x k h then rates.birthRate (boxToInt x) k else 0 else 0) =
      rates.birthRate (boxToInt x) k := by
    simp [(hx k).2]
  have hd : (∑ y : BoxState n M, if h : 0 < (x k : ℕ) then
      if y = boxPred x k h then rates.deathRate (boxToInt x) k else 0 else 0) =
      rates.deathRate (boxToInt x) k := by
    simp [(hx k).1]
  rw [hb, hd]

/-! ### Markov jump generator, transition semigroup, and infinitesimal expansion -/

/-- Conservative zero-row-sum rate matrix associated with `boxJumpKernel rates`. -/
noncomputable def boxRateMatrix {n M : ℕ} (rates : BirthDeathRates n) :
    Matrix (BoxState n M) (BoxState n M) ℝ :=
  ProbabilityTheory.jumpRateMatrix (boxJumpKernel rates)

/-- Definitional expansion of `boxRateMatrix`. -/
theorem boxRateMatrix_def {n M : ℕ} (rates : BirthDeathRates n) :
    boxRateMatrix (M := M) rates =
      ProbabilityTheory.jumpRateMatrix (boxJumpKernel (M := M) rates) := rfl

/-- Continuous-time Markov jump semigroup $P_t = \exp(t L)$ on `BoxState n M → ℝ`. -/
noncomputable def boxSemigroup {n M : ℕ} (rates : BirthDeathRates n) (t : ℝ) :
    (BoxState n M → ℝ) →L[ℝ] (BoxState n M → ℝ) :=
  ProbabilityTheory.jumpSemigroup (boxJumpKernel rates) t

/-- Definitional expansion of `boxSemigroup`. -/
theorem boxSemigroup_def {n M : ℕ} (rates : BirthDeathRates n) (t : ℝ) :
    boxSemigroup (M := M) rates t =
      ProbabilityTheory.jumpSemigroup (boxJumpKernel (M := M) rates) t := rfl

/-- At `t = 0`, `boxSemigroup rates 0` acts as the identity on observables. -/
@[simp]
theorem boxSemigroup_zero_apply {n M : ℕ} (rates : BirthDeathRates n) (f : BoxState n M → ℝ) :
    boxSemigroup rates 0 f = f :=
  ProbabilityTheory.jumpSemigroup_zero_apply (boxJumpKernel rates) f

/-- Nonnegativity preservation of `boxSemigroup` for `0 ≤ t`. -/
theorem boxSemigroup_nonneg {n M : ℕ} (rates : BirthDeathRates n) {t : ℝ} (ht : 0 ≤ t)
    {f : BoxState n M → ℝ} (hf : ∀ y, 0 ≤ f y) (x : BoxState n M) :
    0 ≤ boxSemigroup rates t f x :=
  ProbabilityTheory.jumpSemigroup_nonneg (hasNonnegOffDiag_boxJumpKernel rates) ht hf x

/-- Row sums of transition probabilities under `boxSemigroup` equal `1`. -/
theorem sum_boxSemigroup_row_eq_one {n M : ℕ} (rates : BirthDeathRates n) (t : ℝ)
    (x : BoxState n M) :
    ∑ y : BoxState n M, boxSemigroup rates t (fun z ↦ if z = y then 1 else 0) x = 1 := by
  have hsum : (∑ y : BoxState n M, fun z : BoxState n M ↦ if z = y then (1 : ℝ) else 0) =
      fun _ ↦ 1 := by
    ext z
    simp
  have hmap : (∑ y : BoxState n M, boxSemigroup rates t (fun z ↦ if z = y then 1 else 0)) x =
      boxSemigroup rates t (fun _ ↦ 1) x := by
    rw [← map_sum, hsum]
  rw [Finset.sum_apply] at hmap
  rw [hmap, boxSemigroup_def, ProbabilityTheory.jumpSemigroup_const]

/-- Pointwise Kolmogorov time derivative of `boxSemigroup`. -/
theorem hasDerivAt_boxSemigroup {n M : ℕ} (rates : BirthDeathRates n)
    (f : BoxState n M → ℝ) (x : BoxState n M) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ boxSemigroup rates t f x)
      (ProbabilityTheory.jumpGenerator (boxJumpKernel rates) (boxSemigroup rates t₀ f) x) t₀ :=
  ProbabilityTheory.hasDerivAt_jumpSemigroup (boxJumpKernel rates) f x t₀

private lemma isLittleO_boxSemigroup_indicator {n M : ℕ} (rates : BirthDeathRates n)
    (x y : BoxState n M) :
    (fun dt : ℝ ↦ boxSemigroup rates dt (fun z ↦ if z = y then 1 else 0) x -
      ((if x = y then (1 : ℝ) else 0) +
        ProbabilityTheory.jumpGenerator (boxJumpKernel rates)
          (fun z ↦ if z = y then 1 else 0) x * dt)) =o[𝓝[>] 0] id := by
  let f : BoxState n M → ℝ := fun z ↦ if z = y then 1 else 0
  have hd := hasDerivAt_boxSemigroup rates f x 0
  rw [boxSemigroup_zero_apply] at hd
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hlo := hd.isLittleO.mono hsub
  refine hlo.congr' (Eventually.of_forall fun dt ↦ ?_) (Eventually.of_forall fun dt ↦ ?_)
  · simp only [f, boxSemigroup_zero_apply, sub_zero, smul_eq_mul, mul_comm dt]
    ring
  · simp

private lemma jumpGenerator_boxJumpKernel_self {n M : ℕ} (rates : BirthDeathRates n)
    (x : BoxState n M) :
    ProbabilityTheory.jumpGenerator (boxJumpKernel rates)
      (fun z ↦ if z = x then 1 else 0) x =
      -∑ z : BoxState n M, boxJumpKernel rates x z := by
  rw [ProbabilityTheory.jumpGenerator_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hzx : z = x
  · subst hzx
    simp
  · simp [hzx]

private lemma jumpGenerator_boxJumpKernel_of_ne {n M : ℕ} (rates : BirthDeathRates n)
    {x y : BoxState n M} (hyx : y ≠ x) :
    ProbabilityTheory.jumpGenerator (boxJumpKernel rates)
      (fun z ↦ if z = y then 1 else 0) x = boxJumpKernel rates x y := by
  rw [ProbabilityTheory.jumpGenerator_apply, Finset.sum_eq_single y]
  · simp [hyx.symm]
  · intro z _ hzy
    simp [hzy, hyx.symm]
  · intro hy
    exact absurd (Finset.mem_univ y) hy

/-- Infinitesimal self-transition probability at an interior box state `x`:
$p_{\Delta t}(x, x) = 1 - \eta_{\mathrm{total}}(x)\,\Delta t + o(\Delta t)$
as $\Delta t \to 0^+$. -/
theorem isLittleO_boxSemigroup_self {n M : ℕ} (rates : BirthDeathRates n)
    {x : BoxState n M} (hx : ∀ k, 0 < (x k : ℕ) ∧ (x k : ℕ) < M) :
    (fun dt : ℝ ↦ boxSemigroup rates dt (fun z ↦ if z = x then 1 else 0) x -
      (1 - totalRate rates (boxToInt x) * dt)) =o[𝓝[>] 0] id := by
  have h := isLittleO_boxSemigroup_indicator rates x x
  rw [jumpGenerator_boxJumpKernel_self, sum_boxJumpKernel_interior rates hx] at h
  simpa [sub_eq_add_neg, neg_mul] using h

/-- Infinitesimal birth transition probability to `boxSucc x k hlt`:
$p_{\Delta t}(x, x + \boldsymbol{e}_k) = \lambda_k(x)\,\Delta t + o(\Delta t)$
as $\Delta t \to 0^+$. -/
theorem isLittleO_boxSemigroup_boxSucc {n M : ℕ} (rates : BirthDeathRates n)
    {x : BoxState n M} (k : Fin n) (hlt : (x k : ℕ) < M) :
    (fun dt : ℝ ↦ boxSemigroup rates dt (fun z ↦ if z = boxSucc x k hlt then 1 else 0) x -
      rates.birthRate (boxToInt x) k * dt) =o[𝓝[>] 0] id := by
  have h := isLittleO_boxSemigroup_indicator rates x (boxSucc x k hlt)
  rw [jumpGenerator_boxJumpKernel_of_ne rates (boxSucc_ne_self x k hlt),
    boxJumpKernel_boxSucc rates x k hlt] at h
  simpa [(boxSucc_ne_self x k hlt).symm] using h

/-- Infinitesimal death transition probability to `boxPred x k hpos`:
$p_{\Delta t}(x, x - \boldsymbol{e}_k) = \mu_k(x)\,\Delta t + o(\Delta t)$
as $\Delta t \to 0^+$. -/
theorem isLittleO_boxSemigroup_boxPred {n M : ℕ} (rates : BirthDeathRates n)
    {x : BoxState n M} (k : Fin n) (hpos : 0 < (x k : ℕ)) :
    (fun dt : ℝ ↦ boxSemigroup rates dt (fun z ↦ if z = boxPred x k hpos then 1 else 0) x -
      rates.deathRate (boxToInt x) k * dt) =o[𝓝[>] 0] id := by
  have h := isLittleO_boxSemigroup_indicator rates x (boxPred x k hpos)
  rw [jumpGenerator_boxJumpKernel_of_ne rates (boxPred_ne_self x k hpos),
    boxJumpKernel_boxPred rates x k hpos] at h
  simpa [(boxPred_ne_self x k hpos).symm] using h

/-- Infinitesimal transition probability to any non-adjacent state `y ≠ x`:
$p_{\Delta t}(x, y) = o(\Delta t)$ as $\Delta t \to 0^+$. -/
theorem isLittleO_boxSemigroup_other {n M : ℕ} (rates : BirthDeathRates n)
    {x y : BoxState n M} (hyx : y ≠ x)
    (hsucc : ∀ (k : Fin n) (h : (x k : ℕ) < M), y ≠ boxSucc x k h)
    (hpred : ∀ (k : Fin n) (h : 0 < (x k : ℕ)), y ≠ boxPred x k h) :
    (fun dt : ℝ ↦ boxSemigroup rates dt (fun z ↦ if z = y then 1 else 0) x) =o[𝓝[>] 0] id := by
  have h := isLittleO_boxSemigroup_indicator rates x y
  rw [jumpGenerator_boxJumpKernel_of_ne rates hyx,
    boxJumpKernel_eq_zero_of_ne rates hsucc hpred] at h
  simpa [hyx.symm] using h

/-! ### General infinitesimal birth-death expansion predicate on $\mathbb{Z}^n$ -/

/-- Infinitesimal birth-death transition probability expansion of a transition family
`p : ℝ → (Fin n → ℤ) → (Fin n → ℤ) → ℝ` at a single lattice state `i : Fin n → ℤ`. -/
def HasInfinitesimalBirthDeathExpansionAt {n : ℕ} (rates : BirthDeathRates n)
    (p : ℝ → (Fin n → ℤ) → (Fin n → ℤ) → ℝ) (i : Fin n → ℤ) : Prop :=
  ((fun dt : ℝ ↦ p dt i i - (1 - totalRate rates i * dt)) =o[𝓝[>] 0] id) ∧
  (∀ k : Fin n,
    (fun dt : ℝ ↦ p dt i (i + unitStep k) - rates.birthRate i k * dt) =o[𝓝[>] 0] id) ∧
  (∀ k : Fin n,
    (fun dt : ℝ ↦ p dt i (i - unitStep k) - rates.deathRate i k * dt) =o[𝓝[>] 0] id) ∧
  (∀ j : Fin n → ℤ, j ≠ i → (∀ k, j ≠ i + unitStep k) → (∀ k, j ≠ i - unitStep k) →
    (fun dt : ℝ ↦ p dt i j) =o[𝓝[>] 0] id)

/-- Definitional expansion of `HasInfinitesimalBirthDeathExpansionAt`. -/
theorem hasInfinitesimalBirthDeathExpansionAt_def {n : ℕ} (rates : BirthDeathRates n)
    (p : ℝ → (Fin n → ℤ) → (Fin n → ℤ) → ℝ) (i : Fin n → ℤ) :
    HasInfinitesimalBirthDeathExpansionAt rates p i =
      (((fun dt : ℝ ↦ p dt i i - (1 - totalRate rates i * dt)) =o[𝓝[>] 0] id) ∧
       (∀ k : Fin n,
         (fun dt : ℝ ↦ p dt i (i + unitStep k) - rates.birthRate i k * dt) =o[𝓝[>] 0] id) ∧
       (∀ k : Fin n,
         (fun dt : ℝ ↦ p dt i (i - unitStep k) - rates.deathRate i k * dt) =o[𝓝[>] 0] id) ∧
       (∀ j : Fin n → ℤ, j ≠ i → (∀ k, j ≠ i + unitStep k) → (∀ k, j ≠ i - unitStep k) →
         (fun dt : ℝ ↦ p dt i j) =o[𝓝[>] 0] id)) := rfl

/-- Characterization of `HasInfinitesimalBirthDeathExpansionAt`. -/
@[simp, grind =]
theorem hasInfinitesimalBirthDeathExpansionAt_iff {n : ℕ} (rates : BirthDeathRates n)
    (p : ℝ → (Fin n → ℤ) → (Fin n → ℤ) → ℝ) (i : Fin n → ℤ) :
    HasInfinitesimalBirthDeathExpansionAt rates p i ↔
      ((fun dt : ℝ ↦ p dt i i - (1 - totalRate rates i * dt)) =o[𝓝[>] 0] id) ∧
      (∀ k : Fin n,
        (fun dt : ℝ ↦ p dt i (i + unitStep k) - rates.birthRate i k * dt) =o[𝓝[>] 0] id) ∧
      (∀ k : Fin n,
        (fun dt : ℝ ↦ p dt i (i - unitStep k) - rates.deathRate i k * dt) =o[𝓝[>] 0] id) ∧
      (∀ j : Fin n → ℤ, j ≠ i → (∀ k, j ≠ i + unitStep k) → (∀ k, j ≠ i - unitStep k) →
        (fun dt : ℝ ↦ p dt i j) =o[𝓝[>] 0] id) := Iff.rfl

/-- Infinitesimal birth-death transition probability expansion of `p` with respect to `rates`
across a domain `S : Set (Fin n → ℤ)`. -/
def HasInfinitesimalBirthDeathExpansion {n : ℕ} (rates : BirthDeathRates n)
    (p : ℝ → (Fin n → ℤ) → (Fin n → ℤ) → ℝ) (S : Set (Fin n → ℤ)) : Prop :=
  ∀ i ∈ S, HasInfinitesimalBirthDeathExpansionAt rates p i

/-- Definitional expansion of `HasInfinitesimalBirthDeathExpansion`. -/
theorem hasInfinitesimalBirthDeathExpansion_def {n : ℕ} (rates : BirthDeathRates n)
    (p : ℝ → (Fin n → ℤ) → (Fin n → ℤ) → ℝ) (S : Set (Fin n → ℤ)) :
    HasInfinitesimalBirthDeathExpansion rates p S =
      (∀ i ∈ S, HasInfinitesimalBirthDeathExpansionAt rates p i) := rfl

/-- Characterization of `HasInfinitesimalBirthDeathExpansion`. -/
@[simp, grind =]
theorem hasInfinitesimalBirthDeathExpansion_iff {n : ℕ} (rates : BirthDeathRates n)
    (p : ℝ → (Fin n → ℤ) → (Fin n → ℤ) → ℝ) (S : Set (Fin n → ℤ)) :
    HasInfinitesimalBirthDeathExpansion rates p S ↔
      ∀ i ∈ S, HasInfinitesimalBirthDeathExpansionAt rates p i := Iff.rfl

/-- Interior lattice box $\{i \in \mathbb{Z}^n : \forall k,\, 0 < i_k < M\}$ of capacity `M`. -/
def boxInterior (n M : ℕ) : Set (Fin n → ℤ) :=
  {i : Fin n → ℤ | ∀ k, 0 < i k ∧ i k < (M : ℤ)}

/-- Characterization of membership in `boxInterior`. -/
@[simp, grind =]
theorem mem_boxInterior_iff {n M : ℕ} (i : Fin n → ℤ) :
    i ∈ boxInterior n M ↔ ∀ k, 0 < i k ∧ i k < (M : ℤ) := Iff.rfl

/-- For `2 ≤ M`, `boxInterior n M` is nonempty (containing `(1, ..., 1)`). -/
theorem nonempty_boxInterior {n M : ℕ} (hM : 2 ≤ M) : (boxInterior n M).Nonempty :=
  ⟨fun _ ↦ 1, fun _ ↦ ⟨zero_lt_one, by dsimp; omega⟩⟩

/-- Extension of the finite-box Markov transition probabilities to
$\mathbb{Z}^n \times \mathbb{Z}^n$, vanishing outside $\{0, \dots, M\}^n$. -/
noncomputable def boxTransitionKernel {n : ℕ} (M : ℕ) (rates : BirthDeathRates n) (t : ℝ)
    (i j : Fin n → ℤ) : ℝ :=
  if hi : ∀ k, 0 ≤ i k ∧ i k ≤ (M : ℤ) then
    if hj : ∀ k, 0 ≤ j k ∧ j k ≤ (M : ℤ) then
      let x : BoxState n M :=
        fun k ↦ ⟨(i k).toNat, by have := (hi k).1; have := (hi k).2; omega⟩
      let y : BoxState n M :=
        fun k ↦ ⟨(j k).toNat, by have := (hj k).1; have := (hj k).2; omega⟩
      boxSemigroup rates t (fun z ↦ if z = y then 1 else 0) x
    else 0
  else 0

private lemma boxToInt_ofNat_eq {n M : ℕ} {i : Fin n → ℤ} (hi : ∀ k, 0 ≤ i k ∧ i k ≤ (M : ℤ)) :
    boxToInt (fun k : Fin n ↦ (⟨(i k).toNat,
      by have := (hi k).1; have := (hi k).2; omega⟩ : Fin (M + 1))) = i := by
  ext k
  have hk := (hi k).1
  simp only [boxToInt_apply]
  omega

/-- The finite-box Markov jump semigroup `boxSemigroup` realizes the general infinitesimal
birth-death expansion on the interior box `boxInterior n M`. -/
theorem hasInfinitesimalBirthDeathExpansion_box {n M : ℕ} (rates : BirthDeathRates n) :
    HasInfinitesimalBirthDeathExpansion rates (boxTransitionKernel M rates)
      (boxInterior n M) := by
  intro i hi_int
  rw [mem_boxInterior_iff] at hi_int
  have hi : ∀ k, 0 ≤ i k ∧ i k ≤ (M : ℤ) :=
    fun k ↦ ⟨le_of_lt (hi_int k).1, le_of_lt (hi_int k).2⟩
  let x : BoxState n M :=
    fun k ↦ ⟨(i k).toNat, by have := (hi k).1; have := (hi k).2; omega⟩
  have hxi : boxToInt x = i := boxToInt_ofNat_eq hi
  have hx : ∀ k, 0 < (x k : ℕ) ∧ (x k : ℕ) < M := by
    intro k
    have h1 := (hi_int k).1
    have h2 := (hi_int k).2
    change 0 < (i k).toNat ∧ (i k).toNat < M
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hker : ∀ dt : ℝ, boxTransitionKernel M rates dt i i =
        boxSemigroup rates dt (fun z ↦ if z = x then 1 else 0) x := fun dt ↦ by
      dsimp only [boxTransitionKernel]
      split_ifs
      rfl
    simpa only [hker, hxi] using isLittleO_boxSemigroup_self rates hx
  · intro k
    have hj : ∀ m, 0 ≤ (i + unitStep k) m ∧ (i + unitStep k) m ≤ (M : ℤ) := by
      intro m
      by_cases hmk : m = k
      · subst hmk
        have h1 := (hi_int m).1
        have h2 := (hi_int m).2
        simp only [Pi.add_apply, unitStep_self]
        omega
      · simp [hmk, hi m]
    let y : BoxState n M :=
      fun m ↦ ⟨((i + unitStep k) m).toNat, by have := (hj m).1; have := (hj m).2; omega⟩
    have hy : y = boxSucc x k (hx k).2 :=
      boxToInt_injective (by rw [boxToInt_ofNat_eq hj, boxToInt_boxSucc, hxi])
    have hker : ∀ dt : ℝ, boxTransitionKernel M rates dt i (i + unitStep k) =
        boxSemigroup rates dt (fun z ↦ if z = boxSucc x k (hx k).2 then 1 else 0) x :=
      fun dt ↦ by
        dsimp only [boxTransitionKernel]
        split_ifs
        change boxSemigroup rates dt (fun z ↦ if z = y then 1 else 0) x = _
        rw [hy]
    simpa only [hker, hxi] using isLittleO_boxSemigroup_boxSucc rates k (hx k).2
  · intro k
    have hj : ∀ m, 0 ≤ (i - unitStep k) m ∧ (i - unitStep k) m ≤ (M : ℤ) := by
      intro m
      by_cases hmk : m = k
      · subst hmk
        have h1 := (hi_int m).1
        have h2 := (hi_int m).2
        simp only [Pi.sub_apply, unitStep_self]
        omega
      · simp [hmk, hi m]
    let y : BoxState n M :=
      fun m ↦ ⟨((i - unitStep k) m).toNat, by have := (hj m).1; have := (hj m).2; omega⟩
    have hy : y = boxPred x k (hx k).1 :=
      boxToInt_injective (by rw [boxToInt_ofNat_eq hj, boxToInt_boxPred, hxi])
    have hker : ∀ dt : ℝ, boxTransitionKernel M rates dt i (i - unitStep k) =
        boxSemigroup rates dt (fun z ↦ if z = boxPred x k (hx k).1 then 1 else 0) x :=
      fun dt ↦ by
        dsimp only [boxTransitionKernel]
        split_ifs
        change boxSemigroup rates dt (fun z ↦ if z = y then 1 else 0) x = _
        rw [hy]
    simpa only [hker, hxi] using isLittleO_boxSemigroup_boxPred rates k (hx k).1
  · intro j hji hsucc hpred
    by_cases hj : ∀ m, 0 ≤ j m ∧ j m ≤ (M : ℤ)
    · let y : BoxState n M :=
        fun m ↦ ⟨(j m).toNat, by have := (hj m).1; have := (hj m).2; omega⟩
      have hyj : boxToInt y = j := boxToInt_ofNat_eq hj
      have hyx : y ≠ x := fun h ↦ hji (by rw [← hyj, h, hxi])
      have hysucc : ∀ (k : Fin n) (h : (x k : ℕ) < M), y ≠ boxSucc x k h :=
        fun k h heq ↦ hsucc k (by rw [← hyj, heq, boxToInt_boxSucc, hxi])
      have hypred : ∀ (k : Fin n) (h : 0 < (x k : ℕ)), y ≠ boxPred x k h :=
        fun k h heq ↦ hpred k (by rw [← hyj, heq, boxToInt_boxPred, hxi])
      have hker : ∀ dt : ℝ, boxTransitionKernel M rates dt i j =
          boxSemigroup rates dt (fun z ↦ if z = y then 1 else 0) x := fun dt ↦ by
        dsimp only [boxTransitionKernel]
        split_ifs
        rfl
      simpa only [hker] using isLittleO_boxSemigroup_other rates hyx hysucc hypred
    · have hker : (fun dt : ℝ ↦ boxTransitionKernel M rates dt i j) = fun _ ↦ 0 :=
        funext fun dt ↦ by
          dsimp only [boxTransitionKernel]
          split_ifs
          rfl
      rw [hker]
      exact Asymptotics.isLittleO_zero id (𝓝[>] 0)

/-- Non-degenerate benchmark witness on $n = 2$ subtypes and capacity $M = 4$:
`twoTypeConstBirthDeathRates` induces strictly positive transition rates in all four
nearest-neighbor directions at the interior state `(2, 2)` and satisfies the infinitesimal
birth-death expansion on `boxInterior 2 4`. -/
theorem twoTypeConstBirthDeathRates_box_witness :
    let x : BoxState 2 4 := fun _ ↦ ⟨2, by decide⟩
    (∀ k : Fin 2, 0 < (x k : ℕ) ∧ (x k : ℕ) < 4) ∧
      totalRate twoTypeConstBirthDeathRates (boxToInt x) = 10 ∧
      0 < boxJumpKernel twoTypeConstBirthDeathRates x (boxSucc x 0 (by decide)) ∧
      0 < boxJumpKernel twoTypeConstBirthDeathRates x (boxPred x 0 (by decide)) ∧
      0 < boxJumpKernel twoTypeConstBirthDeathRates x (boxSucc x 1 (by decide)) ∧
      0 < boxJumpKernel twoTypeConstBirthDeathRates x (boxPred x 1 (by decide)) ∧
      HasInfinitesimalBirthDeathExpansion twoTypeConstBirthDeathRates
        (boxTransitionKernel 4 twoTypeConstBirthDeathRates) (boxInterior 2 4) := by
  intro x
  refine ⟨fun _ ↦ by decide, ?_, ?_, ?_, ?_, ?_,
    hasInfinitesimalBirthDeathExpansion_box twoTypeConstBirthDeathRates⟩
  · exact (twoTypeConstBirthDeathRates_totalRate_pos (by decide) (by decide)).1
  · rw [boxJumpKernel_boxSucc]; simp [twoTypeConstBirthDeathRates]
  · rw [boxJumpKernel_boxPred]; simp [twoTypeConstBirthDeathRates, x]
  · rw [boxJumpKernel_boxSucc]; simp [twoTypeConstBirthDeathRates]
  · rw [boxJumpKernel_boxPred]; simp [twoTypeConstBirthDeathRates, x]

end Papers.arxiv_2410_09041
