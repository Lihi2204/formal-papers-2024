module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -P. Allouche, J. -Y. Yao, "Opacity
   complexity of automatic sequences. The general case", arXiv:2404.13601 (v1),
   https://arxiv.org/abs/2404.13601. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Papers.arxiv_2404_13601.Computation
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import PaperLib.Computability.AutomaticSequence.PeriodDoubling
public import PaperLib.Computability.AutomaticSequence.RudinShapiro

import Mathlib.Tactic.FinCases

/-!
# Opacity Complexity of Classical Automatic Sequences (`arXiv:2404.13601`)

Intrinsic finite $k$-automata, state and path homogeneity, prefix opacity $\Omega(u)$, and
prefix opacity complexity $\varpi(u)$ for constant sequences, purely $2$-periodic sequences, the
Thue–Morse sequence, the period-doubling sequence, and the Golay–Shapiro(–Rudin) sequence under
standard Lean axioms for J. -P. Allouche and J. -Y. Yao, *Opacity complexity of automatic
sequences. The general case* (`arXiv:2404.13601v1`, Section 4, Examples 3–7).

## Main declarations

- `Papers.arxiv_2404_13601.dfaoIso_intrinsic_const`, `automatonIso_intrinsic_const`,
  `isPrefixOpaqueSeq_const`, `seqPrefixOpacity_const`, `seqPrefixOpacityComplexity_const`:
  intrinsic automaton and prefix opaqueness of constant sequences ($k \ge 2$).
- `Papers.arxiv_2404_13601.IsPurelyTwoPeriodic`, `periodicTwoDFAO`,
  `isHomogeneousAutomaton_identityAutomaton`, `automatonIso_intrinsic_periodicTwo`,
  `isPrefixTransparentSeq_of_isPurelyTwoPeriodic`: homogeneity of $\mathscr{A}_{id}$ and prefix
  transparency of purely $2$-periodic sequences.
- `Papers.arxiv_2404_13601.thueMorseNat`, `thueMorseDFAO`, `dfaoIso_intrinsic_thueMorse`,
  `isPrefixOpaqueAutomaton_thueMorseDFAO`, `isPrefixOpaqueSeq_thueMorse`,
  `seqPrefixOpacityComplexity_thueMorse`: $\mathscr{A}_{tm}$ and prefix opaqueness of Thue–Morse.
- `Papers.arxiv_2404_13601.periodDoublingNat`, `periodDoublingDFAO`,
  `isInhomogeneousState_periodDoublingDFAO_iff`, `prefixOpacity_periodDoublingDFAO`,
  `seqPrefixOpacityComplexity_periodDoubling`: $\mathscr{A}_{pd}$, shortest inhomogeneous path
  $\sigma = 011$, and $\Omega(u_{pd}) = 1/4$, $\varpi(u_{pd}) = 1/2$.
- `Papers.arxiv_2404_13601.RudinShapiroState`, `rudinShapiroDFAO`,
  `isHomogeneousAutomaton_rudinShapiroDFAO`, `isPrefixTransparentSeq_rudinShapiroSign`,
  `seqPrefixOpacityComplexity_rudinShapiroSign`: $\mathscr{A}_{gsr}$ and prefix transparency of
  Golay–Shapiro(–Rudin).

## Source correspondence

- Section 4, Example 3 (`\label{constants}`, p. 8, lines 599–602): `dfaoIso_intrinsic_const`,
  `automatonIso_intrinsic_const`, `seqPrefixOpacity_const`, `isPrefixOpaqueSeq_const`,
  `seqPrefixOpacityComplexity_const`.
- Section 4, Example 4 (`\label{periodic}`, p. 8, lines 604–607): `IsPurelyTwoPeriodic`,
  `IsPurelyTwoPeriodic.apply_eq_ite`, `periodicTwoDFAO`,
  `isHomogeneousAutomaton_identityAutomaton`, `isPrefixTransparentAutomaton_identityAutomaton`,
  `isInternal_periodicTwoDFAO`, `isMinimal_periodicTwoDFAO`, `dfaoIso_intrinsic_periodicTwo`,
  `automatonIso_intrinsic_periodicTwo`, `seqPrefixOpacity_of_isPurelyTwoPeriodic`,
  `isPrefixTransparentSeq_of_isPurelyTwoPeriodic`,
  `seqPrefixOpacityComplexity_of_isPurelyTwoPeriodic`.
- Section 4, Example 5 (`\label{morse}`, Figure `\label{thue-morse}`, p. 8, lines 609–640):
  `thueMorseNat`, `thueMorseNat_zero`, `thueMorseNat_two_mul`, `thueMorseNat_two_mul_add_one`,
  `thueMorseDFAO`, `isInternal_thueMorseDFAO`, `isMinimal_thueMorseDFAO`,
  `dfaoIso_intrinsic_thueMorse`, `automatonIso_intrinsic_thueMorse`, `isInternal_thueMorseNat`,
  `eval_thueMorseDFAO_one_eq_one_zero`, `isPrefixOpaqueAutomaton_thueMorseDFAO`,
  `isPrefixOpaqueSeq_thueMorse`, `seqPrefixOpacity_thueMorse`,
  `seqPrefixOpacityComplexity_thueMorse`, `isPrefixOpaqueSeq_thueMorseNat`,
  `seqPrefixOpacity_thueMorseNat`, `seqPrefixOpacityComplexity_thueMorseNat`.
- Section 4, Example 6 (`\label{period-doubling}`, Figure `\label{PD}`, pp. 8–9, lines 642–676):
  `periodDoublingNat`, `periodDoublingNat_eq_ite`, `periodDoublingDFAO`,
  `isInternal_periodDoublingDFAO`, `isMinimal_periodDoublingDFAO`,
  `dfaoIso_intrinsic_periodDoubling`, `automatonIso_intrinsic_periodDoubling`,
  `isInternal_periodDoublingNat`, `isHomogeneousStateOfType_periodDoublingDFAO_true`,
  `isInhomogeneousState_periodDoublingDFAO_false`, `isInhomogeneousState_periodDoublingDFAO_iff`,
  `isInhomogeneousPath_periodDoubling_011`, `isHomogeneousPath_periodDoubling_of_length_lt_three`,
  `prefixOpacity_periodDoublingDFAO`, `seqPrefixOpacity_periodDoubling`,
  `seqPrefixOpacityComplexity_periodDoubling`, `seqPrefixOpacity_periodDoublingNat`,
  `seqPrefixOpacityComplexity_periodDoublingNat`.
- Section 4, Example 7 (`\label{golay-shapiro-rudin}`, Figure `\label{RS}`, p. 9, lines 679–720):
  `rudinShapiroSign_four_mul_add_one`, `rudinShapiroSign_four_mul_add_three`,
  `rudinShapiroSign_recurrences`, `RudinShapiroState`, `rudinShapiroStateEquivFin4`,
  `rudinShapiroDFAO`, `isInternal_rudinShapiroDFAO`, `isMinimal_rudinShapiroDFAO`,
  `dfaoIso_intrinsic_rudinShapiro`, `automatonIso_intrinsic_rudinShapiro`,
  `isStrictlyAccessible_rudinShapiroDFAO`, `isHomogeneousAutomaton_rudinShapiroDFAO`,
  `isPrefixTransparentAutomaton_rudinShapiroDFAO`, `isPrefixTransparentSeq_rudinShapiroSign`,
  `seqPrefixOpacity_rudinShapiroSign`, `seqPrefixOpacityComplexity_rudinShapiroSign`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2404_13601

/-! ### Constant sequences -/

/-- For $k \ge 2$, `oneStateDFAO k c` is isomorphic as an automaton with output to
`intrinsicDFAO k (fun _ ↦ c)`. -/
theorem dfaoIso_intrinsic_const {k : ℕ} [NeZero k] (hk : 2 ≤ k) {Z : Type*} (c : Z) :
    Nonempty (DFAOIso (oneStateDFAO k c) (intrinsicDFAO k (fun _ ↦ c))) :=
  dfaoIso_intrinsicDFAO_of_isInternal_of_isMinimal hk
    (isInternal_oneStateDFAO k c) (isMinimal_oneStateDFAO k c)
/-- For $k \ge 2$, $\mathscr{I}_k$ is isomorphic to the intrinsic $k$-automaton of `fun _ ↦ c`. -/
theorem automatonIso_intrinsic_const {k : ℕ} [NeZero k] (hk : 2 ≤ k) {Z : Type*} (c : Z) :
    Nonempty (AutomatonIso (oneStateAutomaton k) (intrinsicAutomaton k (fun _ ↦ c))) := by
  obtain ⟨e⟩ := automatonIso_intrinsicAutomaton_of_isInternal_of_isMinimal hk
    (isInternal_oneStateDFAO k c) (isMinimal_oneStateDFAO k c)
  have h0 : AutomatonIso (oneStateAutomaton k) (oneStateDFAO k c) :=
    ⟨Equiv.refl Unit, by simp, fun _ _ ↦ by simp⟩
  exact ⟨h0.trans e⟩

/-- Every constant sequence has base-$k$ prefix opacity $1 / 2$ for $k \ge 2$. -/
theorem seqPrefixOpacity_const {k : ℕ} [NeZero k] (hk : 2 ≤ k) {Z : Type*} (c : Z) :
    seqPrefixOpacity k (fun _ ↦ c) = 1 / 2 := by
  rw [seqPrefixOpacity_eq_of_isInternal_isMinimal hk
    (isInternal_oneStateDFAO k c) (isMinimal_oneStateDFAO k c)]
  have hiso : AutomatonIso (oneStateDFAO k c) (oneStateAutomaton k) :=
    ⟨Equiv.refl Unit, by simp, fun _ _ ↦ by simp⟩
  rw [prefixOpacity_eq_of_automatonIso hiso, prefixOpacity_oneStateAutomaton hk]
/-- Every constant sequence is prefix-opaque in base $k$ for $k \ge 2$. -/
theorem isPrefixOpaqueSeq_const {k : ℕ} [NeZero k] (hk : 2 ≤ k) {Z : Type*} (c : Z) :
    IsPrefixOpaqueSeq k (fun _ ↦ c) := by
  rw [isPrefixOpaqueSeq_iff, maxOpacity_infPrefixDist hk, seqPrefixOpacity_const hk c]
/-- Every constant sequence has base-$k$ prefix opacity complexity $1$ for $k \ge 2$. -/
theorem seqPrefixOpacityComplexity_const {k : ℕ} [NeZero k] (hk : 2 ≤ k) {Z : Type*} (c : Z) :
    seqPrefixOpacityComplexity k (fun _ ↦ c) = 1 := by
  rw [seqPrefixOpacityComplexity_eq_two_mul hk, seqPrefixOpacity_const hk c]; norm_num

/-! ### Purely $2$-periodic sequences -/

/-- A sequence `u : ℕ → Z` is purely $2$-periodic if $u(n + 2) = u(n)$ for all $n \ge 0$ and
$u(0) \neq u(1)$. -/
def IsPurelyTwoPeriodic {Z : Type*} (u : ℕ → Z) : Prop := Function.Periodic u 2 ∧ u 0 ≠ u 1
theorem isPurelyTwoPeriodic_def {Z : Type*} (u : ℕ → Z) :
    IsPurelyTwoPeriodic u = (Function.Periodic u 2 ∧ u 0 ≠ u 1) := by rfl
@[simp, grind =] theorem isPurelyTwoPeriodic_iff {Z : Type*} (u : ℕ → Z) :
    IsPurelyTwoPeriodic u ↔ Function.Periodic u 2 ∧ u 0 ≠ u 1 := by rfl

private theorem periodic_two_even_odd {Z : Type*} {u : ℕ → Z} (hper : Function.Periodic u 2)
    (m : ℕ) : u (2 * m) = u 0 ∧ u (2 * m + 1) = u 1 := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    exact ⟨by rw [show 2 * (m + 1) = 2 * m + 2 by omega, hper (2 * m), ih.1],
      by rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, hper (2 * m + 1), ih.2]⟩

/-- Parity characterization `u n = if n % 2 = 1 then u 1 else u 0` for purely $2$-periodic `u`. -/
theorem IsPurelyTwoPeriodic.apply_eq_ite {Z : Type*} {u : ℕ → Z} (hu : IsPurelyTwoPeriodic u)
    (n : ℕ) : u n = if n % 2 = 1 then u 1 else u 0 := by
  obtain ⟨hper, _⟩ := (isPurelyTwoPeriodic_iff u).mp hu
  have hdiv : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
  · rw [show n = 2 * (n / 2) by omega, (periodic_two_even_odd hper (n / 2)).1]; simp
  · rw [show n = 2 * (n / 2) + 1 by omega, (periodic_two_even_odd hper (n / 2)).2]; simp

/-- The $2$-automaton with output obtained from $\mathscr{A}_{id}$ by mapping `false` ($A$) to
`u 0` and `true` ($B$) to `u 1`. -/
def periodicTwoDFAO {Z : Type*} (u : ℕ → Z) : TauCeti.DFAO (Fin 2) Bool Z :=
  identityAutomatonNoOutput.mapOutput fun b ↦ if b then u 1 else u 0
theorem periodicTwoDFAO_def {Z : Type*} (u : ℕ → Z) :
    periodicTwoDFAO u =
      identityAutomatonNoOutput.mapOutput fun b ↦ if b then u 1 else u 0 := by rfl
@[simp, grind =] theorem periodicTwoDFAO_start {Z : Type*} (u : ℕ → Z) :
    (periodicTwoDFAO u).start = false := by simp [periodicTwoDFAO_def]
@[simp, grind =] theorem periodicTwoDFAO_step {Z : Type*} (u : ℕ → Z) (s : Bool) (a : Fin 2) :
    (periodicTwoDFAO u).step s a = (a == 1) := by simp [periodicTwoDFAO_def]
@[simp, grind =] theorem periodicTwoDFAO_output {Z : Type*} (u : ℕ → Z) (b : Bool) :
    (periodicTwoDFAO u).output b = if b then u 1 else u 0 := by simp [periodicTwoDFAO_def]

/-- The identity $2$-automaton $\mathscr{A}_{id}$ is homogeneous ($A$ of type $0$, $B$ of type
$1$). -/
theorem isHomogeneousAutomaton_identityAutomaton : IsHomogeneousAutomaton identityAutomaton := by
  rw [isHomogeneousAutomaton_iff]; intro s; rw [isHomogeneousState_iff]
  cases s with
  | false => refine ⟨0, fun r τ h ↦ ?_⟩; fin_cases τ <;> simp at h ⊢
  | true => refine ⟨1, fun r τ h ↦ ?_⟩; fin_cases τ <;> simp at h ⊢
/-- The identity $2$-automaton $\mathscr{A}_{id}$ is prefix-transparent. -/
theorem isPrefixTransparentAutomaton_identityAutomaton :
    IsPrefixTransparentAutomaton identityAutomaton :=
  isHomogeneousAutomaton_identityAutomaton.isPrefixTransparentAutomaton

/-- For purely $2$-periodic `u`, `periodicTwoDFAO u` is an internal $2$-automaton of `u`. -/
theorem isInternal_periodicTwoDFAO {Z : Type*} {u : ℕ → Z} (hu : IsPurelyTwoPeriodic u) :
    IsInternal (periodicTwoDFAO u) u := by
  rw [isInternal_iff]; refine ⟨inferInstance, ?_, by simp, ?_⟩
  · rw [isAccessible_iff]; intro b
    cases b with
    | false => exact ⟨[], by simp⟩
    | true => exact ⟨[1], by simp [TauCeti.DFAO.eval_eq_evalFrom]⟩
  · rw [generates_iff_forall]; intro n
    have hid := (generates_iff_forall identityAutomatonNoOutput _).mp
      generates_identityAutomatonNoOutput n
    rw [periodicTwoDFAO_def, TauCeti.DFAO.compute_mapOutput, ← hid]
    simpa using hu.apply_eq_ite n
/-- For purely $2$-periodic `u`, `periodicTwoDFAO u` is minimal. -/
theorem isMinimal_periodicTwoDFAO {Z : Type*} {u : ℕ → Z} (hu : IsPurelyTwoPeriodic u) :
    IsMinimal (periodicTwoDFAO u) := by
  have hne : u 0 ≠ u 1 := ((isPurelyTwoPeriodic_iff u).mp hu).2
  refine isMinimal_of_injective_output fun b₁ b₂ h ↦ ?_
  cases b₁ <;> cases b₂ <;> simp [hne, hne.symm] at h ⊢

/-- For purely $2$-periodic `u`, `periodicTwoDFAO u` is isomorphic to `intrinsicDFAO 2 u`. -/
theorem dfaoIso_intrinsic_periodicTwo {Z : Type*} {u : ℕ → Z} (hu : IsPurelyTwoPeriodic u) :
    Nonempty (DFAOIso (periodicTwoDFAO u) (intrinsicDFAO 2 u)) :=
  dfaoIso_intrinsicDFAO_of_isInternal_of_isMinimal (by decide)
    (isInternal_periodicTwoDFAO hu) (isMinimal_periodicTwoDFAO hu)
/-- $\mathscr{A}_{id}$ is isomorphic to `intrinsicAutomaton 2 u` for purely $2$-periodic `u`. -/
theorem automatonIso_intrinsic_periodicTwo {Z : Type*} {u : ℕ → Z} (hu : IsPurelyTwoPeriodic u) :
    Nonempty (AutomatonIso identityAutomaton (intrinsicAutomaton 2 u)) := by
  obtain ⟨e⟩ := automatonIso_intrinsicAutomaton_of_isInternal_of_isMinimal (by decide)
    (isInternal_periodicTwoDFAO hu) (isMinimal_periodicTwoDFAO hu)
  have h0 : AutomatonIso identityAutomaton (periodicTwoDFAO u) :=
    ⟨Equiv.refl Bool, by simp, fun _ _ ↦ by simp⟩
  exact ⟨h0.trans e⟩

/-- Every purely $2$-periodic sequence has base-$2$ prefix opacity $0$. -/
theorem seqPrefixOpacity_of_isPurelyTwoPeriodic {Z : Type*} {u : ℕ → Z}
    (hu : IsPurelyTwoPeriodic u) : seqPrefixOpacity 2 u = 0 := by
  rw [seqPrefixOpacity_eq_of_isInternal_isMinimal (by decide)
    (isInternal_periodicTwoDFAO hu) (isMinimal_periodicTwoDFAO hu)]
  have hiso : AutomatonIso (periodicTwoDFAO u) identityAutomaton :=
    ⟨Equiv.refl Bool, by simp, fun _ _ ↦ by simp⟩
  rw [prefixOpacity_eq_of_automatonIso hiso]
  exact (isPrefixTransparentAutomaton_iff identityAutomaton).mp
    isPrefixTransparentAutomaton_identityAutomaton
/-- Every purely $2$-periodic sequence is prefix-transparent in base $2$. -/
theorem isPrefixTransparentSeq_of_isPurelyTwoPeriodic {Z : Type*} {u : ℕ → Z}
    (hu : IsPurelyTwoPeriodic u) : IsPrefixTransparentSeq 2 u :=
  (isPrefixTransparentSeq_iff 2 u).mpr (seqPrefixOpacity_of_isPurelyTwoPeriodic hu)
/-- Every purely $2$-periodic sequence has base-$2$ prefix opacity complexity $0$. -/
theorem seqPrefixOpacityComplexity_of_isPurelyTwoPeriodic {Z : Type*} {u : ℕ → Z}
    (hu : IsPurelyTwoPeriodic u) : seqPrefixOpacityComplexity 2 u = 0 := by
  rw [seqPrefixOpacityComplexity_eq_two_mul (by decide),
    seqPrefixOpacity_of_isPurelyTwoPeriodic hu, mul_zero]

/-! ### The Thue–Morse sequence -/

/-- The $\{0, 1\}$-valued Thue–Morse sequence sending `n` to `1` if `TauCeti.thueMorse n` is
`true` and to `0` otherwise. -/
def thueMorseNat (n : ℕ) : ℕ := if TauCeti.thueMorse n then 1 else 0
theorem thueMorseNat_def (n : ℕ) : thueMorseNat n = if TauCeti.thueMorse n then 1 else 0 := by rfl
/-- `thueMorseNat` evaluates to $0$ at $0$. -/
@[simp, grind =] theorem thueMorseNat_zero : thueMorseNat 0 = 0 := by simp [thueMorseNat_def]
/-- `thueMorseNat` evaluates to $1$ at $1$. -/
@[simp, grind =] theorem thueMorseNat_one : thueMorseNat 1 = 1 := by simp [thueMorseNat_def]
/-- Even-index recurrence $u(2n) = u(n)$ for `thueMorseNat`. -/
@[simp, grind =] theorem thueMorseNat_two_mul (n : ℕ) :
    thueMorseNat (2 * n) = thueMorseNat n := by simp [thueMorseNat_def]
/-- Odd-index recurrence $u(2n + 1) = 1 - u(n)$ for `thueMorseNat`. -/
@[simp, grind =] theorem thueMorseNat_two_mul_add_one (n : ℕ) :
    thueMorseNat (2 * n + 1) = 1 - thueMorseNat n := by
  rw [thueMorseNat_def, thueMorseNat_def, TauCeti.thueMorse_two_mul_add_one]
  cases TauCeti.thueMorse n <;> rfl

/-- The two-state Thue–Morse $2$-automaton $\mathscr{A}_{tm}$ on `Bool` ($A = \mathrm{false}$,
$B = \mathrm{true}$) fixing each state on $0$, flipping states on $1$, with identity output. -/
def thueMorseDFAO : TauCeti.DFAO (Fin 2) Bool Bool where
  step s a := if a = 0 then s else !s
  start := false
  output := id
theorem thueMorseDFAO_def :
    thueMorseDFAO = ⟨fun s a ↦ if a = 0 then s else !s, false, id⟩ := by rfl
@[simp, grind =] theorem thueMorseDFAO_start : thueMorseDFAO.start = false := by rfl
@[simp, grind =] theorem thueMorseDFAO_step (s : Bool) (a : Fin 2) :
    thueMorseDFAO.step s a = if a = 0 then s else !s := by rfl
@[simp, grind =] theorem thueMorseDFAO_output (s : Bool) : thueMorseDFAO.output s = s := by rfl

private theorem eval_thueMorseDFAO (w : List (Fin 2)) :
    thueMorseDFAO.eval w = TauCeti.thueMorse (fromDigitsMSB 2 w) := by
  induction w using List.reverseRecOn with
  | nil => simp [TauCeti.DFAO.eval_eq_evalFrom]
  | append_singleton w a ih =>
    rw [thueMorseDFAO.eval_append_singleton, ih, fromDigitsMSB_append_singleton]
    fin_cases a <;> simp

/-- `thueMorseDFAO` is an internal finite $2$-automaton generating `TauCeti.thueMorse`. -/
theorem isInternal_thueMorseDFAO : IsInternal thueMorseDFAO TauCeti.thueMorse := by
  rw [isInternal_iff]; refine ⟨inferInstance, ?_, by simp, ?_⟩
  · rw [isAccessible_iff]; intro b
    cases b with
    | false => exact ⟨[], by simp [TauCeti.DFAO.eval_eq_evalFrom]⟩
    | true => exact ⟨[1], by simp [TauCeti.DFAO.eval_eq_evalFrom]⟩
  · rw [generates_iff_forall]; intro n
    rw [TauCeti.DFAO.compute_def, thueMorseDFAO_output, eval_thueMorseDFAO,
      fromDigitsMSB_digits_reverse (by decide)]
/-- `thueMorseDFAO` is a minimal $2$-automaton with output. -/
theorem isMinimal_thueMorseDFAO : IsMinimal thueMorseDFAO :=
  isMinimal_of_injective_output fun _ _ h ↦ by simpa using h
/-- `thueMorseDFAO` is isomorphic to `intrinsicDFAO 2 TauCeti.thueMorse`. -/
theorem dfaoIso_intrinsic_thueMorse :
    Nonempty (DFAOIso thueMorseDFAO (intrinsicDFAO 2 TauCeti.thueMorse)) :=
  dfaoIso_intrinsicDFAO_of_isInternal_of_isMinimal (by decide)
    isInternal_thueMorseDFAO isMinimal_thueMorseDFAO
/-- The underlying $2$-automaton of `thueMorseDFAO` is isomorphic to
`intrinsicAutomaton 2 TauCeti.thueMorse`. -/
theorem automatonIso_intrinsic_thueMorse :
    Nonempty (AutomatonIso thueMorseDFAO (intrinsicAutomaton 2 TauCeti.thueMorse)) :=
  automatonIso_intrinsicAutomaton_of_isInternal_of_isMinimal (by decide)
    isInternal_thueMorseDFAO isMinimal_thueMorseDFAO

/-- Equipping `thueMorseDFAO` with $\{0, 1\}$ output yields an internal minimal finite
$2$-automaton generating `thueMorseNat`. -/
theorem isInternal_thueMorseNat :
    IsInternal (thueMorseDFAO.mapOutput fun b ↦ if b then 1 else 0) thueMorseNat ∧
      IsMinimal (thueMorseDFAO.mapOutput fun b ↦ if b then 1 else 0) := by
  rcases (isInternal_iff thueMorseDFAO TauCeti.thueMorse).mp isInternal_thueMorseDFAO with
    ⟨hfin, hacc, _, hgen⟩
  refine ⟨(isInternal_iff _ _).mpr ⟨hfin, ?_, by simp, ?_⟩, ?_⟩
  · rw [isAccessible_iff] at hacc ⊢; intro s
    obtain ⟨w, hw⟩ := hacc s; exact ⟨w, by simpa using hw⟩
  · rw [generates_iff_forall]; intro n
    rw [TauCeti.DFAO.compute_mapOutput, ← (generates_iff_forall _ _).mp hgen n, thueMorseNat_def]
  · refine isMinimal_of_injective_output fun b₁ b₂ h ↦ ?_
    cases b₁ <;> cases b₂ <;> simp at h ⊢

/-- Transition collision $t(A, 1) = B = t(A, 10)$ on `thueMorseDFAO`. -/
theorem eval_thueMorseDFAO_one_eq_one_zero :
    thueMorseDFAO.eval [1] = true ∧ thueMorseDFAO.eval [1, 0] = true := by
  simp [TauCeti.DFAO.eval_eq_evalFrom]
/-- Automaton-level proof that `thueMorseDFAO` is prefix-opaque via $t(A, 1) = B = t(A, 10)$. -/
theorem isPrefixOpaqueAutomaton_thueMorseDFAO : IsPrefixOpaqueAutomaton thueMorseDFAO := by
  rw [isPrefixOpaqueAutomaton_iff_exists_step_eq (by decide) thueMorseDFAO]
  obtain ⟨h1, h10⟩ := eval_thueMorseDFAO_one_eq_one_zero
  exact ⟨1, 0, by decide, h1.trans h10.symm⟩

/-- Direct sequence-level proof that `TauCeti.thueMorse` is prefix-opaque in base $2$ via
`TauCeti.thueMorse 1 = TauCeti.thueMorse 2`. -/
theorem isPrefixOpaqueSeq_thueMorse : IsPrefixOpaqueSeq 2 TauCeti.thueMorse := by
  rw [isPrefixOpaqueSeq_iff_exists_ne_eq_of_output_id (by decide) isInternal_thueMorseDFAO rfl]
  refine ⟨1, 0, by decide, ?_⟩
  have h2 : TauCeti.thueMorse (2 * 1) = TauCeti.thueMorse 1 := TauCeti.thueMorse_two_mul 1
  simpa using h2.symm
/-- The base-$2$ prefix opacity of `TauCeti.thueMorse` equals $1 / 2$. -/
theorem seqPrefixOpacity_thueMorse : seqPrefixOpacity 2 TauCeti.thueMorse = 1 / 2 := by
  have hop := (isPrefixOpaqueSeq_iff 2 TauCeti.thueMorse).mp isPrefixOpaqueSeq_thueMorse
  rwa [maxOpacity_infPrefixDist (by decide)] at hop
/-- The base-$2$ prefix opacity complexity of `TauCeti.thueMorse` equals $1$. -/
theorem seqPrefixOpacityComplexity_thueMorse :
    seqPrefixOpacityComplexity 2 TauCeti.thueMorse = 1 :=
  (isPrefixOpaqueSeq_iff_complexity_eq_one (by decide) TauCeti.thueMorse).mp
    isPrefixOpaqueSeq_thueMorse

/-- `thueMorseNat` is prefix-opaque in base $2$ via `thueMorseNat 1 = thueMorseNat 2`. -/
theorem isPrefixOpaqueSeq_thueMorseNat : IsPrefixOpaqueSeq 2 thueMorseNat := by
  rw [isPrefixOpaqueSeq_iff_exists_ne_eq_of_injective_output (by decide) isInternal_thueMorseNat.1
    (fun b₁ b₂ h ↦ by cases b₁ <;> cases b₂ <;> simp at h ⊢)]
  exact ⟨1, 0, by decide, by simpa using (thueMorseNat_two_mul 1).symm⟩
/-- The base-$2$ prefix opacity of `thueMorseNat` equals $1 / 2$. -/
theorem seqPrefixOpacity_thueMorseNat : seqPrefixOpacity 2 thueMorseNat = 1 / 2 := by
  have hop := (isPrefixOpaqueSeq_iff 2 thueMorseNat).mp isPrefixOpaqueSeq_thueMorseNat
  rwa [maxOpacity_infPrefixDist (by decide)] at hop
/-- The base-$2$ prefix opacity complexity of `thueMorseNat` equals $1$. -/
theorem seqPrefixOpacityComplexity_thueMorseNat :
    seqPrefixOpacityComplexity 2 thueMorseNat = 1 :=
  (isPrefixOpaqueSeq_iff_complexity_eq_one (by decide) thueMorseNat).mp
    isPrefixOpaqueSeq_thueMorseNat

/-! ### The period-doubling sequence -/

/-- The $\{0, 1\}$-valued period-doubling sequence $u_{pd}(n) = v_2(n + 1) \bmod 2$. -/
def periodDoublingNat (n : ℕ) : ℕ := padicValNat 2 (n + 1) % 2
theorem periodDoublingNat_def (n : ℕ) : periodDoublingNat n = padicValNat 2 (n + 1) % 2 := by rfl
/-- `periodDoublingNat` agrees with the $\{0, 1\}$ coding of `TauCeti.periodDoubling`. -/
theorem periodDoublingNat_eq_ite (n : ℕ) :
    periodDoublingNat n = if TauCeti.periodDoubling n then 1 else 0 := by
  rw [periodDoublingNat_def, TauCeti.periodDoubling_def]
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (n + 1)) with h | h <;> simp [h]

/-- The two-state period-doubling $2$-automaton $\mathscr{A}_{pd}$ ($A = \mathrm{false}$,
$B = \mathrm{true}$) with $t(A, 0) = A$, $t(A, 1) = B$, $t(B, \cdot) = A$, and output `id`. -/
def periodDoublingDFAO : TauCeti.DFAO (Fin 2) Bool Bool where
  step s a := if s then false else (a == 1)
  start := false
  output := id
theorem periodDoublingDFAO_def :
    periodDoublingDFAO = ⟨fun s a ↦ if s then false else (a == 1), false, id⟩ := by rfl
@[simp, grind =] theorem periodDoublingDFAO_start : periodDoublingDFAO.start = false := by rfl
@[simp, grind =] theorem periodDoublingDFAO_step_false (a : Fin 2) :
    periodDoublingDFAO.step false a = (a == 1) := by rfl
@[simp, grind =] theorem periodDoublingDFAO_step_true (a : Fin 2) :
    periodDoublingDFAO.step true a = false := by rfl
@[simp, grind =] theorem periodDoublingDFAO_output (s : Bool) :
    periodDoublingDFAO.output s = s := by rfl

private theorem eval_periodDoublingDFAO (w : List (Fin 2)) :
    periodDoublingDFAO.eval w = TauCeti.periodDoubling (fromDigitsMSB 2 w) := by
  induction w using List.reverseRecOn with
  | nil => simp [TauCeti.DFAO.eval_eq_evalFrom]
  | append_singleton w a ih =>
    rw [periodDoublingDFAO.eval_append_singleton, ih, fromDigitsMSB_append_singleton]
    fin_cases a
    · simp only [Fin.zero_eta, add_zero, TauCeti.periodDoubling_two_mul]
      cases TauCeti.periodDoubling (fromDigitsMSB 2 w) <;> simp
    · simp only [Fin.mk_one, TauCeti.periodDoubling_two_mul_add_one]
      cases TauCeti.periodDoubling (fromDigitsMSB 2 w) <;> simp

/-- `periodDoublingDFAO` is an internal finite $2$-automaton of `TauCeti.periodDoubling`. -/
theorem isInternal_periodDoublingDFAO : IsInternal periodDoublingDFAO TauCeti.periodDoubling := by
  rw [isInternal_iff]; refine ⟨inferInstance, ?_, by simp, ?_⟩
  · rw [isAccessible_iff]; intro b
    cases b with
    | false => exact ⟨[], by simp [TauCeti.DFAO.eval_eq_evalFrom]⟩
    | true => exact ⟨[1], by simp [TauCeti.DFAO.eval_eq_evalFrom]⟩
  · rw [generates_iff_forall]; intro n
    rw [TauCeti.DFAO.compute_def, periodDoublingDFAO_output, eval_periodDoublingDFAO,
      fromDigitsMSB_digits_reverse (by decide)]
/-- `periodDoublingDFAO` is a minimal $2$-automaton with output. -/
theorem isMinimal_periodDoublingDFAO : IsMinimal periodDoublingDFAO :=
  isMinimal_of_injective_output fun _ _ h ↦ by simpa using h
/-- `periodDoublingDFAO` is isomorphic to `intrinsicDFAO 2 TauCeti.periodDoubling`. -/
theorem dfaoIso_intrinsic_periodDoubling :
    Nonempty (DFAOIso periodDoublingDFAO (intrinsicDFAO 2 TauCeti.periodDoubling)) :=
  dfaoIso_intrinsicDFAO_of_isInternal_of_isMinimal (by decide)
    isInternal_periodDoublingDFAO isMinimal_periodDoublingDFAO
/-- The underlying $2$-automaton of `periodDoublingDFAO` is isomorphic to
`intrinsicAutomaton 2 TauCeti.periodDoubling`. -/
theorem automatonIso_intrinsic_periodDoubling :
    Nonempty (AutomatonIso periodDoublingDFAO (intrinsicAutomaton 2 TauCeti.periodDoubling)) :=
  automatonIso_intrinsicAutomaton_of_isInternal_of_isMinimal (by decide)
    isInternal_periodDoublingDFAO isMinimal_periodDoublingDFAO

/-- Equipping `periodDoublingDFAO` with $\{0, 1\}$ output yields an internal minimal finite
$2$-automaton generating `periodDoublingNat`. -/
theorem isInternal_periodDoublingNat :
    IsInternal (periodDoublingDFAO.mapOutput fun b ↦ if b then 1 else 0) periodDoublingNat ∧
      IsMinimal (periodDoublingDFAO.mapOutput fun b ↦ if b then 1 else 0) := by
  rcases (isInternal_iff periodDoublingDFAO TauCeti.periodDoubling).mp
    isInternal_periodDoublingDFAO with ⟨hfin, hacc, _, hgen⟩
  refine ⟨(isInternal_iff _ _).mpr ⟨hfin, ?_, by simp, ?_⟩, ?_⟩
  · rw [isAccessible_iff] at hacc ⊢; intro s
    obtain ⟨w, hw⟩ := hacc s; exact ⟨w, by simpa using hw⟩
  · rw [generates_iff_forall]; intro n
    rw [TauCeti.DFAO.compute_mapOutput, ← (generates_iff_forall _ _).mp hgen n,
      periodDoublingNat_eq_ite]
  · refine isMinimal_of_injective_output fun b₁ b₂ h ↦ ?_
    cases b₁ <;> cases b₂ <;> simp at h ⊢

/-- State `true` ($B$) of `periodDoublingDFAO` is homogeneous of type $1$. -/
theorem isHomogeneousStateOfType_periodDoublingDFAO_true :
    IsHomogeneousStateOfType periodDoublingDFAO true 1 := by
  rw [isHomogeneousStateOfType_iff]; intro r τ h
  cases r <;> fin_cases τ <;> simp at h ⊢
/-- The initial state `false` ($A$) of `periodDoublingDFAO` is inhomogeneous. -/
theorem isInhomogeneousState_periodDoublingDFAO_false :
    IsInhomogeneousState periodDoublingDFAO false := by
  rw [isInhomogeneousState_iff, isHomogeneousState_iff]; rintro ⟨σ, hσ⟩
  have h0 : (0 : Fin 2) = σ := hσ false 0 (by simp)
  have h1 : (1 : Fin 2) = σ := hσ true 1 (by simp)
  exact absurd (h0.trans h1.symm) (by decide)
/-- The initial state `false` ($A$) is the unique inhomogeneous state of `periodDoublingDFAO`. -/
theorem isInhomogeneousState_periodDoublingDFAO_iff (s : Bool) :
    IsInhomogeneousState periodDoublingDFAO s ↔ s = false := by
  cases s with
  | false => exact ⟨fun _ ↦ rfl, fun _ ↦ isInhomogeneousState_periodDoublingDFAO_false⟩
  | true =>
    simp only [isInhomogeneousState_iff, Bool.true_eq_false, iff_false, not_not,
      isHomogeneousState_iff]
    exact ⟨1, (isHomogeneousStateOfType_iff _ _ _).mp
      isHomogeneousStateOfType_periodDoublingDFAO_true⟩

/-- The path induced by $\sigma = 011$ (`[0, 1, 1]`) on `periodDoublingDFAO` is inhomogeneous. -/
theorem isInhomogeneousPath_periodDoubling_011 :
    IsInhomogeneousPath (pathFin periodDoublingDFAO [0, 1, 1]) := by
  rw [isInhomogeneousPath_iff, isHomogeneousPath_pathFin_iff]; intro hhom
  have h02 := hhom 0 2 (by simp) (by simp) (by simp [TauCeti.DFAO.eval_eq_evalFrom])
  exact absurd h02 (by decide)
/-- Every path of length strictly less than $3$ on `periodDoublingDFAO` is homogeneous. -/
theorem isHomogeneousPath_periodDoubling_of_length_lt_three {η : List (Fin 2)}
    (h : η.length < 3) : IsHomogeneousPath (pathFin periodDoublingDFAO η) := by
  by_cases h1 : η.length ≤ 1
  · exact isHomogeneousPath_pathFin_of_length_le_one periodDoublingDFAO h1
  · have hlen2 : η.length = 2 := by omega
    match η, hlen2 with
    | [a, b], _ =>
      rw [isHomogeneousPath_pathFin_iff]; intro i j hi hj heval
      simp only [List.length_cons, List.length_nil] at hi hj
      by_cases hij : i = j
      · subst hij; rfl
      · rcases (by omega : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (fin_cases a <;> fin_cases b <;> simp [TauCeti.DFAO.eval_eq_evalFrom] at heval ⊢)

/-- The prefix opacity of `periodDoublingDFAO` equals $1 / 4$. -/
theorem prefixOpacity_periodDoublingDFAO : prefixOpacity periodDoublingDFAO = 1 / 4 := by
  have h := prefixOpacity_eq_of_shortest_witness periodDoublingDFAO (l := 3)
    (fun _ hlt ↦ isHomogeneousPath_periodDoubling_of_length_lt_three hlt)
    (η₀ := [0, 1, 1]) rfl isInhomogeneousPath_periodDoubling_011
  norm_num at h ⊢; exact h
/-- The base-$2$ prefix opacity of `TauCeti.periodDoubling` equals $1 / 4$. -/
theorem seqPrefixOpacity_periodDoubling : seqPrefixOpacity 2 TauCeti.periodDoubling = 1 / 4 := by
  rw [seqPrefixOpacity_eq_of_isInternal_isMinimal (by decide)
    isInternal_periodDoublingDFAO isMinimal_periodDoublingDFAO, prefixOpacity_periodDoublingDFAO]
/-- The base-$2$ prefix opacity complexity of `TauCeti.periodDoubling` equals $1 / 2$. -/
theorem seqPrefixOpacityComplexity_periodDoubling :
    seqPrefixOpacityComplexity 2 TauCeti.periodDoubling = 1 / 2 := by
  rw [seqPrefixOpacityComplexity_eq_two_mul (by decide), seqPrefixOpacity_periodDoubling]
  norm_num
/-- The base-$2$ prefix opacity of `periodDoublingNat` equals $1 / 4$. -/
theorem seqPrefixOpacity_periodDoublingNat : seqPrefixOpacity 2 periodDoublingNat = 1 / 4 := by
  rw [seqPrefixOpacity_eq_of_isInternal_isMinimal (by decide)
    isInternal_periodDoublingNat.1 isInternal_periodDoublingNat.2, prefixOpacity_mapOutput,
    prefixOpacity_periodDoublingDFAO]
/-- The base-$2$ prefix opacity complexity of `periodDoublingNat` equals $1 / 2$. -/
theorem seqPrefixOpacityComplexity_periodDoublingNat :
    seqPrefixOpacityComplexity 2 periodDoublingNat = 1 / 2 := by
  rw [seqPrefixOpacityComplexity_eq_two_mul (by decide), seqPrefixOpacity_periodDoublingNat]
  norm_num

/-! ### The Golay–Shapiro(–Rudin) sequence -/

/-- Base-$4$ recurrence $u(4n + 1) = u(n)$ for `TauCeti.rudinShapiroSign`. -/
theorem rudinShapiroSign_four_mul_add_one (n : ℕ) :
    TauCeti.rudinShapiroSign (4 * n + 1) = TauCeti.rudinShapiroSign n := by
  rw [TauCeti.rudinShapiroSign_def, TauCeti.rudinShapiroSign_def,
    TauCeti.rudinShapiro_four_mul_add_one]
/-- Base-$4$ recurrence $u(4n + 3) = -u(2n + 1)$ for `TauCeti.rudinShapiroSign`. -/
theorem rudinShapiroSign_four_mul_add_three (n : ℕ) :
    TauCeti.rudinShapiroSign (4 * n + 3) = -TauCeti.rudinShapiroSign (2 * n + 1) := by
  rw [TauCeti.rudinShapiroSign_def, TauCeti.rudinShapiroSign_def,
    TauCeti.rudinShapiro_four_mul_add_three]
  cases TauCeti.rudinShapiro (2 * n + 1) <;> rfl
/-- Defining recurrences $u(0) = 1$, $u(2n) = u(n)$, $u(4n + 1) = u(n)$, $u(4n + 3) = -u(2n + 1)$
for `TauCeti.rudinShapiroSign`. -/
theorem rudinShapiroSign_recurrences :
    TauCeti.rudinShapiroSign 0 = 1 ∧
      (∀ n : ℕ, TauCeti.rudinShapiroSign (2 * n) = TauCeti.rudinShapiroSign n) ∧
      (∀ n : ℕ, TauCeti.rudinShapiroSign (4 * n + 1) = TauCeti.rudinShapiroSign n) ∧
      (∀ n : ℕ, TauCeti.rudinShapiroSign (4 * n + 3) = -TauCeti.rudinShapiroSign (2 * n + 1)) :=
  ⟨TauCeti.rudinShapiroSign_zero, TauCeti.rudinShapiroSign_two_mul,
    rudinShapiroSign_four_mul_add_one, rudinShapiroSign_four_mul_add_three⟩

/-- States $A, B, C, D$ of the Golay–Shapiro(–Rudin) $2$-automaton $\mathscr{A}_{gsr}$. -/
inductive RudinShapiroState : Type
  /-- Initial state $A$ with output $1$ and incoming transition label $0$. -/
  | A
  /-- State $B$ with output $1$ and incoming transition label $1$. -/
  | B
  /-- State $C$ with output $-1$ and incoming transition label $1$. -/
  | C
  /-- State $D$ with output $-1$ and incoming transition label $0$. -/
  | D
  deriving DecidableEq

/-- Canonical equivalence between `RudinShapiroState` and `Fin 4`. -/
def rudinShapiroStateEquivFin4 : RudinShapiroState ≃ Fin 4 where
  toFun | .A => 0 | .B => 1 | .C => 2 | .D => 3
  invFun | 0 => .A | 1 => .B | 2 => .C | 3 => .D
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl
/-- `RudinShapiroState` is a `4`-element `Fintype`. -/
instance instFintypeRudinShapiroState : Fintype RudinShapiroState :=
  Fintype.ofEquiv (Fin 4) rudinShapiroStateEquivFin4.symm

/-- The four-state Golay–Shapiro(–Rudin) $2$-automaton $\mathscr{A}_{gsr}$ with output
$o(A) = o(B) = 1$, $o(C) = o(D) = -1$. -/
def rudinShapiroDFAO : TauCeti.DFAO (Fin 2) RudinShapiroState ℤ where
  step s a := match s with
    | .A => if a = 0 then .A else .B | .B => if a = 0 then .A else .C
    | .C => if a = 0 then .D else .B | .D => if a = 0 then .D else .C
  start := .A
  output | .A | .B => 1 | .C | .D => -1
@[simp, grind =] theorem rudinShapiroDFAO_start : rudinShapiroDFAO.start = .A := by rfl
@[simp, grind =] theorem rudinShapiroDFAO_step_A (a : Fin 2) :
    rudinShapiroDFAO.step .A a = if a = 0 then .A else .B := by rfl
@[simp, grind =] theorem rudinShapiroDFAO_step_B (a : Fin 2) :
    rudinShapiroDFAO.step .B a = if a = 0 then .A else .C := by rfl
@[simp, grind =] theorem rudinShapiroDFAO_step_C (a : Fin 2) :
    rudinShapiroDFAO.step .C a = if a = 0 then .D else .B := by rfl
@[simp, grind =] theorem rudinShapiroDFAO_step_D (a : Fin 2) :
    rudinShapiroDFAO.step .D a = if a = 0 then .D else .C := by rfl
@[simp, grind =] theorem rudinShapiroDFAO_output_A : rudinShapiroDFAO.output .A = 1 := by rfl
@[simp, grind =] theorem rudinShapiroDFAO_output_B : rudinShapiroDFAO.output .B = 1 := by rfl
@[simp, grind =] theorem rudinShapiroDFAO_output_C : rudinShapiroDFAO.output .C = -1 := by rfl
@[simp, grind =] theorem rudinShapiroDFAO_output_D : rudinShapiroDFAO.output .D = -1 := by rfl

private def rudinShapiroStateOfNat (n : ℕ) : RudinShapiroState :=
  match TauCeti.rudinShapiro n, n % 2 == 1 with
  | false, false => .A | false, true => .B | true, true => .C | true, false => .D

private theorem output_rudinShapiroStateOfNat (n : ℕ) :
    rudinShapiroDFAO.output (rudinShapiroStateOfNat n) = TauCeti.rudinShapiroSign n := by
  rw [TauCeti.rudinShapiroSign_def]; unfold rudinShapiroStateOfNat
  cases TauCeti.rudinShapiro n <;> cases (n % 2 == 1) <;> rfl

private theorem eval_rudinShapiroDFAO (w : List (Fin 2)) :
    rudinShapiroDFAO.eval w = rudinShapiroStateOfNat (fromDigitsMSB 2 w) := by
  induction w using List.reverseRecOn with
  | nil => simp [TauCeti.DFAO.eval_eq_evalFrom, rudinShapiroStateOfNat]
  | append_singleton w a ih =>
    rw [rudinShapiroDFAO.eval_append_singleton, ih, fromDigitsMSB_append_singleton]
    set n := fromDigitsMSB 2 w; fin_cases a
    · unfold rudinShapiroStateOfNat; have hmod0 : (2 * n) % 2 = 0 := by omega
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
        cases h : TauCeti.rudinShapiro n <;> simp [h, hn, hmod0]
    · unfold rudinShapiroStateOfNat; have hmod1 : (2 * n + 1) % 2 = 1 := by omega
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
        cases h : TauCeti.rudinShapiro n <;> simp [h, hn, hmod1]

/-- `rudinShapiroDFAO` is strictly accessible (strongly connected). -/
theorem isStrictlyAccessible_rudinShapiroDFAO : IsStrictlyAccessible rudinShapiroDFAO := by
  rw [isStrictlyAccessible_iff]
  have hreachA : ∀ r : RudinShapiroState, ∃ u, rudinShapiroDFAO.evalFrom r u = .A :=
    fun | .A => ⟨[], by simp⟩ | .B => ⟨[0], by simp⟩
        | .C => ⟨[1, 0], by simp⟩ | .D => ⟨[1, 1, 0], by simp⟩
  have hfromA : ∀ s : RudinShapiroState, ∃ v, rudinShapiroDFAO.evalFrom .A v = s :=
    fun | .A => ⟨[], by simp⟩ | .B => ⟨[1], by simp⟩
        | .C => ⟨[1, 1], by simp⟩ | .D => ⟨[1, 1, 0], by simp⟩
  intro r s; obtain ⟨u, hu⟩ := hreachA r; obtain ⟨v, hv⟩ := hfromA s
  exact ⟨u ++ v, by rw [rudinShapiroDFAO.evalFrom_append, hu, hv]⟩
/-- `rudinShapiroDFAO` is an internal finite $2$-automaton of `TauCeti.rudinShapiroSign`. -/
theorem isInternal_rudinShapiroDFAO : IsInternal rudinShapiroDFAO TauCeti.rudinShapiroSign := by
  rw [isInternal_iff]
  refine ⟨inferInstance, isStrictlyAccessible_rudinShapiroDFAO.isAccessible, by simp, ?_⟩
  rw [generates_iff_forall]; intro n
  rw [TauCeti.DFAO.compute_def, eval_rudinShapiroDFAO,
    fromDigitsMSB_digits_reverse (by decide), output_rudinShapiroStateOfNat]
/-- `rudinShapiroDFAO` is a minimal $2$-automaton with output. -/
theorem isMinimal_rudinShapiroDFAO : IsMinimal rudinShapiroDFAO := by
  rw [isMinimal_iff_distinguishable]; intro r s hne; rw [distinguishable_iff]
  match r, s with
  | .A, .A | .B, .B | .C, .C | .D, .D => exact absurd rfl hne
  | .A, .B | .B, .A | .C, .D | .D, .C => exact ⟨[1], by simp⟩
  | .A, .C | .A, .D | .B, .C | .B, .D | .C, .A | .C, .B | .D, .A | .D, .B => exact ⟨[], by simp⟩
/-- `rudinShapiroDFAO` is isomorphic to `intrinsicDFAO 2 TauCeti.rudinShapiroSign`. -/
theorem dfaoIso_intrinsic_rudinShapiro :
    Nonempty (DFAOIso rudinShapiroDFAO (intrinsicDFAO 2 TauCeti.rudinShapiroSign)) :=
  dfaoIso_intrinsicDFAO_of_isInternal_of_isMinimal (by decide)
    isInternal_rudinShapiroDFAO isMinimal_rudinShapiroDFAO
/-- The underlying $2$-automaton of `rudinShapiroDFAO` is isomorphic to
`intrinsicAutomaton 2 TauCeti.rudinShapiroSign`. -/
theorem automatonIso_intrinsic_rudinShapiro :
    Nonempty (AutomatonIso rudinShapiroDFAO (intrinsicAutomaton 2 TauCeti.rudinShapiroSign)) :=
  automatonIso_intrinsicAutomaton_of_isInternal_of_isMinimal (by decide)
    isInternal_rudinShapiroDFAO isMinimal_rudinShapiroDFAO

/-- `rudinShapiroDFAO` is homogeneous ($A, D$ of type $0$; $B, C$ of type $1$). -/
theorem isHomogeneousAutomaton_rudinShapiroDFAO : IsHomogeneousAutomaton rudinShapiroDFAO := by
  rw [isHomogeneousAutomaton_iff]; intro s; rw [isHomogeneousState_iff]
  cases s with
  | A => refine ⟨0, fun r τ h ↦ ?_⟩; cases r <;> fin_cases τ <;> simp at h ⊢
  | B => refine ⟨1, fun r τ h ↦ ?_⟩; cases r <;> fin_cases τ <;> simp at h ⊢
  | C => refine ⟨1, fun r τ h ↦ ?_⟩; cases r <;> fin_cases τ <;> simp at h ⊢
  | D => refine ⟨0, fun r τ h ↦ ?_⟩; cases r <;> fin_cases τ <;> simp at h ⊢
/-- `rudinShapiroDFAO` is prefix-transparent. -/
theorem isPrefixTransparentAutomaton_rudinShapiroDFAO :
    IsPrefixTransparentAutomaton rudinShapiroDFAO :=
  isHomogeneousAutomaton_rudinShapiroDFAO.isPrefixTransparentAutomaton
/-- `TauCeti.rudinShapiroSign` is prefix-transparent in base $2$. -/
theorem isPrefixTransparentSeq_rudinShapiroSign :
    IsPrefixTransparentSeq 2 TauCeti.rudinShapiroSign :=
  (isPrefixTransparentSeq_iff_of_isInternal_isMinimal (by decide)
    isInternal_rudinShapiroDFAO isMinimal_rudinShapiroDFAO).mpr
    isPrefixTransparentAutomaton_rudinShapiroDFAO
/-- The base-$2$ prefix opacity of `TauCeti.rudinShapiroSign` equals $0$. -/
theorem seqPrefixOpacity_rudinShapiroSign : seqPrefixOpacity 2 TauCeti.rudinShapiroSign = 0 :=
  (isPrefixTransparentSeq_iff 2 TauCeti.rudinShapiroSign).mp
    isPrefixTransparentSeq_rudinShapiroSign
/-- The base-$2$ prefix opacity complexity of `TauCeti.rudinShapiroSign` equals $0$. -/
theorem seqPrefixOpacityComplexity_rudinShapiroSign :
    seqPrefixOpacityComplexity 2 TauCeti.rudinShapiroSign = 0 :=
  (isPrefixTransparentSeq_iff_complexity_eq_zero (by decide) TauCeti.rudinShapiroSign).mp
    isPrefixTransparentSeq_rudinShapiroSign

end Papers.arxiv_2404_13601
