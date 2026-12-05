module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Fackrell, Hritika Gupta, Peter G.
   Taylor, "Performance Evaluation of Small Call Centres in a Transient Regime",
   arXiv:2403.16399, https://arxiv.org/abs/2403.16399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.MatrixUniformization

/-!
# Four-Level Hierarchical Call Centre State Space, Transitions, and Markov Generator

Formalizes the four-level hierarchical call centre under threshold reservation policies under
standard Lean axioms, covering parameter sets, admissible reservation thresholds, concrete
benchmark parameter tables, the seven-coordinate state space with same-level service and queue
accounting, all arrival, service, and abandonment transition operators with state-space closure,
the conservative continuous-time Markov chain generator matrix, and the state-space boundary
counterexample for unoffset overflow lower bounds.

## Main declarations

* `Papers.arxiv_2403_16399.FourLevelCallCentre`,
  `Papers.arxiv_2403_16399.HasNonnegFourLevelParams`,
  `Papers.arxiv_2403_16399.HasPositiveFourLevelParams`: four-level call centre staffing,
  capacity, arrival, service, overflow service, abandonment, and cost parameters.
* `Papers.arxiv_2403_16399.FourLevelThresholds`,
  `Papers.arxiv_2403_16399.IsAdmissibleThresholds`,
  `Papers.arxiv_2403_16399.admissibleThresholdsFinset`: agent reservation vectors
  `(Θ₂, Θ₃, Θ₄)` bounded by `(k₂, k₃, k₄)`.
* `Papers.arxiv_2403_16399.table4Example1`, `Papers.arxiv_2403_16399.table6Example2`,
  `Papers.arxiv_2403_16399.table8DistExample`, `Papers.arxiv_2403_16399.table9WaitingExample`:
  the four concrete parameter sets used across the numerical studies, each proved to satisfy
  `HasPositiveFourLevelParams`.
* `Papers.arxiv_2403_16399.FourLevelState`, `Papers.arxiv_2403_16399.MemFourLevelSpace`,
  `Papers.arxiv_2403_16399.FourLevelSpace`,
  `Papers.arxiv_2403_16399.memFourLevelSpace_iff_int_bounds`: the seven-coordinate state space
  `S` under threshold reservation, its `Fintype` instance, same-level server and queue-length
  formulas, and exact `ℤ` indicator-minimum characterization.
* `Papers.arxiv_2403_16399.fourLevelTotalRate`, `Papers.arxiv_2403_16399.fourLevelGenerator`,
  `Papers.arxiv_2403_16399.isMarkovGenerator_fourLevelGenerator`,
  `Papers.arxiv_2403_16399.departureRate_fourLevelGenerator`,
  `Papers.arxiv_2403_16399.sum_erase_fourLevelGenerator_mul`,
  `Papers.arxiv_2403_16399.sum_erase_fourLevelGenerator_mul_extend`: conservative Markov rate
  matrix on `FourLevelSpace P Θ` and off-diagonal expectation expansion across all channels.
* `Papers.arxiv_2403_16399.MemLiteralFourLevelSpace`,
  `Papers.arxiv_2403_16399.literalFourLevelSpace_not_invariant_table4Example1`: counterexample
  showing that the literal unoffset lower bounds fail to be invariant under positive-rate level-3
  overflow service completions on `table4Example1`.

## Source correspondence

* `main.tex`, Section 4 (`\label{ab4}`, lines 581–589):
  `FourLevelCallCentre`, `HasNonnegFourLevelParams`, `HasPositiveFourLevelParams`,
  `FourLevelThresholds`, `IsAdmissibleThresholds`, `admissibleThresholdsFinset`.
* `main.tex`, Section 4.1 (`\label{statespace}`, lines 590–605):
  `FourLevelState`, `inServiceSame1`–`inServiceSame4`, `queueCount1`–`queueCount4`,
  `MemFourLevelSpace`, `memFourLevelSpace_iff_int_bounds`, `FourLevelSpace`.
* `main.tex`, Section 4.4 & 4.6 (Tables `\label{eg1t}`, lines 668–820, 959–1044,
  1176–1200): `table4Example1`, `table6Example2`, `table8DistExample`, `table9WaitingExample`,
  `waitingInitialFourLevelState`.
* `main.tex`, Section 4.2 & Appendix A (`\label{SubS:Transition}`,
  lines 606–616, 1456–1492) and Appendix B (`\label{laplace}`, line 1509): `arrNext1`–`arrNext4`,
  `srvSameNext1`–`srvSameNext4`, `srvOverNext1`–`srvOverNext3`, `abNext1`–`abNext4`,
  `fourLevelTotalRate`, `fourLevelGenerator`, `isMarkovGenerator_fourLevelGenerator`,
  `departureRate_fourLevelGenerator`, `sum_erase_fourLevelGenerator_mul`.

## Formalization Notes

* In `arXiv:2403.16399`, Section 4.1 (lines 596–604), the displayed lower bounds on `(a₁, b₁, c₁)`
  omit the cross-trained busy-agent offsets `b₁` (at level 2), `a₁` and `c₁` (at level 3), and
  `b₁` (at level 3 capacity). Theorem `literalFourLevelSpace_not_invariant_table4Example1` exhibits
  a state in the literal set on `table4Example1` with `Θ = (0, 0, 0)` that exits the literal set
  upon a positive-rate level-3 overflow service completion; `MemFourLevelSpace` and
  `memFourLevelSpace_iff_int_bounds` formalize the exact offset reservation invariants.
* In `arXiv:2403.16399`, Appendix A (`\label{SubS:Transition}`, lines 1468, 1480–1481), several
  displayed indicator subscripts omit `a₁`, `b₁`, or `c₁` when testing remaining same-level
  capacity; `arrNext2`, `arrNext3`, `srvOverNext2`, and `srvSameNext3` include the exact offsets
  so `FourLevelSpace P Θ` is closed under all active transitions.
-/

public section

namespace Papers.arxiv_2403_16399

/-! ### 1. Four-level call centre parameters, thresholds, and benchmark tables -/

/-- Staffing, capacity, rate, and cost parameters of a four-level hierarchical call centre. -/
@[ext]
structure FourLevelCallCentre where
  /-- Staffing count of level-1 agents (`k₁`). -/ k₁ : ℕ
  /-- Staffing count of level-2 agents (`k₂`). -/ k₂ : ℕ
  /-- Staffing count of level-3 agents (`k₃`). -/ k₃ : ℕ
  /-- Staffing count of level-4 agents (`k₄`). -/ k₄ : ℕ
  /-- Shared total caller capacity (`ℓ`). -/ ℓ : ℕ
  /-- Poisson arrival rate of level-1 callers (`λ₁`). -/ «λ₁» : ℝ
  /-- Poisson arrival rate of level-2 callers (`λ₂`). -/ «λ₂» : ℝ
  /-- Poisson arrival rate of level-3 callers (`λ₃`). -/ «λ₃» : ℝ
  /-- Poisson arrival rate of level-4 callers (`λ₄`). -/ «λ₄» : ℝ
  /-- Same-level exponential service rate at level 1 (`μ₁`). -/ μ₁ : ℝ
  /-- Same-level exponential service rate at level 2 (`μ₂`). -/ μ₂ : ℝ
  /-- Same-level exponential service rate at level 3 (`μ₃`). -/ μ₃ : ℝ
  /-- Same-level exponential service rate at level 4 (`μ₄`). -/ μ₄ : ℝ
  /-- Overflow exponential service rate of level-1 callers at level 2 (`μ₁'`). -/ μ₁' : ℝ
  /-- Overflow exponential service rate of level-2 callers at level 3 (`μ₂'`). -/ μ₂' : ℝ
  /-- Overflow exponential service rate of level-3 callers at level 4 (`μ₃'`). -/ μ₃' : ℝ
  /-- Per-caller exponential abandonment rate at level 1 (`θ₁`). -/ θ₁ : ℝ
  /-- Per-caller exponential abandonment rate at level 2 (`θ₂`). -/ θ₂ : ℝ
  /-- Per-caller exponential abandonment rate at level 3 (`θ₃`). -/ θ₃ : ℝ
  /-- Per-caller exponential abandonment rate at level 4 (`θ₄`). -/ θ₄ : ℝ
  /-- Cost incurred per level-1 abandonment (`γ₁`). -/ γ₁ : ℝ
  /-- Cost incurred per level-2 abandonment (`γ₂`). -/ γ₂ : ℝ
  /-- Cost incurred per level-3 abandonment (`γ₃`). -/ γ₃ : ℝ
  /-- Cost incurred per level-4 abandonment (`γ₄`). -/ γ₄ : ℝ
  /-- Blocking cost incurred per lost arrival at capacity (`β`). -/ β : ℝ

/-- Nonnegativity of all arrival, service, abandonment, and cost parameters of `P`. -/
def HasNonnegFourLevelParams (P : FourLevelCallCentre) : Prop :=
  0 ≤ P.«λ₁» ∧ 0 ≤ P.«λ₂» ∧ 0 ≤ P.«λ₃» ∧ 0 ≤ P.«λ₄» ∧
  0 ≤ P.μ₁ ∧ 0 ≤ P.μ₂ ∧ 0 ≤ P.μ₃ ∧ 0 ≤ P.μ₄ ∧
  0 ≤ P.μ₁' ∧ 0 ≤ P.μ₂' ∧ 0 ≤ P.μ₃' ∧
  0 ≤ P.θ₁ ∧ 0 ≤ P.θ₂ ∧ 0 ≤ P.θ₃ ∧ 0 ≤ P.θ₄ ∧
  0 ≤ P.γ₁ ∧ 0 ≤ P.γ₂ ∧ 0 ≤ P.γ₃ ∧ 0 ≤ P.γ₄ ∧ 0 ≤ P.β

theorem hasNonnegFourLevelParams_def (P : FourLevelCallCentre) :
    HasNonnegFourLevelParams P ↔
      0 ≤ P.«λ₁» ∧ 0 ≤ P.«λ₂» ∧ 0 ≤ P.«λ₃» ∧ 0 ≤ P.«λ₄» ∧
      0 ≤ P.μ₁ ∧ 0 ≤ P.μ₂ ∧ 0 ≤ P.μ₃ ∧ 0 ≤ P.μ₄ ∧
      0 ≤ P.μ₁' ∧ 0 ≤ P.μ₂' ∧ 0 ≤ P.μ₃' ∧
      0 ≤ P.θ₁ ∧ 0 ≤ P.θ₂ ∧ 0 ≤ P.θ₃ ∧ 0 ≤ P.θ₄ ∧
      0 ≤ P.γ₁ ∧ 0 ≤ P.γ₂ ∧ 0 ≤ P.γ₃ ∧ 0 ≤ P.γ₄ ∧ 0 ≤ P.β := by rfl

@[simp, grind =]
theorem hasNonnegFourLevelParams_iff (P : FourLevelCallCentre) :
    HasNonnegFourLevelParams P ↔
      0 ≤ P.«λ₁» ∧ 0 ≤ P.«λ₂» ∧ 0 ≤ P.«λ₃» ∧ 0 ≤ P.«λ₄» ∧
      0 ≤ P.μ₁ ∧ 0 ≤ P.μ₂ ∧ 0 ≤ P.μ₃ ∧ 0 ≤ P.μ₄ ∧
      0 ≤ P.μ₁' ∧ 0 ≤ P.μ₂' ∧ 0 ≤ P.μ₃' ∧
      0 ≤ P.θ₁ ∧ 0 ≤ P.θ₂ ∧ 0 ≤ P.θ₃ ∧ 0 ≤ P.θ₄ ∧
      0 ≤ P.γ₁ ∧ 0 ≤ P.γ₂ ∧ 0 ≤ P.γ₃ ∧ 0 ≤ P.γ₄ ∧ 0 ≤ P.β := by rfl

/-- Strict positivity of staffing, capacity, arrival, service, and abandonment rates, together
with nonnegative abandonment and blocking costs. -/
def HasPositiveFourLevelParams (P : FourLevelCallCentre) : Prop :=
  0 < P.k₁ ∧ 0 < P.k₂ ∧ 0 < P.k₃ ∧ 0 < P.k₄ ∧ 0 < P.ℓ ∧
  0 < P.«λ₁» ∧ 0 < P.«λ₂» ∧ 0 < P.«λ₃» ∧ 0 < P.«λ₄» ∧
  0 < P.μ₁ ∧ 0 < P.μ₂ ∧ 0 < P.μ₃ ∧ 0 < P.μ₄ ∧
  0 < P.μ₁' ∧ 0 < P.μ₂' ∧ 0 < P.μ₃' ∧
  0 < P.θ₁ ∧ 0 < P.θ₂ ∧ 0 < P.θ₃ ∧ 0 < P.θ₄ ∧
  0 ≤ P.γ₁ ∧ 0 ≤ P.γ₂ ∧ 0 ≤ P.γ₃ ∧ 0 ≤ P.γ₄ ∧ 0 ≤ P.β

theorem hasPositiveFourLevelParams_def (P : FourLevelCallCentre) :
    HasPositiveFourLevelParams P ↔
      0 < P.k₁ ∧ 0 < P.k₂ ∧ 0 < P.k₃ ∧ 0 < P.k₄ ∧ 0 < P.ℓ ∧
      0 < P.«λ₁» ∧ 0 < P.«λ₂» ∧ 0 < P.«λ₃» ∧ 0 < P.«λ₄» ∧
      0 < P.μ₁ ∧ 0 < P.μ₂ ∧ 0 < P.μ₃ ∧ 0 < P.μ₄ ∧
      0 < P.μ₁' ∧ 0 < P.μ₂' ∧ 0 < P.μ₃' ∧
      0 < P.θ₁ ∧ 0 < P.θ₂ ∧ 0 < P.θ₃ ∧ 0 < P.θ₄ ∧
      0 ≤ P.γ₁ ∧ 0 ≤ P.γ₂ ∧ 0 ≤ P.γ₃ ∧ 0 ≤ P.γ₄ ∧ 0 ≤ P.β := by rfl

@[simp, grind =]
theorem hasPositiveFourLevelParams_iff (P : FourLevelCallCentre) :
    HasPositiveFourLevelParams P ↔
      0 < P.k₁ ∧ 0 < P.k₂ ∧ 0 < P.k₃ ∧ 0 < P.k₄ ∧ 0 < P.ℓ ∧
      0 < P.«λ₁» ∧ 0 < P.«λ₂» ∧ 0 < P.«λ₃» ∧ 0 < P.«λ₄» ∧
      0 < P.μ₁ ∧ 0 < P.μ₂ ∧ 0 < P.μ₃ ∧ 0 < P.μ₄ ∧
      0 < P.μ₁' ∧ 0 < P.μ₂' ∧ 0 < P.μ₃' ∧
      0 < P.θ₁ ∧ 0 < P.θ₂ ∧ 0 < P.θ₃ ∧ 0 < P.θ₄ ∧
      0 ≤ P.γ₁ ∧ 0 ≤ P.γ₂ ∧ 0 ≤ P.γ₃ ∧ 0 ≤ P.γ₄ ∧ 0 ≤ P.β := by rfl

/-- Positive four-level parameters imply nonnegative four-level parameters. -/
theorem HasPositiveFourLevelParams.hasNonneg {P : FourLevelCallCentre}
    (hP : HasPositiveFourLevelParams P) : HasNonnegFourLevelParams P := by
  rcases hP with ⟨_, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
  exact ⟨h1.le, h2.le, h3.le, h4.le, h5.le, h6.le, h7.le, h8.le, h9.le, h10.le, h11.le,
    h12.le, h13.le, h14.le, h15.le, h16, h17, h18, h19, h20⟩

/-- Sum of arrival rates across all four caller levels. -/
def totalArrivalRate (P : FourLevelCallCentre) : ℝ := P.«λ₁» + P.«λ₂» + P.«λ₃» + P.«λ₄»
theorem totalArrivalRate_def (P : FourLevelCallCentre) :
    totalArrivalRate P = P.«λ₁» + P.«λ₂» + P.«λ₃» + P.«λ₄» := by rfl
@[simp, grind =] theorem totalArrivalRate_apply (P : FourLevelCallCentre) :
    totalArrivalRate P = P.«λ₁» + P.«λ₂» + P.«λ₃» + P.«λ₄» := by rfl

theorem totalArrivalRate_nonneg {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P) :
    0 ≤ totalArrivalRate P := by
  rcases hP with ⟨h1, h2, h3, h4, _⟩; linarith [totalArrivalRate_def P]

theorem totalArrivalRate_pos {P : FourLevelCallCentre} (hP : HasPositiveFourLevelParams P) :
    0 < totalArrivalRate P := by
  rcases hP with ⟨_, _, _, _, _, h1, h2, h3, h4, _⟩; linarith [totalArrivalRate_def P]

/-- Reservation threshold vector `(Θ₂, Θ₃, Θ₄)` specifying reserved agents at levels 2–4. -/
@[ext]
structure FourLevelThresholds where
  /-- Number of level-2 agents reserved (`Θ₂`). -/ Θ₂ : ℕ
  /-- Number of level-3 agents reserved (`Θ₃`). -/ Θ₃ : ℕ
  /-- Number of level-4 agents reserved (`Θ₄`). -/ Θ₄ : ℕ
  deriving DecidableEq

/-- A threshold vector `Θ` is admissible for `P` when each `Θᵢ` is at most `kᵢ`. -/
def IsAdmissibleThresholds (P : FourLevelCallCentre) (Θ : FourLevelThresholds) : Prop :=
  Θ.Θ₂ ≤ P.k₂ ∧ Θ.Θ₃ ≤ P.k₃ ∧ Θ.Θ₄ ≤ P.k₄
theorem isAdmissibleThresholds_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    IsAdmissibleThresholds P Θ ↔ Θ.Θ₂ ≤ P.k₂ ∧ Θ.Θ₃ ≤ P.k₃ ∧ Θ.Θ₄ ≤ P.k₄ := by rfl
@[simp, grind =] theorem isAdmissibleThresholds_iff (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) :
    IsAdmissibleThresholds P Θ ↔ Θ.Θ₂ ≤ P.k₂ ∧ Θ.Θ₃ ≤ P.k₃ ∧ Θ.Θ₄ ≤ P.k₄ := by rfl

instance instDecidablePredIsAdmissibleThresholds (P : FourLevelCallCentre) :
    DecidablePred (IsAdmissibleThresholds P) :=
  fun Θ ↦ decidable_of_iff _ (isAdmissibleThresholds_iff P Θ).symm

/-- Zero reservation policy `(0, 0, 0)` with full upward flexibility. -/
def zeroFourLevelThresholds : FourLevelThresholds := ⟨0, 0, 0⟩
theorem zeroFourLevelThresholds_def : zeroFourLevelThresholds = ⟨0, 0, 0⟩ := by rfl
@[simp, grind =] theorem zeroFourLevelThresholds_Θ₂ : zeroFourLevelThresholds.Θ₂ = 0 := by rfl
@[simp, grind =] theorem zeroFourLevelThresholds_Θ₃ : zeroFourLevelThresholds.Θ₃ = 0 := by rfl
@[simp, grind =] theorem zeroFourLevelThresholds_Θ₄ : zeroFourLevelThresholds.Θ₄ = 0 := by rfl

/-- Complete reservation policy `(k₂, k₃, k₄)` disallowing all upward overflow. -/
def completeFourLevelThresholds (P : FourLevelCallCentre) : FourLevelThresholds :=
  ⟨P.k₂, P.k₃, P.k₄⟩
theorem completeFourLevelThresholds_def (P : FourLevelCallCentre) :
    completeFourLevelThresholds P = ⟨P.k₂, P.k₃, P.k₄⟩ := by rfl
@[simp, grind =] theorem completeFourLevelThresholds_Θ₂ (P : FourLevelCallCentre) :
    (completeFourLevelThresholds P).Θ₂ = P.k₂ := by rfl
@[simp, grind =] theorem completeFourLevelThresholds_Θ₃ (P : FourLevelCallCentre) :
    (completeFourLevelThresholds P).Θ₃ = P.k₃ := by rfl
@[simp, grind =] theorem completeFourLevelThresholds_Θ₄ (P : FourLevelCallCentre) :
    (completeFourLevelThresholds P).Θ₄ = P.k₄ := by rfl

theorem isAdmissibleThresholds_zero (P : FourLevelCallCentre) :
    IsAdmissibleThresholds P zeroFourLevelThresholds :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem isAdmissibleThresholds_complete (P : FourLevelCallCentre) :
    IsAdmissibleThresholds P (completeFourLevelThresholds P) := by
  simp [isAdmissibleThresholds_iff]

/-- Finite set of all admissible reservation threshold vectors `(Θ₂, Θ₃, Θ₄)` for `P`. -/
def admissibleThresholdsFinset (P : FourLevelCallCentre) : Finset FourLevelThresholds :=
  ((Finset.Iic P.k₂ ×ˢ Finset.Iic P.k₃) ×ˢ Finset.Iic P.k₄).map
    ⟨fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, by
      rintro ⟨⟨a₂, a₃⟩, a₄⟩ ⟨⟨b₂, b₃⟩, b₄⟩ h; cases h; rfl⟩

@[simp, grind =]
theorem mem_admissibleThresholdsFinset (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    Θ ∈ admissibleThresholdsFinset P ↔ IsAdmissibleThresholds P Θ := by
  simp only [admissibleThresholdsFinset, Finset.mem_map, Finset.mem_product, Finset.mem_Iic,
    isAdmissibleThresholds_iff]
  exact ⟨by rintro ⟨⟨⟨t₂, t₃⟩, t₄⟩, ⟨⟨h₂, h₃⟩, h₄⟩, rfl⟩; exact ⟨h₂, h₃, h₄⟩,
    fun ⟨h₂, h₃, h₄⟩ ↦ ⟨⟨⟨Θ.Θ₂, Θ.Θ₃⟩, Θ.Θ₄⟩, ⟨⟨h₂, h₃⟩, h₄⟩, by cases Θ; rfl⟩⟩

theorem admissibleThresholdsFinset_nonempty (P : FourLevelCallCentre) :
    (admissibleThresholdsFinset P).Nonempty :=
  ⟨zeroFourLevelThresholds,
    (mem_admissibleThresholdsFinset P _).mpr (isAdmissibleThresholds_zero P)⟩

@[simp, grind =]
theorem card_admissibleThresholdsFinset (P : FourLevelCallCentre) :
    (admissibleThresholdsFinset P).card = (P.k₂ + 1) * (P.k₃ + 1) * (P.k₄ + 1) := by
  simp [admissibleThresholdsFinset, mul_assoc]

/-- Benchmark four-level call centre parameter set with balanced unit abandonment costs. -/
noncomputable def table4Example1 : FourLevelCallCentre :=
  { k₁ := 3, k₂ := 2, k₃ := 2, k₄ := 2, ℓ := 10,
    «λ₁» := 1, «λ₂» := 1 / 2, «λ₃» := 1 / 5, «λ₄» := 1 / 8,
    μ₁ := 2 / 3, μ₂ := 1 / 2, μ₃ := 1 / 4, μ₄ := 1 / 6,
    μ₁' := 2 / 3, μ₂' := 1 / 2, μ₃' := 1 / 4,
    θ₁ := 2, θ₂ := 1, θ₃ := 1, θ₄ := 1, γ₁ := 1, γ₂ := 1, γ₃ := 1, γ₄ := 1, β := 0 }

theorem table4Example1_def :
    table4Example1 =
      { k₁ := 3, k₂ := 2, k₃ := 2, k₄ := 2, ℓ := 10,
        «λ₁» := 1, «λ₂» := 1 / 2, «λ₃» := 1 / 5, «λ₄» := 1 / 8,
        μ₁ := 2 / 3, μ₂ := 1 / 2, μ₃ := 1 / 4, μ₄ := 1 / 6,
        μ₁' := 2 / 3, μ₂' := 1 / 2, μ₃' := 1 / 4,
        θ₁ := 2, θ₂ := 1, θ₃ := 1, θ₄ := 1, γ₁ := 1, γ₂ := 1, γ₃ := 1, γ₄ := 1, β := 0 } := by rfl

theorem hasPositiveFourLevelParams_table4Example1 :
    HasPositiveFourLevelParams table4Example1 := by
  rw [hasPositiveFourLevelParams_iff, table4Example1_def]; norm_num

/-- Benchmark four-level call centre parameter set with high-priority level-4 abandonment cost. -/
noncomputable def table6Example2 : FourLevelCallCentre :=
  { k₁ := 3, k₂ := 2, k₃ := 2, k₄ := 2, ℓ := 10,
    «λ₁» := 1, «λ₂» := 1 / 2, «λ₃» := 1 / 4, «λ₄» := 1 / 4,
    μ₁ := 2 / 3, μ₂ := 1 / 2, μ₃ := 1 / 4, μ₄ := 1 / 2,
    μ₁' := 2 / 3, μ₂' := 1 / 2, μ₃' := 1 / 4,
    θ₁ := 2, θ₂ := 1, θ₃ := 1, θ₄ := 1, γ₁ := 1, γ₂ := 1, γ₃ := 1, γ₄ := 4, β := 0 }

theorem table6Example2_def :
    table6Example2 =
      { k₁ := 3, k₂ := 2, k₃ := 2, k₄ := 2, ℓ := 10,
        «λ₁» := 1, «λ₂» := 1 / 2, «λ₃» := 1 / 4, «λ₄» := 1 / 4,
        μ₁ := 2 / 3, μ₂ := 1 / 2, μ₃ := 1 / 4, μ₄ := 1 / 2,
        μ₁' := 2 / 3, μ₂' := 1 / 2, μ₃' := 1 / 4,
        θ₁ := 2, θ₂ := 1, θ₃ := 1, θ₄ := 1, γ₁ := 1, γ₂ := 1, γ₃ := 1, γ₄ := 4, β := 0 } := by rfl

theorem hasPositiveFourLevelParams_table6Example2 :
    HasPositiveFourLevelParams table6Example2 := by
  rw [hasPositiveFourLevelParams_iff, table6Example2_def]; norm_num

/-- Benchmark four-level call centre parameter set for waiting-time distribution curves. -/
noncomputable def table8DistExample : FourLevelCallCentre :=
  { k₁ := 2, k₂ := 2, k₃ := 1, k₄ := 1, ℓ := 10,
    «λ₁» := 1, «λ₂» := 1 / 2, «λ₃» := 1 / 4, «λ₄» := 1 / 6,
    μ₁ := 2 / 3, μ₂ := 1 / 2, μ₃ := 1 / 3, μ₄ := 1 / 6,
    μ₁' := 2 / 3, μ₂' := 1 / 2, μ₃' := 1 / 3,
    θ₁ := 1, θ₂ := 1 / 2, θ₃ := 1 / 4, θ₄ := 1 / 4,
    γ₁ := 1, γ₂ := 1, γ₃ := 1, γ₄ := 1, β := 0 }

theorem table8DistExample_def :
    table8DistExample =
      { k₁ := 2, k₂ := 2, k₃ := 1, k₄ := 1, ℓ := 10,
        «λ₁» := 1, «λ₂» := 1 / 2, «λ₃» := 1 / 4, «λ₄» := 1 / 6,
        μ₁ := 2 / 3, μ₂ := 1 / 2, μ₃ := 1 / 3, μ₄ := 1 / 6,
        μ₁' := 2 / 3, μ₂' := 1 / 2, μ₃' := 1 / 3,
        θ₁ := 1, θ₂ := 1 / 2, θ₃ := 1 / 4, θ₄ := 1 / 4,
        γ₁ := 1, γ₂ := 1, γ₃ := 1, γ₄ := 1, β := 0 } := by rfl

theorem hasPositiveFourLevelParams_table8DistExample :
    HasPositiveFourLevelParams table8DistExample := by
  rw [hasPositiveFourLevelParams_iff, table8DistExample_def]; norm_num

/-- Benchmark four-level call centre parameter set with slower cross-trained overflow service. -/
noncomputable def table9WaitingExample : FourLevelCallCentre :=
  { k₁ := 3, k₂ := 2, k₃ := 1, k₄ := 1, ℓ := 10,
    «λ₁» := 1, «λ₂» := 1 / 2, «λ₃» := 1 / 4, «λ₄» := 1 / 8,
    μ₁ := 2 / 3, μ₂ := 1 / 2, μ₃ := 1 / 4, μ₄ := 1 / 4,
    μ₁' := 2 / 3, μ₂' := 1 / 8, μ₃' := 1 / 16,
    θ₁ := 2, θ₂ := 1, θ₃ := 1, θ₄ := 1, γ₁ := 1, γ₂ := 1, γ₃ := 1, γ₄ := 1, β := 0 }

theorem table9WaitingExample_def :
    table9WaitingExample =
      { k₁ := 3, k₂ := 2, k₃ := 1, k₄ := 1, ℓ := 10,
        «λ₁» := 1, «λ₂» := 1 / 2, «λ₃» := 1 / 4, «λ₄» := 1 / 8,
        μ₁ := 2 / 3, μ₂ := 1 / 2, μ₃ := 1 / 4, μ₄ := 1 / 4,
        μ₁' := 2 / 3, μ₂' := 1 / 8, μ₃' := 1 / 16,
        θ₁ := 2, θ₂ := 1, θ₃ := 1, θ₄ := 1, γ₁ := 1, γ₂ := 1, γ₃ := 1, γ₄ := 1, β := 0 } := by rfl

theorem hasPositiveFourLevelParams_table9WaitingExample :
    HasPositiveFourLevelParams table9WaitingExample := by
  rw [hasPositiveFourLevelParams_iff, table9WaitingExample_def]; norm_num

/-! ### 2. Seven-coordinate state space and server/queue accounting -/

/-- Seven-coordinate state `(a, a₁, b, b₁, c, c₁, d)` tracking caller totals at levels 1–4 and
cross-trained overflow callers at levels 2–4. -/
@[ext]
structure FourLevelState where
  /-- Total level-1 callers in the system (`a`). -/ a : ℕ
  /-- Overflow level-1 callers served at level 2 (`a₁`). -/ a₁ : ℕ
  /-- Total level-2 callers in the system (`b`). -/ b : ℕ
  /-- Overflow level-2 callers served at level 3 (`b₁`). -/ b₁ : ℕ
  /-- Total level-3 callers in the system (`c`). -/ c : ℕ
  /-- Overflow level-3 callers served at level 4 (`c₁`). -/ c₁ : ℕ
  /-- Total level-4 callers in the system (`d`). -/ d : ℕ
  deriving DecidableEq

/-- Empty call centre state `(0, 0, 0, 0, 0, 0, 0)`. -/
def emptyFourLevelState : FourLevelState := ⟨0, 0, 0, 0, 0, 0, 0⟩
theorem emptyFourLevelState_def : emptyFourLevelState = ⟨0, 0, 0, 0, 0, 0, 0⟩ := by rfl

/-- Non-empty initial state `(1, 0, 2, 0, 1, 0, 0)` used in waiting-time sensitivity studies. -/
def waitingInitialFourLevelState : FourLevelState := ⟨1, 0, 2, 0, 1, 0, 0⟩
theorem waitingInitialFourLevelState_def :
    waitingInitialFourLevelState = ⟨1, 0, 2, 0, 1, 0, 0⟩ := by rfl

/-- Total number of callers `a + b + c + d` across all four levels in state `s`. -/
def FourLevelState.totalCallers (s : FourLevelState) : ℕ := s.a + s.b + s.c + s.d
theorem FourLevelState.totalCallers_def (s : FourLevelState) :
    s.totalCallers = s.a + s.b + s.c + s.d := by rfl
@[simp, grind =] theorem FourLevelState.totalCallers_apply (s : FourLevelState) :
    s.totalCallers = s.a + s.b + s.c + s.d := by rfl
@[grind =] theorem totalCallers_emptyFourLevelState :
    emptyFourLevelState.totalCallers = 0 := by rfl

section Accounting
variable (P : FourLevelCallCentre) (s : FourLevelState)

/-- Number of level-1 callers served by level-1 agents: `min(a - a₁, k₁)`. -/
def inServiceSame1 : ℕ := min (s.a - s.a₁) P.k₁
theorem inServiceSame1_def : inServiceSame1 P s = min (s.a - s.a₁) P.k₁ := by rfl
@[simp, grind =] theorem inServiceSame1_apply : inServiceSame1 P s = min (s.a - s.a₁) P.k₁ := by
  rfl

/-- Number of level-2 callers served by level-2 agents: `min(b - b₁, k₂ - a₁)`. -/
def inServiceSame2 : ℕ := min (s.b - s.b₁) (P.k₂ - s.a₁)
theorem inServiceSame2_def : inServiceSame2 P s = min (s.b - s.b₁) (P.k₂ - s.a₁) := by rfl
@[simp, grind =] theorem inServiceSame2_apply :
    inServiceSame2 P s = min (s.b - s.b₁) (P.k₂ - s.a₁) := by rfl

/-- Number of level-3 callers served by level-3 agents: `min(c - c₁, k₃ - b₁)`. -/
def inServiceSame3 : ℕ := min (s.c - s.c₁) (P.k₃ - s.b₁)
theorem inServiceSame3_def : inServiceSame3 P s = min (s.c - s.c₁) (P.k₃ - s.b₁) := by rfl
@[simp, grind =] theorem inServiceSame3_apply :
    inServiceSame3 P s = min (s.c - s.c₁) (P.k₃ - s.b₁) := by rfl

/-- Number of level-4 callers served by level-4 agents: `min(d, k₄ - c₁)`. -/
def inServiceSame4 : ℕ := min s.d (P.k₄ - s.c₁)
theorem inServiceSame4_def : inServiceSame4 P s = min s.d (P.k₄ - s.c₁) := by rfl
@[simp, grind =] theorem inServiceSame4_apply :
    inServiceSame4 P s = min s.d (P.k₄ - s.c₁) := by rfl

/-- Number of level-1 callers waiting in queue: `a - (k₁ + a₁)`. -/
def queueCount1 : ℕ := s.a - (P.k₁ + s.a₁)
theorem queueCount1_def : queueCount1 P s = s.a - (P.k₁ + s.a₁) := by rfl
@[simp, grind =] theorem queueCount1_apply : queueCount1 P s = s.a - (P.k₁ + s.a₁) := by rfl

/-- Number of level-2 callers waiting in queue: `b - ((k₂ - a₁) + b₁)`. -/
def queueCount2 : ℕ := s.b - ((P.k₂ - s.a₁) + s.b₁)
theorem queueCount2_def : queueCount2 P s = s.b - ((P.k₂ - s.a₁) + s.b₁) := by rfl
@[simp, grind =] theorem queueCount2_apply :
    queueCount2 P s = s.b - ((P.k₂ - s.a₁) + s.b₁) := by rfl

/-- Number of level-3 callers waiting in queue: `c - ((k₃ - b₁) + c₁)`. -/
def queueCount3 : ℕ := s.c - ((P.k₃ - s.b₁) + s.c₁)
theorem queueCount3_def : queueCount3 P s = s.c - ((P.k₃ - s.b₁) + s.c₁) := by rfl
@[simp, grind =] theorem queueCount3_apply :
    queueCount3 P s = s.c - ((P.k₃ - s.b₁) + s.c₁) := by rfl

/-- Number of level-4 callers waiting in queue: `d - (k₄ - c₁)`. -/
def queueCount4 : ℕ := s.d - (P.k₄ - s.c₁)
theorem queueCount4_def : queueCount4 P s = s.d - (P.k₄ - s.c₁) := by rfl
@[simp, grind =] theorem queueCount4_apply : queueCount4 P s = s.d - (P.k₄ - s.c₁) := by rfl

/-- Exact `ℤ` `min` formula for `inServiceSame1` when `a₁ ≤ a`. -/
theorem coe_inServiceSame1_eq_min (ha : s.a₁ ≤ s.a) :
    (inServiceSame1 P s : ℤ) = min ((s.a : ℤ) - s.a₁) P.k₁ := by
  simp only [inServiceSame1_apply]; omega

/-- Exact `ℤ` `min` formula for `inServiceSame2` when `b₁ ≤ b` and `a₁ ≤ k₂`. -/
theorem coe_inServiceSame2_eq_min (hb : s.b₁ ≤ s.b) (ha : s.a₁ ≤ P.k₂) :
    (inServiceSame2 P s : ℤ) = min ((s.b : ℤ) - s.b₁) ((P.k₂ : ℤ) - s.a₁) := by
  simp only [inServiceSame2_apply]; omega

/-- Exact `ℤ` `min` formula for `inServiceSame3` when `c₁ ≤ c` and `b₁ ≤ k₃`. -/
theorem coe_inServiceSame3_eq_min (hc : s.c₁ ≤ s.c) (hb : s.b₁ ≤ P.k₃) :
    (inServiceSame3 P s : ℤ) = min ((s.c : ℤ) - s.c₁) ((P.k₃ : ℤ) - s.b₁) := by
  simp only [inServiceSame3_apply]; omega

/-- Exact `ℤ` `min` formula for `inServiceSame4` when `c₁ ≤ k₄`. -/
theorem coe_inServiceSame4_eq_min (hc : s.c₁ ≤ P.k₄) :
    (inServiceSame4 P s : ℤ) = min (s.d : ℤ) ((P.k₄ : ℤ) - s.c₁) := by
  simp only [inServiceSame4_apply]; omega

/-- Exact `ℤ` `max` formula for `queueCount1`. -/
theorem coe_queueCount1_eq_max :
    (queueCount1 P s : ℤ) = max 0 ((s.a : ℤ) - (P.k₁ + s.a₁)) := by
  simp only [queueCount1_apply]; omega

/-- Exact `ℤ` `max` formula for `queueCount2` when `a₁ ≤ k₂`. -/
theorem coe_queueCount2_eq_max (ha : s.a₁ ≤ P.k₂) :
    (queueCount2 P s : ℤ) = max 0 ((s.b : ℤ) - ((P.k₂ : ℤ) - s.a₁ + s.b₁)) := by
  simp only [queueCount2_apply]; omega

/-- Exact `ℤ` `max` formula for `queueCount3` when `b₁ ≤ k₃`. -/
theorem coe_queueCount3_eq_max (hb : s.b₁ ≤ P.k₃) :
    (queueCount3 P s : ℤ) = max 0 ((s.c : ℤ) - ((P.k₃ : ℤ) - s.b₁ + s.c₁)) := by
  simp only [queueCount3_apply]; omega

/-- Exact `ℤ` `max` formula for `queueCount4` when `c₁ ≤ k₄`. -/
theorem coe_queueCount4_eq_max (hc : s.c₁ ≤ P.k₄) :
    (queueCount4 P s : ℤ) = max 0 ((s.d : ℤ) - ((P.k₄ : ℤ) - s.c₁)) := by
  simp only [queueCount4_apply]; omega

theorem caller_conservation_level1 (ha : s.a₁ ≤ s.a) :
    s.a = s.a₁ + inServiceSame1 P s + queueCount1 P s := by
  simp only [inServiceSame1_apply, queueCount1_apply]; omega

theorem caller_conservation_level2 (hb : s.b₁ ≤ s.b) :
    s.b = s.b₁ + inServiceSame2 P s + queueCount2 P s := by
  simp only [inServiceSame2_apply, queueCount2_apply]; omega

theorem caller_conservation_level3 (hc : s.c₁ ≤ s.c) :
    s.c = s.c₁ + inServiceSame3 P s + queueCount3 P s := by
  simp only [inServiceSame3_apply, queueCount3_apply]; omega

theorem caller_conservation_level4 :
    s.d = inServiceSame4 P s + queueCount4 P s := by
  simp only [inServiceSame4_apply, queueCount4_apply]; omega

end Accounting

/-- State-space membership predicate `s ∈ S` for the four-level threshold reservation policy:
total callers at most `ℓ`, overflow counts bounded by available unreserved capacity and caller
counts, and non-idling reservation invariants across adjacent levels. -/
def MemFourLevelSpace (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (s : FourLevelState) : Prop :=
  s.totalCallers ≤ P.ℓ ∧
  s.a₁ ≤ min (P.k₂ - Θ.Θ₂) s.a ∧
  s.b₁ ≤ min (P.k₃ - Θ.Θ₃) s.b ∧
  s.c₁ ≤ min (P.k₄ - Θ.Θ₄) s.c ∧
  ¬ (P.k₁ < s.a - s.a₁ ∧ s.b - s.b₁ + Θ.Θ₂ + s.a₁ < P.k₂) ∧
  ¬ (P.k₂ - s.a₁ < s.b - s.b₁ ∧ s.c - s.c₁ + Θ.Θ₃ + s.b₁ < P.k₃) ∧
  ¬ (P.k₃ - s.b₁ < s.c - s.c₁ ∧ s.d + Θ.Θ₄ + s.c₁ < P.k₄)

theorem memFourLevelSpace_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (s : FourLevelState) :
    MemFourLevelSpace P Θ s ↔
      s.totalCallers ≤ P.ℓ ∧
      s.a₁ ≤ min (P.k₂ - Θ.Θ₂) s.a ∧
      s.b₁ ≤ min (P.k₃ - Θ.Θ₃) s.b ∧
      s.c₁ ≤ min (P.k₄ - Θ.Θ₄) s.c ∧
      ¬ (P.k₁ < s.a - s.a₁ ∧ s.b - s.b₁ + Θ.Θ₂ + s.a₁ < P.k₂) ∧
      ¬ (P.k₂ - s.a₁ < s.b - s.b₁ ∧ s.c - s.c₁ + Θ.Θ₃ + s.b₁ < P.k₃) ∧
      ¬ (P.k₃ - s.b₁ < s.c - s.c₁ ∧ s.d + Θ.Θ₄ + s.c₁ < P.k₄) := by rfl

@[simp, grind =]
theorem memFourLevelSpace_iff (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (s : FourLevelState) :
    MemFourLevelSpace P Θ s ↔
      s.totalCallers ≤ P.ℓ ∧
      s.a₁ ≤ min (P.k₂ - Θ.Θ₂) s.a ∧
      s.b₁ ≤ min (P.k₃ - Θ.Θ₃) s.b ∧
      s.c₁ ≤ min (P.k₄ - Θ.Θ₄) s.c ∧
      ¬ (P.k₁ < s.a - s.a₁ ∧ s.b - s.b₁ + Θ.Θ₂ + s.a₁ < P.k₂) ∧
      ¬ (P.k₂ - s.a₁ < s.b - s.b₁ ∧ s.c - s.c₁ + Θ.Θ₃ + s.b₁ < P.k₃) ∧
      ¬ (P.k₃ - s.b₁ < s.c - s.c₁ ∧ s.d + Θ.Θ₄ + s.c₁ < P.k₄) := by rfl

instance instDecidablePredMemFourLevelSpace (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    DecidablePred (MemFourLevelSpace P Θ) :=
  fun s ↦ decidable_of_iff _ (memFourLevelSpace_iff P Θ s).symm

theorem MemFourLevelSpace.bounds {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    {s : FourLevelState} (hs : MemFourLevelSpace P Θ s) :
    s.a₁ ≤ s.a ∧ s.b₁ ≤ s.b ∧ s.c₁ ≤ s.c ∧ s.a₁ ≤ P.k₂ ∧ s.b₁ ≤ P.k₃ ∧ s.c₁ ≤ P.k₄ := by
  rcases hs with ⟨_, ha₁, hb₁, hc₁, _, _, _⟩; omega

/-- Exact `ℤ` min-indicator characterization of `MemFourLevelSpace`: the non-idling reservation
invariants are equivalent to the offset lower-bound inequalities on `(a₁, b₁, c₁)`. -/
theorem memFourLevelSpace_iff_int_bounds (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (hΘ : IsAdmissibleThresholds P Θ) (s : FourLevelState) :
    MemFourLevelSpace P Θ s ↔
      s.totalCallers ≤ P.ℓ ∧
      s.a₁ ≤ min (P.k₂ - Θ.Θ₂) s.a ∧
      s.b₁ ≤ min (P.k₃ - Θ.Θ₃) s.b ∧
      s.c₁ ≤ min (P.k₄ - Θ.Θ₄) s.c ∧
      (if (P.k₁ : ℤ) < s.a ∧ (s.b : ℤ) - s.b₁ < (P.k₂ : ℤ) - Θ.Θ₂ then
        min ((s.a : ℤ) - P.k₁) ((P.k₂ : ℤ) - (s.b - s.b₁) - Θ.Θ₂) else 0) ≤ s.a₁ ∧
      (if (P.k₂ : ℤ) - s.a₁ < s.b ∧ (s.c : ℤ) - s.c₁ < (P.k₃ : ℤ) - Θ.Θ₃ then
        min ((s.b : ℤ) - (P.k₂ - s.a₁)) ((P.k₃ : ℤ) - (s.c - s.c₁) - Θ.Θ₃) else 0) ≤ s.b₁ ∧
      (if (P.k₃ : ℤ) - s.b₁ < s.c ∧ (s.d : ℤ) < (P.k₄ : ℤ) - Θ.Θ₄ then
        min ((s.c : ℤ) - (P.k₃ - s.b₁)) ((P.k₄ : ℤ) - s.d - Θ.Θ₄) else 0) ≤ s.c₁ := by
  rcases hΘ with ⟨hΘ₂, hΘ₃, hΘ₄⟩
  rw [memFourLevelSpace_iff]
  constructor
  · rintro ⟨hℓ, ha₁, hb₁, hc₁, hn₁, hn₂, hn₃⟩
    refine ⟨hℓ, ha₁, hb₁, hc₁, ?_, ?_, ?_⟩ <;> split_ifs <;> omega
  · rintro ⟨hℓ, ha₁, hb₁, hc₁, hi₁, hi₂, hi₃⟩
    refine ⟨hℓ, ha₁, hb₁, hc₁, ?_, ?_, ?_⟩
    · split_ifs at hi₁ <;> omega
    · split_ifs at hi₂ <;> omega
    · split_ifs at hi₃ <;> omega

theorem memFourLevelSpace_empty (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    MemFourLevelSpace P Θ emptyFourLevelState := by
  simp [MemFourLevelSpace, emptyFourLevelState]

theorem memFourLevelSpace_waitingInitial_table9 (Θ : FourLevelThresholds)
    (hΘ : IsAdmissibleThresholds table9WaitingExample Θ) :
    MemFourLevelSpace table9WaitingExample Θ waitingInitialFourLevelState := by
  rcases hΘ with ⟨h₂, h₃, h₄⟩
  simp only [MemFourLevelSpace, waitingInitialFourLevelState, FourLevelState.totalCallers_apply,
    table9WaitingExample_def] at *
  omega

/-- Subtype of valid four-level call centre states under parameters `P` and thresholds `Θ`. -/
abbrev FourLevelSpace (P : FourLevelCallCentre) (Θ : FourLevelThresholds) : Type :=
  {s : FourLevelState // MemFourLevelSpace P Θ s}

/-- Empty state as a canonical inhabitant of `FourLevelSpace P Θ`. -/
def emptyFourLevelSpaceState (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    FourLevelSpace P Θ := ⟨emptyFourLevelState, memFourLevelSpace_empty P Θ⟩
theorem emptyFourLevelSpaceState_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    emptyFourLevelSpaceState P Θ = ⟨emptyFourLevelState, memFourLevelSpace_empty P Θ⟩ := by rfl
@[simp, grind =] theorem coe_emptyFourLevelSpaceState (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) :
    (emptyFourLevelSpaceState P Θ : FourLevelState) = emptyFourLevelState := by rfl

instance instInhabitedFourLevelSpace (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    Inhabited (FourLevelSpace P Θ) := ⟨emptyFourLevelSpaceState P Θ⟩

/-- Non-empty waiting-time initial state `(1, 0, 2, 0, 1, 0, 0)` in `FourLevelSpace` for
`table9WaitingExample`. -/
def waitingInitialFourLevelSpaceState (Θ : FourLevelThresholds)
    (hΘ : IsAdmissibleThresholds table9WaitingExample Θ) :
    FourLevelSpace table9WaitingExample Θ :=
  ⟨waitingInitialFourLevelState, memFourLevelSpace_waitingInitial_table9 Θ hΘ⟩
@[simp, grind =] theorem coe_waitingInitialFourLevelSpaceState (Θ : FourLevelThresholds)
    (hΘ : IsAdmissibleThresholds table9WaitingExample Θ) :
    (waitingInitialFourLevelSpaceState Θ hΘ : FourLevelState) = waitingInitialFourLevelState := by
  rfl

private def fourLevelBoxFinset (ℓ : ℕ) : Finset FourLevelState :=
  let r := Finset.Iic ℓ
  ((((((r ×ˢ r) ×ˢ r) ×ˢ r) ×ˢ r) ×ˢ r) ×ˢ r).map
    ⟨fun x ↦ ⟨x.1.1.1.1.1.1, x.1.1.1.1.1.2, x.1.1.1.1.2, x.1.1.1.2, x.1.1.2, x.1.2, x.2⟩, by
      rintro ⟨⟨⟨⟨⟨⟨a, a₁⟩, b⟩, b₁⟩, c⟩, c₁⟩, d⟩ ⟨⟨⟨⟨⟨⟨a', a₁'⟩, b'⟩, b₁'⟩, c'⟩, c₁'⟩, d'⟩ h
      cases h; rfl⟩

private lemma mem_fourLevelBoxFinset (ℓ : ℕ) (s : FourLevelState) :
    s ∈ fourLevelBoxFinset ℓ ↔
      s.a ≤ ℓ ∧ s.a₁ ≤ ℓ ∧ s.b ≤ ℓ ∧ s.b₁ ≤ ℓ ∧ s.c ≤ ℓ ∧ s.c₁ ≤ ℓ ∧ s.d ≤ ℓ := by
  simp only [fourLevelBoxFinset, Finset.mem_map, Finset.mem_product, Finset.mem_Iic]
  exact ⟨by rintro ⟨⟨⟨⟨⟨⟨⟨a, a₁⟩, b⟩, b₁⟩, c⟩, c₁⟩, d⟩, h, rfl⟩
            exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩,
    fun ⟨ha, ha₁, hb, hb₁, hc, hc₁, hd⟩ ↦
      ⟨⟨⟨⟨⟨⟨⟨s.a, s.a₁⟩, s.b⟩, s.b₁⟩, s.c⟩, s.c₁⟩, s.d⟩,
        ⟨⟨⟨⟨⟨⟨ha, ha₁⟩, hb⟩, hb₁⟩, hc⟩, hc₁⟩, hd⟩, by cases s; rfl⟩⟩

/-- Finite set of all states in `FourLevelState` satisfying `MemFourLevelSpace P Θ`. -/
def fourLevelStateFinset (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    Finset FourLevelState := (fourLevelBoxFinset P.ℓ).filter (MemFourLevelSpace P Θ)

@[simp, grind =]
theorem mem_fourLevelStateFinset (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (s : FourLevelState) :
    s ∈ fourLevelStateFinset P Θ ↔ MemFourLevelSpace P Θ s := by
  rw [fourLevelStateFinset, Finset.mem_filter, mem_fourLevelBoxFinset]
  refine ⟨fun h ↦ h.2, fun hs ↦ ⟨?_, hs⟩⟩
  rcases hs with ⟨hℓ, ha₁, hb₁, hc₁, _, _, _⟩
  rw [FourLevelState.totalCallers_apply] at hℓ; omega

instance instFintypeFourLevelSpace (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    Fintype (FourLevelSpace P Θ) :=
  ⟨(fourLevelStateFinset P Θ).attach.map
      ⟨fun x ↦ (⟨x.1, (mem_fourLevelStateFinset P Θ x.1).mp x.2⟩ : FourLevelSpace P Θ), by
        intro x y h
        exact Subtype.ext (congrArg (Subtype.val : FourLevelSpace P Θ → FourLevelState) h)⟩, by
    rintro ⟨s, hs⟩
    exact Finset.mem_map.mpr
      ⟨⟨s, (mem_fourLevelStateFinset P Θ s).mpr hs⟩, Finset.mem_attach _ _, rfl⟩⟩

/-! ### 3. Transition operators, state-space closure, and Markov generator -/

section Transitions
variable (P : FourLevelCallCentre) (Θ : FourLevelThresholds) (s : FourLevelState)

/-- Post-arrival state for a level-1 arrival below capacity `ℓ`. -/
def arrNext1 : FourLevelState :=
  ⟨s.a + 1, s.a₁ + (if P.k₁ ≤ s.a - s.a₁ ∧ s.b - s.b₁ + Θ.Θ₂ + s.a₁ < P.k₂ then 1 else 0),
    s.b, s.b₁, s.c, s.c₁, s.d⟩
theorem arrNext1_def :
    arrNext1 P Θ s =
      ⟨s.a + 1, s.a₁ + (if P.k₁ ≤ s.a - s.a₁ ∧ s.b - s.b₁ + Θ.Θ₂ + s.a₁ < P.k₂ then 1 else 0),
        s.b, s.b₁, s.c, s.c₁, s.d⟩ := by rfl
@[simp, grind =] theorem arrNext1_apply :
    arrNext1 P Θ s =
      ⟨s.a + 1, s.a₁ + (if P.k₁ ≤ s.a - s.a₁ ∧ s.b - s.b₁ + Θ.Θ₂ + s.a₁ < P.k₂ then 1 else 0),
        s.b, s.b₁, s.c, s.c₁, s.d⟩ := by rfl

/-- Post-arrival state for a level-2 arrival below capacity `ℓ`. -/
def arrNext2 : FourLevelState :=
  ⟨s.a, s.a₁, s.b + 1,
    s.b₁ + (if P.k₂ - s.a₁ ≤ s.b - s.b₁ ∧ s.c - s.c₁ + Θ.Θ₃ + s.b₁ < P.k₃ then 1 else 0),
    s.c, s.c₁, s.d⟩
theorem arrNext2_def :
    arrNext2 P Θ s =
      ⟨s.a, s.a₁, s.b + 1,
        s.b₁ + (if P.k₂ - s.a₁ ≤ s.b - s.b₁ ∧ s.c - s.c₁ + Θ.Θ₃ + s.b₁ < P.k₃ then 1 else 0),
        s.c, s.c₁, s.d⟩ := by rfl
@[simp, grind =] theorem arrNext2_apply :
    arrNext2 P Θ s =
      ⟨s.a, s.a₁, s.b + 1,
        s.b₁ + (if P.k₂ - s.a₁ ≤ s.b - s.b₁ ∧ s.c - s.c₁ + Θ.Θ₃ + s.b₁ < P.k₃ then 1 else 0),
        s.c, s.c₁, s.d⟩ := by rfl

/-- Post-arrival state for a level-3 arrival below capacity `ℓ`. -/
def arrNext3 : FourLevelState :=
  ⟨s.a, s.a₁, s.b, s.b₁, s.c + 1,
    s.c₁ + (if P.k₃ - s.b₁ ≤ s.c - s.c₁ ∧ s.d + Θ.Θ₄ + s.c₁ < P.k₄ then 1 else 0), s.d⟩
theorem arrNext3_def :
    arrNext3 P Θ s =
      ⟨s.a, s.a₁, s.b, s.b₁, s.c + 1,
        s.c₁ + (if P.k₃ - s.b₁ ≤ s.c - s.c₁ ∧ s.d + Θ.Θ₄ + s.c₁ < P.k₄ then 1 else 0),
        s.d⟩ := by rfl
@[simp, grind =] theorem arrNext3_apply :
    arrNext3 P Θ s =
      ⟨s.a, s.a₁, s.b, s.b₁, s.c + 1,
        s.c₁ + (if P.k₃ - s.b₁ ≤ s.c - s.c₁ ∧ s.d + Θ.Θ₄ + s.c₁ < P.k₄ then 1 else 0),
        s.d⟩ := by rfl

/-- Post-arrival state for a level-4 arrival below capacity `ℓ`. -/
def arrNext4 (s : FourLevelState) : FourLevelState :=
  ⟨s.a, s.a₁, s.b, s.b₁, s.c, s.c₁, s.d + 1⟩
theorem arrNext4_def (s : FourLevelState) :
    arrNext4 s = ⟨s.a, s.a₁, s.b, s.b₁, s.c, s.c₁, s.d + 1⟩ := by rfl
@[simp, grind =] theorem arrNext4_apply (s : FourLevelState) :
    arrNext4 s = ⟨s.a, s.a₁, s.b, s.b₁, s.c, s.c₁, s.d + 1⟩ := by rfl

/-- Post-service state when a level-1 caller completes service with a level-1 agent. -/
def srvSameNext1 (s : FourLevelState) : FourLevelState :=
  ⟨s.a - 1, s.a₁, s.b, s.b₁, s.c, s.c₁, s.d⟩
theorem srvSameNext1_def (s : FourLevelState) :
    srvSameNext1 s = ⟨s.a - 1, s.a₁, s.b, s.b₁, s.c, s.c₁, s.d⟩ := by rfl
@[simp, grind =] theorem srvSameNext1_apply (s : FourLevelState) :
    srvSameNext1 s = ⟨s.a - 1, s.a₁, s.b, s.b₁, s.c, s.c₁, s.d⟩ := by rfl

/-- Post-service state when a level-1 caller completes overflow service with a level-2 agent. -/
def srvOverNext1 : FourLevelState :=
  ⟨s.a - 1, s.a₁ - (if P.k₁ < s.a - s.a₁ ∧ s.b - s.b₁ + Θ.Θ₂ + s.a₁ = P.k₂ then 0 else 1),
    s.b, s.b₁, s.c, s.c₁, s.d⟩
theorem srvOverNext1_def :
    srvOverNext1 P Θ s =
      ⟨s.a - 1, s.a₁ - (if P.k₁ < s.a - s.a₁ ∧ s.b - s.b₁ + Θ.Θ₂ + s.a₁ = P.k₂ then 0 else 1),
        s.b, s.b₁, s.c, s.c₁, s.d⟩ := by rfl
@[simp, grind =] theorem srvOverNext1_apply :
    srvOverNext1 P Θ s =
      ⟨s.a - 1, s.a₁ - (if P.k₁ < s.a - s.a₁ ∧ s.b - s.b₁ + Θ.Θ₂ + s.a₁ = P.k₂ then 0 else 1),
        s.b, s.b₁, s.c, s.c₁, s.d⟩ := by rfl

/-- Post-service state when a level-2 caller completes service with a level-2 agent. -/
def srvSameNext2 : FourLevelState :=
  ⟨s.a, s.a₁ + (if P.k₁ < s.a - s.a₁ ∧ s.b - s.b₁ + Θ.Θ₂ + s.a₁ = P.k₂ then 1 else 0),
    s.b - 1, s.b₁, s.c, s.c₁, s.d⟩
theorem srvSameNext2_def :
    srvSameNext2 P Θ s =
      ⟨s.a, s.a₁ + (if P.k₁ < s.a - s.a₁ ∧ s.b - s.b₁ + Θ.Θ₂ + s.a₁ = P.k₂ then 1 else 0),
        s.b - 1, s.b₁, s.c, s.c₁, s.d⟩ := by rfl
@[simp, grind =] theorem srvSameNext2_apply :
    srvSameNext2 P Θ s =
      ⟨s.a, s.a₁ + (if P.k₁ < s.a - s.a₁ ∧ s.b - s.b₁ + Θ.Θ₂ + s.a₁ = P.k₂ then 1 else 0),
        s.b - 1, s.b₁, s.c, s.c₁, s.d⟩ := by rfl

/-- Post-service state when a level-2 caller completes overflow service with a level-3 agent. -/
def srvOverNext2 : FourLevelState :=
  ⟨s.a, s.a₁, s.b - 1,
    s.b₁ - (if P.k₂ - s.a₁ < s.b - s.b₁ ∧ s.c - s.c₁ + Θ.Θ₃ + s.b₁ = P.k₃ then 0 else 1),
    s.c, s.c₁, s.d⟩
theorem srvOverNext2_def :
    srvOverNext2 P Θ s =
      ⟨s.a, s.a₁, s.b - 1,
        s.b₁ - (if P.k₂ - s.a₁ < s.b - s.b₁ ∧ s.c - s.c₁ + Θ.Θ₃ + s.b₁ = P.k₃ then 0 else 1),
        s.c, s.c₁, s.d⟩ := by rfl
@[simp, grind =] theorem srvOverNext2_apply :
    srvOverNext2 P Θ s =
      ⟨s.a, s.a₁, s.b - 1,
        s.b₁ - (if P.k₂ - s.a₁ < s.b - s.b₁ ∧ s.c - s.c₁ + Θ.Θ₃ + s.b₁ = P.k₃ then 0 else 1),
        s.c, s.c₁, s.d⟩ := by rfl

/-- Post-service state when a level-3 caller completes service with a level-3 agent. -/
def srvSameNext3 : FourLevelState :=
  ⟨s.a, s.a₁, s.b,
    s.b₁ + (if P.k₂ - s.a₁ < s.b - s.b₁ ∧ s.c - s.c₁ + Θ.Θ₃ + s.b₁ = P.k₃ then 1 else 0),
    s.c - 1, s.c₁, s.d⟩
theorem srvSameNext3_def :
    srvSameNext3 P Θ s =
      ⟨s.a, s.a₁, s.b,
        s.b₁ + (if P.k₂ - s.a₁ < s.b - s.b₁ ∧ s.c - s.c₁ + Θ.Θ₃ + s.b₁ = P.k₃ then 1 else 0),
        s.c - 1, s.c₁, s.d⟩ := by rfl
@[simp, grind =] theorem srvSameNext3_apply :
    srvSameNext3 P Θ s =
      ⟨s.a, s.a₁, s.b,
        s.b₁ + (if P.k₂ - s.a₁ < s.b - s.b₁ ∧ s.c - s.c₁ + Θ.Θ₃ + s.b₁ = P.k₃ then 1 else 0),
        s.c - 1, s.c₁, s.d⟩ := by rfl

/-- Post-service state when a level-3 caller completes overflow service with a level-4 agent. -/
def srvOverNext3 : FourLevelState :=
  ⟨s.a, s.a₁, s.b, s.b₁, s.c - 1,
    s.c₁ - (if P.k₃ - s.b₁ < s.c - s.c₁ ∧ s.d + Θ.Θ₄ + s.c₁ = P.k₄ then 0 else 1), s.d⟩
theorem srvOverNext3_def :
    srvOverNext3 P Θ s =
      ⟨s.a, s.a₁, s.b, s.b₁, s.c - 1,
        s.c₁ - (if P.k₃ - s.b₁ < s.c - s.c₁ ∧ s.d + Θ.Θ₄ + s.c₁ = P.k₄ then 0 else 1),
        s.d⟩ := by rfl
@[simp, grind =] theorem srvOverNext3_apply :
    srvOverNext3 P Θ s =
      ⟨s.a, s.a₁, s.b, s.b₁, s.c - 1,
        s.c₁ - (if P.k₃ - s.b₁ < s.c - s.c₁ ∧ s.d + Θ.Θ₄ + s.c₁ = P.k₄ then 0 else 1),
        s.d⟩ := by rfl

/-- Post-service state when a level-4 caller completes service with a level-4 agent. -/
def srvSameNext4 : FourLevelState :=
  ⟨s.a, s.a₁, s.b, s.b₁, s.c,
    s.c₁ + (if P.k₃ - s.b₁ < s.c - s.c₁ ∧ s.d + Θ.Θ₄ + s.c₁ = P.k₄ then 1 else 0), s.d - 1⟩
theorem srvSameNext4_def :
    srvSameNext4 P Θ s =
      ⟨s.a, s.a₁, s.b, s.b₁, s.c,
        s.c₁ + (if P.k₃ - s.b₁ < s.c - s.c₁ ∧ s.d + Θ.Θ₄ + s.c₁ = P.k₄ then 1 else 0),
        s.d - 1⟩ := by rfl
@[simp, grind =] theorem srvSameNext4_apply :
    srvSameNext4 P Θ s =
      ⟨s.a, s.a₁, s.b, s.b₁, s.c,
        s.c₁ + (if P.k₃ - s.b₁ < s.c - s.c₁ ∧ s.d + Θ.Θ₄ + s.c₁ = P.k₄ then 1 else 0),
        s.d - 1⟩ := by rfl

/-- Post-abandonment states at caller queues 1–4. -/
def abNext1 (s : FourLevelState) : FourLevelState := ⟨s.a - 1, s.a₁, s.b, s.b₁, s.c, s.c₁, s.d⟩
theorem abNext1_def (s : FourLevelState) :
    abNext1 s = ⟨s.a - 1, s.a₁, s.b, s.b₁, s.c, s.c₁, s.d⟩ := by rfl
@[simp, grind =] theorem abNext1_apply (s : FourLevelState) :
    abNext1 s = ⟨s.a - 1, s.a₁, s.b, s.b₁, s.c, s.c₁, s.d⟩ := by rfl

/-- Post-abandonment state after a queued level-2 caller abandons. -/
def abNext2 (s : FourLevelState) : FourLevelState := ⟨s.a, s.a₁, s.b - 1, s.b₁, s.c, s.c₁, s.d⟩
theorem abNext2_def (s : FourLevelState) :
    abNext2 s = ⟨s.a, s.a₁, s.b - 1, s.b₁, s.c, s.c₁, s.d⟩ := by rfl
@[simp, grind =] theorem abNext2_apply (s : FourLevelState) :
    abNext2 s = ⟨s.a, s.a₁, s.b - 1, s.b₁, s.c, s.c₁, s.d⟩ := by rfl

/-- Post-abandonment state after a queued level-3 caller abandons. -/
def abNext3 (s : FourLevelState) : FourLevelState := ⟨s.a, s.a₁, s.b, s.b₁, s.c - 1, s.c₁, s.d⟩
theorem abNext3_def (s : FourLevelState) :
    abNext3 s = ⟨s.a, s.a₁, s.b, s.b₁, s.c - 1, s.c₁, s.d⟩ := by rfl
@[simp, grind =] theorem abNext3_apply (s : FourLevelState) :
    abNext3 s = ⟨s.a, s.a₁, s.b, s.b₁, s.c - 1, s.c₁, s.d⟩ := by rfl

/-- Post-abandonment state after a queued level-4 caller abandons. -/
def abNext4 (s : FourLevelState) : FourLevelState := ⟨s.a, s.a₁, s.b, s.b₁, s.c, s.c₁, s.d - 1⟩
theorem abNext4_def (s : FourLevelState) :
    abNext4 s = ⟨s.a, s.a₁, s.b, s.b₁, s.c, s.c₁, s.d - 1⟩ := by rfl
@[simp, grind =] theorem abNext4_apply (s : FourLevelState) :
    abNext4 s = ⟨s.a, s.a₁, s.b, s.b₁, s.c, s.c₁, s.d - 1⟩ := by rfl

end Transitions

section Invariance
variable {P : FourLevelCallCentre} {Θ : FourLevelThresholds} {s : FourLevelState}

theorem memFourLevelSpace_arrNext1 (hs : MemFourLevelSpace P Θ s) (hcap : s.totalCallers < P.ℓ) :
    MemFourLevelSpace P Θ (arrNext1 P Θ s) := by
  simp only [memFourLevelSpace_iff, arrNext1_apply, FourLevelState.totalCallers_apply] at *
  split_ifs <;> omega
theorem memFourLevelSpace_arrNext2 (hs : MemFourLevelSpace P Θ s) (hcap : s.totalCallers < P.ℓ) :
    MemFourLevelSpace P Θ (arrNext2 P Θ s) := by
  simp only [memFourLevelSpace_iff, arrNext2_apply, FourLevelState.totalCallers_apply] at *
  split_ifs <;> omega
theorem memFourLevelSpace_arrNext3 (hs : MemFourLevelSpace P Θ s) (hcap : s.totalCallers < P.ℓ) :
    MemFourLevelSpace P Θ (arrNext3 P Θ s) := by
  simp only [memFourLevelSpace_iff, arrNext3_apply, FourLevelState.totalCallers_apply] at *
  split_ifs <;> omega
theorem memFourLevelSpace_arrNext4 (hs : MemFourLevelSpace P Θ s) (hcap : s.totalCallers < P.ℓ) :
    MemFourLevelSpace P Θ (arrNext4 s) := by
  simp only [memFourLevelSpace_iff, arrNext4_apply, FourLevelState.totalCallers_apply] at *; omega

theorem memFourLevelSpace_srvSameNext1 (hs : MemFourLevelSpace P Θ s)
    (hact : 0 < inServiceSame1 P s) : MemFourLevelSpace P Θ (srvSameNext1 s) := by
  simp only [memFourLevelSpace_iff, srvSameNext1_apply, inServiceSame1_apply,
    FourLevelState.totalCallers_apply] at *; omega
theorem memFourLevelSpace_srvOverNext1 (hs : MemFourLevelSpace P Θ s) (hact : 0 < s.a₁) :
    MemFourLevelSpace P Θ (srvOverNext1 P Θ s) := by
  simp only [memFourLevelSpace_iff, srvOverNext1_apply, FourLevelState.totalCallers_apply] at *
  split_ifs <;> omega
theorem memFourLevelSpace_srvSameNext2 (hs : MemFourLevelSpace P Θ s)
    (hact : 0 < inServiceSame2 P s) : MemFourLevelSpace P Θ (srvSameNext2 P Θ s) := by
  simp only [memFourLevelSpace_iff, srvSameNext2_apply, inServiceSame2_apply,
    FourLevelState.totalCallers_apply] at *; split_ifs <;> omega
theorem memFourLevelSpace_srvOverNext2 (hs : MemFourLevelSpace P Θ s) (hact : 0 < s.b₁) :
    MemFourLevelSpace P Θ (srvOverNext2 P Θ s) := by
  simp only [memFourLevelSpace_iff, srvOverNext2_apply, FourLevelState.totalCallers_apply] at *
  split_ifs <;> omega
theorem memFourLevelSpace_srvSameNext3 (hs : MemFourLevelSpace P Θ s)
    (hact : 0 < inServiceSame3 P s) : MemFourLevelSpace P Θ (srvSameNext3 P Θ s) := by
  simp only [memFourLevelSpace_iff, srvSameNext3_apply, inServiceSame3_apply,
    FourLevelState.totalCallers_apply] at *; split_ifs <;> omega
theorem memFourLevelSpace_srvOverNext3 (hs : MemFourLevelSpace P Θ s) (hact : 0 < s.c₁) :
    MemFourLevelSpace P Θ (srvOverNext3 P Θ s) := by
  simp only [memFourLevelSpace_iff, srvOverNext3_apply, FourLevelState.totalCallers_apply] at *
  split_ifs <;> omega
theorem memFourLevelSpace_srvSameNext4 (hs : MemFourLevelSpace P Θ s)
    (hact : 0 < inServiceSame4 P s) : MemFourLevelSpace P Θ (srvSameNext4 P Θ s) := by
  simp only [memFourLevelSpace_iff, srvSameNext4_apply, inServiceSame4_apply,
    FourLevelState.totalCallers_apply] at *; split_ifs <;> omega

theorem memFourLevelSpace_abNext1 (hs : MemFourLevelSpace P Θ s) (hact : 0 < queueCount1 P s) :
    MemFourLevelSpace P Θ (abNext1 s) := by
  simp only [memFourLevelSpace_iff, abNext1_apply, queueCount1_apply,
    FourLevelState.totalCallers_apply] at *; omega
theorem memFourLevelSpace_abNext2 (hs : MemFourLevelSpace P Θ s) (hact : 0 < queueCount2 P s) :
    MemFourLevelSpace P Θ (abNext2 s) := by
  simp only [memFourLevelSpace_iff, abNext2_apply, queueCount2_apply,
    FourLevelState.totalCallers_apply] at *; omega
theorem memFourLevelSpace_abNext3 (hs : MemFourLevelSpace P Θ s) (hact : 0 < queueCount3 P s) :
    MemFourLevelSpace P Θ (abNext3 s) := by
  simp only [memFourLevelSpace_iff, abNext3_apply, queueCount3_apply,
    FourLevelState.totalCallers_apply] at *; omega
theorem memFourLevelSpace_abNext4 (hs : MemFourLevelSpace P Θ s) (hact : 0 < queueCount4 P s) :
    MemFourLevelSpace P Θ (abNext4 s) := by
  simp only [memFourLevelSpace_iff, abNext4_apply, queueCount4_apply,
    FourLevelState.totalCallers_apply] at *; omega

theorem arrNext1_ne_self (P : FourLevelCallCentre) (Θ : FourLevelThresholds) (s : FourLevelState) :
    arrNext1 P Θ s ≠ s := fun h ↦ by have ha := congrArg FourLevelState.a h; simp at ha
theorem arrNext2_ne_self (P : FourLevelCallCentre) (Θ : FourLevelThresholds) (s : FourLevelState) :
    arrNext2 P Θ s ≠ s := fun h ↦ by have hb := congrArg FourLevelState.b h; simp at hb
theorem arrNext3_ne_self (P : FourLevelCallCentre) (Θ : FourLevelThresholds) (s : FourLevelState) :
    arrNext3 P Θ s ≠ s := fun h ↦ by have hc := congrArg FourLevelState.c h; simp at hc
theorem arrNext4_ne_self (s : FourLevelState) :
    arrNext4 s ≠ s := fun h ↦ by have hd := congrArg FourLevelState.d h; simp at hd

theorem srvSameNext1_ne_self (hact : 0 < inServiceSame1 P s) : srvSameNext1 s ≠ s := fun h ↦ by
  have ha := congrArg FourLevelState.a h
  simp only [srvSameNext1_apply, inServiceSame1_apply] at ha hact; omega
theorem srvOverNext1_ne_self (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (ha : s.a₁ ≤ s.a) (hact : 0 < s.a₁) : srvOverNext1 P Θ s ≠ s := fun h ↦ by
  have h1 := congrArg FourLevelState.a h; simp only [srvOverNext1_apply] at h1; omega
theorem srvSameNext2_ne_self (Θ : FourLevelThresholds) (hact : 0 < inServiceSame2 P s) :
    srvSameNext2 P Θ s ≠ s := fun h ↦ by
  have hb := congrArg FourLevelState.b h
  simp only [srvSameNext2_apply, inServiceSame2_apply] at hb hact; omega
theorem srvOverNext2_ne_self (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (hb : s.b₁ ≤ s.b) (hact : 0 < s.b₁) : srvOverNext2 P Θ s ≠ s := fun h ↦ by
  have h1 := congrArg FourLevelState.b h; simp only [srvOverNext2_apply] at h1; omega
theorem srvSameNext3_ne_self (Θ : FourLevelThresholds) (hact : 0 < inServiceSame3 P s) :
    srvSameNext3 P Θ s ≠ s := fun h ↦ by
  have hc := congrArg FourLevelState.c h
  simp only [srvSameNext3_apply, inServiceSame3_apply] at hc hact; omega
theorem srvOverNext3_ne_self (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (hc : s.c₁ ≤ s.c) (hact : 0 < s.c₁) : srvOverNext3 P Θ s ≠ s := fun h ↦ by
  have h1 := congrArg FourLevelState.c h; simp only [srvOverNext3_apply] at h1; omega
theorem srvSameNext4_ne_self (Θ : FourLevelThresholds) (hact : 0 < inServiceSame4 P s) :
    srvSameNext4 P Θ s ≠ s := fun h ↦ by
  have hd := congrArg FourLevelState.d h
  simp only [srvSameNext4_apply, inServiceSame4_apply] at hd hact; omega

theorem abNext1_ne_self (hact : 0 < queueCount1 P s) : abNext1 s ≠ s := fun h ↦ by
  have ha := congrArg FourLevelState.a h
  simp only [abNext1_apply, queueCount1_apply] at ha hact; omega
theorem abNext2_ne_self (hact : 0 < queueCount2 P s) : abNext2 s ≠ s := fun h ↦ by
  have hb := congrArg FourLevelState.b h
  simp only [abNext2_apply, queueCount2_apply] at hb hact; omega
theorem abNext3_ne_self (hact : 0 < queueCount3 P s) : abNext3 s ≠ s := fun h ↦ by
  have hc := congrArg FourLevelState.c h
  simp only [abNext3_apply, queueCount3_apply] at hc hact; omega
theorem abNext4_ne_self (hact : 0 < queueCount4 P s) : abNext4 s ≠ s := fun h ↦ by
  have hd := congrArg FourLevelState.d h
  simp only [abNext4_apply, queueCount4_apply] at hd hact; omega

end Invariance

/-- Zero-extension of an observable `g : FourLevelSpace P Θ → ℝ` to `FourLevelState`. -/
def extendFourLevel (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (g : FourLevelSpace P Θ → ℝ) (u : FourLevelState) : ℝ :=
  if hu : MemFourLevelSpace P Θ u then g ⟨u, hu⟩ else 0

theorem extendFourLevel_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (g : FourLevelSpace P Θ → ℝ) (u : FourLevelState) :
    extendFourLevel P Θ g u = if hu : MemFourLevelSpace P Θ u then g ⟨u, hu⟩ else 0 := by rfl

@[simp, grind =]
theorem extendFourLevel_coe (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (g : FourLevelSpace P Θ → ℝ) (s : FourLevelSpace P Θ) :
    extendFourLevel P Θ g s.1 = g s := by
  rw [extendFourLevel_def]; split_ifs with h
  · rfl
  · exact absurd s.2 h

theorem extendFourLevel_of_mem {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (g : FourLevelSpace P Θ → ℝ) {u : FourLevelState} (hu : MemFourLevelSpace P Θ u) :
    extendFourLevel P Θ g u = g ⟨u, hu⟩ := extendFourLevel_coe P Θ g ⟨u, hu⟩

theorem extendFourLevel_of_not_mem {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (g : FourLevelSpace P Θ → ℝ) {u : FourLevelState} (hu : ¬ MemFourLevelSpace P Θ u) :
    extendFourLevel P Θ g u = 0 := by
  simp only [extendFourLevel_def, hu, ↓reduceDIte]

/-- Total outgoing transition rate from state `s` across all arrival, service, and abandonment
channels. -/
def fourLevelTotalRate (P : FourLevelCallCentre) (s : FourLevelState) : ℝ :=
  (if s.totalCallers < P.ℓ then P.«λ₁» + P.«λ₂» + P.«λ₃» + P.«λ₄» else 0) +
  (inServiceSame1 P s : ℝ) * P.μ₁ + (s.a₁ : ℝ) * P.μ₁' +
  (inServiceSame2 P s : ℝ) * P.μ₂ + (s.b₁ : ℝ) * P.μ₂' +
  (inServiceSame3 P s : ℝ) * P.μ₃ + (s.c₁ : ℝ) * P.μ₃' +
  (inServiceSame4 P s : ℝ) * P.μ₄ +
  (queueCount1 P s : ℝ) * P.θ₁ + (queueCount2 P s : ℝ) * P.θ₂ +
  (queueCount3 P s : ℝ) * P.θ₃ + (queueCount4 P s : ℝ) * P.θ₄

theorem fourLevelTotalRate_def (P : FourLevelCallCentre) (s : FourLevelState) :
    fourLevelTotalRate P s =
      (if s.totalCallers < P.ℓ then P.«λ₁» + P.«λ₂» + P.«λ₃» + P.«λ₄» else 0) +
      (inServiceSame1 P s : ℝ) * P.μ₁ + (s.a₁ : ℝ) * P.μ₁' +
      (inServiceSame2 P s : ℝ) * P.μ₂ + (s.b₁ : ℝ) * P.μ₂' +
      (inServiceSame3 P s : ℝ) * P.μ₃ + (s.c₁ : ℝ) * P.μ₃' +
      (inServiceSame4 P s : ℝ) * P.μ₄ +
      (queueCount1 P s : ℝ) * P.θ₁ + (queueCount2 P s : ℝ) * P.θ₂ +
      (queueCount3 P s : ℝ) * P.θ₃ + (queueCount4 P s : ℝ) * P.θ₄ := by rfl

@[simp, grind =]
theorem fourLevelTotalRate_apply (P : FourLevelCallCentre) (s : FourLevelState) :
    fourLevelTotalRate P s =
      (if s.totalCallers < P.ℓ then P.«λ₁» + P.«λ₂» + P.«λ₃» + P.«λ₄» else 0) +
      (inServiceSame1 P s : ℝ) * P.μ₁ + (s.a₁ : ℝ) * P.μ₁' +
      (inServiceSame2 P s : ℝ) * P.μ₂ + (s.b₁ : ℝ) * P.μ₂' +
      (inServiceSame3 P s : ℝ) * P.μ₃ + (s.c₁ : ℝ) * P.μ₃' +
      (inServiceSame4 P s : ℝ) * P.μ₄ +
      (queueCount1 P s : ℝ) * P.θ₁ + (queueCount2 P s : ℝ) * P.θ₂ +
      (queueCount3 P s : ℝ) * P.θ₃ + (queueCount4 P s : ℝ) * P.θ₄ := by rfl

theorem fourLevelTotalRate_nonneg {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (s : FourLevelState) : 0 ≤ fourLevelTotalRate P s := by
  rcases hP with ⟨hl1, hl2, hl3, hl4, hm1, hm2, hm3, hm4, hm1', hm2', hm3',
    ht1, ht2, ht3, ht4, _⟩
  rw [fourLevelTotalRate_def]
  have harr : 0 ≤ if s.totalCallers < P.ℓ then P.«λ₁» + P.«λ₂» + P.«λ₃» + P.«λ₄» else 0 := by
    split_ifs <;> linarith
  positivity

/-- Aggregate off-diagonal transition rate from raw state `s` to raw state `u` across all channels.
-/
def fourLevelJumpRate (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (s u : FourLevelState) : ℝ :=
  (if s.totalCallers < P.ℓ then
    (if u = arrNext1 P Θ s then P.«λ₁» else 0) +
    (if u = arrNext2 P Θ s then P.«λ₂» else 0) +
    (if u = arrNext3 P Θ s then P.«λ₃» else 0) +
    (if u = arrNext4 s then P.«λ₄» else 0)
  else 0) +
  (if u = srvSameNext1 s then (inServiceSame1 P s : ℝ) * P.μ₁ else 0) +
  (if u = srvOverNext1 P Θ s then (s.a₁ : ℝ) * P.μ₁' else 0) +
  (if u = srvSameNext2 P Θ s then (inServiceSame2 P s : ℝ) * P.μ₂ else 0) +
  (if u = srvOverNext2 P Θ s then (s.b₁ : ℝ) * P.μ₂' else 0) +
  (if u = srvSameNext3 P Θ s then (inServiceSame3 P s : ℝ) * P.μ₃ else 0) +
  (if u = srvOverNext3 P Θ s then (s.c₁ : ℝ) * P.μ₃' else 0) +
  (if u = srvSameNext4 P Θ s then (inServiceSame4 P s : ℝ) * P.μ₄ else 0) +
  (if u = abNext1 s then (queueCount1 P s : ℝ) * P.θ₁ else 0) +
  (if u = abNext2 s then (queueCount2 P s : ℝ) * P.θ₂ else 0) +
  (if u = abNext3 s then (queueCount3 P s : ℝ) * P.θ₃ else 0) +
  (if u = abNext4 s then (queueCount4 P s : ℝ) * P.θ₄ else 0)

theorem fourLevelJumpRate_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (s u : FourLevelState) :
    fourLevelJumpRate P Θ s u =
      (if s.totalCallers < P.ℓ then
        (if u = arrNext1 P Θ s then P.«λ₁» else 0) +
        (if u = arrNext2 P Θ s then P.«λ₂» else 0) +
        (if u = arrNext3 P Θ s then P.«λ₃» else 0) +
        (if u = arrNext4 s then P.«λ₄» else 0)
      else 0) +
      (if u = srvSameNext1 s then (inServiceSame1 P s : ℝ) * P.μ₁ else 0) +
      (if u = srvOverNext1 P Θ s then (s.a₁ : ℝ) * P.μ₁' else 0) +
      (if u = srvSameNext2 P Θ s then (inServiceSame2 P s : ℝ) * P.μ₂ else 0) +
      (if u = srvOverNext2 P Θ s then (s.b₁ : ℝ) * P.μ₂' else 0) +
      (if u = srvSameNext3 P Θ s then (inServiceSame3 P s : ℝ) * P.μ₃ else 0) +
      (if u = srvOverNext3 P Θ s then (s.c₁ : ℝ) * P.μ₃' else 0) +
      (if u = srvSameNext4 P Θ s then (inServiceSame4 P s : ℝ) * P.μ₄ else 0) +
      (if u = abNext1 s then (queueCount1 P s : ℝ) * P.θ₁ else 0) +
      (if u = abNext2 s then (queueCount2 P s : ℝ) * P.θ₂ else 0) +
      (if u = abNext3 s then (queueCount3 P s : ℝ) * P.θ₃ else 0) +
      (if u = abNext4 s then (queueCount4 P s : ℝ) * P.θ₄ else 0) := by rfl

private lemma ite_zero_nonneg {p : Prop} [Decidable p] {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ if p then r else 0 := by split_ifs <;> linarith

theorem fourLevelJumpRate_nonneg {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) (s u : FourLevelState) :
    0 ≤ fourLevelJumpRate P Θ s u := by
  rcases hP with ⟨hl1, hl2, hl3, hl4, hm1, hm2, hm3, hm4, hm1', hm2', hm3',
    ht1, ht2, ht3, ht4, _⟩
  rw [fourLevelJumpRate_def]
  have harr : 0 ≤ if s.totalCallers < P.ℓ then
      (if u = arrNext1 P Θ s then P.«λ₁» else 0) + (if u = arrNext2 P Θ s then P.«λ₂» else 0) +
      (if u = arrNext3 P Θ s then P.«λ₃» else 0) + (if u = arrNext4 s then P.«λ₄» else 0)
    else 0 := ite_zero_nonneg (add_nonneg (add_nonneg (add_nonneg
      (ite_zero_nonneg hl1) (ite_zero_nonneg hl2)) (ite_zero_nonneg hl3)) (ite_zero_nonneg hl4))
  have hs1 := ite_zero_nonneg (p := u = srvSameNext1 s)
    (by positivity : 0 ≤ (inServiceSame1 P s : ℝ) * P.μ₁)
  have ho1 := ite_zero_nonneg (p := u = srvOverNext1 P Θ s)
    (by positivity : 0 ≤ (s.a₁ : ℝ) * P.μ₁')
  have hs2 := ite_zero_nonneg (p := u = srvSameNext2 P Θ s)
    (by positivity : 0 ≤ (inServiceSame2 P s : ℝ) * P.μ₂)
  have ho2 := ite_zero_nonneg (p := u = srvOverNext2 P Θ s)
    (by positivity : 0 ≤ (s.b₁ : ℝ) * P.μ₂')
  have hs3 := ite_zero_nonneg (p := u = srvSameNext3 P Θ s)
    (by positivity : 0 ≤ (inServiceSame3 P s : ℝ) * P.μ₃)
  have ho3 := ite_zero_nonneg (p := u = srvOverNext3 P Θ s)
    (by positivity : 0 ≤ (s.c₁ : ℝ) * P.μ₃')
  have hs4 := ite_zero_nonneg (p := u = srvSameNext4 P Θ s)
    (by positivity : 0 ≤ (inServiceSame4 P s : ℝ) * P.μ₄)
  have ha1 := ite_zero_nonneg (p := u = abNext1 s)
    (by positivity : 0 ≤ (queueCount1 P s : ℝ) * P.θ₁)
  have ha2 := ite_zero_nonneg (p := u = abNext2 s)
    (by positivity : 0 ≤ (queueCount2 P s : ℝ) * P.θ₂)
  have ha3 := ite_zero_nonneg (p := u = abNext3 s)
    (by positivity : 0 ≤ (queueCount3 P s : ℝ) * P.θ₃)
  have ha4 := ite_zero_nonneg (p := u = abNext4 s)
    (by positivity : 0 ≤ (queueCount4 P s : ℝ) * P.θ₄)
  linarith

/-- Continuous-time Markov chain generator matrix `Q` on `FourLevelSpace P Θ`. -/
def fourLevelGenerator (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    Matrix (FourLevelSpace P Θ) (FourLevelSpace P Θ) ℝ :=
  fun s s' ↦ if s = s' then -fourLevelTotalRate P s.1 else fourLevelJumpRate P Θ s.1 s'.1

theorem fourLevelGenerator_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (s s' : FourLevelSpace P Θ) :
    fourLevelGenerator P Θ s s' =
      if s = s' then -fourLevelTotalRate P s.1 else fourLevelJumpRate P Θ s.1 s'.1 := by rfl

@[simp, grind =] theorem fourLevelGenerator_diag (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (s : FourLevelSpace P Θ) :
    fourLevelGenerator P Θ s s = -fourLevelTotalRate P s.1 := by simp [fourLevelGenerator_def]

@[simp, grind =] theorem fourLevelGenerator_of_ne (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) {s s' : FourLevelSpace P Θ} (hne : s ≠ s') :
    fourLevelGenerator P Θ s s' = fourLevelJumpRate P Θ s.1 s'.1 := by
  simp [fourLevelGenerator_def, hne]

private lemma sum_erase_channel_mul (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (s : FourLevelSpace P Θ) (u : FourLevelState) (r : ℝ) (g : FourLevelSpace P Θ → ℝ)
    (hact : r ≠ 0 → MemFourLevelSpace P Θ u ∧ u ≠ s.1) :
    ∑ s' ∈ Finset.univ.erase s, (if s'.1 = u then r else 0) * g s' =
      r * extendFourLevel P Θ g u := by
  by_cases hr : r = 0
  · subst hr; simp
  · obtain ⟨hu, hne⟩ := hact hr
    have hts : (⟨u, hu⟩ : FourLevelSpace P Θ) ≠ s := fun h ↦ hne (congrArg Subtype.val h)
    have hmem : (⟨u, hu⟩ : FourLevelSpace P Θ) ∈ Finset.univ.erase s :=
      Finset.mem_erase.mpr ⟨hts, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single ⟨u, hu⟩
      (fun s' _ hs' ↦ by
        have hval : s'.1 ≠ u := fun hv ↦ hs' (Subtype.ext hv)
        simp [hval])
      (fun h ↦ absurd hmem h)]
    rw [extendFourLevel_of_mem g hu]
    simp

private lemma nat_mul_ne_zero_pos {n : ℕ} {x : ℝ} (h : (n : ℝ) * x ≠ 0) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at h
  · exact hn

/-- Exact off-diagonal generator expansion for any observable `g : FourLevelSpace P Θ → ℝ` via
`extendFourLevel P Θ g` evaluated on raw post-transition states. -/
theorem sum_erase_fourLevelGenerator_mul_extend (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (s : FourLevelSpace P Θ) (g : FourLevelSpace P Θ → ℝ) :
    ∑ s' ∈ Finset.univ.erase s, fourLevelGenerator P Θ s s' * g s' =
      (if s.1.totalCallers < P.ℓ then
        P.«λ₁» * extendFourLevel P Θ g (arrNext1 P Θ s.1) +
        P.«λ₂» * extendFourLevel P Θ g (arrNext2 P Θ s.1) +
        P.«λ₃» * extendFourLevel P Θ g (arrNext3 P Θ s.1) +
        P.«λ₄» * extendFourLevel P Θ g (arrNext4 s.1)
      else 0) +
      (inServiceSame1 P s.1 : ℝ) * P.μ₁ * extendFourLevel P Θ g (srvSameNext1 s.1) +
      (s.1.a₁ : ℝ) * P.μ₁' * extendFourLevel P Θ g (srvOverNext1 P Θ s.1) +
      (inServiceSame2 P s.1 : ℝ) * P.μ₂ * extendFourLevel P Θ g (srvSameNext2 P Θ s.1) +
      (s.1.b₁ : ℝ) * P.μ₂' * extendFourLevel P Θ g (srvOverNext2 P Θ s.1) +
      (inServiceSame3 P s.1 : ℝ) * P.μ₃ * extendFourLevel P Θ g (srvSameNext3 P Θ s.1) +
      (s.1.c₁ : ℝ) * P.μ₃' * extendFourLevel P Θ g (srvOverNext3 P Θ s.1) +
      (inServiceSame4 P s.1 : ℝ) * P.μ₄ * extendFourLevel P Θ g (srvSameNext4 P Θ s.1) +
      (queueCount1 P s.1 : ℝ) * P.θ₁ * extendFourLevel P Θ g (abNext1 s.1) +
      (queueCount2 P s.1 : ℝ) * P.θ₂ * extendFourLevel P Θ g (abNext2 s.1) +
      (queueCount3 P s.1 : ℝ) * P.θ₃ * extendFourLevel P Θ g (abNext3 s.1) +
      (queueCount4 P s.1 : ℝ) * P.θ₄ * extendFourLevel P Θ g (abNext4 s.1) := by
  have hcongr : ∑ s' ∈ Finset.univ.erase s, fourLevelGenerator P Θ s s' * g s' =
      ∑ s' ∈ Finset.univ.erase s, fourLevelJumpRate P Θ s.1 s'.1 * g s' :=
    Finset.sum_congr rfl fun s' hs' ↦ by
      rw [fourLevelGenerator_of_ne P Θ (Finset.ne_of_mem_erase hs').symm]
  obtain ⟨ha, hb, hc, _, _, _⟩ := s.2.bounds
  have harr : ∑ s' ∈ Finset.univ.erase s,
      (if s.1.totalCallers < P.ℓ then
        (if s'.1 = arrNext1 P Θ s.1 then P.«λ₁» else 0) +
        (if s'.1 = arrNext2 P Θ s.1 then P.«λ₂» else 0) +
        (if s'.1 = arrNext3 P Θ s.1 then P.«λ₃» else 0) +
        (if s'.1 = arrNext4 s.1 then P.«λ₄» else 0)
      else 0) * g s' =
      if s.1.totalCallers < P.ℓ then
        P.«λ₁» * extendFourLevel P Θ g (arrNext1 P Θ s.1) +
        P.«λ₂» * extendFourLevel P Θ g (arrNext2 P Θ s.1) +
        P.«λ₃» * extendFourLevel P Θ g (arrNext3 P Θ s.1) +
        P.«λ₄» * extendFourLevel P Θ g (arrNext4 s.1)
      else 0 := by
    by_cases hcap : s.1.totalCallers < P.ℓ
    · simp only [hcap, ↓reduceIte, add_mul, Finset.sum_add_distrib]
      rw [sum_erase_channel_mul P Θ s _ _ g
          (fun _ ↦ ⟨memFourLevelSpace_arrNext1 s.2 hcap, arrNext1_ne_self P Θ s.1⟩),
        sum_erase_channel_mul P Θ s _ _ g
          (fun _ ↦ ⟨memFourLevelSpace_arrNext2 s.2 hcap, arrNext2_ne_self P Θ s.1⟩),
        sum_erase_channel_mul P Θ s _ _ g
          (fun _ ↦ ⟨memFourLevelSpace_arrNext3 s.2 hcap, arrNext3_ne_self P Θ s.1⟩),
        sum_erase_channel_mul P Θ s _ _ g
          (fun _ ↦ ⟨memFourLevelSpace_arrNext4 s.2 hcap, arrNext4_ne_self s.1⟩)]
    · simp only [hcap, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  rw [hcongr]
  simp only [fourLevelJumpRate_def, add_mul, Finset.sum_add_distrib]
  rw [harr,
    sum_erase_channel_mul P Θ s _ _ g (fun h ↦ ⟨memFourLevelSpace_srvSameNext1 s.2
      (nat_mul_ne_zero_pos h), srvSameNext1_ne_self (nat_mul_ne_zero_pos h)⟩),
    sum_erase_channel_mul P Θ s _ _ g (fun h ↦ ⟨memFourLevelSpace_srvOverNext1 s.2
      (nat_mul_ne_zero_pos h), srvOverNext1_ne_self P Θ ha (nat_mul_ne_zero_pos h)⟩),
    sum_erase_channel_mul P Θ s _ _ g (fun h ↦ ⟨memFourLevelSpace_srvSameNext2 s.2
      (nat_mul_ne_zero_pos h), srvSameNext2_ne_self Θ (nat_mul_ne_zero_pos h)⟩),
    sum_erase_channel_mul P Θ s _ _ g (fun h ↦ ⟨memFourLevelSpace_srvOverNext2 s.2
      (nat_mul_ne_zero_pos h), srvOverNext2_ne_self P Θ hb (nat_mul_ne_zero_pos h)⟩),
    sum_erase_channel_mul P Θ s _ _ g (fun h ↦ ⟨memFourLevelSpace_srvSameNext3 s.2
      (nat_mul_ne_zero_pos h), srvSameNext3_ne_self Θ (nat_mul_ne_zero_pos h)⟩),
    sum_erase_channel_mul P Θ s _ _ g (fun h ↦ ⟨memFourLevelSpace_srvOverNext3 s.2
      (nat_mul_ne_zero_pos h), srvOverNext3_ne_self P Θ hc (nat_mul_ne_zero_pos h)⟩),
    sum_erase_channel_mul P Θ s _ _ g (fun h ↦ ⟨memFourLevelSpace_srvSameNext4 s.2
      (nat_mul_ne_zero_pos h), srvSameNext4_ne_self Θ (nat_mul_ne_zero_pos h)⟩),
    sum_erase_channel_mul P Θ s _ _ g (fun h ↦ ⟨memFourLevelSpace_abNext1 s.2
      (nat_mul_ne_zero_pos h), abNext1_ne_self (nat_mul_ne_zero_pos h)⟩),
    sum_erase_channel_mul P Θ s _ _ g (fun h ↦ ⟨memFourLevelSpace_abNext2 s.2
      (nat_mul_ne_zero_pos h), abNext2_ne_self (nat_mul_ne_zero_pos h)⟩),
    sum_erase_channel_mul P Θ s _ _ g (fun h ↦ ⟨memFourLevelSpace_abNext3 s.2
      (nat_mul_ne_zero_pos h), abNext3_ne_self (nat_mul_ne_zero_pos h)⟩),
    sum_erase_channel_mul P Θ s _ _ g (fun h ↦ ⟨memFourLevelSpace_abNext4 s.2
      (nat_mul_ne_zero_pos h), abNext4_ne_self (nat_mul_ne_zero_pos h)⟩)]

/-- Lifted same-level service transition at level 1 on `FourLevelSpace P Θ`. -/
def srvSameNext1Space {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (s : FourLevelSpace P Θ) : FourLevelSpace P Θ :=
  if h : 0 < inServiceSame1 P s.1 then ⟨srvSameNext1 s.1, memFourLevelSpace_srvSameNext1 s.2 h⟩
  else s
@[grind =] theorem srvSameNext1Space_of_pos {P : FourLevelCallCentre}
    {Θ : FourLevelThresholds} {s : FourLevelSpace P Θ} (h : 0 < inServiceSame1 P s.1) :
    srvSameNext1Space s = ⟨srvSameNext1 s.1, memFourLevelSpace_srvSameNext1 s.2 h⟩ := by
  simp only [srvSameNext1Space, h, ↓reduceDIte]

/-- Lifted overflow service transition for level-1 callers at level 2 on `FourLevelSpace P Θ`. -/
def srvOverNext1Space {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (s : FourLevelSpace P Θ) : FourLevelSpace P Θ :=
  if h : 0 < s.1.a₁ then ⟨srvOverNext1 P Θ s.1, memFourLevelSpace_srvOverNext1 s.2 h⟩ else s
@[simp, grind =] theorem srvOverNext1Space_of_pos {P : FourLevelCallCentre}
    {Θ : FourLevelThresholds} {s : FourLevelSpace P Θ} (h : 0 < s.1.a₁) :
    srvOverNext1Space s = ⟨srvOverNext1 P Θ s.1, memFourLevelSpace_srvOverNext1 s.2 h⟩ := by
  simp only [srvOverNext1Space, h, ↓reduceDIte]

/-- Lifted same-level service transition at level 2 on `FourLevelSpace P Θ`. -/
def srvSameNext2Space {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (s : FourLevelSpace P Θ) : FourLevelSpace P Θ :=
  if h : 0 < inServiceSame2 P s.1 then ⟨srvSameNext2 P Θ s.1, memFourLevelSpace_srvSameNext2 s.2 h⟩
  else s
@[grind =] theorem srvSameNext2Space_of_pos {P : FourLevelCallCentre}
    {Θ : FourLevelThresholds} {s : FourLevelSpace P Θ} (h : 0 < inServiceSame2 P s.1) :
    srvSameNext2Space s = ⟨srvSameNext2 P Θ s.1, memFourLevelSpace_srvSameNext2 s.2 h⟩ := by
  simp only [srvSameNext2Space, h, ↓reduceDIte]

/-- Lifted overflow service transition for level-2 callers at level 3 on `FourLevelSpace P Θ`. -/
def srvOverNext2Space {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (s : FourLevelSpace P Θ) : FourLevelSpace P Θ :=
  if h : 0 < s.1.b₁ then ⟨srvOverNext2 P Θ s.1, memFourLevelSpace_srvOverNext2 s.2 h⟩ else s
@[simp, grind =] theorem srvOverNext2Space_of_pos {P : FourLevelCallCentre}
    {Θ : FourLevelThresholds} {s : FourLevelSpace P Θ} (h : 0 < s.1.b₁) :
    srvOverNext2Space s = ⟨srvOverNext2 P Θ s.1, memFourLevelSpace_srvOverNext2 s.2 h⟩ := by
  simp only [srvOverNext2Space, h, ↓reduceDIte]

/-- Lifted same-level service transition at level 3 on `FourLevelSpace P Θ`. -/
def srvSameNext3Space {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (s : FourLevelSpace P Θ) : FourLevelSpace P Θ :=
  if h : 0 < inServiceSame3 P s.1 then ⟨srvSameNext3 P Θ s.1, memFourLevelSpace_srvSameNext3 s.2 h⟩
  else s
@[grind =] theorem srvSameNext3Space_of_pos {P : FourLevelCallCentre}
    {Θ : FourLevelThresholds} {s : FourLevelSpace P Θ} (h : 0 < inServiceSame3 P s.1) :
    srvSameNext3Space s = ⟨srvSameNext3 P Θ s.1, memFourLevelSpace_srvSameNext3 s.2 h⟩ := by
  simp only [srvSameNext3Space, h, ↓reduceDIte]

/-- Lifted overflow service transition for level-3 callers at level 4 on `FourLevelSpace P Θ`. -/
def srvOverNext3Space {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (s : FourLevelSpace P Θ) : FourLevelSpace P Θ :=
  if h : 0 < s.1.c₁ then ⟨srvOverNext3 P Θ s.1, memFourLevelSpace_srvOverNext3 s.2 h⟩ else s
@[simp, grind =] theorem srvOverNext3Space_of_pos {P : FourLevelCallCentre}
    {Θ : FourLevelThresholds} {s : FourLevelSpace P Θ} (h : 0 < s.1.c₁) :
    srvOverNext3Space s = ⟨srvOverNext3 P Θ s.1, memFourLevelSpace_srvOverNext3 s.2 h⟩ := by
  simp only [srvOverNext3Space, h, ↓reduceDIte]

/-- Lifted same-level service transition at level 4 on `FourLevelSpace P Θ`. -/
def srvSameNext4Space {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (s : FourLevelSpace P Θ) : FourLevelSpace P Θ :=
  if h : 0 < inServiceSame4 P s.1 then ⟨srvSameNext4 P Θ s.1, memFourLevelSpace_srvSameNext4 s.2 h⟩
  else s
@[grind =] theorem srvSameNext4Space_of_pos {P : FourLevelCallCentre}
    {Θ : FourLevelThresholds} {s : FourLevelSpace P Θ} (h : 0 < inServiceSame4 P s.1) :
    srvSameNext4Space s = ⟨srvSameNext4 P Θ s.1, memFourLevelSpace_srvSameNext4 s.2 h⟩ := by
  simp only [srvSameNext4Space, h, ↓reduceDIte]

/-- Lifted queue-abandonment transition at level 1 on `FourLevelSpace P Θ`. -/
def abNext1Space {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (s : FourLevelSpace P Θ) : FourLevelSpace P Θ :=
  if h : 0 < queueCount1 P s.1 then ⟨abNext1 s.1, memFourLevelSpace_abNext1 s.2 h⟩ else s
@[grind =] theorem abNext1Space_of_pos {P : FourLevelCallCentre}
    {Θ : FourLevelThresholds} {s : FourLevelSpace P Θ} (h : 0 < queueCount1 P s.1) :
    abNext1Space s = ⟨abNext1 s.1, memFourLevelSpace_abNext1 s.2 h⟩ := by
  simp only [abNext1Space, h, ↓reduceDIte]

/-- Lifted queue-abandonment transition at level 2 on `FourLevelSpace P Θ`. -/
def abNext2Space {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (s : FourLevelSpace P Θ) : FourLevelSpace P Θ :=
  if h : 0 < queueCount2 P s.1 then ⟨abNext2 s.1, memFourLevelSpace_abNext2 s.2 h⟩ else s
@[grind =] theorem abNext2Space_of_pos {P : FourLevelCallCentre}
    {Θ : FourLevelThresholds} {s : FourLevelSpace P Θ} (h : 0 < queueCount2 P s.1) :
    abNext2Space s = ⟨abNext2 s.1, memFourLevelSpace_abNext2 s.2 h⟩ := by
  simp only [abNext2Space, h, ↓reduceDIte]

/-- Lifted queue-abandonment transition at level 3 on `FourLevelSpace P Θ`. -/
def abNext3Space {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (s : FourLevelSpace P Θ) : FourLevelSpace P Θ :=
  if h : 0 < queueCount3 P s.1 then ⟨abNext3 s.1, memFourLevelSpace_abNext3 s.2 h⟩ else s
@[grind =] theorem abNext3Space_of_pos {P : FourLevelCallCentre}
    {Θ : FourLevelThresholds} {s : FourLevelSpace P Θ} (h : 0 < queueCount3 P s.1) :
    abNext3Space s = ⟨abNext3 s.1, memFourLevelSpace_abNext3 s.2 h⟩ := by
  simp only [abNext3Space, h, ↓reduceDIte]

/-- Lifted queue-abandonment transition at level 4 on `FourLevelSpace P Θ`. -/
def abNext4Space {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (s : FourLevelSpace P Θ) : FourLevelSpace P Θ :=
  if h : 0 < queueCount4 P s.1 then ⟨abNext4 s.1, memFourLevelSpace_abNext4 s.2 h⟩ else s
@[grind =] theorem abNext4Space_of_pos {P : FourLevelCallCentre}
    {Θ : FourLevelThresholds} {s : FourLevelSpace P Θ} (h : 0 < queueCount4 P s.1) :
    abNext4Space s = ⟨abNext4 s.1, memFourLevelSpace_abNext4 s.2 h⟩ := by
  simp only [abNext4Space, h, ↓reduceDIte]

private lemma mul_extend_eq_space {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (n : ℕ) (r : ℝ) (g : FourLevelSpace P Θ → ℝ) (u : FourLevelState)
    (t : FourLevelSpace P Θ) (ht : 0 < n → ∃ hu : MemFourLevelSpace P Θ u, t = ⟨u, hu⟩) :
    (n : ℝ) * r * extendFourLevel P Θ g u = (n : ℝ) * r * g t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨hu, rfl⟩ := ht hn; rw [extendFourLevel_of_mem g hu]

/-- Intrinsic `FourLevelSpace P Θ` off-diagonal generator expansion for any observable
`g : FourLevelSpace P Θ → ℝ`. -/
theorem sum_erase_fourLevelGenerator_mul (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (s : FourLevelSpace P Θ) (g : FourLevelSpace P Θ → ℝ) :
    ∑ s' ∈ Finset.univ.erase s, fourLevelGenerator P Θ s s' * g s' =
      (if hcap : s.1.totalCallers < P.ℓ then
        P.«λ₁» * g ⟨arrNext1 P Θ s.1, memFourLevelSpace_arrNext1 s.2 hcap⟩ +
        P.«λ₂» * g ⟨arrNext2 P Θ s.1, memFourLevelSpace_arrNext2 s.2 hcap⟩ +
        P.«λ₃» * g ⟨arrNext3 P Θ s.1, memFourLevelSpace_arrNext3 s.2 hcap⟩ +
        P.«λ₄» * g ⟨arrNext4 s.1, memFourLevelSpace_arrNext4 s.2 hcap⟩
      else 0) +
      (inServiceSame1 P s.1 : ℝ) * P.μ₁ * g (srvSameNext1Space s) +
      (s.1.a₁ : ℝ) * P.μ₁' * g (srvOverNext1Space s) +
      (inServiceSame2 P s.1 : ℝ) * P.μ₂ * g (srvSameNext2Space s) +
      (s.1.b₁ : ℝ) * P.μ₂' * g (srvOverNext2Space s) +
      (inServiceSame3 P s.1 : ℝ) * P.μ₃ * g (srvSameNext3Space s) +
      (s.1.c₁ : ℝ) * P.μ₃' * g (srvOverNext3Space s) +
      (inServiceSame4 P s.1 : ℝ) * P.μ₄ * g (srvSameNext4Space s) +
      (queueCount1 P s.1 : ℝ) * P.θ₁ * g (abNext1Space s) +
      (queueCount2 P s.1 : ℝ) * P.θ₂ * g (abNext2Space s) +
      (queueCount3 P s.1 : ℝ) * P.θ₃ * g (abNext3Space s) +
      (queueCount4 P s.1 : ℝ) * P.θ₄ * g (abNext4Space s) := by
  have harr : (if s.1.totalCallers < P.ℓ then
        P.«λ₁» * extendFourLevel P Θ g (arrNext1 P Θ s.1) +
        P.«λ₂» * extendFourLevel P Θ g (arrNext2 P Θ s.1) +
        P.«λ₃» * extendFourLevel P Θ g (arrNext3 P Θ s.1) +
        P.«λ₄» * extendFourLevel P Θ g (arrNext4 s.1)
      else 0) =
      (if hcap : s.1.totalCallers < P.ℓ then
        P.«λ₁» * g ⟨arrNext1 P Θ s.1, memFourLevelSpace_arrNext1 s.2 hcap⟩ +
        P.«λ₂» * g ⟨arrNext2 P Θ s.1, memFourLevelSpace_arrNext2 s.2 hcap⟩ +
        P.«λ₃» * g ⟨arrNext3 P Θ s.1, memFourLevelSpace_arrNext3 s.2 hcap⟩ +
        P.«λ₄» * g ⟨arrNext4 s.1, memFourLevelSpace_arrNext4 s.2 hcap⟩
      else 0) := by
    split_ifs with hcap
    · rw [extendFourLevel_of_mem g (memFourLevelSpace_arrNext1 s.2 hcap),
        extendFourLevel_of_mem g (memFourLevelSpace_arrNext2 s.2 hcap),
        extendFourLevel_of_mem g (memFourLevelSpace_arrNext3 s.2 hcap),
        extendFourLevel_of_mem g (memFourLevelSpace_arrNext4 s.2 hcap)]
    · rfl
  rw [sum_erase_fourLevelGenerator_mul_extend, harr,
    mul_extend_eq_space _ _ g _ _ (fun h ↦ ⟨_, srvSameNext1Space_of_pos h⟩),
    mul_extend_eq_space _ _ g _ _ (fun h ↦ ⟨_, srvOverNext1Space_of_pos h⟩),
    mul_extend_eq_space _ _ g _ _ (fun h ↦ ⟨_, srvSameNext2Space_of_pos h⟩),
    mul_extend_eq_space _ _ g _ _ (fun h ↦ ⟨_, srvOverNext2Space_of_pos h⟩),
    mul_extend_eq_space _ _ g _ _ (fun h ↦ ⟨_, srvSameNext3Space_of_pos h⟩),
    mul_extend_eq_space _ _ g _ _ (fun h ↦ ⟨_, srvOverNext3Space_of_pos h⟩),
    mul_extend_eq_space _ _ g _ _ (fun h ↦ ⟨_, srvSameNext4Space_of_pos h⟩),
    mul_extend_eq_space _ _ g _ _ (fun h ↦ ⟨_, abNext1Space_of_pos h⟩),
    mul_extend_eq_space _ _ g _ _ (fun h ↦ ⟨_, abNext2Space_of_pos h⟩),
    mul_extend_eq_space _ _ g _ _ (fun h ↦ ⟨_, abNext3Space_of_pos h⟩),
    mul_extend_eq_space _ _ g _ _ (fun h ↦ ⟨_, abNext4Space_of_pos h⟩)]

/-- The outgoing departure rate of `fourLevelGenerator P Θ` at `s` equals
`fourLevelTotalRate P s.1`. -/
@[simp, grind =]
theorem departureRate_fourLevelGenerator (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (s : FourLevelSpace P Θ) :
    Matrix.departureRate (fourLevelGenerator P Θ) s = fourLevelTotalRate P s.1 := by
  rw [Matrix.departureRate_def]
  have h1 := sum_erase_fourLevelGenerator_mul P Θ s (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at h1
  rw [h1, fourLevelTotalRate_def]; split_ifs <;> ring

/-- Every row of `fourLevelGenerator P Θ` sums to `0`. -/
theorem sum_fourLevelGenerator_row (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (s : FourLevelSpace P Θ) :
    ∑ s' : FourLevelSpace P Θ, fourLevelGenerator P Θ s s' = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), fourLevelGenerator_diag,
    ← Matrix.departureRate_def, departureRate_fourLevelGenerator]
  ring

/-- For nonnegative call centre parameters `P`, `fourLevelGenerator P Θ` is a conservative
Markov generator (`Matrix.IsMarkovGenerator`). -/
theorem isMarkovGenerator_fourLevelGenerator {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) :
    (fourLevelGenerator P Θ).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun s s' hne ↦ ?_, sum_fourLevelGenerator_row P Θ⟩
  rw [fourLevelGenerator_of_ne P Θ hne]
  exact fourLevelJumpRate_nonneg hP Θ s.1 s'.1

/-! ### 4. Boundary counterexample for unoffset overflow lower bounds -/

/-- Literal unoffset state-space predicate in which the indicator lower bounds on `(a₁, b₁, c₁)`
omit the cross-trained busy-agent offsets `b₁`, `a₁`, and `c₁`. -/
def MemLiteralFourLevelSpace (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (s : FourLevelState) : Prop :=
  s.totalCallers ≤ P.ℓ ∧
  s.a₁ ≤ min (P.k₂ - Θ.Θ₂) s.a ∧
  s.b₁ ≤ min (P.k₃ - Θ.Θ₃) s.b ∧
  s.c₁ ≤ min (P.k₄ - Θ.Θ₄) s.c ∧
  (if (P.k₁ : ℤ) < s.a ∧ (s.b : ℤ) < (P.k₂ : ℤ) - Θ.Θ₂ then
    min ((s.a : ℤ) - P.k₁) ((P.k₂ : ℤ) - s.b - Θ.Θ₂) else 0) ≤ s.a₁ ∧
  (if (P.k₂ : ℤ) < s.b ∧ (s.c : ℤ) < (P.k₃ : ℤ) - Θ.Θ₃ then
    min ((s.b : ℤ) - P.k₂) ((P.k₃ : ℤ) - s.c - Θ.Θ₃) else 0) ≤ s.b₁ ∧
  (if (P.k₃ : ℤ) < s.c ∧ (s.d : ℤ) < (P.k₄ : ℤ) - Θ.Θ₄ then
    min ((s.c : ℤ) - P.k₃) ((P.k₄ : ℤ) - s.d - Θ.Θ₄) else 0) ≤ s.c₁

theorem memLiteralFourLevelSpace_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (s : FourLevelState) :
    MemLiteralFourLevelSpace P Θ s ↔
      s.totalCallers ≤ P.ℓ ∧
      s.a₁ ≤ min (P.k₂ - Θ.Θ₂) s.a ∧
      s.b₁ ≤ min (P.k₃ - Θ.Θ₃) s.b ∧
      s.c₁ ≤ min (P.k₄ - Θ.Θ₄) s.c ∧
      (if (P.k₁ : ℤ) < s.a ∧ (s.b : ℤ) < (P.k₂ : ℤ) - Θ.Θ₂ then
        min ((s.a : ℤ) - P.k₁) ((P.k₂ : ℤ) - s.b - Θ.Θ₂) else 0) ≤ s.a₁ ∧
      (if (P.k₂ : ℤ) < s.b ∧ (s.c : ℤ) < (P.k₃ : ℤ) - Θ.Θ₃ then
        min ((s.b : ℤ) - P.k₂) ((P.k₃ : ℤ) - s.c - Θ.Θ₃) else 0) ≤ s.b₁ ∧
      (if (P.k₃ : ℤ) < s.c ∧ (s.d : ℤ) < (P.k₄ : ℤ) - Θ.Θ₄ then
        min ((s.c : ℤ) - P.k₃) ((P.k₄ : ℤ) - s.d - Θ.Θ₄) else 0) ≤ s.c₁ := by rfl

@[simp, grind =]
theorem memLiteralFourLevelSpace_iff (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (s : FourLevelState) :
    MemLiteralFourLevelSpace P Θ s ↔
      s.totalCallers ≤ P.ℓ ∧
      s.a₁ ≤ min (P.k₂ - Θ.Θ₂) s.a ∧
      s.b₁ ≤ min (P.k₃ - Θ.Θ₃) s.b ∧
      s.c₁ ≤ min (P.k₄ - Θ.Θ₄) s.c ∧
      (if (P.k₁ : ℤ) < s.a ∧ (s.b : ℤ) < (P.k₂ : ℤ) - Θ.Θ₂ then
        min ((s.a : ℤ) - P.k₁) ((P.k₂ : ℤ) - s.b - Θ.Θ₂) else 0) ≤ s.a₁ ∧
      (if (P.k₂ : ℤ) < s.b ∧ (s.c : ℤ) < (P.k₃ : ℤ) - Θ.Θ₃ then
        min ((s.b : ℤ) - P.k₂) ((P.k₃ : ℤ) - s.c - Θ.Θ₃) else 0) ≤ s.b₁ ∧
      (if (P.k₃ : ℤ) < s.c ∧ (s.d : ℤ) < (P.k₄ : ℤ) - Θ.Θ₄ then
        min ((s.c : ℤ) - P.k₃) ((P.k₄ : ℤ) - s.d - Θ.Θ₄) else 0) ≤ s.c₁ := by rfl

/-- Counterexample on `table4Example1` and `zeroFourLevelThresholds = (0, 0, 0)`: the state
`s₀ = (0, 0, 4, 1, 1, 1, 0)` satisfies `MemLiteralFourLevelSpace` and has strictly positive
level-3-at-level-4 overflow service rate `c₁ * μ₃' = 1 / 4 > 0`, yet its post-service state
`srvOverNext3 table4Example1 zeroFourLevelThresholds s₀ = (0, 0, 4, 1, 0, 0, 0)` exits
`MemLiteralFourLevelSpace`. -/
theorem literalFourLevelSpace_not_invariant_table4Example1 :
    let s₀ : FourLevelState := ⟨0, 0, 4, 1, 1, 1, 0⟩
    HasPositiveFourLevelParams table4Example1 ∧
    IsAdmissibleThresholds table4Example1 zeroFourLevelThresholds ∧
    MemLiteralFourLevelSpace table4Example1 zeroFourLevelThresholds s₀ ∧
    (s₀.c₁ : ℝ) * table4Example1.μ₃' = 1 / 4 ∧
    0 < (s₀.c₁ : ℝ) * table4Example1.μ₃' ∧
    srvOverNext3 table4Example1 zeroFourLevelThresholds s₀ = ⟨0, 0, 4, 1, 0, 0, 0⟩ ∧
    ¬ MemLiteralFourLevelSpace table4Example1 zeroFourLevelThresholds
        (srvOverNext3 table4Example1 zeroFourLevelThresholds s₀) := by
  refine ⟨hasPositiveFourLevelParams_table4Example1,
    isAdmissibleThresholds_zero table4Example1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [memLiteralFourLevelSpace_iff, table4Example1_def, zeroFourLevelThresholds_def]
    norm_num [FourLevelState.totalCallers_apply]
  · rw [table4Example1_def]; norm_num
  · rw [table4Example1_def]; norm_num
  · rw [srvOverNext3_apply, table4Example1_def, zeroFourLevelThresholds_def]; norm_num
  · rw [srvOverNext3_apply, memLiteralFourLevelSpace_iff, table4Example1_def,
      zeroFourLevelThresholds_def]
    norm_num [FourLevelState.totalCallers_apply]

end Papers.arxiv_2403_16399
