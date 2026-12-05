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

public import Papers.arxiv_2403_16399.FirstStepLaplace
public import Papers.arxiv_2403_16399.FourLevelState

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Conditional Waiting-Time Distributions: Unified Framework, Level 4, and Level 3

Formalizes the unified three-regime waiting-time framework and the conditional waiting-time
cumulative distribution functions, unilateral Laplace transforms, uniqueness theorems,
monotonicity, probability bounds, and infinite-horizon absorption limits for Level-4 and Level-3
tagged callers arriving to a four-level hierarchical call centre under threshold reservation
policies under standard Lean axioms. Level-2 and Level-1 tagged callers are formalized on top of
this shared channel framework in `Papers.arxiv_2403_16399.TaggedWaitingTime12`.

All four caller levels share a common three-regime structure determined by the state seen upon
arrival:
1. **Blocked at capacity** (`isBlocked`): the system is at total capacity `ℓ`, so the arriving
   tagged caller is lost immediately (`Ξ = 0` and Laplace transform `0`).
2. **Immediate service** (`isImmediate`): the system is below capacity `ℓ` and an eligible
   same-level or unreserved overflow agent is idle, so the arriving tagged caller enters service
   without delay (`Ξ = 1` and Laplace transform `1 / s` for `0 < s`).
3. **Queued waiting** (`¬ isBlocked ∧ ¬ isImmediate`): the tagged caller waits in queue subject to
   exponential abandonment and Markovian background transitions on the finite waiting subtype until
   either entering service or abandoning.

## Main declarations

* Unified three-regime waiting-time interface:
  `Papers.arxiv_2403_16399.WaitingRegime`,
  `Papers.arxiv_2403_16399.threeRegimeWaitingProb`,
  `Papers.arxiv_2403_16399.threeRegimeWaitingLaplace`,
  `Papers.arxiv_2403_16399.threeRegimeEventualServiceProb`,
  `Papers.arxiv_2403_16399.threeRegimeEventualLossProb`,
  `Papers.arxiv_2403_16399.extendArrival`,
  `Papers.arxiv_2403_16399.channelWaitingMatrix`,
  `Papers.arxiv_2403_16399.channelServiceRate`,
  `Papers.arxiv_2403_16399.channelThreeRegimeLaplace_of_waiting`,
  `Papers.arxiv_2403_16399.eq_channelThreeRegimeLaplace_of_piecewise`.
* Level-4 tagged caller waiting time:
  `Papers.arxiv_2403_16399.Level4ArrivalState`, `Papers.arxiv_2403_16399.MemLevel4Space`,
  `Papers.arxiv_2403_16399.Level4Space`, `Papers.arxiv_2403_16399.projLevel4`,
  `Papers.arxiv_2403_16399.isBlocked4`, `Papers.arxiv_2403_16399.isImmediate4`,
  `Papers.arxiv_2403_16399.taggedWaitingProb4`,
  `Papers.arxiv_2403_16399.taggedWaitingLaplace4`,
  `Papers.arxiv_2403_16399.taggedWaitingLaplace4_eq`,
  `Papers.arxiv_2403_16399.eq_taggedWaitingLaplace4_of_piecewise`.
* Level-3 tagged caller waiting time and head-of-queue boundary counterexample:
  `Papers.arxiv_2403_16399.Level3ArrivalState`, `Papers.arxiv_2403_16399.MemLevel3Space`,
  `Papers.arxiv_2403_16399.Level3Space`, `Papers.arxiv_2403_16399.projLevel3`,
  `Papers.arxiv_2403_16399.isBlocked3`, `Papers.arxiv_2403_16399.isImmediate3`,
  `Papers.arxiv_2403_16399.taggedWaitingProb3`,
  `Papers.arxiv_2403_16399.taggedWaitingLaplace3`,
  `Papers.arxiv_2403_16399.taggedWaitingLaplace3_eq`,
  `Papers.arxiv_2403_16399.eq_taggedWaitingLaplace3_of_piecewise`,
  `Papers.arxiv_2403_16399.level3LiteralSrv4Subscript_not_mem_table4Example1`.

## Source correspondence

* `main.tex`, Section 4.5.3 (Equation (23), lines 860–878):
  `Level4ArrivalState`, `MemLevel4Space`, `Level4Space`, `projLevel4`, `isBlocked4`,
  `isImmediate4`, `taggedWaitingProb4`, `taggedWaitingLaplace4`, `taggedWaitingLaplace4_eq`.
* `main.tex`, Section 4.5.4 (`\label{lev3}`, Equations (24)–(26),
  lines 879–910): `Level3ArrivalState`, `MemLevel3Space`, `Level3Space`, `projLevel3`,
  `isBlocked3`, `isImmediate3`, `level3LaplaceNumer`, `level3LaplaceDenom`,
  `taggedWaitingProb3`, `taggedWaitingLaplace3`, `taggedWaitingLaplace3_eq`.
* `main.tex`, Section 4.6.1 (line 1015, infinite-horizon convergence
  to complement of loss/abandonment probability):
  `tendsto_taggedWaitingProb4_atTop`, `tendsto_taggedWaitingProb3_atTop`.

## Formalization Notes

* In `arXiv:2403.16399`, Section 4.5.4 (line 884), the lower bound on `c₁` omits the cross-trained
  busy-agent offset `b₁` in `k₃ - b₁`. Theorem `memLevel3Space_iff_int_bounds` records the exact
  offset invariant.
* In `arXiv:2403.16399`, Section 4.5.4 (line 901), the overflow reassignment indicator in `ξ³`
  writes `c + 1 - c₁ > k₃ - b₁` (with `+ 1`). Theorem
  `level3LiteralSrv4Subscript_not_mem_table4Example1` shows that at the head-of-queue waiting state
  `⟨2, 0, 0, 2⟩` on `table4Example1` with `Θ = (0, 0, 0)`, the `+ 1` subscript produces
  `⟨2, 0, 1, 1⟩`, violating `c₁ ≤ c`; dropping `+ 1` keeps all transitions inside the arrival
  state space and routes head-of-queue completions to immediate service (`1 / s`).
-/

public section

open Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2403_16399

/-! ### 1. Unified three-regime waiting-time framework and channel compiler -/

/-- Subtype `{u : U // ¬ isBlocked u ∧ ¬ isImmediate u}` of arrival states in which an arriving
tagged caller is neither blocked at capacity nor served immediately, and therefore enters queue. -/
abbrev WaitingRegime {U : Type*} (isBlocked isImmediate : U → Prop) : Type _ :=
  {u : U // ¬ isBlocked u ∧ ¬ isImmediate u}

private lemma realLaplaceTransform_const_zero (s : ℝ) :
    LaplaceTransform.realLaplaceTransform (fun _ ↦ (0 : ℝ)) s = 0 := by
  rw [LaplaceTransform.realLaplaceTransform_def]
  simp only [mul_zero, MeasureTheory.integral_zero]

private lemma nat_mul_ne_zero_pos {n : ℕ} {x : ℝ} (h : (n : ℝ) * x ≠ 0) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at h
  · exact hn

private lemma nonneg_params_unpack {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P) :
    0 ≤ P.«λ₁» ∧ 0 ≤ P.«λ₂» ∧ 0 ≤ P.«λ₃» ∧ 0 ≤ P.«λ₄» ∧
    0 ≤ P.μ₁ ∧ 0 ≤ P.μ₂ ∧ 0 ≤ P.μ₃ ∧ 0 ≤ P.μ₄ ∧
    0 ≤ P.μ₁' ∧ 0 ≤ P.μ₂' ∧ 0 ≤ P.μ₃' ∧
    0 ≤ P.θ₁ ∧ 0 ≤ P.θ₂ ∧ 0 ≤ P.θ₃ ∧ 0 ≤ P.θ₄ := by
  rw [hasNonnegFourLevelParams_iff] at hP
  rcases hP with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

section GeneralRegime
variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Three-regime conditional probability that a tagged caller arriving in state `u` enters service
within `y` time units: `0` if blocked, `1` if served immediately, and `killedWaitingProb` on the
queued subtype `WaitingRegime isBlocked isImmediate` otherwise. -/
noncomputable def threeRegimeWaitingProb (isBlocked isImmediate : U → Prop)
    [DecidablePred isBlocked] [DecidablePred isImmediate]
    (A : WaitingRegime isBlocked isImmediate → WaitingRegime isBlocked isImmediate → ℝ)
    (σ : WaitingRegime isBlocked isImmediate → ℝ) (θ y : ℝ) (u : U) : ℝ :=
  if hb : isBlocked u then 0
  else if hi : isImmediate u then 1
  else killedWaitingProb A σ (fun _ ↦ θ) y ⟨u, ⟨hb, hi⟩⟩

theorem threeRegimeWaitingProb_def (isBlocked isImmediate : U → Prop)
    [DecidablePred isBlocked] [DecidablePred isImmediate]
    (A : WaitingRegime isBlocked isImmediate → WaitingRegime isBlocked isImmediate → ℝ)
    (σ : WaitingRegime isBlocked isImmediate → ℝ) (θ y : ℝ) (u : U) :
    threeRegimeWaitingProb isBlocked isImmediate A σ θ y u =
      if hb : isBlocked u then 0 else if hi : isImmediate u then 1
      else killedWaitingProb A σ (fun _ ↦ θ) y ⟨u, ⟨hb, hi⟩⟩ := by rfl

@[simp, grind =] theorem threeRegimeWaitingProb_of_isBlocked (isBlocked isImmediate : U → Prop)
    [DecidablePred isBlocked] [DecidablePred isImmediate]
    (A : WaitingRegime isBlocked isImmediate → WaitingRegime isBlocked isImmediate → ℝ)
    (σ : WaitingRegime isBlocked isImmediate → ℝ) (θ y : ℝ) {u : U} (hb : isBlocked u) :
    threeRegimeWaitingProb isBlocked isImmediate A σ θ y u = 0 := by
  simp [threeRegimeWaitingProb_def, hb]

@[simp, grind =] theorem threeRegimeWaitingProb_of_isImmediate (isBlocked isImmediate : U → Prop)
    [DecidablePred isBlocked] [DecidablePred isImmediate]
    (A : WaitingRegime isBlocked isImmediate → WaitingRegime isBlocked isImmediate → ℝ)
    (σ : WaitingRegime isBlocked isImmediate → ℝ) (θ y : ℝ) {u : U}
    (hb : ¬ isBlocked u) (hi : isImmediate u) :
    threeRegimeWaitingProb isBlocked isImmediate A σ θ y u = 1 := by
  simp [threeRegimeWaitingProb_def, hb, hi]

theorem threeRegimeWaitingProb_of_waiting (isBlocked isImmediate : U → Prop)
    [DecidablePred isBlocked] [DecidablePred isImmediate]
    (A : WaitingRegime isBlocked isImmediate → WaitingRegime isBlocked isImmediate → ℝ)
    (σ : WaitingRegime isBlocked isImmediate → ℝ) (θ y : ℝ) {u : U}
    (hb : ¬ isBlocked u) (hi : ¬ isImmediate u) :
    threeRegimeWaitingProb isBlocked isImmediate A σ θ y u =
      killedWaitingProb A σ (fun _ ↦ θ) y ⟨u, ⟨hb, hi⟩⟩ := by
  simp [threeRegimeWaitingProb_def, hb, hi]

/-- Unilateral real Laplace transform of `y ↦ threeRegimeWaitingProb ... y u`. -/
noncomputable def threeRegimeWaitingLaplace (isBlocked isImmediate : U → Prop)
    [DecidablePred isBlocked] [DecidablePred isImmediate]
    (A : WaitingRegime isBlocked isImmediate → WaitingRegime isBlocked isImmediate → ℝ)
    (σ : WaitingRegime isBlocked isImmediate → ℝ) (θ s : ℝ) (u : U) : ℝ :=
  LaplaceTransform.realLaplaceTransform
    (fun y ↦ threeRegimeWaitingProb isBlocked isImmediate A σ θ y u) s

theorem threeRegimeWaitingLaplace_def (isBlocked isImmediate : U → Prop)
    [DecidablePred isBlocked] [DecidablePred isImmediate]
    (A : WaitingRegime isBlocked isImmediate → WaitingRegime isBlocked isImmediate → ℝ)
    (σ : WaitingRegime isBlocked isImmediate → ℝ) (θ s : ℝ) (u : U) :
    threeRegimeWaitingLaplace isBlocked isImmediate A σ θ s u =
      LaplaceTransform.realLaplaceTransform
        (fun y ↦ threeRegimeWaitingProb isBlocked isImmediate A σ θ y u) s := by rfl

@[simp, grind =] theorem threeRegimeWaitingLaplace_of_isBlocked (isBlocked isImmediate : U → Prop)
    [DecidablePred isBlocked] [DecidablePred isImmediate]
    (A : WaitingRegime isBlocked isImmediate → WaitingRegime isBlocked isImmediate → ℝ)
    (σ : WaitingRegime isBlocked isImmediate → ℝ) (θ s : ℝ) {u : U} (hb : isBlocked u) :
    threeRegimeWaitingLaplace isBlocked isImmediate A σ θ s u = 0 := by
  simp [threeRegimeWaitingLaplace_def, hb, realLaplaceTransform_const_zero]

theorem threeRegimeWaitingLaplace_of_isImmediate (isBlocked isImmediate : U → Prop)
    [DecidablePred isBlocked] [DecidablePred isImmediate]
    (A : WaitingRegime isBlocked isImmediate → WaitingRegime isBlocked isImmediate → ℝ)
    (σ : WaitingRegime isBlocked isImmediate → ℝ) (θ : ℝ) {s : ℝ} (hs : 0 < s) {u : U}
    (hb : ¬ isBlocked u) (hi : isImmediate u) :
    threeRegimeWaitingLaplace isBlocked isImmediate A σ θ s u = 1 / s := by
  simp [threeRegimeWaitingLaplace_def, hb, hi, realLaplaceTransform_const_one hs]

theorem threeRegimeWaitingLaplace_of_waiting (isBlocked isImmediate : U → Prop)
    [DecidablePred isBlocked] [DecidablePred isImmediate]
    (A : WaitingRegime isBlocked isImmediate → WaitingRegime isBlocked isImmediate → ℝ)
    (σ : WaitingRegime isBlocked isImmediate → ℝ) (θ s : ℝ) {u : U}
    (hb : ¬ isBlocked u) (hi : ¬ isImmediate u) :
    threeRegimeWaitingLaplace isBlocked isImmediate A σ θ s u =
      killedWaitingLaplace A σ (fun _ ↦ θ) s ⟨u, ⟨hb, hi⟩⟩ := by
  simp [threeRegimeWaitingLaplace_def, threeRegimeWaitingProb_def, hb, hi,
    killedWaitingLaplace_def]

/-- Infinite-horizon eventual service probability for a tagged caller arriving in state `u`. -/
noncomputable def threeRegimeEventualServiceProb (isBlocked isImmediate : U → Prop)
    [DecidablePred isBlocked] [DecidablePred isImmediate]
    (A : WaitingRegime isBlocked isImmediate → WaitingRegime isBlocked isImmediate → ℝ)
    (σ : WaitingRegime isBlocked isImmediate → ℝ) (θ : ℝ) (u : U) : ℝ :=
  if hb : isBlocked u then 0 else if hi : isImmediate u then 1
  else ((-killedWaitingGenerator A σ (fun _ ↦ θ))⁻¹ *ᵥ σ) ⟨u, ⟨hb, hi⟩⟩

theorem threeRegimeEventualServiceProb_def (isBlocked isImmediate : U → Prop)
    [DecidablePred isBlocked] [DecidablePred isImmediate]
    (A : WaitingRegime isBlocked isImmediate → WaitingRegime isBlocked isImmediate → ℝ)
    (σ : WaitingRegime isBlocked isImmediate → ℝ) (θ : ℝ) (u : U) :
    threeRegimeEventualServiceProb isBlocked isImmediate A σ θ u =
      if hb : isBlocked u then 0 else if hi : isImmediate u then 1
      else ((-killedWaitingGenerator A σ (fun _ ↦ θ))⁻¹ *ᵥ σ) ⟨u, ⟨hb, hi⟩⟩ := by rfl

@[simp, grind =] theorem threeRegimeEventualServiceProb_of_isBlocked
    (isBlocked isImmediate : U → Prop) [DecidablePred isBlocked] [DecidablePred isImmediate]
    (A : WaitingRegime isBlocked isImmediate → WaitingRegime isBlocked isImmediate → ℝ)
    (σ : WaitingRegime isBlocked isImmediate → ℝ) (θ : ℝ) {u : U} (hb : isBlocked u) :
    threeRegimeEventualServiceProb isBlocked isImmediate A σ θ u = 0 := by
  simp [threeRegimeEventualServiceProb_def, hb]

@[simp, grind =] theorem threeRegimeEventualServiceProb_of_isImmediate
    (isBlocked isImmediate : U → Prop) [DecidablePred isBlocked] [DecidablePred isImmediate]
    (A : WaitingRegime isBlocked isImmediate → WaitingRegime isBlocked isImmediate → ℝ)
    (σ : WaitingRegime isBlocked isImmediate → ℝ) (θ : ℝ) {u : U}
    (hb : ¬ isBlocked u) (hi : isImmediate u) :
    threeRegimeEventualServiceProb isBlocked isImmediate A σ θ u = 1 := by
  simp [threeRegimeEventualServiceProb_def, hb, hi]

/-- Infinite-horizon eventual loss-or-abandonment probability for a tagged caller arriving in `u`.
-/
noncomputable def threeRegimeEventualLossProb (isBlocked isImmediate : U → Prop)
    [DecidablePred isBlocked] [DecidablePred isImmediate]
    (A : WaitingRegime isBlocked isImmediate → WaitingRegime isBlocked isImmediate → ℝ)
    (σ : WaitingRegime isBlocked isImmediate → ℝ) (θ : ℝ) (u : U) : ℝ :=
  if hb : isBlocked u then 1 else if hi : isImmediate u then 0
  else ((-killedWaitingGenerator A σ (fun _ ↦ θ))⁻¹ *ᵥ (fun _ ↦ θ)) ⟨u, ⟨hb, hi⟩⟩

theorem threeRegimeEventualLossProb_def (isBlocked isImmediate : U → Prop)
    [DecidablePred isBlocked] [DecidablePred isImmediate]
    (A : WaitingRegime isBlocked isImmediate → WaitingRegime isBlocked isImmediate → ℝ)
    (σ : WaitingRegime isBlocked isImmediate → ℝ) (θ : ℝ) (u : U) :
    threeRegimeEventualLossProb isBlocked isImmediate A σ θ u =
      if hb : isBlocked u then 1 else if hi : isImmediate u then 0
      else ((-killedWaitingGenerator A σ (fun _ ↦ θ))⁻¹ *ᵥ (fun _ ↦ θ)) ⟨u, ⟨hb, hi⟩⟩ := by rfl

@[simp, grind =] theorem threeRegimeEventualLossProb_of_isBlocked
    (isBlocked isImmediate : U → Prop) [DecidablePred isBlocked] [DecidablePred isImmediate]
    (A : WaitingRegime isBlocked isImmediate → WaitingRegime isBlocked isImmediate → ℝ)
    (σ : WaitingRegime isBlocked isImmediate → ℝ) (θ : ℝ) {u : U} (hb : isBlocked u) :
    threeRegimeEventualLossProb isBlocked isImmediate A σ θ u = 1 := by
  simp [threeRegimeEventualLossProb_def, hb]

@[simp, grind =] theorem threeRegimeEventualLossProb_of_isImmediate
    (isBlocked isImmediate : U → Prop) [DecidablePred isBlocked] [DecidablePred isImmediate]
    (A : WaitingRegime isBlocked isImmediate → WaitingRegime isBlocked isImmediate → ℝ)
    (σ : WaitingRegime isBlocked isImmediate → ℝ) (θ : ℝ) {u : U}
    (hb : ¬ isBlocked u) (hi : isImmediate u) :
    threeRegimeEventualLossProb isBlocked isImmediate A σ θ u = 0 := by
  simp [threeRegimeEventualLossProb_def, hb, hi]

theorem threeRegimeWaitingProb_bounds
    {isBlocked isImmediate : U → Prop} [DecidablePred isBlocked] [DecidablePred isImmediate]
    {A : WaitingRegime isBlocked isImmediate → WaitingRegime isBlocked isImmediate → ℝ}
    {σ : WaitingRegime isBlocked isImmediate → ℝ} {θ : ℝ}
    (hA : ∀ w w', w ≠ w' → 0 ≤ A w w') (hσ : ∀ w, 0 ≤ σ w) (hθ : 0 ≤ θ)
    {y : ℝ} (hy : 0 ≤ y) (u : U) :
    0 ≤ threeRegimeWaitingProb isBlocked isImmediate A σ θ y u ∧
      threeRegimeWaitingProb isBlocked isImmediate A σ θ y u ≤ 1 := by
  rw [threeRegimeWaitingProb_def]
  split_ifs with hb hi
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨killedWaitingProb_nonneg (fun _ ↦ θ) hA hσ hy ⟨u, ⟨hb, hi⟩⟩,
      killedWaitingProb_le_one σ hA (fun _ ↦ hθ) hy ⟨u, ⟨hb, hi⟩⟩⟩

theorem monotoneOn_threeRegimeWaitingProb
    {isBlocked isImmediate : U → Prop} [DecidablePred isBlocked] [DecidablePred isImmediate]
    {A : WaitingRegime isBlocked isImmediate → WaitingRegime isBlocked isImmediate → ℝ}
    {σ : WaitingRegime isBlocked isImmediate → ℝ} (θ : ℝ)
    (hA : ∀ w w', w ≠ w' → 0 ≤ A w w') (hσ : ∀ w, 0 ≤ σ w) (u : U) :
    MonotoneOn (fun y ↦ threeRegimeWaitingProb isBlocked isImmediate A σ θ y u) (Ici 0) := by
  by_cases hb : isBlocked u
  · simp only [hb, threeRegimeWaitingProb_of_isBlocked]; exact monotoneOn_const
  · by_cases hi : isImmediate u
    · simp only [threeRegimeWaitingProb_of_isImmediate _ _ _ _ _ _ hb hi]; exact monotoneOn_const
    · simp only [threeRegimeWaitingProb_of_waiting _ _ _ _ _ _ hb hi]
      exact monotoneOn_killedWaitingProb (fun _ ↦ θ) hA hσ ⟨u, ⟨hb, hi⟩⟩

theorem tendsto_threeRegimeWaitingProb_atTop
    {isBlocked isImmediate : U → Prop} [DecidablePred isBlocked] [DecidablePred isImmediate]
    {A : WaitingRegime isBlocked isImmediate → WaitingRegime isBlocked isImmediate → ℝ}
    {σ : WaitingRegime isBlocked isImmediate → ℝ} {θ : ℝ}
    (hA : ∀ w w', w ≠ w' → 0 ≤ A w w') (hσ : ∀ w, 0 ≤ σ w) (hθ : 0 < θ) (u : U) :
    Tendsto (fun y ↦ threeRegimeWaitingProb isBlocked isImmediate A σ θ y u) atTop
      (𝓝 (threeRegimeEventualServiceProb isBlocked isImmediate A σ θ u)) ∧
    threeRegimeEventualServiceProb isBlocked isImmediate A σ θ u =
      1 - threeRegimeEventualLossProb isBlocked isImmediate A σ θ u := by
  refine ⟨?_, ?_⟩
  · by_cases hb : isBlocked u
    · simp [hb]
    · by_cases hi : isImmediate u
      · simp [hb, hi]
      · simp only [threeRegimeWaitingProb_of_waiting _ _ _ _ _ _ hb hi,
          threeRegimeEventualServiceProb_def, hb, hi, ↓reduceDIte]
        exact tendsto_killedWaitingProb_atTop hA hσ ⟨θ, hθ, fun _ ↦ le_rfl⟩ ⟨u, ⟨hb, hi⟩⟩
  · rw [threeRegimeEventualServiceProb_def, threeRegimeEventualLossProb_def]
    split_ifs with hb hi
    · ring
    · ring
    · exact killedWaitingLimit_eq_one_sub_abandon hA hσ ⟨θ, hθ, fun _ ↦ le_rfl⟩ ⟨u, ⟨hb, hi⟩⟩

end GeneralRegime

section ChannelCompiler

/-- Zero-extension of an observable on an arrival subtype `{x : Raw // Mem x}` to raw tuples `Raw`.
-/
def extendArrival {Raw : Type*} (Mem : Raw → Prop) [DecidablePred Mem]
    (g : {x : Raw // Mem x} → ℝ) (x : Raw) : ℝ :=
  if hx : Mem x then g ⟨x, hx⟩ else 0

theorem extendArrival_def {Raw : Type*} (Mem : Raw → Prop) [DecidablePred Mem]
    (g : {x : Raw // Mem x} → ℝ) (x : Raw) :
    extendArrival Mem g x = if hx : Mem x then g ⟨x, hx⟩ else 0 := by rfl

@[simp, grind =] theorem extendArrival_coe {Raw : Type*} (Mem : Raw → Prop) [DecidablePred Mem]
    (g : {x : Raw // Mem x} → ℝ) (u : {x : Raw // Mem x}) :
    extendArrival Mem g u.1 = g u := by
  rw [extendArrival_def]; split_ifs with h
  · rfl
  · exact absurd u.2 h

theorem extendArrival_of_mem {Raw : Type*} {Mem : Raw → Prop} [DecidablePred Mem]
    (g : {x : Raw // Mem x} → ℝ) {x : Raw} (hx : Mem x) :
    extendArrival Mem g x = g ⟨x, hx⟩ := extendArrival_coe Mem g ⟨x, hx⟩

@[simp] theorem extendArrival_of_not_mem {Raw : Type*} {Mem : Raw → Prop} [DecidablePred Mem]
    (g : {x : Raw // Mem x} → ℝ) {x : Raw} (hx : ¬ Mem x) :
    extendArrival Mem g x = 0 := by simp only [extendArrival_def, hx, ↓reduceDIte]

/-- Off-diagonal transition rate matrix on `WaitingRegime isBlocked isImmediate` compiled from
indexed transition channels `(chanRate, chanNext)`. -/
def channelWaitingMatrix {Raw : Type*} [DecidableEq Raw] (Mem : Raw → Prop)
    (isBlocked isImmediate : {x : Raw // Mem x} → Prop) {M : Type*} [Fintype M]
    (chanRate : M → WaitingRegime isBlocked isImmediate → ℝ)
    (chanNext : M → WaitingRegime isBlocked isImmediate → Raw)
    (w w' : WaitingRegime isBlocked isImmediate) : ℝ :=
  ∑ m : M, if w'.1.1 = chanNext m w then chanRate m w else 0

theorem channelWaitingMatrix_def {Raw : Type*} [DecidableEq Raw] (Mem : Raw → Prop)
    (isBlocked isImmediate : {x : Raw // Mem x} → Prop) {M : Type*} [Fintype M]
    (chanRate : M → WaitingRegime isBlocked isImmediate → ℝ)
    (chanNext : M → WaitingRegime isBlocked isImmediate → Raw)
    (w w' : WaitingRegime isBlocked isImmediate) :
    channelWaitingMatrix Mem isBlocked isImmediate chanRate chanNext w w' =
      ∑ m : M, if w'.1.1 = chanNext m w then chanRate m w else 0 := by rfl

@[simp, grind =] theorem channelWaitingMatrix_apply {Raw : Type*} [DecidableEq Raw]
    (Mem : Raw → Prop) (isBlocked isImmediate : {x : Raw // Mem x} → Prop) {M : Type*} [Fintype M]
    (chanRate : M → WaitingRegime isBlocked isImmediate → ℝ)
    (chanNext : M → WaitingRegime isBlocked isImmediate → Raw)
    (w w' : WaitingRegime isBlocked isImmediate) :
    channelWaitingMatrix Mem isBlocked isImmediate chanRate chanNext w w' =
      ∑ m : M, if w'.1.1 = chanNext m w then chanRate m w else 0 := by rfl

/-- Immediate-service absorption rate on `WaitingRegime isBlocked isImmediate` compiled from those
channels whose post-transition state enters `¬ isBlocked ∧ isImmediate`. -/
def channelServiceRate {Raw : Type*} (Mem : Raw → Prop) [DecidablePred Mem]
    (isBlocked isImmediate : {x : Raw // Mem x} → Prop)
    [DecidablePred isBlocked] [DecidablePred isImmediate] {M : Type*} [Fintype M]
    (chanRate : M → WaitingRegime isBlocked isImmediate → ℝ)
    (chanNext : M → WaitingRegime isBlocked isImmediate → Raw)
    (w : WaitingRegime isBlocked isImmediate) : ℝ :=
  ∑ m : M,
    if hx : Mem (chanNext m w) then
      if ¬ isBlocked ⟨chanNext m w, hx⟩ ∧ isImmediate ⟨chanNext m w, hx⟩ then chanRate m w else 0
    else 0

theorem channelServiceRate_def {Raw : Type*} (Mem : Raw → Prop) [DecidablePred Mem]
    (isBlocked isImmediate : {x : Raw // Mem x} → Prop)
    [DecidablePred isBlocked] [DecidablePred isImmediate] {M : Type*} [Fintype M]
    (chanRate : M → WaitingRegime isBlocked isImmediate → ℝ)
    (chanNext : M → WaitingRegime isBlocked isImmediate → Raw)
    (w : WaitingRegime isBlocked isImmediate) :
    channelServiceRate Mem isBlocked isImmediate chanRate chanNext w =
      ∑ m : M, if hx : Mem (chanNext m w) then
        if ¬ isBlocked ⟨chanNext m w, hx⟩ ∧ isImmediate ⟨chanNext m w, hx⟩ then chanRate m w else 0
      else 0 := by rfl

@[simp, grind =] theorem channelServiceRate_apply {Raw : Type*} (Mem : Raw → Prop)
    [DecidablePred Mem] (isBlocked isImmediate : {x : Raw // Mem x} → Prop)
    [DecidablePred isBlocked] [DecidablePred isImmediate] {M : Type*} [Fintype M]
    (chanRate : M → WaitingRegime isBlocked isImmediate → ℝ)
    (chanNext : M → WaitingRegime isBlocked isImmediate → Raw)
    (w : WaitingRegime isBlocked isImmediate) :
    channelServiceRate Mem isBlocked isImmediate chanRate chanNext w =
      ∑ m : M, if hx : Mem (chanNext m w) then
        if ¬ isBlocked ⟨chanNext m w, hx⟩ ∧ isImmediate ⟨chanNext m w, hx⟩ then chanRate m w else 0
      else 0 := by rfl

theorem channelWaitingMatrix_nonneg {Raw : Type*} [DecidableEq Raw] {Mem : Raw → Prop}
    {isBlocked isImmediate : {x : Raw // Mem x} → Prop} {M : Type*} [Fintype M]
    {chanRate : M → WaitingRegime isBlocked isImmediate → ℝ}
    (chanNext : M → WaitingRegime isBlocked isImmediate → Raw)
    (hRate : ∀ m w, 0 ≤ chanRate m w) (w w' : WaitingRegime isBlocked isImmediate) :
    0 ≤ channelWaitingMatrix Mem isBlocked isImmediate chanRate chanNext w w' := by
  rw [channelWaitingMatrix_def]
  exact Finset.sum_nonneg fun m _ ↦ by split_ifs <;> [exact hRate m w; exact le_rfl]

theorem channelServiceRate_nonneg {Raw : Type*} {Mem : Raw → Prop} [DecidablePred Mem]
    {isBlocked isImmediate : {x : Raw // Mem x} → Prop}
    [DecidablePred isBlocked] [DecidablePred isImmediate] {M : Type*} [Fintype M]
    {chanRate : M → WaitingRegime isBlocked isImmediate → ℝ}
    (chanNext : M → WaitingRegime isBlocked isImmediate → Raw)
    (hRate : ∀ m w, 0 ≤ chanRate m w) (w : WaitingRegime isBlocked isImmediate) :
    0 ≤ channelServiceRate Mem isBlocked isImmediate chanRate chanNext w := by
  rw [channelServiceRate_def]
  exact Finset.sum_nonneg fun m _ ↦ by split_ifs <;> [exact hRate m w; exact le_rfl; exact le_rfl]

private lemma single_channel_split {Raw : Type*} [DecidableEq Raw]
    {Mem : Raw → Prop} [DecidablePred Mem] [Fintype {x : Raw // Mem x}]
    {isBlocked isImmediate : {x : Raw // Mem x} → Prop}
    [DecidablePred isBlocked] [DecidablePred isImmediate]
    (w : WaitingRegime isBlocked isImmediate) (r : ℝ) (v : Raw)
    (hv_act : r ≠ 0 → ∃ hv : Mem v, ¬ isBlocked ⟨v, hv⟩ ∧ v ≠ w.1.1) :
    (∑ w' ∈ Finset.univ.erase w, if w'.1.1 = v then r else 0) +
      (if hx : Mem v then if ¬ isBlocked ⟨v, hx⟩ ∧ isImmediate ⟨v, hx⟩ then r else 0 else 0) =
      r ∧
    ∀ {s : ℝ} {g : {x : Raw // Mem x} → ℝ},
      (∀ u, ¬ isBlocked u → isImmediate u → g u = 1 / s) →
      (if hx : Mem v then if ¬ isBlocked ⟨v, hx⟩ ∧ isImmediate ⟨v, hx⟩ then r else 0 else 0) / s +
        (∑ w' ∈ Finset.univ.erase w, (if w'.1.1 = v then r else 0) * g w'.1) =
      r * extendArrival Mem g v := by
  by_cases hr : r = 0
  · subst hr; simp
  · obtain ⟨hv, hnb, hne⟩ := hv_act hr
    by_cases hi : isImmediate ⟨v, hv⟩
    · have hno : ∀ w' : WaitingRegime isBlocked isImmediate, w'.1.1 ≠ v := fun w' heq ↦
        w'.2.2 ((Subtype.ext heq : w'.1 = ⟨v, hv⟩) ▸ hi)
      refine ⟨by simp [hno, hv, hnb, hi], fun {s g} hg ↦ ?_⟩
      simp only [hno, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero, hv, ↓reduceDIte,
        hnb, hi, not_false_eq_true, and_self]
      rw [extendArrival_of_mem g hv, hg ⟨v, hv⟩ hnb hi, div_eq_mul_one_div]
    · let w₀ : WaitingRegime isBlocked isImmediate := ⟨⟨v, hv⟩, ⟨hnb, hi⟩⟩
      have hw₀_mem : w₀ ∈ Finset.univ.erase w :=
        Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg (fun z ↦ z.1.1) h), Finset.mem_univ _⟩
      have hsingle : ∀ f : WaitingRegime isBlocked isImmediate → ℝ,
          (∑ w' ∈ Finset.univ.erase w, if w'.1.1 = v then f w' else 0) = f w₀ := fun f ↦
        (Finset.sum_eq_single w₀
          (fun w' _ hw' ↦ by
            have hval : w'.1.1 ≠ v := fun heq ↦ hw' (Subtype.ext (Subtype.ext heq))
            simp [hval])
          (fun h ↦ absurd hw₀_mem h)).trans (by simp [w₀])
      refine ⟨by rw [hsingle]; simp [hv, hi], fun {s g} _ ↦ ?_⟩
      have hmul : (∑ w' ∈ Finset.univ.erase w, (if w'.1.1 = v then r else 0) * g w'.1) =
          r * g w₀.1 := by simpa only [ite_mul, zero_mul] using hsingle (fun w' ↦ r * g w'.1)
      rw [hmul]; simp [w₀, hv, hi, extendArrival_of_mem g hv]

private lemma killedWaitingExitRate_channel {Raw : Type*} [DecidableEq Raw]
    {Mem : Raw → Prop} [DecidablePred Mem] [Fintype {x : Raw // Mem x}]
    {isBlocked isImmediate : {x : Raw // Mem x} → Prop}
    [DecidablePred isBlocked] [DecidablePred isImmediate] {M : Type*} [Fintype M]
    {chanRate : M → WaitingRegime isBlocked isImmediate → ℝ}
    {chanNext : M → WaitingRegime isBlocked isImmediate → Raw} (θ : ℝ)
    (hActive : ∀ m w, chanRate m w ≠ 0 →
      ∃ hv : Mem (chanNext m w), ¬ isBlocked ⟨chanNext m w, hv⟩ ∧ chanNext m w ≠ w.1.1)
    (w : WaitingRegime isBlocked isImmediate) :
    killedWaitingExitRate
      (channelWaitingMatrix Mem isBlocked isImmediate chanRate chanNext)
      (channelServiceRate Mem isBlocked isImmediate chanRate chanNext)
      (fun _ ↦ θ) w = (∑ m : M, chanRate m w) + θ := by
  rw [killedWaitingExitRate_def, channelServiceRate_def]
  have hcomm : (∑ w' ∈ Finset.univ.erase w,
        channelWaitingMatrix Mem isBlocked isImmediate chanRate chanNext w w') =
      ∑ m : M, ∑ w' ∈ Finset.univ.erase w, if w'.1.1 = chanNext m w then chanRate m w else 0 := by
    simp only [channelWaitingMatrix_def]; exact Finset.sum_comm
  rw [hcomm, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ (single_channel_split w _ _ (hActive m w)).1

private lemma channel_laplace_numerator_eq {Raw : Type*} [DecidableEq Raw]
    {Mem : Raw → Prop} [DecidablePred Mem] [Fintype {x : Raw // Mem x}]
    {isBlocked isImmediate : {x : Raw // Mem x} → Prop}
    [DecidablePred isBlocked] [DecidablePred isImmediate] {M : Type*} [Fintype M]
    {chanRate : M → WaitingRegime isBlocked isImmediate → ℝ}
    {chanNext : M → WaitingRegime isBlocked isImmediate → Raw}
    (hActive : ∀ m w, chanRate m w ≠ 0 →
      ∃ hv : Mem (chanNext m w), ¬ isBlocked ⟨chanNext m w, hv⟩ ∧ chanNext m w ≠ w.1.1)
    {s : ℝ} {g : {x : Raw // Mem x} → ℝ}
    (hg : ∀ u, ¬ isBlocked u → isImmediate u → g u = 1 / s)
    (w : WaitingRegime isBlocked isImmediate) :
    channelServiceRate Mem isBlocked isImmediate chanRate chanNext w / s +
      (∑ w' ∈ Finset.univ.erase w,
        channelWaitingMatrix Mem isBlocked isImmediate chanRate chanNext w w' * g w'.1) =
      ∑ m : M, chanRate m w * extendArrival Mem g (chanNext m w) := by
  rw [channelServiceRate_def, Finset.sum_div]
  have hcomm : (∑ w' ∈ Finset.univ.erase w,
        channelWaitingMatrix Mem isBlocked isImmediate chanRate chanNext w w' * g w'.1) =
      ∑ m : M, ∑ w' ∈ Finset.univ.erase w,
        (if w'.1.1 = chanNext m w then chanRate m w else 0) * g w'.1 := by
    simp only [channelWaitingMatrix_def, Finset.sum_mul]; exact Finset.sum_comm
  rw [hcomm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ (single_channel_split w _ _ (hActive m w)).2 hg

/-- Piecewise rational Laplace equation for any channel-compiled three-regime waiting chain. -/
theorem channelThreeRegimeLaplace_of_waiting {Raw : Type*} [DecidableEq Raw]
    {Mem : Raw → Prop} [DecidablePred Mem] [Fintype {x : Raw // Mem x}]
    {isBlocked isImmediate : {x : Raw // Mem x} → Prop}
    [DecidablePred isBlocked] [DecidablePred isImmediate] {M : Type*} [Fintype M]
    {chanRate : M → WaitingRegime isBlocked isImmediate → ℝ}
    {chanNext : M → WaitingRegime isBlocked isImmediate → Raw}
    {θ : ℝ} (hRate : ∀ m w, 0 ≤ chanRate m w) (hθ : 0 ≤ θ)
    (hActive : ∀ m w, chanRate m w ≠ 0 →
      ∃ hv : Mem (chanNext m w), ¬ isBlocked ⟨chanNext m w, hv⟩ ∧ chanNext m w ≠ w.1.1)
    {s : ℝ} (hs : 0 < s) {u : {x : Raw // Mem x}}
    (hb : ¬ isBlocked u) (hi : ¬ isImmediate u) :
    let A := channelWaitingMatrix Mem isBlocked isImmediate chanRate chanNext
    let σ := channelServiceRate Mem isBlocked isImmediate chanRate chanNext
    let w : WaitingRegime isBlocked isImmediate := ⟨u, ⟨hb, hi⟩⟩
    threeRegimeWaitingLaplace isBlocked isImmediate A σ θ s u =
      (∑ m : M, chanRate m w *
        extendArrival Mem (threeRegimeWaitingLaplace isBlocked isImmediate A σ θ s)
          (chanNext m w)) /
        ((∑ m : M, chanRate m w) + θ + s) := by
  intro A σ w
  have hA : ∀ a b, a ≠ b → 0 ≤ A a b := fun a b _ ↦
    channelWaitingMatrix_nonneg chanNext hRate a b
  have hσ : ∀ a, 0 ≤ σ a := channelServiceRate_nonneg chanNext hRate
  rw [threeRegimeWaitingLaplace_of_waiting isBlocked isImmediate A σ θ s hb hi,
    killedWaitingLaplace_eq_div hA hσ (fun _ ↦ hθ) hs w,
    killedWaitingExitRate_channel θ hActive w]
  congr 1
  have hsum_congr :
      (∑ w' ∈ Finset.univ.erase w, A w w' * killedWaitingLaplace A σ (fun _ ↦ θ) s w') =
      ∑ w' ∈ Finset.univ.erase w,
        A w w' * threeRegimeWaitingLaplace isBlocked isImmediate A σ θ s w'.1 :=
    Finset.sum_congr rfl fun w' _ ↦ by
      rw [threeRegimeWaitingLaplace_of_waiting isBlocked isImmediate A σ θ s w'.2.1 w'.2.2]
  rw [hsum_congr]
  have himm : ∀ v, ¬ isBlocked v → isImmediate v →
      threeRegimeWaitingLaplace isBlocked isImmediate A σ θ s v = 1 / s :=
    fun v hvb hvi ↦
      threeRegimeWaitingLaplace_of_isImmediate isBlocked isImmediate A σ θ hs hvb hvi
  exact channel_laplace_numerator_eq hActive himm w

/-- Uniqueness of the three-regime rational Laplace system for `0 < s`. -/
theorem eq_channelThreeRegimeLaplace_of_piecewise {Raw : Type*} [DecidableEq Raw]
    {Mem : Raw → Prop} [DecidablePred Mem] [Fintype {x : Raw // Mem x}]
    {isBlocked isImmediate : {x : Raw // Mem x} → Prop}
    [DecidablePred isBlocked] [DecidablePred isImmediate] {M : Type*} [Fintype M]
    {chanRate : M → WaitingRegime isBlocked isImmediate → ℝ}
    {chanNext : M → WaitingRegime isBlocked isImmediate → Raw}
    {θ : ℝ} (hRate : ∀ m w, 0 ≤ chanRate m w) (hθ : 0 ≤ θ)
    (hActive : ∀ m w, chanRate m w ≠ 0 →
      ∃ hv : Mem (chanNext m w), ¬ isBlocked ⟨chanNext m w, hv⟩ ∧ chanNext m w ≠ w.1.1)
    {s : ℝ} (hs : 0 < s) {g : {x : Raw // Mem x} → ℝ}
    (hBlocked : ∀ u, isBlocked u → g u = 0)
    (hImmediate : ∀ u, ¬ isBlocked u → isImmediate u → g u = 1 / s)
    (hWaiting : ∀ (u : {x : Raw // Mem x}) (hb : ¬ isBlocked u) (hi : ¬ isImmediate u),
      let w : WaitingRegime isBlocked isImmediate := ⟨u, ⟨hb, hi⟩⟩
      g u = (∑ m : M, chanRate m w * extendArrival Mem g (chanNext m w)) /
        ((∑ m : M, chanRate m w) + θ + s)) :
    g = threeRegimeWaitingLaplace isBlocked isImmediate
      (channelWaitingMatrix Mem isBlocked isImmediate chanRate chanNext)
      (channelServiceRate Mem isBlocked isImmediate chanRate chanNext) θ s := by
  set A := channelWaitingMatrix Mem isBlocked isImmediate chanRate chanNext
  set σ := channelServiceRate Mem isBlocked isImmediate chanRate chanNext
  have hA : ∀ a b, a ≠ b → 0 ≤ A a b := fun a b _ ↦
    channelWaitingMatrix_nonneg chanNext hRate a b
  have hσ : ∀ a, 0 ≤ σ a := channelServiceRate_nonneg chanNext hRate
  have hf : (fun w : WaitingRegime isBlocked isImmediate ↦ g w.1) =
      killedWaitingLaplace A σ (fun _ ↦ θ) s :=
    eq_killedWaitingLaplace_of_eq_div hA hσ (fun _ ↦ hθ) hs fun w ↦ by
      rw [killedWaitingExitRate_channel θ hActive w,
        channel_laplace_numerator_eq hActive hImmediate w]
      exact hWaiting w.1 w.2.1 w.2.2
  ext u
  by_cases hb : isBlocked u
  · rw [hBlocked u hb, threeRegimeWaitingLaplace_of_isBlocked _ _ _ _ _ _ hb]
  · by_cases hi : isImmediate u
    · rw [hImmediate u hb hi, threeRegimeWaitingLaplace_of_isImmediate _ _ _ _ _ hs hb hi]
    · rw [threeRegimeWaitingLaplace_of_waiting _ _ _ _ _ _ hb hi]
      exact congr_fun hf ⟨u, ⟨hb, hi⟩⟩

end ChannelCompiler

/-! ### 2. Level-4 tagged caller waiting-time distribution and Laplace equations -/

/-- Arrival state `(c₁, d)` observed by an arriving level-4 tagged caller. -/
@[ext] structure Level4ArrivalState where
  /-- Overflow callers `c₁` from level 3 currently served at level 4. -/
  c₁ : ℕ
  /-- Level-4 callers `d` ahead of the tagged caller. -/
  d : ℕ
  deriving DecidableEq

/-- Membership predicate `c₁ + d ≤ ℓ ∧ c₁ ≤ k₄ - Θ₄` for the level-4 tagged-caller arrival space.
-/
def MemLevel4Space (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level4ArrivalState) : Prop :=
  u.c₁ + u.d ≤ P.ℓ ∧ u.c₁ ≤ P.k₄ - Θ.Θ₄

theorem memLevel4Space_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level4ArrivalState) :
    MemLevel4Space P Θ u ↔ u.c₁ + u.d ≤ P.ℓ ∧ u.c₁ ≤ P.k₄ - Θ.Θ₄ := by rfl

@[simp, grind =] theorem memLevel4Space_iff (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level4ArrivalState) :
    MemLevel4Space P Θ u ↔ u.c₁ + u.d ≤ P.ℓ ∧ u.c₁ ≤ P.k₄ - Θ.Θ₄ := by rfl

instance instDecidablePredMemLevel4Space (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    DecidablePred (MemLevel4Space P Θ) :=
  fun u ↦ decidable_of_iff _ (memLevel4Space_iff P Θ u).symm

/-- Subtype of valid arrival states observed by a level-4 tagged caller. -/
abbrev Level4Space (P : FourLevelCallCentre) (Θ : FourLevelThresholds) : Type :=
  {u : Level4ArrivalState // MemLevel4Space P Θ u}

instance instInhabitedLevel4Space (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    Inhabited (Level4Space P Θ) := ⟨⟨⟨0, 0⟩, by simp⟩⟩

/-- Finite set of all arrival states in `Level4ArrivalState` satisfying `MemLevel4Space P Θ`. -/
def level4StateFinset (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    Finset Level4ArrivalState :=
  ((Finset.Iic P.ℓ ×ˢ Finset.Iic P.ℓ).map
    ⟨fun x ↦ ⟨x.1, x.2⟩, by rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; cases h; rfl⟩).filter (MemLevel4Space P Θ)

@[simp, grind =] theorem mem_level4StateFinset (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (u : Level4ArrivalState) :
    u ∈ level4StateFinset P Θ ↔ MemLevel4Space P Θ u := by
  simp only [level4StateFinset, Finset.mem_filter, Finset.mem_map, Finset.mem_product,
    Finset.mem_Iic]
  refine ⟨fun h ↦ h.2, fun hu ↦ ⟨⟨⟨u.c₁, u.d⟩, ?_, by cases u; rfl⟩, hu⟩⟩
  rcases hu with ⟨hℓ, _⟩; omega

instance instFintypeLevel4Space (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    Fintype (Level4Space P Θ) :=
  ⟨(level4StateFinset P Θ).attach.map
      ⟨fun x ↦ (⟨x.1, (mem_level4StateFinset P Θ x.1).mp x.2⟩ : Level4Space P Θ), by
        intro x y h
        exact Subtype.ext (congrArg (Subtype.val : Level4Space P Θ → Level4ArrivalState) h)⟩,
    fun x ↦ Finset.mem_map.mpr
      ⟨⟨x.1, (mem_level4StateFinset P Θ x.1).mpr x.2⟩, Finset.mem_attach _ _,
        Subtype.ext rfl⟩⟩

/-- Projection `s ↦ (s.c₁, s.d)` from the full four-level state space to `Level4Space P Θ`. -/
def projLevel4 {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (s : FourLevelSpace P Θ) : Level4Space P Θ :=
  ⟨⟨s.1.c₁, s.1.d⟩, by
    have hs := s.2
    rw [memFourLevelSpace_iff, FourLevelState.totalCallers_apply] at hs
    rw [memLevel4Space_iff]; dsimp only; omega⟩

theorem projLevel4_def {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (s : FourLevelSpace P Θ) : (projLevel4 s).1 = ⟨s.1.c₁, s.1.d⟩ := by rfl

@[simp, grind =] theorem coe_projLevel4 {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (s : FourLevelSpace P Θ) : (projLevel4 s : Level4ArrivalState) = ⟨s.1.c₁, s.1.d⟩ := by rfl

/-- Zero-extension of `g : Level4Space P Θ → ℝ` to `Level4ArrivalState`. -/
def extendLevel4 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (g : Level4Space P Θ → ℝ) (u : Level4ArrivalState) : ℝ :=
  extendArrival (MemLevel4Space P Θ) g u

theorem extendLevel4_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (g : Level4Space P Θ → ℝ) (u : Level4ArrivalState) :
    extendLevel4 P Θ g u = extendArrival (MemLevel4Space P Θ) g u := by rfl

@[simp, grind =] theorem extendLevel4_coe (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (g : Level4Space P Θ → ℝ) (u : Level4Space P Θ) :
    extendLevel4 P Θ g u.1 = g u := extendArrival_coe (MemLevel4Space P Θ) g u

/-- Blocking condition `c₁ + d = ℓ` for an arriving level-4 tagged caller. -/
def isBlocked4 (P : FourLevelCallCentre) (u : Level4ArrivalState) : Prop := u.c₁ + u.d = P.ℓ
theorem isBlocked4_def (P : FourLevelCallCentre) (u : Level4ArrivalState) :
    isBlocked4 P u ↔ u.c₁ + u.d = P.ℓ := by rfl
@[simp, grind =] theorem isBlocked4_iff (P : FourLevelCallCentre) (u : Level4ArrivalState) :
    isBlocked4 P u ↔ u.c₁ + u.d = P.ℓ := by rfl
instance instDecidablePredIsBlocked4 (P : FourLevelCallCentre) : DecidablePred (isBlocked4 P) :=
  fun u ↦ decidable_of_iff _ (isBlocked4_iff P u).symm

/-- Immediate-service condition `d < k₄ - c₁` for an arriving level-4 tagged caller. -/
def isImmediate4 (P : FourLevelCallCentre) (u : Level4ArrivalState) : Prop := u.d < P.k₄ - u.c₁
theorem isImmediate4_def (P : FourLevelCallCentre) (u : Level4ArrivalState) :
    isImmediate4 P u ↔ u.d < P.k₄ - u.c₁ := by rfl
@[simp, grind =] theorem isImmediate4_iff (P : FourLevelCallCentre) (u : Level4ArrivalState) :
    isImmediate4 P u ↔ u.d < P.k₄ - u.c₁ := by rfl
instance instDecidablePredIsImmediate4 (P : FourLevelCallCentre) :
    DecidablePred (isImmediate4 P) :=
  fun u ↦ decidable_of_iff _ (isImmediate4_iff P u).symm

/-- Transition channel rates for a queued level-4 tagged caller (`Fin 2`). -/
def level4ChanRate (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    Fin 2 → WaitingRegime (fun u : Level4Space P Θ ↦ isBlocked4 P u.1)
      (fun u : Level4Space P Θ ↦ isImmediate4 P u.1) → ℝ
  | 0, w => (w.1.1.c₁ : ℝ) * P.μ₃'
  | 1, w => ((P.k₄ - w.1.1.c₁ : ℕ) : ℝ) * P.μ₄ +
      ((w.1.1.d - (P.k₄ - w.1.1.c₁) : ℕ) : ℝ) * P.θ₄

/-- Post-transition raw states for a queued level-4 tagged caller (`Fin 2`). -/
def level4ChanNext (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    Fin 2 → WaitingRegime (fun u : Level4Space P Θ ↦ isBlocked4 P u.1)
      (fun u : Level4Space P Θ ↦ isImmediate4 P u.1) → Level4ArrivalState
  | 0, w => ⟨w.1.1.c₁ - 1, w.1.1.d⟩
  | 1, w => ⟨w.1.1.c₁, w.1.1.d - 1⟩

private lemma level4ChanRate_nonneg {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) (m : Fin 2)
    (w : WaitingRegime (fun u : Level4Space P Θ ↦ isBlocked4 P u.1)
      (fun u : Level4Space P Θ ↦ isImmediate4 P u.1)) :
    0 ≤ level4ChanRate P Θ m w := by
  obtain ⟨_, _, _, _, _, _, _, hm4, _, _, hm3', _, _, _, ht4⟩ := nonneg_params_unpack hP
  fin_cases m <;> dsimp [level4ChanRate] <;> positivity

private lemma level4Chan_active (P : FourLevelCallCentre) (Θ : FourLevelThresholds) (m : Fin 2)
    (w : WaitingRegime (fun u : Level4Space P Θ ↦ isBlocked4 P u.1)
      (fun u : Level4Space P Θ ↦ isImmediate4 P u.1))
    (hr : level4ChanRate P Θ m w ≠ 0) :
    ∃ _ : MemLevel4Space P Θ (level4ChanNext P Θ m w),
      ¬ isBlocked4 P (level4ChanNext P Θ m w) ∧ level4ChanNext P Θ m w ≠ w.1.1 := by
  have hmem : MemLevel4Space P Θ w.1.1 := w.1.2
  have hnb : ¬ isBlocked4 P w.1.1 := w.2.1
  have hni : ¬ isImmediate4 P w.1.1 := w.2.2
  rw [memLevel4Space_iff] at hmem; rw [isBlocked4_iff] at hnb; rw [isImmediate4_iff] at hni
  fin_cases m
  · have hc₁ : 0 < w.1.1.c₁ := nat_mul_ne_zero_pos hr
    refine ⟨by rw [memLevel4Space_iff]; dsimp [level4ChanNext]; omega,
      by rw [isBlocked4_iff]; dsimp [level4ChanNext]; omega, fun heq ↦ ?_⟩
    have h1 := congrArg Level4ArrivalState.c₁ heq; dsimp [level4ChanNext] at h1; omega
  · have hd : 0 < w.1.1.d := by
      rcases Nat.eq_zero_or_pos w.1.1.d with hd0 | hdp
      · dsimp [level4ChanRate] at hr
        have hk0 : P.k₄ - w.1.1.c₁ = 0 := by omega
        simp [hd0, hk0] at hr
      · exact hdp
    refine ⟨by rw [memLevel4Space_iff]; dsimp [level4ChanNext]; omega,
      by rw [isBlocked4_iff]; dsimp [level4ChanNext]; omega, fun heq ↦ ?_⟩
    have h1 := congrArg Level4ArrivalState.d heq; dsimp [level4ChanNext] at h1; omega

/-- Conditional probability `Ξ⁴` that an arriving level-4 tagged caller enters service within `y`
time units given arrival state `u ∈ Level4Space P Θ`. -/
noncomputable def taggedWaitingProb4 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (y : ℝ) (u : Level4Space P Θ) : ℝ :=
  threeRegimeWaitingProb (fun v : Level4Space P Θ ↦ isBlocked4 P v.1)
    (fun v : Level4Space P Θ ↦ isImmediate4 P v.1)
    (channelWaitingMatrix (MemLevel4Space P Θ) _ _ (level4ChanRate P Θ) (level4ChanNext P Θ))
    (channelServiceRate (MemLevel4Space P Θ) _ _ (level4ChanRate P Θ) (level4ChanNext P Θ))
    P.θ₄ y u

theorem taggedWaitingProb4_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (y : ℝ) (u : Level4Space P Θ) :
    taggedWaitingProb4 P Θ y u =
      threeRegimeWaitingProb (fun v : Level4Space P Θ ↦ isBlocked4 P v.1)
        (fun v : Level4Space P Θ ↦ isImmediate4 P v.1)
        (channelWaitingMatrix (MemLevel4Space P Θ) _ _ (level4ChanRate P Θ) (level4ChanNext P Θ))
        (channelServiceRate (MemLevel4Space P Θ) _ _ (level4ChanRate P Θ) (level4ChanNext P Θ))
        P.θ₄ y u := by rfl

@[grind =] theorem taggedWaitingProb4_of_isBlocked (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (y : ℝ) {u : Level4Space P Θ} (hb : isBlocked4 P u.1) :
    taggedWaitingProb4 P Θ y u = 0 := threeRegimeWaitingProb_of_isBlocked _ _ _ _ _ _ hb

@[grind =] theorem taggedWaitingProb4_of_isImmediate (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (y : ℝ) {u : Level4Space P Θ}
    (hb : ¬ isBlocked4 P u.1) (hi : isImmediate4 P u.1) :
    taggedWaitingProb4 P Θ y u = 1 := threeRegimeWaitingProb_of_isImmediate _ _ _ _ _ _ hb hi

/-- Unilateral real Laplace transform `Ξ̃⁴` of `y ↦ taggedWaitingProb4 P Θ y u`. -/
noncomputable def taggedWaitingLaplace4 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (s : ℝ) (u : Level4Space P Θ) : ℝ :=
  LaplaceTransform.realLaplaceTransform (fun y ↦ taggedWaitingProb4 P Θ y u) s

theorem taggedWaitingLaplace4_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (s : ℝ) (u : Level4Space P Θ) :
    taggedWaitingLaplace4 P Θ s u =
      LaplaceTransform.realLaplaceTransform (fun y ↦ taggedWaitingProb4 P Θ y u) s := by rfl

@[grind =] theorem taggedWaitingLaplace4_of_isBlocked (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (s : ℝ) {u : Level4Space P Θ} (hb : isBlocked4 P u.1) :
    taggedWaitingLaplace4 P Θ s u = 0 := threeRegimeWaitingLaplace_of_isBlocked _ _ _ _ _ _ hb

theorem taggedWaitingLaplace4_of_isImmediate (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    {s : ℝ} (hs : 0 < s) {u : Level4Space P Θ}
    (hb : ¬ isBlocked4 P u.1) (hi : isImmediate4 P u.1) :
    taggedWaitingLaplace4 P Θ s u = 1 / s :=
  threeRegimeWaitingLaplace_of_isImmediate _ _ _ _ _ hs hb hi

/-- Eventual service probability `lim_{y → ∞} Ξ⁴(Θ, y)` for a level-4 tagged caller. -/
noncomputable def taggedEventualServiceProb4 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level4Space P Θ) : ℝ :=
  threeRegimeEventualServiceProb (fun v : Level4Space P Θ ↦ isBlocked4 P v.1)
    (fun v : Level4Space P Θ ↦ isImmediate4 P v.1)
    (channelWaitingMatrix (MemLevel4Space P Θ) _ _ (level4ChanRate P Θ) (level4ChanNext P Θ))
    (channelServiceRate (MemLevel4Space P Θ) _ _ (level4ChanRate P Θ) (level4ChanNext P Θ)) P.θ₄ u

theorem taggedEventualServiceProb4_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level4Space P Θ) :
    taggedEventualServiceProb4 P Θ u =
      threeRegimeEventualServiceProb (fun v : Level4Space P Θ ↦ isBlocked4 P v.1)
        (fun v : Level4Space P Θ ↦ isImmediate4 P v.1)
        (channelWaitingMatrix (MemLevel4Space P Θ) _ _ (level4ChanRate P Θ) (level4ChanNext P Θ))
        (channelServiceRate (MemLevel4Space P Θ) _ _ (level4ChanRate P Θ) (level4ChanNext P Θ))
        P.θ₄ u := by rfl

/-- Eventual loss-or-abandonment probability for a level-4 tagged caller. -/
noncomputable def taggedEventualLossProb4 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level4Space P Θ) : ℝ :=
  threeRegimeEventualLossProb (fun v : Level4Space P Θ ↦ isBlocked4 P v.1)
    (fun v : Level4Space P Θ ↦ isImmediate4 P v.1)
    (channelWaitingMatrix (MemLevel4Space P Θ) _ _ (level4ChanRate P Θ) (level4ChanNext P Θ))
    (channelServiceRate (MemLevel4Space P Θ) _ _ (level4ChanRate P Θ) (level4ChanNext P Θ)) P.θ₄ u

theorem taggedEventualLossProb4_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level4Space P Θ) :
    taggedEventualLossProb4 P Θ u =
      threeRegimeEventualLossProb (fun v : Level4Space P Θ ↦ isBlocked4 P v.1)
        (fun v : Level4Space P Θ ↦ isImmediate4 P v.1)
        (channelWaitingMatrix (MemLevel4Space P Θ) _ _ (level4ChanRate P Θ) (level4ChanNext P Θ))
        (channelServiceRate (MemLevel4Space P Θ) _ _ (level4ChanRate P Θ) (level4ChanNext P Θ))
        P.θ₄ u := by rfl

theorem taggedWaitingProb4_bounds {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {y : ℝ} (hy : 0 ≤ y) (u : Level4Space P Θ) :
    0 ≤ taggedWaitingProb4 P Θ y u ∧ taggedWaitingProb4 P Θ y u ≤ 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hθ₄⟩ := nonneg_params_unpack hP
  have hRate := level4ChanRate_nonneg hP Θ
  exact threeRegimeWaitingProb_bounds (fun a b _ ↦ channelWaitingMatrix_nonneg _ hRate a b)
    (channelServiceRate_nonneg _ hRate) hθ₄ hy u

theorem monotoneOn_taggedWaitingProb4 {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) (u : Level4Space P Θ) :
    MonotoneOn (fun y ↦ taggedWaitingProb4 P Θ y u) (Ici 0) :=
  monotoneOn_threeRegimeWaitingProb P.θ₄
    (fun a b _ ↦ channelWaitingMatrix_nonneg _ (level4ChanRate_nonneg hP Θ) a b)
    (channelServiceRate_nonneg _ (level4ChanRate_nonneg hP Θ)) u

theorem tendsto_taggedWaitingProb4_atTop {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (hθ₄ : 0 < P.θ₄) (Θ : FourLevelThresholds)
    (u : Level4Space P Θ) :
    Tendsto (fun y ↦ taggedWaitingProb4 P Θ y u) atTop
      (𝓝 (taggedEventualServiceProb4 P Θ u)) ∧
    taggedEventualServiceProb4 P Θ u = 1 - taggedEventualLossProb4 P Θ u :=
  tendsto_threeRegimeWaitingProb_atTop
    (fun a b _ ↦ channelWaitingMatrix_nonneg _ (level4ChanRate_nonneg hP Θ) a b)
    (channelServiceRate_nonneg _ (level4ChanRate_nonneg hP Θ)) hθ₄ u

/-- Complete piecewise rational Laplace characterization of `taggedWaitingLaplace4` for `0 < s`. -/
theorem taggedWaitingLaplace4_eq {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {s : ℝ} (hs : 0 < s) (u : Level4Space P Θ) :
    taggedWaitingLaplace4 P Θ s u =
      if u.1.c₁ + u.1.d = P.ℓ then 0
      else if u.1.d < P.k₄ - u.1.c₁ then 1 / s
      else
        ((u.1.c₁ : ℝ) * P.μ₃' *
            extendLevel4 P Θ (taggedWaitingLaplace4 P Θ s) ⟨u.1.c₁ - 1, u.1.d⟩ +
          (((P.k₄ - u.1.c₁ : ℕ) : ℝ) * P.μ₄ +
            ((u.1.d - (P.k₄ - u.1.c₁) : ℕ) : ℝ) * P.θ₄) *
            extendLevel4 P Θ (taggedWaitingLaplace4 P Θ s) ⟨u.1.c₁, u.1.d - 1⟩) /
        ((u.1.c₁ : ℝ) * P.μ₃' + ((P.k₄ - u.1.c₁ : ℕ) : ℝ) * P.μ₄ +
          ((u.1.d + 1 - (P.k₄ - u.1.c₁) : ℕ) : ℝ) * P.θ₄ + s) := by
  split_ifs with hbe hie
  · exact taggedWaitingLaplace4_of_isBlocked P Θ s ((isBlocked4_iff P u.1).mpr hbe)
  · exact taggedWaitingLaplace4_of_isImmediate P Θ hs
      (fun h ↦ hbe ((isBlocked4_iff P u.1).mp h)) ((isImmediate4_iff P u.1).mpr hie)
  · have hb : ¬ isBlocked4 P u.1 := fun h ↦ hbe ((isBlocked4_iff P u.1).mp h)
    have hi : ¬ isImmediate4 P u.1 := fun h ↦ hie ((isImmediate4_iff P u.1).mp h)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hθ₄⟩ := nonneg_params_unpack hP
    have hwait := channelThreeRegimeLaplace_of_waiting (level4ChanRate_nonneg hP Θ) hθ₄
      (level4Chan_active P Θ) hs hb hi
    change threeRegimeWaitingLaplace _ _ _ _ P.θ₄ s u = _
    rw [hwait]
    have hd_sub : (u.1.d - (P.k₄ - u.1.c₁) : ℕ) + 1 = u.1.d + 1 - (P.k₄ - u.1.c₁) := by omega
    have hd_cast : (((u.1.d + 1 - (P.k₄ - u.1.c₁) : ℕ) : ℝ)) =
        ((u.1.d - (P.k₄ - u.1.c₁) : ℕ) : ℝ) + 1 := by exact_mod_cast hd_sub.symm
    simp only [Fin.sum_univ_two, level4ChanRate, level4ChanNext, extendLevel4_def, hd_cast]
    congr 1; ring

/-- Uniqueness of the level-4 piecewise rational Laplace system for `0 < s`. -/
theorem eq_taggedWaitingLaplace4_of_piecewise {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {s : ℝ} (hs : 0 < s)
    {g : Level4Space P Θ → ℝ}
    (hg : ∀ u : Level4Space P Θ, g u =
      if u.1.c₁ + u.1.d = P.ℓ then 0
      else if u.1.d < P.k₄ - u.1.c₁ then 1 / s
      else
        ((u.1.c₁ : ℝ) * P.μ₃' * extendLevel4 P Θ g ⟨u.1.c₁ - 1, u.1.d⟩ +
          (((P.k₄ - u.1.c₁ : ℕ) : ℝ) * P.μ₄ +
            ((u.1.d - (P.k₄ - u.1.c₁) : ℕ) : ℝ) * P.θ₄) *
            extendLevel4 P Θ g ⟨u.1.c₁, u.1.d - 1⟩) /
        ((u.1.c₁ : ℝ) * P.μ₃' + ((P.k₄ - u.1.c₁ : ℕ) : ℝ) * P.μ₄ +
          ((u.1.d + 1 - (P.k₄ - u.1.c₁) : ℕ) : ℝ) * P.θ₄ + s)) :
    g = taggedWaitingLaplace4 P Θ s := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hθ₄⟩ := nonneg_params_unpack hP
  refine eq_channelThreeRegimeLaplace_of_piecewise (level4ChanRate_nonneg hP Θ) hθ₄
    (level4Chan_active P Θ) hs
    (fun u hb ↦ by
      rw [hg u]
      have hbe : u.1.c₁ + u.1.d = P.ℓ := (isBlocked4_iff P u.1).mp hb
      simp [hbe])
    (fun u hb hi ↦ by
      rw [hg u]
      have hbe : u.1.c₁ + u.1.d ≠ P.ℓ := fun h ↦ hb ((isBlocked4_iff P u.1).mpr h)
      have hie : u.1.d < P.k₄ - u.1.c₁ := (isImmediate4_iff P u.1).mp hi
      simp [hbe, hie])
    (fun u hb hi ↦ ?_)
  intro w
  have hbe : u.1.c₁ + u.1.d ≠ P.ℓ := fun h ↦ hb ((isBlocked4_iff P u.1).mpr h)
  have hie : ¬ u.1.d < P.k₄ - u.1.c₁ := fun h ↦ hi ((isImmediate4_iff P u.1).mpr h)
  have hd_sub : (u.1.d - (P.k₄ - u.1.c₁) : ℕ) + 1 = u.1.d + 1 - (P.k₄ - u.1.c₁) := by omega
  have hd_cast : (((u.1.d + 1 - (P.k₄ - u.1.c₁) : ℕ) : ℝ)) =
      ((u.1.d - (P.k₄ - u.1.c₁) : ℕ) : ℝ) + 1 := by exact_mod_cast hd_sub.symm
  rw [hg u]; simp only [hbe, hie, ↓reduceIte, Fin.sum_univ_two, level4ChanRate, level4ChanNext,
    extendLevel4_def, hd_cast]
  congr 1; ring

/-! ### 3. Level-3 tagged caller waiting-time distribution, Laplace system, and boundary erratum -/

/-- Arrival state `(b₁, c, c₁, d)` observed by an arriving level-3 tagged caller. -/
@[ext] structure Level3ArrivalState where
  /-- Overflow level-2 callers `b₁` currently served at level 3. -/
  b₁ : ℕ
  /-- Level-3 callers `c` ahead of the tagged caller. -/
  c : ℕ
  /-- Overflow level-3 callers `c₁` currently served at level 4. -/
  c₁ : ℕ
  /-- Total level-4 callers `d` in the system. -/
  d : ℕ
  deriving DecidableEq

/-- Membership predicate for the level-3 tagged-caller arrival state space under `Θ`. -/
def MemLevel3Space (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level3ArrivalState) : Prop :=
  u.b₁ + u.c + u.d ≤ P.ℓ ∧
  u.b₁ ≤ P.k₃ - Θ.Θ₃ ∧
  u.c₁ ≤ min (P.k₄ - Θ.Θ₄) u.c ∧
  ¬ (P.k₃ - u.b₁ < u.c - u.c₁ ∧ u.d + Θ.Θ₄ + u.c₁ < P.k₄)

theorem memLevel3Space_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level3ArrivalState) :
    MemLevel3Space P Θ u ↔
      u.b₁ + u.c + u.d ≤ P.ℓ ∧ u.b₁ ≤ P.k₃ - Θ.Θ₃ ∧ u.c₁ ≤ min (P.k₄ - Θ.Θ₄) u.c ∧
      ¬ (P.k₃ - u.b₁ < u.c - u.c₁ ∧ u.d + Θ.Θ₄ + u.c₁ < P.k₄) := by rfl

@[simp, grind =] theorem memLevel3Space_iff (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level3ArrivalState) :
    MemLevel3Space P Θ u ↔
      u.b₁ + u.c + u.d ≤ P.ℓ ∧ u.b₁ ≤ P.k₃ - Θ.Θ₃ ∧ u.c₁ ≤ min (P.k₄ - Θ.Θ₄) u.c ∧
      ¬ (P.k₃ - u.b₁ < u.c - u.c₁ ∧ u.d + Θ.Θ₄ + u.c₁ < P.k₄) := by rfl

instance instDecidablePredMemLevel3Space (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    DecidablePred (MemLevel3Space P Θ) :=
  fun u ↦ decidable_of_iff _ (memLevel3Space_iff P Θ u).symm

/-- Exact `ℤ` indicator-minimum characterization of `MemLevel3Space`. -/
theorem memLevel3Space_iff_int_bounds (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (hΘ : IsAdmissibleThresholds P Θ) (u : Level3ArrivalState) :
    MemLevel3Space P Θ u ↔
      u.b₁ + u.c + u.d ≤ P.ℓ ∧ u.b₁ ≤ P.k₃ - Θ.Θ₃ ∧ u.c₁ ≤ min (P.k₄ - Θ.Θ₄) u.c ∧
      (if (P.k₃ : ℤ) - u.b₁ < u.c ∧ (u.d : ℤ) < (P.k₄ : ℤ) - Θ.Θ₄ then
        min ((u.c : ℤ) - (P.k₃ - u.b₁)) ((P.k₄ : ℤ) - u.d - Θ.Θ₄) else 0) ≤ u.c₁ := by
  rw [isAdmissibleThresholds_iff] at hΘ; rw [memLevel3Space_iff]
  exact ⟨fun ⟨hℓ, hb₁, hc₁, hn⟩ ↦ ⟨hℓ, hb₁, hc₁, by split_ifs <;> omega⟩,
    fun ⟨hℓ, hb₁, hc₁, hi⟩ ↦ ⟨hℓ, hb₁, hc₁, by split_ifs at hi <;> omega⟩⟩

/-- Subtype of valid arrival states observed by a level-3 tagged caller. -/
abbrev Level3Space (P : FourLevelCallCentre) (Θ : FourLevelThresholds) : Type :=
  {u : Level3ArrivalState // MemLevel3Space P Θ u}

instance instInhabitedLevel3Space (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    Inhabited (Level3Space P Θ) := ⟨⟨⟨0, 0, 0, 0⟩, by simp⟩⟩

/-- Finite set of all arrival states in `Level3ArrivalState` satisfying `MemLevel3Space P Θ`. -/
def level3StateFinset (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    Finset Level3ArrivalState :=
  let r := Finset.Iic P.ℓ
  ((((r ×ˢ r) ×ˢ r) ×ˢ r).map
    ⟨fun x ↦ ⟨x.1.1.1, x.1.1.2, x.1.2, x.2⟩, by
      rintro ⟨⟨⟨a₁, b₁⟩, c₁⟩, d₁⟩ ⟨⟨⟨a₂, b₂⟩, c₂⟩, d₂⟩ h; cases h; rfl⟩).filter (MemLevel3Space P Θ)

@[simp, grind =] theorem mem_level3StateFinset (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (u : Level3ArrivalState) :
    u ∈ level3StateFinset P Θ ↔ MemLevel3Space P Θ u := by
  simp only [level3StateFinset, Finset.mem_filter, Finset.mem_map, Finset.mem_product,
    Finset.mem_Iic]
  refine ⟨fun h ↦ h.2, fun hu ↦ ⟨⟨⟨⟨⟨u.b₁, u.c⟩, u.c₁⟩, u.d⟩, ?_, by cases u; rfl⟩, hu⟩⟩
  obtain ⟨hℓ, _, hc₁, _⟩ := (memLevel3Space_iff P Θ u).mp hu
  dsimp only; refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩

instance instFintypeLevel3Space (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    Fintype (Level3Space P Θ) :=
  ⟨(level3StateFinset P Θ).attach.map
      ⟨fun x ↦ (⟨x.1, (mem_level3StateFinset P Θ x.1).mp x.2⟩ : Level3Space P Θ), by
        intro x y h
        exact Subtype.ext (congrArg (Subtype.val : Level3Space P Θ → Level3ArrivalState) h)⟩,
    fun x ↦ Finset.mem_map.mpr
      ⟨⟨x.1, (mem_level3StateFinset P Θ x.1).mpr x.2⟩, Finset.mem_attach _ _,
        Subtype.ext rfl⟩⟩

/-- Projection `s ↦ (s.b₁, s.c, s.c₁, s.d)` from `FourLevelSpace P Θ` to `Level3Space P Θ`. -/
def projLevel3 {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (s : FourLevelSpace P Θ) : Level3Space P Θ :=
  ⟨⟨s.1.b₁, s.1.c, s.1.c₁, s.1.d⟩, by
    have hs := s.2
    rw [memFourLevelSpace_iff, FourLevelState.totalCallers_apply] at hs
    rw [memLevel3Space_iff]; dsimp only; omega⟩

theorem projLevel3_def {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (s : FourLevelSpace P Θ) : (projLevel3 s).1 = ⟨s.1.b₁, s.1.c, s.1.c₁, s.1.d⟩ := by rfl

@[simp, grind =] theorem coe_projLevel3 {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (s : FourLevelSpace P Θ) :
    (projLevel3 s : Level3ArrivalState) = ⟨s.1.b₁, s.1.c, s.1.c₁, s.1.d⟩ := by rfl

/-- Zero-extension of `g : Level3Space P Θ → ℝ` to `Level3ArrivalState`. -/
def extendLevel3 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (g : Level3Space P Θ → ℝ) (u : Level3ArrivalState) : ℝ :=
  extendArrival (MemLevel3Space P Θ) g u

theorem extendLevel3_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (g : Level3Space P Θ → ℝ) (u : Level3ArrivalState) :
    extendLevel3 P Θ g u = extendArrival (MemLevel3Space P Θ) g u := by rfl

@[simp, grind =] theorem extendLevel3_coe (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (g : Level3Space P Θ → ℝ) (u : Level3Space P Θ) :
    extendLevel3 P Θ g u.1 = g u := extendArrival_coe (MemLevel3Space P Θ) g u

/-- Blocking condition `b₁ + c + d = ℓ` for an arriving level-3 tagged caller. -/
def isBlocked3 (P : FourLevelCallCentre) (u : Level3ArrivalState) : Prop := u.b₁ + u.c + u.d = P.ℓ
theorem isBlocked3_def (P : FourLevelCallCentre) (u : Level3ArrivalState) :
    isBlocked3 P u ↔ u.b₁ + u.c + u.d = P.ℓ := by rfl
@[simp, grind =] theorem isBlocked3_iff (P : FourLevelCallCentre) (u : Level3ArrivalState) :
    isBlocked3 P u ↔ u.b₁ + u.c + u.d = P.ℓ := by rfl
instance instDecidablePredIsBlocked3 (P : FourLevelCallCentre) : DecidablePred (isBlocked3 P) :=
  fun u ↦ decidable_of_iff _ (isBlocked3_iff P u).symm

/-- Immediate-service condition `k₃ - b₁ > c - c₁ ∨ k₄ > d + c₁ + Θ₄` for a level-3 tagged caller.
-/
def isImmediate3 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level3ArrivalState) : Prop :=
  P.k₃ - u.b₁ > u.c - u.c₁ ∨ P.k₄ > u.d + u.c₁ + Θ.Θ₄

theorem isImmediate3_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level3ArrivalState) :
    isImmediate3 P Θ u ↔ P.k₃ - u.b₁ > u.c - u.c₁ ∨ P.k₄ > u.d + u.c₁ + Θ.Θ₄ := by rfl

@[simp, grind =] theorem isImmediate3_iff (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level3ArrivalState) :
    isImmediate3 P Θ u ↔ P.k₃ - u.b₁ > u.c - u.c₁ ∨ P.k₄ > u.d + u.c₁ + Θ.Θ₄ := by rfl

instance instDecidablePredIsImmediate3 (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    DecidablePred (isImmediate3 P Θ) :=
  fun u ↦ decidable_of_iff _ (isImmediate3_iff P Θ u).symm

/-- Post-service state in `Level3ArrivalState` when a level-3 overflow caller completes at level 4.
-/
def level3SrvOverNext3 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level3ArrivalState) : Level3ArrivalState :=
  ⟨u.b₁, u.c - 1,
    u.c₁ - (if P.k₃ - u.b₁ < u.c - u.c₁ ∧ u.d + Θ.Θ₄ + u.c₁ = P.k₄ then 0 else 1), u.d⟩

theorem level3SrvOverNext3_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level3ArrivalState) :
    level3SrvOverNext3 P Θ u =
      ⟨u.b₁, u.c - 1,
        u.c₁ - (if P.k₃ - u.b₁ < u.c - u.c₁ ∧ u.d + Θ.Θ₄ + u.c₁ = P.k₄ then 0 else 1),
        u.d⟩ := by rfl

@[simp, grind =] theorem level3SrvOverNext3_apply (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (u : Level3ArrivalState) :
    level3SrvOverNext3 P Θ u =
      ⟨u.b₁, u.c - 1,
        u.c₁ - (if P.k₃ - u.b₁ < u.c - u.c₁ ∧ u.d + Θ.Θ₄ + u.c₁ = P.k₄ then 0 else 1),
        u.d⟩ := by rfl

/-- Post-service state in `Level3ArrivalState` when a level-4 caller completes at level 4. -/
def level3SrvSameNext4 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level3ArrivalState) : Level3ArrivalState :=
  ⟨u.b₁, u.c,
    u.c₁ + (if P.k₃ - u.b₁ < u.c - u.c₁ ∧ u.d + Θ.Θ₄ + u.c₁ = P.k₄ then 1 else 0), u.d - 1⟩

theorem level3SrvSameNext4_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level3ArrivalState) :
    level3SrvSameNext4 P Θ u =
      ⟨u.b₁, u.c,
        u.c₁ + (if P.k₃ - u.b₁ < u.c - u.c₁ ∧ u.d + Θ.Θ₄ + u.c₁ = P.k₄ then 1 else 0),
        u.d - 1⟩ := by rfl

@[simp, grind =] theorem level3SrvSameNext4_apply (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (u : Level3ArrivalState) :
    level3SrvSameNext4 P Θ u =
      ⟨u.b₁, u.c,
        u.c₁ + (if P.k₃ - u.b₁ < u.c - u.c₁ ∧ u.d + Θ.Θ₄ + u.c₁ = P.k₄ then 1 else 0),
        u.d - 1⟩ := by rfl

/-- Transition channel rates for a queued level-3 tagged caller (`Fin 7`). -/
def level3ChanRate (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    Fin 7 → WaitingRegime (fun u : Level3Space P Θ ↦ isBlocked3 P u.1)
      (fun u : Level3Space P Θ ↦ isImmediate3 P Θ u.1) → ℝ
  | 0, w => if w.1.1.b₁ + w.1.1.c + w.1.1.d < P.ℓ - 1 then P.«λ₄» else 0
  | 1, w => ((P.k₃ - w.1.1.b₁ : ℕ) : ℝ) * P.μ₃
  | 2, w => (w.1.1.b₁ : ℝ) * P.μ₂'
  | 3, w => (w.1.1.c₁ : ℝ) * P.μ₃'
  | 4, w => (min (P.k₄ - w.1.1.c₁) w.1.1.d : ℝ) * P.μ₄
  | 5, w => ((w.1.1.c - (P.k₃ - w.1.1.b₁ + w.1.1.c₁) : ℕ) : ℝ) * P.θ₃
  | 6, w => ((w.1.1.d - (P.k₄ - w.1.1.c₁) : ℕ) : ℝ) * P.θ₄

/-- Post-transition raw states for a queued level-3 tagged caller (`Fin 7`). -/
def level3ChanNext (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    Fin 7 → WaitingRegime (fun u : Level3Space P Θ ↦ isBlocked3 P u.1)
      (fun u : Level3Space P Θ ↦ isImmediate3 P Θ u.1) → Level3ArrivalState
  | 0, w => ⟨w.1.1.b₁, w.1.1.c, w.1.1.c₁, w.1.1.d + 1⟩
  | 1, w => ⟨w.1.1.b₁, w.1.1.c - 1, w.1.1.c₁, w.1.1.d⟩
  | 2, w => ⟨w.1.1.b₁ - 1, w.1.1.c, w.1.1.c₁, w.1.1.d⟩
  | 3, w => level3SrvOverNext3 P Θ w.1.1
  | 4, w => level3SrvSameNext4 P Θ w.1.1
  | 5, w => ⟨w.1.1.b₁, w.1.1.c - 1, w.1.1.c₁, w.1.1.d⟩
  | 6, w => ⟨w.1.1.b₁, w.1.1.c, w.1.1.c₁, w.1.1.d - 1⟩

private lemma level3ChanRate_nonneg {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) (m : Fin 7)
    (w : WaitingRegime (fun u : Level3Space P Θ ↦ isBlocked3 P u.1)
      (fun u : Level3Space P Θ ↦ isImmediate3 P Θ u.1)) :
    0 ≤ level3ChanRate P Θ m w := by
  obtain ⟨_, _, _, hl4, _, _, hm3, hm4, _, hm2', hm3', _, _, ht3, ht4⟩ := nonneg_params_unpack hP
  fin_cases m <;> dsimp [level3ChanRate]
  · split_ifs <;> [exact hl4; exact le_rfl]
  · exact mul_nonneg (Nat.cast_nonneg _) hm3
  · exact mul_nonneg (Nat.cast_nonneg _) hm2'
  · exact mul_nonneg (Nat.cast_nonneg _) hm3'
  · have hc₁k₄ : w.1.1.c₁ ≤ P.k₄ := by
      have hmem := (memLevel3Space_iff P Θ w.1.1).mp w.1.2
      omega
    exact mul_nonneg (le_min (sub_nonneg.mpr (by exact_mod_cast hc₁k₄)) (Nat.cast_nonneg _)) hm4
  · exact mul_nonneg (Nat.cast_nonneg _) ht3
  · exact mul_nonneg (Nat.cast_nonneg _) ht4

private lemma level3Chan_active (P : FourLevelCallCentre) (Θ : FourLevelThresholds) (m : Fin 7)
    (w : WaitingRegime (fun u : Level3Space P Θ ↦ isBlocked3 P u.1)
      (fun u : Level3Space P Θ ↦ isImmediate3 P Θ u.1))
    (hr : level3ChanRate P Θ m w ≠ 0) :
    ∃ _ : MemLevel3Space P Θ (level3ChanNext P Θ m w),
      ¬ isBlocked3 P (level3ChanNext P Θ m w) ∧ level3ChanNext P Θ m w ≠ w.1.1 := by
  have hmem : MemLevel3Space P Θ w.1.1 := w.1.2
  have hnb : ¬ isBlocked3 P w.1.1 := w.2.1
  have hni : ¬ isImmediate3 P Θ w.1.1 := w.2.2
  rw [memLevel3Space_iff] at hmem; rw [isBlocked3_iff] at hnb; rw [isImmediate3_iff] at hni
  fin_cases m
  · have hcap : w.1.1.b₁ + w.1.1.c + w.1.1.d < P.ℓ - 1 := by
      by_contra hc; simp [level3ChanRate, hc] at hr
    refine ⟨by rw [memLevel3Space_iff]; dsimp [level3ChanNext]; omega,
      by rw [isBlocked3_iff]; dsimp [level3ChanNext]; omega, fun heq ↦ ?_⟩
    have h1 := congrArg Level3ArrivalState.d heq; dsimp [level3ChanNext] at h1; omega
  · have hact : 0 < P.k₃ - w.1.1.b₁ := nat_mul_ne_zero_pos hr
    refine ⟨by rw [memLevel3Space_iff]; dsimp [level3ChanNext]; omega,
      by rw [isBlocked3_iff]; dsimp [level3ChanNext]; omega, fun heq ↦ ?_⟩
    have h1 := congrArg Level3ArrivalState.c heq; dsimp [level3ChanNext] at h1; omega
  · have hact : 0 < w.1.1.b₁ := nat_mul_ne_zero_pos hr
    refine ⟨by rw [memLevel3Space_iff]; dsimp [level3ChanNext]; omega,
      by rw [isBlocked3_iff]; dsimp [level3ChanNext]; omega, fun heq ↦ ?_⟩
    have h1 := congrArg Level3ArrivalState.b₁ heq; dsimp [level3ChanNext] at h1; omega
  · have hact : 0 < w.1.1.c₁ := nat_mul_ne_zero_pos hr
    refine ⟨?_, ?_, fun heq ↦ ?_⟩
    · rw [memLevel3Space_iff]; dsimp [level3ChanNext, level3SrvOverNext3]; split_ifs <;> omega
    · rw [isBlocked3_iff]; dsimp [level3ChanNext, level3SrvOverNext3]; omega
    · have h1 := congrArg Level3ArrivalState.c heq
      dsimp [level3ChanNext, level3SrvOverNext3] at h1; omega
  · have hact : 0 < min (P.k₄ - w.1.1.c₁) w.1.1.d := by
      rcases Nat.eq_zero_or_pos (min (P.k₄ - w.1.1.c₁) w.1.1.d) with hm | hm
      · exfalso; dsimp [level3ChanRate] at hr
        have hc₁k₄ : w.1.1.c₁ ≤ P.k₄ := by omega
        have hmin0 : min ((P.k₄ : ℝ) - w.1.1.c₁) w.1.1.d = 0 := by
          have := congrArg (Nat.cast (R := ℝ)) hm
          simpa [Nat.cast_min, Nat.cast_sub hc₁k₄] using this
        rw [hmin0, zero_mul] at hr; exact hr rfl
      · exact hm
    refine ⟨?_, ?_, fun heq ↦ ?_⟩
    · rw [memLevel3Space_iff]; dsimp [level3ChanNext, level3SrvSameNext4]; split_ifs <;> omega
    · rw [isBlocked3_iff]; dsimp [level3ChanNext, level3SrvSameNext4]; omega
    · have h1 := congrArg Level3ArrivalState.d heq
      dsimp [level3ChanNext, level3SrvSameNext4] at h1; omega
  · have hact : 0 < w.1.1.c - (P.k₃ - w.1.1.b₁ + w.1.1.c₁) := nat_mul_ne_zero_pos hr
    refine ⟨by rw [memLevel3Space_iff]; dsimp [level3ChanNext]; omega,
      by rw [isBlocked3_iff]; dsimp [level3ChanNext]; omega, fun heq ↦ ?_⟩
    have h1 := congrArg Level3ArrivalState.c heq; dsimp [level3ChanNext] at h1; omega
  · have hact : 0 < w.1.1.d - (P.k₄ - w.1.1.c₁) := nat_mul_ne_zero_pos hr
    refine ⟨by rw [memLevel3Space_iff]; dsimp [level3ChanNext]; omega,
      by rw [isBlocked3_iff]; dsimp [level3ChanNext]; omega, fun heq ↦ ?_⟩
    have h1 := congrArg Level3ArrivalState.d heq; dsimp [level3ChanNext] at h1; omega

/-- Conditional probability `Ξ³` that an arriving level-3 tagged caller enters service within `y`
time units given arrival state `u ∈ Level3Space P Θ`. -/
noncomputable def taggedWaitingProb3 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (y : ℝ) (u : Level3Space P Θ) : ℝ :=
  threeRegimeWaitingProb (fun v : Level3Space P Θ ↦ isBlocked3 P v.1)
    (fun v : Level3Space P Θ ↦ isImmediate3 P Θ v.1)
    (channelWaitingMatrix (MemLevel3Space P Θ) _ _ (level3ChanRate P Θ) (level3ChanNext P Θ))
    (channelServiceRate (MemLevel3Space P Θ) _ _ (level3ChanRate P Θ) (level3ChanNext P Θ))
    P.θ₃ y u

theorem taggedWaitingProb3_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (y : ℝ) (u : Level3Space P Θ) :
    taggedWaitingProb3 P Θ y u =
      threeRegimeWaitingProb (fun v : Level3Space P Θ ↦ isBlocked3 P v.1)
        (fun v : Level3Space P Θ ↦ isImmediate3 P Θ v.1)
        (channelWaitingMatrix (MemLevel3Space P Θ) _ _ (level3ChanRate P Θ) (level3ChanNext P Θ))
        (channelServiceRate (MemLevel3Space P Θ) _ _ (level3ChanRate P Θ) (level3ChanNext P Θ))
        P.θ₃ y u := by rfl

@[grind =] theorem taggedWaitingProb3_of_isBlocked (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (y : ℝ) {u : Level3Space P Θ} (hb : isBlocked3 P u.1) :
    taggedWaitingProb3 P Θ y u = 0 := threeRegimeWaitingProb_of_isBlocked _ _ _ _ _ _ hb

@[grind =] theorem taggedWaitingProb3_of_isImmediate (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (y : ℝ) {u : Level3Space P Θ}
    (hb : ¬ isBlocked3 P u.1) (hi : isImmediate3 P Θ u.1) :
    taggedWaitingProb3 P Θ y u = 1 := threeRegimeWaitingProb_of_isImmediate _ _ _ _ _ _ hb hi

/-- Unilateral real Laplace transform `Ξ̃³` of `y ↦ taggedWaitingProb3 P Θ y u`. -/
noncomputable def taggedWaitingLaplace3 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (s : ℝ) (u : Level3Space P Θ) : ℝ :=
  LaplaceTransform.realLaplaceTransform (fun y ↦ taggedWaitingProb3 P Θ y u) s

theorem taggedWaitingLaplace3_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (s : ℝ) (u : Level3Space P Θ) :
    taggedWaitingLaplace3 P Θ s u =
      LaplaceTransform.realLaplaceTransform (fun y ↦ taggedWaitingProb3 P Θ y u) s := by rfl

@[grind =] theorem taggedWaitingLaplace3_of_isBlocked (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (s : ℝ) {u : Level3Space P Θ} (hb : isBlocked3 P u.1) :
    taggedWaitingLaplace3 P Θ s u = 0 := threeRegimeWaitingLaplace_of_isBlocked _ _ _ _ _ _ hb

theorem taggedWaitingLaplace3_of_isImmediate (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    {s : ℝ} (hs : 0 < s) {u : Level3Space P Θ}
    (hb : ¬ isBlocked3 P u.1) (hi : isImmediate3 P Θ u.1) :
    taggedWaitingLaplace3 P Θ s u = 1 / s :=
  threeRegimeWaitingLaplace_of_isImmediate _ _ _ _ _ hs hb hi

/-- Eventual service probability `lim_{y → ∞} Ξ³(Θ, y)` for a level-3 tagged caller. -/
noncomputable def taggedEventualServiceProb3 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level3Space P Θ) : ℝ :=
  threeRegimeEventualServiceProb (fun v : Level3Space P Θ ↦ isBlocked3 P v.1)
    (fun v : Level3Space P Θ ↦ isImmediate3 P Θ v.1)
    (channelWaitingMatrix (MemLevel3Space P Θ) _ _ (level3ChanRate P Θ) (level3ChanNext P Θ))
    (channelServiceRate (MemLevel3Space P Θ) _ _ (level3ChanRate P Θ) (level3ChanNext P Θ)) P.θ₃ u

theorem taggedEventualServiceProb3_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level3Space P Θ) :
    taggedEventualServiceProb3 P Θ u =
      threeRegimeEventualServiceProb (fun v : Level3Space P Θ ↦ isBlocked3 P v.1)
        (fun v : Level3Space P Θ ↦ isImmediate3 P Θ v.1)
        (channelWaitingMatrix (MemLevel3Space P Θ) _ _ (level3ChanRate P Θ) (level3ChanNext P Θ))
        (channelServiceRate (MemLevel3Space P Θ) _ _ (level3ChanRate P Θ) (level3ChanNext P Θ))
        P.θ₃ u := by rfl

/-- Eventual loss-or-abandonment probability for a level-3 tagged caller. -/
noncomputable def taggedEventualLossProb3 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level3Space P Θ) : ℝ :=
  threeRegimeEventualLossProb (fun v : Level3Space P Θ ↦ isBlocked3 P v.1)
    (fun v : Level3Space P Θ ↦ isImmediate3 P Θ v.1)
    (channelWaitingMatrix (MemLevel3Space P Θ) _ _ (level3ChanRate P Θ) (level3ChanNext P Θ))
    (channelServiceRate (MemLevel3Space P Θ) _ _ (level3ChanRate P Θ) (level3ChanNext P Θ)) P.θ₃ u

theorem taggedEventualLossProb3_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level3Space P Θ) :
    taggedEventualLossProb3 P Θ u =
      threeRegimeEventualLossProb (fun v : Level3Space P Θ ↦ isBlocked3 P v.1)
        (fun v : Level3Space P Θ ↦ isImmediate3 P Θ v.1)
        (channelWaitingMatrix (MemLevel3Space P Θ) _ _ (level3ChanRate P Θ) (level3ChanNext P Θ))
        (channelServiceRate (MemLevel3Space P Θ) _ _ (level3ChanRate P Θ) (level3ChanNext P Θ))
        P.θ₃ u := by rfl

/-- Numerator `ξ³` of the level-3 tagged-caller Laplace equation for an observable `g`. -/
def level3LaplaceNumer (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (g : Level3Space P Θ → ℝ) (u : Level3ArrivalState) : ℝ :=
  (if u.b₁ + u.c + u.d < P.ℓ - 1 then
    P.«λ₄» * extendLevel3 P Θ g ⟨u.b₁, u.c, u.c₁, u.d + 1⟩ else 0) +
  ((P.k₃ - u.b₁ : ℕ) : ℝ) * P.μ₃ * extendLevel3 P Θ g ⟨u.b₁, u.c - 1, u.c₁, u.d⟩ +
  (u.b₁ : ℝ) * P.μ₂' * extendLevel3 P Θ g ⟨u.b₁ - 1, u.c, u.c₁, u.d⟩ +
  (u.c₁ : ℝ) * P.μ₃' * extendLevel3 P Θ g (level3SrvOverNext3 P Θ u) +
  (min (P.k₄ - u.c₁) u.d : ℝ) * P.μ₄ * extendLevel3 P Θ g (level3SrvSameNext4 P Θ u) +
  ((u.c - (P.k₃ - u.b₁ + u.c₁) : ℕ) : ℝ) * P.θ₃ *
    extendLevel3 P Θ g ⟨u.b₁, u.c - 1, u.c₁, u.d⟩ +
  ((u.d - (P.k₄ - u.c₁) : ℕ) : ℝ) * P.θ₄ * extendLevel3 P Θ g ⟨u.b₁, u.c, u.c₁, u.d - 1⟩

theorem level3LaplaceNumer_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (g : Level3Space P Θ → ℝ) (u : Level3ArrivalState) :
    level3LaplaceNumer P Θ g u =
      (if u.b₁ + u.c + u.d < P.ℓ - 1 then
        P.«λ₄» * extendLevel3 P Θ g ⟨u.b₁, u.c, u.c₁, u.d + 1⟩ else 0) +
      ((P.k₃ - u.b₁ : ℕ) : ℝ) * P.μ₃ * extendLevel3 P Θ g ⟨u.b₁, u.c - 1, u.c₁, u.d⟩ +
      (u.b₁ : ℝ) * P.μ₂' * extendLevel3 P Θ g ⟨u.b₁ - 1, u.c, u.c₁, u.d⟩ +
      (u.c₁ : ℝ) * P.μ₃' * extendLevel3 P Θ g (level3SrvOverNext3 P Θ u) +
      (min (P.k₄ - u.c₁) u.d : ℝ) * P.μ₄ * extendLevel3 P Θ g (level3SrvSameNext4 P Θ u) +
      ((u.c - (P.k₃ - u.b₁ + u.c₁) : ℕ) : ℝ) * P.θ₃ *
        extendLevel3 P Θ g ⟨u.b₁, u.c - 1, u.c₁, u.d⟩ +
      ((u.d - (P.k₄ - u.c₁) : ℕ) : ℝ) * P.θ₄ *
        extendLevel3 P Θ g ⟨u.b₁, u.c, u.c₁, u.d - 1⟩ := by rfl

/-- Denominator `ψ³` of the level-3 tagged-caller Laplace equation. -/
def level3LaplaceDenom (P : FourLevelCallCentre) (s : ℝ) (u : Level3ArrivalState) : ℝ :=
  (if u.b₁ + u.c + u.d < P.ℓ - 1 then P.«λ₄» else 0) +
  ((P.k₃ - u.b₁ : ℕ) : ℝ) * P.μ₃ + (u.b₁ : ℝ) * P.μ₂' + (u.c₁ : ℝ) * P.μ₃' +
  (min u.d (P.k₄ - u.c₁) : ℝ) * P.μ₄ +
  ((u.c + 1 - (P.k₃ - u.b₁ + u.c₁) : ℕ) : ℝ) * P.θ₃ +
  ((u.d - (P.k₄ - u.c₁) : ℕ) : ℝ) * P.θ₄ + s

theorem level3LaplaceDenom_def (P : FourLevelCallCentre) (s : ℝ) (u : Level3ArrivalState) :
    level3LaplaceDenom P s u =
      (if u.b₁ + u.c + u.d < P.ℓ - 1 then P.«λ₄» else 0) +
      ((P.k₃ - u.b₁ : ℕ) : ℝ) * P.μ₃ + (u.b₁ : ℝ) * P.μ₂' + (u.c₁ : ℝ) * P.μ₃' +
      (min u.d (P.k₄ - u.c₁) : ℝ) * P.μ₄ +
      ((u.c + 1 - (P.k₃ - u.b₁ + u.c₁) : ℕ) : ℝ) * P.θ₃ +
      ((u.d - (P.k₄ - u.c₁) : ℕ) : ℝ) * P.θ₄ + s := by rfl

@[simp, grind =] theorem level3LaplaceDenom_apply (P : FourLevelCallCentre) (s : ℝ)
    (u : Level3ArrivalState) :
    level3LaplaceDenom P s u =
      (if u.b₁ + u.c + u.d < P.ℓ - 1 then P.«λ₄» else 0) +
      ((P.k₃ - u.b₁ : ℕ) : ℝ) * P.μ₃ + (u.b₁ : ℝ) * P.μ₂' + (u.c₁ : ℝ) * P.μ₃' +
      (min u.d (P.k₄ - u.c₁) : ℝ) * P.μ₄ +
      ((u.c + 1 - (P.k₃ - u.b₁ + u.c₁) : ℕ) : ℝ) * P.θ₃ +
      ((u.d - (P.k₄ - u.c₁) : ℕ) : ℝ) * P.θ₄ + s := by rfl

theorem taggedWaitingProb3_bounds {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {y : ℝ} (hy : 0 ≤ y) (u : Level3Space P Θ) :
    0 ≤ taggedWaitingProb3 P Θ y u ∧ taggedWaitingProb3 P Θ y u ≤ 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hθ₃, _⟩ := nonneg_params_unpack hP
  have hRate := level3ChanRate_nonneg hP Θ
  exact threeRegimeWaitingProb_bounds (fun a b _ ↦ channelWaitingMatrix_nonneg _ hRate a b)
    (channelServiceRate_nonneg _ hRate) hθ₃ hy u

theorem monotoneOn_taggedWaitingProb3 {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) (u : Level3Space P Θ) :
    MonotoneOn (fun y ↦ taggedWaitingProb3 P Θ y u) (Ici 0) :=
  monotoneOn_threeRegimeWaitingProb P.θ₃
    (fun a b _ ↦ channelWaitingMatrix_nonneg _ (level3ChanRate_nonneg hP Θ) a b)
    (channelServiceRate_nonneg _ (level3ChanRate_nonneg hP Θ)) u

theorem tendsto_taggedWaitingProb3_atTop {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (hθ₃ : 0 < P.θ₃) (Θ : FourLevelThresholds)
    (u : Level3Space P Θ) :
    Tendsto (fun y ↦ taggedWaitingProb3 P Θ y u) atTop
      (𝓝 (taggedEventualServiceProb3 P Θ u)) ∧
    taggedEventualServiceProb3 P Θ u = 1 - taggedEventualLossProb3 P Θ u :=
  tendsto_threeRegimeWaitingProb_atTop
    (fun a b _ ↦ channelWaitingMatrix_nonneg _ (level3ChanRate_nonneg hP Θ) a b)
    (channelServiceRate_nonneg _ (level3ChanRate_nonneg hP Θ)) hθ₃ u

private lemma level3_sum_eq (P : FourLevelCallCentre) (Θ : FourLevelThresholds) (s : ℝ)
    (g : Level3Space P Θ → ℝ)
    (w : WaitingRegime (fun u : Level3Space P Θ ↦ isBlocked3 P u.1)
      (fun u : Level3Space P Θ ↦ isImmediate3 P Θ u.1)) :
    (∑ m : Fin 7, level3ChanRate P Θ m w *
        extendArrival (MemLevel3Space P Θ) g (level3ChanNext P Θ m w)) =
      level3LaplaceNumer P Θ g w.1.1 ∧
    (∑ m : Fin 7, level3ChanRate P Θ m w) + P.θ₃ + s = level3LaplaceDenom P s w.1.1 := by
  have hmem : MemLevel3Space P Θ w.1.1 := w.1.2
  have hni : ¬ isImmediate3 P Θ w.1.1 := w.2.2
  rw [memLevel3Space_iff] at hmem; rw [isImmediate3_iff] at hni
  have hc_sub : (w.1.1.c - (P.k₃ - w.1.1.b₁ + w.1.1.c₁) : ℕ) + 1 =
      w.1.1.c + 1 - (P.k₃ - w.1.1.b₁ + w.1.1.c₁) := by omega
  have hc_cast : (((w.1.1.c + 1 - (P.k₃ - w.1.1.b₁ + w.1.1.c₁) : ℕ) : ℝ)) =
      ((w.1.1.c - (P.k₃ - w.1.1.b₁ + w.1.1.c₁) : ℕ) : ℝ) + 1 := by exact_mod_cast hc_sub.symm
  have hmin : min (P.k₄ - w.1.1.c₁ : ℝ) (w.1.1.d : ℝ) = min (w.1.1.d : ℝ) (P.k₄ - w.1.1.c₁) :=
    min_comm _ _
  have hsum7 : ∀ f : Fin 7 → ℝ,
      ∑ m : Fin 7, f m = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := fun f ↦ by
    rw [Fin.sum_univ_seven]
  refine ⟨?_, ?_⟩
  · rw [hsum7]
    simp only [level3ChanRate, level3ChanNext, level3LaplaceNumer_def, extendLevel3_def, ite_mul,
      zero_mul]
  · rw [hsum7]
    simp only [level3ChanRate, level3LaplaceDenom_def, hc_cast, hmin]
    ring

/-- Complete piecewise rational Laplace characterization of `taggedWaitingLaplace3` for `0 < s`. -/
theorem taggedWaitingLaplace3_eq {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {s : ℝ} (hs : 0 < s) (u : Level3Space P Θ) :
    taggedWaitingLaplace3 P Θ s u =
      if isBlocked3 P u.1 then 0
      else if isImmediate3 P Θ u.1 then 1 / s
      else level3LaplaceNumer P Θ (taggedWaitingLaplace3 P Θ s) u.1 /
        level3LaplaceDenom P s u.1 := by
  split_ifs with hb hi
  · exact taggedWaitingLaplace3_of_isBlocked P Θ s hb
  · exact taggedWaitingLaplace3_of_isImmediate P Θ hs hb hi
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hθ₃, _⟩ := nonneg_params_unpack hP
    have hwait := channelThreeRegimeLaplace_of_waiting (level3ChanRate_nonneg hP Θ) hθ₃
      (level3Chan_active P Θ) hs hb hi
    change threeRegimeWaitingLaplace _ _ _ _ P.θ₃ s u = _
    rw [hwait]
    obtain ⟨hnum, hden⟩ := level3_sum_eq P Θ s (taggedWaitingLaplace3 P Θ s) ⟨u, ⟨hb, hi⟩⟩
    change (∑ m : Fin 7, level3ChanRate P Θ m ⟨u, ⟨hb, hi⟩⟩ *
        extendArrival (MemLevel3Space P Θ) (taggedWaitingLaplace3 P Θ s)
          (level3ChanNext P Θ m ⟨u, ⟨hb, hi⟩⟩)) /
      ((∑ m : Fin 7, level3ChanRate P Θ m ⟨u, ⟨hb, hi⟩⟩) + P.θ₃ + s) = _
    rw [hnum, hden]

/-- Uniqueness of the level-3 piecewise rational Laplace system for `0 < s`. -/
theorem eq_taggedWaitingLaplace3_of_piecewise {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {s : ℝ} (hs : 0 < s)
    {g : Level3Space P Θ → ℝ}
    (hg : ∀ u : Level3Space P Θ, g u =
      if isBlocked3 P u.1 then 0
      else if isImmediate3 P Θ u.1 then 1 / s
      else level3LaplaceNumer P Θ g u.1 / level3LaplaceDenom P s u.1) :
    g = taggedWaitingLaplace3 P Θ s := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hθ₃, _⟩ := nonneg_params_unpack hP
  refine eq_channelThreeRegimeLaplace_of_piecewise (level3ChanRate_nonneg hP Θ) hθ₃
    (level3Chan_active P Θ) hs
    (fun u hb ↦ by rw [hg u, ite_eq_left_iff.mpr (fun h ↦ absurd hb h)])
    (fun u hb hi ↦ by
      rw [hg u, ite_eq_right_iff.mpr (fun h ↦ absurd h hb),
        ite_eq_left_iff.mpr (fun h ↦ absurd hi h)])
    (fun u hb hi ↦ ?_)
  intro w; obtain ⟨hnum, hden⟩ := level3_sum_eq P Θ s g w
  rw [hg u, ite_eq_right_iff.mpr (fun h ↦ absurd h hb),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hi), ← hnum, ← hden]

/-- Head-of-queue boundary counterexample on `table4Example1` and `Θ = (0, 0, 0)`: at the reachable
waiting arrival state `u₀ = (2, 0, 0, 2)` (zero level-3 callers ahead of the tagged caller), a
level-4 service completion has positive rate `min(k₄ - c₁, d) * μ₄ = 1 / 3` and satisfies the `+ 1`
indicator `c + 1 - c₁ > k₃ - b₁ ∧ d + Θ₄ + c₁ = k₄`, yet the literal `+ 1` subscript
`(2, 0, 1, 1)` violates `c₁ ≤ c` and exits `MemLevel3Space`; meanwhile `level3SrvSameNext4` yields
`(2, 0, 0, 1)`, which lies in `MemLevel3Space` and enters `isImmediate3` (`1 / s`). -/
theorem level3LiteralSrv4Subscript_not_mem_table4Example1 :
    let P := table4Example1
    let Θ := zeroFourLevelThresholds
    let u₀ : Level3ArrivalState := ⟨2, 0, 0, 2⟩
    let uLit : Level3ArrivalState := ⟨u₀.b₁, u₀.c, u₀.c₁ + 1, u₀.d - 1⟩
    HasPositiveFourLevelParams P ∧ IsAdmissibleThresholds P Θ ∧
    MemLevel3Space P Θ u₀ ∧ ¬ isBlocked3 P u₀ ∧ ¬ isImmediate3 P Θ u₀ ∧
    (min (P.k₄ - u₀.c₁) u₀.d : ℝ) * P.μ₄ = 1 / 3 ∧
    (u₀.c + 1 - u₀.c₁ > P.k₃ - u₀.b₁ ∧ u₀.d + Θ.Θ₄ + u₀.c₁ = P.k₄) ∧
    uLit = ⟨2, 0, 1, 1⟩ ∧ ¬ (uLit.c₁ ≤ uLit.c) ∧ ¬ MemLevel3Space P Θ uLit ∧
    level3SrvSameNext4 P Θ u₀ = ⟨2, 0, 0, 1⟩ ∧
    MemLevel3Space P Θ (level3SrvSameNext4 P Θ u₀) ∧
    isImmediate3 P Θ (level3SrvSameNext4 P Θ u₀) := by
  refine ⟨hasPositiveFourLevelParams_table4Example1,
    isAdmissibleThresholds_zero table4Example1, ?_⟩
  simp only [MemLevel3Space, isBlocked3, isImmediate3, level3SrvSameNext4, table4Example1_def,
    zeroFourLevelThresholds_def]
  norm_num

end Papers.arxiv_2403_16399
