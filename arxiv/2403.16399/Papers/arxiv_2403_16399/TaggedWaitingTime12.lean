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

public import Papers.arxiv_2403_16399.TaggedWaitingTime

/-!
# Conditional Waiting-Time Distributions: Level 2 and Level 1 Tagged Callers

Formalizes the conditional waiting-time cumulative distribution functions, unilateral Laplace
transforms, uniqueness theorems, probability bounds, monotonicity, infinite-horizon absorption
limits, and compiled source discrepancy counterexamples for Level-2 and Level-1 tagged callers
arriving
to a four-level hierarchical call centre under threshold reservation policies in Lean with standard
axioms, building on `Papers.arxiv_2403_16399.TaggedWaitingTime`.

## Main declarations

* Level-2 tagged caller waiting time and offset/subscript counterexample:
  `Papers.arxiv_2403_16399.Level2ArrivalState`, `Papers.arxiv_2403_16399.MemLevel2Space`,
  `Papers.arxiv_2403_16399.Level2Space`, `Papers.arxiv_2403_16399.projLevel2`,
  `Papers.arxiv_2403_16399.isBlocked2`, `Papers.arxiv_2403_16399.isImmediate2`,
  `Papers.arxiv_2403_16399.level2LaplaceNumer`, `Papers.arxiv_2403_16399.level2LaplaceDenom`,
  `Papers.arxiv_2403_16399.taggedWaitingProb2`,
  `Papers.arxiv_2403_16399.taggedWaitingLaplace2`,
  `Papers.arxiv_2403_16399.taggedWaitingLaplace2_eq`,
  `Papers.arxiv_2403_16399.eq_taggedWaitingLaplace2_of_piecewise`,
  `Papers.arxiv_2403_16399.level2LiteralImmediate_false_table4Example1`.
* Level-1 tagged caller waiting time (on `FourLevelSpace P Θ`):
  `Papers.arxiv_2403_16399.isBlocked1`, `Papers.arxiv_2403_16399.isImmediate1`,
  `Papers.arxiv_2403_16399.level1LaplaceNumer`, `Papers.arxiv_2403_16399.level1LaplaceDenom`,
  `Papers.arxiv_2403_16399.taggedWaitingProb1`,
  `Papers.arxiv_2403_16399.taggedWaitingLaplace1`,
  `Papers.arxiv_2403_16399.taggedWaitingLaplace1_eq`,
  `Papers.arxiv_2403_16399.eq_taggedWaitingLaplace1_of_piecewise`.

## Source correspondence

* `main.tex`, Section 4.5.5 & Appendix D.1 (`\label{l2ap}`,
  lines 911–925, 1539–1558): `Level2ArrivalState`, `MemLevel2Space`, `Level2Space`, `projLevel2`,
  `isBlocked2`, `isImmediate2`, `level2LaplaceNumer`, `level2LaplaceDenom`,
  `taggedWaitingProb2`, `taggedWaitingLaplace2`, `taggedWaitingLaplace2_eq`.
* `main.tex`, Section 4.5.6 & Appendix D.2 (`\label{l1ap}`,
  lines 926–931, 1559–1579): `isBlocked1`, `isImmediate1`, `level1LaplaceNumer`,
  `level1LaplaceDenom`, `taggedWaitingProb1`, `taggedWaitingLaplace1`,
  `taggedWaitingLaplace1_eq`.
* `main.tex`, Section 4.6.1 (line 1015, infinite-horizon convergence
  to complement of loss/abandonment probability):
  `tendsto_taggedWaitingProb2_atTop`, `tendsto_taggedWaitingProb1_atTop`.

## Formalization Notes

* In `arXiv:2403.16399`, Section 4.5.5 (lines 919–920), the lower bounds on `b₁` and `c₁` omit the
  cross-trained busy-agent offsets (`a₁` in `k₂ - a₁`, `b₁` in `k₃ - b₁`, `c₁` in `c - c₁`). In
  Appendix D.1 (`\label{l2ap}`, line 1543) and Appendix D.2 (`\label{l1ap}`, line 1563), the
  immediate-service conditions write `k₃ - Θ₃ > c + b₁` and `k₂ - Θ₂ > b + a₁` rather than
  `k₃ - Θ₃ > c - c₁ + b₁` and `k₂ - Θ₂ > b - b₁ + a₁`. Theorem
  `level2LiteralImmediate_false_table4Example1` exhibits the reachable arrival state
  `⟨0, 2, 0, 2, 1, 0⟩` on `table4Example1` with `Θ = (0, 0, 0)` where one unreserved level-3
  agent is free (`isImmediate2` holds), yet `k₃ - Θ₃ > c + b₁` evaluates to `2 > 2` (`False`).
* In Appendix D.1 (line 1549), `ξ²` writes `b + 1 - b₁ > k₂ - a₁` (with `+ 1`), replaces `k₂ - a₁`
  with `k₄ - c₁` in the level-3 service indicator, omits `c₁` in `c₁ μ₃'`'s target `c₁` argument,
  and writes `g₄ - c₁` in place of `k₄ - c₁`; Appendix D.2 (line 1569) similarly omits `- a₁` in
  `b - b₁ > k₂` and `- Θ₂` / `- Θ₃` / `- Θ₄` or `- a₁` / `- b₁` across the reassignment
  indicators. The channel formalization uses the exact offset-consistent invariants and transitions.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2403_16399

private lemma nat_mul_ne_zero_pos' {n : ℕ} {x : ℝ} (h : (n : ℝ) * x ≠ 0) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at h
  · exact hn

private lemma nonneg_params_unpack' {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P) :
    0 ≤ P.«λ₁» ∧ 0 ≤ P.«λ₂» ∧ 0 ≤ P.«λ₃» ∧ 0 ≤ P.«λ₄» ∧
    0 ≤ P.μ₁ ∧ 0 ≤ P.μ₂ ∧ 0 ≤ P.μ₃ ∧ 0 ≤ P.μ₄ ∧
    0 ≤ P.μ₁' ∧ 0 ≤ P.μ₂' ∧ 0 ≤ P.μ₃' ∧
    0 ≤ P.θ₁ ∧ 0 ≤ P.θ₂ ∧ 0 ≤ P.θ₃ ∧ 0 ≤ P.θ₄ := by
  rw [hasNonnegFourLevelParams_iff] at hP
  rcases hP with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

/-! ### 1. Level-2 tagged caller waiting-time distribution and Laplace equations -/

/-- Arrival state `(a₁, b, b₁, c, c₁, d)` observed by an arriving level-2 tagged caller. -/
@[ext] structure Level2ArrivalState where
  /-- Overflow level-1 callers `a₁` currently served at level 2. -/
  a₁ : ℕ
  /-- Level-2 callers `b` ahead of the tagged caller. -/
  b : ℕ
  /-- Overflow level-2 callers `b₁` currently served at level 3. -/
  b₁ : ℕ
  /-- Total level-3 callers `c` in the system. -/
  c : ℕ
  /-- Overflow level-3 callers `c₁` currently served at level 4. -/
  c₁ : ℕ
  /-- Total level-4 callers `d` in the system. -/
  d : ℕ
  deriving DecidableEq

/-- Membership predicate for the level-2 tagged-caller arrival state space under thresholds `Θ`.
-/
def MemLevel2Space (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level2ArrivalState) : Prop :=
  u.a₁ + u.b + u.c + u.d ≤ P.ℓ ∧
  u.a₁ ≤ P.k₂ - Θ.Θ₂ ∧
  u.b₁ ≤ min (P.k₃ - Θ.Θ₃) u.b ∧
  u.c₁ ≤ min (P.k₄ - Θ.Θ₄) u.c ∧
  ¬ (P.k₂ - u.a₁ < u.b - u.b₁ ∧ u.c - u.c₁ + Θ.Θ₃ + u.b₁ < P.k₃) ∧
  ¬ (P.k₃ - u.b₁ < u.c - u.c₁ ∧ u.d + Θ.Θ₄ + u.c₁ < P.k₄)

theorem memLevel2Space_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level2ArrivalState) :
    MemLevel2Space P Θ u ↔
      u.a₁ + u.b + u.c + u.d ≤ P.ℓ ∧ u.a₁ ≤ P.k₂ - Θ.Θ₂ ∧
      u.b₁ ≤ min (P.k₃ - Θ.Θ₃) u.b ∧ u.c₁ ≤ min (P.k₄ - Θ.Θ₄) u.c ∧
      ¬ (P.k₂ - u.a₁ < u.b - u.b₁ ∧ u.c - u.c₁ + Θ.Θ₃ + u.b₁ < P.k₃) ∧
      ¬ (P.k₃ - u.b₁ < u.c - u.c₁ ∧ u.d + Θ.Θ₄ + u.c₁ < P.k₄) := by rfl

@[simp, grind =] theorem memLevel2Space_iff (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level2ArrivalState) :
    MemLevel2Space P Θ u ↔
      u.a₁ + u.b + u.c + u.d ≤ P.ℓ ∧ u.a₁ ≤ P.k₂ - Θ.Θ₂ ∧
      u.b₁ ≤ min (P.k₃ - Θ.Θ₃) u.b ∧ u.c₁ ≤ min (P.k₄ - Θ.Θ₄) u.c ∧
      ¬ (P.k₂ - u.a₁ < u.b - u.b₁ ∧ u.c - u.c₁ + Θ.Θ₃ + u.b₁ < P.k₃) ∧
      ¬ (P.k₃ - u.b₁ < u.c - u.c₁ ∧ u.d + Θ.Θ₄ + u.c₁ < P.k₄) := by rfl

instance instDecidablePredMemLevel2Space (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    DecidablePred (MemLevel2Space P Θ) :=
  fun u ↦ decidable_of_iff _ (memLevel2Space_iff P Θ u).symm

/-- Exact `ℤ` indicator-minimum characterization of `MemLevel2Space`. -/
theorem memLevel2Space_iff_int_bounds (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (hΘ : IsAdmissibleThresholds P Θ) (u : Level2ArrivalState) :
    MemLevel2Space P Θ u ↔
      u.a₁ + u.b + u.c + u.d ≤ P.ℓ ∧ u.a₁ ≤ P.k₂ - Θ.Θ₂ ∧
      u.b₁ ≤ min (P.k₃ - Θ.Θ₃) u.b ∧ u.c₁ ≤ min (P.k₄ - Θ.Θ₄) u.c ∧
      (if (P.k₂ : ℤ) - u.a₁ < u.b ∧ (u.c : ℤ) - u.c₁ < (P.k₃ : ℤ) - Θ.Θ₃ then
        min ((u.b : ℤ) - (P.k₂ - u.a₁)) ((P.k₃ : ℤ) - (u.c - u.c₁) - Θ.Θ₃) else 0) ≤ u.b₁ ∧
      (if (P.k₃ : ℤ) - u.b₁ < u.c ∧ (u.d : ℤ) < (P.k₄ : ℤ) - Θ.Θ₄ then
        min ((u.c : ℤ) - (P.k₃ - u.b₁)) ((P.k₄ : ℤ) - u.d - Θ.Θ₄) else 0) ≤ u.c₁ := by
  rw [isAdmissibleThresholds_iff] at hΘ; rw [memLevel2Space_iff]
  refine ⟨fun ⟨hℓ, ha₁, hb₁, hc₁, hn₂, hn₃⟩ ↦ ⟨hℓ, ha₁, hb₁, hc₁,
      by split_ifs <;> omega, by split_ifs <;> omega⟩,
    fun ⟨hℓ, ha₁, hb₁, hc₁, hi₂, hi₃⟩ ↦ ⟨hℓ, ha₁, hb₁, hc₁,
      by split_ifs at hi₂ <;> omega, by split_ifs at hi₃ <;> omega⟩⟩

/-- Subtype of valid arrival states observed by a level-2 tagged caller. -/
abbrev Level2Space (P : FourLevelCallCentre) (Θ : FourLevelThresholds) : Type :=
  {u : Level2ArrivalState // MemLevel2Space P Θ u}

instance instInhabitedLevel2Space (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    Inhabited (Level2Space P Θ) := ⟨⟨⟨0, 0, 0, 0, 0, 0⟩, by simp⟩⟩

/-- Finite set of all arrival states in `Level2ArrivalState` satisfying `MemLevel2Space P Θ`. -/
def level2StateFinset (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    Finset Level2ArrivalState :=
  let r := Finset.Iic P.ℓ
  ((((((r ×ˢ r) ×ˢ r) ×ˢ r) ×ˢ r) ×ˢ r).map
    ⟨fun x ↦ ⟨x.1.1.1.1.1, x.1.1.1.1.2, x.1.1.1.2, x.1.1.2, x.1.2, x.2⟩, by
      rintro ⟨⟨⟨⟨⟨a₁, b₁⟩, c₁⟩, d₁⟩, e₁⟩, f₁⟩ ⟨⟨⟨⟨⟨a₂, b₂⟩, c₂⟩, d₂⟩, e₂⟩, f₂⟩ h
      cases h; rfl⟩).filter (MemLevel2Space P Θ)

@[simp, grind =] theorem mem_level2StateFinset (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (u : Level2ArrivalState) :
    u ∈ level2StateFinset P Θ ↔ MemLevel2Space P Θ u := by
  simp only [level2StateFinset, Finset.mem_filter, Finset.mem_map, Finset.mem_product,
    Finset.mem_Iic]
  refine ⟨fun h ↦ h.2, fun hu ↦ ⟨⟨⟨⟨⟨⟨⟨u.a₁, u.b⟩, u.b₁⟩, u.c⟩, u.c₁⟩, u.d⟩, ?_,
    by cases u; rfl⟩, hu⟩⟩
  obtain ⟨hℓ, _, hb₁, hc₁, _, _⟩ := (memLevel2Space_iff P Θ u).mp hu
  dsimp only
  refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩

instance instFintypeLevel2Space (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    Fintype (Level2Space P Θ) :=
  ⟨(level2StateFinset P Θ).attach.map
      ⟨fun x ↦ (⟨x.1, (mem_level2StateFinset P Θ x.1).mp x.2⟩ : Level2Space P Θ), by
        intro x y h
        exact Subtype.ext (congrArg (Subtype.val : Level2Space P Θ → Level2ArrivalState) h)⟩,
    fun x ↦ Finset.mem_map.mpr
      ⟨⟨x.1, (mem_level2StateFinset P Θ x.1).mpr x.2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩⟩

/-- Projection `s ↦ (s.a₁, s.b, s.b₁, s.c, s.c₁, s.d)` from `FourLevelSpace P Θ` to
`Level2Space P Θ`. -/
def projLevel2 {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (s : FourLevelSpace P Θ) : Level2Space P Θ :=
  ⟨⟨s.1.a₁, s.1.b, s.1.b₁, s.1.c, s.1.c₁, s.1.d⟩, by
    have hs := s.2
    rw [memFourLevelSpace_iff, FourLevelState.totalCallers_apply] at hs
    rw [memLevel2Space_iff]; dsimp only; omega⟩

theorem projLevel2_def {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (s : FourLevelSpace P Θ) : (projLevel2 s).1 = ⟨s.1.a₁, s.1.b, s.1.b₁, s.1.c, s.1.c₁, s.1.d⟩ :=
  by rfl

@[simp, grind =] theorem coe_projLevel2 {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (s : FourLevelSpace P Θ) :
    (projLevel2 s : Level2ArrivalState) = ⟨s.1.a₁, s.1.b, s.1.b₁, s.1.c, s.1.c₁, s.1.d⟩ := by rfl

/-- Zero-extension of `g : Level2Space P Θ → ℝ` to `Level2ArrivalState`. -/
def extendLevel2 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (g : Level2Space P Θ → ℝ) (u : Level2ArrivalState) : ℝ :=
  extendArrival (MemLevel2Space P Θ) g u

theorem extendLevel2_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (g : Level2Space P Θ → ℝ) (u : Level2ArrivalState) :
    extendLevel2 P Θ g u = extendArrival (MemLevel2Space P Θ) g u := by rfl

@[simp, grind =] theorem extendLevel2_coe (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (g : Level2Space P Θ → ℝ) (u : Level2Space P Θ) :
    extendLevel2 P Θ g u.1 = g u := extendArrival_coe (MemLevel2Space P Θ) g u

/-- Blocking condition `a₁ + b + c + d = ℓ` for an arriving level-2 tagged caller. -/
def isBlocked2 (P : FourLevelCallCentre) (u : Level2ArrivalState) : Prop :=
  u.a₁ + u.b + u.c + u.d = P.ℓ

theorem isBlocked2_def (P : FourLevelCallCentre) (u : Level2ArrivalState) :
    isBlocked2 P u ↔ u.a₁ + u.b + u.c + u.d = P.ℓ := by rfl

@[simp, grind =] theorem isBlocked2_iff (P : FourLevelCallCentre) (u : Level2ArrivalState) :
    isBlocked2 P u ↔ u.a₁ + u.b + u.c + u.d = P.ℓ := by rfl

instance instDecidablePredIsBlocked2 (P : FourLevelCallCentre) : DecidablePred (isBlocked2 P) :=
  fun u ↦ decidable_of_iff _ (isBlocked2_iff P u).symm

/-- Immediate-service condition `k₂ - a₁ > b - b₁ ∨ k₃ - Θ₃ > c - c₁ + b₁` for an arriving
level-2 tagged caller. -/
def isImmediate2 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level2ArrivalState) : Prop :=
  P.k₂ - u.a₁ > u.b - u.b₁ ∨ P.k₃ - Θ.Θ₃ > u.c - u.c₁ + u.b₁

theorem isImmediate2_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level2ArrivalState) :
    isImmediate2 P Θ u ↔ P.k₂ - u.a₁ > u.b - u.b₁ ∨ P.k₃ - Θ.Θ₃ > u.c - u.c₁ + u.b₁ := by rfl

@[simp, grind =] theorem isImmediate2_iff (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level2ArrivalState) :
    isImmediate2 P Θ u ↔ P.k₂ - u.a₁ > u.b - u.b₁ ∨ P.k₃ - Θ.Θ₃ > u.c - u.c₁ + u.b₁ := by rfl

instance instDecidablePredIsImmediate2 (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    DecidablePred (isImmediate2 P Θ) :=
  fun u ↦ decidable_of_iff _ (isImmediate2_iff P Θ u).symm

/-- Post-arrival state in `Level2ArrivalState` for a level-3 arrival while waiting at level 2. -/
def level2ArrNext3 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level2ArrivalState) : Level2ArrivalState :=
  ⟨u.a₁, u.b, u.b₁, u.c + 1,
    u.c₁ + (if P.k₃ - u.b₁ ≤ u.c - u.c₁ ∧ u.d + Θ.Θ₄ + u.c₁ < P.k₄ then 1 else 0), u.d⟩

theorem level2ArrNext3_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level2ArrivalState) :
    level2ArrNext3 P Θ u = ⟨u.a₁, u.b, u.b₁, u.c + 1,
      u.c₁ + (if P.k₃ - u.b₁ ≤ u.c - u.c₁ ∧ u.d + Θ.Θ₄ + u.c₁ < P.k₄ then 1 else 0), u.d⟩ := by rfl

@[simp, grind =] theorem level2ArrNext3_apply (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level2ArrivalState) :
    level2ArrNext3 P Θ u = ⟨u.a₁, u.b, u.b₁, u.c + 1,
      u.c₁ + (if P.k₃ - u.b₁ ≤ u.c - u.c₁ ∧ u.d + Θ.Θ₄ + u.c₁ < P.k₄ then 1 else 0), u.d⟩ := by rfl

/-- Post-service state in `Level2ArrivalState` for level-2 overflow completion at level 3. -/
def level2SrvOverNext2 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level2ArrivalState) : Level2ArrivalState :=
  ⟨u.a₁, u.b - 1,
    u.b₁ - (if P.k₂ - u.a₁ < u.b - u.b₁ ∧ u.c - u.c₁ + Θ.Θ₃ + u.b₁ = P.k₃ then 0 else 1),
    u.c, u.c₁, u.d⟩

theorem level2SrvOverNext2_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level2ArrivalState) :
    level2SrvOverNext2 P Θ u = ⟨u.a₁, u.b - 1,
      u.b₁ - (if P.k₂ - u.a₁ < u.b - u.b₁ ∧ u.c - u.c₁ + Θ.Θ₃ + u.b₁ = P.k₃ then 0 else 1),
      u.c, u.c₁, u.d⟩ := by rfl

@[simp, grind =] theorem level2SrvOverNext2_apply (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (u : Level2ArrivalState) :
    level2SrvOverNext2 P Θ u = ⟨u.a₁, u.b - 1,
      u.b₁ - (if P.k₂ - u.a₁ < u.b - u.b₁ ∧ u.c - u.c₁ + Θ.Θ₃ + u.b₁ = P.k₃ then 0 else 1),
      u.c, u.c₁, u.d⟩ := by rfl

/-- Post-service state in `Level2ArrivalState` for level-3 same-level completion at level 3. -/
def level2SrvSameNext3 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level2ArrivalState) : Level2ArrivalState :=
  ⟨u.a₁, u.b,
    u.b₁ + (if P.k₂ - u.a₁ < u.b - u.b₁ ∧ u.c - u.c₁ + Θ.Θ₃ + u.b₁ = P.k₃ then 1 else 0),
    u.c - 1, u.c₁, u.d⟩

theorem level2SrvSameNext3_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level2ArrivalState) :
    level2SrvSameNext3 P Θ u = ⟨u.a₁, u.b,
      u.b₁ + (if P.k₂ - u.a₁ < u.b - u.b₁ ∧ u.c - u.c₁ + Θ.Θ₃ + u.b₁ = P.k₃ then 1 else 0),
      u.c - 1, u.c₁, u.d⟩ := by rfl

@[simp, grind =] theorem level2SrvSameNext3_apply (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (u : Level2ArrivalState) :
    level2SrvSameNext3 P Θ u = ⟨u.a₁, u.b,
      u.b₁ + (if P.k₂ - u.a₁ < u.b - u.b₁ ∧ u.c - u.c₁ + Θ.Θ₃ + u.b₁ = P.k₃ then 1 else 0),
      u.c - 1, u.c₁, u.d⟩ := by rfl

/-- Post-service state in `Level2ArrivalState` for level-3 overflow completion at level 4. -/
def level2SrvOverNext3 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level2ArrivalState) : Level2ArrivalState :=
  ⟨u.a₁, u.b, u.b₁, u.c - 1,
    u.c₁ - (if P.k₃ - u.b₁ < u.c - u.c₁ ∧ u.d + Θ.Θ₄ + u.c₁ = P.k₄ then 0 else 1), u.d⟩

theorem level2SrvOverNext3_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level2ArrivalState) :
    level2SrvOverNext3 P Θ u = ⟨u.a₁, u.b, u.b₁, u.c - 1,
      u.c₁ - (if P.k₃ - u.b₁ < u.c - u.c₁ ∧ u.d + Θ.Θ₄ + u.c₁ = P.k₄ then 0 else 1), u.d⟩ := by rfl

@[simp, grind =] theorem level2SrvOverNext3_apply (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (u : Level2ArrivalState) :
    level2SrvOverNext3 P Θ u = ⟨u.a₁, u.b, u.b₁, u.c - 1,
      u.c₁ - (if P.k₃ - u.b₁ < u.c - u.c₁ ∧ u.d + Θ.Θ₄ + u.c₁ = P.k₄ then 0 else 1), u.d⟩ := by rfl

/-- Post-service state in `Level2ArrivalState` for level-4 same-level completion at level 4. -/
def level2SrvSameNext4 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level2ArrivalState) : Level2ArrivalState :=
  ⟨u.a₁, u.b, u.b₁, u.c,
    u.c₁ + (if P.k₃ - u.b₁ < u.c - u.c₁ ∧ u.d + Θ.Θ₄ + u.c₁ = P.k₄ then 1 else 0), u.d - 1⟩

theorem level2SrvSameNext4_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level2ArrivalState) :
    level2SrvSameNext4 P Θ u = ⟨u.a₁, u.b, u.b₁, u.c,
      u.c₁ + (if P.k₃ - u.b₁ < u.c - u.c₁ ∧ u.d + Θ.Θ₄ + u.c₁ = P.k₄ then 1 else 0), u.d - 1⟩ :=
  by rfl

@[simp, grind =] theorem level2SrvSameNext4_apply (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (u : Level2ArrivalState) :
    level2SrvSameNext4 P Θ u = ⟨u.a₁, u.b, u.b₁, u.c,
      u.c₁ + (if P.k₃ - u.b₁ < u.c - u.c₁ ∧ u.d + Θ.Θ₄ + u.c₁ = P.k₄ then 1 else 0), u.d - 1⟩ :=
  by rfl

/-- Transition channel rates for a queued level-2 tagged caller (`Fin 11`). -/
def level2ChanRate (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    Fin 11 → WaitingRegime (fun u : Level2Space P Θ ↦ isBlocked2 P u.1)
      (fun u : Level2Space P Θ ↦ isImmediate2 P Θ u.1) → ℝ
  | 0, w => if w.1.1.a₁ + w.1.1.b + w.1.1.c + w.1.1.d < P.ℓ - 1 then P.«λ₃» else 0
  | 1, w => if w.1.1.a₁ + w.1.1.b + w.1.1.c + w.1.1.d < P.ℓ - 1 then P.«λ₄» else 0
  | 2, w => (w.1.1.a₁ : ℝ) * P.μ₁'
  | 3, w => ((P.k₂ - w.1.1.a₁ : ℕ) : ℝ) * P.μ₂
  | 4, w => (w.1.1.b₁ : ℝ) * P.μ₂'
  | 5, w => (min (P.k₃ - w.1.1.b₁) (w.1.1.c - w.1.1.c₁) : ℝ) * P.μ₃
  | 6, w => (w.1.1.c₁ : ℝ) * P.μ₃'
  | 7, w => (min (P.k₄ - w.1.1.c₁) w.1.1.d : ℝ) * P.μ₄
  | 8, w => ((w.1.1.b - (P.k₂ - w.1.1.a₁ + w.1.1.b₁) : ℕ) : ℝ) * P.θ₂
  | 9, w => ((w.1.1.c - (P.k₃ - w.1.1.b₁ + w.1.1.c₁) : ℕ) : ℝ) * P.θ₃
  | 10, w => ((w.1.1.d - (P.k₄ - w.1.1.c₁) : ℕ) : ℝ) * P.θ₄

/-- Post-transition raw states for a queued level-2 tagged caller (`Fin 11`). -/
def level2ChanNext (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    Fin 11 → WaitingRegime (fun u : Level2Space P Θ ↦ isBlocked2 P u.1)
      (fun u : Level2Space P Θ ↦ isImmediate2 P Θ u.1) → Level2ArrivalState
  | 0, w => level2ArrNext3 P Θ w.1.1
  | 1, w => ⟨w.1.1.a₁, w.1.1.b, w.1.1.b₁, w.1.1.c, w.1.1.c₁, w.1.1.d + 1⟩
  | 2, w => ⟨w.1.1.a₁ - 1, w.1.1.b, w.1.1.b₁, w.1.1.c, w.1.1.c₁, w.1.1.d⟩
  | 3, w => ⟨w.1.1.a₁, w.1.1.b - 1, w.1.1.b₁, w.1.1.c, w.1.1.c₁, w.1.1.d⟩
  | 4, w => level2SrvOverNext2 P Θ w.1.1
  | 5, w => level2SrvSameNext3 P Θ w.1.1
  | 6, w => level2SrvOverNext3 P Θ w.1.1
  | 7, w => level2SrvSameNext4 P Θ w.1.1
  | 8, w => ⟨w.1.1.a₁, w.1.1.b - 1, w.1.1.b₁, w.1.1.c, w.1.1.c₁, w.1.1.d⟩
  | 9, w => ⟨w.1.1.a₁, w.1.1.b, w.1.1.b₁, w.1.1.c - 1, w.1.1.c₁, w.1.1.d⟩
  | 10, w => ⟨w.1.1.a₁, w.1.1.b, w.1.1.b₁, w.1.1.c, w.1.1.c₁, w.1.1.d - 1⟩

private lemma level2ChanRate_nonneg {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) (m : Fin 11)
    (w : WaitingRegime (fun u : Level2Space P Θ ↦ isBlocked2 P u.1)
      (fun u : Level2Space P Θ ↦ isImmediate2 P Θ u.1)) :
    0 ≤ level2ChanRate P Θ m w := by
  obtain ⟨_, _, hl3, hl4, _, hm2, hm3, hm4, hm1', hm2', hm3', _, ht2, ht3, ht4⟩ :=
    nonneg_params_unpack' hP
  have hmem := (memLevel2Space_iff P Θ w.1.1).mp w.1.2
  fin_cases m <;> dsimp [level2ChanRate]
  · split_ifs <;> [exact hl3; exact le_rfl]
  · split_ifs <;> [exact hl4; exact le_rfl]
  · exact mul_nonneg (Nat.cast_nonneg _) hm1'
  · exact mul_nonneg (Nat.cast_nonneg _) hm2
  · exact mul_nonneg (Nat.cast_nonneg _) hm2'
  · exact mul_nonneg (le_min (sub_nonneg.mpr (by exact_mod_cast (by omega : w.1.1.b₁ ≤ P.k₃)))
      (sub_nonneg.mpr (by exact_mod_cast (by omega : w.1.1.c₁ ≤ w.1.1.c)))) hm3
  · exact mul_nonneg (Nat.cast_nonneg _) hm3'
  · exact mul_nonneg (le_min (sub_nonneg.mpr (by exact_mod_cast (by omega : w.1.1.c₁ ≤ P.k₄)))
      (Nat.cast_nonneg _)) hm4
  · exact mul_nonneg (Nat.cast_nonneg _) ht2
  · exact mul_nonneg (Nat.cast_nonneg _) ht3
  · exact mul_nonneg (Nat.cast_nonneg _) ht4

private lemma memLevel2Space_arrNext3 {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    {u : Level2ArrivalState} (hu : MemLevel2Space P Θ u)
    (hcap : u.a₁ + u.b + u.c + u.d < P.ℓ) :
    MemLevel2Space P Θ (level2ArrNext3 P Θ u) := by
  rw [memLevel2Space_iff] at hu ⊢; dsimp [level2ArrNext3]; split_ifs <;> omega

private lemma memLevel2Space_srvOverNext2 {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    {u : Level2ArrivalState} (hu : MemLevel2Space P Θ u) (hb₁ : 0 < u.b₁) :
    MemLevel2Space P Θ (level2SrvOverNext2 P Θ u) := by
  rw [memLevel2Space_iff] at hu ⊢; dsimp [level2SrvOverNext2]; split_ifs <;> omega

private lemma memLevel2Space_srvSameNext3 {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    {u : Level2ArrivalState} (hu : MemLevel2Space P Θ u)
    (hact : 0 < min (P.k₃ - u.b₁) (u.c - u.c₁)) :
    MemLevel2Space P Θ (level2SrvSameNext3 P Θ u) := by
  rw [memLevel2Space_iff] at hu ⊢; dsimp [level2SrvSameNext3]
  by_cases h : P.k₂ - u.a₁ < u.b - u.b₁ ∧ u.c - u.c₁ + Θ.Θ₃ + u.b₁ = P.k₃
  · simp [h]; omega
  · simp [h]; omega

private lemma memLevel2Space_srvOverNext3 {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    {u : Level2ArrivalState} (hu : MemLevel2Space P Θ u) (hc₁ : 0 < u.c₁) :
    MemLevel2Space P Θ (level2SrvOverNext3 P Θ u) := by
  rw [memLevel2Space_iff] at hu ⊢; dsimp [level2SrvOverNext3]; split_ifs <;> omega

private lemma memLevel2Space_srvSameNext4 {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    {u : Level2ArrivalState} (hu : MemLevel2Space P Θ u) (hact : 0 < min (P.k₄ - u.c₁) u.d) :
    MemLevel2Space P Θ (level2SrvSameNext4 P Θ u) := by
  rw [memLevel2Space_iff] at hu ⊢; dsimp [level2SrvSameNext4]
  by_cases h : P.k₃ - u.b₁ < u.c - u.c₁ ∧ u.d + Θ.Θ₄ + u.c₁ = P.k₄
  · simp [h]; omega
  · simp [h]; omega

private lemma level2Chan_active (P : FourLevelCallCentre) (Θ : FourLevelThresholds) (m : Fin 11)
    (w : WaitingRegime (fun u : Level2Space P Θ ↦ isBlocked2 P u.1)
      (fun u : Level2Space P Θ ↦ isImmediate2 P Θ u.1))
    (hr : level2ChanRate P Θ m w ≠ 0) :
    ∃ _ : MemLevel2Space P Θ (level2ChanNext P Θ m w),
      ¬ isBlocked2 P (level2ChanNext P Θ m w) ∧ level2ChanNext P Θ m w ≠ w.1.1 := by
  have hmem : MemLevel2Space P Θ w.1.1 := w.1.2
  have hnb : ¬ isBlocked2 P w.1.1 := w.2.1
  have hni : ¬ isImmediate2 P Θ w.1.1 := w.2.2
  rw [memLevel2Space_iff] at hmem; rw [isBlocked2_iff] at hnb; rw [isImmediate2_iff] at hni
  fin_cases m
  · have hcap : w.1.1.a₁ + w.1.1.b + w.1.1.c + w.1.1.d < P.ℓ - 1 := by
      by_contra hc; dsimp [level2ChanRate] at hr
      exact hr (ite_eq_right_iff.mpr fun h ↦ absurd h hc)
    refine ⟨memLevel2Space_arrNext3 w.1.2 (by omega), ?_, fun heq ↦ ?_⟩
    · rw [isBlocked2_iff]; dsimp [level2ChanNext, level2ArrNext3]; omega
    · have h1 := congrArg Level2ArrivalState.c heq; dsimp [level2ChanNext, level2ArrNext3] at h1
      omega
  · have hcap : w.1.1.a₁ + w.1.1.b + w.1.1.c + w.1.1.d < P.ℓ - 1 := by
      by_contra hc; dsimp [level2ChanRate] at hr
      exact hr (ite_eq_right_iff.mpr fun h ↦ absurd h hc)
    refine ⟨?_, ?_, fun heq ↦ ?_⟩
    · rw [memLevel2Space_iff]; dsimp [level2ChanNext]; omega
    · rw [isBlocked2_iff]; dsimp [level2ChanNext]; omega
    · have h1 := congrArg Level2ArrivalState.d heq; dsimp [level2ChanNext] at h1; omega
  · have hact : 0 < w.1.1.a₁ := nat_mul_ne_zero_pos' hr
    refine ⟨?_, ?_, fun heq ↦ ?_⟩
    · rw [memLevel2Space_iff]; dsimp [level2ChanNext]; omega
    · rw [isBlocked2_iff]; dsimp [level2ChanNext]; omega
    · have h1 := congrArg Level2ArrivalState.a₁ heq; dsimp [level2ChanNext] at h1; omega
  · have hact : 0 < P.k₂ - w.1.1.a₁ := nat_mul_ne_zero_pos' hr
    refine ⟨?_, ?_, fun heq ↦ ?_⟩
    · rw [memLevel2Space_iff]; dsimp [level2ChanNext]; omega
    · rw [isBlocked2_iff]; dsimp [level2ChanNext]; omega
    · have h1 := congrArg Level2ArrivalState.b heq; dsimp [level2ChanNext] at h1; omega
  · have hact : 0 < w.1.1.b₁ := nat_mul_ne_zero_pos' hr
    refine ⟨memLevel2Space_srvOverNext2 w.1.2 hact, ?_, fun heq ↦ ?_⟩
    · rw [isBlocked2_iff]; dsimp [level2ChanNext, level2SrvOverNext2]; omega
    · have h1 := congrArg Level2ArrivalState.b heq
      dsimp [level2ChanNext, level2SrvOverNext2] at h1; omega
  · have hact : 0 < min (P.k₃ - w.1.1.b₁) (w.1.1.c - w.1.1.c₁) := by
      rcases Nat.eq_zero_or_pos (min (P.k₃ - w.1.1.b₁) (w.1.1.c - w.1.1.c₁)) with hm | hm
      · exfalso; dsimp [level2ChanRate] at hr
        have hb₁k₃ : w.1.1.b₁ ≤ P.k₃ := by omega
        have hc₁c : w.1.1.c₁ ≤ w.1.1.c := by omega
        have hmin0 : min ((P.k₃ : ℝ) - w.1.1.b₁) ((w.1.1.c : ℝ) - w.1.1.c₁) = 0 := by
          have := congrArg (Nat.cast (R := ℝ)) hm
          simpa [Nat.cast_min, Nat.cast_sub hb₁k₃, Nat.cast_sub hc₁c] using this
        rw [hmin0, zero_mul] at hr; exact hr rfl
      · exact hm
    refine ⟨memLevel2Space_srvSameNext3 w.1.2 hact, ?_, fun heq ↦ ?_⟩
    · rw [isBlocked2_iff]; dsimp [level2ChanNext, level2SrvSameNext3]; omega
    · have h1 := congrArg Level2ArrivalState.c heq
      dsimp [level2ChanNext, level2SrvSameNext3] at h1; omega
  · have hact : 0 < w.1.1.c₁ := nat_mul_ne_zero_pos' hr
    refine ⟨memLevel2Space_srvOverNext3 w.1.2 hact, ?_, fun heq ↦ ?_⟩
    · rw [isBlocked2_iff]; dsimp [level2ChanNext, level2SrvOverNext3]; omega
    · have h1 := congrArg Level2ArrivalState.c heq
      dsimp [level2ChanNext, level2SrvOverNext3] at h1; omega
  · have hact : 0 < min (P.k₄ - w.1.1.c₁) w.1.1.d := by
      rcases Nat.eq_zero_or_pos (min (P.k₄ - w.1.1.c₁) w.1.1.d) with hm | hm
      · exfalso; dsimp [level2ChanRate] at hr
        have hc₁k₄ : w.1.1.c₁ ≤ P.k₄ := by omega
        have hmin0 : min ((P.k₄ : ℝ) - w.1.1.c₁) w.1.1.d = 0 := by
          have := congrArg (Nat.cast (R := ℝ)) hm
          simpa [Nat.cast_min, Nat.cast_sub hc₁k₄] using this
        rw [hmin0, zero_mul] at hr; exact hr rfl
      · exact hm
    refine ⟨memLevel2Space_srvSameNext4 w.1.2 hact, ?_, fun heq ↦ ?_⟩
    · rw [isBlocked2_iff]; dsimp [level2ChanNext, level2SrvSameNext4]; omega
    · have h1 := congrArg Level2ArrivalState.d heq
      dsimp [level2ChanNext, level2SrvSameNext4] at h1; omega
  · have hact : 0 < w.1.1.b - (P.k₂ - w.1.1.a₁ + w.1.1.b₁) := nat_mul_ne_zero_pos' hr
    refine ⟨?_, ?_, fun heq ↦ ?_⟩
    · rw [memLevel2Space_iff]; dsimp [level2ChanNext]; omega
    · rw [isBlocked2_iff]; dsimp [level2ChanNext]; omega
    · have h1 := congrArg Level2ArrivalState.b heq; dsimp [level2ChanNext] at h1; omega
  · have hact : 0 < w.1.1.c - (P.k₃ - w.1.1.b₁ + w.1.1.c₁) := nat_mul_ne_zero_pos' hr
    refine ⟨?_, ?_, fun heq ↦ ?_⟩
    · rw [memLevel2Space_iff]; dsimp [level2ChanNext]; omega
    · rw [isBlocked2_iff]; dsimp [level2ChanNext]; omega
    · have h1 := congrArg Level2ArrivalState.c heq; dsimp [level2ChanNext] at h1; omega
  · have hact : 0 < w.1.1.d - (P.k₄ - w.1.1.c₁) := nat_mul_ne_zero_pos' hr
    refine ⟨?_, ?_, fun heq ↦ ?_⟩
    · rw [memLevel2Space_iff]; dsimp [level2ChanNext]; omega
    · rw [isBlocked2_iff]; dsimp [level2ChanNext]; omega
    · have h1 := congrArg Level2ArrivalState.d heq; dsimp [level2ChanNext] at h1; omega

/-- Conditional probability `Ξ²` that an arriving level-2 tagged caller enters service within `y`
time units given arrival state `u ∈ Level2Space P Θ`. -/
noncomputable def taggedWaitingProb2 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (y : ℝ) (u : Level2Space P Θ) : ℝ :=
  threeRegimeWaitingProb (fun v : Level2Space P Θ ↦ isBlocked2 P v.1)
    (fun v : Level2Space P Θ ↦ isImmediate2 P Θ v.1)
    (channelWaitingMatrix (MemLevel2Space P Θ) _ _ (level2ChanRate P Θ) (level2ChanNext P Θ))
    (channelServiceRate (MemLevel2Space P Θ) _ _ (level2ChanRate P Θ) (level2ChanNext P Θ))
    P.θ₂ y u

theorem taggedWaitingProb2_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (y : ℝ) (u : Level2Space P Θ) :
    taggedWaitingProb2 P Θ y u =
      threeRegimeWaitingProb (fun v : Level2Space P Θ ↦ isBlocked2 P v.1)
        (fun v : Level2Space P Θ ↦ isImmediate2 P Θ v.1)
        (channelWaitingMatrix (MemLevel2Space P Θ) _ _ (level2ChanRate P Θ) (level2ChanNext P Θ))
        (channelServiceRate (MemLevel2Space P Θ) _ _ (level2ChanRate P Θ) (level2ChanNext P Θ))
        P.θ₂ y u := by rfl

@[grind =] theorem taggedWaitingProb2_of_isBlocked (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (y : ℝ) {u : Level2Space P Θ} (hb : isBlocked2 P u.1) :
    taggedWaitingProb2 P Θ y u = 0 := by
  rw [taggedWaitingProb2_def]
  exact threeRegimeWaitingProb_of_isBlocked _ _ _ _ _ _ (by exact hb)

@[grind =] theorem taggedWaitingProb2_of_isImmediate (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (y : ℝ) {u : Level2Space P Θ}
    (hb : ¬ isBlocked2 P u.1) (hi : isImmediate2 P Θ u.1) :
    taggedWaitingProb2 P Θ y u = 1 := by
  rw [taggedWaitingProb2_def]
  exact threeRegimeWaitingProb_of_isImmediate _ _ _ _ _ _ (by exact hb) (by exact hi)

/-- Unilateral real Laplace transform `Ξ̃²` of `y ↦ taggedWaitingProb2 P Θ y u`. -/
noncomputable def taggedWaitingLaplace2 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (s : ℝ) (u : Level2Space P Θ) : ℝ :=
  LaplaceTransform.realLaplaceTransform (fun y ↦ taggedWaitingProb2 P Θ y u) s

theorem taggedWaitingLaplace2_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (s : ℝ) (u : Level2Space P Θ) :
    taggedWaitingLaplace2 P Θ s u =
      LaplaceTransform.realLaplaceTransform (fun y ↦ taggedWaitingProb2 P Θ y u) s := by rfl

private lemma taggedWaitingLaplace2_eq_threeRegime (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (s : ℝ) :
    taggedWaitingLaplace2 P Θ s = threeRegimeWaitingLaplace
      (fun v : Level2Space P Θ ↦ isBlocked2 P v.1)
      (fun v : Level2Space P Θ ↦ isImmediate2 P Θ v.1)
      (channelWaitingMatrix (MemLevel2Space P Θ) _ _ (level2ChanRate P Θ) (level2ChanNext P Θ))
      (channelServiceRate (MemLevel2Space P Θ) _ _ (level2ChanRate P Θ) (level2ChanNext P Θ))
      P.θ₂ s := by
  ext u
  rw [taggedWaitingLaplace2_def, threeRegimeWaitingLaplace_def]
  simp only [taggedWaitingProb2_def]

@[grind =] theorem taggedWaitingLaplace2_of_isBlocked (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (s : ℝ) {u : Level2Space P Θ} (hb : isBlocked2 P u.1) :
    taggedWaitingLaplace2 P Θ s u = 0 := by
  rw [taggedWaitingLaplace2_eq_threeRegime]
  exact threeRegimeWaitingLaplace_of_isBlocked _ _ _ _ _ _ (by exact hb)

theorem taggedWaitingLaplace2_of_isImmediate (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    {s : ℝ} (hs : 0 < s) {u : Level2Space P Θ}
    (hb : ¬ isBlocked2 P u.1) (hi : isImmediate2 P Θ u.1) :
    taggedWaitingLaplace2 P Θ s u = 1 / s := by
  rw [taggedWaitingLaplace2_eq_threeRegime]
  exact threeRegimeWaitingLaplace_of_isImmediate _ _ _ _ _ hs (by exact hb) (by exact hi)

/-- Eventual service probability `lim_{y → ∞} Ξ²(Θ, y)` for a level-2 tagged caller. -/
noncomputable def taggedEventualServiceProb2 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level2Space P Θ) : ℝ :=
  threeRegimeEventualServiceProb (fun v : Level2Space P Θ ↦ isBlocked2 P v.1)
    (fun v : Level2Space P Θ ↦ isImmediate2 P Θ v.1)
    (channelWaitingMatrix (MemLevel2Space P Θ) _ _ (level2ChanRate P Θ) (level2ChanNext P Θ))
    (channelServiceRate (MemLevel2Space P Θ) _ _ (level2ChanRate P Θ) (level2ChanNext P Θ)) P.θ₂ u

theorem taggedEventualServiceProb2_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level2Space P Θ) :
    taggedEventualServiceProb2 P Θ u =
      threeRegimeEventualServiceProb (fun v : Level2Space P Θ ↦ isBlocked2 P v.1)
        (fun v : Level2Space P Θ ↦ isImmediate2 P Θ v.1)
        (channelWaitingMatrix (MemLevel2Space P Θ) _ _ (level2ChanRate P Θ) (level2ChanNext P Θ))
        (channelServiceRate (MemLevel2Space P Θ) _ _ (level2ChanRate P Θ) (level2ChanNext P Θ))
        P.θ₂ u := by rfl

/-- Eventual loss-or-abandonment probability for a level-2 tagged caller. -/
noncomputable def taggedEventualLossProb2 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level2Space P Θ) : ℝ :=
  threeRegimeEventualLossProb (fun v : Level2Space P Θ ↦ isBlocked2 P v.1)
    (fun v : Level2Space P Θ ↦ isImmediate2 P Θ v.1)
    (channelWaitingMatrix (MemLevel2Space P Θ) _ _ (level2ChanRate P Θ) (level2ChanNext P Θ))
    (channelServiceRate (MemLevel2Space P Θ) _ _ (level2ChanRate P Θ) (level2ChanNext P Θ)) P.θ₂ u

theorem taggedEventualLossProb2_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : Level2Space P Θ) :
    taggedEventualLossProb2 P Θ u =
      threeRegimeEventualLossProb (fun v : Level2Space P Θ ↦ isBlocked2 P v.1)
        (fun v : Level2Space P Θ ↦ isImmediate2 P Θ v.1)
        (channelWaitingMatrix (MemLevel2Space P Θ) _ _ (level2ChanRate P Θ) (level2ChanNext P Θ))
        (channelServiceRate (MemLevel2Space P Θ) _ _ (level2ChanRate P Θ) (level2ChanNext P Θ))
        P.θ₂ u := by rfl

/-- Numerator `ξ²` of the level-2 tagged-caller Laplace equation for an observable `g`. -/
def level2LaplaceNumer (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (g : Level2Space P Θ → ℝ) (u : Level2ArrivalState) : ℝ :=
  (if u.a₁ + u.b + u.c + u.d < P.ℓ - 1 then
    P.«λ₃» * extendLevel2 P Θ g (level2ArrNext3 P Θ u) +
    P.«λ₄» * extendLevel2 P Θ g ⟨u.a₁, u.b, u.b₁, u.c, u.c₁, u.d + 1⟩ else 0) +
  (u.a₁ : ℝ) * P.μ₁' * extendLevel2 P Θ g ⟨u.a₁ - 1, u.b, u.b₁, u.c, u.c₁, u.d⟩ +
  ((P.k₂ - u.a₁ : ℕ) : ℝ) * P.μ₂ * extendLevel2 P Θ g ⟨u.a₁, u.b - 1, u.b₁, u.c, u.c₁, u.d⟩ +
  (u.b₁ : ℝ) * P.μ₂' * extendLevel2 P Θ g (level2SrvOverNext2 P Θ u) +
  (min (P.k₃ - u.b₁) (u.c - u.c₁) : ℝ) * P.μ₃ * extendLevel2 P Θ g (level2SrvSameNext3 P Θ u) +
  (u.c₁ : ℝ) * P.μ₃' * extendLevel2 P Θ g (level2SrvOverNext3 P Θ u) +
  (min (P.k₄ - u.c₁) u.d : ℝ) * P.μ₄ * extendLevel2 P Θ g (level2SrvSameNext4 P Θ u) +
  ((u.b - (P.k₂ - u.a₁ + u.b₁) : ℕ) : ℝ) * P.θ₂ *
    extendLevel2 P Θ g ⟨u.a₁, u.b - 1, u.b₁, u.c, u.c₁, u.d⟩ +
  ((u.c - (P.k₃ - u.b₁ + u.c₁) : ℕ) : ℝ) * P.θ₃ *
    extendLevel2 P Θ g ⟨u.a₁, u.b, u.b₁, u.c - 1, u.c₁, u.d⟩ +
  ((u.d - (P.k₄ - u.c₁) : ℕ) : ℝ) * P.θ₄ *
    extendLevel2 P Θ g ⟨u.a₁, u.b, u.b₁, u.c, u.c₁, u.d - 1⟩

theorem level2LaplaceNumer_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (g : Level2Space P Θ → ℝ) (u : Level2ArrivalState) :
    level2LaplaceNumer P Θ g u =
      (if u.a₁ + u.b + u.c + u.d < P.ℓ - 1 then
        P.«λ₃» * extendLevel2 P Θ g (level2ArrNext3 P Θ u) +
        P.«λ₄» * extendLevel2 P Θ g ⟨u.a₁, u.b, u.b₁, u.c, u.c₁, u.d + 1⟩ else 0) +
      (u.a₁ : ℝ) * P.μ₁' * extendLevel2 P Θ g ⟨u.a₁ - 1, u.b, u.b₁, u.c, u.c₁, u.d⟩ +
      ((P.k₂ - u.a₁ : ℕ) : ℝ) * P.μ₂ * extendLevel2 P Θ g ⟨u.a₁, u.b - 1, u.b₁, u.c, u.c₁, u.d⟩ +
      (u.b₁ : ℝ) * P.μ₂' * extendLevel2 P Θ g (level2SrvOverNext2 P Θ u) +
      (min (P.k₃ - u.b₁) (u.c - u.c₁) : ℝ) * P.μ₃ *
        extendLevel2 P Θ g (level2SrvSameNext3 P Θ u) +
      (u.c₁ : ℝ) * P.μ₃' * extendLevel2 P Θ g (level2SrvOverNext3 P Θ u) +
      (min (P.k₄ - u.c₁) u.d : ℝ) * P.μ₄ * extendLevel2 P Θ g (level2SrvSameNext4 P Θ u) +
      ((u.b - (P.k₂ - u.a₁ + u.b₁) : ℕ) : ℝ) * P.θ₂ *
        extendLevel2 P Θ g ⟨u.a₁, u.b - 1, u.b₁, u.c, u.c₁, u.d⟩ +
      ((u.c - (P.k₃ - u.b₁ + u.c₁) : ℕ) : ℝ) * P.θ₃ *
        extendLevel2 P Θ g ⟨u.a₁, u.b, u.b₁, u.c - 1, u.c₁, u.d⟩ +
      ((u.d - (P.k₄ - u.c₁) : ℕ) : ℝ) * P.θ₄ *
        extendLevel2 P Θ g ⟨u.a₁, u.b, u.b₁, u.c, u.c₁, u.d - 1⟩ := by rfl

/-- Denominator `ψ²` of the level-2 tagged-caller Laplace equation. -/
def level2LaplaceDenom (P : FourLevelCallCentre) (s : ℝ) (u : Level2ArrivalState) : ℝ :=
  (if u.a₁ + u.b + u.c + u.d < P.ℓ - 1 then P.«λ₃» + P.«λ₄» else 0) +
  (u.a₁ : ℝ) * P.μ₁' + ((P.k₂ - u.a₁ : ℕ) : ℝ) * P.μ₂ + (u.b₁ : ℝ) * P.μ₂' +
  (u.c₁ : ℝ) * P.μ₃' + (min (u.c - u.c₁) (P.k₃ - u.b₁) : ℝ) * P.μ₃ +
  (min u.d (P.k₄ - u.c₁) : ℝ) * P.μ₄ +
  ((u.b + 1 - (P.k₂ - u.a₁ + u.b₁) : ℕ) : ℝ) * P.θ₂ +
  ((u.c - (P.k₃ - u.b₁ + u.c₁) : ℕ) : ℝ) * P.θ₃ +
  ((u.d - (P.k₄ - u.c₁) : ℕ) : ℝ) * P.θ₄ + s

theorem level2LaplaceDenom_def (P : FourLevelCallCentre) (s : ℝ) (u : Level2ArrivalState) :
    level2LaplaceDenom P s u =
      (if u.a₁ + u.b + u.c + u.d < P.ℓ - 1 then P.«λ₃» + P.«λ₄» else 0) +
      (u.a₁ : ℝ) * P.μ₁' + ((P.k₂ - u.a₁ : ℕ) : ℝ) * P.μ₂ + (u.b₁ : ℝ) * P.μ₂' +
      (u.c₁ : ℝ) * P.μ₃' + (min (u.c - u.c₁) (P.k₃ - u.b₁) : ℝ) * P.μ₃ +
      (min u.d (P.k₄ - u.c₁) : ℝ) * P.μ₄ +
      ((u.b + 1 - (P.k₂ - u.a₁ + u.b₁) : ℕ) : ℝ) * P.θ₂ +
      ((u.c - (P.k₃ - u.b₁ + u.c₁) : ℕ) : ℝ) * P.θ₃ +
      ((u.d - (P.k₄ - u.c₁) : ℕ) : ℝ) * P.θ₄ + s := by rfl

@[simp, grind =] theorem level2LaplaceDenom_apply (P : FourLevelCallCentre) (s : ℝ)
    (u : Level2ArrivalState) :
    level2LaplaceDenom P s u =
      (if u.a₁ + u.b + u.c + u.d < P.ℓ - 1 then P.«λ₃» + P.«λ₄» else 0) +
      (u.a₁ : ℝ) * P.μ₁' + ((P.k₂ - u.a₁ : ℕ) : ℝ) * P.μ₂ + (u.b₁ : ℝ) * P.μ₂' +
      (u.c₁ : ℝ) * P.μ₃' + (min (u.c - u.c₁) (P.k₃ - u.b₁) : ℝ) * P.μ₃ +
      (min u.d (P.k₄ - u.c₁) : ℝ) * P.μ₄ +
      ((u.b + 1 - (P.k₂ - u.a₁ + u.b₁) : ℕ) : ℝ) * P.θ₂ +
      ((u.c - (P.k₃ - u.b₁ + u.c₁) : ℕ) : ℝ) * P.θ₃ +
      ((u.d - (P.k₄ - u.c₁) : ℕ) : ℝ) * P.θ₄ + s := by rfl

theorem taggedWaitingProb2_bounds {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {y : ℝ} (hy : 0 ≤ y) (u : Level2Space P Θ) :
    0 ≤ taggedWaitingProb2 P Θ y u ∧ taggedWaitingProb2 P Θ y u ≤ 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hθ₂, _, _⟩ := nonneg_params_unpack' hP
  have hRate := level2ChanRate_nonneg hP Θ
  exact threeRegimeWaitingProb_bounds (fun a b _ ↦ channelWaitingMatrix_nonneg _ hRate a b)
    (channelServiceRate_nonneg _ hRate) hθ₂ hy u

theorem monotoneOn_taggedWaitingProb2 {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) (u : Level2Space P Θ) :
    MonotoneOn (fun y ↦ taggedWaitingProb2 P Θ y u) (Ici 0) :=
  monotoneOn_threeRegimeWaitingProb P.θ₂
    (fun a b _ ↦ channelWaitingMatrix_nonneg _ (level2ChanRate_nonneg hP Θ) a b)
    (channelServiceRate_nonneg _ (level2ChanRate_nonneg hP Θ)) u

theorem tendsto_taggedWaitingProb2_atTop {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (hθ₂ : 0 < P.θ₂) (Θ : FourLevelThresholds)
    (u : Level2Space P Θ) :
    Tendsto (fun y ↦ taggedWaitingProb2 P Θ y u) atTop
      (𝓝 (taggedEventualServiceProb2 P Θ u)) ∧
    taggedEventualServiceProb2 P Θ u = 1 - taggedEventualLossProb2 P Θ u :=
  tendsto_threeRegimeWaitingProb_atTop
    (fun a b _ ↦ channelWaitingMatrix_nonneg _ (level2ChanRate_nonneg hP Θ) a b)
    (channelServiceRate_nonneg _ (level2ChanRate_nonneg hP Θ)) hθ₂ u

private lemma sum_fin11 (f : Fin 11 → ℝ) :
    ∑ m : Fin 11, f m = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  have h : ∑ m : Fin 11, f m =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + f 10))))))))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
  rw [h]; ring

private lemma level2_sum_eq (P : FourLevelCallCentre) (Θ : FourLevelThresholds) (s : ℝ)
    (g : Level2Space P Θ → ℝ)
    (w : WaitingRegime (fun u : Level2Space P Θ ↦ isBlocked2 P u.1)
      (fun u : Level2Space P Θ ↦ isImmediate2 P Θ u.1)) :
    (∑ m : Fin 11, level2ChanRate P Θ m w *
        extendArrival (MemLevel2Space P Θ) g (level2ChanNext P Θ m w)) =
      level2LaplaceNumer P Θ g w.1.1 ∧
    (∑ m : Fin 11, level2ChanRate P Θ m w) + P.θ₂ + s = level2LaplaceDenom P s w.1.1 := by
  have hmem := (memLevel2Space_iff P Θ w.1.1).mp w.1.2
  have hni : ¬ isImmediate2 P Θ w.1.1 := w.2.2
  rw [isImmediate2_iff] at hni
  have hb_sub : (w.1.1.b - (P.k₂ - w.1.1.a₁ + w.1.1.b₁) : ℕ) + 1 =
      w.1.1.b + 1 - (P.k₂ - w.1.1.a₁ + w.1.1.b₁) := by omega
  have hb_cast : (((w.1.1.b + 1 - (P.k₂ - w.1.1.a₁ + w.1.1.b₁) : ℕ) : ℝ)) =
      ((w.1.1.b - (P.k₂ - w.1.1.a₁ + w.1.1.b₁) : ℕ) : ℝ) + 1 := by exact_mod_cast hb_sub.symm
  have hmin3 : min ((P.k₃ : ℝ) - w.1.1.b₁) ((w.1.1.c : ℝ) - w.1.1.c₁) =
      min ((w.1.1.c : ℝ) - w.1.1.c₁) (P.k₃ - w.1.1.b₁) := min_comm _ _
  have hmin4 : min ((P.k₄ : ℝ) - w.1.1.c₁) w.1.1.d = min (w.1.1.d : ℝ) (P.k₄ - w.1.1.c₁) :=
    min_comm _ _
  refine ⟨?_, ?_⟩
  · rw [sum_fin11]
    simp only [level2ChanRate, level2ChanNext, level2LaplaceNumer, extendLevel2_def]
    split_ifs <;> ring
  · rw [sum_fin11]
    simp only [level2ChanRate, level2LaplaceDenom, hb_cast, hmin3, hmin4]
    split_ifs <;> ring

/-- Complete piecewise rational Laplace characterization of `taggedWaitingLaplace2` for `0 < s`. -/
theorem taggedWaitingLaplace2_eq {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {s : ℝ} (hs : 0 < s) (u : Level2Space P Θ) :
    taggedWaitingLaplace2 P Θ s u =
      if isBlocked2 P u.1 then 0
      else if isImmediate2 P Θ u.1 then 1 / s
      else level2LaplaceNumer P Θ (taggedWaitingLaplace2 P Θ s) u.1 /
        level2LaplaceDenom P s u.1 := by
  split_ifs with hb hi
  · exact taggedWaitingLaplace2_of_isBlocked P Θ s hb
  · exact taggedWaitingLaplace2_of_isImmediate P Θ hs hb hi
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hθ₂, _, _⟩ := nonneg_params_unpack' hP
    have hwait := channelThreeRegimeLaplace_of_waiting (level2ChanRate_nonneg hP Θ) hθ₂
      (level2Chan_active P Θ) hs (by exact hb) (by exact hi)
    have hfun := taggedWaitingLaplace2_eq_threeRegime P Θ s
    rw [congrFun hfun u, hwait, ← hfun]
    obtain ⟨hnum, hden⟩ := level2_sum_eq P Θ s (taggedWaitingLaplace2 P Θ s) ⟨u, ⟨hb, hi⟩⟩
    rw [hnum, hden]

/-- Uniqueness of the level-2 piecewise rational Laplace system for `0 < s`. -/
theorem eq_taggedWaitingLaplace2_of_piecewise {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {s : ℝ} (hs : 0 < s)
    {g : Level2Space P Θ → ℝ}
    (hg : ∀ u : Level2Space P Θ, g u =
      if isBlocked2 P u.1 then 0
      else if isImmediate2 P Θ u.1 then 1 / s
      else level2LaplaceNumer P Θ g u.1 / level2LaplaceDenom P s u.1) :
    g = taggedWaitingLaplace2 P Θ s := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hθ₂, _, _⟩ := nonneg_params_unpack' hP
  have heq : g = threeRegimeWaitingLaplace
      (fun v : Level2Space P Θ ↦ isBlocked2 P v.1)
      (fun v : Level2Space P Θ ↦ isImmediate2 P Θ v.1)
      (channelWaitingMatrix (MemLevel2Space P Θ) _ _ (level2ChanRate P Θ) (level2ChanNext P Θ))
      (channelServiceRate (MemLevel2Space P Θ) _ _ (level2ChanRate P Θ) (level2ChanNext P Θ))
      P.θ₂ s := by
    refine eq_channelThreeRegimeLaplace_of_piecewise (level2ChanRate_nonneg hP Θ) hθ₂
      (level2Chan_active P Θ) hs
      (fun u hb ↦ by rw [hg u, ite_eq_left_iff.mpr (fun h ↦ absurd hb h)])
      (fun u hb hi ↦ by
        rw [hg u, ite_eq_right_iff.mpr (fun h ↦ absurd h hb),
          ite_eq_left_iff.mpr (fun h ↦ absurd hi h)])
      (fun u hb hi ↦ ?_)
    intro w; obtain ⟨hnum, hden⟩ := level2_sum_eq P Θ s g w
    rw [hg u, ite_eq_right_iff.mpr (fun h ↦ absurd h hb),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hi), ← hnum, ← hden]
  rw [heq, ← taggedWaitingLaplace2_eq_threeRegime]

/-- Immediate-service offset counterexample on `table4Example1` (`k₃ = 2, k₄ = 2, ℓ = 10`) with
`Θ = (0, 0, 0)`: in the reachable arrival state `u = (0, 2, 0, 2, 1, 0)`, level 3 has two callers
(`c = 2`), one of whom has overflowed to level 4 (`c₁ = 1`), leaving one unreserved level-3 agent
free (`c - c₁ + b₁ = 1 < 2 = k₃ - Θ₃`, so `isImmediate2` holds and the tagged caller enters
service immediately), whereas the unoffset condition `k₃ - Θ₃ > c + b₁` evaluates to `2 > 2`
(`False`). -/
theorem level2LiteralImmediate_false_table4Example1 :
    let P := table4Example1
    let Θ := zeroFourLevelThresholds
    let u : Level2ArrivalState := ⟨0, 2, 0, 2, 1, 0⟩
    HasPositiveFourLevelParams P ∧ IsAdmissibleThresholds P Θ ∧
    MemLevel2Space P Θ u ∧ ¬ isBlocked2 P u ∧ isImmediate2 P Θ u ∧
    ¬ (P.k₃ - Θ.Θ₃ > u.c + u.b₁) := by
  refine ⟨hasPositiveFourLevelParams_table4Example1,
    isAdmissibleThresholds_zero table4Example1, ?_⟩
  simp [MemLevel2Space, isBlocked2, isImmediate2, table4Example1_def, zeroFourLevelThresholds_def]

/-! ### 2. Level-1 tagged caller waiting-time distribution and Laplace equations -/

/-- Blocking condition `a + b + c + d = ℓ` for an arriving level-1 tagged caller on
`FourLevelSpace P Θ`. -/
def isBlocked1 (P : FourLevelCallCentre) (s : FourLevelState) : Prop := s.totalCallers = P.ℓ

@[simp, grind =] theorem isBlocked1_iff (P : FourLevelCallCentre) (s : FourLevelState) :
    isBlocked1 P s ↔ s.totalCallers = P.ℓ := by rfl

instance instDecidablePredIsBlocked1 (P : FourLevelCallCentre) : DecidablePred (isBlocked1 P) :=
  fun s ↦ decidable_of_iff _ (isBlocked1_iff P s).symm

/-- Immediate-service condition `k₁ > a - a₁ ∨ k₂ - Θ₂ > b - b₁ + a₁` for an arriving level-1
tagged caller on `FourLevelSpace P Θ`. -/
def isImmediate1 (P : FourLevelCallCentre) (Θ : FourLevelThresholds) (s : FourLevelState) : Prop :=
  P.k₁ > s.a - s.a₁ ∨ P.k₂ - Θ.Θ₂ > s.b - s.b₁ + s.a₁

@[simp, grind =] theorem isImmediate1_iff (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (s : FourLevelState) :
    isImmediate1 P Θ s ↔ P.k₁ > s.a - s.a₁ ∨ P.k₂ - Θ.Θ₂ > s.b - s.b₁ + s.a₁ := by rfl

instance instDecidablePredIsImmediate1 (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    DecidablePred (isImmediate1 P Θ) :=
  fun s ↦ decidable_of_iff _ (isImmediate1_iff P Θ s).symm

/-- Transition channel rates for a queued level-1 tagged caller (`Fin 14`). -/
def level1ChanRate (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    Fin 14 → WaitingRegime (fun s : FourLevelSpace P Θ ↦ isBlocked1 P s.1)
      (fun s : FourLevelSpace P Θ ↦ isImmediate1 P Θ s.1) → ℝ
  | 0, w => if w.1.1.totalCallers < P.ℓ - 1 then P.«λ₂» else 0
  | 1, w => if w.1.1.totalCallers < P.ℓ - 1 then P.«λ₃» else 0
  | 2, w => if w.1.1.totalCallers < P.ℓ - 1 then P.«λ₄» else 0
  | 3, _ => (P.k₁ : ℝ) * P.μ₁
  | 4, w => (w.1.1.a₁ : ℝ) * P.μ₁'
  | 5, w => (inServiceSame2 P w.1.1 : ℝ) * P.μ₂
  | 6, w => (w.1.1.b₁ : ℝ) * P.μ₂'
  | 7, w => (inServiceSame3 P w.1.1 : ℝ) * P.μ₃
  | 8, w => (w.1.1.c₁ : ℝ) * P.μ₃'
  | 9, w => (inServiceSame4 P w.1.1 : ℝ) * P.μ₄
  | 10, w => (queueCount1 P w.1.1 : ℝ) * P.θ₁
  | 11, w => (queueCount2 P w.1.1 : ℝ) * P.θ₂
  | 12, w => (queueCount3 P w.1.1 : ℝ) * P.θ₃
  | 13, w => (queueCount4 P w.1.1 : ℝ) * P.θ₄

/-- Post-transition raw states for a queued level-1 tagged caller (`Fin 14`), reusing the
verified transitions from `FourLevelState`. -/
def level1ChanNext (P : FourLevelCallCentre) (Θ : FourLevelThresholds) :
    Fin 14 → WaitingRegime (fun s : FourLevelSpace P Θ ↦ isBlocked1 P s.1)
      (fun s : FourLevelSpace P Θ ↦ isImmediate1 P Θ s.1) → FourLevelState
  | 0, w => arrNext2 P Θ w.1.1
  | 1, w => arrNext3 P Θ w.1.1
  | 2, w => arrNext4 w.1.1
  | 3, w => srvSameNext1 w.1.1
  | 4, w => srvOverNext1 P Θ w.1.1
  | 5, w => srvSameNext2 P Θ w.1.1
  | 6, w => srvOverNext2 P Θ w.1.1
  | 7, w => srvSameNext3 P Θ w.1.1
  | 8, w => srvOverNext3 P Θ w.1.1
  | 9, w => srvSameNext4 P Θ w.1.1
  | 10, w => abNext1 w.1.1
  | 11, w => abNext2 w.1.1
  | 12, w => abNext3 w.1.1
  | 13, w => abNext4 w.1.1

private lemma level1ChanRate_nonneg {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) (m : Fin 14)
    (w : WaitingRegime (fun s : FourLevelSpace P Θ ↦ isBlocked1 P s.1)
      (fun s : FourLevelSpace P Θ ↦ isImmediate1 P Θ s.1)) :
    0 ≤ level1ChanRate P Θ m w := by
  obtain ⟨_, hl2, hl3, hl4, hm1, hm2, hm3, hm4, hm1', hm2', hm3', ht1, ht2, ht3, ht4⟩ :=
    nonneg_params_unpack' hP
  fin_cases m <;> dsimp [level1ChanRate]
  · split_ifs <;> [exact hl2; exact le_rfl]
  · split_ifs <;> [exact hl3; exact le_rfl]
  · split_ifs <;> [exact hl4; exact le_rfl]
  · exact mul_nonneg (Nat.cast_nonneg _) hm1
  · exact mul_nonneg (Nat.cast_nonneg _) hm1'
  · exact mul_nonneg (Nat.cast_nonneg _) hm2
  · exact mul_nonneg (Nat.cast_nonneg _) hm2'
  · exact mul_nonneg (Nat.cast_nonneg _) hm3
  · exact mul_nonneg (Nat.cast_nonneg _) hm3'
  · exact mul_nonneg (Nat.cast_nonneg _) hm4
  · exact mul_nonneg (Nat.cast_nonneg _) ht1
  · exact mul_nonneg (Nat.cast_nonneg _) ht2
  · exact mul_nonneg (Nat.cast_nonneg _) ht3
  · exact mul_nonneg (Nat.cast_nonneg _) ht4

private lemma level1Chan_active (P : FourLevelCallCentre) (Θ : FourLevelThresholds) (m : Fin 14)
    (w : WaitingRegime (fun s : FourLevelSpace P Θ ↦ isBlocked1 P s.1)
      (fun s : FourLevelSpace P Θ ↦ isImmediate1 P Θ s.1))
    (hr : level1ChanRate P Θ m w ≠ 0) :
    ∃ _ : MemFourLevelSpace P Θ (level1ChanNext P Θ m w),
      ¬ isBlocked1 P (level1ChanNext P Θ m w) ∧ level1ChanNext P Θ m w ≠ w.1.1 := by
  have hmem := w.1.2
  have hmem' := (memFourLevelSpace_iff P Θ w.1.1).mp hmem
  have hℓ : w.1.1.a + w.1.1.b + w.1.1.c + w.1.1.d ≤ P.ℓ := by
    simpa [FourLevelState.totalCallers_apply] using hmem'.1
  have hnb : ¬ (w.1.1.a + w.1.1.b + w.1.1.c + w.1.1.d = P.ℓ) := by
    simpa [isBlocked1_iff, FourLevelState.totalCallers_apply] using w.2.1
  have hni : ¬ isImmediate1 P Θ w.1.1 := w.2.2
  rw [isImmediate1_iff] at hni
  fin_cases m
  · have hcap : w.1.1.totalCallers < P.ℓ - 1 := by
      by_contra hc; dsimp [level1ChanRate] at hr
      exact hr (ite_eq_right_iff.mpr fun h ↦ absurd h hc)
    refine ⟨memFourLevelSpace_arrNext2 hmem (by omega), ?_, arrNext2_ne_self P Θ w.1.1⟩
    rw [isBlocked1_iff]; dsimp [level1ChanNext]
    rw [arrNext2_apply, FourLevelState.totalCallers_apply]
    rw [FourLevelState.totalCallers_apply] at hcap; dsimp only; omega
  · have hcap : w.1.1.totalCallers < P.ℓ - 1 := by
      by_contra hc; dsimp [level1ChanRate] at hr
      exact hr (ite_eq_right_iff.mpr fun h ↦ absurd h hc)
    refine ⟨memFourLevelSpace_arrNext3 hmem (by omega), ?_, arrNext3_ne_self P Θ w.1.1⟩
    rw [isBlocked1_iff]; dsimp [level1ChanNext]
    rw [arrNext3_apply, FourLevelState.totalCallers_apply]
    rw [FourLevelState.totalCallers_apply] at hcap; dsimp only; omega
  · have hcap : w.1.1.totalCallers < P.ℓ - 1 := by
      by_contra hc; dsimp [level1ChanRate] at hr
      exact hr (ite_eq_right_iff.mpr fun h ↦ absurd h hc)
    refine ⟨memFourLevelSpace_arrNext4 hmem (by omega), ?_, arrNext4_ne_self w.1.1⟩
    rw [isBlocked1_iff]; dsimp [level1ChanNext]
    rw [arrNext4_apply, FourLevelState.totalCallers_apply]
    rw [FourLevelState.totalCallers_apply] at hcap; dsimp only; omega
  · have hk1 : 0 < P.k₁ := nat_mul_ne_zero_pos' hr
    have hact : 0 < inServiceSame1 P w.1.1 := by simp only [inServiceSame1_apply]; omega
    refine ⟨memFourLevelSpace_srvSameNext1 hmem hact, ?_, srvSameNext1_ne_self hact⟩
    rw [isBlocked1_iff]; dsimp [level1ChanNext]
    rw [srvSameNext1_apply, FourLevelState.totalCallers_apply]
    have ha : 1 ≤ w.1.1.a := by simp only [inServiceSame1_apply] at hact; omega
    dsimp only; omega
  · have hact : 0 < w.1.1.a₁ := nat_mul_ne_zero_pos' hr
    refine ⟨memFourLevelSpace_srvOverNext1 hmem hact, ?_,
      srvOverNext1_ne_self P Θ hmem.bounds.1 hact⟩
    rw [isBlocked1_iff]; dsimp [level1ChanNext]
    rw [srvOverNext1_apply, FourLevelState.totalCallers_apply]
    have ha : 1 ≤ w.1.1.a := by omega
    dsimp only; omega
  · have hact : 0 < inServiceSame2 P w.1.1 := nat_mul_ne_zero_pos' hr
    refine ⟨memFourLevelSpace_srvSameNext2 hmem hact, ?_, srvSameNext2_ne_self Θ hact⟩
    rw [isBlocked1_iff]; dsimp [level1ChanNext]
    rw [srvSameNext2_apply, FourLevelState.totalCallers_apply]
    have hb : 1 ≤ w.1.1.b := by simp only [inServiceSame2_apply] at hact; omega
    dsimp only; omega
  · have hact : 0 < w.1.1.b₁ := nat_mul_ne_zero_pos' hr
    refine ⟨memFourLevelSpace_srvOverNext2 hmem hact, ?_,
      srvOverNext2_ne_self P Θ hmem.bounds.2.1 hact⟩
    rw [isBlocked1_iff]; dsimp [level1ChanNext]
    rw [srvOverNext2_apply, FourLevelState.totalCallers_apply]
    have hb : 1 ≤ w.1.1.b := by omega
    dsimp only; omega
  · have hact : 0 < inServiceSame3 P w.1.1 := nat_mul_ne_zero_pos' hr
    refine ⟨memFourLevelSpace_srvSameNext3 hmem hact, ?_, srvSameNext3_ne_self Θ hact⟩
    rw [isBlocked1_iff]; dsimp [level1ChanNext]
    rw [srvSameNext3_apply, FourLevelState.totalCallers_apply]
    have hc : 1 ≤ w.1.1.c := by simp only [inServiceSame3_apply] at hact; omega
    dsimp only; omega
  · have hact : 0 < w.1.1.c₁ := nat_mul_ne_zero_pos' hr
    refine ⟨memFourLevelSpace_srvOverNext3 hmem hact, ?_,
      srvOverNext3_ne_self P Θ hmem.bounds.2.2.1 hact⟩
    rw [isBlocked1_iff]; dsimp [level1ChanNext]
    rw [srvOverNext3_apply, FourLevelState.totalCallers_apply]
    have hc : 1 ≤ w.1.1.c := by omega
    dsimp only; omega
  · have hact : 0 < inServiceSame4 P w.1.1 := nat_mul_ne_zero_pos' hr
    refine ⟨memFourLevelSpace_srvSameNext4 hmem hact, ?_, srvSameNext4_ne_self Θ hact⟩
    rw [isBlocked1_iff]; dsimp [level1ChanNext]
    rw [srvSameNext4_apply, FourLevelState.totalCallers_apply]
    have hd : 1 ≤ w.1.1.d := by simp only [inServiceSame4_apply] at hact; omega
    dsimp only; omega
  · have hact : 0 < queueCount1 P w.1.1 := nat_mul_ne_zero_pos' hr
    refine ⟨memFourLevelSpace_abNext1 hmem hact, ?_, abNext1_ne_self hact⟩
    rw [isBlocked1_iff]; dsimp [level1ChanNext]
    rw [abNext1_apply, FourLevelState.totalCallers_apply]
    have ha : 1 ≤ w.1.1.a := by simp only [queueCount1_apply] at hact; omega
    dsimp only; omega
  · have hact : 0 < queueCount2 P w.1.1 := nat_mul_ne_zero_pos' hr
    refine ⟨memFourLevelSpace_abNext2 hmem hact, ?_, abNext2_ne_self hact⟩
    rw [isBlocked1_iff]; dsimp [level1ChanNext]
    rw [abNext2_apply, FourLevelState.totalCallers_apply]
    have hb : 1 ≤ w.1.1.b := by simp only [queueCount2_apply] at hact; omega
    dsimp only; omega
  · have hact : 0 < queueCount3 P w.1.1 := nat_mul_ne_zero_pos' hr
    refine ⟨memFourLevelSpace_abNext3 hmem hact, ?_, abNext3_ne_self hact⟩
    rw [isBlocked1_iff]; dsimp [level1ChanNext]
    rw [abNext3_apply, FourLevelState.totalCallers_apply]
    have hc : 1 ≤ w.1.1.c := by simp only [queueCount3_apply] at hact; omega
    dsimp only; omega
  · have hact : 0 < queueCount4 P w.1.1 := nat_mul_ne_zero_pos' hr
    refine ⟨memFourLevelSpace_abNext4 hmem hact, ?_, abNext4_ne_self hact⟩
    rw [isBlocked1_iff]; dsimp [level1ChanNext]
    rw [abNext4_apply, FourLevelState.totalCallers_apply]
    have hd : 1 ≤ w.1.1.d := by simp only [queueCount4_apply] at hact; omega
    dsimp only; omega

/-- Conditional probability `Ξ¹` that an arriving level-1 tagged caller enters service within `y`
time units given arrival state `s ∈ FourLevelSpace P Θ`. -/
noncomputable def taggedWaitingProb1 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (y : ℝ) (s : FourLevelSpace P Θ) : ℝ :=
  threeRegimeWaitingProb (fun v : FourLevelSpace P Θ ↦ isBlocked1 P v.1)
    (fun v : FourLevelSpace P Θ ↦ isImmediate1 P Θ v.1)
    (channelWaitingMatrix (MemFourLevelSpace P Θ) _ _ (level1ChanRate P Θ) (level1ChanNext P Θ))
    (channelServiceRate (MemFourLevelSpace P Θ) _ _ (level1ChanRate P Θ) (level1ChanNext P Θ))
    P.θ₁ y s

theorem taggedWaitingProb1_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (y : ℝ) (s : FourLevelSpace P Θ) :
    taggedWaitingProb1 P Θ y s =
      threeRegimeWaitingProb (fun v : FourLevelSpace P Θ ↦ isBlocked1 P v.1)
        (fun v : FourLevelSpace P Θ ↦ isImmediate1 P Θ v.1)
        (channelWaitingMatrix (MemFourLevelSpace P Θ) _ _ (level1ChanRate P Θ) (level1ChanNext P Θ))
        (channelServiceRate (MemFourLevelSpace P Θ) _ _ (level1ChanRate P Θ) (level1ChanNext P Θ))
        P.θ₁ y s := by rfl

@[grind =] theorem taggedWaitingProb1_of_isBlocked (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (y : ℝ) {u : FourLevelSpace P Θ} (hb : isBlocked1 P u.1) :
    taggedWaitingProb1 P Θ y u = 0 := by
  rw [taggedWaitingProb1_def]
  exact threeRegimeWaitingProb_of_isBlocked _ _ _ _ _ _ (by exact hb)

@[grind =] theorem taggedWaitingProb1_of_isImmediate (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (y : ℝ) {u : FourLevelSpace P Θ}
    (hb : ¬ isBlocked1 P u.1) (hi : isImmediate1 P Θ u.1) :
    taggedWaitingProb1 P Θ y u = 1 := by
  rw [taggedWaitingProb1_def]
  exact threeRegimeWaitingProb_of_isImmediate _ _ _ _ _ _ (by exact hb) (by exact hi)

/-- Unilateral real Laplace transform `Ξ̃¹` of `y ↦ taggedWaitingProb1 P Θ y u`. -/
noncomputable def taggedWaitingLaplace1 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (s : ℝ) (u : FourLevelSpace P Θ) : ℝ :=
  LaplaceTransform.realLaplaceTransform (fun y ↦ taggedWaitingProb1 P Θ y u) s

theorem taggedWaitingLaplace1_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (s : ℝ) (u : FourLevelSpace P Θ) :
    taggedWaitingLaplace1 P Θ s u =
      LaplaceTransform.realLaplaceTransform (fun y ↦ taggedWaitingProb1 P Θ y u) s := by rfl

private lemma taggedWaitingLaplace1_eq_threeRegime (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (s : ℝ) :
    taggedWaitingLaplace1 P Θ s = threeRegimeWaitingLaplace
      (fun v : FourLevelSpace P Θ ↦ isBlocked1 P v.1)
      (fun v : FourLevelSpace P Θ ↦ isImmediate1 P Θ v.1)
      (channelWaitingMatrix (MemFourLevelSpace P Θ) _ _ (level1ChanRate P Θ) (level1ChanNext P Θ))
      (channelServiceRate (MemFourLevelSpace P Θ) _ _ (level1ChanRate P Θ) (level1ChanNext P Θ))
      P.θ₁ s := by
  ext u
  rw [taggedWaitingLaplace1_def, threeRegimeWaitingLaplace_def]
  simp only [taggedWaitingProb1_def]

@[grind =] theorem taggedWaitingLaplace1_of_isBlocked (P : FourLevelCallCentre)
    (Θ : FourLevelThresholds) (s : ℝ) {u : FourLevelSpace P Θ} (hb : isBlocked1 P u.1) :
    taggedWaitingLaplace1 P Θ s u = 0 := by
  rw [taggedWaitingLaplace1_eq_threeRegime]
  exact threeRegimeWaitingLaplace_of_isBlocked _ _ _ _ _ _ (by exact hb)

theorem taggedWaitingLaplace1_of_isImmediate (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    {s : ℝ} (hs : 0 < s) {u : FourLevelSpace P Θ}
    (hb : ¬ isBlocked1 P u.1) (hi : isImmediate1 P Θ u.1) :
    taggedWaitingLaplace1 P Θ s u = 1 / s := by
  rw [taggedWaitingLaplace1_eq_threeRegime]
  exact threeRegimeWaitingLaplace_of_isImmediate _ _ _ _ _ hs (by exact hb) (by exact hi)

/-- Eventual service probability `lim_{y → ∞} Ξ¹(Θ, y)` for a level-1 tagged caller. -/
noncomputable def taggedEventualServiceProb1 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : FourLevelSpace P Θ) : ℝ :=
  threeRegimeEventualServiceProb (fun v : FourLevelSpace P Θ ↦ isBlocked1 P v.1)
    (fun v : FourLevelSpace P Θ ↦ isImmediate1 P Θ v.1)
    (channelWaitingMatrix (MemFourLevelSpace P Θ) _ _ (level1ChanRate P Θ) (level1ChanNext P Θ))
    (channelServiceRate (MemFourLevelSpace P Θ) _ _ (level1ChanRate P Θ) (level1ChanNext P Θ))
    P.θ₁ u

theorem taggedEventualServiceProb1_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : FourLevelSpace P Θ) :
    taggedEventualServiceProb1 P Θ u =
      threeRegimeEventualServiceProb (fun v : FourLevelSpace P Θ ↦ isBlocked1 P v.1)
        (fun v : FourLevelSpace P Θ ↦ isImmediate1 P Θ v.1)
        (channelWaitingMatrix (MemFourLevelSpace P Θ) _ _ (level1ChanRate P Θ) (level1ChanNext P Θ))
        (channelServiceRate (MemFourLevelSpace P Θ) _ _ (level1ChanRate P Θ) (level1ChanNext P Θ))
        P.θ₁ u := by rfl

/-- Eventual loss-or-abandonment probability for a level-1 tagged caller. -/
noncomputable def taggedEventualLossProb1 (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : FourLevelSpace P Θ) : ℝ :=
  threeRegimeEventualLossProb (fun v : FourLevelSpace P Θ ↦ isBlocked1 P v.1)
    (fun v : FourLevelSpace P Θ ↦ isImmediate1 P Θ v.1)
    (channelWaitingMatrix (MemFourLevelSpace P Θ) _ _ (level1ChanRate P Θ) (level1ChanNext P Θ))
    (channelServiceRate (MemFourLevelSpace P Θ) _ _ (level1ChanRate P Θ) (level1ChanNext P Θ))
    P.θ₁ u

theorem taggedEventualLossProb1_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (u : FourLevelSpace P Θ) :
    taggedEventualLossProb1 P Θ u =
      threeRegimeEventualLossProb (fun v : FourLevelSpace P Θ ↦ isBlocked1 P v.1)
        (fun v : FourLevelSpace P Θ ↦ isImmediate1 P Θ v.1)
        (channelWaitingMatrix (MemFourLevelSpace P Θ) _ _ (level1ChanRate P Θ) (level1ChanNext P Θ))
        (channelServiceRate (MemFourLevelSpace P Θ) _ _ (level1ChanRate P Θ) (level1ChanNext P Θ))
        P.θ₁ u := by rfl

/-- Numerator `ξ¹` of the level-1 tagged-caller Laplace equation for an observable `g`. -/
def level1LaplaceNumer (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (g : FourLevelSpace P Θ → ℝ) (u : FourLevelState) : ℝ :=
  (if u.totalCallers < P.ℓ - 1 then
    P.«λ₂» * extendFourLevel P Θ g (arrNext2 P Θ u) +
    P.«λ₃» * extendFourLevel P Θ g (arrNext3 P Θ u) +
    P.«λ₄» * extendFourLevel P Θ g (arrNext4 u) else 0) +
  (P.k₁ : ℝ) * P.μ₁ * extendFourLevel P Θ g (srvSameNext1 u) +
  (u.a₁ : ℝ) * P.μ₁' * extendFourLevel P Θ g (srvOverNext1 P Θ u) +
  (inServiceSame2 P u : ℝ) * P.μ₂ * extendFourLevel P Θ g (srvSameNext2 P Θ u) +
  (u.b₁ : ℝ) * P.μ₂' * extendFourLevel P Θ g (srvOverNext2 P Θ u) +
  (inServiceSame3 P u : ℝ) * P.μ₃ * extendFourLevel P Θ g (srvSameNext3 P Θ u) +
  (u.c₁ : ℝ) * P.μ₃' * extendFourLevel P Θ g (srvOverNext3 P Θ u) +
  (inServiceSame4 P u : ℝ) * P.μ₄ * extendFourLevel P Θ g (srvSameNext4 P Θ u) +
  (queueCount1 P u : ℝ) * P.θ₁ * extendFourLevel P Θ g (abNext1 u) +
  (queueCount2 P u : ℝ) * P.θ₂ * extendFourLevel P Θ g (abNext2 u) +
  (queueCount3 P u : ℝ) * P.θ₃ * extendFourLevel P Θ g (abNext3 u) +
  (queueCount4 P u : ℝ) * P.θ₄ * extendFourLevel P Θ g (abNext4 u)

theorem level1LaplaceNumer_def (P : FourLevelCallCentre) (Θ : FourLevelThresholds)
    (g : FourLevelSpace P Θ → ℝ) (u : FourLevelState) :
    level1LaplaceNumer P Θ g u =
      (if u.totalCallers < P.ℓ - 1 then
        P.«λ₂» * extendFourLevel P Θ g (arrNext2 P Θ u) +
        P.«λ₃» * extendFourLevel P Θ g (arrNext3 P Θ u) +
        P.«λ₄» * extendFourLevel P Θ g (arrNext4 u) else 0) +
      (P.k₁ : ℝ) * P.μ₁ * extendFourLevel P Θ g (srvSameNext1 u) +
      (u.a₁ : ℝ) * P.μ₁' * extendFourLevel P Θ g (srvOverNext1 P Θ u) +
      (inServiceSame2 P u : ℝ) * P.μ₂ * extendFourLevel P Θ g (srvSameNext2 P Θ u) +
      (u.b₁ : ℝ) * P.μ₂' * extendFourLevel P Θ g (srvOverNext2 P Θ u) +
      (inServiceSame3 P u : ℝ) * P.μ₃ * extendFourLevel P Θ g (srvSameNext3 P Θ u) +
      (u.c₁ : ℝ) * P.μ₃' * extendFourLevel P Θ g (srvOverNext3 P Θ u) +
      (inServiceSame4 P u : ℝ) * P.μ₄ * extendFourLevel P Θ g (srvSameNext4 P Θ u) +
      (queueCount1 P u : ℝ) * P.θ₁ * extendFourLevel P Θ g (abNext1 u) +
      (queueCount2 P u : ℝ) * P.θ₂ * extendFourLevel P Θ g (abNext2 u) +
      (queueCount3 P u : ℝ) * P.θ₃ * extendFourLevel P Θ g (abNext3 u) +
      (queueCount4 P u : ℝ) * P.θ₄ * extendFourLevel P Θ g (abNext4 u) := by rfl

/-- Denominator `ψ¹` of the level-1 tagged-caller Laplace equation. -/
def level1LaplaceDenom (P : FourLevelCallCentre) (s : ℝ) (u : FourLevelState) : ℝ :=
  (if u.totalCallers < P.ℓ - 1 then P.«λ₂» + P.«λ₃» + P.«λ₄» else 0) +
  (P.k₁ : ℝ) * P.μ₁ + (u.a₁ : ℝ) * P.μ₁' + (inServiceSame2 P u : ℝ) * P.μ₂ +
  (u.b₁ : ℝ) * P.μ₂' + (inServiceSame3 P u : ℝ) * P.μ₃ + (u.c₁ : ℝ) * P.μ₃' +
  (inServiceSame4 P u : ℝ) * P.μ₄ +
  ((u.a + 1 - (P.k₁ + u.a₁) : ℕ) : ℝ) * P.θ₁ +
  (queueCount2 P u : ℝ) * P.θ₂ + (queueCount3 P u : ℝ) * P.θ₃ +
  (queueCount4 P u : ℝ) * P.θ₄ + s

theorem level1LaplaceDenom_def (P : FourLevelCallCentre) (s : ℝ) (u : FourLevelState) :
    level1LaplaceDenom P s u =
      (if u.totalCallers < P.ℓ - 1 then P.«λ₂» + P.«λ₃» + P.«λ₄» else 0) +
      (P.k₁ : ℝ) * P.μ₁ + (u.a₁ : ℝ) * P.μ₁' + (inServiceSame2 P u : ℝ) * P.μ₂ +
      (u.b₁ : ℝ) * P.μ₂' + (inServiceSame3 P u : ℝ) * P.μ₃ + (u.c₁ : ℝ) * P.μ₃' +
      (inServiceSame4 P u : ℝ) * P.μ₄ +
      ((u.a + 1 - (P.k₁ + u.a₁) : ℕ) : ℝ) * P.θ₁ +
      (queueCount2 P u : ℝ) * P.θ₂ + (queueCount3 P u : ℝ) * P.θ₃ +
      (queueCount4 P u : ℝ) * P.θ₄ + s := by rfl

@[simp, grind =] theorem level1LaplaceDenom_apply (P : FourLevelCallCentre) (s : ℝ)
    (u : FourLevelState) :
    level1LaplaceDenom P s u =
      (if u.totalCallers < P.ℓ - 1 then P.«λ₂» + P.«λ₃» + P.«λ₄» else 0) +
      (P.k₁ : ℝ) * P.μ₁ + (u.a₁ : ℝ) * P.μ₁' + (inServiceSame2 P u : ℝ) * P.μ₂ +
      (u.b₁ : ℝ) * P.μ₂' + (inServiceSame3 P u : ℝ) * P.μ₃ + (u.c₁ : ℝ) * P.μ₃' +
      (inServiceSame4 P u : ℝ) * P.μ₄ +
      ((u.a + 1 - (P.k₁ + u.a₁) : ℕ) : ℝ) * P.θ₁ +
      (queueCount2 P u : ℝ) * P.θ₂ + (queueCount3 P u : ℝ) * P.θ₃ +
      (queueCount4 P u : ℝ) * P.θ₄ + s := by rfl

theorem taggedWaitingProb1_bounds {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {y : ℝ} (hy : 0 ≤ y) (u : FourLevelSpace P Θ) :
    0 ≤ taggedWaitingProb1 P Θ y u ∧ taggedWaitingProb1 P Θ y u ≤ 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hθ₁, _, _, _⟩ := nonneg_params_unpack' hP
  have hRate := level1ChanRate_nonneg hP Θ
  exact threeRegimeWaitingProb_bounds (fun a b _ ↦ channelWaitingMatrix_nonneg _ hRate a b)
    (channelServiceRate_nonneg _ hRate) hθ₁ hy u

theorem monotoneOn_taggedWaitingProb1 {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) (u : FourLevelSpace P Θ) :
    MonotoneOn (fun y ↦ taggedWaitingProb1 P Θ y u) (Ici 0) :=
  monotoneOn_threeRegimeWaitingProb P.θ₁
    (fun a b _ ↦ channelWaitingMatrix_nonneg _ (level1ChanRate_nonneg hP Θ) a b)
    (channelServiceRate_nonneg _ (level1ChanRate_nonneg hP Θ)) u

theorem tendsto_taggedWaitingProb1_atTop {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (hθ₁ : 0 < P.θ₁) (Θ : FourLevelThresholds)
    (u : FourLevelSpace P Θ) :
    Tendsto (fun y ↦ taggedWaitingProb1 P Θ y u) atTop
      (𝓝 (taggedEventualServiceProb1 P Θ u)) ∧
    taggedEventualServiceProb1 P Θ u = 1 - taggedEventualLossProb1 P Θ u :=
  tendsto_threeRegimeWaitingProb_atTop
    (fun a b _ ↦ channelWaitingMatrix_nonneg _ (level1ChanRate_nonneg hP Θ) a b)
    (channelServiceRate_nonneg _ (level1ChanRate_nonneg hP Θ)) hθ₁ u

private lemma sum_fin14 (f : Fin 14 → ℝ) :
    ∑ m : Fin 14, f m =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  have h : ∑ m : Fin 14, f m =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 +
        (f 9 + (f 10 + (f 11 + (f 12 + f 13)))))))))))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
  rw [h]; ring

private lemma level1_sum_eq (P : FourLevelCallCentre) (Θ : FourLevelThresholds) (s : ℝ)
    (g : FourLevelSpace P Θ → ℝ)
    (w : WaitingRegime (fun s : FourLevelSpace P Θ ↦ isBlocked1 P s.1)
      (fun s : FourLevelSpace P Θ ↦ isImmediate1 P Θ s.1)) :
    (∑ m : Fin 14, level1ChanRate P Θ m w *
        extendArrival (MemFourLevelSpace P Θ) g (level1ChanNext P Θ m w)) =
      level1LaplaceNumer P Θ g w.1.1 ∧
    (∑ m : Fin 14, level1ChanRate P Θ m w) + P.θ₁ + s = level1LaplaceDenom P s w.1.1 := by
  have hni : ¬ isImmediate1 P Θ w.1.1 := w.2.2
  rw [isImmediate1_iff] at hni
  have hmem := (memFourLevelSpace_iff P Θ w.1.1).mp w.1.2
  have ha_sub : queueCount1 P w.1.1 + 1 = w.1.1.a + 1 - (P.k₁ + w.1.1.a₁) := by
    simp only [queueCount1_apply]; omega
  have ha_cast : (((w.1.1.a + 1 - (P.k₁ + w.1.1.a₁) : ℕ) : ℝ)) =
      (queueCount1 P w.1.1 : ℝ) + 1 := by exact_mod_cast ha_sub.symm
  have hext : extendArrival (MemFourLevelSpace P Θ) g = extendFourLevel P Θ g := by
    funext x; rw [extendArrival_def, extendFourLevel_def]
  refine ⟨?_, ?_⟩
  · rw [sum_fin14]
    simp only [level1ChanRate, level1ChanNext, level1LaplaceNumer, hext]
    split_ifs <;> ring
  · rw [sum_fin14]
    simp only [level1ChanRate, level1LaplaceDenom, ha_cast]
    split_ifs <;> ring

/-- Complete piecewise rational Laplace characterization of `taggedWaitingLaplace1` for `0 < s`. -/
theorem taggedWaitingLaplace1_eq {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {s : ℝ} (hs : 0 < s) (u : FourLevelSpace P Θ) :
    taggedWaitingLaplace1 P Θ s u =
      if isBlocked1 P u.1 then 0
      else if isImmediate1 P Θ u.1 then 1 / s
      else level1LaplaceNumer P Θ (taggedWaitingLaplace1 P Θ s) u.1 /
        level1LaplaceDenom P s u.1 := by
  split_ifs with hb hi
  · exact taggedWaitingLaplace1_of_isBlocked P Θ s hb
  · exact taggedWaitingLaplace1_of_isImmediate P Θ hs hb hi
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hθ₁, _, _, _⟩ := nonneg_params_unpack' hP
    have hwait := channelThreeRegimeLaplace_of_waiting (level1ChanRate_nonneg hP Θ) hθ₁
      (level1Chan_active P Θ) hs (by exact hb) (by exact hi)
    have hfun := taggedWaitingLaplace1_eq_threeRegime P Θ s
    rw [congrFun hfun u, hwait, ← hfun]
    obtain ⟨hnum, hden⟩ := level1_sum_eq P Θ s (taggedWaitingLaplace1 P Θ s) ⟨u, ⟨hb, hi⟩⟩
    rw [hnum, hden]

/-- Uniqueness of the level-1 piecewise rational Laplace system for `0 < s`. -/
theorem eq_taggedWaitingLaplace1_of_piecewise {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {s : ℝ} (hs : 0 < s)
    {g : FourLevelSpace P Θ → ℝ}
    (hg : ∀ u : FourLevelSpace P Θ, g u =
      if isBlocked1 P u.1 then 0
      else if isImmediate1 P Θ u.1 then 1 / s
      else level1LaplaceNumer P Θ g u.1 / level1LaplaceDenom P s u.1) :
    g = taggedWaitingLaplace1 P Θ s := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hθ₁, _, _, _⟩ := nonneg_params_unpack' hP
  have heq : g = threeRegimeWaitingLaplace
      (fun v : FourLevelSpace P Θ ↦ isBlocked1 P v.1)
      (fun v : FourLevelSpace P Θ ↦ isImmediate1 P Θ v.1)
      (channelWaitingMatrix (MemFourLevelSpace P Θ) _ _ (level1ChanRate P Θ) (level1ChanNext P Θ))
      (channelServiceRate (MemFourLevelSpace P Θ) _ _ (level1ChanRate P Θ) (level1ChanNext P Θ))
      P.θ₁ s := by
    refine eq_channelThreeRegimeLaplace_of_piecewise (level1ChanRate_nonneg hP Θ) hθ₁
      (level1Chan_active P Θ) hs
      (fun u hb ↦ by rw [hg u, ite_eq_left_iff.mpr (fun h ↦ absurd hb h)])
      (fun u hb hi ↦ by
        rw [hg u, ite_eq_right_iff.mpr (fun h ↦ absurd h hb),
          ite_eq_left_iff.mpr (fun h ↦ absurd hi h)])
      (fun u hb hi ↦ ?_)
    intro w; obtain ⟨hnum, hden⟩ := level1_sum_eq P Θ s g w
    rw [hg u, ite_eq_right_iff.mpr (fun h ↦ absurd h hb),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hi), ← hnum, ← hden]
  rw [heq, ← taggedWaitingLaplace1_eq_threeRegime]

end Papers.arxiv_2403_16399
