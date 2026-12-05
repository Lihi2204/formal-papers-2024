module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ath. Kehagias, G. Gkyzis, A. Karakoulakis,
   A. Kyprianidis, "A Game Theoretic Analysis of the Three-Gambler Ruin Game", arXiv:2406.07878
   (v1), https://arxiv.org/abs/2406.07878v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07878.Game
public import Papers.arxiv_2406_07878.DiscountedGame
public import Papers.arxiv_2406_07878.StationaryEquilibria
public import Papers.arxiv_2406_07878.CounterexampleK4Data

/-!
# Counterexamples to General Deterministic Stationary Equilibria for $K = 4$

This module formalizes the $K = 4$ counterexamples showing that Proposition `prop0401` and
Corollary `prop0404` of *A Game Theoretic Analysis of the Three-Gambler Ruin Game*
(`arXiv:2406.07878v1`, Section 4.3) do not hold for deterministic stationary profiles when
$K \ge 4$:

* `not_exists_deterministic_stationaryNE_k4`: for $K = 4$ and
  $\mathbf{p} = (1/2, 3/4, 1/8) \in (0, 1)^3$, none of the $512$ deterministic stationary strategy
  profiles of $\Gamma_3(\mathbf{p}, 4)$ is a stationary Nash equilibrium.
* `not_exists_deterministic_discountedStationaryNE_k4`: for the same parameters and
  $\gamma \in (0, 1)$ sufficiently close to $1$, $\widetilde{\Gamma}_3(\mathbf{p}, 4, \gamma)$
  admits no deterministic stationary Nash equilibrium.
-/

public section

namespace Papers.arxiv_2406_07878

open Filter Topology Matrix

private lemma pure_toStationaryProfile_x₁ {K : ℕ} (b : PureStationaryProfile K)
    (s : {s : State K // IsInterior s}) :
    b.toStationaryProfile.x₁ s = if b 0 s then 1 else 0 := rfl

private lemma pure_toStationaryProfile_x₂ {K : ℕ} (b : PureStationaryProfile K)
    (s : {s : State K // IsInterior s}) :
    b.toStationaryProfile.x₂ s = if b 1 s then 1 else 0 := rfl

private lemma pure_toStationaryProfile_x₃ {K : ℕ} (b : PureStationaryProfile K)
    (s : {s : State K // IsInterior s}) :
    b.toStationaryProfile.x₃ s = if b 2 s then 1 else 0 := rfl

private lemma exists_pureStationaryProfile_of_isDeterministicStrategy {K : ℕ} (hK : 3 ≤ K)
    {x : StationaryProfile K} (hdet : IsDeterministicStrategy x.toStrategyProfile) :
    ∃ b : PureStationaryProfile K, x = b.toStationaryProfile := by
  classical
  rw [isDeterministicStrategy_def] at hdet
  let b : PureStationaryProfile K := fun n si ↦ decide (x.coord n si = 1)
  refine ⟨b, ?_⟩
  have hcoord : ∀ (n : Fin 3) (si : {s : State K // IsInterior s}),
      b.toStationaryProfile.coord n si = x.coord n si := by
    intro n si
    have hprob := hdet n ⟨si.1, []⟩ (n + 1)
    have hlast : IsInterior (⟨si.1, []⟩ : History K).lastState := by
      rw [History.lastState_nil]; exact si.2
    have hval := x.toStrategyProfile_prob_interior hK n ⟨si.1, []⟩ hlast (n + 1)
    simp only [hval, ↓reduceIte, History.lastState_nil] at hprob
    fin_cases n
    · change b.toStationaryProfile.coord 0 si = x.coord 0 si
      change x.coord 0 si = 0 ∨ x.coord 0 si = 1 at hprob
      rw [StationaryProfile.coord_zero, StationaryProfile.coord_zero,
        pure_toStationaryProfile_x₁]
      rw [StationaryProfile.coord_zero] at hprob
      rcases hprob with h0 | h1
      · simp only [b, StationaryProfile.coord_zero, h0, zero_ne_one, decide_false,
          Bool.false_eq_true, ↓reduceIte]
      · simp only [b, StationaryProfile.coord_zero, h1, decide_true, ↓reduceIte]
    · change b.toStationaryProfile.coord 1 si = x.coord 1 si
      change x.coord 1 si = 0 ∨ x.coord 1 si = 1 at hprob
      rw [StationaryProfile.coord_one, StationaryProfile.coord_one,
        pure_toStationaryProfile_x₂]
      rw [StationaryProfile.coord_one] at hprob
      rcases hprob with h0 | h1
      · simp only [b, StationaryProfile.coord_one, h0, zero_ne_one, decide_false,
          Bool.false_eq_true, ↓reduceIte]
      · simp only [b, StationaryProfile.coord_one, h1, decide_true, ↓reduceIte]
    · change b.toStationaryProfile.coord 2 si = x.coord 2 si
      change x.coord 2 si = 0 ∨ x.coord 2 si = 1 at hprob
      rw [StationaryProfile.coord_two, StationaryProfile.coord_two,
        pure_toStationaryProfile_x₃]
      rw [StationaryProfile.coord_two] at hprob
      rcases hprob with h0 | h1
      · simp only [b, StationaryProfile.coord_two, h0, zero_ne_one, decide_false,
          Bool.false_eq_true, ↓reduceIte]
      · simp only [b, StationaryProfile.coord_two, h1, decide_true, ↓reduceIte]
  ext si
  · rw [← StationaryProfile.coord_zero, ← StationaryProfile.coord_zero]; exact (hcoord 0 si).symm
  · rw [← StationaryProfile.coord_one, ← StationaryProfile.coord_one]; exact (hcoord 1 si).symm
  · rw [← StationaryProfile.coord_two, ← StationaryProfile.coord_two]; exact (hcoord 2 si).symm

private noncomputable abbrev k4CounterexampleGame : GameParams where
  p₁ := 1 / 2
  p₂ := 3 / 4
  p₃ := 1 / 8
  hp₁ := by norm_num
  hp₂ := by norm_num
  hp₃ := by norm_num
  K := 4
  hK := by decide

private def interiorState4 (k : Fin 3) : {s : State 4 // IsInterior s} :=
  match k with
  | ⟨0, _⟩ => ⟨⟨(2, 1, 1), by decide⟩, (isInterior_def _).mpr (by decide)⟩
  | ⟨1, _⟩ => ⟨⟨(1, 2, 1), by decide⟩, (isInterior_def _).mpr (by decide)⟩
  | ⟨2, _⟩ => ⟨⟨(1, 1, 2), by decide⟩, (isInterior_def _).mpr (by decide)⟩

private def interiorIndex4 (s : ℕ × ℕ × ℕ) : Fin 3 :=
  if s = (2, 1, 1) then 0 else if s = (1, 2, 1) then 1 else 2

private lemma interiorState4_index_eq (si : {s : State 4 // IsInterior s}) :
    interiorState4 (interiorIndex4 si.1.1) = si := by
  rcases si with ⟨⟨⟨a, c, d⟩, hsum⟩, hs⟩
  rw [isInterior_def] at hs
  dsimp only [interiorIndex4] at hsum hs ⊢
  have ha : a = 1 ∨ a = 2 := by omega
  have hc : c = 1 ∨ c = 2 := by omega
  rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
  · have hd : d = 2 := by omega
    subst hd; rfl
  · have hd : d = 1 := by omega
    subst hd; rfl
  · have hd : d = 1 := by omega
    subst hd; rfl
  · omega

private lemma interiorIndex4_state_eq (k : Fin 3) :
    interiorIndex4 (interiorState4 k).1.1 = k := by
  fin_cases k <;> rfl

private abbrev RawProf4 := Fin 3 → Fin 3 → Bool

private def rawOfPure4 (b : PureStationaryProfile 4) : RawProf4 :=
  fun n k ↦ b n (interiorState4 k)

private def pureOfRaw4 (r : RawProf4) : PureStationaryProfile 4 :=
  fun n si ↦ r n (interiorIndex4 si.1.1)

private lemma pureOfRaw4_rawOfPure4 (b : PureStationaryProfile 4) :
    pureOfRaw4 (rawOfPure4 b) = b := by
  ext n si
  simp only [pureOfRaw4, rawOfPure4, interiorState4_index_eq]

private def pureTransTriple4 (r : RawProf4) (s s' : ℕ × ℕ × ℕ) : ℚ :=
  let (a, c, d) := s
  if a = 4 ∨ c = 4 ∨ d = 4 then
    if s' = s then 1 else 0
  else if 0 < a ∧ 0 < c ∧ 0 < d then
    let k := interiorIndex4 s
    let x₁ : ℚ := if r 0 k then 1 else 0
    let x₂ : ℚ := if r 1 k then 1 else 0
    let x₃ : ℚ := if r 2 k then 1 else 0
    (if s' = (a + 1, c - 1, d) then (x₁ + (1 - x₂)) / 3 * (1 / 2) else 0) +
    (if s' = (a - 1, c + 1, d) then (x₁ + (1 - x₂)) / 3 * (1 - 1 / 2) else 0) +
    (if s' = (a, c + 1, d - 1) then (x₂ + (1 - x₃)) / 3 * (3 / 4) else 0) +
    (if s' = (a, c - 1, d + 1) then (x₂ + (1 - x₃)) / 3 * (1 - 3 / 4) else 0) +
    (if s' = (a - 1, c, d + 1) then (x₃ + (1 - x₁)) / 3 * (1 / 8) else 0) +
    (if s' = (a + 1, c, d - 1) then (x₃ + (1 - x₁)) / 3 * (1 - 1 / 8) else 0)
  else if d = 0 then
    (if s' = (a + 1, c - 1, 0) then 1 / 2 else 0) +
    (if s' = (a - 1, c + 1, 0) then 1 - 1 / 2 else 0)
  else if c = 0 then
    (if s' = (a + 1, 0, d - 1) then 1 - 1 / 8 else 0) +
    (if s' = (a - 1, 0, d + 1) then 1 / 8 else 0)
  else
    (if s' = (0, c + 1, d - 1) then 3 / 4 else 0) +
    (if s' = (0, c - 1, d + 1) then 1 - 3 / 4 else 0)

private def pureTransZ4 (r : RawProf4) (s s' : ℕ × ℕ × ℕ) : ℤ :=
  let (a, c, d) := s
  if a = 4 ∨ c = 4 ∨ d = 4 then
    if s' = s then 24 else 0
  else if 0 < a ∧ 0 < c ∧ 0 < d then
    let k := interiorIndex4 s
    let x₁ : ℤ := if r 0 k then 1 else 0
    let x₂ : ℤ := if r 1 k then 1 else 0
    let x₃ : ℤ := if r 2 k then 1 else 0
    (if s' = (a + 1, c - 1, d) then (x₁ + (1 - x₂)) * 4 else 0) +
    (if s' = (a - 1, c + 1, d) then (x₁ + (1 - x₂)) * 4 else 0) +
    (if s' = (a, c + 1, d - 1) then (x₂ + (1 - x₃)) * 6 else 0) +
    (if s' = (a, c - 1, d + 1) then (x₂ + (1 - x₃)) * 2 else 0) +
    (if s' = (a - 1, c, d + 1) then (x₃ + (1 - x₁)) * 1 else 0) +
    (if s' = (a + 1, c, d - 1) then (x₃ + (1 - x₁)) * 7 else 0)
  else if d = 0 then
    (if s' = (a + 1, c - 1, 0) then 12 else 0) +
    (if s' = (a - 1, c + 1, 0) then 12 else 0)
  else if c = 0 then
    (if s' = (a + 1, 0, d - 1) then 21 else 0) +
    (if s' = (a - 1, 0, d + 1) then 3 else 0)
  else
    (if s' = (0, c + 1, d - 1) then 18 else 0) +
    (if s' = (0, c - 1, d + 1) then 6 else 0)

private lemma pureTransTriple4_eq_div24 (r : RawProf4) (s s' : ℕ × ℕ × ℕ) :
    pureTransTriple4 r s s' = (pureTransZ4 r s s' : ℚ) / 24 := by
  unfold pureTransTriple4 pureTransZ4
  dsimp only
  split_ifs <;> norm_num

private lemma pureTransTriple4_cast (b : PureStationaryProfile 4) (s s' : State 4) :
    (pureTransTriple4 (rawOfPure4 b) s.1 s'.1 : ℝ) =
      transitionMatrix k4CounterexampleGame b.toStationaryProfile s s' := by
  unfold pureTransTriple4
  dsimp only
  by_cases ht : s.1.1 = 4 ∨ s.1.2.1 = 4 ∨ s.1.2.2 = 4
  · simp only [ht, ↓reduceIte]
    have hsum : s.1.1 + s.1.2.1 + s.1.2.2 = 4 := s.2
    rcases ht with h0 | h1 | h2
    · have hs0 : s = terminalState 4 0 := by
        rw [terminalState_zero]
        refine Subtype.ext (Prod.ext h0 (Prod.ext ?_ ?_)) <;> dsimp only <;> omega
      rw [hs0, transitionMatrix_terminal k4CounterexampleGame b.toStationaryProfile 0 s']
      simp only [Subtype.ext_iff]
      split_ifs <;> norm_num
    · have hs1 : s = terminalState 4 1 := by
        rw [terminalState_one]
        refine Subtype.ext (Prod.ext ?_ (Prod.ext h1 ?_)) <;> dsimp only <;> omega
      rw [hs1, transitionMatrix_terminal k4CounterexampleGame b.toStationaryProfile 1 s']
      simp only [Subtype.ext_iff]
      split_ifs <;> norm_num
    · have hs2 : s = terminalState 4 2 := by
        rw [terminalState_two]
        refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ h2)) <;> dsimp only <;> omega
      rw [hs2, transitionMatrix_terminal k4CounterexampleGame b.toStationaryProfile 2 s']
      simp only [Subtype.ext_iff]
      split_ifs <;> norm_num
  · simp only [ht, ↓reduceIte]
    by_cases hs : 0 < s.1.1 ∧ 0 < s.1.2.1 ∧ 0 < s.1.2.2
    · simp only [hs]
      have hs' : IsInterior s := (isInterior_def s).mpr hs
      rw [transitionMatrix_interior_eq k4CounterexampleGame b.toStationaryProfile hs' s']
      have hk0 : rawOfPure4 b 0 (interiorIndex4 s.1) = b 0 ⟨s, hs'⟩ := by
        simp only [rawOfPure4, interiorState4_index_eq (⟨s, hs'⟩ : {u : State 4 // IsInterior u})]
      have hk1 : rawOfPure4 b 1 (interiorIndex4 s.1) = b 1 ⟨s, hs'⟩ := by
        simp only [rawOfPure4, interiorState4_index_eq (⟨s, hs'⟩ : {u : State 4 // IsInterior u})]
      have hk2 : rawOfPure4 b 2 (interiorIndex4 s.1) = b 2 ⟨s, hs'⟩ := by
        simp only [rawOfPure4, interiorState4_index_eq (⟨s, hs'⟩ : {u : State 4 // IsInterior u})]
      simp only [hk0, hk1, hk2, k4CounterexampleGame, pure_toStationaryProfile_x₁,
        pure_toStationaryProfile_x₂, pure_toStationaryProfile_x₃,
        Subtype.ext_iff, Rat.cast_add, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_) ?_ <;>
        (split_ifs <;> push_cast <;> norm_num)
    · simp only [hs, ↓reduceIte]
      have hsum : s.1.1 + s.1.2.1 + s.1.2.2 = 4 := s.2
      push Not at ht hs
      by_cases h2 : s.1.2.2 = 0
      · simp only [h2, ↓reduceIte]
        have h0 : 0 < s.1.1 := by omega
        have h0lt : s.1.1 < 4 := by omega
        have hs_eq : s = ⟨(s.1.1, 4 - s.1.1, 0), by dsimp only; omega⟩ :=
          Subtype.ext (Prod.ext rfl (Prod.ext (by dsimp only; omega) h2))
        have hs1 : s.1.2.1 = 4 - s.1.1 := by omega
        conv_rhs => rw [hs_eq]
        rw [transitionMatrix_boundary12 k4CounterexampleGame b.toStationaryProfile h0 h0lt s']
        simp only [k4CounterexampleGame, hs1, Subtype.ext_iff]
        push_cast
        split_ifs <;> norm_num
      · simp only [h2, ↓reduceIte]
        by_cases h1 : s.1.2.1 = 0
        · simp only [h1, ↓reduceIte]
          have h0 : 0 < s.1.1 := by omega
          have h0lt : s.1.1 < 4 := by omega
          have hs_eq : s = ⟨(s.1.1, 0, 4 - s.1.1), by dsimp only; omega⟩ :=
            Subtype.ext (Prod.ext rfl (Prod.ext h1 (by dsimp only; omega)))
          have hs2 : s.1.2.2 = 4 - s.1.1 := by omega
          conv_rhs => rw [hs_eq]
          rw [transitionMatrix_boundary13 k4CounterexampleGame b.toStationaryProfile h0 h0lt s']
          simp only [k4CounterexampleGame, hs2, Subtype.ext_iff]
          push_cast
          split_ifs <;> norm_num
        · simp only [h1, ↓reduceIte]
          have h0 : s.1.1 = 0 := by omega
          have h1pos : 0 < s.1.2.1 := Nat.pos_of_ne_zero h1
          have h1lt : s.1.2.1 < 4 := by omega
          have hs_eq : s = ⟨(0, s.1.2.1, 4 - s.1.2.1), by dsimp only; omega⟩ :=
            Subtype.ext (Prod.ext h0 (Prod.ext rfl (by dsimp only; omega)))
          have hs2 : s.1.2.2 = 4 - s.1.2.1 := by omega
          conv_rhs => rw [hs_eq]
          rw [transitionMatrix_boundary23 k4CounterexampleGame b.toStationaryProfile h1pos h1lt s']
          simp only [k4CounterexampleGame, hs2, Subtype.ext_iff]
          push_cast
          split_ifs <;> norm_num

private lemma not_mem_terminalSet4 {s : State 4} (h0 : s.1.1 < 4) (h1 : s.1.2.1 < 4)
    (h2 : s.1.2.2 < 4) : s ∉ terminalSet 4 := by
  rw [mem_terminalSet_iff_cap_eq]
  rintro ⟨n, hn⟩
  fin_cases n <;> simp at hn <;> omega

private def nontermStates4 : List (NonterminalState 4) :=
  [⟨⟨(3, 1, 0), by decide⟩, not_mem_terminalSet4 (by decide) (by decide) (by decide)⟩,
   ⟨⟨(2, 2, 0), by decide⟩, not_mem_terminalSet4 (by decide) (by decide) (by decide)⟩,
   ⟨⟨(1, 3, 0), by decide⟩, not_mem_terminalSet4 (by decide) (by decide) (by decide)⟩,
   ⟨⟨(3, 0, 1), by decide⟩, not_mem_terminalSet4 (by decide) (by decide) (by decide)⟩,
   ⟨⟨(2, 0, 2), by decide⟩, not_mem_terminalSet4 (by decide) (by decide) (by decide)⟩,
   ⟨⟨(1, 0, 3), by decide⟩, not_mem_terminalSet4 (by decide) (by decide) (by decide)⟩,
   ⟨⟨(0, 3, 1), by decide⟩, not_mem_terminalSet4 (by decide) (by decide) (by decide)⟩,
   ⟨⟨(0, 2, 2), by decide⟩, not_mem_terminalSet4 (by decide) (by decide) (by decide)⟩,
   ⟨⟨(0, 1, 3), by decide⟩, not_mem_terminalSet4 (by decide) (by decide) (by decide)⟩,
   ⟨⟨(2, 1, 1), by decide⟩,
     not_mem_terminalSet_of_isInterior (by decide : 3 ≤ 4) ((isInterior_def _).mpr (by decide))⟩,
   ⟨⟨(1, 2, 1), by decide⟩,
     not_mem_terminalSet_of_isInterior (by decide : 3 ≤ 4) ((isInterior_def _).mpr (by decide))⟩,
   ⟨⟨(1, 1, 2), by decide⟩,
     not_mem_terminalSet_of_isInterior (by decide : 3 ≤ 4) ((isInterior_def _).mpr (by decide))⟩]

private def nt4 (i : Fin 12) : NonterminalState 4 :=
  nontermStates4[i.1]'(by have := i.2; simp [nontermStates4])

private def nontermTriples4 : List (ℕ × ℕ × ℕ) :=
  [(3, 1, 0), (2, 2, 0), (1, 3, 0),
   (3, 0, 1), (2, 0, 2), (1, 0, 3),
   (0, 3, 1), (0, 2, 2), (0, 1, 3),
   (2, 1, 1), (1, 2, 1), (1, 1, 2)]

private def ntTriple4 (i : Fin 12) : ℕ × ℕ × ℕ :=
  nontermTriples4.getD i.1 (0, 0, 0)

private lemma ntTriple4_eq (i : Fin 12) : ntTriple4 i = (nt4 i).1.1 := by
  fin_cases i <;> rfl

private def termTriple4 (n : Fin 3) : ℕ × ℕ × ℕ :=
  match n with
  | ⟨0, _⟩ => (4, 0, 0)
  | ⟨1, _⟩ => (0, 4, 0)
  | ⟨2, _⟩ => (0, 0, 4)

private lemma termTriple4_eq (n : Fin 3) : termTriple4 n = (terminalState 4 n).1 := by
  fin_cases n <;> simp [termTriple4, terminalState_zero, terminalState_one, terminalState_two]

private def sysMatQ4 (r : RawProf4) (i j : Fin 12) : ℚ :=
  (if i = j then 1 else 0) - pureTransTriple4 r (ntTriple4 i) (ntTriple4 j)

private def sysRhsQ4 (r : RawProf4) (n : Fin 3) (i : Fin 12) : ℚ :=
  pureTransTriple4 r (ntTriple4 i) (termTriple4 n)

private def sysMatZ4 (r : RawProf4) (i j : Fin 12) : ℤ :=
  (if i = j then 24 else 0) - pureTransZ4 r (ntTriple4 i) (ntTriple4 j)

private def sysRhsZ4 (r : RawProf4) (n : Fin 3) (i : Fin 12) : ℤ :=
  pureTransZ4 r (ntTriple4 i) (termTriple4 n)

private lemma sysMatQ4_eq_div24 (r : RawProf4) (i j : Fin 12) :
    sysMatQ4 r i j = (sysMatZ4 r i j : ℚ) / 24 := by
  simp only [sysMatQ4, sysMatZ4, pureTransTriple4_eq_div24, Int.cast_sub, Int.cast_ite,
    Int.cast_ofNat, Int.cast_zero]
  split_ifs <;> ring

private lemma sysRhsQ4_eq_div24 (r : RawProf4) (n : Fin 3) (i : Fin 12) :
    sysRhsQ4 r n i = (sysRhsZ4 r n i : ℚ) / 24 :=
  pureTransTriple4_eq_div24 r (ntTriple4 i) (termTriple4 n)

private def rawProfCode4 (r : RawProf4) : ℕ :=
  (List.finRange 3).foldl (fun acc n ↦
    (List.finRange 3).foldl (fun acc2 k ↦
      acc2 + if r n k then 2 ^ (3 * n.1 + k.1) else 0) acc) 0

private def solPair4 (r : RawProf4) (n : Fin 3) (i : Fin 12) : ℤ × ℕ :=
  let idx := solIndexTree4.get (rawProfCode4 r)
  ((solTriplesTree4.get idx).getD n.1 []).getD i.1 (0, 1)

private def solQ4 (r : RawProf4) (n : Fin 3) (i : Fin 12) : ℚ :=
  let p := solPair4 r n i
  mkRat p.1 p.2

private def zAddFast (a : ℤ × ℕ) (coeff : ℤ) (p : ℤ × ℕ) : ℤ × ℕ :=
  if coeff == 0 || p.1 == 0 then a
  else if a.2 % p.2 == 0 then (a.1 + coeff * p.1 * ((a.2 / p.2 : ℕ) : ℤ), a.2)
  else if p.2 % a.2 == 0 then (a.1 * ((p.2 / a.2 : ℕ) : ℤ) + coeff * p.1, p.2)
  else (a.1 * (p.2 : ℤ) + coeff * p.1 * (a.2 : ℤ), a.2 * p.2)

private lemma zAddFast_pos {a p : ℤ × ℕ} (coeff : ℤ) (ha : 0 < a.2) (hp : 0 < p.2) :
    0 < (zAddFast a coeff p).2 := by
  unfold zAddFast
  split_ifs
  · exact ha
  · exact ha
  · exact hp
  · exact Nat.mul_pos ha hp

private lemma mkRat_zAddFast {a p : ℤ × ℕ} (coeff : ℤ) (ha : 0 < a.2) (hp : 0 < p.2) :
    mkRat (zAddFast a coeff p).1 (zAddFast a coeff p).2 =
      mkRat a.1 a.2 + (coeff : ℚ) * mkRat p.1 p.2 := by
  have ha0 : (a.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hp0 : (p.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  unfold zAddFast
  split_ifs with h0 h1 h2
  · simp only [Bool.or_eq_true, beq_iff_eq] at h0
    rcases h0 with rfl | hp1
    · simp
    · simp [hp1, Rat.mkRat_eq_div]
  · simp only [beq_iff_eq] at h1
    have hdvd : p.2 ∣ a.2 := Nat.dvd_of_mod_eq_zero h1
    have hmul : ((a.2 / p.2 : ℕ) : ℚ) * (p.2 : ℚ) = (a.2 : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    simp only [Rat.mkRat_eq_div, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp
    linear_combination (coeff : ℚ) * (p.1 : ℚ) * hmul
  · simp only [beq_iff_eq] at h2
    have hdvd : a.2 ∣ p.2 := Nat.dvd_of_mod_eq_zero h2
    have hmul : ((p.2 / a.2 : ℕ) : ℚ) * (a.2 : ℚ) = (p.2 : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    simp only [Rat.mkRat_eq_div, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp
    linear_combination (a.1 : ℚ) * hmul
  · simp only [Rat.mkRat_eq_div, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp

private def bndSolRow4 (n : Fin 3) : List (ℤ × ℕ) :=
  match n with
  | ⟨0, _⟩ => [(3, 4), (1, 2), (1, 4), (399, 400), (49, 50), (343, 400), (0, 1), (0, 1), (0, 1)]
  | ⟨1, _⟩ => [(1, 4), (1, 2), (3, 4), (0, 1), (0, 1), (0, 1), (39, 40), (9, 10), (27, 40)]
  | ⟨2, _⟩ => [(0, 1), (0, 1), (0, 1), (1, 400), (1, 50), (57, 400), (1, 40), (1, 10), (13, 40)]

private def interiorTerms4 (c : ℕ) (k : Fin 3) : List (ℤ × Fin 12) :=
  let x₁ : ℤ := if c.testBit k.1 then 1 else 0
  let x₂ : ℤ := if c.testBit (3 + k.1) then 1 else 0
  let x₃ : ℤ := if c.testBit (6 + k.1) then 1 else 0
  let w12 : ℤ := x₁ + (1 - x₂)
  let w23 : ℤ := x₂ + (1 - x₃)
  let w31 : ℤ := x₃ + (1 - x₁)
  match k with
  | ⟨0, _⟩ =>
    [(24, 9), (-4 * w12, 10), (-w31, 11),
     (-7 * w31, 0), (-6 * w23, 1), (-4 * w12, 3), (-2 * w23, 4)]
  | ⟨1, _⟩ =>
    [(24, 10), (-4 * w12, 9), (-2 * w23, 11),
     (-7 * w31, 1), (-6 * w23, 2), (-4 * w12, 6), (-w31, 7)]
  | ⟨2, _⟩ =>
    [(24, 11), (-7 * w31, 9), (-6 * w23, 10),
     (-4 * w12, 4), (-2 * w23, 5), (-4 * w12, 7), (-w31, 8)]

private def isInteriorRowSolved (c : ℕ) (row : List (ℤ × ℕ)) (k : Fin 3) : Bool :=
  let acc := (interiorTerms4 c k).foldl
    (fun s term ↦ zAddFast s term.1 (row.getD term.2.1 (0, 1))) (0, 1)
  acc.1 == 0

private def isCodeSolvedFast (c : ℕ) : Bool :=
  let mat := solTriplesTree4.get (solIndexTree4.get c)
  (List.finRange 3).all fun n ↦
    let row := mat.getD n.1 []
    row.take 9 == bndSolRow4 n &&
    decide (0 < (row.getD 9 (0, 1)).2) &&
    decide (0 < (row.getD 10 (0, 1)).2) &&
    decide (0 < (row.getD 11 (0, 1)).2) &&
    isInteriorRowSolved c row 0 &&
    isInteriorRowSolved c row 1 &&
    isInteriorRowSolved c row 2

private def devWitTree4 : BTree9 (ℕ × ℕ) :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (1, 1)) (.leaf (0, 0)))
  (.leaf (0, 0))) (.leaf (0, 0))) (.node (.node (.node (.leaf (1, 2)) (.leaf (0, 0))) (.leaf (0,
  0))) (.leaf (0, 0)))) (.node (.node (.node (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0)))
  (.leaf (0, 0))) (.node (.node (.node (.leaf (1, 5)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0,
  0))))) (.node (.node (.node (.node (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf
  (0, 0))) (.node (.node (.node (.leaf (1, 2)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))))
  (.node (.node (.node (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0)))
  (.node (.node (.node (.leaf (2, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0)))))) (.node
  (.node (.node (.node (.node (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0,
  0))) (.node (.node (.node (.leaf (1, 2)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0)))) (.node
  (.node (.node (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node
  (.node (.node (.leaf (1, 5)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))))) (.node (.node
  (.node (.node (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node
  (.node (.node (.leaf (1, 2)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0)))) (.node (.node
  (.node (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node (.node
  (.node (.leaf (2, 2)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))))))) (.node (.node (.node
  (.node (.node (.node (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0)))
  (.node (.node (.node (.leaf (1, 2)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0)))) (.node
  (.node (.node (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node
  (.node (.node (.leaf (2, 0)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))))) (.node (.node
  (.node (.node (.node (.leaf (1, 0)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node
  (.node (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0)))) (.node (.node
  (.node (.node (.leaf (1, 0)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node (.node
  (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0)))))) (.node (.node (.node
  (.node (.node (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node
  (.node (.node (.leaf (1, 2)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0)))) (.node (.node
  (.node (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node (.node
  (.node (.leaf (2, 0)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))))) (.node (.node (.node
  (.node (.node (.leaf (1, 0)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node (.node
  (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0)))) (.node (.node (.node
  (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node (.node (.node
  (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0)))))))) (.node (.node (.node (.node
  (.node (.node (.node (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0)))
  (.node (.node (.node (.leaf (1, 3)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0)))) (.node
  (.node (.node (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node
  (.node (.node (.leaf (1, 5)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))))) (.node (.node
  (.node (.node (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node
  (.node (.node (.leaf (1, 3)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0)))) (.node (.node
  (.node (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node (.node
  (.node (.leaf (2, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0)))))) (.node (.node (.node
  (.node (.node (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node
  (.node (.node (.leaf (1, 2)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0)))) (.node (.node
  (.node (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node (.node
  (.node (.leaf (1, 5)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))))) (.node (.node (.node
  (.node (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node (.node
  (.node (.leaf (1, 2)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0)))) (.node (.node (.node
  (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node (.node (.node
  (.leaf (2, 2)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))))))) (.node (.node (.node (.node
  (.node (.node (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node
  (.node (.node (.leaf (1, 2)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0)))) (.node (.node
  (.node (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node (.node
  (.node (.leaf (2, 0)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))))) (.node (.node (.node
  (.node (.node (.leaf (1, 0)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node (.node
  (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0)))) (.node (.node (.node
  (.node (.leaf (1, 0)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node (.node (.node
  (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0)))))) (.node (.node (.node (.node
  (.node (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node (.node
  (.node (.leaf (1, 2)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0)))) (.node (.node (.node
  (.node (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node (.node (.node
  (.leaf (2, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))))) (.node (.node (.node (.node
  (.node (.leaf (1, 0)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node (.node (.node
  (.leaf (1, 1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0)))) (.node (.node (.node (.node
  (.leaf (1, 0)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0))) (.node (.node (.node (.leaf (1,
  1)) (.leaf (0, 0))) (.leaf (0, 0))) (.leaf (0, 0)))))))))

private def hasPureDeviationQ4 (r : RawProf4) : Bool :=
  let (nNat, maskNat) := devWitTree4.get (rawProfCode4 r)
  if hn : nNat < 3 then
    if _hm : maskNat < 8 then
      let n : Fin 3 := ⟨nNat, hn⟩
      let d : Fin 3 → Bool := fun k ↦ maskNat.testBit k.1
      let r' : RawProf4 := fun m k ↦ if m == n then d k else r m k
      (List.finRange 12).any fun i ↦
        let p := solPair4 r n i
        let p' := solPair4 r' n i
        decide (0 < p.2 ∧ 0 < p'.2 ∧ p.1 * (p'.2 : ℤ) < p'.1 * (p.2 : ℤ))
    else false
  else false

private def bitVal (b : Bool) : ℕ := if b then 1 else 0

private lemma bitVal_le_one (b : Bool) : bitVal b ≤ 1 := by
  cases b <;> decide

private lemma testBit_eq_iff (x k : ℕ) (b : Bool) :
    x.testBit k = b ↔ (x / 2 ^ k) % 2 = bitVal b := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  cases b <;> rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with h | h <;> simp [h, bitVal]

private lemma ite_eq_mul_bitVal (b : Bool) (w : ℕ) :
    (if b then w else 0) = w * bitVal b := by
  cases b <;> simp [bitVal]

private lemma rawProfCode4_eq (r : RawProf4) :
    rawProfCode4 r =
      bitVal (r 0 0) + 2 * bitVal (r 0 1) + 4 * bitVal (r 0 2) +
      8 * bitVal (r 1 0) + 16 * bitVal (r 1 1) + 32 * bitVal (r 1 2) +
      64 * bitVal (r 2 0) + 128 * bitVal (r 2 1) + 256 * bitVal (r 2 2) := by
  simp only [rawProfCode4, List.finRange, List.ofFn_succ, List.ofFn_zero, List.foldl_cons,
    List.foldl_nil, Fin.val_zero, Fin.val_succ, zero_add]
  norm_num only
  simp only [ite_eq_mul_bitVal, one_mul]
  rfl

private lemma rawProfCode4_lt (r : RawProf4) : rawProfCode4 r < 512 := by
  rw [rawProfCode4_eq]
  have h00 := bitVal_le_one (r 0 0); have h01 := bitVal_le_one (r 0 1)
  have h02 := bitVal_le_one (r 0 2); have h10 := bitVal_le_one (r 1 0)
  have h11 := bitVal_le_one (r 1 1); have h12 := bitVal_le_one (r 1 2)
  have h20 := bitVal_le_one (r 2 0); have h21 := bitVal_le_one (r 2 1)
  have h22 := bitVal_le_one (r 2 2)
  omega

private lemma testBit_rawProfCode4 (r : RawProf4) (n k : Fin 3) :
    (rawProfCode4 r).testBit (3 * n.1 + k.1) = r n k := by
  rw [testBit_eq_iff, rawProfCode4_eq]
  have h00 := bitVal_le_one (r 0 0); have h01 := bitVal_le_one (r 0 1)
  have h02 := bitVal_le_one (r 0 2); have h10 := bitVal_le_one (r 1 0)
  have h11 := bitVal_le_one (r 1 1); have h12 := bitVal_le_one (r 1 2)
  have h20 := bitVal_le_one (r 2 0); have h21 := bitVal_le_one (r 2 1)
  have h22 := bitVal_le_one (r 2 2)
  have hfinN : n = 0 ∨ n = 1 ∨ n = 2 := by fin_cases n <;> simp
  have hfinK : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hfinN with rfl | rfl | rfl <;> rcases hfinK with rfl | rfl | rfl <;>
    (dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num only; omega)

private def allPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, base => f base
  | d + 1, base => allPow2 f d base && allPow2 f d (base + 2 ^ d)

private lemma allPow2_spec {f : ℕ → Bool} :
    ∀ (d base : ℕ), allPow2 f d base = true →
      ∀ c, base ≤ c → c < base + 2 ^ d → f c = true := by
  intro d
  induction d with
  | zero =>
    intro base h c hge hlt
    have hce : c = base := by omega
    subst hce
    exact h
  | succ d ih =>
    intro base h c hge hlt
    simp only [allPow2, Bool.and_eq_true] at h
    by_cases hmid : c < base + 2 ^ d
    · exact ih base h.1 c hge hmid
    · exact ih (base + 2 ^ d) h.2 c (by omega) (by rw [pow_succ] at hlt; omega)

private lemma all_code_solved_fast_0 : allPow2 isCodeSolvedFast 7 0 = true := by decide
private lemma all_code_solved_fast_1 : allPow2 isCodeSolvedFast 7 128 = true := by decide
private lemma all_code_solved_fast_2 : allPow2 isCodeSolvedFast 7 256 = true := by decide
private lemma all_code_solved_fast_3 : allPow2 isCodeSolvedFast 7 384 = true := by decide

private lemma all_code_solved_fast (c : ℕ) (hc : c < 512) :
    isCodeSolvedFast c = true := by
  by_cases h1 : c < 256
  · by_cases h0 : c < 128
    · exact allPow2_spec 7 0 all_code_solved_fast_0 c (by omega) (by omega)
    · exact allPow2_spec 7 128 all_code_solved_fast_1 c (by omega) (by omega)
  · by_cases h2 : c < 384
    · exact allPow2_spec 7 256 all_code_solved_fast_2 c (by omega) (by omega)
    · exact allPow2_spec 7 384 all_code_solved_fast_3 c (by omega) (by omega)

private lemma list_getD_take_of_lt {α : Type*} (l : List α) {k n : ℕ} (d : α) (hk : k < n) :
    (l.take n).getD k d = l.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]

private lemma sum_fin12 {α : Type*} [AddCommMonoid α] (f : Fin 12 → α) :
    ∑ j : Fin 12, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp [Fin.sum_univ_succ, add_assoc]

private lemma sysMatQ4_bnd_eq (r : RawProf4) (i : Fin 9) (j : Fin 12) :
    sysMatQ4 r ⟨i.1, by omega⟩ j = sysMatQ4 (fun _ _ ↦ false) ⟨i.1, by omega⟩ j := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma sysRhsQ4_bnd_eq (r : RawProf4) (n : Fin 3) (i : Fin 9) :
    sysRhsQ4 r n ⟨i.1, by omega⟩ = sysRhsQ4 (fun _ _ ↦ false) n ⟨i.1, by omega⟩ := by
  fin_cases n <;> fin_cases i <;> rfl

private lemma sysMatQ4_bnd_int_zero (i : Fin 9) (j : Fin 3) :
    sysMatQ4 (fun _ _ ↦ false) ⟨i.1, by omega⟩ ⟨9 + j.1, by omega⟩ = 0 := by
  rw [sysMatQ4_eq_div24]
  have hz : ∀ (i : Fin 9) (j : Fin 3),
      sysMatZ4 (fun _ _ ↦ false) ⟨i.1, by omega⟩ ⟨9 + j.1, by omega⟩ = 0 := by
    decide
  rw [hz i j]
  norm_num

private lemma bndSolRow4_den_pos (n : Fin 3) (j : Fin 9) :
    0 < ((bndSolRow4 n).getD j.1 (0, 1)).2 := by
  revert n j
  decide

private lemma bnd_system_solved (n : Fin 3) (i : Fin 9) :
    (∑ j : Fin 9,
      sysMatQ4 (fun _ _ ↦ false) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ *
        mkRat ((bndSolRow4 n).getD j.1 (0, 1)).1 ((bndSolRow4 n).getD j.1 (0, 1)).2) =
      sysRhsQ4 (fun _ _ ↦ false) n ⟨i.1, by omega⟩ := by
  let r0 : RawProf4 := fun _ _ ↦ false
  let step : (ℤ × ℕ) → Fin 9 → (ℤ × ℕ) := fun s j ↦
    zAddFast s (sysMatZ4 r0 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩)
      ((bndSolRow4 n).getD j.1 (0, 1))
  have hcheck : ∀ (n : Fin 3) (i : Fin 9),
      ((List.finRange 9).foldl
        (fun s (j : Fin 9) ↦
          zAddFast s (sysMatZ4 (fun _ _ ↦ false) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩)
            ((bndSolRow4 n).getD j.1 (0, 1)))
        (-sysRhsZ4 (fun _ _ ↦ false) n ⟨i.1, by omega⟩, 1)).1 = 0 := by
    decide
  have hfold : ∀ (l : List (Fin 9)) (acc : ℤ × ℕ), 0 < acc.2 →
      mkRat (l.foldl step acc).1 (l.foldl step acc).2 =
        mkRat acc.1 acc.2 + (l.map fun j ↦
          (sysMatZ4 r0 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ : ℚ) *
            mkRat ((bndSolRow4 n).getD j.1 (0, 1)).1
              ((bndSolRow4 n).getD j.1 (0, 1)).2).sum := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons j js ih =>
      intro acc hacc
      have hj_pos : 0 < ((bndSolRow4 n).getD j.1 (0, 1)).2 := bndSolRow4_den_pos n j
      have hstep_pos : 0 < (step acc j).2 := zAddFast_pos _ hacc hj_pos
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (step acc j) hstep_pos]
      have hstep_rat : mkRat (step acc j).1 (step acc j).2 =
          mkRat acc.1 acc.2 + (sysMatZ4 r0 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ : ℚ) *
            mkRat ((bndSolRow4 n).getD j.1 (0, 1)).1
              ((bndSolRow4 n).getD j.1 (0, 1)).2 := by
        dsimp only [step]
        exact mkRat_zAddFast _ hacc hj_pos
      rw [hstep_rat, add_assoc]
  have hrat := hfold (List.finRange 9) (-sysRhsZ4 r0 n ⟨i.1, by omega⟩, 1) Nat.zero_lt_one
  have h0 := hcheck n i
  change ((List.finRange 9).foldl step (-sysRhsZ4 r0 n ⟨i.1, by omega⟩, 1)).1 = 0 at h0
  rw [h0] at hrat
  have hzero_l : mkRat 0
      ((List.finRange 9).foldl step (-sysRhsZ4 r0 n ⟨i.1, by omega⟩, 1)).2 = (0 : ℚ) := by
    simp [Rat.mkRat_eq_div]
  rw [hzero_l] at hrat
  have hlist_sum :
      ((List.finRange 9).map fun j ↦
        (sysMatZ4 r0 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ : ℚ) *
          mkRat ((bndSolRow4 n).getD j.1 (0, 1)).1
            ((bndSolRow4 n).getD j.1 (0, 1)).2).sum =
      ∑ j : Fin 9,
        (sysMatZ4 r0 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ : ℚ) *
          mkRat ((bndSolRow4 n).getD j.1 (0, 1)).1
            ((bndSolRow4 n).getD j.1 (0, 1)).2 := by
    rw [← Fin.sum_univ_def]
  rw [hlist_sum] at hrat
  have hacc_rat :
      mkRat (-sysRhsZ4 r0 n ⟨i.1, by omega⟩) 1 = -(sysRhsZ4 r0 n ⟨i.1, by omega⟩ : ℚ) := by
    simp [Rat.mkRat_eq_div]
  rw [hacc_rat] at hrat
  have hsum_eq :
      (∑ j : Fin 9,
        (sysMatZ4 r0 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ : ℚ) *
          mkRat ((bndSolRow4 n).getD j.1 (0, 1)).1
            ((bndSolRow4 n).getD j.1 (0, 1)).2) =
      (sysRhsZ4 r0 n ⟨i.1, by omega⟩ : ℚ) := by
    linarith
  have hscale :
      (∑ j : Fin 9,
        sysMatQ4 r0 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ *
          mkRat ((bndSolRow4 n).getD j.1 (0, 1)).1
            ((bndSolRow4 n).getD j.1 (0, 1)).2) =
      (∑ j : Fin 9,
        (sysMatZ4 r0 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ : ℚ) *
          mkRat ((bndSolRow4 n).getD j.1 (0, 1)).1
            ((bndSolRow4 n).getD j.1 (0, 1)).2) / 24 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sysMatQ4_eq_div24]
    ring
  rw [show (fun _ _ ↦ false) = r0 from rfl, hscale, hsum_eq, sysRhsQ4_eq_div24]

private lemma sysRhsQ4_interior_zero (r : RawProf4) (n : Fin 3) (k : Fin 3) :
    sysRhsQ4 r n ⟨9 + k.1, by omega⟩ = 0 := by
  fin_cases n <;> fin_cases k <;>
    simp [sysRhsQ4, pureTransTriple4, ntTriple4, nontermTriples4, termTriple4]

private def coeffSum : List (ℤ × Fin 12) → Fin 12 → ℤ
  | [], _ => 0
  | (c, j₀) :: xs, j => (if j₀ = j then c else 0) + coeffSum xs j

private lemma sum_coeffSum_mul (l : List (ℤ × Fin 12)) (g : Fin 12 → ℚ) :
    (∑ j : Fin 12, (coeffSum l j : ℚ) * g j) =
      (l.map fun t ↦ (t.1 : ℚ) * g t.2).sum := by
  induction l with
  | nil => simp [coeffSum]
  | cons x xs ih =>
    rcases x with ⟨c, j₀⟩
    simp only [coeffSum, Int.cast_add, Int.cast_ite, Int.cast_zero, add_mul,
      Finset.sum_add_distrib, List.map_cons, List.sum_cons, ih]
    congr 1
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sysMatZ4_interior_eq_prof (r : RawProf4) (k : Fin 3) (j : Fin 12) :
    sysMatZ4 r ⟨9 + k.1, by omega⟩ j =
      sysMatZ4 (fun p _ ↦ match p.1 with | 0 => r 0 k | 1 => r 1 k | _ => r 2 k)
        ⟨9 + k.1, by omega⟩ j := by
  fin_cases k <;> fin_cases j <;> rfl

private lemma sysMatZ4_interior_eq_coeffSum_aux (k : Fin 3) (b0 b1 b2 : Bool) (j : Fin 12) :
    sysMatZ4 (fun p _ ↦ match p.1 with | 0 => b0 | 1 => b1 | _ => b2) ⟨9 + k.1, by omega⟩ j =
      coeffSum (interiorTerms4
        (bitVal b0 * 2 ^ k.1 + bitVal b1 * 2 ^ (3 + k.1) + bitVal b2 * 2 ^ (6 + k.1)) k) j := by
  revert k b0 b1 b2 j
  decide

private lemma testBit_code3_0 (k : Fin 3) (b0 b1 b2 : Bool) :
    (bitVal b0 * 2 ^ k.1 + bitVal b1 * 2 ^ (3 + k.1) +
      bitVal b2 * 2 ^ (6 + k.1)).testBit k.1 = b0 := by
  revert k b0 b1 b2; decide

private lemma testBit_code3_1 (k : Fin 3) (b0 b1 b2 : Bool) :
    (bitVal b0 * 2 ^ k.1 + bitVal b1 * 2 ^ (3 + k.1) +
      bitVal b2 * 2 ^ (6 + k.1)).testBit (3 + k.1) = b1 := by
  revert k b0 b1 b2; decide

private lemma testBit_code3_2 (k : Fin 3) (b0 b1 b2 : Bool) :
    (bitVal b0 * 2 ^ k.1 + bitVal b1 * 2 ^ (3 + k.1) +
      bitVal b2 * 2 ^ (6 + k.1)).testBit (6 + k.1) = b2 := by
  revert k b0 b1 b2; decide

private lemma interior_row_sum_eq (r : RawProf4) (n : Fin 3) (k : Fin 3) :
    (∑ j : Fin 12, sysMatQ4 r ⟨9 + k.1, by omega⟩ j * solQ4 r n j) =
      ((interiorTerms4 (rawProfCode4 r) k).map
        fun t ↦ (t.1 : ℚ) * solQ4 r n t.2).sum / 24 := by
  have hscale :
      (∑ j : Fin 12, sysMatQ4 r ⟨9 + k.1, by omega⟩ j * solQ4 r n j) =
        (∑ j : Fin 12, (sysMatZ4 r ⟨9 + k.1, by omega⟩ j : ℚ) * solQ4 r n j) / 24 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sysMatQ4_eq_div24]
    ring
  rw [hscale]
  congr 1
  let c0 := bitVal (r 0 k) * 2 ^ k.1 + bitVal (r 1 k) * 2 ^ (3 + k.1) +
    bitVal (r 2 k) * 2 ^ (6 + k.1)
  have hterms : interiorTerms4 (rawProfCode4 r) k = interiorTerms4 c0 k := by
    have h0 : (rawProfCode4 r).testBit k.1 = c0.testBit k.1 := by
      rw [testBit_code3_0]; simpa using testBit_rawProfCode4 r 0 k
    have h1 : (rawProfCode4 r).testBit (3 + k.1) = c0.testBit (3 + k.1) := by
      rw [testBit_code3_1]; simpa using testBit_rawProfCode4 r 1 k
    have h2 : (rawProfCode4 r).testBit (6 + k.1) = c0.testBit (6 + k.1) := by
      rw [testBit_code3_2]; simpa using testBit_rawProfCode4 r 2 k
    simp only [interiorTerms4, h0, h1, h2]
  rw [hterms, ← sum_coeffSum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sysMatZ4_interior_eq_prof r k j,
    sysMatZ4_interior_eq_coeffSum_aux k (r 0 k) (r 1 k) (r 2 k) j]

private lemma all_pure_solved_k4 (r : RawProf4) (n : Fin 3) (i : Fin 12) :
    (∑ j : Fin 12, sysMatQ4 r i j * solQ4 r n j) = sysRhsQ4 r n i := by
  let c := rawProfCode4 r
  have hc : c < 512 := rawProfCode4_lt r
  have hcode := all_code_solved_fast c hc
  simp only [isCodeSolvedFast, List.all_eq_true, List.mem_finRange, true_implies] at hcode
  have hn := hcode n
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hn
  obtain ⟨⟨⟨⟨⟨⟨htake, hp9⟩, hp10⟩, hp11⟩, hi0⟩, hi1⟩, hi2⟩ := hn
  let row := (solTriplesTree4.get (solIndexTree4.get c)).getD n.1 []
  have hpair : ∀ j : Fin 12, solPair4 r n j = row.getD j.1 (0, 1) := fun _ ↦ rfl
  have hpair_bnd : ∀ j : Fin 9, solPair4 r n ⟨j.1, by omega⟩ = (bndSolRow4 n).getD j.1 (0, 1) := by
    intro j
    rw [hpair, ← list_getD_take_of_lt row (0, 1) j.2, htake]
  have hden_pos : ∀ j : Fin 12, 0 < (row.getD j.1 (0, 1)).2 := by
    intro j
    by_cases hj : j.1 < 9
    · have := hpair_bnd ⟨j.1, hj⟩
      rw [hpair] at this
      rw [this]
      exact bndSolRow4_den_pos n ⟨j.1, hj⟩
    · have hj' : j.1 = 9 ∨ j.1 = 10 ∨ j.1 = 11 := by omega
      rcases hj' with h9 | h10 | h11
      · rw [h9]; exact hp9
      · rw [h10]; exact hp10
      · rw [h11]; exact hp11
  by_cases hi : i.1 < 9
  · let i9 : Fin 9 := ⟨i.1, hi⟩
    have hi_eq : i = ⟨i9.1, by omega⟩ := Fin.ext rfl
    rw [hi_eq, sysRhsQ4_bnd_eq r n i9]
    have hsplit9 :
        (∑ j : Fin 12, sysMatQ4 r ⟨i9.1, by omega⟩ j * solQ4 r n j) =
          (∑ j : Fin 9,
            sysMatQ4 (fun _ _ ↦ false) ⟨i9.1, by omega⟩ ⟨j.1, by omega⟩ *
              mkRat ((bndSolRow4 n).getD j.1 (0, 1)).1 ((bndSolRow4 n).getD j.1 (0, 1)).2) := by
      have h12 : ∀ f : Fin 12 → ℚ,
          (∑ j : Fin 12, f j) =
            (∑ j : Fin 9, f ⟨j.1, by omega⟩) + (∑ j : Fin 3, f ⟨9 + j.1, by omega⟩) := by
        intro f
        rw [sum_fin12]
        have h9 : (∑ j : Fin 9, f ⟨j.1, by omega⟩) =
            f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
          simp [Fin.sum_univ_succ, add_assoc]
        have h3 : (∑ j : Fin 3, f ⟨9 + j.1, by omega⟩) = f 9 + f 10 + f 11 := by
          rw [Fin.sum_univ_three]
          rfl
        rw [h9, h3]
        ring
      rw [h12]
      have hint0 :
          (∑ j : Fin 3, sysMatQ4 r ⟨i9.1, by omega⟩ ⟨9 + j.1, by omega⟩ *
            solQ4 r n ⟨9 + j.1, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [sysMatQ4_bnd_eq, sysMatQ4_bnd_int_zero, zero_mul]
      rw [hint0, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sysMatQ4_bnd_eq, solQ4, hpair_bnd j]
    rw [hsplit9]
    exact bnd_system_solved n i9
  · obtain ⟨k, hk_eq⟩ : ∃ k : Fin 3, i = ⟨9 + k.1, by omega⟩ :=
      ⟨⟨i.1 - 9, by omega⟩, Fin.ext (by dsimp; omega)⟩
    rw [hk_eq, interior_row_sum_eq r n k, sysRhsQ4_interior_zero r n k]
    have hrow_ok : isInteriorRowSolved c row k = true := by
      fin_cases k
      · exact hi0
      · exact hi1
      · exact hi2
    simp only [isInteriorRowSolved, beq_iff_eq] at hrow_ok
    set step : (ℤ × ℕ) → (ℤ × Fin 12) → (ℤ × ℕ) :=
      fun s term ↦ zAddFast s term.1 (row.getD term.2.1 (0, 1))
    have hfold : ∀ (l : List (ℤ × Fin 12)) (acc : ℤ × ℕ), 0 < acc.2 →
        mkRat (l.foldl step acc).1 (l.foldl step acc).2 =
          mkRat acc.1 acc.2 + (l.map fun t ↦ (t.1 : ℚ) * solQ4 r n t.2).sum := by
      intro l
      induction l with
      | nil => intro acc _; simp
      | cons x xs ih =>
        intro acc hacc
        have hx_pos : 0 < (row.getD x.2.1 (0, 1)).2 := hden_pos x.2
        have hstep_pos : 0 < (step acc x).2 := zAddFast_pos x.1 hacc hx_pos
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih (step acc x) hstep_pos]
        have hstep_rat : mkRat (step acc x).1 (step acc x).2 =
            mkRat acc.1 acc.2 + (x.1 : ℚ) * solQ4 r n x.2 := by
          dsimp only [step]
          rw [mkRat_zAddFast x.1 hacc hx_pos]
          rfl
        rw [hstep_rat, add_assoc]
    have hrat := hfold (interiorTerms4 c k) (0, 1) (by decide)
    change mkRat ((interiorTerms4 c k).foldl step (0, 1)).1
      ((interiorTerms4 c k).foldl step (0, 1)).2 = _ at hrat
    rw [hrow_ok] at hrat
    have hzero_l : mkRat 0 ((interiorTerms4 c k).foldl step (0, 1)).2 = (0 : ℚ) := by
      simp [Rat.mkRat_eq_div]
    have hzero_r : mkRat 0 1 = (0 : ℚ) := by simp
    rw [hzero_l, hzero_r, zero_add] at hrat
    rw [← hrat, zero_div]

private def updateCode4 (c nNat maskNat : ℕ) : ℕ :=
  let shift := 3 * nNat
  let cleared := c - ((c / 2 ^ shift) % 8) * 2 ^ shift
  cleared + (maskNat % 8) * 2 ^ shift

private def hasCodeDeviationFast (c : ℕ) : Bool :=
  let (nNat, maskNat) := devWitTree4.get c
  if nNat < 3 && maskNat < 8 then
    let c' := updateCode4 c nNat maskNat
    let row := (solTriplesTree4.get (solIndexTree4.get c)).getD nNat []
    let row' := (solTriplesTree4.get (solIndexTree4.get c')).getD nNat []
    ([9, 10, 11] : List ℕ).any fun idx ↦
      let p := row.getD idx (0, 1)
      let p' := row'.getD idx (0, 1)
      decide (0 < p.2 ∧ 0 < p'.2 ∧ p.1 * (p'.2 : ℤ) < p'.1 * (p.2 : ℤ))
  else false

private lemma all_code_has_deviation_fast :
    allPow2 hasCodeDeviationFast 9 0 = true := by
  decide

private lemma rawProfCode4_update (r : RawProf4) (n : Fin 3) (mask : ℕ) (hmask : mask < 8) :
    rawProfCode4 (fun m k ↦ if m == n then mask.testBit k.1 else r m k) =
      updateCode4 (rawProfCode4 r) n.1 mask := by
  rw [rawProfCode4_eq, rawProfCode4_eq]
  have hm :
      bitVal (mask.testBit 0) + 2 * bitVal (mask.testBit 1) +
      4 * bitVal (mask.testBit 2) = mask := by
    have : ∀ m < 8,
        bitVal (m.testBit 0) + 2 * bitVal (m.testBit 1) +
        4 * bitVal (m.testBit 2) = m := by
      decide
    exact this mask hmask
  have h00 := bitVal_le_one (r 0 0); have h01 := bitVal_le_one (r 0 1)
  have h02 := bitVal_le_one (r 0 2); have h10 := bitVal_le_one (r 1 0)
  have h11 := bitVal_le_one (r 1 1); have h12 := bitVal_le_one (r 1 2)
  have h20 := bitVal_le_one (r 2 0); have h21 := bitVal_le_one (r 2 1)
  have h22 := bitVal_le_one (r 2 2)
  have h00eq : ((0 : Fin 3) == 0) = true := rfl
  have h01eq : ((0 : Fin 3) == 1) = false := rfl
  have h02eq : ((0 : Fin 3) == 2) = false := rfl
  have h10eq : ((1 : Fin 3) == 0) = false := rfl
  have h11eq : ((1 : Fin 3) == 1) = true := rfl
  have h12eq : ((1 : Fin 3) == 2) = false := rfl
  have h20eq : ((2 : Fin 3) == 0) = false := rfl
  have h21eq : ((2 : Fin 3) == 1) = false := rfl
  have h22eq : ((2 : Fin 3) == 2) = true := rfl
  have hfin : n = 0 ∨ n = 1 ∨ n = 2 := by fin_cases n <;> simp
  rcases hfin with rfl | rfl | rfl
  · simp only [updateCode4, Fin.val_zero, Fin.val_one, Fin.val_two,
      h00eq, h10eq, h20eq, ↓reduceIte, Bool.false_eq_true]
    norm_num only
    omega
  · simp only [updateCode4, Fin.val_zero, Fin.val_one, Fin.val_two,
      h01eq, h11eq, h21eq, ↓reduceIte, Bool.false_eq_true]
    norm_num only
    omega
  · simp only [updateCode4, Fin.val_zero, Fin.val_one, Fin.val_two,
      h02eq, h12eq, h22eq, ↓reduceIte, Bool.false_eq_true]
    norm_num only
    omega

private lemma all_pure_has_deviation_k4 :
    ∀ r : RawProf4, hasPureDeviationQ4 r = true := by
  intro r
  have hc := allPow2_spec 9 0 all_code_has_deviation_fast (rawProfCode4 r)
    (Nat.zero_le _) (rawProfCode4_lt r)
  dsimp only [hasCodeDeviationFast] at hc
  dsimp only [hasPureDeviationQ4]
  rcases hwit : devWitTree4.get (rawProfCode4 r) with ⟨nNat, maskNat⟩
  rw [hwit] at hc
  dsimp only at hc ⊢
  by_cases hcond : (nNat < 3 && maskNat < 8) = true
  · simp only [hcond, ↓reduceIte] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨hn, hm⟩ := hcond
    simp only [hn, hm, ↓reduceDIte]
    simp only [List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq] at hc
    obtain ⟨idx, hidx_mem, hlt⟩ := hc
    have hidx_lt : idx < 12 := by rcases hidx_mem with rfl | rfl | rfl <;> omega
    rw [List.any_eq_true]
    refine ⟨⟨idx, hidx_lt⟩, List.mem_finRange _, ?_⟩
    rw [decide_eq_true_eq]
    have hc' :
        rawProfCode4 (fun m k ↦ if m == ⟨nNat, hn⟩ then maskNat.testBit k.1 else r m k) =
          updateCode4 (rawProfCode4 r) nNat maskNat :=
      rawProfCode4_update r ⟨nNat, hn⟩ maskNat hm
    simpa only [solPair4, hc'] using hlt
  · simp only [hcond] at hc
    cases hc

private def state4Index (s : State 4) : Option (Fin 12) :=
  (List.finRange 12).find? fun i ↦ decide ((nt4 i).1 = s)

private lemma state4Index_nt4 (i : Fin 12) : state4Index (nt4 i).1 = some i := by
  have hall : (List.finRange 12).all (fun j : Fin 12 ↦ decide (state4Index (nt4 j).1 = some j)) =
      true := by decide
  rw [List.all_eq_true] at hall
  exact of_decide_eq_true (hall i (List.mem_finRange i))

private lemma nt4_injective : Function.Injective nt4 := by
  intro i j h
  have h1 := state4Index_nt4 i
  rw [h, state4Index_nt4] at h1
  exact Option.some.inj h1.symm

private lemma state4Index_spec (u : NonterminalState 4) :
    ∃ i : Fin 12, state4Index u.1 = some i ∧ nt4 i = u := by
  suffices h : ∃ i : Fin 12, nt4 i = u by
    obtain ⟨i, rfl⟩ := h; exact ⟨i, state4Index_nt4 i, rfl⟩
  rcases u with ⟨⟨⟨a, c, d⟩, hsum⟩, hnt⟩
  rw [mem_terminalSet_iff_cap_eq] at hnt; push Not at hnt
  have ha4 : a ≠ 4 := fun h ↦ hnt 0 (by rw [cap_zero]; exact h)
  have hc4 : c ≠ 4 := fun h ↦ hnt 1 (by rw [cap_one]; exact h)
  have hd4 : d ≠ 4 := fun h ↦ hnt 2 (by rw [cap_two]; exact h)
  dsimp only at hsum
  have hall : ∀ a' ∈ List.range 4, ∀ c' ∈ List.range 4, ∀ d' ∈ List.range 4,
      a' + c' + d' = 4 → ∃ i : Fin 12, (nt4 i).1.1 = (a', c', d') := by decide
  obtain ⟨i, hi⟩ := hall a (List.mem_range.mpr (by omega)) c (List.mem_range.mpr (by omega))
    d (List.mem_range.mpr (by omega)) hsum
  exact ⟨i, Subtype.ext (Subtype.ext hi)⟩

private lemma state4Index_terminal (m : Fin 3) :
    state4Index (terminalState 4 m) = none := by
  have hm0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have hm1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have hm2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  fin_cases m
  · rw [hm0, terminalState_zero]; decide
  · rw [hm1, terminalState_one]; decide
  · rw [hm2, terminalState_two]; decide

private lemma sum_state_split4 (f : State 4 → ℝ) :
    ∑ s : State 4, f s =
      (∑ u : NonterminalState 4, f u.1) + ∑ n : Fin 3, f (terminalState 4 n) := by
  have hsplit :=
    (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (State 4))
      (fun s ↦ s ∉ terminalSet 4) f).symm
  rw [hsplit]
  congr 1
  · rw [Finset.sum_subtype]
    intro s
    simp
  · have hfilt :
        (Finset.univ.filter fun s : State 4 ↦ ¬ s ∉ terminalSet 4) =
          Finset.univ.image (terminalState 4) := by
      ext s
      simp [mem_terminalSet_iff, eq_comm]
    rw [hfilt, Finset.sum_image]
    intro m _ n _ hmn
    exact terminalState_injective (by decide) hmn

private lemma stationaryPayoff_k4_eq_solQ4 (b : PureStationaryProfile 4) (n : Fin 3)
    (i : Fin 12) :
    stationaryPayoff k4CounterexampleGame b.toStationaryProfile n (nt4 i).1 =
      (solQ4 (rawOfPure4 b) n i : ℝ) := by
  let r0 := rawOfPure4 b
  let vQ := solQ4 r0 n
  let V : State 4 → ℝ := fun s ↦
    match state4Index s with
    | some j => (vQ j : ℝ)
    | none => if s = terminalState 4 n then 1 else 0
  have hV_nt : ∀ u : NonterminalState 4, ∃ j : Fin 12, nt4 j = u ∧ V u.1 = (vQ j : ℝ) := by
    intro u; obtain ⟨j, hj1, hj2⟩ := state4Index_spec u; exact ⟨j, hj2, by simp [V, hj1]⟩
  have hV_term : ∀ m : Fin 3, V (terminalState 4 m) = if m = n then 1 else 0 := by
    intro m; simp only [V, state4Index_terminal]
    by_cases hmn : m = n
    · subst hmn; simp
    · have hne : terminalState 4 m ≠ terminalState 4 n :=
        fun h ↦ hmn (terminalState_injective (by decide) h)
      simp [hmn, hne]
  have hQ_eq : ∀ row : Fin 12, (∑ j : Fin 12, sysMatQ4 r0 row j * vQ j) = sysRhsQ4 r0 n row :=
    all_pure_solved_k4 r0 n
  have hsys : V = truncatedTransitionMatrix k4CounterexampleGame b.toStationaryProfile *ᵥ V +
      payoffBoundaryVec 4 n := by
    ext s
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, truncatedTransitionMatrix_apply,
      payoffBoundaryVec_apply]
    by_cases ht : s ∈ terminalSet 4
    · rw [mem_terminalSet_iff] at ht
      rcases ht with ⟨m, rfl⟩
      simp only [terminalState_mem_terminalSet, ↓reduceIte, zero_mul, Finset.sum_const_zero,
        zero_add, hV_term]
      by_cases hmn : m = n
      · subst hmn; simp
      · have hne : terminalState 4 m ≠ terminalState 4 n :=
          fun h ↦ hmn (terminalState_injective (by decide) h)
        simp [hmn, hne]
    · have hne_t : s ≠ terminalState 4 n :=
        fun h ↦ ht (h ▸ terminalState_mem_terminalSet 4 n)
      simp only [ht, ↓reduceIte, hne_t, add_zero]
      obtain ⟨row, hr_eq, hVr⟩ := hV_nt ⟨s, ht⟩
      have hs_eq : s = (nt4 row).1 := (congrArg Subtype.val hr_eq).symm
      rw [hVr, sum_state_split4]
      have hterm_sum :
          ∑ m : Fin 3,
            transitionMatrix k4CounterexampleGame b.toStationaryProfile s (terminalState 4 m) *
              V (terminalState 4 m) = (sysRhsQ4 r0 n row : ℝ) := by
        simp_rw [hV_term]
        rw [Finset.sum_eq_single n]
        · simp only [↓reduceIte, mul_one, sysRhsQ4, ntTriple4_eq, termTriple4_eq, hs_eq,
            pureTransTriple4_cast, r0]
        · intro m _ hmn; simp [hmn]
        · intro hn; exact absurd (Finset.mem_univ n) hn
      have hnt_sum :
          ∑ u : NonterminalState 4,
            transitionMatrix k4CounterexampleGame b.toStationaryProfile s u.1 * V u.1 =
          ∑ j : Fin 12,
            transitionMatrix k4CounterexampleGame b.toStationaryProfile s (nt4 j).1 *
              (vQ j : ℝ) := by
        have hsurj : Function.Surjective nt4 := by
          intro u; obtain ⟨j, _, hj⟩ := state4Index_spec u; exact ⟨j, hj⟩
        rw [← Equiv.sum_comp (Equiv.ofBijective nt4 ⟨nt4_injective, hsurj⟩)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        obtain ⟨j', hj', hVj⟩ := hV_nt (nt4 j)
        have hjj : j' = j := nt4_injective hj'; subst hjj
        simp [Equiv.ofBijective, hVj]
      rw [hterm_sum, hnt_sum]
      have hQ_real := congrArg (Rat.cast : ℚ → ℝ) (hQ_eq row)
      simp only [sysMatQ4, ntTriple4_eq, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub,
        apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero,
        pureTransTriple4_cast, r0] at hQ_real
      rw [hs_eq]
      have hdiag :
          ∑ j : Fin 12,
            ((if row = j then (1 : ℝ) else 0) -
              transitionMatrix k4CounterexampleGame b.toStationaryProfile
                (nt4 row).1 (nt4 j).1) * (vQ j : ℝ) =
          (vQ row : ℝ) -
            ∑ j : Fin 12,
              transitionMatrix k4CounterexampleGame b.toStationaryProfile (nt4 row).1 (nt4 j).1 *
                (vQ j : ℝ) := by
        simp only [sub_mul, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single row]
        · simp
        · intro j _ hjr; simp [Ne.symm hjr]
        · intro hr; exact absurd (Finset.mem_univ row) hr
      linarith
  have huniq :=
    eq_stationaryPayoff_of_payoffSystem k4CounterexampleGame b.toStationaryProfile n hsys
  have hval := congrFun huniq (nt4 i).1
  obtain ⟨i', hi', hVi⟩ := hV_nt (nt4 i)
  have hii : i' = i := nt4_injective hi'; subst hii
  linarith

private lemma exists_pure_strict_deviation_k4 (b : PureStationaryProfile 4) :
    ∃ (n : Fin 3) (d : {s : State 4 // IsInterior s} → Bool) (i : Fin 12),
      let y : {s : State 4 // IsInterior s} → ℝ := fun si ↦ if d si then 1 else 0
      have hy : ∀ si, y si ∈ Set.Icc 0 1 := fun _ ↦ by dsimp [y]; split_ifs <;> simp
      stationaryPayoff k4CounterexampleGame b.toStationaryProfile n (nt4 i).1 <
        stationaryPayoff k4CounterexampleGame (b.toStationaryProfile.update n y hy) n
          (nt4 i).1 := by
  have hdev := all_pure_has_deviation_k4 (rawOfPure4 b)
  dsimp only [hasPureDeviationQ4] at hdev
  split at hdev
  · rename_i hn
    split at hdev
    · rename_i hm
      simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq] at hdev
      obtain ⟨i, hlt⟩ := hdev
      obtain ⟨n, hn_eq⟩ : ∃ n : Fin 3,
          n = ⟨(devWitTree4.get (rawProfCode4 (rawOfPure4 b))).1, hn⟩ := ⟨_, rfl⟩
      let maskNat := (devWitTree4.get (rawProfCode4 (rawOfPure4 b))).2
      let dRaw : Fin 3 → Bool := fun k ↦ maskNat.testBit k.1
      have hupd_eq : (fun m k ↦ if m == n then dRaw k else rawOfPure4 b m k) =
          Function.update (rawOfPure4 b) n dRaw := by
        ext m k
        by_cases hmn : m = n <;> simp [hmn]
      rw [← hn_eq, hupd_eq] at hlt
      let b' : PureStationaryProfile 4 := pureOfRaw4 (Function.update (rawOfPure4 b) n dRaw)
      let d : {s : State 4 // IsInterior s} → Bool := fun si ↦ dRaw (interiorIndex4 si.1.1)
      have hb'_eq : b' = Function.update b n d := by
        ext m si
        by_cases hmn : m = n
        · subst hmn; simp [b', pureOfRaw4, d]
        · simp [b', pureOfRaw4, rawOfPure4, hmn, interiorState4_index_eq]
      have hraw_b' : rawOfPure4 b' = Function.update (rawOfPure4 b) n dRaw := by
        ext m k
        by_cases hmn : m = n
        · subst hmn; simp [b', rawOfPure4, pureOfRaw4, interiorIndex4_state_eq]
        · simp [b', rawOfPure4, pureOfRaw4, hmn, interiorIndex4_state_eq]
      let y : {s : State 4 // IsInterior s} → ℝ := fun si ↦ if d si then 1 else 0
      have hy : ∀ si, y si ∈ Set.Icc 0 1 := fun _ ↦ by dsimp [y]; split_ifs <;> simp
      have hprof : b'.toStationaryProfile = b.toStationaryProfile.update n y hy := by
        rw [hb'_eq]
        ext si
        · fin_cases n <;> simp [pure_toStationaryProfile_x₁, y]
        · fin_cases n <;> simp [pure_toStationaryProfile_x₂, y]
        · fin_cases n <;> simp [pure_toStationaryProfile_x₃, y]
      refine ⟨n, d, i, ?_⟩
      dsimp only
      rw [← hprof, stationaryPayoff_k4_eq_solQ4 b' n i,
        stationaryPayoff_k4_eq_solQ4 b n i, hraw_b']
      refine Rat.cast_lt.mpr ?_
      obtain ⟨hp1, hp2, hcross⟩ := hlt
      have hd1 : ((solPair4 (rawOfPure4 b) n i).2 : ℚ) > 0 := Nat.cast_pos.mpr hp1
      have hd2 : ((solPair4 (Function.update (rawOfPure4 b) n dRaw) n i).2 : ℚ) > 0 :=
        Nat.cast_pos.mpr hp2
      simp only [solQ4, Rat.mkRat_eq_div]
      rw [div_lt_div_iff₀ hd1 hd2]
      exact_mod_cast hcross
    · cases hdev
  · cases hdev

/-- Concrete counterexample showing that Proposition `prop0401` and Corollary `prop0404` do not
extend to deterministic stationary Nash equilibria for $K \ge 4$: for $K = 4$ and
$\mathbf{p} = (1/2, 3/4, 1/8) \in (0, 1)^3$, the game $\Gamma_3(\mathbf{p}, 4)$ has **no**
deterministic stationary Nash equilibrium (every one of the $512$ pure stationary strategy
profiles admits a strict unilateral deviation). -/
theorem not_exists_deterministic_stationaryNE_k4 :
    ∃ G : GameParams,
      G.K = 4 ∧
      ¬ ∃ x : StationaryProfile G.K,
        IsDeterministicStrategy x.toStrategyProfile ∧ IsStationaryNE G x := by
  refine ⟨k4CounterexampleGame, rfl, ?_⟩
  rintro ⟨x, hdet, hne⟩
  rw [isStationaryNE_def] at hne
  obtain ⟨b, rfl⟩ := exists_pureStationaryProfile_of_isDeterministicStrategy (by decide) hdet
  obtain ⟨n, d, i, hltR⟩ := exists_pure_strict_deviation_k4 b
  let y : {s : State 4 // IsInterior s} → ℝ := fun si ↦ if d si then 1 else 0
  have hy : ∀ si, y si ∈ Set.Icc 0 1 := fun _ ↦ by dsimp [y]; split_ifs <;> simp
  exact not_lt_of_ge (hne n (nt4 i).1 y hy) hltR

/-- Concrete counterexample showing that Proposition `prop0401` fails for $K = 4$: for
$\mathbf{p} = (1/2, 3/4, 1/8) \in (0, 1)^3$, there exists $\gamma \in (0, 1)$ such that
the discounted game $\widetilde{\Gamma}_3(\mathbf{p}, 4, \gamma)$ has **no** deterministic
stationary Nash equilibrium. -/
theorem not_exists_deterministic_discountedStationaryNE_k4 :
    ∃ (G : GameParams) (γ : ℝ),
      G.K = 4 ∧ 0 < γ ∧ γ < 1 ∧
      ¬ ∃ x : StationaryProfile G.K,
        IsDeterministicStrategy x.toStrategyProfile ∧ IsDiscountedStationaryNE G γ x := by
  have hex : ∀ b : PureStationaryProfile 4,
      ∃ (n : Fin 3) (d : {s : State 4 // IsInterior s} → Bool) (i : Fin 12)
        (γ₀ : ℝ), 0 < γ₀ ∧ γ₀ < 1 ∧
        ∀ γ ∈ Set.Ioo γ₀ 1,
          let y : {s : State 4 // IsInterior s} → ℝ := fun si ↦ if d si then 1 else 0
          have hy : ∀ si, y si ∈ Set.Icc 0 1 := fun _ ↦ by dsimp [y]; split_ifs <;> simp
          discountedPayoff k4CounterexampleGame γ b.toStationaryProfile n (nt4 i).1 <
            discountedPayoff k4CounterexampleGame γ (b.toStationaryProfile.update n y hy) n
              (nt4 i).1 := by
    intro b
    obtain ⟨n, d, i, hltR⟩ := exists_pure_strict_deviation_k4 b
    let y : {s : State 4 // IsInterior s} → ℝ := fun si ↦ if d si then 1 else 0
    have hy : ∀ si, y si ∈ Set.Icc 0 1 := fun _ ↦ by dsimp [y]; split_ifs <;> simp
    let s₀ := (nt4 i).1
    have hlim1 := tendsto_discountedPayoff_one k4CounterexampleGame b.toStationaryProfile n s₀
    have hlim2 := tendsto_discountedPayoff_one k4CounterexampleGame
      (b.toStationaryProfile.update n y hy) n s₀
    have hev : ∀ᶠ γ in 𝓝[<] (1 : ℝ),
        discountedPayoff k4CounterexampleGame γ b.toStationaryProfile n s₀ <
          discountedPayoff k4CounterexampleGame γ (b.toStationaryProfile.update n y hy) n s₀ :=
      (hlim1.eventually_lt hlim2 hltR)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    let γ₀ : ℝ := max (1 / 2) (1 - δ / 2)
    refine ⟨n, d, i, γ₀, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) (by linarith), fun γ hγ ↦ ?_⟩
    refine hδ ?_ hγ.2
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hγ.2), neg_sub]
    have : 1 - δ / 2 < γ := lt_of_le_of_lt (le_max_right _ _) hγ.1
    linarith
  choose n_of d_of i_of γ₀_of hγ₀_pos hγ₀_lt hγ₀_spec using hex
  let γMax : ℝ := Finset.univ.sup' Finset.univ_nonempty γ₀_of
  have hγMax_lt : γMax < 1 := by
    rw [Finset.sup'_lt_iff]
    intro b _
    exact hγ₀_lt b
  have hγMax_pos : 0 < γMax := by
    obtain ⟨b0⟩ := (inferInstance : Nonempty (PureStationaryProfile 4))
    exact lt_of_lt_of_le (hγ₀_pos b0) (Finset.le_sup' γ₀_of (Finset.mem_univ b0))
  let γ : ℝ := (γMax + 1) / 2
  refine ⟨k4CounterexampleGame, γ, rfl, by dsimp [γ]; linarith, by dsimp [γ]; linarith, ?_⟩
  rintro ⟨x, hdet, hne⟩
  rw [isDiscountedStationaryNE_def] at hne
  obtain ⟨b, rfl⟩ := exists_pureStationaryProfile_of_isDeterministicStrategy (by decide) hdet
  have hγ_ge : γ₀_of b < γ := by
    have hle := Finset.le_sup' γ₀_of (Finset.mem_univ b)
    dsimp [γ, γMax] at hγMax_lt ⊢
    linarith
  have hstrict := hγ₀_spec b γ ⟨hγ_ge, by dsimp [γ]; linarith⟩
  dsimp only at hstrict
  let y : {s : State 4 // IsInterior s} → ℝ := fun si ↦ if d_of b si then 1 else 0
  have hy : ∀ si, y si ∈ Set.Icc 0 1 := fun _ ↦ by dsimp [y]; split_ifs <;> simp
  exact not_lt_of_ge (hne (n_of b) (nt4 (i_of b)).1 y hy) hstrict

end Papers.arxiv_2406_07878
