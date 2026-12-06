module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sougata Bose, Rasmus Ibsen-Jensen, David
   Purser, Patrick Totzke, Pierre Vandenhove, "The Power of Counting Steps in Quantitative
   Games", arXiv:2406.17482, https://arxiv.org/abs/2406.17482. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17482.Defs
import Papers.arxiv_2406_17482.Payoffs
import Papers.arxiv_2406_17482.OpenAndUniform
import Cslib.Foundations.Combinatorics.InfiniteGraphRamsey
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Example `ex:bitIllustration` and Lemma `lem:noSCforTP` (`fig:bitIllustration`)

This module formalizes Example `ex:bitIllustration` (`fig:bitIllustration`, `main.tex:485-548`)
and Lemma `lem:noSCforTP` (`main.tex:342, 378, 482`) of Bose et al. (`arXiv:2406.17482`):
an acyclic, finitely branching arena with weights in `{-1, 0, 1}` in which all histories reaching
the same vertex have the same length, Player 1 wins `TPsupge` with a 1-bit strategy, yet no
step-counter strategy wins `TPsupge`.

## Main results

- `Papers.arxiv_2406_17482.bitIllustration_oneBit_wins`
- `Papers.arxiv_2406_17482.bitIllustration_no_stepCounter_wins`
- `Papers.arxiv_2406_17482.stepCounter_insufficient_tpSupGe_acyclic`
- `Papers.arxiv_2406_17482.bitIllustrationGt_oneBit_wins`
- `Papers.arxiv_2406_17482.bitIllustrationGt_no_stepCounter_wins`
- `Papers.arxiv_2406_17482.stepCounter_insufficient_tpSupGt_acyclic`

## References

- Sougata Bose, Rasmus Ibsen-Jensen, David Purser, Patrick Totzke, Pierre Vandenhove,
  *The Power of Counting Steps in Quantitative Games*, arXiv:2406.17482 (2024).
-/

public section

namespace Papers.arxiv_2406_17482

open Cslib

/-! ### Private Helpers -/

private theorem tpWord_singleton' (q : ℚ) : tpWord [q] = q := by
  simp [tpWord_eq_sum]

private theorem tpPrefix_succ (w : ωSequence ℚ) (n : ℕ) :
    tpPrefix w (n + 1) = tpPrefix w n + w n := by
  rw [tpPrefix_eq_tpWord_take, tpPrefix_eq_tpWord_take, ωSequence.take_succ', tpWord_append,
    tpWord_singleton']

private theorem not_mem_objTPsupGe_of_eventually_le {w : ωSequence ℚ} {N : ℕ} {c : ℚ}
    (hc : c < 0) (hbdd : ∀ j ≥ N, tpPrefix w j ≤ c) : w ∉ objTPsupGe := by
  intro hw
  rw [mem_objTPsupGe_iff_open] at hw
  obtain ⟨m, hm⟩ := exists_nat_gt (-(1 : ℚ) / c)
  let M : ℕ := max (max N m) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hmem := hw M hM1
  rw [mem_objTPsupGeOpen_iff] at hmem
  rcases hmem with ⟨j, hjM, htp⟩
  have hjN : N ≤ j := le_trans (le_trans (le_max_left N m) (le_max_left _ 1)) hjM
  have hjle : tpPrefix w j ≤ c := hbdd j hjN
  have hM_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hmc : -(1 : ℚ) / c < (M : ℚ) := by
    have : (m : ℚ) ≤ (M : ℚ) := by
      exact_mod_cast (le_trans (le_max_right N m) (le_max_left _ 1))
    linarith
  have hneg_c : 0 < -c := by linarith
  have h1 : 1 < (M : ℚ) * (-c) := by
    have hdiv : 1 / (-c) < (M : ℚ) := by
      have : -(1 : ℚ) / c = 1 / (-c) := by ring
      rwa [← this]
    rwa [div_lt_iff₀ hneg_c] at hdiv
  have h2 : (-(1 : ℚ) / (M : ℚ)) * (M : ℚ) = -1 := by field_simp
  have h3 : (-(1 : ℚ) / (M : ℚ)) * (M : ℚ) ≤ c * (M : ℚ) :=
    mul_le_mul_of_nonneg_right (le_trans htp hjle) (le_of_lt hM_pos)
  nlinarith

private theorem not_mem_objTPsupGt_of_eventually_le_zero {w : ωSequence ℚ} {N : ℕ}
    (hbdd : ∀ j ≥ N, tpPrefix w j ≤ 0) : w ∉ objTPsupGt := by
  rw [mem_objTPsupGt_iff]
  rintro ⟨m, hm, h⟩
  obtain ⟨j, hj, hle⟩ := h (max N 1) (le_max_right _ _)
  have h0 : tpPrefix w j ≤ 0 := hbdd j (le_trans (le_max_left _ _) hj)
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hpos : (0 : ℚ) < 1 / (m : ℚ) := div_pos zero_lt_one hm_pos
  linarith

private theorem not_mem_objTPsupInf_of_not_objTPsupGe {w : ωSequence ℚ}
    (h : w ∉ objTPsupGe) : w ∉ objTPsupInf := by
  intro hinf
  apply h
  rw [mem_objTPsupInf] at hinf
  rw [mem_objTPsupGe, hinf]
  exact le_top

private theorem mem_objTPsupGe_of_mem_objTPsupInf {w : ωSequence ℚ}
    (h : w ∈ objTPsupInf) : w ∈ objTPsupGe := by
  rw [mem_objTPsupInf] at h
  rw [mem_objTPsupGe, h]
  exact le_top

private theorem mem_objMPsupGe_of_mem_objTPsupInf {w : ωSequence ℚ}
    (h : w ∈ objTPsupInf) : w ∈ objMPsupGe := by
  rw [mem_objTPsupInf_iff] at h
  rw [mem_objMPsupGe_iff]
  intro m hm i hi
  rw [mem_objMPsupGeOpen_iff]
  have h1 := h 1 le_rfl i hi
  rw [mem_objTPsupInfOpen_iff] at h1
  rcases h1 with ⟨j, hij, htp⟩
  refine ⟨j, hij, ?_⟩
  rw [mpPrefix_eq]
  have hj_pos : (0 : ℚ) < (j : ℚ) := by exact_mod_cast (show 0 < j by omega)
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hnonneg : (0 : ℚ) ≤ tpPrefix w j / (j : ℚ) :=
    div_nonneg (by push_cast at htp; linarith) (le_of_lt hj_pos)
  have hneg : -(1 : ℚ) / (m : ℚ) ≤ 0 := by
    rw [neg_div]
    exact neg_nonpos.2 (div_nonneg zero_le_one (le_of_lt hm_pos))
  exact le_trans hneg hnonneg

private theorem memory_choose_eq' {V E C M : Type*} {A : Arena V E C}
    (σ : MemoryStrategy A M) {v₁ v₂ : V} (hv : v₁ = v₂)
    (hp₁ : A.owner v₁ = .p1) (hp₂ : A.owner v₂ = .p1) {m₁ m₂ : M} (hm : m₁ = m₂) :
    σ.choose v₁ hp₁ m₁ = σ.choose v₂ hp₂ m₂ := by
  subst hv; subst hm; rfl

private theorem onePlayer_memStrategy_periodic' {V E C M : Type*} {A : Arena V E C}
    (hone : ∀ v : V, A.owner v = .p1) {v₀ : V} (σ : MemoryStrategy A M)
    {ρ : Play A v₀} (hρ : (σ.toStrategy v₀).PlayConsistent ρ)
    {n₁ n₂ : ℕ} (hvert : ρ.vertex n₁ = ρ.vertex n₂)
    (hmem : σ.mem.eval (ρ.take n₁) = σ.mem.eval (ρ.take n₂)) :
    ∀ t : ℕ, ρ.vertex (n₁ + t) = ρ.vertex (n₂ + t) ∧
      σ.mem.eval (ρ.take (n₁ + t)) = σ.mem.eval (ρ.take (n₂ + t)) ∧
      ρ.edges (n₁ + t) = ρ.edges (n₂ + t) := by
  have hbase : ∀ t : ℕ, ρ.vertex (n₁ + t) = ρ.vertex (n₂ + t) ∧
      σ.mem.eval (ρ.take (n₁ + t)) = σ.mem.eval (ρ.take (n₂ + t)) := by
    intro t
    induction t with
    | zero => exact ⟨hvert, hmem⟩
    | succ t ih =>
      rcases ih with ⟨hv, hm⟩
      have he1 := (Strategy.playConsistent_iff _ _).1 hρ (n₁ + t) (hone _)
      have he2 := (Strategy.playConsistent_iff _ _).1 hρ (n₂ + t) (hone _)
      rw [MemoryStrategy.toStrategy_choose] at he1 he2
      have hv_tk : (ρ.take (n₁ + t)).target = (ρ.take (n₂ + t)).target := by
        simpa [Play.target_take] using hv
      have hedge : ρ.edges (n₁ + t) = ρ.edges (n₂ + t) := by
        rw [he1, he2]
        exact memory_choose_eq' σ hv_tk _ _ hm
      have hv' : ρ.vertex (n₁ + (t + 1)) = ρ.vertex (n₂ + (t + 1)) := by
        rw [← Nat.add_assoc, ← Nat.add_assoc, Play.vertex_succ, Play.vertex_succ, hedge]
      have hm' : σ.mem.eval (ρ.take (n₁ + (t + 1))) = σ.mem.eval (ρ.take (n₂ + (t + 1))) := by
        rw [← Nat.add_assoc, ← Nat.add_assoc, Play.take_succ, Play.take_succ,
          MemoryStructure.eval_snoc, MemoryStructure.eval_snoc, hm, hedge]
      exact ⟨hv', hm'⟩
  intro t
  rcases hbase t with ⟨hv, hm⟩
  have he1 := (Strategy.playConsistent_iff _ _).1 hρ (n₁ + t) (hone _)
  have he2 := (Strategy.playConsistent_iff _ _).1 hρ (n₂ + t) (hone _)
  rw [MemoryStrategy.toStrategy_choose] at he1 he2
  have hv_tk : (ρ.take (n₁ + t)).target = (ρ.take (n₂ + t)).target := by
    simpa [Play.target_take] using hv
  refine ⟨hv, hm, ?_⟩
  rw [he1, he2]
  exact memory_choose_eq' σ hv_tk _ _ hm

private theorem acyclic_of_strict_dist {V E C : Type*} {A : Arena V E C}
    (dist : V → ℕ) (hstep : ∀ e : E, dist (A.toVertex e) = dist (A.fromVertex e) + 1) :
    A.IsAcyclic := by
  have hlen : ∀ (v : V) (es : List E), A.IsValidHistory v es →
      dist (A.lastVertex v es) = dist v + es.length := by
    intro v es
    induction es generalizing v with
    | nil => intro _; simp [Arena.lastVertex_nil]
    | cons e rest ih =>
      intro hval
      rw [Arena.isValidHistory_cons_iff] at hval
      rw [Arena.lastVertex_cons, ih (A.toVertex e) hval.2, hstep e, hval.1]
      simp; omega
  rw [Arena.isAcyclic_iff]
  intro v es hval hne hlast
  have hdist := hlen v es hval
  rw [hlast] at hdist
  have hpos : 0 < es.length := List.length_pos_of_ne_nil hne
  omega

private theorem sameLength_of_strict_dist {V E C : Type*} {A : Arena V E C} {v₀ : V}
    (dist : V → ℕ) (h0 : dist v₀ = 0)
    (hstep : ∀ e : E, dist (A.toVertex e) = dist (A.fromVertex e) + 1)
    (h : History A v₀) : h.length = dist h.target := by
  induction h using History.recSnoc with
  | hnil => rw [History.length_nil, History.target_nil, h0]
  | hsnoc h e he ih =>
    rw [History.length_snoc, History.target_snoc, hstep e, he, ih]

/-! ### Example `ex:bitIllustration` and Lemma `lem:noSCforTP` (`fig:bitIllustration`) -/

/-- Step index at the start of round `i` in `bitIllustrationArena`. -/
def bitIllusRoundStart : ℕ → ℕ
  | 0 => 1
  | i + 1 => bitIllusRoundStart i + 2 * (2 * i + 3)

/-- Vertices of the `{-1, 0, 1}`-weighted equal-length arena of `ex:bitIllustration`
(`fig:bitIllustration`, `main.tex:485-548`). -/
inductive BitIllusV : Type
  | v0
  | v (i : ℕ)
  | u (i : ℕ)
  | p2Zero (i : ℕ) (s : Fin (2 * i + 2))
  | p2Spike (i : ℕ) (s : Fin (2 * i + 2))
  | p1Zero (i : ℕ) (s : Fin (2 * i + 2))
  | p1Spike (i : ℕ) (s : Fin (2 * i + 2))
  deriving DecidableEq

/-- Edges of `bitIllustrationArena`. -/
inductive BitIllusE : Type
  | initEdge
  | p2ChooseZero (i : ℕ)
  | p2ChooseSpike (i : ℕ)
  | p2ZeroStep (i : ℕ) (s : Fin (2 * i + 2))
  | p2SpikeStep (i : ℕ) (s : Fin (2 * i + 2))
  | p1ChooseZero (i : ℕ)
  | p1ChooseSpike (i : ℕ)
  | p1ZeroStep (i : ℕ) (s : Fin (2 * i + 2))
  | p1SpikeStep (i : ℕ) (s : Fin (2 * i + 2))
  deriving DecidableEq

/-- Strict distance function from `v0` in `bitIllustrationArena`. -/
def bitIllusDist : BitIllusV → ℕ
  | .v0 => 0
  | .v i => bitIllusRoundStart i
  | .u i => bitIllusRoundStart i + (2 * i + 3)
  | .p2Zero i s => bitIllusRoundStart i + 1 + s.1
  | .p2Spike i s => bitIllusRoundStart i + 1 + s.1
  | .p1Zero i s => bitIllusRoundStart i + (2 * i + 3) + 1 + s.1
  | .p1Spike i s => bitIllusRoundStart i + (2 * i + 3) + 1 + s.1

/-- The arena of `ex:bitIllustration` (`fig:bitIllustration`, `main.tex:485-548`), decomposed
into `{-1, 0, 1}`-weighted equal-length paths so every path to a vertex has the same length. -/
def bitIllustrationArena : Arena BitIllusV BitIllusE ℚ where
  owner
    | .u _ => .p1
    | .p1Zero _ _ => .p1
    | .p1Spike _ _ => .p1
    | _ => .p2
  fromVertex
    | .initEdge => .v0
    | .p2ChooseZero i => .v i
    | .p2ChooseSpike i => .v i
    | .p2ZeroStep i s => .p2Zero i s
    | .p2SpikeStep i s => .p2Spike i s
    | .p1ChooseZero i => .u i
    | .p1ChooseSpike i => .u i
    | .p1ZeroStep i s => .p1Zero i s
    | .p1SpikeStep i s => .p1Spike i s
  toVertex
    | .initEdge => .v 0
    | .p2ChooseZero i => .p2Zero i ⟨0, by omega⟩
    | .p2ChooseSpike i => .p2Spike i ⟨0, by omega⟩
    | .p2ZeroStep i s =>
      if h : s.1 + 1 < 2 * i + 2 then .p2Zero i ⟨s.1 + 1, h⟩ else .u i
    | .p2SpikeStep i s =>
      if h : s.1 + 1 < 2 * i + 2 then .p2Spike i ⟨s.1 + 1, h⟩ else .u i
    | .p1ChooseZero i => .p1Zero i ⟨0, by omega⟩
    | .p1ChooseSpike i => .p1Spike i ⟨0, by omega⟩
    | .p1ZeroStep i s =>
      if h : s.1 + 1 < 2 * i + 2 then .p1Zero i ⟨s.1 + 1, h⟩ else .v (i + 1)
    | .p1SpikeStep i s =>
      if h : s.1 + 1 < 2 * i + 2 then .p1Spike i ⟨s.1 + 1, h⟩ else .v (i + 1)
  col
    | .initEdge => -1
    | .p2ChooseZero _ => 0
    | .p2ChooseSpike _ => 1
    | .p2ZeroStep _ _ => 0
    | .p2SpikeStep i s => if s.1 < i then 1 else -1
    | .p1ChooseZero _ => 0
    | .p1ChooseSpike _ => 1
    | .p1ZeroStep _ _ => 0
    | .p1SpikeStep i s => if s.1 < i then 1 else -1
  nonblocking
    | .v0 => ⟨.initEdge, rfl⟩
    | .v i => ⟨.p2ChooseZero i, rfl⟩
    | .u i => ⟨.p1ChooseZero i, rfl⟩
    | .p2Zero i s => ⟨.p2ZeroStep i s, rfl⟩
    | .p2Spike i s => ⟨.p2SpikeStep i s, rfl⟩
    | .p1Zero i s => ⟨.p1ZeroStep i s, rfl⟩
    | .p1Spike i s => ⟨.p1SpikeStep i s, rfl⟩

/-- Every edge of `bitIllustrationArena` has weight in `{-1, 0, 1}`. -/
theorem bitIllustration_weights_small (e : BitIllusE) :
    bitIllustrationArena.col e = -1 ∨ bitIllustrationArena.col e = 0 ∨
      bitIllustrationArena.col e = 1 := by
  cases e with
  | initEdge => left; rfl
  | p2ChooseZero _ => right; left; rfl
  | p2ChooseSpike _ => right; right; rfl
  | p2ZeroStep _ _ => right; left; rfl
  | p2SpikeStep i s =>
    by_cases h : s.1 < i
    · right; right; simp [bitIllustrationArena, h]
    · left; simp [bitIllustrationArena, h]
  | p1ChooseZero _ => right; left; rfl
  | p1ChooseSpike _ => right; right; rfl
  | p1ZeroStep _ _ => right; left; rfl
  | p1SpikeStep i s =>
    by_cases h : s.1 < i
    · right; right; simp [bitIllustrationArena, h]
    · left; simp [bitIllustrationArena, h]

private theorem bitIllusDist_step (e : BitIllusE) :
    bitIllusDist (bitIllustrationArena.toVertex e) =
      bitIllusDist (bitIllustrationArena.fromVertex e) + 1 := by
  cases e with
  | initEdge => rfl
  | p2ChooseZero i => simp [bitIllustrationArena, bitIllusDist]
  | p2ChooseSpike i => simp [bitIllustrationArena, bitIllusDist]
  | p2ZeroStep i s =>
    dsimp only [bitIllustrationArena]
    split_ifs with h
    · simp only [bitIllusDist]; omega
    · simp only [bitIllusDist]; have := s.2; omega
  | p2SpikeStep i s =>
    dsimp only [bitIllustrationArena]
    split_ifs with h
    · simp only [bitIllusDist]; omega
    · simp only [bitIllusDist]; have := s.2; omega
  | p1ChooseZero i => simp [bitIllustrationArena, bitIllusDist]
  | p1ChooseSpike i => simp [bitIllustrationArena, bitIllusDist]
  | p1ZeroStep i s =>
    dsimp only [bitIllustrationArena]
    split_ifs with h
    · simp only [bitIllusDist]; omega
    · simp only [bitIllusDist, bitIllusRoundStart]; have := s.2; omega
  | p1SpikeStep i s =>
    dsimp only [bitIllustrationArena]
    split_ifs with h
    · simp only [bitIllusDist]; omega
    · simp only [bitIllusDist, bitIllusRoundStart]; have := s.2; omega

/-- `bitIllustrationArena` is acyclic. -/
theorem bitIllustration_isAcyclic : bitIllustrationArena.IsAcyclic :=
  acyclic_of_strict_dist bitIllusDist bitIllusDist_step

/-- Every history from `.v0` in `bitIllustrationArena` reaching vertex `w` has length
`bitIllusDist w`. -/
theorem bitIllustration_sameLength (h : History bitIllustrationArena .v0) :
    h.length = bitIllusDist h.target :=
  sameLength_of_strict_dist bitIllusDist rfl bitIllusDist_step h

/-- `bitIllustrationArena` is finitely branching (out-degree at most 2). -/
theorem bitIllustration_isFinitelyBranching : bitIllustrationArena.IsFinitelyBranching := by
  rw [Arena.isFinitelyBranching_iff]
  intro w
  cases w with
  | v0 =>
    refine (Set.finite_singleton BitIllusE.initEdge).subset ?_
    intro e he; rw [Arena.mem_outEdges] at he
    cases e <;> simp [bitIllustrationArena] at he ⊢
  | v i =>
    refine ((Set.finite_singleton (BitIllusE.p2ChooseZero i)).union
      (Set.finite_singleton (BitIllusE.p2ChooseSpike i))).subset ?_
    intro e he; rw [Arena.mem_outEdges] at he
    cases e with
    | p2ChooseZero j =>
      have hj : j = i := by simpa [bitIllustrationArena] using he
      subst hj; exact Or.inl rfl
    | p2ChooseSpike j =>
      have hj : j = i := by simpa [bitIllustrationArena] using he
      subst hj; exact Or.inr rfl
    | initEdge | p2ZeroStep _ _ | p2SpikeStep _ _ | p1ChooseZero _ | p1ChooseSpike _
    | p1ZeroStep _ _ | p1SpikeStep _ _ => simp [bitIllustrationArena] at he
  | u i =>
    refine ((Set.finite_singleton (BitIllusE.p1ChooseZero i)).union
      (Set.finite_singleton (BitIllusE.p1ChooseSpike i))).subset ?_
    intro e he; rw [Arena.mem_outEdges] at he
    cases e with
    | p1ChooseZero j =>
      have hj : j = i := by simpa [bitIllustrationArena] using he
      subst hj; exact Or.inl rfl
    | p1ChooseSpike j =>
      have hj : j = i := by simpa [bitIllustrationArena] using he
      subst hj; exact Or.inr rfl
    | initEdge | p2ChooseZero _ | p2ChooseSpike _ | p2ZeroStep _ _ | p2SpikeStep _ _
    | p1ZeroStep _ _ | p1SpikeStep _ _ => simp [bitIllustrationArena] at he
  | p2Zero i s =>
    refine (Set.finite_singleton (BitIllusE.p2ZeroStep i s)).subset ?_
    intro e he; rw [Arena.mem_outEdges] at he
    cases e with
    | p2ZeroStep j t =>
      simp only [bitIllustrationArena, BitIllusV.p2Zero.injEq] at he
      rcases he with ⟨rfl, hst⟩
      cases eq_of_heq hst; rfl
    | initEdge | p2ChooseZero _ | p2ChooseSpike _ | p2SpikeStep _ _ | p1ChooseZero _
    | p1ChooseSpike _ | p1ZeroStep _ _ | p1SpikeStep _ _ => simp [bitIllustrationArena] at he
  | p2Spike i s =>
    refine (Set.finite_singleton (BitIllusE.p2SpikeStep i s)).subset ?_
    intro e he; rw [Arena.mem_outEdges] at he
    cases e with
    | p2SpikeStep j t =>
      simp only [bitIllustrationArena, BitIllusV.p2Spike.injEq] at he
      rcases he with ⟨rfl, hst⟩
      cases eq_of_heq hst; rfl
    | initEdge | p2ChooseZero _ | p2ChooseSpike _ | p2ZeroStep _ _ | p1ChooseZero _
    | p1ChooseSpike _ | p1ZeroStep _ _ | p1SpikeStep _ _ => simp [bitIllustrationArena] at he
  | p1Zero i s =>
    refine (Set.finite_singleton (BitIllusE.p1ZeroStep i s)).subset ?_
    intro e he; rw [Arena.mem_outEdges] at he
    cases e with
    | p1ZeroStep j t =>
      simp only [bitIllustrationArena, BitIllusV.p1Zero.injEq] at he
      rcases he with ⟨rfl, hst⟩
      cases eq_of_heq hst; rfl
    | initEdge | p2ChooseZero _ | p2ChooseSpike _ | p2ZeroStep _ _ | p2SpikeStep _ _
    | p1ChooseZero _ | p1ChooseSpike _ | p1SpikeStep _ _ => simp [bitIllustrationArena] at he
  | p1Spike i s =>
    refine (Set.finite_singleton (BitIllusE.p1SpikeStep i s)).subset ?_
    intro e he; rw [Arena.mem_outEdges] at he
    cases e with
    | p1SpikeStep j t =>
      simp only [bitIllustrationArena, BitIllusV.p1Spike.injEq] at he
      rcases he with ⟨rfl, hst⟩
      cases eq_of_heq hst; rfl
    | initEdge | p2ChooseZero _ | p2ChooseSpike _ | p2ZeroStep _ _ | p2SpikeStep _ _
    | p1ChooseZero _ | p1ChooseSpike _ | p1ZeroStep _ _ => simp [bitIllustrationArena] at he

/-! #### Chain Traversal Helpers for `bitIllustrationArena` -/

private theorem bitIllus_p2Zero_walk (ρ : Play bitIllustrationArena .v0) {n i : ℕ}
    (hv : ρ.vertex n = .p2Zero i ⟨0, by omega⟩) :
    ρ.vertex (n + (2 * i + 2)) = .u i ∧
    (∀ k ≤ 2 * i + 2, tpPrefix ρ.col (n + k) = tpPrefix ρ.col n) ∧
    (∀ (σ : MemoryStrategy bitIllustrationArena Bool),
      (∀ s, σ.mem.update (σ.mem.eval (ρ.take n)) (.p2ZeroStep i s) =
        σ.mem.eval (ρ.take n)) →
      σ.mem.eval (ρ.take (n + (2 * i + 2))) = σ.mem.eval (ρ.take n)) := by
  have hwalk : ∀ k ≤ 2 * i + 2,
      (∀ hk : k < 2 * i + 2, ρ.vertex (n + k) = .p2Zero i ⟨k, hk⟩) ∧
      (k = 2 * i + 2 → ρ.vertex (n + k) = .u i) ∧
      tpPrefix ρ.col (n + k) = tpPrefix ρ.col n := by
    intro k hk
    induction k with
    | zero => exact ⟨fun _ => by simpa using hv, fun h => by omega, by simp⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨hvk, _, htp⟩
      have hk_lt : k < 2 * i + 2 := by omega
      have hvn : ρ.vertex (n + k) = .p2Zero i ⟨k, hk_lt⟩ := hvk hk_lt
      have hfv : bitIllustrationArena.fromVertex (ρ.edges (n + k)) = .p2Zero i ⟨k, hk_lt⟩ := by
        rw [ρ.fromVertex_edges, hvn]
      have hed : ρ.edges (n + k) = .p2ZeroStep i ⟨k, hk_lt⟩ := by
        cases he : ρ.edges (n + k) with
        | p2ZeroStep j t =>
          rw [he] at hfv; simp only [bitIllustrationArena, BitIllusV.p2Zero.injEq] at hfv
          rcases hfv with ⟨rfl, hst⟩
          cases eq_of_heq hst; rfl
        | initEdge | p2ChooseZero _ | p2ChooseSpike _ | p2SpikeStep _ _ | p1ChooseZero _
        | p1ChooseSpike _ | p1ZeroStep _ _ | p1SpikeStep _ _ =>
          simp [bitIllustrationArena, he] at hfv
      have htp' : tpPrefix ρ.col (n + (k + 1)) = tpPrefix ρ.col n := by
        rw [← Nat.add_assoc, tpPrefix_succ, Play.col_apply, hed, htp]
        change tpPrefix ρ.col n + 0 = tpPrefix ρ.col n
        ring
      refine ⟨fun hk' => ?_, fun hlast => ?_, htp'⟩
      · rw [← Nat.add_assoc, Play.vertex_succ, hed]
        dsimp only [bitIllustrationArena]; simp only [hk', ↓reduceDIte]
      · rw [← Nat.add_assoc, Play.vertex_succ, hed]
        have hnot : ¬ k + 1 < 2 * i + 2 := by omega
        dsimp only [bitIllustrationArena]; simp only [hnot, ↓reduceDIte]
  refine ⟨(hwalk (2 * i + 2) le_rfl).2.1 rfl, fun k hk => (hwalk k hk).2.2, ?_⟩
  intro σ hupd
  have hmem : ∀ k ≤ 2 * i + 2, σ.mem.eval (ρ.take (n + k)) = σ.mem.eval (ρ.take n) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < 2 * i + 2 := by omega
      have hvn := (hwalk k (by omega)).1 hk_lt
      have hfv : bitIllustrationArena.fromVertex (ρ.edges (n + k)) = .p2Zero i ⟨k, hk_lt⟩ := by
        rw [ρ.fromVertex_edges, hvn]
      have hed : ρ.edges (n + k) = .p2ZeroStep i ⟨k, hk_lt⟩ := by
        cases he : ρ.edges (n + k) with
        | p2ZeroStep j t =>
          rw [he] at hfv; simp only [bitIllustrationArena, BitIllusV.p2Zero.injEq] at hfv
          rcases hfv with ⟨rfl, hst⟩
          cases eq_of_heq hst; rfl
        | initEdge | p2ChooseZero _ | p2ChooseSpike _ | p2SpikeStep _ _ | p1ChooseZero _
        | p1ChooseSpike _ | p1ZeroStep _ _ | p1SpikeStep _ _ =>
          simp [bitIllustrationArena, he] at hfv
      rw [← Nat.add_assoc, Play.take_succ, MemoryStructure.eval_snoc, ih (by omega), hed]
      exact hupd ⟨k, hk_lt⟩
  exact hmem (2 * i + 2) le_rfl

private theorem bitIllus_p2Spike_walk (ρ : Play bitIllustrationArena .v0) {n i : ℕ}
    (hv : ρ.vertex n = .p2Spike i ⟨0, by omega⟩) :
    ρ.vertex (n + (2 * i + 2)) = .u i ∧
    tpPrefix ρ.col (n + i) = tpPrefix ρ.col n + (i : ℚ) ∧
    tpPrefix ρ.col (n + (2 * i + 2)) = tpPrefix ρ.col n - 2 ∧
    (∀ k ≤ 2 * i + 2, tpPrefix ρ.col (n + k) ≤ tpPrefix ρ.col n + (i : ℚ)) ∧
    (∀ (σ : MemoryStrategy bitIllustrationArena Bool),
      (∀ s, σ.mem.update (σ.mem.eval (ρ.take n)) (.p2SpikeStep i s) =
        σ.mem.eval (ρ.take n)) →
      σ.mem.eval (ρ.take (n + (2 * i + 2))) = σ.mem.eval (ρ.take n)) := by
  have hwalk : ∀ k ≤ 2 * i + 2,
      (∀ hk : k < 2 * i + 2, ρ.vertex (n + k) = .p2Spike i ⟨k, hk⟩) ∧
      (k = 2 * i + 2 → ρ.vertex (n + k) = .u i) ∧
      tpPrefix ρ.col (n + k) = tpPrefix ρ.col n +
        (if k ≤ i then (k : ℚ) else 2 * (i : ℚ) - (k : ℚ)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ => by simpa using hv, fun h => by omega, ?_⟩
      simp
    | succ k ih =>
      rcases ih (by omega) with ⟨hvk, _, htp⟩
      have hk_lt : k < 2 * i + 2 := by omega
      have hvn : ρ.vertex (n + k) = .p2Spike i ⟨k, hk_lt⟩ := hvk hk_lt
      have hfv : bitIllustrationArena.fromVertex (ρ.edges (n + k)) = .p2Spike i ⟨k, hk_lt⟩ := by
        rw [ρ.fromVertex_edges, hvn]
      have hed : ρ.edges (n + k) = .p2SpikeStep i ⟨k, hk_lt⟩ := by
        cases he : ρ.edges (n + k) with
        | p2SpikeStep j t =>
          rw [he] at hfv; simp only [bitIllustrationArena, BitIllusV.p2Spike.injEq] at hfv
          rcases hfv with ⟨rfl, hst⟩
          cases eq_of_heq hst; rfl
        | initEdge | p2ChooseZero _ | p2ChooseSpike _ | p2ZeroStep _ _ | p1ChooseZero _
        | p1ChooseSpike _ | p1ZeroStep _ _ | p1SpikeStep _ _ =>
          simp [bitIllustrationArena, he] at hfv
      have htp' : tpPrefix ρ.col (n + (k + 1)) = tpPrefix ρ.col n +
          (if k + 1 ≤ i then ((k + 1 : ℕ) : ℚ) else 2 * (i : ℚ) - ((k + 1 : ℕ) : ℚ)) := by
        rw [← Nat.add_assoc, tpPrefix_succ, Play.col_apply, hed, htp]
        change tpPrefix ρ.col n + (if k ≤ i then (k : ℚ) else 2 * (i : ℚ) - (k : ℚ)) +
          (if k < i then (1 : ℚ) else -1) = _
        by_cases hki : k < i
        · have hle1 : k ≤ i := le_of_lt hki
          have hle2 : k + 1 ≤ i := hki
          simp only [hki, hle1, hle2, ↓reduceIte]
          push_cast; ring
        · by_cases heq : k = i
          · subst heq
            have hnot2 : ¬ k + 1 ≤ k := by omega
            simp only [hki, le_rfl, hnot2, ↓reduceIte]
            push_cast; ring
          · have hnot1 : ¬ k ≤ i := by omega
            have hnot2 : ¬ k + 1 ≤ i := by omega
            simp only [hki, hnot1, hnot2, ↓reduceIte]
            push_cast; ring
      refine ⟨fun hk' => ?_, fun hlast => ?_, htp'⟩
      · rw [← Nat.add_assoc, Play.vertex_succ, hed]
        dsimp only [bitIllustrationArena]; simp only [hk', ↓reduceDIte]
      · rw [← Nat.add_assoc, Play.vertex_succ, hed]
        have hnot : ¬ k + 1 < 2 * i + 2 := by omega
        dsimp only [bitIllustrationArena]; simp only [hnot, ↓reduceDIte]
  refine ⟨(hwalk (2 * i + 2) le_rfl).2.1 rfl, ?_, ?_, ?_, ?_⟩
  · have h := (hwalk i (by omega)).2.2
    simpa using h
  · have h := (hwalk (2 * i + 2) le_rfl).2.2
    have hnot : ¬ 2 * i + 2 ≤ i := by omega
    simp only [hnot, ↓reduceIte] at h
    rw [h]; push_cast; ring
  · intro k hk
    rw [(hwalk k hk).2.2]
    split_ifs with hki
    · have : (k : ℚ) ≤ (i : ℚ) := by exact_mod_cast hki
      linarith
    · have : (i : ℚ) ≤ (k : ℚ) := by exact_mod_cast (show i ≤ k by omega)
      linarith
  · intro σ hupd
    have hmem : ∀ k ≤ 2 * i + 2, σ.mem.eval (ρ.take (n + k)) = σ.mem.eval (ρ.take n) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < 2 * i + 2 := by omega
        have hvn := (hwalk k (by omega)).1 hk_lt
        have hfv : bitIllustrationArena.fromVertex (ρ.edges (n + k)) = .p2Spike i ⟨k, hk_lt⟩ := by
          rw [ρ.fromVertex_edges, hvn]
        have hed : ρ.edges (n + k) = .p2SpikeStep i ⟨k, hk_lt⟩ := by
          cases he : ρ.edges (n + k) with
          | p2SpikeStep j t =>
            rw [he] at hfv; simp only [bitIllustrationArena, BitIllusV.p2Spike.injEq] at hfv
            rcases hfv with ⟨rfl, hst⟩
            cases eq_of_heq hst; rfl
          | initEdge | p2ChooseZero _ | p2ChooseSpike _ | p2ZeroStep _ _ | p1ChooseZero _
          | p1ChooseSpike _ | p1ZeroStep _ _ | p1SpikeStep _ _ =>
            simp [bitIllustrationArena, he] at hfv
        rw [← Nat.add_assoc, Play.take_succ, MemoryStructure.eval_snoc, ih (by omega), hed]
        exact hupd ⟨k, hk_lt⟩
    exact hmem (2 * i + 2) le_rfl

private theorem bitIllus_p1Zero_walk (ρ : Play bitIllustrationArena .v0) {n i : ℕ}
    (hv : ρ.vertex n = .p1Zero i ⟨0, by omega⟩) :
    ρ.vertex (n + (2 * i + 2)) = .v (i + 1) ∧
    (∀ k ≤ 2 * i + 2, tpPrefix ρ.col (n + k) = tpPrefix ρ.col n) := by
  have hwalk : ∀ k ≤ 2 * i + 2,
      (∀ hk : k < 2 * i + 2, ρ.vertex (n + k) = .p1Zero i ⟨k, hk⟩) ∧
      (k = 2 * i + 2 → ρ.vertex (n + k) = .v (i + 1)) ∧
      tpPrefix ρ.col (n + k) = tpPrefix ρ.col n := by
    intro k hk
    induction k with
    | zero => exact ⟨fun _ => by simpa using hv, fun h => by omega, by simp⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨hvk, _, htp⟩
      have hk_lt : k < 2 * i + 2 := by omega
      have hvn : ρ.vertex (n + k) = .p1Zero i ⟨k, hk_lt⟩ := hvk hk_lt
      have hfv : bitIllustrationArena.fromVertex (ρ.edges (n + k)) = .p1Zero i ⟨k, hk_lt⟩ := by
        rw [ρ.fromVertex_edges, hvn]
      have hed : ρ.edges (n + k) = .p1ZeroStep i ⟨k, hk_lt⟩ := by
        cases he : ρ.edges (n + k) with
        | p1ZeroStep j t =>
          rw [he] at hfv; simp only [bitIllustrationArena, BitIllusV.p1Zero.injEq] at hfv
          rcases hfv with ⟨rfl, hst⟩
          cases eq_of_heq hst; rfl
        | initEdge | p2ChooseZero _ | p2ChooseSpike _ | p2ZeroStep _ _ | p2SpikeStep _ _
        | p1ChooseZero _ | p1ChooseSpike _ | p1SpikeStep _ _ =>
          simp [bitIllustrationArena, he] at hfv
      have htp' : tpPrefix ρ.col (n + (k + 1)) = tpPrefix ρ.col n := by
        rw [← Nat.add_assoc, tpPrefix_succ, Play.col_apply, hed, htp]
        change tpPrefix ρ.col n + 0 = tpPrefix ρ.col n
        ring
      refine ⟨fun hk' => ?_, fun hlast => ?_, htp'⟩
      · rw [← Nat.add_assoc, Play.vertex_succ, hed]
        dsimp only [bitIllustrationArena]; simp only [hk', ↓reduceDIte]
      · rw [← Nat.add_assoc, Play.vertex_succ, hed]
        have hnot : ¬ k + 1 < 2 * i + 2 := by omega
        dsimp only [bitIllustrationArena]; simp only [hnot, ↓reduceDIte]
  exact ⟨(hwalk (2 * i + 2) le_rfl).2.1 rfl, fun k hk => (hwalk k hk).2.2⟩

private theorem bitIllus_p1Spike_walk (ρ : Play bitIllustrationArena .v0) {n i : ℕ}
    (hv : ρ.vertex n = .p1Spike i ⟨0, by omega⟩) :
    ρ.vertex (n + (2 * i + 2)) = .v (i + 1) ∧
    tpPrefix ρ.col (n + i) = tpPrefix ρ.col n + (i : ℚ) ∧
    tpPrefix ρ.col (n + (2 * i + 2)) = tpPrefix ρ.col n - 2 ∧
    (∀ k ≤ 2 * i + 2, tpPrefix ρ.col (n + k) ≤ tpPrefix ρ.col n + (i : ℚ)) := by
  have hwalk : ∀ k ≤ 2 * i + 2,
      (∀ hk : k < 2 * i + 2, ρ.vertex (n + k) = .p1Spike i ⟨k, hk⟩) ∧
      (k = 2 * i + 2 → ρ.vertex (n + k) = .v (i + 1)) ∧
      tpPrefix ρ.col (n + k) = tpPrefix ρ.col n +
        (if k ≤ i then (k : ℚ) else 2 * (i : ℚ) - (k : ℚ)) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun _ => by simpa using hv, fun h => by omega, by simp⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨hvk, _, htp⟩
      have hk_lt : k < 2 * i + 2 := by omega
      have hvn : ρ.vertex (n + k) = .p1Spike i ⟨k, hk_lt⟩ := hvk hk_lt
      have hfv : bitIllustrationArena.fromVertex (ρ.edges (n + k)) = .p1Spike i ⟨k, hk_lt⟩ := by
        rw [ρ.fromVertex_edges, hvn]
      have hed : ρ.edges (n + k) = .p1SpikeStep i ⟨k, hk_lt⟩ := by
        cases he : ρ.edges (n + k) with
        | p1SpikeStep j t =>
          rw [he] at hfv; simp only [bitIllustrationArena, BitIllusV.p1Spike.injEq] at hfv
          rcases hfv with ⟨rfl, hst⟩
          cases eq_of_heq hst; rfl
        | initEdge | p2ChooseZero _ | p2ChooseSpike _ | p2ZeroStep _ _ | p2SpikeStep _ _
        | p1ChooseZero _ | p1ChooseSpike _ | p1ZeroStep _ _ =>
          simp [bitIllustrationArena, he] at hfv
      have htp' : tpPrefix ρ.col (n + (k + 1)) = tpPrefix ρ.col n +
          (if k + 1 ≤ i then ((k + 1 : ℕ) : ℚ) else 2 * (i : ℚ) - ((k + 1 : ℕ) : ℚ)) := by
        rw [← Nat.add_assoc, tpPrefix_succ, Play.col_apply, hed, htp]
        change tpPrefix ρ.col n + (if k ≤ i then (k : ℚ) else 2 * (i : ℚ) - (k : ℚ)) +
          (if k < i then (1 : ℚ) else -1) = _
        by_cases hki : k < i
        · have hle1 : k ≤ i := le_of_lt hki
          have hle2 : k + 1 ≤ i := hki
          simp only [hki, hle1, hle2, ↓reduceIte]
          push_cast; ring
        · by_cases heq : k = i
          · subst heq
            have hnot2 : ¬ k + 1 ≤ k := by omega
            simp only [hki, le_rfl, hnot2, ↓reduceIte]
            push_cast; ring
          · have hnot1 : ¬ k ≤ i := by omega
            have hnot2 : ¬ k + 1 ≤ i := by omega
            simp only [hki, hnot1, hnot2, ↓reduceIte]
            push_cast; ring
      refine ⟨fun hk' => ?_, fun hlast => ?_, htp'⟩
      · rw [← Nat.add_assoc, Play.vertex_succ, hed]
        dsimp only [bitIllustrationArena]; simp only [hk', ↓reduceDIte]
      · rw [← Nat.add_assoc, Play.vertex_succ, hed]
        have hnot : ¬ k + 1 < 2 * i + 2 := by omega
        dsimp only [bitIllustrationArena]; simp only [hnot, ↓reduceDIte]
  refine ⟨(hwalk (2 * i + 2) le_rfl).2.1 rfl, ?_, ?_, ?_⟩
  · simpa using (hwalk i (by omega)).2.2
  · have h := (hwalk (2 * i + 2) le_rfl).2.2
    have hnot : ¬ 2 * i + 2 ≤ i := by omega
    simp only [hnot, ↓reduceIte] at h
    rw [h]; push_cast; ring
  · intro k hk
    rw [(hwalk k hk).2.2]
    split_ifs with hki
    · have : (k : ℚ) ≤ (i : ℚ) := by exact_mod_cast hki
      linarith
    · have : (i : ℚ) ≤ (k : ℚ) := by exact_mod_cast (show i ≤ k by omega)
      linarith

private def bitIllusOneBitStrat : MemoryStrategy bitIllustrationArena Bool where
  mem :=
    { init := false
      update := fun b e =>
        match e with
        | .p2ChooseZero _ => false
        | .p2ChooseSpike _ => true
        | _ => b }
  choose := fun w hp b => by
    cases w with
    | u i => exact if b then .p1ChooseZero i else .p1ChooseSpike i
    | p1Zero i s => exact .p1ZeroStep i s
    | p1Spike i s => exact .p1SpikeStep i s
    | v0 | v _ | p2Zero _ _ | p2Spike _ _ => cases hp
  choose_valid := fun w hp b => by
    cases w with
    | u i => dsimp only; split_ifs <;> rfl
    | p1Zero i s => rfl
    | p1Spike i s => rfl
    | v0 | v _ | p2Zero _ _ | p2Spike _ _ => cases hp

private theorem bitIllusOneBit_round_zero (ρ : Play bitIllustrationArena .v0)
    (hρ : (bitIllusOneBitStrat.toStrategy .v0).PlayConsistent ρ) :
    ∀ i : ℕ, ∃ j, bitIllusRoundStart i ≤ j ∧ tpPrefix ρ.col j = 0 := by
  let σ := bitIllusOneBitStrat
  have hρ : (σ.toStrategy .v0).PlayConsistent ρ := hρ
  have he0 : ρ.edges 0 = .initEdge := by
    have hv := ρ.valid_zero
    cases he : ρ.edges 0 with
    | initEdge => rfl
    | p2ChooseZero _ | p2ChooseSpike _ | p2ZeroStep _ _ | p2SpikeStep _ _
    | p1ChooseZero _ | p1ChooseSpike _ | p1ZeroStep _ _ | p1SpikeStep _ _ =>
      simp [bitIllustrationArena, he] at hv
  have hv1 : ρ.vertex (bitIllusRoundStart 0) = .v 0 := by
    change ρ.vertex 1 = .v 0
    rw [Play.vertex_succ, he0]; rfl
  have htp1 : tpPrefix ρ.col (bitIllusRoundStart 0) = -1 := by
    change tpPrefix ρ.col 1 = -1
    rw [tpPrefix_succ, tpPrefix_zero, Play.col_apply, he0]
    change 0 + (-1 : ℚ) = -1
    ring
  have hround : ∀ i : ℕ,
      ρ.vertex (bitIllusRoundStart i) = .v i ∧
      tpPrefix ρ.col (bitIllusRoundStart i) = -((i + 1 : ℕ) : ℚ) ∧
      ∃ j, bitIllusRoundStart i ≤ j ∧ tpPrefix ρ.col j = 0 := by
    have hinv : ∀ i : ℕ,
        ρ.vertex (bitIllusRoundStart i) = .v i ∧
        tpPrefix ρ.col (bitIllusRoundStart i) = -((i + 1 : ℕ) : ℚ) := by
      intro i
      induction i with
      | zero => exact ⟨hv1, by simpa using htp1⟩
      | succ i ih =>
        rcases ih with ⟨hvi, htpi⟩
        set n := bitIllusRoundStart i
        have hfv : bitIllustrationArena.fromVertex (ρ.edges n) = .v i := by
          rw [ρ.fromVertex_edges, hvi]
        cases he : ρ.edges n with
        | p2ChooseZero i' =>
          have hi' : i' = i := by simpa [bitIllustrationArena, he] using hfv
          subst i'
          have hv_n1 : ρ.vertex (n + 1) = .p2Zero i ⟨0, by omega⟩ := by
            rw [Play.vertex_succ, he]; rfl
          have htp_n1 : tpPrefix ρ.col (n + 1) = -((i + 1 : ℕ) : ℚ) := by
            rw [tpPrefix_succ, Play.col_apply, he, htpi]
            change -((i + 1 : ℕ) : ℚ) + 0 = -((i + 1 : ℕ) : ℚ)
            ring
          have hm_n1 : σ.mem.eval (ρ.take (n + 1)) = false := by
            rw [Play.take_succ, MemoryStructure.eval_snoc, he]; rfl
          rcases bitIllus_p2Zero_walk ρ hv_n1 with ⟨hv_u, htp_u, hmem_u⟩
          have hm_u : σ.mem.eval (ρ.take (n + 1 + (2 * i + 2))) = false := by
            rw [hmem_u σ (fun _ => rfl), hm_n1]
          have hu_idx : n + 1 + (2 * i + 2) = n + (2 * i + 3) := by omega
          rw [hu_idx] at hv_u hm_u
          have hp_u : bitIllustrationArena.owner (ρ.vertex (n + (2 * i + 3))) = .p1 := by
            rw [hv_u]; rfl
          have hstep := (Strategy.playConsistent_iff _ _).1 hρ (n + (2 * i + 3)) hp_u
          rw [MemoryStrategy.toStrategy_choose] at hstep
          have he_u : ρ.edges (n + (2 * i + 3)) = .p1ChooseSpike i := by
            rw [hstep, memory_choose_eq' σ (by rw [Play.target_take, hv_u]) _ rfl hm_u]
            rfl
          have hv_s : ρ.vertex (n + (2 * i + 3) + 1) = .p1Spike i ⟨0, by omega⟩ := by
            rw [Play.vertex_succ, he_u]; rfl
          have htp_s : tpPrefix ρ.col (n + (2 * i + 3) + 1) = -((i + 1 : ℕ) : ℚ) + 1 := by
            rw [tpPrefix_succ, Play.col_apply, he_u, ← hu_idx, htp_u (2 * i + 2) le_rfl, htp_n1]
            rfl
          rcases bitIllus_p1Spike_walk ρ hv_s with ⟨hv_next, _, htp_next, _⟩
          have hidx : n + (2 * i + 3) + 1 + (2 * i + 2) = bitIllusRoundStart (i + 1) := by
            simp only [bitIllusRoundStart, n]; omega
          rw [hidx] at hv_next htp_next
          refine ⟨hv_next, ?_⟩
          rw [htp_next, htp_s]; push_cast; ring
        | p2ChooseSpike i' =>
          have hi' : i' = i := by simpa [bitIllustrationArena, he] using hfv
          subst i'
          have hv_n1 : ρ.vertex (n + 1) = .p2Spike i ⟨0, by omega⟩ := by
            rw [Play.vertex_succ, he]; rfl
          have htp_n1 : tpPrefix ρ.col (n + 1) = -((i + 1 : ℕ) : ℚ) + 1 := by
            rw [tpPrefix_succ, Play.col_apply, he, htpi]; rfl
          have hm_n1 : σ.mem.eval (ρ.take (n + 1)) = true := by
            rw [Play.take_succ, MemoryStructure.eval_snoc, he]; rfl
          rcases bitIllus_p2Spike_walk ρ hv_n1 with ⟨hv_u, _, htp_u, _, hmem_u⟩
          have hm_u : σ.mem.eval (ρ.take (n + 1 + (2 * i + 2))) = true := by
            rw [hmem_u σ (fun _ => rfl), hm_n1]
          have hu_idx : n + 1 + (2 * i + 2) = n + (2 * i + 3) := by omega
          rw [hu_idx] at hv_u hm_u htp_u
          have hp_u : bitIllustrationArena.owner (ρ.vertex (n + (2 * i + 3))) = .p1 := by
            rw [hv_u]; rfl
          have hstep := (Strategy.playConsistent_iff _ _).1 hρ (n + (2 * i + 3)) hp_u
          rw [MemoryStrategy.toStrategy_choose] at hstep
          have he_u : ρ.edges (n + (2 * i + 3)) = .p1ChooseZero i := by
            rw [hstep, memory_choose_eq' σ (by rw [Play.target_take, hv_u]) _ rfl hm_u]
            rfl
          have hv_z : ρ.vertex (n + (2 * i + 3) + 1) = .p1Zero i ⟨0, by omega⟩ := by
            rw [Play.vertex_succ, he_u]; rfl
          have htp_z : tpPrefix ρ.col (n + (2 * i + 3) + 1) = -((i + 1 : ℕ) : ℚ) - 1 := by
            rw [tpPrefix_succ, Play.col_apply, he_u, htp_u, htp_n1]
            change -((i + 1 : ℕ) : ℚ) + 1 - 2 + 0 = -((i + 1 : ℕ) : ℚ) - 1
            ring
          rcases bitIllus_p1Zero_walk ρ hv_z with ⟨hv_next, htp_next⟩
          have hidx : n + (2 * i + 3) + 1 + (2 * i + 2) = bitIllusRoundStart (i + 1) := by
            simp only [bitIllusRoundStart, n]; omega
          have htp_end := htp_next (2 * i + 2) le_rfl
          rw [hidx] at hv_next htp_end
          refine ⟨hv_next, ?_⟩
          rw [htp_end, htp_z]; push_cast; ring
        | initEdge | p2ZeroStep _ _ | p2SpikeStep _ _ | p1ChooseZero _ | p1ChooseSpike _
        | p1ZeroStep _ _ | p1SpikeStep _ _ => simp [bitIllustrationArena, he] at hfv
    intro i
    rcases hinv i with ⟨hvi, htpi⟩
    refine ⟨hvi, htpi, ?_⟩
    set n := bitIllusRoundStart i
    have hfv : bitIllustrationArena.fromVertex (ρ.edges n) = .v i := by
      rw [ρ.fromVertex_edges, hvi]
    cases he : ρ.edges n with
    | p2ChooseZero i' =>
      have hi' : i' = i := by simpa [bitIllustrationArena, he] using hfv
      subst i'
      have hv_n1 : ρ.vertex (n + 1) = .p2Zero i ⟨0, by omega⟩ := by
        rw [Play.vertex_succ, he]; rfl
      have htp_n1 : tpPrefix ρ.col (n + 1) = -((i + 1 : ℕ) : ℚ) := by
        rw [tpPrefix_succ, Play.col_apply, he, htpi]
        change -((i + 1 : ℕ) : ℚ) + 0 = -((i + 1 : ℕ) : ℚ)
        ring
      have hm_n1 : σ.mem.eval (ρ.take (n + 1)) = false := by
        rw [Play.take_succ, MemoryStructure.eval_snoc, he]; rfl
      rcases bitIllus_p2Zero_walk ρ hv_n1 with ⟨hv_u, htp_u, hmem_u⟩
      have hm_u : σ.mem.eval (ρ.take (n + 1 + (2 * i + 2))) = false := by
        rw [hmem_u σ (fun _ => rfl), hm_n1]
      have hu_idx : n + 1 + (2 * i + 2) = n + (2 * i + 3) := by omega
      rw [hu_idx] at hv_u hm_u
      have hp_u : bitIllustrationArena.owner (ρ.vertex (n + (2 * i + 3))) = .p1 := by
        rw [hv_u]; rfl
      have hstep := (Strategy.playConsistent_iff _ _).1 hρ (n + (2 * i + 3)) hp_u
      rw [MemoryStrategy.toStrategy_choose] at hstep
      have he_u : ρ.edges (n + (2 * i + 3)) = .p1ChooseSpike i := by
        rw [hstep, memory_choose_eq' σ (by rw [Play.target_take, hv_u]) _ rfl hm_u]
        rfl
      have hv_s : ρ.vertex (n + (2 * i + 3) + 1) = .p1Spike i ⟨0, by omega⟩ := by
        rw [Play.vertex_succ, he_u]; rfl
      have htp_s : tpPrefix ρ.col (n + (2 * i + 3) + 1) = -((i + 1 : ℕ) : ℚ) + 1 := by
        rw [tpPrefix_succ, Play.col_apply, he_u, ← hu_idx, htp_u (2 * i + 2) le_rfl, htp_n1]
        rfl
      rcases bitIllus_p1Spike_walk ρ hv_s with ⟨_, hpeak, _, _⟩
      refine ⟨n + (2 * i + 3) + 1 + i, by omega, ?_⟩
      rw [hpeak, htp_s]; push_cast; ring
    | p2ChooseSpike i' =>
      have hi' : i' = i := by simpa [bitIllustrationArena, he] using hfv
      subst i'
      have hv_n1 : ρ.vertex (n + 1) = .p2Spike i ⟨0, by omega⟩ := by
        rw [Play.vertex_succ, he]; rfl
      have htp_n1 : tpPrefix ρ.col (n + 1) = -((i + 1 : ℕ) : ℚ) + 1 := by
        rw [tpPrefix_succ, Play.col_apply, he, htpi]; rfl
      rcases bitIllus_p2Spike_walk ρ hv_n1 with ⟨_, hpeak, _, _, _⟩
      refine ⟨n + 1 + i, by omega, ?_⟩
      rw [hpeak, htp_n1]; push_cast; ring
    | initEdge | p2ZeroStep _ _ | p2SpikeStep _ _ | p1ChooseZero _ | p1ChooseSpike _
    | p1ZeroStep _ _ | p1SpikeStep _ _ => simp [bitIllustrationArena, he] at hfv
  exact fun i => (hround i).2.2

/-- **Example `ex:bitIllustration` (part 1)** (`main.tex:532-536`): in `bitIllustrationArena`,
Player 1 has a winning 1-bit (`Bool`) finite-memory strategy for `TPsupge` from `.v0`. -/
theorem bitIllustration_oneBit_wins :
    ∃ σ : MemoryStrategy bitIllustrationArena Bool,
      (σ.toStrategy .v0).IsWinning objTPsupGe := by
  refine ⟨bitIllusOneBitStrat, (Strategy.isWinning_iff _ _).2 fun ρ hρ => ?_⟩
  have hstart_ge : ∀ i : ℕ, i ≤ bitIllusRoundStart i := by
    intro i
    induction i with
    | zero => decide
    | succ i ih => simp only [bitIllusRoundStart]; omega
  rw [mem_objTPsupGe_iff_open]
  intro m hm
  rw [mem_objTPsupGeOpen_iff]
  rcases bitIllusOneBit_round_zero ρ hρ m with ⟨j, hj, htp0⟩
  refine ⟨j, le_trans (hstart_ge m) hj, ?_⟩
  rw [htp0, neg_div]
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  exact neg_nonpos.2 (div_nonneg zero_le_one (le_of_lt hm_pos))

private theorem bitIllus_memoryless_bad_play (τ : MemorylessStrategy bitIllustrationArena) :
    ∃ (ρ : Play bitIllustrationArena .v0) (N : ℕ), 1 ≤ N ∧
      (τ.toStrategy .v0).PlayConsistent ρ ∧
      ∀ j ≥ N, tpPrefix ρ.col j ≤ -1 := by
  have hτ_u : ∀ i : ℕ, τ.choose (.u i) rfl = .p1ChooseZero i ∨
      τ.choose (.u i) rfl = .p1ChooseSpike i := by
    intro i
    have hv := τ.choose_valid (.u i) rfl
    cases he : τ.choose (.u i) rfl with
    | p1ChooseZero j =>
      have hj : j = i := by simpa [bitIllustrationArena, he] using hv
      subst hj; exact Or.inl rfl
    | p1ChooseSpike j =>
      have hj : j = i := by simpa [bitIllustrationArena, he] using hv
      subst hj; exact Or.inr rfl
    | initEdge | p2ChooseZero _ | p2ChooseSpike _ | p2ZeroStep _ _ | p2SpikeStep _ _
    | p1ZeroStep _ _ | p1SpikeStep _ _ => simp [bitIllustrationArena, he] at hv
  let stepEdge : Bool → BitIllusV → BitIllusE := fun p2SpikeMode w =>
    match w with
    | .v0 => .initEdge
    | .v i => if p2SpikeMode then .p2ChooseSpike i else .p2ChooseZero i
    | .p2Zero i s => .p2ZeroStep i s
    | .p2Spike i s => .p2SpikeStep i s
    | .u i => τ.choose (.u i) rfl
    | .p1Zero i s => .p1ZeroStep i s
    | .p1Spike i s => .p1SpikeStep i s
  have hfv_step : ∀ b w, bitIllustrationArena.fromVertex (stepEdge b w) = w := by
    intro b w
    cases w with
    | v0 => rfl
    | v i => dsimp only [stepEdge]; split_ifs <;> rfl
    | p2Zero i s => rfl
    | p2Spike i s => rfl
    | u i => exact τ.choose_valid (.u i) rfl
    | p1Zero i s => rfl
    | p1Spike i s => rfl
  let vertSeq : Bool → ℕ → BitIllusV := fun b =>
    Nat.rec .v0 (fun _ w => bitIllustrationArena.toVertex (stepEdge b w))
  let buildPlay : Bool → Play bitIllustrationArena .v0 := fun b =>
    { edges := ωSequence.mk (fun n => stepEdge b (vertSeq b n))
      valid_zero := hfv_step b .v0
      valid_step := fun n => hfv_step b (vertSeq b (n + 1)) }
  have hbuild_vert : ∀ b n, (buildPlay b).vertex n = vertSeq b n := by
    intro b n
    induction n with
    | zero => rw [Play.vertex_zero]; rfl
    | succ n _ => rw [Play.vertex_succ]; rfl
  have hbuild_edge : ∀ b n, (buildPlay b).edges n = stepEdge b ((buildPlay b).vertex n) := by
    intro b n
    rw [hbuild_vert b n]
    rfl
  have hbuild_cons : ∀ b : Bool, (τ.toStrategy .v0).PlayConsistent (buildPlay b) := by
    intro b
    rw [Strategy.playConsistent_iff]
    intro n hp
    rw [MemorylessStrategy.toStrategy_choose]
    have hτ_eq : ∀ {w₁ w₂ : BitIllusV} (hw : w₁ = w₂) (hp₁ hp₂),
        τ.choose w₁ hp₁ = τ.choose w₂ hp₂ := by rintro w₁ w₂ rfl _ _; rfl
    rw [hτ_eq (Play.target_take (buildPlay b) n) _ hp, hbuild_edge b n]
    generalize hw : (buildPlay b).vertex n = w at hp ⊢
    cases w with
    | v0 | v _ | p2Zero _ _ | p2Spike _ _ => cases hp
    | u i => rfl
    | p1Zero i s =>
      have hv := τ.choose_valid (.p1Zero i s) hp
      change BitIllusE.p1ZeroStep i s = τ.choose (.p1Zero i s) hp
      cases he : τ.choose (.p1Zero i s) hp with
      | p1ZeroStep j t =>
        rw [he] at hv; simp only [bitIllustrationArena, BitIllusV.p1Zero.injEq] at hv
        rcases hv with ⟨rfl, hst⟩
        cases eq_of_heq hst; rfl
      | initEdge | p2ChooseZero _ | p2ChooseSpike _ | p2ZeroStep _ _ | p2SpikeStep _ _
      | p1ChooseZero _ | p1ChooseSpike _ | p1SpikeStep _ _ => simp [bitIllustrationArena, he] at hv
    | p1Spike i s =>
      have hv := τ.choose_valid (.p1Spike i s) hp
      change BitIllusE.p1SpikeStep i s = τ.choose (.p1Spike i s) hp
      cases he : τ.choose (.p1Spike i s) hp with
      | p1SpikeStep j t =>
        rw [he] at hv; simp only [bitIllustrationArena, BitIllusV.p1Spike.injEq] at hv
        rcases hv with ⟨rfl, hst⟩
        cases eq_of_heq hst; rfl
      | initEdge | p2ChooseZero _ | p2ChooseSpike _ | p2ZeroStep _ _ | p2SpikeStep _ _
      | p1ChooseZero _ | p1ChooseSpike _ | p1ZeroStep _ _ => simp [bitIllustrationArena, he] at hv
  by_cases hall : ∀ i : ℕ, τ.choose (.u i) rfl = .p1ChooseZero i
  · let ρ := buildPlay false
    have hno_spike : ∀ n : ℕ, 1 ≤ n → bitIllustrationArena.col (ρ.edges n) = 0 := by
      have hvert : ∀ n : ℕ,
          1 ≤ n → ρ.vertex n ≠ .v0 ∧ (∀ i s, ρ.vertex n ≠ .p2Spike i s) ∧
            (∀ i s, ρ.vertex n ≠ .p1Spike i s) := by
        intro n hn
        induction n with
        | zero => omega
        | succ n ih =>
          cases n with
          | zero =>
            have hv1 : ρ.vertex 1 = .v 0 := by
              rw [Play.vertex_succ, hbuild_edge, Play.vertex_zero]; rfl
            rw [hv1]
            exact ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
          | succ n =>
            rcases ih (Nat.succ_pos n) with ⟨h0, h2s, h1s⟩
            rw [Play.vertex_succ, hbuild_edge]
            cases hv : ρ.vertex (n + 1) with
            | v0 => exact (h0 hv).elim
            | p2Spike i s => exact (h2s i s hv).elim
            | p1Spike i s => exact (h1s i s hv).elim
            | v i =>
              exact ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            | p2Zero i s =>
              dsimp only [stepEdge, bitIllustrationArena]
              split_ifs
              · exact ⟨(fun h => by cases h), (fun _ _ h => by cases h),
                  (fun _ _ h => by cases h)⟩
              · exact ⟨(fun h => by cases h), (fun _ _ h => by cases h),
                  (fun _ _ h => by cases h)⟩
            | u i =>
              have hstep : stepEdge false (.u i) = .p1ChooseZero i := hall i
              rw [hstep]
              exact ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            | p1Zero i s =>
              dsimp only [stepEdge, bitIllustrationArena]
              split_ifs
              · exact ⟨(fun h => by cases h), (fun _ _ h => by cases h),
                  (fun _ _ h => by cases h)⟩
              · exact ⟨(fun h => by cases h), (fun _ _ h => by cases h),
                  (fun _ _ h => by cases h)⟩
      intro n hn
      rcases hvert n hn with ⟨h0, h2s, h1s⟩
      rw [hbuild_edge]
      cases hv : ρ.vertex n with
      | v0 => exact (h0 hv).elim
      | p2Spike i s => exact (h2s i s hv).elim
      | p1Spike i s => exact (h1s i s hv).elim
      | v i => rfl
      | p2Zero i s => rfl
      | u i => change bitIllustrationArena.col (τ.choose (.u i) rfl) = 0; rw [hall i]; rfl
      | p1Zero i s => rfl
    have htp_neg1 : ∀ j ≥ 1, tpPrefix ρ.col j = -1 := by
      intro j hj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      induction d with
      | zero =>
        rw [Nat.add_zero, tpPrefix_succ, tpPrefix_zero, Play.col_apply]
        change 0 + (-1 : ℚ) = -1
        ring
      | succ d ih =>
        rw [← Nat.add_assoc, tpPrefix_succ, Play.col_apply, hno_spike (1 + d) (by omega),
          ih (by omega)]
        ring
    exact ⟨ρ, 1, le_rfl, hbuild_cons false, fun j hj => le_of_eq (htp_neg1 j hj)⟩
  · push Not at hall
    rcases hall with ⟨i₀, hi₀⟩
    have hi₀_sp : τ.choose (.u i₀) rfl = .p1ChooseSpike i₀ :=
      (hτ_u i₀).resolve_left hi₀
    let ρ := buildPlay true
    have hedge_at_v : ∀ n i, ρ.vertex n = .v i → ρ.edges n = .p2ChooseSpike i := by
      intro n i hvn
      rw [hbuild_edge, hvn]; rfl
    have hedge_at_u : ∀ n i, ρ.vertex n = .u i → ρ.edges n = τ.choose (.u i) rfl := by
      intro n i hvn
      rw [hbuild_edge, hvn]
    have hround_bdd : ∀ i : ℕ,
        ρ.vertex (bitIllusRoundStart i) = .v i ∧
        tpPrefix ρ.col (bitIllusRoundStart i) ≤
          -((i + 1 : ℕ) : ℚ) - (if i₀ < i then 1 else 0) := by
      intro i
      induction i with
      | zero =>
        have hv1 : ρ.vertex 1 = .v 0 := by rw [Play.vertex_succ]; rfl
        have htp1 : tpPrefix ρ.col 1 = -1 := by
          rw [tpPrefix_succ, tpPrefix_zero, Play.col_apply]
          change 0 + (-1 : ℚ) = -1; ring
        have hnot : ¬ i₀ < 0 := Nat.not_lt_zero i₀
        refine ⟨hv1, ?_⟩
        simp only [bitIllusRoundStart, hnot, ↓reduceIte, htp1]; norm_num
      | succ i ih =>
        rcases ih with ⟨hvi, htpi⟩
        set n := bitIllusRoundStart i
        have he_v : ρ.edges n = .p2ChooseSpike i := hedge_at_v n i hvi
        have hv_n1 : ρ.vertex (n + 1) = .p2Spike i ⟨0, by omega⟩ := by
          rw [Play.vertex_succ, he_v]; rfl
        have htp_n1 : tpPrefix ρ.col (n + 1) = tpPrefix ρ.col n + 1 := by
          rw [tpPrefix_succ, Play.col_apply, he_v]; rfl
        rcases bitIllus_p2Spike_walk ρ hv_n1 with ⟨hv_u, _, htp_u, _, _⟩
        have hu_idx : n + 1 + (2 * i + 2) = n + (2 * i + 3) := by omega
        rw [hu_idx] at hv_u htp_u
        have htp_u' : tpPrefix ρ.col (n + (2 * i + 3)) = tpPrefix ρ.col n - 1 := by
          rw [htp_u, htp_n1]; ring
        have he_u : ρ.edges (n + (2 * i + 3)) = τ.choose (.u i) rfl :=
          hedge_at_u (n + (2 * i + 3)) i hv_u
        have hidx : n + (2 * i + 3) + 1 + (2 * i + 2) = bitIllusRoundStart (i + 1) := by
          simp only [bitIllusRoundStart, n]; omega
        rcases hτ_u i with hz | hsp
        · have hne_i0 : i ≠ i₀ := by intro h; subst h; rw [hz] at hi₀_sp; cases hi₀_sp
          rw [hz] at he_u
          have hv_z : ρ.vertex (n + (2 * i + 3) + 1) = .p1Zero i ⟨0, by omega⟩ := by
            rw [Play.vertex_succ, he_u]; rfl
          have htp_z : tpPrefix ρ.col (n + (2 * i + 3) + 1) = tpPrefix ρ.col n - 1 := by
            rw [tpPrefix_succ, Play.col_apply, he_u, htp_u']
            change tpPrefix ρ.col n - 1 + 0 = tpPrefix ρ.col n - 1; ring
          rcases bitIllus_p1Zero_walk ρ hv_z with ⟨hv_next, htp_next⟩
          have htp_end := htp_next (2 * i + 2) le_rfl
          rw [hidx] at hv_next htp_end
          refine ⟨hv_next, ?_⟩
          rw [htp_end, htp_z]
          by_cases hlt : i₀ < i
          · have hlt' : i₀ < i + 1 := by omega
            simp only [hlt, hlt', ↓reduceIte] at htpi ⊢; push_cast at htpi ⊢; linarith
          · have hlt' : ¬ i₀ < i + 1 := by omega
            simp only [hlt, hlt', ↓reduceIte] at htpi ⊢; push_cast at htpi ⊢; linarith
        · rw [hsp] at he_u
          have hv_s : ρ.vertex (n + (2 * i + 3) + 1) = .p1Spike i ⟨0, by omega⟩ := by
            rw [Play.vertex_succ, he_u]; rfl
          have htp_s : tpPrefix ρ.col (n + (2 * i + 3) + 1) = tpPrefix ρ.col n := by
            rw [tpPrefix_succ, Play.col_apply, he_u, htp_u']
            change tpPrefix ρ.col n - 1 + 1 = tpPrefix ρ.col n; ring
          rcases bitIllus_p1Spike_walk ρ hv_s with ⟨hv_next, _, htp_next, _⟩
          rw [hidx] at hv_next htp_next
          refine ⟨hv_next, ?_⟩
          rw [htp_next, htp_s]
          by_cases hlt : i₀ < i
          · have hlt' : i₀ < i + 1 := by omega
            simp only [hlt, hlt', ↓reduceIte] at htpi ⊢; push_cast at htpi ⊢; linarith
          · by_cases hlt' : i₀ < i + 1
            · simp only [hlt, hlt', ↓reduceIte] at htpi ⊢; push_cast at htpi ⊢; linarith
            · simp only [hlt, hlt', ↓reduceIte] at htpi ⊢; push_cast at htpi ⊢; linarith
    have hround_max : ∀ i : ℕ, i₀ < i →
        ∀ j, bitIllusRoundStart i ≤ j → j ≤ bitIllusRoundStart (i + 1) →
          tpPrefix ρ.col j ≤ -1 := by
      intro i hi j hlo hhi
      rcases hround_bdd i with ⟨hvi, htpi⟩
      simp only [hi, ↓reduceIte] at htpi
      set n := bitIllusRoundStart i
      have he_v : ρ.edges n = .p2ChooseSpike i := hedge_at_v n i hvi
      have hv_n1 : ρ.vertex (n + 1) = .p2Spike i ⟨0, by omega⟩ := by
        rw [Play.vertex_succ, he_v]; rfl
      have htp_n1 : tpPrefix ρ.col (n + 1) = tpPrefix ρ.col n + 1 := by
        rw [tpPrefix_succ, Play.col_apply, he_v]; rfl
      rcases bitIllus_p2Spike_walk ρ hv_n1 with ⟨hv_u, _, htp_u, hmax_p2, _⟩
      have hu_idx : n + 1 + (2 * i + 2) = n + (2 * i + 3) := by omega
      rw [hu_idx] at hv_u htp_u
      have htp_u' : tpPrefix ρ.col (n + (2 * i + 3)) = tpPrefix ρ.col n - 1 := by
        rw [htp_u, htp_n1]; ring
      by_cases hj0 : j = n
      · rw [hj0]; push_cast at htpi; linarith
      · by_cases hj1 : j ≤ n + (2 * i + 3)
        · let k := j - (n + 1)
          have hk_le : k ≤ 2 * i + 2 := by omega
          have hj_eq : j = n + 1 + k := by omega
          rw [hj_eq]
          have hm := hmax_p2 k hk_le
          rw [htp_n1] at hm
          push_cast at htpi; linarith
        · have he_u : ρ.edges (n + (2 * i + 3)) = τ.choose (.u i) rfl :=
            hedge_at_u (n + (2 * i + 3)) i hv_u
          let k := j - (n + (2 * i + 3) + 1)
          have hk_le : k ≤ 2 * i + 2 := by
            simp only [bitIllusRoundStart] at hhi; omega
          have hj_eq : j = n + (2 * i + 3) + 1 + k := by omega
          rw [hj_eq]
          rcases hτ_u i with hz | hsp
          · rw [hz] at he_u
            have hv_z : ρ.vertex (n + (2 * i + 3) + 1) = .p1Zero i ⟨0, by omega⟩ := by
              rw [Play.vertex_succ, he_u]; rfl
            have htp_z : tpPrefix ρ.col (n + (2 * i + 3) + 1) = tpPrefix ρ.col n - 1 := by
              rw [tpPrefix_succ, Play.col_apply, he_u, htp_u']
              change tpPrefix ρ.col n - 1 + 0 = tpPrefix ρ.col n - 1; ring
            rw [(bitIllus_p1Zero_walk ρ hv_z).2 k hk_le, htp_z]
            push_cast at htpi; linarith
          · rw [hsp] at he_u
            have hv_s : ρ.vertex (n + (2 * i + 3) + 1) = .p1Spike i ⟨0, by omega⟩ := by
              rw [Play.vertex_succ, he_u]; rfl
            have htp_s : tpPrefix ρ.col (n + (2 * i + 3) + 1) = tpPrefix ρ.col n := by
              rw [tpPrefix_succ, Play.col_apply, he_u, htp_u']
              change tpPrefix ρ.col n - 1 + 1 = tpPrefix ρ.col n; ring
            have hm := (bitIllus_p1Spike_walk ρ hv_s).2.2.2 k hk_le
            rw [htp_s] at hm
            push_cast at htpi; linarith
    have hcover : ∀ j ≥ bitIllusRoundStart (i₀ + 1),
        ∃ i, i₀ < i ∧ bitIllusRoundStart i ≤ j ∧ j ≤ bitIllusRoundStart (i + 1) := by
      intro j hj
      have hgrow : ∀ k : ℕ, k ≤ bitIllusRoundStart k := by
        intro k; induction k with
        | zero => decide
        | succ k ih => simp only [bitIllusRoundStart]; omega
      have hex : ∃ i, j < bitIllusRoundStart (i + 1) := ⟨j, by have := hgrow (j + 1); omega⟩
      let i := Nat.find hex
      have hi_lt : j < bitIllusRoundStart (i + 1) := Nat.find_spec hex
      have hi_ge : bitIllusRoundStart i ≤ j := by
        cases hi : i with
        | zero =>
          have h01 : bitIllusRoundStart 0 ≤ bitIllusRoundStart (i₀ + 1) := by
            have hmono : ∀ a b, a ≤ b → bitIllusRoundStart a ≤ bitIllusRoundStart b := by
              intro a b hab; induction hab with
              | refl => exact le_rfl
              | @step b _ ih => simp only [bitIllusRoundStart]; omega
            exact hmono 0 (i₀ + 1) (Nat.zero_le _)
          omega
        | succ i' =>
          have hmin := Nat.find_min hex (show i' < Nat.find hex by omega)
          omega
      have hi_gt : i₀ < i := by
        by_contra hle
        have hle' : i + 1 ≤ i₀ + 1 := by omega
        have hmono : ∀ a b, a ≤ b → bitIllusRoundStart a ≤ bitIllusRoundStart b := by
          intro a b hab; induction hab with
          | refl => exact le_rfl
          | @step b _ ih => simp only [bitIllusRoundStart]; omega
        have := hmono (i + 1) (i₀ + 1) hle'
        omega
      exact ⟨i, hi_gt, hi_ge, le_of_lt hi_lt⟩
    have h1_le : 1 ≤ bitIllusRoundStart (i₀ + 1) := by
      have hmono : ∀ a b, a ≤ b → bitIllusRoundStart a ≤ bitIllusRoundStart b := by
        intro a b hab; induction hab with
        | refl => exact le_rfl
        | @step b _ ih => simp only [bitIllusRoundStart]; omega
      exact hmono 0 (i₀ + 1) (Nat.zero_le _)
    refine ⟨ρ, bitIllusRoundStart (i₀ + 1), h1_le, hbuild_cons true, fun j hj => ?_⟩
    rcases hcover j hj with ⟨i, hi, hlo, hhi⟩
    exact hround_max i hi j hlo hhi

/-- **Example `ex:bitIllustration` (part 2)** (`main.tex:537-547`): in `bitIllustrationArena`,
no step-counter strategy wins `TPsupge` from `.v0`. -/
theorem bitIllustration_no_stepCounter_wins (σ : StepCounterStrategy bitIllustrationArena) :
    ¬ (σ.toStrategy .v0).IsWinning objTPsupGe := by
  intro hwin
  obtain ⟨τ, hτ_win⟩ := encoding_the_step_memoryless bitIllusDist bitIllustration_sameLength hwin
  rcases bitIllus_memoryless_bad_play τ with ⟨ρ, N, _, hcons, hbdd⟩
  exact not_mem_objTPsupGe_of_eventually_le (N := N) (c := -1) (by norm_num) hbdd
    ((Strategy.isWinning_iff _ _).1 hτ_win ρ hcons)

/-- **Lemma `lem:noSCforTP`** (`main.tex:342, 378, 482, 525-548`): step-counter strategies do not
suffice for `TPsupge`, even over acyclic finitely branching arenas with weights in `{-1, 0, 1}`. -/
theorem stepCounter_insufficient_tpSupGe_acyclic :
    bitIllustrationArena.IsFinitelyBranching ∧
    bitIllustrationArena.IsAcyclic ∧
    (∀ e, bitIllustrationArena.col e = -1 ∨ bitIllustrationArena.col e = 0 ∨
      bitIllustrationArena.col e = 1) ∧
    BitIllusV.v0 ∈ bitIllustrationArena.WinningRegion objTPsupGe ∧
    ∀ σ : StepCounterStrategy bitIllustrationArena, ¬ (σ.toStrategy .v0).IsWinning objTPsupGe := by
  refine ⟨bitIllustration_isFinitelyBranching, bitIllustration_isAcyclic,
    bitIllustration_weights_small, ?_, bitIllustration_no_stepCounter_wins⟩
  rcases bitIllustration_oneBit_wins with ⟨σ, hwin⟩
  exact (Arena.mem_winningRegion_iff _ _ _).2 ⟨σ.toStrategy .v0, hwin⟩

/-! ### Shifted Variant `bitIllustrationGtArena` for `TPsupg` (`lem:noSCforTP`) -/

/-- Variant of `bitIllustrationArena` with `initEdge` weight `0` (shifted by `+1` from
`bitIllustrationArena`), witnessing step-counter insufficiency for `TPsupg` (`lem:noSCforTP`). -/
def bitIllustrationGtArena : Arena BitIllusV BitIllusE ℚ where
  owner := bitIllustrationArena.owner
  fromVertex := bitIllustrationArena.fromVertex
  toVertex := bitIllustrationArena.toVertex
  col
    | .initEdge => 0
    | e => bitIllustrationArena.col e
  nonblocking := bitIllustrationArena.nonblocking

private theorem bitIllusGt_isValidHistory_iff (v : BitIllusV) (es : List BitIllusE) :
    bitIllustrationGtArena.IsValidHistory v es ↔ bitIllustrationArena.IsValidHistory v es := by
  induction es generalizing v with
  | nil => simp [Arena.isValidHistory_nil]
  | cons e es ih =>
    rw [Arena.isValidHistory_cons_iff, Arena.isValidHistory_cons_iff]
    exact and_congr Iff.rfl (ih _)

private theorem bitIllusGt_lastVertex (v : BitIllusV) (es : List BitIllusE) :
    bitIllustrationGtArena.lastVertex v es = bitIllustrationArena.lastVertex v es := by
  induction es generalizing v with
  | nil => simp [Arena.lastVertex_nil]
  | cons e es ih =>
    rw [Arena.lastVertex_cons, Arena.lastVertex_cons]
    exact ih _

/-- `bitIllustrationGtArena` is finitely branching (out-degree at most 2). -/
theorem bitIllustrationGt_isFinitelyBranching : bitIllustrationGtArena.IsFinitelyBranching := by
  rw [Arena.isFinitelyBranching_iff]
  intro v
  have h := (Arena.isFinitelyBranching_iff _).1 bitIllustration_isFinitelyBranching v
  have heq : bitIllustrationGtArena.outEdges v = bitIllustrationArena.outEdges v := by
    ext e; simp [Arena.mem_outEdges, bitIllustrationGtArena]
  rwa [heq]

/-- `bitIllustrationGtArena` is acyclic. -/
theorem bitIllustrationGt_isAcyclic : bitIllustrationGtArena.IsAcyclic := by
  rw [Arena.isAcyclic_iff]
  intro v es hval hne
  rw [bitIllusGt_lastVertex]
  exact (Arena.isAcyclic_iff _).1 bitIllustration_isAcyclic v es
    ((bitIllusGt_isValidHistory_iff v es).1 hval) hne

/-- Every edge of `bitIllustrationGtArena` has weight in `{-1, 0, 1}`. -/
theorem bitIllustrationGt_weights_small (e : BitIllusE) :
    bitIllustrationGtArena.col e = -1 ∨ bitIllustrationGtArena.col e = 0 ∨
      bitIllustrationGtArena.col e = 1 := by
  cases e with
  | initEdge => exact Or.inr (Or.inl rfl)
  | p2ChooseZero _ | p2ChooseSpike _ | p2ZeroStep _ _ | p2SpikeStep _ _
  | p1ChooseZero _ | p1ChooseSpike _ | p1ZeroStep _ _ | p1SpikeStep _ _ =>
    simpa [bitIllustrationGtArena] using bitIllustration_weights_small _

/-- Every history from `.v0` in `bitIllustrationGtArena` reaching vertex `w` has length
`bitIllusDist w`. -/
theorem bitIllustrationGt_sameLength (h : History bitIllustrationGtArena .v0) :
    h.length = bitIllusDist h.target :=
  sameLength_of_strict_dist bitIllusDist rfl
    (fun e => by simpa [bitIllustrationGtArena] using bitIllusDist_step e) h

private theorem bitIllusGt_play_vertex (ρ : Play bitIllustrationGtArena .v0) (n : ℕ) :
    (⟨ρ.edges, ρ.valid_zero, ρ.valid_step⟩ : Play bitIllustrationArena .v0).vertex n =
      ρ.vertex n := by
  induction n with
  | zero => rw [Play.vertex_zero, Play.vertex_zero]
  | succ n _ => rw [Play.vertex_succ, Play.vertex_succ]; rfl

private theorem bitIllusGt_tpPrefix_eq (ρ : Play bitIllustrationGtArena .v0) {n : ℕ} (hn : 1 ≤ n) :
    tpPrefix ρ.col n =
      tpPrefix (Play.col (A := bitIllustrationArena)
        ⟨ρ.edges, ρ.valid_zero, ρ.valid_step⟩) n + 1 := by
  let ρ₀ : Play bitIllustrationArena .v0 := ⟨ρ.edges, ρ.valid_zero, ρ.valid_step⟩
  have he0 : ρ.edges 0 = .initEdge := by
    have hv := ρ.valid_zero
    cases he : ρ.edges 0 with
    | initEdge => rfl
    | p2ChooseZero _ | p2ChooseSpike _ | p2ZeroStep _ _ | p2SpikeStep _ _
    | p1ChooseZero _ | p1ChooseSpike _ | p1ZeroStep _ _ | p1SpikeStep _ _ =>
      simp [bitIllustrationGtArena, bitIllustrationArena, he] at hv
  have hne0 : ∀ k : ℕ, 1 ≤ k → ρ.edges k ≠ .initEdge := by
    intro k hk hek
    have hfv := ρ₀.fromVertex_edges k
    have hek' : ρ₀.edges k = .initEdge := hek
    rw [hek'] at hfv
    have hv0 : ρ₀.vertex k = .v0 := hfv.symm
    have hlen : (ρ₀.take k).length = bitIllusDist (ρ₀.vertex k) := by
      simpa [Play.target_take] using bitIllustration_sameLength (ρ₀.take k)
    rw [Play.length_take, hv0] at hlen
    change k = 0 at hlen
    omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero =>
    rw [Nat.add_zero, tpPrefix_succ, tpPrefix_succ, tpPrefix_zero, tpPrefix_zero,
      Play.col_apply, Play.col_apply, he0]
    change 0 + (0 : ℚ) = 0 + (-1 : ℚ) + 1
    ring
  | succ d ih =>
    have hcol : bitIllustrationGtArena.col (ρ.edges (1 + d)) =
        bitIllustrationArena.col (ρ₀.edges (1 + d)) := by
      have hne := hne0 (1 + d) (by omega)
      cases he : ρ.edges (1 + d) with
      | initEdge => exact (hne he).elim
      | p2ChooseZero _ | p2ChooseSpike _ | p2ZeroStep _ _ | p2SpikeStep _ _
      | p1ChooseZero _ | p1ChooseSpike _ | p1ZeroStep _ _ | p1SpikeStep _ _ => rfl
    rw [← Nat.add_assoc, tpPrefix_succ, tpPrefix_succ, Play.col_apply, Play.col_apply, hcol,
      ih (by omega)]
    ring

/-- In `bitIllustrationGtArena`, Player 1 has a winning 1-bit (`Bool`) finite-memory strategy for
`TPsupg` from `.v0`. -/
theorem bitIllustrationGt_oneBit_wins :
    ∃ σ : MemoryStrategy bitIllustrationGtArena Bool,
      (σ.toStrategy .v0).IsWinning objTPsupGt := by
  let σ : MemoryStrategy bitIllustrationGtArena Bool :=
    { mem := ⟨bitIllusOneBitStrat.mem.init, bitIllusOneBitStrat.mem.update⟩
      choose := bitIllusOneBitStrat.choose
      choose_valid := bitIllusOneBitStrat.choose_valid }
  refine ⟨σ, (Strategy.isWinning_iff _ _).2 fun ρ hρ => ?_⟩
  let ρ₀ : Play bitIllustrationArena .v0 := ⟨ρ.edges, ρ.valid_zero, ρ.valid_step⟩
  have hev : ∀ n : ℕ, bitIllusOneBitStrat.mem.eval (ρ₀.take n) = σ.mem.eval (ρ.take n) := by
    intro n
    induction n with
    | zero =>
      have hz₀ : ρ₀.take 0 = History.nil bitIllustrationArena .v0 :=
        History.ext (by rw [Play.edges_take, History.edges_nil, ωSequence.take_zero])
      have hz : ρ.take 0 = History.nil bitIllustrationGtArena .v0 :=
        History.ext (by rw [Play.edges_take, History.edges_nil, ωSequence.take_zero])
      rw [hz₀, hz, MemoryStructure.eval_nil, MemoryStructure.eval_nil]
    | succ n ih =>
      rw [Play.take_succ, Play.take_succ, MemoryStructure.eval_snoc, MemoryStructure.eval_snoc, ih]
  have hρ₀ : (bitIllusOneBitStrat.toStrategy .v0).PlayConsistent ρ₀ := by
    rw [Strategy.playConsistent_iff]
    intro n hp
    have hp' : bitIllustrationGtArena.owner (ρ.vertex n) = .p1 := by
      rw [← bitIllusGt_play_vertex ρ n]; exact hp
    have h1 := (Strategy.playConsistent_iff _ _).1 hρ n hp'
    rw [MemoryStrategy.toStrategy_choose] at h1 ⊢
    have htgt : (ρ₀.take n).target = (ρ.take n).target := by
      rw [Play.target_take, Play.target_take, bitIllusGt_play_vertex]
    have hp₁ : bitIllustrationArena.owner (ρ₀.take n).target = .p1 := by
      rw [Play.target_take]; exact hp
    have hp₂ : bitIllustrationGtArena.owner (ρ.take n).target = .p1 := by
      rw [Play.target_take]; exact hp'
    have hch : ∀ {v₁ v₂ : BitIllusV} (hv : v₁ = v₂) hp₁ hp₂ {b₁ b₂ : Bool} (hb : b₁ = b₂),
        bitIllusOneBitStrat.choose v₁ hp₁ b₁ = σ.choose v₂ hp₂ b₂ := by
      rintro v₁ v₂ rfl _ _ b₁ b₂ rfl; rfl
    rw [hch htgt hp₁ hp₂ (hev n)]
    exact h1
  have hstart_ge : ∀ i : ℕ, i ≤ bitIllusRoundStart i := by
    intro i
    induction i with
    | zero => decide
    | succ i ih => simp only [bitIllusRoundStart]; omega
  have h1_le : ∀ i : ℕ, 1 ≤ bitIllusRoundStart i := by
    intro i
    have h0 : bitIllusRoundStart 0 ≤ bitIllusRoundStart i := by
      induction i with
      | zero => exact le_rfl
      | succ i ih => simp only [bitIllusRoundStart]; omega
    exact le_trans (by decide) h0
  rw [mem_objTPsupGt_iff]
  refine ⟨1, le_rfl, fun i _ => ?_⟩
  rcases bitIllusOneBit_round_zero ρ₀ hρ₀ i with ⟨j, hj, htp0⟩
  have hj1 : 1 ≤ j := le_trans (h1_le i) hj
  refine ⟨j, le_trans (hstart_ge i) hj, ?_⟩
  rw [bitIllusGt_tpPrefix_eq ρ hj1, htp0]
  norm_num

/-- In `bitIllustrationGtArena`, no step-counter strategy wins `TPsupg` from `.v0`. -/
theorem bitIllustrationGt_no_stepCounter_wins (σ : StepCounterStrategy bitIllustrationGtArena) :
    ¬ (σ.toStrategy .v0).IsWinning objTPsupGt := by
  intro hwin
  obtain ⟨τGt, hτ_win⟩ :=
    encoding_the_step_memoryless bitIllusDist bitIllustrationGt_sameLength hwin
  let τ : MemorylessStrategy bitIllustrationArena := ⟨τGt.choose, τGt.choose_valid⟩
  rcases bitIllus_memoryless_bad_play τ with ⟨ρ₀, N, hN1, hcons, hbdd⟩
  let ρ : Play bitIllustrationGtArena .v0 := ⟨ρ₀.edges, ρ₀.valid_zero, ρ₀.valid_step⟩
  have hconsGt : (τGt.toStrategy .v0).PlayConsistent ρ := by
    rw [Strategy.playConsistent_iff]
    intro n hp
    have hp₀ : bitIllustrationArena.owner (ρ₀.vertex n) = .p1 := by
      rw [bitIllusGt_play_vertex ρ n]; exact hp
    have h1 := (Strategy.playConsistent_iff _ _).1 hcons n hp₀
    rw [MemorylessStrategy.toStrategy_choose] at h1 ⊢
    have htgt : (ρ.take n).target = (ρ₀.take n).target := by
      rw [Play.target_take, Play.target_take, ← bitIllusGt_play_vertex ρ n]
    have hp₁ : bitIllustrationGtArena.owner (ρ.take n).target = .p1 := by
      rw [Play.target_take]; exact hp
    have hp₂ : bitIllustrationArena.owner (ρ₀.take n).target = .p1 := by
      rw [Play.target_take]; exact hp₀
    have hch : ∀ {v₁ v₂ : BitIllusV} (hv : v₁ = v₂) hp₁ hp₂,
        τGt.choose v₁ hp₁ = τ.choose v₂ hp₂ := by
      rintro v₁ v₂ rfl _ _; rfl
    rw [hch htgt hp₁ hp₂]
    exact h1
  refine not_mem_objTPsupGt_of_eventually_le_zero (N := N) (fun j hj => ?_)
    ((Strategy.isWinning_iff _ _).1 hτ_win ρ hconsGt)
  have hj1 : 1 ≤ j := le_trans hN1 hj
  rw [bitIllusGt_tpPrefix_eq ρ hj1]
  have hle := hbdd j hj
  linarith

/-- **Lemma `lem:noSCforTP` (`TPsupg` clause)** (`main.tex:342, 378, 482, 525-548`): step-counter
strategies do not suffice for `TPsupg`, even over acyclic finitely branching arenas with weights
in `{-1, 0, 1}`. -/
theorem stepCounter_insufficient_tpSupGt_acyclic :
    bitIllustrationGtArena.IsFinitelyBranching ∧
    bitIllustrationGtArena.IsAcyclic ∧
    (∀ e, bitIllustrationGtArena.col e = -1 ∨ bitIllustrationGtArena.col e = 0 ∨
      bitIllustrationGtArena.col e = 1) ∧
    BitIllusV.v0 ∈ bitIllustrationGtArena.WinningRegion objTPsupGt ∧
    ∀ σ : StepCounterStrategy bitIllustrationGtArena,
      ¬ (σ.toStrategy .v0).IsWinning objTPsupGt := by
  refine ⟨bitIllustrationGt_isFinitelyBranching, bitIllustrationGt_isAcyclic,
    bitIllustrationGt_weights_small, ?_, bitIllustrationGt_no_stepCounter_wins⟩
  rcases bitIllustrationGt_oneBit_wins with ⟨σ, hwin⟩
  exact (Arena.mem_winningRegion_iff _ _ _).2 ⟨σ.toStrategy .v0, hwin⟩


end Papers.arxiv_2406_17482
