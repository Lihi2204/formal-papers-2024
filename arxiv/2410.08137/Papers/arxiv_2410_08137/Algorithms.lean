module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Finkelstein, "Generalized
   Fixed-Depth Prefix and Postfix Symbolic Regression Grammars", arXiv:2410.08137,
   https://arxiv.org/abs/2410.08137. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Symbolic Regression Scoring, MCTS, PSO, and Simulated Annealing Formulas

Formalization of the mathematical formulas and algorithmic invariants from Section 3
(`main.tex:349-532`) of Edward Finkelstein, *Generalized Fixed-Depth Prefix and Postfix Symbolic
Regression Grammars* (`arXiv:2410.08137`).

## Main definitions

- `Papers.arxiv_2410_08137.srScore`: normalized MSE score formula of Equation (1)
  (`main.tex:360`) on canonical `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2410_08137.uctValue`, `updateQ`, `foldUpdateQ`, `mctsNextC`, `mctsRunC`:
  MCTS Upper-Confidence Tree formula, max-score `Q`-update, and exploration-constant schedule
  from Equations (2)–(3) (`main.tex:494-505`).
- `Papers.arxiv_2410_08137.psoVelocityUpdate`, `psoSelectIndex`: PSO velocity update
  (Equation (4), `main.tex:512`) and modular legal-token index selection (`main.tex:510`).
- `Papers.arxiv_2410_08137.saAcceptProb`, `saClampedAcceptProb`, `saCoolRatio`, `saEscapeTemp`:
  Simulated Annealing acceptance probability (Equation (5) and footnote 5, `main.tex:527-531`)
  and cooling/escape temperature schedules.

## Main results

- `srScore_mem_Icc`, `srScore_eq_one_iff`, and `srScore_le_srScore_iff`: the score of
  Equation (1) lies in `(0, 1]`, equals `1` iff predictions match ground truth exactly, and is
  order-reversing in Euclidean error.
- `uctValue_ge_q`, `updateQ_mem_Icc`, `foldUpdateQ_mem_Icc_of_forall`, and
  `sqrt_two_le_mctsRunC`: MCTS UCT, `Q`-update, and exploration-parameter invariants.
- `psoSelectIndex_lt`: PSO modular rounding always selects a valid index into any nonempty legal
  token set produced by the fixed-depth grammars.
- `saAcceptProb_le_one_of_le`, `one_lt_saAcceptProb_of_gt`, `saClampedAcceptProb_mem_Ioc`,
  `saCoolRatio_mem_Ioo`, `saCoolRatio_strictMono`, and `saEscapeTemp_mem_Icc`: Simulated
  Annealing acceptance probability and cooling/escape schedule invariants.
-/

public section

namespace Papers.arxiv_2410_08137

/-! ### Section 3.1: Random Search Score Formula (Equation 1) -/

section RandomSearchScore

/-- Normalized mean-squared-error score from Equation (1) (`main.tex:360`):
`Score = 1 / (1 + (1 / N_dat) * ‖ŷ - y‖²)`. -/
noncomputable def srScore {n : ℕ} (yHat y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 / (1 + (1 / (n : ℝ)) * ‖yHat - y‖ ^ 2)

/-- The denominator of `srScore` is strictly positive whenever `n > 0`. -/
private theorem srScore_denom_pos {n : ℕ} (hn : 0 < n) (yHat y : EuclideanSpace ℝ (Fin n)) :
    0 < 1 + (1 / (n : ℝ)) * ‖yHat - y‖ ^ 2 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  positivity

/-- The score of Equation (1) is strictly positive whenever `N_dat > 0`. -/
theorem srScore_pos {n : ℕ} (hn : 0 < n) (yHat y : EuclideanSpace ℝ (Fin n)) :
    0 < srScore yHat y :=
  div_pos one_pos (srScore_denom_pos hn yHat y)

/-- The score of Equation (1) never exceeds `1` whenever `N_dat > 0`. -/
theorem srScore_le_one {n : ℕ} (hn : 0 < n) (yHat y : EuclideanSpace ℝ (Fin n)) :
    srScore yHat y ≤ 1 := by
  rw [srScore, div_le_one (srScore_denom_pos hn yHat y)]
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnn : 0 ≤ (1 / (n : ℝ)) * ‖yHat - y‖ ^ 2 := by positivity
  linarith

/-- Equation (1) range bound (`main.tex:360`): `0 ≤ Score ≤ 1` whenever `N_dat > 0`. -/
theorem srScore_mem_Icc {n : ℕ} (hn : 0 < n) (yHat y : EuclideanSpace ℝ (Fin n)) :
    srScore yHat y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_of_lt (srScore_pos hn yHat y), srScore_le_one hn yHat y⟩

/-- The score achieves its maximum `1` iff the predicted vector equals the target vector. -/
theorem srScore_eq_one_iff {n : ℕ} (hn : 0 < n) (yHat y : EuclideanSpace ℝ (Fin n)) :
    srScore yHat y = 1 ↔ yHat = y := by
  have hden := srScore_denom_pos hn yHat y
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [srScore, div_eq_one_iff_eq (ne_of_gt hden)]
  constructor
  · intro h
    have hmul : (1 / (n : ℝ)) * ‖yHat - y‖ ^ 2 = 0 := by linarith
    have hinv : (1 / (n : ℝ)) ≠ 0 := by positivity
    have hsq : ‖yHat - y‖ ^ 2 = 0 := (mul_eq_zero.mp hmul).resolve_left hinv
    have hnorm : ‖yHat - y‖ = 0 := sq_eq_zero_iff.mp hsq
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · intro h
    subst h
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero]

/-- `srScore` is order-reversing in the Euclidean residual norm `‖ŷ - y‖`. -/
theorem srScore_le_srScore_iff {n : ℕ} (hn : 0 < n)
    (yHat₁ yHat₂ y : EuclideanSpace ℝ (Fin n)) :
    srScore yHat₁ y ≤ srScore yHat₂ y ↔ ‖yHat₂ - y‖ ≤ ‖yHat₁ - y‖ := by
  have hd1 := srScore_denom_pos hn yHat₁ y
  have hd2 := srScore_denom_pos hn yHat₂ y
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hinv : 0 < (1 / (n : ℝ)) := by positivity
  rw [srScore, srScore, one_div_le_one_div hd1 hd2]
  constructor
  · intro h
    have hsq : ‖yHat₂ - y‖ ^ 2 ≤ ‖yHat₁ - y‖ ^ 2 := by
      have : (1 / (n : ℝ)) * ‖yHat₂ - y‖ ^ 2 ≤ (1 / (n : ℝ)) * ‖yHat₁ - y‖ ^ 2 := by linarith
      exact le_of_mul_le_mul_left this hinv
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  · intro h
    have hsq : ‖yHat₂ - y‖ ^ 2 ≤ ‖yHat₁ - y‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    have hmul : (1 / (n : ℝ)) * ‖yHat₂ - y‖ ^ 2 ≤ (1 / (n : ℝ)) * ‖yHat₁ - y‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (le_of_lt hinv)
    linarith

end RandomSearchScore

/-! ### Section 3.2: Monte Carlo Tree Search (Equations 2 and 3) -/

section MCTS

/-- Upper-Confidence Tree (UCT) action score from Equation (2) (`main.tex:495`):
`Q(s, a) + c * √(ln N(s) / N(s, a))`. -/
noncomputable def uctValue (q c : ℝ) (nState nAction : ℕ) : ℝ :=
  q + c * Real.sqrt (Real.log (nState : ℝ) / (nAction : ℝ))

/-- Whenever `c ≥ 0`, the UCT value is at least the exploitation estimate `Q(s, a)`. -/
theorem uctValue_ge_q {q c : ℝ} (hc : 0 ≤ c) (nState nAction : ℕ) :
    q ≤ uctValue q c nState nAction := by
  rw [uctValue]
  have hsqrt : 0 ≤ Real.sqrt (Real.log (nState : ℝ) / (nAction : ℝ)) := Real.sqrt_nonneg _
  have hmul : 0 ≤ c * Real.sqrt (Real.log (nState : ℝ) / (nAction : ℝ)) :=
    mul_nonneg hc hsqrt
  linarith

/-- `uctValue` is monotone in `q`. -/
@[gcongr]
theorem uctValue_mono_q {q₁ q₂ c : ℝ} (hq : q₁ ≤ q₂) (nState nAction : ℕ) :
    uctValue q₁ c nState nAction ≤ uctValue q₂ c nState nAction := by
  simp only [uctValue]
  linarith

/-- `uctValue` is monotone in the exploration parameter `c`. -/
@[gcongr]
theorem uctValue_mono_c {q c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (nState nAction : ℕ) :
    uctValue q c₁ nState nAction ≤ uctValue q c₂ nState nAction := by
  simp only [uctValue]
  have hsqrt : 0 ≤ Real.sqrt (Real.log (nState : ℝ) / (nAction : ℝ)) := Real.sqrt_nonneg _
  nlinarith

/-- MCTS `Q`-value update rule from Equation (3) (`main.tex:501`):
`Q(s, a) ← max(Q(s, a), score)`. -/
def updateQ (q score : ℝ) : ℝ :=
  max q score

theorem le_updateQ_left (q score : ℝ) : q ≤ updateQ q score :=
  le_max_left q score

theorem le_updateQ_right (q score : ℝ) : score ≤ updateQ q score :=
  le_max_right q score

/-- `updateQ` preserves the unit interval `[0, 1]`. -/
theorem updateQ_mem_Icc {q score : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hs : score ∈ Set.Icc (0 : ℝ) 1) : updateQ q score ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_trans hq.1 (le_max_left q score), max_le hq.2 hs.2⟩

/-- Running `Q`-value after a sequence of observed scores starting from `Q₀ = 0`
(Section 3.2, `main.tex:504`). -/
def foldUpdateQ (scores : List ℝ) : ℝ :=
  scores.foldl updateQ 0

/-- Helper: folding `updateQ` from any initial value `q₀` stays `≥ q₀` and `≥ s` for every
observed score `s`. -/
private theorem foldl_updateQ_spec (q₀ : ℝ) (scores : List ℝ) :
    q₀ ≤ scores.foldl updateQ q₀ ∧ ∀ s ∈ scores, s ≤ scores.foldl updateQ q₀ := by
  induction scores generalizing q₀ with
  | nil => exact ⟨le_refl q₀, fun _ h ↦ nomatch h⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨hge, hmem⟩ := ih (updateQ q₀ x)
    refine ⟨le_trans (le_updateQ_left q₀ x) hge, ?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hxs
    · exact le_trans (le_updateQ_right q₀ s) hge
    · exact hmem s hxs

/-- Helper: folding `updateQ` from `q₀ ≤ M` over scores all `≤ M` remains `≤ M`. -/
private theorem foldl_updateQ_le {M q₀ : ℝ} {scores : List ℝ} (hq : q₀ ≤ M)
    (hs : ∀ s ∈ scores, s ≤ M) : scores.foldl updateQ q₀ ≤ M := by
  induction scores generalizing q₀ with
  | nil => exact hq
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact max_le hq (hs x List.mem_cons_self)
    · intro s hmem
      exact hs s (List.mem_cons_of_mem x hmem)

/-- `foldUpdateQ` is always nonnegative and bounds every observed score from above. -/
theorem foldUpdateQ_ge (scores : List ℝ) :
    0 ≤ foldUpdateQ scores ∧ ∀ s ∈ scores, s ≤ foldUpdateQ scores :=
  foldl_updateQ_spec 0 scores

/-- If all observed scores lie in `[0, 1]`, then `foldUpdateQ scores ∈ [0, 1]`. -/
theorem foldUpdateQ_mem_Icc_of_forall {scores : List ℝ}
    (hs : ∀ s ∈ scores, s ∈ Set.Icc (0 : ℝ) 1) :
    foldUpdateQ scores ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(foldUpdateQ_ge scores).1,
    foldl_updateQ_le zero_le_one (fun s hmem ↦ (hs s hmem).2)⟩

/-- Initial MCTS exploration constant `c₀ = √2` (Section 3.2, `main.tex:498`). -/
noncomputable def mctsInitC : ℝ :=
  Real.sqrt 2

/-- Periodic exploration-constant update every `N_iter` iterations (Section 3.2, `main.tex:505`):
reset to `√2` if best score improved, else increment by `√2`. -/
noncomputable def mctsNextC (improved : Bool) (c : ℝ) : ℝ :=
  if improved then Real.sqrt 2 else c + Real.sqrt 2

/-- Exploration constant after a sequence of stagnation/improvement checks starting from `√2`. -/
noncomputable def mctsRunC (history : List Bool) : ℝ :=
  history.foldl (fun c imp ↦ mctsNextC imp c) mctsInitC

/-- After any improvement history, the MCTS exploration constant is a positive integer multiple of
`√2`. -/
theorem mctsRunC_eq_nat_mul_sqrt_two (history : List Bool) :
    ∃ k : ℕ, mctsRunC history = ((k : ℝ) + 1) * Real.sqrt 2 := by
  suffices aux : ∀ (k₀ : ℕ) (h : List Bool),
      ∃ k : ℕ, h.foldl (fun c imp ↦ mctsNextC imp c) (((k₀ : ℝ) + 1) * Real.sqrt 2) =
        ((k : ℝ) + 1) * Real.sqrt 2 by
    simpa only [mctsRunC, mctsInitC, Nat.cast_zero, zero_add, one_mul] using aux 0 history
  intro k₀ h
  induction h generalizing k₀ with
  | nil => exact ⟨k₀, rfl⟩
  | cons imp tl ih =>
    rw [List.foldl_cons]
    cases imp with
    | true =>
      have h0 : mctsNextC true (((k₀ : ℝ) + 1) * Real.sqrt 2) =
          (((0 : ℕ) : ℝ) + 1) * Real.sqrt 2 := by
        simp only [mctsNextC, ↓reduceIte, Nat.cast_zero, zero_add, one_mul]
      rw [h0]
      exact ih 0
    | false =>
      have h1 : mctsNextC false (((k₀ : ℝ) + 1) * Real.sqrt 2) =
          (((k₀ + 1 : ℕ) : ℝ) + 1) * Real.sqrt 2 := by
        simp only [mctsNextC, Bool.false_eq_true, ↓reduceIte]
        push_cast
        ring
      rw [h1]
      exact ih (k₀ + 1)

/-- The MCTS exploration constant always stays at least `√2` (and hence strictly positive). -/
theorem sqrt_two_le_mctsRunC (history : List Bool) : Real.sqrt 2 ≤ mctsRunC history := by
  obtain ⟨k, hk⟩ := mctsRunC_eq_nat_mul_sqrt_two history
  rw [hk]
  have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

end MCTS

/-! ### Section 3.3: Particle Swarm Optimization (Equation 4) -/

section PSO

/-- PSO velocity update from Equation (4) (`main.tex:512-515`) with `φ₁ = 2.8`, `φ₂ = 1.3`,
and inertia weight `0.721`. -/
def psoVelocityUpdate (v rG rP bp pp p c : ℝ) : ℝ :=
  0.721 * v + 2.8 * rG * (bp - pp) + 1.3 * rP * (p - pp) + c

/-- Zero velocity at consensus (`pp = bp = p`) with zero perturbation `c = 0` is a fixed point of
Equation (4). -/
theorem psoVelocityUpdate_fixed_point (rG rP x : ℝ) :
    psoVelocityUpdate 0 rG rP x x x 0 = 0 := by
  simp only [psoVelocityUpdate, mul_zero, sub_self, add_zero]

/-- Modular token index selection of Section 3.3 (`main.tex:510`): round particle position to the
nearest integer and reduce modulo `numAllowed`. -/
noncomputable def psoSelectIndex (pos : ℝ) (numAllowed : ℕ) : ℕ :=
  (Int.emod (round pos) (numAllowed : ℤ)).toNat

/-- Whenever at least one grammar token is legal (`numAllowed > 0`), PSO's rounded modular
selection always produces a valid index `< numAllowed`. -/
theorem psoSelectIndex_lt (pos : ℝ) {numAllowed : ℕ} (h : 0 < numAllowed) :
    psoSelectIndex pos numAllowed < numAllowed := by
  rw [psoSelectIndex]
  have hpos : (0 : ℤ) < (numAllowed : ℤ) := Int.natCast_pos.mpr h
  have hlt : Int.emod (round pos) (numAllowed : ℤ) < (numAllowed : ℤ) :=
    Int.emod_lt_of_pos (round pos) hpos
  have hge : 0 ≤ Int.emod (round pos) (numAllowed : ℤ) :=
    Int.emod_nonneg (round pos) (ne_of_gt hpos)
  omega

end PSO

/-! ### Section 3.5: Simulated Annealing (Equation 5 and Temperature Schedule) -/

section SimulatedAnnealing

/-- Minimum temperature `T_min = 0.012` from Section 3.5 (`main.tex:531`). -/
def saTMin : ℝ := 0.012

/-- Maximum (and initial) temperature `T_max = 0.1` from Section 3.5 (`main.tex:531`). -/
def saTMax : ℝ := 0.1

/-- Raw Simulated Annealing acceptance expression from Equation (5) (`main.tex:529`):
`P = exp((score_perturbed - score_max) / T)`. -/
noncomputable def saAcceptProb (scorePerturbed scoreMax T : ℝ) : ℝ :=
  Real.exp ((scorePerturbed - scoreMax) / T)

/-- Clamped acceptance probability from Equation (5) and footnote 5 (`main.tex:527-529`):
values exceeding `1` are treated as `1`. -/
noncomputable def saClampedAcceptProb (scorePerturbed scoreMax T : ℝ) : ℝ :=
  min 1 (saAcceptProb scorePerturbed scoreMax T)

/-- Equation (5) is always strictly positive. -/
theorem saAcceptProb_pos (scorePerturbed scoreMax T : ℝ) :
    0 < saAcceptProb scorePerturbed scoreMax T :=
  Real.exp_pos _

/-- When `score_perturbed ≤ score_max` and `T > 0`, Equation (5) lies in `(0, 1]`. -/
theorem saAcceptProb_le_one_of_le {scorePerturbed scoreMax T : ℝ} (hT : 0 < T)
    (h : scorePerturbed ≤ scoreMax) : saAcceptProb scorePerturbed scoreMax T ≤ 1 := by
  rw [saAcceptProb, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (le_of_lt hT)

/-- Footnote 5 verification (`main.tex:527`): whenever `score_perturbed > score_max` and `T > 0`,
the raw expression `exp(Δ / T)` strictly exceeds `1`. -/
theorem one_lt_saAcceptProb_of_gt {scorePerturbed scoreMax T : ℝ} (hT : 0 < T)
    (h : scoreMax < scorePerturbed) : 1 < saAcceptProb scorePerturbed scoreMax T := by
  rw [saAcceptProb, Real.one_lt_exp_iff]
  exact div_pos (sub_pos.mpr h) hT

/-- The clamped acceptance probability always lies in `(0, 1]`. -/
theorem saClampedAcceptProb_mem_Ioc (scorePerturbed scoreMax T : ℝ) :
    saClampedAcceptProb scorePerturbed scoreMax T ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨lt_min one_pos (saAcceptProb_pos scorePerturbed scoreMax T), min_le_left _ _⟩

/-- Cooling multiplier `r(i) = (T_min / T_max) ^ (1 / (i + 1))` from Section 3.5
(`main.tex:531`). -/
noncomputable def saCoolRatio (i : ℕ) : ℝ :=
  (saTMin / saTMax) ^ (1 / ((i : ℝ) + 1))

/-- The cooling ratio `r(i)` strictly lies in `(0, 1)` for every iteration `i : ℕ`. -/
theorem saCoolRatio_mem_Ioo (i : ℕ) : saCoolRatio i ∈ Set.Ioo (0 : ℝ) 1 := by
  have hbase_pos : 0 < saTMin / saTMax := by norm_num [saTMin, saTMax]
  have hbase_lt : saTMin / saTMax < 1 := by norm_num [saTMin, saTMax]
  have hexp_pos : 0 < 1 / ((i : ℝ) + 1) := by positivity
  exact ⟨Real.rpow_pos_of_pos hbase_pos _,
    Real.rpow_lt_one (le_of_lt hbase_pos) hbase_lt hexp_pos⟩

/-- The cooling ratio `r(i)` is strictly increasing in the iteration index `i`. -/
theorem saCoolRatio_strictMono : StrictMono saCoolRatio := by
  intro i j hij
  have hbase_pos : 0 < saTMin / saTMax := by norm_num [saTMin, saTMax]
  have hbase_lt : saTMin / saTMax < 1 := by norm_num [saTMin, saTMax]
  have hijR : (i : ℝ) + 1 < (j : ℝ) + 1 := by
    have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    linarith
  have hi_pos : 0 < (i : ℝ) + 1 := by positivity
  have hexp_lt : 1 / ((j : ℝ) + 1) < 1 / ((i : ℝ) + 1) :=
    one_div_lt_one_div_of_lt hi_pos hijR
  exact Real.rpow_lt_rpow_of_exponent_gt hbase_pos hbase_lt hexp_lt

/-- Applying one cooling step `T ↦ r(i) * T` strictly decreases any positive temperature `T`. -/
theorem saCoolStep_lt {T : ℝ} (hT : 0 < T) (i : ℕ) : saCoolRatio i * T < T := by
  have hlt := (saCoolRatio_mem_Ioo i).2
  nlinarith

/-- Periodic escape/intensification temperature update every `N_iter` iterations
(Section 3.5, `main.tex:531`): `max(T / 10, T_min)` on improvement, else `min(10 * T, T_max)`. -/
noncomputable def saEscapeTemp (improved : Bool) (T : ℝ) : ℝ :=
  if improved then max (T / 10) saTMin else min (10 * T) saTMax

/-- The periodic escape/intensification temperature update preserves the interval
`[T_min, T_max]`. -/
theorem saEscapeTemp_mem_Icc (improved : Bool) {T : ℝ} (hT : T ∈ Set.Icc saTMin saTMax) :
    saEscapeTemp improved T ∈ Set.Icc saTMin saTMax := by
  have hmin_le_max : saTMin ≤ saTMax := by norm_num [saTMin, saTMax]
  have hmin_pos : 0 < saTMin := by norm_num [saTMin]
  cases improved with
  | true =>
    simp only [saEscapeTemp, ↓reduceIte, Set.mem_Icc]
    refine ⟨le_max_right _ _, max_le ?_ hmin_le_max⟩
    linarith [hT.2]
  | false =>
    simp only [saEscapeTemp, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc]
    refine ⟨le_min ?_ hmin_le_max, min_le_right _ _⟩
    linarith [hT.1]

end SimulatedAnnealing

end Papers.arxiv_2410_08137
