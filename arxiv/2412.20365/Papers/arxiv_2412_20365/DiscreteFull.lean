module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Angeliki Giannou,
   Panayotis Mertikopoulos, Nicholas Bambos, "Accelerated regularized learning in finite
   N-person games", arXiv:2412.20365 (v1), https://arxiv.org/abs/2412.20365. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20365.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2412_20365.Regularizers

/-!
# Full-Information Discrete-Time FTXL Convergence

This module constructs full-information discrete-time `(FTXL)` trajectories and proves local
superlinear convergence to strict Nash equilibria for Kyriakos Lotidis, Angeliki Giannou,
Panayotis Mertikopoulos, and Nicholas Bambos, *Accelerated regularized learning in finite
N-person games* (`arXiv:2412.20365v1`).

## Main results

- `Papers.«arxiv-2412.20365».exists_discreteFtxlRec_full`,
  `Papers.«arxiv-2412.20365».exists_discreteFtxlFrictionRec_full`,
  `Papers.«arxiv-2412.20365».exists_discreteFtxlConstFrictionRec_full`: explicit recursive
  construction of 1-based full-information discrete `(FTXL)` trajectories with zero, vanishing,
  and constant friction for any finite game, decomposable kernels, step size, and initial score.
- `Papers.«arxiv-2412.20365».thm_FTXL_full_score_bound`: inductive quadratic score-difference
  decay bound in a score-dominance neighborhood of a strict Nash equilibrium.
- `Papers.«arxiv-2412.20365».thm_FTXL_full`,
  `Papers.«arxiv-2412.20365».thm_FTXL_full_of_strict`,
  `Papers.«arxiv-2412.20365».thm_FTXL_full_logit`: local convergence of full-information
  discrete `(FTXL)` to strict Nash equilibria, with superlinear rate
  $\exp(C - c \gamma^2 T (T - 1) / 2)$ under the negentropy / logit regularizer.
-/

namespace Papers.arxiv_2412_20365

open Filter Topology
open scoped BigOperators

public section

/-! ## Explicit Construction of Full-Information Discrete FTXL Trajectories -/

section Existence

private noncomputable def iterFtxlState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (stepP : ℕ → (∀ i, A i → ℝ) → (∀ i, A i → ℝ) → (∀ i, A i → ℝ))
    (y₀ : ∀ i, A i → ℝ) :
    ℕ → (∀ i, A i → ℝ) × (∀ i, A i → ℝ)
  | 0 => (y₀, 0)
  | 1 => (y₀, 0)
  | n + 2 =>
    let prev := iterFtxlState u K γ stepP y₀ (n + 1)
    let pNext := stepP (n + 1) prev.2 (payoffField u (mirrorProfile K prev.1))
    (prev.1 + γ • pNext, pNext)

private lemma iterFtxlState_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (stepP : ℕ → (∀ i, A i → ℝ) → (∀ i, A i → ℝ) → (∀ i, A i → ℝ))
    (y₀ : ∀ i, A i → ℝ) :
    iterFtxlState u K γ stepP y₀ 1 = (y₀, 0) :=
  rfl

private lemma iterFtxlState_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (stepP : ℕ → (∀ i, A i → ℝ) → (∀ i, A i → ℝ) → (∀ i, A i → ℝ))
    (y₀ : ∀ i, A i → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    let prev := iterFtxlState u K γ stepP y₀ n
    let pNext := stepP n prev.2 (payoffField u (mirrorProfile K prev.1))
    iterFtxlState u K γ stepP y₀ (n + 1) = (prev.1 + γ • pNext, pNext) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

private lemma exists_iterFtxl_full {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (stepP : ℕ → (∀ i, A i → ℝ) → (∀ i, A i → ℝ) → (∀ i, A i → ℝ))
    (y₀ : ∀ i, A i → ℝ) :
    ∃ (y p : ℕ → ∀ i, A i → ℝ) (x : ℕ → ∀ i, Convexity.StdSimplex ℝ (A i)),
      y 1 = y₀ ∧
      p 1 = 0 ∧
      (∀ n ≥ 1, p (n + 1) = stepP n (p n) (payoffField u (x n))) ∧
      (∀ n ≥ 1, y (n + 1) = y n + γ • p (n + 1)) ∧
      (∀ n ≥ 1, x n = mirrorProfile K (y n)) := by
  let s := iterFtxlState u K γ stepP y₀
  refine ⟨fun n ↦ (s n).1, fun n ↦ (s n).2, fun n ↦ mirrorProfile K (s n).1,
    congrArg Prod.fst (iterFtxlState_one u K γ stepP y₀),
    congrArg Prod.snd (iterFtxlState_one u K γ stepP y₀), ?_, ?_, fun _ _ ↦ rfl⟩
  · intro n hn
    exact congrArg Prod.snd (iterFtxlState_succ u K γ stepP y₀ hn)
  · intro n hn
    have hst := iterFtxlState_succ u K γ stepP y₀ hn
    have hp : (s (n + 1)).2 = stepP n (s n).2 (payoffField u (mirrorProfile K (s n).1)) :=
      congrArg Prod.snd hst
    have hy : (s (n + 1)).1 =
        (s n).1 + γ • stepP n (s n).2 (payoffField u (mirrorProfile K (s n).1)) :=
      congrArg Prod.fst hst
    dsimp only
    rw [hy, hp]

/-- Explicit construction of a 1-based undamped full-information discrete `(FTXL)` trajectory
from any game `u`, decomposable kernels `K`, step size `γ`, and initial score `y₀`. -/
theorem exists_discreteFtxlRec_full {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (y₀ : ∀ i, A i → ℝ) :
    ∃ (y p : ℕ → ∀ i, A i → ℝ) (x : ℕ → ∀ i, Convexity.StdSimplex ℝ (A i)),
      y 1 = y₀ ∧ IsDiscreteFtxlRec K γ (fun n ↦ payoffField u (x n)) y p x := by
  obtain ⟨y, p, x, hy1, hp1, hp_rec, hy_rec, hx_eq⟩ :=
    exists_iterFtxl_full u K γ (fun _ p v ↦ p + γ • v) y₀
  exact ⟨y, p, x, hy1, (isDiscreteFtxlRec_iff _ _ _ _ _ _).mpr ⟨hp1, hp_rec, hy_rec, hx_eq⟩⟩

/-- Explicit construction of a 1-based full-information discrete `(FTXL)` trajectory with
vanishing friction `r / n` from any game `u`, kernels `K`, parameters `γ, r`, and initial
score `y₀`. -/
theorem exists_discreteFtxlFrictionRec_full {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ r : ℝ)
    (y₀ : ∀ i, A i → ℝ) :
    ∃ (y p : ℕ → ∀ i, A i → ℝ) (x : ℕ → ∀ i, Convexity.StdSimplex ℝ (A i)),
      y 1 = y₀ ∧ IsDiscreteFtxlFrictionRec K γ r (fun n ↦ payoffField u (x n)) y p x := by
  obtain ⟨y, p, x, hy1, hp1, hp_rec, hy_rec, hx_eq⟩ :=
    exists_iterFtxl_full u K γ (fun n p v ↦ (1 - γ * r / (n : ℝ)) • p + γ • v) y₀
  exact ⟨y, p, x, hy1,
    (isDiscreteFtxlFrictionRec_iff _ _ _ _ _ _ _).mpr ⟨hp1, hp_rec, hy_rec, hx_eq⟩⟩

/-- Explicit construction of a 1-based full-information discrete `(FTXL)` trajectory with
constant friction `r` from any game `u`, kernels `K`, parameters `γ, r`, and initial
score `y₀`. -/
theorem exists_discreteFtxlConstFrictionRec_full {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ r : ℝ)
    (y₀ : ∀ i, A i → ℝ) :
    ∃ (y p : ℕ → ∀ i, A i → ℝ) (x : ℕ → ∀ i, Convexity.StdSimplex ℝ (A i)),
      y 1 = y₀ ∧ IsDiscreteFtxlConstFrictionRec K γ r (fun n ↦ payoffField u (x n)) y p x := by
  obtain ⟨y, p, x, hy1, hp1, hp_rec, hy_rec, hx_eq⟩ :=
    exists_iterFtxl_full u K γ (fun _ p v ↦ (1 - γ * r) • p + γ • v) y₀
  exact ⟨y, p, x, hy1,
    (isDiscreteFtxlConstFrictionRec_iff _ _ _ _ _ _ _).mpr ⟨hp1, hp_rec, hy_rec, hx_eq⟩⟩

end Existence

/-! ## Score-Difference Induction and Local Superlinear Convergence -/

section FullInformationConvergence

private lemma continuous_profileDist_right {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (x₀ : ∀ i, Convexity.StdSimplex ℝ (A i)) :
    Continuous (fun x : ∀ i, Convexity.StdSimplex ℝ (A i) ↦ profileDist x x₀) := by
  have hweights : Continuous
      (profileWeights : (∀ i, Convexity.StdSimplex ℝ (A i)) → ∀ i, A i → ℝ) := by
    refine continuous_pi fun i ↦ continuous_pi fun α ↦ ?_
    have hpt : (fun x : ∀ j, Convexity.StdSimplex ℝ (A j) ↦ profileWeights x i α) =
        fun x ↦ (x i).weights α :=
      funext fun x ↦ profileWeights_apply x i α
    rw [hpt]
    exact (Convexity.StdSimplex.continuous_weights_apply ℝ α).comp (continuous_apply i)
  have hdef : (fun x : ∀ i, Convexity.StdSimplex ℝ (A i) ↦ profileDist x x₀) =
      fun x ↦ ‖profileWeights x - profileWeights x₀‖ :=
    funext fun x ↦ profileDist_def x x₀
  rw [hdef]
  exact (hweights.sub continuous_const).norm

private lemma profileDist_lt_mem_nhds {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (x₀ : ∀ i, Convexity.StdSimplex ℝ (A i)) {δ : ℝ} (hδ : 0 < δ) :
    {x : ∀ i, Convexity.StdSimplex ℝ (A i) | profileDist x x₀ < δ} ∈ 𝓝 x₀ := by
  have hopen : IsOpen {x : ∀ i, Convexity.StdSimplex ℝ (A i) | profileDist x x₀ < δ} :=
    isOpen_lt (continuous_profileDist_right x₀) continuous_const
  refine hopen.mem_nhds ?_
  change profileDist x₀ x₀ < δ
  rw [profileDist_def, sub_self, norm_zero]
  exact hδ

private lemma momentum_diff_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {u : ι → (∀ j, A j) → ℝ} {K : ι → DecomposableKernel} {γ : ℝ}
    {y p : ℕ → ∀ i, A i → ℝ} {x : ℕ → ∀ i, Convexity.StdSimplex ℝ (A i)}
    (hRec : IsDiscreteFtxlRec K γ (fun n ↦ payoffField u (x n)) y p x)
    (i : ι) (α β : A i) (n : ℕ) :
    p (n + 1) i β - p (n + 1) i α =
      γ * ∑ k ∈ Finset.Icc 1 n, (payoffVector u i (x k) β - payoffVector u i (x k) α) := by
  obtain ⟨hp1, hp_rec, -, -⟩ := (isDiscreteFtxlRec_iff _ _ _ _ _ _).mp hRec
  induction n with
  | zero =>
    simp [hp1]
  | succ n ih =>
    have hstep := hp_rec (n + 1) (by omega)
    have hβ := congrArg (fun f ↦ f i β) hstep
    have hα := congrArg (fun f ↦ f i α) hstep
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, payoffField_apply] at hβ hα
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    linarith

/-- Inductive quadratic score-difference bound for full-information discrete `(FTXL)` around a
strict Nash equilibrium: there exist a margin `M > 0` and a neighborhood `U` of the pure
equilibrium profile such that every trajectory initialized with `x 1 ∈ U` remains strictly
inside the score-dominance region `y n i β - y n i (aStar i) < -M` and satisfies the quadratic
decay bound `y n i β - y n i (aStar i) ≤ (y 1 i β - y 1 i (aStar i)) -
eqDrift u aStar * γ ^ 2 * (n * (n - 1) / 2)` for all `n ≥ 1`, players `i`, and
`β ≠ aStar i`. -/
theorem thm_FTXL_full_score_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel)
    {aStar : ∀ i, A i}
    (hStrict : IsStrictMixedNashEquilibrium u (fun i ↦ Convexity.StdSimplex.single (aStar i)))
    (hnt : ∃ i, Nontrivial (A i))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ M > 0, ∃ U ∈ 𝓝 (fun i ↦ Convexity.StdSimplex.single (aStar i)),
      ∀ y p : ℕ → ∀ i, A i → ℝ,
      ∀ x : ℕ → ∀ i, Convexity.StdSimplex ℝ (A i),
        IsDiscreteFtxlRec K γ (fun n ↦ payoffField u (x n)) y p x →
        x 1 ∈ U →
        ∀ n : ℕ, 1 ≤ n → ∀ i, ∀ β ≠ aStar i,
          y n i β - y n i (aStar i) < -M ∧
          y n i β - y n i (aStar i) ≤
            (y 1 i β - y 1 i (aStar i)) -
              eqDrift u aStar * γ ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  let xStar : ∀ i, Convexity.StdSimplex ℝ (A i) := fun i ↦ Convexity.StdSimplex.single (aStar i)
  have hc_lt : eqDrift u aStar < eqGap u aStar := by
    rw [eqDrift_def]
    linarith [eqGap_pos hStrict hnt]
  obtain ⟨M, hM_pos, hM⟩ := score_dom_of_strictNE u K hnt hc_lt
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_score_diff_lt K aStar M
  let U : Set (∀ i, Convexity.StdSimplex ℝ (A i)) := {z | profileDist z xStar < δ}
  have hU_mem : U ∈ 𝓝 xStar := profileDist_lt_mem_nhds xStar hδ_pos
  refine ⟨M, hM_pos, U, hU_mem, fun y p x hRec hx1 ↦ ?_⟩
  obtain ⟨-, -, hy_rec, hx_eq⟩ := (isDiscreteFtxlRec_iff _ _ _ _ _ _).mp hRec
  have hy1 : ∀ i, ∀ β ≠ aStar i, y 1 i β - y 1 i (aStar i) < -M := by
    have hdist : profileDist (mirrorProfile K (y 1)) xStar < δ := by
      rw [← hx_eq 1 le_rfl]
      exact hx1
    exact hδ (y 1) hdist
  have hind : ∀ n : ℕ, 1 ≤ n →
      (∀ k, 1 ≤ k → k ≤ n → ∀ i, ∀ β ≠ aStar i, y k i β - y k i (aStar i) < -M) ∧
      (∀ i, ∀ β ≠ aStar i,
        y n i β - y n i (aStar i) ≤
          (y 1 i β - y 1 i (aStar i)) -
            eqDrift u aStar * γ ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) / 2)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨fun k hk1 hk2 i β hβ ↦ ?_, fun i β _ ↦ ?_⟩
      · have hk : k = 1 := le_antisymm hk2 hk1
        subst hk
        exact hy1 i β hβ
      · simp
    | succ n hn ih =>
      have hpay : ∀ k ∈ Finset.Icc 1 n, ∀ i, ∀ β ≠ aStar i,
          payoffVector u i (x k) β - payoffVector u i (x k) (aStar i) ≤ -eqDrift u aStar := by
        intro k hk i β hβ
        have hk_mem := Finset.mem_Icc.mp hk
        have hdom := hM (y k) (fun j α hα ↦ by linarith [ih.1 k hk_mem.1 hk_mem.2 j α hα]) i β hβ
        rw [hx_eq k hk_mem.1]
        linarith
      have hstep_bound : ∀ i, ∀ β ≠ aStar i,
          y (n + 1) i β - y (n + 1) i (aStar i) ≤
            (y 1 i β - y 1 i (aStar i)) -
              eqDrift u aStar * γ ^ 2 *
                (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) := by
        intro i β hβ
        have hsum_le :
            ∑ k ∈ Finset.Icc 1 n,
              (payoffVector u i (x k) β - payoffVector u i (x k) (aStar i)) ≤
              -(eqDrift u aStar * (n : ℝ)) := by
          calc
            ∑ k ∈ Finset.Icc 1 n,
                (payoffVector u i (x k) β - payoffVector u i (x k) (aStar i))
              ≤ ∑ _k ∈ Finset.Icc 1 n, (-eqDrift u aStar) :=
                Finset.sum_le_sum fun k hk ↦ hpay k hk i β hβ
            _ = (n : ℝ) * (-eqDrift u aStar) := by simp [Nat.card_Icc]
            _ = -(eqDrift u aStar * (n : ℝ)) := by ring
        have hp_le : p (n + 1) i β - p (n + 1) i (aStar i) ≤
            -(eqDrift u aStar * γ * (n : ℝ)) := by
          rw [momentum_diff_eq_sum hRec i (aStar i) β n]
          have hmul := mul_le_mul_of_nonneg_left hsum_le hγ.le
          linarith
        have hy_step : y (n + 1) i β - y (n + 1) i (aStar i) =
            (y n i β - y n i (aStar i)) + γ * (p (n + 1) i β - p (n + 1) i (aStar i)) := by
          have h := hy_rec n hn
          have hβ' := congrArg (fun f ↦ f i β) h
          have hα' := congrArg (fun f ↦ f i (aStar i)) h
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hβ' hα'
          linarith
        have hmul_p : γ * (p (n + 1) i β - p (n + 1) i (aStar i)) ≤
            -(eqDrift u aStar * γ ^ 2 * (n : ℝ)) := by
          have h := mul_le_mul_of_nonneg_left hp_le hγ.le
          nlinarith
        have hih := ih.2 i β hβ
        have halg :
            eqDrift u aStar * γ ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) / 2) +
              eqDrift u aStar * γ ^ 2 * (n : ℝ) =
              eqDrift u aStar * γ ^ 2 *
                (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) := by
          push_cast
          ring
        linarith
      refine ⟨fun k hk1 hk2 i β hβ ↦ ?_, hstep_bound⟩
      rcases lt_or_eq_of_le hk2 with hlt | rfl
      · exact ih.1 k hk1 (Nat.lt_succ_iff.mp hlt) i β hβ
      · have hquad_nonneg :
            0 ≤ eqDrift u aStar * γ ^ 2 *
              (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) := by
          have hc0 : 0 < eqDrift u aStar := eqDrift_pos hStrict hnt
          have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
          have hsub : 0 ≤ ((n + 1 : ℕ) : ℝ) - 1 := sub_nonneg.mpr hn1
          positivity
        linarith [hstep_bound i β hβ, hy1 i β hβ]
  intro n hn i β hβ
  exact ⟨(hind n hn).1 n hn le_rfl i β hβ, (hind n hn).2 i β hβ⟩

/-- Local convergence of full-information discrete `(FTXL)` to a strict Nash equilibrium
`fun i ↦ .single (aStar i)`: for all initializations sufficiently close to equilibrium, the
play sequence `x n` converges to equilibrium, and under the negentropy (logit) regularizer it
achieves the superlinear rate `exp (C - eqDrift u aStar * γ ^ 2 * (T * (T - 1) / 2))` with
`C > 0` for all `T ≥ 1`. -/
theorem thm_FTXL_full {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel)
    {aStar : ∀ i, A i}
    (hStrict : IsStrictMixedNashEquilibrium u (fun i ↦ Convexity.StdSimplex.single (aStar i)))
    (hnt : ∃ i, Nontrivial (A i))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ U ∈ 𝓝 (fun i ↦ Convexity.StdSimplex.single (aStar i)),
      ∀ y p : ℕ → ∀ i, A i → ℝ,
      ∀ x : ℕ → ∀ i, Convexity.StdSimplex ℝ (A i),
        IsDiscreteFtxlRec K γ (fun n ↦ payoffField u (x n)) y p x →
        x 1 ∈ U →
        Tendsto (fun n ↦ x n) atTop (𝓝 (fun i ↦ Convexity.StdSimplex.single (aStar i))) ∧
        ((∀ i, K i = negEntropyKernel) →
          ∃ C > 0, ∀ T : ℕ, 1 ≤ T →
            profileDist (x T) (fun i ↦ Convexity.StdSimplex.single (aStar i)) ≤
              Real.exp (C - eqDrift u aStar * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2))) := by
  obtain ⟨M, -, U, hU, hbound⟩ := thm_FTXL_full_score_bound u K hStrict hnt hγ
  have hc0 : 0 < eqDrift u aStar := eqDrift_pos hStrict hnt
  refine ⟨U, hU, fun y p x hRec hx1 ↦ ?_⟩
  obtain ⟨-, -, -, hx_eq⟩ := (isDiscreteFtxlRec_iff _ _ _ _ _ _).mp hRec
  have hscore := hbound y p x hRec hx1
  refine ⟨?_, ?_⟩
  · have hy_bot : ∀ i, ∀ β ≠ aStar i,
        Tendsto (fun n ↦ y n i β - y n i (aStar i)) atTop atBot := by
      intro i β hβ
      have hrate_pos : 0 < eqDrift u aStar * γ ^ 2 / 2 := by positivity
      have hlin : Tendsto
          (fun n : ℕ ↦ (y 1 i β - y 1 i (aStar i)) - (eqDrift u aStar * γ ^ 2 / 2) * (n : ℝ))
          atTop atBot := by
        have hmul : Tendsto (fun n : ℕ ↦ (eqDrift u aStar * γ ^ 2 / 2) * (n : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.const_mul_atTop hrate_pos
        simpa [sub_eq_add_neg] using
          tendsto_const_nhds.add_atBot (Filter.tendsto_neg_atTop_atBot.comp hmul)
      refine tendsto_atBot_mono' atTop ?_ hlin
      filter_upwards [eventually_ge_atTop 2] with n hn
      have h1 : 1 ≤ n := by omega
      have hsub : (1 : ℝ) ≤ (n : ℝ) - 1 := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hquad : (n : ℝ) / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      have hmul_le : (eqDrift u aStar * γ ^ 2 / 2) * (n : ℝ) ≤
          eqDrift u aStar * γ ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
        have hpos : 0 ≤ eqDrift u aStar * γ ^ 2 := by positivity
        nlinarith
      linarith [(hscore n h1 i β hβ).2]
    have hmir := tendsto_mirrorProfile_pure K y aStar hy_bot
    refine Tendsto.congr' ?_ hmir
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hx_eq n hn).symm
  · intro hK
    have hι_ne : (Finset.univ : Finset ι).Nonempty := by
      obtain ⟨i, _⟩ := hnt
      exact ⟨i, Finset.mem_univ i⟩
    have hne_pairs := nonEqPairs_nonempty aStar hnt
    let S : ℝ := (nonEqPairs aStar).sup' hne_pairs fun q ↦ y 1 q.1 q.2 - y 1 q.1 (aStar q.1)
    let cardMax : ℝ := Finset.univ.sup' hι_ne fun i ↦ (Fintype.card (A i) : ℝ)
    have hcardMax_pos : 0 < cardMax := by
      obtain ⟨i, _⟩ := hnt
      have hi : (0 : ℝ) < (Fintype.card (A i) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      exact lt_of_lt_of_le hi
        (Finset.le_sup' (fun j ↦ (Fintype.card (A j) : ℝ)) (Finset.mem_univ i))
    let C : ℝ := max 1 (S + Real.log cardMax)
    refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun T hT ↦ ?_⟩
    rw [profileDist_pure_le_iff (x T) aStar (Real.exp_pos _).le]
    intro i
    have hxi : x T i = logitSimplex (y T i) := by
      rw [hx_eq T hT, mirrorProfile_apply, hK i, mirrorSimplex_negEntropyKernel_eq_logitSimplex]
    rw [hxi]
    refine (one_sub_weights_logitSimplex_le (y T i) (aStar i)).trans ?_
    let D : ℝ := eqDrift u aStar * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2)
    have hterm : ∀ β ∈ Finset.univ.filter (· ≠ aStar i),
        Real.exp (y T i β - y T i (aStar i)) ≤ Real.exp (S - D) := by
      intro β hβ
      have hβne : β ≠ aStar i := (Finset.mem_filter.mp hβ).2
      have hq : (⟨i, β⟩ : Σ j, A j) ∈ nonEqPairs aStar := (mem_nonEqPairs_iff aStar _).mpr hβne
      have hy1_le : y 1 i β - y 1 i (aStar i) ≤ S :=
        Finset.le_sup' (f := fun q : Σ j, A j ↦ y 1 q.1 q.2 - y 1 q.1 (aStar q.1)) hq
      have hsc := (hscore T hT i β hβne).2
      exact Real.exp_le_exp.mpr (by dsimp only [D]; linarith)
    calc
      ∑ β ∈ Finset.univ.filter (· ≠ aStar i), Real.exp (y T i β - y T i (aStar i))
        ≤ ∑ _β ∈ Finset.univ.filter (· ≠ aStar i), Real.exp (S - D) := Finset.sum_le_sum hterm
      _ = ((Finset.univ.filter (· ≠ aStar i)).card : ℝ) * Real.exp (S - D) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ cardMax * Real.exp (S - D) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have hcard1 :
              ((Finset.univ.filter (· ≠ aStar i)).card : ℝ) ≤ (Fintype.card (A i) : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_univ _)
          have hcard2 : (Fintype.card (A i) : ℝ) ≤ cardMax :=
            Finset.le_sup' (fun j ↦ (Fintype.card (A j) : ℝ)) (Finset.mem_univ i)
          exact hcard1.trans hcard2
      _ = Real.exp (S + Real.log cardMax - D) := by
          rw [show S + Real.log cardMax - D = Real.log cardMax + (S - D) by ring,
            Real.exp_add, Real.exp_log hcardMax_pos]
      _ ≤ Real.exp (C - D) :=
          Real.exp_le_exp.mpr (by linarith [le_max_right 1 (S + Real.log cardMax)])

/-- General strict-equilibrium wrapper for `thm_FTXL_full` parameterized by an arbitrary mixed
strategy profile `xStar`, extracting its unique pure action profile `aStar`. -/
theorem thm_FTXL_full_of_strict {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel)
    {xStar : ∀ i, Convexity.StdSimplex ℝ (A i)}
    (hStrict : IsStrictMixedNashEquilibrium u xStar)
    (hnt : ∃ i, Nontrivial (A i))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ aStar : ∀ i, A i,
      xStar = (fun i ↦ Convexity.StdSimplex.single (aStar i)) ∧
      ∃ U ∈ 𝓝 xStar,
        ∀ y p : ℕ → ∀ i, A i → ℝ,
        ∀ x : ℕ → ∀ i, Convexity.StdSimplex ℝ (A i),
          IsDiscreteFtxlRec K γ (fun n ↦ payoffField u (x n)) y p x →
          x 1 ∈ U →
          Tendsto (fun n ↦ x n) atTop (𝓝 xStar) ∧
          ((∀ i, K i = negEntropyKernel) →
            ∃ C > 0, ∀ T : ℕ, 1 ≤ T →
              profileDist (x T) xStar ≤
                Real.exp (C - eqDrift u aStar * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2))) := by
  obtain ⟨aStar, rfl, -⟩ := hStrict.exists_pure
  exact ⟨aStar, rfl, thm_FTXL_full u K hStrict hnt hγ⟩

/-- Logit specialization of `thm_FTXL_full`: under full-information discrete `(FTXL)` with
logit best responses `x n = logitProfile (y n)`, trajectories initialized near a strict Nash
equilibrium converge to equilibrium at the superlinear rate
`exp (C - eqDrift u aStar * γ ^ 2 * (T * (T - 1) / 2))`. -/
theorem thm_FTXL_full_logit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ)
    {aStar : ∀ i, A i}
    (hStrict : IsStrictMixedNashEquilibrium u (fun i ↦ Convexity.StdSimplex.single (aStar i)))
    (hnt : ∃ i, Nontrivial (A i))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ U ∈ 𝓝 (fun i ↦ Convexity.StdSimplex.single (aStar i)),
      ∀ y p : ℕ → ∀ i, A i → ℝ,
        p 1 = 0 →
        (∀ n ≥ 1, p (n + 1) = p n + γ • payoffField u (logitProfile (y n))) →
        (∀ n ≥ 1, y (n + 1) = y n + γ • p (n + 1)) →
        logitProfile (y 1) ∈ U →
        Tendsto (fun n ↦ logitProfile (y n)) atTop
          (𝓝 (fun i ↦ Convexity.StdSimplex.single (aStar i))) ∧
        ∃ C > 0, ∀ T : ℕ, 1 ≤ T →
          profileDist (logitProfile (y T))
            (fun i ↦ Convexity.StdSimplex.single (aStar i)) ≤
            Real.exp (C - eqDrift u aStar * γ ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2)) := by
  obtain ⟨U, hU, hfull⟩ := thm_FTXL_full u (fun _ ↦ negEntropyKernel) hStrict hnt hγ
  refine ⟨U, hU, fun y p hp1 hp_rec hy_rec hx1 ↦ ?_⟩
  have hRec : IsDiscreteFtxlRec (fun _ ↦ negEntropyKernel) γ
      (fun n ↦ payoffField u (logitProfile (y n))) y p (fun n ↦ logitProfile (y n)) := by
    rw [isDiscreteFtxlRec_iff]
    refine ⟨hp1, hp_rec, hy_rec, fun n _ ↦ ?_⟩
    exact (mirrorProfile_negEntropyKernel_eq_logitProfile (y n)).symm
  obtain ⟨hconv, hrate⟩ := hfull y p (fun n ↦ logitProfile (y n)) hRec hx1
  exact ⟨hconv, hrate fun _ ↦ rfl⟩

end FullInformationConvergence

end

end Papers.arxiv_2412_20365
