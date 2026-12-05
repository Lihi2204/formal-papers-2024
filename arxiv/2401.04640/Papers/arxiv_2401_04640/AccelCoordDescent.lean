module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Ion Necoara, "Coordinate
   descent methods beyond smoothness and separability", arXiv:2401.04640,
   https://arxiv.org/abs/2401.04640. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04640.Defs
public import Papers.arxiv_2401_04640.Prob
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Factorization.Basic
import PaperLib.Optimization.FirstOrder.ConvexGradient

/-!
# Accelerated and Restarted Coordinate Descent (Algorithms 2 & 3)

This module formalizes Sections 4.2 and 4.4 of Chorobura and Necoara, *Coordinate descent methods
beyond smoothness and separability* (`arXiv:2401.04640`):

- **Section 4.2**: Algorithm 2 (repaired with coordinate sampling distribution `R_β`, `β = α / 2`),
  the recursive parameter sequences `(A_k, B_k, a_{k+1}, α_k, β_k)`, the lower bound
  `A_k ≥ k^2 / (4 S_β^2)` (`eq:15`), the exact weighted Lyapunov invariant (`eq:theoNSACC`),
  Theorem 5 (`theo:3`), and Theorem 6 (`theo:4`).
- **Section 4.4**: Algorithm 3 (restarted accelerated coordinate descent with `α = 0`, `σ = 0`),
  Lemma 2 (`lem:cond`, `eq:7`–`eq:8`), Corollary 2 (`cor:rest`, `eq:25`, `eq:50`, `eq:37`),
  Assumption 4 (`assum`, `IsDoublingSchedule` with existence via the 2-adic ruler schedule), and
  Theorem 9 (`theo:rest`, repaired at iterate `x̃_{2^J}`).

## Main declarations

- `alg2AB`, `alg2A`, `alg2B`, `alg2a`, `alg2Alpha`, `alg2Beta`, `alg2A_ge`: Algorithm 2 scalar
  parameter sequences and growth bound (`eq:15`).
- `Alg2State`, `alg2Step`, `alg2Iter`: Algorithm 2 state and random trajectory.
- `IsWeightedStrongConvex`, `alg2_lyapunov`: weighted strong convexity and Lyapunov inequality
  (`eq:theoNSACC`).
- `theorem_alg2_convex_smooth`, `theorem_alg2_convex_smooth_zero`, `theorem_alg2_convex_orig`,
  `theorem_alg2_convex_orig_zero`: Theorems 5 (`theo:3`) and 6 (`theo:4`).
- `alg2Monotone`, `alg3DetEpoch`, `alg3Iter`: Algorithm 3 monotone safeguard and multi-epoch
  trajectory.
- `lemma_restart_cond`, `lemma_restart_cond_rate`: Lemma 2 (`lem:cond`, `eq:7`–`eq:8`).
- `restartPeriod`, `corollary_fixed_restart`: Corollary 2 (`cor:rest`).
- `IsDoublingSchedule`, `exists_isDoublingSchedule`, `theorem_restarted_doubling`: Assumption 4
  (`assum`) and Theorem 9 (`theo:rest`).

## Source correspondence

- `Revision1-COAP.tex`, Section 4.2 (lines 1068–1123) and
  Section 4.4 (lines 1326–1524).

## Formalization Notes

- Algorithm 2 Step 1 (line 1077) samples `i_k ~ R_α` while Step 5 (line 1083) divides by
  `π_β[i_k]` (`β = α / 2`); we formalize the repaired method sampling `i_k ~ R_β`.
- Theorem 9 (`theo:rest`, line 1489) indexes `x̃_{2^J - 1}` instead of `x̃_{2^J}` after running
  epochs `0, ..., 2^J - 1`; we formalize the repaired bound at `x̃_{2^J}`.
-/

@[expose] public section

namespace Papers.arxiv_2401_04640

open MeasureTheory ProbabilityTheory PaperLib.Optimization.FirstOrder
open scoped RealInnerProductSpace BigOperators

private lemma integral_const_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (c : ℝ) : ∫ _ : Ω, c ∂μ = c := by
  simp [Measure.real]

private lemma integral_toReal_B_sub_le {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ}
    {P : BlockPartition n N} {F : Euc n → EReal} {FStar : ℝ} {Fγ : Euc n → ℝ}
    {FγStar γ : ℝ} {B C : Euc n → Euc n} {D : ℝ} {L : Fin N → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Euc n}
    (hA : IsSmoothApprox P F FStar Fγ FγStar γ B C D L)
    (hF : Integrable (fun ω ↦ (F (B (X ω))).toReal - FStar) μ)
    (hFγ : Integrable (fun ω ↦ Fγ (X ω) - FStar) μ) :
    ∫ ω, ((F (B (X ω))).toReal - FStar) ∂μ ≤
      ∫ ω, (Fγ (X ω) - FStar) ∂μ + γ * D := by
  calc ∫ ω, ((F (B (X ω))).toReal - FStar) ∂μ
      ≤ ∫ ω, ((Fγ (X ω) - FStar) + γ * D) ∂μ :=
        integral_mono hF (hFγ.add (integrable_const _)) fun ω ↦ by
          linarith [hA.toReal_apply_B_le (X ω)]
    _ = ∫ ω, (Fγ (X ω) - FStar) ∂μ + γ * D := by
        rw [integral_add hFγ (integrable_const _), integral_const_prob]

/-! ### Section 4.2: Algorithm 2 Parameters and Trajectory -/

/-- Recursive pair `(A_k, B_k)` for Algorithm 2 with normalization `S_β` and weighted strong
convexity modulus `σ`. -/
noncomputable def alg2AB (Sβ σ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | k + 1 =>
      let p := alg2AB Sβ σ k
      let A := p.1
      let B := p.2
      let a := ((B + σ * A) +
          Real.sqrt ((B + σ * A) ^ 2 + 4 * (Sβ ^ 2 - σ) * A * B)) / (2 * (Sβ ^ 2 - σ))
      (A + a, B + σ * a)

/-- Scalar sequence `A_k` of Algorithm 2. -/
noncomputable def alg2A (Sβ σ : ℝ) (k : ℕ) : ℝ :=
  (alg2AB Sβ σ k).1

/-- Scalar sequence `B_k` of Algorithm 2. -/
noncomputable def alg2B (Sβ σ : ℝ) (k : ℕ) : ℝ :=
  (alg2AB Sβ σ k).2

/-- Step increment `a_{k+1} = A_{k+1} - A_k` of Algorithm 2. -/
noncomputable def alg2a (Sβ σ : ℝ) (k : ℕ) : ℝ :=
  alg2A Sβ σ (k + 1) - alg2A Sβ σ k

/-- Extrapolation weight `α_k = a_{k+1} / A_{k+1}` of Algorithm 2. -/
noncomputable def alg2Alpha (Sβ σ : ℝ) (k : ℕ) : ℝ :=
  alg2a Sβ σ k / alg2A Sβ σ (k + 1)

/-- Dual-averaging weight `β_k = σ a_{k+1} / B_{k+1}` of Algorithm 2. -/
noncomputable def alg2Beta (Sβ σ : ℝ) (k : ℕ) : ℝ :=
  σ * alg2a Sβ σ k / alg2B Sβ σ (k + 1)

@[simp]
lemma alg2A_zero (Sβ σ : ℝ) : alg2A Sβ σ 0 = 0 := rfl

@[simp]
lemma alg2B_zero (Sβ σ : ℝ) : alg2B Sβ σ 0 = 1 := rfl

lemma alg2A_succ (Sβ σ : ℝ) (k : ℕ) :
    alg2A Sβ σ (k + 1) = alg2A Sβ σ k + alg2a Sβ σ k := by
  unfold alg2a; ring

private lemma alg2a_eq (Sβ σ : ℝ) (k : ℕ) :
    alg2a Sβ σ k =
      ((alg2B Sβ σ k + σ * alg2A Sβ σ k) +
        Real.sqrt ((alg2B Sβ σ k + σ * alg2A Sβ σ k) ^ 2 +
          4 * (Sβ ^ 2 - σ) * alg2A Sβ σ k * alg2B Sβ σ k)) / (2 * (Sβ ^ 2 - σ)) := by
  unfold alg2a alg2A alg2B; simp only [alg2AB]; ring

lemma alg2B_succ (Sβ σ : ℝ) (k : ℕ) :
    alg2B Sβ σ (k + 1) = alg2B Sβ σ k + σ * alg2a Sβ σ k := by
  rw [alg2a_eq]; rfl

private lemma alg2AB_bounds {Sβ σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ < Sβ ^ 2) :
    ∀ k : ℕ, 0 ≤ alg2A Sβ σ k ∧ 1 ≤ alg2B Sβ σ k
  | 0 => ⟨le_rfl, le_rfl⟩
  | k + 1 => by
      rcases alg2AB_bounds hσ0 hσ k with ⟨hA, hB⟩
      have ha_pos : 0 < alg2a Sβ σ k := by
        rw [alg2a_eq]
        exact div_pos (by nlinarith [Real.sqrt_nonneg ((alg2B Sβ σ k + σ * alg2A Sβ σ k) ^ 2 +
          4 * (Sβ ^ 2 - σ) * alg2A Sβ σ k * alg2B Sβ σ k)]) (by linarith)
      rw [alg2A_succ, alg2B_succ]
      exact ⟨by linarith, by nlinarith⟩

lemma alg2A_nonneg {Sβ σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ < Sβ ^ 2) (k : ℕ) :
    0 ≤ alg2A Sβ σ k :=
  (alg2AB_bounds hσ0 hσ k).1

lemma alg2B_ge_one {Sβ σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ < Sβ ^ 2) (k : ℕ) :
    1 ≤ alg2B Sβ σ k :=
  (alg2AB_bounds hσ0 hσ k).2

lemma alg2B_pos {Sβ σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ < Sβ ^ 2) (k : ℕ) :
    0 < alg2B Sβ σ k :=
  lt_of_lt_of_le zero_lt_one (alg2B_ge_one hσ0 hσ k)

lemma alg2a_pos {Sβ σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ < Sβ ^ 2) (k : ℕ) :
    0 < alg2a Sβ σ k := by
  have hA := alg2A_nonneg hσ0 hσ k
  have hB := alg2B_ge_one hσ0 hσ k
  rw [alg2a_eq]
  exact div_pos (by nlinarith [Real.sqrt_nonneg ((alg2B Sβ σ k + σ * alg2A Sβ σ k) ^ 2 +
    4 * (Sβ ^ 2 - σ) * alg2A Sβ σ k * alg2B Sβ σ k)]) (by linarith)

lemma alg2A_succ_pos {Sβ σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ < Sβ ^ 2) (k : ℕ) :
    0 < alg2A Sβ σ (k + 1) := by
  rw [alg2A_succ]; linarith [alg2A_nonneg hσ0 hσ k, alg2a_pos hσ0 hσ k]

/-- Defining quadratic identity `a_{k+1}^2 S_β^2 = A_{k+1} B_{k+1}` of Algorithm 2 (Step 2). -/
theorem alg2a_sq_mul_eq {Sβ σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ < Sβ ^ 2) (k : ℕ) :
    (alg2a Sβ σ k) ^ 2 * Sβ ^ 2 = alg2A Sβ σ (k + 1) * alg2B Sβ σ (k + 1) := by
  set A := alg2A Sβ σ k
  set B := alg2B Sβ σ k
  set c := Sβ ^ 2 - σ
  set b := B + σ * A
  set Δ := b ^ 2 + 4 * c * A * B
  have hc : 0 < c := sub_pos.mpr hσ
  have hA : 0 ≤ A := alg2A_nonneg hσ0 hσ k
  have hB : 0 ≤ B := (alg2B_pos hσ0 hσ k).le
  have hΔ : 0 ≤ Δ := by positivity
  have hquad : c * (alg2a Sβ σ k) ^ 2 - b * alg2a Sβ σ k - A * B = 0 := by
    have ha : alg2a Sβ σ k = (b + Real.sqrt Δ) / (2 * c) := alg2a_eq Sβ σ k
    rw [ha]
    have h2c : 2 * c ≠ 0 := by linarith
    field_simp [h2c]
    have hfac : (b + Real.sqrt Δ) * (b + Real.sqrt Δ - b * 2) - c * 2 ^ 2 * A * B =
        Real.sqrt Δ ^ 2 - Δ := by dsimp only [Δ]; ring
    rw [hfac, Real.sq_sqrt hΔ]; ring
  rw [alg2A_succ, alg2B_succ]
  have hdiff : (alg2a Sβ σ k) ^ 2 * Sβ ^ 2 - (A + alg2a Sβ σ k) * (B + σ * alg2a Sβ σ k) =
      c * (alg2a Sβ σ k) ^ 2 - b * alg2a Sβ σ k - A * B := by dsimp only [c, b]; ring
  linarith

lemma alg2Alpha_mem_Ioc {Sβ σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ < Sβ ^ 2) (k : ℕ) :
    alg2Alpha Sβ σ k ∈ Set.Ioc (0 : ℝ) 1 := by
  have hA' := alg2A_succ_pos hσ0 hσ k
  refine ⟨div_pos (alg2a_pos hσ0 hσ k) hA', (div_le_one hA').mpr ?_⟩
  rw [alg2A_succ]; linarith [alg2A_nonneg hσ0 hσ k]

lemma alg2Beta_mem_Ico {Sβ σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ < Sβ ^ 2) (k : ℕ) :
    alg2Beta Sβ σ k ∈ Set.Ico (0 : ℝ) 1 := by
  have hB' := alg2B_pos hσ0 hσ (k + 1)
  refine ⟨div_nonneg (mul_nonneg hσ0 (alg2a_pos hσ0 hσ k).le) hB'.le, (div_lt_one hB').mpr ?_⟩
  rw [alg2B_succ]; linarith [alg2B_pos hσ0 hσ k]

lemma one_sub_alg2Alpha_mul_alg2Beta_pos {Sβ σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ < Sβ ^ 2) (k : ℕ) :
    0 < 1 - alg2Alpha Sβ σ k * alg2Beta Sβ σ k := by
  rcases alg2Alpha_mem_Ioc hσ0 hσ k with ⟨hα0, hα1⟩
  rcases alg2Beta_mem_Ico hσ0 hσ k with ⟨hβ0, hβ1⟩
  nlinarith

/-- Growth lower bound `A_k ≥ k^2 / (4 S_β^2)` (`eq:15`). -/
theorem alg2A_ge {Sβ σ : ℝ} (hS : 0 < Sβ) (hσ0 : 0 ≤ σ) (hσ : σ < Sβ ^ 2) (k : ℕ) :
    (k : ℝ) ^ 2 / (4 * Sβ ^ 2) ≤ alg2A Sβ σ k := by
  have hsqrt : ∀ m : ℕ, (m : ℝ) / (2 * Sβ) ≤ Real.sqrt (alg2A Sβ σ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hA_nn := alg2A_nonneg hσ0 hσ m
      have hA'_pos := alg2A_succ_pos hσ0 hσ m
      have ha_pos := alg2a_pos hσ0 hσ m
      have hB'_ge := alg2B_ge_one hσ0 hσ (m + 1)
      have hquad := alg2a_sq_mul_eq hσ0 hσ m
      have hsqrt_pos : 0 < Real.sqrt (alg2A Sβ σ (m + 1)) := Real.sqrt_pos.mpr hA'_pos
      have hle_sqrt : Real.sqrt (alg2A Sβ σ m) ≤ Real.sqrt (alg2A Sβ σ (m + 1)) :=
        Real.sqrt_le_sqrt (by rw [alg2A_succ]; linarith)
      have ha_ge : Real.sqrt (alg2A Sβ σ (m + 1)) / Sβ ≤ alg2a Sβ σ m := by
        rw [div_le_iff₀ hS]
        have hsq : Real.sqrt (alg2A Sβ σ (m + 1)) ^ 2 ≤ (alg2a Sβ σ m * Sβ) ^ 2 := by
          rw [Real.sq_sqrt hA'_pos.le, mul_pow, hquad]; nlinarith
        nlinarith [mul_pos ha_pos hS]
      have hdiff_sq : (Real.sqrt (alg2A Sβ σ (m + 1)) - Real.sqrt (alg2A Sβ σ m)) *
          (Real.sqrt (alg2A Sβ σ (m + 1)) + Real.sqrt (alg2A Sβ σ m)) = alg2a Sβ σ m := by
        have h1 : (Real.sqrt (alg2A Sβ σ (m + 1)) - Real.sqrt (alg2A Sβ σ m)) *
            (Real.sqrt (alg2A Sβ σ (m + 1)) + Real.sqrt (alg2A Sβ σ m)) =
            Real.sqrt (alg2A Sβ σ (m + 1)) ^ 2 - Real.sqrt (alg2A Sβ σ m) ^ 2 := by ring
        rw [h1, Real.sq_sqrt hA'_pos.le, Real.sq_sqrt hA_nn, alg2A_succ]; ring
      have hstep : 1 / (2 * Sβ) ≤
          Real.sqrt (alg2A Sβ σ (m + 1)) - Real.sqrt (alg2A Sβ σ m) := by
        have hmul : Real.sqrt (alg2A Sβ σ (m + 1)) / Sβ ≤
            (Real.sqrt (alg2A Sβ σ (m + 1)) - Real.sqrt (alg2A Sβ σ m)) *
              (2 * Real.sqrt (alg2A Sβ σ (m + 1))) := by
          nlinarith [sub_nonneg.mpr hle_sqrt]
        have hden : 0 < 2 * Real.sqrt (alg2A Sβ σ (m + 1)) := by linarith
        have hdiv := (div_le_iff₀ hden).mpr hmul
        have hsimp : Real.sqrt (alg2A Sβ σ (m + 1)) / Sβ /
            (2 * Real.sqrt (alg2A Sβ σ (m + 1))) = 1 / (2 * Sβ) := by
          field_simp [hS.ne', hsqrt_pos.ne']
        rwa [hsimp] at hdiv
      push_cast
      have hadd : ((m : ℝ) + 1) / (2 * Sβ) = (m : ℝ) / (2 * Sβ) + 1 / (2 * Sβ) := by ring
      linarith
  have hk := hsqrt k
  have hnn : 0 ≤ (k : ℝ) / (2 * Sβ) := div_nonneg (Nat.cast_nonneg k) (by linarith)
  have hsq : ((k : ℝ) / (2 * Sβ)) ^ 2 ≤ Real.sqrt (alg2A Sβ σ k) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (alg2A Sβ σ k)]
  rw [Real.sq_sqrt (alg2A_nonneg hσ0 hσ k)] at hsq
  have heq : ((k : ℝ) / (2 * Sβ)) ^ 2 = (k : ℝ) ^ 2 / (4 * Sβ ^ 2) := by ring
  rwa [heq] at hsq

/-- State `(x_k, ν_k, k)` of Algorithm 2 at iteration `k`. -/
structure Alg2State (n : ℕ) where
  /-- Primary iterate `x_k`. -/
  x : Euc n
  /-- Dual/estimating iterate `ν_k`. -/
  ν : Euc n
  /-- Iteration counter `k`. -/
  step : ℕ

/-- One step (Steps 2–5) of Algorithm 2 with coordinate sampling normalization `S_β` (`β = α / 2`)
and probability weights `π_β[i] = coordProb L (α / 2) i`. -/
noncomputable def alg2Step {n N : ℕ} (P : BlockPartition n N) (Fγ : Euc n → ℝ)
    (L : Fin N → ℝ) (α σ : ℝ) (s : Alg2State n) (i : Fin N) : Alg2State n :=
  let Sβ := weightSum L (α / 2)
  let αk := alg2Alpha Sβ σ s.step
  let βk := alg2Beta Sβ σ s.step
  let ak := alg2a Sβ σ s.step
  let Bnext := alg2B Sβ σ (s.step + 1)
  let y := (1 - αk * βk)⁻¹ • ((1 - αk) • s.x + (αk * (1 - βk)) • s.ν)
  let h := -(P.proj i (gradient Fγ y))
  let xNext := y + (L i)⁻¹ • P.embed i h
  let νNext := (1 - βk) • s.ν + βk • y +
    (ak / ((L i) ^ (1 - α) * Bnext * coordProb L (α / 2) i)) • P.embed i h
  ⟨xNext, νNext, s.step + 1⟩

/-- Random trajectory of Algorithm 2 starting from `(x₀, x₀, 0)`. -/
noncomputable def alg2Iter {Ω : Type*} {n N : ℕ} (P : BlockPartition n N) (Fγ : Euc n → ℝ)
    (L : Fin N → ℝ) (α σ : ℝ) (x₀ : Euc n) (idx : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    Alg2State n :=
  randIterate (alg2Step P Fγ L α σ) ⟨x₀, x₀, 0⟩ idx k ω

lemma alg2Iter_step_eq {Ω : Type*} {n N : ℕ} (P : BlockPartition n N) (Fγ : Euc n → ℝ)
    (L : Fin N → ℝ) (α σ : ℝ) (x₀ : Euc n) (idx : ℕ → Ω → Fin N) :
    ∀ k ω, (alg2Iter P Fγ L α σ x₀ idx k ω).step = k
  | 0, _ => rfl
  | k + 1, ω => by
      change (alg2Step P Fγ L α σ (alg2Iter P Fγ L α σ x₀ idx k ω) (idx k ω)).step = k + 1
      simp only [alg2Step, alg2Iter_step_eq P Fγ L α σ x₀ idx k ω]

private lemma integrable_comp_alg2Iter {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ}
    {P : BlockPartition n N} {Fγ : Euc n → ℝ} {L : Fin N → ℝ} {α σ : ℝ} {x₀ : Euc n}
    {μ : Measure Ω} {idx : ℕ → Ω → Fin N} {prob : Fin N → ℝ}
    (hs : IsCoordSampler μ idx prob) (g : Alg2State n → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ g (alg2Iter P Fγ L α σ x₀ idx k ω)) μ :=
  integrable_comp_randIterate hs (alg2Step P Fγ L α σ) ⟨x₀, x₀, 0⟩ g k

/-! ### Exact 1-Step Lyapunov (`eq:theoNSACC`), Theorem 5 (`theo:3`) & Theorem 6 (`theo:4`) -/

/-- Strong convexity of `Fγ` with modulus `σ` relative to the weighted block norm `‖·‖_{1-α}`. -/
def IsWeightedStrongConvex {n N : ℕ} (P : BlockPartition n N) (L : Fin N → ℝ) (α σ : ℝ)
    (Fγ : Euc n → ℝ) : Prop :=
  Differentiable ℝ Fγ ∧
    ∀ y z : Euc n,
      Fγ y + ⟪gradient Fγ y, z - y⟫ + (σ / 2) * P.weightedNormSq L (1 - α) (z - y) ≤ Fγ z

/-- Every differentiable convex function is `0`-strongly convex with respect to `‖·‖_{1-α}`. -/
lemma isWeightedStrongConvex_zero_of_convexOn {n N : ℕ} (P : BlockPartition n N)
    (L : Fin N → ℝ) (α : ℝ) {Fγ : Euc n → ℝ}
    (hconv : ConvexOn ℝ Set.univ Fγ) (hdiff : Differentiable ℝ Fγ) :
    IsWeightedStrongConvex P L α 0 Fγ := by
  refine ⟨hdiff, fun y z ↦ ?_⟩
  have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun x _ ↦ (hdiff x).hasGradientAt)).mp hconv y (Set.mem_univ y) z (Set.mem_univ z)
  simpa using htan

private lemma alg2_one_step_lyapunov {n N : ℕ} [NeZero N] {P : BlockPartition n N}
    {Fγ : Euc n → ℝ} {L : Fin N → ℝ} {α σ : ℝ}
    (hLip : P.HasBlockLipschitzGradOn Set.univ Fγ L)
    (hsc : IsWeightedStrongConvex P L α σ Fγ)
    (hσ0 : 0 ≤ σ) (hσ : σ < (weightSum L (α / 2)) ^ 2)
    (xStar : Euc n) (s : Alg2State n) :
    let Sβ := weightSum L (α / 2)
    ∑ i : Fin N, coordProb L (α / 2) i *
        (2 * alg2A Sβ σ (s.step + 1) * (Fγ (alg2Step P Fγ L α σ s i).x - Fγ xStar) +
          alg2B Sβ σ (s.step + 1) *
            P.weightedNormSq L (1 - α) ((alg2Step P Fγ L α σ s i).ν - xStar)) ≤
      2 * alg2A Sβ σ s.step * (Fγ s.x - Fγ xStar) +
        alg2B Sβ σ s.step * P.weightedNormSq L (1 - α) (s.ν - xStar) := by
  intro Sβ
  have hL : ∀ i, 0 < L i := hLip.1
  have hSβ : 0 < Sβ := weightSum_pos hL (α / 2)
  have hquad := P.hasBlockQuadUpperOn_of_hasBlockLipschitzGradOn convex_univ hLip
  set k := s.step
  set A := alg2A Sβ σ k
  set B := alg2B Sβ σ k
  set a := alg2a Sβ σ k
  set A' := alg2A Sβ σ (k + 1)
  set B' := alg2B Sβ σ (k + 1)
  set αk := alg2Alpha Sβ σ k
  set βk := alg2Beta Sβ σ k
  set y : Euc n := (1 - αk * βk)⁻¹ • ((1 - αk) • s.x + (αk * (1 - βk)) • s.ν)
  set w : Euc n := (1 - βk) • s.ν + βk • y
  have hA_nn : 0 ≤ A := alg2A_nonneg hσ0 hσ k
  have ha_pos : 0 < a := alg2a_pos hσ0 hσ k
  have hA'_pos : 0 < A' := alg2A_succ_pos hσ0 hσ k
  have hB'_pos : 0 < B' := alg2B_pos hσ0 hσ (k + 1)
  have hA'_eq : A' = A + a := alg2A_succ Sβ σ k
  have hB'_eq : B' = B + σ * a := alg2B_succ Sβ σ k
  have hαk_eq : αk = a / A' := rfl
  have hβk_eq : βk = σ * a / B' := rfl
  have hden_pos : 0 < 1 - αk * βk := one_sub_alg2Alpha_mul_alg2Beta_pos hσ0 hσ k
  have hβk_mem := alg2Beta_mem_Ico hσ0 hσ k
  have hquad_ab : a ^ 2 * Sβ ^ 2 = A' * B' := alg2a_sq_mul_eq hσ0 hσ k
  have hy_comb : (1 - αk) • s.x + αk • w = y := by
    have hmul : (1 - αk * βk) • y = (1 - αk) • s.x + (αk * (1 - βk)) • s.ν := by
      dsimp only [y]; rw [smul_smul, mul_inv_cancel₀ hden_pos.ne', one_smul]
    calc (1 - αk) • s.x + αk • w
        = (1 - αk) • s.x + (αk * (1 - βk)) • s.ν + (αk * βk) • y := by
            dsimp only [w]; rw [smul_add, smul_smul, smul_smul, add_assoc]
      _ = (1 - αk * βk) • y + (αk * βk) • y := by rw [← hmul]
      _ = y := by rw [← add_smul]; norm_num
  have ha_wy : a • (w - y) = A • (y - s.x) := by
    have h1 : A' • ((1 - αk) • s.x + αk • w) = A' • y := congrArg (A' • ·) hy_comb
    have hA_mul : A' * (1 - αk) = A := by rw [hαk_eq]; field_simp [hA'_pos.ne']; linarith
    have ha_mul : A' * αk = a := by rw [hαk_eq]; field_simp [hA'_pos.ne']
    rw [smul_add, smul_smul, smul_smul, hA_mul, ha_mul] at h1
    have h2 : A • s.x + a • w = A • y + a • y := by rw [h1, hA'_eq, add_smul]
    rw [smul_sub, smul_sub]
    apply sub_eq_of_eq_add
    calc a • w = A • y + a • y - A • s.x := eq_sub_of_add_eq' h2
      _ = A • y - A • s.x + a • y := by abel
  have hterm : ∀ i : Fin N,
      coordProb L (α / 2) i *
        (2 * A' * (Fγ (alg2Step P Fγ L α σ s i).x - Fγ xStar) +
          B' * P.weightedNormSq L (1 - α) ((alg2Step P Fγ L α σ s i).ν - xStar)) ≤
      coordProb L (α / 2) i * (2 * A' * (Fγ y - Fγ xStar) +
          B' * P.weightedNormSq L (1 - α) (w - xStar)) +
        2 * a * ⟪P.proj i (gradient Fγ y), P.proj i (xStar - w)⟫ := by
    intro i
    set p := coordProb L (α / 2) i
    set g := P.proj i (gradient Fγ y)
    set c := a / ((L i) ^ (1 - α) * B' * p)
    have hLi : 0 < L i := hL i
    have hp : 0 < p := coordProb_pos hL (α / 2) i
    have hLi_pow : 0 < (L i) ^ (1 - α) := Real.rpow_pos_of_pos hLi (1 - α)
    have hx_eq : (alg2Step P Fγ L α σ s i).x = y + P.embed i (-(L i)⁻¹ • g) := by
      change y + (L i)⁻¹ • P.embed i (-g) = _; simp [map_neg, map_smul, smul_neg]
    have hν_eq : (alg2Step P Fγ L α σ s i).ν - xStar = (w - xStar) + P.embed i ((-c) • g) := by
      change w + c • P.embed i (-g) - xStar = _
      simp only [map_neg, map_smul, neg_smul, smul_neg]; abel
    have hdesc : Fγ (alg2Step P Fγ L α σ s i).x - Fγ y ≤ -(1 / (2 * L i)) * ‖g‖ ^ 2 := by
      rw [hx_eq]
      have hq : Fγ (y + P.embed i (-(L i)⁻¹ • g)) - Fγ y - ⟪g, -(L i)⁻¹ • g⟫ ≤
          (L i / 2) * ‖-(L i)⁻¹ • g‖ ^ 2 :=
        hquad.2.2 i y (-(L i)⁻¹ • g) (Set.mem_univ _) (Set.mem_univ _)
      rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (inv_nonneg.mpr hLi.le), mul_pow] at hq
      have hcalc : -(L i)⁻¹ * ‖g‖ ^ 2 + (L i / 2) * ((L i)⁻¹ ^ 2 * ‖g‖ ^ 2) =
          -(1 / (2 * L i)) * ‖g‖ ^ 2 := by field_simp [hLi.ne']; ring
      linarith
    have hν_exp : P.weightedNormSq L (1 - α) ((alg2Step P Fγ L α σ s i).ν - xStar) =
        P.weightedNormSq L (1 - α) (w - xStar) +
          2 * (L i) ^ (1 - α) * (-c) * ⟪P.proj i (w - xStar), g⟫ +
          (L i) ^ (1 - α) * c ^ 2 * ‖g‖ ^ 2 := by
      rw [hν_eq, P.weightedNormSq_add_embed, inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_neg, mul_pow, sq_abs]; ring
    have hcancel_g :
        p * (2 * A' * (-(1 / (2 * L i)))) + p * (B' * ((L i) ^ (1 - α) * c ^ 2)) = 0 := by
      have hp_eq : p = (L i) ^ (α / 2) / Sβ := rfl
      have hpow_comb : (L i) ^ (1 - α) * (L i) ^ (α / 2) = L i * (L i) ^ (-(α / 2)) := by
        calc (L i) ^ (1 - α) * (L i) ^ (α / 2)
            = (L i) ^ ((1 : ℝ) + -(α / 2)) := by rw [← Real.rpow_add hLi]; congr 1; ring
          _ = L i * (L i) ^ (-(α / 2)) := by rw [Real.rpow_add hLi, Real.rpow_one]
      have hpow_inv : (L i) ^ (α / 2) * (L i) ^ (-(α / 2)) = 1 := by
        rw [← Real.rpow_add hLi]; simp
      have hc_sq : p * (B' * ((L i) ^ (1 - α) * c ^ 2)) =
          a ^ 2 / (B' * (p * (L i) ^ (1 - α))) := by
        dsimp only [c]; field_simp [hLi_pow.ne', hB'_pos.ne', hp.ne']
      have h1 : p * (2 * A' * (-(1 / (2 * L i)))) = -(A' * (L i) ^ (α / 2) / (Sβ * L i)) := by
        rw [hp_eq]; field_simp [hSβ.ne', hLi.ne']
      have h2 : a ^ 2 / (B' * (p * (L i) ^ (1 - α))) = A' * (L i) ^ (α / 2) / (Sβ * L i) := by
        have hpa : p * (L i) ^ (1 - α) = L i * (L i) ^ (-(α / 2)) / Sβ := by
          rw [hp_eq, div_mul_eq_mul_div, mul_comm ((L i) ^ (α / 2)), hpow_comb]
        rw [hpa]
        have hpow_pos : 0 < (L i) ^ (-(α / 2)) := Real.rpow_pos_of_pos hLi _
        have hlhs : a ^ 2 / (B' * (L i * (L i) ^ (-(α / 2)) / Sβ)) =
            (a ^ 2 * Sβ ^ 2) / (B' * Sβ * L i * (L i) ^ (-(α / 2))) := by
          field_simp [hB'_pos.ne', hSβ.ne', hLi.ne', hpow_pos.ne']
        rw [hlhs, hquad_ab]
        field_simp [hB'_pos.ne', hSβ.ne', hLi.ne', hpow_pos.ne']
        rw [← Real.rpow_add hLi]; simp
      linarith
    have hcross : p * (B' * (2 * (L i) ^ (1 - α) * (-c) * ⟪P.proj i (w - xStar), g⟫)) =
        2 * a * ⟪g, P.proj i (xStar - w)⟫ := by
      have hcoeff : p * (B' * (2 * (L i) ^ (1 - α) * (-c))) = -(2 * a) := by
        dsimp only [c]; field_simp [hLi_pow.ne', hB'_pos.ne', hp.ne']
      have hsub : ⟪P.proj i (w - xStar), g⟫ = -⟪g, P.proj i (xStar - w)⟫ := by
        rw [real_inner_comm, ← neg_sub xStar w, map_neg, inner_neg_right]
      calc p * (B' * (2 * (L i) ^ (1 - α) * (-c) * ⟪P.proj i (w - xStar), g⟫))
          = (p * (B' * (2 * (L i) ^ (1 - α) * (-c)))) * ⟪P.proj i (w - xStar), g⟫ := by ring
        _ = -(2 * a) * (-⟪g, P.proj i (xStar - w)⟫) := by rw [hcoeff, hsub]
        _ = 2 * a * ⟪g, P.proj i (xStar - w)⟫ := by ring
    have hmul_x : p * (2 * A' * (Fγ (alg2Step P Fγ L α σ s i).x - Fγ xStar)) ≤
        p * (2 * A' * (Fγ y - Fγ xStar)) + p * (2 * A' * (-(1 / (2 * L i)))) * ‖g‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left (show Fγ (alg2Step P Fγ L α σ s i).x - Fγ xStar ≤
        (Fγ y - Fγ xStar) + -(1 / (2 * L i)) * ‖g‖ ^ 2 by linarith)
        (by positivity : 0 ≤ p * (2 * A'))
      linarith
    have hmul_ν : p * (B' * P.weightedNormSq L (1 - α) ((alg2Step P Fγ L α σ s i).ν - xStar)) =
        p * (B' * P.weightedNormSq L (1 - α) (w - xStar)) + 2 * a * ⟪g, P.proj i (xStar - w)⟫ +
          p * (B' * ((L i) ^ (1 - α) * c ^ 2)) * ‖g‖ ^ 2 := by
      rw [hν_exp]; linarith [hcross]
    have hzero : (p * (2 * A' * (-(1 / (2 * L i)))) +
        p * (B' * ((L i) ^ (1 - α) * c ^ 2))) * ‖g‖ ^ 2 = 0 := by rw [hcancel_g, zero_mul]
    linarith
  have hsum :
      ∑ i : Fin N, coordProb L (α / 2) i *
        (2 * A' * (Fγ (alg2Step P Fγ L α σ s i).x - Fγ xStar) +
          B' * P.weightedNormSq L (1 - α) ((alg2Step P Fγ L α σ s i).ν - xStar)) ≤
      2 * A' * (Fγ y - Fγ xStar) + B' * P.weightedNormSq L (1 - α) (w - xStar) +
        2 * a * ⟪gradient Fγ y, xStar - w⟫ := by
    calc _ ≤ ∑ i : Fin N, (coordProb L (α / 2) i * (2 * A' * (Fγ y - Fγ xStar) +
            B' * P.weightedNormSq L (1 - α) (w - xStar)) +
            2 * a * ⟪P.proj i (gradient Fγ y), P.proj i (xStar - w)⟫) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : Fin N, coordProb L (α / 2) i) *
            (2 * A' * (Fγ y - Fγ xStar) + B' * P.weightedNormSq L (1 - α) (w - xStar)) +
          2 * a * ∑ i : Fin N, ⟪P.proj i (gradient Fγ y), P.proj i (xStar - w)⟫ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = _ := by rw [sum_coordProb hL (α / 2), one_mul, ← P.inner_eq_sum_proj]
  have hw_norm : B' * P.weightedNormSq L (1 - α) (w - xStar) ≤
      B * P.weightedNormSq L (1 - α) (s.ν - xStar) +
        σ * a * P.weightedNormSq L (1 - α) (y - xStar) := by
    have hw_sub : w - xStar = (1 - βk) • (s.ν - xStar) + βk • (y - xStar) := by
      simp only [w, smul_sub, sub_smul, one_smul]; abel
    have hmul := mul_le_mul_of_nonneg_left
      (P.weightedNormSq_convex_comb_le hL (1 - α) hβk_mem.1 hβk_mem.2.le
        (s.ν - xStar) (y - xStar)) hB'_pos.le
    have h1 : B' * (1 - βk) = B := by rw [hβk_eq]; field_simp [hB'_pos.ne']; linarith
    have h2 : B' * βk = σ * a := by rw [hβk_eq]; field_simp [hB'_pos.ne']
    rw [hw_sub]
    calc B' * P.weightedNormSq L (1 - α) ((1 - βk) • (s.ν - xStar) + βk • (y - xStar))
        ≤ (B' * (1 - βk)) * P.weightedNormSq L (1 - α) (s.ν - xStar) +
            (B' * βk) * P.weightedNormSq L (1 - α) (y - xStar) := by linarith
      _ = _ := by rw [h1, h2]
  have hinner_split : 2 * a * ⟪gradient Fγ y, xStar - w⟫ =
      2 * a * ⟪gradient Fγ y, xStar - y⟫ + 2 * A * ⟪gradient Fγ y, s.x - y⟫ := by
    have hvec : a • (xStar - w) = a • (xStar - y) + A • (s.x - y) := by
      rw [show xStar - w = (xStar - y) - (w - y) by abel, smul_sub, ha_wy, ← neg_sub s.x y,
        smul_neg, sub_neg_eq_add]
    calc 2 * a * ⟪gradient Fγ y, xStar - w⟫
        = 2 * ⟪gradient Fγ y, a • (xStar - w)⟫ := by rw [inner_smul_right]; ring
      _ = 2 * ⟪gradient Fγ y, a • (xStar - y) + A • (s.x - y)⟫ := by rw [hvec]
      _ = _ := by rw [inner_add_right, inner_smul_right, inner_smul_right]; ring
  have hsc_star : 2 * a * (Fγ y - Fγ xStar) + 2 * a * ⟪gradient Fγ y, xStar - y⟫ +
      σ * a * P.weightedNormSq L (1 - α) (y - xStar) ≤ 0 := by
    have h := hsc.2 y xStar; rw [P.weightedNormSq_sub_comm L (1 - α) xStar y] at h; nlinarith
  have hsc_x : 2 * A * (Fγ y - Fγ xStar) + 2 * A * ⟪gradient Fγ y, s.x - y⟫ ≤
      2 * A * (Fγ s.x - Fγ xStar) := by
    have h := hsc.2 y s.x
    have hnn := mul_nonneg (show 0 ≤ σ / 2 by linarith)
      (P.weightedNormSq_nonneg hL (1 - α) (s.x - y))
    nlinarith
  have hsplit_A' : 2 * A' * (Fγ y - Fγ xStar) =
      2 * A * (Fγ y - Fγ xStar) + 2 * a * (Fγ y - Fγ xStar) := by rw [hA'_eq]; ring
  linarith

/-- Exact Lyapunov invariant for Algorithm 2 (`eq:theoNSACC`): holds for EVERY reference point
`xStar : Euc n` and EVERY iteration `k : ℕ`. -/
theorem alg2_lyapunov {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ} [NeZero N]
    {P : BlockPartition n N} {Fγ : Euc n → ℝ} {L : Fin N → ℝ}
    {μ : Measure Ω} {idx : ℕ → Ω → Fin N} {α σ : ℝ}
    (hLip : P.HasBlockLipschitzGradOn Set.univ Fγ L)
    (hsc : IsWeightedStrongConvex P L α σ Fγ)
    (hσ0 : 0 ≤ σ) (hσ : σ < (weightSum L (α / 2)) ^ 2)
    (hs : IsCoordSampler μ idx (coordProb L (α / 2)))
    (x₀ xStar : Euc n) (k : ℕ) :
    2 * alg2A (weightSum L (α / 2)) σ k *
        ∫ ω, (Fγ (alg2Iter P Fγ L α σ x₀ idx k ω).x - Fγ xStar) ∂μ +
      alg2B (weightSum L (α / 2)) σ k *
        ∫ ω, P.weightedNormSq L (1 - α) ((alg2Iter P Fγ L α σ x₀ idx k ω).ν - xStar) ∂μ ≤
      P.weightedNormSq L (1 - α) (x₀ - xStar) := by
  have := hs.isProb
  set Sβ := weightSum L (α / 2)
  let Φ : ℕ → Alg2State n → ℝ := fun m s ↦
    2 * alg2A Sβ σ m * (Fγ s.x - Fγ xStar) +
      alg2B Sβ σ m * P.weightedNormSq L (1 - α) (s.ν - xStar)
  have hΦ_bound : ∀ m : ℕ,
      ∫ ω, Φ m (alg2Iter P Fγ L α σ x₀ idx m ω) ∂μ ≤
        P.weightedNormSq L (1 - α) (x₀ - xStar) := by
    intro m
    induction m with
    | zero =>
      have heq : (fun ω ↦ Φ 0 (alg2Iter P Fγ L α σ x₀ idx 0 ω)) =
          fun _ ↦ P.weightedNormSq L (1 - α) (x₀ - xStar) := by ext ω; simp [Φ, alg2Iter]
      rw [heq, integral_const_prob]
    | succ m ih =>
      change ∫ ω, Φ (m + 1) (randIterate (alg2Step P Fγ L α σ) ⟨x₀, x₀, 0⟩ idx (m + 1) ω) ∂μ ≤ _
      rw [integral_comp_randIterate_succ hs (alg2Step P Fγ L α σ) ⟨x₀, x₀, 0⟩ (Φ (m + 1)) m]
      have hpt : ∀ ω,
          ∑ j : Fin N, coordProb L (α / 2) j *
              Φ (m + 1) (alg2Step P Fγ L α σ (alg2Iter P Fγ L α σ x₀ idx m ω) j) ≤
            Φ m (alg2Iter P Fγ L α σ x₀ idx m ω) := fun ω ↦ by
        have h1 := alg2_one_step_lyapunov hLip hsc hσ0 hσ xStar (alg2Iter P Fγ L α σ x₀ idx m ω)
        rwa [alg2Iter_step_eq] at h1
      exact (integral_mono
        (integrable_comp_alg2Iter hs (fun s ↦ ∑ j : Fin N, coordProb L (α / 2) j *
          Φ (m + 1) (alg2Step P Fγ L α σ s j)) m)
        (integrable_comp_alg2Iter hs (Φ m) m) hpt).trans ih
  have hint1 := integrable_comp_alg2Iter (P := P) (Fγ := Fγ) (L := L) (α := α) (σ := σ)
    (x₀ := x₀) hs (fun s ↦ Fγ s.x - Fγ xStar) k
  have hint2 := integrable_comp_alg2Iter (P := P) (Fγ := Fγ) (L := L) (α := α) (σ := σ)
    (x₀ := x₀) hs (fun s ↦ P.weightedNormSq L (1 - α) (s.ν - xStar)) k
  have hsplit : ∫ ω, Φ k (alg2Iter P Fγ L α σ x₀ idx k ω) ∂μ =
      2 * alg2A Sβ σ k * ∫ ω, (Fγ (alg2Iter P Fγ L α σ x₀ idx k ω).x - Fγ xStar) ∂μ +
        alg2B Sβ σ k *
          ∫ ω, P.weightedNormSq L (1 - α) ((alg2Iter P Fγ L α σ x₀ idx k ω).ν - xStar) ∂μ := by
    change ∫ ω, (2 * alg2A Sβ σ k * (Fγ (alg2Iter P Fγ L α σ x₀ idx k ω).x - Fγ xStar) +
        alg2B Sβ σ k *
          P.weightedNormSq L (1 - α) ((alg2Iter P Fγ L α σ x₀ idx k ω).ν - xStar)) ∂μ = _
    rw [integral_add (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [← hsplit]; exact hΦ_bound k

/-- Theorem 5 (`theo:3`, repaired with `i_k ~ R_β`, `β = α / 2`): `O(1/k^2)` expected objective
convergence rate of Algorithm 2 on the smooth approximation `F_γ`. -/
theorem theorem_alg2_convex_smooth {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ} [NeZero N]
    {P : BlockPartition n N} {F : Euc n → EReal} {FStar : ℝ} {Fγ : Euc n → ℝ}
    {FγStar γ : ℝ} {B C : Euc n → Euc n} {D : ℝ} {L : Fin N → ℝ}
    {μ : Measure Ω} {idx : ℕ → Ω → Fin N} {α σ : ℝ} {x₀ xStar : Euc n} {k : ℕ}
    (hA : IsSmoothApprox P F FStar Fγ FγStar γ B C D L)
    (hs : IsCoordSampler μ idx (coordProb L (α / 2)))
    (hσ0 : 0 ≤ σ) (hσ : σ < (weightSum L (α / 2)) ^ 2)
    (hsc : IsWeightedStrongConvex P L α σ Fγ)
    (hxStar : xStar ∈ minimizers Fγ) (hFγStar : Fγ xStar = FγStar)
    (hk : 0 < k) :
    ∫ ω, Fγ (alg2Iter P Fγ L α σ x₀ idx k ω).x ∂μ - FγStar ≤
      2 * (weightSum L (α / 2)) ^ 2 * P.weightedNormSq L (1 - α) (x₀ - xStar) / (k : ℝ) ^ 2 := by
  have := hs.isProb
  set Sβ := weightSum L (α / 2)
  have hSβ : 0 < Sβ := weightSum_pos hA.block_lip.1 (α / 2)
  have hlyap := alg2_lyapunov hA.block_lip hsc hσ0 hσ hs x₀ xStar k
  have hB_pos : 0 < alg2B Sβ σ k := alg2B_pos hσ0 hσ k
  have hν_nn : 0 ≤ ∫ ω, P.weightedNormSq L (1 - α)
      ((alg2Iter P Fγ L α σ x₀ idx k ω).ν - xStar) ∂μ :=
    integral_nonneg fun ω ↦ P.weightedNormSq_nonneg hA.block_lip.1 (1 - α) _
  have hI_nn : 0 ≤ ∫ ω, (Fγ (alg2Iter P Fγ L α σ x₀ idx k ω).x - Fγ xStar) ∂μ :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (hxStar (Set.mem_univ _))
  have hAge := alg2A_ge hSβ hσ0 hσ k
  have hk2_pos : 0 < (k : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hk)
  have hsub_int : ∫ ω, (Fγ (alg2Iter P Fγ L α σ x₀ idx k ω).x - Fγ xStar) ∂μ =
      ∫ ω, Fγ (alg2Iter P Fγ L α σ x₀ idx k ω).x ∂μ - FγStar := by
    rw [integral_sub (integrable_comp_alg2Iter hs (fun s ↦ Fγ s.x) k) (integrable_const _),
      integral_const_prob, hFγStar]
  have hbound : 2 * ((k : ℝ) ^ 2 / (4 * Sβ ^ 2)) *
      (∫ ω, Fγ (alg2Iter P Fγ L α σ x₀ idx k ω).x ∂μ - FγStar) ≤
      P.weightedNormSq L (1 - α) (x₀ - xStar) := by
    rw [← hsub_int]; nlinarith
  rw [le_div_iff₀ hk2_pos]
  have hmul := mul_le_mul_of_nonneg_left hbound (mul_nonneg zero_le_two (sq_nonneg Sβ))
  have hsimp : 2 * Sβ ^ 2 * (2 * ((k : ℝ) ^ 2 / (4 * Sβ ^ 2)) *
      (∫ ω, Fγ (alg2Iter P Fγ L α σ x₀ idx k ω).x ∂μ - FγStar)) =
      (∫ ω, Fγ (alg2Iter P Fγ L α σ x₀ idx k ω).x ∂μ - FγStar) * (k : ℝ) ^ 2 := by
    field_simp [hSβ.ne']; ring
  linarith

/-- Theorem 5 (`theo:3`) for convex `F_γ` (`σ = 0`), requiring only `IsSmoothApprox`. -/
theorem theorem_alg2_convex_smooth_zero {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ} [NeZero N]
    {P : BlockPartition n N} {F : Euc n → EReal} {FStar : ℝ} {Fγ : Euc n → ℝ}
    {FγStar γ : ℝ} {B C : Euc n → Euc n} {D : ℝ} {L : Fin N → ℝ}
    {μ : Measure Ω} {idx : ℕ → Ω → Fin N} {α : ℝ} {x₀ xStar : Euc n} {k : ℕ}
    (hA : IsSmoothApprox P F FStar Fγ FγStar γ B C D L)
    (hs : IsCoordSampler μ idx (coordProb L (α / 2)))
    (hxStar : xStar ∈ minimizers Fγ) (hFγStar : Fγ xStar = FγStar)
    (hk : 0 < k) :
    ∫ ω, Fγ (alg2Iter P Fγ L α 0 x₀ idx k ω).x ∂μ - FγStar ≤
      2 * (weightSum L (α / 2)) ^ 2 * P.weightedNormSq L (1 - α) (x₀ - xStar) / (k : ℝ) ^ 2 :=
  theorem_alg2_convex_smooth hA hs le_rfl (sq_pos_of_pos (weightSum_pos hA.block_lip.1 (α / 2)))
    (isWeightedStrongConvex_zero_of_convexOn P L α hA.convex hA.block_lip.2.1) hxStar hFγStar hk

/-- Theorem 6 (`theo:4`, repaired with `i_k ~ R_β`, `β = α / 2`): convergence rate of Algorithm 2
for the original nonsmooth objective `F(B(x_k))`. -/
theorem theorem_alg2_convex_orig {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ} [NeZero N]
    {P : BlockPartition n N} {F : Euc n → EReal} {FStar : ℝ} {Fγ : Euc n → ℝ}
    {FγStar γ : ℝ} {B C : Euc n → Euc n} {D : ℝ} {L : Fin N → ℝ}
    {μ : Measure Ω} {idx : ℕ → Ω → Fin N} {α σ : ℝ} {x₀ xStar : Euc n} {k : ℕ}
    (hA : IsSmoothApprox P F FStar Fγ FγStar γ B C D L)
    (hs : IsCoordSampler μ idx (coordProb L (α / 2)))
    (hσ0 : 0 ≤ σ) (hσ : σ < (weightSum L (α / 2)) ^ 2)
    (hsc : IsWeightedStrongConvex P L α σ Fγ)
    (hxStar : xStar ∈ minimizers Fγ) (hFγStar : Fγ xStar = FγStar)
    (hk : 0 < k) :
    ∫ ω, (F (B (alg2Iter P Fγ L α σ x₀ idx k ω).x)).toReal ∂μ - FStar ≤
      2 * (weightSum L (α / 2)) ^ 2 * P.weightedNormSq L (1 - α) (x₀ - xStar) / (k : ℝ) ^ 2 +
        γ * D := by
  have := hs.isProb
  have hsmooth := theorem_alg2_convex_smooth (x₀ := x₀) hA hs hσ0 hσ hsc hxStar hFγStar hk
  have hF_int := integrable_comp_alg2Iter (P := P) (Fγ := Fγ) (L := L) (α := α) (σ := σ)
    (x₀ := x₀) hs (fun s ↦ (F (B s.x)).toReal) k
  have hFγ_int := integrable_comp_alg2Iter (P := P) (Fγ := Fγ) (L := L) (α := α) (σ := σ)
    (x₀ := x₀) hs (fun s ↦ Fγ s.x) k
  have hmono : ∫ ω, (F (B (alg2Iter P Fγ L α σ x₀ idx k ω).x)).toReal ∂μ ≤
      ∫ ω, Fγ (alg2Iter P Fγ L α σ x₀ idx k ω).x ∂μ + γ * D := by
    calc _ ≤ ∫ ω, (Fγ (alg2Iter P Fγ L α σ x₀ idx k ω).x + γ * D) ∂μ :=
          integral_mono hF_int (hFγ_int.add (integrable_const _)) fun ω ↦ hA.toReal_apply_B_le _
      _ = _ := by rw [integral_add hFγ_int (integrable_const _), integral_const_prob]
  linarith [hA.opt_le]

/-- Theorem 6 (`theo:4`) for convex `F_γ` (`σ = 0`), requiring only `IsSmoothApprox`. -/
theorem theorem_alg2_convex_orig_zero {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ} [NeZero N]
    {P : BlockPartition n N} {F : Euc n → EReal} {FStar : ℝ} {Fγ : Euc n → ℝ}
    {FγStar γ : ℝ} {B C : Euc n → Euc n} {D : ℝ} {L : Fin N → ℝ}
    {μ : Measure Ω} {idx : ℕ → Ω → Fin N} {α : ℝ} {x₀ xStar : Euc n} {k : ℕ}
    (hA : IsSmoothApprox P F FStar Fγ FγStar γ B C D L)
    (hs : IsCoordSampler μ idx (coordProb L (α / 2)))
    (hxStar : xStar ∈ minimizers Fγ) (hFγStar : Fγ xStar = FγStar)
    (hk : 0 < k) :
    ∫ ω, (F (B (alg2Iter P Fγ L α 0 x₀ idx k ω).x)).toReal ∂μ - FStar ≤
      2 * (weightSum L (α / 2)) ^ 2 * P.weightedNormSq L (1 - α) (x₀ - xStar) / (k : ℝ) ^ 2 +
        γ * D :=
  theorem_alg2_convex_orig hA hs le_rfl (sq_pos_of_pos (weightSum_pos hA.block_lip.1 (α / 2)))
    (isWeightedStrongConvex_zero_of_convexOn P L α hA.convex hA.block_lip.2.1) hxStar hFγStar hk

/-! ### Section 4.4: Algorithm 3, Lemma 2, Corollary 2, Assumption 4, Theorem 9 -/

/-- Monotone safeguard `x̃_k = x_k 𝟙_{F_γ(x_k) ≤ F_γ(x₀)} + x₀ 𝟙_{F_γ(x_k) > F_γ(x₀)}` of
Algorithm 3 and Lemma 2. -/
noncomputable def alg2Monotone {n : ℕ} (Fγ : Euc n → ℝ) (x₀ x : Euc n) : Euc n :=
  if Fγ x ≤ Fγ x₀ then x else x₀

lemma alg2Monotone_le_left {n : ℕ} (Fγ : Euc n → ℝ) (x₀ x : Euc n) :
    Fγ (alg2Monotone Fγ x₀ x) ≤ Fγ x₀ := by
  unfold alg2Monotone; split_ifs with h <;> linarith

lemma alg2Monotone_le_right {n : ℕ} (Fγ : Euc n → ℝ) (x₀ x : Euc n) :
    Fγ (alg2Monotone Fγ x₀ x) ≤ Fγ x := by
  unfold alg2Monotone; split_ifs with h <;> linarith

@[simp]
lemma alg2Monotone_self {n : ℕ} (Fγ : Euc n → ℝ) (x₀ : Euc n) :
    alg2Monotone Fγ x₀ x₀ = x₀ := by
  simp [alg2Monotone]

/-- One deterministic epoch of Algorithm 3 (`α = 0`, `σ = 0`): run `K` steps of Algorithm 2 from
`x` along coordinate tape `t`, then apply the monotone safeguard `alg2Monotone`. -/
noncomputable def alg3DetEpoch {n N : ℕ} (P : BlockPartition n N) (Fγ : Euc n → ℝ)
    (L : Fin N → ℝ) (K : ℕ) (x : Euc n) (t : Fin K → Fin N) : Euc n :=
  alg2Monotone Fγ x (detIterate (alg2Step P Fγ L 0 0) ⟨x, x, 0⟩ K t).x

/-- Multi-epoch random trajectory `x̃_r(ω)` of Algorithm 3 with restart periods `K : ℕ → ℕ`. -/
noncomputable def alg3Iter {Ω : Type*} {n N : ℕ} (P : BlockPartition n N) (Fγ : Euc n → ℝ)
    (L : Fin N → ℝ) (K : ℕ → ℕ) (x₀ : Euc n) (idx : ℕ → ℕ → Ω → Fin N) : ℕ → Ω → Euc n :=
  epochIterate (alg3DetEpoch P Fγ L) K x₀ idx

lemma alg3Iter_step_le {Ω : Type*} {n N : ℕ} (P : BlockPartition n N) (Fγ : Euc n → ℝ)
    (L : Fin N → ℝ) (K : ℕ → ℕ) (x₀ : Euc n) (idx : ℕ → ℕ → Ω → Fin N) (r : ℕ) (ω : Ω) :
    Fγ (alg3Iter P Fγ L K x₀ idx (r + 1) ω) ≤ Fγ (alg3Iter P Fγ L K x₀ idx r ω) :=
  alg2Monotone_le_left Fγ _ _

/-- Pointwise monotonicity of Algorithm 3: `r ↦ F_γ(x̃_r(ω))` is antitone. -/
lemma alg3Iter_antitone {Ω : Type*} {n N : ℕ} (P : BlockPartition n N) (Fγ : Euc n → ℝ)
    (L : Fin N → ℝ) (K : ℕ → ℕ) (x₀ : Euc n) (idx : ℕ → ℕ → Ω → Fin N) (ω : Ω) :
    Antitone (fun r ↦ Fγ (alg3Iter P Fγ L K x₀ idx r ω)) :=
  antitone_nat_of_succ_le fun r ↦ alg3Iter_step_le P Fγ L K x₀ idx r ω

lemma alg3Iter_le_init {Ω : Type*} {n N : ℕ} (P : BlockPartition n N) (Fγ : Euc n → ℝ)
    (L : Fin N → ℝ) (K : ℕ → ℕ) (x₀ : Euc n) (idx : ℕ → ℕ → Ω → Fin N) (r : ℕ) (ω : Ω) :
    Fγ (alg3Iter P Fγ L K x₀ idx r ω) ≤ Fγ x₀ :=
  alg3Iter_antitone P Fγ L K x₀ idx ω (Nat.zero_le r)

lemma alg3Iter_mem_levelSet {Ω : Type*} {n N : ℕ} (P : BlockPartition n N) (Fγ : Euc n → ℝ)
    (L : Fin N → ℝ) (K : ℕ → ℕ) (x₀ : Euc n) (idx : ℕ → ℕ → Ω → Fin N) (r : ℕ) (ω : Ω) :
    alg3Iter P Fγ L K x₀ idx r ω ∈ levelSet Fγ x₀ :=
  alg3Iter_le_init P Fγ L K x₀ idx r ω

private lemma integrable_comp_alg3Iter {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ}
    {P : BlockPartition n N} {Fγ : Euc n → ℝ} {L : Fin N → ℝ} {K : ℕ → ℕ} {x₀ : Euc n}
    {μ : Measure Ω} {idx : ℕ → ℕ → Ω → Fin N} {prob : Fin N → ℝ}
    (hs : IsEpochCoordSampler μ idx prob) (g : Euc n → ℝ) (r : ℕ) :
    Integrable (fun ω ↦ g (alg3Iter P Fγ L K x₀ idx r ω)) μ :=
  integrable_comp_epochIterate hs (alg3DetEpoch P Fγ L) K x₀ g r

/-- Lemma 2 (`lem:cond`, `eq:7`): one-epoch decrease bound for Algorithm 2 with `α = 0`, `σ = 0`
and monotone safeguard under Assumptions 1 (`C = id`) and 3 (`HasSmoothQGrowthOn`). -/
theorem lemma_restart_cond {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ} [NeZero N]
    {P : BlockPartition n N} {F : Euc n → EReal} {FStar : ℝ} {Fγ : Euc n → ℝ}
    {FγStar γ : ℝ} {B : Euc n → Euc n} {D : ℝ} {L : Fin N → ℝ}
    {μ : Measure Ω} {idx : ℕ → Ω → Fin N} {XBar : Set (Euc n)} {κBar qBar : ℝ}
    {x₀ xBar₀ : Euc n} {k : ℕ}
    (hA : IsSmoothApprox P F FStar Fγ FγStar γ B id D L)
    (hs : IsCoordSampler μ idx (coordProb L 0))
    (hq : HasSmoothQGrowthOn P L F FStar Fγ XBar κBar qBar)
    (hx₀ : x₀ ∈ XBar)
    (hxBar₀ : IsEuclProj (erealMinimizers F) x₀ xBar₀)
    (hFxBar₀ : F xBar₀ = (FStar : EReal))
    (hk : 0 < k) :
    ∫ ω, (Fγ (alg2Monotone Fγ x₀ (alg2Iter P Fγ L 0 0 x₀ idx k ω).x) - FStar) ∂μ ≤
      (1 / (alg2A (N : ℝ) 0 k * κBar ^ (2 / qBar))) *
        (Fγ x₀ - FStar) ^ ((2 - qBar) / qBar) * (Fγ x₀ - FStar) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hS0 : weightSum L (0 / 2) = (N : ℝ) := by rw [zero_div, weightSum_zero]
  have hs' : IsCoordSampler μ idx (coordProb L (0 / 2)) := by rwa [zero_div]
  have hlyap := alg2_lyapunov hA.block_lip
    (isWeightedStrongConvex_zero_of_convexOn P L 0 hA.convex hA.block_lip.2.1)
    le_rfl (by rw [hS0]; positivity) hs' x₀ xBar₀ k
  rw [hS0, sub_zero] at hlyap
  have hB_pos : 0 < alg2B (N : ℝ) 0 k := alg2B_pos le_rfl (sq_pos_of_pos hN_pos) k
  have hν_nn : 0 ≤ ∫ ω, P.weightedNormSq L 1 ((alg2Iter P Fγ L 0 0 x₀ idx k ω).ν - xBar₀) ∂μ :=
    integral_nonneg fun ω ↦ P.weightedNormSq_nonneg hA.block_lip.1 1 _
  have hAk_pos : 0 < alg2A (N : ℝ) 0 k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact alg2A_succ_pos le_rfl (sq_pos_of_pos hN_pos) m
  have hFγ_xBar : Fγ xBar₀ ≤ FStar := by
    have hup := hA.upper_bound xBar₀; rw [id_eq, hFxBar₀] at hup
    exact EReal.coe_le_coe_iff.mp hup
  have h1 : ∫ ω, (Fγ (alg2Monotone Fγ x₀ (alg2Iter P Fγ L 0 0 x₀ idx k ω).x) - FStar) ∂μ ≤
      P.weightedNormSq L 1 (x₀ - xBar₀) / (2 * alg2A (N : ℝ) 0 k) := by
    have hmono := integral_mono
      (integrable_comp_alg2Iter hs (fun s ↦ Fγ (alg2Monotone Fγ x₀ s.x) - FStar) k)
      (integrable_comp_alg2Iter hs (fun s ↦ Fγ s.x - Fγ xBar₀) k)
      fun ω ↦ by linarith [alg2Monotone_le_right Fγ x₀ (alg2Iter P Fγ L 0 0 x₀ idx k ω).x]
    exact hmono.trans ((le_div_iff₀ (by linarith)).mpr (by nlinarith))
  have hκ : 0 < κBar := hq.1
  have hq_pos : 0 < qBar := by linarith [hq.2.1.1]
  have hgrowth := hq.2.2 x₀ hx₀ xBar₀ hxBar₀
  set d := P.weightedNorm L 1 (x₀ - xBar₀)
  set δ := Fγ x₀ - FStar
  have hd_nn : 0 ≤ d := P.weightedNorm_nonneg L 1 _
  have h2pow_pos : 0 < (2 : ℝ) ^ (qBar / 2) := Real.rpow_pos_of_pos zero_lt_two _
  have hδ_nn : 0 ≤ δ :=
    le_trans (mul_nonneg (div_nonneg hκ.le h2pow_pos.le) (Real.rpow_nonneg hd_nn _)) hgrowth
  have hd_q : d ^ qBar ≤ (2 : ℝ) ^ (qBar / 2) / κBar * δ := by
    have hmul := mul_le_mul_of_nonneg_left hgrowth (div_nonneg h2pow_pos.le hκ.le)
    have hcancel : (2 : ℝ) ^ (qBar / 2) / κBar * (κBar / (2 : ℝ) ^ (qBar / 2) * d ^ qBar) =
        d ^ qBar := by field_simp [hκ.ne', h2pow_pos.ne']
    linarith
  have hd_sq : P.weightedNormSq L 1 (x₀ - xBar₀) ≤ (2 / κBar ^ (2 / qBar)) * δ ^ (2 / qBar) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hd_nn qBar) hd_q
      (div_nonneg zero_le_two hq_pos.le)
    rw [← Real.rpow_mul hd_nn, mul_div_cancel₀ 2 hq_pos.ne', Real.rpow_two,
      P.weightedNorm_sq hA.block_lip.1, Real.mul_rpow (div_nonneg h2pow_pos.le hκ.le) hδ_nn,
      Real.div_rpow h2pow_pos.le hκ.le, ← Real.rpow_mul zero_le_two,
      show qBar / 2 * (2 / qBar) = 1 by field_simp [hq_pos.ne'], Real.rpow_one] at hpow
    exact hpow
  have hδ_factor : δ ^ (2 / qBar) = δ ^ ((2 - qBar) / qBar) * δ := by
    rcases eq_or_lt_of_le hδ_nn with h0 | hpos
    · rw [← h0, Real.zero_rpow (div_pos zero_lt_two hq_pos).ne', mul_zero]
    · calc δ ^ (2 / qBar)
          = δ ^ ((2 - qBar) / qBar + 1) := by congr 1; field_simp [hq_pos.ne']; ring
        _ = δ ^ ((2 - qBar) / qBar) * δ := by rw [Real.rpow_add hpos, Real.rpow_one]
  calc _ ≤ P.weightedNormSq L 1 (x₀ - xBar₀) / (2 * alg2A (N : ℝ) 0 k) := h1
    _ ≤ ((2 / κBar ^ (2 / qBar)) * δ ^ (2 / qBar)) / (2 * alg2A (N : ℝ) 0 k) :=
        div_le_div_of_nonneg_right hd_sq (by linarith)
    _ = _ := by
        rw [hδ_factor]
        have hκpow : 0 < κBar ^ (2 / qBar) := Real.rpow_pos_of_pos hκ _
        field_simp [hAk_pos.ne', hκpow.ne']

private lemma lemma_restart_cond_rate_of_bound {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ} [NeZero N]
    {P : BlockPartition n N} {F : Euc n → EReal} {FStar : ℝ} {Fγ : Euc n → ℝ}
    {FγStar γ : ℝ} {B : Euc n → Euc n} {D : ℝ} {L : Fin N → ℝ}
    {μ : Measure Ω} {idx : ℕ → Ω → Fin N} {XBar : Set (Euc n)} {κBar qBar αRate M : ℝ}
    {z zBar : Euc n} {k : ℕ}
    (hA : IsSmoothApprox P F FStar Fγ FγStar γ B id D L)
    (hs : IsCoordSampler μ idx (coordProb L 0))
    (hq : HasSmoothQGrowthOn P L F FStar Fγ XBar κBar qBar)
    (hz : z ∈ XBar)
    (hzBar : IsEuclProj (erealMinimizers F) z zBar)
    (hFzBar : F zBar = (FStar : EReal))
    (hM : Fγ z - FStar ≤ M) (hαRate : 0 < αRate)
    (hk_ge : Real.sqrt (4 * (N : ℝ) ^ 2 * M ^ ((2 - qBar) / qBar) /
        (κBar ^ (2 / qBar) * αRate)) ≤ (k : ℝ)) :
    ∫ ω, (Fγ (alg2Monotone Fγ z (alg2Iter P Fγ L 0 0 z idx k ω).x) - FStar) ∂μ ≤
      αRate * (Fγ z - FStar) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hκ : 0 < κBar := hq.1
  have hq_pos : 0 < qBar := by linarith [hq.2.1.1]
  have hexp_nn : 0 ≤ (2 - qBar) / qBar := div_nonneg (by linarith [hq.2.1.2]) hq_pos.le
  have hκpow : 0 < κBar ^ (2 / qBar) := Real.rpow_pos_of_pos hκ _
  have hδ_nn : 0 ≤ Fγ z - FStar :=
    le_trans (mul_nonneg (div_nonneg hκ.le (Real.rpow_nonneg zero_le_two _))
      (Real.rpow_nonneg (P.weightedNorm_nonneg L 1 _) _)) (hq.2.2 z hz zBar hzBar)
  have hM_nn : 0 ≤ M := hδ_nn.trans hM
  have hrad_nn : 0 ≤ 4 * (N : ℝ) ^ 2 * M ^ ((2 - qBar) / qBar) /
      (κBar ^ (2 / qBar) * αRate) :=
    div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hM_nn _)) (mul_pos hκpow hαRate).le
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.cast_zero] at hk_ge
    have hrad0 : 4 * (N : ℝ) ^ 2 * M ^ ((2 - qBar) / qBar) / (κBar ^ (2 / qBar) * αRate) = 0 := by
      have hsq := congrArg (· ^ 2) (le_antisymm hk_ge (Real.sqrt_nonneg _))
      simpa [Real.sq_sqrt hrad_nn] using hsq
    have hMpow0 : M ^ ((2 - qBar) / qBar) = 0 :=
      (mul_eq_zero.mp ((div_eq_zero_iff.mp hrad0).resolve_right
        (mul_pos hκpow hαRate).ne')).resolve_left (by positivity)
    have hM0 : M = 0 := by
      by_contra hMne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hM_nn (Ne.symm hMne)) _).ne' hMpow0
    have hδ0 : Fγ z - FStar = 0 := le_antisymm (by linarith) hδ_nn
    have hconst : (fun ω ↦ Fγ (alg2Monotone Fγ z (alg2Iter P Fγ L 0 0 z idx 0 ω).x) - FStar) =
        fun _ ↦ 0 := by ext ω; simp [alg2Iter, hδ0]
    rw [hconst, integral_zero, hδ0, mul_zero]
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hpart1 := lemma_restart_cond hA hs hq hz hzBar hFzBar hk_pos
    have hk_sq : 4 * (N : ℝ) ^ 2 * M ^ ((2 - qBar) / qBar) / (κBar ^ (2 / qBar) * αRate) ≤
        (k : ℝ) ^ 2 := by
      have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (4 * (N : ℝ) ^ 2 *
        M ^ ((2 - qBar) / qBar) / (κBar ^ (2 / qBar) * αRate))]) hk_ge
      rwa [Real.sq_sqrt hrad_nn] at hsq
    have hAk_pos : 0 < alg2A (N : ℝ) 0 k := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      exact alg2A_succ_pos le_rfl (sq_pos_of_pos hN_pos) m
    have hAk_ge : (Fγ z - FStar) ^ ((2 - qBar) / qBar) / (κBar ^ (2 / qBar) * αRate) ≤
        alg2A (N : ℝ) 0 k := by
      calc _ ≤ M ^ ((2 - qBar) / qBar) / (κBar ^ (2 / qBar) * αRate) :=
            div_le_div_of_nonneg_right (Real.rpow_le_rpow hδ_nn hM hexp_nn)
              (mul_pos hκpow hαRate).le
        _ = (4 * (N : ℝ) ^ 2 * M ^ ((2 - qBar) / qBar) / (κBar ^ (2 / qBar) * αRate)) /
              (4 * (N : ℝ) ^ 2) := by field_simp [hN_pos.ne', hκpow.ne', hαRate.ne']
        _ ≤ (k : ℝ) ^ 2 / (4 * (N : ℝ) ^ 2) := div_le_div_of_nonneg_right hk_sq (by positivity)
        _ ≤ alg2A (N : ℝ) 0 k := alg2A_ge hN_pos le_rfl (sq_pos_of_pos hN_pos) k
    have hcoeff : (1 / (alg2A (N : ℝ) 0 k * κBar ^ (2 / qBar))) *
        (Fγ z - FStar) ^ ((2 - qBar) / qBar) ≤ αRate := by
      have h1 := (div_le_iff₀ (mul_pos hκpow hαRate)).mp hAk_ge
      rw [one_div_mul_eq_div, div_le_iff₀ (mul_pos hAk_pos hκpow)]; linarith
    exact hpart1.trans (mul_le_mul_of_nonneg_right hcoeff hδ_nn)

/-- Lemma 2 (`lem:cond`, `eq:8`): geometric contraction `𝔼[F_γ(x̃_k) - F^*] ≤ α (F_γ(x₀) - F^*)`
whenever `k` meets the restart threshold. -/
theorem lemma_restart_cond_rate {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ} [NeZero N]
    {P : BlockPartition n N} {F : Euc n → EReal} {FStar : ℝ} {Fγ : Euc n → ℝ}
    {FγStar γ : ℝ} {B : Euc n → Euc n} {D : ℝ} {L : Fin N → ℝ}
    {μ : Measure Ω} {idx : ℕ → Ω → Fin N} {XBar : Set (Euc n)} {κBar qBar αRate : ℝ}
    {x₀ xBar₀ : Euc n} {k : ℕ}
    (hA : IsSmoothApprox P F FStar Fγ FγStar γ B id D L)
    (hs : IsCoordSampler μ idx (coordProb L 0))
    (hq : HasSmoothQGrowthOn P L F FStar Fγ XBar κBar qBar)
    (hx₀ : x₀ ∈ XBar)
    (hxBar₀ : IsEuclProj (erealMinimizers F) x₀ xBar₀)
    (hFxBar₀ : F xBar₀ = (FStar : EReal))
    (hFx₀ : F x₀ ≠ ⊤)
    (hαRate : αRate ∈ Set.Ioo (0 : ℝ) 1)
    (hk_ge : Real.sqrt (4 * (N : ℝ) ^ 2 * ((F x₀).toReal - FStar) ^ ((2 - qBar) / qBar) /
        (κBar ^ (2 / qBar) * αRate)) ≤ (k : ℝ)) :
    ∫ ω, (Fγ (alg2Monotone Fγ x₀ (alg2Iter P Fγ L 0 0 x₀ idx k ω).x) - FStar) ∂μ ≤
      αRate * (Fγ x₀ - FStar) := by
  have hFγ_le : Fγ x₀ ≤ (F x₀).toReal := by
    have hup := hA.upper_bound x₀
    rw [id_eq, ← EReal.coe_toReal hFx₀ (hA.ne_bot x₀)] at hup
    exact EReal.coe_le_coe_iff.mp hup
  exact lemma_restart_cond_rate_of_bound hA hs hq hx₀ hxBar₀ hFxBar₀ (by linarith) hαRate.1 hk_ge

/-- Fixed restart period `K(α)` from `eq:25`. -/
noncomputable def restartPeriod (N : ℕ) {n : ℕ} (F : Euc n → EReal) (x₀ : Euc n)
    (FStar κBar qBar αRate : ℝ) : ℕ :=
  Nat.ceil (Real.sqrt (4 * (N : ℝ) ^ 2 *
    ((F x₀).toReal - FStar) ^ ((2 - qBar) / qBar) / (κBar ^ (2 / qBar) * αRate)))

private lemma alg3Iter_expect_succ_le {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ}
    {P : BlockPartition n N} {FStar : ℝ} {Fγ : Euc n → ℝ} {L : Fin N → ℝ}
    {μ : Measure Ω} {idx : ℕ → ℕ → Ω → Fin N} {K : ℕ → ℕ} {x₀ : Euc n}
    (hs : IsEpochCoordSampler μ idx (coordProb L 0)) (r : ℕ) :
    ∫ ω, (Fγ (alg3Iter P Fγ L K x₀ idx (r + 1) ω) - FStar) ∂μ ≤
      ∫ ω, (Fγ (alg3Iter P Fγ L K x₀ idx r ω) - FStar) ∂μ :=
  integral_mono
    (integrable_comp_alg3Iter hs (fun z ↦ Fγ z - FStar) (r + 1))
    (integrable_comp_alg3Iter hs (fun z ↦ Fγ z - FStar) r)
    fun ω ↦ sub_le_sub_right (alg3Iter_step_le P Fγ L K x₀ idx r ω) FStar

private lemma alg3Iter_expect_succ_contract {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ} [NeZero N]
    {P : BlockPartition n N} {F : Euc n → EReal} {FStar : ℝ} {Fγ : Euc n → ℝ}
    {FγStar γ : ℝ} {B : Euc n → Euc n} {D : ℝ} {L : Fin N → ℝ}
    {μ : Measure Ω} {idx : ℕ → ℕ → Ω → Fin N} {XBar : Set (Euc n)} {κBar qBar αRate : ℝ}
    {K : ℕ → ℕ} {x₀ : Euc n}
    (hA : IsSmoothApprox P F FStar Fγ FγStar γ B id D L)
    (hs : IsEpochCoordSampler μ idx (coordProb L 0))
    (hq : HasSmoothQGrowthOn P L F FStar Fγ XBar κBar qBar)
    (hlevel : levelSet Fγ x₀ ⊆ XBar)
    (hproj : ∀ z ∈ levelSet Fγ x₀,
      ∃ xBar, IsEuclProj (erealMinimizers F) z xBar ∧ F xBar = (FStar : EReal))
    (hFx₀ : F x₀ ≠ ⊤) (hαRate : 0 < αRate)
    {r : ℕ} (hKr : restartPeriod N F x₀ FStar κBar qBar αRate ≤ K r) :
    ∫ ω, (Fγ (alg3Iter P Fγ L K x₀ idx (r + 1) ω) - FStar) ∂μ ≤
      αRate * ∫ ω, (Fγ (alg3Iter P Fγ L K x₀ idx r ω) - FStar) ∂μ := by
  have hFγ_le : Fγ x₀ ≤ (F x₀).toReal := by
    have hup := hA.upper_bound x₀
    rw [id_eq, ← EReal.coe_toReal hFx₀ (hA.ne_bot x₀)] at hup
    exact EReal.coe_le_coe_iff.mp hup
  have hk_ge : Real.sqrt (4 * (N : ℝ) ^ 2 * ((F x₀).toReal - FStar) ^ ((2 - qBar) / qBar) /
      (κBar ^ (2 / qBar) * αRate)) ≤ (K r : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hKr)
  rw [alg3Iter, integral_comp_epochIterate_succ hs (alg3DetEpoch P Fγ L) K x₀
    (fun z ↦ Fγ z - FStar) r]
  have hpt : ∀ ω,
      ∑ t : Fin (K r) → Fin N,
        (∏ j : Fin (K r), coordProb L 0 (t j)) *
          (Fγ (alg3DetEpoch P Fγ L (K r) (alg3Iter P Fγ L K x₀ idx r ω) t) - FStar) ≤
        αRate * (Fγ (alg3Iter P Fγ L K x₀ idx r ω) - FStar) := by
    intro ω
    set z := alg3Iter P Fγ L K x₀ idx r ω
    have hz_mem : z ∈ levelSet Fγ x₀ := alg3Iter_mem_levelSet P Fγ L K x₀ idx r ω
    rcases hproj z hz_mem with ⟨zBar, hzBar, hFzBar⟩
    have hsum_eq :
        ∑ t : Fin (K r) → Fin N,
          (∏ j : Fin (K r), coordProb L 0 (t j)) * (Fγ (alg3DetEpoch P Fγ L (K r) z t) - FStar) =
        ∫ ω', (Fγ (alg2Monotone Fγ z (alg2Iter P Fγ L 0 0 z (idx r) (K r) ω').x) - FStar) ∂μ :=
      (integral_comp_randIterate (hs.epochSampler r) (alg2Step P Fγ L 0 0) ⟨z, z, 0⟩
        (fun s ↦ Fγ (alg2Monotone Fγ z s.x) - FStar) (K r)).symm
    exact hsum_eq.le.trans (lemma_restart_cond_rate_of_bound hA (hs.epochSampler r) hq
      (hlevel hz_mem) hzBar hFzBar (by have : Fγ z ≤ Fγ x₀ := hz_mem; linarith) hαRate hk_ge)
  calc _ ≤ ∫ ω, αRate * (Fγ (alg3Iter P Fγ L K x₀ idx r ω) - FStar) ∂μ :=
        integral_mono
          (integrable_comp_alg3Iter hs (fun z ↦ ∑ t : Fin (K r) → Fin N,
            (∏ j : Fin (K r), coordProb L 0 (t j)) *
              (Fγ (alg3DetEpoch P Fγ L (K r) z t) - FStar)) r)
          (integrable_comp_alg3Iter hs (fun z ↦ αRate * (Fγ z - FStar)) r) hpt
    _ = _ := integral_const_mul _ _

/-- Corollary 2 (`cor:rest`, `eq:50` and `eq:37`): geometric convergence of Algorithm 3 under the
fixed restart period `K(α) = restartPeriod N F x₀ FStar κBar qBar αRate`. -/
theorem corollary_fixed_restart {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ} [NeZero N]
    {P : BlockPartition n N} {F : Euc n → EReal} {FStar : ℝ} {Fγ : Euc n → ℝ}
    {FγStar γ : ℝ} {B : Euc n → Euc n} {D : ℝ} {L : Fin N → ℝ}
    {μ : Measure Ω} {idx : ℕ → ℕ → Ω → Fin N} {XBar : Set (Euc n)} {κBar qBar αRate : ℝ}
    {x₀ : Euc n}
    (hA : IsSmoothApprox P F FStar Fγ FγStar γ B id D L)
    (hs : IsEpochCoordSampler μ idx (coordProb L 0))
    (hq : HasSmoothQGrowthOn P L F FStar Fγ XBar κBar qBar)
    (hlevel : levelSet Fγ x₀ ⊆ XBar)
    (hproj : ∀ z ∈ levelSet Fγ x₀,
      ∃ xBar, IsEuclProj (erealMinimizers F) z xBar ∧ F xBar = (FStar : EReal))
    (hFx₀ : F x₀ ≠ ⊤)
    (hαRate : αRate ∈ Set.Ioo (0 : ℝ) 1) (r : ℕ) :
    let K : ℕ → ℕ := fun _ ↦ restartPeriod N F x₀ FStar κBar qBar αRate
    (∫ ω, (Fγ (alg3Iter P Fγ L K x₀ idx r ω) - FStar) ∂μ ≤ αRate ^ r * (Fγ x₀ - FStar)) ∧
    (∫ ω, ((F (B (alg3Iter P Fγ L K x₀ idx r ω))).toReal - FStar) ∂μ ≤
      αRate ^ r * (Fγ x₀ - FStar) + γ * D) := by
  have := hs.isProb
  intro K
  have hsmooth : ∀ m : ℕ,
      ∫ ω, (Fγ (alg3Iter P Fγ L K x₀ idx m ω) - FStar) ∂μ ≤ αRate ^ m * (Fγ x₀ - FStar) := by
    intro m
    induction m with
    | zero =>
      simp only [alg3Iter, epochIterate_zero, pow_zero, one_mul, integral_const_prob, le_refl]
    | succ m ih =>
      calc _ ≤ αRate * ∫ ω, (Fγ (alg3Iter P Fγ L K x₀ idx m ω) - FStar) ∂μ :=
            alg3Iter_expect_succ_contract hA hs hq hlevel hproj hFx₀ hαRate.1 (K := K) le_rfl
        _ ≤ αRate * (αRate ^ m * (Fγ x₀ - FStar)) := mul_le_mul_of_nonneg_left ih hαRate.1.le
        _ = αRate ^ (m + 1) * (Fγ x₀ - FStar) := by ring
  refine ⟨hsmooth r, ?_⟩
  have hmono := integral_toReal_B_sub_le hA
    (integrable_comp_alg3Iter (P := P) (Fγ := Fγ) (L := L) (K := K) (x₀ := x₀) hs
      (fun z ↦ (F (B z)).toReal - FStar) r)
    (integrable_comp_alg3Iter (P := P) (Fγ := Fγ) (L := L) (K := K) (x₀ := x₀) hs
      (fun z ↦ Fγ z - FStar) r)
  linarith [hsmooth r]

/-- Assumption 4 (`assum`): adaptive doubling restart schedule `K : ℕ → ℕ` with base period
`K₀ > 0`. -/
structure IsDoublingSchedule (K : ℕ → ℕ) (K₀ : ℕ) : Prop where
  /-- Base restart period is positive. -/
  K₀_pos : 0 < K₀
  /-- At index `2^j - 1`, the restart period equals `2^j * K₀`. -/
  at_pow_sub_one : ∀ j : ℕ, K (2 ^ j - 1) = 2 ^ j * K₀
  /-- Among the first `2^J - 1` epochs, exactly `2^(J - 1 - j)` epochs have period `2^j * K₀`. -/
  card_eq : ∀ J j : ℕ, j < J →
    ((Finset.range (2 ^ J - 1)).filter (fun r ↦ K r = 2 ^ j * K₀)).card = 2 ^ (J - 1 - j)

/-- Existence of a doubling restart schedule for every `K₀ > 0`, realized by the explicit 2-adic
ruler schedule `K r = 2 ^ ((r + 1).factorization 2) * K₀`. -/
theorem exists_isDoublingSchedule (K₀ : ℕ) (hK₀ : 0 < K₀) :
    ∃ K : ℕ → ℕ, IsDoublingSchedule K K₀ := by
  refine ⟨fun r ↦ 2 ^ ((r + 1).factorization 2) * K₀, ⟨hK₀, fun j ↦ ?_, fun J j hj ↦ ?_⟩⟩
  · rw [Nat.sub_add_cancel Nat.one_le_two_pow, Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_same]
  · have hbij : ((Finset.range (2 ^ J - 1)).filter
        (fun r ↦ 2 ^ ((r + 1).factorization 2) * K₀ = 2 ^ j * K₀)).card =
        (Finset.range (2 ^ (J - 1 - j))).card := by
      symm
      refine Finset.card_bij (fun q _ ↦ 2 ^ j * (2 * q + 1) - 1) ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_range] at hq
        have hmul_pos : 1 ≤ 2 ^ j * (2 * q + 1) := Nat.mul_pos (by positivity) (by omega)
        have hlt_odd : 2 * q + 1 < 2 ^ (J - j) := by
          rw [show J - j = (J - 1 - j) + 1 by omega, pow_succ']; omega
        have hlt_pow : 2 ^ j * (2 * q + 1) < 2 ^ J :=
          (Nat.mul_lt_mul_of_pos_left hlt_odd (by positivity)).trans_eq
            (by rw [← pow_add, Nat.add_sub_cancel' hj.le])
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rw [Nat.sub_add_cancel hmul_pos, Nat.factorization_mul (by positivity) (by omega),
          Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by omega), add_zero]
      · intro q₁ _ q₂ _ heq
        have h1 : 1 ≤ 2 ^ j * (2 * q₁ + 1) := Nat.mul_pos (by positivity) (by omega)
        have h2 : 1 ≤ 2 ^ j * (2 * q₂ + 1) := Nat.mul_pos (by positivity) (by omega)
        have hodd := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ j) (by omega :
          2 ^ j * (2 * q₁ + 1) = 2 ^ j * (2 * q₂ + 1))
        omega
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr
        have hv : (r + 1).factorization 2 = j := Nat.pow_right_injective (by omega : 1 < 2)
          (Nat.eq_of_mul_eq_mul_right hK₀ hr.2)
        rcases (hv ▸ Nat.ordProj_dvd (r + 1) 2 : 2 ^ j ∣ r + 1) with ⟨u, hu⟩
        have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hu; omega
        have hu_odd : ¬ (2 ∣ u) := fun h2 ↦ by
          have hfu := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hu_ne).mp h2
          have hsum : (r + 1).factorization 2 = j + u.factorization 2 := by
            rw [hu, Nat.factorization_mul (by positivity) hu_ne, Finsupp.add_apply,
              Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
          omega
        have hu_lt : u < 2 ^ (J - j) := by
          have h1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
          refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ j) ?_
          rw [← hu, ← pow_add, Nat.add_sub_cancel' hj.le]; omega
        have hq_lt : u / 2 < 2 ^ (J - 1 - j) := by
          rw [show J - j = (J - 1 - j) + 1 by omega, pow_succ'] at hu_lt; omega
        exact ⟨u / 2, Finset.mem_range.mpr hq_lt, by
          have hmod : u = 2 * (u / 2) + 1 := by omega
          rw [← hmod, ← hu]; omega⟩
    rwa [Finset.card_range] at hbij

private lemma sum_pow_two_range (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']; have := @Nat.one_le_two_pow n; omega

private lemma IsDoublingSchedule.pairwiseDisjoint {K : ℕ → ℕ} {K₀ : ℕ}
    (hK : IsDoublingSchedule K K₀) (J : ℕ) (s : Finset ℕ) :
    (s : Set ℕ).PairwiseDisjoint
      (fun j ↦ (Finset.range (2 ^ J - 1)).filter (fun r ↦ K r = 2 ^ j * K₀)) := by
  intro j₁ _ j₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro r hr₁ hr₂
  have heq : 2 ^ j₁ * K₀ = 2 ^ j₂ * K₀ :=
    (Finset.mem_filter.mp hr₁).2.symm.trans (Finset.mem_filter.mp hr₂).2
  exact hne (Nat.pow_right_injective (by omega : 1 < 2)
    (Nat.eq_of_mul_eq_mul_right hK.K₀_pos heq))

private lemma IsDoublingSchedule.range_eq_biUnion {K : ℕ → ℕ} {K₀ : ℕ}
    (hK : IsDoublingSchedule K K₀) (J : ℕ) :
    Finset.range (2 ^ J - 1) =
      (Finset.range J).biUnion
        (fun j ↦ (Finset.range (2 ^ J - 1)).filter (fun r ↦ K r = 2 ^ j * K₀)) := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro r hr
    rcases Finset.mem_biUnion.mp hr with ⟨_, _, hr'⟩
    exact (Finset.mem_filter.mp hr').1
  · rw [Finset.card_biUnion (hK.pairwiseDisjoint J _)]
    have hsum := Finset.sum_congr rfl fun j hj ↦ hK.card_eq J j (Finset.mem_range.mp hj)
    rw [hsum, Finset.sum_range_reflect (fun i ↦ 2 ^ i) J, sum_pow_two_range, Finset.card_range]

/-- Lower bound on the count of epochs `r < 2^J` with `K r ≥ 2^{jStar} * K₀` under Assumption 4. -/
theorem IsDoublingSchedule.card_ge {K : ℕ → ℕ} {K₀ : ℕ}
    (hK : IsDoublingSchedule K K₀) {J jStar : ℕ} (hj : jStar ≤ J) :
    2 ^ (J - jStar) ≤
      ((Finset.range (2 ^ J)).filter (fun r ↦ 2 ^ jStar * K₀ ≤ K r)).card := by
  have h1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  have hrange : Finset.range (2 ^ J) = insert (2 ^ J - 1) (Finset.range (2 ^ J - 1)) := by
    conv_lhs => rw [show 2 ^ J = (2 ^ J - 1) + 1 by omega, Finset.range_add_one]
  have hlast : 2 ^ jStar * K₀ ≤ K (2 ^ J - 1) := by
    rw [hK.at_pow_sub_one J]
    exact Nat.mul_le_mul_right K₀ (Nat.pow_le_pow_right (by omega) hj)
  rw [hrange, Finset.filter_insert]
  simp only [hlast, ↓reduceIte]
  rw [Finset.card_insert_of_notMem (by simp)]
  have hsub : (Finset.Ico jStar J).biUnion
      (fun j ↦ (Finset.range (2 ^ J - 1)).filter (fun r ↦ K r = 2 ^ j * K₀)) ⊆
      (Finset.range (2 ^ J - 1)).filter (fun r ↦ 2 ^ jStar * K₀ ≤ K r) := by
    intro r hr
    rcases Finset.mem_biUnion.mp hr with ⟨j, hjIco, hr'⟩
    rw [Finset.mem_filter] at hr' ⊢
    exact ⟨hr'.1, hr'.2 ▸ Nat.mul_le_mul_right K₀
      (Nat.pow_le_pow_right (by omega) (Finset.mem_Ico.mp hjIco).1)⟩
  have hcard : ((Finset.Ico jStar J).biUnion
      (fun j ↦ (Finset.range (2 ^ J - 1)).filter (fun r ↦ K r = 2 ^ j * K₀))).card =
      2 ^ (J - jStar) - 1 := by
    rw [Finset.card_biUnion (hK.pairwiseDisjoint J _),
      Finset.sum_congr rfl fun j hjIco ↦ hK.card_eq J j (Finset.mem_Ico.mp hjIco).2]
    have hshift : ∑ j ∈ Finset.Ico jStar J, 2 ^ (J - 1 - j) =
        ∑ i ∈ Finset.range (J - jStar), 2 ^ i :=
      Finset.sum_bij (fun j _ ↦ J - 1 - j)
        (fun j hjIco ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hjIco; omega))
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by
          have := Finset.mem_Ico.mp hj₁; have := Finset.mem_Ico.mp hj₂; omega)
        (fun i hi ↦ ⟨J - 1 - i, Finset.mem_Ico.mpr
          ⟨by have := Finset.mem_range.mp hi; omega, by have := Finset.mem_range.mp hi; omega⟩,
          by have := Finset.mem_range.mp hi; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hshift, sum_pow_two_range]
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  have := @Nat.one_le_two_pow (J - jStar)
  omega

/-- Exact total iteration count `∑_{r=0}^{2^J - 1} K_r = (J + 2) 2^{J-1} K₀` for `J ≥ 1`. -/
theorem IsDoublingSchedule.sum_range_pow {K : ℕ → ℕ} {K₀ : ℕ}
    (hK : IsDoublingSchedule K K₀) {J : ℕ} (hJ : 1 ≤ J) :
    ∑ r ∈ Finset.range (2 ^ J), K r = (J + 2) * 2 ^ (J - 1) * K₀ := by
  have h1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  have hrange : Finset.range (2 ^ J) = insert (2 ^ J - 1) (Finset.range (2 ^ J - 1)) := by
    conv_lhs => rw [show 2 ^ J = (2 ^ J - 1) + 1 by omega, Finset.range_add_one]
  rw [hrange, Finset.sum_insert (by simp), hK.at_pow_sub_one J, hK.range_eq_biUnion J,
    Finset.sum_biUnion (hK.pairwiseDisjoint J _)]
  have hterm : ∀ j ∈ Finset.range J,
      ∑ r ∈ (Finset.range (2 ^ J - 1)).filter (fun r ↦ K r = 2 ^ j * K₀), K r =
        2 ^ (J - 1) * K₀ := fun j hj ↦ by
    have hj' : j < J := Finset.mem_range.mp hj
    rw [Finset.sum_congr rfl (fun r hr ↦ (Finset.mem_filter.mp hr).2),
      Finset.sum_const, smul_eq_mul, hK.card_eq J j hj', ← mul_assoc, ← pow_add,
      show J - 1 - j + j = J - 1 by omega]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul,
    show 2 ^ J = 2 * 2 ^ (J - 1) by conv_lhs => rw [show J = (J - 1) + 1 by omega, pow_succ']]
  ring

/-- Real-valued total iteration count valid for all `J : ℕ` (including `J = 0`). -/
lemma IsDoublingSchedule.sum_range_pow_real {K : ℕ → ℕ} {K₀ : ℕ}
    (hK : IsDoublingSchedule K K₀) (J : ℕ) :
    ∑ r ∈ Finset.range (2 ^ J), (K r : ℝ) =
      ((J : ℝ) + 2) * (2 : ℝ) ^ ((J : ℝ) - 1) * (K₀ : ℝ) := by
  cases J with
  | zero =>
    have hK0 : K 0 = K₀ := by simpa using hK.at_pow_sub_one 0
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, hK0, Nat.cast_zero, zero_add,
      zero_sub]
    rw [Real.rpow_neg zero_le_two, Real.rpow_one]; ring
  | succ J' =>
    rw [← Nat.cast_sum, hK.sum_range_pow (Nat.succ_le_succ (Nat.zero_le J'))]
    push_cast
    rw [show ((J' : ℝ) + 1) - 1 = (J' : ℝ) by ring, Real.rpow_natCast]

/-- Theorem 9 (`theo:rest`, repaired at iterate `x̃_{2^J}`): expected accuracy and total
iteration complexity of Algorithm 3 under the adaptive doubling schedule (Assumption 4). -/
theorem theorem_restarted_doubling {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ} [NeZero N]
    {P : BlockPartition n N} {F : Euc n → EReal} {FStar : ℝ} {Fγ : Euc n → ℝ}
    {FγStar γ : ℝ} {B : Euc n → Euc n} {D : ℝ} {L : Fin N → ℝ}
    {μ : Measure Ω} {idx : ℕ → ℕ → Ω → Fin N} {XBar : Set (Euc n)} {κBar qBar εBar : ℝ}
    {K : ℕ → ℕ} {K₀ : ℕ} {x₀ : Euc n}
    (hA : IsSmoothApprox P F FStar Fγ FγStar γ B id D L)
    (hs : IsEpochCoordSampler μ idx (coordProb L 0))
    (hq : HasSmoothQGrowthOn P L F FStar Fγ XBar κBar qBar)
    (hlevel : levelSet Fγ x₀ ⊆ XBar)
    (hproj : ∀ z ∈ levelSet Fγ x₀,
      ∃ xBar, IsEuclProj (erealMinimizers F) z xBar ∧ F xBar = (FStar : EReal))
    (hFx₀ : F x₀ ≠ ⊤)
    (hK : IsDoublingSchedule K K₀)
    (hε : 0 < εBar)
    (hlog : 1 < Real.log ((Fγ x₀ - FStar) / εBar)) :
    let δ₀ := Fγ x₀ - FStar
    let KStar := restartPeriod N F x₀ FStar κBar qBar (Real.exp (-2))
    let J := Nat.ceil (max (Real.logb 2 ((KStar : ℝ) / (K₀ : ℝ))) 0) +
      Nat.ceil (Real.logb 2 (Real.log (δ₀ / εBar) / 2))
    (∫ ω, (Fγ (alg3Iter P Fγ L K x₀ idx (2 ^ J) ω) - FStar) ∂μ ≤ εBar) ∧
    (∫ ω, ((F (B (alg3Iter P Fγ L K x₀ idx (2 ^ J) ω))).toReal - FStar) ∂μ ≤ εBar + γ * D) ∧
    (∑ r ∈ Finset.range (2 ^ J), (K r : ℝ)) ≤
      ((Nat.ceil (max (Real.logb 2 ((KStar : ℝ) / (K₀ : ℝ))) 0) : ℝ) +
        (Nat.ceil (Real.logb 2 (Real.log (δ₀ / εBar))) : ℝ) + 1) *
        Real.log (δ₀ / εBar) * max (KStar : ℝ) (K₀ : ℝ) := by
  have := hs.isProb
  intro δ₀ KStar J
  set jStar := Nat.ceil (max (Real.logb 2 ((KStar : ℝ) / (K₀ : ℝ))) 0)
  set logVal := Real.log (δ₀ / εBar)
  set m := Nat.ceil (Real.logb 2 (logVal / 2))
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK.K₀_pos
  have hδ₀_nn : 0 ≤ δ₀ := by
    have hx₀_mem : x₀ ∈ levelSet Fγ x₀ := show Fγ x₀ ≤ Fγ x₀ from le_rfl
    rcases hproj x₀ hx₀_mem with ⟨xBar₀, hxBar₀, _⟩
    exact le_trans (mul_nonneg (div_nonneg hq.1.le (Real.rpow_nonneg zero_le_two _))
      (Real.rpow_nonneg (P.weightedNorm_nonneg L 1 _) _))
      (hq.2.2 x₀ (hlevel hx₀_mem) xBar₀ hxBar₀)
  have hδ₀_pos : 0 < δ₀ := by
    by_contra hle
    have h0 : δ₀ = 0 := le_antisymm (not_lt.mp hle) hδ₀_nn
    have hlog0 : logVal = 0 := by dsimp only [logVal]; rw [h0, zero_div, Real.log_zero]
    linarith
  have hcontract_count : ∀ t : ℕ,
      ∫ ω, (Fγ (alg3Iter P Fγ L K x₀ idx t ω) - FStar) ∂μ ≤
        Real.exp (-2) ^ (((Finset.range t).filter (fun r ↦ KStar ≤ K r)).card) * δ₀ := by
    intro t
    induction t with
    | zero =>
      simp only [alg3Iter, epochIterate_zero, Finset.range_zero, Finset.filter_empty,
        Finset.card_empty, pow_zero, one_mul, integral_const_prob]
      exact le_rfl
    | succ t ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hKt : KStar ≤ K t
      · simp only [hKt, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp)]
        calc _ ≤ Real.exp (-2) * ∫ ω, (Fγ (alg3Iter P Fγ L K x₀ idx t ω) - FStar) ∂μ :=
              alg3Iter_expect_succ_contract hA hs hq hlevel hproj hFx₀ (Real.exp_pos (-2)) hKt
          _ ≤ Real.exp (-2) * (Real.exp (-2) ^
                (((Finset.range t).filter (fun r ↦ KStar ≤ K r)).card) * δ₀) :=
              mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
          _ = _ := by ring
      · simp only [hKt, ↓reduceIte]
        exact (alg3Iter_expect_succ_le hs t).trans ih
  have hKStar_le : KStar ≤ 2 ^ jStar * K₀ := by
    by_cases hKStar0 : KStar = 0
    · rw [hKStar0]; exact Nat.zero_le _
    · have hKStar_pos : (0 : ℝ) < (KStar : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hKStar0)
      have hpow_ge : (KStar : ℝ) / (K₀ : ℝ) ≤ (2 : ℝ) ^ jStar := by
        rw [← Real.rpow_natCast]
        calc _ = (2 : ℝ) ^ (Real.logb 2 ((KStar : ℝ) / (K₀ : ℝ))) :=
              (Real.rpow_logb zero_lt_two (by norm_num) (div_pos hKStar_pos hK₀_pos)).symm
          _ ≤ (2 : ℝ) ^ (jStar : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two
              ((le_max_left _ _).trans (Nat.le_ceil _))
      have hreal : (KStar : ℝ) ≤ (2 ^ jStar * K₀ : ℕ) := by
        push_cast; exact (div_le_iff₀ hK₀_pos).mp hpow_ge
      exact Nat.cast_le.mp hreal
  have hcount_ge : 2 ^ m ≤ ((Finset.range (2 ^ J)).filter (fun r ↦ KStar ≤ K r)).card := by
    have hsub : (Finset.range (2 ^ J)).filter (fun r ↦ 2 ^ jStar * K₀ ≤ K r) ⊆
        (Finset.range (2 ^ J)).filter (fun r ↦ KStar ≤ K r) := fun r hr ↦ by
      rw [Finset.mem_filter] at hr ⊢; exact ⟨hr.1, hKStar_le.trans hr.2⟩
    have hcard := (hK.card_ge (Nat.le_add_right jStar m)).trans (Finset.card_le_card hsub)
    rwa [Nat.add_sub_cancel_left jStar m] at hcard
  have h2m_ge : logVal / 2 ≤ (2 : ℝ) ^ m := by
    rw [← Real.rpow_natCast]
    calc _ = (2 : ℝ) ^ (Real.logb 2 (logVal / 2)) :=
          (Real.rpow_logb zero_lt_two (by norm_num) (by linarith)).symm
      _ ≤ (2 : ℝ) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
  have hconc1 : ∫ ω, (Fγ (alg3Iter P Fγ L K x₀ idx (2 ^ J) ω) - FStar) ∂μ ≤ εBar := by
    set c := ((Finset.range (2 ^ J)).filter (fun r ↦ KStar ≤ K r)).card
    have hc_ge : logVal ≤ 2 * (c : ℝ) := by
      have : (2 : ℝ) ^ m ≤ (c : ℝ) := by exact_mod_cast hcount_ge
      linarith
    have hexp_le : Real.exp (-2) ^ c ≤ Real.exp (-logVal) := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by linarith)
    calc _ ≤ Real.exp (-2) ^ c * δ₀ := hcontract_count (2 ^ J)
      _ ≤ Real.exp (-logVal) * δ₀ := mul_le_mul_of_nonneg_right hexp_le hδ₀_pos.le
      _ = (δ₀ / εBar)⁻¹ * δ₀ := by rw [Real.exp_neg, Real.exp_log (div_pos hδ₀_pos hε)]
      _ = εBar := by field_simp [hδ₀_pos.ne', hε.ne']
  have hconc2 : ∫ ω, ((F (B (alg3Iter P Fγ L K x₀ idx (2 ^ J) ω))).toReal - FStar) ∂μ ≤
      εBar + γ * D := by
    have hmono := integral_toReal_B_sub_le hA
      (integrable_comp_alg3Iter (P := P) (Fγ := Fγ) (L := L) (K := K) (x₀ := x₀) hs
        (fun z ↦ (F (B z)).toReal - FStar) (2 ^ J))
      (integrable_comp_alg3Iter (P := P) (Fγ := Fγ) (L := L) (K := K) (x₀ := x₀) hs
        (fun z ↦ Fγ z - FStar) (2 ^ J))
    linarith
  have hconc3 : ∑ r ∈ Finset.range (2 ^ J), (K r : ℝ) ≤
      ((jStar : ℝ) + (Nat.ceil (Real.logb 2 logVal) : ℝ) + 1) *
        logVal * max (KStar : ℝ) (K₀ : ℝ) := by
    rw [hK.sum_range_pow_real J]
    have hJ_cast : (J : ℝ) = (jStar : ℝ) + (m : ℝ) := Nat.cast_add jStar m
    have hpow_split : (2 : ℝ) ^ ((J : ℝ) - 1) =
        (2 : ℝ) ^ ((m : ℝ) - 1) * (2 : ℝ) ^ (jStar : ℝ) := by
      rw [← Real.rpow_add zero_lt_two, hJ_cast]; congr 1; ring
    have hlogb_sub : Real.logb 2 (logVal / 2) = Real.logb 2 logVal - 1 := by
      rw [Real.logb_div (by linarith) two_ne_zero, Real.logb_self_eq_one one_lt_two]
    have hm_and_pow : (m : ℝ) + 1 = (Nat.ceil (Real.logb 2 logVal) : ℝ) ∧
        (2 : ℝ) ^ ((m : ℝ) - 1) ≤ logVal / 2 := by
      by_cases hL2 : 2 ≤ logVal
      · have hx_nn : 0 ≤ Real.logb 2 (logVal / 2) := Real.logb_nonneg one_lt_two (by linarith)
        have hceil_eq : Nat.ceil (Real.logb 2 logVal) = m + 1 := by
          rw [show Real.logb 2 logVal = Real.logb 2 (logVal / 2) + 1 by linarith,
            Nat.ceil_add_one hx_nn]
        have hm_lt : (m : ℝ) < Real.logb 2 (logVal / 2) + 1 := Nat.ceil_lt_add_one hx_nn
        refine ⟨by rw [hceil_eq]; push_cast; ring, ?_⟩
        calc (2 : ℝ) ^ ((m : ℝ) - 1)
            ≤ (2 : ℝ) ^ (Real.logb 2 (logVal / 2)) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ = logVal / 2 := Real.rpow_logb zero_lt_two (by norm_num) (by linarith)
      · have hL2' : logVal < 2 := not_le.mp hL2
        have hm0 : m = 0 :=
          Nat.ceil_eq_zero.mpr (Real.logb_nonpos one_lt_two (by linarith) (by linarith))
        have hlogb_pos : 0 < Real.logb 2 logVal := Real.logb_pos one_lt_two hlog
        have hceil1 : Nat.ceil (Real.logb 2 logVal) = 1 := by
          have h1 : 1 ≤ Nat.ceil (Real.logb 2 logVal) := Nat.one_le_iff_ne_zero.mpr
            (fun h0 ↦ not_le.mpr hlogb_pos (Nat.ceil_eq_zero.mp h0))
          have hlb_le1 : Real.logb 2 logVal ≤ 1 := by
            have hneg := Real.logb_nonpos one_lt_two (by linarith : 0 ≤ logVal / 2)
              (by linarith : logVal / 2 ≤ 1)
            linarith
          have h2 : Nat.ceil (Real.logb 2 logVal) ≤ 1 := Nat.ceil_le.mpr (by simpa using hlb_le1)
          omega
        refine ⟨by rw [hm0, hceil1]; norm_num, ?_⟩
        rw [hm0, Nat.cast_zero, zero_sub, Real.rpow_neg zero_le_two, Real.rpow_one]; linarith
    have hjStar_bound : (2 : ℝ) ^ (jStar : ℝ) * (K₀ : ℝ) ≤ 2 * max (KStar : ℝ) (K₀ : ℝ) := by
      by_cases hKlt : (K₀ : ℝ) < (KStar : ℝ)
      · have hlb_pos : 0 < Real.logb 2 ((KStar : ℝ) / (K₀ : ℝ)) :=
          Real.logb_pos one_lt_two ((one_lt_div hK₀_pos).mpr hKlt)
        have hj_lt : (jStar : ℝ) < Real.logb 2 ((KStar : ℝ) / (K₀ : ℝ)) + 1 := by
          dsimp only [jStar]; rw [max_eq_left hlb_pos.le]; exact Nat.ceil_lt_add_one hlb_pos.le
        have h2j : (2 : ℝ) ^ (jStar : ℝ) ≤ 2 * ((KStar : ℝ) / (K₀ : ℝ)) := by
          calc (2 : ℝ) ^ (jStar : ℝ)
              ≤ (2 : ℝ) ^ (Real.logb 2 ((KStar : ℝ) / (K₀ : ℝ)) + 1) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two hj_lt.le
            _ = (2 : ℝ) ^ (Real.logb 2 ((KStar : ℝ) / (K₀ : ℝ))) * (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_add zero_lt_two _ _
            _ = 2 * ((KStar : ℝ) / (K₀ : ℝ)) := by
                rw [Real.rpow_logb zero_lt_two (by norm_num)
                  (div_pos (hK₀_pos.trans hKlt) hK₀_pos), Real.rpow_one]; ring
        have hmul := mul_le_mul_of_nonneg_right h2j hK₀_pos.le
        rw [show 2 * ((KStar : ℝ) / (K₀ : ℝ)) * (K₀ : ℝ) = 2 * (KStar : ℝ) by
          field_simp [hK₀_pos.ne']] at hmul
        rwa [max_eq_left hKlt.le]
      · have hle : (KStar : ℝ) ≤ (K₀ : ℝ) := not_lt.mp hKlt
        have hlb_le0 : Real.logb 2 ((KStar : ℝ) / (K₀ : ℝ)) ≤ 0 := by
          by_cases hK0 : KStar = 0
          · simp [hK0]
          · exact Real.logb_nonpos one_lt_two (div_nonneg (Nat.cast_nonneg _) hK₀_pos.le)
              ((div_le_one hK₀_pos).mpr hle)
        have hj0 : jStar = 0 := by dsimp only [jStar]; rw [max_eq_right hlb_le0, Nat.ceil_zero]
        rw [hj0, Nat.cast_zero, Real.rpow_zero, one_mul, max_eq_right hle]; linarith
    calc ((J : ℝ) + 2) * (2 : ℝ) ^ ((J : ℝ) - 1) * (K₀ : ℝ)
        = ((jStar : ℝ) + (m : ℝ) + 2) *
            ((2 : ℝ) ^ ((m : ℝ) - 1) * ((2 : ℝ) ^ (jStar : ℝ) * (K₀ : ℝ))) := by
          rw [hpow_split, hJ_cast]; ring
      _ ≤ ((jStar : ℝ) + (m : ℝ) + 2) * ((logVal / 2) * (2 * max (KStar : ℝ) (K₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hm_and_pow.2 hjStar_bound
              (mul_nonneg (Real.rpow_nonneg zero_le_two _) hK₀_pos.le) (by linarith))
            (by positivity)
      _ = ((jStar : ℝ) + (Nat.ceil (Real.logb 2 logVal) : ℝ) + 1) *
            logVal * max (KStar : ℝ) (K₀ : ℝ) := by rw [← hm_and_pow.1]; ring
  exact ⟨hconc1, hconc2, hconc3⟩

end Papers.arxiv_2401_04640
