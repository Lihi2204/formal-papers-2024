module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstić, Tamer Başar, "Sliding-Mode Nash Equilibrium Seeking for a
   Quadratic Duopoly Game", arXiv:2405.15762, https://arxiv.org/abs/2405.15762. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15762.NonAverageAnalysis
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# One-Period Moving-Average Sliding-Mode NES: Definitions and Global Existence

This module defines the one-period moving-average pseudogradient estimate
`Ḡ(t) = (1 / T) ∫_{t-T}^t Ĝ(s, θ* + θ̃(max 0 s)) ds` and its Filippov differential inclusion
`θ̃'(t) ∈ K Sgn(Ḡ(t))`, establishes uniform local Lipschitz estimates for `Ĝ`, and proves global
Filippov solution existence from every initial condition `θ̃₀` via explicit Euler polygons,
Arzelà–Ascoli compactness, and Marchaud convex slope averaging.

## Main declarations

- `Papers.arxiv_2405_15762.movingAvgPseudoGrad`: one-period moving-average pseudogradient
  estimate with constant pre-initial history on `[-T, 0]`.
- `Papers.arxiv_2405_15762.IsMovingAvgSol`: Filippov solution predicate `θ̃' ∈ K Sgn(Ḡ(t))`.
- `Papers.arxiv_2405_15762.continuousOn_pseudoGradEst_comp`,
  `Papers.arxiv_2405_15762.abs_pseudoGradEst_sub_le`: continuity and explicit local Lipschitz
  bounds for the demodulated pseudogradient estimate.
- `Papers.arxiv_2405_15762.exists_isMovingAvgSol`: global Filippov solution existence from every
  initial error `θ̃₀` for every averaging window `T > 0`.

## Source correspondence

- `VSS_2024_SMC-NES_v10.tex`:
  - Discrepancy 3 moving-average sliding-mode repair (well-posedness and global Filippov existence):
    `movingAvgPseudoGrad`, `IsMovingAvgSol`, `exists_isMovingAvgSol`.
-/

namespace Papers.arxiv_2405_15762

public section

open Filter MeasureTheory intervalIntegral Set
open scoped InnerProductSpace NNReal Topology

/-! ## 1. Moving-Average Estimate and Filippov Solution Predicate -/

/-- One-period moving-average pseudogradient estimate `Ḡ(t) = (1/T) ∫_{t-T}^t Ĝ(s, θ* + θ̃(s⁺)) ds`,
where `θ̃` is held constant at `θ̃(0)` on `[-T, 0]`. -/
noncomputable def movingAvgPseudoGrad (g : DuopolyGame) (p : NESParams) (T : ℝ)
    (θTilde : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦
    (1 / T) * ∫ s in (t - T)..t,
      pseudoGradEst g p s (g.nashEquilibrium + (θTilde (max 0 s)).ofLp) i

/-- Definitional unfolding of `movingAvgPseudoGrad`. -/
theorem movingAvgPseudoGrad_def (g : DuopolyGame) (p : NESParams) (T : ℝ)
    (θTilde : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    movingAvgPseudoGrad g p T θTilde t =
      WithLp.toLp 2 fun i ↦
        (1 / T) * ∫ s in (t - T)..t,
          pseudoGradEst g p s (g.nashEquilibrium + (θTilde (max 0 s)).ofLp) i := by rfl

/-- Filippov solution predicate for the one-period moving-average sliding-mode NES closed loop
`θ̃' ∈ K Sgn(Ḡ(t))`. -/
def IsMovingAvgSol (g : DuopolyGame) (p : NESParams) (T : ℝ)
    (θTilde : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ tEnd ≥ 0, ODE.IsAbsolutelyContinuousOn θTilde 0 tEnd) ∧
  ∀ tEnd > 0, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 tEnd)),
    deriv θTilde t ∈ (gainCLM p.K₁ p.K₂) ''
      ODE.euclideanSetValuedSgn (movingAvgPseudoGrad g p T θTilde t)

/-- Definitional unfolding of `IsMovingAvgSol`. -/
theorem isMovingAvgSol_def (g : DuopolyGame) (p : NESParams) (T : ℝ)
    (θTilde : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsMovingAvgSol g p T θTilde =
      ((∀ tEnd ≥ 0, ODE.IsAbsolutelyContinuousOn θTilde 0 tEnd) ∧
        ∀ tEnd > 0, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 tEnd)),
          deriv θTilde t ∈ (gainCLM p.K₁ p.K₂) ''
            ODE.euclideanSetValuedSgn (movingAvgPseudoGrad g p T θTilde t)) := by rfl

/-- Equivalence unfolding of `IsMovingAvgSol`. -/
theorem isMovingAvgSol_iff {g : DuopolyGame} {p : NESParams} {T : ℝ}
    {θTilde : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsMovingAvgSol g p T θTilde ↔
      (∀ tEnd ≥ 0, ODE.IsAbsolutelyContinuousOn θTilde 0 tEnd) ∧
      ∀ tEnd > 0, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 tEnd)),
        deriv θTilde t ∈ (gainCLM p.K₁ p.K₂) ''
          ODE.euclideanSetValuedSgn (movingAvgPseudoGrad g p T θTilde t) := by rfl

/-! ## 2. Continuity and Local Lipschitz Estimates for `pseudoGradEst` -/

private lemma abs_quad_diff_le {h11 h22 h12 l1 l2 c M₀ M₁ x₀ x₁ y₀ y₁ d : ℝ}
    (hx0 : |x₀| ≤ M₀) (hy0 : |y₀| ≤ M₀) (hx1 : |x₁| ≤ M₁) (hy1 : |y₁| ≤ M₁)
    (hd0 : |x₀ - y₀| ≤ d) (hd1 : |x₁ - y₁| ≤ d) :
    |(h11 / 2 * x₀ ^ 2 + h22 / 2 * x₁ ^ 2 + h12 * x₀ * x₁ + l1 * x₀ + l2 * x₁ + c) -
      (h11 / 2 * y₀ ^ 2 + h22 / 2 * y₁ ^ 2 + h12 * y₀ * y₁ + l1 * y₀ + l2 * y₁ + c)| ≤
      (|h11| * M₀ + |h22| * M₁ + |h12| * (M₀ + M₁) + |l1| + |l2|) * d := by
  have heq : (h11 / 2 * x₀ ^ 2 + h22 / 2 * x₁ ^ 2 + h12 * x₀ * x₁ + l1 * x₀ + l2 * x₁ + c) -
      (h11 / 2 * y₀ ^ 2 + h22 / 2 * y₁ ^ 2 + h12 * y₀ * y₁ + l1 * y₀ + l2 * y₁ + c) =
      h11 / 2 * (x₀ + y₀) * (x₀ - y₀) + h22 / 2 * (x₁ + y₁) * (x₁ - y₁) +
      h12 * x₀ * (x₁ - y₁) + h12 * y₁ * (x₀ - y₀) + l1 * (x₀ - y₀) + l2 * (x₁ - y₁) := by ring
  rw [heq]
  have hM0 : 0 ≤ M₀ := (abs_nonneg x₀).trans hx0
  have hM1 : 0 ≤ M₁ := (abs_nonneg x₁).trans hx1
  set t1 := h11 / 2 * (x₀ + y₀) * (x₀ - y₀)
  set t2 := h22 / 2 * (x₁ + y₁) * (x₁ - y₁)
  set t3 := h12 * x₀ * (x₁ - y₁)
  set t4 := h12 * y₁ * (x₀ - y₀)
  set t5 := l1 * (x₀ - y₀)
  set t6 := l2 * (x₁ - y₁)
  have h1 : |t1| ≤ |h11| * M₀ * d := by
    have hsum : |x₀ + y₀| ≤ 2 * M₀ := (abs_add_le x₀ y₀).trans (by linarith)
    calc |t1| = |h11| / 2 * |x₀ + y₀| * |x₀ - y₀| := by
          simp only [t1, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ |h11| / 2 * (2 * M₀) * d := by gcongr
      _ = |h11| * M₀ * d := by ring
  have h2 : |t2| ≤ |h22| * M₁ * d := by
    have hsum : |x₁ + y₁| ≤ 2 * M₁ := (abs_add_le x₁ y₁).trans (by linarith)
    calc |t2| = |h22| / 2 * |x₁ + y₁| * |x₁ - y₁| := by
          simp only [t2, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ |h22| / 2 * (2 * M₁) * d := by gcongr
      _ = |h22| * M₁ * d := by ring
  have h3 : |t3| ≤ |h12| * M₀ * d := by
    calc |t3| = |h12| * |x₀| * |x₁ - y₁| := by simp only [t3, abs_mul]
      _ ≤ |h12| * M₀ * d := by gcongr
  have h4 : |t4| ≤ |h12| * M₁ * d := by
    calc |t4| = |h12| * |y₁| * |x₀ - y₀| := by simp only [t4, abs_mul]
      _ ≤ |h12| * M₁ * d := by gcongr
  have h5 : |t5| ≤ |l1| * d := by
    simp only [t5, abs_mul]; gcongr
  have h6 : |t6| ≤ |l2| * d := by
    simp only [t6, abs_mul]; gcongr
  have ha1 := abs_add_le (t1 + t2 + t3 + t4 + t5) t6
  have ha2 := abs_add_le (t1 + t2 + t3 + t4) t5
  have ha3 := abs_add_le (t1 + t2 + t3) t4
  have ha4 := abs_add_le (t1 + t2) t3
  have ha5 := abs_add_le t1 t2
  linarith

/-- Continuity of `s ↦ Ĝᵢ(s, θ* + φ(s))` on `[a, b]` whenever `φ` is continuous on `[a, b]`. -/
theorem continuousOn_pseudoGradEst_comp (g : DuopolyGame) (p : NESParams) {a b : ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : ContinuousOn φ (Set.Icc a b)) (i : Fin 2) :
    ContinuousOn (fun s ↦ pseudoGradEst g p s (g.nashEquilibrium + (φ s).ofLp) i)
      (Set.Icc a b) := by
  have hφ0 : ContinuousOn (fun s ↦ (φ s).ofLp 0) (Set.Icc a b) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn hφ
  have hφ1 : ContinuousOn (fun s ↦ (φ s).ofLp 1) (Set.Icc a b) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn hφ
  have hs1 : ContinuousOn (fun s : ℝ ↦ Real.sin (p.ω₁ * s)) (Set.Icc a b) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hs2 : ContinuousOn (fun s : ℝ ↦ Real.sin (p.ω₂ * s)) (Set.Icc a b) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hx0 : ContinuousOn (fun s ↦ g.nashEquilibrium 0 + (φ s).ofLp 0 +
      p.a₁ * Real.sin (p.ω₁ * s)) (Set.Icc a b) :=
    (continuousOn_const.add hφ0).add (continuousOn_const.mul hs1)
  have hx1 : ContinuousOn (fun s ↦ g.nashEquilibrium 1 + (φ s).ofLp 1 +
      p.a₂ * Real.sin (p.ω₂ * s)) (Set.Icc a b) :=
    (continuousOn_const.add hφ1).add (continuousOn_const.mul hs2)
  match i with
  | 0 =>
    simp only [pseudoGradEst_apply, NESParams.demodSignal_zero, DuopolyGame.payoff_zero,
      DuopolyGame.payoff1_apply, Pi.add_apply, NESParams.probingSignal_zero,
      NESParams.probingSignal_one]
    exact (continuousOn_const.mul hs1).mul
      (((((continuousOn_const.mul (hx0.pow 2)).add (continuousOn_const.mul (hx1.pow 2))).add
        ((continuousOn_const.mul hx0).mul hx1)).add
        (continuousOn_const.mul hx0)).add (continuousOn_const.mul hx1) |>.add continuousOn_const)
  | 1 =>
    simp only [pseudoGradEst_apply, NESParams.demodSignal_one, DuopolyGame.payoff_one,
      DuopolyGame.payoff2_apply, Pi.add_apply, NESParams.probingSignal_zero,
      NESParams.probingSignal_one]
    exact (continuousOn_const.mul hs2).mul
      (((((continuousOn_const.mul (hx0.pow 2)).add (continuousOn_const.mul (hx1.pow 2))).add
        ((continuousOn_const.mul hx0).mul hx1)).add
        (continuousOn_const.mul hx0)).add (continuousOn_const.mul hx1) |>.add continuousOn_const)

/-- Explicit uniform-in-time local Lipschitz bound for `u ↦ Ĝᵢ(s, θ* + u)` on the ball
`‖u‖, ‖v‖ ≤ B`. -/
theorem abs_pseudoGradEst_sub_le (g : DuopolyGame) (p : NESParams) {B d : ℝ}
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) (huv : ‖u - v‖ ≤ d)
    (s : ℝ) (i : Fin 2) :
    let M₀ := |g.nashEquilibrium 0| + B + |p.a₁|
    let M₁ := |g.nashEquilibrium 1| + B + |p.a₂|
    let L₁ := (2 / |p.a₁|) * (|g.h11₁| * M₀ + |g.h22₁| * M₁ + |g.h12₁| * (M₀ + M₁) +
      |g.lin1₁| + |g.lin2₁|)
    let L₂ := (2 / |p.a₂|) * (|g.h11₂| * M₀ + |g.h22₂| * M₁ + |g.h21₂| * (M₀ + M₁) +
      |g.lin1₂| + |g.lin2₂|)
    |pseudoGradEst g p s (g.nashEquilibrium + u.ofLp) i -
      pseudoGradEst g p s (g.nashEquilibrium + v.ofLp) i| ≤
      (if i = 0 then L₁ else L₂) * d := by
  intro M₀ M₁ L₁ L₂
  have hx0 : |g.nashEquilibrium 0 + u.ofLp 0 + p.a₁ * Real.sin (p.ω₁ * s)| ≤ M₀ := by
    have h1 : |u.ofLp 0| ≤ B := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u 0).trans hu
    have h2 : |p.a₁ * Real.sin (p.ω₁ * s)| ≤ |p.a₁| := by
      rw [abs_mul]; nlinarith [Real.abs_sin_le_one (p.ω₁ * s), abs_nonneg p.a₁]
    have ha := abs_add_le (g.nashEquilibrium 0 + u.ofLp 0) (p.a₁ * Real.sin (p.ω₁ * s))
    have hb := abs_add_le (g.nashEquilibrium 0) (u.ofLp 0)
    linarith
  have hy0 : |g.nashEquilibrium 0 + v.ofLp 0 + p.a₁ * Real.sin (p.ω₁ * s)| ≤ M₀ := by
    have h1 : |v.ofLp 0| ≤ B := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v 0).trans hv
    have h2 : |p.a₁ * Real.sin (p.ω₁ * s)| ≤ |p.a₁| := by
      rw [abs_mul]; nlinarith [Real.abs_sin_le_one (p.ω₁ * s), abs_nonneg p.a₁]
    have ha := abs_add_le (g.nashEquilibrium 0 + v.ofLp 0) (p.a₁ * Real.sin (p.ω₁ * s))
    have hb := abs_add_le (g.nashEquilibrium 0) (v.ofLp 0)
    linarith
  have hx1 : |g.nashEquilibrium 1 + u.ofLp 1 + p.a₂ * Real.sin (p.ω₂ * s)| ≤ M₁ := by
    have h1 : |u.ofLp 1| ≤ B := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u 1).trans hu
    have h2 : |p.a₂ * Real.sin (p.ω₂ * s)| ≤ |p.a₂| := by
      rw [abs_mul]; nlinarith [Real.abs_sin_le_one (p.ω₂ * s), abs_nonneg p.a₂]
    have ha := abs_add_le (g.nashEquilibrium 1 + u.ofLp 1) (p.a₂ * Real.sin (p.ω₂ * s))
    have hb := abs_add_le (g.nashEquilibrium 1) (u.ofLp 1)
    linarith
  have hy1 : |g.nashEquilibrium 1 + v.ofLp 1 + p.a₂ * Real.sin (p.ω₂ * s)| ≤ M₁ := by
    have h1 : |v.ofLp 1| ≤ B := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v 1).trans hv
    have h2 : |p.a₂ * Real.sin (p.ω₂ * s)| ≤ |p.a₂| := by
      rw [abs_mul]; nlinarith [Real.abs_sin_le_one (p.ω₂ * s), abs_nonneg p.a₂]
    have ha := abs_add_le (g.nashEquilibrium 1 + v.ofLp 1) (p.a₂ * Real.sin (p.ω₂ * s))
    have hb := abs_add_le (g.nashEquilibrium 1) (v.ofLp 1)
    linarith
  have hd0 : |(g.nashEquilibrium 0 + u.ofLp 0 + p.a₁ * Real.sin (p.ω₁ * s)) -
      (g.nashEquilibrium 0 + v.ofLp 0 + p.a₁ * Real.sin (p.ω₁ * s))| ≤ d := by
    have h1 : (g.nashEquilibrium 0 + u.ofLp 0 + p.a₁ * Real.sin (p.ω₁ * s)) -
        (g.nashEquilibrium 0 + v.ofLp 0 + p.a₁ * Real.sin (p.ω₁ * s)) = (u - v).ofLp 0 := by
      simp only [PiLp.sub_apply]; ring
    rw [h1]
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (u - v) 0).trans huv
  have hd1 : |(g.nashEquilibrium 1 + u.ofLp 1 + p.a₂ * Real.sin (p.ω₂ * s)) -
      (g.nashEquilibrium 1 + v.ofLp 1 + p.a₂ * Real.sin (p.ω₂ * s))| ≤ d := by
    have h1 : (g.nashEquilibrium 1 + u.ofLp 1 + p.a₂ * Real.sin (p.ω₂ * s)) -
        (g.nashEquilibrium 1 + v.ofLp 1 + p.a₂ * Real.sin (p.ω₂ * s)) = (u - v).ofLp 1 := by
      simp only [PiLp.sub_apply]; ring
    rw [h1]
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (u - v) 1).trans huv
  match i with
  | 0 =>
    simp only [↓reduceIte, pseudoGradEst_apply, NESParams.demodSignal_zero,
      DuopolyGame.payoff_zero, DuopolyGame.payoff1_apply, Pi.add_apply,
      NESParams.probingSignal_zero, NESParams.probingSignal_one]
    rw [← mul_sub, abs_mul]
    have hdm : |2 / p.a₁ * Real.sin (p.ω₁ * s)| ≤ 2 / |p.a₁| := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.abs_sin_le_one (p.ω₁ * s), div_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (abs_nonneg p.a₁)]
    have hq := abs_quad_diff_le (h11 := g.h11₁) (h22 := g.h22₁) (h12 := g.h12₁)
      (l1 := g.lin1₁) (l2 := g.lin2₁) (c := g.c₁) hx0 hy0 hx1 hy1 hd0 hd1
    calc |2 / p.a₁ * Real.sin (p.ω₁ * s)| * |_|
        ≤ (2 / |p.a₁|) * ((|g.h11₁| * M₀ + |g.h22₁| * M₁ + |g.h12₁| * (M₀ + M₁) +
            |g.lin1₁| + |g.lin2₁|) * d) :=
          mul_le_mul hdm hq (abs_nonneg _) (by positivity)
      _ = L₁ * d := by simp only [L₁]; ring
  | 1 =>
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h10)]
    simp only [pseudoGradEst_apply, NESParams.demodSignal_one, DuopolyGame.payoff_one,
      DuopolyGame.payoff2_apply, Pi.add_apply, NESParams.probingSignal_zero,
      NESParams.probingSignal_one]
    rw [← mul_sub, abs_mul]
    have hdm : |2 / p.a₂ * Real.sin (p.ω₂ * s)| ≤ 2 / |p.a₂| := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.abs_sin_le_one (p.ω₂ * s), div_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (abs_nonneg p.a₂)]
    have hq := abs_quad_diff_le (h11 := g.h11₂) (h22 := g.h22₂) (h12 := g.h21₂)
      (l1 := g.lin1₂) (l2 := g.lin2₂) (c := g.c₂) hx0 hy0 hx1 hy1 hd0 hd1
    calc |2 / p.a₂ * Real.sin (p.ω₂ * s)| * |_|
        ≤ (2 / |p.a₂|) * ((|g.h11₂| * M₀ + |g.h22₂| * M₁ + |g.h21₂| * (M₀ + M₁) +
            |g.lin1₂| + |g.lin2₂|) * d) :=
          mul_le_mul hdm hq (abs_nonneg _) (by positivity)
      _ = L₂ * d := by simp only [L₂]; ring

/-! ## 3. Global Filippov Existence via Euler Polygons and Arzelà–Ascoli -/

private noncomputable def maEulerIdx (a : ℝ) (n : ℕ) (s : ℝ) : ℕ :=
  min n ⌊((n : ℝ) + 1) * (s - a)⌋₊

private lemma measurable_maEulerIdx (a : ℝ) (n : ℕ) : Measurable (maEulerIdx a n) :=
  measurable_const.min ((measurable_const.mul (measurable_id.sub measurable_const)).nat_floor)

private lemma maEulerIdx_le (a : ℝ) (n : ℕ) (s : ℝ) : maEulerIdx a n s ≤ n := min_le_left _ _

private lemma maEulerIdx_eq_of_mem_Ico (a : ℝ) (n k : ℕ) (hk : k ≤ n) {s : ℝ}
    (hs1 : a + (k : ℝ) * (1 / ((n : ℝ) + 1)) ≤ s)
    (hs2 : s < a + ((k + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1))) :
    maEulerIdx a n s = k := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set u : ℝ := ((n : ℝ) + 1) * (s - a)
  have hu1 : (k : ℝ) ≤ u := by
    have hcancel : ((n : ℝ) + 1) * ((k : ℝ) * (1 / ((n : ℝ) + 1))) = (k : ℝ) := by
      field_simp [hn1.ne']
    nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.mpr hs1) hn1.le]
  have hu2 : u < (k : ℝ) + 1 := by
    have hsub : s - a < ((k : ℝ) + 1) * (1 / ((n : ℝ) + 1)) := by push_cast at hs2; linarith
    have hcancel : ((n : ℝ) + 1) * (((k : ℝ) + 1) * (1 / ((n : ℝ) + 1))) = (k : ℝ) + 1 := by
      field_simp [hn1.ne']
    linarith [mul_lt_mul_of_pos_left hsub hn1]
  have hfl : ⌊u⌋₊ = k := (Nat.floor_eq_iff (Nat.cast_nonneg k |>.trans hu1)).mpr ⟨hu1, hu2⟩
  simp only [maEulerIdx, u] at hfl ⊢
  rw [hfl, min_eq_right hk]

private lemma dist_maEulerGrid_le (a : ℝ) (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc a (a + 1)) :
    dist s (a + (maEulerIdx a n s : ℝ) * (1 / ((n : ℝ) + 1))) ≤ 1 / ((n : ℝ) + 1) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set h : ℝ := 1 / ((n : ℝ) + 1)
  have hh : 0 < h := by positivity
  set u : ℝ := ((n : ℝ) + 1) * (s - a)
  have hu0 : 0 ≤ u := mul_nonneg hn1.le (sub_nonneg.mpr hs.1)
  have hu_le : u ≤ (n : ℝ) + 1 := by nlinarith [hs.2]
  have hidx_le : (maEulerIdx a n s : ℝ) ≤ u :=
    le_trans (by exact_mod_cast min_le_right n ⌊u⌋₊) (Nat.floor_le hu0)
  have hu_sub : u - (maEulerIdx a n s : ℝ) ≤ 1 := by
    unfold maEulerIdx
    by_cases hfl : ⌊u⌋₊ ≤ n
    · rw [min_eq_right hfl]; linarith [Nat.lt_floor_add_one u]
    · rw [min_eq_left (le_of_not_ge hfl)]; linarith
  have hs_eq : s - a = u * h := by dsimp only [u, h]; field_simp [hn1.ne']
  rw [Real.dist_eq,
    show s - (a + (maEulerIdx a n s : ℝ) * h) = (u - maEulerIdx a n s) * h by linarith,
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hidx_le) hh.le)]
  exact (mul_le_mul_of_nonneg_right hu_sub hh.le).trans (by rw [one_mul])

private lemma maEulerGrid_mem_Icc (a : ℝ) {n k : ℕ} (hk : k ≤ n + 1) :
    a + (k : ℝ) * (1 / ((n : ℝ) + 1)) ∈ Set.Icc a (a + 1) := by
  have hh : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  have hmul : (k : ℝ) * (1 / ((n : ℝ) + 1)) ≤ 1 := by
    calc (k : ℝ) * (1 / ((n : ℝ) + 1))
        ≤ ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh.le
      _ = 1 := by field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
  exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg k) hh.le], by linarith⟩

private lemma exists_subseq_unif_of_lip {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {M : ℝ≥0}
    {K : Set E} (hK : IsCompact K) {γn : ℕ → ℝ → E}
    (hmem : ∀ n, ∀ t ∈ Set.Icc a b, γn n t ∈ K)
    (hlip : ∀ n, LipschitzOnWith M (γn n) (Set.Icc a b)) :
    ∃ (φ : ℕ → ℕ) (γ : ℝ → E), StrictMono φ ∧ LipschitzOnWith M γ (Set.Icc a b) ∧
      TendstoUniformlyOn (fun k ↦ γn (φ k)) γ atTop (Set.Icc a b) := by
  classical
  let f : ℕ → BoundedContinuousFunction (Set.Icc a b) E := fun n ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t ↦ γn n t.1, (hlip n).continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  have heq : Equicontinuous (fun (p : Set.range f) (t : Set.Icc a b) ↦ p.1 t) := by
    intro t; rw [Metric.equicontinuousAt_iff]; intro ε hε
    refine ⟨ε / ((M : ℝ) + 1), by positivity, fun s hst ⟨_, n, rfl⟩ ↦ ?_⟩
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp (hlip n)) t.1 t.2 s.1 s.2
    have hpos : 0 < (M : ℝ) + 1 := by positivity
    rw [dist_comm] at hst
    exact h1.trans_lt <| (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg).trans_lt <|
      (mul_lt_mul_of_pos_left hst hpos).trans_eq (by field_simp [hpos.ne'])
  have hcomp : IsCompact (closure (Set.range f)) :=
    BoundedContinuousFunction.arzela_ascoli K hK (Set.range f)
      (by rintro _ t ⟨n, rfl⟩; exact hmem n t.1 t.2) heq
  obtain ⟨f_lim, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
  let γ : ℝ → E := fun t ↦ if ht : t ∈ Set.Icc a b then f_lim ⟨t, ht⟩ else 0
  have hunif : TendstoUniformlyOn (fun k ↦ γn (φ k)) γ atTop (Set.Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    refine eventually_atTop.mpr ⟨N, fun k hk t ht ↦ ?_⟩
    have hdist : dist (f (φ k) ⟨t, ht⟩) (f_lim ⟨t, ht⟩) < ε :=
      (BoundedContinuousFunction.dist_coe_le_dist ⟨t, ht⟩).trans_lt (hN k hk)
    rw [dist_comm] at hdist
    simpa only [γ, dite_eq_left ht, f, BoundedContinuousFunction.mkOfCompact_apply,
      ContinuousMap.coe_mk] using hdist
  have hγ_lip : LipschitzOnWith M γ (Set.Icc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro s hs t ht
    exact le_of_tendsto ((hunif.tendsto_at hs).dist (hunif.tendsto_at ht))
      (Eventually.of_forall fun k ↦ (lipschitzOnWith_iff_dist_le_mul.mp (hlip (φ k))) s hs t ht)
  exact ⟨φ, γ, hφ, hγ_lip, hunif⟩

private lemma movingAvgPseudoGrad_congr_le (g : DuopolyGame) (p : NESParams) {T t : ℝ}
    (hT : 0 ≤ T) (ht : 0 ≤ t) {u v : ℝ → EuclideanSpace ℝ (Fin 2)} (huv : ∀ s ≤ t, u s = v s) :
    movingAvgPseudoGrad g p T u t = movingAvgPseudoGrad g p T v t := by
  apply PiLp.ext
  intro i
  simp only [movingAvgPseudoGrad_def]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le (by linarith : t - T ≤ t)] at hs
  have hmax : max 0 s ≤ t := max_le ht hs.2
  dsimp only
  rw [huv (max 0 s) hmax]

private lemma continuousOn_movingAvgPseudoGrad (g : DuopolyGame) (p : NESParams) {T a : ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ContinuousOn γ (Set.Icc 0 (a + 1))) :
    ContinuousOn (movingAvgPseudoGrad g p T γ) (Set.Icc a (a + 1)) := by
  have hmax_cont : ContinuousOn (fun s ↦ γ (max 0 s)) (Set.Icc (a - T) (a + 1)) :=
    hγ.comp (continuous_const.max continuous_id).continuousOn fun s hs ↦
      ⟨le_max_left _ _, max_le (by linarith) hs.2⟩
  have hcoord : ∀ i : Fin 2, ContinuousOn (fun t ↦ (movingAvgPseudoGrad g p T γ t).ofLp i)
      (Set.Icc a (a + 1)) := by
    intro i
    let f : ℝ → ℝ := fun s ↦ pseudoGradEst g p s (g.nashEquilibrium + (γ (max 0 s)).ofLp) i
    have hf_cont : ContinuousOn f (Set.Icc (a - T) (a + 1)) :=
      continuousOn_pseudoGradEst_comp g p hmax_cont i
    have hf_int : IntervalIntegrable f volume (a - T) (a + 1) :=
      hf_cont.intervalIntegrable_of_Icc (by linarith)
    have hprim : ContinuousOn (fun u ↦ ∫ s in (a - T)..u, f s) (Set.Icc (a - T) (a + 1)) := by
      have h := intervalIntegral.continuousOn_primitive_interval' hf_int Set.left_mem_uIcc
      simpa only [Set.uIcc_of_le (by linarith : a - T ≤ a + 1)] using h
    have hprim_sub : ContinuousOn (fun t ↦ (1 / T) *
        ((∫ s in (a - T)..t, f s) - ∫ s in (a - T)..(t - T), f s)) (Set.Icc a (a + 1)) := by
      refine continuousOn_const.mul ((hprim.mono ?_).sub (hprim.comp
        (continuous_id.sub continuous_const).continuousOn ?_))
      · exact Set.Icc_subset_Icc_left (by linarith)
      · intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine hprim_sub.congr fun t ht ↦ ?_
    simp only [movingAvgPseudoGrad_def]
    congr 1
    have hsub1 : Set.uIcc (a - T) (t - T) ⊆ Set.uIcc (a - T) (a + 1) := by
      rw [Set.uIcc_of_le (by linarith [ht.1]), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc_right (by linarith [ht.2])
    have hsub2 : Set.uIcc (t - T) t ⊆ Set.uIcc (a - T) (a + 1) := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc (by linarith [ht.1]) ht.2
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set hsub1) (hf_int.mono_set hsub2)
    linarith
  have hpi : ContinuousOn (fun t ↦ (movingAvgPseudoGrad g p T γ t).ofLp) (Set.Icc a (a + 1)) :=
    continuousOn_pi.mpr hcoord
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn hpi

private lemma norm_movingAvgPseudoGrad_sub_le (g : DuopolyGame) (p : NESParams) {T a B d : ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) {u v : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu_cont : ContinuousOn u (Set.Icc 0 (a + 1))) (hv_cont : ContinuousOn v (Set.Icc 0 (a + 1)))
    (hu_bdd : ∀ s ∈ Set.Icc 0 (a + 1), ‖u s‖ ≤ B) (hv_bdd : ∀ s ∈ Set.Icc 0 (a + 1), ‖v s‖ ≤ B)
    (huv : ∀ s ∈ Set.Icc 0 (a + 1), ‖u s - v s‖ ≤ d) {t : ℝ} (ht : t ∈ Set.Icc a (a + 1)) :
    let M₀ := |g.nashEquilibrium 0| + B + |p.a₁|
    let M₁ := |g.nashEquilibrium 1| + B + |p.a₂|
    let L₁ := (2 / |p.a₁|) * (|g.h11₁| * M₀ + |g.h22₁| * M₁ + |g.h12₁| * (M₀ + M₁) +
      |g.lin1₁| + |g.lin2₁|)
    let L₂ := (2 / |p.a₂|) * (|g.h11₂| * M₀ + |g.h22₂| * M₁ + |g.h21₂| * (M₀ + M₁) +
      |g.lin1₂| + |g.lin2₂|)
    ‖movingAvgPseudoGrad g p T u t - movingAvgPseudoGrad g p T v t‖ ≤ (L₁ + L₂) * d := by
  intro M₀ M₁ L₁ L₂
  have hcomp : ∀ i : Fin 2,
      |(movingAvgPseudoGrad g p T u t - movingAvgPseudoGrad g p T v t).ofLp i| ≤
        (if i = 0 then L₁ else L₂) * d := by
    intro i
    simp only [PiLp.sub_apply, movingAvgPseudoGrad_def]
    have hu_c : ContinuousOn (fun s ↦ u (max 0 s)) (Set.Icc (t - T) t) :=
      hu_cont.comp (continuous_const.max continuous_id).continuousOn fun s hs ↦
        ⟨le_max_left _ _, max_le (by linarith) (hs.2.trans ht.2)⟩
    have hv_c : ContinuousOn (fun s ↦ v (max 0 s)) (Set.Icc (t - T) t) :=
      hv_cont.comp (continuous_const.max continuous_id).continuousOn fun s hs ↦
        ⟨le_max_left _ _, max_le (by linarith) (hs.2.trans ht.2)⟩
    have hi1 : IntervalIntegrable
        (fun s ↦ pseudoGradEst g p s (g.nashEquilibrium + (u (max 0 s)).ofLp) i)
        volume (t - T) t :=
      (continuousOn_pseudoGradEst_comp g p hu_c i).intervalIntegrable_of_Icc (by linarith)
    have hi2 : IntervalIntegrable
        (fun s ↦ pseudoGradEst g p s (g.nashEquilibrium + (v (max 0 s)).ofLp) i)
        volume (t - T) t :=
      (continuousOn_pseudoGradEst_comp g p hv_c i).intervalIntegrable_of_Icc (by linarith)
    rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi2, abs_mul,
      abs_of_pos (div_pos one_pos hT)]
    have hpt : ∀ s ∈ Set.uIoc (t - T) t,
        ‖pseudoGradEst g p s (g.nashEquilibrium + (u (max 0 s)).ofLp) i -
          pseudoGradEst g p s (g.nashEquilibrium + (v (max 0 s)).ofLp) i‖ ≤
          (if i = 0 then L₁ else L₂) * d := by
      intro s hs
      rw [Set.uIoc_of_le (by linarith)] at hs
      have hms : max 0 s ∈ Set.Icc 0 (a + 1) :=
        ⟨le_max_left _ _, max_le (by linarith) (hs.2.trans ht.2)⟩
      simpa [Real.norm_eq_abs] using
        abs_pseudoGradEst_sub_le g p (hu_bdd _ hms) (hv_bdd _ hms) (huv _ hms) s i
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [show |t - (t - T)| = T by rw [sub_sub_cancel, abs_of_pos hT], Real.norm_eq_abs] at hint
    have hmul := mul_le_mul_of_nonneg_left hint (div_nonneg zero_le_one hT.le)
    have hcancel : 1 / T * ((if i = 0 then L₁ else L₂) * d * T) =
        (if i = 0 then L₁ else L₂) * d := by field_simp [hT.ne']
    linarith
  have hnorm : ‖movingAvgPseudoGrad g p T u t - movingAvgPseudoGrad g p T v t‖ ≤
      |(movingAvgPseudoGrad g p T u t - movingAvgPseudoGrad g p T v t).ofLp 0| +
      |(movingAvgPseudoGrad g p T u t - movingAvgPseudoGrad g p T v t).ofLp 1| := by
    simpa [Fin.sum_univ_two] using SlidingMode.norm_le_sum_abs
      (movingAvgPseudoGrad g p T u t - movingAvgPseudoGrad g p T v t)
  have h0 := hcomp 0
  have h1 := hcomp 1
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at h0
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h10)] at h1
  linarith

private lemma exists_movingAvg_unit_ext (g : DuopolyGame) (p : NESParams) {T a : ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) {hist : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hhist : ContinuousOn hist (Set.Icc 0 a)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ t ≤ a, γ t = hist t) ∧
      ContinuousOn γ (Set.Icc 0 (a + 1)) ∧
      ODE.IsAbsolutelyContinuousOn γ a (a + 1) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc a (a + 1))),
        deriv γ t ∈ (gainCLM p.K₁ p.K₂) ''
          ODE.euclideanSetValuedSgn (movingAvgPseudoGrad g p T γ t) := by
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  let K : E → Set E := fun z ↦ (gainCLM p.K₁ p.K₂) '' ODE.euclideanSetValuedSgn z
  have hK : ODE.IsMarchaudMap K :=
    ODE.isMarchaudMap_image_clm ODE.isMarchaudMap_euclideanSetValuedSgn (gainCLM p.K₁ p.K₂)
  let R : ℝ := ‖gainCLM p.K₁ p.K₂‖ * Real.sqrt 2
  have hR : 0 ≤ R := by positivity
  let Rnn : ℝ≥0 := ⟨R, hR⟩
  have hK_bdd : ∀ z w, w ∈ K z → ‖w‖ ≤ R := by
    rintro z _ ⟨η, hη, rfl⟩
    have hηn : ‖η‖ ≤ Real.sqrt 2 := by
      simpa using ODE.norm_le_sqrt_card_of_mem_euclideanSetValuedSgn hη
    exact ((gainCLM p.K₁ p.K₂).le_opNorm η).trans
      (mul_le_mul_of_nonneg_left hηn (norm_nonneg _))
  let sel : E → E := fun z ↦ (hK.nonempty z).choose
  have hsel_mem : ∀ z, sel z ∈ K z := fun z ↦ (hK.nonempty z).choose_spec
  have hsel_norm : ∀ z, ‖sel z‖ ≤ R := fun z ↦ hK_bdd z (sel z) (hsel_mem z)
  let hstep (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hh_pos (n : ℕ) : 0 < hstep n := by positivity
  let tGrid (n k : ℕ) : ℝ := a + (k : ℝ) * hstep n
  let seg (n : ℕ) : ℕ → (ℝ → E) := Nat.rec (fun t ↦ hist (min t a)) fun k f t ↦
    let w := sel (movingAvgPseudoGrad g p T f (tGrid n k))
    if t ≤ tGrid n k then f t
    else if t ≤ tGrid n (k + 1) then f (tGrid n k) + (t - tGrid n k) • w
    else f (tGrid n k) + (hstep n) • w
  let γn (n : ℕ) : ℝ → E := seg n (n + 1)
  let wn (n k : ℕ) : E := sel (movingAvgPseudoGrad g p T (seg n k) (tGrid n k))
  let w_pw (n : ℕ) (s : ℝ) : E := wn n (maEulerIdx a n s)
  have hseg_agree : ∀ n k m, k ≤ m → ∀ t ≤ tGrid n k, seg n m t = seg n k t := by
    intro n k m hkm
    induction m with
    | zero =>
      have hk0 : k = 0 := Nat.le_zero.mp hkm
      subst hk0; intro t _; rfl
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
      · intro t _; rfl
      · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
        intro t ht
        have hle : tGrid n k ≤ tGrid n m := by
          dsimp only [tGrid]
          have : (k : ℝ) ≤ m := by exact_mod_cast hkm'
          nlinarith [hh_pos n]
        change (if t ≤ tGrid n m then seg n m t else _) = seg n k t
        rw [ite_eq_left (ht.trans hle)]
        exact ih hkm' t ht
  have hγn_le_a : ∀ n, ∀ t ≤ a, γn n t = hist t := fun n t ht ↦ by
    have h1 := hseg_agree n 0 (n + 1) (Nat.zero_le _) t (by simpa [tGrid] using ht)
    simpa [γn, seg, min_eq_left ht] using h1
  have hw_mem : ∀ n k, k ≤ n + 1 → wn n k ∈ K (movingAvgPseudoGrad g p T (γn n) (tGrid n k)) := by
    intro n k hk
    have htk_nn : 0 ≤ tGrid n k := by
      dsimp only [tGrid]; linarith [mul_nonneg (Nat.cast_nonneg k) (hh_pos n).le]
    have hcongr : movingAvgPseudoGrad g p T (γn n) (tGrid n k) =
        movingAvgPseudoGrad g p T (seg n k) (tGrid n k) :=
      movingAvgPseudoGrad_congr_le g p hT.le htk_nn fun s hs ↦ hseg_agree n k (n + 1) hk s hs
    rw [hcongr]
    exact hsel_mem _
  have hw_int (n : ℕ) : IntervalIntegrable (w_pw n) volume a (a + 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr <|
      (integrableOn_const (C := R) (hs := measure_Icc_lt_top.ne)).mono'
        (((StronglyMeasurable.of_discrete (f := fun k ↦ wn n k)).comp_measurable
          (measurable_maEulerIdx a n)).aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ hsel_norm _)
  have hseg_int : ∀ n k, k ≤ n + 1 → ∀ t ∈ Set.Icc a (tGrid n k),
      seg n k t = hist a + ∫ s in a..t, w_pw n s := by
    intro n k hk
    induction k with
    | zero =>
      intro t ht
      have hta : t = a := le_antisymm (by simpa [tGrid] using ht.2) ht.1
      subst hta
      simp [seg]
    | succ k ih =>
      have hkn : k ≤ n := Nat.le_of_succ_le_succ hk
      have htk_le : a ≤ tGrid n k := (maEulerGrid_mem_Icc a (hkn.trans (Nat.le_succ n))).1
      intro t ht
      by_cases hle : t ≤ tGrid n k
      · have h1 := hseg_agree n k (k + 1) (Nat.le_succ k) t hle
        rw [h1]
        exact ih (hkn.trans (Nat.le_succ n)) t ⟨ht.1, hle⟩
      · have hgt : tGrid n k < t := lt_of_not_ge hle
        have hval : seg n (k + 1) t = seg n k (tGrid n k) + (t - tGrid n k) • wn n k := by
          change (if t ≤ tGrid n k then _ else if t ≤ tGrid n (k + 1) then _ else _) = _
          rw [ite_eq_right hle, ite_eq_left ht.2]
        rw [hval, ih (hkn.trans (Nat.le_succ n)) (tGrid n k) ⟨htk_le, le_rfl⟩]
        have hsub1 : Set.uIcc a (tGrid n k) ⊆ Set.uIcc a (a + 1) := by
          rw [Set.uIcc_of_le htk_le, Set.uIcc_of_le (by linarith)]
          exact Set.Icc_subset_Icc_right (maEulerGrid_mem_Icc a (hkn.trans (Nat.le_succ n))).2
        have hsub2 : Set.uIcc (tGrid n k) t ⊆ Set.uIcc a (a + 1) := by
          rw [Set.uIcc_of_le hgt.le, Set.uIcc_of_le (by linarith)]
          exact Set.Icc_subset_Icc htk_le (ht.2.trans (maEulerGrid_mem_Icc a hk).2)
        have hcongr : ∫ s in (tGrid n k)..t, w_pw n s = ∫ _ in (tGrid n k)..t, wn n k := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [show ∀ᵐ s : ℝ, s ≠ tGrid n (k + 1) by simp [ae_iff, measure_singleton]]
            with s hsne hsmem
          rw [Set.uIoc_of_le hgt.le] at hsmem
          have hlt2 : s < tGrid n (k + 1) := lt_of_le_of_ne (hsmem.2.trans ht.2) hsne
          have hidx := maEulerIdx_eq_of_mem_Ico a n k hkn hsmem.1.le hlt2
          simp only [w_pw, hidx]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          ((hw_int n).mono_set hsub1) ((hw_int n).mono_set hsub2), hcongr,
          intervalIntegral.integral_const, add_assoc]
  have hγn_rep : ∀ n, ∀ t ∈ Set.Icc a (a + 1), γn n t = hist a + ∫ s in a..t, w_pw n s := by
    intro n t ht
    have ht_end : tGrid n (n + 1) = a + 1 := by
      dsimp only [tGrid, hstep]; push_cast; field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
    exact hseg_int n (n + 1) le_rfl t (by simpa only [ht_end] using ht)
  have hγn_lip (n : ℕ) : LipschitzOnWith Rnn (γn n) (Set.Icc a (a + 1)) :=
    ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le (hw_int n)
      (fun t ht ↦ by rw [hγn_le_a n a le_rfl]; exact hγn_rep n t ht)
      (Eventually.of_forall fun s ↦ hsel_norm _)
  have hγn_ball (n : ℕ) : ∀ t ∈ Set.Icc a (a + 1), γn n t ∈ Metric.closedBall (hist a) R := by
    intro t ht
    have hdist := (lipschitzOnWith_iff_dist_le_mul.mp (hγn_lip n)) t ht a
      (left_mem_Icc.mpr (by linarith))
    rw [hγn_le_a n a le_rfl] at hdist
    change dist (γn n t) (hist a) ≤ R * dist t a at hdist
    refine Metric.mem_closedBall.mpr (hdist.trans ?_)
    have hd : dist t a ≤ 1 := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
    nlinarith [hR]
  obtain ⟨φ, γ₀, hφ_mono, hγ₀_lip, hunif₀⟩ :=
    exists_subseq_unif_of_lip (isCompact_closedBall (hist a) R) hγn_ball hγn_lip
  have hγ₀_a : γ₀ a = hist a := tendsto_nhds_unique
    (hunif₀.tendsto_at (left_mem_Icc.mpr (by linarith)))
    (by simpa only [show ∀ k, γn (φ k) a = hist a from fun k ↦ hγn_le_a (φ k) a le_rfl] using
      tendsto_const_nhds)
  let γ : ℝ → E := fun t ↦ if t ≤ a then hist t else γ₀ t
  have hγ_le_a : ∀ t ≤ a, γ t = hist t := fun t ht ↦ ite_eq_left ht
  have hγ_on_Icc : ∀ t ∈ Set.Icc a (a + 1), γ t = γ₀ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [γ, hγ₀_a]
    · exact ite_eq_right (not_le_of_gt hlt)
  have hγ_lip : LipschitzOnWith Rnn γ (Set.Icc a (a + 1)) := by
    intro x hx y hy
    rw [hγ_on_Icc x hx, hγ_on_Icc y hy]
    exact hγ₀_lip hx hy
  have hγ_cont : ContinuousOn γ (Set.Icc 0 (a + 1)) := by
    have h1 : ContinuousOn γ (Set.Icc 0 a) := hhist.congr fun t ht ↦ hγ_le_a t ht.2
    have h2 : ContinuousOn γ (Set.Icc a (a + 1)) := hγ_lip.continuousOn
    have hunion : Set.Icc 0 (a + 1) = Set.Icc 0 a ∪ Set.Icc a (a + 1) :=
      (Set.Icc_union_Icc_eq_Icc ha (by linarith)).symm
    rw [hunion]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have hγn_cont : ∀ n, ContinuousOn (γn n) (Set.Icc 0 (a + 1)) := fun n ↦ by
    have h1 : ContinuousOn (γn n) (Set.Icc 0 a) := hhist.congr fun t ht ↦ hγn_le_a n t ht.2
    have h2 : ContinuousOn (γn n) (Set.Icc a (a + 1)) := (hγn_lip n).continuousOn
    rw [(Set.Icc_union_Icc_eq_Icc ha (by linarith)).symm]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have hunif : TendstoUniformlyOn (fun k ↦ γn (φ k)) γ atTop (Set.Icc a (a + 1)) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif₀ ⊢
    intro ε hε
    filter_upwards [hunif₀ ε hε] with k hk t ht
    rw [hγ_on_Icc t ht]
    exact hk t ht
  have hunif_full : TendstoUniformlyOn (fun k ↦ γn (φ k)) γ atTop (Set.Icc 0 (a + 1)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif ε hε] with k hk t ht
    by_cases hta : t ≤ a
    · rw [hγ_le_a t hta, hγn_le_a (φ k) t hta, dist_self]; exact hε
    · exact hk t ⟨le_of_not_ge hta, ht.2⟩
  obtain ⟨B_hist, hB_hist⟩ := isCompact_Icc.exists_bound_of_continuousOn hhist
  set B : ℝ := max B_hist (‖hist a‖ + R)
  have hγ_bdd : ∀ t ∈ Set.Icc 0 (a + 1), ‖γ t‖ ≤ B := fun t ht ↦ by
    by_cases hta : t ≤ a
    · rw [hγ_le_a t hta]; exact (hB_hist t ⟨ht.1, hta⟩).trans (le_max_left _ _)
    · have hta' : t ∈ Set.Icc a (a + 1) := ⟨le_of_not_ge hta, ht.2⟩
      have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hγ_lip) t hta' a
        (left_mem_Icc.mpr (by linarith))
      rw [hγ_le_a a le_rfl, dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hta'.1)]
        at hdist
      change ‖γ t - hist a‖ ≤ R * (t - a) at hdist
      have h1 : ‖γ t - hist a‖ ≤ R := hdist.trans (by nlinarith [hta'.2, hR])
      have h2 : ‖γ t‖ ≤ ‖hist a‖ + R := by linarith [norm_sub_norm_le (γ t) (hist a)]
      exact h2.trans (le_max_right _ _)
  have hγn_bdd : ∀ n, ∀ t ∈ Set.Icc 0 (a + 1), ‖γn n t‖ ≤ B := fun n t ht ↦ by
    by_cases hta : t ≤ a
    · rw [hγn_le_a n t hta]; exact (hB_hist t ⟨ht.1, hta⟩).trans (le_max_left _ _)
    · have hta' : t ∈ Set.Icc a (a + 1) := ⟨le_of_not_ge hta, ht.2⟩
      have hdist := Metric.mem_closedBall.mp (hγn_ball n t hta')
      rw [dist_eq_norm] at hdist
      have h2 : ‖γn n t‖ ≤ ‖hist a‖ + R := by linarith [norm_sub_norm_le (γn n t) (hist a)]
      exact h2.trans (le_max_right _ _)
  have hma_cont : ContinuousOn (movingAvgPseudoGrad g p T γ) (Set.Icc a (a + 1)) :=
    continuousOn_movingAvgPseudoGrad g p hT ha hγ_cont
  have hma_unif : TendstoUniformlyOn (fun k ↦ movingAvgPseudoGrad g p T (γn (φ k)))
      (movingAvgPseudoGrad g p T γ) atTop (Set.Icc a (a + 1)) := by
    let M₀ := |g.nashEquilibrium 0| + B + |p.a₁|
    let M₁ := |g.nashEquilibrium 1| + B + |p.a₂|
    let L₁ := (2 / |p.a₁|) * (|g.h11₁| * M₀ + |g.h22₁| * M₁ + |g.h12₁| * (M₀ + M₁) +
      |g.lin1₁| + |g.lin2₁|)
    let L₂ := (2 / |p.a₂|) * (|g.h11₂| * M₀ + |g.h22₂| * M₁ + |g.h21₂| * (M₀ + M₁) +
      |g.lin1₂| + |g.lin2₂|)
    have hB_nn : 0 ≤ B := (norm_nonneg (γ 0)).trans (hγ_bdd 0 ⟨le_rfl, by linarith⟩)
    have hL_nn : 0 ≤ L₁ + L₂ := by
      have hM0_nn : 0 ≤ M₀ := by positivity
      have hM1_nn : 0 ≤ M₁ := by positivity
      positivity
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set ρ : ℝ := ε / (L₁ + L₂ + 1)
    have hρ : 0 < ρ := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_full ρ hρ] with k hk t ht
    rw [dist_comm, dist_eq_norm]
    have huv : ∀ s ∈ Set.Icc 0 (a + 1), ‖γn (φ k) s - γ s‖ ≤ ρ := fun s hs ↦ by
      have h1 := hk s hs
      rw [dist_comm, dist_eq_norm] at h1
      exact h1.le
    have hbound := norm_movingAvgPseudoGrad_sub_le g p hT ha (hγn_cont (φ k)) hγ_cont
      (hγn_bdd (φ k)) hγ_bdd huv ht
    have hstrict : (L₁ + L₂) * ρ < ε := by
      have hpos : 0 < L₁ + L₂ + 1 := by positivity
      calc (L₁ + L₂) * ρ < (L₁ + L₂ + 1) * ρ := mul_lt_mul_of_pos_right (by linarith) hρ
        _ = ε := by dsimp only [ρ]; field_simp [hpos.ne']
    exact hbound.trans_lt hstrict
  obtain ⟨v, hv_int, hv_rep, hae_v⟩ :=
    ODE.lipschitzOnWith_isAbsolutelyContinuousOn (by linarith : a ≤ a + 1) hγ_lip
  have hγ_ac : ODE.IsAbsolutelyContinuousOn γ a (a + 1) :=
    ODE.isAbsolutelyContinuousOn_iff.mpr ⟨v, hv_int, hv_rep⟩
  have hstep_lim : Tendsto (fun k ↦ hstep (φ k)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
    simpa only [hstep, one_div] using hinv
  have hγn_diff : ∀ n s₁ s₂, s₁ ∈ Set.Icc a (a + 1) → s₂ ∈ Set.Icc a (a + 1) → s₁ ≤ s₂ →
      γn n s₂ - γn n s₁ = ∫ s in s₁..s₂, w_pw n s := fun n s₁ s₂ hs₁ hs₂ h12 ↦ by
    have hsub1 : Set.uIcc a s₁ ⊆ Set.uIcc a (a + 1) := by
      rw [Set.uIcc_of_le hs₁.1, Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc_right hs₁.2
    have hsub2 : Set.uIcc s₁ s₂ ⊆ Set.uIcc a (a + 1) := by
      rw [Set.uIcc_of_le h12, Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc hs₁.1 hs₂.2
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hw_int n).mono_set hsub1) ((hw_int n).mono_set hsub2)
    rw [hγn_rep n s₂ hs₂, hγn_rep n s₁ hs₁, ← hadj]
    abel
  have hae_ne : ∀ᵐ t ∂(volume.restrict (Set.Icc a (a + 1))), t ≠ a + 1 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ a + 1 by simp [ae_iff, measure_singleton]] with t hne _
    exact hne
  refine ⟨γ, hγ_le_a, hγ_cont, hγ_ac, ?_⟩
  filter_upwards [hae_v, ae_restrict_mem measurableSet_Icc, hae_ne] with t ⟨hdγ, _⟩ htmem htne
  rw [hdγ.deriv]
  let zt : E := movingAvgPseudoGrad g p T γ t
  rw [(hK.isClosed_apply zt).mem_iff_infDist_zero (hK.nonempty zt)]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
  rw [zero_add]
  obtain ⟨δ, hδ, hK_uhc⟩ := hK.exists_delta_subset_thickening zt (half_pos hε)
  obtain ⟨η, hη, hη_cont⟩ := Metric.continuousWithinAt_iff.mp (hma_cont t htmem) (δ / 2)
    (half_pos hδ)
  have ht_lt : t < a + 1 := lt_of_le_of_ne htmem.2 htne
  have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Set.Ioo 0 (a + 1 - t) := Ioo_mem_nhdsGT (sub_pos.mpr ht_lt)
  have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Set.Ioo 0 (η / 2) := Ioo_mem_nhdsGT (half_pos hη)
  have h3 : ∀ᶠ h in 𝓝[>] (0 : ℝ), dist (h⁻¹ • (γ (t + h) - γ t)) (v t) < ε / 2 :=
    (HasDerivAt.tendsto_slope_zero_right hdγ).eventually
      (Metric.ball_mem_nhds (v t) (half_pos hε)) |>.mono fun _ hh ↦ Metric.mem_ball.mp hh
  obtain ⟨h, ⟨hh_pos, hhb⟩, ⟨_, hhη⟩, hh_slope⟩ := (h1.and (h2.and h3)).exists
  have hth_mem : t + h ∈ Set.Icc a (a + 1) := ⟨by linarith [htmem.1], by linarith⟩
  have hsub_th : Set.uIcc t (t + h) ⊆ Set.uIcc a (a + 1) := by
    rw [Set.uIcc_of_le (by linarith : t ≤ t + h), Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc htmem.1 hth_mem.2
  have hw_lim : Tendsto (fun k ↦ h⁻¹ • (∫ s in t..(t + h), w_pw (φ k) s)) atTop
      (𝓝 (h⁻¹ • (γ (t + h) - γ t))) := by
    have heq : ∀ k, h⁻¹ • (∫ s in t..(t + h), w_pw (φ k) s) =
        h⁻¹ • (γn (φ k) (t + h) - γn (φ k) t) := fun k ↦ by
      rw [hγn_diff (φ k) t (t + h) htmem hth_mem (by linarith)]
    simp_rw [heq]
    exact ((hunif.tendsto_at hth_mem).sub (hunif.tendsto_at htmem)).const_smul h⁻¹
  have hmem_clos : h⁻¹ • (γ (t + h) - γ t) ∈ closure (Metric.thickening (ε / 2) (K zt)) := by
    refine isClosed_closure.mem_of_tendsto hw_lim ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hma_unif (δ / 2) (half_pos hδ),
      hstep_lim.eventually (gt_mem_nhds (half_pos hη))] with k hk_u hk_h
    have hvol_ne0 : volume (Set.Ioc t (t + h)) ≠ 0 := by
      rw [Real.volume_Ioc, add_sub_cancel_left]; exact (ENNReal.ofReal_pos.mpr hh_pos).ne'
    have hvol_top : volume (Set.Ioc t (t + h)) ≠ ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have hw_thick : ∀ᵐ s ∂(volume.restrict (Set.Ioc t (t + h))),
        w_pw (φ k) s ∈ Metric.thickening (ε / 2) (K zt) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hsmem
      have hsI : s ∈ Set.Icc a (a + 1) := ⟨htmem.1.trans hsmem.1.le, hsmem.2.trans hth_mem.2⟩
      set u : ℝ := tGrid (φ k) (maEulerIdx a (φ k) s)
      have hk_le : maEulerIdx a (φ k) s ≤ φ k + 1 :=
        (maEulerIdx_le a (φ k) s).trans (Nat.le_succ _)
      have hu_mem : u ∈ Set.Icc a (a + 1) := maEulerGrid_mem_Icc a hk_le
      have hsu : dist s u ≤ hstep (φ k) := dist_maEulerGrid_le a (φ k) hsI
      have hst : dist s t ≤ h := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsmem.1.le)]; linarith [hsmem.2]
      have hut : dist u t < η := by
        have htri := dist_triangle u s t
        rw [dist_comm u s] at htri
        linarith
      have hd1 : dist (movingAvgPseudoGrad g p T γ u) zt < δ / 2 := hη_cont hu_mem hut
      have hd2 : dist (movingAvgPseudoGrad g p T (γn (φ k)) u)
          (movingAvgPseudoGrad g p T γ u) < δ / 2 := by
        rw [dist_comm]; exact hk_u u hu_mem
      have hdtot : dist (movingAvgPseudoGrad g p T (γn (φ k)) u) zt < δ :=
        (dist_triangle _ _ _).trans_lt (by linarith)
      exact hK_uhc _ hdtot (hw_mem (φ k) _ hk_le)
    have havg := ((hK.convex zt).thickening (ε / 2)).set_average_mem_closure
      hvol_ne0 hvol_top hw_thick ((hw_int (φ k)).mono_set hsub_th).1
    have havg_eq : ⨍ s in Set.Ioc t (t + h), w_pw (φ k) s ∂volume =
        h⁻¹ • ∫ s in t..(t + h), w_pw (φ k) s := by
      rw [setAverage_eq, Real.volume_real_Ioc_of_le (by linarith : t ≤ t + h),
        add_sub_cancel_left, intervalIntegral.integral_of_le (by linarith : t ≤ t + h)]
    rwa [← havg_eq]
  have hinf1 : Metric.infDist (h⁻¹ • (γ (t + h) - γ t)) (K zt) ≤ ε / 2 := by
    rw [Metric.infDist]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le <| Metric.mem_cthickening_iff.mp <|
      closure_minimal (Metric.thickening_subset_cthickening _ _) Metric.isClosed_cthickening
        hmem_clos
  have hinf2 : Metric.infDist (v t) (K zt) ≤
      Metric.infDist (h⁻¹ • (γ (t + h) - γ t)) (K zt) +
        dist (v t) (h⁻¹ • (γ (t + h) - γ t)) :=
    Metric.infDist_le_infDist_add_dist
  rw [dist_comm] at hinf2
  linarith

/-- **Global Filippov solution existence** for the one-period moving-average sliding-mode NES
closed loop: for every quadratic duopoly game `g`, parameter vector `p`, averaging window `T > 0`,
and initial parameter error `θ̃₀`, there exists a global Filippov solution `θ̃` starting at
`θ̃(0) = θ̃₀`. -/
theorem exists_isMovingAvgSol (g : DuopolyGame) (p : NESParams) {T : ℝ} (hT : 0 < T)
    (θTilde₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ θTilde : ℝ → EuclideanSpace ℝ (Fin 2),
      θTilde 0 = θTilde₀ ∧ IsMovingAvgSol g p T θTilde := by
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  let K : E → Set E := fun z ↦ (gainCLM p.K₁ p.K₂) '' ODE.euclideanSetValuedSgn z
  let StepData (k : ℕ) :=
    { f : ℝ → E // ContinuousOn f (Set.Icc 0 (k : ℝ)) }
  let hinit_data : StepData 0 := ⟨fun _ ↦ θTilde₀, continuousOn_const⟩
  let nextStep (k : ℕ) (d : StepData k) : StepData (k + 1) :=
    let h := exists_movingAvg_unit_ext g p hT (Nat.cast_nonneg k) d.2
    ⟨h.choose, by simpa only [Nat.cast_add, Nat.cast_one] using h.choose_spec.2.1⟩
  let seq : ∀ k : ℕ, StepData k := Nat.rec hinit_data nextStep
  let σ (k : ℕ) : ℝ → E := (seq k).1
  have hσ_zero : ∀ t ≤ 0, σ 0 t = θTilde₀ := fun _ _ ↦ rfl
  have hσ_succ_agree : ∀ k : ℕ, ∀ t ≤ (k : ℝ), σ (k + 1) t = σ k t := fun k t ht ↦
    (exists_movingAvg_unit_ext g p hT (Nat.cast_nonneg k) (seq k).2).choose_spec.1 t ht
  have hσ_succ_ac : ∀ k : ℕ, ODE.IsAbsolutelyContinuousOn (σ (k + 1)) (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
    fun k ↦ by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (exists_movingAvg_unit_ext g p hT (Nat.cast_nonneg k) (seq k).2).choose_spec.2.2.1
  have hσ_succ_ae : ∀ k : ℕ,
      ∀ᵐ t ∂(volume.restrict (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ))),
        deriv (σ (k + 1)) t ∈ K (movingAvgPseudoGrad g p T (σ (k + 1)) t) := fun k ↦ by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (exists_movingAvg_unit_ext g p hT (Nat.cast_nonneg k) (seq k).2).choose_spec.2.2.2
  have hσ_agree : ∀ k m : ℕ, k ≤ m → ∀ t ≤ (k : ℝ), σ m t = σ k t := by
    intro k m hkm
    induction m with
    | zero =>
      have hk0 : k = 0 := Nat.le_zero.mp hkm
      subst hk0; intro t _; rfl
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
      · intro t _; rfl
      · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
        intro t ht
        have hkmr : (k : ℝ) ≤ m := by exact_mod_cast hkm'
        rw [hσ_succ_agree m t (ht.trans hkmr), ih hkm' t ht]
  let θTilde : ℝ → E := fun t ↦ if t ≤ 0 then θTilde₀ else σ (⌊t⌋₊ + 1) t
  have hθ_zero : θTilde 0 = θTilde₀ := ite_eq_left le_rfl
  have hθ_agree : ∀ k : ℕ, ∀ t ≤ (k : ℝ), θTilde t = σ k t := by
    intro k t ht
    by_cases ht0 : t ≤ 0
    · rw [show θTilde t = θTilde₀ from ite_eq_left ht0, hσ_agree 0 k (Nat.zero_le k) t
        (by simpa using ht0), hσ_zero t ht0]
    · push Not at ht0
      rw [show θTilde t = σ (⌊t⌋₊ + 1) t from ite_eq_right (not_le_of_gt ht0)]
      have hfl_le : ⌊t⌋₊ ≤ k := Nat.floor_le_of_le ht
      rcases eq_or_lt_of_le hfl_le with hEq | hLt
      · have htk : (k : ℝ) ≤ t := by
          have := Nat.floor_le ht0.le; rwa [hEq] at this
        have hteq : t = (k : ℝ) := le_antisymm ht htk
        subst hteq
        rw [hEq, hσ_succ_agree k (k : ℝ) le_rfl]
      · exact (hσ_agree (⌊t⌋₊ + 1) k hLt t (by push_cast; linarith [Nat.lt_floor_add_one t])).symm
  have hθ_nat : ∀ N : ℕ, ODE.IsAbsolutelyContinuousOn θTilde 0 (N : ℝ) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc 0 (N : ℝ))),
        deriv θTilde t ∈ K (movingAvgPseudoGrad g p T θTilde t) := by
    intro N
    induction N with
    | zero =>
      refine ⟨ODE.isAbsolutelyContinuousOn_iff.mpr ⟨0, intervalIntegrable_const, fun t ht ↦ ?_⟩, ?_⟩
      · have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
        subst ht0; simp
      · have hzero : volume (Set.Icc (0 : ℝ) ((0 : ℕ) : ℝ)) = 0 := by simp
        rw [Measure.restrict_eq_zero.mpr hzero]
        simp
    | succ N ih =>
      obtain ⟨hacN, haeN⟩ := ih
      have hstep_ac : ODE.IsAbsolutelyContinuousOn θTilde (N : ℝ) ((N + 1 : ℕ) : ℝ) := by
        obtain ⟨v, hv_int, hv_rep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp (hσ_succ_ac N)
        refine ODE.isAbsolutelyContinuousOn_iff.mpr ⟨v, hv_int, fun t ht ↦ ?_⟩
        rw [hθ_agree (N + 1) t ht.2, hθ_agree (N + 1) (N : ℝ) (by push_cast; linarith)]
        exact hv_rep t ht
      have hac_next : ODE.IsAbsolutelyContinuousOn θTilde 0 ((N + 1 : ℕ) : ℝ) := by
        obtain ⟨v1, hv1_int, hv1_rep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hacN
        obtain ⟨v2, hv2_int, hv2_rep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hstep_ac
        let v : ℝ → E := fun s ↦ if s ≤ (N : ℝ) then v1 s else v2 s
        have hIcc1 : Set.Icc (0 : ℝ) (N : ℝ) ⊆ Set.Icc (0 : ℝ) ((N + 1 : ℕ) : ℝ) :=
          Set.Icc_subset_Icc_right (by push_cast; linarith)
        have hv_int1 : IntervalIntegrable v volume 0 (N : ℝ) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg N)] at hv1_int ⊢
          exact hv1_int.congr_fun (fun s hs ↦ (ite_eq_left hs.2).symm) measurableSet_Ioc
        have hv_int2 : IntervalIntegrable v volume (N : ℝ) ((N + 1 : ℕ) : ℝ) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)]
            at hv2_int ⊢
          exact hv2_int.congr_fun (fun s hs ↦ (ite_eq_right (not_le_of_gt hs.1)).symm)
            measurableSet_Ioc
        have hv_int : IntervalIntegrable v volume 0 ((N + 1 : ℕ) : ℝ) :=
          hv_int1.trans hv_int2
        refine ODE.isAbsolutelyContinuousOn_iff.mpr ⟨v, hv_int, fun t ht ↦ ?_⟩
        by_cases htN : t ≤ (N : ℝ)
        · have hcongr : ∫ s in (0 : ℝ)..t, v s = ∫ s in (0 : ℝ)..t, v1 s := by
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards with s hs
            rw [Set.uIoc_of_le ht.1] at hs
            exact ite_eq_left (hs.2.trans htN)
          rw [hcongr]
          exact hv1_rep t ⟨ht.1, htN⟩
        · push Not at htN
          have hsub1 : Set.uIcc (0 : ℝ) (N : ℝ) ⊆ Set.uIcc (0 : ℝ) ((N + 1 : ℕ) : ℝ) := by
            rw [Set.uIcc_of_le (Nat.cast_nonneg N), Set.uIcc_of_le (by positivity)]
            exact hIcc1
          have hsub2 : Set.uIcc (N : ℝ) t ⊆ Set.uIcc (N : ℝ) ((N + 1 : ℕ) : ℝ) := by
            rw [Set.uIcc_of_le htN.le, Set.uIcc_of_le (by push_cast; linarith)]
            exact Set.Icc_subset_Icc_right ht.2
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (hv_int.mono_set hsub1) (hv_int2.mono_set hsub2)
          have hc1 : ∫ s in (0 : ℝ)..(N : ℝ), v s = ∫ s in (0 : ℝ)..(N : ℝ), v1 s := by
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards with s hs
            rw [Set.uIoc_of_le (Nat.cast_nonneg N)] at hs
            exact ite_eq_left hs.2
          have hc2 : ∫ s in (N : ℝ)..t, v s = ∫ s in (N : ℝ)..t, v2 s := by
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards with s hs
            rw [Set.uIoc_of_le htN.le] at hs
            exact ite_eq_right (not_le_of_gt hs.1)
          rw [← hadj, hc1, hc2, ← add_assoc, ← hv1_rep (N : ℝ) ⟨Nat.cast_nonneg N, le_rfl⟩]
          exact hv2_rep t ⟨htN.le, ht.2⟩
      have hae_step : ∀ᵐ t ∂(volume.restrict (Set.Icc (N : ℝ) ((N + 1 : ℕ) : ℝ))),
          deriv θTilde t ∈ K (movingAvgPseudoGrad g p T θTilde t) := by
        have hne_end : ∀ᵐ t ∂(volume.restrict (Set.Icc (N : ℝ) ((N + 1 : ℕ) : ℝ))),
            t ≠ (N : ℝ) ∧ t ≠ ((N + 1 : ℕ) : ℝ) := by
          rw [ae_restrict_iff' measurableSet_Icc]
          have h1 : ∀ᵐ t : ℝ, t ≠ (N : ℝ) := by simp [ae_iff, measure_singleton]
          have h2 : ∀ᵐ t : ℝ, t ≠ ((N + 1 : ℕ) : ℝ) := by simp [ae_iff, measure_singleton]
          filter_upwards [h1, h2] with t ht1 ht2 _
          exact ⟨ht1, ht2⟩
        filter_upwards [hσ_succ_ae N, ae_restrict_mem measurableSet_Icc, hne_end] with
          t hmem ht ⟨hne1, hne2⟩
        have hopen : Set.Ioo (N : ℝ) ((N + 1 : ℕ) : ℝ) ∈ 𝓝 t :=
          isOpen_Ioo.mem_nhds ⟨lt_of_le_of_ne ht.1 hne1.symm, lt_of_le_of_ne ht.2 hne2⟩
        have heq_nhds : θTilde =ᶠ[𝓝 t] σ (N + 1) :=
          Filter.eventually_of_mem hopen fun s hs ↦ hθ_agree (N + 1) s hs.2.le
        have hderiv_eq : deriv θTilde t = deriv (σ (N + 1)) t := heq_nhds.deriv_eq
        have hma_eq : movingAvgPseudoGrad g p T θTilde t =
            movingAvgPseudoGrad g p T (σ (N + 1)) t :=
          movingAvgPseudoGrad_congr_le g p hT.le ((Nat.cast_nonneg N).trans ht.1) fun s hs ↦
            hθ_agree (N + 1) s (hs.trans ht.2)
        rw [hderiv_eq, hma_eq]
        exact hmem
      have hae_next : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 ((N + 1 : ℕ) : ℝ))),
          deriv θTilde t ∈ K (movingAvgPseudoGrad g p T θTilde t) := by
        rw [← Set.Icc_union_Icc_eq_Icc (Nat.cast_nonneg N) (by push_cast; linarith),
          ae_restrict_union_iff]
        exact ⟨haeN, hae_step⟩
      exact ⟨hac_next, hae_next⟩
  refine ⟨θTilde, hθ_zero, isMovingAvgSol_iff.mpr ⟨fun tEnd htEnd ↦ ?_, fun tEnd htEnd ↦ ?_⟩⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt tEnd
    exact (hθ_nat N).1.mono le_rfl htEnd hN.le
  · obtain ⟨N, hN⟩ := exists_nat_gt tEnd
    exact ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right hN.le) (hθ_nat N).2

end

end Papers.arxiv_2405_15762
