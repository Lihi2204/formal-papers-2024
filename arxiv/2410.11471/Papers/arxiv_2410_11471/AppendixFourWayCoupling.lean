module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Ankit Gupta, Mustafa
   Khammash, "Unbiased Estimation of Second-Order Parameter Sensitivities for Stochastic
   Reaction Networks", arXiv:2410.11471, https://arxiv.org/abs/2410.11471, DOI:
   https://doi.org/10.1137/24m1710097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11471.FirstOrderSensitivity
public import Papers.arxiv_2410_11471.MomentBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Appendix Four-Way Split Coupling and Jump-Time Sensitivity Equivalence

Formalization of the Appendix four-way split coupling construction and Step 2 of the proof of
Theorem 3.1 from Badolle–Gupta–Khammash (`arXiv:2410.11471`,
`main.tex`, Appendix lines 1068–1313) under standard Lean axioms:

1. **Four-way split coupling (`main.tex:1068-1105`)**: `fourWayBit`,
   `ReactionNetwork.fourWayCouplingJumpMap`, `ReactionNetwork.fourWayCouplingRate`,
   `ReactionNetwork.fourWayCouplingRate_nonneg`,
   `ReactionNetwork.sum_fourWayCouplingRate_marginal`, and
   `ReactionNetwork.jumpOp_fourWayCoupling_coord`.
2. **Diagonal splitting regimes and Taylor asymptotics (`main.tex:1157-1233`)**:
   `ReactionNetwork.fourWayCouplingSingletonRate`,
   `ReactionNetwork.fourWayCouplingDiagTotalRate`,
   `ReactionNetwork.fourWayCouplingSingletonRate_eq_abs`, the four exclusive sign regimes of
   `\label{eq:state_at_splitting_time}`, `ReactionNetwork.tendsto_stencil_secondDiff`,
   `ReactionNetwork.tendsto_fourWayCouplingSingletonRate_div_sq`,
   and `ReactionNetwork.tendsto_fourWayCouplingDiagTotalRate`.
3. **Four-way coupled chain law and non-explosion**: `sumPopLyapunov`,
   `ReactionNetwork.fourWayCouplingLaw`, and
   `ReactionNetwork.ae_jumpCountAt_lt_top_fourWayCoupling`.
See `AppendixStepTwo.lean` for Step 2 and joint non-vacuity
witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval NNReal Topology

namespace Papers.arxiv_2410_11471

/-! ### 1. Four-Way Split Coupling Rates, Jump Map, Marginals, and Generator -/

/-- Coordinate bit selector for four-way coupling channel indicators
`b = (b₁, b₂, b₃, b₄) ∈ {0, 1}^4`. -/
def fourWayBit (b : Bool × Bool × Bool × Bool) : Fin 4 → Bool
  | 0 => b.1
  | 1 => b.2.1
  | 2 => b.2.2.1
  | 3 => b.2.2.2

@[simp, grind =] theorem fourWayBit_zero (b : Bool × Bool × Bool × Bool) :
    fourWayBit b 0 = b.1 := by rfl
@[simp, grind =] theorem fourWayBit_one (b : Bool × Bool × Bool × Bool) :
    fourWayBit b 1 = b.2.1 := by rfl
@[simp, grind =] theorem fourWayBit_two (b : Bool × Bool × Bool × Bool) :
    fourWayBit b 2 = b.2.2.1 := by rfl
@[simp, grind =] theorem fourWayBit_three (b : Bool × Bool × Bool × Bool) :
    fourWayBit b 3 = b.2.2.2 := by rfl

private lemma sum_bool4 (f : Bool × Bool × Bool × Bool → ℝ) :
    (∑ b : Bool × Bool × Bool × Bool, f b) =
      f (true, true, true, true) + f (true, true, true, false) +
      f (true, true, false, true) + f (true, true, false, false) +
      f (true, false, true, true) + f (true, false, true, false) +
      f (true, false, false, true) + f (true, false, false, false) +
      f (false, true, true, true) + f (false, true, true, false) +
      f (false, true, false, true) + f (false, true, false, false) +
      f (false, false, true, true) + f (false, false, true, false) +
      f (false, false, false, true) + f (false, false, false, false) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

namespace ReactionNetwork

variable {N M d : ℕ}

/-- Jump map of the four-way split coupling on `Fin 4 → (Fin N → ℕ)` indexed by
`(k, b) : Fin M × (Bool × Bool × Bool × Bool)`: coordinate `q : Fin 4` fires reaction `k` iff
the `q`-th bit of `b` is `true`. -/
def fourWayCouplingJumpMap (net : ReactionNetwork N M d)
    (c : Fin M × (Bool × Bool × Bool × Bool)) (xhat : Fin 4 → (Fin N → ℕ)) :
    Fin 4 → (Fin N → ℕ) :=
  fun q ↦ if fourWayBit c.2 q then net.srnJumpMap c.1 (xhat q) else xhat q

theorem fourWayCouplingJumpMap_def (net : ReactionNetwork N M d) :
    net.fourWayCouplingJumpMap =
      fun c xhat q ↦ if fourWayBit c.2 q then net.srnJumpMap c.1 (xhat q) else xhat q := by rfl

@[simp, grind =]
theorem fourWayCouplingJumpMap_apply (net : ReactionNetwork N M d)
    (c : Fin M × (Bool × Bool × Bool × Bool)) (xhat : Fin 4 → (Fin N → ℕ)) (q : Fin 4) :
    net.fourWayCouplingJumpMap c xhat q =
      if fourWayBit c.2 q then net.srnJumpMap c.1 (xhat q) else xhat q := by rfl

/-- Channel-rate formula $\Lambda_{k, b}$ (`main.tex:1079-1089`) for four marginal propensities. -/
def splitRateFormula (a₁ a₂ a₃ a₄ : ℝ) : Bool × Bool × Bool × Bool → ℝ
  | (true, true, true, true) => min (min a₁ a₂) (min a₃ a₄)
  | (true, true, false, false) => min a₁ a₂ - min (min a₁ a₂) (min a₃ a₄)
  | (false, false, true, true) => min a₃ a₄ - min (min a₁ a₂) (min a₃ a₄)
  | (true, false, true, false) => min (a₁ - min a₁ a₂) (a₃ - min a₃ a₄)
  | (false, true, false, true) => min (a₂ - min a₁ a₂) (a₄ - min a₃ a₄)
  | (true, false, false, false) => (a₁ - min a₁ a₂) - min (a₁ - min a₁ a₂) (a₃ - min a₃ a₄)
  | (false, true, false, false) => (a₂ - min a₁ a₂) - min (a₂ - min a₁ a₂) (a₄ - min a₃ a₄)
  | (false, false, true, false) => (a₃ - min a₃ a₄) - min (a₁ - min a₁ a₂) (a₃ - min a₃ a₄)
  | (false, false, false, true) => (a₄ - min a₃ a₄) - min (a₂ - min a₁ a₂) (a₄ - min a₃ a₄)
  | _ => 0

/-- Channel rate $\Lambda_{k, b}(\hat{x})$ of the four-way split coupling (`main.tex:1079-1089`)
evaluated at the four-point parameter stencil `fdParamStencil θ i j ε`. -/
def fourWayCouplingRate (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (i j : Fin d) (ε : ℝ)
    (c : Fin M × (Bool × Bool × Bool × Bool)) (xhat : Fin 4 → (Fin N → ℕ)) : ℝ :=
  splitRateFormula
    (net.propensity c.1 (xhat 0) (fdParamStencil θ i j ε 0))
    (net.propensity c.1 (xhat 1) (fdParamStencil θ i j ε 1))
    (net.propensity c.1 (xhat 2) (fdParamStencil θ i j ε 2))
    (net.propensity c.1 (xhat 3) (fdParamStencil θ i j ε 3)) c.2

theorem fourWayCouplingRate_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (i j : Fin d)
    (ε : ℝ) (c : Fin M × (Bool × Bool × Bool × Bool)) (xhat : Fin 4 → (Fin N → ℕ)) :
    net.fourWayCouplingRate θ i j ε c xhat =
      splitRateFormula
        (net.propensity c.1 (xhat 0) (fdParamStencil θ i j ε 0))
        (net.propensity c.1 (xhat 1) (fdParamStencil θ i j ε 1))
        (net.propensity c.1 (xhat 2) (fdParamStencil θ i j ε 2))
        (net.propensity c.1 (xhat 3) (fdParamStencil θ i j ε 3)) c.2 := by rfl

/-- Nonnegativity of all four-way split coupling channel rates whenever the marginal propensities
at `fdParamStencil θ i j ε` are nonnegative. -/
theorem fourWayCouplingRate_nonneg (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (i j : Fin d) (ε : ℝ)
    (hnn : ∀ q : Fin 4, ∀ k x, 0 ≤ net.propensity k x (fdParamStencil θ i j ε q))
    (c : Fin M × (Bool × Bool × Bool × Bool)) (xhat : Fin 4 → (Fin N → ℕ)) :
    0 ≤ net.fourWayCouplingRate θ i j ε c xhat := by
  rcases c with ⟨k, b₁, b₂, b₃, b₄⟩
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;>
    dsimp [fourWayCouplingRate, splitRateFormula] <;>
    first
    | exact le_rfl
    | exact le_min (le_min (hnn 0 _ _) (hnn 1 _ _)) (le_min (hnn 2 _ _) (hnn 3 _ _))
    | exact le_min (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_left _ _))
    | exact le_min (sub_nonneg.mpr (min_le_right _ _)) (sub_nonneg.mpr (min_le_right _ _))
    | exact sub_nonneg.mpr (min_le_left _ _)
    | exact sub_nonneg.mpr (min_le_right _ _)

/-- Marginal rate consistency (`main.tex:1093-1097`): for every reaction `k` and coordinate
`q : Fin 4`, summing `fourWayCouplingRate` over all channels `b` active at `q` recovers
$\lambda_k(x_q, \theta_q^\varepsilon)$. -/
theorem sum_fourWayCouplingRate_marginal (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (i j : Fin d) (ε : ℝ) (k : Fin M) (q : Fin 4) (xhat : Fin 4 → (Fin N → ℕ)) :
    (∑ b : Bool × Bool × Bool × Bool,
      if fourWayBit b q then net.fourWayCouplingRate θ i j ε (k, b) xhat else 0) =
      net.propensity k (xhat q) (fdParamStencil θ i j ε q) := by
  rw [sum_bool4]
  fin_cases q <;>
    [change _ = net.propensity k (xhat 0) (fdParamStencil θ i j ε 0);
     change _ = net.propensity k (xhat 1) (fdParamStencil θ i j ε 1);
     change _ = net.propensity k (xhat 2) (fdParamStencil θ i j ε 2);
     change _ = net.propensity k (xhat 3) (fdParamStencil θ i j ε 3)] <;>
    simp only [fourWayCouplingRate, splitRateFormula, fourWayBit, ↓reduceIte,
      Bool.false_eq_true, add_zero] <;>
    ring

/-- Coordinate generator consistency (`main.tex:1104`): evaluating the four-way coupled generator
on a coordinate observable `xhat ↦ f (xhat q)` yields the `q`-th marginal SRN generator
$(\mathbb{A}_{\theta_q^\varepsilon} f)(x_q)$. -/
theorem jumpOp_fourWayCoupling_coord (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (i j : Fin d) (ε : ℝ) (q : Fin 4) (f : (Fin N → ℕ) → ℝ)
    (xhat : Fin 4 → (Fin N → ℕ)) :
    jumpOp net.fourWayCouplingJumpMap (net.fourWayCouplingRate θ i j ε)
        (fun y ↦ f (y q)) xhat =
      net.srnGenerator (fdParamStencil θ i j ε q) f (xhat q) := by
  rw [jumpOp_apply, srnGenerator_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : ∀ b : Bool × Bool × Bool × Bool,
      net.fourWayCouplingRate θ i j ε (k, b) xhat *
          (f (net.fourWayCouplingJumpMap (k, b) xhat q) - f (xhat q)) =
        (if fourWayBit b q then net.fourWayCouplingRate θ i j ε (k, b) xhat else 0) *
          stateDiff (net.stoich k) f (xhat q) := fun b ↦ by
    rw [fourWayCouplingJumpMap_apply]
    by_cases hbq : fourWayBit b q = true
    · simp [hbq, stateDiff_apply, srnJumpMap_apply]
    · have hf : fourWayBit b q = false := Bool.eq_false_iff.mpr hbq
      simp [hf]
  simp_rw [hterm, ← Finset.sum_mul, net.sum_fourWayCouplingRate_marginal]

/-! ### 2. Diagonal Splitting Rates, Sign Regimes, and Taylor Asymptotics -/

/-- Total singleton splitting rate $n_k(x, \hat{\theta})$ along the diagonal
$\hat{x} = (x, x, x, x)$ (`main.tex:1160`). -/
def fourWayCouplingSingletonRate (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (i j : Fin d) (ε : ℝ) (k : Fin M) (x : Fin N → ℕ) : ℝ :=
  let xhat : Fin 4 → (Fin N → ℕ) := fun _ ↦ x
  net.fourWayCouplingRate θ i j ε (k, (true, false, false, false)) xhat +
    net.fourWayCouplingRate θ i j ε (k, (false, true, false, false)) xhat +
    net.fourWayCouplingRate θ i j ε (k, (false, false, true, false)) xhat +
    net.fourWayCouplingRate θ i j ε (k, (false, false, false, true)) xhat

theorem fourWayCouplingSingletonRate_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (i j : Fin d) (ε : ℝ) (k : Fin M) (x : Fin N → ℕ) :
    net.fourWayCouplingSingletonRate θ i j ε k x =
      let xhat : Fin 4 → (Fin N → ℕ) := fun _ ↦ x
      net.fourWayCouplingRate θ i j ε (k, (true, false, false, false)) xhat +
        net.fourWayCouplingRate θ i j ε (k, (false, true, false, false)) xhat +
        net.fourWayCouplingRate θ i j ε (k, (false, false, true, false)) xhat +
        net.fourWayCouplingRate θ i j ε (k, (false, false, false, true)) xhat := by rfl

/-- Total jump rate $r(x, \hat{\theta}, \varepsilon)$ of the four-way split coupling along the
diagonal $\hat{x} = (x, x, x, x)$ (`main.tex:1157`). -/
def fourWayCouplingDiagTotalRate (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (i j : Fin d) (ε : ℝ) (x : Fin N → ℕ) : ℝ :=
  totalJumpRate (net.fourWayCouplingRate θ i j ε) (fun _ ↦ x)

theorem fourWayCouplingDiagTotalRate_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (i j : Fin d) (ε : ℝ) (x : Fin N → ℕ) :
    net.fourWayCouplingDiagTotalRate θ i j ε x =
      totalJumpRate (net.fourWayCouplingRate θ i j ε) (fun _ ↦ x) := by rfl

/-- Decomposition of the diagonal total jump rate into coupled channels plus singleton splitting
rates `fourWayCouplingSingletonRate` (`main.tex:1157`). -/
theorem fourWayCouplingDiagTotalRate_eq_sum (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (i j : Fin d) (ε : ℝ) (x : Fin N → ℕ) :
    net.fourWayCouplingDiagTotalRate θ i j ε x =
      ∑ k : Fin M,
        (net.fourWayCouplingRate θ i j ε (k, (true, true, true, true)) (fun _ ↦ x) +
         net.fourWayCouplingRate θ i j ε (k, (true, true, false, false)) (fun _ ↦ x) +
         net.fourWayCouplingRate θ i j ε (k, (false, false, true, true)) (fun _ ↦ x) +
         net.fourWayCouplingRate θ i j ε (k, (true, false, true, false)) (fun _ ↦ x) +
         net.fourWayCouplingRate θ i j ε (k, (false, true, false, true)) (fun _ ↦ x) +
         net.fourWayCouplingSingletonRate θ i j ε k x) := by
  rw [fourWayCouplingDiagTotalRate_def, totalJumpRate_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_bool4, fourWayCouplingSingletonRate_def]
  simp only [fourWayCouplingRate, splitRateFormula]
  ring

private lemma singleton_sum_eq_abs (a₁ a₂ a₃ a₄ : ℝ) :
    let m₁₂ := min a₁ a₂
    let m₃₄ := min a₃ a₄
    let c₁₀₁₀ := min (a₁ - m₁₂) (a₃ - m₃₄)
    let c₀₁₀₁ := min (a₂ - m₁₂) (a₄ - m₃₄)
    ((a₁ - m₁₂) - c₁₀₁₀) + ((a₂ - m₁₂) - c₀₁₀₁) +
      ((a₃ - m₃₄) - c₁₀₁₀) + ((a₄ - m₃₄) - c₀₁₀₁) =
      |(a₁ - a₂) - (a₃ - a₄)| := by
  dsimp only
  rcases le_total a₁ a₂ with h12 | h12 <;> rcases le_total a₃ a₄ with h34 | h34
  · rw [min_eq_left h12, min_eq_left h34, sub_self, sub_self, min_self]
    rcases le_total (a₁ - a₂) (a₃ - a₄) with h | h
    · rw [min_eq_right (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_left (by linarith), abs_of_nonneg (by linarith)]; ring
  · rw [min_eq_left h12, min_eq_right h34, sub_self, sub_self,
      min_eq_left (by linarith), min_eq_right (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h12, min_eq_left h34, sub_self, sub_self,
      min_eq_right (by linarith), min_eq_left (by linarith), abs_of_nonneg (by linarith)]; ring
  · rw [min_eq_right h12, min_eq_right h34, sub_self, sub_self, min_self]
    rcases le_total (a₁ - a₂) (a₃ - a₄) with h | h
    · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring

/-- Exact identity for the total singleton splitting rate:
$n_k(x, \hat{\theta}) = |(\lambda_{k,1}(x) - \lambda_{k,2}(x)) -
(\lambda_{k,3}(x) - \lambda_{k,4}(x))|$. -/
theorem fourWayCouplingSingletonRate_eq_abs (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (i j : Fin d) (ε : ℝ) (k : Fin M) (x : Fin N → ℕ) :
    net.fourWayCouplingSingletonRate θ i j ε k x =
      |(net.propensity k x (fdParamStencil θ i j ε 0) -
          net.propensity k x (fdParamStencil θ i j ε 1)) -
        (net.propensity k x (fdParamStencil θ i j ε 2) -
          net.propensity k x (fdParamStencil θ i j ε 3))| := by
  rw [fourWayCouplingSingletonRate_def]
  simp only [fourWayCouplingRate, splitRateFormula]
  exact singleton_sum_eq_abs _ _ _ _

/-- Diagonal splitting Regime 1 (`eq:state_at_splitting_time`, case 1): when
$\lambda_{k,1} > \lambda_{k,2}$, $\lambda_{k,3} > \lambda_{k,4}$, and
$(\lambda_{k,1} - \lambda_{k,2}) > (\lambda_{k,3} - \lambda_{k,4})$, channel `(1,0,0,0)` is
strictly positive, all other singleton channels vanish, and
$n_k = (\lambda_{k,1} - \lambda_{k,2}) - (\lambda_{k,3} - \lambda_{k,4})$. -/
theorem fourWayCoupling_splitting_regime_one (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (i j : Fin d) (ε : ℝ) (k : Fin M) (x : Fin N → ℕ)
    (h12 : net.propensity k x (fdParamStencil θ i j ε 1) <
      net.propensity k x (fdParamStencil θ i j ε 0))
    (h34 : net.propensity k x (fdParamStencil θ i j ε 3) <
      net.propensity k x (fdParamStencil θ i j ε 2))
    (hdiff : net.propensity k x (fdParamStencil θ i j ε 2) -
        net.propensity k x (fdParamStencil θ i j ε 3) <
      net.propensity k x (fdParamStencil θ i j ε 0) -
        net.propensity k x (fdParamStencil θ i j ε 1)) :
    0 < net.fourWayCouplingRate θ i j ε (k, (true, false, false, false)) (fun _ ↦ x) ∧
    net.fourWayCouplingRate θ i j ε (k, (false, true, false, false)) (fun _ ↦ x) = 0 ∧
    net.fourWayCouplingRate θ i j ε (k, (false, false, true, false)) (fun _ ↦ x) = 0 ∧
    net.fourWayCouplingRate θ i j ε (k, (false, false, false, true)) (fun _ ↦ x) = 0 ∧
    net.fourWayCouplingSingletonRate θ i j ε k x =
      (net.propensity k x (fdParamStencil θ i j ε 0) -
        net.propensity k x (fdParamStencil θ i j ε 1)) -
      (net.propensity k x (fdParamStencil θ i j ε 2) -
        net.propensity k x (fdParamStencil θ i j ε 3)) := by
  simp only [fourWayCouplingRate, splitRateFormula, fourWayCouplingSingletonRate_def]
  rw [min_eq_right h12.le, min_eq_right h34.le, sub_self, sub_self, min_self,
    min_eq_right hdiff.le]
  refine ⟨by linarith, by ring, by ring, by ring, by ring⟩

/-- Diagonal splitting Regime 2 (`eq:state_at_splitting_time`, case 2): when
$\lambda_{k,1} > \lambda_{k,2}$, $\lambda_{k,3} > \lambda_{k,4}$, and
$(\lambda_{k,1} - \lambda_{k,2}) < (\lambda_{k,3} - \lambda_{k,4})$, channel `(0,0,1,0)` is
strictly positive, all other singleton channels vanish, and
$n_k = -((\lambda_{k,1} - \lambda_{k,2}) - (\lambda_{k,3} - \lambda_{k,4}))$. -/
theorem fourWayCoupling_splitting_regime_two (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (i j : Fin d) (ε : ℝ) (k : Fin M) (x : Fin N → ℕ)
    (h12 : net.propensity k x (fdParamStencil θ i j ε 1) <
      net.propensity k x (fdParamStencil θ i j ε 0))
    (h34 : net.propensity k x (fdParamStencil θ i j ε 3) <
      net.propensity k x (fdParamStencil θ i j ε 2))
    (hdiff : net.propensity k x (fdParamStencil θ i j ε 0) -
        net.propensity k x (fdParamStencil θ i j ε 1) <
      net.propensity k x (fdParamStencil θ i j ε 2) -
        net.propensity k x (fdParamStencil θ i j ε 3)) :
    0 < net.fourWayCouplingRate θ i j ε (k, (false, false, true, false)) (fun _ ↦ x) ∧
    net.fourWayCouplingRate θ i j ε (k, (true, false, false, false)) (fun _ ↦ x) = 0 ∧
    net.fourWayCouplingRate θ i j ε (k, (false, true, false, false)) (fun _ ↦ x) = 0 ∧
    net.fourWayCouplingRate θ i j ε (k, (false, false, false, true)) (fun _ ↦ x) = 0 ∧
    net.fourWayCouplingSingletonRate θ i j ε k x =
      -((net.propensity k x (fdParamStencil θ i j ε 0) -
          net.propensity k x (fdParamStencil θ i j ε 1)) -
        (net.propensity k x (fdParamStencil θ i j ε 2) -
          net.propensity k x (fdParamStencil θ i j ε 3))) := by
  simp only [fourWayCouplingRate, splitRateFormula, fourWayCouplingSingletonRate_def]
  rw [min_eq_right h12.le, min_eq_right h34.le, sub_self, sub_self, min_self,
    min_eq_left hdiff.le]
  refine ⟨by linarith, by ring, by ring, by ring, by ring⟩

/-- Diagonal splitting Regime 3 (`eq:state_at_splitting_time`, case 3): when
$\lambda_{k,1} < \lambda_{k,2}$, $\lambda_{k,3} < \lambda_{k,4}$, and
$(\lambda_{k,1} - \lambda_{k,2}) < (\lambda_{k,3} - \lambda_{k,4})$, channel `(0,1,0,0)` is
strictly positive, all other singleton channels vanish, and
$n_k = -((\lambda_{k,1} - \lambda_{k,2}) - (\lambda_{k,3} - \lambda_{k,4}))$. -/
theorem fourWayCoupling_splitting_regime_three (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (i j : Fin d) (ε : ℝ) (k : Fin M) (x : Fin N → ℕ)
    (h12 : net.propensity k x (fdParamStencil θ i j ε 0) <
      net.propensity k x (fdParamStencil θ i j ε 1))
    (h34 : net.propensity k x (fdParamStencil θ i j ε 2) <
      net.propensity k x (fdParamStencil θ i j ε 3))
    (hdiff : net.propensity k x (fdParamStencil θ i j ε 0) -
        net.propensity k x (fdParamStencil θ i j ε 1) <
      net.propensity k x (fdParamStencil θ i j ε 2) -
        net.propensity k x (fdParamStencil θ i j ε 3)) :
    0 < net.fourWayCouplingRate θ i j ε (k, (false, true, false, false)) (fun _ ↦ x) ∧
    net.fourWayCouplingRate θ i j ε (k, (true, false, false, false)) (fun _ ↦ x) = 0 ∧
    net.fourWayCouplingRate θ i j ε (k, (false, false, true, false)) (fun _ ↦ x) = 0 ∧
    net.fourWayCouplingRate θ i j ε (k, (false, false, false, true)) (fun _ ↦ x) = 0 ∧
    net.fourWayCouplingSingletonRate θ i j ε k x =
      -((net.propensity k x (fdParamStencil θ i j ε 0) -
          net.propensity k x (fdParamStencil θ i j ε 1)) -
        (net.propensity k x (fdParamStencil θ i j ε 2) -
          net.propensity k x (fdParamStencil θ i j ε 3))) := by
  have hneg : net.propensity k x (fdParamStencil θ i j ε 3) -
      net.propensity k x (fdParamStencil θ i j ε 2) ≤
      net.propensity k x (fdParamStencil θ i j ε 1) -
      net.propensity k x (fdParamStencil θ i j ε 0) := by linarith
  simp only [fourWayCouplingRate, splitRateFormula, fourWayCouplingSingletonRate_def]
  rw [min_eq_left h12.le, min_eq_left h34.le, sub_self, sub_self, min_self, min_eq_right hneg]
  refine ⟨by linarith, by ring, by ring, by ring, by ring⟩

/-- Diagonal splitting Regime 4 (`eq:state_at_splitting_time`, case 4): when
$\lambda_{k,1} < \lambda_{k,2}$, $\lambda_{k,3} < \lambda_{k,4}$, and
$(\lambda_{k,1} - \lambda_{k,2}) > (\lambda_{k,3} - \lambda_{k,4})$, channel `(0,0,0,1)` is
strictly positive, all other singleton channels vanish, and
$n_k = (\lambda_{k,1} - \lambda_{k,2}) - (\lambda_{k,3} - \lambda_{k,4})$. -/
theorem fourWayCoupling_splitting_regime_four (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (i j : Fin d) (ε : ℝ) (k : Fin M) (x : Fin N → ℕ)
    (h12 : net.propensity k x (fdParamStencil θ i j ε 0) <
      net.propensity k x (fdParamStencil θ i j ε 1))
    (h34 : net.propensity k x (fdParamStencil θ i j ε 2) <
      net.propensity k x (fdParamStencil θ i j ε 3))
    (hdiff : net.propensity k x (fdParamStencil θ i j ε 2) -
        net.propensity k x (fdParamStencil θ i j ε 3) <
      net.propensity k x (fdParamStencil θ i j ε 0) -
        net.propensity k x (fdParamStencil θ i j ε 1)) :
    0 < net.fourWayCouplingRate θ i j ε (k, (false, false, false, true)) (fun _ ↦ x) ∧
    net.fourWayCouplingRate θ i j ε (k, (true, false, false, false)) (fun _ ↦ x) = 0 ∧
    net.fourWayCouplingRate θ i j ε (k, (false, true, false, false)) (fun _ ↦ x) = 0 ∧
    net.fourWayCouplingRate θ i j ε (k, (false, false, true, false)) (fun _ ↦ x) = 0 ∧
    net.fourWayCouplingSingletonRate θ i j ε k x =
      (net.propensity k x (fdParamStencil θ i j ε 0) -
        net.propensity k x (fdParamStencil θ i j ε 1)) -
      (net.propensity k x (fdParamStencil θ i j ε 2) -
        net.propensity k x (fdParamStencil θ i j ε 3)) := by
  have hneg : net.propensity k x (fdParamStencil θ i j ε 1) -
      net.propensity k x (fdParamStencil θ i j ε 0) ≤
      net.propensity k x (fdParamStencil θ i j ε 3) -
      net.propensity k x (fdParamStencil θ i j ε 2) := by linarith
  simp only [fourWayCouplingRate, splitRateFormula, fourWayCouplingSingletonRate_def]
  rw [min_eq_left h12.le, min_eq_left h34.le, sub_self, sub_self, min_self, min_eq_left hneg]
  refine ⟨by linarith, by ring, by ring, by ring, by ring⟩

private lemma exists_line_mvt {g : (Fin d → ℝ) → ℝ} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hg : ContDiffOn ℝ 1 g U) {ξ : Fin d → ℝ} (j : Fin d) (ε : ℝ)
    (hline : ∀ t ∈ Set.Icc (0 : ℝ) 1, ξ + (t * ε) • Pi.single j (1 : ℝ) ∈ U) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      g (ξ + ε • Pi.single j (1 : ℝ)) - g ξ =
        ε * partialDeriv j g (ξ + (t * ε) • Pi.single j (1 : ℝ)) := by
  let φ : ℝ → ℝ := fun t ↦ g (ξ + (t * ε) • Pi.single j (1 : ℝ))
  let φ' : ℝ → ℝ := fun t ↦ ε * partialDeriv j g (ξ + (t * ε) • Pi.single j (1 : ℝ))
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hx := hline t ht
    have hfderiv : HasFDerivAt g (fderiv ℝ g (ξ + (t * ε) • Pi.single j (1 : ℝ)))
        (ξ + (t * ε) • Pi.single j (1 : ℝ)) :=
      ((hg.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    have hcurve : HasDerivAt (fun s : ℝ ↦ ξ + (s * ε) • (Pi.single j (1 : ℝ) : Fin d → ℝ))
        ((1 * ε) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) t :=
      (((hasDerivAt_id t).mul_const ε).smul_const (Pi.single j (1 : ℝ) : Fin d → ℝ)).const_add ξ
    refine (hfderiv.comp_hasDerivAt t hcurve).congr_deriv ?_
    dsimp only [φ']
    rw [map_smul, one_mul, partialDeriv_eq_fderiv_of_contDiffOn hU hg hx j, smul_eq_mul]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
  refine ⟨c, hc, ?_⟩
  have h1 : φ 1 = g (ξ + ε • Pi.single j (1 : ℝ)) := by simp [φ]
  have h0 : φ 0 = g ξ := by simp [φ]
  rw [h1, h0, sub_zero, div_one] at hslope
  exact hslope.symm

private lemma dist_add_smul_single_lt {d : ℕ} (θ : Fin d → ℝ) (i j : Fin d)
    {a b γ : ℝ} (hγ : 0 < γ) (ha : |a| < γ / 2) (hb : |b| < γ / 2) :
    dist (θ + a • (Pi.single i (1 : ℝ) : Fin d → ℝ) +
      b • (Pi.single j (1 : ℝ) : Fin d → ℝ)) θ < γ := by
  rw [dist_pi_lt_iff hγ]
  intro m
  rw [Real.dist_eq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [add_assoc, add_sub_cancel_left]
  have hi : |a * (Pi.single i (1 : ℝ) : Fin d → ℝ) m| ≤ |a| := by
    rw [abs_mul]
    by_cases hm : m = i <;> simp [hm]
  have hj : |b * (Pi.single j (1 : ℝ) : Fin d → ℝ) m| ≤ |b| := by
    rw [abs_mul]
    by_cases hm : m = j <;> simp [hm]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- First-order finite-difference convergence along the upper stencil edge
$(\lambda_k(x, \theta_1^\varepsilon) - \lambda_k(x, \theta_2^\varepsilon)) / \varepsilon \to
\partial_j \lambda_k(x, \theta)$ (`main.tex:1167`). -/
theorem tendsto_stencil_firstDiff_right (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) {k : Fin M} {x : Fin N → ℕ}
    (hreg : ContDiffOn ℝ 1 (net.propensity k x) U) {θ : Fin d → ℝ} (hθ : θ ∈ U) (i j : Fin d) :
    Tendsto (fun ε : ℝ ↦
      (net.propensity k x (fdParamStencil θ i j ε 0) -
        net.propensity k x (fdParamStencil θ i j ε 1)) / ε) (𝓝[≠] 0)
      (𝓝 (partialDeriv j (net.propensity k x) θ)) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU θ hθ
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨γ, hγ, hγ_ball⟩ := Metric.continuousOn_iff.mp
    (continuousOn_partialDeriv_of_contDiffOn hU hreg j) θ hθ η hη
  refine ⟨min (δ / 2) (γ / 2), lt_min (half_pos hδ) (half_pos hγ), fun ε hε hε_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hε_dist
  have hεδ : |ε| < δ / 2 := lt_of_lt_of_le hε_dist (min_le_left _ _)
  have hεγ : |ε| < γ / 2 := lt_of_lt_of_le hε_dist (min_le_right _ _)
  have hline : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (θ + ε • Pi.single i (1 : ℝ)) + (t * ε) • Pi.single j (1 : ℝ) ∈ U := fun t ht ↦
    hball (Metric.mem_ball.mpr (dist_add_smul_single_lt θ i j hδ hεδ
      (by rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [ht.2, abs_nonneg ε])))
  obtain ⟨t, ht, hmvt⟩ := exists_line_mvt hU hreg j ε hline
  rw [fdParamStencil_zero, fdParamStencil_one, smul_add, ← add_assoc, hmvt,
    mul_div_cancel_left₀ _ hε]
  exact hγ_ball _ (hline t (Set.Ioo_subset_Icc_self ht))
    (dist_add_smul_single_lt θ i j hγ hεγ
      (by rw [abs_mul, abs_of_nonneg ht.1.le]; nlinarith [ht.2.le, abs_nonneg ε]))

/-- First-order finite-difference convergence along the base stencil edge
$(\lambda_k(x, \theta_3^\varepsilon) - \lambda_k(x, \theta_4^\varepsilon)) / \varepsilon \to
\partial_j \lambda_k(x, \theta)$ (`main.tex:1167`). -/
theorem tendsto_stencil_firstDiff_base (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) {k : Fin M} {x : Fin N → ℕ}
    (hreg : ContDiffOn ℝ 1 (net.propensity k x) U) {θ : Fin d → ℝ} (hθ : θ ∈ U) (i j : Fin d) :
    Tendsto (fun ε : ℝ ↦
      (net.propensity k x (fdParamStencil θ i j ε 2) -
        net.propensity k x (fdParamStencil θ i j ε 3)) / ε) (𝓝[≠] 0)
      (𝓝 (partialDeriv j (net.propensity k x) θ)) := by
  rw [partialDeriv_eq_fderiv_of_contDiffOn hU hreg hθ j]
  have hd := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_partialDeriv_coord hU hreg hθ j)
  refine hd.congr fun ε ↦ ?_
  simp [slope_def_field, fdParamStencil_two, fdParamStencil_three]

/-- Second-order mixed finite-difference convergence (`main.tex:1229-1231`):
$\bigl((\lambda_{k,1} - \lambda_{k,2}) - (\lambda_{k,3} - \lambda_{k,4})\bigr) / \varepsilon^2 \to
\partial_{i,j}^2 \lambda_k(x, \theta)$ as $\varepsilon \to 0$. -/
theorem tendsto_stencil_secondDiff (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) {k : Fin M} {x : Fin N → ℕ}
    (hreg : ContDiffOn ℝ 2 (net.propensity k x) U) {θ : Fin d → ℝ} (hθ : θ ∈ U) (i j : Fin d) :
    Tendsto (fun ε : ℝ ↦
      ((net.propensity k x (fdParamStencil θ i j ε 0) -
          net.propensity k x (fdParamStencil θ i j ε 1)) -
        (net.propensity k x (fdParamStencil θ i j ε 2) -
          net.propensity k x (fdParamStencil θ i j ε 3))) / ε ^ 2) (𝓝[≠] 0)
      (𝓝 (partialDeriv2 i j (net.propensity k x) θ)) := by
  have h1 : ContDiffOn ℝ 1 (partialDeriv j (net.propensity k x)) U :=
    contDiffOn_partialDeriv_of_contDiffOn hU (m := 1) (n := 2) (by norm_num) hreg j
  have hreg1 : ContDiffOn ℝ 1 (net.propensity k x) U := hreg.of_le (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU θ hθ
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨γ', hγ', hγ'_ball⟩ := Metric.continuousOn_iff.mp
    (continuousOn_partialDeriv2_of_contDiffOn hU hreg i j) θ hθ η hη
  refine ⟨min (δ / 2) (γ' / 2), lt_min (half_pos hδ) (half_pos hγ'), fun ε hε hε_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hε_dist
  have hεδ : |ε| < δ / 2 := lt_of_lt_of_le hε_dist (min_le_left _ _)
  have hεγ' : |ε| < γ' / 2 := lt_of_lt_of_le hε_dist (min_le_right _ _)
  have hbox : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      θ + (a * ε) • Pi.single i (1 : ℝ) + (b * ε) • Pi.single j (1 : ℝ) ∈ U := fun a b ha hb ↦
    hball (Metric.mem_ball.mpr (dist_add_smul_single_lt θ i j hδ
      (by rw [abs_mul, abs_of_nonneg ha.1]; nlinarith [ha.2, abs_nonneg ε])
      (by rw [abs_mul, abs_of_nonneg hb.1]; nlinarith [hb.2, abs_nonneg ε])))
  let φ : ℝ → ℝ := fun t ↦
    net.propensity k x (θ + ε • Pi.single i (1 : ℝ) + (t * ε) • Pi.single j (1 : ℝ)) -
      net.propensity k x (θ + (t * ε) • Pi.single j (1 : ℝ))
  let φ' : ℝ → ℝ := fun t ↦ ε * (partialDeriv j (net.propensity k x)
      (θ + ε • Pi.single i (1 : ℝ) + (t * ε) • Pi.single j (1 : ℝ)) -
    partialDeriv j (net.propensity k x) (θ + (t * ε) • Pi.single j (1 : ℝ)))
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hm1 : θ + ε • Pi.single i (1 : ℝ) + (t * ε) • Pi.single j (1 : ℝ) ∈ U := by
      simpa using hbox 1 t ⟨zero_le_one, le_rfl⟩ ht
    have hm2 : θ + (t * ε) • Pi.single j (1 : ℝ) ∈ U := by
      simpa using hbox 0 t ⟨le_rfl, zero_le_one⟩ ht
    have hf1 : HasFDerivAt (net.propensity k x)
        (fderiv ℝ (net.propensity k x)
          (θ + ε • Pi.single i (1 : ℝ) + (t * ε) • Pi.single j (1 : ℝ)))
        (θ + ε • Pi.single i (1 : ℝ) + (t * ε) • Pi.single j (1 : ℝ)) :=
      ((hreg1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hm1)).hasFDerivAt
    have hc1 : HasDerivAt
        (fun s : ℝ ↦ θ + ε • (Pi.single i (1 : ℝ) : Fin d → ℝ) +
          (s * ε) • (Pi.single j (1 : ℝ) : Fin d → ℝ))
        ((1 * ε) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) t :=
      (((hasDerivAt_id t).mul_const ε).smul_const (Pi.single j (1 : ℝ) : Fin d → ℝ)).const_add
        (θ + ε • (Pi.single i (1 : ℝ) : Fin d → ℝ))
    have hf2 : HasFDerivAt (net.propensity k x)
        (fderiv ℝ (net.propensity k x) (θ + (t * ε) • Pi.single j (1 : ℝ)))
        (θ + (t * ε) • Pi.single j (1 : ℝ)) :=
      ((hreg1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hm2)).hasFDerivAt
    have hc2 : HasDerivAt (fun s : ℝ ↦ θ + (s * ε) • (Pi.single j (1 : ℝ) : Fin d → ℝ))
        ((1 * ε) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) t :=
      (((hasDerivAt_id t).mul_const ε).smul_const (Pi.single j (1 : ℝ) : Fin d → ℝ)).const_add θ
    refine ((hf1.comp_hasDerivAt t hc1).sub (hf2.comp_hasDerivAt t hc2)).congr_deriv ?_
    dsimp only [φ']
    rw [map_smul, map_smul, one_mul, smul_eq_mul, smul_eq_mul,
      partialDeriv_eq_fderiv_of_contDiffOn hU hreg1 hm1 j,
      partialDeriv_eq_fderiv_of_contDiffOn hU hreg1 hm2 j]; ring
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
  obtain ⟨s, hs, hmvt2⟩ := exists_line_mvt hU h1 i ε fun s hs ↦ by
    rw [add_right_comm]; exact hbox s t hs (Set.Ioo_subset_Icc_self ht)
  have h1_eq : φ 1 = net.propensity k x (fdParamStencil θ i j ε 0) -
      net.propensity k x (fdParamStencil θ i j ε 2) := by
    simp only [φ, fdParamStencil_zero, fdParamStencil_two, smul_add, ← add_assoc, one_mul]
  have h0_eq : φ 0 = net.propensity k x (fdParamStencil θ i j ε 1) -
      net.propensity k x (fdParamStencil θ i j ε 3) := by
    simp only [φ, fdParamStencil_one, fdParamStencil_three, zero_mul, zero_smul, add_zero]
  have hnum : (net.propensity k x (fdParamStencil θ i j ε 0) -
      net.propensity k x (fdParamStencil θ i j ε 1)) -
      (net.propensity k x (fdParamStencil θ i j ε 2) -
        net.propensity k x (fdParamStencil θ i j ε 3)) =
      ε ^ 2 * partialDeriv2 i j (net.propensity k x)
        (θ + (s * ε) • Pi.single i (1 : ℝ) + (t * ε) • Pi.single j (1 : ℝ)) := by
    have hdiff_eq : φ 1 - φ 0 =
        (net.propensity k x (fdParamStencil θ i j ε 0) -
          net.propensity k x (fdParamStencil θ i j ε 1)) -
        (net.propensity k x (fdParamStencil θ i j ε 2) -
          net.propensity k x (fdParamStencil θ i j ε 3)) := by rw [h1_eq, h0_eq]; ring
    rw [hdiff_eq, sub_zero, div_one] at hslope
    dsimp only [φ'] at hslope
    have hpt1 : θ + (t * ε) • Pi.single j (1 : ℝ) + ε • Pi.single i (1 : ℝ) =
        θ + ε • Pi.single i (1 : ℝ) + (t * ε) • Pi.single j (1 : ℝ) := add_right_comm _ _ _
    have hpt2 : θ + (t * ε) • Pi.single j (1 : ℝ) + (s * ε) • Pi.single i (1 : ℝ) =
        θ + (s * ε) • Pi.single i (1 : ℝ) + (t * ε) • Pi.single j (1 : ℝ) := add_right_comm _ _ _
    rw [hpt1, hpt2] at hmvt2
    rw [hmvt2] at hslope
    rw [← hslope, partialDeriv2_apply]; ring
  rw [hnum, mul_div_cancel_left₀ _ (pow_ne_zero 2 hε)]
  exact hγ'_ball _ (hbox s t (Set.Ioo_subset_Icc_self hs) (Set.Ioo_subset_Icc_self ht))
    (dist_add_smul_single_lt θ i j hγ'
      (by rw [abs_mul, abs_of_nonneg hs.1.le]; nlinarith [hs.2.le, abs_nonneg ε])
      (by rw [abs_mul, abs_of_nonneg ht.1.le]; nlinarith [ht.2.le, abs_nonneg ε]))

/-- Asymptotic scaling of the diagonal singleton splitting rate (`eq:numerator_expansion`,
`main.tex:1218-1231`):
$n_k(x, \hat{\theta}^\varepsilon) / \varepsilon^2 \to |\partial_{i,j}^2 \lambda_k(x, \theta)|$
as $\varepsilon \to 0$. -/
theorem tendsto_fourWayCouplingSingletonRate_div_sq (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) {k : Fin M} {x : Fin N → ℕ}
    (hreg : ContDiffOn ℝ 2 (net.propensity k x) U) {θ : Fin d → ℝ} (hθ : θ ∈ U) (i j : Fin d) :
    Tendsto (fun ε : ℝ ↦ net.fourWayCouplingSingletonRate θ i j ε k x / ε ^ 2) (𝓝[≠] 0)
      (𝓝 |partialDeriv2 i j (net.propensity k x) θ|) := by
  have habs := continuous_abs.continuousAt.tendsto.comp
    (net.tendsto_stencil_secondDiff hU hreg hθ i j)
  refine habs.congr' ((eventually_mem_nhdsWithin).mono fun ε _ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [net.fourWayCouplingSingletonRate_eq_abs, abs_div, abs_sq]

/-- Continuity of the diagonal total jump rate $r(x, \hat{\theta}^\varepsilon, \varepsilon) \to
\lambda_0(x, \theta)$ as $\varepsilon \to 0$ (`main.tex:1233`). -/
theorem tendsto_fourWayCouplingDiagTotalRate (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) {x : Fin N → ℕ}
    (hcont : ∀ k : Fin M, ContinuousOn (net.propensity k x) U)
    {θ : Fin d → ℝ} (hθ : θ ∈ U) (i j : Fin d) :
    Tendsto (fun ε : ℝ ↦ net.fourWayCouplingDiagTotalRate θ i j ε x) (𝓝 0)
      (𝓝 (net.totalPropensity x θ)) := by
  have hprop_cont : ∀ (k : Fin M) (q : Fin 4),
      ContinuousAt (fun ε : ℝ ↦ net.propensity k x (fdParamStencil θ i j ε q)) 0 := fun k q ↦ by
    have hcont_at := (hcont k).continuousAt (hU.mem_nhds hθ)
    fin_cases q
    · change ContinuousAt (fun ε : ℝ ↦ net.propensity k x (fdParamStencil θ i j ε 0)) 0
      simp_rw [fdParamStencil_zero]
      exact hcont_at.comp_of_eq (by fun_prop) (by simp)
    · change ContinuousAt (fun ε : ℝ ↦ net.propensity k x (fdParamStencil θ i j ε 1)) 0
      simp_rw [fdParamStencil_one]
      exact hcont_at.comp_of_eq (by fun_prop) (by simp)
    · change ContinuousAt (fun ε : ℝ ↦ net.propensity k x (fdParamStencil θ i j ε 2)) 0
      simp_rw [fdParamStencil_two]
      exact hcont_at.comp_of_eq (by fun_prop) (by simp)
    · change ContinuousAt (fun ε : ℝ ↦ net.propensity k x (fdParamStencil θ i j ε 3)) 0
      simp_rw [fdParamStencil_three]
      exact continuousAt_const
  have hrate_cont : ∀ c : Fin M × (Bool × Bool × Bool × Bool),
      ContinuousAt (fun ε : ℝ ↦ net.fourWayCouplingRate θ i j ε c (fun _ ↦ x)) 0 := by
    rintro ⟨k, b₁, b₂, b₃, b₄⟩
    cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;>
      dsimp [fourWayCouplingRate, splitRateFormula] <;>
      fun_prop (disch := exact hprop_cont _ _)
  have hsum_cont : ∀ s : Finset (Fin M × (Bool × Bool × Bool × Bool)),
      ContinuousAt (fun ε : ℝ ↦ ∑ c ∈ s, net.fourWayCouplingRate θ i j ε c (fun _ ↦ x)) 0 := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [continuousAt_const]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hrate_cont a).add ih
  have htot_cont : ContinuousAt
      (fun ε : ℝ ↦ net.fourWayCouplingDiagTotalRate θ i j ε x) 0 := by
    simp_rw [fourWayCouplingDiagTotalRate_def, totalJumpRate_apply]
    exact hsum_cont Finset.univ
  have h0 : net.fourWayCouplingDiagTotalRate θ i j 0 x = net.totalPropensity x θ := by
    rw [fourWayCouplingDiagTotalRate_eq_sum, totalPropensity_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [fourWayCouplingRate, splitRateFormula, fourWayCouplingSingletonRate_def,
      fdParamStencil_zero, fdParamStencil_one, fdParamStencil_two, fdParamStencil_three]
  simpa [h0] using htot_cont.tendsto

/-! ### 3. Four-Way Coupled Chain Law and Non-Explosion -/

end ReactionNetwork

/-- Sum of linear population Lyapunov functions $\sum_{q=1}^4 V_1(x_q)$ on four-way coupled
states $\hat{x} \in (\mathbb{N}^N)^4$. -/
def sumPopLyapunov {N : ℕ} (xhat : Fin 4 → (Fin N → ℕ)) : ℝ :=
  ∑ q : Fin 4, popLyapunov 1 (xhat q)

theorem sumPopLyapunov_def {N : ℕ} (xhat : Fin 4 → (Fin N → ℕ)) :
    sumPopLyapunov xhat = ∑ q : Fin 4, popLyapunov 1 (xhat q) := by rfl

@[simp, grind =]
theorem sumPopLyapunov_apply {N : ℕ} (xhat : Fin 4 → (Fin N → ℕ)) :
    sumPopLyapunov xhat = ∑ q : Fin 4, popLyapunov 1 (xhat q) := by rfl

theorem sumPopLyapunov_nonneg {N : ℕ} (xhat : Fin 4 → (Fin N → ℕ)) :
    0 ≤ sumPopLyapunov xhat :=
  Finset.sum_nonneg fun q _ ↦ popLyapunov_nonneg 1 (xhat q)

theorem finite_sublevel_sumPopLyapunov {N : ℕ} (B : ℝ) :
    {xhat : Fin 4 → (Fin N → ℕ) | sumPopLyapunov xhat ≤ B}.Finite := by
  have hsub : {xhat : Fin 4 → (Fin N → ℕ) | sumPopLyapunov xhat ≤ B} ⊆
      Set.pi Set.univ fun _ : Fin 4 ↦ {x : Fin N → ℕ | popLyapunov 1 x ≤ B} := by
    intro xhat hx q _
    exact (Finset.single_le_sum (fun r _ ↦ popLyapunov_nonneg 1 (xhat r))
      (Finset.mem_univ q)).trans hx
  exact (Set.Finite.pi fun _ ↦ finite_sublevel_popLyapunov le_rfl B).subset hsub

namespace ReactionNetwork

variable {N M d : ℕ}

/-- Canonical pure-jump CTMC path law of the four-way split coupling started at `xhat₀`. -/
def fourWayCouplingLaw (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (i j : Fin d) (ε : ℝ)
    (xhat₀ : Fin 4 → (Fin N → ℕ)) :
    Measure (ℕ → (Fin 4 → (Fin N → ℕ)) × ℝ≥0∞) :=
  jumpChainLaw net.fourWayCouplingJumpMap (net.fourWayCouplingRate θ i j ε) xhat₀

theorem fourWayCouplingLaw_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (i j : Fin d)
    (ε : ℝ) (xhat₀ : Fin 4 → (Fin N → ℕ)) :
    net.fourWayCouplingLaw θ i j ε xhat₀ =
      jumpChainLaw net.fourWayCouplingJumpMap (net.fourWayCouplingRate θ i j ε) xhat₀ := by rfl

instance instIsProbabilityMeasureFourWayCouplingLaw (net : ReactionNetwork N M d)
    (θ : Fin d → ℝ) (i j : Fin d) (ε : ℝ) (xhat₀ : Fin 4 → (Fin N → ℕ)) :
    IsProbabilityMeasure (net.fourWayCouplingLaw θ i j ε xhat₀) := by
  rw [fourWayCouplingLaw_def]
  infer_instance

/-- Uniform Lyapunov drift bound for `sumPopLyapunov` under the four-way split coupling generator
whenever all four stencil parameters lie in `U`. -/
theorem jumpOp_fourWayCoupling_sumPopLyapunov_le (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) :
    ∃ c ≥ (0 : ℝ), ∀ (θ : Fin d → ℝ) (i j : Fin d) (ε : ℝ),
      (∀ q : Fin 4, fdParamStencil θ i j ε q ∈ U) →
      ∀ xhat : Fin 4 → (Fin N → ℕ),
        jumpOp net.fourWayCouplingJumpMap (net.fourWayCouplingRate θ i j ε)
            sumPopLyapunov xhat ≤
          c * sumPopLyapunov xhat := by
  obtain ⟨c, hc, hdrift⟩ := net.srnGenerator_popLyapunov_le_of_dynkinOn hdyn 1
  refine ⟨c, hc, fun θ i j ε hstencil xhat ↦ ?_⟩
  have hlin : jumpOp net.fourWayCouplingJumpMap (net.fourWayCouplingRate θ i j ε)
      sumPopLyapunov xhat =
      ∑ q : Fin 4, jumpOp net.fourWayCouplingJumpMap (net.fourWayCouplingRate θ i j ε)
        (fun y ↦ popLyapunov 1 (y q)) xhat := by
    simp only [jumpOp_apply, sumPopLyapunov_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hlin, sumPopLyapunov_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [net.jumpOp_fourWayCoupling_coord]
  exact hdrift (fdParamStencil θ i j ε q) (hstencil q) (xhat q)

/-- Almost-sure finiteness of jump counts at all horizons for the four-way split coupling under
`SatisfiesPropensityDynkinOn`. -/
theorem ae_jumpCountAt_lt_top_fourWayCoupling (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    {θ : Fin d → ℝ} {i j : Fin d} {ε : ℝ}
    (hstencil : ∀ q : Fin 4, fdParamStencil θ i j ε q ∈ U)
    (xhat₀ : Fin 4 → (Fin N → ℕ)) :
    ∀ᵐ ω ∂net.fourWayCouplingLaw θ i j ε xhat₀, ∀ t : ℝ≥0, jumpCountAt ω t < ⊤ := by
  have hnn := ((satisfiesPropensityDynkinOn_def net U).mp hdyn).1
  obtain ⟨c, _, hdrift⟩ := net.jumpOp_fourWayCoupling_sumPopLyapunov_le hdyn
  rw [fourWayCouplingLaw_def]
  exact ae_jumpCountAt_lt_top_of_lyapunov net.fourWayCouplingJumpMap
    (net.fourWayCouplingRate_nonneg θ i j ε fun q k x ↦ hnn k x _ (hstencil q))
    sumPopLyapunov_nonneg finite_sublevel_sumPopLyapunov
    (hdrift θ i j ε hstencil) xhat₀

/-- Almost-sure divergence of jump times to $\infty$ for the four-way split coupling under
`SatisfiesPropensityDynkinOn`. -/
theorem ae_tendsto_jumpTime_nhds_top_fourWayCoupling (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    {θ : Fin d → ℝ} {i j : Fin d} {ε : ℝ}
    (hstencil : ∀ q : Fin 4, fdParamStencil θ i j ε q ∈ U)
    (xhat₀ : Fin 4 → (Fin N → ℕ)) :
    ∀ᵐ ω ∂net.fourWayCouplingLaw θ i j ε xhat₀, Tendsto (jumpTime ω) atTop (𝓝 ⊤) :=
  (net.ae_jumpCountAt_lt_top_fourWayCoupling hdyn hstencil xhat₀).mono
    fun _ h ↦ tendsto_jumpTime_nhds_top_iff.mpr h

end ReactionNetwork

end Papers.arxiv_2410_11471

end
