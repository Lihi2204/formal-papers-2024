module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Xu, Bo Jiang, Ya-Feng Liu, Anthony
   Man-Cho So, "A Riemannian Alternating Descent Ascent Algorithmic Framework for
   Nonconvex-Linear Minimax Problems on Riemannian Manifolds", arXiv:2409.19588,
   https://arxiv.org/abs/2409.19588, DOI: https://doi.org/10.1287/moor.2025.1055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19588.Complexity
public import Papers.arxiv_2409_19588.Descent

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# RADA-RGD, Backtracking Descent, and Iteration Complexity

This module formalizes the RADA-RGD algorithm, its Riemannian Barzilai–Borwein and safeguarded
stepsizes, Armijo backtracking termination, inner and outer descent estimates, embedding into the
RADA framework, and $\mathcal{O}(\varepsilon^{-3})$ iteration complexity of Xu, Jiang, Liu, and So
(`arXiv:2409.19588`, `RADA-arxiv-2026-version.tex`, *Mathematics of Operations Research*, 2026)
under standard Lean axioms.

## Main declarations

* `bbStepsize`, `clampedStepsize`, `clampedStepsize_bounds`, `rgdCLam`, `rgdCPrime`,
  `rgdCLam_pos`, `rgdCPrime_pos`: Riemannian Barzilai–Borwein stepsize, guarded stepsize clamping,
  and sufficient-decrease constants $c_\lambda$ and $c' = c_\lambda \rho_\Phi$.
* `exists_armijo_step`, `exists_min_armijo_step`: finite termination and minimal exponent
  existence for the nonmonotone Armijo backtracking line search.
* `RADARGDSequence`, `RADARGDSequence.xInner_mem_omega`, `RADARGDSequence.x_mem_omega`,
  `RADARGDSequence.mem_M`, `RADARGDSequence.lemma_rgd_1`: iterate sequence of RADA-RGD, primal
  sublevel-set invariance $x_{k,t} \in \Omega_{x_1}$, and single-step inner descent bound.
* `proposition_rada_rgd_of_bounds`, `proposition_rada_rgd`: primal sublevel-set invariance and
  outer descent inequality across the inner loop.
* `RADARGDSequence.toRADASequenceOn`, `RADARGDSequence.toRADASequence`,
  `theorem_complexity_rada_rgd`, `theorem_complexity_rada_rgd_bigO`: embedding into `RADASequence`
  and explicit and uniform $\mathcal{O}(\varepsilon^{-3})$ iteration complexity bounds for
  $\varepsilon$-RGS and $\varepsilon$-ROS stationarity.

## Source correspondence

All references below refer to the compiled source
`RADA-arxiv-2026-version.tex` (`arXiv:2409.19588`,
*Mathematics of Operations Research*, 2026):

* **Algorithm 3** (`\label{Algorithm multiBB}`, Section 4, lines 796–820): RADA-RGD sequence
  (`RADARGDSequence`), Barzilai–Borwein stepsize eq. `(39)` (`bbStepsize`), Armijo backtracking
  eq. `(40)` (`\label{linesearch condotion}`, `exists_armijo_step`, `exists_min_armijo_step`), and
  safeguarded stepsize eq. `(41)` (`\label{zeta_kt}`, `clampedStepsize`, `clampedStepsize_bounds`).
* **Lemma 5** (`\label{lemma RGD 1}`, eq. `(64)`, lines 1064–1072): per-step inner backtracking
  descent inequality (`RADARGDSequence.lemma_rgd_1`).
* **Proposition 2** (`\label{lemma RADA-RGD}`, lines 1099–1104): level-set invariance
  $x_k \in \Omega_{x_1}$ and outer descent inequality (`proposition_rada_rgd`,
  `proposition_rada_rgd_of_bounds`).
* **Theorem 4 (RADA-RGD case)** (Section 4.1, lines 1113–1120, with $c_\lambda$ on line 1115):
  sufficient-decrease constants (`rgdCLam`, `rgdCPrime`), RADA embedding
  (`RADARGDSequence.toRADASequence`), explicit complexity bound (`theorem_complexity_rada_rgd`),
  and uniform $\mathcal{O}(\varepsilon^{-3})$ complexity (`theorem_complexity_rada_rgd_bigO`).

## Formalization Notes

See `README.md#formalization-notes` for full counterexamples and discussion:

* **Erratum 1** (Section 3.2, Theorem 2, lines 605–611):
  when $\beta_1 = 0$ and $\Phi_1(x_1) - \Phi^* + \Upsilon = 0$, the ceiling expression $K$ equals
  $0$; `theorem_complexity_rada_rgd` uses `max KBound 1` as upper bound.
* **Erratum 2** (Section 4, Algorithm 3, lines 799 and 819; Section 4.1, Lemma 5, lines
  1064–1096; Proposition 2, lines 1099–1104): Algorithm 3 leaves $\zeta_{k,1}$ uncapped at $t = 1$,
  whereas Lemma 5 requires the safeguard at all $1 \le t \le T_k$; Proposition 2 omits
  $\zeta_{\max} \le \varrho$ and writes $L_k(x_{k,t})$ instead of $L_k(x_k)$. Here
  `RADARGDSequence` enforces the safeguard at every $1 \le t \le T_k$ (including $t = 1$), and
  `proposition_rada_rgd` assumes $\zeta_{\max} \le \varrho$ with denominator $L_k(x_k)$.
* **Erratum 3** (Section 4.1, line 1115): the displayed formula for $c_\lambda$ omits the Armijo
  factor $c_1 \in (0, 1)$; `rgdCLam` restores the factor $c_1$.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold NNReal RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2409_19588

/-! ### Barzilai–Borwein Stepsize, Safeguarded Clamping, and Descent Constants -/

section StepsizesAndConstants

variable {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]

/-- Riemannian Barzilai–Borwein stepsize $\zeta_{k,t+1}^{\mathrm{BB}}$:
`‖dx‖ ^ 2 / |⟪dx, dv⟫|` for odd `t` and `|⟪dx, dv⟫| / ‖dv‖ ^ 2` for even `t`. -/
def bbStepsize (t : ℕ) (dx dv : E₁) : ℝ :=
  if t % 2 = 1 then ‖dx‖ ^ 2 / |⟪dx, dv⟫_ℝ| else |⟪dx, dv⟫_ℝ| / ‖dv‖ ^ 2

/-- Definitional unfolding of `bbStepsize`. -/
theorem bbStepsize_def (t : ℕ) (dx dv : E₁) :
    bbStepsize t dx dv =
      if t % 2 = 1 then ‖dx‖ ^ 2 / |⟪dx, dv⟫_ℝ| else |⟪dx, dv⟫_ℝ| / ‖dv‖ ^ 2 := rfl

/-- Guarded stepsize clamp matching $\min\{\max\{\zeta_{\mathrm{BB}}, \zeta_{\min}\},
\zeta_{\max} / \|g\|\}$ for `gNorm > 0` and avoiding division by zero at `gNorm = 0`. -/
def clampedStepsize (ζMin ζMax ζBB gNorm : ℝ) : ℝ :=
  if gNorm = 0 then max ζBB ζMin else min (max ζBB ζMin) (ζMax / gNorm)

/-- Definitional unfolding of `clampedStepsize`. -/
theorem clampedStepsize_def (ζMin ζMax ζBB gNorm : ℝ) :
    clampedStepsize ζMin ζMax ζBB gNorm =
      if gNorm = 0 then max ζBB ζMin else min (max ζBB ζMin) (ζMax / gNorm) := rfl

/-- Safeguard bounds for `clampedStepsize` when `0 < ζMin`, `0 < ζMax`, and `0 ≤ gNorm`. -/
theorem clampedStepsize_bounds {ζMin ζMax ζBB gNorm : ℝ}
    (hζMin : 0 < ζMin) (hζMax : 0 < ζMax) (hg : 0 ≤ gNorm) :
    clampedStepsize ζMin ζMax ζBB gNorm * gNorm ≤ ζMax ∧
      (0 < gNorm → min ζMin (ζMax / gNorm) ≤ clampedStepsize ζMin ζMax ζBB gNorm) ∧
      0 < clampedStepsize ζMin ζMax ζBB gNorm := by
  rw [clampedStepsize_def]
  split_ifs with h0
  · exact ⟨by rw [h0, mul_zero]; exact hζMax.le, fun hpos ↦ (hpos.ne' h0).elim,
      hζMin.trans_le (le_max_right _ _)⟩
  · have hg_pos : 0 < gNorm := lt_of_le_of_ne hg (Ne.symm h0)
    refine ⟨?_, fun _ ↦ min_le_min (le_max_right _ _) le_rfl,
      lt_min (hζMin.trans_le (le_max_right _ _)) (div_pos hζMax hg_pos)⟩
    calc min (max ζBB ζMin) (ζMax / gNorm) * gNorm
        ≤ (ζMax / gNorm) * gNorm := mul_le_mul_of_nonneg_right (min_le_right _ _) hg
      _ = ζMax := div_mul_cancel₀ ζMax hg_pos.ne'

/-- Sufficient-decrease constant $c_\lambda := c_1 \min\{\rho_\Phi^{-1}\zeta_{\max}\underline{L},
\zeta_{\min}\underline{L}, 2\eta(1 - c_1)\} / \bar{L}$ for RADA-RGD. -/
def rgdCLam (c1 ζMin ζMax η ρΦ LUnder LBar : ℝ) : ℝ :=
  c1 * min (ρΦ⁻¹ * ζMax * LUnder) (min (ζMin * LUnder) (2 * η * (1 - c1))) / LBar

/-- Definitional unfolding of `rgdCLam`. -/
theorem rgdCLam_def (c1 ζMin ζMax η ρΦ LUnder LBar : ℝ) :
    rgdCLam c1 ζMin ζMax η ρΦ LUnder LBar =
      c1 * min (ρΦ⁻¹ * ζMax * LUnder) (min (ζMin * LUnder) (2 * η * (1 - c1))) / LBar := rfl

/-- Sufficient-decrease constant $c' := c_\lambda \rho_\Phi$ for RADA-RGD. -/
def rgdCPrime (c1 ζMin ζMax η ρΦ LUnder LBar : ℝ) : ℝ :=
  rgdCLam c1 ζMin ζMax η ρΦ LUnder LBar * ρΦ

/-- Definitional unfolding of `rgdCPrime`. -/
theorem rgdCPrime_def (c1 ζMin ζMax η ρΦ LUnder LBar : ℝ) :
    rgdCPrime c1 ζMin ζMax η ρΦ LUnder LBar =
      rgdCLam c1 ζMin ζMax η ρΦ LUnder LBar * ρΦ := rfl

/-- Strict positivity of `rgdCLam` under positive parameters and `c1 < 1`. -/
theorem rgdCLam_pos {c1 ζMin ζMax η ρΦ LUnder LBar : ℝ}
    (hc1 : 0 < c1) (hc1_lt : c1 < 1) (hζMin : 0 < ζMin) (hζMax : 0 < ζMax)
    (hη : 0 < η) (hρΦ : 0 < ρΦ) (hLUnder : 0 < LUnder) (hLBar : 0 < LBar) :
    0 < rgdCLam c1 ζMin ζMax η ρΦ LUnder LBar := by
  rw [rgdCLam_def]
  exact div_pos (mul_pos hc1 (lt_min (by positivity)
    (lt_min (mul_pos hζMin hLUnder) (by nlinarith)))) hLBar

/-- Strict positivity of `rgdCPrime` under positive parameters and `c1 < 1`. -/
theorem rgdCPrime_pos {c1 ζMin ζMax η ρΦ LUnder LBar : ℝ}
    (hc1 : 0 < c1) (hc1_lt : c1 < 1) (hζMin : 0 < ζMin) (hζMax : 0 < ζMax)
    (hη : 0 < η) (hρΦ : 0 < ρΦ) (hLUnder : 0 < LUnder) (hLBar : 0 < LBar) :
    0 < rgdCPrime c1 ζMin ζMax η ρΦ LUnder LBar :=
  mul_pos (rgdCLam_pos hc1 hc1_lt hζMin hζMax hη hρΦ hLUnder hLBar) hρΦ

end StepsizesAndConstants

/-! ### Backtracking Termination and Inner Step Descent -/

section BacktrackingAndLemma5

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- Positivity of $\rho_\Phi$ whenever `0 < hS.rhoA * P.domRadius` or some `x ∈ Ω` has
`gradient P.f x ≠ 0`. -/
theorem rhoPhi_pos_of_rhoA_pos_or_exists_gradient_ne_zero {P : MinimaxProblem E₁ E₂}
    (hS : SmoothnessAssumptions P) {Ω : Set E₁} (hΩM : Ω ⊆ P.M) (hΩ : IsCompact Ω)
    (hpos : 0 < hS.rhoA * P.domRadius ∨ ∃ x ∈ Ω, gradient P.f x ≠ 0) :
    0 < P.rhoPhi hS Ω := by
  rw [P.rhoPhi_def]
  rcases hpos with h1 | ⟨x, hx, hne⟩
  · linarith [Real.sSup_nonneg (s := (fun z ↦ ‖gradient P.f z‖) '' Ω)
      (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg _)]
  · have hle : ‖gradient P.f x‖ ≤ sSup ((fun z ↦ ‖gradient P.f z‖) '' Ω) :=
      le_csSup (hΩ.image P.continuous_gradient_f.norm).bddAbove (mem_image_of_mem _ hx)
    have hgn : 0 < ‖gradient P.f x‖ := norm_pos_iff.mpr hne
    have h2 : 0 ≤ hS.rhoA * P.domRadius :=
      mul_nonneg (hS.rhoA_nonneg ⟨x, hΩM hx⟩) P.domRadius_nonneg
    linarith

/-- Scalarized Riemannian descent along `(-t) • grad Φ_k(x)`. -/
private theorem descent_neg_rgrad_PhiK {P : MinimaxProblem E₁ E₂}
    (hS : SmoothnessAssumptions P) {lam beta α₁ α₂ ϱ t : ℝ} {Ω : Set E₁} {R : E₁ → E₁ → E₁}
    (hpos : 0 < lam + beta) (hΩM : Ω ⊆ P.M)
    (hR_mem : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M Ω ϱ → R x v ∈ P.M)
    (hR_bds : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M Ω ϱ →
      ‖R x v - x‖ ≤ α₁ * ‖v‖ ∧ ‖R x v - x - v‖ ≤ α₂ * ‖v‖ ^ 2)
    (yk : E₂) {x : E₁} (hx : x ∈ Ω) (ht : 0 ≤ t)
    (ht_le : t * ‖Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x‖ ≤ ϱ) :
    P.PhiK lam beta yk
        (R x ((-t) • Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x)) -
      P.PhiK lam beta yk x ≤
      -(1 - t * P.LK hS α₁ α₂ lam beta x / 2) * t *
        ‖Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x‖ ^ 2 := by
  set g : E₁ := Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x
  have hnorm_v : ‖(-t) • g‖ = t * ‖g‖ := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg ht]
  have hxv : (x, (-t) • g) ∈ Optimization.tangentBallBundle P.M Ω ϱ :=
    ⟨hx, Submodule.smul_mem _ (-t) (Optimization.embeddedRGrad_mem _ _ _), by rwa [hnorm_v]⟩
  have hdesc := P.lemma_riemannian_descent_PhiK_of_bounds hS hpos hΩM hR_mem hR_bds yk hxv
  have hinner : ⟪g, (-t) • g⟫_ℝ = -t * ‖g‖ ^ 2 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hinner, hnorm_v] at hdesc
  linarith [show -(1 - t * P.LK hS α₁ α₂ lam beta x / 2) * t * ‖g‖ ^ 2 =
      -t * ‖g‖ ^ 2 + P.LK hS α₁ α₂ lam beta x / 2 * (t * ‖g‖) ^ 2 by ring]

/-- Finite termination of the nonmonotone Armijo backtracking line search: for `x ∈ Ω`,
`0 ≤ η < 1`, `c1 < 1`, `0 ≤ slack`, `0 < ζ`, and `ζ * ‖grad Φ_k(x)‖ ≤ ϱ`, there exists `j : ℕ`
satisfying the Armijo decrease inequality. -/
theorem exists_armijo_step {P : MinimaxProblem E₁ E₂} (hS : SmoothnessAssumptions P)
    {lam beta α₁ α₂ ϱ η c1 ζ slack : ℝ} {Ω : Set E₁} {R : E₁ → E₁ → E₁}
    (hpos : 0 < lam + beta) (hΩM : Ω ⊆ P.M)
    (hR_mem : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M Ω ϱ → R x v ∈ P.M)
    (hR_bds : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M Ω ϱ →
      ‖R x v - x‖ ≤ α₁ * ‖v‖ ∧ ‖R x v - x - v‖ ≤ α₂ * ‖v‖ ^ 2)
    (yk : E₂) {x : E₁} (hx : x ∈ Ω) (hη0 : 0 ≤ η) (hη1 : η < 1) (hc1 : c1 < 1)
    (hslack : 0 ≤ slack) (hζ : 0 < ζ)
    (hζ_le : ζ * ‖Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x‖ ≤ ϱ) :
    ∃ j : ℕ,
      P.PhiK lam beta yk
          (R x (-(ζ * η ^ j) • Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x)) -
        P.PhiK lam beta yk x ≤
        -c1 * (ζ * η ^ j) * ‖Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x‖ ^ 2 +
          slack := by
  set g : E₁ := Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x
  set L : ℝ := P.LK hS α₁ α₂ lam beta x
  have hex : ∃ j : ℕ, ζ * η ^ j * L ≤ 2 * (1 - c1) := by
    by_cases hL : L ≤ 0
    · exact ⟨0, by rw [pow_zero, mul_one]; linarith [mul_nonpos_of_nonneg_of_nonpos hζ.le hL]⟩
    · push Not at hL
      have hratio : 0 < 2 * (1 - c1) / (ζ * L) := div_pos (by linarith) (mul_pos hζ hL)
      obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hratio hη1
      exact ⟨j, by linarith [(lt_div_iff₀ (mul_pos hζ hL)).mp hj]⟩
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, ?_⟩
  have ht0 : 0 ≤ ζ * η ^ j := mul_nonneg hζ.le (pow_nonneg hη0 j)
  have ht_le : ζ * η ^ j * ‖g‖ ≤ ϱ := by
    calc ζ * η ^ j * ‖g‖ = η ^ j * (ζ * ‖g‖) := by ring
      _ ≤ 1 * (ζ * ‖g‖) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hη0 hη1.le) (mul_nonneg hζ.le (norm_nonneg g))
      _ ≤ ϱ := by linarith
  have hdesc := descent_neg_rgrad_PhiK hS hpos hΩM hR_mem hR_bds yk hx ht0 ht_le
  have hmul : -(1 - (ζ * η ^ j) * L / 2) * ((ζ * η ^ j) * ‖g‖ ^ 2) ≤
      -c1 * ((ζ * η ^ j) * ‖g‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg ht0 (sq_nonneg ‖g‖))
  linarith

/-- Existence of a minimal Armijo backtracking exponent `jHat : ℕ` satisfying the nonmonotone
Armijo decrease inequality. -/
theorem exists_min_armijo_step {P : MinimaxProblem E₁ E₂} (hS : SmoothnessAssumptions P)
    {lam beta α₁ α₂ ϱ η c1 ζ slack : ℝ} {Ω : Set E₁} {R : E₁ → E₁ → E₁}
    (hpos : 0 < lam + beta) (hΩM : Ω ⊆ P.M)
    (hR_mem : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M Ω ϱ → R x v ∈ P.M)
    (hR_bds : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M Ω ϱ →
      ‖R x v - x‖ ≤ α₁ * ‖v‖ ∧ ‖R x v - x - v‖ ≤ α₂ * ‖v‖ ^ 2)
    (yk : E₂) {x : E₁} (hx : x ∈ Ω) (hη0 : 0 ≤ η) (hη1 : η < 1) (hc1 : c1 < 1)
    (hslack : 0 ≤ slack) (hζ : 0 < ζ)
    (hζ_le : ζ * ‖Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x‖ ≤ ϱ) :
    ∃ jHat : ℕ,
      (P.PhiK lam beta yk
          (R x (-(ζ * η ^ jHat) • Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x)) -
        P.PhiK lam beta yk x ≤
        -c1 * (ζ * η ^ jHat) * ‖Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x‖ ^ 2 +
          slack) ∧
      ∀ j : ℕ, j < jHat →
        ¬ (P.PhiK lam beta yk
            (R x (-(ζ * η ^ j) • Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x)) -
          P.PhiK lam beta yk x ≤
          -c1 * (ζ * η ^ j) * ‖Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x‖ ^ 2 +
            slack) := by
  classical
  have hex := exists_armijo_step hS hpos hΩM hR_mem hR_bds yk hx hη0 hη1 hc1 hslack hζ hζ_le
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj⟩

/-- Parametric per-step descent bound for the minimal Armijo backtracking step `jHat` given
explicit retraction bounds, smoothness lower bound `LUnder`, and gradient bound `rhoPhi`. -/
private theorem lemma_rgd_step_of_bounds {P : MinimaxProblem E₁ E₂} (hS : SmoothnessAssumptions P)
    {lam beta α₁ α₂ ϱ ζMin ζMax η c1 ζ slack LUnder rhoPhi : ℝ}
    {Ω : Set E₁} {R : E₁ → E₁ → E₁} (yk : E₂) {x : E₁} {jHat : ℕ}
    (hpos : 0 < lam + beta) (hΩM : Ω ⊆ P.M)
    (hR_mem : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M Ω ϱ → R x v ∈ P.M)
    (hR_bds : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M Ω ϱ →
      ‖R x v - x‖ ≤ α₁ * ‖v‖ ∧ ‖R x v - x - v‖ ≤ α₂ * ‖v‖ ^ 2)
    (hx : x ∈ Ω) (hLUnder_pos : 0 < LUnder) (hLUnder_le : LUnder ≤ P.LK hS α₁ α₂ lam beta x)
    (hrhoPhi_pos : 0 < rhoPhi)
    (hg_le : ‖Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x‖ ≤ rhoPhi)
    (hζMin_nn : 0 ≤ ζMin) (hζMax_le : ζMax ≤ ϱ) (hη_pos : 0 < η) (hη_lt : η < 1)
    (hc1_pos : 0 < c1) (hslack : 0 ≤ slack) (hζ_pos : 0 < ζ)
    (hζ_mul : ζ * ‖Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x‖ ≤ ζMax)
    (hζ_ge : 0 < ‖Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x‖ →
      min ζMin (ζMax / ‖Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x‖) ≤ ζ)
    (harmijo : P.PhiK lam beta yk
        (R x (-(ζ * η ^ jHat) • Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x)) -
      P.PhiK lam beta yk x ≤
      -c1 * (ζ * η ^ jHat) * ‖Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x‖ ^ 2 + slack)
    (hmin : ∀ j : ℕ, j < jHat → ¬ (P.PhiK lam beta yk
        (R x (-(ζ * η ^ j) • Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x)) -
      P.PhiK lam beta yk x ≤
      -c1 * (ζ * η ^ j) * ‖Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x‖ ^ 2 + slack)) :
    P.PhiK lam beta yk
        (R x (-(ζ * η ^ jHat) • Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x)) -
      P.PhiK lam beta yk x ≤
      -(c1 * min (rhoPhi⁻¹ * ζMax * LUnder) (min (ζMin * LUnder) (2 * η * (1 - c1))) /
          P.LK hS α₁ α₂ lam beta x) *
        ‖Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x‖ ^ 2 + slack := by
  set g : E₁ := Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x
  set L : ℝ := P.LK hS α₁ α₂ lam beta x
  set ζHat : ℝ := ζ * η ^ jHat
  rcases eq_or_lt_of_le (norm_nonneg g) with hg0 | hg_pos
  · have hgsq : ‖g‖ ^ 2 = 0 := by rw [← hg0]; norm_num
    rw [hgsq, mul_zero, zero_add] at harmijo ⊢
    exact harmijo
  · have hL_pos : 0 < L := hLUnder_pos.trans_le hLUnder_le
    have hζMax_nn : 0 ≤ ζMax := (mul_pos hζ_pos hg_pos).le.trans hζ_mul
    have hlower1 : min ζ (2 * η * (1 - c1) / L) ≤ ζHat := by
      cases jHat with
      | zero => simp [ζHat]
      | succ m =>
        have hfail := lt_of_not_ge (hmin m (Nat.lt_succ_self m))
        set t : ℝ := ζ * η ^ m
        have ht_pos : 0 < t := mul_pos hζ_pos (pow_pos hη_pos m)
        have ht_le : t * ‖g‖ ≤ ϱ := by
          calc t * ‖g‖ = η ^ m * (ζ * ‖g‖) := by ring
            _ ≤ 1 * ζMax := mul_le_mul (pow_le_one₀ hη_pos.le hη_lt.le) hζ_mul
              (mul_nonneg hζ_pos.le hg_pos.le) zero_le_one
            _ ≤ ϱ := by linarith
        have hdesc := descent_neg_rgrad_PhiK hS hpos hΩM hR_mem hR_bds yk hx ht_pos.le ht_le
        have hlt : -c1 * (t * ‖g‖ ^ 2) < -(1 - t * L / 2) * (t * ‖g‖ ^ 2) := by linarith
        have hcoeff := lt_of_mul_lt_mul_right hlt (mul_pos ht_pos (sq_pos_of_pos hg_pos)).le
        have hζHat_eq : ζHat = t * η := by simp only [ζHat, t, pow_succ]; ring
        have hmul_η : 2 * η * (1 - c1) < ζHat * L := by rw [hζHat_eq]; nlinarith
        exact (min_le_right _ _).trans ((div_lt_iff₀ hL_pos).mpr hmul_η).le
    set M : ℝ := min (rhoPhi⁻¹ * ζMax * LUnder) (min (ζMin * LUnder) (2 * η * (1 - c1)))
    have hlower2 : M / L ≤ min ζ (2 * η * (1 - c1) / L) := by
      refine le_min (le_trans (le_min ?_ ?_) (hζ_ge hg_pos))
        (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hL_pos.le)
      · calc M / L ≤ (ζMin * LUnder) / L :=
              div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hL_pos.le
          _ ≤ (ζMin * L) / L :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLUnder_le hζMin_nn) hL_pos.le
          _ = ζMin := mul_div_cancel_right₀ ζMin hL_pos.ne'
      · have h1 : rhoPhi⁻¹ * ζMax ≤ ζMax / ‖g‖ := by
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hg_pos hg_le) hζMax_nn
        have h2 : 0 ≤ rhoPhi⁻¹ * ζMax := mul_nonneg (inv_nonneg.mpr hrhoPhi_pos.le) hζMax_nn
        calc M / L ≤ (rhoPhi⁻¹ * ζMax * LUnder) / L :=
              div_le_div_of_nonneg_right (min_le_left _ _) hL_pos.le
          _ ≤ (rhoPhi⁻¹ * ζMax * L) / L :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLUnder_le h2) hL_pos.le
          _ = rhoPhi⁻¹ * ζMax := mul_div_cancel_right₀ _ hL_pos.ne'
          _ ≤ ζMax / ‖g‖ := h1
    have hmul_c1 : (c1 * M / L) * ‖g‖ ^ 2 ≤ c1 * ζHat * ‖g‖ ^ 2 := by
      have h1 : c1 * (M / L) ≤ c1 * ζHat :=
        mul_le_mul_of_nonneg_left (hlower2.trans hlower1) hc1_pos.le
      rw [mul_div_assoc c1 M L]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖g‖)
    linarith

end BacktrackingAndLemma5

/-! ### RADA-RGD Iterate Sequence and Level-Set Invariance -/

/-- A sequence generated by the RADA-RGD algorithm with safeguarded stepsizes at every inner step
`1 ≤ t ≤ T_k` and minimal Armijo backtracking exponents `jStep k t`. -/
structure RADARGDSequence {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (P : MinimaxProblem E₁ E₂) (hS : SmoothnessAssumptions P) (R : E₁ → E₁ → E₁) where
  /-- Regularization parameter $\lambda > 0$. -/
  lam : ℝ
  /-- Initial proximal parameter $\beta_1 \ge 0$. -/
  beta1 : ℝ
  /-- Decay exponent $\rho > 1$. -/
  rho : ℝ
  /-- Lower stepsize safeguard $\zeta_{\min} > 0$. -/
  ζMin : ℝ
  /-- Upper stepsize safeguard $\zeta_{\max} > 0$. -/
  ζMax : ℝ
  /-- Backtracking contraction factor $\eta \in (0, 1)$. -/
  η : ℝ
  /-- Armijo sufficient-decrease factor $c_1 \in (0, 1)$. -/
  c1 : ℝ
  /-- Preset upper bound $\overline{T} \ge 1$ on inner iterations. -/
  TBar : ℕ
  /-- Inner iteration counts $\{T_k\}_{k \ge 1}$ with $1 \le T_k \le \overline{T}$. -/
  T : ℕ → ℕ
  /-- Outer primal iterates $\{x_k\}_{k \ge 1}$. -/
  x : ℕ → E₁
  /-- Outer dual iterates $\{y_k\}_{k \ge 1}$. -/
  y : ℕ → E₂
  /-- Proximal parameter sequence $\{\beta_k\}_{k \ge 1}$. -/
  beta : ℕ → ℝ
  /-- Nonnegative summable slack sequence $\{\nu_k\}_{k \ge 1} \in \mathbb{S}$. -/
  nu : ℕ → ℝ
  /-- Inner primal iterates $x_{k,t}$ for $k \ge 1$ and $1 \le t \le T_k + 1$. -/
  xInner : ℕ → ℕ → E₁
  /-- Inner initial stepsizes $\zeta_{k,t}$ for $k \ge 1$ and $1 \le t \le T_k$. -/
  ζ : ℕ → ℕ → ℝ
  /-- Minimal backtracking exponents $j_{k,t}$ for $k \ge 1$ and $1 \le t \le T_k$. -/
  jStep : ℕ → ℕ → ℕ
  /-- Positivity of $\lambda$. -/
  lam_pos : 0 < lam
  /-- Nonnegativity of $\beta_1$. -/
  beta1_nonneg : 0 ≤ beta1
  /-- Decay exponent condition $\rho > 1$. -/
  one_lt_rho : 1 < rho
  /-- Positivity of $\zeta_{\min}$. -/
  ζMin_pos : 0 < ζMin
  /-- Positivity of $\zeta_{\max}$. -/
  ζMax_pos : 0 < ζMax
  /-- Positivity of $\eta$. -/
  η_pos : 0 < η
  /-- Upper bound $\eta < 1$. -/
  η_lt_one : η < 1
  /-- Positivity of $c_1$. -/
  c1_pos : 0 < c1
  /-- Upper bound $c_1 < 1$. -/
  c1_lt_one : c1 < 1
  /-- Positivity of $\overline{T}$. -/
  TBar_pos : 1 ≤ TBar
  /-- Lower bound $1 \le T_k$ for all $k \ge 1$. -/
  T_ge_one : ∀ k : ℕ, 1 ≤ k → 1 ≤ T k
  /-- Upper bound $T_k \le \overline{T}$ for all $k \ge 1$. -/
  T_le_TBar : ∀ k : ℕ, 1 ≤ k → T k ≤ TBar
  /-- Nonnegativity of $\nu_k$ for $k \ge 1$. -/
  nu_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ nu k
  /-- Summability of $\{\nu_k\}_{k \ge 1}$. -/
  summable_nu : Summable (fun k : ℕ ↦ nu (k + 1))
  /-- Initial primal iterate $x_1 \in \mathcal{M}$. -/
  x1_mem : x 1 ∈ P.M
  /-- Initial dual iterate $y_1 \in \mathrm{dom}\,h$. -/
  y1_mem : y 1 ∈ P.domH
  /-- Initial proximal parameter $\beta(1) = \beta_1$. -/
  beta_one : beta 1 = beta1
  /-- Dual proximal gradient ascent update for all $k \ge 1$. -/
  y_step : ∀ k : ℕ, 1 ≤ k → y (k + 1) = P.yUpdate lam (beta k) (y k) (x (k + 1))
  /-- Nonnegativity of $\beta_{k+1}$ for all $k \ge 1$. -/
  beta_step_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ beta (k + 1)
  /-- Decay bound $\beta_{k+1} \le \beta_1 / (k + 1)^\rho$ for all $k \ge 1$. -/
  beta_step_le : ∀ k : ℕ, 1 ≤ k → beta (k + 1) ≤ beta1 / ((k + 1 : ℝ) ^ rho)
  /-- Inner loop initialization $x_{k,1} = x_k$. -/
  xInner_one : ∀ k : ℕ, 1 ≤ k → xInner k 1 = x k
  /-- Outer primal update $x_{k+1} = x_{k,T_k+1}$. -/
  x_succ_eq : ∀ k : ℕ, 1 ≤ k → x (k + 1) = xInner k (T k + 1)
  /-- Positivity $\zeta_{k,t} > 0$ for all $k \ge 1$ and $1 \le t \le T_k$. -/
  ζ_pos : ∀ k t : ℕ, 1 ≤ k → 1 ≤ t → t ≤ T k → 0 < ζ k t
  /-- Upper safeguard $\zeta_{k,t}\|\mathrm{grad}\,\Phi_k(x_{k,t})\| \le \zeta_{\max}$. -/
  ζ_mul_rgrad_le : ∀ k t : ℕ, 1 ≤ k → 1 ≤ t → t ≤ T k →
    ζ k t * ‖Optimization.embeddedRGrad P.M (P.PhiK lam (beta k) (y k)) (xInner k t)‖ ≤ ζMax
  /-- Lower safeguard $\min\{\zeta_{\min}, \zeta_{\max}/\|\mathrm{grad}\,\Phi_k\|\} \le
  \zeta_{k,t}$ whenever the Riemannian gradient is nonzero. -/
  ζ_ge_min : ∀ k t : ℕ, 1 ≤ k → 1 ≤ t → t ≤ T k →
    0 < ‖Optimization.embeddedRGrad P.M (P.PhiK lam (beta k) (y k)) (xInner k t)‖ →
    min ζMin (ζMax / ‖Optimization.embeddedRGrad P.M (P.PhiK lam (beta k) (y k)) (xInner k t)‖) ≤
      ζ k t
  /-- Nonmonotone Armijo backtracking inequality at `jStep k t`. -/
  armijo_holds : ∀ k t : ℕ, 1 ≤ k → 1 ≤ t → t ≤ T k →
    P.PhiK lam (beta k) (y k)
        (R (xInner k t) (-(ζ k t * η ^ (jStep k t)) •
          Optimization.embeddedRGrad P.M (P.PhiK lam (beta k) (y k)) (xInner k t))) -
      P.PhiK lam (beta k) (y k) (xInner k t) ≤
      -c1 * (ζ k t * η ^ (jStep k t)) *
        ‖Optimization.embeddedRGrad P.M (P.PhiK lam (beta k) (y k)) (xInner k t)‖ ^ 2 +
        nu k / (T k : ℝ)
  /-- Minimality of `jStep k t`: the Armijo condition fails for every `j < jStep k t`. -/
  armijo_min : ∀ k t j : ℕ, 1 ≤ k → 1 ≤ t → t ≤ T k → j < jStep k t →
    ¬ (P.PhiK lam (beta k) (y k)
          (R (xInner k t) (-(ζ k t * η ^ j) •
            Optimization.embeddedRGrad P.M (P.PhiK lam (beta k) (y k)) (xInner k t))) -
        P.PhiK lam (beta k) (y k) (xInner k t) ≤
        -c1 * (ζ k t * η ^ j) *
          ‖Optimization.embeddedRGrad P.M (P.PhiK lam (beta k) (y k)) (xInner k t)‖ ^ 2 +
          nu k / (T k : ℝ))
  /-- Inner retraction update $x_{k,t+1} = \mathrm{R}_{x_{k,t}}(-\zeta_{k,t}\eta^{j_{k,t}}
  \mathrm{grad}\,\Phi_k(x_{k,t}))$. -/
  xInner_step : ∀ k t : ℕ, 1 ≤ k → 1 ≤ t → t ≤ T k →
    xInner k (t + 1) = R (xInner k t) (-(ζ k t * η ^ (jStep k t)) •
      Optimization.embeddedRGrad P.M (P.PhiK lam (beta k) (y k)) (xInner k t))

namespace RADARGDSequence

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {P : MinimaxProblem E₁ E₂} {hS : SmoothnessAssumptions P} {R : E₁ → E₁ → E₁}
  (S : RADARGDSequence P hS R)

/-- Nonnegativity $0 \le \beta_k$ for all $k \ge 1$. -/
theorem beta_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ S.beta k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases m with
  | zero => rw [S.beta_one]; exact S.beta1_nonneg
  | succ m => exact S.beta_step_nonneg (m + 1) (Nat.succ_le_succ (Nat.zero_le m))

/-- Positivity $0 < \lambda + \beta_k$ for all $k \ge 1$. -/
theorem lam_add_beta_pos {k : ℕ} (hk : 1 ≤ k) : 0 < S.lam + S.beta k :=
  add_pos_of_pos_of_nonneg S.lam_pos (S.beta_nonneg hk)

/-- Decay bound $\beta_k \le \beta_1 / k^\rho$ for all $k \ge 1$. -/
theorem beta_le {k : ℕ} (hk : 1 ≤ k) : S.beta k ≤ S.beta1 / (k : ℝ) ^ S.rho := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases m with
  | zero => simp [S.beta_one]
  | succ m =>
    simpa only [Nat.cast_add, Nat.cast_one] using
      S.beta_step_le (m + 1) (Nat.succ_le_succ (Nat.zero_le m))

/-- Bound $\beta_k \le \beta_1$ for all $k \ge 1$. -/
theorem beta_le_beta1 {k : ℕ} (hk : 1 ≤ k) : S.beta k ≤ S.beta1 := by
  have hpow : (1 : ℝ) ≤ (k : ℝ) ^ S.rho :=
    Real.one_le_rpow (by exact_mod_cast hk) (by linarith [S.one_lt_rho])
  exact (S.beta_le hk).trans (div_le_self S.beta1_nonneg hpow)

/-- Dual feasibility $y_k \in \mathrm{dom}\,h$ for all $k \ge 1$. -/
theorem mem_domH {k : ℕ} (hk : 1 ≤ k) : S.y k ∈ P.domH := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases m with
  | zero => exact S.y1_mem
  | succ m =>
    rw [S.y_step (m + 1) (Nat.succ_le_succ (Nat.zero_le m))]
    exact P.yUpdate_mem_domH (S.lam_add_beta_pos (Nat.succ_le_succ (Nat.zero_le m))) _ _

/-- Auxiliary dual iterate $y_{k+1/2} := \arg\max_y F_k(x_k, y)$. -/
def yHalf (k : ℕ) : E₂ := P.yUpdate S.lam (S.beta k) (S.y k) (S.x k)

/-- Definitional unfolding of `yHalf`. -/
theorem yHalf_def (k : ℕ) : S.yHalf k = P.yUpdate S.lam (S.beta k) (S.y k) (S.x k) := rfl

/-- Shorthand for the $k$-th regularized value function $\Phi_k(x)$. -/
def phiK (k : ℕ) (x : E₁) : ℝ := P.PhiK S.lam (S.beta k) (S.y k) x

/-- Definitional unfolding of `phiK`. -/
theorem phiK_def (k : ℕ) (x : E₁) : S.phiK k x = P.PhiK S.lam (S.beta k) (S.y k) x := rfl

/-- The finite constant $\Upsilon := \frac{\lambda R^2}{2} + \sum_{k=1}^{+\infty}
(\nu_k + 2\beta_k R^2)$ for a RADA-RGD sequence. -/
def upsilonRGD : ℝ :=
  S.lam * P.domRadius ^ 2 / 2 +
    ∑' k : ℕ, (S.nu (k + 1) + 2 * S.beta (k + 1) * P.domRadius ^ 2)

/-- Definitional unfolding of `upsilonRGD`. -/
theorem upsilonRGD_def :
    S.upsilonRGD = S.lam * P.domRadius ^ 2 / 2 +
      ∑' k : ℕ, (S.nu (k + 1) + 2 * S.beta (k + 1) * P.domRadius ^ 2) := rfl

/-- The primal sublevel set $\Omega_{x_1} := \{x \in \mathcal{M} \mid \Phi(x) \le \Phi(x_1) +
\Upsilon\}$ for a RADA-RGD sequence. -/
def omega : Set E₁ := P.levelSet (S.x 1) S.upsilonRGD

/-- Definitional unfolding of `omega`. -/
theorem omega_def : S.omega = P.levelSet (S.x 1) S.upsilonRGD := rfl

private theorem summable_upsilonTerm :
    Summable (fun k : ℕ ↦ S.nu (k + 1) + 2 * S.beta (k + 1) * P.domRadius ^ 2) := by
  have hβ : Summable (fun k : ℕ ↦ S.beta (k + 1)) := by
    have hp : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ S.rho)⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr S.one_lt_rho).comp_injective Nat.succ_injective
    refine Summable.of_nonneg_of_le (fun k ↦ S.beta_nonneg (Nat.succ_le_succ (Nat.zero_le k)))
      (fun k ↦ ?_) (hp.mul_left S.beta1)
    simpa only [div_eq_mul_inv] using S.beta_le (Nat.succ_le_succ (Nat.zero_le k))
  exact S.summable_nu.add
    (by simpa [mul_assoc] using (hβ.mul_left (2 : ℝ)).mul_right (P.domRadius ^ 2))

private theorem upsilonTerm_nonneg (k : ℕ) :
    0 ≤ S.nu (k + 1) + 2 * S.beta (k + 1) * P.domRadius ^ 2 := by
  have := S.nu_nonneg (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  have := S.beta_nonneg (Nat.succ_le_succ (Nat.zero_le k))
  positivity

/-- Nonnegativity of `upsilonRGD`. -/
theorem upsilonRGD_nonneg : 0 ≤ S.upsilonRGD := by
  rw [upsilonRGD_def]
  have h1 : 0 ≤ S.lam * P.domRadius ^ 2 / 2 := by have := S.lam_pos.le; positivity
  have hsum : 0 ≤ ∑' k : ℕ, (S.nu (k + 1) + 2 * S.beta (k + 1) * P.domRadius ^ 2) :=
    tsum_nonneg S.upsilonTerm_nonneg
  linarith

private theorem sum_upsilonTerm_le_upsilonRGD (N : ℕ) :
    S.lam * P.domRadius ^ 2 / 2 +
      ∑ k ∈ Finset.range N, (S.nu (k + 1) + 2 * S.beta (k + 1) * P.domRadius ^ 2) ≤
      S.upsilonRGD := by
  rw [upsilonRGD_def]
  gcongr
  exact S.summable_upsilonTerm.sum_le_tsum (Finset.range N) (fun k _ ↦ S.upsilonTerm_nonneg k)

/-- One-step value-function variation bound
$\Phi_{k+1}(x_{k+1}) - \Phi_k(x_{k+1}) \le 2\beta_k R^2$. -/
private theorem phiK_succ_sub_phiK_le {k : ℕ} (hk : 1 ≤ k) :
    S.phiK (k + 1) (S.x (k + 1)) - S.phiK k (S.x (k + 1)) ≤
      2 * S.beta k * P.domRadius ^ 2 := by
  have hk1 : 1 ≤ k + 1 := Nat.le_succ_of_le hk
  have hnext : S.phiK (k + 1) (S.x (k + 1)) =
      P.Fk S.lam (S.beta (k + 1)) (S.y (k + 1)) (S.x (k + 1)) (S.yHalf (k + 1)) := by
    rw [S.phiK_def, S.yHalf_def, P.PhiK_eq_Fk_yUpdate (S.lam_add_beta_pos hk1)]
  have hcurr : S.phiK k (S.x (k + 1)) =
      P.Fk S.lam (S.beta k) (S.y k) (S.x (k + 1)) (S.y (k + 1)) := by
    rw [S.phiK_def, S.y_step k hk, P.PhiK_eq_Fk_yUpdate (S.lam_add_beta_pos hk)]
  have hyHalf := P.yUpdate_mem_domH (S.lam_add_beta_pos hk1) (S.y (k + 1)) (S.x (k + 1))
  have hopt : P.Fk S.lam (S.beta k) (S.y k) (S.x (k + 1)) (S.yHalf (k + 1)) ≤
      P.Fk S.lam (S.beta k) (S.y k) (S.x (k + 1)) (S.y (k + 1)) := by
    rw [S.y_step k hk]
    exact P.Fk_le_Fk_yUpdate (S.lam_add_beta_pos hk) (S.y k) (S.x (k + 1)) hyHalf
  have hdiff : P.Fk S.lam (S.beta (k + 1)) (S.y (k + 1)) (S.x (k + 1)) (S.yHalf (k + 1)) -
        P.Fk S.lam (S.beta k) (S.y k) (S.x (k + 1)) (S.yHalf (k + 1)) =
        (S.beta k / 2) * ‖S.yHalf (k + 1) - S.y k‖ ^ 2 -
          (S.beta (k + 1) / 2) * ‖S.yHalf (k + 1) - S.y (k + 1)‖ ^ 2 := by
    rw [P.Fk_def, P.Fk_def]; ring
  have hsq : ‖S.yHalf (k + 1) - S.y k‖ ^ 2 ≤ (2 * P.domRadius) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (P.norm_sub_le_two_mul_domRadius hyHalf (S.mem_domH hk)) 2
  have hbk := S.beta_nonneg hk
  have hbk1 := S.beta_nonneg hk1
  have h1 : (S.beta k / 2) * ‖S.yHalf (k + 1) - S.y k‖ ^ 2 ≤ 2 * S.beta k * P.domRadius ^ 2 := by
    calc (S.beta k / 2) * ‖S.yHalf (k + 1) - S.y k‖ ^ 2
        ≤ (S.beta k / 2) * (2 * P.domRadius) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 2 * S.beta k * P.domRadius ^ 2 := by ring
  have h2 : 0 ≤ (S.beta (k + 1) / 2) * ‖S.yHalf (k + 1) - S.y (k + 1)‖ ^ 2 := by positivity
  linarith

/-- Joint outer/inner induction proving level-set invariance `x_{k,t} ∈ S.omega` and the
telescoping potential upper bound on `Φ_k(x_k)`. -/
private theorem omega_and_potential_inv {Ω : Set E₁} {ϱ : ℝ} (hsub : S.omega ⊆ Ω)
    (hR_mem : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M Ω ϱ → R x v ∈ P.M)
    (hζMax : S.ζMax ≤ ϱ) (n : ℕ) :
    (S.x (n + 1) ∈ S.omega ∧
      S.phiK (n + 1) (S.x (n + 1)) ≤ S.phiK 1 (S.x 1) +
        ∑ i ∈ Finset.range n, (S.nu (i + 1) + 2 * S.beta (i + 1) * P.domRadius ^ 2)) ∧
      ∀ m : ℕ, m ≤ S.T (n + 1) → S.xInner (n + 1) (m + 1) ∈ S.omega := by
  have hinner : ∀ k : ℕ, 1 ≤ k → S.x k ∈ S.omega →
      S.phiK k (S.x k) ≤ S.phiK 1 (S.x 1) +
        ∑ i ∈ Finset.range (k - 1), (S.nu (i + 1) + 2 * S.beta (i + 1) * P.domRadius ^ 2) →
      ∀ m : ℕ, m ≤ S.T k →
        S.xInner k (m + 1) ∈ S.omega ∧
          S.phiK k (S.xInner k (m + 1)) ≤ S.phiK k (S.x k) + (m : ℝ) / (S.T k : ℝ) * S.nu k := by
    intro k hk hxk hpot m
    induction m with
    | zero => intro _; rw [S.xInner_one k hk]; exact ⟨hxk, by simp⟩
    | succ m ih =>
      intro hm1
      obtain ⟨hxm, hphim⟩ := ih (Nat.le_of_succ_le hm1)
      have ht1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      set g := Optimization.embeddedRGrad P.M (P.PhiK S.lam (S.beta k) (S.y k)) (S.xInner k (m + 1))
      set step := S.ζ k (m + 1) * S.η ^ (S.jStep k (m + 1))
      have hstep_pos : 0 < step := mul_pos (S.ζ_pos k (m + 1) hk ht1 hm1) (pow_pos S.η_pos _)
      have hx_next_M : S.xInner k (m + 2) ∈ P.M := by
        rw [S.xInner_step k (m + 1) hk ht1 hm1]
        refine hR_mem ⟨hsub hxm,
          Submodule.smul_mem _ (-step) (Optimization.embeddedRGrad_mem _ _ _), ?_⟩
        rw [norm_smul, norm_neg, Real.norm_of_nonneg hstep_pos.le]
        calc step * ‖g‖ = S.η ^ (S.jStep k (m + 1)) * (S.ζ k (m + 1) * ‖g‖) := by ring
          _ ≤ 1 * S.ζMax := mul_le_mul (pow_le_one₀ S.η_pos.le S.η_lt_one.le)
              (S.ζ_mul_rgrad_le k (m + 1) hk ht1 hm1)
              (mul_nonneg (S.ζ_pos k (m + 1) hk ht1 hm1).le (norm_nonneg g)) zero_le_one
          _ ≤ ϱ := by linarith
      have harm := S.armijo_holds k (m + 1) hk ht1 hm1
      rw [← S.xInner_step k (m + 1) hk ht1 hm1] at harm
      have hneg : 0 ≤ S.c1 * step * ‖g‖ ^ 2 := by have := S.c1_pos.le; positivity
      have hphi_step : S.phiK k (S.xInner k (m + 2)) ≤
          S.phiK k (S.x k) + ((m + 1 : ℕ) : ℝ) / (S.T k : ℝ) * S.nu k := by
        have hstep_le : S.phiK k (S.xInner k (m + 2)) ≤
            S.phiK k (S.xInner k (m + 1)) + S.nu k / (S.T k : ℝ) := by
          rw [S.phiK_def, S.phiK_def]; linarith
        have hfrac : (m : ℝ) / (S.T k : ℝ) * S.nu k + S.nu k / (S.T k : ℝ) =
            ((m + 1 : ℕ) : ℝ) / (S.T k : ℝ) * S.nu k := by push_cast; ring
        linarith
      have hTk_pos : (0 : ℝ) < (S.T k : ℝ) := by
        exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (S.T_ge_one k hk))
      have hfrac_le : ((m + 1 : ℕ) : ℝ) / (S.T k : ℝ) * S.nu k ≤ S.nu k := by
        have h1 : ((m + 1 : ℕ) : ℝ) / (S.T k : ℝ) ≤ 1 :=
          (div_le_one hTk_pos).mpr (Nat.cast_le.mpr hm1)
        calc ((m + 1 : ℕ) : ℝ) / (S.T k : ℝ) * S.nu k ≤ 1 * S.nu k :=
              mul_le_mul_of_nonneg_right h1 (S.nu_nonneg k hk)
          _ = S.nu k := one_mul _
      have hPhi_le := P.Phi_sub_le_PhiK (S.lam_add_beta_pos hk) S.lam_pos.le (S.beta_nonneg hk)
        (S.mem_domH hk) (S.xInner k (m + 2))
      have hPhi1 := P.PhiK_le_Phi S.lam_pos.le (S.beta_nonneg le_rfl) (S.y 1) (S.x 1)
      have hups := S.sum_upsilonTerm_le_upsilonRGD k
      have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
      have hsum_split :
          ∑ i ∈ Finset.range k, (S.nu (i + 1) + 2 * S.beta (i + 1) * P.domRadius ^ 2) =
            (∑ i ∈ Finset.range (k - 1), (S.nu (i + 1) + 2 * S.beta (i + 1) * P.domRadius ^ 2)) +
              (S.nu k + 2 * S.beta k * P.domRadius ^ 2) := by
        conv_lhs => rw [← hk_eq, Finset.sum_range_succ, hk_eq]
      rw [hsum_split] at hups
      rw [← S.phiK_def k (S.xInner k (m + 2))] at hPhi_le
      rw [← S.phiK_def 1 (S.x 1)] at hPhi1
      exact ⟨⟨hx_next_M, by linarith⟩, hphi_step⟩
  have houter : ∀ n : ℕ, S.x (n + 1) ∈ S.omega ∧
      S.phiK (n + 1) (S.x (n + 1)) ≤ S.phiK 1 (S.x 1) +
        ∑ i ∈ Finset.range n, (S.nu (i + 1) + 2 * S.beta (i + 1) * P.domRadius ^ 2) := by
    intro m
    induction m with
    | zero => exact ⟨P.self_mem_levelSet S.x1_mem S.upsilonRGD_nonneg, by simp⟩
    | succ m ih =>
      have hk : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      obtain ⟨hx_end, hphi_end⟩ := hinner (m + 1) hk ih.1 (by simpa using ih.2) (S.T (m + 1)) le_rfl
      rw [← S.x_succ_eq (m + 1) hk] at hx_end hphi_end
      have hTk_ne : (S.T (m + 1) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (S.T_ge_one (m + 1) hk)).ne'
      rw [div_self hTk_ne, one_mul] at hphi_end
      exact ⟨hx_end, by rw [Finset.sum_range_succ]; linarith [S.phiK_succ_sub_phiK_le hk]⟩
  exact ⟨houter n, fun m hm ↦ (hinner (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) (houter n).1
    (by simpa using (houter n).2) m hm).1⟩

/-- Every inner iterate $x_{k,t}$ ($k \ge 1$, $1 \le t \le T_k + 1$) remains in `S.omega`. -/
theorem xInner_mem_omega {Ω : Set E₁} {ϱ : ℝ} (hsub : S.omega ⊆ Ω)
    (hR_mem : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M Ω ϱ → R x v ∈ P.M)
    (hζMax : S.ζMax ≤ ϱ) {k t : ℕ} (hk : 1 ≤ k) (ht1 : 1 ≤ t) (ht2 : t ≤ S.T k + 1) :
    S.xInner k t ∈ S.omega := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  exact (S.omega_and_potential_inv hsub hR_mem hζMax n).2 m (by omega)

/-- Every outer iterate $x_k$ ($k \ge 1$) remains in `S.omega`. -/
theorem x_mem_omega {Ω : Set E₁} {ϱ : ℝ} (hsub : S.omega ⊆ Ω)
    (hR_mem : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M Ω ϱ → R x v ∈ P.M)
    (hζMax : S.ζMax ≤ ϱ) {k : ℕ} (hk : 1 ≤ k) : S.x k ∈ S.omega := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact (S.omega_and_potential_inv hsub hR_mem hζMax n).1.1

/-- Primal feasibility $x_k \in \mathcal{M}$ for all $k \ge 1$. -/
theorem mem_M {ϱ : ℝ} (hR : Optimization.IsEmbeddedRetractionOn P.M S.omega ϱ R)
    (hζMax : S.ζMax ≤ ϱ) {k : ℕ} (hk : 1 ≤ k) : S.x k ∈ P.M :=
  (S.x_mem_omega Subset.rfl hR.mem_manifold hζMax hk).1

/-- Per-step inner backtracking descent inequality on the compact primal sublevel set `S.omega`:
on a $C^r$ ($1 \le r$) embedded submanifold `P.M` equipped with a $C^2$ embedded retraction `R` on
`Optimization.tangentBallBundle P.M S.omega ϱ` with `S.ζMax ≤ ϱ`, there exist uniform retraction
constants $\alpha_1, \alpha_2 > 0$ such that every inner iterate $x_{k,t} \in \Omega_{x_1}$
($k \ge 1$, $1 \le t \le T_k$) satisfies
$\Phi_k(x_{k,t+1}) - \Phi_k(x_{k,t}) \le -\frac{c_1 \min\{\rho_\Phi^{-1}\zeta_{\max}\underline{L},
\zeta_{\min}\underline{L}, 2\eta(1 - c_1)\}}{L_k(x_{k,t})} \|\mathrm{grad}\,\Phi_k(x_{k,t})\|^2 +
\nu_k / T_k$. -/
theorem lemma_rgd_1 {r : ℕ∞ω} {d : ℕ} {ϱ : ℝ}
    (hr : 1 ≤ r) (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E₁) r d P.M)
    (hΩ : IsCompact S.omega) (hR : Optimization.IsEmbeddedRetractionOn P.M S.omega ϱ R)
    (hζMax : S.ζMax ≤ ϱ)
    (hLpos : 0 < P.ellK hS S.lam S.beta1 ∨ 0 < hS.rhoA * P.domRadius)
    (hrhoPhi : 0 < P.rhoPhi hS S.omega) :
    ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧
      (∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M S.omega ϱ →
        ‖R x v - x‖ ≤ α₁ * ‖v‖ ∧ ‖R x v - x - v‖ ≤ α₂ * ‖v‖ ^ 2) ∧
      ∀ ⦃k t : ℕ⦄, 1 ≤ k → 1 ≤ t → t ≤ S.T k → S.xInner k t ∈ S.omega →
        S.phiK k (S.xInner k (t + 1)) - S.phiK k (S.xInner k t) ≤
          -(S.c1 * min ((P.rhoPhi hS S.omega)⁻¹ * S.ζMax * P.LUnder hS α₁ α₂ S.lam S.beta1)
              (min (S.ζMin * P.LUnder hS α₁ α₂ S.lam S.beta1) (2 * S.η * (1 - S.c1))) /
              P.LK hS α₁ α₂ S.lam (S.beta k) (S.xInner k t)) *
            ‖Optimization.embeddedRGrad P.M (S.phiK k) (S.xInner k t)‖ ^ 2 +
              S.nu k / (S.T k : ℝ) := by
  obtain ⟨α₁, α₂, hα₁, hα₂, hR_bds⟩ := P.lemma_bound_retraction hr hM hΩ hR
  have hLUnder := P.LUnder_pos_of_ellK_pos_or_rhoA_pos hS hα₁ hα₂ S.lam_pos S.beta1_nonneg
    ⟨S.x 1, S.x1_mem⟩ hLpos
  refine ⟨α₁, α₂, hα₁, hα₂, hR_bds, fun k t hk ht1 ht2 hxt ↦ ?_⟩
  have hfun : S.phiK k = P.PhiK S.lam (S.beta k) (S.y k) := funext fun z ↦ S.phiK_def k z
  have hTk_pos : (0 : ℝ) < (S.T k : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (S.T_ge_one k hk))
  rw [S.xInner_step k t hk ht1 ht2, S.phiK_def, S.phiK_def, hfun]
  exact lemma_rgd_step_of_bounds hS (S.y k) (S.lam_add_beta_pos hk) (P.levelSet_subset_M _ _)
    hR.mem_manifold hR_bds hxt hLUnder
    (P.LUnder_le_LK hS S.lam_pos (S.beta_nonneg hk) (S.beta_le_beta1 hk) hα₂.le hxt.1)
    hrhoPhi
    (P.norm_rgrad_PhiK_le_rhoPhi hS (S.lam_add_beta_pos hk) (P.levelSet_subset_M _ _) hΩ
      (S.y k) hxt)
    S.ζMin_pos.le hζMax S.η_pos S.η_lt_one S.c1_pos (div_nonneg (S.nu_nonneg k hk) hTk_pos.le)
    (S.ζ_pos k t hk ht1 ht2) (S.ζ_mul_rgrad_le k t hk ht1 ht2) (S.ζ_ge_min k t hk ht1 ht2)
    (S.armijo_holds k t hk ht1 ht2) (fun j hj ↦ S.armijo_min k t j hk ht1 ht2 hj)

end RADARGDSequence

/-! ### Outer Descent, RADA Embedding, and Iteration Complexity -/

section Proposition2AndTheorem4

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- Explicit retraction-bound version of level-set invariance and outer descent over any compact
superset `Ω` with `S.omega ⊆ Ω ⊆ P.M`. -/
theorem proposition_rada_rgd_of_bounds {P : MinimaxProblem E₁ E₂} {hS : SmoothnessAssumptions P}
    {R : E₁ → E₁ → E₁} (S : RADARGDSequence P hS R) {Ω : Set E₁} {α₁ α₂ ϱ : ℝ}
    (hsub : S.omega ⊆ Ω) (hΩM : Ω ⊆ P.M) (hΩ : IsCompact Ω)
    (hR_mem : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M Ω ϱ → R x v ∈ P.M)
    (hR_bds : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M Ω ϱ →
      ‖R x v - x‖ ≤ α₁ * ‖v‖ ∧ ‖R x v - x - v‖ ≤ α₂ * ‖v‖ ^ 2)
    (hα₂ : 0 ≤ α₂) (hζMax : S.ζMax ≤ ϱ)
    (hLUnder : 0 < P.LUnder hS α₁ α₂ S.lam S.beta1) (hrhoPhi : 0 < P.rhoPhi hS Ω) :
    (∀ k : ℕ, 1 ≤ k → S.x k ∈ S.omega) ∧
      ∀ k : ℕ, 1 ≤ k →
        S.phiK k (S.x (k + 1)) - S.phiK k (S.x k) ≤
          -(S.c1 * min ((P.rhoPhi hS Ω)⁻¹ * S.ζMax * P.LUnder hS α₁ α₂ S.lam S.beta1)
              (min (S.ζMin * P.LUnder hS α₁ α₂ S.lam S.beta1) (2 * S.η * (1 - S.c1))) /
              P.LK hS α₁ α₂ S.lam (S.beta k) (S.x k)) *
            ‖Optimization.embeddedRGrad P.M (S.phiK k) (S.x k)‖ ^ 2 + S.nu k := by
  refine ⟨fun k hk ↦ S.x_mem_omega hsub hR_mem hζMax hk, fun k hk ↦ ?_⟩
  have hxk_ω : S.x k ∈ S.omega := S.x_mem_omega hsub hR_mem hζMax hk
  have hTk1 : 1 ≤ S.T k := S.T_ge_one k hk
  have hTk_pos : (0 : ℝ) < (S.T k : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hTk1)
  set C : ℝ := S.c1 * min ((P.rhoPhi hS Ω)⁻¹ * S.ζMax * P.LUnder hS α₁ α₂ S.lam S.beta1)
      (min (S.ζMin * P.LUnder hS α₁ α₂ S.lam S.beta1) (2 * S.η * (1 - S.c1))) /
      P.LK hS α₁ α₂ S.lam (S.beta k) (S.x k)
  have hfirst : S.phiK k (S.xInner k 2) - S.phiK k (S.x k) ≤
      -C * ‖Optimization.embeddedRGrad P.M (S.phiK k) (S.x k)‖ ^ 2 + S.nu k / (S.T k : ℝ) := by
    have hfun : S.phiK k = P.PhiK S.lam (S.beta k) (S.y k) := funext fun z ↦ S.phiK_def k z
    have hstep1 := S.xInner_step k 1 hk le_rfl hTk1
    have hζ1_mul := S.ζ_mul_rgrad_le k 1 hk le_rfl hTk1
    have hζ1_ge := S.ζ_ge_min k 1 hk le_rfl hTk1
    have harm1 := S.armijo_holds k 1 hk le_rfl hTk1
    have hmin1 := fun j hj ↦ S.armijo_min k 1 j hk le_rfl hTk1 hj
    rw [S.xInner_one k hk] at hstep1 hζ1_mul hζ1_ge harm1 hmin1
    rw [hstep1, S.phiK_def, S.phiK_def, hfun]
    exact lemma_rgd_step_of_bounds hS (S.y k) (S.lam_add_beta_pos hk) hΩM hR_mem hR_bds
      (hsub hxk_ω) hLUnder
      (P.LUnder_le_LK hS S.lam_pos (S.beta_nonneg hk) (S.beta_le_beta1 hk) hα₂ hxk_ω.1)
      hrhoPhi (P.norm_rgrad_PhiK_le_rhoPhi hS (S.lam_add_beta_pos hk) hΩM hΩ (S.y k) (hsub hxk_ω))
      S.ζMin_pos.le hζMax S.η_pos S.η_lt_one S.c1_pos (div_nonneg (S.nu_nonneg k hk) hTk_pos.le)
      (S.ζ_pos k 1 hk le_rfl hTk1) hζ1_mul hζ1_ge harm1 hmin1
  have hsum_inner : ∀ m : ℕ, 1 ≤ m → m ≤ S.T k →
      S.phiK k (S.xInner k (m + 1)) - S.phiK k (S.x k) ≤
        -C * ‖Optimization.embeddedRGrad P.M (S.phiK k) (S.x k)‖ ^ 2 +
          (m : ℝ) / (S.T k : ℝ) * S.nu k := by
    intro m hm1 hmT
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simpa [one_div, mul_comm, div_eq_mul_inv] using hfirst
      | succ m =>
        have hprev := ih (Nat.succ_le_succ (Nat.zero_le m)) (Nat.le_of_succ_le hmT)
        have ht1 : 1 ≤ m + 2 := Nat.succ_le_succ (Nat.zero_le _)
        have harm := S.armijo_holds k (m + 2) hk ht1 hmT
        rw [← S.xInner_step k (m + 2) hk ht1 hmT] at harm
        have hneg : 0 ≤ S.c1 * (S.ζ k (m + 2) * S.η ^ (S.jStep k (m + 2))) *
            ‖Optimization.embeddedRGrad P.M (P.PhiK S.lam (S.beta k) (S.y k))
              (S.xInner k (m + 2))‖ ^ 2 := by
          have := S.c1_pos.le; have := (S.ζ_pos k (m + 2) hk ht1 hmT).le
          have := pow_nonneg S.η_pos.le (S.jStep k (m + 2)); positivity
        have hstep_le : S.phiK k (S.xInner k (m + 3)) - S.phiK k (S.xInner k (m + 2)) ≤
            S.nu k / (S.T k : ℝ) := by rw [S.phiK_def, S.phiK_def]; linarith
        have hfrac : ((m + 1 : ℕ) : ℝ) / (S.T k : ℝ) * S.nu k + S.nu k / (S.T k : ℝ) =
            ((m + 2 : ℕ) : ℝ) / (S.T k : ℝ) * S.nu k := by push_cast; ring
        linarith
  have hfinal := hsum_inner (S.T k) hTk1 le_rfl
  rw [← S.x_succ_eq k hk, div_self hTk_pos.ne', one_mul] at hfinal
  exact hfinal

/-- Level-set invariance and outer descent for RADA-RGD on its compact primal sublevel set
`S.omega`: on a $C^r$ ($1 \le r$) embedded submanifold `P.M` equipped with a $C^2$ embedded
retraction `R` on `Optimization.tangentBallBundle P.M S.omega ϱ` with `S.ζMax ≤ ϱ`, every outer
iterate `S.x k` (`k ≥ 1`) lies in `S.omega` and satisfies the outer descent inequality with
denominator $L_k(x_k)$. -/
theorem proposition_rada_rgd {P : MinimaxProblem E₁ E₂} {hS : SmoothnessAssumptions P}
    {R : E₁ → E₁ → E₁} (S : RADARGDSequence P hS R) {r : ℕ∞ω} {d : ℕ} {ϱ : ℝ}
    (hr : 1 ≤ r) (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E₁) r d P.M)
    (hΩ : IsCompact S.omega) (hR : Optimization.IsEmbeddedRetractionOn P.M S.omega ϱ R)
    (hζMax : S.ζMax ≤ ϱ)
    (hLpos : 0 < P.ellK hS S.lam S.beta1 ∨ 0 < hS.rhoA * P.domRadius)
    (hrhoPhi : 0 < P.rhoPhi hS S.omega) :
    (∀ k : ℕ, 1 ≤ k → S.x k ∈ S.omega) ∧
      ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧
        (∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M S.omega ϱ →
          ‖R x v - x‖ ≤ α₁ * ‖v‖ ∧ ‖R x v - x - v‖ ≤ α₂ * ‖v‖ ^ 2) ∧
        ∀ k : ℕ, 1 ≤ k →
          S.phiK k (S.x (k + 1)) - S.phiK k (S.x k) ≤
            -(S.c1 * min ((P.rhoPhi hS S.omega)⁻¹ * S.ζMax * P.LUnder hS α₁ α₂ S.lam S.beta1)
                (min (S.ζMin * P.LUnder hS α₁ α₂ S.lam S.beta1) (2 * S.η * (1 - S.c1))) /
                P.LK hS α₁ α₂ S.lam (S.beta k) (S.x k)) *
              ‖Optimization.embeddedRGrad P.M (S.phiK k) (S.x k)‖ ^ 2 + S.nu k := by
  obtain ⟨α₁, α₂, hα₁, hα₂, hR_bds⟩ := P.lemma_bound_retraction hr hM hΩ hR
  have hLUnder := P.LUnder_pos_of_ellK_pos_or_rhoA_pos hS hα₁ hα₂ S.lam_pos S.beta1_nonneg
    ⟨S.x 1, S.x1_mem⟩ hLpos
  obtain ⟨hmem, hdesc⟩ := proposition_rada_rgd_of_bounds S Subset.rfl (P.levelSet_subset_M _ _) hΩ
    hR.mem_manifold hR_bds hα₂.le hζMax hLUnder hrhoPhi
  exact ⟨hmem, α₁, α₂, hα₁, hα₂, hR_bds, hdesc⟩

/-- Lower bound `P.LUnder ≤ P.LBar` for any `Ω` and `0 < lam`, `0 ≤ beta1`, `0 ≤ α₂`. -/
theorem LUnder_le_LBar {P : MinimaxProblem E₁ E₂} (hS : SmoothnessAssumptions P)
    {Ω : Set E₁} {α₁ α₂ lam beta1 : ℝ} (hM : P.M.Nonempty) (hlam : 0 < lam)
    (hbeta1 : 0 ≤ beta1) (hα₂ : 0 ≤ α₂) :
    P.LUnder hS α₁ α₂ lam beta1 ≤ P.LBar hS Ω α₁ α₂ lam := by
  rw [P.LUnder_def, P.LBar_def, P.ellK_def, P.rhoPhi_def]
  have hdiv : hS.rhoA * hS.LA0 / (lam + beta1) ≤ hS.rhoA * hS.LA0 / lam :=
    div_le_div_of_nonneg_left (mul_nonneg (hS.rhoA_nonneg hM) hS.LA0_nonneg) hlam (by linarith)
  have h1 : (hS.Lf + P.domRadius * hS.LA1 + hS.rhoA * hS.LA0 / (lam + beta1)) * α₁ ^ 2 ≤
      α₁ ^ 2 * (hS.Lf + P.domRadius * hS.LA1 + hS.rhoA * hS.LA0 / lam) := by
    rw [mul_comm (α₁ ^ 2)]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg α₁)
  have hsup : 0 ≤ sSup ((fun z ↦ ‖gradient P.f z‖) '' Ω) :=
    Real.sSup_nonneg (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg _)
  nlinarith

/-- Embedding a `RADARGDSequence` into `RADASequence` over a compact superset `Ω`
(`S.omega ⊆ Ω ⊆ P.M`), using the sufficient-decrease constants `rgdCLam` and `rgdCPrime`. -/
def RADARGDSequence.toRADASequenceOn {P : MinimaxProblem E₁ E₂} {hS : SmoothnessAssumptions P}
    {R : E₁ → E₁ → E₁} (S : RADARGDSequence P hS R) {Ω : Set E₁} {α₁ α₂ ϱ : ℝ}
    (hsub : S.omega ⊆ Ω) (hΩM : Ω ⊆ P.M) (hΩ : IsCompact Ω)
    (hR_mem : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M Ω ϱ → R x v ∈ P.M)
    (hR_bds : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M Ω ϱ →
      ‖R x v - x‖ ≤ α₁ * ‖v‖ ∧ ‖R x v - x - v‖ ≤ α₂ * ‖v‖ ^ 2)
    (hα₂ : 0 ≤ α₂) (hζMax : S.ζMax ≤ ϱ)
    (hLUnder : 0 < P.LUnder hS α₁ α₂ S.lam S.beta1) (hrhoPhi : 0 < P.rhoPhi hS Ω) :
    RADASequence P := by
  let cL : ℝ := rgdCLam S.c1 S.ζMin S.ζMax S.η (P.rhoPhi hS Ω)
    (P.LUnder hS α₁ α₂ S.lam S.beta1) (P.LBar hS Ω α₁ α₂ S.lam)
  let cP : ℝ := rgdCPrime S.c1 S.ζMin S.ζMax S.η (P.rhoPhi hS Ω)
    (P.LUnder hS α₁ α₂ S.lam S.beta1) (P.LBar hS Ω α₁ α₂ S.lam)
  have hLBar : 0 < P.LBar hS Ω α₁ α₂ S.lam :=
    hLUnder.trans_le (LUnder_le_LBar hS ⟨S.x 1, S.x1_mem⟩ S.lam_pos S.beta1_nonneg hα₂)
  have hcLam : 0 < cL :=
    rgdCLam_pos S.c1_pos S.c1_lt_one S.ζMin_pos S.ζMax_pos S.η_pos hrhoPhi hLUnder hLBar
  have hcPrime : 0 < cP :=
    rgdCPrime_pos S.c1_pos S.c1_lt_one S.ζMin_pos S.ζMax_pos S.η_pos hrhoPhi hLUnder hLBar
  obtain ⟨hmem, hdesc⟩ := proposition_rada_rgd_of_bounds S hsub hΩM hΩ hR_mem hR_bds hα₂ hζMax
    hLUnder hrhoPhi
  exact
    { lam := S.lam, beta1 := S.beta1, rho := S.rho, cLam := cL, cPrime := cP
      x := S.x, y := S.y, beta := S.beta, nu := S.nu
      lam_pos := S.lam_pos, beta1_nonneg := S.beta1_nonneg, one_lt_rho := S.one_lt_rho
      cLam_pos := hcLam, cPrime_pos := hcPrime, nu_nonneg := S.nu_nonneg
      summable_nu := S.summable_nu, x1_mem := S.x1_mem, y1_mem := S.y1_mem
      beta_one := S.beta_one
      x_step_mem := fun k hk ↦ (hmem (k + 1) (Nat.le_succ_of_le hk)).1
      sufficient_decrease := fun k hk ↦ by
        have hxk_Ω : S.x k ∈ Ω := hsub (hmem k hk)
        have hfun : S.phiK k = P.PhiK S.lam (S.beta k) (S.y k) := funext fun z ↦ S.phiK_def k z
        set g := Optimization.embeddedRGrad P.M (P.PhiK S.lam (S.beta k) (S.y k)) (S.x k)
        have hg_le := P.norm_rgrad_PhiK_le_rhoPhi hS (S.lam_add_beta_pos hk) hΩM hΩ (S.y k) hxk_Ω
        have hmin_eq : min (cL * ‖g‖) cP = cL * ‖g‖ :=
          min_eq_left (mul_le_mul_of_nonneg_left hg_le hcLam.le)
        have hLK_pos := hLUnder.trans_le
          (P.LUnder_le_LK hS S.lam_pos (S.beta_nonneg hk) (S.beta_le_beta1 hk) hα₂ (hmem k hk).1)
        have hLK_le : P.LK hS α₁ α₂ S.lam (S.beta k) (S.x k) ≤ P.LBar hS Ω α₁ α₂ S.lam :=
          P.LK_le_LBar hS S.lam_pos (S.beta_nonneg hk) hα₂ hΩM hΩ hxk_Ω
        set num := S.c1 * min ((P.rhoPhi hS Ω)⁻¹ * S.ζMax * P.LUnder hS α₁ α₂ S.lam S.beta1)
          (min (S.ζMin * P.LUnder hS α₁ α₂ S.lam S.beta1) (2 * S.η * (1 - S.c1)))
        have hnum_nn : 0 ≤ num := by
          have := mul_pos hcLam hLBar
          rw [show cL = num / P.LBar hS Ω α₁ α₂ S.lam from rfl, div_mul_cancel₀ _ hLBar.ne'] at this
          exact this.le
        have hdiv_le : cL ≤ num / P.LK hS α₁ α₂ S.lam (S.beta k) (S.x k) :=
          div_le_div_of_nonneg_left hnum_nn hLK_pos hLK_le
        have hdk := hdesc k hk
        rw [S.phiK_def, S.phiK_def, hfun] at hdk
        rw [hmin_eq]
        have hmul := mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg ‖g‖)
        nlinarith
      y_step := S.y_step, beta_step_nonneg := S.beta_step_nonneg, beta_step_le := S.beta_step_le }

/-- Embedding a `RADARGDSequence` into `RADASequence` directly on its compact primal sublevel set
`S.omega`, using the sufficient-decrease constants `rgdCLam` and `rgdCPrime`. -/
def RADARGDSequence.toRADASequence {P : MinimaxProblem E₁ E₂} {hS : SmoothnessAssumptions P}
    {R : E₁ → E₁ → E₁} (S : RADARGDSequence P hS R) {α₁ α₂ ϱ : ℝ}
    (hΩ : IsCompact S.omega) (hR : Optimization.IsEmbeddedRetractionOn P.M S.omega ϱ R)
    (hR_bds : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M S.omega ϱ →
      ‖R x v - x‖ ≤ α₁ * ‖v‖ ∧ ‖R x v - x - v‖ ≤ α₂ * ‖v‖ ^ 2)
    (hα₂ : 0 ≤ α₂) (hζMax : S.ζMax ≤ ϱ)
    (hLUnder : 0 < P.LUnder hS α₁ α₂ S.lam S.beta1) (hrhoPhi : 0 < P.rhoPhi hS S.omega) :
    RADASequence P :=
  S.toRADASequenceOn Subset.rfl (P.levelSet_subset_M _ _) hΩ hR.mem_manifold hR_bds hα₂ hζMax
    hLUnder hrhoPhi

/-- Definitional unfolding of `RADARGDSequence.toRADASequence`. -/
theorem RADARGDSequence.toRADASequence_def {P : MinimaxProblem E₁ E₂} {hS : SmoothnessAssumptions P}
    {R : E₁ → E₁ → E₁} (S : RADARGDSequence P hS R) {α₁ α₂ ϱ : ℝ}
    (hΩ : IsCompact S.omega) (hR : Optimization.IsEmbeddedRetractionOn P.M S.omega ϱ R)
    (hR_bds : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M S.omega ϱ →
      ‖R x v - x‖ ≤ α₁ * ‖v‖ ∧ ‖R x v - x - v‖ ≤ α₂ * ‖v‖ ^ 2)
    (hα₂ : 0 ≤ α₂) (hζMax : S.ζMax ≤ ϱ)
    (hLUnder : 0 < P.LUnder hS α₁ α₂ S.lam S.beta1) (hrhoPhi : 0 < P.rhoPhi hS S.omega) :
    S.toRADASequence hΩ hR hR_bds hα₂ hζMax hLUnder hrhoPhi =
      S.toRADASequenceOn Subset.rfl (P.levelSet_subset_M _ _) hΩ hR.mem_manifold hR_bds hα₂ hζMax
        hLUnder hrhoPhi := rfl

/-- Explicit iteration complexity bound for RADA-RGD: on a $C^r$ ($1 \le r$) embedded submanifold
`P.M` with compact sublevel set `S.omega`, a $C^2$ embedded retraction `R` with `S.ζMax ≤ ϱ`,
bounded-below `P.Phi` on `P.M`, `0 < P.domRadius`, and `S.lam = ε / (2 * P.domRadius)`, there
exist retraction constants `α₁, α₂ > 0` and an iterate index `kHat` between `max K1 1` and
`max KBound 1` (with `rgdCLam` and `rgdCPrime`) certifying both `ε`-RGS and `ε`-ROS
stationarity. -/
theorem theorem_complexity_rada_rgd {P : MinimaxProblem E₁ E₂} {hS : SmoothnessAssumptions P}
    {R : E₁ → E₁ → E₁} (S : RADARGDSequence P hS R) {r : ℕ∞ω} {d : ℕ} {ϱ ε : ℝ}
    (hr : 1 ≤ r) (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E₁) r d P.M)
    (hlow : BddBelow (P.Phi '' P.M)) (hΩ : IsCompact S.omega)
    (hR : Optimization.IsEmbeddedRetractionOn P.M S.omega ϱ R) (hζMax : S.ζMax ≤ ϱ)
    (hLpos : 0 < P.ellK hS S.lam S.beta1 ∨ 0 < hS.rhoA * P.domRadius)
    (hrhoPhi : 0 < P.rhoPhi hS S.omega) (hε : 0 < ε) (hR_pos : 0 < P.domRadius)
    (hlam : S.lam = ε / (2 * P.domRadius)) :
    ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧
      (∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M S.omega ϱ →
        ‖R x v - x‖ ≤ α₁ * ‖v‖ ∧ ‖R x v - x - v‖ ≤ α₂ * ‖v‖ ^ 2) ∧
      ∃ kHat : ℕ,
        max (Nat.ceil ((4 * S.beta1 * P.domRadius / ε) ^ (1 / S.rho))) 1 ≤ kHat ∧
        kHat ≤ max (Nat.ceil ((4 * S.beta1 * P.domRadius / ε) ^ (1 / S.rho)) +
          Nat.ceil ((S.phiK 1 (S.x 1) - P.PhiStar + S.upsilonRGD) /
            (min (rgdCLam S.c1 S.ζMin S.ζMax S.η (P.rhoPhi hS S.omega)
                (P.LUnder hS α₁ α₂ S.lam S.beta1) (P.LBar hS S.omega α₁ α₂ S.lam) * ε)
              (rgdCPrime S.c1 S.ζMin S.ζMax S.η (P.rhoPhi hS S.omega)
                (P.LUnder hS α₁ α₂ S.lam S.beta1) (P.LBar hS S.omega α₁ α₂ S.lam)) * ε))) 1 ∧
        P.IsEpsRGS ε (S.x kHat) (S.yHalf kHat) ∧ P.IsEpsROS ε (S.x kHat) := by
  obtain ⟨α₁, α₂, hα₁, hα₂, hR_bds⟩ := P.lemma_bound_retraction hr hM hΩ hR
  have hLUnder := P.LUnder_pos_of_ellK_pos_or_rhoA_pos hS hα₁ hα₂ S.lam_pos S.beta1_nonneg
    ⟨S.x 1, S.x1_mem⟩ hLpos
  let S' := S.toRADASequence hΩ hR hR_bds hα₂.le hζMax hLUnder hrhoPhi
  obtain ⟨kHat, hk_lo, hk_hi, hrgs, hros⟩ := S'.theorem_complexity_ros hlow hε hR_pos hlam
  exact ⟨α₁, α₂, hα₁, hα₂, hR_bds, kHat, hk_lo, hk_hi, hrgs, hros⟩

/-- Uniform $\mathcal{O}(\varepsilon^{-3})$ iteration complexity for RADA-RGD: over a fixed
compact superset level set $\Omega_0 = \{x \in \mathcal{M} \mid \Phi(x) \le \Phi(x_1) +
\Upsilon_{\max}\}$, there exists an $\varepsilon$-independent constant $C > 0$ such that for every
$\varepsilon \in (0, 1]$ and every RADA-RGD sequence with $\lambda = \varepsilon / (2 R)$ and
$\Upsilon \le \Upsilon_{\max}$, there exists $1 \le \hat{k} \le C \varepsilon^{-3}$ certifying both
$\varepsilon$-RGS and $\varepsilon$-ROS stationarity. -/
theorem theorem_complexity_rada_rgd_bigO {P : MinimaxProblem E₁ E₂} (hS : SmoothnessAssumptions P)
    {R : E₁ → E₁ → E₁} {r : ℕ∞ω} {d : ℕ} {x1 : E₁}
    {upsilonMax ϱ beta1 rho ζMin ζMax η c1 : ℝ}
    (hr : 1 ≤ r) (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E₁) r d P.M)
    (hlow : BddBelow (P.Phi '' P.M)) (hR_pos : 0 < P.domRadius) (hx1 : x1 ∈ P.M)
    (hbeta1 : 0 ≤ beta1) (hrho : 1 < rho) (hζMin : 0 < ζMin) (hζMax_pos : 0 < ζMax)
    (hη_pos : 0 < η) (hc1_pos : 0 < c1) (hc1_lt : c1 < 1)
    (hΩ : IsCompact (P.levelSet x1 upsilonMax))
    (hR : Optimization.IsEmbeddedRetractionOn P.M (P.levelSet x1 upsilonMax) ϱ R)
    (hζMax : ζMax ≤ ϱ)
    (hLpos : 0 < P.ellK hS (1 / (2 * P.domRadius)) beta1 ∨ 0 < hS.rhoA * P.domRadius)
    (hrhoPhi : 0 < P.rhoPhi hS (P.levelSet x1 upsilonMax)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∀ S : RADARGDSequence P hS R,
          S.x 1 = x1 → S.lam = ε / (2 * P.domRadius) → S.beta1 = beta1 → S.rho = rho →
          S.ζMin = ζMin → S.ζMax = ζMax → S.η = η → S.c1 = c1 → S.upsilonRGD ≤ upsilonMax →
          ∃ kHat : ℕ, 1 ≤ kHat ∧ (kHat : ℝ) ≤ C * ε⁻¹ ^ 3 ∧
            P.IsEpsRGS ε (S.x kHat) (S.yHalf kHat) ∧ P.IsEpsROS ε (S.x kHat) := by
  set Ω₀ : Set E₁ := P.levelSet x1 upsilonMax
  obtain ⟨α₁, α₂, hα₁, hα₂, hR_bds⟩ := P.lemma_bound_retraction hr hM hΩ hR
  set lam0 : ℝ := 1 / (2 * P.domRadius)
  have hlam0_pos : 0 < lam0 := by positivity
  set LUnder0 : ℝ := P.LUnder hS α₁ α₂ lam0 beta1
  set LBar0 : ℝ := P.LBar hS Ω₀ α₁ α₂ lam0
  set ρΦ : ℝ := P.rhoPhi hS Ω₀
  have hLUnder0_pos : 0 < LUnder0 :=
    P.LUnder_pos_of_ellK_pos_or_rhoA_pos hS hα₁ hα₂ hlam0_pos hbeta1 ⟨x1, hx1⟩ hLpos
  have hLBar0_pos : 0 < LBar0 :=
    hLUnder0_pos.trans_le (LUnder_le_LBar hS ⟨x1, hx1⟩ hlam0_pos hbeta1 hα₂.le)
  set cLam0 : ℝ := rgdCLam c1 ζMin ζMax η ρΦ LUnder0 LBar0
  have hcLam0_pos : 0 < cLam0 :=
    rgdCLam_pos hc1_pos hc1_lt hζMin hζMax_pos hη_pos hrhoPhi hLUnder0_pos hLBar0_pos
  set Δ0 : ℝ := max (P.Phi x1 - P.PhiStar) 0 + max upsilonMax 0
  have hΔ0_nn : 0 ≤ Δ0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  set den0 : ℝ := cLam0 * min 1 ρΦ
  have hden0_pos : 0 < den0 := mul_pos hcLam0_pos (lt_min zero_lt_one hrhoPhi)
  set C1 : ℝ := (4 * beta1 * P.domRadius) ^ (1 / rho) + 1
  set C2 : ℝ := Δ0 / den0 + 1
  have hC1_ge : 1 ≤ C1 := le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _)
  have hC2_ge : 1 ≤ C2 := le_add_of_nonneg_left (div_nonneg hΔ0_nn hden0_pos.le)
  refine ⟨C1 + C2, by linarith only [hC1_ge, hC2_ge],
    fun ε hε hε1 S hx1_eq hlam hβ_eq hρ_eq hζMin_eq hζMax_eq hη_eq hc1_eq hups_le ↦ ?_⟩
  have hsub : S.omega ⊆ Ω₀ := fun z hz ↦ by
    rw [RADARGDSequence.omega_def, P.mem_levelSet_iff, hx1_eq] at hz
    exact ⟨hz.1, by linarith only [hz.2, hups_le]⟩
  have hlam_le : S.lam ≤ lam0 := by rw [hlam]; exact div_le_div_of_nonneg_right hε1 (by positivity)
  have hLUnder_ge : LUnder0 ≤ P.LUnder hS α₁ α₂ S.lam S.beta1 := by
    rw [hβ_eq]; simp only [LUnder0, P.LUnder_def, P.ellK_def]
    have hdiv : hS.rhoA * hS.LA0 / (lam0 + beta1) ≤ hS.rhoA * hS.LA0 / (S.lam + beta1) :=
      div_le_div_of_nonneg_left (mul_nonneg (hS.rhoA_nonneg ⟨x1, hx1⟩) hS.LA0_nonneg)
        (by linarith only [S.lam_pos, hbeta1]) (by linarith only [hlam_le])
    linarith only [mul_le_mul_of_nonneg_right
      (add_le_add_right hdiv (hS.Lf + P.domRadius * hS.LA1)) (sq_nonneg α₁)]
  have hLUnder_pos : 0 < P.LUnder hS α₁ α₂ S.lam S.beta1 := hLUnder0_pos.trans_le hLUnder_ge
  let S' := S.toRADASequenceOn hsub (P.levelSet_subset_M _ _) hΩ hR.mem_manifold hR_bds hα₂.le
    (hζMax_eq.symm ▸ hζMax) hLUnder_pos hrhoPhi
  obtain ⟨kHat, hk_lo, hk_hi, hrgs, hros⟩ := S'.theorem_complexity_ros hlow hε hR_pos hlam
  refine ⟨kHat, (le_max_right _ _).trans hk_lo, ?_, hrgs, hros⟩
  have hinv_ge : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  have hinv3_ge : 1 ≤ ε⁻¹ ^ 3 := one_le_pow₀ hinv_ge
  have hK1_le : (S'.K1 ε : ℝ) ≤ C1 * ε⁻¹ ^ 3 := by
    rw [S'.K1_def]
    change (Nat.ceil ((4 * S.beta1 * P.domRadius / ε) ^ (1 / S.rho)) : ℝ) ≤ C1 * ε⁻¹ ^ 3
    rw [hβ_eq, hρ_eq]
    set a := (4 * beta1 * P.domRadius / ε) ^ (1 / rho)
    have hceil : (Nat.ceil a : ℝ) ≤ a + 1 :=
      (Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity) _)).le
    have hpow : (ε⁻¹) ^ (1 / rho) ≤ ε⁻¹ ^ 3 := by
      have hexp : 1 / rho ≤ (3 : ℝ) := by
        linarith only [(div_lt_one (by linarith only [hrho])).mpr hrho]
      calc (ε⁻¹) ^ (1 / rho) ≤ (ε⁻¹) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hinv_ge hexp
        _ = ε⁻¹ ^ 3 := by exact_mod_cast Real.rpow_natCast ε⁻¹ 3
    have ha_le : a ≤ (4 * beta1 * P.domRadius) ^ (1 / rho) * ε⁻¹ ^ 3 := by
      dsimp only [a]
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hε.le)]
      exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by positivity) _)
    calc (Nat.ceil a : ℝ) ≤ (4 * beta1 * P.domRadius) ^ (1 / rho) * ε⁻¹ ^ 3 + 1 * ε⁻¹ ^ 3 := by
          linarith only [hceil, ha_le, hinv3_ge]
      _ = C1 * ε⁻¹ ^ 3 := by simp only [C1]; ring
  have hLBar_le : P.LBar hS Ω₀ α₁ α₂ S.lam ≤ LBar0 * ε⁻¹ := by
    simp only [LBar0, P.LBar_def]
    have hdiv_eq : hS.rhoA * hS.LA0 / S.lam = (hS.rhoA * hS.LA0 / lam0) * ε⁻¹ := by
      rw [hlam]; simp only [lam0]; have := hR_pos.ne'; have := hε.ne'; field_simp
    have h1 := le_mul_of_one_le_right (show 0 ≤ α₁ ^ 2 * (hS.Lf + P.domRadius * hS.LA1) by
      have := hS.Lf_nonneg; have := hS.LA1_nonneg; positivity) hinv_ge
    have h2 := le_mul_of_one_le_right (show 0 ≤ 2 * P.rhoPhi hS Ω₀ * α₂ by
      have := hrhoPhi.le; have := hα₂.le; positivity) hinv_ge
    rw [hdiv_eq]; linarith only [h1, h2]
  have hcLam_ge : cLam0 * ε ≤ S'.cLam := by
    change cLam0 * ε ≤ rgdCLam S.c1 S.ζMin S.ζMax S.η ρΦ (P.LUnder hS α₁ α₂ S.lam S.beta1)
      (P.LBar hS Ω₀ α₁ α₂ S.lam)
    rw [hc1_eq, hζMin_eq, hζMax_eq, hη_eq, rgdCLam_def]
    set m0 := c1 * min (ρΦ⁻¹ * ζMax * LUnder0) (min (ζMin * LUnder0) (2 * η * (1 - c1)))
    have hm0_nn : 0 ≤ m0 := by
      have := mul_pos hcLam0_pos hLBar0_pos
      rw [show cLam0 = m0 / LBar0 from rfl, div_mul_cancel₀ _ hLBar0_pos.ne'] at this
      exact this.le
    have hm_le : m0 ≤ c1 * min (ρΦ⁻¹ * ζMax * P.LUnder hS α₁ α₂ S.lam S.beta1)
        (min (ζMin * P.LUnder hS α₁ α₂ S.lam S.beta1) (2 * η * (1 - c1))) :=
      mul_le_mul_of_nonneg_left (min_le_min (mul_le_mul_of_nonneg_left hLUnder_ge (by positivity))
        (min_le_min (mul_le_mul_of_nonneg_left hLUnder_ge hζMin.le) le_rfl)) hc1_pos.le
    have hLBar_pos : 0 < P.LBar hS Ω₀ α₁ α₂ S.lam :=
      hLUnder_pos.trans_le (LUnder_le_LBar hS ⟨x1, hx1⟩ S.lam_pos S.beta1_nonneg hα₂.le)
    calc cLam0 * ε = m0 / (LBar0 * ε⁻¹) := by
          simp only [cLam0, rgdCLam_def, m0]; have := hε.ne'; have := hLBar0_pos.ne'; field_simp
      _ ≤ m0 / P.LBar hS Ω₀ α₁ α₂ S.lam := div_le_div_of_nonneg_left hm0_nn hLBar_pos hLBar_le
      _ ≤ _ := div_le_div_of_nonneg_right hm_le hLBar_pos.le
  have hden_ge : den0 * ε ^ 3 ≤ min (S'.cLam * ε) S'.cPrime * ε := by
    have hmin_eps : min 1 ρΦ * ε ≤ min ε ρΦ := le_min
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) hε.le).trans_eq (one_mul ε))
      (((mul_le_mul_of_nonneg_right (min_le_right _ _) hε.le).trans
        (mul_le_mul_of_nonneg_left hε1 hrhoPhi.le)).trans_eq (mul_one ρΦ))
    have hmin_eq : min (S'.cLam * ε) S'.cPrime = S'.cLam * min ε ρΦ :=
      (mul_min_of_nonneg ε ρΦ S'.cLam_pos.le).symm
    rw [hmin_eq]
    have h1 := mul_le_mul hcLam_ge hmin_eps
      (mul_nonneg (le_min zero_le_one hrhoPhi.le) hε.le) S'.cLam_pos.le
    calc den0 * ε ^ 3 = ((cLam0 * ε) * (min 1 ρΦ * ε)) * ε := by simp only [den0]; ring
      _ ≤ (S'.cLam * min ε ρΦ) * ε := mul_le_mul_of_nonneg_right h1 hε.le
  have hnum_le : S'.phiK 1 (S'.x 1) - P.PhiStar + S'.upsilon ≤ Δ0 := by
    have hPhi1 : S'.phiK 1 (S'.x 1) ≤ P.Phi x1 := by
      change P.PhiK S.lam (S.beta 1) (S.y 1) (S.x 1) ≤ P.Phi x1
      rw [hx1_eq]; exact P.PhiK_le_Phi S.lam_pos.le (S.beta_nonneg le_rfl) (S.y 1) x1
    have hups_eq : S'.upsilon = S.upsilonRGD := rfl
    linarith only [hPhi1, hups_eq, le_max_left (P.Phi x1 - P.PhiStar) 0,
      hups_le.trans (le_max_left upsilonMax 0)]
  have hK2_le : (S'.K2 ε : ℝ) ≤ C2 * ε⁻¹ ^ 3 := by
    rw [S'.K2_def]
    have hden_pos : 0 < min (S'.cLam * ε) S'.cPrime * ε :=
      mul_pos (lt_min (mul_pos S'.cLam_pos hε) S'.cPrime_pos) hε
    have hdiv_le : (S'.phiK 1 (S'.x 1) - P.PhiStar + S'.upsilon) /
          (min (S'.cLam * ε) S'.cPrime * ε) ≤ (Δ0 / den0) * ε⁻¹ ^ 3 := by
      calc _ ≤ Δ0 / (min (S'.cLam * ε) S'.cPrime * ε) :=
              div_le_div_of_nonneg_right hnum_le hden_pos.le
        _ ≤ Δ0 / (den0 * ε ^ 3) :=
              div_le_div_of_nonneg_left hΔ0_nn (mul_pos hden0_pos (pow_pos hε 3)) hden_ge
        _ = (Δ0 / den0) * ε⁻¹ ^ 3 := by have := hε.ne'; have := hden0_pos.ne'; field_simp
    calc (Nat.ceil _ : ℝ) ≤ (Nat.ceil ((Δ0 / den0) * ε⁻¹ ^ 3) : ℝ) :=
          Nat.cast_le.mpr (Nat.ceil_mono hdiv_le)
      _ ≤ (Δ0 / den0) * ε⁻¹ ^ 3 + 1 * ε⁻¹ ^ 3 := by
          linarith only [(Nat.ceil_lt_add_one (show 0 ≤ (Δ0 / den0) * ε⁻¹ ^ 3 by positivity)).le,
            hinv3_ge]
      _ = C2 * ε⁻¹ ^ 3 := by simp only [C2]; ring
  have hk_real : (kHat : ℝ) ≤ max (S'.KBound ε : ℝ) 1 := by
    simpa only [Nat.cast_max, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hk_hi
  refine hk_real.trans (max_le (by rw [S'.KBound_def, Nat.cast_add]; linarith only [hK1_le, hK2_le])
    ?_)
  calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
    _ ≤ (C1 + C2) * ε⁻¹ ^ 3 :=
      mul_le_mul (by linarith only [hC1_ge, hC2_ge]) hinv3_ge zero_le_one
        (by linarith only [hC1_ge, hC2_ge])

end Proposition2AndTheorem4

end Papers.arxiv_2409_19588

end
