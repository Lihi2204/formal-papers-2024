module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Barski, Rafał Łochowski, "Affine
   term structure models driven by independent L\'evy processes", arXiv:2402.07503,
   https://arxiv.org/abs/2402.07503. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.GlobalRay
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2402_07503.JumpLaplace

import PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood
import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Canonical $\mathbb{A}_g$ Parameters and Fractional-Moment Identities

This module develops under standard Lean axioms the parameter tuple, mean rate, and
Gamma/Laplace fractional-moment identities for canonical $\mathbb{A}_g$ short-rate models:

1. **Canonical parameter tuple `AgParams`**: scale weights `AgParams.d`, Gaussian diffusion
   coefficient `AgParams.diffCoeff`, spectrally positive jump measure `AgParams.jumpMeasure`,
   characteristic mechanisms `AgParams.branchingMech` and `AgParams.immigrationMech`, exact
   mean trajectory `AgParams.meanRate` (with closed forms for $a \neq 0$ and $a = 0$ and global
   ODE solution verification), `AgParams.jumpLaplace_eq`, and concrete `AgParams.cir`,
   `AgParams.stableCIR`, and `AgParams.alphaCIR` constructors.
2. **Gamma/Laplace moment identities**: compensated Laplace integral representation of $z^p$
   ($p \in (1, 2)$), Laplace-weight identities `laplace_weight_one_sub_exp`,
   `laplace_weight_mul_exp_one_sub_p`, and `laplace_weight_mul_exp_alpha_sub_one_sub_p`, the exact
   compensated power-law integral `integral_rpow_taylor_mul_rpow`, and the fractional-moment ODE
   vector fields `AgParams.momentODEField` and `AgParams.autonomousMomentField`.

## Main declarations

- `Papers.«arxiv-2402.07503».AgParams`,
  `Papers.«arxiv-2402.07503».AgParams.firstIdx`,
  `Papers.«arxiv-2402.07503».AgParams.lastIdx`,
  `Papers.«arxiv-2402.07503».AgParams.d`,
  `Papers.«arxiv-2402.07503».AgParams.diffCoeff`,
  `Papers.«arxiv-2402.07503».AgParams.jumpMeasure`,
  `Papers.«arxiv-2402.07503».AgParams.branchingMech`,
  `Papers.«arxiv-2402.07503».AgParams.immigrationMech`,
  `Papers.«arxiv-2402.07503».AgParams.meanRate`,
  `Papers.«arxiv-2402.07503».AgParams.jumpLaplace_eq`,
  `Papers.«arxiv-2402.07503».AgParams.cir`,
  `Papers.«arxiv-2402.07503».AgParams.stableCIR`,
  `Papers.«arxiv-2402.07503».AgParams.alphaCIR`.
- `Papers.«arxiv-2402.07503».integral_exp_sub_one_add_mul_rpow`,
  `Papers.«arxiv-2402.07503».stablePowerConst`,
  `Papers.«arxiv-2402.07503».AgParams.momentCoeff`,
  `Papers.«arxiv-2402.07503».integral_rpow_taylor_mul_rpow`,
  `Papers.«arxiv-2402.07503».laplace_weight_one_sub_exp`,
  `Papers.«arxiv-2402.07503».laplace_weight_mul_exp_one_sub_p`,
  `Papers.«arxiv-2402.07503».laplace_weight_mul_exp_alpha_sub_one_sub_p`,
  `Papers.«arxiv-2402.07503».AgParams.momentODEField`,
  `Papers.«arxiv-2402.07503».AgParams.autonomousMomentField`.

## Source correspondence

Corresponds to the canonical parameter and moment-identity layer of Section 3.2
(`\label{tail_fatness}`) of
`CIR_independent_new12022024.tex` (`arXiv:2402.07503`):
- Equations `\eqref{rownanie numeryka}`--`\eqref{postac muuu}`, `\eqref{wzor na F}`,
  `\eqref{wzor na R}`: `AgParams`, `AgParams.d`, `AgParams.diffCoeff`, `AgParams.jumpMeasure`,
  `AgParams.branchingMech`, `AgParams.immigrationMech`, `AgParams.meanRate`,
  `AgParams.jumpLaplace_eq`, `AgParams.cir`, `AgParams.stableCIR`, `AgParams.alphaCIR`.
- Moment identities in `\label{moments_r}` (`\eqref{eqi}`, `\eqref{eq:calphap}`):
  `integral_exp_sub_one_add_mul_rpow`, `stablePowerConst`, `AgParams.momentCoeff`,
  `integral_rpow_taylor_mul_rpow`, `laplace_weight_one_sub_exp`,
  `laplace_weight_mul_exp_one_sub_p`, `laplace_weight_mul_exp_alpha_sub_one_sub_p`,
  `AgParams.momentODEField`, `AgParams.autonomousMomentField`.

## Formalization notes

None in this parameter and integral-identity layer (see `MomentAnalysis` for the Peano
non-uniqueness note at $r_0 = 0, b > 0$).
-/

@[expose] public section
noncomputable section

open Filter Function intervalIntegral MeasureTheory Set
open scoped Asymptotics ENNReal NNReal Topology

namespace Papers.arxiv_2402_07503

/-! ### 1. Canonical $\mathbb{A}_g$ Parameters, Mechanisms, and Mean Trajectory -/

/-- Canonical parameter tuple for the short-rate class
$\mathbb{A}_g(a, b; \alpha_1, \dots, \alpha_g; \eta_1, \dots, \eta_g)$ with $g \ge 1$, $b \ge 0$,
strictly decreasing stability indices $2 \ge \alpha_1 > \dots > \alpha_g > 1$, and positive weights
$\eta_k > 0$. -/
structure AgParams where
  /-- Number of active noise components $g \ge 1$. -/
  g : ℕ
  /-- Positivity of the number of active components. -/
  hg : 1 ≤ g
  /-- Linear drift parameter $a \in \mathbb{R}$. -/
  a : ℝ
  /-- Nonnegative immigration drift parameter $b \ge 0$. -/
  b : ℝ
  /-- Nonnegativity of $b$. -/
  hb : 0 ≤ b
  /-- Stability indices $\alpha_1 > \dots > \alpha_g$ in $(1, 2]$. -/
  α : Fin g → ℝ
  /-- Laplace-exponent weights $\eta_1, \dots, \eta_g > 0$. -/
  η : Fin g → ℝ
  /-- Membership $\alpha_k \in (1, 2]$ for every component $k$. -/
  hα_mem : ∀ k, α k ∈ Ioc 1 2
  /-- Strict decrease $\alpha_1 > \dots > \alpha_g$. -/
  hα_anti : StrictAnti α
  /-- Strict positivity $\eta_k > 0$ for every component $k$. -/
  hη_pos : ∀ k, 0 < η k

namespace AgParams

/-- First active index $0 \in \mathrm{Fin}\,g$. -/
def firstIdx (P : AgParams) : Fin P.g := ⟨0, P.hg⟩

/-- Last active index $g - 1 \in \mathrm{Fin}\,g$ corresponding to the minimal index $\alpha_g$. -/
def lastIdx (P : AgParams) : Fin P.g := ⟨P.g - 1, Nat.sub_lt P.hg zero_lt_one⟩

@[simp, grind =]
theorem firstIdx_val (P : AgParams) : (P.firstIdx : ℕ) = 0 := rfl

@[simp, grind =]
theorem lastIdx_val (P : AgParams) : (P.lastIdx : ℕ) = P.g - 1 := rfl

/-- Every index $\alpha_k$ is bounded above by $\alpha_1$. -/
theorem α_le_first (P : AgParams) (k : Fin P.g) : P.α k ≤ P.α P.firstIdx :=
  P.hα_anti.antitone (Fin.le_def.mpr (Nat.zero_le _))

/-- Every index $\alpha_k$ is bounded below by the minimal index $\alpha_g$. -/
theorem last_le_α (P : AgParams) (k : Fin P.g) : P.α P.lastIdx ≤ P.α k :=
  P.hα_anti.antitone (Fin.le_def.mpr (Nat.le_sub_one_of_lt k.2))

/-- Every component other than the first has stability index strictly less than $2$. -/
theorem α_lt_two_of_ne_first (P : AgParams) {k : Fin P.g} (hk : k ≠ P.firstIdx) : P.α k < 2 :=
  (P.hα_anti (Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0)))).trans_le
    (P.hα_mem P.firstIdx).2

/-- Canonical SDE scale weight $d_k = \eta_k / c_{\alpha_k}$. -/
def d (P : AgParams) (k : Fin P.g) : ℝ :=
  P.η k / canonicalStableConst (P.α k)

/-- Definitional unfolding of `AgParams.d`. -/
theorem d_def (P : AgParams) (k : Fin P.g) :
    P.d k = P.η k / canonicalStableConst (P.α k) := rfl

/-- Strict positivity of `P.d k` for every $k$. -/
theorem d_pos (P : AgParams) (k : Fin P.g) : 0 < P.d k :=
  div_pos (P.hη_pos k) (canonicalStableConst_pos (P.hα_mem k).1 (P.hα_mem k).2)

/-- Gaussian diffusion coefficient $c = \eta_1$ when $\alpha_1 = 2$ and $c = 0$ when
$\alpha_1 < 2$. -/
def diffCoeff (P : AgParams) : ℝ :=
  if P.α ⟨0, P.hg⟩ = 2 then P.η ⟨0, P.hg⟩ else 0

/-- Definitional unfolding of `AgParams.diffCoeff`. -/
theorem diffCoeff_def (P : AgParams) :
    P.diffCoeff = if P.α ⟨0, P.hg⟩ = 2 then P.η ⟨0, P.hg⟩ else 0 := rfl

/-- Nonnegativity of `P.diffCoeff`. -/
theorem diffCoeff_nonneg (P : AgParams) : 0 ≤ P.diffCoeff := by
  rw [diffCoeff_def]; split_ifs
  · exact (P.hη_pos _).le
  · exact le_rfl

/-- Spectrally positive branching Lévy jump measure
$\mu(\mathrm{d}v) = \sum_{\alpha_k < 2} d_k v^{-(1 + \alpha_k)}\,\mathrm{d}v$ on $(0, \infty)$. -/
def jumpMeasure (P : AgParams) : Measure ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
    ProbabilityTheory.alphaStableLevyMeasure (P.α k) (P.d k)

/-- Definitional unfolding of `AgParams.jumpMeasure`. -/
theorem jumpMeasure_def (P : AgParams) :
    P.jumpMeasure = ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
      ProbabilityTheory.alphaStableLevyMeasure (P.α k) (P.d k) := rfl

/-- `P.jumpMeasure` is a positive-jump Lévy-martingale measure. -/
theorem isPosMartingaleJumpMeasure_jumpMeasure (P : AgParams) :
    IsPosMartingaleJumpMeasure P.jumpMeasure := by
  rw [jumpMeasure_def]
  refine isPosMartingaleJumpMeasure_finsetSum _ _ fun k hk ↦ ?_
  exact (isNontrivialPosJumpMeasure_alphaStableLevyMeasure (P.hα_mem k).1
    (Finset.mem_filter.mp hk).2 (P.d_pos k)).isPosMartingaleJumpMeasure

/-- Exact Laplace-exponent identity
$c \lambda^2 + J_\mu(\lambda) = \sum_{k=1}^g \eta_k \lambda^{\alpha_k}$ for all $\lambda \ge 0$. -/
theorem jumpLaplace_eq (P : AgParams) {lam : ℝ} (hlam : 0 ≤ lam) :
    P.diffCoeff * lam ^ 2 + jumpLaplaceExponent P.jumpMeasure lam =
      ∑ k : Fin P.g, P.η k * lam ^ P.α k := by
  rw [jumpMeasure_def, jumpLaplaceExponent_finsetSum _ _ (fun k hk ↦
    (isNontrivialPosJumpMeasure_alphaStableLevyMeasure (P.hα_mem k).1
      (Finset.mem_filter.mp hk).2 (P.d_pos k)).isPosMartingaleJumpMeasure) hlam]
  have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
      jumpLaplaceExponent (ProbabilityTheory.alphaStableLevyMeasure (P.α k) (P.d k)) lam =
        P.η k * lam ^ P.α k := fun k hk ↦ by
    have hk2 : P.α k < 2 := (Finset.mem_filter.mp hk).2
    rw [jumpLaplaceExponent_alphaStableLevyMeasure (P.hα_mem k).1 hk2 (P.d_pos k) hlam, d_def,
      div_mul_cancel₀ _ (canonicalStableConst_pos (P.hα_mem k).1 hk2.le).ne']
  rw [Finset.sum_congr rfl hterm, diffCoeff_def]
  change (if P.α P.firstIdx = 2 then P.η P.firstIdx else 0) * lam ^ 2 +
      ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2), P.η k * lam ^ P.α k =
    ∑ k : Fin P.g, P.η k * lam ^ P.α k
  by_cases h2 : P.α P.firstIdx = 2
  · have hfilt : Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2) =
        Finset.univ.erase P.firstIdx := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      exact ⟨fun hk ↦ ⟨fun hEq ↦ hk.ne (hEq ▸ h2), trivial⟩, fun h ↦ P.α_lt_two_of_ne_first h.1⟩
    rw [ite_eq_left h2, hfilt, ← Real.rpow_two lam, ← h2]
    exact Finset.add_sum_erase Finset.univ (fun k ↦ P.η k * lam ^ P.α k) (Finset.mem_univ _)
  · have hfilt : Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2) = Finset.univ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases eq_or_ne k P.firstIdx with rfl | hne
      · exact lt_of_le_of_ne (P.hα_mem P.firstIdx).2 h2
      · exact P.α_lt_two_of_ne_first hne
    rw [ite_eq_right h2, zero_mul, zero_add, hfilt]

/-- Branching characteristic mechanism
$\mathcal{R}_P(\lambda) = a \lambda - \sum_{k=1}^g \eta_k \lambda^{\alpha_k}$. -/
def branchingMech (P : AgParams) (lam : ℝ) : ℝ :=
  P.a * lam - ∑ k : Fin P.g, P.η k * lam ^ P.α k

/-- Definitional unfolding of `AgParams.branchingMech`. -/
theorem branchingMech_def (P : AgParams) (lam : ℝ) :
    P.branchingMech lam = P.a * lam - ∑ k : Fin P.g, P.η k * lam ^ P.α k := rfl

@[simp, grind =]
theorem branchingMech_zero (P : AgParams) : P.branchingMech 0 = 0 := by
  rw [branchingMech_def, mul_zero, zero_sub, neg_eq_zero]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [Real.zero_rpow (zero_lt_one.trans (P.hα_mem k).1).ne', mul_zero]

/-- Rewrite of `P.branchingMech` in terms of `P.diffCoeff` and `P.jumpMeasure` on $[0, \infty)$. -/
theorem branchingMech_eq_jumpLaplace (P : AgParams) {lam : ℝ} (hlam : 0 ≤ lam) :
    P.branchingMech lam =
      P.a * lam - P.diffCoeff * lam ^ 2 - jumpLaplaceExponent P.jumpMeasure lam := by
  rw [branchingMech_def, ← P.jumpLaplace_eq hlam]; ring

/-- Immigration characteristic mechanism $\mathcal{F}_P(\lambda) = b \lambda$. -/
def immigrationMech (P : AgParams) (lam : ℝ) : ℝ :=
  P.b * lam

/-- Definitional unfolding of `AgParams.immigrationMech`. -/
theorem immigrationMech_def (P : AgParams) (lam : ℝ) :
    P.immigrationMech lam = P.b * lam := rfl

@[simp, grind =]
theorem immigrationMech_zero (P : AgParams) : P.immigrationMech 0 = 0 := by
  simp [immigrationMech_def]

/-- First-moment trajectory
$\mathcal{E}_P(r_0, t) = r_0 e^{a t} + b \int_0^t e^{a u}\,\mathrm{d}u$. -/
def meanRate (P : AgParams) (r₀ t : ℝ) : ℝ :=
  r₀ * Real.exp (P.a * t) + P.b * ∫ u in (0 : ℝ)..t, Real.exp (P.a * u)

/-- Definitional unfolding of `AgParams.meanRate`. -/
theorem meanRate_def (P : AgParams) (r₀ t : ℝ) :
    P.meanRate r₀ t = r₀ * Real.exp (P.a * t) + P.b * ∫ u in (0 : ℝ)..t, Real.exp (P.a * u) := rfl

@[simp, grind =]
theorem meanRate_zero (P : AgParams) (r₀ : ℝ) : P.meanRate r₀ 0 = r₀ := by
  simp [meanRate_def]

/-- Closed form of `P.meanRate` when $a \neq 0$:
$r_0 e^{a t} + \frac{b}{a} (e^{a t} - 1)$. -/
theorem meanRate_of_ne_zero (P : AgParams) (ha : P.a ≠ 0) (r₀ t : ℝ) :
    P.meanRate r₀ t = r₀ * Real.exp (P.a * t) + (P.b / P.a) * (Real.exp (P.a * t) - 1) := by
  rw [meanRate_def]
  have hd : ∀ u ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun x : ℝ ↦ Real.exp (P.a * x) / P.a) (Real.exp (P.a * u)) u := fun u _ ↦
    (((hasDerivAt_id u).const_mul P.a).exp.div_const P.a).congr_deriv
      (by simp only [id_eq, mul_one]; field_simp [ha])
  rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  simp only [mul_zero, Real.exp_zero]; ring

/-- Closed form of `P.meanRate` when $a = 0$: $r_0 + b t$. -/
theorem meanRate_of_eq_zero (P : AgParams) (ha : P.a = 0) (r₀ t : ℝ) :
    P.meanRate r₀ t = r₀ + P.b * t := by
  simp [meanRate_def, ha]

/-- HasDerivAt of `P.meanRate r₀` at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_meanRate (P : AgParams) (r₀ t : ℝ) :
    HasDerivAt (P.meanRate r₀) (P.a * P.meanRate r₀ t + P.b) t := by
  rcases eq_or_ne P.a 0 with ha | ha
  · have heq : P.meanRate r₀ = fun s ↦ r₀ + P.b * s := funext (P.meanRate_of_eq_zero ha r₀)
    rw [heq, ha, zero_mul, zero_add]
    exact ((hasDerivAt_const t r₀).add ((hasDerivAt_id t).const_mul P.b)).congr_deriv (by ring)
  · have heq : P.meanRate r₀ = fun s ↦ r₀ * Real.exp (P.a * s) +
        (P.b / P.a) * (Real.exp (P.a * s) - 1) := funext (P.meanRate_of_ne_zero ha r₀)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (P.a * s)) (P.a * Real.exp (P.a * t)) t :=
      (((hasDerivAt_id t).const_mul P.a).exp).congr_deriv (by simp [mul_comm])
    have hd : HasDerivAt (P.meanRate r₀)
        (r₀ * (P.a * Real.exp (P.a * t)) + (P.b / P.a) * (P.a * Real.exp (P.a * t))) t := by
      rw [heq]; exact (hexp.const_mul r₀).add ((hexp.sub_const 1).const_mul (P.b / P.a))
    refine hd.congr_deriv ?_
    rw [P.meanRate_of_ne_zero ha r₀ t]; field_simp [ha]; ring

/-- `P.meanRate r₀` solves the global linear ODE $y' = a y + b$, $y(0) = r_0$ on $[0, \infty)$. -/
theorem isGlobalODESolutionIci_meanRate (P : AgParams) (r₀ : ℝ) :
    ODE.IsGlobalODESolutionIci (fun _ y ↦ P.a * y + P.b) r₀ (P.meanRate r₀) :=
  ⟨fun t _ ↦ (P.hasDerivAt_meanRate r₀ t).continuousAt.continuousWithinAt, P.meanRate_zero r₀,
    fun t _ ↦ (P.hasDerivAt_meanRate r₀ t).hasDerivWithinAt⟩

/-- Nonnegativity of `P.meanRate r₀ t` for $r_0 \ge 0$ and $t \ge 0$. -/
theorem meanRate_nonneg (P : AgParams) {r₀ t : ℝ} (hr₀ : 0 ≤ r₀) (ht : 0 ≤ t) :
    0 ≤ P.meanRate r₀ t := by
  rw [meanRate_def]
  exact add_nonneg (mul_nonneg hr₀ (Real.exp_nonneg _))
    (mul_nonneg P.hb (intervalIntegral.integral_nonneg ht fun _ _ ↦ Real.exp_nonneg _))

/-- Strict positivity of `P.meanRate r₀ t` for $r_0 \ge 0$, $t > 0$, and $r_0 > 0 \vee b > 0$. -/
theorem meanRate_pos (P : AgParams) {r₀ t : ℝ} (hr₀ : 0 ≤ r₀) (ht : 0 < t)
    (hpos : 0 < r₀ ∨ 0 < P.b) : 0 < P.meanRate r₀ t := by
  rw [meanRate_def]
  have hint_pos : 0 < ∫ u in (0 : ℝ)..t, Real.exp (P.a * u) := by
    have hmin : ∀ u ∈ Icc (0 : ℝ) t, Real.exp (-|P.a| * t) ≤ Real.exp (P.a * u) := fun u hu ↦
      Real.exp_le_exp.mpr <| calc -|P.a| * t
          ≤ -|P.a| * u := mul_le_mul_of_nonpos_left hu.2 (neg_nonpos.mpr (abs_nonneg _))
        _ ≤ P.a * u := mul_le_mul_of_nonneg_right (neg_abs_le P.a) hu.1
    calc (0 : ℝ) < t * Real.exp (-|P.a| * t) := mul_pos ht (Real.exp_pos _)
      _ = ∫ _ in (0 : ℝ)..t, Real.exp (-|P.a| * t) := by simp
      _ ≤ ∫ u in (0 : ℝ)..t, Real.exp (P.a * u) :=
        intervalIntegral.integral_mono_on ht.le intervalIntegrable_const
          (Continuous.intervalIntegrable (by fun_prop) 0 t) hmin
  rcases hpos with hr_pos | hb_pos
  · exact add_pos_of_pos_of_nonneg (mul_pos hr_pos (Real.exp_pos _))
      (mul_nonneg P.hb hint_pos.le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hr₀ (Real.exp_nonneg _)) (mul_pos hb_pos hint_pos)

/-- Classical Cox–Ingersoll–Ross (CIR) parameter tuple ($g = 1$, $\alpha_1 = 2$,
$\eta_1 = d_1 / 2$). -/
def cir (a b d₁ : ℝ) (hb : 0 ≤ b) (hd₁ : 0 < d₁) : AgParams where
  g := 1
  hg := le_rfl
  a := a
  b := b
  hb := hb
  α := fun _ ↦ 2
  η := fun _ ↦ (1 / 2) * d₁
  hα_mem _ := ⟨one_lt_two, le_rfl⟩
  hα_anti i j hij := by fin_cases i; fin_cases j; exact (lt_irrefl 0 hij).elim
  hη_pos _ := mul_pos one_half_pos hd₁

/-- Pure $\alpha$-stable CIR parameter tuple ($g = 1$, $\alpha_1 = \alpha_0 \in (1, 2)$,
$\eta_1 = d_0 c_{\alpha_0}$). -/
def stableCIR (a b α₀ d₀ : ℝ) (hb : 0 ≤ b) (hα₀ : α₀ ∈ Ioo 1 2) (hd₀ : 0 < d₀) : AgParams where
  g := 1
  hg := le_rfl
  a := a
  b := b
  hb := hb
  α := fun _ ↦ α₀
  η := fun _ ↦ d₀ * canonicalStableConst α₀
  hα_mem _ := ⟨hα₀.1, hα₀.2.le⟩
  hα_anti i j hij := by fin_cases i; fin_cases j; exact (lt_irrefl 0 hij).elim
  hη_pos _ := mul_pos hd₀ (canonicalStableConst_pos hα₀.1 hα₀.2.le)

/-- Two-component $\alpha$-CIR parameter tuple ($g = 2$, $\alpha_1 = 2$, $\alpha_2 = \alpha \in
(1, 2)$, $\eta_1 = d_1 / 2$, $\eta_2 = d_2 c_\alpha$). -/
def alphaCIR (a b d₁ d₂ α : ℝ) (hb : 0 ≤ b) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hα : α ∈ Ioo 1 2) : AgParams where
  g := 2
  hg := Nat.one_le_ofNat
  a := a
  b := b
  hb := hb
  α k := if (k : ℕ) = 0 then 2 else α
  η k := if (k : ℕ) = 0 then (1 / 2) * d₁ else d₂ * canonicalStableConst α
  hα_mem k := by
    by_cases hk : (k : ℕ) = 0
    · simp only [hk, ↓reduceIte]; exact ⟨one_lt_two, le_rfl⟩
    · simp only [hk, ↓reduceIte]; exact ⟨hα.1, hα.2.le⟩
  hα_anti i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · exact hα.2
    · exact absurd hij (not_lt_of_gt (by decide : (0 : Fin 2) < 1))
    · exact absurd hij (lt_irrefl _)
  hη_pos k := by
    by_cases hk : (k : ℕ) = 0
    · simp only [hk, ↓reduceIte]; exact mul_pos one_half_pos hd₁
    · simp only [hk, ↓reduceIte]; exact mul_pos hd₂ (canonicalStableConst_pos hα.1 hα.2.le)

@[simp, grind =]
theorem cir_d_zero (a b d₁ : ℝ) (hb : 0 ≤ b) (hd₁ : 0 < d₁) :
    (cir a b d₁ hb hd₁).d (cir a b d₁ hb hd₁).firstIdx = d₁ := by
  simp only [cir, d_def, canonicalStableConst_two]
  ring

@[simp, grind =]
theorem alphaCIR_d_zero (a b d₁ d₂ α : ℝ) (hb : 0 ≤ b) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hα : α ∈ Ioo 1 2) :
    (alphaCIR a b d₁ d₂ α hb hd₁ hd₂ hα).d (alphaCIR a b d₁ d₂ α hb hd₁ hd₂ hα).firstIdx = d₁ := by
  simp only [alphaCIR, d_def, firstIdx_val, ↓reduceIte, canonicalStableConst_two]
  ring

@[simp, grind =]
theorem alphaCIR_d_one (a b d₁ d₂ α : ℝ) (hb : 0 ≤ b) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hα : α ∈ Ioo 1 2) :
    (alphaCIR a b d₁ d₂ α hb hd₁ hd₂ hα).d (alphaCIR a b d₁ d₂ α hb hd₁ hd₂ hα).lastIdx = d₂ := by
  simp only [alphaCIR, d_def, lastIdx_val, Nat.add_one_sub_one, Nat.one_ne_zero, ↓reduceIte]
  exact mul_div_cancel_right₀ d₂ (canonicalStableConst_pos hα.1 hα.2.le).ne'

end AgParams

/-! ### 2. Gamma/Laplace Moment Identities -/

private lemma alphaStable_one_integral_eq {p : ℝ} (hp : p ∈ Ioo 1 2) {f : ℝ → ℝ} :
    ∫ lam in Ioi (0 : ℝ), f lam ∂ProbabilityTheory.alphaStableLevyMeasure p 1 =
      ∫ lam in Ioi (0 : ℝ), f lam * lam ^ (-1 - p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  rw [ProbabilityTheory.alphaStableLevyMeasure_def, restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul
      (ProbabilityTheory.measurable_alphaStableLevyDensity p 1).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
  rw [ENNReal.toReal_ofReal (ProbabilityTheory.alphaStableLevyDensity_nonneg p 1 lam),
    ProbabilityTheory.alphaStableLevyDensity_of_pos hp0 hp.2 one_pos hlam, smul_eq_mul,
    one_div, ← Real.rpow_neg hlam.le, show -(p + 1) = -1 - p by ring, mul_comm]

/-- Compensated Laplace power representation: for $p \in (1, 2)$ and $z \ge 0$,
$\int_{(0, \infty)} (e^{-\lambda z} - 1 + \lambda z) \lambda^{-1 - p}\,\mathrm{d}\lambda =
\frac{\Gamma(2 - p)}{p (p - 1)} z^p$. -/
theorem integral_exp_sub_one_add_mul_rpow {p z : ℝ} (hp : p ∈ Ioo 1 2) (hz : 0 ≤ z) :
    ∫ lam in Ioi (0 : ℝ), (Real.exp (-lam * z) - 1 + lam * z) * lam ^ (-1 - p) =
      (Real.Gamma (2 - p) / (p * (p - 1))) * z ^ p := by
  have heq : (fun lam : ℝ ↦ (Real.exp (-lam * z) - 1 + lam * z) * lam ^ (-1 - p)) =
      fun lam ↦ (Real.exp (-z * lam) - 1 + z * lam) * lam ^ (-1 - p) :=
    funext fun lam ↦ by rw [show -lam * z = -z * lam by ring, mul_comm lam z]
  rw [heq, ← alphaStable_one_integral_eq hp, ← jumpLaplaceExponent_def,
    jumpLaplaceExponent_alphaStableLevyMeasure hp.1 hp.2 one_pos hz,
    canonicalStableConst_of_ne_two hp.2.ne, one_mul]

/-- Integrability of $\lambda \mapsto (e^{-\lambda z} - 1 + \lambda z) \lambda^{-1 - p}$ on
$(0, \infty)$ for $p \in (1, 2)$ and $z \ge 0$. -/
theorem integrableOn_exp_sub_one_add_mul_rpow {p z : ℝ} (hp : p ∈ Ioo 1 2) (hz : 0 ≤ z) :
    IntegrableOn (fun lam : ℝ ↦ (Real.exp (-lam * z) - 1 + lam * z) * lam ^ (-1 - p))
      (Ioi 0) volume := by
  rcases hz.eq_or_lt with rfl | hz_pos
  · simp
  · refine Integrable.of_integral_ne_zero ?_
    rw [integral_exp_sub_one_add_mul_rpow hp hz_pos.le]
    exact mul_ne_zero (div_pos (Real.Gamma_pos_of_pos (by linarith [hp.2]))
      (mul_pos (zero_lt_one.trans hp.1) (by linarith [hp.1]))).ne'
      (Real.rpow_pos_of_pos hz_pos p).ne'

/-- Compensated power-law constant
$c_{\alpha, p} = c_\alpha \frac{p (p - 1)}{\Gamma(2 - p)} \Gamma(\alpha - p)$. -/
def stablePowerConst (α p : ℝ) : ℝ :=
  canonicalStableConst α * (p * (p - 1) / Real.Gamma (2 - p)) * Real.Gamma (α - p)

/-- Definitional unfolding of `stablePowerConst`. -/
theorem stablePowerConst_def (α p : ℝ) :
    stablePowerConst α p =
      canonicalStableConst α * (p * (p - 1) / Real.Gamma (2 - p)) * Real.Gamma (α - p) := rfl

/-- Strict positivity of `stablePowerConst α p` for $1 < p < \alpha \le 2$. -/
theorem stablePowerConst_pos {α p : ℝ} (hp : 1 < p) (hpα : p < α) (hα2 : α ≤ 2) :
    0 < stablePowerConst α p :=
  mul_pos (mul_pos (canonicalStableConst_pos (hp.trans hpα) hα2)
    (div_pos (mul_pos (zero_lt_one.trans hp) (by linarith))
      (Real.Gamma_pos_of_pos (by linarith))))
    (Real.Gamma_pos_of_pos (by linarith))

/-- Fractional-moment ODE coefficient
$h_{\alpha_k} = \frac{p (p - 1)}{\Gamma(2 - p)} \Gamma(\alpha_k - p) \eta_k$. -/
def AgParams.momentCoeff (P : AgParams) (p : ℝ) (k : Fin P.g) : ℝ :=
  (p * (p - 1) / Real.Gamma (2 - p)) * Real.Gamma (P.α k - p) * P.η k

/-- Definitional unfolding of `AgParams.momentCoeff`. -/
theorem AgParams.momentCoeff_def (P : AgParams) (p : ℝ) (k : Fin P.g) :
    P.momentCoeff p k =
      (p * (p - 1) / Real.Gamma (2 - p)) * Real.Gamma (P.α k - p) * P.η k := rfl

/-- Relation $h_{\alpha_k} = d_k c_{\alpha_k, p}$ between `AgParams.momentCoeff` and
`stablePowerConst`. -/
theorem AgParams.momentCoeff_eq_d_mul_stablePowerConst (P : AgParams) (p : ℝ) (k : Fin P.g) :
    P.momentCoeff p k = P.d k * stablePowerConst (P.α k) p := by
  rw [AgParams.momentCoeff_def, AgParams.d_def, stablePowerConst_def]
  have hc : canonicalStableConst (P.α k) ≠ 0 :=
    (canonicalStableConst_pos (P.hα_mem k).1 (P.hα_mem k).2).ne'
  field_simp [hc]

/-- Strict positivity of `P.momentCoeff p k` for $1 < p < \alpha_k$. -/
theorem AgParams.momentCoeff_pos (P : AgParams) {p : ℝ} {k : Fin P.g}
    (hp : 1 < p) (hpk : p < P.α k) : 0 < P.momentCoeff p k := by
  rw [P.momentCoeff_eq_d_mul_stablePowerConst]
  exact mul_pos (P.d_pos k) (stablePowerConst_pos hp hpk (P.hα_mem k).2)

/-- First Laplace-weight identity: for $1 < p < 2$ and $z \ge 0$,
$\frac{p (p - 1)}{\Gamma(2 - p)} \int_{(0, \infty)} \lambda (1 - e^{-\lambda z}) \lambda^{-1 - p}\,
\mathrm{d}\lambda = p z^{p - 1}$. -/
theorem laplace_weight_one_sub_exp {p z : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hz : 0 ≤ z) :
    (p * (p - 1) / Real.Gamma (2 - p)) *
        ∫ lam in Ioi (0 : ℝ), lam * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p) =
      p * z ^ (p - 1) := by
  have hp : p ∈ Ioo 1 2 := ⟨hp1, hp2⟩
  rcases hz.eq_or_lt with rfl | hz_pos
  · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · let ρ := ProbabilityTheory.alphaStableLevyMeasure p 1
    have hρ : IsPosMartingaleJumpMeasure ρ :=
      (isNontrivialPosJumpMeasure_alphaStableLevyMeasure hp1 hp2 one_pos).isPosMartingaleJumpMeasure
    have hd1 := hasDerivAt_jumpLaplaceExponent hρ hz_pos
    have hd2 : HasDerivAt (jumpLaplaceExponent ρ)
        ((Real.Gamma (2 - p) / (p - 1)) * z ^ (p - 1)) z := by
      have heq : EqOn (jumpLaplaceExponent ρ)
          (fun u : ℝ ↦ (Real.Gamma (2 - p) / (p * (p - 1))) * u ^ p) (Ioi 0) := fun u hu ↦ by
        rw [jumpLaplaceExponent_alphaStableLevyMeasure hp1 hp2 one_pos hu.le,
          canonicalStableConst_of_ne_two hp2.ne, one_mul]
      refine (((Real.hasDerivAt_rpow_const (p := p) (Or.inl hz_pos.ne')).const_mul
        (Real.Gamma (2 - p) / (p * (p - 1)))).congr_deriv ?_).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hz_pos) heq)
      have hp0 : p ≠ 0 := by linarith
      have hp1' : p - 1 ≠ 0 := by linarith
      field_simp [hp0, hp1']
    have hval : ∫ lam in Ioi (0 : ℝ), (1 - Real.exp (-z * lam)) * lam ∂ρ =
        (Real.Gamma (2 - p) / (p - 1)) * z ^ (p - 1) := hd1.unique hd2
    rw [alphaStable_one_integral_eq hp] at hval
    have hcongr : ∫ lam in Ioi (0 : ℝ), lam * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p) =
        ∫ lam in Ioi (0 : ℝ), ((1 - Real.exp (-z * lam)) * lam) * lam ^ (-1 - p) :=
      setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ by
        rw [show -lam * z = -z * lam by ring]; ring
    rw [hcongr, hval]
    have hΓ : Real.Gamma (2 - p) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hp1' : p - 1 ≠ 0 := by linarith
    field_simp [hΓ, hp1']

/-- Integrability of $\lambda \mapsto \lambda (1 - e^{-\lambda z}) \lambda^{-1 - p}$ on
$(0, \infty)$ for $1 < p < 2$ and $z \ge 0$. -/
theorem integrableOn_laplace_weight_one_sub_exp {p z : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hz : 0 ≤ z) :
    IntegrableOn (fun lam : ℝ ↦ lam * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p))
      (Ioi 0) volume := by
  rcases hz.eq_or_lt with rfl | hz_pos
  · simp
  · refine Integrable.of_integral_ne_zero fun h0 ↦ ?_
    have h := laplace_weight_one_sub_exp hp1 hp2 hz_pos.le
    rw [h0, mul_zero] at h
    exact (mul_pos (zero_lt_one.trans hp1) (Real.rpow_pos_of_pos hz_pos _)).ne' h.symm

/-- Second Laplace-weight identity: for $1 < p < 2$ and $z \ge 0$,
$\frac{p (p - 1)}{\Gamma(2 - p)} \int_{(0, \infty)} z e^{-\lambda z} \lambda^{1 - p}\,
\mathrm{d}\lambda = p (p - 1) z^{p - 1}$. -/
theorem laplace_weight_mul_exp_one_sub_p {p z : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hz : 0 ≤ z) :
    (p * (p - 1) / Real.Gamma (2 - p)) *
        ∫ lam in Ioi (0 : ℝ), z * Real.exp (-lam * z) * lam ^ (1 - p) =
      p * (p - 1) * z ^ (p - 1) := by
  rcases hz.eq_or_lt with rfl | hz_pos
  · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · have hcongr : ∫ lam in Ioi (0 : ℝ), z * Real.exp (-lam * z) * lam ^ (1 - p) =
        z * ∫ lam in Ioi (0 : ℝ), lam ^ ((2 - p) - 1) * Real.exp (-(z * lam)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_
      rw [show (2 - p) - 1 = 1 - p by ring, show -(z * lam) = -lam * z by ring]; ring
    rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < 2 - p) hz_pos,
      one_div, Real.inv_rpow hz_pos.le, ← Real.rpow_neg hz_pos.le,
      show -(2 - p) = p - 2 by ring]
    have hpow : z * (z ^ (p - 2) * Real.Gamma (2 - p)) = Real.Gamma (2 - p) * z ^ (p - 1) := by
      calc z * (z ^ (p - 2) * Real.Gamma (2 - p))
          = Real.Gamma (2 - p) * (z ^ (1 : ℝ) * z ^ (p - 2)) := by rw [Real.rpow_one]; ring
        _ = Real.Gamma (2 - p) * z ^ (p - 1) := by
          rw [← Real.rpow_add hz_pos]; congr 2; ring
    rw [hpow]
    have hΓ : Real.Gamma (2 - p) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hΓ]

/-- Third Laplace-weight identity: for $1 < p < \alpha < 2$ and $z \ge 0$,
$\frac{p (p - 1)}{\Gamma(2 - p)} \int_{(0, \infty)} z e^{-\lambda z} \lambda^{\alpha - 1 - p}\,
\mathrm{d}\lambda = \frac{p (p - 1)}{\Gamma(2 - p)} \Gamma(\alpha - p) z^{p + 1 - \alpha}$. -/
theorem laplace_weight_mul_exp_alpha_sub_one_sub_p {p α z : ℝ} (hp1 : 1 < p) (hpα : p < α)
    (hα2 : α < 2) (hz : 0 ≤ z) :
    (p * (p - 1) / Real.Gamma (2 - p)) *
        ∫ lam in Ioi (0 : ℝ), z * Real.exp (-lam * z) * lam ^ (α - 1 - p) =
      (p * (p - 1) / Real.Gamma (2 - p)) * Real.Gamma (α - p) * z ^ (p + 1 - α) := by
  rcases hz.eq_or_lt with rfl | hz_pos
  · simp [Real.zero_rpow (by linarith : p + 1 - α ≠ 0)]
  · have hcongr : ∫ lam in Ioi (0 : ℝ), z * Real.exp (-lam * z) * lam ^ (α - 1 - p) =
        z * ∫ lam in Ioi (0 : ℝ), lam ^ ((α - p) - 1) * Real.exp (-(z * lam)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_
      rw [show (α - p) - 1 = α - 1 - p by ring, show -(z * lam) = -lam * z by ring]; ring
    rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < α - p) hz_pos,
      one_div, Real.inv_rpow hz_pos.le, ← Real.rpow_neg hz_pos.le,
      show -(α - p) = p - α by ring]
    have hpow : z * (z ^ (p - α) * Real.Gamma (α - p)) =
        Real.Gamma (α - p) * z ^ (p + 1 - α) := by
      calc z * (z ^ (p - α) * Real.Gamma (α - p))
          = Real.Gamma (α - p) * (z ^ (1 : ℝ) * z ^ (p - α)) := by rw [Real.rpow_one]; ring
        _ = Real.Gamma (α - p) * z ^ (p + 1 - α) := by
          rw [← Real.rpow_add hz_pos]; congr 2; ring
    rw [hpow, mul_assoc]

/-- Exact compensated power-law integral: for $1 < p < \alpha < 2$ and $x > 0$,
$v \mapsto ((x + v)^p - x^p - p x^{p - 1} v) v^{-1 - \alpha}$ is integrable on $(0, \infty)$ and
$\int_{(0, \infty)} ((x + v)^p - x^p - p x^{p - 1} v) v^{-1 - \alpha}\,\mathrm{d}v =
c_{\alpha, p} x^{p - \alpha}$. -/
theorem integral_rpow_taylor_mul_rpow {p α x : ℝ} (hp1 : 1 < p) (hpα : p < α) (hα2 : α < 2)
    (hx : 0 < x) :
    IntegrableOn (fun v : ℝ ↦ ((x + v) ^ p - x ^ p - p * x ^ (p - 1) * v) * v ^ (-1 - α))
        (Ioi 0) volume ∧
      ∫ v in Ioi (0 : ℝ), ((x + v) ^ p - x ^ p - p * x ^ (p - 1) * v) * v ^ (-1 - α) =
        stablePowerConst α p * x ^ (p - α) := by
  have hp2 : p < 2 := hpα.trans hα2
  have hp : p ∈ Ioo 1 2 := ⟨hp1, hp2⟩
  have hα : α ∈ Ioo 1 2 := ⟨hp1.trans hpα, hα2⟩
  let cp : ℝ := p * (p - 1) / Real.Gamma (2 - p)
  have hcp_pos : 0 < cp := div_pos (mul_pos (zero_lt_one.trans hp1) (by linarith))
    (Real.Gamma_pos_of_pos (by linarith))
  have htaylor_rep : ∀ v > (0 : ℝ),
      (x + v) ^ p - x ^ p - p * x ^ (p - 1) * v =
        cp * ∫ lam in Ioi (0 : ℝ),
          Real.exp (-lam * x) * (Real.exp (-lam * v) - 1 + lam * v) * lam ^ (-1 - p) :=
    fun v hv ↦ by
      have hxv : 0 ≤ x + v := (add_pos hx hv).le
      have h1 := integral_exp_sub_one_add_mul_rpow hp hxv
      have h2 := integral_exp_sub_one_add_mul_rpow hp hx.le
      have h3 := laplace_weight_one_sub_exp hp1 hp2 hx.le
      have hΓ : Real.Gamma (2 - p) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hp_ne : p * (p - 1) ≠ 0 := (mul_pos (zero_lt_one.trans hp1) (by linarith)).ne'
      have he1 : (x + v) ^ p = cp * ∫ lam in Ioi (0 : ℝ),
          (Real.exp (-lam * (x + v)) - 1 + lam * (x + v)) * lam ^ (-1 - p) := by
        rw [h1]; dsimp [cp]; field_simp [hΓ, hp_ne]
      have he2 : x ^ p = cp * ∫ lam in Ioi (0 : ℝ),
          (Real.exp (-lam * x) - 1 + lam * x) * lam ^ (-1 - p) := by
        rw [h2]; dsimp [cp]; field_simp [hΓ, hp_ne]
      have he3 : p * x ^ (p - 1) * v = cp * ∫ lam in Ioi (0 : ℝ),
          v * (lam * (1 - Real.exp (-lam * x)) * lam ^ (-1 - p)) := by
        rw [MeasureTheory.integral_const_mul, ← h3]; dsimp [cp]; ring
      have hint1 := integrableOn_exp_sub_one_add_mul_rpow hp hxv
      have hint2 := integrableOn_exp_sub_one_add_mul_rpow hp hx.le
      have hint3 := (integrableOn_laplace_weight_one_sub_exp hp1 hp2 hx.le).const_mul v
      have hdiff12 :
          (∫ lam in Ioi (0 : ℝ), (Real.exp (-lam * (x + v)) - 1 + lam * (x + v)) * lam ^ (-1 - p)) -
            ∫ lam in Ioi (0 : ℝ), (Real.exp (-lam * x) - 1 + lam * x) * lam ^ (-1 - p) =
          ∫ lam in Ioi (0 : ℝ), ((Real.exp (-lam * (x + v)) - 1 + lam * (x + v)) * lam ^ (-1 - p) -
            (Real.exp (-lam * x) - 1 + lam * x) * lam ^ (-1 - p)) :=
        (integral_sub hint1 hint2).symm
      have hdiff123 :
          (∫ lam in Ioi (0 : ℝ), ((Real.exp (-lam * (x + v)) - 1 + lam * (x + v)) * lam ^ (-1 - p) -
            (Real.exp (-lam * x) - 1 + lam * x) * lam ^ (-1 - p))) -
            ∫ lam in Ioi (0 : ℝ), v * (lam * (1 - Real.exp (-lam * x)) * lam ^ (-1 - p)) =
          ∫ lam in Ioi (0 : ℝ), (((Real.exp (-lam * (x + v)) - 1 + lam * (x + v)) * lam ^ (-1 - p) -
            (Real.exp (-lam * x) - 1 + lam * x) * lam ^ (-1 - p)) -
            v * (lam * (1 - Real.exp (-lam * x)) * lam ^ (-1 - p))) :=
        (integral_sub (hint1.sub hint2) hint3).symm
      rw [he1, he2, he3, ← mul_sub, ← mul_sub, hdiff12, hdiff123]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_
      rw [show -lam * (x + v) = -lam * x + (-lam * v) by ring, Real.exp_add]; ring
  let μIoi : Measure ℝ := volume.restrict (Ioi 0)
  let K : ℝ → ℝ → ℝ≥0∞ := fun v lam ↦
    ENNReal.ofReal (cp * Real.exp (-lam * x) * (Real.exp (-lam * v) - 1 + lam * v) *
      lam ^ (-1 - p) * v ^ (-1 - α))
  have hK_nn : ∀ v > (0 : ℝ), ∀ lam > (0 : ℝ),
      0 ≤ Real.exp (-lam * x) * (Real.exp (-lam * v) - 1 + lam * v) * lam ^ (-1 - p) :=
    fun v hv lam hlam ↦ mul_nonneg (mul_nonneg (Real.exp_nonneg _)
      (by linarith [Real.add_one_le_exp (-lam * v)])) (Real.rpow_nonneg hlam.le _)
  have hv_int : ∀ v > (0 : ℝ),
      ENNReal.ofReal (((x + v) ^ p - x ^ p - p * x ^ (p - 1) * v) * v ^ (-1 - α)) =
        ∫⁻ lam, K v lam ∂μIoi := fun v hv ↦ by
    have hker_int : IntegrableOn (fun lam : ℝ ↦
        Real.exp (-lam * x) * (Real.exp (-lam * v) - 1 + lam * v) * lam ^ (-1 - p))
        (Ioi 0) volume := by
      have hsub := ((integrableOn_exp_sub_one_add_mul_rpow hp (add_pos hx hv).le).sub
        (integrableOn_exp_sub_one_add_mul_rpow hp hx.le)).sub
        ((integrableOn_laplace_weight_one_sub_exp hp1 hp2 hx.le).const_mul v)
      refine hsub.congr_fun (fun lam _ ↦ ?_) measurableSet_Ioi
      simp only [Pi.sub_apply]
      rw [show -lam * (x + v) = -lam * x + (-lam * v) by ring, Real.exp_add]; ring
    have hc_int : Integrable (fun lam : ℝ ↦
        cp * (Real.exp (-lam * x) * (Real.exp (-lam * v) - 1 + lam * v) * lam ^ (-1 - p)) *
          v ^ (-1 - α)) μIoi := (hker_int.const_mul cp).mul_const (v ^ (-1 - α))
    have hnonneg : ∀ᵐ lam ∂μIoi,
        0 ≤ cp * (Real.exp (-lam * x) * (Real.exp (-lam * v) - 1 + lam * v) * lam ^ (-1 - p)) *
          v ^ (-1 - α) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun lam hlam ↦
        mul_nonneg (mul_nonneg hcp_pos.le (hK_nn v hv lam hlam)) (Real.rpow_nonneg hv.le _)
    have hl := (ofReal_integral_eq_lintegral_ofReal hc_int hnonneg).symm
    have hval : ∫ lam, cp * (Real.exp (-lam * x) * (Real.exp (-lam * v) - 1 + lam * v) *
          lam ^ (-1 - p)) * v ^ (-1 - α) ∂μIoi =
        ((x + v) ^ p - x ^ p - p * x ^ (p - 1) * v) * v ^ (-1 - α) := by
      rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul, htaylor_rep v hv]
    have hcongr : ∫⁻ lam, ENNReal.ofReal (cp * (Real.exp (-lam * x) *
          (Real.exp (-lam * v) - 1 + lam * v) * lam ^ (-1 - p)) * v ^ (-1 - α)) ∂μIoi =
        ∫⁻ lam, K v lam ∂μIoi :=
      lintegral_congr_ae (ae_of_all _ fun lam ↦ by dsimp [K]; ring_nf)
    calc ENNReal.ofReal (((x + v) ^ p - x ^ p - p * x ^ (p - 1) * v) * v ^ (-1 - α))
        = ENNReal.ofReal (∫ lam, cp * (Real.exp (-lam * x) * (Real.exp (-lam * v) - 1 + lam * v) *
            lam ^ (-1 - p)) * v ^ (-1 - α) ∂μIoi) := by rw [hval]
      _ = ∫⁻ lam, ENNReal.ofReal (cp * (Real.exp (-lam * x) *
            (Real.exp (-lam * v) - 1 + lam * v) * lam ^ (-1 - p)) * v ^ (-1 - α)) ∂μIoi :=
          hl.symm
      _ = ∫⁻ lam, K v lam ∂μIoi := hcongr
  have hlam_int : ∀ lam > (0 : ℝ), ∫⁻ v, K v lam ∂μIoi =
      ENNReal.ofReal (cp * canonicalStableConst α *
        (lam ^ ((α - p) - 1) * Real.exp (-(x * lam)))) := fun lam hlam ↦ by
    have hv_b := integrableOn_exp_sub_one_add_mul_rpow hα hlam.le
    have hv_val := integral_exp_sub_one_add_mul_rpow hα hlam.le
    rw [← canonicalStableConst_of_ne_two hα2.ne] at hv_val
    let c_lam : ℝ := cp * Real.exp (-lam * x) * lam ^ (-1 - p)
    have hc_pos : 0 ≤ c_lam :=
      mul_nonneg (mul_nonneg hcp_pos.le (Real.exp_nonneg _)) (Real.rpow_nonneg hlam.le _)
    have hint_c : Integrable (fun v : ℝ ↦
        c_lam * ((Real.exp (-v * lam) - 1 + v * lam) * v ^ (-1 - α))) μIoi :=
      hv_b.const_mul c_lam
    have hnn_c : ∀ᵐ v ∂μIoi,
        0 ≤ c_lam * ((Real.exp (-v * lam) - 1 + v * lam) * v ^ (-1 - α)) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ mul_nonneg hc_pos
        (mul_nonneg (by linarith [Real.add_one_le_exp (-v * lam)]) (Real.rpow_nonneg hv.le _))
    have hl := (ofReal_integral_eq_lintegral_ofReal hint_c hnn_c).symm
    have hcongr : ∫⁻ v, K v lam ∂μIoi = ∫⁻ v,
        ENNReal.ofReal (c_lam * ((Real.exp (-v * lam) - 1 + v * lam) * v ^ (-1 - α))) ∂μIoi :=
      lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun v _ ↦ by
        dsimp [K, c_lam]; rw [show -lam * v = -v * lam by ring, mul_comm lam v]; ring_nf)
    rw [hcongr, hl, MeasureTheory.integral_const_mul]
    change ENNReal.ofReal (c_lam * ∫ v in Ioi (0 : ℝ),
      (Real.exp (-v * lam) - 1 + v * lam) * v ^ (-1 - α)) = _
    rw [hv_val]
    congr 1
    dsimp [c_lam]
    have hpow : lam ^ (-1 - p) * lam ^ α = lam ^ ((α - p) - 1) := by
      rw [← Real.rpow_add hlam]; congr 1; ring
    rw [show -lam * x = -(x * lam) by ring]
    calc cp * Real.exp (-(x * lam)) * lam ^ (-1 - p) * (canonicalStableConst α * lam ^ α)
        = cp * canonicalStableConst α * ((lam ^ (-1 - p) * lam ^ α) * Real.exp (-(x * lam))) := by
          ring
      _ = cp * canonicalStableConst α * (lam ^ ((α - p) - 1) * Real.exp (-(x * lam))) := by
          rw [hpow]
  have houter_int : Integrable (fun lam : ℝ ↦
      cp * canonicalStableConst α * (lam ^ ((α - p) - 1) * Real.exp (-(x * lam)))) μIoi := by
    refine Integrable.const_mul (Integrable.of_integral_ne_zero ?_) _
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < α - p) hx]
    exact mul_ne_zero (Real.rpow_pos_of_pos (one_div_pos.mpr hx) _).ne'
      (Real.Gamma_pos_of_pos (by linarith)).ne'
  have houter_val : ∫⁻ lam, ENNReal.ofReal (cp * canonicalStableConst α *
      (lam ^ ((α - p) - 1) * Real.exp (-(x * lam)))) ∂μIoi =
      ENNReal.ofReal (stablePowerConst α p * x ^ (p - α)) := by
    have hnn : ∀ᵐ lam ∂μIoi, 0 ≤ cp * canonicalStableConst α *
        (lam ^ ((α - p) - 1) * Real.exp (-(x * lam))) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun lam hlam ↦
        mul_nonneg (mul_nonneg hcp_pos.le
          (canonicalStableConst_pos (hp1.trans hpα) hα2.le).le)
          (mul_nonneg (Real.rpow_nonneg hlam.le _) (Real.exp_nonneg _))
    rw [← ofReal_integral_eq_lintegral_ofReal houter_int hnn, MeasureTheory.integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < α - p) hx,
      one_div, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, show -(α - p) = p - α by ring]
    congr 1; rw [stablePowerConst_def]; dsimp [cp]; ring
  have hmeas_K : AEMeasurable (Function.uncurry K) (μIoi.prod μIoi) :=
    (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable
  have htonelli : ∫⁻ v, ENNReal.ofReal
      (((x + v) ^ p - x ^ p - p * x ^ (p - 1) * v) * v ^ (-1 - α)) ∂μIoi =
      ENNReal.ofReal (stablePowerConst α p * x ^ (p - α)) := by
    rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono hv_int),
      lintegral_lintegral_swap hmeas_K,
      lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono hlam_int), houter_val]
  have hf_nn : ∀ v > (0 : ℝ),
      0 ≤ ((x + v) ^ p - x ^ p - p * x ^ (p - 1) * v) * v ^ (-1 - α) := fun v hv ↦ by
    rw [htaylor_rep v hv]
    exact mul_nonneg (mul_nonneg hcp_pos.le
      (setIntegral_nonneg measurableSet_Ioi fun lam hlam ↦ hK_nn v hv lam hlam))
      (Real.rpow_nonneg hv.le _)
  have hint_f : IntegrableOn
      (fun v : ℝ ↦ ((x + v) ^ p - x ^ p - p * x ^ (p - 1) * v) * v ^ (-1 - α))
      (Ioi 0) volume := by
    refine ⟨(ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi), ?_⟩
    · intro v hv
      exact (((continuousAt_id.const_add x).rpow_const (Or.inl (add_pos hx hv).ne')
        |>.sub continuousAt_const |>.sub (continuousAt_id.const_mul _)).mul
        (continuousAt_id.rpow_const (Or.inl hv.ne'))).continuousWithinAt
    · rw [HasFiniteIntegral]
      refine (lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ ?_)).trans_lt
        (htonelli.trans_lt ENNReal.ofReal_lt_top)
      exact Real.eNorm_eq_ofReal (hf_nn v hv)
  refine ⟨hint_f, ?_⟩
  have heq_int := integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono hf_nn) hint_f.aestronglyMeasurable
  rw [heq_int, htonelli, ENNReal.toReal_ofReal
    (mul_nonneg (stablePowerConst_pos hp1 hpα hα2.le).le (Real.rpow_nonneg hx.le _))]

namespace AgParams

/-- Fractional-moment ODE vector field for $I_p(t) = e^{-a p t} \mathcal{E}_p(t)$ on $\mathbb{R}$,
clamped nonnegatively via $\max(0, y)$. -/
def momentODEField (P : AgParams) (p t y : ℝ) : ℝ :=
  Real.exp (-P.a * t) * (P.diffCoeff * (p - 1) + P.b) * p * (max 0 y) ^ ((p - 1) / p) +
    ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
      Real.exp (P.a * (1 - P.α k) * t) * P.momentCoeff p k *
        (max 0 y) ^ ((p + 1 - P.α k) / p)

/-- Definitional unfolding of `AgParams.momentODEField`. -/
theorem momentODEField_def (P : AgParams) (p t y : ℝ) :
    P.momentODEField p t y =
      Real.exp (-P.a * t) * (P.diffCoeff * (p - 1) + P.b) * p * (max 0 y) ^ ((p - 1) / p) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
          Real.exp (P.a * (1 - P.α k) * t) * P.momentCoeff p k *
            (max 0 y) ^ ((p + 1 - P.α k) / p) := rfl

/-- Autonomous fractional-moment ODE vector field for $E_p(t) = e^{a p t} I_p(t)$, clamped via
$\max(0, e)$. -/
def autonomousMomentField (P : AgParams) (p e : ℝ) : ℝ :=
  P.a * p * max 0 e + (P.diffCoeff * (p - 1) + P.b) * p * (max 0 e) ^ ((p - 1) / p) +
    ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
      P.momentCoeff p k * (max 0 e) ^ ((p + 1 - P.α k) / p)

/-- Definitional unfolding of `AgParams.autonomousMomentField`. -/
theorem autonomousMomentField_def (P : AgParams) (p e : ℝ) :
    P.autonomousMomentField p e =
      P.a * p * max 0 e + (P.diffCoeff * (p - 1) + P.b) * p * (max 0 e) ^ ((p - 1) / p) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
          P.momentCoeff p k * (max 0 e) ^ ((p + 1 - P.α k) / p) := rfl

/-- Exact un-clamped agreement of `P.momentODEField` for $y \ge 0$. -/
theorem momentODEField_of_nonneg (P : AgParams) (p t : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    P.momentODEField p t y =
      Real.exp (-P.a * t) * (P.diffCoeff * (p - 1) + P.b) * p * y ^ ((p - 1) / p) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
          Real.exp (P.a * (1 - P.α k) * t) * P.momentCoeff p k * y ^ ((p + 1 - P.α k) / p) := by
  simp [momentODEField_def, max_eq_right hy]

@[simp, grind =]
theorem momentODEField_zero_right (P : AgParams) {p : ℝ} (hp : p ∈ Ioo 1 (P.α P.lastIdx))
    (t : ℝ) : P.momentODEField p t 0 = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  rw [P.momentODEField_of_nonneg p t le_rfl,
    Real.zero_rpow (div_pos (by linarith [hp.1]) hp0).ne', mul_zero, zero_add]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk2 : P.α k < 2 := (Finset.mem_filter.mp hk).2
  rw [Real.zero_rpow (div_pos (by linarith [hp.1, hk2]) hp0).ne', mul_zero]

@[simp, grind =]
theorem autonomousMomentField_zero_right (P : AgParams) {p : ℝ}
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) : P.autonomousMomentField p 0 = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  rw [autonomousMomentField_def, max_self, mul_zero,
    Real.zero_rpow (div_pos (by linarith [hp.1]) hp0).ne', mul_zero, add_zero, zero_add]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk2 : P.α k < 2 := (Finset.mem_filter.mp hk).2
  rw [Real.zero_rpow (div_pos (by linarith [hp.1, hk2]) hp0).ne', mul_zero]

end AgParams

end Papers.arxiv_2402_07503
