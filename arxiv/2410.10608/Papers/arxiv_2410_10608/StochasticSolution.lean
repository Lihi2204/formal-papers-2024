module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Angelani, Alessandro De Gregorio,
   Roberto Garra, "Generalized time-fractional kinetic-type equations with multiple parameters",
   arXiv:2410.10608 (v1), https://arxiv.org/abs/2410.10608. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10608.Defs
public import PaperLib.Analysis.CompletelyMonotone.GeometricMean
public import PaperLib.Analysis.CompletelyMonotone.Subordination
public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.InverseSubordinatorDensity
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Representation
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Uniqueness
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompleteBernstein
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Analysis.CompletelyMonotone.StieltjesClosure
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.CompletelyMonotone.Composition
import TauCeti.Analysis.CompletelyMonotone.OpenClosure
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompletelyMonotone

/-!
# Stochastic Solutions to the Generalized Telegraph-Type Equation

Formalizes Section 3 of Angelani, De Gregorio, and Garra (`arXiv:2410.10608v1`) under standard
Lean axioms:

- Complete Bernstein property of the Laplace–Fourier characteristic symbol
  $z(s) = \sqrt{s^\eta(s^\epsilon + \alpha)}$ on the parameter region
  $\{(\eta, \epsilon) : 0 < \eta < 2,\, 0 < \epsilon < \min(1, 2 - \eta)\}$ for all $\alpha \ge 0$,
  as well as on $\{(\eta, \epsilon) : 0 < \eta + \epsilon < 2\}$ when $\alpha = 0$.
- Complete monotonicity of the spatial Laplace solution $\tilde{P}(x, s)$ on $(0, \infty)$ and
  uniqueness of its Bernstein–Widder representing measure.
- Asymptotic growth of $z(s)$ and characterization of its Lévy–Khintchine triplet $(0, 0, \mu)$ as
  driftless with infinite total Lévy measure $\mu([0, \infty)) = \infty$.
- Concrete Poisson random measure realization of the driftless subordinator $L(t)$ with Laplace
  exponent $z(s)$ via `ProbabilityTheory.prmSubordinator`, transition semigroup equality, tail
  duality $Y(t) \le x \iff t \le L(x)$ for $Y(t) = \inf\{u > 0 : L(u) > t\}$, explicit
  Meerschaert–Scheffler transition density $w(x, t) = \int_{[0, t)} \mu((t - u, \infty))\,
  P_{L(x)}(\mathrm{d}u)$ (`zInverseSubordinatorDensity`), its unconditional Laplace transform
  $(z(s)/s)\,e^{-x z(s)}$, almost-everywhere cumulative tail duality against $P_{L(x)}([t,
  \infty))$,
  and identification of $\tilde{P}(x, s)$ with the Laplace transform of the symmetric
  Rademacher-scaled density $\frac{1}{2v} w(|x|/v, t)$ of $Z(t) = v D Y(t)$ for all
  $x \in \mathbb{R}$.
- Special stochastic regimes for time-fractional diffusion ($\alpha = 0$, $0 < \eta + \epsilon < 1$)
  and the one-parameter time-fractional telegraph equation ($\alpha > 0$, $\eta = \epsilon \in
  (1/2, 1)$).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_10608

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. Complete Bernstein Function Theorem for $z(s)$ -/

/-- At $s = 0$, the characteristic symbol $z(0) = \sqrt{0^\eta(0^\epsilon + \alpha)}$ vanishes
whenever $\eta > 0$. -/
theorem zFun_zero {α η ε : ℝ} (hη : 0 < η) : zFun α η ε 0 = 0 := by
  change Real.sqrt ((0 : ℝ) ^ η * ((0 : ℝ) ^ ε + α)) = 0
  rw [Real.zero_rpow hη.ne', zero_mul, Real.sqrt_zero]

/-- Nonnegativity of $z(s)$ for all $s \in \mathbb{R}$. -/
theorem zFun_nonneg (α η ε s : ℝ) : 0 ≤ zFun α η ε s :=
  Real.sqrt_nonneg _

/-- Positivity of $z(s)$ for $s > 0$ and $\alpha \ge 0$. -/
theorem zFun_pos {α η ε s : ℝ} (hα : 0 ≤ α) (hs : 0 < s) : 0 < zFun α η ε s :=
  Real.sqrt_pos.mpr (mul_pos (Real.rpow_pos_of_pos hs η)
    (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hs ε) hα))

/-- At $\alpha = 0$ and $\eta + \epsilon > 0$, $z(s) = s^{(\eta + \epsilon)/2}$ for all
$s \ge 0$. -/
theorem zFun_zero_alpha_eq_rpow {η ε : ℝ} (hsum : 0 < η + ε) {s : ℝ} (hs : 0 ≤ s) :
    zFun 0 η ε s = s ^ ((η + ε) / 2) := by
  change Real.sqrt (s ^ η * (s ^ ε + 0)) = s ^ ((η + ε) / 2)
  rcases hs.eq_or_lt with rfl | hs_pos
  · rw [add_zero, Real.sqrt_eq_rpow, Real.zero_rpow (by linarith : (η + ε) / 2 ≠ 0)]
    rcases lt_or_ge 0 η with hη | hη
    · rw [Real.zero_rpow hη.ne', zero_mul, Real.zero_rpow (by positivity)]
    · have hε : 0 < ε := by linarith
      rw [Real.zero_rpow hε.ne', mul_zero, Real.zero_rpow (by positivity)]
  · rw [add_zero, ← Real.rpow_add hs_pos, Real.sqrt_eq_rpow, ← Real.rpow_mul hs_pos.le]
    congr 1
    ring

/-- On the unit square $0 < \eta \le 1$, $0 < \epsilon < 1$ with $\alpha \ge 0$, the function
$z(s) = \sqrt{s^\eta(s^\epsilon + \alpha)}$ is a complete Bernstein function. -/
theorem isCompleteBernsteinFunction_zFun_of_unit_square {α η ε : ℝ}
    (hα : 0 ≤ α) (hη0 : 0 < η) (hη1 : η ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    TauCeti.IsCompleteBernsteinFunction (zFun α η ε) := by
  let f : ℝ → ℝ := fun s ↦ s ^ η
  let h : ℝ → ℝ := fun s ↦ (s + α) ^ ε
  let g : ℝ → ℝ := fun s ↦ (h (s ^ ε)) ^ ε⁻¹
  have hf : TauCeti.IsCompleteBernsteinFunction f :=
    CompletelyMonotone.isCompleteBernsteinFunction_rpow hη0.le hη1
  have hh : TauCeti.IsCompleteBernsteinFunction h :=
    CompletelyMonotone.isCompleteBernsteinFunction_add_const_rpow hα hε0.le hε1.le
  have hg : TauCeti.IsCompleteBernsteinFunction g :=
    TauCeti.IsCompleteBernsteinFunction.comp_rpow_rpow_inv hh hε0 hε1.le
  refine (hf.rpow_mul_rpow hg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) / 2 ≤ 1)).congr fun s hs ↦ ?_
  have hs' : 0 ≤ s := hs
  have hbase : 0 ≤ s ^ ε + α := add_nonneg (Real.rpow_nonneg hs' ε) hα
  have hg_eq : g s = s ^ ε + α := by
    change ((s ^ ε + α) ^ ε) ^ ε⁻¹ = s ^ ε + α
    rw [← Real.rpow_mul hbase, mul_inv_cancel₀ hε0.ne', Real.rpow_one]
  change Real.sqrt (s ^ η * (s ^ ε + α)) = f s ^ (1 / 2) * g s ^ (1 - 1 / 2)
  rw [hg_eq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow,
    Real.mul_rpow (Real.rpow_nonneg hs' η) hbase]

/-- In the upper regime $1 < \eta < 2$ and $0 < \epsilon < 2 - \eta$ with $\alpha \ge 0$, the
function $z(s) = \sqrt{s^\eta(s^\epsilon + \alpha)}$ is a complete Bernstein function via
Schilling–Song–Vondraček Proposition 7.13 and Corollary 7.15 with auxiliary parameter
$\xi = (\eta + 2 - \epsilon)/2 \in (1, 2)$. -/
theorem isCompleteBernsteinFunction_zFun_of_gt_one {α η ε : ℝ}
    (hα : 0 ≤ α) (hη1 : 1 < η) (hη2 : η < 2) (hε0 : 0 < ε) (hε_lt : ε < 2 - η) :
    TauCeti.IsCompleteBernsteinFunction (zFun α η ε) := by
  let ξ : ℝ := (η + (2 - ε)) / 2
  have hη_lt_ξ : η < ξ := by dsimp [ξ]; linarith
  have hξ_lt_sub : ξ < 2 - ε := by dsimp [ξ]; linarith
  have hξ_pos : 0 < ξ := by linarith
  have hξ_lt_two : ξ < 2 := by linarith
  have h2ξ_pos : 0 < 2 - ξ := by
    rw [show 2 - ξ = ((2 - η) + ε) / 2 by dsimp [ξ]; ring]
    exact div_pos (add_pos (sub_pos.mpr hη2) hε0) two_pos
  have hε_le_one : ε ≤ 1 := by linarith
  let f : ℝ → ℝ := fun s ↦ s ^ (η / ξ)
  let h : ℝ → ℝ := fun s ↦ (s + α) ^ (ε / (2 - ξ))
  let g : ℝ → ℝ := fun s ↦ (h (s ^ ε)) ^ ε⁻¹
  have hf : TauCeti.IsCompleteBernsteinFunction f :=
    CompletelyMonotone.isCompleteBernsteinFunction_rpow (by positivity)
      ((div_le_one hξ_pos).mpr hη_lt_ξ.le)
  have hh : TauCeti.IsCompleteBernsteinFunction h :=
    CompletelyMonotone.isCompleteBernsteinFunction_add_const_rpow hα (by positivity)
      ((div_le_one h2ξ_pos).mpr (by linarith : ε ≤ 2 - ξ))
  have hg : TauCeti.IsCompleteBernsteinFunction g :=
    TauCeti.IsCompleteBernsteinFunction.comp_rpow_rpow_inv hh hε0 hε_le_one
  refine (hf.rpow_mul_rpow hg (by positivity : 0 ≤ ξ / 2)
    (by linarith : ξ / 2 ≤ 1)).congr fun s hs ↦ ?_
  have hs' : 0 ≤ s := hs
  have hbase : 0 ≤ s ^ ε + α := add_nonneg (Real.rpow_nonneg hs' ε) hα
  have hf_pow : f s ^ (ξ / 2) = s ^ (η / 2) := by
    change (s ^ (η / ξ)) ^ (ξ / 2) = s ^ (η / 2)
    rw [← Real.rpow_mul hs']
    congr 1
    field_simp [hξ_pos.ne']
  have hg_pow : g s ^ (1 - ξ / 2) = (s ^ ε + α) ^ ((1 : ℝ) / 2) := by
    have hg_eq : g s = (s ^ ε + α) ^ (1 / (2 - ξ)) := by
      change ((s ^ ε + α) ^ (ε / (2 - ξ))) ^ ε⁻¹ = (s ^ ε + α) ^ (1 / (2 - ξ))
      rw [← Real.rpow_mul hbase]
      congr 1
      field_simp [hε0.ne', h2ξ_pos.ne']
    rw [hg_eq, ← Real.rpow_mul hbase]
    congr 1
    field_simp [h2ξ_pos.ne']
  change Real.sqrt (s ^ η * (s ^ ε + α)) = f s ^ (ξ / 2) * g s ^ (1 - ξ / 2)
  rw [hf_pow, hg_pow, Real.sqrt_eq_rpow,
    Real.mul_rpow (Real.rpow_nonneg hs' η) hbase, ← Real.rpow_mul hs']
  congr 2
  ring

/-- For every $(\eta, \epsilon) \in \mathrm{cbfRegion}$ and $\alpha \ge 0$, the characteristic
function $z(s) = \sqrt{s^\eta(s^\epsilon + \alpha)}$ is a complete Bernstein function. -/
theorem isCompleteBernsteinFunction_zFun {α η ε : ℝ} (hα : 0 ≤ α) (hp : (η, ε) ∈ cbfRegion) :
    TauCeti.IsCompleteBernsteinFunction (zFun α η ε) := by
  rw [mem_cbfRegion] at hp
  rcases hp with ⟨hη0, hη2, hε0, hε_min⟩
  rw [lt_min_iff] at hε_min
  rcases le_or_gt η 1 with hη1 | hη1
  · exact isCompleteBernsteinFunction_zFun_of_unit_square hα hη0 hη1 hε0 hε_min.1
  · exact isCompleteBernsteinFunction_zFun_of_gt_one hα hη1 hη2 hε0 hε_min.2

/-- When $\alpha = 0$, $z(s) = s^{(\eta + \epsilon)/2}$ is a complete Bernstein function on the
wider region $0 < \eta + \epsilon < 2$. -/
theorem isCompleteBernsteinFunction_zFun_zero_alpha {η ε : ℝ}
    (hp : (η, ε) ∈ alphaZeroNonnegRegion) :
    TauCeti.IsCompleteBernsteinFunction (zFun 0 η ε) := by
  have hp' := mem_alphaZeroNonnegRegion.mp hp
  dsimp only at hp'
  refine (CompletelyMonotone.isCompleteBernsteinFunction_rpow (by linarith : 0 ≤ (η + ε) / 2)
    (by linarith : (η + ε) / 2 ≤ 1)).congr fun s hs ↦ ?_
  exact zFun_zero_alpha_eq_rpow hp'.1 hs

/-! ### 2. Complete Monotonicity of $\tilde{P}(x, s)$ and Bernstein–Widder Representation -/

/-- Whenever $z(s)$ is a complete Bernstein function and $v > 0$, the spatial Laplace solution
$s \mapsto \tilde{P}(x, s) = \frac{z(s)}{2vs} \exp(-|x| z(s)/v)$ is completely monotone on
$(0, \infty)$. -/
theorem isCompletelyMonotoneOnIoi_pTilde_of_cbf {v α η ε : ℝ}
    (hf : TauCeti.IsCompleteBernsteinFunction (zFun α η ε)) (hv : 0 < v) (x : ℝ) :
    TauCeti.IsCompletelyMonotoneOnIoi (pTilde v α η ε x) := by
  have hdiv : TauCeti.IsCompletelyMonotoneOnIoi (fun s ↦ zFun α η ε s / s) :=
    hf.isStieltjesFunction_div.isCompletelyMonotoneOnIoi
  have hexp : TauCeti.IsCompletelyMonotoneOnIoi
      (fun s ↦ Real.exp (-(|x| / v) * zFun α η ε s)) :=
    (hf.isBernsteinFunction.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul
      (by positivity)).isCompletelyMonotoneOnIoi
  refine ((hdiv.smul (by positivity : (0 : ℝ) ≤ 1 / (2 * v))).mul hexp).congr fun s _ ↦ ?_
  dsimp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  change (zFun α η ε s / (2 * v * s)) * Real.exp (-(zFun α η ε s * |x| / v)) =
    1 / (2 * v) * (zFun α η ε s / s) * Real.exp (-(|x| / v) * zFun α η ε s)
  rw [show -(|x| / v) * zFun α η ε s = -(zFun α η ε s * |x| / v) by ring]
  ring

/-- For all $(\eta, \epsilon) \in \mathrm{cbfRegion}$, $\alpha \ge 0$, $v > 0$, and
$x \in \mathbb{R}$, $s \mapsto \tilde{P}(x, s)$ is completely monotone on $(0, \infty)$. -/
theorem isCompletelyMonotoneOnIoi_pTilde {v α η ε : ℝ}
    (hα : 0 ≤ α) (hp : (η, ε) ∈ cbfRegion) (hv : 0 < v) (x : ℝ) :
    TauCeti.IsCompletelyMonotoneOnIoi (pTilde v α η ε x) :=
  isCompletelyMonotoneOnIoi_pTilde_of_cbf (isCompleteBernsteinFunction_zFun hα hp) hv x

/-- When $\alpha = 0$ and $(\eta, \epsilon) \in \mathrm{alphaZeroNonnegRegion}$,
$s \mapsto \tilde{P}(x, s)$ is completely monotone on $(0, \infty)$ for all $v > 0$ and
$x \in \mathbb{R}$. -/
theorem isCompletelyMonotoneOnIoi_pTilde_zero_alpha {v η ε : ℝ}
    (hp : (η, ε) ∈ alphaZeroNonnegRegion) (hv : 0 < v) (x : ℝ) :
    TauCeti.IsCompletelyMonotoneOnIoi (pTilde v 0 η ε x) :=
  isCompletelyMonotoneOnIoi_pTilde_of_cbf (isCompleteBernsteinFunction_zFun_zero_alpha hp) hv x

/-- By the Hausdorff–Bernstein–Widder theorem, for $(\eta, \epsilon) \in \mathrm{cbfRegion}$,
$\alpha \ge 0$, $v > 0$, and $x \in \mathbb{R}$, there exists a unique nonnegative Radon measure
$\mu$ on $[0, \infty)$ whose Laplace transform on $(0, \infty)$ equals $\tilde{P}(x, s)$. -/
theorem existsUnique_representsLaplaceOnIoi_pTilde {v α η ε : ℝ}
    (hα : 0 ≤ α) (hp : (η, ε) ∈ cbfRegion) (hv : 0 < v) (x : ℝ) :
    ∃! μ : Measure ℝ≥0, TauCeti.RepresentsLaplaceOnIoi μ (pTilde v α η ε x) :=
  (TauCeti.hausdorff_bernstein_widder_onIoi_existsUnique _).mp
    (isCompletelyMonotoneOnIoi_pTilde hα hp hv x)

/-- Uniqueness of the Bernstein–Widder representing measure for $\tilde{P}(x, s)$ when $\alpha = 0$
and $(\eta, \epsilon) \in \mathrm{alphaZeroNonnegRegion}$. -/
theorem existsUnique_representsLaplaceOnIoi_pTilde_zero_alpha {v η ε : ℝ}
    (hp : (η, ε) ∈ alphaZeroNonnegRegion) (hv : 0 < v) (x : ℝ) :
    ∃! μ : Measure ℝ≥0, TauCeti.RepresentsLaplaceOnIoi μ (pTilde v 0 η ε x) :=
  (TauCeti.hausdorff_bernstein_widder_onIoi_existsUnique _).mp
    (isCompletelyMonotoneOnIoi_pTilde_zero_alpha hp hv x)

/-! ### 3. Asymptotics and Lévy–Khintchine Representation of $z(s)$ -/

/-- On $\mathrm{cbfRegion}$, $\lim_{s \to \infty} z(s)/s = 0$ because $(\eta + \epsilon)/2 < 1$. -/
theorem tendsto_zFun_div_self_atTop {α η ε : ℝ} (hα : 0 ≤ α) (hp : (η, ε) ∈ cbfRegion) :
    Tendsto (fun s ↦ zFun α η ε s / s) atTop (𝓝 0) := by
  have hp' := mem_cbfRegion.mp hp
  rcases hp' with ⟨_, _hη2, hε0, hε_min⟩
  rw [lt_min_iff] at hε_min
  have _hgamma_lt : (η + ε) / 2 < 1 := by linarith
  have hlim_pow : Tendsto (fun s : ℝ ↦ Real.sqrt (1 + α) * s ^ (-((1 : ℝ) - (η + ε) / 2)))
      atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < (1 : ℝ) - (η + ε) / 2)).const_mul
      (Real.sqrt (1 + α))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_pow ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact div_nonneg (zFun_nonneg α η ε s) hs.le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs1
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
    have h1_le : (1 : ℝ) ≤ s ^ ε := Real.one_le_rpow hs1 hε0.le
    have hsum_le : s ^ ε + α ≤ (1 + α) * s ^ ε := by nlinarith
    have hprod_le : s ^ η * (s ^ ε + α) ≤ (1 + α) * s ^ (η + ε) := by
      calc s ^ η * (s ^ ε + α) ≤ s ^ η * ((1 + α) * s ^ ε) :=
            mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hs_pos.le η)
        _ = (1 + α) * (s ^ η * s ^ ε) := by ring
        _ = (1 + α) * s ^ (η + ε) := by rw [← Real.rpow_add hs_pos]
    have hsqrt_le : zFun α η ε s ≤ Real.sqrt (1 + α) * s ^ ((η + ε) / 2) := by
      have hpow_eq : s ^ ((η + ε) / 2) = Real.sqrt (s ^ (η + ε)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs_pos.le]
        congr 1
        ring
      change Real.sqrt (s ^ η * (s ^ ε + α)) ≤ Real.sqrt (1 + α) * s ^ ((η + ε) / 2)
      rw [hpow_eq, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hprod_le
    calc zFun α η ε s / s ≤ (Real.sqrt (1 + α) * s ^ ((η + ε) / 2)) / s :=
          div_le_div_of_nonneg_right hsqrt_le hs_pos.le
      _ = Real.sqrt (1 + α) * (s ^ ((η + ε) / 2) * s ^ (-1 : ℝ)) := by
          rw [div_eq_mul_inv, Real.rpow_neg_one]; ring
      _ = Real.sqrt (1 + α) * s ^ (-((1 : ℝ) - (η + ε) / 2)) := by
          rw [← Real.rpow_add hs_pos]; congr 2; ring

/-- On $\mathrm{cbfRegion}$, $\lim_{s \to \infty} z(s) = \infty$ because $\eta + \epsilon > 0$. -/
theorem tendsto_zFun_atTop {α η ε : ℝ} (hα : 0 ≤ α) (hp : (η, ε) ∈ cbfRegion) :
    Tendsto (fun s ↦ zFun α η ε s) atTop atTop := by
  have hp' := mem_cbfRegion.mp hp
  rcases hp' with ⟨hη0, _, hε0, _⟩
  refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (by positivity : 0 < (η + ε) / 2))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hpow : s ^ ((η + ε) / 2) = (s ^ (η + ε)) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_mul hs.le]
    congr 1
    ring
  change s ^ ((η + ε) / 2) ≤ Real.sqrt (s ^ η * (s ^ ε + α))
  rw [Real.sqrt_eq_rpow, hpow]
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  rw [Real.rpow_add hs]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hα) (Real.rpow_nonneg hs.le η)

/-- Any Lévy–Khintchine triplet $(a, b, \mu)$ representing $z(s)$ on $[0, \infty)$ for
$(\eta, \epsilon) \in \mathrm{cbfRegion}$ has zero killing ($a = 0$), zero drift ($b = 0$), and
infinite total Lévy measure ($\mu([0, \infty)) = \infty$). -/
theorem levyKhintchine_zFun_params {α η ε a b : ℝ} {μ : Measure ℝ≥0}
    (hα : 0 ≤ α) (hp : (η, ε) ∈ cbfRegion) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (heq : Set.EqOn (zFun α η ε) (TauCeti.bernsteinLevyKhintchineExponent a b μ) (Ici 0)) :
    a = 0 ∧ b = 0 ∧ μ Set.univ = ⊤ := by
  have hp' := mem_cbfRegion.mp hp
  have ha : a = 0 := by
    have h0 := heq (mem_Ici.mpr le_rfl)
    rw [zFun_zero hp'.1, TauCeti.bernsteinLevyKhintchineExponent_apply, mul_zero,
      TauCeti.bernsteinLevyJumpExponent_zero] at h0
    linarith
  have hb : b = 0 := by
    have hle : b ≤ 0 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_zFun_div_self_atTop hα hp) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      have hs_eq := heq (mem_Ici.mpr hs.le)
      rw [TauCeti.bernsteinLevyKhintchineExponent_apply] at hs_eq
      have hjump : 0 ≤ TauCeti.bernsteinLevyJumpExponent μ s :=
        TauCeti.bernsteinLevyJumpExponent_nonneg μ hs.le
      have hbs : b * s ≤ zFun α η ε s := by linarith
      exact (le_div_iff₀ hs).mpr hbs
    linarith
  refine ⟨ha, hb, ?_⟩
  by_contra hfin
  have hfin_lt : μ Set.univ < ⊤ := lt_top_iff_ne_top.mpr hfin
  have : IsFiniteMeasure μ := ⟨hfin_lt⟩
  have hbdd : ∀ s ≥ (0 : ℝ), zFun α η ε s ≤ μ.real Set.univ := by
    intro s hs
    have hs_eq := heq (mem_Ici.mpr hs)
    rw [hs_eq, TauCeti.bernsteinLevyKhintchineExponent_apply, ha, hb, zero_mul, add_zero, zero_add,
      TauCeti.bernsteinLevyJumpExponent_apply]
    calc ∫ x : ℝ≥0, (1 - Real.exp (-(s * (x : ℝ)))) ∂μ
        ≤ ∫ _ : ℝ≥0, (1 : ℝ) ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦ ?_) (integrable_const 1)
            (Eventually.of_forall fun x ↦ ?_)
          · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
              (neg_nonpos.mpr (mul_nonneg hs x.coe_nonneg)))
          · linarith [Real.exp_pos (-(s * (x : ℝ)))]
      _ = μ.real Set.univ := by simp
  obtain ⟨s, hs_gt, hs0⟩ :=
    ((tendsto_atTop.mp (tendsto_zFun_atTop hα hp) (μ.real Set.univ + 1)).and
      (eventually_ge_atTop (0 : ℝ))).exists
  linarith [hbdd s hs0]

/-- Existence and uniqueness of the driftless infinite-activity Lévy measure $\mu$ on $[0, \infty)$
such that $z(s) = \int_{(0, \infty)} (1 - e^{-st})\,\mu(dt)$ for all $s \ge 0$. -/
theorem levyKhintchine_zFun {α η ε : ℝ} (hα : 0 ≤ α) (hp : (η, ε) ∈ cbfRegion) :
    ∃! μ : Measure ℝ≥0, TauCeti.IsBernsteinLevyMeasure μ ∧
      Set.EqOn (zFun α η ε) (TauCeti.bernsteinLevyKhintchineExponent 0 0 μ) (Ici 0) ∧
      μ Set.univ = ⊤ := by
  obtain ⟨⟨a, b, μ⟩, ⟨ha, hb, hμ, heq⟩, huniq⟩ :=
    (isCompleteBernsteinFunction_zFun hα hp).isBernsteinFunction
      |>.existsUnique_eqOn_bernsteinLevyKhintchineExponent
  obtain ⟨rfl, rfl, huniv⟩ := levyKhintchine_zFun_params hα hp ha hb heq
  refine ⟨μ, ⟨hμ, heq, huniv⟩, fun ν ⟨hν, heqν, _⟩ ↦ ?_⟩
  have hp_eq := huniq (0, 0, ν) ⟨le_rfl, le_rfl, hν, heqν⟩
  exact congrArg (fun p : ℝ × ℝ × Measure ℝ≥0 ↦ p.2.2) hp_eq

/-- Canonical driftless infinite-activity Lévy measure $\mu$ on $[0, \infty)$ representing
$z(s) = \sqrt{s^\eta(s^\epsilon + \alpha)}$ on $[0, \infty)$ whenever $\alpha \ge 0$ and
$(\eta, \epsilon) \in \mathrm{cbfRegion}$ (and $0$ outside that parameter region). -/
def zLevyMeasure (α η ε : ℝ) : Measure ℝ≥0 := by
  classical
  exact if h : 0 ≤ α ∧ (η, ε) ∈ cbfRegion then
    Classical.choose (levyKhintchine_zFun h.1 h.2).exists
  else 0

/-- Specification of `zLevyMeasure`: for $\alpha \ge 0$ and
$(\eta, \epsilon) \in \mathrm{cbfRegion}$, `zLevyMeasure α η ε` is a Bernstein Lévy measure
representing `zFun α η ε` with zero killing and zero drift and infinite total mass. -/
theorem zLevyMeasure_spec {α η ε : ℝ} (hα : 0 ≤ α) (hp : (η, ε) ∈ cbfRegion) :
    TauCeti.IsBernsteinLevyMeasure (zLevyMeasure α η ε) ∧
      Set.EqOn (zFun α η ε)
        (TauCeti.bernsteinLevyKhintchineExponent 0 0 (zLevyMeasure α η ε)) (Ici 0) ∧
      zLevyMeasure α η ε Set.univ = ⊤ := by
  classical
  have h : 0 ≤ α ∧ (η, ε) ∈ cbfRegion := ⟨hα, hp⟩
  simp only [zLevyMeasure, dite_eq_left h]
  exact Classical.choose_spec (levyKhintchine_zFun h.1 h.2).exists

/-! ### 4. Subordinator Semigroup, Inverse Subordinator, and Symmetric Process $Z(t) = v D Y(t)$ -/

/-- Canonical subordinator transition semigroup $(\eta_t^z)_{t \ge 0}$ on $[0, \infty)$ with
Laplace exponent $z(s) = \sqrt{s^\eta(s^\epsilon + \alpha)}$. -/
@[expose] def zSubordinatorMeasure (α η ε : ℝ) (t : ℝ≥0) : Measure ℝ≥0 :=
  TauCeti.subordinatorMeasure (zFun α η ε) t

/-- At $t = 0$, the subordinator law is the Dirac mass at $0$. -/
theorem zSubordinatorMeasure_zero (α η ε : ℝ) :
    zSubordinatorMeasure α η ε 0 = Measure.dirac 0 :=
  TauCeti.subordinatorMeasure_zero _

/-- Laplace transform $\mathbb{E}[e^{-s L(t)}] = e^{-t z(s)}$ of the subordinator transition
measure at time $t \ge 0$ for $s \ge 0$. -/
theorem laplaceTransform_zSubordinatorMeasure {α η ε : ℝ}
    (hα : 0 ≤ α) (hp : (η, ε) ∈ cbfRegion) (t : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    TauCeti.laplaceTransform (zSubordinatorMeasure α η ε t) s =
      Real.exp (-((t : ℝ) * zFun α η ε s)) :=
  (isCompleteBernsteinFunction_zFun hα hp).isBernsteinFunction.laplaceTransform_subordinatorMeasure
    t hs

/-- For every $t \ge 0$, $(\eta, \epsilon) \in \mathrm{cbfRegion}$, and $\alpha \ge 0$, the
subordinator transition measure $\eta_t^z$ is a probability measure. -/
theorem isProbabilityMeasure_zSubordinatorMeasure {α η ε : ℝ}
    (hα : 0 ≤ α) (hp : (η, ε) ∈ cbfRegion) (t : ℝ≥0) :
    IsProbabilityMeasure (zSubordinatorMeasure α η ε t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [zSubordinatorMeasure_zero]
    infer_instance
  · refine ((isCompleteBernsteinFunction_zFun hα hp).isBernsteinFunction
      |>.isProbabilityMeasure_subordinatorMeasure_iff (pos_iff_ne_zero.mpr ht)).mpr ?_
    exact zFun_zero (mem_cbfRegion.mp hp).1

/-- Convolution semigroup property $\eta_{s + t}^z = \eta_s^z * \eta_t^z$. -/
theorem zSubordinatorMeasure_add {α η ε : ℝ}
    (hα : 0 ≤ α) (hp : (η, ε) ∈ cbfRegion) (s t : ℝ≥0) :
    zSubordinatorMeasure α η ε (s + t) =
      zSubordinatorMeasure α η ε s ∗ zSubordinatorMeasure α η ε t :=
  (isCompleteBernsteinFunction_zFun hα hp).isBernsteinFunction.subordinatorMeasure_add s t

/-- **Concrete PRM subordinator realization for $z(s)$**: for $(\eta, \epsilon) \in
\mathrm{cbfRegion}$ and $\alpha \ge 0$, pushing forward the unique Lévy–Khintchine measure $\mu$ of
`levyKhintchine_zFun` to $\mathbb{R}$ yields a driftless infinite-activity subordinator Lévy measure
$Q$ on $(0, \infty)$ whose canonical Poisson random measure subordinator
`ProbabilityTheory.prmSubordinator Q` has zero-drift subordinator law with Laplace exponent $z(s)$
and time-$t$ marginal equal to `zSubordinatorMeasure α η ε t` for all $t \ge 0$. -/
theorem exists_prmSubordinator_zFun {α η ε : ℝ} (hα : 0 ≤ α) (hp : (η, ε) ∈ cbfRegion) :
    ∃ (Q : Measure ℝ) (P : Measure (Measure (ℝ × ℝ))),
      ProbabilityTheory.IsSubordinatorLevyMeasure Q ∧
      (∀ [SigmaFinite Q], P = ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw) ∧
      Q (Ioi 0) = ⊤ ∧
      (∀ s ≥ 0, (∫ x in Ioi (0 : ℝ), (1 - Real.exp (-s * x)) ∂Q) = zFun α η ε s) ∧
      ProbabilityTheory.HasZeroDriftSubordinatorLaw P (ProbabilityTheory.prmSubordinator Q) Q ∧
      (∀ t : ℝ≥0, Measure.map
        (fun ω ↦ (ProbabilityTheory.prmSubordinator Q (t : ℝ) ω).toNNReal) P =
          zSubordinatorMeasure α η ε t) := by
  obtain ⟨μ, ⟨hμ, heq, huniv⟩, _⟩ := levyKhintchine_zFun hα hp
  let Q : Measure ℝ := μ.map NNReal.toReal
  have hcoe : Measurable NNReal.toReal := measurable_subtype_coe
  have hQ0 : Q {0} = 0 := by
    dsimp only [Q]
    rw [Measure.map_apply hcoe (measurableSet_singleton 0)]
    have hpre : NNReal.toReal ⁻¹' {0} = {(0 : ℝ≥0)} := by ext x; simp
    rw [hpre, hμ.measure_singleton_zero]
  have hQIic : Q (Iic 0) = 0 := by
    dsimp only [Q]
    rw [Measure.map_apply hcoe measurableSet_Iic]
    have hpre : NNReal.toReal ⁻¹' Iic 0 = {(0 : ℝ≥0)} := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_singleton_iff, ← NNReal.coe_eq_zero]
      exact (le_antisymm_iff.trans (and_iff_left x.coe_nonneg)).symm
    rw [hpre, hμ.measure_singleton_zero]
  have hmin_lt : ∫⁻ x : ℝ≥0, ENNReal.ofReal (min 1 (x : ℝ)) ∂μ < ∞ :=
    hμ.integrable_min_one.lintegral_lt_top
  have hQIoo : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal x ∂Q < ∞ := by
    dsimp only [Q]
    rw [← lintegral_indicator measurableSet_Ioo,
      lintegral_map ((ENNReal.measurable_ofReal).indicator measurableSet_Ioo) hcoe]
    refine lt_of_le_of_lt (lintegral_mono fun x : ℝ≥0 ↦ ?_) hmin_lt
    by_cases hx : (x : ℝ) ∈ Ioo 0 1
    · rw [indicator_of_mem hx, min_eq_right hx.2.le]
    · rw [indicator_of_notMem hx]
      exact zero_le
  have hQ_levy : ProbabilityTheory.IsLevyMeasure Q := by
    rw [ProbabilityTheory.isLevyMeasure_iff]
    refine ⟨hQ0, ?_⟩
    have hm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (min (‖x‖ ^ 2) 1)) := by fun_prop
    dsimp only [Q]
    rw [lintegral_map hm hcoe]
    refine lt_of_le_of_lt (lintegral_mono fun x : ℝ≥0 ↦ ?_) hmin_lt
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_of_nonneg x.coe_nonneg]
    rcases le_or_gt (x : ℝ) 1 with hx1 | hx1
    · exact (min_le_left _ _).trans (by nlinarith [x.coe_nonneg, min_eq_right hx1])
    · exact (min_le_right _ _).trans (le_min le_rfl hx1.le)
  have hQ_sub : ProbabilityTheory.IsSubordinatorLevyMeasure Q := ⟨⟨hQ_levy, hQIic⟩, hQIoo⟩
  have hQIoi : Q (Ioi 0) = ⊤ := by
    dsimp only [Q]
    rw [Measure.map_apply hcoe measurableSet_Ioi]
    have hpre : NNReal.toReal ⁻¹' Ioi 0 = ({(0 : ℝ≥0)} : Set ℝ≥0)ᶜ := by
      ext x; simp [pos_iff_ne_zero]
    have hcompl := measure_compl (μ := μ) (measurableSet_singleton 0)
      (by simp [hμ.measure_singleton_zero])
    rw [huniv, hμ.measure_singleton_zero, tsub_zero] at hcompl
    rw [hpre, hcompl]
  have hQ_exp : ∀ s ≥ 0, (∫ x in Ioi (0 : ℝ), (1 - Real.exp (-s * x)) ∂Q) = zFun α η ε s := by
    intro s hs
    have hcont_f : Continuous (fun x : ℝ ↦ 1 - Real.exp (-s * x)) := by fun_prop
    have h_meas : AEStronglyMeasurable
        ((Ioi (0 : ℝ)).indicator (fun r : ℝ ↦ 1 - Real.exp (-s * r))) Q :=
      (hcont_f.measurable.indicator measurableSet_Ioi).aestronglyMeasurable
    dsimp only [Q]
    rw [← integral_indicator measurableSet_Ioi, integral_map hcoe.aemeasurable h_meas]
    have h_eq : ∫ x : ℝ≥0,
          (Ioi (0 : ℝ)).indicator (fun r : ℝ ↦ 1 - Real.exp (-s * r)) (x : ℝ) ∂μ =
        ∫ x : ℝ≥0, (1 - Real.exp (-(s * (x : ℝ)))) ∂μ := by
      refine integral_congr_ae (.of_forall fun x : ℝ≥0 ↦ ?_)
      by_cases hx : 0 < (x : ℝ)
      · simp [hx, neg_mul]
      · have hx0 : (x : ℝ) = 0 := le_antisymm (not_lt.mp hx) x.coe_nonneg
        simp [hx0]
    rw [h_eq, ← TauCeti.bernsteinLevyJumpExponent_apply,
      show TauCeti.bernsteinLevyJumpExponent μ s =
        TauCeti.bernsteinLevyKhintchineExponent 0 0 μ s by
          simp [TauCeti.bernsteinLevyKhintchineExponent_apply]]
    exact (heq (mem_Ici.mpr hs)).symm
  have : SigmaFinite Q := ProbabilityTheory.sigmaFinite_of_isLevyMeasure hQ_levy
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw
  have hlaw := ProbabilityTheory.hasZeroDriftSubordinatorLaw_prmSubordinator hQ_sub
  refine ⟨Q, P, hQ_sub, rfl, hQIoi, hQ_exp, hlaw, fun t ↦ ?_⟩
  let φ : Measure (ℝ × ℝ) → ℝ≥0 :=
    fun ω ↦ (ProbabilityTheory.prmSubordinator Q (t : ℝ) ω).toNNReal
  have hφ : Measurable φ := (hlaw.1.1.measurable_eval t.2).real_toNNReal
  let ν : Measure ℝ≥0 := Measure.map φ P
  have : IsProbabilityMeasure P := hlaw.1.1.isProbabilityMeasure
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hφ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hrep_ν :
      TauCeti.RepresentsLaplace ν (fun s : ℝ ↦ Real.exp (-((t : ℝ) * zFun α η ε s))) := by
    rw [TauCeti.representsLaplace_iff]
    refine ⟨inferInstance, fun s hs ↦ ?_⟩
    dsimp only [ν]
    have hfm : AEStronglyMeasurable (fun u : ℝ≥0 ↦ Real.exp (-(s * (u : ℝ))))
        (Measure.map φ P) :=
      (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (measurable_subtype_coe : Measurable NNReal.toReal)).neg)
        ).aestronglyMeasurable
    rw [TauCeti.laplaceTransform_apply,
      integral_map (f := fun u : ℝ≥0 ↦ Real.exp (-(s * (u : ℝ)))) hφ.aemeasurable hfm]
    have hcongr : ∫ ω, Real.exp (-(s * (φ ω : ℝ))) ∂P =
        ∫ ω, Real.exp (-s * ProbabilityTheory.prmSubordinator Q (t : ℝ) ω) ∂P := by
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only [φ]
      simp only [neg_mul, Real.exp_eq_exp, neg_inj, mul_eq_mul_left_iff, Real.coe_toNNReal']
      exact Or.inl (max_eq_left (hlaw.1.nonneg ω t.2))
    have hlt := hlaw.2.2 t.2 hs
    have hlt' : (∫ ω, Real.exp (-s * ProbabilityTheory.prmSubordinator Q (t : ℝ) ω) ∂P) =
        Real.exp (-((t : ℝ) * zFun α η ε s)) := by
      refine hlt.trans ?_
      rw [hQ_exp s hs, neg_mul]
      rfl
    exact (hcongr.trans hlt').symm
  have hrep_z : TauCeti.RepresentsLaplace (zSubordinatorMeasure α η ε t)
      (fun s : ℝ ↦ Real.exp (-((t : ℝ) * zFun α η ε s))) :=
    (isCompleteBernsteinFunction_zFun hα hp).isBernsteinFunction
      |>.representsLaplace_subordinatorMeasure t
  exact hrep_ν.unique hrep_z

/-- Hitting-time inverse process $Y(t) = \inf\{u > 0 : L(u) > t\}$ of a path $L : \mathbb{R} \to
\mathbb{R}$. -/
@[expose] def inverseSubordinatorPath (L : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf {u : ℝ | 0 < u ∧ t < L u}

/-- Nonnegativity of the hitting-time inverse $Y(t) \ge 0$ whenever $L(u) \to \infty$ as
$u \to \infty$. -/
theorem inverseSubordinatorPath_nonneg {L : ℝ → ℝ} (htop : Tendsto L atTop atTop) (t : ℝ) :
    0 ≤ inverseSubordinatorPath L t := by
  dsimp only [inverseSubordinatorPath]
  obtain ⟨M, hM1, hMt⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (tendsto_atTop.mp htop (t + 1))).exists
  refine le_csInf ⟨M, lt_of_lt_of_le zero_lt_one hM1, by linarith⟩ fun u hu ↦ hu.1.le

/-- **Tail duality for the inverse subordinator**: for any strictly increasing right-continuous
path $L$ on $[0, \infty)$ with $\lim_{u \to \infty} L(u) = \infty$, we have
$Y(t) \le x \iff t \le L(x)$ for all $x \ge 0$ and $t \in \mathbb{R}$. -/
theorem inverseSubordinator_le_iff {L : ℝ → ℝ}
    (hmono : StrictMonoOn L (Ici 0))
    (hcont : ∀ x ≥ 0, ContinuousWithinAt L (Ici x) x)
    (htop : Tendsto L atTop atTop) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    inverseSubordinatorPath L t ≤ x ↔ t ≤ L x := by
  let S : Set ℝ := {u : ℝ | 0 < u ∧ t < L u}
  have hS_bdd : BddBelow S := ⟨0, fun _ hu ↦ hu.1.le⟩
  obtain ⟨M, hM1, hMt⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (tendsto_atTop.mp htop (t + 1))).exists
  have hS_ne : S.Nonempty := ⟨M, lt_of_lt_of_le zero_lt_one hM1, by linarith⟩
  dsimp only [inverseSubordinatorPath]
  constructor
  · intro hinf
    by_contra hlt
    push Not at hlt
    have hnhds : {y : ℝ | L y < t} ∈ nhdsWithin x (Ici x) :=
      (hcont x hx).eventually (gt_mem_nhds hlt)
    rw [Metric.mem_nhdsWithin_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hnhds
    have hy_mem : x + δ / 2 ∈ Metric.ball x δ ∩ Ici x := by
      refine ⟨?_, mem_Ici.mpr (le_add_of_nonneg_right (half_pos hδ_pos).le)⟩
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos
    have hLy : L (x + δ / 2) < t := hδ_sub hy_mem
    have hy_le : x + δ / 2 ≤ sInf S := by
      refine le_csInf hS_ne fun u hu ↦ ?_
      by_contra hu_lt
      push Not at hu_lt
      have hLu : L u < L (x + δ / 2) :=
        hmono (mem_Ici.mpr hu.1.le) (mem_Ici.mpr (by linarith)) hu_lt
      linarith [hu.2]
    linarith
  · intro htx
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hxδ_mem : x + δ ∈ S := by
      refine ⟨by linarith, ?_⟩
      have hLx : L x < L (x + δ) :=
        hmono (mem_Ici.mpr hx) (mem_Ici.mpr (by linarith)) (by linarith)
      linarith
    exact csInf_le hS_bdd hxδ_mem

/-- Explicit Meerschaert–Scheffler transition density
$w(x, t) = \int_{[0, t)} m_L((t - u, \infty))\,P_{L(x)}(\mathrm{d}u)$ of the inverse subordinator
$Y(t)$ for $x \ge 0$ and $t > 0$ (`GFKE_chaos.tex:427`). -/
@[expose] def zInverseSubordinatorDensity (α η ε x t : ℝ) : ℝ :=
  ProbabilityTheory.inverseSubordinatorKernel (zLevyMeasure α η ε)
    (zSubordinatorMeasure α η ε x.toNNReal) t

/-- Nonnegativity of `zInverseSubordinatorDensity`. -/
theorem zInverseSubordinatorDensity_nonneg (α η ε x t : ℝ) :
    0 ≤ zInverseSubordinatorDensity α η ε x t :=
  ProbabilityTheory.inverseSubordinatorKernel_nonneg _ _ _

/-- Joint Borel measurability of `(x, t) ↦ zInverseSubordinatorDensity α η ε x t` on
$\mathbb{R} \times \mathbb{R}$ for all $\alpha \ge 0$ and
$(\eta, \epsilon) \in \mathrm{cbfRegion}$. -/
theorem measurable_zInverseSubordinatorDensity {α η ε : ℝ}
    (hα : 0 ≤ α) (hp : (η, ε) ∈ cbfRegion) :
    Measurable (Function.uncurry (zInverseSubordinatorDensity α η ε)) :=
  ProbabilityTheory.measurable_inverseSubordinatorKernel_subordinatorMeasure
    (zLevyMeasure α η ε) (isCompleteBernsteinFunction_zFun hα hp).isBernsteinFunction

/-- Bochner integrability of $t \mapsto e^{-st} w(x, t)$ on $(0, \infty)$ for the explicit
Meerschaert–Scheffler inverse-subordinator density `zInverseSubordinatorDensity`. -/
theorem integrableOn_exp_neg_mul_zInverseSubordinatorDensity {α η ε : ℝ}
    (hα : 0 ≤ α) (hp : (η, ε) ∈ cbfRegion) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * zInverseSubordinatorDensity α η ε x t)
      (Ioi 0) volume := by
  have hspec := zLevyMeasure_spec hα hp
  have hf := (isCompleteBernsteinFunction_zFun hα hp).isBernsteinFunction
  dsimp only [zInverseSubordinatorDensity, zSubordinatorMeasure]
  exact ProbabilityTheory.integrableOn_exp_neg_mul_inverseSubordinatorKernel
    hspec.1 hf hspec.2.1 hs x.toNNReal

/-- **Unconditional Laplace transform of the explicit Meerschaert–Scheffler density**
(`GFKE_chaos.tex:427-435`): for all $\alpha \ge 0$, $(\eta, \epsilon) \in \mathrm{cbfRegion}$,
$s > 0$, and $x \ge 0$,
$$\int_0^\infty e^{-s t}\,w(x, t)\,\mathrm{d}t = \frac{z(s)}{s}\,e^{-x z(s)}.$$ -/
theorem laplace_zInverseSubordinatorDensity {α η ε : ℝ}
    (hα : 0 ≤ α) (hp : (η, ε) ∈ cbfRegion) {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * zInverseSubordinatorDensity α η ε x t =
      (zFun α η ε s / s) * Real.exp (-x * zFun α η ε s) := by
  have hspec := zLevyMeasure_spec hα hp
  have hf := (isCompleteBernsteinFunction_zFun hα hp).isBernsteinFunction
  have hres := ProbabilityTheory.integral_exp_neg_mul_inverseSubordinatorKernel
    hspec.1 hf hspec.2.1 hs x.toNNReal
  rw [Real.coe_toNNReal x hx, ← neg_mul] at hres
  exact hres

/-- **Unconditional cumulative Laplace identity for `zInverseSubordinatorDensity`**: for all
$\alpha \ge 0$, $(\eta, \epsilon) \in \mathrm{cbfRegion}$, $s > 0$, and $x \ge 0$,
$$\int_0^\infty e^{-s t} \left(\int_0^x w(u, t)\,\mathrm{d}u\right) \mathrm{d}t =
\frac{1 - e^{-x z(s)}}{s}.$$ -/
theorem laplace_intervalIntegral_zInverseSubordinatorDensity {α η ε : ℝ}
    (hα : 0 ≤ α) (hp : (η, ε) ∈ cbfRegion) {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    ∫ t in Ioi (0 : ℝ),
        Real.exp (-s * t) * ∫ u in (0 : ℝ)..x, zInverseSubordinatorDensity α η ε u t =
      (1 - Real.exp (-(x * zFun α η ε s))) / s := by
  have hspec := zLevyMeasure_spec hα hp
  have hf := (isCompleteBernsteinFunction_zFun hα hp).isBernsteinFunction
  exact ProbabilityTheory.integral_exp_neg_mul_intervalIntegral_inverseSubordinatorKernel
    hspec.1 hf hspec.2.1 hs hx

/-- **Almost-everywhere cumulative tail duality for `zInverseSubordinatorDensity`**: for all
$\alpha \ge 0$, $(\eta, \epsilon) \in \mathrm{cbfRegion}$, and $x \ge 0$,
$$\int_0^x w(u, t)\,\mathrm{d}u = \eta_x^z([t, \infty))$$
for Lebesgue-almost every $t > 0$. -/
theorem ae_intervalIntegral_zInverseSubordinatorDensity_eq_tail {α η ε : ℝ}
    (hα : 0 ≤ α) (hp : (η, ε) ∈ cbfRegion) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      (∫ u in (0 : ℝ)..x, zInverseSubordinatorDensity α η ε u t) =
        (zSubordinatorMeasure α η ε ⟨x, hx⟩).real {u : ℝ≥0 | t ≤ (u : ℝ)} := by
  have hspec := zLevyMeasure_spec hα hp
  have hf := (isCompleteBernsteinFunction_zFun hα hp).isBernsteinFunction
  have hnn : x.toNNReal = ⟨x, hx⟩ := by
    ext
    exact Real.coe_toNNReal x hx
  have hae := ProbabilityTheory.ae_intervalIntegral_inverseSubordinatorKernel_eq_tail
    hspec.1 hf hspec.2.1 hx
  dsimp only [zInverseSubordinatorDensity, zSubordinatorMeasure]
  rw [← hnn]
  exact hae

private lemma integrableOn_and_laplace_zSubordinatorMeasure_tail {α η ε : ℝ}
    (hα : 0 ≤ α) (hp : (η, ε) ∈ cbfRegion) {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) *
        (zSubordinatorMeasure α η ε ⟨x, hx⟩).real {u : ℝ≥0 | t ≤ (u : ℝ)}) (Ioi 0) volume ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
        (zSubordinatorMeasure α η ε ⟨x, hx⟩).real {u : ℝ≥0 | t ≤ (u : ℝ)}) =
      (1 - Real.exp (-(x * zFun α η ε s))) / s := by
  let ν : Measure ℝ≥0 := zSubordinatorMeasure α η ε ⟨x, hx⟩
  have : IsProbabilityMeasure ν := isProbabilityMeasure_zSubordinatorMeasure hα hp ⟨x, hx⟩
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ≥0 → ℝ := fun t u ↦ if t ≤ (u : ℝ) then Real.exp (-s * t) else 0
  have hS : MeasurableSet {p : ℝ × ℝ≥0 | p.1 ≤ (p.2 : ℝ)} :=
    measurableSet_le measurable_fst (measurable_subtype_coe.comp measurable_snd)
  have hF_meas : Measurable (Function.uncurry F) :=
    Measurable.ite hS (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst))
      measurable_const
  have hdom_t : Integrable (fun t : ℝ ↦ Real.exp (-s * t)) μ :=
    integrableOn_exp_mul_Ioi (by linarith : -s < 0) 0
  have hdom : Integrable (fun p : ℝ × ℝ≥0 ↦ Real.exp (-s * p.1) * (1 : ℝ)) (μ.prod ν) :=
    hdom_t.mul_prod (integrable_const (1 : ℝ))
  have hF_int : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine hdom.mono' hF_meas.aestronglyMeasurable (.of_forall fun ⟨t, u⟩ ↦ ?_)
    dsimp only [Function.uncurry, F]
    rw [mul_one]
    split_ifs
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    · simp [(Real.exp_pos _).le]
  have hrow : ∀ t : ℝ, (∫ u : ℝ≥0, F t u ∂ν) =
      Real.exp (-s * t) * ν.real {u : ℝ≥0 | t ≤ (u : ℝ)} := fun t ↦ by
    have hset : MeasurableSet {u : ℝ≥0 | t ≤ (u : ℝ)} :=
      measurableSet_le measurable_const measurable_subtype_coe
    have hcongr : (fun u : ℝ≥0 ↦ F t u) =
        {u : ℝ≥0 | t ≤ (u : ℝ)}.indicator (fun _ ↦ Real.exp (-s * t)) := by
      ext u; simp [F, indicator]
    rw [hcongr, integral_indicator_const _ hset, smul_eq_mul, mul_comm]
  have hcol : ∀ u : ℝ≥0, (∫ t : ℝ, F t u ∂μ) = (1 - Real.exp (-(s * (u : ℝ)))) / s := fun u ↦ by
    have hcongr : (fun t : ℝ ↦ F t u) =ᵐ[μ]
        (Ioc (0 : ℝ) (u : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-s * t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      by_cases htu : t ≤ (u : ℝ)
      · simp [F, htu, mem_Ioc.mpr ⟨ht, htu⟩]
      · simp [F, htu, mt (fun h : t ∈ Ioc 0 (u : ℝ) ↦ h.2) htu]
    rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le u.coe_nonneg]
    have hftc : ∫ t in (0 : ℝ)..(u : ℝ), Real.exp (-s * t) =
        (-Real.exp (-s * (u : ℝ)) / s) - (-Real.exp (-s * 0) / s) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ -Real.exp (-s * t) / s)
        (fun t _ ↦ ?_)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      have h1 : HasDerivAt (fun t : ℝ ↦ -s * t) (-s) t := by
        simpa using (hasDerivAt_id t).const_mul (-s)
      refine (h1.exp.neg).div_const s |>.congr_deriv ?_
      field_simp [hs.ne']
    rw [hftc]
    simp only [mul_zero, Real.exp_zero, neg_mul]
    ring
  have hint_tail : IntegrableOn (fun t : ℝ ↦
      Real.exp (-s * t) * ν.real {u : ℝ≥0 | t ≤ (u : ℝ)}) (Ioi 0) volume :=
    hF_int.integral_prod_left.congr (.of_forall fun t ↦ hrow t)
  refine ⟨hint_tail, ?_⟩
  have h1 : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * ν.real {u : ℝ≥0 | t ≤ (u : ℝ)}) =
      ∫ t : ℝ, (∫ u : ℝ≥0, F t u ∂ν) ∂μ :=
    integral_congr_ae (.of_forall fun t ↦ (hrow t).symm)
  have h_exp_int : Integrable (fun u : ℝ≥0 ↦ Real.exp (-(s * (u : ℝ)))) ν := by
    refine (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_subtype_coe).neg).aestronglyMeasurable
      (.of_forall fun u : ℝ≥0 ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le u.coe_nonneg))
  calc (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * ν.real {u : ℝ≥0 | t ≤ (u : ℝ)})
      = ∫ t : ℝ, (∫ u : ℝ≥0, F t u ∂ν) ∂μ := h1
    _ = ∫ u : ℝ≥0, (∫ t : ℝ, F t u ∂μ) ∂ν := integral_integral_swap hF_int
    _ = ∫ u : ℝ≥0, (1 - Real.exp (-(s * (u : ℝ)))) / s ∂ν :=
        integral_congr_ae (.of_forall fun u ↦ hcol u)
    _ = (∫ u : ℝ≥0, (1 - Real.exp (-(s * (u : ℝ)))) ∂ν) / s := integral_div s _
    _ = ((∫ _ : ℝ≥0, (1 : ℝ) ∂ν) - ∫ u : ℝ≥0, Real.exp (-(s * (u : ℝ))) ∂ν) / s := by
        rw [integral_sub (integrable_const 1) h_exp_int]
    _ = (1 - TauCeti.laplaceTransform ν s) / s := by
        rw [integral_const, smul_eq_mul, mul_one, probReal_univ, TauCeti.laplaceTransform_apply]
    _ = (1 - Real.exp (-(x * zFun α η ε s))) / s := by
        rw [laplaceTransform_zSubordinatorMeasure hα hp ⟨x, hx⟩ hs.le]; rfl

/-- **Tonelli CDF Laplace identity for the subordinator semigroup**: for
$(\eta, \epsilon) \in \mathrm{cbfRegion}$, $\alpha \ge 0$, $s > 0$, and $x \ge 0$,
$$\int_0^\infty e^{-s t}\,\eta_x^z([t, \infty))\,\mathrm{d}t =
\frac{1 - e^{-x z(s)}}{s}.$$ -/
theorem laplace_zSubordinatorMeasure_tail {α η ε : ℝ} (hα : 0 ≤ α) (hp : (η, ε) ∈ cbfRegion)
    {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
        (zSubordinatorMeasure α η ε ⟨x, hx⟩).real {u : ℝ≥0 | t ≤ (u : ℝ)} =
      (1 - Real.exp (-(x * zFun α η ε s))) / s :=
  (integrableOn_and_laplace_zSubordinatorMeasure_tail hα hp hs hx).2

/-- Symmetric Rademacher-scaled density $f_{Z(t)}(x) = \frac{1}{2v} w(|x|/v, t)$ of the
process $Z(t) = v D Y(t)$, where $D \in \{-1, +1\}$ is a symmetric Rademacher sign independent of
$Y(t)$ and $w(u, t)$ is the density of $Y(t)$ on $(0, \infty)$. -/
@[expose] def symmSubordDensity (v : ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / (2 * v)) * w (|x| / v) t

/-- Nonnegativity of `symmSubordDensity` when $v > 0$ and $w \ge 0$. -/
theorem symmSubordDensity_nonneg {v : ℝ} {w : ℝ → ℝ → ℝ} (hv : 0 < v)
    (hw0 : ∀ u t, 0 ≤ w u t) (x t : ℝ) :
    0 ≤ symmSubordDensity v w x t :=
  mul_nonneg (by positivity) (hw0 _ _)

/-- Probability normalization $\int_{-\infty}^\infty \frac{1}{2v} w(|x|/v, t)\,dx = 1$ whenever
$\int_0^\infty w(u, t)\,du = 1$ and $v > 0$. -/
theorem integral_symmSubordDensity_eq_one {v t : ℝ} {w : ℝ → ℝ → ℝ} (hv : 0 < v)
    (hw_int : IntegrableOn (fun u ↦ w u t) (Ioi 0) volume)
    (hw_one : ∫ u in Ioi (0 : ℝ), w u t = 1) :
    ∫ x : ℝ, symmSubordDensity v w x t = 1 := by
  have hv_inv : 0 < v⁻¹ := inv_pos.mpr hv
  have h_pos_int : IntegrableOn (fun x : ℝ ↦ w (|x| / v) t) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun x : ℝ ↦ w (v⁻¹ * x) t) (Ioi 0) volume :=
      (integrableOn_Ioi_comp_mul_left_iff (fun u ↦ w u t) 0 hv_inv).mpr
        (by simpa only [mul_zero] using hw_int)
    refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos hx, div_eq_mul_inv, mul_comm]
  have h_pos_val : ∫ x in Ioi (0 : ℝ), w (|x| / v) t = v := by
    have hcongr : ∫ x in Ioi (0 : ℝ), w (|x| / v) t = ∫ x in Ioi (0 : ℝ), w (v⁻¹ * x) t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [abs_of_pos hx, div_eq_mul_inv, mul_comm]
    rw [hcongr, MeasureTheory.integral_comp_mul_left_Ioi (fun u ↦ w u t) 0 hv_inv,
      mul_zero, hw_one, smul_eq_mul, inv_inv, mul_one]
  have h_neg_int : IntegrableOn (fun x : ℝ ↦ w (|x| / v) t) (Iic 0) volume := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have h0 : IntegrableOn (fun x : ℝ ↦ w (|x| / v) t) (Ioi (-(0 : ℝ))) volume := by
      simpa only [neg_zero] using h_pos_int
    refine h0.comp_neg_Iio.congr_fun (fun x _ ↦ ?_) measurableSet_Iio
    simp only [abs_neg]
  have h_neg_val : ∫ x in Iic (0 : ℝ), w (|x| / v) t = v := by
    have h0 := integral_comp_neg_Ioi (0 : ℝ) (fun x ↦ w (|x| / v) t)
    rw [neg_zero] at h0
    rw [← h0]
    have hcongr : ∫ x in Ioi (0 : ℝ), w (|-x| / v) t = ∫ x in Ioi (0 : ℝ), w (|x| / v) t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [abs_neg]
    rw [hcongr, h_pos_val]
  calc ∫ x : ℝ, symmSubordDensity v w x t
      = (1 / (2 * v)) * ∫ x : ℝ, w (|x| / v) t := by
          dsimp only [symmSubordDensity]
          exact integral_const_mul _ _
    _ = (1 / (2 * v)) * ((∫ x in Iic (0 : ℝ), w (|x| / v) t) +
          (∫ x in Ioi (0 : ℝ), w (|x| / v) t)) := by
          rw [intervalIntegral.integral_Iic_add_Ioi h_neg_int h_pos_int]
    _ = (1 / (2 * v)) * (v + v) := by rw [h_neg_val, h_pos_val]
    _ = 1 := by field_simp [hv.ne']; ring

/-- Rademacher symmetrization identity: averaging $\int_0^\infty w(u, t)\,\varphi(v d u)\,du$
against the Rademacher distribution $d \in \{-1, +1\}$ yields
$\int_{-\infty}^\infty \frac{1}{2v} w(|x|/v, t)\,\varphi(x)\,dx$. -/
theorem integral_rademacher_symmSubordDensity {v t : ℝ} {w : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hv : 0 < v)
    (hint_pos : IntegrableOn (fun x : ℝ ↦ symmSubordDensity v w x t * φ x) (Ioi 0) volume)
    (hint_neg : IntegrableOn (fun x : ℝ ↦ symmSubordDensity v w x t * φ x) (Iic 0) volume) :
    ∫ d : ℝ, (∫ u in Ioi (0 : ℝ), w u t * φ (v * d * u))
        ∂TauCeti.Probability.rademacherMeasure =
      ∫ x : ℝ, symmSubordDensity v w x t * φ x := by
  rw [TauCeti.Probability.integral_rademacherMeasure, smul_eq_mul, smul_eq_mul]
  have h1 : (1 / 2 : ℝ) * ∫ u in Ioi (0 : ℝ), w u t * φ (v * 1 * u) =
      ∫ x in Ioi (0 : ℝ), symmSubordDensity v w x t * φ x := by
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun x : ℝ ↦ symmSubordDensity v w x t * φ x) 0 hv
    rw [mul_zero, smul_eq_mul] at hsub
    have hcongr : ∫ u in Ioi (0 : ℝ), symmSubordDensity v w (v * u) t * φ (v * u) =
        (1 / (2 * v)) * ∫ u in Ioi (0 : ℝ), w u t * φ (v * 1 * u) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      dsimp only [symmSubordDensity]
      rw [abs_of_pos (mul_pos hv hu), mul_div_cancel_left₀ _ hv.ne', mul_one]
      ring
    rw [hcongr] at hsub
    calc (1 / 2 : ℝ) * ∫ u in Ioi (0 : ℝ), w u t * φ (v * 1 * u)
        = v * ((1 / (2 * v)) * ∫ u in Ioi (0 : ℝ), w u t * φ (v * 1 * u)) := by
            field_simp [hv.ne']
      _ = v * (v⁻¹ * ∫ x in Ioi (0 : ℝ), symmSubordDensity v w x t * φ x) := by rw [← hsub]
      _ = ∫ x in Ioi (0 : ℝ), symmSubordDensity v w x t * φ x := by
            rw [← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul]
  have hm1 : (1 / 2 : ℝ) * ∫ u in Ioi (0 : ℝ), w u t * φ (v * (-1) * u) =
      ∫ x in Iic (0 : ℝ), symmSubordDensity v w x t * φ x := by
    have h0 := integral_comp_neg_Ioi (0 : ℝ) (fun x ↦ symmSubordDensity v w x t * φ x)
    rw [neg_zero] at h0
    rw [← h0]
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun x : ℝ ↦ symmSubordDensity v w (-x) t * φ (-x)) 0 hv
    rw [mul_zero, smul_eq_mul] at hsub
    have hcongr : ∫ u in Ioi (0 : ℝ), symmSubordDensity v w (-(v * u)) t * φ (-(v * u)) =
        (1 / (2 * v)) * ∫ u in Ioi (0 : ℝ), w u t * φ (v * (-1) * u) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      dsimp only [symmSubordDensity]
      rw [abs_neg, abs_of_pos (mul_pos hv hu), mul_div_cancel_left₀ _ hv.ne',
        show v * (-1) * u = -(v * u) by ring]
      ring
    rw [hcongr] at hsub
    calc (1 / 2 : ℝ) * ∫ u in Ioi (0 : ℝ), w u t * φ (v * (-1) * u)
        = v * ((1 / (2 * v)) * ∫ u in Ioi (0 : ℝ), w u t * φ (v * (-1) * u)) := by
            field_simp [hv.ne']
      _ = v * (v⁻¹ * ∫ x in Ioi (0 : ℝ), symmSubordDensity v w (-x) t * φ (-x)) := by
            rw [← hsub]
      _ = ∫ x in Ioi (0 : ℝ), symmSubordDensity v w (-x) t * φ (-x) := by
            rw [← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul]
  rw [hm1, h1, intervalIntegral.integral_Iic_add_Ioi hint_neg hint_pos]

/-- **Unconditional Laplace identity for the symmetric subordinated process $Z(t) = v D Y(t)$**
(`GFKE_chaos.tex:436-438`): for the explicit Meerschaert–Scheffler density
$w = \text{zInverseSubordinatorDensity } \alpha\,\eta\,\epsilon$, the Laplace transform of the
symmetric Rademacher-scaled density $\frac{1}{2v} w(|x|/v, t)$ equals $\tilde{P}(x, s)$ for all
$\alpha \ge 0$, $(\eta, \epsilon) \in \mathrm{cbfRegion}$, $v > 0$, $s > 0$, and every
$x \in \mathbb{R}$ (including $x = 0$). -/
theorem laplace_symmSubordDensity_zInverseSubordinatorDensity {v α η ε : ℝ}
    (hα : 0 ≤ α) (hp : (η, ε) ∈ cbfRegion) (hv : 0 < v) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ∫ t in Ioi (0 : ℝ),
        Real.exp (-s * t) * symmSubordDensity v (zInverseSubordinatorDensity α η ε) x t =
      pTilde v α η ε x s := by
  calc ∫ t in Ioi (0 : ℝ),
          Real.exp (-s * t) * symmSubordDensity v (zInverseSubordinatorDensity α η ε) x t
      = (1 / (2 * v)) * ∫ t in Ioi (0 : ℝ),
          Real.exp (-s * t) * zInverseSubordinatorDensity α η ε (|x| / v) t := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          dsimp only [symmSubordDensity]
          ring
    _ = (1 / (2 * v)) *
          ((zFun α η ε s / s) * Real.exp (-(|x| / v) * zFun α η ε s)) := by
          rw [laplace_zInverseSubordinatorDensity hα hp hs (div_nonneg (abs_nonneg x) hv.le)]
    _ = pTilde v α η ε x s := by
          change _ = (zFun α η ε s / (2 * v * s)) * Real.exp (-(zFun α η ε s * |x| / v))
          rw [show -(|x| / v) * zFun α η ε s = -(zFun α η ε s * |x| / v) by ring]
          ring

/-! ### 5. Special Regimes: Time-Fractional Diffusion and Fractional Telegraph Equations -/

/-- Lévy density $m_L(t) = \frac{\gamma}{\Gamma(1 - \gamma)\,t^{\gamma + 1}}$ of a $\gamma$-stable
subordinator for $\gamma \in (0, 1)$. -/
@[expose] def stableLevyDensity (γ t : ℝ) : ℝ :=
  γ / (Real.Gamma (1 - γ) * t ^ (γ + 1))

/-- **Stable subordinator Lévy–Khintchine integral** (Remark 1 of `arXiv:2410.10608`): for
$0 < \gamma < 1$ and $s \ge 0$,
$$\int_0^\infty (1 - e^{-st})\,\frac{\gamma}{\Gamma(1 - \gamma)\,t^{\gamma + 1}}\,dt
= s^\gamma.$$ -/
theorem integral_stableLevyDensity_eq_rpow {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {s : ℝ} (hs : 0 ≤ s) :
    ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-s * t)) * stableLevyDensity γ t = s ^ γ := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp [Real.zero_rpow hγ0.ne']
  have hgam_pos : 0 < Real.Gamma (1 - γ) := Real.Gamma_pos_of_pos (sub_pos.mpr hγ1)
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun u t ↦
    if u < t then (s * Real.exp (-s * u)) * (γ / (Real.Gamma (1 - γ) * t ^ (γ + 1))) else 0
  have hF_meas : Measurable (Function.uncurry F) := by
    refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const
    fun_prop
  have hinner_u : ∀ t > (0 : ℝ),
      ∫ u, F u t ∂μ = (1 - Real.exp (-s * t)) * stableLevyDensity γ t := by
    intro t ht
    have hcongr : ∫ u, F u t ∂μ =
        ∫ u in Ioi (0 : ℝ),
          (Iio t).indicator (fun u ↦ (s * Real.exp (-s * u)) * stableLevyDensity γ t) u := by
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      simp [F, indicator, stableLevyDensity]
    rw [hcongr, MeasureTheory.integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_mul_const]
    congr 1
    have hftc : ∫ u in (0 : ℝ)..t, s * Real.exp (-s * u) =
        (-Real.exp (-s * t)) - (-Real.exp (-s * 0)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ -Real.exp (-s * x))
        (f' := fun x : ℝ ↦ s * Real.exp (-s * x))
        (fun u _ ↦ ?_)
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 t)
      have hd : HasDerivAt (fun x : ℝ ↦ -Real.exp (-s * x)) (-((-s) * Real.exp (-s * u))) u := by
        simpa [mul_comm] using (((hasDerivAt_id u).const_mul (-s)).exp).fun_neg
      have h_eq : s * Real.exp (-s * u) = -((-s) * Real.exp (-s * u)) := by ring
      rw [h_eq]
      exact hd
    rw [hftc]
    simp only [mul_zero, Real.exp_zero]
    ring
  have hinner_t : ∀ u > (0 : ℝ),
      ∫ t, F u t ∂μ =
        (s / Real.Gamma (1 - γ)) * (u ^ ((1 - γ) - 1) * Real.exp (-(s * u))) := by
    intro u hu
    have hcongr : ∫ t, F u t ∂μ =
        ∫ t in Ioi (0 : ℝ),
          (Ioi u).indicator (fun t ↦ (s * Real.exp (-s * u)) * stableLevyDensity γ t) t := by
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp [F, indicator, stableLevyDensity]
    rw [hcongr, MeasureTheory.integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hu.le)]
    have hpull : ∫ t in Ioi u, (s * Real.exp (-s * u)) * stableLevyDensity γ t =
        (s * Real.exp (-s * u)) * ((γ / Real.Gamma (1 - γ)) * ∫ t in Ioi u, t ^ (-(γ + 1))) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      dsimp only [stableLevyDensity]
      rw [Real.rpow_neg (hu.trans ht).le]
      field_simp [hgam_pos.ne']
    rw [hpull, integral_Ioi_rpow_of_lt (by linarith : -(γ + 1) < -1) hu,
      show -(γ + 1) + 1 = -γ by ring, show -u ^ (-γ) / -γ = u ^ ((1 - γ) - 1) / γ by
        rw [show (1 - γ) - 1 = -γ by ring]; ring]
    field_simp [hgam_pos.ne', hγ0.ne']
  have hint_outer_u : Integrable
      (fun u ↦ (s / Real.Gamma (1 - γ)) * (u ^ ((1 - γ) - 1) * Real.exp (-(s * u)))) μ := by
    have hgam_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ ((1 - γ) - 1)) (Ioi 0) :=
      Real.GammaIntegral_convergent (sub_pos.mpr hγ1)
    have hscaled : IntegrableOn
        (fun u : ℝ ↦ Real.exp (-(s * u)) * (s * u) ^ ((1 - γ) - 1)) (Ioi 0) := by
      have h0 := (integrableOn_Ioi_comp_mul_left_iff
        (fun x : ℝ ↦ Real.exp (-x) * x ^ ((1 - γ) - 1)) 0 hs_pos).mpr
      rw [mul_zero] at h0
      exact h0 hgam_int
    have hpow_ne : s ^ ((1 - γ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
    have hscaled' : IntegrableOn
        (fun u : ℝ ↦ ((s / Real.Gamma (1 - γ)) * (s ^ ((1 - γ) - 1))⁻¹) *
          (Real.exp (-(s * u)) * (s * u) ^ ((1 - γ) - 1))) (Ioi 0) :=
      hscaled.const_mul _
    refine hscaled'.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.mul_rpow hs_pos.le hu.le]
    field_simp [hgam_pos.ne', hpow_ne]
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine (integrable_prod_iff hF_meas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hdom : IntegrableOn
          (fun t ↦ (s * Real.exp (-s * u)) * (γ / Real.Gamma (1 - γ)) * t ^ (-(γ + 1))) (Ioi u) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : -(γ + 1) < -1) hu).const_mul _
      have hint_Ioi : Integrable (fun t ↦ F u t) μ := by
        refine (hdom.integrable_indicator measurableSet_Ioi).restrict.congr
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
        simp only [F, indicator, mem_Ioi]
        split_ifs with hlt
        · rw [Real.rpow_neg (hu.trans hlt).le]
          field_simp [hgam_pos.ne']
        · rfl
      exact hint_Ioi
    · refine hint_outer_u.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
      have hnonneg : ∀ t, 0 ≤ F u t := fun t ↦ by
        dsimp only [F]
        split_ifs with hlt
        · exact mul_nonneg (by positivity)
            (div_nonneg hγ0.le (mul_nonneg hgam_pos.le (Real.rpow_nonneg (hu.trans hlt).le _)))
        · exact le_rfl
      have hnorm_eq : ∫ t, ‖Function.uncurry F (u, t)‖ ∂μ = ∫ t, F u t ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        exact Real.norm_of_nonneg (hnonneg t)
      dsimp only
      rw [hnorm_eq]
      exact (hinner_t u hu).symm
  calc ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-s * t)) * stableLevyDensity γ t
      = ∫ t, (∫ u, F u t ∂μ) ∂μ :=
          setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (hinner_u t ht).symm
    _ = ∫ u, (∫ t, F u t ∂μ) ∂μ := (integral_integral_swap hF_int).symm
    _ = (s / Real.Gamma (1 - γ)) *
          ∫ u in Ioi (0 : ℝ), u ^ ((1 - γ) - 1) * Real.exp (-(s * u)) := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ hinner_t u hu
    _ = (s / Real.Gamma (1 - γ)) * ((1 / s) ^ (1 - γ) * Real.Gamma (1 - γ)) := by
          rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hγ1) hs_pos]
    _ = s ^ γ := by
          have hcancel : (s / Real.Gamma (1 - γ)) * ((1 / s) ^ (1 - γ) * Real.Gamma (1 - γ)) =
              s * s ^ (-(1 - γ)) := by
            rw [one_div, Real.inv_rpow hs_pos.le, ← Real.rpow_neg hs_pos.le]
            field_simp [hgam_pos.ne']
          rw [hcancel]
          conv_lhs => arg 1; rw [← Real.rpow_one s]
          rw [← Real.rpow_add hs_pos]
          congr 1
          ring

/-- At $\alpha = 0$ and $s > 0$, the Laplace–Fourier Green function simplifies to
$\hat{\tilde{P}}(k, s) = \frac{s^{\eta + \epsilon - 1}}{s^{\eta + \epsilon} + v^2 k^2}$, which
is the symbol of the time-fractional diffusion equation
$\partial_t^{\eta + \epsilon} P = v^2 \partial_x^2 P$ with $P(x, 0) = \delta(x)$ (Equation
`(eq:tfde)`). -/
theorem pHatTilde_zero_alpha_eq (v η ε k : ℝ) {s : ℝ} (hs : 0 < s) :
    pHatTilde v 0 η ε k s = s ^ (η + ε - 1) / (s ^ (η + ε) + v ^ 2 * k ^ 2) := by
  change (s ^ (η - 1) * (s ^ ε + 0)) / (s ^ η * (s ^ ε + 0) + v ^ 2 * k ^ 2) = _
  rw [add_zero, ← Real.rpow_add hs, ← Real.rpow_add hs]
  congr 2
  ring

/-- Subordinating a Brownian motion with symbol $e^{-u v^2 k^2}$ by the inverse of the
$((\eta + \epsilon)/2)$-stable subordinator with Laplace exponent $z(s) = s^{(\eta + \epsilon)/2}$
yields Laplace–Fourier symbol $\frac{z(s)/s}{z(s) + v^2 k^2} = \hat{\tilde{P}}(k, s)\big|_{
(\frac{\eta + \epsilon}{2}, 0)}$ for $0 < \eta + \epsilon < 2$ and $s > 0$. -/
theorem laplace_subordinatedBrownian_zFun {v η ε k s : ℝ}
    (hsum : 0 < η + ε) (hs : 0 < s) :
    ∫ u in Ioi (0 : ℝ),
        Real.exp (-u * (v ^ 2 * k ^ 2)) * ((zFun 0 η ε s / s) * Real.exp (-u * zFun 0 η ε s)) =
      pHatTilde v 0 ((η + ε) / 2) 0 k s := by
  have _hz_pos : 0 < zFun 0 η ε s := zFun_pos le_rfl hs
  let c : ℝ := zFun 0 η ε s + v ^ 2 * k ^ 2
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hcongr : ∫ u in Ioi (0 : ℝ),
        Real.exp (-u * (v ^ 2 * k ^ 2)) * ((zFun 0 η ε s / s) * Real.exp (-u * zFun 0 η ε s)) =
      (zFun 0 η ε s / s) * ∫ u in Ioi (0 : ℝ), Real.exp (-c * u) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [c]
    have hexp : Real.exp (-u * (v ^ 2 * k ^ 2)) * Real.exp (-u * zFun 0 η ε s) =
        Real.exp (-(zFun 0 η ε s + v ^ 2 * k ^ 2) * u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (-u * (v ^ 2 * k ^ 2)) * ((zFun 0 η ε s / s) * Real.exp (-u * zFun 0 η ε s))
        = (zFun 0 η ε s / s) *
            (Real.exp (-u * (v ^ 2 * k ^ 2)) * Real.exp (-u * zFun 0 η ε s)) := by ring
      _ = (zFun 0 η ε s / s) * Real.exp (-(zFun 0 η ε s + v ^ 2 * k ^ 2) * u) := by rw [hexp]
  rw [hcongr, integral_exp_mul_Ioi (by linarith : -c < 0) 0, mul_zero, Real.exp_zero]
  dsimp only [c]
  change _ = (s ^ ((η + ε) / 2 - 1) * (s ^ (0 : ℝ) + 0)) /
    (s ^ ((η + ε) / 2) * (s ^ (0 : ℝ) + 0) + v ^ 2 * k ^ 2)
  rw [zFun_zero_alpha_eq_rpow hsum hs.le, Real.rpow_zero, add_zero, mul_one]
  have hpow : s ^ ((η + ε) / 2) / s = s ^ ((η + ε) / 2 - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hs, sub_eq_add_neg]
  rw [hpow]
  field_simp [hc_pos.ne']

/-- Subordinating a Brownian motion with symbol $e^{-u v^2 k^2}$ by the inverse of the
$(\eta + \epsilon)$-stable subordinator with Laplace exponent $z(s)^2 = s^{\eta + \epsilon}$
($0 < \eta + \epsilon < 1$) yields the exact fundamental solution symbol $\hat{\tilde{P}}(k, s)$
of the time-fractional diffusion equation `(eq:tfde)`. -/
theorem laplace_subordinatedBrownian_stable_eq_pHatTilde {v η ε k s : ℝ} (hs : 0 < s) :
    ∫ u in Ioi (0 : ℝ),
        Real.exp (-u * (v ^ 2 * k ^ 2)) *
          ((s ^ (η + ε) / s) * Real.exp (-u * s ^ (η + ε))) =
      pHatTilde v 0 η ε k s := by
  have _hspow_pos : 0 < s ^ (η + ε) := Real.rpow_pos_of_pos hs (η + ε)
  let c : ℝ := s ^ (η + ε) + v ^ 2 * k ^ 2
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hcongr : ∫ u in Ioi (0 : ℝ),
        Real.exp (-u * (v ^ 2 * k ^ 2)) *
          ((s ^ (η + ε) / s) * Real.exp (-u * s ^ (η + ε))) =
      (s ^ (η + ε) / s) * ∫ u in Ioi (0 : ℝ), Real.exp (-c * u) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [c]
    have hexp : Real.exp (-u * (v ^ 2 * k ^ 2)) * Real.exp (-u * s ^ (η + ε)) =
        Real.exp (-(s ^ (η + ε) + v ^ 2 * k ^ 2) * u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (-u * (v ^ 2 * k ^ 2)) *
            ((s ^ (η + ε) / s) * Real.exp (-u * s ^ (η + ε)))
        = (s ^ (η + ε) / s) *
            (Real.exp (-u * (v ^ 2 * k ^ 2)) * Real.exp (-u * s ^ (η + ε))) := by ring
      _ = (s ^ (η + ε) / s) * Real.exp (-(s ^ (η + ε) + v ^ 2 * k ^ 2) * u) := by rw [hexp]
  rw [hcongr, integral_exp_mul_Ioi (by linarith : -c < 0) 0, mul_zero, Real.exp_zero,
    pHatTilde_zero_alpha_eq v η ε k hs]
  dsimp only [c]
  have hpow : s ^ (η + ε) / s = s ^ (η + ε - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hs, sub_eq_add_neg]
  rw [hpow]
  field_simp [hc_pos.ne']

/-- For $\eta \in (1/2, 1)$, the diagonal point $(\eta, \eta)$ lies in `cbfRegion` (Remark 2 of
`arXiv:2410.10608`). -/
theorem mem_cbfRegion_diag_of_half_lt_one {η : ℝ} (h1 : 1 / 2 < η) (h2 : η < 1) :
    (η, η) ∈ cbfRegion := by
  rw [mem_cbfRegion]
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rw [lt_min_iff]
  exact ⟨h2, by linarith⟩

/-- **Time-changed telegraph representation** (Remark 2 of `arXiv:2410.10608`): when
$\eta = \epsilon$,
$\hat{\tilde{P}}(k, s) = s^{\eta - 1} \frac{s^\eta + \alpha}{s^\eta(s^\eta + \alpha) + v^2 k^2}$,
identifying $P(x, t)$ as the density of the telegraph process $X(Y(t))$ subordinated by the
inverse $\eta$-stable subordinator $Y(t)$. -/
theorem pHatTilde_diag_eq (v α η k s : ℝ) :
    pHatTilde v α η η k s =
      s ^ (η - 1) * ((s ^ η + α) / (s ^ η * (s ^ η + α) + v ^ 2 * k ^ 2)) := by
  change (s ^ (η - 1) * (s ^ η + α)) / (s ^ η * (s ^ η + α) + v ^ 2 * k ^ 2) = _
  ring

/-- **Laplace–Fourier symbol identity for the one-parameter fractional telegraph equation**
`(eq:cte)` ($\alpha > 0$, $\eta = \epsilon \in (1/2, 1)$): for $s > 0$,
$$(s^{2\eta} + \alpha s^\eta + v^2 k^2)\,\hat{\tilde{P}}(k, s) =
s^{2\eta - 1} + \alpha s^{\eta - 1}.$$ -/
theorem pHatTilde_diag_symbol_eq {v α η k s : ℝ} (hα : 0 ≤ α) (hs : 0 < s) :
    (s ^ (2 * η) + α * s ^ η + v ^ 2 * k ^ 2) * pHatTilde v α η η k s =
      s ^ (2 * η - 1) + α * s ^ (η - 1) := by
  have _hspow : 0 < s ^ η := Real.rpow_pos_of_pos hs η
  have hden : s ^ η * (s ^ η + α) + v ^ 2 * k ^ 2 ≠ 0 := by positivity
  have h2η : s ^ (2 * η) = s ^ η * s ^ η := by
    rw [show 2 * η = η + η by ring, Real.rpow_add hs]
  have h2η1 : s ^ (η - 1) * s ^ η = s ^ (2 * η - 1) := by
    rw [← Real.rpow_add hs]
    congr 1
    ring
  change (s ^ (2 * η) + α * s ^ η + v ^ 2 * k ^ 2) *
      ((s ^ (η - 1) * (s ^ η + α)) / (s ^ η * (s ^ η + α) + v ^ 2 * k ^ 2)) = _
  rw [h2η,
    show s ^ η * s ^ η + α * s ^ η + v ^ 2 * k ^ 2 =
      s ^ η * (s ^ η + α) + v ^ 2 * k ^ 2 by ring,
    mul_div_cancel₀ _ hden]
  calc s ^ (η - 1) * (s ^ η + α)
      = s ^ (η - 1) * s ^ η + α * s ^ (η - 1) := by ring
    _ = s ^ (2 * η - 1) + α * s ^ (η - 1) := by rw [h2η1]

end Papers.arxiv_2410_10608
