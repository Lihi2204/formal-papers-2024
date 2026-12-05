module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bochao Chen, Yixian Gao, Zhaosheng Feng,
   Huiying Liu, "Quasi-periodic response solutions of nonlinear plate models with nonlocal
   energy damping", arXiv:2401.02628 (v3), https://arxiv.org/abs/2401.02628. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2401_02628.TruncatedInvertibility
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.NumberTheory.ZetaValues

/-!
# Dyadic Nash–Moser Scales, Baldi–Berti Strips, Super-Exponential Decay, and Step 1 Initialization

This module formalizes the dyadic scale parameters, the Baldi–Berti analyticity strip sequence,
super-exponential $\chi = 3/2$ decay and cutoff threshold, and Step 1 (Initialization) of
`Lemma 4.2` from `arXiv:2401.02628v3`
(`main.tex`, Section 4.1, lines 720–831):

1. Dyadic Galerkin cutoffs $N_n = N_0 2^n$ (`galerkinScale`, `\eqref{Nn}`), Baldi–Berti strip
   step constant $\theta = 3\rho_0 / \pi^2$ (`stripStepConst`), and strip sequence
   $\rho_{n+1} = \rho_n - \theta / (n + 1)^2$ (`analyticStripSeq`, `\eqref{sequence}`) with strict
   monotonicity and $\rho_n > \rho_0 / 2$ proved via `hasSum_zeta_two`.
2. Polynomial-vs-exponential comparison $((n+1)^2)/10 \le (4/3)^n$, $\chi = 3/2$ summability
   (`summable_chi_decay`, `summable_galerkin_chi_decay`, `chiDecaySup`, `galerkinChiDecaySup`),
   geometric comparison (`superExpDecay_le_geom`), and explicit base cutoff `initBaseCutoff`.
3. Galerkin-projected residual `galerkinBeamResidual` (`\eqref{t-equation}`) and Step 1
   initialization contraction $\mathcal{U}_0$ (`initContractionMap`,
   `mapsTo_initContractionMap`, `contractingWith_initContractionMap`, `exists_initGalerkinSol`)
   giving $\|v_0\|_{\rho_0, s} \le \delta^{\min\{2p-1, 1-p\}} \bar\Theta N_0^{12}$ together with
   $\|v_0\|_{\rho_0, s+4} \le 1$ and $\|v_0\|_{\rho_1, s+\tau+6} \le 1$.

## Main declarations

- `galerkinScale`, `stripStepConst`, `analyticStripSeq`, `half_lt_analyticStripSeq`,
  `analyticStripSeq_pos`, `analyticStripSeq_succ_lt`, `analyticStripSeq_le_init`,
  `analyticStripSeq_sub_succ`, `analyticStripSeq_sub_half_ge`
- `succ_sq_div_ten_le_four_thirds_pow`, `summable_chi_decay`, `chiDecaySup`,
  `summable_galerkin_chi_decay`, `galerkinChiDecaySup`, `superExpDecay_le_geom`,
  `initBaseCutoff`
- `galerkinBeamResidual`, `initRadiusConst`, `initBallRadius`, `initSmallConst`,
  `initContractionMap`, `mapsTo_initContractionMap`, `contractingWith_initContractionMap`,
  `exists_initGalerkinSol`

## Source correspondence

From `arXiv:2401.02628v3` (`main.tex`, Section 4.1, lines 720–831):
- `\eqref{Nn}` (line 722): `galerkinScale`.
- `\eqref{sequence}` (lines 740–747): `stripStepConst`, `analyticStripSeq`,
  `half_lt_analyticStripSeq`, `analyticStripSeq_succ_lt`, `analyticStripSeq_sub_half_ge`.
- Lemma 4.2, Step 1 (`\label{le:iterative}`, lines 752–831): `galerkinBeamResidual`,
  `initRadiusConst`, `initBallRadius`, `initContractionMap`, `mapsTo_initContractionMap`,
  `contractingWith_initContractionMap`, `exists_initGalerkinSol`.
-/

public section

namespace Papers.arxiv_2401_02628

open Dynamics Filter Topology
open scoped ENNReal NNReal

/-! ### Part 1 — Dyadic Galerkin scales and Baldi–Berti analyticity strip sequence -/

section NashMoserScales

/-- Dyadic Galerkin cutoff scale $N_n = N_0 2^n$ (`\eqref{Nn}`, line 722). -/
def galerkinScale (N₀ : ℝ) (n : ℕ) : ℝ := N₀ * (2 : ℝ) ^ n

lemma galerkinScale_def (N₀ : ℝ) (n : ℕ) : galerkinScale N₀ n = N₀ * (2 : ℝ) ^ n := by rfl

@[simp, grind =]
lemma galerkinScale_zero (N₀ : ℝ) : galerkinScale N₀ 0 = N₀ := by simp [galerkinScale_def]

@[simp, grind =]
lemma galerkinScale_succ (N₀ : ℝ) (n : ℕ) :
    galerkinScale N₀ (n + 1) = 2 * galerkinScale N₀ n := by
  simp only [galerkinScale_def, pow_succ]; ring

lemma one_le_galerkinScale {N₀ : ℝ} (hN₀ : 1 ≤ N₀) (n : ℕ) : 1 ≤ galerkinScale N₀ n := by
  rw [galerkinScale_def]; have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two; nlinarith

lemma galerkinScale_pos {N₀ : ℝ} (hN₀ : 1 ≤ N₀) (n : ℕ) : 0 < galerkinScale N₀ n :=
  zero_lt_one.trans_le (one_le_galerkinScale hN₀ n)

lemma galerkinScale_pos_of_pos {N₀ : ℝ} (hN₀ : 0 < N₀) (n : ℕ) : 0 < galerkinScale N₀ n := by
  rw [galerkinScale_def]; exact mul_pos hN₀ (pow_pos zero_lt_two n)

lemma galerkinScale_mono {N₀ : ℝ} (hN₀ : 1 ≤ N₀) {m n : ℕ} (hmn : m ≤ n) :
    galerkinScale N₀ m ≤ galerkinScale N₀ n := by
  rw [galerkinScale_def, galerkinScale_def]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hmn) (zero_le_one.trans hN₀)

lemma galerkinScale_le_succ {N₀ : ℝ} (hN₀ : 1 ≤ N₀) (n : ℕ) :
    galerkinScale N₀ n ≤ galerkinScale N₀ (n + 1) :=
  galerkinScale_mono hN₀ (Nat.le_succ n)

/-- Baldi–Berti strip step constant $\theta = 3 \rho_0 / \pi^2$ (`main.tex` line 744). -/
noncomputable def stripStepConst (ρ₀ : ℝ) : ℝ := 3 * ρ₀ / Real.pi ^ 2

lemma stripStepConst_def (ρ₀ : ℝ) : stripStepConst ρ₀ = 3 * ρ₀ / Real.pi ^ 2 := by rfl

lemma stripStepConst_pos {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) : 0 < stripStepConst ρ₀ := by
  rw [stripStepConst_def]; exact div_pos (by positivity) (pow_pos Real.pi_pos 2)

lemma stripStepConst_nonneg {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) : 0 ≤ stripStepConst ρ₀ := by
  rw [stripStepConst_def]; exact div_nonneg (by positivity) (sq_nonneg Real.pi)

lemma stripStepConst_mul_zeta_two (ρ₀ : ℝ) :
    stripStepConst ρ₀ * (Real.pi ^ 2 / 6) = ρ₀ / 2 := by
  rw [stripStepConst_def]; field_simp [pow_ne_zero 2 Real.pi_pos.ne']; ring

/-- Shifted Basel series $\sum_{k=0}^\infty (k + 1)^{-2} = \pi^2 / 6$ via `hasSum_zeta_two`. -/
theorem hasSum_inv_succ_sq :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) (Real.pi ^ 2 / 6) := by
  have hz := (hasSum_nat_add_iff' (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) 1).mpr
    hasSum_zeta_two
  simpa [Finset.sum_range_one, Nat.cast_add, Nat.cast_one] using hz

theorem summable_inv_succ_sq : Summable fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ 2) :=
  hasSum_inv_succ_sq.summable

theorem tsum_inv_succ_sq : (∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) = Real.pi ^ 2 / 6 :=
  hasSum_inv_succ_sq.tsum_eq

/-- Baldi–Berti analyticity strip sequence $\rho_0$ and
$\rho_{n+1} = \rho_n - \theta / (n + 1)^2$ (`\eqref{sequence}`, line 742). -/
noncomputable def analyticStripSeq (ρ₀ : ℝ) : ℕ → ℝ
  | 0 => ρ₀
  | n + 1 => analyticStripSeq ρ₀ n - stripStepConst ρ₀ / ((n + 1 : ℝ) ^ 2)

@[simp, grind =]
lemma analyticStripSeq_zero (ρ₀ : ℝ) : analyticStripSeq ρ₀ 0 = ρ₀ := by rfl

@[simp, grind =]
lemma analyticStripSeq_succ (ρ₀ : ℝ) (n : ℕ) :
    analyticStripSeq ρ₀ (n + 1) =
      analyticStripSeq ρ₀ n - stripStepConst ρ₀ / ((n + 1 : ℝ) ^ 2) := by rfl

lemma analyticStripSeq_eq_sub_sum (ρ₀ : ℝ) (n : ℕ) :
    analyticStripSeq ρ₀ n =
      ρ₀ - stripStepConst ρ₀ * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1 : ℝ) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [analyticStripSeq_succ, ih, Finset.sum_range_succ, mul_add]; ring

/-- Strict half-strip lower bound $\rho_0 / 2 < \rho_n$ for every $n \in \mathbb{N}$
(`main.tex` line 746). -/
theorem half_lt_analyticStripSeq {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (n : ℕ) :
    ρ₀ / 2 < analyticStripSeq ρ₀ n := by
  have hsum_le :
      ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / ((k + 1 : ℝ) ^ 2) ≤ Real.pi ^ 2 / 6 := by
    rw [← tsum_inv_succ_sq]
    exact summable_inv_succ_sq.sum_le_tsum (Finset.range (n + 1)) fun _ _ ↦ by positivity
  have hterm_pos : (0 : ℝ) < 1 / ((n + 1 : ℝ) ^ 2) := by positivity
  have hsum_lt : ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1 : ℝ) ^ 2) < Real.pi ^ 2 / 6 := by
    rw [Finset.sum_range_succ] at hsum_le; linarith
  have hmul := mul_lt_mul_of_pos_left hsum_lt (stripStepConst_pos hρ₀)
  rw [stripStepConst_mul_zeta_two] at hmul
  rw [analyticStripSeq_eq_sub_sum]; linarith

/-- Strict positivity $0 < \rho_n$ for all $n \in \mathbb{N}$ when $\rho_0 > 0$. -/
theorem analyticStripSeq_pos {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (n : ℕ) : 0 < analyticStripSeq ρ₀ n :=
  (half_pos hρ₀).trans (half_lt_analyticStripSeq hρ₀ n)

/-- Strict decrease $\rho_{n+1} < \rho_n$ for all $n \in \mathbb{N}$ (`main.tex` line 746). -/
theorem analyticStripSeq_succ_lt {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (n : ℕ) :
    analyticStripSeq ρ₀ (n + 1) < analyticStripSeq ρ₀ n := by
  rw [analyticStripSeq_succ]
  have hpos : 0 < stripStepConst ρ₀ / ((n + 1 : ℝ) ^ 2) :=
    div_pos (stripStepConst_pos hρ₀) (by positivity)
  linarith

theorem analyticStripSeq_succ_le {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (n : ℕ) :
    analyticStripSeq ρ₀ (n + 1) ≤ analyticStripSeq ρ₀ n :=
  (analyticStripSeq_succ_lt hρ₀ n).le

theorem analyticStripSeq_antitone {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {m n : ℕ} (hmn : m ≤ n) :
    analyticStripSeq ρ₀ n ≤ analyticStripSeq ρ₀ m := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact (analyticStripSeq_succ_le hρ₀ _).trans ih

/-- Upper bound $\rho_n \le \rho_0$ for all $n \in \mathbb{N}$. -/
theorem analyticStripSeq_le_init {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (n : ℕ) :
    analyticStripSeq ρ₀ n ≤ ρ₀ := by
  simpa using analyticStripSeq_antitone hρ₀ (Nat.zero_le n)

/-- Exact single-step strip loss $\rho_n - \rho_{n+1} = \theta / (n + 1)^2$. -/
lemma analyticStripSeq_sub_succ (ρ₀ : ℝ) (n : ℕ) :
    analyticStripSeq ρ₀ n - analyticStripSeq ρ₀ (n + 1) =
      stripStepConst ρ₀ / ((n + 1 : ℝ) ^ 2) := by
  rw [analyticStripSeq_succ]; ring

/-- Margin lower bound against the limiting strip $\rho_0 / 2$:
$\rho_n - \rho_0 / 2 \ge \rho_n - \rho_{n+1} = \theta / (n + 1)^2$ for all $n \in \mathbb{N}$. -/
theorem analyticStripSeq_sub_half_ge {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (n : ℕ) :
    stripStepConst ρ₀ / ((n + 1 : ℝ) ^ 2) ≤ analyticStripSeq ρ₀ n - ρ₀ / 2 := by
  have hnext := half_lt_analyticStripSeq hρ₀ (n + 1)
  rw [← analyticStripSeq_sub_succ ρ₀ n]; linarith

theorem analyticStripSeq_sub_succ_le_sub_half {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (n : ℕ) :
    analyticStripSeq ρ₀ n - analyticStripSeq ρ₀ (n + 1) ≤ analyticStripSeq ρ₀ n - ρ₀ / 2 :=
  (analyticStripSeq_sub_succ ρ₀ n).symm ▸ analyticStripSeq_sub_half_ge hρ₀ n

end NashMoserScales

/-! ### Part 2 — $\chi = 3/2$ super-exponential decay and base cutoff $N_0$ -/

section SuperExponentialDecay

/-- Elementary polynomial-vs-exponential bound $(n + 1)^2 / 10 \le (4 / 3)^n$ for all
$n \in \mathbb{N}$. -/
theorem succ_sq_div_ten_le_four_thirds_pow (n : ℕ) :
    ((n + 1 : ℝ) ^ 2) / 10 ≤ (4 / 3 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases lt_or_ge n 6 with hn | hn
    · interval_cases n <;> norm_num
    · have hn_real : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hquad : 3 * ((n : ℝ) + 2) ^ 2 ≤ 4 * ((n : ℝ) + 1) ^ 2 := by nlinarith
      have hstep : (((n + 1 : ℕ) + 1 : ℝ) ^ 2) / 10 ≤
          (4 / 3 : ℝ) * (((n + 1 : ℝ) ^ 2) / 10) := by push_cast; linarith
      exact hstep.trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (pow_succ' _ n).symm)

/-- Dyadic strip-loss comparison $(3 / 2)^n / 10 \le 2^n / (n + 1)^2$ for all
$n \in \mathbb{N}$. -/
theorem three_halves_pow_div_ten_le_two_pow_div_succ_sq (n : ℕ) :
    ((3 / 2 : ℝ) ^ n) / 10 ≤ (2 : ℝ) ^ n / ((n + 1 : ℝ) ^ 2) := by
  have hmul := mul_le_mul_of_nonneg_left (succ_sq_div_ten_le_four_thirds_pow n)
    (by positivity : (0 : ℝ) ≤ (3 / 2) ^ n)
  have htwo : (3 / 2 : ℝ) ^ n * (4 / 3 : ℝ) ^ n = (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  rw [htwo] at hmul; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith

private lemma abs_rpow_le_abs_rpow (x p : ℝ) : |x ^ p| ≤ |x| ^ p := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.rpow_def_of_neg hx, abs_mul]
    have hlog : Real.exp (Real.log x * p) = |x| ^ p := by
      rw [← Real.log_abs, Real.rpow_def_of_pos (abs_pos.mpr hx.ne)]
    rw [abs_of_nonneg (Real.exp_nonneg _), hlog]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg x) p) (Real.abs_cos_le_one _)
  · rw [abs_zero, abs_of_nonneg (Real.rpow_nonneg le_rfl p)]
  · rw [abs_of_nonneg (Real.rpow_nonneg hx.le p), abs_of_nonneg hx.le]

private lemma rpow_two_pow_max_le (p : ℝ) (n : ℕ) :
    ((2 : ℝ) ^ n) ^ max p 0 ≤ ((2 : ℝ) ^ (Nat.ceil (max p 0))) ^ n := by
  rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul zero_le_two,
    ← Real.rpow_natCast ((2 : ℝ) ^ Nat.ceil (max p 0)) n,
    ← Real.rpow_natCast (2 : ℝ) (Nat.ceil (max p 0)), ← Real.rpow_mul zero_le_two]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have hceil : max p 0 ≤ (Nat.ceil (max p 0) : ℝ) := Nat.le_ceil _
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma exp_neg_le_factorial_div_pow {x : ℝ} (hx : 0 < x) (K : ℕ) :
    Real.exp (-x) ≤ (Nat.factorial K : ℝ) / x ^ K := by
  have hsingle : x ^ K / (Nat.factorial K : ℝ) ≤
      ∑ i ∈ Finset.range (K + 1), x ^ i / (Nat.factorial i : ℝ) :=
    Finset.single_le_sum (f := fun i ↦ x ^ i / (Nat.factorial i : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self K))
  have hsum := hsingle.trans (Real.sum_le_exp_of_nonneg hx.le (K + 1))
  have hfact : (0 : ℝ) < Nat.factorial K := Nat.cast_pos.mpr (Nat.factorial_pos K)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos x) (div_pos hfact (pow_pos hx K)), inv_div]
  exact hsum

/-- Summability of $\sum_{n=0}^\infty (n + 1)^p \exp(-(3 / 2)^n)$ for every $p \in \mathbb{R}$. -/
theorem summable_chi_decay (p : ℝ) :
    Summable fun n : ℕ ↦ (n + 1 : ℝ) ^ p * Real.exp (-(3 / 2 : ℝ) ^ n) := by
  let q : ℝ := max p 0
  let C : ℝ := (q / (Real.exp 1 * (1 / 4))) ^ q
  let r : ℝ := Real.exp (-(1 / 4 : ℝ))
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 4 : ℝ) < 0))).mul_left C)
  have hbern : 1 + (n : ℝ) * (1 / 2) ≤ (3 / 2 : ℝ) ^ n := by
    calc 1 + (n : ℝ) * (1 / 2) ≤ (1 + 1 / 2 : ℝ) ^ n :=
          one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) n
      _ = (3 / 2 : ℝ) ^ n := by norm_num
  have hexp_split : Real.exp (-(3 / 2 : ℝ) ^ n) ≤
      Real.exp (-(1 / 4 : ℝ) * (n + 1 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * (n + 1 : ℝ)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnp := Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left p 0)
  have hrus : (n + 1 : ℝ) ^ q * Real.exp (-(1 / 4 : ℝ) * (n + 1 : ℝ)) ≤ C :=
    rpow_mul_exp_neg_le (le_max_right p 0) (by norm_num) (by positivity)
  have hgeom : Real.exp (-(1 / 4 : ℝ) * (n + 1 : ℝ)) ≤ r ^ n := by
    dsimp only [r]; rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by linarith)
  calc (n + 1 : ℝ) ^ p * Real.exp (-(3 / 2 : ℝ) ^ n)
      ≤ (n + 1 : ℝ) ^ q *
          (Real.exp (-(1 / 4 : ℝ) * (n + 1 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * (n + 1 : ℝ))) :=
        mul_le_mul hnp hexp_split (Real.exp_nonneg _) (by positivity)
    _ = ((n + 1 : ℝ) ^ q * Real.exp (-(1 / 4 : ℝ) * (n + 1 : ℝ))) *
          Real.exp (-(1 / 4 : ℝ) * (n + 1 : ℝ)) := by ring
    _ ≤ C * r ^ n := mul_le_mul hrus hgeom (Real.exp_nonneg _) (Real.rpow_nonneg (by positivity) q)

/-- Series bound $\sum_{n=0}^\infty (n + 1)^p \exp(-(3 / 2)^n)$. -/
noncomputable def chiDecaySup (p : ℝ) : ℝ :=
  ∑' n : ℕ, (n + 1 : ℝ) ^ p * Real.exp (-(3 / 2 : ℝ) ^ n)

lemma chiDecaySup_def (p : ℝ) :
    chiDecaySup p = ∑' n : ℕ, (n + 1 : ℝ) ^ p * Real.exp (-(3 / 2 : ℝ) ^ n) := by rfl

theorem chiDecaySup_pos (p : ℝ) : 0 < chiDecaySup p := by
  rw [chiDecaySup_def]
  exact (summable_chi_decay p).tsum_pos (fun n ↦ by positivity) 0 (by positivity)

lemma le_chiDecaySup (p : ℝ) (n : ℕ) :
    (n + 1 : ℝ) ^ p * Real.exp (-(3 / 2 : ℝ) ^ n) ≤ chiDecaySup p := by
  rw [chiDecaySup_def]; exact (summable_chi_decay p).le_tsum n fun _ _ ↦ by positivity

/-- Finite partial sum bound $\sum_{l=0}^{n-1} (l + 2)^p \exp(-(3/2)^{l+1}) \le
\mathrm{chiDecaySup}(p)$ used for `C(\tau)` in `NashMoserIteration` (`main.tex` line 968). -/
theorem sum_succ_chi_decay_le (p : ℝ) (n : ℕ) :
    ∑ l ∈ Finset.range n, (l + 2 : ℝ) ^ p * Real.exp (-(3 / 2 : ℝ) ^ (l + 1)) ≤
      chiDecaySup p := by
  let f : ℕ → ℝ := fun m ↦ (m + 1 : ℝ) ^ p * Real.exp (-(3 / 2 : ℝ) ^ m)
  have hf_nn : ∀ m, 0 ≤ f m := fun m ↦ by dsimp [f]; positivity
  have heq : ∑ l ∈ Finset.range n, (l + 2 : ℝ) ^ p * Real.exp (-(3 / 2 : ℝ) ^ (l + 1)) =
      ∑ l ∈ Finset.range n, f (l + 1) :=
    Finset.sum_congr rfl fun l _ ↦ by
      dsimp [f]; rw [show (l : ℝ) + 2 = ((l + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
  rw [heq, chiDecaySup_def]
  calc ∑ l ∈ Finset.range n, f (l + 1)
      ≤ ∑ l ∈ Finset.range n, f (l + 1) + f 0 := le_add_of_nonneg_right (hf_nn 0)
    _ = ∑ m ∈ Finset.range (n + 1), f m := (Finset.sum_range_succ' f n).symm
    _ ≤ ∑' m : ℕ, f m :=
        (summable_chi_decay p).sum_le_tsum (Finset.range (n + 1)) fun m _ ↦ hf_nn m

/-- Summability of $\sum_{n=0}^\infty N_n^p \exp(-(3 / 2)^{n+1})$ for all
$N_0, p \in \mathbb{R}$. -/
theorem summable_galerkin_chi_decay (N₀ p : ℝ) :
    Summable fun n : ℕ ↦ galerkinScale N₀ n ^ p * Real.exp (-(3 / 2 : ℝ) ^ (n + 1)) := by
  by_cases hN₀ : N₀ = 0
  · subst hN₀
    have heq : (fun n : ℕ ↦ galerkinScale 0 n ^ p * Real.exp (-(3 / 2 : ℝ) ^ (n + 1))) =
        fun n : ℕ ↦ (0 : ℝ) ^ p * ((n + 1 : ℝ) ^ (0 : ℝ) *
          Real.exp (-(3 / 2 : ℝ) ^ (n + 1))) := by
      ext n; simp [galerkinScale_def]
    rw [heq]
    have hshift : Summable fun n : ℕ ↦
        (n + 1 : ℝ) ^ (0 : ℝ) * Real.exp (-(3 / 2 : ℝ) ^ (n + 1)) := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
        (summable_nat_add_iff (f := fun m : ℕ ↦
          (m + 1 : ℝ) ^ (0 : ℝ) * Real.exp (-(3 / 2 : ℝ) ^ m)) 1).mpr (summable_chi_decay 0)
    exact hshift.mul_left ((0 : ℝ) ^ p)
  · let B : ℝ := (2 : ℝ) ^ Nat.ceil (max p 0)
    have hB_pos : 0 < B := pow_pos zero_lt_two _
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 3 / 2)
    have hqK_pos : 0 < (3 / 2 : ℝ) ^ K := pow_pos (by norm_num) K
    let C : ℝ := |N₀| ^ p * (Nat.factorial K : ℝ)
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (div_nonneg hB_pos.le hqK_pos.le)
        ((div_lt_one hqK_pos).mpr hK)).mul_left C) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    have hpow_le : |galerkinScale N₀ n ^ p| ≤ |N₀| ^ p * B ^ n := by
      refine (abs_rpow_le_abs_rpow _ p).trans ?_
      rw [galerkinScale_def, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n),
        Real.mul_rpow (abs_nonneg N₀) (pow_nonneg zero_le_two n)]
      exact mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (le_max_left p 0)).trans
          (rpow_two_pow_max_le p n)) (Real.rpow_nonneg (abs_nonneg N₀) p)
    have hexp_le : Real.exp (-(3 / 2 : ℝ) ^ (n + 1)) ≤
        (Nat.factorial K : ℝ) / ((3 / 2 : ℝ) ^ K) ^ n := by
      refine (exp_neg_le_factorial_div_pow (pow_pos (by norm_num) (n + 1)) K).trans ?_
      refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hqK_pos n) ?_
      calc ((3 / 2 : ℝ) ^ K) ^ n = ((3 / 2 : ℝ) ^ n) ^ K := by
            rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ ((3 / 2 : ℝ) ^ (n + 1)) ^ K :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)) K
    calc |galerkinScale N₀ n ^ p| * Real.exp (-(3 / 2 : ℝ) ^ (n + 1))
        ≤ (|N₀| ^ p * B ^ n) * ((Nat.factorial K : ℝ) / ((3 / 2 : ℝ) ^ K) ^ n) :=
          mul_le_mul hpow_le hexp_le (Real.exp_nonneg _) (by positivity)
      _ = C * (B / (3 / 2 : ℝ) ^ K) ^ n := by dsimp only [C]; rw [div_pow]; ring

/-- Series bound $\sum_{n=0}^\infty N_n^p \exp(-(3 / 2)^{n+1})$. -/
noncomputable def galerkinChiDecaySup (N₀ p : ℝ) : ℝ :=
  ∑' n : ℕ, galerkinScale N₀ n ^ p * Real.exp (-(3 / 2 : ℝ) ^ (n + 1))

lemma galerkinChiDecaySup_def (N₀ p : ℝ) :
    galerkinChiDecaySup N₀ p =
      ∑' n : ℕ, galerkinScale N₀ n ^ p * Real.exp (-(3 / 2 : ℝ) ^ (n + 1)) := by rfl

theorem galerkinChiDecaySup_pos {N₀ : ℝ} (hN₀ : 0 < N₀) (p : ℝ) :
    0 < galerkinChiDecaySup N₀ p := by
  rw [galerkinChiDecaySup_def]
  exact (summable_galerkin_chi_decay N₀ p).tsum_pos
    (fun n ↦ mul_nonneg (Real.rpow_nonneg (galerkinScale_pos_of_pos hN₀ n).le p)
      (Real.exp_nonneg _))
    0 (mul_pos (Real.rpow_pos_of_pos (galerkinScale_pos_of_pos hN₀ 0) p) (Real.exp_pos _))

lemma le_galerkinChiDecaySup {N₀ : ℝ} (hN₀ : 0 ≤ N₀) (p : ℝ) (n : ℕ) :
    galerkinScale N₀ n ^ p * Real.exp (-(3 / 2 : ℝ) ^ (n + 1)) ≤
      galerkinChiDecaySup N₀ p := by
  rw [galerkinChiDecaySup_def]
  exact (summable_galerkin_chi_decay N₀ p).le_tsum n fun m _ ↦
    mul_nonneg (Real.rpow_nonneg
      (by rw [galerkinScale_def]; exact mul_nonneg hN₀ (by positivity)) p) (Real.exp_nonneg _)

lemma galerkinScale_succ_pow_mul_exp_chi_le {N₀ : ℝ} (hN₀ : 0 ≤ N₀) (k n : ℕ) :
    galerkinScale N₀ (n + 1) ^ k * Real.exp (-(3 / 2 : ℝ) ^ (n + 1)) ≤
      (2 : ℝ) ^ k * galerkinChiDecaySup N₀ (k : ℝ) := by
  rw [galerkinScale_succ, mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa [Real.rpow_natCast] using le_galerkinChiDecaySup hN₀ (k : ℝ) n

/-- Geometric domination for the Baldi–Berti strip-decay factor: for any $\rho_0 > 0$,
$N_0 \ge 1$, $c > 0$, and $p \in \mathbb{R}$, there exist $C > 0$ and $r \in [0, 1)$ such that
$N_n^p \exp(-c \theta N_0 2^n / (n + 1)^2) \le C r^n$ for all $n \in \mathbb{N}$. -/
theorem superExpDecay_le_geom {ρ₀ N₀ c p : ℝ} (hρ₀ : 0 < ρ₀) (hN₀ : 1 ≤ N₀) (hc : 0 < c) :
    ∃ (C r : ℝ), 0 < C ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ n : ℕ,
        galerkinScale N₀ n ^ p *
            Real.exp (-c * stripStepConst ρ₀ * N₀ * (2 : ℝ) ^ n / ((n + 1 : ℝ) ^ 2)) ≤
          C * r ^ n := by
  let B : ℝ := (2 : ℝ) ^ Nat.ceil (max p 0)
  have hB_pos : 0 < B := pow_pos zero_lt_two _
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 3 / 2)
  have hqK_pos : 0 < (3 / 2 : ℝ) ^ K := pow_pos (by norm_num) K
  have hθ := stripStepConst_pos hρ₀
  let a : ℝ := c * stripStepConst ρ₀ * N₀ / 10
  have ha_pos : 0 < a := div_pos (mul_pos (mul_pos hc hθ) (zero_lt_one.trans_le hN₀)) (by norm_num)
  let C : ℝ := N₀ ^ (max p 0) * (Nat.factorial K : ℝ) / a ^ K
  have hC_pos : 0 < C :=
    div_pos (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hN₀) _)
      (Nat.cast_pos.mpr (Nat.factorial_pos K))) (pow_pos ha_pos K)
  refine ⟨C, B / (3 / 2 : ℝ) ^ K, hC_pos, div_nonneg hB_pos.le hqK_pos.le,
    (div_lt_one hqK_pos).mpr hK, fun n ↦ ?_⟩
  let x : ℝ := a * (3 / 2 : ℝ) ^ n
  have hx_pos : 0 < x := mul_pos ha_pos (pow_pos (by positivity) n)
  have hx_le : x ≤ c * stripStepConst ρ₀ * N₀ * (2 : ℝ) ^ n / ((n + 1 : ℝ) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left (three_halves_pow_div_ten_le_two_pow_div_succ_sq n)
      (mul_nonneg (mul_nonneg hc.le hθ.le) (zero_le_one.trans hN₀))
    calc x = c * stripStepConst ρ₀ * N₀ * (((3 / 2 : ℝ) ^ n) / 10) := by dsimp [x, a]; ring
      _ ≤ c * stripStepConst ρ₀ * N₀ * ((2 : ℝ) ^ n / ((n + 1 : ℝ) ^ 2)) := hmul
      _ = _ := by ring
  have hexp : Real.exp (-c * stripStepConst ρ₀ * N₀ * (2 : ℝ) ^ n / ((n + 1 : ℝ) ^ 2)) ≤
      (Nat.factorial K : ℝ) / (a ^ K * ((3 / 2 : ℝ) ^ K) ^ n) := by
    rw [show -c * stripStepConst ρ₀ * N₀ * (2 : ℝ) ^ n / ((n + 1 : ℝ) ^ 2) =
      -(c * stripStepConst ρ₀ * N₀ * (2 : ℝ) ^ n / ((n + 1 : ℝ) ^ 2)) by ring]
    refine (Real.exp_le_exp.mpr (neg_le_neg hx_le)).trans
      ((exp_neg_le_factorial_div_pow hx_pos K).trans_eq ?_)
    dsimp only [x]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n K]
  have hNp : galerkinScale N₀ n ^ p ≤ N₀ ^ (max p 0) * B ^ n := by
    refine (Real.rpow_le_rpow_of_exponent_le (one_le_galerkinScale hN₀ n) (le_max_left p 0)).trans
      ?_
    rw [galerkinScale_def, Real.mul_rpow (zero_le_one.trans hN₀) (pow_nonneg zero_le_two n)]
    exact mul_le_mul_of_nonneg_left (rpow_two_pow_max_le p n)
      (Real.rpow_nonneg (zero_le_one.trans hN₀) _)
  calc galerkinScale N₀ n ^ p *
          Real.exp (-c * stripStepConst ρ₀ * N₀ * (2 : ℝ) ^ n / ((n + 1 : ℝ) ^ 2))
      ≤ (N₀ ^ (max p 0) * B ^ n) * ((Nat.factorial K : ℝ) / (a ^ K * ((3 / 2 : ℝ) ^ K) ^ n)) :=
        mul_le_mul hNp hexp (Real.exp_nonneg _)
          (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hN₀) _) (pow_nonneg hB_pos.le n))
    _ = C * (B / (3 / 2 : ℝ) ^ K) ^ n := by dsimp only [C]; rw [div_pow]; ring

theorem exp_neg_strip_le_geom {ρ₀ N₀ c : ℝ} (hρ₀ : 0 < ρ₀) (hN₀ : 1 ≤ N₀) (hc : 0 < c) :
    ∃ (C r : ℝ), 0 < C ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ n : ℕ,
        Real.exp (-c * stripStepConst ρ₀ * N₀ * (2 : ℝ) ^ n / ((n + 1 : ℝ) ^ 2)) ≤ C * r ^ n := by
  simpa using superExpDecay_le_geom (p := 0) hρ₀ hN₀ hc

theorem summable_superExpDecay {ρ₀ N₀ c p : ℝ} (hρ₀ : 0 < ρ₀) (hN₀ : 1 ≤ N₀) (hc : 0 < c) :
    Summable fun n : ℕ ↦
      galerkinScale N₀ n ^ p *
        Real.exp (-c * stripStepConst ρ₀ * N₀ * (2 : ℝ) ^ n / ((n + 1 : ℝ) ^ 2)) := by
  obtain ⟨C, r, _, hr0, hr1, hbound⟩ := superExpDecay_le_geom (p := p) hρ₀ hN₀ hc
  exact Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (Real.rpow_nonneg (galerkinScale_pos hN₀ n).le p) (Real.exp_nonneg _))
    hbound ((summable_geometric_of_lt_one hr0 hr1).mul_left C)

/-- Explicit base-scale cutoff $N_0 \ge \mathrm{initBaseCutoff}$ ensuring that
$N_n^{12} \exp(-\frac{1}{2} \frac{\theta}{(n+1)^2} N_n) \le 1$ and
$\frac{1}{2} \frac{\theta}{(n+1)^2} N_n \ge (3/2)^{n+1}$ hold for all $n \in \mathbb{N}$
(`main.tex` line 935). -/
noncomputable def initBaseCutoff (_ν _d : ℕ) (ρ₀ _s _lam _mu _α : ℝ) : ℝ :=
  max 1 (max (30 / stripStepConst ρ₀)
    ((Nat.factorial 21 : ℝ) * (20 / stripStepConst ρ₀) ^ 21))

lemma initBaseCutoff_def (ν d : ℕ) (ρ₀ s lam mu α : ℝ) :
    initBaseCutoff ν d ρ₀ s lam mu α =
      max 1 (max (30 / stripStepConst ρ₀)
        ((Nat.factorial 21 : ℝ) * (20 / stripStepConst ρ₀) ^ 21)) := by rfl

theorem one_le_initBaseCutoff (ν d : ℕ) (ρ₀ s lam mu α : ℝ) :
    1 ≤ initBaseCutoff ν d ρ₀ s lam mu α :=
  le_max_left _ _

/-- Exponential domination of the $(3 / 2)^{n+1}$ rate by half of the Baldi–Berti strip step
for all $n \in \mathbb{N}$ once $N_0 \ge \mathrm{initBaseCutoff}$. -/
theorem three_halves_pow_succ_le_half_strip_mul_galerkinScale {ν d : ℕ}
    {ρ₀ s lam mu α N₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hN₀ : initBaseCutoff ν d ρ₀ s lam mu α ≤ N₀) (n : ℕ) :
    (3 / 2 : ℝ) ^ (n + 1) ≤
      (1 / 2 : ℝ) * (stripStepConst ρ₀ / ((n + 1 : ℝ) ^ 2)) * galerkinScale N₀ n := by
  have hθ := stripStepConst_pos hρ₀
  have h30_le : 30 / stripStepConst ρ₀ ≤ N₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hN₀)
  have h30 : 30 ≤ stripStepConst ρ₀ * N₀ := by rwa [div_le_iff₀' hθ] at h30_le
  have hN₀_pos := zero_lt_one.trans_le ((one_le_initBaseCutoff ν d ρ₀ s lam mu α).trans hN₀)
  have hmul := mul_le_mul_of_nonneg_left (three_halves_pow_div_ten_le_two_pow_div_succ_sq n)
    (by positivity : 0 ≤ (1 / 2 : ℝ) * stripStepConst ρ₀ * N₀)
  calc (3 / 2 : ℝ) ^ (n + 1) = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ n := by rw [pow_succ']
    _ ≤ (stripStepConst ρ₀ * N₀ / 20) * (3 / 2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ((1 / 2 : ℝ) * stripStepConst ρ₀ * N₀) * ((3 / 2 : ℝ) ^ n / 10) := by ring
    _ ≤ ((1 / 2 : ℝ) * stripStepConst ρ₀ * N₀) * ((2 : ℝ) ^ n / ((n + 1 : ℝ) ^ 2)) := hmul
    _ = (1 / 2 : ℝ) * (stripStepConst ρ₀ / ((n + 1 : ℝ) ^ 2)) * galerkinScale N₀ n := by
        rw [galerkinScale_def]; ring

/-- Uniform absorption of $N_n^{12}$ against half of the Baldi–Berti strip decay for all
$n \in \mathbb{N}$ once $N_0 \ge \mathrm{initBaseCutoff}$. -/
theorem galerkinScale_pow_twelve_mul_exp_half_le_one {ν d : ℕ}
    {ρ₀ s lam mu α N₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hN₀ : initBaseCutoff ν d ρ₀ s lam mu α ≤ N₀) (n : ℕ) :
    galerkinScale N₀ n ^ 12 *
        Real.exp (-(1 / 2 : ℝ) * (stripStepConst ρ₀ / ((n + 1 : ℝ) ^ 2)) * galerkinScale N₀ n) ≤
      1 := by
  have h1 : 1 ≤ N₀ := (one_le_initBaseCutoff ν d ρ₀ s lam mu α).trans hN₀
  have hθ := stripStepConst_pos hρ₀
  have hfact_le : (Nat.factorial 21 : ℝ) * (20 / stripStepConst ρ₀) ^ 21 ≤ N₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hN₀)
  let x : ℝ := (1 / 2 : ℝ) * (stripStepConst ρ₀ / ((n + 1 : ℝ) ^ 2)) * galerkinScale N₀ n
  have hx_pos : 0 < x := (by positivity : (0 : ℝ) < (3 / 2 : ℝ) ^ (n + 1)).trans_le
    (three_halves_pow_succ_le_half_strip_mul_galerkinScale hρ₀ hN₀ n)
  have hx_lower : (stripStepConst ρ₀ * N₀ / 20) * (3 / 2 : ℝ) ^ n ≤ x := by
    have hmul := mul_le_mul_of_nonneg_left (three_halves_pow_div_ten_le_two_pow_div_succ_sq n)
      (by positivity : 0 ≤ (1 / 2 : ℝ) * stripStepConst ρ₀ * N₀)
    calc (stripStepConst ρ₀ * N₀ / 20) * (3 / 2 : ℝ) ^ n
        = ((1 / 2 : ℝ) * stripStepConst ρ₀ * N₀) * ((3 / 2 : ℝ) ^ n / 10) := by ring
      _ ≤ ((1 / 2 : ℝ) * stripStepConst ρ₀ * N₀) * ((2 : ℝ) ^ n / ((n + 1 : ℝ) ^ 2)) := hmul
      _ = x := by dsimp [x]; rw [galerkinScale_def]; ring
  have hpow21 : (Nat.factorial 21 : ℝ) * galerkinScale N₀ n ^ 12 ≤ x ^ 21 := by
    have h2_32 : ((2 : ℝ) ^ n) ^ 12 ≤ ((3 / 2 : ℝ) ^ n) ^ 21 := by
      calc ((2 : ℝ) ^ n) ^ 12 = ((2 : ℝ) ^ 12) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ ((3 / 2 : ℝ) ^ 21) ^ n := pow_le_pow_left₀ (by positivity) (by norm_num) n
        _ = ((3 / 2 : ℝ) ^ n) ^ 21 := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hN₀_9 : N₀ ≤ N₀ ^ 9 := by have h8 : (1 : ℝ) ≤ N₀ ^ 8 := one_le_pow₀ h1; nlinarith
    have hN₀_21 : (Nat.factorial 21 : ℝ) * N₀ ^ 12 ≤ (stripStepConst ρ₀ / 20) ^ 21 * N₀ ^ 21 := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hfact_le.trans hN₀_9)
          (by positivity : 0 ≤ (stripStepConst ρ₀ / 20) ^ 21))
        (pow_nonneg (zero_le_one.trans h1) 12)
      have hcancel : (stripStepConst ρ₀ / 20) ^ 21 *
          ((Nat.factorial 21 : ℝ) * (20 / stripStepConst ρ₀) ^ 21) =
          (Nat.factorial 21 : ℝ) := by field_simp [hθ.ne']
      calc (Nat.factorial 21 : ℝ) * N₀ ^ 12
          = ((stripStepConst ρ₀ / 20) ^ 21 *
              ((Nat.factorial 21 : ℝ) * (20 / stripStepConst ρ₀) ^ 21)) * N₀ ^ 12 := by
            rw [hcancel]
        _ ≤ ((stripStepConst ρ₀ / 20) ^ 21 * N₀ ^ 9) * N₀ ^ 12 := hmul
        _ = (stripStepConst ρ₀ / 20) ^ 21 * N₀ ^ 21 := by ring
    calc (Nat.factorial 21 : ℝ) * galerkinScale N₀ n ^ 12
        = ((Nat.factorial 21 : ℝ) * N₀ ^ 12) * ((2 : ℝ) ^ n) ^ 12 := by
          rw [galerkinScale_def, mul_pow]; ring
      _ ≤ ((stripStepConst ρ₀ / 20) ^ 21 * N₀ ^ 21) * ((3 / 2 : ℝ) ^ n) ^ 21 :=
          mul_le_mul hN₀_21 h2_32 (by positivity) (by positivity)
      _ = ((stripStepConst ρ₀ * N₀ / 20) * (3 / 2 : ℝ) ^ n) ^ 21 := by ring
      _ ≤ x ^ 21 := pow_le_pow_left₀ (by positivity) hx_lower 21
  rw [show -(1 / 2 : ℝ) * (stripStepConst ρ₀ / ((n + 1 : ℝ) ^ 2)) * galerkinScale N₀ n = -x by
    dsimp [x]; ring]
  calc galerkinScale N₀ n ^ 12 * Real.exp (-x)
      ≤ galerkinScale N₀ n ^ 12 * ((Nat.factorial 21 : ℝ) / x ^ 21) :=
        mul_le_mul_of_nonneg_left (exp_neg_le_factorial_div_pow hx_pos 21) (by positivity)
    _ = ((Nat.factorial 21 : ℝ) * galerkinScale N₀ n ^ 12) / x ^ 21 := by ring
    _ ≤ x ^ 21 / x ^ 21 := div_le_div_of_nonneg_right hpow21 (pow_pos hx_pos 21).le
    _ = 1 := div_self (pow_pos hx_pos 21).ne'

/-- Combined absorption helper for `NashMoserIteration` (`\eqref{eta_n+1}`, line 938):
$N_n^{12} \exp(-(\theta / (n+1)^2) N_n) \le \exp(-(3/2)^{n+1})$ for all $n \in \mathbb{N}$
when $N_0 \ge \mathrm{initBaseCutoff}$. -/
theorem galerkinScale_pow_twelve_mul_exp_strip_le {ν d : ℕ}
    {ρ₀ s lam mu α N₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hN₀ : initBaseCutoff ν d ρ₀ s lam mu α ≤ N₀) (n : ℕ) :
    galerkinScale N₀ n ^ 12 *
        Real.exp (-(stripStepConst ρ₀ / ((n + 1 : ℝ) ^ 2)) * galerkinScale N₀ n) ≤
      Real.exp (-(3 / 2 : ℝ) ^ (n + 1)) := by
  let x : ℝ := (1 / 2 : ℝ) * (stripStepConst ρ₀ / ((n + 1 : ℝ) ^ 2)) * galerkinScale N₀ n
  have hsplit : Real.exp (-(stripStepConst ρ₀ / ((n + 1 : ℝ) ^ 2)) * galerkinScale N₀ n) =
      Real.exp (-x) * Real.exp (-x) := by rw [← Real.exp_add]; congr 1; dsimp [x]; ring
  have h1 : galerkinScale N₀ n ^ 12 * Real.exp (-x) ≤ 1 := by
    simpa [x] using galerkinScale_pow_twelve_mul_exp_half_le_one hρ₀ hN₀ n
  have h2 := Real.exp_le_exp.mpr
    (neg_le_neg (three_halves_pow_succ_le_half_strip_mul_galerkinScale hρ₀ hN₀ n))
  rw [hsplit, ← mul_assoc]
  exact (mul_le_mul h1 h2 (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Strip-difference form of the absorption bound for `NashMoserIteration`:
$N_n^{12} \exp(-(\rho_n - \rho_{n+1}) N_n) \le N_0^{12} \exp(-(3/2)^{n+1})$. -/
theorem galerkinScale_pow_twelve_mul_exp_strip_sub_le {ν d : ℕ}
    {ρ₀ s lam mu α N₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hN₀ : initBaseCutoff ν d ρ₀ s lam mu α ≤ N₀) (n : ℕ) :
    galerkinScale N₀ n ^ 12 *
        Real.exp (-(analyticStripSeq ρ₀ n - analyticStripSeq ρ₀ (n + 1)) *
          galerkinScale N₀ n) ≤
      N₀ ^ 12 * Real.exp (-(3 / 2 : ℝ) ^ (n + 1)) := by
  rw [analyticStripSeq_sub_succ]
  have h1 : (1 : ℝ) ≤ N₀ ^ 12 := one_le_pow₀ ((one_le_initBaseCutoff ν d ρ₀ s lam mu α).trans hN₀)
  refine (galerkinScale_pow_twelve_mul_exp_strip_le hρ₀ hN₀ n).trans ?_
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)

end SuperExponentialDecay

/-! ### Part 3 — Galerkin-projected PDE residual and Step 1 (Initialization) -/

section InitializationStep

/-- Galerkin-projected beam PDE residual
$\mathcal{P}_N \mathcal{F}(\varepsilon, \omega, v) =
\mathcal{L}_{\varepsilon,\omega} v + \varepsilon^{2p} \alpha \mathcal{P}_N F(v) -
\varepsilon^{2-p} \mathcal{P}_N f \in H_N(\rho, s)$ (`\eqref{t-equation}`, line 760). -/
noncomputable def galerkinBeamResidual {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (f : BeamZeroMeanSpace ν d ρ s) (N : ℝ)
    (v : galerkinSubspace ν d ρ s N) : galerkinSubspace ν d ρ s N :=
  constBeamOpSubspace lam mu ε ω N v +
    (ε ^ (2 * p) * α) •
      galerkinProjSubspace ν d ρ s N
        (beamNonlin hρ hs lam ω (galerkinUpgradeSubspace ν d ρ s 4 N (by norm_num) v)) -
    (ε ^ (2 - p)) • galerkinProjSubspace ν d ρ s N f

lemma galerkinBeamResidual_def {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (f : BeamZeroMeanSpace ν d ρ s) (N : ℝ)
    (v : galerkinSubspace ν d ρ s N) :
    galerkinBeamResidual hρ hs lam mu α p ε ω f N v =
      constBeamOpSubspace lam mu ε ω N v +
        (ε ^ (2 * p) * α) •
          galerkinProjSubspace ν d ρ s N
            (beamNonlin hρ hs lam ω (galerkinUpgradeSubspace ν d ρ s 4 N (by norm_num) v)) -
        (ε ^ (2 - p)) • galerkinProjSubspace ν d ρ s N f := by rfl

@[simp, grind =]
lemma coe_galerkinBeamResidual {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (f : BeamZeroMeanSpace ν d ρ s)
    (N : ℝ) (v : galerkinSubspace ν d ρ s N) :
    (galerkinBeamResidual hρ hs lam mu α p ε ω f N v : BeamZeroMeanSpace ν d ρ s) =
      constBeamOp lam mu ε ω (galerkinUpgrade (ρ' := ρ) (s' := s + 4) v.1 v.2) +
        (ε ^ (2 * p) * α) •
          galerkinProj ν d ρ s N
            (beamNonlin hρ hs lam ω (galerkinUpgrade (ρ' := ρ) (s' := s + 4) v.1 v.2)) -
        (ε ^ (2 - p)) • galerkinProj ν d ρ s N f := by
  simp [galerkinBeamResidual_def]

theorem coe_galerkinBeamResidual_eq_galerkinProj_beamNonlinearOp {ν d : ℕ} {ρ s : ℝ}
    (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (f : BeamZeroMeanSpace ν d ρ s) (N : ℝ)
    (v : galerkinSubspace ν d ρ s N) :
    (galerkinBeamResidual hρ hs lam mu α p ε ω f N v : BeamZeroMeanSpace ν d ρ s) =
      galerkinProj ν d ρ s N
        (beamNonlinearOp hρ hs lam mu α p ε ω f
          (galerkinUpgrade (ρ' := ρ) (s' := s + 4) v.1 v.2)) := by
  rw [coe_galerkinBeamResidual, beamNonlinearOp_def, map_sub, map_add, map_smul, map_smul]
  have hconst :
      galerkinProj ν d ρ s N
          (constBeamOp lam mu ε ω (galerkinUpgrade (ρ' := ρ) (s' := s + 4) v.1 v.2)) =
        constBeamOp lam mu ε ω (galerkinUpgrade (ρ' := ρ) (s' := s + 4) v.1 v.2) := by
    refine galerkinProj_eq_self_of_isGalerkinSupported ?_
    have hv_supp : IsGalerkinSupported N v.1 := mem_galerkinSubspace_iff.mp v.2
    have hup : IsGalerkinSupported N (galerkinUpgrade (ρ' := ρ) (s' := s + 4) v.1 v.2) :=
      fun k j hgt ↦ (coeff_galerkinUpgrade v.1 hv_supp (k, j)).symm ▸ hv_supp k j hgt
    exact hup.constBeamOp lam mu ε ω
  rw [hconst]

/-- Initialization constant $\bar\Theta = (K_0 + 2 K_1)(\tilde{C}(s) + \|f\|_{\rho_0, s})$
with $K_0 = K_0(\lambda,\mu)$, $K_1 = 2 K_0(\lambda,\mu)$, and
$\tilde{C}(s) = \alpha C_{\mathrm{nl}}(\nu, d, s, \lambda)$ (`main.tex` line 773). -/
noncomputable def initRadiusConst {ν d : ℕ} {ρ₀ s : ℝ} (lam mu α : ℝ)
    (f : BeamZeroMeanSpace ν d ρ₀ s) : ℝ :=
  5 * beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam + ‖f‖)

lemma initRadiusConst_def {ν d : ℕ} {ρ₀ s : ℝ} (lam mu α : ℝ)
    (f : BeamZeroMeanSpace ν d ρ₀ s) :
    initRadiusConst lam mu α f =
      5 * beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam + ‖f‖) := by rfl

theorem initRadiusConst_pos {ν d : ℕ} {ρ₀ s lam mu α : ℝ} (hs : (ν : ℝ) / 2 < s)
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α) (f : BeamZeroMeanSpace ν d ρ₀ s) :
    0 < initRadiusConst lam mu α f := by
  rw [initRadiusConst_def]
  exact mul_pos (mul_pos (by norm_num) (beamDiagInvConst_pos hlam hmu))
    (add_pos_of_pos_of_nonneg (mul_pos hα (beamNonlinConst_pos d hs lam)) (norm_nonneg f))

lemma beamDiagInvConst_mul_le_initRadiusConst {ν d : ℕ} {ρ₀ s lam mu α : ℝ}
    (hs : (ν : ℝ) / 2 < s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    (f : BeamZeroMeanSpace ν d ρ₀ s) :
    beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam + ‖f‖) ≤
      initRadiusConst lam mu α f := by
  rw [initRadiusConst_def]
  nlinarith [(beamDiagInvConst_pos hlam hmu).le,
    add_nonneg (mul_nonneg hα.le (beamNonlinConst_pos d hs lam).le) (norm_nonneg f)]

lemma two_mul_beamDiagInvConst_mul_le_half_initRadiusConst {ν d : ℕ} {ρ₀ s lam mu α : ℝ}
    (hs : (ν : ℝ) / 2 < s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    (f : BeamZeroMeanSpace ν d ρ₀ s) :
    2 * beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam + ‖f‖) ≤
      (1 / 2 : ℝ) * initRadiusConst lam mu α f := by
  rw [initRadiusConst_def]
  nlinarith [(beamDiagInvConst_pos hlam hmu).le,
    add_nonneg (mul_nonneg hα.le (beamNonlinConst_pos d hs lam).le) (norm_nonneg f)]

lemma four_mul_beamDiagInvConst_mul_le_initRadiusConst {ν d : ℕ} {ρ₀ s lam mu α : ℝ}
    (hs : (ν : ℝ) / 2 < s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    (f : BeamZeroMeanSpace ν d ρ₀ s) :
    4 * beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam) ≤
      initRadiusConst lam mu α f := by
  rw [initRadiusConst_def]
  nlinarith [(beamDiagInvConst_pos hlam hmu).le,
    mul_nonneg hα.le (beamNonlinConst_pos d hs lam).le, norm_nonneg f]

/-- Initial contraction ball radius $\eta_0 = \delta^{\min\{2p-1, 1-p\}} \bar\Theta N_0^{12}$
(`main.tex` line 796). -/
noncomputable def initBallRadius {ν d : ℕ} {ρ₀ s : ℝ} (lam mu α p δ N₀ : ℝ)
    (f : BeamZeroMeanSpace ν d ρ₀ s) : ℝ :=
  δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 12

lemma initBallRadius_def {ν d : ℕ} {ρ₀ s : ℝ} (lam mu α p δ N₀ : ℝ)
    (f : BeamZeroMeanSpace ν d ρ₀ s) :
    initBallRadius lam mu α p δ N₀ f =
      δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 12 := by rfl

theorem initBallRadius_pos {ν d : ℕ} {ρ₀ s lam mu α p δ N₀ : ℝ} (hs : (ν : ℝ) / 2 < s)
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α) (hδ : 0 < δ) (hN₀ : 1 ≤ N₀)
    (f : BeamZeroMeanSpace ν d ρ₀ s) :
    0 < initBallRadius lam mu α p δ N₀ f := by
  rw [initBallRadius_def]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hδ _) (initRadiusConst_pos hs hlam hmu hα f))
    (pow_pos (zero_lt_one.trans_le hN₀) 12)

/-- Unified smallness threshold constant for Step 1 (initialization). -/
noncomputable def initSmallConst (ν d : ℕ) {ρ₀ s : ℝ} (lam mu α N₀ : ℝ)
    (f : BeamZeroMeanSpace ν d ρ₀ s) : ℝ :=
  max 1 (initRadiusConst lam mu α f * N₀ ^ 16)

lemma initSmallConst_def (ν d : ℕ) {ρ₀ s : ℝ} (lam mu α N₀ : ℝ)
    (f : BeamZeroMeanSpace ν d ρ₀ s) :
    initSmallConst ν d lam mu α N₀ f = max 1 (initRadiusConst lam mu α f * N₀ ^ 16) := by rfl

lemma one_le_initSmallConst (ν d : ℕ) {ρ₀ s : ℝ} (lam mu α N₀ : ℝ)
    (f : BeamZeroMeanSpace ν d ρ₀ s) : 1 ≤ initSmallConst ν d lam mu α N₀ f :=
  le_max_left _ _

/-- Strip-loss Sobolev-gain factor $((\tau + 6)/e)^{\tau + 6} \theta^{-(\tau + 6)}$ for
$\|u_0\|_{\rho_1, s+\tau+6}$ (`main.tex` line 827). -/
noncomputable def initStripGainConst (ρ₀ τ : ℝ) : ℝ :=
  ((τ + 6) / Real.exp 1) ^ (τ + 6) * stripStepConst ρ₀ ^ (-(τ + 6))

lemma initStripGainConst_def (ρ₀ τ : ℝ) :
    initStripGainConst ρ₀ τ =
      ((τ + 6) / Real.exp 1) ^ (τ + 6) * stripStepConst ρ₀ ^ (-(τ + 6)) := by rfl

theorem initStripGainConst_pos {ρ₀ τ : ℝ} (hρ₀ : 0 < ρ₀) (hτ : -6 < τ) :
    0 < initStripGainConst ρ₀ τ := by
  rw [initStripGainConst_def]
  exact mul_pos (Real.rpow_pos_of_pos (div_pos (by linarith) (Real.exp_pos 1)) _)
    (Real.rpow_pos_of_pos (stripStepConst_pos hρ₀) _)

/-- Initialization fixed-point map
$\mathcal{U}_0(v) = \mathcal{L}_{\varepsilon,\omega}|_{H_{N_0}}^{-1}
(-\varepsilon^{2p} \alpha \mathcal{P}_0 F(v) + \varepsilon^{2-p} \mathcal{P}_0 f)$
(`main.tex` lines 783–786). -/
noncomputable def initContractionMap {ν d : ℕ} {ρ₀ s δ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : ε ∈ dampingInterval δ)
    (ω : EuclideanSpace ℝ (Fin ν)) (f : BeamZeroMeanSpace ν d ρ₀ s) (N₀ : ℝ)
    (v : galerkinSubspace ν d ρ₀ s N₀) : galerkinSubspace ν d ρ₀ s N₀ :=
  constBeamInvSubspace lam mu ε ω hlam hmu hδ (hδ1.trans (by norm_num)) hε N₀
    (-((ε ^ (2 * p) * α) •
        galerkinProjSubspace ν d ρ₀ s N₀
          (beamNonlin hρ₀ hs lam ω
            (galerkinUpgradeSubspace ν d ρ₀ s 4 N₀ (by norm_num) v))) +
      (ε ^ (2 - p)) • galerkinProjSubspace ν d ρ₀ s N₀ f)

lemma initContractionMap_def {ν d : ℕ} {ρ₀ s δ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : ε ∈ dampingInterval δ)
    (ω : EuclideanSpace ℝ (Fin ν)) (f : BeamZeroMeanSpace ν d ρ₀ s) (N₀ : ℝ)
    (v : galerkinSubspace ν d ρ₀ s N₀) :
    initContractionMap hρ₀ hs lam mu α p ε hlam hmu hδ hδ1 hε ω f N₀ v =
      constBeamInvSubspace lam mu ε ω hlam hmu hδ (hδ1.trans (by norm_num)) hε N₀
        (-((ε ^ (2 * p) * α) •
            galerkinProjSubspace ν d ρ₀ s N₀
              (beamNonlin hρ₀ hs lam ω
                (galerkinUpgradeSubspace ν d ρ₀ s 4 N₀ (by norm_num) v))) +
          (ε ^ (2 - p)) • galerkinProjSubspace ν d ρ₀ s N₀ f) := by rfl

lemma rpow_two_mul_le_mul {p δ ε : ℝ} (hp : 1 / 2 < p) (hδ : 0 < δ)
    (hε : ε ∈ dampingInterval δ) : ε ^ (2 * p) ≤ δ ^ (2 * p - 1) * δ := by
  have hε_pos := pos_of_mem_dampingInterval hδ hε
  calc ε ^ (2 * p) ≤ δ ^ (2 * p) :=
        Real.rpow_le_rpow hε_pos.le (le_of_mem_dampingInterval hε) (by linarith)
    _ = δ ^ ((2 * p - 1) + 1) := by congr 1; ring
    _ = δ ^ (2 * p - 1) * δ := by rw [Real.rpow_add hδ, Real.rpow_one]

lemma rpow_two_sub_le_mul {p δ ε : ℝ} (hp : p < 1) (hδ : 0 < δ)
    (hε : ε ∈ dampingInterval δ) : ε ^ (2 - p) ≤ δ ^ (1 - p) * δ := by
  have hε_pos := pos_of_mem_dampingInterval hδ hε
  calc ε ^ (2 - p) ≤ δ ^ (2 - p) :=
        Real.rpow_le_rpow hε_pos.le (le_of_mem_dampingInterval hε) (by linarith)
    _ = δ ^ ((1 - p) + 1) := by congr 1; ring
    _ = δ ^ (1 - p) * δ := by rw [Real.rpow_add hδ, Real.rpow_one]

lemma norm_galerkinUpgradeSubspace_four_le {ν d : ℕ} {ρ s N : ℝ} (hN : 1 ≤ N)
    (v : galerkinSubspace ν d ρ s N) :
    ‖galerkinUpgradeSubspace ν d ρ s 4 N (by norm_num) v‖ ≤ N ^ 4 * ‖v‖ := by
  rw [galerkinUpgradeSubspace_apply]
  have h0 := norm_galerkinUpgrade_le (ν := ν) (d := d) (ρ := ρ) (s := s) (ρ_add := 0)
    (s_add := 4) le_rfl (by norm_num) hN v.1 (mem_galerkinSubspace_iff.mp v.2)
  have heq : galerkinUpgrade (ρ' := ρ) (s' := s + 4) v.1 v.2 =
      inclusionZeroMean (add_zero ρ).ge le_rfl
        (galerkinUpgrade (ρ' := ρ + 0) (s' := s + 4) v.1 (mem_galerkinSubspace_iff.mp v.2)) := by
    ext p; rfl
  rw [heq]; refine (norm_inclusionZeroMean_le _ _ _).trans (h0.trans_eq ?_)
  simp [Real.rpow_ofNat]

private lemma init_small_bounds {ν d : ℕ} {ρ₀ s lam mu α p δ N₀ : ℝ}
    (hs : (ν : ℝ) / 2 < s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    (hδ : 0 < δ) (hN₀ : 1 ≤ N₀) (f : BeamZeroMeanSpace ν d ρ₀ s)
    (hinit : δ ^ min (2 * p - 1) (1 - p) * initSmallConst ν d lam mu α N₀ f ≤ 1) :
    initBallRadius lam mu α p δ N₀ f ≤ 1 ∧
      δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 16 ≤ 1 := by
  have hΘ₀ := (initRadiusConst_pos hs hlam hmu hα f).le
  have hδm := Real.rpow_nonneg hδ.le (min (2 * p - 1) (1 - p))
  have h16 : δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 16 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hδm).trans_eq' (by ring) |>.trans hinit
  have h12 : initBallRadius lam mu α p δ N₀ f ≤ 1 := by
    rw [initBallRadius_def]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN₀ (by decide))
      (mul_nonneg hδm hΘ₀)).trans h16
  exact ⟨h12, h16⟩

/-- Self-mapping of $\overline{B}(0, \eta_0) \subset H_{N_0}$ under $\mathcal{U}_0$
(`main.tex` lines 800–806). -/
theorem mapsTo_initContractionMap {ν d : ℕ} {ρ₀ s lam mu α p δ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hs : (ν : ℝ) / 2 < s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ε : ℝ)
    (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (f : BeamZeroMeanSpace ν d ρ₀ s) {N₀ : ℝ} (hN₀ : 1 ≤ N₀)
    (hinit : δ ^ min (2 * p - 1) (1 - p) * initSmallConst ν d lam mu α N₀ f ≤ 1) :
    Set.MapsTo (initContractionMap hρ₀ hs lam mu α p ε hlam hmu hδ hδ1 hε ω f N₀)
      (Metric.closedBall 0 (initBallRadius lam mu α p δ N₀ f))
      (Metric.closedBall 0 (initBallRadius lam mu α p δ N₀ f)) := by
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
  obtain ⟨hη1, _⟩ := init_small_bounds hs hlam hmu hα hδ hN₀ f hinit
  let η₀ := initBallRadius lam mu α p δ N₀ f
  have hη₀ : 0 ≤ η₀ := (initBallRadius_pos hs hlam hmu hα hδ hN₀ f).le
  have hη3 : η₀ ^ 3 ≤ 1 := pow_le_one₀ hη₀ hη1
  have hε_pos := pos_of_mem_dampingInterval hδ hε
  have hCnl := (beamNonlinConst_pos d hs lam).le
  have hK₀ := (beamDiagInvConst_pos hlam hmu).le
  have hN₀_nn : 0 ≤ N₀ := zero_le_one.trans hN₀
  have hup : ‖galerkinUpgradeSubspace ν d ρ₀ s 4 N₀ (by norm_num) v‖ ≤ N₀ ^ 4 * η₀ :=
    (norm_galerkinUpgradeSubspace_four_le hN₀ v).trans
      (mul_le_mul_of_nonneg_left hv (pow_nonneg hN₀_nn 4))
  have hFv :
      ‖beamNonlin hρ₀ hs lam ω (galerkinUpgradeSubspace ν d ρ₀ s 4 N₀ (by norm_num) v)‖ ≤
        beamNonlinConst ν d s lam * N₀ ^ 12 * η₀ ^ 3 :=
    (norm_beamNonlin_le hρ₀ hs lam hω _).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hup 3) hCnl).trans_eq
        (by ring))
  have ht1 :
      ‖-((ε ^ (2 * p) * α) •
          galerkinProjSubspace ν d ρ₀ s N₀
            (beamNonlin hρ₀ hs lam ω
              (galerkinUpgradeSubspace ν d ρ₀ s 4 N₀ (by norm_num) v)))‖ ≤
        δ * δ ^ min (2 * p - 1) (1 - p) * (α * beamNonlinConst ν d s lam) * N₀ ^ 12 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hε_pos.le _) hα.le)]
    have hpow := mul_le_mul
      (mul_le_mul_of_nonneg_right (rpow_two_mul_le_mul hp1 hδ hε) hα.le)
      ((norm_galerkinProjSubspace_le ν d ρ₀ s N₀ _).trans hFv) (norm_nonneg _) (by positivity)
    calc ε ^ (2 * p) * α * ‖_‖
        ≤ (δ ^ (2 * p - 1) * δ * α) * (beamNonlinConst ν d s lam * N₀ ^ 12 * η₀ ^ 3) := hpow
      _ = δ * δ ^ (2 * p - 1) * (α * beamNonlinConst ν d s lam) * N₀ ^ 12 * η₀ ^ 3 := by ring
      _ ≤ δ * δ ^ min (2 * p - 1) (1 - p) * (α * beamNonlinConst ν d s lam) * N₀ ^ 12 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (min_le_left _ _)) hδ.le)
            (mul_nonneg hα.le hCnl)) (by positivity)) hη3 (by positivity) (by positivity)
      _ = _ := mul_one _
  have ht2 : ‖(ε ^ (2 - p)) • galerkinProjSubspace ν d ρ₀ s N₀ f‖ ≤
      δ * δ ^ min (2 * p - 1) (1 - p) * ‖f‖ * N₀ ^ 12 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hε_pos.le _)]
    calc ε ^ (2 - p) * ‖galerkinProjSubspace ν d ρ₀ s N₀ f‖
        ≤ (δ ^ (1 - p) * δ) * ‖f‖ :=
          mul_le_mul (rpow_two_sub_le_mul hp2 hδ hε)
            (norm_galerkinProjSubspace_le ν d ρ₀ s N₀ f) (norm_nonneg _) (by positivity)
      _ = δ * δ ^ (1 - p) * ‖f‖ * 1 := by ring
      _ ≤ δ * δ ^ min (2 * p - 1) (1 - p) * ‖f‖ * N₀ ^ 12 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (min_le_right _ _)) hδ.le) (norm_nonneg f))
            (one_le_pow₀ hN₀) zero_le_one (by positivity)
  have harg :
      ‖-((ε ^ (2 * p) * α) •
            galerkinProjSubspace ν d ρ₀ s N₀
              (beamNonlin hρ₀ hs lam ω
                (galerkinUpgradeSubspace ν d ρ₀ s 4 N₀ (by norm_num) v))) +
          (ε ^ (2 - p)) • galerkinProjSubspace ν d ρ₀ s N₀ f‖ ≤
        δ * δ ^ min (2 * p - 1) (1 - p) * (α * beamNonlinConst ν d s lam + ‖f‖) * N₀ ^ 12 :=
    (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  have hδ4 : δ ≤ 4 := hδ1.trans (by norm_num)
  rw [initContractionMap_def]
  calc ‖constBeamInvSubspace lam mu ε ω hlam hmu hδ hδ4 hε N₀ _‖
      ≤ beamDiagInvConst lam mu * δ⁻¹ *
          (δ * δ ^ min (2 * p - 1) (1 - p) * (α * beamNonlinConst ν d s lam + ‖f‖) * N₀ ^ 12) :=
        (norm_constBeamInvSubspace_le lam mu ε ω hlam hmu hδ hδ4 hε N₀ _).trans
          (mul_le_mul_of_nonneg_left harg (by positivity))
    _ = (δ * δ⁻¹) * (δ ^ min (2 * p - 1) (1 - p) *
          (beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam + ‖f‖)) * N₀ ^ 12) := by ring
    _ ≤ δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 12 := by
        rw [mul_inv_cancel₀ hδ.ne', one_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (beamDiagInvConst_mul_le_initRadiusConst hs hlam hmu hα f)
            (Real.rpow_nonneg hδ.le (min (2 * p - 1) (1 - p))))
          (pow_nonneg hN₀_nn 12)
    _ = initBallRadius lam mu α p δ N₀ f := by rw [initBallRadius_def]

/-- Contraction property (`ContractingWith (1 / 2)`) of $\mathcal{U}_0$ on
$\overline{B}(0, \eta_0) \subset H_{N_0}$ (`main.tex` lines 807–822). -/
theorem contractingWith_initContractionMap {ν d : ℕ} {ρ₀ s lam mu α p δ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hs : (ν : ℝ) / 2 < s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ε : ℝ)
    (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (f : BeamZeroMeanSpace ν d ρ₀ s) {N₀ : ℝ} (hN₀ : 1 ≤ N₀)
    (hinit : δ ^ min (2 * p - 1) (1 - p) * initSmallConst ν d lam mu α N₀ f ≤ 1) :
    ContractingWith (1 / 2 : ℝ≥0)
      ((mapsTo_initContractionMap hρ₀ hs hlam hmu hα hp1 hp2 hδ hδ1 ε hε hω f hN₀ hinit).restrict
        _ _ _) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hv₁ hv₂
  rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
  obtain ⟨hη1, _⟩ := init_small_bounds hs hlam hmu hα hδ hN₀ f hinit
  let η₀ := initBallRadius lam mu α p δ N₀ f
  have hη₀ : 0 ≤ η₀ := (initBallRadius_pos hs hlam hmu hα hδ hN₀ f).le
  have hη2 : η₀ ^ 2 ≤ 1 := pow_le_one₀ hη₀ hη1
  have hε_pos := pos_of_mem_dampingInterval hδ hε
  have hCnl := (beamNonlinConst_pos d hs lam).le
  have hK₀ := (beamDiagInvConst_pos hlam hmu).le
  have hN₀_nn : 0 ≤ N₀ := zero_le_one.trans hN₀
  let up := galerkinUpgradeSubspace ν d ρ₀ s 4 N₀ (by norm_num)
  let proj := galerkinProjSubspace ν d ρ₀ s N₀
  let inv := constBeamInvSubspace (d := d) (ρ := ρ₀) (s := s)
    lam mu ε ω hlam hmu hδ (hδ1.trans (by norm_num)) hε N₀
  have hdiff :
      initContractionMap hρ₀ hs lam mu α p ε hlam hmu hδ hδ1 hε ω f N₀ v₁ -
        initContractionMap hρ₀ hs lam mu α p ε hlam hmu hδ hδ1 hε ω f N₀ v₂ =
      inv (-((ε ^ (2 * p) * α) • proj
        (beamNonlin hρ₀ hs lam ω (up v₁) - beamNonlin hρ₀ hs lam ω (up v₂)))) := by
    rw [initContractionMap_def, initContractionMap_def]
    change inv (-((ε ^ (2 * p) * α) • proj (beamNonlin hρ₀ hs lam ω (up v₁))) +
          (ε ^ (2 - p)) • proj f) -
        inv (-((ε ^ (2 * p) * α) • proj (beamNonlin hρ₀ hs lam ω (up v₂))) +
          (ε ^ (2 - p)) • proj f) = _
    rw [← map_sub]; congr 1
    rw [add_sub_add_right_eq_sub, neg_sub_neg, ← neg_sub, ← smul_sub, ← map_sub]
  change ‖initContractionMap hρ₀ hs lam mu α p ε hlam hmu hδ hδ1 hε ω f N₀ v₁ -
    initContractionMap hρ₀ hs lam mu α p ε hlam hmu hδ hδ1 hε ω f N₀ v₂‖ ≤ _
  rw [hdiff]
  have hF_sub :
      ‖beamNonlin hρ₀ hs lam ω (up v₁) - beamNonlin hρ₀ hs lam ω (up v₂)‖ ≤
        2 * beamNonlinConst ν d s lam * N₀ ^ 12 * η₀ ^ 2 * ‖v₁ - v₂‖ := by
    have hu1 := (norm_galerkinUpgradeSubspace_four_le hN₀ v₁).trans
      (mul_le_mul_of_nonneg_left hv₁ (pow_nonneg hN₀_nn 4))
    have hu2 := (norm_galerkinUpgradeSubspace_four_le hN₀ v₂).trans
      (mul_le_mul_of_nonneg_left hv₂ (pow_nonneg hN₀_nn 4))
    have hud : ‖up v₁ - up v₂‖ ≤ N₀ ^ 4 * ‖v₁ - v₂‖ := by
      rw [← map_sub]; exact norm_galerkinUpgradeSubspace_four_le hN₀ (v₁ - v₂)
    have hsq : ‖up v₁‖ ^ 2 + ‖up v₂‖ ^ 2 ≤ 2 * (N₀ ^ 4 * η₀) ^ 2 := by
      nlinarith [norm_nonneg (up v₁), norm_nonneg (up v₂)]
    calc ‖beamNonlin hρ₀ hs lam ω (up v₁) - beamNonlin hρ₀ hs lam ω (up v₂)‖
        ≤ beamNonlinConst ν d s lam * (‖up v₁‖ ^ 2 + ‖up v₂‖ ^ 2) * ‖up v₁ - up v₂‖ :=
          norm_beamNonlin_sub_le hρ₀ hs lam hω (up v₁) (up v₂)
      _ ≤ beamNonlinConst ν d s lam * (2 * (N₀ ^ 4 * η₀) ^ 2) * (N₀ ^ 4 * ‖v₁ - v₂‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq hCnl) hud (norm_nonneg _) (by positivity)
      _ = 2 * beamNonlinConst ν d s lam * N₀ ^ 12 * η₀ ^ 2 * ‖v₁ - v₂‖ := by ring
  have hsmul :
      ‖-((ε ^ (2 * p) * α) •
          proj (beamNonlin hρ₀ hs lam ω (up v₁) - beamNonlin hρ₀ hs lam ω (up v₂)))‖ ≤
        (δ ^ (2 * p - 1) * δ * α) *
          (2 * beamNonlinConst ν d s lam * N₀ ^ 12 * η₀ ^ 2 * ‖v₁ - v₂‖) := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hε_pos.le _) hα.le)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (rpow_two_mul_le_mul hp1 hδ hε) hα.le)
      ((norm_galerkinProjSubspace_le ν d ρ₀ s N₀ _).trans hF_sub) (norm_nonneg _) (by positivity)
  have hinv_le :
      2 * beamDiagInvConst lam mu * α * beamNonlinConst ν d s lam *
          δ ^ (2 * p - 1) * N₀ ^ 12 * η₀ ^ 2 ≤ 1 / 2 := by
    have hΘ_bd := four_mul_beamDiagInvConst_mul_le_initRadiusConst hs hlam hmu hα f
    have hΘ_nn := (initRadiusConst_pos hs hlam hmu hα f).le
    have hδm_nn := Real.rpow_nonneg hδ.le (min (2 * p - 1) (1 - p))
    calc 2 * beamDiagInvConst lam mu * α * beamNonlinConst ν d s lam *
            δ ^ (2 * p - 1) * N₀ ^ 12 * η₀ ^ 2
        = (1 / 2 : ℝ) * (4 * beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam)) *
            δ ^ (2 * p - 1) * N₀ ^ 12 * η₀ ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) * initRadiusConst lam mu α f *
            δ ^ min (2 * p - 1) (1 - p) * N₀ ^ 12 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hΘ_bd (by norm_num))
              (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (min_le_left _ _))
              (Real.rpow_nonneg hδ.le (2 * p - 1)) (mul_nonneg (by norm_num) hΘ_nn))
            (pow_nonneg hN₀_nn 12)) hη2 (sq_nonneg η₀) (by positivity)
      _ = (1 / 2 : ℝ) * initBallRadius lam mu α p δ N₀ f := by rw [initBallRadius_def]; ring
      _ ≤ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hη1 (by norm_num)
      _ = 1 / 2 := mul_one _
  calc ‖inv (-((ε ^ (2 * p) * α) •
          proj (beamNonlin hρ₀ hs lam ω (up v₁) - beamNonlin hρ₀ hs lam ω (up v₂))))‖
      ≤ beamDiagInvConst lam mu * δ⁻¹ *
          ((δ ^ (2 * p - 1) * δ * α) *
            (2 * beamNonlinConst ν d s lam * N₀ ^ 12 * η₀ ^ 2 * ‖v₁ - v₂‖)) :=
        (norm_constBeamInvSubspace_le lam mu ε ω hlam hmu hδ
          (hδ1.trans (by norm_num)) hε N₀ _).trans (mul_le_mul_of_nonneg_left hsmul (by positivity))
    _ = (δ * δ⁻¹) * (2 * beamDiagInvConst lam mu * α * beamNonlinConst ν d s lam *
          δ ^ (2 * p - 1) * N₀ ^ 12 * η₀ ^ 2) * ‖v₁ - v₂‖ := by ring
    _ = _ := by rw [mul_inv_cancel₀ hδ.ne', one_mul]
    _ ≤ (1 / 2 : ℝ) * ‖v₁ - v₂‖ := mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)

/-- **Step 1 of Lemma 4.2** (`main.tex` lines 782–831): existence of the initial Galerkin
solution $v_0 \in H_{N_0}(\rho_0, s)$ solving $(\mathcal{P}_0)$ with
$\|v_0\|_{\rho_0, s} \le \delta^{\min\{2p-1, 1-p\}} \bar\Theta N_0^{12}$,
$\|v_0\|_{\rho_0, s+4} \le \delta^{\min\{2p-1, 1-p\}} \bar\Theta N_0^{16} \le 1$, and
$\|v_0\|_{\rho_1, s+\tau+6} \le 1$ via `norm_galerkinUpgrade_stripLoss_le`. -/
theorem exists_initGalerkinSol {ν d : ℕ} {ρ₀ s lam mu α p τ δ : ℝ} (hρ₀ : 0 < ρ₀)
    (hs : (ν : ℝ) / 2 < s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) (hτ : (ν : ℝ) - 1 < τ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ε : ℝ) (hε : ε ∈ dampingInterval δ)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (f : BeamZeroMeanSpace ν d ρ₀ s) {N₀ : ℝ} (hN₀ : 1 ≤ N₀)
    (hinit : δ ^ min (2 * p - 1) (1 - p) * initSmallConst ν d lam mu α N₀ f ≤ 1)
    (hstrip : δ ^ min (2 * p - 1) (1 - p) *
      (initStripGainConst ρ₀ τ * initRadiusConst lam mu α f * N₀ ^ 12) ≤ 1) :
    ∃ v₀ : galerkinSubspace ν d ρ₀ s N₀,
      galerkinBeamResidual hρ₀.le hs lam mu α p ε ω f N₀ v₀ = 0 ∧
      ‖v₀‖ ≤ δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 12 ∧
      ‖galerkinUpgrade (ρ' := ρ₀) (s' := s + 4) v₀.1 v₀.2‖ ≤
        δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 16 ∧
      ‖galerkinUpgrade (ρ' := ρ₀) (s' := s + 4) v₀.1 v₀.2‖ ≤ 1 ∧
      ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ 1) (s' := s + τ + 6) v₀.1 v₀.2‖ ≤
        initStripGainConst ρ₀ τ *
          (δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 12) ∧
      ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ 1) (s' := s + τ + 6) v₀.1 v₀.2‖ ≤ 1 := by
  have hmaps := mapsTo_initContractionMap hρ₀.le hs hlam hmu hα hp1 hp2 hδ hδ1 ε hε hω f hN₀ hinit
  have hcontr :=
    contractingWith_initContractionMap hρ₀.le hs hlam hmu hα hp1 hp2 hδ hδ1 ε hε hω f hN₀ hinit
  have hcomp : IsComplete (Metric.closedBall (0 : galerkinSubspace ν d ρ₀ s N₀)
      (initBallRadius lam mu α p δ N₀ f)) := Metric.isClosed_closedBall.isComplete
  have hmem0 : (0 : galerkinSubspace ν d ρ₀ s N₀) ∈
      Metric.closedBall 0 (initBallRadius lam mu α p δ N₀ f) :=
    Metric.mem_closedBall_self (initBallRadius_pos hs hlam hmu hα hδ hN₀ f).le
  obtain ⟨v₀, hv₀_mem, hv₀_fix, _⟩ :=
    hcontr.exists_fixedPoint' hcomp hmaps hmem0 (edist_ne_top 0 _)
  rw [Metric.mem_closedBall, dist_zero_right] at hv₀_mem
  have hres : galerkinBeamResidual hρ₀.le hs lam mu α p ε ω f N₀ v₀ = 0 := by
    have happ := congr_arg (constBeamOpSubspace lam mu ε ω N₀) hv₀_fix
    rw [initContractionMap_def, constBeamOpSubspace_constBeamInvSubspace] at happ
    rw [galerkinBeamResidual_def, ← happ]; abel
  obtain ⟨_, hbound4⟩ := init_small_bounds hs hlam hmu hα hδ hN₀ f hinit
  have hv₀_up4 : ‖galerkinUpgrade (ρ' := ρ₀) (s' := s + 4) v₀.1 v₀.2‖ ≤
      δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 16 := by
    calc ‖galerkinUpgrade (ρ' := ρ₀) (s' := s + 4) v₀.1 v₀.2‖
        ≤ N₀ ^ 4 * ‖v₀‖ := by
          simpa [galerkinUpgradeSubspace_apply] using norm_galerkinUpgradeSubspace_four_le hN₀ v₀
      _ ≤ N₀ ^ 4 * (δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 12) :=
          mul_le_mul_of_nonneg_left hv₀_mem (by positivity)
      _ = δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 16 := by ring
  have hν : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg ν
  have hρ₁_lt : analyticStripSeq ρ₀ 1 < ρ₀ := by simpa using analyticStripSeq_succ_lt hρ₀ 0
  have hv₀_strip :
      ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ 1) (s' := s + τ + 6) v₀.1 v₀.2‖ ≤
        initStripGainConst ρ₀ τ *
          (δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 12) := by
    have hloss := norm_galerkinUpgrade_stripLoss_le hρ₁_lt (by linarith : s ≤ s + τ + 6) v₀.2
    rw [show s + τ + 6 - s = τ + 6 by ring, show ρ₀ - analyticStripSeq ρ₀ 1 = stripStepConst ρ₀
      by simp, ← initStripGainConst_def] at hloss
    exact hloss.trans (mul_le_mul_of_nonneg_left hv₀_mem
      (initStripGainConst_pos hρ₀ (by linarith)).le)
  exact ⟨v₀, hres, hv₀_mem, hv₀_up4, hv₀_up4.trans hbound4, hv₀_strip,
    hv₀_strip.trans (by linarith)⟩

end InitializationStep

end Papers.arxiv_2401_02628
