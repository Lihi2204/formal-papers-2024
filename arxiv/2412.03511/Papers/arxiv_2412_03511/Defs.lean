module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed El Alaoui, "Near-optimal shattering
   in the Ising pure p -spin and rarity of solutions returned by stable algorithms",
   arXiv:2412.03511, https://arxiv.org/abs/2412.03511, DOI:
   https://doi.org/10.1016/j.spa.2025.104792. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03511.GaussianOverlap
public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.SpinGlassConformalKPZ.MixedPSpin
public import Mathlib.InformationTheory.Hamming

import TauCeti.MeasureTheory.Integral.Bind

/-!
# Mixed $p$-Spin Model Definitions, Thresholds, and Planted/Null Ensembles

Core model definitions and foundational API (under standard Lean axioms) for
Ahmed El Alaoui, *Near-optimal shattering in the Ising pure $p$-spin and rarity of solutions
returned by stable algorithms* (`arXiv:2412.03511`), built on canonical carriers from
`PaperLib.Probability.SpinGlassConformalKPZ.MixedPSpin`,
`PaperLib.Probability.GaussianTail.MillsRatio`, and
`PaperLib.Probability.GaussianOverlap.Basic`.

## Main declarations

- `Papers.arxiv_2412_03511.IsFiniteMixture`, `Papers.arxiv_2412_03511.purePSpinWeights`:
  finite-degree spin-glass mixtures $(\gamma_k)_{k=2}^P$ and the pure $p$-spin specialization
  $\xi(x) = x^p$.
- `Papers.arxiv_2412_03511.spinVec`, `Papers.arxiv_2412_03511.normHammingDist`,
  `Papers.arxiv_2412_03511.normHammingBall`, `Papers.arxiv_2412_03511.setHammingDist`:
  Euclidean embedding $\{-1, +1\}^N \hookrightarrow \mathbb{R}^N$, normalized Hamming metric
  $d_N(\sigma_1, \sigma_2) = (1 - \langle \sigma_1, \sigma_2\rangle / N) / 2$, Hamming balls,
  and pairwise cluster Hamming separation.
- `Papers.arxiv_2412_03511.DisorderIndex`, `Papers.arxiv_2412_03511.DisorderSpace`,
  `Papers.arxiv_2412_03511.spinFeature`, `Papers.arxiv_2412_03511.hamiltonian`,
  `Papers.arxiv_2412_03511.partitionFn`, `Papers.arxiv_2412_03511.gibbsMeasure`,
  `Papers.arxiv_2412_03511.freeEnergy`, `Papers.arxiv_2412_03511.energySuperLevelSet`,
  `Papers.arxiv_2412_03511.energyNearLevelSet`:
  disorder space $\mathbb{R}^M$ ($M = \sum_{k=2}^P N^k$), mixed $p$-spin Hamiltonian $H_N$,
  partition function $Z_N(\beta)$, Gibbs measure $\mu_{\beta, \mathbf{G}}$, expected normalized
  free energy, super-level set $S_\beta(\mathbf{G})$, and near-level set
  $S_{\beta, \varepsilon}(\mathbf{G})$.
- `Papers.arxiv_2412_03511.stdNormalCDF`, `Papers.arxiv_2412_03511.stdNormalQuantile`,
  `Papers.arxiv_2412_03511.upperDynThreshold`,
  `Papers.arxiv_2412_03511.HasAnnealedFreeEnergyLimit`,
  `Papers.arxiv_2412_03511.criticalInvTemp`:
  standard normal CDF $\Phi$ and quantile $\Phi^{-1}$, soft-OGP inverse-temperature threshold
  $\bar{\beta}_d$, and static replica-symmetry-breaking threshold $\beta_c$.
- `Papers.arxiv_2412_03511.TripleSpace`, `Papers.arxiv_2412_03511.uniformSpinMeasure`,
  `Papers.arxiv_2412_03511.plantedMeasure`, `Papers.arxiv_2412_03511.nullMeasure`:
  planted ($\nu_{\mathrm{pl}}$) and null ($\nu_{\mathrm{rd}}$) joint distributions of
  $(\mathbf{G}, \mathbf{G}_\tau, \boldsymbol{\sigma})$.

## Source correspondence

- `main.tex` (`arXiv:2412.03511`):
  - Equations (1.1)–(1.2), lines 129–152: `DisorderIndex`, `DisorderSpace`, `IsFiniteMixture`,
    `purePSpinWeights`, `hamiltonian`, `partitionFn`, `gibbsMeasure`, `freeEnergy`,
    `HasAnnealedFreeEnergyLimit`, `criticalInvTemp`.
  - Equation (1.3), lines 172–176: `stdNormalCDF`, `stdNormalQuantile`, `upperDynThreshold`.
  - Equation (1.4) & Remark 1.3, lines 185–217: `energySuperLevelSet`, `energyNearLevelSet`.
  - Section 2, Equations (2.1)–(2.2), lines 256–267: `TripleSpace`, `uniformSpinMeasure`,
    `plantedMeasure`, `nullMeasure`.
  - Section 4, lines 419–434: `normHammingDist`, `normHammingBall`, `setHammingDist`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_03511

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Finite-degree spin-glass mixtures and pure $p$-spin weights -/

/-- Predicate that $\gamma : \mathbb{N} \to \mathbb{R}$ defines a nontrivial mixed $p$-spin
interaction supported on degrees $\{2, \dots, P\}$ with $P \ge 2$ and $\xi(1) > 0$. -/
def IsFiniteMixture (P : ℕ) (γ : ℕ → ℝ) : Prop :=
  2 ≤ P ∧ (∀ k : ℕ, P < k → γ k = 0) ∧ 0 < pSpinCovSeries γ 1

lemma isFiniteMixture_def (P : ℕ) (γ : ℕ → ℝ) :
    IsFiniteMixture P γ = (2 ≤ P ∧ (∀ k : ℕ, P < k → γ k = 0) ∧ 0 < pSpinCovSeries γ 1) := by rfl

@[simp, grind =] lemma isFiniteMixture_iff {P : ℕ} {γ : ℕ → ℝ} :
    IsFiniteMixture P γ ↔ 2 ≤ P ∧ (∀ k : ℕ, P < k → γ k = 0) ∧ 0 < pSpinCovSeries γ 1 :=
  Iff.rfl

theorem IsFiniteMixture.two_le {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ) : 2 ≤ P :=
  hγ.1

theorem IsFiniteMixture.eq_zero_of_gt {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    {k : ℕ} (hk : P < k) : γ k = 0 :=
  hγ.2.1 k hk

theorem IsFiniteMixture.covSeries_one_pos {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ) :
    0 < pSpinCovSeries γ 1 :=
  hγ.2.2

/-- Every finite-degree mixture satisfies `IsAdmissiblePSpinWeights`. -/
theorem IsFiniteMixture.admissible {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ) :
    IsAdmissiblePSpinWeights γ := by
  rw [isAdmissiblePSpinWeights_iff]
  refine summable_of_ne_finset_zero (s := Finset.range (P - 1)) fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  have hgt : P < k + 2 := by have := hγ.two_le; omega
  simp [hγ.eq_zero_of_gt hgt]

/-- Finite-sum formula $\xi(s) = \sum_{k=0}^{P-2} \gamma_{k+2}^2 s^{k+2}$ for $\xi$. -/
theorem IsFiniteMixture.covSeries_eq_sum_range {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    (s : ℝ) :
    pSpinCovSeries γ s = ∑ k ∈ Finset.range (P - 1), (γ (k + 2)) ^ 2 * s ^ (k + 2) := by
  rw [pSpinCovSeries_def]
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  have hgt : P < k + 2 := by have := hγ.two_le; omega
  simp [hγ.eq_zero_of_gt hgt]

/-- Finite-sum formula $\xi'(s) = \sum_{k=0}^{P-2} (k+2)\gamma_{k+2}^2 s^{k+1}$ for $\xi'$. -/
theorem IsFiniteMixture.covDeriv_eq_sum_range {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    (s : ℝ) :
    pSpinCovDeriv γ s =
      ∑ k ∈ Finset.range (P - 1), ((k + 2 : ℕ) : ℝ) * (γ (k + 2)) ^ 2 * s ^ (k + 1) := by
  rw [pSpinCovDeriv_def]
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  have hgt : P < k + 2 := by have := hγ.two_le; omega
  simp [hγ.eq_zero_of_gt hgt]

/-- Finite-sum formula $\xi''(s) = \sum_{k=0}^{P-2} (k+2)(k+1)\gamma_{k+2}^2 s^k$ for $\xi''$. -/
theorem IsFiniteMixture.covSecondDeriv_eq_sum_range {P : ℕ} {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) (s : ℝ) :
    pSpinCovSecondDeriv γ s =
      ∑ k ∈ Finset.range (P - 1),
        ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (γ (k + 2)) ^ 2 * s ^ k := by
  rw [pSpinCovSecondDeriv_def]
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  have hgt : P < k + 2 := by have := hγ.two_le; omega
  simp [hγ.eq_zero_of_gt hgt]

/-- For every nontrivial finite-degree mixture, $\xi'(1) \ge 2 \xi(1) > 0$. -/
theorem IsFiniteMixture.two_mul_covSeries_one_le_covDeriv_one {P : ℕ} {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) :
    2 * pSpinCovSeries γ 1 ≤ pSpinCovDeriv γ 1 := by
  rw [hγ.covSeries_eq_sum_range 1, hγ.covDeriv_eq_sum_range 1, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [one_pow, mul_one]
  have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
  exact mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)

theorem IsFiniteMixture.covDeriv_one_pos {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ) :
    0 < pSpinCovDeriv γ 1 :=
  lt_of_lt_of_le (mul_pos zero_lt_two hγ.covSeries_one_pos)
    hγ.two_mul_covSeries_one_le_covDeriv_one

/-- Continuity of the polynomial mixture $\xi$ on $\mathbb{R}$. -/
theorem IsFiniteMixture.continuous_covSeries {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ) :
    Continuous (pSpinCovSeries γ) := by
  have heq : pSpinCovSeries γ =
      fun s ↦ ∑ k ∈ Finset.range (P - 1), (γ (k + 2)) ^ 2 * s ^ (k + 2) :=
    funext hγ.covSeries_eq_sum_range
  rw [heq]
  fun_prop

/-- Nonnegativity $\xi(q) \ge 0$ for $q \ge 0$. -/
theorem IsFiniteMixture.covSeries_nonneg {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    {q : ℝ} (hq : 0 ≤ q) : 0 ≤ pSpinCovSeries γ q := by
  rw [hγ.covSeries_eq_sum_range q]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hq _)

/-- Monotonicity of $\xi$ on $[0, \infty)$. -/
theorem IsFiniteMixture.monotoneOn_covSeries {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ) :
    MonotoneOn (pSpinCovSeries γ) (Ici 0) := by
  intro a ha b hb hab
  rw [hγ.covSeries_eq_sum_range a, hγ.covSeries_eq_sum_range b]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (sq_nonneg _)

/-- Quadratic upper bound $|\xi(u)| \le \xi(1) u^2$ for all $u \in [-1, 1]$. -/
theorem IsFiniteMixture.abs_covSeries_le_covSeries_one_mul_sq {P : ℕ} {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {u : ℝ} (hu : |u| ≤ 1) :
    |pSpinCovSeries γ u| ≤ pSpinCovSeries γ 1 * u ^ 2 := by
  rw [hγ.covSeries_eq_sum_range u, hγ.covSeries_eq_sum_range 1, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow]
  simp only [one_pow, mul_one]
  have hpow : |u| ^ (k + 2) ≤ u ^ 2 := by
    calc |u| ^ (k + 2) = |u| ^ k * |u| ^ 2 := pow_add |u| k 2
      _ ≤ 1 * |u| ^ 2 := mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg u) hu) (sq_nonneg _)
      _ = u ^ 2 := by rw [one_mul, sq_abs]
  exact mul_le_mul_of_nonneg_left hpow (sq_nonneg _)

/-- Strict positivity $\xi(1) - \xi(q) > 0$ for $q \in [0, 1)$. -/
theorem IsFiniteMixture.covSeries_one_sub_pos {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 < pSpinCovSeries γ 1 - pSpinCovSeries γ q := by
  have hsum_pos := hγ.covSeries_one_pos
  rw [hγ.covSeries_eq_sum_range 1] at hsum_pos
  rw [hγ.covSeries_eq_sum_range 1, hγ.covSeries_eq_sum_range q, ← Finset.sum_sub_distrib]
  by_contra hle
  push Not at hle
  have hterm_nn : ∀ k ∈ Finset.range (P - 1),
      0 ≤ (γ (k + 2)) ^ 2 * 1 ^ (k + 2) - (γ (k + 2)) ^ 2 * q ^ (k + 2) := by
    intro k _
    simp only [one_pow, mul_one]
    exact sub_nonneg.mpr (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hq0 hq1.le))
  have hall_zero : ∀ k ∈ Finset.range (P - 1),
      (γ (k + 2)) ^ 2 * 1 ^ (k + 2) - (γ (k + 2)) ^ 2 * q ^ (k + 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp (le_antisymm hle (Finset.sum_nonneg hterm_nn))
  have hγ_zero : ∀ k ∈ Finset.range (P - 1), (γ (k + 2)) ^ 2 * 1 ^ (k + 2) = 0 := by
    intro k hk
    have hk0 := hall_zero k hk
    have hpow_lt : q ^ (k + 2) < 1 := pow_lt_one₀ hq0 hq1 (by omega)
    simp only [one_pow, mul_one] at hk0 ⊢
    nlinarith [sq_nonneg (γ (k + 2))]
  linarith [Finset.sum_eq_zero hγ_zero]

/-- Global increment bound $\xi(1) - \xi(u) \le \xi'(1) (1 - u)$ for all $u \in [-1, 1]$. -/
theorem IsFiniteMixture.covSeries_one_sub_le_covDeriv_one_mul {P : ℕ} {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    pSpinCovSeries γ 1 - pSpinCovSeries γ u ≤ pSpinCovDeriv γ 1 * (1 - u) := by
  have hpow : ∀ k : ℕ, 1 - u ^ (k + 2) ≤ ((k + 2 : ℕ) : ℝ) * (1 - u) := by
    intro k
    rcases le_total 0 u with hu0 | hu0
    · induction k with
      | zero =>
        have : (1 - u) * (1 - u) ≥ 0 := mul_self_nonneg (1 - u)
        push_cast; nlinarith [hu.2]
      | succ m ih =>
        have hum : u ^ (m + 2) ≤ 1 := pow_le_one₀ hu0 hu.2
        have hdecomp : 1 - u ^ (m + 1 + 2) = (1 - u ^ (m + 2)) + u ^ (m + 2) * (1 - u) := by ring
        have hstep : u ^ (m + 2) * (1 - u) ≤ 1 * (1 - u) :=
          mul_le_mul_of_nonneg_right hum (sub_nonneg.mpr hu.2)
        push_cast at ih ⊢
        linarith
    · set v : ℝ := -u
      have hv0 : 0 ≤ v := neg_nonneg.mpr hu0
      have hv1 : v ≤ 1 := by linarith [hu.1]
      have hvn_le : v ^ (k + 2) ≤ v := by
        calc v ^ (k + 2) = v ^ (k + 1) * v := pow_succ v (k + 1)
          _ ≤ 1 * v := mul_le_mul_of_nonneg_right (pow_le_one₀ hv0 hv1) hv0
          _ = v := one_mul v
      have hneg_pow : -(v ^ (k + 2)) ≤ (-v) ^ (k + 2) := by
        have habs : |(-v) ^ (k + 2)| = v ^ (k + 2) := by rw [abs_pow, abs_neg, abs_of_nonneg hv0]
        linarith [neg_abs_le ((-v) ^ (k + 2))]
      have hu_eq : u = -v := by ring
      rw [hu_eq]
      have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
      have h1v : 0 ≤ 1 + v := by linarith
      calc 1 - (-v) ^ (k + 2) ≤ 1 + v ^ (k + 2) := by linarith
        _ ≤ 1 + v := by linarith
        _ ≤ 2 * (1 + v) := by linarith
        _ ≤ ((k + 2 : ℕ) : ℝ) * (1 - -v) := by
            rw [sub_neg_eq_add]; exact mul_le_mul_of_nonneg_right hk2 h1v
  rw [hγ.covSeries_eq_sum_range 1, hγ.covSeries_eq_sum_range u, hγ.covDeriv_eq_sum_range 1,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [one_pow, mul_one]
  have hmul := mul_le_mul_of_nonneg_left (hpow k) (sq_nonneg (γ (k + 2)))
  linarith

/-- Pure $p$-spin interaction weight sequence $\gamma_k = \mathbf{1}_{k = p}$. -/
def purePSpinWeights (p : ℕ) : ℕ → ℝ :=
  Function.update (0 : ℕ → ℝ) p 1

lemma purePSpinWeights_def (p : ℕ) : purePSpinWeights p = Function.update (0 : ℕ → ℝ) p 1 := by rfl

@[simp, grind =] lemma purePSpinWeights_self (p : ℕ) : purePSpinWeights p p = 1 := by
  simp [purePSpinWeights_def]

lemma purePSpinWeights_of_ne {p k : ℕ} (hk : k ≠ p) : purePSpinWeights p k = 0 := by
  simp [purePSpinWeights_def, hk]

@[simp, grind =] theorem pSpinCovSeries_purePSpinWeights {p : ℕ} (hp : 2 ≤ p) (s : ℝ) :
    pSpinCovSeries (purePSpinWeights p) s = s ^ p := by
  rw [pSpinCovSeries_def, tsum_eq_single (p - 2)]
  · have hp2 : p - 2 + 2 = p := by omega
    rw [hp2, purePSpinWeights_self, one_pow, one_mul]
  · intro k hk
    have hne : k + 2 ≠ p := by omega
    simp [purePSpinWeights_of_ne hne]

@[simp, grind =] theorem pSpinCovDeriv_purePSpinWeights {p : ℕ} (hp : 2 ≤ p) (s : ℝ) :
    pSpinCovDeriv (purePSpinWeights p) s = (p : ℝ) * s ^ (p - 1) := by
  rw [pSpinCovDeriv_def, tsum_eq_single (p - 2)]
  · have hp2 : p - 2 + 2 = p := by omega
    have hp1 : p - 2 + 1 = p - 1 := by omega
    rw [hp2, hp1, purePSpinWeights_self, one_pow, mul_one]
  · intro k hk
    have hne : k + 2 ≠ p := by omega
    simp [purePSpinWeights_of_ne hne]

@[simp, grind =] theorem pSpinCovSecondDeriv_purePSpinWeights {p : ℕ} (hp : 2 ≤ p) (s : ℝ) :
    pSpinCovSecondDeriv (purePSpinWeights p) s = (p : ℝ) * ((p - 1 : ℕ) : ℝ) * s ^ (p - 2) := by
  rw [pSpinCovSecondDeriv_def, tsum_eq_single (p - 2)]
  · have hp2 : p - 2 + 2 = p := by omega
    have hp1 : p - 2 + 1 = p - 1 := by omega
    rw [hp2, hp1, purePSpinWeights_self, one_pow, mul_one]
  · intro k hk
    have hne : k + 2 ≠ p := by omega
    simp [purePSpinWeights_of_ne hne]

/-- For every $p \ge 2$, `purePSpinWeights p` is a valid finite-degree mixture of degree $p$. -/
theorem isFiniteMixture_purePSpinWeights {p : ℕ} (hp : 2 ≤ p) :
    IsFiniteMixture p (purePSpinWeights p) :=
  ⟨hp, fun _ hk ↦ purePSpinWeights_of_ne (by omega), by simp [hp]⟩

/-! ### Spin hypercube embedding, normalized Hamming metric, and cluster separation -/

/-- Canonical embedding of $\sigma \in \{-1, +1\}^N$ (`Fin N → Bool`) into
`EuclideanSpace ℝ (Fin N)`. -/
def spinVec {N : ℕ} (σ : Fin N → Bool) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ isingSpin (σ i))

lemma spinVec_def {N : ℕ} (σ : Fin N → Bool) :
    spinVec σ = WithLp.toLp 2 (fun i ↦ isingSpin (σ i)) := by rfl

@[simp, grind =] lemma spinVec_apply {N : ℕ} (σ : Fin N → Bool) (i : Fin N) :
    spinVec σ i = isingSpin (σ i) := by rfl

theorem spinVec_injective (N : ℕ) : Function.Injective (spinVec (N := N)) := by
  intro σ₁ σ₂ h
  funext i
  have hi : isingSpin (σ₁ i) = isingSpin (σ₂ i) := by
    simpa [spinVec_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i) h
  cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp [h1, h2] at hi ⊢ <;> norm_num at hi

theorem norm_spinVec_sq {N : ℕ} (σ : Fin N → Bool) :
    ‖spinVec σ‖ ^ 2 = (N : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm (i : Fin N) : ‖spinVec σ i‖ ^ 2 = 1 := by
    rw [spinVec_apply, Real.norm_eq_abs, sq_abs, isingSpin_sq]
  simp_rw [hterm]
  simp

@[simp, grind =] theorem norm_spinVec {N : ℕ} (σ : Fin N → Bool) :
    ‖spinVec σ‖ = Real.sqrt N := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_spinVec_sq]

theorem inner_spinVec_eq_mul_overlap {N : ℕ} (σ₁ σ₂ : Fin N → Bool) :
    ⟪spinVec σ₁, spinVec σ₂⟫ = (N : ℝ) * pSpinOverlap σ₁ σ₂ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [PiLp.inner_apply]
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [pSpinOverlap_def, siteOverlap_def, Finset.card_univ, Fintype.card_fin,
      ← mul_assoc, mul_inv_cancel₀ hN0, one_mul, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]

theorem normalized_inner_spinVec_eq_overlap {N : ℕ} (σ₁ σ₂ : Fin N → Bool) :
    (N : ℝ)⁻¹ * ⟪spinVec σ₁, spinVec σ₂⟫ = pSpinOverlap σ₁ σ₂ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [pSpinOverlap_zero_dim]
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [inner_spinVec_eq_mul_overlap, inv_mul_cancel_left₀ hN0]

theorem norm_spinVec_sub_sq {N : ℕ} (σ₁ σ₂ : Fin N → Bool) :
    ‖spinVec σ₁ - spinVec σ₂‖ ^ 2 = 2 * (N : ℝ) * (1 - pSpinOverlap σ₁ σ₂) := by
  rw [norm_sub_sq_real, norm_spinVec_sq, norm_spinVec_sq, inner_spinVec_eq_mul_overlap]
  ring

/-- Normalized Hamming distance $d_N(\sigma_1, \sigma_2) = N^{-1} d_H(\sigma_1, \sigma_2)$. -/
def normHammingDist {N : ℕ} (σ₁ σ₂ : Fin N → Bool) : ℝ :=
  (hammingDist σ₁ σ₂ : ℝ) / (N : ℝ)

lemma normHammingDist_def {N : ℕ} (σ₁ σ₂ : Fin N → Bool) :
    normHammingDist σ₁ σ₂ = (hammingDist σ₁ σ₂ : ℝ) / (N : ℝ) := by rfl

@[simp, grind =] lemma normHammingDist_self {N : ℕ} (σ : Fin N → Bool) :
    normHammingDist σ σ = 0 := by
  simp [normHammingDist_def]

lemma normHammingDist_comm {N : ℕ} (σ₁ σ₂ : Fin N → Bool) :
    normHammingDist σ₁ σ₂ = normHammingDist σ₂ σ₁ := by
  simp [normHammingDist_def, hammingDist_comm]

lemma normHammingDist_nonneg {N : ℕ} (σ₁ σ₂ : Fin N → Bool) :
    0 ≤ normHammingDist σ₁ σ₂ :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma hammingDist_eq_mul_normHammingDist {N : ℕ} (hN : 1 ≤ N) (σ₁ σ₂ : Fin N → Bool) :
    (hammingDist σ₁ σ₂ : ℝ) = (N : ℝ) * normHammingDist σ₁ σ₂ := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [normHammingDist_def, mul_div_cancel₀ _ hN0]

theorem normHammingDist_triangle {N : ℕ} (σ₁ σ₂ σ₃ : Fin N → Bool) :
    normHammingDist σ₁ σ₃ ≤ normHammingDist σ₁ σ₂ + normHammingDist σ₂ σ₃ := by
  rw [normHammingDist_def, normHammingDist_def, normHammingDist_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast hammingDist_triangle σ₁ σ₂ σ₃

/-- Exact identity $\langle \sigma_1, \sigma_2\rangle / N = 1 - 2 d_N(\sigma_1, \sigma_2)$. -/
theorem pSpinOverlap_eq_one_sub_two_normHammingDist {N : ℕ} (hN : 1 ≤ N)
    (σ₁ σ₂ : Fin N → Bool) :
    pSpinOverlap σ₁ σ₂ = 1 - 2 * normHammingDist σ₁ σ₂ := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i) =
      (N : ℝ) - 2 * (hammingDist σ₁ σ₂ : ℝ) := by
    rw [hammingDist]
    have hpt (i : Fin N) : isingSpin (σ₁ i) * isingSpin (σ₂ i) =
        1 - 2 * (if σ₁ i ≠ σ₂ i then (1 : ℝ) else 0) := by
      cases σ₁ i <;> cases σ₂ i <;> simp <;> norm_num
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole]
  rw [pSpinOverlap_def, siteOverlap_def, Finset.card_univ, Fintype.card_fin]
  change ((N : ℝ)⁻¹) * ∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i) = _
  rw [hsum, normHammingDist_def]
  field_simp [hN0]

/-- Exact identity $d_N(\sigma_1, \sigma_2) = (1 - \langle \sigma_1, \sigma_2\rangle / N) / 2$. -/
theorem normHammingDist_eq_half_one_sub_overlap {N : ℕ} (hN : 1 ≤ N)
    (σ₁ σ₂ : Fin N → Bool) :
    normHammingDist σ₁ σ₂ = (1 - pSpinOverlap σ₁ σ₂) / 2 := by
  linarith [pSpinOverlap_eq_one_sub_two_normHammingDist hN σ₁ σ₂]

/-- Closed normalized Hamming ball $B_N(\sigma, r) = \{\sigma' : d_N(\sigma, \sigma') \le r\}$. -/
def normHammingBall {N : ℕ} (σ : Fin N → Bool) (r : ℝ) : Set (Fin N → Bool) :=
  {σ' : Fin N → Bool | normHammingDist σ σ' ≤ r}

lemma normHammingBall_def {N : ℕ} (σ : Fin N → Bool) (r : ℝ) :
    normHammingBall σ r = {σ' : Fin N → Bool | normHammingDist σ σ' ≤ r} := by rfl

@[simp, grind =] lemma mem_normHammingBall_iff {N : ℕ} {σ σ' : Fin N → Bool} {r : ℝ} :
    σ' ∈ normHammingBall σ r ↔ normHammingDist σ σ' ≤ r := by rfl

/-- Minimum unnormalized Hamming distance $d_H(C_1, C_2) = \min_{\sigma_1 \in C_1, \sigma_2 \in C_2}
d_H(\sigma_1, \sigma_2)$ between two subsets of $\{-1, +1\}^N$. -/
def setHammingDist {N : ℕ} (C₁ C₂ : Set (Fin N → Bool)) : ℝ :=
  sInf ((fun p : (Fin N → Bool) × (Fin N → Bool) ↦ (hammingDist p.1 p.2 : ℝ)) '' (C₁ ×ˢ C₂))

lemma setHammingDist_def {N : ℕ} (C₁ C₂ : Set (Fin N → Bool)) :
    setHammingDist C₁ C₂ =
      sInf ((fun p : (Fin N → Bool) × (Fin N → Bool) ↦
        (hammingDist p.1 p.2 : ℝ)) '' (C₁ ×ˢ C₂)) := by rfl

theorem le_setHammingDist_iff {N : ℕ} {C₁ C₂ : Set (Fin N → Bool)}
    (h₁ : C₁.Nonempty) (h₂ : C₂.Nonempty) {R : ℝ} :
    R ≤ setHammingDist C₁ C₂ ↔ ∀ σ₁ ∈ C₁, ∀ σ₂ ∈ C₂, R ≤ (hammingDist σ₁ σ₂ : ℝ) := by
  rw [setHammingDist_def, le_csInf_iff
    ⟨0, by rintro _ ⟨p, -, rfl⟩; exact Nat.cast_nonneg _⟩ ((h₁.prod h₂).image _)]
  constructor
  · intro h σ₁ hσ₁ σ₂ hσ₂
    exact h _ ⟨(σ₁, σ₂), ⟨hσ₁, hσ₂⟩, rfl⟩
  · rintro h _ ⟨⟨σ₁, σ₂⟩, ⟨hσ₁, hσ₂⟩, rfl⟩
    exact h σ₁ hσ₁ σ₂ hσ₂

theorem exists_mem_eq_setHammingDist {N : ℕ} {C₁ C₂ : Set (Fin N → Bool)}
    (h₁ : C₁.Nonempty) (h₂ : C₂.Nonempty) :
    ∃ σ₁ ∈ C₁, ∃ σ₂ ∈ C₂, (hammingDist σ₁ σ₂ : ℝ) = setHammingDist C₁ C₂ := by
  classical
  let F : Finset ((Fin N → Bool) × (Fin N → Bool)) :=
    Finset.univ.filter fun p ↦ p.1 ∈ C₁ ∧ p.2 ∈ C₂
  obtain ⟨x₁, hx₁⟩ := h₁
  obtain ⟨x₂, hx₂⟩ := h₂
  have hF : F.Nonempty := ⟨(x₁, x₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁, hx₂⟩⟩
  obtain ⟨⟨σ₁, σ₂⟩, hmem, hmin⟩ := F.exists_min_image (fun p ↦ (hammingDist p.1 p.2 : ℝ)) hF
  obtain ⟨-, hσ₁, hσ₂⟩ := Finset.mem_filter.mp hmem
  refine ⟨σ₁, hσ₁, σ₂, hσ₂, le_antisymm ?_ ?_⟩
  · rw [le_setHammingDist_iff ⟨σ₁, hσ₁⟩ ⟨σ₂, hσ₂⟩]
    intro τ₁ hτ₁ τ₂ hτ₂
    exact hmin (τ₁, τ₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ₁, hτ₂⟩)
  · rw [setHammingDist_def]
    exact csInf_le ⟨0, by rintro _ ⟨p, -, rfl⟩; exact Nat.cast_nonneg _⟩
      ⟨(σ₁, σ₂), ⟨hσ₁, hσ₂⟩, rfl⟩

/-! ### Disorder Euclidean space, Hamiltonian, Gibbs measure, free energy, and level sets -/

/-- Finite coupling index type $\bigsqcup_{k=0}^{P-2} \{1, \dots, N\}^{k+2}$ of cardinality
$M = \sum_{k=2}^P N^k$. -/
abbrev DisorderIndex (N P : ℕ) : Type :=
  Σ k : Fin (P - 1), (Fin (k.1 + 2) → Fin N)

/-- Finite-dimensional Euclidean disorder space $\mathbb{R}^M$ ($M = \sum_{k=2}^P N^k$). -/
abbrev DisorderSpace (N P : ℕ) : Type :=
  EuclideanSpace ℝ (DisorderIndex N P)

theorem card_disorderIndex (N : ℕ) {P : ℕ} (hP : 2 ≤ P) :
    Fintype.card (DisorderIndex N P) = ∑ k ∈ Finset.Icc 2 P, N ^ k := by
  simp only [DisorderIndex, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ N ^ (k + 2)) (P - 1)]
  symm
  refine Finset.sum_bij (fun m _ ↦ m - 2) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]
    omega
  · intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_Icc] at hm₁ hm₂
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro m hm
    rw [Finset.mem_Icc] at hm
    have hm2 : m - 2 + 2 = m := by omega
    rw [hm2]

/-- Zero-extension of a finite-degree disorder vector $G \in \mathbb{R}^M$ to
`PSpinCouplingIndex N`. -/
def extendDisorder {N P : ℕ} (G : DisorderSpace N P) : PSpinCouplingIndex N → Unit → ℝ
  | ⟨k, idx⟩, _ => if hk : k < P - 1 then G ⟨⟨k, hk⟩, idx⟩ else 0

lemma extendDisorder_of_lt {N P : ℕ} (G : DisorderSpace N P) {k : ℕ} (hk : k < P - 1)
    (idx : Fin (k + 2) → Fin N) :
    extendDisorder G ⟨k, idx⟩ () = G ⟨⟨k, hk⟩, idx⟩ := by
  simp [extendDisorder, hk]

/-- Hilbert-space feature vector $\Phi_{\gamma}(\sigma) \in \mathbb{R}^M$ satisfying
$\langle \Phi_\gamma(\sigma), G\rangle = H_N(\sigma; G)$. -/
def spinFeature {N P : ℕ} (γ : ℕ → ℝ) (σ : Fin N → Bool) : DisorderSpace N P :=
  WithLp.toLp 2 fun c : DisorderIndex N P ↦
    (γ (c.1.1 + 2) / (N : ℝ) ^ (((c.1.1 + 1 : ℕ) : ℝ) / 2)) *
      ∏ r : Fin (c.1.1 + 2), isingSpin (σ (c.2 r))

lemma spinFeature_def {N P : ℕ} (γ : ℕ → ℝ) (σ : Fin N → Bool) :
    spinFeature (P := P) γ σ = WithLp.toLp 2 fun c : DisorderIndex N P ↦
      (γ (c.1.1 + 2) / (N : ℝ) ^ (((c.1.1 + 1 : ℕ) : ℝ) / 2)) *
        ∏ r : Fin (c.1.1 + 2), isingSpin (σ (c.2 r)) := by rfl

@[simp, grind =] lemma spinFeature_apply {N P : ℕ} (γ : ℕ → ℝ) (σ : Fin N → Bool)
    (c : DisorderIndex N P) :
    spinFeature (P := P) γ σ c =
      (γ (c.1.1 + 2) / (N : ℝ) ^ (((c.1.1 + 1 : ℕ) : ℝ) / 2)) *
        ∏ r : Fin (c.1.1 + 2), isingSpin (σ (c.2 r)) := by rfl

/-- Mixed $p$-spin Hamiltonian $H_N(\sigma; G)$ defined via `ProbabilityTheory.pSpinPartialSum`. -/
def hamiltonian {N P : ℕ} (γ : ℕ → ℝ) (G : DisorderSpace N P) (σ : Fin N → Bool) : ℝ :=
  pSpinPartialSum γ (extendDisorder G) (P - 1) σ ()

lemma hamiltonian_def {N P : ℕ} (γ : ℕ → ℝ) (G : DisorderSpace N P) (σ : Fin N → Bool) :
    hamiltonian γ G σ = pSpinPartialSum γ (extendDisorder G) (P - 1) σ () := by rfl

/-- Agreement with `ProbabilityTheory.pSpinHamiltonian` whenever $\gamma_k = 0$ for $k > P$. -/
theorem hamiltonian_eq_pSpinHamiltonian {N P : ℕ} {γ : ℕ → ℝ} (hP : 2 ≤ P)
    (hγ : ∀ k : ℕ, P < k → γ k = 0) (G : DisorderSpace N P) (σ : Fin N → Bool) :
    hamiltonian γ G σ = pSpinHamiltonian γ (extendDisorder G) σ () := by
  rw [hamiltonian_def, pSpinPartialSum_def, pSpinHamiltonian_def]
  symm
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  have hgt : P < k + 2 := by omega
  simp [pSpinTerm_def, hγ (k + 2) hgt]

/-- Inner-product representation $H_N(\sigma; G) = \langle \Phi_\gamma(\sigma), G\rangle$. -/
theorem hamiltonian_eq_inner_spinFeature {N P : ℕ} (γ : ℕ → ℝ) (G : DisorderSpace N P)
    (σ : Fin N → Bool) :
    hamiltonian γ G σ = ⟪spinFeature γ σ, G⟫ := by
  rw [hamiltonian_def, pSpinPartialSum_def, PiLp.inner_apply, Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pSpinTerm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [extendDisorder_of_lt G k.isLt idx, spinFeature_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

@[simp, grind =] lemma hamiltonian_zero_disorder {N P : ℕ} (γ : ℕ → ℝ) (σ : Fin N → Bool) :
    hamiltonian γ (0 : DisorderSpace N P) σ = 0 := by
  rw [hamiltonian_eq_inner_spinFeature, inner_zero_right]

lemma hamiltonian_add {N P : ℕ} (γ : ℕ → ℝ) (G₁ G₂ : DisorderSpace N P) (σ : Fin N → Bool) :
    hamiltonian γ (G₁ + G₂) σ = hamiltonian γ G₁ σ + hamiltonian γ G₂ σ := by
  simp only [hamiltonian_eq_inner_spinFeature, inner_add_right]

lemma hamiltonian_smul {N P : ℕ} (γ : ℕ → ℝ) (c : ℝ) (G : DisorderSpace N P) (σ : Fin N → Bool) :
    hamiltonian γ (c • G) σ = c * hamiltonian γ G σ := by
  simp only [hamiltonian_eq_inner_spinFeature, inner_smul_right]

/-- Exact covariance Gram identity $\langle \Phi_\gamma(\sigma_1), \Phi_\gamma(\sigma_2)\rangle =
N \xi(\langle \sigma_1, \sigma_2\rangle / N)$ for $N \ge 1$. -/
theorem inner_spinFeature_eq {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    (σ₁ σ₂ : Fin N → Bool) :
    ⟪spinFeature (P := P) γ σ₁, spinFeature (P := P) γ σ₂⟫ =
      (N : ℝ) * pSpinCovSeries γ (pSpinOverlap σ₁ σ₂) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [PiLp.inner_apply, Fintype.sum_sigma, hγ.covSeries_eq_sum_range, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hprod_sum : ∑ idx : Fin (k.1 + 2) → Fin N,
      (∏ r : Fin (k.1 + 2), isingSpin (σ₁ (idx r))) *
        (∏ r : Fin (k.1 + 2), isingSpin (σ₂ (idx r))) =
      ((N : ℝ) * pSpinOverlap σ₁ σ₂) ^ (k.1 + 2) := by
    simp_rw [← Finset.prod_mul_distrib]
    have hfactor := (Fintype.prod_sum (fun (_ : Fin (k.1 + 2)) (i : Fin N) ↦
      isingSpin (σ₁ i) * isingSpin (σ₂ i))).symm
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hfactor
    rw [hfactor, ← inner_spinVec_eq_mul_overlap, PiLp.inner_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  have hexp : ((N : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2)) ^ 2 = (N : ℝ) ^ (k.1 + 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNpos.le]
    have hmul : (((k.1 + 1 : ℕ) : ℝ) / 2) * (2 : ℕ) = ((k.1 + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hmul, Real.rpow_natCast]
  have hterm : ∑ idx : Fin (k.1 + 2) → Fin N,
      ⟪spinFeature (P := P) γ σ₁ ⟨k, idx⟩, spinFeature (P := P) γ σ₂ ⟨k, idx⟩⟫ =
      (γ (k.1 + 2)) ^ 2 / (N : ℝ) ^ (k.1 + 1) * ((N : ℝ) * pSpinOverlap σ₁ σ₂) ^ (k.1 + 2) := by
    calc ∑ idx : Fin (k.1 + 2) → Fin N,
          ⟪spinFeature (P := P) γ σ₁ ⟨k, idx⟩, spinFeature (P := P) γ σ₂ ⟨k, idx⟩⟫
        = ((γ (k.1 + 2) / (N : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2)) ^ 2) *
            ∑ idx : Fin (k.1 + 2) → Fin N,
              (∏ r : Fin (k.1 + 2), isingSpin (σ₁ (idx r))) *
                (∏ r : Fin (k.1 + 2), isingSpin (σ₂ (idx r))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun idx _ ↦ ?_
            simp only [spinFeature_apply, RCLike.inner_apply, conj_trivial]
            ring
      _ = (γ (k.1 + 2)) ^ 2 / (N : ℝ) ^ (k.1 + 1) *
            ((N : ℝ) * pSpinOverlap σ₁ σ₂) ^ (k.1 + 2) := by
            rw [div_pow, hexp, hprod_sum]
  rw [hterm, mul_pow]
  have hNk : (N : ℝ) ^ (k.1 + 1) ≠ 0 := pow_ne_zero _ hNpos.ne'
  have hpowN : (N : ℝ) ^ (k.1 + 2) = (N : ℝ) ^ (k.1 + 1) * (N : ℝ) := by ring
  rw [hpowN]
  field_simp [hNk]

theorem norm_spinFeature_sq {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    (σ : Fin N → Bool) :
    ‖spinFeature (P := P) γ σ‖ ^ 2 = (N : ℝ) * pSpinCovSeries γ 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_spinFeature_eq hN hγ, pSpinOverlap_self hN]

theorem norm_spinFeature {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    (σ : Fin N → Bool) :
    ‖spinFeature (P := P) γ σ‖ = Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_spinFeature_sq hN hγ]

theorem norm_spinFeature_sub_sq {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    (σ₁ σ₂ : Fin N → Bool) :
    ‖spinFeature (P := P) γ σ₁ - spinFeature (P := P) γ σ₂‖ ^ 2 =
      2 * (N : ℝ) * (pSpinCovSeries γ 1 - pSpinCovSeries γ (pSpinOverlap σ₁ σ₂)) := by
  rw [norm_sub_sq_real, norm_spinFeature_sq hN hγ, norm_spinFeature_sq hN hγ,
    inner_spinFeature_eq hN hγ]
  ring

theorem lipschitzWith_hamiltonian {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    (σ : Fin N → Bool) :
    LipschitzWith ⟨Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1), Real.sqrt_nonneg _⟩
      (fun G : DisorderSpace N P ↦ hamiltonian γ G σ) := by
  refine LipschitzWith.of_dist_le_mul fun G₁ G₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, hamiltonian_eq_inner_spinFeature,
    hamiltonian_eq_inner_spinFeature, ← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_spinFeature hN hγ]; rfl)

/-- Partition function $Z_N(\beta; G) = \sum_{\sigma \in \{-1, +1\}^N} e^{\beta H_N(\sigma; G)}$. -/
def partitionFn {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) (G : DisorderSpace N P) : ℝ :=
  ∑ σ : Fin N → Bool, Real.exp (β * hamiltonian γ G σ)

lemma partitionFn_def {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) (G : DisorderSpace N P) :
    partitionFn γ β G = ∑ σ : Fin N → Bool, Real.exp (β * hamiltonian γ G σ) := by rfl

/-- Agreement of `partitionFn` with `ProbabilityTheory.pSpinPartition` at zero external field. -/
theorem partitionFn_eq_pSpinPartition {N P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    (β : ℝ) (G : DisorderSpace N P) :
    partitionFn γ β G = pSpinPartition (β • γ) (extendDisorder G) 0 () := by
  rw [partitionFn_def, pSpinPartition_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsmul : ∀ k : ℕ, P < k → (β • γ) k = 0 := fun k hk ↦ by
    simp [hγ.eq_zero_of_gt hk]
  rw [zero_mul, add_zero, ← hamiltonian_eq_pSpinHamiltonian hγ.two_le hsmul G σ,
    hamiltonian_def, hamiltonian_def, pSpinPartialSum_smul]

theorem partitionFn_pos {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) (G : DisorderSpace N P) :
    0 < partitionFn γ β G :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

lemma partitionFn_ne_zero {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) (G : DisorderSpace N P) :
    partitionFn γ β G ≠ 0 :=
  (partitionFn_pos γ β G).ne'

@[simp, grind =] lemma partitionFn_zero_beta {N P : ℕ} (γ : ℕ → ℝ) (G : DisorderSpace N P) :
    partitionFn γ 0 G = (2 : ℝ) ^ N := by
  simp [partitionFn_def]

/-- Gibbs probability measure $\mu_{\beta, G}$ on $\{-1, +1\}^N$, bridged to
`ProbabilityTheory.pSpinGibbsMeasure`. -/
def gibbsMeasure {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) (G : DisorderSpace N P) :
    Measure (Fin N → Bool) :=
  ∑ σ : Fin N → Bool,
    ENNReal.ofReal (Real.exp (β * hamiltonian γ G σ) / partitionFn γ β G) • Measure.dirac σ

lemma gibbsMeasure_def {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) (G : DisorderSpace N P) :
    gibbsMeasure γ β G =
      ∑ σ : Fin N → Bool,
        ENNReal.ofReal (Real.exp (β * hamiltonian γ G σ) / partitionFn γ β G) •
          Measure.dirac σ := by
  rfl

/-- Agreement of `gibbsMeasure` with `ProbabilityTheory.pSpinGibbsMeasure`. -/
theorem gibbsMeasure_eq_pSpinGibbsMeasure {N P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    (β : ℝ) (G : DisorderSpace N P) :
    gibbsMeasure γ β G = pSpinGibbsMeasure (β • γ) (extendDisorder G) 0 () := by
  ext S _
  rw [gibbsMeasure_def, ← Measure.sum_fintype, Measure.sum_apply_of_countable, tsum_fintype,
    pSpinGibbsMeasure_def, PMF.toMeasure_apply_fintype]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
  have hsmul : ∀ k : ℕ, P < k → (β • γ) k = 0 := fun k hk ↦ by simp [hγ.eq_zero_of_gt hk]
  by_cases hS : σ ∈ S
  · simp only [Set.indicator_of_mem hS, Pi.one_apply, mul_one, pSpinGibbsPMF_apply,
      pSpinGibbsWeight_def, zero_mul, add_zero, ← partitionFn_eq_pSpinPartition hγ β G,
      ← hamiltonian_eq_pSpinHamiltonian hγ.two_le hsmul G σ, hamiltonian_def,
      pSpinPartialSum_smul]
  · simp [hS]

theorem gibbsMeasure_real_apply {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) (G : DisorderSpace N P)
    (S : Set (Fin N → Bool)) :
    (gibbsMeasure γ β G).real S =
      (∑ σ : Fin N → Bool, S.indicator (fun σ ↦ Real.exp (β * hamiltonian γ G σ)) σ) /
        partitionFn γ β G := by
  have hfin : ∀ σ ∈ (Finset.univ : Finset (Fin N → Bool)),
      (ENNReal.ofReal (Real.exp (β * hamiltonian γ G σ) / partitionFn γ β G) •
        Measure.dirac σ) S ≠ ⊤ := fun σ _ ↦ by
    rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
    by_cases hS : σ ∈ S <;> simp [hS]
  rw [Measure.real_def, gibbsMeasure_def, ← Measure.sum_fintype, Measure.sum_apply_of_countable,
    tsum_fintype, ENNReal.toReal_sum hfin, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
  have hw : 0 ≤ Real.exp (β * hamiltonian γ G σ) / partitionFn γ β G :=
    div_nonneg (Real.exp_pos _).le (partitionFn_pos γ β G).le
  by_cases hS : σ ∈ S <;> simp [hS, ENNReal.toReal_ofReal hw]

@[simp, grind =] lemma gibbsMeasure_real_singleton {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ)
    (G : DisorderSpace N P) (σ : Fin N → Bool) :
    (gibbsMeasure γ β G).real {σ} = Real.exp (β * hamiltonian γ G σ) / partitionFn γ β G := by
  rw [gibbsMeasure_real_apply]
  simp [Set.indicator_singleton]

lemma gibbsMeasure_real_univ {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ)
    (G : DisorderSpace N P) :
    (gibbsMeasure γ β G).real univ = 1 := by
  rw [gibbsMeasure_real_apply]
  simp only [indicator_univ, ← partitionFn_def, div_self (partitionFn_ne_zero γ β G)]

instance instIsProbabilityMeasureGibbsMeasure {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ)
    (G : DisorderSpace N P) : IsProbabilityMeasure (gibbsMeasure γ β G) := by
  refine ⟨?_⟩
  rw [gibbsMeasure_def, ← Measure.sum_fintype, Measure.sum_apply_of_countable, tsum_fintype]
  have hsum : ∑ σ : Fin N → Bool, Real.exp (β * hamiltonian γ G σ) / partitionFn γ β G = 1 := by
    rw [← Finset.sum_div, ← partitionFn_def, div_self (partitionFn_ne_zero γ β G)]
  have heq : (∑ x : Fin N → Bool,
      (ENNReal.ofReal (Real.exp (β * hamiltonian γ G x) / partitionFn γ β G) •
        Measure.dirac x) univ) =
      ENNReal.ofReal (∑ x : Fin N → Bool,
        Real.exp (β * hamiltonian γ G x) / partitionFn γ β G) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg (Real.exp_pos _).le
      (partitionFn_pos γ β G).le)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp
  rw [heq, hsum, ENNReal.ofReal_one]

/-- Expected normalized free energy $\frac{1}{N}\mathbb{E}\log Z_N(\beta)$ under standard Gaussian
disorder. -/
def freeEnergy (N P : ℕ) (γ : ℕ → ℝ) (β : ℝ) : ℝ :=
  (1 / (N : ℝ)) *
    ∫ G : DisorderSpace N P, Real.log (partitionFn γ β G) ∂stdGaussian (DisorderSpace N P)

lemma freeEnergy_def (N P : ℕ) (γ : ℕ → ℝ) (β : ℝ) :
    freeEnergy N P γ β =
      (1 / (N : ℝ)) *
        ∫ G : DisorderSpace N P,
          Real.log (partitionFn γ β G) ∂stdGaussian (DisorderSpace N P) := by rfl

/-- Energy super-level set $S_\beta(G) = \{\sigma \in \{-1, +1\}^N : H_N(\sigma; G) \ge
\beta \xi(1) N\}$. -/
def energySuperLevelSet {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) (G : DisorderSpace N P) :
    Set (Fin N → Bool) :=
  {σ : Fin N → Bool | β * pSpinCovSeries γ 1 * (N : ℝ) ≤ hamiltonian γ G σ}

lemma energySuperLevelSet_def {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) (G : DisorderSpace N P) :
    energySuperLevelSet γ β G =
      {σ : Fin N → Bool | β * pSpinCovSeries γ 1 * (N : ℝ) ≤ hamiltonian γ G σ} := by rfl

@[simp, grind =] lemma mem_energySuperLevelSet_iff {N P : ℕ} {γ : ℕ → ℝ} {β : ℝ}
    {G : DisorderSpace N P} {σ : Fin N → Bool} :
    σ ∈ energySuperLevelSet γ β G ↔ β * pSpinCovSeries γ 1 * (N : ℝ) ≤ hamiltonian γ G σ := by
  rfl

theorem energySuperLevelSet_anti {N P : ℕ} {γ : ℕ → ℝ} (hξ : 0 ≤ pSpinCovSeries γ 1)
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (G : DisorderSpace N P) :
    energySuperLevelSet γ β₂ G ⊆ energySuperLevelSet γ β₁ G := fun _ hσ ↦
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβ hξ) (Nat.cast_nonneg N)).trans hσ

/-- Near-typical energy level set $S_{\beta, \varepsilon}(G) = \{\sigma : |H_N(\sigma; G) /
(N \xi(1) \beta) - 1| \le \varepsilon\}$. -/
def energyNearLevelSet {N P : ℕ} (γ : ℕ → ℝ) (β ε : ℝ) (G : DisorderSpace N P) :
    Set (Fin N → Bool) :=
  {σ : Fin N → Bool | |hamiltonian γ G σ / ((N : ℝ) * pSpinCovSeries γ 1 * β) - 1| ≤ ε}

lemma energyNearLevelSet_def {N P : ℕ} (γ : ℕ → ℝ) (β ε : ℝ) (G : DisorderSpace N P) :
    energyNearLevelSet γ β ε G =
      {σ : Fin N → Bool | |hamiltonian γ G σ / ((N : ℝ) * pSpinCovSeries γ 1 * β) - 1| ≤ ε} := by
  rfl

@[simp, grind =] lemma mem_energyNearLevelSet_iff {N P : ℕ} {γ : ℕ → ℝ} {β ε : ℝ}
    {G : DisorderSpace N P} {σ : Fin N → Bool} :
    σ ∈ energyNearLevelSet γ β ε G ↔
      |hamiltonian γ G σ / ((N : ℝ) * pSpinCovSeries γ 1 * β) - 1| ≤ ε := by rfl

/-! ### Standard normal quantile and thresholds $\bar{\beta}_d$, $\beta_c$ -/

/-- Standard normal cumulative distribution function $\Phi(x) = 1 - Q(x)$. -/
def stdNormalCDF (x : ℝ) : ℝ :=
  1 - gaussianQ x

lemma stdNormalCDF_def (x : ℝ) : stdNormalCDF x = 1 - gaussianQ x := by rfl

theorem strictMono_stdNormalCDF : StrictMono stdNormalCDF := fun x y h ↦ by
  rw [stdNormalCDF_def, stdNormalCDF_def]
  exact sub_lt_sub_left (strictAnti_gaussianQ h) 1

theorem continuous_stdNormalCDF : Continuous stdNormalCDF := by
  have heq : stdNormalCDF = fun x ↦ 1 - gaussianQ x := funext stdNormalCDF_def
  rw [heq]
  exact continuous_const.sub continuous_gaussianQ

/-- Standard normal quantile $\Phi^{-1}(p)$ selected as the unique solution $x$ of $\Phi(x) = p$
for $p \in (0, 1)$ (and $0$ outside $(0, 1)$). -/
def stdNormalQuantile (p : ℝ) : ℝ :=
  if p ∈ Ioo (0 : ℝ) 1 then Classical.epsilon (fun x : ℝ ↦ stdNormalCDF x = p) else 0

lemma stdNormalQuantile_def (p : ℝ) :
    stdNormalQuantile p =
      if p ∈ Ioo (0 : ℝ) 1 then Classical.epsilon (fun x : ℝ ↦ stdNormalCDF x = p) else 0 := by rfl

private lemma exists_stdNormalCDF_eq {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃ x : ℝ, stdNormalCDF x = p := by
  have heq : stdNormalCDF = fun x ↦ 1 - gaussianQ x := funext stdNormalCDF_def
  have hbot : Tendsto stdNormalCDF atBot (𝓝 0) := by
    rw [heq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_gaussianQ_atBot
  have htop : Tendsto stdNormalCDF atTop (𝓝 1) := by
    rw [heq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_gaussianQ_atTop
  obtain ⟨a, ha⟩ := (hbot.eventually (gt_mem_nhds hp.1)).exists
  obtain ⟨b, hb⟩ := (htop.eventually (lt_mem_nhds hp.2)).exists
  have hab : a ≤ b := by
    by_contra hlt
    push Not at hlt
    linarith [strictMono_stdNormalCDF hlt]
  obtain ⟨x, _, hx⟩ :=
    intermediate_value_Icc hab continuous_stdNormalCDF.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨x, hx⟩

@[simp, grind =] theorem stdNormalCDF_stdNormalQuantile {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    stdNormalCDF (stdNormalQuantile p) = p := by
  rw [stdNormalQuantile_def]
  split_ifs
  exact Classical.epsilon_spec (exists_stdNormalCDF_eq hp)

@[simp, grind =] theorem gaussianQ_stdNormalQuantile {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    gaussianQ (stdNormalQuantile p) = 1 - p := by
  have h := stdNormalCDF_stdNormalQuantile hp
  rw [stdNormalCDF_def] at h
  linarith

theorem stdNormalQuantile_stdNormalCDF (x : ℝ) :
    stdNormalQuantile (stdNormalCDF x) = x := by
  have hx : stdNormalCDF x ∈ Ioo (0 : ℝ) 1 := by
    rw [stdNormalCDF_def]
    exact ⟨sub_pos.mpr (gaussianQ_lt_one x), sub_lt_self 1 (gaussianQ_pos x)⟩
  exact strictMono_stdNormalCDF.injective (by rw [stdNormalCDF_stdNormalQuantile hx])

theorem strictMonoOn_stdNormalQuantile : StrictMonoOn stdNormalQuantile (Ioo (0 : ℝ) 1) := by
  intro p₁ hp₁ p₂ hp₂ hp
  by_contra hle
  push Not at hle
  have hcdf := strictMono_stdNormalCDF.monotone hle
  rw [stdNormalCDF_stdNormalQuantile hp₁, stdNormalCDF_stdNormalQuantile hp₂] at hcdf
  linarith

theorem continuousOn_stdNormalQuantile : ContinuousOn stdNormalQuantile (Ioo (0 : ℝ) 1) := by
  intro p hp
  rw [ContinuousWithinAt]
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have ha_lt : stdNormalCDF a < p := by
      rw [← stdNormalCDF_stdNormalQuantile hp]
      exact strictMono_stdNormalCDF ha
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (max_lt hp.1 ha_lt) hp.2)] with q hq
    have hq_mem : q ∈ Ioo (0 : ℝ) 1 := ⟨(le_max_left _ _).trans_lt hq.1, hq.2⟩
    have hcdf_lt : stdNormalCDF a < stdNormalCDF (stdNormalQuantile q) := by
      rw [stdNormalCDF_stdNormalQuantile hq_mem]
      exact (le_max_right _ _).trans_lt hq.1
    exact strictMono_stdNormalCDF.lt_iff_lt.mp hcdf_lt
  · have hb_gt : p < stdNormalCDF b := by
      rw [← stdNormalCDF_stdNormalQuantile hp]
      exact strictMono_stdNormalCDF hb
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hp.1 (lt_min hp.2 hb_gt))] with q hq
    have hq_mem : q ∈ Ioo (0 : ℝ) 1 := ⟨hq.1, hq.2.trans_le (min_le_left _ _)⟩
    have hcdf_lt : stdNormalCDF (stdNormalQuantile q) < stdNormalCDF b := by
      rw [stdNormalCDF_stdNormalQuantile hq_mem]
      exact hq.2.trans_le (min_le_right _ _)
    exact strictMono_stdNormalCDF.lt_iff_lt.mp hcdf_lt

theorem stdNormalQuantile_pos_of_gt_half {p : ℝ} (hp_lo : 1 / 2 < p) (hp_hi : p < 1) :
    0 < stdNormalQuantile p := by
  have hp_mem : p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hp_hi⟩
  have h0 : stdNormalCDF 0 = 1 / 2 := by rw [stdNormalCDF_def, gaussianQ_zero]; norm_num
  have hlt : stdNormalCDF 0 < stdNormalCDF (stdNormalQuantile p) := by
    rw [h0, stdNormalCDF_stdNormalQuantile hp_mem]; exact hp_lo
  exact strictMono_stdNormalCDF.lt_iff_lt.mp hlt

/-- Soft-OGP inverse-temperature threshold
$\bar{\beta}_d = \inf_{q \in (0, 1)} \frac{2\sqrt{\xi'(1)}\,\varphi(\Phi^{-1}((1+q)/2))}{\xi(1) -
\xi(q)}$. -/
def upperDynThreshold (γ : ℕ → ℝ) : ℝ :=
  sInf ((fun q : ℝ ↦
    2 * Real.sqrt (pSpinCovDeriv γ 1) *
      gaussianPDFReal 0 1 (stdNormalQuantile ((1 + q) / 2)) /
      (pSpinCovSeries γ 1 - pSpinCovSeries γ q)) '' Ioo (0 : ℝ) 1)

lemma upperDynThreshold_def (γ : ℕ → ℝ) :
    upperDynThreshold γ =
      sInf ((fun q : ℝ ↦
        2 * Real.sqrt (pSpinCovDeriv γ 1) *
          gaussianPDFReal 0 1 (stdNormalQuantile ((1 + q) / 2)) /
          (pSpinCovSeries γ 1 - pSpinCovSeries γ q)) '' Ioo (0 : ℝ) 1) := by rfl

theorem upperDynThreshold_nonneg {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ) :
    0 ≤ upperDynThreshold γ := by
  rw [upperDynThreshold_def]
  refine le_csInf (nonempty_Ioo.mpr zero_lt_one |>.image _) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
    (gaussianPDFReal_nonneg 0 1 _)) (hγ.covSeries_one_sub_pos hq.1.le hq.2).le

theorem upperDynThreshold_le_of_mem {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    upperDynThreshold γ ≤
      2 * Real.sqrt (pSpinCovDeriv γ 1) *
        gaussianPDFReal 0 1 (stdNormalQuantile ((1 + q) / 2)) /
        (pSpinCovSeries γ 1 - pSpinCovSeries γ q) := by
  rw [upperDynThreshold_def]
  refine csInf_le ⟨0, ?_⟩ ⟨q, hq, rfl⟩
  rintro _ ⟨r, hr, rfl⟩
  exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
    (gaussianPDFReal_nonneg 0 1 _)) (hγ.covSeries_one_sub_pos hr.1.le hr.2).le

/-- Predicate that the expected normalized free energy converges to its annealed value
$\beta^2 \xi(1) / 2 + \log 2$ as $N \to \infty$. -/
def HasAnnealedFreeEnergyLimit (P : ℕ) (γ : ℕ → ℝ) (β : ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦ freeEnergy N P γ β) atTop
    (𝓝 (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2))

lemma hasAnnealedFreeEnergyLimit_def (P : ℕ) (γ : ℕ → ℝ) (β : ℝ) :
    HasAnnealedFreeEnergyLimit P γ β =
      Tendsto (fun N : ℕ ↦ freeEnergy N P γ β) atTop
        (𝓝 (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)) := by rfl

@[simp, grind =] lemma hasAnnealedFreeEnergyLimit_iff {P : ℕ} {γ : ℕ → ℝ} {β : ℝ} :
    HasAnnealedFreeEnergyLimit P γ β ↔
      Tendsto (fun N : ℕ ↦ freeEnergy N P γ β) atTop
        (𝓝 (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2)) := by rfl

/-- Static replica-symmetry-breaking critical inverse temperature $\beta_c$, defined as the
supremum of $\beta \ge 0$ at which the free energy converges to its annealed value. -/
def criticalInvTemp (P : ℕ) (γ : ℕ → ℝ) : ℝ :=
  sSup {β : ℝ | 0 ≤ β ∧ HasAnnealedFreeEnergyLimit P γ β}

lemma criticalInvTemp_def (P : ℕ) (γ : ℕ → ℝ) :
    criticalInvTemp P γ = sSup {β : ℝ | 0 ≤ β ∧ HasAnnealedFreeEnergyLimit P γ β} := by rfl

/-! ### Planted and null joint distributions $\nu_{\mathrm{pl}}$ and $\nu_{\mathrm{rd}}$ -/

/-- Joint sample space $\Omega = \mathbb{R}^M \times \mathbb{R}^M \times \{-1, +1\}^N$ of triplets
$(\mathbf{G}, \mathbf{G}_\tau, \boldsymbol{\sigma})$. -/
abbrev TripleSpace (N P : ℕ) : Type :=
  DisorderSpace N P × DisorderSpace N P × (Fin N → Bool)

/-- Uniform probability measure $2^{-N} \sum_{\sigma} \delta_\sigma$ on $\{-1, +1\}^N$. -/
def uniformSpinMeasure (N : ℕ) : Measure (Fin N → Bool) :=
  ∑ σ : Fin N → Bool, ((2 : ℝ≥0∞) ^ N)⁻¹ • Measure.dirac σ

lemma uniformSpinMeasure_def (N : ℕ) :
    uniformSpinMeasure N = ∑ σ : Fin N → Bool, ((2 : ℝ≥0∞) ^ N)⁻¹ • Measure.dirac σ := by rfl

instance instIsProbabilityMeasureUniformSpinMeasure (N : ℕ) :
    IsProbabilityMeasure (uniformSpinMeasure N) := by
  refine ⟨?_⟩
  rw [uniformSpinMeasure_def, ← Measure.sum_fintype, Measure.sum_apply_of_countable, tsum_fintype]
  have hcancel : (2 : ℝ≥0∞) ^ N * ((2 : ℝ≥0∞) ^ N)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (pow_ne_zero N two_ne_zero) (by finiteness)
  simpa using hcancel

/-- Planted joint distribution $\nu_{\mathrm{pl}}$ of $(\mathbf{G}, \mathbf{G}_\tau, \sigma)$,
where $\sigma \sim \mathrm{Unif}(\{-1, +1\}^N)$, $\tilde{\mathbf{G}}, \mathbf{G}' \sim
\mathcal{N}(0, I_M)$ i.i.d., $\mathbf{G} = \beta \Phi_\gamma(\sigma) + \tilde{\mathbf{G}}$, and
$\mathbf{G}_\tau = I_\tau(\mathbf{G}, \mathbf{G}')$. -/
def plantedMeasure {N P : ℕ} (γ : ℕ → ℝ) (β τ : ℝ) : Measure (TripleSpace N P) :=
  ((uniformSpinMeasure N).prod
    ((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P)))).map
    (fun t : (Fin N → Bool) × (DisorderSpace N P × DisorderSpace N P) ↦
      let G := β • spinFeature (P := P) γ t.1 + t.2.1
      (G, gaussianCorrInterp τ G t.2.2, t.1))

lemma plantedMeasure_def {N P : ℕ} (γ : ℕ → ℝ) (β τ : ℝ) :
    plantedMeasure γ β τ =
      ((uniformSpinMeasure N).prod
        ((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P)))).map
        (fun t : (Fin N → Bool) × (DisorderSpace N P × DisorderSpace N P) ↦
          let G := β • spinFeature (P := P) γ t.1 + t.2.1
          (G, gaussianCorrInterp τ G t.2.2, t.1)) := by rfl

/-- Null (random) joint distribution $\nu_{\mathrm{rd}}$ of $(\mathbf{G}, \mathbf{G}_\tau, \sigma)$,
where $(\mathbf{G}, \mathbf{G}') \sim \mathcal{N}(0, I_M)^{\otimes 2}$, $\mathbf{G}_\tau =
I_\tau(\mathbf{G}, \mathbf{G}')$, and $\sigma \mid \mathbf{G} \sim \mu_{\beta, \mathbf{G}}$. -/
def nullMeasure {N P : ℕ} (γ : ℕ → ℝ) (β τ : ℝ) : Measure (TripleSpace N P) :=
  ((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))).bind
    (fun p : DisorderSpace N P × DisorderSpace N P ↦
      (gibbsMeasure γ β p.1).map (fun σ : Fin N → Bool ↦
        (p.1, gaussianCorrInterp τ p.1 p.2, σ)))

lemma nullMeasure_def {N P : ℕ} (γ : ℕ → ℝ) (β τ : ℝ) :
    nullMeasure γ β τ =
      ((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))).bind
        (fun p : DisorderSpace N P × DisorderSpace N P ↦
          (gibbsMeasure γ β p.1).map (fun σ : Fin N → Bool ↦
            (p.1, gaussianCorrInterp τ p.1 p.2, σ))) := by rfl

end Papers.arxiv_2412_03511
