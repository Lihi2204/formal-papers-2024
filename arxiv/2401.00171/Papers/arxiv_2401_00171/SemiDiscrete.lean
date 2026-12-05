module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio V. Difonzo, Sabrina F. Pellegrino,
   "Convergence Analysis of a Spectral Numerical Method for a Peridynamic Formulation of
   Richards' Equation", arXiv:2401.00171, https://arxiv.org/abs/2401.00171. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio V. Difonzo, Sabrina F. Pellegrino,
"Convergence Analysis of a Spectral Numerical Method for a Peridynamic Formulation of Richards'
Equation", arXiv:2401.00171 (v1), https://arxiv.org/abs/2401.00171. Original paper copyright (c)
2023 Fabio V. Difonzo, Sabrina F. Pellegrino, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_00171/README.md.
-/

public import PaperLib.NumericalAnalysis.Spectral.ChebyshevSpectral.WeightedSobolev
public import Papers.arxiv_2401_00171.Model

import Mathlib.Analysis.ODE.Gronwall

/-!
# Semi-Discrete Chebyshev Spectral Discretization and Convergence Rate

This module formalizes the spectral projection approximation estimate and semi-discrete convergence
analysis of Section 2 of Difonzo and Pellegrino
(arXiv:2401.00171v1) under standard Lean axioms:

1. **Chebyshev spectral Sobolev scale $H^s_w([-1, 1])$ ($s \ge 0$)**:
   Fourier--Chebyshev orthonormal coefficients `chebyshevFourierCoeff`, spectral regularity
   `HasSpectralSobolevReg s u`, and weighted spectral Sobolev norm `spectralSobolevNorm s u`
   built on the orthonormal Chebyshev Hilbert basis `TauCeti.normalizedChebyshevTLp ℝ`.
2. **Spectral projection error estimate (`spectralSobolevNorm_sub_chebyshevProjector_le`, Lemma 2.2
   `\label{lm:sobolev}`, `\eqref{eq:sobolev}`)**:
   for all real $0 \le \mu \le s$ and integers $N \ge 1$,
   $\|u - P_N u\|_{H^\mu_w} \le N^{-(s - \mu)} \|u\|_{H^s_w}$, together with the discrete inverse
   inequality `spectralSobolevNorm_chebyshevProjector_le` on the polynomial subspace $S_N$.
3. **Semi-discrete Chebyshev Galerkin scheme (`IsSemiDiscreteSolution`, `\eqref{eq:schemePN}`--
   `\eqref{eq:BC-PN}`)**:
   global existence and uniqueness (`existsUnique_semiDiscreteSolution`) of the projected evolution
   $\partial_t \theta^N = P_N \mathcal{L}(\theta^N) + P_N S$ with $\theta^N(0) = P_N \theta^0$ in
   $S_N$.
4. **Semi-discrete convergence rate (`semiDiscrete_l2_convergence_rate` and
   `semiDiscrete_spectralH1_convergence_rate`, Theorem 2.3 `\label{th:convergence-semi}`,
   `\eqref{eq:order_conv}`)**:
   Gronwall error estimates establishing $O(N^{-s})$ convergence in $L^2_w([-1, 1])$ and
   $O(N^{-(s-1)})$ convergence in $X_1 = C^0([0, T]; H^1_w([-1, 1]))$ for all $s \ge 1$.

## Main declarations

* `Papers.arxiv_2401_00171.chebyshevFourierCoeff`,
  `Papers.arxiv_2401_00171.HasSpectralSobolevReg`,
  `Papers.arxiv_2401_00171.spectralSobolevNorm`: orthonormal Fourier--Chebyshev coefficients and
  Chebyshev-weighted fractional Sobolev scale $H^s_w([-1, 1])$ for real $s \ge 0$.
* `Papers.arxiv_2401_00171.spectralSobolevNorm_sub_chebyshevProjector_le`: Canuto--Quarteroni
  spectral projection bound $\|u - P_N u\|_{H^\mu_w} \le N^{-(s - \mu)} \|u\|_{H^s_w}$
  (`\label{lm:sobolev}`, `\eqref{eq:sobolev}`).
* `Papers.arxiv_2401_00171.IsSemiDiscreteSolution` and
  `Papers.arxiv_2401_00171.existsUnique_semiDiscreteSolution`: semi-discrete projected evolution
  `\eqref{eq:schemePN}`--`\eqref{eq:BC-PN}` and global existence/uniqueness in $S_N$.
* `Papers.arxiv_2401_00171.semiDiscrete_l2_convergence_rate` and
  `Papers.arxiv_2401_00171.semiDiscrete_spectralH1_convergence_rate`: $O(N^{-s})$ and
  $O(N^{-(s-1)})$ convergence rates of the semi-discrete scheme (`\label{th:convergence-semi}`,
  `\eqref{eq:order_conv}`).

## Source correspondence

* Section 2:
  - Lemma 2.2 (`\label{lm:sobolev}`, `\eqref{eq:sobolev}`, lines 328--335):
    `spectralSobolevNorm_sub_chebyshevProjector_le`.
  - Semi-discrete scheme (`\eqref{eq:schemePN}`--`\eqref{eq:BC-PN}`, lines 302--316):
    `IsSemiDiscreteSolution`, `existsUnique_semiDiscreteSolution`.
  - Theorem 2.3 (`\label{th:convergence-semi}`, `\eqref{eq:order_conv}`, lines 338--347):
    `semiDiscrete_l2_convergence_rate`, `semiDiscrete_spectralH1_convergence_rate`.

## Formalization Notes

See `README.md#formalization-notes` (Section 1 on Dirichlet boundary traces vs. the
$P_N$-projected ODE evolution `\eqref{eq:schemePN}`--`\eqref{eq:initial_scheme}`).
-/

@[expose] public section

open MeasureTheory Polynomial.Chebyshev PaperLib.Polynomial.Chebyshev
open scoped RealInnerProductSpace NNReal Topology

namespace Papers.arxiv_2401_00171

/-! ### 1. Orthonormal Fourier--Chebyshev Coefficients and Spectral Sobolev Scale -/

/-- The $k$-th orthonormal Fourier--Chebyshev coefficient
$\tilde{u}_k = \langle \psi_k, u \rangle_{L^2_w}$ of $u \in L^2_w([-1, 1])$. -/
noncomputable def chebyshevFourierCoeff (u : Lp ℝ 2 measureT) (k : ℕ) : ℝ :=
  inner ℝ (TauCeti.normalizedChebyshevTLp ℝ k) u

theorem chebyshevFourierCoeff_def (u : Lp ℝ 2 measureT) (k : ℕ) :
    chebyshevFourierCoeff u k = inner ℝ (TauCeti.normalizedChebyshevTLp ℝ k) u :=
  rfl

@[simp]
theorem chebyshevFourierCoeff_zero (k : ℕ) : chebyshevFourierCoeff 0 k = 0 := by
  simp [chebyshevFourierCoeff_def]

@[simp]
theorem chebyshevFourierCoeff_add (u v : Lp ℝ 2 measureT) (k : ℕ) :
    chebyshevFourierCoeff (u + v) k = chebyshevFourierCoeff u k + chebyshevFourierCoeff v k := by
  simp [chebyshevFourierCoeff_def, inner_add_right]

@[simp]
theorem chebyshevFourierCoeff_sub (u v : Lp ℝ 2 measureT) (k : ℕ) :
    chebyshevFourierCoeff (u - v) k = chebyshevFourierCoeff u k - chebyshevFourierCoeff v k := by
  simp [chebyshevFourierCoeff_def, inner_sub_right]

@[simp]
theorem chebyshevFourierCoeff_smul (a : ℝ) (u : Lp ℝ 2 measureT) (k : ℕ) :
    chebyshevFourierCoeff (a • u) k = a * chebyshevFourierCoeff u k := by
  simp [chebyshevFourierCoeff_def, inner_smul_right]

/-- The $k$-th Fourier--Chebyshev coefficient of the $L^2_w$-orthogonal projection $P_N u$
retains modes $k \le N$ and annihilates modes $k > N$. -/
theorem chebyshevFourierCoeff_chebyshevProjector (N : ℕ) (u : Lp ℝ 2 measureT) (k : ℕ) :
    chebyshevFourierCoeff (chebyshevProjector N u) k =
      if k ≤ N then chebyshevFourierCoeff u k else 0 := by
  rw [chebyshevFourierCoeff_def, chebyshevProjector_eq_sum_normalized, inner_sum]
  have horth : ∀ j ∈ Finset.range (N + 1),
      inner ℝ (TauCeti.normalizedChebyshevTLp ℝ k)
        (inner ℝ (TauCeti.normalizedChebyshevTLp ℝ j) u •
          TauCeti.normalizedChebyshevTLp ℝ j) =
      if j = k then chebyshevFourierCoeff u k else 0 := by
    intro j _
    rw [inner_smul_right, TauCeti.inner_normalizedChebyshevTLp_real]
    by_cases hkj : k = j
    · subst hkj
      simp [chebyshevFourierCoeff_def]
    · have hjk : j ≠ k := Ne.symm hkj
      simp [hkj, hjk]
  rw [Finset.sum_congr rfl horth, Finset.sum_ite_eq']
  by_cases hk : k ≤ N
  · have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    simp [hmem, hk]
  · have hnmem : k ∉ Finset.range (N + 1) := by simp [hk]
    simp [hnmem, hk]

/-- Fourier--Chebyshev coefficients of the projection residual $u - P_N u$. -/
theorem chebyshevFourierCoeff_sub_chebyshevProjector (N : ℕ) (u : Lp ℝ 2 measureT) (k : ℕ) :
    chebyshevFourierCoeff (u - chebyshevProjector N u) k =
      if k ≤ N then 0 else chebyshevFourierCoeff u k := by
  rw [chebyshevFourierCoeff_sub, chebyshevFourierCoeff_chebyshevProjector]
  split_ifs <;> ring

/-- Spectral Sobolev regularity predicate $u \in H^s_w([-1, 1])$ for real order $s \ge 0$,
defined by summability of $\sum_{k=0}^\infty (1 + k^2)^s |\tilde{u}_k|^2$. -/
def HasSpectralSobolevReg (s : ℝ) (u : Lp ℝ 2 measureT) : Prop :=
  Summable (fun k : ℕ ↦ (1 + (k : ℝ) ^ 2) ^ s * (chebyshevFourierCoeff u k) ^ 2)

theorem hasSpectralSobolevReg_iff (s : ℝ) (u : Lp ℝ 2 measureT) :
    HasSpectralSobolevReg s u ↔
      Summable (fun k : ℕ ↦ (1 + (k : ℝ) ^ 2) ^ s * (chebyshevFourierCoeff u k) ^ 2) :=
  Iff.rfl

/-- Squared spectral Sobolev norm
$\|u\|_{H^s_w}^2 = \sum_{k=0}^\infty (1 + k^2)^s |\tilde{u}_k|^2$. -/
noncomputable def spectralSobolevNormSq (s : ℝ) (u : Lp ℝ 2 measureT) : ℝ :=
  ∑' k : ℕ, (1 + (k : ℝ) ^ 2) ^ s * (chebyshevFourierCoeff u k) ^ 2

/-- Chebyshev-weighted spectral Sobolev norm $\|u\|_{H^s_w}$ for real order $s \ge 0$. -/
noncomputable def spectralSobolevNorm (s : ℝ) (u : Lp ℝ 2 measureT) : ℝ :=
  Real.sqrt (spectralSobolevNormSq s u)

theorem spectralSobolevNorm_def (s : ℝ) (u : Lp ℝ 2 measureT) :
    spectralSobolevNorm s u = Real.sqrt (spectralSobolevNormSq s u) :=
  rfl

theorem spectralSobolevNorm_nonneg (s : ℝ) (u : Lp ℝ 2 measureT) :
    0 ≤ spectralSobolevNorm s u :=
  Real.sqrt_nonneg _

theorem spectralSobolevNormSq_nonneg (s : ℝ) (u : Lp ℝ 2 measureT) :
    0 ≤ spectralSobolevNormSq s u := by
  refine tsum_nonneg fun k ↦ ?_
  have hbase : 0 ≤ 1 + (k : ℝ) ^ 2 := by positivity
  exact mul_nonneg (Real.rpow_nonneg hbase s) (sq_nonneg _)

/-- At order $s = 0$, every $u \in L^2_w([-1, 1])$ has `HasSpectralSobolevReg 0 u` and
$\|u\|_{H^0_w} = \|u\|_{L^2_w}$. -/
theorem hasSpectralSobolevReg_zero (u : Lp ℝ 2 measureT) :
    HasSpectralSobolevReg 0 u := by
  have hsum : HasSum (fun k : ℕ ↦ ‖inner ℝ (TauCeti.normalizedChebyshevTLp ℝ k) u‖ ^ 2)
      (‖u‖ ^ 2) := by
    simpa only [TauCeti.coe_chebyshevTHilbertBasis] using
      (TauCeti.chebyshevTHilbertBasis ℝ).hasSum_norm_sq_inner u
  refine hsum.summable.congr fun k ↦ ?_
  simp [chebyshevFourierCoeff_def, Real.norm_eq_abs, sq_abs]

theorem spectralSobolevNormSq_zero (u : Lp ℝ 2 measureT) :
    spectralSobolevNormSq 0 u = ‖u‖ ^ 2 := by
  have hsum : HasSum (fun k : ℕ ↦ ‖inner ℝ (TauCeti.normalizedChebyshevTLp ℝ k) u‖ ^ 2)
      (‖u‖ ^ 2) := by
    simpa only [TauCeti.coe_chebyshevTHilbertBasis] using
      (TauCeti.chebyshevTHilbertBasis ℝ).hasSum_norm_sq_inner u
  rw [spectralSobolevNormSq, ← hsum.tsum_eq]
  congr 1; ext k
  simp [chebyshevFourierCoeff_def, Real.norm_eq_abs, sq_abs]

@[simp]
theorem spectralSobolevNorm_zero (u : Lp ℝ 2 measureT) :
    spectralSobolevNorm 0 u = ‖u‖ := by
  rw [spectralSobolevNorm_def, spectralSobolevNormSq_zero, Real.sqrt_sq (norm_nonneg _)]

/-- Monotonicity of spectral Sobolev regularity and norms for $0 \le \mu \le s$. -/
theorem hasSpectralSobolevReg_mono {μ s : ℝ} (hμs : μ ≤ s) {u : Lp ℝ 2 measureT}
    (hu : HasSpectralSobolevReg s u) : HasSpectralSobolevReg μ u := by
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hu
  · exact mul_nonneg (Real.rpow_nonneg (by positivity) μ) (sq_nonneg _)
  · have hge1 : 1 ≤ 1 + (k : ℝ) ^ 2 := by linarith [sq_nonneg (k : ℝ)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hge1 hμs) (sq_nonneg _)

theorem spectralSobolevNorm_mono {μ s : ℝ} (hμs : μ ≤ s) {u : Lp ℝ 2 measureT}
    (hu : HasSpectralSobolevReg s u) :
    spectralSobolevNorm μ u ≤ spectralSobolevNorm s u := by
  rw [spectralSobolevNorm_def, spectralSobolevNorm_def]
  refine Real.sqrt_le_sqrt ?_
  refine Summable.tsum_le_tsum (fun k ↦ ?_) (hasSpectralSobolevReg_mono hμs hu) hu
  have hge1 : 1 ≤ 1 + (k : ℝ) ^ 2 := by linarith [sq_nonneg (k : ℝ)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hge1 hμs) (sq_nonneg _)

theorem norm_le_spectralSobolevNorm {s : ℝ} (hs : 0 ≤ s) {u : Lp ℝ 2 measureT}
    (hu : HasSpectralSobolevReg s u) :
    ‖u‖ ≤ spectralSobolevNorm s u := by
  simpa only [spectralSobolevNorm_zero] using spectralSobolevNorm_mono hs hu

/-- Spectral inverse inequality on the polynomial subspace $S_N$: for any $p \in S_N$ and
$s \ge 0$, $\|p\|_{H^s_w} \le (1 + N^2)^{s/2} \|p\|_{L^2_w}$. -/
theorem hasSpectralSobolevReg_of_mem_chebyshevSubspace {N : ℕ} (s : ℝ)
    {p : Lp ℝ 2 measureT} (hp : p ∈ chebyshevSubspace N) :
    HasSpectralSobolevReg s p := by
  have hproj : chebyshevProjector N p = p := chebyshevProjector_eq_self_of_mem N hp
  refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  have hk_not : ¬ k ≤ N := not_le.mpr (Nat.lt_of_succ_le hk)
  rw [← hproj, chebyshevFourierCoeff_chebyshevProjector]
  simp [hk_not]

theorem spectralSobolevNorm_le_of_mem_chebyshevSubspace {N : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {p : Lp ℝ 2 measureT} (hp : p ∈ chebyshevSubspace N) :
    spectralSobolevNorm s p ≤ (1 + (N : ℝ) ^ 2) ^ (s / 2) * ‖p‖ := by
  have hproj : chebyshevProjector N p = p := chebyshevProjector_eq_self_of_mem N hp
  have h1N : 1 ≤ 1 + (N : ℝ) ^ 2 := by linarith [sq_nonneg (N : ℝ)]
  have hsum : spectralSobolevNormSq s p ≤ (1 + (N : ℝ) ^ 2) ^ s * ‖p‖ ^ 2 := by
    rw [spectralSobolevNormSq, ← spectralSobolevNormSq_zero p, spectralSobolevNormSq,
      ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      (hasSpectralSobolevReg_of_mem_chebyshevSubspace s hp)
      ((hasSpectralSobolevReg_zero p).mul_left _)
    by_cases hk : k ≤ N
    · have hk_le : 1 + (k : ℝ) ^ 2 ≤ 1 + (N : ℝ) ^ 2 := by
        have hk' : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hrpow := Real.rpow_le_rpow (by positivity) hk_le hs
      simp only [Real.rpow_zero, one_mul]
      calc (1 + (k : ℝ) ^ 2) ^ s * chebyshevFourierCoeff p k ^ 2
        _ ≤ (1 + (N : ℝ) ^ 2) ^ s * chebyshevFourierCoeff p k ^ 2 :=
            mul_le_mul_of_nonneg_right hrpow (sq_nonneg _)
    · rw [← hproj, chebyshevFourierCoeff_chebyshevProjector]
      simp [hk]
  rw [spectralSobolevNorm_def]
  calc Real.sqrt (spectralSobolevNormSq s p)
    _ ≤ Real.sqrt ((1 + (N : ℝ) ^ 2) ^ s * ‖p‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt ((1 + (N : ℝ) ^ 2) ^ s) * Real.sqrt (‖p‖ ^ 2) :=
        Real.sqrt_mul (Real.rpow_nonneg (by positivity) s) _
    _ = (1 + (N : ℝ) ^ 2) ^ (s / 2) * ‖p‖ := by
        have hexp : s * ((1 : ℝ) / 2) = s / 2 := by ring
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), hexp,
          Real.sqrt_sq (norm_nonneg _)]

/-! ### 2. Canuto--Quarteroni Spectral Projection Estimate -/

/-- **Lemma 2.2 (`\label{lm:sobolev}`, `\eqref{eq:sobolev}`)**: for any real $0 \le \mu \le s$, any
integer $N \ge 1$, and any $u \in H^s_w([-1, 1])$, the $L^2_w$-orthogonal projection $P_N u$
satisfies
$$\|u - P_N u\|_{H^\mu_w([-1, 1])} \le \frac{1}{N^{s - \mu}} \|u\|_{H^s_w([-1, 1])}.$$ -/
theorem spectralSobolevNorm_sub_chebyshevProjector_le {N : ℕ} (hN : 1 ≤ N)
    {μ s : ℝ} (hμs : μ ≤ s) {u : Lp ℝ 2 measureT} (hu : HasSpectralSobolevReg s u) :
    HasSpectralSobolevReg μ (u - chebyshevProjector N u) ∧
      spectralSobolevNorm μ (u - chebyshevProjector N u) ≤
        (1 / (N : ℝ) ^ (s - μ)) * spectralSobolevNorm s u := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hdiff : 0 ≤ s - μ := sub_nonneg.mpr hμs
  have hterm_le : ∀ k : ℕ,
      (1 + (k : ℝ) ^ 2) ^ μ * chebyshevFourierCoeff (u - chebyshevProjector N u) k ^ 2 ≤
        ((1 / (N : ℝ) ^ (s - μ)) ^ 2) *
          ((1 + (k : ℝ) ^ 2) ^ s * chebyshevFourierCoeff u k ^ 2) := by
    intro k
    rw [chebyshevFourierCoeff_sub_chebyshevProjector]
    split_ifs with hk
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact mul_nonneg (sq_nonneg _)
        (mul_nonneg (Real.rpow_nonneg (by positivity) s) (sq_nonneg _))
    · have hk_gt : (N : ℝ) < (k : ℝ) := Nat.cast_lt.mpr (not_le.mp hk)
      have hbase_ge : (N : ℝ) ^ 2 ≤ 1 + (k : ℝ) ^ 2 := by nlinarith
      have hrpow_ge : ((N : ℝ) ^ 2) ^ (s - μ) ≤ (1 + (k : ℝ) ^ 2) ^ (s - μ) :=
        Real.rpow_le_rpow (sq_nonneg _) hbase_ge hdiff
      have hN_sq_rpow : ((N : ℝ) ^ 2) ^ (s - μ) = ((N : ℝ) ^ (s - μ)) ^ 2 := by
        rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul hN_pos.le,
          ← Real.rpow_natCast ((N : ℝ) ^ (s - μ)) 2, ← Real.rpow_mul hN_pos.le]
        ring_nf
      rw [hN_sq_rpow] at hrpow_ge
      have hsplit : (1 + (k : ℝ) ^ 2) ^ s =
          (1 + (k : ℝ) ^ 2) ^ μ * (1 + (k : ℝ) ^ 2) ^ (s - μ) := by
        rw [← Real.rpow_add (by positivity), add_sub_cancel]
      have hpow_pos : 0 < ((N : ℝ) ^ (s - μ)) ^ 2 := sq_pos_of_pos (Real.rpow_pos_of_pos hN_pos _)
      have hcoef : (1 + (k : ℝ) ^ 2) ^ μ ≤
          ((1 / (N : ℝ) ^ (s - μ)) ^ 2) * (1 + (k : ℝ) ^ 2) ^ s := by
        rw [hsplit, one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ hpow_pos]
        calc (1 + (k : ℝ) ^ 2) ^ μ * ((N : ℝ) ^ (s - μ)) ^ 2
          _ ≤ (1 + (k : ℝ) ^ 2) ^ μ * (1 + (k : ℝ) ^ 2) ^ (s - μ) :=
              mul_le_mul_of_nonneg_left hrpow_ge (Real.rpow_nonneg (by positivity) μ)
      calc (1 + (k : ℝ) ^ 2) ^ μ * chebyshevFourierCoeff u k ^ 2
        _ ≤ (((1 / (N : ℝ) ^ (s - μ)) ^ 2) * (1 + (k : ℝ) ^ 2) ^ s) *
              chebyshevFourierCoeff u k ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
        _ = ((1 / (N : ℝ) ^ (s - μ)) ^ 2) *
              ((1 + (k : ℝ) ^ 2) ^ s * chebyshevFourierCoeff u k ^ 2) := by ring
  have hsummable : HasSpectralSobolevReg μ (u - chebyshevProjector N u) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (by positivity) μ) (sq_nonneg _))
      hterm_le (hu.mul_left _)
  refine ⟨hsummable, ?_⟩
  rw [spectralSobolevNorm_def, spectralSobolevNorm_def]
  have htsum : spectralSobolevNormSq μ (u - chebyshevProjector N u) ≤
      ((1 / (N : ℝ) ^ (s - μ)) ^ 2) * spectralSobolevNormSq s u := by
    rw [spectralSobolevNormSq, spectralSobolevNormSq, ← tsum_mul_left]
    exact Summable.tsum_le_tsum hterm_le hsummable (hu.mul_left _)
  calc Real.sqrt (spectralSobolevNormSq μ (u - chebyshevProjector N u))
    _ ≤ Real.sqrt (((1 / (N : ℝ) ^ (s - μ)) ^ 2) * spectralSobolevNormSq s u) :=
        Real.sqrt_le_sqrt htsum
    _ = Real.sqrt ((1 / (N : ℝ) ^ (s - μ)) ^ 2) * Real.sqrt (spectralSobolevNormSq s u) :=
        Real.sqrt_mul (sq_nonneg _) _
    _ = (1 / (N : ℝ) ^ (s - μ)) * Real.sqrt (spectralSobolevNormSq s u) := by
        rw [Real.sqrt_sq (by positivity)]

/-! ### 3. Semi-Discrete Chebyshev Scheme and Convergence Rate -/

/-- Semi-discrete Chebyshev Galerkin/collocation evolution `\eqref{eq:schemePN}`--
`\eqref{eq:initial_scheme}` on `[0, T]` valued in the polynomial subspace $S_N$. -/
def IsSemiDiscreteSolution (N : ℕ) (δ T : ℝ) (K h_m : ℝ → ℝ)
    [IsBoundedLipschitzConstitutive K h_m] (S θ₀ : Lp ℝ 2 measureT)
    (θN : ℝ → Lp ℝ 2 measureT) : Prop :=
  θN 0 = chebyshevProjector N θ₀ ∧
  (∀ t ∈ Set.Icc 0 T, θN t ∈ chebyshevSubspace N) ∧
  ContinuousOn θN (Set.Icc 0 T) ∧
  ∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt θN
      (chebyshevProjector N (peridynamicOpL2 δ K h_m (θN t)) + chebyshevProjector N S)
      (Set.Icc 0 T) t

theorem isSemiDiscreteSolution_iff (N : ℕ) (δ T : ℝ) (K h_m : ℝ → ℝ)
    [IsBoundedLipschitzConstitutive K h_m] (S θ₀ : Lp ℝ 2 measureT)
    (θN : ℝ → Lp ℝ 2 measureT) :
    IsSemiDiscreteSolution N δ T K h_m S θ₀ θN ↔
      θN 0 = chebyshevProjector N θ₀ ∧
      (∀ t ∈ Set.Icc 0 T, θN t ∈ chebyshevSubspace N) ∧
      ContinuousOn θN (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt θN
          (chebyshevProjector N (peridynamicOpL2 δ K h_m (θN t)) + chebyshevProjector N S)
          (Set.Icc 0 T) t :=
  Iff.rfl

/-- Global existence and uniqueness on `[0, T]` of the semi-discrete Chebyshev projected evolution
`\eqref{eq:schemePN}`--`\eqref{eq:initial_scheme}` in $S_N$. -/
theorem existsUnique_semiDiscreteSolution (N : ℕ) {δ T : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hT : 0 < T) (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    (S θ₀ : Lp ℝ 2 measureT) :
    ∃! θN : C(Set.Icc 0 T, chebyshevSubspace N),
      θN ⟨0, ⟨le_rfl, hT.le⟩⟩ = chebyshevProjectorSub N θ₀ ∧
      ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T),
        HasDerivWithinAt (fun τ ↦ (θN (Set.projIcc 0 T hT.le τ) : Lp ℝ 2 measureT))
          (chebyshevProjector N (peridynamicOpL2 δ K h_m (θN ⟨t, ht⟩)) + chebyshevProjector N S)
          (Set.Icc 0 T) t := by
  obtain ⟨C_bd, hC_bd0, hC_bd⟩ := exists_norm_peridynamicOpL2_le hδ₀ hδ₁ K h_m
  obtain ⟨L_lip, hL_lip⟩ := exists_lipschitzWith_peridynamicOpL2 hδ₀ hδ₁ K h_m
  let Psub := (chebyshevSubspace N).orthogonalProjectionOnto
  let f : ℝ → chebyshevSubspace N → chebyshevSubspace N := fun _ u ↦
    Psub (peridynamicOpL2 δ K h_m (u : Lp ℝ 2 measureT)) + Psub S
  let L_rhs : ℝ≥0 := ⟨C_bd + ‖S‖, by positivity⟩
  let a : ℝ≥0 := ⟨(C_bd + ‖S‖) * T, by positivity⟩
  have hcoe_Psub : ∀ v : Lp ℝ 2 measureT, (Psub v : Lp ℝ 2 measureT) = chebyshevProjector N v := by
    intro v
    rw [chebyshevProjector_def]
    rfl
  have hsub_norm : ∀ v : Lp ℝ 2 measureT, ‖Psub v‖ ≤ ‖v‖ := fun v ↦ by
    change ‖(Psub v : Lp ℝ 2 measureT)‖ ≤ ‖v‖
    rw [hcoe_Psub]
    exact norm_chebyshevProjector_le N v
  have hpl : IsPicardLindelof f (⟨0, ⟨le_rfl, hT.le⟩⟩ : Set.Icc 0 T)
      (chebyshevProjectorSub N θ₀) a 0 L_rhs L_lip :=
    { lipschitzOnWith := fun _ _ ↦ LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ by
        simp only [f, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub]
        have hd := hL_lip.dist_le_mul (u : Lp ℝ 2 measureT) (v : Lp ℝ 2 measureT)
        rw [dist_eq_norm, dist_eq_norm] at hd
        exact (hsub_norm _).trans hd
      continuousOn := fun _ _ ↦ continuousOn_const
      norm_le := fun _ _ u _ ↦ by
        calc ‖f 0 u‖ ≤ ‖Psub (peridynamicOpL2 δ K h_m u)‖ +
              ‖Psub S‖ := norm_add_le _ _
          _ ≤ ‖peridynamicOpL2 δ K h_m u‖ + ‖S‖ := add_le_add (hsub_norm _) (hsub_norm _)
          _ ≤ C_bd + ‖S‖ := add_le_add (hC_bd u) le_rfl
      mul_max_le := by
        change (L_rhs : ℝ) * max (T - 0) (0 - 0) ≤ (a : ℝ) - 0
        simp only [sub_zero, max_eq_left hT.le, L_rhs, a]; rfl }
  obtain ⟨α, hα0, hα_deriv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hα_cont : ContinuousOn α (Set.Icc 0 T) :=
    HasDerivWithinAt.continuousOn fun t ht ↦ hα_deriv t ht
  let θ_sol : C(Set.Icc 0 T, chebyshevSubspace N) :=
    ⟨fun t ↦ α t.1, continuousOn_iff_continuous_domRestrict.mp hα_cont⟩
  have heq : Set.EqOn (fun τ ↦ θ_sol (Set.projIcc 0 T hT.le τ)) α (Set.Icc 0 T) := fun τ hτ ↦ by
    change α (Set.projIcc 0 T hT.le τ : Set.Icc 0 T).1 = α τ
    rw [Set.projIcc_of_mem hT.le hτ]
  have h_incl : ∀ {g : ℝ → chebyshevSubspace N} {g' : chebyshevSubspace N} {t : ℝ},
      HasDerivWithinAt g g' (Set.Icc 0 T) t →
      HasDerivWithinAt (fun τ ↦ (g τ : Lp ℝ 2 measureT)) (g' : Lp ℝ 2 measureT) (Set.Icc 0 T) t :=
    fun {_ _ t} hg ↦ (chebyshevSubspace N).subtypeL.hasFDerivAt.comp_hasDerivWithinAt t hg
  refine ⟨θ_sol, ⟨hα0, fun t ht ↦ ?_⟩,
    fun ψ ⟨hψ0, hψ_deriv⟩ ↦ ?_⟩
  · have hder_t := h_incl ((hα_deriv t ht).congr heq (heq ht))
    have hθt : θ_sol ⟨t, ht⟩ = α t := rfl
    rw [hθt]
    simpa only [f, Submodule.coe_add, hcoe_Psub] using hder_t
  ext1 t
  have hψ_ext : Set.EqOn (fun τ ↦ ψ (Set.projIcc 0 T hT.le τ))
      (fun τ ↦ θ_sol (Set.projIcc 0 T hT.le τ)) (Set.Icc 0 T) := by
    refine ODE_solution_unique (v := f) (K := L_lip) (a := 0) (b := T)
      (fun _ ↦ LipschitzWith.of_dist_le_mul fun u v ↦ by
        simp only [f, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub]
        have hd := hL_lip.dist_le_mul (u : Lp ℝ 2 measureT) (v : Lp ℝ 2 measureT)
        rw [dist_eq_norm, dist_eq_norm] at hd
        exact (hsub_norm _).trans hd)
      (ψ.continuous.comp continuous_projIcc).continuousOn
      (fun τ hτ ↦ by
        have hτ_Icc : τ ∈ Set.Icc 0 T := Set.Ico_subset_Icc_self hτ
        have hc := Psub.hasFDerivAt.comp_hasDerivWithinAt τ (hψ_deriv τ hτ_Icc)
        have hfun : (Psub ∘
            fun s ↦ (ψ (Set.projIcc 0 T hT.le s) : Lp ℝ 2 measureT)) =
            fun s ↦ ψ (Set.projIcc 0 T hT.le s) := by
          funext s
          apply Subtype.ext
          rw [Function.comp_apply, hcoe_Psub]
          exact chebyshevProjector_eq_self_of_mem N (ψ _).2
        have hder : Psub
            (chebyshevProjector N (peridynamicOpL2 δ K h_m (ψ ⟨τ, hτ_Icc⟩)) +
              chebyshevProjector N S) =
            Psub (peridynamicOpL2 δ K h_m (ψ ⟨τ, hτ_Icc⟩)) + Psub S := by
          rw [map_add]
          congr 1 <;>
            · apply Subtype.ext
              rw [hcoe_Psub, hcoe_Psub]
              exact chebyshevProjector_eq_self_of_mem N (chebyshevProjector_mem N _)
        rw [hfun, hder] at hc
        have h_mem : Set.Icc 0 T ∈ 𝓝[Set.Ioi τ] τ := by
          refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Set.Iio T, Iio_mem_nhds hτ.2, ?_⟩
          exact fun x ⟨hxb, htx⟩ ↦ ⟨le_trans hτ.1 htx.le, hxb.le⟩
        have hd' := (hc.mono_of_mem_nhdsWithin h_mem).Ici_of_Ioi
        simp only [f, Set.projIcc_of_mem hT.le hτ_Icc] at hd' ⊢
        exact hd')
      (θ_sol.continuous.comp continuous_projIcc).continuousOn
      (fun τ hτ ↦ by
        have hτ_Icc : τ ∈ Set.Icc 0 T := Set.Ico_subset_Icc_self hτ
        have hd := (hα_deriv τ hτ_Icc).congr heq (heq hτ_Icc)
        have h_mem : Set.Icc 0 T ∈ 𝓝[Set.Ioi τ] τ := by
          refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Set.Iio T, Iio_mem_nhds hτ.2, ?_⟩
          exact fun x ⟨hxb, htx⟩ ↦ ⟨le_trans hτ.1 htx.le, hxb.le⟩
        have hd' := (hd.mono_of_mem_nhdsWithin h_mem).Ici_of_Ioi
        simp only [f, Set.projIcc_of_mem hT.le hτ_Icc] at hd' ⊢
        exact hd')
      (by rw [Set.projIcc_of_mem hT.le ⟨le_rfl, hT.le⟩, hψ0]; exact hα0.symm)
  simpa [Set.projIcc_of_mem hT.le t.2] using hψ_ext t.2

private theorem gronwallBound_le_mul_exp {δ K ε x : ℝ}
    (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound δ K ε x ≤ (δ + ε * x) * Real.exp (K * x) := by
  by_cases hK0 : K = 0
  · subst hK0
    rw [gronwallBound_K0]
    simp
  · rw [gronwallBound_of_K_ne_0 hK0]
    have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    have h1 : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
      have h_neg := Real.add_one_le_exp (-(K * x))
      have h_mul := mul_le_mul_of_nonneg_right h_neg (Real.exp_nonneg (K * x))
      rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h_mul
      linarith
    have h2 : ε / K * (Real.exp (K * x) - 1) ≤ ε * x * Real.exp (K * x) := by
      calc ε / K * (Real.exp (K * x) - 1)
        _ ≤ ε / K * (K * x * Real.exp (K * x)) :=
            mul_le_mul_of_nonneg_left h1 (div_nonneg hε hK_pos.le)
        _ = ε * x * Real.exp (K * x) := by field_simp [hK0]
    linarith

/-- $L^2_w([-1, 1])$ error estimate of order $O(N^{-s})$ for the semi-discrete Chebyshev scheme
via Gronwall's lemma and `spectralSobolevNorm_sub_chebyshevProjector_le`. -/
theorem semiDiscrete_l2_convergence_rate {δ T s M_s : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hT : 0 < T) (hs : 0 ≤ s) (hM_s : 0 ≤ M_s)
    (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    {S θ₀ : Lp ℝ 2 measureT} {θ : ℝ → Lp ℝ 2 measureT}
    (hθ : IsStrongL2Solution δ T K h_m S θ₀ θ)
    (hθ₀_reg : HasSpectralSobolevReg s θ₀ ∧ spectralSobolevNorm s θ₀ ≤ M_s)
    (hS_reg : HasSpectralSobolevReg s S ∧ spectralSobolevNorm s S ≤ M_s)
    (hL_reg : ∀ t ∈ Set.Icc 0 T,
      HasSpectralSobolevReg s (peridynamicOpL2 δ K h_m (θ t)) ∧
        spectralSobolevNorm s (peridynamicOpL2 δ K h_m (θ t)) ≤ M_s) :
    ∃ L_lip : ℝ≥0, LipschitzWith L_lip (peridynamicOpL2 δ K h_m) ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {θN : ℝ → Lp ℝ 2 measureT},
        IsSemiDiscreteSolution N δ T K h_m S θ₀ θN →
        ∀ t ∈ Set.Icc 0 T,
          ‖θ t - θN t‖ ≤
            Real.exp ((L_lip : ℝ) * T) * ((1 + 2 * T) * ((1 / (N : ℝ) ^ s) * M_s)) := by
  obtain ⟨L_lip, hL_lip⟩ := exists_lipschitzWith_peridynamicOpL2 hδ₀ hδ₁ K h_m
  refine ⟨L_lip, hL_lip, fun {N} hN {θN} hθN t ht ↦ ?_⟩
  let η : ℝ := (1 / (N : ℝ) ^ s) * M_s
  have hη0 : 0 ≤ η := by positivity
  have h0_le : ‖θ 0 - θN 0‖ ≤ η := by
    rw [hθ.1, hθN.1]
    have hproj0 := (spectralSobolevNorm_sub_chebyshevProjector_le hN hs hθ₀_reg.1).2
    rw [sub_zero, spectralSobolevNorm_zero] at hproj0
    exact hproj0.trans (mul_le_mul_of_nonneg_left hθ₀_reg.2 (by positivity))
  have hS_err : ‖S - chebyshevProjector N S‖ ≤ η := by
    have hprojS := (spectralSobolevNorm_sub_chebyshevProjector_le hN hs hS_reg.1).2
    rw [sub_zero, spectralSobolevNorm_zero] at hprojS
    exact hprojS.trans (mul_le_mul_of_nonneg_left hS_reg.2 (by positivity))
  have hderiv_le : ∀ τ ∈ Set.Ico 0 T,
      ‖(peridynamicOpL2 δ K h_m (θ τ) + S) -
        (chebyshevProjector N (peridynamicOpL2 δ K h_m (θN τ)) + chebyshevProjector N S)‖ ≤
        (L_lip : ℝ) * ‖θ τ - θN τ‖ + 2 * η := by
    intro τ hτ
    have hτ_Icc : τ ∈ Set.Icc 0 T := Set.Ico_subset_Icc_self hτ
    have hsplit : (peridynamicOpL2 δ K h_m (θ τ) + S) -
        (chebyshevProjector N (peridynamicOpL2 δ K h_m (θN τ)) + chebyshevProjector N S) =
        (peridynamicOpL2 δ K h_m (θ τ) - chebyshevProjector N (peridynamicOpL2 δ K h_m (θ τ))) +
        chebyshevProjector N (peridynamicOpL2 δ K h_m (θ τ) - peridynamicOpL2 δ K h_m (θN τ)) +
        (S - chebyshevProjector N S) := by
      rw [map_sub]; abel
    have h1 : ‖peridynamicOpL2 δ K h_m (θ τ) -
        chebyshevProjector N (peridynamicOpL2 δ K h_m (θ τ))‖ ≤ η := by
      have hp := (spectralSobolevNorm_sub_chebyshevProjector_le hN hs (hL_reg τ hτ_Icc).1).2
      rw [sub_zero, spectralSobolevNorm_zero] at hp
      exact hp.trans (mul_le_mul_of_nonneg_left (hL_reg τ hτ_Icc).2 (by positivity))
    have h2 : ‖chebyshevProjector N
        (peridynamicOpL2 δ K h_m (θ τ) - peridynamicOpL2 δ K h_m (θN τ))‖ ≤
        (L_lip : ℝ) * ‖θ τ - θN τ‖ := by
      calc ‖chebyshevProjector N
              (peridynamicOpL2 δ K h_m (θ τ) - peridynamicOpL2 δ K h_m (θN τ))‖
        _ ≤ ‖peridynamicOpL2 δ K h_m (θ τ) - peridynamicOpL2 δ K h_m (θN τ)‖ :=
            norm_chebyshevProjector_le N _
        _ ≤ (L_lip : ℝ) * ‖θ τ - θN τ‖ := by
            simpa only [dist_eq_norm] using hL_lip.dist_le_mul (θ τ) (θN τ)
    calc ‖(peridynamicOpL2 δ K h_m (θ τ) + S) -
            (chebyshevProjector N (peridynamicOpL2 δ K h_m (θN τ)) + chebyshevProjector N S)‖
      _ ≤ ‖(peridynamicOpL2 δ K h_m (θ τ) -
              chebyshevProjector N (peridynamicOpL2 δ K h_m (θ τ))) +
            chebyshevProjector N (peridynamicOpL2 δ K h_m (θ τ) -
              peridynamicOpL2 δ K h_m (θN τ))‖ +
            ‖S - chebyshevProjector N S‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖peridynamicOpL2 δ K h_m (θ τ) -
              chebyshevProjector N (peridynamicOpL2 δ K h_m (θ τ))‖ +
            ‖chebyshevProjector N (peridynamicOpL2 δ K h_m (θ τ) -
              peridynamicOpL2 δ K h_m (θN τ))‖ +
            ‖S - chebyshevProjector N S‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ η + (L_lip : ℝ) * ‖θ τ - θN τ‖ + η := add_le_add (add_le_add h1 h2) hS_err
      _ = (L_lip : ℝ) * ‖θ τ - θN τ‖ + 2 * η := by ring
  have h_gronwall := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun τ ↦ θ τ - θN τ)
    (f' := fun τ ↦ (peridynamicOpL2 δ K h_m (θ τ) + S) -
      (chebyshevProjector N (peridynamicOpL2 δ K h_m (θN τ)) + chebyshevProjector N S))
    (a := 0) (b := T) (δ := η) (K := (L_lip : ℝ)) (ε := 2 * η)
    (hθ.2.1.sub hθN.2.2.1)
    (fun τ hτ ↦ by
      have hτ_Icc : τ ∈ Set.Icc 0 T := Set.Ico_subset_Icc_self hτ
      have hmem : Set.Icc 0 T ∈ 𝓝[Set.Ioi τ] τ := by
        refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Set.Iio T, Iio_mem_nhds hτ.2, ?_⟩
        exact fun x ⟨hxb, htx⟩ ↦ ⟨le_trans hτ.1 htx.le, hxb.le⟩
      exact (((hθ.2.2 τ hτ_Icc).sub (hθN.2.2.2 τ hτ_Icc)).mono_of_mem_nhdsWithin hmem).Ici_of_Ioi)
    h0_le hderiv_le t ht
  calc ‖θ t - θN t‖
    _ ≤ gronwallBound η (L_lip : ℝ) (2 * η) (t - 0) := h_gronwall
    _ ≤ (η + (2 * η) * (t - 0)) * Real.exp ((L_lip : ℝ) * (t - 0)) :=
        gronwallBound_le_mul_exp L_lip.coe_nonneg (by positivity)
    _ ≤ ((1 + 2 * T) * η) * Real.exp ((L_lip : ℝ) * T) := by
        have ht0 : 0 ≤ t - 0 := by linarith [ht.1]
        have htT : t - 0 ≤ T := by linarith [ht.2]
        have h1 : η + (2 * η) * (t - 0) ≤ (1 + 2 * T) * η := by nlinarith
        have h2 : Real.exp ((L_lip : ℝ) * (t - 0)) ≤ Real.exp ((L_lip : ℝ) * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT L_lip.coe_nonneg)
        exact mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity)
    _ = Real.exp ((L_lip : ℝ) * T) * ((1 + 2 * T) * ((1 / (N : ℝ) ^ s) * M_s)) := by
        dsimp only [η]; ring

private theorem tsum_add_sq_sqrt_le {a b : ℕ → ℝ}
    (ha : Summable (fun k ↦ a k ^ 2)) (hb : Summable (fun k ↦ b k ^ 2)) :
    Real.sqrt (∑' k : ℕ, (a k + b k) ^ 2) ≤
      Real.sqrt (∑' k : ℕ, a k ^ 2) + Real.sqrt (∑' k : ℕ, b k ^ 2) := by
  let A : ℝ := Real.sqrt (∑' k : ℕ, a k ^ 2)
  let B : ℝ := Real.sqrt (∑' k : ℕ, b k ^ 2)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hAsq : A ^ 2 = ∑' k : ℕ, a k ^ 2 := Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)
  have hBsq : B ^ 2 = ∑' k : ℕ, b k ^ 2 := Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)
  have h_expand_sum : Summable (fun k ↦ (a k + b k) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) ((ha.add hb).mul_left 2)
    nlinarith [sq_nonneg (a k - b k)]
  by_cases hA_zero : A = 0
  · have ha_zero : ∀ k, a k = 0 := fun k ↦ by
      have hterm : a k ^ 2 ≤ 0 := by
        have hle := ha.le_tsum k (fun _ _ ↦ sq_nonneg _)
        rw [← hAsq, hA_zero] at hle
        linarith
      exact sq_eq_zero_iff.mp (le_antisymm hterm (sq_nonneg _))
    simp [ha_zero]
  by_cases hB_zero : B = 0
  · have hb_zero : ∀ k, b k = 0 := fun k ↦ by
      have hterm : b k ^ 2 ≤ 0 := by
        have hle := hb.le_tsum k (fun _ _ ↦ sq_nonneg _)
        rw [← hBsq, hB_zero] at hle
        linarith
      exact sq_eq_zero_iff.mp (le_antisymm hterm (sq_nonneg _))
    simp [hb_zero]
  have hA_pos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA_zero)
  have hB_pos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB_zero)
  let t : ℝ := B / A
  have ht_pos : 0 < t := div_pos hB_pos hA_pos
  have h_young : ∀ k : ℕ, (a k + b k) ^ 2 ≤ (1 + t) * a k ^ 2 + (1 + t⁻¹) * b k ^ 2 := by
    intro k
    have hsq : 0 ≤ (Real.sqrt t * a k - (Real.sqrt t)⁻¹ * b k) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr ht_pos).ne'
    have hsq1 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
    have hsq2 : (Real.sqrt t)⁻¹ ^ 2 = t⁻¹ := by rw [inv_pow, hsq1]
    nlinarith [sq_nonneg (a k), sq_nonneg (b k)]
  have h_tsum_le : ∑' k : ℕ, (a k + b k) ^ 2 ≤ (A + B) ^ 2 := by
    have h_rhs_sum : Summable (fun k ↦ (1 + t) * a k ^ 2 + (1 + t⁻¹) * b k ^ 2) :=
      (ha.mul_left _).add (hb.mul_left _)
    calc ∑' k : ℕ, (a k + b k) ^ 2
      _ ≤ ∑' k : ℕ, ((1 + t) * a k ^ 2 + (1 + t⁻¹) * b k ^ 2) :=
          Summable.tsum_le_tsum h_young h_expand_sum h_rhs_sum
      _ = (1 + t) * (∑' k : ℕ, a k ^ 2) + (1 + t⁻¹) * (∑' k : ℕ, b k ^ 2) := by
          rw [Summable.tsum_add (ha.mul_left _) (hb.mul_left _), tsum_mul_left, tsum_mul_left]
      _ = (1 + B / A) * A ^ 2 + (1 + (B / A)⁻¹) * B ^ 2 := by rw [← hAsq, ← hBsq]
      _ = (A + B) ^ 2 := by field_simp [hA_pos.ne', hB_pos.ne']; ring
  calc Real.sqrt (∑' k : ℕ, (a k + b k) ^ 2)
    _ ≤ Real.sqrt ((A + B) ^ 2) := Real.sqrt_le_sqrt h_tsum_le
    _ = A + B := Real.sqrt_sq (add_nonneg hA0 hB0)

/-- **Theorem 2.3 (`\label{th:convergence-semi}`, `\eqref{eq:order_conv}`)**: for every real
$s \ge 1$ and integer $N \ge 1$, the semi-discrete Chebyshev approximation $\theta^N$ converges to
the exact solution $\theta$ in $X_1 = C^0([0, T]; H^1_w([-1, 1]))$ at rate $O(N^{-(s - 1)})$:
$$\|\theta(t) - \theta^N(t)\|_{H^1_w([-1, 1])} \le C(T) \left(\frac{1}{N}\right)^{s - 1} M_s.$$ -/
theorem semiDiscrete_spectralH1_convergence_rate {δ T s M_s : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hT : 0 < T) (hs : 1 ≤ s) (hM_s : 0 ≤ M_s)
    (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    {S θ₀ : Lp ℝ 2 measureT} {θ : ℝ → Lp ℝ 2 measureT}
    (hθ : IsStrongL2Solution δ T K h_m S θ₀ θ)
    (hθ_reg : ∀ t ∈ Set.Icc 0 T,
      HasSpectralSobolevReg s (θ t) ∧ spectralSobolevNorm s (θ t) ≤ M_s)
    (hS_reg : HasSpectralSobolevReg s S ∧ spectralSobolevNorm s S ≤ M_s)
    (hL_reg : ∀ t ∈ Set.Icc 0 T,
      HasSpectralSobolevReg s (peridynamicOpL2 δ K h_m (θ t)) ∧
        spectralSobolevNorm s (peridynamicOpL2 δ K h_m (θ t)) ≤ M_s) :
    ∃ C_T ≥ 0, ∀ {N : ℕ}, 1 ≤ N → ∀ {θN : ℝ → Lp ℝ 2 measureT},
      IsSemiDiscreteSolution N δ T K h_m S θ₀ θN →
      ∀ t ∈ Set.Icc 0 T,
        HasSpectralSobolevReg 1 (θ t - θN t) ∧
          spectralSobolevNorm 1 (θ t - θN t) ≤ C_T * ((1 / (N : ℝ) ^ (s - 1)) * M_s) := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hθ₀_reg : HasSpectralSobolevReg s θ₀ ∧ spectralSobolevNorm s θ₀ ≤ M_s := by
    rw [← hθ.1]; exact hθ_reg 0 ⟨le_rfl, hT.le⟩
  obtain ⟨L_lip, _, hL2_rate⟩ := semiDiscrete_l2_convergence_rate hδ₀ hδ₁ hT hs0 hM_s
    K h_m hθ hθ₀_reg hS_reg hL_reg
  let C_T : ℝ := 1 + Real.sqrt 2 * (Real.exp ((L_lip : ℝ) * T) * (1 + 2 * T))
  have hCT0 : 0 ≤ C_T := by positivity
  refine ⟨C_T, hCT0, fun {N} hN {θN} hθN t ht ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have h_tail := spectralSobolevNorm_sub_chebyshevProjector_le hN hs (hθ_reg t ht).1
  have h_poly_mem : chebyshevProjector N (θ t) - θN t ∈ chebyshevSubspace N :=
    Submodule.sub_mem _ (chebyshevProjector_mem N (θ t)) (hθN.2.1 t ht)
  have h_poly_reg : HasSpectralSobolevReg 1 (chebyshevProjector N (θ t) - θN t) :=
    hasSpectralSobolevReg_of_mem_chebyshevSubspace 1 h_poly_mem
  have h_split_vec : θ t - θN t =
      (θ t - chebyshevProjector N (θ t)) + (chebyshevProjector N (θ t) - θN t) := by abel
  have h_reg_tot : HasSpectralSobolevReg 1 (θ t - θN t) := by
    rw [h_split_vec]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (by positivity) 1) (sq_nonneg _))
      (fun k ↦ ?_) ((h_tail.1.add h_poly_reg).mul_left 2)
    rw [chebyshevFourierCoeff_add]
    have hsq : (chebyshevFourierCoeff (θ t - chebyshevProjector N (θ t)) k +
        chebyshevFourierCoeff (chebyshevProjector N (θ t) - θN t) k) ^ 2 ≤
        2 * (chebyshevFourierCoeff (θ t - chebyshevProjector N (θ t)) k ^ 2 +
          chebyshevFourierCoeff (chebyshevProjector N (θ t) - θN t) k ^ 2) := by
      nlinarith [sq_nonneg (chebyshevFourierCoeff (θ t - chebyshevProjector N (θ t)) k -
        chebyshevFourierCoeff (chebyshevProjector N (θ t) - θN t) k)]
    calc (1 + (k : ℝ) ^ 2) ^ (1 : ℝ) *
          (chebyshevFourierCoeff (θ t - chebyshevProjector N (θ t)) k +
            chebyshevFourierCoeff (chebyshevProjector N (θ t) - θN t) k) ^ 2
      _ ≤ (1 + (k : ℝ) ^ 2) ^ (1 : ℝ) *
            (2 * (chebyshevFourierCoeff (θ t - chebyshevProjector N (θ t)) k ^ 2 +
              chebyshevFourierCoeff (chebyshevProjector N (θ t) - θN t) k ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (by positivity) 1)
      _ = 2 * ((1 + (k : ℝ) ^ 2) ^ (1 : ℝ) *
              chebyshevFourierCoeff (θ t - chebyshevProjector N (θ t)) k ^ 2 +
            (1 + (k : ℝ) ^ 2) ^ (1 : ℝ) *
              chebyshevFourierCoeff (chebyshevProjector N (θ t) - θN t) k ^ 2) := by ring
  refine ⟨h_reg_tot, ?_⟩
  have h_tri : spectralSobolevNorm 1 (θ t - θN t) ≤
      spectralSobolevNorm 1 (θ t - chebyshevProjector N (θ t)) +
        spectralSobolevNorm 1 (chebyshevProjector N (θ t) - θN t) := by
    rw [h_split_vec, spectralSobolevNorm_def, spectralSobolevNorm_def, spectralSobolevNorm_def]
    have hhalf : ((1 : ℝ) / 2) * (2 : ℝ) = 1 := by norm_num
    have ha_sum : Summable (fun k : ℕ ↦ ((1 + (k : ℝ) ^ 2) ^ ((1 : ℝ) / 2) *
        chebyshevFourierCoeff (θ t - chebyshevProjector N (θ t)) k) ^ 2) := by
      refine h_tail.1.congr fun k ↦ ?_
      rw [mul_pow, ← Real.rpow_natCast ((1 + (k : ℝ) ^ 2) ^ ((1 : ℝ) / 2)) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num
    have hb_sum : Summable (fun k : ℕ ↦ ((1 + (k : ℝ) ^ 2) ^ ((1 : ℝ) / 2) *
        chebyshevFourierCoeff (chebyshevProjector N (θ t) - θN t) k) ^ 2) := by
      refine h_poly_reg.congr fun k ↦ ?_
      rw [mul_pow, ← Real.rpow_natCast ((1 + (k : ℝ) ^ 2) ^ ((1 : ℝ) / 2)) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num
    have heq_lhs : spectralSobolevNormSq 1
        ((θ t - chebyshevProjector N (θ t)) + (chebyshevProjector N (θ t) - θN t)) =
        ∑' k : ℕ, (((1 + (k : ℝ) ^ 2) ^ ((1 : ℝ) / 2) *
            chebyshevFourierCoeff (θ t - chebyshevProjector N (θ t)) k) +
          ((1 + (k : ℝ) ^ 2) ^ ((1 : ℝ) / 2) *
            chebyshevFourierCoeff (chebyshevProjector N (θ t) - θN t) k)) ^ 2 := by
      rw [spectralSobolevNormSq]; congr 1; ext k
      rw [chebyshevFourierCoeff_add, ← mul_add, mul_pow,
        ← Real.rpow_natCast ((1 + (k : ℝ) ^ 2) ^ ((1 : ℝ) / 2)) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num
    have heq_a : spectralSobolevNormSq 1 (θ t - chebyshevProjector N (θ t)) =
        ∑' k : ℕ, ((1 + (k : ℝ) ^ 2) ^ ((1 : ℝ) / 2) *
          chebyshevFourierCoeff (θ t - chebyshevProjector N (θ t)) k) ^ 2 := by
      rw [spectralSobolevNormSq]; congr 1; ext k
      rw [mul_pow, ← Real.rpow_natCast ((1 + (k : ℝ) ^ 2) ^ ((1 : ℝ) / 2)) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num
    have heq_b : spectralSobolevNormSq 1 (chebyshevProjector N (θ t) - θN t) =
        ∑' k : ℕ, ((1 + (k : ℝ) ^ 2) ^ ((1 : ℝ) / 2) *
          chebyshevFourierCoeff (chebyshevProjector N (θ t) - θN t) k) ^ 2 := by
      rw [spectralSobolevNormSq]; congr 1; ext k
      rw [mul_pow, ← Real.rpow_natCast ((1 + (k : ℝ) ^ 2) ^ ((1 : ℝ) / 2)) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [heq_lhs, heq_a, heq_b]
    exact tsum_add_sq_sqrt_le ha_sum hb_sum
  have h_term1 : spectralSobolevNorm 1 (θ t - chebyshevProjector N (θ t)) ≤
      (1 / (N : ℝ) ^ (s - 1)) * M_s :=
    h_tail.2.trans (mul_le_mul_of_nonneg_left (hθ_reg t ht).2 (by positivity))
  have h_proj_diff : chebyshevProjector N (θ t) - θN t =
      chebyshevProjector N (θ t - θN t) := by
    rw [map_sub, chebyshevProjector_eq_self_of_mem N (hθN.2.1 t ht)]
  have h_term2 : spectralSobolevNorm 1 (chebyshevProjector N (θ t) - θN t) ≤
      (Real.sqrt 2 * (Real.exp ((L_lip : ℝ) * T) * (1 + 2 * T))) *
        ((1 / (N : ℝ) ^ (s - 1)) * M_s) := by
    have hinv := spectralSobolevNorm_le_of_mem_chebyshevSubspace zero_le_one h_poly_mem
    have h1N_le : (1 + (N : ℝ) ^ 2) ^ ((1 : ℝ) / 2) ≤ Real.sqrt 2 * (N : ℝ) := by
      have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
      have h1_le_N2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hN_pos.le, ← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      rw [Real.sqrt_sq hN_pos.le]
      linarith
    have h_l2_proj : ‖chebyshevProjector N (θ t) - θN t‖ ≤ ‖θ t - θN t‖ := by
      rw [h_proj_diff]; exact norm_chebyshevProjector_le N _
    have h_rpow_split : (N : ℝ) * (1 / (N : ℝ) ^ s) = 1 / (N : ℝ) ^ (s - 1) := by
      have hNs_ne : (N : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hN_pos s).ne'
      have hN1_ne : (N : ℝ) ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hN_pos (s - 1)).ne'
      rw [mul_one_div, div_eq_div_iff hNs_ne hN1_ne, one_mul,
        ← Real.rpow_one_add' hN_pos.le (by linarith)]
      congr 1; ring
    calc spectralSobolevNorm 1 (chebyshevProjector N (θ t) - θN t)
      _ ≤ (1 + (N : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * ‖chebyshevProjector N (θ t) - θN t‖ := hinv
      _ ≤ (Real.sqrt 2 * (N : ℝ)) * ‖θ t - θN t‖ :=
          mul_le_mul h1N_le h_l2_proj (norm_nonneg _) (by positivity)
      _ ≤ (Real.sqrt 2 * (N : ℝ)) *
            (Real.exp ((L_lip : ℝ) * T) * ((1 + 2 * T) * ((1 / (N : ℝ) ^ s) * M_s))) :=
          mul_le_mul_of_nonneg_left (hL2_rate hN hθN t ht) (by positivity)
      _ = (Real.sqrt 2 * (Real.exp ((L_lip : ℝ) * T) * (1 + 2 * T))) *
            (((N : ℝ) * (1 / (N : ℝ) ^ s)) * M_s) := by ring
      _ = (Real.sqrt 2 * (Real.exp ((L_lip : ℝ) * T) * (1 + 2 * T))) *
            ((1 / (N : ℝ) ^ (s - 1)) * M_s) := by rw [h_rpow_split]
  calc spectralSobolevNorm 1 (θ t - θN t)
    _ ≤ spectralSobolevNorm 1 (θ t - chebyshevProjector N (θ t)) +
          spectralSobolevNorm 1 (chebyshevProjector N (θ t) - θN t) := h_tri
    _ ≤ (1 / (N : ℝ) ^ (s - 1)) * M_s +
          (Real.sqrt 2 * (Real.exp ((L_lip : ℝ) * T) * (1 + 2 * T))) *
            ((1 / (N : ℝ) ^ (s - 1)) * M_s) := add_le_add h_term1 h_term2
    _ = C_T * ((1 / (N : ℝ) ^ (s - 1)) * M_s) := by dsimp only [C_T]; ring

end Papers.arxiv_2401_00171
