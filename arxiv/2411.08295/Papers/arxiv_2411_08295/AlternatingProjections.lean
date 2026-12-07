module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Max Hird, Youjia Wang,
   "Improving the Convergence of Markov Chains via Permutations and Projections",
   arXiv:2411.08295v3, https://arxiv.org/abs/2411.08295v3, DOI: https://doi.org/10.1002/rsa.70016.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08295.AsymptoticVariance
public import Papers.arxiv_2411_08295.DeformedKL
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Alternating Projections and Convergence

Formalization of the core convergence theory in Section 4 of Choi–Hird–Wang (`arXiv:2411.08295`),
establishing invariants of the cyclic alternating projection sequence $(R_n)_{n \ge 0}$, the
Markov chain Pinsker inequality, Proposition 4.1 (monotonicity and limits of mixing parameters),
Proposition 4.2 (telescoping KL and squared-Frobenius decompositions, limit invariance, and trace
preservation), and Theorem 4.1 (convergence to the unique KL/Frobenius projection $R_\infty$).
Extreme-case remarks, commuting involutions, recursive simulation (Section 4.1), and Friedrichs
angle convergence rates (Section 4.2) are formalized in `AlternatingProjectionRate.lean`. All
results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08295.weightedTVDist`,
  `Papers.arxiv_2411_08295.half_sq_weightedTVDist_le_weightedKLDiv`:
  $\pi$-weighted total variation distance and Markov chain Pinsker inequality.
* `Papers.arxiv_2411_08295.tendsto_weightedKLDiv_altProjSeq`,
  `Papers.arxiv_2411_08295.tendsto_klDobrushinCoeff_altProjSeq`,
  `Papers.arxiv_2411_08295.tendsto_secondEigenvalueAbs_altProjSeq`,
  `Papers.arxiv_2411_08295.tendsto_worstAsympVar_altProjSeq`,
  `Papers.arxiv_2411_08295.tendsto_avgAsympVar_altProjSeq`:
  Proposition 4.1 (`prop:alterprojlimit`).
* `Papers.arxiv_2411_08295.commonFrobSubspace`,
  `Papers.arxiv_2411_08295.weightedKLDiv_altProjSeq_decomp`,
  `Papers.arxiv_2411_08295.weightedFrobeniusNormSq_altProjSeq_decomp`,
  `Papers.arxiv_2411_08295.altProjLimit_altProjSeq`,
  `Papers.arxiv_2411_08295.trace_altProjSeq`:
  Proposition 4.2 (`prop:usefuldecomp`).
* `Papers.arxiv_2411_08295.altProjLimit`,
  `Papers.arxiv_2411_08295.tendsto_altProjSeq_altProjLimit`,
  `Papers.arxiv_2411_08295.tendsto_weightedTVDist_altProjSeq_altProjLimit`,
  `Papers.arxiv_2411_08295.altProjLimit_mem_reversible_and_common`,
  `Papers.arxiv_2411_08295.trace_altProjLimit`,
  `Papers.arxiv_2411_08295.altProjLimit_isUniqueKLMinimizer`,
  `Papers.arxiv_2411_08295.altProjLimit_isUniqueFrobMinimizer`:
  Theorem 4.1 (`thm:alterprojmain`) and uniqueness characterizations.

## Source correspondence

`main_May2025_black.tex` (`arXiv:2411.08295`):
* Section 4 (`sec:altproj`): `altProjSeq` invariants, `weightedTVDist`, Markov Pinsker.
* Proposition 4.1 (`prop:alterprojlimit`): monotone limits of $D^\pi_{KL}$, $c_{KL}$, SLEM, $V$,
  and $\overline{v}$.
* Proposition 4.2 (`prop:usefuldecomp`): KL and squared-Frobenius telescoping decompositions,
  projection invariance $R_\infty(P) = R_\infty(R_l)$, and trace preservation.
* Theorem 4.1 (`thm:alterprojmain`): pointwise and $D^\pi_{TV}$ convergence to $R_\infty$,
  trace preservation, and unique KL/Frobenius minimizer characterizations.
-/

public section

open scoped BigOperators Matrix ENNReal Topology
open Filter Finset Matrix MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory

namespace Papers.arxiv_2411_08295

/-! ### 1. Invariants of the Alternating Projection Sequence -/

section Invariants

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- For $P \in \mathcal{S}(\pi)$ and $Q_k \in \mathcal{I}(\pi) \cap \mathcal{L}$, every iterate
$R_n$ is row-stochastic and $\pi$-stationary. -/
theorem isStochastic_and_stationary_altProjSeq {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) (n : ℕ) :
    IsStochasticMatrix (altProjSeq π hm Qs P n) ∧
      IsStationaryMeasure (altProjSeq π hm Qs P n) π := by
  induction n with
  | zero => rw [altProjSeq_zero]; exact ⟨hP, hPstat⟩
  | succ n ih =>
    rw [altProjSeq_succ]
    set k : Fin m := ⟨n % m, Nat.mod_lt n hm⟩
    have hQstat : IsStationaryMeasure (Qs k) π :=
      (isReversibleMeasure_of_isIsometricInvolution hπ (hQ k)).isStationaryMeasure (hQst k)
    exact ⟨isStochasticMatrix_permutedMixture hπ.pos ih.1 ih.2 (hQst k),
      isStationaryMeasure_permutedMixture hπ.pos ih.1 ih.2 hQstat⟩

/-- Every iterate $R_n$ of the alternating projection sequence is row-stochastic. -/
theorem isStochasticMatrix_altProjSeq {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) (n : ℕ) :
    IsStochasticMatrix (altProjSeq π hm Qs P n) :=
  (isStochastic_and_stationary_altProjSeq hm hπ hP hPstat hQ hQst n).1

/-- Every iterate $R_n$ of the alternating projection sequence has stationary distribution $\pi$. -/
theorem isStationaryMeasure_altProjSeq {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) (n : ℕ) :
    IsStationaryMeasure (altProjSeq π hm Qs P n) π :=
  (isStochastic_and_stationary_altProjSeq hm hπ hP hPstat hQ hQst n).2

/-- When $P$ is $\pi$-reversible, every iterate $R_n$ is $\pi$-reversible. -/
theorem isReversibleMeasure_altProjSeq {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k)) (n : ℕ) :
    IsReversibleMeasure (altProjSeq π hm Qs P n) π := by
  induction n with
  | zero => rw [altProjSeq_zero]; exact hrev
  | succ n ih =>
    rw [altProjSeq_succ, ← piQMix_half_eq_permutedMixture hπ.pos ih]
    exact isReversibleMeasure_piQMix hπ ih (hQ ⟨n % m, Nat.mod_lt n hm⟩) (1 / 2)

/-- For $\pi$-reversible $P$, each step $R_{n+1}$ is the $\alpha = 1/2$ mixture
$\overline{(R_n)}_{1/2}(Q_{n \bmod m})$. -/
theorem altProjSeq_succ_eq_piQMix_half {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k)) (n : ℕ) :
    altProjSeq π hm Qs P (n + 1) =
      piQMix (1 / 2 : ℝ) (Qs ⟨n % m, Nat.mod_lt n hm⟩) (altProjSeq π hm Qs P n) := by
  rw [altProjSeq_succ,
    piQMix_half_eq_permutedMixture hπ.pos (isReversibleMeasure_altProjSeq hm hπ hrev hQ n)]

/-- For $\pi$-reversible $P$, each step $R_{n+1}$ coincides with the Frobenius orthogonal
projection $\overline{R_n}(Q_{n \bmod m})$. -/
theorem altProjSeq_eq_frobProj {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k)) (n : ℕ) :
    altProjSeq π hm Qs P (n + 1) =
      frobProj (Qs ⟨n % m, Nat.mod_lt n hm⟩) (altProjSeq π hm Qs P n) := by
  rw [altProjSeq_succ_eq_piQMix_half hm hπ hrev hQ n, piQMix_def, frobProj_def, smul_add]
  norm_num

/-- Proposition 4.2 (`prop:usefuldecomp`), fourth item: every alternating projection iterate
preserves the trace, $\mathrm{Tr}(R_n) = \mathrm{Tr}(P)$. -/
theorem trace_altProjSeq {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k)) (n : ℕ) :
    (altProjSeq π hm Qs P n).trace = P.trace := by
  induction n with
  | zero => rw [altProjSeq_zero]
  | succ n ih =>
    rw [altProjSeq_succ]
    have htr := trace_permutedMixture_eq hπ (hQ ⟨n % m, Nat.mod_lt n hm⟩)
      (P := altProjSeq π hm Qs P n)
    rw [← htr.2, ← htr.1, ih]

/-- Monotonicity of the second largest eigenvalue along `altProjSeq`:
$\lambda_2(R_n) \le \lambda_2(P)$. -/
theorem secondEigenvalue_altProjSeq_antitone {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) :
    Antitone (fun n : ℕ ↦ (altProjSeq π hm Qs P n).secondEigenvalue) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [altProjSeq_succ_eq_piQMix_half hm hπ hrev hQ n]
  exact secondEigenvalue_piQMix_le hπ
    (isStochasticMatrix_altProjSeq hm hπ hP (hrev.isStationaryMeasure hP) hQ hQst n)
    (isReversibleMeasure_altProjSeq hm hπ hrev hQ n)
    (hQ ⟨n % m, Nat.mod_lt n hm⟩) (hQst ⟨n % m, Nat.mod_lt n hm⟩)
    (by norm_num) (by norm_num)

/-- In particular, $\lambda_2(R_n) \le \lambda_2(P)$ for every $n \in \mathbb{N}$. -/
theorem secondEigenvalue_altProjSeq_le {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) (n : ℕ) :
    (altProjSeq π hm Qs P n).secondEigenvalue ≤ P.secondEigenvalue := by
  simpa [altProjSeq_zero] using
    secondEigenvalue_altProjSeq_antitone hm hπ hP hrev hQ hQst (Nat.zero_le n)

end Invariants

/-! ### 2. Weighted Total Variation Distance and Markov Chain Pinsker Inequality -/

section WeightedTVAndPinsker

variable {S : Type*} [Fintype S]

/-- The $\pi$-weighted total variation distance between transition matrices $M$ and $N$:
$D^\pi_{TV}(M, N) := \sum_x \pi(x) \sum_y |M(x, y) - N(x, y)|$. -/
def weightedTVDist (π : S → ℝ) (M N : Matrix S S ℝ) : ℝ :=
  ∑ x : S, π x * ∑ y : S, |M x y - N x y|

lemma weightedTVDist_def (π : S → ℝ) (M N : Matrix S S ℝ) :
    weightedTVDist π M N = ∑ x : S, π x * ∑ y : S, |M x y - N x y| := by rfl

lemma weightedTVDist_nonneg {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (M N : Matrix S S ℝ) :
    0 ≤ weightedTVDist π M N :=
  sum_nonneg fun x _ ↦ mul_nonneg (hπ x) (sum_nonneg fun _ _ ↦ abs_nonneg _)

lemma weightedTVDist_self (π : S → ℝ) (M : Matrix S S ℝ) :
    weightedTVDist π M M = 0 := by
  simp [weightedTVDist_def]

lemma weightedTVDist_comm (π : S → ℝ) (M N : Matrix S S ℝ) :
    weightedTVDist π M N = weightedTVDist π N M := by
  simp only [weightedTVDist_def]
  exact sum_congr rfl fun _ _ ↦ congrArg _ (sum_congr rfl fun _ _ ↦ abs_sub_comm _ _)

lemma weightedTVDist_triangle {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (M K N : Matrix S S ℝ) :
    weightedTVDist π M N ≤ weightedTVDist π M K + weightedTVDist π K N := by
  simp only [weightedTVDist_def, ← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  rw [← mul_add, ← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun y _ ↦ abs_sub_le _ _ _) (hπ x)

/-- Definiteness of $D^\pi_{TV}$ for full-support $\pi$: $D^\pi_{TV}(M, N) = 0 \iff M = N$. -/
theorem weightedTVDist_eq_zero_iff {π : S → ℝ} (hπ : ∀ x, 0 < π x) (M N : Matrix S S ℝ) :
    weightedTVDist π M N = 0 ↔ M = N := by
  rw [weightedTVDist_def]
  constructor
  · intro h
    have hx := (sum_eq_zero_iff_of_nonneg fun x _ ↦
      mul_nonneg (hπ x).le (sum_nonneg fun _ _ ↦ abs_nonneg _)).mp h
    ext x y
    have hy0 : ∑ z : S, |M x z - N x z| = 0 :=
      (mul_eq_zero.mp (hx x (mem_univ x))).resolve_left (hπ x).ne'
    have hy := (sum_eq_zero_iff_of_nonneg fun z _ ↦ abs_nonneg (M x z - N x z)).mp hy0
    exact sub_eq_zero.mp (abs_eq_zero.mp (hy y (mem_univ y)))
  · rintro rfl; simp

/-- Elementary scalar inequality underlying Pinsker's inequality: for all $t > 0$,
$\frac{3 (t - 1)^2}{2 t + 4} \le t \log t - t + 1$. -/
private lemma scalar_pinsker_bound {t : ℝ} (ht : 0 < t) :
    3 * (t - 1) ^ 2 / (2 * t + 4) ≤ t * Real.log t - t + 1 := by
  let h : ℝ → ℝ := fun u ↦ u * Real.log u - u + 1 - 3 * (u - 1) ^ 2 / (2 * u + 4)
  let h' : ℝ → ℝ := fun u ↦ Real.log u - 3 * (u - 1) * (u + 5) / (2 * (u + 2) ^ 2)
  have hh' : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt h (h' u) u := fun u hu ↦ by
    have hu0 : 0 < u := hu
    have hd : 2 * u + 4 ≠ 0 := by linarith
    have hu2 : u + 2 ≠ 0 := by linarith
    have d1 : HasDerivAt (fun x ↦ x * Real.log x - x + 1) (Real.log u) u := by
      have := (((hasDerivAt_id' u).mul (Real.hasDerivAt_log hu0.ne')).sub (hasDerivAt_id' u))
        |>.add_const 1
      convert this using 1; field_simp [hu0.ne']; ring
    have d2 : HasDerivAt (fun x ↦ 3 * (x - 1) ^ 2 / (2 * x + 4))
        (3 * (u - 1) * (u + 5) / (2 * (u + 2) ^ 2)) u := by
      have dnum : HasDerivAt (fun x ↦ 3 * (x - 1) ^ 2) (6 * (u - 1)) u := by
        convert (((hasDerivAt_id' u).sub_const 1).pow 2).const_mul 3 using 1; ring
      have dden : HasDerivAt (fun x ↦ 2 * x + 4) 2 u := by
        convert ((hasDerivAt_id' u).const_mul 2).add_const 4 using 1; ring
      convert dnum.div dden hd using 1; field_simp [hd, hu2]; ring
    exact d1.sub d2
  have hh'' : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt h' (u⁻¹ - 27 / (u + 2) ^ 3) u := fun u hu ↦ by
    have hu0 : 0 < u := hu
    have hu2 : u + 2 ≠ 0 := by linarith
    have hd : 2 * (u + 2) ^ 2 ≠ 0 := by positivity
    have dnum : HasDerivAt (fun x ↦ 3 * (x - 1) * (x + 5)) (6 * u + 12) u := by
      have := (((hasDerivAt_id' u).sub_const 1).const_mul 3).mul ((hasDerivAt_id' u).add_const 5)
      convert this using 1; ring
    have dden : HasDerivAt (fun x ↦ 2 * (x + 2) ^ 2) (4 * (u + 2)) u := by
      convert (((hasDerivAt_id' u).add_const 2).pow 2).const_mul 2 using 1; ring
    convert (Real.hasDerivAt_log hu0.ne').sub (dnum.div dden hd) using 1
    field_simp [hd, hu2]; ring
  have h'_mono : MonotoneOn h' (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun u hu ↦ (hh'' u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hh'' u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        have hu0 : 0 < u := interior_subset hu
        rw [(hh'' u hu0).deriv, sub_nonneg, div_le_iff₀ (by positivity), inv_mul_eq_div,
          le_div_iff₀ hu0]
        nlinarith [sq_nonneg (u - 1)])
  have h'_one : h' 1 = 0 := by simp [h']
  have h_nonneg : 0 ≤ h t := by
    rcases le_total 1 t with h1t | ht1
    · have hmono : MonotoneOn h (Set.Ici 1) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 1)
          (fun u hu ↦ (hh' u (lt_of_lt_of_le zero_lt_one hu)).continuousAt.continuousWithinAt)
          (fun u hu ↦ (hh' u (lt_of_lt_of_le zero_lt_one (interior_subset hu))).differentiableAt
            |>.differentiableWithinAt)
          (fun u hu ↦ by
            have hu1 : 1 ≤ u := interior_subset hu
            rw [(hh' u (lt_of_lt_of_le zero_lt_one hu1)).deriv, ← h'_one]
            exact h'_mono zero_lt_one (lt_of_lt_of_le zero_lt_one hu1) hu1)
      simpa [h] using hmono le_rfl h1t h1t
    · have hanti : AntitoneOn h (Set.Ioc 0 1) :=
        antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
          (fun u hu ↦ (hh' u hu.1).continuousAt.continuousWithinAt)
          (fun u hu ↦ (hh' u (interior_subset hu).1).differentiableAt.differentiableWithinAt)
          (fun u hu ↦ by
            have hu' : u ∈ Set.Ioc 0 1 := interior_subset hu
            rw [(hh' u hu'.1).deriv, ← h'_one]
            exact h'_mono hu'.1 zero_lt_one hu'.2)
      simpa [h] using hanti ⟨ht, ht1⟩ ⟨zero_lt_one, le_rfl⟩ ht1
  linarith [show h t = t * Real.log t - t + 1 - 3 * (t - 1) ^ 2 / (2 * t + 4) from rfl]

/-- Markov chain Pinsker inequality: for $\pi \in \mathcal{P}(S)$ and stochastic matrices
$M, N \in \mathcal{L}$, $\frac{1}{2} D^\pi_{TV}(M, N)^2 \le D^\pi_{KL}(M \| N)$. -/
theorem half_sq_weightedTVDist_le_weightedKLDiv {π : S → ℝ} {M N : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hM : IsStochasticMatrix M) (hN : IsStochasticMatrix N) :
    ENNReal.ofReal ((1 / 2 : ℝ) * weightedTVDist π M N ^ 2) ≤ weightedKLDiv π M N := by
  by_cases hsupp : ∀ x y : S, N x y = 0 → M x y = 0
  · rw [weightedKLDiv_eq_ofReal_sum hπ hM hN hsupp]
    apply ENNReal.ofReal_le_ofReal
    let p : S × S → ℝ := fun e ↦ π e.1 * M e.1 e.2
    let q : S × S → ℝ := fun e ↦ π e.1 * N e.1 e.2
    have hp_nn : ∀ e, 0 ≤ p e := fun e ↦ mul_nonneg (hπ.nonneg e.1) (hM.nonneg e.1 e.2)
    have hq_nn : ∀ e, 0 ≤ q e := fun e ↦ mul_nonneg (hπ.nonneg e.1) (hN.nonneg e.1 e.2)
    have hp_sum : ∑ e : S × S, p e = 1 := by
      rw [Fintype.sum_prod_type]; simp_rw [p, ← mul_sum, hM.row_sum, mul_one]; exact hπ.sum_eq_one
    have hq_sum : ∑ e : S × S, q e = 1 := by
      rw [Fintype.sum_prod_type]; simp_rw [q, ← mul_sum, hN.row_sum, mul_one]; exact hπ.sum_eq_one
    have htv : weightedTVDist π M N = ∑ e : S × S, |p e - q e| := by
      rw [weightedTVDist_def, Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [show p (x, y) - q (x, y) = π x * (M x y - N x y) by simp [p, q, mul_sub],
        abs_mul, abs_of_pos (hπ.pos x)]
    have hcs : (∑ e : S × S, |p e - q e|) ^ 2 ≤
        6 * ∑ e : S × S, (p e - q e) ^ 2 / (2 * p e + 4 * q e) := by
      have hrw : ∑ e : S × S, |p e - q e| =
          ∑ e : S × S, Real.sqrt (2 * p e + 4 * q e) *
            (|p e - q e| / Real.sqrt (2 * p e + 4 * q e)) := by
        refine sum_congr rfl fun e _ ↦ ?_
        by_cases hd : 2 * p e + 4 * q e = 0
        · have hp0 : p e = 0 := by linarith [hp_nn e, hq_nn e]
          have hq0 : q e = 0 := by linarith [hp_nn e, hq_nn e]
          simp [hp0, hq0]
        · have hdpos : 0 < 2 * p e + 4 * q e :=
            lt_of_le_of_ne (by linarith [hp_nn e, hq_nn e]) (Ne.symm hd)
          rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hdpos).ne']
      rw [hrw]
      calc (∑ e : S × S, Real.sqrt (2 * p e + 4 * q e) *
              (|p e - q e| / Real.sqrt (2 * p e + 4 * q e))) ^ 2
          ≤ (∑ e : S × S, Real.sqrt (2 * p e + 4 * q e) ^ 2) *
              (∑ e : S × S, (|p e - q e| / Real.sqrt (2 * p e + 4 * q e)) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq univ _ _
        _ = 6 * ∑ e : S × S, (p e - q e) ^ 2 / (2 * p e + 4 * q e) := by
            congr 1
            · calc ∑ e : S × S, Real.sqrt (2 * p e + 4 * q e) ^ 2
                  = ∑ e : S × S, (2 * p e + 4 * q e) :=
                    sum_congr rfl fun e _ ↦ Real.sq_sqrt (by linarith [hp_nn e, hq_nn e])
                _ = 6 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp_sum, hq_sum]; ring
            · refine sum_congr rfl fun e _ ↦ by
                rw [div_pow, sq_abs, Real.sq_sqrt (by linarith [hp_nn e, hq_nn e])]
    have hpt : ∀ e : S × S,
        3 * (p e - q e) ^ 2 / (2 * p e + 4 * q e) ≤
          π e.1 * (M e.1 e.2 * Real.log (M e.1 e.2 / N e.1 e.2)) - p e + q e := by
      intro ⟨x, y⟩
      by_cases hN0 : N x y = 0
      · simp [p, q, hsupp x y hN0, hN0]
      · have hNpos : 0 < N x y := lt_of_le_of_ne (hN.nonneg x y) (Ne.symm hN0)
        have hqpos : 0 < q (x, y) := mul_pos (hπ.pos x) hNpos
        by_cases hM0 : M x y = 0
        · have hp0 : p (x, y) = 0 := by simp [p, hM0]
          simp only [hp0, hM0, zero_mul, mul_zero, zero_sub, sub_zero, zero_add, neg_sq]
          have : 3 * q (x, y) ^ 2 / (4 * q (x, y)) = (3 / 4 : ℝ) * q (x, y) := by
            field_simp [hqpos.ne']
          linarith
        · have hMpos : 0 < M x y := lt_of_le_of_ne (hM.nonneg x y) (Ne.symm hM0)
          have hmul := mul_le_mul_of_nonneg_left
            (scalar_pinsker_bound (div_pos hMpos hNpos)) hqpos.le
          have hπx : 0 < π x := hπ.pos x
          have hd1 : 2 * (M x y / N x y) + 4 ≠ 0 := by positivity
          have hd2 : 2 * (π x * M x y) + 4 * (π x * N x y) ≠ 0 := by positivity
          have hlhs : q (x, y) * (3 * (M x y / N x y - 1) ^ 2 / (2 * (M x y / N x y) + 4)) =
              3 * (p (x, y) - q (x, y)) ^ 2 / (2 * p (x, y) + 4 * q (x, y)) := by
            simp only [p, q]; field_simp [hπx.ne', hNpos.ne', hd1, hd2]
          have hrhs : q (x, y) * (M x y / N x y * Real.log (M x y / N x y) - M x y / N x y + 1) =
              π x * (M x y * Real.log (M x y / N x y)) - p (x, y) + q (x, y) := by
            simp only [p, q]; field_simp [hNpos.ne']
          linarith
    have hsum_pt : 3 * ∑ e : S × S, (p e - q e) ^ 2 / (2 * p e + 4 * q e) ≤
        ∑ x : S, π x * ∑ y : S, M x y * Real.log (M x y / N x y) := by
      have h1 := sum_le_sum fun e (_ : e ∈ univ) ↦ hpt e
      have h2 : ∑ e : S × S, 3 * (p e - q e) ^ 2 / (2 * p e + 4 * q e) =
          3 * ∑ e : S × S, (p e - q e) ^ 2 / (2 * p e + 4 * q e) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      have h3 : ∑ e : S × S,
            (π e.1 * (M e.1 e.2 * Real.log (M e.1 e.2 / N e.1 e.2)) - p e + q e) =
          ∑ x : S, π x * ∑ y : S, M x y * Real.log (M x y / N x y) := by
        rw [sum_add_distrib, sum_sub_distrib, hp_sum, hq_sum, sub_add_cancel,
          Fintype.sum_prod_type]
        exact sum_congr rfl fun x _ ↦ by rw [mul_sum]
      linarith
    rw [htv]; linarith
  · rw [weightedKLDiv_eq_top_of_not_supp hπ hM hN hsupp]; exact le_top

/-- Real-valued Markov chain Pinsker inequality:
$D^\pi_{TV}(M, N)^2 \le 2 D^\pi_{KL}(M \| N)$ whenever $D^\pi_{KL}(M \| N) < \infty$. -/
theorem weightedTVDist_sq_le_two_mul_toReal_weightedKLDiv {π : S → ℝ} {M N : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hM : IsStochasticMatrix M) (hN : IsStochasticMatrix N)
    (hfin : weightedKLDiv π M N ≠ ⊤) :
    weightedTVDist π M N ^ 2 ≤ 2 * (weightedKLDiv π M N).toReal := by
  have h := ENNReal.toReal_mono hfin (half_sq_weightedTVDist_le_weightedKLDiv hπ hM hN)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  linarith

end WeightedTVAndPinsker

/-! ### 3. Proposition 4.1: Monotonicity and Limits of Mixing Parameters -/

section Prop41

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Proposition 4.1 (`prop:alterprojlimit`), KL divergence:
$n \mapsto D^\pi_{KL}(R_n \| \Pi)$ is monotonically non-increasing. -/
theorem antitone_weightedKLDiv_altProjSeq {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) :
    Antitone (fun n : ℕ ↦ weightedKLDiv π (altProjSeq π hm Qs P n) (stationaryProj π)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [altProjSeq_succ]
  have hpyth := weightedKLDiv_permutedMixture_stationaryProj_pythagorean hπ
    (isStochasticMatrix_altProjSeq hm hπ hP hPstat hQ hQst n)
    (isStationaryMeasure_altProjSeq hm hπ hP hPstat hQ hQst n)
    (hQ ⟨n % m, Nat.mod_lt n hm⟩) (hQst ⟨n % m, Nat.mod_lt n hm⟩)
  exact hpyth.1.trans_eq hpyth.2.1

/-- Proposition 4.1 (`prop:alterprojlimit`), KL divergence limit in $\mathbb{R}_{\ge 0}^\infty$:
$\lim_{n \to \infty} D^\pi_{KL}(R_n \| \Pi) = \inf_{n \in \mathbb{N}} D^\pi_{KL}(R_n \| \Pi)$. -/
theorem tendsto_weightedKLDiv_altProjSeq {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) :
    Tendsto (fun n : ℕ ↦ weightedKLDiv π (altProjSeq π hm Qs P n) (stationaryProj π)) atTop
      (𝓝 (⨅ n : ℕ, weightedKLDiv π (altProjSeq π hm Qs P n) (stationaryProj π))) :=
  tendsto_atTop_iInf (antitone_weightedKLDiv_altProjSeq hm hπ hP hPstat hQ hQst)

/-- Proposition 4.1 (`prop:alterprojlimit`), real-valued KL divergence limit. -/
theorem tendsto_toReal_weightedKLDiv_altProjSeq {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) :
    Antitone (fun n : ℕ ↦ (weightedKLDiv π (altProjSeq π hm Qs P n) (stationaryProj π)).toReal) ∧
    Tendsto (fun n : ℕ ↦ (weightedKLDiv π (altProjSeq π hm Qs P n) (stationaryProj π)).toReal)
      atTop (𝓝 (⨅ n : ℕ,
        (weightedKLDiv π (altProjSeq π hm Qs P n) (stationaryProj π)).toReal)) := by
  have hanti : Antitone (fun n : ℕ ↦
      (weightedKLDiv π (altProjSeq π hm Qs P n) (stationaryProj π)).toReal) := by
    intro a b hab
    exact ENNReal.toReal_mono
      (weightedKLDiv_stationaryProj_ne_top hπ
        (isStochasticMatrix_altProjSeq hm hπ hP hPstat hQ hQst a))
      (antitone_weightedKLDiv_altProjSeq hm hπ hP hPstat hQ hQst hab)
  have hbdd : BddBelow (Set.range fun n : ℕ ↦
      (weightedKLDiv π (altProjSeq π hm Qs P n) (stationaryProj π)).toReal) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact ENNReal.toReal_nonneg⟩
  exact ⟨hanti, tendsto_atTop_ciInf hanti hbdd⟩

/-- Proposition 4.1 (`prop:alterprojlimit`), KL-divergence Dobrushin coefficient:
$n \mapsto c_{KL}(R_n)$ is monotonically non-increasing and converges to its infimum. -/
theorem tendsto_klDobrushinCoeff_altProjSeq {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) :
    Antitone (fun n : ℕ ↦ klDobrushinCoeff π (altProjSeq π hm Qs P n)) ∧
    Tendsto (fun n : ℕ ↦ klDobrushinCoeff π (altProjSeq π hm Qs P n)) atTop
      (𝓝 (⨅ n : ℕ, klDobrushinCoeff π (altProjSeq π hm Qs P n))) := by
  have hanti : Antitone (fun n : ℕ ↦ klDobrushinCoeff π (altProjSeq π hm Qs P n)) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    rw [altProjSeq_succ]
    exact klDobrushinCoeff_permutedMixture_le hπ
      (isStochasticMatrix_altProjSeq hm hπ hP (hrev.isStationaryMeasure hP) hQ hQst n)
      (isReversibleMeasure_altProjSeq hm hπ hrev hQ n)
      (hQ ⟨n % m, Nat.mod_lt n hm⟩) (hQst ⟨n % m, Nat.mod_lt n hm⟩)
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ klDobrushinCoeff π (altProjSeq π hm Qs P n)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact klDobrushinCoeff_nonneg π _⟩
  exact ⟨hanti, tendsto_atTop_ciInf hanti hbdd⟩

/-- Proposition 4.1 (`prop:alterprojlimit`), SLEM:
$n \mapsto \mathrm{SLEM}(R_n)$ is monotonically non-increasing and converges to its infimum. -/
theorem tendsto_secondEigenvalueAbs_altProjSeq {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) :
    Antitone (fun n : ℕ ↦ (altProjSeq π hm Qs P n).secondEigenvalueAbs) ∧
    Tendsto (fun n : ℕ ↦ (altProjSeq π hm Qs P n).secondEigenvalueAbs) atTop
      (𝓝 (⨅ n : ℕ, (altProjSeq π hm Qs P n).secondEigenvalueAbs)) := by
  have hanti : Antitone (fun n : ℕ ↦ (altProjSeq π hm Qs P n).secondEigenvalueAbs) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    rw [altProjSeq_succ_eq_piQMix_half hm hπ hrev hQ n]
    exact secondEigenvalueAbs_piQMix_le hπ
      (isStochasticMatrix_altProjSeq hm hπ hP (hrev.isStationaryMeasure hP) hQ hQst n)
      (isReversibleMeasure_altProjSeq hm hπ hrev hQ n)
      (hQ ⟨n % m, Nat.mod_lt n hm⟩) (hQst ⟨n % m, Nat.mod_lt n hm⟩)
      (by norm_num) (by norm_num)
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ (altProjSeq π hm Qs P n).secondEigenvalueAbs) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact Matrix.secondEigenvalueAbs_nonneg _⟩
  exact ⟨hanti, tendsto_atTop_ciInf hanti hbdd⟩

/-- Proposition 4.1 (`prop:alterprojlimit`), worst-case asymptotic variance:
$n \mapsto V(R_n)$ is monotonically non-increasing and converges to its infimum. -/
theorem tendsto_worstAsympVar_altProjSeq [Nontrivial S] {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hgap : P.secondEigenvalue < 1)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) :
    Antitone (fun n : ℕ ↦ worstAsympVar π (altProjSeq π hm Qs P n)) ∧
    Tendsto (fun n : ℕ ↦ worstAsympVar π (altProjSeq π hm Qs P n)) atTop
      (𝓝 (⨅ n : ℕ, worstAsympVar π (altProjSeq π hm Qs P n))) := by
  have hanti : Antitone (fun n : ℕ ↦ worstAsympVar π (altProjSeq π hm Qs P n)) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    rw [altProjSeq_succ_eq_piQMix_half hm hπ hrev hQ n]
    exact worstAsympVar_piQMix_le hπ
      (isStochasticMatrix_altProjSeq hm hπ hP (hrev.isStationaryMeasure hP) hQ hQst n)
      (isReversibleMeasure_altProjSeq hm hπ hrev hQ n)
      ((secondEigenvalue_altProjSeq_le hm hπ hP hrev hQ hQst n).trans_lt hgap)
      (hQ ⟨n % m, Nat.mod_lt n hm⟩) (hQst ⟨n % m, Nat.mod_lt n hm⟩)
      (by norm_num) (by norm_num)
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ worstAsympVar π (altProjSeq π hm Qs P n)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hRn_st := isStochasticMatrix_altProjSeq hm hπ hP (hrev.isStationaryMeasure hP) hQ hQst n
    have hRn_rev := isReversibleMeasure_altProjSeq hm hπ hrev hQ n
    have hRn_gap := (secondEigenvalue_altProjSeq_le hm hπ hP hrev hQ hQst n).trans_lt hgap
    dsimp only
    rw [worstAsympVar_eq_one_add_div_one_sub hπ hRn_st hRn_rev hRn_gap]
    obtain ⟨j₀, hj₀⟩ := meanZeroFin_nonempty hπ.isProbDist
    have hlam_ge : -1 ≤ (altProjSeq π hm Qs P n).secondEigenvalue := by
      rw [secondEigenvalue_eq_sup'_meanZeroEigenvalues hRn_st hRn_rev hπ.isProbDist hπ.pos]
      have habs := abs_le.mp (abs_meanZeroEigenvalues_le_one hRn_st hRn_rev hπ.isProbDist hπ.pos j₀)
      exact habs.1.trans (le_sup' _ hj₀)
    exact div_nonneg (by linarith) (by linarith)
  exact ⟨hanti, tendsto_atTop_ciInf hanti hbdd⟩

/-- Proposition 4.1 (`prop:alterprojlimit`), average-case asymptotic variance:
$n \mapsto \overline{v}(R_n)$ is monotonically non-increasing and converges to its infimum. -/
theorem tendsto_avgAsympVar_altProjSeq {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hgap : P.secondEigenvalue < 1)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) :
    Antitone (fun n : ℕ ↦ avgAsympVar π (altProjSeq π hm Qs P n)) ∧
    Tendsto (fun n : ℕ ↦ avgAsympVar π (altProjSeq π hm Qs P n)) atTop
      (𝓝 (⨅ n : ℕ, avgAsympVar π (altProjSeq π hm Qs P n))) := by
  have hanti : Antitone (fun n : ℕ ↦ avgAsympVar π (altProjSeq π hm Qs P n)) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    rw [altProjSeq_succ_eq_piQMix_half hm hπ hrev hQ n]
    exact avgAsympVar_piQMix_le hπ
      (isStochasticMatrix_altProjSeq hm hπ hP (hrev.isStationaryMeasure hP) hQ hQst n)
      (isReversibleMeasure_altProjSeq hm hπ hrev hQ n)
      ((secondEigenvalue_altProjSeq_le hm hπ hP hrev hQ hQst n).trans_lt hgap)
      (hQ ⟨n % m, Nat.mod_lt n hm⟩) (hQst ⟨n % m, Nat.mod_lt n hm⟩)
      (by norm_num) (by norm_num)
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ avgAsympVar π (altProjSeq π hm Qs P n)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact avgAsympVar_nonneg hπ
      (isStochasticMatrix_altProjSeq hm hπ hP (hrev.isStationaryMeasure hP) hQ hQst n)
      (isReversibleMeasure_altProjSeq hm hπ hrev hQ n)
      ((secondEigenvalue_altProjSeq_le hm hπ hP hrev hQ hQst n).trans_lt hgap)
  exact ⟨hanti, tendsto_atTop_ciInf hanti hbdd⟩

end Prop41

/-! ### 4. Common Frobenius Subspace and Proposition 4.2 Decompositions -/

section Prop42Decomp

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Intersection $\mathcal{F} = \bigcap_{k=0}^{m-1} \mathcal{M}(\pi, Q_k)$ of the Frobenius
conjugation-invariant subspaces. -/
def commonFrobSubspace {m : ℕ} (Qs : Fin m → Matrix S S ℝ) :
    Submodule ℝ (Matrix S S ℝ) :=
  ⨅ k : Fin m, frobSubspace (Qs k)

omit [DecidableEq S] in
@[simp]
lemma mem_commonFrobSubspace_iff {m : ℕ} (Qs : Fin m → Matrix S S ℝ) (M : Matrix S S ℝ) :
    M ∈ commonFrobSubspace Qs ↔ ∀ k : Fin m, M = Qs k * M * Qs k := by
  simp only [commonFrobSubspace, Submodule.mem_iInf, mem_frobSubspace_iff]

/-- The stationary matrix $\Pi$ belongs to $\mathcal{E} = \bigcap_k \mathcal{L}(\pi, Q_k)$. -/
theorem stationaryProj_mem_commonPiQSelfAdjoint {π : S → ℝ} {m : ℕ}
    {Qs : Fin m → Matrix S S ℝ} (hπ : FullSupportProbDist π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) :
    stationaryProj π ∈ commonPiQSelfAdjoint π Qs :=
  (mem_commonPiQSelfAdjoint_iff π Qs _).mpr fun k ↦
    isPiQSelfAdjoint_stationaryProj hπ (hQ k) (hQst k)

/-- The stationary matrix $\Pi$ belongs to $\mathcal{F} = \bigcap_k \mathcal{M}(\pi, Q_k)$. -/
theorem stationaryProj_mem_commonFrobSubspace {π : S → ℝ} {m : ℕ}
    {Qs : Fin m → Matrix S S ℝ} (hπ : FullSupportProbDist π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) :
    stationaryProj π ∈ commonFrobSubspace Qs := by
  rw [mem_commonFrobSubspace_iff]
  exact fun k ↦ (conj_stationaryProj_eq hπ (hQ k) (hQst k)).symm

private lemma telescope_Ico {M : Type*} [AddCommMonoid M] (f step : ℕ → M)
    (hstep : ∀ j, f j = step j + f (j + 1)) {n l : ℕ} (hnl : n ≤ l) :
    f n = (∑ j ∈ Finset.Ico n l, step j) + f l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnl
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep_idx : n ≤ n + d := Nat.le_add_right n d
    have hIco : Finset.Ico n (n + (d + 1)) = insert (n + d) (Finset.Ico n (n + d)) := by
      rw [← Nat.add_assoc, Nat.Ico_succ_right_eq_insert_Ico hstep_idx]
    have hnotmem : n + d ∉ Finset.Ico n (n + d) := by simp
    rw [ih hstep_idx, hIco, Finset.sum_insert hnotmem, ← Nat.add_assoc, hstep (n + d)]
    ac_rfl

/-- Proposition 4.2 (`prop:usefuldecomp`), first item: for $n \le l$ and $E \in \mathcal{E}$,
$D^\pi_{KL}(R_n \| E) = \sum_{j=n}^{l-1} D^\pi_{KL}(R_j \| R_{j+1}) + D^\pi_{KL}(R_l \| E)$. -/
theorem weightedKLDiv_altProjSeq_decomp {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P E : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k))
    (hE : E ∈ commonPiQSelfAdjoint π Qs) {n l : ℕ} (hnl : n ≤ l) :
    weightedKLDiv π (altProjSeq π hm Qs P n) E =
      (∑ j ∈ Finset.Ico n l,
        weightedKLDiv π (altProjSeq π hm Qs P j) (altProjSeq π hm Qs P (j + 1))) +
      weightedKLDiv π (altProjSeq π hm Qs P l) E :=
  telescope_Ico (fun j ↦ weightedKLDiv π (altProjSeq π hm Qs P j) E)
    (fun j ↦ weightedKLDiv π (altProjSeq π hm Qs P j) (altProjSeq π hm Qs P (j + 1))) (fun j ↦ by
      set k : Fin m := ⟨j % m, Nat.mod_lt j hm⟩
      have hR_st := isStochasticMatrix_altProjSeq hm hπ hP hPstat hQ hQst j
      have hR_stat := isStationaryMeasure_altProjSeq hm hπ hP hPstat hQ hQst j
      have hR1_st := isStochasticMatrix_altProjSeq hm hπ hP hPstat hQ hQst (j + 1)
      have hE_piq : IsPiQSelfAdjoint π (Qs k) E := (mem_commonPiQSelfAdjoint_iff π Qs E).mp hE k
      obtain ⟨hEst, _, _⟩ := (isPiQSelfAdjoint_iff π (Qs k) E).mp hE_piq
      rw [weightedKLDiv_eq_rightDeformedKLDiv hπ (hQ k) (hQst k) hR_st hEst,
        weightedKLDiv_eq_rightDeformedKLDiv hπ (hQ k) (hQst k) hR_st hR1_st,
        weightedKLDiv_eq_rightDeformedKLDiv hπ (hQ k) (hQst k) hR1_st hEst, altProjSeq_succ]
      exact rightDeformedKLDiv_pythagorean hπ hR_st hR_stat (hQ k) (hQst k) hE_piq) hnl

/-- Helper: Pythagorean step under `weightedFrobeniusNormSq` for reversible $M$,
$Q \in \mathcal{I}(\pi)$, and any $E$ with $E^* = Q E Q$ (not necessarily reversible). -/
private lemma frobProj_pythagorean_of_weightedAdjoint_eq_conj {π : S → ℝ} {Q M E : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hrev : IsReversibleMeasure M π)
    (hQ : IsIsometricInvolution π Q) (hE : weightedAdjoint π E = Q * E * Q) :
    weightedFrobeniusNormSq π (M - E) =
      weightedFrobeniusNormSq π (M - frobProj Q M) +
      weightedFrobeniusNormSq π (frobProj Q M - E) := by
  set A := M - frobProj Q M
  set B := frobProj Q M - E
  have hM_adj : weightedAdjoint π M = M :=
    (isReversibleMeasure_iff_weightedAdjoint_eq hπ.pos M).mp hrev
  have hFM_rev : IsReversibleMeasure (frobProj Q M) π := by
    convert isReversibleMeasure_piQMix hπ hrev hQ (1 / 2 : ℝ) using 1
    rw [frobProj_def, piQMix_def, smul_add]; norm_num
  have hFM_adj : weightedAdjoint π (frobProj Q M) = frobProj Q M :=
    (isReversibleMeasure_iff_weightedAdjoint_eq hπ.pos _).mp hFM_rev
  have hA_adj : weightedAdjoint π A = A := by
    ext x y
    have h1 := congrFun (congrFun hM_adj x) y
    have h2 := congrFun (congrFun hFM_adj x) y
    simp only [A, weightedAdjoint_apply, Matrix.sub_apply] at h1 h2 ⊢; linarith
  have hQAQ : Q * A * Q = -A := by
    have hFM_mem := (mem_frobSubspace_iff Q _).mp (frobProj_mem_frobSubspace hQ.mul_self M)
    have h2 : Q * A * Q = Q * M * Q - frobProj Q M := by
      simp only [A, Matrix.mul_sub, Matrix.sub_mul, ← hFM_mem]
    ext x y; rw [h2]; simp only [A, frobProj_apply, Matrix.sub_apply, Matrix.neg_apply]; ring
  have hAE : weightedFrobeniusInner π A E = 0 := by
    have htr_adj : ∀ X : Matrix S S ℝ, (weightedAdjoint π X).trace = X.trace := fun X ↦ by
      simp only [Matrix.trace, Matrix.diag_apply, weightedAdjoint_apply]
      exact sum_congr rfl fun x _ ↦ by rw [div_self (hπ.ne_zero x), one_mul]
    have h1 : weightedFrobeniusInner π A (weightedAdjoint π E) = weightedFrobeniusInner π A E := by
      rw [weightedFrobeniusInner_eq_trace_weightedAdjoint_mul,
        weightedFrobeniusInner_eq_trace_weightedAdjoint_mul, hA_adj]
      calc (A * weightedAdjoint π E).trace
          = (weightedAdjoint π (E * A)).trace := by rw [weightedAdjoint_mul hπ.ne_zero, hA_adj]
        _ = (E * A).trace := htr_adj (E * A)
        _ = (A * E).trace := Matrix.trace_mul_comm E A
    have h2 : weightedFrobeniusInner π A (Q * E * Q) = -weightedFrobeniusInner π A E := by
      rw [weightedFrobeniusInner_eq_trace_weightedAdjoint_mul,
        weightedFrobeniusInner_eq_trace_weightedAdjoint_mul]
      have hneg_adj : weightedAdjoint π (-A) = -weightedAdjoint π A := by
        ext x y; simp [weightedAdjoint_apply]
      calc (weightedAdjoint π A * (Q * E * Q)).trace
          = (weightedAdjoint π A * Q * E * Q).trace := by simp only [Matrix.mul_assoc]
        _ = (Q * (weightedAdjoint π A * Q * E)).trace := Matrix.trace_mul_comm _ Q
        _ = ((Q * weightedAdjoint π A * Q) * E).trace := by simp only [Matrix.mul_assoc]
        _ = (weightedAdjoint π (Q * A * Q) * E).trace := by
              rw [weightedAdjoint_mul hπ.ne_zero, weightedAdjoint_mul hπ.ne_zero,
                hQ.weightedAdjoint_eq]
              simp only [Matrix.mul_assoc]
        _ = (weightedAdjoint π (-A) * E).trace := by rw [hQAQ]
        _ = -(weightedAdjoint π A * E).trace := by rw [hneg_adj, Matrix.neg_mul, Matrix.trace_neg]
    rw [hE] at h1; linarith
  have hAFM : weightedFrobeniusInner π A (frobProj Q M) = 0 := by
    have hsub : A = M + (-1 : ℝ) • frobProj Q M := by simp [A, sub_eq_add_neg]
    rw [hsub, weightedFrobeniusInner_add_left, weightedFrobeniusInner_smul_left,
      weightedFrobeniusInner_frobProj_left hπ hQ M (frobProj Q M), frobProj_idem hQ.mul_self M]
    ring
  have horth : weightedFrobeniusInner π A B = 0 := by
    have hB : B = frobProj Q M + (-1 : ℝ) • E := by simp [B, sub_eq_add_neg]
    rw [hB, weightedFrobeniusInner_add_right, weightedFrobeniusInner_smul_right, hAFM, hAE]; ring
  rw [show M - E = A + B by simp [A, B], weightedFrobeniusNormSq_def,
    weightedFrobeniusInner_add_left, weightedFrobeniusInner_add_right,
    weightedFrobeniusInner_add_right, weightedFrobeniusInner_comm π B A, horth,
    ← weightedFrobeniusNormSq_def, ← weightedFrobeniusNormSq_def]
  ring

/-- Proposition 4.2 (`prop:usefuldecomp`), second item on $\mathcal{F}$: for $n \le l$ and
$E \in \mathcal{F} = \bigcap_k \mathcal{M}(\pi, Q_k)$,
$\|R_n - E\|_F^2 = \sum_{j=n}^{l-1} \|R_j - R_{j+1}\|_F^2 + \|R_l - E\|_F^2$. -/
theorem weightedFrobeniusNormSq_altProjSeq_decomp_frobSubspace {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P E : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hE : E ∈ commonFrobSubspace Qs) {n l : ℕ} (hnl : n ≤ l) :
    weightedFrobeniusNormSq π (altProjSeq π hm Qs P n - E) =
      (∑ j ∈ Finset.Ico n l,
        weightedFrobeniusNormSq π (altProjSeq π hm Qs P j - altProjSeq π hm Qs P (j + 1))) +
      weightedFrobeniusNormSq π (altProjSeq π hm Qs P l - E) :=
  telescope_Ico (fun j ↦ weightedFrobeniusNormSq π (altProjSeq π hm Qs P j - E))
    (fun j ↦ weightedFrobeniusNormSq π (altProjSeq π hm Qs P j - altProjSeq π hm Qs P (j + 1)))
    (fun j ↦ by
      set k : Fin m := ⟨j % m, Nat.mod_lt j hm⟩
      have hEk : E ∈ frobSubspace (Qs k) :=
        (mem_frobSubspace_iff _ _).mpr ((mem_commonFrobSubspace_iff Qs E).mp hE k)
      have hpyth := frobProj_pythagorean hπ (hQ k) (altProjSeq π hm Qs P j) hEk
      rwa [← altProjSeq_eq_frobProj hm hπ hrev hQ j] at hpyth) hnl

/-- Proposition 4.2 (`prop:usefuldecomp`), second item on $\mathcal{E}$: for $n \le l$ and
$E \in \mathcal{E} = \bigcap_k \mathcal{L}(\pi, Q_k)$ (not necessarily reversible),
$\|R_n - E\|_F^2 = \sum_{j=n}^{l-1} \|R_j - R_{j+1}\|_F^2 + \|R_l - E\|_F^2$. -/
theorem weightedFrobeniusNormSq_altProjSeq_decomp {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P E : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hE : E ∈ commonPiQSelfAdjoint π Qs) {n l : ℕ} (hnl : n ≤ l) :
    weightedFrobeniusNormSq π (altProjSeq π hm Qs P n - E) =
      (∑ j ∈ Finset.Ico n l,
        weightedFrobeniusNormSq π (altProjSeq π hm Qs P j - altProjSeq π hm Qs P (j + 1))) +
      weightedFrobeniusNormSq π (altProjSeq π hm Qs P l - E) :=
  telescope_Ico (fun j ↦ weightedFrobeniusNormSq π (altProjSeq π hm Qs P j - E))
    (fun j ↦ weightedFrobeniusNormSq π (altProjSeq π hm Qs P j - altProjSeq π hm Qs P (j + 1)))
    (fun j ↦ by
      set k : Fin m := ⟨j % m, Nat.mod_lt j hm⟩
      have hEk : weightedAdjoint π E = Qs k * E * Qs k :=
        ((isPiQSelfAdjoint_iff π (Qs k) E).mp ((mem_commonPiQSelfAdjoint_iff π Qs E).mp hE k)).2.2
      have hpyth := frobProj_pythagorean_of_weightedAdjoint_eq_conj hπ
        (isReversibleMeasure_altProjSeq hm hπ hrev hQ j) (hQ k) hEk
      rwa [← altProjSeq_eq_frobProj hm hπ hrev hQ j] at hpyth) hnl

end Prop42Decomp

/-! ### 5. Convergence to $R_\infty$, Theorem 4.1, Uniqueness, and Remarks -/

section Theorem41AndRemarks

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The alternating projection limit $R_\infty = \lim_{n \to \infty} R_n$ (Theorem 4.1). -/
noncomputable def altProjLimit (π : S → ℝ) {m : ℕ} (hm : 0 < m)
    (Qs : Fin m → Matrix S S ℝ) (P : Matrix S S ℝ) : Matrix S S ℝ :=
  limUnder atTop (altProjSeq π hm Qs P)

omit [DecidableEq S] in
lemma altProjLimit_def (π : S → ℝ) {m : ℕ} (hm : 0 < m)
    (Qs : Fin m → Matrix S S ℝ) (P : Matrix S S ℝ) :
    altProjLimit π hm Qs P = limUnder atTop (altProjSeq π hm Qs P) := by rfl

/-- Homeomorphism between `Matrix S S ℝ` and `S → S → ℝ` (entrywise topology). -/
private def matrixHomeo (S : Type*) : Matrix S S ℝ ≃ₜ (S → S → ℝ) where
  toFun := Matrix.of.symm
  invFun := Matrix.of
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun x ↦ continuous_pi fun y ↦ continuous_id.matrix_elem x y
  continuous_invFun := continuous_matrixOf.mpr continuous_id

omit [Fintype S] [DecidableEq S] in
private lemma tendsto_matrix_iff {R : ℕ → Matrix S S ℝ} {L : Matrix S S ℝ} :
    Tendsto R atTop (𝓝 L) ↔ ∀ x y : S, Tendsto (fun n ↦ R n x y) atTop (𝓝 (L x y)) :=
  ⟨fun h x y ↦ ((continuous_id.matrix_elem x y).tendsto L).comp h,
   fun h ↦ ((matrixHomeo S).symm.continuous.tendsto (Matrix.of.symm L)).comp
     (tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦ h x y)⟩

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma tendsto_add_left_atTop (n : ℕ) : Tendsto (fun k : ℕ ↦ n + k) atTop atTop :=
  (tendsto_add_atTop_nat n).congr fun k ↦ Nat.add_comm k n

omit [DecidableEq S] in
private lemma weightedFrobeniusNormSq_zero (π : S → ℝ) : weightedFrobeniusNormSq π 0 = 0 := by
  simp [weightedFrobeniusNormSq_def, weightedFrobeniusInner_def]

omit [DecidableEq S] in
/-- Compactness of the set of stochastic matrices viewed in `S → S → ℝ`. -/
private lemma isCompact_stochasticMatrices_pi :
    IsCompact {f : S → S → ℝ | IsStochasticMatrix (Matrix.of f)} := by
  have hsub : {f : S → S → ℝ | IsStochasticMatrix (Matrix.of f)} ⊆
      Set.pi Set.univ fun _ : S ↦ Set.pi Set.univ fun _ : S ↦ Set.Icc (0 : ℝ) 1 := by
    intro f hf x _ y _
    exact ⟨hf.nonneg x y,
      (single_le_sum (fun z _ ↦ hf.nonneg x z) (mem_univ y)).trans_eq (hf.row_sum x)⟩
  have hcomp : IsCompact (Set.pi Set.univ fun _ : S ↦
      Set.pi Set.univ fun _ : S ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed {f : S → S → ℝ | IsStochasticMatrix (Matrix.of f)} := by
    have heq : {f : S → S → ℝ | IsStochasticMatrix (Matrix.of f)} =
        (⋂ x : S, ⋂ y : S, {f : S → S → ℝ | 0 ≤ f x y}) ∩
        (⋂ x : S, {f : S → S → ℝ | ∑ y : S, f x y = 1}) := by
      ext f; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        isStochasticMatrix_iff, Matrix.of_apply]
    rw [heq]
    refine IsClosed.inter (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_le continuous_const ((continuous_apply y).comp (continuous_apply x)))
      (isClosed_iInter fun x ↦ isClosed_eq
        (continuous_sum_finset _ fun y _ ↦ (continuous_apply y).comp (continuous_apply x))
        continuous_const)
  exact hcomp.of_isClosed_subset hclosed hsub

omit [DecidableEq S] in
/-- Entrywise continuity of `weightedFrobeniusNormSq`. -/
private lemma continuous_weightedFrobeniusNormSq (π : S → ℝ) :
    Continuous (fun M : Matrix S S ℝ ↦ weightedFrobeniusNormSq π M) := by
  simp_rw [weightedFrobeniusNormSq_eq_sum]
  exact continuous_sum_finset _ fun x _ ↦ continuous_sum_finset _ fun y _ ↦
    continuous_const.mul ((continuous_id.matrix_elem x y).pow 2)

omit [DecidableEq S] in
/-- Convergence in `weightedFrobeniusNormSq` implies entrywise convergence in `Matrix S S ℝ`. -/
private lemma tendsto_of_tendsto_weightedFrobeniusNormSq {π : S → ℝ}
    (hπ : FullSupportProbDist π) {R : ℕ → Matrix S S ℝ} {L : Matrix S S ℝ}
    (h : Tendsto (fun n ↦ weightedFrobeniusNormSq π (R n - L)) atTop (𝓝 0)) :
    Tendsto R atTop (𝓝 L) := by
  rw [tendsto_matrix_iff]
  intro x y
  have hxy : Tendsto (fun n ↦ (R n x y - L x y) ^ 2) atTop (𝓝 0) := by
    have hle : ∀ n, (R n x y - L x y) ^ 2 ≤
        (π y / π x) * weightedFrobeniusNormSq π (R n - L) := fun n ↦ by
      have hterm : (π x / π y) * (R n x y - L x y) ^ 2 ≤ weightedFrobeniusNormSq π (R n - L) := by
        rw [weightedFrobeniusNormSq_eq_sum]; simp only [Matrix.sub_apply]
        exact (single_le_sum (f := fun z ↦ (π x / π z) * (R n x z - L x z) ^ 2)
          (fun z _ ↦ mul_nonneg (div_nonneg (hπ.nonneg x) (hπ.nonneg z)) (sq_nonneg _))
          (mem_univ y)).trans (single_le_sum
          (f := fun a ↦ ∑ z : S, (π a / π z) * (R n a z - L a z) ^ 2)
          (fun a _ ↦ sum_nonneg fun z _ ↦
            mul_nonneg (div_nonneg (hπ.nonneg a) (hπ.nonneg z)) (sq_nonneg _)) (mem_univ x))
      have hmul := mul_le_mul_of_nonneg_left hterm (div_nonneg (hπ.nonneg y) (hπ.nonneg x))
      have hcancel : (π y / π x) * ((π x / π y) * (R n x y - L x y) ^ 2) =
          (R n x y - L x y) ^ 2 := by field_simp [hπ.ne_zero x, hπ.ne_zero y]
      exact hcancel ▸ hmul
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h.const_mul (π y / π x)) (fun _ ↦ sq_nonneg _) hle
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Function.comp_def, Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using
    (Real.continuous_sqrt.tendsto 0).comp hxy

/-- Core existence theorem for the limit of `altProjSeq`: the sequence converges to a reversible
stochastic matrix in $\mathcal{E} \cap \mathcal{F}$. -/
private theorem exists_tendsto_altProjSeq {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) :
    ∃ L : Matrix S S ℝ,
      Tendsto (altProjSeq π hm Qs P) atTop (𝓝 L) ∧
      IsStochasticMatrix L ∧
      IsReversibleMeasure L π ∧
      L ∈ commonPiQSelfAdjoint π Qs ∧
      L ∈ commonFrobSubspace Qs := by
  set R := altProjSeq π hm Qs P
  have hPstat := hrev.isStationaryMeasure hP
  have hR_st : ∀ n, IsStochasticMatrix (R n) :=
    isStochasticMatrix_altProjSeq hm hπ hP hPstat hQ hQst
  have hR_rev : ∀ n, IsReversibleMeasure (R n) π :=
    isReversibleMeasure_altProjSeq hm hπ hrev hQ
  set a : ℕ → ℝ := fun j ↦ weightedFrobeniusNormSq π (R j - R (j + 1))
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ weightedFrobeniusNormSq_nonneg hπ.pos _
  set S_part : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, a j
  have hS_mono : Monotone S_part := fun u v huv ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono huv) fun _ _ _ ↦ ha_nn _
  have hS_bdd : BddAbove (Set.range S_part) := by
    refine ⟨weightedFrobeniusNormSq π (P - stationaryProj π), ?_⟩
    rintro _ ⟨l, rfl⟩
    have hdecomp := weightedFrobeniusNormSq_altProjSeq_decomp_frobSubspace hm hπ hrev hQ
      (stationaryProj_mem_commonFrobSubspace hπ hQ hQst) (Nat.zero_le l)
    have hnn := weightedFrobeniusNormSq_nonneg hπ.pos (R l - stationaryProj π)
    simp only [altProjSeq_zero, Nat.Ico_zero_eq_range] at hdecomp
    dsimp only [S_part, a, R]; linarith
  have hS_tend : Tendsto S_part atTop (𝓝 (⨆ n, S_part n)) := tendsto_atTop_ciSup hS_mono hS_bdd
  have hdiff_zero : Tendsto (fun n ↦ S_part (n + 1) - S_part n) atTop (𝓝 0) := by
    simpa using (hS_tend.comp (tendsto_add_atTop_nat 1)).sub hS_tend
  have ha_zero : Tendsto a atTop (𝓝 0) :=
    hdiff_zero.congr fun n ↦ by simp [S_part, Finset.sum_range_succ]
  have hstep_zero : Tendsto (fun n ↦ R n - R (n + 1)) atTop (𝓝 0) :=
    tendsto_of_tendsto_weightedFrobeniusNormSq hπ (by simpa [a] using ha_zero)
  obtain ⟨fL, hL_st, φ, hφ_mono, hφ_tend_pi⟩ :=
    isCompact_stochasticMatrices_pi.tendsto_subseq (x := fun n ↦ (matrixHomeo S) (R n)) hR_st
  set L : Matrix S S ℝ := Matrix.of fL
  have hφ_tend : Tendsto (fun k ↦ R (φ k)) atTop (𝓝 L) :=
    ((matrixHomeo S).symm.continuous.tendsto fL).comp hφ_tend_pi
  have hshift : ∀ r : ℕ, Tendsto (fun k ↦ R (φ k + r)) atTop (𝓝 L) := fun r ↦ by
    induction r with
    | zero => simpa using hφ_tend
    | succ r ih =>
      have hdiff := hstep_zero.comp ((tendsto_add_atTop_nat r).comp hφ_mono.tendsto_atTop)
      simpa [← Nat.add_assoc] using ih.sub hdiff
  have hL_rev : IsReversibleMeasure L π := fun x y ↦ by
    have h1 := ((tendsto_matrix_iff.mp hφ_tend) x y).const_mul (π x)
    have h2 := ((tendsto_matrix_iff.mp hφ_tend) y x).const_mul (π y)
    rw [show (fun k ↦ π x * R (φ k) x y) = fun k ↦ π y * R (φ k) y x from
      funext fun k ↦ hR_rev (φ k) x y] at h1
    exact tendsto_nhds_unique h1 h2
  have hL_frob : L ∈ commonFrobSubspace Qs := by
    rw [mem_commonFrobSubspace_iff]; intro j
    have hpick : ∀ k : ℕ, ∃ r : Fin m, (φ k + r.1) % m = j.1 := fun k ↦ by
      refine ⟨⟨(j.1 + m - φ k % m) % m, Nat.mod_lt _ hm⟩, ?_⟩
      have hmodlt : φ k % m < m := Nat.mod_lt _ hm
      calc (φ k + (j.1 + m - φ k % m) % m) % m
          = (φ k % m + (j.1 + m - φ k % m)) % m := by simp [Nat.add_mod]
        _ = (j.1 + m) % m := by congr 1; omega
        _ = j.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    choose r hr using hpick
    have hM_tend : Tendsto (fun k ↦ R (φ k + (r k).1 + 1)) atTop (𝓝 L) := by
      rw [tendsto_matrix_iff]; intro x y; rw [Metric.tendsto_atTop]; intro ε hε
      have hall : ∀ s : Fin m, ∃ N : ℕ, ∀ k ≥ N, dist (R (φ k + s.1 + 1) x y) (L x y) < ε :=
        fun s ↦ Metric.tendsto_atTop.mp ((tendsto_matrix_iff.mp (hshift (s.1 + 1))) x y) ε hε
      choose Ns hNs using hall
      exact ⟨Finset.univ.sup Ns, fun k hk ↦ hNs (r k) k ((Finset.le_sup (mem_univ (r k))).trans hk)⟩
    have hM_mem : ∀ k, R (φ k + (r k).1 + 1) = Qs j * R (φ k + (r k).1 + 1) * Qs j := fun k ↦ by
      have heq := altProjSeq_eq_frobProj hm hπ hrev hQ (φ k + (r k).1)
      rw [show (⟨(φ k + (r k).1) % m, Nat.mod_lt _ hm⟩ : Fin m) = j from Fin.ext (hr k)] at heq
      have hmem := frobProj_mem_frobSubspace (hQ j).mul_self (R (φ k + (r k).1))
      rwa [← heq, mem_frobSubspace_iff] at hmem
    have hM_tend2 :=
      ((((continuous_const (y := Qs j)).mul continuous_id).mul
        (continuous_const (y := Qs j))).tendsto L).comp hM_tend
    rw [funext hM_mem] at hM_tend
    exact tendsto_nhds_unique hM_tend hM_tend2
  have hL_common : L ∈ commonPiQSelfAdjoint π Qs :=
    (mem_commonPiQSelfAdjoint_iff π Qs L).mpr fun j ↦
      (isPiQSelfAdjoint_iff π (Qs j) L).mpr ⟨hL_st, hL_rev.isStationaryMeasure hL_st,
        ((isReversibleMeasure_iff_weightedAdjoint_eq hπ.pos L).mp hL_rev).trans
          ((mem_commonFrobSubspace_iff Qs L).mp hL_frob j)⟩
  have hdist_anti : Antitone (fun n ↦ weightedFrobeniusNormSq π (R n - L)) := fun u v huv ↦ by
    have hdecomp := weightedFrobeniusNormSq_altProjSeq_decomp_frobSubspace hm hπ hrev hQ hL_frob huv
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico u v, weightedFrobeniusNormSq π (R j - R (j + 1)) :=
      sum_nonneg fun _ _ ↦ weightedFrobeniusNormSq_nonneg hπ.pos _
    linarith
  have hdist_sub : Tendsto (fun k ↦ weightedFrobeniusNormSq π (R (φ k) - L)) atTop (𝓝 0) := by
    have hcont : Continuous (fun M : Matrix S S ℝ ↦ weightedFrobeniusNormSq π (M - L)) :=
      (continuous_weightedFrobeniusNormSq π).comp (continuous_id.sub continuous_const)
    simpa [Function.comp_def, weightedFrobeniusNormSq_zero] using (hcont.tendsto L).comp hφ_tend
  have hdist_all : Tendsto (fun n ↦ weightedFrobeniusNormSq π (R n - L)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hdist_sub ⊢
    intro ε hε; obtain ⟨K, hK⟩ := hdist_sub ε hε
    refine ⟨φ K, fun n hn ↦ ?_⟩
    have hlt := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedFrobeniusNormSq_nonneg hπ.pos _)] at hlt ⊢
    exact lt_of_le_of_lt (hdist_anti hn) hlt
  exact ⟨L, tendsto_of_tendsto_weightedFrobeniusNormSq hπ hdist_all,
    hL_st, hL_rev, hL_common, hL_frob⟩

/-- Theorem 4.1 (`thm:alterprojmain`), pointwise convergence:
$\lim_{n \to \infty} R_n = R_\infty$. -/
theorem tendsto_altProjSeq_altProjLimit {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) :
    Tendsto (altProjSeq π hm Qs P) atTop (𝓝 (altProjLimit π hm Qs P)) := by
  obtain ⟨L, hL, _, _, _, _⟩ := exists_tendsto_altProjSeq hm hπ hP hrev hQ hQst
  rwa [altProjLimit_def, hL.limUnder_eq]

/-- Theorem 4.1 (`thm:alterprojmain`), convergence in $\pi$-weighted total variation distance:
$\lim_{n \to \infty} D^\pi_{TV}(R_n, R_\infty) = 0$. -/
theorem tendsto_weightedTVDist_altProjSeq_altProjLimit {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) :
    Tendsto (fun n : ℕ ↦ weightedTVDist π (altProjSeq π hm Qs P n) (altProjLimit π hm Qs P))
      atTop (𝓝 0) := by
  have hcont : Continuous (fun M : Matrix S S ℝ ↦ weightedTVDist π M (altProjLimit π hm Qs P)) := by
    simp_rw [weightedTVDist_def]
    exact continuous_sum_finset _ fun x _ ↦ continuous_const.mul
      (continuous_sum_finset _ fun y _ ↦ ((continuous_id.matrix_elem x y).sub continuous_const).abs)
  simpa [Function.comp_def, weightedTVDist_self] using (hcont.tendsto _).comp
    (tendsto_altProjSeq_altProjLimit hm hπ hP hrev hQ hQst)

/-- Convergence in $\pi$-weighted squared-Frobenius norm:
$\lim_{n \to \infty} \|R_n - R_\infty\|_F^2 = 0$. -/
theorem tendsto_weightedFrobeniusNormSq_altProjSeq_altProjLimit {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) :
    Tendsto (fun n : ℕ ↦
      weightedFrobeniusNormSq π (altProjSeq π hm Qs P n - altProjLimit π hm Qs P))
      atTop (𝓝 0) := by
  have hcont : Continuous (fun M : Matrix S S ℝ ↦
      weightedFrobeniusNormSq π (M - altProjLimit π hm Qs P)) :=
    (continuous_weightedFrobeniusNormSq π).comp (continuous_id.sub continuous_const)
  simpa [Function.comp_def, weightedFrobeniusNormSq_zero] using (hcont.tendsto _).comp
    (tendsto_altProjSeq_altProjLimit hm hπ hP hrev hQ hQst)

/-- Theorem 4.1 (`thm:alterprojmain`), limit membership:
$R_\infty \in \mathcal{L}(\pi) \cap \mathcal{E}$ (and $R_\infty \in \mathcal{F}$). -/
theorem altProjLimit_mem_reversible_and_common {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) :
    IsStochasticMatrix (altProjLimit π hm Qs P) ∧
      IsReversibleMeasure (altProjLimit π hm Qs P) π ∧
      altProjLimit π hm Qs P ∈ commonPiQSelfAdjoint π Qs ∧
      altProjLimit π hm Qs P ∈ commonFrobSubspace Qs := by
  obtain ⟨L, hL, hst, hLrev, hLcomm, hLfrob⟩ := exists_tendsto_altProjSeq hm hπ hP hrev hQ hQst
  rw [altProjLimit_def, hL.limUnder_eq]
  exact ⟨hst, hLrev, hLcomm, hLfrob⟩

/-- Theorem 4.1 (`thm:alterprojmain`), trace preservation:
$\mathrm{Tr}(R_\infty) = \mathrm{Tr}(P)$. -/
theorem trace_altProjLimit {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) :
    (altProjLimit π hm Qs P).trace = P.trace := by
  have htr_tend : Tendsto (fun n ↦ (altProjSeq π hm Qs P n).trace) atTop
      (𝓝 (altProjLimit π hm Qs P).trace) :=
    ((continuous_id.matrix_trace).tendsto _).comp
      (tendsto_altProjSeq_altProjLimit hm hπ hP hrev hQ hQst)
  rw [funext (trace_altProjSeq hm hπ hQ)] at htr_tend
  exact tendsto_nhds_unique htr_tend tendsto_const_nhds

/-- Frobenius Pythagorean identity at $R_\infty$: for any $n$ and $E \in \mathcal{F}$,
$\|R_n - E\|_F^2 = \|R_n - R_\infty\|_F^2 + \|R_\infty - E\|_F^2$. -/
theorem weightedFrobeniusNormSq_altProjSeq_pythagorean_altProjLimit {π : S → ℝ} {m : ℕ}
    (hm : 0 < m) {Qs : Fin m → Matrix S S ℝ} {P E : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k))
    (hE : E ∈ commonFrobSubspace Qs) (n : ℕ) :
    weightedFrobeniusNormSq π (altProjSeq π hm Qs P n - E) =
      weightedFrobeniusNormSq π (altProjSeq π hm Qs P n - altProjLimit π hm Qs P) +
      weightedFrobeniusNormSq π (altProjLimit π hm Qs P - E) := by
  set R := altProjSeq π hm Qs P
  set L := altProjLimit π hm Qs P
  have hL_frob := (altProjLimit_mem_reversible_and_common hm hπ hP hrev hQ hQst).2.2.2
  have hdiff : ∀ k : ℕ,
      weightedFrobeniusNormSq π (R n - E) - weightedFrobeniusNormSq π (R (n + k) - E) =
      weightedFrobeniusNormSq π (R n - L) - weightedFrobeniusNormSq π (R (n + k) - L) := fun k ↦ by
    have h1 := weightedFrobeniusNormSq_altProjSeq_decomp_frobSubspace hm hπ hrev hQ hE
      (Nat.le_add_right n k)
    have h2 := weightedFrobeniusNormSq_altProjSeq_decomp_frobSubspace hm hπ hrev hQ hL_frob
      (Nat.le_add_right n k)
    linarith
  have htend : Tendsto (fun k ↦ R (n + k)) atTop (𝓝 L) :=
    (tendsto_altProjSeq_altProjLimit hm hπ hP hrev hQ hQst).comp (tendsto_add_left_atTop n)
  have ht1 : Tendsto (fun k ↦ weightedFrobeniusNormSq π (R n - E) -
      weightedFrobeniusNormSq π (R (n + k) - E)) atTop
      (𝓝 (weightedFrobeniusNormSq π (R n - E) - weightedFrobeniusNormSq π (L - E))) :=
    tendsto_const_nhds.sub ((((continuous_weightedFrobeniusNormSq π).comp
      (continuous_id.sub (continuous_const (y := E)))).tendsto L).comp htend)
  have ht2 : Tendsto (fun k ↦ weightedFrobeniusNormSq π (R n - L) -
      weightedFrobeniusNormSq π (R (n + k) - L)) atTop
      (𝓝 (weightedFrobeniusNormSq π (R n - L) - 0)) :=
    tendsto_const_nhds.sub (by
      simpa [Function.comp_def, weightedFrobeniusNormSq_zero] using
        (((continuous_weightedFrobeniusNormSq π).comp
          (continuous_id.sub (continuous_const (y := L)))).tendsto L).comp htend)
  rw [funext hdiff] at ht1
  linarith [tendsto_nhds_unique ht1 ht2]

/-- Section 4.2 ($R_\infty = R_\infty'$): $R_\infty$ is the unique minimizer of the
$\pi$-weighted squared-Frobenius distance $\|P - M\|_F^2$ over $M \in \mathcal{F}$. -/
theorem altProjLimit_isUniqueFrobMinimizer {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P E : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k))
    (hE : E ∈ commonFrobSubspace Qs) :
    weightedFrobeniusNormSq π (P - altProjLimit π hm Qs P) ≤
      weightedFrobeniusNormSq π (P - E) ∧
    (weightedFrobeniusNormSq π (P - altProjLimit π hm Qs P) =
      weightedFrobeniusNormSq π (P - E) ↔ E = altProjLimit π hm Qs P) := by
  have hpyth := weightedFrobeniusNormSq_altProjSeq_pythagorean_altProjLimit hm hπ hP hrev hQ hQst
    hE 0
  simp only [altProjSeq_zero] at hpyth
  have hnn := weightedFrobeniusNormSq_nonneg hπ.pos (altProjLimit π hm Qs P - E)
  refine ⟨by linarith, ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩⟩
  have h0 : weightedFrobeniusNormSq π (altProjLimit π hm Qs P - E) = 0 := by linarith
  exact (sub_eq_zero.mp ((weightedFrobeniusNormSq_eq_zero_iff hπ.pos _).mp h0)).symm

/-- Proposition 4.2 (`prop:usefuldecomp`), third item: the alternating projection limit is
invariant along the trajectory, $R_\infty(Q_0, \ldots, Q_{m-1}, R_l) =
R_\infty(Q_0, \ldots, Q_{m-1}, P)$. -/
theorem altProjLimit_altProjSeq {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) (l : ℕ) :
    altProjLimit π hm Qs (altProjSeq π hm Qs P l) = altProjLimit π hm Qs P := by
  set L := altProjLimit π hm Qs P
  set L' := altProjLimit π hm Qs (altProjSeq π hm Qs P l)
  have hRl_st := isStochasticMatrix_altProjSeq hm hπ hP (hrev.isStationaryMeasure hP) hQ hQst l
  have hRl_rev := isReversibleMeasure_altProjSeq hm hπ hrev hQ l
  have hL_frob := (altProjLimit_mem_reversible_and_common hm hπ hP hrev hQ hQst).2.2.2
  have hL'_frob := (altProjLimit_mem_reversible_and_common hm hπ hRl_st hRl_rev hQ hQst).2.2.2
  have hminP := (altProjLimit_isUniqueFrobMinimizer hm hπ hP hrev hQ hQst hL'_frob).1
  have hminRl := (altProjLimit_isUniqueFrobMinimizer hm hπ hRl_st hRl_rev hQ hQst hL_frob).1
  have hd1 := weightedFrobeniusNormSq_altProjSeq_decomp_frobSubspace hm hπ hrev hQ hL_frob
    (Nat.zero_le l)
  have hd2 := weightedFrobeniusNormSq_altProjSeq_decomp_frobSubspace hm hπ hrev hQ hL'_frob
    (Nat.zero_le l)
  simp only [altProjSeq_zero] at hd1 hd2
  exact (altProjLimit_isUniqueFrobMinimizer hm hπ hP hrev hQ hQst hL'_frob).2.mp (by linarith)

/-- Helper: Reynolds averaging over the finite subgroup generated by the permutations $\psi_k$
coincides with `altProjLimit` and therefore preserves support (`R_∞ x y = 0 → R_n x y = 0`). -/
private lemma altProjLimit_eq_zero_imp {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k))
    (n : ℕ) (x y : S) (h0 : altProjLimit π hm Qs P x y = 0) :
    altProjSeq π hm Qs P n x y = 0 := by
  choose ψ hψ hQψ using fun k : Fin m ↦
    (isIsometricInvolution_and_stochastic_iff_permMatrix hπ (Qs k)).mp ⟨hQ k, hQst k⟩
  let G : Subgroup (Equiv.Perm S) := Subgroup.closure (Set.range ψ)
  have _ : Fintype G := Fintype.ofFinite G
  have hG_pres : ∀ g : G, ∀ z : S, π z = π (g.1 z) := fun ⟨g, hg⟩ ↦
    Subgroup.closure_induction (p := fun g _ ↦ ∀ z : S, π z = π (g z))
      (by rintro _ ⟨k, rfl⟩ z; exact ((isEquiProbInvolution_iff π (ψ k)).mp (hψ k)).2 z)
      (fun _ ↦ rfl) (fun _ _ _ _ ha hb z ↦ (hb z).trans (ha _))
      (fun a _ ha z ↦ by simpa using (ha (a⁻¹ z)).symm) hg
  set Rn := altProjSeq π hm Qs P n
  have hRn_st := isStochasticMatrix_altProjSeq hm hπ hP (hrev.isStationaryMeasure hP) hQ hQst n
  have hRn_rev := isReversibleMeasure_altProjSeq hm hπ hrev hQ n
  set Avg : Matrix S S ℝ :=
    ((Fintype.card G : ℝ)⁻¹) • ∑ g : G, g.1.permMatrix ℝ * Rn * g.1⁻¹.permMatrix ℝ
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hψinv : ∀ k : Fin m, (ψ k)⁻¹ = ψ k := fun k ↦ by
    ext z; simpa using (((isEquiProbInvolution_iff π (ψ k)).mp (hψ k)).1 ((ψ k)⁻¹ z)).symm
  have hAvg_frob : Avg ∈ commonFrobSubspace Qs := by
    rw [mem_commonFrobSubspace_iff]; intro k
    have hkG : ψ k ∈ G := Subgroup.subset_closure ⟨k, rfl⟩
    have hbij : ∀ g : G,
        Qs k * (g.1.permMatrix ℝ * Rn * g.1⁻¹.permMatrix ℝ) * Qs k =
          (g * ⟨ψ k, hkG⟩).1.permMatrix ℝ * Rn * ((g * ⟨ψ k, hkG⟩).1⁻¹).permMatrix ℝ := fun g ↦ by
      rw [hQψ k, show (ψ k).permMatrix ℝ * (g.1.permMatrix ℝ * Rn * g.1⁻¹.permMatrix ℝ) *
          (ψ k).permMatrix ℝ = ((ψ k).permMatrix ℝ * g.1.permMatrix ℝ) * Rn *
            (g.1⁻¹.permMatrix ℝ * (ψ k).permMatrix ℝ) by simp only [Matrix.mul_assoc],
        ← Matrix.permMatrix_mul, ← Matrix.permMatrix_mul]
      simp [Subgroup.coe_mul, _root_.mul_inv_rev, hψinv k]
    rw [show Avg = ((Fintype.card G : ℝ)⁻¹) •
      ∑ g : G, g.1.permMatrix ℝ * Rn * g.1⁻¹.permMatrix ℝ from rfl,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1; simp_rw [hbij]
    exact (Equiv.sum_comp (Equiv.mulRight (⟨ψ k, hkG⟩ : G))
      (fun g : G ↦ g.1.permMatrix ℝ * Rn * g.1⁻¹.permMatrix ℝ)).symm
  have hG_fix : ∀ E ∈ commonFrobSubspace Qs, ∀ g : G,
      g.1.permMatrix ℝ * E * g.1⁻¹.permMatrix ℝ = E := fun E hE ⟨g, hg⟩ ↦
    Subgroup.closure_induction (p := fun g _ ↦ g.permMatrix ℝ * E * g⁻¹.permMatrix ℝ = E)
      (by rintro _ ⟨k, rfl⟩; rw [hψinv k, ← hQψ k]
          exact ((mem_commonFrobSubspace_iff Qs E).mp hE k).symm)
      (by simp)
      (fun a b _ _ ha hb ↦ by
        rw [Matrix.permMatrix_mul, _root_.mul_inv_rev, Matrix.permMatrix_mul,
          show b.permMatrix ℝ * a.permMatrix ℝ * E * (a⁻¹.permMatrix ℝ * b⁻¹.permMatrix ℝ) =
            b.permMatrix ℝ * (a.permMatrix ℝ * E * a⁻¹.permMatrix ℝ) * b⁻¹.permMatrix ℝ by
            simp only [Matrix.mul_assoc], ha, hb])
      (fun a _ ha ↦ by
        have h1 : a⁻¹.permMatrix ℝ * a.permMatrix ℝ = 1 := by
          rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
        rw [inv_inv, show a⁻¹.permMatrix ℝ * E * a.permMatrix ℝ =
          a⁻¹.permMatrix ℝ * (a.permMatrix ℝ * E * a⁻¹.permMatrix ℝ) * a.permMatrix ℝ by rw [ha],
          show a⁻¹.permMatrix ℝ * (a.permMatrix ℝ * E * a⁻¹.permMatrix ℝ) * a.permMatrix ℝ =
            (a⁻¹.permMatrix ℝ * a.permMatrix ℝ) * E * (a⁻¹.permMatrix ℝ * a.permMatrix ℝ) by
            simp only [Matrix.mul_assoc], h1, Matrix.one_mul, Matrix.mul_one]) hg
  have horth : ∀ E ∈ commonFrobSubspace Qs, weightedFrobeniusInner π (Rn - Avg) E = 0 := by
    intro E hE
    have hconj_inner : ∀ g : G,
        weightedFrobeniusInner π (g.1.permMatrix ℝ * Rn * g.1⁻¹.permMatrix ℝ) E =
          weightedFrobeniusInner π Rn E := fun g ↦ by
      rw [weightedFrobeniusInner_eq_trace_weightedAdjoint_mul,
        weightedFrobeniusInner_eq_trace_weightedAdjoint_mul,
        weightedAdjoint_mul hπ.ne_zero, weightedAdjoint_mul hπ.ne_zero,
        weightedAdjoint_permMatrix_of_preserves hπ.pos (hG_pres g),
        weightedAdjoint_permMatrix_of_preserves hπ.pos
          (fun z ↦ by simpa using (hG_pres g (g.1⁻¹ z)).symm), inv_inv]
      calc (g.1.permMatrix ℝ * (weightedAdjoint π Rn * g.1⁻¹.permMatrix ℝ) * E).trace
          = (weightedAdjoint π Rn * g.1⁻¹.permMatrix ℝ * E * g.1.permMatrix ℝ).trace := by
              rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = (weightedAdjoint π Rn * (g.1⁻¹.permMatrix ℝ * E * g.1.permMatrix ℝ)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (weightedAdjoint π Rn * E).trace := by
              simpa [inv_inv] using
                congrArg (fun M ↦ (weightedAdjoint π Rn * M).trace) (hG_fix E hE g⁻¹)
    have hsum : ∀ (t : Finset G),
        weightedFrobeniusInner π (∑ g ∈ t, g.1.permMatrix ℝ * Rn * g.1⁻¹.permMatrix ℝ) E =
          ∑ g ∈ t, weightedFrobeniusInner π (g.1.permMatrix ℝ * Rn * g.1⁻¹.permMatrix ℝ) E := by
      intro t; induction t using Finset.induction_on with
      | empty => simp [weightedFrobeniusInner_def]
      | @insert g t hg ih =>
        rw [Finset.sum_insert hg, Finset.sum_insert hg, weightedFrobeniusInner_add_left, ih]
    have hAvg_inner : weightedFrobeniusInner π Avg E = weightedFrobeniusInner π Rn E := by
      rw [weightedFrobeniusInner_smul_left, hsum]
      simp_rw [hconj_inner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcard_pos.ne']
    rw [show Rn - Avg = Rn + (-1 : ℝ) • Avg by simp [sub_eq_add_neg],
      weightedFrobeniusInner_add_left, weightedFrobeniusInner_smul_left, hAvg_inner]; ring
  have hAvg_eq : Avg = altProjLimit π hm Qs P := by
    rw [← altProjLimit_altProjSeq hm hπ hP hrev hQ hQst n]
    set Ln := altProjLimit π hm Qs Rn
    have hLn_frob := (altProjLimit_mem_reversible_and_common hm hπ hRn_st hRn_rev hQ hQst).2.2.2
    have hmin := (altProjLimit_isUniqueFrobMinimizer hm hπ hRn_st hRn_rev hQ hQst hAvg_frob).1
    have hpyth : weightedFrobeniusNormSq π (Rn - Ln) =
        weightedFrobeniusNormSq π (Rn - Avg) + weightedFrobeniusNormSq π (Avg - Ln) := by
      have horth' := horth (Avg - Ln) (Submodule.sub_mem _ hAvg_frob hLn_frob)
      rw [show Rn - Ln = (Rn - Avg) + (Avg - Ln) by abel, weightedFrobeniusNormSq_def,
        weightedFrobeniusInner_add_left, weightedFrobeniusInner_add_right,
        weightedFrobeniusInner_add_right, weightedFrobeniusInner_comm π (Avg - Ln), horth',
        ← weightedFrobeniusNormSq_def, ← weightedFrobeniusNormSq_def]; ring
    have hzero : weightedFrobeniusNormSq π (Avg - Ln) = 0 := by
      linarith [weightedFrobeniusNormSq_nonneg hπ.pos (Avg - Ln)]
    exact sub_eq_zero.mp ((weightedFrobeniusNormSq_eq_zero_iff hπ.pos _).mp hzero)
  rw [← hAvg_eq] at h0
  have hsum_nn : ∀ g : G, 0 ≤ (g.1.permMatrix ℝ * Rn * g.1⁻¹.permMatrix ℝ) x y := fun g ↦ by
    rw [Matrix.mul_assoc, permMatrix_mul_apply, mul_permMatrix_apply]; exact hRn_st.nonneg _ _
  have hterm_le := single_le_sum (fun g _ ↦ hsum_nn g) (mem_univ (1 : G))
  have hsum_eq0 : ∑ g : G, (g.1.permMatrix ℝ * Rn * g.1⁻¹.permMatrix ℝ) x y = 0 := by
    simp only [Avg, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hcard_pos.ne')
  simpa using le_antisymm (hterm_le.trans_eq hsum_eq0) (hsum_nn 1)

omit [DecidableEq S] in
/-- Continuity of `weightedKLDiv π · E` along a sequence supported within `E`. -/
private lemma tendsto_weightedKLDiv_left_of_supp {π : S → ℝ} {R : ℕ → Matrix S S ℝ}
    {L E : Matrix S S ℝ} (hπ : FullSupportProbDist π)
    (hR : ∀ n, IsStochasticMatrix (R n)) (hL : IsStochasticMatrix L) (hE : IsStochasticMatrix E)
    (hRsupp : ∀ n x y, E x y = 0 → R n x y = 0) (hLsupp : ∀ x y, E x y = 0 → L x y = 0)
    (htend : Tendsto R atTop (𝓝 L)) :
    Tendsto (fun n ↦ weightedKLDiv π (R n) E) atTop (𝓝 (weightedKLDiv π L E)) := by
  have hform : ∀ M : Matrix S S ℝ, IsStochasticMatrix M → (∀ x y, E x y = 0 → M x y = 0) →
      weightedKLDiv π M E = ENNReal.ofReal (∑ x : S, π x * ∑ y : S,
        if E x y = 0 then 0 else M x y * Real.log (M x y) - M x y * Real.log (E x y)) := by
    intro M hM hMsupp
    rw [weightedKLDiv_eq_ofReal_sum hπ hM hE hMsupp]
    congr 1; refine sum_congr rfl fun x _ ↦ congrArg _ (sum_congr rfl fun y _ ↦ ?_)
    by_cases hE0 : E x y = 0
    · simp [hE0, hMsupp x y hE0]
    · simp only [hE0, ↓reduceIte]
      by_cases hM0 : M x y = 0
      · simp [hM0]
      · rw [Real.log_div hM0 hE0]; ring
  simp_rw [fun n ↦ hform (R n) (hR n) (hRsupp n), hform L hL hLsupp]
  refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
  have hcont : Continuous (fun M : Matrix S S ℝ ↦ ∑ x : S, π x * ∑ y : S,
      if E x y = 0 then 0 else M x y * Real.log (M x y) - M x y * Real.log (E x y)) :=
    continuous_sum_finset _ fun x _ ↦ continuous_const.mul (continuous_sum_finset _ fun y _ ↦ by
      split_ifs
      · exact continuous_const
      · exact (Real.continuous_mul_log.comp (continuous_id.matrix_elem x y)).sub
          ((continuous_id.matrix_elem x y).mul continuous_const))
  exact (hcont.tendsto L).comp htend

private lemma weightedKLDiv_altProjSeq_decomp_range {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P E : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k))
    (hE : E ∈ commonPiQSelfAdjoint π Qs) (n k : ℕ) :
    weightedKLDiv π (altProjSeq π hm Qs P n) E =
      (∑ j ∈ Finset.range k, weightedKLDiv π (altProjSeq π hm Qs P (n + j))
        (altProjSeq π hm Qs P (n + j + 1))) +
      weightedKLDiv π (altProjSeq π hm Qs P (n + k)) E := by
  rw [weightedKLDiv_altProjSeq_decomp hm hπ hP hPstat hQ hQst hE (Nat.le_add_right n k)]
  congr 1; rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

/-- Section 4.2: infinite KL telescoping identity
$D^\pi_{KL}(R_n \| R_\infty) = \sum_{j=n}^{\infty} D^\pi_{KL}(R_j \| R_{j+1})$. -/
theorem weightedKLDiv_altProjSeq_altProjLimit_eq_tsum {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) (n : ℕ) :
    weightedKLDiv π (altProjSeq π hm Qs P n) (altProjLimit π hm Qs P) =
      ∑' j : ℕ, weightedKLDiv π (altProjSeq π hm Qs P (n + j))
        (altProjSeq π hm Qs P (n + j + 1)) := by
  set R := altProjSeq π hm Qs P
  set L := altProjLimit π hm Qs P
  have hPstat := hrev.isStationaryMeasure hP
  obtain ⟨hL_st, _, hL_comm, _⟩ := altProjLimit_mem_reversible_and_common hm hπ hP hrev hQ hQst
  have hrem : Tendsto (fun k : ℕ ↦ weightedKLDiv π (R (n + k)) L) atTop (𝓝 0) := by
    have h := tendsto_weightedKLDiv_left_of_supp hπ
      (fun k ↦ isStochasticMatrix_altProjSeq hm hπ hP hPstat hQ hQst (n + k)) hL_st hL_st
      (fun k x y h0 ↦ altProjLimit_eq_zero_imp hm hπ hP hrev hQ hQst (n + k) x y h0)
      (fun _ _ h0 ↦ h0)
      ((tendsto_altProjSeq_altProjLimit hm hπ hP hrev hQ hQst).comp (tendsto_add_left_atTop n))
    rwa [(weightedKLDiv_eq_zero_iff hπ hL_st hL_st).mpr rfl] at h
  have hsum_tend := (ENNReal.tendsto_nat_tsum
    (fun j : ℕ ↦ weightedKLDiv π (R (n + j)) (R (n + j + 1)))).add hrem
  rw [add_zero, show (fun k : ℕ ↦
      (∑ j ∈ Finset.range k, weightedKLDiv π (R (n + j)) (R (n + j + 1))) +
      weightedKLDiv π (R (n + k)) L) = fun _ ↦ weightedKLDiv π (R n) L from funext fun k ↦
      (weightedKLDiv_altProjSeq_decomp_range hm hπ hP hPstat hQ hQst hL_comm n k).symm]
    at hsum_tend
  exact tendsto_nhds_unique tendsto_const_nhds hsum_tend

/-- KL Pythagorean identity at $R_\infty$: for any $n \in \mathbb{N}$ and $E \in \mathcal{E}$,
$D^\pi_{KL}(R_n \| E) = D^\pi_{KL}(R_n \| R_\infty) + D^\pi_{KL}(R_\infty \| E)$. -/
theorem weightedKLDiv_altProjSeq_pythagorean_altProjLimit {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P E : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k))
    (hE : E ∈ commonPiQSelfAdjoint π Qs) (n : ℕ) :
    weightedKLDiv π (altProjSeq π hm Qs P n) E =
      weightedKLDiv π (altProjSeq π hm Qs P n) (altProjLimit π hm Qs P) +
      weightedKLDiv π (altProjLimit π hm Qs P) E := by
  set R := altProjSeq π hm Qs P
  set L := altProjLimit π hm Qs P
  have hPstat := hrev.isStationaryMeasure hP
  have hRn_st := isStochasticMatrix_altProjSeq hm hπ hP hPstat hQ hQst n
  obtain ⟨hL_st, _, _, _⟩ := altProjLimit_mem_reversible_and_common hm hπ hP hrev hQ hQst
  have hE_st : IsStochasticMatrix E :=
    ((isPiQSelfAdjoint_iff π (Qs ⟨0, hm⟩) E).mp ((mem_commonPiQSelfAdjoint_iff π Qs E).mp hE _)).1
  by_cases hsupp : ∀ x y : S, E x y = 0 → R n x y = 0
  · have hsupp_all : ∀ k : ℕ, ∀ x y : S, E x y = 0 → R (n + k) x y = 0 := fun k ↦ by
      induction k with
      | zero => simpa using hsupp
      | succ k ih =>
        intro x y hExy
        set idx : Fin m := ⟨(n + k) % m, Nat.mod_lt _ hm⟩
        obtain ⟨ψ, hψ, hQψ⟩ :=
          (isIsometricInvolution_and_stochastic_iff_permMatrix hπ (Qs idx)).mp ⟨hQ idx, hQst idx⟩
        have hψsymm : ∀ z, ψ.symm z = ψ z := fun z ↦ by
          simpa using (((isEquiProbInvolution_iff π ψ).mp hψ).1 (ψ.symm z)).symm
        have hEadj := ((isPiQSelfAdjoint_iff π (Qs idx) E).mp
          ((mem_commonPiQSelfAdjoint_iff π Qs E).mp hE idx)).2.2
        have hEψ : E (ψ y) (ψ x) = 0 := by
          have h := congrFun (congrFun hEadj y) x
          rw [weightedAdjoint_apply, hQψ, Matrix.mul_assoc, permMatrix_mul_apply,
            mul_permMatrix_apply, hψsymm, hExy, mul_zero] at h
          exact h.symm
        have hRnk_ψxy : R (n + k) (ψ x) (ψ y) = 0 := by
          have hdb : π (ψ x) * R (n + k) (ψ x) (ψ y) = π (ψ y) * R (n + k) (ψ y) (ψ x) :=
            isReversibleMeasure_altProjSeq hm hπ hrev hQ (n + k) (ψ x) (ψ y)
          rw [ih (ψ y) (ψ x) hEψ, mul_zero] at hdb
          exact (mul_eq_zero.mp hdb).resolve_left (hπ.ne_zero (ψ x))
        have hstep : R (n + (k + 1)) = frobProj (Qs idx) (R (n + k)) := by
          rw [← Nat.add_assoc]; exact altProjSeq_eq_frobProj hm hπ hrev hQ (n + k)
        rw [hstep, frobProj_apply, hQψ, Matrix.mul_assoc, permMatrix_mul_apply,
          mul_permMatrix_apply, hψsymm, ih x y hExy, hRnk_ψxy]; ring
    have htend : Tendsto (fun k ↦ R (n + k)) atTop (𝓝 L) :=
      (tendsto_altProjSeq_altProjLimit hm hπ hP hrev hQ hQst).comp (tendsto_add_left_atTop n)
    have hLsupp : ∀ x y : S, E x y = 0 → L x y = 0 := fun x y hExy ↦ by
      have ht := (tendsto_matrix_iff.mp htend) x y
      rw [show (fun k ↦ R (n + k) x y) = fun _ ↦ 0 from funext fun k ↦ hsupp_all k x y hExy] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    have hsum_tend := (ENNReal.tendsto_nat_tsum
      (fun j : ℕ ↦ weightedKLDiv π (R (n + j)) (R (n + j + 1)))).add
      (tendsto_weightedKLDiv_left_of_supp hπ
        (fun k ↦ isStochasticMatrix_altProjSeq hm hπ hP hPstat hQ hQst (n + k))
        hL_st hE_st hsupp_all hLsupp htend)
    rw [show (fun k : ℕ ↦
        (∑ j ∈ Finset.range k, weightedKLDiv π (R (n + j)) (R (n + j + 1))) +
        weightedKLDiv π (R (n + k)) E) = fun _ ↦ weightedKLDiv π (R n) E from funext fun k ↦
        (weightedKLDiv_altProjSeq_decomp_range hm hπ hP hPstat hQ hQst hE n k).symm] at hsum_tend
    rw [weightedKLDiv_altProjSeq_altProjLimit_eq_tsum hm hπ hP hrev hQ hQst n]
    exact tendsto_nhds_unique tendsto_const_nhds hsum_tend
  · have hnsuppL : ¬ ∀ x y : S, E x y = 0 → L x y = 0 := fun hLsupp ↦
      hsupp fun x y hExy ↦ altProjLimit_eq_zero_imp hm hπ hP hrev hQ hQst n x y (hLsupp x y hExy)
    rw [weightedKLDiv_eq_top_of_not_supp hπ hRn_st hE_st hsupp,
      weightedKLDiv_eq_top_of_not_supp hπ hL_st hE_st hnsuppL, add_top]

/-- Uniqueness of the information projection $R_\infty$ (Section 4 & Theorem 4.1):
for every $E \in \mathcal{E}$, $D^\pi_{KL}(P \| R_\infty) \le D^\pi_{KL}(P \| E)$, with
equality if and only if $E = R_\infty$. -/
theorem altProjLimit_isUniqueKLMinimizer {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P E : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k))
    (hE : E ∈ commonPiQSelfAdjoint π Qs) :
    weightedKLDiv π P (altProjLimit π hm Qs P) ≤ weightedKLDiv π P E ∧
    (weightedKLDiv π P (altProjLimit π hm Qs P) = weightedKLDiv π P E ↔
      E = altProjLimit π hm Qs P) := by
  have hpyth := weightedKLDiv_altProjSeq_pythagorean_altProjLimit hm hπ hP hrev hQ hQst hE 0
  simp only [altProjSeq_zero] at hpyth
  obtain ⟨hL_st, _, _, _⟩ := altProjLimit_mem_reversible_and_common hm hπ hP hrev hQ hQst
  have hE_st : IsStochasticMatrix E :=
    ((isPiQSelfAdjoint_iff π (Qs ⟨0, hm⟩) E).mp ((mem_commonPiQSelfAdjoint_iff π Qs E).mp hE _)).1
  have hfin : weightedKLDiv π P (altProjLimit π hm Qs P) ≠ ⊤ := by
    rw [weightedKLDiv_eq_ofReal_sum hπ hP hL_st fun x y h0 ↦ by
      simpa [altProjSeq_zero] using altProjLimit_eq_zero_imp hm hπ hP hrev hQ hQst 0 x y h0]
    exact ENNReal.ofReal_ne_top
  refine ⟨by rw [hpyth]; exact le_self_add, ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩⟩
  rw [hpyth] at heq
  have h0 : weightedKLDiv π (altProjLimit π hm Qs P) E = 0 :=
    (ENNReal.add_right_inj hfin).mp (by simpa [add_zero] using heq.symm)
  exact ((weightedKLDiv_eq_zero_iff hπ hL_st hE_st).mp h0).symm

end Theorem41AndRemarks

end Papers.arxiv_2411_08295
