module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Kuo Chen, Arnab Sen, Qiang Wu, "Joint
   parameter estimations for spin glasses", arXiv:2406.10760, https://arxiv.org/abs/2406.10760.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10760.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Papers.arxiv_2406_10760.Pseudolikelihood
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Independence.Basic

/-!
# Counterexamples for Documented Source Discrepancies (`arXiv:2406.10760`)

This module provides compiling, genuine-carrier counterexamples documenting four statement
discrepancies in `main.tex` (`arXiv:2406.10760`), each proved under
all standing assumptions of the paper:

1. **Equation `eq:likeli` (Section 1.2, line 122)** — `erratum_eq_likeli_log_two_counterexample`:
   The expanded log-pseudolikelihood prints a trailing $-\log 2$ instead of $-N \log 2$; on
   $V = \mathrm{Fin}\,2$ with $J = 0$, $\beta = 1$, $h = 0$, the exact conditional-product
   log-pseudolikelihood equals $-2 \log 2 \ne -\log 2$.
2. **Theorem 1.5 (`thm:TN-check`, Section 1.3, lines 372–382)** —
   `erratum_thm_TN_check_missing_deg_bound_counterexample`:
   The printed statement cites Assumption `ass:graph` (i) ($d \gg \log N$) and $d \to \infty$
   without the maximum-degree condition `ass:graph` (ii) ($d_{\max} \le C d$). On the
   clique-plus-isolated graph family `cliquePlusIsolatedGraph` with i.i.d. Rademacher symmetric
   disorder `rademacherSymmMatrix`, all printed hypotheses hold while
   $\min_{\sigma} \widetilde{T}_N(\sigma) \to 0$ deterministically.
3. **Theorem 1.7 (`thm:conclu`, Section 1.3, lines 400–407)** —
   `erratum_thm_conclu_zero_disorder_counterexample`:
   A $\kappa^2$-sub-Gaussian disorder matrix with zero variance (identically $G = 0$) on complete
   graphs satisfies both Assumption `ass:graph` and `IsSubgaussianSymmMatrix`, yet the bivariate
   score system has no unique root (`IsMPLE`) for any spin configuration, so MPLE existence has
   probability $0$.
4. **Remark 1.6 (Section 1.3, line 389)** — `erratum_remark_sphere_scaling_counterexample`:
   The continuous-sphere scaling factor is printed as $\gamma = N^{-1/2} \|J^{-1} \mathbf{1}\|_2$
   instead of $\sqrt{N} / \|J^{-1} \mathbf{1}\|_2$; on $V = \mathrm{Fin}\,2$ with symmetric
   zero-diagonal nonsingular $J = \begin{pmatrix} 0 & 2 \\ 2 & 0 \end{pmatrix}$, the printed
   scaling yields $\|\gamma J^{-1} \mathbf{1}\|_2^2 = 1/8 \ne 2$, whereas the reciprocal scaling
   attains norm squared $2$.

## Main declarations

- `Papers.arxiv_2406_10760.erratum_eq_likeli_log_two_counterexample`
- `Papers.arxiv_2406_10760.cliquePlusIsolatedGraph`,
  `Papers.arxiv_2406_10760.rademacherSymmMeasure`,
  `Papers.arxiv_2406_10760.rademacherSymmMatrix`
- `Papers.arxiv_2406_10760.erratum_thm_TN_check_missing_deg_bound_counterexample`
- `Papers.arxiv_2406_10760.erratum_thm_conclu_zero_disorder_counterexample`
- `Papers.arxiv_2406_10760.erratum_remark_sphere_scaling_counterexample`

## Source correspondence

In `main.tex` (`arXiv:2406.10760`):
- Section 1.2 (`\label{eq:likeli}`, line 122): `erratum_eq_likeli_log_two_counterexample`.
- Section 1.3 (`\label{thm:TN-check}`, lines 372–382):
  `erratum_thm_TN_check_missing_deg_bound_counterexample`.
- Section 1.3 (`\label{thm:conclu}`, lines 400–407):
  `erratum_thm_conclu_zero_disorder_counterexample`.
- Section 1.3 Remark (line 389): `erratum_remark_sphere_scaling_counterexample`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2406_10760

/-! ### 1. Equation `eq:likeli`: Trailing `-\log 2` vs `-N \log 2` -/

section Discrepancy1

/-- Counterexample for the trailing $-\log 2$ term in `eq:likeli` (`main.tex` line 122): on
$V = \mathrm{Fin}\,2$ with $J = 0$, $\beta = 1$, $h = 0$, and $\sigma \equiv \mathrm{true}$, all
standing assumptions hold and the exact conditional-product log-pseudolikelihood equals
$-2 \log 2$, whereas the printed expansion with a single trailing $-\log 2$ equals $-\log 2$. -/
theorem erratum_eq_likeli_log_two_counterexample :
    let J : Matrix (Fin 2) (Fin 2) ℝ := 0
    let β : ℝ := 1
    let h : ℝ := 0
    let σ : Fin 2 → Bool := fun _ ↦ true
    J.IsSymm ∧ (∀ i, J i i = 0) ∧ 0 < β ∧
      Real.log (∏ i : Fin 2, spinGlassCondSingletonProb J β h σ i) = -2 * Real.log 2 ∧
      (∑ i : Fin 2, Real.log (spinGlassCondSingletonProb J β h σ i)) = -2 * Real.log 2 ∧
      (∑ i : Fin 2,
          (isingSpin (σ i) * (β * localField J σ i + h) -
            Real.log (Real.cosh (β * localField J σ i + h)))) - Real.log 2 = -Real.log 2 ∧
      (∑ i : Fin 2, Real.log (spinGlassCondSingletonProb J β h σ i)) ≠
        (∑ i : Fin 2,
          (isingSpin (σ i) * (β * localField J σ i + h) -
            Real.log (Real.cosh (β * localField J σ i + h)))) - Real.log 2 := by
  intro J β h σ
  have hJsymm : J.IsSymm := Matrix.isSymm_zero
  have hJdiag : ∀ i, J i i = 0 := fun _ ↦ rfl
  have hβ : 0 < β := one_pos
  have hfield : ∀ i : Fin 2, localField J σ i = 0 := fun i ↦ by
    simp [J, localField_apply]
  have hprod : Real.log (∏ i : Fin 2, spinGlassCondSingletonProb J β h σ i) = -2 * Real.log 2 := by
    rw [← pseudolikelihood_eq_sum_log_condProb hJsymm hJdiag σ β h, pseudolikelihood_def]
    simp_rw [hfield]
    simp [h]
  have hsum : (∑ i : Fin 2, Real.log (spinGlassCondSingletonProb J β h σ i)) = -2 * Real.log 2 := by
    rw [← Real.log_prod fun i _ ↦ (spinGlassCondSingletonProb_pos hJsymm hJdiag β h σ i).ne']
    exact hprod
  have hprinted :
      (∑ i : Fin 2,
        (isingSpin (σ i) * (β * localField J σ i + h) -
          Real.log (Real.cosh (β * localField J σ i + h)))) - Real.log 2 = -Real.log 2 := by
    simp_rw [hfield]
    simp [h]
  have hne : -2 * Real.log 2 ≠ -Real.log 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    linarith
  exact ⟨hJsymm, hJdiag, hβ, hprod, hsum, hprinted, by rw [hsum, hprinted]; exact hne⟩

end Discrepancy1

/-! ### 2. Theorem `thm:TN-check`: Missing Maximum-Degree Bound `ass:graph (ii)` -/

section Discrepancy2

/-- Clique-plus-isolated graph on `Fin N`: the first
$k(N) = \lfloor \sqrt{N} \rfloor \cdot \lfloor \sqrt{\lfloor \sqrt{N} \rfloor} \rfloor \approx
N^{3/4}$ vertices form a complete graph $K_{k(N)}$ and the remaining $N - k(N)$ vertices are
isolated. This family has average degree $d(N) = k(N)(k(N)-1)/N \approx N^{1/2} \gg \log N$
while violating $d_{\max} \le C d$ since $d_{\max} / d \approx N^{1/4} \to \infty$. -/
def cliquePlusIsolatedGraph (N : ℕ) : SimpleGraph (Fin N) where
  Adj i j :=
    i ≠ j ∧ i.val < Nat.sqrt N * Nat.sqrt (Nat.sqrt N) ∧
      j.val < Nat.sqrt N * Nat.sqrt (Nat.sqrt N)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem cliquePlusIsolatedGraph_adj (N : ℕ) (i j : Fin N) :
    (cliquePlusIsolatedGraph N).Adj i j ↔
      i ≠ j ∧ i.val < Nat.sqrt N * Nat.sqrt (Nat.sqrt N) ∧
        j.val < Nat.sqrt N * Nat.sqrt (Nat.sqrt N) := by
  rfl

/-- Decidable adjacency instance for `cliquePlusIsolatedGraph`. -/
instance instDecidableRelCliquePlusIsolatedGraphAdj (N : ℕ) :
    DecidableRel (cliquePlusIsolatedGraph N).Adj := fun i j ↦
  decidable_of_iff _ (cliquePlusIsolatedGraph_adj N i j).symm

/-- Product Rademacher probability measure on strictly upper-triangular coordinate pairs
$\{(i, j) \in \mathrm{Fin}\,N \times \mathrm{Fin}\,N \mid i < j\}$. -/
noncomputable def rademacherSymmMeasure (N : ℕ) :
    Measure ({p : Fin N × Fin N // p.1 < p.2} → ℝ) :=
  Measure.pi fun _ : {p : Fin N × Fin N // p.1 < p.2} ↦ rademacherMeasure

/-- Definitional unfolding of `rademacherSymmMeasure`. -/
theorem rademacherSymmMeasure_def (N : ℕ) :
    rademacherSymmMeasure N =
      Measure.pi fun _ : {p : Fin N × Fin N // p.1 < p.2} ↦ rademacherMeasure := by
  rfl

/-- `rademacherSymmMeasure N` is a probability measure for every $N$. -/
instance instIsProbabilityMeasureRademacherSymmMeasure (N : ℕ) :
    IsProbabilityMeasure (rademacherSymmMeasure N) := by
  rw [rademacherSymmMeasure_def]
  infer_instance

/-- Symmetric zero-diagonal random matrix on `Fin N` constructed from its strictly
upper-triangular entries. -/
def rademacherSymmMatrix (N : ℕ)
    (ω : {p : Fin N × Fin N // p.1 < p.2} → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if hlt : i < j then ω ⟨(i, j), hlt⟩
    else if hgt : j < i then ω ⟨(j, i), hgt⟩
    else 0

/-- Definitional unfolding of `rademacherSymmMatrix`. -/
theorem rademacherSymmMatrix_def (N : ℕ)
    (ω : {p : Fin N × Fin N // p.1 < p.2} → ℝ) :
    rademacherSymmMatrix N ω =
      Matrix.of fun i j ↦
        if hlt : i < j then ω ⟨(i, j), hlt⟩
        else if hgt : j < i then ω ⟨(j, i), hgt⟩
        else 0 := by
  rfl

@[simp, grind =]
theorem rademacherSymmMatrix_apply (N : ℕ)
    (ω : {p : Fin N × Fin N // p.1 < p.2} → ℝ) (i j : Fin N) :
    rademacherSymmMatrix N ω i j =
      if hlt : i < j then ω ⟨(i, j), hlt⟩
      else if hgt : j < i then ω ⟨(j, i), hgt⟩
      else 0 := by
  rfl

private lemma cliqueSize_le (N : ℕ) : Nat.sqrt N * Nat.sqrt (Nat.sqrt N) ≤ N :=
  (Nat.mul_le_mul_left _ (Nat.sqrt_le_self _)).trans (Nat.sqrt_le N)

private lemma cliqueSize_mul_sqrt_sqrt_le (N : ℕ) :
    (Nat.sqrt N * Nat.sqrt (Nat.sqrt N)) * Nat.sqrt (Nat.sqrt N) ≤ N := by
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ (Nat.sqrt_le (Nat.sqrt N))).trans (Nat.sqrt_le N)

private lemma card_fin_lt (N k : ℕ) (hk : k ≤ N) :
    #(Finset.univ.filter fun j : Fin N ↦ j.val < k) = k := by
  have h := Finset.card_bij (s := (Finset.univ : Finset (Fin k)))
    (t := Finset.univ.filter fun j : Fin N ↦ j.val < k)
    (fun a _ ↦ (⟨a.val, lt_of_lt_of_le a.isLt hk⟩ : Fin N))
    (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
    (fun a _ b _ hab ↦ Fin.ext (@congrArg (Fin N) ℕ _ _ Fin.val hab))
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  simpa using h.symm

private lemma cliquePlusIsolatedGraph_degree (N : ℕ) (i : Fin N) :
    (cliquePlusIsolatedGraph N).degree i =
      if i.val < Nat.sqrt N * Nat.sqrt (Nat.sqrt N) then
        Nat.sqrt N * Nat.sqrt (Nat.sqrt N) - 1
      else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  split_ifs with hi
  · have hset : (cliquePlusIsolatedGraph N).neighborFinset i =
        (Finset.univ.filter fun j : Fin N ↦
          j.val < Nat.sqrt N * Nat.sqrt (Nat.sqrt N)).erase i := by
      ext j; simp [SimpleGraph.mem_neighborFinset, cliquePlusIsolatedGraph_adj, hi, ne_comm]
    have hmem : i ∈ Finset.univ.filter (fun j : Fin N ↦
        j.val < Nat.sqrt N * Nat.sqrt (Nat.sqrt N)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [hset, Finset.card_erase_of_mem hmem,
      card_fin_lt N (Nat.sqrt N * Nat.sqrt (Nat.sqrt N)) (cliqueSize_le N)]
  · have hset : (cliquePlusIsolatedGraph N).neighborFinset i = ∅ := by
      ext j; simp [SimpleGraph.mem_neighborFinset, cliquePlusIsolatedGraph_adj, hi]
    rw [hset, Finset.card_empty]

private lemma cliquePlusIsolatedGraph_averageDegree_eq (N : ℕ) (hN : 1 ≤ N) :
    (cliquePlusIsolatedGraph N).averageDegree =
      ((Nat.sqrt N * Nat.sqrt (Nat.sqrt N) : ℕ) : ℝ) *
        (((Nat.sqrt N * Nat.sqrt (Nat.sqrt N) : ℕ) : ℝ) - 1) / (N : ℝ) := by
  have hs1 : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa using hN)
  have ht1 : 1 ≤ Nat.sqrt (Nat.sqrt N) := Nat.le_sqrt.mpr (by simpa using hs1)
  have hk1 : 1 ≤ Nat.sqrt N * Nat.sqrt (Nat.sqrt N) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  rw [SimpleGraph.averageDegree_eq_sum_degrees_div, Fintype.card_fin]
  congr 1
  have hsum : (∑ i : Fin N, ((cliquePlusIsolatedGraph N).degree i : ℝ)) =
      ∑ i : Fin N, if i.val < Nat.sqrt N * Nat.sqrt (Nat.sqrt N) then
        ((Nat.sqrt N * Nat.sqrt (Nat.sqrt N) - 1 : ℕ) : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [cliquePlusIsolatedGraph_degree N i]; split_ifs <;> simp
  rw [hsum, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
    card_fin_lt N (Nat.sqrt N * Nat.sqrt (Nat.sqrt N)) (cliqueSize_le N),
    Nat.cast_sub hk1, Nat.cast_one]

private lemma tendsto_sqrt_sqrt_atTop :
    Tendsto (fun N : ℕ ↦ (Nat.sqrt (Nat.sqrt N) : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨M, hM⟩ := exists_nat_ge b
  refine ⟨M ^ 4, fun N hN ↦ hM.trans (Nat.cast_le.mpr ?_)⟩
  have h1 : M ^ 2 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by nlinarith)
  exact Nat.le_sqrt.mpr (by nlinarith)

private lemma cliquePlusIsolatedGraph_averageDegree_ge {N : ℕ} (hN : 81 ≤ N) :
    ((Nat.sqrt (Nat.sqrt N) : ℝ) ^ 2) / 4 ≤ (cliquePlusIsolatedGraph N).averageDegree := by
  set s := Nat.sqrt N
  set t := Nat.sqrt s
  have hs9 : 9 ≤ s := Nat.le_sqrt.mpr (by omega)
  have ht3 : 3 ≤ t := Nat.le_sqrt.mpr (by omega)
  have hN_le : N ≤ 2 * (s * s) := by
    have hlt : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
    nlinarith
  have hk2 : 2 ≤ s * t := by nlinarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [cliquePlusIsolatedGraph_averageDegree_eq N (by omega), div_le_div_iff₀ (by norm_num) hN_pos]
  have hs_real : (N : ℝ) ≤ 2 * (s : ℝ) ^ 2 := by
    exact_mod_cast (by simpa [sq] using hN_le : N ≤ 2 * s ^ 2)
  have hk_ge2 : (2 : ℝ) ≤ (s : ℝ) * (t : ℝ) := by exact_mod_cast hk2
  change ((t : ℝ) ^ 2) * (N : ℝ) ≤ (((s * t : ℕ) : ℝ) * (((s * t : ℕ) : ℝ) - 1)) * 4
  rw [Nat.cast_mul]
  nlinarith [sq_nonneg (t : ℝ), sq_nonneg (s : ℝ)]

private lemma log_le_eight_mul_sqrt_sqrt {N : ℕ} (hN : 81 ≤ N) :
    Real.log (N : ℝ) ≤ 8 * (Nat.sqrt (Nat.sqrt N) : ℝ) := by
  set s := Nat.sqrt N
  set t := Nat.sqrt s
  have hs9 : 9 ≤ s := Nat.le_sqrt.mpr (by omega)
  have ht3 : 3 ≤ t := Nat.le_sqrt.mpr (by omega)
  have hN_le : N ≤ 2 * (s * s) := by
    have hlt : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N; nlinarith
  have hs_le : s ≤ 2 * (t * t) := by
    have hlt : s < (t + 1) * (t + 1) := Nat.lt_succ_sqrt s; nlinarith
  have hN_pow : (N : ℝ) ≤ (2 * (t : ℝ)) ^ 4 := by exact_mod_cast (by nlinarith : N ≤ (2 * t) ^ 4)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < 2 * (t : ℝ) := by positivity
  calc Real.log (N : ℝ)
      ≤ Real.log ((2 * (t : ℝ)) ^ 4) := Real.log_le_log hN_pos hN_pow
    _ = 4 * Real.log (2 * (t : ℝ)) := by rw [Real.log_pow]; norm_num
    _ ≤ 4 * (2 * (t : ℝ) - 1) := by linarith [Real.log_le_sub_one_of_pos ht_pos]
    _ ≤ 8 * (t : ℝ) := by linarith

private lemma cliquePlusIsolatedGraph_averageDegree_tendsto :
    Tendsto (fun N : ℕ ↦ (cliquePlusIsolatedGraph N).averageDegree) atTop atTop := by
  have hsq : Tendsto (fun N : ℕ ↦ (Nat.sqrt (Nat.sqrt N) : ℝ) ^ 2 / 4) atTop atTop := by
    refine (tendsto_atTop_mono' atTop ?_ tendsto_sqrt_sqrt_atTop).atTop_div_const
      (by norm_num : (0 : ℝ) < 4)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have ht1 : (1 : ℝ) ≤ (Nat.sqrt (Nat.sqrt N) : ℝ) := by
      exact_mod_cast Nat.le_sqrt.mpr (by simpa using Nat.le_sqrt.mpr (by simpa using hN))
    nlinarith
  refine tendsto_atTop_mono' atTop ?_ hsq
  filter_upwards [eventually_ge_atTop 81] with N hN
  exact cliquePlusIsolatedGraph_averageDegree_ge hN

private lemma cliquePlusIsolatedGraph_averageDegree_div_log_tendsto :
    Tendsto (fun N : ℕ ↦ (cliquePlusIsolatedGraph N).averageDegree / Real.log (N : ℝ))
      atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_sqrt_sqrt_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 32))
  filter_upwards [eventually_ge_atTop 81] with N hN
  have hs9 : 9 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have ht3 : 3 ≤ Nat.sqrt (Nat.sqrt N) := Nat.le_sqrt.mpr (by omega)
  set t : ℝ := (Nat.sqrt (Nat.sqrt N) : ℝ)
  have ht_pos : 0 < t := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [div_le_div_iff₀ (by norm_num) hlog_pos]
  nlinarith [log_le_eight_mul_sqrt_sqrt hN, cliquePlusIsolatedGraph_averageDegree_ge hN]

private lemma isThirdMomentSymmMatrix_rademacherSymmMatrix (N : ℕ) :
    IsThirdMomentSymmMatrix (rademacherSymmMeasure N) (rademacherSymmMatrix N) 1 := by
  rw [isThirdMomentSymmMatrix_iff]
  refine ⟨one_pos, ?_, fun _ _ ↦ by simp [rademacherSymmMatrix_apply], ?_, ?_, ?_⟩
  · intro ω; ext i j
    simp only [Matrix.transpose_apply, rademacherSymmMatrix_apply]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt, not_lt.mpr hlt.le]
    · simp
    · simp [hgt, not_lt.mpr hgt.le]
  · intro i j
    have hfun : (fun ω ↦ rademacherSymmMatrix N ω i j) =
        if hlt : i < j then fun ω ↦ ω ⟨(i, j), hlt⟩
        else if hgt : j < i then fun ω ↦ ω ⟨(j, i), hgt⟩ else fun _ ↦ (0 : ℝ) := by
      ext ω; split_ifs <;> simp [rademacherSymmMatrix_apply, *]
    rw [hfun]
    split_ifs <;> [exact measurable_pi_apply _; exact measurable_pi_apply _; exact measurable_const]
  · have heq : (fun (p : {p : Fin N × Fin N // p.1 < p.2}) ω ↦
        rademacherSymmMatrix N ω p.1.1 p.1.2) = fun p ω ↦ id (ω p) := by
      ext p ω; simp [rademacherSymmMatrix_apply, p.2]
    rw [heq, rademacherSymmMeasure_def]
    exact ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  · intro p
    have heval : ∀ ω, rademacherSymmMatrix N ω p.1.1 p.1.2 = ω p := fun ω ↦ by
      simp [rademacherSymmMatrix_apply, p.2]
    have hmp : MeasurePreserving (Function.eval p) (rademacherSymmMeasure N) rademacherMeasure := by
      rw [rademacherSymmMeasure_def]; exact MeasureTheory.measurePreserving_eval _ p
    have hmeas : Measurable (Function.eval p :
        ({q : Fin N × Fin N // q.1 < q.2} → ℝ) → ℝ) := measurable_pi_apply p
    simp_rw [heval]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hint : Integrable (fun x : ℝ ↦ |x| ^ 3)
          ((rademacherSymmMeasure N).map (Function.eval p)) := by
        rw [hmp.map_eq]; exact integrable_rademacherMeasure _
      exact (integrable_map_measure (continuous_abs.pow 3).aestronglyMeasurable
        hmeas.aemeasurable).mp hint
    · have h1 := integral_map hmeas.aemeasurable
        (continuous_id.aestronglyMeasurable :
          AEStronglyMeasurable (fun x : ℝ ↦ x) ((rademacherSymmMeasure N).map (Function.eval p)))
      rw [hmp.map_eq] at h1
      exact h1.symm.trans integral_id_rademacherMeasure
    · have h2 := integral_map hmeas.aemeasurable
        ((continuous_pow 2).aestronglyMeasurable :
          AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2)
            ((rademacherSymmMeasure N).map (Function.eval p)))
      rw [hmp.map_eq, integral_pow_rademacherMeasure 2] at h2
      simpa using h2.symm
    · have h3 := integral_map hmeas.aemeasurable
        ((continuous_abs.pow 3).aestronglyMeasurable :
          AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ 3)
            ((rademacherSymmMeasure N).map (Function.eval p)))
      rw [hmp.map_eq, integral_rademacherMeasure] at h3
      have h3' : ∫ ω, |ω p| ^ 3 ∂rademacherSymmMeasure N =
          (1 / 2 : ℝ) • |(-1 : ℝ)| ^ 3 + (1 / 2 : ℝ) • |(1 : ℝ)| ^ 3 := h3.symm
      rw [h3']; norm_num

private lemma sechSq_mul_sq_le {β : ℝ} (hβ : 0 < β) (h x : ℝ) :
    (Real.cosh (β * x + h))⁻¹ ^ 2 * x ^ 2 ≤ (2 + |h|) ^ 2 / β ^ 2 := by
  set u := β * x + h
  have hcosh_pos : 0 < Real.cosh u := Real.cosh_pos u
  have hcosh_ge : Real.exp |u| / 2 ≤ Real.cosh u := by
    rw [Real.cosh_eq]
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-u)]
    · rw [abs_of_nonpos hu]; linarith [Real.exp_pos u]
  have hterm1 : |u| * (Real.cosh u)⁻¹ ≤ 2 := by
    rw [mul_inv_le_iff₀ hcosh_pos]; linarith [Real.add_one_le_exp |u|]
  have hterm2 : |h| * (Real.cosh u)⁻¹ ≤ |h| := by
    nlinarith [inv_le_one_of_one_le₀ (Real.one_le_cosh u), abs_nonneg h]
  have hβx : β * |x| ≤ |u| + |h| := by
    rw [← abs_of_pos hβ, ← abs_mul, show β * x = u - h by dsimp [u]; ring]
    exact abs_sub u h
  have hcomb : β * |x| * (Real.cosh u)⁻¹ ≤ 2 + |h| := by
    nlinarith [inv_nonneg.mpr hcosh_pos.le]
  have hsq : (β * |x| * (Real.cosh u)⁻¹) ^ 2 ≤ (2 + |h|) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hβ.le (abs_nonneg x)) (inv_nonneg.mpr hcosh_pos.le)]
  rw [le_div_iff₀ (pow_pos hβ 2)]
  have hlhs : (Real.cosh u)⁻¹ ^ 2 * x ^ 2 * β ^ 2 = (β * |x| * (Real.cosh u)⁻¹) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]; ring
  linarith

private lemma tildeTN_cliquePlusIsolatedGraph_le {β : ℝ} (hβ : 0 < β) (h : ℝ)
    {N : ℕ} (hN : 1 ≤ N) (G : Matrix (Fin N) (Fin N) ℝ) (σ : Fin N → Bool) :
    tildeTN (disorderCouplingMatrix (cliquePlusIsolatedGraph N) G) σ β h ≤
      8 * ((2 + |h|) ^ 2 / β ^ 2) / (Nat.sqrt (Nat.sqrt N) : ℝ) := by
  let k := Nat.sqrt N * Nat.sqrt (Nat.sqrt N)
  let t := Nat.sqrt (Nat.sqrt N)
  let M : ℝ := (2 + |h|) ^ 2 / β ^ 2
  let J := disorderCouplingMatrix (cliquePlusIsolatedGraph N) G
  have hM_nonneg : 0 ≤ M := by positivity
  have hs1 : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa using hN)
  have ht1 : 1 ≤ t := Nat.le_sqrt.mpr (by simpa using hs1)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hiso : ∀ i : Fin N, ¬ i.val < k → localField J σ i = 0 := by
    intro i hi
    rw [localField_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnadj : ¬ (cliquePlusIsolatedGraph N).Adj i j := fun hadj ↦ hi hadj.2.1
    have hJ0 : J i j = 0 := by
      dsimp only [J]; rw [disorderCouplingMatrix_apply]
      by_cases hadj : (cliquePlusIsolatedGraph N).Adj i j
      · exact False.elim (hnadj hadj)
      · rw [ite_eq_right hadj, mul_zero]
    rw [hJ0, zero_mul]
  let ind : Fin N → ℝ := fun i ↦ if i.val < k then 1 else 0
  have hpair_le : ∀ i j : Fin N, (1 : ℝ) ≤ ind i + ind j →
      sechSq J σ β h i * sechSq J σ β h j * (localField J σ i - localField J σ j) ^ 2 ≤
        4 * M * (ind i + ind j) := by
    intro i j hind
    have hi1 : sechSq J σ β h i * localField J σ i ^ 2 ≤ M := by
      rw [sechSq_apply]; exact sechSq_mul_sq_le hβ h _
    have hj1 : sechSq J σ β h j * localField J σ j ^ 2 ≤ M := by
      rw [sechSq_apply]; exact sechSq_mul_sq_le hβ h _
    have hsi_le := sechSq_le_one J σ β h i
    have hsj_le := sechSq_le_one J σ β h j
    have hsi_nn := (sechSq_pos J σ β h i).le
    have hsj_nn := (sechSq_pos J σ β h j).le
    have hsq_le : (localField J σ i - localField J σ j) ^ 2 ≤
        2 * localField J σ i ^ 2 + 2 * localField J σ j ^ 2 := by
      nlinarith [sq_nonneg (localField J σ i + localField J σ j)]
    have hmul := mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hsi_nn hsj_nn)
    have hmi_nn := mul_nonneg hsi_nn (sq_nonneg (localField J σ i))
    have hmj_nn := mul_nonneg hsj_nn (sq_nonneg (localField J σ j))
    nlinarith
  have hpt : ∀ i j : Fin N,
      sechSq J σ β h i * sechSq J σ β h j * (localField J σ i - localField J σ j) ^ 2 ≤
        4 * M * (ind i + ind j) := by
    intro i j
    by_cases hi : i.val < k
    · exact hpair_le i j (by dsimp [ind]; split_ifs <;> linarith)
    · by_cases hj : j.val < k
      · exact hpair_le i j (by simp [ind, hi, hj])
      · rw [hiso i hi, hiso j hj]; simp [ind, hi, hj]
  have hsum_ind : (∑ i : Fin N, ind i) = (k : ℝ) := by
    dsimp [ind]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one,
      card_fin_lt N k (cliqueSize_le N)]
  have hdouble : (∑ i : Fin N, ∑ j : Fin N, (4 * M * (ind i + ind j))) =
      8 * M * (N : ℝ) * (k : ℝ) := by
    have hinner : ∀ i : Fin N, (∑ j : Fin N, 4 * M * (ind i + ind j)) =
        4 * M * ((N : ℝ) * ind i + (k : ℝ)) := fun i ↦ by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hsum_ind]
    simp_rw [hinner, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_ind,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have htilde_le : tildeTN J σ β h ≤ 8 * M * ((k : ℝ) / (N : ℝ)) := by
    rw [tildeTN_def, Fintype.card_fin]
    have hsum_le : (∑ i : Fin N, ∑ j : Fin N,
          sechSq J σ β h i * sechSq J σ β h j * (localField J σ i - localField J σ j) ^ 2) ≤
        8 * M * (N : ℝ) * (k : ℝ) := by
      rw [← hdouble]; exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2)
    have hsimp : (1 / (N : ℝ) ^ 2) * (8 * M * (N : ℝ) * (k : ℝ)) =
        8 * M * ((k : ℝ) / (N : ℝ)) := by field_simp [hN_pos.ne']
    linarith
  have hkt_le : (k : ℝ) * (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast cliqueSize_mul_sqrt_sqrt_le N
  have hk_div_le : (k : ℝ) / (N : ℝ) ≤ 1 / (t : ℝ) := by
    rw [div_le_div_iff₀ hN_pos ht_pos]; linarith
  have hfinal : 8 * M * ((k : ℝ) / (N : ℝ)) ≤ 8 * M / (t : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hk_div_le (by positivity : (0 : ℝ) ≤ 8 * M)
    rwa [mul_one_div] at hmul
  exact htilde_le.trans hfinal

/-- Counterexample for Theorem 1.5 (`thm:TN-check`, `main.tex` lines 372–382) as printed without
Assumption `ass:graph` (ii) ($d_{\max} \le C d$): for every $\beta > 0$ and $h \in \mathbb{R}$,
the family `(cliquePlusIsolatedGraph N, rademacherSymmMeasure N, rademacherSymmMatrix N)`
satisfies all printed hypotheses (`IsThirdMomentSymmMatrix` with $B = 1$, $d / \log N \to \infty$,
and $d \to \infty$), yet for every $c_0, c, K > 0$, eventually every realization and every spin
configuration satisfies $\widetilde{T}_N \le c_0$, so the bad-event probability equals $1$ and
cannot be bounded by $K e^{-c N}$. -/
theorem erratum_thm_TN_check_missing_deg_bound_counterexample {β : ℝ} (hβ : 0 < β) (h : ℝ) :
    (∀ N : ℕ, IsThirdMomentSymmMatrix (rademacherSymmMeasure N) (rademacherSymmMatrix N) 1) ∧
    Tendsto (fun N : ℕ ↦ (cliquePlusIsolatedGraph N).averageDegree / Real.log (N : ℝ))
      atTop atTop ∧
    Tendsto (fun N : ℕ ↦ (cliquePlusIsolatedGraph N).averageDegree) atTop atTop ∧
    (∀ c₀ : ℝ, 0 < c₀ → ∀ᶠ N : ℕ in atTop,
      (∀ ω (σ : Fin N → Bool),
        tildeTN (disorderCouplingMatrix (cliquePlusIsolatedGraph N)
          (rademacherSymmMatrix N ω)) σ β h ≤ c₀) ∧
      (rademacherSymmMeasure N).real
        {ω | Finset.univ.inf' Finset.univ_nonempty (fun σ : Fin N → Bool ↦
          tildeTN (disorderCouplingMatrix (cliquePlusIsolatedGraph N)
            (rademacherSymmMatrix N ω)) σ β h) ≤ c₀} = 1) ∧
    (∀ c₀ c K : ℝ, 0 < c₀ → 0 < c → 0 < K →
      ¬ ∀ᶠ N : ℕ in atTop,
        (rademacherSymmMeasure N).real
          {ω | Finset.univ.inf' Finset.univ_nonempty (fun σ : Fin N → Bool ↦
            tildeTN (disorderCouplingMatrix (cliquePlusIsolatedGraph N)
              (rademacherSymmMatrix N ω)) σ β h) ≤ c₀} ≤
          K * Real.exp (-c * (N : ℝ))) := by
  have hev_all : ∀ c₀ : ℝ, 0 < c₀ → ∀ᶠ N : ℕ in atTop,
      (∀ ω (σ : Fin N → Bool),
        tildeTN (disorderCouplingMatrix (cliquePlusIsolatedGraph N)
          (rademacherSymmMatrix N ω)) σ β h ≤ c₀) ∧
      (rademacherSymmMeasure N).real
        {ω | Finset.univ.inf' Finset.univ_nonempty (fun σ : Fin N → Bool ↦
          tildeTN (disorderCouplingMatrix (cliquePlusIsolatedGraph N)
            (rademacherSymmMatrix N ω)) σ β h) ≤ c₀} = 1 := by
    intro c₀ hc₀
    set Bconst : ℝ := 8 * ((2 + |h|) ^ 2 / β ^ 2)
    filter_upwards [eventually_ge_atTop 1,
      tendsto_sqrt_sqrt_atTop.eventually_ge_atTop (Bconst / c₀)] with N hN ht_ge
    have ht_pos : (0 : ℝ) < (Nat.sqrt (Nat.sqrt N) : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one
        (Nat.le_sqrt.mpr (by simpa using Nat.le_sqrt.mpr (by simpa using hN))))
    have hbound : Bconst / (Nat.sqrt (Nat.sqrt N) : ℝ) ≤ c₀ := by
      rw [div_le_iff₀ ht_pos]; linarith [(div_le_iff₀ hc₀).mp ht_ge]
    have hall : ∀ ω (σ : Fin N → Bool),
        tildeTN (disorderCouplingMatrix (cliquePlusIsolatedGraph N)
          (rademacherSymmMatrix N ω)) σ β h ≤ c₀ := fun ω σ ↦
      (tildeTN_cliquePlusIsolatedGraph_le hβ h hN (rademacherSymmMatrix N ω) σ).trans hbound
    refine ⟨hall, ?_⟩
    have hset : {ω | Finset.univ.inf' Finset.univ_nonempty (fun σ : Fin N → Bool ↦
        tildeTN (disorderCouplingMatrix (cliquePlusIsolatedGraph N)
          (rademacherSymmMatrix N ω)) σ β h) ≤ c₀} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (Finset.inf'_le_iff Finset.univ_nonempty).mpr
        ⟨fun _ ↦ true, Finset.mem_univ _, hall ω (fun _ ↦ true)⟩
    rw [hset, probReal_univ]
  refine ⟨isThirdMomentSymmMatrix_rademacherSymmMatrix,
    cliquePlusIsolatedGraph_averageDegree_div_log_tendsto,
    cliquePlusIsolatedGraph_averageDegree_tendsto, hev_all, ?_⟩
  intro c₀ c K hc₀ hc hK hbad
  have hexp_zero : Tendsto (fun N : ℕ ↦ K * Real.exp (-c * (N : ℝ))) atTop (nhds 0) := by
    have hneg : Tendsto (fun N : ℕ ↦ -c * (N : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_natCast_atTop_atTop
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul K
  have hlt1 : ∀ᶠ N : ℕ in atTop, K * Real.exp (-c * (N : ℝ)) < 1 :=
    hexp_zero.eventually (gt_mem_nhds one_pos)
  obtain ⟨N, ⟨_, hprob1⟩, hle, hlt⟩ := ((hev_all c₀ hc₀).and (hbad.and hlt1)).exists
  linarith

end Discrepancy2

/-! ### 3. Theorem `thm:conclu`: Omitted Non-Degenerate Variance Condition on `G` -/

section Discrepancy3

private lemma completeGraph_satisfiesSpinGlassGraphAssumptions :
    SatisfiesSpinGlassGraphAssumptions atTop (fun N : ℕ ↦ (⊤ : SimpleGraph (Fin N))) 1 := by
  rw [satisfiesSpinGlassGraphAssumptions_iff]
  refine ⟨one_pos, ?_, ?_⟩
  · have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ) / 4) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
        (by norm_num : (0 : ℝ) < 4)
    refine tendsto_atTop_mono' atTop ?_ hsqrt
    filter_upwards [eventually_ge_atTop 4] with N hN
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    rw [SimpleGraph.averageDegree_top, Fintype.card_fin]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
    have hlog_le : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      calc Real.log (N : ℝ) = Real.log (Real.sqrt (N : ℝ) ^ 2) := by rw [hsq]
        _ = 2 * Real.log (Real.sqrt (N : ℝ)) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * (Real.sqrt (N : ℝ) - 1) := by linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
        _ ≤ 2 * Real.sqrt (N : ℝ) := by linarith
    have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [div_le_div_iff₀ (by norm_num) hlog_pos]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with N hN i
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    rw [SimpleGraph.averageDegree_top, Fintype.card_fin, one_mul]
    have hdeg : (⊤ : SimpleGraph (Fin N)).degree i = N - 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hset : (⊤ : SimpleGraph (Fin N)).neighborFinset i = Finset.univ.erase i := by
        ext j; simp [ne_comm]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [hdeg, Nat.cast_sub hN, Nat.cast_one]

private lemma isSubgaussianSymmMatrix_zero (N : ℕ) (κ : ℝ≥0) :
    IsSubgaussianSymmMatrix rademacherMeasure
      (fun _ : ℝ ↦ (0 : Matrix (Fin N) (Fin N) ℝ)) κ := by
  rw [isSubgaussianSymmMatrix_iff]
  refine ⟨fun _ ↦ Matrix.isSymm_zero, fun _ _ ↦ rfl, fun _ _ ↦ measurable_const, ?_, ?_⟩
  · have hconst_fn : (fun (p : {p : Fin N × Fin N // p.1 < p.2}) (ω : ℝ) ↦
        (0 : Matrix (Fin N) (Fin N) ℝ) p.1.1 p.1.2) = fun _ _ ↦ (0 : ℝ) := rfl
    rw [hconst_fn, iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases h0 : ∀ p ∈ S, (0 : ℝ) ∈ sets p
    · have hinter : (⋂ p ∈ S, (fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' sets p) = Set.univ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]; exact h0
      have hprod : (∏ p ∈ S, rademacherMeasure ((fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' sets p)) = 1 :=
        Finset.prod_eq_one fun p hp ↦ by
          rw [show ((fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' sets p) = Set.univ by ext ω; simp [h0 p hp],
            measure_univ]
      rw [hinter, measure_univ, hprod]
    · push Not at h0
      obtain ⟨p₀, hp₀, hnot⟩ := h0
      have hp₀_empty : ((fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' sets p₀) = ∅ := by ext ω; simp [hnot]
      have hinter : (⋂ p ∈ S, (fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' sets p) = ∅ :=
        Set.eq_empty_of_subset_empty ((Set.biInter_subset_of_mem hp₀).trans (by rw [hp₀_empty]))
      rw [hinter, measure_empty, Finset.prod_eq_zero hp₀ (by rw [hp₀_empty, measure_empty])]
  · intro p
    have hzero_fn : (fun _ : ℝ ↦ (0 : Matrix (Fin N) (Fin N) ℝ) p.1.1 p.1.2) =
        fun _ : ℝ ↦ (0 : ℝ) := rfl
    rw [hzero_fn]
    exact
      { integrable_exp_mul := fun _ ↦ by simp
        mgf_le := fun t ↦ by
          rw [mgf]
          simp only [mul_zero, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
          exact Real.one_le_exp (by positivity) }

private lemma not_exists_isMPLE_zero {V : Type*} [Fintype V] (σ : V → Bool) :
    ¬ ∃ p : ℝ × ℝ, IsMPLE (0 : Matrix V V ℝ) σ p := by
  rintro ⟨p, hp⟩
  rw [isMPLE_iff] at hp
  have hS : ∀ b h : ℝ, scoreBeta (0 : Matrix V V ℝ) σ b h = 0 := fun _ _ ↦ by simp [scoreBeta_def]
  have hQ_indep : scoreField (0 : Matrix V V ℝ) σ (p.1 + 1) p.2 =
      scoreField (0 : Matrix V V ℝ) σ p.1 p.2 := by simp [scoreField_def]
  have heq := hp.2 (p.1 + 1, p.2) ⟨hS (p.1 + 1) p.2, hQ_indep.trans hp.1.2⟩
  linarith [congrArg Prod.fst heq]

/-- Counterexample for Theorem 1.7 (`thm:conclu`, `main.tex` lines 400–407) as printed without a
lower bound on the disorder variance: on complete graphs `(⊤ : SimpleGraph (Fin N))` with
identically zero disorder matrix $G \equiv 0$ on `(ℝ, rademacherMeasure)`, both Assumption
`ass:graph` (with $C = 1$) and `IsSubgaussianSymmMatrix` (for every $\kappa \in \mathbb{R}_{\ge 0}$)
hold, yet for every $N \ge 1$ and every spin configuration $\sigma$, no MPLE exists, so the MPLE
existence probability equals $0$ identically and cannot tend to $1$. -/
theorem erratum_thm_conclu_zero_disorder_counterexample (β₀ h₀ : ℝ) (κ : ℝ≥0) :
    SatisfiesSpinGlassGraphAssumptions atTop (fun N : ℕ ↦ (⊤ : SimpleGraph (Fin N))) 1 ∧
    (∀ N : ℕ, IsSubgaussianSymmMatrix rademacherMeasure
      (fun _ : ℝ ↦ (0 : Matrix (Fin N) (Fin N) ℝ)) κ) ∧
    (∀ (N : ℕ) (σ : Fin N → Bool),
      ¬ ∃ p : ℝ × ℝ, IsMPLE (disorderCouplingMatrix (⊤ : SimpleGraph (Fin N)) 0) σ p) ∧
    (∀ N : ℕ,
      (spinGlassGibbsMeasure (disorderCouplingMatrix (⊤ : SimpleGraph (Fin N)) 0) β₀ h₀).real
        {σ | ∃ p : ℝ × ℝ,
          IsMPLE (disorderCouplingMatrix (⊤ : SimpleGraph (Fin N)) 0) σ p} = 0) ∧
    ¬ Tendsto
      (fun N : ℕ ↦
        (spinGlassGibbsMeasure (disorderCouplingMatrix (⊤ : SimpleGraph (Fin N)) 0) β₀ h₀).real
          {σ | ∃ p : ℝ × ℝ,
            IsMPLE (disorderCouplingMatrix (⊤ : SimpleGraph (Fin N)) 0) σ p})
      atTop (nhds 1) := by
  have hJ0 : ∀ N : ℕ, disorderCouplingMatrix (⊤ : SimpleGraph (Fin N)) 0 = 0 := fun _ ↦ by
    ext i j; simp [disorderCouplingMatrix_apply]
  have hno : ∀ (N : ℕ) (σ : Fin N → Bool),
      ¬ ∃ p : ℝ × ℝ, IsMPLE (disorderCouplingMatrix (⊤ : SimpleGraph (Fin N)) 0) σ p :=
    fun N σ ↦ by rw [hJ0 N]; exact not_exists_isMPLE_zero σ
  have hprob0 : ∀ N : ℕ,
      (spinGlassGibbsMeasure (disorderCouplingMatrix (⊤ : SimpleGraph (Fin N)) 0) β₀ h₀).real
        {σ | ∃ p : ℝ × ℝ,
          IsMPLE (disorderCouplingMatrix (⊤ : SimpleGraph (Fin N)) 0) σ p} = 0 := fun N ↦ by
    have hempty : {σ : Fin N → Bool | ∃ p : ℝ × ℝ,
        IsMPLE (disorderCouplingMatrix (⊤ : SimpleGraph (Fin N)) 0) σ p} = ∅ :=
      Set.ext fun σ ↦ ⟨fun h ↦ False.elim (hno N σ h), False.elim⟩
    rw [hempty, measureReal_empty]
  refine ⟨completeGraph_satisfiesSpinGlassGraphAssumptions,
    fun N ↦ isSubgaussianSymmMatrix_zero N κ, hno, hprob0, fun htend ↦ ?_⟩
  rw [funext hprob0] at htend
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds htend)

end Discrepancy3

/-! ### 4. Remark 1.6: Continuous-Sphere Normalization Factor -/

section Discrepancy4

/-- Counterexample for the printed continuous-sphere scaling factor
$\gamma = N^{-1/2} \|J^{-1} \mathbf{1}\|_2$ in Remark 1.6 (`main.tex` line 389): on
$V = \mathrm{Fin}\,2$ with the nonsingular symmetric zero-diagonal matrix
$J = \begin{pmatrix} 0 & 2 \\ 2 & 0 \end{pmatrix}$ and $v = J^{-1} \mathbf{1}$,
the printed factor gives $\|\gamma_{\mathrm{printed}} v\|_2^2 = 1/8 \ne 2 = |V|$, whereas the
reciprocal factor $\gamma_{\mathrm{exact}} = \sqrt{2} / \|v\|_2$ satisfies
$\|\gamma_{\mathrm{exact}} v\|_2^2 = 2$ and annihilates `detTildeTN`. -/
theorem erratum_remark_sphere_scaling_counterexample (β h : ℝ) :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 2
    let v : Fin 2 → ℝ := J⁻¹.mulVec fun _ ↦ 1
    let γ_printed : ℝ := (Real.sqrt 2)⁻¹ * Real.sqrt (∑ i : Fin 2, v i ^ 2)
    let γ_exact : ℝ := Real.sqrt 2 / Real.sqrt (∑ i : Fin 2, v i ^ 2)
    IsUnit J.det ∧ J.IsSymm ∧ (∀ i, J i i = 0) ∧
      (∑ i : Fin 2, (γ_printed * v i) ^ 2) = 1 / 8 ∧
      (∑ i : Fin 2, (γ_printed * v i) ^ 2) ≠ (Fintype.card (Fin 2) : ℝ) ∧
      (∑ i : Fin 2, (γ_exact * v i) ^ 2) = (Fintype.card (Fin 2) : ℝ) ∧
      detTildeTN β h (J.mulVec (γ_exact • v)) = 0 := by
  intro J v γ_printed γ_exact
  have hJsymm : J.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  have hJdiag : ∀ i : Fin 2, J i i = 0 := fun i ↦ by simp [J]
  have hdet : J.det = -4 := by
    rw [Matrix.det_fin_two]
    norm_num [J]
  have hJunit : IsUnit J.det := by
    rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hJhalf : J.mulVec (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = fun _ ↦ 1 := by
    ext i; fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv : v = fun _ ↦ (1 / 2 : ℝ) := by
    dsimp [v]
    rw [← hJhalf, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hJunit, Matrix.one_mulVec]
  have hv_sq : (∑ i : Fin 2, v i ^ 2) = 1 / 2 := by rw [hv, Fin.sum_univ_two]; norm_num
  have hγp_sq : γ_printed ^ 2 = 1 / 4 := by
    dsimp [γ_printed]
    rw [hv_sq, mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hγe_sq : γ_exact ^ 2 = 4 := by
    dsimp [γ_exact]
    rw [hv_sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hprinted_norm : (∑ i : Fin 2, (γ_printed * v i) ^ 2) = 1 / 8 := by
    have hfactor : (∑ i : Fin 2, (γ_printed * v i) ^ 2) = γ_printed ^ 2 * ∑ i : Fin 2, v i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfactor, hγp_sq, hv_sq]; norm_num
  have hexact_norm : (∑ i : Fin 2, (γ_exact * v i) ^ 2) = (Fintype.card (Fin 2) : ℝ) := by
    have hfactor : (∑ i : Fin 2, (γ_exact * v i) ^ 2) = γ_exact ^ 2 * ∑ i : Fin 2, v i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfactor, hγe_sq, hv_sq, Fintype.card_fin]; norm_num
  have hdetT : detTildeTN β h (J.mulVec (γ_exact • v)) = 0 := by
    have hJv : J.mulVec v = fun _ ↦ 1 := by
      dsimp [v]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hJunit, Matrix.one_mulVec]
    have hconst : J.mulVec (γ_exact • v) = fun _ ↦ γ_exact := by
      rw [Matrix.mulVec_smul, hJv]; ext i; simp [Pi.smul_apply]
    rw [detTildeTN_def, hconst]; simp
  refine ⟨hJunit, hJsymm, hJdiag, hprinted_norm, ?_, hexact_norm, hdetT⟩
  rw [hprinted_norm, Fintype.card_fin]; norm_num

end Discrepancy4

end Papers.arxiv_2406_10760
