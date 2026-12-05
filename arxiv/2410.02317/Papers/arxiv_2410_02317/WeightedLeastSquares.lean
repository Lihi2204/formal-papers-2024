module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takeru Matsuda, Yuji Nakatsukasa,
   "Polynomial approximation of noisy functions", arXiv:2410.02317,
   https://arxiv.org/abs/2410.02317v2, DOI: https://doi.org/10.1007/s00211-025-01485-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevLobatto
public import PaperLib.Statistics.LinearModel.MallowsCp

import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Weighted Least-Squares Formulation and Mallows' $C_p$ Degree Selection (`NoisyChebtrunc`)

This module formalizes Section 2 of Matsuda and Nakatsukasa, *"Polynomial approximation of noisy
functions"* (`arXiv:2410.02317v2`), establishing the algebraic equivalence between truncated
Chebyshev–Lobatto interpolation (`NoisyChebtrunc`) and weighted discrete least squares on
Chebyshev–Lobatto nodes, specializing generalized Mallows' $C_p$ unbiasedness to the
Chebyshev–Lobatto diagonal weight matrix, simplifying $C_p(\ell)$ and the tail variance estimator
$\hat{\sigma}^2$ to $O(N)$ coefficient-tail formulas, and defining the `NoisyChebtrunc` degree
selector and polynomial approximant.

## Main declarations

* `noisySamples`, `chebyshevWeightMatrix`, `chebyshevInterpPoly`, `noisyChebtruncPoly`,
  `chebyshevSmootherVec`, `weightedLSObj`, `weightedLS_minimizer_eq_truncInterpCoeff`:
  Section 2.1 weighted least-squares equivalence (`lem:equiv`).
* `mallowsCp_general_unbiased`, `mallowsCp_chebyshevWeight_unbiased`, `chebyshevHatMatrix`,
  `chebyshevNoiseVarEst_eq_tail`, `chebyshevMallowsCpMatrixForm_eq_mallowsCp`,
  `chebyshevMallowsCp`, `chebyshevMallowsCpMatrixForm_eq_chebyshevMallowsCp`: Section 2.2
  Mallows' $C_p$ unbiasedness (`lem_Cp`), variance estimate $\hat{\sigma}^2$, and $O(N)$ tail form.
* `noisyChebtruncDegree`, `noisyChebtruncDegree_le`, `noisyChebtruncDegree_spec`,
  `noisyChebtruncAlg`, `noisyChebtruncAlg_mem_degreeLE`: Section 2.3 Algorithm 2.1
  (`NoisyChebtrunc`) degree selection and truncated polynomial output.

## Source correspondence

* `noisy_chebfun_arxiv_v2.tex` Section 2. Note: `\verbatiminput{MallowsCp.m}` (line
  490) is absent from the source archive; Algorithm 2.1 and `\eqref{Cpdefsimple}` are formalized
  from their mathematical definitions.

## Formalization Notes

None.

All results are proved under standard Lean axioms.
-/

public section

open MeasureTheory
open scoped Matrix Polynomial Real

namespace Papers.arxiv_2410_02317

/-! ### Section 2.1: Noisy Sampling, Chebyshev–Lobatto Interpolation, and Weighted Least Squares -/

/-- Noisy function evaluations $y_i = f(x_i) + \epsilon_i$ at the $(N + 1)$ Chebyshev–Lobatto
nodes $x_i = \cos(i\pi / N)$ (`eq:yieval`). -/
noncomputable def noisySamples (N : ℕ) (f : ℝ → ℝ) (ε : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    ℝ :=
  f (Polynomial.Chebyshev.clenshawCurtisNode N i) + ε i

/-- Definitional formula for `noisySamples`. -/
theorem noisySamples_def (N : ℕ) (f : ℝ → ℝ) (ε : Fin (N + 1) → ℝ) :
    noisySamples N f ε = fun i ↦ f (Polynomial.Chebyshev.clenshawCurtisNode N i) + ε i := by
  rfl

/-- Coordinate evaluation of `noisySamples`. -/
@[simp, grind =]
theorem noisySamples_apply (N : ℕ) (f : ℝ → ℝ) (ε : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    noisySamples N f ε i = f (Polynomial.Chebyshev.clenshawCurtisNode N i) + ε i := by
  rfl

/-- The diagonal square-root weight matrix
$D = \mathrm{diag}(1/\sqrt{2}, 1, \dots, 1, 1/\sqrt{2}) \in \mathbb{R}^{(N+1) \times (N+1)}$
(`eq:defD`). -/
noncomputable def chebyshevWeightMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (Polynomial.Chebyshev.chebyshevLobattoWeight N i))

/-- Definitional formula for `chebyshevWeightMatrix`. -/
theorem chebyshevWeightMatrix_def (N : ℕ) :
    chebyshevWeightMatrix N =
      Matrix.diagonal (fun i ↦ Real.sqrt (Polynomial.Chebyshev.chebyshevLobattoWeight N i)) := by
  rfl

/-- Squaring `chebyshevWeightMatrix N` yields the diagonal Chebyshev–Lobatto weight matrix
$D^2 = \mathrm{diag}(w_0, \dots, w_N)$. -/
theorem chebyshevWeightMatrix_sq (N : ℕ) :
    chebyshevWeightMatrix N * chebyshevWeightMatrix N =
      Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N) := by
  rw [chebyshevWeightMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  exact Real.mul_self_sqrt (Polynomial.Chebyshev.chebyshevLobattoWeight_pos N i).le

/-- The degree-$N$ Chebyshev–Lobatto polynomial interpolant
$\tilde{p}_N(x) = \sum_{j=0}^N c_j T_j(x)$ constructed from nodal values `y : Fin (N + 1) → ℝ`. -/
noncomputable def chebyshevInterpPoly (N : ℕ) (y : Fin (N + 1) → ℝ) : ℝ[X] :=
  ∑ j : Fin (N + 1), Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y j •
    Polynomial.Chebyshev.T ℝ (j : ℕ)

/-- Definitional formula for `chebyshevInterpPoly`. -/
theorem chebyshevInterpPoly_def (N : ℕ) (y : Fin (N + 1) → ℝ) :
    chebyshevInterpPoly N y =
      ∑ j : Fin (N + 1), Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y j •
        Polynomial.Chebyshev.T ℝ (j : ℕ) := by
  rfl

/-- `chebyshevInterpPoly N y` has degree at most $N$. -/
theorem chebyshevInterpPoly_mem_degreeLE (N : ℕ) (y : Fin (N + 1) → ℝ) :
    chebyshevInterpPoly N y ∈ Polynomial.degreeLE ℝ N := by
  rw [chebyshevInterpPoly_def]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  rw [Polynomial.mem_degreeLE, Polynomial.Chebyshev.degree_T, Int.natAbs_natCast]
  exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)

/-- For $1 \le N$, `chebyshevInterpPoly N y` interpolates `y` at every Chebyshev–Lobatto node. -/
theorem chebyshevInterpPoly_eval_node {N : ℕ} (hN : 1 ≤ N) (y : Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) :
    (chebyshevInterpPoly N y).eval (Polynomial.Chebyshev.clenshawCurtisNode N i) = y i := by
  rw [chebyshevInterpPoly_def, Polynomial.eval_finsetSum]
  have hmul :
      ∑ j : Fin (N + 1),
          (Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y j •
            Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
            (Polynomial.Chebyshev.clenshawCurtisNode N i) =
        (Polynomial.Chebyshev.chebyshevLobattoVandermonde N N *ᵥ
          Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y) i := by
    simp only [Polynomial.eval_smul, smul_eq_mul, Matrix.mulVec, dotProduct,
      Polynomial.Chebyshev.chebyshevLobattoVandermonde_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul, Polynomial.Chebyshev.chebyshevLobattoVandermonde_mulVec_interpCoeff hN y]

/-- Uniqueness of the degree-$\le N$ Chebyshev–Lobatto interpolant for $1 \le N$. -/
theorem eq_chebyshevInterpPoly_of_eval_node {N : ℕ} (hN : 1 ≤ N) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ N) {y : Fin (N + 1) → ℝ}
    (heval : ∀ i : Fin (N + 1), p.eval (Polynomial.Chebyshev.clenshawCurtisNode N i) = y i) :
    p = chebyshevInterpPoly N y := by
  have hp_lt : p.degree < (Finset.univ : Finset (Fin (N + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.mem_degreeLT.mp ((Polynomial.degreeLT_succ_eq_degreeLE (R := ℝ)).symm ▸ hp)
  have hq_lt :
      (chebyshevInterpPoly N y).degree < (Finset.univ : Finset (Fin (N + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.mem_degreeLT.mp
      ((Polynomial.degreeLT_succ_eq_degreeLE (R := ℝ)).symm ▸
        chebyshevInterpPoly_mem_degreeLE N y)
  have hinj :
      Set.InjOn (Polynomial.Chebyshev.clenshawCurtisNode N)
        (Finset.univ : Finset (Fin (N + 1))) :=
    (Polynomial.Chebyshev.injective_clenshawCurtisNode N).injOn
  have hp_eq :
      p = Lagrange.interpolate Finset.univ (Polynomial.Chebyshev.clenshawCurtisNode N)
        (fun i ↦ p.eval (Polynomial.Chebyshev.clenshawCurtisNode N i)) :=
    Lagrange.eq_interpolate hinj hp_lt
  have hq_eq :
      chebyshevInterpPoly N y =
        Lagrange.interpolate Finset.univ (Polynomial.Chebyshev.clenshawCurtisNode N) y := by
    simpa [chebyshevInterpPoly_eval_node hN y] using
      (Lagrange.eq_interpolate hinj hq_lt :
        chebyshevInterpPoly N y =
          Lagrange.interpolate Finset.univ (Polynomial.Chebyshev.clenshawCurtisNode N)
            (fun i ↦ (chebyshevInterpPoly N y).eval
              (Polynomial.Chebyshev.clenshawCurtisNode N i)))
  have heval_eq :
      Lagrange.interpolate Finset.univ (Polynomial.Chebyshev.clenshawCurtisNode N)
          (fun i ↦ p.eval (Polynomial.Chebyshev.clenshawCurtisNode N i)) =
        Lagrange.interpolate Finset.univ (Polynomial.Chebyshev.clenshawCurtisNode N) y := by
    congr 1; exact funext heval
  exact hp_eq.trans (heval_eq.trans hq_eq.symm)

/-- The degree-$n$ truncated Chebyshev–Lobatto polynomial approximant
$p_n(x) = \sum_{j=0}^n c_j T_j(x)$. -/
noncomputable def noisyChebtruncPoly (N n : ℕ) (y : Fin (N + 1) → ℝ) : ℝ[X] :=
  ∑ j : Fin (n + 1),
    (if hj : j.1 ≤ N then
      Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y ⟨j.1, Nat.lt_succ_of_le hj⟩
    else 0) • Polynomial.Chebyshev.T ℝ (j : ℕ)

/-- Definitional formula for `noisyChebtruncPoly`. -/
theorem noisyChebtruncPoly_def (N n : ℕ) (y : Fin (N + 1) → ℝ) :
    noisyChebtruncPoly N n y =
      ∑ j : Fin (n + 1),
        (if hj : j.1 ≤ N then
          Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y ⟨j.1, Nat.lt_succ_of_le hj⟩
        else 0) • Polynomial.Chebyshev.T ℝ (j : ℕ) := by
  rfl

/-- Simplified finite-sum formula for `noisyChebtruncPoly N n y` when `n ≤ N`. -/
theorem noisyChebtruncPoly_eq_sum_of_le {N n : ℕ} (hn : n ≤ N) (y : Fin (N + 1) → ℝ) :
    noisyChebtruncPoly N n y =
      ∑ j : Fin (n + 1),
        Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y ⟨j.1, by omega⟩ •
          Polynomial.Chebyshev.T ℝ (j : ℕ) := by
  rw [noisyChebtruncPoly_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.1 ≤ N := by omega
  simp only [hj, ↓reduceDIte]

/-- `noisyChebtruncPoly N n y` has degree at most $n$. -/
theorem noisyChebtruncPoly_mem_degreeLE (N n : ℕ) (y : Fin (N + 1) → ℝ) :
    noisyChebtruncPoly N n y ∈ Polynomial.degreeLE ℝ n := by
  rw [noisyChebtruncPoly_def]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  rw [Polynomial.mem_degreeLE, Polynomial.Chebyshev.degree_T, Int.natAbs_natCast]
  exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)

/-- The linear smoother weight vector $s(x) \in \mathbb{R}^{N+1}$ satisfying
$p_n(x) = s(x)^{\mathsf{T}} y$. -/
noncomputable def chebyshevSmootherVec (N n : ℕ) (x : ℝ) : Fin (N + 1) → ℝ :=
  fun i ↦ Polynomial.Chebyshev.chebyshevLobattoWeight N i *
    ∑ j : Fin (n + 1),
      if hj : j.1 ≤ N then
        (1 / Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, Nat.lt_succ_of_le hj⟩) *
          (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
            (Polynomial.Chebyshev.clenshawCurtisNode N i) *
          (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval x
      else 0

/-- Definitional formula for `chebyshevSmootherVec`. -/
theorem chebyshevSmootherVec_def (N n : ℕ) (x : ℝ) :
    chebyshevSmootherVec N n x =
      fun i ↦ Polynomial.Chebyshev.chebyshevLobattoWeight N i *
        ∑ j : Fin (n + 1),
          if hj : j.1 ≤ N then
            (1 / Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, Nat.lt_succ_of_le hj⟩) *
              (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
                (Polynomial.Chebyshev.clenshawCurtisNode N i) *
              (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval x
          else 0 := by
  rfl

/-- Coordinate evaluation of `chebyshevSmootherVec`. -/
@[simp, grind =]
theorem chebyshevSmootherVec_apply (N n : ℕ) (x : ℝ) (i : Fin (N + 1)) :
    chebyshevSmootherVec N n x i =
      Polynomial.Chebyshev.chebyshevLobattoWeight N i *
        ∑ j : Fin (n + 1),
          if hj : j.1 ≤ N then
            (1 / Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, Nat.lt_succ_of_le hj⟩) *
              (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
                (Polynomial.Chebyshev.clenshawCurtisNode N i) *
              (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval x
          else 0 := by
  rfl

/-- For `n ≤ N`, `(noisyChebtruncPoly N n y).eval x = dotProduct (chebyshevSmootherVec N n x) y`. -/
theorem noisyChebtruncPoly_eval_eq_dotProduct {N n : ℕ} (hn : n ≤ N) (y : Fin (N + 1) → ℝ)
    (x : ℝ) :
    (noisyChebtruncPoly N n y).eval x = dotProduct (chebyshevSmootherVec N n x) y := by
  rw [noisyChebtruncPoly_eq_sum_of_le hn, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_smul, smul_eq_mul,
    Polynomial.Chebyshev.chebyshevLobattoInterpCoeff_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [dotProduct, chebyshevSmootherVec_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.1 ≤ N := by omega
  simp only [hj, ↓reduceDIte]
  ring

private lemma exists_chebyshev_expansion_of_mem_degreeLE :
    ∀ (n : ℕ) {p : ℝ[X]}, p ∈ Polynomial.degreeLE ℝ n →
      ∃ a : Fin (n + 1) → ℝ, p = ∑ j : Fin (n + 1), a j • Polynomial.Chebyshev.T ℝ (j : ℕ)
  | 0, p, hp => by
    refine ⟨fun _ ↦ p.coeff 0, ?_⟩
    rw [Fin.sum_univ_one]
    ext k
    rcases k with _ | k
    · simp [Polynomial.Chebyshev.T_zero]
    · have hk : p.coeff (k + 1) = 0 := by
        refine Polynomial.coeff_eq_zero_of_degree_lt ?_
        have hdeg : p.degree ≤ 0 := by simpa [Polynomial.mem_degreeLE] using hp
        exact lt_of_le_of_lt hdeg (WithBot.coe_lt_coe.mpr (Nat.succ_pos k))
      simp [Polynomial.Chebyshev.T_zero, hk, Polynomial.coeff_one]
  | n + 1, p, hp => by
    let Tn1 := Polynomial.Chebyshev.T ℝ (n + 1)
    have hTn1_deg : Tn1.natDegree = n + 1 := Polynomial.Chebyshev.natDegree_T ℝ (n + 1)
    have hTn1_lc : Tn1.leadingCoeff ≠ 0 := by
      rw [Polynomial.leadingCoeff_ne_zero]
      intro h0
      have hdeg : Tn1.degree = ((n + 1 : ℤ).natAbs : WithBot ℕ) :=
        Polynomial.Chebyshev.degree_T ℝ (n + 1)
      rw [h0, Polynomial.degree_zero] at hdeg
      exact absurd hdeg (by simp)
    let cTop : ℝ := p.coeff (n + 1) / Tn1.leadingCoeff
    let q : ℝ[X] := p - cTop • Tn1
    have hq_mem : q ∈ Polynomial.degreeLE ℝ n := by
      rw [Polynomial.mem_degreeLE] at hp ⊢
      refine (Polynomial.degree_le_iff_coeff_zero q n).mpr fun m hm ↦ ?_
      have hm_ge : n + 1 ≤ m := Nat.succ_le_of_lt (WithBot.coe_lt_coe.mp hm)
      rcases eq_or_lt_of_le hm_ge with rfl | hm_gt
      · simp only [q, cTop, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        have hlc : Tn1.coeff (n + 1) = Tn1.leadingCoeff := by
          rw [← hTn1_deg, Polynomial.coeff_natDegree]
        rw [hlc, div_mul_cancel₀ _ hTn1_lc, sub_self]
      · have hp_m : p.coeff m = 0 :=
          Polynomial.coeff_eq_zero_of_degree_lt
            (lt_of_le_of_lt hp (WithBot.coe_lt_coe.mpr hm_gt))
        have hT_m : Tn1.coeff m = 0 := by
          refine Polynomial.coeff_eq_zero_of_degree_lt ?_
          have hdeg : Tn1.degree = (n + 1 : ℕ) := by
            rw [Polynomial.Chebyshev.degree_T]
            norm_cast
          rw [hdeg]
          exact WithBot.coe_lt_coe.mpr hm_gt
        simp [q, hp_m, hT_m]
    obtain ⟨a', hq_eq⟩ := exists_chebyshev_expansion_of_mem_degreeLE n hq_mem
    refine ⟨Fin.lastCases cTop a', ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Fin.val_castSucc, Fin.val_last]
    rw [← hq_eq]
    dsimp [q, Tn1]
    abel

/-- Polynomial reproduction of `chebyshevSmootherVec N n x` on `Polynomial.degreeLE ℝ n` for
$1 \le N$ and $n \le N$. -/
theorem chebyshevSmootherVec_dotProduct_poly {N n : ℕ} (hN : 1 ≤ N) (hn : n ≤ N) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ n) (x : ℝ) :
    dotProduct (chebyshevSmootherVec N n x)
      (fun i ↦ p.eval (Polynomial.Chebyshev.clenshawCurtisNode N i)) = p.eval x := by
  obtain ⟨a, hp_eq⟩ := exists_chebyshev_expansion_of_mem_degreeLE n hp
  let y : Fin (N + 1) → ℝ := fun i ↦ p.eval (Polynomial.Chebyshev.clenshawCurtisNode N i)
  let c : Fin (N + 1) → ℝ := fun j ↦ if hj : j.1 < n + 1 then a ⟨j.1, hj⟩ else 0
  have hVc : Polynomial.Chebyshev.chebyshevLobattoVandermonde N N *ᵥ c = y := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Polynomial.Chebyshev.chebyshevLobattoVandermonde_apply,
      y]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (N + 1) ↦ j.1 < n + 1)]
    have htail :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ ¬ j.1 < n + 1),
          (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
            (Polynomial.Chebyshev.clenshawCurtisNode N i) * c j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        dsimp [c]; rw [dite_eq_right (Finset.mem_filter.mp hj).2, mul_zero]
    rw [htail, add_zero, hp_eq, Polynomial.eval_finsetSum]
    refine Finset.sum_bij (fun (j : Fin (N + 1)) hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ :
        Fin (n + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun z : Fin (n + 1) ↦ z.1) h))
      (fun (j : Fin (n + 1)) _ ↦ ⟨⟨j.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
      fun j hj ↦ ?_
    dsimp [c]
    rw [dite_eq_left (Finset.mem_filter.mp hj).2, Polynomial.eval_smul, smul_eq_mul, mul_comm]
  have hc_eq : Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y = c :=
    (Polynomial.Chebyshev.eq_chebyshevLobattoInterpCoeff_of_mulVec_eq hN hVc).symm
  rw [← noisyChebtruncPoly_eval_eq_dotProduct hn y x, noisyChebtruncPoly_eq_sum_of_le hn, hp_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hc_eq]
  simp only [c, j.isLt, ↓reduceDIte]

/-- The weighted discrete Chebyshev–Lobatto least-squares objective
$\sum_{i=0}^N w_i ((V_{N, n} u)_i - y_i)^2 = \|D(T_n u - y)\|_2^2$ (`eq:DTc-f`). -/
noncomputable def weightedLSObj (N n : ℕ) (y : Fin (N + 1) → ℝ) (u : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin (N + 1), Polynomial.Chebyshev.chebyshevLobattoWeight N i *
    ((Polynomial.Chebyshev.chebyshevLobattoVandermonde N n *ᵥ u) i - y i) ^ 2

/-- Definitional formula for `weightedLSObj`. -/
theorem weightedLSObj_def (N n : ℕ) (y : Fin (N + 1) → ℝ) (u : Fin (n + 1) → ℝ) :
    weightedLSObj N n y u =
      ∑ i : Fin (N + 1), Polynomial.Chebyshev.chebyshevLobattoWeight N i *
        ((Polynomial.Chebyshev.chebyshevLobattoVandermonde N n *ᵥ u) i - y i) ^ 2 := by
  rfl

/-- Matrix-norm identity `weightedLSObj N n y u = ‖WithLp.toLp 2 (D *ᵥ (V *ᵥ u - y))‖ ^ 2`. -/
theorem weightedLSObj_eq_norm_sq (N n : ℕ) (y : Fin (N + 1) → ℝ) (u : Fin (n + 1) → ℝ) :
    weightedLSObj N n y u =
      ‖WithLp.toLp 2 (chebyshevWeightMatrix N *ᵥ
        (Polynomial.Chebyshev.chebyshevLobattoVandermonde N n *ᵥ u - y))‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, weightedLSObj_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [chebyshevWeightMatrix_def, Matrix.mulVec_diagonal, Pi.sub_apply,
    Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (Polynomial.Chebyshev.chebyshevLobattoWeight_pos N i).le]

/-- **Lemma 2.1 (`lem:equiv`)**: For $1 \le N$ and $n \le N$, the leading $(n + 1)$
Chebyshev–Lobatto interpolation coefficients $u^*_j = c_j$ ($0 \le j \le n$) uniquely minimize
`weightedLSObj N n y` and solve the weighted normal equations
$(V_{N,n}^{\mathsf{T}} W V_{N,n}) u^* = V_{N,n}^{\mathsf{T}} W y$. -/
theorem weightedLS_minimizer_eq_truncInterpCoeff {N n : ℕ} (hN : 1 ≤ N) (hn : n ≤ N)
    (y : Fin (N + 1) → ℝ) :
    let uStar : Fin (n + 1) → ℝ :=
      fun j ↦ Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y ⟨j.1, by omega⟩
    (∀ u : Fin (n + 1) → ℝ, weightedLSObj N n y uStar ≤ weightedLSObj N n y u) ∧
    (∀ u : Fin (n + 1) → ℝ, weightedLSObj N n y u = weightedLSObj N n y uStar → u = uStar) ∧
    ((Polynomial.Chebyshev.chebyshevLobattoVandermonde N n)ᵀ *
        Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N) *
        Polynomial.Chebyshev.chebyshevLobattoVandermonde N n) *ᵥ uStar =
      (Polynomial.Chebyshev.chebyshevLobattoVandermonde N n)ᵀ *ᵥ
        (Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N) *ᵥ y) := by
  intro uStar
  refine ⟨?_, ?_, ?_⟩
  · intro u
    have hpyth := Polynomial.Chebyshev.weightedLS_chebyshevLobatto_sub_eq hN hn y u
    change weightedLSObj N n y u = weightedLSObj N n y uStar +
      ∑ j : Fin (n + 1), Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, by omega⟩ *
        (u j - uStar j) ^ 2 at hpyth
    have hnonneg :
        0 ≤ ∑ j : Fin (n + 1),
          Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, by omega⟩ *
            (u j - uStar j) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (Polynomial.Chebyshev.chebyshevLobattoNormFactor_pos hN ⟨j.1, by omega⟩).le
        (sq_nonneg _)
    linarith
  · intro u heq
    have hpyth := Polynomial.Chebyshev.weightedLS_chebyshevLobatto_sub_eq hN hn y u
    change weightedLSObj N n y u = weightedLSObj N n y uStar +
      ∑ j : Fin (n + 1), Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, by omega⟩ *
        (u j - uStar j) ^ 2 at hpyth
    have hsum0 :
        ∑ j : Fin (n + 1),
          Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, by omega⟩ *
            (u j - uStar j) ^ 2 = 0 := by
      linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg
      (Polynomial.Chebyshev.chebyshevLobattoNormFactor_pos hN ⟨j.1, by omega⟩).le
      (sq_nonneg _)] at hsum0
    ext j
    have hj := hsum0 j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hj with hc0 | hsq0
    · exact absurd hc0 (Polynomial.Chebyshev.chebyshevLobattoNormFactor_pos hN ⟨j.1, by omega⟩).ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · rw [← Polynomial.Chebyshev.chebyshevLobattoVandermonde_mulVec_interpCoeff hN y]
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Polynomial.Chebyshev.chebyshevLobattoVandermonde_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hcol :
        ∑ k : Fin (N + 1),
            (∑ i : Fin (N + 1),
              (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
                (Polynomial.Chebyshev.clenshawCurtisNode N i) *
              Polynomial.Chebyshev.chebyshevLobattoWeight N i *
              (Polynomial.Chebyshev.T ℝ (k : ℕ)).eval
                (Polynomial.Chebyshev.clenshawCurtisNode N i)) *
            Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y k =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ k.1 < n + 1),
            (∑ i : Fin (N + 1),
              (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
                (Polynomial.Chebyshev.clenshawCurtisNode N i) *
              Polynomial.Chebyshev.chebyshevLobattoWeight N i *
              (Polynomial.Chebyshev.T ℝ (k : ℕ)).eval
                (Polynomial.Chebyshev.clenshawCurtisNode N i)) *
            Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y k := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (N + 1) ↦ k.1 < n + 1)]
      suffices hzero :
          ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ ¬ k.1 < n + 1),
            (∑ i : Fin (N + 1),
              (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
                (Polynomial.Chebyshev.clenshawCurtisNode N i) *
              Polynomial.Chebyshev.chebyshevLobattoWeight N i *
              (Polynomial.Chebyshev.T ℝ (k : ℕ)).eval
                (Polynomial.Chebyshev.clenshawCurtisNode N i)) *
            Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y k = 0 by
        rw [hzero, add_zero]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_ge : n + 1 ≤ k.1 := Nat.not_lt.mp (Finset.mem_filter.mp hk).2
      let j' : Fin (N + 1) := ⟨j.1, by omega⟩
      have hne : j' ≠ k := fun h ↦ by
        have := congrArg (fun z : Fin (N + 1) ↦ z.1) h
        dsimp [j'] at this
        omega
      have horth :
          ∑ i : Fin (N + 1),
            (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
              (Polynomial.Chebyshev.clenshawCurtisNode N i) *
            Polynomial.Chebyshev.chebyshevLobattoWeight N i *
            (Polynomial.Chebyshev.T ℝ (k : ℕ)).eval
              (Polynomial.Chebyshev.clenshawCurtisNode N i) = 0 := by
        have hs := Polynomial.Chebyshev.sum_chebyshevLobattoWeight_mul_eval_T hN j' k
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hs
        convert hs using 2 with i _
        dsimp [j']
        ring
      rw [horth, zero_mul]
    have hlhs :
        ∑ i : Fin (N + 1),
            ∑ k : Fin (n + 1),
              (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
                (Polynomial.Chebyshev.clenshawCurtisNode N i) *
              Polynomial.Chebyshev.chebyshevLobattoWeight N i *
              (Polynomial.Chebyshev.T ℝ (k : ℕ)).eval
                (Polynomial.Chebyshev.clenshawCurtisNode N i) *
              uStar k =
          ∑ k : Fin (n + 1),
            (∑ i : Fin (N + 1),
              (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
                (Polynomial.Chebyshev.clenshawCurtisNode N i) *
              Polynomial.Chebyshev.chebyshevLobattoWeight N i *
              (Polynomial.Chebyshev.T ℝ (k : ℕ)).eval
                (Polynomial.Chebyshev.clenshawCurtisNode N i)) *
            uStar k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
    have hbij :
        ∑ k : Fin (n + 1),
            (∑ i : Fin (N + 1),
              (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
                (Polynomial.Chebyshev.clenshawCurtisNode N i) *
              Polynomial.Chebyshev.chebyshevLobattoWeight N i *
              (Polynomial.Chebyshev.T ℝ (k : ℕ)).eval
                (Polynomial.Chebyshev.clenshawCurtisNode N i)) *
            uStar k =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ k.1 < n + 1),
            (∑ i : Fin (N + 1),
              (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
                (Polynomial.Chebyshev.clenshawCurtisNode N i) *
              Polynomial.Chebyshev.chebyshevLobattoWeight N i *
              (Polynomial.Chebyshev.T ℝ (k : ℕ)).eval
                (Polynomial.Chebyshev.clenshawCurtisNode N i)) *
            Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y k :=
      Finset.sum_bij (fun (k : Fin (n + 1)) _ ↦ (⟨k.1, by omega⟩ : Fin (N + 1)))
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun z : Fin (N + 1) ↦ z.1) h))
        (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        fun k _ ↦ rfl
    have hrhs_eq :
        ∑ i : Fin (N + 1),
            (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
              (Polynomial.Chebyshev.clenshawCurtisNode N i) *
            ∑ k : Fin (N + 1),
              (if i = k then Polynomial.Chebyshev.chebyshevLobattoWeight N i else 0) *
                ∑ m : Fin (N + 1),
                  (Polynomial.Chebyshev.T ℝ (m : ℕ)).eval
                    (Polynomial.Chebyshev.clenshawCurtisNode N k) *
                  Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y m =
          ∑ k : Fin (N + 1),
            (∑ i : Fin (N + 1),
              (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
                (Polynomial.Chebyshev.clenshawCurtisNode N i) *
              Polynomial.Chebyshev.chebyshevLobattoWeight N i *
              (Polynomial.Chebyshev.T ℝ (k : ℕ)).eval
                (Polynomial.Chebyshev.clenshawCurtisNode N i)) *
            Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y k := by
      have h1 :
          ∑ i : Fin (N + 1),
              (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
                (Polynomial.Chebyshev.clenshawCurtisNode N i) *
              ∑ k : Fin (N + 1),
                (if i = k then Polynomial.Chebyshev.chebyshevLobattoWeight N i else 0) *
                  ∑ m : Fin (N + 1),
                    (Polynomial.Chebyshev.T ℝ (m : ℕ)).eval
                      (Polynomial.Chebyshev.clenshawCurtisNode N k) *
                    Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y m =
            ∑ i : Fin (N + 1),
              ∑ m : Fin (N + 1),
                (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
                  (Polynomial.Chebyshev.clenshawCurtisNode N i) *
                Polynomial.Chebyshev.chebyshevLobattoWeight N i *
                (Polynomial.Chebyshev.T ℝ (m : ℕ)).eval
                  (Polynomial.Chebyshev.clenshawCurtisNode N i) *
                Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y m := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
    exact hlhs.trans (hbij.trans (hcol.symm.trans hrhs_eq.symm))

/-! ### Section 2.2: Generalized Mallows' $C_p$ and $O(N)$ Tail Simplification -/

/-- **Lemma 2.2 (`lem_Cp`)**: Unbiasedness of generalized Mallows' $C_p$ on `Fin m → ℝ` for any
linear estimator `B *ᵥ Y` and positive-definite weight matrix `M : Matrix (Fin m) (Fin m) ℝ`. -/
theorem mallowsCp_general_unbiased {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {Y Y_tilde : Ω → Fin m → ℝ} {μ : Fin m → ℝ}
    {sigmaSq : ℝ} {sigmaSqHat : Ω → ℝ} (hY : ProbabilityTheory.HasIsotropicCov Y μ sigmaSq P)
    (hY_tilde : ProbabilityTheory.HasIsotropicCov Y_tilde μ sigmaSq P)
    (hindep : ProbabilityTheory.IndepFun Y Y_tilde P)
    (hsigma_int : MeasureTheory.Integrable sigmaSqHat P)
    (hsigma_eq : ∫ ω, sigmaSqHat ω ∂P = sigmaSq) {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) (B : Matrix (Fin m) (Fin m) ℝ) :
    MeasureTheory.Integrable (fun ω ↦ ProbabilityTheory.mallowsCp M B (sigmaSqHat ω) (Y ω)) P ∧
      MeasureTheory.Integrable
        (fun ω ↦ ProbabilityTheory.quadLoss M (Y_tilde ω - B *ᵥ Y ω)) P ∧
      ∫ ω, ProbabilityTheory.mallowsCp M B (sigmaSqHat ω) (Y ω) ∂P =
        ∫ ω, ProbabilityTheory.quadLoss M (Y_tilde ω - B *ᵥ Y ω) ∂P ∧
      ∫ ω, (ProbabilityTheory.quadLoss M (B *ᵥ Y ω - Y ω) +
        2 * sigmaSqHat ω * Matrix.trace (M * B)) ∂P =
        ∫ ω, ProbabilityTheory.quadLoss M (Y_tilde ω - B *ᵥ Y ω) ∂P ∧
      0 ≤ ∫ ω, ProbabilityTheory.mallowsCp M B (sigmaSqHat ω) (Y ω) ∂P :=
  ProbabilityTheory.mallowsCp_unbiased_of_posDef hY hY_tilde hindep hsigma_int hsigma_eq hM B

/-- Specialization of Lemma 2.2 (`lem_Cp`) to the positive-definite diagonal Chebyshev–Lobatto
weight matrix $M = \mathrm{diag}(w_0, \dots, w_N) = D^2$. -/
theorem mallowsCp_chebyshevWeight_unbiased {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {Y Y_tilde : Ω → Fin (N + 1) → ℝ} {μ : Fin (N + 1) → ℝ}
    {sigmaSq : ℝ} {sigmaSqHat : Ω → ℝ} (hY : ProbabilityTheory.HasIsotropicCov Y μ sigmaSq P)
    (hY_tilde : ProbabilityTheory.HasIsotropicCov Y_tilde μ sigmaSq P)
    (hindep : ProbabilityTheory.IndepFun Y Y_tilde P)
    (hsigma_int : MeasureTheory.Integrable sigmaSqHat P)
    (hsigma_eq : ∫ ω, sigmaSqHat ω ∂P = sigmaSq)
    (B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    let M := Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N)
    MeasureTheory.Integrable (fun ω ↦ ProbabilityTheory.mallowsCp M B (sigmaSqHat ω) (Y ω)) P ∧
      MeasureTheory.Integrable
        (fun ω ↦ ProbabilityTheory.quadLoss M (Y_tilde ω - B *ᵥ Y ω)) P ∧
      ∫ ω, ProbabilityTheory.mallowsCp M B (sigmaSqHat ω) (Y ω) ∂P =
        ∫ ω, ProbabilityTheory.quadLoss M (Y_tilde ω - B *ᵥ Y ω) ∂P ∧
      ∫ ω, (ProbabilityTheory.quadLoss M (B *ᵥ Y ω - Y ω) +
        2 * sigmaSqHat ω * Matrix.trace (M * B)) ∂P =
        ∫ ω, ProbabilityTheory.quadLoss M (Y_tilde ω - B *ᵥ Y ω) ∂P ∧
      0 ≤ ∫ ω, ProbabilityTheory.mallowsCp M B (sigmaSqHat ω) (Y ω) ∂P := by
  have hM : (Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N)).PosDef := by
    refine ⟨Matrix.isSymm_diagonal _, fun x hx ↦ ?_⟩
    simp only [star_trivial]
    have hsup : x.support.Nonempty := Finsupp.support_nonempty_iff.mpr hx
    have hsum :
        x.sum (fun i xi ↦ x.sum fun j xj ↦
          xi * Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N) i j * xj) =
          x.sum fun i xi ↦ Polynomial.Chebyshev.chebyshevLobattoWeight N i * (xi * xi) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only
      rw [Finsupp.sum_eq_single i
        (fun j _ hij ↦ by simp [hij.symm])
        (fun _ ↦ by simp)]
      simp
      ring
    rw [hsum]
    refine Finset.sum_pos (fun i hi ↦ ?_) hsup
    have hi0 : x i ≠ 0 := Finsupp.mem_support_iff.mp hi
    exact mul_pos (Polynomial.Chebyshev.chebyshevLobattoWeight_pos N i) (mul_self_pos.mpr hi0)
  exact mallowsCp_general_unbiased hY hY_tilde hindep hsigma_int hsigma_eq hM B

/-- The weighted least-squares projection (hat) matrix
$B_\ell = V_{N,\ell}\mathrm{diag}(N^{-1}, (N/2)^{-1}, \dots, (N/2)^{-1})V_{N,\ell}^{\mathsf{T}}W$.
-/
noncomputable def chebyshevHatMatrix (N l : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  let V := Polynomial.Chebyshev.chebyshevLobattoVandermonde N l
  let W := Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N)
  let Ginv := Matrix.diagonal (fun j : Fin (l + 1) ↦
    if j = 0 then (N : ℝ)⁻¹ else ((N : ℝ) / 2)⁻¹)
  V * Ginv * Vᵀ * W

/-- Definitional formula for `chebyshevHatMatrix`. -/
theorem chebyshevHatMatrix_def (N l : ℕ) :
    chebyshevHatMatrix N l =
      let V := Polynomial.Chebyshev.chebyshevLobattoVandermonde N l
      let W := Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N)
      let Ginv := Matrix.diagonal (fun j : Fin (l + 1) ↦
        if j = 0 then (N : ℝ)⁻¹ else ((N : ℝ) / 2)⁻¹)
      V * Ginv * Vᵀ * W := by
  rfl

/-- For $1 \le N$ and $l < N$, `Ginv` is the two-sided inverse of $V_{N,l}^{\mathsf{T}} W V_{N,l}$
and `chebyshevHatMatrix N l = V * (Vᵀ * W * V)⁻¹ * Vᵀ * W`. -/
theorem chebyshevHatMatrix_gram_inv {N l : ℕ} (hN : 1 ≤ N) (hl : l < N) :
    let V := Polynomial.Chebyshev.chebyshevLobattoVandermonde N l
    let W := Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N)
    let Ginv := Matrix.diagonal (fun j : Fin (l + 1) ↦
      if j = 0 then (N : ℝ)⁻¹ else ((N : ℝ) / 2)⁻¹)
    (Vᵀ * W * V) * Ginv = 1 ∧ Ginv * (Vᵀ * W * V) = 1 ∧
      (Vᵀ * W * V)⁻¹ = Ginv ∧ chebyshevHatMatrix N l = V * (Vᵀ * W * V)⁻¹ * Vᵀ * W := by
  intro V W Ginv
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2R : (N : ℝ) / 2 ≠ 0 := div_ne_zero hNR two_ne_zero
  have hgram : Vᵀ * W * V =
      Matrix.diagonal (fun j : Fin (l + 1) ↦ if j = 0 then (N : ℝ) else (N : ℝ) / 2) :=
    Polynomial.Chebyshev.chebyshevLobattoVandermonde_trunc_transpose_mul_diagonal_mul_self hN hl
  have hright : (Vᵀ * W * V) * Ginv = 1 := by
    rw [hgram]; dsimp [Ginv]; rw [Matrix.diagonal_mul_diagonal]
    ext j k; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hjk : j = k
    · subst hjk
      by_cases hj0 : j = 0
      · simp [hj0, hNR]
      · simp only [hj0, ↓reduceIte]; field_simp [hNR]
    · simp [hjk]
  have hleft : Ginv * (Vᵀ * W * V) = 1 := by
    rw [hgram]; dsimp [Ginv]; rw [Matrix.diagonal_mul_diagonal]
    ext j k; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hjk : j = k
    · subst hjk
      by_cases hj0 : j = 0
      · simp [hj0, hNR]
      · simp only [hj0, ↓reduceIte]; field_simp [hNR]
    · simp [hjk]
  have hinv : (Vᵀ * W * V)⁻¹ = Ginv := Matrix.inv_eq_right_inv hright
  exact ⟨hright, hleft, hinv, by rw [chebyshevHatMatrix_def, hinv]⟩

/-- For $1 \le N$ and $l < N$, `chebyshevHatMatrix N l *ᵥ y = V_{N,l} *ᵥ uStar`. -/
theorem chebyshevHatMatrix_mulVec {N l : ℕ} (hN : 1 ≤ N) (hl : l < N) (y : Fin (N + 1) → ℝ) :
    chebyshevHatMatrix N l *ᵥ y =
      Polynomial.Chebyshev.chebyshevLobattoVandermonde N l *ᵥ
        (fun j : Fin (l + 1) ↦
          Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y ⟨j.1, by omega⟩) := by
  rw [chebyshevHatMatrix_def]
  dsimp only
  simp only [← Matrix.mulVec_mulVec]
  congr 1
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Polynomial.Chebyshev.chebyshevLobattoVandermonde_apply, Matrix.diagonal_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Polynomial.Chebyshev.chebyshevLobattoInterpCoeff_apply]
  have hj_last : (⟨j.1, by omega⟩ : Fin (N + 1)) ≠ Fin.last N := fun h ↦ by
    have := congrArg (fun z : Fin (N + 1) ↦ z.1) h
    simp [Fin.last] at this
    omega
  have hj0_iff : j = 0 ↔ (⟨j.1, by omega⟩ : Fin (N + 1)) = 0 :=
    ⟨fun h ↦ by subst h; rfl, fun h ↦ Fin.ext (congrArg (fun z : Fin (N + 1) ↦ z.1) h)⟩
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2R : (N : ℝ) / 2 ≠ 0 := div_ne_zero hNR two_ne_zero
  have hsum_eq :
      (∑ i : Fin (N + 1),
        (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
          (Polynomial.Chebyshev.clenshawCurtisNode N i) *
        (Polynomial.Chebyshev.chebyshevLobattoWeight N i * y i)) =
      ∑ i : Fin (N + 1),
        Polynomial.Chebyshev.chebyshevLobattoWeight N i *
          (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
            (Polynomial.Chebyshev.clenshawCurtisNode N i) * y i :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_eq]
  by_cases hj0 : j = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj0 h,
      Polynomial.Chebyshev.chebyshevLobattoNormFactor_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl (hj0_iff.mp hj0)) h]
    field_simp [hNR]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0,
      Polynomial.Chebyshev.chebyshevLobattoNormFactor_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨fun h0 ↦ hj0 (hj0_iff.mpr h0), hj_last⟩)]
    field_simp [hN2R]

private noncomputable def truncInterpCoeff (N l : ℕ) (y : Fin (N + 1) → ℝ) :
    Fin (l + 1) → ℝ :=
  fun j ↦ if hj : j.1 ≤ N then
    Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y ⟨j.1, Nat.lt_succ_of_le hj⟩
  else 0

private lemma weightedLSObj_truncInterpCoeff_eq_tail {N l : ℕ} (hN : 1 ≤ N) (hl : l < N)
    (y : Fin (N + 1) → ℝ) :
    weightedLSObj N l y (truncInterpCoeff N l y) =
      ((N : ℝ) / 2) *
        ((∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ l + 1 ≤ j.1),
          (Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y j) ^ 2) +
          (Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y (Fin.last N)) ^ 2) := by
  let V := Polynomial.Chebyshev.chebyshevLobattoVandermonde N N
  let W := Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N)
  let c := Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y
  let extU : Fin (N + 1) → ℝ := fun j ↦ if j.1 < l + 1 then c j else 0
  have hext_mul :
      Polynomial.Chebyshev.chebyshevLobattoVandermonde N l *ᵥ truncInterpCoeff N l y =
        V *ᵥ extU := by
    ext i
    simp only [Matrix.mulVec, dotProduct,
      Polynomial.Chebyshev.chebyshevLobattoVandermonde_apply, V]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (N + 1) ↦ j.1 < l + 1)]
    have htail :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ ¬ j.1 < l + 1),
          (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
            (Polynomial.Chebyshev.clenshawCurtisNode N i) * extU j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        dsimp [extU]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hj).2, mul_zero]
    rw [htail, add_zero]
    refine Finset.sum_bij (fun (j : Fin (l + 1)) _ ↦ (⟨j.1, by omega⟩ : Fin (N + 1)))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun z : Fin (N + 1) ↦ z.1) h))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun j _ ↦ ?_
    have hj : j.1 ≤ N := by omega
    simp only [truncInterpCoeff, extU, hj, j.isLt, ↓reduceDIte, ↓reduceIte]
    rfl
  have hdiff :
      Polynomial.Chebyshev.chebyshevLobattoVandermonde N l *ᵥ truncInterpCoeff N l y - y =
        V *ᵥ (extU - c) := by
    rw [hext_mul, Matrix.mulVec_sub,
      Polynomial.Chebyshev.chebyshevLobattoVandermonde_mulVec_interpCoeff hN y]
  have hparseval :
      ∑ i : Fin (N + 1), Polynomial.Chebyshev.chebyshevLobattoWeight N i *
          ((V *ᵥ (extU - c)) i) ^ 2 =
        ∑ j : Fin (N + 1), Polynomial.Chebyshev.chebyshevLobattoNormFactor N j *
          (extU j - c j) ^ 2 := by
    have hmat : (extU - c) ⬝ᵥ ((Vᵀ * W * V) *ᵥ (extU - c)) =
        (extU - c) ⬝ᵥ (Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoNormFactor N) *ᵥ
          (extU - c)) := by
      rw [Polynomial.Chebyshev.chebyshevLobattoVandermonde_transpose_mul_diagonal_mul_self hN]
    have hlhs : (extU - c) ⬝ᵥ ((Vᵀ * W * V) *ᵥ (extU - c)) =
        ∑ i : Fin (N + 1), Polynomial.Chebyshev.chebyshevLobattoWeight N i *
          ((V *ᵥ (extU - c)) i) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec (extU - c) Vᵀ (W *ᵥ (V *ᵥ (extU - c))), Matrix.vecMul_transpose]
      simp only [W, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrhs : (extU - c) ⬝ᵥ
        (Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoNormFactor N) *ᵥ (extU - c)) =
        ∑ j : Fin (N + 1), Polynomial.Chebyshev.chebyshevLobattoNormFactor N j *
          (extU j - c j) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.sub_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hlhs, ← hrhs, hmat]
  rw [weightedLSObj_def]
  simp_rw [show ∀ i,
      (Polynomial.Chebyshev.chebyshevLobattoVandermonde N l *ᵥ truncInterpCoeff N l y) i - y i =
        (V *ᵥ (extU - c)) i from fun i ↦ congrFun hdiff i]
  rw [hparseval,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (N + 1) ↦ j.1 < l + 1)]
  have hhead0 :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ j.1 < l + 1),
        Polynomial.Chebyshev.chebyshevLobattoNormFactor N j * (extU j - c j) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      dsimp [extU]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hj).2 h]; ring
  rw [hhead0, zero_add]
  have hfilt_eq :
      Finset.univ.filter (fun j : Fin (N + 1) ↦ ¬ j.1 < l + 1) =
        Finset.univ.filter (fun j : Fin (N + 1) ↦ l + 1 ≤ j.1) := by
    ext j; simp
  rw [hfilt_eq]
  set S := Finset.univ.filter (fun j : Fin (N + 1) ↦ l + 1 ≤ j.1)
  have hlast_mem : Fin.last N ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩
  have hsplit_term :
      ∑ j ∈ S, Polynomial.Chebyshev.chebyshevLobattoNormFactor N j * (extU j - c j) ^ 2 =
        ∑ j ∈ S, (((N : ℝ) / 2) * (c j) ^ 2 +
          if j = Fin.last N then ((N : ℝ) / 2) * (c (Fin.last N)) ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_ge : l + 1 ≤ j.1 := (Finset.mem_filter.mp hj).2
    have hj_ne0 : j ≠ 0 := fun h ↦ by subst h; simp at hj_ge
    have hext0 : extU j = 0 := by
      dsimp [extU]; exact ite_eq_right_iff.mpr fun h ↦ absurd hj_ge (Nat.not_le.mpr h)
    rw [hext0, zero_sub, neg_sq, Polynomial.Chebyshev.chebyshevLobattoNormFactor_def]
    by_cases hj_last : j = Fin.last N
    · subst hj_last
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hj_ne0, hj_last⟩),
        ite_eq_right_iff.mpr fun h ↦ absurd h hj_last, add_zero]
  rw [hsplit_term, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq' S (Fin.last N), ite_eq_left_iff.mpr fun h ↦ absurd hlast_mem h,
    ← mul_add]

/-- The residual noise variance estimator
$\hat{\sigma}^2 = \frac{1}{N - \bar{n}} \|D(T_{\bar{n}} \hat{c}_{\bar{n}} - y)\|_2^2$. -/
noncomputable def chebyshevNoiseVarEst (N nBar : ℕ) (y : Fin (N + 1) → ℝ) : ℝ :=
  (1 / ((N : ℝ) - (nBar : ℝ))) *
    weightedLSObj N nBar y
      (fun j ↦ if hj : j.1 ≤ N then
        Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y ⟨j.1, Nat.lt_succ_of_le hj⟩
      else 0)

/-- Definitional formula for `chebyshevNoiseVarEst`. -/
theorem chebyshevNoiseVarEst_def (N nBar : ℕ) (y : Fin (N + 1) → ℝ) :
    chebyshevNoiseVarEst N nBar y =
      (1 / ((N : ℝ) - (nBar : ℝ))) *
        weightedLSObj N nBar y
          (fun j ↦ if hj : j.1 ≤ N then
            Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y ⟨j.1, Nat.lt_succ_of_le hj⟩
          else 0) := by
  rfl

/-- Exact tail-sum identity for $\hat{\sigma}^2$ when $1 \le N$ and $\bar{n} < N$:
$$\hat{\sigma}^2 = \frac{N}{2(N - \bar{n})}\Bigl(\sum_{j=\bar{n}+1}^N c_j^2 + c_N^2\Bigr).$$ -/
theorem chebyshevNoiseVarEst_eq_tail {N nBar : ℕ} (hN : 1 ≤ N) (hnBar : nBar < N)
    (y : Fin (N + 1) → ℝ) :
    chebyshevNoiseVarEst N nBar y =
      ((N : ℝ) / (2 * ((N : ℝ) - (nBar : ℝ)))) *
        ((∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ nBar + 1 ≤ j.1),
          (Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y j) ^ 2) +
          (Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y (Fin.last N)) ^ 2) := by
  rw [chebyshevNoiseVarEst_def]
  change (1 / ((N : ℝ) - (nBar : ℝ))) *
      weightedLSObj N nBar y (truncInterpCoeff N nBar y) = _
  rw [weightedLSObj_truncInterpCoeff_eq_tail hN hnBar y]
  have hsub : (N : ℝ) - (nBar : ℝ) ≠ 0 :=
    sub_ne_zero.mpr ((Nat.cast_injective (R := ℝ)).ne (by omega))
  field_simp [hsub]

/-- Matrix form of Mallows' $C_p$ (`Cpdef`, eq. 389):
$C_p(\ell) = \|D(T_\ell \hat{c}_\ell - y)\|_2^2 +
2\hat{\sigma}^2 \mathrm{tr}(D^2 T_\ell (T_\ell^{\mathsf{T}} D^2 T_\ell)^{-1}
T_\ell^{\mathsf{T}} D^2)$. -/
noncomputable def chebyshevMallowsCpMatrixForm (N l : ℕ) (sigmaSqHat : ℝ)
    (y : Fin (N + 1) → ℝ) : ℝ :=
  let V := Polynomial.Chebyshev.chebyshevLobattoVandermonde N l
  let W := Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N)
  weightedLSObj N l y
      (fun j ↦ if hj : j.1 ≤ N then
        Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y ⟨j.1, Nat.lt_succ_of_le hj⟩
      else 0) +
    2 * sigmaSqHat * Matrix.trace (W * V * (Vᵀ * W * V)⁻¹ * Vᵀ * W)

/-- Definitional formula for `chebyshevMallowsCpMatrixForm`. -/
theorem chebyshevMallowsCpMatrixForm_def (N l : ℕ) (sigmaSqHat : ℝ) (y : Fin (N + 1) → ℝ) :
    chebyshevMallowsCpMatrixForm N l sigmaSqHat y =
      let V := Polynomial.Chebyshev.chebyshevLobattoVandermonde N l
      let W := Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N)
      weightedLSObj N l y
          (fun j ↦ if hj : j.1 ≤ N then
            Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y ⟨j.1, Nat.lt_succ_of_le hj⟩
          else 0) +
        2 * sigmaSqHat * Matrix.trace (W * V * (Vᵀ * W * V)⁻¹ * Vᵀ * W) := by
  rfl

/-- Connection between `chebyshevMallowsCpMatrixForm` and `ProbabilityTheory.mallowsCp` with
weight matrix $M = \mathrm{diag}(w)$ and hat matrix $B = \text{chebyshevHatMatrix } N\ l$ for
$1 \le N$ and $l < N$. -/
theorem chebyshevMallowsCpMatrixForm_eq_mallowsCp {N l : ℕ} (hN : 1 ≤ N) (hl : l < N)
    (sigmaSqHat : ℝ) (y : Fin (N + 1) → ℝ) :
    chebyshevMallowsCpMatrixForm N l sigmaSqHat y =
      ProbabilityTheory.mallowsCp
        (Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N))
        (chebyshevHatMatrix N l) sigmaSqHat y := by
  let W := Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N)
  have hW_symm : W.IsSymm := Matrix.isSymm_diagonal _
  rw [ProbabilityTheory.mallowsCp_eq_of_isSymm hW_symm, chebyshevMallowsCpMatrixForm_def,
    ProbabilityTheory.quadLoss_diagonal, weightedLSObj_def]
  obtain ⟨_, _, _, hB_eq⟩ := chebyshevHatMatrix_gram_inv hN hl
  have hBy : chebyshevHatMatrix N l *ᵥ y =
      Polynomial.Chebyshev.chebyshevLobattoVandermonde N l *ᵥ
        (fun j : Fin (l + 1) ↦ if hj : j.1 ≤ N then
          Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y ⟨j.1, Nat.lt_succ_of_le hj⟩
        else 0) := by
    rw [chebyshevHatMatrix_mulVec hN hl y]
    congr 1; ext j; have hj : j.1 ≤ N := by omega
    simp only [hj, ↓reduceDIte]
  have hWB : W * chebyshevHatMatrix N l =
      W * Polynomial.Chebyshev.chebyshevLobattoVandermonde N l *
        ((Polynomial.Chebyshev.chebyshevLobattoVandermonde N l)ᵀ * W *
          Polynomial.Chebyshev.chebyshevLobattoVandermonde N l)⁻¹ *
        (Polynomial.Chebyshev.chebyshevLobattoVandermonde N l)ᵀ * W := by
    dsimp [W] at hB_eq ⊢
    rw [hB_eq]
    simp only [Matrix.mul_assoc]
  rw [hBy, hWB]
  simp only [Pi.sub_apply]
  dsimp [W]

/-- Simplified $O(N)$ Mallows' $C_p$ criterion (`Cpdefsimple`, eq. 439):
$$C_p(\ell) = \frac{N}{2}\bigl(\|\hat{c}_{\ell+1:N}\|_2^2 + \hat{c}_N^2\bigr) +
  2\hat{\sigma}^2 \left(\ell + 1 - \frac{2\ell + 1}{2N}\right).$$ -/
noncomputable def chebyshevMallowsCp (N l : ℕ) (sigmaSqHat : ℝ) (y : Fin (N + 1) → ℝ) : ℝ :=
  ((N : ℝ) / 2) *
    ((∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ l + 1 ≤ j.1),
      (Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y j) ^ 2) +
      (Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y (Fin.last N)) ^ 2) +
    2 * sigmaSqHat * ((l : ℝ) + 1 - (2 * (l : ℝ) + 1) / (2 * (N : ℝ)))

/-- Definitional formula for `chebyshevMallowsCp`. -/
theorem chebyshevMallowsCp_def (N l : ℕ) (sigmaSqHat : ℝ) (y : Fin (N + 1) → ℝ) :
    chebyshevMallowsCp N l sigmaSqHat y =
      ((N : ℝ) / 2) *
        ((∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ l + 1 ≤ j.1),
          (Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y j) ^ 2) +
          (Polynomial.Chebyshev.chebyshevLobattoInterpCoeff N y (Fin.last N)) ^ 2) +
        2 * sigmaSqHat * ((l : ℝ) + 1 - (2 * (l : ℝ) + 1) / (2 * (N : ℝ))) := by
  rfl

/-- Exact equivalence between the matrix form (`Cpdef`) and simplified coefficient-tail form
(`Cpdefsimple`) of Mallows' $C_p$ for $1 \le N$ and $l < N$. -/
theorem chebyshevMallowsCpMatrixForm_eq_chebyshevMallowsCp {N l : ℕ} (hN : 1 ≤ N) (hl : l < N)
    (sigmaSqHat : ℝ) (y : Fin (N + 1) → ℝ) :
    chebyshevMallowsCpMatrixForm N l sigmaSqHat y =
      chebyshevMallowsCp N l sigmaSqHat y := by
  rw [chebyshevMallowsCpMatrixForm_def, chebyshevMallowsCp_def]
  change weightedLSObj N l y (truncInterpCoeff N l y) + _ = _
  rw [weightedLSObj_truncInterpCoeff_eq_tail hN hl y]
  congr 2
  set V := Polynomial.Chebyshev.chebyshevLobattoVandermonde N l
  set W := Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N)
  set Ginv := Matrix.diagonal (fun j : Fin (l + 1) ↦
    if j = 0 then (N : ℝ)⁻¹ else ((N : ℝ) / 2)⁻¹)
  obtain ⟨_, hleft, hinv, _⟩ := chebyshevHatMatrix_gram_inv hN hl
  rw [hinv]
  have hcyc : Matrix.trace (W * V * Ginv * Vᵀ * W) = Matrix.trace (Ginv * (Vᵀ * (W * W) * V)) := by
    calc Matrix.trace (W * V * Ginv * Vᵀ * W)
        = Matrix.trace ((W * V * Ginv * Vᵀ) * W) := rfl
      _ = Matrix.trace (W * (W * V * Ginv * Vᵀ)) := Matrix.trace_mul_comm _ W
      _ = Matrix.trace ((W * W * V * Ginv) * Vᵀ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Vᵀ * (W * W * V * Ginv)) := Matrix.trace_mul_comm _ Vᵀ
      _ = Matrix.trace ((Vᵀ * (W * W) * V) * Ginv) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Ginv * (Vᵀ * (W * W) * V)) := Matrix.trace_mul_comm _ Ginv
  have hWW : Vᵀ * (W * W) * V = Vᵀ * W * V - Vᵀ * (W - W * W) * V := by
    rw [Matrix.mul_sub, Matrix.sub_mul, sub_sub_cancel]
  rw [hcyc, hWW, Matrix.mul_sub, Matrix.trace_sub, hleft, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one]
  congr 1
  have h0_ne_last : (0 : Fin (N + 1)) ≠ Fin.last N := fun h ↦ by
    have := congrArg (fun z : Fin (N + 1) ↦ z.1) h
    simp [Fin.last] at this
    omega
  have hdiag_diff : ∀ j : Fin (l + 1), (Vᵀ * (W - W * W) * V) j j = 1 / 2 := by
    intro j
    have hWdiff : W - W * W = Matrix.diagonal (fun i : Fin (N + 1) ↦
        Polynomial.Chebyshev.chebyshevLobattoWeight N i -
          Polynomial.Chebyshev.chebyshevLobattoWeight N i ^ 2) := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [W, sq]
      · simp [W, hab]
    rw [hWdiff]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsplit_i :
        (∑ i : Fin (N + 1), V i j *
          (Polynomial.Chebyshev.chebyshevLobattoWeight N i -
            Polynomial.Chebyshev.chebyshevLobattoWeight N i ^ 2) * V i j) =
          V 0 j * (1 / 4) * V 0 j + V (Fin.last N) j * (1 / 4) * V (Fin.last N) j := by
      have hterm : ∀ i : Fin (N + 1),
          V i j *
            (Polynomial.Chebyshev.chebyshevLobattoWeight N i -
              Polynomial.Chebyshev.chebyshevLobattoWeight N i ^ 2) * V i j =
            if i = 0 ∨ i = Fin.last N then V i j * (1 / 4) * V i j else 0 := by
        intro i
        rw [Polynomial.Chebyshev.chebyshevLobattoWeight_def]
        split_ifs <;> ring
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      have hfilt :
          Finset.univ.filter (fun i : Fin (N + 1) ↦ i = 0 ∨ i = Fin.last N) =
            ({0, Fin.last N} : Finset (Fin (N + 1))) := by
        ext i; simp
      rw [hfilt, Finset.sum_pair h0_ne_last]
    have hV0 : V 0 j = 1 := by
      simp only [V, Polynomial.Chebyshev.chebyshevLobattoVandermonde_apply,
        Polynomial.Chebyshev.clenshawCurtisNode_zero]
      rw [← Real.cos_zero, Polynomial.Chebyshev.T_real_cos]
      simp
    have hVlast : V (Fin.last N) j = (-1 : ℝ) ^ (j : ℕ) := by
      simp only [V, Polynomial.Chebyshev.chebyshevLobattoVandermonde_apply,
        Polynomial.Chebyshev.clenshawCurtisNode_eq_cos, Fin.val_last]
      have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (N : ℝ) * Real.pi / (N : ℝ) = Real.pi := mul_div_cancel_left₀ Real.pi hNR
      rw [harg]
      have hT : (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval (Real.cos Real.pi) =
          Real.cos (((j : ℕ) : ℝ) * Real.pi) := by
        simpa using Polynomial.Chebyshev.T_real_cos Real.pi (j : ℕ)
      rw [hT, Real.cos_nat_mul_pi]
    rw [hsplit_i, hV0, hVlast]
    have hsq1 : ((-1 : ℝ) ^ (j : ℕ)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    calc 1 * (1 / 4) * 1 + (-1 : ℝ) ^ (j : ℕ) * (1 / 4) * (-1 : ℝ) ^ (j : ℕ)
        = 1 / 4 + ((-1 : ℝ) ^ (j : ℕ)) ^ 2 * (1 / 4) := by ring
      _ = 1 / 2 := by rw [hsq1]; ring
  rw [Matrix.trace]
  have htrace_term :
      ∑ x : Fin (l + 1), (Ginv * (Vᵀ * (W - W * W) * V)) x x =
        ∑ x : Fin (l + 1), (if x = 0 then (N : ℝ)⁻¹ else ((N : ℝ) / 2)⁻¹) * (1 / 2) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.mul_apply]
    simp_rw [Ginv, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [hdiag_diff x]
  dsimp only [Matrix.trace, Matrix.diag]
  rw [htrace_term, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (l + 1)))]
  simp only [↓reduceIte]
  have herase :
      ∑ x ∈ Finset.univ.erase (0 : Fin (l + 1)),
        (if x = 0 then (N : ℝ)⁻¹ else ((N : ℝ) / 2)⁻¹) * (1 / 2) =
      (l : ℝ) * (((N : ℝ) / 2)⁻¹ * (1 / 2)) := by
    have hcongr :
        ∑ x ∈ Finset.univ.erase (0 : Fin (l + 1)),
          (if x = 0 then (N : ℝ)⁻¹ else ((N : ℝ) / 2)⁻¹) * (1 / 2) =
        ∑ _x ∈ Finset.univ.erase (0 : Fin (l + 1)), (((N : ℝ) / 2)⁻¹ * (1 / 2)) :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hx).1]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [herase]
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hNR]
  ring

/-! ### Section 2.3: Algorithm 2.1 (`NoisyChebtrunc`) Degree Selection and Approximant -/

private noncomputable def argminNat (g : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let m := argminNat g k
    if g (k + 1) < g m then k + 1 else m

private lemma argminNat_le (g : ℕ → ℝ) : ∀ nBar : ℕ, argminNat g nBar ≤ nBar
  | 0 => le_rfl
  | k + 1 => by
    dsimp [argminNat]
    split_ifs
    · exact le_rfl
    · exact Nat.le_succ_of_le (argminNat_le g k)

private lemma argminNat_spec (g : ℕ → ℝ) :
    ∀ (nBar : ℕ) {l : ℕ}, l ≤ nBar → g (argminNat g nBar) ≤ g l
  | 0, l, hl => by
    have hl0 : l = 0 := Nat.le_zero.mp hl
    subst hl0
    exact le_rfl
  | k + 1, l, hl => by
    dsimp [argminNat]
    rcases Nat.of_le_succ hl with hl_le | rfl
    · split_ifs with hlt
      · exact (le_of_lt hlt).trans (argminNat_spec g k hl_le)
      · exact argminNat_spec g k hl_le
    · split_ifs with hlt
      · exact le_rfl
      · exact not_lt.mp hlt

private lemma exists_chebyshevMallowsCp_minimizer (N nBar : ℕ) (y : Fin (N + 1) → ℝ) :
    ∃ n : ℕ, n ≤ nBar ∧ ∀ l : ℕ, l ≤ nBar →
      chebyshevMallowsCp N n (chebyshevNoiseVarEst N nBar y) y ≤
        chebyshevMallowsCp N l (chebyshevNoiseVarEst N nBar y) y := by
  let g : ℕ → ℝ := fun l ↦ chebyshevMallowsCp N l (chebyshevNoiseVarEst N nBar y) y
  exact ⟨argminNat g nBar, argminNat_le g nBar, fun l hl ↦ argminNat_spec g nBar hl⟩

/-- The truncation degree $n \in \{0, 1, \dots, \bar{n}\}$ selected by minimizing simplified
Mallows' $C_p(\ell)$ with variance estimate
$\hat{\sigma}^2 = \text{chebyshevNoiseVarEst } N\ \bar{n}\ y$ (Algorithm 2.1, Step 3). -/
noncomputable def noisyChebtruncDegree (N nBar : ℕ) (y : Fin (N + 1) → ℝ) : ℕ :=
  Classical.choose (exists_chebyshevMallowsCp_minimizer N nBar y)

/-- The selected degree `noisyChebtruncDegree N nBar y` satisfies $n \le \bar{n}$. -/
theorem noisyChebtruncDegree_le (N nBar : ℕ) (y : Fin (N + 1) → ℝ) :
    noisyChebtruncDegree N nBar y ≤ nBar :=
  (Classical.choose_spec (exists_chebyshevMallowsCp_minimizer N nBar y)).1

/-- Optimality of `noisyChebtruncDegree N nBar y` over all candidate degrees
$0 \le \ell \le \bar{n}$. -/
theorem noisyChebtruncDegree_spec (N nBar : ℕ) (y : Fin (N + 1) → ℝ) {l : ℕ} (hl : l ≤ nBar) :
    chebyshevMallowsCp N (noisyChebtruncDegree N nBar y) (chebyshevNoiseVarEst N nBar y) y ≤
      chebyshevMallowsCp N l (chebyshevNoiseVarEst N nBar y) y :=
  (Classical.choose_spec (exists_chebyshevMallowsCp_minimizer N nBar y)).2 l hl

/-- The polynomial approximant $p_n(x) = \sum_{j=0}^n c_j T_j(x)$ output by Algorithm 2.1
(`NoisyChebtrunc`) with truncation degree $n = \text{noisyChebtruncDegree } N\ \bar{n}\ y$. -/
noncomputable def noisyChebtruncAlg (N nBar : ℕ) (y : Fin (N + 1) → ℝ) : ℝ[X] :=
  noisyChebtruncPoly N (noisyChebtruncDegree N nBar y) y

/-- Definitional formula for `noisyChebtruncAlg`. -/
theorem noisyChebtruncAlg_def (N nBar : ℕ) (y : Fin (N + 1) → ℝ) :
    noisyChebtruncAlg N nBar y =
      noisyChebtruncPoly N (noisyChebtruncDegree N nBar y) y := by
  rfl

/-- `noisyChebtruncAlg N nBar y` has degree at most `noisyChebtruncDegree N nBar y` (and hence at
most $\bar{n}$). -/
theorem noisyChebtruncAlg_mem_degreeLE (N nBar : ℕ) (y : Fin (N + 1) → ℝ) :
    noisyChebtruncAlg N nBar y ∈ Polynomial.degreeLE ℝ (noisyChebtruncDegree N nBar y) :=
  noisyChebtruncPoly_mem_degreeLE N (noisyChebtruncDegree N nBar y) y

/-- `noisyChebtruncAlg N nBar y` also belongs to `Polynomial.degreeLE ℝ nBar`. -/
theorem noisyChebtruncAlg_mem_degreeLE_nBar (N nBar : ℕ) (y : Fin (N + 1) → ℝ) :
    noisyChebtruncAlg N nBar y ∈ Polynomial.degreeLE ℝ nBar :=
  Polynomial.degreeLE_mono (Nat.cast_le.mpr (noisyChebtruncDegree_le N nBar y))
    (noisyChebtruncAlg_mem_degreeLE N nBar y)

end Papers.arxiv_2410_02317
