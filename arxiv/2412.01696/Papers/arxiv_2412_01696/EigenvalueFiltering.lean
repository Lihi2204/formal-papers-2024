module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongshun Yao, Yingjian Liu, Tengxiang Lin,
   Xin Wang, "Sample-Efficient Estimation of Nonlinear Quantum State Functions",
   arXiv:2412.01696, https://arxiv.org/abs/2412.01696. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01696.Defs
public import Papers.arxiv_2412_01696.QSF
public import TauCeti.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Eigenvalue filtering and Algorithm 2 (Appendix C)

This module formalizes Appendix C (`\label{ap:max_eigenvalue}`, `main.tex:914-964`) of Yao et al.,
*Sample-Efficient Estimation of Nonlinear Quantum State Functions* (`arXiv:2412.01696`):

1. **Equation (S5) (`main.tex:955-959`)**: `polyStateFn_eq_sum_eigenvalues`, showing that for any
   Hermitian matrix $\rho$ with eigenvalues $\{\lambda_k\}$,
   $\sum_{j=1}^n \alpha_j \mathrm{Tr}(\rho^j) = \sum_k \sum_{j=1}^n \alpha_j \lambda_k^j$.
2. **Threshold step function (`main.tex:952`, `960`)**: `stepFn β x` ($0$ for $x \le \beta$, $1$
   for $x > \beta$), `maxEigenvalue`, and the exact indicator characterization
   `sum_stepFn_eigenvalues_eq_zero_iff` / `one_le_sum_stepFn_eigenvalues_of_lt`.
3. **Algorithm 2 (`\label{alg:maximal_eigenvalue}`, `main.tex:917-950`, `962-963`)**: binary search
   `alg2Search` over $[0, 1]$ with early exit when $\epsilon \le o_\beta \le 1 - \epsilon$ and
   logarithmic iteration cap $T \ge \log_2(1/\delta')$, proving that:
   - every early exit lies strictly inside $(\lambda_{\max} - r, \lambda_{\max} + r)$ for an
     oracle with transition-zone radius $r$;
   - after at most $T$ QSF oracle queries, `alg2Search` returns $\beta \in
     (\lambda_{\max} - \delta', \lambda_{\max} + \delta')$ whenever $r \le \delta' / 2$ and
     $2^{-T} \le \delta'$;
   - coupled with Theorem 1 (`alg2_qsf_step_success`), each QSF query achieves precision
     $\varepsilon$ with failure probability $\le \delta$ using $M = \lceil
     \frac{2\gamma^2}{\varepsilon^2} \ln\frac{2}{\delta} \rceil$ circuit runs.
-/

public section

namespace Papers.arxiv_2412_01696

open Matrix
open scoped ComplexOrder MatrixOrder

section SpectralFilter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Equation (S5) (`main.tex:955-959`)**: for any Hermitian matrix $\rho$ with eigenvalues
$\{\lambda_k\}$,
$\sum_{j=1}^n \alpha_j \mathrm{Tr}(\rho^j) = \sum_k \sum_{j=1}^n \alpha_j \lambda_k^j$. -/
theorem polyStateFn_eq_sum_eigenvalues {n : ℕ} (α : Fin n → ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    polyStateFn α ρ = ∑ k : ι, ∑ j : Fin n, α j * hρ.eigenvalues k ^ (j.1 + 1) := by
  rw [polyStateFn_eq_sum]
  have htr : ∀ m : ℕ, (ρ ^ m).trace.re = ∑ k : ι, hρ.eigenvalues k ^ m := by
    intro m
    rw [hρ.trace_pow_eq_sum_eigenvalues_pow m, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [htr, Finset.mul_sum]
  exact Finset.sum_comm

/-- Ideal step function $g_\beta(x)$ at threshold $\beta$ (`main.tex:952`):
$g_\beta(x) = 0$ for $x \le \beta$ and $g_\beta(x) = 1$ for $x > \beta$. -/
noncomputable def stepFn (β x : ℝ) : ℝ :=
  if x ≤ β then 0 else 1

theorem stepFn_of_le {β x : ℝ} (h : x ≤ β) : stepFn β x = 0 := by
  simp [stepFn, h]

theorem stepFn_of_gt {β x : ℝ} (h : β < x) : stepFn β x = 1 := by
  simp [stepFn, not_le.mpr h]

theorem stepFn_nonneg (β x : ℝ) : 0 ≤ stepFn β x := by
  unfold stepFn
  split_ifs <;> norm_num

/-- Maximal eigenvalue $\lambda_1 = \max_k \lambda_k$ of a Hermitian matrix on a nonempty finite
index type (`main.tex:954`). -/
noncomputable def maxEigenvalue [Nonempty ι] {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hρ.eigenvalues

theorem eigenvalues_le_maxEigenvalue [Nonempty ι] {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian)
    (k : ι) :
    hρ.eigenvalues k ≤ maxEigenvalue hρ :=
  Finset.le_sup' hρ.eigenvalues (Finset.mem_univ k)

theorem exists_eigenvalue_eq_maxEigenvalue [Nonempty ι] {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    ∃ k : ι, hρ.eigenvalues k = maxEigenvalue hρ :=
  Finset.exists_mem_eq_sup' Finset.univ_nonempty hρ.eigenvalues |> fun ⟨k, _, hk⟩ ↦ ⟨k, hk.symm⟩

/-- For any density matrix $\rho$, its maximal eigenvalue lies in $[0, 1]$. -/
theorem maxEigenvalue_mem_Icc [Nonempty ι] {ρ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    0 ≤ maxEigenvalue hρ.posSemidef.isHermitian ∧
      maxEigenvalue hρ.posSemidef.isHermitian ≤ 1 := by
  rcases exists_eigenvalue_eq_maxEigenvalue hρ.posSemidef.isHermitian with ⟨k₀, hk₀⟩
  have hsum : ∑ k : ι, hρ.posSemidef.isHermitian.eigenvalues k = 1 := by
    have htr := hρ.posSemidef.isHermitian.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at htr
    have hre := congrArg Complex.re htr
    simpa [Complex.re_sum] using hre.symm
  constructor
  · rw [← hk₀]
    exact hρ.posSemidef.eigenvalues_nonneg k₀
  · rw [← hk₀, ← hsum]
    exact Finset.single_le_sum (fun j _ ↦ hρ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ k₀)

/-- **Step-function indicator characterization (`main.tex:960`)**:
$\sum_k g_\beta(\lambda_k) = 0$ if and only if $\lambda_{\max} \le \beta$. -/
theorem sum_stepFn_eigenvalues_eq_zero_iff [Nonempty ι] {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian)
    (β : ℝ) :
    (∑ k : ι, stepFn β (hρ.eigenvalues k) = 0) ↔ maxEigenvalue hρ ≤ β := by
  constructor
  · intro hsum
    have hall : ∀ k : ι, stepFn β (hρ.eigenvalues k) = 0 := by
      intro k
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ stepFn_nonneg β _).mp hsum k
        (Finset.mem_univ k)
    rcases exists_eigenvalue_eq_maxEigenvalue hρ with ⟨k₀, hk₀⟩
    rw [← hk₀]
    by_contra hgt
    push Not at hgt
    have h1 := stepFn_of_gt hgt
    linarith [hall k₀]
  · intro hle
    refine Finset.sum_eq_zero fun k _ ↦ stepFn_of_le ?_
    exact (eigenvalues_le_maxEigenvalue hρ k).trans hle

/-- Whenever $\beta < \lambda_{\max}$, at least one eigenvalue exceeds $\beta$, so
$\sum_k g_\beta(\lambda_k) \ge 1 > 0$ (`main.tex:960`). -/
theorem one_le_sum_stepFn_eigenvalues_of_lt [Nonempty ι] {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian)
    {β : ℝ} (hβ : β < maxEigenvalue hρ) :
    (1 : ℝ) ≤ ∑ k : ι, stepFn β (hρ.eigenvalues k) := by
  rcases exists_eigenvalue_eq_maxEigenvalue hρ with ⟨k₀, hk₀⟩
  have h1 : stepFn β (hρ.eigenvalues k₀) = 1 := stepFn_of_gt (hk₀.symm ▸ hβ)
  calc
    (1 : ℝ) = stepFn β (hρ.eigenvalues k₀) := h1.symm
    _ ≤ ∑ k : ι, stepFn β (hρ.eigenvalues k) :=
        Finset.single_le_sum (fun j _ ↦ stepFn_nonneg β _) (Finset.mem_univ k₀)

end SpectralFilter

section Algorithm2

/-- State of Algorithm 2 (`\label{alg:maximal_eigenvalue}`, `main.tex:931-947`): either an active
search interval `(l, r)` or a terminated threshold `β`. -/
inductive Alg2State where
  | active (l r : ℝ)
  | done (β : ℝ)

/-- One binary-search iteration of Algorithm 2 (`main.tex:935-945`) with oracle `o : ℝ → ℝ` and
tolerance `tol`. -/
noncomputable def alg2Step (o : ℝ → ℝ) (tol : ℝ) : Alg2State → Alg2State
  | .done β => .done β
  | .active l r =>
    let β := (l + r) / 2
    let ob := o β
    if ob < tol then .active l β
    else if 1 - tol < ob then .active β r
    else .done β

/-- Run at most `T` iterations of Algorithm 2 starting from `(l, r) = (0, 1)` (`main.tex:931`). -/
noncomputable def alg2Run (o : ℝ → ℝ) (tol : ℝ) : ℕ → Alg2State
  | 0 => .active 0 1
  | T + 1 => alg2Step o tol (alg2Run o tol T)

/-- Final threshold estimate returned by Algorithm 2 after at most `T` iterations (`main.tex:947`).
-/
noncomputable def alg2Output (o : ℝ → ℝ) (tol : ℝ) (T : ℕ) : ℝ :=
  match alg2Run o tol T with
  | .done β => β
  | .active l r => (l + r) / 2

/-- Loop invariant for Algorithm 2 (`main.tex:931-947`, `962`): if the oracle `o` has transition
zone radius `rZone > 0` around `λ₁` (`β ≥ λ₁ + rZone → o β < tol` and
`β ≤ λ₁ - rZone → 1 - tol < o β`, with `0 < tol < 1/2`), then after `T` steps:
- if terminated at `β`, `β ∈ (λ₁ - rZone, λ₁ + rZone)`;
- if still active at `(l, r)`, `l < λ₁ + rZone`, `λ₁ - rZone < r`, and `r - l = 1 / 2 ^ T`. -/
theorem alg2Run_invariant (o : ℝ → ℝ) {tol lam1 rZone : ℝ}
    (htol : tol < 1 / 2) (hrZone : 0 < rZone)
    (hlam0 : 0 ≤ lam1) (hlam1 : lam1 ≤ 1)
    (hhi : ∀ β : ℝ, lam1 + rZone ≤ β → o β < tol)
    (hlo : ∀ β : ℝ, β ≤ lam1 - rZone → 1 - tol < o β) (T : ℕ) :
    match alg2Run o tol T with
    | .done β => lam1 - rZone < β ∧ β < lam1 + rZone
    | .active l r => l < lam1 + rZone ∧ lam1 - rZone < r ∧ r - l = 1 / (2 : ℝ) ^ T := by
  induction T with
  | zero =>
    change (0 : ℝ) < lam1 + rZone ∧ lam1 - rZone < 1 ∧ (1 : ℝ) - 0 = 1 / (2 : ℝ) ^ 0
    refine ⟨by linarith, by linarith, by norm_num⟩
  | succ k ih =>
    change match alg2Step o tol (alg2Run o tol k) with
      | .done β => lam1 - rZone < β ∧ β < lam1 + rZone
      | .active l r => l < lam1 + rZone ∧ lam1 - rZone < r ∧ r - l = 1 / (2 : ℝ) ^ (k + 1)
    cases hrun : alg2Run o tol k with
    | done β =>
      rw [hrun] at ih
      simpa [alg2Step] using ih
    | active l r =>
      rw [hrun] at ih
      rcases ih with ⟨hl, hr, hlen⟩
      simp only [alg2Step]
      set β := (l + r) / 2
      split_ifs with h1 h2
      · refine ⟨hl, ?_, ?_⟩
        · by_contra hle
          push Not at hle
          have hgt := hlo β hle
          linarith
        · rw [pow_succ]
          have : β - l = (r - l) / 2 := by ring
          rw [this, hlen]
          ring
      · refine ⟨?_, hr, ?_⟩
        · by_contra hge
          push Not at hge
          have hlt := hhi β hge
          linarith
        · rw [pow_succ]
          have : r - β = (r - l) / 2 := by ring
          rw [this, hlen]
          ring
      · constructor
        · by_contra hle
          push Not at hle
          exact h2 (hlo β hle)
        · by_contra hge
          push Not at hge
          exact h1 (hhi β hge)

/-- **Correctness and logarithmic query complexity of Algorithm 2 (`main.tex:962-963`)**:
given a density matrix $\rho$ with maximal eigenvalue $\lambda_1$, target accuracy $\delta' > 0$,
and a QSF step-function oracle `o` with tolerance `tol < 1 / 2` and approximation-zone radius
$\delta' / 2$, running Algorithm 2 for $T$ iterations with $2^{-T} \le \delta'$ (in particular,
$T = \lceil \log_2(1/\delta') \rceil$) guarantees that the output satisfies
$\beta \in (\lambda_1 - \delta', \lambda_1 + \delta')$. -/
theorem alg2_correctness {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (o : ℝ → ℝ) {tol δ' : ℝ} (htol : tol < 1 / 2) (hδ' : 0 < δ')
    (hhi : ∀ β : ℝ, maxEigenvalue hρ.posSemidef.isHermitian + δ' / 2 ≤ β → o β < tol)
    (hlo : ∀ β : ℝ, β ≤ maxEigenvalue hρ.posSemidef.isHermitian - δ' / 2 → 1 - tol < o β)
    {T : ℕ} (hT : 1 / (2 : ℝ) ^ T ≤ δ') :
    maxEigenvalue hρ.posSemidef.isHermitian - δ' < alg2Output o tol T ∧
      alg2Output o tol T < maxEigenvalue hρ.posSemidef.isHermitian + δ' := by
  have hmem := maxEigenvalue_mem_Icc hρ
  have hinv := alg2Run_invariant o htol (half_pos hδ') hmem.1 hmem.2 hhi hlo T
  unfold alg2Output
  cases hrun : alg2Run o tol T with
  | done β =>
    rw [hrun] at hinv
    dsimp only at hinv ⊢
    exact ⟨by linarith, by linarith⟩
  | active l r =>
    rw [hrun] at hinv
    dsimp only at hinv ⊢
    rcases hinv with ⟨hl, hr, hlen⟩
    constructor <;> linarith

/-- Any natural iteration budget `T ≥ Real.log (1 / δ') / Real.log 2` satisfies `1 / 2^T ≤ δ'`
(`main.tex:963`: logarithmic number of QSF rounds in $1/\delta'$). -/
theorem inv_two_pow_le_of_log_div_log_two_le {δ' : ℝ} (hδ' : 0 < δ') {T : ℕ}
    (hT : Real.log (1 / δ') / Real.log 2 ≤ (T : ℝ)) :
    1 / (2 : ℝ) ^ T ≤ δ' := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : Real.log (1 / δ') ≤ (T : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).mp hT
  rw [← Real.log_pow] at hmul
  have hle : 1 / δ' ≤ (2 : ℝ) ^ T := (Real.log_le_log_iff (by positivity) (by positivity)).mp hmul
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hδ'] at hle
  linarith

/-- End-to-end single-step QSF guarantee for Algorithm 2 (`main.tex:937`, `962`): if a degree-$n$
polynomial $g_{n,\alpha}(x) = \sum_{j=1}^n \alpha_j x^j$ approximates the step function on
$\rho$'s spectrum within $\epsilon / 2$ outside the transition zone, then Algorithm 1 with
$M \ge \frac{8 \gamma^2}{\epsilon^2} \ln\frac{2}{\delta}$ produces an outcome $o_\beta$
satisfying $o_\beta < \epsilon$ (when $\sum g_{n,\alpha}(\lambda_k) \le \epsilon / 2$) or
$o_\beta > 1 - \epsilon$ (when $\sum g_{n,\alpha}(\lambda_k) \ge 1 - \epsilon / 2$) with
probability at least $1 - \delta$. -/
theorem alg2_qsf_step_oracle_guarantee {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ} (hγ : 0 < coeffL1Norm α)
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    {tol δ : ℝ} (htol : 0 < tol) (hδ : 0 < δ) {M : ℕ}
    (hM : 8 * coeffL1Norm α ^ 2 / tol ^ 2 * Real.log (2 / δ) ≤ M) :
    (Cslib.Probability.PMF.pi fun _ : Fin M ↦
      qsfOutcomePMF hn α (fun j ↦ qsfAngle (α j)) hρ).toOuterMeasure
      {ω | tol / 2 ≤ |qsfSampleMean (coeffL1Norm α) ω -
        ∑ k : ι, ∑ j : Fin n, α j * hρ.posSemidef.isHermitian.eigenvalues k ^ (j.1 + 1)|} ≤
      ENNReal.ofReal δ := by
  rw [← polyStateFn_eq_sum_eigenvalues α hρ.posSemidef.isHermitian]
  have hM' : 2 * coeffL1Norm α ^ 2 / (tol / 2) ^ 2 * Real.log (2 / δ) ≤ M := by
    have heq : 2 * coeffL1Norm α ^ 2 / (tol / 2) ^ 2 * Real.log (2 / δ) =
        8 * coeffL1Norm α ^ 2 / tol ^ 2 * Real.log (2 / δ) := by
      field_simp [htol.ne']
      ring
    rwa [heq]
  exact theorem_polynomial_transform_general hn hγ hρ (half_pos htol) hδ hM'

/-- Concrete non-degenerate joint-hypothesis witness for Algorithm 2: for
$\rho = \mathrm{diag}(3/4, 1/4)$ ($\lambda_{\max} = 3/4$), target accuracy $\delta' = 1/8$,
tolerance $\epsilon = 1/4$, and exact step-function oracle $o_\beta = \sum_k g_\beta(\lambda_k)$,
3 iterations suffice to produce $\beta \in (5/8, 7/8)$. -/
theorem alg2_correctness_witness :
    ∃ (ρ : Matrix Bool Bool ℂ) (hρ : Cslib.Quantum.IsDensityMatrix ρ),
      maxEigenvalue hρ.posSemidef.isHermitian = 3 / 4 ∧
      let o : ℝ → ℝ := fun β ↦ ∑ k : Bool, stepFn β (hρ.posSemidef.isHermitian.eigenvalues k)
      maxEigenvalue hρ.posSemidef.isHermitian - (1 / 8 : ℝ) < alg2Output o (1 / 4) 3 ∧
      alg2Output o (1 / 4) 3 < maxEigenvalue hρ.posSemidef.isHermitian + (1 / 8 : ℝ) := by
  let ρ : Matrix Bool Bool ℂ := Matrix.diagonal fun b ↦ if b then (1 / 4 : ℂ) else (3 / 4 : ℂ)
  have hρ : Cslib.Quantum.IsDensityMatrix ρ :=
    { posSemidef := Matrix.posSemidef_diagonal_iff.mpr fun b ↦ by
        cases b
        · exact Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
        · exact Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
      trace_eq_one := by
        simp [ρ, Matrix.trace_diagonal]
        norm_num }
  have hmax : maxEigenvalue hρ.posSemidef.isHermitian = 3 / 4 := by
    have hH := hρ.posSemidef.isHermitian
    have htr := hH.trace_eq_sum_eigenvalues
    have htr2 := hH.trace_pow_eq_sum_eigenvalues_pow 2
    have h1 : hH.eigenvalues true + hH.eigenvalues false = 1 := by
      have hre := congrArg Complex.re htr
      rw [hρ.trace_eq_one, Complex.one_re, Complex.re_sum, Fintype.sum_bool] at hre
      simpa using hre.symm
    have h2 : hH.eigenvalues true ^ 2 + hH.eigenvalues false ^ 2 = 5 / 8 := by
      have hsq : ρ ^ 2 = Matrix.diagonal fun b ↦ if b then (1 / 16 : ℂ) else (9 / 16 : ℂ) := by
        rw [sq, Matrix.diagonal_mul_diagonal]
        congr 1; ext b; cases b <;> norm_num
      have hre := congrArg Complex.re htr2
      rw [hsq, Matrix.trace_diagonal, Fintype.sum_bool, Complex.re_sum, Fintype.sum_bool] at hre
      simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
      norm_num at hre
      linarith
    have hprod : (hH.eigenvalues true - 3 / 4) * (hH.eigenvalues true - 1 / 4) = 0 := by
      nlinarith
    have hcases : (hH.eigenvalues true = 3 / 4 ∧ hH.eigenvalues false = 1 / 4) ∨
        (hH.eigenvalues true = 1 / 4 ∧ hH.eigenvalues false = 3 / 4) := by
      rcases mul_eq_zero.mp hprod with h | h
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    rcases hcases with ⟨ht, hf⟩ | ⟨ht, hf⟩
    · refine le_antisymm ?_ ?_
      · exact Finset.sup'_le _ _ fun b _ ↦ by cases b <;> linarith
      · calc
          (3 / 4 : ℝ) = hH.eigenvalues true := ht.symm
          _ ≤ maxEigenvalue hH := eigenvalues_le_maxEigenvalue hH true
    · refine le_antisymm ?_ ?_
      · exact Finset.sup'_le _ _ fun b _ ↦ by cases b <;> linarith
      · calc
          (3 / 4 : ℝ) = hH.eigenvalues false := hf.symm
          _ ≤ maxEigenvalue hH := eigenvalues_le_maxEigenvalue hH false
  refine ⟨ρ, hρ, hmax, ?_⟩
  refine alg2_correctness hρ
    (fun β ↦ ∑ k : Bool, stepFn β (hρ.posSemidef.isHermitian.eigenvalues k))
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
  · intro β hβ
    have h0 : ∑ k : Bool, stepFn β (hρ.posSemidef.isHermitian.eigenvalues k) = 0 :=
      (sum_stepFn_eigenvalues_eq_zero_iff hρ.posSemidef.isHermitian β).mpr (by linarith)
    linarith
  · intro β hβ
    have h1 := one_le_sum_stepFn_eigenvalues_of_lt hρ.posSemidef.isHermitian (by linarith)
    linarith

end Algorithm2

end Papers.arxiv_2412_01696
