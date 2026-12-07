module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Gerald V. Dunne, Karen
   Yeats, "Tree-tubings and the combinatorics of resurgent Dyson-Schwinger equations",
   arXiv:2408.15883, https://arxiv.org/abs/2408.15883, DOI: https://doi.org/10.4171/AIHPD/215.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15883.SeriesSystem
public import PaperLib.Analysis.Asymptotics.FactoriallyDivergent.Calculus
public import PaperLib.Analysis.SpecialFunctions.ComplexIncompleteGamma
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import PaperLib.Analysis.Asymptotics.GevreyBorel.Series
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chain Approximation, Erratum Counterexample, and Borel Integral

Formalizes the chain (corolla) approximation of Section 3.1.2 of `arXiv:2408.15883v3` under
standard Lean axioms: the $m$-parameter linear triangular differential system (`IsChainSolution`),
recursive coefficients and unique zero-constant-term power series solution (`chainAnomalousDim`,
`chainOuterSeries`, `existsUnique_chainSolution`), the factorized $m$-th order linear ODE
$\prod_{j=1}^m [1 - a_j x (x \partial_x)] \gamma_{\mathrm{chain}}(x) = x$, the $m = 1$ linear
ODE $\gamma_{\mathrm{chain}}(x) - a_1 x^2 \gamma_{\mathrm{chain}}'(x) = x$ with exact solution
$g_n = a_1^{n-1} (n-1)!$ (along with counterexamples `printedChainErratum_not_ode_solution` and
`coeff_two_chainAnomalousDim_one_ne_printed` to the printed recurrence $g_n = a_1 n g_{n-1}$ at
line 597), factorial divergence in $\mathbb{R}^1_0\llbracket x \rrbracket$ (comparing exponential
rate $\alpha = 1$ against the Yukawa rate $\alpha = 2$), and the complex and real Borel-resummed
representations `chainComplex` and `chainReal` of $-e^{-1/z} \Gamma(0, -1/z)$ together with their
ODEs, upper/lower branch-cut boundary limits, and all-orders Poincaré asymptotic expansions as
$x \to 0^-$, $x \to 0^+$, and $x \to 0$ along `𝓝[≠] 0`.

## Main declarations

- `Papers.arxiv_2408_15883.IsChainSolution`,
  `Papers.arxiv_2408_15883.chainAnomalousDim`,
  `Papers.arxiv_2408_15883.chainOuterSeries`,
  `Papers.arxiv_2408_15883.existsUnique_chainSolution`: $m$-parameter chain differential system
  and unique zero-constant-term formal power series solution.
- `Papers.arxiv_2408_15883.chainLinearODEChain`,
  `Papers.arxiv_2408_15883.chainLinearODEChain_chainAnomalousDim`: combined $m$-th order linear
  ODE.
- `Papers.arxiv_2408_15883.chainAnomalousDim_one_ode`,
  `Papers.arxiv_2408_15883.coeff_chainAnomalousDim_one`,
  `Papers.arxiv_2408_15883.chainAnomalousDim_one_eq_factorialSeries`: $m = 1$ linear ODE and
  exact $(n - 1)!$ solution.
- `Papers.arxiv_2408_15883.printedChainErratumSeq`,
  `Papers.arxiv_2408_15883.coeff_two_chainAnomalousDim_one_ne_printed`,
  `Papers.arxiv_2408_15883.printedChainErratum_not_ode_solution`: Section 3.1.2 difference
  equation counterexamples (`g_n = a₁ n g_{n-1}` vs. true `g_n = a₁ (n - 1) g_{n-1}`).
- `Papers.arxiv_2408_15883.isFactoriallyDivergent_chainAnomalousDim_one`,
  `Papers.arxiv_2408_15883.asymptoticDeriv_chainAnomalousDim_one`: $\mathbb{R}^1_0\llbracket
  x\rrbracket$ membership and Borel-singularity rate comparison with $\alpha = 2$.
- `Papers.arxiv_2408_15883.chainComplex`, `Papers.arxiv_2408_15883.chainReal`,
  `Papers.arxiv_2408_15883.chainReal_eq_of_neg`,
  `Papers.arxiv_2408_15883.chainReal_eq_of_pos`,
  `Papers.arxiv_2408_15883.chainComplex_ofReal_neg`,
  `Papers.arxiv_2408_15883.chainComplex_ofReal_pos`,
  `Papers.arxiv_2408_15883.chainReal_ode`, `Papers.arxiv_2408_15883.chainComplex_ode`,
  `Papers.arxiv_2408_15883.tendsto_chainComplex_upper_limit`,
  `Papers.arxiv_2408_15883.tendsto_chainComplex_lower_limit`: unified complex/real Borel
  integral $-e^{-1/z} \Gamma(0, -1/z)$, real/complex ODEs, and branch-cut boundary limits.
- `Papers.arxiv_2408_15883.hasAllOrdersPoincareExpansion_chainReal`,
  `Papers.arxiv_2408_15883.hasAllOrdersPoincareExpansion_chainReal_nhdsLT`,
  `Papers.arxiv_2408_15883.hasAllOrdersPoincareExpansion_chainReal_nhdsNE`,
  `Papers.arxiv_2408_15883.hasAllOrdersPoincareExpansion_chainComplex`: all-orders Poincaré
  asymptotic expansions $\sim \sum_{n \ge 1} (n - 1)!\, x^n$ as $x \to 0^+$, $x \to 0^-$, and
  $x \to 0$ (`𝓝[≠] 0`).

## Source correspondence

- `resurgent_tubings.tex` (`arXiv:2408.15883v3`):
  - Section 3.1.2 (lines 588–615): `IsChainSolution`, `chainLinearODEChain_chainAnomalousDim`,
    `chainAnomalousDim_one_ode`, `coeff_chainAnomalousDim_one`,
    `chainAnomalousDim_one_eq_factorialSeries`, `isFactoriallyDivergent_chainAnomalousDim_one`,
    `chainReal_ode`, `chainComplex_ode`, `hasAllOrdersPoincareExpansion_chainReal`,
    `hasAllOrdersPoincareExpansion_chainReal_nhdsLT`,
    `hasAllOrdersPoincareExpansion_chainReal_nhdsNE`,
    `hasAllOrdersPoincareExpansion_chainComplex`, and Section 3.1.2 line 597 counterexamples
    `coeff_two_chainAnomalousDim_one_ne_printed`, `printedChainErratum_not_ode_solution`.
-/

public section

namespace Papers.arxiv_2408_15883

open Filter Finset PowerSeries
open scoped BigOperators Nat

/-! ### Chain Approximation Linear Triangular System -/

section ChainSystem

variable {R : Type*} [CommRing R]

/-- Zero-constant-term formal power series solution `(γ, L)` of the $m$-parameter chain (corolla)
linear differential equation system $\gamma(x) = x + \sum_{k=1}^m L_k(x)$ and
$L_j(x) = a_j x (x \partial_x) (x + \sum_{i \le j} L_i(x))$. -/
structure IsChainSolution {m : ℕ} (a : Fin m → R) (γ : PowerSeries R)
    (L : Fin m → PowerSeries R) : Prop where
  /-- Perturbative normalization $[x^0] \gamma = 0$. -/
  constantCoeff_γ : constantCoeff γ = 0
  /-- Perturbative normalization $[x^0] L_j = 0$ for each $j$. -/
  constantCoeff_L : ∀ j : Fin m, constantCoeff (L j) = 0
  /-- Decomposition $\gamma(x) = x + \sum_{k=1}^m L_k(x)$. -/
  γ_eq : γ = X + ∑ k : Fin m, L k
  /-- Linear differential relation
  $L_j(x) = a_j x (x \partial_x)(x + \sum_{i \le j} L_i(x))$. -/
  L_eq : ∀ j : Fin m,
    L j = C (a j) * X * eulerOp (X + ∑ i : Fin m with i ≤ j, L i)

private def chainRecStep {m : ℕ} (a : Fin m → R) :
    ℕ → (Fin m → R) × (Fin (m + 1) → R)
  | 0 => (fun _ ↦ 0, fun _ ↦ 0)
  | 1 => (fun _ ↦ 0, fun _ ↦ 1)
  | n + 2 =>
      let prev := chainRecStep a (n + 1)
      let L : Fin m → R := fun j ↦ a j * (((n + 1 : ℕ) : R) * prev.2 j.succ)
      let G : Fin (m + 1) → R := fun j ↦ ∑ i : Fin m with i.succ ≤ j, L i
      (L, G)

/-- Coefficient $[x^n] L_j^{\mathrm{chain}}(x)$ of the $j$-th chain outer-label series. -/
def chainOuterCoeff {m : ℕ} (a : Fin m → R) (j : Fin m) (n : ℕ) : R :=
  (chainRecStep a n).1 j

/-- Coefficient $[x^n] \gamma_j^{\mathrm{chain}}(x)$ of the $j$-th cumulative chain stage
series. -/
def chainStageCoeff {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) (n : ℕ) : R :=
  (chainRecStep a n).2 j

/-- Coefficient $[x^n] \gamma_{\mathrm{chain}}(x)$ of the chain anomalous dimension. -/
def chainAnomalousDimCoeff {m : ℕ} (a : Fin m → R) (n : ℕ) : R :=
  chainStageCoeff a (Fin.last m) n

theorem chainAnomalousDimCoeff_def {m : ℕ} (a : Fin m → R) (n : ℕ) :
    chainAnomalousDimCoeff a n = chainStageCoeff a (Fin.last m) n := by rfl

@[simp]
theorem chainOuterCoeff_zero {m : ℕ} (a : Fin m → R) (j : Fin m) :
    chainOuterCoeff a j 0 = 0 := by rfl

@[simp]
theorem chainOuterCoeff_one {m : ℕ} (a : Fin m → R) (j : Fin m) :
    chainOuterCoeff a j 1 = 0 := by rfl

@[simp]
theorem chainStageCoeff_zero {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    chainStageCoeff a j 0 = 0 := by rfl

@[simp]
theorem chainStageCoeff_one {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    chainStageCoeff a j 1 = 1 := by rfl

@[simp]
theorem chainAnomalousDimCoeff_zero {m : ℕ} (a : Fin m → R) :
    chainAnomalousDimCoeff a 0 = 0 := by rfl

@[simp]
theorem chainAnomalousDimCoeff_one {m : ℕ} (a : Fin m → R) :
    chainAnomalousDimCoeff a 1 = 1 := by rfl

theorem chainOuterCoeff_add_two {m : ℕ} (a : Fin m → R) (j : Fin m) (n : ℕ) :
    chainOuterCoeff a j (n + 2) =
      a j * (((n + 1 : ℕ) : R) * chainStageCoeff a j.succ (n + 1)) := by rfl

theorem chainStageCoeff_add_two {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) (n : ℕ) :
    chainStageCoeff a j (n + 2) =
      ∑ i : Fin m with i.succ ≤ j, chainOuterCoeff a i (n + 2) := by rfl

theorem chainStageCoeff_zero_stage {m : ℕ} (a : Fin m → R) (n : ℕ) :
    chainStageCoeff a 0 n = if n = 1 then 1 else 0 := by
  rcases n with _ | _ | n
  · simp
  · simp
  · rw [chainStageCoeff_add_two]
    simp [Fin.succ_ne_zero]

/-- Ring-homomorphism naturality of the chain anomalous-dimension coefficients. -/
theorem map_chainAnomalousDimCoeff {S : Type*} [CommRing S] (f : R →+* S) {m : ℕ}
    (a : Fin m → R) (n : ℕ) :
    f (chainAnomalousDimCoeff a n) = chainAnomalousDimCoeff (fun i ↦ f (a i)) n := by
  suffices hboth : ∀ n : ℕ,
      (∀ j : Fin m, f (chainOuterCoeff a j n) = chainOuterCoeff (fun i ↦ f (a i)) j n) ∧
      (∀ j : Fin (m + 1),
        f (chainStageCoeff a j n) = chainStageCoeff (fun i ↦ f (a i)) j n) from
    (hboth n).2 (Fin.last m)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · have hL : ∀ j : Fin m, f (chainOuterCoeff a j (k + 2)) =
          chainOuterCoeff (fun i ↦ f (a i)) j (k + 2) := fun j ↦ by
        rw [chainOuterCoeff_add_two, chainOuterCoeff_add_two, map_mul, map_mul, map_natCast,
          ih.2 j.succ]
      refine ⟨hL, fun j ↦ ?_⟩
      rw [chainStageCoeff_add_two, chainStageCoeff_add_two, map_sum]
      exact sum_congr rfl fun i _ ↦ hL i

/-- The $j$-th outer-label formal power series $L_j^{\mathrm{chain}}(x)$ of the chain
approximation. -/
def chainOuterSeries {m : ℕ} (a : Fin m → R) (j : Fin m) : PowerSeries R :=
  mk (chainOuterCoeff a j)

/-- The $j$-th cumulative stage formal power series $\gamma_j^{\mathrm{chain}}(x)$ of the chain
approximation. -/
def chainStageSeries {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) : PowerSeries R :=
  mk (chainStageCoeff a j)

/-- The formal power series anomalous dimension $\gamma_{\mathrm{chain}}(x)$ solving the
$m$-parameter chain linear differential system. -/
def chainAnomalousDim {m : ℕ} (a : Fin m → R) : PowerSeries R :=
  chainStageSeries a (Fin.last m)

theorem chainOuterSeries_def {m : ℕ} (a : Fin m → R) (j : Fin m) :
    chainOuterSeries a j = mk (chainOuterCoeff a j) := by rfl

theorem chainStageSeries_def {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    chainStageSeries a j = mk (chainStageCoeff a j) := by rfl

theorem chainAnomalousDim_def {m : ℕ} (a : Fin m → R) :
    chainAnomalousDim a = chainStageSeries a (Fin.last m) := by rfl

@[simp]
theorem coeff_chainOuterSeries {m : ℕ} (a : Fin m → R) (j : Fin m) (n : ℕ) :
    coeff n (chainOuterSeries a j) = chainOuterCoeff a j n := coeff_mk n _

@[simp]
theorem coeff_chainStageSeries {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) (n : ℕ) :
    coeff n (chainStageSeries a j) = chainStageCoeff a j n := coeff_mk n _

@[simp]
theorem coeff_chainAnomalousDim {m : ℕ} (a : Fin m → R) (n : ℕ) :
    coeff n (chainAnomalousDim a) = chainAnomalousDimCoeff a n := by
  rw [chainAnomalousDim_def, coeff_chainStageSeries, chainAnomalousDimCoeff_def]

@[simp]
theorem constantCoeff_chainOuterSeries {m : ℕ} (a : Fin m → R) (j : Fin m) :
    constantCoeff (chainOuterSeries a j) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_chainOuterSeries, chainOuterCoeff_zero]

@[simp]
theorem constantCoeff_chainStageSeries {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    constantCoeff (chainStageSeries a j) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_chainStageSeries, chainStageCoeff_zero]

@[simp]
theorem constantCoeff_chainAnomalousDim {m : ℕ} (a : Fin m → R) :
    constantCoeff (chainAnomalousDim a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_chainAnomalousDim, chainAnomalousDimCoeff_zero]

@[simp]
theorem chainStageSeries_zero {m : ℕ} (a : Fin m → R) :
    chainStageSeries a 0 = X := by
  ext n; rw [coeff_chainStageSeries, chainStageCoeff_zero_stage, coeff_X]

theorem chainStageSeries_eq_X_add_sum {m : ℕ} (a : Fin m → R) (j : Fin (m + 1)) :
    chainStageSeries a j = X + ∑ i : Fin m with i.succ ≤ j, chainOuterSeries a i := by
  ext (_ | _ | n)
  · simp
  · simp
  · rw [coeff_chainStageSeries, map_add, coeff_X, ite_eq_right_iff.mpr fun h ↦ by omega,
      zero_add, map_sum, chainStageCoeff_add_two]
    exact sum_congr rfl fun i _ ↦ (coeff_chainOuterSeries a i (n + 2)).symm

theorem chainStageSeries_succ_sub {m : ℕ} (a : Fin m → R) (j : Fin m) :
    chainStageSeries a j.succ - chainStageSeries a j.castSucc = chainOuterSeries a j := by
  rw [chainStageSeries_eq_X_add_sum a j.succ, chainStageSeries_eq_X_add_sum a j.castSucc]
  have hsplit : ({i : Fin m | i.succ ≤ j.succ} : Finset (Fin m)) =
      insert j ({i : Fin m | i.succ ≤ j.castSucc} : Finset (Fin m)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.val_succ,
      Fin.val_castSucc, Fin.ext_iff]
    omega
  have hjnot : j ∉ ({i : Fin m | i.succ ≤ j.castSucc} : Finset (Fin m)) := by
    simp [Fin.le_def, Fin.val_castSucc]
  rw [hsplit, sum_insert hjnot]; abel

theorem chainOuterSeries_eq {m : ℕ} (a : Fin m → R) (j : Fin m) :
    chainOuterSeries a j = C (a j) * X * eulerOp (chainStageSeries a j.succ) := by
  ext (_ | _ | n)
  · simp
  · rw [coeff_chainOuterSeries, chainOuterCoeff_one, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
      coeff_eulerOp, Nat.cast_zero, zero_mul, mul_zero]
  · rw [coeff_chainOuterSeries, chainOuterCoeff_add_two, mul_assoc, coeff_C_mul,
      coeff_succ_X_mul, coeff_eulerOp, coeff_chainStageSeries]

/-- `(chainAnomalousDim a, chainOuterSeries a)` solves the $m$-parameter chain differential system.
-/
theorem isChainSolution_chainAnomalousDim {m : ℕ} (a : Fin m → R) :
    IsChainSolution a (chainAnomalousDim a) (chainOuterSeries a) where
  constantCoeff_γ := constantCoeff_chainAnomalousDim a
  constantCoeff_L := constantCoeff_chainOuterSeries a
  γ_eq := by
    rw [chainAnomalousDim_def, chainStageSeries_eq_X_add_sum]
    congr 1
    have hfilter : ({i : Fin m | i.succ ≤ Fin.last m} : Finset (Fin m)) = Finset.univ := by
      ext i; simp [Fin.le_last]
    rw [hfilter]
  L_eq j := by
    rw [chainOuterSeries_eq, chainStageSeries_eq_X_add_sum]
    have hfilter : ({i : Fin m | i.succ ≤ j.succ} : Finset (Fin m)) =
        ({i : Fin m | i ≤ j} : Finset (Fin m)) := by
      ext i; simp [Fin.succ_le_succ_iff]
    rw [hfilter]

/-- Uniqueness of the zero-constant-term power series solution to the $m$-parameter chain linear
differential system. -/
theorem eq_chainAnomalousDim_of_isChainSolution {m : ℕ} {a : Fin m → R} {γ : PowerSeries R}
    {L : Fin m → PowerSeries R} (h : IsChainSolution a γ L) :
    γ = chainAnomalousDim a ∧ L = chainOuterSeries a := by
  have hmain : ∀ n : ℕ,
      coeff n γ = chainAnomalousDimCoeff a n ∧
      ∀ j : Fin m, coeff n (L j) = chainOuterCoeff a j n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | n
      · exact ⟨by rw [coeff_zero_eq_constantCoeff, h.constantCoeff_γ, chainAnomalousDimCoeff_zero],
          fun j ↦ by rw [coeff_zero_eq_constantCoeff, h.constantCoeff_L j, chainOuterCoeff_zero]⟩
      · have hL1 : ∀ j : Fin m, coeff 1 (L j) = 0 := fun j ↦ by
          rw [h.L_eq j, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_eulerOp, Nat.cast_zero,
            zero_mul, mul_zero]
        refine ⟨?_, fun j ↦ by rw [hL1 j, chainOuterCoeff_one]⟩
        rw [h.γ_eq, map_add, coeff_X, ite_eq_left_iff.mpr fun h1 ↦ absurd rfl h1, map_sum,
          sum_eq_zero fun j _ ↦ hL1 j, add_zero, chainAnomalousDimCoeff_one]
      · have hLn : ∀ j : Fin m, coeff (n + 2) (L j) = chainOuterCoeff a j (n + 2) := fun j ↦ by
          have h1 := congrArg (coeff (n + 2)) (h.L_eq j)
          have h2 := congrArg (coeff (n + 2)) ((isChainSolution_chainAnomalousDim a).L_eq j)
          rw [coeff_chainOuterSeries] at h2
          rw [h1, h2, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_eulerOp,
            mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_eulerOp]
          congr 2
          simp only [map_add, map_sum, coeff_chainOuterSeries]
          congr 1
          exact sum_congr rfl fun i _ ↦ (ih (n + 1) (by omega)).2 i
        refine ⟨?_, hLn⟩
        have hγ1 := congrArg (coeff (n + 2)) h.γ_eq
        have hγ2 := congrArg (coeff (n + 2)) (isChainSolution_chainAnomalousDim a).γ_eq
        rw [coeff_chainAnomalousDim] at hγ2
        rw [hγ1, hγ2, map_add, map_add, map_sum, map_sum]
        congr 1
        exact sum_congr rfl fun k _ ↦ by rw [hLn k, coeff_chainOuterSeries]
  exact ⟨PowerSeries.ext fun n ↦ by rw [(hmain n).1, coeff_chainAnomalousDim],
    funext fun j ↦ PowerSeries.ext fun n ↦ by rw [(hmain n).2 j, coeff_chainOuterSeries]⟩

/-- Existence and uniqueness of the zero-constant-term formal power series solution to the
$m$-parameter chain linear differential system. -/
theorem existsUnique_chainSolution {m : ℕ} (a : Fin m → R) :
    ∃! p : PowerSeries R × (Fin m → PowerSeries R), IsChainSolution a p.1 p.2 :=
  ⟨(chainAnomalousDim a, chainOuterSeries a), isChainSolution_chainAnomalousDim a,
    fun ⟨_, _⟩ h ↦ Prod.ext (eq_chainAnomalousDim_of_isChainSolution h).1
      (eq_chainAnomalousDim_of_isChainSolution h).2⟩

/-- Single linear differential operator $f \mapsto f - a x (x \partial_x) f$ for the chain
approximation. -/
noncomputable def chainStepOp (a : R) (f : PowerSeries R) : PowerSeries R :=
  f - C a * X * eulerOp f

theorem chainStepOp_def (a : R) (f : PowerSeries R) :
    chainStepOp a f = f - C a * X * eulerOp f := by rfl

@[simp]
theorem coeff_chainStepOp (n : ℕ) (a : R) (f : PowerSeries R) :
    coeff n (chainStepOp a f) = coeff n f - a * coeff n (X * eulerOp f) := by
  rw [chainStepOp_def, map_sub, mul_assoc, coeff_C_mul]

/-- Ordered linear operator product $\prod_{j=1}^m [1 - a_j x (x\partial_x)] f(x)$ applied from
$j = m$ down to $j = 1$. -/
noncomputable def chainLinearODEChain : ∀ {m : ℕ}, (Fin m → R) → PowerSeries R → PowerSeries R
  | 0, _, f => f
  | m + 1, a, f =>
      chainLinearODEChain (fun i : Fin m ↦ a i.castSucc) (chainStepOp (a (Fin.last m)) f)

@[simp]
theorem chainLinearODEChain_zero (a : Fin 0 → R) (f : PowerSeries R) :
    chainLinearODEChain a f = f := by rfl

theorem chainLinearODEChain_succ {m : ℕ} (a : Fin (m + 1) → R) (f : PowerSeries R) :
    chainLinearODEChain a f =
      chainLinearODEChain (fun i : Fin m ↦ a i.castSucc) (chainStepOp (a (Fin.last m)) f) := by
  rfl

theorem chainStepOp_chainStageSeries_succ {m : ℕ} (a : Fin m → R) (j : Fin m) :
    chainStepOp (a j) (chainStageSeries a j.succ) = chainStageSeries a j.castSucc := by
  rw [chainStepOp_def, ← chainOuterSeries_eq, ← chainStageSeries_succ_sub]
  abel

/-- Combined $m$-th order linear ODE for the chain approximation:
$\prod_{j=1}^m [1 - a_j x (x \partial_x)] \gamma_{\mathrm{chain}}(x) = x$. -/
theorem chainLinearODEChain_chainAnomalousDim {m : ℕ} (a : Fin m → R) :
    chainLinearODEChain a (chainAnomalousDim a) = X := by
  suffices hstage : ∀ (k : ℕ) (hk : k ≤ m),
      chainLinearODEChain (fun i : Fin k ↦ a ⟨i.1, by omega⟩)
        (chainStageSeries a ⟨k, by omega⟩) = X by
    simpa [chainAnomalousDim_def, Fin.last] using hstage m le_rfl
  intro k hk
  induction k with
  | zero => simp [chainLinearODEChain_zero]
  | succ k ih =>
    rw [chainLinearODEChain_succ]
    have hstep : chainStepOp (a ⟨k, by omega⟩) (chainStageSeries a ⟨k + 1, by omega⟩) =
        chainStageSeries a ⟨k, by omega⟩ :=
      chainStepOp_chainStageSeries_succ a ⟨k, by omega⟩
    change chainLinearODEChain (fun i : Fin k ↦ a ⟨i.1, by omega⟩)
      (chainStepOp (a ⟨k, by omega⟩) (chainStageSeries a ⟨k + 1, by omega⟩)) = X
    rw [hstep]
    exact ih (by omega)

end ChainSystem

/-! ### Single-Parameter Chain Specialization and Erratum Counterexample -/

section ChainOneParameterAndErratum

variable {R : Type*} [CommRing R]

/-- Single-parameter ($m = 1$) chain step equation
$[1 - a_1 x (x\partial_x)] \gamma_{\mathrm{chain}} = x$. -/
theorem chainAnomalousDim_one_stepOp (a₁ : R) :
    chainStepOp a₁ (chainAnomalousDim (![a₁] : Fin 1 → R)) = X := by
  simpa [chainLinearODEChain_succ] using chainLinearODEChain_chainAnomalousDim (![a₁] : Fin 1 → R)

/-- Single-parameter ($m = 1$) linear ODE
$\gamma_{\mathrm{chain}}(x) - a_1 x^2 \gamma_{\mathrm{chain}}'(x) = x$. -/
theorem chainAnomalousDim_one_ode (a₁ : R) :
    chainAnomalousDim (![a₁] : Fin 1 → R) -
      C a₁ * X ^ 2 * derivative (chainAnomalousDim (![a₁] : Fin 1 → R)) = X := by
  have h := chainAnomalousDim_one_stepOp a₁
  rw [chainStepOp_def, eulerOp_def] at h
  simpa [pow_two, mul_assoc] using h

theorem coeff_zero_chainAnomalousDim_one (a₁ : R) :
    coeff 0 (chainAnomalousDim (![a₁] : Fin 1 → R)) = 0 := by
  simp

theorem coeff_one_chainAnomalousDim_one (a₁ : R) :
    coeff 1 (chainAnomalousDim (![a₁] : Fin 1 → R)) = 1 := by
  simp

theorem coeff_chainAnomalousDim_one_add_two (a₁ : R) (n : ℕ) :
    coeff (n + 2) (chainAnomalousDim (![a₁] : Fin 1 → R)) =
      a₁ * ((n + 1 : ℕ) : R) * coeff (n + 1) (chainAnomalousDim (![a₁] : Fin 1 → R)) := by
  have h := congrArg (coeff (n + 2)) (chainAnomalousDim_one_ode a₁)
  rw [map_sub, coeff_X, ite_eq_right_iff.mpr fun h0 ↦ by omega, sub_eq_zero,
    mul_assoc, coeff_C_mul, coeff_X_pow_mul, coeff_derivative] at h
  rw [h]; push_cast; ring

/-- True difference equation forced by $\gamma - a_1 x^2 \gamma' = x$: for all $n \ge 2$,
$g_n = a_1 (n - 1) g_{n-1}$. -/
theorem coeff_chainAnomalousDim_one_rec (a₁ : R) {n : ℕ} (hn : 2 ≤ n) :
    coeff n (chainAnomalousDim (![a₁] : Fin 1 → R)) =
      a₁ * ((n - 1 : ℕ) : R) * coeff (n - 1) (chainAnomalousDim (![a₁] : Fin 1 → R)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [add_comm] using coeff_chainAnomalousDim_one_add_two a₁ k

/-- Explicit $(n - 1)!$ formula for all $n + 1 \ge 1$:
$[x^{n+1}] \gamma_{\mathrm{chain}}(x) = a_1^n n!$. -/
theorem coeff_succ_chainAnomalousDim_one (a₁ : R) (n : ℕ) :
    coeff (n + 1) (chainAnomalousDim (![a₁] : Fin 1 → R)) = a₁ ^ n * (n.factorial : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [coeff_chainAnomalousDim_one_add_two, ih, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    ring

/-- Explicit coefficient formula for $n \ge 1$:
$[x^n] \gamma_{\mathrm{chain}}(x) = a_1^{n-1} (n - 1)!$. -/
theorem coeff_chainAnomalousDim_one (a₁ : R) {n : ℕ} (hn : 1 ≤ n) :
    coeff n (chainAnomalousDim (![a₁] : Fin 1 → R)) =
      a₁ ^ (n - 1) * ((n - 1).factorial : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using coeff_succ_chainAnomalousDim_one a₁ k

/-- Real $m = 1, a_1 = 1$ chain anomalous dimension $\gamma_{\mathrm{chain}}(x) \in
\mathbb{R}\llbracket x \rrbracket$. -/
noncomputable def chainAnomalousDim_one : PowerSeries ℝ :=
  chainAnomalousDim (![(1 : ℝ)] : Fin 1 → ℝ)

theorem chainAnomalousDim_one_def :
    chainAnomalousDim_one = chainAnomalousDim (![(1 : ℝ)] : Fin 1 → ℝ) := by rfl

/-- At $m = 1, a_1 = 1$ over $\mathbb{R}$, $\gamma_{\mathrm{chain}}(x) = \sum_{n \ge 1} (n - 1)! \,
x^n = f_{\mathrm{fac}}(x)$. -/
theorem chainAnomalousDim_one_eq_factorialSeries :
    chainAnomalousDim_one = factorialSeries := by
  ext n
  rw [chainAnomalousDim_one_def, coeff_factorialSeries]
  rcases n with _ | n
  · simp
  · rw [ite_eq_right (Nat.succ_ne_zero n), coeff_succ_chainAnomalousDim_one, one_pow, one_mul]
    simp

/-- Sequence defined by the Section 3.1.2 erratum recurrence $g_n = a_1 n g_{n-1}$ for $n \ge 2$
with $g_1 = 1$. -/
def printedChainErratumSeq (a₁ : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => a₁ * ((n + 2 : ℕ) : R) * printedChainErratumSeq a₁ (n + 1)

@[simp]
theorem printedChainErratumSeq_zero (a₁ : R) : printedChainErratumSeq a₁ 0 = 0 := by rfl

@[simp]
theorem printedChainErratumSeq_one (a₁ : R) : printedChainErratumSeq a₁ 1 = 1 := by rfl

theorem printedChainErratumSeq_add_two (a₁ : R) (n : ℕ) :
    printedChainErratumSeq a₁ (n + 2) =
      a₁ * ((n + 2 : ℕ) : R) * printedChainErratumSeq a₁ (n + 1) := by rfl

theorem printedChainErratumSeq_two (a₁ : R) : printedChainErratumSeq a₁ 2 = 2 * a₁ := by
  rw [printedChainErratumSeq_add_two, printedChainErratumSeq_one]
  push_cast; ring

theorem printedChainErratumSeq_three (a₁ : R) : printedChainErratumSeq a₁ 3 = 6 * a₁ ^ 2 := by
  rw [printedChainErratumSeq_add_two, printedChainErratumSeq_two]
  push_cast; ring

theorem coeff_two_chainAnomalousDim_one (a₁ : R) :
    coeff 2 (chainAnomalousDim (![a₁] : Fin 1 → R)) = a₁ := by
  simpa using coeff_succ_chainAnomalousDim_one a₁ 1

/-- Erratum counterexample (Section 3.1.2): for every $a_1 \ne 0$, the true quadratic coefficient
$a_1$ disagrees with the printed recurrence value $2a_1$. -/
theorem coeff_two_chainAnomalousDim_one_ne_printed {a₁ : R} (ha : a₁ ≠ 0) :
    coeff 2 (chainAnomalousDim (![a₁] : Fin 1 → R)) ≠ printedChainErratumSeq a₁ 2 := by
  rw [coeff_two_chainAnomalousDim_one, printedChainErratumSeq_two]
  intro heq
  apply ha
  calc a₁ = 2 * a₁ - a₁ := by ring
    _ = a₁ - a₁ := by rw [← heq]
    _ = 0 := sub_self a₁

/-- Erratum counterexample (Section 3.1.2): for every $a_1 \ne 0$, the formal series generated by
the printed difference equation $g_n = a_1 n g_{n-1}$ fails to solve the chain ODE
$\gamma - a_1 x^2 \gamma' = x$. -/
theorem printedChainErratum_not_ode_solution {a₁ : R} (ha : a₁ ≠ 0) :
    mk (printedChainErratumSeq a₁) -
      C a₁ * X ^ 2 * derivative (mk (printedChainErratumSeq a₁)) ≠ X := by
  intro hode
  have h2 := congrArg (coeff 2) hode
  rw [map_sub, coeff_X, ite_eq_right_iff.mpr fun h ↦ by omega, mul_assoc, coeff_C_mul,
    show (2 : ℕ) = 0 + 2 by rfl, coeff_X_pow_mul, coeff_derivative, coeff_mk, coeff_mk,
    printedChainErratumSeq_two, printedChainErratumSeq_one] at h2
  apply ha
  calc a₁ = (2 * a₁ - a₁ * ((0 : ℕ) + 1 : ℕ) * 1) := by push_cast; ring
    _ = 0 := by simpa using h2

/-- Concrete integer counterexample at $a_1 = 1$: $g_2^{\mathrm{chain}} = 1 \ne 2$. -/
theorem chainErratum_witness_int :
    coeff 2 (chainAnomalousDim (![(1 : ℤ)] : Fin 1 → ℤ)) = 1 ∧
      printedChainErratumSeq (1 : ℤ) 2 = 2 ∧
      coeff 2 (chainAnomalousDim (![(1 : ℤ)] : Fin 1 → ℤ)) ≠ printedChainErratumSeq (1 : ℤ) 2 :=
  ⟨coeff_two_chainAnomalousDim_one (1 : ℤ),
   by simp [printedChainErratumSeq_two],
   coeff_two_chainAnomalousDim_one_ne_printed one_ne_zero⟩

/-- Concrete real counterexample at $a_1 = 1$: $g_2^{\mathrm{chain}} = 1 \ne 2$. -/
theorem chainErratum_witness_real :
    coeff 2 chainAnomalousDim_one = 1 ∧
      printedChainErratumSeq (1 : ℝ) 2 = 2 ∧
      coeff 2 chainAnomalousDim_one ≠ printedChainErratumSeq (1 : ℝ) 2 :=
  ⟨by rw [chainAnomalousDim_one_def, coeff_two_chainAnomalousDim_one],
   by simp [printedChainErratumSeq_two],
   by simpa [chainAnomalousDim_one_def] using
     coeff_two_chainAnomalousDim_one_ne_printed (one_ne_zero : (1 : ℝ) ≠ 0)⟩

end ChainOneParameterAndErratum

/-! ### Factorial Divergence, Complex Borel Integral, and All-Orders Poincaré Expansions -/

section ChainAsymptoticsAndBorel

open MeasureTheory Set Topology

/-- Unconditional factorial divergence $\gamma_{\mathrm{chain}} \in \mathbb{R}^1_0\llbracket x
\rrbracket$ for $m = 1, a_1 = 1$. -/
theorem isFactoriallyDivergent_chainAnomalousDim_one :
    IsFactoriallyDivergent 1 0 chainAnomalousDim_one := by
  rw [chainAnomalousDim_one_eq_factorialSeries]
  exact isFactoriallyDivergent_factorialSeries

/-- Exact asymptotic derivation $\mathcal{A}^1_0 \gamma_{\mathrm{chain}} = 1$ for $m = 1,
a_1 = 1$. -/
theorem asymptoticDeriv_chainAnomalousDim_one :
    asymptoticDeriv 1 0 chainAnomalousDim_one = 1 := by
  rw [chainAnomalousDim_one_eq_factorialSeries]
  exact asymptoticDeriv_factorialSeries

/-- Rate comparison with Yukawa ($\alpha = 2$): because $\alpha_{\mathrm{chain}} = 1 < 2$,
$\gamma_{\mathrm{chain}} \in \mathbb{R}^2_\beta\llbracket x \rrbracket$ with vanishing asymptotic
derivative $\mathcal{A}^2_\beta \gamma_{\mathrm{chain}} = 0$ for every $\beta \in \mathbb{R}$
(its Borel singularity lies twice as far from the origin). -/
theorem isFactoriallyDivergent_two_chainAnomalousDim_one (β : ℝ) :
    IsFactoriallyDivergent 2 β chainAnomalousDim_one :=
  isFactoriallyDivergent_chainAnomalousDim_one.of_lt (by norm_num : (1 : ℝ) < 2)

theorem asymptoticDeriv_two_chainAnomalousDim_one (β : ℝ) :
    asymptoticDeriv 2 β chainAnomalousDim_one = 0 :=
  isFactoriallyDivergent_chainAnomalousDim_one.asymptoticDeriv_eq_zero_of_lt
    (by norm_num : (1 : ℝ) < 2)

/-- Complex Borel-resummed integral $-e^{-1/z} \Gamma(0, -1/z)$ for the $m = 1, a_1 = 1$ chain
anomalous dimension. -/
noncomputable def chainComplex (z : ℂ) : ℂ :=
  -Complex.exp (-1 / z) * Complex.incompleteGamma 0 (-1 / z)

theorem chainComplex_def (z : ℂ) :
    chainComplex z = -Complex.exp (-1 / z) * Complex.incompleteGamma 0 (-1 / z) := by
  rfl

/-- Real-valued Borel-resummed integral $\mathrm{Re}(-e^{-1/x} \Gamma(0, -1/x))$ for the
$m = 1, a_1 = 1$ chain anomalous dimension on $\mathbb{R} \setminus \{0\}$. -/
noncomputable def chainReal (x : ℝ) : ℝ :=
  (chainComplex (x : ℂ)).re

theorem chainReal_def (x : ℝ) : chainReal x = (chainComplex (x : ℂ)).re := by
  rfl

private lemma chainComplex_ofReal_eq_of_neg {x : ℝ} (hx : x < 0) :
    chainComplex (x : ℂ) =
      ((-Real.exp (-1 / x) * Real.upperIncompleteGamma 0 (-1 / x) : ℝ) : ℂ) := by
  have hy : 0 < -1 / x := div_pos_of_neg_of_neg (by norm_num) hx
  have harg : -1 / (x : ℂ) = ((-1 / x : ℝ) : ℂ) := by push_cast; rfl
  have hexp : -Complex.exp (-1 / (x : ℂ)) = ((-Real.exp (-1 / x) : ℝ) : ℂ) := by
    rw [harg, ← Complex.ofReal_exp, ← Complex.ofReal_neg]
  have hgam : Complex.incompleteGamma 0 (-1 / (x : ℂ)) =
      (Real.upperIncompleteGamma 0 (-1 / x) : ℂ) := by
    rw [harg]
    simpa only [Complex.ofReal_zero] using Complex.incompleteGamma_ofReal_eq 0 hy.le
  rw [chainComplex_def, hexp, hgam, ← Complex.ofReal_mul]

/-- For $x < 0$, `chainReal x` reduces to the real Laplace integral
$-e^{-1/x} \Gamma(0, -1/x)$. -/
theorem chainReal_eq_of_neg {x : ℝ} (hx : x < 0) :
    chainReal x = -Real.exp (-1 / x) * Real.upperIncompleteGamma 0 (-1 / x) := by
  rw [chainReal_def, chainComplex_ofReal_eq_of_neg hx, Complex.ofReal_re]

/-- For $x < 0$, `chainComplex (x : ℂ)` is real-valued and equals `(chainReal x : ℂ)`. -/
theorem chainComplex_ofReal_neg {x : ℝ} (hx : x < 0) :
    chainComplex (x : ℂ) = (chainReal x : ℂ) := by
  rw [chainComplex_ofReal_eq_of_neg hx, chainReal_eq_of_neg hx]

private lemma chainComplex_ofReal_eq_of_pos {x : ℝ} (hx : 0 < x) :
    chainComplex (x : ℂ) =
      ((Real.exp (-1 / x) * Real.cauchyExpIntegral (1 / x) : ℝ) : ℂ) +
        (Real.pi * Real.exp (-1 / x) : ℝ) * Complex.I := by
  have hy : 0 < 1 / x := one_div_pos.mpr hx
  have harg : -1 / (x : ℂ) = -((1 / x : ℝ) : ℂ) := by push_cast; ring
  have hne : -1 / (x : ℂ) ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero)
    (Complex.ofReal_ne_zero.mpr hx.ne')
  have hexp : -Complex.exp (-1 / (x : ℂ)) = -(Real.exp (-1 / x) : ℂ) := by
    rw [show -1 / (x : ℂ) = ((-1 / x : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp]
  have hgam : Complex.incompleteGamma 0 (-1 / (x : ℂ)) =
      -(Real.cauchyExpIntegral (1 / x) : ℂ) - Real.pi * Complex.I := by
    rw [Complex.incompleteGamma_zero_left hne, harg, Complex.expIntegralE1_ofReal_neg hy]
  rw [chainComplex_def, hexp, hgam]
  push_cast
  ring

/-- For $x > 0$, `chainReal x` equals the Cauchy principal-value Borel integral
$e^{-1/x} \mathrm{Ei}(1/x)$. -/
theorem chainReal_eq_of_pos {x : ℝ} (hx : 0 < x) :
    chainReal x = Real.exp (-1 / x) * Real.cauchyExpIntegral (1 / x) := by
  rw [chainReal_def, chainComplex_ofReal_eq_of_pos hx, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- For $x > 0$, `chainComplex (x : ℂ)` decomposes along the upper branch-cut edge as
`chainReal x + i π e^{-1/x}`. -/
theorem chainComplex_ofReal_pos {x : ℝ} (hx : 0 < x) :
    chainComplex (x : ℂ) = (chainReal x : ℂ) + (Real.pi * Real.exp (-1 / x) : ℝ) * Complex.I := by
  rw [chainComplex_ofReal_eq_of_pos hx, chainReal_eq_of_pos hx]

theorem chainReal_neg {x : ℝ} (hx : x < 0) : chainReal x < 0 := by
  have hy : 0 < -1 / x := div_pos_of_neg_of_neg (by norm_num) hx
  rw [chainReal_eq_of_neg hx]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos _))
    (Real.upperIncompleteGamma_pos_of_pos_right hy)

theorem hasDerivAt_chainReal {x : ℝ} (hx : x < 0) :
    HasDerivAt chainReal ((-x + chainReal x) / x ^ 2) x := by
  have hx_ne : x ≠ 0 := hx.ne
  have hy : 0 < -1 / x := div_pos_of_neg_of_neg (by norm_num) hx
  have hu : HasDerivAt (fun t : ℝ ↦ -1 / t) (1 / x ^ 2) x := by
    have hinv := (hasDerivAt_inv hx_ne).neg
    refine (hinv.congr_deriv (by field_simp [hx_ne])).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ ?_)
    simp [neg_div, one_div]
  have hexp : HasDerivAt (fun t : ℝ ↦ -Real.exp (-1 / t))
      (-Real.exp (-1 / x) * (1 / x ^ 2)) x := by
    have h := ((Real.hasDerivAt_exp (-1 / x)).comp x hu).neg
    exact h.congr_deriv (by ring)
  have hgam : HasDerivAt (fun t : ℝ ↦ Real.upperIncompleteGamma 0 (-1 / t))
      (-((-1 / x) ^ ((0 : ℝ) - 1) * Real.exp (-(-1 / x))) * (1 / x ^ 2)) x :=
    (Real.hasDerivAt_upperIncompleteGamma 0 hy).comp x hu
  have hprod := hexp.mul hgam
  have hev : (fun t : ℝ ↦ -Real.exp (-1 / t) * Real.upperIncompleteGamma 0 (-1 / t)) =ᶠ[𝓝 x]
      chainReal := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with t ht
    exact (chainReal_eq_of_neg ht).symm
  refine (hprod.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hpow : (-1 / x) ^ ((0 : ℝ) - 1) = -x := by
    rw [zero_sub, Real.rpow_neg_one, inv_div]
    field_simp [hx_ne]
  have hexp_cancel : Real.exp (-1 / x) * Real.exp (-(-1 / x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hpow]
  calc (-Real.exp (-1 / x) * (1 / x ^ 2)) * Real.upperIncompleteGamma 0 (-1 / x) +
        (-Real.exp (-1 / x)) *
          (-(-x * Real.exp (-(-1 / x))) * (1 / x ^ 2))
      = (chainReal x - x * (Real.exp (-1 / x) * Real.exp (-(-1 / x)))) / x ^ 2 := by
        rw [chainReal_eq_of_neg hx]; ring
    _ = (-x + chainReal x) / x ^ 2 := by rw [hexp_cancel]; ring

theorem hasDerivAt_chainReal_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt chainReal ((-x + chainReal x) / x ^ 2) x := by
  have hx_ne : x ≠ 0 := hx.ne'
  have hy_ne : 1 / x ≠ 0 := (one_div_pos.mpr hx).ne'
  have hu : HasDerivAt (fun t : ℝ ↦ -1 / t) (1 / x ^ 2) x := by
    have hinv := (hasDerivAt_inv hx_ne).neg
    refine (hinv.congr_deriv (by field_simp [hx_ne])).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ ?_)
    simp [neg_div, one_div]
  have hv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-1 / x ^ 2) x := by
    have hinv := hasDerivAt_inv hx_ne
    refine (hinv.congr_deriv (by field_simp [hx_ne])).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ ?_)
    simp [one_div]
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-1 / t))
      (Real.exp (-1 / x) * (1 / x ^ 2)) x :=
    (Real.hasDerivAt_exp (-1 / x)).comp x hu
  have hei : HasDerivAt (fun t : ℝ ↦ Real.cauchyExpIntegral (1 / t))
      ((Real.exp (1 / x) / (1 / x)) * (-1 / x ^ 2)) x :=
    (Real.hasDerivAt_cauchyExpIntegral hy_ne).comp x hv
  have hprod := hexp.mul hei
  have hev : (fun t : ℝ ↦ Real.exp (-1 / t) * Real.cauchyExpIntegral (1 / t)) =ᶠ[𝓝 x]
      chainReal := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact (chainReal_eq_of_pos ht).symm
  refine (hprod.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hexp_cancel : Real.exp (-1 / x) * Real.exp (1 / x) = 1 := by
    rw [← Real.exp_add, show -1 / x + 1 / x = 0 by ring, Real.exp_zero]
  rw [chainReal_eq_of_pos hx]
  calc (Real.exp (-1 / x) * (1 / x ^ 2)) * Real.cauchyExpIntegral (1 / x) +
        Real.exp (-1 / x) * ((Real.exp (1 / x) / (1 / x)) * (-1 / x ^ 2))
      = Real.exp (-1 / x) * Real.cauchyExpIntegral (1 / x) / x ^ 2 -
          (Real.exp (-1 / x) * Real.exp (1 / x)) * (x / x ^ 2) := by
        field_simp [hx_ne]; ring
    _ = (-x + Real.exp (-1 / x) * Real.cauchyExpIntegral (1 / x)) / x ^ 2 := by
        rw [hexp_cancel, one_mul]; ring

/-- For every $x \ne 0$, `chainReal` solves the $m = 1, a_1 = 1$ chain linear ODE
$y(x) - x^2 y'(x) = x$. -/
theorem chainReal_ode {x : ℝ} (hx : x ≠ 0) :
    chainReal x - x ^ 2 * deriv chainReal x = x := by
  rcases hx.lt_or_gt with hx_neg | hx_pos
  · rw [(hasDerivAt_chainReal hx_neg).deriv]
    field_simp [hx]
    ring
  · rw [(hasDerivAt_chainReal_pos hx_pos).deriv]
    field_simp [hx]
    ring

/-- For every non-real $z \in \mathbb{C}$ (`z.im ≠ 0`), `chainComplex` solves the complex
$m = 1, a_1 = 1$ chain linear ODE $y(z) - z^2 y'(z) = z$. -/
theorem chainComplex_ode {z : ℂ} (hz : z.im ≠ 0) :
    chainComplex z - z ^ 2 * deriv chainComplex z = z := by
  have hz_ne : z ≠ 0 := fun h ↦ hz (by simp [h])
  have hslit : -1 / z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    rw [neg_div, one_div, Complex.neg_im, Complex.inv_im]
    simp [hz, hz_ne]
  have hu : HasDerivAt (fun t : ℂ ↦ -1 / t) (1 / z ^ 2) z := by
    have hinv := (hasDerivAt_inv hz_ne).neg
    refine (hinv.congr_deriv (by field_simp [hz_ne])).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ ?_)
    simp [neg_div, one_div]
  have hexp : HasDerivAt (fun t : ℂ ↦ -Complex.exp (-1 / t))
      (-Complex.exp (-1 / z) * (1 / z ^ 2)) z := by
    have h := ((Complex.hasDerivAt_exp (-1 / z)).comp z hu).neg
    exact h.congr_deriv (by ring)
  have hgam : HasDerivAt (fun t : ℂ ↦ Complex.incompleteGamma 0 (-1 / t))
      (-((-1 / z) ^ ((0 : ℂ) - 1) * Complex.exp (-(-1 / z))) * (1 / z ^ 2)) z :=
    (Complex.hasDerivAt_incompleteGamma_right 0 hslit).comp z hu
  have hderiv : HasDerivAt chainComplex ((-z + chainComplex z) / z ^ 2) z := by
    refine ((hexp.mul hgam).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      ?_
    have hpow : (-1 / z) ^ ((0 : ℂ) - 1) = -z := by
      rw [zero_sub, Complex.cpow_neg_one, inv_div]
      field_simp [hz_ne]
    have hexp_cancel : Complex.exp (-1 / z) * Complex.exp (-(-1 / z)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [chainComplex_def, hpow]
    calc (-Complex.exp (-1 / z) * (1 / z ^ 2)) * Complex.incompleteGamma 0 (-1 / z) +
          (-Complex.exp (-1 / z)) * (-(-z * Complex.exp (-(-1 / z))) * (1 / z ^ 2))
        = (chainComplex z - z * (Complex.exp (-1 / z) * Complex.exp (-(-1 / z)))) / z ^ 2 := by
          rw [chainComplex_def]; ring
      _ = (-z + chainComplex z) / z ^ 2 := by rw [hexp_cancel]; ring
  rw [hderiv.deriv]
  field_simp [hz_ne]
  ring

private lemma tendsto_incompleteGamma_zero_upper {w : ℝ → ℂ} {y : ℝ} (hy : 0 < y)
    (hw_lim : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 (-((y : ℂ)))))
    (hw_im : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ (w ε).im)
    (hw_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), w ε ≠ 0) :
    Tendsto (fun ε : ℝ ↦ Complex.incompleteGamma 0 (w ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (-(Real.cauchyExpIntegral y : ℂ) - Real.pi * Complex.I)) := by
  have hz_re : (-((y : ℂ))).re < 0 := by simpa using neg_lt_zero.mpr hy
  have hz_im : (-((y : ℂ))).im = 0 := by simp
  have hw_within : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝[{z : ℂ | 0 ≤ z.im}] (-((y : ℂ)))) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw_lim, hw_im⟩
  have hlog : Tendsto (fun ε : ℝ ↦ Complex.log (w ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.log (-((y : ℂ))))) :=
    (Complex.continuousWithinAt_log_of_re_neg_of_im_zero hz_re hz_im).tendsto.comp hw_within
  have hser : Tendsto (fun ε : ℝ ↦ SiegelShidlovsky.complexExpIntegralSeries (-w ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (SiegelShidlovsky.complexExpIntegralSeries (-(-((y : ℂ)))))) :=
    ((SiegelShidlovsky.differentiable_complexExpIntegralSeries.continuous.comp
      continuous_neg).continuousAt.tendsto).comp hw_lim
  have hlim : Tendsto
      (fun ε : ℝ ↦ -(Real.eulerMascheroniConstant : ℂ) - Complex.log (w ε) -
        SiegelShidlovsky.complexExpIntegralSeries (-w ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (Complex.expIntegralE1 (-((y : ℂ))))) := by
    rw [Complex.expIntegralE1_apply]
    exact ((tendsto_const_nhds.sub hlog).sub hser)
  rw [Complex.expIntegralE1_ofReal_neg hy] at hlim
  refine hlim.congr' (hw_ne.mono fun ε hε ↦ ?_)
  dsimp only
  rw [Complex.incompleteGamma_zero_left hε, Complex.expIntegralE1_apply]

private lemma tendsto_incompleteGamma_zero_lower {w : ℝ → ℂ} {y : ℝ} (hy : 0 < y)
    (hw_lim : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 (-((y : ℂ)))))
    (hw_im : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (w ε).im < 0)
    (hw_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), w ε ≠ 0) :
    Tendsto (fun ε : ℝ ↦ Complex.incompleteGamma 0 (w ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (-(Real.cauchyExpIntegral y : ℂ) + Real.pi * Complex.I)) := by
  have hz_re : (-((y : ℂ))).re < 0 := by simpa using neg_lt_zero.mpr hy
  have hz_im : (-((y : ℂ))).im = 0 := by simp
  have hw_within : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝[{z : ℂ | z.im < 0}] (-((y : ℂ)))) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw_lim, hw_im⟩
  have hnorm_lim : Tendsto (fun ε : ℝ ↦ ‖w ε‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖-((y : ℂ))‖) :=
    (continuous_norm.continuousAt.tendsto).comp hw_lim
  have hnorm_eq : ‖-((y : ℂ))‖ = y := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hy.le]
  have hlog_norm : Tendsto (fun ε : ℝ ↦ Real.log ‖w ε‖) (𝓝[>] (0 : ℝ)) (𝓝 (Real.log y)) := by
    rw [← hnorm_eq]
    exact (Real.continuousAt_log (by rw [hnorm_eq]; exact hy.ne')).tendsto.comp hnorm_lim
  have harg : Tendsto (fun ε : ℝ ↦ (w ε).arg) (𝓝[>] (0 : ℝ)) (𝓝 (-Real.pi)) :=
    (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hz_re hz_im).comp hw_within
  have hlog : Tendsto (fun ε : ℝ ↦ Complex.log (w ε)) (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.log y : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)) := by
    have hsum := (Complex.continuous_ofReal.continuousAt.tendsto.comp hlog_norm).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp harg).mul
        (tendsto_const_nhds (x := Complex.I)))
    refine hsum.congr fun ε ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← Complex.log_re, ← Complex.log_im, Complex.re_add_im]
  have hser : Tendsto (fun ε : ℝ ↦ SiegelShidlovsky.complexExpIntegralSeries (-w ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (SiegelShidlovsky.complexExpIntegralSeries (y : ℂ))) := by
    have h : Tendsto (fun ε : ℝ ↦ SiegelShidlovsky.complexExpIntegralSeries (-w ε))
        (𝓝[>] (0 : ℝ)) (𝓝 (SiegelShidlovsky.complexExpIntegralSeries (-(-((y : ℂ)))))) :=
      ((SiegelShidlovsky.differentiable_complexExpIntegralSeries.continuous.comp
        continuous_neg).continuousAt (x := -((y : ℂ)))).tendsto.comp hw_lim
    rwa [neg_neg] at h
  have hlim : Tendsto
      (fun ε : ℝ ↦ -(Real.eulerMascheroniConstant : ℂ) - Complex.log (w ε) -
        SiegelShidlovsky.complexExpIntegralSeries (-w ε))
      (𝓝[>] (0 : ℝ))
      (𝓝 (-(Real.eulerMascheroniConstant : ℂ) -
        ((Real.log y : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I) -
        SiegelShidlovsky.complexExpIntegralSeries (y : ℂ))) :=
    (tendsto_const_nhds.sub hlog).sub hser
  have htarget : -(Real.eulerMascheroniConstant : ℂ) -
      ((Real.log y : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I) -
      SiegelShidlovsky.complexExpIntegralSeries (y : ℂ) =
      -(Real.cauchyExpIntegral y : ℂ) + Real.pi * Complex.I := by
    rw [SiegelShidlovsky.complexExpIntegralSeries_ofReal, Real.cauchyExpIntegral_of_ne_zero hy.ne',
      abs_of_pos hy]
    push_cast
    ring
  rw [htarget] at hlim
  refine hlim.congr' (hw_ne.mono fun ε hε ↦ ?_)
  dsimp only
  rw [Complex.incompleteGamma_zero_left hε, Complex.expIntegralE1_apply]

/-- Upper branch-cut boundary limit ($x > 0$, $\varepsilon \to 0^+$):
$-e^{-1/x} \Gamma(0, -1/x + i\varepsilon) \to \mathrm{chainReal}(x) + i \pi e^{-1/x}$. -/
theorem tendsto_chainComplex_upper_limit {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun ε : ℝ ↦ -Complex.exp (-1 / (x : ℂ)) *
        Complex.incompleteGamma 0 (-1 / (x : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((chainReal x : ℂ) + (Real.pi * Real.exp (-1 / x) : ℝ) * Complex.I)) := by
  have hy : 0 < 1 / x := one_div_pos.mpr hx
  let w : ℝ → ℂ := fun ε ↦ -1 / (x : ℂ) + (ε : ℂ) * Complex.I
  have hw_lim : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 (-((1 / x : ℝ) : ℂ))) := by
    have hc : Continuous (fun ε : ℝ ↦ -1 / (x : ℂ) + (ε : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [w, show -1 / (x : ℂ) = -((1 / x : ℝ) : ℂ) by push_cast; ring] using ht
  have hw_im : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ (w ε).im := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp [w, hε.le]
  have hw_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), w ε ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    intro h0
    have him := congr_arg Complex.im h0
    simp [w] at him
    linarith
  have hgam := tendsto_incompleteGamma_zero_upper hy hw_lim hw_im hw_ne
  have hmul := tendsto_const_nhds (x := -Complex.exp (-1 / (x : ℂ))).mul hgam
  have hval : -Complex.exp (-1 / (x : ℂ)) *
      (-(Real.cauchyExpIntegral (1 / x) : ℂ) - Real.pi * Complex.I) =
      (chainReal x : ℂ) + (Real.pi * Real.exp (-1 / x) : ℝ) * Complex.I := by
    have hexp : -Complex.exp (-1 / (x : ℂ)) = -(Real.exp (-1 / x) : ℂ) := by
      rw [show -1 / (x : ℂ) = ((-1 / x : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp]
    rw [hexp, chainReal_eq_of_pos hx]
    push_cast
    ring
  rwa [hval] at hmul

/-- Lower branch-cut boundary limit ($x > 0$, $\varepsilon \to 0^+$):
$-e^{-1/x} \Gamma(0, -1/x - i\varepsilon) \to \mathrm{chainReal}(x) - i \pi e^{-1/x}$. -/
theorem tendsto_chainComplex_lower_limit {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun ε : ℝ ↦ -Complex.exp (-1 / (x : ℂ)) *
        Complex.incompleteGamma 0 (-1 / (x : ℂ) - (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((chainReal x : ℂ) - (Real.pi * Real.exp (-1 / x) : ℝ) * Complex.I)) := by
  have hy : 0 < 1 / x := one_div_pos.mpr hx
  let w : ℝ → ℂ := fun ε ↦ -1 / (x : ℂ) - (ε : ℂ) * Complex.I
  have hw_lim : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 (-((1 / x : ℝ) : ℂ))) := by
    have hc : Continuous (fun ε : ℝ ↦ -1 / (x : ℂ) - (ε : ℂ) * Complex.I) :=
      continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [w, show -1 / (x : ℂ) = -((1 / x : ℝ) : ℂ) by push_cast; ring] using ht
  have hw_im : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (w ε).im < 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp [w, hε]
  have hw_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), w ε ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    intro h0
    have him := congr_arg Complex.im h0
    simp [w] at him
    linarith
  have hgam := tendsto_incompleteGamma_zero_lower hy hw_lim hw_im hw_ne
  have hmul := tendsto_const_nhds (x := -Complex.exp (-1 / (x : ℂ))).mul hgam
  have hval : -Complex.exp (-1 / (x : ℂ)) *
      (-(Real.cauchyExpIntegral (1 / x) : ℂ) + Real.pi * Complex.I) =
      (chainReal x : ℂ) - (Real.pi * Real.exp (-1 / x) : ℝ) * Complex.I := by
    have hexp : -Complex.exp (-1 / (x : ℂ)) = -(Real.exp (-1 / x) : ℂ) := by
      rw [show -1 / (x : ℂ) = ((-1 / x : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp]
    rw [hexp, chainReal_eq_of_pos hx]
    push_cast
    ring
  rwa [hval] at hmul

private noncomputable def chainRem (m : ℕ) (y : ℝ) : ℝ :=
  (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) * Real.exp y * Real.upperIncompleteGamma (-(m : ℝ)) y

private lemma chainRem_zero {x : ℝ} (hx : x < 0) : chainRem 0 (-1 / x) = chainReal x := by
  rw [chainRem, chainReal_eq_of_neg hx]
  simp

private lemma chainRem_succ (m : ℕ) {x : ℝ} (hx : x < 0) :
    chainRem m (-1 / x) = (m.factorial : ℝ) * x ^ (m + 1) + chainRem (m + 1) (-1 / x) := by
  have hy : 0 < -1 / x := div_pos_of_neg_of_neg (by norm_num) hx
  have hstep := Real.upperIncompleteGamma_add_one_of_pos_right (-((m + 1 : ℕ) : ℝ)) hy
  have hs_eq : -((m + 1 : ℕ) : ℝ) + 1 = -(m : ℝ) := by push_cast; ring
  rw [hs_eq] at hstep
  have hpow : (-1 / x) ^ (-((m + 1 : ℕ) : ℝ)) = (-x) ^ (m + 1) := by
    rw [Real.rpow_neg hy.le, Real.rpow_natCast, ← inv_pow, inv_div]
    congr 1; field_simp [hx.ne]
  have hexp_cancel : Real.exp (-1 / x) * Real.exp (-(-1 / x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsign : (-1 : ℝ) ^ (m + 1) * (-x) ^ (m + 1) = x ^ (m + 1) := by
    rw [← mul_pow, show (-1 : ℝ) * (-x) = x by ring]
  have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  dsimp only [chainRem]
  rw [hstep, hpow]
  calc (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) * Real.exp (-1 / x) *
          (-((m + 1 : ℕ) : ℝ) * Real.upperIncompleteGamma (-((m + 1 : ℕ) : ℝ)) (-1 / x) +
            (-x) ^ (m + 1) * Real.exp (-(-1 / x)))
      = ((-1 : ℝ) ^ (m + 1) * (-x) ^ (m + 1)) * (m.factorial : ℝ) *
            (Real.exp (-1 / x) * Real.exp (-(-1 / x))) +
          (-1 : ℝ) ^ (m + 1 + 1) * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) *
            Real.exp (-1 / x) * Real.upperIncompleteGamma (-((m + 1 : ℕ) : ℝ)) (-1 / x) := by
        rw [pow_succ (-1 : ℝ) (m + 1)]; ring
    _ = (m.factorial : ℝ) * x ^ (m + 1) +
          (-1 : ℝ) ^ (m + 1 + 1) * ((m + 1).factorial : ℝ) * Real.exp (-1 / x) *
            Real.upperIncompleteGamma (-((m + 1 : ℕ) : ℝ)) (-1 / x) := by
        rw [hsign, hexp_cancel, mul_one, ← hfac]; push_cast; ring

private lemma chainRem_eq_sub (m : ℕ) {x : ℝ} (hx : x < 0) :
    chainReal x - ∑ k ∈ range (m + 1), coeff k chainAnomalousDim_one * x ^ k =
      chainRem m (-1 / x) := by
  induction m with
  | zero =>
    rw [sum_range_one, coeff_zero_eq_constantCoeff, chainAnomalousDim_one_def,
      constantCoeff_chainAnomalousDim, zero_mul, sub_zero, chainRem_zero hx]
  | succ m ih =>
    rw [sum_range_succ, ← sub_sub, ih, chainRem_succ m hx, chainAnomalousDim_one_def,
      coeff_succ_chainAnomalousDim_one, one_pow, one_mul]
    ring

private lemma abs_chainRem_le (m : ℕ) {x : ℝ} (hx : x < 0) :
    |chainRem m (-1 / x)| ≤ (m.factorial : ℝ) * |x ^ (m + 1)| := by
  have hy : 0 < -1 / x := div_pos_of_neg_of_neg (by norm_num) hx
  have hgam_nn : 0 ≤ Real.upperIncompleteGamma (-(m : ℝ)) (-1 / x) :=
    Real.upperIncompleteGamma_nonneg _ _
  have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ (-(m : ℝ) - 1) * Real.exp (-t)) (Ioi (-1 / x)) :=
    Real.integrableOn_rpow_mul_exp_neg_Ioi hy
  have hint2 : IntegrableOn (fun t : ℝ ↦ (-1 / x) ^ (-(m : ℝ) - 1) * Real.exp (-t))
      (Ioi (-1 / x)) := by
    have h1 := (Real.integrableOn_rpow_mul_exp_neg_Ioi (s := 1) hy).const_mul
      ((-1 / x) ^ (-(m : ℝ) - 1))
    exact IntegrableOn.congr_fun h1 (fun t _ ↦ by simp) measurableSet_Ioi
  have hgam_le : Real.upperIncompleteGamma (-(m : ℝ)) (-1 / x) ≤
      (-1 / x) ^ (-(m : ℝ) - 1) * Real.exp (-(-1 / x)) := by
    rw [Real.upperIncompleteGamma_eq_integral hy.le]
    have hle : ∫ t in Ioi (-1 / x), t ^ (-(m : ℝ) - 1) * Real.exp (-t) ≤
        ∫ t in Ioi (-1 / x), (-1 / x) ^ (-(m : ℝ) - 1) * Real.exp (-t) := by
      refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun t ht ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hy (mem_Ioi.mp ht).le (by linarith)) (Real.exp_nonneg _)
    rw [integral_const_mul] at hle
    have htail : ∫ t in Ioi (-1 / x), Real.exp (-t) = Real.exp (-(-1 / x)) := by
      simpa [Real.upperIncompleteGamma_one_left hy.le] using
        (Real.upperIncompleteGamma_eq_integral (s := 1) hy.le).symm
    rwa [htail] at hle
  have hexp_cancel : Real.exp (-1 / x) * Real.exp (-(-1 / x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpow_eq : (-1 / x) ^ (-(m : ℝ) - 1) = (-x) ^ (m + 1) := by
    rw [show -(m : ℝ) - 1 = -((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg hy.le,
      Real.rpow_natCast, ← inv_pow, inv_div]
    congr 1; field_simp [hx.ne]
  dsimp only [chainRem]
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (Real.exp_pos _), abs_of_nonneg hgam_nn,
    abs_pow, ← abs_neg x, abs_of_pos (neg_pos.mpr hx)]
  calc (m.factorial : ℝ) * Real.exp (-1 / x) * Real.upperIncompleteGamma (-(m : ℝ)) (-1 / x)
      ≤ (m.factorial : ℝ) * Real.exp (-1 / x) *
          ((-1 / x) ^ (-(m : ℝ) - 1) * Real.exp (-(-1 / x))) := by gcongr
    _ = (m.factorial : ℝ) * ((-x) ^ (m + 1)) * (Real.exp (-1 / x) * Real.exp (-(-1 / x))) := by
        rw [hpow_eq]; ring
    _ = (m.factorial : ℝ) * (-x) ^ (m + 1) := by rw [hexp_cancel, mul_one]

/-- All-orders Poincaré asymptotic expansion of `chainReal` as $x \to 0^-$ along `𝓝[<] 0`:
$-e^{-1/x} \Gamma(0, -1/x) \sim \sum_{n \ge 1} (n - 1)! \, x^n$. -/
theorem hasAllOrdersPoincareExpansion_chainReal_nhdsLT :
    Asymptotics.HasAllOrdersPoincareExpansion (𝓝[<] (0 : ℝ)) (fun k x ↦ x ^ k) chainReal
      (fun k ↦ coeff k chainAnomalousDim_one) := by
  intro N
  rw [Asymptotics.hasPoincareExpansion_iff, Asymptotics.isBigO_iff]
  rcases N with _ | m
  · refine ⟨1, ?_⟩
    filter_upwards [inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one))] with x hx
    obtain ⟨hx_neg : x < 0, hx_gt : -1 < x, _⟩ := hx
    rw [range_zero, sum_empty, sub_zero, pow_zero, norm_one, mul_one, Real.norm_eq_abs,
      ← chainRem_zero hx_neg]
    have h1 := abs_chainRem_le 0 hx_neg
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, zero_add, pow_one] at h1
    exact h1.trans (by rw [abs_of_neg hx_neg]; linarith)
  · refine ⟨(m.factorial : ℝ), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    have hrem : chainReal x - ∑ k ∈ range (m + 1), x ^ k • coeff k chainAnomalousDim_one =
        chainRem m (-1 / x) := by
      simpa only [smul_eq_mul, mul_comm (coeff _ chainAnomalousDim_one)] using chainRem_eq_sub m hx
    rw [hrem, Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_chainRem_le m hx

private noncomputable def chainPosRem (m : ℕ) (x : ℝ) : ℝ :=
  (m.factorial : ℝ) * Real.exp (-1 / x) * ∫ t in (1 : ℝ)..(1 / x), Real.exp t / t ^ (m + 1)

private lemma intervalIntegrable_exp_div_pow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.exp t / t ^ k) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  refine Real.continuous_exp.continuousOn.div (continuousOn_pow k) fun t ht ↦ ?_
  have hmin : 0 < min a b := lt_min ha hb
  exact pow_ne_zero k (hmin.trans_le ht.1).ne'

private lemma chainReal_eq_of_pos_add_rem {x : ℝ} (hx : 0 < x) :
    chainReal x = Real.cauchyExpIntegral 1 * Real.exp (-1 / x) + chainPosRem 0 x := by
  have hy : 0 < 1 / x := one_div_pos.mpr hx
  have hftc : ∫ t in (1 : ℝ)..(1 / x), Real.exp t / t =
      Real.cauchyExpIntegral (1 / x) - Real.cauchyExpIntegral 1 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) ?_
    · have ht0 : 0 < t := (lt_min zero_lt_one hy).trans_le ht.1
      exact Real.hasDerivAt_cauchyExpIntegral ht0.ne'
    · simpa using intervalIntegrable_exp_div_pow zero_lt_one hy 1
  rw [chainReal_eq_of_pos hx, chainPosRem, Nat.factorial_zero, Nat.cast_one, one_mul]
  have hint_eq : ∫ t in (1 : ℝ)..(1 / x), Real.exp t / t ^ (0 + 1) =
      Real.cauchyExpIntegral (1 / x) - Real.cauchyExpIntegral 1 := by
    simpa using hftc
  rw [hint_eq]
  ring

private lemma chainPosRem_succ (m : ℕ) {x : ℝ} (hx : 0 < x) :
    chainPosRem m x = (m.factorial : ℝ) * x ^ (m + 1) -
      ((m.factorial : ℝ) * Real.exp 1) * Real.exp (-1 / x) + chainPosRem (m + 1) x := by
  have hy : 0 < 1 / x := one_div_pos.mpr hx
  let u : ℝ → ℝ := fun t ↦ (t ^ (m + 1))⁻¹
  let u' : ℝ → ℝ := fun t ↦ -((m + 1 : ℕ) : ℝ) * (t ^ (m + 2))⁻¹
  have hu : ∀ t ∈ uIcc (1 : ℝ) (1 / x), HasDerivAt u (u' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ((lt_min zero_lt_one hy).trans_le ht.1).ne'
    have hpow := (hasDerivAt_pow (m + 1) t).inv (pow_ne_zero (m + 1) ht0)
    refine hpow.congr_deriv ?_
    dsimp only [u']
    simp only [Nat.add_sub_cancel]
    field_simp [ht0]
    ring
  have hv : ∀ t ∈ uIcc (1 : ℝ) (1 / x), HasDerivAt Real.exp (Real.exp t) t :=
    fun t _ ↦ Real.hasDerivAt_exp t
  have hu' : IntervalIntegrable u' volume 1 (1 / x) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_pow (m + 2)) fun t ht ↦ ?_)
    exact pow_ne_zero (m + 2) ((lt_min zero_lt_one hy).trans_le ht.1).ne'
  have hv' : IntervalIntegrable Real.exp volume 1 (1 / x) :=
    Real.continuous_exp.intervalIntegrable 1 (1 / x)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hlhs : ∫ t in (1 : ℝ)..(1 / x), u t * Real.exp t =
      ∫ t in (1 : ℝ)..(1 / x), Real.exp t / t ^ (m + 1) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [u]; ring
  have hrhs : ∫ t in (1 : ℝ)..(1 / x), u' t * Real.exp t =
      -((m + 1 : ℕ) : ℝ) * ∫ t in (1 : ℝ)..(1 / x), Real.exp t / t ^ (m + 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [u']; ring
  rw [hlhs, hrhs] at hibp
  have hu_top : u (1 / x) = x ^ (m + 1) := by
    dsimp only [u]; rw [one_div, inv_pow, inv_inv]
  have hu_bot : u 1 = 1 := by simp [u]
  have hexp_cancel : Real.exp (-1 / x) * Real.exp (1 / x) = 1 := by
    rw [← Real.exp_add, show -1 / x + 1 / x = 0 by ring, Real.exp_zero]
  have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  dsimp only [chainPosRem]
  rw [hibp, hu_top, hu_bot]
  calc (m.factorial : ℝ) * Real.exp (-1 / x) *
          (x ^ (m + 1) * Real.exp (1 / x) - 1 * Real.exp 1 -
            -((m + 1 : ℕ) : ℝ) * ∫ t in (1 : ℝ)..(1 / x), Real.exp t / t ^ (m + 2))
      = (m.factorial : ℝ) * x ^ (m + 1) * (Real.exp (-1 / x) * Real.exp (1 / x)) -
          ((m.factorial : ℝ) * Real.exp 1) * Real.exp (-1 / x) +
          (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) * Real.exp (-1 / x) *
            ∫ t in (1 : ℝ)..(1 / x), Real.exp t / t ^ (m + 2) := by ring
    _ = (m.factorial : ℝ) * x ^ (m + 1) -
          ((m.factorial : ℝ) * Real.exp 1) * Real.exp (-1 / x) +
          ((m + 1).factorial : ℝ) * Real.exp (-1 / x) *
            ∫ t in (1 : ℝ)..(1 / x), Real.exp t / t ^ (m + 2) := by
        rw [hexp_cancel, mul_one, ← hfac]

private lemma chainPosRem_eq_sub (m : ℕ) :
    ∃ c : ℝ, ∀ {x : ℝ}, 0 < x →
      chainReal x - ∑ k ∈ range (m + 1), coeff k chainAnomalousDim_one * x ^ k =
        c * Real.exp (-1 / x) + chainPosRem m x := by
  induction m with
  | zero =>
    refine ⟨Real.cauchyExpIntegral 1, fun {x} hx ↦ ?_⟩
    rw [sum_range_one, coeff_zero_eq_constantCoeff, chainAnomalousDim_one_def,
      constantCoeff_chainAnomalousDim, zero_mul, sub_zero, chainReal_eq_of_pos_add_rem hx]
  | succ m ih =>
    rcases ih with ⟨c, hc⟩
    refine ⟨c - (m.factorial : ℝ) * Real.exp 1, fun {x} hx ↦ ?_⟩
    rw [sum_range_succ, ← sub_sub, hc hx, chainPosRem_succ m hx, chainAnomalousDim_one_def,
      coeff_succ_chainAnomalousDim_one, one_pow, one_mul]
    ring

private lemma abs_chainPosRem_le (m : ℕ) {x : ℝ} (hx : 0 < x) (hx2 : x ≤ 1 / 2) :
    |chainPosRem m x| ≤
      (m.factorial : ℝ) *
        (((m + 2).factorial : ℝ) * (2 : ℝ) ^ (m + 1) + (2 : ℝ) ^ (m + 1)) * x ^ (m + 1) := by
  have hy : 0 < 1 / x := one_div_pos.mpr hx
  have hy2 : 0 < 1 / (2 * x) := one_div_pos.mpr (by positivity)
  have h1_le_half : (1 : ℝ) ≤ 1 / (2 * x) := (le_div_iff₀ (by positivity : 0 < 2 * x)).mpr
    (by linarith)
  have hhalf_le_inv : 1 / (2 * x) ≤ 1 / x :=
    one_div_le_one_div_of_le hx (by linarith)
  have h1_le_inv : (1 : ℝ) ≤ 1 / x := h1_le_half.trans hhalf_le_inv
  have hintA : IntervalIntegrable (fun t : ℝ ↦ Real.exp t / t ^ (m + 1)) volume 1 (1 / (2 * x)) :=
    intervalIntegrable_exp_div_pow zero_lt_one hy2 (m + 1)
  have hintB : IntervalIntegrable (fun t : ℝ ↦ Real.exp t / t ^ (m + 1)) volume
      (1 / (2 * x)) (1 / x) :=
    intervalIntegrable_exp_div_pow hy2 hy (m + 1)
  have hint_nn : 0 ≤ ∫ t in (1 : ℝ)..(1 / x), Real.exp t / t ^ (m + 1) := by
    refine intervalIntegral.integral_nonneg h1_le_inv fun t ht ↦ ?_
    exact div_nonneg (Real.exp_nonneg t) (pow_nonneg (zero_le_one.trans ht.1) _)
  have hrem_nn : 0 ≤ chainPosRem m x :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hint_nn
  have hsplit : ∫ t in (1 : ℝ)..(1 / x), Real.exp t / t ^ (m + 1) =
      (∫ t in (1 : ℝ)..(1 / (2 * x)), Real.exp t / t ^ (m + 1)) +
        ∫ t in (1 / (2 * x))..(1 / x), Real.exp t / t ^ (m + 1) :=
    (intervalIntegral.integral_add_adjacent_intervals hintA hintB).symm
  have hA_int : ∫ t in (1 : ℝ)..(1 / (2 * x)), Real.exp t / t ^ (m + 1) ≤
      (1 / (2 * x)) * Real.exp (1 / (2 * x)) := by
    have hle : ∫ t in (1 : ℝ)..(1 / (2 * x)), Real.exp t / t ^ (m + 1) ≤
        ∫ _ in (1 : ℝ)..(1 / (2 * x)), Real.exp (1 / (2 * x)) := by
      refine intervalIntegral.integral_mono_on h1_le_half hintA intervalIntegrable_const
        fun t ht ↦ ?_
      have hpow1 : 1 ≤ t ^ (m + 1) := one_le_pow₀ ht.1
      calc Real.exp t / t ^ (m + 1) ≤ Real.exp t / 1 :=
            div_le_div_of_nonneg_left (Real.exp_nonneg t) zero_lt_one hpow1
        _ = Real.exp t := div_one _
        _ ≤ Real.exp (1 / (2 * x)) := Real.exp_le_exp.mpr ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hsub : 1 / (2 * x) - 1 ≤ 1 / (2 * x) := by linarith
    exact hle.trans (mul_le_mul_of_nonneg_right hsub (Real.exp_nonneg _))
  have hexp_half : Real.exp (-1 / (2 * x)) ≤
      ((m + 2).factorial : ℝ) * (2 : ℝ) ^ (m + 2) * x ^ (m + 2) := by
    have hpow := Real.pow_div_factorial_le_exp (1 / (2 * x)) hy2.le (m + 2)
    have hinv := inv_anti₀ (by positivity) hpow
    rw [← Real.exp_neg, ← neg_div] at hinv
    refine hinv.trans_eq ?_
    rw [inv_div, div_pow, one_pow, one_div, div_inv_eq_mul, mul_pow]
    ring
  have hA : Real.exp (-1 / x) * ∫ t in (1 : ℝ)..(1 / (2 * x)), Real.exp t / t ^ (m + 1) ≤
      ((m + 2).factorial : ℝ) * (2 : ℝ) ^ (m + 1) * x ^ (m + 1) := by
    have hexp_mul : Real.exp (-1 / x) * Real.exp (1 / (2 * x)) = Real.exp (-1 / (2 * x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (-1 / x) * ∫ t in (1 : ℝ)..(1 / (2 * x)), Real.exp t / t ^ (m + 1)
        ≤ Real.exp (-1 / x) * ((1 / (2 * x)) * Real.exp (1 / (2 * x))) :=
          mul_le_mul_of_nonneg_left hA_int (Real.exp_pos _).le
      _ = (1 / (2 * x)) * Real.exp (-1 / (2 * x)) := by rw [← hexp_mul]; ring
      _ ≤ (1 / (2 * x)) * (((m + 2).factorial : ℝ) * (2 : ℝ) ^ (m + 2) * x ^ (m + 2)) :=
          mul_le_mul_of_nonneg_left hexp_half hy2.le
      _ = ((m + 2).factorial : ℝ) * (2 : ℝ) ^ (m + 1) * x ^ (m + 1) := by
          rw [pow_succ (2 : ℝ) (m + 1), pow_succ x (m + 1)]
          field_simp [hx.ne']
  have hB_int : ∫ t in (1 / (2 * x))..(1 / x), Real.exp t / t ^ (m + 1) ≤
      (2 : ℝ) ^ (m + 1) * x ^ (m + 1) * Real.exp (1 / x) := by
    have hle : ∫ t in (1 / (2 * x))..(1 / x), Real.exp t / t ^ (m + 1) ≤
        ∫ t in (1 / (2 * x))..(1 / x), ((2 : ℝ) ^ (m + 1) * x ^ (m + 1)) * Real.exp t := by
      refine intervalIntegral.integral_mono_on hhalf_le_inv hintB
        ((Real.continuous_exp.const_mul _).intervalIntegrable _ _) fun t ht ↦ ?_
      have hpow : (1 / (2 * x)) ^ (m + 1) ≤ t ^ (m + 1) :=
        pow_le_pow_left₀ hy2.le ht.1 (m + 1)
      have hinv : (t ^ (m + 1))⁻¹ ≤ (2 : ℝ) ^ (m + 1) * x ^ (m + 1) := by
        have h1 : (t ^ (m + 1))⁻¹ ≤ ((1 / (2 * x)) ^ (m + 1))⁻¹ :=
          inv_anti₀ (pow_pos hy2 (m + 1)) hpow
        refine h1.trans_eq ?_
        rw [one_div, inv_pow, inv_inv, mul_pow]
      rw [div_eq_mul_inv, mul_comm (Real.exp t)]
      exact mul_le_mul_of_nonneg_right hinv (Real.exp_nonneg t)
    rw [intervalIntegral.integral_const_mul, integral_exp] at hle
    have hexp_sub : Real.exp (1 / x) - Real.exp (1 / (2 * x)) ≤ Real.exp (1 / x) := by
      linarith [Real.exp_pos (1 / (2 * x))]
    exact hle.trans (mul_le_mul_of_nonneg_left hexp_sub (by positivity))
  have hB : Real.exp (-1 / x) * ∫ t in (1 / (2 * x))..(1 / x), Real.exp t / t ^ (m + 1) ≤
      (2 : ℝ) ^ (m + 1) * x ^ (m + 1) := by
    have hexp_cancel : Real.exp (-1 / x) * Real.exp (1 / x) = 1 := by
      rw [← Real.exp_add, show -1 / x + 1 / x = 0 by ring, Real.exp_zero]
    calc Real.exp (-1 / x) * ∫ t in (1 / (2 * x))..(1 / x), Real.exp t / t ^ (m + 1)
        ≤ Real.exp (-1 / x) * ((2 : ℝ) ^ (m + 1) * x ^ (m + 1) * Real.exp (1 / x)) :=
          mul_le_mul_of_nonneg_left hB_int (Real.exp_pos _).le
      _ = (2 : ℝ) ^ (m + 1) * x ^ (m + 1) * (Real.exp (-1 / x) * Real.exp (1 / x)) := by ring
      _ = (2 : ℝ) ^ (m + 1) * x ^ (m + 1) := by rw [hexp_cancel, mul_one]
  rw [abs_of_nonneg hrem_nn]
  dsimp only [chainPosRem]
  rw [hsplit, mul_assoc (m.factorial : ℝ), mul_add]
  have hcomb := add_le_add hA hB
  have hmul := mul_le_mul_of_nonneg_left hcomb (Nat.cast_nonneg (α := ℝ) m.factorial)
  refine hmul.trans_eq ?_
  ring

private lemma hasPoincareExpansion_chainReal_succ (m : ℕ) :
    Asymptotics.HasPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k x ↦ x ^ k) chainReal
      (fun k ↦ coeff k chainAnomalousDim_one) (m + 1) := by
  obtain ⟨c, hc⟩ := chainPosRem_eq_sub m
  have hexp_as : Asymptotics.HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k x ↦ x ^ k)
      (fun x ↦ Real.exp (-1 / x)) 0 :=
    (Asymptotics.hasGevreyExpansionOn_exp_neg_div zero_lt_one).hasAllOrdersPoincareExpansion
  have hexp_O : (fun x : ℝ ↦ c * Real.exp (-1 / x)) =O[𝓝[>] (0 : ℝ)] fun x ↦ x ^ (m + 1) := by
    have h := (hexp_as (m + 1)).const_smul c
    simpa [Asymptotics.hasPoincareExpansion_iff] using h
  have hrem_O : chainPosRem m =O[𝓝[>] (0 : ℝ)] fun x ↦ x ^ (m + 1) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(m.factorial : ℝ) *
        (((m + 2).factorial : ℝ) * (2 : ℝ) ^ (m + 1) + (2 : ℝ) ^ (m + 1)), ?_⟩
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hx.1 (m + 1))]
    exact abs_chainPosRem_le m hx.1 hx.2
  rw [Asymptotics.hasPoincareExpansion_iff]
  refine (hexp_O.add hrem_O).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simpa only [Pi.add_apply, smul_eq_mul, mul_comm (coeff _ chainAnomalousDim_one)] using
    (hc hx).symm

/-- All-orders Poincaré asymptotic expansion of `chainReal` as $x \to 0^+$ along `𝓝[>] 0`:
$\mathrm{Re}(-e^{-1/x} \Gamma(0, -1/x)) = e^{-1/x} \mathrm{Ei}(1/x) \sim
\sum_{n \ge 1} (n - 1)! \, x^n$ (`resurgent_tubings.tex:606`). -/
theorem hasAllOrdersPoincareExpansion_chainReal :
    Asymptotics.HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k x ↦ x ^ k) chainReal
      (fun k ↦ coeff k chainAnomalousDim_one) := by
  intro N
  rcases N with _ | m
  · have hscale : Asymptotics.IsAsymptoticScale (𝓝[>] (0 : ℝ)) (fun k (x : ℝ) ↦ x ^ k) :=
      fun k ↦ (Asymptotics.isAsymptoticScale_pow_nhds_zero k).mono nhdsWithin_le_nhds
    exact (hasPoincareExpansion_chainReal_succ 0).mono hscale (Nat.zero_le 1)
  · exact hasPoincareExpansion_chainReal_succ m

/-- Two-sided all-orders Poincaré asymptotic expansion of `chainReal` as $x \to 0$ along
`𝓝[≠] 0`: `chainReal x ~ ∑_{n ≥ 1} (n - 1)! x^n`. -/
theorem hasAllOrdersPoincareExpansion_chainReal_nhdsNE :
    Asymptotics.HasAllOrdersPoincareExpansion (𝓝[≠] (0 : ℝ)) (fun k x ↦ x ^ k) chainReal
      (fun k ↦ coeff k chainAnomalousDim_one) := by
  intro N
  have hsplit : 𝓝[≠] (0 : ℝ) = 𝓝[<] (0 : ℝ) ⊔ 𝓝[>] (0 : ℝ) := by
    rw [← nhdsWithin_union]
    congr 1
    ext x
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, Set.mem_Iio, Set.mem_Ioi]
    exact ne_iff_lt_or_gt
  rw [Asymptotics.hasPoincareExpansion_iff, hsplit]
  exact (hasAllOrdersPoincareExpansion_chainReal_nhdsLT N).sup
    (hasAllOrdersPoincareExpansion_chainReal N)

/-- All-orders Poincaré asymptotic expansion of `chainComplex (x : ℂ)` as $x \to 0^+$ along
`𝓝[>] 0`: $-e^{-1/x} \Gamma(0, -1/x) \sim \sum_{n \ge 1} (n - 1)! \, x^n$
(`resurgent_tubings.tex:606`). -/
theorem hasAllOrdersPoincareExpansion_chainComplex :
    Asymptotics.HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k (x : ℝ) ↦ (x : ℂ) ^ k)
      (fun x : ℝ ↦ chainComplex (x : ℂ))
      (fun k ↦ ((coeff k chainAnomalousDim_one : ℝ) : ℂ)) := by
  intro N
  have hre_O : (fun x : ℝ ↦ (chainReal x : ℂ) -
        ∑ k ∈ range N, (x ^ k : ℝ) • ((coeff k chainAnomalousDim_one : ℝ) : ℂ)) =O[𝓝[>] (0 : ℝ)]
      fun x : ℝ ↦ x ^ N := by
    have h := Complex.ofRealCLM.comp_hasPoincareExpansion
      (hasAllOrdersPoincareExpansion_chainReal N)
    simpa [Asymptotics.hasPoincareExpansion_iff, Complex.ofRealCLM_apply] using h
  have hexp_real : Asymptotics.HasPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k x ↦ x ^ k)
      (fun x : ℝ ↦ Real.exp (-1 / x)) 0 N :=
    (Asymptotics.hasGevreyExpansionOn_exp_neg_div zero_lt_one).hasAllOrdersPoincareExpansion N
  have him_O : (fun x : ℝ ↦ (Real.pi * Real.exp (-1 / x) : ℝ) * Complex.I) =O[𝓝[>] (0 : ℝ)]
      fun x : ℝ ↦ x ^ N := by
    have h1 : (fun x : ℝ ↦ (Real.exp (-1 / x) : ℂ)) =O[𝓝[>] (0 : ℝ)] fun x : ℝ ↦ x ^ N := by
      have h := Complex.ofRealCLM.comp_hasPoincareExpansion hexp_real
      simpa [Asymptotics.hasPoincareExpansion_iff, Complex.ofRealCLM_apply] using h
    refine (h1.const_mul_left ((Real.pi : ℂ) * Complex.I)).congr_left fun x ↦ ?_
    push_cast
    ring
  have hcomb := hre_O.add him_O
  have hscale : (fun x : ℝ ↦ x ^ N) =O[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ (x : ℂ) ^ N) :=
    Asymptotics.isBigO_of_le _ fun x ↦ by rw [← Complex.ofReal_pow, Complex.norm_real]
  rw [Asymptotics.hasPoincareExpansion_iff]
  refine (hcomb.trans hscale).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simp only [chainComplex_ofReal_pos hx, Complex.real_smul, smul_eq_mul, Complex.ofReal_pow]
  ring

end ChainAsymptoticsAndBorel

end Papers.arxiv_2408_15883
