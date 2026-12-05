module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Caputo, Florentin Münch, Justin
   Salez, "Entropy and curvature: Beyond the Peres-Tetali conjecture", arXiv:2401.17148,
   https://arxiv.org/abs/2401.17148, DOI: https://doi.org/10.1090/tran/9395. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.ReverseDuality
public import PaperLib.Probability.MixingCutoff.ContinuousChain
public import Papers.arxiv_2401_17148.CurvatureEntropy

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Ollivier–Ricci Curvature, Sectional Curvature, and Geodesic Reduction

Ollivier–Ricci curvature, non-negative sectional curvature, geodesic gluing, and dual
Lipschitz bounds for finite Markov chains from Caputo, Münch, and Salez, *Entropy and
curvature: beyond the Peres-Tetali conjecture* (`arXiv:2401.17148`), Sections 1–2:

1. **Geometric and entropic contraction**: `HasGeometricContraction` (`(GI)`),
   `HasEntropicContraction` (`(EI)`), `ollivierCurvature`, Dirac convexity reduction,
   submultiplicativity, power bounds, and continuous-time decay
   $1 - \kappa(P_t) \le e^{-t \kappa(P)}$.
2. **Non-negative sectional curvature**: `HasNonnegSectionalCurvature` (`Assumption 1`),
   non-negativity of Ollivier–Ricci curvature, preservation under products, powers, convex
   combinations, and uniformized continuous-time semigroups $P_t = e^{t (P - I)}$.
3. **Geodesic reduction and dual Lipschitz bounds**: `IsGeneratingSet`, geodesic reduction for
   both geometric contraction and non-negative sectional curvature (via finite coupling gluing),
   and dual Lipschitz contraction of $P$ and $\log P^\star$.

## Main declarations

* `Papers.arxiv_2401_17148.HasGeometricContraction`,
  `Papers.arxiv_2401_17148.HasEntropicContraction`,
  `Papers.arxiv_2401_17148.ollivierCurvature`,
  `Papers.arxiv_2401_17148.hasGeometricContraction_iff_forall_dirac`,
  `Papers.arxiv_2401_17148.one_sub_ollivierCurvature_exp_smul_le`,
  `Papers.arxiv_2401_17148.one_sub_ollivierCurvature_exp_smul_submul`.
* `Papers.arxiv_2401_17148.HasNonnegSectionalCurvature`,
  `Papers.arxiv_2401_17148.hasGeometricContraction_zero_of_hasNonnegSectionalCurvature`,
  `Papers.arxiv_2401_17148.hasNonnegSectionalCurvature_exp_smul_sub_one`.
* `Papers.arxiv_2401_17148.IsGeneratingSet`,
  `Papers.arxiv_2401_17148.hasGeometricContraction_of_isGeneratingSet`,
  `Papers.arxiv_2401_17148.hasNonnegSectionalCurvature_of_isGeneratingSet`,
  `Papers.arxiv_2401_17148.lipConst_mulVec_le`,
  `Papers.arxiv_2401_17148.lipConst_log_adjointMatrix_mulVec_le`.

## Source correspondence

* Section 1 (`sec:intro`):
  * Eq. `(GI)`: `HasGeometricContraction`, `ollivierCurvature`,
    `hasGeometricContraction_iff_forall_dirac`.
  * Eq. `(EI)`: `HasEntropicContraction`.
  * `Assumption 1` (`assume:sectional`): `HasNonnegSectionalCurvature`.
  * Semigroup bounds (`timevarying`): `one_sub_ollivierCurvature_exp_smul_le`,
    `one_sub_ollivierCurvature_exp_smul_submul`, `hasNonnegSectionalCurvature_exp_smul_sub_one`.
  * Geodesic gluing (`geodesic`): `IsGeneratingSet`,
    `hasGeometricContraction_of_isGeneratingSet`, `hasNonnegSectionalCurvature_of_isGeneratingSet`.
* Section 2:
  * `Lemma 1` (`lm:lip`): `lipConst_mulVec_le`, `lipConst_mulVec_le_ollivierCurvature`,
    `lipConst_log_adjointMatrix_mulVec_le`.

## Formalization Notes

None for Sections 1–2.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2401_17148

/-! ### 1. Ollivier–Ricci curvature and non-negative sectional curvature -/

section CurvatureAndContraction

variable {X : Type*}

/-- Geometric contraction `(GI)` with rate $\kappa \in \mathbb{R}$: for all probability
distributions $\mu, \nu$ on $X$,
$W(\mu P, \nu P) \le (1 - \kappa) \, W(\mu, \nu)$. -/
def HasGeometricContraction [Fintype X] [MetricSpace X] (P : Matrix X X ℝ) (κ : ℝ) : Prop :=
  ∀ μ ν : X → ℝ, IsProbDist μ → IsProbDist ν →
    wassersteinDist (μ ᵥ* P) (ν ᵥ* P) ≤ (1 - κ) * wassersteinDist μ ν

/-- Definitional unfolding of `HasGeometricContraction`. -/
lemma hasGeometricContraction_def [Fintype X] [MetricSpace X] (P : Matrix X X ℝ) (κ : ℝ) :
    HasGeometricContraction P κ =
      (∀ μ ν : X → ℝ, IsProbDist μ → IsProbDist ν →
        wassersteinDist (μ ᵥ* P) (ν ᵥ* P) ≤ (1 - κ) * wassersteinDist μ ν) :=
  rfl

/-- Characterization of `HasGeometricContraction`. -/
@[simp, grind =]
lemma hasGeometricContraction_iff [Fintype X] [MetricSpace X] (P : Matrix X X ℝ) (κ : ℝ) :
    HasGeometricContraction P κ ↔
      ∀ μ ν : X → ℝ, IsProbDist μ → IsProbDist ν →
        wassersteinDist (μ ᵥ* P) (ν ᵥ* P) ≤ (1 - κ) * wassersteinDist μ ν :=
  Iff.rfl

/-- Entropic contraction `(EI)` with rate $\kappa \in \mathbb{R}$ relative to $\pi$: for every
probability distribution $\mu$ on $X$,
$H(\mu P \mid \pi) \le (1 - \kappa) \, H(\mu \mid \pi)$. -/
def HasEntropicContraction [Fintype X] (P : Matrix X X ℝ) (π : X → ℝ) (κ : ℝ) : Prop :=
  ∀ μ : X → ℝ, IsProbDist μ →
    relEntropy (μ ᵥ* P) π ≤ (1 - κ) * relEntropy μ π

/-- Definitional unfolding of `HasEntropicContraction`. -/
lemma hasEntropicContraction_def [Fintype X] (P : Matrix X X ℝ) (π : X → ℝ) (κ : ℝ) :
    HasEntropicContraction P π κ =
      (∀ μ : X → ℝ, IsProbDist μ → relEntropy (μ ᵥ* P) π ≤ (1 - κ) * relEntropy μ π) :=
  rfl

/-- Characterization of `HasEntropicContraction`. -/
@[simp, grind =]
lemma hasEntropicContraction_iff [Fintype X] (P : Matrix X X ℝ) (π : X → ℝ) (κ : ℝ) :
    HasEntropicContraction P π κ ↔
      ∀ μ : X → ℝ, IsProbDist μ → relEntropy (μ ᵥ* P) π ≤ (1 - κ) * relEntropy μ π :=
  Iff.rfl

/-- Entropic contraction at rate $\kappa$ passes to powers $P^k$ with rate $1 - (1 - \kappa)^k$
whenever $\kappa \le 1$. -/
lemma HasEntropicContraction.pow [Fintype X] [DecidableEq X] {P : Matrix X X ℝ} {π : X → ℝ}
    {κ : ℝ} (hP : IsStochasticMatrix P) (hκ : κ ≤ 1) (hEC : HasEntropicContraction P π κ)
    (k : ℕ) :
    HasEntropicContraction (P ^ k) π (1 - (1 - κ) ^ k) := by
  intro μ hμ
  rw [sub_sub_cancel]
  induction k generalizing μ with
  | zero => simp [Matrix.vecMul_one]
  | succ k ih =>
    have h1κ : 0 ≤ 1 - κ := sub_nonneg.mpr hκ
    rw [pow_succ', ← Matrix.vecMul_vecMul]
    calc
      relEntropy ((μ ᵥ* P) ᵥ* P ^ k) π ≤ (1 - κ) ^ k * relEntropy (μ ᵥ* P) π :=
        ih (μ ᵥ* P) (hP.vecMul_isProbDist hμ)
      _ ≤ (1 - κ) ^ k * ((1 - κ) * relEntropy μ π) :=
        mul_le_mul_of_nonneg_left (hEC μ hμ) (pow_nonneg h1κ k)
      _ = (1 - κ) ^ (k + 1) * relEntropy μ π := by ring

/-- Pointwise Dirac characterization of geometric contraction: `(GI)` holds with rate $\kappa$
if and only if $W(P(x, \cdot), P(y, \cdot)) \le (1 - \kappa) d(x, y)$ for all $x, y \in X$. -/
theorem hasGeometricContraction_iff_forall_dirac [Fintype X] [MetricSpace X]
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (κ : ℝ) :
    HasGeometricContraction P κ ↔
      ∀ x y : X, wassersteinDist (P x) (P y) ≤ (1 - κ) * dist x y := by
  classical
  constructor
  · intro hGC x y
    have h := hGC (diracDist x) (diracDist y) (isProbDist_diracDist x) (isProbDist_diracDist y)
    simpa [diracDist_vecMul, wassersteinDist_diracDist] using h
  · intro hdir μ ν hμ hν
    obtain ⟨Γ, hΓ, hval⟩ := exists_isCouplingMatrix_wassersteinDist hμ hν
    let P_row : X → (X → ℝ) := fun x ↦ P x
    have hP_row (x : X) : IsProbDist (P_row x) := isProbDist_row hP x
    have hμP : μ ᵥ* P = ∑ p : X × X, Γ p.1 p.2 • P_row p.1 := by
      ext z
      simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, P_row]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change μ x * P x z = ∑ y : X, Γ x y * P x z
      rw [← Finset.sum_mul, hΓ.row_sum x]
    have hνP : ν ᵥ* P = ∑ p : X × X, Γ p.1 p.2 • P_row p.2 := by
      ext z
      simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, P_row]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      change ν y * P y z = ∑ x : X, Γ x y * P y z
      rw [← Finset.sum_mul, hΓ.col_sum y]
    have hΓsum : ∑ p : X × X, Γ p.1 p.2 = 1 := (hΓ.isProbDist_prod hμ).sum_eq_one
    rw [hμP, hνP]
    calc
      wassersteinDist (∑ p : X × X, Γ p.1 p.2 • P_row p.1)
          (∑ p : X × X, Γ p.1 p.2 • P_row p.2)
          ≤ ∑ p : X × X, Γ p.1 p.2 * wassersteinDist (P_row p.1) (P_row p.2) :=
            wassersteinDist_sum_le Finset.univ (fun p _ ↦ hΓ.nonneg p.1 p.2) hΓsum
              (fun p _ ↦ hP_row p.1) (fun p _ ↦ hP_row p.2)
      _ ≤ ∑ p : X × X, Γ p.1 p.2 * ((1 - κ) * dist p.1 p.2) :=
            Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hdir p.1 p.2)
              (hΓ.nonneg p.1 p.2)
      _ = (1 - κ) * ∑ x : X, ∑ y : X, Γ x y * dist x y := by
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ ↦ by ring
      _ = (1 - κ) * wassersteinDist μ ν := by rw [hval]

/-- The **Ollivier–Ricci curvature** $\kappa(P) = \inf_{x \ne y} \bigl(1 -
\frac{W(P(x, \cdot), P(y, \cdot))}{d(x, y)}\bigr)$ of a stochastic matrix $P$ on a finite metric
space $X$, taking value `0` on subsingleton spaces. -/
noncomputable def ollivierCurvature [Fintype X] [MetricSpace X] (P : Matrix X X ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x y : X, x ≠ y ∧ r = 1 - wassersteinDist (P x) (P y) / dist x y}

/-- Definitional unfolding of `ollivierCurvature`. -/
lemma ollivierCurvature_def [Fintype X] [MetricSpace X] (P : Matrix X X ℝ) :
    ollivierCurvature P =
      sInf {r : ℝ | ∃ x y : X, x ≠ y ∧ r = 1 - wassersteinDist (P x) (P y) / dist x y} :=
  rfl

private lemma bddBelow_ollivierCurvature_set [Fintype X] [MetricSpace X] (P : Matrix X X ℝ) :
    BddBelow {r : ℝ | ∃ x y : X, x ≠ y ∧ r = 1 - wassersteinDist (P x) (P y) / dist x y} := by
  have hsub : {r : ℝ | ∃ x y : X, x ≠ y ∧ r = 1 - wassersteinDist (P x) (P y) / dist x y} ⊆
      (fun p : X × X ↦ 1 - wassersteinDist (P p.1) (P p.2) / dist p.1 p.2) '' Set.univ := by
    rintro r ⟨x, y, _, rfl⟩
    exact ⟨(x, y), Set.mem_univ _, rfl⟩
  exact (Set.toFinite _).bddBelow.mono hsub

/-- On a finite metric space with at least two points, `ollivierCurvature P` is bounded above by
`1`. -/
lemma ollivierCurvature_le_one [Fintype X] [MetricSpace X] (hpair : ∃ x y : X, x ≠ y)
    (P : Matrix X X ℝ) : ollivierCurvature P ≤ 1 := by
  obtain ⟨x, y, hxy⟩ := hpair
  have hmem : 1 - wassersteinDist (P x) (P y) / dist x y ∈
      {r : ℝ | ∃ a b : X, a ≠ b ∧ r = 1 - wassersteinDist (P a) (P b) / dist a b} :=
    ⟨x, y, hxy, rfl⟩
  have hle : 1 - wassersteinDist (P x) (P y) / dist x y ≤ 1 := by
    have hnn : 0 ≤ wassersteinDist (P x) (P y) / dist x y :=
      div_nonneg (wassersteinDist_nonneg _ _) dist_nonneg
    linarith
  exact (csInf_le (bddBelow_ollivierCurvature_set P) hmem).trans hle

/-- Every stochastic matrix satisfies geometric contraction at rate `ollivierCurvature P`. -/
theorem hasGeometricContraction_ollivierCurvature [Fintype X] [MetricSpace X]
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) :
    HasGeometricContraction P (ollivierCurvature P) := by
  refine (hasGeometricContraction_iff_forall_dirac hP (ollivierCurvature P)).mpr fun x y ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp
  · have hle : ollivierCurvature P ≤ 1 - wassersteinDist (P x) (P y) / dist x y :=
      csInf_le (bddBelow_ollivierCurvature_set P) ⟨x, y, hxy, rfl⟩
    have hdiv : wassersteinDist (P x) (P y) / dist x y ≤ 1 - ollivierCurvature P := by linarith
    exact (div_le_iff₀ (dist_pos.mpr hxy)).mp hdiv

/-- Optimality of `ollivierCurvature P`: on a space with at least two points,
`HasGeometricContraction P κ` holds if and only if `κ ≤ ollivierCurvature P`. -/
theorem hasGeometricContraction_iff_le_ollivierCurvature [Fintype X] [MetricSpace X]
    (hpair : ∃ x y : X, x ≠ y) {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (κ : ℝ) :
    HasGeometricContraction P κ ↔ κ ≤ ollivierCurvature P := by
  constructor
  · intro hGC
    have hdir := (hasGeometricContraction_iff_forall_dirac hP κ).mp hGC
    obtain ⟨x₀, y₀, hxy₀⟩ := hpair
    refine le_csInf ⟨_, x₀, y₀, hxy₀, rfl⟩ ?_
    rintro r ⟨x, y, hxy, rfl⟩
    have h1 := (div_le_iff₀ (dist_pos.mpr hxy)).mpr (hdir x y)
    linarith
  · intro hle μ ν hμ hν
    have h1 := hasGeometricContraction_ollivierCurvature hP μ ν hμ hν
    have h2 : (1 - ollivierCurvature P) * wassersteinDist μ ν ≤ (1 - κ) * wassersteinDist μ ν :=
      mul_le_mul_of_nonneg_right (by linarith) (wassersteinDist_nonneg μ ν)
    exact h1.trans h2

/-- Geometric contraction composes multiplicatively under matrix products when the outer rate
satisfies $\kappa \le 1$. -/
lemma HasGeometricContraction.mul [Fintype X] [MetricSpace X] {P Q : Matrix X X ℝ}
    {κ₁ κ₂ : ℝ} (hP : IsStochasticMatrix P) (hκ₂ : κ₂ ≤ 1)
    (h1 : HasGeometricContraction P κ₁) (h2 : HasGeometricContraction Q κ₂) :
    HasGeometricContraction (P * Q) (1 - (1 - κ₁) * (1 - κ₂)) := by
  intro μ ν hμ hν
  rw [sub_sub_cancel, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  calc
    wassersteinDist ((μ ᵥ* P) ᵥ* Q) ((ν ᵥ* P) ᵥ* Q)
        ≤ (1 - κ₂) * wassersteinDist (μ ᵥ* P) (ν ᵥ* P) :=
          h2 (μ ᵥ* P) (ν ᵥ* P) (hP.vecMul_isProbDist hμ) (hP.vecMul_isProbDist hν)
    _ ≤ (1 - κ₂) * ((1 - κ₁) * wassersteinDist μ ν) :=
          mul_le_mul_of_nonneg_left (h1 μ ν hμ hν) (sub_nonneg.mpr hκ₂)
    _ = ((1 - κ₁) * (1 - κ₂)) * wassersteinDist μ ν := by ring

/-- Submultiplicativity of $1 - \kappa(\cdot)$ under matrix multiplication on spaces with at
least two points. -/
theorem one_sub_ollivierCurvature_mul_le [Fintype X] [MetricSpace X] (hpair : ∃ x y : X, x ≠ y)
    {P Q : Matrix X X ℝ} (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q) :
    1 - ollivierCurvature (P * Q) ≤ (1 - ollivierCurvature P) * (1 - ollivierCurvature Q) := by
  have hPQ : IsStochasticMatrix (P * Q) := hP.mul hQ
  have hQle : ollivierCurvature Q ≤ 1 := ollivierCurvature_le_one hpair Q
  have hGC := (hasGeometricContraction_ollivierCurvature hP).mul hP hQle
    (hasGeometricContraction_ollivierCurvature hQ)
  have hle := (hasGeometricContraction_iff_le_ollivierCurvature hpair hPQ _).mp hGC
  linarith

/-- Power bound on Ollivier–Ricci curvature:
$1 - \kappa(P^n) \le (1 - \kappa(P))^n$. -/
theorem one_sub_ollivierCurvature_pow_le [Fintype X] [DecidableEq X] [MetricSpace X]
    (hpair : ∃ x y : X, x ≠ y) {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (n : ℕ) :
    1 - ollivierCurvature (P ^ n) ≤ (1 - ollivierCurvature P) ^ n := by
  induction n with
  | zero =>
    obtain ⟨x₀, y₀, hxy₀⟩ := hpair
    have hset : {r : ℝ | ∃ x y : X, x ≠ y ∧
        r = 1 - wassersteinDist ((1 : Matrix X X ℝ) x) ((1 : Matrix X X ℝ) y) / dist x y} =
        {0} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      have hrow (z : X) : (1 : Matrix X X ℝ) z = diracDist z := by
        ext w; simp [Matrix.one_apply, diracDist_apply, eq_comm]
      constructor
      · rintro ⟨x, y, hxy, rfl⟩
        rw [hrow x, hrow y, wassersteinDist_diracDist, div_self (dist_ne_zero.mpr hxy), sub_self]
      · rintro rfl
        refine ⟨x₀, y₀, hxy₀, ?_⟩
        rw [hrow x₀, hrow y₀, wassersteinDist_diracDist, div_self (dist_ne_zero.mpr hxy₀),
          sub_self]
    rw [pow_zero, pow_zero, ollivierCurvature_def, hset, csInf_singleton, sub_zero]
  | succ n ih =>
    have hPn : IsStochasticMatrix (P ^ n) := hP.pow n
    have hmul := one_sub_ollivierCurvature_mul_le hpair hPn hP
    have hPnn : 0 ≤ 1 - ollivierCurvature P := sub_nonneg.mpr (ollivierCurvature_le_one hpair P)
    rw [pow_succ]
    exact hmul.trans (mul_le_mul_of_nonneg_right ih hPnn)

/-- Uniformization identity: the Poisson series representation of $e^{t (P - I)}$. -/
private lemma hasSum_exp_smul_sub_one_apply [Fintype X] [DecidableEq X] (P : Matrix X X ℝ)
    (t : ℝ) (x b : X) :
    HasSum (fun n : ℕ ↦ (Real.exp (-t) * (t ^ n / (n.factorial : ℝ))) * (P ^ n) x b)
      (NormedSpace.exp (t • (P - (1 : Matrix X X ℝ))) x b) := by
  have h0 := Matrix.hasSum_exp_smul_uniformizedChain_apply (P - 1) (by norm_num : (1 : ℝ) ≠ 0) t x b
  have hunif : Matrix.uniformizedChain (P - 1) 1 = P := by
    ext a c
    rw [Matrix.uniformizedChain_apply]
    by_cases hac : a = c
    · subst hac; simp
    · simp [hac]
  rw [hunif] at h0
  simpa [one_mul] using h0

/-- Continuous-time curvature bound for the uniformized semigroup $P_t = e^{t (P - I)}$:
for $t \ge 0$, $1 - \kappa(P_t) \le e^{-t \kappa(P)}$. -/
theorem one_sub_ollivierCurvature_exp_smul_le [Fintype X] [DecidableEq X] [MetricSpace X]
    (hpair : ∃ x y : X, x ≠ y) {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {t : ℝ} (ht : 0 ≤ t) :
    1 - ollivierCurvature (NormedSpace.exp (t • (P - 1))) ≤
      Real.exp (-t * ollivierCurvature P) := by
  let Q := P - (1 : Matrix X X ℝ)
  let Pt := NormedSpace.exp (t • Q)
  have hQ : Q.IsMarkovGenerator := hP.isMarkovGenerator_sub_one
  have hPt : IsStochasticMatrix Pt := Matrix.isStochasticMatrix_exp_smul hQ ht
  have hGC_pow (n : ℕ) :
      HasGeometricContraction (P ^ n) (1 - (1 - ollivierCurvature P) ^ n) := by
    have hle := one_sub_ollivierCurvature_pow_le hpair hP n
    exact (hasGeometricContraction_iff_le_ollivierCurvature hpair (hP.pow n) _).mpr (by linarith)
  let w : ℕ → ℝ := fun n ↦ Real.exp (-t) * (t ^ n / (n.factorial : ℝ))
  have hw_nn (n : ℕ) : 0 ≤ w n :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _))
  have hw_exp : HasSum (fun n : ℕ ↦ w n * (1 - ollivierCurvature P) ^ n)
      (Real.exp (-t * ollivierCurvature P)) := by
    have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ)
      (t * (1 - ollivierCurvature P))).mul_left (Real.exp (-t))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add,
      show -t + t * (1 - ollivierCurvature P) = -t * ollivierCurvature P by ring] at h
    refine h.congr_fun fun n ↦ ?_
    simp only [w, smul_eq_mul, mul_pow]
    ring
  have hdir : ∀ x y : X, wassersteinDist (Pt x) (Pt y) ≤
      Real.exp (-t * ollivierCurvature P) * dist x y := by
    intro x y
    rw [wassersteinDist_eq_sSup_lip (isProbDist_row hPt x) (isProbDist_row hPt y)]
    refine csSup_le ⟨0, 0, (lipConst_const (X := X) 0).trans_le zero_le_one, by simp⟩ ?_
    rintro r ⟨f, hf, rfl⟩
    have hterm (n : ℕ) :
        w n * (∑ z : X, (P ^ n) x z * f z - ∑ z : X, (P ^ n) y z * f z) ≤
          (w n * (1 - ollivierCurvature P) ^ n) * dist x y := by
      have hW : |∑ z : X, (P ^ n) x z * f z - ∑ z : X, (P ^ n) y z * f z| ≤
          (1 - ollivierCurvature P) ^ n * dist x y := by
        calc
          |∑ z : X, (P ^ n) x z * f z - ∑ z : X, (P ^ n) y z * f z|
              ≤ lipConst f * wassersteinDist ((P ^ n) x) ((P ^ n) y) :=
                abs_sum_mul_sub_sum_mul_le_lipConst_mul_wassersteinDist
                  (isProbDist_row (hP.pow n) x) (isProbDist_row (hP.pow n) y) f
          _ ≤ 1 * wassersteinDist ((P ^ n) x) ((P ^ n) y) :=
              mul_le_mul_of_nonneg_right hf (wassersteinDist_nonneg _ _)
          _ = wassersteinDist ((P ^ n) x) ((P ^ n) y) := one_mul _
          _ ≤ (1 - (1 - (1 - ollivierCurvature P) ^ n)) * dist x y :=
              (hasGeometricContraction_iff_forall_dirac (hP.pow n) _).mp (hGC_pow n) x y
          _ = (1 - ollivierCurvature P) ^ n * dist x y := by ring
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hW) (hw_nn n)).trans_eq
        (mul_assoc _ _ _).symm
    have hL : HasSum (fun n : ℕ ↦
        w n * (∑ z : X, (P ^ n) x z * f z - ∑ z : X, (P ^ n) y z * f z))
        (∑ z : X, Pt x z * f z - ∑ z : X, Pt y z * f z) := by
      have hx : HasSum (fun n : ℕ ↦ ∑ z : X, (w n * (P ^ n) x z) * f z)
          (∑ z : X, Pt x z * f z) :=
        hasSum_sum fun z _ ↦ (hasSum_exp_smul_sub_one_apply P t x z).mul_right (f z)
      have hy : HasSum (fun n : ℕ ↦ ∑ z : X, (w n * (P ^ n) y z) * f z)
          (∑ z : X, Pt y z * f z) :=
        hasSum_sum fun z _ ↦ (hasSum_exp_smul_sub_one_apply P t y z).mul_right (f z)
      refine (hx.sub hy).congr_fun fun n ↦ ?_
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub]
      refine Finset.sum_congr rfl fun z _ ↦ by ring
    exact hasSum_le hterm hL (hw_exp.mul_right (dist x y))
  have hGC_Pt : HasGeometricContraction Pt (1 - Real.exp (-t * ollivierCurvature P)) :=
    (hasGeometricContraction_iff_forall_dirac hPt _).mpr fun x y ↦ by
      rw [sub_sub_cancel]; exact hdir x y
  have hle := (hasGeometricContraction_iff_le_ollivierCurvature hpair hPt _).mp hGC_Pt
  linarith

/-- Semigroup submultiplicativity of $t \mapsto 1 - \kappa(P_t)$: for $s, t \ge 0$,
$1 - \kappa(P_{s + t}) \le (1 - \kappa(P_s)) (1 - \kappa(P_t))$. -/
theorem one_sub_ollivierCurvature_exp_smul_submul [Fintype X] [DecidableEq X] [MetricSpace X]
    (hpair : ∃ x y : X, x ≠ y) {Q : Matrix X X ℝ} (hQ : Q.IsMarkovGenerator)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    1 - ollivierCurvature (NormedSpace.exp ((s + t) • Q)) ≤
      (1 - ollivierCurvature (NormedSpace.exp (s • Q))) *
        (1 - ollivierCurvature (NormedSpace.exp (t • Q))) := by
  have hadd :
      NormedSpace.exp ((s + t) • Q) = NormedSpace.exp (s • Q) * NormedSpace.exp (t • Q) := by
    rw [add_smul]
    exact Matrix.exp_add_of_commute (s • Q) (t • Q)
      (((Commute.refl Q).smul_left s).smul_right t)
  rw [hadd]
  exact one_sub_ollivierCurvature_mul_le hpair
    (Matrix.isStochasticMatrix_exp_smul hQ hs) (Matrix.isStochasticMatrix_exp_smul hQ ht)

/-- Non-negative sectional curvature: a stochastic matrix $P$ has non-negative sectional curvature
(with respect to metric $d$) if for every $x, y \in X$ there is a coupling $\Gamma$ of
$P(x, \cdot)$ and $P(y, \cdot)$ supported on pairs $(x', y')$ with $d(x', y') \le d(x, y)$. -/
def HasNonnegSectionalCurvature [Fintype X] [MetricSpace X] (P : Matrix X X ℝ) : Prop :=
  ∀ x y : X, ∃ Γ : Matrix X X ℝ,
    IsCouplingMatrix Γ (P x) (P y) ∧ ∀ x' y' : X, dist x y < dist x' y' → Γ x' y' = 0

/-- Definitional unfolding of `HasNonnegSectionalCurvature`. -/
lemma hasNonnegSectionalCurvature_def [Fintype X] [MetricSpace X] (P : Matrix X X ℝ) :
    HasNonnegSectionalCurvature P =
      (∀ x y : X, ∃ Γ : Matrix X X ℝ,
        IsCouplingMatrix Γ (P x) (P y) ∧ ∀ x' y' : X, dist x y < dist x' y' → Γ x' y' = 0) :=
  rfl

/-- Characterization of `HasNonnegSectionalCurvature`. -/
@[simp, grind =]
lemma hasNonnegSectionalCurvature_iff [Fintype X] [MetricSpace X] (P : Matrix X X ℝ) :
    HasNonnegSectionalCurvature P ↔
      ∀ x y : X, ∃ Γ : Matrix X X ℝ,
        IsCouplingMatrix Γ (P x) (P y) ∧ ∀ x' y' : X, dist x y < dist x' y' → Γ x' y' = 0 :=
  Iff.rfl

/-- Non-negative sectional curvature implies non-negative Ollivier–Ricci curvature ($\kappa \ge 0$),
i.e., `HasGeometricContraction P 0`. -/
theorem hasGeometricContraction_zero_of_hasNonnegSectionalCurvature [Fintype X] [MetricSpace X]
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (hSec : HasNonnegSectionalCurvature P) :
    HasGeometricContraction P 0 := by
  refine (hasGeometricContraction_iff_forall_dirac hP 0).mpr fun x y ↦ ?_
  rw [sub_zero, one_mul]
  obtain ⟨Γ, hΓ, hsupp⟩ := hSec x y
  refine (wassersteinDist_le_of_isCouplingMatrix (isProbDist_row hP x) (isProbDist_row hP y)
    hΓ).trans ?_
  calc
    ∑ x' : X, ∑ y' : X, Γ x' y' * dist x' y'
        ≤ ∑ x' : X, ∑ y' : X, Γ x' y' * dist x y := by
          refine Finset.sum_le_sum fun x' _ ↦ Finset.sum_le_sum fun y' _ ↦ ?_
          by_cases hle : dist x' y' ≤ dist x y
          · exact mul_le_mul_of_nonneg_left hle (hΓ.nonneg x' y')
          · have h0 : Γ x' y' = 0 := hsupp x' y' (lt_of_not_ge hle)
            simp [h0]
    _ = dist x y := by
          simp_rw [← Finset.sum_mul]
          have htot : ∑ x' : X, ∑ y' : X, Γ x' y' = 1 := by
            simp_rw [hΓ.row_sum]
            exact hP.row_sum x
          rw [htot, one_mul]

/-- The identity matrix has non-negative sectional curvature. -/
lemma hasNonnegSectionalCurvature_one [Fintype X] [DecidableEq X] [MetricSpace X] :
    HasNonnegSectionalCurvature (1 : Matrix X X ℝ) := by
  intro x y
  refine ⟨Matrix.of fun u v ↦ diracDist x u * diracDist y v, ?_, ?_⟩
  · have hrow (z : X) : (1 : Matrix X X ℝ) z = diracDist z := by
      ext w; simp [Matrix.one_apply, diracDist_apply, eq_comm]
    rw [hrow x, hrow y]
    exact isCouplingMatrix_diracDist x y
  · intro x' y' hgt
    by_cases hx : x' = x
    · subst hx
      by_cases hy : y' = y
      · subst hy; exact absurd hgt (lt_irrefl _)
      · simp [Matrix.of_apply, diracDist_apply, hy]
    · simp [Matrix.of_apply, diracDist_apply, hx]

/-- Non-negative sectional curvature is preserved under matrix multiplication. -/
theorem HasNonnegSectionalCurvature.mul [Fintype X] [MetricSpace X] {P Q : Matrix X X ℝ}
    (hSecP : HasNonnegSectionalCurvature P) (hSecQ : HasNonnegSectionalCurvature Q) :
    HasNonnegSectionalCurvature (P * Q) := by
  intro x y
  obtain ⟨ΓP, hΓP, hsuppP⟩ := hSecP x y
  classical
  have hQ_choice : ∀ p : X × X, ∃ Γ : Matrix X X ℝ,
      IsCouplingMatrix Γ (Q p.1) (Q p.2) ∧
        ∀ x'' y'' : X, dist p.1 p.2 < dist x'' y'' → Γ x'' y'' = 0 :=
    fun p ↦ hSecQ p.1 p.2
  choose ΓQ hΓQ hsuppQ using hQ_choice
  let Γ : Matrix X X ℝ := Matrix.of fun x'' y'' ↦
    ∑ x' : X, ∑ y' : X, ΓP x' y' * ΓQ (x', y') x'' y''
  refine ⟨Γ, ⟨fun x'' y'' ↦ ?_, fun x'' ↦ ?_, fun y'' ↦ ?_⟩, fun x'' y'' hgt ↦ ?_⟩
  · exact Finset.sum_nonneg fun x' _ ↦ Finset.sum_nonneg fun y' _ ↦
      mul_nonneg (hΓP.nonneg x' y') ((hΓQ (x', y')).nonneg x'' y'')
  · simp only [Γ, Matrix.of_apply]
    rw [Finset.sum_comm]
    calc
      ∑ x' : X, ∑ y'' : X, ∑ y' : X, ΓP x' y' * ΓQ (x', y') x'' y''
          = ∑ x' : X, ∑ y' : X, ΓP x' y' * ∑ y'' : X, ΓQ (x', y') x'' y'' := by
            refine Finset.sum_congr rfl fun x' _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y' _ ↦ ?_
            rw [Finset.mul_sum]
      _ = ∑ x' : X, ∑ y' : X, ΓP x' y' * Q x' x'' :=
            Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun y' _ ↦ by
              rw [(hΓQ (x', y')).row_sum x'']
      _ = ∑ x' : X, (∑ y' : X, ΓP x' y') * Q x' x'' := by
            refine Finset.sum_congr rfl fun x' _ ↦ ?_
            rw [Finset.sum_mul]
      _ = (P * Q) x x'' := by
            rw [Matrix.mul_apply]
            exact Finset.sum_congr rfl fun x' _ ↦ by rw [hΓP.row_sum x']
  · simp only [Γ, Matrix.of_apply]
    rw [Finset.sum_comm]
    calc
      ∑ x' : X, ∑ x'' : X, ∑ y' : X, ΓP x' y' * ΓQ (x', y') x'' y''
          = ∑ x' : X, ∑ y' : X, ΓP x' y' * ∑ x'' : X, ΓQ (x', y') x'' y'' := by
            refine Finset.sum_congr rfl fun x' _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y' _ ↦ ?_
            rw [Finset.mul_sum]
      _ = ∑ x' : X, ∑ y' : X, ΓP x' y' * Q y' y'' :=
            Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun y' _ ↦ by
              rw [(hΓQ (x', y')).col_sum y'']
      _ = ∑ y' : X, (∑ x' : X, ΓP x' y') * Q y' y'' := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y' _ ↦ ?_
            rw [Finset.sum_mul]
      _ = (P * Q) y y'' := by
            rw [Matrix.mul_apply]
            exact Finset.sum_congr rfl fun y' _ ↦ by rw [hΓP.col_sum y']
  · simp only [Γ, Matrix.of_apply]
    refine Finset.sum_eq_zero fun x' _ ↦ Finset.sum_eq_zero fun y' _ ↦ ?_
    by_cases h1 : dist x y < dist x' y'
    · simp [hsuppP x' y' h1]
    · have h2 : dist x' y' < dist x'' y'' := lt_of_le_of_lt (not_lt.mp h1) hgt
      simp [hsuppQ (x', y') x'' y'' h2]

/-- Non-negative sectional curvature passes to matrix powers $P^n$. -/
lemma HasNonnegSectionalCurvature.pow [Fintype X] [DecidableEq X] [MetricSpace X]
    {P : Matrix X X ℝ} (hSec : HasNonnegSectionalCurvature P) (n : ℕ) :
    HasNonnegSectionalCurvature (P ^ n) := by
  induction n with
  | zero => simpa using hasNonnegSectionalCurvature_one
  | succ n ih =>
    rw [pow_succ']
    exact hSec.mul ih

/-- Non-negative sectional curvature is preserved under nonnegative convex combinations of
stochastic matrices. -/
lemma hasNonnegSectionalCurvature_sum [Fintype X] [MetricSpace X] {ι : Type*} (s : Finset ι)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {P : ι → Matrix X X ℝ}
    (hSec : ∀ i ∈ s, HasNonnegSectionalCurvature (P i)) :
    HasNonnegSectionalCurvature (∑ i ∈ s, w i • P i) := by
  intro x y
  classical
  have hchoice : ∀ i : ι, ∃ Γ : Matrix X X ℝ, i ∈ s →
      IsCouplingMatrix Γ (P i x) (P i y) ∧ ∀ x' y' : X, dist x y < dist x' y' → Γ x' y' = 0 :=
    fun i ↦ by
      by_cases hi : i ∈ s
      · obtain ⟨Γ, hΓ, hsupp⟩ := hSec i hi x y
        exact ⟨Γ, fun _ ↦ ⟨hΓ, hsupp⟩⟩
      · exact ⟨0, fun h ↦ absurd h hi⟩
  choose Γ hΓprop using hchoice
  refine ⟨∑ i ∈ s, w i • Γ i, ?_, fun x' y' hgt ↦ ?_⟩
  · have hm : ∀ z : X, (∑ i ∈ s, w i • P i) z = ∑ i ∈ s, w i • P i z := fun z ↦ by
      ext u; simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hm x, hm y]
    exact isCouplingMatrix_sum s hw fun i hi ↦ (hΓprop i hi).1
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [(hΓprop i hi).2 x' y' hgt, mul_zero]

/-- If $P$ has non-negative sectional curvature, then so does the uniformized continuous-time
semigroup $P_t = e^{t (P - I)}$ for every $t \ge 0$. -/
theorem hasNonnegSectionalCurvature_exp_smul_sub_one [Fintype X] [DecidableEq X] [MetricSpace X]
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (hSec : HasNonnegSectionalCurvature P)
    {t : ℝ} (ht : 0 ≤ t) :
    HasNonnegSectionalCurvature (NormedSpace.exp (t • (P - 1))) := by
  intro x y
  classical
  let w : ℕ → ℝ := fun n ↦ Real.exp (-t) * (t ^ n / (n.factorial : ℝ))
  have hw_nn (n : ℕ) : 0 ≤ w n :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _))
  have hchoice : ∀ n : ℕ, ∃ Γ : Matrix X X ℝ,
      IsCouplingMatrix Γ ((P ^ n) x) ((P ^ n) y) ∧
        ∀ x' y' : X, dist x y < dist x' y' → Γ x' y' = 0 :=
    fun n ↦ hSec.pow n x y
  choose Γn hΓn hsuppn using hchoice
  have hsummable (x' y' : X) : Summable (fun n : ℕ ↦ w n * Γn n x' y') := by
    have hnorm : Summable (fun n : ℕ ↦ ‖w n * Γn n x' y'‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) t).mul_left (Real.exp (-t))).summable
      rw [Real.norm_of_nonneg (mul_nonneg (hw_nn n) ((hΓn n).nonneg x' y'))]
      have hle : Γn n x' y' ≤ 1 := by
        calc
          Γn n x' y' ≤ ∑ b : X, Γn n x' b :=
            Finset.single_le_sum (fun b _ ↦ (hΓn n).nonneg x' b) (Finset.mem_univ y')
          _ = (P ^ n) x x' := (hΓn n).row_sum x'
          _ ≤ ∑ a : X, (P ^ n) x a :=
            Finset.single_le_sum (fun a _ ↦ (hP.pow n).nonneg x a) (Finset.mem_univ x')
          _ = 1 := (hP.pow n).row_sum x
      refine (mul_le_of_le_one_right (hw_nn n) hle).trans_eq ?_
      simp only [w, smul_eq_mul]; ring
    exact hnorm.of_norm
  let Γ : Matrix X X ℝ := Matrix.of fun x' y' ↦ ∑' n : ℕ, w n * Γn n x' y'
  refine ⟨Γ, ⟨fun x' y' ↦ ?_, fun x' ↦ ?_, fun y' ↦ ?_⟩, fun x' y' hgt ↦ ?_⟩
  · exact tsum_nonneg fun n ↦ mul_nonneg (hw_nn n) ((hΓn n).nonneg x' y')
  · simp only [Γ, Matrix.of_apply]
    have hsum1 : HasSum (fun n : ℕ ↦ ∑ y' : X, w n * Γn n x' y')
        (∑ y' : X, ∑' n : ℕ, w n * Γn n x' y') :=
      hasSum_sum fun y' _ ↦ (hsummable x' y').hasSum
    have hsum2 : HasSum (fun n : ℕ ↦ ∑ y' : X, w n * Γn n x' y')
        (NormedSpace.exp (t • (P - 1)) x x') := by
      refine (hasSum_exp_smul_sub_one_apply P t x x').congr_fun fun n ↦ ?_
      rw [← Finset.mul_sum, (hΓn n).row_sum x']
    exact hsum1.unique hsum2
  · simp only [Γ, Matrix.of_apply]
    have hsum1 : HasSum (fun n : ℕ ↦ ∑ x' : X, w n * Γn n x' y')
        (∑ x' : X, ∑' n : ℕ, w n * Γn n x' y') :=
      hasSum_sum fun x' _ ↦ (hsummable x' y').hasSum
    have hsum2 : HasSum (fun n : ℕ ↦ ∑ x' : X, w n * Γn n x' y')
        (NormedSpace.exp (t • (P - 1)) y y') := by
      refine (hasSum_exp_smul_sub_one_apply P t y y').congr_fun fun n ↦ ?_
      rw [← Finset.mul_sum, (hΓn n).col_sum y']
    exact hsum1.unique hsum2
  · simp only [Γ, Matrix.of_apply]
    have hzero : (fun n : ℕ ↦ w n * Γn n x' y') = fun _ ↦ 0 := by
      funext n; rw [hsuppn n x' y' hgt, mul_zero]
    rw [hzero, tsum_zero]

end CurvatureAndContraction

/-! ### 2. Geodesic reduction and dual Lipschitz bounds -/

section GeodesicAndLipschitz

variable {X : Type*}

/-- A set of pairs $E \subseteq X \times X$ generates the metric $d$ geodesically if every
pair $(x, y) \in X \times X$ is connected by a finite chain of steps in $E$ whose lengths sum to
$d(x, y)$. -/
def IsGeneratingSet [MetricSpace X] (E : Set (X × X)) : Prop :=
  ∀ x y : X, ∃ (n : ℕ) (γ : Fin (n + 1) → X),
    γ 0 = x ∧ γ (Fin.last n) = y ∧
    (∀ i : Fin n, (γ i.castSucc, γ i.succ) ∈ E) ∧
    ∑ i : Fin n, dist (γ i.castSucc) (γ i.succ) = dist x y

/-- Definitional unfolding of `IsGeneratingSet`. -/
lemma isGeneratingSet_def [MetricSpace X] (E : Set (X × X)) :
    IsGeneratingSet E =
      (∀ x y : X, ∃ (n : ℕ) (γ : Fin (n + 1) → X),
        γ 0 = x ∧ γ (Fin.last n) = y ∧
        (∀ i : Fin n, (γ i.castSucc, γ i.succ) ∈ E) ∧
        ∑ i : Fin n, dist (γ i.castSucc) (γ i.succ) = dist x y) :=
  rfl

/-- Geodesic reduction for geometric contraction: if $E$ generates $d$ geodesically and
$W(P(x, \cdot), P(y, \cdot)) \le (1 - \kappa) d(x, y)$ holds for all $(x, y) \in E$, then
`HasGeometricContraction P κ` holds globally. -/
theorem hasGeometricContraction_of_isGeneratingSet [Fintype X] [MetricSpace X]
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) {E : Set (X × X)} (hE : IsGeneratingSet E)
    {κ : ℝ} (hstep : ∀ x y : X, (x, y) ∈ E → wassersteinDist (P x) (P y) ≤ (1 - κ) * dist x y) :
    HasGeometricContraction P κ := by
  refine (hasGeometricContraction_iff_forall_dirac hP κ).mpr fun x y ↦ ?_
  obtain ⟨n, γ, h0, hn, hmem, hlen⟩ := hE x y
  have hchain : ∀ k : ℕ, (hk : k ≤ n) →
      wassersteinDist (P (γ 0)) (P (γ ⟨k, Nat.lt_succ_of_le hk⟩)) ≤
        (1 - κ) * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k),
          dist (γ i.castSucc) (γ i.succ) := by
    intro k hk
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have hk' : k ≤ n := Nat.le_of_lt hk
      let idx : Fin n := ⟨k, hk⟩
      have htri := wassersteinDist_triangle (isProbDist_row hP (γ 0))
        (isProbDist_row hP (γ ⟨k, Nat.lt_succ_of_le hk'⟩))
        (isProbDist_row hP (γ ⟨k + 1, Nat.lt_succ_of_le hk⟩))
      have hidx_step : wassersteinDist (P (γ ⟨k, Nat.lt_succ_of_le hk'⟩))
          (P (γ ⟨k + 1, Nat.lt_succ_of_le hk⟩)) ≤
          (1 - κ) * dist (γ idx.castSucc) (γ idx.succ) :=
        hstep _ _ (hmem idx)
      have hsplit : Finset.univ.filter (fun i : Fin n ↦ i.1 < k + 1) =
          insert idx (Finset.univ.filter (fun i : Fin n ↦ i.1 < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
          idx]
        omega
      have hnot : idx ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 < k) := by
        simp [idx]
      rw [hsplit, Finset.sum_insert hnot, mul_add]
      refine htri.trans ?_
      rw [add_comm]
      exact add_le_add hidx_step (ih hk')
  have hres := hchain n le_rfl
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.1 < n) = Finset.univ := by
    ext i; simp
  rw [hfilt, hlen, h0, show γ ⟨n, Nat.lt_succ_self n⟩ = y from hn] at hres
  exact hres

/-- Gluing lemma for finite coupling matrices: a coupling of $\mu$ with $\rho$ and a coupling of
$\rho$ with $\nu$ combine via conditional composition over $\rho$ into a coupling of $\mu$ with
$\nu$. -/
private lemma exists_isCouplingMatrix_glue [Fintype X] {μ ρ ν : X → ℝ}
    (hρ : ∀ z, 0 ≤ ρ z) {Γ₁ Γ₂ : Matrix X X ℝ} (hΓ₁ : IsCouplingMatrix Γ₁ μ ρ)
    (hΓ₂ : IsCouplingMatrix Γ₂ ρ ν) :
    ∃ Γ : Matrix X X ℝ, IsCouplingMatrix Γ μ ν ∧
      ∀ x y : X, (∀ z : X, Γ₁ x z = 0 ∨ Γ₂ z y = 0) → Γ x y = 0 := by
  classical
  let Γ : Matrix X X ℝ := Matrix.of fun x y ↦
    ∑ z : X, if ρ z = 0 then 0 else Γ₁ x z * Γ₂ z y / ρ z
  refine ⟨Γ, ⟨fun x y ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩, fun x y hzero ↦ ?_⟩
  · exact Finset.sum_nonneg fun z _ ↦ by
      split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (hΓ₁.nonneg x z) (hΓ₂.nonneg z y)) (hρ z)
  · simp only [Γ, Matrix.of_apply]
    rw [Finset.sum_comm]
    have hpt (z : X) : (∑ y : X, if ρ z = 0 then 0 else Γ₁ x z * Γ₂ z y / ρ z) = Γ₁ x z := by
      by_cases hz : ρ z = 0
      · have hle : Γ₁ x z ≤ ∑ a : X, Γ₁ a z :=
          Finset.single_le_sum (fun a _ ↦ hΓ₁.nonneg a z) (Finset.mem_univ x)
        rw [hΓ₁.col_sum z, hz] at hle
        simp [hz, le_antisymm hle (hΓ₁.nonneg x z)]
      · simp_rw [ite_eq_right hz, ← Finset.sum_div, ← Finset.mul_sum, hΓ₂.row_sum z,
          mul_div_cancel_right₀ _ hz]
    simp_rw [hpt, hΓ₁.row_sum x]
  · simp only [Γ, Matrix.of_apply]
    rw [Finset.sum_comm]
    have hpt (z : X) : (∑ x : X, if ρ z = 0 then 0 else Γ₁ x z * Γ₂ z y / ρ z) = Γ₂ z y := by
      by_cases hz : ρ z = 0
      · have hle : Γ₂ z y ≤ ∑ b : X, Γ₂ z b :=
          Finset.single_le_sum (fun b _ ↦ hΓ₂.nonneg z b) (Finset.mem_univ y)
        rw [hΓ₂.row_sum z, hz] at hle
        simp [hz, le_antisymm hle (hΓ₂.nonneg z y)]
      · simp_rw [ite_eq_right hz, ← Finset.sum_div, ← Finset.sum_mul, hΓ₁.col_sum z,
          mul_div_cancel_left₀ _ hz]
    simp_rw [hpt, hΓ₂.col_sum y]
  · simp only [Γ, Matrix.of_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    split_ifs
    · rfl
    · rcases hzero z with h0 | h0 <;> simp [h0]

/-- Geodesic reduction for non-negative sectional curvature: if $E$ generates $d$ geodesically and
every $(x, y) \in E$ admits a distance-nonincreasing coupling of $P(x, \cdot)$ and $P(y, \cdot)$,
then `HasNonnegSectionalCurvature P` holds globally. -/
theorem hasNonnegSectionalCurvature_of_isGeneratingSet [Fintype X] [MetricSpace X]
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) {E : Set (X × X)} (hE : IsGeneratingSet E)
    (hstep : ∀ x y : X, (x, y) ∈ E → ∃ Γ : Matrix X X ℝ,
      IsCouplingMatrix Γ (P x) (P y) ∧ ∀ x' y' : X, dist x y < dist x' y' → Γ x' y' = 0) :
    HasNonnegSectionalCurvature P := by
  classical
  intro x y
  obtain ⟨n, γ, h0, hn, hmem, hlen⟩ := hE x y
  have hchain : ∀ k : ℕ, (hk : k ≤ n) → ∃ Γ : Matrix X X ℝ,
      IsCouplingMatrix Γ (P (γ 0)) (P (γ ⟨k, Nat.lt_succ_of_le hk⟩)) ∧
        ∀ x' y' : X,
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k),
            dist (γ i.castSucc) (γ i.succ)) < dist x' y' → Γ x' y' = 0 := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨Matrix.diagonal (P (γ 0)), isCouplingMatrix_diagonal (fun z ↦ hP.nonneg (γ 0) z),
        fun x' y' hgt ↦ ?_⟩
      simp only [not_lt_zero] at hgt
      have hne : x' ≠ y' := fun h ↦ by subst h; simp at hgt
      exact Matrix.diagonal_apply_ne (P (γ 0)) hne
    | succ k ih =>
      have hk' : k ≤ n := Nat.le_of_lt hk
      obtain ⟨Γ₁, hΓ₁, hsupp₁⟩ := ih hk'
      let idx : Fin n := ⟨k, hk⟩
      obtain ⟨Γ₂, hΓ₂, hsupp₂⟩ := hstep _ _ (hmem idx)
      obtain ⟨Γ, hΓ, hsupp⟩ := exists_isCouplingMatrix_glue (fun z ↦ hP.nonneg _ z) hΓ₁ hΓ₂
      refine ⟨Γ, hΓ, fun x' y' hgt ↦ hsupp x' y' fun z ↦ ?_⟩
      have hsplit : Finset.univ.filter (fun i : Fin n ↦ i.1 < k + 1) =
          insert idx (Finset.univ.filter (fun i : Fin n ↦ i.1 < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
          idx]
        omega
      have hnot : idx ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 < k) := by simp [idx]
      rw [hsplit, Finset.sum_insert hnot] at hgt
      by_cases h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k),
          dist (γ i.castSucc) (γ i.succ)) < dist x' z
      · exact Or.inl (hsupp₁ x' z h1)
      · refine Or.inr (hsupp₂ z y' ?_)
        have htri : dist x' y' ≤ dist x' z + dist z y' := dist_triangle x' z y'
        have h1' : dist x' z ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k),
            dist (γ i.castSucc) (γ i.succ) := not_lt.mp h1
        linarith
  obtain ⟨Γ, hΓ, hsupp⟩ := hchain n le_rfl
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.1 < n) = Finset.univ := by
    ext i; simp
  have hΓ' : IsCouplingMatrix Γ (P x) (P y) := by
    rwa [h0, show γ ⟨n, Nat.lt_succ_self n⟩ = y from hn] at hΓ
  refine ⟨Γ, hΓ', fun x' y' hgt ↦ hsupp x' y' ?_⟩
  rw [hfilt, hlen]
  exact hgt

/-- Dual Lipschitz contraction of $P$: if $P$ has geometric contraction rate $\kappa$, then
$\mathrm{lip}(P f) \le (1 - \kappa) \, \mathrm{lip}(f)$ for every $f : X \to \mathbb{R}$. -/
theorem lipConst_mulVec_le [Fintype X] [MetricSpace X] {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) {κ : ℝ} (hκ : κ ≤ 1) (hGC : HasGeometricContraction P κ)
    (f : X → ℝ) :
    lipConst (P *ᵥ f) ≤ (1 - κ) * lipConst f := by
  refine (lipConst_le_iff (mul_nonneg (sub_nonneg.mpr hκ) (lipConst_nonneg f))).mpr fun x y ↦ ?_
  have hdir := (hasGeometricContraction_iff_forall_dirac hP κ).mp hGC x y
  have happly (z : X) : (P *ᵥ f) z = ∑ w : X, P z w * f w := rfl
  rw [happly x, happly y]
  calc
    |∑ w : X, P x w * f w - ∑ w : X, P y w * f w|
        ≤ lipConst f * wassersteinDist (P x) (P y) :=
          abs_sum_mul_sub_sum_mul_le_lipConst_mul_wassersteinDist
            (isProbDist_row hP x) (isProbDist_row hP y) f
    _ ≤ lipConst f * ((1 - κ) * dist x y) :=
          mul_le_mul_of_nonneg_left hdir (lipConst_nonneg f)
    _ = ((1 - κ) * lipConst f) * dist x y := by ring

/-- Dual Lipschitz contraction in terms of `ollivierCurvature P`:
$\mathrm{lip}(P f) \le (1 - \kappa(P)) \, \mathrm{lip}(f)$ whenever $X$ has at least two
points. -/
theorem lipConst_mulVec_le_ollivierCurvature [Fintype X] [MetricSpace X]
    (hpair : ∃ x y : X, x ≠ y) {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (f : X → ℝ) :
    lipConst (P *ᵥ f) ≤ (1 - ollivierCurvature P) * lipConst f :=
  lipConst_mulVec_le hP (ollivierCurvature_le_one hpair P)
    (hasGeometricContraction_ollivierCurvature hP) f

/-- Logarithmic Lipschitz control for any matrix $Q$ with non-negative sectional curvature,
assuming $f > 0$ and $Q f > 0$. -/
theorem lipConst_log_mulVec_le_of_hasNonnegSectionalCurvature [Fintype X] [MetricSpace X]
    {Q : Matrix X X ℝ} (hSec : HasNonnegSectionalCurvature Q)
    {f : X → ℝ} (hf : ∀ x, 0 < f x) (hpos : ∀ x, 0 < (Q *ᵥ f) x) :
    lipConst (fun x ↦ Real.log ((Q *ᵥ f) x)) ≤ lipConst (fun x ↦ Real.log (f x)) := by
  have h_log_le (u v : X) :
      Real.log ((Q *ᵥ f) u) - Real.log ((Q *ᵥ f) v) ≤
        lipConst (fun z ↦ Real.log (f z)) * dist u v := by
    obtain ⟨Γ, hΓ, hsupp⟩ := hSec u v
    let L := lipConst (fun z ↦ Real.log (f z))
    have hL : 0 ≤ L := lipConst_nonneg _
    have hsum_u : (Q *ᵥ f) u = ∑ a : X, ∑ b : X, Γ a b * f a := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_mul, hΓ.row_sum a]
    have hsum_v : (Q *ᵥ f) v = ∑ a : X, ∑ b : X, Γ a b * f b := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_mul, hΓ.col_sum b]
    have hpt (a b : X) : Γ a b * f a ≤ Γ a b * (Real.exp (L * dist u v) * f b) := by
      by_cases hgt : dist u v < dist a b
      · simp [hsupp a b hgt]
      · have hle : dist a b ≤ dist u v := not_lt.mp hgt
        have hlog : Real.log (f a) - Real.log (f b) ≤ L * dist a b :=
          (le_abs_self _).trans
            (abs_sub_le_lipConst_mul_dist (fun z ↦ Real.log (f z)) a b)
        have hexp : f a ≤ Real.exp (L * dist u v) * f b := by
          calc
            f a = Real.exp (Real.log (f a)) := (Real.exp_log (hf a)).symm
            _ ≤ Real.exp (L * dist a b + Real.log (f b)) := Real.exp_le_exp.mpr (by linarith)
            _ = Real.exp (L * dist a b) * f b := by rw [Real.exp_add, Real.exp_log (hf b)]
            _ ≤ Real.exp (L * dist u v) * f b :=
              mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hL)) (hf b).le
        exact mul_le_mul_of_nonneg_left hexp (hΓ.nonneg a b)
    have hmul_le : (Q *ᵥ f) u ≤ Real.exp (L * dist u v) * (Q *ᵥ f) v := by
      rw [hsum_u, hsum_v, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      exact (hpt a b).trans_eq (by ring)
    have hlog_step : Real.log ((Q *ᵥ f) u) ≤ L * dist u v + Real.log ((Q *ᵥ f) v) := by
      calc
        Real.log ((Q *ᵥ f) u)
            ≤ Real.log (Real.exp (L * dist u v) * (Q *ᵥ f) v) :=
              Real.log_le_log (hpos u) hmul_le
        _ = L * dist u v + Real.log ((Q *ᵥ f) v) := by
              rw [Real.log_mul (Real.exp_pos _).ne' (hpos v).ne', Real.log_exp]
    linarith
  refine (lipConst_le_iff (lipConst_nonneg _)).mpr fun x y ↦ ?_
  exact abs_sub_le_iff.mpr ⟨h_log_le x y, by simpa only [dist_comm] using h_log_le y x⟩

/-- Logarithmic Lipschitz control: under non-negative sectional curvature of $P^\star$, for any
positive observable $f : X \to (0, \infty)$,
$\mathrm{lip}(\log(P^\star f)) \le \mathrm{lip}(\log f)$. -/
theorem lipConst_log_adjointMatrix_mulVec_le [Fintype X] [MetricSpace X]
    {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π)
    (hπ : ∀ x, 0 < π x) (hSec : HasNonnegSectionalCurvature (adjointMatrix P π))
    {f : X → ℝ} (hf : ∀ x, 0 < f x) :
    lipConst (fun x ↦ Real.log ((adjointMatrix P π *ᵥ f) x)) ≤
      lipConst (fun x ↦ Real.log (f x)) := by
  have hAdj := isStochasticMatrix_adjointMatrix hP hstat hπ
  refine lipConst_log_mulVec_le_of_hasNonnegSectionalCurvature hSec hf fun x ↦ ?_
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hAdj.row_sum x]; exact one_ne_zero)
  have hy_pos : 0 < adjointMatrix P π x y :=
    lt_of_le_of_ne (hAdj.nonneg x y) (Ne.symm hy)
  exact lt_of_lt_of_le (mul_pos hy_pos (hf y))
    (Finset.single_le_sum (fun z _ ↦ mul_nonneg (hAdj.nonneg x z) (hf z).le) (Finset.mem_univ y))

end GeodesicAndLipschitz

end Papers.arxiv_2401_17148
