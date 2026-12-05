module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Pablo Burgard, João Vitor Pamplona,
   "Fair Generalized Linear Mixed Models", arXiv:2405.09273 (v1),
   https://arxiv.org/abs/2405.09273. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.LinearEqualityKKT
public import PaperLib.Statistics.GeneralizedLinear.LogisticLink
public import Papers.arxiv_2405_09273.CRLR
public import Papers.arxiv_2405_09273.Defs
public import Papers.arxiv_2405_09273.Metrics
public import Papers.arxiv_2405_09273.Objectives

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# KKT Sensitivity Analysis for Multi-Sensitive-Feature Fair Logistic Regression and Fair CRLR

Karush–Kuhn–Tucker (KKT) optimality systems, Lagrangian gradients (in sigmoid and exponential
forms), unconditional multiplier existence under Linearity Constraint Qualification, uniqueness
under linear independence, closed-form scalar multipliers, shadow-price subgradient bounds, and
concrete two-stratum witnesses for Jan Pablo Burgard and João Vitor Pamplona,
*Fair Generalized Linear Mixed Models* (`arXiv:2405.09273v1`, `appendix.tex` lines 4–50 & 74–128,
and `chapter5.tex` Section 4.1).
-/

@[expose] public section

namespace Papers.arxiv_2405_09273

open PaperLib Optimization

namespace ProbabilityTheory
export PaperLib.Statistics.GeneralizedLinear (
  logisticLink logisticLink_eq_sigmoid neg_bernoulliNLL_deriv_exp_identity)
end ProbabilityTheory

private lemma piLp_sum_apply {ι κ : Type*} [Fintype κ] (f : κ → EuclideanSpace ℝ ι) (r : ι) :
    (∑ k : κ, f k) r = ∑ k : κ, f k r := by
  classical
  induction (Finset.univ : Finset κ) using Finset.induction with
  | empty => simp
  | insert k s hk ih => simp [Finset.sum_insert hk, ih]

private lemma hasGradientAt_add_fun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' θ : E}
    (hf : HasGradientAt f f' θ) (hg : HasGradientAt g g' θ) :
    HasGradientAt (fun v ↦ f v + g v) (f' + g') θ := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢; rw [map_add]; exact hf.add hg

private lemma hasGradientAt_sub_const_fun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {f' θ : E} (c : ℝ) (hf : HasGradientAt f f' θ) :
    HasGradientAt (fun v ↦ f v - c) f' θ := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢; exact hf.sub_const c

private lemma hasGradientAt_const_mul_fun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {f' θ : E} (c : ℝ) (hf : HasGradientAt f f' θ) :
    HasGradientAt (fun v ↦ c * f v) (c • f') θ := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢; rw [map_smul]; exact hf.const_smul c

private lemma hasGradientAt_inner_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a θ : E) : HasGradientAt (fun v : E ↦ inner ℝ a v) a θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (innerSL ℝ a).hasFDerivAt.congr_fderiv ?_; ext v; simp

private lemma hasGradientAt_sum_finset {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (s : Finset ι) (f : ι → E → ℝ) (g : ι → E) (θ : E)
    (h : ∀ i ∈ s, HasGradientAt (f i) (g i) θ) :
    HasGradientAt (fun v ↦ ∑ i ∈ s, f i v) (∑ i ∈ s, g i) θ := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa only [Finset.sum_empty, map_zero] using hasFDerivAt_const (0 : ℝ) θ
  | insert i t hi ih =>
    simpa only [Finset.sum_insert hi] using hasGradientAt_add_fun
      (h i (Finset.mem_insert_self i t)) (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma hasGradientAt_linearEqLagrangian {E κ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype κ]
    {f : E → ℝ} {g x : E} (hf : HasGradientAt f g x) (c : κ → E) (b ζ : κ → ℝ) :
    HasGradientAt (fun w ↦ Optimization.linearEqLagrangian f c b w ζ)
      (g + ∑ k : κ, ζ k • c k) x :=
  hasGradientAt_add_fun hf <| hasGradientAt_sum_finset Finset.univ _ _ x fun k _ ↦
    hasGradientAt_const_mul_fun (ζ k) (hasGradientAt_sub_const_fun (b k)
      (hasGradientAt_inner_right (c k) x))

/-! ### 1. Multi-Sensitive-Feature Fair Logistic Regression KKT Sensitivity -/

section MultiSensitiveFairLogit

/-- Replaces the sensitive feature vector of a flat sample `D` with `s : Fin N → ℝ` while
preserving covariates and binary responses. -/
def FlatSample.withSensitive {N p : ℕ} (D : FlatSample N p) (s : Fin N → ℝ) : FlatSample N p :=
  ⟨D.covariates, s, D.response⟩

@[simp, grind =]
theorem FlatSample.withSensitive_covariates {N p : ℕ} (D : FlatSample N p) (s : Fin N → ℝ) :
    (D.withSensitive s).covariates = D.covariates := rfl

@[simp, grind =]
theorem FlatSample.withSensitive_sensitive {N p : ℕ} (D : FlatSample N p) (s : Fin N → ℝ) :
    (D.withSensitive s).sensitive = s := rfl

@[simp, grind =]
theorem FlatSample.withSensitive_response {N p : ℕ} (D : FlatSample N p) (s : Fin N → ℝ) :
    (D.withSensitive s).response = D.response := rfl

/-- Fairness covariance constraint vector `(1 / N) ∑_{\ell=1}^N (s_\ell^k - \bar{s^k}) x^\ell`
for the `k`-th sensitive attribute `sAttr k` in Fair Logistic Regression. -/
noncomputable def multiFairLogitConstraintVec {N p K : ℕ} (D : FlatSample N p)
    (sAttr : Fin K → Fin N → ℝ) (k : Fin K) : EuclideanSpace ℝ (Fin p) :=
  fairLogitConstraintVec (D.withSensitive (sAttr k))

/-- Exact `c = 0` feasible subspace
`{β | ∀ k : Fin K, ⟪multiFairLogitConstraintVec D sAttr k, β⟫ = 0}` for Fair Logistic Regression
with `K` sensitive features. -/
noncomputable def multiFairLogitFeasibleSet {N p K : ℕ} (D : FlatSample N p)
    (sAttr : Fin K → Fin N → ℝ) : Set (EuclideanSpace ℝ (Fin p)) :=
  Optimization.linearEqFeasibleSet (multiFairLogitConstraintVec D sAttr) 0

@[simp, grind =]
theorem mem_multiFairLogitFeasibleSet_iff {N p K : ℕ} {D : FlatSample N p}
    {sAttr : Fin K → Fin N → ℝ} {β : EuclideanSpace ℝ (Fin p)} :
    β ∈ multiFairLogitFeasibleSet D sAttr ↔
      ∀ k : Fin K, fairLogitCovariance (D.withSensitive (sAttr k)) β = 0 := by
  rw [multiFairLogitFeasibleSet, mem_linearEqFeasibleSet_iff]
  refine forall_congr' fun k ↦ ?_
  rw [Pi.zero_apply, multiFairLogitConstraintVec, fairLogitCovariance_eq_inner]

/-- Lagrangian functional `fairLogitObj D β + ∑ k : Fin K, ζ k * fairLogitCovariance ...` for
multi-sensitive-feature Fair Logistic Regression at `c = 0`. -/
noncomputable def multiFairLogitLagrangian {N p K : ℕ} (D : FlatSample N p)
    (sAttr : Fin K → Fin N → ℝ) (β : EuclideanSpace ℝ (Fin p)) (ζ : Fin K → ℝ) : ℝ :=
  Optimization.linearEqLagrangian (fairLogitObj D) (multiFairLogitConstraintVec D sAttr) 0 β ζ

@[simp, grind =]
theorem multiFairLogitLagrangian_apply {N p K : ℕ} (D : FlatSample N p)
    (sAttr : Fin K → Fin N → ℝ) (β : EuclideanSpace ℝ (Fin p)) (ζ : Fin K → ℝ) :
    multiFairLogitLagrangian D sAttr β ζ =
      fairLogitObj D β +
        ∑ k : Fin K, ζ k * fairLogitCovariance (D.withSensitive (sAttr k)) β := by
  rw [multiFairLogitLagrangian, linearEqLagrangian_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.zero_apply, sub_zero, multiFairLogitConstraintVec, fairLogitCovariance_eq_inner]

/-- Euclidean gradient `∑_{\ell=1}^N (Real.sigmoid ⟪x^\ell, β⟫ - y_\ell) x^\ell` of
`fairLogitObj D`. -/
noncomputable def fairLogitGrad {N p : ℕ} (D : FlatSample N p)
    (β : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  ∑ l : Fin N, (Real.sigmoid (inner ℝ (D.covariates l) β) - D.response l) • D.covariates l

/-- Gradient `fairLogitGrad D β + ∑ k : Fin K, ζ k • multiFairLogitConstraintVec D sAttr k`
of the multi-sensitive-feature Fair Logistic Regression Lagrangian. -/
noncomputable def multiFairLogitLagrangianGrad {N p K : ℕ} (D : FlatSample N p)
    (sAttr : Fin K → Fin N → ℝ) (β : EuclideanSpace ℝ (Fin p)) (ζ : Fin K → ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  fairLogitGrad D β + ∑ k : Fin K, ζ k • multiFairLogitConstraintVec D sAttr k

/-- Exact Euclidean gradient of `w ↦ multiFairLogitLagrangian D sAttr w ζ` at `β`. -/
theorem hasGradientAt_multiFairLogitLagrangian {N p K : ℕ} (D : FlatSample N p)
    (sAttr : Fin K → Fin N → ℝ) (β : EuclideanSpace ℝ (Fin p)) (ζ : Fin K → ℝ) :
    HasGradientAt (fun w ↦ multiFairLogitLagrangian D sAttr w ζ)
      (multiFairLogitLagrangianGrad D sAttr β ζ) β :=
  hasGradientAt_linearEqLagrangian (hasGradientAt_fairLogitObj D β)
    (multiFairLogitConstraintVec D sAttr) 0 ζ

/-- Equivalence between the `1 / N`-scaled KKT stationarity equation
`multiFairLogitLagrangianGrad D sAttr β ζ = 0` and the unscaled KKT equation `\label{eqsa}` in
`appendix.tex` under the multiplier rescaling `\tilde{\zeta}_k = \zeta_k / N`. -/
theorem multiFairLogitLagrangianGrad_eq_rescaled {N p K : ℕ} (D : FlatSample N p)
    (sAttr : Fin K → Fin N → ℝ) (β : EuclideanSpace ℝ (Fin p)) (ζ : Fin K → ℝ) :
    multiFairLogitLagrangianGrad D sAttr β ζ = 0 ↔
      (∑ l : Fin N,
          (ProbabilityTheory.logisticLink (inner ℝ (D.covariates l) β) - D.response l) •
            D.covariates l) +
        ∑ k : Fin K,
          (ζ k / (N : ℝ)) •
            ∑ l : Fin N, (D.withSensitive (sAttr k)).centeredSensitive l • D.covariates l = 0 := by
  have heq :
      multiFairLogitLagrangianGrad D sAttr β ζ =
        (∑ l : Fin N,
            (ProbabilityTheory.logisticLink (inner ℝ (D.covariates l) β) - D.response l) •
              D.covariates l) +
          ∑ k : Fin K,
            (ζ k / (N : ℝ)) •
              ∑ l : Fin N, (D.withSensitive (sAttr k)).centeredSensitive l • D.covariates l := by
    rw [multiFairLogitLagrangianGrad, fairLogitGrad]
    congr 1
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [ProbabilityTheory.logisticLink_eq_sigmoid]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [multiFairLogitConstraintVec, fairLogitConstraintVec_def, smul_smul, mul_one_div]; rfl
  rw [heq]

/-- **Unconditional KKT theorem for multi-sensitive-feature Fair Logistic Regression**: without any
linear independence assumption on the sensitive constraint vectors, `β` minimizes `fairLogitObj D`
on `multiFairLogitFeasibleSet D sAttr` if and only if there exist multipliers `ζ : Fin K → ℝ`
satisfying `IsLinearEqKKTPoint`. -/
theorem isMinOn_multiFairLogitFeasibleSet_iff_exists_kkt {N p K : ℕ} (D : FlatSample N p)
    (sAttr : Fin K → Fin N → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    (β ∈ multiFairLogitFeasibleSet D sAttr ∧
      IsMinOn (fairLogitObj D) (multiFairLogitFeasibleSet D sAttr) β) ↔
      ∃ ζ : Fin K → ℝ,
        IsLinearEqKKTPoint (fairLogitGrad D) (multiFairLogitConstraintVec D sAttr) 0 β ζ :=
  isMinOn_linearEqFeasibleSet_iff_exists_isLinearEqKKTPoint
    (convexOn_univ_fairLogitObj D) (fun w ↦ (hasGradientAt_fairLogitObj D w).hasFDerivAt)
    (multiFairLogitConstraintVec D sAttr) 0 β

/-- Uniqueness of the Lagrange multiplier vector `ζ : Fin K → ℝ` in Fair Logistic Regression when
the `K` sensitive constraint vectors are linearly independent. -/
theorem unique_multiplier_multiFairLogit_of_linearIndependent {N p K : ℕ} (D : FlatSample N p)
    (sAttr : Fin K → Fin N → ℝ)
    (hc : LinearIndependent ℝ (multiFairLogitConstraintVec D sAttr))
    {β : EuclideanSpace ℝ (Fin p)} {ζ₁ ζ₂ : Fin K → ℝ}
    (h₁ : IsLinearEqKKTPoint (fairLogitGrad D) (multiFairLogitConstraintVec D sAttr) 0 β ζ₁)
    (h₂ : IsLinearEqKKTPoint (fairLogitGrad D) (multiFairLogitConstraintVec D sAttr) 0 β ζ₂) :
    ζ₁ = ζ₂ :=
  h₁.unique_of_linearIndependent hc h₂

/-- Closed-form single-attribute (`K = 1`) Lagrange multiplier formula
`ζ 0 = -⟪fairLogitGrad D β, c 0⟫ / ‖c 0‖ ^ 2` when `c 0 ≠ 0`. -/
theorem scalar_multiFairLogit_multiplier_eq {N p : ℕ} (D : FlatSample N p)
    (sAttr : Fin 1 → Fin N → ℝ) (hc : multiFairLogitConstraintVec D sAttr 0 ≠ 0)
    {β : EuclideanSpace ℝ (Fin p)} {ζ : Fin 1 → ℝ}
    (h : multiFairLogitLagrangianGrad D sAttr β ζ = 0) :
    ζ 0 = -inner ℝ (fairLogitGrad D β) (multiFairLogitConstraintVec D sAttr 0) /
      ‖multiFairLogitConstraintVec D sAttr 0‖ ^ 2 := by
  have hstat : fairLogitGrad D β + ζ 0 • multiFairLogitConstraintVec D sAttr 0 = 0 := by
    simpa [multiFairLogitLagrangianGrad, Fin.sum_univ_one] using h
  exact scalarLinearEq_multiplier_eq hc hstat

/-- Supporting-hyperplane shadow-price subgradient bound for Fair Logistic Regression optimal
values under perturbations `b₁, b₂ : Fin K → ℝ` of the fairness covariance targets (`chapter5.tex`,
Section 4.1). -/
theorem multiFairLogitOptimalValue_subgradient_bound {N p K : ℕ} (D : FlatSample N p)
    (sAttr : Fin K → Fin N → ℝ) {b₁ b₂ : Fin K → ℝ}
    {β₁ β₂ : EuclideanSpace ℝ (Fin p)} {ζ₁ ζ₂ : Fin K → ℝ}
    (hkkt₁ : IsLinearEqKKTPoint (fairLogitGrad D) (multiFairLogitConstraintVec D sAttr) b₁ β₁ ζ₁)
    (hkkt₂ : IsLinearEqKKTPoint (fairLogitGrad D) (multiFairLogitConstraintVec D sAttr) b₂ β₂ ζ₂) :
    linearEqOptimalValue (fairLogitObj D) (multiFairLogitConstraintVec D sAttr) b₂ -
      linearEqOptimalValue (fairLogitObj D) (multiFairLogitConstraintVec D sAttr) b₁ ≥
      -∑ k : Fin K, ζ₁ k * (b₂ k - b₁ k) :=
  linearEqOptimalValue_subgradient_bound (convexOn_univ_fairLogitObj D)
    (fun w ↦ (hasGradientAt_fairLogitObj D w).hasFDerivAt) hkkt₁ hkkt₂

end MultiSensitiveFairLogit

/-! ### 2. Multi-Sensitive-Feature Fair CRLR KKT Sensitivity -/

section MultiSensitiveFairCRLR

/-- Replaces the sensitive attribute of a stratified sample `S` with
`s : ∀ i : Fin n, Fin (S.clusterSize i) → ℝ` while preserving cluster sizes, covariates, and
responses. -/
def StratifiedSample.withSensitive {n p : ℕ} (S : StratifiedSample n p)
    (s : ∀ i : Fin n, Fin (S.clusterSize i) → ℝ) : StratifiedSample n p :=
  ⟨S.clusterSize, S.fixedCovariates, s, S.response⟩

@[simp, grind =]
theorem StratifiedSample.withSensitive_clusterSize {n p : ℕ} (S : StratifiedSample n p)
    (s : ∀ i : Fin n, Fin (S.clusterSize i) → ℝ) :
    (S.withSensitive s).clusterSize = S.clusterSize := rfl

@[simp, grind =]
theorem StratifiedSample.withSensitive_totalSize {n p : ℕ} (S : StratifiedSample n p)
    (s : ∀ i : Fin n, Fin (S.clusterSize i) → ℝ) :
    (S.withSensitive s).totalSize = S.totalSize := rfl

/-- Packed Riesz fairness constraint vector in `EuclideanSpace ℝ (Fin (p + n))` for the `k`-th
sensitive feature `sAttr k` in Fair CRLR. -/
noncomputable def multiFairCRLRConstraintVec {n p K : ℕ} (S : StratifiedSample n p)
    (sAttr : Fin K → ∀ i : Fin n, Fin (S.clusterSize i) → ℝ) (k : Fin K) :
    EuclideanSpace ℝ (Fin (p + n)) :=
  packCRLRParam (fairCRLRConstraintVec (S.withSensitive (sAttr k))).1
    (fairCRLRConstraintVec (S.withSensitive (sAttr k))).2

/-- Exact `c = 0` feasible subspace in `EuclideanSpace ℝ (Fin (p + n))` for Fair CRLR with `K`
sensitive features. -/
noncomputable def multiFairCRLRFeasibleSet {n p K : ℕ} (S : StratifiedSample n p)
    (sAttr : Fin K → ∀ i : Fin n, Fin (S.clusterSize i) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (p + n))) :=
  Optimization.linearEqFeasibleSet (multiFairCRLRConstraintVec S sAttr) 0

@[simp, grind =]
theorem mem_multiFairCRLRFeasibleSet_iff {n p K : ℕ} {S : StratifiedSample n p}
    {sAttr : Fin K → ∀ i : Fin n, Fin (S.clusterSize i) → ℝ}
    {θ : EuclideanSpace ℝ (Fin (p + n))} :
    θ ∈ multiFairCRLRFeasibleSet S sAttr ↔
      ∀ k : Fin K, fairCRLRCovariance (S.withSensitive (sAttr k)) (unpackCRLRParam θ) = 0 := by
  rw [multiFairCRLRFeasibleSet, mem_linearEqFeasibleSet_iff]
  refine forall_congr' fun k ↦ ?_
  rw [Pi.zero_apply, multiFairCRLRConstraintVec, fairCRLRCovariance_unpackCRLRParam_eq_inner]

/-- Lagrangian functional for multi-sensitive-feature Fair CRLR at `c = 0`. -/
noncomputable def multiFairCRLRLagrangian {n p K : ℕ} (S : StratifiedSample n p) (lam : ℝ)
    (sAttr : Fin K → ∀ i : Fin n, Fin (S.clusterSize i) → ℝ)
    (θ : EuclideanSpace ℝ (Fin (p + n))) (ζ : Fin K → ℝ) : ℝ :=
  Optimization.linearEqLagrangian (fun v ↦ crlrObj S lam (unpackCRLRParam v))
    (multiFairCRLRConstraintVec S sAttr) 0 θ ζ

@[simp, grind =]
theorem multiFairCRLRLagrangian_apply {n p K : ℕ} (S : StratifiedSample n p) (lam : ℝ)
    (sAttr : Fin K → ∀ i : Fin n, Fin (S.clusterSize i) → ℝ)
    (θ : EuclideanSpace ℝ (Fin (p + n))) (ζ : Fin K → ℝ) :
    multiFairCRLRLagrangian S lam sAttr θ ζ =
      crlrObj S lam (unpackCRLRParam θ) +
        ∑ k : Fin K, ζ k * fairCRLRCovariance (S.withSensitive (sAttr k)) (unpackCRLRParam θ) := by
  rw [multiFairCRLRLagrangian, linearEqLagrangian_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.zero_apply, sub_zero, multiFairCRLRConstraintVec,
    fairCRLRCovariance_unpackCRLRParam_eq_inner]

/-- Packed Hilbert-space gradient of `multiFairCRLRLagrangian S lam sAttr · ζ` on
`EuclideanSpace ℝ (Fin (p + n))`. -/
noncomputable def multiFairCRLRLagrangianGrad {n p K : ℕ} (S : StratifiedSample n p) (lam : ℝ)
    (sAttr : Fin K → ∀ i : Fin n, Fin (S.clusterSize i) → ℝ)
    (θ : EuclideanSpace ℝ (Fin (p + n))) (ζ : Fin K → ℝ) :
    EuclideanSpace ℝ (Fin (p + n)) :=
  packCRLRParam (crlrGrad S lam (unpackCRLRParam θ)).1 (crlrGrad S lam (unpackCRLRParam θ)).2 +
    ∑ k : Fin K, ζ k • multiFairCRLRConstraintVec S sAttr k

/-- Exact Hilbert-space gradient of `v ↦ multiFairCRLRLagrangian S lam sAttr v ζ` at `θ`. -/
theorem hasGradientAt_multiFairCRLRLagrangian {n p K : ℕ} (S : StratifiedSample n p) (lam : ℝ)
    (sAttr : Fin K → ∀ i : Fin n, Fin (S.clusterSize i) → ℝ)
    (θ : EuclideanSpace ℝ (Fin (p + n))) (ζ : Fin K → ℝ) :
    HasGradientAt (fun v ↦ multiFairCRLRLagrangian S lam sAttr v ζ)
      (multiFairCRLRLagrangianGrad S lam sAttr θ ζ) θ :=
  hasGradientAt_linearEqLagrangian (hasGradientAt_crlrObj S lam θ)
    (multiFairCRLRConstraintVec S sAttr) 0 ζ

/-- Equivalence between the exponential form of the Fair CRLR fixed-effects partial gradient
(`appendix.tex`, `\nabla_\beta \mathcal{L}`) and the sigmoid form `(crlrGrad S lam (β, b)).1`. -/
theorem exp_form_grad_beta_eq {n p : ℕ} (S : StratifiedSample n p)
    (β : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin n)) :
    -(∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
        (S.response i j * (1 / (1 + Real.exp (inner ℝ (S.fixedCovariates i j) β + b i))) -
          (1 - S.response i j) *
            (1 / (1 + Real.exp (-(inner ℝ (S.fixedCovariates i j) β + b i))))) •
        S.fixedCovariates i j) =
      ∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
        (Real.sigmoid (inner ℝ (S.fixedCovariates i j) β + b i) - S.response i j) •
          S.fixedCovariates i j := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← neg_smul, ProbabilityTheory.neg_bernoulliNLL_deriv_exp_identity (S.response i j)
    (inner ℝ (S.fixedCovariates i j) β + b i)]

/-- Equivalence between the exponential form of the `i`-th random-effect partial derivative
(`appendix.tex`, `\nabla_{b_i} \mathcal{L}`) and `(crlrGrad S lam (β, b)).2 i`. -/
theorem exp_form_grad_b_eq {n p : ℕ} (S : StratifiedSample n p) (lam : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    -(∑ j : Fin (S.clusterSize i),
        (S.response i j * (1 / (1 + Real.exp (inner ℝ (S.fixedCovariates i j) β + b i))) -
          (1 - S.response i j) *
            (1 / (1 + Real.exp (-(inner ℝ (S.fixedCovariates i j) β + b i)))))) +
        2 * lam * b i =
      (crlrGrad S lam (β, b)).2 i := by
  rw [crlrGrad_def, PiLp.toLp_apply, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact ProbabilityTheory.neg_bernoulliNLL_deriv_exp_identity (S.response i j)
    (inner ℝ (S.fixedCovariates i j) β + b i)

private lemma convexOn_univ_crlrObj_unpack {n p : ℕ} (S : StratifiedSample n p)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ
      (fun v : EuclideanSpace ℝ (Fin (p + n)) ↦ crlrObj S lam (unpackCRLRParam v)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hunp : unpackCRLRParam (a • u + b • v) = a • unpackCRLRParam u + b • unpackCRLRParam v := by
    ext r <;> simp [unpackCRLRParam_def]
  dsimp only; rw [hunp]
  exact (convexOn_univ_crlrObj S hlam).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- **Unconditional KKT theorem for multi-sensitive-feature Fair CRLR**: when `0 ≤ lam`, without
any linear independence assumption on the sensitive constraint vectors, `θ` minimizes
`crlrObj S lam ∘ unpackCRLRParam` on `multiFairCRLRFeasibleSet S sAttr` if and only if there
exist multipliers `ζ : Fin K → ℝ` satisfying `IsLinearEqKKTPoint`. -/
theorem isMinOn_multiFairCRLRFeasibleSet_iff_exists_kkt {n p K : ℕ} (S : StratifiedSample n p)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (sAttr : Fin K → ∀ i : Fin n, Fin (S.clusterSize i) → ℝ)
    (θ : EuclideanSpace ℝ (Fin (p + n))) :
    (θ ∈ multiFairCRLRFeasibleSet S sAttr ∧
      IsMinOn (fun v ↦ crlrObj S lam (unpackCRLRParam v))
        (multiFairCRLRFeasibleSet S sAttr) θ) ↔
      ∃ ζ : Fin K → ℝ,
        IsLinearEqKKTPoint
          (fun v ↦ packCRLRParam (crlrGrad S lam (unpackCRLRParam v)).1
            (crlrGrad S lam (unpackCRLRParam v)).2)
          (multiFairCRLRConstraintVec S sAttr) 0 θ ζ :=
  isMinOn_linearEqFeasibleSet_iff_exists_isLinearEqKKTPoint
    (convexOn_univ_crlrObj_unpack S hlam) (fun v ↦ (hasGradientAt_crlrObj S lam v).hasFDerivAt)
    (multiFairCRLRConstraintVec S sAttr) 0 θ

/-- Uniqueness of the Lagrange multiplier vector `ζ : Fin K → ℝ` in Fair CRLR when the `K`
sensitive constraint vectors are linearly independent. -/
theorem unique_multiplier_multiFairCRLR_of_linearIndependent {n p K : ℕ}
    (S : StratifiedSample n p) (lam : ℝ)
    (sAttr : Fin K → ∀ i : Fin n, Fin (S.clusterSize i) → ℝ)
    (hc : LinearIndependent ℝ (multiFairCRLRConstraintVec S sAttr))
    {θ : EuclideanSpace ℝ (Fin (p + n))} {ζ₁ ζ₂ : Fin K → ℝ}
    (h₁ : IsLinearEqKKTPoint
      (fun v ↦ packCRLRParam (crlrGrad S lam (unpackCRLRParam v)).1
        (crlrGrad S lam (unpackCRLRParam v)).2)
      (multiFairCRLRConstraintVec S sAttr) 0 θ ζ₁)
    (h₂ : IsLinearEqKKTPoint
      (fun v ↦ packCRLRParam (crlrGrad S lam (unpackCRLRParam v)).1
        (crlrGrad S lam (unpackCRLRParam v)).2)
      (multiFairCRLRConstraintVec S sAttr) 0 θ ζ₂) :
    ζ₁ = ζ₂ :=
  h₁.unique_of_linearIndependent hc h₂

/-- Supporting-hyperplane shadow-price subgradient bound for Fair CRLR optimal values under
perturbations `b₁, b₂ : Fin K → ℝ` of the fairness covariance targets when `0 ≤ lam`. -/
theorem multiFairCRLROptimalValue_subgradient_bound {n p K : ℕ} (S : StratifiedSample n p)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (sAttr : Fin K → ∀ i : Fin n, Fin (S.clusterSize i) → ℝ)
    {b₁ b₂ : Fin K → ℝ} {θ₁ θ₂ : EuclideanSpace ℝ (Fin (p + n))} {ζ₁ ζ₂ : Fin K → ℝ}
    (hkkt₁ : IsLinearEqKKTPoint
      (fun v ↦ packCRLRParam (crlrGrad S lam (unpackCRLRParam v)).1
        (crlrGrad S lam (unpackCRLRParam v)).2)
      (multiFairCRLRConstraintVec S sAttr) b₁ θ₁ ζ₁)
    (hkkt₂ : IsLinearEqKKTPoint
      (fun v ↦ packCRLRParam (crlrGrad S lam (unpackCRLRParam v)).1
        (crlrGrad S lam (unpackCRLRParam v)).2)
      (multiFairCRLRConstraintVec S sAttr) b₂ θ₂ ζ₂) :
    linearEqOptimalValue (fun v ↦ crlrObj S lam (unpackCRLRParam v))
        (multiFairCRLRConstraintVec S sAttr) b₂ -
      linearEqOptimalValue (fun v ↦ crlrObj S lam (unpackCRLRParam v))
        (multiFairCRLRConstraintVec S sAttr) b₁ ≥
      -∑ k : Fin K, ζ₁ k * (b₂ k - b₁ k) :=
  linearEqOptimalValue_subgradient_bound (convexOn_univ_crlrObj_unpack S hlam)
    (fun v ↦ (hasGradientAt_crlrObj S lam v).hasFDerivAt) hkkt₁ hkkt₂

end MultiSensitiveFairCRLR

/-! ### 3. Concrete Non-Degenerate KKT Sensitivity Witnesses on `sampleTwoStrata` -/

section SensitivityWitness

private lemma linearIndependent_fin1_of_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [NoZeroSMulDivisors ℝ V] {c : Fin 1 → V} (hc : c 0 ≠ 0) : LinearIndependent ℝ c := by
  rw [Fintype.linearIndependent_iff]; intro a ha k; fin_cases k
  have ha' : a 0 • c 0 = 0 := by simpa [Fin.sum_univ_one] using ha
  exact (smul_eq_zero.mp ha').resolve_right hc

private lemma sampleTwoStrata_sum_cluster_obs (i : Fin 2)
    (f : Fin (sampleTwoStrata.clusterSize i) → ℝ) :
    ∑ j : Fin (sampleTwoStrata.clusterSize i), f j =
      f ⟨0, by rw [sampleTwoStrata_clusterSize]; decide⟩ +
        f ⟨1, by rw [sampleTwoStrata_clusterSize]; decide⟩ := by
  have h : (∑ j : Fin (sampleTwoStrata.clusterSize i), f j) =
      ∑ j : Fin 2, f (Fin.cast (sampleTwoStrata_clusterSize i).symm j) :=
    Fintype.sum_equiv (Fin.castOrderIso (sampleTwoStrata_clusterSize i)).toEquiv _ _
      fun j ↦ by congr 1
  rw [h, Fin.sum_univ_two]; rfl

private lemma sampleTwoStrata_flat_grad_zero :
    fairLogitGrad sampleTwoStrata.toFlatSample 0 = WithLp.toLp 2 ![-3 / 2, 1 / 2] := by
  have hsig0 : Real.sigmoid 0 = 1 / 2 := by rw [Real.sigmoid_def]; norm_num
  ext r; rw [fairLogitGrad, piLp_sum_apply]
  have hcoord :
      (∑ l : Fin sampleTwoStrata.totalSize,
          ((Real.sigmoid (inner ℝ (sampleTwoStrata.toFlatSample.covariates l)
            (0 : EuclideanSpace ℝ (Fin 2))) - sampleTwoStrata.toFlatSample.response l) •
            sampleTwoStrata.toFlatSample.covariates l) r) =
        ∑ l : Fin sampleTwoStrata.totalSize,
          (1 / 2 - sampleTwoStrata.response (sampleTwoStrata.obsEquiv.symm l).1
            (sampleTwoStrata.obsEquiv.symm l).2) *
            sampleTwoStrata.fixedCovariates (sampleTwoStrata.obsEquiv.symm l).1
              (sampleTwoStrata.obsEquiv.symm l).2 r := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_; simp [inner_zero_right, hsig0]
  rw [hcoord, sampleTwoStrata.sum_obsEquiv
    (fun q : Σ i : Fin 2, Fin (sampleTwoStrata.clusterSize i) ↦
      (1 / 2 - sampleTwoStrata.response q.1 q.2) * sampleTwoStrata.fixedCovariates q.1 q.2 r),
    Fin.sum_univ_two]
  simp only [sampleTwoStrata_sum_cluster_obs, sampleTwoStrata_response,
    sampleTwoStrata_fixedCovariates, PiLp.toLp_apply]
  fin_cases r <;> norm_num

private lemma sampleTwoStrata_flat_constraintVec :
    fairLogitConstraintVec sampleTwoStrata.toFlatSample = WithLp.toLp 2 ![3 / 8, -1 / 8] := by
  ext r
  rw [fairLogitConstraintVec_toFlatSample, fairCRLRConstraintVec_fst_apply,
    sampleTwoStrata_totalSize, Fin.sum_univ_two]
  simp only [sampleTwoStrata_sum_cluster_obs, StratifiedSample.centeredSensitive_apply,
    sampleTwoStrata_sensitive, sampleTwoStrata_sensitiveMean, sampleTwoStrata_fixedCovariates,
    PiLp.toLp_apply]
  fin_cases r <;> norm_num

/-- **Concrete KKT sensitivity witness on `sampleTwoStrata.toFlatSample` and `sampleTwoStrata`**:
with single sensitive feature `s = D.sensitive`, `multiFairLogitConstraintVec D sAttr 0 =
(3 / 8, -1 / 8) ≠ 0`, `(β* = 0, ζ* = 4)` is a KKT point and global constrained minimizer of Fair
Logistic Regression (while `fairLogitGrad D 0 = (-3 / 2, 1 / 2) ≠ 0`),
`scalar_multiFairLogit_multiplier_eq` recovers `ζ* 0 = 4`, and `(θ* = 0, ζ* = 4)` is a KKT point
and global constrained minimizer of Fair CRLR at `lam = 1`. -/
theorem sampleTwoStrata_kkt_sensitivity_witness :
    let D := sampleTwoStrata.toFlatSample
    let sAttr : Fin 1 → Fin sampleTwoStrata.totalSize → ℝ := fun _ ↦ D.sensitive
    let βStar : EuclideanSpace ℝ (Fin 2) := 0
    let ζStar : Fin 1 → ℝ := fun _ ↦ 4
    let S := sampleTwoStrata
    let sAttrS : Fin 1 → ∀ i : Fin 2, Fin (S.clusterSize i) → ℝ := fun _ ↦ S.sensitive
    let θStar : EuclideanSpace ℝ (Fin (2 + 2)) := 0
    multiFairLogitConstraintVec D sAttr 0 ≠ 0 ∧
      LinearIndependent ℝ (multiFairLogitConstraintVec D sAttr) ∧
      fairLogitGrad D βStar ≠ 0 ∧
      multiFairLogitLagrangianGrad D sAttr βStar ζStar = 0 ∧
      (βStar ∈ multiFairLogitFeasibleSet D sAttr ∧
        IsMinOn (fairLogitObj D) (multiFairLogitFeasibleSet D sAttr) βStar) ∧
      -inner ℝ (fairLogitGrad D βStar) (multiFairLogitConstraintVec D sAttr 0) /
        ‖multiFairLogitConstraintVec D sAttr 0‖ ^ 2 = 4 ∧
      multiFairCRLRConstraintVec S sAttrS 0 ≠ 0 ∧
      (θStar ∈ multiFairCRLRFeasibleSet S sAttrS ∧
        IsMinOn (fun v ↦ crlrObj S 1 (unpackCRLRParam v))
          (multiFairCRLRFeasibleSet S sAttrS) θStar) := by
  intro D sAttr βStar ζStar S sAttrS θStar
  have hwithD : D.withSensitive (sAttr 0) = D := rfl
  have hc_eq : multiFairLogitConstraintVec D sAttr 0 = WithLp.toLp 2 ![3 / 8, -1 / 8] := by
    rw [multiFairLogitConstraintVec, hwithD]; exact sampleTwoStrata_flat_constraintVec
  have hc_ne : multiFairLogitConstraintVec D sAttr 0 ≠ 0 := by
    rw [multiFairLogitConstraintVec, hwithD]; exact sampleTwoStrata_fairLogitConstraintVec_ne_zero
  have hg_eq : fairLogitGrad D βStar = WithLp.toLp 2 ![-3 / 2, 1 / 2] :=
    sampleTwoStrata_flat_grad_zero
  have hg_ne : fairLogitGrad D βStar ≠ 0 := by
    intro h0; have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [hg_eq] at h0'; norm_num at h0'
  have hlag_grad : multiFairLogitLagrangianGrad D sAttr βStar ζStar = 0 := by
    ext r; rw [multiFairLogitLagrangianGrad, Fin.sum_univ_one, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, hg_eq, hc_eq]; fin_cases r <;> norm_num [ζStar]
  have hkktD :
      IsLinearEqKKTPoint (fairLogitGrad D) (multiFairLogitConstraintVec D sAttr) 0 βStar ζStar :=
    ⟨fun k ↦ by fin_cases k; simp [βStar], by simpa [multiFairLogitLagrangianGrad] using hlag_grad⟩
  have hwithS : S.withSensitive (sAttrS 0) = S := rfl
  have hcS_ne : multiFairCRLRConstraintVec S sAttrS 0 ≠ 0 := by
    intro h0; have h0' := congrArg unpackCRLRParam h0
    rw [multiFairCRLRConstraintVec, hwithS, unpackCRLRParam_packCRLRParam] at h0'
    apply sampleTwoStrata_fairCRLRConstraintVec_ne_zero
    ext i
    · exact congrArg (fun p ↦ p.1 i) h0'
    · exact congrArg (fun p ↦ p.2 i) h0'
  have hsig0 : Real.sigmoid 0 = 1 / 2 := by rw [Real.sigmoid_def]; norm_num
  have hgrad_fst : (crlrGrad S 1 (0, 0)).1 = WithLp.toLp 2 ![-3 / 2, 1 / 2] := by
    ext r; rw [crlrGrad_def, Fin.sum_univ_two, PiLp.add_apply, piLp_sum_apply, piLp_sum_apply]
    simp only [S, sampleTwoStrata_sum_cluster_obs, inner_zero_right, PiLp.zero_apply, add_zero,
      hsig0, PiLp.smul_apply, smul_eq_mul, sampleTwoStrata_response,
      sampleTwoStrata_fixedCovariates]
    fin_cases r <;> norm_num
  have hgrad_snd : (crlrGrad S 1 (0, 0)).2 = 0 := by
    ext i; rw [crlrGrad_def, PiLp.toLp_apply, PiLp.zero_apply]
    simp only [S, sampleTwoStrata_sum_cluster_obs, inner_zero_right, add_zero, hsig0,
      sampleTwoStrata_response]; fin_cases i <;> norm_num
  have hc_fst : (fairCRLRConstraintVec S).1 = WithLp.toLp 2 ![3 / 8, -1 / 8] := by
    rw [← fairLogitConstraintVec_toFlatSample]; exact sampleTwoStrata_flat_constraintVec
  have hc_snd : (fairCRLRConstraintVec S).2 = 0 := by
    ext i; rw [fairCRLRConstraintVec_snd_apply, sampleTwoStrata_totalSize]
    simp only [S, sampleTwoStrata_sum_cluster_obs, StratifiedSample.centeredSensitive_apply,
      sampleTwoStrata_sensitive, sampleTwoStrata_sensitiveMean, PiLp.zero_apply]
    fin_cases i <;> norm_num
  have hkktS :
      IsLinearEqKKTPoint
        (fun v ↦ packCRLRParam (crlrGrad S 1 (unpackCRLRParam v)).1
          (crlrGrad S 1 (unpackCRLRParam v)).2)
        (multiFairCRLRConstraintVec S sAttrS) 0 θStar ζStar := by
    refine ⟨fun k ↦ by fin_cases k; simp [θStar], ?_⟩
    have hunp0 : unpackCRLRParam θStar = (0, 0) := by ext r <;> simp [unpackCRLRParam_def, θStar]
    ext k; dsimp only
    rw [PiLp.add_apply, PiLp.zero_apply, Fin.sum_univ_one, PiLp.smul_apply, smul_eq_mul,
      hunp0, hgrad_fst, hgrad_snd, multiFairCRLRConstraintVec, hwithS, hc_fst, hc_snd]
    fin_cases k <;> norm_num [packCRLRParam_apply, ζStar]
  exact ⟨hc_ne, linearIndependent_fin1_of_ne_zero hc_ne, hg_ne, hlag_grad,
    (isMinOn_multiFairLogitFeasibleSet_iff_exists_kkt D sAttr βStar).2 ⟨ζStar, hkktD⟩,
    (scalar_multiFairLogit_multiplier_eq D sAttr hc_ne hlag_grad).symm,
    hcS_ne,
    (isMinOn_multiFairCRLRFeasibleSet_iff_exists_kkt S zero_le_one sAttrS θStar).2 ⟨ζStar, hkktS⟩⟩

end SensitivityWitness

end Papers.arxiv_2405_09273
