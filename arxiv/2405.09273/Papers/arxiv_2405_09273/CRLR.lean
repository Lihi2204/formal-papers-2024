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
public import Papers.arxiv_2405_09273.Defs
public import Papers.arxiv_2405_09273.Objectives

import PaperLib.MeasureTheory.Integral.StrongLogConcave.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cluster-Regularized Logistic Regression (CRLR) and Fair CRLR

Objective functionals, covariance-based fairness constraints, parameter packing/unpacking,
global convexity, exact Hilbert-space gradients, first-order optimality, unique random-effects
minimization, and constraint-tightening monotonicity for Cluster-Regularized Logistic Regression
in Jan Pablo Burgard and João Vitor Pamplona, *Fair Generalized Linear Mixed Models*
(`arXiv:2405.09273v1`).

## Main declarations

- `Papers.arxiv_2405_09273.crlrObj`,
  `Papers.arxiv_2405_09273.fairCRLRCovariance`,
  `Papers.arxiv_2405_09273.fairCRLRConstraintVec`,
  `Papers.arxiv_2405_09273.fairCRLRCovariance_eq_inner_add`,
  `Papers.arxiv_2405_09273.fairLogitConstraintVec_toFlatSample`,
  `Papers.arxiv_2405_09273.fairCRLRFeasibleSet`.
- `Papers.arxiv_2405_09273.packCRLRParam`,
  `Papers.arxiv_2405_09273.unpackCRLRParam`,
  `Papers.arxiv_2405_09273.zero_mem_fairCRLRFeasibleSet`,
  `Papers.arxiv_2405_09273.convex_fairCRLRFeasibleSet`,
  `Papers.arxiv_2405_09273.isClosed_fairCRLRFeasibleSet`,
  `Papers.arxiv_2405_09273.fairCRLRFeasibleSet_zero_eq_linearEqFeasibleSet`.
- `Papers.arxiv_2405_09273.convexOn_univ_crlrObj`,
  `Papers.arxiv_2405_09273.crlrGrad`,
  `Papers.arxiv_2405_09273.hasGradientAt_crlrObj`,
  `Papers.arxiv_2405_09273.isMinOn_univ_crlrObj_iff`,
  `Papers.arxiv_2405_09273.existsUnique_isMinOn_crlrObj_randomEffects`,
  `Papers.arxiv_2405_09273.fairCRLROptimalValue_antitone`.

## Source correspondence

Anchored to `arXiv:2405.09273v1`:
- `chapter1.tex` (Section 2.4, `\label{ret12345}`–`\label{ret1333233}`): `crlrObj`,
  `fairCRLRCovariance`, `fairCRLRConstraintVec`, `fairCRLRFeasibleSet`,
  `convexOn_univ_crlrObj`, `crlrGrad`, `hasGradientAt_crlrObj`,
  `isMinOn_univ_crlrObj_iff`, `existsUnique_isMinOn_crlrObj_randomEffects`,
  `fairCRLROptimalValue_antitone`.

## Formalization Notes

- Empirical covariances are totalized cleanly via real division by `0` (`0 / 0 = 0`) when
  `S.totalSize = 0`.
-/

@[expose] public section

namespace Papers.arxiv_2405_09273

open PaperLib Optimization

private lemma piLp_sum_apply {ι κ : Type*} [Fintype κ] (f : κ → EuclideanSpace ℝ ι) (r : ι) :
    (∑ k : κ, f k) r = ∑ k : κ, f k r := by
  classical
  induction (Finset.univ : Finset κ) using Finset.induction with
  | empty => simp
  | insert k s hk ih => simp [Finset.sum_insert hk, ih]

private lemma convexOn_univ_sum_finset {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) (convex_univ (E := E))
  | insert i t hi ih =>
    have heq :
        (fun x : E ↦ ∑ j ∈ insert i t, f j x) =
          (fun x : E ↦ f i x) + (fun x : E ↦ ∑ j ∈ t, f j x) := by
      ext x
      simp [Finset.sum_insert hi]
    rw [heq]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma hasGradientAt_add_fun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' θ : E}
    (hf : HasGradientAt f f' θ) (hg : HasGradientAt g g' θ) :
    HasGradientAt (fun v ↦ f v + g v) (f' + g') θ := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  rw [map_add]
  exact hf.add hg

private lemma hasGradientAt_const_mul_fun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {f' θ : E} (c : ℝ)
    (hf : HasGradientAt f f' θ) :
    HasGradientAt (fun v ↦ c * f v) (c • f') θ := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  rw [map_smul]
  exact hf.const_smul c

private lemma hasGradientAt_inner_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a θ : E) :
    HasGradientAt (fun v : E ↦ inner ℝ a v) a θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (innerSL ℝ a).hasFDerivAt.congr_fderiv ?_
  ext v
  simp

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
    have h1 := h i (Finset.mem_insert_self i t)
    have h2 := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hi] using hasGradientAt_add_fun h1 h2

private lemma hasGradientAt_comp_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : ℝ → ℝ} {f : E → ℝ} {g' : ℝ} {f' θ : E}
    (hg : HasDerivAt g g' (f θ)) (hf : HasGradientAt f f' θ) :
    HasGradientAt (fun v ↦ g (f v)) (g' • f') θ := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  refine (hg.comp_hasFDerivAt θ hf).congr_fderiv ?_
  ext v
  simp

private lemma convexOn_univ_sq_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) :
    ConvexOn ℝ Set.univ (fun θ : E ↦ (inner ℝ a θ) ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  have hlin : inner ℝ a (t₁ • u + t₂ • v) = t₁ * inner ℝ a u + t₂ * inner ℝ a v := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  change (inner ℝ a (t₁ • u + t₂ • v)) ^ 2 ≤ t₁ * (inner ℝ a u) ^ 2 + t₂ * (inner ℝ a v) ^ 2
  rw [hlin]
  have hdiff :
      t₁ * (inner ℝ a u) ^ 2 + t₂ * (inner ℝ a v) ^ 2 -
          (t₁ * inner ℝ a u + t₂ * inner ℝ a v) ^ 2 =
        t₁ * t₂ * (inner ℝ a u - inner ℝ a v) ^ 2 := by
    calc
      t₁ * (inner ℝ a u) ^ 2 + t₂ * (inner ℝ a v) ^ 2 -
          (t₁ * inner ℝ a u + t₂ * inner ℝ a v) ^ 2
        = (t₁ + t₂) * (t₁ * (inner ℝ a u) ^ 2 + t₂ * (inner ℝ a v) ^ 2) -
            (t₁ * inner ℝ a u + t₂ * inner ℝ a v) ^ 2 := by rw [hsum, one_mul]
      _ = t₁ * t₂ * (inner ℝ a u - inner ℝ a v) ^ 2 := by ring
  have hnn : 0 ≤ t₁ * t₂ * (inner ℝ a u - inner ℝ a v) ^ 2 := by positivity
  linarith

section FairCRLR

/-- Cluster-Regularized Logistic Regression (CRLR) objective
`∑_{i=1}^n ∑_{j=1}^{T_i} \ell_{\mathrm{Bern}}(y_{ij}, \langle x^{ij}, \beta \rangle + b_i) +
\lambda ∑_{i=1}^n b_i^2` on `EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)`. -/
noncomputable def crlrObj {n p : ℕ} (S : StratifiedSample n p) (lam : ℝ)
    (θ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
      bernoulliNLL (S.response i j) (inner ℝ (S.fixedCovariates i j) θ.1 + θ.2 i)) +
    lam * ∑ i : Fin n, (θ.2 i) ^ 2

/-- Definitional expansion of `crlrObj`. -/
theorem crlrObj_def {n p : ℕ} (S : StratifiedSample n p) (lam : ℝ) :
    crlrObj S lam =
      fun θ ↦
        (∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
            bernoulliNLL (S.response i j) (inner ℝ (S.fixedCovariates i j) θ.1 + θ.2 i)) +
          lam * ∑ i : Fin n, (θ.2 i) ^ 2 := rfl

@[simp, grind =]
theorem crlrObj_apply {n p : ℕ} (S : StratifiedSample n p) (lam : ℝ)
    (θ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) :
    crlrObj S lam θ =
      (∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
          bernoulliNLL (S.response i j) (inner ℝ (S.fixedCovariates i j) θ.1 + θ.2 i)) +
        lam * ∑ i : Fin n, (θ.2 i) ^ 2 := rfl

/-- Empirical covariance `(1 / N) ∑_{i=1}^n ∑_{j=1}^{T_i} (s_{ij} - \bar{s})(\langle x^{ij},
\beta \rangle + b_i)` between the sensitive attribute and the mixed linear predictor in Fair CRLR.
-/
noncomputable def fairCRLRCovariance {n p : ℕ} (S : StratifiedSample n p)
    (θ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
      S.centeredSensitive i j * (inner ℝ (S.fixedCovariates i j) θ.1 + θ.2 i)) /
    (S.totalSize : ℝ)

/-- Definitional expansion of `fairCRLRCovariance`. -/
theorem fairCRLRCovariance_def {n p : ℕ} (S : StratifiedSample n p) :
    fairCRLRCovariance S =
      fun θ ↦
        (∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
            S.centeredSensitive i j * (inner ℝ (S.fixedCovariates i j) θ.1 + θ.2 i)) /
          (S.totalSize : ℝ) := rfl

@[simp, grind =]
theorem fairCRLRCovariance_apply {n p : ℕ} (S : StratifiedSample n p)
    (θ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) :
    fairCRLRCovariance S θ =
      (∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
          S.centeredSensitive i j * (inner ℝ (S.fixedCovariates i j) θ.1 + θ.2 i)) /
        (S.totalSize : ℝ) := rfl

/-- Riesz representation pair in `EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)` for
`fairCRLRCovariance S`. -/
noncomputable def fairCRLRConstraintVec {n p : ℕ} (S : StratifiedSample n p) :
    EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) :=
  ((1 / (S.totalSize : ℝ)) •
      ∑ i : Fin n, ∑ j : Fin (S.clusterSize i), S.centeredSensitive i j • S.fixedCovariates i j,
    (1 / (S.totalSize : ℝ)) •
      WithLp.toLp 2 fun i : Fin n ↦ ∑ j : Fin (S.clusterSize i), S.centeredSensitive i j)

/-- Definitional expansion of `fairCRLRConstraintVec`. -/
theorem fairCRLRConstraintVec_def {n p : ℕ} (S : StratifiedSample n p) :
    fairCRLRConstraintVec S =
      ((1 / (S.totalSize : ℝ)) •
          ∑ i : Fin n, ∑ j : Fin (S.clusterSize i), S.centeredSensitive i j • S.fixedCovariates i j,
        (1 / (S.totalSize : ℝ)) •
          WithLp.toLp 2 fun i : Fin n ↦ ∑ j : Fin (S.clusterSize i), S.centeredSensitive i j) :=
  rfl

@[simp, grind =]
theorem fairCRLRConstraintVec_fst_apply {n p : ℕ} (S : StratifiedSample n p) (r : Fin p) :
    (fairCRLRConstraintVec S).1 r =
      (1 / (S.totalSize : ℝ)) *
        ∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
          S.centeredSensitive i j * S.fixedCovariates i j r := by
  rw [fairCRLRConstraintVec_def, PiLp.smul_apply, smul_eq_mul, piLp_sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [piLp_sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul]

@[simp, grind =]
theorem fairCRLRConstraintVec_snd_apply {n p : ℕ} (S : StratifiedSample n p) (i : Fin n) :
    (fairCRLRConstraintVec S).2 i =
      (1 / (S.totalSize : ℝ)) * ∑ j : Fin (S.clusterSize i), S.centeredSensitive i j := by
  rw [fairCRLRConstraintVec_def, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply]

/-- `fairCRLRCovariance S θ` equals the sum of componentwise inner products
`inner ℝ (fairCRLRConstraintVec S).1 θ.1 + inner ℝ (fairCRLRConstraintVec S).2 θ.2`. -/
theorem fairCRLRCovariance_eq_inner_add {n p : ℕ} (S : StratifiedSample n p)
    (θ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) :
    fairCRLRCovariance S θ =
      inner ℝ (fairCRLRConstraintVec S).1 θ.1 + inner ℝ (fairCRLRConstraintVec S).2 θ.2 := by
  rw [fairCRLRCovariance_apply, fairCRLRConstraintVec_def]
  simp only [real_inner_smul_left, sum_inner]
  have h2 :
      inner ℝ (WithLp.toLp 2 fun i : Fin n ↦ ∑ j : Fin (S.clusterSize i), S.centeredSensitive i j)
          θ.2 =
        ∑ i : Fin n, ∑ j : Fin (S.clusterSize i), S.centeredSensitive i j * θ.2 i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, mul_comm, Finset.sum_mul]
  rw [h2, ← mul_add, ← Finset.sum_add_distrib, one_div_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Flattening a stratified sample preserves the fixed-effects fairness constraint vector. -/
theorem fairLogitConstraintVec_toFlatSample {n p : ℕ} (S : StratifiedSample n p) :
    fairLogitConstraintVec S.toFlatSample = (fairCRLRConstraintVec S).1 := by
  ext r
  rw [fairLogitConstraintVec_apply, fairCRLRConstraintVec_fst_apply]
  congr 1
  have hcs :
      ∀ q : Σ i : Fin n, Fin (S.clusterSize i),
        S.toFlatSample.centeredSensitive (S.obsEquiv q) *
            S.toFlatSample.covariates (S.obsEquiv q) r =
          S.centeredSensitive q.1 q.2 * S.fixedCovariates q.1 q.2 r := by
    intro q
    rw [FlatSample.centeredSensitive_apply, StratifiedSample.toFlatSample_sensitive,
      StratifiedSample.toFlatSample_covariates, S.toFlatSample_sensitiveMean,
      Equiv.symm_apply_apply]
    rfl
  rw [← Equiv.sum_comp S.obsEquiv]
  simp_rw [hcs]
  rw [Fintype.sum_sigma]

/-- Feasible parameter set `{θ | |fairCRLRCovariance S θ| ≤ c}` for Fair CRLR with threshold `c`.
-/
def fairCRLRFeasibleSet {n p : ℕ} (S : StratifiedSample n p) (c : ℝ) :
    Set (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) :=
  {θ | |fairCRLRCovariance S θ| ≤ c}

/-- Definitional expansion of `fairCRLRFeasibleSet`. -/
theorem fairCRLRFeasibleSet_def {n p : ℕ} (S : StratifiedSample n p) (c : ℝ) :
    fairCRLRFeasibleSet S c = {θ | |fairCRLRCovariance S θ| ≤ c} := rfl

@[simp, grind =]
theorem mem_fairCRLRFeasibleSet_iff {n p : ℕ} {S : StratifiedSample n p} {c : ℝ}
    {θ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)} :
    θ ∈ fairCRLRFeasibleSet S c ↔ |fairCRLRCovariance S θ| ≤ c := Iff.rfl

/-- Packs `(β, b) : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)` into a single flat
Hilbert-space vector in `EuclideanSpace ℝ (Fin (p + n))`. -/
noncomputable def packCRLRParam {p n : ℕ} (β : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (p + n)) :=
  WithLp.toLp 2 fun k : Fin (p + n) ↦
    if h : k.val < p then β ⟨k.val, h⟩ else b ⟨k.val - p, by omega⟩

/-- Definitional expansion of `packCRLRParam`. -/
theorem packCRLRParam_def {p n : ℕ} (β : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin n)) :
    packCRLRParam β b =
      WithLp.toLp 2 fun k : Fin (p + n) ↦
        if h : k.val < p then β ⟨k.val, h⟩ else b ⟨k.val - p, by omega⟩ := rfl

@[simp, grind =]
theorem packCRLRParam_apply {p n : ℕ} (β : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin n)) (k : Fin (p + n)) :
    packCRLRParam β b k =
      if h : k.val < p then β ⟨k.val, h⟩ else b ⟨k.val - p, by omega⟩ := rfl

/-- Unpacks a flat parameter vector `θ : EuclideanSpace ℝ (Fin (p + n))` into the pair
`(β, b) : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)`. -/
noncomputable def unpackCRLRParam {p n : ℕ} (θ : EuclideanSpace ℝ (Fin (p + n))) :
    EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) :=
  (WithLp.toLp 2 fun r : Fin p ↦ θ (Fin.castAdd n r),
    WithLp.toLp 2 fun i : Fin n ↦ θ (Fin.natAdd p i))

/-- Definitional expansion of `unpackCRLRParam`. -/
theorem unpackCRLRParam_def {p n : ℕ} (θ : EuclideanSpace ℝ (Fin (p + n))) :
    unpackCRLRParam θ =
      (WithLp.toLp 2 fun r : Fin p ↦ θ (Fin.castAdd n r),
        WithLp.toLp 2 fun i : Fin n ↦ θ (Fin.natAdd p i)) := rfl

@[simp, grind =]
theorem unpackCRLRParam_packCRLRParam {p n : ℕ} (β : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin n)) :
    unpackCRLRParam (packCRLRParam β b) = (β, b) := by
  ext r
  · simp [unpackCRLRParam_def, packCRLRParam_apply]
  · simp [unpackCRLRParam_def, packCRLRParam_apply]

@[simp, grind =]
theorem packCRLRParam_unpackCRLRParam {p n : ℕ} (θ : EuclideanSpace ℝ (Fin (p + n))) :
    packCRLRParam (unpackCRLRParam θ).1 (unpackCRLRParam θ).2 = θ := by
  ext k
  rw [packCRLRParam_apply, unpackCRLRParam_def]
  split_ifs with h
  · rw [PiLp.toLp_apply]
    exact congrArg θ (Fin.ext rfl)
  · rw [PiLp.toLp_apply]
    exact congrArg θ (Fin.ext (by simp; omega))

/-- Inner product identity on `EuclideanSpace ℝ (Fin (p + n))` for `packCRLRParam`. -/
theorem inner_packCRLRParam {p n : ℕ} (β₁ β₂ : EuclideanSpace ℝ (Fin p))
    (b₁ b₂ : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (packCRLRParam β₁ b₁) (packCRLRParam β₂ b₂) =
      inner ℝ β₁ β₂ + inner ℝ b₁ b₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [packCRLRParam_apply]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (⟨p + i.val - p, by omega⟩ : Fin n) = i := by ext; simp
    have hb1 : b₁ ⟨p + i.val - p, by omega⟩ = b₁ i := congrArg (fun k : Fin n ↦ b₁ k) hi
    have hb2 : b₂ ⟨p + i.val - p, by omega⟩ = b₂ i := congrArg (fun k : Fin n ↦ b₂ k) hi
    simp [packCRLRParam_apply, hb1, hb2]

/-- `fairCRLRCovariance S (unpackCRLRParam θ)` equals the Euclidean inner product with
`packCRLRParam (fairCRLRConstraintVec S).1 (fairCRLRConstraintVec S).2`. -/
theorem fairCRLRCovariance_unpackCRLRParam_eq_inner {n p : ℕ} (S : StratifiedSample n p)
    (θ : EuclideanSpace ℝ (Fin (p + n))) :
    fairCRLRCovariance S (unpackCRLRParam θ) =
      inner ℝ (packCRLRParam (fairCRLRConstraintVec S).1 (fairCRLRConstraintVec S).2) θ := by
  conv_rhs => rw [← packCRLRParam_unpackCRLRParam θ]
  rw [inner_packCRLRParam, fairCRLRCovariance_eq_inner_add]

/-- For any nonnegative threshold `c`, `(0, 0)` is feasible for Fair CRLR. -/
theorem zero_mem_fairCRLRFeasibleSet {n p : ℕ} (S : StratifiedSample n p) {c : ℝ} (hc : 0 ≤ c) :
    (0 : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) ∈ fairCRLRFeasibleSet S c := by
  rw [mem_fairCRLRFeasibleSet_iff, fairCRLRCovariance_eq_inner_add]
  simp [hc]

/-- `fairCRLRFeasibleSet S c` is convex for every threshold `c : ℝ`. -/
theorem convex_fairCRLRFeasibleSet {n p : ℕ} (S : StratifiedSample n p) (c : ℝ) :
    Convex ℝ (fairCRLRFeasibleSet S c) := by
  intro u hu v hv a b ha hb hab
  rw [mem_fairCRLRFeasibleSet_iff, fairCRLRCovariance_eq_inner_add] at hu hv ⊢
  rw [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.smul_fst, Prod.smul_snd,
    inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right]
  have hlin :
      (a * inner ℝ (fairCRLRConstraintVec S).1 u.1 +
          b * inner ℝ (fairCRLRConstraintVec S).1 v.1) +
        (a * inner ℝ (fairCRLRConstraintVec S).2 u.2 +
          b * inner ℝ (fairCRLRConstraintVec S).2 v.2) =
        a * (inner ℝ (fairCRLRConstraintVec S).1 u.1 +
          inner ℝ (fairCRLRConstraintVec S).2 u.2) +
        b * (inner ℝ (fairCRLRConstraintVec S).1 v.1 +
          inner ℝ (fairCRLRConstraintVec S).2 v.2) := by
    ring
  rw [hlin]
  calc
    |a * (inner ℝ (fairCRLRConstraintVec S).1 u.1 + inner ℝ (fairCRLRConstraintVec S).2 u.2) +
        b * (inner ℝ (fairCRLRConstraintVec S).1 v.1 + inner ℝ (fairCRLRConstraintVec S).2 v.2)|
      ≤ |a * (inner ℝ (fairCRLRConstraintVec S).1 u.1 + inner ℝ (fairCRLRConstraintVec S).2 u.2)| +
          |b * (inner ℝ (fairCRLRConstraintVec S).1 v.1 +
            inner ℝ (fairCRLRConstraintVec S).2 v.2)| := abs_add_le _ _
    _ = a * |inner ℝ (fairCRLRConstraintVec S).1 u.1 + inner ℝ (fairCRLRConstraintVec S).2 u.2| +
          b * |inner ℝ (fairCRLRConstraintVec S).1 v.1 +
            inner ℝ (fairCRLRConstraintVec S).2 v.2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * c + b * c := by gcongr
    _ = c := by linear_combination c * hab

/-- `fairCRLRFeasibleSet S c` is closed in `EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)`.
-/
theorem isClosed_fairCRLRFeasibleSet {n p : ℕ} (S : StratifiedSample n p) (c : ℝ) :
    IsClosed (fairCRLRFeasibleSet S c) := by
  have heq :
      fairCRLRFeasibleSet S c =
        {θ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) |
          |inner ℝ (fairCRLRConstraintVec S).1 θ.1 +
            inner ℝ (fairCRLRConstraintVec S).2 θ.2| ≤ c} := by
    ext θ
    rw [mem_fairCRLRFeasibleSet_iff, fairCRLRCovariance_eq_inner_add]
    rfl
  rw [heq]
  have hcont : Continuous
      (fun θ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) ↦
        |inner ℝ (fairCRLRConstraintVec S).1 θ.1 +
          inner ℝ (fairCRLRConstraintVec S).2 θ.2|) :=
    continuous_abs.comp
      (((innerSL ℝ (fairCRLRConstraintVec S).1).continuous.comp continuous_fst).add
        ((innerSL ℝ (fairCRLRConstraintVec S).2).continuous.comp continuous_snd))
  exact isClosed_le hcont continuous_const

/-- On `EuclideanSpace ℝ (Fin (p + n))`, the `c = 0` Fair CRLR feasible set coincides with
`linearEqFeasibleSet` for `packCRLRParam (fairCRLRConstraintVec S).1 (fairCRLRConstraintVec S).2`.
-/
theorem fairCRLRFeasibleSet_zero_eq_linearEqFeasibleSet {n p : ℕ} (S : StratifiedSample n p) :
    {θ : EuclideanSpace ℝ (Fin (p + n)) | unpackCRLRParam θ ∈ fairCRLRFeasibleSet S 0} =
      linearEqFeasibleSet
        (fun _ : Unit ↦ packCRLRParam (fairCRLRConstraintVec S).1 (fairCRLRConstraintVec S).2)
        (fun _ : Unit ↦ 0) := by
  ext θ
  rw [Set.mem_ofPred_eq, mem_fairCRLRFeasibleSet_iff, fairCRLRCovariance_unpackCRLRParam_eq_inner,
    mem_linearEqFeasibleSet_iff]
  simp

private noncomputable def crlrObsVec {n p : ℕ} (S : StratifiedSample n p) (i : Fin n)
    (j : Fin (S.clusterSize i)) : EuclideanSpace ℝ (Fin (p + n)) :=
  packCRLRParam (S.fixedCovariates i j) (WithLp.toLp 2 (Pi.single i 1))

private lemma inner_crlrObsVec {n p : ℕ} (S : StratifiedSample n p) (i : Fin n)
    (j : Fin (S.clusterSize i)) (θ : EuclideanSpace ℝ (Fin (p + n))) :
    inner ℝ (crlrObsVec S i j) θ =
      inner ℝ (S.fixedCovariates i j) (unpackCRLRParam θ).1 + (unpackCRLRParam θ).2 i := by
  have hsingle :
      inner ℝ (WithLp.toLp 2 (Pi.single i (1 : ℝ))) (unpackCRLRParam θ).2 =
        (unpackCRLRParam θ).2 i := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [RCLike.inner_apply]
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  have hθ : packCRLRParam (unpackCRLRParam θ).1 (unpackCRLRParam θ).2 = θ :=
    packCRLRParam_unpackCRLRParam θ
  calc
    inner ℝ (crlrObsVec S i j) θ
      = inner ℝ (packCRLRParam (S.fixedCovariates i j) (WithLp.toLp 2 (Pi.single i 1)))
          (packCRLRParam (unpackCRLRParam θ).1 (unpackCRLRParam θ).2) := by rw [crlrObsVec, hθ]
    _ = inner ℝ (S.fixedCovariates i j) (unpackCRLRParam θ).1 + (unpackCRLRParam θ).2 i := by
          rw [inner_packCRLRParam, hsingle]

private noncomputable def crlrCoordVec {n p : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin (p + n)) :=
  packCRLRParam 0 (WithLp.toLp 2 (Pi.single i 1))

private lemma inner_crlrCoordVec {n p : ℕ} (i : Fin n) (θ : EuclideanSpace ℝ (Fin (p + n))) :
    inner ℝ (crlrCoordVec (p := p) i) θ = (unpackCRLRParam θ).2 i := by
  conv_rhs => rw [← packCRLRParam_unpackCRLRParam θ]
  rw [crlrCoordVec, ← packCRLRParam_unpackCRLRParam θ, inner_packCRLRParam,
    unpackCRLRParam_packCRLRParam]
  simp only [inner_zero_left, zero_add, PiLp.inner_apply]
  rw [Finset.sum_eq_single i]
  · simp [RCLike.inner_apply]
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem

/-- `crlrObj S lam` is globally convex on
`EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)` whenever `0 ≤ lam`. -/
theorem convexOn_univ_crlrObj {n p : ℕ} (S : StratifiedSample n p) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (crlrObj S lam) := by
  have hflat :
      ConvexOn ℝ Set.univ (fun θ : EuclideanSpace ℝ (Fin (p + n)) ↦
        crlrObj S lam (unpackCRLRParam θ)) := by
    have heq :
        (fun θ : EuclideanSpace ℝ (Fin (p + n)) ↦ crlrObj S lam (unpackCRLRParam θ)) =
          fun θ ↦
            (∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
                bernoulliNLL (S.response i j) (inner ℝ (crlrObsVec S i j) θ)) +
              lam * ∑ i : Fin n, (inner ℝ (crlrCoordVec (p := p) i) θ) ^ 2 := by
      ext θ
      rw [crlrObj_apply]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_crlrObsVec]
      · congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_crlrCoordVec]
    rw [heq]
    have hc1 :
        ConvexOn ℝ Set.univ (fun θ : EuclideanSpace ℝ (Fin (p + n)) ↦
          ∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
            bernoulliNLL (S.response i j) (inner ℝ (crlrObsVec S i j) θ)) := by
      refine convexOn_univ_sum_finset Finset.univ _ fun i _ ↦ ?_
      exact convexOn_univ_sum_finset Finset.univ _ fun j _ ↦
        convexOn_univ_bernoulliNLL_inner (S.response i j) (crlrObsVec S i j)
    have hc2 :
        ConvexOn ℝ Set.univ (fun θ : EuclideanSpace ℝ (Fin (p + n)) ↦
          lam * ∑ i : Fin n, (inner ℝ (crlrCoordVec (p := p) i) θ) ^ 2) := by
      refine (convexOn_univ_sum_finset Finset.univ _ fun i _ ↦
        convexOn_univ_sq_inner (crlrCoordVec (p := p) i)).smul hlam
    exact hc1.add hc2
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hpack :
      packCRLRParam (a • u + b • v).1 (a • u + b • v).2 =
        a • packCRLRParam u.1 u.2 + b • packCRLRParam v.1 v.2 := by
    ext k
    simp only [packCRLRParam_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Prod.fst_add,
      Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
    split_ifs <;> ring
  have hstep := hflat.2 (Set.mem_univ (packCRLRParam u.1 u.2))
    (Set.mem_univ (packCRLRParam v.1 v.2)) ha hb hab
  dsimp only at hstep
  rw [← hpack, unpackCRLRParam_packCRLRParam, unpackCRLRParam_packCRLRParam,
    unpackCRLRParam_packCRLRParam] at hstep
  exact hstep

/-- Gradient vector `(∇_β L_CRLR(β, b), ∇_b L_CRLR(β, b))` of `crlrObj S lam` at `θ = (β, b)`. -/
noncomputable def crlrGrad {n p : ℕ} (S : StratifiedSample n p) (lam : ℝ)
    (θ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) :=
  (∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
      (Real.sigmoid (inner ℝ (S.fixedCovariates i j) θ.1 + θ.2 i) - S.response i j) •
        S.fixedCovariates i j,
    WithLp.toLp 2 fun i : Fin n ↦
      (∑ j : Fin (S.clusterSize i),
        (Real.sigmoid (inner ℝ (S.fixedCovariates i j) θ.1 + θ.2 i) - S.response i j)) +
        2 * lam * θ.2 i)

/-- Definitional expansion of `crlrGrad`. -/
theorem crlrGrad_def {n p : ℕ} (S : StratifiedSample n p) (lam : ℝ)
    (θ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) :
    crlrGrad S lam θ =
      (∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
          (Real.sigmoid (inner ℝ (S.fixedCovariates i j) θ.1 + θ.2 i) - S.response i j) •
            S.fixedCovariates i j,
        WithLp.toLp 2 fun i : Fin n ↦
          (∑ j : Fin (S.clusterSize i),
            (Real.sigmoid (inner ℝ (S.fixedCovariates i j) θ.1 + θ.2 i) - S.response i j)) +
            2 * lam * θ.2 i) := rfl

/-- Exact Hilbert-space gradient of `crlrObj S lam ∘ unpackCRLRParam` on
`EuclideanSpace ℝ (Fin (p + n))`. -/
theorem hasGradientAt_crlrObj {n p : ℕ} (S : StratifiedSample n p) (lam : ℝ)
    (θ : EuclideanSpace ℝ (Fin (p + n))) :
    HasGradientAt (fun v ↦ crlrObj S lam (unpackCRLRParam v))
      (packCRLRParam (crlrGrad S lam (unpackCRLRParam θ)).1
        (crlrGrad S lam (unpackCRLRParam θ)).2) θ := by
  have heq :
      (fun v : EuclideanSpace ℝ (Fin (p + n)) ↦ crlrObj S lam (unpackCRLRParam v)) =
        fun v ↦
          (∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
              bernoulliNLL (S.response i j) (inner ℝ (crlrObsVec S i j) v)) +
            lam * ∑ i : Fin n, (inner ℝ (crlrCoordVec (p := p) i) v) ^ 2 := by
    ext v
    rw [crlrObj_apply]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_crlrObsVec]
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_crlrCoordVec]
  rw [heq]
  have h1 :
      HasGradientAt
        (fun v : EuclideanSpace ℝ (Fin (p + n)) ↦
          ∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
            bernoulliNLL (S.response i j) (inner ℝ (crlrObsVec S i j) v))
        (∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
          (Real.sigmoid (inner ℝ (crlrObsVec S i j) θ) - S.response i j) • crlrObsVec S i j) θ := by
    refine hasGradientAt_sum_finset Finset.univ _ _ θ fun i _ ↦ ?_
    refine hasGradientAt_sum_finset Finset.univ _ _ θ fun j _ ↦ ?_
    exact hasGradientAt_comp_hasDerivAt
      (hasDerivAt_bernoulliNLL (S.response i j) (inner ℝ (crlrObsVec S i j) θ))
      (hasGradientAt_inner_right (crlrObsVec S i j) θ)
  have h2 :
      HasGradientAt
        (fun v : EuclideanSpace ℝ (Fin (p + n)) ↦
          lam * ∑ i : Fin n, (inner ℝ (crlrCoordVec (p := p) i) v) ^ 2)
        (lam • ∑ i : Fin n,
          (2 * inner ℝ (crlrCoordVec (p := p) i) θ) • crlrCoordVec (p := p) i) θ := by
    refine hasGradientAt_const_mul_fun lam ?_
    refine hasGradientAt_sum_finset Finset.univ _ _ θ fun i _ ↦ ?_
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * inner ℝ (crlrCoordVec (p := p) i) θ)
        (inner ℝ (crlrCoordVec (p := p) i) θ) := by
      simpa using hasDerivAt_pow 2 (inner ℝ (crlrCoordVec (p := p) i) θ)
    exact hasGradientAt_comp_hasDerivAt hpow (hasGradientAt_inner_right (crlrCoordVec (p := p) i) θ)
  have hgrad_eq :
      (∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
          (Real.sigmoid (inner ℝ (crlrObsVec S i j) θ) - S.response i j) • crlrObsVec S i j) +
        lam • (∑ i : Fin n,
          (2 * inner ℝ (crlrCoordVec (p := p) i) θ) • crlrCoordVec (p := p) i) =
        packCRLRParam (crlrGrad S lam (unpackCRLRParam θ)).1
          (crlrGrad S lam (unpackCRLRParam θ)).2 := by
    ext k
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, piLp_sum_apply, piLp_sum_apply,
      packCRLRParam_apply, crlrGrad_def]
    split_ifs with hk
    · have hsum1 :
          (∑ i : Fin n,
              ((∑ j : Fin (S.clusterSize i),
                  (Real.sigmoid (inner ℝ (crlrObsVec S i j) θ) - S.response i j) •
                    crlrObsVec S i j) k)) =
            (∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
              (Real.sigmoid (inner ℝ (S.fixedCovariates i j) (unpackCRLRParam θ).1 +
                (unpackCRLRParam θ).2 i) - S.response i j) • S.fixedCovariates i j)
              ⟨k.val, hk⟩ := by
        rw [piLp_sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [piLp_sum_apply, piLp_sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, inner_crlrObsVec]
        simp [crlrObsVec, packCRLRParam_apply, hk]
      have hsum2 :
          (∑ i : Fin n,
              ((2 * inner ℝ (crlrCoordVec (p := p) i) θ) • crlrCoordVec (p := p) i) k) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [crlrCoordVec, packCRLRParam_apply, hk]
      rw [hsum1, hsum2, mul_zero, add_zero]
    · set idx : Fin n := ⟨k.val - p, by omega⟩
      have hobs_at_k : ∀ (i : Fin n) (j : Fin (S.clusterSize i)),
          crlrObsVec S i j k = if i = idx then 1 else 0 := by
        intro i j
        dsimp only [crlrObsVec]
        rw [packCRLRParam_apply, dite_eq_right hk, PiLp.toLp_apply, Pi.single_apply]
        refine if_congr ?_ rfl rfl
        exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
      have hcoord_at_k : ∀ i : Fin n,
          crlrCoordVec (p := p) i k = if i = idx then 1 else 0 := by
        intro i
        dsimp only [crlrCoordVec]
        rw [packCRLRParam_apply, dite_eq_right hk, PiLp.toLp_apply, Pi.single_apply]
        refine if_congr ?_ rfl rfl
        exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
      have hsum1 :
          (∑ i : Fin n,
              ((∑ j : Fin (S.clusterSize i),
                  (Real.sigmoid (inner ℝ (crlrObsVec S i j) θ) - S.response i j) •
                    crlrObsVec S i j) k)) =
            ∑ j : Fin (S.clusterSize idx),
              (Real.sigmoid (inner ℝ (S.fixedCovariates idx j) (unpackCRLRParam θ).1 +
                (unpackCRLRParam θ).2 idx) - S.response idx j) := by
        rw [Finset.sum_eq_single idx]
        · rw [piLp_sum_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [PiLp.smul_apply, smul_eq_mul, inner_crlrObsVec, hobs_at_k idx j]
          simp
        · intro i _ hi
          rw [piLp_sum_apply]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [PiLp.smul_apply, smul_eq_mul, hobs_at_k i j, ite_eq_right hi, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_univ idx) hmem
      have hsum2 :
          (∑ i : Fin n,
              ((2 * inner ℝ (crlrCoordVec (p := p) i) θ) • crlrCoordVec (p := p) i) k) =
            2 * (unpackCRLRParam θ).2 idx := by
        rw [Finset.sum_eq_single idx]
        · rw [PiLp.smul_apply, smul_eq_mul, inner_crlrCoordVec, hcoord_at_k idx]
          simp
        · intro i _ hi
          rw [PiLp.smul_apply, smul_eq_mul, hcoord_at_k i, ite_eq_right hi, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_univ idx) hmem
      rw [hsum1, hsum2, PiLp.toLp_apply]
      ring
  have hsum := hasGradientAt_add_fun h1 h2
  rwa [hgrad_eq] at hsum

/-- First-order stationarity characterization for unconstrained CRLR: when `0 ≤ lam`, `θ`
globally minimizes `crlrObj S lam` if and only if `crlrGrad S lam θ = 0`. -/
theorem isMinOn_univ_crlrObj_iff {n p : ℕ} (S : StratifiedSample n p) {lam : ℝ} (hlam : 0 ≤ lam)
    (θ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) :
    IsMinOn (crlrObj S lam) Set.univ θ ↔ crlrGrad S lam θ = 0 := by
  have hconv : ConvexOn ℝ Set.univ
      (fun v : EuclideanSpace ℝ (Fin (p + n)) ↦ crlrObj S lam (unpackCRLRParam v)) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hunp :
        unpackCRLRParam (a • u + b • v) = a • unpackCRLRParam u + b • unpackCRLRParam v := by
      ext r
      · simp [unpackCRLRParam_def]
      · simp [unpackCRLRParam_def]
    dsimp only
    rw [hunp]
    exact (convexOn_univ_crlrObj S hlam).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hmin_iff : IsMinOn (crlrObj S lam) Set.univ θ ↔
      IsMinOn (fun v : EuclideanSpace ℝ (Fin (p + n)) ↦ crlrObj S lam (unpackCRLRParam v))
        Set.univ (packCRLRParam θ.1 θ.2) := by
    rw [isMinOn_iff, isMinOn_iff]
    constructor
    · intro h v hv
      rw [unpackCRLRParam_packCRLRParam]
      exact h (unpackCRLRParam v) (Set.mem_univ _)
    · intro h w hw
      have hw' := h (packCRLRParam w.1 w.2) (Set.mem_univ _)
      rwa [unpackCRLRParam_packCRLRParam, unpackCRLRParam_packCRLRParam] at hw'
  rw [hmin_iff]
  have hkkt := isMinOn_linearEqFeasibleSet_iff_exists_isLinearEqKKTPoint
    (V := EuclideanSpace ℝ (Fin (p + n))) (κ := Empty) hconv
    (fun v ↦ (hasGradientAt_crlrObj S lam v).hasFDerivAt) Empty.elim Empty.elim
    (packCRLRParam θ.1 θ.2)
  rw [linearEqFeasibleSet_of_isEmpty] at hkkt
  have hleft :
      (packCRLRParam θ.1 θ.2 ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin (p + n)))) ∧
        IsMinOn (fun v : EuclideanSpace ℝ (Fin (p + n)) ↦ crlrObj S lam (unpackCRLRParam v))
          Set.univ (packCRLRParam θ.1 θ.2)) ↔
        IsMinOn (fun v : EuclideanSpace ℝ (Fin (p + n)) ↦ crlrObj S lam (unpackCRLRParam v))
          Set.univ (packCRLRParam θ.1 θ.2) :=
    and_iff_right (Set.mem_univ _)
  rw [← hleft, hkkt]
  simp only [isLinearEqKKTPoint_iff, linearEqFeasibleSet_of_isEmpty, Set.mem_univ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, true_and, unpackCRLRParam_packCRLRParam,
    exists_const]
  constructor
  · intro h0
    have h0' : packCRLRParam (crlrGrad S lam θ).1 (crlrGrad S lam θ).2 =
        packCRLRParam 0 0 := by
      rw [h0]
      ext k
      simp [packCRLRParam_apply]
    have hunp := congrArg unpackCRLRParam h0'
    simp only [unpackCRLRParam_packCRLRParam] at hunp
    exact hunp
  · intro hg
    rw [hg]
    ext k
    simp [packCRLRParam_apply]

/-- For any fixed `β` and `0 < lam`, the CRLR objective admits a unique optimal random-effects
vector `bStar : EuclideanSpace ℝ (Fin n)`. -/
theorem existsUnique_isMinOn_crlrObj_randomEffects {n p : ℕ} (S : StratifiedSample n p)
    {lam : ℝ} (hlam : 0 < lam) (β : EuclideanSpace ℝ (Fin p)) :
    ∃! bStar : EuclideanSpace ℝ (Fin n),
      IsMinOn (fun b ↦ crlrObj S lam (β, b)) Set.univ bStar := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have he_inner : ∀ (i : Fin n) (v : EuclideanSpace ℝ (Fin n)), inner ℝ (e i) v = v i := by
    intro i v
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [e, RCLike.inner_apply]
    · intro k _ hk
      simp [e, Pi.single_eq_of_ne hk]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  have hobj :
      (fun b : EuclideanSpace ℝ (Fin n) ↦ crlrObj S lam (β, b)) =
        fun b ↦
          (∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
              bernoulliNLL (S.response i j)
                (inner ℝ (e i) b + inner ℝ (S.fixedCovariates i j) β)) +
            ((2 * lam) / 2) * ‖b‖ ^ 2 := by
    ext b
    rw [crlrObj_apply, EuclideanSpace.real_norm_sq_eq]
    have hnorm : ((2 * lam) / 2) * ∑ i : Fin n, b i ^ 2 = lam * ∑ i : Fin n, (b i) ^ 2 := by ring
    rw [hnorm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [he_inner i b, add_comm (b i)]
  have hstrong : StrongConvexOn Set.univ (2 * lam)
      (fun b : EuclideanSpace ℝ (Fin n) ↦ crlrObj S lam (β, b)) := by
    rw [hobj, strongConvexOn_iff_convex]
    have hsub :
        (fun b : EuclideanSpace ℝ (Fin n) ↦
          ((∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
              bernoulliNLL (S.response i j)
                (inner ℝ (e i) b + inner ℝ (S.fixedCovariates i j) β)) +
            ((2 * lam) / 2) * ‖b‖ ^ 2) - (2 * lam) / 2 * ‖b‖ ^ 2) =
          fun b ↦ ∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
            bernoulliNLL (S.response i j)
              (inner ℝ (e i) b + inner ℝ (S.fixedCovariates i j) β) := by
      ext b
      ring
    rw [hsub]
    refine convexOn_univ_sum_finset Finset.univ _ fun i _ ↦ ?_
    refine convexOn_univ_sum_finset Finset.univ _ fun j _ ↦ ?_
    exact convexOn_univ_bernoulliNLL_comp_affine (S.response i j)
      (innerSL ℝ (e i)).toLinearMap (inner ℝ (S.fixedCovariates i j) β)
  exact hstrong.existsUnique_isMinOn_univ (by positivity)

/-- Constraint-tightening monotonicity for Fair CRLR: for `0 ≤ lam`, `0 ≤ c₁ ≤ c₂`, and
responses `S.response i j ∈ [0, 1]`, tightening `c` cannot decrease the minimum objective. -/
theorem fairCRLROptimalValue_antitone {n p : ℕ} (S : StratifiedSample n p) {lam : ℝ}
    (hlam : 0 ≤ lam) (hy : ∀ i : Fin n, ∀ j : Fin (S.clusterSize i),
      S.response i j ∈ Set.Icc (0 : ℝ) 1) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂) :
    sInf (crlrObj S lam '' fairCRLRFeasibleSet S c₂) ≤
      sInf (crlrObj S lam '' fairCRLRFeasibleSet S c₁) := by
  have himg : ∀ c : ℝ,
      crlrObj S lam '' fairCRLRFeasibleSet S c =
        (fun v : EuclideanSpace ℝ (Fin (p + n)) ↦ crlrObj S lam (unpackCRLRParam v)) ''
          {v | |inner ℝ
            (packCRLRParam (fairCRLRConstraintVec S).1 (fairCRLRConstraintVec S).2) v| ≤ c} := by
    intro c
    ext y
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨packCRLRParam θ.1 θ.2, ?_, ?_⟩
      · rw [Set.mem_ofPred_eq, ← fairCRLRCovariance_unpackCRLRParam_eq_inner,
          unpackCRLRParam_packCRLRParam]
        exact mem_fairCRLRFeasibleSet_iff.mp hθ
      · dsimp only
        rw [unpackCRLRParam_packCRLRParam]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨unpackCRLRParam v, ?_, rfl⟩
      rw [mem_fairCRLRFeasibleSet_iff, fairCRLRCovariance_unpackCRLRParam_eq_inner]
      exact hv
  rw [himg c₂, himg c₁]
  refine symmBoxOptimalValue_antitone
    (fun v : EuclideanSpace ℝ (Fin (p + n)) ↦ crlrObj S lam (unpackCRLRParam v))
    (packCRLRParam (fairCRLRConstraintVec S).1 (fairCRLRConstraintVec S).2) hc₁ hc ?_
  refine ⟨0, ?_⟩
  rintro _ ⟨v, _, rfl⟩
  dsimp only
  rw [crlrObj_apply]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    bernoulliNLL_nonneg (hy i j) _) ?_
  exact mul_nonneg hlam (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- When `0 < S.totalSize`, `⟪fairnessPenaltyVec S, packCombinedParam β₀ β b⟫` equals
`S.totalSize * fairCRLRCovariance S (β, b)` (independent of the intercept `β₀`). -/
theorem inner_fairnessPenaltyVec_packCombinedParam_eq_mul_covariance {n p : ℕ}
    (S : StratifiedSample n p) (hN : 0 < S.totalSize) (β₀ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (fairnessPenaltyVec S) (packCombinedParam β₀ β b) =
      (S.totalSize : ℝ) * fairCRLRCovariance S (β, b) := by
  rw [inner_fairnessPenaltyVec_packCombinedParam_eq_sum_centered S hN, fairCRLRCovariance_apply]
  have hN0 : (S.totalSize : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [mul_div_cancel₀ _ hN0]

/-- When `0 < S.totalSize`, `penalizedFairGLMMObj` expresses the quadratic fairness penalty
directly in terms of `fairCRLRCovariance S (β, b)`. -/
theorem penalizedFairGLMMObj_eq_add_covariance_sq {n p : ℕ} (S : StratifiedSample n p)
    (hN : 0 < S.totalSize) (lam ρ β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin n)) :
    penalizedFairGLMMObj S lam ρ β₀ β b =
      (∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
          bernoulliNLL (S.response i j) (β₀ + inner ℝ (S.fixedCovariates i j) β + b i)) +
        lam * ∑ i : Fin n, (b i) ^ 2 +
        (ρ * (S.totalSize : ℝ)) * (fairCRLRCovariance S (β, b)) ^ 2 := by
  have hN0 : (S.totalSize : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [penalizedFairGLMMObj_apply, inner_fairnessPenaltyVec_packCombinedParam_eq_mul_covariance S hN]
  have hcalc :
      (ρ / (S.totalSize : ℝ)) * ((S.totalSize : ℝ) * fairCRLRCovariance S (β, b)) ^ 2 =
        (ρ * (S.totalSize : ℝ)) * (fairCRLRCovariance S (β, b)) ^ 2 := by
    field_simp [hN0]
  rw [hcalc]

end FairCRLR

end Papers.arxiv_2405_09273
