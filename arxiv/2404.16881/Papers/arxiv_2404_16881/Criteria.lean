module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pongpisit Thanasutives, Ken-ichi Fukui, "On
   uncertainty-penalized Bayesian information criterion", arXiv:2404.16881 (v1),
   https://arxiv.org/abs/2404.16881. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# Information Criteria and Gaussian Regression Likelihood

Formalization of the definitions of the Bayesian information criterion (BIC), uncertainty-penalized
Bayesian information criterion (UBIC), and informational complexity criterion (ICOMP) from
`arXiv:2404.16881v1` (`main.tex`), together with the concrete
Gaussian linear regression likelihood, variance-profiled MLE optimality, and Bozdogan's maximal
information complexity functional on positive-definite matrices.

## Main declarations

- `supportSize`, `supportSize_sumElim`, `supportSize_const_of_ne_zero`: $\ell_0$ support
  cardinality $\|\xi\|_0$ of a coefficient vector $\xi : \kappa \to \mathbb{R}$.
- `gaussianRegLikelihood`, `gaussianRegLogLik`, `gaussianRegLogLik_eq`, `mleVariance`,
  `profileGaussianLogLik`, `isMaxOn_gaussianRegLogLik_variance`: i.i.d. Gaussian linear regression
  likelihood built from `ProbabilityTheory.gaussianPDFReal` and `ProbabilityTheory.olsObjective`,
  and proof that the variance-profiled log-likelihood maximizes `gaussianRegLogLik` over `v > 0`.
- `bic`, `ubic`, `modelBic`, `modelUbic`, `modelUbic_eq_modelBic_add`: BIC and UBIC model-selection
  criteria and their uncertainty-penalty relation.
- `bozdoganComplexity`, `bozdoganComplexity_nonneg`, `bozdoganComplexity_smul`,
  `bozdoganComplexity_fin_two_pos_witness`, `icomp`, `modelIcomp`, `relativeIcomp`,
  `relativeIcomp_nonneg`, `modelIcomp_lt_iff_threshold`: Bozdogan's maximal information complexity
  $C_1(F)$ on positive-definite matrices, ICOMP, relative ICOMP, and the complexity-penalty
  selection threshold.

## Source correspondence

From `main.tex` (`arXiv:2404.16881v1`):
- Section 1 (`Definitions`): `supportSize`,
  `gaussianRegLikelihood`, `gaussianRegLogLik`, `profileGaussianLogLik`, `bic`, `ubic`,
  `modelBic`, `modelUbic`.
- Section 3: `bozdoganComplexity`, `icomp`,
  `modelIcomp`, `relativeIcomp`, `modelIcomp_lt_iff_threshold`.
-/

public section

open scoped Matrix NNReal

namespace Papers.arxiv_2404_16881

/-! ### Support Size ($\ell_0$ Cardinality) -/

section SupportSize

/-- Number of nonzero coordinates $\|\xi\|_0 = |\{j \in \kappa : \xi_j \ne 0\}|$ of a real
coefficient vector `ξ : κ → ℝ`. -/
noncomputable def supportSize {κ : Type*} [Fintype κ] (ξ : κ → ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun j : κ ↦ ξ j ≠ 0).card

/-- Definitional formula for `supportSize`. -/
lemma supportSize_def {κ : Type*} [Fintype κ] (ξ : κ → ℝ)
    [DecidablePred fun j : κ ↦ ξ j ≠ 0] :
    supportSize ξ = (Finset.univ.filter fun j : κ ↦ ξ j ≠ 0).card := by
  classical simp [supportSize]

/-- The zero coefficient vector has support size zero. -/
@[simp]
lemma supportSize_zero {κ : Type*} [Fintype κ] :
    supportSize (0 : κ → ℝ) = 0 := by
  classical simp [supportSize]

/-- A constant nonzero vector on `κ` has support size `Fintype.card κ`. -/
lemma supportSize_const_of_ne_zero {κ : Type*} [Fintype κ] {c : ℝ} (hc : c ≠ 0) :
    supportSize (fun _ : κ ↦ c) = Fintype.card κ := by
  classical
  rw [supportSize_def, Finset.filter_true_of_mem (fun _ _ ↦ hc), Finset.card_univ]

/-- The all-ones vector on `κ` has support size `Fintype.card κ`. -/
lemma supportSize_const_one {κ : Type*} [Fintype κ] :
    supportSize (fun _ : κ ↦ (1 : ℝ)) = Fintype.card κ :=
  supportSize_const_of_ne_zero one_ne_zero

/-- The support size of a block-concatenated coefficient vector `Sum.elim ξ₁ ξ₂` is the sum of
the component support sizes. -/
@[simp]
lemma supportSize_sumElim {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (ξ₁ : κ₁ → ℝ) (ξ₂ : κ₂ → ℝ) :
    supportSize (Sum.elim ξ₁ ξ₂) = supportSize ξ₁ + supportSize ξ₂ := by
  classical
  rw [supportSize_def, supportSize_def, supportSize_def]
  have hsub : Finset.univ.filter (fun j : κ₁ ⊕ κ₂ ↦ Sum.elim ξ₁ ξ₂ j ≠ 0) =
      (Finset.univ.filter (fun j : κ₁ ↦ ξ₁ j ≠ 0)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (Finset.univ.filter (fun j : κ₂ ↦ ξ₂ j ≠ 0)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (j₁ | j₂) <;> simp
  have hdisj : Disjoint
      ((Finset.univ.filter (fun j : κ₁ ↦ ξ₁ j ≠ 0)).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((Finset.univ.filter (fun j : κ₂ ↦ ξ₂ j ≠ 0)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx₁ hx₂
    rcases hx₁ with ⟨_, _, rfl⟩
    rcases hx₂ with ⟨_, _, h⟩
    exact Sum.inl_ne_inr h.symm
  rw [hsub, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- Support size never exceeds the ambient dimension `Fintype.card κ`. -/
lemma supportSize_le_card {κ : Type*} [Fintype κ] (ξ : κ → ℝ) :
    supportSize ξ ≤ Fintype.card κ := by
  classical
  simpa [supportSize] using Finset.card_filter_le (Finset.univ : Finset κ) (fun j ↦ ξ j ≠ 0)

/-- A vector has zero support size if and only if it is identically zero. -/
lemma supportSize_eq_zero_iff {κ : Type*} [Fintype κ] (ξ : κ → ℝ) :
    supportSize ξ = 0 ↔ ξ = 0 := by
  classical
  rw [supportSize_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h ↦ funext fun j ↦ by_contradiction fun hj ↦ h (Finset.mem_univ j) hj,
    fun h j _ hj ↦ hj (congrFun h j)⟩

/-- Every nonzero coefficient vector has strictly positive support size. -/
lemma supportSize_pos_of_ne_zero {κ : Type*} [Fintype κ] {ξ : κ → ℝ} (hξ : ξ ≠ 0) :
    0 < supportSize ξ :=
  Nat.pos_of_ne_zero fun h ↦ hξ ((supportSize_eq_zero_iff ξ).mp h)

end SupportSize

/-! ### Gaussian Linear Regression Likelihood and Profile MLE -/

section GaussianLikelihood

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Likelihood of the Gaussian linear regression model $u_t \sim \mathcal{N}(\Phi \xi, v I_N)$
at variance $v \in \mathbb{R}_{\ge 0}$, built from Mathlib's `ProbabilityTheory.gaussianPDFReal`. -/
noncomputable def gaussianRegLikelihood (uₜ : ι → ℝ) (v : ℝ≥0)
    (Φ : Matrix ι κ ℝ) (ξ : κ → ℝ) : ℝ :=
  ∏ i : ι, ProbabilityTheory.gaussianPDFReal ((Φ *ᵥ ξ) i) v (uₜ i)

/-- Definitional formula for `gaussianRegLikelihood`. -/
lemma gaussianRegLikelihood_def (uₜ : ι → ℝ) (v : ℝ≥0) (Φ : Matrix ι κ ℝ) (ξ : κ → ℝ) :
    gaussianRegLikelihood uₜ v Φ ξ =
      ∏ i : ι, ProbabilityTheory.gaussianPDFReal ((Φ *ᵥ ξ) i) v (uₜ i) := by
  rw [gaussianRegLikelihood]

/-- For strictly positive variance `v ≠ 0`, `gaussianRegLikelihood` is strictly positive. -/
lemma gaussianRegLikelihood_pos (uₜ : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (Φ : Matrix ι κ ℝ) (ξ : κ → ℝ) :
    0 < gaussianRegLikelihood uₜ v Φ ξ := by
  rw [gaussianRegLikelihood_def]
  exact Finset.prod_pos fun i _ ↦
    ProbabilityTheory.gaussianPDFReal_pos ((Φ *ᵥ ξ) i) v (uₜ i) hv

/-- Gaussian linear regression log-likelihood $\log \mathcal{L}(u_t; v, \Phi, \xi)$. -/
noncomputable def gaussianRegLogLik (uₜ : ι → ℝ) (v : ℝ≥0)
    (Φ : Matrix ι κ ℝ) (ξ : κ → ℝ) : ℝ :=
  Real.log (gaussianRegLikelihood uₜ v Φ ξ)

/-- Definitional formula for `gaussianRegLogLik`. -/
lemma gaussianRegLogLik_def (uₜ : ι → ℝ) (v : ℝ≥0) (Φ : Matrix ι κ ℝ) (ξ : κ → ℝ) :
    gaussianRegLogLik uₜ v Φ ξ = Real.log (gaussianRegLikelihood uₜ v Φ ξ) := by
  rw [gaussianRegLogLik]

/-- Closed-form expansion of `gaussianRegLogLik` in terms of `ProbabilityTheory.olsObjective`:
for `v ≠ 0`, $\log \mathcal{L}(u_t; v, \Phi, \xi) = -\frac{N}{2}\log(2\pi v) -
\frac{1}{2v}\|u_t - \Phi\xi\|_2^2$. -/
theorem gaussianRegLogLik_eq (uₜ : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (Φ : Matrix ι κ ℝ) (ξ : κ → ℝ) :
    gaussianRegLogLik uₜ v Φ ξ =
      -((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi * (v : ℝ)) -
        (1 / (2 * (v : ℝ))) * ProbabilityTheory.olsObjective Φ uₜ ξ := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h2pv : 0 < 2 * Real.pi * (v : ℝ) := by positivity
  rw [gaussianRegLogLik_def, gaussianRegLikelihood_def, Real.log_prod fun i _ ↦
    (ProbabilityTheory.gaussianPDFReal_pos ((Φ *ᵥ ξ) i) v (uₜ i) hv).ne']
  have hterm : ∀ i : ι,
      Real.log (ProbabilityTheory.gaussianPDFReal ((Φ *ᵥ ξ) i) v (uₜ i)) =
        -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)) -
          (1 / (2 * (v : ℝ))) * (uₜ i - (Φ *ᵥ ξ) i) ^ 2 := by
    intro i
    rw [ProbabilityTheory.gaussianPDFReal_def,
      Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr h2pv).ne') (Real.exp_pos _).ne',
      Real.log_inv, Real.log_sqrt h2pv.le, Real.log_exp]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, ProbabilityTheory.olsObjective_def]
  ring

/-- Maximum-likelihood residual variance $\hat{v} = \mathrm{RSS}(\Phi, u_t, \xi) / N$. -/
noncomputable def mleVariance (uₜ : ι → ℝ) (Φ : Matrix ι κ ℝ) (ξ : κ → ℝ) : ℝ≥0 :=
  ⟨ProbabilityTheory.olsObjective Φ uₜ ξ / (Fintype.card ι : ℝ),
    div_nonneg (ProbabilityTheory.olsObjective_nonneg Φ uₜ ξ) (Nat.cast_nonneg _)⟩

/-- Definitional coercion formula for `mleVariance`. -/
lemma coe_mleVariance (uₜ : ι → ℝ) (Φ : Matrix ι κ ℝ) (ξ : κ → ℝ) :
    (mleVariance uₜ Φ ξ : ℝ) =
      ProbabilityTheory.olsObjective Φ uₜ ξ / (Fintype.card ι : ℝ) := by
  rw [mleVariance]; rfl

/-- Variance-profiled maximized Gaussian regression log-likelihood
$-\frac{N}{2} \log(2\pi e \cdot \mathrm{RSS}(\Phi, u_t, \xi) / N)$, attained at `mleVariance`
when `Nonempty ι` and `0 < olsObjective Φ uₜ ξ`. -/
noncomputable def profileGaussianLogLik (uₜ : ι → ℝ) (Φ : Matrix ι κ ℝ) (ξ : κ → ℝ) : ℝ :=
  -((Fintype.card ι : ℝ) / 2) *
    Real.log (2 * Real.pi * Real.exp 1 *
      (ProbabilityTheory.olsObjective Φ uₜ ξ / (Fintype.card ι : ℝ)))

/-- Definitional formula for `profileGaussianLogLik`. -/
lemma profileGaussianLogLik_def (uₜ : ι → ℝ) (Φ : Matrix ι κ ℝ) (ξ : κ → ℝ) :
    profileGaussianLogLik uₜ Φ ξ =
      -((Fintype.card ι : ℝ) / 2) *
        Real.log (2 * Real.pi * Real.exp 1 *
          (ProbabilityTheory.olsObjective Φ uₜ ξ / (Fintype.card ι : ℝ))) := by
  rw [profileGaussianLogLik]

/-- At `mleVariance` (for `Nonempty ι` and positive residual sum of squares),
`gaussianRegLogLik` equals `profileGaussianLogLik`. -/
theorem gaussianRegLogLik_mleVariance_eq [Nonempty ι] {uₜ : ι → ℝ} {Φ : Matrix ι κ ℝ}
    {ξ : κ → ℝ} (hobj : 0 < ProbabilityTheory.olsObjective Φ uₜ ξ) :
    gaussianRegLogLik uₜ (mleVariance uₜ Φ ξ) Φ ξ = profileGaussianLogLik uₜ Φ ξ := by
  have hN : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hvHat_pos : (0 : ℝ) < (mleVariance uₜ Φ ξ : ℝ) := by
    rw [coe_mleVariance]
    exact div_pos hobj hN
  have hvHat_ne : mleVariance uₜ Φ ξ ≠ 0 := by
    intro h
    have : (mleVariance uₜ Φ ξ : ℝ) = 0 := by simp [h]
    linarith
  rw [gaussianRegLogLik_eq uₜ hvHat_ne Φ ξ, profileGaussianLogLik_def, coe_mleVariance]
  have hdiv : (1 / (2 * (ProbabilityTheory.olsObjective Φ uₜ ξ / (Fintype.card ι : ℝ)))) *
      ProbabilityTheory.olsObjective Φ uₜ ξ = (Fintype.card ι : ℝ) / 2 := by
    field_simp [hobj.ne', hN.ne']
  have hmul : 2 * Real.pi * Real.exp 1 *
      (ProbabilityTheory.olsObjective Φ uₜ ξ / (Fintype.card ι : ℝ)) =
      (2 * Real.pi * (ProbabilityTheory.olsObjective Φ uₜ ξ / (Fintype.card ι : ℝ))) *
        Real.exp 1 := by
    ring
  rw [hmul, Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp, hdiv]
  ring

/-- `profileGaussianLogLik` globally maximizes `gaussianRegLogLik uₜ · Φ ξ` over all positive
variances `v ≠ 0` when `Nonempty ι` and `0 < olsObjective Φ uₜ ξ`. -/
theorem isMaxOn_gaussianRegLogLik_variance [Nonempty ι] {uₜ : ι → ℝ} {Φ : Matrix ι κ ℝ}
    {ξ : κ → ℝ} (hobj : 0 < ProbabilityTheory.olsObjective Φ uₜ ξ) :
    IsMaxOn (fun v : ℝ≥0 ↦ gaussianRegLogLik uₜ v Φ ξ)
      {v : ℝ≥0 | v ≠ 0} (mleVariance uₜ Φ ξ) := by
  intro v hv
  have hv_ne : v ≠ 0 := hv
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv_ne)
  have hN : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hvHat_pos : (0 : ℝ) < (mleVariance uₜ Φ ξ : ℝ) := by
    rw [coe_mleVariance]
    exact div_pos hobj hN
  change gaussianRegLogLik uₜ v Φ ξ ≤ gaussianRegLogLik uₜ (mleVariance uₜ Φ ξ) Φ ξ
  rw [gaussianRegLogLik_mleVariance_eq hobj, profileGaussianLogLik_def,
    gaussianRegLogLik_eq uₜ hv_ne Φ ξ]
  set vHatR : ℝ := (mleVariance uₜ Φ ξ : ℝ)
  have hvHatR_eq : vHatR = ProbabilityTheory.olsObjective Φ uₜ ξ / (Fintype.card ι : ℝ) :=
    coe_mleVariance uₜ Φ ξ
  have hratio : 0 < vHatR / (v : ℝ) := div_pos hvHat_pos hv_pos
  have hlog : Real.log (vHatR / (v : ℝ)) ≤ vHatR / (v : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hratio
  have hlog_eq : Real.log (vHatR / (v : ℝ)) =
      Real.log (2 * Real.pi * Real.exp 1 *
        (ProbabilityTheory.olsObjective Φ uₜ ξ / (Fintype.card ι : ℝ))) -
        Real.log (2 * Real.pi * (v : ℝ)) - 1 := by
    have h1 : 2 * Real.pi * Real.exp 1 *
        (ProbabilityTheory.olsObjective Φ uₜ ξ / (Fintype.card ι : ℝ)) =
        (2 * Real.pi * vHatR) * Real.exp 1 := by
      rw [← hvHatR_eq]
      ring
    rw [h1, Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp,
      Real.log_mul (by positivity) hvHat_pos.ne',
      Real.log_mul (by positivity) hv_pos.ne', Real.log_div hvHat_pos.ne' hv_pos.ne']
    ring
  have hobj_eq : (1 / (2 * (v : ℝ))) * ProbabilityTheory.olsObjective Φ uₜ ξ =
      ((Fintype.card ι : ℝ) / 2) * (vHatR / (v : ℝ)) := by
    rw [hvHatR_eq]
    field_simp [hN.ne', hv_pos.ne']
  have key : 0 ≤ ((Fintype.card ι : ℝ) / 2) *
      (vHatR / (v : ℝ) - 1 - Real.log (vHatR / (v : ℝ))) :=
    mul_nonneg (by positivity) (by linarith)
  have hgap :
      -((Fintype.card ι : ℝ) / 2) *
          Real.log (2 * Real.pi * Real.exp 1 *
            (ProbabilityTheory.olsObjective Φ uₜ ξ / (Fintype.card ι : ℝ))) -
        (-((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi * (v : ℝ)) -
          (1 / (2 * (v : ℝ))) * ProbabilityTheory.olsObjective Φ uₜ ξ) =
      ((Fintype.card ι : ℝ) / 2) * (vHatR / (v : ℝ) - 1 - Real.log (vHatR / (v : ℝ))) := by
    rw [hlog_eq, hobj_eq]
    ring
  linarith [key, hgap]

/-- Fixed-variance Gaussian log-likelihood depends on `(Φ, ξ)` only through `Φ *ᵥ ξ`. -/
theorem gaussianRegLogLik_eq_of_mulVec_eq {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (uₜ : ι → ℝ) (v : ℝ≥0) (Φ₁ : Matrix ι κ₁ ℝ) (ξ₁ : κ₁ → ℝ)
    (Φ₂ : Matrix ι κ₂ ℝ) (ξ₂ : κ₂ → ℝ) (h : Φ₁ *ᵥ ξ₁ = Φ₂ *ᵥ ξ₂) :
    gaussianRegLogLik uₜ v Φ₁ ξ₁ = gaussianRegLogLik uₜ v Φ₂ ξ₂ := by
  simp only [gaussianRegLogLik_def, gaussianRegLikelihood_def, h]

/-- Profiled Gaussian log-likelihood depends on `(Φ, ξ)` only through `Φ *ᵥ ξ`. -/
theorem profileGaussianLogLik_eq_of_mulVec_eq {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (uₜ : ι → ℝ) (Φ₁ : Matrix ι κ₁ ℝ) (ξ₁ : κ₁ → ℝ)
    (Φ₂ : Matrix ι κ₂ ℝ) (ξ₂ : κ₂ → ℝ) (h : Φ₁ *ᵥ ξ₁ = Φ₂ *ᵥ ξ₂) :
    profileGaussianLogLik uₜ Φ₁ ξ₁ = profileGaussianLogLik uₜ Φ₂ ξ₂ := by
  simp only [profileGaussianLogLik_def, ProbabilityTheory.olsObjective_def, h]

end GaussianLikelihood

/-! ### BIC, UBIC, Bozdogan Complexity, and ICOMP -/

section CriteriaDefs

/-- Bayesian information criterion $\mathrm{BIC} = -2\log\mathcal{L} + \log(N)\,k$ for sample
count `N`, log-likelihood `logLik`, and support size `k`. -/
noncomputable def bic (N : ℕ) (logLik : ℝ) (k : ℕ) : ℝ :=
  -2 * logLik + Real.log (N : ℝ) * (k : ℝ)

/-- Definitional equality for `bic`. -/
lemma bic_def (N : ℕ) (logLik : ℝ) (k : ℕ) :
    bic N logLik k = -2 * logLik + Real.log (N : ℝ) * (k : ℝ) := by
  rw [bic]

/-- Uncertainty-penalized Bayesian information criterion
$\mathrm{UBIC} = -2\log\mathcal{L} + \log(N)\,(k + u)$ for sample count `N`, log-likelihood
`logLik`, support size `k`, and quantified uncertainty `u`. -/
noncomputable def ubic (N : ℕ) (logLik : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  -2 * logLik + Real.log (N : ℝ) * ((k : ℝ) + u)

/-- Definitional equality for `ubic`. -/
lemma ubic_def (N : ℕ) (logLik : ℝ) (k : ℕ) (u : ℝ) :
    ubic N logLik k u = -2 * logLik + Real.log (N : ℝ) * ((k : ℝ) + u) := by
  rw [ubic]

/-- When the uncertainty penalty `u` is a natural number `(m : ℕ)`, `ubic` with support `k`
matches `bic` with support `k + m` at the same log-likelihood and sample size. -/
theorem ubic_nat_eq_bic (N : ℕ) (logLik : ℝ) (k m : ℕ) :
    ubic N logLik k (m : ℝ) = bic N logLik (k + m) := by
  simp [ubic_def, bic_def, Nat.cast_add]

/-- Model-level BIC evaluated on a design matrix `Φ : Matrix ι κ ℝ` and coefficient vector
`ξ : κ → ℝ` under a log-likelihood functional `logLik`. -/
noncomputable def modelBic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (logLik : Matrix ι κ ℝ → (κ → ℝ) → ℝ) (Φ : Matrix ι κ ℝ) (ξ : κ → ℝ) : ℝ :=
  bic (Fintype.card ι) (logLik Φ ξ) (supportSize ξ)

/-- Definitional equality for `modelBic`. -/
lemma modelBic_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (logLik : Matrix ι κ ℝ → (κ → ℝ) → ℝ) (Φ : Matrix ι κ ℝ) (ξ : κ → ℝ) :
    modelBic logLik Φ ξ = bic (Fintype.card ι) (logLik Φ ξ) (supportSize ξ) := by
  rw [modelBic]

/-- Model-level UBIC evaluated on `(Φ, ξ)` with quantified uncertainty `u`. -/
noncomputable def modelUbic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (logLik : Matrix ι κ ℝ → (κ → ℝ) → ℝ) (Φ : Matrix ι κ ℝ) (ξ : κ → ℝ) (u : ℝ) : ℝ :=
  ubic (Fintype.card ι) (logLik Φ ξ) (supportSize ξ) u

/-- Definitional equality for `modelUbic`. -/
lemma modelUbic_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (logLik : Matrix ι κ ℝ → (κ → ℝ) → ℝ) (Φ : Matrix ι κ ℝ) (ξ : κ → ℝ) (u : ℝ) :
    modelUbic logLik Φ ξ u = ubic (Fintype.card ι) (logLik Φ ξ) (supportSize ξ) u := by
  rw [modelUbic]

/-- Relation between `modelUbic` and `modelBic` on the same `(Φ, ξ)`:
$\mathrm{UBIC}_\Phi(\xi, u) = \mathrm{BIC}_\Phi(\xi) + \log(N)\, u$. -/
theorem modelUbic_eq_modelBic_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    (logLik : Matrix ι κ ℝ → (κ → ℝ) → ℝ) (Φ : Matrix ι κ ℝ) (ξ : κ → ℝ) (u : ℝ) :
    modelUbic logLik Φ ξ u =
      modelBic logLik Φ ξ + Real.log (Fintype.card ι : ℝ) * u := by
  simp only [modelUbic_def, modelBic_def, ubic_def, bic_def]
  ring

/-- Bozdogan's maximal information complexity functional
$C_1(F) = \frac{s}{2}\log(\mathrm{tr}(F)/s) - \frac{1}{2}\log\det(F)$ on a square matrix
`F : Matrix s s ℝ` of dimension `s = Fintype.card s`. -/
noncomputable def bozdoganComplexity {s : Type*} [Fintype s] [DecidableEq s]
    (F : Matrix s s ℝ) : ℝ :=
  (Fintype.card s : ℝ) / 2 * Real.log (F.trace / (Fintype.card s : ℝ)) -
    (1 / 2 : ℝ) * Real.log F.det

/-- Definitional equality for `bozdoganComplexity`. -/
lemma bozdoganComplexity_def {s : Type*} [Fintype s] [DecidableEq s] (F : Matrix s s ℝ) :
    bozdoganComplexity F =
      (Fintype.card s : ℝ) / 2 * Real.log (F.trace / (Fintype.card s : ℝ)) -
        (1 / 2 : ℝ) * Real.log F.det := by
  rw [bozdoganComplexity]

/-- Nonnegativity of `bozdoganComplexity F` for every positive-definite matrix `F` on a nonempty
finite index type. -/
theorem bozdoganComplexity_nonneg {s : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    {F : Matrix s s ℝ} (hF : F.PosDef) :
    0 ≤ bozdoganComplexity F := by
  have hs : (0 : ℝ) < (Fintype.card s : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htr : 0 < F.trace := hF.trace_pos
  set m : ℝ := F.trace / (Fintype.card s : ℝ)
  have hm : 0 < m := div_pos htr hs
  have hdet : F.det = ∏ i : s, hF.1.eigenvalues i := by
    simpa using hF.1.det_eq_prod_eigenvalues
  have htr_eig : F.trace = ∑ i : s, hF.1.eigenvalues i := by
    simpa using hF.1.trace_eq_sum_eigenvalues
  have heig_pos : ∀ i : s, 0 < hF.1.eigenvalues i := fun i ↦ hF.eigenvalues_pos i
  have hlog_det : Real.log F.det = ∑ i : s, Real.log (hF.1.eigenvalues i) := by
    rw [hdet, Real.log_prod fun i _ ↦ (heig_pos i).ne']
  have hbound : ∑ i : s, Real.log (hF.1.eigenvalues i / m) ≤
      ∑ i : s, (hF.1.eigenvalues i / m - 1) :=
    Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (div_pos (heig_pos i) hm)
  have hsum_rhs : ∑ i : s, (hF.1.eigenvalues i / m - 1) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← htr_eig, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    have : F.trace / m = (Fintype.card s : ℝ) := by
      dsimp [m]
      field_simp [hs.ne', htr.ne']
    linarith
  have hsum_lhs : ∑ i : s, Real.log (hF.1.eigenvalues i / m) =
      Real.log F.det - (Fintype.card s : ℝ) * Real.log m := by
    have hlog_div : ∀ i : s, Real.log (hF.1.eigenvalues i / m) =
        Real.log (hF.1.eigenvalues i) - Real.log m :=
      fun i ↦ Real.log_div (heig_pos i).ne' hm.ne'
    simp_rw [hlog_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hlog_det]
  rw [bozdoganComplexity_def]
  change 0 ≤ (Fintype.card s : ℝ) / 2 * Real.log m - (1 / 2 : ℝ) * Real.log F.det
  linarith

/-- Positive scalar invariance of `bozdoganComplexity`: for `0 < c` and `F` positive definite,
$C_1(c F) = C_1(F)$. -/
theorem bozdoganComplexity_smul {s : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    {c : ℝ} (hc : 0 < c) {F : Matrix s s ℝ} (hF : F.PosDef) :
    bozdoganComplexity (c • F) = bozdoganComplexity F := by
  have hs : (0 : ℝ) < (Fintype.card s : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htr : 0 < F.trace := hF.trace_pos
  have hdet : 0 < F.det := hF.det_pos
  rw [bozdoganComplexity_def, bozdoganComplexity_def, Matrix.trace_smul, Matrix.det_smul,
    smul_eq_mul]
  have hdiv : c * F.trace / (Fintype.card s : ℝ) = c * (F.trace / (Fintype.card s : ℝ)) := by
    ring
  rw [hdiv, Real.log_mul hc.ne' (div_pos htr hs).ne',
    Real.log_mul (pow_pos hc _).ne' hdet.ne', Real.log_pow]
  ring

/-- Informational complexity criterion $\mathrm{ICOMP} = -2\log\mathcal{L} + 2 a c$ with
complexity weight `a` and parametric complexity `c`. -/
noncomputable def icomp (logLik a c : ℝ) : ℝ :=
  -2 * logLik + 2 * a * c

/-- Definitional equality for `icomp`. -/
lemma icomp_def (logLik a c : ℝ) :
    icomp logLik a c = -2 * logLik + 2 * a * c := by
  rw [icomp]

/-- Model-level ICOMP evaluated on `(Φ, ξ)` with penalty weight `a` and complexity functional
`complexity`. -/
noncomputable def modelIcomp {ι κ : Type*}
    (logLik : Matrix ι κ ℝ → (κ → ℝ) → ℝ) (a : ℝ)
    (complexity : Matrix ι κ ℝ → (κ → ℝ) → ℝ)
    (Φ : Matrix ι κ ℝ) (ξ : κ → ℝ) : ℝ :=
  icomp (logLik Φ ξ) a (complexity Φ ξ)

/-- Definitional equality for `modelIcomp`. -/
lemma modelIcomp_def {ι κ : Type*}
    (logLik : Matrix ι κ ℝ → (κ → ℝ) → ℝ) (a : ℝ)
    (complexity : Matrix ι κ ℝ → (κ → ℝ) → ℝ)
    (Φ : Matrix ι κ ℝ) (ξ : κ → ℝ) :
    modelIcomp logLik a complexity Φ ξ = icomp (logLik Φ ξ) a (complexity Φ ξ) := by
  rw [modelIcomp]

/-- Relative ICOMP $\mathrm{ICOMP}_\Phi(\xi) - \min_{\beta \in S} \mathrm{ICOMP}_\Phi(\beta)$
over a nonempty finite candidate set `S`. -/
noncomputable def relativeIcomp {ι κ : Type*}
    (logLik : Matrix ι κ ℝ → (κ → ℝ) → ℝ) (a : ℝ)
    (complexity : Matrix ι κ ℝ → (κ → ℝ) → ℝ)
    (Φ : Matrix ι κ ℝ) (S : Finset (κ → ℝ)) (hS : S.Nonempty) (ξ : κ → ℝ) : ℝ :=
  modelIcomp logLik a complexity Φ ξ - S.inf' hS (fun β ↦ modelIcomp logLik a complexity Φ β)

/-- Definitional equality for `relativeIcomp`. -/
lemma relativeIcomp_def {ι κ : Type*}
    (logLik : Matrix ι κ ℝ → (κ → ℝ) → ℝ) (a : ℝ)
    (complexity : Matrix ι κ ℝ → (κ → ℝ) → ℝ)
    (Φ : Matrix ι κ ℝ) (S : Finset (κ → ℝ)) (hS : S.Nonempty) (ξ : κ → ℝ) :
    relativeIcomp logLik a complexity Φ S hS ξ =
      modelIcomp logLik a complexity Φ ξ -
        S.inf' hS (fun β ↦ modelIcomp logLik a complexity Φ β) := by
  rw [relativeIcomp]

/-- Relative ICOMP is nonnegative on every candidate model `ξ ∈ S`. -/
theorem relativeIcomp_nonneg {ι κ : Type*}
    (logLik : Matrix ι κ ℝ → (κ → ℝ) → ℝ) (a : ℝ)
    (complexity : Matrix ι κ ℝ → (κ → ℝ) → ℝ)
    (Φ : Matrix ι κ ℝ) (S : Finset (κ → ℝ)) (hS : S.Nonempty) {ξ : κ → ℝ} (hξ : ξ ∈ S) :
    0 ≤ relativeIcomp logLik a complexity Φ S hS ξ := by
  rw [relativeIcomp_def, sub_nonneg]
  exact Finset.inf'_le (fun β ↦ modelIcomp logLik a complexity Φ β) hξ

/-- Monotone-complexity selection threshold for ICOMP: when `complexity Φ ξ₁ < complexity Φ ξ₂`,
ICOMP prefers `ξ₁` over `ξ₂` if and only if the penalty weight `a` exceeds the log-likelihood
gain per unit complexity increase. -/
theorem modelIcomp_lt_iff_threshold {ι κ : Type*}
    (logLik : Matrix ι κ ℝ → (κ → ℝ) → ℝ) (a : ℝ)
    (complexity : Matrix ι κ ℝ → (κ → ℝ) → ℝ)
    (Φ : Matrix ι κ ℝ) {ξ₁ ξ₂ : κ → ℝ}
    (hc : complexity Φ ξ₁ < complexity Φ ξ₂) :
    modelIcomp logLik a complexity Φ ξ₁ < modelIcomp logLik a complexity Φ ξ₂ ↔
      (logLik Φ ξ₂ - logLik Φ ξ₁) / (complexity Φ ξ₂ - complexity Φ ξ₁) < a := by
  have hpos : 0 < complexity Φ ξ₂ - complexity Φ ξ₁ := sub_pos.mpr hc
  rw [modelIcomp_def, modelIcomp_def, icomp_def, icomp_def, div_lt_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- Concrete `Fin 2` positive-definite non-scalar witness confirming that `bozdoganComplexity`
is strictly positive away from scalar multiples of the identity. -/
theorem bozdoganComplexity_fin_two_pos_witness :
    let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun j ↦ match j with | 0 => 1 | 1 => 4)
    F.PosDef ∧ 0 < bozdoganComplexity F := by
  intro F
  have hF : F.PosDef := by
    refine Matrix.PosDef.diagonal ?_
    intro j
    match j with
    | 0 => norm_num
    | 1 => norm_num
  refine ⟨hF, ?_⟩
  rw [bozdoganComplexity_def]
  have htr : F.trace = 5 := by
    simp [F, Matrix.trace, Matrix.diagonal]
    norm_num
  have hdet : F.det = 4 := by
    simp [F, Matrix.det_diagonal]
  rw [htr, hdet, Fintype.card_fin]
  have hlog : Real.log (4 : ℝ) < 2 * Real.log ((5 : ℝ) / 2) := by
    rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 5 / 2)]
    refine Real.log_lt_log (by norm_num) ?_
    norm_num
  linarith

end CriteriaDefs

end Papers.arxiv_2404_16881
