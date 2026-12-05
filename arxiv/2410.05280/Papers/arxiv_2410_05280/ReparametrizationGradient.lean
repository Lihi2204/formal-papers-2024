module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas G. Brooks, "Sampling Spiked Wishart
   Eigenvalues", arXiv:2410.05280 (v1), https://arxiv.org/abs/2410.05280v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Papers.arxiv_2410_05280.SpikedWishartTheorem

/-!
# Reparametrization Trick and Singular-Value Gradients for Spiked Wishart Fitting

This module formalizes Section 5 (`\label{fitting-and-gradient-descent}`, lines 442–488) of
Thomas G. Brooks, *Sampling Spiked Wishart Eigenvalues*, `arXiv:2410.05280v1`:

1. **Reparametrization $\mathbf{H}' := \mathrm{diag}(\sigma_1^{-1}, \dots, \sigma_m^{-1})
   \mathbf{H}$ and $\sigma$-independence of $\mathbf{H}'$ (lines 457–464)**:
   * `reparametrizeH σ H' = Matrix.diagonal σ * H'` and
     `unscaleH σ H = Matrix.diagonal (fun r ↦ (σ r)⁻¹) * H`.
   * `map_unscaleH_spikedBandedEntryMeasure`, `map_reparametrizeH_spikedBandedEntryMeasure`,
     `isSpikedBandedMatrix_unscaleH_iff`, and `hasLaw_unscaleH_eq_standard`: the unscaled matrix
     $\mathbf{H}'$ has the parameter-free standard $(k+1)$-diagonal law
     `matrixPiMeasure (spikedBandedEntryMeasure m n k (fun _ ↦ 1))`, whose entries are either
     standard normal $N(0, 1)$, $\chi$ with degrees of freedom independent of $\sigma$, or $0$.
2. **Entrywise partial derivatives $\frac{\partial \mathbf{H}_{i,j}}{\partial \sigma_r}$
   (lines 465–470)**:
   * `hasDerivAt_reparametrizeH_entry` and `hasDerivAt_reparametrizeH_entry_eq_inv_mul`:
     $$\frac{\partial \mathbf{H}_{i,j}}{\partial \sigma_r}
       = \begin{cases} \mathbf{H}'_{r,j} & r = i \\ 0 & \text{otherwise} \end{cases}
       = \begin{cases} \sigma_r^{-1} \mathbf{H}_{r,j} & r = i \\ 0 & \text{otherwise}. \end{cases}$$
3. **Singular value decomposition $\mathbf{H} = \mathbf{U}\mathbf{D}\mathbf{V}^T$ and singular-value
   perturbation derivative $\frac{\partial d_\ell}{\partial \mathbf{H}_{i,j}} =
   \mathbf{U}_{i,\ell}\mathbf{V}_{j,\ell}$ (lines 472–478)**:
   * `svdBilinear U V l l' M = (Uᵀ * M * V) l l'`, `svdBilinear_eq_of_svd`, and
     `hasDerivAt_svdBilinear_entry`.
   * `hasDerivAt_singularValue_of_svdCurve`: first-order Hellmann–Feynman singular-value
     perturbation theorem proving that along any differentiable matrix curve $t \mapsto H(t)$ with
     differentiable unit-norm left and right singular vectors $u(t), v(t)$ satisfying
     $H(t_0) v(t_0) = d_0 u(t_0)$ and $u(t_0)^T H(t_0) = d_0 v(t_0)^T$, the derivatives of $u(t)$
     and $v(t)$ vanish identically in $\frac{d}{dt}(u(t)^T H(t) v(t))|_{t = t_0}$, yielding
     $\sum_{i,j} u_i(t_0) H'_{i,j}(t_0) v_j(t_0)$.
4. **Chain rule for $\frac{\partial d_\ell}{\partial \sigma_r}$ and Monte Carlo sample-mean
   derivative (lines 479–488)**:
   * `hasDerivAt_singularValue_spike` and `singularValue_spike_deriv_eq_inv_mul_sum`:
     $$\frac{\partial d_\ell}{\partial \sigma_r}
       = \sum_{i,j} \frac{\partial d_\ell}{\partial \mathbf{H}_{i,j}}
           \frac{\partial \mathbf{H}_{i,j}}{\partial \sigma_r}
       = \sum_{j=1}^n \mathbf{U}_{r,\ell} \mathbf{V}_{j,\ell} \mathbf{H}'_{r,j}
       = \sigma_r^{-1} \mathbf{U}_{r,\ell} \sum_{j=1}^n \mathbf{H}_{r,j} \mathbf{V}_{j,\ell}.$$
   * `hasDerivAt_sampleMean_singularValue_spike`: differentiation of the Monte Carlo sample mean
     over a sample of $S$ independent matrices (lines 485–488).

## Main declarations

* `Papers.arxiv_2410_05280.reparametrizeH`, `Papers.arxiv_2410_05280.unscaleH`: row-scaling
  reparametrization $\mathbf{H} = \mathrm{diag}(\sigma)\mathbf{H}'$ and
  $\mathbf{H}' = \mathrm{diag}(\sigma^{-1})\mathbf{H}$.
* `Papers.arxiv_2410_05280.map_unscaleH_spikedBandedEntryMeasure`,
  `Papers.arxiv_2410_05280.hasLaw_unscaleH_eq_standard`: $\sigma$-independence of the law of
  $\mathbf{H}'$.
* `Papers.arxiv_2410_05280.hasDerivAt_reparametrizeH_entry`,
  `Papers.arxiv_2410_05280.hasDerivAt_reparametrizeH_entry_eq_inv_mul`: entrywise derivatives
  $\partial \mathbf{H}_{i,j} / \partial \sigma_r$.
* `Papers.arxiv_2410_05280.svdBilinear`, `Papers.arxiv_2410_05280.hasDerivAt_svdBilinear_entry`,
  `Papers.arxiv_2410_05280.hasDerivAt_singularValue_of_svdCurve`: SVD singular-value sensitivity
  $\partial d_\ell / \partial \mathbf{H}_{i,j} = \mathbf{U}_{i,\ell}\mathbf{V}_{j,\ell}$.
* `Papers.arxiv_2410_05280.hasDerivAt_singularValue_spike`,
  `Papers.arxiv_2410_05280.singularValue_spike_deriv_eq_inv_mul_sum`,
  `Papers.arxiv_2410_05280.hasDerivAt_sampleMean_singularValue_spike`: single-sample and
  sample-mean derivatives $\partial d_\ell / \partial \sigma_r$.

## Source correspondence

* `sampling_spiked_wishart_eigenvalues.tex` (`arXiv:2410.05280v1`):
  * Section `Fitting and gradient descent` (`\label{fitting-and-gradient-descent}`, lines 442–488):
    `reparametrizeH`, `unscaleH`, `map_unscaleH_spikedBandedEntryMeasure`,
    `hasLaw_unscaleH_eq_standard`, `hasDerivAt_reparametrizeH_entry`,
    `hasDerivAt_reparametrizeH_entry_eq_inv_mul`, `svdBilinear`,
    `hasDerivAt_svdBilinear_entry`, `hasDerivAt_singularValue_of_svdCurve`,
    `hasDerivAt_singularValue_spike`, `singularValue_spike_deriv_eq_inv_mul_sum`,
    `hasDerivAt_sampleMean_singularValue_spike`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2410_05280

/-! ### 1. Reparametrization and $\sigma$-independence (lines 457–464) -/

section Reparametrization

variable {m n : ℕ}

/-- Row-scaling reparametrization $\mathbf{H} = \mathrm{diag}(\sigma_1, \dots, \sigma_m)
\mathbf{H}'$ from a parameter-free base sample $\mathbf{H}'$ (lines 458–464). -/
def reparametrizeH (σ : Fin m → ℝ) (H' : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.diagonal σ * H'

/-- Unscaling transformation
$\mathbf{H}' := \mathrm{diag}(\sigma_1^{-1}, \dots, \sigma_m^{-1}) \mathbf{H}$
(display equation on line 458). -/
def unscaleH (σ : Fin m → ℝ) (H : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.diagonal (fun r ↦ (σ r)⁻¹) * H

@[simp]
theorem reparametrizeH_apply (σ : Fin m → ℝ) (H' : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    reparametrizeH σ H' i j = σ i * H' i j := by
  simp [reparametrizeH, Matrix.diagonal_mul]

@[simp]
theorem unscaleH_apply (σ : Fin m → ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    unscaleH σ H i j = (σ i)⁻¹ * H i j := by
  simp [unscaleH, Matrix.diagonal_mul]

/-- When `∀ r, σ r ≠ 0`, `reparametrizeH σ` and `unscaleH σ` are mutual inverses. -/
@[simp]
theorem reparametrizeH_unscaleH {σ : Fin m → ℝ} (hσ : ∀ r, σ r ≠ 0)
    (H : Matrix (Fin m) (Fin n) ℝ) :
    reparametrizeH σ (unscaleH σ H) = H := by
  ext i j
  simp [← mul_assoc, mul_inv_cancel₀ (hσ i)]

@[simp]
theorem unscaleH_reparametrizeH {σ : Fin m → ℝ} (hσ : ∀ r, σ r ≠ 0)
    (H' : Matrix (Fin m) (Fin n) ℝ) :
    unscaleH σ (reparametrizeH σ H') = H' := by
  ext i j
  simp [← mul_assoc, inv_mul_cancel₀ (hσ i)]

@[fun_prop]
theorem measurable_reparametrizeH (σ : Fin m → ℝ) :
    Measurable (reparametrizeH (n := n) σ) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  have hfn : (fun H' : Matrix (Fin m) (Fin n) ℝ ↦ reparametrizeH σ H' i j) =
      fun H' ↦ σ i * H' i j := funext fun H' ↦ reparametrizeH_apply σ H' i j
  rw [hfn]
  exact (measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply i)))

@[fun_prop]
theorem measurable_unscaleH (σ : Fin m → ℝ) :
    Measurable (unscaleH (n := n) σ) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  have hfn : (fun H : Matrix (Fin m) (Fin n) ℝ ↦ unscaleH σ H i j) =
      fun H ↦ (σ i)⁻¹ * H i j := funext fun H ↦ unscaleH_apply σ H i j
  rw [hfn]
  exact (measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply i)))

/-- Scaling a standard `spikedBandedEntryMeasure m n k (fun _ ↦ 1) r c` coordinate by `σ r > 0`
yields `spikedBandedEntryMeasure m n k σ r c`. -/
theorem map_const_mul_spikedBandedEntryMeasure_one {m n k : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ r, 0 < σ r) (r : Fin m) (c : Fin n) :
    (spikedBandedEntryMeasure m n k (fun _ ↦ 1) r c).map (fun x ↦ σ r * x) =
      spikedBandedEntryMeasure m n k σ r c := by
  rw [spikedBandedEntryMeasure_def, spikedBandedEntryMeasure_def]
  split_ifs
  · rw [chiMeasure_map_const_mul (hσ r), mul_one]
  · have h1 : gaussianVar 1 = 1 := Subtype.ext (by simp [coe_gaussianVar])
    rw [h1, gaussianReal_map_const_mul, mul_zero, mul_one]
    rfl
  · rw [chiMeasure_map_const_mul (hσ r), mul_one]
  · rw [Measure.map_dirac' (by fun_prop), mul_zero]

/-- Unscaling `spikedBandedEntryMeasure m n k σ r c` by `(σ r)⁻¹` (with `σ r > 0`) yields the
$\sigma$-independent standard coordinate measure
`spikedBandedEntryMeasure m n k (fun _ ↦ 1) r c` (lines 459–462). -/
theorem map_inv_mul_spikedBandedEntryMeasure {m n k : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ r, 0 < σ r) (r : Fin m) (c : Fin n) :
    (spikedBandedEntryMeasure m n k σ r c).map (fun x ↦ (σ r)⁻¹ * x) =
      spikedBandedEntryMeasure m n k (fun _ ↦ 1) r c := by
  rw [← map_const_mul_spikedBandedEntryMeasure_one hσ r c,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hid : ((fun x : ℝ ↦ (σ r)⁻¹ * x) ∘ fun x : ℝ ↦ σ r * x) = id := by
    funext x
    simp [← mul_assoc, inv_mul_cancel₀ (hσ r).ne']
  rw [hid, Measure.map_id]

/-- Pushing the parameter-free standard banded law
`matrixPiMeasure (spikedBandedEntryMeasure m n k (fun _ ↦ 1))` forward by `reparametrizeH σ`
produces `matrixPiMeasure (spikedBandedEntryMeasure m n k σ)`. -/
theorem map_reparametrizeH_spikedBandedEntryMeasure {m n k : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ r, 0 < σ r) :
    (matrixPiMeasure (spikedBandedEntryMeasure m n k (fun _ ↦ 1))).map (reparametrizeH σ) =
      matrixPiMeasure (spikedBandedEntryMeasure m n k σ) := by
  let _ : ∀ r c, IsProbabilityMeasure (spikedBandedEntryMeasure m n k (fun _ ↦ 1) r c) :=
    isProbabilityMeasure_spikedBandedEntryMeasure (fun _ ↦ zero_lt_one)
  let _ : ∀ r c, IsProbabilityMeasure (spikedBandedEntryMeasure m n k σ r c) :=
    isProbabilityMeasure_spikedBandedEntryMeasure hσ
  have hrow : ∀ r : Fin m,
      MeasurePreserving (fun row : Fin n → ℝ ↦ fun c : Fin n ↦ σ r * row c)
        (Measure.pi (spikedBandedEntryMeasure m n k (fun _ ↦ 1) r))
        (Measure.pi (spikedBandedEntryMeasure m n k σ r)) := fun r ↦ by
    have hcol : ∀ c : Fin n,
        MeasurePreserving (fun x : ℝ ↦ σ r * x)
          (spikedBandedEntryMeasure m n k (fun _ ↦ 1) r c)
          (spikedBandedEntryMeasure m n k σ r c) := fun c ↦
      ⟨by fun_prop, map_const_mul_spikedBandedEntryMeasure_one hσ r c⟩
    exact measurePreserving_pi _ _ hcol
  have : ∀ r : Fin m, SigmaFinite (Measure.pi (spikedBandedEntryMeasure m n k (fun _ ↦ 1) r)) :=
    fun _ ↦ inferInstance
  have : ∀ r : Fin m, SigmaFinite (Measure.pi (spikedBandedEntryMeasure m n k σ r)) :=
    fun _ ↦ inferInstance
  have hmat := measurePreserving_pi _ _ hrow
  have hfn : (fun H' : Matrix (Fin m) (Fin n) ℝ ↦ fun r c ↦ σ r * H' r c) = reparametrizeH σ := by
    funext H'; ext r c; exact (reparametrizeH_apply σ H' r c).symm
  rw [← hfn]
  exact hmat.map_eq

/-- Pushing `matrixPiMeasure (spikedBandedEntryMeasure m n k σ)` forward by `unscaleH σ` produces
the $\sigma$-independent standard banded law
`matrixPiMeasure (spikedBandedEntryMeasure m n k (fun _ ↦ 1))` (lines 458–462). -/
theorem map_unscaleH_spikedBandedEntryMeasure {m n k : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ r, 0 < σ r) :
    (matrixPiMeasure (spikedBandedEntryMeasure m n k σ)).map (unscaleH σ) =
      matrixPiMeasure (spikedBandedEntryMeasure m n k (fun _ ↦ 1)) := by
  rw [← map_reparametrizeH_spikedBandedEntryMeasure hσ,
    Measure.map_map (measurable_unscaleH σ) (measurable_reparametrizeH σ)]
  have hid : (unscaleH (n := n) σ ∘ reparametrizeH σ) = id :=
    funext (unscaleH_reparametrizeH fun r ↦ (hσ r).ne')
  rw [hid, Measure.map_id]

/-- **$\sigma$-independence of the reparametrized matrix $\mathbf{H}'$ (lines 458–464).**
If $\mathbf{H}$ satisfies `IsSpikedBandedMatrix k σ H P` with $k \ge 1$ and $\sigma_r > 0$, then
$\mathbf{H}'(\omega) = \mathrm{unscaleH}\ \sigma\ (\mathbf{H}\ \omega) =
\mathrm{diag}(\sigma_1^{-1}, \dots, \sigma_m^{-1}) \mathbf{H}(\omega)$ satisfies
`IsSpikedBandedMatrix k (fun _ ↦ 1)` and has the parameter-free joint law
`matrixPiMeasure (spikedBandedEntryMeasure m n k (fun _ ↦ 1))`, which does not depend on
$\sigma_1, \dots, \sigma_m$. -/
theorem hasLaw_unscaleH_eq_standard {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} (hk : 1 ≤ k) {σ : Fin m → ℝ} (hσ : ∀ r, 0 < σ r)
    {H : Ω → Matrix (Fin m) (Fin n) ℝ} (hH : IsSpikedBandedMatrix k σ H P) :
    HasLaw (fun ω ↦ unscaleH σ (H ω))
      (matrixPiMeasure (spikedBandedEntryMeasure m n k (fun _ ↦ 1))) P ∧
    IsSpikedBandedMatrix k (fun _ ↦ 1) (fun ω ↦ unscaleH σ (H ω)) P := by
  have hH_law := (isSpikedBandedMatrix_iff_hasLaw_matrixPiMeasure hk hσ).mp hH
  have hunscale_law : HasLaw (fun ω ↦ unscaleH σ (H ω))
      (matrixPiMeasure (spikedBandedEntryMeasure m n k (fun _ ↦ 1))) P :=
    (HasLaw.mk (measurable_unscaleH σ).aemeasurable
      (map_unscaleH_spikedBandedEntryMeasure hσ)).fun_comp hH_law
  exact ⟨hunscale_law,
    (isSpikedBandedMatrix_iff_hasLaw_matrixPiMeasure hk (fun _ ↦ zero_lt_one)).mpr hunscale_law⟩

end Reparametrization

/-! ### 2. Entrywise partial derivatives $\partial \mathbf{H}_{i,j} / \partial \sigma_r$ -/

section EntrywiseDerivatives

variable {m n : ℕ}

/-- **First equality of the entrywise partial derivative display (lines 466–467)**:
For fixed base sample $\mathbf{H}'$ and
$\mathbf{H}(\sigma) = \mathrm{diag}(\sigma)\mathbf{H}'$,
$$\frac{\partial \mathbf{H}_{i,j}}{\partial \sigma_r}
  = \begin{cases} \mathbf{H}'_{r,j} & i = r \\ 0 & \text{otherwise}. \end{cases}$$ -/
theorem hasDerivAt_reparametrizeH_entry (σ : Fin m → ℝ) (H' : Matrix (Fin m) (Fin n) ℝ)
    (r i : Fin m) (j : Fin n) :
    HasDerivAt (fun s : ℝ ↦ reparametrizeH (Function.update σ r s) H' i j)
      (if i = r then H' r j else 0) (σ r) := by
  by_cases hir : i = r
  · subst hir
    have hite : (if i = i then H' i j else 0) = H' i j := ite_eq_left rfl
    have hfn : (fun s : ℝ ↦ reparametrizeH (Function.update σ i s) H' i j) =
        fun s : ℝ ↦ s * H' i j := by
      funext s
      simp [reparametrizeH_apply]
    rw [hite, hfn]
    simpa using (hasDerivAt_id (σ i)).mul_const (H' i j)
  · have hite : (if i = r then H' r j else 0) = 0 := ite_eq_right hir
    have hfn : (fun s : ℝ ↦ reparametrizeH (Function.update σ r s) H' i j) =
        fun _ : ℝ ↦ σ i * H' i j := by
      funext s
      simp [reparametrizeH_apply, Function.update_of_ne hir]
    rw [hite, hfn]
    exact hasDerivAt_const (σ r) (σ i * H' i j)

/-- **Second equality of the entrywise partial derivative display (lines 467–468)**:
When $\sigma_r \ne 0$ and $\mathbf{H} = \mathrm{diag}(\sigma)\mathbf{H}'$,
$$\begin{cases} \mathbf{H}'_{r,j} & i = r \\ 0 & \text{otherwise} \end{cases}
  = \begin{cases} \sigma_r^{-1} \mathbf{H}_{r,j} & i = r \\ 0 & \text{otherwise}. \end{cases}$$ -/
theorem if_eq_reparametrizeH_entry_eq_inv_mul {σ : Fin m → ℝ} {r : Fin m} (hσr : σ r ≠ 0)
    (H' : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (if i = r then H' r j else 0) =
      (if i = r then (σ r)⁻¹ * reparametrizeH σ H' r j else 0) := by
  by_cases hir : i = r
  · subst hir
    simp [reparametrizeH_apply, ← mul_assoc, inv_mul_cancel₀ hσr]
  · simp [hir]

/-- Combined `HasDerivAt` statement for the second equality of lines 466–469:
$$\frac{\partial \mathbf{H}_{i,j}}{\partial \sigma_r}
  = \begin{cases} \sigma_r^{-1} \mathbf{H}_{r,j} & i = r \\ 0 & \text{otherwise}. \end{cases}$$ -/
theorem hasDerivAt_reparametrizeH_entry_eq_inv_mul {σ : Fin m → ℝ} {r : Fin m} (hσr : σ r ≠ 0)
    (H' : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    HasDerivAt (fun s : ℝ ↦ reparametrizeH (Function.update σ r s) H' i j)
      (if i = r then (σ r)⁻¹ * reparametrizeH σ H' r j else 0) (σ r) := by
  rw [← if_eq_reparametrizeH_entry_eq_inv_mul hσr H' i j]
  exact hasDerivAt_reparametrizeH_entry σ H' r i j

end EntrywiseDerivatives

/-! ### 3. SVD singular-value perturbation $\partial d_\ell / \partial \mathbf{H}_{i,j}$ -/

section SingularValuePerturbation

variable {m n : ℕ}

/-- The SVD bilinear projection
`svdBilinear U V l l' M = (Uᵀ * M * V) l l' = ∑ i, ∑ j, U i l * M i j * V j l'`
associated with left and right orthogonal matrices `U` and `V` and singular index pair
`(l, l')` (lines 472–478). -/
def svdBilinear (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (l : Fin m) (l' : Fin n) (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, U i l * M i j * V j l'

theorem svdBilinear_eq_mul_apply (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (l : Fin m) (l' : Fin n) (M : Matrix (Fin m) (Fin n) ℝ) :
    svdBilinear U V l l' M = (Uᵀ * M * V) l l' := by
  simp only [svdBilinear, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- For an SVD factorization $\mathbf{H} = \mathbf{U}\mathbf{D}\mathbf{V}^T$ with orthogonal
matrices $\mathbf{U} \in O(m)$ and $\mathbf{V} \in O(n)$ (lines 472–475), `svdBilinear` recovers the
singular-value entry $D_{\ell, \ell'}$. -/
theorem svdBilinear_eq_of_svd {U : Matrix.orthogonalGroup (Fin m) ℝ}
    {V : Matrix.orthogonalGroup (Fin n) ℝ} {H D : Matrix (Fin m) (Fin n) ℝ}
    (hSVD : H = U.1 * D * V.1ᵀ) (l : Fin m) (l' : Fin n) :
    svdBilinear U.1 V.1 l l' H = D l l' := by
  have hU : U.1ᵀ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem U.2
  have hV : V.1ᵀ * V.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem V.2
  rw [svdBilinear_eq_mul_apply, hSVD]
  have hassoc : U.1ᵀ * (U.1 * D * V.1ᵀ) * V.1 = (U.1ᵀ * U.1) * D * (V.1ᵀ * V.1) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hU, hV, Matrix.one_mul, Matrix.mul_one]

/-- Partial derivative of `svdBilinear U V l l'` with respect to a single matrix entry
$\mathbf{H}_{i,j}$ (lines 475–478):
$$\left.\frac{d}{dt} (\mathbf{U}^T (\mathbf{H} + t E_{i,j}) \mathbf{V})_{\ell, \ell'}\right|_{t=0}
  = \mathbf{U}_{i,\ell} \mathbf{V}_{j,\ell'}.$$ -/
theorem hasDerivAt_svdBilinear_entry (U : Matrix (Fin m) (Fin m) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (l i : Fin m) (l' j : Fin n) :
    HasDerivAt (fun t : ℝ ↦ svdBilinear U V l l' (H + t • Matrix.single i j (1 : ℝ)))
      (U i l * V j l') 0 := by
  have hlin : (fun t : ℝ ↦ svdBilinear U V l l' (H + t • Matrix.single i j (1 : ℝ))) =
      fun t : ℝ ↦ svdBilinear U V l l' H + t * (U i l * V j l') := by
    funext t
    simp only [svdBilinear, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hsplit :
        (∑ a : Fin m, ∑ b : Fin n, U a l * (H a b + t * Matrix.single i j (1 : ℝ) a b) * V b l') =
          (∑ a : Fin m, ∑ b : Fin n, U a l * H a b * V b l') +
            ∑ a : Fin m, ∑ b : Fin n,
              U a l * (t * Matrix.single i j (1 : ℝ) a b) * V b l' := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hsplit]
    congr 1
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [mul_assoc, mul_left_comm]
      · intro b _ hbj
        simp [hbj.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro a _ hai
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [hai.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hlin]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (U i l * V j l')).const_add
    (svdBilinear U V l l' H)

/-- Differentiating the unit-norm identity $\sum_i u_i(t)^2 = 1$ at $t_0$ gives orthogonality
$\sum_i u_i(t_0) u'_i = 0$ between a unit vector curve and its derivative. -/
theorem sum_mul_deriv_eq_zero_of_sum_sq_eq_one {d : ℕ} {u : ℝ → Fin d → ℝ} {u' : Fin d → ℝ}
    {t₀ : ℝ} (hu_deriv : ∀ i : Fin d, HasDerivAt (fun t ↦ u t i) (u' i) t₀)
    (hu_unit : ∀ t : ℝ, ∑ i : Fin d, (u t i) ^ 2 = 1) :
    ∑ i : Fin d, u t₀ i * u' i = 0 := by
  have hsum : HasDerivAt (fun t ↦ ∑ i : Fin d, u t i * u t i)
      (∑ i : Fin d, (u' i * u t₀ i + u t₀ i * u' i)) t₀ :=
    HasDerivAt.fun_sum fun i _ ↦ (hu_deriv i).mul (hu_deriv i)
  have hconst : HasDerivAt (fun t ↦ ∑ i : Fin d, u t i * u t i) 0 t₀ := by
    have heq : (fun t ↦ ∑ i : Fin d, u t i * u t i) = fun _ ↦ (1 : ℝ) := by
      funext t
      simpa [sq] using hu_unit t
    rw [heq]
    exact hasDerivAt_const t₀ 1
  have hzero : ∑ i : Fin d, (u' i * u t₀ i + u t₀ i * u' i) = 0 :=
    hsum.unique hconst
  have htwo : ∑ i : Fin d, (u' i * u t₀ i + u t₀ i * u' i) =
      2 * ∑ i : Fin d, u t₀ i * u' i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- **First-order Hellmann–Feynman singular-value perturbation theorem (lines 472–478).**
Let $t \mapsto H(t) \in \mathrm{Matrix}(\mathrm{Fin}\ m)(\mathrm{Fin}\ n)\ \mathbb{R}$ be a
differentiable matrix curve with derivative $H'_{i,j}$ at $t_0$, and let $u(t) \in \mathbb{R}^m$
and $v(t) \in \mathbb{R}^n$ be differentiable unit-norm singular vector curves
($\sum_i u_i(t)^2 = 1$, $\sum_j v_j(t)^2 = 1$) such that at $t = t_0$, $(u(t_0), v(t_0))$ is a
singular vector pair of $H(t_0)$ with singular value $d_0$:
$H(t_0) v(t_0) = d_0 u(t_0)$ and $u(t_0)^T H(t_0) = d_0 v(t_0)^T$.
Then the singular value curve $d(t) = u(t)^T H(t) v(t) = \sum_{i,j} u_i(t) H_{i,j}(t) v_j(t)$ is
differentiable at $t_0$ with derivative
$$d'(t_0) = \sum_{i=1}^m \sum_{j=1}^n u_i(t_0) v_j(t_0) H'_{i,j}$$
(the derivatives $u'$ and $v'$ of the singular vectors cancel identically). -/
theorem hasDerivAt_singularValue_of_svdCurve
    {H : ℝ → Matrix (Fin m) (Fin n) ℝ} {H' : Matrix (Fin m) (Fin n) ℝ}
    {u : ℝ → Fin m → ℝ} {u' : Fin m → ℝ}
    {v : ℝ → Fin n → ℝ} {v' : Fin n → ℝ}
    {d₀ t₀ : ℝ}
    (hH : ∀ i j, HasDerivAt (fun t ↦ H t i j) (H' i j) t₀)
    (hu : ∀ i, HasDerivAt (fun t ↦ u t i) (u' i) t₀)
    (hv : ∀ j, HasDerivAt (fun t ↦ v t j) (v' j) t₀)
    (hu_unit : ∀ t, ∑ i : Fin m, (u t i) ^ 2 = 1)
    (hv_unit : ∀ t, ∑ j : Fin n, (v t j) ^ 2 = 1)
    (hHv : H t₀ *ᵥ v t₀ = d₀ • u t₀)
    (huH : u t₀ ᵥ* H t₀ = d₀ • v t₀) :
    HasDerivAt (fun t ↦ ∑ i : Fin m, ∑ j : Fin n, u t i * H t i j * v t j)
      (∑ i : Fin m, ∑ j : Fin n, u t₀ i * v t₀ j * H' i j) t₀ := by
  have hu_orth : ∑ i : Fin m, u t₀ i * u' i = 0 :=
    sum_mul_deriv_eq_zero_of_sum_sq_eq_one hu hu_unit
  have hv_orth : ∑ j : Fin n, v t₀ j * v' j = 0 :=
    sum_mul_deriv_eq_zero_of_sum_sq_eq_one hv hv_unit
  have hprod : HasDerivAt (fun t ↦ ∑ i : Fin m, ∑ j : Fin n, u t i * H t i j * v t j)
      (∑ i : Fin m, ∑ j : Fin n,
        ((u' i * H t₀ i j + u t₀ i * H' i j) * v t₀ j + u t₀ i * H t₀ i j * v' j)) t₀ :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      ((hu i).mul (hH i j)).mul (hv j)
  suffices hsimp :
      (∑ i : Fin m, ∑ j : Fin n,
        ((u' i * H t₀ i j + u t₀ i * H' i j) * v t₀ j + u t₀ i * H t₀ i j * v' j)) =
      ∑ i : Fin m, ∑ j : Fin n, u t₀ i * v t₀ j * H' i j by
    rwa [hsimp] at hprod
  have hterm1 : (∑ i : Fin m, ∑ j : Fin n, u' i * H t₀ i j * v t₀ j) = 0 := by
    calc (∑ i : Fin m, ∑ j : Fin n, u' i * H t₀ i j * v t₀ j)
        = ∑ i : Fin m, u' i * (H t₀ *ᵥ v t₀) i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = d₀ * ∑ i : Fin m, u t₀ i * u' i := by
          rw [hHv, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
      _ = 0 := by rw [hu_orth, mul_zero]
  have hterm3 : (∑ i : Fin m, ∑ j : Fin n, u t₀ i * H t₀ i j * v' j) = 0 := by
    calc (∑ i : Fin m, ∑ j : Fin n, u t₀ i * H t₀ i j * v' j)
        = ∑ j : Fin n, (u t₀ ᵥ* H t₀) j * v' j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
      _ = d₀ * ∑ j : Fin n, v t₀ j * v' j := by
          rw [huH, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
      _ = 0 := by rw [hv_orth, mul_zero]
  have hsplit :
      (∑ i : Fin m, ∑ j : Fin n,
        ((u' i * H t₀ i j + u t₀ i * H' i j) * v t₀ j + u t₀ i * H t₀ i j * v' j)) =
      (∑ i : Fin m, ∑ j : Fin n, u' i * H t₀ i j * v t₀ j) +
      (∑ i : Fin m, ∑ j : Fin n, u t₀ i * v t₀ j * H' i j) +
      (∑ i : Fin m, ∑ j : Fin n, u t₀ i * H t₀ i j * v' j) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, hterm1, hterm3, zero_add, add_zero]

end SingularValuePerturbation

/-! ### 4. Chain rule and Monte Carlo sample-mean derivative (lines 479–488) -/

section ChainRuleAndSampleMean

variable {m n : ℕ}

/-- **Chain-rule algebraic expansion (first and second equalities of lines 480–483)**:
$$\sum_{i=1}^m \sum_{j=1}^n (\mathbf{U}_{i,\ell} \mathbf{V}_{j,\ell'})
    \frac{\partial \mathbf{H}_{i,j}}{\partial \sigma_r}
  = \sum_{j=1}^n \mathbf{U}_{r,\ell} \mathbf{V}_{j,\ell'} \mathbf{H}'_{r,j}.$$ -/
theorem sum_svdPartial_mul_reparametrizeHPartial (U : Matrix (Fin m) (Fin m) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (H' : Matrix (Fin m) (Fin n) ℝ)
    (r l : Fin m) (l' : Fin n) :
    (∑ i : Fin m, ∑ j : Fin n,
      (U i l * V j l') * (if i = r then H' r j else 0)) =
      ∑ j : Fin n, U r l * V j l' * H' r j := by
  rw [Finset.sum_eq_single r]
  · simp
  · intro i _ hir
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hir]
  · intro h; exact absurd (Finset.mem_univ r) h

/-- **Third equality of the chain-rule display (lines 482–484)**:
When $\sigma_r \ne 0$ and $\mathbf{H} = \mathrm{diag}(\sigma)\mathbf{H}'$,
$$\sum_{j=1}^n \mathbf{U}_{r,\ell} \mathbf{V}_{j,\ell'} \mathbf{H}'_{r,j}
  = \sigma_r^{-1} \mathbf{U}_{r,\ell} \sum_{j=1}^n \mathbf{H}_{r,j} \mathbf{V}_{j,\ell'}.$$ -/
theorem singularValue_spike_deriv_eq_inv_mul_sum {σ : Fin m → ℝ} {r : Fin m} (hσr : σ r ≠ 0)
    (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (H' : Matrix (Fin m) (Fin n) ℝ) (l : Fin m) (l' : Fin n) :
    (∑ j : Fin n, U r l * V j l' * H' r j) =
      (σ r)⁻¹ * U r l * ∑ j : Fin n, reparametrizeH σ H' r j * V j l' := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [reparametrizeH_apply]
  calc U r l * V j l' * H' r j
      = ((σ r)⁻¹ * σ r) * (U r l * V j l' * H' r j) := by
        rw [inv_mul_cancel₀ hσr, one_mul]
    _ = (σ r)⁻¹ * U r l * (σ r * H' r j * V j l') := by ring

/-- **Single-sample derivative $\partial d_\ell / \partial \sigma_r$ along an SVD curve
(lines 479–485).**
For a fixed base sample $\mathbf{H}'$, spike index $r \in \mathrm{Fin}\ m$ with $\sigma_r \ne 0$,
and differentiable unit-norm singular vector curves $u(s) = \mathbf{U}_{\cdot, \ell}(s)$ and
$v(s) = \mathbf{V}_{\cdot, \ell'}(s)$ of
$s \mapsto \mathrm{reparametrizeH}\ (\mathrm{update}\ \sigma\ r\ s)\ \mathbf{H}'$ at $s = \sigma_r$,
the singular value $d_\ell(s) = u(s)^T \mathbf{H}(\mathrm{update}\ \sigma\ r\ s) v(s)$ has
derivative with respect to $\sigma_r$ equal to both forms in lines 480–484:
$$\frac{\partial d_\ell}{\partial \sigma_r}
  = \sum_{j=1}^n \mathbf{U}_{r,\ell} \mathbf{V}_{j,\ell'} \mathbf{H}'_{r,j}
  = \sigma_r^{-1} \mathbf{U}_{r,\ell} \sum_{j=1}^n \mathbf{H}_{r,j} \mathbf{V}_{j,\ell'}.$$ -/
theorem hasDerivAt_singularValue_spike
    {σ : Fin m → ℝ} {r : Fin m} (hσr : σ r ≠ 0)
    (H' : Matrix (Fin m) (Fin n) ℝ)
    {u : ℝ → Fin m → ℝ} {u' : Fin m → ℝ}
    {v : ℝ → Fin n → ℝ} {v' : Fin n → ℝ}
    {d₀ : ℝ}
    (hu : ∀ i, HasDerivAt (fun s ↦ u s i) (u' i) (σ r))
    (hv : ∀ j, HasDerivAt (fun s ↦ v s j) (v' j) (σ r))
    (hu_unit : ∀ s, ∑ i : Fin m, (u s i) ^ 2 = 1)
    (hv_unit : ∀ s, ∑ j : Fin n, (v s j) ^ 2 = 1)
    (hHv : reparametrizeH σ H' *ᵥ v (σ r) = d₀ • u (σ r))
    (huH : u (σ r) ᵥ* reparametrizeH σ H' = d₀ • v (σ r)) :
    HasDerivAt
      (fun s ↦ ∑ i : Fin m, ∑ j : Fin n,
        u s i * reparametrizeH (Function.update σ r s) H' i j * v s j)
      ((σ r)⁻¹ * u (σ r) r * ∑ j : Fin n, reparametrizeH σ H' r j * v (σ r) j) (σ r) := by
  have hH_at : reparametrizeH (Function.update σ r (σ r)) H' = reparametrizeH σ H' := by
    rw [Function.update_eq_self]
  have hHv' : reparametrizeH (Function.update σ r (σ r)) H' *ᵥ v (σ r) = d₀ • u (σ r) := by
    rwa [hH_at]
  have huH' : u (σ r) ᵥ* reparametrizeH (Function.update σ r (σ r)) H' = d₀ • v (σ r) := by
    rwa [hH_at]
  have hcurve := hasDerivAt_singularValue_of_svdCurve
    (fun i j ↦ hasDerivAt_reparametrizeH_entry σ H' r i j)
    hu hv hu_unit hv_unit hHv' huH'
  have hsum :
      (∑ i : Fin m, ∑ j : Fin n,
        u (σ r) i * v (σ r) j * (if i = r then H' r j else 0)) =
      (σ r)⁻¹ * u (σ r) r * ∑ j : Fin n, reparametrizeH σ H' r j * v (σ r) j := by
    rw [Finset.sum_eq_single r]
    · simp only [ite_true, Finset.mul_sum, reparametrizeH_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc u (σ r) r * v (σ r) j * H' r j
          = ((σ r)⁻¹ * σ r) * (u (σ r) r * v (σ r) j * H' r j) := by
            rw [inv_mul_cancel₀ hσr, one_mul]
        _ = (σ r)⁻¹ * u (σ r) r * (σ r * H' r j * v (σ r) j) := by ring
    · intro i _ hir
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hir]
    · intro h; exact absurd (Finset.mem_univ r) h
  rwa [hsum] at hcurve

/-- **Monte Carlo sample-mean derivative (lines 485–488)**:
"This gives the derivative of a single sample. To extend this to an estimate of the derivative of
the expected value, we can simply take the mean over a large sample of $\mathbf{H}$ matrices."
For a finite sample of $S$ curves $d^{(1)}, \dots, d^{(S)}$ with single-sample derivatives
$g^{(1)}, \dots, g^{(S)}$ at $\sigma_r$, the sample mean $\frac{1}{S} \sum_{s=1}^S d^{(s)}$ has
derivative $\frac{1}{S} \sum_{s=1}^S g^{(s)}$ at $\sigma_r$. -/
theorem hasDerivAt_sampleMean_singularValue_spike {S : ℕ}
    {d : Fin S → ℝ → ℝ} {g : Fin S → ℝ} {σr : ℝ}
    (hd : ∀ s : Fin S, HasDerivAt (d s) (g s) σr) :
    HasDerivAt (fun x : ℝ ↦ (S : ℝ)⁻¹ * ∑ s : Fin S, d s x)
      ((S : ℝ)⁻¹ * ∑ s : Fin S, g s) σr :=
  (HasDerivAt.fun_sum fun s _ ↦ hd s).const_mul (S : ℝ)⁻¹

end ChainRuleAndSampleMean

end Papers.arxiv_2410_05280
