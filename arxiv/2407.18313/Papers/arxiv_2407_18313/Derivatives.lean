module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan de Leeuw, "Majorizing Stress Formula
   Two", arXiv:2407.18313, https://arxiv.org/abs/2407.18313. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2407.18313/README.md.
-/

public import Papers.arxiv_2407_18313.Majorization
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Fréchet Derivatives, Matrix Gradients, and Stationary-Point Equivalence

Formalization of Section 5 (`\label{derivatives}`, `stress2.tex`, lines 528–565) of
`arXiv:2407.18313v1`:
* Open regular configuration locus `IsOpenRegularMDS W X` where `\eta_2^2(X) > 0` and
  `d_{ij}(X) > 0` for all `i > j` with `w_{ij} > 0`.
* Matrix gradients `HasFrobeniusGrad f X G` representing the Fréchet derivative `fderiv ℝ` on the
  coordinate space `Fin n → Fin p → ℝ` via the Frobenius inner product
  `\langle G, H \rangle_F = \mathrm{tr}(G^T H)`.
* Pairwise distance derivatives `\mathcal{D} d_{ij}(X) = d_{ij}(X)^{-1} A_{ij} X`
  (`\eqref{eq:dderiv}`, `(27)`).
* Raw stress gradient `\mathcal{D}\sigma_R(X) = 2(V - B(X)) X` (`(26a)`, `(28a)`).
* Repaired denominator gradient `\mathcal{D}\eta_2^2(X) = 2(V - M(X)) X` (`(26b)`, `(28b)`).
* Stress-two gradient `\mathcal{D}\sigma_2(X) = \frac{2}{\eta_2^2(X)}(U(X) X - B(X) X)`
  (`\eqref{eq:s2deriv}`, `(25)`).
* Stationary-point and fixed-point characterization (`\eqref{eq:stationary}`, `(29)`, and the
  Section 5 theorem): `X` is a fixed point of `smacof2Step W Delta` if and only if
  `\mathcal{D}\sigma_2(X) = 0`, under column centering `\sum_i X_{is} = 0` and the kernel
  condition `\ker(U(X)) = \mathrm{span}\{\mathbf{1}\}` (which holds automatically whenever
  `\sigma_2(X) < 1` and the weight graph `W` is connected).

## Main declarations

* `IsOpenRegularMDS`, `isOpen_isOpenRegularMDS`: open regular domain for differentiability.
* `HasFrobeniusGrad`, `hasFrobeniusGrad_eq_zero_iff`: Fréchet derivative via Frobenius trace.
* `hasFrobeniusGrad_pairDist_sq`, `hasFrobeniusGrad_pairDist`: Equation `(27)`.
* `hasFrobeniusGrad_rawStress`, `hasFrobeniusGrad_eta2Sq`: Equations `(26a)`–`(26b)` and
  `(28a)`–`(28b)`.
* `hasFrobeniusGrad_sigma2`, `fderiv_sigma2_eq_zero_iff`: Equation `(25)`.
* `smacof2Step_eq_self_implies_fderiv_zero`, `fderiv_sigma2_eq_zero_iff_smacof2Step_eq_self`,
  `ker_matU_eq_const_of_connected`: Equation `(29)` and Section 5 Theorem.

## Source correspondence

* Equation `(25)` (`\label{eq:s2deriv}`): `hasFrobeniusGrad_sigma2`, `fderiv_sigma2_eq_zero_iff`.
* Equations `(26a)`–`(26b)`: `hasFrobeniusGrad_rawStress`, `hasFrobeniusGrad_eta2Sq`.
* Equation `(27)` (`\label{eq:dderiv}`): `hasFrobeniusGrad_pairDist`.
* Equations `(28a)`–`(28b)`: `hasFrobeniusGrad_rawStress`, `hasFrobeniusGrad_eta2Sq`.
* Equation `(29)` (`\label{eq:stationary}`) and Section 5 Theorem (`stress2.tex`, lines 556–565):
  `smacof2Step_eq_self_implies_fderiv_zero`, `fderiv_sigma2_eq_zero_iff_smacof2Step_eq_self`,
  `ker_matU_eq_const_of_connected`.
-/

@[expose] public section

namespace Papers.arxiv_2407_18313

open Matrix Finset Filter Topology

/-! ### 1. Open Regular Locus and Frobenius Matrix Gradients -/

/-- Open regular configuration locus where `\eta_2^2(X) > 0` and every positive-weight pair
`i > j` has strictly positive Euclidean distance `d_{ij}(X) > 0`. -/
def IsOpenRegularMDS {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  0 < eta2Sq W X ∧ ∀ i j : Fin n, j < i → 0 < W i j → 0 < pairDist i j X

private lemma continuous_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ k ∈ s, Continuous (f k)) :
    Continuous (fun x ↦ ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : α ↦ (0 : ℝ)))
  | insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (mem_insert_self a s)
    have h2 : Continuous (fun x ↦ ∑ k ∈ s, f k x) :=
      ih fun k hk ↦ hf k (mem_insert_of_mem hk)
    convert h1.add h2 using 1
    ext x
    exact Finset.sum_insert ha

private lemma continuous_pairDist {n p : ℕ} (i j : Fin n) :
    Continuous (fun X : Matrix (Fin n) (Fin p) ℝ ↦ pairDist i j X) := by
  simp only [pairDist_def]
  refine Continuous.sqrt (continuous_sum_real univ fun s _ ↦ ?_)
  have hi : Continuous (fun X : Matrix (Fin n) (Fin p) ℝ ↦ X i s) :=
    (continuous_apply s).comp (continuous_apply i)
  have hj : Continuous (fun X : Matrix (Fin n) (Fin p) ℝ ↦ X j s) :=
    (continuous_apply s).comp (continuous_apply j)
  exact (hi.sub hj).pow 2

private lemma continuous_dbar {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun X : Matrix (Fin n) (Fin p) ℝ ↦ dbar W X) := by
  simp only [dbar_def]
  refine continuous_sum_real univ fun i _ ↦ continuous_sum_real _ fun j _ ↦ ?_
  exact continuous_const.mul (continuous_pairDist i j)

private lemma continuous_eta2Sq {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun X : Matrix (Fin n) (Fin p) ℝ ↦ eta2Sq W X) := by
  simp only [eta2Sq_def]
  refine continuous_sum_real univ fun i _ ↦ continuous_sum_real _ fun j _ ↦ ?_
  exact continuous_const.mul (((continuous_pairDist i j).sub (continuous_dbar W)).pow 2)

/-- The regular domain `{X | IsOpenRegularMDS W X}` is an open set in `Matrix (Fin n) (Fin p) ℝ`. -/
theorem isOpen_isOpenRegularMDS {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    IsOpen {X : Matrix (Fin n) (Fin p) ℝ | IsOpenRegularMDS W X} := by
  let S : Finset (Fin n × Fin n) :=
    (univ ×ˢ univ).filter fun q : Fin n × Fin n ↦ q.2 < q.1 ∧ 0 < W q.1 q.2
  have heq : {X : Matrix (Fin n) (Fin p) ℝ | IsOpenRegularMDS W X} =
      {X : Matrix (Fin n) (Fin p) ℝ | 0 < eta2Sq W X} ∩
        ⋂ q ∈ S, {X : Matrix (Fin n) (Fin p) ℝ | 0 < pairDist q.1 q.2 X} := by
    ext X
    simp [IsOpenRegularMDS, S]
  rw [heq]
  have hc0 : Continuous (fun _ : Matrix (Fin n) (Fin p) ℝ ↦ (0 : ℝ)) := continuous_const
  exact IsOpen.inter (isOpen_lt hc0 (continuous_eta2Sq W))
    (isOpen_biInter_finset fun q _ ↦ isOpen_lt hc0 (continuous_pairDist q.1 q.2))

/-- `HasFrobeniusGrad f X G` asserts that `f : Matrix (Fin n) (Fin p) ℝ → ℝ` is Fréchet
differentiable at `X` (viewed on the Euclidean coordinate space `Fin n → Fin p → ℝ`) with matrix
gradient `G`, i.e., `fderiv ℝ (fun Y ↦ f (Matrix.of Y)) (Matrix.of.symm X) (Matrix.of.symm H)
= \mathrm{tr}(G^T H)` for every direction `H`. -/
def HasFrobeniusGrad {n p : ℕ} (f : Matrix (Fin n) (Fin p) ℝ → ℝ)
    (X G : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  DifferentiableAt ℝ (fun Y : Fin n → Fin p → ℝ ↦ f (Matrix.of Y)) (Matrix.of.symm X) ∧
    ∀ H : Matrix (Fin n) (Fin p) ℝ,
      fderiv ℝ (fun Y : Fin n → Fin p → ℝ ↦ f (Matrix.of Y)) (Matrix.of.symm X)
        (Matrix.of.symm H) = (Gᵀ * H).trace

private lemma trace_transpose_mul_self_eq_zero_iff {n p : ℕ} (G : Matrix (Fin n) (Fin p) ℝ) :
    (Gᵀ * G).trace = 0 ↔ G = 0 := by
  have htr : (Gᵀ * G).trace = ∑ s : Fin p, ∑ i : Fin n, G i s ^ 2 := by
    simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]
  rw [htr, sum_eq_zero_iff_of_nonneg (fun s _ ↦ sum_nonneg fun i _ ↦ sq_nonneg _)]
  constructor
  · intro h
    ext i s
    have hs := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (G i s))).mp
      (h s (mem_univ s)) i (mem_univ i)
    exact sq_eq_zero_iff.mp hs
  · rintro rfl s _
    simp

/-- Vanishing of the Fréchet derivative at `X` is equivalent to vanishing of the Frobenius matrix
gradient `G = 0`. -/
theorem hasFrobeniusGrad_eq_zero_iff {n p : ℕ} {f : Matrix (Fin n) (Fin p) ℝ → ℝ}
    {X G : Matrix (Fin n) (Fin p) ℝ} (hf : HasFrobeniusGrad f X G) :
    fderiv ℝ (fun Y : Fin n → Fin p → ℝ ↦ f (Matrix.of Y)) (Matrix.of.symm X) = 0 ↔ G = 0 := by
  constructor
  · intro h0
    have htr : (Gᵀ * G).trace = 0 := by
      rw [← hf.2 G, h0, zero_apply]
    exact (trace_transpose_mul_self_eq_zero_iff G).mp htr
  · rintro rfl
    ext H
    have hH : H = Matrix.of.symm (Matrix.of H) := rfl
    rw [hH, hf.2 (Matrix.of H), transpose_zero, Matrix.zero_mul, trace_zero, zero_apply]

private lemma hasFrobeniusGrad_add {n p : ℕ} {f g : Matrix (Fin n) (Fin p) ℝ → ℝ}
    {X Gf Gg : Matrix (Fin n) (Fin p) ℝ}
    (hf : HasFrobeniusGrad f X Gf) (hg : HasFrobeniusGrad g X Gg) :
    HasFrobeniusGrad (fun Y ↦ f Y + g Y) X (Gf + Gg) := by
  refine ⟨hf.1.add hg.1, fun H ↦ ?_⟩
  dsimp only
  rw [fderiv_fun_add hf.1 hg.1, add_apply, hf.2 H, hg.2 H,
    transpose_add, Matrix.add_mul, trace_add]

private lemma hasFrobeniusGrad_sub {n p : ℕ} {f g : Matrix (Fin n) (Fin p) ℝ → ℝ}
    {X Gf Gg : Matrix (Fin n) (Fin p) ℝ}
    (hf : HasFrobeniusGrad f X Gf) (hg : HasFrobeniusGrad g X Gg) :
    HasFrobeniusGrad (fun Y ↦ f Y - g Y) X (Gf - Gg) := by
  refine ⟨hf.1.sub hg.1, fun H ↦ ?_⟩
  dsimp only
  rw [fderiv_fun_sub hf.1 hg.1, sub_apply, hf.2 H, hg.2 H,
    transpose_sub, Matrix.sub_mul, trace_sub]

private lemma hasFrobeniusGrad_const_mul {n p : ℕ} (c : ℝ) {f : Matrix (Fin n) (Fin p) ℝ → ℝ}
    {X G : Matrix (Fin n) (Fin p) ℝ} (hf : HasFrobeniusGrad f X G) :
    HasFrobeniusGrad (fun Y ↦ c * f Y) X (c • G) := by
  refine ⟨hf.1.const_mul c, fun H ↦ ?_⟩
  dsimp only
  rw [fderiv_const_mul hf.1 c, smul_apply, smul_eq_mul, hf.2 H,
    transpose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]

private lemma hasFrobeniusGrad_sum {n p : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → Matrix (Fin n) (Fin p) ℝ → ℝ} {X : Matrix (Fin n) (Fin p) ℝ}
    {G : ι → Matrix (Fin n) (Fin p) ℝ}
    (hf : ∀ k ∈ s, HasFrobeniusGrad (f k) X (G k)) :
    HasFrobeniusGrad (fun Y ↦ ∑ k ∈ s, f k Y) X (∑ k ∈ s, G k) := by
  refine ⟨DifferentiableAt.fun_sum fun k hk ↦ (hf k hk).1, fun H ↦ ?_⟩
  rw [fderiv_fun_sum (fun k hk ↦ (hf k hk).1), sum_apply]
  simp only [transpose_sum, Matrix.sum_mul, trace_sum]
  exact sum_congr rfl fun k hk ↦ (hf k hk).2 H

private lemma hasFrobeniusGrad_sq {n p : ℕ} {f : Matrix (Fin n) (Fin p) ℝ → ℝ}
    {X G : Matrix (Fin n) (Fin p) ℝ} (hf : HasFrobeniusGrad f X G) :
    HasFrobeniusGrad (fun Y ↦ f Y ^ 2) X ((2 * f X) • G) := by
  have hhd : HasFDerivAt (fun Y : Fin n → Fin p → ℝ ↦ f (Matrix.of Y) ^ 2)
      ((2 * f X) • fderiv ℝ (fun Y : Fin n → Fin p → ℝ ↦ f (Matrix.of Y)) (Matrix.of.symm X))
      (Matrix.of.symm X) := by
    convert hf.1.hasFDerivAt.pow 2 using 1
    congr 1
    norm_num
    rfl
  refine ⟨hhd.differentiableAt, fun H ↦ ?_⟩
  rw [hhd.fderiv, smul_apply, smul_eq_mul, hf.2 H,
    transpose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]

private lemma hasFrobeniusGrad_div {n p : ℕ} {f g : Matrix (Fin n) (Fin p) ℝ → ℝ}
    {X Gf Gg : Matrix (Fin n) (Fin p) ℝ}
    (hf : HasFrobeniusGrad f X Gf) (hg : HasFrobeniusGrad g X Gg) (hgX : g X ≠ 0) :
    HasFrobeniusGrad (fun Y ↦ f Y / g Y) X ((g X)⁻¹ • (Gf - (f X / g X) • Gg)) := by
  let ginv : (Fin n → Fin p → ℝ) → ℝ := fun Y ↦ (g (Matrix.of Y))⁻¹
  have heq : (fun Y : Fin n → Fin p → ℝ ↦ f (Matrix.of Y) / g (Matrix.of Y)) =
      (fun Y : Fin n → Fin p → ℝ ↦ f (Matrix.of Y)) * ginv :=
    funext fun Y ↦ div_eq_mul_inv _ _
  have hinv : HasFDerivAt ginv
      ((-ContinuousLinearMap.mulLeftRight ℝ ℝ (g X)⁻¹ (g X)⁻¹).comp
        (fderiv ℝ (fun Y : Fin n → Fin p → ℝ ↦ g (Matrix.of Y)) (Matrix.of.symm X)))
      (Matrix.of.symm X) :=
    (hasFDerivAt_inv' hgX).comp (Matrix.of.symm X) hg.1.hasFDerivAt
  have hhd := hf.1.hasFDerivAt.mul hinv
  rw [← heq] at hhd
  refine ⟨hhd.differentiableAt, fun H ↦ ?_⟩
  rw [hhd.fderiv, add_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply,
    smul_eq_mul, smul_eq_mul, hf.2 H, hg.2 H, transpose_smul, transpose_sub, transpose_smul,
    Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, trace_smul, trace_sub, trace_smul,
    smul_eq_mul, smul_eq_mul]
  dsimp only [ginv]
  simp only [Equiv.apply_symm_apply]
  field_simp [hgX]
  ring

/-! ### 2. Pairwise Distance Gradient (Equation `(27)`) -/

private noncomputable def coordCLM {n p : ℕ} (i : Fin n) (s : Fin p) :
    (Fin n → Fin p → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) s).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin p → ℝ) i)

private lemma coordCLM_apply {n p : ℕ} (i : Fin n) (s : Fin p) (H : Fin n → Fin p → ℝ) :
    coordCLM i s H = H i s := rfl

private lemma hasFDerivAt_coord {n p : ℕ} (i : Fin n) (s : Fin p)
    (X : Fin n → Fin p → ℝ) :
    HasFDerivAt (fun Y : Fin n → Fin p → ℝ ↦ Y i s) (coordCLM i s) X :=
  (coordCLM i s).hasFDerivAt

private lemma hasFDerivAt_pairDist_sq {n p : ℕ} (i j : Fin n)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    HasFDerivAt (fun Y : Fin n → Fin p → ℝ ↦ pairDist i j (Matrix.of Y) ^ 2)
      (∑ s : Fin p, (2 * (X i s - X j s)) • (coordCLM i s - coordCLM j s))
      (Matrix.of.symm X) := by
  have heq : (fun Y : Fin n → Fin p → ℝ ↦ pairDist i j (Matrix.of Y) ^ 2) =
      fun Y ↦ ∑ s : Fin p, (Y i s - Y j s) ^ 2 := funext fun Y ↦ pairDist_sq i j (Matrix.of Y)
  rw [heq]
  refine HasFDerivAt.fun_sum fun s _ ↦ ?_
  have hdiff : HasFDerivAt (fun Y : Fin n → Fin p → ℝ ↦ Y i s - Y j s)
      (coordCLM i s - coordCLM j s) (Matrix.of.symm X) :=
    (hasFDerivAt_coord i s _).sub (hasFDerivAt_coord j s _)
  convert hdiff.pow 2 using 1
  congr 1
  norm_num

/-- Gradient of squared pairwise distance: `\mathcal{D} d_{ij}^2(X) = 2 A_{ij} X`. -/
theorem hasFrobeniusGrad_pairDist_sq {n p : ℕ} (i j : Fin n)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    HasFrobeniusGrad (fun Y ↦ pairDist i j Y ^ 2) X ((2 : ℝ) • (basisLaplacian i j * X)) := by
  have hhd := hasFDerivAt_pairDist_sq i j X
  refine ⟨hhd.differentiableAt, fun H ↦ ?_⟩
  rw [hhd.fderiv, sum_apply]
  simp only [smul_apply, sub_apply, smul_eq_mul, coordCLM_apply]
  have htr : (((2 : ℝ) • (basisLaplacian i j * X))ᵀ * H).trace =
      2 * (Xᵀ * basisLaplacian i j * H).trace := by
    rw [transpose_smul, transpose_mul, transpose_basisLaplacian, Matrix.smul_mul, trace_smul,
      smul_eq_mul]
  rw [htr, trace_transpose_mul_basisLaplacian_mul, mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  change 2 * (X i s - X j s) * (H i s - H j s) = 2 * ((X i s - X j s) * (H i s - H j s))
  ring

/-- Wherever `d_{ij}(X) > 0`, the Euclidean pairwise distance has Frobenius matrix gradient
`\mathcal{D} d_{ij}(X) = \frac{1}{d_{ij}(X)} A_{ij} X`. -/
theorem hasFrobeniusGrad_pairDist {n p : ℕ} (i j : Fin n)
    {X : Matrix (Fin n) (Fin p) ℝ} (hd : 0 < pairDist i j X) :
    HasFrobeniusGrad (fun Y ↦ pairDist i j Y) X
      ((pairDist i j X)⁻¹ • (basisLaplacian i j * X)) := by
  have heq : (fun Y : Fin n → Fin p → ℝ ↦ pairDist i j (Matrix.of Y)) =
      fun Y ↦ Real.sqrt (pairDist i j (Matrix.of Y) ^ 2) := funext fun Y ↦ by
    rw [Real.sqrt_sq (pairDist_nonneg i j (Matrix.of Y))]
  have hsq := hasFrobeniusGrad_pairDist_sq i j X
  have hhd : HasFDerivAt (fun Y : Fin n → Fin p → ℝ ↦ Real.sqrt (pairDist i j (Matrix.of Y) ^ 2))
      ((1 / (2 * Real.sqrt (pairDist i j X ^ 2))) •
        fderiv ℝ (fun Y : Fin n → Fin p → ℝ ↦ pairDist i j (Matrix.of Y) ^ 2)
          (Matrix.of.symm X)) (Matrix.of.symm X) :=
    HasFDerivAt.sqrt hsq.1.hasFDerivAt (pow_ne_zero 2 hd.ne')
  rw [← heq] at hhd
  refine ⟨hhd.differentiableAt, fun H ↦ ?_⟩
  rw [hhd.fderiv, smul_apply, smul_eq_mul, hsq.2 H,
    Real.sqrt_sq hd.le, transpose_smul, transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
    trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  field_simp [hd.ne']

/-! ### 3. Gradients of `\sigma_R`, `\eta_2^2`, and `\sigma_2` (Equations `(25)`, `(26)`, `(28)`) -/

/-- Whenever `d_{ij}(X) > 0` for all `i > j` with `w_{ij} > 0`, raw stress has Frobenius matrix
gradient `\mathcal{D}\sigma_R(X) = 2 (V - B(X)) X`. -/
theorem hasFrobeniusGrad_rawStress {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (Delta : Matrix (Fin n) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin p) ℝ}
    (hsupp : ∀ i j : Fin n, j < i → 0 < W i j → 0 < pairDist i j X) :
    HasFrobeniusGrad (rawStress W Delta) X ((2 : ℝ) • ((matV W - matB W Delta X) * X)) := by
  have heq : rawStress W Delta = fun Y : Matrix (Fin n) (Fin p) ℝ ↦
      ∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
        (W i j * Delta i j ^ 2 - 2 * W i j * Delta i j * pairDist i j Y +
          W i j * pairDist i j Y ^ 2) := by
    ext Y
    rw [rawStress_def]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq]
  have hterm : ∀ i : Fin n, ∀ j ∈ univ.filter (· < i),
      HasFrobeniusGrad
        (fun Y : Matrix (Fin n) (Fin p) ℝ ↦ W i j * Delta i j ^ 2 -
          2 * W i j * Delta i j * pairDist i j Y + W i j * pairDist i j Y ^ 2) X
        ((2 : ℝ) •
          ((W i j • basisLaplacian i j -
            (if 0 < pairDist i j X then W i j * (Delta i j / pairDist i j X) else 0) •
              basisLaplacian i j) * X)) := by
    intro i j hj
    have hji : j < i := (mem_filter.mp hj).2
    by_cases hw : 0 < W i j
    · have hd := hsupp i j hji hw
      have hsq := hasFrobeniusGrad_const_mul (W i j) (hasFrobeniusGrad_pairDist_sq i j X)
      have hd_grad := hasFrobeniusGrad_const_mul (2 * W i j * Delta i j)
        (hasFrobeniusGrad_pairDist i j hd)
      have hconst : HasFrobeniusGrad (fun _ : Matrix (Fin n) (Fin p) ℝ ↦ W i j * Delta i j ^ 2)
          X 0 := ⟨differentiableAt_const _, fun H ↦ by simp⟩
      have hcomb := hasFrobeniusGrad_add (hasFrobeniusGrad_sub hconst hd_grad) hsq
      have hG : (0 : Matrix (Fin n) (Fin p) ℝ) -
          (2 * W i j * Delta i j) • ((pairDist i j X)⁻¹ • (basisLaplacian i j * X)) +
          W i j • ((2 : ℝ) • (basisLaplacian i j * X)) =
          (2 : ℝ) • ((W i j • basisLaplacian i j -
            (if 0 < pairDist i j X then W i j * (Delta i j / pairDist i j X) else 0) •
              basisLaplacian i j) * X) := by
        simp only [hd, ite_true, Matrix.sub_mul, Matrix.smul_mul, smul_sub, smul_smul, zero_sub]
        have hc1 : -(2 * W i j * Delta i j * (pairDist i j X)⁻¹) + W i j * 2 =
            2 * W i j - 2 * (W i j * (Delta i j / pairDist i j X)) := by
          field_simp [hd.ne']
          ring
        rw [← neg_smul, ← add_smul, ← sub_smul, hc1]
      rwa [hG] at hcomb
    · have hw0 : W i j = 0 := le_antisymm (le_of_not_gt hw) (hW i j)
      have hf0 : (fun Y : Matrix (Fin n) (Fin p) ℝ ↦ W i j * Delta i j ^ 2 -
          2 * W i j * Delta i j * pairDist i j Y + W i j * pairDist i j Y ^ 2) = fun _ ↦ 0 := by
        ext Y
        simp [hw0]
      have hg0 : (2 : ℝ) • ((W i j • basisLaplacian i j -
          (if 0 < pairDist i j X then W i j * (Delta i j / pairDist i j X) else 0) •
            basisLaplacian i j) * X) = 0 := by
        simp [hw0]
      rw [hf0, hg0]
      exact ⟨differentiableAt_const _, fun H ↦ by simp⟩
  have hsum_grad := hasFrobeniusGrad_sum univ fun i _ ↦
    hasFrobeniusGrad_sum (univ.filter (· < i)) fun j hj ↦ hterm i j hj
  have hGsum : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
      (2 : ℝ) • ((W i j • basisLaplacian i j -
        (if 0 < pairDist i j X then W i j * (Delta i j / pairDist i j X) else 0) •
          basisLaplacian i j) * X)) =
      (2 : ℝ) • ((matV W - matB W Delta X) * X) := by
    simp only [matV_def, matB_def, ← smul_sum, ← Matrix.sum_mul, ← sum_sub_distrib]
  rwa [hGsum] at hsum_grad

/-- Gradient of the weighted mean distance `\overline{d}(X)`:
`\mathcal{D}\overline{d}(X) = \sum_{i > j, d_{ij}(X) > 0} \frac{w_{ij}}{d_{ij}(X)} A_{ij} X`. -/
theorem hasFrobeniusGrad_dbar {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) {X : Matrix (Fin n) (Fin p) ℝ}
    (hsupp : ∀ i j : Fin n, j < i → 0 < W i j → 0 < pairDist i j X) :
    HasFrobeniusGrad (dbar W) X
      (∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
        (if 0 < pairDist i j X then W i j / pairDist i j X else 0) •
          (basisLaplacian i j * X)) := by
  have hdbar_eq : dbar W =
      fun Y : Matrix (Fin n) (Fin p) ℝ ↦ ∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
        W i j * pairDist i j Y := funext fun Y ↦ dbar_def W Y
  rw [hdbar_eq]
  refine hasFrobeniusGrad_sum univ fun i _ ↦
    hasFrobeniusGrad_sum (univ.filter (· < i)) fun j hj ↦ ?_
  have hji : j < i := (mem_filter.mp hj).2
  by_cases hw : 0 < W i j
  · have hd := hsupp i j hji hw
    have hg := hasFrobeniusGrad_const_mul (W i j) (hasFrobeniusGrad_pairDist i j hd)
    have hG : W i j • ((pairDist i j X)⁻¹ • (basisLaplacian i j * X)) =
        (if 0 < pairDist i j X then W i j / pairDist i j X else 0) •
          (basisLaplacian i j * X) := by
      simp [hd, smul_smul, div_eq_mul_inv]
    rwa [hG] at hg
  · have hw0 : W i j = 0 := le_antisymm (le_of_not_gt hw) (hW i j)
    simp only [hw0, zero_mul, zero_div, ite_self, zero_smul]
    exact ⟨differentiableAt_const _, fun H ↦ by simp⟩

/-- Gradient of `\eta_1^2(X) = \mathrm{tr}(X^T V X)`:
`\mathcal{D}\eta_1^2(X) = 2 V X`. -/
theorem hasFrobeniusGrad_eta1Sq {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    HasFrobeniusGrad (eta1Sq W) X ((2 : ℝ) • (matV W * X)) := by
  have heta1_eq : eta1Sq W =
      fun Y : Matrix (Fin n) (Fin p) ℝ ↦ ∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
        W i j * pairDist i j Y ^ 2 := funext fun Y ↦ eta1Sq_def W Y
  rw [heta1_eq]
  have hsum_grad := hasFrobeniusGrad_sum univ fun i _ ↦
    hasFrobeniusGrad_sum (univ.filter (· < i)) fun j _ ↦
      hasFrobeniusGrad_const_mul (W i j) (hasFrobeniusGrad_pairDist_sq i j X)
  have hG : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
      W i j • ((2 : ℝ) • (basisLaplacian i j * X))) = (2 : ℝ) • (matV W * X) := by
    calc (∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
          W i j • ((2 : ℝ) • (basisLaplacian i j * X)))
        = (2 : ℝ) • ∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
            (W i j • basisLaplacian i j) * X := by
          rw [smul_sum]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [smul_sum]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.smul_mul, smul_smul, smul_smul, mul_comm (W i j)]
      _ = (2 : ℝ) • (matV W * X) := by
          simp only [matV_def, Matrix.sum_mul]
  rwa [hG] at hsum_grad

/-- Whenever `d_{ij}(X) > 0` for all `i > j` with `w_{ij} > 0` and weights sum to `1`, the
denominator `\eta_2^2` has Frobenius matrix gradient
`\mathcal{D}\eta_2^2(X) = \mathcal{D}\eta_1^2(X) - 2 \overline{d}(X) \mathcal{D}\overline{d}(X)
= 2 (V - M(X)) X`. -/
theorem hasFrobeniusGrad_eta2Sq {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (hsum : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j) = 1)
    {X : Matrix (Fin n) (Fin p) ℝ}
    (hsupp : ∀ i j : Fin n, j < i → 0 < W i j → 0 < pairDist i j X) :
    HasFrobeniusGrad (eta2Sq W) X ((2 : ℝ) • ((matV W - matM W X) * X)) := by
  have heq : eta2Sq W = fun Y : Matrix (Fin n) (Fin p) ℝ ↦ eta1Sq W Y - dbar W Y ^ 2 :=
    funext fun Y ↦ eta2Sq_eq_eta1Sq_sub_dbar_sq hsum Y
  rw [heq]
  have hcomb := hasFrobeniusGrad_sub (hasFrobeniusGrad_eta1Sq W X)
    (hasFrobeniusGrad_sq (hasFrobeniusGrad_dbar hW hsupp))
  have hG : (2 : ℝ) • (matV W * X) -
      (2 * dbar W X) •
        (∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
          (if 0 < pairDist i j X then W i j / pairDist i j X else 0) •
            (basisLaplacian i j * X)) =
      (2 : ℝ) • ((matV W - matM W X) * X) := by
    have hM_mul : matM W X * X =
        dbar W X • ∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
          (if 0 < pairDist i j X then W i j / pairDist i j X else 0) •
            (basisLaplacian i j * X) := by
      simp only [matM_def, Matrix.smul_mul, Matrix.sum_mul]
    rw [Matrix.sub_mul, smul_sub, hM_mul, smul_smul]
  rwa [hG] at hcomb

/-- On the open regular locus `IsOpenRegularMDS W X`, Kruskal's stress-two has Frobenius matrix
gradient `\mathcal{D}\sigma_2(X) = \frac{2}{\eta_2^2(X)} (U(X) X - B(X) X)`. -/
theorem hasFrobeniusGrad_sigma2 {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (hsum : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j) = 1)
    (Delta : Matrix (Fin n) (Fin n) ℝ) {X : Matrix (Fin n) (Fin p) ℝ}
    (hreg : IsOpenRegularMDS W X) :
    HasFrobeniusGrad (sigma2 W Delta) X
      ((2 / eta2Sq W X) • ((matU W Delta X - matB W Delta X) * X)) := by
  have heq : sigma2 W Delta = fun Y : Matrix (Fin n) (Fin p) ℝ ↦
      rawStress W Delta Y / eta2Sq W Y :=
    funext fun Y ↦ sigma2_def W Delta Y
  rw [heq]
  have hcomb := hasFrobeniusGrad_div (hasFrobeniusGrad_rawStress hW Delta hreg.2)
    (hasFrobeniusGrad_eta2Sq hW hsum hreg.2) hreg.1.ne'
  have hG : (eta2Sq W X)⁻¹ •
      ((2 : ℝ) • ((matV W - matB W Delta X) * X) -
        (rawStress W Delta X / eta2Sq W X) • ((2 : ℝ) • ((matV W - matM W X) * X))) =
      (2 / eta2Sq W X) • ((matU W Delta X - matB W Delta X) * X) := by
    rw [← sigma2_def]
    simp only [matU_def, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, smul_sub, smul_add,
      smul_smul]
    module
  rwa [hG] at hcomb

/-- On the open regular locus `IsOpenRegularMDS W X`, `\mathcal{D}\sigma_2(X) = 0` is equivalent
to `U(X) X = B(X) X`. -/
theorem fderiv_sigma2_eq_zero_iff {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (hsum : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j) = 1)
    (Delta : Matrix (Fin n) (Fin n) ℝ) {X : Matrix (Fin n) (Fin p) ℝ}
    (hreg : IsOpenRegularMDS W X) :
    fderiv ℝ (fun Y : Fin n → Fin p → ℝ ↦ sigma2 W Delta (Matrix.of Y)) (Matrix.of.symm X) = 0 ↔
      matU W Delta X * X = matB W Delta X * X := by
  rw [hasFrobeniusGrad_eq_zero_iff (hasFrobeniusGrad_sigma2 hW hsum Delta hreg)]
  have hc : 2 / eta2Sq W X ≠ 0 := div_ne_zero (by norm_num) hreg.1.ne'
  rw [smul_eq_zero, or_iff_right hc, Matrix.sub_mul, sub_eq_zero]

/-! ### 4. Stationary-Point and Fixed-Point Equivalence (Equation `(29)` & Section 5 Theorem) -/

/-- Any fixed point `X = U(X)^+ B(X) X` on the open regular locus `IsOpenRegularMDS W X`
satisfying the range condition `U(X) U(X)^+ (B(X) X) = B(X) X` (automatic whenever
`\sigma_2(X) < 1`) has vanishing Fréchet derivative `\mathcal{D}\sigma_2(X) = 0`. -/
theorem smacof2Step_eq_self_implies_fderiv_zero {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (hsum : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j) = 1)
    (Delta : Matrix (Fin n) (Fin n) ℝ) {X : Matrix (Fin n) (Fin p) ℝ}
    (hreg : IsOpenRegularMDS W X)
    (hrange : matU W Delta X * Matrix.pinv (matU W Delta X) * (matB W Delta X * X) =
      matB W Delta X * X)
    (hfix : smacof2Step W Delta X = X) :
    fderiv ℝ (fun Y : Fin n → Fin p → ℝ ↦ sigma2 W Delta (Matrix.of Y)) (Matrix.of.symm X) = 0 := by
  rw [fderiv_sigma2_eq_zero_iff hW hsum Delta hreg]
  calc matU W Delta X * X
      = matU W Delta X * smacof2Step W Delta X := by rw [hfix]
    _ = matU W Delta X * Matrix.pinv (matU W Delta X) * (matB W Delta X * X) := by
          rw [smacof2Step_def]
          simp only [Matrix.mul_assoc]
    _ = matB W Delta X * X := hrange

private lemma matU_mul_pinv_mul_matB_eq_of_ker_const {n p : ℕ}
    (W Delta : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (hker : ∀ x : Fin n → ℝ, matU W Delta X *ᵥ x = 0 → ∀ i j, x i = x j) :
    matU W Delta X * Matrix.pinv (matU W Delta X) * matB W Delta X = matB W Delta X := by
  let U := matU W Delta X
  let B := matB W Delta X
  let P : Matrix (Fin n) (Fin n) ℝ := 1 - U * Matrix.pinv U
  have hP_symm : Pᵀ = P := by
    have hUP_symm : (U * Matrix.pinv U)ᵀ = U * Matrix.pinv U := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv U).eq
    dsimp [P]
    rw [transpose_sub, transpose_one, hUP_symm]
  have hPU : P * U = 0 := by
    calc P * U = (1 - U * Matrix.pinv U) * U := rfl
      _ = 1 * U - (U * Matrix.pinv U) * U := Matrix.sub_mul 1 (U * Matrix.pinv U) U
      _ = U - U := by rw [Matrix.one_mul, mul_pinv_mul_self]
      _ = 0 := sub_self U
  have hUP : U * P = 0 := by
    calc U * P = Uᵀ * Pᵀ := by rw [transpose_matU, hP_symm]
      _ = (P * U)ᵀ := (transpose_mul P U).symm
      _ = 0 := by rw [hPU, transpose_zero]
  have hBP_zero : B * P = 0 := by
    ext i j
    have hcol : (B * P) *ᵥ (Pi.single j 1) = 0 := by
      have hUv : U *ᵥ (P *ᵥ Pi.single j 1) = 0 := by
        rw [Matrix.mulVec_mulVec, hUP, zero_mulVec]
      have hconst := hker (P *ᵥ Pi.single j 1) hUv
      have hvec : P *ᵥ Pi.single j 1 = fun _ ↦ (P *ᵥ Pi.single j 1) i :=
        funext fun k ↦ hconst k i
      rw [← Matrix.mulVec_mulVec, hvec]
      exact matB_mulVec_const W Delta X _
    simpa [mulVec_single] using congrFun hcol i
  have hPB_zero : P * B = 0 := by
    calc P * B = Pᵀ * Bᵀ := by rw [hP_symm, transpose_matB]
      _ = (B * P)ᵀ := (transpose_mul B P).symm
      _ = 0 := by rw [hBP_zero, transpose_zero]
  have hsub : B - (U * Matrix.pinv U) * B = 0 := by
    calc B - (U * Matrix.pinv U) * B = (1 - U * Matrix.pinv U) * B := by
          rw [Matrix.sub_mul, Matrix.one_mul]
      _ = P * B := rfl
      _ = 0 := hPB_zero
  exact (sub_eq_zero.mp hsub).symm

/-- Stationary-point and fixed-point equivalence: on the open regular locus
`IsOpenRegularMDS W X`, if `X` is column-centered (`\sum_i X_{is} = 0` for all `s`) and
`\ker(U(X)) = \mathrm{span}\{\mathbf{1}\}`, then `X` is a fixed point of the SMACOF-2 update
(`X = U(X)^+ B(X) X`) if and only if `\mathcal{D}\sigma_2(X) = 0`. -/
theorem fderiv_sigma2_eq_zero_iff_smacof2Step_eq_self {n p : ℕ} [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (hsum : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j) = 1)
    (Delta : Matrix (Fin n) (Fin n) ℝ) {X : Matrix (Fin n) (Fin p) ℝ}
    (hreg : IsOpenRegularMDS W X)
    (hcent : ∀ s : Fin p, ∑ i : Fin n, X i s = 0)
    (hker : ∀ x : Fin n → ℝ, matU W Delta X *ᵥ x = 0 → ∀ i j, x i = x j) :
    fderiv ℝ (fun Y : Fin n → Fin p → ℝ ↦ sigma2 W Delta (Matrix.of Y)) (Matrix.of.symm X) = 0 ↔
      smacof2Step W Delta X = X := by
  rw [fderiv_sigma2_eq_zero_iff hW hsum Delta hreg]
  set U := matU W Delta X
  constructor
  · intro hstat
    have hstep : smacof2Step W Delta X = Matrix.pinv U * U * X := by
      rw [smacof2Step_def]
      change Matrix.pinv U * matB W Delta X * X = Matrix.pinv U * U * X
      rw [Matrix.mul_assoc, ← hstat, Matrix.mul_assoc]
    rw [hstep]
    ext i s
    let x : Fin n → ℝ := fun k ↦ X k s
    let r : Fin n → ℝ := x - (Matrix.pinv U * U) *ᵥ x
    have hUr : U *ᵥ r = 0 := by
      dsimp [r]
      rw [mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, mul_pinv_mul_self, sub_self]
    let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    have hr_const : ∀ k : Fin n, r k = r i₀ := fun k ↦ hker r hUr k i₀
    have hsum_r : ∑ k : Fin n, r k = 0 := by
      have hPU_symm : (Matrix.pinv U * U)ᵀ = Matrix.pinv U * U := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul U).eq
      let ones : Fin n → ℝ := fun _ ↦ 1
      have hU1 : U *ᵥ ones = 0 := matU_mulVec_const W Delta X 1
      have hPU1 : (Matrix.pinv U * U) *ᵥ ones = 0 := by
        rw [← Matrix.mulVec_mulVec, hU1, mulVec_zero]
      have hdot : ones ⬝ᵥ ((Matrix.pinv U * U) *ᵥ x) = 0 := by
        calc ones ⬝ᵥ ((Matrix.pinv U * U) *ᵥ x)
            = (ones ᵥ* (Matrix.pinv U * U)) ⬝ᵥ x :=
              Matrix.dotProduct_mulVec ones (Matrix.pinv U * U) x
          _ = ((Matrix.pinv U * U)ᵀ *ᵥ ones) ⬝ᵥ x := by
              rw [Matrix.mulVec_transpose]
          _ = ((Matrix.pinv U * U) *ᵥ ones) ⬝ᵥ x := by rw [hPU_symm]
          _ = 0 := by rw [hPU1, zero_dotProduct]
      calc ∑ k : Fin n, r k
          = (∑ k : Fin n, x k) - ∑ k : Fin n, ((Matrix.pinv U * U) *ᵥ x) k := by
            dsimp [r]
            rw [sum_sub_distrib]
        _ = (∑ k : Fin n, x k) - ones ⬝ᵥ ((Matrix.pinv U * U) *ᵥ x) := by
            simp [dotProduct, ones]
        _ = 0 := by rw [hcent s, hdot, sub_zero]
    have hri0 : r i₀ = 0 := by
      have hsum_c : ∑ k : Fin n, r k = (n : ℝ) * r i₀ := by
        rw [sum_congr rfl fun k _ ↦ hr_const k, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [hsum_c] at hsum_r
      have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      exact (mul_eq_zero.mp hsum_r).resolve_left hn
    have hri : r i = 0 := (hr_const i).trans hri0
    have hent : ((Matrix.pinv U * U) * X) i s = ((Matrix.pinv U * U) *ᵥ x) i := rfl
    rw [hent]
    exact (sub_eq_zero.mp hri).symm
  · intro hfix
    have hrange := matU_mul_pinv_mul_matB_eq_of_ker_const W Delta X hker
    calc U * X
        = U * smacof2Step W Delta X := by rw [hfix]
      _ = (U * Matrix.pinv U * matB W Delta X) * X := by
            rw [smacof2Step_def]
            dsimp only [U]
            simp only [Matrix.mul_assoc]
      _ = matB W Delta X * X := by rw [hrange]

/-- When `\sigma_2(X) < 1` and the symmetric non-negative weight graph `W` is connected,
`\ker(U(X))` consists solely of constant vectors. -/
theorem ker_matU_eq_const_of_connected {n p : ℕ} {W Delta : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (hWsymm : W.IsSymm)
    (hconn : ∀ i j : Fin n, Relation.ReflTransGen (fun a b ↦ 0 < W a b) i j)
    {X : Matrix (Fin n) (Fin p) ℝ} (hs2 : sigma2 W Delta X < 1) :
    ∀ x : Fin n → ℝ, matU W Delta X *ᵥ x = 0 → ∀ i j, x i = x j := by
  intro x hUx
  have hq0 : x ⬝ᵥ (matU W Delta X *ᵥ x) = 0 := by rw [hUx, dotProduct_zero]
  have hq_split : x ⬝ᵥ (matU W Delta X *ᵥ x) =
      (1 - sigma2 W Delta X) * (x ⬝ᵥ (matV W *ᵥ x)) +
        sigma2 W Delta X * (x ⬝ᵥ (matM W X *ᵥ x)) := by
    simp [matU_def, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h1 : 0 ≤ x ⬝ᵥ (matV W *ᵥ x) := by
    simpa [star_trivial] using (posSemidef_matV hW).dotProduct_mulVec_nonneg x
  have h2 : 0 ≤ sigma2 W Delta X * (x ⬝ᵥ (matM W X *ᵥ x)) :=
    mul_nonneg (sigma2_nonneg hW Delta X)
      (by simpa [star_trivial] using (posSemidef_matM hW X).dotProduct_mulVec_nonneg x)
  have hc_pos : 0 < 1 - sigma2 W Delta X := sub_pos.mpr hs2
  have hVx0 : x ⬝ᵥ (matV W *ᵥ x) = 0 := by
    by_contra hne
    have hpos : 0 < (1 - sigma2 W Delta X) * (x ⬝ᵥ (matV W *ᵥ x)) :=
      mul_pos hc_pos (lt_of_le_of_ne h1 (Ne.symm hne))
    linarith
  have hVdot : x ⬝ᵥ (matV W *ᵥ x) =
      ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j * (x i - x j) ^ 2 := by
    simp only [matV_def, Matrix.sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    have hA : x ⬝ᵥ (basisLaplacian i j *ᵥ x) = (x i - x j) ^ 2 := by
      simp [dotProduct, mulVec, basisLaplacian_apply, mul_sub, sub_mul, sum_sub_distrib,
        sum_ite_eq']
      ring
    rw [hA]
  rw [hVdot] at hVx0
  have hadj : ∀ a b : Fin n, 0 < W a b → x a = x b := by
    intro a b hab
    rcases lt_trichotomy b a with hba | rfl | hab_lt
    · have hp := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
        mul_nonneg (hW a j) (sq_nonneg _))).mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
          sum_nonneg fun j _ ↦ mul_nonneg (hW i j) (sq_nonneg _))).mp hVx0 a (mem_univ a))
        b (mem_filter.mpr ⟨mem_univ b, hba⟩)
      have hsq0 : (x a - x b) ^ 2 = 0 := (mul_eq_zero.mp hp).resolve_left hab.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · rfl
    · have hba_w : 0 < W b a := by simpa [hWsymm.apply] using hab
      have hp := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
        mul_nonneg (hW b j) (sq_nonneg _))).mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
          sum_nonneg fun j _ ↦ mul_nonneg (hW i j) (sq_nonneg _))).mp hVx0 b (mem_univ b))
        a (mem_filter.mpr ⟨mem_univ a, hab_lt⟩)
      have hsq0 : (x b - x a) ^ 2 = 0 := (mul_eq_zero.mp hp).resolve_left hba_w.ne'
      exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)).symm
  intro i j
  induction hconn i j with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (hadj _ _ hstep)

/-- Corollary for connected weight graphs when `\sigma_2(X) < 1`: for any column-centered
configuration `X` in `IsOpenRegularMDS W X` with `\sigma_2(X) < 1` and connected `W`,
`\mathcal{D}\sigma_2(X) = 0` if and only if `X` is a fixed point of `smacof2Step W Delta`. -/
theorem fderiv_sigma2_eq_zero_iff_smacof2Step_eq_self_of_connected {n p : ℕ} [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMDSWeights W)
    (hconn : ∀ i j : Fin n, Relation.ReflTransGen (fun a b ↦ 0 < W a b) i j)
    (Delta : Matrix (Fin n) (Fin n) ℝ) {X : Matrix (Fin n) (Fin p) ℝ}
    (hreg : IsOpenRegularMDS W X) (hs2 : sigma2 W Delta X < 1)
    (hcent : ∀ s : Fin p, ∑ i : Fin n, X i s = 0) :
    fderiv ℝ (fun Y : Fin n → Fin p → ℝ ↦ sigma2 W Delta (Matrix.of Y)) (Matrix.of.symm X) = 0 ↔
      smacof2Step W Delta X = X :=
  fderiv_sigma2_eq_zero_iff_smacof2Step_eq_self hW.1 hW.2.2.2 Delta hreg hcent
    (ker_matU_eq_const_of_connected hW.1 hW.2.1 hconn hs2)

end Papers.arxiv_2407_18313
