module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyup Seong, Juha Park, Dong-Hyun Jung,
   Jeonghun Park, Wonjae Shin, "Rate-Splitting for Joint Unicast and Multicast Transmission in
   LEO Satellite Networks with Non-Uniform Traffic Demand", arXiv:2408.02872 (v1),
   https://arxiv.org/abs/2408.02872v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2408_02872.LogSumExpPortion

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# First-Order Precoder KKT Condition as a Nonlinear Eigenvalue Problem

Formalization of Section III-B Step I (Lemma 1 and equations (39)–(42)) and Appendix A (equations
(59)–(63), complete proof of Lemma 1) of Jaehyup Seong, Juha Park, Dong-Hyun Jung, Jeonghun Park,
and Wonjae Shin, *Rate-Splitting for Joint Unicast and Multicast Transmission in LEO Satellite
Networks with Non-Uniform Traffic Demand* (`arXiv:2408.02872v1`).

We establish the real Fréchet derivatives of Hermitian quadratic forms, Rayleigh-quotient rate
functions, the LogSumExp-smoothed common rate, and the unconstrained Problem $\mathscr{P}_5$
objective $f(\bar{\mathbf{f}}, \mathbf{v})$ with respect to the stacked precoding vector
$\bar{\mathbf{f}} \in \mathbb{C}^{N_{\sf t}(K+1)}$. Using the positive-definiteness and
invertibility of the KKT matrices $\mathbf{A}(\bar{\mathbf{f}}, \mathbf{v})$ and
$\mathbf{B}(\bar{\mathbf{f}}, \mathbf{v})$, we prove that stationarity with respect to
$\bar{\mathbf{f}}$ is equivalent to the eigenvector-dependent nonlinear eigenvalue problem
$\mathbf{B}(\bar{\mathbf{f}}, \mathbf{v})^{-1}\mathbf{A}(\bar{\mathbf{f}}, \mathbf{v})
\bar{\mathbf{f}} = \lambda(\bar{\mathbf{f}}, \mathbf{v})\bar{\mathbf{f}}$.

## Main declarations

* **Real Euclidean inner-product linear functional**:
  * `Papers.arxiv_2408_02872.noumComplexInnerCLM`,
    `Papers.arxiv_2408_02872.noumComplexInnerCLM_eq_zero_iff`.
* **Rayleigh-quotient Fréchet derivatives (Appendix A, Eq. (59))**:
  * `Papers.arxiv_2408_02872.hasFDerivAt_noumQuadForm`,
    `Papers.arxiv_2408_02872.hasFDerivAt_rayleighLogb2`,
    `Papers.arxiv_2408_02872.hasFDerivAt_noumRayleighPrivateRate`,
    `Papers.arxiv_2408_02872.hasFDerivAt_noumRayleighCommonRate`.
* **Softmax common-rate matrices and LogSumExp derivative (Eqs. (41)–(42) and (60))**:
  * `Papers.arxiv_2408_02872.noumSoftmaxWeight`,
    `Papers.arxiv_2408_02872.noumMatrixLA`,
    `Papers.arxiv_2408_02872.noumMatrixLB`,
    `Papers.arxiv_2408_02872.posDef_noumMatrixLA`,
    `Papers.arxiv_2408_02872.posDef_noumMatrixLB`,
    `Papers.arxiv_2408_02872.hasFDerivAt_noumLogSumExp_commonRate`.
* **Precoder KKT matrices and Lemma 1 (Eqs. (39)–(40) and (61)–(63))**:
  * `Papers.arxiv_2408_02872.noumMatrixAKkt`,
    `Papers.arxiv_2408_02872.noumMatrixBKkt`,
    `Papers.arxiv_2408_02872.posDef_noumMatrixAKkt`,
    `Papers.arxiv_2408_02872.posDef_noumMatrixBKkt`,
    `Papers.arxiv_2408_02872.isUnit_noumMatrixAKkt`,
    `Papers.arxiv_2408_02872.isUnit_noumMatrixBKkt`,
    `Papers.arxiv_2408_02872.hasFDerivAt_noumP5Objective_precoder`,
    `Papers.arxiv_2408_02872.noumKktPrecoder_uninverted_iff`,
    `Papers.arxiv_2408_02872.noumKktPrecoder_iff`.

## Source correspondence

In `arXiv.tex` (Section III-B Step I, lines 1019–1255, and
Appendix A, lines 2004–2118):
*  (Eq. (59)): `hasFDerivAt_noumQuadForm`, `hasFDerivAt_rayleighLogb2`,
  `hasFDerivAt_noumRayleighPrivateRate`, `hasFDerivAt_noumRayleighCommonRate`.
* , ,  (Eqs. (41)–(42), (60)):
  `noumSoftmaxWeight`, `noumMatrixLA`, `noumMatrixLB`, `isHermitian_noumMatrixLA`,
  `isHermitian_noumMatrixLB`, `noumMatrixLA_offBlock_eq_zero`, `noumMatrixLB_offBlock_eq_zero`,
  `posDef_noumMatrixLA`, `posDef_noumMatrixLB`, `hasFDerivAt_noumLogSumExp_commonRate`.
* ,  (Eqs. (39)–(40)): `noumMatrixAKkt`, `noumMatrixBKkt`,
  `isHermitian_noumMatrixAKkt`, `isHermitian_noumMatrixBKkt`, `noumMatrixAKkt_offBlock_eq_zero`,
  `noumMatrixBKkt_offBlock_eq_zero`, `posDef_noumMatrixAKkt`, `posDef_noumMatrixBKkt`,
  `isUnit_noumMatrixAKkt`, `isUnit_noumMatrixBKkt`.
* , , , ,
   (Eqs. (38a), (61)–(63)): `hasFDerivAt_noumP5Objective_precoder`,
  `noumKktPrecoder_uninverted_iff`, `noumKktPrecoder_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02872

open scoped BigOperators ComplexOrder Topology

/-! ### Real Inner-Product Linear Functional on Complex Vectors -/

section ComplexInnerCLM

/-- Continuous $\mathbb{R}$-linear functional $h \mapsto \mathrm{Re}(\mathbf{g}^{\sf H} h)$
representing a complex gradient vector $\mathbf{g} \in \mathbb{C}^\iota$ in real Fréchet
differentiation. -/
noncomputable def noumComplexInnerCLM {ι : Type*} [Fintype ι] (g : ι → ℂ) : (ι → ℂ) →L[ℝ] ℝ :=
  ∑ i : ι, Complex.reCLM.comp (star (g i) • ContinuousLinearMap.proj (R := ℝ) i)

@[simp, grind =]
theorem noumComplexInnerCLM_apply {ι : Type*} [Fintype ι] (g h : ι → ℂ) :
    noumComplexInnerCLM g h = (star g ⬝ᵥ h).re := by
  simp [noumComplexInnerCLM, dotProduct, Complex.re_sum]

@[simp]
theorem noumComplexInnerCLM_zero {ι : Type*} [Fintype ι] :
    noumComplexInnerCLM (0 : ι → ℂ) = 0 := by
  ext h
  simp

theorem noumComplexInnerCLM_add {ι : Type*} [Fintype ι] (g₁ g₂ : ι → ℂ) :
    noumComplexInnerCLM (g₁ + g₂) = noumComplexInnerCLM g₁ + noumComplexInnerCLM g₂ := by
  ext h
  simp [add_dotProduct]

theorem noumComplexInnerCLM_sub {ι : Type*} [Fintype ι] (g₁ g₂ : ι → ℂ) :
    noumComplexInnerCLM (g₁ - g₂) = noumComplexInnerCLM g₁ - noumComplexInnerCLM g₂ := by
  ext h
  simp [sub_dotProduct]

@[simp]
theorem noumComplexInnerCLM_neg {ι : Type*} [Fintype ι] (g : ι → ℂ) :
    noumComplexInnerCLM (-g) = -noumComplexInnerCLM g := by
  ext h
  simp

theorem noumComplexInnerCLM_smul {ι : Type*} [Fintype ι] (c : ℝ) (g : ι → ℂ) :
    noumComplexInnerCLM (c • g) = c • noumComplexInnerCLM g := by
  ext h
  have hstar : star (c • g) = (c : ℂ) • star g := by
    ext i
    simp [Complex.real_smul]
  rw [FunLike.coe_smul, Pi.smul_apply, noumComplexInnerCLM_apply,
    noumComplexInnerCLM_apply, hstar, smul_dotProduct, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul]

private theorem noumComplexInnerCLM_sum {ι α : Type*} [Fintype ι] (s : Finset α)
    (g : α → ι → ℂ) :
    noumComplexInnerCLM (∑ a ∈ s, g a) = ∑ a ∈ s, noumComplexInnerCLM (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, noumComplexInnerCLM_add, ih, Finset.sum_insert ha]

/-- Non-degeneracy of the real inner-product pairing: `noumComplexInnerCLM g = 0` if and only if
`g = 0`. -/
@[simp]
theorem noumComplexInnerCLM_eq_zero_iff {ι : Type*} [Fintype ι] {g : ι → ℂ} :
    noumComplexInnerCLM g = 0 ↔ g = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hgg : (star g ⬝ᵥ g).re = 0 := by
    have := ContinuousLinearMap.ext_iff.mp h g
    simpa using this
  have hsum : (∑ i : ι, Complex.normSq (g i)) = 0 := by
    rw [← hgg, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hall : ∀ i ∈ (Finset.univ : Finset ι), Complex.normSq (g i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg (g i)).mp hsum
  ext i
  exact Complex.normSq_eq_zero.mp (hall i (Finset.mem_univ i))

end ComplexInnerCLM

/-! ### Rayleigh-Quotient Fréchet Derivatives (Appendix A, Eq. (59)) -/

section RayleighDeriv

variable {K Nt : ℕ}

/-- Real Fréchet derivative of a Hermitian quadratic form
$x \mapsto \mathrm{Re}(x^{\sf H} \mathbf{M} x)$ at $\bar{\mathbf{f}}$: the Euclidean gradient is
$2 \mathbf{M} \bar{\mathbf{f}}$ (Appendix A, Eq. (59), ). -/
theorem hasFDerivAt_noumQuadForm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (fBar : ι → ℂ) :
    HasFDerivAt (noumQuadForm M) (noumComplexInnerCLM ((2 : ℝ) • M.mulVec fBar)) fBar := by
  have hcoord : ∀ p q : ι,
      HasFDerivAt (fun x : ι → ℂ ↦ (star (x p) * (M p q * x q)).re)
        (Complex.reCLM.comp
          (star (fBar p) • (M p q • ContinuousLinearMap.proj (R := ℝ) q) +
            (M p q * fBar q) •
              ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj (R := ℝ) p))))
        fBar := by
    intro p q
    have hp : HasFDerivAt (fun x : ι → ℂ ↦ star (x p))
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj (R := ℝ) p)) fBar :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp fBar (hasFDerivAt_apply p fBar)
    have hq : HasFDerivAt (fun x : ι → ℂ ↦ M p q * x q)
        (M p q • ContinuousLinearMap.proj (R := ℝ) q) fBar :=
      (hasFDerivAt_apply q fBar).const_mul (M p q)
    exact Complex.reCLM.hasFDerivAt.comp fBar (hp.mul hq)
  have hsum : HasFDerivAt
      (fun x : ι → ℂ ↦ ∑ p : ι, ∑ q : ι, (star (x p) * (M p q * x q)).re)
      (∑ p : ι, ∑ q : ι, Complex.reCLM.comp
        (star (fBar p) • (M p q • ContinuousLinearMap.proj (R := ℝ) q) +
          (M p q * fBar q) •
            ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj (R := ℝ) p))))
      fBar :=
    HasFDerivAt.fun_sum fun p _ ↦ HasFDerivAt.fun_sum fun q _ ↦ hcoord p q
  have hfun : (fun x : ι → ℂ ↦ ∑ p : ι, ∑ q : ι, (star (x p) * (M p q * x q)).re) =
      noumQuadForm M := by
    ext x
    simp only [noumQuadForm_def, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
      Complex.re_sum]
  rw [hfun] at hsum
  refine hsum.congr_fderiv ?_
  ext h
  simp only [FunLike.coe_sum, ContinuousLinearMap.coe_comp,
    FunLike.coe_add, FunLike.coe_smul, Finset.sum_apply,
    Function.comp_apply, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearEquiv.coe_coe, Complex.reCLM_apply, Complex.conjCLE_apply, smul_eq_mul,
    Complex.add_re, Finset.sum_add_distrib, noumComplexInnerCLM_apply, dotProduct, Matrix.mulVec,
    Pi.star_apply, Complex.real_smul, star_mul, Complex.re_sum]
  have hterm1 :
      (∑ p : ι, ∑ q : ι, (star (fBar p) * (M p q * h q)).re) =
        ∑ q : ι, (star (∑ p : ι, M q p * fBar p) * h q).re := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [star_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hMqp : star (M q p) = M p q := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM.eq p) q
    rw [star_mul, hMqp]
    ring_nf
  have hterm2 :
      (∑ p : ι, ∑ q : ι, ((M p q * fBar q) * (starRingEnd ℂ) (h p)).re) =
        ∑ p : ι, (star (∑ q : ι, M p q * fBar q) * h p).re := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Complex.re_sum, ← Finset.sum_mul]
    have hconj := Complex.conj_re ((∑ q : ι, M p q * fBar q) * (starRingEnd ℂ) (h p))
    simpa [map_mul, Complex.conj_conj, Complex.star_def] using hconj.symm
  rw [hterm1, hterm2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.add_re]
  congr 1
  simp only [Complex.star_def, Complex.ofReal_ofNat, map_ofNat]
  ring

/-- Real Fréchet derivative of a generalized Rayleigh-quotient binary logarithm
$x \mapsto \log_2\bigl(\frac{x^{\sf H} \mathbf{A} x}{x^{\sf H} \mathbf{B} x}\bigr)$ for Hermitian
matrices $\mathbf{A}, \mathbf{B}$ with positive quadratic forms at $\bar{\mathbf{f}}$
(Appendix A, Eq. (59), ). -/
theorem hasFDerivAt_rayleighLogb2 {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {fBar : ι → ℂ}
    (hAq : 0 < noumQuadForm A fBar) (hBq : 0 < noumQuadForm B fBar) :
    HasFDerivAt (fun x ↦ Real.logb 2 (noumQuadForm A x / noumQuadForm B x))
      (noumComplexInnerCLM ((2 / Real.log 2) •
        (((noumQuadForm A fBar)⁻¹ • A - (noumQuadForm B fBar)⁻¹ • B).mulVec fBar)))
      fBar := by
  have hdA := hasFDerivAt_noumQuadForm hA fBar
  have hdB := hasFDerivAt_noumQuadForm hB fBar
  have hlogA := hdA.log hAq.ne'
  have hlogB := hdB.log hBq.ne'
  have hdiff := (hlogA.sub hlogB).const_mul (Real.log 2)⁻¹
  have hev : (fun x ↦ (Real.log 2)⁻¹ * (Real.log (noumQuadForm A x) - Real.log (noumQuadForm B x)))
      =ᶠ[𝓝 fBar] (fun x ↦ Real.logb 2 (noumQuadForm A x / noumQuadForm B x)) := by
    filter_upwards [hdA.continuousAt.eventually_ne hAq.ne',
      hdB.continuousAt.eventually_ne hBq.ne'] with x hxA hxB
    rw [Real.logb, Real.log_div hxA hxB, div_eq_inv_mul]
  refine (hdiff.congr_of_eventuallyEq hev.symm).congr_fderiv ?_
  ext h
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, noumComplexInnerCLM_sub,
    noumComplexInnerCLM_smul, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul]
  ring

/-- Real Fréchet derivative of the private rate $\bar{R}_{{\sf p}, k}(\bar{\mathbf{f}})$ at
$\bar{\mathbf{f}} \neq 0$ (Appendix A, Eq. (59), ). -/
theorem hasFDerivAt_noumRayleighPrivateRate (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) (k : Fin K) (hγ : 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) :
    HasFDerivAt (fun x ↦ noumRayleighPrivateRate a γ σnSq P x k)
      (noumComplexInnerCLM ((2 / Real.log 2) •
        (((noumQuadForm (noumMatrixAp a γ σnSq P k) fBar)⁻¹ • noumMatrixAp a γ σnSq P k -
          (noumQuadForm (noumMatrixBp a γ σnSq P k) fBar)⁻¹ •
            noumMatrixBp a γ σnSq P k).mulVec fBar)))
      fBar := by
  simp_rw [noumRayleighPrivateRate_def]
  exact hasFDerivAt_rayleighLogb2
    (isHermitian_noumMatrixAp a γ σnSq P k)
    (isHermitian_noumMatrixBp a γ σnSq P k)
    (noumQuadForm_noumMatrixAp_pos a γ σnSq P k hγ hσ hP hf)
    (noumQuadForm_noumMatrixBp_pos a γ σnSq P k hγ hσ hP hf)

/-- Real Fréchet derivative of the common rate $\bar{R}_{{\sf c}, k}(\bar{\mathbf{f}})$ at
$\bar{\mathbf{f}} \neq 0$ (Appendix A, Eq. (59), ). -/
theorem hasFDerivAt_noumRayleighCommonRate (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) (k : Fin K) (hγ : 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) :
    HasFDerivAt (fun x ↦ noumRayleighCommonRate a γ σnSq P x k)
      (noumComplexInnerCLM ((2 / Real.log 2) •
        (((noumQuadForm (noumMatrixAc a γ σnSq P k) fBar)⁻¹ • noumMatrixAc a γ σnSq P k -
          (noumQuadForm (noumMatrixBc a γ σnSq P k) fBar)⁻¹ •
            noumMatrixBc a γ σnSq P k).mulVec fBar)))
      fBar := by
  simp_rw [noumRayleighCommonRate_def]
  exact hasFDerivAt_rayleighLogb2
    (isHermitian_noumMatrixAc a γ σnSq P k)
    (isHermitian_noumMatrixBc a γ σnSq P k)
    (noumQuadForm_noumMatrixAc_pos a γ σnSq P k hγ hσ hP hf)
    (noumQuadForm_noumMatrixBc_pos a γ σnSq P k hγ hσ hP hf)

end RayleighDeriv

/-! ### Softmax Common-Rate Matrices and LogSumExp Derivative (Eqs. (41)–(42) and (60)) -/

section CommonPartMatrices

variable {K Nt : ℕ}

/-- Softmax weight $\frac{\exp(-(1/\alpha) r_i)}{\sum_{\ell=1}^K \exp(-(1/\alpha) r_\ell)}$ arising
when differentiating the LogSumExp minimum approximation (Eqs. (41)–(42) and (60)). -/
noncomputable def noumSoftmaxWeight (α : ℝ) (r : Fin K → ℝ) (i : Fin K) : ℝ :=
  Real.exp (-(1 / α) * r i) / ∑ ℓ : Fin K, Real.exp (-(1 / α) * r ℓ)

theorem noumSoftmaxWeight_def (α : ℝ) (r : Fin K → ℝ) (i : Fin K) :
    noumSoftmaxWeight α r i =
      Real.exp (-(1 / α) * r i) / ∑ ℓ : Fin K, Real.exp (-(1 / α) * r ℓ) := by rfl

/-- Each softmax weight is strictly positive. -/
theorem noumSoftmaxWeight_pos (α : ℝ) (r : Fin K → ℝ) (i : Fin K) :
    0 < noumSoftmaxWeight α r i := by
  rw [noumSoftmaxWeight_def]
  exact div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun ℓ _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩)

/-- For $K \geq 1$, the softmax weights sum to $1$. -/
theorem sum_noumSoftmaxWeight [NeZero K] (α : ℝ) (r : Fin K → ℝ) :
    (∑ i : Fin K, noumSoftmaxWeight α r i) = 1 := by
  simp_rw [noumSoftmaxWeight_def, div_eq_mul_inv, ← Finset.sum_mul]
  have hpos : 0 < ∑ ℓ : Fin K, Real.exp (-(1 / α) * r ℓ) :=
    Finset.sum_pos (fun ℓ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  exact mul_inv_cancel₀ hpos.ne'

/-- Common-rate numerator sensitivity matrix $\mathbf{L}_{\sf A}(\bar{\mathbf{f}})$
(Eq. (41), ). -/
noncomputable def noumMatrixLA (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) :
    Matrix (Fin (K + 1) × Fin Nt) (Fin (K + 1) × Fin Nt) ℂ :=
  ∑ i : Fin K,
    noumSoftmaxWeight α (noumRayleighCommonRate a γ σnSq P fBar) i •
      ((noumQuadForm (noumMatrixAc a γ σnSq P i) fBar)⁻¹ • noumMatrixAc a γ σnSq P i)

theorem noumMatrixLA_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) :
    noumMatrixLA a γ σnSq P α fBar =
      ∑ i : Fin K,
        noumSoftmaxWeight α (noumRayleighCommonRate a γ σnSq P fBar) i •
          ((noumQuadForm (noumMatrixAc a γ σnSq P i) fBar)⁻¹ • noumMatrixAc a γ σnSq P i) := by rfl

/-- Common-rate denominator sensitivity matrix $\mathbf{L}_{\sf B}(\bar{\mathbf{f}})$
(Eq. (42), ). -/
noncomputable def noumMatrixLB (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) :
    Matrix (Fin (K + 1) × Fin Nt) (Fin (K + 1) × Fin Nt) ℂ :=
  ∑ i : Fin K,
    noumSoftmaxWeight α (noumRayleighCommonRate a γ σnSq P fBar) i •
      ((noumQuadForm (noumMatrixBc a γ σnSq P i) fBar)⁻¹ • noumMatrixBc a γ σnSq P i)

theorem noumMatrixLB_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) :
    noumMatrixLB a γ σnSq P α fBar =
      ∑ i : Fin K,
        noumSoftmaxWeight α (noumRayleighCommonRate a γ σnSq P fBar) i •
          ((noumQuadForm (noumMatrixBc a γ σnSq P i) fBar)⁻¹ • noumMatrixBc a γ σnSq P i) := by rfl

private theorem isHermitian_real_smul {ι : Type*} {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (c : ℝ) :
    (c • M).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul, star_mul,
    Complex.star_def, Complex.conj_ofReal]
  have hpq : (starRingEnd ℂ) (M q p) = M p q := by
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using congr_fun (congr_fun hM.eq p) q
  rw [hpq]
  ring

/-- The matrix $\mathbf{L}_{\sf A}(\bar{\mathbf{f}})$ is Hermitian. -/
theorem isHermitian_noumMatrixLA (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) :
    (noumMatrixLA a γ σnSq P α fBar).IsHermitian := by
  rw [noumMatrixLA_def]
  exact isSelfAdjoint_sum _ fun i _ ↦
    isHermitian_real_smul (isHermitian_real_smul (isHermitian_noumMatrixAc a γ σnSq P i) _) _

/-- The matrix $\mathbf{L}_{\sf B}(\bar{\mathbf{f}})$ is Hermitian. -/
theorem isHermitian_noumMatrixLB (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) :
    (noumMatrixLB a γ σnSq P α fBar).IsHermitian := by
  rw [noumMatrixLB_def]
  exact isSelfAdjoint_sum _ fun i _ ↦
    isHermitian_real_smul (isHermitian_real_smul (isHermitian_noumMatrixBc a γ σnSq P i) _) _

/-- Off-diagonal block vanishing of $\mathbf{L}_{\sf A}(\bar{\mathbf{f}})$: entries with
$p_1 \neq q_1$ vanish. -/
theorem noumMatrixLA_offBlock_eq_zero (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) {p q : Fin (K + 1) × Fin Nt} (hpq : p.1 ≠ q.1) :
    noumMatrixLA a γ σnSq P α fBar p q = 0 := by
  rw [noumMatrixLA_def, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by
    simp only [Matrix.smul_apply, noumMatrixAc_offBlock_eq_zero a γ σnSq P i hpq, smul_zero]

/-- Off-diagonal block vanishing of $\mathbf{L}_{\sf B}(\bar{\mathbf{f}})$: entries with
$p_1 \neq q_1$ vanish. -/
theorem noumMatrixLB_offBlock_eq_zero (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) {p q : Fin (K + 1) × Fin Nt} (hpq : p.1 ≠ q.1) :
    noumMatrixLB a γ σnSq P α fBar p q = 0 := by
  rw [noumMatrixLB_def, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by
    simp only [Matrix.smul_apply, noumMatrixBc_offBlock_eq_zero a γ σnSq P i hpq, smul_zero]

/-- The matrix $\mathbf{L}_{\sf A}(\bar{\mathbf{f}})$ is Hermitian positive definite when
$K \geq 1$, $\gamma_k \geq 0$, $\sigma_n^2 > 0$, $P > 0$, and $\bar{\mathbf{f}} \neq 0$. -/
theorem posDef_noumMatrixLA [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) :
    (noumMatrixLA a γ σnSq P α fBar).PosDef := by
  rw [noumMatrixLA_def]
  refine Matrix.posDef_sum Finset.univ_nonempty fun i _ ↦ ?_
  have hAc := posDef_noumMatrixAc a γ σnSq P i (hγ i) hσ hP
  have hq := inv_pos.mpr (noumQuadForm_noumMatrixAc_pos a γ σnSq P i (hγ i) hσ hP hf)
  exact (hAc.smul hq).smul (noumSoftmaxWeight_pos α _ i)

/-- The matrix $\mathbf{L}_{\sf B}(\bar{\mathbf{f}})$ is Hermitian positive definite when
$K \geq 1$, $\gamma_k \geq 0$, $\sigma_n^2 > 0$, $P > 0$, and $\bar{\mathbf{f}} \neq 0$. -/
theorem posDef_noumMatrixLB [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) :
    (noumMatrixLB a γ σnSq P α fBar).PosDef := by
  rw [noumMatrixLB_def]
  refine Matrix.posDef_sum Finset.univ_nonempty fun i _ ↦ ?_
  have hBc := posDef_noumMatrixBc a γ σnSq P i (hγ i) hσ hP
  have hq := inv_pos.mpr (noumQuadForm_noumMatrixBc_pos a γ σnSq P i (hγ i) hσ hP hf)
  exact (hBc.smul hq).smul (noumSoftmaxWeight_pos α _ i)

/-- Real Fréchet derivative of the LogSumExp-smoothed minimum common rate with respect to
$\bar{\mathbf{f}}$ (Appendix A, Eq. (60), ). -/
theorem hasFDerivAt_noumLogSumExp_commonRate [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) {α : ℝ} (hα : α ≠ 0)
    (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) :
    HasFDerivAt (fun x ↦ noumLogSumExp α (noumRayleighCommonRate a γ σnSq P x))
      (noumComplexInnerCLM ((2 / Real.log 2) •
        ((noumMatrixLA a γ σnSq P α fBar - noumMatrixLB a γ σnSq P α fBar).mulVec fBar)))
      fBar := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hexp : ∀ i : Fin K,
      HasFDerivAt
        (fun x ↦ Real.exp (-(1 / α) * noumRayleighCommonRate a γ σnSq P x i))
        (Real.exp (-(1 / α) * noumRayleighCommonRate a γ σnSq P fBar i) •
          ((-(1 / α)) • noumComplexInnerCLM ((2 / Real.log 2) •
            (((noumQuadForm (noumMatrixAc a γ σnSq P i) fBar)⁻¹ • noumMatrixAc a γ σnSq P i -
              (noumQuadForm (noumMatrixBc a γ σnSq P i) fBar)⁻¹ •
                noumMatrixBc a γ σnSq P i).mulVec fBar))))
        fBar := fun i ↦
    ((hasFDerivAt_noumRayleighCommonRate a γ σnSq P i (hγ i) hσ hP hf).const_mul (-(1 / α))).exp
  have hsum := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hexp i).const_mul (1 / (K : ℝ))
  have hS_pos : 0 < ∑ i : Fin K,
      Real.exp (-(1 / α) * noumRayleighCommonRate a γ σnSq P fBar i) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have havg_pos : 0 < (1 / (K : ℝ)) *
      ∑ i : Fin K, Real.exp (-(1 / α) * noumRayleighCommonRate a γ σnSq P fBar i) :=
    mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos K))) hS_pos
  have hlog := (hsum.log havg_pos.ne').const_mul (-α)
  have hfun : (fun x ↦ -α * Real.log ((1 / (K : ℝ)) *
      ∑ i : Fin K, Real.exp (-(1 / α) * noumRayleighCommonRate a γ σnSq P x i))) =
      (fun x ↦ noumLogSumExp α (noumRayleighCommonRate a γ σnSq P x)) := by
    ext x; rw [noumLogSumExp_def]
  rw [hfun] at hlog
  refine hlog.congr_fderiv ?_
  simp_rw [← noumComplexInnerCLM_smul]
  rw [← noumComplexInnerCLM_sum, ← noumComplexInnerCLM_smul, ← noumComplexInnerCLM_smul,
    ← noumComplexInnerCLM_smul]
  congr 1
  rw [noumMatrixLA_def, noumMatrixLB_def, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec,
    ← Finset.sum_sub_distrib, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec (noumSoftmaxWeight _ _ i),
    Matrix.smul_mulVec (noumSoftmaxWeight _ _ i), ← smul_sub, ← Matrix.sub_mulVec]
  simp only [smul_smul, noumSoftmaxWeight_def]
  congr 1
  have hS_ne : (∑ ℓ : Fin K,
      Real.exp (-(1 / α) * noumRayleighCommonRate a γ σnSq P fBar ℓ)) ≠ 0 := hS_pos.ne'
  field_simp [hα, hK, hS_ne]

end CommonPartMatrices

/-! ### Precoder KKT Matrices and Lemma 1 (Equations (39)–(40) and (61)–(63)) -/

section PrecoderKkt

variable {K Nt : ℕ}

/-- Numerator KKT matrix $\mathbf{A}(\bar{\mathbf{f}}, \mathbf{v}) \in
\mathbb{C}^{N_{\sf t}(K+1) \times N_{\sf t}(K+1)}$ of the precoder nonlinear eigenvalue problem
(Eq. (39), ). -/
noncomputable def noumMatrixAKkt (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    Matrix (Fin (K + 1) × Fin Nt) (Fin (K + 1) × Fin Nt) ℂ :=
  noumLambdaNum a γ σnSq P α rTarget fBar v •
    ((∑ j : Fin K,
      (rTarget j •
        ((noumQuadForm (noumMatrixAp a γ σnSq P j) fBar)⁻¹ • noumMatrixAp a γ σnSq P j +
          noumPortionRatio v (Fin.castSucc j) • noumMatrixLA a γ σnSq P α fBar) +
      noumRayleighPrivateRate a γ σnSq P fBar j •
        ((noumQuadForm (noumMatrixBp a γ σnSq P j) fBar)⁻¹ • noumMatrixBp a γ σnSq P j) +
      (noumPortionRatio v (Fin.castSucc j) *
        noumCommonPortionUnicast a γ σnSq P α fBar v j) •
        noumMatrixLB a γ σnSq P α fBar +
      (noumPortionRatio v (Fin.castSucc j) *
        noumRayleighPrivateRate a γ σnSq P fBar j) •
        noumMatrixLB a γ σnSq P α fBar +
      noumCommonPortionUnicast a γ σnSq P α fBar v j •
        ((noumQuadForm (noumMatrixBp a γ σnSq P j) fBar)⁻¹ • noumMatrixBp a γ σnSq P j))) +
    ηMc •
      ((rTargetMc * noumPortionRatio v (Fin.last K)) • noumMatrixLA a γ σnSq P α fBar +
        (noumPortionRatio v (Fin.last K) *
          noumCommonPortionMulticast a γ σnSq P α fBar v) •
          noumMatrixLB a γ σnSq P α fBar))

theorem noumMatrixAKkt_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v =
      noumLambdaNum a γ σnSq P α rTarget fBar v •
        ((∑ j : Fin K,
          (rTarget j •
            ((noumQuadForm (noumMatrixAp a γ σnSq P j) fBar)⁻¹ • noumMatrixAp a γ σnSq P j +
              noumPortionRatio v (Fin.castSucc j) • noumMatrixLA a γ σnSq P α fBar) +
          noumRayleighPrivateRate a γ σnSq P fBar j •
            ((noumQuadForm (noumMatrixBp a γ σnSq P j) fBar)⁻¹ • noumMatrixBp a γ σnSq P j) +
          (noumPortionRatio v (Fin.castSucc j) *
            noumCommonPortionUnicast a γ σnSq P α fBar v j) •
            noumMatrixLB a γ σnSq P α fBar +
          (noumPortionRatio v (Fin.castSucc j) *
            noumRayleighPrivateRate a γ σnSq P fBar j) •
            noumMatrixLB a γ σnSq P α fBar +
          noumCommonPortionUnicast a γ σnSq P α fBar v j •
            ((noumQuadForm (noumMatrixBp a γ σnSq P j) fBar)⁻¹ • noumMatrixBp a γ σnSq P j))) +
        ηMc •
          ((rTargetMc * noumPortionRatio v (Fin.last K)) • noumMatrixLA a γ σnSq P α fBar +
            (noumPortionRatio v (Fin.last K) *
              noumCommonPortionMulticast a γ σnSq P α fBar v) •
              noumMatrixLB a γ σnSq P α fBar)) := by rfl

/-- Denominator KKT matrix $\mathbf{B}(\bar{\mathbf{f}}, \mathbf{v}) \in
\mathbb{C}^{N_{\sf t}(K+1) \times N_{\sf t}(K+1)}$ of the precoder nonlinear eigenvalue problem
(Eq. (40), ). -/
noncomputable def noumMatrixBKkt (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    Matrix (Fin (K + 1) × Fin Nt) (Fin (K + 1) × Fin Nt) ℂ :=
  noumLambdaDen a γ σnSq P α rTargetMc ηMc fBar v •
    ((∑ j : Fin K,
      (rTarget j •
        ((noumQuadForm (noumMatrixBp a γ σnSq P j) fBar)⁻¹ • noumMatrixBp a γ σnSq P j +
          noumPortionRatio v (Fin.castSucc j) • noumMatrixLB a γ σnSq P α fBar) +
      noumRayleighPrivateRate a γ σnSq P fBar j •
        ((noumQuadForm (noumMatrixAp a γ σnSq P j) fBar)⁻¹ • noumMatrixAp a γ σnSq P j) +
      (noumPortionRatio v (Fin.castSucc j) *
        noumCommonPortionUnicast a γ σnSq P α fBar v j) •
        noumMatrixLA a γ σnSq P α fBar +
      (noumPortionRatio v (Fin.castSucc j) *
        noumRayleighPrivateRate a γ σnSq P fBar j) •
        noumMatrixLA a γ σnSq P α fBar +
      noumCommonPortionUnicast a γ σnSq P α fBar v j •
        ((noumQuadForm (noumMatrixAp a γ σnSq P j) fBar)⁻¹ • noumMatrixAp a γ σnSq P j))) +
    ηMc •
      ((rTargetMc * noumPortionRatio v (Fin.last K)) • noumMatrixLB a γ σnSq P α fBar +
        (noumPortionRatio v (Fin.last K) *
          noumCommonPortionMulticast a γ σnSq P α fBar v) •
          noumMatrixLA a γ σnSq P α fBar))

theorem noumMatrixBKkt_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v =
      noumLambdaDen a γ σnSq P α rTargetMc ηMc fBar v •
        ((∑ j : Fin K,
          (rTarget j •
            ((noumQuadForm (noumMatrixBp a γ σnSq P j) fBar)⁻¹ • noumMatrixBp a γ σnSq P j +
              noumPortionRatio v (Fin.castSucc j) • noumMatrixLB a γ σnSq P α fBar) +
          noumRayleighPrivateRate a γ σnSq P fBar j •
            ((noumQuadForm (noumMatrixAp a γ σnSq P j) fBar)⁻¹ • noumMatrixAp a γ σnSq P j) +
          (noumPortionRatio v (Fin.castSucc j) *
            noumCommonPortionUnicast a γ σnSq P α fBar v j) •
            noumMatrixLA a γ σnSq P α fBar +
          (noumPortionRatio v (Fin.castSucc j) *
            noumRayleighPrivateRate a γ σnSq P fBar j) •
            noumMatrixLA a γ σnSq P α fBar +
          noumCommonPortionUnicast a γ σnSq P α fBar v j •
            ((noumQuadForm (noumMatrixAp a γ σnSq P j) fBar)⁻¹ • noumMatrixAp a γ σnSq P j))) +
        ηMc •
          ((rTargetMc * noumPortionRatio v (Fin.last K)) • noumMatrixLB a γ σnSq P α fBar +
            (noumPortionRatio v (Fin.last K) *
              noumCommonPortionMulticast a γ σnSq P α fBar v) •
              noumMatrixLA a γ σnSq P α fBar)) := by rfl

private noncomputable def noumMatrixKktCore
    (lam : ℝ)
    (P₁ P₂ : Fin K → Matrix (Fin (K + 1) × Fin Nt) (Fin (K + 1) × Fin Nt) ℂ)
    (L₁ L₂ : Matrix (Fin (K + 1) × Fin Nt) (Fin (K + 1) × Fin Nt) ℂ)
    (rTarget rPriv cUni : Fin K → ℝ) (rTargetMc ηMc cMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    Matrix (Fin (K + 1) × Fin Nt) (Fin (K + 1) × Fin Nt) ℂ :=
  lam •
    ((∑ j : Fin K,
      (rTarget j •
        ((noumQuadForm (P₁ j) fBar)⁻¹ • P₁ j +
          noumPortionRatio v (Fin.castSucc j) • L₁) +
      rPriv j • ((noumQuadForm (P₂ j) fBar)⁻¹ • P₂ j) +
      (noumPortionRatio v (Fin.castSucc j) * cUni j) • L₂ +
      (noumPortionRatio v (Fin.castSucc j) * rPriv j) • L₂ +
      cUni j • ((noumQuadForm (P₂ j) fBar)⁻¹ • P₂ j))) +
    ηMc •
      ((rTargetMc * noumPortionRatio v (Fin.last K)) • L₁ +
        (noumPortionRatio v (Fin.last K) * cMc) • L₂))

private theorem isHermitian_noumMatrixKktCore
    {lam : ℝ}
    {P₁ P₂ : Fin K → Matrix (Fin (K + 1) × Fin Nt) (Fin (K + 1) × Fin Nt) ℂ}
    {L₁ L₂ : Matrix (Fin (K + 1) × Fin Nt) (Fin (K + 1) × Fin Nt) ℂ}
    (hP₁ : ∀ j, (P₁ j).IsHermitian) (hP₂ : ∀ j, (P₂ j).IsHermitian)
    (hL₁ : L₁.IsHermitian) (hL₂ : L₂.IsHermitian)
    (rTarget rPriv cUni : Fin K → ℝ) (rTargetMc ηMc cMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    (noumMatrixKktCore lam P₁ P₂ L₁ L₂ rTarget rPriv cUni rTargetMc ηMc cMc fBar v).IsHermitian :=
  isHermitian_real_smul
    (Matrix.IsHermitian.add
      (isSelfAdjoint_sum _ fun j _ ↦
        ((((isHermitian_real_smul
          ((isHermitian_real_smul (hP₁ j) _).add (isHermitian_real_smul hL₁ _)) _).add
          (isHermitian_real_smul (isHermitian_real_smul (hP₂ j) _) _)).add
          (isHermitian_real_smul hL₂ _)).add
          (isHermitian_real_smul hL₂ _)).add
          (isHermitian_real_smul (isHermitian_real_smul (hP₂ j) _) _))
      (isHermitian_real_smul
        ((isHermitian_real_smul hL₁ _).add (isHermitian_real_smul hL₂ _)) _)) _

private theorem offBlock_eq_zero_noumMatrixKktCore
    (lam : ℝ)
    (P₁ P₂ : Fin K → Matrix (Fin (K + 1) × Fin Nt) (Fin (K + 1) × Fin Nt) ℂ)
    (L₁ L₂ : Matrix (Fin (K + 1) × Fin Nt) (Fin (K + 1) × Fin Nt) ℂ)
    (rTarget rPriv cUni : Fin K → ℝ) (rTargetMc ηMc cMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ)
    {p q : Fin (K + 1) × Fin Nt}
    (hP₁ : ∀ j, P₁ j p q = 0) (hP₂ : ∀ j, P₂ j p q = 0)
    (hL₁ : L₁ p q = 0) (hL₂ : L₂ p q = 0) :
    noumMatrixKktCore lam P₁ P₂ L₁ L₂ rTarget rPriv cUni rTargetMc ηMc cMc fBar v p q = 0 := by
  unfold noumMatrixKktCore
  simp [Matrix.sum_apply, hP₁, hP₂, hL₁, hL₂]

private theorem posDef_noumMatrixKktCore [NeZero K]
    {lam : ℝ} (hlam : 0 < lam)
    {P₁ P₂ : Fin K → Matrix (Fin (K + 1) × Fin Nt) (Fin (K + 1) × Fin Nt) ℂ}
    {L₁ L₂ : Matrix (Fin (K + 1) × Fin Nt) (Fin (K + 1) × Fin Nt) ℂ}
    (hP₁ : ∀ j, (P₁ j).PosDef) (hP₂ : ∀ j, (P₂ j).PosDef)
    (hL₁ : L₁.PosDef) (hL₂ : L₂.PosDef)
    {fBar : Fin (K + 1) × Fin Nt → ℂ}
    (hq₁ : ∀ j, 0 < noumQuadForm (P₁ j) fBar) (hq₂ : ∀ j, 0 < noumQuadForm (P₂ j) fBar)
    {rTarget rPriv cUni : Fin K → ℝ} {rTargetMc ηMc cMc : ℝ}
    (hrTarget : ∀ j, 0 < rTarget j) (hrPriv : ∀ j, 0 ≤ rPriv j) (hcUni : ∀ j, 0 ≤ cUni j)
    (hrTargetMc : 0 ≤ rTargetMc) (hηMc : 0 ≤ ηMc) (hcMc : 0 ≤ cMc)
    (v : Fin (K + 1) → ℝ) :
    (noumMatrixKktCore lam P₁ P₂ L₁ L₂ rTarget rPriv cUni rTargetMc ηMc cMc fBar v).PosDef := by
  unfold noumMatrixKktCore
  refine (Matrix.PosDef.add_posSemidef ?_ ?_).smul hlam
  · refine Matrix.posDef_sum Finset.univ_nonempty fun j _ ↦ ?_
    have hρ : 0 ≤ noumPortionRatio v (Fin.castSucc j) := noumPortionRatio_nonneg v _
    have hterm1 : (rTarget j •
        ((noumQuadForm (P₁ j) fBar)⁻¹ • P₁ j +
          noumPortionRatio v (Fin.castSucc j) • L₁)).PosDef :=
      (((hP₁ j).smul (inv_pos.mpr (hq₁ j))).add_posSemidef
        (hL₁.posSemidef.smul hρ)).smul (hrTarget j)
    have hP₂_psd : ((noumQuadForm (P₂ j) fBar)⁻¹ • P₂ j).PosSemidef :=
      (hP₂ j).posSemidef.smul (inv_nonneg.mpr (hq₂ j).le)
    have hterm2 := hP₂_psd.smul (hrPriv j)
    have hterm3 := hL₂.posSemidef.smul (mul_nonneg hρ (hcUni j))
    have hterm4 := hL₂.posSemidef.smul (mul_nonneg hρ (hrPriv j))
    have hterm5 := hP₂_psd.smul (hcUni j)
    exact (((hterm1.add_posSemidef hterm2).add_posSemidef hterm3).add_posSemidef
      hterm4).add_posSemidef hterm5
  · have hρMc : 0 ≤ noumPortionRatio v (Fin.last K) := noumPortionRatio_nonneg v _
    exact ((hL₁.posSemidef.smul (mul_nonneg hrTargetMc hρMc)).add
      (hL₂.posSemidef.smul (mul_nonneg hρMc hcMc))).smul hηMc

/-- The numerator KKT matrix $\mathbf{A}(\bar{\mathbf{f}}, \mathbf{v})$ is Hermitian. -/
theorem isHermitian_noumMatrixAKkt (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    (noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).IsHermitian := by
  exact isHermitian_noumMatrixKktCore
    (isHermitian_noumMatrixAp a γ σnSq P)
    (isHermitian_noumMatrixBp a γ σnSq P)
    (isHermitian_noumMatrixLA a γ σnSq P α fBar)
    (isHermitian_noumMatrixLB a γ σnSq P α fBar)
    rTarget _ _ rTargetMc ηMc _ fBar v

/-- The denominator KKT matrix $\mathbf{B}(\bar{\mathbf{f}}, \mathbf{v})$ is Hermitian. -/
theorem isHermitian_noumMatrixBKkt (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    (noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).IsHermitian := by
  exact isHermitian_noumMatrixKktCore
    (isHermitian_noumMatrixBp a γ σnSq P)
    (isHermitian_noumMatrixAp a γ σnSq P)
    (isHermitian_noumMatrixLB a γ σnSq P α fBar)
    (isHermitian_noumMatrixLA a γ σnSq P α fBar)
    rTarget _ _ rTargetMc ηMc _ fBar v

/-- Off-diagonal block vanishing of $\mathbf{A}(\bar{\mathbf{f}}, \mathbf{v})$: entries with
$p_1 \neq q_1$ vanish. -/
theorem noumMatrixAKkt_offBlock_eq_zero (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ)
    {p q : Fin (K + 1) × Fin Nt} (hpq : p.1 ≠ q.1) :
    noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v p q = 0 := by
  exact offBlock_eq_zero_noumMatrixKktCore _ _ _ _ _ _ _ _ _ _ _ fBar v
    (fun j ↦ noumMatrixAp_offBlock_eq_zero a γ σnSq P j hpq)
    (fun j ↦ noumMatrixBp_offBlock_eq_zero a γ σnSq P j hpq)
    (noumMatrixLA_offBlock_eq_zero a γ σnSq P α fBar hpq)
    (noumMatrixLB_offBlock_eq_zero a γ σnSq P α fBar hpq)

/-- Off-diagonal block vanishing of $\mathbf{B}(\bar{\mathbf{f}}, \mathbf{v})$: entries with
$p_1 \neq q_1$ vanish. -/
theorem noumMatrixBKkt_offBlock_eq_zero (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ)
    {p q : Fin (K + 1) × Fin Nt} (hpq : p.1 ≠ q.1) :
    noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v p q = 0 := by
  exact offBlock_eq_zero_noumMatrixKktCore _ _ _ _ _ _ _ _ _ _ _ fBar v
    (fun j ↦ noumMatrixBp_offBlock_eq_zero a γ σnSq P j hpq)
    (fun j ↦ noumMatrixAp_offBlock_eq_zero a γ σnSq P j hpq)
    (noumMatrixLB_offBlock_eq_zero a γ σnSq P α fBar hpq)
    (noumMatrixLA_offBlock_eq_zero a γ σnSq P α fBar hpq)

/-- Positive-definiteness of $\mathbf{A}(\bar{\mathbf{f}}, \mathbf{v})$ as a sum of positive
definite and positive semidefinite matrices (Appendix A, line 2110). -/
theorem posDef_noumMatrixAKkt [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 ≤ rTargetMc) (hηMc : 0 ≤ ηMc)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) (v : Fin (K + 1) → ℝ) :
    (noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).PosDef := by
  exact posDef_noumMatrixKktCore
    (noumLambdaNum_pos a γ σnSq P α rTarget fBar v)
    (fun j ↦ posDef_noumMatrixAp a γ σnSq P j (hγ j) hσ hP)
    (fun j ↦ posDef_noumMatrixBp a γ σnSq P j (hγ j) hσ hP)
    (posDef_noumMatrixLA a γ σnSq P α hγ hσ hP hf)
    (posDef_noumMatrixLB a γ σnSq P α hγ hσ hP hf)
    (fun j ↦ noumQuadForm_noumMatrixAp_pos a γ σnSq P j (hγ j) hσ hP hf)
    (fun j ↦ noumQuadForm_noumMatrixBp_pos a γ σnSq P j (hγ j) hσ hP hf)
    hrTarget
    (fun j ↦ noumRayleighPrivateRate_nonneg a γ σnSq P fBar j (hγ j) hσ hP)
    (noumCommonPortionUnicast_nonneg a γ σnSq P hα hγ hσ hP fBar v)
    hrTargetMc hηMc
    (noumCommonPortionMulticast_nonneg a γ σnSq P hα hγ hσ hP fBar v)
    v

/-- Positive-definiteness of $\mathbf{B}(\bar{\mathbf{f}}, \mathbf{v})$ as a sum of positive
definite and positive semidefinite matrices (Appendix A, line 2110). -/
theorem posDef_noumMatrixBKkt [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 ≤ rTargetMc) (hηMc : 0 ≤ ηMc)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) (v : Fin (K + 1) → ℝ) :
    (noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).PosDef := by
  exact posDef_noumMatrixKktCore
    (noumLambdaDen_pos a γ σnSq P α rTargetMc ηMc fBar v)
    (fun j ↦ posDef_noumMatrixBp a γ σnSq P j (hγ j) hσ hP)
    (fun j ↦ posDef_noumMatrixAp a γ σnSq P j (hγ j) hσ hP)
    (posDef_noumMatrixLB a γ σnSq P α hγ hσ hP hf)
    (posDef_noumMatrixLA a γ σnSq P α hγ hσ hP hf)
    (fun j ↦ noumQuadForm_noumMatrixBp_pos a γ σnSq P j (hγ j) hσ hP hf)
    (fun j ↦ noumQuadForm_noumMatrixAp_pos a γ σnSq P j (hγ j) hσ hP hf)
    hrTarget
    (fun j ↦ noumRayleighPrivateRate_nonneg a γ σnSq P fBar j (hγ j) hσ hP)
    (noumCommonPortionUnicast_nonneg a γ σnSq P hα hγ hσ hP fBar v)
    hrTargetMc hηMc
    (noumCommonPortionMulticast_nonneg a γ σnSq P hα hγ hσ hP fBar v)
    v

/-- Invertibility of $\mathbf{A}(\bar{\mathbf{f}}, \mathbf{v})$ (Appendix A, line 2110). -/
theorem isUnit_noumMatrixAKkt [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 ≤ rTargetMc) (hηMc : 0 ≤ ηMc)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) (v : Fin (K + 1) → ℝ) :
    IsUnit (noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v) := by
  exact (posDef_noumMatrixAKkt a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc hf v).isUnit

/-- Invertibility of $\mathbf{B}(\bar{\mathbf{f}}, \mathbf{v})$ (Appendix A, line 2110). -/
theorem isUnit_noumMatrixBKkt [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 ≤ rTargetMc) (hηMc : 0 ≤ ηMc)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) (v : Fin (K + 1) → ℝ) :
    IsUnit (noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v) := by
  exact (posDef_noumMatrixBKkt a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc hf v).isUnit

private theorem hasFDerivAt_const_sub_sq {ι : Type*} [Fintype ι] {u : (ι → ℂ) → ℝ}
    {g : ι → ℂ} {fBar : ι → ℂ} (r : ℝ) (hu : HasFDerivAt u (noumComplexInnerCLM g) fBar) :
    HasFDerivAt (fun x ↦ (r - u x) ^ 2)
      (noumComplexInnerCLM ((-2 * (r - u fBar)) • g)) fBar := by
  refine (((hasFDerivAt_const r fBar).sub hu).pow 2).congr_fderiv ?_
  rw [noumComplexInnerCLM_smul]
  ext h
  simp only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat,
    FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_zero,
    Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
  ring

/-- Exact real Fréchet derivative of the Problem $\mathscr{P}_5$ objective
$f(\bar{\mathbf{f}}, \mathbf{v})$ with respect to $\bar{\mathbf{f}}$ factored in terms of
$\mathbf{A}(\bar{\mathbf{f}}, \mathbf{v})\bar{\mathbf{f}} -
\lambda(\bar{\mathbf{f}}, \mathbf{v})\mathbf{B}(\bar{\mathbf{f}}, \mathbf{v})\bar{\mathbf{f}}$
(Appendix A, Eqs. (61)–(62), , ). -/
theorem hasFDerivAt_noumP5Objective_precoder [NeZero K]
    (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) {α : ℝ} (hα : α ≠ 0)
    (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) (v : Fin (K + 1) → ℝ) :
    HasFDerivAt (fun x ↦ noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc x v)
      (noumComplexInnerCLM
        (-(4 / (Real.log 2 * noumLambdaNum a γ σnSq P α rTarget fBar v)) •
          ((noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec fBar -
            (noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v) •
              (noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec fBar)))
      fBar := by
  let gP : Fin K → Fin (K + 1) × Fin Nt → ℂ := fun j ↦
    ((noumQuadForm (noumMatrixAp a γ σnSq P j) fBar)⁻¹ • noumMatrixAp a γ σnSq P j -
      (noumQuadForm (noumMatrixBp a γ σnSq P j) fBar)⁻¹ • noumMatrixBp a γ σnSq P j).mulVec fBar
  let gC : Fin (K + 1) × Fin Nt → ℂ :=
    (noumMatrixLA a γ σnSq P α fBar - noumMatrixLB a γ σnSq P α fBar).mulVec fBar
  have hdL : HasFDerivAt (fun x ↦ noumLogSumExp α (noumRayleighCommonRate a γ σnSq P x))
      (noumComplexInnerCLM ((2 / Real.log 2) • gC)) fBar :=
    hasFDerivAt_noumLogSumExp_commonRate a γ σnSq P hα hγ hσ hP hf
  have hdUni : ∀ j : Fin K,
      HasFDerivAt
        (fun x ↦ (rTarget j - (noumRayleighPrivateRate a γ σnSq P x j +
          noumCommonPortionUnicast a γ σnSq P α x v j)) ^ 2)
        (noumComplexInnerCLM
          ((-2 * (rTarget j - (noumRayleighPrivateRate a γ σnSq P fBar j +
            noumCommonPortionUnicast a γ σnSq P α fBar v j))) •
            ((2 / Real.log 2) • (gP j + noumPortionRatio v (Fin.castSucc j) • gC))))
        fBar := by
    intro j
    have hdP : HasFDerivAt (fun x ↦ noumRayleighPrivateRate a γ σnSq P x j)
        (noumComplexInnerCLM ((2 / Real.log 2) • gP j)) fBar :=
      hasFDerivAt_noumRayleighPrivateRate a γ σnSq P j (hγ j) hσ hP hf
    have hdC : HasFDerivAt (fun x ↦ noumCommonPortionUnicast a γ σnSq P α x v j)
        (noumComplexInnerCLM
          ((2 / Real.log 2) • (noumPortionRatio v (Fin.castSucc j) • gC))) fBar := by
      simp_rw [noumCommonPortionUnicast_def]
      refine (hdL.const_mul (noumPortionRatio v (Fin.castSucc j))).congr_fderiv ?_
      rw [← noumComplexInnerCLM_smul, smul_comm]
    have hdSum : HasFDerivAt
        (fun x ↦ noumRayleighPrivateRate a γ σnSq P x j +
          noumCommonPortionUnicast a γ σnSq P α x v j)
        (noumComplexInnerCLM
          ((2 / Real.log 2) • (gP j + noumPortionRatio v (Fin.castSucc j) • gC))) fBar := by
      refine (hdP.add hdC).congr_fderiv ?_
      rw [← noumComplexInnerCLM_add, smul_add]
    exact hasFDerivAt_const_sub_sq (rTarget j) hdSum
  have hdMc : HasFDerivAt
      (fun x ↦ ηMc * (rTargetMc - noumCommonPortionMulticast a γ σnSq P α x v) ^ 2)
      (noumComplexInnerCLM
        (ηMc • ((-2 * (rTargetMc - noumCommonPortionMulticast a γ σnSq P α fBar v)) •
          ((2 / Real.log 2) • (noumPortionRatio v (Fin.last K) • gC)))))
      fBar := by
    have hdCMc : HasFDerivAt (fun x ↦ noumCommonPortionMulticast a γ σnSq P α x v)
        (noumComplexInnerCLM
          ((2 / Real.log 2) • (noumPortionRatio v (Fin.last K) • gC))) fBar := by
      simp_rw [noumCommonPortionMulticast_def]
      refine (hdL.const_mul (noumPortionRatio v (Fin.last K))).congr_fderiv ?_
      rw [← noumComplexInnerCLM_smul, smul_comm]
    refine ((hasFDerivAt_const_sub_sq rTargetMc hdCMc).const_mul ηMc).congr_fderiv ?_
    rw [← noumComplexInnerCLM_smul]
  have hdAll := (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hdUni j).add hdMc
  simp_rw [noumP5Objective_def]
  refine hdAll.congr_fderiv ?_
  rw [← noumComplexInnerCLM_sum, ← noumComplexInnerCLM_add]
  congr 1
  have hnum_ne : noumLambdaNum a γ σnSq P α rTarget fBar v ≠ 0 :=
    (noumLambdaNum_pos a γ σnSq P α rTarget fBar v).ne'
  have hlam_eq := noumLambda_mul_noumLambdaDen a γ σnSq P α rTarget rTargetMc ηMc fBar v
  rw [noumMatrixAKkt_def, noumMatrixBKkt_def, Matrix.smul_mulVec, Matrix.smul_mulVec,
    smul_smul (noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v), hlam_eq, ← smul_sub,
    smul_smul (-(4 / (Real.log 2 * noumLambdaNum a γ σnSq P α rTarget fBar v)))]
  have hscalar : -(4 / (Real.log 2 * noumLambdaNum a γ σnSq P α rTarget fBar v)) *
      noumLambdaNum a γ σnSq P α rTarget fBar v = -(4 / Real.log 2) := by
    field_simp [hnum_ne]
  rw [hscalar, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec,
    add_sub_add_comm, smul_add, ← Finset.sum_sub_distrib, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    ext p
    simp only [gP, gC, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul]
    push_cast
    ring
  · ext p
    simp only [gC, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul]
    push_cast
    ring

/-- Uninverted generalized-eigenproblem form of the first-order precoder KKT condition:
$\nabla_{\bar{\mathbf{f}}} f(\bar{\mathbf{f}}, \mathbf{v}) = 0$ if and only if
$\mathbf{A}(\bar{\mathbf{f}}, \mathbf{v})\bar{\mathbf{f}} =
\lambda(\bar{\mathbf{f}}, \mathbf{v})\mathbf{B}(\bar{\mathbf{f}}, \mathbf{v})\bar{\mathbf{f}}$
(Appendix A, Eq. (62), ). -/
theorem noumKktPrecoder_uninverted_iff [NeZero K]
    (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) {α : ℝ} (hα : α ≠ 0)
    (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) (v : Fin (K + 1) → ℝ) :
    fderiv ℝ (fun x ↦ noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc x v) fBar = 0 ↔
      (noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec fBar =
        (noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v : ℂ) •
          (noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec fBar := by
  rw [(hasFDerivAt_noumP5Objective_precoder a γ σnSq P hα hγ hσ hP rTarget rTargetMc ηMc hf
    v).fderiv, noumComplexInnerCLM_eq_zero_iff]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnum : 0 < noumLambdaNum a γ σnSq P α rTarget fBar v :=
    noumLambdaNum_pos a γ σnSq P α rTarget fBar v
  have hc : -(4 / (Real.log 2 * noumLambdaNum a γ σnSq P α rTarget fBar v)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (by norm_num) (mul_pos hlog2 hnum).ne')
  rw [smul_eq_zero_iff_right hc, sub_eq_zero]
  rfl

/-- **Lemma 1** (, Eq. (38a) , Appendix A Eq. (63)
): the first-order KKT stationarity condition of Problem $\mathscr{P}_5$
with respect to $\bar{\mathbf{f}}$ holds if and only if
$\mathbf{B}(\bar{\mathbf{f}}, \mathbf{v})^{-1}\mathbf{A}(\bar{\mathbf{f}}, \mathbf{v})
\bar{\mathbf{f}} = \lambda(\bar{\mathbf{f}}, \mathbf{v})\bar{\mathbf{f}}$. -/
theorem noumKktPrecoder_iff [NeZero K]
    (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) {α : ℝ} (hα : 0 < α)
    (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 ≤ rTargetMc) (hηMc : 0 ≤ ηMc)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) (v : Fin (K + 1) → ℝ) :
    fderiv ℝ (fun x ↦ noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc x v) fBar = 0 ↔
      ((noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
        noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec fBar =
        (noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v : ℂ) • fBar := by
  rw [noumKktPrecoder_uninverted_iff a γ σnSq P hα.ne' hγ hσ hP rTarget rTargetMc ηMc hf v]
  set A := noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v
  set B := noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v
  set lam : ℂ := (noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v : ℂ)
  have hBunit : IsUnit B :=
    isUnit_noumMatrixBKkt a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc hf v
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hBunit
  constructor
  · intro hAB
    rw [← Matrix.mulVec_mulVec, hAB, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul B hBdet, Matrix.one_mulVec]
  · intro hBA
    have hmul := congrArg B.mulVec hBA
    rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B hBdet, Matrix.one_mul,
      Matrix.mulVec_smul] at hmul

end PrecoderKkt

end Papers.arxiv_2408_02872

end
