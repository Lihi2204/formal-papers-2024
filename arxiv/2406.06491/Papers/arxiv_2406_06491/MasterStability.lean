module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Culp, Wilten Nicola, "Input Driven
   Synchronization of Chaotic Neural Networks with Analyticaly Determined Conditional Lyapunov
   Exponents", arXiv:2406.06491 (v1), https://arxiv.org/abs/2406.06491v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2406_06491.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Master-Stability-Function Decoupling and Conditional Lyapunov Spectrum

This module formalizes Subsection 2.1 ("Derivation of the Lyapunov Spectrum of $x_s(t)$") and the
conditional Lyapunov exponent formula of `arXiv:2406.06491v1` (Jordan Culp and
Wilten Nicola, *Input Driven Synchronization of Chaotic Neural Networks with Analyticaly Determined
Conditional Lyapunov Exponents*):

- Exact nonlinear perturbation dynamics around the synchronous trajectory $x_s(t)$ under exact
  row-balance $\sum_{j=1}^N \omega_{ij} = 0$, together with the exact Fréchet derivative of
  `rnnCommonField` at `syncVec N (x_s t)` identifying the leading-order variational equation
  $\dot{\epsilon} = (-I_N + \phi'(x_s(t))\omega)\epsilon$ and its $o(\|\epsilon\|)$ Taylor
  remainder.
- Complex diagonalization decoupling into $N$ scalar master-stability-function
  eigenmode equations $\dot{\eta}_i = (-1 + \lambda_i \phi'(x_s(t)))\eta_i$ under both similarity
  conventions $\omega = P^{-1}\mathrm{diag}(\lambda)P$ ($\eta = P\epsilon$) and
  $\omega = Q\mathrm{diag}(\lambda)Q^{-1}$ ($\eta = Q^{-1}\epsilon$).
- Global existence, uniqueness, and amplitude formulas for real and complex scalar MSF blocks,
  complex-conjugate mode pairs $\mu \pm i\kappa$, and the $2 \times 2$ real
  MSF block system.
- Analytical conditional Lyapunov exponents $l_i = -1 + \mu_i q$ for real modes,
  complex modes, and $2 \times 2$ conjugate blocks, longitudinal row-balanced eigenvalue analysis,
  and a concrete $N = 2$ symmetric row-balanced counterexample showing $0$ need not belong to the
  conditional Lyapunov spectrum.
- Periodic Cesàro time-averaging $q = \nu \int_0^{\nu^{-1}} \phi'(x_s(s))\,ds$
  for $\nu^{-1}$-periodic synchronous trajectories.

## Main declarations

* `Papers.arxiv_2406_06491.hasDerivAt_syncVec_add_iff`,
  `Papers.arxiv_2406_06491.hasFDerivAt_rnnCommonField_syncVec`,
  `Papers.arxiv_2406_06491.rnnCommonField_syncVec_add_sub_variationalMatrix_isLittleO`:
  nonlinear perturbation ODE and Fréchet linearization around `syncVec N (x_s t)`.
* `Papers.arxiv_2406_06491.hasDerivAt_variationalMatrix_iff_modal`,
  `Papers.arxiv_2406_06491.hasDerivAt_variationalMatrix_iff_inv_modal`: complex eigenmode
  decoupling.
* `Papers.arxiv_2406_06491.hasDerivAt_realMode_iff`,
  `Papers.arxiv_2406_06491.hasDerivAt_complexMode_iff`,
  `Papers.arxiv_2406_06491.norm_complexMode_eq_msfAmplitude_mul`: global scalar MSF solutions.
* `Papers.arxiv_2406_06491.hasDerivAt_conjPair_sum_sub_div_I`,
  `Papers.arxiv_2406_06491.hasDerivAt_msfBlockMatrix_iff`,
  `Papers.arxiv_2406_06491.sqrt_sq_add_sq_eq_msfAmplitude_mul`: complex-conjugate mode reduction
  and exact $2 \times 2$ real MSF block solutions.
* `Papers.arxiv_2406_06491.tendsto_inv_mul_log_msfAmplitude`,
  `Papers.arxiv_2406_06491.tendsto_inv_mul_log_abs_realMode`,
  `Papers.arxiv_2406_06491.tendsto_inv_mul_log_norm_complexBlock`,
  `Papers.arxiv_2406_06491.IsRowBalanced.hasEigenvalue_zero`,
  `Papers.arxiv_2406_06491.rowBalanced_two_condLyapunovExp_ne_zero`: conditional Lyapunov
  spectrum and longitudinal mode discrepancy witness.
* `Papers.arxiv_2406_06491.hasTimeAvgDeriv_of_periodic`,
  `Papers.arxiv_2406_06491.hasTimeAvgDeriv_of_periodic_of_continuous`: periodic Cesàro time
  average.

## Source correspondence

* `manuscript.tex` (`arXiv:2406.06491v1`):
  - Conditional Lyapunov spectrum `\label{mr1}` and finite-time approximation (lines 87–95):
    `inv_mul_log_msfAmplitude_eq`, `tendsto_inv_mul_log_msfAmplitude`.
  - Perturbation expansion and variational matrix equation (lines 105–120):
    `hasDerivAt_syncVec_add_iff`, `hasFDerivAt_rnnCommonField_syncVec`,
    `rnnCommonField_syncVec_add_sub_variationalMatrix_isLittleO`.
  - Diagonalization decoupling `\label{msf0}` (lines 121–133):
    `hasDerivAt_variationalMatrix_iff_modal`, `hasDerivAt_variationalMatrix_iff_inv_modal`.
  - Scalar MSF solution `\label{msfs1}` (lines 134–136): `hasDerivAt_realMode_iff`,
    `eq_msfAmplitude_mul_of_hasDerivAt_realMode`, `hasDerivAt_complexMode_iff`,
    `norm_complexMode_eq_msfAmplitude_mul`.
  - Conjugate-pair system and $2 \times 2$ real MSF block `\label{bs2}`,
    `\label{msfs3}` (lines 140–171): `hasDerivAt_conjPair_sum_sub_div_I`,
    `hasDerivAt_msfBlockMatrix_of_conjMode`, `hasDerivAt_msfBlockMatrix_iff`,
    `sqrt_sq_add_sq_eq_msfAmplitude_mul`.
  - Asymptotic log-amplitude limits and spectrum (lines 173–181):
    `tendsto_inv_mul_log_abs_realMode`, `tendsto_inv_mul_log_norm_complexMode`,
    `tendsto_inv_mul_log_norm_complexBlock`, `IsRowBalanced.hasEigenvalue_zero`,
    `rowBalanced_two_condLyapunovExp_ne_zero`.
  - Periodic Cesàro average `\label{osc1}` (lines 183–186): `hasTimeAvgDeriv_of_periodic`,
    `hasTimeAvgDeriv_of_periodic_of_continuous`.
  - Notation and generality notes: line 106 prints $\dot{x}_i = x_s(t) + \epsilon_i(t)$ as a
    typographical slip for the state decomposition $x_i(t) = x_s(t) + \epsilon_i(t)$
    differentiated on line 110; lines 123 and 125 pair $\omega = P^{-1}DP$ with
    $\eta = P^{-1}\epsilon$, whereas $\eta = P\epsilon$ decouples $\omega = P^{-1}DP$ and
    $\eta = Q^{-1}\epsilon$ decouples $\omega = QDQ^{-1}$ (both formalized above); line 176
    restricts the limit formula to $\mu_i \neq 0$, whereas `tendsto_inv_mul_log_msfAmplitude` holds
    for all $\mu_i \in \mathbb{R}$.

## Formalization Notes

* Line 180 (`arXiv:2406.06491v1`) lists $l_0 = 0$ in the conditional Lyapunov spectrum. Because
  the network is driven by an external input $c(t)$ with leak $-x_i$, the row-balanced
  longitudinal eigenvector $\mathbf{1} = (1, \dots, 1)^\top$ of $\omega$ has eigenvalue
  $\lambda_0 = 0$ and conditional Lyapunov exponent $l_0 = -1 + 0 \cdot q = -1 \neq 0$;
  `rowBalanced_two_condLyapunovExp_ne_zero` exhibits an explicit $N = 2$ symmetric row-balanced
  counterexample whose conditional Lyapunov exponents lie in $\{-1, -3\}$. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_06491

open Filter MeasureTheory
open scoped Matrix Topology

/-! ### Subsection 1: Nonlinear Perturbation Equation and Fréchet Linearization -/

private lemma rnnCommonField_syncVec_eq {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    (hω : IsRowBalanced ω) (φ c : ℝ → ℝ) (t s : ℝ) :
    rnnCommonField ω φ c t (syncVec N s) = syncVec N (-s + c t) := by
  ext i
  simp [rnnCommonField_apply, syncVec_apply, ← Finset.sum_mul, hω.sum_eq_zero i]

/-- Under exact row-balance $\sum_j \omega_{ij} = 0$ and the synchronous scalar ODE
$\dot{x}_s(t) = -x_s(t) + c(t)$, a perturbed state $x(t) = x_s(t)\mathbf{1} + \epsilon(t)$
satisfies the common-input RNN ODE $\dot{x} = -x + \omega \phi(x) + c(t)\mathbf{1}$ at time $t$ if
and only if the perturbation $\epsilon$ satisfies the exact nonlinear difference ODE
$\dot{\epsilon}_i(t) = -\epsilon_i(t) + \sum_{j=1}^N \omega_{ij}(\phi(x_s(t) + \epsilon_j(t)) -
\phi(x_s(t)))$. -/
theorem hasDerivAt_syncVec_add_iff {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    (hω : IsRowBalanced ω) {φ c x_s : ℝ → ℝ} {ε : ℝ → Fin N → ℝ} {t : ℝ}
    (hxs : HasDerivAt x_s (-x_s t + c t) t) :
    HasDerivAt (fun s ↦ syncVec N (x_s s) + ε s)
        (rnnCommonField ω φ c t (syncVec N (x_s t) + ε t)) t ↔
      HasDerivAt ε
        (fun i ↦ -ε t i + ∑ j : Fin N, ω i j * (φ (x_s t + ε t j) - φ (x_s t))) t := by
  have hsync : HasDerivAt (fun s ↦ syncVec N (x_s s)) (syncVec N (-x_s t + c t)) t :=
    hasDerivAt_pi.mpr fun _ ↦ by simpa only [syncVec_apply] using hxs
  have hrhs : rnnCommonField ω φ c t (syncVec N (x_s t) + ε t) =
      syncVec N (-x_s t + c t) +
        fun i ↦ -ε t i + ∑ j : Fin N, ω i j * (φ (x_s t + ε t j) - φ (x_s t)) := by
    ext i
    have hsum : ∑ j : Fin N, ω i j * (φ (x_s t + ε t j) - φ (x_s t)) =
        ∑ j : Fin N, ω i j * φ (x_s t + ε t j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hω.sum_eq_zero i, zero_mul,
        sub_zero]
    simp only [rnnCommonField_apply, Pi.add_apply, syncVec_apply, hsum]
    ring
  rw [hrhs]
  constructor
  · intro h
    have hsub : ((fun s ↦ syncVec N (x_s s) + ε s) - fun s ↦ syncVec N (x_s s)) = ε := by
      ext s i; simp
    simpa only [hsub, add_sub_cancel_left] using h.sub hsync
  · exact fun h ↦ hsync.add h

/-- Exact Fréchet derivative of the common-input RNN vector field `rnnCommonField ω φ c t` at the
spatially homogeneous state `syncVec N (x_s t)`: when $\phi$ is differentiable at $x_s(t)$, its
linearization is multiplication by `variationalMatrix ω φ x_s t`
($-I_N + \phi'(x_s(t))\omega$). -/
theorem hasFDerivAt_rnnCommonField_syncVec {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (φ c x_s : ℝ → ℝ) (t : ℝ) (hφ : DifferentiableAt ℝ φ (x_s t)) :
    HasFDerivAt (rnnCommonField ω φ c t)
      (LinearMap.toContinuousLinearMap (variationalMatrix ω φ x_s t).mulVecLin)
      (syncVec N (x_s t)) := by
  let proj : Fin N → (Fin N → ℝ) →L[ℝ] ℝ :=
    fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j
  have hpi : HasFDerivAt (rnnCommonField ω φ c t)
      (ContinuousLinearMap.pi fun i ↦
        (-proj i + ∑ j : Fin N, (ω i j * deriv φ (x_s t)) • proj j) + 0)
      (syncVec N (x_s t)) := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have hproj : ∀ j : Fin N, HasFDerivAt (fun x : Fin N → ℝ ↦ ω i j * φ (x j))
        ((ω i j * deriv φ (x_s t)) • proj j) (syncVec N (x_s t)) := fun j ↦ by
      have hφj : HasFDerivAt φ (ContinuousLinearMap.toSpanSingleton ℝ (deriv φ (x_s t)))
          (proj j (syncVec N (x_s t))) := by
        simpa [proj, syncVec_apply] using hφ.hasDerivAt.hasFDerivAt
      have h1 := HasFDerivAt.comp (syncVec N (x_s t)) hφj (proj j).hasFDerivAt
      refine (h1.const_mul (ω i j)).congr_fderiv ?_
      ext v; simp [proj, mul_comm, mul_left_comm]
    have hsum : HasFDerivAt (fun x : Fin N → ℝ ↦ ∑ j : Fin N, ω i j * φ (x j))
        (∑ j : Fin N, (ω i j * deriv φ (x_s t)) • proj j) (syncVec N (x_s t)) :=
      (HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hproj j).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by simp)
    exact (((proj i).hasFDerivAt.neg.add hsum).add
      (hasFDerivAt_const (c t) (syncVec N (x_s t)))).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [proj, rnnCommonField_apply])
  refine hpi.congr_fderiv ?_
  ext ε i
  simp only [proj, ContinuousLinearMap.pi_apply, add_apply, neg_apply,
    ContinuousLinearMap.proj_apply, sum_apply, smul_apply, smul_eq_mul, add_zero,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, variationalMatrix_mulVec_apply,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Taylor expansion of the common-input RNN vector field around a row-balanced synchronous state:
subtracting the synchronous drift `syncVec N (-x_s t + c t)` and the linear variational term
`variationalMatrix ω φ x_s t *ᵥ ε` leaves a remainder that is $o(\|\epsilon\|)$ as
$\epsilon \to 0$. -/
theorem rnnCommonField_syncVec_add_sub_variationalMatrix_isLittleO {N : ℕ}
    {ω : Matrix (Fin N) (Fin N) ℝ} (hω : IsRowBalanced ω) {φ c x_s : ℝ → ℝ} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ (x_s t)) :
    (fun ε : Fin N → ℝ ↦
      rnnCommonField ω φ c t (syncVec N (x_s t) + ε) - syncVec N (-x_s t + c t) -
        variationalMatrix ω φ x_s t *ᵥ ε) =o[𝓝 0] id := by
  have hf := (hasFDerivAt_rnnCommonField_syncVec ω φ c x_s t hφ).isLittleO
  have hcomp : Tendsto (fun ε : Fin N → ℝ ↦ syncVec N (x_s t) + ε) (𝓝 0)
      (𝓝 (syncVec N (x_s t))) := by
    simpa using (tendsto_const_nhds (x := syncVec N (x_s t))).add (tendsto_id (x := 𝓝 0))
  refine ((hf.comp_tendsto hcomp).congr' (Eventually.of_forall fun ε ↦ ?_)
    (Eventually.of_forall fun ε ↦ by simp)).trans_isBigO (Asymptotics.isBigO_refl id (𝓝 0))
  simp [rnnCommonField_syncVec_eq hω φ c t (x_s t)]

/-! ### Subsection 2: Complex Diagonalization and Eigenmode Decoupling -/

private lemma hasDerivAt_ofReal_iff {g : ℝ → ℝ} {g' t : ℝ} :
    HasDerivAt (fun s ↦ (g s : ℂ)) (g' : ℂ) t ↔ HasDerivAt g g' t := by
  constructor
  · intro h
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using!
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  · exact HasDerivAt.ofReal_comp

private lemma hasDerivAt_mulVec_complex {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    {f : ℝ → Fin N → ℂ} {f' : Fin N → ℂ} {t : ℝ}
    (hf : ∀ j : Fin N, HasDerivAt (fun s ↦ f s j) (f' j) t) (i : Fin N) :
    HasDerivAt (fun s ↦ (M *ᵥ f s) i) ((M *ᵥ f') i) t := by
  simp only [Matrix.mulVec, dotProduct]
  have hsum := HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ (hf j).const_mul (M i j)
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp)

/-- Complex eigenmode decoupling for $\omega_{\mathbb{C}} = P^{-1}\mathrm{diag}
(\lambda)P$: a real perturbation $\epsilon : \mathbb{R} \to \mathrm{Fin}\,N \to \mathbb{R}$
satisfies the variational equation $\dot{\epsilon}(t) = (-I_N + \phi'(x_s(t))\omega)\epsilon(t)$ if
and only if each modal coordinate $\eta_i(s) = (P \epsilon_{\mathbb{C}}(s))_i$ satisfies the
decoupled scalar MSF equation $\dot{\eta}_i(t) = (-1 + \lambda_i \phi'(x_s(t)))\eta_i(t)$. -/
theorem hasDerivAt_variationalMatrix_iff_modal {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {P : (Matrix (Fin N) (Fin N) ℂ)ˣ} {eig : Fin N → ℂ}
    (hP : ω.map Complex.ofReal = P⁻¹.val * Matrix.diagonal eig * P.val)
    {φ x_s : ℝ → ℝ} {ε : ℝ → Fin N → ℝ} {t : ℝ} :
    HasDerivAt ε (variationalMatrix ω φ x_s t *ᵥ ε t) t ↔
      ∀ i : Fin N,
        HasDerivAt (fun s ↦ (P.val *ᵥ fun j ↦ (ε s j : ℂ)) i)
          ((-1 + eig i * Complex.ofReal (deriv φ (x_s t))) *
            (P.val *ᵥ fun j ↦ (ε t j : ℂ)) i) t := by
  let d : ℂ := Complex.ofReal (deriv φ (x_s t))
  let εC : ℝ → Fin N → ℂ := fun s j ↦ (ε s j : ℂ)
  let vC : Fin N → ℂ := fun j ↦ ((variationalMatrix ω φ x_s t *ᵥ ε t) j : ℂ)
  let η : ℝ → Fin N → ℂ := fun s ↦ P.val *ᵥ εC s
  let w : Fin N → ℂ := fun i ↦ (-1 + eig i * d) * η t i
  have hvC_eq : vC = (-1 + d • ω.map Complex.ofReal) *ᵥ εC t := by
    ext i
    dsimp only [vC, d, εC]
    rw [variationalMatrix_mulVec_apply, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec]
    simp [Matrix.mulVec, dotProduct]
  have hPw : P.val *ᵥ vC = w := by
    have hdiag : P.val *ᵥ vC = (-1 + d • Matrix.diagonal eig) *ᵥ η t := by
      rw [hvC_eq, hP, Matrix.mulVec_mulVec]
      have hmat : P.val * (-1 + d • (P⁻¹.val * Matrix.diagonal eig * P.val)) =
          (-1 + d • Matrix.diagonal eig) * P.val := by
        simp [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc]
      rw [hmat, ← Matrix.mulVec_mulVec]
    ext i
    have hi := congr_fun hdiag i
    simp only [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_diagonal, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi
    rw [hi]; dsimp only [w]; ring
  rw [hasDerivAt_pi]
  constructor
  · intro hε i
    have hmul := hasDerivAt_mulVec_complex P.val (fun j ↦ hasDerivAt_ofReal_iff.mpr (hε j)) i
    rwa [hPw] at hmul
  · intro hη j
    apply hasDerivAt_ofReal_iff.mp
    have hinv := hasDerivAt_mulVec_complex P⁻¹.val hη j
    have hfun : (fun s ↦ (P⁻¹.val *ᵥ η s) j) = fun s ↦ εC s j := by
      ext s; simp [η, Matrix.mulVec_mulVec]
    have hval : (P⁻¹.val *ᵥ w) j = vC j := by
      rw [← hPw, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    rwa [hfun, hval] at hinv

/-- Dual similarity convention matching $\omega_{\mathbb{C}} =
Q\mathrm{diag}(\lambda)Q^{-1}$ and $\eta = Q^{-1}\epsilon_{\mathbb{C}}$: the variational equation
holds if and only if each coordinate $(Q^{-1}\epsilon_{\mathbb{C}})_i$ satisfies
$\dot{\eta}_i(t) = (-1 + \lambda_i \phi'(x_s(t)))\eta_i(t)$. -/
theorem hasDerivAt_variationalMatrix_iff_inv_modal {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {Q : (Matrix (Fin N) (Fin N) ℂ)ˣ} {eig : Fin N → ℂ}
    (hQ : ω.map Complex.ofReal = Q.val * Matrix.diagonal eig * Q⁻¹.val)
    {φ x_s : ℝ → ℝ} {ε : ℝ → Fin N → ℝ} {t : ℝ} :
    HasDerivAt ε (variationalMatrix ω φ x_s t *ᵥ ε t) t ↔
      ∀ i : Fin N,
        HasDerivAt (fun s ↦ (Q⁻¹.val *ᵥ fun j ↦ (ε s j : ℂ)) i)
          ((-1 + eig i * Complex.ofReal (deriv φ (x_s t))) *
            (Q⁻¹.val *ᵥ fun j ↦ (ε t j : ℂ)) i) t :=
  hasDerivAt_variationalMatrix_iff_modal (P := Q⁻¹) (by simpa using hQ)

/-! ### Subsection 3: Exact Global Solutions of Scalar MSF Blocks -/

private lemma hasDerivAt_integral_deriv {φ x_s : ℝ → ℝ}
    (hf : Continuous (fun s ↦ deriv φ (x_s s))) (t : ℝ) :
    HasDerivAt (fun u ↦ ∫ s in 0..u, deriv φ (x_s s)) (deriv φ (x_s t)) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    (hf.stronglyMeasurableAtFilter volume (𝓝 t)) hf.continuousAt

private lemma eq_const_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : ∀ t : ℝ, HasDerivAt g 0 t) (t : ℝ) : g t = g 0 :=
  is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun s ↦ (hg s).differentiableAt)
    (fun s ↦ (hg s).hasFDerivAt.fderiv.trans (by ext; simp)) t 0

/-- Exact global solution and uniqueness for a real scalar MSF block: when
$s \mapsto \phi'(x_s(s))$ is continuous, $\eta : \mathbb{R} \to \mathbb{R}$ solves
$\dot{\eta}(t) = (-1 + \lambda \phi'(x_s(t)))\eta(t)$ on all of $\mathbb{R}$ if and only if
$\eta(t) = \exp\bigl(-t + \lambda \int_0^t \phi'(x_s(s))\,ds\bigr)\eta(0)$ for all $t$. -/
theorem hasDerivAt_realMode_iff {φ x_s : ℝ → ℝ} (hf : Continuous (fun s ↦ deriv φ (x_s s)))
    (lam : ℝ) (η : ℝ → ℝ) :
    (∀ t : ℝ, HasDerivAt η ((-1 + lam * deriv φ (x_s t)) * η t) t) ↔
      ∀ t : ℝ, η t = Real.exp (-t + lam * ∫ s in 0..t, deriv φ (x_s s)) * η 0 := by
  let ψ : ℝ → ℝ := fun t ↦ -t + lam * ∫ s in 0..t, deriv φ (x_s s)
  have hψ : ∀ t : ℝ, HasDerivAt ψ (-1 + lam * deriv φ (x_s t)) t := fun t ↦
    (hasDerivAt_id t).neg.add ((hasDerivAt_integral_deriv hf t).const_mul lam)
  constructor
  · intro hη t
    have hprod : ∀ s : ℝ, HasDerivAt (fun u ↦ Real.exp (-ψ u) * η u) 0 s := fun s ↦
      ((hψ s).neg.exp.mul (hη s)).congr_deriv (by ring)
    have h0 := eq_const_of_hasDerivAt_zero hprod t
    simp only [ψ, intervalIntegral.integral_same, mul_zero, neg_zero, add_zero, Real.exp_zero,
      one_mul] at h0
    rw [← h0, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  · intro hsol t
    rw [funext hsol]
    simpa [mul_assoc, mul_comm, mul_left_comm] using ((hψ t).exp.mul_const (η 0))

/-- Amplitude form of the real scalar MSF block solution: every global solution satisfies
$\eta(t) = \mathrm{msfAmplitude}\,\lambda\,\phi\,x_s\,t \cdot \eta(0)$. -/
theorem eq_msfAmplitude_mul_of_hasDerivAt_realMode {φ x_s : ℝ → ℝ}
    (hf : Continuous (fun s ↦ deriv φ (x_s s))) {lam : ℝ} {η : ℝ → ℝ}
    (hη : ∀ t : ℝ, HasDerivAt η ((-1 + lam * deriv φ (x_s t)) * η t) t) (t : ℝ) :
    η t = msfAmplitude lam φ x_s t * η 0 := by
  rw [msfAmplitude_def]
  exact (hasDerivAt_realMode_iff hf lam η).mp hη t

/-- Exact global solution and uniqueness for a complex scalar MSF block: when
$s \mapsto \phi'(x_s(s))$ is continuous, $\eta : \mathbb{R} \to \mathbb{C}$ solves
$\dot{\eta}(t) = (-1 + \lambda \phi'(x_s(t)))\eta(t)$ on all of $\mathbb{R}$ if and only if
$\eta(t) = \exp\bigl(-t + \lambda \int_0^t \phi'(x_s(s))\,ds\bigr)\eta(0)$ for all $t$. -/
theorem hasDerivAt_complexMode_iff {φ x_s : ℝ → ℝ} (hf : Continuous (fun s ↦ deriv φ (x_s s)))
    (lam : ℂ) (η : ℝ → ℂ) :
    (∀ t : ℝ, HasDerivAt η ((-1 + lam * Complex.ofReal (deriv φ (x_s t))) * η t) t) ↔
      ∀ t : ℝ,
        η t =
          Complex.exp (-(t : ℂ) + lam * Complex.ofReal (∫ s in 0..t, deriv φ (x_s s))) * η 0 := by
  let ψ : ℝ → ℂ := fun t ↦ -(t : ℂ) + lam * Complex.ofReal (∫ s in 0..t, deriv φ (x_s s))
  have hψ : ∀ t : ℝ, HasDerivAt ψ (-1 + lam * Complex.ofReal (deriv φ (x_s t))) t := fun t ↦
    (hasDerivAt_id t).ofReal_comp.neg.add
      ((hasDerivAt_integral_deriv hf t).ofReal_comp.const_mul lam)
  constructor
  · intro hη t
    have hprod : ∀ s : ℝ, HasDerivAt (fun u ↦ Complex.exp (-ψ u) * η u) 0 s := fun s ↦
      ((hψ s).neg.cexp.mul (hη s)).congr_deriv (by ring)
    have h0 := eq_const_of_hasDerivAt_zero hprod t
    simp only [ψ, intervalIntegral.integral_same, Complex.ofReal_zero, mul_zero, neg_zero,
      add_zero, Complex.exp_zero, one_mul] at h0
    rw [← h0, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  · intro hsol t
    rw [funext hsol]
    simpa [mul_assoc, mul_comm, mul_left_comm] using ((hψ t).cexp.mul_const (η 0))

/-- Complex norm of any global scalar MSF solution: $\|\eta(t)\| = A_{\mathrm{Re}(\lambda)}(t)
\|\eta(0)\|$. -/
theorem norm_complexMode_eq_msfAmplitude_mul {φ x_s : ℝ → ℝ}
    (hf : Continuous (fun s ↦ deriv φ (x_s s))) {lam : ℂ} {η : ℝ → ℂ}
    (hη : ∀ t : ℝ, HasDerivAt η ((-1 + lam * Complex.ofReal (deriv φ (x_s t))) * η t) t)
    (t : ℝ) :
    ‖η t‖ = msfAmplitude lam.re φ x_s t * ‖η 0‖ := by
  rw [(hasDerivAt_complexMode_iff hf lam η).mp hη t, norm_mul, Complex.norm_exp, msfAmplitude_def]
  simp

/-! ### Subsection 4: Conjugate-Pair Reduction and $2 \times 2$ Real MSF Block -/

/-- Complex-conjugate eigenmode combination: if $\eta_+$ and $\eta_-$ satisfy the scalar MSF
equations for $\mu + i\kappa$ and $\mu - i\kappa$ at time $t$, then $\eta_1 = \eta_+ + \eta_-$ and
$\eta_2 = (\eta_+ - \eta_-) / i$ satisfy the coupled $2 \times 2$ block derivatives
$\dot{\eta}_1 = (-1 + \mu\phi'(x_s(t)))\eta_1 - \kappa\phi'(x_s(t))\eta_2$ and
$\dot{\eta}_2 = (-1 + \mu\phi'(x_s(t)))\eta_2 + \kappa\phi'(x_s(t))\eta_1$. -/
theorem hasDerivAt_conjPair_sum_sub_div_I {μ κ : ℝ} {φ x_s : ℝ → ℝ}
    {η_plus η_minus : ℝ → ℂ} {t : ℝ}
    (h_plus : HasDerivAt η_plus
      ((-1 + ((μ : ℂ) + Complex.I * (κ : ℂ)) * Complex.ofReal (deriv φ (x_s t))) * η_plus t) t)
    (h_minus : HasDerivAt η_minus
      ((-1 + ((μ : ℂ) - Complex.I * (κ : ℂ)) * Complex.ofReal (deriv φ (x_s t))) * η_minus t) t) :
    HasDerivAt (fun s ↦ η_plus s + η_minus s)
        ((-1 + (μ : ℂ) * Complex.ofReal (deriv φ (x_s t))) * (η_plus t + η_minus t) -
          (κ : ℂ) * Complex.ofReal (deriv φ (x_s t)) * ((η_plus t - η_minus t) / Complex.I)) t ∧
      HasDerivAt (fun s ↦ (η_plus s - η_minus s) / Complex.I)
        ((-1 + (μ : ℂ) * Complex.ofReal (deriv φ (x_s t))) *
            ((η_plus t - η_minus t) / Complex.I) +
          (κ : ℂ) * Complex.ofReal (deriv φ (x_s t)) * (η_plus t + η_minus t)) t := by
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  constructor
  · refine (h_plus.add h_minus).congr_deriv ?_
    field_simp [hI]
    linear_combination (κ : ℂ) * Complex.ofReal (deriv φ (x_s t)) * (η_plus t - η_minus t) *
      Complex.I_sq
  · refine ((h_plus.sub h_minus).div_const Complex.I).congr_deriv ?_
    field_simp [hI]
    ring

/-- Real $2 \times 2$ MSF block ODE induced by a complex mode $\eta_+$ and its
complex conjugate $\overline{\eta_+}$: the real pair
$\eta(s) = (\mathrm{Re}(\eta_+(s) + \overline{\eta_+(s)}),
\mathrm{Re}((\eta_+(s) - \overline{\eta_+(s)}) / i))$ satisfies
$\dot{\eta}(t) = \mathrm{msfBlockMatrix}\,\mu\,\kappa\,\phi\,x_s\,t \cdot \eta(t)$. -/
theorem hasDerivAt_msfBlockMatrix_of_conjMode {μ κ : ℝ} {φ x_s : ℝ → ℝ}
    {η_plus : ℝ → ℂ} {t : ℝ}
    (h_plus : HasDerivAt η_plus
      ((-1 + ((μ : ℂ) + Complex.I * (κ : ℂ)) * Complex.ofReal (deriv φ (x_s t))) * η_plus t) t) :
    let η : ℝ → Fin 2 → ℝ := fun s i ↦
      if i = 0 then (η_plus s + star (η_plus s)).re
      else ((η_plus s - star (η_plus s)) / Complex.I).re
    HasDerivAt η (msfBlockMatrix μ κ φ x_s t *ᵥ η t) t := by
  intro η
  have h_minus : HasDerivAt (fun s ↦ star (η_plus s))
      ((-1 + ((μ : ℂ) - Complex.I * (κ : ℂ)) * Complex.ofReal (deriv φ (x_s t))) *
        star (η_plus t)) t := by
    have hconj := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h_plus
    refine hconj.congr_deriv ?_
    simp [sub_eq_add_neg, mul_comm Complex.I]
  obtain ⟨h₁, h₂⟩ := hasDerivAt_conjPair_sum_sub_div_I h_plus h_minus
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h₁).congr_deriv
      (show _ = (msfBlockMatrix μ κ φ x_s t *ᵥ η t) 0 by
        simp only [RCLike.star_def, Complex.div_I, mul_neg, sub_neg_eq_add, Complex.reCLM_apply,
          Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.one_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, Complex.conj_re, Complex.add_im, Complex.neg_im,
          Complex.one_im, neg_zero, Complex.mul_im, zero_mul, add_zero, Complex.conj_im,
          add_neg_cancel, Complex.sub_re, sub_self, Complex.I_re, Complex.sub_im, Complex.I_im,
          mul_one, zero_sub, neg_add_rev, Fin.isValue, neg_neg, msfBlockMatrix_mulVec_zero,
          ↓reduceIte, one_ne_zero, η]
        ring)
    simpa only [Function.comp_def, Complex.reCLM_apply, η, ite_true] using! hre
  · have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h₂).congr_deriv
      (show _ = (msfBlockMatrix μ κ φ x_s t *ᵥ η t) 1 by
        simp only [RCLike.star_def, Complex.div_I, mul_neg, Complex.reCLM_apply, Complex.add_re,
          Complex.neg_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, Complex.sub_re, Complex.conj_re, sub_self, Complex.I_re,
          Complex.sub_im, Complex.conj_im, sub_neg_eq_add, Complex.I_im, mul_one, zero_sub,
          neg_add_rev, Complex.add_im, Complex.neg_im, Complex.one_im, neg_zero, Complex.mul_im,
          zero_mul, add_zero, add_neg_cancel, Fin.isValue, neg_neg, msfBlockMatrix_mulVec_one,
          one_ne_zero, ↓reduceIte, η]
        ring)
    simpa only [Function.comp_def, Complex.reCLM_apply, η, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_zero, ite_false] using! hre

private lemma hasDerivAt_ofReal_add_I_mul_iff {f g : ℝ → ℝ} {f' g' t : ℝ} :
    HasDerivAt (fun s ↦ (f s : ℂ) + Complex.I * (g s : ℂ)) ((f' : ℂ) + Complex.I * (g' : ℂ)) t ↔
      HasDerivAt f f' t ∧ HasDerivAt g g' t := by
  constructor
  · intro h
    exact ⟨by simpa [Function.comp_def] using! Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h,
      by simpa [Function.comp_def] using! Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h⟩
  · rintro ⟨hf, hg⟩
    exact hf.ofReal_comp.add (hg.ofReal_comp.const_mul Complex.I)

/-- Exact global solution and uniqueness for the $2 \times 2$ real MSF block system: when $s
\mapsto \phi'(x_s(s))$ is continuous,
$\eta : \mathbb{R} \to \mathrm{Fin}\,2 \to \mathbb{R}$ solves
$\dot{\eta}(t) = \mathrm{msfBlockMatrix}\,\mu\,\kappa\,\phi\,x_s\,t \cdot \eta(t)$ on $\mathbb{R}$
if and only if $\eta_0(t)$ and $\eta_1(t)$ are given by the damped harmonic rotation formulas with
amplitude `msfAmplitude μ φ x_s t` and phase $\kappa \int_0^t \phi'(x_s(s))\,ds$. -/
theorem hasDerivAt_msfBlockMatrix_iff {φ x_s : ℝ → ℝ}
    (hf : Continuous (fun s ↦ deriv φ (x_s s))) (μ κ : ℝ) (η : ℝ → Fin 2 → ℝ) :
    (∀ t : ℝ, HasDerivAt η (msfBlockMatrix μ κ φ x_s t *ᵥ η t) t) ↔
      ∀ t : ℝ,
        η t 0 = msfAmplitude μ φ x_s t *
            (η 0 0 * Real.cos (κ * ∫ s in 0..t, deriv φ (x_s s)) -
              η 0 1 * Real.sin (κ * ∫ s in 0..t, deriv φ (x_s s))) ∧
          η t 1 = msfAmplitude μ φ x_s t *
            (η 0 1 * Real.cos (κ * ∫ s in 0..t, deriv φ (x_s s)) +
              η 0 0 * Real.sin (κ * ∫ s in 0..t, deriv φ (x_s s))) := by
  let z : ℝ → ℂ := fun t ↦ (η t 0 : ℂ) + Complex.I * (η t 1 : ℂ)
  let lam : ℂ := (μ : ℂ) + Complex.I * (κ : ℂ)
  have hstep1 : (∀ t : ℝ, HasDerivAt η (msfBlockMatrix μ κ φ x_s t *ᵥ η t) t) ↔
      ∀ t : ℝ, HasDerivAt z ((-1 + lam * Complex.ofReal (deriv φ (x_s t))) * z t) t := by
    refine forall_congr' fun t ↦ ?_
    rw [hasDerivAt_pi, Fin.forall_fin_two, ← hasDerivAt_ofReal_add_I_mul_iff]
    have hrhs : (((msfBlockMatrix μ κ φ x_s t *ᵥ η t) 0 : ℝ) : ℂ) +
        Complex.I * (((msfBlockMatrix μ κ φ x_s t *ᵥ η t) 1 : ℝ) : ℂ) =
        (-1 + lam * Complex.ofReal (deriv φ (x_s t))) * z t := by
      rw [msfBlockMatrix_mulVec_zero, msfBlockMatrix_mulVec_one]
      push_cast; dsimp only [lam, z]
      linear_combination -(κ : ℂ) * Complex.ofReal (deriv φ (x_s t)) * (η t 1 : ℂ) * Complex.I_sq
    rw [hrhs]
  rw [hstep1, hasDerivAt_complexMode_iff hf lam z]
  refine forall_congr' fun t ↦ ?_
  let θ : ℝ := κ * ∫ s in 0..t, deriv φ (x_s s)
  have hexp :
      Complex.exp (-(t : ℂ) + lam * Complex.ofReal (∫ s in 0..t, deriv φ (x_s s))) * z 0 =
        ((msfAmplitude μ φ x_s t * (η 0 0 * Real.cos θ - η 0 1 * Real.sin θ) : ℝ) : ℂ) +
          Complex.I *
            ((msfAmplitude μ φ x_s t * (η 0 1 * Real.cos θ + η 0 0 * Real.sin θ) : ℝ) : ℂ) := by
    have harg : -(t : ℂ) + lam * Complex.ofReal (∫ s in 0..t, deriv φ (x_s s)) =
        ((-t + μ * ∫ s in 0..t, deriv φ (x_s s) : ℝ) : ℂ) + (θ : ℂ) * Complex.I := by
      dsimp only [lam, θ]; push_cast; ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, ← msfAmplitude_def, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [z, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add]
    linear_combination (msfAmplitude μ φ x_s t : ℂ) * (η 0 1 : ℂ) * (Real.sin θ : ℂ) *
      Complex.I_sq
  rw [hexp]
  refine ⟨fun hz ↦ ?_, fun ⟨h0, h1⟩ ↦ by dsimp only [z]; rw [h0, h1]⟩
  have hre := congr_arg Complex.re hz
  have him := congr_arg Complex.im hz
  simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    zero_add] at hre him
  exact ⟨hre, him⟩

/-- Euclidean norm identity for any solution of the $2 \times 2$ real MSF block system:
$\sqrt{\eta_0(t)^2 + \eta_1(t)^2} = A_\mu(t)\sqrt{\eta_0(0)^2 + \eta_1(0)^2}$. -/
theorem sqrt_sq_add_sq_eq_msfAmplitude_mul {φ x_s : ℝ → ℝ}
    (hf : Continuous (fun s ↦ deriv φ (x_s s))) {μ κ : ℝ} {η : ℝ → Fin 2 → ℝ}
    (hη : ∀ t : ℝ, HasDerivAt η (msfBlockMatrix μ κ φ x_s t *ᵥ η t) t) (t : ℝ) :
    Real.sqrt ((η t 0) ^ 2 + (η t 1) ^ 2) =
      msfAmplitude μ φ x_s t * Real.sqrt ((η 0 0) ^ 2 + (η 0 1) ^ 2) := by
  obtain ⟨h0, h1⟩ := (hasDerivAt_msfBlockMatrix_iff hf μ κ η).mp hη t
  let θ : ℝ := κ * ∫ s in 0..t, deriv φ (x_s s)
  have hsq : (η t 0) ^ 2 + (η t 1) ^ 2 =
      (msfAmplitude μ φ x_s t) ^ 2 * ((η 0 0) ^ 2 + (η 0 1) ^ 2) := by
    rw [h0, h1]
    linear_combination (msfAmplitude μ φ x_s t) ^ 2 * ((η 0 0) ^ 2 + (η 0 1) ^ 2) *
      Real.cos_sq_add_sin_sq θ
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (msfAmplitude_pos μ φ x_s t).le]

/-! ### Subsection 5: Conditional Lyapunov Spectrum and Longitudinal Mode -/

/-- Exact finite-horizon identity linking the logarithmic growth rate $T^{-1}\log A_\mu(T)$ for
$T \neq 0$ to the finite-horizon conditional Lyapunov approximation $-1 + \mu q^*(T)$. -/
theorem inv_mul_log_msfAmplitude_eq (μ : ℝ) (φ x_s : ℝ → ℝ) {T : ℝ} (hT : T ≠ 0) :
    T⁻¹ * Real.log (msfAmplitude μ φ x_s T) = condLyapunovExp μ (timeAvgDeriv φ x_s T) := by
  rw [log_msfAmplitude, condLyapunovExp_def, timeAvgDeriv_def]
  linear_combination -(inv_mul_cancel₀ hT)

/-- Asymptotic conditional Lyapunov exponent of the perturbation amplitude: if
$T^{-1}\int_0^T \phi'(x_s(s))\,ds \to q$ as $T \to \infty$, then for every $\mu \in \mathbb{R}$
(including $\mu = 0$), $t^{-1}\log A_\mu(t) \to -1 + \mu q$. -/
theorem tendsto_inv_mul_log_msfAmplitude {φ x_s : ℝ → ℝ} {q : ℝ}
    (hq : HasTimeAvgDeriv φ x_s q) (μ : ℝ) :
    Tendsto (fun t ↦ t⁻¹ * Real.log (msfAmplitude μ φ x_s t)) atTop
      (𝓝 (condLyapunovExp μ q)) := by
  have hlim : Tendsto (fun t ↦ condLyapunovExp μ (timeAvgDeriv φ x_s t)) atTop
      (𝓝 (condLyapunovExp μ q)) := by
    simp only [condLyapunovExp_def]
    exact tendsto_const_nhds.add ((hasTimeAvgDeriv_iff.mp hq).const_mul μ)
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with t ht
  exact (inv_mul_log_msfAmplitude_eq μ φ x_s ht).symm

/-- Conditional Lyapunov exponent of any nontrivial real scalar MSF mode: if $\eta(0) \neq 0$ and
`HasTimeAvgDeriv φ x_s q`, then $t^{-1}\log|\eta(t)| \to -1 + \lambda q$ as $t \to \infty$. -/
theorem tendsto_inv_mul_log_abs_realMode {φ x_s : ℝ → ℝ}
    (hf : Continuous (fun s ↦ deriv φ (x_s s))) {q lam : ℝ} (hq : HasTimeAvgDeriv φ x_s q)
    {η : ℝ → ℝ} (hη : ∀ t : ℝ, HasDerivAt η ((-1 + lam * deriv φ (x_s t)) * η t) t)
    (hη0 : η 0 ≠ 0) :
    Tendsto (fun t ↦ t⁻¹ * Real.log |η t|) atTop (𝓝 (condLyapunovExp lam q)) := by
  have hsum : (fun t ↦ t⁻¹ * Real.log |η t|) =
      fun t ↦ t⁻¹ * Real.log (msfAmplitude lam φ x_s t) + t⁻¹ * Real.log |η 0| := by
    ext t
    rw [eq_msfAmplitude_mul_of_hasDerivAt_realMode hf hη t, abs_mul,
      abs_of_pos (msfAmplitude_pos lam φ x_s t),
      Real.log_mul (msfAmplitude_pos lam φ x_s t).ne' (abs_ne_zero.mpr hη0), mul_add]
  rw [hsum, ← add_zero (condLyapunovExp lam q)]
  exact (tendsto_inv_mul_log_msfAmplitude hq lam).add
    (by simpa using tendsto_inv_atTop_zero.mul_const (Real.log |η 0|))

/-- Conditional Lyapunov exponent of any nontrivial complex scalar MSF mode: if $\eta(0) \neq 0$
and `HasTimeAvgDeriv φ x_s q`, then $t^{-1}\log\|\eta(t)\| \to -1 + \mathrm{Re}(\lambda) q$ as
$t \to \infty$. -/
theorem tendsto_inv_mul_log_norm_complexMode {φ x_s : ℝ → ℝ}
    (hf : Continuous (fun s ↦ deriv φ (x_s s))) {q : ℝ} {lam : ℂ} (hq : HasTimeAvgDeriv φ x_s q)
    {η : ℝ → ℂ}
    (hη : ∀ t : ℝ, HasDerivAt η ((-1 + lam * Complex.ofReal (deriv φ (x_s t))) * η t) t)
    (hη0 : η 0 ≠ 0) :
    Tendsto (fun t ↦ t⁻¹ * Real.log ‖η t‖) atTop (𝓝 (condLyapunovExp lam.re q)) := by
  have hsum : (fun t ↦ t⁻¹ * Real.log ‖η t‖) =
      fun t ↦ t⁻¹ * Real.log (msfAmplitude lam.re φ x_s t) + t⁻¹ * Real.log ‖η 0‖ := by
    ext t
    rw [norm_complexMode_eq_msfAmplitude_mul hf hη t,
      Real.log_mul (msfAmplitude_pos lam.re φ x_s t).ne' (norm_ne_zero_iff.mpr hη0), mul_add]
  rw [hsum, ← add_zero (condLyapunovExp lam.re q)]
  exact (tendsto_inv_mul_log_msfAmplitude hq lam.re).add
    (by simpa using tendsto_inv_atTop_zero.mul_const (Real.log ‖η 0‖))

/-- Conditional Lyapunov exponent of any nontrivial $2 \times 2$ real MSF block solution: if
$\eta(0) \neq 0$ and `HasTimeAvgDeriv φ x_s q`, then
$t^{-1}\log\sqrt{\eta_0(t)^2 + \eta_1(t)^2} \to -1 + \mu q$ as $t \to \infty$. -/
theorem tendsto_inv_mul_log_norm_complexBlock {φ x_s : ℝ → ℝ}
    (hf : Continuous (fun s ↦ deriv φ (x_s s))) {q μ κ : ℝ} (hq : HasTimeAvgDeriv φ x_s q)
    {η : ℝ → Fin 2 → ℝ} (hη : ∀ t : ℝ, HasDerivAt η (msfBlockMatrix μ κ φ x_s t *ᵥ η t) t)
    (hη0 : η 0 ≠ 0) :
    Tendsto (fun t ↦ t⁻¹ * Real.log (Real.sqrt ((η t 0) ^ 2 + (η t 1) ^ 2))) atTop
      (𝓝 (condLyapunovExp μ q)) := by
  have hpos : 0 < Real.sqrt ((η 0 0) ^ 2 + (η 0 1) ^ 2) := by
    apply Real.sqrt_pos.mpr
    by_contra hle
    push Not at hle
    have h00 : η 0 0 = 0 := by nlinarith [sq_nonneg (η 0 0), sq_nonneg (η 0 1)]
    have h01 : η 0 1 = 0 := by nlinarith [sq_nonneg (η 0 0), sq_nonneg (η 0 1)]
    apply hη0; ext i; fin_cases i <;> assumption
  have hsum : (fun t ↦ t⁻¹ * Real.log (Real.sqrt ((η t 0) ^ 2 + (η t 1) ^ 2))) =
      fun t ↦ t⁻¹ * Real.log (msfAmplitude μ φ x_s t) +
        t⁻¹ * Real.log (Real.sqrt ((η 0 0) ^ 2 + (η 0 1) ^ 2)) := by
    ext t
    rw [sqrt_sq_add_sq_eq_msfAmplitude_mul hf hη t,
      Real.log_mul (msfAmplitude_pos μ φ x_s t).ne' hpos.ne', mul_add]
  rw [hsum, ← add_zero (condLyapunovExp μ q)]
  exact (tendsto_inv_mul_log_msfAmplitude hq μ).add
    (by simpa using
      tendsto_inv_atTop_zero.mul_const (Real.log (Real.sqrt ((η 0 0) ^ 2 + (η 0 1) ^ 2))))

/-- For $N \neq 0$, every row-balanced weight matrix $\omega$ admits the spatially homogeneous
vector `syncVec N 1` as a real (and complexified) eigenvector with eigenvalue $0$. -/
theorem IsRowBalanced.hasEigenvalue_zero {N : ℕ} [NeZero N] {ω : Matrix (Fin N) (Fin N) ℝ}
    (hω : IsRowBalanced ω) :
    ω *ᵥ syncVec N 1 = 0 ∧
      Module.End.HasEigenvalue ω.mulVecLin 0 ∧
      Module.End.HasEigenvalue (ω.map Complex.ofReal).mulVecLin 0 := by
  have hmul : ω *ᵥ syncVec N 1 = 0 := by ext i; simp [mulVec_syncVec, hω.rowSum_eq_zero i]
  have hneR : syncVec N 1 ≠ 0 := fun h0 ↦ by simpa using congr_fun h0 ⟨0, NeZero.pos N⟩
  refine ⟨hmul, ?_, ?_⟩
  · rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    refine ⟨syncVec N 1, ?_, hneR⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, hmul, zero_smul]
  · rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    refine ⟨fun _ ↦ (1 : ℂ), ?_, fun h0 ↦ by simpa using congr_fun h0 ⟨0, NeZero.pos N⟩⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, zero_smul]
    ext i; simp [Matrix.mulVec, dotProduct, ← Complex.ofReal_sum, hω.sum_eq_zero i]

/-- Along the longitudinal mode $\epsilon(s) = \eta_0(s)\mathbf{1}$ of a row-balanced network with
$N \neq 0$, the variational equation reduces to pure leak $\dot{\eta}_0(t) = -\eta_0(t)$ with
conditional Lyapunov exponent $\mathrm{condLyapunovExp}\,0\,q = -1 \neq 0$. -/
theorem hasDerivAt_variationalMatrix_syncVec_iff {N : ℕ} [NeZero N]
    {ω : Matrix (Fin N) (Fin N) ℝ} (hω : IsRowBalanced ω) {φ x_s η₀ : ℝ → ℝ} {t : ℝ} :
    HasDerivAt (fun s ↦ syncVec N (η₀ s)) (variationalMatrix ω φ x_s t *ᵥ syncVec N (η₀ t)) t ↔
      HasDerivAt η₀ (-η₀ t) t := by
  have hrhs : variationalMatrix ω φ x_s t *ᵥ syncVec N (η₀ t) = syncVec N (-η₀ t) := by
    ext i
    rw [variationalMatrix_mulVec_apply]
    simp [syncVec_apply, ← Finset.sum_mul, hω.sum_eq_zero i]
  rw [hrhs, hasDerivAt_pi]
  simp only [syncVec_apply]
  exact ⟨fun h ↦ h ⟨0, NeZero.pos N⟩, fun h _ ↦ h⟩

/-- Explicit $N = 2$ symmetric row-balanced counterexample showing that $0$ need not belong to the
conditional Lyapunov spectrum of a common-input-driven synchronous trajectory: for
$\omega = \begin{pmatrix} -1 & 1 \\ 1 & -1 \end{pmatrix}$, $\phi = \tanh$, and $x_s(t) = 0$
(driven by $c(t) = 0$, so $q = 1$), $\omega$ is row-balanced and complex-diagonalizable with
eigenvalues $\{0, -2\}$, every eigenvalue $\mu$ of $\omega_{\mathbb{C}}$ has conditional Lyapunov
exponent $\mathrm{condLyapunovExp}\,\mu.\mathrm{re}\,1 \in \{-1, -3\}$, and no eigenvalue yields a
zero conditional Lyapunov exponent. -/
theorem rowBalanced_two_condLyapunovExp_ne_zero :
    let ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then -1 else 1
    IsRowBalanced ω ∧
      IsComplexDiagonalizable ω ∧
      (∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (-(0 : ℝ) + (0 : ℝ)) t) ∧
      HasTimeAvgDeriv Real.tanh (fun _ ↦ 0) 1 ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (ω.map Complex.ofReal).mulVecLin μ →
        condLyapunovExp μ.re 1 ∈ ({-1, -3} : Set ℝ)) ∧
      ¬ ∃ μ : ℂ, Module.End.HasEigenvalue (ω.map Complex.ofReal).mulVecLin μ ∧
        condLyapunovExp μ.re 1 = 0 := by
  intro ω
  have hbal : IsRowBalanced ω := by
    rw [isRowBalanced_iff_sum_eq_zero]; intro i; fin_cases i <;> simp [ω, Fin.sum_univ_two]
  let Pval : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
  let Pinv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -(2 : ℂ)⁻¹ else (2 : ℂ)⁻¹
  have hmul1 : Pval * Pinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Pval, Pinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hmul2 : Pinv * Pval = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Pval, Pinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  let P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨Pval, Pinv, hmul1, hmul2⟩
  let eig : Fin 2 → ℂ := fun i ↦ if i = 0 then 0 else -2
  have hP : ω.map Complex.ofReal = P⁻¹.val * Matrix.diagonal eig * P.val := by
    change ω.map Complex.ofReal = Pinv * Matrix.diagonal eig * Pval
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ω, Pval, Pinv, eig, Matrix.mul_apply, Fin.sum_univ_two]
  have hxs : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (-(0 : ℝ) + (0 : ℝ)) t :=
    fun t ↦ by simpa using hasDerivAt_const t (0 : ℝ)
  have hq : HasTimeAvgDeriv Real.tanh (fun _ ↦ 0) 1 := by
    rw [hasTimeAvgDeriv_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with T hT
    rw [timeAvgDeriv_def]; simp [Real.deriv_tanh, hT]
  have hspec : ∀ μ : ℂ, Module.End.HasEigenvalue (ω.map Complex.ofReal).mulVecLin μ →
      condLyapunovExp μ.re 1 ∈ ({-1, -3} : Set ℝ) := by
    rw [forall_hasEigenvalue_iff_forall_eig hP]
    intro i; fin_cases i
    · simp [eig, condLyapunovExp_def]
    · rw [condLyapunovExp_def]; norm_num [eig]
  refine ⟨hbal, isComplexDiagonalizable_iff.mpr ⟨P, eig, hP⟩, hxs, hq, hspec, ?_⟩
  rintro ⟨μ, hμ, hzero⟩
  have hmem := hspec μ hμ
  rw [hzero] at hmem
  norm_num at hmem

/-! ### Subsection 6: Periodic Cesàro Time-Average -/

private lemma tendsto_inv_mul_floor_div (P : ℝ) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * (⌊T / P⌋ : ℝ)) atTop (𝓝 P⁻¹) := by
  have hlow : Tendsto (fun T : ℝ ↦ P⁻¹ - T⁻¹) atTop (𝓝 P⁻¹) := by
    simpa using (tendsto_const_nhds (x := P⁻¹)).sub tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hmul := mul_le_mul_of_nonneg_left (Int.sub_one_lt_floor (T / P)).le (inv_nonneg.mpr hT.le)
    have hcalc : T⁻¹ * (T / P - 1) = P⁻¹ - T⁻¹ := by
      rw [div_eq_mul_inv, mul_sub, ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul, mul_one]
    rwa [hcalc] at hmul
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hmul := mul_le_mul_of_nonneg_left (Int.floor_le (T / P)) (inv_nonneg.mpr hT.le)
    have hcalc : T⁻¹ * (T / P) = P⁻¹ := by
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]
    rwa [hcalc] at hmul

/-- Periodic Cesàro time-average: if $x_s$ has positive frequency $\nu > 0$
(period $\nu^{-1} > 0$) and $s \mapsto \phi'(x_s(s))$ is interval-integrable on $[0, \nu^{-1}]$,
then the long-time average $T^{-1}\int_0^T \phi'(x_s(s))\,ds$ converges to the single-period
average $\nu \int_0^{\nu^{-1}} \phi'(x_s(s))\,ds$. -/
theorem hasTimeAvgDeriv_of_periodic {φ x_s : ℝ → ℝ} {ν : ℝ} (hν : 0 < ν)
    (hper : Function.Periodic x_s ν⁻¹)
    (hint : IntervalIntegrable (fun s ↦ deriv φ (x_s s)) MeasureTheory.volume 0 ν⁻¹) :
    HasTimeAvgDeriv φ x_s (ν * ∫ s in 0..ν⁻¹, deriv φ (x_s s)) := by
  rw [hasTimeAvgDeriv_iff]
  let g : ℝ → ℝ := fun s ↦ deriv φ (x_s s)
  have hP : 0 < ν⁻¹ := inv_pos.mpr hν
  have hg : Function.Periodic g ν⁻¹ := hper.comp (deriv φ)
  let I : ℝ := ∫ s in 0..ν⁻¹, g s
  let m : ℝ := sInf ((fun t ↦ ∫ s in 0..t, g s) '' Set.Icc 0 ν⁻¹)
  let M : ℝ := sSup ((fun t ↦ ∫ s in 0..t, g s) '' Set.Icc 0 ν⁻¹)
  have hmain : Tendsto (fun T : ℝ ↦ (T⁻¹ * (⌊T / ν⁻¹⌋ : ℝ)) * I) atTop (𝓝 (ν * I)) := by
    simpa [inv_inv] using (tendsto_inv_mul_floor_div ν⁻¹).mul_const I
  have hleft : Tendsto (fun T : ℝ ↦ T⁻¹ * m + (T⁻¹ * (⌊T / ν⁻¹⌋ : ℝ)) * I) atTop
      (𝓝 (ν * I)) := by
    simpa using (tendsto_inv_atTop_zero.mul_const m).add hmain
  have hright : Tendsto (fun T : ℝ ↦ T⁻¹ * M + (T⁻¹ * (⌊T / ν⁻¹⌋ : ℝ)) * I) atTop
      (𝓝 (ν * I)) := by
    simpa using (tendsto_inv_atTop_zero.mul_const M).add hmain
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft hright ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hb := hg.sInf_add_zsmul_le_integral_of_pos hint hP T
    have hmul := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hT.le)
    simpa only [timeAvgDeriv_def, zsmul_eq_mul, mul_add, mul_assoc, m, I, g] using hmul
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hb := hg.integral_le_sSup_add_zsmul_of_pos hint hP T
    have hmul := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hT.le)
    simpa only [timeAvgDeriv_def, zsmul_eq_mul, mul_add, mul_assoc, M, I, g] using hmul

/-- Convenience corollary of `hasTimeAvgDeriv_of_periodic` when $s \mapsto \phi'(x_s(s))$ is
continuous and $x_s$ has period $\nu^{-1}$ ($\nu > 0$). -/
theorem hasTimeAvgDeriv_of_periodic_of_continuous {φ x_s : ℝ → ℝ} {ν : ℝ} (hν : 0 < ν)
    (hper : Function.Periodic x_s ν⁻¹) (hf : Continuous (fun s ↦ deriv φ (x_s s))) :
    HasTimeAvgDeriv φ x_s (ν * ∫ s in 0..ν⁻¹, deriv φ (x_s s)) :=
  hasTimeAvgDeriv_of_periodic hν hper (hf.intervalIntegrable 0 ν⁻¹)

end Papers.arxiv_2406_06491
