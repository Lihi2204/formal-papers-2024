module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "On quantum Floquet
   theorem", arXiv:2404.06999, https://arxiv.org/abs/2404.06999. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2404_06999.TechnicalEstimates
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Schrödinger Propagator, Monodromy Operator, and Gauge Reductions

This module constructs the unitary Schrödinger propagator $W(t)$ and monodromy operator
$\mathcal{M} = W(2\pi)$ for $ih\partial_t \psi = (-\partial_x^2 + V(x, t))\psi$ on
$L^2(\mathbb{R}/2\pi\mathbb{Z})$ and $\ell^2(\mathbb{Z}, \mathbb{C})$, establishes the
coordinate differential equation, uniqueness, and inverse identity
$W(-2\pi) = \mathcal{M}^{-1} = \mathcal{M}^*$, and proves the spatial-mean gauge reductions and
conjugacy invariance remarks.

## Main declarations

* `Papers.arxiv_2404_06999.freePropagatorSeq`, `freePropagatorTorus`: unitary free
  Schrödinger propagator $\exp(-\frac{t}{ih}\partial_x^2)$ on $\ell^2(\mathbb{Z})$ and
  $L^2(\mathbb{T})$.
* `Papers.arxiv_2404_06999.potentialToeplitzSeq`, `potentialMulTorus`: self-adjoint Toeplitz
  potential matrix on $\ell^2(\mathbb{Z})$ and multiplication by $V(\cdot, t)$ on $L^2(\mathbb{T})$.
* `Papers.arxiv_2404_06999.interactionPotentialSeq`, `dysonTerm`, `interactionPropagator`:
  interaction-picture potential $B_I(t)$ and unitary Dyson propagator $U(t, s)$.
* `Papers.arxiv_2404_06999.schrodingerPropagatorSeq`, `schrodingerPropagatorTorus`,
  `monodromySeq`, `monodromyTorus`: Schrödinger propagator $W(t)$ and monodromy $\mathcal{M}$.
* `Papers.arxiv_2404_06999.propagatorColumn`: $k_0$-th column of $W(t)$ and its ODEs.
* `Papers.arxiv_2404_06999.spatialMean`, `spaceTimeMean`, `zeroMeanPotential`,
  `constMeanPotential`, `conjPropagatorTorus`, `conjMonodromyTorus`: spatial-mean gauge
  reductions and conjugacy invariance.

## Source correspondence

* Schrödinger equation and propagator:
  `freePropagatorSeq`, `potentialToeplitzSeq`, `potentialMulTorus`, `schrodingerPropagatorSeq`,
  `schrodingerPropagatorTorus`, `schrodingerPropagatorSeq_hasDerivAt_coord`,
  `eq_schrodingerPropagatorSeq_of_hasDerivAt_coord`.
* Unitarity and matrix symmetry (Remark 1 and Section 2): `schrodingerPropagatorSeq_mem_unitary`,
  `monodromySeq_mem_unitary`, `schrodingerPropagatorTorus_mem_unitary`,
  `monodromyTorus_mem_unitary`, `seqMatrixEntry_monodromySeq_eq_star_inv`.
* Spatial-mean gauge reduction (Remark 3): `spatialMean`, `spaceTimeMean`,
  `zeroMeanPotential`, `constMeanPotential`, `schrodingerPropagatorSeq_sub_const`,
  `schrodingerPropagatorSeq_constMeanPotential`, `schrodingerPropagatorSeq_zeroMeanPotential`,
  `monodromySeq_constMeanPotential`, `monodromySeq_zeroMeanPotential`.
* Conjugacy invariance (Remark 4): `conjPropagatorTorus`, `conjMonodromyTorus`,
  `conjPropagatorSeq`, `conjMonodromySeq`.
* Column IVP and interaction-picture derivative: `propagatorColumn`,
  `propagatorColumn_zero`, `propagatorColumn_two_pi`, `propagatorColumn_neg_two_pi`,
  `propagatorColumn_hasDerivAt`, `propagatorColumn_interaction_hasDerivAt`.
* Inverse monodromy $W(-2\pi) = \mathcal{M}^{-1} = \mathcal{M}^*$:
  `schrodingerPropagatorSeq_neg_two_pi_eq_adjoint_monodromySeq`,
  `monodromySeq_comp_neg_two_pi`, `neg_two_pi_comp_monodromySeq`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexConjugate InnerProductSpace
open scoped Papers.arxiv_2404_06999

namespace Papers.arxiv_2404_06999

/-! ### 1. Free Schrödinger propagator -/

/-- Diagonal Fourier multiplier $\exp(t k^2 / (ih))$ of the free Schrödinger propagator. -/
noncomputable def freePropagatorCoeff (h t : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (((t : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ)))

lemma freePropagatorCoeff_def (h t : ℝ) (k : ℤ) :
    freePropagatorCoeff h t k = Complex.exp (((t : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))) := by
  rfl

@[simp, grind =] lemma freePropagatorCoeff_zero (h : ℝ) (k : ℤ) :
    freePropagatorCoeff h 0 k = 1 := by simp [freePropagatorCoeff]

lemma freePropagatorCoeff_add (h t₁ t₂ : ℝ) (k : ℤ) :
    freePropagatorCoeff h (t₁ + t₂) k =
      freePropagatorCoeff h t₁ k * freePropagatorCoeff h t₂ k := by
  simp only [freePropagatorCoeff, Complex.ofReal_add, ← Complex.exp_add]; congr 1; ring

@[simp] lemma star_freePropagatorCoeff (h t : ℝ) (k : ℤ) :
    star (freePropagatorCoeff h t k) = freePropagatorCoeff h (-t) k := by
  rw [freePropagatorCoeff, freePropagatorCoeff, RCLike.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, map_intCast, Complex.conj_I,
    Complex.ofReal_neg]
  ring

/-- Unimodularity $\|\exp(t k^2 / (ih))\| = 1$ for all $h, t \in \mathbb{R}$ and
$k \in \mathbb{Z}$. -/
@[simp] theorem norm_freePropagatorCoeff (h t : ℝ) (k : ℤ) :
    ‖freePropagatorCoeff h t k‖ = 1 := by
  rw [freePropagatorCoeff, Complex.norm_exp]
  have hre : (((t : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ))).re = 0 := by
    by_cases hh : h = 0
    · simp [hh]
    · have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
      have heq : ((t : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ)) =
          ((-(t * (k : ℝ) ^ 2 / h) : ℝ) : ℂ) * Complex.I := by
        simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
          Complex.ofReal_intCast]
        field_simp [hhc]; rw [Complex.I_sq]; ring
      rw [heq, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [hre, Real.exp_zero]

private lemma freePropagatorCoeff_mul_neg (h t : ℝ) (k : ℤ) :
    freePropagatorCoeff h t k * freePropagatorCoeff h (-t) k = 1 := by
  rw [← freePropagatorCoeff_add, add_neg_cancel, freePropagatorCoeff_zero]

/-- Time derivative of $t \mapsto \exp(t k^2 / (ih))$. -/
theorem hasDerivAt_freePropagatorCoeff (h t : ℝ) (k : ℤ) :
    HasDerivAt (fun s : ℝ ↦ freePropagatorCoeff h s k)
      (((k : ℂ) ^ 2 / (Complex.I * (h : ℂ))) * freePropagatorCoeff h t k) t := by
  have h0 := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const ((k : ℂ) ^ 2)
  have hlin : HasDerivAt (fun s : ℝ ↦ ((s : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ)))
      ((k : ℂ) ^ 2 / (Complex.I * (h : ℂ))) t := by
    simpa [Complex.ofRealCLM_apply] using h0.div_const (Complex.I * (h : ℂ))
  simpa [freePropagatorCoeff, mul_comm] using hlin.cexp

private lemma continuous_freePropagatorCoeff (h : ℝ) (k : ℤ) :
    Continuous (fun t : ℝ ↦ freePropagatorCoeff h t k) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_freePropagatorCoeff h t k).continuousAt

lemma bddAbove_freePropagatorCoeff (h t : ℝ) :
    BddAbove (Set.range fun k ↦ ‖freePropagatorCoeff h t k‖) :=
  ⟨1, by rintro _ ⟨k, rfl⟩; exact (norm_freePropagatorCoeff h t k).le⟩

/-- Free Schrödinger propagator $e^{\frac{t}{ih} A}$ on $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
noncomputable def freePropagatorSeq (h t : ℝ) : SeqL2 →L[ℂ] SeqL2 :=
  mkDiagCLM (freePropagatorCoeff h t) (bddAbove_freePropagatorCoeff h t)

@[simp, grind =] lemma freePropagatorSeq_apply (h t : ℝ) (x : SeqL2) (k : ℤ) :
    (freePropagatorSeq h t x) k = freePropagatorCoeff h t k * x k := by
  rw [freePropagatorSeq]; exact mkDiagCLM_apply (freePropagatorCoeff h t) _ x k

@[simp, grind =] theorem seqMatrixEntry_freePropagatorSeq (h t : ℝ) (j k : ℤ) :
    seqMatrixEntry (freePropagatorSeq h t) j k =
      if j = k then freePropagatorCoeff h t j else 0 := by
  rw [freePropagatorSeq]; exact seqMatrixEntry_mkDiagCLM (freePropagatorCoeff h t) _ j k

theorem freePropagatorSeq_mem_unitary (h t : ℝ) :
    freePropagatorSeq h t ∈ unitary (SeqL2 →L[ℂ] SeqL2) :=
  mkDiagCLM_mem_unitary (freePropagatorCoeff h t) _ (norm_freePropagatorCoeff h t)

@[simp] theorem freePropagatorSeq_zero (h : ℝ) :
    freePropagatorSeq h 0 = ContinuousLinearMap.id ℂ SeqL2 := by ext x k; simp

theorem freePropagatorSeq_add (h t₁ t₂ : ℝ) :
    freePropagatorSeq h (t₁ + t₂) = (freePropagatorSeq h t₁).comp (freePropagatorSeq h t₂) := by
  ext x k
  rw [freePropagatorSeq_apply, ContinuousLinearMap.comp_apply,
    freePropagatorSeq_apply, freePropagatorSeq_apply, freePropagatorCoeff_add, mul_assoc]

@[simp] theorem freePropagatorSeq_adjoint (h t : ℝ) :
    ContinuousLinearMap.adjoint (freePropagatorSeq h t) = freePropagatorSeq h (-t) := by
  apply ext_seqMatrixEntry; intro j k
  rw [seqMatrixEntry_adjoint, seqMatrixEntry_freePropagatorSeq, seqMatrixEntry_freePropagatorSeq]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj, Ne.symm hkj]

@[simp] theorem norm_freePropagatorSeq_apply (h t : ℝ) (x : SeqL2) :
    ‖freePropagatorSeq h t x‖ = ‖x‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (freePropagatorSeq_mem_unitary h t) x

theorem norm_freePropagatorSeq_le (h t : ℝ) : ‖freePropagatorSeq h t‖ ≤ 1 :=
  norm_mkDiagCLM_le _ _ fun k ↦ (norm_freePropagatorCoeff h t k).le

private lemma lp2_summable_sq' (x : SeqL2) : Summable (fun k : ℤ ↦ ‖x k‖ ^ 2) :=
  ((memℓp_gen_iff (p := 2) (by norm_num)).mp x.property).congr fun _ ↦ by norm_cast

section ENNRealNorm
open scoped ENNReal

private lemma lp2_norm_sq' (x : SeqL2) : ‖x‖ ^ 2 = ∑' k : ℤ, ‖x k‖ ^ 2 := by
  calc
    ‖x‖ ^ 2 = ‖x‖ ^ (2 : ℝ≥0∞).toReal := by simp
    _ = ∑' k : ℤ, ‖x k‖ ^ (2 : ℝ≥0∞).toReal := lp.norm_rpow_eq_tsum (by simp) x
    _ = ∑' k : ℤ, ‖x k‖ ^ 2 := by simp

end ENNRealNorm

/-- Strong continuity of $t \mapsto e^{\frac{t}{ih} A} x$ on $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
theorem continuous_freePropagatorSeq_apply (h : ℝ) (x : SeqL2) :
    Continuous (fun t : ℝ ↦ freePropagatorSeq h t x) := by
  rw [continuous_iff_continuousAt]; intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_eq : (fun t : ℝ ↦ ‖freePropagatorSeq h t x - freePropagatorSeq h t₀ x‖ ^ 2) =
      fun t : ℝ ↦
        ∑' k : ℤ, ‖(freePropagatorCoeff h t k - freePropagatorCoeff h t₀ k) * x k‖ ^ 2 := by
    ext t; rw [lp2_norm_sq']; refine tsum_congr fun k ↦ ?_
    change ‖(freePropagatorSeq h t x) k - (freePropagatorSeq h t₀ x) k‖ ^ 2 = _
    rw [freePropagatorSeq_apply, freePropagatorSeq_apply, sub_mul]
  have hlim :
      Tendsto (fun t : ℝ ↦ ‖freePropagatorSeq h t x - freePropagatorSeq h t₀ x‖ ^ 2)
        (𝓝 t₀) (𝓝 0) := by
    rw [hnorm_eq]
    have h0 := tendsto_tsum_of_dominated_convergence ((lp2_summable_sq' x).mul_left 4) (fun k ↦ by
        have hc : Continuous (fun t : ℝ ↦
            ‖(freePropagatorCoeff h t k - freePropagatorCoeff h t₀ k) * x k‖ ^ 2) :=
          (((continuous_freePropagatorCoeff h k).sub continuous_const).mul_const _).norm.pow 2
        simpa using hc.tendsto t₀)
      (Eventually.of_forall fun t k ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : ‖freePropagatorCoeff h t k - freePropagatorCoeff h t₀ k‖ * ‖x k‖ ≤ 2 * ‖x k‖ :=
          mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by
            rw [norm_freePropagatorCoeff, norm_freePropagatorCoeff]; norm_num)) (norm_nonneg _)
        exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by ring))
    simpa using h0
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hlim

private lemma continuous_clm_prod_apply {A : ℝ → SeqL2 →L[ℂ] SeqL2} {C : ℝ}
    (hC : ∀ t : ℝ, ‖A t‖ ≤ C) (hcont : ∀ x : SeqL2, Continuous (fun t : ℝ ↦ A t x)) :
    Continuous (fun p : ℝ × SeqL2 ↦ A p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, x₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ p : ℝ × SeqL2,
      ‖A p.1 p.2 - A t₀ x₀‖ ≤ C * ‖p.2 - x₀‖ + ‖A p.1 x₀ - A t₀ x₀‖ := fun p ↦ by
    have h1 : ‖A p.1 (p.2 - x₀)‖ ≤ C * ‖p.2 - x₀‖ :=
      ((A p.1).le_opNorm (p.2 - x₀)).trans (mul_le_mul_of_nonneg_right (hC p.1) (norm_nonneg _))
    calc
      ‖A p.1 p.2 - A t₀ x₀‖ = ‖A p.1 (p.2 - x₀) + (A p.1 x₀ - A t₀ x₀)‖ := by
        rw [map_sub]; abel_nf
      _ ≤ ‖A p.1 (p.2 - x₀)‖ + ‖A p.1 x₀ - A t₀ x₀‖ := norm_add_le _ _
      _ ≤ C * ‖p.2 - x₀‖ + ‖A p.1 x₀ - A t₀ x₀‖ := add_le_add h1 le_rfl
  have h1 : Tendsto (fun p : ℝ × SeqL2 ↦ C * ‖p.2 - x₀‖) (𝓝 (t₀, x₀)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (tendsto_iff_norm_sub_tendsto_zero.mp
        ((continuous_snd (X := ℝ) (Y := SeqL2)).tendsto (t₀, x₀)))
  have h2 : Tendsto (fun p : ℝ × SeqL2 ↦ ‖A p.1 x₀ - A t₀ x₀‖) (𝓝 (t₀, x₀)) (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp ((hcont x₀).tendsto t₀)).comp continuousAt_fst
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hle (by simpa using h1.add h2)

theorem continuous_freePropagatorSeq_prod (h : ℝ) :
    Continuous (fun p : ℝ × SeqL2 ↦ freePropagatorSeq h p.1 p.2) :=
  continuous_clm_prod_apply (norm_freePropagatorSeq_le h) (continuous_freePropagatorSeq_apply h)

/-- Free Schrödinger propagator $e^{-\frac{t}{ih}\partial_x^2}$ on
$L^2(\mathbb{R}/2\pi\mathbb{Z})$. -/
noncomputable def freePropagatorTorus (h t : ℝ) : TorusL2 →L[ℂ] TorusL2 :=
  fourierConjEquiv.symm (freePropagatorSeq h t)

theorem freePropagatorTorus_mem_unitary (h t : ℝ) :
    freePropagatorTorus h t ∈ unitary (TorusL2 →L[ℂ] TorusL2) := by
  rw [← fourierConjEquiv_mem_unitary_iff, freePropagatorTorus, StarAlgEquiv.apply_symm_apply]
  exact freePropagatorSeq_mem_unitary h t

@[simp] theorem freePropagatorTorus_zero (h : ℝ) :
    freePropagatorTorus h 0 = ContinuousLinearMap.id ℂ TorusL2 := by
  rw [freePropagatorTorus, freePropagatorSeq_zero]; exact map_one fourierConjEquiv.symm

theorem freePropagatorTorus_add (h t₁ t₂ : ℝ) :
    freePropagatorTorus h (t₁ + t₂) =
      (freePropagatorTorus h t₁).comp (freePropagatorTorus h t₂) := by
  rw [freePropagatorTorus, freePropagatorSeq_add]
  exact map_mul fourierConjEquiv.symm (freePropagatorSeq h t₁) (freePropagatorSeq h t₂)

@[simp] theorem freePropagatorTorus_adjoint (h t : ℝ) :
    ContinuousLinearMap.adjoint (freePropagatorTorus h t) = freePropagatorTorus h (-t) := by
  rw [freePropagatorTorus, freePropagatorTorus, ← freePropagatorSeq_adjoint]
  exact (map_star fourierConjEquiv.symm (freePropagatorSeq h t)).symm

@[simp] theorem freePropagatorTorus_fourierLp (h t : ℝ) (k : ℤ) :
    freePropagatorTorus h t (fourierLp (T := 2 * Real.pi) 2 k) =
      freePropagatorCoeff h t k • fourierLp (T := 2 * Real.pi) 2 k := by
  rw [freePropagatorTorus, fourierConjEquiv_symm_apply, ← fourierIsometry_symm_seqBasis,
    LinearIsometryEquiv.apply_symm_apply]
  have hvec : freePropagatorSeq h t (seqBasis k) = freePropagatorCoeff h t k • seqBasis k := by
    ext j
    rw [freePropagatorSeq_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, seqBasis_apply]
    by_cases hjk : j = k <;> simp [hjk]
  rw [hvec, map_smul]

/-! ### 2. Potential Toeplitz and multiplication operators -/

/-- Uniform $\ell^1$-envelope bound $c_v \sum_{m \in \mathbb{Z}} \langle m \rangle^{-\alpha}$
for the operator norm of the potential multiplication operator. -/
noncomputable def potentialNormBound (α : ℕ) (c_v : ℝ) : ℝ :=
  c_v * ∑' m : ℤ, 1 / (japaneseBracket m) ^ α

lemma potentialNormBound_nonneg (α : ℕ) {c_v : ℝ} (hc : 0 ≤ c_v) :
    0 ≤ potentialNormBound α c_v :=
  mul_nonneg hc (tsum_nonneg fun m ↦ div_nonneg zero_le_one (japaneseBracket_pow_pos m α).le)

private noncomputable def potentialContMap (V : AddCircle (2 * Real.pi) → ℝ → ℝ)
    {α γ : ℕ} {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (t : ℝ) :
    C(AddCircle (2 * Real.pi), ℂ) :=
  ⟨fun x ↦ (V x t : ℂ), Complex.continuous_ofReal.comp (hV.continuous_space t)⟩

private lemma memLp_potentialMul (V : AddCircle (2 * Real.pi) → ℝ → ℝ)
    {α γ : ℕ} {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (t : ℝ) (f : TorusL2) :
    MemLp (fun x ↦ (V x t : ℂ) * f x) 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
  (Lp.memLp f).of_le_mul (c := ‖potentialContMap V hV t‖)
    ((potentialContMap V hV t).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((potentialContMap V hV t).norm_coe_le_norm x)
        (norm_nonneg _))

private noncomputable def potentialMulLM (V : AddCircle (2 * Real.pi) → ℝ → ℝ)
    {α γ : ℕ} {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (t : ℝ) :
    TorusL2 →ₗ[ℂ] TorusL2 where
  toFun f := (memLp_potentialMul V hV t f).toLp (fun x ↦ (V x t : ℂ) * f x)
  map_add' f₁ f₂ := by
    apply Lp.ext
    filter_upwards [(memLp_potentialMul V hV t (f₁ + f₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_potentialMul V hV t f₁).toLp _)
        ((memLp_potentialMul V hV t f₂).toLp _),
      (memLp_potentialMul V hV t f₁).coeFn_toLp, (memLp_potentialMul V hV t f₂).coeFn_toLp,
      Lp.coeFn_add f₁ f₂] with x h1 h2 h3 h4 h5
    rw [h1, h2]; dsimp only [Pi.add_apply]; rw [h3, h4, h5]; dsimp only [Pi.add_apply]; ring
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_potentialMul V hV t (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_potentialMul V hV t f).toLp _),
      (memLp_potentialMul V hV t f).coeFn_toLp, Lp.coeFn_smul c f] with x h1 h2 h3 h4
    dsimp only [RingHom.id_apply]
    rw [h1, h2]; dsimp only [Pi.smul_apply]; rw [h3, h4]; dsimp only [Pi.smul_apply]
    rw [smul_eq_mul, smul_eq_mul]; ring

/-- Pointwise multiplication operator $f \mapsto V(\cdot, t) f$ on
$L^2(\mathbb{R}/2\pi\mathbb{Z})$. -/
noncomputable def potentialMulTorus (V : AddCircle (2 * Real.pi) → ℝ → ℝ)
    {α γ : ℕ} {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (t : ℝ) :
    TorusL2 →L[ℂ] TorusL2 :=
  (potentialMulLM V hV t).mkContinuous ‖potentialContMap V hV t‖ fun f ↦ by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    have hcoe : (potentialMulLM V hV t f : AddCircle (2 * Real.pi) → ℂ)
        =ᵐ[AddCircle.haarAddCircle] fun x ↦ (V x t : ℂ) * f x :=
      (memLp_potentialMul V hV t f).coeFn_toLp
    filter_upwards [hcoe] with x hx
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right ((potentialContMap V hV t).norm_coe_le_norm x) (norm_nonneg _)

/-- Almost-everywhere action of `potentialMulTorus` as pointwise multiplication by $V(\cdot, t)$. -/
theorem coeFn_potentialMulTorus (V : AddCircle (2 * Real.pi) → ℝ → ℝ)
    {α γ : ℕ} {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (t : ℝ) (f : TorusL2) :
    (potentialMulTorus V hV t f : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ (V x t : ℂ) * f x :=
  (memLp_potentialMul V hV t f).coeFn_toLp

@[simp] theorem potentialMulTorus_adjoint (V : AddCircle (2 * Real.pi) → ℝ → ℝ)
    {α γ : ℕ} {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (t : ℝ) :
    ContinuousLinearMap.adjoint (potentialMulTorus V hV t) = potentialMulTorus V hV t := by
  refine ContinuousLinearMap.ext fun g ↦ ext_inner_left ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, MeasureTheory.L2.inner_def,
    MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_potentialMulTorus V hV t f, coeFn_potentialMulTorus V hV t g] with x hf hg
  rw [RCLike.inner_apply', RCLike.inner_apply', hf, hg, map_mul, Complex.conj_ofReal]; ring

section WithPotential

variable (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
  (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α)

/-- Potential multiplication operator in the Fourier basis as the $\ell^1$-Toeplitz matrix
$B_{jk}(t) = v_{j - k}(t)$. -/
noncomputable def potentialToeplitzSeq (t : ℝ) : SeqL2 →L[ℂ] SeqL2 :=
  mkToeplitzCLM (fun m ↦ spatialFourierCoeff V m t) (hV.summable_norm_spatialFourierCoeff hα t)

lemma potentialToeplitzSeq_apply (t : ℝ) (x : SeqL2) (k : ℤ) :
    (potentialToeplitzSeq V hV hα t x) k = ∑' j : ℤ, spatialFourierCoeff V (k - j) t * x j := by
  rw [potentialToeplitzSeq, mkToeplitzCLM_apply]

@[simp] theorem seqMatrixEntry_potentialToeplitzSeq (t : ℝ) (j k : ℤ) :
    seqMatrixEntry (potentialToeplitzSeq V hV hα t) j k = spatialFourierCoeff V (j - k) t :=
  seqMatrixEntry_mkToeplitzCLM _ _ j k

@[simp] theorem potentialToeplitzSeq_adjoint (t : ℝ) :
    ContinuousLinearMap.adjoint (potentialToeplitzSeq V hV hα t) =
      potentialToeplitzSeq V hV hα t := by
  apply ext_seqMatrixEntry; intro j k
  rw [seqMatrixEntry_adjoint, seqMatrixEntry_potentialToeplitzSeq,
    seqMatrixEntry_potentialToeplitzSeq, ← spatialFourierCoeff_neg, neg_sub]

theorem norm_potentialToeplitzSeq_le (t : ℝ) :
    ‖potentialToeplitzSeq V hV hα t‖ ≤ potentialNormBound α c_v := by
  refine (norm_mkToeplitzCLM_le _ (hV.summable_norm_spatialFourierCoeff hα t)).trans ?_
  rw [potentialNormBound, ← tsum_mul_left]
  refine (hV.summable_norm_spatialFourierCoeff hα t).tsum_le_tsum (fun m ↦ ?_)
    ((summable_inv_japaneseBracket_pow hα).mul_left c_v)
  have hexp : Real.exp (-β * |(m : ℝ)|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hV.beta_nonneg, abs_nonneg (m : ℝ)])
  calc
    ‖spatialFourierCoeff V m t‖ ≤ c_v * Real.exp (-β * |(m : ℝ)|) / (japaneseBracket m) ^ α :=
      hV.norm_spatialFourierCoeff_le m t
    _ ≤ (c_v * 1) / (japaneseBracket m) ^ α :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hV.cv_nonneg)
        (japaneseBracket_pow_pos m α).le
    _ = c_v * (1 / (japaneseBracket m) ^ α) := by ring

/-- Operator-norm continuity of $t \mapsto B(t)$ for `potentialToeplitzSeq`. -/
theorem continuous_potentialToeplitzSeq :
    Continuous (fun t : ℝ ↦ potentialToeplitzSeq V hV hα t) := by
  rw [continuous_iff_continuousAt]; intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ t : ℝ, ‖potentialToeplitzSeq V hV hα t - potentialToeplitzSeq V hV hα t₀‖ ≤
      ∑' m : ℤ, ‖spatialFourierCoeff V m t - spatialFourierCoeff V m t₀‖ := fun t ↦ by
    have hsum : Summable (fun m : ℤ ↦ ‖spatialFourierCoeff V m t -
        spatialFourierCoeff V m t₀‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ norm_sub_le _ _)
        ((hV.summable_norm_spatialFourierCoeff hα t).add
          (hV.summable_norm_spatialFourierCoeff hα t₀))
    have heq : potentialToeplitzSeq V hV hα t - potentialToeplitzSeq V hV hα t₀ =
        mkToeplitzCLM (fun m ↦ spatialFourierCoeff V m t - spatialFourierCoeff V m t₀) hsum := by
      apply ext_seqMatrixEntry; intro j k; simp
    rw [heq]; exact norm_mkToeplitzCLM_le _ hsum
  have hlim :
      Tendsto (fun t : ℝ ↦ ∑' m : ℤ, ‖spatialFourierCoeff V m t - spatialFourierCoeff V m t₀‖)
        (𝓝 t₀) (𝓝 0) := by
    have h0 := tendsto_tsum_of_dominated_convergence
      ((summable_inv_japaneseBracket_pow hα).mul_left (2 * c_v)) (fun m ↦ by
        have hc : Continuous (fun t : ℝ ↦
            ‖spatialFourierCoeff V m t - spatialFourierCoeff V m t₀‖) :=
          ((hV.contDiff_fourier m).continuous.sub continuous_const).norm
        simpa using hc.tendsto t₀)
      (Eventually.of_forall fun t m ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hexp : Real.exp (-β * |(m : ℝ)|) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hV.beta_nonneg, abs_nonneg (m : ℝ)])
        have hm (s : ℝ) : ‖spatialFourierCoeff V m s‖ ≤ c_v * (1 / (japaneseBracket m) ^ α) := by
          calc
            ‖spatialFourierCoeff V m s‖ ≤ c_v * Real.exp (-β * |(m : ℝ)|) /
                (japaneseBracket m) ^ α := hV.norm_spatialFourierCoeff_le m s
            _ ≤ (c_v * 1) / (japaneseBracket m) ^ α :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hV.cv_nonneg)
                (japaneseBracket_pow_pos m α).le
            _ = c_v * (1 / (japaneseBracket m) ^ α) := by ring
        exact (norm_sub_le _ _).trans ((add_le_add (hm t) (hm t₀)).trans_eq (by ring)))
    simpa using h0
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hlim

/-- Under Fourier conjugation, pointwise multiplication by $V(\cdot, t)$ on $L^2(\mathbb{T})$
equals `potentialToeplitzSeq` on $\ell^2(\mathbb{Z})$. -/
theorem fourierConjEquiv_potentialMulTorus (t : ℝ) :
    fourierConjEquiv (potentialMulTorus V hV t) = potentialToeplitzSeq V hV hα t := by
  apply ext_seqMatrixEntry; intro j k
  rw [seqMatrixEntry_potentialToeplitzSeq, seqMatrixEntry_def, fourierConjEquiv_apply,
    ← fourierIsometry.apply_symm_apply (seqBasis j), fourierIsometry.inner_map_map,
    fourierIsometry_symm_seqBasis, fourierIsometry_symm_seqBasis,
    MeasureTheory.L2.inner_def, spatialFourierCoeff_def, fourierCoeff]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourierLp (T := 2 * Real.pi) 2 j,
    coeFn_fourierLp (T := 2 * Real.pi) 2 k,
    coeFn_potentialMulTorus V hV t (fourierLp (T := 2 * Real.pi) 2 k)] with x hj hk hmul
  rw [RCLike.inner_apply', hj, hmul, hk, ← fourier_neg, neg_sub, sub_eq_add_neg, add_comm k (-j),
    fourier_add, smul_eq_mul]
  ring

@[simp] theorem fourierConjEquiv_symm_potentialToeplitzSeq (t : ℝ) :
    fourierConjEquiv.symm (potentialToeplitzSeq V hV hα t) = potentialMulTorus V hV t := by
  rw [← fourierConjEquiv_potentialMulTorus V hV hα t, StarAlgEquiv.symm_apply_apply]

theorem fourierIsometry_symm_potentialToeplitzSeq (t : ℝ) (f : TorusL2) :
    fourierIsometry.symm (potentialToeplitzSeq V hV hα t (fourierIsometry f)) =
      potentialMulTorus V hV t f := by
  rw [← fourierConjEquiv_symm_apply, fourierConjEquiv_symm_potentialToeplitzSeq]

/-! ### 3. Interaction-picture operator and Dyson series propagator -/

/-- Interaction-picture potential operator $B_I(t) = e^{-\frac{t}{ih} A} B(t) e^{\frac{t}{ih} A}$
on $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
noncomputable def interactionPotentialSeq (h t : ℝ) : SeqL2 →L[ℂ] SeqL2 :=
  (freePropagatorSeq h (-t)).comp ((potentialToeplitzSeq V hV hα t).comp (freePropagatorSeq h t))

@[simp] theorem seqMatrixEntry_interactionPotentialSeq (h t : ℝ) (j k : ℤ) :
    seqMatrixEntry (interactionPotentialSeq V hV hα h t) j k =
      Complex.exp (((t : ℂ) * ((k : ℂ) ^ 2 - (j : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
        spatialFourierCoeff V (j - k) t := by
  rw [interactionPotentialSeq, seqMatrixEntry_comp]
  have hinner : ∀ s : ℤ,
      seqMatrixEntry ((potentialToeplitzSeq V hV hα t).comp (freePropagatorSeq h t)) s k =
        spatialFourierCoeff V (s - k) t * freePropagatorCoeff h t k := fun s ↦ by
    rw [seqMatrixEntry_comp]
    refine (tsum_eq_single k fun m hm ↦ ?_).trans (by simp)
    simp [seqMatrixEntry_freePropagatorSeq, hm]
  simp_rw [hinner, seqMatrixEntry_freePropagatorSeq]
  refine (tsum_eq_single j fun m hm ↦ ?_).trans ?_
  · simp [hm.symm]
  · simp only [↓reduceIte]
    rw [mul_comm (spatialFourierCoeff V (j - k) t), ← mul_assoc, freePropagatorCoeff,
      freePropagatorCoeff]
    push_cast; rw [← Complex.exp_add]; congr 2; ring

@[simp] theorem interactionPotentialSeq_adjoint (h t : ℝ) :
    ContinuousLinearMap.adjoint (interactionPotentialSeq V hV hα h t) =
      interactionPotentialSeq V hV hα h t := by
  rw [interactionPotentialSeq, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, freePropagatorSeq_adjoint, freePropagatorSeq_adjoint,
    potentialToeplitzSeq_adjoint, neg_neg, ContinuousLinearMap.comp_assoc]

theorem norm_interactionPotentialSeq_le (h t : ℝ) :
    ‖interactionPotentialSeq V hV hα h t‖ ≤ potentialNormBound α c_v := by
  rw [interactionPotentialSeq]
  calc
    ‖(freePropagatorSeq h (-t)).comp
        ((potentialToeplitzSeq V hV hα t).comp (freePropagatorSeq h t))‖ ≤
        ‖freePropagatorSeq h (-t)‖ *
          (‖potentialToeplitzSeq V hV hα t‖ * ‖freePropagatorSeq h t‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (potentialNormBound α c_v * 1) :=
      mul_le_mul (norm_freePropagatorSeq_le h (-t))
        (mul_le_mul (norm_potentialToeplitzSeq_le V hV hα t) (norm_freePropagatorSeq_le h t)
          (norm_nonneg _) (potentialNormBound_nonneg α hV.cv_nonneg))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    _ = potentialNormBound α c_v := by ring

theorem continuous_interactionPotentialSeq_apply (h : ℝ) (x : SeqL2) :
    Continuous (fun t : ℝ ↦ interactionPotentialSeq V hV hα h t x) := by
  have hmid : Continuous (fun t : ℝ ↦ potentialToeplitzSeq V hV hα t (freePropagatorSeq h t x)) :=
    (continuous_potentialToeplitzSeq V hV hα).clm_apply (continuous_freePropagatorSeq_apply h x)
  exact (continuous_freePropagatorSeq_prod h).comp (continuous_neg.prodMk hmid)

theorem continuous_interactionPotentialSeq_prod (h : ℝ) :
    Continuous (fun p : ℝ × SeqL2 ↦ interactionPotentialSeq V hV hα h p.1 p.2) :=
  continuous_clm_prod_apply (norm_interactionPotentialSeq_le V hV hα h)
    (continuous_interactionPotentialSeq_apply V hV hα h)

/-- Iterated Dyson series term of order $n$ from initial time $s$ to $t$. -/
noncomputable def dysonTerm (h : ℝ) : ℕ → ℝ → ℝ → SeqL2 → SeqL2
  | 0, _, _, x => x
  | n + 1, s, t, x =>
    ∫ τ in s..t,
      (1 / (Complex.I * (h : ℂ))) •
        interactionPotentialSeq V hV hα h τ (dysonTerm h n s τ x)

@[simp] lemma dysonTerm_zero (h s t : ℝ) (x : SeqL2) : dysonTerm V hV hα h 0 s t x = x := by
  rfl

lemma dysonTerm_succ (h : ℝ) (n : ℕ) (s t : ℝ) (x : SeqL2) :
    dysonTerm V hV hα h (n + 1) s t x =
      ∫ τ in s..t, (1 / (Complex.I * (h : ℂ))) •
        interactionPotentialSeq V hV hα h τ (dysonTerm V hV hα h n s τ x) := by rfl

private lemma continuous_dysonIntegrand (h : ℝ) {f : ℝ → SeqL2} (hf : Continuous f) :
    Continuous (fun τ : ℝ ↦
      (1 / (Complex.I * (h : ℂ))) • interactionPotentialSeq V hV hα h τ (f τ)) :=
  (continuous_const (y := (1 / (Complex.I * (h : ℂ)) : ℂ))).smul
    ((continuous_interactionPotentialSeq_prod V hV hα h).comp (continuous_id.prodMk hf))

theorem dysonTerm_continuous (h : ℝ) (n : ℕ) (s : ℝ) (x : SeqL2) :
    Continuous (fun t : ℝ ↦ dysonTerm V hV hα h n s t x) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hg := continuous_dysonIntegrand V hV hα h ih
    rw [continuous_iff_continuousAt]; intro t
    exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable s t)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).continuousAt

private lemma dysonTerm_add (h : ℝ) (n : ℕ) (s t : ℝ) (x y : SeqL2) :
    dysonTerm V hV hα h n s t (x + y) =
      dysonTerm V hV hα h n s t x + dysonTerm V hV hα h n s t y := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [dysonTerm_succ]
    have hcongr : (fun τ ↦ (1 / (Complex.I * (h : ℂ))) •
          interactionPotentialSeq V hV hα h τ (dysonTerm V hV hα h n s τ (x + y))) =
        (fun τ ↦ (1 / (Complex.I * (h : ℂ))) •
            interactionPotentialSeq V hV hα h τ (dysonTerm V hV hα h n s τ x) +
          (1 / (Complex.I * (h : ℂ))) •
            interactionPotentialSeq V hV hα h τ (dysonTerm V hV hα h n s τ y)) := by
      ext τ; rw [ih τ, map_add, smul_add]
    rw [hcongr, intervalIntegral.integral_add]
    · exact (continuous_dysonIntegrand V hV hα h
        (dysonTerm_continuous V hV hα h n s x)).intervalIntegrable _ _
    · exact (continuous_dysonIntegrand V hV hα h
        (dysonTerm_continuous V hV hα h n s y)).intervalIntegrable _ _

private lemma dysonTerm_smul (h : ℝ) (n : ℕ) (s t : ℝ) (c : ℂ) (x : SeqL2) :
    dysonTerm V hV hα h n s t (c • x) = c • dysonTerm V hV hα h n s t x := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [dysonTerm_succ]
    have hcongr : (fun τ ↦ (1 / (Complex.I * (h : ℂ))) •
          interactionPotentialSeq V hV hα h τ (dysonTerm V hV hα h n s τ (c • x))) =
        (fun τ ↦ c • ((1 / (Complex.I * (h : ℂ))) •
            interactionPotentialSeq V hV hα h τ (dysonTerm V hV hα h n s τ x))) := by
      ext τ; rw [ih τ, map_smul, smul_comm]
    rw [hcongr, intervalIntegral.integral_smul]

private lemma norm_inv_I_mul (h : ℝ) : ‖(1 : ℂ) / (Complex.I * (h : ℂ))‖ = |h|⁻¹ := by
  rw [norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    one_div]

private lemma abs_integral_abs_sub_pow (s t : ℝ) (n : ℕ) :
    |∫ τ in s..t, |τ - s| ^ n| = |t - s| ^ (n + 1) / (n + 1 : ℝ) := by
  rcases le_total s t with hst | hts
  · have hcongr : ∫ τ in s..t, |τ - s| ^ n = ∫ τ in s..t, (τ - s) ^ n := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ ↦ ?_)
      rw [Set.uIoc_of_le hst] at hτ; rw [abs_of_nonneg (sub_nonneg.mpr hτ.1.le)]
    have hd : ∀ τ ∈ Set.uIcc s t,
        HasDerivAt (fun u : ℝ ↦ (u - s) ^ (n + 1) / (n + 1 : ℝ)) ((τ - s) ^ n) τ := fun τ _ ↦ by
      have hne : (n + 1 : ℝ) ≠ 0 := by positivity
      simpa [hne] using (((hasDerivAt_id τ).sub_const s).fun_pow (n + 1)).div_const (n + 1 : ℝ)
    have hftc : ∫ τ in s..t, (τ - s) ^ n = (t - s) ^ (n + 1) / (n + 1 : ℝ) := by
      simpa [sub_self] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_id.sub continuous_const).pow n).intervalIntegrable s t)
    rw [hcongr, hftc, abs_of_nonneg (sub_nonneg.mpr hst),
      abs_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hst) _) (by positivity))]
  · rw [← abs_neg, ← intervalIntegral.integral_symm]
    have hcongr : ∫ τ in t..s, |τ - s| ^ n = ∫ τ in t..s, (s - τ) ^ n := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ ↦ ?_)
      rw [Set.uIoc_of_le hts] at hτ; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
    have hd : ∀ τ ∈ Set.uIcc t s,
        HasDerivAt (fun u : ℝ ↦ -((s - u) ^ (n + 1) / (n + 1 : ℝ))) ((s - τ) ^ n) τ :=
      fun τ _ ↦ by
        have hs : HasDerivAt (fun u : ℝ ↦ s - u) (-1) τ := by
          simpa using (hasDerivAt_id τ).const_sub s
        have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
        refine (((hs.fun_pow (n + 1)).div_const ((n : ℝ) + 1)).fun_neg).congr_deriv ?_
        push_cast; field_simp [hne]
    have hftc : ∫ τ in t..s, (s - τ) ^ n = (s - t) ^ (n + 1) / (n + 1 : ℝ) := by
      simpa [sub_self] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_const.sub continuous_id).pow n).intervalIntegrable t s)
    rw [hcongr, hftc,
      abs_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hts) _) (by positivity)),
      ← abs_of_nonneg (sub_nonneg.mpr hts), abs_sub_comm]

/-- Quantitative factorial bound on `dysonTerm` (valid for all $h \in \mathbb{R}$ with
$|h|^{-1}$). -/
theorem dysonTerm_norm_le_abs (h : ℝ) (n : ℕ) (s t : ℝ) (x : SeqL2) :
    ‖dysonTerm V hV hα h n s t x‖ ≤
      ((potentialNormBound α c_v * |h|⁻¹) * |t - s|) ^ n / (n.factorial : ℝ) * ‖x‖ := by
  let M : ℝ := potentialNormBound α c_v
  let K : ℝ := M * |h|⁻¹
  have hM0 : 0 ≤ M := potentialNormBound_nonneg α hV.cv_nonneg
  have hK0 : 0 ≤ K := mul_nonneg hM0 (inv_nonneg.mpr (abs_nonneg h))
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [dysonTerm_succ]
    let g : ℝ → ℝ := fun τ ↦ (K ^ (n + 1) / (n.factorial : ℝ) * ‖x‖) * |τ - s| ^ n
    have hg_int : IntervalIntegrable g volume s t :=
      (continuous_const.mul ((continuous_id.sub continuous_const).abs.pow n)).intervalIntegrable
        s t
    have hbound : ∀ τ : ℝ,
        ‖(1 / (Complex.I * (h : ℂ))) •
            interactionPotentialSeq V hV hα h τ (dysonTerm V hV hα h n s τ x)‖ ≤ g τ := by
      intro τ
      rw [norm_smul, norm_inv_I_mul]
      calc
        |h|⁻¹ * ‖interactionPotentialSeq V hV hα h τ (dysonTerm V hV hα h n s τ x)‖ ≤
            |h|⁻¹ * (M * ‖dysonTerm V hV hα h n s τ x‖) := by
          gcongr
          exact ((interactionPotentialSeq V hV hα h τ).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (norm_interactionPotentialSeq_le V hV hα h τ)
              (norm_nonneg _))
        _ ≤ |h|⁻¹ * (M * ((K * |τ - s|) ^ n / (n.factorial : ℝ) * ‖x‖)) := by
          gcongr; exact ih τ
        _ = g τ := by simp only [g, K, M]; rw [mul_pow, pow_succ]; ring
    refine (intervalIntegral.norm_integral_le_abs_of_norm_le
      (Eventually.of_forall hbound) hg_int).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ K ^ (n + 1) / (n.factorial : ℝ) * ‖x‖),
      abs_integral_abs_sub_pow, Nat.factorial_succ]
    dsimp only [K, M]
    push_cast; simp only [div_eq_mul_inv, mul_pow, mul_inv]; ring

theorem dysonTerm_norm_le {h : ℝ} (hh : 0 < h) (n : ℕ) (s t : ℝ) (x : SeqL2) :
    ‖dysonTerm V hV hα h n s t x‖ ≤
      ((potentialNormBound α c_v / h) * |t - s|) ^ n / (n.factorial : ℝ) * ‖x‖ := by
  simpa [div_eq_mul_inv, abs_of_pos hh] using dysonTerm_norm_le_abs V hV hα h n s t x

theorem summable_dysonTerm (h s t : ℝ) (x : SeqL2) :
    Summable (fun n : ℕ ↦ dysonTerm V hV hα h n s t x) :=
  Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial ((potentialNormBound α c_v * |h|⁻¹) * |t - s|)).mul_right
      ‖x‖) fun n ↦ dysonTerm_norm_le_abs V hV hα h n s t x

private noncomputable def interactionPropagatorLM (h s t : ℝ) : SeqL2 →ₗ[ℂ] SeqL2 where
  toFun x := ∑' n : ℕ, dysonTerm V hV hα h n s t x
  map_add' x y := by
    simp_rw [dysonTerm_add]
    exact (summable_dysonTerm V hV hα h s t x).tsum_add (summable_dysonTerm V hV hα h s t y)
  map_smul' c x := by
    simp_rw [dysonTerm_smul]
    exact (summable_dysonTerm V hV hα h s t x).tsum_const_smul c

/-- Interaction-picture propagator $U(t, s) = \sum_{n=0}^{\infty} \mathrm{Dyson}_n(s, t)$
on $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
noncomputable def interactionPropagator (h s t : ℝ) : SeqL2 →L[ℂ] SeqL2 :=
  (interactionPropagatorLM V hV hα h s t).mkContinuous
    (Real.exp ((potentialNormBound α c_v * |h|⁻¹) * |t - s|)) fun x ↦ by
    change ‖∑' n : ℕ, dysonTerm V hV hα h n s t x‖ ≤ _
    have hnorm_sum : Summable (fun n : ℕ ↦ ‖dysonTerm V hV hα h n s t x‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ dysonTerm_norm_le_abs V hV hα h n s t x)
        ((Real.summable_pow_div_factorial _).mul_right ‖x‖)
    refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
    have hmaj := hnorm_sum.tsum_le_tsum (fun n ↦ dysonTerm_norm_le_abs V hV hα h n s t x)
      ((Real.summable_pow_div_factorial _).mul_right ‖x‖)
    have hexp :
        (∑' n : ℕ, ((potentialNormBound α c_v * |h|⁻¹) * |t - s|) ^ n / (n.factorial : ℝ)) =
          Real.exp ((potentialNormBound α c_v * |h|⁻¹) * |t - s|) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (congr_fun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) _).symm
    exact hmaj.trans_eq (by rw [tsum_mul_right, hexp])

theorem interactionPropagator_apply (h s t : ℝ) (x : SeqL2) :
    interactionPropagator V hV hα h s t x = ∑' n : ℕ, dysonTerm V hV hα h n s t x := by rfl

@[simp] theorem interactionPropagator_self (h s : ℝ) :
    interactionPropagator V hV hα h s s = ContinuousLinearMap.id ℂ SeqL2 := by
  ext x k
  rw [interactionPropagator_apply, ContinuousLinearMap.id_apply]
  have h0 : ∀ n : ℕ, n ≠ 0 → dysonTerm V hV hα h n s s x = 0 := by
    intro n hn; cases n with
    | zero => exact absurd rfl hn
    | succ m => simp [dysonTerm_succ]
  rw [tsum_eq_single 0 h0, dysonTerm_zero]

theorem continuous_interactionPropagator_apply (h s : ℝ) (x : SeqL2) :
    Continuous (fun t : ℝ ↦ interactionPropagator V hV hα h s t x) := by
  simp_rw [interactionPropagator_apply]
  rw [continuous_iff_continuousAt]; intro t₀
  have hIcc : ContinuousOn (fun t : ℝ ↦ ∑' n : ℕ, dysonTerm V hV hα h n s t x)
      (Set.Icc (t₀ - 1) (t₀ + 1)) := by
    let R : ℝ := |t₀ - s| + 1
    refine continuousOn_tsum (fun n ↦ (dysonTerm_continuous V hV hα h n s x).continuousOn)
      ((Real.summable_pow_div_factorial ((potentialNormBound α c_v * |h|⁻¹) * R)).mul_right ‖x‖)
      fun n t ht ↦ (dysonTerm_norm_le_abs V hV hα h n s t x).trans ?_
    have hdist : |t - s| ≤ R := by
      have ht1 : |t - t₀| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      calc |t - s| = |(t - t₀) + (t₀ - s)| := by ring_nf
        _ ≤ |t - t₀| + |t₀ - s| := abs_add_le _ _
        _ ≤ 1 + |t₀ - s| := by linarith
        _ = R := by ring
    have hK0 : 0 ≤ potentialNormBound α c_v * |h|⁻¹ :=
      mul_nonneg (potentialNormBound_nonneg α hV.cv_nonneg) (inv_nonneg.mpr (abs_nonneg h))
    gcongr
  exact hIcc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Volterra integral equation
$U(t, s) x = x + \frac{1}{ih} \int_s^t B_I(\tau) U(\tau, s) x\,d\tau$. -/
theorem interactionPropagator_integral_eq (h s t : ℝ) (x : SeqL2) :
    interactionPropagator V hV hα h s t x =
      x + ∫ τ in s..t, (1 / (Complex.I * (h : ℂ))) •
        interactionPotentialSeq V hV hα h τ (interactionPropagator V hV hα h s τ x) := by
  let L : ℝ → SeqL2 →L[ℂ] SeqL2 := fun τ ↦
    (1 / (Complex.I * (h : ℂ))) • interactionPotentialSeq V hV hα h τ
  let F : ℕ → ℝ → SeqL2 := fun n τ ↦ L τ (dysonTerm V hV hα h n s τ x)
  let K : ℝ := potentialNormBound α c_v * |h|⁻¹
  let b : ℕ → ℝ → ℝ := fun n _ ↦ K * ((K * |t - s|) ^ n / (n.factorial : ℝ) * ‖x‖)
  have hK0 : 0 ≤ K :=
    mul_nonneg (potentialNormBound_nonneg α hV.cv_nonneg) (inv_nonneg.mpr (abs_nonneg h))
  have hF_bound : ∀ n : ℕ, ∀ᵐ τ ∂volume, τ ∈ Set.uIoc s t → ‖F n τ‖ ≤ b n τ := fun n ↦
    Eventually.of_forall fun τ hτ ↦ by
      have hτs : |τ - s| ≤ |t - s| := by
        rcases le_total s t with hst | hts
        · rw [Set.uIoc_of_le hst] at hτ
          rw [abs_of_nonneg (sub_nonneg.mpr hτ.1.le), abs_of_nonneg (sub_nonneg.mpr hst)]
          linarith [hτ.2]
        · rw [Set.uIoc_comm, Set.uIoc_of_le hts] at hτ
          rw [abs_sub_comm τ s, abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hτ.2),
            abs_of_nonneg (sub_nonneg.mpr hts)]
          linarith [hτ.1]
      change ‖(1 / (Complex.I * (h : ℂ))) •
          interactionPotentialSeq V hV hα h τ (dysonTerm V hV hα h n s τ x)‖ ≤ _
      rw [norm_smul, norm_inv_I_mul]
      calc
        |h|⁻¹ * ‖interactionPotentialSeq V hV hα h τ (dysonTerm V hV hα h n s τ x)‖ ≤
            K * ‖dysonTerm V hV hα h n s τ x‖ := by
          rw [show K = potentialNormBound α c_v * |h|⁻¹ from rfl, mul_comm _ |h|⁻¹, mul_assoc]
          exact mul_le_mul_of_nonneg_left (((interactionPotentialSeq V hV hα h τ).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (norm_interactionPotentialSeq_le V hV hα h τ)
              (norm_nonneg _))) (inv_nonneg.mpr (abs_nonneg h))
        _ ≤ K * ((K * |τ - s|) ^ n / (n.factorial : ℝ) * ‖x‖) := by
          gcongr; exact dysonTerm_norm_le_abs V hV hα h n s τ x
        _ ≤ b n τ := by dsimp only [b]; gcongr
  have hhas : HasSum (fun n : ℕ ↦ ∫ τ in s..t, F n τ)
      (∫ τ in s..t, L τ (interactionPropagator V hV hα h s τ x)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence b
      (fun n ↦ (continuous_dysonIntegrand V hV hα h
        (dysonTerm_continuous V hV hα h n s x)).aestronglyMeasurable)
      hF_bound (ae_of_all _ fun _ _ ↦
        ((Real.summable_pow_div_factorial (K * |t - s|)).mul_right ‖x‖).mul_left K)
      (intervalIntegrable_const (c := ∑' n : ℕ, K * ((K * |t - s|) ^ n / (n.factorial : ℝ) * ‖x‖)))
      (ae_of_all _ fun τ _ ↦ ?_)
    rw [interactionPropagator_apply]
    exact (L τ).hasSum (summable_dysonTerm V hV hα h s τ x).hasSum
  change HasSum (fun n : ℕ ↦ dysonTerm V hV hα h (n + 1) s t x) _ at hhas
  simp only [L, smul_apply] at hhas
  rw [interactionPropagator_apply, (summable_dysonTerm V hV hα h s t x).tsum_eq_zero_add,
    dysonTerm_zero, hhas.tsum_eq]

/-- Interaction-picture ODE $\frac{d}{dt} U(t, s) x = \frac{1}{ih} B_I(t) U(t, s) x$. -/
theorem interactionPropagator_hasDerivAt (h s t : ℝ) (x : SeqL2) :
    HasDerivAt (fun τ : ℝ ↦ interactionPropagator V hV hα h s τ x)
      ((1 / (Complex.I * (h : ℂ))) •
        interactionPotentialSeq V hV hα h t (interactionPropagator V hV hα h s t x)) t := by
  have hg := continuous_dysonIntegrand V hV hα h
    (continuous_interactionPropagator_apply V hV hα h s x)
  have hderiv := (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable s t)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add x
  have hfun : (fun τ : ℝ ↦ x + ∫ u in s..τ, (1 / (Complex.I * (h : ℂ))) •
        interactionPotentialSeq V hV hα h u (interactionPropagator V hV hα h s u x)) =
      fun τ : ℝ ↦ interactionPropagator V hV hα h s τ x :=
    funext fun τ ↦ (interactionPropagator_integral_eq V hV hα h s τ x).symm
  rwa [hfun] at hderiv

private lemma re_inner_skewHermitian_interaction_eq_zero (h t : ℝ) (y : SeqL2) :
    RCLike.re ⟪y, (1 / (Complex.I * (h : ℂ))) •
      interactionPotentialSeq V hV hα h t y⟫_ℂ = 0 := by
  have him : (⟪y, interactionPotentialSeq V hV hα h t y⟫_ℂ).im = 0 := by
    have hconj : starRingEnd ℂ ⟪y, interactionPotentialSeq V hV hα h t y⟫_ℂ =
        ⟪y, interactionPotentialSeq V hV hα h t y⟫_ℂ := by
      rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
        interactionPotentialSeq_adjoint]
    have him' := congr_arg Complex.im hconj
    simp only [Complex.conj_im] at him'
    linarith
  rw [inner_smul_right, RCLike.re_to_complex, Complex.mul_re]
  by_cases hh : h = 0
  · simp [hh]
  · simp [him, div_eq_mul_inv, Complex.inv_I]

/-- Norm conservation $\|\phi(t)\| = \|\phi(s)\|$ for solutions of
$\dot\phi = \frac{1}{ih} B_I(t) \phi$. -/
theorem norm_const_of_hasDerivAt_interaction (h : ℝ) {ϕ : ℝ → SeqL2}
    (hϕ : ∀ t : ℝ, HasDerivAt ϕ
      ((1 / (Complex.I * (h : ℂ))) • interactionPotentialSeq V hV hα h t (ϕ t)) t)
    (s t : ℝ) : ‖ϕ t‖ = ‖ϕ s‖ := by
  have hnorm_sq : ∀ u : ℝ, HasDerivAt (fun τ : ℝ ↦ ‖ϕ τ‖ ^ 2) (0 : ℝ) u := fun u ↦ by
    have hre := (Complex.reCLM.hasFDerivAt (x := ⟪ϕ u, ϕ u⟫_ℂ)).comp_hasDerivAt u
      ((hϕ u).inner ℂ (hϕ u))
    have hfun : (⇑Complex.reCLM ∘ fun τ : ℝ ↦ ⟪ϕ τ, ϕ τ⟫_ℂ) = fun τ : ℝ ↦ ‖ϕ τ‖ ^ 2 := by
      ext τ
      rw [Function.comp_apply, Complex.reCLM_apply, ← RCLike.re_to_complex,
        inner_self_eq_norm_sq]
    have h0 := re_inner_skewHermitian_interaction_eq_zero V hV hα h u (ϕ u)
    have hval : Complex.reCLM (⟪ϕ u, (1 / (Complex.I * (h : ℂ))) •
          interactionPotentialSeq V hV hα h u (ϕ u)⟫_ℂ +
        ⟪(1 / (Complex.I * (h : ℂ))) •
          interactionPotentialSeq V hV hα h u (ϕ u), ϕ u⟫_ℂ) = 0 := by
      have hswap :
          ⟪(1 / (Complex.I * (h : ℂ))) • interactionPotentialSeq V hV hα h u (ϕ u), ϕ u⟫_ℂ =
            starRingEnd ℂ ⟪ϕ u, (1 / (Complex.I * (h : ℂ))) •
              interactionPotentialSeq V hV hα h u (ϕ u)⟫_ℂ := (inner_conj_symm _ _).symm
      change (⟪ϕ u, _⟫_ℂ + ⟪_, ϕ u⟫_ℂ).re = 0
      rw [Complex.add_re, hswap, Complex.conj_re, ← RCLike.re_to_complex, h0, add_zero]
    rw [hfun, hval] at hre
    exact hre
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <|
    is_const_of_deriv_eq_zero (fun u ↦ (hnorm_sq u).differentiableAt)
      (fun u ↦ (hnorm_sq u).deriv) t s

theorem eq_zero_of_hasDerivAt_interaction (h : ℝ) {ϕ : ℝ → SeqL2}
    (hϕ : ∀ t : ℝ, HasDerivAt ϕ
      ((1 / (Complex.I * (h : ℂ))) • interactionPotentialSeq V hV hα h t (ϕ t)) t)
    {s : ℝ} (hs : ϕ s = 0) (t : ℝ) : ϕ t = 0 := by
  have hnorm := norm_const_of_hasDerivAt_interaction V hV hα h hϕ s t
  rw [hs, norm_zero] at hnorm; exact norm_eq_zero.mp hnorm

theorem eq_interactionPropagator_of_hasDerivAt (h : ℝ) {ϕ : ℝ → SeqL2}
    (hϕ : ∀ t : ℝ, HasDerivAt ϕ
      ((1 / (Complex.I * (h : ℂ))) • interactionPotentialSeq V hV hα h t (ϕ t)) t)
    {s : ℝ} {x₀ : SeqL2} (hs : ϕ s = x₀) (t : ℝ) :
    ϕ t = interactionPropagator V hV hα h s t x₀ := by
  have hdiff : ∀ τ : ℝ, HasDerivAt (fun u ↦ ϕ u - interactionPropagator V hV hα h s u x₀)
      ((1 / (Complex.I * (h : ℂ))) • interactionPotentialSeq V hV hα h τ
        (ϕ τ - interactionPropagator V hV hα h s τ x₀)) τ := fun τ ↦ by
    simpa [map_sub, smul_sub] using
      (hϕ τ).fun_sub (interactionPropagator_hasDerivAt V hV hα h s τ x₀)
  have h0 : ϕ s - interactionPropagator V hV hα h s s x₀ = 0 := by
    rw [hs, interactionPropagator_self, ContinuousLinearMap.id_apply, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_hasDerivAt_interaction V hV hα h hdiff h0 t)

theorem interactionPropagator_comp (h s r t : ℝ) :
    (interactionPropagator V hV hα h r t).comp (interactionPropagator V hV hα h s r) =
      interactionPropagator V hV hα h s t := by
  ext x : 1; rw [ContinuousLinearMap.comp_apply]
  exact (eq_interactionPropagator_of_hasDerivAt V hV hα h (s := r)
    (x₀ := interactionPropagator V hV hα h s r x)
    (fun τ ↦ interactionPropagator_hasDerivAt V hV hα h s τ x) rfl t).symm

@[simp] theorem norm_interactionPropagator_apply (h s t : ℝ) (x : SeqL2) :
    ‖interactionPropagator V hV hα h s t x‖ = ‖x‖ := by
  simpa [interactionPropagator_self] using norm_const_of_hasDerivAt_interaction V hV hα h
    (fun τ ↦ interactionPropagator_hasDerivAt V hV hα h s τ x) s t

@[simp] theorem interactionPropagator_adjoint (h s t : ℝ) :
    ContinuousLinearMap.adjoint (interactionPropagator V hV hα h s t) =
      interactionPropagator V hV hα h t s := by
  have hisom : ContinuousLinearMap.adjoint (interactionPropagator V hV hα h s t) ∘L
      interactionPropagator V hV hα h s t = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp
      (norm_interactionPropagator_apply V hV hα h s t)
  have hright : interactionPropagator V hV hα h s t ∘L
      interactionPropagator V hV hα h t s = 1 := by
    rw [interactionPropagator_comp, interactionPropagator_self]; rfl
  calc
    ContinuousLinearMap.adjoint (interactionPropagator V hV hα h s t) =
        ContinuousLinearMap.adjoint (interactionPropagator V hV hα h s t) ∘L 1 := by
      simp [ContinuousLinearMap.one_def]
    _ = (ContinuousLinearMap.adjoint (interactionPropagator V hV hα h s t) ∘L
          interactionPropagator V hV hα h s t) ∘L interactionPropagator V hV hα h t s := by
      rw [ContinuousLinearMap.comp_assoc, hright]
    _ = interactionPropagator V hV hα h t s := by
      rw [hisom, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

theorem interactionPropagator_mem_unitary (h s t : ℝ) :
    interactionPropagator V hV hα h s t ∈ unitary (SeqL2 →L[ℂ] SeqL2) := by
  rw [Unitary.mem_iff]
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.one_def, interactionPropagator_adjoint]
  exact ⟨(interactionPropagator_comp V hV hα h s t s).trans (interactionPropagator_self _ _ _ _ _),
    (interactionPropagator_comp V hV hα h t s t).trans (interactionPropagator_self _ _ _ _ _)⟩

/-! ### 4. Schrödinger propagator, monodromy operator, and coordinate ODE -/

/-- Two-parameter Schrödinger evolution
$W(t, s) = e^{\frac{t}{ih} A} U(t, s) e^{-\frac{s}{ih} A}$
on $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
noncomputable def schrodingerEvolutionSeq (h s t : ℝ) : SeqL2 →L[ℂ] SeqL2 :=
  (freePropagatorSeq h t).comp
    ((interactionPropagator V hV hα h s t).comp (freePropagatorSeq h (-s)))

/-- Schrödinger propagator $W(t) = e^{\frac{t}{ih} A} U(t, 0)$
on $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
noncomputable def schrodingerPropagatorSeq (h t : ℝ) : SeqL2 →L[ℂ] SeqL2 :=
  (freePropagatorSeq h t).comp (interactionPropagator V hV hα h 0 t)

/-- Monodromy operator $\mathcal{M} = W(2\pi)$ on $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
noncomputable def monodromySeq (h : ℝ) : SeqL2 →L[ℂ] SeqL2 :=
  schrodingerPropagatorSeq V hV hα h (2 * Real.pi)

/-- Schrödinger propagator $W(t)$ on $L^2(\mathbb{R}/2\pi\mathbb{Z})$. -/
noncomputable def schrodingerPropagatorTorus (h t : ℝ) : TorusL2 →L[ℂ] TorusL2 :=
  fourierConjEquiv.symm (schrodingerPropagatorSeq V hV hα h t)

/-- Monodromy operator $\mathcal{M} = W(2\pi)$ on $L^2(\mathbb{R}/2\pi\mathbb{Z})$. -/
noncomputable def monodromyTorus (h : ℝ) : TorusL2 →L[ℂ] TorusL2 :=
  fourierConjEquiv.symm (monodromySeq V hV hα h)

lemma monodromySeq_def (h : ℝ) :
    monodromySeq V hV hα h = schrodingerPropagatorSeq V hV hα h (2 * Real.pi) := by rfl

lemma schrodingerPropagatorTorus_def (h t : ℝ) :
    schrodingerPropagatorTorus V hV hα h t =
      fourierConjEquiv.symm (schrodingerPropagatorSeq V hV hα h t) := by rfl

lemma monodromyTorus_def (h : ℝ) :
    monodromyTorus V hV hα h = fourierConjEquiv.symm (monodromySeq V hV hα h) := by rfl

lemma schrodingerPropagatorSeq_eq_evolution (h t : ℝ) :
    schrodingerPropagatorSeq V hV hα h t = schrodingerEvolutionSeq V hV hα h 0 t := by
  simp [schrodingerPropagatorSeq, schrodingerEvolutionSeq]

@[simp] theorem schrodingerEvolutionSeq_self (h s : ℝ) :
    schrodingerEvolutionSeq V hV hα h s s = ContinuousLinearMap.id ℂ SeqL2 := by
  rw [schrodingerEvolutionSeq, interactionPropagator_self, ContinuousLinearMap.id_comp,
    ← freePropagatorSeq_add, add_neg_cancel, freePropagatorSeq_zero]

@[simp] theorem schrodingerPropagatorSeq_zero (h : ℝ) :
    schrodingerPropagatorSeq V hV hα h 0 = ContinuousLinearMap.id ℂ SeqL2 := by
  rw [schrodingerPropagatorSeq_eq_evolution, schrodingerEvolutionSeq_self]

@[simp] theorem schrodingerPropagatorTorus_zero (h : ℝ) :
    schrodingerPropagatorTorus V hV hα h 0 = ContinuousLinearMap.id ℂ TorusL2 := by
  rw [schrodingerPropagatorTorus, schrodingerPropagatorSeq_zero, ← ContinuousLinearMap.one_def,
    map_one, ContinuousLinearMap.one_def]

theorem schrodingerEvolutionSeq_comp (h s r t : ℝ) :
    (schrodingerEvolutionSeq V hV hα h r t).comp (schrodingerEvolutionSeq V hV hα h s r) =
      schrodingerEvolutionSeq V hV hα h s t := by
  simp only [schrodingerEvolutionSeq]
  calc
    (freePropagatorSeq h t).comp
        (((interactionPropagator V hV hα h r t).comp (freePropagatorSeq h (-r))).comp
          ((freePropagatorSeq h r).comp
            ((interactionPropagator V hV hα h s r).comp (freePropagatorSeq h (-s))))) =
        (freePropagatorSeq h t).comp
          (((interactionPropagator V hV hα h r t).comp
              (((freePropagatorSeq h (-r)).comp (freePropagatorSeq h r)).comp
                (interactionPropagator V hV hα h s r))).comp (freePropagatorSeq h (-s))) := by
      simp only [ContinuousLinearMap.comp_assoc]
    _ = (freePropagatorSeq h t).comp
          ((interactionPropagator V hV hα h s t).comp (freePropagatorSeq h (-s))) := by
      rw [← freePropagatorSeq_add, neg_add_cancel, freePropagatorSeq_zero,
        ContinuousLinearMap.id_comp, interactionPropagator_comp]

theorem schrodingerEvolutionSeq_mem_unitary (h s t : ℝ) :
    schrodingerEvolutionSeq V hV hα h s t ∈ unitary (SeqL2 →L[ℂ] SeqL2) := by
  rw [schrodingerEvolutionSeq]
  exact Submonoid.mul_mem (unitary _) (freePropagatorSeq_mem_unitary h t)
    (Submonoid.mul_mem (unitary _) (interactionPropagator_mem_unitary V hV hα h s t)
      (freePropagatorSeq_mem_unitary h (-s)))

theorem schrodingerPropagatorSeq_mem_unitary (h t : ℝ) :
    schrodingerPropagatorSeq V hV hα h t ∈ unitary (SeqL2 →L[ℂ] SeqL2) := by
  rw [schrodingerPropagatorSeq_eq_evolution]
  exact schrodingerEvolutionSeq_mem_unitary V hV hα h 0 t

@[simp] theorem norm_schrodingerPropagatorSeq_apply (h t : ℝ) (x : SeqL2) :
    ‖schrodingerPropagatorSeq V hV hα h t x‖ = ‖x‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (schrodingerPropagatorSeq_mem_unitary V hV hα h t) x

theorem monodromySeq_mem_unitary (h : ℝ) :
    monodromySeq V hV hα h ∈ unitary (SeqL2 →L[ℂ] SeqL2) :=
  schrodingerPropagatorSeq_mem_unitary V hV hα h (2 * Real.pi)

theorem schrodingerPropagatorTorus_mem_unitary (h t : ℝ) :
    schrodingerPropagatorTorus V hV hα h t ∈ unitary (TorusL2 →L[ℂ] TorusL2) := by
  rw [← fourierConjEquiv_mem_unitary_iff, schrodingerPropagatorTorus, StarAlgEquiv.apply_symm_apply]
  exact schrodingerPropagatorSeq_mem_unitary V hV hα h t

theorem monodromyTorus_mem_unitary (h : ℝ) :
    monodromyTorus V hV hα h ∈ unitary (TorusL2 →L[ℂ] TorusL2) :=
  schrodingerPropagatorTorus_mem_unitary V hV hα h (2 * Real.pi)

theorem seqMatrixEntry_monodromySeq_eq_star_inv (h : ℝ) (j k : ℤ) :
    seqMatrixEntry (monodromySeq V hV hα h) j k =
      star (seqMatrixEntry (ContinuousLinearMap.adjoint (monodromySeq V hV hα h)) k j) := by
  rw [seqMatrixEntry_adjoint, star_star]

theorem continuous_schrodingerEvolutionSeq_apply (h s : ℝ) (y₀ : SeqL2) :
    Continuous (fun t : ℝ ↦ schrodingerEvolutionSeq V hV hα h s t y₀) :=
  (continuous_freePropagatorSeq_prod h).comp
    (continuous_id.prodMk
      (continuous_interactionPropagator_apply V hV hα h s (freePropagatorSeq h (-s) y₀)))

theorem continuous_schrodingerPropagatorSeq_apply (h : ℝ) (x₀ : SeqL2) :
    Continuous (fun t : ℝ ↦ schrodingerPropagatorSeq V hV hα h t x₀) := by
  simpa [schrodingerPropagatorSeq_eq_evolution] using
    continuous_schrodingerEvolutionSeq_apply V hV hα h 0 x₀

/-- Coordinate differential equation solved by $\psi(t) = W(t, s) y_0$:
$\dot\psi_k(t) = \frac{1}{ih}\left(k^2 \psi_k(t) + \sum_{j \in \mathbb{Z}}
v_{k-j}(t) \psi_j(t)\right)$. -/
theorem schrodingerEvolutionSeq_hasDerivAt_coord (h s t : ℝ) (y₀ : SeqL2) (k : ℤ) :
    HasDerivAt (fun τ : ℝ ↦ (schrodingerEvolutionSeq V hV hα h s τ y₀) k)
      (((k : ℂ) ^ 2 * (schrodingerEvolutionSeq V hV hα h s t y₀) k +
          ∑' j : ℤ, spatialFourierCoeff V (k - j) t *
            (schrodingerEvolutionSeq V hV hα h s t y₀) j) /
        (Complex.I * (h : ℂ))) t := by
  let x₀ : SeqL2 := freePropagatorSeq h (-s) y₀
  let θ : ℝ → SeqL2 := fun τ ↦ interactionPropagator V hV hα h s τ x₀
  have hθ_coord : HasDerivAt (fun τ : ℝ ↦ (θ τ) k)
      (((1 / (Complex.I * (h : ℂ))) • interactionPotentialSeq V hV hα h t (θ t)) k) t :=
    ((lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (interactionPropagator_hasDerivAt V hV hα h s t x₀)
  have hprod := (hasDerivAt_freePropagatorCoeff h t k).fun_mul hθ_coord
  have hfun : (fun τ : ℝ ↦ freePropagatorCoeff h τ k * (θ τ) k) =
      fun τ : ℝ ↦ (schrodingerEvolutionSeq V hV hα h s τ y₀) k := by
    ext τ
    rw [schrodingerEvolutionSeq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      freePropagatorSeq_apply]
  rw [hfun] at hprod
  refine hprod.congr_deriv ?_
  have hBI :
      ((1 / (Complex.I * (h : ℂ))) • interactionPotentialSeq V hV hα h t (θ t)) k =
        (1 / (Complex.I * (h : ℂ))) * (freePropagatorCoeff h (-t) k *
          ∑' j : ℤ, spatialFourierCoeff V (k - j) t *
            (schrodingerEvolutionSeq V hV hα h s t y₀) j) := by
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, interactionPotentialSeq,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, freePropagatorSeq_apply,
      potentialToeplitzSeq_apply]
    rfl
  rw [hBI]
  have hmul :
      freePropagatorCoeff h t k * ((1 / (Complex.I * (h : ℂ))) * (freePropagatorCoeff h (-t) k *
          ∑' j : ℤ, spatialFourierCoeff V (k - j) t *
            (schrodingerEvolutionSeq V hV hα h s t y₀) j)) =
        (1 / (Complex.I * (h : ℂ))) * ∑' j : ℤ, spatialFourierCoeff V (k - j) t *
          (schrodingerEvolutionSeq V hV hα h s t y₀) j := by
    calc
      freePropagatorCoeff h t k * ((1 / (Complex.I * (h : ℂ))) * (freePropagatorCoeff h (-t) k *
          ∑' j : ℤ, spatialFourierCoeff V (k - j) t *
            (schrodingerEvolutionSeq V hV hα h s t y₀) j)) =
          (freePropagatorCoeff h t k * freePropagatorCoeff h (-t) k) *
            ((1 / (Complex.I * (h : ℂ))) * ∑' j : ℤ, spatialFourierCoeff V (k - j) t *
              (schrodingerEvolutionSeq V hV hα h s t y₀) j) := by ring
      _ = (1 / (Complex.I * (h : ℂ))) * ∑' j : ℤ, spatialFourierCoeff V (k - j) t *
            (schrodingerEvolutionSeq V hV hα h s t y₀) j := by
        rw [freePropagatorCoeff_mul_neg, one_mul]
  change ((k : ℂ) ^ 2 / (Complex.I * (h : ℂ))) * freePropagatorCoeff h t k * (θ t) k +
      freePropagatorCoeff h t k * _ = _
  rw [mul_assoc _ (freePropagatorCoeff h t k) ((θ t) k), hmul]
  have hW : freePropagatorCoeff h t k * (θ t) k = (schrodingerEvolutionSeq V hV hα h s t y₀) k := by
    rw [schrodingerEvolutionSeq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      freePropagatorSeq_apply]
  rw [hW]; ring

theorem schrodingerPropagatorSeq_hasDerivAt_coord (h t : ℝ) (x₀ : SeqL2) (k : ℤ) :
    HasDerivAt (fun τ : ℝ ↦ (schrodingerPropagatorSeq V hV hα h τ x₀) k)
      (((k : ℂ) ^ 2 * (schrodingerPropagatorSeq V hV hα h t x₀) k +
          ∑' j : ℤ, spatialFourierCoeff V (k - j) t *
            (schrodingerPropagatorSeq V hV hα h t x₀) j) /
        (Complex.I * (h : ℂ))) t := by
  simpa [schrodingerPropagatorSeq_eq_evolution] using
    schrodingerEvolutionSeq_hasDerivAt_coord V hV hα h 0 t x₀ k

theorem schrodingerPropagatorSeq_deriv_coord_mul {h : ℝ} (hh : 0 < h) (t : ℝ) (x₀ : SeqL2)
    (k : ℤ) :
    (Complex.I * (h : ℂ)) * deriv (fun τ : ℝ ↦ (schrodingerPropagatorSeq V hV hα h τ x₀) k) t =
      (k : ℂ) ^ 2 * (schrodingerPropagatorSeq V hV hα h t x₀) k +
        ∑' j : ℤ, spatialFourierCoeff V (k - j) t *
          (schrodingerPropagatorSeq V hV hα h t x₀) j := by
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  rw [(schrodingerPropagatorSeq_hasDerivAt_coord V hV hα h t x₀ k).deriv]
  field_simp [Complex.I_ne_zero, hh0]

end WithPotential

/-- Product-rule transformation into the interaction picture for a differentiable coordinate
curve: $\frac{d}{dt}(e^{-\frac{t}{ih} k^2} u_k(t)) = e^{-\frac{t}{ih} k^2}
(u'_k(t) - \frac{k^2}{ih} u_k(t))$. -/
theorem hasDerivAt_interaction_coord (h t : ℝ) (k : ℤ) {u : ℝ → ℂ} {u' : ℂ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun τ : ℝ ↦ freePropagatorCoeff h (-τ) k * u τ)
      (freePropagatorCoeff h (-t) k * (u' - ((k : ℂ) ^ 2 / (Complex.I * (h : ℂ))) * u t)) t := by
  have hexp : HasDerivAt (fun τ : ℝ ↦ freePropagatorCoeff h (-τ) k)
      (-(((k : ℂ) ^ 2 / (Complex.I * (h : ℂ))) * freePropagatorCoeff h (-t) k)) t := by
    simpa [Function.comp_def, smul_eq_mul] using
      (hasDerivAt_freePropagatorCoeff h (-t) k).scomp t (hasDerivAt_neg t)
  refine (hexp.fun_mul hu).congr_deriv ?_; ring

section WithPotentialUniq

variable (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
  (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α)

/-- Uniqueness of norm-continuous solutions $u : \mathbb{R} \to \ell^2(\mathbb{Z})$ to the
coordinate Schrödinger initial-value problem with $u(s) = y_0$. -/
theorem eq_schrodingerEvolutionSeq_of_hasDerivAt_coord (h : ℝ) {u : ℝ → SeqL2}
    (hu_cont : Continuous u)
    (hu_ode : ∀ (k : ℤ) (t : ℝ),
      HasDerivAt (fun τ : ℝ ↦ (u τ) k)
        (((k : ℂ) ^ 2 * (u t) k +
            ∑' j : ℤ, spatialFourierCoeff V (k - j) t * (u t) j) /
          (Complex.I * (h : ℂ))) t)
    {s : ℝ} {y₀ : SeqL2} (hs : u s = y₀) (t : ℝ) :
    u t = schrodingerEvolutionSeq V hV hα h s t y₀ := by
  let ϕ : ℝ → SeqL2 := fun τ ↦ freePropagatorSeq h (-τ) (u τ)
  have hϕ_cont : Continuous ϕ :=
    (continuous_freePropagatorSeq_prod h).comp (continuous_neg.prodMk hu_cont)
  let z : ℝ → SeqL2 := fun τ ↦
    (1 / (Complex.I * (h : ℂ))) • interactionPotentialSeq V hV hα h τ (ϕ τ)
  let Φ : ℝ → SeqL2 := fun τ ↦ ϕ s + ∫ σ in s..τ, z σ
  have hz_cont := continuous_dysonIntegrand V hV hα h hϕ_cont
  have hΦ_deriv : ∀ τ : ℝ, HasDerivAt Φ (z τ) τ := fun τ ↦
    (intervalIntegral.integral_hasDerivAt_right (hz_cont.intervalIntegrable s τ)
      hz_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hz_cont.continuousAt).const_add (ϕ s)
  have hϕ_coord : ∀ (k : ℤ) (τ : ℝ), HasDerivAt (fun σ : ℝ ↦ (ϕ σ) k) ((z τ) k) τ := by
    intro k τ
    have hfun : (fun σ : ℝ ↦ (ϕ σ) k) = fun σ : ℝ ↦ freePropagatorCoeff h (-σ) k * (u σ) k := by
      ext σ; rw [freePropagatorSeq_apply]
    rw [hfun]
    refine (hasDerivAt_interaction_coord h τ k (hu_ode k τ)).congr_deriv ?_
    have hff : freePropagatorSeq h τ (ϕ τ) = u τ := by
      ext j; rw [freePropagatorSeq_apply, freePropagatorSeq_apply, ← mul_assoc,
        freePropagatorCoeff_mul_neg, one_mul]
    have hz_eq : (z τ) k = (1 / (Complex.I * (h : ℂ))) * (freePropagatorCoeff h (-τ) k *
        ∑' j : ℤ, spatialFourierCoeff V (k - j) τ * (u τ) j) := by
      dsimp only [z]
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, interactionPotentialSeq,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hff,
        freePropagatorSeq_apply, potentialToeplitzSeq_apply]
    rw [hz_eq]; ring
  have hϕ_eq_Φ : ∀ τ : ℝ, ϕ τ = Φ τ := fun τ ↦ by
    ext k
    have hd_sub : ∀ σ : ℝ, HasDerivAt (fun σ' : ℝ ↦ (ϕ σ') k - (Φ σ') k) 0 σ := fun σ ↦ by
      have hk_Φ : HasDerivAt (fun σ' : ℝ ↦ (Φ σ') k) ((z σ) k) σ :=
        ((lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt σ
          (hΦ_deriv σ)
      simpa [sub_self] using (hϕ_coord k σ).fun_sub hk_Φ
    have hconst := is_const_of_deriv_eq_zero (fun σ ↦ (hd_sub σ).differentiableAt)
      (fun σ ↦ (hd_sub σ).deriv) τ s
    rw [show (ϕ s) k - (Φ s) k = 0 by simp [Φ]] at hconst
    exact sub_eq_zero.mp hconst
  have hϕ_ode : ∀ τ : ℝ, HasDerivAt ϕ (z τ) τ := fun τ ↦ by
    rw [show ϕ = Φ from funext hϕ_eq_Φ]; exact hΦ_deriv τ
  have hϕ_sol := eq_interactionPropagator_of_hasDerivAt V hV hα h (s := s)
    (x₀ := freePropagatorSeq h (-s) y₀) hϕ_ode (by simp [ϕ, hs]) t
  calc
    u t = freePropagatorSeq h t (ϕ t) := by
      ext k; rw [freePropagatorSeq_apply, freePropagatorSeq_apply, ← mul_assoc,
        freePropagatorCoeff_mul_neg, one_mul]
    _ = schrodingerEvolutionSeq V hV hα h s t y₀ := by
      rw [hϕ_sol, schrodingerEvolutionSeq, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply]

theorem eq_schrodingerPropagatorSeq_of_hasDerivAt_coord (h : ℝ) {u : ℝ → SeqL2}
    (hu_cont : Continuous u)
    (hu_ode : ∀ (k : ℤ) (t : ℝ),
      HasDerivAt (fun τ : ℝ ↦ (u τ) k)
        (((k : ℂ) ^ 2 * (u t) k +
            ∑' j : ℤ, spatialFourierCoeff V (k - j) t * (u t) j) /
          (Complex.I * (h : ℂ))) t)
    {x₀ : SeqL2} (h0 : u 0 = x₀) (t : ℝ) :
    u t = schrodingerPropagatorSeq V hV hα h t x₀ := by
  rw [schrodingerPropagatorSeq_eq_evolution]
  exact eq_schrodingerEvolutionSeq_of_hasDerivAt_coord V hV hα h hu_cont hu_ode h0 t

/-- Floquet periodicity $W(t + 2\pi) = W(t) \mathcal{M}$. -/
theorem schrodingerPropagatorSeq_add_two_pi (h t : ℝ) :
    schrodingerPropagatorSeq V hV hα h (t + 2 * Real.pi) =
      (schrodingerPropagatorSeq V hV hα h t).comp (monodromySeq V hV hα h) := by
  ext x₀ : 1; rw [ContinuousLinearMap.comp_apply]
  let u : ℝ → SeqL2 := fun τ ↦ schrodingerPropagatorSeq V hV hα h (τ + 2 * Real.pi) x₀
  have hu_cont : Continuous u :=
    (continuous_schrodingerPropagatorSeq_apply V hV hα h x₀).comp
      (continuous_id.add continuous_const)
  have hu_ode : ∀ (k : ℤ) (τ : ℝ),
      HasDerivAt (fun σ : ℝ ↦ (u σ) k)
        (((k : ℂ) ^ 2 * (u τ) k +
            ∑' j : ℤ, spatialFourierCoeff V (k - j) τ * (u τ) j) /
          (Complex.I * (h : ℂ))) τ := fun k τ ↦ by
    have hcomp := (schrodingerPropagatorSeq_hasDerivAt_coord V hV hα h (τ + 2 * Real.pi) x₀ k).scomp
      τ ((hasDerivAt_id' τ).add_const (2 * Real.pi))
    have hper : ∀ j : ℤ,
        spatialFourierCoeff V (k - j) (τ + 2 * Real.pi) = spatialFourierCoeff V (k - j) τ :=
      fun j ↦ periodic_spatialFourierCoeff hV.periodic_time (k - j) τ
    simpa [u, Function.comp_def, hper] using hcomp
  exact eq_schrodingerPropagatorSeq_of_hasDerivAt_coord V hV hα h hu_cont hu_ode
    (x₀ := monodromySeq V hV hα h x₀) (by simp [u, monodromySeq]) t

/-- Inverse monodromy identity $W(-2\pi) = \mathcal{M}^*$. -/
theorem schrodingerPropagatorSeq_neg_two_pi_eq_adjoint_monodromySeq (h : ℝ) :
    schrodingerPropagatorSeq V hV hα h (-2 * Real.pi) =
      ContinuousLinearMap.adjoint (monodromySeq V hV hα h) := by
  have hcomp_id : (schrodingerPropagatorSeq V hV hα h (-2 * Real.pi)).comp
      (monodromySeq V hV hα h) = ContinuousLinearMap.id ℂ SeqL2 := by
    ext x₀ : 1; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    let v : ℝ → SeqL2 := fun τ ↦
      schrodingerPropagatorSeq V hV hα h (τ - 2 * Real.pi) (monodromySeq V hV hα h x₀)
    have hv_cont : Continuous v :=
      (continuous_schrodingerPropagatorSeq_apply V hV hα h (monodromySeq V hV hα h x₀)).comp
        (continuous_id.sub continuous_const)
    have hv_ode : ∀ (k : ℤ) (τ : ℝ),
        HasDerivAt (fun σ : ℝ ↦ (v σ) k)
          (((k : ℂ) ^ 2 * (v τ) k +
              ∑' j : ℤ, spatialFourierCoeff V (k - j) τ * (v τ) j) /
            (Complex.I * (h : ℂ))) τ := fun k τ ↦ by
      have hcomp := (schrodingerPropagatorSeq_hasDerivAt_coord V hV hα h (τ - 2 * Real.pi)
          (monodromySeq V hV hα h x₀) k).scomp τ ((hasDerivAt_id' τ).sub_const (2 * Real.pi))
      have hper : ∀ j : ℤ,
          spatialFourierCoeff V (k - j) (τ - 2 * Real.pi) = spatialFourierCoeff V (k - j) τ :=
        fun j ↦ by
          simpa [sub_add_cancel] using
            (periodic_spatialFourierCoeff hV.periodic_time (k - j) (τ - 2 * Real.pi)).symm
      simpa [v, Function.comp_def, hper] using hcomp
    have hvs : v (2 * Real.pi) = schrodingerPropagatorSeq V hV hα h (2 * Real.pi) x₀ := by
      simp [v, monodromySeq]
    have hv_eq := eq_schrodingerEvolutionSeq_of_hasDerivAt_coord V hV hα h hv_cont hv_ode hvs 0
    have hev : schrodingerEvolutionSeq V hV hα h (2 * Real.pi) 0
        (schrodingerPropagatorSeq V hV hα h (2 * Real.pi) x₀) = x₀ := by
      rw [schrodingerPropagatorSeq_eq_evolution, ← ContinuousLinearMap.comp_apply,
        schrodingerEvolutionSeq_comp, schrodingerEvolutionSeq_self, ContinuousLinearMap.id_apply]
    simpa [v, zero_sub, neg_mul] using hv_eq.trans hev
  have hM := Unitary.mul_star_self_of_mem (monodromySeq_mem_unitary V hV hα h)
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.one_def] at hM
  calc
    schrodingerPropagatorSeq V hV hα h (-2 * Real.pi) =
        (schrodingerPropagatorSeq V hV hα h (-2 * Real.pi)).comp
          (ContinuousLinearMap.id ℂ SeqL2) := by rw [ContinuousLinearMap.comp_id]
    _ = ((schrodingerPropagatorSeq V hV hα h (-2 * Real.pi)).comp (monodromySeq V hV hα h)).comp
          (ContinuousLinearMap.adjoint (monodromySeq V hV hα h)) := by
      rw [ContinuousLinearMap.comp_assoc, hM]
    _ = ContinuousLinearMap.adjoint (monodromySeq V hV hα h) := by
      rw [hcomp_id, ContinuousLinearMap.id_comp]

theorem monodromySeq_comp_neg_two_pi (h : ℝ) :
    (monodromySeq V hV hα h).comp (schrodingerPropagatorSeq V hV hα h (-2 * Real.pi)) =
      ContinuousLinearMap.id ℂ SeqL2 := by
  rw [schrodingerPropagatorSeq_neg_two_pi_eq_adjoint_monodromySeq]
  simpa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.one_def] using
      Unitary.mul_star_self_of_mem (monodromySeq_mem_unitary V hV hα h)

theorem neg_two_pi_comp_monodromySeq (h : ℝ) :
    (schrodingerPropagatorSeq V hV hα h (-2 * Real.pi)).comp (monodromySeq V hV hα h) =
      ContinuousLinearMap.id ℂ SeqL2 := by
  rw [schrodingerPropagatorSeq_neg_two_pi_eq_adjoint_monodromySeq]
  simpa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.one_def] using
      Unitary.star_mul_self_of_mem (monodromySeq_mem_unitary V hV hα h)

theorem schrodingerPropagatorSeq_sub_two_pi (h t : ℝ) :
    schrodingerPropagatorSeq V hV hα h (t - 2 * Real.pi) =
      (schrodingerPropagatorSeq V hV hα h t).comp
        (ContinuousLinearMap.adjoint (monodromySeq V hV hα h)) := by
  have hadd := schrodingerPropagatorSeq_add_two_pi V hV hα h (t - 2 * Real.pi)
  rw [sub_add_cancel] at hadd
  have hM := Unitary.mul_star_self_of_mem (monodromySeq_mem_unitary V hV hα h)
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.one_def] at hM
  calc
    schrodingerPropagatorSeq V hV hα h (t - 2 * Real.pi) =
        ((schrodingerPropagatorSeq V hV hα h (t - 2 * Real.pi)).comp
          (monodromySeq V hV hα h)).comp
          (ContinuousLinearMap.adjoint (monodromySeq V hV hα h)) := by
      rw [ContinuousLinearMap.comp_assoc, hM, ContinuousLinearMap.comp_id]
    _ = (schrodingerPropagatorSeq V hV hα h t).comp
          (ContinuousLinearMap.adjoint (monodromySeq V hV hα h)) := by rw [← hadd]

theorem seqMatrixEntry_monodromySeq_eq_star_neg_two_pi (h : ℝ) (j k : ℤ) :
    seqMatrixEntry (monodromySeq V hV hα h) j k =
      star (seqMatrixEntry (schrodingerPropagatorSeq V hV hα h (-2 * Real.pi)) k j) := by
  rw [schrodingerPropagatorSeq_neg_two_pi_eq_adjoint_monodromySeq,
    seqMatrixEntry_adjoint, star_star]

theorem schrodingerPropagatorTorus_neg_two_pi_eq_adjoint_monodromyTorus (h : ℝ) :
    schrodingerPropagatorTorus V hV hα h (-2 * Real.pi) =
      ContinuousLinearMap.adjoint (monodromyTorus V hV hα h) := by
  rw [schrodingerPropagatorTorus, schrodingerPropagatorSeq_neg_two_pi_eq_adjoint_monodromySeq,
    monodromyTorus, ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
    map_star]

/-- The $k_0$-th column $\psi(t) = W(t) e_{k_0}$ of the Schrödinger propagator in the Fourier
basis. -/
noncomputable def propagatorColumn (h : ℝ) (k₀ : ℤ) (t : ℝ) (k : ℤ) : ℂ :=
  seqMatrixEntry (schrodingerPropagatorSeq V hV hα h t) k k₀

lemma propagatorColumn_eq_apply (h : ℝ) (k₀ : ℤ) (t : ℝ) (k : ℤ) :
    propagatorColumn V hV hα h k₀ t k =
      (schrodingerPropagatorSeq V hV hα h t (seqBasis k₀)) k := by
  rw [propagatorColumn, seqMatrixEntry_apply]

@[simp] theorem propagatorColumn_zero (h : ℝ) (k₀ k : ℤ) :
    propagatorColumn V hV hα h k₀ 0 k = if k = k₀ then 1 else 0 := by
  rw [propagatorColumn, schrodingerPropagatorSeq_zero, seqMatrixEntry_id]

@[simp] theorem propagatorColumn_two_pi (h : ℝ) (k₀ k : ℤ) :
    propagatorColumn V hV hα h k₀ (2 * Real.pi) k =
      seqMatrixEntry (monodromySeq V hV hα h) k k₀ := by rw [propagatorColumn, monodromySeq]

theorem propagatorColumn_neg_two_pi (h : ℝ) (k₀ k : ℤ) :
    propagatorColumn V hV hα h k₀ (-2 * Real.pi) k =
      seqMatrixEntry (ContinuousLinearMap.adjoint (monodromySeq V hV hα h)) k k₀ := by
  rw [propagatorColumn, schrodingerPropagatorSeq_neg_two_pi_eq_adjoint_monodromySeq]

theorem summable_norm_propagatorColumn_sq (h : ℝ) (k₀ : ℤ) (t : ℝ) :
    Summable (fun k : ℤ ↦ ‖propagatorColumn V hV hα h k₀ t k‖ ^ 2) := by
  simpa only [propagatorColumn_eq_apply] using
    lp2_summable_sq' (schrodingerPropagatorSeq V hV hα h t (seqBasis k₀))

theorem tsum_norm_propagatorColumn_sq (h : ℝ) (k₀ : ℤ) (t : ℝ) :
    (∑' k : ℤ, ‖propagatorColumn V hV hα h k₀ t k‖ ^ 2) = 1 := by
  have h1 : ‖schrodingerPropagatorSeq V hV hα h t (seqBasis k₀)‖ ^ 2 = 1 := by
    rw [norm_schrodingerPropagatorSeq_apply, norm_seqBasis, one_pow]
  simpa only [propagatorColumn_eq_apply, lp2_norm_sq'] using h1

theorem norm_propagatorColumn_le_one (h : ℝ) (k₀ : ℤ) (t : ℝ) (k : ℤ) :
    ‖propagatorColumn V hV hα h k₀ t k‖ ≤ 1 := by
  rw [propagatorColumn_eq_apply]
  exact (lp.norm_apply_le_norm (by norm_num) _ k).trans_eq
    ((norm_schrodingerPropagatorSeq_apply V hV hα h t (seqBasis k₀)).trans (norm_seqBasis k₀))

theorem summable_spatialFourierCoeff_mul_propagatorColumn
    (h : ℝ) (k₀ : ℤ) (t : ℝ) (k : ℤ) :
    Summable (fun j : ℤ ↦ spatialFourierCoeff V (k - j) t * propagatorColumn V hV hα h k₀ t j) := by
  refine Summable.of_norm_bounded ((Equiv.subLeft k).summable_iff.mpr
    (hV.summable_norm_spatialFourierCoeff hα t)) fun j ↦ ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_propagatorColumn_le_one V hV hα h k₀ t j)

theorem propagatorColumn_hasDerivAt (h : ℝ) (k₀ : ℤ) (t : ℝ) (k : ℤ) :
    HasDerivAt (fun τ : ℝ ↦ propagatorColumn V hV hα h k₀ τ k)
      (((k : ℂ) ^ 2 * propagatorColumn V hV hα h k₀ t k +
          ∑' j : ℤ, spatialFourierCoeff V (k - j) t *
            propagatorColumn V hV hα h k₀ t j) / (Complex.I * (h : ℂ))) t := by
  simpa only [propagatorColumn_eq_apply] using
    schrodingerPropagatorSeq_hasDerivAt_coord V hV hα h t (seqBasis k₀) k

/-- Interaction-picture column ODE for $e^{-\frac{t}{ih} k^2} \psi_k(t)$. -/
theorem propagatorColumn_interaction_hasDerivAt (h : ℝ) (k₀ : ℤ) (t : ℝ) (k : ℤ) :
    HasDerivAt (fun τ : ℝ ↦ freePropagatorCoeff h (-τ) k * propagatorColumn V hV hα h k₀ τ k)
      ((1 / (Complex.I * (h : ℂ))) *
        ∑' j : ℤ,
          Complex.exp (((t : ℂ) * ((j : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
            spatialFourierCoeff V (k - j) t *
            (freePropagatorCoeff h (-t) j * propagatorColumn V hV hα h k₀ t j)) t := by
  refine (hasDerivAt_interaction_coord h t k
    (propagatorColumn_hasDerivAt V hV hα h k₀ t k)).congr_deriv ?_
  have hsum := summable_spatialFourierCoeff_mul_propagatorColumn V hV hα h k₀ t k
  have htsum_eq :
      (∑' j : ℤ,
          Complex.exp (((t : ℂ) * ((j : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
            spatialFourierCoeff V (k - j) t *
            (freePropagatorCoeff h (-t) j * propagatorColumn V hV hα h k₀ t j)) =
        freePropagatorCoeff h (-t) k *
          ∑' j : ℤ, spatialFourierCoeff V (k - j) t * propagatorColumn V hV hα h k₀ t j := by
    rw [← hsum.tsum_mul_left]; refine tsum_congr fun j ↦ ?_
    have hexp :
        Complex.exp (((t : ℂ) * ((j : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
            freePropagatorCoeff h (-t) j = freePropagatorCoeff h (-t) k := by
      simp only [freePropagatorCoeff, Complex.ofReal_neg, ← Complex.exp_add]; congr 1; ring
    calc
      Complex.exp (((t : ℂ) * ((j : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
          spatialFourierCoeff V (k - j) t *
          (freePropagatorCoeff h (-t) j * propagatorColumn V hV hα h k₀ t j) =
          (Complex.exp (((t : ℂ) * ((j : ℂ) ^ 2 - (k : ℂ) ^ 2)) / (Complex.I * (h : ℂ))) *
              freePropagatorCoeff h (-t) j) *
            (spatialFourierCoeff V (k - j) t * propagatorColumn V hV hα h k₀ t j) := by ring
      _ = freePropagatorCoeff h (-t) k *
          (spatialFourierCoeff V (k - j) t * propagatorColumn V hV hα h k₀ t j) := by rw [hexp]
  rw [htsum_eq]; ring

end WithPotentialUniq

end Papers.arxiv_2404_06999
