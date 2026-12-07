module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P.K. Ratnakumar, Joachim Toft, Jasson
   Vindas, "Non-isometric translation and modulation invariant Hilbert spaces",
   arXiv:2407.08435, https://arxiv.org/abs/2407.08435v3, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129530. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08435.BargmannSeparability
public import Papers.arxiv_2407_08435.NormAveraging

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Translation and Modulation Invariant Hilbert Spaces (`arXiv:2407.08435`, Section 0–1)

Formalization of the main classification theorems for translation and modulation invariant
complex Hilbert spaces continuously embedded in $\mathcal{S}'(\mathbf{R}^d)$ from P. K.
Ratnakumar, J. Toft, and J. Vindas, *Non-isometric translation and modulation invariant Hilbert
spaces* (`arXiv:2407.08435v3`, Section 0 and Section 1), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* **Theorem 0.2** (`\label{Thm:InvHilbertSpaces1}`, `isometric_tfShift_hilbert_iso_lpTwo`):
  any nontrivial complex Hilbert space $\mathcal{H} \hookrightarrow \mathcal{S}'(\mathbf{R}^d)$
  isometrically invariant under translations and modulations is isomorphic to $L^2(\mathbf{R}^d)$
  with $\|f\|_{\mathcal{H}} = C \|f\|_{L^2(\mathbf{R}^d)}$ for a constant $C > 0$.
* **Theorem 0.1** (`\label{Thm:InvHilbertSpaces0}`,
  `isometric_tfShift_hilbert_iso_lpTwo_of_mem_feichtinger`): the isometric characterization
  assuming $\mathcal{H}$ contains a nonzero element of Feichtinger's algebra
  $S_0(\mathbf{R}^d) = M^{1,1}(\mathbf{R}^d)$.
* **Theorem 0.3** (`\label{Thm:InvHilbertSpaces2}`, `nonIsometric_tfShift_hilbert_iso_lpTwo`):
  main theorem extending the classification to uniformly bounded time-frequency shifts
  $\|e^{i\langle\cdot,\xi\rangle}f(\cdot - x)\|_{\mathcal{H}} \le C_0 \|f\|_{\mathcal{H}}$
  ($C_0 \ge 1$), yielding the two-sided norm equivalence
  $C_0^{-1} C \|f\|_{L^2(\mathbf{R}^d)} \le \|f\|_{\mathcal{H}} \le
  C_0 C \|f\|_{L^2(\mathbf{R}^d)}$.

## Source correspondence

* Equation `\eqref{Eq:BargmannRepKernel}`, Remark 2.3: `temperedBargmannEvalCLM`,
  `bargmannKernelRep`, `hilbertBargmannKernel`.
* Theorem 0.2, Equation `\eqref{Eq:NormEquiv}`:
  `isometric_tfShift_hilbert_iso_lpTwo`.
* Theorem 0.1:
  `isometric_tfShift_hilbert_iso_lpTwo_of_mem_feichtinger`.
* Theorem 0.3, Equation `\eqref{Eq:NormEquiv2}`:
  `nonIsometric_tfShift_hilbert_iso_lpTwo`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2407_08435

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal Real
open scoped RealInnerProductSpace SchwartzMap

section ReproducingKernel

/-- Continuous point-evaluation functional `f ↦ (𝔙_d (ι f))(z)` on `H`. -/
@[expose] def temperedBargmannEvalCLM (d : ℕ) {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (z : Fin d → ℂ) :
    H →L[ℂ] ℂ :=
  evalTemperedFunctional ι (bargmannKernelPilipovicFlat d z).1

theorem temperedBargmannEvalCLM_def (d : ℕ) {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (z : Fin d → ℂ) :
    temperedBargmannEvalCLM d ι z =
      evalTemperedFunctional ι (bargmannKernelPilipovicFlat d z).1 :=
  rfl

@[simp]
theorem temperedBargmannEvalCLM_apply (d : ℕ) {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (z : Fin d → ℂ) (f : H) :
    temperedBargmannEvalCLM d ι z f = bargmannTransformTempered d (ι f) z :=
  (bargmannTransformTempered_eq_pairing d (ι f) z).symm

/-- Riesz representer `k_z ∈ H` of Bargmann point evaluation `f ↦ (𝔙_d (ι f))(z)`. -/
@[expose] def bargmannKernelRep (d : ℕ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (z : Fin d → ℂ) : H :=
  (InnerProductSpace.toDual ℂ H).symm (temperedBargmannEvalCLM d ι z)

theorem bargmannKernelRep_def (d : ℕ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (z : Fin d → ℂ) :
    bargmannKernelRep d ι z =
      (InnerProductSpace.toDual ℂ H).symm (temperedBargmannEvalCLM d ι z) :=
  rfl

@[simp]
theorem inner_bargmannKernelRep (d : ℕ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (z : Fin d → ℂ) (f : H) :
    ⟪bargmannKernelRep d ι z, f⟫_ℂ = bargmannTransformTempered d (ι f) z := by
  rw [bargmannKernelRep_def, InnerProductSpace.toDual_symm_apply, temperedBargmannEvalCLM_apply]

/-- Reproducing kernel `K(z, u) = (𝔙_d (ι k_z))(u) = ⟪k_u, k_z⟫_H` on `H`. -/
@[expose] def hilbertBargmannKernel (d : ℕ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (z u : Fin d → ℂ) : ℂ :=
  bargmannTransformTempered d (ι (bargmannKernelRep d ι z)) u

theorem hilbertBargmannKernel_def (d : ℕ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (z u : Fin d → ℂ) :
    hilbertBargmannKernel d ι z u =
      bargmannTransformTempered d (ι (bargmannKernelRep d ι z)) u :=
  rfl

theorem hilbertBargmannKernel_eq_inner (d : ℕ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (z u : Fin d → ℂ) :
    hilbertBargmannKernel d ι z u = ⟪bargmannKernelRep d ι u, bargmannKernelRep d ι z⟫_ℂ :=
  (inner_bargmannKernelRep d ι u (bargmannKernelRep d ι z)).symm

theorem starRingEnd_hilbertBargmannKernel (d : ℕ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (z u : Fin d → ℂ) :
    starRingEnd ℂ (hilbertBargmannKernel d ι z u) = hilbertBargmannKernel d ι u z := by
  rw [hilbertBargmannKernel_eq_inner, hilbertBargmannKernel_eq_inner, inner_conj_symm]

private theorem weylMap_eq (d : ℕ) (w : Fin d → ℂ) (F : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) :
    weylMap d w F z =
      Complex.exp (-(1 / 2 : ℂ) * (∑ j : Fin d, ((‖w j‖ ^ 2 : ℝ) : ℂ)) +
        ∑ j : Fin d, z j * starRingEnd ℂ (w j)) * F (z - w) :=
  rfl

private theorem fockReproducingKernel_eq (d : ℕ) (z w : Fin d → ℂ) :
    fockReproducingKernel d z w =
      Complex.exp (∑ j : Fin d, w j * starRingEnd ℂ (z j)) :=
  rfl

private theorem fockEval_eq (d : ℕ) (c : BargmannFockSpace d) (z : Fin d → ℂ) :
    fockEval d c z =
      bargmannTransformPilipovicDual d (fockToPilipovicDual d c) z :=
  rfl

private theorem bargmannTransformTempered_injective (d : ℕ) :
    Function.Injective (bargmannTransformTempered d) := by
  intro T₁ T₂ h
  apply injective_temperedToPilipovicDualLM d
  apply injective_bargmannTransformPilipovicDual d
  ext z
  exact congrFun h z

private theorem dense_span_bargmannKernelRep {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hinj : Function.Injective ι) :
    (Submodule.span ℂ (Set.range (bargmannKernelRep d ι))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  have hzero : bargmannTransformTempered d (ι f) = bargmannTransformTempered d (ι 0) := by
    ext z
    rw [map_zero, bargmannTransformTempered_zero, ← inner_bargmannKernelRep]
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self z)) hf
  exact hinj (bargmannTransformTempered_injective d hzero)

private theorem dense_span_fockReproducingKernelFock (d : ℕ) :
    (Submodule.span ℂ (Set.range (fockReproducingKernelFock d))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro c hc
  have hzero : fockEval d c = fockEval d 0 := by
    ext z
    rw [← inner_fockReproducingKernelFock]
    have hmem : inner ℂ (fockReproducingKernelFock d z) c = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self z)) hc
    have hmem0 : inner ℂ (fockReproducingKernelFock d z) 0 = 0 := inner_zero_right _
    rw [hmem, ← inner_fockReproducingKernelFock, hmem0]
  exact fockEval_injective d hzero

end ReproducingKernel

section IsometricWeylCovariance

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def weylShiftVec (x ξ : EuclideanSpace ℝ (Fin d)) : Fin d → ℂ :=
  fun j ↦ starRingEnd ℂ ((x j : ℂ) + Complex.I * (ξ j : ℂ)) / Real.sqrt 2

private theorem weylShiftVec_neg (x ξ : EuclideanSpace ℝ (Fin d)) :
    weylShiftVec (-x) (-ξ) = -weylShiftVec x ξ := by
  ext j
  simp only [weylShiftVec, PiLp.neg_apply, Complex.ofReal_neg, Pi.neg_apply]
  rw [← neg_div]
  congr 1
  rw [← map_neg]
  congr 1
  ring

private theorem weylShiftVec_surj (ζ : Fin d → ℂ) :
    ∃ x ξ : EuclideanSpace ℝ (Fin d), weylShiftVec x ξ = ζ := by
  refine ⟨WithLp.toLp 2 fun j ↦ Real.sqrt 2 * (ζ j).re,
    WithLp.toLp 2 fun j ↦ -(Real.sqrt 2 * (ζ j).im), ?_⟩
  ext j
  simp only [weylShiftVec, Complex.ofReal_mul, Complex.ofReal_neg]
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hconj : starRingEnd ℂ (((Real.sqrt 2 : ℝ) : ℂ) * ((ζ j).re : ℂ) +
      Complex.I * -(((Real.sqrt 2 : ℝ) : ℂ) * ((ζ j).im : ℂ))) =
      ((Real.sqrt 2 : ℝ) : ℂ) * ζ j := by
    simp only [map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    conv_rhs => rw [← Complex.re_add_im (ζ j)]
    ring
  rw [hconj, mul_div_cancel_left₀ _ hs2]

omit [CompleteSpace H] in
private theorem tfShift_isom_inner_map_map
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H}
    (hisom : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ = ‖f‖)
    (x ξ : EuclideanSpace ℝ (Fin d)) (f g : H) :
    ⟪T x ξ f, T x ξ g⟫_ℂ = ⟪f, g⟫_ℂ :=
  ({ toLinearMap := T x ξ, norm_map' := hisom x ξ } : H →ₗᵢ[ℂ] H).inner_map_map f g

omit [CompleteSpace H] in
private theorem tfShift_isom_inner_left
    {ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hinj : Function.Injective ι)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H}
    (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
    (hisom : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ = ‖f‖)
    (x ξ : EuclideanSpace ℝ (Fin d)) (f g : H) :
    ⟪T x ξ f, g⟫_ℂ = Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * ⟪f, T (-x) (-ξ) g⟫_ℂ := by
  have hsymm : T x ξ (T (-x) (-ξ) g) = Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • g := by
    have h1 := tfShiftHilbert_symm hinj hcompat (-x) (-ξ) g
    simpa [neg_neg, inner_neg_left, inner_neg_right] using h1
  have hinner := tfShift_isom_inner_map_map hisom x ξ f (T (-x) (-ξ) g)
  rw [hsymm, inner_smul_right] at hinner
  calc ⟪T x ξ f, g⟫_ℂ
      = (Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
          Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) * ⟪T x ξ f, g⟫_ℂ := by
        rw [← Complex.exp_add]
        have hzero : -Complex.I * (⟪x, ξ⟫_ℝ : ℂ) + Complex.I * (⟪x, ξ⟫_ℝ : ℂ) = 0 := by ring
        rw [hzero, Complex.exp_zero, one_mul]
    _ = Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
          (Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * ⟪T x ξ f, g⟫_ℂ) := by ring
    _ = Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * ⟪f, T (-x) (-ξ) g⟫_ℂ := by rw [hinner]

private theorem tfShift_bargmannKernelRep
    {ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hinj : Function.Injective ι)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H}
    (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
    (hisom : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ = ‖f‖)
    (x ξ : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℂ) :
    T x ξ (bargmannKernelRep d ι z) =
      starRingEnd ℂ (Complex.exp (-Complex.I / 2 * (⟪x, ξ⟫_ℝ : ℂ) -
        (1 / 2 : ℂ) * (∑ j : Fin d, ((‖weylShiftVec x ξ j‖ ^ 2 : ℝ) : ℂ)) -
        ∑ j : Fin d, z j * starRingEnd ℂ (weylShiftVec x ξ j))) •
        bargmannKernelRep d ι (z + weylShiftVec x ξ) := by
  set v := weylShiftVec x ξ
  set α := Complex.exp (-Complex.I / 2 * (⟪x, ξ⟫_ℝ : ℂ) -
    (1 / 2 : ℂ) * (∑ j : Fin d, ((‖v j‖ ^ 2 : ℝ) : ℂ)) -
    ∑ j : Fin d, z j * starRingEnd ℂ (v j))
  apply ext_inner_right ℂ
  intro f
  rw [tfShift_isom_inner_left hinj hcompat hisom, inner_bargmannKernelRep, hcompat,
    bargmannTransformTempered_tfShiftTempered, inner_smul_left, starRingEnd_self_apply,
    inner_bargmannKernelRep]
  change Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
      (Complex.exp (Complex.I / 2 * (⟪-x, -ξ⟫_ℝ : ℂ)) *
        weylMap d (weylShiftVec (-x) (-ξ)) (bargmannTransformTempered d (ι f)) z) =
    α * bargmannTransformTempered d (ι f) (z + v)
  rw [weylShiftVec_neg, weylMap_eq, sub_neg_eq_add]
  have hnorm_neg : (∑ j : Fin d, ((‖(-v) j‖ ^ 2 : ℝ) : ℂ)) =
      ∑ j : Fin d, ((‖v j‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hsum_neg : (∑ j : Fin d, z j * starRingEnd ℂ ((-v) j)) =
      -(∑ j : Fin d, z j * starRingEnd ℂ (v j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hinner_neg : (⟪-x, -ξ⟫_ℝ : ℂ) = (⟪x, ξ⟫_ℝ : ℂ) := by
    simp [inner_neg_left, inner_neg_right]
  have hexp_eq : Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
      Complex.exp (Complex.I / 2 * (⟪x, ξ⟫_ℝ : ℂ)) *
      Complex.exp (-(1 / 2 : ℂ) * (∑ j : Fin d, ((‖v j‖ ^ 2 : ℝ) : ℂ)) -
        ∑ j : Fin d, z j * starRingEnd ℂ (v j)) = α := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    dsimp only [α]
    congr 1
    ring
  rw [hnorm_neg, hsum_neg, hinner_neg, ← mul_assoc, ← sub_eq_add_neg, ← mul_assoc, hexp_eq]

private theorem hilbertBargmannKernel_shift_zero
    {ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hinj : Function.Injective ι)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H}
    (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
    (hisom : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ = ‖f‖)
    (ζ u : Fin d → ℂ) :
    hilbertBargmannKernel d ι ζ u =
      Complex.exp (∑ j : Fin d, u j * starRingEnd ℂ (ζ j)) *
        hilbertBargmannKernel d ι 0 (u - ζ) := by
  obtain ⟨x, ξ, hζ⟩ := weylShiftVec_surj ζ
  subst hζ
  set v := weylShiftVec x ξ
  set α := Complex.exp (-Complex.I / 2 * (⟪x, ξ⟫_ℝ : ℂ) -
    (1 / 2 : ℂ) * (∑ j : Fin d, ((‖v j‖ ^ 2 : ℝ) : ℂ)) -
    ∑ j : Fin d, (0 : Fin d → ℂ) j * starRingEnd ℂ (v j))
  have hrep := tfShift_bargmannKernelRep hinj hcompat hisom x ξ 0
  change T x ξ (bargmannKernelRep d ι 0) = starRingEnd ℂ α • bargmannKernelRep d ι (0 + v) at hrep
  rw [zero_add] at hrep
  have hb := congrArg (fun g : H ↦ bargmannTransformTempered d (ι g) u) hrep
  rw [hcompat, bargmannTransformTempered_tfShiftTempered, map_smul,
    bargmannTransformTempered_smul] at hb
  change Complex.exp (Complex.I / 2 * (⟪x, ξ⟫_ℝ : ℂ)) *
      weylMap d v (hilbertBargmannKernel d ι 0) u =
    starRingEnd ℂ α * hilbertBargmannKernel d ι v u at hb
  rw [weylMap_eq] at hb
  have hconj_α : starRingEnd ℂ α =
      Complex.exp (Complex.I / 2 * (⟪x, ξ⟫_ℝ : ℂ) -
        (1 / 2 : ℂ) * (∑ j : Fin d, ((‖v j‖ ^ 2 : ℝ) : ℂ))) := by
    simp only [α, ← Complex.exp_conj, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero,
      map_sub, map_neg, map_mul, map_div₀, map_sum, Complex.conj_I, map_ofNat,
      Complex.conj_ofReal, map_one]
    congr 1
    ring
  rw [hconj_α] at hb
  have hlhs : Complex.exp (Complex.I / 2 * (⟪x, ξ⟫_ℝ : ℂ)) *
      (Complex.exp (-(1 / 2 : ℂ) * (∑ j : Fin d, ((‖v j‖ ^ 2 : ℝ) : ℂ)) +
        ∑ j : Fin d, u j * starRingEnd ℂ (v j)) * hilbertBargmannKernel d ι 0 (u - v)) =
      Complex.exp (Complex.I / 2 * (⟪x, ξ⟫_ℝ : ℂ) -
        (1 / 2 : ℂ) * (∑ j : Fin d, ((‖v j‖ ^ 2 : ℝ) : ℂ))) *
        (Complex.exp (∑ j : Fin d, u j * starRingEnd ℂ (v j)) *
          hilbertBargmannKernel d ι 0 (u - v)) := by
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    ring
  rw [hlhs] at hb
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) hb.symm

private theorem hilbertBargmannKernel_zero_conj_neg
    {ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hinj : Function.Injective ι)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H}
    (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
    (hisom : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ = ‖f‖)
    (u : Fin d → ℂ) :
    hilbertBargmannKernel d ι 0 u = starRingEnd ℂ (hilbertBargmannKernel d ι 0 (-u)) := by
  have h1 := hilbertBargmannKernel_shift_zero hinj hcompat hisom u 0
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.exp_zero, one_mul,
    zero_sub] at h1
  rw [← h1, starRingEnd_hilbertBargmannKernel]

private theorem hilbertBargmannKernel_zero_const
    {ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hinj : Function.Injective ι)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H}
    (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
    (hisom : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ = ‖f‖)
    (u : Fin d → ℂ) :
    hilbertBargmannKernel d ι 0 u = hilbertBargmannKernel d ι 0 0 := by
  let g : (Fin d → ℂ) → ℂ := hilbertBargmannKernel d ι 0
  have hg_diff : Differentiable ℂ g :=
    differentiable_bargmannTransformTempered d (ι (bargmannKernelRep d ι 0))
  have hg_symm : ∀ w : Fin d → ℂ, g w = starRingEnd ℂ (g (-w)) :=
    hilbertBargmannKernel_zero_conj_neg hinj hcompat hisom
  have hfderiv_zero : ∀ w : Fin d → ℂ, fderiv ℂ g w = 0 := by
    intro w
    ext h
    rw [zero_apply]
    have hrel : ∀ v : Fin d → ℂ,
        (fderiv ℂ g w) v = starRingEnd ℂ (-((fderiv ℂ g (-w)) v)) := by
      intro v
      have hd1 : HasDerivAt (fun t : ℝ ↦ g (w + (t : ℂ) • v)) ((fderiv ℂ g w) v) 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ w + (t : ℂ) • v) ((1 : ℂ) • v) 0 := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).smul_const v).const_add w
        have hgat : HasFDerivAt g ((fderiv ℂ g w).restrictScalars ℝ)
            (w + ((0 : ℝ) : ℂ) • v) := by
          simpa using (hg_diff w).hasFDerivAt.restrictScalars ℝ
        change HasDerivAt (g ∘ fun t : ℝ ↦ w + (t : ℂ) • v) ((fderiv ℂ g w) v) 0
        simpa using hgat.comp_hasDerivAt (0 : ℝ) hline
      have hd2 : HasDerivAt (fun t : ℝ ↦ starRingEnd ℂ (g (-w + ((-t : ℝ) : ℂ) • v)))
          (starRingEnd ℂ (-((fderiv ℂ g (-w)) v))) 0 := by
        have hofReal :
            HasDerivAt (fun t : ℝ ↦ ((-t : ℝ) : ℂ)) (-(Complex.ofRealCLM (1 : ℝ))) 0 := by
          simpa [Complex.ofReal_neg, Pi.neg_def] using
            (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).neg
        have hline : HasDerivAt (fun t : ℝ ↦ -w + ((-t : ℝ) : ℂ) • v) (-v) 0 := by
          simpa using (hofReal.smul_const v).const_add (-w)
        have hgat : HasFDerivAt g ((fderiv ℂ g (-w)).restrictScalars ℝ)
            (-w + ((-0 : ℝ) : ℂ) • v) := by
          simpa using (hg_diff (-w)).hasFDerivAt.restrictScalars ℝ
        have hcomp : HasDerivAt (fun t : ℝ ↦ g (-w + ((-t : ℝ) : ℂ) • v))
            (-((fderiv ℂ g (-w)) v)) 0 := by
          change HasDerivAt (g ∘ fun t : ℝ ↦ -w + ((-t : ℝ) : ℂ) • v)
            (-((fderiv ℂ g (-w)) v)) 0
          simpa using hgat.comp_hasDerivAt (0 : ℝ) hline
        have hconj := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
        simpa [Function.comp_def, Complex.conjCLE_apply, map_neg] using hconj
      have heq_fun : (fun t : ℝ ↦ g (w + (t : ℂ) • v)) =
          fun t : ℝ ↦ starRingEnd ℂ (g (-w + ((-t : ℝ) : ℂ) • v)) := by
        ext t
        rw [hg_symm]
        congr 2
        push_cast
        module
      rw [heq_fun] at hd1
      exact hd1.unique hd2
    have hI := hrel (Complex.I • h)
    rw [map_smul, smul_eq_mul, map_smul, smul_eq_mul] at hI
    have hrhs : starRingEnd ℂ (-(Complex.I * (fderiv ℂ g (-w)) h)) =
        -Complex.I * (fderiv ℂ g w) h := by
      rw [hrel h]
      simp only [map_neg, map_mul, Complex.conj_I]
      ring
    rw [hrhs] at hI
    have h2I : (2 * Complex.I) * (fderiv ℂ g w) h = 0 := by
      linear_combination hI
    have h2I_ne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    exact (mul_eq_zero.mp h2I).resolve_left h2I_ne
  exact convex_univ.is_const_of_fderivWithin_eq_zero hg_diff.differentiableOn
    (fun w _ ↦ by rw [fderivWithin_univ]; exact hfderiv_zero w) (Set.mem_univ u) (Set.mem_univ 0)

private theorem hilbertBargmannKernel_eq_mul_fock
    [Nontrivial H]
    {ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hinj : Function.Injective ι)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H}
    (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
    (hisom : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ = ‖f‖) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ζ u : Fin d → ℂ,
      hilbertBargmannKernel d ι ζ u = (c₀ : ℂ) * fockReproducingKernel d ζ u := by
  let c₀ : ℝ := (hilbertBargmannKernel d ι 0 0).re
  have hc₀_eq : hilbertBargmannKernel d ι 0 0 = (c₀ : ℂ) := by
    have h0 : hilbertBargmannKernel d ι 0 0 =
        ((‖bargmannKernelRep d ι 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [hilbertBargmannKernel_eq_inner, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    dsimp only [c₀]
    rw [h0, Complex.ofReal_re]
  have hformula : ∀ ζ u : Fin d → ℂ,
      hilbertBargmannKernel d ι ζ u = (c₀ : ℂ) * fockReproducingKernel d ζ u := by
    intro ζ u
    rw [hilbertBargmannKernel_shift_zero hinj hcompat hisom, hilbertBargmannKernel_zero_const
      hinj hcompat hisom, hc₀_eq, fockReproducingKernel_eq, mul_comm]
  refine ⟨c₀, ?_, hformula⟩
  obtain ⟨f, hf_ne⟩ := exists_ne (0 : H)
  have hιf_ne : ι f ≠ 0 := fun h0 ↦ hf_ne (hinj (h0.trans (map_zero ι).symm))
  have hbf_ne : bargmannTransformTempered d (ι f) ≠ 0 :=
    fun h0 ↦ hιf_ne (bargmannTransformTempered_injective d (h0.trans
      (by ext z; exact (bargmannTransformTempered_zero d z).symm)))
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hbf_ne
  have hk_ne : bargmannKernelRep d ι z ≠ 0 := by
    intro hk0
    exact hz (by rw [← inner_bargmannKernelRep, hk0, inner_zero_left]; rfl)
  have hnorm_pos : 0 < ‖bargmannKernelRep d ι z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk_ne)
  have hzz1 : hilbertBargmannKernel d ι z z = ((‖bargmannKernelRep d ι z‖ ^ 2 : ℝ) : ℂ) := by
    rw [hilbertBargmannKernel_eq_inner, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hzz2 : hilbertBargmannKernel d ι z z =
      ((Real.exp (∑ j : Fin d, ‖z j‖ ^ 2) * c₀ : ℝ) : ℂ) := by
    rw [hformula z z, fockReproducingKernel_eq]
    have hsum : (∑ j : Fin d, z j * starRingEnd ℂ (z j)) =
        ((∑ j : Fin d, ‖z j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm, RCLike.conj_mul, Complex.ofReal_pow]
      rfl
    rw [hsum, ← Complex.ofReal_exp, Complex.ofReal_mul, mul_comm]
  have hreal := Complex.ofReal_injective (hzz1.symm.trans hzz2)
  have hexp_pos : 0 < Real.exp (∑ j : Fin d, ‖z j‖ ^ 2) := Real.exp_pos _
  nlinarith

private theorem exists_bargmannFock_iso_hilbert
    [Nontrivial H]
    {ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hinj : Function.Injective ι)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H}
    (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
    (hisom : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ = ‖f‖) :
    ∃ (U : BargmannFockSpace d ≃ₗᵢ[ℂ] H) (a : ℝ), 0 < a ∧
      ∀ (c : BargmannFockSpace d) (z : Fin d → ℂ),
        bargmannTransformTempered d (ι (U c)) z = (a : ℂ) * fockEval d c z := by
  obtain ⟨c₀, hc₀, hK⟩ := hilbertBargmannKernel_eq_mul_fock hinj hcompat hisom
  let a : ℝ := Real.sqrt c₀
  have ha : 0 < a := Real.sqrt_pos.mpr hc₀
  have ha_sq : a ^ 2 = c₀ := Real.sq_sqrt hc₀.le
  have ha_inv_sq : ((a⁻¹ : ℂ) ^ 2) * (c₀ : ℂ) = 1 := by
    have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hsq_c : (a : ℂ) ^ 2 = (c₀ : ℂ) := by exact_mod_cast ha_sq
    rw [← hsq_c]
    field_simp [ha_c]
  let S_fock : Submodule ℂ (BargmannFockSpace d) :=
    Submodule.span ℂ (Set.range (fockReproducingKernelFock d))
  let L₁ : ((Fin d → ℂ) →₀ ℂ) →ₗ[ℂ] BargmannFockSpace d :=
    Finsupp.linearCombination ℂ (fockReproducingKernelFock d)
  let L₂ : ((Fin d → ℂ) →₀ ℂ) →ₗ[ℂ] H :=
    Finsupp.linearCombination ℂ (fun ζ ↦ (a⁻¹ : ℂ) • bargmannKernelRep d ι ζ)
  have hL_norm : ∀ μ : (Fin d → ℂ) →₀ ℂ, ‖L₂ μ‖ = ‖L₁ μ‖ := by
    intro μ
    have hinner_eq : ⟪L₂ μ, L₂ μ⟫_ℂ = ⟪L₁ μ, L₁ μ⟫_ℂ := by
      simp only [L₁, L₂, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right]
      refine Finset.sum_congr rfl fun ζ _ ↦ ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [← hilbertBargmannKernel_eq_inner, hK ζ η, ← fockEval_fockReproducingKernelFock d ζ η,
        ← inner_fockReproducingKernelFock, map_inv₀, Complex.conj_ofReal]
      calc μ ζ * ((a⁻¹ : ℂ) * (starRingEnd ℂ (μ η) * ((a⁻¹ : ℂ) * ((c₀ : ℂ) *
            ⟪fockReproducingKernelFock d η, fockReproducingKernelFock d ζ⟫_ℂ))))
          = ((a⁻¹ : ℂ) ^ 2 * (c₀ : ℂ)) *
              (μ ζ * (starRingEnd ℂ (μ η) *
                ⟪fockReproducingKernelFock d η, fockReproducingKernelFock d ζ⟫_ℂ)) := by ring
        _ = μ ζ * (starRingEnd ℂ (μ η) *
              ⟪fockReproducingKernelFock d η, fockReproducingKernelFock d ζ⟫_ℂ) := by
              rw [ha_inv_sq, one_mul]
    have h1 : ⟪L₂ μ, L₂ μ⟫_ℂ = ((‖L₂ μ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have h2 : ⟪L₁ μ, L₁ μ⟫_ℂ = ((‖L₁ μ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have hsq_r := Complex.ofReal_injective (h1.symm.trans (hinner_eq.trans h2))
    nlinarith [norm_nonneg (L₂ μ), norm_nonneg (L₁ μ)]
  have hker : LinearMap.ker L₁ ≤ LinearMap.ker L₂ := by
    intro μ hμ
    rw [LinearMap.mem_ker] at hμ ⊢
    have h0 := hL_norm μ
    rw [hμ, norm_zero, norm_eq_zero] at h0
    exact h0
  have hrange : LinearMap.range L₁ = S_fock := Finsupp.range_linearCombination _
  let qEquiv : (((Fin d → ℂ) →₀ ℂ) ⧸ LinearMap.ker L₁) ≃ₗ[ℂ] S_fock :=
    (L₁.quotKerEquivRange).trans (LinearEquiv.ofEq _ _ hrange)
  let f₀ : S_fock →ₗ[ℂ] H :=
    (Submodule.liftQ (LinearMap.ker L₁) L₂ hker).comp qEquiv.symm.toLinearMap
  have hf₀_apply : ∀ μ : (Fin d → ℂ) →₀ ℂ,
      f₀ ⟨L₁ μ, hrange ▸ LinearMap.mem_range_self L₁ μ⟩ = L₂ μ := by
    intro μ
    have hq : qEquiv.symm ⟨L₁ μ, hrange ▸ LinearMap.mem_range_self L₁ μ⟩ =
        Submodule.Quotient.mk μ := by
      apply qEquiv.injective
      rw [qEquiv.apply_symm_apply]
      ext
      rfl
    change Submodule.liftQ (LinearMap.ker L₁) L₂ hker
      (qEquiv.symm ⟨L₁ μ, hrange ▸ LinearMap.mem_range_self L₁ μ⟩) = L₂ μ
    rw [hq, Submodule.liftQ_apply]
  have hf₀_norm : ∀ x : S_fock, ‖f₀ x‖ = ‖S_fock.subtype x‖ := by
    rintro ⟨v, hv⟩
    rw [← hrange, LinearMap.mem_range] at hv
    obtain ⟨μ, rfl⟩ := hv
    rw [hf₀_apply μ]
    exact hL_norm μ
  have hS_dense : DenseRange S_fock.subtype := by
    rw [DenseRange, Submodule.coe_subtype, Subtype.range_val, dense_iff_closure_eq,
      ← Submodule.topologicalClosure_coe, dense_span_fockReproducingKernelFock d, Submodule.top_coe]
  let U_li : BargmannFockSpace d →ₗᵢ[ℂ] H := f₀.extendOfIsometry hS_dense hf₀_norm
  have hU_ker : ∀ ζ : Fin d → ℂ,
      U_li (fockReproducingKernelFock d ζ) = (a⁻¹ : ℂ) • bargmannKernelRep d ι ζ := by
    intro ζ
    have hsingle : L₁ (Finsupp.single ζ 1) = fockReproducingKernelFock d ζ := by
      simp [L₁]
    have hsingle2 : L₂ (Finsupp.single ζ 1) = (a⁻¹ : ℂ) • bargmannKernelRep d ι ζ := by
      simp [L₂]
    have hx : S_fock.subtype ⟨L₁ (Finsupp.single ζ 1),
        hrange ▸ LinearMap.mem_range_self L₁ (Finsupp.single ζ 1)⟩ =
        fockReproducingKernelFock d ζ := hsingle
    rw [← hx, LinearMap.extendOfIsometry_eq, hf₀_apply, hsingle2]
  have hU_surj : Function.Surjective U_li := by
    rw [← Set.range_eq_univ, Set.eq_univ_iff_forall]
    intro y
    let R_sub : Submodule ℂ H := LinearMap.range U_li.toLinearMap
    have hclosed : IsClosed (Set.range U_li) := U_li.isometry.isClosedEmbedding.isClosed_range
    have hsub_range : Set.range (bargmannKernelRep d ι) ⊆ (R_sub : Set H) := by
      rintro _ ⟨ζ, rfl⟩
      refine ⟨(a : ℂ) • fockReproducingKernelFock d ζ, ?_⟩
      simp only [LinearIsometry.coe_toLinearMap, map_smul, hU_ker, smul_smul]
      have ha_mul : (a : ℂ) * (a⁻¹ : ℂ) = 1 :=
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne')
      rw [ha_mul, one_smul]
    have hspan_le : (Submodule.span ℂ (Set.range (bargmannKernelRep d ι)) : Set H) ⊆
        Set.range U_li := Submodule.span_le.mpr hsub_range
    have hcl_sub : closure (Submodule.span ℂ (Set.range (bargmannKernelRep d ι)) : Set H) ⊆
        Set.range U_li := hclosed.closure_subset_iff.mpr hspan_le
    have huniv : closure (Submodule.span ℂ (Set.range (bargmannKernelRep d ι)) : Set H) =
        Set.univ := by
      rw [← Submodule.topologicalClosure_coe, dense_span_bargmannKernelRep hinj, Submodule.top_coe]
    rw [huniv] at hcl_sub
    exact hcl_sub (Set.mem_univ y)
  let U : BargmannFockSpace d ≃ₗᵢ[ℂ] H := LinearIsometryEquiv.ofSurjective U_li hU_surj
  refine ⟨U, a, ha, fun c z ↦ ?_⟩
  have hk_eq : bargmannKernelRep d ι z = (a : ℂ) • U (fockReproducingKernelFock d z) := by
    change bargmannKernelRep d ι z = (a : ℂ) • U_li (fockReproducingKernelFock d z)
    rw [hU_ker, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne'), one_smul]
  rw [← inner_bargmannKernelRep, hk_eq, inner_smul_left, Complex.conj_ofReal, U.inner_map_map,
    inner_fockReproducingKernelFock]

end IsometricWeylCovariance

section MainTheorems

variable {d : ℕ}

/-- **Theorem 0.2**: Let $\mathcal{H}$ be a nontrivial complex
Hilbert space continuously and injectively embedded into $\mathcal{S}'(\mathbf{R}^d)$, and
isometrically invariant under translations and modulations (`‖T x ξ f‖ = ‖f‖`). Then
$\mathcal{H}$ is linearly isomorphic to $L^2(\mathbf{R}^d)$ with $\|f\|_{\mathcal{H}} =
C \|f\|_{L^2(\mathbf{R}^d)}$ (`\eqref{Eq:NormEquiv}`) for some constant $C > 0$. -/
theorem isometric_tfShift_hilbert_iso_lpTwo
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (hinj : Function.Injective ι)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H)
    (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
    (hisom : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ = ‖f‖) :
    ∃ (Φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗ[ℂ] H) (C : ℝ),
      0 < C ∧
      (∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        ι (Φ f) = MeasureTheory.Lp.toTemperedDistributionCLM ℂ
          (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 f) ∧
      (∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        ‖Φ f‖ = C * ‖f‖) := by
  obtain ⟨U, a, ha, hU⟩ := exists_bargmannFock_iso_hilbert hinj hcompat hisom
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have ha_inv_c : (a⁻¹ : ℂ) ≠ 0 := inv_ne_zero ha_c
  let Φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗ[ℂ] H :=
    (bargmannTransformLp d).toLinearEquiv.trans
      ((LinearEquiv.smulOfNeZero ℂ (BargmannFockSpace d) (a⁻¹ : ℂ) ha_inv_c).trans U.toLinearEquiv)
  refine ⟨Φ, a⁻¹, inv_pos.mpr ha, fun f ↦ ?_, fun f ↦ ?_⟩
  · apply bargmannTransformTempered_injective d
    ext z
    have hΦf : Φ f = U ((a⁻¹ : ℂ) • bargmannTransformLp d f) := rfl
    rw [hΦf, hU, ← fockEval_bargmannTransformLp, fockEval_eq, map_smul,
      bargmannTransformPilipovicDual_smul, ← mul_assoc, mul_inv_cancel₀ ha_c, one_mul]
    rfl
  · have hΦf : Φ f = U ((a⁻¹ : ℂ) • bargmannTransformLp d f) := rfl
    rw [hΦf, U.norm_map, norm_smul, (bargmannTransformLp d).norm_map, ← Complex.ofReal_inv,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]

/-- **Theorem 0.1**: Let $\mathcal{H}$ be a complex Hilbert
space continuously and injectively embedded into $\mathcal{S}'(\mathbf{R}^d)$, isometrically
invariant under translations and modulations, and containing a nonzero element in Feichtinger's
algebra $S_0(\mathbf{R}^d) = M^{1,1}(\mathbf{R}^d)$. Then $\mathcal{H}$ is linearly isomorphic
to $L^2(\mathbf{R}^d)$ with $\|f\|_{\mathcal{H}} = C \|f\|_{L^2(\mathbf{R}^d)}$ for some
constant $C > 0$. -/
theorem isometric_tfShift_hilbert_iso_lpTwo_of_mem_feichtinger
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (hinj : Function.Injective ι)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H)
    (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
    (hisom : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ = ‖f‖)
    (hfeich : ∃ f₀ : H, ι f₀ ≠ 0 ∧ InFeichtingerAlgebra d (ι f₀)) :
    ∃ (Φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗ[ℂ] H) (C : ℝ),
      0 < C ∧
      (∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        ι (Φ f) = MeasureTheory.Lp.toTemperedDistributionCLM ℂ
          (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 f) ∧
      (∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        ‖Φ f‖ = C * ‖f‖) := by
  obtain ⟨f₀, hf₀_ne, _⟩ := hfeich
  have hf₀_zero : f₀ ≠ 0 := fun h0 ↦ hf₀_ne (h0 ▸ map_zero ι)
  have : Nontrivial H := ⟨⟨f₀, 0, hf₀_zero⟩⟩
  exact isometric_tfShift_hilbert_iso_lpTwo ι hinj T hcompat hisom

/-- **Theorem 0.3 (`\label{Thm:InvHilbertSpaces2}`, Main Theorem)**: Let $\mathcal{H}$ be a
nontrivial complex Hilbert space continuously and injectively embedded into
$\mathcal{S}'(\mathbf{R}^d)$ such that
$\|e^{i\langle\cdot,\xi\rangle} f(\cdot - x)\|_{\mathcal{H}} \le C_0 \|f\|_{\mathcal{H}}$
for some constant $C_0 \ge 1$ independent of $f \in \mathcal{H}$ and $x, \xi \in \mathbf{R}^d$.
Then $\mathcal{H}$ is linearly isomorphic to $L^2(\mathbf{R}^d)$ with the two-sided norm
equivalence $C_0^{-1} C \|f\|_{L^2(\mathbf{R}^d)} \le \|f\|_{\mathcal{H}} \le
C_0 C \|f\|_{L^2(\mathbf{R}^d)}$ (`\eqref{Eq:NormEquiv2}`) for some constant $C > 0$. -/
theorem nonIsometric_tfShift_hilbert_iso_lpTwo
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (hinj : Function.Injective ι)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H)
    (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
    (hbound : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ ≤ C₀ * ‖f‖) :
    ∃ (Φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗ[ℂ] H) (C : ℝ),
      0 < C ∧
      (∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        ι (Φ f) = MeasureTheory.Lp.toTemperedDistributionCLM ℂ
          (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 f) ∧
      (∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        C₀⁻¹ * C * ‖f‖ ≤ ‖Φ f‖ ∧ ‖Φ f‖ ≤ C₀ * C * ‖f‖) := by
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_continuous_tempered d ι hinj
  let AH := AveragedHilbert ι hinj C₀ hC₀ T hcompat hbound
  let e : H ≃ₗ[ℂ] AH := equivAveragedHilbert ι hinj C₀ hC₀ T hcompat hbound
  have : Nontrivial AH := e.symm.toEquiv.nontrivial
  let unvalCLM : AH →L[ℂ] H :=
    { toLinearMap := e.symm.toLinearMap
      cont := AddMonoidHomClass.continuous_of_bound e.symm.toLinearMap C₀ fun u ↦ by
        have hlow := (avgNorm_equivalences ι hinj C₀ hC₀ T hcompat hbound u.val).1
        change C₀⁻¹ * ‖e.symm u‖ ≤ ‖u‖ at hlow
        calc ‖e.symm u‖ = C₀ * (C₀⁻¹ * ‖e.symm u‖) := by field_simp [hC₀_pos.ne']
          _ ≤ C₀ * ‖u‖ := by gcongr }
  let ι_AH : AH →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) := ι.comp unvalCLM
  have hinj_AH : Function.Injective ι_AH := hinj.comp e.symm.injective
  let T_AH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → AH →ₗ[ℂ] AH :=
    fun x ξ ↦ e.toLinearMap.comp ((T x ξ).comp e.symm.toLinearMap)
  have hcompat_AH : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (u : AH),
      ι_AH (T_AH x ξ u) = tfShiftTempered x ξ (ι_AH u) := fun x ξ u ↦ by
    change ι (e.symm (e (T x ξ (e.symm u)))) = tfShiftTempered x ξ (ι (e.symm u))
    rw [e.symm_apply_apply, hcompat]
  have hisom_AH : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (u : AH), ‖T_AH x ξ u‖ = ‖u‖ :=
    fun x ξ u ↦ by
      change ‖e (T x ξ (e.symm u))‖ = ‖u‖
      rw [(convEquivHilbNorm ι hinj C₀ hC₀ T hcompat hbound).2 x ξ (e.symm u), e.apply_symm_apply]
  obtain ⟨Ψ, C, hC, hΨ_compat, hΨ_norm⟩ :=
    isometric_tfShift_hilbert_iso_lpTwo ι_AH hinj_AH T_AH hcompat_AH hisom_AH
  refine ⟨Ψ.trans e.symm, C, hC, fun f ↦ ?_, fun f ↦ ?_⟩
  · exact hΨ_compat f
  · have heq : (Ψ.trans e.symm) f = e.symm (Ψ f) := rfl
    have he_bounds := (convEquivHilbNorm ι hinj C₀ hC₀ T hcompat hbound).1 (e.symm (Ψ f))
    rw [e.apply_symm_apply, hΨ_norm f] at he_bounds
    rw [heq]
    refine ⟨?_, ?_⟩
    · calc C₀⁻¹ * C * ‖f‖ = C₀⁻¹ * (C * ‖f‖) := by ring
        _ ≤ C₀⁻¹ * (C₀ * ‖e.symm (Ψ f)‖) :=
            mul_le_mul_of_nonneg_left he_bounds.2 (inv_nonneg.mpr hC₀_pos.le)
        _ = ‖e.symm (Ψ f)‖ := by field_simp [hC₀_pos.ne']
    · calc ‖e.symm (Ψ f)‖ = C₀ * (C₀⁻¹ * ‖e.symm (Ψ f)‖) := by field_simp [hC₀_pos.ne']
        _ ≤ C₀ * (C * ‖f‖) := mul_le_mul_of_nonneg_left he_bounds.1 hC₀_pos.le
        _ = C₀ * C * ‖f‖ := by ring

end MainTheorems

end Papers.arxiv_2407_08435
