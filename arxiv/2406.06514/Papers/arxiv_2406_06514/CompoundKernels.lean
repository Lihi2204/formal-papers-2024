module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimia Kazemian, Yahya Sattar, Sarah Dean,
   "Random Features Approximation for Control-Affine Systems", arXiv:2406.06514 (v1),
   https://arxiv.org/abs/2406.06514v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2406_06514.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration

/-!
# Compound Control-Affine Kernels, Random Fourier Unbiasedness, and Pointwise Error Bounds

Formalization of Sections 2.2 and 3.2 and Appendix A (proofs of Theorems 1–3 and Proposition 1)
of `arXiv:2406.06514v1` (*Random Features Approximation for Control-Affine Systems*,
Kazemian–Sattar–Dean, L4DC 2024) under standard Lean axioms:

1. **Random Fourier features and Gaussian spectral parameter repairs**:
   `inner_rffStateBasis_eq_cos`, `erratum_ex_rff_gaussian_variance_counterexample`,
   `ex_rff_repaired_bandwidth`, `ex_rff_repaired_variance`.
2. **ADP and AD kernel positive semidefiniteness and RKHS existence**:
   `posSemidef_adpKernel`, `adpKernel_nonneg_diag`, `exists_rkhs_adpKernel`,
   `posSemidef_adKernel`, `adKernel_nonneg_diag`, `exists_rkhs_adKernel`,
   `exists_rkhs_adKernel_of_rkhs` (universe-polymorphic over any additive commutative group
   `V : Type u`).
3. **Expectation unbiasedness for ADP and AD random Fourier features**:
   `integral_inner_adpBasis_rff_eq`, `integral_inner_adpBasis_rff_pi_eq`,
   `integral_inner_adpBasis_rff_bochner_eq`, `integral_inner_adBasis_rff_eq`,
   `integral_inner_adBasis_rff_pi_eq`, `integral_inner_adBasis_rff_bochner_eq`.
4. **Pointwise approximation bounds and Proposition 1 counterexamples**:
   `erratum_prop_kernelapprox_negative_dot_counterexample`,
   `erratum_prop_kernelapprox_ad_missing_factor_counterexample`,
   `erratum_prop_kernelapprox_small_eps_counterexample`,
   `erratum_prop_kernelapprox_diagonal_only_counterexample`,
   `erratum_prop_kernelapprox_diagonal_rff_counterexample`,
   `adpKernel_sub_inner_adpBasis_le`, `adKernel_sub_inner_adBasis_le`,
   `compoundKernels_joint_domain_inhabited`.

## Main declarations

* `Papers.arxiv_2406_06514.inner_rffStateBasis_eq_cos`,
  `Papers.arxiv_2406_06514.erratum_ex_rff_gaussian_variance_counterexample`,
  `Papers.arxiv_2406_06514.ex_rff_repaired_bandwidth`,
  `Papers.arxiv_2406_06514.ex_rff_repaired_variance`.
* `Papers.arxiv_2406_06514.posSemidef_adpKernel`,
  `Papers.arxiv_2406_06514.adpKernel_nonneg_diag`,
  `Papers.arxiv_2406_06514.exists_rkhs_adpKernel`,
  `Papers.arxiv_2406_06514.posSemidef_adKernel`,
  `Papers.arxiv_2406_06514.adKernel_nonneg_diag`,
  `Papers.arxiv_2406_06514.exists_rkhs_adKernel`,
  `Papers.arxiv_2406_06514.exists_rkhs_adKernel_of_rkhs`.
* `Papers.arxiv_2406_06514.integral_inner_adpBasis_rff_eq`,
  `Papers.arxiv_2406_06514.integral_inner_adpBasis_rff_pi_eq`,
  `Papers.arxiv_2406_06514.integral_inner_adpBasis_rff_bochner_eq`,
  `Papers.arxiv_2406_06514.integral_inner_adBasis_rff_eq`,
  `Papers.arxiv_2406_06514.integral_inner_adBasis_rff_pi_eq`,
  `Papers.arxiv_2406_06514.integral_inner_adBasis_rff_bochner_eq`.
* `Papers.arxiv_2406_06514.erratum_prop_kernelapprox_negative_dot_counterexample`,
  `Papers.arxiv_2406_06514.erratum_prop_kernelapprox_ad_missing_factor_counterexample`,
  `Papers.arxiv_2406_06514.erratum_prop_kernelapprox_small_eps_counterexample`,
  `Papers.arxiv_2406_06514.erratum_prop_kernelapprox_diagonal_only_counterexample`,
  `Papers.arxiv_2406_06514.erratum_prop_kernelapprox_diagonal_rff_counterexample`,
  `Papers.arxiv_2406_06514.adpKernel_sub_inner_adpBasis_le`,
  `Papers.arxiv_2406_06514.adKernel_sub_inner_adBasis_le`,
  `Papers.arxiv_2406_06514.compoundKernels_joint_domain_inhabited`.

## Source correspondence

* `root.tex` (`arXiv:2406.06514v1`), Sections 2.2, 3.2, and
  Appendix A (`sec:proofs`, A.1–A.4: `bochner` / Eq. (4), `ex:rff`, `eq:rfx` / Eq. (5),
  `def:ADP_kernel`, `thrm:adp_approx`, `def:AD_kernel`, `thm:ad-kernel`,
  `thrm:Affine-dense rf`, `prop:kernelapprox` / Eq. (6)).

## Formalization notes

See `Papers/arxiv_2406_06514/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2406_06514

open Complex Finset InnerProductSpace Matrix MeasureTheory ProbabilityTheory Real
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix NNReal

universe u

/-! ### 1. Random Fourier Features and Gaussian Spectral Bandwidth Repair -/

section RandomFourierBasis

/-- Deterministic inner product of two state-dependent RFF vectors equals the sample average of
`cos ⟪ω j, x - x'⟫_ℝ`. -/
theorem inner_rffStateBasis_eq_cos {n K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin n)) (x x' : EuclideanSpace ℝ (Fin n)) :
    ⟪rffStateBasis ω x, rffStateBasis ω x'⟫_ℝ =
      (1 / (K : ℝ)) * ∑ j : Fin K, Real.cos ⟪ω j, x - x'⟫_ℝ := by
  rw [rffStateBasis_def, rffStateBasis_def, ProbabilityTheory.inner_randomFourierFeature_eq,
    inv_eq_one_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sub_right, Real.cos_sub]
  ring

private lemma gaussianReal_eq_gaussianSpectralMeasure {γ : ℝ} (hγ : 0 ≤ γ) :
    ProbabilityTheory.gaussianReal 0 (2 * γ).toNNReal =
      ProbabilityTheory.gaussianSpectralMeasure ℝ γ := by
  refine Measure.ext_of_charFun ?_
  ext t
  rw [ProbabilityTheory.charFun_gaussianReal,
    ProbabilityTheory.charFun_gaussianSpectralMeasure hγ]
  simp only [Complex.ofReal_zero, Real.norm_eq_abs, sq_abs]
  rw [Real.coe_toNNReal _ (by positivity)]
  congr 1
  push_cast
  ring

/-- Counterexample refuting the unadjusted Gaussian RFF variance formula:
for `γ = 2`, `x = 1`, `x' = 0`, and `ϑ ~ N(0, 2γ)`, the RFF cosine expectation equals `exp (-2)`,
whereas `exp (-(1 / γ) * ‖x - x'‖ ^ 2) = exp (-1 / 2)`. -/
theorem erratum_ex_rff_gaussian_variance_counterexample :
    ∃ (γ x x' : ℝ), γ = 2 ∧ x = 1 ∧ x' = 0 ∧
      let P : Measure ℝ := ProbabilityTheory.gaussianReal 0 (2 * γ).toNNReal
      (∫ ϑ, Real.cos (ϑ * (x - x')) ∂P) = Real.exp (-2) ∧
        (∫ ϑ, Real.cos (ϑ * (x - x')) ∂P) ≠ Real.exp (-(1 / γ) * ‖x - x'‖ ^ 2) := by
  refine ⟨2, 1, 0, rfl, rfl, rfl, ?_⟩
  dsimp only
  have hP : ProbabilityTheory.gaussianReal 0 (2 * (2 : ℝ)).toNNReal =
      ProbabilityTheory.gaussianSpectralMeasure ℝ 2 :=
    gaussianReal_eq_gaussianSpectralMeasure (by norm_num)
  have hint : (∫ ϑ, Real.cos (ϑ * ((1 : ℝ) - 0))
      ∂ProbabilityTheory.gaussianReal 0 (2 * (2 : ℝ)).toNNReal) = Real.exp (-2) := by
    rw [hP]
    have heq : (fun ϑ : ℝ ↦ Real.cos (ϑ * ((1 : ℝ) - 0))) =
        fun ϑ : ℝ ↦ Real.cos ⟪ϑ, (1 : ℝ) - 0⟫_ℝ := by
      ext ϑ
      simp [RCLike.inner_apply, mul_comm]
    rw [heq, ProbabilityTheory.integral_cos_gaussianSpectralMeasure (V := ℝ)
      (γ := 2) (by norm_num) ((1 : ℝ) - 0)]
    norm_num
  refine ⟨hint, ?_⟩
  rw [hint]
  simpa [one_div] using ProbabilityTheory.exp_neg_two_ne_exp_neg_half

/-- Repaired bandwidth version of Gaussian RFF unbiasedness: sampling `ω j` i.i.d. from
`N(0, 2γ I_n)` (`gaussianSpectralMeasure (EuclideanSpace ℝ (Fin n)) γ`, `0 ≤ γ`) yields an
unbiased estimator of the RBF kernel `exp (-γ * ‖x - x'‖ ^ 2)`. -/
theorem ex_rff_repaired_bandwidth {n K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 ≤ γ)
    (x x' : EuclideanSpace ℝ (Fin n)) :
    (∫ ω : Fin K → EuclideanSpace ℝ (Fin n),
      ⟪rffStateBasis ω x, rffStateBasis ω x'⟫_ℝ
      ∂(Measure.pi fun _ : Fin K ↦
        ProbabilityTheory.gaussianSpectralMeasure (EuclideanSpace ℝ (Fin n)) γ)) =
      Real.exp (-γ * ‖x - x'‖ ^ 2) := by
  let P : Measure (Fin K → EuclideanSpace ℝ (Fin n)) :=
    Measure.pi fun _ : Fin K ↦
      ProbabilityTheory.gaussianSpectralMeasure (EuclideanSpace ℝ (Fin n)) γ
  have hP : IsProbabilityMeasure P := inferInstance
  have hlaw : ∀ j : Fin K,
      HasLaw (fun ω : Fin K → EuclideanSpace ℝ (Fin n) ↦ ω j)
        (ProbabilityTheory.gaussianSpectralMeasure (EuclideanSpace ℝ (Fin n)) γ) P :=
    fun j ↦ ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
  simpa only [rffStateBasis_def] using
    ProbabilityTheory.integral_inner_randomFourierFeature_gaussian hK hγ hlaw x x'

/-- Repaired variance version of Gaussian RFF unbiasedness: sampling `ω j` i.i.d. from
`N(0, (2 / γ) I_n)` (`gaussianSpectralMeasure (EuclideanSpace ℝ (Fin n)) (1 / γ)`, `0 < γ`) yields
an unbiased estimator of the RBF kernel `exp (-(1 / γ) * ‖x - x'‖ ^ 2)`. -/
theorem ex_rff_repaired_variance {n K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 < γ)
    (x x' : EuclideanSpace ℝ (Fin n)) :
    (∫ ω : Fin K → EuclideanSpace ℝ (Fin n),
      ⟪rffStateBasis ω x, rffStateBasis ω x'⟫_ℝ
      ∂(Measure.pi fun _ : Fin K ↦
        ProbabilityTheory.gaussianSpectralMeasure (EuclideanSpace ℝ (Fin n)) (1 / γ))) =
      Real.exp (-(1 / γ) * ‖x - x'‖ ^ 2) :=
  ex_rff_repaired_bandwidth hK (one_div_pos.mpr hγ).le x x'

end RandomFourierBasis

/-! ### 2. ADP and AD Kernels and RKHS Realization -/

section CompoundRKHS

/-- The Affine Dot Product (ADP) compound kernel `adpKernel k` is positive semidefinite whenever
every component state kernel `k i` is positive semidefinite. -/
theorem posSemidef_adpKernel {X : Type*} {m : ℕ} (k : Fin (m + 1) → X → X → ℝ)
    (hk : ∀ i, Matrix.PosSemidef (k i)) :
    Matrix.PosSemidef (adpKernel k) := by
  classical
  refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun s s' ↦ ?_, fun {ι : Type} _ v c ↦ ?_⟩
  · simp only [star_trivial, adpKernel_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsym : k i s'.1 s.1 = k i s.1 s'.1 := by
      simpa only [Matrix.of_apply, star_trivial] using (hk i).isHermitian.apply s.1 s'.1
    rw [hsym]
    ring
  · simp only [star_trivial, adpKernel_def, Finset.mul_sum, Finset.sum_mul]
    have hswap : (∑ a : ι, ∑ b : ι, ∑ i : Fin (m + 1),
        c a * ((augControl (v a).2).ofLp i * k i (v a).1 (v b).1 *
          (augControl (v b).2).ofLp i) * c b) =
        ∑ i : Fin (m + 1), ∑ a : ι, ∑ b : ι,
          c a * ((augControl (v a).2).ofLp i * k i (v a).1 (v b).1 *
            (augControl (v b).2).ofLp i) * c b := by
      calc (∑ a : ι, ∑ b : ι, ∑ i : Fin (m + 1),
              c a * ((augControl (v a).2).ofLp i * k i (v a).1 (v b).1 *
                (augControl (v b).2).ofLp i) * c b)
          = ∑ a : ι, ∑ i : Fin (m + 1), ∑ b : ι,
              c a * ((augControl (v a).2).ofLp i * k i (v a).1 (v b).1 *
                (augControl (v b).2).ofLp i) * c b :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = ∑ i : Fin (m + 1), ∑ a : ι, ∑ b : ι,
              c a * ((augControl (v a).2).ofLp i * k i (v a).1 (v b).1 *
                (augControl (v b).2).ofLp i) * c b :=
            Finset.sum_comm
    rw [hswap]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hi := (TauCeti.posSemidef_iff_finite_sum.mp (hk i)).2
      (fun a ↦ (v a).1) (fun a ↦ c a * (augControl (v a).2).ofLp i)
    simp only [star_trivial] at hi
    refine le_trans hi (le_of_eq ?_)
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring

/-- Diagonal nonnegativity of the ADP compound kernel `adpKernel k` whenever every component
state kernel `k i` is positive semidefinite. -/
theorem adpKernel_nonneg_diag {X : Type*} {m : ℕ} (k : Fin (m + 1) → X → X → ℝ)
    (hk : ∀ i, Matrix.PosSemidef (k i)) (s : X × EuclideanSpace ℝ (Fin m)) :
    0 ≤ adpKernel k s s :=
  (posSemidef_adpKernel k hk).diag_nonneg

/-- The Affine Dot Product (ADP) compound kernel `adpKernel k` is the reproducing kernel of a
complete scalar RKHS whenever every component state kernel `k i` is positive semidefinite. -/
theorem exists_rkhs_adpKernel {X : Type u} {m : ℕ} (k : Fin (m + 1) → X → X → ℝ)
    (hk : ∀ i, Matrix.PosSemidef (k i)) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H (X × EuclideanSpace ℝ (Fin m)) ℝ),
      ∀ s s', RKHS.kernel H s s' 1 = adpKernel k s s' :=
  ((TauCeti.posSemidef_feature_rkhs_tfae (adpKernel k)).out 1 4).mp
    (posSemidef_adpKernel k hk)

/-- The Affine Dense (AD) compound kernel `adKernel κ` is positive semidefinite whenever each
shift-invariant component kernel `(x, x') ↦ κ i (x - x')` on an additive commutative group `V` is
positive semidefinite and normalized by `κ i 0 = 1`. -/
theorem posSemidef_adKernel {V : Type*} [AddCommGroup V] {m : ℕ}
    (κ : Fin (m + 1) → V → ℝ)
    (hκ : ∀ i, Matrix.PosSemidef (fun x x' : V ↦ κ i (x - x')))
    (h0 : ∀ i, κ i 0 = 1) :
    Matrix.PosSemidef (adKernel κ) := by
  let kCentered : Fin (m + 1) → V → V → ℝ :=
    fun i x x' ↦ κ i (x - x') - κ i x * κ i x'
  have hkCentered_psd : ∀ i, Matrix.PosSemidef (kCentered i) :=
    fun i ↦ (hκ i).shift_sub_mul (h0 i)
  have hadp_psd : Matrix.PosSemidef (adpKernel kCentered) :=
    posSemidef_adpKernel kCentered hkCentered_psd
  let Φ₀ : V × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun s ↦ ∑ i : Fin (m + 1), (augControl s.2).ofLp i * κ i s.1
  have hrank1_psd : Matrix.PosSemidef (fun s s' ↦ ⟪Φ₀ s, Φ₀ s'⟫_ℝ) :=
    TauCeti.posSemidef_of_inner_eq fun _ _ ↦ rfl
  have hdecomp : adKernel κ = adpKernel kCentered + fun s s' ↦ ⟪Φ₀ s, Φ₀ s'⟫_ℝ := by
    ext ⟨x, u⟩ ⟨x', u'⟩
    simp only [Pi.add_apply, adKernel_apply, adpKernel_def, kCentered]
    have hsplit : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (augControl u).ofLp i * adKernelMatrix κ x x' i j * (augControl u').ofLp j) =
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (augControl u).ofLp i *
            (if i = j then κ i (x - x') - κ i x * κ i x' else 0) *
            (augControl u').ofLp j) +
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (augControl u).ofLp i * (κ i x * κ j x') * (augControl u').ofLp j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [adKernelMatrix_apply_eq_centered_add]
      ring
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    · have hinner_eq : ⟪Φ₀ (x, u), Φ₀ (x', u')⟫_ℝ = Φ₀ (x, u) * Φ₀ (x', u') := by
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hinner_eq]
      dsimp only [Φ₀]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  rw [hdecomp]
  exact Matrix.PosSemidef.add hadp_psd hrank1_psd

/-- Diagonal nonnegativity of the AD compound kernel `adKernel κ` whenever each shift-invariant
component kernel `(x, x') ↦ κ i (x - x')` on `V` is positive semidefinite and normalized by
`κ i 0 = 1`. -/
theorem adKernel_nonneg_diag {V : Type*} [AddCommGroup V] {m : ℕ}
    (κ : Fin (m + 1) → V → ℝ)
    (hκ : ∀ i, Matrix.PosSemidef (fun x x' : V ↦ κ i (x - x')))
    (h0 : ∀ i, κ i 0 = 1) (s : V × EuclideanSpace ℝ (Fin m)) :
    0 ≤ adKernel κ s s :=
  (posSemidef_adKernel κ hκ h0).diag_nonneg

/-- The Affine Dense (AD) compound kernel `adKernel κ` is the reproducing kernel of a complete
scalar RKHS whenever each shift-invariant component kernel `(x, x') ↦ κ i (x - x')` on `V` is
positive semidefinite and normalized by `κ i 0 = 1`. -/
theorem exists_rkhs_adKernel {V : Type u} [AddCommGroup V] {m : ℕ}
    (κ : Fin (m + 1) → V → ℝ)
    (hκ : ∀ i, Matrix.PosSemidef (fun x x' : V ↦ κ i (x - x')))
    (h0 : ∀ i, κ i 0 = 1) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H)
      (_ : RKHS ℝ H (V × EuclideanSpace ℝ (Fin m)) ℝ),
      ∀ s s', RKHS.kernel H s s' 1 = adKernel κ s s' :=
  ((TauCeti.posSemidef_feature_rkhs_tfae (adKernel κ)).out 1 4).mp
    (posSemidef_adKernel κ hκ h0)

/-- Existence of a complete scalar RKHS for `adKernel κ` stated directly in terms of
shift-invariant scalar reproducing kernel Hilbert spaces `H i` on `V`: if
`RKHS.kernel (H i) x x' 1 = κ i (x - x')` with `κ i 0 = 1`, then `adKernel κ` is the
reproducing kernel of a complete scalar RKHS on `V × EuclideanSpace ℝ (Fin m)`. -/
theorem exists_rkhs_adKernel_of_rkhs {V : Type u} [AddCommGroup V] {m : ℕ}
    (H : Fin (m + 1) → Type u)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, RKHS ℝ (H i) V ℝ]
    (κ : Fin (m + 1) → V → ℝ)
    (hshift : ∀ i x x', RKHS.kernel (H i) x x' 1 = κ i (x - x'))
    (h0 : ∀ i, κ i 0 = 1) :
    ∃ (Had : Type u) (_ : NormedAddCommGroup Had) (_ : InnerProductSpace ℝ Had)
      (_ : CompleteSpace Had)
      (_ : RKHS ℝ Had (V × EuclideanSpace ℝ (Fin m)) ℝ),
      ∀ s s', RKHS.kernel Had s s' 1 = adKernel κ s s' :=
  exists_rkhs_adKernel κ
    (fun i ↦ (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (hshift i)).1) h0

end CompoundRKHS

/-! ### 3. Expectation Unbiasedness of ADP and AD Random Fourier Features -/

section CompoundRFFUnbiasedness

private lemma charFun_eq_ofReal_integral_cos_of_map_neg {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (ν : Measure V) [IsProbabilityMeasure ν]
    (hsym : Measure.map Neg.neg ν = ν) (v : V) :
    charFun ν v = ((∫ ϑ, Real.cos ⟪ϑ, v⟫_ℝ ∂ν : ℝ) : ℂ) := by
  have hsin_neg : (∫ ϑ, Real.sin ⟪ϑ, v⟫_ℝ ∂ν) = - ∫ ϑ, Real.sin ⟪ϑ, v⟫_ℝ ∂ν := by
    calc (∫ ϑ, Real.sin ⟪ϑ, v⟫_ℝ ∂ν)
        = ∫ ϑ, Real.sin ⟪ϑ, v⟫_ℝ ∂(Measure.map Neg.neg ν) := by rw [hsym]
      _ = ∫ ϑ, Real.sin ⟪-ϑ, v⟫_ℝ ∂ν :=
          integral_map continuous_neg.aemeasurable (by fun_prop)
      _ = ∫ ϑ, -Real.sin ⟪ϑ, v⟫_ℝ ∂ν := by
          refine integral_congr_ae (ae_of_all ν fun ϑ ↦ ?_)
          dsimp only
          rw [inner_neg_left, Real.sin_neg]
      _ = - ∫ ϑ, Real.sin ⟪ϑ, v⟫_ℝ ∂ν := integral_neg _
  have him : (charFun ν v).im = 0 := by
    rw [← MeasureTheory.integral_sin_inner_eq_im_charFun ν v]
    linarith
  have hre : (charFun ν v).re = ∫ ϑ, Real.cos ⟪ϑ, v⟫_ℝ ∂ν :=
    (MeasureTheory.integral_cos_inner_eq_re_charFun ν v).symm
  apply Complex.ext
  · simp [hre]
  · simp [him]

private lemma integrable_inner_rffStateBasis {n m K : ℕ}
    (μ : Fin (m + 1) → Measure (EuclideanSpace ℝ (Fin n)))
    {P : Measure (Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P]
    (hlaw : ∀ i j,
      HasLaw (fun ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n) ↦ ω i j) (μ i) P)
    (i₁ i₂ : Fin (m + 1)) (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n) ↦
      ⟪rffStateBasis (ω i₁) x₁, rffStateBasis (ω i₂) x₂⟫_ℝ) P := by
  have hsin_cont : ∀ x : EuclideanSpace ℝ (Fin n),
      Continuous fun u : EuclideanSpace ℝ (Fin n) ↦ Real.sin ⟪u, x⟫_ℝ := fun x ↦
    Real.continuous_sin.comp (Continuous.inner continuous_id continuous_const)
  have hcos_cont : ∀ x : EuclideanSpace ℝ (Fin n),
      Continuous fun u : EuclideanSpace ℝ (Fin n) ↦ Real.cos ⟪u, x⟫_ℝ := fun x ↦
    Real.continuous_cos.comp (Continuous.inner continuous_id continuous_const)
  have haes_sin : ∀ i x j,
      AEStronglyMeasurable
        (fun ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n) ↦ Real.sin ⟪ω i j, x⟫_ℝ) P :=
    fun i x j ↦ ((hsin_cont x).aemeasurable.comp_aemeasurable
      (hlaw i j).aemeasurable).aestronglyMeasurable
  have haes_cos : ∀ i x j,
      AEStronglyMeasurable
        (fun ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n) ↦ Real.cos ⟪ω i j, x⟫_ℝ) P :=
    fun i x j ↦ ((hcos_cont x).aemeasurable.comp_aemeasurable
      (hlaw i j).aemeasurable).aestronglyMeasurable
  have hterm : ∀ j : Fin K, AEStronglyMeasurable
      (fun ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n) ↦
        Real.sin ⟪ω i₁ j, x₁⟫_ℝ * Real.sin ⟪ω i₂ j, x₂⟫_ℝ +
          Real.cos ⟪ω i₁ j, x₁⟫_ℝ * Real.cos ⟪ω i₂ j, x₂⟫_ℝ) P :=
    fun j ↦ ((haes_sin i₁ x₁ j).mul (haes_sin i₂ x₂ j)).add
      ((haes_cos i₁ x₁ j).mul (haes_cos i₂ x₂ j))
  have haesm : AEStronglyMeasurable
      (fun ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n) ↦
        (K : ℝ)⁻¹ * ∑ j : Fin K,
          (Real.sin ⟪ω i₁ j, x₁⟫_ℝ * Real.sin ⟪ω i₂ j, x₂⟫_ℝ +
            Real.cos ⟪ω i₁ j, x₁⟫_ℝ * Real.cos ⟪ω i₂ j, x₂⟫_ℝ)) P :=
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ hterm j).const_mul _
  have haesm' : AEStronglyMeasurable
      (fun ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n) ↦
        ⟪rffStateBasis (ω i₁) x₁, rffStateBasis (ω i₂) x₂⟫_ℝ) P := by
    refine haesm.congr (ae_of_all P fun ω ↦ ?_)
    dsimp only
    rw [rffStateBasis_def, rffStateBasis_def, ProbabilityTheory.inner_randomFourierFeature_eq]
  refine Integrable.of_bound haesm' 1 (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, rffStateBasis_def, rffStateBasis_def]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [ProbabilityTheory.inner_randomFourierFeature_eq]
    simp
  · calc |⟪ProbabilityTheory.randomFourierFeature (ω i₁) x₁,
            ProbabilityTheory.randomFourierFeature (ω i₂) x₂⟫_ℝ|
        ≤ ‖ProbabilityTheory.randomFourierFeature (ω i₁) x₁‖ *
            ‖ProbabilityTheory.randomFourierFeature (ω i₂) x₂‖ :=
          abs_real_inner_le_norm _ _
      _ = 1 * 1 := by
          rw [ProbabilityTheory.norm_randomFourierFeature hK,
            ProbabilityTheory.norm_randomFourierFeature hK]
      _ = 1 := one_mul 1

/-- Unbiasedness of the ADP random Fourier feature inner product: for independent state RFF blocks
with marginal spectral probability measures `μ i` on `ℝ^n`, the expectation of
`⟪adpBasis (fun i ↦ rffStateBasis (ω i)) x u, adpBasis (fun i ↦ rffStateBasis (ω i)) x' u'⟫_ℝ`
equals `adpKernel (fun i a b ↦ ∫ ϑ, Real.cos ⟪ϑ, a - b⟫_ℝ ∂μ i) (x, u) (x', u')`. -/
theorem integral_inner_adpBasis_rff_eq {n m K : ℕ} (hK : 0 < K)
    (μ : Fin (m + 1) → Measure (EuclideanSpace ℝ (Fin n)))
    {P : Measure (Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P]
    (hlaw : ∀ i j,
      HasLaw (fun ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n) ↦ ω i j) (μ i) P)
    (x x' : EuclideanSpace ℝ (Fin n)) (u u' : EuclideanSpace ℝ (Fin m)) :
    (∫ ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n),
      ⟪adpBasis (fun i ↦ rffStateBasis (ω i)) x u,
        adpBasis (fun i ↦ rffStateBasis (ω i)) x' u'⟫_ℝ ∂P) =
      adpKernel (fun i a b ↦ ∫ ϑ, Real.cos ⟪ϑ, a - b⟫_ℝ ∂μ i) (x, u) (x', u') := by
  simp_rw [inner_adpBasis_eq]
  have hint_term : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
      Integrable (fun ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n) ↦
        (augControl u).ofLp i * ⟪rffStateBasis (ω i) x, rffStateBasis (ω i) x'⟫_ℝ *
          (augControl u').ofLp i) P :=
    fun i _ ↦ ((integrable_inner_rffStateBasis μ hlaw i i x x').const_mul _).mul_const _
  rw [integral_finsetSum Finset.univ hint_term, adpKernel_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_mul_const, integral_const_mul]
  congr 2
  simp_rw [rffStateBasis_def, ProbabilityTheory.inner_randomFourierFeature_self_eq]
  have hcos_cont : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ Real.cos ⟪v, x - x'⟫_ℝ) :=
    Real.continuous_cos.comp (continuous_id.inner continuous_const)
  have hcos_int : ∀ j ∈ (Finset.univ : Finset (Fin K)),
      Integrable (fun ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n) ↦
        Real.cos ⟪ω i j, x - x'⟫_ℝ) P := fun j _ ↦
    Integrable.of_bound
      (hcos_cont.aemeasurable.comp_aemeasurable (hlaw i j).aemeasurable).aestronglyMeasurable
      1 (ae_of_all P fun ω ↦ by simp [Real.abs_cos_le_one])
  rw [integral_const_mul, integral_finsetSum Finset.univ hcos_int]
  have hterm : ∀ j : Fin K,
      (∫ ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n),
        Real.cos ⟪ω i j, x - x'⟫_ℝ ∂P) =
        ∫ ϑ, Real.cos ⟪ϑ, x - x'⟫_ℝ ∂μ i := fun j ↦ by
    have hmap := integral_map (hlaw i j).aemeasurable hcos_cont.aemeasurable.aestronglyMeasurable
    rw [(hlaw i j).map_eq] at hmap
    exact hmap.symm
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'), one_mul]

/-- Unbiasedness of the ADP random Fourier feature inner product under the canonical product
measure across blocks and frequencies. -/
theorem integral_inner_adpBasis_rff_pi_eq {n m K : ℕ} (hK : 0 < K)
    (μ : Fin (m + 1) → Measure (EuclideanSpace ℝ (Fin n)))
    [∀ i, IsProbabilityMeasure (μ i)]
    (x x' : EuclideanSpace ℝ (Fin n)) (u u' : EuclideanSpace ℝ (Fin m)) :
    (∫ ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n),
      ⟪adpBasis (fun i ↦ rffStateBasis (ω i)) x u,
        adpBasis (fun i ↦ rffStateBasis (ω i)) x' u'⟫_ℝ
      ∂(Measure.pi fun i : Fin (m + 1) ↦ Measure.pi fun _ : Fin K ↦ μ i)) =
      adpKernel (fun i a b ↦ ∫ ϑ, Real.cos ⟪ϑ, a - b⟫_ℝ ∂μ i) (x, u) (x', u') := by
  let P : Measure (Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n)) :=
    Measure.pi fun i : Fin (m + 1) ↦ Measure.pi fun _ : Fin K ↦ μ i
  have hP : IsProbabilityMeasure P := inferInstance
  have hlaw : ∀ i j,
      HasLaw (fun ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n) ↦ ω i j) (μ i) P := by
    intro i j
    have hm : Measurable (fun ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n) ↦ ω i j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    refine ⟨hm.aemeasurable, ?_⟩
    have hmp := (measurePreserving_eval (fun _ : Fin K ↦ μ i) j).comp
      (measurePreserving_eval (fun i' : Fin (m + 1) ↦ Measure.pi fun _ : Fin K ↦ μ i') i)
    exact hmp.map_eq
  exact integral_inner_adpBasis_rff_eq hK μ hlaw x x' u u'

/-- Bochner-spectral version of ADP RFF unbiasedness: for continuous normalized shift-invariant
positive-semidefinite kernels `κ i` on `ℝ^n`, sampling i.i.d. frequencies from their Bochner
spectral measures `bochnerSpectralMeasure` makes `⟪adpBasis ..., adpBasis ...⟫_ℝ` an unbiased
estimator of `adpKernel (fun i a b ↦ κ i (a - b)) (x, u) (x', u')`. -/
theorem integral_inner_adpBasis_rff_bochner_eq {n m K : ℕ} (hK : 0 < K)
    (κ : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hcont : ∀ i, Continuous (κ i))
    (hpsd : ∀ i, Matrix.PosSemidef (fun a b ↦ κ i (a - b)))
    (h0 : ∀ i, κ i 0 = 1)
    (x x' : EuclideanSpace ℝ (Fin n)) (u u' : EuclideanSpace ℝ (Fin m)) :
    let μ : Fin (m + 1) → Measure (EuclideanSpace ℝ (Fin n)) := fun i ↦
      MeasureTheory.bochnerSpectralMeasure (hcont i) (hpsd i).isPositiveDefiniteSub_ofReal (h0 i)
    (∫ ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n),
      ⟪adpBasis (fun i ↦ rffStateBasis (ω i)) x u,
        adpBasis (fun i ↦ rffStateBasis (ω i)) x' u'⟫_ℝ
      ∂(Measure.pi fun i : Fin (m + 1) ↦ Measure.pi fun _ : Fin K ↦ μ i)) =
      adpKernel (fun i a b ↦ κ i (a - b)) (x, u) (x', u') := by
  intro μ
  rw [integral_inner_adpBasis_rff_pi_eq hK μ x x' u u']
  congr 1
  ext i a b
  exact MeasureTheory.integral_cos_bochnerSpectralMeasure (hcont i)
    (hpsd i).isPositiveDefiniteSub_ofReal (h0 i) (a - b)

/-- Unbiasedness of the AD random Fourier feature inner product: for independent state RFF blocks
with symmetric marginal spectral probability measures `μ i` (`Measure.map Neg.neg (μ i) = μ i`)
on `ℝ^n`, the expectation of
`⟪adBasis (fun i ↦ rffStateBasis (ω i)) x u, adBasis (fun i ↦ rffStateBasis (ω i)) x' u'⟫_ℝ`
equals `adKernel (fun i v ↦ ∫ ϑ, Real.cos ⟪ϑ, v⟫_ℝ ∂μ i) (x, u) (x', u')`. -/
theorem integral_inner_adBasis_rff_eq {n m K : ℕ} (hK : 0 < K)
    (μ : Fin (m + 1) → Measure (EuclideanSpace ℝ (Fin n)))
    [∀ i, IsProbabilityMeasure (μ i)]
    (hsym : ∀ i, Measure.map Neg.neg (μ i) = μ i)
    {P : Measure (Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P]
    (hindep : iIndepFun
      (fun i (ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n)) ↦ ω i) P)
    (hlaw : ∀ i j,
      HasLaw (fun ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n) ↦ ω i j) (μ i) P)
    (x x' : EuclideanSpace ℝ (Fin n)) (u u' : EuclideanSpace ℝ (Fin m)) :
    (∫ ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n),
      ⟪adBasis (fun i ↦ rffStateBasis (ω i)) x u,
        adBasis (fun i ↦ rffStateBasis (ω i)) x' u'⟫_ℝ ∂P) =
      adKernel (fun i v ↦ ∫ ϑ, Real.cos ⟪ϑ, v⟫_ℝ ∂μ i) (x, u) (x', u') := by
  let κ : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i v ↦ ∫ ϑ, Real.cos ⟪ϑ, v⟫_ℝ ∂μ i
  have hchar : ∀ i v, charFun (μ i) v = (κ i v : ℂ) :=
    fun i v ↦ charFun_eq_ofReal_integral_cos_of_map_neg (μ i) (hsym i) v
  simp_rw [inner_adBasis_eq]
  have hint_outer : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
      Integrable (fun ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n) ↦
        ∑ j : Fin (m + 1),
          (augControl u).ofLp i * ⟪rffStateBasis (ω i) x, rffStateBasis (ω j) x'⟫_ℝ *
            (augControl u').ofLp j) P := by
    intro i _
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    exact ((integrable_inner_rffStateBasis μ hlaw i j x x').const_mul _).mul_const _
  rw [integral_finsetSum Finset.univ hint_outer, adKernel_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hint_inner : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))),
      Integrable (fun ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n) ↦
        (augControl u).ofLp i * ⟪rffStateBasis (ω i) x, rffStateBasis (ω j) x'⟫_ℝ *
          (augControl u').ofLp j) P :=
    fun j _ ↦ ((integrable_inner_rffStateBasis μ hlaw i j x x').const_mul _).mul_const _
  rw [integral_finsetSum Finset.univ hint_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const, integral_const_mul]
  congr 2
  by_cases hij : i = j
  · subst hij
    have hdiag := ProbabilityTheory.integral_inner_randomFourierFeature_eq hK
      (fun r ↦ hlaw i r) (hchar i) x x'
    rw [adKernelMatrix_apply_diag]
    simpa only [rffStateBasis_def] using hdiag
  · have hind_r : ∀ r : Fin K,
        IndepFun (fun ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n) ↦ ω i r)
          (fun ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n) ↦ ω j r) P :=
      fun r ↦ (hindep.indepFun hij).comp (measurable_pi_apply r) (measurable_pi_apply r)
    have hoff := ProbabilityTheory.integral_inner_randomFourierFeature_indep_eq hK
      hind_r (fun r ↦ hlaw i r) (fun r ↦ hlaw j r) (hchar i) (hchar j) x x'
    rw [adKernelMatrix_apply_offDiag κ x x' hij]
    simpa only [rffStateBasis_def] using hoff

/-- Unbiasedness of the AD random Fourier feature inner product under the canonical product
measure across blocks and frequencies. -/
theorem integral_inner_adBasis_rff_pi_eq {n m K : ℕ} (hK : 0 < K)
    (μ : Fin (m + 1) → Measure (EuclideanSpace ℝ (Fin n)))
    [∀ i, IsProbabilityMeasure (μ i)]
    (hsym : ∀ i, Measure.map Neg.neg (μ i) = μ i)
    (x x' : EuclideanSpace ℝ (Fin n)) (u u' : EuclideanSpace ℝ (Fin m)) :
    (∫ ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n),
      ⟪adBasis (fun i ↦ rffStateBasis (ω i)) x u,
        adBasis (fun i ↦ rffStateBasis (ω i)) x' u'⟫_ℝ
      ∂(Measure.pi fun i : Fin (m + 1) ↦ Measure.pi fun _ : Fin K ↦ μ i)) =
      adKernel (fun i v ↦ ∫ ϑ, Real.cos ⟪ϑ, v⟫_ℝ ∂μ i) (x, u) (x', u') := by
  let P : Measure (Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n)) :=
    Measure.pi fun i : Fin (m + 1) ↦ Measure.pi fun _ : Fin K ↦ μ i
  have hP : IsProbabilityMeasure P := inferInstance
  have hindep : iIndepFun
      (fun i (ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n)) ↦ ω i) P :=
    iIndepFun_pi
      (X := fun _ : Fin (m + 1) ↦ (id : (Fin K → EuclideanSpace ℝ (Fin n)) → _))
      fun _ ↦ aemeasurable_id
  have hlaw : ∀ i j,
      HasLaw (fun ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n) ↦ ω i j) (μ i) P := by
    intro i j
    have hm : Measurable (fun ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n) ↦ ω i j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    refine ⟨hm.aemeasurable, ?_⟩
    have hmp := (measurePreserving_eval (fun _ : Fin K ↦ μ i) j).comp
      (measurePreserving_eval (fun i' : Fin (m + 1) ↦ Measure.pi fun _ : Fin K ↦ μ i') i)
    exact hmp.map_eq
  exact integral_inner_adBasis_rff_eq hK μ hsym hindep hlaw x x' u u'

/-- Bochner-spectral version of AD RFF unbiasedness: for continuous normalized shift-invariant
positive-semidefinite kernels `κ i` on `ℝ^n`, sampling i.i.d. frequencies across blocks from
their Bochner spectral measures `bochnerSpectralMeasure` makes `⟪adBasis ..., adBasis ...⟫_ℝ` an
unbiased estimator of `adKernel κ (x, u) (x', u')`. -/
theorem integral_inner_adBasis_rff_bochner_eq {n m K : ℕ} (hK : 0 < K)
    (κ : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hcont : ∀ i, Continuous (κ i))
    (hpsd : ∀ i, Matrix.PosSemidef (fun a b ↦ κ i (a - b)))
    (h0 : ∀ i, κ i 0 = 1)
    (x x' : EuclideanSpace ℝ (Fin n)) (u u' : EuclideanSpace ℝ (Fin m)) :
    let μ : Fin (m + 1) → Measure (EuclideanSpace ℝ (Fin n)) := fun i ↦
      MeasureTheory.bochnerSpectralMeasure (hcont i) (hpsd i).isPositiveDefiniteSub_ofReal (h0 i)
    (∫ ω : Fin (m + 1) → Fin K → EuclideanSpace ℝ (Fin n),
      ⟪adBasis (fun i ↦ rffStateBasis (ω i)) x u,
        adBasis (fun i ↦ rffStateBasis (ω i)) x' u'⟫_ℝ
      ∂(Measure.pi fun i : Fin (m + 1) ↦ Measure.pi fun _ : Fin K ↦ μ i)) =
      adKernel κ (x, u) (x', u') := by
  intro μ
  have hsym : ∀ i, Measure.map Neg.neg (μ i) = μ i := by
    intro i
    refine Measure.ext_of_charFun ?_
    ext v
    rw [charFun_apply, integral_map continuous_neg.aemeasurable (by fun_prop)]
    have hneg :
        (∫ ϑ : EuclideanSpace ℝ (Fin n), Complex.exp ((⟪-ϑ, v⟫_ℝ : ℂ) * Complex.I) ∂μ i) =
        ∫ ϑ : EuclideanSpace ℝ (Fin n), Complex.exp ((⟪ϑ, -v⟫_ℝ : ℂ) * Complex.I) ∂μ i := by
      refine integral_congr_ae (ae_of_all (μ i) fun ϑ ↦ ?_)
      dsimp only
      rw [inner_neg_left, inner_neg_right]
    rw [hneg, ← charFun_apply]
    simp only [μ, MeasureTheory.charFun_bochnerSpectralMeasure]
    rw [(hpsd i).sub_neg_eq v]
  rw [integral_inner_adBasis_rff_pi_eq hK μ hsym x x' u u']
  congr 1
  ext i v
  exact MeasureTheory.integral_cos_bochnerSpectralMeasure (hcont i)
    (hpsd i).isPositiveDefiniteSub_ofReal (h0 i) v

end CompoundRFFUnbiasedness

/-! ### 4. Pointwise Kernel Approximation Bounds and Counterexamples -/

section PointwiseApproximationBounds

private lemma rffStateBasis_zero_freq_inner {n : ℕ}
    (a b : EuclideanSpace ℝ (Fin n)) :
    ⟪rffStateBasis (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin n))) a,
      rffStateBasis (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin n))) b⟫_ℝ = 1 := by
  rw [rffStateBasis_def, rffStateBasis_def, ProbabilityTheory.inner_randomFourierFeature_eq]
  simp

private lemma posSemidef_cos_coord_zero :
    Matrix.PosSemidef
      (fun a b : EuclideanSpace ℝ (Fin 1) ↦ Real.cos ((a - b).ofLp 0)) := by
  let ω₀ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
  have heq : (fun a b : EuclideanSpace ℝ (Fin 1) ↦ Real.cos ((a - b).ofLp 0)) =
      fun a b : EuclideanSpace ℝ (Fin 1) ↦
        ⟪ProbabilityTheory.randomFourierFeature ω₀ a,
          ProbabilityTheory.randomFourierFeature ω₀ b⟫_ℝ := by
    ext a b
    rw [ProbabilityTheory.inner_randomFourierFeature_self_eq]
    simp [ω₀, PiLp.inner_apply]
  rw [heq]
  exact ProbabilityTheory.posSemidef_inner_randomFourierFeature ω₀

private lemma cos_coord_zero_adKernelMatrix_error_le (i j : Fin 2)
    (a b : EuclideanSpace ℝ (Fin 1)) :
    |adKernelMatrix (fun _ : Fin 2 ↦ fun v : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (v.ofLp 0))
        a b i j -
      ⟪rffStateBasis (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1))) a,
        rffStateBasis (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1))) b⟫_ℝ| ≤ 2 := by
  rw [rffStateBasis_zero_freq_inner]
  by_cases hij : i = j
  · subst hij
    rw [adKernelMatrix_apply_diag]
    calc |Real.cos ((a - b).ofLp 0) - 1|
        ≤ |Real.cos ((a - b).ofLp 0)| + |(1 : ℝ)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (by norm_num)
      _ = 2 := by norm_num
  · rw [adKernelMatrix_apply_offDiag _ a b hij]
    calc |Real.cos (a.ofLp 0) * Real.cos (b.ofLp 0) - 1|
        ≤ |Real.cos (a.ofLp 0) * Real.cos (b.ofLp 0)| + |(1 : ℝ)| := abs_sub _ _
      _ = |Real.cos (a.ofLp 0)| * |Real.cos (b.ofLp 0)| + 1 := by rw [abs_mul, abs_one]
      _ ≤ 1 * 1 + 1 := add_le_add
          (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one)
          le_rfl
      _ = 2 := by norm_num

/-- Counterexample refuting the unadjusted compound kernel approximation bound when
`⟪u, u'⟫_ℝ + 1 ≤ 0`: for normalized shift-invariant reproducing kernels on `ℝ¹` with uniform
RFF error `≤ 2`, taking `u = [1]` and `u' = [-2]` gives `⟪u, u'⟫_ℝ + 1 = -1 ≤ 0`, so
`ε * (⟪u, u'⟫_ℝ + 1) = -2`, whereas both the ADP error (`2`) and AD error (`4`) strictly exceed
`-2`. -/
theorem erratum_prop_kernelapprox_negative_dot_counterexample :
    ∃ (κ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (ω : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1))
      (x x' : EuclideanSpace ℝ (Fin 1))
      (u u' : EuclideanSpace ℝ (Fin 1)) (ε : ℝ),
      (∀ i, Matrix.PosSemidef (fun a b ↦ κ i (a - b))) ∧
      (∀ i, κ i 0 = 1) ∧
      (∀ i v, |κ i v| ≤ 1) ∧
      (∀ i a b, |κ i (a - b) - ⟪rffStateBasis (ω i) a, rffStateBasis (ω i) b⟫_ℝ| ≤ ε) ∧
      (∀ i j a b, |adKernelMatrix κ a b i j -
        ⟪rffStateBasis (ω i) a, rffStateBasis (ω j) b⟫_ℝ| ≤ ε) ∧
      ⟪u, u'⟫_ℝ + 1 ≤ 0 ∧
      ε * (⟪u, u'⟫_ℝ + 1) <
        |adpKernel (fun i a b ↦ κ i (a - b)) (x, u) (x', u') -
          ⟪adpBasis (fun i ↦ rffStateBasis (ω i)) x u,
            adpBasis (fun i ↦ rffStateBasis (ω i)) x' u'⟫_ℝ| ∧
      ε * (⟪u, u'⟫_ℝ + 1) <
        |adKernel κ (x, u) (x', u') -
          ⟪adBasis (fun i ↦ rffStateBasis (ω i)) x u,
            adBasis (fun i ↦ rffStateBasis (ω i)) x' u'⟫_ℝ| := by
  let κ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ v ↦ Real.cos (v.ofLp 0)
  let ω : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let x : EuclideanSpace ℝ (Fin 1) := 0
  let x' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![Real.pi]
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let u' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-2]
  have hlast : ∀ v : EuclideanSpace ℝ (Fin 1), (augControl v).ofLp 1 = 1 :=
    fun v ↦ augControl_last v
  have hdot_val : ⟪u, u'⟫_ℝ = -2 := by
    simp [u, u', PiLp.inner_apply]
  refine ⟨κ, ω, x, x', u, u', 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    exact posSemidef_cos_coord_zero
  · intro _
    simp [κ]
  · intro _ v
    exact Real.abs_cos_le_one _
  · intro i a b
    have hdiag := cos_coord_zero_adKernelMatrix_error_le i i a b
    rwa [adKernelMatrix_apply_diag] at hdiag
  · intro i j a b
    exact cos_coord_zero_adKernelMatrix_error_le i j a b
  · rw [hdot_val]
    norm_num
  · have hdot : 2 * (⟪u, u'⟫_ℝ + 1) = -2 := by
      rw [hdot_val]
      norm_num
    have hadp : adpKernel (fun i a b ↦ κ i (a - b)) (x, u) (x', u') = 1 := by
      simp [adpKernel_apply, κ, x, x', u, u']
      norm_num
    have hrf : ⟪adpBasis (fun i ↦ rffStateBasis (ω i)) x u,
        adpBasis (fun i ↦ rffStateBasis (ω i)) x' u'⟫_ℝ = -1 := by
      rw [inner_adpBasis_eq]
      have h0 : ⟪rffStateBasis (ω 0) x, rffStateBasis (ω 0) x'⟫_ℝ = 1 :=
        rffStateBasis_zero_freq_inner x x'
      have h1 : ⟪rffStateBasis (ω 1) x, rffStateBasis (ω 1) x'⟫_ℝ = 1 :=
        rffStateBasis_zero_freq_inner x x'
      simp [Fin.sum_univ_castSucc, hlast, h0, h1, u, u']
      norm_num
    rw [hdot, hadp, hrf]
    norm_num
  · have hdot : 2 * (⟪u, u'⟫_ℝ + 1) = -2 := by
      rw [hdot_val]
      norm_num
    have hsum_two : ∀ f : Fin (1 + 1) → Fin (1 + 1) → ℝ,
        (∑ i : Fin (1 + 1), ∑ j : Fin (1 + 1), f i j) =
          f 0 0 + f 0 1 + (f 1 0 + f 1 1) := fun f ↦ by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hu0 : (augControl u).ofLp 0 = 1 := by simpa [u] using augControl_castSucc u 0
    have hu1 : (augControl u).ofLp 1 = 1 := augControl_last u
    have hu'0 : (augControl u').ofLp 0 = -2 := by simpa [u'] using augControl_castSucc u' 0
    have hu'1 : (augControl u').ofLp 1 = 1 := augControl_last u'
    have had : adKernel κ (x, u) (x', u') = 2 := by
      have h00 : adKernelMatrix κ x x' 0 0 = -1 := by
        rw [adKernelMatrix_apply_diag]; simp [κ, x, x']
      have h11 : adKernelMatrix κ x x' 1 1 = -1 := by
        rw [adKernelMatrix_apply_diag]; simp [κ, x, x']
      have h01 : adKernelMatrix κ x x' 0 1 = -1 := by
        rw [adKernelMatrix_apply_offDiag κ x x' (by decide)]; simp [κ, x, x']
      have h10 : adKernelMatrix κ x x' 1 0 = -1 := by
        rw [adKernelMatrix_apply_offDiag κ x x' (by decide)]; simp [κ, x, x']
      rw [adKernel_apply, hsum_two]
      rw [h00, h01, h10, h11, hu0, hu1, hu'0, hu'1]
      norm_num
    have hconst : ∀ a b : Fin 2,
        ⟪rffStateBasis (ω a) x, rffStateBasis (ω b) x'⟫_ℝ = 1 := fun _ _ ↦
      rffStateBasis_zero_freq_inner x x'
    have hrf : ⟪adBasis (fun i ↦ rffStateBasis (ω i)) x u,
        adBasis (fun i ↦ rffStateBasis (ω i)) x' u'⟫_ℝ = -2 := by
      rw [inner_adBasis_eq, hsum_two]
      simp_rw [hconst]
      rw [hu0, hu1, hu'0, hu'1]
      norm_num
    rw [hdot, had, hrf]
    norm_num

/-- Counterexample refuting the unadjusted AD kernel approximation bound when `u = u'` has
strictly positive coordinates: for `m = 1`, `u = u' = [1]`, and normalized shift-invariant kernels
on `ℝ¹` with uniform RFF error `≤ 2`, we have `ε * (⟪u, u'⟫_ℝ + 1) = 4`, whereas the AD
approximation error is `|-4 - 4| = 8 > 4`. -/
theorem erratum_prop_kernelapprox_ad_missing_factor_counterexample :
    ∃ (κ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (ω : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1))
      (x x' : EuclideanSpace ℝ (Fin 1))
      (u u' : EuclideanSpace ℝ (Fin 1)) (ε : ℝ),
      (∀ i, Matrix.PosSemidef (fun a b ↦ κ i (a - b))) ∧
      (∀ i, κ i 0 = 1) ∧
      (∀ i v, |κ i v| ≤ 1) ∧
      (∀ i a b, |κ i (a - b) - ⟪rffStateBasis (ω i) a, rffStateBasis (ω i) b⟫_ℝ| ≤ ε) ∧
      (∀ i j a b, |adKernelMatrix κ a b i j -
        ⟪rffStateBasis (ω i) a, rffStateBasis (ω j) b⟫_ℝ| ≤ ε) ∧
      u = u' ∧ (∀ j, 0 < u.ofLp j) ∧
      |adKernel κ (x, u) (x', u') -
        ⟪adBasis (fun i ↦ rffStateBasis (ω i)) x u,
          adBasis (fun i ↦ rffStateBasis (ω i)) x' u'⟫_ℝ| = 8 ∧
      ε * (⟪u, u'⟫_ℝ + 1) = 4 ∧
      ε * (⟪u, u'⟫_ℝ + 1) <
        |adKernel κ (x, u) (x', u') -
          ⟪adBasis (fun i ↦ rffStateBasis (ω i)) x u,
            adBasis (fun i ↦ rffStateBasis (ω i)) x' u'⟫_ℝ| := by
  let κ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ v ↦ Real.cos (v.ofLp 0)
  let ω : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let x : EuclideanSpace ℝ (Fin 1) := 0
  let x' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![Real.pi]
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  refine ⟨κ, ω, x, x', u, u, 2, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · intro _
    exact posSemidef_cos_coord_zero
  · intro _
    simp [κ]
  · intro _ v
    exact Real.abs_cos_le_one _
  · intro i a b
    have hdiag := cos_coord_zero_adKernelMatrix_error_le i i a b
    rwa [adKernelMatrix_apply_diag] at hdiag
  · intro i j a b
    exact cos_coord_zero_adKernelMatrix_error_le i j a b
  · intro j
    fin_cases j
    simp [u]
  · have hsum_two : ∀ f : Fin (1 + 1) → Fin (1 + 1) → ℝ,
        (∑ i : Fin (1 + 1), ∑ j : Fin (1 + 1), f i j) =
          f 0 0 + f 0 1 + (f 1 0 + f 1 1) := fun f ↦ by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hm00 : adKernelMatrix κ x x' 0 0 = -1 := by
      rw [adKernelMatrix_apply_diag]; simp [κ, x, x']
    have hm11 : adKernelMatrix κ x x' 1 1 = -1 := by
      rw [adKernelMatrix_apply_diag]; simp [κ, x, x']
    have hm01 : adKernelMatrix κ x x' 0 1 = -1 := by
      rw [adKernelMatrix_apply_offDiag κ x x' (by decide)]; simp [κ, x, x']
    have hm10 : adKernelMatrix κ x x' 1 0 = -1 := by
      rw [adKernelMatrix_apply_offDiag κ x x' (by decide)]; simp [κ, x, x']
    have hu0 : (augControl u).ofLp 0 = 1 := by simpa [u] using augControl_castSucc u 0
    have hu1 : (augControl u).ofLp 1 = 1 := augControl_last u
    have had : adKernel κ (x, u) (x', u) = -4 := by
      rw [adKernel_apply, hsum_two, hm00, hm01, hm10, hm11, hu0, hu1]
      norm_num
    have hconst : ∀ a b : Fin 2,
        ⟪rffStateBasis (ω a) x, rffStateBasis (ω b) x'⟫_ℝ = 1 := fun _ _ ↦
      rffStateBasis_zero_freq_inner x x'
    have hrf : ⟪adBasis (fun i ↦ rffStateBasis (ω i)) x u,
        adBasis (fun i ↦ rffStateBasis (ω i)) x' u⟫_ℝ = 4 := by
      rw [inner_adBasis_eq, hsum_two]
      simp_rw [hconst]
      rw [hu0, hu1]
      norm_num
    have herr : |adKernel κ (x, u) (x', u) -
        ⟪adBasis (fun i ↦ rffStateBasis (ω i)) x u,
          adBasis (fun i ↦ rffStateBasis (ω i)) x' u⟫_ℝ| = 8 := by
      rw [had, hrf]
      norm_num
    have hu_sq : ‖u‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [u]
    have hbound : 2 * (⟪u, u⟫_ℝ + 1) = 4 := by
      rw [real_inner_self_eq_norm_sq, hu_sq]
      norm_num
    refine ⟨herr, hbound, ?_⟩
    linarith

/-- Counterexample refuting the unadjusted compound AD kernel approximation bound even for
small `0 < ε < 1 / 2`, globally on `ℝ¹`, with `u = u' = [1]`, strictly positive coordinates, and
genuine `rffStateBasis` features: taking `κ _ v = 7 / 8 + (1 / 8) * cos (v 0)`, `ω = 0`, and
`ε = 7 / 16`, we have `0 < ε < 1 / 2` and globally `|adKernelMatrix κ a b i j - 1| ≤ ε` for all
`i, j, a, b`, yet at `x = 0`, `x' = [π]`, and `u = u' = [1]`, `adKernel κ (x, u) (x', u') = 3` and
`⟪adBasis rff x u, adBasis rff x' u'⟫_ℝ = 4`, so `|3 - 4| = 1 > 7 / 8 = ε * (⟪u, u'⟫_ℝ + 1)`. -/
theorem erratum_prop_kernelapprox_small_eps_counterexample :
    ∃ (κ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (ω : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1))
      (x x' : EuclideanSpace ℝ (Fin 1))
      (u u' : EuclideanSpace ℝ (Fin 1)) (ε : ℝ),
      0 < ε ∧ ε < 1 / 2 ∧
      (∀ i, Matrix.PosSemidef (fun a b ↦ κ i (a - b))) ∧
      (∀ i, κ i 0 = 1) ∧
      (∀ i v, |κ i v| ≤ 1) ∧
      (∀ i a b, |κ i (a - b) - ⟪rffStateBasis (ω i) a, rffStateBasis (ω i) b⟫_ℝ| ≤ ε) ∧
      (∀ i j a b, |adKernelMatrix κ a b i j -
        ⟪rffStateBasis (ω i) a, rffStateBasis (ω j) b⟫_ℝ| ≤ ε) ∧
      u = u' ∧ (∀ j, 0 < u.ofLp j) ∧
      |adKernel κ (x, u) (x', u') -
        ⟪adBasis (fun i ↦ rffStateBasis (ω i)) x u,
          adBasis (fun i ↦ rffStateBasis (ω i)) x' u'⟫_ℝ| = 1 ∧
      ε * (⟪u, u'⟫_ℝ + 1) = 7 / 8 ∧
      ε * (⟪u, u'⟫_ℝ + 1) <
        |adKernel κ (x, u) (x', u') -
          ⟪adBasis (fun i ↦ rffStateBasis (ω i)) x u,
            adBasis (fun i ↦ rffStateBasis (ω i)) x' u'⟫_ℝ| := by
  let κ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ v ↦ (7 / 8 : ℝ) + (1 / 8 : ℝ) * Real.cos (v.ofLp 0)
  let ω : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let x : EuclideanSpace ℝ (Fin 1) := 0
  let x' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![Real.pi]
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hκ_bounds : ∀ i v, (3 / 4 : ℝ) ≤ κ i v ∧ κ i v ≤ 1 := fun _ v ↦ by
    have hcos := Real.cos_le_one (v.ofLp 0)
    have hneg := Real.neg_one_le_cos (v.ofLp 0)
    dsimp only [κ]
    constructor <;> linarith
  have hmat_err : ∀ i j a b,
      |adKernelMatrix κ a b i j -
        ⟪rffStateBasis (ω i) a, rffStateBasis (ω j) b⟫_ℝ| ≤ 7 / 16 := by
    intro i j a b
    rw [rffStateBasis_zero_freq_inner]
    by_cases hij : i = j
    · subst hij
      rw [adKernelMatrix_apply_diag]
      have hb := hκ_bounds i (a - b)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [adKernelMatrix_apply_offDiag _ a b hij]
      have ha := hκ_bounds i a
      have hb := hκ_bounds j b
      have hprod_lo : (9 / 16 : ℝ) ≤ κ i a * κ j b := by nlinarith
      have hprod_hi : κ i a * κ j b ≤ 1 := by nlinarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨κ, ω, x, x', u, u, 7 / 16, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · intro i
    have hpsd_one : Matrix.PosSemidef (fun _ _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) :=
      TauCeti.posSemidef_const_one
    have hpsd_sum : Matrix.PosSemidef
        ((7 / 8 : ℝ) • (fun _ _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) +
          (1 / 8 : ℝ) • (fun a b : EuclideanSpace ℝ (Fin 1) ↦ Real.cos ((a - b).ofLp 0))) :=
      (hpsd_one.smul (by norm_num)).add (posSemidef_cos_coord_zero.smul (by norm_num))
    have heq : (fun a b : EuclideanSpace ℝ (Fin 1) ↦ κ i (a - b)) =
        (7 / 8 : ℝ) • (fun _ _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) +
          (1 / 8 : ℝ) • (fun a b : EuclideanSpace ℝ (Fin 1) ↦ Real.cos ((a - b).ofLp 0)) := by
      ext a b
      dsimp only [κ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact hpsd_sum
  · intro _
    simp [κ]
    norm_num
  · intro i v
    exact abs_le.mpr ⟨by linarith [(hκ_bounds i v).1], (hκ_bounds i v).2⟩
  · intro i a b
    have hdiag := hmat_err i i a b
    rwa [adKernelMatrix_apply_diag] at hdiag
  · exact hmat_err
  · intro j
    fin_cases j
    simp [u]
  · have hsum_two : ∀ f : Fin (1 + 1) → Fin (1 + 1) → ℝ,
        (∑ i : Fin (1 + 1), ∑ j : Fin (1 + 1), f i j) =
          f 0 0 + f 0 1 + (f 1 0 + f 1 1) := fun f ↦ by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hm00 : adKernelMatrix κ x x' 0 0 = 3 / 4 := by
      rw [adKernelMatrix_apply_diag]; simp [κ, x, x']; norm_num
    have hm11 : adKernelMatrix κ x x' 1 1 = 3 / 4 := by
      rw [adKernelMatrix_apply_diag]; simp [κ, x, x']; norm_num
    have hm01 : adKernelMatrix κ x x' 0 1 = 3 / 4 := by
      rw [adKernelMatrix_apply_offDiag κ x x' (by decide)]; simp [κ, x, x']; norm_num
    have hm10 : adKernelMatrix κ x x' 1 0 = 3 / 4 := by
      rw [adKernelMatrix_apply_offDiag κ x x' (by decide)]; simp [κ, x, x']; norm_num
    have hu0 : (augControl u).ofLp 0 = 1 := by simpa [u] using augControl_castSucc u 0
    have hu1 : (augControl u).ofLp 1 = 1 := augControl_last u
    have had : adKernel κ (x, u) (x', u) = 3 := by
      rw [adKernel_apply, hsum_two, hm00, hm01, hm10, hm11, hu0, hu1]
      norm_num
    have hconst : ∀ a b : Fin 2,
        ⟪rffStateBasis (ω a) x, rffStateBasis (ω b) x'⟫_ℝ = 1 := fun _ _ ↦
      rffStateBasis_zero_freq_inner x x'
    have hrf : ⟪adBasis (fun i ↦ rffStateBasis (ω i)) x u,
        adBasis (fun i ↦ rffStateBasis (ω i)) x' u⟫_ℝ = 4 := by
      rw [inner_adBasis_eq, hsum_two]
      simp_rw [hconst]
      rw [hu0, hu1]
      norm_num
    have herr : |adKernel κ (x, u) (x', u) -
        ⟪adBasis (fun i ↦ rffStateBasis (ω i)) x u,
          adBasis (fun i ↦ rffStateBasis (ω i)) x' u⟫_ℝ| = 1 := by
      rw [had, hrf]
      norm_num
    have hu_sq : ‖u‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [u]
    have hbound : (7 / 16 : ℝ) * (⟪u, u⟫_ℝ + 1) = 7 / 8 := by
      rw [real_inner_self_eq_norm_sq, hu_sq]
      norm_num
    refine ⟨herr, hbound, ?_⟩
    linarith

/-- Counterexample showing that diagonal-only feature accuracy
(`|κ i (a - b) - ⟪ψ i a, ψ i b⟫| ≤ ε`) is insufficient to bound AD kernel approximation for
non-zero control inputs even with `(m + 1)` scaling: at `m = 1` and `ε = 0`, rotating block `1`'s
feature map by `(x ↦ [cos x, -sin x])` preserves exact diagonal inner products
`⟪ψ i a, ψ i b⟫ = cos (a - b)` for every `i, a, b`, yet at `x = 0` and `u = [1]` gives AD error
`|4 - 2| = 2 > 0`. -/
theorem erratum_prop_kernelapprox_diagonal_only_counterexample :
    ∃ (κ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (ψ : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 1)) (u : EuclideanSpace ℝ (Fin 1)),
      (∀ i, Matrix.PosSemidef (fun a b ↦ κ i (a - b))) ∧
      (∀ i, κ i 0 = 1) ∧
      (∀ i v, |κ i v| ≤ 1) ∧
      (∀ i a b, |κ i (a - b) - ⟪ψ i a, ψ i b⟫_ℝ| ≤ 0) ∧
      0 * (2 : ℝ) * (‖u‖ ^ 2 + 1) <
        |adKernel κ (x, u) (x, u) - ⟪adBasis ψ x u, adBasis ψ x u⟫_ℝ| := by
  let ψ₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ WithLp.toLp 2 ![Real.sin (v.ofLp 0), Real.cos (v.ofLp 0)]
  let ψ₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ WithLp.toLp 2 ![Real.cos (v.ofLp 0), -Real.sin (v.ofLp 0)]
  let κ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ v ↦ Real.cos (v.ofLp 0)
  let ψ : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ if i = 0 then ψ₀ else ψ₁
  let x : EuclideanSpace ℝ (Fin 1) := 0
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  refine ⟨κ, ψ, x, u, fun _ ↦ posSemidef_cos_coord_zero, fun _ ↦ by simp [κ],
    fun _ v ↦ Real.abs_cos_le_one _, fun i a b ↦ ?_, ?_⟩
  · fin_cases i
    · have hid : ⟪ψ 0 a, ψ 0 b⟫_ℝ = Real.cos ((a - b).ofLp 0) := by
        simp only [ψ, ψ₀, Fin.isValue, ↓reduceIte, PiLp.inner_apply, RCLike.inner_apply,
          conj_trivial, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          PiLp.sub_apply, Real.cos_sub]
        ring
      simp [κ, hid]
    · have hid : ⟪ψ 1 a, ψ 1 b⟫_ℝ = Real.cos ((a - b).ofLp 0) := by
        simp only [ψ, ψ₁, Fin.isValue, one_ne_zero, ↓reduceIte, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, PiLp.sub_apply, Real.cos_sub]
        ring
      simp [κ, hid]
  · have hsum_two : ∀ f : Fin (1 + 1) → Fin (1 + 1) → ℝ,
        (∑ i : Fin (1 + 1), ∑ j : Fin (1 + 1), f i j) =
          f 0 0 + f 0 1 + (f 1 0 + f 1 1) := fun f ↦ by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hu0 : (augControl u).ofLp 0 = 1 := by simpa [u] using augControl_castSucc u 0
    have hu1 : (augControl u).ofLp 1 = 1 := augControl_last u
    have hm00 : adKernelMatrix κ x x 0 0 = 1 := by
      rw [adKernelMatrix_apply_diag]; simp [κ, x]
    have hm11 : adKernelMatrix κ x x 1 1 = 1 := by
      rw [adKernelMatrix_apply_diag]; simp [κ, x]
    have hm01 : adKernelMatrix κ x x 0 1 = 1 := by
      rw [adKernelMatrix_apply_offDiag κ x x (by decide)]; simp [κ, x]
    have hm10 : adKernelMatrix κ x x 1 0 = 1 := by
      rw [adKernelMatrix_apply_offDiag κ x x (by decide)]; simp [κ, x]
    have had : adKernel κ (x, u) (x, u) = 4 := by
      rw [adKernel_apply, hsum_two, hm00, hm01, hm10, hm11, hu0, hu1]
      norm_num
    have h00 : ⟪ψ 0 x, ψ 0 x⟫_ℝ = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [ψ, ψ₀, x]
    have h11 : ⟪ψ 1 x, ψ 1 x⟫_ℝ = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [ψ, ψ₁, x]
    have h01 : ⟪ψ 0 x, ψ 1 x⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [ψ, ψ₀, ψ₁, x]
    have h10 : ⟪ψ 1 x, ψ 0 x⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [ψ, ψ₀, ψ₁, x]
    have hrf : ⟪adBasis ψ x u, adBasis ψ x u⟫_ℝ = 2 := by
      rw [inner_adBasis_eq, hsum_two, h00, h01, h10, h11, hu0, hu1]
      norm_num
    rw [had, hrf]
    norm_num

/-- Counterexample refuting the same-point diagonal-only feature hypothesis
(`|κ i (a - a) - ⟪rffStateBasis (ω i) a, rffStateBasis (ω i) a⟫_ℝ| ≤ ε`) for the trigonometric
random Fourier feature map `rffStateBasis` at `ε = 0`: taking `m = 1`, `n = 1`, `K = 1`,
`κ _ v = cos (v 0)`, `ω 0 0 = 0`, `ω 1 0 = [1]`, `x = 0`, `x' = [π]`, and `u = u' = [1]`,
every block has zero diagonal feature error `|1 - 1| = 0 ≤ 0`, yet both the ADP approximation error
(`|-2 - 0| = 2`) and the AD approximation error (`|-4 - 0| = 4`) strictly exceed
`0 * (⟪u, u'⟫_ℝ + 1) = 0`. -/
theorem erratum_prop_kernelapprox_diagonal_rff_counterexample :
    ∃ (κ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (ω : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1))
      (x x' : EuclideanSpace ℝ (Fin 1))
      (u u' : EuclideanSpace ℝ (Fin 1)),
      (∀ i, Matrix.PosSemidef (fun a b ↦ κ i (a - b))) ∧
      (∀ i, κ i 0 = 1) ∧
      (∀ i v, |κ i v| ≤ 1) ∧
      (∀ i a, |κ i (a - a) - ⟪rffStateBasis (ω i) a, rffStateBasis (ω i) a⟫_ℝ| ≤ 0) ∧
      u = u' ∧ (∀ j, 0 < u.ofLp j) ∧
      |adpKernel (fun i a b ↦ κ i (a - b)) (x, u) (x', u') -
        ⟪adpBasis (fun i ↦ rffStateBasis (ω i)) x u,
          adpBasis (fun i ↦ rffStateBasis (ω i)) x' u'⟫_ℝ| = 2 ∧
      |adKernel κ (x, u) (x', u') -
        ⟪adBasis (fun i ↦ rffStateBasis (ω i)) x u,
          adBasis (fun i ↦ rffStateBasis (ω i)) x' u'⟫_ℝ| = 4 ∧
      (0 : ℝ) * (⟪u, u'⟫_ℝ + 1) <
        |adpKernel (fun i a b ↦ κ i (a - b)) (x, u) (x', u') -
          ⟪adpBasis (fun i ↦ rffStateBasis (ω i)) x u,
            adpBasis (fun i ↦ rffStateBasis (ω i)) x' u'⟫_ℝ| ∧
      (0 : ℝ) * (⟪u, u'⟫_ℝ + 1) <
        |adKernel κ (x, u) (x', u') -
          ⟪adBasis (fun i ↦ rffStateBasis (ω i)) x u,
            adBasis (fun i ↦ rffStateBasis (ω i)) x' u'⟫_ℝ| := by
  let κ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ v ↦ Real.cos (v.ofLp 0)
  let ω : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1) :=
    fun i _ ↦ if i = 0 then 0 else WithLp.toLp 2 ![1]
  let x : EuclideanSpace ℝ (Fin 1) := 0
  let x' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![Real.pi]
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  refine ⟨κ, ω, x, x', u, u, fun _ ↦ posSemidef_cos_coord_zero, fun _ ↦ by simp [κ],
    fun _ v ↦ Real.abs_cos_le_one _, ?_, rfl, ?_, ?_⟩
  · intro i a
    rw [inner_rffStateBasis_eq_cos]
    simp [κ]
  · intro j
    fin_cases j
    simp [u]
  · have hu0 : (augControl u).ofLp 0 = 1 := by simpa [u] using augControl_castSucc u 0
    have hu1 : (augControl u).ofLp 1 = 1 := augControl_last u
    have h00 : ⟪rffStateBasis (ω 0) x, rffStateBasis (ω 0) x'⟫_ℝ = 1 :=
      rffStateBasis_zero_freq_inner x x'
    have h11 : ⟪rffStateBasis (ω 1) x, rffStateBasis (ω 1) x'⟫_ℝ = -1 := by
      rw [inner_rffStateBasis_eq_cos]
      simp [ω, x, x', PiLp.inner_apply]
    have h01 : ⟪rffStateBasis (ω 0) x, rffStateBasis (ω 1) x'⟫_ℝ = -1 := by
      rw [rffStateBasis_def, rffStateBasis_def, ProbabilityTheory.inner_randomFourierFeature_eq]
      simp [ω, x, x', PiLp.inner_apply]
    have h10 : ⟪rffStateBasis (ω 1) x, rffStateBasis (ω 0) x'⟫_ℝ = 1 := by
      rw [rffStateBasis_def, rffStateBasis_def, ProbabilityTheory.inner_randomFourierFeature_eq]
      simp [ω, x, x']
    have hadp : adpKernel (fun i a b ↦ κ i (a - b)) (x, u) (x', u) = -2 := by
      simp [adpKernel_apply, κ, x, x', u]
      norm_num
    have hadp_rf : ⟪adpBasis (fun i ↦ rffStateBasis (ω i)) x u,
        adpBasis (fun i ↦ rffStateBasis (ω i)) x' u⟫_ℝ = 0 := by
      rw [inner_adpBasis_eq, Fin.sum_univ_two, h00, h11, hu0, hu1]
      norm_num
    have hadp_err : |adpKernel (fun i a b ↦ κ i (a - b)) (x, u) (x', u) -
        ⟪adpBasis (fun i ↦ rffStateBasis (ω i)) x u,
          adpBasis (fun i ↦ rffStateBasis (ω i)) x' u⟫_ℝ| = 2 := by
      rw [hadp, hadp_rf]
      norm_num
    have had : adKernel κ (x, u) (x', u) = -4 := by
      rw [adKernel_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [adKernelMatrix_apply, hu0, hu1, κ, x, x']
      norm_num
    have had_rf : ⟪adBasis (fun i ↦ rffStateBasis (ω i)) x u,
        adBasis (fun i ↦ rffStateBasis (ω i)) x' u⟫_ℝ = 0 := by
      rw [inner_adBasis_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      rw [h00, h01, h10, h11, hu0, hu1]
      norm_num
    have had_err : |adKernel κ (x, u) (x', u) -
        ⟪adBasis (fun i ↦ rffStateBasis (ω i)) x u,
          adBasis (fun i ↦ rffStateBasis (ω i)) x' u⟫_ℝ| = 4 := by
      rw [had, had_rf]
      norm_num
    refine ⟨hadp_err, had_err, ?_, ?_⟩ <;> linarith

private lemma sum_abs_augControl_sq {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    (∑ i : Fin (m + 1), |(augControl u).ofLp i| ^ 2) = ‖u‖ ^ 2 + 1 := by
  simp_rw [sq_abs]
  rw [← norm_sq_augControl u, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma sum_abs_augControl_mul_le {m : ℕ} (u u' : EuclideanSpace ℝ (Fin m)) :
    (∑ i : Fin (m + 1), |(augControl u).ofLp i| * |(augControl u').ofLp i|) ≤
      Real.sqrt (‖u‖ ^ 2 + 1) * Real.sqrt (‖u'‖ ^ 2 + 1) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m + 1)))
    (fun i ↦ |(augControl u).ofLp i|) (fun i ↦ |(augControl u').ofLp i|)
  rw [sum_abs_augControl_sq u, sum_abs_augControl_sq u'] at hcs
  have hnonneg : 0 ≤ ∑ i : Fin (m + 1), |(augControl u).ofLp i| * |(augControl u').ofLp i| :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  calc (∑ i : Fin (m + 1), |(augControl u).ofLp i| * |(augControl u').ofLp i|)
      = Real.sqrt
          ((∑ i : Fin (m + 1), |(augControl u).ofLp i| * |(augControl u').ofLp i|) ^ 2) :=
        (Real.sqrt_sq hnonneg).symm
    _ ≤ Real.sqrt ((‖u‖ ^ 2 + 1) * (‖u'‖ ^ 2 + 1)) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (‖u‖ ^ 2 + 1) * Real.sqrt (‖u'‖ ^ 2 + 1) :=
        Real.sqrt_mul (by positivity) _

private lemma sum_abs_augControl_le {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    (∑ i : Fin (m + 1), |(augControl u).ofLp i|) ≤
      Real.sqrt (m + 1 : ℝ) * Real.sqrt (‖u‖ ^ 2 + 1) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m + 1)))
    (fun _ : Fin (m + 1) ↦ (1 : ℝ)) (fun i ↦ |(augControl u).ofLp i|)
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_mul, Nat.cast_add, Nat.cast_one] at hcs
  rw [sum_abs_augControl_sq u] at hcs
  have hnonneg : 0 ≤ ∑ i : Fin (m + 1), |(augControl u).ofLp i| :=
    Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  calc (∑ i : Fin (m + 1), |(augControl u).ofLp i|)
      = Real.sqrt ((∑ i : Fin (m + 1), |(augControl u).ofLp i|) ^ 2) :=
        (Real.sqrt_sq hnonneg).symm
    _ ≤ Real.sqrt ((m + 1 : ℝ) * (‖u‖ ^ 2 + 1)) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (m + 1 : ℝ) * Real.sqrt (‖u‖ ^ 2 + 1) :=
        Real.sqrt_mul (by positivity) _

/-- Repaired sharp pointwise approximation bound for the ADP kernel: if
`|k i x x' - ⟪ψ i x, ψ i x'⟫_ℝ| ≤ ε` for all `i`, then
`|adpKernel k (x, u) (x', u') - ⟪adpBasis ψ x u, adpBasis ψ x' u'⟫_ℝ| ≤`
`ε * √(‖u‖² + 1) * √(‖u'‖² + 1)`. -/
theorem adpKernel_sub_inner_adpBasis_le {X : Type*} {m D : ℕ}
    (k : Fin (m + 1) → X → X → ℝ)
    (ψ : Fin (m + 1) → X → EuclideanSpace ℝ (Fin D))
    (x x' : X) (u u' : EuclideanSpace ℝ (Fin m)) {ε : ℝ}
    (happrox : ∀ i, |k i x x' - ⟪ψ i x, ψ i x'⟫_ℝ| ≤ ε) :
    |adpKernel k (x, u) (x', u') - ⟪adpBasis ψ x u, adpBasis ψ x' u'⟫_ℝ| ≤
      ε * Real.sqrt (‖u‖ ^ 2 + 1) * Real.sqrt (‖u'‖ ^ 2 + 1) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (happrox 0)
  have hdiff : adpKernel k (x, u) (x', u') - ⟪adpBasis ψ x u, adpBasis ψ x' u'⟫_ℝ =
      ∑ i : Fin (m + 1),
        (augControl u).ofLp i * (k i x x' - ⟪ψ i x, ψ i x'⟫_ℝ) * (augControl u').ofLp i := by
    rw [adpKernel_def, inner_adpBasis_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hdiff]
  calc |∑ i : Fin (m + 1),
          (augControl u).ofLp i * (k i x x' - ⟪ψ i x, ψ i x'⟫_ℝ) * (augControl u').ofLp i|
      ≤ ∑ i : Fin (m + 1),
          |(augControl u).ofLp i * (k i x x' - ⟪ψ i x, ψ i x'⟫_ℝ) * (augControl u').ofLp i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (m + 1),
          |(augControl u).ofLp i| * |k i x x' - ⟪ψ i x, ψ i x'⟫_ℝ| * |(augControl u').ofLp i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_mul]
    _ ≤ ∑ i : Fin (m + 1), |(augControl u).ofLp i| * ε * |(augControl u').ofLp i| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (happrox i) (abs_nonneg _)) (abs_nonneg _)
    _ = ε * ∑ i : Fin (m + 1), |(augControl u).ofLp i| * |(augControl u').ofLp i| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ ≤ ε * (Real.sqrt (‖u‖ ^ 2 + 1) * Real.sqrt (‖u'‖ ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left (sum_abs_augControl_mul_le u u') hε
    _ = ε * Real.sqrt (‖u‖ ^ 2 + 1) * Real.sqrt (‖u'‖ ^ 2 + 1) := by ring

/-- Repaired sharp pointwise approximation bound for the AD kernel: if both diagonal
(`|κ i (x - x') - ⟪ψ i x, ψ i x'⟫_ℝ| ≤ ε`) and off-diagonal
(`|κ i x * κ j x' - ⟪ψ i x, ψ j x'⟫_ℝ| ≤ ε` for `i ≠ j`) feature-matrix errors are bounded by
`ε`, then `|adKernel κ (x, u) (x', u') - ⟪adBasis ψ x u, adBasis ψ x' u'⟫_ℝ| ≤`
`ε * (m + 1 : ℝ) * √(‖u‖² + 1) * √(‖u'‖² + 1)`. -/
theorem adKernel_sub_inner_adBasis_le {V : Type*} [Sub V] {m D : ℕ}
    (κ : Fin (m + 1) → V → ℝ)
    (ψ : Fin (m + 1) → V → EuclideanSpace ℝ (Fin D))
    (x x' : V) (u u' : EuclideanSpace ℝ (Fin m)) {ε : ℝ}
    (hdiag : ∀ i, |κ i (x - x') - ⟪ψ i x, ψ i x'⟫_ℝ| ≤ ε)
    (hoff : ∀ i j, i ≠ j → |κ i x * κ j x' - ⟪ψ i x, ψ j x'⟫_ℝ| ≤ ε) :
    |adKernel κ (x, u) (x', u') - ⟪adBasis ψ x u, adBasis ψ x' u'⟫_ℝ| ≤
      ε * (m + 1 : ℝ) * Real.sqrt (‖u‖ ^ 2 + 1) * Real.sqrt (‖u'‖ ^ 2 + 1) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hdiag 0)
  have hmat : ∀ i j, |adKernelMatrix κ x x' i j - ⟪ψ i x, ψ j x'⟫_ℝ| ≤ ε := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [adKernelMatrix_apply_diag]
      exact hdiag i
    · rw [adKernelMatrix_apply_offDiag κ x x' hij]
      exact hoff i j hij
  have hdiff : adKernel κ (x, u) (x', u') - ⟪adBasis ψ x u, adBasis ψ x' u'⟫_ℝ =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (augControl u).ofLp i * (adKernelMatrix κ x x' i j - ⟪ψ i x, ψ j x'⟫_ℝ) *
          (augControl u').ofLp j := by
    rw [adKernel_apply, inner_adBasis_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdiff]
  have hsum_le : |∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (augControl u).ofLp i * (adKernelMatrix κ x x' i j - ⟪ψ i x, ψ j x'⟫_ℝ) *
          (augControl u').ofLp j| ≤
      ε * (∑ i : Fin (m + 1), |(augControl u).ofLp i|) *
        (∑ j : Fin (m + 1), |(augControl u').ofLp j|) := by
    calc |∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            (augControl u).ofLp i * (adKernelMatrix κ x x' i j - ⟪ψ i x, ψ j x'⟫_ℝ) *
              (augControl u').ofLp j|
        ≤ ∑ i : Fin (m + 1), |∑ j : Fin (m + 1),
            (augControl u).ofLp i * (adKernelMatrix κ x x' i j - ⟪ψ i x, ψ j x'⟫_ℝ) *
              (augControl u').ofLp j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            |(augControl u).ofLp i * (adKernelMatrix κ x x' i j - ⟪ψ i x, ψ j x'⟫_ℝ) *
              (augControl u').ofLp j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            |(augControl u).ofLp i| * |adKernelMatrix κ x x' i j - ⟪ψ i x, ψ j x'⟫_ℝ| *
              |(augControl u').ofLp j| := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
      _ ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            |(augControl u).ofLp i| * ε * |(augControl u').ofLp j| := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hmat i j) (abs_nonneg _)) (abs_nonneg _)
      _ = ε * (∑ i : Fin (m + 1), |(augControl u).ofLp i|) *
            (∑ j : Fin (m + 1), |(augControl u').ofLp j|) := by
          symm
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  have hu := sum_abs_augControl_le u
  have hu' := sum_abs_augControl_le u'
  have hprod : (∑ i : Fin (m + 1), |(augControl u).ofLp i|) *
        (∑ j : Fin (m + 1), |(augControl u').ofLp j|) ≤
      (Real.sqrt (m + 1 : ℝ) * Real.sqrt (‖u‖ ^ 2 + 1)) *
        (Real.sqrt (m + 1 : ℝ) * Real.sqrt (‖u'‖ ^ 2 + 1)) :=
    mul_le_mul hu hu' (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
  calc |∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (augControl u).ofLp i * (adKernelMatrix κ x x' i j - ⟪ψ i x, ψ j x'⟫_ℝ) *
            (augControl u').ofLp j|
      ≤ ε * ((∑ i : Fin (m + 1), |(augControl u).ofLp i|) *
          (∑ j : Fin (m + 1), |(augControl u').ofLp j|)) := by
        simpa only [mul_assoc] using hsum_le
    _ ≤ ε * ((Real.sqrt (m + 1 : ℝ) * Real.sqrt (‖u‖ ^ 2 + 1)) *
          (Real.sqrt (m + 1 : ℝ) * Real.sqrt (‖u'‖ ^ 2 + 1))) :=
        mul_le_mul_of_nonneg_left hprod hε
    _ = ε * (Real.sqrt (m + 1 : ℝ) * Real.sqrt (m + 1 : ℝ)) *
          Real.sqrt (‖u‖ ^ 2 + 1) * Real.sqrt (‖u'‖ ^ 2 + 1) := by ring
    _ = ε * (m + 1 : ℝ) * Real.sqrt (‖u‖ ^ 2 + 1) * Real.sqrt (‖u'‖ ^ 2 + 1) := by
        rw [Real.mul_self_sqrt (by positivity)]

/-- Non-degenerate joint intended-domain inhabitation on `EuclideanSpace ℝ (Fin 2)` (`m = 1`,
`K = 2`, non-constant cosine kernel `κ`, `x ≠ x'`, `u ≠ u'`, `ε = 0`) simultaneously inhabiting
`posSemidef_adKernel`, `exists_rkhs_adKernel`, `integral_inner_adBasis_rff_pi_eq`,
`adpKernel_sub_inner_adpBasis_le`, and `adKernel_sub_inner_adBasis_le`. -/
theorem compoundKernels_joint_domain_inhabited :
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ WithLp.toLp 2 (Pi.single i (1 : ℝ))
    let κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i v ↦ Real.cos (v.ofLp i)
    let ω : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i _ ↦ e i
    let μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦ (1 / 2 : ℝ≥0∞) • Measure.dirac (e i) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e i)
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let x' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi, 1]
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let u' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let ψ : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) :=
      fun i ↦ rffStateBasis (ω i)
    x ≠ x' ∧
      u ≠ u' ∧
      κ 0 0 ≠ κ 0 x' ∧
      Matrix.PosSemidef (adKernel κ) ∧
      (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H)
        (_ : RKHS ℝ H (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) ℝ),
        ∀ s s', RKHS.kernel H s s' 1 = adKernel κ s s') ∧
      (∫ θ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2),
        ⟪adBasis (fun i ↦ rffStateBasis (θ i)) x u,
          adBasis (fun i ↦ rffStateBasis (θ i)) x' u'⟫_ℝ
        ∂(Measure.pi fun i : Fin 2 ↦ Measure.pi fun _ : Fin 2 ↦ μ i)) =
        adKernel κ (x, u) (x', u') ∧
      |adpKernel (fun i a b ↦ κ i (a - b)) (x, u) (x', u') -
        ⟪adpBasis ψ x u, adpBasis ψ x' u'⟫_ℝ| ≤
          (0 : ℝ) * Real.sqrt (‖u‖ ^ 2 + 1) * Real.sqrt (‖u'‖ ^ 2 + 1) ∧
      |adKernel κ (x, u) (x', u') - ⟪adBasis ψ x u, adBasis ψ x' u'⟫_ℝ| ≤
        (0 : ℝ) * (1 + 1 : ℝ) * Real.sqrt (‖u‖ ^ 2 + 1) * Real.sqrt (‖u'‖ ^ 2 + 1) := by
  intro e κ ω μ x x' u u' ψ
  have he_inner : ∀ (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)), ⟪e i, v⟫_ℝ = v.ofLp i := by
    intro i v
    rw [PiLp.inner_apply]
    fin_cases i <;> simp [e]
  have hrff_diag : ∀ (i : Fin 2) (a b : EuclideanSpace ℝ (Fin 2)),
      ⟪ψ i a, ψ i b⟫_ℝ = κ i (a - b) := by
    intro i a b
    rw [show ψ i = rffStateBasis (ω i) from rfl, inner_rffStateBasis_eq_cos]
    simp only [ω, he_inner, Fin.sum_univ_two, PiLp.sub_apply]
    ring_nf
    rfl
  have hκ_psd : ∀ i : Fin 2, Matrix.PosSemidef (fun a b ↦ κ i (a - b)) := by
    intro i
    have heq : (fun a b : EuclideanSpace ℝ (Fin 2) ↦ κ i (a - b)) =
        fun a b ↦ ⟪rffStateBasis (ω i) a, rffStateBasis (ω i) b⟫_ℝ := by
      ext a b
      exact (hrff_diag i a b).symm
    rw [heq]
    exact ProbabilityTheory.posSemidef_inner_randomFourierFeature (ω i)
  have hκ0 : ∀ i : Fin 2, κ i 0 = 1 := fun i ↦ by simp [κ]
  have hx_ne : x ≠ x' := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp only [x, x', PiLp.zero_apply, Matrix.cons_val_zero] at h0
    linarith [Real.pi_pos]
  have hu_ne : u ≠ u' := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    norm_num [u, u'] at h0
  have hκ_nonconst : κ 0 0 ≠ κ 0 x' := by
    simp [κ, x']
    norm_num
  have : ∀ i : Fin 2, IsProbabilityMeasure (μ i) := fun i ↦ by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact ENNReal.add_halves 1
  have hsym : ∀ i : Fin 2, Measure.map Neg.neg (μ i) = μ i := fun i ↦ by
    dsimp only [μ]
    rw [Measure.map_add _ _ measurable_neg,
      Measure.map_smul _ measurable_neg.aemeasurable,
      Measure.map_smul _ measurable_neg.aemeasurable,
      Measure.map_dirac' measurable_neg, Measure.map_dirac' measurable_neg, neg_neg, add_comm]
  have hcos_int : ∀ (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)),
      (∫ ϑ, Real.cos ⟪ϑ, v⟫_ℝ ∂(μ i)) = κ i v := by
    intro i v
    have hf_cont : Continuous (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ Real.cos ⟪ϑ, v⟫_ℝ) :=
      Real.continuous_cos.comp (continuous_id.inner continuous_const)
    have hfin1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (e i)) :=
      ⟨by simp⟩
    have hfin2 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (-e i)) :=
      ⟨by simp⟩
    have hint1 : Integrable (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ Real.cos ⟪ϑ, v⟫_ℝ)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (e i)) :=
      Integrable.of_bound hf_cont.aestronglyMeasurable 1
        (ae_of_all _ fun ϑ ↦ by simp [Real.abs_cos_le_one])
    have hint2 : Integrable (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ Real.cos ⟪ϑ, v⟫_ℝ)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (-e i)) :=
      Integrable.of_bound hf_cont.aestronglyMeasurable 1
        (ae_of_all _ fun ϑ ↦ by simp [Real.abs_cos_le_one])
    rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    · simp only [inner_neg_left, Real.cos_neg, he_inner, ENNReal.toReal_div, ENNReal.toReal_one,
        ENNReal.toReal_ofNat, smul_eq_mul, κ]
      ring
  have hpi := integral_inner_adBasis_rff_pi_eq (K := 2) (by norm_num) μ hsym x x' u u'
  have hpi' :
      (∫ θ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2),
        ⟪adBasis (fun i ↦ rffStateBasis (θ i)) x u,
          adBasis (fun i ↦ rffStateBasis (θ i)) x' u'⟫_ℝ
        ∂(Measure.pi fun i : Fin 2 ↦ Measure.pi fun _ : Fin 2 ↦ μ i)) =
        adKernel κ (x, u) (x', u') := by
    rw [hpi]
    congr 1
    ext i v
    exact hcos_int i v
  have hdiag : ∀ i : Fin 2, |κ i (x - x') - ⟪ψ i x, ψ i x'⟫_ℝ| ≤ 0 := fun i ↦ by
    rw [hrff_diag i x x', sub_self, abs_zero]
  have hoff : ∀ i j : Fin 2, i ≠ j → |κ i x * κ j x' - ⟪ψ i x, ψ j x'⟫_ℝ| ≤ 0 := by
    intro i j _
    have h0j : ⟪ψ i x, ψ j x'⟫_ℝ = κ j x' := by
      rw [show ψ i = rffStateBasis (ω i) from rfl, show ψ j = rffStateBasis (ω j) from rfl,
        rffStateBasis_def, rffStateBasis_def, ProbabilityTheory.inner_randomFourierFeature_eq]
      simp [ω, x, he_inner, κ]
    rw [hκ0 i, one_mul, h0j, sub_self, abs_zero]
  have had_le := adKernel_sub_inner_adBasis_le κ ψ x x' u u' hdiag hoff
  simp only [Nat.cast_one] at had_le
  refine ⟨hx_ne, hu_ne, hκ_nonconst, posSemidef_adKernel κ hκ_psd hκ0,
    exists_rkhs_adKernel κ hκ_psd hκ0, hpi',
    adpKernel_sub_inner_adpBasis_le (fun i a b ↦ κ i (a - b)) ψ x x' u u' hdiag,
    had_le⟩

end PointwiseApproximationBounds

end Papers.arxiv_2406_06514
