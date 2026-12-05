module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris. J. Oates, Toni Karvonen, Aretha L.
   Teckentrup, Marina Strocchi, Steven A. Niederer, "Probabilistic Richardson Extrapolation",
   arXiv:2401.07562 (v1), https://arxiv.org/abs/2401.07562v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.DudleyContinuity
public import PaperLib.Probability.StochasticProcess.Modification
public import PaperLib.Statistics.GaussianProcess.Calibration
public import Papers.arxiv_2401_07562.PriorAndConditioning

import PaperLib.Probability.Concentration.GaussianLinearForm
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.Moments.Covariance

/-!
# Sample-Path Asymptotics of Numerical Analysis-Informed Gaussian Processes

This module formalizes Appendix B.1 (Proposition 13) of Oates,
Karvonen, Teckentrup, Strocchi, and Niederer, *Probabilistic Richardson Extrapolation*
(`arXiv:2401.07562v1`), proved under standard Lean axioms. Under diagonal Hölder continuity of
$k_e$ and boundedness of $\mathcal{X} \subseteq \mathbb{R}^d$ with $\mathbf{0} \in \mathcal{X}$,
every centered Gaussian process $g \sim \mathcal{GP}(0, k)$ with covariance
$k(\mathbf{x}, \mathbf{x}') = \sigma^2 (k_0^2 + b(\mathbf{x}) b(\mathbf{x}')
k_e(\mathbf{x}, \mathbf{x}'))$ admits a modification $\tilde{g}$ whose sample paths almost surely
satisfy $|\tilde{g}(\mathbf{x}) - \tilde{g}(\mathbf{0})| \le M(\omega)\,b(\mathbf{x})$ across
$\mathcal{X}$ with integrable normalized-error supremum on $\mathcal{X} \setminus \{\mathbf{0}\}$.

## Main declarations
* **Covariance kernel**:
  `isCovarianceKernel_scaledErrorKernel`, `isCovarianceKernel_naInformedKernel`,
  `naInformedKernel_increment_cov_eq`.
* **Error-kernel pseudometric and Hölder bound**:
  `WithErrorKernelDist`, `errorKernelFeature`, `instPseudoMetricSpaceWithErrorKernelDist`,
  `dist_withErrorKernelDist_sq`, `errorKernelIncrement_le_of_holder`,
  `errorKernelDiag_sub_le_of_holder`, `dist_withErrorKernelDist_le_of_holder`.
* **Covering numbers and Dudley entropy**:
  `coveringNumber_withErrorKernelDist_le_of_subset_closedBall`,
  `dudleyEntropyLinteg_withErrorKernelDist_lt_top`.
* **Sample-path modification (`Proposition 13`)**: `naNormalizedErrorProcess`,
  `isMeanCovGaussianProcess_naNormalizedErrorProcess`,
  `exists_naInformed_gp_samplePath_modification`,
  `exists_naInformed_gaussianProcessLaw_modification`.
* **Intended-domain witness on $[0, 1]$**: `gaussianKernel_diag_sub_le_norm_sq`,
  `exists_nontrivial_naInformed_samplePath_Icc_witness`.

## Source correspondence
* Appendix B.1 (`Proposition 13`): `isCovarianceKernel_naInformedKernel` through
  `exists_nontrivial_naInformed_samplePath_Icc_witness`.

## Formalization Notes
None.
-/

public section

open Filter Function Matrix MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2401_07562

/-! ### 1. Covariance-Kernel Realization for Numerical Analysis-Informed Kernels -/
section CovarianceKernel
private lemma isCovarianceKernel_of_posSemidef {T : Type*} {K : T → T → ℝ}
    (hK : Matrix.PosSemidef K) : ProbabilityTheory.IsCovarianceKernel K :=
  fun I ↦ hK.submatrix (Subtype.val : I → T)
/-- Positive semidefiniteness of $k_e$ on a subset $\mathcal{X}$ makes the error-bound-scaled
kernel `scaledErrorKernel b ke` restricted to $\mathcal{X}$ a valid Gaussian-process covariance
kernel. -/
theorem isCovarianceKernel_scaledErrorKernel {α : Type*} {X : Set α} (b : α → ℝ)
    {ke : α → α → ℝ} (hke : Matrix.PosSemidef (fun u v : ↥X ↦ ke u.1 v.1)) :
    ProbabilityTheory.IsCovarianceKernel (fun u v : ↥X ↦ scaledErrorKernel b ke u.1 v.1) := by
  have hpsd := posSemidef_scaledErrorKernel (fun u : ↥X ↦ b u.1) hke
  have heq : (fun u v : ↥X ↦ scaledErrorKernel b ke u.1 v.1) =
      scaledErrorKernel (fun u : ↥X ↦ b u.1) (fun u v : ↥X ↦ ke u.1 v.1) := by
    ext u v; simp [scaledErrorKernel_def]
  exact isCovarianceKernel_of_posSemidef (heq ▸ hpsd)
/-- Positive semidefiniteness of $k_e$ on $\mathcal{X}$ makes the numerical analysis-informed
kernel `naInformedKernel σ k₀ b ke` restricted to $\mathcal{X}$ a valid covariance kernel. -/
theorem isCovarianceKernel_naInformedKernel {α : Type*} {X : Set α} (σ k₀ : ℝ) (b : α → ℝ)
    {ke : α → α → ℝ} (hke : Matrix.PosSemidef (fun u v : ↥X ↦ ke u.1 v.1)) :
    ProbabilityTheory.IsCovarianceKernel (fun u v : ↥X ↦ naInformedKernel σ k₀ b ke u.1 v.1) := by
  have hpsd := posSemidef_naInformedKernel σ k₀ (fun u : ↥X ↦ b u.1) hke
  have heq : (fun u v : ↥X ↦ naInformedKernel σ k₀ b ke u.1 v.1) =
      naInformedKernel σ k₀ (fun u : ↥X ↦ b u.1) (fun u v : ↥X ↦ ke u.1 v.1) := by
    ext u v; simp [naInformedKernel_def, scaledErrorKernel_def]
  exact isCovarianceKernel_of_posSemidef (heq ▸ hpsd)
/-- Second-difference covariance identity at a root $x_0$ of $b$: the constant prior-intercept
variance $\sigma^2 k_0^2$ cancels out of increments from $x_0$, leaving
$\sigma^2 b(x) b(y) k_e(x, y)$. -/
theorem naInformedKernel_increment_cov_eq {α : Type*} (σ k₀ : ℝ) {b : α → ℝ}
    (ke : α → α → ℝ) {x₀ : α} (hb0 : b x₀ = 0) (x y : α) :
    naInformedKernel σ k₀ b ke x y - naInformedKernel σ k₀ b ke x x₀ -
        naInformedKernel σ k₀ b ke x₀ y + naInformedKernel σ k₀ b ke x₀ x₀ =
      σ ^ 2 * b x * b y * ke x y := by
  simp only [naInformedKernel_def, scaledErrorKernel_def, hb0]; ring
end CovarianceKernel

/-! ### 2. Induced Error-Kernel Pseudometric and Hölder Continuity -/
section KernelPseudometric
/-- Type copy of the punctured domain $\mathcal{X} \setminus \{\mathbf{0}\}$ equipped with the
scaled error-kernel pseudometric induced by $(k_e, \sigma)$. -/
@[ext]
structure WithErrorKernelDist {α : Type*} [Zero α] (X : Set α) (σ : ℝ) (ke : α → α → ℝ)
    (hke : Matrix.PosSemidef (fun u v : ↥X ↦ ke u.1 v.1)) where
  /-- Wraps a punctured-domain point $z \in \mathcal{X} \setminus \{\mathbf{0}\}$. -/
  ofPoint ::
  /-- Extracts the underlying point in $\mathcal{X} \setminus \{\mathbf{0}\}$. -/
  toPoint : ↥(X \ {0})
/-- Canonical bijection between $\mathcal{X} \setminus \{\mathbf{0}\}$ and
`WithErrorKernelDist X σ ke hke`. -/
def WithErrorKernelDist.equiv {α : Type*} [Zero α] (X : Set α) (σ : ℝ) (ke : α → α → ℝ)
    (hke : Matrix.PosSemidef (fun u v : ↥X ↦ ke u.1 v.1)) :
    ↥(X \ {0}) ≃ WithErrorKernelDist X σ ke hke :=
  ⟨ofPoint, toPoint, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Hilbert-space feature map $z \mapsto \sigma \cdot \Phi_{k_e}(z)$ into the Kolmogorov RKHS of
$k_e|_{\mathcal{X}}$. -/
noncomputable def errorKernelFeature {α : Type*} [Zero α] {X : Set α} (σ : ℝ)
    {ke : α → α → ℝ} (hke : Matrix.PosSemidef (fun u v : ↥X ↦ ke u.1 v.1))
    (z : WithErrorKernelDist X σ ke hke) : hke.KolmogorovSpace :=
  σ • hke.kolmogorovFeature ⟨z.toPoint.1, z.toPoint.2.1⟩

section CarrierAPI
variable {α : Type*} [Zero α] {X : Set α} {σ : ℝ} {ke : α → α → ℝ}
  {hke : Matrix.PosSemidef (fun u v : ↥X ↦ ke u.1 v.1)}
/-- Unwrapping `WithErrorKernelDist.ofPoint z` recovers `z`. -/
@[simp] lemma WithErrorKernelDist.toPoint_ofPoint (z : ↥(X \ {0})) :
    (ofPoint (X := X) (σ := σ) (ke := ke) (hke := hke) z).toPoint = z := by rfl
/-- Re-wrapping `z.toPoint` in `WithErrorKernelDist` recovers `z`. -/
@[simp] lemma WithErrorKernelDist.ofPoint_toPoint (z : WithErrorKernelDist X σ ke hke) :
    ofPoint z.toPoint = z := by rfl
/-- Forward evaluation of `WithErrorKernelDist.equiv`. -/
@[simp] lemma WithErrorKernelDist.equiv_apply (z : ↥(X \ {0})) :
    equiv X σ ke hke z = ofPoint z := by rfl
/-- Inverse evaluation of `WithErrorKernelDist.equiv`. -/
@[simp] lemma WithErrorKernelDist.equiv_symm_apply (z : WithErrorKernelDist X σ ke hke) :
    (equiv X σ ke hke).symm z = z.toPoint := by rfl
/-- Definitional expansion of `errorKernelFeature`. -/
lemma errorKernelFeature_def (σ : ℝ) (hke : Matrix.PosSemidef (fun u v : ↥X ↦ ke u.1 v.1)) :
    errorKernelFeature σ hke =
      fun z ↦ σ • hke.kolmogorovFeature ⟨z.toPoint.1, z.toPoint.2.1⟩ := by rfl
/-- Pointwise evaluation of `errorKernelFeature`. -/
@[simp] lemma errorKernelFeature_apply (σ : ℝ)
    (hke : Matrix.PosSemidef (fun u v : ↥X ↦ ke u.1 v.1)) (z : WithErrorKernelDist X σ ke hke) :
    errorKernelFeature σ hke z = σ • hke.kolmogorovFeature ⟨z.toPoint.1, z.toPoint.2.1⟩ := by rfl
end CarrierAPI

/-- Pseudometric space structure on `WithErrorKernelDist X σ ke hke` pulled back from the Hilbert
norm of `hke.KolmogorovSpace` along `errorKernelFeature`. -/
noncomputable instance instPseudoMetricSpaceWithErrorKernelDist {α : Type*} [Zero α]
    (X : Set α) (σ : ℝ) (ke : α → α → ℝ) (hke : Matrix.PosSemidef (fun u v : ↥X ↦ ke u.1 v.1)) :
    PseudoMetricSpace (WithErrorKernelDist X σ ke hke) :=
  PseudoMetricSpace.induced (errorKernelFeature σ hke) inferInstance
private lemma ke_symm_on {α : Type*} {X : Set α} {ke : α → α → ℝ}
    (hke : Matrix.PosSemidef (fun u v : ↥X ↦ ke u.1 v.1)) {x y : α} (hx : x ∈ X) (hy : y ∈ X) :
    ke x y = ke y x := congrFun (congrFun hke.1 ⟨y, hy⟩) ⟨x, hx⟩
private lemma ke_diag_nonneg_on {α : Type*} {X : Set α} {ke : α → α → ℝ}
    (hke : Matrix.PosSemidef (fun u v : ↥X ↦ ke u.1 v.1)) {x : α} (hx : x ∈ X) : 0 ≤ ke x x := by
  simpa using (sq_nonneg ‖hke.kolmogorovFeature ⟨x, hx⟩‖).trans_eq
    (hke.norm_kolmogorovFeature_sq ⟨x, hx⟩)
/-- Squared kernel-pseudometric identity
$d(z, w)^2 = \sigma^2 (k_e(z, z) - 2 k_e(z, w) + k_e(w, w))$ on `WithErrorKernelDist`. -/
theorem dist_withErrorKernelDist_sq {α : Type*} [Zero α] {X : Set α} (σ : ℝ)
    {ke : α → α → ℝ} (hke : Matrix.PosSemidef (fun u v : ↥X ↦ ke u.1 v.1))
    (z w : WithErrorKernelDist X σ ke hke) :
    dist z w ^ 2 = σ ^ 2 * (ke z.toPoint.1 z.toPoint.1 - 2 * ke z.toPoint.1 w.toPoint.1 +
      ke w.toPoint.1 w.toPoint.1) := by
  change dist (errorKernelFeature σ hke z) (errorKernelFeature σ hke w) ^ 2 = _
  rw [dist_eq_norm, errorKernelFeature_apply, errorKernelFeature_apply, ← smul_sub, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1; simp [hke.norm_kolmogorovFeature_sub_sq ⟨z.toPoint.1, z.toPoint.2.1⟩
    ⟨w.toPoint.1, w.toPoint.2.1⟩]
/-- Under diagonal Hölder continuity $|k_e(x, x) - k_e(x, y)| \le C \|x - y\|^\alpha$ and symmetry
from positive semidefiniteness, the unscaled increment variance satisfies
$k_e(x, x) - 2 k_e(x, y) + k_e(y, y) \le 2 C \|x - y\|^\alpha$. -/
theorem errorKernelIncrement_le_of_holder {E : Type*} [SeminormedAddCommGroup E] {X : Set E}
    {ke : E → E → ℝ} (hke : Matrix.PosSemidef (fun u v : ↥X ↦ ke u.1 v.1))
    {C α : ℝ} (hke_holder : ∀ x ∈ X, ∀ y ∈ X, |ke x x - ke x y| ≤ C * ‖x - y‖ ^ α)
    {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    ke x x - 2 * ke x y + ke y y ≤ 2 * C * ‖x - y‖ ^ α := by
  have h1 : ke x x - ke x y ≤ C * ‖x - y‖ ^ α := (le_abs_self _).trans (hke_holder x hx y hy)
  have h2 : ke y y - ke x y ≤ C * ‖x - y‖ ^ α := by
    rw [← ke_symm_on hke hy hx, ← norm_sub_rev y x]
    exact (le_abs_self _).trans (hke_holder y hy x hx)
  linarith
/-- Under diagonal Hölder continuity $|k_e(x, x) - k_e(x, y)| \le C \|x - y\|^\alpha$ and symmetry
from positive semidefiniteness, the diagonal values satisfy
$|k_e(x, x) - k_e(y, y)| \le 2 C \|x - y\|^\alpha$. -/
theorem errorKernelDiag_sub_le_of_holder {E : Type*} [SeminormedAddCommGroup E] {X : Set E}
    {ke : E → E → ℝ} (hke : Matrix.PosSemidef (fun u v : ↥X ↦ ke u.1 v.1))
    {C α : ℝ} (hke_holder : ∀ x ∈ X, ∀ y ∈ X, |ke x x - ke x y| ≤ C * ‖x - y‖ ^ α)
    {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    |ke x x - ke y y| ≤ 2 * C * ‖x - y‖ ^ α := by
  have hxy : ke y x = ke x y := ke_symm_on hke hy hx
  rw [show ke x x - ke y y = (ke x x - ke x y) - (ke y y - ke y x) by linarith]
  refine (abs_sub _ _).trans
    ((add_le_add (hke_holder x hx y hy) (hke_holder y hy x hx)).trans_eq ?_)
  rw [norm_sub_rev y x]; ring
/-- Hölder upper bound $d(z, w) \le |\sigma| \sqrt{2 C} \|z - w\|^{\alpha / 2}$ for the induced
error-kernel pseudometric on `WithErrorKernelDist X σ ke hke`. -/
theorem dist_withErrorKernelDist_le_of_holder {E : Type*} [NormedAddCommGroup E] {X : Set E}
    (σ : ℝ) {ke : E → E → ℝ} (hke : Matrix.PosSemidef (fun u v : ↥X ↦ ke u.1 v.1)) {C α : ℝ}
    (hC : 0 < C) (hke_holder : ∀ x ∈ X, ∀ y ∈ X, |ke x x - ke x y| ≤ C * ‖x - y‖ ^ α)
    (z w : WithErrorKernelDist X σ ke hke) :
    dist z w ≤ |σ| * √(2 * C) * ‖z.toPoint.1 - w.toPoint.1‖ ^ (α / 2) := by
  have hsq : dist z w ^ 2 ≤ (|σ| * √(2 * C) * ‖z.toPoint.1 - w.toPoint.1‖ ^ (α / 2)) ^ 2 := by
    rw [dist_withErrorKernelDist_sq]
    have hinc := errorKernelIncrement_le_of_holder hke hke_holder z.toPoint.2.1 w.toPoint.2.1
    have hrpow : (‖z.toPoint.1 - w.toPoint.1‖ ^ (α / 2)) ^ (2 : ℕ) =
        ‖z.toPoint.1 - w.toPoint.1‖ ^ α := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
    refine (mul_le_mul_of_nonneg_left hinc (sq_nonneg σ)).trans_eq ?_
    rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity), hrpow]; ring
  have hrhs_nn : 0 ≤ |σ| * √(2 * C) * ‖z.toPoint.1 - w.toPoint.1‖ ^ (α / 2) :=
    mul_nonneg (mul_nonneg (abs_nonneg σ) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg (norm_nonneg _) _)
  exact (Real.sqrt_sq dist_nonneg).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hrhs_nn))
end KernelPseudometric

/-! ### 3. Euclidean Covering-Number Transfer and Dudley Metric Entropy Finiteness -/
section CoveringAndDudley
/-- Volumetric covering-number bound for `WithErrorKernelDist X σ ke hke` when
$\mathcal{X} \setminus \{\mathbf{0}\} \subseteq \overline{B}(\mathbf{0}, R)
\subseteq \mathbb{R}^d$: every scale $\varepsilon > 0$ admits a finite internal cover of size at
most $(1 + 2 R \max(|\sigma| \sqrt{2C}, 1)^{2/\alpha} \varepsilon^{-2/\alpha})^d$. -/
theorem coveringNumber_withErrorKernelDist_le_of_subset_closedBall {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (σ : ℝ)
    {ke : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hke : Matrix.PosSemidef (fun u v : ↥X ↦ ke u.1 v.1)) {C α R : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hR : 0 ≤ R) (hX_sub : X \ {0} ⊆ Metric.closedBall 0 R)
    (hke_holder : ∀ x ∈ X, ∀ y ∈ X, |ke x x - ke x y| ≤ C * ‖x - y‖ ^ α) {ε : ℝ} (hε : 0 < ε) :
    Metric.coveringNumber (Real.toNNReal ε)
        (Set.univ : Set (WithErrorKernelDist X σ ke hke)) < ⊤ ∧
      ((Metric.coveringNumber (Real.toNNReal ε)
          (Set.univ : Set (WithErrorKernelDist X σ ke hke))).toNat : ℝ) ≤
        (1 + 2 * R * max (|σ| * √(2 * C)) 1 ^ (2 / α) * ε ^ (-(2 / α))) ^ d := by
  let L : ℝ := max (|σ| * √(2 * C)) 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ_real : ℝ := (ε / L) ^ (2 / α)
  have hδ_pos : 0 < δ_real := Real.rpow_pos_of_pos (div_pos hε hL_pos) _
  let δ : ℝ≥0 := Real.toNNReal δ_real; let r : ℝ≥0 := Real.toNNReal R
  have hδ_coe : (δ : ℝ) = δ_real := Real.coe_toNNReal δ_real hδ_pos.le
  have hr_coe : (r : ℝ) = R := Real.coe_toNNReal R hR
  have hsub_r : X \ {0} ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
    simpa only [hr_coe] using hX_sub
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall (Real.toNNReal_pos.mpr hδ_pos).ne' hsub_r
  let lift : ↥N → WithErrorKernelDist X σ ke hke := fun c ↦ .ofPoint ⟨c.1, hN_sub c.2⟩
  have hcov_Z : Metric.IsCover (Real.toNNReal ε)
      (Set.univ : Set (WithErrorKernelDist X σ ke hke)) (Set.range lift) := fun z _ ↦ by
    obtain ⟨c, hcN, hzc⟩ := hN_cov z.toPoint.2
    refine ⟨lift ⟨c, hcN⟩, ⟨⟨c, hcN⟩, rfl⟩, ?_⟩
    change edist z (lift ⟨c, hcN⟩) ≤ (Real.toNNReal ε : ℝ≥0∞)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal ε hε.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hed : edist z.toPoint.1 c ≤ (δ : ℝ≥0∞) := hzc
    rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal, hδ_coe] at hed
    have hnorm_le : ‖z.toPoint.1 - c‖ ≤ δ_real := (ENNReal.ofReal_le_ofReal_iff hδ_pos.le).mp hed
    refine (dist_withErrorKernelDist_le_of_holder σ hke hC hke_holder z (lift ⟨c, hcN⟩)).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_max_left _ 1)
      (Real.rpow_nonneg (norm_nonneg _) _)).trans ?_
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by positivity))
      hL_pos.le).trans_eq ?_
    dsimp [δ_real]
    rw [← Real.rpow_mul (div_pos hε hL_pos).le,
      show (2 / α) * (α / 2) = 1 by field_simp [hα.ne'], Real.rpow_one,
      mul_div_cancel₀ _ hL_pos.ne']
  have hcov_le_card : Metric.coveringNumber (Real.toNNReal ε)
      (Set.univ : Set (WithErrorKernelDist X σ ke hke)) ≤ (N.card : ℕ∞) := by
    refine (hcov_Z.coveringNumber_le_encard (Set.subset_univ _)).trans ?_
    rw [← Set.image_univ]; exact (Set.encard_image_le lift Set.univ).trans_eq (by simp)
  refine ⟨hcov_le_card.trans_lt (ENat.natCast_lt_top N.card), ?_⟩
  have htoNat_le : ((Metric.coveringNumber (Real.toNNReal ε)
      (Set.univ : Set (WithErrorKernelDist X σ ke hke))).toNat : ℝ) ≤ (N.card : ℝ) := by
    exact_mod_cast (ENat.toNat_le_toNat hcov_le_card (ENat.natCast_ne_top N.card)).trans_eq
      (ENat.toNat_natCast N.card)
  refine htoNat_le.trans (hN_card.trans_eq ?_)
  rw [finrank_euclideanSpace_fin, hr_coe, hδ_coe]; congr 1; dsimp [δ_real]
  rw [Real.div_rpow hε.le hL_pos.le, div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hε.le]
/-- Finiteness of the extended Dudley metric-entropy integral on $(0, 1]$ for the induced
error-kernel pseudometric over any bounded subset $\mathcal{X} \subseteq \mathbb{R}^d$ when $k_e$
satisfies the diagonal Hölder condition. -/
theorem dudleyEntropyLinteg_withErrorKernelDist_lt_top {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_bdd : Bornology.IsBounded X) (σ : ℝ)
    {ke : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hke : Matrix.PosSemidef (fun u v : ↥X ↦ ke u.1 v.1)) {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hke_holder : ∀ x ∈ X, ∀ y ∈ X, |ke x x - ke x y| ≤ C * ‖x - y‖ ^ α) :
    ProbabilityTheory.dudleyEntropyLinteg
      (Set.univ : Set (WithErrorKernelDist X σ ke hke)) 1 < ⊤ := by
  obtain ⟨R₀, hR₀⟩ := (hX_bdd.subset Set.sdiff_subset).subset_closedBall 0
  let R : ℝ := max R₀ 0; let L : ℝ := max (|σ| * √(2 * C)) 1
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hX_sub : X \ {0} ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let B : ℝ := 1 + 2 * R * L ^ (2 / α); let C_ent : ℝ := (d : ℝ) * (Real.log B + (2 / α) * 2)
  have hB_ge : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge
  have hCent_nn : 0 ≤ C_ent :=
    mul_nonneg (Nat.cast_nonneg d) (add_nonneg (Real.log_nonneg hB_ge) (by positivity))
  have hbound : ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      (ProbabilityTheory.metricEntropy
        (Set.univ : Set (WithErrorKernelDist X σ ke hke)) ε) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (√C_ent * ε ^ (-(1 / 4 : ℝ))) := fun ε hε ↦ by
    have hε0 : 0 < ε := hε.1
    obtain ⟨hcov_lt, hcov_card⟩ :=
      coveringNumber_withErrorKernelDist_le_of_subset_closedBall σ hke hC hα hR_nn hX_sub
        hke_holder hε0
    set n : ℕ := (Metric.coveringNumber (Real.toNNReal ε)
      (Set.univ : Set (WithErrorKernelDist X σ ke hke))).toNat
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · simp [h0]
      · exact Real.log_nonneg (by exact_mod_cast hpos)
    rw [ProbabilityTheory.metricEntropy_eq_ofReal_log hcov_lt.ne,
      ENNReal.ofReal_rpow_of_nonneg hlog_nn (by positivity), ← Real.sqrt_eq_rpow]
    refine ENNReal.ofReal_le_ofReal ?_
    have hu_ge : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε.2
    have hu_pos : 0 < ε⁻¹ := inv_pos.mpr hε0
    have hlog_le : Real.log (n : ℝ) ≤ C_ent * √(ε⁻¹) := by
      rcases Nat.eq_zero_or_pos n with h0 | hn_pos
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; positivity
      · have hrpow_ge : 1 ≤ ε ^ (-(2 / α)) := by
          rw [Real.rpow_neg hε0.le, ← Real.inv_rpow hε0.le]
          exact Real.one_le_rpow hu_ge (by positivity)
        have hn_le : (n : ℝ) ≤ (B * (ε⁻¹) ^ (2 / α)) ^ d := by
          refine hcov_card.trans (pow_le_pow_left₀ (by positivity) ?_ d)
          rw [Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le]; dsimp [B, L]; nlinarith
        have hlog_u : Real.log (ε⁻¹) ≤ 2 * √(ε⁻¹) := by
          have hsq : (√(ε⁻¹)) ^ (2 : ℕ) = ε⁻¹ := Real.sq_sqrt hu_pos.le
          nth_rw 1 [← hsq]; rw [Real.log_pow]
          have hsub := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu_pos)
          push_cast; linarith
        calc
          Real.log (n : ℝ) ≤ Real.log ((B * (ε⁻¹) ^ (2 / α)) ^ d) :=
            Real.log_le_log (by exact_mod_cast hn_pos) hn_le
          _ = (d : ℝ) * (Real.log B + (2 / α) * Real.log (ε⁻¹)) := by
            rw [Real.log_pow, Real.log_mul hB_pos.ne' (Real.rpow_pos_of_pos hu_pos _).ne',
              Real.log_rpow hu_pos]
          _ ≤ (d : ℝ) * (Real.log B * √(ε⁻¹) + (2 / α) * (2 * √(ε⁻¹))) := by
            gcongr
            exact le_mul_of_one_le_right (Real.log_nonneg hB_ge) (Real.one_le_sqrt.mpr hu_ge)
          _ = C_ent * √(ε⁻¹) := by dsimp [C_ent]; ring
    refine (Real.sqrt_le_sqrt hlog_le).trans_eq ((Real.sqrt_mul hCent_nn _).trans ?_)
    congr 1; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hu_pos.le,
      Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le]; congr 1; norm_num
  have hint : IntegrableOn (fun ε : ℝ ↦ √C_ent * ε ^ (-(1 / 4 : ℝ))) (Set.Ioc 0 1) :=
    ((intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(1 / 4))).1).const_mul _
  rw [ProbabilityTheory.dudleyEntropyLinteg_def]
  refine (setLIntegral_mono' measurableSet_Ioc hbound).trans_lt ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioc).mono
    fun ε hε ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hε.1.le _))]
  exact ENNReal.ofReal_lt_top
end CoveringAndDudley

/-! ### 4. Normalized Error GP and Sample-Path Modification -/
section SamplePathModification
/-- The normalized discretisation-error process
$e(\mathbf{x}, \omega) = b(\mathbf{x})^{-1} (g(\mathbf{x}, \omega) - g(\mathbf{0}, \omega))$
indexed by $\mathcal{X} \setminus \{\mathbf{0}\}$. -/
noncomputable def naNormalizedErrorProcess {α Ω : Type*} [Zero α] {X : Set α} (h0 : (0 : α) ∈ X)
    (b : α → ℝ) (g : ↥X → Ω → ℝ) (z : ↥(X \ {0})) (ω : Ω) : ℝ :=
  (b z.1)⁻¹ * (g ⟨z.1, z.2.1⟩ ω - g ⟨0, h0⟩ ω)
/-- Definitional expansion of `naNormalizedErrorProcess`. -/
lemma naNormalizedErrorProcess_def {α Ω : Type*} [Zero α] {X : Set α} (h0 : (0 : α) ∈ X)
    (b : α → ℝ) (g : ↥X → Ω → ℝ) :
    naNormalizedErrorProcess h0 b g =
      fun (z : ↥(X \ {0})) (ω : Ω) ↦ (b z.1)⁻¹ * (g ⟨z.1, z.2.1⟩ ω - g ⟨0, h0⟩ ω) := by rfl
/-- Pointwise evaluation of `naNormalizedErrorProcess`. -/
@[simp, grind =]
lemma naNormalizedErrorProcess_apply {α Ω : Type*} [Zero α] {X : Set α} (h0 : (0 : α) ∈ X)
    (b : α → ℝ) (g : ↥X → Ω → ℝ) (z : ↥(X \ {0})) (ω : Ω) :
    naNormalizedErrorProcess h0 b g z ω = (b z.1)⁻¹ * (g ⟨z.1, z.2.1⟩ ω - g ⟨0, h0⟩ ω) := by rfl
/-- If $g \sim \mathcal{GP}(0, k)$ has numerical analysis-informed covariance kernel $k$ with
$b(\mathbf{0}) = 0$ and $b(\mathbf{x}) \ne 0$ on $\mathcal{X} \setminus \{\mathbf{0}\}$, then the
normalized error process $e(\mathbf{x}) = b(\mathbf{x})^{-1}(g(\mathbf{x}) - g(\mathbf{0}))$ is a
centered Gaussian process on $\mathcal{X} \setminus \{\mathbf{0}\}$ with covariance kernel
$(\mathbf{x}, \mathbf{x}') \mapsto \sigma^2 k_e(\mathbf{x}, \mathbf{x}')$. -/
theorem isMeanCovGaussianProcess_naNormalizedErrorProcess {α Ω : Type*} [Zero α]
    [MeasurableSpace Ω] {X : Set α} (h0 : (0 : α) ∈ X) (σ k₀ : ℝ) {b : α → ℝ} (hb0 : b 0 = 0)
    (hb_ne : ∀ x ∈ X \ {0}, b x ≠ 0) {ke : α → α → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ↥X → Ω → ℝ} (hg : ProbabilityTheory.IsMeanCovGaussianProcess g 0
      (fun u v : ↥X ↦ naInformedKernel σ k₀ b ke u.1 v.1) P) :
    ProbabilityTheory.IsMeanCovGaussianProcess (naNormalizedErrorProcess h0 b g) 0
      (fun z w : ↥(X \ {0}) ↦ σ ^ 2 * ke z.1 w.1) P := by
  refine ⟨hg.isGaussianProcess.of_isGaussianProcess fun z ↦ ?_, fun z ↦ ?_, fun z w ↦ ?_⟩
  · classical
    let uz : ↥X := ⟨z.1, z.2.1⟩; let u0 : ↥X := ⟨0, h0⟩; let I : Finset ↥X := {uz, u0}
    let L : (I → ℝ) →L[ℝ] ℝ := (b z.1)⁻¹ •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) (⟨uz, by simp [I]⟩ : I) -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) (⟨u0, by simp [I]⟩ : I))
    exact ⟨I, L, fun ω ↦ by dsimp [L, uz, u0]; simp [naNormalizedErrorProcess_apply, smul_eq_mul]⟩
  · let uz : ↥X := ⟨z.1, z.2.1⟩; let u0 : ↥X := ⟨0, h0⟩
    simp only [naNormalizedErrorProcess_apply, Pi.zero_apply]
    rw [integral_const_mul, integral_sub (hg.isGaussianProcess.hasGaussianLaw_eval uz).integrable
      (hg.isGaussianProcess.hasGaussianLaw_eval u0).integrable,
      hg.integral_eq uz, hg.integral_eq u0]; simp
  · let uz : ↥X := ⟨z.1, z.2.1⟩; let uw : ↥X := ⟨w.1, w.2.1⟩; let u0 : ↥X := ⟨0, h0⟩
    have hmz : MemLp (g uz) 2 P := (hg.isGaussianProcess.hasGaussianLaw_eval uz).memLp_two
    have hmw : MemLp (g uw) 2 P := (hg.isGaussianProcess.hasGaussianLaw_eval uw).memLp_two
    have hm0 : MemLp (g u0) 2 P := (hg.isGaussianProcess.hasGaussianLaw_eval u0).memLp_two
    have heq_z : naNormalizedErrorProcess h0 b g z = fun ω ↦ (g uz - g u0) ω * (b z.1)⁻¹ := by
      ext ω; change (b z.1)⁻¹ * (g uz ω - g u0 ω) = (g uz ω - g u0 ω) * (b z.1)⁻¹; ring
    have heq_w : naNormalizedErrorProcess h0 b g w = fun ω ↦ (g uw - g u0) ω * (b w.1)⁻¹ := by
      ext ω; change (b w.1)⁻¹ * (g uw ω - g u0 ω) = (g uw ω - g u0 ω) * (b w.1)⁻¹; ring
    rw [heq_z, heq_w, covariance_mul_const_left, covariance_mul_const_right,
      covariance_sub_sub hmz hm0 hmw hm0, hg.covariance_eq uz uw, hg.covariance_eq uz u0,
      hg.covariance_eq u0 uw, hg.covariance_eq u0 u0]
    dsimp [uz, uw, u0]; rw [naInformedKernel_increment_cov_eq σ k₀ ke hb0 z.1 w.1]
    have hbz := hb_ne z.1 z.2; have hbw := hb_ne w.1 w.2; field_simp [hbz, hbw]
private lemma isMeanCovGaussianProcess_of_isModification {T Ω : Type*} [MeasurableSpace Ω]
    {X Y : T → Ω → ℝ} {m : T → ℝ} {K : T → T → ℝ} {P : Measure Ω}
    (hX : ProbabilityTheory.IsMeanCovGaussianProcess X m K P)
    (hmod : ProbabilityTheory.IsModification P X Y) :
    ProbabilityTheory.IsMeanCovGaussianProcess Y m K P :=
  ⟨hmod.isGaussianProcess hX.isGaussianProcess,
    fun t ↦ (integral_congr_ae (hmod t).symm).trans (hX.integral_eq t),
    fun s t ↦ (TauCeti.covariance_congr_ae (hmod s).symm (hmod t).symm).trans
      (hX.covariance_eq s t)⟩
private lemma isSubgaussianIncrementProcess_errorKernel {α Ω : Type*} [Zero α]
    [MeasurableSpace Ω] {X : Set α} (σ : ℝ) {ke : α → α → ℝ}
    (hke : Matrix.PosSemidef (fun u v : ↥X ↦ ke u.1 v.1)) {P : Measure Ω} [IsProbabilityMeasure P]
    {e : WithErrorKernelDist X σ ke hke → Ω → ℝ} (he_meas : ∀ z, Measurable (e z))
    (he_gp : ProbabilityTheory.IsMeanCovGaussianProcess e 0
      (fun z w ↦ σ ^ 2 * ke z.toPoint.1 w.toPoint.1) P) :
    ProbabilityTheory.IsSubgaussianIncrementProcess e 1 P := by
  refine ⟨he_meas, fun z w ↦ ?_⟩
  have hsub_gauss : HasGaussianLaw (fun ω ↦ e z ω - e w ω) P :=
    he_gp.isGaussianProcess.hasGaussianLaw_fun_sub
  have hmean : ∫ ω, (e z ω - e w ω) ∂P = 0 := by
    rw [integral_sub (he_gp.isGaussianProcess.hasGaussianLaw_eval z).integrable
      (he_gp.isGaussianProcess.hasGaussianLaw_eval w).integrable,
      he_gp.integral_eq z, he_gp.integral_eq w]; simp
  have hmz : MemLp (e z) 2 P := (he_gp.isGaussianProcess.hasGaussianLaw_eval z).memLp_two
  have hmw : MemLp (e w) 2 P := (he_gp.isGaussianProcess.hasGaussianLaw_eval w).memLp_two
  have hvar : Var[fun ω ↦ e z ω - e w ω; P] = dist z w ^ 2 := by
    change Var[e z - e w; P] = dist z w ^ 2
    rw [← covariance_self (hmz.sub hmw).aemeasurable, covariance_sub_sub hmz hmw hmz hmw,
      he_gp.covariance_eq z z, he_gp.covariance_eq z w, he_gp.covariance_eq w z,
      he_gp.covariance_eq w w, dist_withErrorKernelDist_sq,
      ke_symm_on hke w.toPoint.2.1 z.toPoint.2.1]; ring
  have hv_eq : (Var[fun ω ↦ e z ω - e w ω; P]).toNNReal = (1 * nndist z w) ^ 2 := by
    ext; rw [Real.coe_toNNReal _ (variance_nonneg _ _), hvar]; simp [coe_nndist]
  have hlaw : HasLaw (fun ω ↦ e z ω - e w ω) (gaussianReal 0 ((1 * nndist z w) ^ 2)) P :=
    ⟨(he_meas z |>.sub (he_meas w)).aemeasurable,
      by rw [hsub_gauss.map_eq_gaussianReal, hmean, hv_eq]⟩
  exact hlaw.hasSubgaussianMGF_gaussianReal_zero
private lemma exists_marginal_subgaussian_errorKernel {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {X : Set E} (hX_bdd : Bornology.IsBounded X) (h0 : (0 : E) ∈ X) (σ : ℝ)
    {ke : E → E → ℝ} (hke : Matrix.PosSemidef (fun u v : ↥X ↦ ke u.1 v.1)) {C α : ℝ} (hC : 0 < C)
    (hα : 0 < α) (hke_holder : ∀ x ∈ X, ∀ y ∈ X, |ke x x - ke x y| ≤ C * ‖x - y‖ ^ α)
    {P : Measure Ω} {e : WithErrorKernelDist X σ ke hke → Ω → ℝ}
    (he_gp : ProbabilityTheory.IsMeanCovGaussianProcess e 0
      (fun z w ↦ σ ^ 2 * ke z.toPoint.1 w.toPoint.1) P) :
    ∃ σ_bdd : ℝ≥0, ∀ z, HasSubgaussianMGF (e z) (σ_bdd ^ 2) P := by
  obtain ⟨R₀, hR₀⟩ := hX_bdd.subset_closedBall 0
  let R : ℝ := max R₀ 0; let M_var : ℝ := ke 0 0 + 2 * C * R ^ α
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hX_sub_R : X ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hM_var_nn : 0 ≤ M_var := add_nonneg (ke_diag_nonneg_on hke h0) (by positivity)
  refine ⟨Real.toNNReal (|σ| * √M_var),
    fun z ↦ (he_gp.hasLaw_eval z).hasSubgaussianMGF_gaussianReal_zero.mono ?_⟩
  rw [← NNReal.coe_le_coe]; push_cast
  rw [Real.coe_toNNReal (|σ| * √M_var) (by positivity),
    Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) (ke_diag_nonneg_on hke z.toPoint.2.1)),
    mul_pow, sq_abs, Real.sq_sqrt hM_var_nn]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg σ)
  have hdiag := errorKernelDiag_sub_le_of_holder hke hke_holder z.toPoint.2.1 h0
  have hnorm_z : ‖z.toPoint.1‖ ≤ R := by
    simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hX_sub_R z.toPoint.2.1)
  have hrpow_z : ‖z.toPoint.1 - 0‖ ^ α ≤ R ^ α := by
    rw [sub_zero]; exact Real.rpow_le_rpow (norm_nonneg _) hnorm_z hα.le
  have hle1 : ke z.toPoint.1 z.toPoint.1 - ke 0 0 ≤ 2 * C * R ^ α :=
    ((le_abs_self _).trans hdiag).trans (mul_le_mul_of_nonneg_left hrpow_z (by positivity))
  dsimp [M_var]; linarith
private def toPuncturedPoint {α : Type*} [Zero α] {X : Set α} (u : ↥X) (hu : u.1 ≠ 0) :
    ↥(X \ {0}) := ⟨u.1, u.2, Set.mem_singleton_iff.not.mpr hu⟩
/-- Sample-path asymptotic bound for numerical analysis-informed Gaussian processes: on a bounded
domain $\mathcal{X} \subseteq \mathbb{R}^d$ containing $\mathbf{0}$, if $b(\mathbf{0}) = 0$,
$b(\mathbf{x}) > 0$ on $\mathcal{X} \setminus \{\mathbf{0}\}$, and the positive-semidefinite error
kernel $k_e$ satisfies $|k_e(\mathbf{x}, \mathbf{x}) - k_e(\mathbf{x}, \mathbf{x}')| \le
C \|\mathbf{x} - \mathbf{x}'\|^\alpha$ ($C, \alpha > 0$), then every centered Gaussian process $g$
with covariance `naInformedKernel σ k₀ b ke` admits a modification `g_mod` that remains a centered
Gaussian process with the same covariance, satisfies
$|g_{\mathrm{mod}}(\mathbf{x}, \omega) - g_{\mathrm{mod}}(\mathbf{0}, \omega)| \le
M(\omega) b(\mathbf{x})$ almost surely across $\mathcal{X}$, and has integrable normalized-error
supremum on $\mathcal{X} \setminus \{\mathbf{0}\}$. -/
theorem exists_naInformed_gp_samplePath_modification {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_bdd : Bornology.IsBounded X)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X) (σ k₀ : ℝ)
    {b : EuclideanSpace ℝ (Fin d) → ℝ} (hb0 : b 0 = 0) (hb_pos : ∀ x ∈ X \ {0}, 0 < b x)
    {ke : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hke : Matrix.PosSemidef (fun u v : ↥X ↦ ke u.1 v.1)) {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hke_holder : ∀ x ∈ X, ∀ y ∈ X, |ke x x - ke x y| ≤ C * ‖x - y‖ ^ α)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {g : ↥X → Ω → ℝ}
    (hg : ProbabilityTheory.IsMeanCovGaussianProcess g 0
      (fun u v : ↥X ↦ naInformedKernel σ k₀ b ke u.1 v.1) P) :
    ∃ g_mod : ↥X → Ω → ℝ,
      ProbabilityTheory.IsModification P g g_mod ∧
      ProbabilityTheory.IsMeanCovGaussianProcess g_mod 0
        (fun u v : ↥X ↦ naInformedKernel σ k₀ b ke u.1 v.1) P ∧
      (∀ᵐ ω ∂P, ∃ M ≥ 0, ∀ u : ↥X, |g_mod u ω - g_mod ⟨0, h0⟩ ω| ≤ M * b u.1) ∧
      MeasureTheory.Integrable
        (fun ω ↦ ⨆ z : ↥(X \ {0}), |(b z.1)⁻¹ * (g_mod ⟨z.1, z.2.1⟩ ω - g_mod ⟨0, h0⟩ ω)|) P := by
  classical
  by_cases hne : Nonempty ↥(X \ {0})
  · let Z := WithErrorKernelDist X σ ke hke
    have hZ_ne : Nonempty Z := ⟨.ofPoint hne.some⟩
    let g₁ : ↥X → Ω → ℝ := fun u ↦ (hg.isGaussianProcess.aemeasurable u).mk (g u)
    have hg₁_meas : ∀ u : ↥X, Measurable (g₁ u) :=
      fun u ↦ (hg.isGaussianProcess.aemeasurable u).measurable_mk
    have hg_g₁ : ProbabilityTheory.IsModification P g g₁ :=
      fun u ↦ (hg.isGaussianProcess.aemeasurable u).ae_eq_mk
    have hg₁ := isMeanCovGaussianProcess_of_isModification hg hg_g₁
    have hb_ne : ∀ x ∈ X \ {0}, b x ≠ 0 := fun x hx ↦ (hb_pos x hx).ne'
    have he₀_gp := isMeanCovGaussianProcess_naNormalizedErrorProcess h0 σ k₀ hb0 hb_ne hg₁
    let e₁ : Z → Ω → ℝ := fun z ↦ naNormalizedErrorProcess h0 b g₁ z.toPoint
    have he₁_meas : ∀ z : Z, Measurable (e₁ z) := fun z ↦
      ((hg₁_meas ⟨z.toPoint.1, z.toPoint.2.1⟩).sub (hg₁_meas ⟨0, h0⟩)).const_mul (b z.toPoint.1)⁻¹
    have he₁_gp : ProbabilityTheory.IsMeanCovGaussianProcess e₁ 0
        (fun z w : Z ↦ σ ^ 2 * ke z.toPoint.1 w.toPoint.1) P :=
      ⟨he₀_gp.isGaussianProcess.comp_right WithErrorKernelDist.toPoint,
        fun z ↦ he₀_gp.integral_eq z.toPoint, fun z w ↦ he₀_gp.covariance_eq z.toPoint w.toPoint⟩
    have he₁_inc := isSubgaussianIncrementProcess_errorKernel σ hke he₁_meas he₁_gp
    have hE := dudleyEntropyLinteg_withErrorKernelDist_lt_top hX_bdd σ hke hC hα hke_holder
    obtain ⟨σ_bdd, he₁_bdd⟩ :=
      exists_marginal_subgaussian_errorKernel hX_bdd h0 σ hke hC hα hke_holder he₁_gp
    obtain ⟨Y, hY_mod, hY_unif, _, _, hY_Lp, _⟩ :=
      he₁_inc.exists_continuous_modification_of_dudley hE he₁_bdd
    have hZ_tb := ProbabilityTheory.totallyBounded_of_dudleyEntropyLinteg_lt_top zero_lt_one hE
    have hY_bddAbove : ∀ ω : Ω, BddAbove (Set.range fun z : Z ↦ |Y z ω|) := fun ω ↦ by
      have htb := hZ_tb.image (lipschitzWith_one_norm.uniformContinuous.comp (hY_unif ω))
      simpa [Set.image_univ] using htb.isBounded.bddAbove
    let g_mod : ↥X → Ω → ℝ := fun u ω ↦
      if hu : u.1 = 0 then g ⟨0, h0⟩ ω
      else g ⟨0, h0⟩ ω + b u.1 * Y (.ofPoint (toPuncturedPoint u hu)) ω
    have hg_mod_zero : ∀ ω : Ω, g_mod ⟨0, h0⟩ ω = g ⟨0, h0⟩ ω := fun ω ↦ by simp [g_mod]
    have hg_mod_ne : ∀ (u : ↥X) (hu : u.1 ≠ 0) (ω : Ω),
        g_mod u ω = g ⟨0, h0⟩ ω + b u.1 * Y (.ofPoint (toPuncturedPoint u hu)) ω :=
      fun u hu ω ↦ by simp [g_mod, hu]
    have hmod : ProbabilityTheory.IsModification P g g_mod := fun u ↦ by
      by_cases hu : u.1 = 0
      · rcases (Subtype.ext hu : u = ⟨0, h0⟩) with rfl
        exact Filter.Eventually.of_forall fun ω ↦ (hg_mod_zero ω).symm
      · let z : Z := .ofPoint (toPuncturedPoint u hu)
        filter_upwards [hY_mod z, hg_g₁ u, hg_g₁ ⟨0, h0⟩] with ω hYω hgu hg0
        rw [hg_mod_ne u hu ω, hYω]
        change g u ω = g ⟨0, h0⟩ ω + b u.1 * ((b u.1)⁻¹ * (g₁ u ω - g₁ ⟨0, h0⟩ ω))
        rw [← hgu, ← hg0, mul_inv_cancel_left₀ (hb_ne u.1 (toPuncturedPoint u hu).2)]; ring
    have hpath : ∀ᵐ ω ∂P, ∃ M ≥ 0, ∀ u : ↥X, |g_mod u ω - g_mod ⟨0, h0⟩ ω| ≤ M * b u.1 := by
      refine Filter.Eventually.of_forall fun ω ↦ ⟨⨆ z : Z, |Y z ω|,
        (abs_nonneg (Y hZ_ne.some ω)).trans (le_ciSup (hY_bddAbove ω) hZ_ne.some), fun u ↦ ?_⟩
      by_cases hu : u.1 = 0
      · rcases (Subtype.ext hu : u = ⟨0, h0⟩) with rfl; simp [hb0]
      · let z : Z := .ofPoint (toPuncturedPoint u hu)
        have hbu_pos : 0 < b u.1 := hb_pos u.1 (toPuncturedPoint u hu).2
        have hdiff : g_mod u ω - g_mod ⟨0, h0⟩ ω = b u.1 * Y z ω := by
          rw [hg_mod_ne u hu ω, hg_mod_zero ω]; ring
        rw [hdiff, abs_mul, abs_of_pos hbu_pos, mul_comm]
        exact mul_le_mul_of_nonneg_right (le_ciSup (hY_bddAbove ω) z) hbu_pos.le
    have hint_sup : Integrable
        (fun ω ↦ ⨆ z : ↥(X \ {0}), |(b z.1)⁻¹ * (g_mod ⟨z.1, z.2.1⟩ ω - g_mod ⟨0, h0⟩ ω)|) P := by
      have hLp1 := hY_Lp 1 le_rfl; rw [ENNReal.ofReal_one] at hLp1
      have hint_Y : Integrable (fun ω ↦ ⨆ z : Z, |Y z ω|) P :=
        memLp_one_iff_integrable.mp (memLp_iff.mpr (hLp1.trans_lt ENNReal.ofReal_lt_top))
      refine hint_Y.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      change (⨆ z : Z, |Y z ω|) =
        ⨆ z' : ↥(X \ {0}), |(b z'.1)⁻¹ * (g_mod ⟨z'.1, z'.2.1⟩ ω - g_mod ⟨0, h0⟩ ω)|
      rw [← (WithErrorKernelDist.equiv X σ ke hke).iSup_comp (g := fun z : Z ↦ |Y z ω|)]
      refine iSup_congr fun z' ↦ ?_
      have hz'0 : z'.1 ≠ 0 := fun h0_eq ↦ z'.2.2 (Set.mem_singleton_iff.mpr h0_eq)
      have hpunc : toPuncturedPoint ⟨z'.1, z'.2.1⟩ hz'0 = z' := Subtype.ext rfl
      have hdiff : g_mod ⟨z'.1, z'.2.1⟩ ω - g_mod ⟨0, h0⟩ ω = b z'.1 * Y (.ofPoint z') ω := by
        rw [hg_mod_ne ⟨z'.1, z'.2.1⟩ hz'0 ω, hg_mod_zero ω, hpunc]; ring
      rw [WithErrorKernelDist.equiv_apply, hdiff, inv_mul_cancel_left₀ (hb_ne z'.1 z'.2)]
    exact ⟨g_mod, hmod, isMeanCovGaussianProcess_of_isModification hg hmod, hpath, hint_sup⟩
  · have h_emp : IsEmpty ↥(X \ {0}) := not_nonempty_iff.mp hne
    refine ⟨g, ProbabilityTheory.IsModification.refl P g, hg,
      Filter.Eventually.of_forall fun ω ↦ ⟨0, le_rfl, fun u ↦ ?_⟩, ?_⟩
    · by_cases hu : u.1 = 0
      · rcases (Subtype.ext hu : u = ⟨0, h0⟩) with rfl; simp [hb0]
      · exact (h_emp.false (toPuncturedPoint u hu)).elim
    · rw [show (fun ω : Ω ↦ ⨆ z : ↥(X \ {0}),
          |(b z.1)⁻¹ * (g ⟨z.1, z.2.1⟩ ω - g ⟨0, h0⟩ ω)|) = 0 by
        ext ω; exact Real.iSup_of_isEmpty _]
      exact integrable_zero Ω ℝ P
/-- Canonical path-space specialization of `exists_naInformed_gp_samplePath_modification` on
`ProbabilityTheory.gaussianProcessLaw`: the coordinate Gaussian process law on $\mathcal{X} \to
\mathbb{R}$ with mean $0$ and covariance `naInformedKernel σ k₀ b ke` admits a modification whose
sample paths almost surely satisfy $|g_{\mathrm{mod}}(\mathbf{x}) - g_{\mathrm{mod}}(\mathbf{0})|
\le M(\omega) b(\mathbf{x})$ across all $\mathbf{x} \in \mathcal{X}$ with integrable
normalized-error supremum. -/
theorem exists_naInformed_gaussianProcessLaw_modification {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_bdd : Bornology.IsBounded X)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X) (σ k₀ : ℝ)
    {b : EuclideanSpace ℝ (Fin d) → ℝ} (hb0 : b 0 = 0) (hb_pos : ∀ x ∈ X \ {0}, 0 < b x)
    {ke : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hke : Matrix.PosSemidef (fun u v : ↥X ↦ ke u.1 v.1)) {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hke_holder : ∀ x ∈ X, ∀ y ∈ X, |ke x x - ke x y| ≤ C * ‖x - y‖ ^ α) :
    let hK := isCovarianceKernel_naInformedKernel σ k₀ b hke
    let P := ProbabilityTheory.gaussianProcessLaw 0
      (fun u v : ↥X ↦ naInformedKernel σ k₀ b ke u.1 v.1) hK
    ∃ g_mod : ↥X → (↥X → ℝ) → ℝ,
      ProbabilityTheory.IsModification P (fun u ω ↦ ω u) g_mod ∧
      ProbabilityTheory.IsMeanCovGaussianProcess g_mod 0
        (fun u v : ↥X ↦ naInformedKernel σ k₀ b ke u.1 v.1) P ∧
      (∀ᵐ ω ∂P, ∃ M ≥ 0, ∀ u : ↥X, |g_mod u ω - g_mod ⟨0, h0⟩ ω| ≤ M * b u.1) ∧
      MeasureTheory.Integrable
        (fun ω ↦ ⨆ z : ↥(X \ {0}), |(b z.1)⁻¹ * (g_mod ⟨z.1, z.2.1⟩ ω - g_mod ⟨0, h0⟩ ω)|) P := by
  intro hK P
  exact exists_naInformed_gp_samplePath_modification hX_bdd h0 σ k₀ hb0 hb_pos hke hC hα
    hke_holder (ProbabilityTheory.isMeanCovGaussianProcess_gaussianProcessLaw 0 hK)
end SamplePathModification

/-! ### 5. Intended-Domain Gaussian-Process Witness on $[0, 1]$ -/
section Witness
/-- Global quadratic diagonal Hölder bound
$|k_{\mathrm{Gauss}, t}(x, x) - k_{\mathrm{Gauss}, t}(x, y)| \le t \|x - y\|^2$ for the radial
Gaussian kernel `RadialBasis.gaussianKernel t` ($t \ge 0$). -/
theorem gaussianKernel_diag_sub_le_norm_sq {E : Type*} [SeminormedAddCommGroup E] {t : ℝ}
    (ht : 0 ≤ t) (x y : E) :
    |RadialBasis.gaussianKernel t x x - RadialBasis.gaussianKernel t x y| ≤
      t * ‖x - y‖ ^ (2 : ℝ) := by
  rw [RadialBasis.gaussianKernel_self, RadialBasis.gaussianKernel_def]
  have harg_le : -t * ‖x - y‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖x - y‖]
  have hexp_le : Real.exp (-t * ‖x - y‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr harg_le
  have hexp_ge := Real.add_one_le_exp (-t * ‖x - y‖ ^ 2)
  rw [abs_of_nonneg (sub_nonneg.mpr hexp_le), Real.rpow_two]; linarith
/-- Non-degenerate intended-domain witness on $\mathcal{X} = \{x \in \mathbb{R}^1 \mid x_0 \in
[0, 1]\}$ with quadratic discretisation error bound $b(x) = x_0^2$, unit-length-scale Gaussian
normalized-error kernel `RadialBasis.gaussianKernel 1`, and canonical `gaussianProcessLaw`: all
hypotheses of `exists_naInformed_gaussianProcessLaw_modification` hold jointly and produce a
centered Gaussian-process modification with strictly positive marginal variance at $x = 1$ and
almost-sure $O(x_0^2)$ sample paths. -/
theorem exists_nontrivial_naInformed_samplePath_Icc_witness :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc 0 1}
    let b : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0) ^ 2
    let ke : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      RadialBasis.gaussianKernel 1
    Bornology.IsBounded X ∧
      ∃ (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X)
        (hx1 : EuclideanSpace.single 0 (1 : ℝ) ∈ X)
        (hke : Matrix.PosSemidef (fun u v : ↥X ↦ ke u.1 v.1)),
        let hK := isCovarianceKernel_naInformedKernel 1 1 b hke
        let P := ProbabilityTheory.gaussianProcessLaw 0
          (fun u v : ↥X ↦ naInformedKernel 1 1 b ke u.1 v.1) hK
        (∀ x ∈ X \ {0}, 0 < b x) ∧
        (∀ x ∈ X, ∀ y ∈ X, |ke x x - ke x y| ≤ 1 * ‖x - y‖ ^ (2 : ℝ)) ∧
        ∃ g_mod : ↥X → (↥X → ℝ) → ℝ,
          ProbabilityTheory.IsModification P (fun u ω ↦ ω u) g_mod ∧
          ProbabilityTheory.IsMeanCovGaussianProcess g_mod 0
            (fun u v : ↥X ↦ naInformedKernel 1 1 b ke u.1 v.1) P ∧
          0 < Var[g_mod ⟨EuclideanSpace.single 0 (1 : ℝ), hx1⟩; P] ∧
          (∀ᵐ ω ∂P, ∃ M ≥ 0, ∀ u : ↥X, |g_mod u ω - g_mod ⟨0, h0⟩ ω| ≤ M * b u.1) ∧
          MeasureTheory.Integrable
            (fun ω ↦ ⨆ z : ↥(X \ {0}),
              |(b z.1)⁻¹ * (g_mod ⟨z.1, z.2.1⟩ ω - g_mod ⟨0, h0⟩ ω)|) P := by
  intro X b ke
  have hX_bdd : Bornology.IsBounded X := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1)).subset
      fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_sq hx.1]; exact hx.2
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X := by simp [X]
  have hx1 : EuclideanSpace.single 0 (1 : ℝ) ∈ X := by simp [X]
  have hke : Matrix.PosSemidef (fun u v : ↥X ↦ ke u.1 v.1) :=
    (RadialBasis.isStrictlyPosDefKernel_gaussianKernel
      (V := EuclideanSpace ℝ (Fin 1)) zero_lt_one).posSemidef.submatrix Subtype.val
  have hb0 : b 0 = 0 := by simp [b]
  have hb_pos : ∀ x ∈ X \ {0}, 0 < b x := fun x hx ↦
    sq_pos_of_ne_zero fun hzero ↦ hx.2 <| by ext i; fin_cases i; exact hzero
  have hke_holder : ∀ x ∈ X, ∀ y ∈ X, |ke x x - ke x y| ≤ 1 * ‖x - y‖ ^ (2 : ℝ) :=
    fun x _ y _ ↦ gaussianKernel_diag_sub_le_norm_sq zero_le_one x y
  obtain ⟨g_mod, hmod, hgp, hpath, hint⟩ :=
    exists_naInformed_gaussianProcessLaw_modification hX_bdd h0 1 1 hb0 hb_pos hke
      zero_lt_one zero_lt_two hke_holder
  refine ⟨hX_bdd, h0, hx1, hke, hb_pos, hke_holder, g_mod, hmod, hgp, ?_, hpath, hint⟩
  rw [hgp.variance_eq]
  simp [naInformedKernel_def, scaledErrorKernel_def, b, ke, RadialBasis.gaussianKernel_self]
end Witness

end Papers.arxiv_2401_07562
