module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Symeon Chatzinotas, "STAR-RIS-Assisted Communication Radar Coexistence: Analysis
   and Optimization", arXiv:2404.16394 (v1), https://arxiv.org/abs/2404.16394. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16394.Defs
public import PaperLib.Probability.Moments.ProperComplexGaussian
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.HasLaw
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Fast-Fading, Gaussian-Equivalent, and Conditional Channel Moments

Sample spaces, product probability measures, moment integrability, first, second, and fourth
moments of effective STAR-RIS channels, conditional covariances, and MRT normalizations for
`arXiv:2404.16394v1`.

## Main declarations

- `FastFadingSample`, `fastFadingMeasure`, `fastFadingHBS`, `fastFadingHSR`, `fastFadingEffBS`,
  `fastFadingEffRS`: 6-fold fast-fading space and effective channels.
- `GaussChannelSample`, `gaussChannelMeasure`, `hasLaw_gaussChannel_f_coord`:
  Gaussian-equivalent channel space and marginals.
- `AllMomentsLp`, `AllMomentsLpVec`, `AllMomentsLpMat`, `integral_norm_sq_star_dotProduct_of_cov`,
  `integral_norm_sq_star_dotProduct_properComplexGaussian`,
  `integral_vecNormSq_properComplexGaussian`, `integral_vecNormSq_sq_properComplexGaussian`,
  `integral_self_inner_var_properComplexGaussian`,
  `integral_norm_sq_dotProduct_corrRayleighMatrix_conjTranspose`,
  `integral_trace_mul_corrRayleighMatrix_sandwich`,
  `integral_mul_trace_corrRayleighMatrix_sandwich`,
  `integral_trace_sandwich_mul_sandwich_corrRayleighMatrix`: Gaussian moment identities.
- `condG`, `condCovBSk`, `effBSCond`, `hasLaw_effBSCond`, `integral_fastFadingEffBS_eq_zero`,
  `integral_fastFadingEffRS_eq_zero`, `integral_fastFadingEffBS_mul_star`,
  `integral_fastFadingEffRS_mul_star`, `integral_vecNormSq_fastFadingEffBS`,
  `inv_sum_integral_vecNormSq_eq_normFactor`, `div_sum_integral_vecNormSq_eq_budgetNormFactor`:
  effective channel covariances and MRT normalizations.
-/

public section

namespace Papers.arxiv_2404_16394

open MeasureTheory ProbabilityTheory Matrix TauCeti.Probability
open scoped Matrix ComplexOrder MatrixOrder BigOperators ENNReal

noncomputable section

/-! ### 1. Sample Spaces, Product Probability Measures, and Marginal Laws -/

/-- Sample space of independent fast-fading matrices and vectors. -/
abbrev FastFadingSample (M N Q K : ℕ) : Type :=
  (Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ) ×
    (Fin M × Fin Q → ℂ) × (Fin N × Fin Q → ℂ) × (Fin K × Fin Q → ℂ)

/-- Canonical 6-fold product probability measure of independent proper complex Gaussians. -/
def fastFadingMeasure (M N Q K : ℕ) : Measure (FastFadingSample M N Q K) :=
  (properComplexGaussianMeasure 0 1).prod <| (properComplexGaussianMeasure 0 1).prod <|
    (properComplexGaussianMeasure 0 1).prod <| (properComplexGaussianMeasure 0 1).prod <|
      (properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 1)
theorem fastFadingMeasure_def (M N Q K : ℕ) :
    fastFadingMeasure M N Q K = (properComplexGaussianMeasure 0 1).prod
      ((properComplexGaussianMeasure 0 1).prod ((properComplexGaussianMeasure 0 1).prod
        ((properComplexGaussianMeasure 0 1).prod ((properComplexGaussianMeasure 0 1).prod
          (properComplexGaussianMeasure 0 1))))) := by rfl
instance instIsProbabilityMeasureFastFadingMeasure (M N Q K : ℕ) :
    IsProbabilityMeasure (fastFadingMeasure M N Q K) := by
  rw [fastFadingMeasure_def]; infer_instance

theorem hasLaw_fastFading_ZBS (M N Q K : ℕ) : HasLaw (fun ω : FastFadingSample M N Q K ↦ ω.1)
    (properComplexGaussianMeasure 0 1) (fastFadingMeasure M N Q K) := by
  rw [fastFadingMeasure_def]; exact MeasurePreserving.hasLaw measurePreserving_fst
theorem hasLaw_fastFading_zB (M N Q K : ℕ) : HasLaw (fun ω : FastFadingSample M N Q K ↦ ω.2.1)
    (properComplexGaussianMeasure 0 1) (fastFadingMeasure M N Q K) := by
  rw [fastFadingMeasure_def]; exact (measurePreserving_fst.comp measurePreserving_snd).hasLaw
theorem hasLaw_fastFading_zS (M N Q K : ℕ) :
    HasLaw (fun ω : FastFadingSample M N Q K ↦ ω.2.2.1)
      (properComplexGaussianMeasure 0 1) (fastFadingMeasure M N Q K) := by
  rw [fastFadingMeasure_def]
  exact (measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)).hasLaw
theorem hasLaw_fastFading_ZBR (M N Q K : ℕ) :
    HasLaw (fun ω : FastFadingSample M N Q K ↦ ω.2.2.2.1)
      (properComplexGaussianMeasure 0 1) (fastFadingMeasure M N Q K) := by
  rw [fastFadingMeasure_def]; exact (measurePreserving_fst.comp (measurePreserving_snd.comp
    (measurePreserving_snd.comp measurePreserving_snd))).hasLaw
theorem hasLaw_fastFading_ZSR (M N Q K : ℕ) :
    HasLaw (fun ω : FastFadingSample M N Q K ↦ ω.2.2.2.2.1)
      (properComplexGaussianMeasure 0 1) (fastFadingMeasure M N Q K) := by
  rw [fastFadingMeasure_def]; exact (measurePreserving_fst.comp (measurePreserving_snd.comp
    (measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd)))).hasLaw
theorem hasLaw_fastFading_zR (M N Q K : ℕ) :
    HasLaw (fun ω : FastFadingSample M N Q K ↦ ω.2.2.2.2.2)
      (properComplexGaussianMeasure 0 1) (fastFadingMeasure M N Q K) := by
  rw [fastFadingMeasure_def]; exact (measurePreserving_snd.comp (measurePreserving_snd.comp
    (measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd)))).hasLaw

/-- Correlated Rayleigh BS–STAR-RIS channel `\mathbf{H}_{BS}(\omega)`. -/
def fastFadingHBS {M N Q K : ℕ} (βBS : ℝ) (Rbs : Matrix (Fin M) (Fin M) ℂ)
    (Rris : Matrix (Fin N) (Fin N) ℂ) (ω : FastFadingSample M N Q K) : Matrix (Fin M) (Fin N) ℂ :=
  corrRayleighMatrix βBS Rbs (Matrix.of fun m n ↦ ω.1 (m, n)) Rris
theorem fastFadingHBS_def {M N Q K : ℕ} (βBS : ℝ) (Rbs : Matrix (Fin M) (Fin M) ℂ)
    (Rris : Matrix (Fin N) (Fin N) ℂ) (ω : FastFadingSample M N Q K) :
    fastFadingHBS βBS Rbs Rris ω =
      corrRayleighMatrix βBS Rbs (Matrix.of fun m n ↦ ω.1 (m, n)) Rris := by rfl

/-- Correlated Rayleigh STAR-RIS–radar channel `\mathbf{H}_{SR}(\omega)`. -/
def fastFadingHSR {M N Q K : ℕ} (βSR : ℝ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Rr : Matrix (Fin Q) (Fin Q) ℂ) (ω : FastFadingSample M N Q K) : Matrix (Fin N) (Fin Q) ℂ :=
  corrRayleighMatrix βSR Rris (Matrix.of fun n q ↦ ω.2.2.2.2.1 (n, q)) Rr
theorem fastFadingHSR_def {M N Q K : ℕ} (βSR : ℝ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Rr : Matrix (Fin Q) (Fin Q) ℂ) (ω : FastFadingSample M N Q K) :
    fastFadingHSR βSR Rris Rr ω =
      corrRayleighMatrix βSR Rris (Matrix.of fun n q ↦ ω.2.2.2.2.1 (n, q)) Rr := by rfl

/-- Effective BS-to-UE `k` channel `\mathbf{h}_{BSk}(\omega)` on `FastFadingSample`. -/
def fastFadingEffBS {M N Q K : ℕ} (βBk : Fin K → ℝ) (βBS : ℝ) (βSk : Fin K → ℝ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (k : Fin K)
    (ω : FastFadingSample M N Q K) : Fin M → ℂ :=
  effChannelBS (corrRayleighVec (βBk k) Rbs (fun m ↦ ω.2.1 (k, m)))
    (fastFadingHBS βBS Rbs Rris ω) (Φ (w k)) (corrRayleighVec (βSk k) Rris (fun n ↦ ω.2.2.1 (k, n)))
theorem fastFadingEffBS_def {M N Q K : ℕ} (βBk : Fin K → ℝ) (βBS : ℝ) (βSk : Fin K → ℝ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (k : Fin K)
    (ω : FastFadingSample M N Q K) : fastFadingEffBS βBk βBS βSk Rbs Rris Φ w k ω =
    effChannelBS (corrRayleighVec (βBk k) Rbs (fun m ↦ ω.2.1 (k, m)))
      (fastFadingHBS βBS Rbs Rris ω) (Φ (w k))
      (corrRayleighVec (βSk k) Rris (fun n ↦ ω.2.2.1 (k, n))) := by rfl

/-- Effective radar-to-UE `k` channel `\mathbf{h}_{RSk}(\omega)` on `FastFadingSample`. -/
def fastFadingEffRS {M N Q K : ℕ} (βRk : Fin K → ℝ) (βSR : ℝ) (βSk : Fin K → ℝ)
    (Rr : Matrix (Fin Q) (Fin Q) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (k : Fin K)
    (ω : FastFadingSample M N Q K) : Fin Q → ℂ :=
  effChannelRS (corrRayleighVec (βRk k) Rr (fun q ↦ ω.2.2.2.2.2 (k, q)))
    (fastFadingHSR βSR Rris Rr ω) (Φ (w k)) (corrRayleighVec (βSk k) Rris (fun n ↦ ω.2.2.1 (k, n)))
theorem fastFadingEffRS_def {M N Q K : ℕ} (βRk : Fin K → ℝ) (βSR : ℝ) (βSk : Fin K → ℝ)
    (Rr : Matrix (Fin Q) (Fin Q) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (k : Fin K)
    (ω : FastFadingSample M N Q K) : fastFadingEffRS βRk βSR βSk Rr Rris Φ w k ω =
    effChannelRS (corrRayleighVec (βRk k) Rr (fun q ↦ ω.2.2.2.2.2 (k, q)))
      (fastFadingHSR βSR Rris Rr ω) (Φ (w k))
      (corrRayleighVec (βSk k) Rris (fun n ↦ ω.2.2.1 (k, n))) := by rfl

/-- Sample space for the Gaussian-equivalent effective-channel model (`L229`). -/
abbrev GaussChannelSample (M N Q K : ℕ) : Type :=
  (Fin M × Fin N → ℂ) × (Fin M × Fin Q → ℂ) × (Fin N × Fin Q → ℂ) ×
    (Fin K → Fin M → ℂ) × (Fin Q → ℂ)

/-- Product probability measure for the Gaussian-equivalent effective-channel model (`L229`). -/
def gaussChannelMeasure {M Q K : ℕ} (N : ℕ) (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) : Measure (GaussChannelSample M N Q K) :=
  (properComplexGaussianMeasure 0 1).prod <| (properComplexGaussianMeasure 0 1).prod <|
    (properComplexGaussianMeasure 0 1).prod <|
      (Measure.pi fun i ↦ properComplexGaussianMeasure 0 (Rbsi i)).prod
        (properComplexGaussianMeasure 0 Rrsk)
theorem gaussChannelMeasure_def {M Q K : ℕ} (N : ℕ) (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) :
    gaussChannelMeasure N Rbsi Rrsk = (properComplexGaussianMeasure 0 1).prod
      ((properComplexGaussianMeasure 0 1).prod ((properComplexGaussianMeasure 0 1).prod
        ((Measure.pi fun i ↦ properComplexGaussianMeasure 0 (Rbsi i)).prod
          (properComplexGaussianMeasure 0 Rrsk)))) := by rfl
instance instIsProbabilityMeasureGaussChannelMeasure {M Q K : ℕ} (N : ℕ)
    (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) :
    IsProbabilityMeasure (gaussChannelMeasure N Rbsi Rrsk) := by
  rw [gaussChannelMeasure_def]; infer_instance

theorem hasLaw_gaussChannel_ZBS {M Q K : ℕ} (N : ℕ)
    (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) :
    HasLaw (fun ω : GaussChannelSample M N Q K ↦ ω.1) (properComplexGaussianMeasure 0 1)
      (gaussChannelMeasure N Rbsi Rrsk) := by
  rw [gaussChannelMeasure_def]; exact MeasurePreserving.hasLaw measurePreserving_fst
theorem hasLaw_gaussChannel_ZBR {M Q K : ℕ} (N : ℕ)
    (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) :
    HasLaw (fun ω : GaussChannelSample M N Q K ↦ ω.2.1) (properComplexGaussianMeasure 0 1)
      (gaussChannelMeasure N Rbsi Rrsk) := by
  rw [gaussChannelMeasure_def]; exact (measurePreserving_fst.comp measurePreserving_snd).hasLaw
theorem hasLaw_gaussChannel_ZSR {M Q K : ℕ} (N : ℕ)
    (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) :
    HasLaw (fun ω : GaussChannelSample M N Q K ↦ ω.2.2.1) (properComplexGaussianMeasure 0 1)
      (gaussChannelMeasure N Rbsi Rrsk) := by
  rw [gaussChannelMeasure_def]
  exact (measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)).hasLaw
theorem hasLaw_gaussChannel_f {M Q K : ℕ} (N : ℕ)
    (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) :
    HasLaw (fun ω : GaussChannelSample M N Q K ↦ ω.2.2.2.1)
      (Measure.pi fun i ↦ properComplexGaussianMeasure 0 (Rbsi i))
      (gaussChannelMeasure N Rbsi Rrsk) := by
  rw [gaussChannelMeasure_def]; exact (measurePreserving_fst.comp (measurePreserving_snd.comp
    (measurePreserving_snd.comp measurePreserving_snd))).hasLaw
theorem hasLaw_gaussChannel_f_coord {M Q K : ℕ} (N : ℕ)
    (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) (i : Fin K) :
    HasLaw (fun ω : GaussChannelSample M N Q K ↦ ω.2.2.2.1 i)
      (properComplexGaussianMeasure 0 (Rbsi i)) (gaussChannelMeasure N Rbsi Rrsk) :=
  (measurePreserving_eval (fun j ↦ properComplexGaussianMeasure 0 (Rbsi j)) i).hasLaw.comp
    (hasLaw_gaussChannel_f N Rbsi Rrsk)
theorem hasLaw_gaussChannel_hRSk {M Q K : ℕ} (N : ℕ)
    (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) :
    HasLaw (fun ω : GaussChannelSample M N Q K ↦ ω.2.2.2.2)
      (properComplexGaussianMeasure 0 Rrsk) (gaussChannelMeasure N Rbsi Rrsk) := by
  rw [gaussChannelMeasure_def]; exact (measurePreserving_snd.comp (measurePreserving_snd.comp
    (measurePreserving_snd.comp measurePreserving_snd))).hasLaw

/-! ### 2. Matrix Helpers, Moment Combinators, and Gaussian Symmetries -/

private lemma sqrt_isHermitian {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) : (CFC.sqrt R).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
private lemma sqrt_mul_self_of_posSemidef {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (hR : R.PosSemidef) : CFC.sqrt R * CFC.sqrt R = R :=
  CFC.sqrt_mul_sqrt_self R (Matrix.nonneg_iff_posSemidef.mpr hR)
theorem ofReal_re_trace_mul_of_posSemidef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (((A * B).trace).re : ℂ) = (A * B).trace := by
  have hpsd : (CFC.sqrt B * A * CFC.sqrt B).PosSemidef := by
    simpa only [(sqrt_isHermitian B).eq] using hA.mul_mul_conjTranspose_same (CFC.sqrt B)
  rw [← hB.trace_sqrt_mul_mul_sqrt A]
  exact Complex.ext rfl (Complex.nonneg_iff.mp hpsd.trace_nonneg).2
private lemma ofReal_re_trace_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) : ((A.trace).re : ℂ) = A.trace := by
  simpa only [one_mul] using ofReal_re_trace_mul_of_posSemidef Matrix.PosSemidef.one hA

/-- Predicate asserting finite `L^p` moments of all orders `p < ∞`. -/
def AllMomentsLp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℂ) : Prop :=
  ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p P
@[simp] theorem allMomentsLp_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℂ) :
    AllMomentsLp P f ↔ ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p P := Iff.rfl
theorem allMomentsLp_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (c : ℂ) : AllMomentsLp P (fun _ ↦ c) := fun _ _ ↦ memLp_const c
theorem allMomentsLp_coord {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {Z : Ω → ι → ℂ} {μ : ι → ℂ} {C : Matrix ι ι ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure μ C) P) (i : ι) :
    AllMomentsLp P (fun ω ↦ Z ω i) :=
  fun p hp ↦ hZ.memLp_fun_comp (memLp_apply_properComplexGaussianMeasure μ C i p hp)
theorem AllMomentsLp.add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℂ}
    (hf : AllMomentsLp P f) (hg : AllMomentsLp P g) : AllMomentsLp P (fun ω ↦ f ω + g ω) :=
  fun p hp ↦ (hf p hp).add (hg p hp)
theorem AllMomentsLp.conj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℂ}
    (hf : AllMomentsLp P f) : AllMomentsLp P (fun ω ↦ star (f ω)) := fun p hp ↦ (hf p hp).star
theorem AllMomentsLp.const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℂ}
    (hf : AllMomentsLp P f) (c : ℂ) : AllMomentsLp P (fun ω ↦ c * f ω) :=
  fun p hp ↦ (hf p hp).const_mul c
theorem allMomentsLp_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (s : Finset ι) {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, AllMomentsLp P (f i)) :
    AllMomentsLp P (fun ω ↦ ∑ i ∈ s, f i ω) := by
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty] using allMomentsLp_const 0
  | cons a s _ ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
theorem AllMomentsLp.mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℂ}
    (hf : AllMomentsLp P f) (hg : AllMomentsLp P g) : AllMomentsLp P (fun ω ↦ f ω * g ω) := by
  intro p hp; have h2p : (2 : ℝ≥0∞) * p ≠ ∞ := ENNReal.mul_ne_top (by simp) hp
  have : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
    by_cases hp0 : p = 0
    · simp [hp0]
    · rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl (by simp)), ← two_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel two_ne_zero (by simp), one_mul]⟩
  exact (hf (2 * p) h2p).mul (hg (2 * p) h2p)
theorem AllMomentsLp.integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℂ}
    (hf : AllMomentsLp P f) : Integrable f P := memLp_one_iff_integrable.mp (hf 1 (by simp))
theorem AllMomentsLp.integrable_re {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (hf : AllMomentsLp P f) : Integrable (fun ω ↦ (f ω).re) P := by
  simpa only [RCLike.re_eq_complex_re] using hf.integrable.re
theorem AllMomentsLp.integrable_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (hf : AllMomentsLp P f) : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := by
  simp_rw [show ∀ ω, ‖f ω‖ ^ 2 = (f ω * star (f ω)).re from
    fun ω ↦ by rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]]
  exact (hf.mul hf.conj).integrable_re

/-- Vector-valued `AllMomentsLp` across all coordinates. -/
def AllMomentsLpVec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (v : Ω → Fin m → ℂ) : Prop := ∀ i : Fin m, AllMomentsLp P (fun ω ↦ v ω i)
@[simp] theorem allMomentsLpVec_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (v : Ω → Fin m → ℂ) : AllMomentsLpVec P v ↔ ∀ i : Fin m, AllMomentsLp P (fun ω ↦ v ω i) :=
  Iff.rfl

/-- Matrix-valued `AllMomentsLp` across all entries. -/
def AllMomentsLpMat {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m n : ℕ}
    (M : Ω → Matrix (Fin m) (Fin n) ℂ) : Prop :=
  ∀ (i : Fin m) (j : Fin n), AllMomentsLp P (fun ω ↦ M ω i j)
@[simp] theorem allMomentsLpMat_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m n : ℕ}
    (M : Ω → Matrix (Fin m) (Fin n) ℂ) :
    AllMomentsLpMat P M ↔ ∀ (i : Fin m) (j : Fin n), AllMomentsLp P (fun ω ↦ M ω i j) := Iff.rfl

theorem allMomentsLpMat_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    AllMomentsLpMat P (fun _ ↦ A) := fun i j ↦ allMomentsLp_const (A i j)
theorem AllMomentsLpVec.add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {u v : Ω → Fin m → ℂ} (hu : AllMomentsLpVec P u) (hv : AllMomentsLpVec P v) :
    AllMomentsLpVec P (fun ω ↦ u ω + v ω) := fun i ↦ (hu i).add (hv i)
theorem AllMomentsLpMat.const_smul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ}
    {A : Ω → Matrix (Fin m) (Fin n) ℂ} (hA : AllMomentsLpMat P A) (c : ℂ) :
    AllMomentsLpMat P (fun ω ↦ c • A ω) := fun i j ↦ (hA i j).const_mul c
theorem AllMomentsLpMat.conjTranspose {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ}
    {M : Ω → Matrix (Fin m) (Fin n) ℂ} (hM : AllMomentsLpMat P M) :
    AllMomentsLpMat P (fun ω ↦ (M ω)ᴴ) := fun i j ↦ (hM j i).conj
theorem AllMomentsLpMat.mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {l m n : ℕ} {M₁ : Ω → Matrix (Fin l) (Fin m) ℂ} {M₂ : Ω → Matrix (Fin m) (Fin n) ℂ}
    (h₁ : AllMomentsLpMat P M₁) (h₂ : AllMomentsLpMat P M₂) :
    AllMomentsLpMat P (fun ω ↦ M₁ ω * M₂ ω) := fun i k ↦ by
  simp only [Matrix.mul_apply]; exact allMomentsLp_finset_sum _ fun j _ ↦ (h₁ i j).mul (h₂ j k)
theorem AllMomentsLpMat.trace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} {M : Ω → Matrix (Fin m) (Fin m) ℂ} (hM : AllMomentsLpMat P M) :
    AllMomentsLp P (fun ω ↦ (M ω).trace) := allMomentsLp_finset_sum _ fun i _ ↦ hM i i
theorem AllMomentsLpMat.mulVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m n : ℕ} {M : Ω → Matrix (Fin m) (Fin n) ℂ} {v : Ω → Fin n → ℂ}
    (hM : AllMomentsLpMat P M) (hv : AllMomentsLpVec P v) :
    AllMomentsLpVec P (fun ω ↦ M ω *ᵥ v ω) := fun i ↦ by
  simp only [Matrix.mulVec, dotProduct]
  exact allMomentsLp_finset_sum _ fun j _ ↦ (hM i j).mul (hv j)
theorem AllMomentsLpVec.star_dotProduct {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} {u v : Ω → Fin m → ℂ}
    (hu : AllMomentsLpVec P u) (hv : AllMomentsLpVec P v) :
    AllMomentsLp P (fun ω ↦ star (u ω) ⬝ᵥ v ω) := by
  simp only [dotProduct, Pi.star_apply]
  exact allMomentsLp_finset_sum _ fun i _ ↦ (hu i).conj.mul (hv i)
theorem allMomentsLpMat_corrRayleigh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m n : ℕ} {Z : Ω → Fin m × Fin n → ℂ}
    {C : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (β : ℝ)
    (R₁ : Matrix (Fin m) (Fin m) ℂ) (R₂ : Matrix (Fin n) (Fin n) ℂ) :
    AllMomentsLpMat P (fun ω ↦ corrRayleighMatrix β R₁ (Matrix.of fun i j ↦ Z ω (i, j)) R₂) := by
  intro i j; simp only [corrRayleighMatrix_def, Matrix.smul_apply, smul_eq_mul]
  exact (((allMomentsLpMat_const (CFC.sqrt R₁)).mul fun a b ↦ allMomentsLp_coord hZ (a, b)).mul
    (allMomentsLpMat_const (CFC.sqrt R₂)) i j).const_mul _
theorem allMomentsLpVec_corrRayleigh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} {z : Ω → Fin m → ℂ} {C : Matrix (Fin m) (Fin m) ℂ}
    (hz : HasLaw z (properComplexGaussianMeasure 0 C) P) (β : ℝ) (R : Matrix (Fin m) (Fin m) ℂ) :
    AllMomentsLpVec P (fun ω ↦ corrRayleighVec β R (z ω)) := fun i ↦ by
  simp only [corrRayleighVec_def, Pi.smul_apply, smul_eq_mul]
  exact ((allMomentsLpMat_const (CFC.sqrt R)).mulVec
    (fun j ↦ allMomentsLp_coord hz j) i).const_mul _

theorem hasLaw_prod_of_equiv_stdComplexGaussian {ι₁ ι₂ ι : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι] [DecidableEq ι] (e : ι₁ ⊕ ι₂ ≃ ι) :
    HasLaw (fun z : ι → ℂ ↦ (fun a ↦ z (e (.inl a)), fun b ↦ z (e (.inr b))))
      ((properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 1))
      (properComplexGaussianMeasure 0 1) := by
  let P := properComplexGaussianMeasure (0 : ι → ℂ) 1
  have hm₁ : HasLaw (fun z : ι → ℂ ↦ fun a ↦ z (e (.inl a)))
      (properComplexGaussianMeasure 0 1) P := by
    have h := (MeasurePreserving.id P).hasLaw.comp_properComplexGaussianMeasure
      Matrix.PosSemidef.one (fun a ↦ e (.inl a))
    rwa [show (0 : ι → ℂ) ∘ (fun a ↦ e (.inl a)) = 0 from rfl,
      Matrix.submatrix_one _ fun _ _ h0 ↦ Sum.inl.inj (e.injective h0)] at h
  have hm₂ : HasLaw (fun z : ι → ℂ ↦ fun b ↦ z (e (.inr b)))
      (properComplexGaussianMeasure 0 1) P := by
    have h := (MeasurePreserving.id P).hasLaw.comp_properComplexGaussianMeasure
      Matrix.PosSemidef.one (fun b ↦ e (.inr b))
    rwa [show (0 : ι → ℂ) ∘ (fun b ↦ e (.inr b)) = 0 from rfl,
      Matrix.submatrix_one _ fun _ _ h0 ↦ Sum.inr.inj (e.injective h0)] at h
  let A₁ : Matrix (ι₁ ⊕ ι₁) (ι ⊕ ι) ℝ := (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).submatrix
    (Sum.map (fun a ↦ e (.inl a)) (fun a ↦ e (.inl a))) id
  let A₂ : Matrix (ι₂ ⊕ ι₂) (ι ⊕ ι) ℝ := (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).submatrix
    (Sum.map (fun b ↦ e (.inr b)) (fun b ↦ e (.inr b))) id
  have hS : (complexGaussianRealCovariance (1 : Matrix ι ι ℂ)).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff _).mpr Matrix.PosSemidef.one
  have hcross : A₁ * complexGaussianRealCovariance (1 : Matrix ι ι ℂ) * A₂ᵀ = 0 := by
    ext i j
    simp only [A₁, A₂, complexGaussianRealCovariance_def, Matrix.realify_one, Matrix.mul_smul,
      Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      Fintype.sum_sum_type]
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply, e.injective.eq_iff]
  have hreal := (indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS
    ((MeasurePreserving.id P).hasLaw.complexToRealEuclidean_properComplexGaussianMeasure)
    A₁ A₂).mpr hcross
  have h1 (z : ι → ℂ) : (TauCeti.complexToRealEuclidean ι₁).symm
      (A₁.toEuclideanLin (TauCeti.complexToRealEuclidean ι z)) = fun a ↦ z (e (.inl a)) := by
    ext a; apply Complex.ext <;>
      simp [A₁, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have h2 (z : ι → ℂ) : (TauCeti.complexToRealEuclidean ι₂).symm
      (A₂.toEuclideanLin (TauCeti.complexToRealEuclidean ι z)) = fun b ↦ z (e (.inr b)) := by
    ext b; apply Complex.ext <;>
      simp [A₂, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hind' : IndepFun (fun z : ι → ℂ ↦ fun a ↦ z (e (.inl a)))
      (fun z : ι → ℂ ↦ fun b ↦ z (e (.inr b))) P := by
    simpa only [Function.comp_def, id_eq, h1, h2] using hreal.comp
      (TauCeti.complexToRealEuclidean ι₁).symm.continuous.measurable
      (TauCeti.complexToRealEuclidean ι₂).symm.continuous.measurable
  have hm1_m : Measurable (fun z : ι → ℂ ↦ fun a ↦ z (e (.inl a))) :=
    measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (e (.inl a))
  have hm2_m : Measurable (fun z : ι → ℂ ↦ fun b ↦ z (e (.inr b))) :=
    measurable_pi_iff.mpr fun b ↦ measurable_pi_apply (e (.inr b))
  exact ⟨(hm1_m.prodMk hm2_m).aemeasurable,
    (indepFun_iff_map_prod_eq_prod_map_map hm1_m.aemeasurable hm2_m.aemeasurable).mp hind' |>.trans
      (by rw [hm₁.map_eq, hm₂.map_eq])⟩

theorem hasLaw_two_rows_stdComplexGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K d : ℕ} {Z : Ω → Fin K × Fin d → ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 1) P) {k i : Fin K} (hki : k ≠ i) :
    HasLaw (fun ω ↦ (fun m : Fin d ↦ Z ω (k, m), fun m : Fin d ↦ Z ω (i, m)))
      ((properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 1)) P := by
  let e : Fin d ⊕ Fin d → Fin K × Fin d := Sum.elim (fun m ↦ (k, m)) (fun m ↦ (i, m))
  have he : Function.Injective e := by
    intro a b hab; rcases a with a | a <;> rcases b with b | b <;>
      simp only [e, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at hab
    · exact congrArg Sum.inl hab.2
    · exact absurd hab.1 hki
    · exact absurd hab.1.symm hki
    · exact congrArg Sum.inr hab.2
  have h1 := hZ.comp_properComplexGaussianMeasure Matrix.PosSemidef.one e
  rw [show (0 : Fin K × Fin d → ℂ) ∘ e = 0 from rfl, Matrix.submatrix_one _ he] at h1
  exact (hasLaw_prod_of_equiv_stdComplexGaussian (Equiv.refl (Fin d ⊕ Fin d))).comp h1

theorem measurePreserving_neg_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) : MeasurePreserving (fun z : ι → ℂ ↦ -z)
      (properComplexGaussianMeasure 0 C) (properComplexGaussianMeasure 0 C) :=
  ⟨by fun_prop, by
    simpa only [neg_one_smul] using
      properComplexGaussianMeasure_centered_rotation C (u := -1) (by simp)⟩

theorem measurePreserving_neg_pi_coord {K M : ℕ}
    (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) (i : Fin K) :
    MeasurePreserving (fun (f : Fin K → Fin M → ℂ) j ↦ if j = i then -f j else f j)
      (Measure.pi fun j ↦ properComplexGaussianMeasure 0 (Rbsi j))
      (Measure.pi fun j ↦ properComplexGaussianMeasure 0 (Rbsi j)) := by
  let φ (j : Fin K) (v : Fin M → ℂ) : Fin M → ℂ := if j = i then -v else v
  have hmp (j : Fin K) : MeasurePreserving (φ j)
      (properComplexGaussianMeasure 0 (Rbsi j)) (properComplexGaussianMeasure 0 (Rbsi j)) := by
    by_cases hj : j = i
    · simpa only [φ, hj, ↓reduceIte] using measurePreserving_neg_gaussian (Rbsi j)
    · rw [show φ j = id from funext fun v ↦ by simp [φ, hj]]
      exact MeasurePreserving.id (properComplexGaussianMeasure 0 (Rbsi j))
  exact MeasureTheory.measurePreserving_pi _ _ hmp

theorem measurePreserving_conj_stdComplexGaussian (ι : Type*) [Fintype ι] [DecidableEq ι] :
    MeasurePreserving (fun z : ι → ℂ ↦ star z)
      (properComplexGaussianMeasure 0 1) (properComplexGaussianMeasure 0 1) := by
  let J : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks 1 0 0 (-1)
  have hS : (complexGaussianRealCovariance (1 : Matrix ι ι ℂ)).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff _).mpr Matrix.PosSemidef.one
  have hcov : J * complexGaussianRealCovariance (1 : Matrix ι ι ℂ) * Jᵀ =
      complexGaussianRealCovariance 1 := by
    ext a b; simp only [J, complexGaussianRealCovariance_def, Matrix.realify_one, Matrix.mul_smul,
      Matrix.mul_apply, Matrix.transpose_apply]
    rcases a with a | a <;> rcases b with b | b <;> simp [Matrix.one_apply]
  have hJ (x : EuclideanSpace ℝ (ι ⊕ ι)) : (TauCeti.complexToRealEuclidean ι).symm
      (J.toEuclideanLin x) = star ((TauCeti.complexToRealEuclidean ι).symm x) := by
    ext i; apply Complex.ext <;>
      simp [J, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.fromBlocks, Matrix.one_apply]
  refine ⟨by fun_prop, ?_⟩
  have hm := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι)) hS J 0
  simp only [LinearMap.map_zero, add_zero, hcov] at hm
  rw [properComplexGaussianMeasure_def, Measure.map_map (by fun_prop) (by fun_prop),
    show TauCeti.complexToRealEuclidean ι 0 = 0 from map_zero _]
  nth_rw 2 [← hm]; rw [Measure.map_map (by fun_prop) (by fun_prop)]
  exact congr_arg (fun f ↦ (multivariateGaussian 0 (complexGaussianRealCovariance 1)).map f)
    (funext fun x ↦ (hJ x).symm)

theorem measurePreserving_neg_row_stdComplexGaussian {K d : ℕ} (i : Fin K) :
    MeasurePreserving (fun (z : Fin K × Fin d → ℂ) (p : Fin K × Fin d) ↦
        if p.1 = i then -z p else z p)
      (properComplexGaussianMeasure 0 1) (properComplexGaussianMeasure 0 1) := by
  let D : Matrix (Fin K × Fin d) (Fin K × Fin d) ℂ :=
    Matrix.diagonal fun p ↦ if p.1 = i then (-1 : ℂ) else 1
  have hDcov : D * (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℂ) * Dᴴ = 1 := by
    ext a b; by_cases hab : a = b
    · subst hab; by_cases ha : a.1 = i <;> simp [D, ha]
    · simp [D, hab]
  let P0 := properComplexGaussianMeasure (0 : Fin K × Fin d → ℂ) 1
  have hl := (MeasurePreserving.id P0).hasLaw.affine_properComplexGaussianMeasure
    Matrix.PosSemidef.one D 0
  rw [Matrix.mulVec_zero, add_zero, hDcov] at hl
  simp_rw [show ∀ z : Fin K × Fin d → ℂ, D *ᵥ z + 0 = fun p ↦ if p.1 = i then -z p else z p
    from fun z ↦ by ext p; simp [D, Matrix.mulVec_diagonal]] at hl
  exact ⟨by fun_prop, hl.map_eq⟩

theorem integral_eq_zero_of_measurePreserving_neg {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {τ : Ω → Ω}
    (hτ : MeasurePreserving τ P P) {f : Ω → E} (hf : AEStronglyMeasurable f P)
    (hodd : ∀ ω, f (τ ω) = -f ω) : ∫ ω, f ω ∂P = 0 := by
  have hneg : ∫ ω, f ω ∂P = -∫ ω, f ω ∂P := by
    calc ∫ ω, f ω ∂P = ∫ ω, (f ∘ τ) ω ∂P := ((hτ.hasLaw).integral_comp hf).symm
      _ = ∫ ω, -f ω ∂P := by simp_rw [Function.comp_apply, hodd]
      _ = -∫ ω, f ω ∂P := integral_neg f
  exact (smul_eq_zero.mp (by rw [two_smul, add_eq_zero_iff_eq_neg]; exact hneg :
    (2 : ℝ) • ∫ ω, f ω ∂P = 0)).resolve_left two_ne_zero

theorem integral_norm_sq_add_of_measurePreserving {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {τ : Ω → Ω} (hτ : MeasurePreserving τ P P) {f g : Ω → ℂ}
    (hf : AllMomentsLp P f) (hg : AllMomentsLp P g)
    (hcross : ∀ ω, (f (τ ω) * star (g (τ ω))).re = -(f ω * star (g ω)).re) :
    ∫ ω, ‖f ω + g ω‖ ^ 2 ∂P = (∫ ω, ‖f ω‖ ^ 2 ∂P) + ∫ ω, ‖g ω‖ ^ 2 ∂P := by
  have hpt (ω : Ω) : ‖f ω + g ω‖ ^ 2 =
      (‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) + 2 * (f ω * star (g ω)).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, RCLike.star_def, Complex.conj_re, Complex.conj_im]; ring
  have ic := (hf.mul hg.conj).integrable_re; simp_rw [hpt]
  rw [integral_add (f := fun ω ↦ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) (g := fun ω ↦ 2 * (f ω * star (g ω)).re)
      (hf.integrable_norm_sq.add hg.integrable_norm_sq) (ic.const_mul 2),
    integral_add (f := fun ω ↦ ‖f ω‖ ^ 2) (g := fun ω ↦ ‖g ω‖ ^ 2)
      hf.integrable_norm_sq hg.integrable_norm_sq,
    integral_const_mul, integral_eq_zero_of_measurePreserving_neg hτ ic.aestronglyMeasurable hcross,
    mul_zero, add_zero]

theorem hasLaw_slice_stdComplexGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K m : ℕ} {Z : Ω → Fin K × Fin m → ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 1) P) (k : Fin K) :
    HasLaw (fun ω (j : Fin m) ↦ Z ω (k, j)) (properComplexGaussianMeasure 0 1) P := by
  have h := hZ.comp_properComplexGaussianMeasure Matrix.PosSemidef.one (fun j : Fin m ↦ (k, j))
  have h1 : (1 : Matrix (Fin K × Fin m) (Fin K × Fin m) ℂ).submatrix
      (fun j : Fin m ↦ (k, j)) (fun j : Fin m ↦ (k, j)) = 1 := by
    ext i j; simp [Matrix.submatrix, Matrix.one_apply]
  simpa only [show (0 : Fin K × Fin m → ℂ) ∘ (fun j : Fin m ↦ (k, j)) = 0 from rfl, h1,
    Function.comp_def] using h

/-! ### 3. General Complex Gaussian Quadratic, Norm-Squared, and Matrix Trace Moments -/

theorem integral_norm_sq_ofReal_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf1 : Integrable f P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) (μ : ℝ) :
    ∫ ω, ‖((f ω : ℂ) - (μ : ℂ))‖ ^ 2 ∂P = (∫ ω, f ω ^ 2 ∂P) - 2 * μ * (∫ ω, f ω ∂P) + μ ^ 2 := by
  have hpt (ω : Ω) : ‖((f ω : ℂ) - (μ : ℂ))‖ ^ 2 = (f ω ^ 2 - 2 * μ * f ω) + μ ^ 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  simp_rw [hpt]
  rw [integral_add (f := fun ω ↦ f ω ^ 2 - 2 * μ * f ω) (g := fun _ ↦ μ ^ 2)
      (hf2.sub (hf1.const_mul (2 * μ))) (integrable_const _),
    integral_sub hf2 (hf1.const_mul (2 * μ)), integral_const_mul, integral_const, probReal_univ,
    one_smul]

theorem integral_norm_sq_star_dotProduct_of_cov {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Ω → Fin n → ℂ} {C : Matrix (Fin n) (Fin n) ℂ}
    (hint : ∀ i j, Integrable (fun ω ↦ X ω i * star (X ω j)) P)
    (hcov : ∀ i j, ∫ ω, X ω i * star (X ω j) ∂P = C i j) (u : Fin n → ℂ) :
    ∫ ω, ‖star (X ω) ⬝ᵥ u‖ ^ 2 ∂P = (star u ⬝ᵥ (C *ᵥ u)).re := by
  have hpt (ω : Ω) : ‖star (X ω) ⬝ᵥ u‖ ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n, (star (u i) * u j) * (X ω i * star (X ω j))).re := by
    rw [← Complex.ofReal_re (‖star (X ω) ⬝ᵥ u‖ ^ 2), ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj, ← RCLike.star_def]; congr 1
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_row (i : Fin n) := integrable_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul
    (star (u i) * u j)
  simp_rw [hpt]
  rw [show (∫ ω, (∑ i : Fin n, ∑ j : Fin n, (star (u i) * u j) * (X ω i * star (X ω j))).re ∂P) =
      (∫ ω, ∑ i : Fin n, ∑ j : Fin n, (star (u i) * u j) * (X ω i * star (X ω j)) ∂P).re from
      by simpa only [RCLike.re_eq_complex_re] using
        integral_re (integrable_finsetSum Finset.univ fun i _ ↦ hint_row i),
    integral_finsetSum Finset.univ fun i _ ↦ hint_row i]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ (hint _ j).const_mul _,
    integral_const_mul, hcov]
  congr 1; simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem integral_norm_sq_star_dotProduct_properComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {X : Ω → Fin n → ℂ}
    {C : Matrix (Fin n) (Fin n) ℂ} (hX : HasLaw X (properComplexGaussianMeasure 0 C) P)
    (hC : C.PosSemidef) (u : Fin n → ℂ) :
    ∫ ω, ‖star (X ω) ⬝ᵥ u‖ ^ 2 ∂P = (star u ⬝ᵥ (C *ᵥ u)).re :=
  integral_norm_sq_star_dotProduct_of_cov
    (fun i j ↦ hX.integrable_mul_conj_properComplexGaussianMeasure_zero i j)
    (fun i j ↦ hX.integral_mul_conj_properComplexGaussianMeasure_zero hC i j) u

theorem integral_vecNormSq_properComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {X : Ω → Fin n → ℂ}
    {C : Matrix (Fin n) (Fin n) ℂ} (hX : HasLaw X (properComplexGaussianMeasure 0 C) P)
    (hC : C.PosSemidef) : ∫ ω, vecNormSq (X ω) ∂P = (C.trace).re := by
  have hint := hX.integrable_star_dotProduct_mulVec_properComplexGaussianMeasure 1
  have hval := hX.integral_star_dotProduct_mulVec_properComplexGaussianMeasure hC 1
  simp_rw [show ∀ ω, star (X ω) ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ X ω) =
    (vecNormSq (X ω) : ℂ) from fun ω ↦ by rw [Matrix.one_mulVec, ← ofReal_vecNormSq]] at hint hval
  have hre := congrArg Complex.re hval
  rw [← RCLike.re_eq_complex_re, ← integral_re hint, RCLike.re_eq_complex_re] at hre
  simpa only [Complex.ofReal_re, Matrix.one_mul] using hre

theorem integral_vecNormSq_sq_properComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {X : Ω → Fin n → ℂ}
    {C : Matrix (Fin n) (Fin n) ℂ} (hX : HasLaw X (properComplexGaussianMeasure 0 C) P)
    (hC : C.PosSemidef) :
    ∫ ω, vecNormSq (X ω) ^ 2 ∂P = ((C.trace).re) ^ 2 + ((C * C).trace).re := by
  have hint2 := hX.integrable_mul_star_dotProduct_mulVec_properComplexGaussianMeasure 1 1
  have hpt2 (ω : Ω) : ((star (X ω) ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ X ω)) *
      (star (X ω) ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ X ω))).re = vecNormSq (X ω) ^ 2 := by
    simp only [Matrix.one_mulVec, ← ofReal_vecNormSq, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
  have hre := congrArg Complex.re
    (hX.integral_mul_star_dotProduct_mulVec_properComplexGaussianMeasure hC 1 1)
  rw [← RCLike.re_eq_complex_re, ← integral_re hint2, RCLike.re_eq_complex_re] at hre
  simp_rw [hpt2] at hre
  rw [hre, Matrix.one_mul, ← ofReal_re_trace_of_posSemidef hC,
    ← ofReal_re_trace_mul_of_posSemidef hC hC]; simp [sq]

theorem integral_self_inner_var_properComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} [IsProbabilityMeasure P]
    {X : Ω → Fin n → ℂ} {C : Matrix (Fin n) (Fin n) ℂ}
    (hX : HasLaw X (properComplexGaussianMeasure 0 C) P) (hC : C.PosSemidef) :
    ∫ ω, ‖star (X ω) ⬝ᵥ X ω - (∫ ω', star (X ω') ⬝ᵥ X ω' ∂P)‖ ^ 2 ∂P = ((C * C).trace).re := by
  have hmean : ∫ ω', star (X ω') ⬝ᵥ X ω' ∂P = ((C.trace).re : ℂ) := by
    have h1 := hX.integral_star_dotProduct_mulVec_properComplexGaussianMeasure hC 1
    rw [Matrix.one_mul] at h1
    simpa only [Matrix.one_mulVec] using h1.trans (ofReal_re_trace_of_posSemidef hC).symm
  have hint1 : Integrable (fun ω ↦ vecNormSq (X ω)) P := by
    have h := (hX.integrable_star_dotProduct_mulVec_properComplexGaussianMeasure 1).re
    simpa only [Matrix.one_mulVec, ← ofReal_vecNormSq, RCLike.re_eq_complex_re,
      Complex.ofReal_re] using h
  have hint2 : Integrable (fun ω ↦ vecNormSq (X ω) ^ 2) P := by
    have h := (hX.integrable_mul_star_dotProduct_mulVec_properComplexGaussianMeasure 1 1).re
    simpa only [Matrix.one_mulVec, ← ofReal_vecNormSq, ← Complex.ofReal_mul,
      RCLike.re_eq_complex_re, Complex.ofReal_re, sq] using h
  simp_rw [hmean, ← ofReal_vecNormSq]
  rw [integral_norm_sq_ofReal_sub hint1 hint2, integral_vecNormSq_properComplexGaussian hX hC,
    integral_vecNormSq_sq_properComplexGaussian hX hC]; ring

private lemma integral_trace_mul_conjTranspose_stdComplexGaussianMatrix
    {m n Ω : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Matrix m n ℂ}
    (hZ : HasLaw (fun ω (p : m × n) ↦ Z ω p.1 p.2) (properComplexGaussianMeasure 0 1) P)
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    ∫ ω, (A * Z ω * B * (Z ω)ᴴ).trace ∂P = A.trace * B.trace := by
  have hexp (ω : Ω) : (A * Z ω * B * (Z ω)ᴴ).trace =
      ∑ r : m, star (Aᴴ *ᵥ Pi.single r 1) ⬝ᵥ ((Z ω * B * (Z ω)ᴴ) *ᵥ Pi.single r 1) := by
    have htr (r : m) : star (Aᴴ *ᵥ Pi.single r 1) ⬝ᵥ ((Z ω * B * (Z ω)ᴴ) *ᵥ Pi.single r 1) =
        (A * (Z ω * B * (Z ω)ᴴ)) r r := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply, star_star,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Matrix.mul_apply, Finset.sum_mul]
    simp_rw [htr]; simp only [Matrix.trace, Matrix.diag, Matrix.mul_assoc]
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp), integral_finsetSum _ fun r _ ↦
    hZ.integrable_mul_mul_conjTranspose_dotProduct_stdComplexGaussianMatrix B _ (Pi.single r 1)]
  simp_rw [hZ.integral_mul_mul_conjTranspose_dotProduct_stdComplexGaussianMatrix B,
    show ∀ r : m, star (Aᴴ *ᵥ Pi.single r 1) ⬝ᵥ Pi.single r 1 = A r r from
      fun r ↦ by simp [dotProduct, Pi.single_apply], mul_comm B.trace]
  rw [← Finset.sum_mul]; rfl

theorem corrRayleighMatrix_sandwich {m n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (Rleft : Matrix (Fin m) (Fin m) ℂ) (Rright : Matrix (Fin n) (Fin n) ℂ)
    (Z : Matrix (Fin m) (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    corrRayleighMatrix β Rleft Z Rright * M * (corrRayleighMatrix β Rleft Z Rright)ᴴ =
      (β : ℂ) • (CFC.sqrt Rleft *
        (Z * (CFC.sqrt Rright * M * CFC.sqrt Rright) * Zᴴ) * CFC.sqrt Rleft) := by
  simp only [corrRayleighMatrix_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (sqrt_isHermitian Rleft).eq,
    (sqrt_isHermitian Rright).eq, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hβ,
    Matrix.mul_assoc]

private lemma trace_sqrt_sandwich_mul {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (hR : R.PosSemidef) (M₁ M₂ : Matrix (Fin n) (Fin n) ℂ) :
    ((CFC.sqrt R * M₁ * CFC.sqrt R) * (CFC.sqrt R * M₂ * CFC.sqrt R)).trace =
      ((R * M₁) * (R * M₂)).trace := by
  rw [show (CFC.sqrt R * M₁ * CFC.sqrt R) * (CFC.sqrt R * M₂ * CFC.sqrt R) = CFC.sqrt R *
      (M₁ * (CFC.sqrt R * CFC.sqrt R) * M₂) * CFC.sqrt R by simp only [Matrix.mul_assoc],
    sqrt_mul_self_of_posSemidef hR, hR.trace_sqrt_mul_mul_sqrt, Matrix.trace_mul_comm _ R]
  simp only [Matrix.mul_assoc]

theorem integral_trace_mul_corrRayleighMatrix_sandwich
    {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fin m × Fin n → ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 1) P) {β : ℝ} (hβ : 0 ≤ β)
    {Rleft : Matrix (Fin m) (Fin m) ℂ} (hL : Rleft.PosSemidef)
    {Rright : Matrix (Fin n) (Fin n) ℂ} (hR : Rright.PosSemidef)
    (A : Matrix (Fin m) (Fin m) ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    ∫ ω, (A * (corrRayleighMatrix β Rleft (Matrix.of fun a b ↦ Z ω (a, b)) Rright * M *
        (corrRayleighMatrix β Rleft (Matrix.of fun a b ↦ Z ω (a, b)) Rright)ᴴ)).trace ∂P =
      (β : ℂ) * (A * Rleft).trace * (Rright * M).trace := by
  let B := CFC.sqrt Rright * M * CFC.sqrt Rright
  let Zm (ω : Ω) : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun a b ↦ Z ω (a, b)
  have hpt (ω : Ω) : (A * (corrRayleighMatrix β Rleft (Zm ω) Rright * M *
        (corrRayleighMatrix β Rleft (Zm ω) Rright)ᴴ)).trace =
      (β : ℂ) * ((CFC.sqrt Rleft * A * CFC.sqrt Rleft) * Zm ω * B * (Zm ω)ᴴ).trace := by
    rw [corrRayleighMatrix_sandwich hβ Rleft Rright (Zm ω) M, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul]; congr 1
    rw [show A * (CFC.sqrt Rleft * (Zm ω * B * (Zm ω)ᴴ) * CFC.sqrt Rleft) =
        (A * (CFC.sqrt Rleft * (Zm ω * B * (Zm ω)ᴴ))) * CFC.sqrt Rleft by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    integral_trace_mul_conjTranspose_stdComplexGaussianMatrix hZ (Z := Zm)
      (CFC.sqrt Rleft * A * CFC.sqrt Rleft) B,
    hR.trace_sqrt_mul_mul_sqrt M, Matrix.trace_mul_comm M Rright,
    Matrix.trace_mul_comm (CFC.sqrt Rleft * A) (CFC.sqrt Rleft), ← Matrix.mul_assoc,
    sqrt_mul_self_of_posSemidef hL, Matrix.trace_mul_comm Rleft A, mul_assoc]

theorem integral_norm_sq_dotProduct_corrRayleighMatrix_conjTranspose
    {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fin m × Fin n → ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 1) P) {β : ℝ} (hβ : 0 ≤ β)
    {Rleft : Matrix (Fin m) (Fin m) ℂ} (hL : Rleft.PosSemidef)
    {Rright : Matrix (Fin n) (Fin n) ℂ} (hR : Rright.PosSemidef)
    (y : Fin n → ℂ) (x : Fin m → ℂ) :
    ∫ ω, ‖star y ⬝ᵥ
        ((corrRayleighMatrix β Rleft (Matrix.of fun a b ↦ Z ω (a, b)) Rright)ᴴ *ᵥ x)‖ ^ 2 ∂P =
      β * (star y ⬝ᵥ (Rright *ᵥ y)).re * (star x ⬝ᵥ (Rleft *ᵥ x)).re := by
  let _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let A : Matrix (Fin m) (Fin m) ℂ := Matrix.vecMulVec x (star x)
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.vecMulVec y (star y)
  let Zm (ω : Ω) : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun a b ↦ Z ω (a, b)
  let H (ω : Ω) := corrRayleighMatrix β Rleft (Zm ω) Rright
  have hpt (ω : Ω) : ‖star y ⬝ᵥ ((H ω)ᴴ *ᵥ x)‖ ^ 2 = ((A * (H ω * M * (H ω)ᴴ)).trace).re := by
    have hconj : star y ⬝ᵥ ((H ω)ᴴ *ᵥ x) = star (star x ⬝ᵥ (H ω *ᵥ y)) := by
      rw [star_dotProduct, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
        ← Matrix.dotProduct_mulVec]
    have hHM : H ω * M * (H ω)ᴴ = Matrix.vecMulVec (H ω *ᵥ y) (star (H ω *ᵥ y)) := by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_conjTranspose, star_star]
    rw [← Complex.ofReal_re (‖star y ⬝ᵥ ((H ω)ᴴ *ᵥ x)‖ ^ 2), ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj, ← RCLike.star_def, hconj, star_star, hHM]
    simp only [A, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul,
      smul_eq_mul, mul_comm (star x ⬝ᵥ (H ω *ᵥ y))]
    rw [star_dotProduct, star_star, dotProduct_comm]
  have hint : Integrable (fun ω ↦ (A * (H ω * M * (H ω)ᴴ)).trace) P := by
    have hH := allMomentsLpMat_corrRayleigh hZ β Rleft Rright
    exact ((allMomentsLpMat_const A).mul ((hH.mul (allMomentsLpMat_const M)).mul
      hH.conjTranspose)).trace.integrable
  have hA : (A * Rleft).trace = ((star x ⬝ᵥ (Rleft *ᵥ x)).re : ℂ) := by
    rw [← ofReal_re_trace_mul_of_posSemidef (Matrix.posSemidef_vecMulVec_self_star x) hL,
      Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm,
      ← Matrix.dotProduct_mulVec, ← hL.isHermitian.eq]
  have hM : (Rright * M).trace = ((star y ⬝ᵥ (Rright *ᵥ y)).re : ℂ) := by
    rw [← ofReal_re_trace_mul_of_posSemidef hR (Matrix.posSemidef_vecMulVec_self_star y),
      Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rw [show (fun ω ↦ ‖star y ⬝ᵥ ((H ω)ᴴ *ᵥ x)‖ ^ 2) = fun ω ↦ ((A * (H ω * M * (H ω)ᴴ)).trace).re
      from funext hpt,
    show (∫ ω, ((A * (H ω * M * (H ω)ᴴ)).trace).re ∂P) =
      (∫ ω, (A * (H ω * M * (H ω)ᴴ)).trace ∂P).re from
      by simpa only [RCLike.re_eq_complex_re] using integral_re hint,
    integral_trace_mul_corrRayleighMatrix_sandwich hZ hβ hL hR A M, hA, hM,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]; ring

theorem integral_mul_trace_corrRayleighMatrix_sandwich
    {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fin m × Fin n → ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 1) P) {β : ℝ} (hβ : 0 ≤ β)
    {Rleft : Matrix (Fin m) (Fin m) ℂ} (hL : Rleft.PosSemidef)
    {Rright : Matrix (Fin n) (Fin n) ℂ} (hR : Rright.PosSemidef) (M : Matrix (Fin n) (Fin n) ℂ) :
    ∫ ω, (corrRayleighMatrix β Rleft (Matrix.of fun a b ↦ Z ω (a, b)) Rright * M *
        (corrRayleighMatrix β Rleft (Matrix.of fun a b ↦ Z ω (a, b)) Rright)ᴴ).trace ^ 2 ∂P =
      (β : ℂ) ^ 2 * (Rleft.trace ^ 2 * (Rright * M).trace ^ 2 +
        (Rleft * Rleft).trace * ((Rright * M) * (Rright * M)).trace) := by
  let B := CFC.sqrt Rright * M * CFC.sqrt Rright
  let Zm (ω : Ω) : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun a b ↦ Z ω (a, b)
  have hpt (ω : Ω) : (corrRayleighMatrix β Rleft (Zm ω) Rright * M *
        (corrRayleighMatrix β Rleft (Zm ω) Rright)ᴴ).trace ^ 2 =
      (β : ℂ) ^ 2 * ((Rleft * Zm ω * B * (Zm ω)ᴴ).trace *
        (Rleft * Zm ω * B * (Zm ω)ᴴ).trace) := by
    rw [corrRayleighMatrix_sandwich hβ Rleft Rright (Zm ω) M, Matrix.trace_smul, smul_eq_mul,
      mul_pow, ← sq (Rleft * Zm ω * B * (Zm ω)ᴴ).trace]; congr 2
    rw [Matrix.trace_mul_comm (CFC.sqrt Rleft * (Zm ω * B * (Zm ω)ᴴ)), ← Matrix.mul_assoc,
      sqrt_mul_self_of_posSemidef hL, Matrix.mul_assoc]; simp only [B, Matrix.mul_assoc]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    hZ.integral_mul_trace_stdComplexGaussianMatrix (Z := Zm) Rleft Rleft B B,
    hR.trace_sqrt_mul_mul_sqrt M, Matrix.trace_mul_comm M Rright,
    trace_sqrt_sandwich_mul hR M M, sq Rleft.trace, sq ((Rright * M).trace)]; ring

theorem integral_trace_sandwich_mul_sandwich_corrRayleighMatrix
    {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fin m × Fin n → ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 1) P) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    {Rleft : Matrix (Fin m) (Fin m) ℂ} (hL : Rleft.PosSemidef)
    {Rright : Matrix (Fin n) (Fin n) ℂ} (hR : Rright.PosSemidef)
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℂ) :
    ∫ ω, ((corrRayleighMatrix β₁ Rleft (Matrix.of fun a b ↦ Z ω (a, b)) Rright * M₁ *
          (corrRayleighMatrix β₁ Rleft (Matrix.of fun a b ↦ Z ω (a, b)) Rright)ᴴ) *
        (corrRayleighMatrix β₂ Rleft (Matrix.of fun a b ↦ Z ω (a, b)) Rright * M₂ *
          (corrRayleighMatrix β₂ Rleft (Matrix.of fun a b ↦ Z ω (a, b)) Rright)ᴴ)).trace ∂P =
      ((β₁ * β₂ : ℝ) : ℂ) * ((Rleft * Rleft).trace * (Rright * M₁).trace * (Rright * M₂).trace +
        Rleft.trace * Rleft.trace * ((Rright * M₁) * (Rright * M₂)).trace) := by
  let B₁ := CFC.sqrt Rright * M₁ * CFC.sqrt Rright
  let B₂ := CFC.sqrt Rright * M₂ * CFC.sqrt Rright
  let Zm (ω : Ω) : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun a b ↦ Z ω (a, b)
  have hpt (ω : Ω) : ((corrRayleighMatrix β₁ Rleft (Zm ω) Rright * M₁ *
          (corrRayleighMatrix β₁ Rleft (Zm ω) Rright)ᴴ) *
        (corrRayleighMatrix β₂ Rleft (Zm ω) Rright * M₂ *
          (corrRayleighMatrix β₂ Rleft (Zm ω) Rright)ᴴ)).trace =
      ((β₁ * β₂ : ℝ) : ℂ) * (Rleft * Zm ω * B₁ * (Zm ω)ᴴ * Rleft * Zm ω * B₂ * (Zm ω)ᴴ).trace := by
    rw [corrRayleighMatrix_sandwich hβ₁ Rleft Rright (Zm ω) M₁,
      corrRayleighMatrix_sandwich hβ₂ Rleft Rright (Zm ω) M₂, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_mul]; congr 1
    rw [show (CFC.sqrt Rleft * (Zm ω * B₁ * (Zm ω)ᴴ) * CFC.sqrt Rleft) *
          (CFC.sqrt Rleft * (Zm ω * B₂ * (Zm ω)ᴴ) * CFC.sqrt Rleft) =
        CFC.sqrt Rleft * ((Zm ω * B₁ * (Zm ω)ᴴ * (CFC.sqrt Rleft * CFC.sqrt Rleft)) *
          (Zm ω * B₂ * (Zm ω)ᴴ * CFC.sqrt Rleft)) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm (CFC.sqrt Rleft),
      show ((Zm ω * B₁ * (Zm ω)ᴴ * (CFC.sqrt Rleft * CFC.sqrt Rleft)) *
          (Zm ω * B₂ * (Zm ω)ᴴ * CFC.sqrt Rleft)) * CFC.sqrt Rleft =
        Zm ω * B₁ * (Zm ω)ᴴ * (CFC.sqrt Rleft * CFC.sqrt Rleft) * Zm ω * B₂ * (Zm ω)ᴴ *
          (CFC.sqrt Rleft * CFC.sqrt Rleft) by simp only [Matrix.mul_assoc],
      sqrt_mul_self_of_posSemidef hL, Matrix.trace_mul_comm _ Rleft]
    simp only [Matrix.mul_assoc]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    hZ.integral_trace_four_stdComplexGaussianMatrix (Z := Zm) Rleft Rleft B₁ B₂,
    hR.trace_sqrt_mul_mul_sqrt M₁, hR.trace_sqrt_mul_mul_sqrt M₂,
    Matrix.trace_mul_comm M₁ Rright, Matrix.trace_mul_comm M₂ Rright,
    trace_sqrt_sandwich_mul hR M₁ M₂]

/-! ### 4. Conditional Channel Covariances, Effective Moments, and MRT Normalizations -/

theorem allMomentsLpVec_fastFadingEffBS {M N Q K : ℕ} (βBk : Fin K → ℝ) (βBS : ℝ)
    (βSk : Fin K → ℝ) (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (k : Fin K) :
    AllMomentsLpVec (fastFadingMeasure M N Q K) (fastFadingEffBS βBk βBS βSk Rbs Rris Φ w k) := by
  have hm := (allMomentsLpVec_corrRayleigh
      (hasLaw_slice_stdComplexGaussian (hasLaw_fastFading_zB M N Q K) k) (βBk k) Rbs).add
    (((allMomentsLpMat_corrRayleigh (hasLaw_fastFading_ZBS M N Q K) βBS Rbs Rris).mul
      (allMomentsLpMat_const (Φ (w k)))).mulVec (allMomentsLpVec_corrRayleigh
        (hasLaw_slice_stdComplexGaussian (hasLaw_fastFading_zS M N Q K) k) (βSk k) Rris))
  intro m; simpa only [fastFadingEffBS_def, effChannelBS_def, fastFadingHBS_def] using hm m

theorem allMomentsLpVec_fastFadingEffRS {M N Q K : ℕ} (βRk : Fin K → ℝ) (βSR : ℝ)
    (βSk : Fin K → ℝ) (Rr : Matrix (Fin Q) (Fin Q) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (k : Fin K) :
    AllMomentsLpVec (fastFadingMeasure M N Q K) (fastFadingEffRS βRk βSR βSk Rr Rris Φ w k) := by
  have hm := (allMomentsLpVec_corrRayleigh
      (hasLaw_slice_stdComplexGaussian (hasLaw_fastFading_zR M N Q K) k) (βRk k) Rr).add
    (((allMomentsLpMat_corrRayleigh (hasLaw_fastFading_ZSR M N Q K) βSR Rris Rr).conjTranspose.mul
      (allMomentsLpMat_const (Φ (w k)))).mulVec (allMomentsLpVec_corrRayleigh
        (hasLaw_slice_stdComplexGaussian (hasLaw_fastFading_zS M N Q K) k) (βSk k) Rris))
  intro q; simpa only [fastFadingEffRS_def, effChannelRS_def, fastFadingHSR_def] using hm q

private lemma measurePreserving_neg_vectors (M N Q K : ℕ) :
    MeasurePreserving (fun ω : FastFadingSample M N Q K ↦
      (ω.1, -ω.2.1, -ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, -ω.2.2.2.2.2))
      (fastFadingMeasure M N Q K) (fastFadingMeasure M N Q K) := by
  rw [fastFadingMeasure_def]
  exact (MeasurePreserving.id _).prod ((measurePreserving_neg_gaussian 1).prod
    ((measurePreserving_neg_gaussian 1).prod ((MeasurePreserving.id _).prod
      ((MeasurePreserving.id _).prod (measurePreserving_neg_gaussian 1)))))

/-- Under `fastFadingMeasure M N Q K`, `fastFadingEffBS` has zero mean (`L229`). -/
theorem integral_fastFadingEffBS_eq_zero {M N Q K : ℕ} (βBk : Fin K → ℝ) (βBS : ℝ)
    (βSk : Fin K → ℝ) (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (k : Fin K) :
    (∫ ω, fastFadingEffBS βBk βBS βSk Rbs Rris Φ w k ω ∂fastFadingMeasure M N Q K) = 0 := by
  refine integral_eq_zero_of_measurePreserving_neg (measurePreserving_neg_vectors M N Q K)
    (aestronglyMeasurable_iff_aemeasurable.mpr (aemeasurable_pi_iff.mpr fun m ↦
      (allMomentsLpVec_fastFadingEffBS βBk βBS βSk Rbs Rris Φ w k m).integrable
        |>.aestronglyMeasurable.aemeasurable)) fun ω ↦ ?_
  simp only [fastFadingEffBS_def, effChannelBS_def, fastFadingHBS_def, corrRayleighVec_def,
    show (fun m ↦ (-ω.2.1) (k, m)) = -fun m ↦ ω.2.1 (k, m) from rfl,
    show (fun n ↦ (-ω.2.2.1) (k, n)) = -fun n ↦ ω.2.2.1 (k, n) from rfl,
    Matrix.mulVec_neg, smul_neg, neg_add_rev, add_comm]

/-- Under `fastFadingMeasure M N Q K`, `fastFadingEffRS` has zero mean (`L229`). -/
theorem integral_fastFadingEffRS_eq_zero {M N Q K : ℕ} (βRk : Fin K → ℝ) (βSR : ℝ)
    (βSk : Fin K → ℝ) (Rr : Matrix (Fin Q) (Fin Q) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (k : Fin K) :
    (∫ ω, fastFadingEffRS βRk βSR βSk Rr Rris Φ w k ω ∂fastFadingMeasure M N Q K) = 0 := by
  refine integral_eq_zero_of_measurePreserving_neg (measurePreserving_neg_vectors M N Q K)
    (aestronglyMeasurable_iff_aemeasurable.mpr (aemeasurable_pi_iff.mpr fun q ↦
      (allMomentsLpVec_fastFadingEffRS βRk βSR βSk Rr Rris Φ w k q).integrable
        |>.aestronglyMeasurable.aemeasurable)) fun ω ↦ ?_
  simp only [fastFadingEffRS_def, effChannelRS_def, fastFadingHSR_def, corrRayleighVec_def,
    show (fun q ↦ (-ω.2.2.2.2.2) (k, q)) = -fun q ↦ ω.2.2.2.2.2 (k, q) from rfl,
    show (fun n ↦ (-ω.2.2.1) (k, n)) = -fun n ↦ ω.2.2.1 (k, n) from rfl,
    Matrix.mulVec_neg, smul_neg, neg_add_rev, add_comm]

private def elemMat {m : ℕ} (s r : Fin m) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun p q ↦ if p = s ∧ q = r then 1 else 0
private lemma trace_elemMat_mul {m : ℕ} (s r : Fin m) (W : Matrix (Fin m) (Fin m) ℂ) :
    (elemMat s r * W).trace = W r s := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, elemMat, ite_and]

/-- Conditional BS-to-RIS-to-UE coupling matrix `\mathbf{G}_k(\mathbf{Z}_{BS})`. -/
def condG {M N K : ℕ} (βBS : ℝ) (Rbs : Matrix (Fin M) (Fin M) ℂ)
    (Rris : Matrix (Fin N) (Fin N) ℂ) (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → RisRegion) (k : Fin K) (Z : Fin M × Fin N → ℂ) : Matrix (Fin M) (Fin N) ℂ :=
  corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ Z (a, b)) Rris * Φ (w k)
theorem condG_def {M N K : ℕ} (βBS : ℝ) (Rbs : Matrix (Fin M) (Fin M) ℂ)
    (Rris : Matrix (Fin N) (Fin N) ℂ) (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → RisRegion) (k : Fin K) (Z : Fin M × Fin N → ℂ) :
    condG βBS Rbs Rris Φ w k Z =
      corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ Z (a, b)) Rris * Φ (w k) := by rfl

/-- Conditional covariance of `\mathbf{h}_{BSk}` given `\mathbf{Z}_{BS}`. -/
def condCovBSk {M N K : ℕ} (βBk : Fin K → ℝ) (βBS : ℝ) (βSk : Fin K → ℝ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (k : Fin K)
    (Z : Fin M × Fin N → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  (βBk k : ℂ) • Rbs +
    (βSk k : ℂ) • (condG βBS Rbs Rris Φ w k Z * Rris * (condG βBS Rbs Rris Φ w k Z)ᴴ)
theorem condCovBSk_def {M N K : ℕ} (βBk : Fin K → ℝ) (βBS : ℝ) (βSk : Fin K → ℝ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (k : Fin K)
    (Z : Fin M × Fin N → ℂ) :
    condCovBSk βBk βBS βSk Rbs Rris Φ w k Z = (βBk k : ℂ) • Rbs +
      (βSk k : ℂ) • (condG βBS Rbs Rris Φ w k Z * Rris * (condG βBS Rbs Rris Φ w k Z)ᴴ) := by rfl

/-- Conditional effective channel `\mathbf{h}_{BSk}` for fixed `\mathbf{Z}_{BS}`. -/
def effBSCond {M N K : ℕ} (βBk : Fin K → ℝ) (βBS : ℝ) (βSk : Fin K → ℝ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (k : Fin K)
    (Z : Fin M × Fin N → ℂ) (p : (Fin M → ℂ) × (Fin N → ℂ)) : Fin M → ℂ :=
  corrRayleighVec (βBk k) Rbs p.1 +
    condG βBS Rbs Rris Φ w k Z *ᵥ corrRayleighVec (βSk k) Rris p.2
theorem effBSCond_def {M N K : ℕ} (βBk : Fin K → ℝ) (βBS : ℝ) (βSk : Fin K → ℝ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (k : Fin K)
    (Z : Fin M × Fin N → ℂ) (p : (Fin M → ℂ) × (Fin N → ℂ)) :
    effBSCond βBk βBS βSk Rbs Rris Φ w k Z p = corrRayleighVec (βBk k) Rbs p.1 +
      condG βBS Rbs Rris Φ w k Z *ᵥ corrRayleighVec (βSk k) Rris p.2 := by rfl

theorem posSemidef_condCovBSk {M N K : ℕ} {βBk : Fin K → ℝ} (βBS : ℝ) {βSk : Fin K → ℝ}
    {Rbs : Matrix (Fin M) (Fin M) ℂ} {Rris : Matrix (Fin N) (Fin N) ℂ}
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (k : Fin K)
    (hBk : 0 ≤ βBk k) (hSk : 0 ≤ βSk k) (hRbs : Rbs.PosSemidef) (hRris : Rris.PosSemidef)
    (Z : Fin M × Fin N → ℂ) : (condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).PosSemidef :=
  (hRbs.smul (Complex.nonneg_iff.mpr ⟨hBk, rfl⟩)).add
    ((hRris.mul_mul_conjTranspose_same _).smul (Complex.nonneg_iff.mpr ⟨hSk, rfl⟩))

theorem hasLaw_effBSCond {M N K : ℕ} {βBk : Fin K → ℝ} (βBS : ℝ) {βSk : Fin K → ℝ}
    {Rbs : Matrix (Fin M) (Fin M) ℂ} {Rris : Matrix (Fin N) (Fin N) ℂ}
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (k : Fin K)
    (hBk : 0 ≤ βBk k) (hSk : 0 ≤ βSk k) (hRbs : Rbs.PosSemidef) (hRris : Rris.PosSemidef)
    (Z : Fin M × Fin N → ℂ) :
    HasLaw (effBSCond βBk βBS βSk Rbs Rris Φ w k Z)
      (properComplexGaussianMeasure 0 (condCovBSk βBk βBS βSk Rbs Rris Φ w k Z))
      ((properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 1)) := by
  let L₁ : Matrix (Fin M) (Fin M) ℂ := (Real.sqrt (βBk k) : ℂ) • CFC.sqrt Rbs
  let L₂ : Matrix (Fin M) (Fin N) ℂ :=
    (Real.sqrt (βSk k) : ℂ) • (condG βBS Rbs Rris Φ w k Z * CFC.sqrt Rris)
  let L : Matrix (Fin M) (Fin M ⊕ Fin N) ℂ := Matrix.of fun m j ↦ j.elim (L₁ m) (L₂ m)
  have hblk {d : ℕ} (A : Matrix (Fin M) (Fin d) ℂ) {β : ℝ} (hβ : 0 ≤ β) :
      ((Real.sqrt β : ℂ) • A) * ((Real.sqrt β : ℂ) • A)ᴴ = (β : ℂ) • (A * Aᴴ) := by
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  have hcov : L * (1 : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ) * Lᴴ =
      condCovBSk βBk βBS βSk Rbs Rris Φ w k Z := by
    rw [Matrix.mul_one]; ext m₁ m₂
    have hsplit : (L * Lᴴ) m₁ m₂ = (L₁ * L₁ᴴ) m₁ m₂ + (L₂ * L₂ᴴ) m₁ m₂ := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.mul_apply, Matrix.mul_apply]; rfl
    have hL1 : L₁ * L₁ᴴ = (βBk k : ℂ) • Rbs := by
      rw [hblk _ hBk, (sqrt_isHermitian Rbs).eq, sqrt_mul_self_of_posSemidef hRbs]
    have hL2 : L₂ * L₂ᴴ =
        (βSk k : ℂ) • (condG βBS Rbs Rris Φ w k Z * Rris * (condG βBS Rbs Rris Φ w k Z)ᴴ) := by
      rw [hblk _ hSk, Matrix.conjTranspose_mul, (sqrt_isHermitian Rris).eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc (CFC.sqrt Rris), sqrt_mul_self_of_posSemidef hRris, Matrix.mul_assoc]
    rw [hsplit, hL1, hL2]; rfl
  have heq : (fun u : Fin M ⊕ Fin N → ℂ ↦ L *ᵥ u) =
      fun u ↦ effBSCond βBk βBS βSk Rbs Rris Φ w k Z (u ∘ Sum.inl, u ∘ Sum.inr) := by
    ext u m
    simp only [L, L₁, L₂, effBSCond, corrRayleighVec_def, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
      Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Function.comp_apply, Matrix.mul_apply,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_; ring
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  let P0 := properComplexGaussianMeasure (0 : Fin M ⊕ Fin N → ℂ) 1
  have hL := (MeasurePreserving.id P0).hasLaw.affine_properComplexGaussianMeasure
    Matrix.PosSemidef.one L 0
  simp only [id_eq, Matrix.mulVec_zero, add_zero, hcov] at hL; rw [heq] at hL
  have hφ := hasLaw_prod_of_equiv_stdComplexGaussian (Equiv.refl (Fin M ⊕ Fin N))
  have hcont : Continuous (effBSCond βBk βBS βSk Rbs Rris Φ w k Z) := by
    refine continuous_pi fun m ↦ ?_
    simp only [effBSCond, corrRayleighVec_def, Matrix.mulVec, dotProduct, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; fun_prop
  refine ⟨hcont.measurable.aemeasurable, ?_⟩
  rw [← hφ.map_eq, Measure.map_map hcont.measurable (by fun_prop)]; exact hL.map_eq

theorem hasLaw_proj123 (M N Q K : ℕ) :
    HasLaw (fun ω : FastFadingSample M N Q K ↦ (ω.1, (ω.2.1, ω.2.2.1)))
      ((properComplexGaussianMeasure 0 1).prod
        ((properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 1)))
      (fastFadingMeasure M N Q K) := by
  rw [fastFadingMeasure_def]
  exact ((MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod measurePreserving_fst)).hasLaw

theorem hasLaw_slice1_BS {M N K : ℕ} (k : Fin K) :
    HasLaw (fun y : (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ) ↦
        (fun m : Fin M ↦ y.1 (k, m), fun n : Fin N ↦ y.2 (k, n)))
      ((properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 1))
      ((properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 1)) := by
  have hB := hasLaw_slice_stdComplexGaussian
    (MeasurePreserving.id (properComplexGaussianMeasure (0 : Fin K × Fin M → ℂ) 1)).hasLaw k
  have hS := hasLaw_slice_stdComplexGaussian
    (MeasurePreserving.id (properComplexGaussianMeasure (0 : Fin K × Fin N → ℂ) 1)).hasLaw k
  exact (MeasurePreserving.prod ⟨by fun_prop, hB.map_eq⟩ ⟨by fun_prop, hS.map_eq⟩).hasLaw

theorem allMomentsLpVec_effBSCond_prod {d N K : ℕ} (βBk : Fin K → ℝ) (βBS : ℝ)
    (βSk : Fin K → ℝ) (Rbs : Matrix (Fin d) (Fin d) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (k : Fin K) :
    AllMomentsLpVec ((properComplexGaussianMeasure (0 : Fin d × Fin N → ℂ) 1).prod
        ((properComplexGaussianMeasure (0 : Fin K × Fin d → ℂ) 1).prod
          (properComplexGaussianMeasure (0 : Fin K × Fin N → ℂ) 1)))
      (fun q ↦ effBSCond βBk βBS βSk Rbs Rris Φ w k q.1
        (fun m ↦ q.2.1 (k, m), fun n ↦ q.2.2 (k, n))) := by
  let P := (properComplexGaussianMeasure (0 : Fin d × Fin N → ℂ) 1).prod
    ((properComplexGaussianMeasure (0 : Fin K × Fin d → ℂ) 1).prod
      (properComplexGaussianMeasure (0 : Fin K × Fin N → ℂ) 1))
  exact (allMomentsLpVec_corrRayleigh
      (hasLaw_slice_stdComplexGaussian (measurePreserving_fst.comp measurePreserving_snd).hasLaw k)
      (βBk k) Rbs).add
    (((allMomentsLpMat_corrRayleigh (MeasurePreserving.hasLaw (P := P) measurePreserving_fst)
      βBS Rbs Rris).mul (allMomentsLpMat_const (Φ (w k)))).mulVec
      (allMomentsLpVec_corrRayleigh (hasLaw_slice_stdComplexGaussian
        (measurePreserving_snd.comp measurePreserving_snd).hasLaw k) (βSk k) Rris))

theorem integral_trace_mul_condCovBSk {M N K : ℕ} {βBk : Fin K → ℝ} {βBS : ℝ}
    {βSk : Fin K → ℝ} {Rbs : Matrix (Fin M) (Fin M) ℂ} {Rris : Matrix (Fin N) (Fin N) ℂ}
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (k : Fin K)
    (hBS : 0 ≤ βBS) (hRbs : Rbs.PosSemidef) (hRris : Rris.PosSemidef)
    (A : Matrix (Fin M) (Fin M) ℂ) :
    ∫ Z, (A * condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace
        ∂properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1 =
      (A * covBSk (βBk k) (βBS * βSk k) Rbs Rris (Φ (w k))).trace := by
  let PZ := properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1
  let Nk := Φ (w k) * Rris * (Φ (w k))ᴴ
  have hG : AllMomentsLpMat PZ (condG βBS Rbs Rris Φ w k) :=
    (allMomentsLpMat_corrRayleigh (MeasurePreserving.id PZ).hasLaw βBS Rbs Rris).mul
      (allMomentsLpMat_const (Φ (w k)))
  have hpt (Z : Fin M × Fin N → ℂ) : (A * condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace =
      (βBk k : ℂ) * (A * Rbs).trace + (βSk k : ℂ) * (A * (corrRayleighMatrix βBS Rbs
        (Matrix.of fun a b ↦ Z (a, b)) Rris * Nk *
        (corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ Z (a, b)) Rris)ᴴ)).trace := by
    simp only [condCovBSk, condG, Nk, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hint2 : Integrable (fun Z ↦ (A * (corrRayleighMatrix βBS Rbs
      (Matrix.of fun a b ↦ Z (a, b)) Rris * Nk *
      (corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ Z (a, b)) Rris)ᴴ)).trace) PZ := by
    simp_rw [show ∀ Z, A * (corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ Z (a, b)) Rris * Nk *
        (corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ Z (a, b)) Rris)ᴴ) =
        A * (condG βBS Rbs Rris Φ w k Z * Rris * (condG βBS Rbs Rris Φ w k Z)ᴴ) from
      fun Z ↦ by simp only [condG, Nk, Matrix.conjTranspose_mul, Matrix.mul_assoc]]
    exact ((allMomentsLpMat_const A).mul ((hG.mul (allMomentsLpMat_const Rris)).mul
      hG.conjTranspose)).trace.integrable
  simp_rw [hpt]
  have hsand := integral_trace_mul_corrRayleighMatrix_sandwich
    (MeasurePreserving.id PZ).hasLaw hBS hRbs hRris A Nk
  simp only [id_eq] at hsand
  rw [integral_add (integrable_const _) (hint2.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, hsand,
    show (Rris * Nk).trace = (risQuadTrace Rris (Φ (w k)) : ℂ) from by
      rw [ofReal_risQuadTrace hRris.isHermitian]; simp only [Nk, Matrix.mul_assoc],
    covBSk_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  push_cast; ring

private lemma integral_effBSCond_prod_mul_star {d N K : ℕ} {βBk : Fin K → ℝ} {βBS : ℝ}
    {βSk : Fin K → ℝ} {Rbs : Matrix (Fin d) (Fin d) ℂ} {Rris : Matrix (Fin N) (Fin N) ℂ}
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (k : Fin K)
    (hBk : 0 ≤ βBk k) (hBS : 0 ≤ βBS) (hSk : 0 ≤ βSk k) (hRbs : Rbs.PosSemidef)
    (hRris : Rris.PosSemidef) (d₁ d₂ : Fin d) :
    ∫ q : (Fin d × Fin N → ℂ) × ((Fin K × Fin d → ℂ) × (Fin K × Fin N → ℂ)),
        effBSCond βBk βBS βSk Rbs Rris Φ w k q.1
          (fun m ↦ q.2.1 (k, m), fun n ↦ q.2.2 (k, n)) d₁ *
        star (effBSCond βBk βBS βSk Rbs Rris Φ w k q.1
          (fun m ↦ q.2.1 (k, m), fun n ↦ q.2.2 (k, n)) d₂)
        ∂((properComplexGaussianMeasure 0 1).prod
          ((properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 1))) =
      covBSk (βBk k) (βBS * βSk k) Rbs Rris (Φ (w k)) d₁ d₂ := by
  let sl := fun y : (Fin K × Fin d → ℂ) × (Fin K × Fin N → ℂ) ↦
    (fun m : Fin d ↦ y.1 (k, m), fun n : Fin N ↦ y.2 (k, n))
  have hm := allMomentsLpVec_effBSCond_prod βBk βBS βSk Rbs Rris Φ w k
  have hinner (Z : Fin d × Fin N → ℂ) :
      ∫ y, effBSCond βBk βBS βSk Rbs Rris Φ w k Z (sl y) d₁ *
        star (effBSCond βBk βBS βSk Rbs Rris Φ w k Z (sl y) d₂)
        ∂((properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 1)) =
        (elemMat d₂ d₁ * condCovBSk βBk βBS βSk Rbs Rris Φ w k Z).trace :=
    (((hasLaw_effBSCond βBS Φ w k hBk hSk hRbs hRris Z).comp
      (hasLaw_slice1_BS k)).integral_mul_conj_properComplexGaussianMeasure_zero
      (posSemidef_condCovBSk βBS Φ w k hBk hSk hRbs hRris Z) d₁ d₂).trans
      (trace_elemMat_mul d₂ d₁ _).symm
  rw [integral_prod _ ((hm d₁).mul (hm d₂).conj).integrable]
  refine (integral_congr_ae (Filter.Eventually.of_forall hinner)).trans ?_
  rw [integral_trace_mul_condCovBSk Φ w k hBS hRbs hRris (elemMat d₂ d₁), trace_elemMat_mul]

/-- Exact second-moment covariance matrix `\mathbf{R}_{BSk}` under `fastFadingMeasure` (`L229`). -/
theorem integral_fastFadingEffBS_mul_star {M N Q K : ℕ} {βBk : Fin K → ℝ} {βBS : ℝ}
    {βSk : Fin K → ℝ} {Rbs : Matrix (Fin M) (Fin M) ℂ} {Rris : Matrix (Fin N) (Fin N) ℂ}
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (k : Fin K)
    (hBk : 0 ≤ βBk k) (hBS : 0 ≤ βBS) (hSk : 0 ≤ βSk k) (hRbs : Rbs.PosSemidef)
    (hRris : Rris.PosSemidef) (m₁ m₂ : Fin M) :
    (∫ ω, fastFadingEffBS βBk βBS βSk Rbs Rris Φ w k ω m₁ *
        star (fastFadingEffBS βBk βBS βSk Rbs Rris Φ w k ω m₂) ∂fastFadingMeasure M N Q K) =
      covBSk (βBk k) (βBS * βSk k) Rbs Rris (Φ (w k)) m₁ m₂ := by
  have hm := allMomentsLpVec_effBSCond_prod βBk βBS βSk Rbs Rris Φ w k
  rw [show (fun ω : FastFadingSample M N Q K ↦ fastFadingEffBS βBk βBS βSk Rbs Rris Φ w k ω m₁ *
      star (fastFadingEffBS βBk βBS βSk Rbs Rris Φ w k ω m₂)) =
      (fun q : (Fin M × Fin N → ℂ) × ((Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ)) ↦
        effBSCond βBk βBS βSk Rbs Rris Φ w k q.1
          (fun m ↦ q.2.1 (k, m), fun n ↦ q.2.2 (k, n)) m₁ *
        star (effBSCond βBk βBS βSk Rbs Rris Φ w k q.1
          (fun m ↦ q.2.1 (k, m), fun n ↦ q.2.2 (k, n)) m₂)) ∘
        fun ω ↦ (ω.1, (ω.2.1, ω.2.2.1)) from
      funext fun ω ↦ by simp [fastFadingEffBS_def, effChannelBS_def, fastFadingHBS_def, effBSCond,
        condG],
    (hasLaw_proj123 M N Q K).integral_comp
      ((hm m₁).mul (hm m₂).conj).integrable.aestronglyMeasurable]
  exact integral_effBSCond_prod_mul_star Φ w k hBk hBS hSk hRbs hRris m₁ m₂

/-- Exact second-moment covariance matrix `\mathbf{R}_{RSk}` under `fastFadingMeasure` (`L229`). -/
theorem integral_fastFadingEffRS_mul_star {M N Q K : ℕ} {βRk : Fin K → ℝ} {βSR : ℝ}
    {βSk : Fin K → ℝ} {Rr : Matrix (Fin Q) (Fin Q) ℂ} {Rris : Matrix (Fin N) (Fin N) ℂ}
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (k : Fin K)
    (hRk : 0 ≤ βRk k) (hSR : 0 ≤ βSR) (hSk : 0 ≤ βSk k) (hRr : Rr.PosSemidef)
    (hRris : Rris.PosSemidef) (q₁ q₂ : Fin Q) :
    (∫ ω, fastFadingEffRS βRk βSR βSk Rr Rris Φ w k ω q₁ *
        star (fastFadingEffRS βRk βSR βSk Rr Rris Φ w k ω q₂) ∂fastFadingMeasure M N Q K) =
      covRSk (βRk k) (βSR * βSk k) Rr Rris (Φ (w k)) q₁ q₂ := by
  have hswap : MeasurePreserving (fun (Z : Fin N × Fin Q → ℂ) (p : Fin Q × Fin N) ↦ Z (p.2, p.1))
      (properComplexGaussianMeasure 0 1) (properComplexGaussianMeasure 0 1) := by
    let e : (Fin Q × Fin N) ≃ (Fin N × Fin Q) := Equiv.prodComm (Fin Q) (Fin N)
    have h := (MeasurePreserving.id (properComplexGaussianMeasure (0 : Fin N × Fin Q → ℂ)
      1)).hasLaw.comp_properComplexGaussianMeasure Matrix.PosSemidef.one e
    rw [show (0 : Fin N × Fin Q → ℂ) ∘ e = 0 from rfl,
      Matrix.submatrix_one _ e.injective] at h
    exact ⟨measurable_pi_iff.mpr fun p : Fin Q × Fin N ↦ measurable_pi_apply (p.2, p.1), h.map_eq⟩
  have hm3 : MeasurePreserving (fun ω : FastFadingSample M N Q K ↦
      (ω.2.2.2.2.1, (ω.2.2.2.2.2, ω.2.2.1))) (fastFadingMeasure M N Q K)
      ((properComplexGaussianMeasure 0 1).prod
        ((properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 1))) := by
    let P1 := properComplexGaussianMeasure (0 : Fin K × Fin N → ℂ) 1
    let P2 := properComplexGaussianMeasure (0 : Fin M × Fin Q → ℂ) 1
    let P3 := properComplexGaussianMeasure (0 : Fin N × Fin Q → ℂ) 1
    let P4 := properComplexGaussianMeasure (0 : Fin K × Fin Q → ℂ) 1
    have h12 : MeasurePreserving (fun c : (Fin K × Fin N → ℂ) × (Fin M × Fin Q → ℂ) ×
        (Fin N × Fin Q → ℂ) × (Fin K × Fin Q → ℂ) ↦ (c.1, (c.2.2.1, c.2.2.2)))
        (P1.prod (P2.prod (P3.prod P4))) (P1.prod (P3.prod P4)) :=
      (MeasurePreserving.id P1).prod (measurePreserving_snd (μ := P2) (ν := P3.prod P4))
    have hp2 : MeasurePreserving (fun c : (Fin K × Fin N → ℂ) × (Fin M × Fin Q → ℂ) ×
        (Fin N × Fin Q → ℂ) × (Fin K × Fin Q → ℂ) ↦ (c.2.2.1, (c.2.2.2, c.1)))
        (P1.prod (P2.prod (P3.prod P4))) (P3.prod (P4.prod P1)) :=
      ((MeasureTheory.measurePreserving_prodAssoc P3 P4 P1).comp
        (MeasureTheory.Measure.measurePreserving_swap (μ := P1) (ν := P3.prod P4))).comp h12
    rw [fastFadingMeasure_def]; exact hp2.comp (measurePreserving_snd.comp measurePreserving_snd)
  let trMap (ω : FastFadingSample M N Q K) :
      (Fin Q × Fin N → ℂ) × ((Fin K × Fin Q → ℂ) × (Fin K × Fin N → ℂ)) :=
    (fun p ↦ star (ω.2.2.2.2.1 (p.2, p.1)), (ω.2.2.2.2.2, ω.2.2.1))
  have hT := (measurePreserving_conj_stdComplexGaussian (Fin Q × Fin N)).comp hswap
  have hLawTr : HasLaw trMap ((properComplexGaussianMeasure 0 1).prod
      ((properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 1)))
      (fastFadingMeasure M N Q K) :=
    ((hT.prod ((MeasurePreserving.id _).prod (MeasurePreserving.id _))).comp hm3).hasLaw
  have hm := allMomentsLpVec_effBSCond_prod βRk βSR βSk Rr Rris Φ w k
  have hpt (ω : FastFadingSample M N Q K) : fastFadingEffRS βRk βSR βSk Rr Rris Φ w k ω q₁ *
      star (fastFadingEffRS βRk βSR βSk Rr Rris Φ w k ω q₂) =
      ((fun q ↦ effBSCond βRk βSR βSk Rr Rris Φ w k q.1
        (fun m ↦ q.2.1 (k, m), fun n ↦ q.2.2 (k, n)) q₁ *
        star (effBSCond βRk βSR βSk Rr Rris Φ w k q.1
          (fun m ↦ q.2.1 (k, m), fun n ↦ q.2.2 (k, n)) q₂)) ∘ trMap) ω := by
    have hGeq : (fastFadingHSR βSR Rris Rr ω)ᴴ * Φ (w k) =
        condG βSR Rr Rris Φ w k (trMap ω).1 := by
      simp only [fastFadingHSR_def, condG_def, corrRayleighMatrix_def, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_mul, (sqrt_isHermitian Rris).eq,
        (sqrt_isHermitian Rr).eq, Matrix.mul_assoc]; rfl
    have hvec (q : Fin Q) : fastFadingEffRS βRk βSR βSk Rr Rris Φ w k ω q =
        effBSCond βRk βSR βSk Rr Rris Φ w k (trMap ω).1
          (fun m ↦ (trMap ω).2.1 (k, m), fun n ↦ (trMap ω).2.2 (k, n)) q := by
      simp only [fastFadingEffRS_def, effChannelRS_def, effBSCond_def, hGeq, trMap]
    exact congr_arg₂ (· * star ·) (hvec q₁) (hvec q₂)
  rw [funext hpt, hLawTr.integral_comp ((hm q₁).mul (hm q₂).conj).integrable.aestronglyMeasurable,
    integral_effBSCond_prod_mul_star Φ w k hRk hSR hSk hRr hRris q₁ q₂, covBSk_def, covRSk_def]

theorem integral_vecNormSq_fastFadingEffBS {M N Q K : ℕ} {βBk : Fin K → ℝ} {βBS : ℝ}
    {βSk : Fin K → ℝ} {Rbs : Matrix (Fin M) (Fin M) ℂ} {Rris : Matrix (Fin N) (Fin N) ℂ}
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (i : Fin K)
    (hBi : 0 ≤ βBk i) (hBS : 0 ≤ βBS) (hSi : 0 ≤ βSk i) (hRbs : Rbs.PosSemidef)
    (hRris : Rris.PosSemidef) :
    (∫ ω, vecNormSq (fastFadingEffBS βBk βBS βSk Rbs Rris Φ w i ω)
        ∂fastFadingMeasure M N Q K) =
      ((covBSk (βBk i) (βBS * βSk i) Rbs Rris (Φ (w i))).trace).re := by
  have hm := allMomentsLpVec_fastFadingEffBS (Q := Q) βBk βBS βSk Rbs Rris Φ w i
  simp_rw [vecNormSq_def]
  rw [integral_finsetSum _ fun m _ ↦ (hm m).integrable_norm_sq, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hpt (ω : FastFadingSample M N Q K) : ‖fastFadingEffBS βBk βBS βSk Rbs Rris Φ w i ω m‖ ^ 2 =
      (fastFadingEffBS βBk βBS βSk Rbs Rris Φ w i ω m *
        star (fastFadingEffBS βBk βBS βSk Rbs Rris Φ w i ω m)).re := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [hpt]
  rw [show (∫ ω, (fastFadingEffBS βBk βBS βSk Rbs Rris Φ w i ω m *
      star (fastFadingEffBS βBk βBS βSk Rbs Rris Φ w i ω m)).re ∂fastFadingMeasure M N Q K) =
      (∫ ω, fastFadingEffBS βBk βBS βSk Rbs Rris Φ w i ω m *
        star (fastFadingEffBS βBk βBS βSk Rbs Rris Φ w i ω m) ∂fastFadingMeasure M N Q K).re
      from by simpa only [RCLike.re_eq_complex_re] using
        integral_re ((hm m).mul (hm m).conj).integrable,
    integral_fastFadingEffBS_mul_star Φ w i hBi hBS hSi hRbs hRris m m]; rfl

theorem inv_sum_integral_vecNormSq_eq_normFactor {M N Q K : ℕ} {βBk : Fin K → ℝ} {βBS : ℝ}
    {βSk : Fin K → ℝ} {Rbs : Matrix (Fin M) (Fin M) ℂ} {Rris : Matrix (Fin N) (Fin N) ℂ}
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion)
    (hBk : ∀ i, 0 ≤ βBk i) (hBS : 0 ≤ βBS) (hSk : ∀ i, 0 ≤ βSk i) (hRbs : Rbs.PosSemidef)
    (hRris : Rris.PosSemidef) :
    (∑ i : Fin K, ∫ ω, vecNormSq (fastFadingEffBS βBk βBS βSk Rbs Rris Φ w i ω)
        ∂fastFadingMeasure M N Q K)⁻¹ =
      normFactor (fun i ↦ covBSk (βBk i) (βBS * βSk i) Rbs Rris (Φ (w i))) := by
  rw [normFactor_def]; congr 1; exact Finset.sum_congr rfl fun i _ ↦
    integral_vecNormSq_fastFadingEffBS Φ w i (hBk i) hBS (hSk i) hRbs hRris

theorem div_sum_integral_vecNormSq_eq_budgetNormFactor {M N Q K : ℕ} {βBk : Fin K → ℝ} {βBS : ℝ}
    {βSk : Fin K → ℝ} {Rbs : Matrix (Fin M) (Fin M) ℂ} {Rris : Matrix (Fin N) (Fin N) ℂ}
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion)
    (hBk : ∀ i, 0 ≤ βBk i) (hBS : 0 ≤ βBS) (hSk : ∀ i, 0 ≤ βSk i) (hRbs : Rbs.PosSemidef)
    (hRris : Rris.PosSemidef) :
    (K : ℝ) / (∑ i : Fin K, ∫ ω, vecNormSq (fastFadingEffBS βBk βBS βSk Rbs Rris Φ w i ω)
        ∂fastFadingMeasure M N Q K) =
      budgetNormFactor (fun i ↦ covBSk (βBk i) (βBS * βSk i) Rbs Rris (Φ (w i))) := by
  rw [budgetNormFactor_def]; congr 1; exact Finset.sum_congr rfl fun i _ ↦
    integral_vecNormSq_fastFadingEffBS Φ w i (hBk i) hBS (hSk i) hRbs hRris

end

end Papers.arxiv_2404_16394
