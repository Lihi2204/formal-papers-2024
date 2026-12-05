module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Gupta, Medha Sawhney, Arka Daw,
   Youzuo Lin, Anuj Karpatne, "A Unified Framework for Forward and Inverse Problems in
   Subsurface Imaging using Latent Space Translations", arXiv:2410.11247 (v1),
   https://arxiv.org/abs/2410.11247v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11247.GfiFramework
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Theoretical Justifications for Latent Space Translations

Formalization of the theoretical foundations of the Generalized Forward-Inverse (GFI) framework
under standard Lean axioms: canonical induced forward and inverse latent-space translation
operators, exact commutation under exact autoencoder reconstruction, quantitative Lipschitz and
metric approximation bounds, expected MAE risk bounds over joint probability measures, and
bijective/homeomorphic latent space unification.

## Main declarations

* `Papers.arxiv_2410_11247.inducedForwardLatent`,
  `Papers.arxiv_2410_11247.inducedInverseLatent`: canonical induced latent translation maps
  `waveAE.encode ∘ f ∘ velAE.decode` and `velAE.encode ∘ fInv ∘ waveAE.decode`, with `_def`,
  `_apply`, and `_eq_comp` lemmas.
* `Papers.arxiv_2410_11247.inducedForwardLatent_encode_eq_of_reconstruct_eq`,
  `Papers.arxiv_2410_11247.exists_forward_latent_translation_exact`,
  `Papers.arxiv_2410_11247.forwardOp_inducedForwardLatent_eq_of_exact`: exact forward latent
  translation existence and operator recovery under exact autoencoder reconstruction.
* `Papers.arxiv_2410_11247.dist_inducedForwardLatent_encode_le`,
  `Papers.arxiv_2410_11247.dist_forwardOp_inducedForwardLatent_le`,
  `Papers.arxiv_2410_11247.expectedForwardRisk_inducedForwardLatent_le`,
  `Papers.arxiv_2410_11247.expectedForwardRisk_inducedForwardLatent_le_of_ae`: quantitative
  Lipschitz/metric error bounds and expected MAE risk bounds for forward latent translation.
* `Papers.arxiv_2410_11247.inducedInverseLatent_encode_eq_of_reconstruct_eq`,
  `Papers.arxiv_2410_11247.exists_inverse_latent_translation_of_bijective`,
  `Papers.arxiv_2410_11247.inverseOp_inducedInverseLatent_eq_of_exact`,
  `Papers.arxiv_2410_11247.dist_inducedInverseLatent_encode_le`,
  `Papers.arxiv_2410_11247.dist_inverseOp_inducedInverseLatent_le`,
  `Papers.arxiv_2410_11247.expectedInverseRisk_inducedInverseLatent_le`,
  `Papers.arxiv_2410_11247.expectedInverseRisk_inducedInverseLatent_le_of_ae`: exact inverse
  latent translation existence for bijective forward operators, quantitative Lipschitz/metric
  error bounds, and expected MAE risk bounds for inverse latent translation.
* `Papers.arxiv_2410_11247.inducedLatentEquiv`,
  `Papers.arxiv_2410_11247.inducedLatentHomeomorph`,
  `Papers.arxiv_2410_11247.inducedLatentEquiv_unifies_gfi`: bijective and homeomorphic latent
  unification theorems showing that coupled invertible autoencoders induce mutually inverse
  latent equivalences/homeomorphisms recovering both `f` and `f.symm` with zero joint risk.

## Source correspondence

* `arXiv:2410.11247v1`, Appendix A, Lemma 1 (Forward Latent Space
  Translation Assumption): `inducedForwardLatent`,
  `inducedForwardLatent_encode_eq_of_reconstruct_eq`, `exists_forward_latent_translation_exact`,
  `forwardOp_inducedForwardLatent_eq_of_exact`, and quantitative forward error/risk bounds.
* `arXiv:2410.11247v1`, Appendix A, Lemma 2 (Inverse Latent Space
  Translation Assumption): `inducedInverseLatent`,
  `inducedInverseLatent_encode_eq_of_reconstruct_eq`,
  `exists_inverse_latent_translation_of_bijective`,
  `inverseOp_inducedInverseLatent_eq_of_exact`, and quantitative inverse error/risk bounds.
* `arXiv:2410.11247v1`, Section 3.4:
  `inducedLatentEquiv`, `inducedLatentHomeomorph`, and `inducedLatentEquiv_unifies_gfi`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2410_11247

open MeasureTheory

@[expose] public section

/-! ### Induced Latent Space Translation Operators -/

/-- Canonical forward latent translation operator `waveAE.encode ∘ f ∘ velAE.decode` induced by
a forward map `f : V → P` and velocity/waveform autoencoder pairs. -/
def inducedForwardLatent {V P Vtilde Ptilde : Type*} (f : V → P)
    (velAE : AutoencoderPair V Vtilde) (waveAE : AutoencoderPair P Ptilde) : Vtilde → Ptilde :=
  waveAE.encode ∘ f ∘ velAE.decode

/-- Definitional unfolding of `inducedForwardLatent`. -/
theorem inducedForwardLatent_def {V P Vtilde Ptilde : Type*} (f : V → P)
    (velAE : AutoencoderPair V Vtilde) (waveAE : AutoencoderPair P Ptilde) (vtilde : Vtilde) :
    inducedForwardLatent f velAE waveAE vtilde = waveAE.encode (f (velAE.decode vtilde)) :=
  rfl

/-- Pointwise evaluation of `inducedForwardLatent`. -/
@[simp, grind =]
theorem inducedForwardLatent_apply {V P Vtilde Ptilde : Type*} (f : V → P)
    (velAE : AutoencoderPair V Vtilde) (waveAE : AutoencoderPair P Ptilde) (vtilde : Vtilde) :
    inducedForwardLatent f velAE waveAE vtilde = waveAE.encode (f (velAE.decode vtilde)) :=
  rfl

/-- Function-composition form of `inducedForwardLatent`. -/
theorem inducedForwardLatent_eq_comp {V P Vtilde Ptilde : Type*} (f : V → P)
    (velAE : AutoencoderPair V Vtilde) (waveAE : AutoencoderPair P Ptilde) :
    inducedForwardLatent f velAE waveAE = waveAE.encode ∘ f ∘ velAE.decode :=
  rfl

/-- Canonical inverse latent translation operator `velAE.encode ∘ fInv ∘ waveAE.decode` induced
by an inverse map `fInv : P → V` and velocity/waveform autoencoder pairs. -/
def inducedInverseLatent {V P Vtilde Ptilde : Type*} (fInv : P → V)
    (velAE : AutoencoderPair V Vtilde) (waveAE : AutoencoderPair P Ptilde) : Ptilde → Vtilde :=
  velAE.encode ∘ fInv ∘ waveAE.decode

/-- Definitional unfolding of `inducedInverseLatent`. -/
theorem inducedInverseLatent_def {V P Vtilde Ptilde : Type*} (fInv : P → V)
    (velAE : AutoencoderPair V Vtilde) (waveAE : AutoencoderPair P Ptilde) (ptilde : Ptilde) :
    inducedInverseLatent fInv velAE waveAE ptilde = velAE.encode (fInv (waveAE.decode ptilde)) :=
  rfl

/-- Pointwise evaluation of `inducedInverseLatent`. -/
@[simp, grind =]
theorem inducedInverseLatent_apply {V P Vtilde Ptilde : Type*} (fInv : P → V)
    (velAE : AutoencoderPair V Vtilde) (waveAE : AutoencoderPair P Ptilde) (ptilde : Ptilde) :
    inducedInverseLatent fInv velAE waveAE ptilde = velAE.encode (fInv (waveAE.decode ptilde)) :=
  rfl

/-- Function-composition form of `inducedInverseLatent`. -/
theorem inducedInverseLatent_eq_comp {V P Vtilde Ptilde : Type*} (fInv : P → V)
    (velAE : AutoencoderPair V Vtilde) (waveAE : AutoencoderPair P Ptilde) :
    inducedInverseLatent fInv velAE waveAE = velAE.encode ∘ fInv ∘ waveAE.decode :=
  rfl

/-! ### Forward Latent Space Translation Assumption -/

/-- When `velAE` reconstructs `v` exactly, the induced forward latent translation maps
`velAE.encode v` to `waveAE.encode (f v)`. -/
theorem inducedForwardLatent_encode_eq_of_reconstruct_eq {V P Vtilde Ptilde : Type*}
    (f : V → P) (velAE : AutoencoderPair V Vtilde) (waveAE : AutoencoderPair P Ptilde)
    {v : V} (hv : velAE.reconstruct v = v) :
    inducedForwardLatent f velAE waveAE (velAE.encode v) = waveAE.encode (f v) := by
  rw [inducedForwardLatent_apply, ← AutoencoderPair.reconstruct_apply velAE v, hv]

/-- Under exact velocity autoencoder reconstruction, there exists a latent map `L : Vtilde → Ptilde`
commuting with encoding along `f`. -/
theorem exists_forward_latent_translation_exact {V P Vtilde Ptilde : Type*}
    (f : V → P) (velAE : AutoencoderPair V Vtilde) (waveAE : AutoencoderPair P Ptilde)
    (hvel : velAE.IsExactReconstruction) :
    ∃ L : Vtilde → Ptilde, ∀ v, L (velAE.encode v) = waveAE.encode (f v) := by
  refine ⟨inducedForwardLatent f velAE waveAE, fun v ↦ ?_⟩
  exact inducedForwardLatent_encode_eq_of_reconstruct_eq f velAE waveAE
    (by rw [AutoencoderPair.reconstruct_apply]
        exact (AutoencoderPair.isExactReconstruction_iff velAE).mp hvel v)

/-- When both velocity and waveform autoencoders have exact reconstruction, the induced forward
latent translation recovers `f` on the original domain. -/
theorem forwardOp_inducedForwardLatent_eq_of_exact {V P Vtilde Ptilde : Type*}
    (f : V → P) (velAE : AutoencoderPair V Vtilde) (waveAE : AutoencoderPair P Ptilde)
    (invL : Ptilde → Vtilde) (hvel : velAE.IsExactReconstruction)
    (hwave : waveAE.IsExactReconstruction) :
    ∀ v, (⟨velAE, waveAE, inducedForwardLatent f velAE waveAE, invL⟩ :
      LatentTranslationPair V P Vtilde Ptilde).forwardOp v = f v := by
  intro v
  rw [LatentTranslationPair.forwardOp_apply]
  dsimp only
  rw [inducedForwardLatent_encode_eq_of_reconstruct_eq f velAE waveAE
    (by rw [AutoencoderPair.reconstruct_apply]
        exact (AutoencoderPair.isExactReconstruction_iff velAE).mp hvel v)]
  exact (AutoencoderPair.isExactReconstruction_iff waveAE).mp hwave (f v)

/-- Quantitative latent-space commutation error bound for `inducedForwardLatent` in terms of the
Lipschitz constants of `waveAE.encode` and `f` and the velocity reconstruction discrepancy. -/
theorem dist_inducedForwardLatent_encode_le {V P Vtilde Ptilde : Type*}
    [PseudoMetricSpace V] [PseudoMetricSpace P] [PseudoMetricSpace Ptilde]
    {f : V → P} {Kf KEp : NNReal} (hf : LipschitzWith Kf f)
    (velAE : AutoencoderPair V Vtilde) {waveAE : AutoencoderPair P Ptilde}
    (hEp : LipschitzWith KEp waveAE.encode) (v : V) :
    dist (inducedForwardLatent f velAE waveAE (velAE.encode v)) (waveAE.encode (f v)) ≤
      (KEp : ℝ) * Kf * dist (velAE.reconstruct v) v := by
  rw [inducedForwardLatent_apply, ← AutoencoderPair.reconstruct_apply velAE v]
  calc
    dist (waveAE.encode (f (velAE.reconstruct v))) (waveAE.encode (f v))
      ≤ (KEp : ℝ) * dist (f (velAE.reconstruct v)) (f v) := hEp.dist_le_mul _ _
    _ ≤ (KEp : ℝ) * ((Kf : ℝ) * dist (velAE.reconstruct v) v) :=
        mul_le_mul_of_nonneg_left (hf.dist_le_mul _ _) KEp.coe_nonneg
    _ = (KEp : ℝ) * Kf * dist (velAE.reconstruct v) v := by ring

/-- Pointwise forward approximation bound on `P` for `inducedForwardLatent` under Lipschitz
regularity of `f`, `waveAE.encode`, and `waveAE.decode` and uniform reconstruction bounds. -/
theorem dist_forwardOp_inducedForwardLatent_le {V P Vtilde Ptilde : Type*}
    [PseudoMetricSpace V] [PseudoMetricSpace P] [PseudoMetricSpace Ptilde]
    {f : V → P} {Kf KEp KDp : NNReal} (hf : LipschitzWith Kf f)
    {velAE : AutoencoderPair V Vtilde} {waveAE : AutoencoderPair P Ptilde}
    (hEp : LipschitzWith KEp waveAE.encode) (hDp : LipschitzWith KDp waveAE.decode)
    (invL : Ptilde → Vtilde) {εv εp : ℝ}
    (hεv : velAE.HasMetricReconBound εv) (hεp : waveAE.HasMetricReconBound εp) (v : V) :
    dist ((⟨velAE, waveAE, inducedForwardLatent f velAE waveAE, invL⟩ :
        LatentTranslationPair V P Vtilde Ptilde).forwardOp v) (f v) ≤
      (KDp : ℝ) * KEp * Kf * εv + εp := by
  rw [LatentTranslationPair.forwardOp_apply]
  dsimp only
  have h1 : dist (waveAE.decode (inducedForwardLatent f velAE waveAE (velAE.encode v)))
      (waveAE.decode (waveAE.encode (f v))) ≤ (KDp : ℝ) * KEp * Kf * εv := by
    calc
      dist (waveAE.decode (inducedForwardLatent f velAE waveAE (velAE.encode v)))
          (waveAE.decode (waveAE.encode (f v)))
        ≤ (KDp : ℝ) * dist (inducedForwardLatent f velAE waveAE (velAE.encode v))
            (waveAE.encode (f v)) := hDp.dist_le_mul _ _
      _ ≤ (KDp : ℝ) * ((KEp : ℝ) * Kf * dist (velAE.reconstruct v) v) :=
          mul_le_mul_of_nonneg_left (dist_inducedForwardLatent_encode_le hf velAE hEp v)
            KDp.coe_nonneg
      _ ≤ (KDp : ℝ) * ((KEp : ℝ) * Kf * εv) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ?_) KDp.coe_nonneg
          · rw [AutoencoderPair.reconstruct_apply]
            exact (AutoencoderPair.hasMetricReconBound_iff velAE εv).mp hεv v
          · exact mul_nonneg KEp.coe_nonneg Kf.coe_nonneg
      _ = (KDp : ℝ) * KEp * Kf * εv := by ring
  have h2 : dist (waveAE.decode (waveAE.encode (f v))) (f v) ≤ εp :=
    (AutoencoderPair.hasMetricReconBound_iff waveAE εp).mp hεp (f v)
  exact (dist_triangle _ (waveAE.decode (waveAE.encode (f v))) _).trans (add_le_add h1 h2)

/-- Expected forward MAE risk bound over a joint probability measure `q` on `V × P`, decomposing
into autoencoder/Lipschitz approximation error and data residual. -/
theorem expectedForwardRisk_inducedForwardLatent_le {V P Vtilde Ptilde : Type*}
    [MeasurableSpace V] [MeasurableSpace P]
    [PseudoMetricSpace V] [NormedAddCommGroup P] [PseudoMetricSpace Ptilde]
    {f : V → P} {Kf KEp KDp : NNReal} (hf : LipschitzWith Kf f)
    {velAE : AutoencoderPair V Vtilde} {waveAE : AutoencoderPair P Ptilde}
    (hEp : LipschitzWith KEp waveAE.encode) (hDp : LipschitzWith KDp waveAE.decode)
    (invL : Ptilde → Vtilde) {εv εp : ℝ}
    (hεv : velAE.HasMetricReconBound εv) (hεp : waveAE.HasMetricReconBound εp)
    (q : Measure (V × P)) [IsProbabilityMeasure q]
    (h₁ : Integrable (fun vp : V × P ↦
      absErrorLoss ((⟨velAE, waveAE, inducedForwardLatent f velAE waveAE, invL⟩ :
        LatentTranslationPair V P Vtilde Ptilde).forwardOp vp.1) (f vp.1)) q)
    (h₂ : Integrable (fun vp : V × P ↦ absErrorLoss (f vp.1) vp.2) q) :
    expectedForwardRisk
        (⟨velAE, waveAE, inducedForwardLatent f velAE waveAE, invL⟩ :
          LatentTranslationPair V P Vtilde Ptilde)
        absErrorLoss q ≤
      (KDp : ℝ) * KEp * Kf * εv + εp + ∫ vp, absErrorLoss (f vp.1) vp.2 ∂q := by
  set G : LatentTranslationPair V P Vtilde Ptilde :=
    ⟨velAE, waveAE, inducedForwardLatent f velAE waveAE, invL⟩
  have htri := expectedForwardRisk_absError_le G f q h₁ h₂
  have hpt : ∀ vp : V × P,
      absErrorLoss (G.forwardOp vp.1) (f vp.1) ≤ (KDp : ℝ) * KEp * Kf * εv + εp := by
    intro vp
    rw [absErrorLoss_def, ← dist_eq_norm]
    exact dist_forwardOp_inducedForwardLatent_le hf hEp hDp invL hεv hεp vp.1
  have hint : (∫ vp, absErrorLoss (G.forwardOp vp.1) (f vp.1) ∂q) ≤
      (KDp : ℝ) * KEp * Kf * εv + εp := by
    calc
      ∫ vp, absErrorLoss (G.forwardOp vp.1) (f vp.1) ∂q
        ≤ ∫ _ : V × P, ((KDp : ℝ) * KEp * Kf * εv + εp) ∂q :=
          integral_mono h₁ (integrable_const _) hpt
      _ = (KDp : ℝ) * KEp * Kf * εv + εp := by
          rw [integral_const, probReal_univ, one_smul]
  linarith

/-- Expected forward MAE risk bound when `q` is supported `q`-almost everywhere on the graph
`vp.2 = f vp.1` of the forward operator `f`. -/
theorem expectedForwardRisk_inducedForwardLatent_le_of_ae {V P Vtilde Ptilde : Type*}
    [MeasurableSpace V] [MeasurableSpace P]
    [PseudoMetricSpace V] [NormedAddCommGroup P] [PseudoMetricSpace Ptilde]
    {f : V → P} {Kf KEp KDp : NNReal} (hf : LipschitzWith Kf f)
    {velAE : AutoencoderPair V Vtilde} {waveAE : AutoencoderPair P Ptilde}
    (hEp : LipschitzWith KEp waveAE.encode) (hDp : LipschitzWith KDp waveAE.decode)
    (invL : Ptilde → Vtilde) {εv εp : ℝ}
    (hεv : velAE.HasMetricReconBound εv) (hεp : waveAE.HasMetricReconBound εp)
    (q : Measure (V × P)) [IsProbabilityMeasure q]
    (hq : ∀ᵐ vp ∂q, vp.2 = f vp.1)
    (h₁ : Integrable (fun vp : V × P ↦
      absErrorLoss ((⟨velAE, waveAE, inducedForwardLatent f velAE waveAE, invL⟩ :
        LatentTranslationPair V P Vtilde Ptilde).forwardOp vp.1) (f vp.1)) q) :
    expectedForwardRisk
        (⟨velAE, waveAE, inducedForwardLatent f velAE waveAE, invL⟩ :
          LatentTranslationPair V P Vtilde Ptilde)
        absErrorLoss q ≤
      (KDp : ℝ) * KEp * Kf * εv + εp := by
  have hzero : (fun vp : V × P ↦ absErrorLoss (f vp.1) vp.2) =ᵐ[q] fun _ ↦ (0 : ℝ) :=
    hq.mono fun vp hvp ↦ by dsimp only; rw [hvp, absErrorLoss_self]
  have h₂ : Integrable (fun vp : V × P ↦ absErrorLoss (f vp.1) vp.2) q :=
    (integrable_zero (V × P) ℝ q).congr hzero.symm
  have hint2 : (∫ vp, absErrorLoss (f vp.1) vp.2 ∂q) = 0 := by
    rw [integral_congr_ae hzero, integral_zero]
  have hbound := expectedForwardRisk_inducedForwardLatent_le hf hEp hDp invL hεv hεp q h₁ h₂
  linarith

/-! ### Inverse Latent Space Translation Assumption -/

/-- When `waveAE` reconstructs `p` exactly, the induced inverse latent translation maps
`waveAE.encode p` to `velAE.encode (fInv p)`. -/
theorem inducedInverseLatent_encode_eq_of_reconstruct_eq {V P Vtilde Ptilde : Type*}
    (fInv : P → V) (velAE : AutoencoderPair V Vtilde) (waveAE : AutoencoderPair P Ptilde)
    {p : P} (hp : waveAE.reconstruct p = p) :
    inducedInverseLatent fInv velAE waveAE (waveAE.encode p) = velAE.encode (fInv p) := by
  rw [inducedInverseLatent_apply, ← AutoencoderPair.reconstruct_apply waveAE p, hp]

/-- For a bijective forward operator `f` and exact waveform autoencoder reconstruction, there exist
a two-sided inverse `fInv : P → V` and a latent map `L : Ptilde → Vtilde` commuting with encoding
along `fInv`. -/
theorem exists_inverse_latent_translation_of_bijective {V P Vtilde Ptilde : Type*}
    (f : V → P) (velAE : AutoencoderPair V Vtilde) (waveAE : AutoencoderPair P Ptilde)
    (hf : Function.Bijective f) (hwave : waveAE.IsExactReconstruction) :
    ∃ fInv : P → V, (Function.LeftInverse fInv f ∧ Function.RightInverse fInv f) ∧
      ∃ L : Ptilde → Vtilde, ∀ p, L (waveAE.encode p) = velAE.encode (fInv p) := by
  obtain ⟨fInv, hleft, hright⟩ := Function.bijective_iff_has_inverse.mp hf
  refine ⟨fInv, ⟨hleft, hright⟩, inducedInverseLatent fInv velAE waveAE, fun p ↦ ?_⟩
  exact inducedInverseLatent_encode_eq_of_reconstruct_eq fInv velAE waveAE
    (by rw [AutoencoderPair.reconstruct_apply]
        exact (AutoencoderPair.isExactReconstruction_iff waveAE).mp hwave p)

/-- When both waveform and velocity autoencoders have exact reconstruction, the induced inverse
latent translation for `f : V ≃ P` recovers `f.symm` on the original domain. -/
theorem inverseOp_inducedInverseLatent_eq_of_exact {V P Vtilde Ptilde : Type*}
    (f : V ≃ P) (velAE : AutoencoderPair V Vtilde) (waveAE : AutoencoderPair P Ptilde)
    (fwdL : Vtilde → Ptilde) (hwave : waveAE.IsExactReconstruction)
    (hvel : velAE.IsExactReconstruction) :
    ∀ p, (⟨velAE, waveAE, fwdL, inducedInverseLatent f.symm velAE waveAE⟩ :
      LatentTranslationPair V P Vtilde Ptilde).inverseOp p = f.symm p := by
  intro p
  rw [LatentTranslationPair.inverseOp_apply]
  dsimp only
  rw [inducedInverseLatent_encode_eq_of_reconstruct_eq f.symm velAE waveAE
    (by rw [AutoencoderPair.reconstruct_apply]
        exact (AutoencoderPair.isExactReconstruction_iff waveAE).mp hwave p)]
  exact (AutoencoderPair.isExactReconstruction_iff velAE).mp hvel (f.symm p)

/-- Quantitative latent-space commutation error bound for `inducedInverseLatent` in terms of the
Lipschitz constants of `velAE.encode` and `fInv` and the waveform reconstruction discrepancy. -/
theorem dist_inducedInverseLatent_encode_le {V P Vtilde Ptilde : Type*}
    [PseudoMetricSpace V] [PseudoMetricSpace P] [PseudoMetricSpace Vtilde]
    {fInv : P → V} {KfInv KEv : NNReal} (hfInv : LipschitzWith KfInv fInv)
    {velAE : AutoencoderPair V Vtilde} (hEv : LipschitzWith KEv velAE.encode)
    (waveAE : AutoencoderPair P Ptilde) (p : P) :
    dist (inducedInverseLatent fInv velAE waveAE (waveAE.encode p)) (velAE.encode (fInv p)) ≤
      (KEv : ℝ) * KfInv * dist (waveAE.reconstruct p) p := by
  rw [inducedInverseLatent_apply, ← AutoencoderPair.reconstruct_apply waveAE p]
  calc
    dist (velAE.encode (fInv (waveAE.reconstruct p))) (velAE.encode (fInv p))
      ≤ (KEv : ℝ) * dist (fInv (waveAE.reconstruct p)) (fInv p) := hEv.dist_le_mul _ _
    _ ≤ (KEv : ℝ) * ((KfInv : ℝ) * dist (waveAE.reconstruct p) p) :=
        mul_le_mul_of_nonneg_left (hfInv.dist_le_mul _ _) KEv.coe_nonneg
    _ = (KEv : ℝ) * KfInv * dist (waveAE.reconstruct p) p := by ring

/-- Pointwise inverse approximation bound on `V` for `inducedInverseLatent` under Lipschitz
regularity of `fInv`, `velAE.encode`, and `velAE.decode` and uniform reconstruction bounds. -/
theorem dist_inverseOp_inducedInverseLatent_le {V P Vtilde Ptilde : Type*}
    [PseudoMetricSpace V] [PseudoMetricSpace P] [PseudoMetricSpace Vtilde]
    {fInv : P → V} {KfInv KEv KDv : NNReal} (hfInv : LipschitzWith KfInv fInv)
    {velAE : AutoencoderPair V Vtilde} {waveAE : AutoencoderPair P Ptilde}
    (hEv : LipschitzWith KEv velAE.encode) (hDv : LipschitzWith KDv velAE.decode)
    (fwdL : Vtilde → Ptilde) {εp εv : ℝ}
    (hεp : waveAE.HasMetricReconBound εp) (hεv : velAE.HasMetricReconBound εv) (p : P) :
    dist ((⟨velAE, waveAE, fwdL, inducedInverseLatent fInv velAE waveAE⟩ :
        LatentTranslationPair V P Vtilde Ptilde).inverseOp p) (fInv p) ≤
      (KDv : ℝ) * KEv * KfInv * εp + εv := by
  rw [LatentTranslationPair.inverseOp_apply]
  dsimp only
  have h1 : dist (velAE.decode (inducedInverseLatent fInv velAE waveAE (waveAE.encode p)))
      (velAE.decode (velAE.encode (fInv p))) ≤ (KDv : ℝ) * KEv * KfInv * εp := by
    calc
      dist (velAE.decode (inducedInverseLatent fInv velAE waveAE (waveAE.encode p)))
          (velAE.decode (velAE.encode (fInv p)))
        ≤ (KDv : ℝ) * dist (inducedInverseLatent fInv velAE waveAE (waveAE.encode p))
            (velAE.encode (fInv p)) := hDv.dist_le_mul _ _
      _ ≤ (KDv : ℝ) * ((KEv : ℝ) * KfInv * dist (waveAE.reconstruct p) p) :=
          mul_le_mul_of_nonneg_left (dist_inducedInverseLatent_encode_le hfInv hEv waveAE p)
            KDv.coe_nonneg
      _ ≤ (KDv : ℝ) * ((KEv : ℝ) * KfInv * εp) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ?_) KDv.coe_nonneg
          · rw [AutoencoderPair.reconstruct_apply]
            exact (AutoencoderPair.hasMetricReconBound_iff waveAE εp).mp hεp p
          · exact mul_nonneg KEv.coe_nonneg KfInv.coe_nonneg
      _ = (KDv : ℝ) * KEv * KfInv * εp := by ring
  have h2 : dist (velAE.decode (velAE.encode (fInv p))) (fInv p) ≤ εv :=
    (AutoencoderPair.hasMetricReconBound_iff velAE εv).mp hεv (fInv p)
  exact (dist_triangle _ (velAE.decode (velAE.encode (fInv p))) _).trans (add_le_add h1 h2)

/-- Expected inverse MAE risk bound over a joint probability measure `q` on `V × P`, decomposing
into autoencoder/Lipschitz approximation error and data residual. -/
theorem expectedInverseRisk_inducedInverseLatent_le {V P Vtilde Ptilde : Type*}
    [MeasurableSpace V] [MeasurableSpace P]
    [NormedAddCommGroup V] [PseudoMetricSpace P] [PseudoMetricSpace Vtilde]
    {fInv : P → V} {KfInv KEv KDv : NNReal} (hfInv : LipschitzWith KfInv fInv)
    {velAE : AutoencoderPair V Vtilde} {waveAE : AutoencoderPair P Ptilde}
    (hEv : LipschitzWith KEv velAE.encode) (hDv : LipschitzWith KDv velAE.decode)
    (fwdL : Vtilde → Ptilde) {εp εv : ℝ}
    (hεp : waveAE.HasMetricReconBound εp) (hεv : velAE.HasMetricReconBound εv)
    (q : Measure (V × P)) [IsProbabilityMeasure q]
    (h₁ : Integrable (fun vp : V × P ↦
      absErrorLoss ((⟨velAE, waveAE, fwdL, inducedInverseLatent fInv velAE waveAE⟩ :
        LatentTranslationPair V P Vtilde Ptilde).inverseOp vp.2) (fInv vp.2)) q)
    (h₂ : Integrable (fun vp : V × P ↦ absErrorLoss (fInv vp.2) vp.1) q) :
    expectedInverseRisk
        (⟨velAE, waveAE, fwdL, inducedInverseLatent fInv velAE waveAE⟩ :
          LatentTranslationPair V P Vtilde Ptilde)
        absErrorLoss q ≤
      (KDv : ℝ) * KEv * KfInv * εp + εv + ∫ vp, absErrorLoss (fInv vp.2) vp.1 ∂q := by
  set G : LatentTranslationPair V P Vtilde Ptilde :=
    ⟨velAE, waveAE, fwdL, inducedInverseLatent fInv velAE waveAE⟩
  have htri := expectedInverseRisk_absError_le G fInv q h₁ h₂
  have hpt : ∀ vp : V × P,
      absErrorLoss (G.inverseOp vp.2) (fInv vp.2) ≤ (KDv : ℝ) * KEv * KfInv * εp + εv := by
    intro vp
    rw [absErrorLoss_def, ← dist_eq_norm]
    exact dist_inverseOp_inducedInverseLatent_le hfInv hEv hDv fwdL hεp hεv vp.2
  have hint : (∫ vp, absErrorLoss (G.inverseOp vp.2) (fInv vp.2) ∂q) ≤
      (KDv : ℝ) * KEv * KfInv * εp + εv := by
    calc
      ∫ vp, absErrorLoss (G.inverseOp vp.2) (fInv vp.2) ∂q
        ≤ ∫ _ : V × P, ((KDv : ℝ) * KEv * KfInv * εp + εv) ∂q :=
          integral_mono h₁ (integrable_const _) hpt
      _ = (KDv : ℝ) * KEv * KfInv * εp + εv := by
          rw [integral_const, probReal_univ, one_smul]
  linarith

/-- Expected inverse MAE risk bound when `q` is supported `q`-almost everywhere on the graph
`vp.1 = fInv vp.2` of the inverse operator `fInv`. -/
theorem expectedInverseRisk_inducedInverseLatent_le_of_ae {V P Vtilde Ptilde : Type*}
    [MeasurableSpace V] [MeasurableSpace P]
    [NormedAddCommGroup V] [PseudoMetricSpace P] [PseudoMetricSpace Vtilde]
    {fInv : P → V} {KfInv KEv KDv : NNReal} (hfInv : LipschitzWith KfInv fInv)
    {velAE : AutoencoderPair V Vtilde} {waveAE : AutoencoderPair P Ptilde}
    (hEv : LipschitzWith KEv velAE.encode) (hDv : LipschitzWith KDv velAE.decode)
    (fwdL : Vtilde → Ptilde) {εp εv : ℝ}
    (hεp : waveAE.HasMetricReconBound εp) (hεv : velAE.HasMetricReconBound εv)
    (q : Measure (V × P)) [IsProbabilityMeasure q]
    (hq : ∀ᵐ vp ∂q, vp.1 = fInv vp.2)
    (h₁ : Integrable (fun vp : V × P ↦
      absErrorLoss ((⟨velAE, waveAE, fwdL, inducedInverseLatent fInv velAE waveAE⟩ :
        LatentTranslationPair V P Vtilde Ptilde).inverseOp vp.2) (fInv vp.2)) q) :
    expectedInverseRisk
        (⟨velAE, waveAE, fwdL, inducedInverseLatent fInv velAE waveAE⟩ :
          LatentTranslationPair V P Vtilde Ptilde)
        absErrorLoss q ≤
      (KDv : ℝ) * KEv * KfInv * εp + εv := by
  have hzero : (fun vp : V × P ↦ absErrorLoss (fInv vp.2) vp.1) =ᵐ[q] fun _ ↦ (0 : ℝ) :=
    hq.mono fun vp hvp ↦ by dsimp only; rw [hvp, absErrorLoss_self]
  have h₂ : Integrable (fun vp : V × P ↦ absErrorLoss (fInv vp.2) vp.1) q :=
    (integrable_zero (V × P) ℝ q).congr hzero.symm
  have hint2 : (∫ vp, absErrorLoss (fInv vp.2) vp.1 ∂q) = 0 := by
    rw [integral_congr_ae hzero, integral_zero]
  have hbound :=
    expectedInverseRisk_inducedInverseLatent_le hfInv hEv hDv fwdL hεp hεv q h₁ h₂
  linarith

/-! ### Bijective and Homeomorphic Latent Unification -/

/-- Bijective latent translation equivalence `Vtilde ≃ Ptilde` induced by equivalences
`f : V ≃ P`, `eV : V ≃ Vtilde`, and `eP : P ≃ Ptilde`, with mutually inverse forward and inverse
latent translation maps. -/
def inducedLatentEquiv {V P Vtilde Ptilde : Type*}
    (f : V ≃ P) (eV : V ≃ Vtilde) (eP : P ≃ Ptilde) : Vtilde ≃ Ptilde where
  toFun := inducedForwardLatent f (AutoencoderPair.ofEquiv eV) (AutoencoderPair.ofEquiv eP)
  invFun :=
    inducedInverseLatent f.symm (AutoencoderPair.ofEquiv eV) (AutoencoderPair.ofEquiv eP)
  left_inv vtilde := by
    simp only [inducedForwardLatent_apply, inducedInverseLatent_apply,
      AutoencoderPair.ofEquiv_encode, AutoencoderPair.ofEquiv_decode,
      Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  right_inv ptilde := by
    simp only [inducedForwardLatent_apply, inducedInverseLatent_apply,
      AutoencoderPair.ofEquiv_encode, AutoencoderPair.ofEquiv_decode,
      Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- Forward evaluation of `inducedLatentEquiv`. -/
@[simp, grind =]
theorem inducedLatentEquiv_apply {V P Vtilde Ptilde : Type*}
    (f : V ≃ P) (eV : V ≃ Vtilde) (eP : P ≃ Ptilde) (vtilde : Vtilde) :
    inducedLatentEquiv f eV eP vtilde =
      inducedForwardLatent f (AutoencoderPair.ofEquiv eV) (AutoencoderPair.ofEquiv eP) vtilde :=
  rfl

/-- Inverse evaluation of `inducedLatentEquiv`. -/
@[simp, grind =]
theorem inducedLatentEquiv_symm_apply {V P Vtilde Ptilde : Type*}
    (f : V ≃ P) (eV : V ≃ Vtilde) (eP : P ≃ Ptilde) (ptilde : Ptilde) :
    (inducedLatentEquiv f eV eP).symm ptilde =
      inducedInverseLatent f.symm
        (AutoencoderPair.ofEquiv eV) (AutoencoderPair.ofEquiv eP) ptilde :=
  rfl

/-- Homeomorphic latent translation equivalence `Vtilde ≃ₜ Ptilde` induced by homeomorphisms
`f : V ≃ₜ P`, `hV : V ≃ₜ Vtilde`, and `hP : P ≃ₜ Ptilde`. -/
def inducedLatentHomeomorph {V P Vtilde Ptilde : Type*}
    [TopologicalSpace V] [TopologicalSpace P]
    [TopologicalSpace Vtilde] [TopologicalSpace Ptilde]
    (f : V ≃ₜ P) (hV : V ≃ₜ Vtilde) (hP : P ≃ₜ Ptilde) : Vtilde ≃ₜ Ptilde where
  toEquiv := inducedLatentEquiv f.toEquiv hV.toEquiv hP.toEquiv
  continuous_toFun := by
    have hcont : Continuous (fun vtilde : Vtilde ↦ hP (f (hV.symm vtilde))) := by fun_prop
    refine hcont.congr fun vtilde ↦ ?_
    change hP (f (hV.symm vtilde)) = inducedLatentEquiv f.toEquiv hV.toEquiv hP.toEquiv vtilde
    rw [inducedLatentEquiv_apply, inducedForwardLatent_apply,
      AutoencoderPair.ofEquiv_encode, AutoencoderPair.ofEquiv_decode]
    rfl
  continuous_invFun := by
    have hcont : Continuous (fun ptilde : Ptilde ↦ hV (f.symm (hP.symm ptilde))) := by fun_prop
    refine hcont.congr fun ptilde ↦ ?_
    change hV (f.symm (hP.symm ptilde)) =
      (inducedLatentEquiv f.toEquiv hV.toEquiv hP.toEquiv).symm ptilde
    rw [inducedLatentEquiv_symm_apply, inducedInverseLatent_apply,
      AutoencoderPair.ofEquiv_encode, AutoencoderPair.ofEquiv_decode]
    rfl

/-- Underlying equivalence of `inducedLatentHomeomorph`. -/
theorem inducedLatentHomeomorph_toEquiv {V P Vtilde Ptilde : Type*}
    [TopologicalSpace V] [TopologicalSpace P]
    [TopologicalSpace Vtilde] [TopologicalSpace Ptilde]
    (f : V ≃ₜ P) (hV : V ≃ₜ Vtilde) (hP : P ≃ₜ Ptilde) :
    (inducedLatentHomeomorph f hV hP).toEquiv =
      inducedLatentEquiv f.toEquiv hV.toEquiv hP.toEquiv :=
  rfl

/-- Forward evaluation of `inducedLatentHomeomorph`. -/
@[simp, grind =]
theorem inducedLatentHomeomorph_apply {V P Vtilde Ptilde : Type*}
    [TopologicalSpace V] [TopologicalSpace P]
    [TopologicalSpace Vtilde] [TopologicalSpace Ptilde]
    (f : V ≃ₜ P) (hV : V ≃ₜ Vtilde) (hP : P ≃ₜ Ptilde) (vtilde : Vtilde) :
    inducedLatentHomeomorph f hV hP vtilde =
      inducedForwardLatent f
        (AutoencoderPair.ofEquiv hV.toEquiv) (AutoencoderPair.ofEquiv hP.toEquiv) vtilde :=
  rfl

/-- Inverse evaluation of `inducedLatentHomeomorph`. -/
@[simp, grind =]
theorem inducedLatentHomeomorph_symm_apply {V P Vtilde Ptilde : Type*}
    [TopologicalSpace V] [TopologicalSpace P]
    [TopologicalSpace Vtilde] [TopologicalSpace Ptilde]
    (f : V ≃ₜ P) (hV : V ≃ₜ Vtilde) (hP : P ≃ₜ Ptilde) (ptilde : Ptilde) :
    (inducedLatentHomeomorph f hV hP).symm ptilde =
      inducedInverseLatent f.symm
        (AutoencoderPair.ofEquiv hV.toEquiv) (AutoencoderPair.ofEquiv hP.toEquiv) ptilde :=
  rfl

/-- Bidirectional unification theorem: coupling `AutoencoderPair.ofEquiv eV` and
`AutoencoderPair.ofEquiv eP` via `inducedLatentEquiv f eV eP` and its inverse simultaneously
recovers `f` as `forwardOp`, recovers `f.symm` as `inverseOp`, satisfies exact cycle consistency,
and achieves zero reconstruction and joint expected MAE risks on the graph of `f`. -/
theorem inducedLatentEquiv_unifies_gfi {V P Vtilde Ptilde : Type*}
    [MeasurableSpace V] [MeasurableSpace P]
    [NormedAddCommGroup V] [NormedAddCommGroup P]
    (f : V ≃ P) (eV : V ≃ Vtilde) (eP : P ≃ Ptilde)
    (q : Measure (V × P)) (hq : ∀ᵐ vp ∂q, vp.2 = f vp.1) :
    let G : LatentTranslationPair V P Vtilde Ptilde :=
      ⟨AutoencoderPair.ofEquiv eV, AutoencoderPair.ofEquiv eP,
        inducedLatentEquiv f eV eP, (inducedLatentEquiv f eV eP).symm⟩
    (∀ v, G.forwardOp v = f v) ∧
    (∀ p, G.inverseOp p = f.symm p) ∧
    (∀ v, G.inverseOp (G.forwardOp v) = v) ∧
    (∀ p, G.forwardOp (G.inverseOp p) = p) ∧
    expectedVelReconRisk G absErrorLoss q = 0 ∧
    expectedWaveReconRisk G absErrorLoss q = 0 ∧
    expectedJointRisk G absErrorLoss absErrorLoss q = 0 := by
  intro G
  have hfwd : ∀ v, G.forwardOp v = f v := fun v ↦
    forwardOp_inducedForwardLatent_eq_of_exact f
      (AutoencoderPair.ofEquiv eV) (AutoencoderPair.ofEquiv eP)
      (inducedLatentEquiv f eV eP).symm
      (AutoencoderPair.isExactReconstruction_ofEquiv eV)
      (AutoencoderPair.isExactReconstruction_ofEquiv eP) v
  have hinv : ∀ p, G.inverseOp p = f.symm p := fun p ↦
    inverseOp_inducedInverseLatent_eq_of_exact f
      (AutoencoderPair.ofEquiv eV) (AutoencoderPair.ofEquiv eP)
      (inducedLatentEquiv f eV eP)
      (AutoencoderPair.isExactReconstruction_ofEquiv eP)
      (AutoencoderPair.isExactReconstruction_ofEquiv eV) p
  have hcycV : ∀ v, G.inverseOp (G.forwardOp v) = v := fun v ↦ by
    rw [hfwd v, hinv (f v), f.symm_apply_apply]
  have hcycP : ∀ p, G.forwardOp (G.inverseOp p) = p := fun p ↦ by
    rw [hinv p, hfwd (f.symm p), f.apply_symm_apply]
  have hzeroVel : (fun vp : V × P ↦ absErrorLoss (G.velAE.reconstruct vp.1) vp.1) =ᵐ[q]
      fun _ ↦ (0 : ℝ) :=
    ae_of_all q fun vp ↦ by
      dsimp only
      rw [AutoencoderPair.reconstruct_apply]
      rw [AutoencoderPair.isExactReconstruction_ofEquiv eV vp.1, absErrorLoss_self]
  have hzeroWave : (fun vp : V × P ↦ absErrorLoss (G.waveAE.reconstruct vp.2) vp.2) =ᵐ[q]
      fun _ ↦ (0 : ℝ) :=
    ae_of_all q fun vp ↦ by
      dsimp only
      rw [AutoencoderPair.reconstruct_apply]
      rw [AutoencoderPair.isExactReconstruction_ofEquiv eP vp.2, absErrorLoss_self]
  have hvelRisk : expectedVelReconRisk G absErrorLoss q = 0 := by
    rw [expectedVelReconRisk_def, integral_congr_ae hzeroVel, integral_zero]
  have hwaveRisk : expectedWaveReconRisk G absErrorLoss q = 0 := by
    rw [expectedWaveReconRisk_def, integral_congr_ae hzeroWave, integral_zero]
  have hzeroF : (fun vp : V × P ↦ absErrorLoss (G.forwardOp vp.1) vp.2) =ᵐ[q]
      fun _ ↦ (0 : ℝ) :=
    hq.mono fun vp hvp ↦ by dsimp only; rw [hfwd vp.1, hvp, absErrorLoss_self]
  have hzeroI : (fun vp : V × P ↦ absErrorLoss (G.inverseOp vp.2) vp.1) =ᵐ[q]
      fun _ ↦ (0 : ℝ) :=
    hq.mono fun vp hvp ↦ by
      dsimp only
      rw [hinv vp.2, hvp, f.symm_apply_apply, absErrorLoss_self]
  have hrisk : expectedJointRisk G absErrorLoss absErrorLoss q = 0 := by
    rw [expectedJointRisk_def, expectedForwardRisk_def, expectedInverseRisk_def,
      integral_congr_ae hzeroF, integral_congr_ae hzeroI, integral_zero, add_zero]
  exact ⟨hfwd, hinv, hcycV, hcycP, hvelRisk, hwaveRisk, hrisk⟩

/-- Non-vacuity witness showing that exact forward latent translation holds for genuinely
non-bijective encoder-decoder pairs with unequal latent dimensions (`ℝ²` and `ℝ³`). -/
theorem exists_nonbijective_unequal_dim_latent_translation :
    ∃ (velAE : AutoencoderPair ℝ (ℝ × ℝ)) (waveAE : AutoencoderPair (ℝ × ℝ) (ℝ × ℝ × ℝ))
      (f : ℝ → ℝ × ℝ),
      velAE.IsExactReconstruction ∧ ¬ velAE.IsLatentRightInverse ∧
      waveAE.IsExactReconstruction ∧ ¬ waveAE.IsLatentRightInverse ∧
      ∀ v, (⟨velAE, waveAE, inducedForwardLatent f velAE waveAE,
        fun y ↦ (y.1, y.2.1)⟩ :
          LatentTranslationPair ℝ (ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ × ℝ)).forwardOp v = f v := by
  refine ⟨⟨fun v ↦ (v, 0), Prod.fst⟩, ⟨fun p ↦ (p.1, p.2, 0), fun y ↦ (y.1, y.2.1)⟩,
    fun v ↦ (2 * v, v + 1), ?_, ?_, ?_, ?_, ?_⟩
  · exact (AutoencoderPair.isExactReconstruction_iff _).mpr fun _ ↦ rfl
  · intro h
    have h01 := (AutoencoderPair.isLatentRightInverse_iff _).mp h (0, 1)
    exact zero_ne_one (congrArg Prod.snd h01)
  · exact (AutoencoderPair.isExactReconstruction_iff _).mpr fun _ ↦ rfl
  · intro h
    have h001 := (AutoencoderPair.isLatentRightInverse_iff _).mp h (0, 0, 1)
    exact zero_ne_one (congrArg (fun x ↦ x.2.2) h001)
  · exact forwardOp_inducedForwardLatent_eq_of_exact _ _ _ _
      ((AutoencoderPair.isExactReconstruction_iff _).mpr fun _ ↦ rfl)
      ((AutoencoderPair.isExactReconstruction_iff _).mpr fun _ ↦ rfl)

end

end Papers.arxiv_2410_11247
