module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Gupta, Medha Sawhney, Arka Daw,
   Youzuo Lin, Anuj Karpatne, "A Unified Framework for Forward and Inverse Problems in
   Subsurface Imaging using Latent Space Translations", arXiv:2410.11247 (v3),
   https://arxiv.org/abs/2410.11247v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11247.WaveEquation
public import Papers.arxiv_2410_11247.GfiFramework
public import Papers.arxiv_2410_11247.LatentTranslationTheory
public import Papers.arxiv_2410_11247.Architectures
public import PaperLib.Analysis.Calculus.InvertibleMap.AffineCoupling
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Concrete Subsurface Imaging Benchmarks and End-to-End GFI Instantiations

Concrete, non-degenerate instantiations and quantitative risk separations for the Generalized
Forward-Inverse (GFI) subsurface imaging framework under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_11247.iuNetCouplingTwoLayer`,
  `Papers.arxiv_2410_11247.iuNetCouplingTwoLayer_apply`,
  `Papers.arxiv_2410_11247.iuNetCouplingTwoLayer_symm_eq`,
  `Papers.arxiv_2410_11247.iuNetCouplingTwoLayer_not_additive`: two-stage alternating nonlinear
  affine-coupling RealNVP / IU-Net homeomorphism on `Fin 2 → ℝ`, with explicit forward evaluation,
  reversed-list inverse characterization, and nonlinearity proof.
* `Papers.arxiv_2410_11247.openFwiCouplingHomeomorph`,
  `Papers.arxiv_2410_11247.openFwiCouplingHomeomorph_apply`,
  `Papers.arxiv_2410_11247.openFwiCouplingHomeomorph_symm_apply`,
  `Papers.arxiv_2410_11247.openFwiCouplingHomeomorph_not_additive`: explicit nonlinear affine
  coupling homeomorphism directly on the `(128, 70, 70)` OpenFWI spatial latent space.
* `Papers.arxiv_2410_11247.liftedAutoencoderPair`,
  `Papers.arxiv_2410_11247.liftedAutoencoderPair_isExactReconstruction`,
  `Papers.arxiv_2410_11247.liftedAutoencoderPair_not_isLatentRightInverse`,
  `Papers.arxiv_2410_11247.subspaceAutoencoderPair`,
  `Papers.arxiv_2410_11247.subspaceAutoencoderPair_isLatentRightInverse`,
  `Papers.arxiv_2410_11247.subspaceAutoencoderPair_not_isExactReconstruction`: exact
  reconstruction versus latent right-inverse separation between zero-padded dimension augmentation
  and coordinate projection.
* `Papers.arxiv_2410_11247.normalizedXNetBenchmark`,
  `Papers.arxiv_2410_11247.benchmarkJointMeasure`,
  `Papers.arxiv_2410_11247.instIsProbabilityMeasureBenchmarkJointMeasure`,
  `Papers.arxiv_2410_11247.normalizedXNetBenchmark_risks_zero`,
  `Papers.arxiv_2410_11247.identityTranslationBenchmark_strictly_positive_risk`: normalized
  nonlinear Invertible X-Net benchmark coupling min-max velocity normalization on `[1500, 4500]`
  and signed log-normalization with `iuNetCouplingTwoLayer`, proving exact zero expected forward,
  inverse, joint, and cycle-consistency risks over a two-point probability measure versus strictly
  positive risk under identity latent translation.
* `Papers.arxiv_2410_11247.concreteAutoLinearBridge`,
  `Papers.arxiv_2410_11247.concreteLatentUNetBridge`,
  `Papers.arxiv_2410_11247.openFwiNonlinearXNet`,
  `Papers.arxiv_2410_11247.openFwiNonlinearXNet_cycleVelocity_on_subspace`,
  `Papers.arxiv_2410_11247.gfi_end_to_end_subsurface_benchmark`: concrete cross-dimensional
  Auto-Linear bridge, manifold-regularized Latent U-Net strict penalty separation, nonlinear
  OpenFWI Invertible X-Net velocity cycle consistency, and end-to-end subsurface unification.

## Source correspondence

* `arXiv:2410.11247v3`, Section 1: continuous variable-velocity acoustic
  wave solution witnessed in `gfi_end_to_end_subsurface_benchmark`.
* `arXiv:2410.11247v3`, Section 3.1–3.4 and Appendix Section D.2: `iuNetCouplingTwoLayer`,
  `normalizedXNetBenchmark`,
  `benchmarkJointMeasure`, `normalizedXNetBenchmark_risks_zero`, and
  `identityTranslationBenchmark_strictly_positive_risk`.
* `arXiv:2410.11247v3`, Section 3.2 and Appendix Section C: `liftedAutoencoderPair`,
  `subspaceAutoencoderPair`, and `concreteAutoLinearBridge`.
* `arXiv:2410.11247v3`, Section 3.3, Section 5.1.3, and Appendix Section F.3:
  `concreteLatentUNetBridge` and manifold-regularized forward objective strict inequality.
* `arXiv:2410.11247v3`, Section 4.1, Appendix Section A (`Table 2`), Appendix Section B, and
  Appendix Section D.3 (`Table 3`): `openFwiCouplingHomeomorph`, `openFwiNonlinearXNet`, and
  `openFwiNonlinearXNet_cycleVelocity_on_subspace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_11247

open MeasureTheory

/-! ### 1. Nonlinear Multi-Layer IU-Net Coupling Homeomorphisms -/

section NonlinearCouplingLayers

open PaperLib

/-- Scale map for the second affine coupling layer on `Fin 2 → ℝ`, fixing coordinate `0` and
scaling coordinate `1` by `exp (x 0)`. -/
def iuNetSecondScale (x : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 1 then x 0 else 0

/-- Definitional unfolding of `iuNetSecondScale`. -/
theorem iuNetSecondScale_def (x : Fin 2 → ℝ) (i : Fin 2) :
    iuNetSecondScale x i = if i = 1 then x 0 else 0 :=
  rfl

/-- Shift map for the second affine coupling layer on `Fin 2 → ℝ`, translating coordinate `1` by
`(x 0) ^ 2 + 1`. -/
def iuNetSecondShift (x : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 1 then (x 0) ^ 2 + 1 else 0

/-- Definitional unfolding of `iuNetSecondShift`. -/
theorem iuNetSecondShift_def (x : Fin 2 → ℝ) (i : Fin 2) :
    iuNetSecondShift x i = if i = 1 then (x 0) ^ 2 + 1 else 0 :=
  rfl

/-- Prefix dependence of `iuNetSecondScale` on coordinate `0`. -/
theorem iuNetSecondScale_dependsOnlyOnPrefix :
    Analysis.DependsOnlyOnPrefix 1 iuNetSecondScale := by
  intro x y hxy
  have h0 : x 0 = y 0 := hxy 0 Nat.zero_lt_one
  funext i
  simp [iuNetSecondScale_def, h0]

/-- Prefix dependence of `iuNetSecondShift` on coordinate `0`. -/
theorem iuNetSecondShift_dependsOnlyOnPrefix :
    Analysis.DependsOnlyOnPrefix 1 iuNetSecondShift := by
  intro x y hxy
  have h0 : x 0 = y 0 := hxy 0 Nat.zero_lt_one
  funext i
  simp [iuNetSecondShift_def, h0]

/-- Continuity of `iuNetSecondScale`. -/
theorem continuous_iuNetSecondScale : Continuous iuNetSecondScale := by
  refine continuous_pi fun i ↦ ?_
  simp_rw [iuNetSecondScale_def]
  split_ifs
  · exact continuous_apply (0 : Fin 2)
  · exact continuous_const

/-- Continuity of `iuNetSecondShift`. -/
theorem continuous_iuNetSecondShift : Continuous iuNetSecondShift := by
  refine continuous_pi fun i ↦ ?_
  simp_rw [iuNetSecondShift_def]
  split_ifs
  · exact ((continuous_apply (0 : Fin 2)).pow 2).add continuous_const
  · exact continuous_const

/-- Second nonlinear affine coupling homeomorphism `(x₀, x₁) ↦ (x₀, x₁ * exp x₀ + x₀² + 1)` on
`Fin 2 → ℝ`. -/
noncomputable def iuNetSecondCoupling : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) :=
  Analysis.affineCouplingHomeomorph 1 iuNetSecondScale iuNetSecondShift
    iuNetSecondScale_dependsOnlyOnPrefix iuNetSecondShift_dependsOnlyOnPrefix
    continuous_iuNetSecondScale continuous_iuNetSecondShift

/-- First coordinate of `iuNetSecondCoupling`. -/
@[simp]
theorem iuNetSecondCoupling_apply_zero (x : Fin 2 → ℝ) :
    iuNetSecondCoupling x 0 = x 0 := by
  change Analysis.affineCouplingForward 1 iuNetSecondScale iuNetSecondShift x 0 = x 0
  exact Analysis.affineCouplingForward_of_lt (by decide : (0 : Fin 2).val < 1)

/-- Second coordinate of `iuNetSecondCoupling`. -/
@[simp]
theorem iuNetSecondCoupling_apply_one (x : Fin 2 → ℝ) :
    iuNetSecondCoupling x 1 = x 1 * Real.exp (x 0) + (x 0) ^ 2 + 1 := by
  change Analysis.affineCouplingForward 1 iuNetSecondScale iuNetSecondShift x 1 = _
  rw [Analysis.affineCouplingForward_of_le (by decide : 1 ≤ (1 : Fin 2).val)]
  simp [iuNetSecondScale_def, iuNetSecondShift_def]
  ring

/-- Two-stage alternating nonlinear RealNVP / IU-Net homeomorphism on `Fin 2 → ℝ` composing
`Analysis.exampleCouplingHomeomorph`, a coordinate swap `Equiv.swap 0 1`, and
`iuNetSecondCoupling`. -/
noncomputable def iuNetCouplingTwoLayer : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) :=
  Analysis.composeHomeomorphList
    [Analysis.exampleCouplingHomeomorph,
     Analysis.permLayerHomeomorph (Equiv.swap 0 1),
     iuNetSecondCoupling]

/-- Definitional list-composition form of `iuNetCouplingTwoLayer`. -/
theorem iuNetCouplingTwoLayer_def :
    iuNetCouplingTwoLayer =
      Analysis.composeHomeomorphList
        [Analysis.exampleCouplingHomeomorph,
         Analysis.permLayerHomeomorph (Equiv.swap 0 1),
         iuNetSecondCoupling] :=
  rfl

/-- First coordinate evaluation of `iuNetCouplingTwoLayer`. -/
@[simp]
theorem iuNetCouplingTwoLayer_apply_zero (x : Fin 2 → ℝ) :
    iuNetCouplingTwoLayer x 0 = x 1 * Real.exp (x 0) + (x 0) ^ 2 := by
  rw [iuNetCouplingTwoLayer_def, Analysis.composeHomeomorphList_cons,
    Analysis.composeHomeomorphList_cons, Analysis.composeHomeomorphList_cons,
    Analysis.composeHomeomorphList_nil]
  simp [Analysis.permLayerFun_def, Analysis.exampleCouplingHomeomorph_apply_one]

/-- Second coordinate evaluation of `iuNetCouplingTwoLayer`. -/
@[simp]
theorem iuNetCouplingTwoLayer_apply_one (x : Fin 2 → ℝ) :
    iuNetCouplingTwoLayer x 1 =
      x 0 * Real.exp (x 1 * Real.exp (x 0) + (x 0) ^ 2) +
        (x 1 * Real.exp (x 0) + (x 0) ^ 2) ^ 2 + 1 := by
  rw [iuNetCouplingTwoLayer_def, Analysis.composeHomeomorphList_cons,
    Analysis.composeHomeomorphList_cons, Analysis.composeHomeomorphList_cons,
    Analysis.composeHomeomorphList_nil]
  simp [Analysis.permLayerFun_def, Analysis.exampleCouplingHomeomorph_apply_zero,
    Analysis.exampleCouplingHomeomorph_apply_one]

/-- Explicit coordinate vector formula for `iuNetCouplingTwoLayer`. -/
theorem iuNetCouplingTwoLayer_apply (x : Fin 2 → ℝ) :
    iuNetCouplingTwoLayer x =
      ![x 1 * Real.exp (x 0) + (x 0) ^ 2,
        x 0 * Real.exp (x 1 * Real.exp (x 0) + (x 0) ^ 2) +
          (x 1 * Real.exp (x 0) + (x 0) ^ 2) ^ 2 + 1] := by
  ext i
  fin_cases i
  · exact iuNetCouplingTwoLayer_apply_zero x
  · exact iuNetCouplingTwoLayer_apply_one x

/-- Reversed-list inverse formula for `iuNetCouplingTwoLayer`. -/
theorem iuNetCouplingTwoLayer_symm_eq :
    iuNetCouplingTwoLayer.symm =
      Analysis.composeHomeomorphList
        [iuNetSecondCoupling.symm,
         Analysis.permLayerHomeomorph (Equiv.swap 0 1),
         Analysis.exampleCouplingHomeomorph.symm] := by
  rw [iuNetCouplingTwoLayer_def, Analysis.composeHomeomorphList_symm_eq]
  simp [Analysis.permLayerHomeomorph_symm]

/-- `iuNetCouplingTwoLayer` is genuinely nonlinear (it fails additivity). -/
theorem iuNetCouplingTwoLayer_not_additive :
    ¬ ∀ x y : Fin 2 → ℝ,
      iuNetCouplingTwoLayer (x + y) = iuNetCouplingTwoLayer x + iuNetCouplingTwoLayer y := by
  intro hadd
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have h0 := congrFun (hadd x x) 0
  simp only [Pi.add_apply, iuNetCouplingTwoLayer_apply_zero] at h0
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 0 := rfl
  rw [hx0, hx1] at h0
  norm_num at h0

/-- Forward map of the nonlinear affine coupling layer on `openFwiLatentSpace`, fixing all
coordinates except `(1, 0, 0)` and mapping `(1, 0, 0)` to
`z (1, 0, 0) * Real.exp (z (0, 0, 0)) + (z (0, 0, 0)) ^ 2`. -/
noncomputable def openFwiCouplingFun (z : openFwiLatentSpace) : openFwiLatentSpace :=
  WithLp.toLp 2 fun idx : Fin 128 × Fin 70 × Fin 70 ↦
    if idx = (1, 0, 0) then
      z (1, 0, 0) * Real.exp (z (0, 0, 0)) + (z (0, 0, 0)) ^ 2
    else z idx

/-- Inverse map of `openFwiCouplingFun` on `openFwiLatentSpace`. -/
noncomputable def openFwiCouplingInv (w : openFwiLatentSpace) : openFwiLatentSpace :=
  WithLp.toLp 2 fun idx : Fin 128 × Fin 70 × Fin 70 ↦
    if idx = (1, 0, 0) then
      Real.exp (-(w (0, 0, 0))) * (w (1, 0, 0) - (w (0, 0, 0)) ^ 2)
    else w idx

/-- Left-inverse identity for `openFwiCouplingInv` and `openFwiCouplingFun`. -/
theorem openFwiCouplingInv_openFwiCouplingFun (z : openFwiLatentSpace) :
    openFwiCouplingInv (openFwiCouplingFun z) = z := by
  ext idx
  have h01 : ((0, 0, 0) : Fin 128 × Fin 70 × Fin 70) ≠ (1, 0, 0) := by decide
  by_cases hidx : idx = (1, 0, 0)
  · subst hidx
    simp only [openFwiCouplingInv, openFwiCouplingFun, PiLp.toLp_apply, ↓reduceIte, h01]
    rw [add_sub_cancel_right, ← mul_assoc, mul_comm (Real.exp (-(z (0, 0, 0)))) (z (1, 0, 0)),
      mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  · simp only [openFwiCouplingInv, openFwiCouplingFun, PiLp.toLp_apply, hidx, ↓reduceIte]

/-- Right-inverse identity for `openFwiCouplingFun` and `openFwiCouplingInv`. -/
theorem openFwiCouplingFun_openFwiCouplingInv (w : openFwiLatentSpace) :
    openFwiCouplingFun (openFwiCouplingInv w) = w := by
  ext idx
  have h01 : ((0, 0, 0) : Fin 128 × Fin 70 × Fin 70) ≠ (1, 0, 0) := by decide
  by_cases hidx : idx = (1, 0, 0)
  · subst hidx
    simp only [openFwiCouplingFun, openFwiCouplingInv, PiLp.toLp_apply, ↓reduceIte, h01]
    rw [mul_comm (Real.exp (-(w (0, 0, 0)))) _, mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, mul_one, sub_add_cancel]
  · simp only [openFwiCouplingFun, openFwiCouplingInv, PiLp.toLp_apply, hidx, ↓reduceIte]

/-- Continuity of `openFwiCouplingFun` on `openFwiLatentSpace`. -/
theorem continuous_openFwiCouplingFun : Continuous openFwiCouplingFun := by
  refine (PiLp.lipschitzWith_toLp 2 (fun _ : Fin 128 × Fin 70 × Fin 70 ↦ ℝ)).continuous.comp ?_
  refine continuous_pi fun idx ↦ ?_
  have h0 : Continuous fun z : openFwiLatentSpace ↦ z (0, 0, 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) ((0, 0, 0) : Fin 128 × Fin 70 × Fin 70)).continuous
  have h1 : Continuous fun z : openFwiLatentSpace ↦ z (1, 0, 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) ((1, 0, 0) : Fin 128 × Fin 70 × Fin 70)).continuous
  split_ifs
  · exact (h1.mul (Real.continuous_exp.comp h0)).add (h0.pow 2)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) idx).continuous

/-- Continuity of `openFwiCouplingInv` on `openFwiLatentSpace`. -/
theorem continuous_openFwiCouplingInv : Continuous openFwiCouplingInv := by
  refine (PiLp.lipschitzWith_toLp 2 (fun _ : Fin 128 × Fin 70 × Fin 70 ↦ ℝ)).continuous.comp ?_
  refine continuous_pi fun idx ↦ ?_
  have h0 : Continuous fun w : openFwiLatentSpace ↦ w (0, 0, 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) ((0, 0, 0) : Fin 128 × Fin 70 × Fin 70)).continuous
  have h1 : Continuous fun w : openFwiLatentSpace ↦ w (1, 0, 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) ((1, 0, 0) : Fin 128 × Fin 70 × Fin 70)).continuous
  split_ifs
  · exact (Real.continuous_exp.comp h0.neg).mul (h1.sub (h0.pow 2))
  · exact (EuclideanSpace.proj (𝕜 := ℝ) idx).continuous

/-- Explicit nonlinear affine-coupling homeomorphism on the `(128, 70, 70)` OpenFWI spatial
latent space. -/
noncomputable def openFwiCouplingHomeomorph : openFwiLatentSpace ≃ₜ openFwiLatentSpace where
  toFun := openFwiCouplingFun
  invFun := openFwiCouplingInv
  left_inv := openFwiCouplingInv_openFwiCouplingFun
  right_inv := openFwiCouplingFun_openFwiCouplingInv
  continuous_toFun := continuous_openFwiCouplingFun
  continuous_invFun := continuous_openFwiCouplingInv

/-- Coordinate evaluation of `openFwiCouplingHomeomorph`. -/
@[simp]
theorem openFwiCouplingHomeomorph_apply (z : openFwiLatentSpace)
    (idx : Fin 128 × Fin 70 × Fin 70) :
    openFwiCouplingHomeomorph z idx =
      if idx = (1, 0, 0) then
        z (1, 0, 0) * Real.exp (z (0, 0, 0)) + (z (0, 0, 0)) ^ 2
      else z idx :=
  rfl

/-- Inverse coordinate evaluation of `openFwiCouplingHomeomorph`. -/
@[simp]
theorem openFwiCouplingHomeomorph_symm_apply (w : openFwiLatentSpace)
    (idx : Fin 128 × Fin 70 × Fin 70) :
    openFwiCouplingHomeomorph.symm w idx =
      if idx = (1, 0, 0) then
        Real.exp (-(w (0, 0, 0))) * (w (1, 0, 0) - (w (0, 0, 0)) ^ 2)
      else w idx :=
  rfl

/-- `openFwiCouplingHomeomorph` is genuinely nonlinear (it fails additivity). -/
theorem openFwiCouplingHomeomorph_not_additive :
    ¬ ∀ z₁ z₂ : openFwiLatentSpace,
      openFwiCouplingHomeomorph (z₁ + z₂) =
        openFwiCouplingHomeomorph z₁ + openFwiCouplingHomeomorph z₂ := by
  intro hadd
  let z : openFwiLatentSpace := EuclideanSpace.single ((0, 0, 0) : Fin 128 × Fin 70 × Fin 70) 1
  have h1 := congrArg (fun f : openFwiLatentSpace ↦ f (1, 0, 0)) (hadd z z)
  have h01 : ((1, 0, 0) : Fin 128 × Fin 70 × Fin 70) ≠ (0, 0, 0) := by decide
  have hz0 : z (0, 0, 0) = 1 := by simp [z]
  have hz1 : z (1, 0, 0) = 0 := by simp [z, h01]
  simp only [PiLp.add_apply, openFwiCouplingHomeomorph_apply, ↓reduceIte, hz0, hz1] at h1
  norm_num at h1

end NonlinearCouplingLayers

/-! ### 2. Dimension Augmentation vs Bottleneck Projection Autoencoders -/

namespace Analysis

/-- Zero-pad embedding from `Fin m → ℝ` into `Fin n → ℝ` for `m ≤ n`. -/
def zeroPadEmbed {m n : ℕ} (h : m ≤ n) (x : Fin m → ℝ) (i : Fin n) : ℝ :=
  let _ := h
  if hi : i.val < m then x ⟨i.val, hi⟩ else 0

private lemma zeroPadEmbed_of_lt {m n : ℕ} (h : m ≤ n) (x : Fin m → ℝ) {i : Fin n}
    (hi : i.val < m) : zeroPadEmbed h x i = x ⟨i.val, hi⟩ :=
  dite_eq_left hi

private lemma zeroPadEmbed_of_le {m n : ℕ} (h : m ≤ n) (x : Fin m → ℝ) {i : Fin n}
    (hi : m ≤ i.val) : zeroPadEmbed h x i = 0 :=
  dite_eq_right (Nat.not_lt.mpr hi)

private lemma zeroPadEmbed_add {m n : ℕ} (h : m ≤ n) (u v : Fin m → ℝ) :
    zeroPadEmbed h (u + v) = zeroPadEmbed h u + zeroPadEmbed h v := by
  ext i
  simp only [zeroPadEmbed, Pi.add_apply]
  split_ifs <;> simp

private lemma zeroPadEmbed_smul {m n : ℕ} (h : m ≤ n) (c : ℝ) (v : Fin m → ℝ) :
    zeroPadEmbed h (c • v) = c • zeroPadEmbed h v := by
  ext i
  simp only [zeroPadEmbed, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Coordinate prefix projection from `Fin n → ℝ` onto `Fin m → ℝ` for `m ≤ n`. -/
def coordPrefix {m n : ℕ} (h : m ≤ n) (w : Fin n → ℝ) (i : Fin m) : ℝ :=
  w ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩

private lemma coordPrefix_def {m n : ℕ} (h : m ≤ n) (w : Fin n → ℝ) (i : Fin m) :
    coordPrefix h w i = w ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩ :=
  rfl

private lemma coordPrefix_zeroPadEmbed {m n : ℕ} (h : m ≤ n) (x : Fin m → ℝ) :
    coordPrefix h (zeroPadEmbed h x) = x := by
  ext i
  simp [coordPrefix, zeroPadEmbed, i.isLt]

end Analysis

section DimensionAugmentationVsBottleneck

/-- Dimension-augmenting autoencoder pair lifting `Fin 2 → ℝ` into `Fin 3 → ℝ` by zero-padding
and decoding via prefix projection. -/
def liftedAutoencoderPair : AutoencoderPair (Fin 2 → ℝ) (Fin 3 → ℝ) where
  encode := Analysis.zeroPadEmbed (by decide : 2 ≤ 3)
  decode := Analysis.coordPrefix (by decide : 2 ≤ 3)

@[simp]
theorem liftedAutoencoderPair_encode :
    liftedAutoencoderPair.encode = Analysis.zeroPadEmbed (by decide : 2 ≤ 3) :=
  rfl

@[simp]
theorem liftedAutoencoderPair_decode :
    liftedAutoencoderPair.decode = Analysis.coordPrefix (by decide : 2 ≤ 3) :=
  rfl

/-- Zero-padded lifting achieves exact reconstruction on `Fin 2 → ℝ`. -/
theorem liftedAutoencoderPair_isExactReconstruction :
    liftedAutoencoderPair.IsExactReconstruction := by
  rw [AutoencoderPair.isExactReconstruction_iff]
  intro x
  exact Analysis.coordPrefix_zeroPadEmbed (by decide : 2 ≤ 3) x

private lemma zeroPadEmbed_coordPrefix_ne_basisTwo :
    Analysis.zeroPadEmbed (by decide : 2 ≤ 3)
        (Analysis.coordPrefix (by decide : 2 ≤ 3) (fun i : Fin 3 ↦ if i = 2 then (1 : ℝ) else 0)) ≠
      fun i : Fin 3 ↦ if i = 2 then 1 else 0 := by
  intro heq
  have h2 := congrFun heq 2
  rw [Analysis.zeroPadEmbed_of_le (by decide : 2 ≤ 3) _ (by decide : 2 ≤ (2 : Fin 3).val)] at h2
  norm_num at h2

/-- Zero-padded lifting fails the latent right-inverse property on `Fin 3 → ℝ`. -/
theorem liftedAutoencoderPair_not_isLatentRightInverse :
    ¬ liftedAutoencoderPair.IsLatentRightInverse := by
  rw [AutoencoderPair.isLatentRightInverse_iff]
  intro h
  have hz := h (fun i : Fin 3 ↦ if i = 2 then 1 else 0)
  simp only [liftedAutoencoderPair_encode, liftedAutoencoderPair_decode] at hz
  exact zeroPadEmbed_coordPrefix_ne_basisTwo hz

/-- Bottleneck projection autoencoder pair compressing `Fin 3 → ℝ` onto `Fin 2 → ℝ` by prefix
projection and decoding via zero-padding. -/
def subspaceAutoencoderPair : AutoencoderPair (Fin 3 → ℝ) (Fin 2 → ℝ) where
  encode := Analysis.coordPrefix (by decide : 2 ≤ 3)
  decode := Analysis.zeroPadEmbed (by decide : 2 ≤ 3)

@[simp]
theorem subspaceAutoencoderPair_encode :
    subspaceAutoencoderPair.encode = Analysis.coordPrefix (by decide : 2 ≤ 3) :=
  rfl

@[simp]
theorem subspaceAutoencoderPair_decode :
    subspaceAutoencoderPair.decode = Analysis.zeroPadEmbed (by decide : 2 ≤ 3) :=
  rfl

/-- Bottleneck coordinate projection satisfies the latent right-inverse property on `Fin 2 → ℝ`. -/
theorem subspaceAutoencoderPair_isLatentRightInverse :
    subspaceAutoencoderPair.IsLatentRightInverse := by
  rw [AutoencoderPair.isLatentRightInverse_iff]
  intro z
  exact Analysis.coordPrefix_zeroPadEmbed (by decide : 2 ≤ 3) z

/-- Bottleneck coordinate projection fails exact reconstruction on `Fin 3 → ℝ`. -/
theorem subspaceAutoencoderPair_not_isExactReconstruction :
    ¬ subspaceAutoencoderPair.IsExactReconstruction := by
  rw [AutoencoderPair.isExactReconstruction_iff]
  intro h
  have hx := h (fun i : Fin 3 ↦ if i = 2 then 1 else 0)
  simp only [subspaceAutoencoderPair_encode, subspaceAutoencoderPair_decode] at hx
  exact zeroPadEmbed_coordPrefix_ne_basisTwo hx

end DimensionAugmentationVsBottleneck

/-! ### 3. Normalized Nonlinear Invertible X-Net & Two-Point Probability Measure Risk Separation -/

section NormalizedXNetRiskSeparation

/-- Canonical homeomorphism between `EuclideanSpace ℝ ι` and `ι → ℝ` for finite index types. -/
noncomputable def piLpHomeomorph (ι : Type*) [Fintype ι] : EuclideanSpace ℝ ι ≃ₜ (ι → ℝ) where
  toEquiv := WithLp.equiv 2 (ι → ℝ)
  continuous_toFun := (PiLp.lipschitzWith_ofLp 2 (fun _ : ι ↦ ℝ)).continuous
  continuous_invFun := (PiLp.lipschitzWith_toLp 2 (fun _ : ι ↦ ℝ)).continuous

@[simp]
theorem piLpHomeomorph_apply {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) (i : ι) :
    piLpHomeomorph ι v i = v i :=
  rfl

@[simp]
theorem piLpHomeomorph_symm_apply {ι : Type*} [Fintype ι] (z : ι → ℝ) (i : ι) :
    (piLpHomeomorph ι).symm z i = z i :=
  rfl

/-- Coordinatewise min-max velocity normalization homeomorphism from `EuclideanSpace ℝ (Fin 2)` to
`Fin 2 → ℝ` over the OpenFWI velocity range `[1500, 4500]`. -/
noncomputable def velNormHomeomorph : EuclideanSpace ℝ (Fin 2) ≃ₜ (Fin 2 → ℝ) :=
  (piLpHomeomorph (Fin 2)).trans
    (Homeomorph.piCongrRight fun _ : Fin 2 ↦ minMaxNormHomeomorph 1500 4500 (by norm_num))

@[simp]
theorem velNormHomeomorph_apply (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    velNormHomeomorph v i = minMaxNormHomeomorph 1500 4500 (by norm_num) (v i) :=
  rfl

@[simp]
theorem velNormHomeomorph_symm_apply (z : Fin 2 → ℝ) (i : Fin 2) :
    velNormHomeomorph.symm z i = (minMaxNormHomeomorph 1500 4500 (by norm_num)).symm (z i) :=
  rfl

/-- Coordinatewise signed logarithmic waveform normalization homeomorphism from
`EuclideanSpace ℝ (Fin 2)` to `Fin 2 → ℝ`. -/
noncomputable def waveNormHomeomorph : EuclideanSpace ℝ (Fin 2) ≃ₜ (Fin 2 → ℝ) :=
  (piLpHomeomorph (Fin 2)).trans
    (Homeomorph.piCongrRight fun _ : Fin 2 ↦ signedLogNormHomeomorph)

@[simp]
theorem waveNormHomeomorph_apply (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    waveNormHomeomorph p i = signedLogNormHomeomorph (p i) :=
  rfl

@[simp]
theorem waveNormHomeomorph_symm_apply (z : Fin 2 → ℝ) (i : Fin 2) :
    waveNormHomeomorph.symm z i = signedLogNormHomeomorph.symm (z i) :=
  rfl

/-- Normalized nonlinear Invertible X-Net benchmark coupling min-max velocity normalization on
`[1500, 4500]`, signed logarithmic waveform normalization, and `iuNetCouplingTwoLayer`. -/
noncomputable def normalizedXNetBenchmark :
    InvertibleXNetBridge (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (Fin 2 → ℝ) where
  velAE := AutoencoderPair.ofHomeomorph velNormHomeomorph
  waveAE := AutoencoderPair.ofHomeomorph waveNormHomeomorph
  iuNet := iuNetCouplingTwoLayer

/-- Definitional unfolding of `normalizedXNetBenchmark`. -/
theorem normalizedXNetBenchmark_def :
    normalizedXNetBenchmark =
      ⟨AutoencoderPair.ofHomeomorph velNormHomeomorph,
       AutoencoderPair.ofHomeomorph waveNormHomeomorph,
       iuNetCouplingTwoLayer⟩ :=
  rfl

/-- Identity-translation baseline replacing `iuNetCouplingTwoLayer` by `Homeomorph.refl` while
retaining identical velocity and waveform normalizers. -/
noncomputable def identityTranslationBenchmark :
    InvertibleXNetBridge (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (Fin 2 → ℝ) where
  velAE := AutoencoderPair.ofHomeomorph velNormHomeomorph
  waveAE := AutoencoderPair.ofHomeomorph waveNormHomeomorph
  iuNet := Homeomorph.refl (Fin 2 → ℝ)

/-- Definitional unfolding of `identityTranslationBenchmark`. -/
theorem identityTranslationBenchmark_def :
    identityTranslationBenchmark =
      ⟨AutoencoderPair.ofHomeomorph velNormHomeomorph,
       AutoencoderPair.ofHomeomorph waveNormHomeomorph,
       Homeomorph.refl (Fin 2 → ℝ)⟩ :=
  rfl

/-- First benchmark velocity vector `(1500, 1500)` at the lower bound of `[1500, 4500]`. -/
noncomputable def benchmarkVelZero : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1500, 1500]

/-- Second benchmark velocity vector `(1500, 4500)` spanning `[1500, 4500]`. -/
noncomputable def benchmarkVelOne : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1500, 4500]

/-- The two benchmark velocity vectors `benchmarkVelZero` and `benchmarkVelOne` are distinct. -/
theorem benchmarkVel_ne : benchmarkVelZero ≠ benchmarkVelOne := by
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  norm_num [benchmarkVelZero, benchmarkVelOne] at h1

/-- Exact forward waveform image of `benchmarkVelZero` under `normalizedXNetBenchmark`. -/
noncomputable def benchmarkWaveZero : EuclideanSpace ℝ (Fin 2) :=
  normalizedXNetBenchmark.toLatentTranslationPair.forwardOp benchmarkVelZero

/-- Exact forward waveform image of `benchmarkVelOne` under `normalizedXNetBenchmark`. -/
noncomputable def benchmarkWaveOne : EuclideanSpace ℝ (Fin 2) :=
  normalizedXNetBenchmark.toLatentTranslationPair.forwardOp benchmarkVelOne

/-- The two benchmark waveform vectors `benchmarkWaveZero` and `benchmarkWaveOne` are distinct by
homeomorphism injectivity. -/
theorem benchmarkWave_ne : benchmarkWaveZero ≠ benchmarkWaveOne := by
  intro h
  apply benchmarkVel_ne
  change waveNormHomeomorph.symm (iuNetCouplingTwoLayer (velNormHomeomorph benchmarkVelZero)) =
    waveNormHomeomorph.symm (iuNetCouplingTwoLayer (velNormHomeomorph benchmarkVelOne)) at h
  exact velNormHomeomorph.injective
    (iuNetCouplingTwoLayer.injective (waveNormHomeomorph.symm.injective h))

/-- Non-singleton two-point joint probability measure supported equally on
`(benchmarkVelZero, benchmarkWaveZero)` and `(benchmarkVelOne, benchmarkWaveOne)`. -/
noncomputable def benchmarkJointMeasure :
    Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ENNReal) • Measure.dirac (benchmarkVelZero, benchmarkWaveZero) +
    (1 / 2 : ENNReal) • Measure.dirac (benchmarkVelOne, benchmarkWaveOne)

/-- Definitional unfolding of `benchmarkJointMeasure`. -/
theorem benchmarkJointMeasure_def :
    benchmarkJointMeasure =
      (1 / 2 : ENNReal) • Measure.dirac (benchmarkVelZero, benchmarkWaveZero) +
        (1 / 2 : ENNReal) • Measure.dirac (benchmarkVelOne, benchmarkWaveOne) :=
  rfl

/-- `benchmarkJointMeasure` is a probability measure (`benchmarkJointMeasure univ = 1`). -/
noncomputable instance instIsProbabilityMeasureBenchmarkJointMeasure :
    IsProbabilityMeasure benchmarkJointMeasure where
  measure_univ := by
    rw [benchmarkJointMeasure_def]
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

private lemma integral_two_point_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a₀ a₁ : α) (f : α → ℝ) :
    ∫ x, f x ∂((1 / 2 : ENNReal) • Measure.dirac a₀ + (1 / 2 : ENNReal) • Measure.dirac a₁) =
      (1 / 2 : ℝ) * f a₀ + (1 / 2 : ℝ) * f a₁ := by
  have h0 : Integrable f ((1 / 2 : ENNReal) • Measure.dirac a₀) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h1 : Integrable f ((1 / 2 : ENNReal) • Measure.dirac a₁) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

private lemma two_point_integral_pos {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a₀ a₁ : α) {f : α → ℝ} (h0 : 0 < f a₀) (h1 : 0 ≤ f a₁) :
    0 < ∫ x, f x
      ∂((1 / 2 : ENNReal) • Measure.dirac a₀ + (1 / 2 : ENNReal) • Measure.dirac a₁) := by
  rw [integral_two_point_dirac]
  linarith

private lemma xnet_all_risks_zero_of_diag {V P Z : Type*} [TopologicalSpace Z]
    [MeasurableSpace V] [MeasurableSpace P]
    [MeasurableSingletonClass V] [MeasurableSingletonClass P]
    (X : InvertibleXNetBridge V P Z)
    (hVelEx : X.velAE.IsExactReconstruction) (hVelRt : X.velAE.IsLatentRightInverse)
    (hWaveEx : X.waveAE.IsExactReconstruction) (hWaveRt : X.waveAE.IsLatentRightInverse)
    (lossP : P → P → ℝ) (lossV : V → V → ℝ)
    (hZeroP : ∀ p, lossP p p = 0) (hZeroV : ∀ v, lossV v v = 0)
    (v₀ v₁ : V) :
    let p₀ := X.toLatentTranslationPair.forwardOp v₀
    let p₁ := X.toLatentTranslationPair.forwardOp v₁
    let q : Measure (V × P) :=
      (1 / 2 : ENNReal) • Measure.dirac (v₀, p₀) + (1 / 2 : ENNReal) • Measure.dirac (v₁, p₁)
    expectedForwardRisk X.toLatentTranslationPair lossP q = 0 ∧
    expectedInverseRisk X.toLatentTranslationPair lossV q = 0 ∧
    expectedJointRisk X.toLatentTranslationPair lossP lossV q = 0 ∧
    cycleConsistencyRisk X lossP lossV q = 0 ∧
    xnetCycleJointRisk X lossP lossV q = 0 := by
  intro p₀ p₁ q
  have hinv0 : X.toLatentTranslationPair.inverseOp p₀ = v₀ := by
    rw [← X.cycleVelocity_def, X.cycleVelocity_eq_id hWaveRt hVelEx v₀]
  have hinv1 : X.toLatentTranslationPair.inverseOp p₁ = v₁ := by
    rw [← X.cycleVelocity_def, X.cycleVelocity_eq_id hWaveRt hVelEx v₁]
  rw [LatentTranslationPair.inverseOp_apply] at hinv0 hinv1
  have hfwd : expectedForwardRisk X.toLatentTranslationPair lossP q = 0 := by
    rw [expectedForwardRisk_def, integral_two_point_dirac]
    simp [p₀, p₁, hZeroP]
  have hinv : expectedInverseRisk X.toLatentTranslationPair lossV q = 0 := by
    rw [expectedInverseRisk_def, integral_two_point_dirac]
    simp [hinv0, hinv1, hZeroV]
  have hjoint : expectedJointRisk X.toLatentTranslationPair lossP lossV q = 0 := by
    rw [expectedJointRisk_def, hfwd, hinv, add_zero]
  have hcyc : cycleConsistencyRisk X lossP lossV q = 0 :=
    cycleConsistencyRisk_eq_zero_of_optimal X lossP lossV hVelEx hVelRt hWaveEx hWaveRt
      hZeroP hZeroV q
  have hxnet : xnetCycleJointRisk X lossP lossV q = 0 := by
    rw [xnetCycleJointRisk_def, hjoint, hcyc, add_zero]
  exact ⟨hfwd, hinv, hjoint, hcyc, hxnet⟩

/-- All expected supervised, joint, and cycle-consistency risks of `normalizedXNetBenchmark` vanish
identically under both `absErrorLoss` and `squaredErrorLoss` on `benchmarkJointMeasure`. -/
theorem normalizedXNetBenchmark_risks_zero :
    (expectedForwardRisk normalizedXNetBenchmark.toLatentTranslationPair
        absErrorLoss benchmarkJointMeasure = 0 ∧
      expectedInverseRisk normalizedXNetBenchmark.toLatentTranslationPair
        absErrorLoss benchmarkJointMeasure = 0 ∧
      expectedJointRisk normalizedXNetBenchmark.toLatentTranslationPair
        absErrorLoss absErrorLoss benchmarkJointMeasure = 0 ∧
      cycleConsistencyRisk normalizedXNetBenchmark
        absErrorLoss absErrorLoss benchmarkJointMeasure = 0 ∧
      xnetCycleJointRisk normalizedXNetBenchmark
        absErrorLoss absErrorLoss benchmarkJointMeasure = 0) ∧
    (expectedForwardRisk normalizedXNetBenchmark.toLatentTranslationPair
        squaredErrorLoss benchmarkJointMeasure = 0 ∧
      expectedInverseRisk normalizedXNetBenchmark.toLatentTranslationPair
        squaredErrorLoss benchmarkJointMeasure = 0 ∧
      expectedJointRisk normalizedXNetBenchmark.toLatentTranslationPair
        squaredErrorLoss squaredErrorLoss benchmarkJointMeasure = 0 ∧
      cycleConsistencyRisk normalizedXNetBenchmark
        squaredErrorLoss squaredErrorLoss benchmarkJointMeasure = 0 ∧
      xnetCycleJointRisk normalizedXNetBenchmark
        squaredErrorLoss squaredErrorLoss benchmarkJointMeasure = 0) := by
  have hVelEx : normalizedXNetBenchmark.velAE.IsExactReconstruction :=
    AutoencoderPair.isExactReconstruction_ofHomeomorph velNormHomeomorph
  have hVelRt : normalizedXNetBenchmark.velAE.IsLatentRightInverse :=
    AutoencoderPair.isLatentRightInverse_ofHomeomorph velNormHomeomorph
  have hWaveEx : normalizedXNetBenchmark.waveAE.IsExactReconstruction :=
    AutoencoderPair.isExactReconstruction_ofHomeomorph waveNormHomeomorph
  have hWaveRt : normalizedXNetBenchmark.waveAE.IsLatentRightInverse :=
    AutoencoderPair.isLatentRightInverse_ofHomeomorph waveNormHomeomorph
  rw [benchmarkJointMeasure_def]
  exact ⟨xnet_all_risks_zero_of_diag normalizedXNetBenchmark hVelEx hVelRt hWaveEx hWaveRt
      absErrorLoss absErrorLoss absErrorLoss_self absErrorLoss_self
      benchmarkVelZero benchmarkVelOne,
    xnet_all_risks_zero_of_diag normalizedXNetBenchmark hVelEx hVelRt hWaveEx hWaveRt
      squaredErrorLoss squaredErrorLoss squaredErrorLoss_self squaredErrorLoss_self
      benchmarkVelZero benchmarkVelOne⟩

private lemma velNormHomeomorph_benchmarkVelZero :
    velNormHomeomorph benchmarkVelZero = 0 := by
  ext i
  fin_cases i
  · simp [velNormHomeomorph_apply, benchmarkVelZero, minMaxNormHomeomorph_apply]
  · simp [velNormHomeomorph_apply, benchmarkVelZero, minMaxNormHomeomorph_apply]

private lemma identity_forwardOp_ne_benchmarkWaveZero :
    identityTranslationBenchmark.toLatentTranslationPair.forwardOp benchmarkVelZero ≠
      benchmarkWaveZero := by
  intro heq
  have hlat :
      velNormHomeomorph benchmarkVelZero =
        iuNetCouplingTwoLayer (velNormHomeomorph benchmarkVelZero) := by
    apply waveNormHomeomorph.symm.injective
    change waveNormHomeomorph.symm (velNormHomeomorph benchmarkVelZero) =
      waveNormHomeomorph.symm (iuNetCouplingTwoLayer (velNormHomeomorph benchmarkVelZero)) at heq
    exact heq
  rw [velNormHomeomorph_benchmarkVelZero] at hlat
  have h1 := congrFun hlat 1
  simp only [Pi.zero_apply, iuNetCouplingTwoLayer_apply_one] at h1
  norm_num at h1

private lemma identity_inverseOp_ne_benchmarkVelZero :
    identityTranslationBenchmark.toLatentTranslationPair.inverseOp benchmarkWaveZero ≠
      benchmarkVelZero := by
  intro heq
  have hlat :
      iuNetCouplingTwoLayer (velNormHomeomorph benchmarkVelZero) =
        velNormHomeomorph benchmarkVelZero := by
    change velNormHomeomorph.symm (waveNormHomeomorph
      (waveNormHomeomorph.symm (iuNetCouplingTwoLayer (velNormHomeomorph benchmarkVelZero)))) =
      benchmarkVelZero at heq
    rw [waveNormHomeomorph.apply_symm_apply] at heq
    have h0 :
        velNormHomeomorph.symm (iuNetCouplingTwoLayer (velNormHomeomorph benchmarkVelZero)) =
          velNormHomeomorph.symm (velNormHomeomorph benchmarkVelZero) := by
      rw [velNormHomeomorph.symm_apply_apply]
      exact heq
    exact velNormHomeomorph.symm.injective h0
  rw [velNormHomeomorph_benchmarkVelZero] at hlat
  have h1 := congrFun hlat 1
  simp only [Pi.zero_apply, iuNetCouplingTwoLayer_apply_one] at h1
  norm_num at h1

/-- Replacing the nonlinear IU-Net coupling `iuNetCouplingTwoLayer` with identity latent
translation yields strictly positive expected forward and inverse risks under both `absErrorLoss`
and `squaredErrorLoss` on `benchmarkJointMeasure`. -/
theorem identityTranslationBenchmark_strictly_positive_risk :
    (0 < expectedForwardRisk identityTranslationBenchmark.toLatentTranslationPair
        absErrorLoss benchmarkJointMeasure ∧
      0 < expectedInverseRisk identityTranslationBenchmark.toLatentTranslationPair
        absErrorLoss benchmarkJointMeasure) ∧
    (0 < expectedForwardRisk identityTranslationBenchmark.toLatentTranslationPair
        squaredErrorLoss benchmarkJointMeasure ∧
      0 < expectedInverseRisk identityTranslationBenchmark.toLatentTranslationPair
        squaredErrorLoss benchmarkJointMeasure) := by
  simp_rw [benchmarkJointMeasure_def, expectedForwardRisk_def, expectedInverseRisk_def]
  refine ⟨⟨two_point_integral_pos _ _ ?_ (absErrorLoss_nonneg _ _),
      two_point_integral_pos _ _ ?_ (absErrorLoss_nonneg _ _)⟩,
    ⟨two_point_integral_pos _ _ ?_ (squaredErrorLoss_nonneg _ _),
      two_point_integral_pos _ _ ?_ (squaredErrorLoss_nonneg _ _)⟩⟩
  · rw [absErrorLoss_def]
    exact norm_sub_pos_iff.mpr identity_forwardOp_ne_benchmarkWaveZero
  · rw [absErrorLoss_def]
    exact norm_sub_pos_iff.mpr identity_inverseOp_ne_benchmarkVelZero
  · rw [squaredErrorLoss_def]
    exact sq_pos_of_pos (norm_sub_pos_iff.mpr identity_forwardOp_ne_benchmarkWaveZero)
  · rw [squaredErrorLoss_def]
    exact sq_pos_of_pos (norm_sub_pos_iff.mpr identity_inverseOp_ne_benchmarkVelZero)

end NormalizedXNetRiskSeparation

/-! ### 4. Concrete Multi-Architecture Benchmarks & End-to-End Subsurface Unification -/

section MultiArchitectureAndUnification

/-- Zero-padded linear embedding from `EuclideanSpace ℝ (Fin 2)` into
`EuclideanSpace ℝ (Fin 3)`. -/
def fwdPadLinearMap : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := WithLp.toLp 2 (Analysis.zeroPadEmbed (by decide : 2 ≤ 3) v)
  map_add' u v := by
    ext i
    exact congrFun (Analysis.zeroPadEmbed_add (by decide : 2 ≤ 3) u v) i
  map_smul' c v := by
    ext i
    exact congrFun (Analysis.zeroPadEmbed_smul (by decide : 2 ≤ 3) c v) i

/-- Coordinate prefix projection from `EuclideanSpace ℝ (Fin 3)` onto
`EuclideanSpace ℝ (Fin 2)`. -/
def invProjLinearMap : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun w := WithLp.toLp 2 (Analysis.coordPrefix (by decide : 2 ≤ 3) w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Isometric norm preservation for `fwdPadLinearMap`. -/
theorem norm_fwdPadLinearMap (v : EuclideanSpace ℝ (Fin 2)) :
    ‖fwdPadLinearMap v‖ = ‖v‖ := by
  have hsq : ‖fwdPadLinearMap v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three,
      Fin.sum_univ_two]
    change (Analysis.zeroPadEmbed (by decide : 2 ≤ 3) v 0) ^ 2 +
        (Analysis.zeroPadEmbed (by decide : 2 ≤ 3) v 1) ^ 2 +
        (Analysis.zeroPadEmbed (by decide : 2 ≤ 3) v 2) ^ 2 =
      v 0 ^ 2 + v 1 ^ 2
    rw [Analysis.zeroPadEmbed_of_lt (by decide : 2 ≤ 3) v (by decide : (0 : Fin 3).val < 2),
      Analysis.zeroPadEmbed_of_lt (by decide : 2 ≤ 3) v (by decide : (1 : Fin 3).val < 2),
      Analysis.zeroPadEmbed_of_le (by decide : 2 ≤ 3) v (by decide : 2 ≤ (2 : Fin 3).val)]
    have h0 : v ⟨(0 : Fin 3).val, by decide⟩ = v 0 := rfl
    have h1 : v ⟨(1 : Fin 3).val, by decide⟩ = v 1 := rfl
    rw [h0, h1]
    ring
  nlinarith [norm_nonneg (fwdPadLinearMap v), norm_nonneg v]

/-- Contractive norm bound for `invProjLinearMap`. -/
theorem norm_invProjLinearMap_le (w : EuclideanSpace ℝ (Fin 3)) :
    ‖invProjLinearMap w‖ ≤ ‖w‖ := by
  have hsq : ‖invProjLinearMap w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three,
      Fin.sum_univ_two]
    change (Analysis.coordPrefix (by decide : 2 ≤ 3) w 0) ^ 2 +
        (Analysis.coordPrefix (by decide : 2 ≤ 3) w 1) ^ 2 ≤
      w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2
    simp only [Analysis.coordPrefix_def]
    have h0 : w ⟨(0 : Fin 2).val, by decide⟩ = w 0 := rfl
    have h1 : w ⟨(1 : Fin 2).val, by decide⟩ = w 1 := rfl
    rw [h0, h1]
    linarith [sq_nonneg (w 2)]
  nlinarith [norm_nonneg (invProjLinearMap w), norm_nonneg w]

/-- Concrete cross-dimensional Auto-Linear bridge coupling `EuclideanSpace ℝ (Fin 2)` and
`EuclideanSpace ℝ (Fin 3)` via isometric zero-padded embedding and prefix projection. -/
noncomputable def concreteAutoLinearBridge :
    AutoLinearBridge (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3)) where
  velAE := AutoencoderPair.ofHomeomorph (Homeomorph.refl (EuclideanSpace ℝ (Fin 2)))
  waveAE := AutoencoderPair.ofHomeomorph (Homeomorph.refl (EuclideanSpace ℝ (Fin 3)))
  fwdLinear := fwdPadLinearMap.mkContinuous 1 fun v ↦
    by rw [one_mul]; exact (norm_fwdPadLinearMap v).le
  invLinear := invProjLinearMap.mkContinuous 1 fun w ↦
    by rw [one_mul]; exact norm_invProjLinearMap_le w

private lemma concreteAutoLinearBridge_fwdLinear_apply (v : EuclideanSpace ℝ (Fin 2)) :
    concreteAutoLinearBridge.fwdLinear v = fwdPadLinearMap v :=
  rfl

private lemma concreteAutoLinearBridge_invLinear_apply (w : EuclideanSpace ℝ (Fin 3)) :
    concreteAutoLinearBridge.invLinear w = invProjLinearMap w :=
  rfl

/-- Verification of nonzero cross-dimensional operators, exact unit operator norms, and unit
Lipschitz stability bounds for `concreteAutoLinearBridge`. -/
theorem concreteAutoLinearBridge_properties :
    concreteAutoLinearBridge.fwdLinear ≠ 0 ∧
    concreteAutoLinearBridge.invLinear ≠ 0 ∧
    IsEmpty (EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) ∧
    ‖concreteAutoLinearBridge.fwdLinear‖ = 1 ∧
    ‖concreteAutoLinearBridge.invLinear‖ = 1 ∧
    (∀ v₁ v₂ : EuclideanSpace ℝ (Fin 2),
      dist (concreteAutoLinearBridge.toLatentTranslationPair.forwardOp v₁)
        (concreteAutoLinearBridge.toLatentTranslationPair.forwardOp v₂) ≤ dist v₁ v₂) ∧
    (∀ p₁ p₂ : EuclideanSpace ℝ (Fin 3),
      dist (concreteAutoLinearBridge.toLatentTranslationPair.inverseOp p₁)
        (concreteAutoLinearBridge.toLatentTranslationPair.inverseOp p₂) ≤ dist p₁ p₂) := by
  have hfwd_le : ‖concreteAutoLinearBridge.fwdLinear‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le fwdPadLinearMap zero_le_one
      (fun v ↦ by rw [one_mul]; exact (norm_fwdPadLinearMap v).le)
  have hinv_le : ‖concreteAutoLinearBridge.invLinear‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le invProjLinearMap zero_le_one
      (fun w ↦ by rw [one_mul]; exact norm_invProjLinearMap_le w)
  have hfwd_ge : 1 ≤ ‖concreteAutoLinearBridge.fwdLinear‖ := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hmap : ‖concreteAutoLinearBridge.fwdLinear e₀‖ = 1 := by
      rw [concreteAutoLinearBridge_fwdLinear_apply, norm_fwdPadLinearMap, he₀]
    have hle := concreteAutoLinearBridge.fwdLinear.le_opNorm e₀
    rw [he₀, mul_one, hmap] at hle
    exact hle
  have hinv_ge : 1 ≤ ‖concreteAutoLinearBridge.invLinear‖ := by
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hmap : ‖concreteAutoLinearBridge.invLinear e₀‖ = 1 := by
      rw [concreteAutoLinearBridge_invLinear_apply]
      have hsq : ‖invProjLinearMap e₀‖ ^ 2 = 1 := by
        simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
        change (Analysis.coordPrefix (by decide : 2 ≤ 3) e₀ 0) ^ 2 +
            (Analysis.coordPrefix (by decide : 2 ≤ 3) e₀ 1) ^ 2 = 1
        simp [Analysis.coordPrefix_def, e₀]
      nlinarith [norm_nonneg (invProjLinearMap e₀)]
    have hle := concreteAutoLinearBridge.invLinear.le_opNorm e₀
    rw [he₀, mul_one, hmap] at hle
    exact hle
  have hfwd_norm : ‖concreteAutoLinearBridge.fwdLinear‖ = 1 := le_antisymm hfwd_le hfwd_ge
  have hinv_norm : ‖concreteAutoLinearBridge.invLinear‖ = 1 := le_antisymm hinv_le hinv_ge
  have hfwd_ne : concreteAutoLinearBridge.fwdLinear ≠ 0 := by
    intro h
    rw [h, norm_zero] at hfwd_norm
    exact zero_ne_one hfwd_norm
  have hinv_ne : concreteAutoLinearBridge.invLinear ≠ 0 := by
    intro h
    rw [h, norm_zero] at hinv_norm
    exact zero_ne_one hinv_norm
  have hdim : IsEmpty (EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    not_exists_continuousLinearEquiv_of_finrank_ne _ _ (by simp)
  have hLipVEnc : LipschitzWith 1 concreteAutoLinearBridge.velAE.encode := LipschitzWith.id
  have hLipWDec : LipschitzWith 1 concreteAutoLinearBridge.waveAE.decode := LipschitzWith.id
  have hLipWEnc : LipschitzWith 1 concreteAutoLinearBridge.waveAE.encode := LipschitzWith.id
  have hLipVDec : LipschitzWith 1 concreteAutoLinearBridge.velAE.decode := LipschitzWith.id
  refine ⟨hfwd_ne, hinv_ne, hdim, hfwd_norm, hinv_norm, fun v₁ v₂ ↦ ?_, fun p₁ p₂ ↦ ?_⟩
  · have hdist := concreteAutoLinearBridge.dist_forwardOp_le hLipVEnc hLipWDec v₁ v₂
    rw [hfwd_norm] at hdist
    simpa using hdist
  · have hdist := concreteAutoLinearBridge.dist_inverseOp_le hLipWEnc hLipVDec p₁ p₂
    rw [hinv_norm] at hdist
    simpa using hdist

/-- Rank-1 coordinate-projection autoencoder pair on `EuclideanSpace ℝ (Fin 2)`, projecting onto the
first coordinate and reconstructing with a zero second coordinate. -/
noncomputable def rankOneCoordAutoencoder :
    AutoencoderPair (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  encode x := EuclideanSpace.single 0 (x 0)
  decode z := EuclideanSpace.single 0 (z 0)

/-- Concrete Latent U-Net bridge built from `unetSkipStage` and non-exact rank-1 coordinate
autoencoders on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def concreteLatentUNetBridge :
    LatentUNetBridge (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) where
  velAE := rankOneCoordAutoencoder
  waveAE := rankOneCoordAutoencoder
  fwdUNet := unetSkipStage (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (fun w : ℝ ↦ w)
    (fun w : ℝ ↦ EuclideanSpace.single 0 w)
  invUNet := unetSkipStage (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
    (fun w : ℝ ↦ -(1 / 2 : ℝ) * w) (fun w : ℝ ↦ EuclideanSpace.single 0 w)

/-- Joint probability measure supported on `(![1, 1], ![2, 0])` and `(![0, 1], ![0, 0])` for
evaluating the Latent U-Net manifold regularization penalty. -/
noncomputable def unetBenchmarkMeasure :
    Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ENNReal) • Measure.dirac (WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![2, 0]) +
    (1 / 2 : ENNReal) • Measure.dirac (WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, 0])

/-- `unetBenchmarkMeasure` is a probability measure. -/
noncomputable instance instIsProbabilityMeasureUnetBenchmarkMeasure :
    IsProbabilityMeasure unetBenchmarkMeasure where
  measure_univ := by
    simp only [unetBenchmarkMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

/-- Non-exactness of the Latent U-Net autoencoders and strict manifold regularization penalty
`expectedForwardRisk < latentUNetManifoldForwardRisk` for every `0 < lam`. -/
theorem concreteLatentUNetBridge_manifold_penalty :
    ¬ concreteLatentUNetBridge.velAE.IsExactReconstruction ∧
    ¬ concreteLatentUNetBridge.waveAE.IsExactReconstruction ∧
    ∀ {lam : ℝ}, 0 < lam →
      expectedForwardRisk concreteLatentUNetBridge.toLatentTranslationPair
        absErrorLoss unetBenchmarkMeasure <
      latentUNetManifoldForwardRisk concreteLatentUNetBridge
        absErrorLoss absErrorLoss lam unetBenchmarkMeasure := by
  have hnonexact : ¬ rankOneCoordAutoencoder.IsExactReconstruction := by
    rw [AutoencoderPair.isExactReconstruction_iff]
    intro h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) (h (WithLp.toLp 2 ![0, 1]))
    simp [rankOneCoordAutoencoder] at h1
  refine ⟨hnonexact, hnonexact, fun {lam} hlam ↦ ?_⟩
  rw [latentUNetManifoldForwardRisk_def]
  have hvel : 0 < expectedVelReconRisk concreteLatentUNetBridge.toLatentTranslationPair
      absErrorLoss unetBenchmarkMeasure := by
    rw [expectedVelReconRisk_def, unetBenchmarkMeasure]
    refine two_point_integral_pos _ _ ?_ (absErrorLoss_nonneg _ _)
    rw [absErrorLoss_def, norm_sub_pos_iff]
    intro heq
    rw [AutoencoderPair.reconstruct_apply, LatentUNetBridge.toLatentTranslationPair_def] at heq
    have hc := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) heq
    simp [concreteLatentUNetBridge, rankOneCoordAutoencoder] at hc
  have hwave : 0 ≤ expectedWaveReconRisk concreteLatentUNetBridge.toLatentTranslationPair
      absErrorLoss unetBenchmarkMeasure :=
    expectedWaveReconRisk_nonneg _ absErrorLoss absErrorLoss_nonneg _
  have hpen : 0 < lam *
      (expectedVelReconRisk concreteLatentUNetBridge.toLatentTranslationPair
        absErrorLoss unetBenchmarkMeasure +
      expectedWaveReconRisk concreteLatentUNetBridge.toLatentTranslationPair
        absErrorLoss unetBenchmarkMeasure) :=
    mul_pos hlam (add_pos_of_pos_of_nonneg hvel hwave)
  linarith

/-- Explicit injective index map embedding OpenFWI waveform indices `(5, 1000, 70)` into OpenFWI
spatial latent indices `(128, 70, 70)`. -/
def openFwiWaveToLatentIndex (str : Fin 5 × Fin 1000 × Fin 70) :
    Fin 128 × Fin 70 × Fin 70 :=
  (⟨15 * str.1.val + str.2.1.val / 70, by omega⟩, ⟨str.2.1.val % 70, by omega⟩, str.2.2)

/-- Partial left-inverse index map from OpenFWI spatial latent indices `(128, 70, 70)` back to
OpenFWI waveform indices `(5, 1000, 70)`. -/
def openFwiLatentToWaveIndex (idx : Fin 128 × Fin 70 × Fin 70) :
    Option (Fin 5 × Fin 1000 × Fin 70) :=
  let sNat := idx.1.val / 15
  let qNat := idx.1.val % 15
  let tNat := 70 * qNat + idx.2.1.val
  if hs : sNat < 5 then
    if ht : tNat < 1000 then some (⟨sNat, hs⟩, ⟨tNat, ht⟩, idx.2.2) else none
  else none

private lemma openFwiLatentToWaveIndex_waveToLatent (str : Fin 5 × Fin 1000 × Fin 70) :
    openFwiLatentToWaveIndex (openFwiWaveToLatentIndex str) = some str := by
  rcases str with ⟨s, t, r⟩
  have hs_eq : (15 * s.val + t.val / 70) / 15 = s.val := by omega
  have hq_eq : (15 * s.val + t.val / 70) % 15 = t.val / 70 := by omega
  have ht_eq : 70 * ((15 * s.val + t.val / 70) % 15) + t.val % 70 = t.val := by omega
  simp only [openFwiLatentToWaveIndex, openFwiWaveToLatentIndex, hs_eq, s.isLt, ↓reduceDIte,
    ht_eq, t.isLt, Fin.eta]

private lemma openFwiWaveToLatentIndex_eq_of_some {idx : Fin 128 × Fin 70 × Fin 70}
    {str : Fin 5 × Fin 1000 × Fin 70} (h : openFwiLatentToWaveIndex idx = some str) :
    openFwiWaveToLatentIndex str = idx := by
  rcases idx with ⟨c, hcoord, w⟩
  dsimp only [openFwiLatentToWaveIndex] at h
  split_ifs at h with hs ht
  · cases h
    ext
    · simp only [openFwiWaveToLatentIndex]
      omega
    · simp only [openFwiWaveToLatentIndex]
      omega
    · rfl

/-- Velocity autoencoder embedding `openFwiVelocitySpace` `(1, 70, 70)` into channel `0` of
`openFwiLatentSpace` `(128, 70, 70)`. -/
noncomputable def openFwiVelSubspaceAE :
    AutoencoderPair openFwiVelocitySpace openFwiLatentSpace where
  encode v := WithLp.toLp 2 fun idx : Fin 128 × Fin 70 × Fin 70 ↦
    if idx.1 = 0 then v (0, idx.2.1, idx.2.2) else 0
  decode z := WithLp.toLp 2 fun idx : Fin 1 × Fin 70 × Fin 70 ↦ z (0, idx.2.1, idx.2.2)

@[simp]
theorem openFwiVelSubspaceAE_encode_apply (v : openFwiVelocitySpace)
    (idx : Fin 128 × Fin 70 × Fin 70) :
    openFwiVelSubspaceAE.encode v idx =
      if idx.1 = 0 then v (0, idx.2.1, idx.2.2) else 0 :=
  rfl

@[simp]
theorem openFwiVelSubspaceAE_decode_apply (z : openFwiLatentSpace)
    (idx : Fin 1 × Fin 70 × Fin 70) :
    openFwiVelSubspaceAE.decode z idx = z (0, idx.2.1, idx.2.2) :=
  rfl

/-- Waveform autoencoder embedding `openFwiWaveformSpace` `(5, 1000, 70)` into a `350,000`-mode
coordinate subspace of `openFwiLatentSpace` `(128, 70, 70)`. -/
noncomputable def openFwiWaveSubspaceAE :
    AutoencoderPair openFwiWaveformSpace openFwiLatentSpace where
  encode p := WithLp.toLp 2 fun idx : Fin 128 × Fin 70 × Fin 70 ↦
    match openFwiLatentToWaveIndex idx with
    | some str => p str
    | none => 0
  decode z := WithLp.toLp 2 fun str : Fin 5 × Fin 1000 × Fin 70 ↦
    z (openFwiWaveToLatentIndex str)

@[simp]
theorem openFwiWaveSubspaceAE_encode_apply (p : openFwiWaveformSpace)
    (idx : Fin 128 × Fin 70 × Fin 70) :
    openFwiWaveSubspaceAE.encode p idx =
      match openFwiLatentToWaveIndex idx with
      | some str => p str
      | none => 0 :=
  rfl

@[simp]
theorem openFwiWaveSubspaceAE_decode_apply (z : openFwiLatentSpace)
    (str : Fin 5 × Fin 1000 × Fin 70) :
    openFwiWaveSubspaceAE.decode z str = z (openFwiWaveToLatentIndex str) :=
  rfl

/-- Nontrivial Invertible X-Net bridge on the exact OpenFWI Hilbert spaces `(1, 70, 70)`,
`(5, 1000, 70)`, and `(128, 70, 70)` mediated by `openFwiCouplingHomeomorph`. -/
noncomputable def openFwiNonlinearXNet :
    InvertibleXNetBridge openFwiVelocitySpace openFwiWaveformSpace openFwiLatentSpace where
  velAE := openFwiVelSubspaceAE
  waveAE := openFwiWaveSubspaceAE
  iuNet := openFwiCouplingHomeomorph

@[simp]
theorem openFwiNonlinearXNet_velAE :
    openFwiNonlinearXNet.velAE = openFwiVelSubspaceAE :=
  rfl

@[simp]
theorem openFwiNonlinearXNet_waveAE :
    openFwiNonlinearXNet.waveAE = openFwiWaveSubspaceAE :=
  rfl

@[simp]
theorem openFwiNonlinearXNet_iuNet :
    openFwiNonlinearXNet.iuNet = openFwiCouplingHomeomorph :=
  rfl

/-- Exact velocity cycle consistency `cycleVelocity v = v` on the embedded OpenFWI velocity
subspace, even though `openFwiCouplingHomeomorph` nonlinearly couples channel `0` into channel `1`
and `waveAE` is only supported on the `350,000`-dimensional waveform subspace of `(128, 70, 70)`. -/
theorem openFwiNonlinearXNet_cycleVelocity_on_subspace (v : openFwiVelocitySpace) :
    openFwiNonlinearXNet.cycleVelocity v = v := by
  rw [openFwiNonlinearXNet.cycleVelocity_apply]
  have hlat :
      openFwiNonlinearXNet.waveAE.encode
          (openFwiNonlinearXNet.waveAE.decode
            (openFwiNonlinearXNet.iuNet (openFwiNonlinearXNet.velAE.encode v))) =
        openFwiNonlinearXNet.iuNet (openFwiNonlinearXNet.velAE.encode v) := by
    ext idx
    simp only [openFwiNonlinearXNet_waveAE, openFwiNonlinearXNet_iuNet,
      openFwiNonlinearXNet_velAE, openFwiWaveSubspaceAE_encode_apply,
      openFwiWaveSubspaceAE_decode_apply]
    cases hmatch : openFwiLatentToWaveIndex idx with
    | some str =>
      dsimp only
      rw [openFwiWaveToLatentIndex_eq_of_some hmatch]
    | none =>
      symm
      by_cases hidx1 : idx = (1, 0, 0)
      · subst hidx1
        have h100 :
            ((1, 0, 0) : Fin 128 × Fin 70 × Fin 70) =
              openFwiWaveToLatentIndex (0, ⟨70, by decide⟩, 0) := by
          ext <;> decide
        rw [h100, openFwiLatentToWaveIndex_waveToLatent] at hmatch
        cases hmatch
      · rw [openFwiCouplingHomeomorph_apply, ite_eq_right hidx1,
          openFwiVelSubspaceAE_encode_apply]
        split_ifs with hc0
        · have h0hw :
              idx = openFwiWaveToLatentIndex (0, ⟨idx.2.1.val, by omega⟩, idx.2.2) := by
            ext
            · simp [openFwiWaveToLatentIndex, hc0]
              omega
            · simp [openFwiWaveToLatentIndex]
              omega
            · rfl
          rw [h0hw, openFwiLatentToWaveIndex_waveToLatent] at hmatch
          cases hmatch
        · rfl
  rw [hlat, openFwiNonlinearXNet.iuNet_symm_apply]
  ext idx
  rcases idx with ⟨c, hcoord, w⟩
  fin_cases c
  simp

private lemma secondPartialDeriv_coord_sq (q : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    secondPartialDeriv j
      (fun q' : EuclideanSpace ℝ (Fin 3) ↦ q' 0 ^ 2 + q' 1 ^ 2 + q' 2 ^ 2) q = 2 := by
  rw [secondPartialDeriv_def]
  have hs : (fun τ : ℝ ↦
      (q + τ • EuclideanSpace.single j (1 : ℝ)) 0 ^ 2 +
      (q + τ • EuclideanSpace.single j (1 : ℝ)) 1 ^ 2 +
      (q + τ • EuclideanSpace.single j (1 : ℝ)) 2 ^ 2) =
      (fun τ : ℝ ↦
        (q 0 + (if (0 : Fin 3) = j then (1 : ℝ) else 0) * τ) ^ 2 +
        (q 1 + (if (1 : Fin 3) = j then (1 : ℝ) else 0) * τ) ^ 2 +
        (q 2 + (if (2 : Fin 3) = j then (1 : ℝ) else 0) * τ) ^ 2) := by
    ext τ
    simp [PiLp.add_apply, PiLp.smul_apply, mul_comm]
  have hterm : ∀ a b : ℝ, ContDiffAt ℝ 2 (fun τ : ℝ ↦ (a + b * τ) ^ 2) 0 := fun a b ↦
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).pow 2).contDiffAt
  have hderiv : ∀ a b : ℝ, iteratedDeriv 2 (fun τ : ℝ ↦ (a + b * τ) ^ 2) 0 = 2 * b ^ 2 := by
    intro a b
    have hf : ContDiff ℝ 2 (fun z : ℝ ↦ (a + z) ^ 2) := (contDiff_const.add contDiff_id).pow 2
    rw [iteratedDeriv_comp_const_mul hf b, iteratedDeriv_comp_const_add 2 (· ^ 2) a]
    simp [iteratedDeriv_pow 2 2]
    ring
  rw [hs, iteratedDeriv_fun_add ((hterm _ _).add (hterm _ _)) (hterm _ _),
    iteratedDeriv_fun_add (hterm _ _) (hterm _ _), hderiv, hderiv, hderiv]
  fin_cases j <;> norm_num

private lemma exists_continuous_variableVelocity_solution :
    ∃ (vPde : SubsurfaceVelocity) (sPde pPde : SpacetimeWavefield),
      (¬ ∃ c : ℝ, ∀ x, vPde x = c) ∧ Continuous vPde ∧
        IsAcousticWaveSolution vPde sPde pPde := by
  let vPde : SubsurfaceVelocity := fun x ↦ 1 + x 0 ^ 2 + x 1 ^ 2
  let sPde : SpacetimeWavefield := fun q ↦ 4 - 2 / (1 + q 0 ^ 2 + q 1 ^ 2) ^ 2
  let pPde : SpacetimeWavefield := fun q ↦ q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2
  have h0_2 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1_2 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have h0_3 : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.of_le le_top
  have h1_3 : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.of_le le_top
  have h2_3 : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.of_le le_top
  refine ⟨vPde, sPde, pPde, ?_, (continuous_const.add (h0_2.pow 2)).add (h1_2.pow 2), ?_⟩
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc (EuclideanSpace.single 0 (1 : ℝ))
    simp only [vPde, PiLp.zero_apply, PiLp.single_apply] at h0 h1
    norm_num at h0 h1
    linarith
  · rw [isAcousticWaveSolution_iff]
    refine ⟨?_, ((h0_3.pow 2).add (h1_3.pow 2)).add (h2_3.pow 2), fun q ↦ ?_⟩
    · rw [isPositiveVelocity_iff]
      intro x
      dsimp only [vPde]
      positivity
    · rw [acousticWaveOp_apply, secondPartialDeriv_coord_sq q 0, secondPartialDeriv_coord_sq q 1,
        secondPartialDeriv_coord_sq q 2]
      simp only [vPde, sPde, spatialCoords_apply, Fin.castSucc_zero, Fin.castSucc_one]
      ring

/-- Induced bijective forward operator `EuclideanSpace ℝ (Fin 2) ≃ EuclideanSpace ℝ (Fin 2)` for
`normalizedXNetBenchmark`. -/
noncomputable def benchmarkForwardEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ EuclideanSpace ℝ (Fin 2) :=
  velNormHomeomorph.toEquiv.trans
    (iuNetCouplingTwoLayer.toEquiv.trans waveNormHomeomorph.toEquiv.symm)

/-- End-to-end subsurface imaging benchmark simultaneously witnessing:
1. A non-constant strictly positive continuous variable-velocity acoustic wave solution;
2. All four OpenFWI Hilbert space dimensions (`4900`, `350000`, `627200`, `512`) and non-existence
   of linear isomorphisms between velocity and waveform spaces;
3. Bidirectional latent unification via `inducedLatentEquiv_unifies_gfi`;
4. Exact zero expected forward, inverse, joint, and cycle-consistency risks of
   `normalizedXNetBenchmark` over `benchmarkJointMeasure` versus strictly positive risk under
   identity latent translation; and
5. Genuine nonlinearity (`¬ additive`) of both `iuNetCouplingTwoLayer` and
   `openFwiCouplingHomeomorph`. -/
theorem gfi_end_to_end_subsurface_benchmark :
    (∃ (vPde : SubsurfaceVelocity) (sPde pPde : SpacetimeWavefield),
      (¬ ∃ c : ℝ, ∀ x, vPde x = c) ∧ Continuous vPde ∧ IsAcousticWaveSolution vPde sPde pPde) ∧
    ((Module.finrank ℝ openFwiVelocitySpace = 4900 ∧
      Module.finrank ℝ openFwiWaveformSpace = 350000 ∧
      Module.finrank ℝ openFwiLatentSpace = 627200 ∧
      Module.finrank ℝ bottleneckLatentSpace = 512) ∧
      IsEmpty (openFwiVelocitySpace ≃ₗ[ℝ] openFwiWaveformSpace)) ∧
    (let G : LatentTranslationPair (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (Fin 2 → ℝ) (Fin 2 → ℝ) :=
      ⟨AutoencoderPair.ofEquiv velNormHomeomorph.toEquiv,
       AutoencoderPair.ofEquiv waveNormHomeomorph.toEquiv,
       inducedLatentEquiv benchmarkForwardEquiv
         velNormHomeomorph.toEquiv waveNormHomeomorph.toEquiv,
       (inducedLatentEquiv benchmarkForwardEquiv
         velNormHomeomorph.toEquiv waveNormHomeomorph.toEquiv).symm⟩;
      (∀ v, G.forwardOp v = benchmarkForwardEquiv v) ∧
      (∀ p, G.inverseOp p = benchmarkForwardEquiv.symm p) ∧
      (∀ v, G.inverseOp (G.forwardOp v) = v) ∧
      (∀ p, G.forwardOp (G.inverseOp p) = p) ∧
      expectedVelReconRisk G absErrorLoss benchmarkJointMeasure = 0 ∧
      expectedWaveReconRisk G absErrorLoss benchmarkJointMeasure = 0 ∧
      expectedJointRisk G absErrorLoss absErrorLoss benchmarkJointMeasure = 0) ∧
    ((expectedForwardRisk normalizedXNetBenchmark.toLatentTranslationPair
        absErrorLoss benchmarkJointMeasure = 0 ∧
      expectedInverseRisk normalizedXNetBenchmark.toLatentTranslationPair
        absErrorLoss benchmarkJointMeasure = 0 ∧
      expectedJointRisk normalizedXNetBenchmark.toLatentTranslationPair
        absErrorLoss absErrorLoss benchmarkJointMeasure = 0 ∧
      cycleConsistencyRisk normalizedXNetBenchmark
        absErrorLoss absErrorLoss benchmarkJointMeasure = 0 ∧
      xnetCycleJointRisk normalizedXNetBenchmark
        absErrorLoss absErrorLoss benchmarkJointMeasure = 0) ∧
      0 < expectedForwardRisk identityTranslationBenchmark.toLatentTranslationPair
        absErrorLoss benchmarkJointMeasure ∧
      0 < expectedInverseRisk identityTranslationBenchmark.toLatentTranslationPair
        absErrorLoss benchmarkJointMeasure) ∧
    ((¬ ∀ x y : Fin 2 → ℝ,
        iuNetCouplingTwoLayer (x + y) = iuNetCouplingTwoLayer x + iuNetCouplingTwoLayer y) ∧
      (¬ ∀ z₁ z₂ : openFwiLatentSpace,
        openFwiCouplingHomeomorph (z₁ + z₂) =
          openFwiCouplingHomeomorph z₁ + openFwiCouplingHomeomorph z₂)) := by
  have hae : ∀ᵐ vp ∂benchmarkJointMeasure, vp.2 = benchmarkForwardEquiv vp.1 := by
    rw [benchmarkJointMeasure_def, ae_add_measure_iff]
    constructor
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_eq, Filter.eventually_pure]
      rfl
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_eq, Filter.eventually_pure]
      rfl
  exact ⟨exists_continuous_variableVelocity_solution,
    ⟨⟨finrank_openFwiVelocitySpace, finrank_openFwiWaveformSpace,
      finrank_openFwiLatentSpace, finrank_bottleneckLatentSpace⟩,
      openFwi_velocity_waveform_not_linearEquiv⟩,
    inducedLatentEquiv_unifies_gfi benchmarkForwardEquiv
      velNormHomeomorph.toEquiv waveNormHomeomorph.toEquiv benchmarkJointMeasure hae,
    ⟨normalizedXNetBenchmark_risks_zero.1, identityTranslationBenchmark_strictly_positive_risk.1⟩,
    ⟨iuNetCouplingTwoLayer_not_additive, openFwiCouplingHomeomorph_not_additive⟩⟩

end MultiArchitectureAndUnification

end Papers.arxiv_2410_11247
