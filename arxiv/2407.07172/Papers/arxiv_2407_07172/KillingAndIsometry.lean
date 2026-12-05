module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Z. Ali, Yu. L. Sachkov, "Lorentzian
   anti-de Sitter plane", arXiv:2407.07172v1, https://arxiv.org/abs/2407.07172v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import Mathlib.Algebra.Lie.Classical
public import Papers.arxiv_2407_07172.Basic
public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Killing Vector Fields, `sl(2, ℝ)` Isomorphism, and Isometry Reduction on AdS₂

Formalization of Sections 1.16–1.18 and 2.16–2.18 of A. Z. Ali and Yu. L. Sachkov,
"Lorentzian anti-de Sitter plane" (`arXiv:2407.07172v1`, Russian original).

## Main declarations

* `Papers.arxiv_2407_07172.adsCov`, `isLeviCivitaConnection_adsCov`,
  `isKillingField_adsMetric_iff_lieBracket`
* `Papers.arxiv_2407_07172.mlieBracket_frame_adsFrame1`,
  `mlieBracket_frame_adsFrame2`, `isKillingField_frame_iff_pde`
* `Papers.arxiv_2407_07172.killingX1`, `killingX2`, `killingX3`,
  `isKillingField_iff_exists_unique_coords`
* `Papers.arxiv_2407_07172.mlieBracket_killingX1_killingX2`,
  `mlieBracket_killingX2_killingX3`, `mlieBracket_killingX3_killingX1`
* `Papers.arxiv_2407_07172.adsKillingSubalgebra`, `adsKillingEquivSl2`,
  `finrank_adsKillingSubalgebra`
* `Papers.arxiv_2407_07172.adsTranslatePhi`, `hasDerivAt_adsTranslatePhi`
* `Papers.arxiv_2407_07172.adsBoostStep`, `adsBoost`, `adsBoost_add`,
  `adsBoost_axis`, `hasDerivAt_adsBoost`
* `Papers.arxiv_2407_07172.adsReduceToOrigin`, `adsReduceToOrigin_self`,
  `adsReduceToOrigin_four_cases`, `dist_eq_dist_origin_adsReduceToOrigin`,
  `isHomogeneousPseudoRiemannian_adsMetric`

## Source correspondence

* `variantAli.tex`:
  - §§1.16, 2.16 (`L421–449, L1741–1885`): `isKillingField_adsMetric_iff_lieBracket`,
    `mlieBracket_frame_adsFrame1`, `mlieBracket_frame_adsFrame2`,
    `isKillingField_frame_iff_pde`, `isKillingField_iff_exists_unique_coords`,
    `killingX1`, `killingX2`, `killingX3`, pairwise commutator identities,
    `adsKillingSubalgebra`, `adsKillingEquivSl2`, `finrank_adsKillingSubalgebra`.
  - §§1.17, 2.17 (`L450–474, L1887–1890`): phase portraits of `killingX1`, `killingX2`,
    `killingX3` (StreamPlot figures; explicit flows of `killingX1` and `killingX3` are proved
    in `adsTranslatePhi` and `adsBoost`).
  - §§1.18, 2.18 (`L476–479, L1891–1918`): `adsTranslatePhi`, `adsBoost`,
    `adsReduceToOrigin`, `adsReduceToOrigin_self`, `adsReduceToOrigin_four_cases`,
    `dist_eq_dist_origin_adsReduceToOrigin`, `isHomogeneousPseudoRiemannian_adsMetric`.

## Formalization Notes

None in §§1.16–1.18 / 2.16–2.18. All results are proved under standard Lean axioms.
-/

public section

open Bundle Filter Manifold MeasureTheory Set Topology TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace Papers.arxiv_2407_07172

/-! ### 1. Levi-Civita Connection, Lie-Bracket Killing Equation, and Frame PDEs -/

/-- The Levi-Civita connection of the Lorentzian anti-de Sitter metric `adsMetric`. -/
def adsCov :
    CovariantDerivative 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (fun q : ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :=
  adsMetric.leviCivitaConnection

theorem adsCov_def : adsCov = adsMetric.leviCivitaConnection := by rfl

/-- `adsCov` is the Levi-Civita connection of `adsMetric`. -/
theorem isLeviCivitaConnection_adsCov : adsMetric.IsLeviCivitaConnection adsCov :=
  adsMetric.isLeviCivitaConnection_leviCivitaConnection

/-- Lift a smooth vector field `V : ℝ × ℝ → ℝ × ℝ` to a smooth section of the tangent bundle. -/
def adsVFSection (V : ℝ × ℝ → ℝ × ℝ) (hV : ContDiff ℝ ∞ V) :
    Cₛ^∞⟮𝓘(ℝ, ℝ × ℝ); ℝ × ℝ, (TangentSpace 𝓘(ℝ, ℝ × ℝ) : ℝ × ℝ → Type _)⟯ where
  toFun q := (V q : TangentSpace 𝓘(ℝ, ℝ × ℝ) q)
  contMDiff_toFun x₀ := (contMDiffAt_section_iff x₀).2 <|
    hV.contMDiff.contMDiffAt.congr_of_eventuallyEq <|
      Filter.Eventually.of_forall fun x ↦ by
        change ((trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x₀)
          ⟨x, (V x : TangentSpace 𝓘(ℝ, ℝ × ℝ) x)⟩).2 = V x
        rw [trivializationAt_model_space_apply]

@[simp]
theorem adsVFSection_apply (V : ℝ × ℝ → ℝ × ℝ) (hV : ContDiff ℝ ∞ V) (q : ℝ × ℝ) :
    NormedSpace.fromTangentSpace q (adsVFSection V hV q) = V q := by rfl

private theorem adsVFSection_coe_eq (V : ℝ × ℝ → ℝ × ℝ) (hV : ContDiff ℝ ∞ V) :
    (⇑(adsVFSection V hV) : (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p) =
      fun p : ℝ × ℝ ↦ (V p : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) := by
  funext p; exact (NormedSpace.fromTangentSpace p).injective (adsVFSection_apply V hV p)

private theorem mdiffAt_of_contDiff {X : (q : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) q}
    (hX : ContDiff ℝ ∞ (fun q ↦ NormedSpace.fromTangentSpace q (X q))) (q : ℝ × ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
      (fun y : ℝ × ℝ ↦ TotalSpace.mk' (ℝ × ℝ) y (X y)) q :=
  (adsVFSection (fun p ↦ NormedSpace.fromTangentSpace p (X p)) hX).contMDiff.mdifferentiable
    (by simp) q

private theorem mdiffAt_of_section
    (V : Cₛ^∞⟮𝓘(ℝ, ℝ × ℝ); ℝ × ℝ, (TangentSpace 𝓘(ℝ, ℝ × ℝ) : ℝ × ℝ → Type _)⟯) (q : ℝ × ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
      (fun y : ℝ × ℝ ↦ TotalSpace.mk' (ℝ × ℝ) y (V y)) q :=
  V.contMDiff.mdifferentiable (by simp) q

/-- A smooth vector field `X` on `(ℝ × ℝ, adsMetric)` is a Killing vector field if and only if
it satisfies the Lie-bracket Killing identity `X(g(V, W)) = g([X, V], W) + g(V, [X, W])` for
all smooth vector fields `V, W`. -/
theorem isKillingField_adsMetric_iff_lieBracket
    (X : (q : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) q)
    (hX : ContDiff ℝ ∞ (fun q ↦ NormedSpace.fromTangentSpace q (X q))) :
    adsMetric.IsKillingField adsCov X ↔
      ∀ (V W : Cₛ^∞⟮𝓘(ℝ, ℝ × ℝ); ℝ × ℝ, (TangentSpace 𝓘(ℝ, ℝ × ℝ) : ℝ × ℝ → Type _)⟯)
        (q : ℝ × ℝ),
        mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun y ↦ adsMetric y (V y) (W y)) q (X q) =
          adsMetric q (VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) X V q) (W q) +
            adsMetric q (V q) (VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) X W q) := by
  rw [adsMetric.isKillingField_iff]
  constructor
  · intro hK V W q
    have hL := isLeviCivitaConnection_adsCov.lieDerivMetric_eq_mvfderiv
      (mdiffAt_of_contDiff hX q) (mdiffAt_of_section V q) (mdiffAt_of_section W q)
    have h0 : adsMetric.lieDerivMetric adsCov X q (V q) (W q) = 0 := by
      simpa only [LinearMap.zero_apply] using congr($(hK q) (V q) (W q))
    linarith
  · intro h q; ext u v
    let V := adsVFSection (fun _ ↦ NormedSpace.fromTangentSpace q u) contDiff_const
    let W := adsVFSection (fun _ ↦ NormedSpace.fromTangentSpace q v) contDiff_const
    have hL := isLeviCivitaConnection_adsCov.lieDerivMetric_eq_mvfderiv
      (mdiffAt_of_contDiff hX q) (mdiffAt_of_section V q) (mdiffAt_of_section W q)
    have heq := h V W q
    have hu : V q = u := by rfl
    have hv : W q = v := by rfl
    simp only [LinearMap.zero_apply]; rw [← hu, ← hv, hL]; linarith

private theorem fderiv_apply_eq_partials {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f)
    (q v : ℝ × ℝ) :
    fderiv ℝ f q v =
      v.1 * deriv (fun θ ↦ f (θ, q.2)) q.1 + v.2 * deriv (fun φ ↦ f (q.1, φ)) q.2 := by
  have hd1 : HasDerivAt (fun θ ↦ f (θ, q.2)) (fderiv ℝ f q (1, 0)) q.1 :=
    (hf q).hasFDerivAt.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
  have hd2 : HasDerivAt (fun φ ↦ f (q.1, φ)) (fderiv ℝ f q (0, 1)) q.2 :=
    (hf q).hasFDerivAt.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hd1.deriv, hd2.deriv]

private theorem hasFDerivAt_frameField {c₁ c₂ : ℝ × ℝ → ℝ}
    (hc₁ : ContDiff ℝ ∞ c₁) (hc₂ : ContDiff ℝ ∞ c₂) (q : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ c₁ p • adsFrame1 p + c₂ p • adsFrame2 p)
      ((fderiv ℝ c₂ q).prod
        ((Real.cosh q.1)⁻¹ • fderiv ℝ c₁ q -
          (c₁ q * Real.sinh q.1 / Real.cosh q.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ)) q := by
  rw [show (fun p : ℝ × ℝ ↦ c₁ p • adsFrame1 p + c₂ p • adsFrame2 p) =
    fun p ↦ (c₂ p, c₁ p * (Real.cosh p.1)⁻¹) by ext p <;> simp]
  have hrec : HasFDerivAt (fun p : ℝ × ℝ ↦ (Real.cosh p.1)⁻¹)
      ((-Real.sinh q.1 / Real.cosh q.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    ((Real.hasDerivAt_cosh q.1).inv (Real.cosh_pos q.1).ne').comp_hasFDerivAt q hasFDerivAt_fst
  refine (hc₂.differentiable (by simp) q).hasFDerivAt.prodMk ?_
  convert (hc₁.differentiable (by simp) q).hasFDerivAt.mul hrec using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_; simp; ring

private theorem mlieBracket_model_eq (V W : ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ) :
    NormedSpace.fromTangentSpace q
        (VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ)
          (fun p : ℝ × ℝ ↦ (V p : TangentSpace 𝓘(ℝ, ℝ × ℝ) p))
          (fun p : ℝ × ℝ ↦ (W p : TangentSpace 𝓘(ℝ, ℝ × ℝ) p)) q) =
      fderiv ℝ W q (V q) - fderiv ℝ V q (W q) := by
  have h := congrFun (VectorField.mlieBracket_eq_lieBracket
    (𝕜 := ℝ) (F := ℝ × ℝ)
    (V := fun p : ℝ × ℝ ↦ (V p : TangentSpace 𝓘(ℝ, ℝ × ℝ) p))
    (W := fun p : ℝ × ℝ ↦ (W p : TangentSpace 𝓘(ℝ, ℝ × ℝ) p))) q
  rw [h]; rfl

/-- Lie bracket `[c₁ X₁ + c₂ X₂, X₁]` expressed in the orthonormal frame `(X₁, X₂)`. -/
theorem mlieBracket_frame_adsFrame1 {c₁ c₂ : ℝ × ℝ → ℝ}
    (hc₁ : ContDiff ℝ ∞ c₁) (hc₂ : ContDiff ℝ ∞ c₂) (q : ℝ × ℝ) :
    NormedSpace.fromTangentSpace q
        (VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ)
          (fun p : ℝ × ℝ ↦ (c₁ p • adsFrame1 p + c₂ p • adsFrame2 p :
            TangentSpace 𝓘(ℝ, ℝ × ℝ) p))
          (fun p : ℝ × ℝ ↦ (adsFrame1 p : TangentSpace 𝓘(ℝ, ℝ × ℝ) p)) q) =
      (-(Real.cosh q.1)⁻¹ * (c₂ q * Real.sinh q.1 + deriv (fun φ ↦ c₁ (q.1, φ)) q.2)) •
          adsFrame1 q -
        ((Real.cosh q.1)⁻¹ * deriv (fun φ ↦ c₂ (q.1, φ)) q.2) • adsFrame2 q := by
  rw [mlieBracket_model_eq]
  have hX1 : HasFDerivAt adsFrame1
      ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod
        ((-Real.sinh q.1 / Real.cosh q.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
    (hasFDerivAt_const (0 : ℝ) q).prodMk
      (((Real.hasDerivAt_cosh q.1).inv (Real.cosh_pos q.1).ne').comp_hasFDerivAt q hasFDerivAt_fst)
  rw [hX1.fderiv, (hasFDerivAt_frameField hc₁ hc₂ q).fderiv]
  have hd1 := fderiv_apply_eq_partials (hc₁.differentiable (by simp)) q (adsFrame1 q)
  have hd2 := fderiv_apply_eq_partials (hc₂.differentiable (by simp)) q (adsFrame1 q)
  simp only [adsFrame1_apply, zero_mul, zero_add] at hd1 hd2
  ext
  · simp [hd2]
  · simp [hd1]; field_simp [(Real.cosh_pos q.1).ne']; ring

/-- Lie bracket `[c₁ X₁ + c₂ X₂, X₂]` expressed in the orthonormal frame `(X₁, X₂)`. -/
theorem mlieBracket_frame_adsFrame2 {c₁ c₂ : ℝ × ℝ → ℝ}
    (hc₁ : ContDiff ℝ ∞ c₁) (hc₂ : ContDiff ℝ ∞ c₂) (q : ℝ × ℝ) :
    NormedSpace.fromTangentSpace q
        (VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ)
          (fun p : ℝ × ℝ ↦ (c₁ p • adsFrame1 p + c₂ p • adsFrame2 p :
            TangentSpace 𝓘(ℝ, ℝ × ℝ) p))
          (fun p : ℝ × ℝ ↦ (adsFrame2 p : TangentSpace 𝓘(ℝ, ℝ × ℝ) p)) q) =
      (-deriv (fun θ ↦ c₁ (θ, q.2)) q.1 + c₁ q * Real.tanh q.1) • adsFrame1 q -
        (deriv (fun θ ↦ c₂ (θ, q.2)) q.1) • adsFrame2 q := by
  have hX2 : HasFDerivAt adsFrame2 (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q :=
    hasFDerivAt_const (𝕜 := ℝ) ((1 : ℝ), (0 : ℝ)) q
  rw [mlieBracket_model_eq, hX2.fderiv, (hasFDerivAt_frameField hc₁ hc₂ q).fderiv]
  have hd1 := fderiv_apply_eq_partials (hc₁.differentiable (by simp)) q (adsFrame2 q)
  have hd2 := fderiv_apply_eq_partials (hc₂.differentiable (by simp)) q (adsFrame2 q)
  simp only [adsFrame2_apply, one_mul, zero_mul, add_zero] at hd1 hd2
  ext
  · simp [hd2]
  · simp [hd1, Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos q.1).ne']; ring

/-- Frame PDE characterization of Killing vector fields `X = c₁ X₁ + c₂ X₂` on AdS₂. -/
theorem isKillingField_frame_iff_pde {c₁ c₂ : ℝ × ℝ → ℝ}
    (hc₁ : ContDiff ℝ ∞ c₁) (hc₂ : ContDiff ℝ ∞ c₂) :
    adsMetric.IsKillingField adsCov
        (fun q : ℝ × ℝ ↦ (c₁ q • adsFrame1 q + c₂ q • adsFrame2 q :
          TangentSpace 𝓘(ℝ, ℝ × ℝ) q)) ↔
      ∀ q : ℝ × ℝ,
        c₂ q * Real.sinh q.1 + deriv (fun φ ↦ c₁ (q.1, φ)) q.2 = 0 ∧
        deriv (fun θ ↦ c₂ (θ, q.2)) q.1 = 0 ∧
        deriv (fun φ ↦ c₂ (q.1, φ)) q.2 =
          Real.cosh q.1 * deriv (fun θ ↦ c₁ (θ, q.2)) q.1 - c₁ q * Real.sinh q.1 := by
  let X : (q : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) q :=
    fun q ↦ (c₁ q • adsFrame1 q + c₂ q • adsFrame2 q : TangentSpace 𝓘(ℝ, ℝ × ℝ) q)
  have hX_cd : ContDiff ℝ ∞ (fun q ↦ NormedSpace.fromTangentSpace q (X q)) :=
    (hc₁.smul contDiff_adsFrame1).add (hc₂.smul contDiff_adsFrame2)
  let s1 := adsVFSection adsFrame1 contDiff_adsFrame1
  let s2 := adsVFSection adsFrame2 contDiff_adsFrame2
  have hs1 := adsVFSection_coe_eq adsFrame1 contDiff_adsFrame1
  have hs2 := adsVFSection_coe_eq adsFrame2 contDiff_adsFrame2
  have hL_const (V W : Cₛ^∞⟮𝓘(ℝ, ℝ × ℝ); ℝ × ℝ, (TangentSpace 𝓘(ℝ, ℝ × ℝ) : ℝ × ℝ → Type _)⟯)
      (k : ℝ) (hk : ∀ y, adsMetric y (V y) (W y) = k) (q : ℝ × ℝ) :
      adsMetric.lieDerivMetric adsCov X q (V q) (W q) =
        -adsMetric q (VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) X V q) (W q) -
          adsMetric q (V q) (VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) X W q) := by
    have hL := isLeviCivitaConnection_adsCov.lieDerivMetric_eq_mvfderiv
      (mdiffAt_of_contDiff hX_cd q) (mdiffAt_of_section V q) (mdiffAt_of_section W q)
    have hmv : mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun y ↦ adsMetric y (V y) (W y)) q (X q) = 0 := by
      rw [show (fun y ↦ adsMetric y (V y) (W y)) = fun _ ↦ k from funext hk, mvfderiv_const]; rfl
    rw [hL, hmv, zero_sub]
  have hbr1 (q : ℝ × ℝ) :
      NormedSpace.fromTangentSpace q (VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) X s1 q) =
      (-(Real.cosh q.1)⁻¹ * (c₂ q * Real.sinh q.1 + deriv (fun φ ↦ c₁ (q.1, φ)) q.2)) •
        adsFrame1 q - ((Real.cosh q.1)⁻¹ * deriv (fun φ ↦ c₂ (q.1, φ)) q.2) • adsFrame2 q := by
    rw [hs1]; exact mlieBracket_frame_adsFrame1 hc₁ hc₂ q
  have hbr2 (q : ℝ × ℝ) :
      NormedSpace.fromTangentSpace q (VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) X s2 q) =
      (-deriv (fun θ ↦ c₁ (θ, q.2)) q.1 + c₁ q * Real.tanh q.1) • adsFrame1 q -
        (deriv (fun θ ↦ c₂ (θ, q.2)) q.1) • adsFrame2 q := by
    rw [hs2]; exact mlieBracket_frame_adsFrame2 hc₁ hc₂ q
  have h11 (q : ℝ × ℝ) :
      adsMetric.lieDerivMetric adsCov X q (s1 q) (s1 q) =
        -(2 / Real.cosh q.1) * (c₂ q * Real.sinh q.1 + deriv (fun φ ↦ c₁ (q.1, φ)) q.2) := by
    rw [hL_const s1 s1 (-1) adsMetric_adsFrame1_self q, adsMetric.apply_comm q (s1 q),
      adsMetric_apply, hbr1 q, adsVFSection_apply]
    simp; field_simp [(Real.cosh_pos q.1).ne']; ring
  have h22 (q : ℝ × ℝ) :
      adsMetric.lieDerivMetric adsCov X q (s2 q) (s2 q) = 2 * deriv (fun θ ↦ c₂ (θ, q.2)) q.1 := by
    rw [hL_const s2 s2 1 adsMetric_adsFrame2_self q, adsMetric.apply_comm q (s2 q),
      adsMetric_apply, hbr2 q, adsVFSection_apply]
    simp; ring
  have h12 (q : ℝ × ℝ) :
      adsMetric.lieDerivMetric adsCov X q (s1 q) (s2 q) =
        (Real.cosh q.1)⁻¹ * (deriv (fun φ ↦ c₂ (q.1, φ)) q.2 -
          (Real.cosh q.1 * deriv (fun θ ↦ c₁ (θ, q.2)) q.1 - c₁ q * Real.sinh q.1)) := by
    rw [hL_const s1 s2 0 adsMetric_adsFrame1_adsFrame2 q, adsMetric_apply, adsMetric_apply,
      hbr1 q, hbr2 q, adsVFSection_apply, adsVFSection_apply]
    simp [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos q.1).ne']; ring
  change adsMetric.IsKillingField adsCov X ↔ _
  rw [adsMetric.isKillingField_iff]
  constructor
  · intro hK q
    have hch : Real.cosh q.1 ≠ 0 := (Real.cosh_pos q.1).ne'
    have h01 : adsMetric.lieDerivMetric adsCov X q (s1 q) (s1 q) = 0 := by
      simpa only [LinearMap.zero_apply] using congr($(hK q) (s1 q) (s1 q))
    have h02 : adsMetric.lieDerivMetric adsCov X q (s2 q) (s2 q) = 0 := by
      simpa only [LinearMap.zero_apply] using congr($(hK q) (s2 q) (s2 q))
    have h03 : adsMetric.lieDerivMetric adsCov X q (s1 q) (s2 q) = 0 := by
      simpa only [LinearMap.zero_apply] using congr($(hK q) (s1 q) (s2 q))
    rw [h11] at h01; rw [h22] at h02; rw [h12] at h03
    refine ⟨(mul_eq_zero.mp h01).resolve_left (neg_ne_zero.mpr (div_ne_zero two_ne_zero hch)),
      by linarith, by linarith [(mul_eq_zero.mp h03).resolve_left (inv_ne_zero hch)]⟩
  · intro hpde q; ext u v; simp only [LinearMap.zero_apply]
    have decomp (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
        w = (Real.cosh q.1 * (NormedSpace.fromTangentSpace q w).2) • s1 q +
          (NormedSpace.fromTangentSpace q w).1 • s2 q := by
      apply (NormedSpace.fromTangentSpace q).injective
      ext
      · simp [s1, s2]
      · simp [s1, s2]; field_simp [(Real.cosh_pos q.1).ne']
    rw [decomp u, decomp v]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have hq := hpde q
    have hz12 : adsMetric.lieDerivMetric adsCov X q (s1 q) (s2 q) = 0 := by
      rw [h12, hq.2.2, sub_self, mul_zero]
    rw [h11, hq.1, mul_zero, h22, hq.2.1, mul_zero, hz12,
      adsMetric.lieDerivMetric_comm adsCov X q, hz12]
    ring

/-! ### 2. Basis Killing Vector Fields, 3D Classification, and Isomorphism with `sl(2, ℝ)` -/

/-- First basis Killing vector field `X̂₁ = cosh θ X₁ = ∂_φ` on AdS₂. -/
def killingX1 (_ : ℝ × ℝ) : ℝ × ℝ := (0, 1)

/-- Second basis Killing vector field `X̂₂ = sinh θ cos φ X₁ + sin φ X₂` on AdS₂. -/
def killingX2 (q : ℝ × ℝ) : ℝ × ℝ := (Real.sin q.2, Real.tanh q.1 * Real.cos q.2)

/-- Third basis Killing vector field `X̂₃ = -sinh θ sin φ X₁ + cos φ X₂` on AdS₂. -/
def killingX3 (q : ℝ × ℝ) : ℝ × ℝ := (Real.cos q.2, -Real.tanh q.1 * Real.sin q.2)

theorem killingX1_def : killingX1 = fun _ : ℝ × ℝ ↦ ((0 : ℝ), (1 : ℝ)) := by rfl

theorem killingX2_def :
    killingX2 = fun q : ℝ × ℝ ↦ (Real.sin q.2, Real.tanh q.1 * Real.cos q.2) := by rfl

theorem killingX3_def :
    killingX3 = fun q : ℝ × ℝ ↦ (Real.cos q.2, -Real.tanh q.1 * Real.sin q.2) := by rfl

@[simp] theorem killingX1_apply (q : ℝ × ℝ) : killingX1 q = (0, 1) := by rfl
@[simp] theorem killingX2_apply (q : ℝ × ℝ) :
    killingX2 q = (Real.sin q.2, Real.tanh q.1 * Real.cos q.2) := by rfl
@[simp] theorem killingX3_apply (q : ℝ × ℝ) :
    killingX3 q = (Real.cos q.2, -Real.tanh q.1 * Real.sin q.2) := by rfl

theorem killingX1_eq_frame (q : ℝ × ℝ) : killingX1 q = Real.cosh q.1 • adsFrame1 q := by
  ext <;> simp [(Real.cosh_pos q.1).ne']

theorem killingX2_eq_frame (q : ℝ × ℝ) :
    killingX2 q = (Real.sinh q.1 * Real.cos q.2) • adsFrame1 q + Real.sin q.2 • adsFrame2 q := by
  ext
  · simp
  · simp [Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv]; ring

theorem killingX3_eq_frame (q : ℝ × ℝ) :
    killingX3 q = -(Real.sinh q.1 * Real.sin q.2) • adsFrame1 q + Real.cos q.2 • adsFrame2 q := by
  ext
  · simp
  · simp [Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv]; ring

private theorem contDiff_tanh : ContDiff ℝ ∞ Real.tanh := by
  rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

theorem contDiff_killingX1 : ContDiff ℝ ∞ killingX1 := contDiff_const

theorem contDiff_killingX2 : ContDiff ℝ ∞ killingX2 := by
  rw [killingX2_def]
  exact (Real.contDiff_sin.comp contDiff_snd).prodMk
    ((contDiff_tanh.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd))

theorem contDiff_killingX3 : ContDiff ℝ ∞ killingX3 := by
  rw [killingX3_def]
  exact (Real.contDiff_cos.comp contDiff_snd).prodMk
    (((contDiff_tanh.comp contDiff_fst).neg).mul (Real.contDiff_sin.comp contDiff_snd))

private theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x) ^ 2)⁻¹ x := by
  rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
  convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne' using 1
  field_simp [(Real.cosh_pos x).ne']; linarith [Real.cosh_sq_sub_sinh_sq x]

private theorem killing_coords_unique {c d : ℝ × ℝ × ℝ}
    (h : ∀ q : ℝ × ℝ,
      c.1 • killingX1 q + c.2.1 • killingX2 q + c.2.2 • killingX3 q =
        d.1 • killingX1 q + d.2.1 • killingX2 q + d.2.2 • killingX3 q) : c = d := by
  have h01 := congrArg Prod.fst (h (0, 0))
  have h02 := congrArg Prod.snd (h (0, 0))
  have hp1 := congrArg Prod.fst (h (0, Real.pi / 2))
  exact Prod.ext (by simpa using h02) (Prod.ext (by simpa using hp1) (by simpa using h01))

/-- Complete 3D classification of Killing vector fields on `(ℝ × ℝ, adsMetric)`: a smooth vector
field `X` is a Killing field if and only if it is a unique linear combination of `killingX1`,
`killingX2`, and `killingX3`. -/
theorem isKillingField_iff_exists_unique_coords
    (X : (q : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) q)
    (hX : ContDiff ℝ ∞ (fun q ↦ NormedSpace.fromTangentSpace q (X q))) :
    adsMetric.IsKillingField adsCov X ↔
      ∃! c : ℝ × ℝ × ℝ, ∀ q : ℝ × ℝ,
        NormedSpace.fromTangentSpace q (X q) =
          c.1 • killingX1 q + c.2.1 • killingX2 q + c.2.2 • killingX3 q := by
  constructor
  · intro hK
    let c₁ : ℝ × ℝ → ℝ := fun q ↦ Real.cosh q.1 * (NormedSpace.fromTangentSpace q (X q)).2
    let c₂ : ℝ × ℝ → ℝ := fun q ↦ (NormedSpace.fromTangentSpace q (X q)).1
    have hc₁ : ContDiff ℝ ∞ c₁ :=
      (Real.contDiff_cosh.comp contDiff_fst).mul (contDiff_snd.comp hX)
    have hc₂ : ContDiff ℝ ∞ c₂ := contDiff_fst.comp hX
    have hX_eq : X = fun q : ℝ × ℝ ↦ (c₁ q • adsFrame1 q + c₂ q • adsFrame2 q :
        TangentSpace 𝓘(ℝ, ℝ × ℝ) q) := by
      funext q; apply (NormedSpace.fromTangentSpace q).injective
      change NormedSpace.fromTangentSpace q (X q) = c₁ q • adsFrame1 q + c₂ q • adsFrame2 q
      ext
      · simp [c₂]
      · simp [c₁]; field_simp [(Real.cosh_pos q.1).ne']
    rw [hX_eq, isKillingField_frame_iff_pde hc₁ hc₂] at hK
    let g : ℝ → ℝ := fun φ ↦ c₂ (0, φ)
    have hg_cd : ContDiff ℝ ∞ g := hc₂.comp (contDiff_const.prodMk contDiff_id)
    have hc₂_eq (θ φ : ℝ) : c₂ (θ, φ) = g φ :=
      is_const_of_deriv_eq_zero
        ((hc₂.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const φ)))
        (fun t ↦ (hK (t, φ)).2.1) θ 0
    let u : ℝ → ℝ := fun φ ↦ ∫ s in (0 : ℝ)..φ, g s
    have hu_deriv (φ : ℝ) : HasDerivAt u (g φ) φ :=
      intervalIntegral.integral_hasDerivAt_right (hg_cd.continuous.intervalIntegrable 0 φ)
        (hg_cd.continuous.stronglyMeasurableAtFilter _ _) hg_cd.continuous.continuousAt
    let f : ℝ → ℝ := fun θ ↦ c₁ (θ, 0)
    have hf_cd : ContDiff ℝ ∞ f := hc₁.comp (contDiff_id.prodMk contDiff_const)
    have hc₁_eq (θ φ : ℝ) : c₁ (θ, φ) = -Real.sinh θ * u φ + f θ := by
      have hdiff : Differentiable ℝ (fun r ↦ c₁ (θ, r) + Real.sinh θ * u r) :=
        ((hc₁.differentiable (by simp)).comp
          ((differentiable_const θ).prodMk differentiable_id)).add
          ((differentiable_const (Real.sinh θ)).mul fun r ↦ (hu_deriv r).differentiableAt)
      have hconst (s : ℝ) : deriv (fun r ↦ c₁ (θ, r) + Real.sinh θ * u r) s = 0 := by
        have hsum : HasDerivAt (fun r ↦ c₁ (θ, r) + Real.sinh θ * u r)
            (deriv (fun r ↦ c₁ (θ, r)) s + Real.sinh θ * g s) s :=
          (((hc₁.differentiable (by simp)).comp
            ((differentiable_const θ).prodMk differentiable_id) s).hasDerivAt).add
            ((hu_deriv s).const_mul (Real.sinh θ))
        rw [hsum.deriv, ← hc₂_eq θ s]; linarith [(hK (θ, s)).1]
      have heq := is_const_of_deriv_eq_zero hdiff hconst φ 0
      simp only [u, intervalIntegral.integral_same, mul_zero, add_zero] at heq; linarith
    have hsep (θ φ : ℝ) : deriv g φ + u φ = Real.cosh θ * deriv f θ - Real.sinh θ * f θ := by
      have h3 := (hK (θ, φ)).2.2
      have h1d : HasDerivAt (fun t ↦ -Real.sinh t * u φ + f t)
          (-Real.cosh θ * u φ + deriv f θ) θ :=
        ((Real.hasDerivAt_sinh θ).neg.mul_const (u φ)).add
          (hf_cd.differentiable (by simp) θ).hasDerivAt
      rw [show (fun r ↦ c₂ (θ, r)) = g from funext (hc₂_eq θ),
        show (fun t ↦ c₁ (t, φ)) = fun t ↦ -Real.sinh t * u φ + f t from
          funext fun t ↦ hc₁_eq t φ, h1d.deriv, hc₁_eq θ φ] at h3
      linear_combination h3 - u φ * Real.cosh_sq_sub_sinh_sq θ
    let A : ℝ := deriv g 0 + u 0
    have hf_ode (θ : ℝ) : Real.cosh θ * deriv f θ - Real.sinh θ * f θ = A := (hsep θ 0).symm
    have hg_ode (φ : ℝ) : deriv g φ + u φ = A := by linarith [hsep 0 φ, hsep 0 0]
    let p : ℝ → ℝ := fun φ ↦ (u φ - A) * Real.cos φ - g φ * Real.sin φ
    let r : ℝ → ℝ := fun φ ↦ (u φ - A) * Real.sin φ + g φ * Real.cos φ
    have hp_const (φ : ℝ) : p φ = p 0 := by
      have hd (s : ℝ) : HasDerivAt p 0 s := by
        convert ((hu_deriv s).sub_const A |>.mul (Real.hasDerivAt_cos s)).sub
          ((hg_cd.differentiable (by simp) s).hasDerivAt.mul (Real.hasDerivAt_sin s)) using 1
        linear_combination (Real.sin s) * hg_ode s
      exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) φ 0
    have hr_const (φ : ℝ) : r φ = r 0 := by
      have hd (s : ℝ) : HasDerivAt r 0 s := by
        convert ((hu_deriv s).sub_const A |>.mul (Real.hasDerivAt_sin s)).add
          ((hg_cd.differentiable (by simp) s).hasDerivAt.mul (Real.hasDerivAt_cos s)) using 1
        linear_combination -(Real.cos s) * hg_ode s
      exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) φ 0
    let B₁ : ℝ := p 0; let B₂ : ℝ := r 0; let B : ℝ := f 0
    have hu_sol (φ : ℝ) : u φ = B₁ * Real.cos φ + B₂ * Real.sin φ + A := by
      have hp := hp_const φ; have hr := hr_const φ; dsimp only [p, r] at hp hr
      linear_combination Real.cos φ * hp + Real.sin φ * hr - (u φ - A) * Real.cos_sq_add_sin_sq φ
    have hg_sol (φ : ℝ) : g φ = -B₁ * Real.sin φ + B₂ * Real.cos φ := by
      have hp := hp_const φ; have hr := hr_const φ; dsimp only [p, r] at hp hr
      linear_combination -Real.sin φ * hp + Real.cos φ * hr - g φ * Real.cos_sq_add_sin_sq φ
    have hf_sol (θ : ℝ) : f θ = A * Real.sinh θ + B * Real.cosh θ := by
      let hfun : ℝ → ℝ := fun t ↦ f t / Real.cosh t - A * Real.tanh t
      have hd (t : ℝ) : HasDerivAt hfun 0 t := by
        convert ((hf_cd.differentiable (by simp) t).hasDerivAt.div (Real.hasDerivAt_cosh t)
          (Real.cosh_pos t).ne').sub ((hasDerivAt_tanh t).const_mul A) using 1
        field_simp [(Real.cosh_pos t).ne']; linarith [hf_ode t]
      have heq := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
        (fun t ↦ (hd t).deriv) θ 0
      dsimp only [hfun] at heq
      simp only [Real.cosh_zero, div_one, Real.tanh_zero, mul_zero, sub_zero] at heq
      rw [Real.tanh_eq_sinh_div_cosh] at heq
      have hch : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
      have hmul := congrArg (· * Real.cosh θ) (eq_add_of_sub_eq heq)
      simp only [div_mul_cancel₀ _ hch] at hmul; rw [hmul]; field_simp [hch]; ring
    have hex : ∀ q : ℝ × ℝ, NormedSpace.fromTangentSpace q (X q) =
        B • killingX1 q + (-B₁) • killingX2 q + B₂ • killingX3 q := by
      intro q; rw [hX_eq]; change c₁ q • adsFrame1 q + c₂ q • adsFrame2 q = _
      have hc1q : c₁ q = B * Real.cosh q.1 - B₁ * Real.sinh q.1 * Real.cos q.2 -
          B₂ * Real.sinh q.1 * Real.sin q.2 := by
        have := hc₁_eq q.1 q.2; rw [hu_sol q.2, hf_sol q.1] at this; linarith
      have hc2q : c₂ q = -B₁ * Real.sin q.2 + B₂ * Real.cos q.2 := by
        rw [← Prod.mk.eta (p := q), hc₂_eq, hg_sol]
      ext
      · simp [hc2q]
      · simp [hc1q, Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos q.1).ne']; ring
    exact ⟨(B, -B₁, B₂), hex, fun c hc ↦ killing_coords_unique fun q ↦ (hc q).symm.trans (hex q)⟩
  · rintro ⟨c, hc, -⟩
    have hX_eq : X = fun q : ℝ × ℝ ↦
        ((c.1 * Real.cosh q.1 + c.2.1 * Real.sinh q.1 * Real.cos q.2 -
            c.2.2 * Real.sinh q.1 * Real.sin q.2) • adsFrame1 q +
          (c.2.1 * Real.sin q.2 + c.2.2 * Real.cos q.2) • adsFrame2 q :
          TangentSpace 𝓘(ℝ, ℝ × ℝ) q) := by
      funext q; apply (NormedSpace.fromTangentSpace q).injective; rw [hc q]
      change c.1 • killingX1 q + c.2.1 • killingX2 q + c.2.2 • killingX3 q =
        _ • adsFrame1 q + _ • adsFrame2 q
      ext
      · simp
      · simp [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos q.1).ne']; ring
    have hc1_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦
        c.1 * Real.cosh q.1 + c.2.1 * Real.sinh q.1 * Real.cos q.2 -
          c.2.2 * Real.sinh q.1 * Real.sin q.2) :=
      ((contDiff_const.mul (Real.contDiff_cosh.comp contDiff_fst)).add
        ((contDiff_const.mul (Real.contDiff_sinh.comp contDiff_fst)).mul
          (Real.contDiff_cos.comp contDiff_snd))).sub
        ((contDiff_const.mul (Real.contDiff_sinh.comp contDiff_fst)).mul
          (Real.contDiff_sin.comp contDiff_snd))
    have hc2_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ c.2.1 * Real.sin q.2 + c.2.2 * Real.cos q.2) :=
      (contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd)).add
        (contDiff_const.mul (Real.contDiff_cos.comp contDiff_snd))
    rw [hX_eq, isKillingField_frame_iff_pde hc1_cd hc2_cd]
    intro q
    have hd1φ : HasDerivAt (fun φ ↦ c.1 * Real.cosh q.1 + c.2.1 * Real.sinh q.1 * Real.cos φ -
        c.2.2 * Real.sinh q.1 * Real.sin φ) _ q.2 :=
      ((hasDerivAt_const q.2 _).add ((Real.hasDerivAt_cos q.2).const_mul _)).sub
        ((Real.hasDerivAt_sin q.2).const_mul _)
    have hd1θ : HasDerivAt (fun θ ↦ c.1 * Real.cosh θ + c.2.1 * Real.sinh θ * Real.cos q.2 -
        c.2.2 * Real.sinh θ * Real.sin q.2) _ q.1 :=
      (((Real.hasDerivAt_cosh q.1).const_mul _).add
        (((Real.hasDerivAt_sinh q.1).const_mul _).mul_const _)).sub
        (((Real.hasDerivAt_sinh q.1).const_mul _).mul_const _)
    have hd2φ : HasDerivAt (fun φ ↦ c.2.1 * Real.sin φ + c.2.2 * Real.cos φ) _ q.2 :=
      ((Real.hasDerivAt_sin q.2).const_mul _).add ((Real.hasDerivAt_cos q.2).const_mul _)
    rw [hd1φ.deriv, hd1θ.deriv, hd2φ.deriv]
    refine ⟨by ring, by simp, ?_⟩
    linear_combination -(c.2.1 * Real.cos q.2 - c.2.2 * Real.sin q.2) * Real.cosh_sq_sub_sinh_sq q.1

private theorem isKillingField_of_basis {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ ∞ V)
    (c : ℝ × ℝ × ℝ) (h : ∀ q, V q = c.1 • killingX1 q + c.2.1 • killingX2 q + c.2.2 • killingX3 q) :
    adsMetric.IsKillingField adsCov (fun q : ℝ × ℝ ↦ (V q : TangentSpace 𝓘(ℝ, ℝ × ℝ) q)) :=
  (isKillingField_iff_exists_unique_coords _ hV).mpr
    ⟨c, h, fun _ hd ↦ killing_coords_unique fun q ↦ (hd q).symm.trans (h q)⟩

theorem isKillingField_killingX1 :
    adsMetric.IsKillingField adsCov (fun q : ℝ × ℝ ↦ (killingX1 q : TangentSpace 𝓘(ℝ, ℝ × ℝ) q)) :=
  isKillingField_of_basis contDiff_killingX1 (1, 0, 0) fun _ ↦ by simp

theorem isKillingField_killingX2 :
    adsMetric.IsKillingField adsCov (fun q : ℝ × ℝ ↦ (killingX2 q : TangentSpace 𝓘(ℝ, ℝ × ℝ) q)) :=
  isKillingField_of_basis contDiff_killingX2 (0, 1, 0) fun _ ↦ by simp

theorem isKillingField_killingX3 :
    adsMetric.IsKillingField adsCov (fun q : ℝ × ℝ ↦ (killingX3 q : TangentSpace 𝓘(ℝ, ℝ × ℝ) q)) :=
  isKillingField_of_basis contDiff_killingX3 (0, 0, 1) fun _ ↦ by simp

private theorem hasFDerivAt_killingX2 (q : ℝ × ℝ) :
    HasFDerivAt killingX2
      ((Real.cos q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((((Real.cosh q.1) ^ 2)⁻¹ * Real.cos q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (Real.tanh q.1 * Real.sin q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
  rw [killingX2_def]
  refine ((Real.hasDerivAt_sin q.2).comp_hasFDerivAt q hasFDerivAt_snd).prodMk ?_
  have ht : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.tanh p.1)
      (((Real.cosh q.1) ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (hasDerivAt_tanh q.1).comp_hasFDerivAt q hasFDerivAt_fst
  have hc : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.cos p.2)
      ((-Real.sin q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (Real.hasDerivAt_cos q.2).comp_hasFDerivAt q hasFDerivAt_snd
  convert ht.mul hc using 1; exact ContinuousLinearMap.ext fun v ↦ by simp; ring

private theorem hasFDerivAt_killingX3 (q : ℝ × ℝ) :
    HasFDerivAt killingX3
      (((-Real.sin q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((-(((Real.cosh q.1) ^ 2)⁻¹ * Real.sin q.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (Real.tanh q.1 * Real.cos q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
  rw [killingX3_def]
  refine ((Real.hasDerivAt_cos q.2).comp_hasFDerivAt q hasFDerivAt_snd).prodMk ?_
  have ht : HasFDerivAt (fun p : ℝ × ℝ ↦ -Real.tanh p.1)
      ((-((Real.cosh q.1) ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (hasDerivAt_tanh q.1).neg.comp_hasFDerivAt q hasFDerivAt_fst
  have hs : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.sin p.2)
      (Real.cos q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (Real.hasDerivAt_sin q.2).comp_hasFDerivAt q hasFDerivAt_snd
  convert ht.mul hs using 1; exact ContinuousLinearMap.ext fun v ↦ by simp; ring

/-- Commutator `[X̂₁, X̂₂] = X̂₃`. -/
theorem mlieBracket_killingX1_killingX2 (q : ℝ × ℝ) :
    NormedSpace.fromTangentSpace q
      (VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ)
        (fun p : ℝ × ℝ ↦ (killingX1 p : TangentSpace 𝓘(ℝ, ℝ × ℝ) p))
        (fun p : ℝ × ℝ ↦ (killingX2 p : TangentSpace 𝓘(ℝ, ℝ × ℝ) p)) q) =
      killingX3 q := by
  have h1 : HasFDerivAt killingX1 (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q := by
    rw [killingX1_def]; exact hasFDerivAt_const (𝕜 := ℝ) ((0 : ℝ), (1 : ℝ)) q
  rw [mlieBracket_model_eq, (hasFDerivAt_killingX2 q).fderiv, h1.fderiv]
  ext <;> simp

/-- Commutator `[X̂₂, X̂₃] = -X̂₁`. -/
theorem mlieBracket_killingX2_killingX3 (q : ℝ × ℝ) :
    NormedSpace.fromTangentSpace q
      (VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ)
        (fun p : ℝ × ℝ ↦ (killingX2 p : TangentSpace 𝓘(ℝ, ℝ × ℝ) p))
        (fun p : ℝ × ℝ ↦ (killingX3 p : TangentSpace 𝓘(ℝ, ℝ × ℝ) p)) q) =
      -killingX1 q := by
  rw [mlieBracket_model_eq, (hasFDerivAt_killingX2 q).fderiv, (hasFDerivAt_killingX3 q).fderiv]
  ext
  · simp; ring
  · simp [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos q.1).ne']
    linear_combination -(Real.sinh q.1 ^ 2 + 1) * Real.cos_sq_add_sin_sq q.2 +
      Real.cosh_sq_sub_sinh_sq q.1

/-- Commutator `[X̂₃, X̂₁] = X̂₂`. -/
theorem mlieBracket_killingX3_killingX1 (q : ℝ × ℝ) :
    NormedSpace.fromTangentSpace q
      (VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ)
        (fun p : ℝ × ℝ ↦ (killingX3 p : TangentSpace 𝓘(ℝ, ℝ × ℝ) p))
        (fun p : ℝ × ℝ ↦ (killingX1 p : TangentSpace 𝓘(ℝ, ℝ × ℝ) p)) q) =
      killingX2 q := by
  have h1 : HasFDerivAt killingX1 (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q := by
    rw [killingX1_def]; exact hasFDerivAt_const (𝕜 := ℝ) ((0 : ℝ), (1 : ℝ)) q
  rw [mlieBracket_model_eq, (hasFDerivAt_killingX3 q).fderiv, h1.fderiv]
  ext <;> simp

/-- First basis Killing field as an element of the Lie algebra of smooth vector fields. -/
def killingX1Sec : (TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).Sections :=
  (TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).sectionsEquiv.symm
    (adsVFSection killingX1 contDiff_killingX1)
/-- Second basis Killing field as an element of the Lie algebra of smooth vector fields. -/
def killingX2Sec : (TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).Sections :=
  (TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).sectionsEquiv.symm
    (adsVFSection killingX2 contDiff_killingX2)
/-- Third basis Killing field as an element of the Lie algebra of smooth vector fields. -/
def killingX3Sec : (TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).Sections :=
  (TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).sectionsEquiv.symm
    (adsVFSection killingX3 contDiff_killingX3)

@[simp] theorem killingX1Sec_apply (q : ℝ × ℝ) :
    NormedSpace.fromTangentSpace q
      ((TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).sectionsEquiv killingX1Sec q) =
      killingX1 q := by simp [killingX1Sec]
@[simp] theorem killingX2Sec_apply (q : ℝ × ℝ) :
    NormedSpace.fromTangentSpace q
      ((TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).sectionsEquiv killingX2Sec q) =
      killingX2 q := by simp [killingX2Sec]
@[simp] theorem killingX3Sec_apply (q : ℝ × ℝ) :
    NormedSpace.fromTangentSpace q
      ((TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).sectionsEquiv killingX3Sec q) =
      killingX3 q := by simp [killingX3Sec]

private theorem section_contDiff_fromTangentSpace
    (s : Cₛ^∞⟮𝓘(ℝ, ℝ × ℝ); ℝ × ℝ, (TangentSpace 𝓘(ℝ, ℝ × ℝ) : ℝ × ℝ → Type _)⟯) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ NormedSpace.fromTangentSpace q (s q)) := by
  rw [contDiff_iff_contDiffAt]; intro x₀
  refine (((contMDiffAt_section_iff x₀).1 (s.contMDiff x₀)).congr_of_eventuallyEq <|
    Filter.Eventually.of_forall fun x ↦ ?_).contDiffAt
  change NormedSpace.fromTangentSpace x (s x) =
    ((trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x₀) ⟨x, s x⟩).2
  rw [trivializationAt_model_space_apply]; rfl

private theorem sections_ext {s t : (TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).Sections}
    (h : ∀ q : ℝ × ℝ,
      NormedSpace.fromTangentSpace q
        ((TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).sectionsEquiv s q) =
      NormedSpace.fromTangentSpace q
        ((TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).sectionsEquiv t q)) : s = t := by
  apply (TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).sectionsEquiv.injective
  ext q; exact (NormedSpace.fromTangentSpace q).injective (h q)

private theorem sectionsEquiv_real_smul (r : ℝ)
    (s : (TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).Sections) (q : ℝ × ℝ) :
    NormedSpace.fromTangentSpace q
        ((TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).sectionsEquiv (r • s) q) =
      r • NormedSpace.fromTangentSpace q
        ((TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).sectionsEquiv s q) := by
  rw [← algebraMap_smul C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯ r s, map_smul, algebraMap_smul,
    ContMDiffSection.coe_smul, Pi.smul_apply, map_smul]

private theorem sectionsEquiv_linear_comb (c : ℝ × ℝ × ℝ) (q : ℝ × ℝ) :
    NormedSpace.fromTangentSpace q
        ((TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).sectionsEquiv
          (c.1 • killingX1Sec + c.2.1 • killingX2Sec + c.2.2 • killingX3Sec) q) =
      c.1 • killingX1 q + c.2.1 • killingX2 q + c.2.2 • killingX3 q := by
  simp only [map_add, ContMDiffSection.coe_add, Pi.add_apply, sectionsEquiv_real_smul,
    killingX1Sec_apply, killingX2Sec_apply, killingX3Sec_apply]

private theorem killingSec_coe_eq {V : ℝ × ℝ → ℝ × ℝ} {hV : ContDiff ℝ ∞ V} :
    ⇑((TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).sectionsEquiv
      ((TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).sectionsEquiv.symm
        (adsVFSection V hV))) =
      fun p : ℝ × ℝ ↦ (V p : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) := by
  rw [LinearEquiv.apply_symm_apply]; exact adsVFSection_coe_eq V hV

theorem lie_killingX1Sec_killingX2Sec : ⁅killingX1Sec, killingX2Sec⁆ = killingX3Sec :=
  sections_ext fun q ↦ by
    rw [TauCeti.LieAlgebroid.sectionsEquiv_lie, TauCeti.LieAlgebroid.tangent_bracket_apply,
      killingX1Sec, killingX2Sec, killingSec_coe_eq, killingSec_coe_eq, killingX3Sec_apply]
    exact mlieBracket_killingX1_killingX2 q

theorem lie_killingX2Sec_killingX3Sec : ⁅killingX2Sec, killingX3Sec⁆ = -killingX1Sec :=
  sections_ext fun q ↦ by
    rw [TauCeti.LieAlgebroid.sectionsEquiv_lie, TauCeti.LieAlgebroid.tangent_bracket_apply,
      killingX2Sec, killingX3Sec, killingSec_coe_eq, killingSec_coe_eq, map_neg,
      ContMDiffSection.coe_neg, Pi.neg_apply, map_neg, killingX1Sec_apply]
    exact mlieBracket_killingX2_killingX3 q

theorem lie_killingX3Sec_killingX1Sec : ⁅killingX3Sec, killingX1Sec⁆ = killingX2Sec :=
  sections_ext fun q ↦ by
    rw [TauCeti.LieAlgebroid.sectionsEquiv_lie, TauCeti.LieAlgebroid.tangent_bracket_apply,
      killingX3Sec, killingX1Sec, killingSec_coe_eq, killingSec_coe_eq, killingX2Sec_apply]
    exact mlieBracket_killingX3_killingX1 q

private theorem mem_killing_iff_coords
    (X : (TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).Sections) :
    adsMetric.IsKillingField adsCov
        ((TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).sectionsEquiv X) ↔
      ∃! c : ℝ × ℝ × ℝ, X = c.1 • killingX1Sec + c.2.1 • killingX2Sec + c.2.2 • killingX3Sec := by
  rw [isKillingField_iff_exists_unique_coords _ (section_contDiff_fromTangentSpace _)]
  exact existsUnique_congr fun c ↦
    ⟨fun h ↦ sections_ext fun q ↦ by rw [sectionsEquiv_linear_comb]; exact h q,
     fun h q ↦ by rw [h, sectionsEquiv_linear_comb]⟩

private theorem isKilling_of_eq_linear_comb
    {X : (TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).Sections} {c : ℝ × ℝ × ℝ}
    (h : X = c.1 • killingX1Sec + c.2.1 • killingX2Sec + c.2.2 • killingX3Sec) :
    adsMetric.IsKillingField adsCov
      ((TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).sectionsEquiv X) :=
  (mem_killing_iff_coords X).mpr ⟨c, h, fun d hd ↦ killing_coords_unique fun q ↦ by
    rw [← sectionsEquiv_linear_comb d q, ← sectionsEquiv_linear_comb c q, ← hd, ← h]⟩

/-- The Lie subalgebra of all smooth Killing vector fields on `(ℝ × ℝ, adsMetric)` inside the
Lie algebra of all smooth vector fields on `ℝ × ℝ`. -/
def adsKillingSubalgebra :
    LieSubalgebra ℝ (TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).Sections where
  carrier := {X | adsMetric.IsKillingField adsCov
    ((TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).sectionsEquiv X)}
  zero_mem' := isKilling_of_eq_linear_comb (c := (0, 0, 0)) (by simp)
  add_mem' {X Y} hX hY := by
    obtain ⟨a, ha, -⟩ := (mem_killing_iff_coords X).mp hX
    obtain ⟨b, hb, -⟩ := (mem_killing_iff_coords Y).mp hY
    exact isKilling_of_eq_linear_comb (c := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2))
      (by rw [ha, hb]; module)
  smul_mem' r {X} hX := by
    obtain ⟨a, ha, -⟩ := (mem_killing_iff_coords X).mp hX
    exact isKilling_of_eq_linear_comb (c := (r * a.1, r * a.2.1, r * a.2.2)) (by rw [ha]; module)
  lie_mem' {X Y} hX hY := by
    obtain ⟨a, ha, -⟩ := (mem_killing_iff_coords X).mp hX
    obtain ⟨b, hb, -⟩ := (mem_killing_iff_coords Y).mp hY
    have h21 : ⁅killingX2Sec, killingX1Sec⁆ = -killingX3Sec := by
      rw [← lie_skew, lie_killingX1Sec_killingX2Sec]
    have h32 : ⁅killingX3Sec, killingX2Sec⁆ = killingX1Sec := by
      rw [← lie_skew, lie_killingX2Sec_killingX3Sec, neg_neg]
    have h13 : ⁅killingX1Sec, killingX3Sec⁆ = -killingX2Sec := by
      rw [← lie_skew, lie_killingX3Sec_killingX1Sec]
    refine isKilling_of_eq_linear_comb
      (c := (-(a.2.1 * b.2.2 - a.2.2 * b.2.1), a.2.2 * b.1 - a.1 * b.2.2,
        a.1 * b.2.1 - a.2.1 * b.1)) ?_
    rw [ha, hb]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero, zero_add,
      lie_killingX1Sec_killingX2Sec, lie_killingX2Sec_killingX3Sec,
      lie_killingX3Sec_killingX1Sec, h21, h32, h13]; module

@[simp]
theorem mem_adsKillingSubalgebra_iff
    (X : (TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).Sections) :
    X ∈ adsKillingSubalgebra ↔
      adsMetric.IsKillingField adsCov
        ((TauCeti.LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).sectionsEquiv X) := by rfl

/-- `X̂₁` as an element of `adsKillingSubalgebra`. -/
def killingElem1 : adsKillingSubalgebra :=
  ⟨killingX1Sec, isKilling_of_eq_linear_comb (c := (1, 0, 0)) (by simp)⟩
/-- `X̂₂` as an element of `adsKillingSubalgebra`. -/
def killingElem2 : adsKillingSubalgebra :=
  ⟨killingX2Sec, isKilling_of_eq_linear_comb (c := (0, 1, 0)) (by simp)⟩
/-- `X̂₃` as an element of `adsKillingSubalgebra`. -/
def killingElem3 : adsKillingSubalgebra :=
  ⟨killingX3Sec, isKilling_of_eq_linear_comb (c := (0, 0, 1)) (by simp)⟩

theorem lie_killingElem1_killingElem2 : ⁅killingElem1, killingElem2⁆ = killingElem3 :=
  Subtype.ext lie_killingX1Sec_killingX2Sec
theorem lie_killingElem2_killingElem3 : ⁅killingElem2, killingElem3⁆ = -killingElem1 :=
  Subtype.ext lie_killingX2Sec_killingX3Sec
theorem lie_killingElem3_killingElem1 : ⁅killingElem3, killingElem1⁆ = killingElem2 :=
  Subtype.ext lie_killingX3Sec_killingX1Sec

/-- Raising element `E = X̂₁ - X̂₃` of the Chevalley triple in `adsKillingSubalgebra`. -/
def adsSl2E : adsKillingSubalgebra := killingElem1 - killingElem3
/-- Lowering element `F = -(X̂₁ + X̂₃)` of the Chevalley triple in `adsKillingSubalgebra`. -/
def adsSl2F : adsKillingSubalgebra := -(killingElem1 + killingElem3)
/-- Cartan element `H = 2 X̂₂` of the Chevalley triple in `adsKillingSubalgebra`. -/
def adsSl2H : adsKillingSubalgebra := (2 : ℝ) • killingElem2

theorem lie_adsSl2E_adsSl2F : ⁅adsSl2E, adsSl2F⁆ = adsSl2H := by
  have h13 : ⁅killingElem1, killingElem3⁆ = -killingElem2 := by
    rw [← lie_skew, lie_killingElem3_killingElem1]
  simp only [adsSl2E, adsSl2F, adsSl2H, sub_lie, lie_neg, lie_add, lie_self,
    lie_killingElem3_killingElem1, h13]; module

theorem lie_adsSl2H_adsSl2E : ⁅adsSl2H, adsSl2E⁆ = (2 : ℝ) • adsSl2E := by
  have h21 : ⁅killingElem2, killingElem1⁆ = -killingElem3 := by
    rw [← lie_skew, lie_killingElem1_killingElem2]
  simp only [adsSl2E, adsSl2H, smul_lie, lie_sub, lie_killingElem2_killingElem3, h21]; module

theorem lie_adsSl2H_adsSl2F : ⁅adsSl2H, adsSl2F⁆ = -((2 : ℝ) • adsSl2F) := by
  have h21 : ⁅killingElem2, killingElem1⁆ = -killingElem3 := by
    rw [← lie_skew, lie_killingElem1_killingElem2]
  simp only [adsSl2F, adsSl2H, smul_lie, lie_neg, lie_add, lie_killingElem2_killingElem3, h21]
  module

private def killingCoords (X : adsKillingSubalgebra) : ℝ × ℝ × ℝ :=
  ((mem_killing_iff_coords X.1).mp X.2).choose
private theorem killingCoords_spec (X : adsKillingSubalgebra) :
    X.1 = (killingCoords X).1 • killingX1Sec + (killingCoords X).2.1 • killingX2Sec +
      (killingCoords X).2.2 • killingX3Sec :=
  ((mem_killing_iff_coords X.1).mp X.2).choose_spec.1
private theorem killingCoords_eq_of_eq {X : adsKillingSubalgebra} {c : ℝ × ℝ × ℝ}
    (h : X.1 = c.1 • killingX1Sec + c.2.1 • killingX2Sec + c.2.2 • killingX3Sec) :
    killingCoords X = c :=
  (((mem_killing_iff_coords X.1).mp X.2).choose_spec.2 c h).symm

private def adsKillingCoordEquiv : adsKillingSubalgebra ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.ofLinearMap
    { toFun := fun X ↦
        ![((killingCoords X).1 - (killingCoords X).2.2) / 2,
          -((killingCoords X).1 + (killingCoords X).2.2) / 2, (killingCoords X).2.1 / 2]
      map_add' := fun X Y ↦ by
        have h := killingCoords_eq_of_eq (X := X + Y)
          (c := ((killingCoords X).1 + (killingCoords Y).1,
            (killingCoords X).2.1 + (killingCoords Y).2.1,
            (killingCoords X).2.2 + (killingCoords Y).2.2))
          (by change X.1 + Y.1 = _; rw [killingCoords_spec X, killingCoords_spec Y]; module)
        ext i; fin_cases i <;> simp [h] <;> ring
      map_smul' := fun r X ↦ by
        have h := killingCoords_eq_of_eq (X := r • X)
          (c := (r * (killingCoords X).1, r * (killingCoords X).2.1, r * (killingCoords X).2.2))
          (by change r • X.1 = _; rw [killingCoords_spec X]; module)
        ext i; fin_cases i <;> simp [h] <;> ring }
    { toFun := fun v ↦ v 0 • adsSl2E + v 1 • adsSl2F + v 2 • adsSl2H
      map_add' := fun u v ↦ by simp only [Pi.add_apply]; module
      map_smul' := fun r v ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
    (LinearMap.ext fun v ↦ funext fun i ↦ by
      have h := killingCoords_eq_of_eq (X := v 0 • adsSl2E + v 1 • adsSl2F + v 2 • adsSl2H)
        (c := (v 0 - v 1, 2 * v 2, -(v 0 + v 1))) (by
          change v 0 • (killingX1Sec - killingX3Sec) +
            v 1 • (-(killingX1Sec + killingX3Sec)) + v 2 • ((2 : ℝ) • killingX2Sec) = _
          module)
      change (![((killingCoords (v 0 • adsSl2E + v 1 • adsSl2F + v 2 • adsSl2H)).1 -
          (killingCoords (v 0 • adsSl2E + v 1 • adsSl2F + v 2 • adsSl2H)).2.2) / 2,
        -((killingCoords (v 0 • adsSl2E + v 1 • adsSl2F + v 2 • adsSl2H)).1 +
          (killingCoords (v 0 • adsSl2E + v 1 • adsSl2F + v 2 • adsSl2H)).2.2) / 2,
        (killingCoords (v 0 • adsSl2E + v 1 • adsSl2F + v 2 • adsSl2H)).2.1 / 2]) i = v i
      fin_cases i <;> simp [h] <;> ring)
    (LinearMap.ext fun X ↦ Subtype.ext <| by
      change (((killingCoords X).1 - (killingCoords X).2.2) / 2) • (killingX1Sec - killingX3Sec) +
        (-((killingCoords X).1 + (killingCoords X).2.2) / 2) • (-(killingX1Sec + killingX3Sec)) +
        ((killingCoords X).2.1 / 2) • ((2 : ℝ) • killingX2Sec) = X.1
      rw [killingCoords_spec X]; module)

/-- Explicit Lie algebra isomorphism `adsKillingSubalgebra ≃ₗ⁅ℝ⁆ sl(2, ℝ)` sending
`(X̂₁ - X̂₃, -(X̂₁ + X̂₃), 2 X̂₂)` to the standard Chevalley basis `(E, F, H)` of `sl(2, ℝ)`. -/
def adsKillingEquivSl2 : adsKillingSubalgebra ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  let bK : Module.Basis (Fin 3) ℝ adsKillingSubalgebra :=
    Module.Basis.ofEquivFun adsKillingCoordEquiv
  have hbK0 : bK 0 = adsSl2E := by
    apply adsKillingCoordEquiv.injective; ext i; fin_cases i <;> simp [bK, adsKillingCoordEquiv]
  have hbK1 : bK 1 = adsSl2F := by
    apply adsKillingCoordEquiv.injective; ext i; fin_cases i <;> simp [bK, adsKillingCoordEquiv]
  have hbK2 : bK 2 = adsSl2H := by
    apply adsKillingCoordEquiv.injective; ext i; fin_cases i <;> simp [bK, adsKillingCoordEquiv]
  let fwd : adsKillingSubalgebra →ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
    TauCeti.lieHomOfSl2Basis bK
      (by rw [hbK0, hbK1, hbK2]; exact lie_adsSl2E_adsSl2F)
      (by rw [hbK2, hbK0]; exact lie_adsSl2H_adsSl2E)
      (by rw [hbK2, hbK1]; exact lie_adsSl2H_adsSl2F)
      (TauCeti.slFinTwoBasis ℝ 0) (TauCeti.slFinTwoBasis ℝ 1) (TauCeti.slFinTwoBasis ℝ 2)
      (TauCeti.lie_slFinTwoBasis_zero_one ℝ) (TauCeti.lie_slFinTwoBasis_two_zero ℝ)
      (TauCeti.lie_slFinTwoBasis_two_one ℝ)
  let inv : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ adsKillingSubalgebra :=
    TauCeti.lieHomOfSl2Basis (TauCeti.slFinTwoBasis ℝ)
      (TauCeti.lie_slFinTwoBasis_zero_one ℝ) (TauCeti.lie_slFinTwoBasis_two_zero ℝ)
      (TauCeti.lie_slFinTwoBasis_two_one ℝ) adsSl2E adsSl2F adsSl2H
      lie_adsSl2E_adsSl2F lie_adsSl2H_adsSl2E lie_adsSl2H_adsSl2F
  have hfwd : ∀ i : Fin 3, fwd (bK i) = TauCeti.slFinTwoBasis ℝ i := fun i ↦ by
    dsimp only [fwd]; rw [TauCeti.lieHomOfSl2Basis_apply]; fin_cases i <;> rfl
  have hinv : ∀ i : Fin 3, inv (TauCeti.slFinTwoBasis ℝ i) = bK i := fun i ↦ by
    dsimp only [inv]; rw [TauCeti.lieHomOfSl2Basis_apply]
    fin_cases i
    · exact hbK0.symm
    · exact hbK1.symm
    · exact hbK2.symm
  { fwd with
    invFun := inv
    left_inv := fun X ↦ by
      have hlin : inv.toLinearMap.comp fwd.toLinearMap = LinearMap.id :=
        bK.ext fun i ↦ by change inv (fwd (bK i)) = bK i; rw [hfwd, hinv]
      exact LinearMap.congr_fun hlin X
    right_inv := fun A ↦ by
      have hlin : fwd.toLinearMap.comp inv.toLinearMap = LinearMap.id :=
        (TauCeti.slFinTwoBasis ℝ).ext fun i ↦ by
          change fwd (inv (TauCeti.slFinTwoBasis ℝ i)) = TauCeti.slFinTwoBasis ℝ i
          rw [hinv, hfwd]
      exact LinearMap.congr_fun hlin A }

/-- The Killing Lie algebra of AdS₂ has dimension 3. -/
theorem finrank_adsKillingSubalgebra : Module.finrank ℝ adsKillingSubalgebra = 3 := by
  rw [adsKillingCoordEquiv.finrank_eq, Module.finrank_fin_fun]

/-! ### 3. Flows of `X̂₁` and `X̂₃`, and Four-Case Isometry Reduction to `(0, 0)` -/

/-- Vertical translation `(θ, φ) ↦ (θ, φ + s)` as a future-causal Lorentzian isometry of AdS₂
(the flow of `X̂₁`). -/
def adsTranslatePhi (s : ℝ) :
    Lorentzian.IsFutureCausalIsometry adsTimeOrientation adsTimeOrientation :=
  let d : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
    { toFun := fun q ↦ (q.1, q.2 + s)
      invFun := fun q ↦ (q.1, q.2 - s)
      left_inv := fun q ↦ by ext <;> simp
      right_inv := fun q ↦ by ext <;> simp
      contMDiff_toFun := (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contMDiff
      contMDiff_invFun := (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contMDiff }
  have hderiv (q : ℝ × ℝ) :
      fderiv ℝ (fun p : ℝ × ℝ ↦ (p.1, p.2 + s)) q = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1, p.2 + s))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ + 0)) q :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add (hasFDerivAt_const s q))
    rw [h1.fderiv]; refine ContinuousLinearMap.ext fun v ↦ ?_; simp
  let iso : PseudoRiemannianIsometry adsMetric adsMetric :=
    { toDiffeomorph := d
      apply_mfderiv' := fun q u v ↦ by
        have hmf (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
            NormedSpace.fromTangentSpace (d q) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) d q w) =
              NormedSpace.fromTangentSpace q w := by
          rw [NormedSpace.fromTangentSpace_apply, mfderiv_eq_fderiv]
          change fderiv ℝ (fun p : ℝ × ℝ ↦ (p.1, p.2 + s)) q w = w; rw [hderiv q]; rfl
        rw [adsMetric_apply, adsMetric_apply, hmf u, hmf v]; rfl }
  Lorentzian.IsFutureCausalIsometry.ofTimelikePairing isLorentzianMetric_adsMetric iso fun q ↦ by
    have hmf : NormedSpace.fromTangentSpace (iso q)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) iso q (adsTimeOrientation q)) = (0, 1) := by
      rw [NormedSpace.fromTangentSpace_apply, mfderiv_eq_fderiv]
      change fderiv ℝ (fun p : ℝ × ℝ ↦ (p.1, p.2 + s)) q (0, 1) = (0, 1); rw [hderiv q]; rfl
    rw [adsMetric_apply, adsTimeOrientation_apply, hmf]
    linarith [sq_pos_of_pos (Real.cosh_pos (iso q).1)]

@[simp]
theorem adsTranslatePhi_apply (s : ℝ) (q : ℝ × ℝ) :
    adsTranslatePhi s q = (q.1, q.2 + s) := by rfl

/-- The vertical translation family `s ↦ adsTranslatePhi s` is the flow of `X̂₁`. -/
theorem hasDerivAt_adsTranslatePhi (q : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun t ↦ adsTranslatePhi t q) (killingX1 (adsTranslatePhi s q)) s := by
  rw [show (fun t ↦ adsTranslatePhi t q) = fun t ↦ (q.1, q.2 + t) by funext t; rfl,
    killingX1_apply]
  exact (hasDerivAt_const s q.1).prodMk ((hasDerivAt_id s).const_add q.2)

private def boost3CLM (s : ℝ) :
    ((Fin 2 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ((Fin 2 → ℝ) × (Fin 1 → ℝ)) :=
  (ContinuousLinearMap.pi fun i : Fin 2 ↦
    match i with
    | ⟨0, _⟩ =>
      Real.cosh s • ((ContinuousLinearMap.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)) +
        Real.sinh s • ((ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _))
    | ⟨1, _⟩ =>
      (ContinuousLinearMap.proj (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.pi fun (_ : Fin 1) ↦
      Real.sinh s • ((ContinuousLinearMap.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)) +
        Real.cosh s • ((ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)))

private theorem boost3CLM_apply (s : ℝ) (x : (Fin 2 → ℝ) × (Fin 1 → ℝ)) :
    boost3CLM s x =
      (![Real.cosh s * x.1 0 + Real.sinh s * x.2 0, x.1 1],
       ![Real.sinh s * x.1 0 + Real.cosh s * x.2 0]) := by
  ext i <;> fin_cases i <;> simp [boost3CLM]

private theorem boost3CLM_zero (x : (Fin 2 → ℝ) × (Fin 1 → ℝ)) : boost3CLM 0 x = x := by
  rw [boost3CLM_apply]; ext i <;> fin_cases i <;> simp

private theorem boost3CLM_add (s₁ s₂ : ℝ) (x : (Fin 2 → ℝ) × (Fin 1 → ℝ)) :
    boost3CLM (s₁ + s₂) x = boost3CLM s₁ (boost3CLM s₂ x) := by
  rw [boost3CLM_apply, boost3CLM_apply, boost3CLM_apply]
  ext i <;> fin_cases i <;> simp [Real.cosh_add, Real.sinh_add] <;> ring

private theorem signatureBilin_boost3CLM (s : ℝ) (u v : (Fin 2 → ℝ) × (Fin 1 → ℝ)) :
    PseudoEuclidean.signatureBilin 2 1 ℝ (boost3CLM s u) (boost3CLM s v) =
      PseudoEuclidean.signatureBilin 2 1 ℝ u v := by
  rw [boost3CLM_apply, boost3CLM_apply, PseudoEuclidean.signatureBilin_apply,
    PseudoEuclidean.signatureBilin_apply, Fin.sum_univ_two, Fin.sum_univ_one,
    Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (u.2 0 * v.2 0 - u.1 0 * v.1 0) * Real.cosh_sq_sub_sinh_sq s

private def boostA (s : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.cosh q.1 * (Real.cosh s * Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) +
    Real.sinh s * Real.sinh q.1 * Real.cos q.2

private def boostB (s : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.cosh q.1 * (1 - Real.cosh s) * Real.sin q.2 * Real.cos q.2 -
    Real.sinh s * Real.sinh q.1 * Real.sin q.2

private theorem boostA_pos {s : ℝ} (hs : |s| ≤ 1) (q : ℝ × ℝ) : 0 < boostA s q := by
  have hlt3 : Real.cosh s < 3 := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    have h1 : Real.exp |s| ≤ Real.exp 1 := Real.exp_le_exp.mpr hs
    have h2 : Real.exp (-|s|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg s))
    linarith [Real.exp_one_lt_d9]
  have habs_sh : |Real.sinh q.1| ≤ Real.cosh q.1 := by
    rw [abs_le]; constructor <;> nlinarith [Real.cosh_sq_sub_sinh_sq q.1, Real.cosh_pos q.1]
  have hterm : -(|Real.sinh s| * Real.cosh q.1 * |Real.cos q.2|) ≤
      Real.sinh s * Real.sinh q.1 * Real.cos q.2 := by
    refine neg_le_of_abs_le ?_; rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left habs_sh (abs_nonneg _)) (abs_nonneg _)
  have hfactor : 0 < Real.cosh s * Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2 -
      |Real.sinh s| * |Real.cos q.2| := by
    have hsq_b : |Real.sinh s| ^ 2 = Real.cosh s ^ 2 - 1 := by
      rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq s]
    have hsq_c : |Real.cos q.2| ^ 2 = Real.cos q.2 ^ 2 := sq_abs _
    rcases eq_or_lt_of_le (Real.one_le_cosh s) with h1 | hgt1
    · have hb0 : |Real.sinh s| = 0 := by nlinarith
      rw [← h1, hb0]; linarith [Real.cos_sq_add_sin_sq q.2]
    · have hquad : 4 * (Real.cosh s - 1) *
          ((Real.cosh s - 1) * |Real.cos q.2| ^ 2 - |Real.sinh s| * |Real.cos q.2| + 1) =
          (2 * (Real.cosh s - 1) * |Real.cos q.2| - |Real.sinh s|) ^ 2 +
            (Real.cosh s - 1) * (3 - Real.cosh s) := by linear_combination -hsq_b
      have hpos : 0 < (Real.cosh s - 1) * |Real.cos q.2| ^ 2 -
          |Real.sinh s| * |Real.cos q.2| + 1 := by
        nlinarith [sq_nonneg (2 * (Real.cosh s - 1) * |Real.cos q.2| - |Real.sinh s|)]
      nlinarith [hsq_c, Real.cos_sq_add_sin_sq q.2]
  dsimp only [boostA]; nlinarith [Real.cosh_pos q.1]

/-- Coordinate formula for the small-step `X̂₃`-boost (`|s| ≤ 1`). -/
def adsBoostStepFun (s : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (Real.arsinh (Real.sinh s * Real.cosh q.1 * Real.cos q.2 + Real.cosh s * Real.sinh q.1),
   q.2 + Real.arctan (boostB s q / boostA s q))

private theorem adsHyperboloidCoord_adsBoostStepFun {s : ℝ} (hs : |s| ≤ 1) (q : ℝ × ℝ) :
    adsHyperboloidCoord (adsBoostStepFun s q) = boost3CLM s (adsHyperboloidCoord q) := by
  set X₁ : ℝ := Real.cosh s * (Real.cosh q.1 * Real.cos q.2) + Real.sinh s * Real.sinh q.1
  set X₂ : ℝ := Real.cosh q.1 * Real.sin q.2
  set X₃ : ℝ := Real.sinh s * (Real.cosh q.1 * Real.cos q.2) + Real.cosh s * Real.sinh q.1
  set θ' : ℝ := Real.arsinh X₃
  have hA_eq : boostA s q = X₁ * Real.cos q.2 + X₂ * Real.sin q.2 := by
    dsimp only [boostA, X₁, X₂]; ring
  have hB_eq : boostB s q = X₂ * Real.cos q.2 - X₁ * Real.sin q.2 := by
    dsimp only [boostB, X₁, X₂]; ring
  have hAB_sq : boostA s q ^ 2 + boostB s q ^ 2 = X₁ ^ 2 + X₂ ^ 2 := by
    rw [hA_eq, hB_eq]; linear_combination (X₁ ^ 2 + X₂ ^ 2) * Real.cos_sq_add_sin_sq q.2
  have hX_quad : X₁ ^ 2 + X₂ ^ 2 = Real.cosh θ' ^ 2 := by
    have hmem := adsHyperboloidCoord_mem q
    have hsig := signatureBilin_boost3CLM s (adsHyperboloidCoord q) (adsHyperboloidCoord q)
    rw [PseudoEuclidean.mem_hyperbolicQuadric_iff, PseudoEuclidean.signatureQuad_apply] at hmem
    rw [PseudoEuclidean.signatureBilin_apply, PseudoEuclidean.signatureBilin_apply,
      boost3CLM_apply] at hsig
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, adsHyperboloidCoord_fst_zero, adsHyperboloidCoord_fst_one,
      adsHyperboloidCoord_snd_zero] at hmem hsig
    have hsh' : Real.sinh θ' = X₃ := Real.sinh_arsinh X₃
    linear_combination -hsig - hmem - (Real.sinh θ' + X₃) * hsh' - Real.cosh_sq_sub_sinh_sq θ'
  have hA_pos : 0 < boostA s q := boostA_pos hs q
  have hch'_pos : 0 < Real.cosh θ' := Real.cosh_pos θ'
  have hsqrt : Real.sqrt (1 + (boostB s q / boostA s q) ^ 2) = Real.cosh θ' / boostA s q := by
    rw [show 1 + (boostB s q / boostA s q) ^ 2 = (Real.cosh θ' / boostA s q) ^ 2 by
      field_simp [hA_pos.ne']; linarith [hAB_sq, hX_quad],
      Real.sqrt_sq (div_pos hch'_pos hA_pos).le]
  have hcos_at : Real.cos (Real.arctan (boostB s q / boostA s q)) = boostA s q / Real.cosh θ' := by
    rw [Real.cos_arctan, hsqrt, one_div_div]
  have hsin_at : Real.sin (Real.arctan (boostB s q / boostA s q)) = boostB s q / Real.cosh θ' := by
    rw [Real.sin_arctan, hsqrt]; field_simp [hA_pos.ne', hch'_pos.ne']
  have hθ'_eq : (adsBoostStepFun s q).1 = θ' := by dsimp only [adsBoostStepFun, θ', X₃]; ring_nf
  rw [boost3CLM_apply]
  ext i
  · fin_cases i
    · change Real.cosh (adsBoostStepFun s q).1 * Real.cos (adsBoostStepFun s q).2 = X₁
      rw [hθ'_eq]; change Real.cosh θ' * Real.cos (q.2 + Real.arctan _) = X₁
      rw [Real.cos_add, hcos_at, hsin_at, show Real.cosh θ' *
          (Real.cos q.2 * (boostA s q / Real.cosh θ') -
            Real.sin q.2 * (boostB s q / Real.cosh θ')) =
          boostA s q * Real.cos q.2 - boostB s q * Real.sin q.2 by field_simp [hch'_pos.ne'],
        hA_eq, hB_eq]
      linear_combination X₁ * Real.cos_sq_add_sin_sq q.2
    · change Real.cosh (adsBoostStepFun s q).1 * Real.sin (adsBoostStepFun s q).2 = X₂
      rw [hθ'_eq]; change Real.cosh θ' * Real.sin (q.2 + Real.arctan _) = X₂
      rw [Real.sin_add, hcos_at, hsin_at, show Real.cosh θ' *
          (Real.sin q.2 * (boostA s q / Real.cosh θ') +
            Real.cos q.2 * (boostB s q / Real.cosh θ')) =
          boostA s q * Real.sin q.2 + boostB s q * Real.cos q.2 by field_simp [hch'_pos.ne'],
        hA_eq, hB_eq]
      linear_combination X₂ * Real.cos_sq_add_sin_sq q.2
  · fin_cases i
    change Real.sinh (adsBoostStepFun s q).1 = X₃
    rw [hθ'_eq]; exact Real.sinh_arsinh X₃

private theorem adsBoostStepFun_neg_comp {s : ℝ} (hs : |s| ≤ 1) (q : ℝ × ℝ) :
    adsBoostStepFun (-s) (adsBoostStepFun s q) = q := by
  have hneg : |-s| ≤ 1 := by simpa only [abs_neg] using hs
  have hcoord : adsHyperboloidCoord (adsBoostStepFun (-s) (adsBoostStepFun s q)) =
      adsHyperboloidCoord q := by
    rw [adsHyperboloidCoord_adsBoostStepFun hneg, adsHyperboloidCoord_adsBoostStepFun hs,
      ← boost3CLM_add, neg_add_cancel, boost3CLM_zero]
  obtain ⟨hθ, k, hk⟩ := (adsHyperboloidCoord_eq_iff _ _).mp hcoord
  have habs_at (x : ℝ) : |Real.arctan x| < Real.pi / 2 :=
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩
  have habs_lt : |2 * (k : ℝ) * Real.pi| < Real.pi := by
    rw [← hk, show (adsBoostStepFun (-s) (adsBoostStepFun s q)).2 - q.2 =
      Real.arctan (boostB s q / boostA s q) +
        Real.arctan (boostB (-s) (adsBoostStepFun s q) / boostA (-s) (adsBoostStepFun s q)) by
      dsimp only [adsBoostStepFun]; ring]
    calc _ ≤ |Real.arctan _| + |Real.arctan _| := abs_add_le _ _
      _ < Real.pi / 2 + Real.pi / 2 := add_lt_add (habs_at _) (habs_at _)
      _ = Real.pi := add_halves Real.pi
  have hk0 : k = 0 := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos] at habs_lt
    have hk_int : |k| < 1 := by
      exact_mod_cast (by simpa only [Int.cast_abs] using
        (by nlinarith [Real.pi_pos] : |(k : ℝ)| < 1) : ((|k| : ℤ) : ℝ) < 1)
    rw [abs_lt] at hk_int; omega
  rw [hk0] at hk; simp at hk; exact Prod.ext hθ (by linarith)

private theorem contDiff_adsBoostStepFun {s : ℝ} (hs : |s| ≤ 1) :
    ContDiff ℝ ∞ (adsBoostStepFun s) := by
  have hA : ContDiff ℝ ∞ (boostA s) :=
    ((Real.contDiff_cosh.comp contDiff_fst).mul
      ((contDiff_const.mul ((Real.contDiff_cos.comp contDiff_snd).pow 2)).add
        ((Real.contDiff_sin.comp contDiff_snd).pow 2))).add
      ((contDiff_const.mul (Real.contDiff_sinh.comp contDiff_fst)).mul
        (Real.contDiff_cos.comp contDiff_snd))
  have hB : ContDiff ℝ ∞ (boostB s) :=
    ((((Real.contDiff_cosh.comp contDiff_fst).mul contDiff_const).mul
      (Real.contDiff_sin.comp contDiff_snd)).mul (Real.contDiff_cos.comp contDiff_snd)).sub
      ((contDiff_const.mul (Real.contDiff_sinh.comp contDiff_fst)).mul
        (Real.contDiff_sin.comp contDiff_snd))
  have hX3 : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦
      Real.sinh s * Real.cosh q.1 * Real.cos q.2 + Real.cosh s * Real.sinh q.1) :=
    ((contDiff_const.mul (Real.contDiff_cosh.comp contDiff_fst)).mul
      (Real.contDiff_cos.comp contDiff_snd)).add
      (contDiff_const.mul (Real.contDiff_sinh.comp contDiff_fst))
  exact (Real.contDiff_arsinh.comp hX3).prodMk
    (contDiff_snd.add (Real.contDiff_arctan.comp (hB.div hA fun q ↦ (boostA_pos hs q).ne')))

private theorem adsBoostStepFun_axis (s θ : ℝ) : adsBoostStepFun s (θ, 0) = (θ + s, 0) := by
  ext
  · change Real.arsinh (Real.sinh s * Real.cosh θ * Real.cos 0 + Real.cosh s * Real.sinh θ) = θ + s
    rw [show Real.sinh s * Real.cosh θ * Real.cos 0 + Real.cosh s * Real.sinh θ =
      Real.sinh (θ + s) by simp [Real.sinh_add]; ring, Real.arsinh_sinh]
  · change 0 + Real.arctan (boostB s (θ, 0) / boostA s (θ, 0)) = 0; simp [boostB]

/-- Small-step hyperbolic boost along `X̂₃` (`|s| ≤ 1`) as a future-causal Lorentzian isometry
of `(ℝ × ℝ, adsMetric, adsTimeOrientation)`. -/
def adsBoostStep (s : ℝ) (hs : |s| ≤ 1) :
    Lorentzian.IsFutureCausalIsometry adsTimeOrientation adsTimeOrientation :=
  have hneg : |-s| ≤ 1 := by simpa only [abs_neg] using hs
  let d : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
    { toFun := adsBoostStepFun s
      invFun := adsBoostStepFun (-s)
      left_inv := adsBoostStepFun_neg_comp hs
      right_inv := fun q ↦ by simpa only [neg_neg] using adsBoostStepFun_neg_comp hneg q
      contMDiff_toFun := (contDiff_adsBoostStepFun hs).contMDiff
      contMDiff_invFun := (contDiff_adsBoostStepFun hneg).contMDiff }
  have hchain (q u : ℝ × ℝ) :
      fderiv ℝ adsHyperboloidCoord (adsBoostStepFun s q) (fderiv ℝ (adsBoostStepFun s) q u) =
        boost3CLM s (fderiv ℝ adsHyperboloidCoord q u) := by
    have hcomp : adsHyperboloidCoord ∘ adsBoostStepFun s = boost3CLM s ∘ adsHyperboloidCoord :=
      funext (adsHyperboloidCoord_adsBoostStepFun hs)
    have h1 := fderiv_comp q
      (contDiff_adsHyperboloidCoord.differentiable (by simp) (adsBoostStepFun s q))
      ((contDiff_adsBoostStepFun hs).differentiable (by simp) q)
    have h2 := fderiv_comp q ((boost3CLM s).differentiableAt (x := adsHyperboloidCoord q))
      (contDiff_adsHyperboloidCoord.differentiable (by simp) q)
    rw [(boost3CLM s).fderiv] at h2
    have h3 : fderiv ℝ (adsHyperboloidCoord ∘ adsBoostStepFun s) q =
        fderiv ℝ (boost3CLM s ∘ adsHyperboloidCoord) q := by rw [hcomp]
    simpa only [ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun (h1.symm.trans (h3.trans h2)) u
  let iso : PseudoRiemannianIsometry adsMetric adsMetric :=
    { toDiffeomorph := d
      apply_mfderiv' := fun q u v ↦ by
        rw [adsMetric_eq_pullback_hyperboloid, adsMetric_eq_pullback_hyperboloid]
        have hmf (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
            NormedSpace.fromTangentSpace (d q) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) d q w) =
              fderiv ℝ (adsBoostStepFun s) q (NormedSpace.fromTangentSpace q w) := by
          rw [NormedSpace.fromTangentSpace_apply, mfderiv_eq_fderiv]; rfl
        rw [hmf u, hmf v]
        change PseudoEuclidean.signatureBilin 2 1 ℝ
          (fderiv ℝ adsHyperboloidCoord (adsBoostStepFun s q)
            (fderiv ℝ (adsBoostStepFun s) q _))
          (fderiv ℝ adsHyperboloidCoord (adsBoostStepFun s q)
            (fderiv ℝ (adsBoostStepFun s) q _)) = _
        rw [hchain q, hchain q, signatureBilin_boost3CLM] }
  Lorentzian.IsFutureCausalIsometry.ofTimelikePairing isLorentzianMetric_adsMetric iso fun q ↦ by
    let pairFn : ℝ × ℝ → ℝ := fun p ↦
      adsMetric (iso p) (adsTimeOrientation (iso p))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) iso p (adsTimeOrientation p))
    have hmf_tau (p : ℝ × ℝ) : NormedSpace.fromTangentSpace (iso p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) iso p (adsTimeOrientation p)) =
          fderiv ℝ (adsBoostStepFun s) p (0, 1) := by
      rw [NormedSpace.fromTangentSpace_apply, mfderiv_eq_fderiv]; rfl
    have hpair_eq (p : ℝ × ℝ) :
        pairFn p = -(Real.cosh (adsBoostStepFun s p).1 ^ 2 *
          (fderiv ℝ (adsBoostStepFun s) p (0, 1)).2) := by
      dsimp only [pairFn]; rw [adsMetric_apply, adsTimeOrientation_apply, hmf_tau]
      change 0 * _ - Real.cosh (adsBoostStepFun s p).1 ^ 2 * 1 * _ = _; ring
    have hpair_cont : Continuous pairFn := by
      rw [show pairFn = _ from funext hpair_eq]
      exact (((Real.continuous_cosh.comp
          (continuous_fst.comp (contDiff_adsBoostStepFun hs).continuous)).pow 2).mul
        (continuous_snd.comp (((contDiff_adsBoostStepFun hs).continuous_fderiv (by simp)).clm_apply
          continuous_const))).neg
    have hpair_ne (p : ℝ × ℝ) : pairFn p ≠ 0 := by
      rw [hpair_eq]
      have hiso := iso.apply_mfderiv p (adsTimeOrientation p) (adsTimeOrientation p)
      rw [adsMetric_apply, adsMetric_apply, adsTimeOrientation_apply, hmf_tau] at hiso
      intro h0
      have hw2 : (fderiv ℝ (adsBoostStepFun s) p (0, 1)).2 = 0 :=
        (mul_eq_zero.mp (by linarith)).resolve_left (sq_pos_of_pos (Real.cosh_pos _)).ne'
      rw [hw2] at hiso
      nlinarith [sq_pos_of_pos (Real.cosh_pos p.1),
        sq_nonneg (fderiv ℝ (adsBoostStepFun s) p (0, 1)).1]
    have hpair_zero : pairFn (0, 0) < 0 := by
      rw [hpair_eq]
      have h00 : adsBoostStepFun s (0, 0) = (s, 0) := by
        simpa only [zero_add] using adsBoostStepFun_axis s 0
      have hch := hchain (0, 0) (0, 1)
      rw [h00, fderiv_adsHyperboloidCoord_apply, fderiv_adsHyperboloidCoord_apply,
        boost3CLM_apply] at hch
      have h11 := congrArg (fun x : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ x.1 1) hch
      simp only [Real.sin_zero, Real.cos_zero, Real.cosh_zero, Real.sinh_zero,
        Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, mul_zero, mul_one, zero_add] at h11
      rw [h00]; nlinarith [Real.cosh_pos s, sq_pos_of_pos (Real.cosh_pos s)]
    by_contra hnot; push Not at hnot
    obtain ⟨p, -, hp0⟩ := (isPreconnected_univ.image pairFn hpair_cont.continuousOn).Icc_subset
      ⟨(0, 0), trivial, rfl⟩ ⟨q, trivial, rfl⟩
      ⟨hpair_zero.le, (lt_of_le_of_ne hnot (hpair_ne q).symm).le⟩
    exact hpair_ne p hp0

@[simp]
theorem adsBoostStep_apply (s : ℝ) (hs : |s| ≤ 1) (q : ℝ × ℝ) :
    adsBoostStep s hs q = adsBoostStepFun s q := by rfl

private def iterIsometry
    (Φ : Lorentzian.IsFutureCausalIsometry adsTimeOrientation adsTimeOrientation) :
    ℕ → Lorentzian.IsFutureCausalIsometry adsTimeOrientation adsTimeOrientation
  | 0 => Lorentzian.IsFutureCausalIsometry.refl adsTimeOrientation
  | n + 1 => (iterIsometry Φ n).trans Φ

private theorem iterIsometry_hyperboloid (s : ℝ) (hs : |s| ≤ 1) (k : ℕ) (q : ℝ × ℝ) :
    adsHyperboloidCoord (iterIsometry (adsBoostStep s hs) k q) =
      boost3CLM (k * s) (adsHyperboloidCoord q) := by
  induction k with
  | zero => simp [iterIsometry, boost3CLM_zero]
  | succ k ih =>
    change adsHyperboloidCoord (adsBoostStep s hs (iterIsometry (adsBoostStep s hs) k q)) = _
    rw [adsBoostStep_apply, adsHyperboloidCoord_adsBoostStepFun hs, ih, ← boost3CLM_add]
    congr 1; push_cast; ring

private theorem iterIsometry_axis (s : ℝ) (hs : |s| ≤ 1) (k : ℕ) (θ : ℝ) :
    iterIsometry (adsBoostStep s hs) k (θ, 0) = (θ + k * s, 0) := by
  induction k with
  | zero => simp [iterIsometry]
  | succ k ih =>
    change adsBoostStep s hs (iterIsometry (adsBoostStep s hs) k (θ, 0)) = _
    rw [ih, adsBoostStep_apply, adsBoostStepFun_axis]; ext
    · push_cast; ring
    · rfl

private theorem continuous_lift_eq_of_hyperboloid {Φ Ψ : ℝ × ℝ → ℝ × ℝ}
    (hΦ : Continuous Φ) (hΨ : Continuous Ψ)
    (hcoord : ∀ q, adsHyperboloidCoord (Φ q) = adsHyperboloidCoord (Ψ q))
    (h0 : Φ (0, 0) = Ψ (0, 0)) (q : ℝ × ℝ) : Φ q = Ψ q := by
  have hθ (p : ℝ × ℝ) : (Φ p).1 = (Ψ p).1 := ((adsHyperboloidCoord_eq_iff _ _).mp (hcoord p)).1
  let d : ℝ × ℝ → ℝ := fun p ↦ ((Φ p).2 - (Ψ p).2) / (2 * Real.pi)
  have hd_cont : Continuous d :=
    ((continuous_snd.comp hΦ).sub (continuous_snd.comp hΨ)).div_const _
  have hd_int (p : ℝ × ℝ) : ∃ k : ℤ, d p = k := by
    obtain ⟨k, hk⟩ := ((adsHyperboloidCoord_eq_iff _ _).mp (hcoord p)).2
    exact ⟨k, by dsimp only [d]; rw [hk]; field_simp [mul_ne_zero two_ne_zero Real.pi_ne_zero]⟩
  have hd0 : d (0, 0) = 0 := by simp [d, h0]
  have hdq : d q = 0 := by
    obtain ⟨k, hk⟩ := hd_int q
    by_contra hne
    have hk_ne : k ≠ 0 := fun h0' ↦ hne (by simpa [h0'] using hk)
    have hhalf_mem : (if 0 < k then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) ∈ d '' univ := by
      split_ifs with hpos
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr hpos
        exact (isPreconnected_univ.image d hd_cont.continuousOn).Icc_subset
          ⟨(0, 0), trivial, rfl⟩ ⟨q, trivial, rfl⟩ ⟨by linarith [hd0], by linarith [hk, hk1]⟩
      · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        exact (isPreconnected_univ.image d hd_cont.continuousOn).Icc_subset
          ⟨q, trivial, rfl⟩ ⟨(0, 0), trivial, rfl⟩ ⟨by linarith [hk, hk1], by linarith [hd0]⟩
    obtain ⟨p, -, hp⟩ := hhalf_mem; obtain ⟨m, hm⟩ := hd_int p; rw [hm] at hp
    split_ifs at hp
    · have : (2 * m : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * m = 1)
      omega
    · have : (2 * m : ℤ) = -1 := by exact_mod_cast (by linarith : (2 : ℝ) * m = -1)
      omega
  exact Prod.ext (hθ q) (by
    have := (div_eq_zero_iff.mp hdq).resolve_right (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    linarith)

private theorem abs_div_step_le_one (s : ℝ) : |s / ((Nat.ceil |s| + 1 : ℕ) : ℝ)| ≤ 1 := by
  have hn_pos : (0 : ℝ) < ((Nat.ceil |s| + 1 : ℕ) : ℝ) := by positivity
  rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos]; push_cast; linarith [Nat.le_ceil |s|]

/-- Full one-parameter hyperbolic boost along `X̂₃` for any `s : ℝ`, obtained by iterating
`adsBoostStep`. -/
def adsBoost (s : ℝ) :
    Lorentzian.IsFutureCausalIsometry adsTimeOrientation adsTimeOrientation :=
  iterIsometry (adsBoostStep (s / ((Nat.ceil |s| + 1 : ℕ) : ℝ)) (abs_div_step_le_one s))
    (Nat.ceil |s| + 1)

private theorem adsHyperboloidCoord_adsBoost (s : ℝ) (q : ℝ × ℝ) :
    adsHyperboloidCoord (adsBoost s q) = boost3CLM s (adsHyperboloidCoord q) := by
  dsimp only [adsBoost]; rw [iterIsometry_hyperboloid, mul_div_cancel₀ s (by positivity)]

/-- On the line `φ = 0`, the boost `adsBoost s` translates the spacelike coordinate:
`(θ, 0) ↦ (θ + s, 0)`. -/
theorem adsBoost_axis (s θ : ℝ) : adsBoost s (θ, 0) = (θ + s, 0) := by
  dsimp only [adsBoost]; rw [iterIsometry_axis, mul_div_cancel₀ s (by positivity)]

/-- For `|s| ≤ 1`, `adsBoost s` agrees pointwise with the explicit single-step formula
`adsBoostStep s hs`. -/
theorem adsBoost_eq_adsBoostStep {s : ℝ} (hs : |s| ≤ 1) (q : ℝ × ℝ) :
    adsBoost s q = adsBoostStep s hs q := by
  refine continuous_lift_eq_of_hyperboloid (adsBoost s).continuous (adsBoostStep s hs).continuous
    (fun p ↦ ?_) ?_ q
  · rw [adsHyperboloidCoord_adsBoost, adsBoostStep_apply, adsHyperboloidCoord_adsBoostStepFun hs]
  · rw [adsBoost_axis, adsBoostStep_apply, adsBoostStepFun_axis]

/-- One-parameter group law for `adsBoost`: `adsBoost (s₁ + s₂) q = adsBoost s₁ (adsBoost s₂ q)`. -/
theorem adsBoost_add (s₁ s₂ : ℝ) (q : ℝ × ℝ) :
    adsBoost (s₁ + s₂) q = adsBoost s₁ (adsBoost s₂ q) := by
  refine continuous_lift_eq_of_hyperboloid (adsBoost (s₁ + s₂)).continuous
    ((adsBoost s₁).continuous.comp (adsBoost s₂).continuous) (fun p ↦ ?_) ?_ q
  · simp only [Function.comp_apply]
    rw [adsHyperboloidCoord_adsBoost, adsHyperboloidCoord_adsBoost, adsHyperboloidCoord_adsBoost,
      boost3CLM_add]
  · simp only [Function.comp_apply]; rw [adsBoost_axis, adsBoost_axis, adsBoost_axis]; ext <;> ring

theorem adsBoost_zero (q : ℝ × ℝ) : adsBoost 0 q = q := by
  rw [adsBoost_eq_adsBoostStep (by norm_num : |(0 : ℝ)| ≤ 1), adsBoostStep_apply]
  ext <;> simp [adsBoostStepFun, boostB]

/-- The boost family `s ↦ adsBoost s` is the complete flow of the Killing vector field `X̂₃`. -/
theorem hasDerivAt_adsBoost (q : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun t ↦ adsBoost t q) (killingX3 (adsBoost s q)) s := by
  set p := adsBoost s q
  have hdiff0 : DifferentiableAt ℝ (fun t ↦ adsBoostStepFun t p) 0 := by
    have hA : DifferentiableAt ℝ (fun t ↦ boostA t p) 0 := by dsimp only [boostA]; fun_prop
    have hB : DifferentiableAt ℝ (fun t ↦ boostB t p) 0 := by dsimp only [boostB]; fun_prop
    have hX3 : DifferentiableAt ℝ (fun t ↦
        Real.sinh t * Real.cosh p.1 * Real.cos p.2 + Real.cosh t * Real.sinh p.1) 0 := by fun_prop
    exact (Real.differentiable_arsinh.differentiableAt.comp 0 hX3).prodMk
      ((differentiableAt_const _).add (Real.differentiable_arctan.differentiableAt.comp 0
        (hB.div hA (boostA_pos (by norm_num : |(0 : ℝ)| ≤ 1) p).ne')))
  set v : ℝ × ℝ := deriv (fun t ↦ adsBoostStepFun t p) 0
  have hv_deriv : HasDerivAt (fun t ↦ adsBoostStepFun t p) v 0 := hdiff0.hasDerivAt
  have hv_eq : v = killingX3 p := by
    have hcomp_eq : (fun t ↦ adsHyperboloidCoord (adsBoostStepFun t p)) =ᶠ[𝓝 0]
        fun t ↦ boost3CLM t (adsHyperboloidCoord p) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      exact adsHyperboloidCoord_adsBoostStepFun ht.le p
    have h0 : adsBoostStepFun 0 p = p := by
      rw [← adsBoostStep_apply 0 (by norm_num), ← adsBoost_eq_adsBoostStep (by norm_num),
        adsBoost_zero]
    have hlhs : HasDerivAt (fun t ↦ adsHyperboloidCoord (adsBoostStepFun t p))
        (fderiv ℝ adsHyperboloidCoord p v) 0 := by
      have hf : HasFDerivAt adsHyperboloidCoord (fderiv ℝ adsHyperboloidCoord p)
          (adsBoostStepFun 0 p) :=
        h0.symm ▸ (contDiff_adsHyperboloidCoord.differentiable (by simp) p).hasFDerivAt
      exact hf.comp_hasDerivAt 0 hv_deriv
    have hrhs : HasDerivAt (fun t ↦ boost3CLM t (adsHyperboloidCoord p))
        (![Real.sinh p.1, 0], ![Real.cosh p.1 * Real.cos p.2]) 0 := by
      have hlin : (fun t ↦ boost3CLM t (adsHyperboloidCoord p)) =
          fun t ↦ Real.cosh t • (![Real.cosh p.1 * Real.cos p.2, 0], ![Real.sinh p.1]) +
            Real.sinh t • (![Real.sinh p.1, 0], ![Real.cosh p.1 * Real.cos p.2]) +
            (![0, Real.cosh p.1 * Real.sin p.2], ![0]) := by
        ext t i <;> fin_cases i <;> simp [boost3CLM_apply]; ring
      have hd := (((Real.hasDerivAt_cosh 0).smul_const
        (![Real.cosh p.1 * Real.cos p.2, 0], ![Real.sinh p.1])).add
        ((Real.hasDerivAt_sinh 0).smul_const
          (![Real.sinh p.1, 0], ![Real.cosh p.1 * Real.cos p.2]))).add_const
        (![0, Real.cosh p.1 * Real.sin p.2], ![0])
      simpa [hlin] using hd
    have heq_fd : fderiv ℝ adsHyperboloidCoord p v =
        (![Real.sinh p.1, 0], ![Real.cosh p.1 * Real.cos p.2]) :=
      (hlhs.congr_of_eventuallyEq hcomp_eq.symm).unique hrhs
    have hk3_fd : fderiv ℝ adsHyperboloidCoord p (killingX3 p) =
        (![Real.sinh p.1, 0], ![Real.cosh p.1 * Real.cos p.2]) := by
      rw [fderiv_adsHyperboloidCoord_apply, killingX3_apply]
      have hch : Real.cosh p.1 ≠ 0 := (Real.cosh_pos p.1).ne'
      ext i
      · fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, Real.tanh_eq_sinh_div_cosh]
          field_simp [hch]; linear_combination Real.sinh p.1 * Real.cos_sq_add_sin_sq p.2
        · simp only [Fin.mk_one, Matrix.cons_val_one, Real.tanh_eq_sinh_div_cosh]
          field_simp [hch]; ring
      · fin_cases i; simp only [Fin.zero_eta, Matrix.cons_val_zero]
    have hdiff_zero : fderiv ℝ adsHyperboloidCoord p (v - killingX3 p) = 0 := by
      rw [map_sub, heq_fd, hk3_fd, sub_self]
    let d : TangentSpace 𝓘(ℝ, ℝ × ℝ) p := v - killingX3 p
    have hmet_zero (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) : adsMetric p d w = 0 := by
      rw [adsMetric_eq_pullback_hyperboloid]
      change PseudoEuclidean.signatureBilin 2 1 ℝ
        (fderiv ℝ adsHyperboloidCoord p (v - killingX3 p)) (fderiv ℝ adsHyperboloidCoord p w) = 0
      rw [hdiff_zero, map_zero, LinearMap.zero_apply]
    exact sub_eq_zero.mp ((adsMetric.nondegenerate p).1 d hmet_zero)
  have hshift : HasDerivAt (fun t ↦ adsBoostStepFun (t - s) p) (killingX3 p) s := by
    rw [← hv_eq]
    simpa only [Function.comp_def, one_smul] using
      HasDerivAt.scomp (g₁ := fun t ↦ adsBoostStepFun t p) (h := fun t ↦ t - s) s
        (by simpa only [sub_self] using hv_deriv) ((hasDerivAt_id' s).sub_const s)
  refine hshift.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds s one_pos] with t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  conv_lhs => rw [show t = (t - s) + s by ring, adsBoost_add]
  exact adsBoost_eq_adsBoostStep ht.le p

/-- Explicit future-causal isometry sending an arbitrary point `q₀ = (θ₀, φ₀)` to the origin
`(0, 0)` by first flowing along `±X̂₁` to `(θ₀, 0)` and then along `±X̂₃` to `(0, 0)`. -/
def adsReduceToOrigin (q₀ : ℝ × ℝ) :
    Lorentzian.IsFutureCausalIsometry adsTimeOrientation adsTimeOrientation :=
  (adsTranslatePhi (-q₀.2)).trans (adsBoost (-q₀.1))

theorem adsReduceToOrigin_def (q₀ : ℝ × ℝ) :
    adsReduceToOrigin q₀ = (adsTranslatePhi (-q₀.2)).trans (adsBoost (-q₀.1)) := by rfl

@[simp]
theorem adsReduceToOrigin_apply (q₀ q : ℝ × ℝ) :
    adsReduceToOrigin q₀ q = adsBoost (-q₀.1) (q.1, q.2 - q₀.2) := by
  change adsBoost (-q₀.1) (q.1, q.2 + -q₀.2) = _; rw [sub_eq_add_neg]

/-- `adsReduceToOrigin q₀` maps `q₀` to the origin `(0, 0)`. -/
theorem adsReduceToOrigin_self (q₀ : ℝ × ℝ) : adsReduceToOrigin q₀ q₀ = (0, 0) := by
  rw [adsReduceToOrigin_apply, sub_self, adsBoost_axis]; ext <;> ring

/-- Four-case Killing-field transport breakdown sending `q₀ = (θ₀, φ₀)` to `(0, 0)` (§1.18):
first flow along `±X̂₁` for duration `-φ₀` to `(θ₀, 0)`, then along `±X̂₃` for duration `-θ₀`
to `(0, 0)`, with the four quadrant sign cases determining the signs of both flow times. -/
theorem adsReduceToOrigin_four_cases (q₀ : ℝ × ℝ) :
    adsReduceToOrigin q₀ = (adsTranslatePhi (-q₀.2)).trans (adsBoost (-q₀.1)) ∧
    adsTranslatePhi (-q₀.2) q₀ = (q₀.1, 0) ∧
    adsBoost (-q₀.1) (q₀.1, 0) = (0, 0) ∧
    (∀ s : ℝ, HasDerivAt (fun t ↦ adsTranslatePhi t q₀) (killingX1 (adsTranslatePhi s q₀)) s) ∧
    (∀ s : ℝ, HasDerivAt (fun t ↦ adsBoost t (q₀.1, 0)) (killingX3 (adsBoost s (q₀.1, 0))) s) ∧
    ((q₀.1 < 0 ∧ q₀.2 < 0 ∧ 0 < -q₀.2 ∧ 0 < -q₀.1) ∨
     (q₀.1 < 0 ∧ 0 ≤ q₀.2 ∧ -q₀.2 ≤ 0 ∧ 0 < -q₀.1) ∨
     (0 ≤ q₀.1 ∧ q₀.2 < 0 ∧ 0 < -q₀.2 ∧ -q₀.1 ≤ 0) ∨
     (0 ≤ q₀.1 ∧ 0 ≤ q₀.2 ∧ -q₀.2 ≤ 0 ∧ -q₀.1 ≤ 0)) := by
  refine ⟨rfl, by simp, by rw [adsBoost_axis]; ext <;> ring,
    fun s ↦ hasDerivAt_adsTranslatePhi q₀ s, fun s ↦ hasDerivAt_adsBoost (q₀.1, 0) s, ?_⟩
  rcases lt_or_ge q₀.1 0 with hθ | hθ <;> rcases lt_or_ge q₀.2 0 with hφ | hφ <;> simp [hθ, hφ]

/-- Reduction of the Lorentzian distance between any two points `q₀, q₁ ∈ ℝ × ℝ` to the distance
from the origin `(0, 0)` to `adsReduceToOrigin q₀ q₁`. -/
theorem dist_eq_dist_origin_adsReduceToOrigin (q₀ q₁ : ℝ × ℝ) :
    Lorentzian.dist adsTimeOrientation q₀ q₁ =
      Lorentzian.dist adsTimeOrientation (0, 0) (adsReduceToOrigin q₀ q₁) := by
  simpa only [adsReduceToOrigin_self] using ((adsReduceToOrigin q₀).dist_eq q₀ q₁).symm

/-- The Lorentzian anti-de Sitter plane `(ℝ × ℝ, adsMetric)` is a homogeneous pseudo-Riemannian
manifold. -/
theorem isHomogeneousPseudoRiemannian_adsMetric : IsHomogeneousPseudoRiemannian adsMetric :=
  ⟨⟨fun q₀ q₁ ↦
    ⟨((adsReduceToOrigin q₀).trans (adsReduceToOrigin q₁).symm).toPseudoRiemannianIsometry, by
      change (adsReduceToOrigin q₁).symm (adsReduceToOrigin q₀ q₀) = q₁
      rw [adsReduceToOrigin_self, ← adsReduceToOrigin_self q₁,
        Lorentzian.IsFutureCausalIsometry.symm_apply_apply]⟩⟩⟩

end Papers.arxiv_2407_07172

end
