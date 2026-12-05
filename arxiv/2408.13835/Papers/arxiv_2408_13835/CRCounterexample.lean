module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janet Talvacchia, "CR structures, k-contact
   structures, and generalized Sasakian structures", arXiv:2408.13835,
   https://arxiv.org/abs/2408.13835. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13835.KContactSasakian

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Contact.Standard
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Section 5 & Source Discrepancy 3: Strictly Pseudoconvex CR Counterexample and Sharp Repair

Formalization of Section 5 (`main.tex` lines 320--334), Introduction Theorem 2 (`main.tex`
lines 94--96), and the false CR-normality claim in the Section 3 example (`main.tex` line 261) of
Janet Talvacchia, *"CR manifolds, k-contact manifolds, and generalized Sasakian structures"*
(`arXiv:2408.13835v1`), strictly inside `namespace Papers.arxiv_2408_13835`.

## Main results

- `deformedCR3`: explicit `3`-dimensional integrable strictly pseudoconvex CR structure on
  `ℝ × ℝ × ℝ` spanned by `Z = ∂_x - i e^z (∂_y + x ∂_z)` with contact form `η = dz - x dy`.
- `isStrictlyPseudoconvexForm_deformedCR3`: proof that `heisenbergContactForm` is strictly
  pseudoconvex for `deformedCR3`.
- `deformedCR3_not_isKContact`, `deformedCR3_not_isNormal`, `deformedCR3_not_isSasakian`,
  `deformedCR3_ofAlmostContactMetric_not_isNormal`,
  `deformedCR3_bFieldTransform_not_isNormal`, and
  `deformedCR3_bFieldTransform_not_isGeneralizedSasakian`: **Source Discrepancy 3** refuting
  `main.tex`
  lines 94--96, 261, and 321--331 (even after *any* closed `B`-field transform, in particular
  `B = dη`).
- `cr_tanakaWebster_isSasakian_iff_isKContact` and
  `cr_tanakaWebster_isGeneralizedSasakian_iff_isKContact`: **Sharp Repair** of Section 5:
  a strictly pseudoconvex smooth CR manifold of dimension `≥ 3` is generalized Sasakian via its
  Tanaka--Webster almost contact metric structure if and only if it is k-contact (equivalently,
  classically Sasakian).
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti TauCeti.Manifold VectorField
open PaperLib.GeneralizedContact CRGeometry
open scoped ContDiff InnerProductSpace Manifold TensorProduct Topology

namespace Papers.arxiv_2408_13835

/-- Locally scoped Hausdorff instance on `WithMetric g` transported along
`WithMetric.homeomorph`. -/
local instance instT2SpaceWithMetric
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    T2Space (WithMetric g) :=
  (WithMetric.homeomorph g).symm.t2Space

section DeformedCRCounterexample

private theorem heisenbergContactForm_eq_standardContactForm :
    heisenbergContactForm = TauCeti.standardContactForm := by
  ext p v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv, heisenbergContactForm_apply, TauCeti.standardContactForm_apply]

private def dX0 (p : ℝ × ℝ × ℝ) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p :=
  (NormedSpace.fromTangentSpace p).symm (1, 0, 0)

private def dY0 (p : ℝ × ℝ × ℝ) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p :=
  (NormedSpace.fromTangentSpace p).symm (0, Real.exp p.2.2, p.1 * Real.exp p.2.2)

private def dZ0 (p : ℝ × ℝ × ℝ) : ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p :=
  (1 : ℂ) ⊗ₜ[ℝ] dX0 p - Complex.I ⊗ₜ[ℝ] dY0 p

private theorem dZ0_re_tmul (c : ℂ) (p : ℝ × ℝ × ℝ) :
    TauCeti.realPart (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) (c • dZ0 p) =
      c.re • dX0 p + c.im • dY0 p := by
  rw [dZ0, smul_sub, map_sub, TauCeti.realPart_smul, TauCeti.realPart_smul]
  simp only [TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, one_smul, zero_smul]
  module

private theorem dZ0_im_tmul (c : ℂ) (p : ℝ × ℝ × ℝ) :
    TauCeti.imaginaryPart (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) (c • dZ0 p) =
      c.im • dX0 p - c.re • dY0 p := by
  rw [dZ0, smul_sub, map_sub, TauCeti.imaginaryPart_smul, TauCeti.imaginaryPart_smul]
  simp only [TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, one_smul, zero_smul]
  module

private theorem dZ0_re (c : ℂ) (p : ℝ × ℝ × ℝ) :
    NormedSpace.fromTangentSpace p
        (TauCeti.realPart (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) (c • dZ0 p)) =
      (c.re, c.im * Real.exp p.2.2, c.im * (p.1 * Real.exp p.2.2)) := by
  rw [dZ0_re_tmul, map_add, map_smul, map_smul, dX0, dY0,
    NormedSpace.fromTangentSpace_symm_apply, NormedSpace.fromTangentSpace_symm_apply]
  change (c.re • (1, 0, 0) + c.im • (0, Real.exp p.2.2, p.1 * Real.exp p.2.2) : ℝ × ℝ × ℝ) = _
  ext <;> simp

private theorem dZ0_im (c : ℂ) (p : ℝ × ℝ × ℝ) :
    NormedSpace.fromTangentSpace p
        (TauCeti.imaginaryPart (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) (c • dZ0 p)) =
      (c.im, -c.re * Real.exp p.2.2, -c.re * (p.1 * Real.exp p.2.2)) := by
  rw [dZ0_im_tmul, map_sub, map_smul, map_smul, dX0, dY0,
    NormedSpace.fromTangentSpace_symm_apply, NormedSpace.fromTangentSpace_symm_apply]
  change (c.im • (1, 0, 0) - c.re • (0, Real.exp p.2.2, p.1 * Real.exp p.2.2) : ℝ × ℝ × ℝ) = _
  ext <;> simp

private theorem dZ0_ne_zero (p : ℝ × ℝ × ℝ) : dZ0 p ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun z ↦ NormedSpace.fromTangentSpace p
    (TauCeti.realPart (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) z)) h
  rw [← one_smul ℂ (dZ0 p), dZ0_re, map_zero, map_zero] at h1
  simp at h1

private theorem dX0_contMDiff :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ (T% dX0) :=
  (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (E := ℝ × ℝ × ℝ) (n := ∞) (V := dX0)).2
    (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ × ℝ ↦ ((1, 0, 0) : ℝ × ℝ × ℝ)))

private theorem dY0_contMDiff :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ (T% dY0) :=
  (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (E := ℝ × ℝ × ℝ) (n := ∞) (V := dY0)).2
    (contDiff_const.prodMk
      ((Real.contDiff_exp.comp (contDiff_snd.comp contDiff_snd)).prodMk
        (contDiff_fst.mul (Real.contDiff_exp.comp (contDiff_snd.comp contDiff_snd)))))

/-- Any smooth rank-`1` complex distribution spanned by `Z₀ = 1 ⊗ X - i ⊗ Y` with `X, Y` smooth
is automatically involutive: `[f Z₀, g Z₀]` always lies in `span_ℂ {Z₀}`. -/
private theorem rankOne_complexMlieBracket_mem
    {X Y : Π p : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p}
    (hX : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ (T% X))
    (hY : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ (T% Y))
    {c₁ c₂ d₁ d₂ : (ℝ × ℝ × ℝ) → ℝ} {p : ℝ × ℝ × ℝ}
    (hc₁ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) c₁ p)
    (hc₂ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) c₂ p)
    (hd₁ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) d₁ p)
    (hd₂ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) d₂ p) :
    complexMlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun q ↦ ((c₁ q : ℂ) + Complex.I * (c₂ q : ℂ)) •
          ((1 : ℂ) ⊗ₜ[ℝ] X q - Complex.I ⊗ₜ[ℝ] Y q))
        (fun q ↦ ((d₁ q : ℂ) + Complex.I * (d₂ q : ℂ)) •
          ((1 : ℂ) ⊗ₜ[ℝ] X q - Complex.I ⊗ₜ[ℝ] Y q)) p ∈
      Submodule.span ℂ {(1 : ℂ) ⊗ₜ[ℝ] X p - Complex.I ⊗ₜ[ℝ] Y p} := by
  let Z0 : Π q : ℝ × ℝ × ℝ, ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q :=
    fun q ↦ (1 : ℂ) ⊗ₜ[ℝ] X q - Complex.I ⊗ₜ[ℝ] Y q
  let Z : Π q : ℝ × ℝ × ℝ, ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q :=
    fun q ↦ ((c₁ q : ℂ) + Complex.I * (c₂ q : ℂ)) • Z0 q
  let W : Π q : ℝ × ℝ × ℝ, ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q :=
    fun q ↦ ((d₁ q : ℂ) + Complex.I * (d₂ q : ℂ)) • Z0 q
  change complexMlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ) Z W p ∈ Submodule.span ℂ {Z0 p}
  let u₁ : Π q : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q := fun q ↦ c₁ q • X q + c₂ q • Y q
  let u₂ : Π q : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q :=
    fun q ↦ c₂ q • X q + (-c₁ q) • Y q
  let v₁ : Π q : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q := fun q ↦ d₁ q • X q + d₂ q • Y q
  let v₂ : Π q : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q :=
    fun q ↦ d₂ q • X q + (-d₁ q) • Y q
  have hXm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent (T% X) p :=
    hX.contMDiffAt.mdifferentiableAt (by simp)
  have hYm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent (T% Y) p :=
    hY.contMDiffAt.mdifferentiableAt (by simp)
  have hlin {a₁ a₂ b₁ b₂ : (ℝ × ℝ × ℝ) → ℝ}
      (ha₁ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) a₁ p)
      (ha₂ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) a₂ p)
      (hb₁ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) b₁ p)
      (hb₂ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) b₂ p) :
      mlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun q ↦ a₁ q • X q + a₂ q • Y q) (fun q ↦ b₁ q • X q + b₂ q • Y q) p =
        (a₁ p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) b₁ p (X p) +
          a₂ p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) b₁ p (Y p) -
          b₁ p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) a₁ p (X p) -
          b₂ p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) a₁ p (Y p)) • X p +
        (a₁ p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) b₂ p (X p) +
          a₂ p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) b₂ p (Y p) -
          b₁ p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) a₂ p (X p) -
          b₂ p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) a₂ p (Y p)) • Y p +
        (a₁ p * b₂ p - a₂ p * b₁ p) • mlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ) X Y p := by
    have hsm1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent
        (T% (a₁ • X)) p := ha₁.smul_section hXm
    have hsm2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent
        (T% (a₂ • Y)) p := ha₂.smul_section hYm
    have hsm3 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent
        (T% (b₁ • X)) p := hb₁.smul_section hXm
    have hsm4 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent
        (T% (b₂ • Y)) p := hb₂.smul_section hYm
    change mlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ) (a₁ • X + a₂ • Y) (b₁ • X + b₂ • Y) p = _
    rw [VectorField.mlieBracket_add_left hsm1 hsm2,
      VectorField.mlieBracket_add_right hsm3 hsm4,
      VectorField.mlieBracket_add_right hsm3 hsm4,
      VectorField.mlieBracket_smul_left ha₁ hXm,
      VectorField.mlieBracket_smul_right hb₁ hXm,
      VectorField.mlieBracket_smul_left ha₁ hXm,
      VectorField.mlieBracket_smul_right hb₂ hYm,
      VectorField.mlieBracket_smul_left ha₂ hYm,
      VectorField.mlieBracket_smul_right hb₁ hXm,
      VectorField.mlieBracket_smul_left ha₂ hYm,
      VectorField.mlieBracket_smul_right hb₂ hYm,
      VectorField.mlieBracket_swap_apply (V := Y) (W := X)]
    have hsm_eval (f : (ℝ × ℝ × ℝ) → ℝ) (W : Π q, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q) :
        (f • W) p = f p • W p := rfl
    simp only [VectorField.mlieBracket_self, Pi.zero_apply, smul_zero, add_zero, hsm_eval,
      map_smul, smul_eq_mul, smul_add, smul_neg, smul_smul]
    module
  have hreZ : (fun q ↦ TauCeti.realPart _ (Z q)) = u₁ := funext fun q ↦ by
    simp only [Z, Z0, u₁, smul_sub, map_sub, TauCeti.realPart_smul, TauCeti.realPart_tmul,
      TauCeti.imaginaryPart_tmul, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.ofReal_im, Complex.I_im, mul_zero, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, zero_add, Complex.one_re, Complex.one_im, one_smul, zero_smul]
    module
  have himZ : (fun q ↦ TauCeti.imaginaryPart _ (Z q)) = u₂ := funext fun q ↦ by
    simp only [Z, Z0, u₂, smul_sub, map_sub, TauCeti.imaginaryPart_smul, TauCeti.realPart_tmul,
      TauCeti.imaginaryPart_tmul, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.ofReal_im, Complex.I_im, mul_zero, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, zero_add, Complex.one_re, Complex.one_im, one_smul, zero_smul]
    module
  have hreW : (fun q ↦ TauCeti.realPart _ (W q)) = v₁ := funext fun q ↦ by
    simp only [W, Z0, v₁, smul_sub, map_sub, TauCeti.realPart_smul, TauCeti.realPart_tmul,
      TauCeti.imaginaryPart_tmul, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.ofReal_im, Complex.I_im, mul_zero, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, zero_add, Complex.one_re, Complex.one_im, one_smul, zero_smul]
    module
  have himW : (fun q ↦ TauCeti.imaginaryPart _ (W q)) = v₂ := funext fun q ↦ by
    simp only [W, Z0, v₂, smul_sub, map_sub, TauCeti.imaginaryPart_smul, TauCeti.realPart_tmul,
      TauCeti.imaginaryPart_tmul, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.ofReal_im, Complex.I_im, mul_zero, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, zero_add, Complex.one_re, Complex.one_im, one_smul, zero_smul]
    module
  have hc₁n : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) (fun q ↦ -c₁ q) p := hc₁.neg
  have hd₁n : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) (fun q ↦ -d₁ q) p := hd₁.neg
  have hneg {f : (ℝ × ℝ × ℝ) → ℝ} (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
      mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (fun q ↦ -f q) p v = -mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) f p v := by
    change mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (-f) p v = _
    rw [mvfderiv_neg]; rfl
  let α : ℝ :=
    (c₁ p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) d₁ p (X p) +
      c₂ p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) d₁ p (Y p) -
      d₁ p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) c₁ p (X p) -
      d₂ p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) c₁ p (Y p)) -
    (c₂ p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) d₂ p (X p) +
      (-c₁ p) * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) d₂ p (Y p) -
      d₂ p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) c₂ p (X p) -
      (-d₁ p) * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) c₂ p (Y p))
  let β : ℝ :=
    (c₁ p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) d₂ p (X p) +
      c₂ p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) d₂ p (Y p) -
      d₁ p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) c₂ p (X p) -
      d₂ p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) c₂ p (Y p)) +
    (c₂ p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) d₁ p (X p) +
      (-c₁ p) * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) d₁ p (Y p) -
      d₂ p * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) c₁ p (X p) -
      (-d₁ p) * mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) c₁ p (Y p))
  have hmem : complexMlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ) Z W p =
      ((α : ℂ) + Complex.I * (β : ℂ)) • Z0 p := by
    apply TauCeti.complexification_ext
    · rw [realPart_complexMlieBracket, hreZ, himZ, hreW, himW]
      dsimp only [u₁, u₂, v₁, v₂]
      rw [hlin hc₁ hc₂ hd₁ hd₂, hlin hc₂ hc₁n hd₂ hd₁n]
      simp only [hneg, Z0, smul_sub, map_sub, TauCeti.realPart_smul, TauCeti.realPart_tmul,
        TauCeti.imaginaryPart_tmul, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        zero_mul, Complex.ofReal_im, Complex.I_im, mul_zero, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, one_mul, zero_add, Complex.one_re, Complex.one_im, one_smul, zero_smul,
        α, β]
      module
    · rw [imaginaryPart_complexMlieBracket, hreZ, himZ, hreW, himW]
      dsimp only [u₁, u₂, v₁, v₂]
      rw [hlin hc₁ hc₂ hd₂ hd₁n, hlin hc₂ hc₁n hd₁ hd₂]
      simp only [hneg, Z0, smul_sub, map_sub, TauCeti.imaginaryPart_smul, TauCeti.realPart_tmul,
        TauCeti.imaginaryPart_tmul, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        zero_mul, Complex.ofReal_im, Complex.I_im, mul_zero, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, one_mul, zero_add, Complex.one_re, Complex.one_im, one_smul, zero_smul,
        α, β]
      module
  rw [hmem]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

private theorem deformedCR3_involutive :
    IsInvolutiveComplexDistribution 𝓘(ℝ, ℝ × ℝ × ℝ) (fun p ↦ Submodule.span ℂ {dZ0 p}) := by
  rw [isInvolutiveComplexDistribution_iff]
  intro U hU Z W hZre _ hWre _ hZD hWD p hp
  have hcoeff {V : Π q : ℝ × ℝ × ℝ, ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q}
      (hVD : ∀ q ∈ U, V q ∈ Submodule.span ℂ {dZ0 q}) {q : ℝ × ℝ × ℝ} (hq : q ∈ U) :
      V q = (((NormedSpace.fromTangentSpace q (TauCeti.realPart _ (V q))).1 : ℂ) +
        Complex.I * ((Real.exp (-q.2.2) *
          (NormedSpace.fromTangentSpace q (TauCeti.realPart _ (V q))).2.1 : ℝ) : ℂ)) •
        ((1 : ℂ) ⊗ₜ[ℝ] dX0 q - Complex.I ⊗ₜ[ℝ] dY0 q) := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hVD q hq)
    rw [← hc, dZ0_re]
    change c • dZ0 q =
      ((c.re : ℂ) + Complex.I * ((Real.exp (-q.2.2) * (c.im * Real.exp q.2.2) : ℝ) : ℂ)) •
        dZ0 q
    congr 1
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im]
      ring
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
      calc c.im = c.im * (Real.exp (-q.2.2) * Real.exp q.2.2) := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ = Real.exp (-q.2.2) * (c.im * Real.exp q.2.2) := by ring
  let c₁ : (ℝ × ℝ × ℝ) → ℝ :=
    fun q ↦ (NormedSpace.fromTangentSpace q (TauCeti.realPart _ (Z q))).1
  let c₂ : (ℝ × ℝ × ℝ) → ℝ := fun q ↦
    Real.exp (-q.2.2) * (NormedSpace.fromTangentSpace q (TauCeti.realPart _ (Z q))).2.1
  let d₁ : (ℝ × ℝ × ℝ) → ℝ :=
    fun q ↦ (NormedSpace.fromTangentSpace q (TauCeti.realPart _ (W q))).1
  let d₂ : (ℝ × ℝ × ℝ) → ℝ := fun q ↦
    Real.exp (-q.2.2) * (NormedSpace.fromTangentSpace q (TauCeti.realPart _ (W q))).2.1
  rw [complexMlieBracket_congr
    (eventually_of_mem (hU.mem_nhds hp) fun q hq ↦ hcoeff hZD hq)
    (eventually_of_mem (hU.mem_nhds hp) fun q hq ↦ hcoeff hWD hq)]
  have hZrep := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1
    ((hZre p hp).mdifferentiableAt (hU.mem_nhds hp))
  have hWrep := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1
    ((hWre p hp).mdifferentiableAt (hU.mem_nhds hp))
  have hexp : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ Real.exp (-q.2.2)) p :=
    (Real.differentiable_exp.comp
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).differentiable.neg) p
  have hc₁ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) c₁ p :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).differentiableAt.comp p hZrep).mdifferentiableAt
  have hc₂ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) c₂ p :=
    (hexp.mul (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).differentiableAt.comp p hZrep)).mdifferentiableAt
  have hd₁ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) d₁ p :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).differentiableAt.comp p hWrep).mdifferentiableAt
  have hd₂ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) d₂ p :=
    (hexp.mul (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).differentiableAt.comp p hWrep)).mdifferentiableAt
  change _ ∈ Submodule.span ℂ {(1 : ℂ) ⊗ₜ[ℝ] dX0 p - Complex.I ⊗ₜ[ℝ] dY0 p}
  exact rankOne_complexMlieBracket_mem dX0_contMDiff dY0_contMDiff hc₁ hc₂ hd₁ hd₂

/-- **Counterexample CR manifold (`Source Discrepancy 3`)**: the deformed `3`-dimensional CR
structure on
`ℝ × ℝ × ℝ` spanned by `Z = ∂_x - i e^z (∂_y + x ∂_z)`. It is smooth, integrable, and strictly
pseudoconvex with respect to `η = dz - x dy`, yet its Tanaka--Webster contact metric structure is
neither k-contact nor normal (hence neither Sasakian nor generalized Sasakian). -/
def deformedCR3 : SmoothCRStructure 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) where
  subbundle p := Submodule.span ℂ {dZ0 p}
  crDim := 1
  disjoint_conj p z hz hconj := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hconj
    have hre := congrArg (fun w ↦ NormedSpace.fromTangentSpace p
      (TauCeti.realPart (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) w)) hd
    have him := congrArg (fun w ↦ NormedSpace.fromTangentSpace p
      (TauCeti.imaginaryPart (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) w)) hd
    rw [realPart_tmulConj, dZ0_re, dZ0_re] at hre
    rw [imaginaryPart_tmulConj, map_neg, dZ0_im, dZ0_im] at him
    have hexp : Real.exp p.2.2 ≠ 0 := ne_of_gt (Real.exp_pos p.2.2)
    have h1 : d.re = c.re := congrArg Prod.fst hre
    have h2 : -d.re * Real.exp p.2.2 = c.re * Real.exp p.2.2 := by
      simpa using congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.1) him
    have h3 : d.im * Real.exp p.2.2 = c.im * Real.exp p.2.2 :=
      congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.1) hre
    have h4 : d.im = -c.im := by simpa using congrArg Prod.fst him
    have h2' : -d.re = c.re := mul_right_cancel₀ hexp h2
    have h3' : d.im = c.im := mul_right_cancel₀ hexp h3
    have hc0 : c = 0 := Complex.ext (by simp only [Complex.zero_re]; linarith)
      (by simp only [Complex.zero_im]; linarith)
    rw [hc0, zero_smul]
  exists_localFrame _ := ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ ↦ dZ0,
    fun _ ↦ by
      have heq : (fun y : ℝ × ℝ × ℝ ↦
          TauCeti.realPart (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) y) (dZ0 y)) = dX0 :=
        funext fun y ↦ (NormedSpace.fromTangentSpace y).injective <| by
          simpa [dX0] using dZ0_re 1 y
      exact dX0_contMDiff.contMDiffOn.congr fun y _ ↦
        TotalSpace.ext rfl (heq_of_eq (congrFun heq y)),
    fun _ ↦ by
      have heq : (fun y : ℝ × ℝ × ℝ ↦
          TauCeti.imaginaryPart (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) y) (dZ0 y)) = -dY0 :=
        funext fun y ↦ (NormedSpace.fromTangentSpace y).injective <| by
          have h := dZ0_im 1 y
          simp only [one_smul, Complex.one_im, Complex.one_re, neg_mul] at h
          rw [h, Pi.neg_apply, map_neg]; simp [dY0]
      exact dY0_contMDiff.neg_section.contMDiffOn.congr fun y _ ↦
        TotalSpace.ext rfl (heq_of_eq (congrFun heq y)),
    fun y _ ↦ linearIndependent_unique_iff.2 (dZ0_ne_zero y),
    fun y _ ↦ by simp⟩
  involutive := deformedCR3_involutive

/-- The standard contact `1`-form `η = dz - x dy` is strictly pseudoconvex for `deformedCR3`. -/
theorem isStrictlyPseudoconvexForm_deformedCR3 :
    IsStrictlyPseudoconvexForm heisenbergContactForm deformedCR3.toAlmostCRStructure := by
  have hker : ∀ p : ℝ × ℝ × ℝ,
      deformedCR3.realSubbundle p = heisenbergContactForm.kerDistribution p := fun p ↦ by
    ext v
    rw [AlmostCRStructure.mem_realSubbundle_iff, SmoothForm.mem_kerDistribution,
      heisenbergContactForm_apply, sub_eq_zero]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have h := dZ0_re c p; rw [NormedSpace.fromTangentSpace_apply] at h; rw [h]; ring
    · intro hv
      let c : ℂ := (v.1 : ℂ) + Complex.I * ((Real.exp (-p.2.2) * v.2.1 : ℝ) : ℂ)
      have hcre : c.re = v.1 := by
        simp only [c, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im]
        ring
      have hcim : c.im = Real.exp (-p.2.2) * v.2.1 := by
        simp only [c, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re]
        ring
      refine ⟨c • dZ0 p, Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)), ?_⟩
      apply (NormedSpace.fromTangentSpace p).injective
      rw [dZ0_re, NormedSpace.fromTangentSpace_apply]
      have he : Real.exp (-p.2.2) * Real.exp p.2.2 = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      ext
      · exact hcre
      · rw [hcim]
        calc Real.exp (-p.2.2) * v.2.1 * Real.exp p.2.2
            = v.2.1 * (Real.exp (-p.2.2) * Real.exp p.2.2) := by ring
          _ = v.2.1 := by rw [he, mul_one]
      · rw [hcim]
        calc Real.exp (-p.2.2) * v.2.1 * (p.1 * Real.exp p.2.2)
            = p.1 * v.2.1 * (Real.exp (-p.2.2) * Real.exp p.2.2) := by ring
          _ = v.2.2 := by rw [he, mul_one, hv]
  have hpseudo : IsPseudohermitianForm heisenbergContactForm deformedCR3.toAlmostCRStructure :=
    (isPseudohermitianForm_iff _ _).mpr ⟨fun p h0 ↦ by
      have h1 := TauCeti.standardContactForm_apply_standardReebField p
      rw [← heisenbergContactForm_eq_standardContactForm, h0] at h1; norm_num at h1, hker⟩
  rw [isStrictlyPseudoconvexForm_iff]
  refine ⟨hpseudo, fun p u hu ↦ ?_⟩
  have hu_ker : u.1.2.2 = p.1 * u.1.2.1 := by
    have h0 := hpseudo.apply_coe_eq_zero u
    rw [heisenbergContactForm_apply, sub_eq_zero] at h0
    exact h0
  have he : Real.exp (-p.2.2) * Real.exp p.2.2 = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hJu_eq : NormedSpace.fromTangentSpace p (deformedCR3.J p u).1 =
      (-(Real.exp (-p.2.2) * u.1.2.1), u.1.1 * Real.exp p.2.2,
        p.1 * (u.1.1 * Real.exp p.2.2)) := by
    let c : ℂ := (u.1.1 : ℂ) + Complex.I * ((Real.exp (-p.2.2) * u.1.2.1 : ℝ) : ℂ)
    have hcre : c.re = u.1.1 := by
      simp only [c, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im]
      ring
    have hcim : c.im = Real.exp (-p.2.2) * u.1.2.1 := by
      simp only [c, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re]
      ring
    have hz : c • dZ0 p ∈ deformedCR3.subbundle p :=
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hre : TauCeti.realPart (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) (c • dZ0 p) = u.1 := by
      apply (NormedSpace.fromTangentSpace p).injective
      rw [dZ0_re, NormedSpace.fromTangentSpace_apply]
      ext
      · exact hcre
      · rw [hcim]
        calc Real.exp (-p.2.2) * u.1.2.1 * Real.exp p.2.2
            = u.1.2.1 * (Real.exp (-p.2.2) * Real.exp p.2.2) := by ring
          _ = u.1.2.1 := by rw [he, mul_one]
      · rw [hcim]
        calc Real.exp (-p.2.2) * u.1.2.1 * (p.1 * Real.exp p.2.2)
            = p.1 * u.1.2.1 * (Real.exp (-p.2.2) * Real.exp p.2.2) := by ring
          _ = u.1.2.2 := by rw [he, mul_one, hu_ker]
    have hJ := deformedCR3.J_realPart_of_mem_subbundle hz
    have heq : (⟨TauCeti.realPart (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) (c • dZ0 p),
        deformedCR3.realPart_mem_realSubbundle hz⟩ : deformedCR3.realSubbundle p) = u :=
      Subtype.ext hre
    rw [heq] at hJ
    rw [hJ, map_neg, dZ0_im]
    ext
    · simp only [Prod.fst_neg, hcim]
    · simp only [Prod.snd_neg, Prod.fst_neg, hcre, neg_mul, neg_neg]
    · simp only [Prod.snd_neg, hcre, neg_mul, neg_neg]; ring
  have hlevi : leviForm heisenbergContactForm deformedCR3.toAlmostCRStructure p u u =
      (1 / 2 : ℝ) *
        (Real.exp p.2.2 * (u.1.1 * u.1.1) + Real.exp (-p.2.2) * (u.1.2.1 * u.1.2.1)) := by
    rw [leviForm_def, heisenbergContactForm_eq_standardContactForm,
      TauCeti.mextDeriv_standardContactForm_apply,
      show (deformedCR3.J p u).1.1 = -(Real.exp (-p.2.2) * u.1.2.1) from congrArg Prod.fst hJu_eq,
      show (deformedCR3.J p u).1.2.1 = u.1.1 * Real.exp p.2.2 from
        congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.1) hJu_eq]
    ring
  rw [hlevi]
  have hne : u.1.1 ≠ 0 ∨ u.1.2.1 ≠ 0 := by
    by_contra h0; push Not at h0; apply hu; ext1
    apply (NormedSpace.fromTangentSpace p).injective
    rw [Submodule.coe_zero, map_zero, NormedSpace.fromTangentSpace_apply]
    exact Prod.ext h0.1 (Prod.ext h0.2 (by rw [hu_ker, h0.2, mul_zero]; rfl))
  have hep1 : 0 < Real.exp p.2.2 := Real.exp_pos p.2.2
  have hep2 : 0 < Real.exp (-p.2.2) := Real.exp_pos (-p.2.2)
  rcases hne with ha | hb
  · nlinarith [mul_pos hep1 (mul_self_pos.mpr ha),
      mul_nonneg (le_of_lt hep2) (mul_self_nonneg u.1.2.1)]
  · nlinarith [mul_nonneg (le_of_lt hep1) (mul_self_nonneg u.1.1),
      mul_pos hep2 (mul_self_pos.mpr hb)]

private theorem isInvertible_mfderiv_ofWithMetric'
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : WithMetric g) :
    (mfderiv I I (WithMetric.ofWithMetric : WithMetric g → M) x).IsInvertible := by
  rw [WithMetric.mfderiv_ofWithMetric]
  exact ⟨ContinuousLinearEquiv.refl ℝ (TangentSpace I x), rfl⟩

private theorem mpullback_toWithMetric_apply
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (U : Π z : WithMetric g, TangentSpace I z) (y : M) :
    VectorField.mpullback I I (WithMetric.toWithMetric g) U y =
      U (WithMetric.toWithMetric g y) := by
  have hcl : (mfderiv I I (WithMetric.toWithMetric g) y).inverse =
      ContinuousLinearMap.id ℝ (TangentSpace I y) := by
    rw [WithMetric.mfderiv_toWithMetric]
    exact ContinuousLinearMap.inverse_eq rfl rfl
  exact (VectorField.mpullback_apply).trans
    (congrArg (fun L : E →L[ℝ] E ↦ L (U (WithMetric.toWithMetric g y))) hcl)

private theorem mpullback_ofWithMetric_apply
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (U : Π y : M, TangentSpace I y) (x : WithMetric g) :
    VectorField.mpullback I I (WithMetric.ofWithMetric : WithMetric g → M) U x =
      U x.ofWithMetric := by
  have hcl : (mfderiv I I (WithMetric.ofWithMetric : WithMetric g → M) x).inverse =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
    rw [WithMetric.mfderiv_ofWithMetric]
    exact ContinuousLinearMap.inverse_eq rfl rfl
  exact (VectorField.mpullback_apply).trans
    (congrArg (fun L : E →L[ℝ] E ↦ L (U x.ofWithMetric)) hcl)

private theorem mlieBracket_withMetric
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {V W : Π x : WithMetric g, TangentSpace I x}
    (hV : ContMDiff I I.tangent ∞ (T% V)) (hW : ContMDiff I I.tangent ∞ (T% W))
    (x : WithMetric g) :
    mlieBracket I V W x =
      mlieBracket I
        (fun y : M ↦ (V (WithMetric.toWithMetric g y) : TangentSpace I y))
        (fun y : M ↦ (W (WithMetric.toWithMetric g y) : TangentSpace I y)) x.ofWithMetric := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (minSmoothness ℝ 2) (WithMetric g) := IsManifold.of_le (n := ∞) (by simp)
  have hpb := VectorField.mpullback_mlieBracket (I := I) (I' := I)
    (f := WithMetric.toWithMetric g) (V := V) (W := W) (x₀ := x.ofWithMetric)
    ((hV.contMDiffAt (x := x)).mdifferentiableAt (by simp))
    ((hW.contMDiffAt (x := x)).mdifferentiableAt (by simp))
    (WithMetric.contMDiff_toWithMetric (g := g) x.ofWithMetric) (le_rfl : minSmoothness ℝ 2 ≤ _)
  have hV_eq : VectorField.mpullback I I (WithMetric.toWithMetric g) V =
      fun y : M ↦ (V (WithMetric.toWithMetric g y) : TangentSpace I y) :=
    funext fun y ↦ mpullback_toWithMetric_apply g V y
  have hW_eq : VectorField.mpullback I I (WithMetric.toWithMetric g) W =
      fun y : M ↦ (W (WithMetric.toWithMetric g y) : TangentSpace I y) :=
    funext fun y ↦ mpullback_toWithMetric_apply g W y
  have hL : VectorField.mpullback I I (WithMetric.toWithMetric g) (mlieBracket I V W)
      x.ofWithMetric = mlieBracket I V W x := by
    rw [mpullback_toWithMetric_apply, WithMetric.toWithMetric_ofWithMetric]
  exact hL.symm.trans (hpb.trans (by rw [hV_eq, hW_eq]))

private theorem deformedCR3_lieDerivPhi_ne_zero :
    lieDerivPhi (deformedCR3.toAlmostContactMetric isStrictlyPseudoconvexForm_deformedCR3)
      (VectorField.mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) WithMetric.ofWithMetric dX0)
      (WithMetric.toWithMetric
        (deformedCR3.toRiemannianMetric isStrictlyPseudoconvexForm_deformedCR3) (0, 0, 0)) ≠ 0 := by
  let g := deformedCR3.toRiemannianMetric isStrictlyPseudoconvexForm_deformedCR3
  let S := deformedCR3.toAlmostContactMetric isStrictlyPseudoconvexForm_deformedCR3
  let X : Π x : WithMetric g, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x :=
    VectorField.mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) WithMetric.ofWithMetric dX0
  have hX_sm : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ (T% X) :=
    dX0_contMDiff.mpullback_vectorField (WithMetric.contMDiff_ofWithMetric (g := g))
      (isInvertible_mfderiv_ofWithMetric' g) le_rfl
  have hX_eq : ∀ x : WithMetric g, X x = dX0 x.ofWithMetric := fun x ↦
    mpullback_ofWithMetric_apply g dX0 x
  have hreeb : ∀ p : ℝ × ℝ × ℝ,
      heisenbergContactForm.reebVectorField p = ((0, 0, 1) : ℝ × ℝ × ℝ) := fun p ↦ by
    rw [heisenbergContactForm_eq_standardContactForm, TauCeti.reebVectorField_standardContactForm]
    exact TauCeti.standardReebField_apply p
  have hξ : ∀ x : WithMetric g, S.ξ x = ((0, 0, 1) : ℝ × ℝ × ℝ) := fun x ↦ by
    have h := deformedCR3.toAlmostContactMetric_ξ isStrictlyPseudoconvexForm_deformedCR3 x
    rw [WithMetric.mfderiv_ofWithMetric_apply] at h
    exact h.trans (hreeb x.ofWithMetric)
  have hφX : ∀ x : WithMetric g,
      S.φ x (X x) = ((0, Real.exp x.ofWithMetric.2.2,
        x.ofWithMetric.1 * Real.exp x.ofWithMetric.2.2) : ℝ × ℝ × ℝ) := fun x ↦ by
    have h := deformedCR3.toAlmostContactMetric_φ_apply
      isStrictlyPseudoconvexForm_deformedCR3 x (X x)
    rw [WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply] at h
    refine h.trans ?_
    rw [hX_eq x, AlmostCRStructure.toAlmostContact_φ_apply]
    let p := x.ofWithMetric
    have hηX : heisenbergContactForm.1 p ![dX0 p] = 0 := by
      rw [heisenbergContactForm_apply]; simp [dX0, NormedSpace.fromTangentSpace_symm_apply]
    have hmem : dX0 p ∈ deformedCR3.realSubbundle p := by
      rw [isStrictlyPseudoconvexForm_deformedCR3.toIsPseudohermitianForm.realSubbundle_eq,
        SmoothForm.mem_kerDistribution]
      exact hηX
    have hproj : deformedCR3.kerProj isStrictlyPseudoconvexForm_deformedCR3.toIsPseudohermitianForm
        isStrictlyPseudoconvexForm_deformedCR3.isContactForm p (dX0 p) = ⟨dX0 p, hmem⟩ := by
      ext1
      rw [deformedCR3.coe_kerProj_apply, hηX, zero_smul, sub_zero]
    rw [hproj]
    have hz : dZ0 p ∈ deformedCR3.subbundle p := Submodule.subset_span (Set.mem_singleton _)
    have hJ := deformedCR3.J_realPart_of_mem_subbundle hz
    have hre : TauCeti.realPart (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) (dZ0 p) = dX0 p := by
      apply (NormedSpace.fromTangentSpace p).injective
      simpa [dX0] using dZ0_re 1 p
    have heq : (⟨TauCeti.realPart (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) (dZ0 p),
        deformedCR3.realPart_mem_realSubbundle hz⟩ : deformedCR3.realSubbundle p) =
        ⟨dX0 p, hmem⟩ := Subtype.ext hre
    rw [heq] at hJ
    rw [hJ]
    have him := dZ0_im 1 p
    simp only [one_smul, Complex.one_im, Complex.one_re, neg_mul, one_mul] at him
    have hneg : NormedSpace.fromTangentSpace p
        (-TauCeti.imaginaryPart (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) (dZ0 p)) =
        (0, Real.exp p.2.2, p.1 * Real.exp p.2.2) := by
      rw [map_neg, him]; ext <;> simp
    apply (NormedSpace.fromTangentSpace p).injective
    exact hneg.trans (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) p _).symm
  have hbr1 :
      mlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ) S.ξ X (WithMetric.toWithMetric g (0, 0, 0)) = 0 := by
    have hm := mlieBracket_withMetric g (V := S.ξ) (W := X) S.contMDiff_ξ hX_sm
      (WithMetric.toWithMetric g (0, 0, 0))
    rw [WithMetric.ofWithMetric_toWithMetric] at hm
    let ξ₀ : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun _ ↦ (0, 0, 1)
    let X₀ : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun _ ↦ (1, 0, 0)
    have hξ' : (fun y : ℝ × ℝ × ℝ ↦ (S.ξ (WithMetric.toWithMetric g y) :
        TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) y)) = ξ₀ := funext fun y ↦ hξ _
    have hX' : (fun y : ℝ × ℝ × ℝ ↦ (X (WithMetric.toWithMetric g y) :
        TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) y)) = X₀ := funext fun y ↦ by
      rw [hX_eq, WithMetric.ofWithMetric_toWithMetric]; rfl
    have hml : VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ) ξ₀ X₀ (0, 0, 0) =
        (0 : ℝ × ℝ × ℝ) := by
      rw [congrFun (VectorField.mlieBracket_eq_lieBracket (𝕜 := ℝ) (F := ℝ × ℝ × ℝ)
        (V := ξ₀) (W := X₀)) (0, 0, 0), lieBracket_eq]
      dsimp only [ξ₀, X₀]
      rw [fderiv_fun_const, fderiv_fun_const]
      simp
      rfl
    exact hm.trans ((congrArg₂
      (fun V W ↦ VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ) V W (0, 0, 0)) hξ' hX').trans hml)
  have hbr2 : (mlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ) S.ξ (fun y ↦ S.φ y (X y))
      (WithMetric.toWithMetric g (0, 0, 0))).2.1 = 1 := by
    have hm := mlieBracket_withMetric g (V := S.ξ) (W := fun y ↦ S.φ y (X y))
      S.contMDiff_ξ (S.contMDiff_φ_apply hX_sm) (WithMetric.toWithMetric g (0, 0, 0))
    rw [WithMetric.ofWithMetric_toWithMetric] at hm
    have hm2 := congrArg (fun v : ℝ × ℝ × ℝ ↦ v.2.1) hm
    let ξ₀ : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun _ ↦ (0, 0, 1)
    let φX₀ : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) :=
      fun p ↦ (0, Real.exp p.2.2, p.1 * Real.exp p.2.2)
    have hξ' : (fun y : ℝ × ℝ × ℝ ↦ (S.ξ (WithMetric.toWithMetric g y) :
        TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) y)) = ξ₀ := funext fun y ↦ hξ _
    have hφX' : (fun y : ℝ × ℝ × ℝ ↦ (S.φ (WithMetric.toWithMetric g y)
          (X (WithMetric.toWithMetric g y)) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) y)) = φX₀ :=
      funext fun y ↦ by rw [hφX, WithMetric.ofWithMetric_toWithMetric]
    refine hm2.trans ((congrArg₂
      (fun V W ↦ (VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ) V W (0, 0, 0)).2.1) hξ' hφX').trans ?_)
    rw [congrFun (VectorField.mlieBracket_eq_lieBracket (𝕜 := ℝ) (F := ℝ × ℝ × ℝ)
      (V := ξ₀) (W := φX₀)) (0, 0, 0), lieBracket_eq]
    dsimp only [ξ₀]
    rw [fderiv_fun_const, Pi.zero_apply, zero_apply, sub_zero]
    have hg : DifferentiableAt ℝ φX₀ (0, 0, 0) :=
      differentiableAt_const _ |>.prodMk <|
        (Real.differentiable_exp.comp
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).differentiable) _ |>.prodMk <|
          differentiableAt_fst.mul
            ((Real.differentiable_exp.comp
              ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
                (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).differentiable) _)
    have hcomp : (fderiv ℝ φX₀ (0, 0, 0) (0, 0, 1)).2.1 =
        fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ Real.exp q.2.2) (0, 0, 0) (0, 0, 1) := by
      have hpr := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp (0, 0, 0) hg.hasFDerivAt
      exact (congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ ↦ L (0, 0, 1)) hpr.fderiv).symm
    rw [hcomp]
    have hchain := (Real.hasDerivAt_exp 0).comp_hasFDerivAt (0, 0, 0)
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := (0, 0, 0)))
    change (fderiv ℝ (Real.exp ∘ ⇑((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) (0, 0, 0)) (0, 0, 1) = 1
    rw [hchain.fderiv]
    simp only [Real.exp_zero, smul_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one]
  intro h0
  have h1 := congrArg (fun v : ℝ × ℝ × ℝ ↦ v.2.1) h0
  rw [lieDerivPhi_def, hbr1, map_zero, sub_zero, hbr2] at h1
  have h1' : (1 : ℝ) = (0 : ℝ × ℝ × ℝ).2.1 := h1
  simp at h1'

/-- **Source Discrepancy 3 (non-k-contact)**: the Tanaka--Webster contact metric structure of
the strictly
pseudoconvex CR manifold `(ℝ³, deformedCR3, dz - x dy)` is **not** k-contact. -/
theorem deformedCR3_not_isKContact :
    ¬ (deformedCR3.toAlmostContactMetric isStrictlyPseudoconvexForm_deformedCR3).IsKContact := by
  let g := deformedCR3.toRiemannianMetric isStrictlyPseudoconvexForm_deformedCR3
  let X : Π x : WithMetric g, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x :=
    VectorField.mpullback 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) WithMetric.ofWithMetric dX0
  have hX_sm : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ (T% X) :=
    dX0_contMDiff.mpullback_vectorField (WithMetric.contMDiff_ofWithMetric (g := _))
      (isInvertible_mfderiv_ofWithMetric' _) le_rfl
  intro hK
  exact deformedCR3_lieDerivPhi_ne_zero
    ((isKContact_iff_lieDerivPhi_eq_zero
      (deformedCR3.isContactMetric_toAlmostContactMetric isStrictlyPseudoconvexForm_deformedCR3)).mp
      hK hX_sm (WithMetric.toWithMetric _ (0, 0, 0)))

/-- **Source Discrepancy 3 (non-Sasakian)**: the Tanaka--Webster contact metric structure of
`deformedCR3` is
**not** Sasakian. -/
theorem deformedCR3_not_isSasakian :
    ¬ (deformedCR3.toAlmostContactMetric isStrictlyPseudoconvexForm_deformedCR3).IsSasakian :=
  fun hSas ↦ deformedCR3_not_isKContact hSas.isKContact

/-- **Source Discrepancy 3 (non-normal)**: the Tanaka--Webster almost contact metric structure
of `deformedCR3`
is **not** normal. -/
theorem deformedCR3_not_isNormal :
    ¬ (deformedCR3.toAlmostContactMetric isStrictlyPseudoconvexForm_deformedCR3).IsNormal :=
  fun hN ↦ deformedCR3_not_isSasakian
    ((deformedCR3.toAlmostContactMetric isStrictlyPseudoconvexForm_deformedCR3).isSasakian_iff.mpr
      ⟨deformedCR3.isContactMetric_toAlmostContactMetric isStrictlyPseudoconvexForm_deformedCR3,
        hN⟩)

/-- **Source Discrepancy 3 (refuting `main.tex` line 261)**: the generalized almost contact
metric structure
`ofAlmostContactMetric` associated to the integrable strictly pseudoconvex CR manifold `deformedCR3`
is **not** normal, refuting the claim in Section 3 (`main.tex` line 261) that CR involutivity
alone implies normality. -/
theorem deformedCR3_ofAlmostContactMetric_not_isNormal :
    ¬ (ofAlmostContactMetric
        (deformedCR3.toAlmostContactMetric isStrictlyPseudoconvexForm_deformedCR3)
        ).toAlmostGeneralizedContactStructure.IsNormal := by
  rw [isNormal_ofAlmostContactMetric_iff]
  exact deformedCR3_not_isNormal

/-- **Source Discrepancy 3 (refuting `main.tex` lines 328--329)**: for **every** closed `2`-form
`B` (in
particular `B = dη`), the `B`-field transform of `ofAlmostContactMetric` for `deformedCR3` is
**not** normal. -/
theorem deformedCR3_bFieldTransform_not_isNormal
    (B : SmoothTwoForm 𝓘(ℝ, ℝ × ℝ × ℝ)
      (WithMetric (deformedCR3.toRiemannianMetric isStrictlyPseudoconvexForm_deformedCR3)))
    (hB : B.IsClosed) :
    ¬ ((ofAlmostContactMetric
        (deformedCR3.toAlmostContactMetric isStrictlyPseudoconvexForm_deformedCR3)
        ).bFieldTransform B).toAlmostGeneralizedContactStructure.IsNormal := by
  rw [GeneralizedAlmostContactMetric.bFieldTransform_toAlmostGeneralizedContactStructure,
    AlmostGeneralizedContactStructure.isNormal_bFieldTransform_iff hB]
  exact deformedCR3_ofAlmostContactMetric_not_isNormal

/-- **Source Discrepancy 3 (refuting Main Theorem 2, `main.tex` lines 94--96 & 321--331)**: for
**every**
closed `2`-form `B` (including `B = 0` and `B = dη`), the `B`-field transform of the generalized
almost contact metric structure induced by the strictly pseudoconvex CR manifold `deformedCR3` is
**not** generalized Sasakian. -/
theorem deformedCR3_bFieldTransform_not_isGeneralizedSasakian
    (B : SmoothTwoForm 𝓘(ℝ, ℝ × ℝ × ℝ)
      (WithMetric (deformedCR3.toRiemannianMetric isStrictlyPseudoconvexForm_deformedCR3)))
    (hB : B.IsClosed) :
    ¬ ((ofAlmostContactMetric
        (deformedCR3.toAlmostContactMetric isStrictlyPseudoconvexForm_deformedCR3)
        ).bFieldTransform B).IsGeneralizedSasakian :=
  fun hGS ↦ deformedCR3_bFieldTransform_not_isNormal B hB
    ((GeneralizedAlmostContactMetric.isGeneralizedSasakian_def _).mp hGS).1

end DeformedCRCounterexample

section SharpCRRepair

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private theorem mem_cr_subbundle_iff_mem_dOneZero
    (CR : SmoothCRStructure I M) {η : SmoothForm I M ℝ 1}
    (hsp : IsStrictlyPseudoconvexForm η CR.toAlmostCRStructure)
    (x : WithMetric (CR.toRiemannianMetric hsp))
    (z : ℂ ⊗[ℝ] E) :
    (z : ℂ ⊗[ℝ] TangentSpace I x.ofWithMetric) ∈ CR.subbundle x.ofWithMetric ↔
      (z : ℂ ⊗[ℝ] TangentSpace I x) ∈
        (toSmoothAlmostContact (CR.toAlmostContactMetric hsp)).dOneZero x := by
  let S := CR.toAlmostContactMetric hsp
  constructor
  · intro hz
    obtain ⟨u, hz_eq⟩ := (CR.mem_subbundle_iff (x := x.ofWithMetric)
      (z := (z : ℂ ⊗[ℝ] TangentSpace I x.ofWithMetric))).mp hz
    let u' : TangentSpace I x := (u.1 : E)
    refine (SmoothAlmostContactStructure.mem_dOneZero_iff_exists
      (toSmoothAlmostContact S) x (z : ℂ ⊗[ℝ] TangentSpace I x)).mpr ⟨u', ?_, ?_⟩
    · have hη := CR.toAlmostContactMetric_η_apply hsp x u'
      rw [WithMetric.mfderiv_ofWithMetric_apply] at hη
      rw [toSmoothAlmostContact_η]
      exact hη.trans (hsp.toIsPseudohermitianForm.apply_coe_eq_zero u)
    · have hφ := CR.toAlmostContactMetric_φ_apply hsp x u'
      rw [WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply] at hφ
      change (S.φ x u' : E) =
        ((CR.toAlmostCRStructure.toAlmostContact hsp.toIsPseudohermitianForm
          hsp.isContactForm x.ofWithMetric).φ u.1 : E) at hφ
      have hproj : CR.kerProj hsp.toIsPseudohermitianForm hsp.isContactForm x.ofWithMetric u.1 =
          u := by
        ext1
        rw [CR.coe_kerProj_apply, hsp.toIsPseudohermitianForm.apply_coe_eq_zero u,
          zero_smul, sub_zero]
      have hφ' : ((toSmoothAlmostContact S).φ x u' : E) = ((CR.J x.ofWithMetric u).1 : E) := by
        rw [toSmoothAlmostContact_φ]
        exact hφ.trans (by rw [AlmostCRStructure.toAlmostContact_φ_apply, hproj])
      let uE : E := u.1
      let jE : E := (CR.J x.ofWithMetric u).1
      have hz_eqE : z = (1 : ℂ) ⊗ₜ[ℝ] uE - Complex.I ⊗ₜ[ℝ] jE := hz_eq
      exact hz_eqE.trans (congrArg (fun v : E ↦ (1 : ℂ) ⊗ₜ[ℝ] uE - Complex.I ⊗ₜ[ℝ] v) hφ'.symm)
  · intro hz
    obtain ⟨X, hX, hz_eq⟩ := (SmoothAlmostContactStructure.mem_dOneZero_iff_exists
      (toSmoothAlmostContact S) x (z : ℂ ⊗[ℝ] TangentSpace I x)).mp hz
    rw [toSmoothAlmostContact_η] at hX
    let X' : TangentSpace I x.ofWithMetric := (X : E)
    have hXker : η.1 x.ofWithMetric ![X'] = 0 := by
      have hη := CR.toAlmostContactMetric_η_apply hsp x X
      rw [WithMetric.mfderiv_ofWithMetric_apply] at hη
      exact hη.symm.trans hX
    have hmem : X' ∈ CR.realSubbundle x.ofWithMetric := by
      rw [hsp.toIsPseudohermitianForm.realSubbundle_eq, SmoothForm.mem_kerDistribution]
      exact hXker
    refine (CR.mem_subbundle_iff (x := x.ofWithMetric)
      (z := (z : ℂ ⊗[ℝ] TangentSpace I x.ofWithMetric))).mpr ⟨⟨X', hmem⟩, ?_⟩
    have hφ := CR.toAlmostContactMetric_φ_apply hsp x X
    rw [WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply] at hφ
    change (S.φ x X : E) =
      ((CR.toAlmostCRStructure.toAlmostContact hsp.toIsPseudohermitianForm
        hsp.isContactForm x.ofWithMetric).φ X' : E) at hφ
    have hproj : CR.kerProj hsp.toIsPseudohermitianForm hsp.isContactForm x.ofWithMetric X' =
        ⟨X', hmem⟩ := by
      ext1
      rw [CR.coe_kerProj_apply, hXker, zero_smul, sub_zero]
    have hφ' : ((toSmoothAlmostContact S).φ x X : E) =
        ((CR.J x.ofWithMetric ⟨X', hmem⟩).1 : E) := by
      rw [toSmoothAlmostContact_φ]
      exact hφ.trans (by rw [AlmostCRStructure.toAlmostContact_φ_apply, hproj])
    let XE : E := X
    let φE : E := (toSmoothAlmostContact S).φ x X
    have hz_eqE : z = (1 : ℂ) ⊗ₜ[ℝ] XE - Complex.I ⊗ₜ[ℝ] φE := hz_eq
    exact hz_eqE.trans (congrArg (fun v : E ↦ (1 : ℂ) ⊗ₜ[ℝ] XE - Complex.I ⊗ₜ[ℝ] v) hφ')

private theorem contMDiff_comp_toWithMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {V : Π x : WithMetric g, TangentSpace I x} (hV : ContMDiff I I.tangent ∞ (T% V)) :
    ContMDiff I I.tangent ∞
      (fun y : M ↦ TotalSpace.mk' E (E := TangentSpace I) y (V (WithMetric.toWithMetric g y))) := by
  have hinv : ∀ y : M, (mfderiv I I (WithMetric.toWithMetric g) y).IsInvertible := fun y ↦ by
    rw [WithMetric.mfderiv_toWithMetric]
    exact ⟨ContinuousLinearEquiv.refl ℝ (TangentSpace I y), rfl⟩
  refine (hV.mpullback_vectorField (WithMetric.contMDiff_toWithMetric (g := g)) hinv le_rfl).congr
    fun y ↦ ?_
  exact TotalSpace.ext rfl (heq_of_eq (mpullback_toWithMetric_apply g V y).symm)

/-- For any strictly pseudoconvex smooth CR manifold `(M, CR, η)`, the `(1,0)` contact subbundle
`D^{(1,0)}` of its Tanaka--Webster structure on `WithMetric (CR.toRiemannianMetric hsp)` is
involutive. -/
theorem cr_tanakaWebster_involutive_dOneZero [T2Space M]
    (CR : SmoothCRStructure I M) {η : SmoothForm I M ℝ 1}
    (hsp : IsStrictlyPseudoconvexForm η CR.toAlmostCRStructure) :
    IsInvolutiveComplexDistribution I
      (toSmoothAlmostContact (CR.toAlmostContactMetric hsp)).dOneZero := by
  let g := CR.toRiemannianMetric hsp
  let S := CR.toAlmostContactMetric hsp
  refine isInvolutiveComplexDistribution_dOneZero_of_bracket_mem S
    fun X Y hX hY hXker hYker p ↦ ?_
  let φX : Π x : WithMetric g, TangentSpace I x := fun x ↦ S.φ x (X x)
  let φY : Π x : WithMetric g, TangentSpace I x := fun x ↦ S.φ x (Y x)
  have hφX : ContMDiff I I.tangent ∞ (T% φX) := S.contMDiff_φ_apply hX
  have hφY : ContMDiff I I.tangent ∞ (T% φY) := S.contMDiff_φ_apply hY
  let X' : Π y : M, TangentSpace I y := fun y ↦ (X (WithMetric.toWithMetric g y) : TangentSpace I y)
  let Y' : Π y : M, TangentSpace I y := fun y ↦ (Y (WithMetric.toWithMetric g y) : TangentSpace I y)
  let φX' : Π y : M, TangentSpace I y :=
    fun y ↦ (φX (WithMetric.toWithMetric g y) : TangentSpace I y)
  let φY' : Π y : M, TangentSpace I y :=
    fun y ↦ (φY (WithMetric.toWithMetric g y) : TangentSpace I y)
  have hX' : ContMDiff I I.tangent ∞ (T% X') := contMDiff_comp_toWithMetric g hX
  have hY' : ContMDiff I I.tangent ∞ (T% Y') := contMDiff_comp_toWithMetric g hY
  have hφX' : ContMDiff I I.tangent ∞ (T% φX') := contMDiff_comp_toWithMetric g hφX
  have hφY' : ContMDiff I I.tangent ∞ (T% φY') := contMDiff_comp_toWithMetric g hφY
  let ZX : Π x : WithMetric g, ℂ ⊗[ℝ] TangentSpace I x :=
    fun x ↦ (1 : ℂ) ⊗ₜ[ℝ] X x - Complex.I ⊗ₜ[ℝ] φX x
  let ZY : Π x : WithMetric g, ℂ ⊗[ℝ] TangentSpace I x :=
    fun x ↦ (1 : ℂ) ⊗ₜ[ℝ] Y x - Complex.I ⊗ₜ[ℝ] φY x
  let ZX' : Π y : M, ℂ ⊗[ℝ] TangentSpace I y :=
    fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] X' y - Complex.I ⊗ₜ[ℝ] φX' y
  let ZY' : Π y : M, ℂ ⊗[ℝ] TangentSpace I y :=
    fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] Y' y - Complex.I ⊗ₜ[ℝ] φY' y
  have hZX'_mem : ∀ y : M, ZX' y ∈ CR.subbundle y := fun y ↦ by
    have hmem : ZX (WithMetric.toWithMetric g y) ∈ (toSmoothAlmostContact S).dOneZero
        (WithMetric.toWithMetric g y) :=
      (SmoothAlmostContactStructure.mem_dOneZero_iff_exists _ _ _).mpr
        ⟨X (WithMetric.toWithMetric g y),
          by simpa [toSmoothAlmostContact_η] using hXker (WithMetric.toWithMetric g y),
          by simp [ZX, φX, toSmoothAlmostContact_φ]⟩
    have heq := mem_cr_subbundle_iff_mem_dOneZero CR hsp (WithMetric.toWithMetric g y) (ZX' y)
    rw [WithMetric.ofWithMetric_toWithMetric] at heq
    exact heq.mpr hmem
  have hZY'_mem : ∀ y : M, ZY' y ∈ CR.subbundle y := fun y ↦ by
    have hmem : ZY (WithMetric.toWithMetric g y) ∈ (toSmoothAlmostContact S).dOneZero
        (WithMetric.toWithMetric g y) :=
      (SmoothAlmostContactStructure.mem_dOneZero_iff_exists _ _ _).mpr
        ⟨Y (WithMetric.toWithMetric g y),
          by simpa [toSmoothAlmostContact_η] using hYker (WithMetric.toWithMetric g y),
          by simp [ZY, φY, toSmoothAlmostContact_φ]⟩
    have heq := mem_cr_subbundle_iff_mem_dOneZero CR hsp (WithMetric.toWithMetric g y) (ZY' y)
    rw [WithMetric.ofWithMetric_toWithMetric] at heq
    exact heq.mpr hmem
  have hinv' := (isInvolutiveComplexDistribution_iff.mp CR.involutive) isOpen_univ
    (Z := ZX') (W := ZY')
    ((hX'.mdifferentiable (by simp)).mdifferentiableOn.congr fun y _ ↦
      congrArg (TotalSpace.mk' E y) (by simp [ZX', TauCeti.realPart_tmul]))
    ((hφX'.neg_section.mdifferentiable (by simp)).mdifferentiableOn.congr fun y _ ↦
      congrArg (TotalSpace.mk' E y) (by simp [ZX', TauCeti.imaginaryPart_tmul]))
    ((hY'.mdifferentiable (by simp)).mdifferentiableOn.congr fun y _ ↦
      congrArg (TotalSpace.mk' E y) (by simp [ZY', TauCeti.realPart_tmul]))
    ((hφY'.neg_section.mdifferentiable (by simp)).mdifferentiableOn.congr fun y _ ↦
      congrArg (TotalSpace.mk' E y) (by simp [ZY', TauCeti.imaginaryPart_tmul]))
    (fun y _ ↦ hZX'_mem y) (fun y _ ↦ hZY'_mem y) p.ofWithMetric (Set.mem_univ _)
  have hbr_eq : complexMlieBracket I ZX ZY p =
      (complexMlieBracket I ZX' ZY' p.ofWithMetric : ℂ ⊗[ℝ] E) := by
    have h1 : (fun x ↦ TauCeti.realPart _ (ZX x)) = X :=
      funext fun x ↦ by simp [ZX, TauCeti.realPart_tmul]
    have h2 : (fun x ↦ TauCeti.realPart _ (ZY x)) = Y :=
      funext fun x ↦ by simp [ZY, TauCeti.realPart_tmul]
    have h3 : (fun x ↦ TauCeti.imaginaryPart _ (ZX x)) = -φX :=
      funext fun x ↦ by simp [ZX, TauCeti.imaginaryPart_tmul]
    have h4 : (fun x ↦ TauCeti.imaginaryPart _ (ZY x)) = -φY :=
      funext fun x ↦ by simp [ZY, TauCeti.imaginaryPart_tmul]
    have h1' : (fun y ↦ TauCeti.realPart _ (ZX' y)) = X' :=
      funext fun y ↦ by simp [ZX', TauCeti.realPart_tmul]
    have h2' : (fun y ↦ TauCeti.realPart _ (ZY' y)) = Y' :=
      funext fun y ↦ by simp [ZY', TauCeti.realPart_tmul]
    have h3' : (fun y ↦ TauCeti.imaginaryPart _ (ZX' y)) = -φX' :=
      funext fun y ↦ by simp [ZX', TauCeti.imaginaryPart_tmul]
    have h4' : (fun y ↦ TauCeti.imaginaryPart _ (ZY' y)) = -φY' :=
      funext fun y ↦ by simp [ZY', TauCeti.imaginaryPart_tmul]
    apply TauCeti.complexification_ext
    · have hL : TauCeti.realPart (TangentSpace I p) (complexMlieBracket I ZX ZY p) =
          mlieBracket I X Y p - mlieBracket I φX φY p := by
        rw [realPart_complexMlieBracket, h1, h2, h3, h4,
          VectorField.mlieBracket_neg_left, VectorField.mlieBracket_neg_right, neg_neg]
      have hR : TauCeti.realPart (TangentSpace I p.ofWithMetric)
            (complexMlieBracket I ZX' ZY' p.ofWithMetric) =
          mlieBracket I X' Y' p.ofWithMetric - mlieBracket I φX' φY' p.ofWithMetric := by
        rw [realPart_complexMlieBracket, h1', h2', h3', h4',
          VectorField.mlieBracket_neg_left, VectorField.mlieBracket_neg_right, neg_neg]
      exact hL.trans ((congrArg₂ (fun a b : E ↦ a - b) (mlieBracket_withMetric g hX hY p)
        (mlieBracket_withMetric g hφX hφY p)).trans hR.symm)
    · have hL : TauCeti.imaginaryPart (TangentSpace I p) (complexMlieBracket I ZX ZY p) =
          -mlieBracket I X φY p + -mlieBracket I φX Y p := by
        rw [imaginaryPart_complexMlieBracket, h1, h2, h3, h4,
          VectorField.mlieBracket_neg_right, VectorField.mlieBracket_neg_left]
      have hR : TauCeti.imaginaryPart (TangentSpace I p.ofWithMetric)
            (complexMlieBracket I ZX' ZY' p.ofWithMetric) =
          -mlieBracket I X' φY' p.ofWithMetric + -mlieBracket I φX' Y' p.ofWithMetric := by
        rw [imaginaryPart_complexMlieBracket, h1', h2', h3', h4',
          VectorField.mlieBracket_neg_right, VectorField.mlieBracket_neg_left]
      exact hL.trans ((congrArg₂ (fun a b : E ↦ -a + -b) (mlieBracket_withMetric g hX hφY p)
        (mlieBracket_withMetric g hφX hY p)).trans hR.symm)
  change (complexMlieBracket I ZX ZY p : ℂ ⊗[ℝ] E) ∈ (toSmoothAlmostContact S).dOneZero p
  rw [hbr_eq]
  exact (mem_cr_subbundle_iff_mem_dOneZero CR hsp p
    (complexMlieBracket I ZX' ZY' p.ofWithMetric)).mp hinv'

/-- **Sharp Repair of Section 5 (Sasakian characterization)**: for every strictly pseudoconvex
smooth CR manifold `(M, CR, η)`, involutivity of `CR.subbundle = D^{(1,0)}` holds automatically,
so its Tanaka--Webster contact metric structure `S` is Sasakian if and only if it is k-contact. -/
theorem cr_tanakaWebster_isSasakian_iff_isKContact [T2Space M]
    (CR : SmoothCRStructure I M) {η : SmoothForm I M ℝ 1}
    (hsp : IsStrictlyPseudoconvexForm η CR.toAlmostCRStructure) :
    (CR.toAlmostContactMetric hsp).IsSasakian ↔ (CR.toAlmostContactMetric hsp).IsKContact := by
  have hcm := CR.isContactMetric_toAlmostContactMetric hsp
  rw [isSasakian_iff_isKContact_and_involutive_dOneZero hcm]
  exact and_iff_left (cr_tanakaWebster_involutive_dOneZero CR hsp)

/-- **Sharp Repair of Main Theorem 2 (Section 5)**: on a nonempty Hausdorff manifold of dimension
`≥ 3`, a strictly pseudoconvex smooth CR manifold `(M, CR, η)` induces a generalized Sasakian
structure via `ofAlmostContactMetric (CR.toAlmostContactMetric hsp)` **if and only if** its
Tanaka--Webster contact metric structure is k-contact (equivalently, Sasakian). -/
theorem cr_tanakaWebster_isGeneralizedSasakian_iff_isKContact [T2Space M] [Nonempty M]
    (hdim : 3 ≤ Module.finrank ℝ E)
    (CR : SmoothCRStructure I M) {η : SmoothForm I M ℝ 1}
    (hsp : IsStrictlyPseudoconvexForm η CR.toAlmostCRStructure) :
    (ofAlmostContactMetric (CR.toAlmostContactMetric hsp)).IsGeneralizedSasakian ↔
      (CR.toAlmostContactMetric hsp).IsKContact := by
  have : Nonempty (WithMetric (CR.toRiemannianMetric hsp)) :=
    ⟨WithMetric.toWithMetric _ (Classical.arbitrary M)⟩
  have hcm := CR.isContactMetric_toAlmostContactMetric hsp
  constructor
  · intro hGS
    have hSas : (CR.toAlmostContactMetric hsp).IsSasakian :=
      (isSasakian_iff_isNormal_ofAlmostContactMetric hcm).mpr
        ((GeneralizedAlmostContactMetric.isGeneralizedSasakian_def _).mp hGS).1
    exact hSas.isKContact
  · intro hK
    have hSas : (CR.toAlmostContactMetric hsp).IsSasakian :=
      (cr_tanakaWebster_isSasakian_iff_isKContact CR hsp).mpr hK
    exact isGeneralizedSasakian_of_isSasakian hdim hSas

end SharpCRRepair

end Papers.arxiv_2408_13835
