module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Katrin Leschke, Yuta Ogata,
   "Discrete constant mean curvature cylinders and isothermic tori", arXiv:2401.06570 (v1),
   https://arxiv.org/abs/2401.06570v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Quaternion
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2401_06570.Basic
public import Papers.arxiv_2401_06570.IsothermicAndDarboux
public import Papers.arxiv_2401_06570.PolarisedCurves
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Monodromy Reduction and Bianchi Permutability for Discrete Isothermic Surfaces

Formalization of the reduction of discrete isothermic surfaces and their Darboux transformations
to discrete polarised curves, Bianchi permutability for discrete polarised curves, and the
monodromy reduction theorem from Joseph Cho, Katrin Leschke, and Yuta Ogata, *Discrete constant
mean curvature cylinders and isothermic tori* (`arXiv:2401.06570v1`,
`CLO_discTori.tex`, Section 3).

## Main declarations

- `mCurvatureLine`, `nCurvatureLine`, `mCurvatureLine_isPolarisedCurve`,
  `nCurvatureLine_isPolarisedCurve`: discrete `m`- and `n`-curvature lines of a discrete surface
  and their induced polarised-curve structures on a discrete isothermic surface.
- `neighbouring_mCurvatureLines_darbouxPair`, `neighbouring_nCurvatureLines_darbouxPair`,
  `isPolarisedCurve_scale`, `isCurveDarbouxPair_scale`, `isDarbouxTransform_scale`,
  `corresponding_mCurvatureLines_darbouxPair`, `corresponding_nCurvatureLines_darbouxPair`:
  Darboux-pair relations between neighbouring curvature lines of a discrete isothermic surface
  and corresponding curvature lines of a Darboux pair, together with global scaling freedom.
- `bianchiPoint`, `bianchiPoint_crossRatio`, `bianchiPoint_eq_iff`, `bianchiPoint_symm`,
  `edgeMatR_quad_flat`, `bianchi_permutability_curves`: explicit algebraic Bianchi fourth
  vertex, single-quadrilateral flatness of `edgeMatR`, and Bianchi permutability for discrete
  polarised curves.
- `monodromy_reduction_m`, `monodromy_reduction_n`, `monodromy_reduction_torus`,
  `monodromy_reduction_of_resonance_m`, `monodromy_reduction_of_resonance_n`,
  `monodromy_reduction_of_resonance_torus`: reduction of periodicity of a Darboux transform to a
  single curvature line, its two-directional torus form, and resonance
  point corollaries.

## Source correspondence

- `CLO_discTori.tex` (`arXiv:2401.06570v1`):
  - Section 3.1 (lines 716–757): discrete curvature lines, neighbouring Darboux-pair propositions,
    , corresponding curvature-line Darboux-pair proposition, and Bianchi
    permutability .
  - Section 3.2 (lines 759–808): monodromy reduction  and torus closure
    reduction.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_06570

open scoped Quaternion

/-! ### 1. Discrete curvature lines and Darboux-pair reductions -/

section CurvatureLines

/-- Discrete `m`-curvature line `m ↦ f (m, n₀)` of a discrete surface `f : ℤ × ℤ → ℍ` at fixed
index `n₀`. -/
def mCurvatureLine (f : ℤ × ℤ → ℍ) (n₀ : ℤ) : ℤ → ℍ := fun m ↦ f (m, n₀)

/-- Unfolding identity for `mCurvatureLine`. -/
theorem mCurvatureLine_def (f : ℤ × ℤ → ℍ) (n₀ : ℤ) :
    mCurvatureLine f n₀ = fun m ↦ f (m, n₀) := by
  rfl

/-- Evaluation of a discrete `m`-curvature line at index `m`. -/
@[simp, grind =]
theorem mCurvatureLine_apply (f : ℤ × ℤ → ℍ) (n₀ m : ℤ) :
    mCurvatureLine f n₀ m = f (m, n₀) := by
  rfl

/-- Discrete `n`-curvature line `n ↦ f (m₀, n)` of a discrete surface `f : ℤ × ℤ → ℍ` at fixed
index `m₀`. -/
def nCurvatureLine (f : ℤ × ℤ → ℍ) (m₀ : ℤ) : ℤ → ℍ := fun n ↦ f (m₀, n)

/-- Unfolding identity for `nCurvatureLine`. -/
theorem nCurvatureLine_def (f : ℤ × ℤ → ℍ) (m₀ : ℤ) :
    nCurvatureLine f m₀ = fun n ↦ f (m₀, n) := by
  rfl

/-- Evaluation of a discrete `n`-curvature line at index `n`. -/
@[simp, grind =]
theorem nCurvatureLine_apply (f : ℤ × ℤ → ℍ) (m₀ n : ℤ) :
    nCurvatureLine f m₀ n = f (m₀, n) := by
  rfl

/-- Every discrete `m`-curvature line of a discrete isothermic surface is a discrete polarised
curve with edge polarisation `1 / μh`. -/
theorem mCurvatureLine_isPolarisedCurve {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hf : IsDiscreteIsothermic f μh μv) (n₀ : ℤ) :
    IsPolarisedCurve (mCurvatureLine f n₀) μh :=
  (isPolarisedCurve_iff _ _).2 ⟨hf.muH_ne_zero, fun m ↦ hf.horiz_ne m n₀⟩

/-- Every discrete `n`-curvature line of a discrete isothermic surface is a discrete polarised
curve with edge polarisation `1 / μv`. -/
theorem nCurvatureLine_isPolarisedCurve {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hf : IsDiscreteIsothermic f μh μv) (m₀ : ℤ) :
    IsPolarisedCurve (nCurvatureLine f m₀) μv :=
  (isPolarisedCurve_iff _ _).2 ⟨hf.muV_ne_zero, fun n ↦ hf.vert_ne m₀ n⟩

/-- The target curve of a Darboux pair over a polarised curve is again a polarised curve with the
same edge polarisation. -/
theorem isPolarisedCurve_of_isCurveDarbouxPair {f fhat : ℤ → ℍ} {μ : ℤ → ℝ} {ν : ℝ}
    (hf : IsPolarisedCurve f μ) (hd : IsCurveDarbouxPair f fhat μ ν) :
    IsPolarisedCurve fhat μ :=
  (isPolarisedCurve_iff _ _).2
    ⟨((isPolarisedCurve_iff _ _).1 hf).1, ((isCurveDarbouxPair_iff _ _ _ _).1 hd).2.1⟩

/-- Any two neighbouring `m`-curvature lines of a discrete isothermic surface form a Darboux pair
of discrete polarised curves with spectral parameter `μv n₀`. -/
theorem neighbouring_mCurvatureLines_darbouxPair {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hf : IsDiscreteIsothermic f μh μv) (n₀ : ℤ) :
    IsCurveDarbouxPair (mCurvatureLine f n₀) (mCurvatureLine f (n₀ + 1)) μh (μv n₀) := by
  refine (isCurveDarbouxPair_iff _ _ _ _).2
    ⟨fun m ↦ hf.vert_ne m n₀, fun m ↦ hf.horiz_ne m (n₀ + 1), fun m ↦ ?_⟩
  simpa only [mCurvatureLine_apply] using hf.crossRatio_eq m n₀

/-- Any two neighbouring `n`-curvature lines of a discrete isothermic surface form a Darboux pair
of discrete polarised curves with spectral parameter `μh m₀`. -/
theorem neighbouring_nCurvatureLines_darbouxPair {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hf : IsDiscreteIsothermic f μh μv) (m₀ : ℤ) :
    IsCurveDarbouxPair (nCurvatureLine f m₀) (nCurvatureLine f (m₀ + 1)) μv (μh m₀) := by
  refine (isCurveDarbouxPair_iff _ _ _ _).2
    ⟨fun n ↦ hf.horiz_ne m₀ n, fun n ↦ hf.vert_ne (m₀ + 1) n, fun n ↦ ?_⟩
  have hsw := quatCrossRatio_swap_bd (hf.crossRatio_eq m₀ n)
  simpa only [nCurvatureLine_apply, ← Quaternion.coe_inv, inv_div] using hsw

/-- Globally scaling the polarisation parameter `μ` by a nonzero real constant preserves
`IsPolarisedCurve`. -/
theorem isPolarisedCurve_scale {f : ℤ → ℍ} {μ : ℤ → ℝ}
    (hf : IsPolarisedCurve f μ) {c : ℝ} (hc : c ≠ 0) :
    IsPolarisedCurve f (fun m ↦ c * μ m) := by
  obtain ⟨hμ, hfne⟩ := (isPolarisedCurve_iff _ _).1 hf
  exact (isPolarisedCurve_iff _ _).2 ⟨fun m ↦ mul_ne_zero hc (hμ m), hfne⟩

/-- Globally scaling the polarisation `μ` and spectral parameter `ν` by the same nonzero real
constant preserves `IsCurveDarbouxPair`. -/
theorem isCurveDarbouxPair_scale {f fhat : ℤ → ℍ} {μ : ℤ → ℝ} {ν : ℝ}
    (hd : IsCurveDarbouxPair f fhat μ ν) {c : ℝ} (hc : c ≠ 0) :
    IsCurveDarbouxPair f fhat (fun m ↦ c * μ m) (c * ν) := by
  obtain ⟨hne, hhat, hcr⟩ := (isCurveDarbouxPair_iff _ _ _ _).1 hd
  refine (isCurveDarbouxPair_iff _ _ _ _).2 ⟨hne, hhat, fun m ↦ ?_⟩
  rw [mul_div_mul_left _ _ hc]
  exact hcr m

/-- Globally scaling the factorising functions `(μh, μv)` and spectral parameter `ν` by the same
nonzero real constant preserves `IsDarbouxTransform`. -/
theorem isDarbouxTransform_scale {f fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {ν : ℝ}
    (hd : IsDarbouxTransform f fhat μh μv ν) {c : ℝ} (hc : c ≠ 0) :
    IsDarbouxTransform f fhat (fun m ↦ c * μh m) (fun n ↦ c * μv n) (c * ν) := by
  refine (isDarbouxTransform_iff _ _ _ _ _).2
    ⟨hd.ne_self, hd.hat_horiz_ne, hd.hat_vert_ne, fun m n ↦ ?_, fun m n ↦ ?_⟩
  · rw [mul_div_mul_left _ _ hc]
    exact hd.horiz_crossRatio m n
  · rw [mul_div_mul_left _ _ hc]
    exact hd.vert_crossRatio m n

/-- Corresponding discrete `m`-curvature lines of a Darboux pair of discrete isothermic surfaces
form a Darboux pair of discrete polarised curves. -/
theorem corresponding_mCurvatureLines_darbouxPair {f fhat : ℤ × ℤ → ℍ}
    {μh μv : ℤ → ℝ} {ν : ℝ} (hd : IsDarbouxTransform f fhat μh μv ν) (n₀ : ℤ) :
    IsCurveDarbouxPair (mCurvatureLine f n₀) (mCurvatureLine fhat n₀) μh ν := by
  refine (isCurveDarbouxPair_iff _ _ _ _).2
    ⟨fun m ↦ hd.ne_self m n₀, fun m ↦ hd.hat_horiz_ne m n₀, fun m ↦ ?_⟩
  simpa only [mCurvatureLine_apply] using hd.horiz_crossRatio m n₀

/-- Corresponding discrete `n`-curvature lines of a Darboux pair of discrete isothermic surfaces
form a Darboux pair of discrete polarised curves. -/
theorem corresponding_nCurvatureLines_darbouxPair {f fhat : ℤ × ℤ → ℍ}
    {μh μv : ℤ → ℝ} {ν : ℝ} (hd : IsDarbouxTransform f fhat μh μv ν) (m₀ : ℤ) :
    IsCurveDarbouxPair (nCurvatureLine f m₀) (nCurvatureLine fhat m₀) μv ν := by
  refine (isCurveDarbouxPair_iff _ _ _ _).2
    ⟨fun n ↦ hd.ne_self m₀ n, fun n ↦ hd.hat_vert_ne m₀ n, fun n ↦ ?_⟩
  simpa only [nCurvatureLine_apply] using hd.vert_crossRatio m₀ n

end CurvatureLines

/-! ### 2. Algebraic Bianchi fourth vertex -/

section BianchiPoint

/-- The algebraic fourth vertex `f₁₂` solving `cr(f, f₁, f₁₂, f₂) = ν₂ / ν₁` in `ℍ`. -/
noncomputable def bianchiPoint (f f₁ f₂ : ℍ) (ν₁ ν₂ : ℝ) : ℍ :=
  let u : ℍ := (f - f₁)⁻¹ * ((ν₂ / ν₁ : ℝ) : ℍ) * (f₂ - f)
  (f₂ + f₁ * u) * (1 + u)⁻¹

/-- Unfolding identity for `bianchiPoint`. -/
theorem bianchiPoint_def (f f₁ f₂ : ℍ) (ν₁ ν₂ : ℝ) :
    bianchiPoint f f₁ f₂ ν₁ ν₂ =
      let u : ℍ := (f - f₁)⁻¹ * ((ν₂ / ν₁ : ℝ) : ℍ) * (f₂ - f)
      (f₂ + f₁ * u) * (1 + u)⁻¹ := by
  rfl

private theorem bianchiPoint_denom_ne_zero {f f₁ f₂ : ℍ} {ν₁ ν₂ : ℝ}
    (hf₁ : f ≠ f₁) (hν₁ : ν₁ ≠ 0)
    (hdeg : (ν₁ : ℍ) * (f - f₁) + (ν₂ : ℍ) * (f₂ - f) ≠ 0) :
    1 + (f - f₁)⁻¹ * ((ν₂ / ν₁ : ℝ) : ℍ) * (f₂ - f) ≠ 0 := by
  intro hu0
  apply hdeg
  have hmul : (ν₁ : ℍ) * (f - f₁) *
      (1 + (f - f₁)⁻¹ * ((ν₂ / ν₁ : ℝ) : ℍ) * (f₂ - f)) = 0 := by
    rw [hu0, mul_zero]
  have hcoe : (ν₁ : ℍ) * ((ν₂ / ν₁ : ℝ) : ℍ) = (ν₂ : ℍ) := by
    rw [← Quaternion.coe_mul, mul_div_cancel₀ _ hν₁]
  have hlhs : (ν₁ : ℍ) * (f - f₁) *
      (1 + (f - f₁)⁻¹ * ((ν₂ / ν₁ : ℝ) : ℍ) * (f₂ - f)) =
      (ν₁ : ℍ) * (f - f₁) + (ν₂ : ℍ) * (f₂ - f) := by
    rw [mul_add, mul_one]
    congr 1
    calc
      (ν₁ : ℍ) * (f - f₁) * ((f - f₁)⁻¹ * ((ν₂ / ν₁ : ℝ) : ℍ) * (f₂ - f))
        = (ν₁ : ℍ) * (((f - f₁) * (f - f₁)⁻¹) * ((ν₂ / ν₁ : ℝ) : ℍ)) * (f₂ - f) := by
          simp only [mul_assoc]
      _ = ((ν₁ : ℍ) * ((ν₂ / ν₁ : ℝ) : ℍ)) * (f₂ - f) := by
          rw [mul_inv_cancel₀ (sub_ne_zero.mpr hf₁), one_mul]
      _ = (ν₂ : ℍ) * (f₂ - f) := by rw [hcoe]
  exact hlhs.symm.trans hmul

/-- Difference `bianchiPoint f f₁ f₂ ν₁ ν₂ - f₁` in factored form. -/
theorem bianchiPoint_sub_left {f f₁ f₂ : ℍ} {ν₁ ν₂ : ℝ}
    (hf₁ : f ≠ f₁) (hν₁ : ν₁ ≠ 0)
    (hdeg : (ν₁ : ℍ) * (f - f₁) + (ν₂ : ℍ) * (f₂ - f) ≠ 0) :
    bianchiPoint f f₁ f₂ ν₁ ν₂ - f₁ =
      (f₂ - f₁) * (1 + (f - f₁)⁻¹ * ((ν₂ / ν₁ : ℝ) : ℍ) * (f₂ - f))⁻¹ := by
  set u : ℍ := (f - f₁)⁻¹ * ((ν₂ / ν₁ : ℝ) : ℍ) * (f₂ - f)
  have hu1 : 1 + u ≠ 0 := bianchiPoint_denom_ne_zero hf₁ hν₁ hdeg
  rw [bianchiPoint_def]
  calc
    (f₂ + f₁ * u) * (1 + u)⁻¹ - f₁
      = (f₂ + f₁ * u) * (1 + u)⁻¹ - (f₁ * (1 + u)) * (1 + u)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hu1, mul_one]
    _ = ((f₂ + f₁ * u) - (f₁ + f₁ * u)) * (1 + u)⁻¹ := by
          rw [← sub_mul, mul_add, mul_one]
    _ = (f₂ - f₁) * (1 + u)⁻¹ := by congr 1; abel

/-- Difference `bianchiPoint f f₁ f₂ ν₁ ν₂ - f₂` in factored form. -/
theorem bianchiPoint_sub_right {f f₁ f₂ : ℍ} {ν₁ ν₂ : ℝ}
    (hf₁ : f ≠ f₁) (hν₁ : ν₁ ≠ 0)
    (hdeg : (ν₁ : ℍ) * (f - f₁) + (ν₂ : ℍ) * (f₂ - f) ≠ 0) :
    bianchiPoint f f₁ f₂ ν₁ ν₂ - f₂ =
      (f₁ - f₂) * ((f - f₁)⁻¹ * ((ν₂ / ν₁ : ℝ) : ℍ) * (f₂ - f)) *
        (1 + (f - f₁)⁻¹ * ((ν₂ / ν₁ : ℝ) : ℍ) * (f₂ - f))⁻¹ := by
  set u : ℍ := (f - f₁)⁻¹ * ((ν₂ / ν₁ : ℝ) : ℍ) * (f₂ - f)
  have hu1 : 1 + u ≠ 0 := bianchiPoint_denom_ne_zero hf₁ hν₁ hdeg
  rw [bianchiPoint_def]
  calc
    (f₂ + f₁ * u) * (1 + u)⁻¹ - f₂
      = (f₂ + f₁ * u) * (1 + u)⁻¹ - (f₂ * (1 + u)) * (1 + u)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hu1, mul_one]
    _ = ((f₂ + f₁ * u) - (f₂ + f₂ * u)) * (1 + u)⁻¹ := by
          rw [← sub_mul, mul_add, mul_one]
    _ = ((f₁ - f₂) * u) * (1 + u)⁻¹ := by
          congr 1; rw [sub_mul]; abel

/-- The Bianchi fourth vertex is distinct from `f₁` whenever `f₁ ≠ f₂` and the denominator is
nonzero. -/
theorem bianchiPoint_ne_left {f f₁ f₂ : ℍ} {ν₁ ν₂ : ℝ}
    (hf₁ : f ≠ f₁) (hf₁₂ : f₁ ≠ f₂) (hν₁ : ν₁ ≠ 0)
    (hdeg : (ν₁ : ℍ) * (f - f₁) + (ν₂ : ℍ) * (f₂ - f) ≠ 0) :
    bianchiPoint f f₁ f₂ ν₁ ν₂ ≠ f₁ := by
  rw [← sub_ne_zero, bianchiPoint_sub_left hf₁ hν₁ hdeg]
  exact mul_ne_zero (sub_ne_zero.mpr hf₁₂.symm)
    (inv_ne_zero (bianchiPoint_denom_ne_zero hf₁ hν₁ hdeg))

/-- The Bianchi fourth vertex is distinct from `f₂` under non-degeneracy and `ν₂ ≠ 0`. -/
theorem bianchiPoint_ne_right {f f₁ f₂ : ℍ} {ν₁ ν₂ : ℝ}
    (hf₁ : f ≠ f₁) (hf₂ : f ≠ f₂) (hf₁₂ : f₁ ≠ f₂) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0)
    (hdeg : (ν₁ : ℍ) * (f - f₁) + (ν₂ : ℍ) * (f₂ - f) ≠ 0) :
    bianchiPoint f f₁ f₂ ν₁ ν₂ ≠ f₂ := by
  rw [← sub_ne_zero, bianchiPoint_sub_right hf₁ hν₁ hdeg]
  have hr : ((ν₂ / ν₁ : ℝ) : ℍ) ≠ 0 := mt Quaternion.coe_inj.mp (div_ne_zero hν₂ hν₁)
  have hu : (f - f₁)⁻¹ * ((ν₂ / ν₁ : ℝ) : ℍ) * (f₂ - f) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hf₁)) hr)
      (sub_ne_zero.mpr hf₂.symm)
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hf₁₂) hu)
    (inv_ne_zero (bianchiPoint_denom_ne_zero hf₁ hν₁ hdeg))

/-- The Bianchi fourth vertex satisfies `cr(f, f₁, f₁₂, f₂) = ν₂ / ν₁`. -/
theorem bianchiPoint_crossRatio {f f₁ f₂ : ℍ} {ν₁ ν₂ : ℝ}
    (hf₁ : f ≠ f₁) (hf₂ : f ≠ f₂) (hf₁₂ : f₁ ≠ f₂) (hν₁ : ν₁ ≠ 0)
    (hdeg : (ν₁ : ℍ) * (f - f₁) + (ν₂ : ℍ) * (f₂ - f) ≠ 0) :
    quatCrossRatio f f₁ (bianchiPoint f f₁ f₂ ν₁ ν₂) f₂ = ((ν₂ / ν₁ : ℝ) : ℍ) := by
  have hne := bianchiPoint_ne_left hf₁ hf₁₂ hν₁ hdeg
  rw [quatCrossRatio_eq_iff_third hf₁ hne.symm hf₂.symm]
  have hu1 : 1 + (f - f₁)⁻¹ * ((ν₂ / ν₁ : ℝ) : ℍ) * (f₂ - f) ≠ 0 :=
    bianchiPoint_denom_ne_zero hf₁ hν₁ hdeg
  rw [bianchiPoint_def, mul_assoc, inv_mul_cancel₀ hu1, mul_one]

/-- Exact uniqueness characterization of `bianchiPoint f f₁ f₂ ν₁ ν₂` via the cross-ratio
`cr(f, f₁, q, f₂) = ν₂ / ν₁` when `ν₁ ≠ ν₂`. -/
theorem bianchiPoint_eq_iff {f f₁ f₂ : ℍ} {ν₁ ν₂ : ℝ}
    (hf₁ : f ≠ f₁) (hf₂ : f ≠ f₂) (hf₁₂ : f₁ ≠ f₂) (hν₁ : ν₁ ≠ 0) (hν : ν₁ ≠ ν₂)
    (hdeg : (ν₁ : ℍ) * (f - f₁) + (ν₂ : ℍ) * (f₂ - f) ≠ 0) (q : ℍ) :
    q ≠ f₁ ∧ quatCrossRatio f f₁ q f₂ = ((ν₂ / ν₁ : ℝ) : ℍ) ↔
      q = bianchiPoint f f₁ f₂ ν₁ ν₂ := by
  constructor
  · rintro ⟨hq₁, hcr⟩
    have hr1 : ((ν₂ / ν₁ : ℝ) : ℍ) ≠ 1 := fun h1 ↦
      hν ((div_eq_one_iff_eq hν₁).mp
        (Quaternion.coe_inj.mp (h1.trans Quaternion.coe_one.symm))).symm
    exact quatCrossRatio_unique_third hr1 hf₁ hf₂.symm hq₁.symm
      (bianchiPoint_ne_left hf₁ hf₁₂ hν₁ hdeg).symm
      hcr (bianchiPoint_crossRatio hf₁ hf₂ hf₁₂ hν₁ hdeg)
  · rintro rfl
    exact ⟨bianchiPoint_ne_left hf₁ hf₁₂ hν₁ hdeg,
      bianchiPoint_crossRatio hf₁ hf₂ hf₁₂ hν₁ hdeg⟩

/-- Symmetry of the Bianchi fourth vertex under swapping `(f₁, ν₁)` and `(f₂, ν₂)`. -/
theorem bianchiPoint_symm {f f₁ f₂ : ℍ} {ν₁ ν₂ : ℝ}
    (hf₁ : f ≠ f₁) (hf₂ : f ≠ f₂) (hf₁₂ : f₁ ≠ f₂) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν : ν₁ ≠ ν₂)
    (hdeg : (ν₁ : ℍ) * (f - f₁) + (ν₂ : ℍ) * (f₂ - f) ≠ 0) :
    bianchiPoint f f₁ f₂ ν₁ ν₂ = bianchiPoint f f₂ f₁ ν₂ ν₁ := by
  have hdeg' : (ν₂ : ℍ) * (f - f₂) + (ν₁ : ℍ) * (f₁ - f) ≠ 0 := by
    intro h0
    apply hdeg
    have hneg : (ν₁ : ℍ) * (f - f₁) + (ν₂ : ℍ) * (f₂ - f) =
        -((ν₂ : ℍ) * (f - f₂) + (ν₁ : ℍ) * (f₁ - f)) := by
      rw [← neg_sub f₁ f, ← neg_sub f f₂, mul_neg, mul_neg]
      abel
    rw [hneg, h0, neg_zero]
  have hcr : quatCrossRatio f f₂ (bianchiPoint f f₁ f₂ ν₁ ν₂) f₁ = ((ν₁ / ν₂ : ℝ) : ℍ) := by
    have hsw := quatCrossRatio_swap_bd (bianchiPoint_crossRatio hf₁ hf₂ hf₁₂ hν₁ hdeg)
    simpa only [← Quaternion.coe_inv, inv_div] using hsw
  exact (bianchiPoint_eq_iff hf₂ hf₁ hf₁₂.symm hν₂ hν.symm hdeg' _).1
    ⟨bianchiPoint_ne_right hf₁ hf₂ hf₁₂ hν₁ hν₂ hdeg, hcr⟩

end BianchiPoint

/-! ### 3. Single-quadrilateral flatness and Bianchi permutability for polarised curves -/

section BianchiPermutability

private theorem mulVec_ne_zero_mul {A B : Matrix (Fin 2) (Fin 2) ℍ}
    (hA : ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec A v ≠ 0)
    (hB : ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec B v ≠ 0) :
    ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec (A * B) v ≠ 0 := fun v hv ↦ by
  rw [← Matrix.mulVec_mulVec]
  exact hA _ (hB v hv)

private theorem smul_div_eq_coe_mul_inv (lam μ : ℝ) (x : ℍ) :
    (lam / μ : ℝ) • x⁻¹ = (lam : ℍ) * (((μ : ℍ))⁻¹ * x⁻¹) := by
  rw [div_eq_mul_inv, ← mul_assoc, ← Quaternion.coe_inv, ← Quaternion.coe_mul,
    Quaternion.coe_mul_eq_smul]

/-- Single-quadrilateral matrix flatness for `edgeMatR`: whenever `cr(a, b, c, d) = μv / μh`,
the framed edge matrices around `(a, b, c, d)` commute for every spectral parameter `lam`. -/
theorem edgeMatR_quad_flat {a b c d : ℍ} {μh μv : ℝ}
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a)
    (hμh : μh ≠ 0) (hμv : μv ≠ 0)
    (hcr : quatCrossRatio a b c d = ((μv / μh : ℝ) : ℍ)) (lam : ℝ) :
    edgeMatR d c μh lam * edgeMatR a d μv lam =
      edgeMatR b c μv lam * edgeMatR a b μh lam := by
  have hsum : (a - b) + (b - c) + (c - d) + (d - a) = 0 := by abel
  have hrat : ((μh : ℍ))⁻¹ * (μv : ℍ) = ((μv / μh : ℝ) : ℍ) := by
    rw [← Quaternion.coe_inv, ← Quaternion.coe_mul, inv_mul_eq_div]
  have hcr' : (a - b) * (b - c)⁻¹ * (c - d) * (d - a)⁻¹ = ((μh : ℍ))⁻¹ * (μv : ℍ) := by
    rw [hrat, ← quatCrossRatio_def]
    exact hcr
  obtain ⟨h1, h2, h3, _⟩ := divisionRing_isothermic_identities
    (fun u ↦ Quaternion.coe_commutes μh u) (fun u ↦ Quaternion.coe_commutes μv u)
    (mt Quaternion.coe_inj.mp hμh) (mt Quaternion.coe_inj.mp hμv)
    (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hbc)
    (sub_ne_zero.mpr hcd) (sub_ne_zero.mpr hda)
    hsum hcr'
  set ωij := ((μh : ℍ))⁻¹ * (a - b)⁻¹
  set ωjk := ((μv : ℍ))⁻¹ * (b - c)⁻¹
  set ωkl := ((μh : ℍ))⁻¹ * (c - d)⁻¹
  set ωli := ((μv : ℍ))⁻¹ * (d - a)⁻¹
  have hkl : ((μh : ℍ))⁻¹ * (d - c)⁻¹ = -ωkl := by
    rw [← neg_sub c d, inv_neg, mul_neg]
  have hli : ((μv : ℍ))⁻¹ * (a - d)⁻¹ = -ωli := by
    rw [← neg_sub d a, inv_neg, mul_neg]
  have hD : edgeMatD d c μh lam * edgeMatD a d μv lam =
      edgeMatD b c μv lam * edgeMatD a b μh lam := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · change (edgeMatD d c μh lam * edgeMatD a d μv lam) 0 0 =
        (edgeMatD b c μv lam * edgeMatD a b μh lam) 0 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, edgeMatD_00, edgeMatD_01, edgeMatD_10,
        mul_one, smul_div_eq_coe_mul_inv, hli]
      have hl : (d - c) * ((lam : ℍ) * -ωli) = (lam : ℍ) * ((c - d) * ωli) := by
        calc
          (d - c) * ((lam : ℍ) * -ωli)
            = -(c - d) * -((lam : ℍ) * ωli) := by rw [← neg_sub c d, mul_neg]
          _ = (c - d) * ((lam : ℍ) * ωli) := neg_mul_neg _ _
          _ = ((c - d) * (lam : ℍ)) * ωli := by rw [mul_assoc]
          _ = ((lam : ℍ) * (c - d)) * ωli := by rw [Quaternion.coe_commutes]
          _ = (lam : ℍ) * ((c - d) * ωli) := by rw [mul_assoc]
      have hr : (b - c) * ((lam : ℍ) * ωij) = (lam : ℍ) * ((b - c) * ωij) := by
        rw [← mul_assoc, ← Quaternion.coe_commutes lam (b - c), mul_assoc]
      rw [hl, hr, h2]
    · change (edgeMatD d c μh lam * edgeMatD a d μv lam) 0 1 =
        (edgeMatD b c μv lam * edgeMatD a b μh lam) 0 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, edgeMatD_00, edgeMatD_01, edgeMatD_11,
        one_mul, mul_one]
      abel
    · change (edgeMatD d c μh lam * edgeMatD a d μv lam) 1 0 =
        (edgeMatD b c μv lam * edgeMatD a b μh lam) 1 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, edgeMatD_00, edgeMatD_10, edgeMatD_11,
        one_mul, mul_one, smul_div_eq_coe_mul_inv, hkl, hli, ← mul_add]
      congr 1
      calc
        -ωkl + -ωli = (ωij + ωjk + ωkl + ωli) + (-ωkl + -ωli) := by rw [h1, zero_add]
        _ = ωjk + ωij := by abel
    · change (edgeMatD d c μh lam * edgeMatD a d μv lam) 1 1 =
        (edgeMatD b c μv lam * edgeMatD a b μh lam) 1 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, edgeMatD_01, edgeMatD_10, edgeMatD_11,
        mul_one, smul_div_eq_coe_mul_inv, hkl]
      have hl : (lam : ℍ) * -ωkl * (a - d) = (lam : ℍ) * (ωkl * (d - a)) := by
        calc
          (lam : ℍ) * -ωkl * (a - d)
            = (lam : ℍ) * (-ωkl * -(d - a)) := by rw [mul_assoc, ← neg_sub d a]
          _ = (lam : ℍ) * (ωkl * (d - a)) := by rw [neg_mul_neg]
      have hr : (lam : ℍ) * ωjk * (a - b) = (lam : ℍ) * (ωjk * (a - b)) := by
        rw [mul_assoc]
      rw [hl, hr, h3]
  calc
    edgeMatR d c μh lam * edgeMatR a d μv lam
      = frameMat c * (edgeMatD d c μh lam * (frameMatInv d * frameMat d) *
          edgeMatD a d μv lam) * frameMatInv a := by
          simp only [edgeMatR_def, Matrix.mul_assoc]
    _ = frameMat c * (edgeMatD d c μh lam * edgeMatD a d μv lam) * frameMatInv a := by
          rw [frameMatInv_mul_frameMat, Matrix.mul_one]
    _ = frameMat c * (edgeMatD b c μv lam * edgeMatD a b μh lam) * frameMatInv a := by
          rw [hD]
    _ = frameMat c * (edgeMatD b c μv lam * (frameMatInv b * frameMat b) *
          edgeMatD a b μh lam) * frameMatInv a := by
          rw [frameMatInv_mul_frameMat, Matrix.mul_one]
    _ = edgeMatR b c μv lam * edgeMatR a b μh lam := by
          simp only [edgeMatR_def, Matrix.mul_assoc]

private theorem bianchiCurve_darboux_half {f f₁ f₂ : ℤ → ℍ} {μ : ℤ → ℝ} {ν₁ ν₂ : ℝ}
    (hf : IsPolarisedCurve f μ) (hd₁ : IsCurveDarbouxPair f f₁ μ ν₁)
    (hd₂ : IsCurveDarbouxPair f f₂ μ ν₂) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν : ν₁ ≠ ν₂)
    (hν₂μ : ∀ m, ν₂ ≠ μ m) (hf₁₂ : ∀ m, f₁ m ≠ f₂ m)
    (hdeg : ∀ m, (ν₁ : ℍ) * (f m - f₁ m) + (ν₂ : ℍ) * (f₂ m - f m) ≠ 0) :
    IsCurveDarbouxPair f₁ (fun m ↦ bianchiPoint (f m) (f₁ m) (f₂ m) ν₁ ν₂) μ ν₂ := by
  obtain ⟨hμ, hfne⟩ := (isPolarisedCurve_iff _ _).1 hf
  obtain ⟨hf₁, hf₁ne, hcr₁⟩ := (isCurveDarbouxPair_iff _ _ _ _).1 hd₁
  obtain ⟨hf₂, _, hcr₂⟩ := (isCurveDarbouxPair_iff _ _ _ _).1 hd₂
  let f₁₂ : ℤ → ℍ := fun m ↦ bianchiPoint (f m) (f₁ m) (f₂ m) ν₁ ν₂
  have hf₁_12 : ∀ m, f₁ m ≠ f₁₂ m := fun m ↦
    (bianchiPoint_ne_left (hf₁ m) (hf₁₂ m) hν₁ (hdeg m)).symm
  refine (isCurveDarbouxPair_iff _ _ _ _).2 ⟨hf₁_12, ?_⟩
  have hstep : ∀ m, f₁₂ m ≠ f₁₂ (m + 1) ∧
      quatCrossRatio (f₁ m) (f₁ (m + 1)) (f₁₂ (m + 1)) (f₁₂ m) = ((ν₂ / μ m : ℝ) : ℍ) := by
    intro m
    have hflat := edgeMatR_quad_flat (hfne m) (hf₁ (m + 1)) (hf₁ne m).symm (hf₁ m).symm
      (hμ m) hν₁ (hcr₁ m) ν₂
    have hA1 := edgeMatR_mulVec_ne_zero (hf₁ne m) (hμ m) (hν₂μ m)
    have hA2 := edgeMatR_mulVec_ne_zero (hf₁ m) hν₁ hν.symm
    have hB1 := edgeMatR_mulVec_ne_zero (hf₁ (m + 1)) hν₁ hν.symm
    have hB2 := edgeMatR_mulVec_ne_zero (hfne m) (hμ m) (hν₂μ m)
    have hA12 := mulVec_ne_zero_mul hA1 hA2
    have hB12 := mulVec_ne_zero_mul hB1 hB2
    have hm_f2 : actHP1 (edgeMatR (f m) (f (m + 1)) (μ m) ν₂) hB2 (toHP1 (f₂ m)) =
        toHP1 (f₂ (m + 1)) :=
      (edgeMatR_actHP1_eq_iff_crossRatio (hfne m) (hμ m) hν₂ (hν₂μ m)
        (hf₂ m).symm (hf₂ (m + 1)).symm).2 ⟨(isCurveDarbouxPair_iff _ _ _ _).1 hd₂ |>.2.1 m,
          hcr₂ m⟩
    have hm_right : actHP1 (edgeMatR (f (m + 1)) (f₁ (m + 1)) ν₁ ν₂) hB1 (toHP1 (f₂ (m + 1))) =
        toHP1 (f₁₂ (m + 1)) :=
      (edgeMatR_actHP1_eq_iff_crossRatio (hf₁ (m + 1)) hν₁ hν₂ hν.symm
        (hf₂ (m + 1)).symm (hf₁_12 (m + 1)).symm).2
        ⟨(bianchiPoint_ne_right (hf₁ (m + 1)) (hf₂ (m + 1)) (hf₁₂ (m + 1))
          hν₁ hν₂ (hdeg (m + 1))).symm,
         bianchiPoint_crossRatio (hf₁ (m + 1)) (hf₂ (m + 1)) (hf₁₂ (m + 1))
          hν₁ (hdeg (m + 1))⟩
    have hm_left : actHP1 (edgeMatR (f m) (f₁ m) ν₁ ν₂) hA2 (toHP1 (f₂ m)) = toHP1 (f₁₂ m) :=
      (edgeMatR_actHP1_eq_iff_crossRatio (hf₁ m) hν₁ hν₂ hν.symm
        (hf₂ m).symm (hf₁_12 m).symm).2
        ⟨(bianchiPoint_ne_right (hf₁ m) (hf₂ m) (hf₁₂ m) hν₁ hν₂ (hdeg m)).symm,
         bianchiPoint_crossRatio (hf₁ m) (hf₂ m) (hf₁₂ m) hν₁ (hdeg m)⟩
    have hpar : actHP1 (edgeMatR (f₁ m) (f₁ (m + 1)) (μ m) ν₂) hA1 (toHP1 (f₁₂ m)) =
        toHP1 (f₁₂ (m + 1)) := by
      rw [← hm_left, ← actHP1_mul _ _ hA1 hA2 hA12,
        actHP1_congr hflat hA12 hB12 (toHP1 (f₂ m)),
        actHP1_mul _ _ hB1 hB2 hB12, hm_f2, hm_right]
    exact (edgeMatR_actHP1_eq_iff_crossRatio (hf₁ne m) (hμ m) hν₂ (hν₂μ m)
      (hf₁_12 m).symm (hf₁_12 (m + 1)).symm).1 hpar
  exact ⟨fun m ↦ (hstep m).1, fun m ↦ (hstep m).2⟩

/-- First half of Bianchi permutability: the curve `m ↦ bianchiPoint (f m) (f₁ m) (f₂ m) ν₁ ν₂`
is a `ν₂`-Darboux transform of `f₁`. -/
theorem bianchiCurve_darboux_left {f f₁ f₂ : ℤ → ℍ} {μ : ℤ → ℝ} {ν₁ ν₂ : ℝ}
    (hf : IsPolarisedCurve f μ) (hd₁ : IsCurveDarbouxPair f f₁ μ ν₁)
    (hd₂ : IsCurveDarbouxPair f f₂ μ ν₂) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν : ν₁ ≠ ν₂)
    (hν₂μ : ∀ m, ν₂ ≠ μ m) (hf₁₂ : ∀ m, f₁ m ≠ f₂ m)
    (hdeg : ∀ m, (ν₁ : ℍ) * (f m - f₁ m) + (ν₂ : ℍ) * (f₂ m - f m) ≠ 0) :
    IsCurveDarbouxPair f₁ (fun m ↦ bianchiPoint (f m) (f₁ m) (f₂ m) ν₁ ν₂) μ ν₂ :=
  bianchiCurve_darboux_half hf hd₁ hd₂ hν₁ hν₂ hν hν₂μ hf₁₂ hdeg

/-- Second half of Bianchi permutability: the curve `m ↦ bianchiPoint (f m) (f₁ m) (f₂ m) ν₁ ν₂`
is a `ν₁`-Darboux transform of `f₂`. -/
theorem bianchiCurve_darboux_right {f f₁ f₂ : ℤ → ℍ} {μ : ℤ → ℝ} {ν₁ ν₂ : ℝ}
    (hf : IsPolarisedCurve f μ) (hd₁ : IsCurveDarbouxPair f f₁ μ ν₁)
    (hd₂ : IsCurveDarbouxPair f f₂ μ ν₂) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν : ν₁ ≠ ν₂)
    (hν₁μ : ∀ m, ν₁ ≠ μ m) (hf₁₂ : ∀ m, f₁ m ≠ f₂ m)
    (hdeg : ∀ m, (ν₁ : ℍ) * (f m - f₁ m) + (ν₂ : ℍ) * (f₂ m - f m) ≠ 0) :
    IsCurveDarbouxPair f₂ (fun m ↦ bianchiPoint (f m) (f₁ m) (f₂ m) ν₁ ν₂) μ ν₁ := by
  obtain ⟨hf₁, _, _⟩ := (isCurveDarbouxPair_iff _ _ _ _).1 hd₁
  obtain ⟨hf₂, _, _⟩ := (isCurveDarbouxPair_iff _ _ _ _).1 hd₂
  have hdeg' : ∀ m, (ν₂ : ℍ) * (f m - f₂ m) + (ν₁ : ℍ) * (f₁ m - f m) ≠ 0 := by
    intro m h0
    apply hdeg m
    have hneg : (ν₁ : ℍ) * (f m - f₁ m) + (ν₂ : ℍ) * (f₂ m - f m) =
        -((ν₂ : ℍ) * (f m - f₂ m) + (ν₁ : ℍ) * (f₁ m - f m)) := by
      rw [← neg_sub (f₁ m) (f m), ← neg_sub (f m) (f₂ m), mul_neg, mul_neg]
      abel
    rw [hneg, h0, neg_zero]
  have hsym : (fun m ↦ bianchiPoint (f m) (f₁ m) (f₂ m) ν₁ ν₂) =
      (fun m ↦ bianchiPoint (f m) (f₂ m) (f₁ m) ν₂ ν₁) :=
    funext fun m ↦ bianchiPoint_symm (hf₁ m) (hf₂ m) (hf₁₂ m) hν₁ hν₂ hν (hdeg m)
  rw [hsym]
  exact bianchiCurve_darboux_half hf hd₂ hd₁ hν₂ hν₁ hν.symm hν₁μ (fun m ↦ (hf₁₂ m).symm) hdeg'

/-- Bianchi permutability for discrete polarised curves: given two Darboux
transforms `f₁, f₂` of `f` with distinct nonzero spectral parameters `ν₁, ν₂` avoiding `μ`, and
non-coincident, finite-position vertices, there exists a unique fourth curve `f₁₂` forming a
Darboux pair `(f₁, f₁₂)` with parameter `ν₂`, a Darboux pair `(f₂, f₁₂)` with parameter `ν₁`,
and satisfying `cr(f m, f₁ m, f₁₂ m, f₂ m) = ν₂ / ν₁` at every vertex `m`. -/
theorem bianchi_permutability_curves {f f₁ f₂ : ℤ → ℍ} {μ : ℤ → ℝ} {ν₁ ν₂ : ℝ}
    (hf : IsPolarisedCurve f μ) (hd₁ : IsCurveDarbouxPair f f₁ μ ν₁)
    (hd₂ : IsCurveDarbouxPair f f₂ μ ν₂) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν : ν₁ ≠ ν₂)
    (hν₁μ : ∀ m, ν₁ ≠ μ m) (hν₂μ : ∀ m, ν₂ ≠ μ m) (hf₁₂ : ∀ m, f₁ m ≠ f₂ m)
    (hdeg : ∀ m, (ν₁ : ℍ) * (f m - f₁ m) + (ν₂ : ℍ) * (f₂ m - f m) ≠ 0) :
    ∃! f₁₂ : ℤ → ℍ,
      IsCurveDarbouxPair f₁ f₁₂ μ ν₂ ∧
      IsCurveDarbouxPair f₂ f₁₂ μ ν₁ ∧
      ∀ m, quatCrossRatio (f m) (f₁ m) (f₁₂ m) (f₂ m) = ((ν₂ / ν₁ : ℝ) : ℍ) := by
  obtain ⟨hf₁, _, _⟩ := (isCurveDarbouxPair_iff _ _ _ _).1 hd₁
  obtain ⟨hf₂, _, _⟩ := (isCurveDarbouxPair_iff _ _ _ _).1 hd₂
  let f₁₂ : ℤ → ℍ := fun m ↦ bianchiPoint (f m) (f₁ m) (f₂ m) ν₁ ν₂
  refine ⟨f₁₂, ⟨bianchiCurve_darboux_left hf hd₁ hd₂ hν₁ hν₂ hν hν₂μ hf₁₂ hdeg,
      bianchiCurve_darboux_right hf hd₁ hd₂ hν₁ hν₂ hν hν₁μ hf₁₂ hdeg,
      fun m ↦ bianchiPoint_crossRatio (hf₁ m) (hf₂ m) (hf₁₂ m) hν₁ (hdeg m)⟩, ?_⟩
  rintro g₁₂ ⟨hg₁, _, hgcr⟩
  have hg₁_ne : ∀ m, f₁ m ≠ g₁₂ m := ((isCurveDarbouxPair_iff _ _ _ _).1 hg₁).1
  exact funext fun m ↦
    (bianchiPoint_eq_iff (hf₁ m) (hf₂ m) (hf₁₂ m) hν₁ hν (hdeg m) (g₁₂ m)).1
      ⟨(hg₁_ne m).symm, hgcr m⟩

end BianchiPermutability

/-! ### 4. Reduction of the monodromy problem -/

section MonodromyReduction

private theorem int_prop_iff_of_step {P : ℤ → Prop} (hstep : ∀ k, P k ↔ P (k + 1)) (k : ℤ) :
    P k ↔ P 0 := by
  induction k using Int.induction_on with
  | zero => exact Iff.rfl
  | succ i ih => exact (hstep i).symm.trans ih
  | pred i ih =>
    have h := hstep (-↑i - 1)
    have hsub : (-↑i - 1 : ℤ) + 1 = -↑i := by omega
    rw [hsub] at h
    exact h.trans ih

/-- Reduction of the monodromy problem in the `m`-direction:
if `f` has `M`-periodic `m`-curvature lines and `fhat` is a Darboux transform of `f` with
spectral parameter `ν ≠ 0` avoiding all vertical edge labels `μv n`, then all `m`-curvature lines
of `fhat` are `M`-periodic if and only if at least one `m`-curvature line of `fhat` is
`M`-periodic. -/
theorem monodromy_reduction_m {f fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {ν : ℝ} {M : ℤ}
    (hf : IsDiscreteIsothermic f μh μv) (hfM : ∀ m n, f (m + M, n) = f (m, n))
    (hd : IsDarbouxTransform f fhat μh μv ν) (hν : ν ≠ 0) (hνv : ∀ n, ν ≠ μv n) :
    (∀ m n, fhat (m + M, n) = fhat (m, n)) ↔
      (∃ n₀ : ℤ, ∀ m, fhat (m + M, n₀) = fhat (m, n₀)) := by
  refine ⟨fun h ↦ ⟨0, fun m ↦ h m 0⟩, fun ⟨n₀, hn₀⟩ m n ↦ ?_⟩
  have hstep : ∀ k : ℤ,
      fhat (m + M, k) = fhat (m, k) ↔ fhat (m + M, k + 1) = fhat (m, k + 1) := by
    intro k
    have hr1 : ((ν / μv k : ℝ) : ℍ) ≠ 1 := fun h1 ↦
      hνv k ((div_eq_one_iff_eq (hf.muV_ne_zero k)).mp
        (Quaternion.coe_inj.mp (h1.trans Quaternion.coe_one.symm)))
    have hr0 : ((ν / μv k : ℝ) : ℍ) ≠ 0 :=
      mt Quaternion.coe_inj.mp (div_ne_zero hν (hf.muV_ne_zero k))
    have hcr_m : quatCrossRatio (f (m, k)) (f (m, k + 1)) (fhat (m, k + 1)) (fhat (m, k)) =
        ((ν / μv k : ℝ) : ℍ) := hd.vert_crossRatio m k
    have hcr_mM : quatCrossRatio (f (m, k)) (f (m, k + 1))
        (fhat (m + M, k + 1)) (fhat (m + M, k)) = ((ν / μv k : ℝ) : ℍ) := by
      rw [← hfM m k, ← hfM m (k + 1)]
      exact hd.vert_crossRatio (m + M) k
    constructor
    · intro hk
      rw [hk] at hcr_mM
      exact quatCrossRatio_unique_third hr1 (hf.vert_ne m k) (hd.ne_self m k).symm
        (by rw [← hfM m (k + 1)]; exact hd.ne_self (m + M) (k + 1))
        (hd.ne_self m (k + 1)) hcr_mM hcr_m
    · intro hk1
      rw [hk1] at hcr_mM
      exact quatCrossRatio_unique_fourth (fun z ↦ Quaternion.coe_commutes _ z) hr0 hr1
        (hf.vert_ne m k) (hd.ne_self m (k + 1))
        (by rw [← hk1]; exact (hd.hat_vert_ne (m + M) k).symm)
        (by rw [← hfM m k]; exact (hd.ne_self (m + M) k).symm)
        (hd.hat_vert_ne m k).symm (hd.ne_self m k).symm hcr_mM hcr_m
  exact (int_prop_iff_of_step hstep n).mpr ((int_prop_iff_of_step hstep n₀).mp (hn₀ m))

private def swapSurf (g : ℤ × ℤ → ℍ) : ℤ × ℤ → ℍ := fun p ↦ g (p.2, p.1)

private theorem isDiscreteIsothermic_swap {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hf : IsDiscreteIsothermic f μh μv) :
    IsDiscreteIsothermic (swapSurf f) μv μh := by
  refine (isDiscreteIsothermic_iff _ _ _).2
    ⟨hf.muV_ne_zero, hf.muH_ne_zero, fun n m ↦ hf.vert_ne m n, fun n m ↦ hf.horiz_ne m n,
      fun n m ↦ ?_⟩
  have hsw := quatCrossRatio_swap_bd (hf.crossRatio_eq m n)
  simpa only [swapSurf, ← Quaternion.coe_inv, inv_div] using hsw

private theorem isDarbouxTransform_swap {f fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {ν : ℝ}
    (hd : IsDarbouxTransform f fhat μh μv ν) :
    IsDarbouxTransform (swapSurf f) (swapSurf fhat) μv μh ν :=
  (isDarbouxTransform_iff _ _ _ _ _).2
    ⟨fun n m ↦ hd.ne_self m n, fun n m ↦ hd.hat_vert_ne m n, fun n m ↦ hd.hat_horiz_ne m n,
      fun n m ↦ hd.vert_crossRatio m n, fun n m ↦ hd.horiz_crossRatio m n⟩

/-- Reduction of the monodromy problem in the `n`-direction:
if `f` has `N`-periodic `n`-curvature lines and `fhat` is a Darboux transform of `f` with
spectral parameter `ν ≠ 0` avoiding all horizontal edge labels `μh m`, then all `n`-curvature
lines of `fhat` are `N`-periodic if and only if at least one `n`-curvature line of `fhat` is
`N`-periodic. -/
theorem monodromy_reduction_n {f fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {ν : ℝ} {N : ℤ}
    (hf : IsDiscreteIsothermic f μh μv) (hfN : ∀ m n, f (m, n + N) = f (m, n))
    (hd : IsDarbouxTransform f fhat μh μv ν) (hν : ν ≠ 0) (hνh : ∀ m, ν ≠ μh m) :
    (∀ m n, fhat (m, n + N) = fhat (m, n)) ↔
      (∃ m₀ : ℤ, ∀ n, fhat (m₀, n + N) = fhat (m₀, n)) := by
  have hred := monodromy_reduction_m (isDiscreteIsothermic_swap hf) (fun n m ↦ hfN m n)
    (isDarbouxTransform_swap hd) hν hνh (M := N)
  constructor
  · intro h
    exact ⟨0, fun n ↦ h 0 n⟩
  · rintro ⟨m₀, hm₀⟩ m n
    exact (hred.mpr ⟨m₀, hm₀⟩) n m

/-- Torus monodromy reduction: if `f` is doubly periodic with periods `(M, N)` and `fhat` is a
Darboux transform of `f` with `ν ≠ 0` avoiding all edge labels `μh m` and `μv n`, then `fhat` is
doubly periodic with periods `(M, N)` if and only if one `m`-curvature line and one `n`-curvature
line through some base vertex `(m₀, n₀)` close with periods `M` and `N`, respectively. -/
theorem monodromy_reduction_torus {f fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {ν : ℝ} {M N : ℤ}
    (hf : IsDiscreteIsothermic f μh μv)
    (hfM : ∀ m n, f (m + M, n) = f (m, n)) (hfN : ∀ m n, f (m, n + N) = f (m, n))
    (hd : IsDarbouxTransform f fhat μh μv ν)
    (hν : ν ≠ 0) (hνh : ∀ m, ν ≠ μh m) (hνv : ∀ n, ν ≠ μv n) :
    ((∀ m n, fhat (m + M, n) = fhat (m, n)) ∧
      (∀ m n, fhat (m, n + N) = fhat (m, n))) ↔
      ∃ m₀ n₀ : ℤ,
        (∀ m, fhat (m + M, n₀) = fhat (m, n₀)) ∧
        (∀ n, fhat (m₀, n + N) = fhat (m₀, n)) := by
  constructor
  · rintro ⟨hm, hn⟩
    exact ⟨0, 0, fun m ↦ hm m 0, fun n ↦ hn 0 n⟩
  · rintro ⟨m₀, n₀, hm, hn⟩
    exact ⟨(monodromy_reduction_m hf hfM hd hν hνv).mpr ⟨n₀, hm⟩,
      (monodromy_reduction_n hf hfN hd hν hνh).mpr ⟨m₀, hn⟩⟩

/-- If `ν` is a resonance point of a single `m`-curvature line of an `M`-periodic discrete
isothermic surface `f` (with `M`-periodic `μh`), then every Darboux transform `fhat` of `f` at
parameter `ν` is `M`-periodic in the `m`-direction. -/
theorem monodromy_reduction_of_resonance_m {f fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    {M : ℕ} {ν : ℝ} (hf : IsDiscreteIsothermic f μh μv)
    (hfM : ∀ m n, f (m + M, n) = f (m, n)) (hμhM : ∀ m, μh (m + M) = μh m)
    (hd : IsDarbouxTransform f fhat μh μv ν)
    (hν : ν ≠ 0) (hνh : ∀ m, ν ≠ μh m) (hνv : ∀ n, ν ≠ μv n)
    {n₀ : ℤ} (hres : IsResonancePoint (mCurvatureLine f n₀) μh M ν) :
    ∀ m n, fhat (m + M, n) = fhat (m, n) := by
  have hper : ∀ m, mCurvatureLine fhat n₀ (m + M) = mCurvatureLine fhat n₀ m :=
    isResonancePoint_periodic_darboux (mCurvatureLine_isPolarisedCurve hf n₀)
      (fun m ↦ hfM m n₀) hμhM hν hνh hres (corresponding_mCurvatureLines_darbouxPair hd n₀)
  exact (monodromy_reduction_m hf hfM hd hν hνv).mpr ⟨n₀, hper⟩

/-- If `ν` is a resonance point of a single `n`-curvature line of an `N`-periodic discrete
isothermic surface `f` (with `N`-periodic `μv`), then every Darboux transform `fhat` of `f` at
parameter `ν` is `N`-periodic in the `n`-direction. -/
theorem monodromy_reduction_of_resonance_n {f fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    {N : ℕ} {ν : ℝ} (hf : IsDiscreteIsothermic f μh μv)
    (hfN : ∀ m n, f (m, n + N) = f (m, n)) (hμvN : ∀ n, μv (n + N) = μv n)
    (hd : IsDarbouxTransform f fhat μh μv ν)
    (hν : ν ≠ 0) (hνh : ∀ m, ν ≠ μh m) (hνv : ∀ n, ν ≠ μv n)
    {m₀ : ℤ} (hres : IsResonancePoint (nCurvatureLine f m₀) μv N ν) :
    ∀ m n, fhat (m, n + N) = fhat (m, n) := by
  have hper : ∀ n, nCurvatureLine fhat m₀ (n + N) = nCurvatureLine fhat m₀ n :=
    isResonancePoint_periodic_darboux (nCurvatureLine_isPolarisedCurve hf m₀)
      (fun n ↦ hfN m₀ n) hμvN hν hνv hres (corresponding_nCurvatureLines_darbouxPair hd m₀)
  exact (monodromy_reduction_n hf hfN hd hν hνh).mpr ⟨m₀, hper⟩

/-- If `ν` is simultaneously a resonance point of an `m`-curvature line and an `n`-curvature line
of a discrete isothermic torus `f`, then every Darboux transform `fhat` at spectral parameter `ν`
is doubly periodic with the same periods `(M, N)`. -/
theorem monodromy_reduction_of_resonance_torus {f fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    {M N : ℕ} {ν : ℝ} (hf : IsDiscreteIsothermic f μh μv)
    (hfM : ∀ m n, f (m + M, n) = f (m, n)) (hμhM : ∀ m, μh (m + M) = μh m)
    (hfN : ∀ m n, f (m, n + N) = f (m, n)) (hμvN : ∀ n, μv (n + N) = μv n)
    (hd : IsDarbouxTransform f fhat μh μv ν)
    (hν : ν ≠ 0) (hνh : ∀ m, ν ≠ μh m) (hνv : ∀ n, ν ≠ μv n)
    {m₀ n₀ : ℤ}
    (hresM : IsResonancePoint (mCurvatureLine f n₀) μh M ν)
    (hresN : IsResonancePoint (nCurvatureLine f m₀) μv N ν) :
    (∀ m n, fhat (m + M, n) = fhat (m, n)) ∧ (∀ m n, fhat (m, n + N) = fhat (m, n)) :=
  ⟨monodromy_reduction_of_resonance_m hf hfM hμhM hd hν hνh hνv hresM,
   monodromy_reduction_of_resonance_n hf hfN hμvN hd hν hνh hνv hresN⟩

end MonodromyReduction

end Papers.arxiv_2401_06570
