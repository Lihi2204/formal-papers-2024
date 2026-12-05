module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Kaptsov, "Symmetries of linear and
   nonlinear partial differential equations", arXiv:2405.17973 (v1),
   https://arxiv.org/abs/2405.17973v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_17973/README.md.
-/

public import Papers.arxiv_2405_17973.Symmetries

/-!
# Stationary Gas Dynamics and Hodograph Symmetries

This module formalizes the stationary gas dynamics equations (Equation (8)), the
hodograph linear system (Equation (9)), and the admitted rotation, scaling, and
translation canonical symmetries together with their 4-parameter family (Equations (10)–(11)),
second-order composed symmetry, and arbitrary-order composition
hierarchy in Section 3 of Oleg Kaptsov, *Symmetries of linear and nonlinear partial differential
equations* (`arXiv:2405.17973v1`).

Physical-space hodograph inversion (`HodographPair`), the derivative recalculation formulas
$x_u = v_y / J$, $x_v = -u_y / J$, $y_u = -v_x / J$, $y_v = u_x / J$, Equations (12)–(13), and
local Inverse Function Theorem existence of transformed nonlinear
solutions live in `Papers.arxiv_2405_17973.Hodograph` and
`Papers.arxiv_2405_17973.PhysicalSymmetries`.

## Main declarations

* `Papers.arxiv_2405_17973.BernoulliSoundSpeed`: smooth dependence $c^2 = \Phi(u^2 + v^2)$ from
  Bernoulli's integral $u^2 + v^2 + I(c^2) = \mathrm{const}$.
* `Papers.arxiv_2405_17973.IsGasDynamicsSolution`: nonlinear gas dynamics system (8).
* `Papers.arxiv_2405_17973.hodographOperator`: linear hodograph PDE operator (9).
* `Papers.arxiv_2405_17973.hodographRotationSym`,
  `Papers.arxiv_2405_17973.hodographScalingSym`,
  `Papers.arxiv_2405_17973.hodographTransXSym`,
  `Papers.arxiv_2405_17973.hodographTransYSym`: canonical rotation, scaling, and translation
  characteristics.
* `Papers.arxiv_2405_17973.admitsUniformCanonicalOperator_hodographRotation`,
  `Papers.arxiv_2405_17973.admitsUniformCanonicalOperator_hodographFourParamSym`,
  `Papers.arxiv_2405_17973.hodographFourParamLSymmetry`: Equations (10)–(11).
* `Papers.arxiv_2405_17973.hodographSecondOrderLSymmetry`,
  `Papers.arxiv_2405_17973.hodographSymmetrySeries`: second-order and arbitrary-order composed
  hodograph symmetries.

## Source correspondence

* `main.tex` (`arXiv:2405.17973v1`), Section 3, lines 172–205 and
  218–229: Equation (8), Bernoulli integral (line 181), Equation (9),
  rotation/scaling/translation operators (lines 188–197), Equations (10)–(11), second-order
  composed symmetry and infinite hierarchy
  (lines 218–229).

## Formalization notes

* In the unnumbered display on line 223 for the second factor `(b₁, b₂, b₃, b₄)` of the composed
  transformation, `\hat{y}` is written with coefficient `c_1` instead of `b_1`. With `c_1 ≠ b_1`,
  that asymmetric map does not preserve solutions of the hodograph system (9) (proved by an
  explicit counterexample in `ErrataExamples.lean` and documented in
  `Papers/arxiv_2405_17973/README.md#formalization-notes`). In `hodographSecondOrderLSymmetry` we
  use the consistent parameter `b_1` in both components.
-/

public noncomputable section

open Finset TopologicalSpace
open scoped ContDiff

namespace Papers.arxiv_2405_17973

section PlanarCoordinates

/-- Planar coordinate `0` (`x` in physical space, `u` in hodograph space). -/
abbrev idx0 : Fin 2 := 0

/-- Planar coordinate `1` (`y` in physical space, `v` in hodograph space). -/
abbrev idx1 : Fin 2 := 1

theorem idx0_def : idx0 = (0 : Fin 2) := by rfl

theorem idx1_def : idx1 = (1 : Fin 2) := by rfl

/-- Construct a point in `EuclideanSpace ℝ (Fin 2)` from real coordinates `(a, b)`. -/
def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

theorem vec2_def (a b : ℝ) : vec2 a b = WithLp.toLp 2 ![a, b] := by rfl

@[simp]
theorem vec2_ofLp_zero (a b : ℝ) : (vec2 a b).ofLp idx0 = a := by
  rfl

@[simp]
theorem vec2_ofLp_one (a b : ℝ) : (vec2 a b).ofLp idx1 = b := by
  rfl

/-- Smooth coordinate `u` (`idx0`) on an open subset `Ω` of `EuclideanSpace ℝ (Fin 2)`. -/
def uCoord (Ω : Opens (EuclideanSpace ℝ (Fin 2))) : SmoothMap Ω ℝ :=
  coordSmoothMap Ω idx0

/-- Smooth coordinate `v` (`idx1`) on an open subset `Ω` of `EuclideanSpace ℝ (Fin 2)`. -/
def vCoord (Ω : Opens (EuclideanSpace ℝ (Fin 2))) : SmoothMap Ω ℝ :=
  coordSmoothMap Ω idx1

@[simp]
theorem uCoord_apply {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (p : Ω) :
    uCoord Ω p = p.1.ofLp idx0 := by
  simp [uCoord]

@[simp]
theorem vCoord_apply {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (p : Ω) :
    vCoord Ω p = p.1.ofLp idx1 := by
  simp [vCoord]

@[simp]
theorem partialDeriv_u_uCoord (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    partialDeriv Ω idx0 (uCoord Ω) = 1 := by
  simp [uCoord]

@[simp]
theorem partialDeriv_v_uCoord (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    partialDeriv Ω idx1 (uCoord Ω) = 0 := by
  simp [uCoord]

@[simp]
theorem partialDeriv_u_vCoord (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    partialDeriv Ω idx0 (vCoord Ω) = 0 := by
  simp [vCoord]

@[simp]
theorem partialDeriv_v_vCoord (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    partialDeriv Ω idx1 (vCoord Ω) = 1 := by
  simp [vCoord]

/-- Construct a `Fin 2`-tuple of values from two components. -/
def pair2 {α : Type*} (a b : α) : Fin 2 → α :=
  ![a, b]

theorem pair2_def {α : Type*} (a b : α) : pair2 a b = ![a, b] := by rfl

@[simp]
theorem pair2_zero {α : Type*} (a b : α) : pair2 a b idx0 = a := by
  rfl

@[simp]
theorem pair2_one {α : Type*} (a b : α) : pair2 a b idx1 = b := by
  rfl

@[simp]
theorem pair2_add {α : Type*} [Add α] (a₁ b₁ a₂ b₂ : α) :
    pair2 a₁ b₁ + pair2 a₂ b₂ = pair2 (a₁ + a₂) (b₁ + b₂) := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem pair2_sub {α : Type*} [Sub α] (a₁ b₁ a₂ b₂ : α) :
    pair2 a₁ b₁ - pair2 a₂ b₂ = pair2 (a₁ - a₂) (b₁ - b₂) := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem pair2_smul {R α : Type*} [SMul R α] (r : R) (a b : α) :
    r • pair2 a b = pair2 (r • a) (r • b) := by
  ext i; fin_cases i <;> rfl

end PlanarCoordinates

section BernoulliAndHodographSystem

/-- Smooth squared sound speed law `c² = Φ(u² + v²)` determined by Bernoulli's integral
`u² + v² + I(c²) = const` (line 181). -/
structure BernoulliSoundSpeed where
  /-- Squared speed of sound `c²(q)` as a function of squared velocity magnitude `q = u² + v²`. -/
  cSqOfSpeedSq : ℝ → ℝ
  /-- Smoothness of `q ↦ c²(q)` on `ℝ`. -/
  smooth_cSq : ContDiff ℝ ∞ cSqOfSpeedSq

namespace BernoulliSoundSpeed

@[ext]
theorem ext {b₁ b₂ : BernoulliSoundSpeed} (h : b₁.cSqOfSpeedSq = b₂.cSqOfSpeedSq) :
    b₁ = b₂ := by
  cases b₁
  cases b₂
  congr

/-- Express `c²` from Bernoulli's integral `u² + v² + I(c²) = B` via a smooth left inverse `Iinv`
of the enthalpy function `I`. -/
def ofBernoulliInverse (Iinv : ℝ → ℝ) (hIinv : ContDiff ℝ ∞ Iinv) (B : ℝ) :
    BernoulliSoundSpeed where
  cSqOfSpeedSq q := Iinv (B - q)
  smooth_cSq := hIinv.comp (contDiff_const.sub contDiff_id)

@[simp]
theorem cSqOfSpeedSq_ofBernoulliInverse (Iinv : ℝ → ℝ) (hIinv : ContDiff ℝ ∞ Iinv)
    (B q : ℝ) :
    (ofBernoulliInverse Iinv hIinv B).cSqOfSpeedSq q = Iinv (B - q) := by
  rfl

/-- If `Iinv` is a smooth left inverse of `I` (`∀ s, Iinv (I s) = s`), then any solution
`(u, v, cSqVal)` of Bernoulli's integral `u² + v² + I(cSqVal) = B` satisfies
`cSqVal = (ofBernoulliInverse Iinv hIinv B).cSqOfSpeedSq (u² + v²)`. -/
theorem ofBernoulliInverse_eq_of_integral (I Iinv : ℝ → ℝ) (hIinv : ContDiff ℝ ∞ Iinv)
    (hLeft : ∀ s, Iinv (I s) = s) (B u v cSqVal : ℝ) (hBern : u ^ 2 + v ^ 2 + I cSqVal = B) :
    cSqVal = (ofBernoulliInverse Iinv hIinv B).cSqOfSpeedSq (u ^ 2 + v ^ 2) := by
  have hsub : I cSqVal = B - (u ^ 2 + v ^ 2) := eq_sub_of_add_eq' hBern
  rw [← hLeft cSqVal, hsub]
  rfl

/-- Smooth map `(u, v) ↦ c²(u² + v²)` on any open subset `Ω` of the hodograph `(u, v)`-plane. -/
def cSqSmoothMap (bs : BernoulliSoundSpeed) (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    SmoothMap Ω ℝ :=
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj idx0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj idx1
  let speedSq : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (p0 p) ^ 2 + (p1 p) ^ 2
  have hSpeedSq : ContDiff ℝ ∞ speedSq := (p0.contDiff.pow 2).add (p1.contDiff.pow 2)
  SmoothMap.ofContDiff (bs.cSqOfSpeedSq ∘ speedSq) (bs.smooth_cSq.comp hSpeedSq)

@[simp]
theorem cSqSmoothMap_apply (bs : BernoulliSoundSpeed)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (p : Ω) :
    bs.cSqSmoothMap Ω p = bs.cSqOfSpeedSq ((p.1.ofLp idx0) ^ 2 + (p.1.ofLp idx1) ^ 2) := by
  simp [cSqSmoothMap]

/-- Rotational invariance of Bernoulli's sound speed: `(v ∂_u - u ∂_v)(c²(u² + v²)) = 0` on every
open hodograph domain `Ω`. -/
theorem angularDeriv_cSqSmoothMap_eq_zero (bs : BernoulliSoundSpeed)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    vCoord Ω * partialDeriv Ω idx0 (bs.cSqSmoothMap Ω) -
      uCoord Ω * partialDeriv Ω idx1 (bs.cSqSmoothMap Ω) = 0 := by
  ext p
  let u₀ : ℝ := p.1.ofLp idx0
  let v₀ : ℝ := p.1.ofLp idx1
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj idx0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj idx1
  let speedSq : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ (p0 q) ^ 2 + (p1 q) ^ 2
  have hp0At : HasFDerivAt p0 p0 p.1 := p0.hasFDerivAt
  have hp1At : HasFDerivAt p1 p1 p.1 := p1.hasFDerivAt
  have hSpeedAt : HasFDerivAt speedSq ((2 * u₀) • p0 + (2 * v₀) • p1) p.1 := by
    have h0 : HasFDerivAt (fun q ↦ p0 q * p0 q) ((2 * p0 p.1) • p0) p.1 := by
      have hm : (fun q ↦ p0 q * p0 q) = (⇑p0 * ⇑p0) := rfl
      rw [hm]
      simpa [two_mul, add_smul] using hp0At.mul hp0At
    have h1 : HasFDerivAt (fun q ↦ p1 q * p1 q) ((2 * p1 p.1) • p1) p.1 := by
      have hm : (fun q ↦ p1 q * p1 q) = (⇑p1 * ⇑p1) := rfl
      rw [hm]
      simpa [two_mul, add_smul] using hp1At.mul hp1At
    have heq : speedSq = fun q ↦ p0 q * p0 q + p1 q * p1 q := by
      ext q; simp [speedSq, sq]
    rw [heq]
    exact h0.add h1
  have hcAt : HasDerivAt bs.cSqOfSpeedSq (deriv bs.cSqOfSpeedSq (speedSq p.1)) (speedSq p.1) :=
    (bs.smooth_cSq.differentiable (by simp) (speedSq p.1)).hasDerivAt
  have hComp : HasFDerivAt (bs.cSqOfSpeedSq ∘ speedSq)
      (deriv bs.cSqOfSpeedSq (speedSq p.1) • ((2 * u₀) • p0 + (2 * v₀) • p1)) p.1 :=
    hcAt.comp_hasFDerivAt p.1 hSpeedAt
  have hSpeedSq : ContDiff ℝ ∞ speedSq := (p0.contDiff.pow 2).add (p1.contDiff.pow 2)
  have hdu : partialDeriv Ω idx0 (bs.cSqSmoothMap Ω) p =
      deriv bs.cSqOfSpeedSq (speedSq p.1) * (2 * u₀) := by
    rw [partialDeriv_def, SmoothMap.partialDerivCLM_def]
    change SmoothMap.lineDerivCLM ℝ (EuclideanSpace.single idx0 1)
      (SmoothMap.ofContDiff (bs.cSqOfSpeedSq ∘ speedSq) (bs.smooth_cSq.comp hSpeedSq)) p = _
    rw [SmoothMap.lineDerivCLM_ofContDiff_eq_fderiv, hComp.fderiv]
    simp [p0, p1]
  have hdv : partialDeriv Ω idx1 (bs.cSqSmoothMap Ω) p =
      deriv bs.cSqOfSpeedSq (speedSq p.1) * (2 * v₀) := by
    rw [partialDeriv_def, SmoothMap.partialDerivCLM_def]
    change SmoothMap.lineDerivCLM ℝ (EuclideanSpace.single idx1 1)
      (SmoothMap.ofContDiff (bs.cSqOfSpeedSq ∘ speedSq) (bs.smooth_cSq.comp hSpeedSq)) p = _
    rw [SmoothMap.lineDerivCLM_ofContDiff_eq_fderiv, hComp.fderiv]
    simp [p0, p1]
  change vCoord Ω p * partialDeriv Ω idx0 (bs.cSqSmoothMap Ω) p -
    uCoord Ω p * partialDeriv Ω idx1 (bs.cSqSmoothMap Ω) p = 0
  rw [uCoord_apply, vCoord_apply, hdu, hdv]
  change v₀ * (deriv bs.cSqOfSpeedSq (speedSq p.1) * (2 * u₀)) -
    u₀ * (deriv bs.cSqOfSpeedSq (speedSq p.1) * (2 * v₀)) = 0
  ring

end BernoulliSoundSpeed

/-- **Equation (8)** (`\label{GD}`, lines 176–178): Stationary plane irrotational isentropic gas
dynamics system on an open physical domain `Ω_xy : Opens (EuclideanSpace ℝ (Fin 2))` for velocity
components `(u, v) : Fin 2 → SmoothMap Ω_xy ℝ` with Bernoulli sound-speed law `bs`:
1. `u_y - v_x = 0`,
2. `(u² - c²) u_x + 2 u v u_y + (v² - c²) v_y = 0`, where `c² = bs.cSqOfSpeedSq (u² + v²)`. -/
def IsGasDynamicsSolution (bs : BernoulliSoundSpeed)
    {Ω_xy : Opens (EuclideanSpace ℝ (Fin 2))} (uv : Fin 2 → SmoothMap Ω_xy ℝ) : Prop :=
  ∀ p : Ω_xy,
    let u := uv idx0 p
    let v := uv idx1 p
    let ux := partialDeriv Ω_xy idx0 (uv idx0) p
    let uy := partialDeriv Ω_xy idx1 (uv idx0) p
    let vx := partialDeriv Ω_xy idx0 (uv idx1) p
    let vy := partialDeriv Ω_xy idx1 (uv idx1) p
    let cSq := bs.cSqOfSpeedSq (u ^ 2 + v ^ 2)
    uy - vx = 0 ∧ (u ^ 2 - cSq) * ux + 2 * u * v * uy + (v ^ 2 - cSq) * vy = 0

@[simp]
theorem isGasDynamicsSolution_iff (bs : BernoulliSoundSpeed)
    {Ω_xy : Opens (EuclideanSpace ℝ (Fin 2))} (uv : Fin 2 → SmoothMap Ω_xy ℝ) :
    IsGasDynamicsSolution bs uv ↔
      ∀ p : Ω_xy,
        let u := uv idx0 p
        let v := uv idx1 p
        let ux := partialDeriv Ω_xy idx0 (uv idx0) p
        let uy := partialDeriv Ω_xy idx1 (uv idx0) p
        let vx := partialDeriv Ω_xy idx0 (uv idx1) p
        let vy := partialDeriv Ω_xy idx1 (uv idx1) p
        let cSq := bs.cSqOfSpeedSq (u ^ 2 + v ^ 2)
        uy - vx = 0 ∧ (u ^ 2 - cSq) * ux + 2 * u * v * uy + (v ^ 2 - cSq) * vy = 0 :=
  Iff.rfl

/-- Coefficient matrices `A_α` in `Matrix (Fin 2) (Fin 2) (SmoothMap Ω_uv ℝ)` for the first-order
hodograph linear differential operator (Equation (9)). -/
def hodographCoeffMatrix (bs : BernoulliSoundSpeed) (Ω_uv : Opens (EuclideanSpace ℝ (Fin 2)))
    (α : Fin 2 → ℕ) : Matrix (Fin 2) (Fin 2) (SmoothMap Ω_uv ℝ) :=
  if α = Pi.single idx0 1 then
    Matrix.of ![![0, -1], ![vCoord Ω_uv ^ 2 - bs.cSqSmoothMap Ω_uv, 0]]
  else if α = Pi.single idx1 1 then
    Matrix.of
      ![![1, 0], ![-2 * uCoord Ω_uv * vCoord Ω_uv, uCoord Ω_uv ^ 2 - bs.cSqSmoothMap Ω_uv]]
  else
    0

/-- **Equation (9)** (`\label{God}`, lines 184–187): Linear hodograph matrix differential operator
`L : MatrixDiffOp Ω_uv 2` of order `1` acting on `xy = ![x, y] : Fin 2 → SmoothMap Ω_uv ℝ` by
`(L xy)_0 = x_v - y_u` and `(L xy)_1 = (u² - c²) y_v - 2 u v x_v + (v² - c²) x_u`. -/
def hodographOperator (bs : BernoulliSoundSpeed) (Ω_uv : Opens (EuclideanSpace ℝ (Fin 2))) :
    MatrixDiffOp Ω_uv 2 :=
  matrixCoordDiffOp Ω_uv 1 (hodographCoeffMatrix bs Ω_uv)

private theorem piAntidiag_fin2_zero :
    (piAntidiag (univ : Finset (Fin 2)) 0) = {0} := by
  ext α
  simp only [Finset.mem_piAntidiag, Finset.mem_singleton, Fin.sum_univ_two]
  constructor
  · rintro ⟨hsum, -⟩
    ext i; fin_cases i <;> simp <;> omega
  · rintro rfl; simp

private theorem piAntidiag_fin2_one :
    (piAntidiag (univ : Finset (Fin 2)) 1) = {Pi.single idx0 1, Pi.single idx1 1} := by
  ext α
  simp only [Finset.mem_piAntidiag, Finset.mem_insert, Finset.mem_singleton, Fin.sum_univ_two,
    Finset.mem_univ, implies_true, and_true]
  constructor
  · intro hsum
    rcases Nat.eq_zero_or_pos (α 0) with h0 | h0
    · right
      ext i; fin_cases i <;> simp [idx1] <;> omega
    · left
      ext i; fin_cases i <;> simp [idx0] <;> omega
  · rintro (rfl | rfl) <;> simp [idx0, idx1]

/-- First component of `(hodographOperator bs Ω_uv).apply xy`: `x_v - y_u`. -/
@[simp]
theorem hodographOperator_apply_zero (bs : BernoulliSoundSpeed)
    (Ω_uv : Opens (EuclideanSpace ℝ (Fin 2))) (xy : Fin 2 → SmoothMap Ω_uv ℝ) :
    (hodographOperator bs Ω_uv).apply xy idx0 =
      partialDeriv Ω_uv idx1 (xy idx0) - partialDeriv Ω_uv idx0 (xy idx1) := by
  have hne : (Pi.single idx0 1 : Fin 2 → ℕ) ≠ Pi.single idx1 1 := by
    intro h
    have := congrFun h idx0
    simp [idx0, idx1] at this
  rw [hodographOperator, matrixCoordDiffOp_apply]
  rw [show range (1 + 1) = ({0, 1} : Finset ℕ) by decide]
  rw [Finset.sum_pair (by decide), piAntidiag_fin2_zero, piAntidiag_fin2_one]
  rw [Finset.sum_singleton, Finset.sum_pair hne]
  have h00 : (0 : Fin 2 → ℕ) ≠ Pi.single idx0 1 := by
    intro h; have := congrFun h idx0; simp [idx0] at this
  have h01 : (0 : Fin 2 → ℕ) ≠ Pi.single idx1 1 := by
    intro h; have := congrFun h idx1; simp [idx1] at this
  simp [hodographCoeffMatrix, h00, h01, hne.symm, Fin.sum_univ_two, idx0, idx1, sub_eq_add_neg,
    add_comm]

/-- Second component of `(hodographOperator bs Ω_uv).apply xy`:
`(u² - c²) y_v - 2 u v x_v + (v² - c²) x_u`. -/
@[simp]
theorem hodographOperator_apply_one (bs : BernoulliSoundSpeed)
    (Ω_uv : Opens (EuclideanSpace ℝ (Fin 2))) (xy : Fin 2 → SmoothMap Ω_uv ℝ) :
    (hodographOperator bs Ω_uv).apply xy idx1 =
      (uCoord Ω_uv ^ 2 - bs.cSqSmoothMap Ω_uv) * partialDeriv Ω_uv idx1 (xy idx1) -
        2 * uCoord Ω_uv * vCoord Ω_uv * partialDeriv Ω_uv idx1 (xy idx0) +
        (vCoord Ω_uv ^ 2 - bs.cSqSmoothMap Ω_uv) * partialDeriv Ω_uv idx0 (xy idx0) := by
  have hne : (Pi.single idx0 1 : Fin 2 → ℕ) ≠ Pi.single idx1 1 := by
    intro h
    have := congrFun h idx0
    simp [idx0, idx1] at this
  rw [hodographOperator, matrixCoordDiffOp_apply]
  rw [show range (1 + 1) = ({0, 1} : Finset ℕ) by decide]
  rw [Finset.sum_pair (by decide), piAntidiag_fin2_zero, piAntidiag_fin2_one]
  rw [Finset.sum_singleton, Finset.sum_pair hne]
  have h00 : (0 : Fin 2 → ℕ) ≠ Pi.single idx0 1 := by
    intro h; have := congrFun h idx0; simp [idx0] at this
  have h01 : (0 : Fin 2 → ℕ) ≠ Pi.single idx1 1 := by
    intro h; have := congrFun h idx1; simp [idx1] at this
  simp only [hodographCoeffMatrix, h00, h01, hne.symm, ↓reduceIte, Matrix.of_apply,
    Matrix.zero_apply, Fin.sum_univ_two, multiIndexPartialDeriv_single, pow_one, idx0, idx1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Derivation.coeFn_coe]
  ring

end BernoulliAndHodographSystem

section HodographSymmetries

variable (bs : BernoulliSoundSpeed) (Ω_uv : Opens (EuclideanSpace ℝ (Fin 2)))

/-- Canonical rotation transformation on hodograph solutions (lines 192–197):
`(x, y) ↦ (-y + v x_u - u x_v, x + v y_u - u y_v)`. -/
def hodographRotationSym (xy : Fin 2 → SmoothMap Ω_uv ℝ) : Fin 2 → SmoothMap Ω_uv ℝ :=
  pair2
    (-xy idx1 + vCoord Ω_uv * partialDeriv Ω_uv idx0 (xy idx0) -
      uCoord Ω_uv * partialDeriv Ω_uv idx1 (xy idx0))
    (xy idx0 + vCoord Ω_uv * partialDeriv Ω_uv idx0 (xy idx1) -
      uCoord Ω_uv * partialDeriv Ω_uv idx1 (xy idx1))

/-- Scaling transformation on hodograph solutions (line 190): `(x, y) ↦ (x, y)`. -/
def hodographScalingSym (xy : Fin 2 → SmoothMap Ω_uv ℝ) : Fin 2 → SmoothMap Ω_uv ℝ :=
  xy

/-- `x`-translation canonical characteristic `(x, y) ↦ (1, 0)` (line 190). -/
def hodographTransXSym (_xy : Fin 2 → SmoothMap Ω_uv ℝ) : Fin 2 → SmoothMap Ω_uv ℝ :=
  pair2 1 0

/-- `y`-translation canonical characteristic `(x, y) ↦ (0, 1)` (line 190). -/
def hodographTransYSym (_xy : Fin 2 → SmoothMap Ω_uv ℝ) : Fin 2 → SmoothMap Ω_uv ℝ :=
  pair2 0 1

private def angularDiffOp : MatrixDiffOp Ω_uv 2 :=
  matrixMonomialDiffOp Ω_uv (Pi.single idx0 1)
      (Matrix.of ![![vCoord Ω_uv, 0], ![0, vCoord Ω_uv]]) +
    matrixMonomialDiffOp Ω_uv (Pi.single idx1 1)
      (Matrix.of ![![-uCoord Ω_uv, 0], ![0, -uCoord Ω_uv]])

/-- Intertwining matrix differential operator `M_rot : MatrixDiffOp Ω_uv 2` for the canonical
rotation symmetry `hodographRotationSym`:
`(M_rot r)_0 = v ∂_u r_0 - u ∂_v r_0` and
`(M_rot r)_1 = -(u² - v²) r_0 + v ∂_u r_1 - u ∂_v r_1`. -/
def hodographRotationIntertwiner : MatrixDiffOp Ω_uv 2 :=
  angularDiffOp Ω_uv +
    matrixMonomialDiffOp Ω_uv 0
      (Matrix.of ![![0, 0], ![-(uCoord Ω_uv ^ 2 - vCoord Ω_uv ^ 2), 0]])

private theorem partialDeriv_mul_eq {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (i : Fin n) (f g : SmoothMap Ω ℝ) :
    partialDeriv Ω i (f * g) = f * partialDeriv Ω i g + partialDeriv Ω i f * g := by
  have h := (partialDeriv Ω i).leibniz f g
  simpa only [smul_eq_mul, mul_comm g, add_comm] using h

private theorem partialDeriv_pow_two {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (i : Fin n) (f : SmoothMap Ω ℝ) :
    partialDeriv Ω i (f ^ 2) = 2 * f * partialDeriv Ω i f := by
  rw [sq, partialDeriv_mul_eq]
  ring

private theorem partialDeriv_two {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} (i : Fin n) :
    partialDeriv Ω i 2 = 0 := by
  have h1 : (1 : SmoothMap Ω ℝ) = SmoothMap.const 1 := by ext p; simp
  have h2 : (2 : SmoothMap Ω ℝ) = 1 + 1 := (one_add_one_eq_two).symm
  rw [h2, map_add, h1, partialDeriv_const, add_zero]

private theorem partialDeriv_comm_apply {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (i j : Fin n) (f : SmoothMap Ω ℝ) :
    partialDeriv Ω i (partialDeriv Ω j f) = partialDeriv Ω j (partialDeriv Ω i f) :=
  LinearMap.congr_fun (partialDeriv_comm (Ω := Ω) i j) f

/-- **Theorem (Rotation is an admitted canonical operator of the hodograph system (9))**
(lines 192–197): `hodographRotationSym` satisfies the uniform defining equation
`L (η_rot xy) = M_rot (L xy)` with `M_rot = hodographRotationIntertwiner Ω_uv`. -/
theorem admitsUniformCanonicalOperator_hodographRotation :
    AdmitsUniformCanonicalOperator (hodographOperator bs Ω_uv)
      (hodographRotationSym Ω_uv) := by
  rw [admitsUniformCanonicalOperator_iff]
  refine ⟨hodographRotationIntertwiner Ω_uv, fun xy ↦ ?_⟩
  ext i : 1
  fin_cases i
  · dsimp only
    change (hodographOperator bs Ω_uv).apply (hodographRotationSym Ω_uv xy) idx0 =
      (hodographRotationIntertwiner Ω_uv).apply ((hodographOperator bs Ω_uv).apply xy) idx0
    rw [hodographOperator_apply_zero]
    simp only [hodographRotationIntertwiner, angularDiffOp, MatrixDiffOp.apply_add, Pi.add_apply,
      matrixMonomialDiffOp_apply, multiIndexPartialDeriv_single, multiIndexPartialDeriv_zero,
      pow_one, one_apply_eq_self, Matrix.of_apply, Fin.sum_univ_two,
      hodographOperator_apply_zero, hodographRotationSym, pair2_zero, pair2_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero]
    simp only [Derivation.coeFn_coe, map_sub, map_add, map_neg, partialDeriv_mul_eq,
      partialDeriv_u_uCoord, partialDeriv_v_uCoord, partialDeriv_u_vCoord, partialDeriv_v_vCoord]
    rw [partialDeriv_comm_apply idx1 idx0 (xy idx0), partialDeriv_comm_apply idx0 idx1 (xy idx1)]
    ring
  · dsimp only
    change (hodographOperator bs Ω_uv).apply (hodographRotationSym Ω_uv xy) idx1 =
      (hodographRotationIntertwiner Ω_uv).apply ((hodographOperator bs Ω_uv).apply xy) idx1
    rw [hodographOperator_apply_one]
    simp only [hodographRotationIntertwiner, angularDiffOp, MatrixDiffOp.apply_add, Pi.add_apply,
      matrixMonomialDiffOp_apply, multiIndexPartialDeriv_single, multiIndexPartialDeriv_zero,
      pow_one, one_apply_eq_self, Matrix.of_apply, Fin.sum_univ_two,
      hodographOperator_apply_zero, hodographOperator_apply_one, hodographRotationSym, pair2_zero,
      pair2_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul,
      zero_add, add_zero]
    simp only [Derivation.coeFn_coe, map_sub, map_add, map_neg, partialDeriv_mul_eq,
      partialDeriv_pow_two, partialDeriv_two, partialDeriv_u_uCoord, partialDeriv_v_uCoord,
      partialDeriv_u_vCoord, partialDeriv_v_vCoord]
    rw [partialDeriv_comm_apply idx1 idx0 (xy idx0), partialDeriv_comm_apply idx0 idx1 (xy idx1)]
    have hc_eq :
        vCoord Ω_uv * partialDeriv Ω_uv idx0 (bs.cSqSmoothMap Ω_uv) =
          uCoord Ω_uv * partialDeriv Ω_uv idx1 (bs.cSqSmoothMap Ω_uv) :=
      sub_eq_zero.mp (bs.angularDeriv_cSqSmoothMap_eq_zero Ω_uv)
    linear_combination
      (partialDeriv Ω_uv idx1 (xy idx1) + partialDeriv Ω_uv idx0 (xy idx0)) * hc_eq

/-- Scaling `(x, y) ↦ (x, y)` satisfies the uniform defining equation with `M = 1`. -/
theorem admitsUniformCanonicalOperator_hodographScaling :
    AdmitsUniformCanonicalOperator (hodographOperator bs Ω_uv)
      (hodographScalingSym Ω_uv) :=
  admitsUniformCanonicalOperator_id (hodographOperator bs Ω_uv)

/-- `x`-translation characteristic `(x, y) ↦ (1, 0)` satisfies the uniform defining equation with
`M = 0` since `L(1, 0) = 0`. -/
theorem admitsUniformCanonicalOperator_hodographTransX :
    AdmitsUniformCanonicalOperator (hodographOperator bs Ω_uv)
      (hodographTransXSym Ω_uv) := by
  rw [admitsUniformCanonicalOperator_iff]
  refine ⟨0, fun xy ↦ ?_⟩
  ext i : 1
  rw [MatrixDiffOp.apply_zero]
  fin_cases i
  · dsimp only
    change (hodographOperator bs Ω_uv).apply (hodographTransXSym Ω_uv xy) idx0 = 0
    rw [hodographOperator_apply_zero]
    simp [hodographTransXSym, Derivation.map_one_eq_zero]
  · dsimp only
    change (hodographOperator bs Ω_uv).apply (hodographTransXSym Ω_uv xy) idx1 = 0
    rw [hodographOperator_apply_one]
    simp [hodographTransXSym, Derivation.map_one_eq_zero]

/-- `y`-translation characteristic `(x, y) ↦ (0, 1)` satisfies the uniform defining equation with
`M = 0` since `L(0, 1) = 0`. -/
theorem admitsUniformCanonicalOperator_hodographTransY :
    AdmitsUniformCanonicalOperator (hodographOperator bs Ω_uv)
      (hodographTransYSym Ω_uv) := by
  rw [admitsUniformCanonicalOperator_iff]
  refine ⟨0, fun xy ↦ ?_⟩
  ext i : 1
  rw [MatrixDiffOp.apply_zero]
  fin_cases i
  · dsimp only
    change (hodographOperator bs Ω_uv).apply (hodographTransYSym Ω_uv xy) idx0 = 0
    rw [hodographOperator_apply_zero]
    simp [hodographTransYSym, Derivation.map_one_eq_zero]
  · dsimp only
    change (hodographOperator bs Ω_uv).apply (hodographTransYSym Ω_uv xy) idx1 = 0
    rw [hodographOperator_apply_one]
    simp [hodographTransYSym, Derivation.map_one_eq_zero]

/-- **Equations (10)–(11)** (`\label{E1}`, lines 199–205): Four-parameter family of
hodograph transformations combining rotation (`c₁`), scaling (`c₂`), and translations (`c₃`, `c₄`):
`x̃ = c₁ (-y + v x_u - u x_v) + c₂ x + c₃`,
`ỹ = c₁ (x + v y_u - u y_v) + c₂ y + c₄`. -/
def hodographFourParamSym (c₁ c₂ c₃ c₄ : ℝ)
    (xy : Fin 2 → SmoothMap Ω_uv ℝ) : Fin 2 → SmoothMap Ω_uv ℝ :=
  pair2
    (c₁ • (-xy idx1 + vCoord Ω_uv * partialDeriv Ω_uv idx0 (xy idx0) -
        uCoord Ω_uv * partialDeriv Ω_uv idx1 (xy idx0)) +
      c₂ • xy idx0 + SmoothMap.const c₃)
    (c₁ • (xy idx0 + vCoord Ω_uv * partialDeriv Ω_uv idx0 (xy idx1) -
        uCoord Ω_uv * partialDeriv Ω_uv idx1 (xy idx1)) +
      c₂ • xy idx1 + SmoothMap.const c₄)

@[simp]
theorem hodographFourParamSym_apply_zero (c₁ c₂ c₃ c₄ : ℝ)
    (xy : Fin 2 → SmoothMap Ω_uv ℝ) :
    hodographFourParamSym Ω_uv c₁ c₂ c₃ c₄ xy idx0 =
      c₁ • (-xy idx1 + vCoord Ω_uv * partialDeriv Ω_uv idx0 (xy idx0) -
          uCoord Ω_uv * partialDeriv Ω_uv idx1 (xy idx0)) +
        c₂ • xy idx0 + SmoothMap.const c₃ := by
  rfl

@[simp]
theorem hodographFourParamSym_apply_one (c₁ c₂ c₃ c₄ : ℝ)
    (xy : Fin 2 → SmoothMap Ω_uv ℝ) :
    hodographFourParamSym Ω_uv c₁ c₂ c₃ c₄ xy idx1 =
      c₁ • (xy idx0 + vCoord Ω_uv * partialDeriv Ω_uv idx0 (xy idx1) -
          uCoord Ω_uv * partialDeriv Ω_uv idx1 (xy idx1)) +
        c₂ • xy idx1 + SmoothMap.const c₄ := by
  rfl

/-- Decomposition of `hodographFourParamSym` as the `Fin 4` linear combination of
`hodographRotationSym`, `hodographScalingSym`, `hodographTransXSym`, and `hodographTransYSym`, as
invoked via Proposition 1 on lines 194–204. -/
theorem hodographFourParamSym_eq_linearCombination (c₁ c₂ c₃ c₄ : ℝ) :
    hodographFourParamSym Ω_uv c₁ c₂ c₃ c₄ = fun xy ↦
      ∑ k : Fin 4,
        (![c₁, c₂, c₃, c₄] k) •
          (![hodographRotationSym Ω_uv, hodographScalingSym Ω_uv,
            hodographTransXSym Ω_uv, hodographTransYSym Ω_uv] k xy) := by
  ext xy i p
  rw [Fin.sum_univ_four]
  fin_cases i <;>
    simp [hodographFourParamSym, hodographRotationSym, hodographScalingSym,
      hodographTransXSym, hodographTransYSym, add_assoc]

/-- **Theorem (Equations (10)–(11) form a uniform admitted $L$-symmetry)** (lines 198–205):
For any constants `c₁, c₂, c₃, c₄ ∈ ℝ`, `hodographFourParamSym` satisfies the uniform defining
equation `AdmitsUniformCanonicalOperator` for `hodographOperator bs Ω_uv`, proved directly from
Proposition 1 (`AdmitsUniformCanonicalOperator.linearCombination`). -/
theorem admitsUniformCanonicalOperator_hodographFourParamSym (c₁ c₂ c₃ c₄ : ℝ) :
    AdmitsUniformCanonicalOperator (hodographOperator bs Ω_uv)
      (hodographFourParamSym Ω_uv c₁ c₂ c₃ c₄) := by
  rw [hodographFourParamSym_eq_linearCombination]
  refine AdmitsUniformCanonicalOperator.linearCombination
    ![hodographRotationSym Ω_uv, hodographScalingSym Ω_uv,
      hodographTransXSym Ω_uv, hodographTransYSym Ω_uv]
    ![c₁, c₂, c₃, c₄] fun k ↦ ?_
  fin_cases k
  · exact admitsUniformCanonicalOperator_hodographRotation bs Ω_uv
  · exact admitsUniformCanonicalOperator_hodographScaling bs Ω_uv
  · exact admitsUniformCanonicalOperator_hodographTransX bs Ω_uv
  · exact admitsUniformCanonicalOperator_hodographTransY bs Ω_uv

/-- `hodographFourParamSym` is an `$L$-symmetry` of the hodograph system (9). -/
theorem isLSymmetry_hodographFourParamSym (c₁ c₂ c₃ c₄ : ℝ) :
    IsLSymmetry (hodographOperator bs Ω_uv) (hodographFourParamSym Ω_uv c₁ c₂ c₃ c₄) :=
  (admitsUniformCanonicalOperator_hodographFourParamSym bs Ω_uv c₁ c₂ c₃ c₄).isLSymmetry

/-- Bundled `$L$-symmetry` element in the monoid `LSymmetry (hodographOperator bs Ω_uv)` for
Equations (10)–(11). -/
def hodographFourParamLSymmetry (c₁ c₂ c₃ c₄ : ℝ) :
    LSymmetry (hodographOperator bs Ω_uv) :=
  ⟨hodographFourParamSym Ω_uv c₁ c₂ c₃ c₄,
    isLSymmetry_hodographFourParamSym bs Ω_uv c₁ c₂ c₃ c₄⟩

@[simp]
theorem hodographFourParamLSymmetry_apply (c₁ c₂ c₃ c₄ : ℝ)
    (xy : Fin 2 → SmoothMap Ω_uv ℝ) :
    hodographFourParamLSymmetry bs Ω_uv c₁ c₂ c₃ c₄ xy =
      hodographFourParamSym Ω_uv c₁ c₂ c₃ c₄ xy := by
  rfl

/-- **Second-order composed symmetry** (lines 218–226): Composition in the monoid `LSymmetry` of
`hodographFourParamLSymmetry b₁ b₂ b₃ b₄` with `hodographFourParamLSymmetry c₁ c₂ c₃ c₄`, producing
a second-order `$L$-symmetry` of the hodograph system (9). -/
def hodographSecondOrderLSymmetry (b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ : ℝ) :
    LSymmetry (hodographOperator bs Ω_uv) :=
  hodographFourParamLSymmetry bs Ω_uv b₁ b₂ b₃ b₄ *
    hodographFourParamLSymmetry bs Ω_uv c₁ c₂ c₃ c₄

/-- Second-order composed hodograph symmetry preserves solutions of the hodograph system (9). -/
theorem hodographSecondOrderLSymmetry_mapsTo_solutions (b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ : ℝ)
    {xy : Fin 2 → SmoothMap Ω_uv ℝ}
    (hsol : IsLinearPdeSolution (hodographOperator bs Ω_uv) xy) :
    IsLinearPdeSolution (hodographOperator bs Ω_uv)
      (hodographSecondOrderLSymmetry bs Ω_uv b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ xy) :=
  (hodographSecondOrderLSymmetry bs Ω_uv b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄).isLSymmetry.mapsTo_solutions hsol

/-- **Infinite series of higher-order hodograph symmetries** (lines 227–229): Composing any sequence
`params : ℕ → ℝ × ℝ × ℝ × ℝ` of 4-parameter hodograph symmetries yields an infinite hierarchy of
`$L$-symmetries` of arbitrary order `r : ℕ`. -/
def hodographSymmetrySeries (params : ℕ → ℝ × ℝ × ℝ × ℝ) :
    ℕ → LSymmetry (hodographOperator bs Ω_uv)
  | 0 => 1
  | r + 1 =>
    let (b₁, b₂, b₃, b₄) := params r
    hodographFourParamLSymmetry bs Ω_uv b₁ b₂ b₃ b₄ * hodographSymmetrySeries params r

/-- Every member of the infinite composition series `hodographSymmetrySeries` maps solutions of the
hodograph system (9) to solutions of (9). -/
theorem hodographSymmetrySeries_mapsTo_solutions (params : ℕ → ℝ × ℝ × ℝ × ℝ) (r : ℕ)
    {xy : Fin 2 → SmoothMap Ω_uv ℝ}
    (hsol : IsLinearPdeSolution (hodographOperator bs Ω_uv) xy) :
    IsLinearPdeSolution (hodographOperator bs Ω_uv)
      (hodographSymmetrySeries bs Ω_uv params r xy) :=
  (hodographSymmetrySeries bs Ω_uv params r).isLSymmetry.mapsTo_solutions hsol

end HodographSymmetries

end Papers.arxiv_2405_17973
