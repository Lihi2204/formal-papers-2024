module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supriyo Jana, "Characterization and
   dynamics of certain classes of polynomial vector fields on the torus", arXiv:2401.07843,
   https://arxiv.org/abs/2401.07843, DOI: https://doi.org/10.1016/j.jmaa.2024.128875. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.DarbouxIntegrability.Algebraic
public import PaperLib.Dynamics.Flow.DarbouxIntegrability.FirstIntegrals
public import Papers.arxiv_2401_07843.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Meridian Planes, Geometric Meridians, Extactic Multiplicity, and Algebraic Preliminaries

Meridian planes and geometric meridians on $\mathbb{T}^2_a$, the meridian extactic polynomial and
factor multiplicity, analytic first-integral criteria, and polynomial syzygy lemmas for Supriyo
Jana, *"Characterization and dynamics of certain classes of polynomial vector fields on the torus"*
(`arXiv:2401.07843`, `manuscript_rev2.tex`).

## Main declarations

* `Papers.arxiv_2401_07843.meridianPlanePoly`, `Papers.arxiv_2401_07843.meridianPlaneSet`,
  `Papers.arxiv_2401_07843.IsInvariantMeridianPlane`,
  `Papers.arxiv_2401_07843.IsInvariantMeridianPlaneSet`: invariant meridian planes through the
  `z`-axis.
* `Papers.arxiv_2401_07843.rayMeridian`, `Papers.arxiv_2401_07843.meridianImmersion`,
  `Papers.arxiv_2401_07843.IsMeridian`, `Papers.arxiv_2401_07843.IsInvariantMeridian`:
  geometric meridians on `torusSet a` and their `2π`-periodic trigonometric immersion.
* `Papers.arxiv_2401_07843.meridianExtacticPoly`,
  `Papers.arxiv_2401_07843.extactic_divisibility_subspace`,
  `Papers.arxiv_2401_07843.meridianPlaneMult`: extactic polynomial `ℰ_{⟨x, y⟩}(χ)`, subspace
  extactic divisibility, and well-defined multiplicity of meridian planes.
* `Papers.arxiv_2401_07843.isAnalyticFirstIntegralOn_fin_three_iff`,
  `Papers.arxiv_2401_07843.isCompletelyIntegrable_fin_three_of_pair`,
  `Papers.arxiv_2401_07843.sum_two_poly_eq_zero`,
  `Papers.arxiv_2401_07843.sum_three_poly_eq_zero`: analytic first-integral criteria and binary /
  Koszul polynomial syzygy lemmas.

## Source correspondence

Corresponds to `manuscript_rev2.tex` (`arXiv:2401.07843`,
Section 3):
* Meridians and invariance: L233–236.
* Extactic polynomial, Proposition 3.1 (`\label{extactic-polynomial}`, L255–258), and multiplicity
  (L259–261).
* Definition 3.2 (L262–267), Lemma 3.3 (`\label{sum-2-poly-zero}`, L268–270), and Lemma 3.4
  (`\label{sum-3-poly-zero}`, L271–273).

## Formalization Notes

None.

Developed under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2401_07843

open MvPolynomial
open PaperLib
open PaperLib.MvPolynomial

section Meridians

/-- Linear polynomial `u x + v y` defining a meridian plane through the `z`-axis. -/
noncomputable def meridianPlanePoly (u v : ℝ) : MvPolynomial (Fin 3) ℝ := C u * X 0 + C v * X 1

/-- Definitional expansion of `meridianPlanePoly`. -/
theorem meridianPlanePoly_def (u v : ℝ) : meridianPlanePoly u v = C u * X 0 + C v * X 1 := by rfl

@[simp, grind =]
theorem evalEuclidean_meridianPlanePoly (u v : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    MvPolynomial.evalEuclidean (meridianPlanePoly u v) p = u * p 0 + v * p 1 := by
  simp [meridianPlanePoly_def]

/-- `meridianPlanePoly u v` is nonzero whenever `(u, v) ≠ (0, 0)`. -/
theorem meridianPlanePoly_ne_zero {u v : ℝ} (huv : u ≠ 0 ∨ v ≠ 0) :
    meridianPlanePoly u v ≠ 0 := by
  intro h0
  rcases huv with hu | hv
  · have h := congr_arg (fun q ↦ MvPolynomial.evalEuclidean q !₂[1, 0, 0]) h0
    simp only [evalEuclidean_meridianPlanePoly, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, add_zero, evalEuclidean_zero] at h; exact hu h
  · have h := congr_arg (fun q ↦ MvPolynomial.evalEuclidean q !₂[0, 1, 0]) h0
    simp only [evalEuclidean_meridianPlanePoly, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, mul_one, zero_add, evalEuclidean_zero] at h; exact hv h

/-- `meridianPlanePoly u v` is homogeneous of degree `1`. -/
theorem isHomogeneous_meridianPlanePoly (u v : ℝ) : (meridianPlanePoly u v).IsHomogeneous 1 := by
  rw [meridianPlanePoly_def]
  exact ((isHomogeneous_X ℝ (0 : Fin 3)).C_mul u).add ((isHomogeneous_X ℝ (1 : Fin 3)).C_mul v)

/-- Scaling `(u, v)` by `t` scales `meridianPlanePoly u v` by `C t`. -/
theorem meridianPlanePoly_smul (t u v : ℝ) :
    meridianPlanePoly (t * u) (t * v) = C t * meridianPlanePoly u v := by
  rw [meridianPlanePoly_def, meridianPlanePoly_def]; simp only [map_mul]; ring

/-- The meridian plane `{p ∈ ℝ³ | u p₀ + v p₁ = 0}` containing the `z`-axis. -/
def meridianPlaneSet (u v : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := {p | u * p 0 + v * p 1 = 0}

/-- Definitional expansion of `meridianPlaneSet`. -/
theorem meridianPlaneSet_def (u v : ℝ) :
    meridianPlaneSet u v = {p | u * p 0 + v * p 1 = 0} := by rfl

@[simp, grind =]
theorem mem_meridianPlaneSet_iff {u v : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ meridianPlaneSet u v ↔ u * p 0 + v * p 1 = 0 := by rfl

/-- Two nondegenerate meridian planes coincide if and only if their normal vectors are nonzero
scalar multiples. -/
theorem meridianPlaneSet_eq_iff {u₁ v₁ u₂ v₂ : ℝ} (h₁ : u₁ ≠ 0 ∨ v₁ ≠ 0) (h₂ : u₂ ≠ 0 ∨ v₂ ≠ 0) :
    meridianPlaneSet u₁ v₁ = meridianPlaneSet u₂ v₂ ↔
      ∃ lam : ℝ, lam ≠ 0 ∧ u₂ = lam * u₁ ∧ v₂ = lam * v₁ := by
  constructor
  · intro heq
    have hmem2 : (!₂[-v₁, u₁, 0] : EuclideanSpace ℝ (Fin 3)) ∈ meridianPlaneSet u₂ v₂ :=
      heq ▸ show u₁ * (-v₁) + v₁ * u₁ = 0 by ring
    rw [mem_meridianPlaneSet_iff] at hmem2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hmem2
    have hdet : u₁ * v₂ = u₂ * v₁ := by linarith
    rcases h₁ with hu₁ | hv₁
    · refine ⟨u₂ / u₁, fun h0 ↦ ?_, (div_mul_cancel₀ u₂ hu₁).symm,
        by rw [div_mul_eq_mul_div, ← hdet, mul_div_cancel_left₀ v₂ hu₁]⟩
      have hu₂ : u₂ = 0 := (div_eq_zero_iff.mp h0).resolve_right hu₁
      exact h₂.elim (fun h ↦ h hu₂) (fun h ↦ h ((mul_eq_zero.mp (by rw [hdet, hu₂, zero_mul] :
        u₁ * v₂ = 0)).resolve_left hu₁))
    · refine ⟨v₂ / v₁, fun h0 ↦ ?_,
        by rw [div_mul_eq_mul_div, mul_comm v₂ u₁, hdet, mul_div_cancel_right₀ u₂ hv₁],
        (div_mul_cancel₀ v₂ hv₁).symm⟩
      have hv₂ : v₂ = 0 := (div_eq_zero_iff.mp h0).resolve_right hv₁
      exact h₂.elim (fun h ↦ h ((mul_eq_zero.mp (by rw [← hdet, hv₂, mul_zero] :
        u₂ * v₁ = 0)).resolve_right hv₁)) (fun h ↦ h hv₂)
  · rintro ⟨lam, hlam, rfl, rfl⟩; ext p; simp only [mem_meridianPlaneSet_iff]
    exact ⟨fun h ↦ by linear_combination lam * h, fun h ↦
      (mul_eq_zero.mp (by linear_combination h :
        lam * (u₁ * p 0 + v₁ * p 1) = 0)).resolve_left hlam⟩

/-- Predicate characterizing sets `H ⊆ ℝ³` that are meridian planes `{u x + v y = 0}` with
`(u, v) ≠ (0, 0)`. -/
def IsMeridianPlaneSet (H : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ H = meridianPlaneSet u v

/-- Definitional expansion of `IsMeridianPlaneSet`. -/
theorem isMeridianPlaneSet_def (H : Set (EuclideanSpace ℝ (Fin 3))) :
    IsMeridianPlaneSet H = (∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ H = meridianPlaneSet u v) := by rfl

@[simp, grind =]
theorem isMeridianPlaneSet_iff {H : Set (EuclideanSpace ℝ (Fin 3))} :
    IsMeridianPlaneSet H ↔ ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ H = meridianPlaneSet u v := by rfl

/-- Parameter-level predicate that `{u x + v y = 0}` (`(u, v) ≠ (0, 0)`) is an invariant
meridian plane for `χ`. -/
def IsInvariantMeridianPlane (χ : Fin 3 → MvPolynomial (Fin 3) ℝ) (u v : ℝ) : Prop :=
  (u ≠ 0 ∨ v ≠ 0) ∧ ∃ K, MvPolynomial.HasCofactor χ (meridianPlanePoly u v) K

/-- Definitional expansion of `IsInvariantMeridianPlane`. -/
theorem isInvariantMeridianPlane_def (χ : Fin 3 → MvPolynomial (Fin 3) ℝ) (u v : ℝ) :
    IsInvariantMeridianPlane χ u v =
      ((u ≠ 0 ∨ v ≠ 0) ∧ ∃ K, MvPolynomial.HasCofactor χ (meridianPlanePoly u v) K) := by rfl

@[simp, grind =]
theorem isInvariantMeridianPlane_iff {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} {u v : ℝ} :
    IsInvariantMeridianPlane χ u v ↔
      (u ≠ 0 ∨ v ≠ 0) ∧ ∃ K, MvPolynomial.HasCofactor χ (meridianPlanePoly u v) K := by rfl

/-- Scaling `(u, v)` by a nonzero scalar preserves `IsInvariantMeridianPlane`. -/
theorem IsInvariantMeridianPlane.smul {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} {u v lam : ℝ}
    (hlam : lam ≠ 0) (h : IsInvariantMeridianPlane χ u v) :
    IsInvariantMeridianPlane χ (lam * u) (lam * v) := by
  obtain ⟨huv, K, hK⟩ := h
  refine ⟨huv.elim (fun hu ↦ Or.inl (mul_ne_zero hlam hu))
    (fun hv ↦ Or.inr (mul_ne_zero hlam hv)), K, ?_⟩
  rw [MvPolynomial.hasCofactor_iff, meridianPlanePoly_smul, C_mul', Derivation.map_smul,
    MvPolynomial.hasCofactor_iff.mp hK]
  simp only [Algebra.smul_def]; ring

/-- Set-level predicate that `H ⊆ ℝ³` is an invariant meridian plane for `χ`. -/
def IsInvariantMeridianPlaneSet (χ : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (H : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ u v : ℝ, IsInvariantMeridianPlane χ u v ∧ H = meridianPlaneSet u v

/-- Definitional expansion of `IsInvariantMeridianPlaneSet`. -/
theorem isInvariantMeridianPlaneSet_def (χ : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (H : Set (EuclideanSpace ℝ (Fin 3))) :
    IsInvariantMeridianPlaneSet χ H =
      (∃ u v : ℝ, IsInvariantMeridianPlane χ u v ∧ H = meridianPlaneSet u v) := by rfl

@[simp, grind =]
theorem isInvariantMeridianPlaneSet_iff {χ : Fin 3 → MvPolynomial (Fin 3) ℝ}
    {H : Set (EuclideanSpace ℝ (Fin 3))} :
    IsInvariantMeridianPlaneSet χ H ↔
      ∃ u v : ℝ, IsInvariantMeridianPlane χ u v ∧ H = meridianPlaneSet u v := by rfl

/-- A concrete meridian plane `meridianPlaneSet u v` is invariant if and only if `(u, v)`
satisfies `IsInvariantMeridianPlane`. -/
theorem isInvariantMeridianPlaneSet_meridianPlaneSet_iff
    {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} {u v : ℝ} (huv : u ≠ 0 ∨ v ≠ 0) :
    IsInvariantMeridianPlaneSet χ (meridianPlaneSet u v) ↔ IsInvariantMeridianPlane χ u v := by
  constructor
  · rintro ⟨u', v', hinv', heq⟩
    obtain ⟨lam, hlam, hu', hv'⟩ := (meridianPlaneSet_eq_iff huv hinv'.1).mp heq
    have hs := hinv'.smul (lam := lam⁻¹) (inv_ne_zero hlam)
    rwa [hu', hv', inv_mul_cancel_left₀ hlam, inv_mul_cancel_left₀ hlam] at hs
  · exact fun h ↦ ⟨u, v, h, rfl⟩

/-- The single geometric ray meridian on `torusSet a` in direction `(c, s)`. -/
def rayMeridian (a c s : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p ∈ torusSet a | ∃ r > 0, p 0 = r * c ∧ p 1 = r * s}

/-- Definitional expansion of `rayMeridian`. -/
theorem rayMeridian_def (a c s : ℝ) :
    rayMeridian a c s = {p ∈ torusSet a | ∃ r > 0, p 0 = r * c ∧ p 1 = r * s} := by rfl

@[simp, grind =]
theorem mem_rayMeridian_iff {a c s : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ rayMeridian a c s ↔ p ∈ torusSet a ∧ ∃ r > 0, p 0 = r * c ∧ p 1 = r * s := by rfl

/-- Canonical `2π`-periodic immersion parameterizing the geometric meridian `rayMeridian a c s`. -/
noncomputable def meridianImmersion (a c s φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sqrt (a ^ 2 + Real.cos φ) * c, Real.sqrt (a ^ 2 + Real.cos φ) * s, Real.sin φ]

/-- Definitional expansion of `meridianImmersion`. -/
theorem meridianImmersion_def (a c s φ : ℝ) :
    meridianImmersion a c s φ =
      !₂[Real.sqrt (a ^ 2 + Real.cos φ) * c,
        Real.sqrt (a ^ 2 + Real.cos φ) * s, Real.sin φ] := by rfl

@[simp, grind =]
theorem meridianImmersion_zero (a c s φ : ℝ) :
    meridianImmersion a c s φ 0 = Real.sqrt (a ^ 2 + Real.cos φ) * c := by rfl

@[simp, grind =]
theorem meridianImmersion_one (a c s φ : ℝ) :
    meridianImmersion a c s φ 1 = Real.sqrt (a ^ 2 + Real.cos φ) * s := by rfl

@[simp, grind =]
theorem meridianImmersion_two (a c s φ : ℝ) :
    meridianImmersion a c s φ 2 = Real.sin φ := by rfl

/-- For `1 < a` and unit direction `(c, s)` (`c² + s² = 1`), the range of `meridianImmersion a c s`
equals `rayMeridian a c s`. -/
theorem range_meridianImmersion_eq_rayMeridian {a c s : ℝ} (ha : 1 < a) (hcs : c ^ 2 + s ^ 2 = 1) :
    Set.range (meridianImmersion a c s) = rayMeridian a c s := by
  ext p; simp only [Set.mem_range, mem_rayMeridian_iff, mem_torusSet_iff]
  constructor
  · rintro ⟨φ, rfl⟩
    have hpos : 0 < a ^ 2 + Real.cos φ := by nlinarith [Real.neg_one_le_cos φ]
    refine ⟨?_, Real.sqrt (a ^ 2 + Real.cos φ), Real.sqrt_pos.mpr hpos, by simp, by simp⟩
    simp only [meridianImmersion_zero, meridianImmersion_one, meridianImmersion_two]
    have hrad : (Real.sqrt (a ^ 2 + Real.cos φ) * c) ^ 2 +
        (Real.sqrt (a ^ 2 + Real.cos φ) * s) ^ 2 = a ^ 2 + Real.cos φ := by
      calc _ = Real.sqrt (a ^ 2 + Real.cos φ) ^ 2 * (c ^ 2 + s ^ 2) := by ring
        _ = a ^ 2 + Real.cos φ := by rw [Real.sq_sqrt hpos.le, hcs, mul_one]
    rw [hrad]; linarith [Real.cos_sq_add_sin_sq φ]
  · rintro ⟨hpT, r, hr, hp0, hp1⟩
    have hrad : p 0 ^ 2 + p 1 ^ 2 = r ^ 2 := by
      calc p 0 ^ 2 + p 1 ^ 2 = r ^ 2 * (c ^ 2 + s ^ 2) := by rw [hp0, hp1]; ring
        _ = r ^ 2 := by rw [hcs, mul_one]
    let z : ℂ := ⟨r ^ 2 - a ^ 2, p 2⟩
    have hnorm : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_mk]
        change (r ^ 2 - a ^ 2) * (r ^ 2 - a ^ 2) + p 2 * p 2 = 1; nlinarith [hpT, hrad]
      exact (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp (by simpa using hsq)
    have hz_ne : z ≠ 0 := fun hz ↦ by rw [hz, norm_zero] at hnorm; norm_num at hnorm
    have hcos : Real.cos z.arg = r ^ 2 - a ^ 2 := by
      have h := Complex.cos_arg hz_ne; rwa [hnorm, div_one] at h
    have hsin : Real.sin z.arg = p 2 := by
      have h := Complex.sin_arg z; rwa [hnorm, div_one] at h
    refine ⟨z.arg, ?_⟩; ext i; fin_cases i
    · simp [hcos, Real.sqrt_sq hr.le, hp0]
    · simp [hcos, Real.sqrt_sq hr.le, hp1]
    · simp [hsin]

/-- A subset `M ⊆ ℝ³` is a geometric meridian on `torusSet a` if `M = rayMeridian a c s` for some
unit vector `(c, s)`. -/
def IsMeridian (a : ℝ) (M : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ M = rayMeridian a c s

/-- Definitional expansion of `IsMeridian`. -/
theorem isMeridian_def (a : ℝ) (M : Set (EuclideanSpace ℝ (Fin 3))) :
    IsMeridian a M = (∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ M = rayMeridian a c s) := by rfl

@[simp, grind =]
theorem isMeridian_iff {a : ℝ} {M : Set (EuclideanSpace ℝ (Fin 3))} :
    IsMeridian a M ↔ ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ M = rayMeridian a c s := by rfl

/-- For `1 < a`, unit direction pairs determine distinct ray meridians. -/
theorem rayMeridian_inj {a c₁ s₁ c₂ s₂ : ℝ} (ha : 1 < a) (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1) (heq : rayMeridian a c₁ s₁ = rayMeridian a c₂ s₂) :
    c₁ = c₂ ∧ s₁ = s₂ := by
  have hp1 : (!₂[a * c₁, a * s₁, 1] : EuclideanSpace ℝ (Fin 3)) ∈ rayMeridian a c₁ s₁ := by
    refine ⟨?_, a, by linarith, rfl, rfl⟩
    rw [mem_torusSet_iff]
    change ((a * c₁) ^ 2 + (a * s₁) ^ 2 - a ^ 2) ^ 2 + (1 : ℝ) ^ 2 - 1 = 0
    have hcs : (a * c₁) ^ 2 + (a * s₁) ^ 2 = a ^ 2 := by
      calc _ = a ^ 2 * (c₁ ^ 2 + s₁ ^ 2) := by ring
        _ = a ^ 2 := by rw [h₁, mul_one]
    rw [hcs]; norm_num
  obtain ⟨_, r, hr, hr0, hr1⟩ := heq ▸ hp1
  change a * c₁ = r * c₂ at hr0; change a * s₁ = r * s₂ at hr1
  have hr_sq : r ^ 2 = a ^ 2 := by
    calc r ^ 2 = r ^ 2 * (c₂ ^ 2 + s₂ ^ 2) := by rw [h₂, mul_one]
      _ = (r * c₂) ^ 2 + (r * s₂) ^ 2 := by ring
      _ = (a * c₁) ^ 2 + (a * s₁) ^ 2 := by rw [← hr0, ← hr1]
      _ = a ^ 2 * (c₁ ^ 2 + s₁ ^ 2) := by ring
      _ = a ^ 2 := by rw [h₁, mul_one]
  have hra : r = a := (sq_eq_sq₀ hr.le (by linarith)).mp hr_sq
  rw [hra] at hr0 hr1
  exact ⟨mul_left_cancel₀ (by linarith) hr0, mul_left_cancel₀ (by linarith) hr1⟩

private lemma plane_ray_coord_solve {u v d r x y : ℝ} (hd : d ≠ 0) (hd2 : d ^ 2 = u ^ 2 + v ^ 2)
    (h1 : u * x + v * y = 0) (h2 : -v * x + u * y = d * r) :
    x = r * (-v / d) ∧ y = r * (u / d) := by
  refine ⟨mul_left_cancel₀ hd (mul_left_cancel₀ hd ?_),
    mul_left_cancel₀ hd (mul_left_cancel₀ hd ?_)⟩
  · have hc : d * (d * x) = u * (u * x + v * y) - v * (-v * x + u * y) := by
      rw [← mul_assoc, ← pow_two, hd2]; ring
    rw [h1, h2] at hc; rw [hc]; field_simp [hd]; ring
  · have hc : d * (d * y) = v * (u * x + v * y) + u * (-v * x + u * y) := by
      rw [← mul_assoc, ← pow_two, hd2]; ring
    rw [h1, h2] at hc; rw [hc]; field_simp [hd]; ring

/-- For `1 < a` and `(u, v) ≠ (0, 0)`, the intersection of `meridianPlaneSet u v` with `torusSet a`
decomposes as the union of two opposite ray meridians. -/
theorem meridianPlaneSet_inter_torusSet_eq_union {a u v : ℝ} (ha : 1 < a) (huv : u ≠ 0 ∨ v ≠ 0) :
    meridianPlaneSet u v ∩ torusSet a =
      rayMeridian a (-v / Real.sqrt (u ^ 2 + v ^ 2)) (u / Real.sqrt (u ^ 2 + v ^ 2)) ∪
        rayMeridian a (v / Real.sqrt (u ^ 2 + v ^ 2)) (-u / Real.sqrt (u ^ 2 + v ^ 2)) := by
  set d : ℝ := Real.sqrt (u ^ 2 + v ^ 2)
  have hsq_pos : 0 < u ^ 2 + v ^ 2 := huv.elim
    (fun hu ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg v))
    (fun hv ↦ add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero hv))
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hsq_pos
  have hd_sq : d ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt hsq_pos.le
  ext p; simp only [Set.mem_inter_iff, mem_meridianPlaneSet_iff, Set.mem_union, mem_rayMeridian_iff]
  constructor
  · rintro ⟨hplane, hpT⟩
    have hrad_pos : 0 < p 0 ^ 2 + p 1 ^ 2 := radSq_pos_of_mem_torusSet ha hpT
    set r : ℝ := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hrad_pos
    have hr_sq : r ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt hrad_pos.le
    have hcross : (-v * p 0 + u * p 1) ^ 2 = (d * r) ^ 2 := by
      calc (-v * p 0 + u * p 1) ^ 2
          = (u * p 0 + v * p 1) ^ 2 + (-v * p 0 + u * p 1) ^ 2 := by rw [hplane]; ring
        _ = (u ^ 2 + v ^ 2) * (p 0 ^ 2 + p 1 ^ 2) := by ring
        _ = (d * r) ^ 2 := by rw [← hd_sq, ← hr_sq]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcross with hplus | hminus
    · obtain ⟨hx, hy⟩ := plane_ray_coord_solve hd_pos.ne' hd_sq hplane hplus
      exact Or.inl ⟨hpT, r, hr_pos, hx, hy⟩
    · obtain ⟨hx, hy⟩ := plane_ray_coord_solve hd_pos.ne' hd_sq hplane
        (by linarith : -v * p 0 + u * p 1 = d * (-r))
      exact Or.inr ⟨hpT, r, hr_pos, by rw [hx]; ring, by rw [hy]; ring⟩
  · rintro (⟨hpT, r, _, hp0, hp1⟩ | ⟨hpT, r, _, hp0, hp1⟩)
    · exact ⟨by rw [hp0, hp1]; ring, hpT⟩
    · exact ⟨by rw [hp0, hp1]; ring, hpT⟩

/-- A subset `M ⊆ ℝ³` is an invariant meridian of `χ` on `torusSet a` if it is one of the two ray
meridians cut out by an invariant meridian plane of `χ`. -/
def IsInvariantMeridian (a : ℝ) (χ : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (M : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ u v : ℝ, IsInvariantMeridianPlane χ u v ∧
    (M = rayMeridian a (-v / Real.sqrt (u ^ 2 + v ^ 2)) (u / Real.sqrt (u ^ 2 + v ^ 2)) ∨
      M = rayMeridian a (v / Real.sqrt (u ^ 2 + v ^ 2)) (-u / Real.sqrt (u ^ 2 + v ^ 2)))

/-- Definitional expansion of `IsInvariantMeridian`. -/
theorem isInvariantMeridian_def (a : ℝ) (χ : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (M : Set (EuclideanSpace ℝ (Fin 3))) :
    IsInvariantMeridian a χ M =
      (∃ u v : ℝ, IsInvariantMeridianPlane χ u v ∧
        (M = rayMeridian a (-v / Real.sqrt (u ^ 2 + v ^ 2)) (u / Real.sqrt (u ^ 2 + v ^ 2)) ∨
          M = rayMeridian a (v / Real.sqrt (u ^ 2 + v ^ 2)) (-u / Real.sqrt (u ^ 2 + v ^ 2)))) :=
  by rfl

@[simp, grind =]
theorem isInvariantMeridian_iff {a : ℝ} {χ : Fin 3 → MvPolynomial (Fin 3) ℝ}
    {M : Set (EuclideanSpace ℝ (Fin 3))} :
    IsInvariantMeridian a χ M ↔
      ∃ u v : ℝ, IsInvariantMeridianPlane χ u v ∧
        (M = rayMeridian a (-v / Real.sqrt (u ^ 2 + v ^ 2)) (u / Real.sqrt (u ^ 2 + v ^ 2)) ∨
          M = rayMeridian a (v / Real.sqrt (u ^ 2 + v ^ 2)) (-u / Real.sqrt (u ^ 2 + v ^ 2))) :=
  by rfl

/-- For `1 < a` and a unit vector `(c, s)`, the ray meridian `rayMeridian a c s` is invariant under
`χ` if and only if the meridian plane `-s x + c y = 0` is invariant under `χ`. -/
theorem isInvariantMeridian_rayMeridian_iff {a c s : ℝ} {χ : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (ha : 1 < a) (hcs : c ^ 2 + s ^ 2 = 1) :
    IsInvariantMeridian a χ (rayMeridian a c s) ↔ IsInvariantMeridianPlane χ (-s) c := by
  constructor
  · rintro ⟨u, v, hinv, hM | hM⟩
    · set d := Real.sqrt (u ^ 2 + v ^ 2)
      have hsq : 0 < u ^ 2 + v ^ 2 := hinv.1.elim
        (fun hu ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg v))
        (fun hv ↦ add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero hv))
      have hd_pos : 0 < d := Real.sqrt_pos.mpr hsq
      have hnorm : (-v / d) ^ 2 + (u / d) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hsq.le,
          show (-v) ^ 2 + u ^ 2 = u ^ 2 + v ^ 2 by ring, div_self hsq.ne']
      obtain ⟨hc, hs⟩ := rayMeridian_inj ha hcs hnorm hM
      have hsmul := hinv.smul (lam := -d⁻¹) (neg_ne_zero.mpr (inv_ne_zero hd_pos.ne'))
      rwa [show -d⁻¹ * u = -s by rw [hs]; field_simp [hd_pos.ne'],
        show -d⁻¹ * v = c by rw [hc]; field_simp [hd_pos.ne']] at hsmul
    · set d := Real.sqrt (u ^ 2 + v ^ 2)
      have hsq : 0 < u ^ 2 + v ^ 2 := hinv.1.elim
        (fun hu ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg v))
        (fun hv ↦ add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero hv))
      have hd_pos : 0 < d := Real.sqrt_pos.mpr hsq
      have hnorm : (v / d) ^ 2 + (-u / d) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hsq.le,
          show v ^ 2 + (-u) ^ 2 = u ^ 2 + v ^ 2 by ring, div_self hsq.ne']
      obtain ⟨hc, hs⟩ := rayMeridian_inj ha hcs hnorm hM
      have hsmul := hinv.smul (lam := d⁻¹) (inv_ne_zero hd_pos.ne')
      rwa [show d⁻¹ * u = -s by rw [hs]; field_simp [hd_pos.ne'],
        show d⁻¹ * v = c by rw [hc]; field_simp [hd_pos.ne']] at hsmul
  · intro hinv; refine ⟨-s, c, hinv, Or.inr ?_⟩
    rw [show (-s) ^ 2 + c ^ 2 = 1 by linarith [hcs], Real.sqrt_one]; simp

/-- The extactic polynomial `ℰ_{⟨x, y⟩}(χ)` of `χ` associated with the meridian subspace
`⟨x, y⟩`. -/
noncomputable def meridianExtacticPoly (χ : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.extacticPoly χ ![X 0, X 1]

/-- Definitional expansion of `meridianExtacticPoly`. -/
theorem meridianExtacticPoly_def (χ : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    meridianExtacticPoly χ = MvPolynomial.extacticPoly χ ![X 0, X 1] := by rfl

@[simp, grind =]
theorem meridianExtacticPoly_eq (χ : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    meridianExtacticPoly χ = X 0 * χ 1 - X 1 * χ 0 := by
  rw [meridianExtacticPoly_def, MvPolynomial.extacticPoly_fin_two]; simp

/-- Extactic divisibility theorem on an arbitrary finite-dimensional subspace `W` with basis `b`:
any invariant algebraic hypersurface `f ∈ W` divides the extactic polynomial of `χ` with respect to
`b`. -/
theorem extactic_divisibility_subspace {n m : ℕ} (χ : Fin n → MvPolynomial (Fin n) ℝ)
    {W : Submodule ℝ (MvPolynomial (Fin n) ℝ)} (b : Module.Basis (Fin m) ℝ W)
    {f : MvPolynomial (Fin n) ℝ} (hfW : f ∈ W)
    (hinv : MvPolynomial.IsInvariantAlgHypersurface χ f) :
    f ∣ MvPolynomial.extacticPoly χ (fun j ↦ (b j : MvPolynomial (Fin n) ℝ)) :=
  MvPolynomial.dvd_extacticPoly_of_hasCofactor χ b hfW hinv.ne_zero
    (Exists.choose_spec (MvPolynomial.isInvariantAlgHypersurface_iff.mp hinv).2)

/-- Every invariant meridian plane polynomial `u x + v y` divides `meridianExtacticPoly χ`. -/
theorem meridianPlanePoly_dvd_meridianExtacticPoly {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} {u v : ℝ}
    (hinv : IsInvariantMeridianPlane χ u v) :
    meridianPlanePoly u v ∣ meridianExtacticPoly χ := by
  let vbasis : Fin 2 → MvPolynomial (Fin 3) ℝ := ![X 0, X 1]
  have hlin : LinearIndependent ℝ vbasis := by
    rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
    · have hc := congr_arg (eval ![1, 0, 0]) hg; simpa [vbasis, Fin.sum_univ_two] using hc
    · have hc := congr_arg (eval ![0, 1, 0]) hg; simpa [vbasis, Fin.sum_univ_two] using hc
  let b : Module.Basis (Fin 2) ℝ (Submodule.span ℝ (Set.range vbasis)) := Module.Basis.span hlin
  have hb : (fun j ↦ (b j : MvPolynomial (Fin 3) ℝ)) = vbasis :=
    funext fun j ↦ congr_arg Subtype.val (Module.Basis.span_apply hlin j)
  have hfW : meridianPlanePoly u v ∈ Submodule.span ℝ (Set.range vbasis) := by
    rw [meridianPlanePoly_def, C_mul', C_mul']
    exact Submodule.add_mem _ (Submodule.smul_mem _ u (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ v (Submodule.subset_span ⟨1, rfl⟩))
  rw [meridianExtacticPoly_def]
  change meridianPlanePoly u v ∣ MvPolynomial.extacticPoly χ vbasis
  rw [← hb]
  exact MvPolynomial.dvd_extacticPoly_of_hasCofactor χ b hfW
    (meridianPlanePoly_ne_zero hinv.1) (Exists.choose_spec hinv.2)

/-- For any nonzero polynomial `E`, sufficiently high powers of `meridianPlanePoly u v` fail to
divide `E`. -/
theorem exists_not_meridianPlanePoly_pow_dvd (u v : ℝ) {E : MvPolynomial (Fin 3) ℝ}
    (hE : E ≠ 0) : ∃ k : ℕ, ¬ meridianPlanePoly u v ^ (k + 1) ∣ E := by
  refine ⟨E.totalDegree, fun hdvd ↦ hE ?_⟩
  have hhom : (meridianPlanePoly u v ^ (E.totalDegree + 1)).IsHomogeneous (E.totalDegree + 1) := by
    simpa using (isHomogeneous_meridianPlanePoly u v).pow (E.totalDegree + 1)
  rw [← sum_homogeneousComponent E]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  exact MvPolynomial.homogeneousComponent_eq_zero_of_isHomogeneous_dvd hhom hdvd hk

/-- Multiplicity of the linear factor `u x + v y` in a polynomial `E` (`0` if `E = 0` or
`u = v = 0`). -/
noncomputable def meridianFactorMult (u v : ℝ) (E : MvPolynomial (Fin 3) ℝ) : ℕ := by
  classical
  exact if hE : E = 0 then 0
    else if u ≠ 0 ∨ v ≠ 0 then
      Nat.find (exists_not_meridianPlanePoly_pow_dvd u v hE)
    else 0

/-- Definitional expansion of `meridianFactorMult`. -/
theorem meridianFactorMult_def (u v : ℝ) (E : MvPolynomial (Fin 3) ℝ) :
    meridianFactorMult u v E = by
      classical
      exact if hE : E = 0 then 0
        else if u ≠ 0 ∨ v ≠ 0 then
          Nat.find (exists_not_meridianPlanePoly_pow_dvd u v hE)
        else 0 := by rfl

@[simp, grind =]
theorem meridianFactorMult_zero (u v : ℝ) : meridianFactorMult u v 0 = 0 := by
  classical
  simp [meridianFactorMult_def]

/-- `(u x + v y) ^ meridianFactorMult u v E` always divides `E`. -/
theorem pow_meridianFactorMult_dvd (u v : ℝ) (E : MvPolynomial (Fin 3) ℝ) :
    meridianPlanePoly u v ^ meridianFactorMult u v E ∣ E := by
  classical
  rw [meridianFactorMult_def]; split_ifs with hE huv
  · simp [hE]
  · rcases hk : Nat.find (exists_not_meridianPlanePoly_pow_dvd u v hE) with _ | m
    · simp
    · by_contra hndvd
      have hle := Nat.find_min' (exists_not_meridianPlanePoly_pow_dvd u v hE) hndvd; omega
  · simp

/-- For `E ≠ 0` and `(u, v) ≠ (0, 0)`, `(u x + v y) ^ (meridianFactorMult u v E + 1)` does not
divide `E`. -/
theorem not_pow_succ_meridianFactorMult_dvd {u v : ℝ} {E : MvPolynomial (Fin 3) ℝ}
    (hE : E ≠ 0) (huv : u ≠ 0 ∨ v ≠ 0) :
    ¬ meridianPlanePoly u v ^ (meridianFactorMult u v E + 1) ∣ E := by
  classical
  rw [meridianFactorMult_def, dite_eq_right hE, ite_eq_left_iff.mpr fun h ↦ absurd huv h]
  exact Nat.find_spec (exists_not_meridianPlanePoly_pow_dvd u v hE)

/-- `meridianFactorMult` is invariant under nonzero scalar rescaling of `(u, v)`. -/
theorem meridianFactorMult_smul {lam u v : ℝ} (hlam : lam ≠ 0) (E : MvPolynomial (Fin 3) ℝ) :
    meridianFactorMult (lam * u) (lam * v) E = meridianFactorMult u v E := by
  classical
  by_cases hE : E = 0
  · simp [hE]
  · have hdvd_iff : ∀ k : ℕ,
        meridianPlanePoly (lam * u) (lam * v) ^ k ∣ E ↔ meridianPlanePoly u v ^ k ∣ E := by
      intro k; rw [meridianPlanePoly_smul, mul_pow]
      refine ⟨fun ⟨Q, hQ⟩ ↦ ⟨C lam ^ k * Q, by rw [hQ]; ring⟩,
        fun ⟨Q, hQ⟩ ↦ ⟨C lam⁻¹ ^ k * Q, ?_⟩⟩
      have hinv : (C lam : MvPolynomial (Fin 3) ℝ) ^ k * C lam⁻¹ ^ k = 1 := by
        rw [← mul_pow, ← map_mul, mul_inv_cancel₀ hlam, map_one, one_pow]
      calc E = (C lam ^ k * C lam⁻¹ ^ k) * E := by rw [hinv, one_mul]
        _ = C lam ^ k * (meridianPlanePoly u v ^ k) * (C lam⁻¹ ^ k * Q) := by rw [hQ]; ring
    rw [meridianFactorMult_def, meridianFactorMult_def, dite_eq_right hE, dite_eq_right hE]
    split_ifs with huv' huv1 huv2
    · exact le_antisymm
        (Nat.find_min' _ (mt (hdvd_iff _).mp
          (Nat.find_spec (exists_not_meridianPlanePoly_pow_dvd u v hE))))
        (Nat.find_min' _ (mt (hdvd_iff _).mpr
          (Nat.find_spec (exists_not_meridianPlanePoly_pow_dvd (lam * u) (lam * v) hE))))
    · exfalso; exact huv1 (Or.imp right_ne_zero_of_mul right_ne_zero_of_mul huv')
    · exfalso; exact huv' (Or.imp (mul_ne_zero hlam) (mul_ne_zero hlam) huv2)
    · rfl

/-- Multiplicity of a meridian plane `H` with respect to `χ` in `meridianExtacticPoly χ` (`0` if
`H` is not a meridian plane or `meridianExtacticPoly χ = 0`). -/
noncomputable def meridianPlaneMult (χ : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (H : Set (EuclideanSpace ℝ (Fin 3))) : ℕ := by
  classical
  exact if h : ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ H = meridianPlaneSet u v then
    meridianFactorMult h.choose h.choose_spec.choose (meridianExtacticPoly χ)
  else 0

/-- Definitional expansion of `meridianPlaneMult`. -/
theorem meridianPlaneMult_def (χ : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (H : Set (EuclideanSpace ℝ (Fin 3))) :
    meridianPlaneMult χ H = by
      classical
      exact if h : ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ H = meridianPlaneSet u v then
        meridianFactorMult h.choose h.choose_spec.choose (meridianExtacticPoly χ)
      else 0 := by rfl

@[simp, grind =]
theorem meridianPlaneMult_meridianPlaneSet {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} {u v : ℝ}
    (huv : u ≠ 0 ∨ v ≠ 0) :
    meridianPlaneMult χ (meridianPlaneSet u v) =
      meridianFactorMult u v (meridianExtacticPoly χ) := by
  classical
  have hmem : ∃ u' v' : ℝ, (u' ≠ 0 ∨ v' ≠ 0) ∧ meridianPlaneSet u v = meridianPlaneSet u' v' :=
    ⟨u, v, huv, rfl⟩
  rw [meridianPlaneMult_def, dite_eq_left hmem]
  have hspec := hmem.choose_spec.choose_spec
  obtain ⟨lam, hlam, hu, hv⟩ := (meridianPlaneSet_eq_iff huv hspec.1).mp hspec.2
  have hcongr : ∀ a b : ℝ, a = lam * u → b = lam * v →
      meridianFactorMult a b (meridianExtacticPoly χ) =
        meridianFactorMult u v (meridianExtacticPoly χ) := by
    rintro _ _ rfl rfl; exact meridianFactorMult_smul hlam _
  exact hcongr _ _ hu hv

/-- When `meridianExtacticPoly χ ≠ 0`, any invariant meridian plane has multiplicity at least `1`.
-/
theorem one_le_meridianPlaneMult_of_isInvariant {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} {u v : ℝ}
    (hE : meridianExtacticPoly χ ≠ 0) (hinv : IsInvariantMeridianPlane χ u v) :
    1 ≤ meridianPlaneMult χ (meridianPlaneSet u v) := by
  rw [meridianPlaneMult_meridianPlaneSet hinv.1]
  by_contra! hlt
  have hnd := not_pow_succ_meridianFactorMult_dvd hE hinv.1
  rw [show meridianFactorMult u v (meridianExtacticPoly χ) = 0 by omega, zero_add, pow_one] at hnd
  exact hnd (meridianPlanePoly_dvd_meridianExtacticPoly hinv)

/-- Analytic first integral criterion specialized to polynomial vector fields in `ℝ³`. -/
theorem isAnalyticFirstIntegralOn_fin_three_iff {χ : Fin 3 → MvPolynomial (Fin 3) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))} {H : EuclideanSpace ℝ (Fin 3) → ℝ} (hU : IsOpen U) :
    Dynamics.IsAnalyticFirstIntegralOn (MvPolynomial.realPolyVecField χ) U H ↔
      AnalyticOnNhd ℝ H U ∧ (¬ ∃ c : ℝ, ∀ x ∈ U, H x = c) ∧
        ∀ x ∈ U, fderiv ℝ H x (MvPolynomial.realPolyVecField χ x) = 0 :=
  MvPolynomial.isAnalyticFirstIntegralOn_realPolyVecField_iff hU

/-- Complete integrability of a polynomial vector field in `ℝ³` from two analytic first integrals
on a dense open set `U` whose Fréchet derivatives are linearly independent everywhere on `U`. -/
theorem isCompletelyIntegrable_fin_three_of_pair {χ : Fin 3 → MvPolynomial (Fin 3) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU_open : IsOpen U) (hU_dense : Dense U)
    {H₀ H₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h₀ : Dynamics.IsAnalyticFirstIntegralOn (MvPolynomial.realPolyVecField χ) U H₀)
    (h₁ : Dynamics.IsAnalyticFirstIntegralOn (MvPolynomial.realPolyVecField χ) U H₁)
    (hlin : ∀ x ∈ U, LinearIndependent ℝ ![fderiv ℝ H₀ x, fderiv ℝ H₁ x]) :
    Dynamics.IsCompletelyIntegrable (MvPolynomial.realPolyVecField χ) := by
  rw [Dynamics.isCompletelyIntegrable_iff]
  refine ⟨by decide, U, hU_open, hU_dense, ![H₀, H₁], fun k ↦ ?_, fun x hx ↦ ?_⟩
  · fin_cases k
    · exact h₀
    · exact h₁
  · convert hlin x hx using 1; funext k; fin_cases k <;> rfl

/-- Binary coprime polynomial syzygy lemma on `MvPolynomial (Fin n) ℝ`. -/
theorem sum_two_poly_eq_zero {n : ℕ} {Q₁ Q₂ R₁ R₂ : MvPolynomial (Fin n) ℝ}
    (hrel : IsRelPrime R₁ R₂) (hsum : Q₁ * R₁ + Q₂ * R₂ = 0) :
    ∃ A : MvPolynomial (Fin n) ℝ, Q₁ = A * R₂ ∧ Q₂ = -A * R₁ :=
  MvPolynomial.exists_eq_mul_of_mul_add_mul_eq_zero hrel hsum

/-- Ternary Koszul syzygy lemma on `MvPolynomial (Fin 3) ℝ`. -/
theorem sum_three_poly_eq_zero {Q₁ Q₂ Q₃ : MvPolynomial (Fin 3) ℝ}
    (hsum : Q₁ * X 0 + Q₂ * X 1 + Q₃ * X 2 = 0) :
    ∃ A B C : MvPolynomial (Fin 3) ℝ,
      Q₁ = A * X 1 + B * X 2 ∧ Q₂ = -A * X 0 + C * X 2 ∧ Q₃ = -B * X 0 - C * X 1 :=
  MvPolynomial.exists_koszul_fin_three hsum

end Meridians

end Papers.arxiv_2401_07843
