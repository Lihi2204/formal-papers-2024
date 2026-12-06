module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejian Li, John R. Singler, Xiaoming He,
   "Incremental data compression for PDE-constrained optimization with a data assimilation
   application", arXiv:2404.09323, https://arxiv.org/abs/2404.09323. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.SteadyNavierStokes.TemamForm

import PaperLib.Analysis.EllipticBoundarySystems.KornElasticity

/-!
# Navier–Stokes Variational Forms, Korn's Inequality, and Trilinear Bounds

Formalization of the finite-element velocity space `divFreeFESubspace`, viscous symmetric-strain
form `nsViscousForm`, Korn coercivity (`\label{Korn}`), Layton–Temam trilinear convective bounds
(`\label{NSe5}`), and the `H^1(Ω)` Korn sharpness counterexample from Section 4.2.2 (`\label{NGD}`)
of Xuejian Li, John R. Singler, and Xiaoming He, "Incremental data compression for PDE-constrained
optimization with a data assimilation application" (`arXiv:2404.09323`).

## Main declarations

* `Papers.arxiv_2404_09323.NavierStokesPDE.exists_ns_trilinear_constants`,
  `Papers.arxiv_2404_09323.NavierStokesPDE.nsTrilinearConst₁`,
  `Papers.arxiv_2404_09323.NavierStokesPDE.nsTrilinearConst₂`,
  `Papers.arxiv_2404_09323.NavierStokesPDE.abs_temamTrilinearForm_le_grad`,
  `Papers.arxiv_2404_09323.NavierStokesPDE.abs_temamTrilinearForm_self_le_L2_grad`,
  `Papers.arxiv_2404_09323.NavierStokesPDE.ns_trilinear_young_self_bound`.
* `Papers.arxiv_2404_09323.NavierStokesPDE.nsViscousForm`,
  `Papers.arxiv_2404_09323.NavierStokesPDE.nsViscousForm_korn_lower_bound`,
  `Papers.arxiv_2404_09323.NavierStokesPDE.nsViscousForm_h1_korn_counterexample`,
  `Papers.arxiv_2404_09323.NavierStokesPDE.divFreeFESubspace`,
  `Papers.arxiv_2404_09323.NavierStokesPDE.divFreeFESubspace_top_eq`.

## Source correspondence

Section 4.2.2 (`\label{NGD}`) of `sn-article.tex`:
* `\label{NSeqnfordv}` (`divFreeFESubspace`), `\label{Korn}` (`nsViscousForm`,
  `nsViscousForm_korn_lower_bound`, `nsViscousForm_h1_korn_counterexample`).
* `\label{NSe5}` (`exists_ns_trilinear_constants`, `ns_trilinear_young_self_bound`).

## Formalization notes

* `\label{Korn}` states `a(v, v) ≥ ν C_K ‖∇v‖_{L²}²` for all `v ∈ H¹(Ω)` rather than
  `v ∈ H¹₀(Ω)` (or `V_h ⊂ H¹₀(Ω)`). On `SobolevH1Vec Ω` over `B(0, R) ⊆ ℝ^d` (`d ≥ 2`),
  infinitesimal rigid rotations satisfy `ε(u) = 0` with `‖∇u‖ > 0`
  (`nsViscousForm_h1_korn_counterexample`), while Korn's first inequality holds on `H¹₀(Ω)`
  (`nsViscousForm_korn_lower_bound`).
* Uses `TauCeti.PDE.temamTrilinearForm` (the standard Temam skew-symmetric convective form, which
  agrees with the printed form `b(u, w, v) = ((u · ∇) w, v)` on weakly divergence-free fields) so
  that skew-symmetry `b(·, v, v) = 0` holds unconditionally on `V_h^{div} ⊂ H¹₀(Ω)`.
-/

@[expose] public section

noncomputable section

open Bornology MeasureTheory Metric Set TopologicalSpace
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2404_09323.NavierStokesPDE

open TauCeti TauCeti.PDE

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private lemma generalized_young_four_thirds {a b g α β : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hα : 0 < α) (hβ : 0 < β) :
    β * a ^ (1 / 2 : ℝ) * b ^ (3 / 2 : ℝ) * g ≤
      α * b ^ 2 + (27 / (256 * α ^ 3)) * β ^ 4 * g ^ 4 * a ^ 2 := by
  let x := Real.sqrt a; let y := Real.sqrt b
  have hy0 : 0 ≤ y := Real.sqrt_nonneg b
  have hx2 : x ^ 2 = a := Real.sq_sqrt ha; have hy2 : y ^ 2 = b := Real.sq_sqrt hb
  have ha12 : a ^ (1 / 2 : ℝ) = x := (Real.sqrt_eq_rpow a).symm
  have hb32 : b ^ (3 / 2 : ℝ) = y ^ 3 := by
    rw [← hy2, ← Real.rpow_natCast y 2, ← Real.rpow_mul hy0]; norm_num
  let c1 := α / 3; let c2 := (27 / (256 * α ^ 3)) * β ^ 4 * g ^ 4 * a ^ 2
  have hc1 : 0 ≤ c1 := div_nonneg hα.le (by norm_num); have hc2 : 0 ≤ c2 := by positivity
  let t := Real.sqrt (Real.sqrt c1) * y; let s := Real.sqrt (Real.sqrt c2)
  have ht4 : t ^ 4 = c1 * b ^ 2 := by
    have h4 : Real.sqrt (Real.sqrt c1) ^ 4 = c1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg c1),
        Real.sq_sqrt hc1]
    calc t ^ 4 = Real.sqrt (Real.sqrt c1) ^ 4 * (y ^ 2) ^ 2 := by ring
      _ = c1 * b ^ 2 := by rw [h4, hy2]
  have hs4 : s ^ 4 = c2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg c2),
      Real.sq_sqrt hc2]
  have hprod4 : (t ^ 3 * s) ^ 4 = ((β / 4) * x * y ^ 3 * g) ^ 4 := by
    calc (t ^ 3 * s) ^ 4 = (t ^ 4) ^ 3 * s ^ 4 := by ring
      _ = (c1 * b ^ 2) ^ 3 * c2 := by rw [ht4, hs4]
      _ = (β / 4) ^ 4 * a ^ 2 * b ^ 6 * g ^ 4 := by dsimp [c1, c2]; field_simp [hα.ne']; ring
      _ = (β / 4) ^ 4 * (x ^ 2) ^ 2 * (y ^ 2) ^ 6 * g ^ 4 := by rw [hx2, hy2]
      _ = ((β / 4) * x * y ^ 3 * g) ^ 4 := by ring
  have hprod : t ^ 3 * s = (β / 4) * x * y ^ 3 * g :=
    (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)).mp hprod4
  have hpoly : 0 ≤ (t - s) ^ 2 * (3 * t ^ 2 + 2 * t * s + s ^ 2) := by positivity
  have h3t : 3 * t ^ 4 = α * b ^ 2 := by rw [ht4]; dsimp [c1]; ring
  rw [ha12, hb32]; linarith

private lemma sqrt_rpow_four_mul {t c v g w : ℝ} (hg : 0 ≤ g)
    (ht : t ≤ c * Real.sqrt v * Real.sqrt g * g * w) :
    t ≤ c * v ^ (1 / 2 : ℝ) * g ^ (3 / 2 : ℝ) * w := by
  have hrpow : Real.sqrt g * g = g ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    rcases eq_or_lt_of_le hg with rfl | hgpos
    · simp
    · conv_lhs => rhs; rw [← Real.rpow_one g]
      rw [← Real.rpow_add hgpos]; norm_num
  refine ht.trans_eq ?_
  rw [Real.sqrt_eq_rpow v, ← hrpow]; ring

section VariationalForms
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

section RawTemam
/-- Local `AddCommGroup` instance on `SobolevH10Vec Ω` aligning `TemamForm` and `VelocityGrad`
norms. -/
private local instance (priority := high) instTemamAddCommGroup :
    AddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- Local `Module ℝ` instance on `SobolevH10Vec Ω` aligning `TemamForm` and `VelocityGrad`
norms. -/
private local instance (priority := high) instTemamModule :
    Module ℝ (SobolevH10Vec Ω) := inferInstance

private theorem exists_temamCoupled_raw
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      (∀ u w z : SobolevH10Vec Ω,
        |temamTrilinearForm hb hd1 hd3 u w z| ≤
          C₁ * formNorm (velocityGradForm Ω) u * formNorm (velocityGradForm Ω) w *
            formNorm (velocityGradForm Ω) z) ∧
      (∀ e w : SobolevH10Vec Ω,
        |temamTrilinearForm hb hd1 hd3 e w e| ≤
          C₂ * Real.sqrt (formNorm (velocityL2Form Ω) e) *
            Real.sqrt (formNorm (velocityGradForm Ω) e) * formNorm (velocityGradForm Ω) e *
            formNorm (velocityGradForm Ω) w) :=
  (exists_poincare_velocityH10 (Ω := Ω) hb).elim fun Cp ⟨hCp_pos, hCp⟩ ↦
    (exists_temamCoupledConst hb hd1 hd3 hCp_pos hCp).elim fun M ⟨hM_pos, h1, h2⟩ ↦
      ⟨M, hM_pos, M * (Real.sqrt Cp)⁻¹,
        mul_pos hM_pos (inv_pos.mpr (Real.sqrt_pos.mpr hCp_pos)),
        h2, fun e w ↦ (h1 e w e).trans_eq (by ring)⟩
end RawTemam

private lemma ns_grad_bound_aux
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (u w z : SobolevH10Vec Ω) :
    |temamTrilinearForm hb hd1 hd3 u w z| ≤
      (exists_temamCoupled_raw (Ω := Ω) hb hd1 hd3).choose *
        ‖sobolevH10VecGradL u‖ * ‖sobolevH10VecGradL w‖ * ‖sobolevH10VecGradL z‖ := by
  have h := (exists_temamCoupled_raw (Ω := Ω) hb hd1 hd3).choose_spec.2.choose_spec.2.1 u w z
  simpa only [formNorm_velocityGradForm_eq] using h

private lemma ns_self_step1_aux
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (e w : SobolevH10Vec Ω) :
    |temamTrilinearForm hb hd1 hd3 e w e| ≤
      (exists_temamCoupled_raw (Ω := Ω) hb hd1 hd3).choose_spec.2.choose *
        Real.sqrt ‖sobolevH10VecValueL e‖ *
          Real.sqrt (formNorm (velocityGradForm Ω) e) * formNorm (velocityGradForm Ω) e *
          formNorm (velocityGradForm Ω) w := by
  have h := (exists_temamCoupled_raw (Ω := Ω) hb hd1 hd3).choose_spec.2.choose_spec.2.2 e w
  simpa only [formNorm_velocityL2Form_eq] using h

private lemma ns_self_step2a_aux
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (e w : SobolevH10Vec Ω) :
    |temamTrilinearForm hb hd1 hd3 e w e| ≤
      (exists_temamCoupled_raw (Ω := Ω) hb hd1 hd3).choose_spec.2.choose *
        Real.sqrt ‖sobolevH10VecValueL e‖ *
          Real.sqrt ‖sobolevH10VecGradL e‖ * ‖sobolevH10VecGradL e‖ *
          ‖sobolevH10VecGradL w‖ := by
  have hstep := ns_self_step1_aux hb hd1 hd3 e w
  simpa only [formNorm_velocityGradForm_eq] using hstep

private lemma ns_self_step2_aux
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (e w : SobolevH10Vec Ω) :
    |temamTrilinearForm hb hd1 hd3 e w e| ≤
      (exists_temamCoupled_raw (Ω := Ω) hb hd1 hd3).choose_spec.2.choose *
        ‖sobolevH10VecValueL e‖ ^ (1 / 2 : ℝ) *
          ‖sobolevH10VecGradL e‖ ^ (3 / 2 : ℝ) * ‖sobolevH10VecGradL w‖ :=
  sqrt_rpow_four_mul (norm_nonneg _) (ns_self_step2a_aux hb hd1 hd3 e w)

/-- **Layton trilinear convective bounds** (`\label{NSe5}`): on bounded open `Ω ⊆ ℝ^d`
(`1 ≤ d ≤ 3`), there exist `C₁, C₂ > 0` bounding `temamTrilinearForm` in `H¹₀` and `L²–H¹₀`. -/
theorem exists_ns_trilinear_constants
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      (∀ u w z : SobolevH10Vec Ω,
        |temamTrilinearForm hb hd1 hd3 u w z| ≤
          C₁ * ‖sobolevH10VecGradL u‖ * ‖sobolevH10VecGradL w‖ * ‖sobolevH10VecGradL z‖) ∧
      (∀ e w : SobolevH10Vec Ω,
        |temamTrilinearForm hb hd1 hd3 e w e| ≤
          C₂ * ‖sobolevH10VecValueL e‖ ^ (1 / 2 : ℝ) *
            ‖sobolevH10VecGradL e‖ ^ (3 / 2 : ℝ) * ‖sobolevH10VecGradL w‖) :=
  ⟨(exists_temamCoupled_raw (Ω := Ω) hb hd1 hd3).choose,
    (exists_temamCoupled_raw (Ω := Ω) hb hd1 hd3).choose_spec.1,
    (exists_temamCoupled_raw (Ω := Ω) hb hd1 hd3).choose_spec.2.choose,
    (exists_temamCoupled_raw (Ω := Ω) hb hd1 hd3).choose_spec.2.choose_spec.1,
    fun u w z ↦ ns_grad_bound_aux hb hd1 hd3 u w z,
    fun e w ↦ ns_self_step2_aux hb hd1 hd3 e w⟩

/-- Canonical `H¹₀` trilinear bounding constant `C₁ > 0` for `temamTrilinearForm`. -/
def nsTrilinearConst₁ (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) : ℝ :=
  (exists_ns_trilinear_constants hb hd1 hd3).choose

/-- Canonical `L²–H¹₀` trilinear bounding constant `C₂ > 0` for `temamTrilinearForm`. -/
def nsTrilinearConst₂ (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) : ℝ :=
  (exists_ns_trilinear_constants hb hd1 hd3).choose_spec.2.choose

/-- Positivity of `nsTrilinearConst₁`. -/
theorem nsTrilinearConst₁_pos (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) : 0 < nsTrilinearConst₁ hb hd1 hd3 :=
  (exists_ns_trilinear_constants hb hd1 hd3).choose_spec.1

/-- Positivity of `nsTrilinearConst₂`. -/
theorem nsTrilinearConst₂_pos (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) : 0 < nsTrilinearConst₂ hb hd1 hd3 :=
  (exists_ns_trilinear_constants hb hd1 hd3).choose_spec.2.choose_spec.1

/-- `H¹₀` trilinear convective estimate `|b*(u, w, z)| ≤ C₁ ‖∇u‖ ‖∇w‖ ‖∇z‖`. -/
theorem abs_temamTrilinearForm_le_grad (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (u w z : SobolevH10Vec Ω) :
    |temamTrilinearForm hb hd1 hd3 u w z| ≤
      nsTrilinearConst₁ hb hd1 hd3 * ‖sobolevH10VecGradL u‖ * ‖sobolevH10VecGradL w‖ *
        ‖sobolevH10VecGradL z‖ :=
  (exists_ns_trilinear_constants hb hd1 hd3).choose_spec.2.choose_spec.2.1 u w z

/-- `L²–H¹₀` trilinear convective estimate
`|b*(e, w, e)| ≤ C₂ ‖e‖_{L²}^{1/2} ‖∇e‖_{L²}^{3/2} ‖∇w‖_{L²}`. -/
theorem abs_temamTrilinearForm_self_le_L2_grad
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (e w : SobolevH10Vec Ω) :
    |temamTrilinearForm hb hd1 hd3 e w e| ≤
      nsTrilinearConst₂ hb hd1 hd3 * ‖sobolevH10VecValueL e‖ ^ (1 / 2 : ℝ) *
        ‖sobolevH10VecGradL e‖ ^ (3 / 2 : ℝ) * ‖sobolevH10VecGradL w‖ :=
  (exists_ns_trilinear_constants hb hd1 hd3).choose_spec.2.choose_spec.2.2 e w

private lemma young_four_thirds_scaled {a b g c2 ν : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hν : 0 < ν) (hc2 : 0 < c2) :
    c2 * a ^ (1 / 2 : ℝ) * b ^ (3 / 2 : ℝ) * g ≤
      (ν * (1 / 2 : ℝ) / 6) * b ^ 2 + (9 / ν) ^ 3 * (c2 ^ 4 / 4) * g ^ 4 * a ^ 2 := by
  refine (generalized_young_four_thirds (α := ν * (1 / 2 : ℝ) / 6)
    ha hb hg (by positivity) hc2).trans_eq ?_
  have hcoef : (27 : ℝ) / (256 * (ν * (1 / 2 : ℝ) / 6) ^ 3) = (9 / ν) ^ 3 / 4 := by
    field_simp [hν.ne']; ring
  rw [hcoef]; ring

/-- **Generalized `(4, 4/3)` Young absorption bound** (`\label{NSe5}`, eq. 3). -/
theorem ns_trilinear_young_self_bound (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {ν : ℝ} (hν : 0 < ν) (e w : SobolevH10Vec Ω) :
    |temamTrilinearForm hb hd1 hd3 e w e| ≤
      (ν * (1 / 2 : ℝ) / 6) * ‖sobolevH10VecGradL e‖ ^ 2 +
        (9 / ν) ^ 3 * (nsTrilinearConst₂ hb hd1 hd3 ^ 4 / 4) *
          ‖sobolevH10VecGradL w‖ ^ 4 * ‖sobolevH10VecValueL e‖ ^ 2 :=
  (abs_temamTrilinearForm_self_le_L2_grad hb hd1 hd3 e w).trans
    (young_four_thirds_scaled (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hν
      (nsTrilinearConst₂_pos hb hd1 hd3))

/-- Viscous symmetric-strain bilinear form `a(u, v) = ν ⟪D(u), D(v)⟫_{L²(Ω)}` on `H¹₀(Ω; ℝ^d)`. -/
def nsViscousForm (Ω : Opens (EuclideanSpace ℝ (Fin d))) (ν : ℝ) :
    SobolevH10Vec Ω →ₗ[ℝ] SobolevH10Vec Ω →ₗ[ℝ] ℝ :=
  ν • (innerₗ _).compl₁₂
    (sobolevSymmStrainL.comp (sobolevH10VecInclL (Ω := Ω))).toLinearMap
    (sobolevSymmStrainL.comp (sobolevH10VecInclL (Ω := Ω))).toLinearMap

theorem nsViscousForm_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (ν : ℝ) (u v : SobolevH10Vec Ω) :
    nsViscousForm Ω ν u v =
      ν * ⟪sobolevSymmStrainL (sobolevH10VecInclL u),
        sobolevSymmStrainL (sobolevH10VecInclL v)⟫_ℝ := rfl

@[simp, grind =]
theorem nsViscousForm_apply (Ω : Opens (EuclideanSpace ℝ (Fin d))) (ν : ℝ)
    (u v : SobolevH10Vec Ω) :
    nsViscousForm Ω ν u v =
      ν * ⟪sobolevSymmStrainL (sobolevH10VecInclL u),
        sobolevSymmStrainL (sobolevH10VecInclL v)⟫_ℝ := rfl

/-- Symmetry of the viscous bilinear form `nsViscousForm`. -/
theorem nsViscousForm_symm (Ω : Opens (EuclideanSpace ℝ (Fin d))) (ν : ℝ)
    (u v : SobolevH10Vec Ω) : nsViscousForm Ω ν u v = nsViscousForm Ω ν v u := by
  rw [nsViscousForm_apply, nsViscousForm_apply]; congr 1; exact real_inner_comm _ _

private lemma mul_half_sq_le_mul_sq {a b ν : ℝ} (hν : 0 ≤ ν) (h : a ^ 2 ≤ 2 * b ^ 2) :
    ν * (1 / 2 : ℝ) * a ^ 2 ≤ ν * b ^ 2 := by
  have hhalf : (1 / 2 : ℝ) * a ^ 2 ≤ b ^ 2 := by linarith
  exact (mul_le_mul_of_nonneg_left hhalf hν).trans_eq' (mul_assoc ν _ _).symm

private lemma nsViscousForm_self_eq (ν : ℝ) (v : SobolevH10Vec Ω) :
    nsViscousForm Ω ν v v = ν * ‖sobolevSymmStrainL (sobolevH10VecInclL v)‖ ^ 2 := by
  rw [nsViscousForm_apply, real_inner_self_eq_norm_sq]

/-- **Korn's first inequality for `nsViscousForm`** (`\label{Korn}`): `ν (1/2) ‖∇v‖² ≤ a(v, v)`. -/
theorem nsViscousForm_korn_lower_bound {ν : ℝ} (hν : 0 ≤ ν) (v : SobolevH10Vec Ω) :
    ν * (1 / 2 : ℝ) * ‖sobolevH10VecGradL v‖ ^ 2 ≤ nsViscousForm Ω ν v v := by
  have hkorn := @korn_first_inequality_H10 d Ω v
  rw [← ContinuousLinearMap.comp_apply, ← sobolevH10VecGradL_def] at hkorn
  exact (mul_half_sq_le_mul_sq hν hkorn).trans_eq (nsViscousForm_self_eq ν v).symm

/-- **Sharpness counterexample to `\label{Korn}` on all of `H¹(Ω)`**:
on any open Euclidean ball `B(0, R) ⊆ ℝ^d` (`2 ≤ d`, `0 < R`) and any viscosity `ν > 0`,
infinitesimal rigid rotations yield a nonzero `u : SobolevH1Vec Ω` with vanishing symmetric
strain energy `ν ‖ε(u)‖^2 = 0` yet `0 < ‖∇u‖`, refuting `a(v, v) ≥ ν C_K ‖∇v‖^2` on `H¹(Ω)`
without zero-boundary (`H¹₀(Ω)`) clamping. -/
theorem nsViscousForm_h1_korn_counterexample {d : ℕ} (hd : 2 ≤ d) {R ν : ℝ}
    (hR : 0 < R) (hν : 0 < ν) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball 0 R, isOpen_ball⟩
    (∃ u : SobolevH1Vec Ω,
      u ≠ 0 ∧ ν * ‖sobolevSymmStrainL u‖ ^ 2 = 0 ∧ 0 < ‖sobolevGradL u‖) ∧
      ¬ ∃ C_K : ℝ, 0 < C_K ∧ ∀ u : SobolevH1Vec Ω,
        ν * C_K * ‖sobolevGradL u‖ ^ 2 ≤ ν * ‖sobolevSymmStrainL u‖ ^ 2 := by
  intro Ω
  obtain ⟨u, hu_ne, hstrain, hgrad_pos⟩ := skew_rotation_zero_strain_counterexample hd hR
  refine ⟨⟨u, hu_ne, by simp [hstrain], hgrad_pos⟩, ?_⟩
  rintro ⟨C_K, hCK, hKorn⟩
  have hle := hKorn u
  rw [hstrain, norm_zero, zero_pow two_ne_zero, mul_zero] at hle
  have hpos : 0 < ν * C_K * ‖sobolevGradL u‖ ^ 2 :=
    mul_pos (mul_pos hν hCK) (sq_pos_of_pos hgrad_pos)
  linarith

/-- Discretely divergence-free velocity finite-element subspace
`V_h^{div} = {v ∈ V_h | ∀ q ∈ Q_h, ⟪q, div v⟫_{L²} = 0}`. -/
def divFreeFESubspace (V_h : Submodule ℝ (SobolevH10Vec Ω))
    (Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω)) : Submodule ℝ (SobolevH10Vec Ω) :=
  V_h ⊓ ⨅ q : Q_h, LinearMap.ker
    ((innerₗ _ (q : l2ZeroMeanSubmodule Ω).1).comp (sobolevDivH10L (Ω := Ω)).toLinearMap)

@[simp, grind =]
theorem mem_divFreeFESubspace_iff (V_h : Submodule ℝ (SobolevH10Vec Ω))
    (Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω)) (v : SobolevH10Vec Ω) :
    v ∈ divFreeFESubspace V_h Q_h ↔
      v ∈ V_h ∧ ∀ q ∈ Q_h, ⟪(q : l2ZeroMeanSubmodule Ω).1, sobolevDivH10L v⟫_ℝ = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hvV, hvQ⟩ ↦ ?_⟩
  · have hv := Submodule.mem_inf.mp h
    exact ⟨hv.1, fun q hq ↦ LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hv.2 ⟨q, hq⟩)⟩
  · exact Submodule.mem_inf.mpr
      ⟨hvV, (Submodule.mem_iInf _).mpr fun q ↦ LinearMap.mem_ker.mp (hvQ q.1 q.2)⟩

/-- Every discretely divergence-free velocity lies in `V_h`. -/
theorem divFreeFESubspace_le (V_h : Submodule ℝ (SobolevH10Vec Ω))
    (Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω)) : divFreeFESubspace V_h Q_h ≤ V_h := inf_le_left

/-- Exactly solenoidal elements of `V_h` are always discretely divergence-free. -/
theorem inf_solenoidalH10Submodule_le_divFreeFESubspace (V_h : Submodule ℝ (SobolevH10Vec Ω))
    (Q_h : Submodule ℝ (l2ZeroMeanSubmodule Ω)) :
    V_h ⊓ solenoidalH10Submodule Ω ≤ divFreeFESubspace V_h Q_h := by
  intro v ⟨hvV, hvSol⟩
  have hsol : sobolevDivH10L v = 0 := (mem_solenoidalH10Submodule_iff v).mp hvSol
  exact (mem_divFreeFESubspace_iff V_h Q_h v).mpr ⟨hvV, fun _ _ ↦ by rw [hsol, inner_zero_right]⟩

/-- When `Q_h = ⊤` on a bounded domain, `divFreeFESubspace V_h ⊤` equals `V_h ⊓ V(Ω)`. -/
theorem divFreeFESubspace_top_eq (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (V_h : Submodule ℝ (SobolevH10Vec Ω)) :
    divFreeFESubspace V_h ⊤ = V_h ⊓ solenoidalH10Submodule Ω := by
  refine le_antisymm ?_ (inf_solenoidalH10Submodule_le_divFreeFESubspace V_h ⊤)
  intro v hv; rw [mem_divFreeFESubspace_iff] at hv
  refine ⟨hv.1, (mem_solenoidalH10Submodule_iff_inner_l2ZeroMean hb v).mpr fun q ↦ ?_⟩
  rw [real_inner_comm]; exact hv.2 q Submodule.mem_top

end VariationalForms
end Papers.arxiv_2404_09323.NavierStokesPDE

end
