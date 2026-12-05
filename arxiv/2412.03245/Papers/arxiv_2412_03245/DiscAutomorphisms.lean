module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanha Behera, Rahul Maurya, P. Muthukumar,
   "Automorphisms of subalgebras of bounded analytic functions", arXiv:2412.03245,
   https://arxiv.org/abs/2412.03245v2, DOI: https://doi.org/10.1016/j.jmaa.2025.129804. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Automorphisms of subalgebras of bounded analytic functions
Authors: Kanha Behera, Rahul Maurya, P. Muthukumar
Source: arXiv:2412.03245 (v2), https://arxiv.org/abs/2412.03245v2
Journal / DOI: J. Math. Anal. Appl. (2025), https://doi.org/10.1016/j.jmaa.2025.129804
Copyright © 2024–2025 Kanha Behera, Rahul Maurya, P. Muthukumar (retained under CC BY 4.0).
Source paper license: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
Disclaimer of warranties: provided without warranties per Section 5 of CC BY 4.0.
Adaptation notice: this Lean 4 module is an AI-generated formalization adapted from the source
paper above; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.Complex.DiskAlgebra
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Parametrization

import Mathlib.Analysis.Complex.RemovableSingularity

open scoped NonUnitalAlgEquiv

/-!
# Disc Automorphisms, Analytic Division, and Non-Unital Subalgebra Equivalences

This module establishes the algebraic and complex-analytic preliminaries from Section 1 of
Behera, Maurya, and Muthukumar (`arXiv:2412.03245v2`):

1. **Unital promotion of `NonUnitalAlgEquiv`**: on unital `R`-algebras `A, B`, every bijective
   `R`-linear multiplicative equivalence `e : A ≃ₙₐ[R] B` preserves `1` and `algebraMap`, yielding
   `nonUnitalAlgEquivEquivAlgEquiv : (A ≃ₙₐ[R] B) ≃ (A ≃ₐ[R] B)`.
2. **Planar rational extension of `TauCeti.unitDiscAut`**: the canonical rational extension
   `discAutMap` on `ℂ`, analyticity on neighborhoods of `Metric.closedBall (0 : ℂ) 1`, bijective
   action on the open disc, unit circle, and closed disc, nonvanishing boundary derivative, circle
   rotations `discRotation`, the involutive automorphism `specialDiscAut`
   ($\tau_a(z) = (a - z)/(1 - \bar{a} z)$), and `halfUnitDisc`.
3. **Integral-domain and analytic-division (`dslope`) structure**: `IsDomain` instances and interior
   linear-factor division $(f - f(a)) = (z - a) g$ in both $H^\infty(\mathbb{D})$ and
   $A(\mathbb{D})$.
4. **Non-unital subalgebra restriction equivalences**: `equivOfBijOn` and
   equivalences characterizing when an ambient algebra endomorphism or automorphism restricts to an
   algebra automorphism of a non-unital subalgebra.

## Main declarations

* `nonUnitalAlgEquiv_map_algebraMap`, `toAlgEquivOfUnital`, `toNonUnitalAlgEquiv`,
  `nonUnitalAlgEquivEquivAlgEquiv`.
* `discAutMap`, `discRotation`, `specialDiscAut`, `halfUnitDisc`,
  `analyticOnNhd_discAutMap_closedBall`, `bijOn_discAutMap_closedBall`,
  `deriv_discAutMap_ne_zero_of_mem_closedBall`, `discAutMap_zero_eq_zero_iff`.
* `instIsDomainHInftyBanachAlgBall`, `instIsDomainDiskAlgebra`,
  `exists_hInfty_sub_eq_coord_sub_mul`, `exists_diskAlgebra_sub_eq_coord_sub_mul`.
* `equivOfBijOn`, `exists_nonUnitalAlgEquiv_eq_iff`,
  `bijOn_algEquiv_iff`.

## Source correspondence

* `KRM_JMAA_Final.tex` (Section 1 `\label{Introprelim}`,
  `arXiv:2412.03245v2`):
  - Algebra automorphisms as bijective linear multiplicative self-maps (line 187):
    `toAlgEquivOfUnital`, `toNonUnitalAlgEquiv`,
    `nonUnitalAlgEquivEquivAlgEquiv`, `equivOfBijOn`.
  - Disc automorphisms $\mathrm{Aut}(\mathbb{D})$, rotations $e^{i\theta} z$, and special
    automorphisms $\tau_a(z) = (a - z)/(1 - \bar{a} z)$ (line 167):
    `discAutMap`, `discRotation`, `specialDiscAut`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_03245

/-! ### 1. Unital promotion of `NonUnitalAlgEquiv` -/

section UnitalPromotion

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]


/-- Every non-unital `R`-algebra equivalence between unital `R`-algebras commutes with
`algebraMap`. -/
theorem nonUnitalAlgEquiv_map_algebraMap (e : A ≃ₙₐ[R] B) (r : R) :
    e (algebraMap R A r) = algebraMap R B r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, Algebra.algebraMap_eq_smul_one]

/-- Promote a non-unital `R`-algebra equivalence between unital `R`-algebras to an `AlgEquiv`. -/
def toAlgEquivOfUnital (e : A ≃ₙₐ[R] B) : A ≃ₐ[R] B :=
  { e.toRingEquiv with commutes' := nonUnitalAlgEquiv_map_algebraMap e }

theorem toAlgEquivOfUnital_def (e : A ≃ₙₐ[R] B) :
    toAlgEquivOfUnital e =
      { e.toRingEquiv with commutes' := nonUnitalAlgEquiv_map_algebraMap e } := rfl

@[simp]
theorem coe_toAlgEquivOfUnital (e : A ≃ₙₐ[R] B) : ⇑(toAlgEquivOfUnital e) = e := rfl

@[grind =]
theorem toAlgEquivOfUnital_apply (e : A ≃ₙₐ[R] B) (a : A) : toAlgEquivOfUnital e a = e a := rfl

@[simp, grind =]
theorem symm_toAlgEquivOfUnital (e : A ≃ₙₐ[R] B) :
    (toAlgEquivOfUnital e).symm = toAlgEquivOfUnital e.symm := rfl



/-- Forget the unit-preservation field of an `AlgEquiv`, viewing it as a `NonUnitalAlgEquiv`. -/
def toNonUnitalAlgEquiv (e : A ≃ₐ[R] B) : A ≃ₙₐ[R] B :=
  { e.toRingEquiv with map_smul' := map_smul e }

theorem toNonUnitalAlgEquiv_def (e : A ≃ₐ[R] B) :
    toNonUnitalAlgEquiv e = { e.toRingEquiv with map_smul' := map_smul e } := rfl

@[simp]
theorem coe_toNonUnitalAlgEquiv (e : A ≃ₐ[R] B) : ⇑(toNonUnitalAlgEquiv e) = e := rfl

@[grind =]
theorem toNonUnitalAlgEquiv_apply (e : A ≃ₐ[R] B) (a : A) : toNonUnitalAlgEquiv e a = e a := rfl

@[simp, grind =]
theorem symm_toNonUnitalAlgEquiv (e : A ≃ₐ[R] B) :
    (toNonUnitalAlgEquiv e).symm = toNonUnitalAlgEquiv e.symm := rfl

/-- Forgetting unit preservation from `AlgEquiv` to `NonUnitalAlgEquiv` is injective. -/
theorem toNonUnitalAlgEquiv_injective :
    Function.Injective (toNonUnitalAlgEquiv : (A ≃ₐ[R] B) → (A ≃ₙₐ[R] B)) :=
  fun _ _ h ↦ AlgEquiv.ext fun a ↦ congrArg (fun f : A ≃ₙₐ[R] B ↦ f a) h

@[simp, grind =]
theorem toNonUnitalAlgEquiv_eq_iff {e₁ e₂ : A ≃ₐ[R] B} :
    toNonUnitalAlgEquiv e₁ = toNonUnitalAlgEquiv e₂ ↔ e₁ = e₂ :=
  toNonUnitalAlgEquiv_injective.eq_iff



@[simp, grind =]
theorem toNonUnitalAlgEquiv_toAlgEquivOfUnital (e : A ≃ₙₐ[R] B) :
    toNonUnitalAlgEquiv (toAlgEquivOfUnital e) = e := by
  ext a; rfl

@[simp, grind =]
theorem toAlgEquivOfUnital_toNonUnitalAlgEquiv (e : A ≃ₐ[R] B) :
    toAlgEquivOfUnital (toNonUnitalAlgEquiv e) = e := by
  ext a; rfl

/-- Canonical equivalence `(A ≃ₙₐ[R] B) ≃ (A ≃ₐ[R] B)` on unital `R`-algebras: every bijective
`R`-linear multiplicative equivalence automatically preserves `1` and `algebraMap`. -/
def nonUnitalAlgEquivEquivAlgEquiv : (A ≃ₙₐ[R] B) ≃ (A ≃ₐ[R] B) where
  toFun := toAlgEquivOfUnital
  invFun := toNonUnitalAlgEquiv
  left_inv := toNonUnitalAlgEquiv_toAlgEquivOfUnital
  right_inv := toAlgEquivOfUnital_toNonUnitalAlgEquiv

theorem nonUnitalAlgEquivEquivAlgEquiv_def :
    (nonUnitalAlgEquivEquivAlgEquiv : (A ≃ₙₐ[R] B) ≃ (A ≃ₐ[R] B)) =
      { toFun := toAlgEquivOfUnital
        invFun := toNonUnitalAlgEquiv
        left_inv := toNonUnitalAlgEquiv_toAlgEquivOfUnital
        right_inv := toAlgEquivOfUnital_toNonUnitalAlgEquiv } := rfl

@[simp, grind =]
theorem nonUnitalAlgEquivEquivAlgEquiv_apply (e : A ≃ₙₐ[R] B) :
    nonUnitalAlgEquivEquivAlgEquiv e = toAlgEquivOfUnital e := rfl

@[simp, grind =]
theorem nonUnitalAlgEquivEquivAlgEquiv_symm_apply (e : A ≃ₐ[R] B) :
    nonUnitalAlgEquivEquivAlgEquiv.symm e = toNonUnitalAlgEquiv e := rfl


end UnitalPromotion


/-! ### 2. Planar rational extension of `TauCeti.unitDiscAut`, rotations, and $\tau_a$ -/

open Complex Set Metric Filter
open scoped ComplexConjugate Topology

section DiscAutomorphisms

/-- Planar rational extension $z \mapsto u (z - a) / (1 - \bar{a} z)$ of a holomorphic unit-disc
automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$ via its unique parameters
$(u, a) = \mathrm{unitDiscAutEquivProd}\,\varphi$. -/
noncomputable def discAutMap (φ : TauCeti.unitDiscAut) (z : ℂ) : ℂ :=
  let p := TauCeti.unitDiscAutEquivProd φ
  (p.1 : ℂ) * ((z - (p.2 : ℂ)) / (1 - starRingEnd ℂ (p.2 : ℂ) * z))

lemma discAutMap_def (φ : TauCeti.unitDiscAut) (z : ℂ) :
    discAutMap φ z =
      let p := TauCeti.unitDiscAutEquivProd φ
      (p.1 : ℂ) * ((z - (p.2 : ℂ)) / (1 - starRingEnd ℂ (p.2 : ℂ) * z)) := rfl

/-- When $\varphi \in \mathrm{Aut}(\mathbb{D})$ has standard parameters $(u, a)$, `discAutMap φ`
is given by $z \mapsto u (z - a) / (1 - \bar{a} z)$. -/
lemma discAutMap_eq_of_eq_standard {φ : TauCeti.unitDiscAut} {u : Circle} {a : Complex.UnitDisc}
    (h : (φ : Equiv.Perm Complex.UnitDisc) = TauCeti.unitDiscStandardAutomorphismEquiv u a)
    (z : ℂ) :
    discAutMap φ z = (u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z)) := by
  have hp : TauCeti.unitDiscAutEquivProd φ = (u, a) := TauCeti.unitDiscAutEquivProd_eq_iff.mpr h
  simp [discAutMap_def, hp]

@[simp, grind =]
lemma discAutMap_coe_unitDisc (φ : TauCeti.unitDiscAut) (z : Complex.UnitDisc) :
    discAutMap φ (z : ℂ) = ((φ : Equiv.Perm Complex.UnitDisc) z : ℂ) := by
  let p := TauCeti.unitDiscAutEquivProd φ
  have hp : (φ : Equiv.Perm Complex.UnitDisc) =
      TauCeti.unitDiscStandardAutomorphismEquiv p.1 p.2 :=
    TauCeti.unitDiscAutEquivProd_eq_iff.mp rfl
  rw [discAutMap_eq_of_eq_standard hp, hp, TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply]

@[simp, grind =]
lemma discAutMap_one (z : ℂ) : discAutMap 1 z = z := by
  have h1 : ((1 : TauCeti.unitDiscAut) : Equiv.Perm Complex.UnitDisc) =
      TauCeti.unitDiscStandardAutomorphismEquiv 1 0 :=
    (TauCeti.unitDiscStandardAutomorphismEquiv_eq_one_iff.mpr ⟨rfl, rfl⟩).symm
  rw [discAutMap_eq_of_eq_standard h1]
  simp

/-- Every $\varphi \in \mathrm{Aut}(\mathbb{D})$ extends to a holomorphic function on an open
neighborhood of the closed unit disc $\overline{B(0, 1)}$. -/
theorem analyticOnNhd_discAutMap_closedBall (φ : TauCeti.unitDiscAut) :
    AnalyticOnNhd ℂ (discAutMap φ) (closedBall (0 : ℂ) 1) := by
  let p := TauCeti.unitDiscAutEquivProd φ
  let U : Set ℂ := {z : ℂ | 1 - starRingEnd ℂ (p.2 : ℂ) * z ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_ne_fun (continuous_const.sub (continuous_const.mul continuous_id)) continuous_const
  have hsub : closedBall (0 : ℂ) 1 ⊆ U := fun z hz ↦
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.mp hz) p.2.norm_lt_one
  have hdiff : DifferentiableOn ℂ (discAutMap φ) U := fun z hz ↦ by
    change DifferentiableWithinAt ℂ
      (fun w : ℂ ↦ (p.1 : ℂ) * ((w - (p.2 : ℂ)) / (1 - starRingEnd ℂ (p.2 : ℂ) * w))) U z
    exact (differentiableWithinAt_const (p.1 : ℂ)).mul
      ((differentiableWithinAt_id.sub (differentiableWithinAt_const (p.2 : ℂ))).div
        ((differentiableWithinAt_const (1 : ℂ)).sub
          ((differentiableWithinAt_const _).mul differentiableWithinAt_id)) hz)
  exact (hdiff.analyticOnNhd hU_open).mono hsub

/-- `discAutMap φ` is complex-differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_discAutMap_ball (φ : TauCeti.unitDiscAut) :
    DifferentiableOn ℂ (discAutMap φ) (ball (0 : ℂ) 1) :=
  (analyticOnNhd_discAutMap_closedBall φ).differentiableOn.mono ball_subset_closedBall

/-- `discAutMap φ` is continuous on `Metric.closedBall (0 : ℂ) 1`. -/
theorem continuousOn_discAutMap_closedBall (φ : TauCeti.unitDiscAut) :
    ContinuousOn (discAutMap φ) (closedBall (0 : ℂ) 1) :=
  (analyticOnNhd_discAutMap_closedBall φ).continuousOn

/-- `discAutMap φ` maps the open unit disc `Metric.ball (0 : ℂ) 1` into itself. -/
theorem mapsTo_discAutMap_ball (φ : TauCeti.unitDiscAut) :
    MapsTo (discAutMap φ) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  TauCeti.mapsTo_ball_of_forall_unitDisc_coe_eq fun z ↦ (discAutMap_coe_unitDisc φ z).symm

/-- `discAutMap φ` has unit modulus at every point of the unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem norm_discAutMap_eq_one_of_mem_sphere (φ : TauCeti.unitDiscAut) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) 1) :
    ‖discAutMap φ z‖ = 1 := by
  let p := TauCeti.unitDiscAutEquivProd φ
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hden_pos : 0 < ‖1 - starRingEnd ℂ (p.2 : ℂ) * z‖ :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz1.le p.2.norm_lt_one
  have hsq := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z (p.2 : ℂ)
  rw [hz1, one_pow, sub_self, zero_mul, sub_eq_zero] at hsq
  have hnorm_eq : ‖z - (p.2 : ℂ)‖ = ‖1 - starRingEnd ℂ (p.2 : ℂ) * z‖ :=
    ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).symm
  rw [discAutMap_def, norm_mul, Circle.norm_coe, one_mul, norm_div, hnorm_eq,
    div_self hden_pos.ne']

/-- `discAutMap φ` maps the unit circle `Metric.sphere (0 : ℂ) 1` into itself. -/
theorem mapsTo_discAutMap_sphere (φ : TauCeti.unitDiscAut) :
    MapsTo (discAutMap φ) (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) :=
  fun _ hz ↦ mem_sphere_zero_iff_norm.mpr (norm_discAutMap_eq_one_of_mem_sphere φ hz)

/-- `discAutMap φ` maps the closed unit disc `Metric.closedBall (0 : ℂ) 1` into itself. -/
theorem mapsTo_discAutMap_closedBall (φ : TauCeti.unitDiscAut) :
    MapsTo (discAutMap φ) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
  rw [← ball_union_sphere]
  exact (mapsTo_discAutMap_ball φ).union_union (mapsTo_discAutMap_sphere φ)

/-- Group-multiplication compatibility of `discAutMap` on `Metric.ball (0 : ℂ) 1`. -/
theorem discAutMap_mul_of_mem_ball (φ ψ : TauCeti.unitDiscAut) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    discAutMap (φ * ψ) z = discAutMap φ (discAutMap ψ z) := by
  let w : Complex.UnitDisc := Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)
  have hw : (w : ℂ) = z := Complex.UnitDisc.coe_mk z _
  rw [← hw, discAutMap_coe_unitDisc, discAutMap_coe_unitDisc, discAutMap_coe_unitDisc]
  rfl

/-- Group-multiplication compatibility of `discAutMap` on `Metric.closedBall (0 : ℂ) 1`, deduced by
continuity from `Metric.ball (0 : ℂ) 1`. -/
theorem discAutMap_mul_of_mem_closedBall (φ ψ : TauCeti.unitDiscAut) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    discAutMap (φ * ψ) z = discAutMap φ (discAutMap ψ z) := by
  have hcl : z ∈ closure (ball (0 : ℂ) 1) := by rwa [closure_ball (0 : ℂ) one_ne_zero]
  exact Set.EqOn.of_subset_closure
    (fun w hw ↦ discAutMap_mul_of_mem_ball φ ψ hw)
    (by rw [closure_ball (0 : ℂ) one_ne_zero]; exact continuousOn_discAutMap_closedBall (φ * ψ))
    (by
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact (continuousOn_discAutMap_closedBall φ).comp (continuousOn_discAutMap_closedBall ψ)
        (mapsTo_discAutMap_closedBall ψ))
    subset_closure le_rfl hcl

lemma discAutMap_inv_apply_of_mem_ball (φ : TauCeti.unitDiscAut) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    discAutMap φ⁻¹ (discAutMap φ z) = z := by
  rw [← discAutMap_mul_of_mem_ball φ⁻¹ φ hz, inv_mul_cancel, discAutMap_one]

lemma discAutMap_inv_apply_of_mem_closedBall (φ : TauCeti.unitDiscAut) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    discAutMap φ⁻¹ (discAutMap φ z) = z := by
  rw [← discAutMap_mul_of_mem_closedBall φ⁻¹ φ hz, inv_mul_cancel, discAutMap_one]

lemma discAutMap_apply_inv_of_mem_ball (φ : TauCeti.unitDiscAut) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    discAutMap φ (discAutMap φ⁻¹ z) = z := by
  rw [← discAutMap_mul_of_mem_ball φ φ⁻¹ hz, mul_inv_cancel, discAutMap_one]

lemma discAutMap_apply_inv_of_mem_closedBall (φ : TauCeti.unitDiscAut) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    discAutMap φ (discAutMap φ⁻¹ z) = z := by
  rw [← discAutMap_mul_of_mem_closedBall φ φ⁻¹ hz, mul_inv_cancel, discAutMap_one]

/-- `discAutMap φ` maps `Metric.ball (0 : ℂ) 1` bijectively onto itself. -/
theorem bijOn_discAutMap_ball (φ : TauCeti.unitDiscAut) :
    BijOn (discAutMap φ) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  ⟨mapsTo_discAutMap_ball φ,
    fun _ hx _ hy h ↦ by
      rw [← discAutMap_inv_apply_of_mem_ball φ hx, h, discAutMap_inv_apply_of_mem_ball φ hy],
    fun w hw ↦ ⟨discAutMap φ⁻¹ w, mapsTo_discAutMap_ball φ⁻¹ hw,
      discAutMap_apply_inv_of_mem_ball φ hw⟩⟩

/-- `discAutMap φ` maps `Metric.sphere (0 : ℂ) 1` bijectively onto itself. -/
theorem bijOn_discAutMap_sphere (φ : TauCeti.unitDiscAut) :
    BijOn (discAutMap φ) (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) :=
  ⟨mapsTo_discAutMap_sphere φ,
    fun _ hx _ hy h ↦ by
      rw [← discAutMap_inv_apply_of_mem_closedBall φ (sphere_subset_closedBall hx), h,
        discAutMap_inv_apply_of_mem_closedBall φ (sphere_subset_closedBall hy)],
    fun w hw ↦ ⟨discAutMap φ⁻¹ w, mapsTo_discAutMap_sphere φ⁻¹ hw,
      discAutMap_apply_inv_of_mem_closedBall φ (sphere_subset_closedBall hw)⟩⟩

/-- `discAutMap φ` maps `Metric.closedBall (0 : ℂ) 1` bijectively onto itself. -/
theorem bijOn_discAutMap_closedBall (φ : TauCeti.unitDiscAut) :
    BijOn (discAutMap φ) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) :=
  ⟨mapsTo_discAutMap_closedBall φ,
    fun _ hx _ hy h ↦ by
      rw [← discAutMap_inv_apply_of_mem_closedBall φ hx, h,
        discAutMap_inv_apply_of_mem_closedBall φ hy],
    fun w hw ↦ ⟨discAutMap φ⁻¹ w, mapsTo_discAutMap_closedBall φ⁻¹ hw,
      discAutMap_apply_inv_of_mem_closedBall φ hw⟩⟩

/-- Explicit `HasDerivAt` formula for `discAutMap φ` at any point $z \in \overline{B(0, 1)}$. -/
theorem hasDerivAt_discAutMap_of_mem_closedBall (φ : TauCeti.unitDiscAut) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    let p := TauCeti.unitDiscAutEquivProd φ
    HasDerivAt (discAutMap φ)
      ((p.1 : ℂ) *
        ((1 - starRingEnd ℂ (p.2 : ℂ) * (p.2 : ℂ)) / (1 - starRingEnd ℂ (p.2 : ℂ) * z) ^ 2))
      z := by
  let p := TauCeti.unitDiscAutEquivProd φ
  have hden : 1 - starRingEnd ℂ (p.2 : ℂ) * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.mp hz) p.2.norm_lt_one
  exact (TauCeti.hasDerivAt_unitDiscMoebiusFormula (p.2 : ℂ) z hden).const_mul (p.1 : ℂ)

/-- The complex derivative of `discAutMap φ` never vanishes on the closed unit disc
$\overline{B(0, 1)}$. -/
theorem deriv_discAutMap_ne_zero_of_mem_closedBall (φ : TauCeti.unitDiscAut) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    deriv (discAutMap φ) z ≠ 0 := by
  let p := TauCeti.unitDiscAutEquivProd φ
  rw [(hasDerivAt_discAutMap_of_mem_closedBall φ hz).deriv]
  have hnum : 1 - starRingEnd ℂ (p.2 : ℂ) * (p.2 : ℂ) ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_unitDisc p.2 p.2
  have hden : (1 - starRingEnd ℂ (p.2 : ℂ) * z) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.mp hz) p.2.norm_lt_one)
  exact mul_ne_zero p.1.coe_ne_zero (div_ne_zero hnum hden)

/-- Two unit-disc automorphisms have the same planar extension on `Metric.ball (0 : ℂ) 1` if and
only if they are equal. -/
@[simp, grind =]
theorem discAutMap_eqOn_ball_iff {φ ψ : TauCeti.unitDiscAut} :
    EqOn (discAutMap φ) (discAutMap ψ) (ball (0 : ℂ) 1) ↔ φ = ψ := by
  refine ⟨fun h ↦ Subtype.ext <| Equiv.ext fun z ↦ Complex.UnitDisc.coe_injective ?_,
    fun h ↦ h ▸ eqOn_refl _ _⟩
  rw [← discAutMap_coe_unitDisc, ← discAutMap_coe_unitDisc]
  exact h (mem_ball_zero_iff.mpr z.norm_lt_one)

/-- Two unit-disc automorphisms have the same planar extension on `Metric.closedBall (0 : ℂ) 1` if
and only if they are equal. -/
@[simp, grind =]
theorem discAutMap_eqOn_closedBall_iff {φ ψ : TauCeti.unitDiscAut} :
    EqOn (discAutMap φ) (discAutMap ψ) (closedBall (0 : ℂ) 1) ↔ φ = ψ :=
  ⟨fun h ↦ discAutMap_eqOn_ball_iff.mp (h.mono ball_subset_closedBall),
    fun h ↦ h ▸ eqOn_refl _ _⟩

/-- Circle rotation $z \mapsto u z$ bundled as an element of `TauCeti.unitDiscAut`. -/
noncomputable def discRotation (u : Circle) : TauCeti.unitDiscAut :=
  ⟨TauCeti.unitDiscStandardAutomorphismEquiv u 0,
    TauCeti.unitDiscStandardAutomorphismEquiv_mem_unitDiscAut u 0⟩

lemma discRotation_def (u : Circle) :
    discRotation u =
      ⟨TauCeti.unitDiscStandardAutomorphismEquiv u 0,
        TauCeti.unitDiscStandardAutomorphismEquiv_mem_unitDiscAut u 0⟩ := rfl

@[simp, grind =]
lemma discAutMap_discRotation (u : Circle) (z : ℂ) :
    discAutMap (discRotation u) z = (u : ℂ) * z := by
  rw [discAutMap_eq_of_eq_standard rfl]
  simp

@[simp, grind =]
lemma discRotation_one : discRotation 1 = 1 := by
  rw [ ← discAutMap_eqOn_ball_iff]
  intro z _
  simp

@[simp, grind =]
lemma discRotation_mul (u v : Circle) :
    discRotation (u * v) = discRotation u * discRotation v := by
  rw [← discAutMap_eqOn_ball_iff]
  intro z hz
  rw [discAutMap_mul_of_mem_ball _ _ hz, discAutMap_discRotation, discAutMap_discRotation,
    discAutMap_discRotation, Circle.coe_mul, mul_assoc]

@[simp, grind =]
lemma discRotation_inv (u : Circle) :
    (discRotation u)⁻¹ = discRotation u⁻¹ := by
  apply mul_left_cancel (a := discRotation u)
  rw [mul_inv_cancel, ← discRotation_mul, mul_inv_cancel, discRotation_one]

/-- Circle rotations act faithfully via `discRotation`. -/
theorem discRotation_injective : Function.Injective discRotation := by
  intro u v h
  apply Circle.ext
  have hval := congrArg (fun φ ↦ discAutMap φ 1) h
  simpa only [discAutMap_discRotation, mul_one] using hval

@[simp, grind =]
theorem discRotation_eq_iff {u v : Circle} : discRotation u = discRotation v ↔ u = v :=
  discRotation_injective.eq_iff

/-- A disc automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$ fixes the origin if and only if
$\varphi$ is a rotation `discRotation u` for some $u \in \mathbb{T}$. -/
theorem discAutMap_zero_eq_zero_iff {φ : TauCeti.unitDiscAut} :
    discAutMap φ 0 = 0 ↔ ∃ u : Circle, φ = discRotation u := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · let p := TauCeti.unitDiscAutEquivProd φ
    have hp : (φ : Equiv.Perm Complex.UnitDisc) =
        TauCeti.unitDiscStandardAutomorphismEquiv p.1 p.2 :=
      TauCeti.unitDiscAutEquivProd_eq_iff.mp rfl
    rw [discAutMap_eq_of_eq_standard hp] at h0
    simp only [zero_sub, mul_zero, sub_zero, div_one, mul_neg, neg_eq_zero, mul_eq_zero,
      Circle.coe_ne_zero, false_or, Complex.UnitDisc.coe_eq_zero] at h0
    refine ⟨p.1, Subtype.ext ?_⟩
    rw [hp, h0]
    rfl
  · rintro ⟨u, rfl⟩
    simp

/-- Real-angle characterization of origin-fixing disc automorphisms: $\varphi(0) = 0$ if and only
if $\varphi(z) = e^{i\theta} z$ (`discRotation (Circle.exp θ)`) for some $\theta \in \mathbb{R}$. -/
theorem discAutMap_zero_eq_zero_iff_exists_real {φ : TauCeti.unitDiscAut} :
    discAutMap φ 0 = 0 ↔ ∃ θ : ℝ, φ = discRotation (Circle.exp θ) := by
  rw [discAutMap_zero_eq_zero_iff]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨arg u, by rw [Circle.exp_arg, hu]⟩, fun ⟨θ, hθ⟩ ↦ ⟨Circle.exp θ, hθ⟩⟩

/-- The special involutive disc automorphism $\tau_a(z) = (a - z) / (1 - \bar{a} z)$ for
$a \in \mathbb{D}$, equal to `TauCeti.unitDiscStandardAutomorphismEquiv (-1) a`. -/
noncomputable def specialDiscAut (a : Complex.UnitDisc) : TauCeti.unitDiscAut :=
  ⟨TauCeti.unitDiscStandardAutomorphismEquiv (-1) a,
    TauCeti.unitDiscStandardAutomorphismEquiv_mem_unitDiscAut (-1) a⟩

lemma specialDiscAut_def (a : Complex.UnitDisc) :
    specialDiscAut a =
      ⟨TauCeti.unitDiscStandardAutomorphismEquiv (-1) a,
        TauCeti.unitDiscStandardAutomorphismEquiv_mem_unitDiscAut (-1) a⟩ := rfl

/-- Explicit planar formula $\tau_a(z) = (a - z) / (1 - \bar{a} z)$ for `specialDiscAut a`. -/
lemma discAutMap_specialDiscAut (a : Complex.UnitDisc) (z : ℂ) :
    discAutMap (specialDiscAut a) z =
      ((a : ℂ) - z) / (1 - starRingEnd ℂ (a : ℂ) * z) := by
  rw [discAutMap_eq_of_eq_standard rfl]
  simp only [Circle.coe_neg, Circle.coe_one]
  ring

@[simp, grind =]
lemma specialDiscAut_inv (a : Complex.UnitDisc) :
    (specialDiscAut a)⁻¹ = specialDiscAut a := by
  apply Subtype.ext
  change (TauCeti.unitDiscStandardAutomorphismEquiv (-1) a).symm =
    TauCeti.unitDiscStandardAutomorphismEquiv (-1) a
  rw [TauCeti.unitDiscStandardAutomorphismEquiv_symm_eq]
  have hneg : (-1 : Circle)⁻¹ = -1 := by ext; simp
  have hsmul : (-1 : Circle) • (-a) = a := by ext; simp
  rw [hneg, hsmul]

@[simp, grind =]
lemma specialDiscAut_mul_self (a : Complex.UnitDisc) :
    specialDiscAut a * specialDiscAut a = 1 := by
  nth_rw 1 [← specialDiscAut_inv a]
  exact inv_mul_cancel (specialDiscAut a)

lemma specialDiscAut_zero : specialDiscAut 0 = discRotation (-1) := rfl

@[simp, grind =]
lemma discAutMap_specialDiscAut_zero (a : Complex.UnitDisc) :
    discAutMap (specialDiscAut a) 0 = (a : ℂ) := by
  rw [discAutMap_specialDiscAut]
  simp

@[simp, grind =]
lemma specialDiscAut_apply_self (a : Complex.UnitDisc) :
    (specialDiscAut a : Equiv.Perm Complex.UnitDisc) a = 0 :=
  TauCeti.unitDiscStandardAutomorphismEquiv_self (-1) a

@[grind =]
lemma discAutMap_specialDiscAut_self (a : Complex.UnitDisc) :
    discAutMap (specialDiscAut a) (a : ℂ) = 0 := by
  simp


/-- The interior point $1/2 \in \mathbb{D}$ bundled as an element of `Complex.UnitDisc`. -/
noncomputable def halfUnitDisc : Complex.UnitDisc :=
  Complex.UnitDisc.mk (1 / 2 : ℂ) (by norm_num)

lemma halfUnitDisc_def : halfUnitDisc = Complex.UnitDisc.mk (1 / 2 : ℂ) (by norm_num) := rfl

@[simp, grind =]
lemma coe_halfUnitDisc : (halfUnitDisc : ℂ) = 1 / 2 := Complex.UnitDisc.coe_mk _ _

end DiscAutomorphisms

/-! ### 3. Integral domain and analytic division (`dslope`) in $H^\infty$ and $A(\mathbb{D})$ -/

section DomainAndAnalyticDivision

/-- The Banach algebra $H^\infty(\mathbb{D})$ of bounded holomorphic functions on the open unit
disc is an integral domain, by the identity theorem on the connected open set $B(0, 1)$. -/
scoped instance instIsDomainHInftyBanachAlgBall :
    IsDomain (HInftyBanachAlg (ball (0 : ℂ) 1)) := by
  have : Nontrivial (HInftyBanachAlg (ball (0 : ℂ) 1)) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one <|
      congrArg (fun F : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ F.1 ⟨0, mem_ball_self zero_lt_one⟩) h⟩⟩
  have : NoZeroDivisors (HInftyBanachAlg (ball (0 : ℂ) 1)) :=
    { eq_zero_or_eq_zero_of_mul_eq_zero := fun {f g} hfg ↦ by
        by_contra! hne
        rcases hne with ⟨hf0, hg0⟩
        have hf_ex : ∃ z₀ : ball (0 : ℂ) 1, f.1 z₀ ≠ 0 := by
          by_contra! hall
          exact hf0 (Subtype.ext <| BoundedContinuousFunction.ext hall)
        rcases hf_ex with ⟨z₀, hz₀⟩
        let F := bcfZeroExtend f.1
        let G := bcfZeroExtend g.1
        have hF_ana : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) := f.2.analyticOnNhd isOpen_ball
        have hG_ana : AnalyticOnNhd ℂ G (ball (0 : ℂ) 1) := g.2.analyticOnNhd isOpen_ball
        have hFz₀ : F z₀.1 ≠ 0 := by
          dsimp only [F]
          rwa [bcfZeroExtend_of_mem f.1 z₀.2]
        have hF_nhds : ∀ᶠ z in 𝓝 z₀.1, F z ≠ 0 :=
          (hF_ana z₀.1 z₀.2).continuousAt.eventually_ne hFz₀
        have hG_ev : G =ᶠ[𝓝 z₀.1] 0 := by
          filter_upwards [isOpen_ball.mem_nhds z₀.2, hF_nhds] with z hz hFz
          have hmul : F z * G z = 0 := by
            dsimp only [F, G]
            rw [← bcfZeroExtend_mul_of_mem f g hz, hfg, bcfZeroExtend_of_mem _ hz]
            rfl
          exact (mul_eq_zero.mp hmul).resolve_left hFz
        have hG_zero : EqOn G 0 (ball (0 : ℂ) 1) :=
          hG_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            (convex_ball (0 : ℂ) 1).isPreconnected z₀.2 hG_ev
        refine hg0 (Subtype.ext <| BoundedContinuousFunction.ext fun z ↦ ?_)
        have hz := hG_zero z.2
        dsimp only [G] at hz
        rw [bcfZeroExtend_of_mem g.1 z.2] at hz
        exact hz }
  exact NoZeroDivisors.to_isDomain _

/-- The disc algebra $A(\mathbb{D})$ is an integral domain, via its injective restriction into
$H^\infty(\mathbb{D})$. -/
scoped instance instIsDomainDiskAlgebra : IsDomain DiskAlgebra :=
  Function.Injective.isDomain diskAlgebraToHInfty.toRingHom diskAlgebraToHInfty_injective

/-- Analytic linear-factor division in $H^\infty(\mathbb{D})$: for every
$f \in H^\infty(\mathbb{D})$ and $a \in B(0, 1)$, there exists $g \in H^\infty(\mathbb{D})$ such
that $f - f(a) = (z - a) g$. -/
theorem exists_hInfty_sub_eq_coord_sub_mul
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ∃ g : HInftyBanachAlg (ball (0 : ℂ) 1),
      f - algebraMap ℂ _ (f.1 ⟨a, ha⟩) = (hInftyCoord - algebraMap ℂ _ a) * g := by
  let F := bcfZeroExtend f.1
  have hdiff : DifferentiableOn ℂ (dslope F a) (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ha)).mpr f.2
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  let r : ℝ := (1 - ‖a‖) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hsub_ball : closedBall a r ⊆ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    have htri := norm_add_le a (z - a)
    rw [add_sub_cancel] at htri
    dsimp only [r] at hz
    linarith
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall a r).exists_bound_of_continuousOn
    (hdiff.continuousOn.mono hsub_ball)
  let M : ℝ := max 0 (max C₁ (2 * ‖f‖ / r))
  have hM_nn : 0 ≤ M := le_max_left _ _
  have hhol : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (dslope F a) := by
    refine ⟨hdiff, M, hM_nn, fun z hz ↦ ?_⟩
    by_cases hzr : z ∈ closedBall a r
    · exact (hC₁ z hzr).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [mem_closedBall, dist_eq_norm, not_le] at hzr
      have hza : z ≠ a := sub_ne_zero.mp (norm_pos_iff.mp (hr_pos.trans hzr))
      rw [dslope_of_ne F hza, slope_def_field, norm_div]
      have hnum : ‖F z - F a‖ ≤ 2 * ‖f‖ := by
        calc ‖F z - F a‖ ≤ ‖F z‖ + ‖F a‖ := norm_sub_le _ _
          _ ≤ ‖f‖ + ‖f‖ := add_le_add (norm_bcfZeroExtend_le_norm f z)
              (norm_bcfZeroExtend_le_norm f a)
          _ = 2 * ‖f‖ := (two_mul ‖f‖).symm
      have hdiv : ‖F z - F a‖ / ‖z - a‖ ≤ 2 * ‖f‖ / r := by
        calc ‖F z - F a‖ / ‖z - a‖ ≤ 2 * ‖f‖ / ‖z - a‖ :=
              div_le_div_of_nonneg_right hnum (norm_nonneg _)
          _ ≤ 2 * ‖f‖ / r :=
              div_le_div_of_nonneg_left (mul_nonneg zero_le_two (norm_nonneg f)) hr_pos hzr.le
      exact hdiv.trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨toHInftyBanachAlg hhol, Subtype.ext <| BoundedContinuousFunction.ext fun z ↦ ?_⟩
  have hval : (z.1 - a) * dslope F a z.1 = F z.1 - F a := sub_smul_dslope F a z.1
  dsimp only [F] at hval
  rw [bcfZeroExtend_of_mem f.1 z.2, bcfZeroExtend_of_mem f.1 ha] at hval
  simpa [Algebra.algebraMap_eq_smul_one] using hval.symm

/-- Analytic linear-factor division in $A(\mathbb{D})$: for every $f \in A(\mathbb{D})$ and
interior point $a \in B(0, 1)$, there exists $g \in A(\mathbb{D})$ such that
$f - f(a) = (z - a) g$. -/
theorem exists_diskAlgebra_sub_eq_coord_sub_mul
    (f : DiskAlgebra) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ∃ g : DiskAlgebra,
      f - algebraMap ℂ _ (f.1 ⟨a, ball_subset_closedBall ha⟩) =
        (diskCoord - algebraMap ℂ _ a) * g := by
  let F := diskZeroExtend f.1
  have hdiff : DifferentiableOn ℂ (dslope F a) (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ha)).mpr f.2
  have hcont : ContinuousOn (dslope F a) (closedBall (0 : ℂ) 1) := by
    intro z hz
    by_cases hzb : z ∈ ball (0 : ℂ) 1
    · exact (hdiff.continuousOn.continuousAt (isOpen_ball.mem_nhds hzb)).continuousWithinAt
    · have hza : z ≠ a := fun h ↦ hzb (h ▸ ha)
      have hquot_cont : ContinuousWithinAt (fun w : ℂ ↦ (F w - F a) / (w - a))
          (closedBall (0 : ℂ) 1) z :=
        ((continuousOn_diskZeroExtend f.1 z hz).sub continuousWithinAt_const).div
          (continuousWithinAt_id.sub continuousWithinAt_const) (sub_ne_zero.mpr hza)
      refine hquot_cont.congr_of_eventuallyEq ?_ (by rw [dslope_of_ne F hza, slope_def_field])
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hza)] with w hwa
      rw [dslope_of_ne F hwa, slope_def_field]
  let g₀ : C(closedBall (0 : ℂ) 1, ℂ) :=
    ⟨(closedBall (0 : ℂ) 1).domRestrict (dslope F a),
      continuousOn_iff_continuous_domRestrict.mp hcont⟩
  have hg_mem : g₀ ∈ DiskAlgebra := by
    rw [mem_diskAlgebra_iff]
    exact hdiff.congr fun z hz ↦ diskZeroExtend_of_mem g₀ (ball_subset_closedBall hz)
  refine ⟨⟨g₀, hg_mem⟩, Subtype.ext <| ContinuousMap.ext fun z ↦ ?_⟩
  have hval : (z.1 - a) * dslope F a z.1 = F z.1 - F a := sub_smul_dslope F a z.1
  dsimp only [F] at hval
  rw [diskZeroExtend_coe f z, diskZeroExtend_of_mem f.1 (ball_subset_closedBall ha)] at hval
  have hlhs : (f - algebraMap ℂ DiskAlgebra (f.1 ⟨a, ball_subset_closedBall ha⟩)).1 z =
      f.1 z - f.1 ⟨a, ball_subset_closedBall ha⟩ := by
    simp [Algebra.algebraMap_eq_smul_one]
  have hrhs : ((diskCoord - algebraMap ℂ DiskAlgebra a) * ⟨g₀, hg_mem⟩).1 z =
      (z.1 - a) * dslope F a z.1 := by
    change ((diskCoord - algebraMap ℂ DiskAlgebra a).1 z) * g₀ z = (z.1 - a) * dslope F a z.1
    simp [g₀, Algebra.algebraMap_eq_smul_one]
  exact hlhs.trans (hval.symm.trans hrhs.symm)

end DomainAndAnalyticDivision

/-! ### 5. Non-unital subalgebra composition automorphism interface -/


section RestrictionEquiv

variable {R A B F : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [NonUnitalNonAssocSemiring B] [Module R B] [FunLike F A B] [NonUnitalAlgHomClass F R A B]

/-- An `R`-linear multiplicative homomorphism $C : A \to B$ mapping a non-unital subalgebra
$S_1 \subseteq A$ bijectively onto $S_2 \subseteq B$ restricts to a bundled non-unital `R`-algebra
equivalence $S_1 \simeq_{\mathrm{na}} S_2$. -/
noncomputable def equivOfBijOn {S₁ : NonUnitalSubalgebra R A} {S₂ : NonUnitalSubalgebra R B}
    {C : F} (hC : Set.BijOn C S₁ S₂) : S₁ ≃ₙₐ[R] S₂ :=
  { hC.equiv with
    map_mul' := fun x y ↦ Subtype.ext <| map_mul C x.1 y.1
    map_add' := fun x y ↦ Subtype.ext <| map_add C x.1 y.1
    map_smul' := fun r x ↦ Subtype.ext <| map_smul C r x.1 }

theorem equivOfBijOn_def {S₁ : NonUnitalSubalgebra R A} {S₂ : NonUnitalSubalgebra R B}
    {C : F} (hC : Set.BijOn C S₁ S₂) :
    equivOfBijOn hC =
      { hC.equiv with
        map_mul' := fun x y ↦ Subtype.ext <| map_mul C x.1 y.1
        map_add' := fun x y ↦ Subtype.ext <| map_add C x.1 y.1
        map_smul' := fun r x ↦ Subtype.ext <| map_smul C r x.1 } := rfl

@[simp, grind =]
theorem coe_equivOfBijOn_apply {S₁ : NonUnitalSubalgebra R A} {S₂ : NonUnitalSubalgebra R B}
    {C : F} (hC : Set.BijOn C S₁ S₂) (f : S₁) :
    (equivOfBijOn hC f : B) = C f.1 := rfl

/-- Uniqueness characterization for `equivOfBijOn hC` by its pointwise values in `B`. -/
theorem eq_equivOfBijOn_iff {S₁ : NonUnitalSubalgebra R A} {S₂ : NonUnitalSubalgebra R B}
    {C : F} (hC : Set.BijOn C S₁ S₂) (T : S₁ ≃ₙₐ[R] S₂) :
    T = equivOfBijOn hC ↔ ∀ f : S₁, (T f : B) = C f.1 :=
  ⟨fun h f ↦ congrArg (fun E : S₁ ≃ₙₐ[R] S₂ ↦ (E f : B)) h,
    fun h ↦ NonUnitalAlgEquiv.ext fun f ↦ Subtype.ext (h f)⟩

/-- An `R`-linear multiplicative homomorphism $C : A \to B$ restricts to a non-unital `R`-algebra
equivalence $T : S_1 \simeq_{\mathrm{na}} S_2$ if and only if $C$ maps $S_1$ bijectively onto
$S_2$. -/
theorem exists_nonUnitalAlgEquiv_eq_iff (S₁ : NonUnitalSubalgebra R A)
    (S₂ : NonUnitalSubalgebra R B) (C : F) :
    (∃ T : S₁ ≃ₙₐ[R] S₂, ∀ f : S₁, (T f : B) = C f.1) ↔ Set.BijOn C S₁ S₂ := by
  refine ⟨fun ⟨T, hT⟩ ↦ ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩,
    fun hC ↦ ⟨equivOfBijOn hC, fun _ ↦ rfl⟩⟩
  · rw [← hT ⟨x, hx⟩]
    exact (T ⟨x, hx⟩).2
  · have hTx : (T ⟨x, hx⟩ : B) = (T ⟨y, hy⟩ : B) := by rw [hT, hT, hxy]
    exact congrArg Subtype.val (T.injective (Subtype.ext hTx))
  · refine ⟨(T.symm ⟨y, hy⟩ : A), (T.symm ⟨y, hy⟩).2, ?_⟩
    rw [← hT (T.symm ⟨y, hy⟩), NonUnitalAlgEquiv.apply_symm_apply]

end RestrictionEquiv

section AlgEquivBijOn

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- An `R`-algebra equivalence $C : A \simeq_R B$ maps a non-unital subalgebra $S_1 \subseteq A$
bijectively onto $S_2 \subseteq B$ if and only if $C(S_1) \subseteq S_2$ and
$C^{-1}(S_2) \subseteq S_1$. -/
theorem bijOn_algEquiv_iff (S₁ : NonUnitalSubalgebra R A) (S₂ : NonUnitalSubalgebra R B)
    (C : A ≃ₐ[R] B) :
    Set.BijOn C S₁ S₂ ↔ Set.MapsTo C S₁ S₂ ∧ Set.MapsTo C.symm S₂ S₁ := by
  refine ⟨fun hC ↦ ⟨hC.mapsTo, fun y hy ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hC.surjOn hy
    simpa only [AlgEquiv.symm_apply_apply] using hx
  · refine ⟨h₁, C.injective.injOn, fun y hy ↦ ⟨C.symm y, h₂ hy, C.apply_symm_apply y⟩⟩

/-- Coercing `(equivOfBijOn hC).symm g` to `A` agrees with `C.symm g.1` for `C : A ≃ₐ[R] B`. -/
@[simp, grind =]
theorem coe_equivOfBijOn_symm_apply {S₁ : NonUnitalSubalgebra R A} {S₂ : NonUnitalSubalgebra R B}
    {C : A ≃ₐ[R] B} (hC : Set.BijOn C S₁ S₂) (g : S₂) :
    ((equivOfBijOn hC).symm g : A) = C.symm g.1 := by
  apply C.injective
  rw [AlgEquiv.apply_symm_apply, ← coe_equivOfBijOn_apply hC,
    NonUnitalAlgEquiv.apply_symm_apply]

end AlgEquivBijOn


end Papers.arxiv_2412_03245
