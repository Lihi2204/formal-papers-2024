module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Vilmos Komornik, Mauricio
   Sepúlveda, Octavio Vera, "Stability of the Rao-Nakra sandwich beam with a dissipation of
   fractional derivative type: theoretical and numerical study", arXiv:2405.18619v1,
   https://arxiv.org/abs/2405.18619, DOI: https://doi.org/10.1002/mma.10707. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.ComplexIntervalHigher.ClampedDomains

import Mathlib.Topology.UniformSpace.Equiv

/-!
# Concrete Rao–Nakra State and Energy Hilbert Spaces

Defines the concrete complex Hilbert spaces and Poincaré-coercive compact inclusion for the
Rao–Nakra sandwich beam (`\eqref{102}`, `\eqref{301}`–`\eqref{302}`, Section 4.1) of Ammari,
Komornik, Sepúlveda, and Vera (`arXiv:2405.18619v1`):

- `RaoNakraStateSpace ℓ`: `H = (L²(0, ℓ; ℂ))³`, with coordinate projections
  `raoNakraStateProjU`, `raoNakraStateProjV`, `raoNakraStateProjW`.
- `RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk`:
  `V = H¹₀(0, ℓ; ℂ)² × H²₀(0, ℓ; ℂ)` with weighted energy inner product `\eqref{302}`.
- `raoNakraInclusion`: canonical compact, dense-range, injective embedding `V →L[ℂ] H`.
- `raoNakraCoercivityConst`: explicit Poincaré coercivity constant `c₀ > 0` satisfying
  `c₀ * ‖j X‖_H ≤ ‖X‖_V`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Sobolev
open scoped NNReal Topology InnerProductSpace Sobolev

namespace Papers.arxiv_2405_18619

/-! ### Section 1: State space `H = (L²(0, ℓ; ℂ))³` -/

section StateSpace

/-- Concrete state Hilbert space `H = (L²(0, ℓ; ℂ))³` for `(U, V, W)` on `(0, ℓ)`. -/
structure RaoNakraStateSpace (ℓ : ℝ) where
  /-- Lower-layer longitudinal velocity/state component in `L²(0, ℓ; ℂ)`. -/
  u : Lp ℂ 2 (volume.restrict (Ioo 0 ℓ))
  /-- Upper-layer longitudinal velocity/state component in `L²(0, ℓ; ℂ)`. -/
  v : Lp ℂ 2 (volume.restrict (Ioo 0 ℓ))
  /-- Transverse velocity/state component in `L²(0, ℓ; ℂ)`. -/
  w : Lp ℂ 2 (volume.restrict (Ioo 0 ℓ))

@[ext]
theorem RaoNakraStateSpace.ext {ℓ : ℝ} {X Y : RaoNakraStateSpace ℓ}
    (hu : X.u = Y.u) (hv : X.v = Y.v) (hw : X.w = Y.w) : X = Y := by
  cases X; cases Y; congr

section StateOps

variable {ℓ : ℝ}

instance instAddCommGroupRaoNakraStateSpace : AddCommGroup (RaoNakraStateSpace ℓ) :=
  let _ : Zero (RaoNakraStateSpace ℓ) := ⟨⟨0, 0, 0⟩⟩
  let _ : Add (RaoNakraStateSpace ℓ) := ⟨fun X Y ↦ ⟨X.u + Y.u, X.v + Y.v, X.w + Y.w⟩⟩
  let _ : Neg (RaoNakraStateSpace ℓ) := ⟨fun X ↦ ⟨-X.u, -X.v, -X.w⟩⟩
  let _ : Sub (RaoNakraStateSpace ℓ) := ⟨fun X Y ↦ ⟨X.u - Y.u, X.v - Y.v, X.w - Y.w⟩⟩
  let _ : SMul ℕ (RaoNakraStateSpace ℓ) := ⟨fun n X ↦ ⟨n • X.u, n • X.v, n • X.w⟩⟩
  let _ : SMul ℤ (RaoNakraStateSpace ℓ) := ⟨fun n X ↦ ⟨n • X.u, n • X.v, n • X.w⟩⟩
  Function.Injective.addCommGroup (fun X : RaoNakraStateSpace ℓ ↦ ((X.u, X.v), X.w))
    (fun _ _ h ↦ RaoNakraStateSpace.ext (congrArg (·.1.1) h) (congrArg (·.1.2) h)
      (congrArg (·.2) h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleComplexRaoNakraStateSpace : Module ℂ (RaoNakraStateSpace ℓ) :=
  let _ : SMul ℂ (RaoNakraStateSpace ℓ) := ⟨fun c X ↦ ⟨c • X.u, c • X.v, c • X.w⟩⟩
  Function.Injective.module ℂ
    { toFun := fun X : RaoNakraStateSpace ℓ ↦ ((X.u, X.v), X.w)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ RaoNakraStateSpace.ext (congrArg (·.1.1) h) (congrArg (·.1.2) h)
      (congrArg (·.2) h))
    (fun _ _ ↦ rfl)

@[simp, grind =] theorem RaoNakraStateSpace.zero_u : (0 : RaoNakraStateSpace ℓ).u = 0 := rfl
@[simp, grind =] theorem RaoNakraStateSpace.zero_v : (0 : RaoNakraStateSpace ℓ).v = 0 := rfl
@[simp, grind =] theorem RaoNakraStateSpace.zero_w : (0 : RaoNakraStateSpace ℓ).w = 0 := rfl
@[simp, grind =] theorem RaoNakraStateSpace.add_u (X Y : RaoNakraStateSpace ℓ) :
    (X + Y).u = X.u + Y.u := rfl
@[simp, grind =] theorem RaoNakraStateSpace.add_v (X Y : RaoNakraStateSpace ℓ) :
    (X + Y).v = X.v + Y.v := rfl
@[simp, grind =] theorem RaoNakraStateSpace.add_w (X Y : RaoNakraStateSpace ℓ) :
    (X + Y).w = X.w + Y.w := rfl
@[simp, grind =] theorem RaoNakraStateSpace.neg_u (X : RaoNakraStateSpace ℓ) :
    (-X).u = -X.u := rfl
@[simp, grind =] theorem RaoNakraStateSpace.neg_v (X : RaoNakraStateSpace ℓ) :
    (-X).v = -X.v := rfl
@[simp, grind =] theorem RaoNakraStateSpace.neg_w (X : RaoNakraStateSpace ℓ) :
    (-X).w = -X.w := rfl
@[simp, grind =] theorem RaoNakraStateSpace.sub_u (X Y : RaoNakraStateSpace ℓ) :
    (X - Y).u = X.u - Y.u := rfl
@[simp, grind =] theorem RaoNakraStateSpace.sub_v (X Y : RaoNakraStateSpace ℓ) :
    (X - Y).v = X.v - Y.v := rfl
@[simp, grind =] theorem RaoNakraStateSpace.sub_w (X Y : RaoNakraStateSpace ℓ) :
    (X - Y).w = X.w - Y.w := rfl
@[simp, grind =] theorem RaoNakraStateSpace.smul_u (c : ℂ) (X : RaoNakraStateSpace ℓ) :
    (c • X).u = c • X.u := rfl
@[simp, grind =] theorem RaoNakraStateSpace.smul_v (c : ℂ) (X : RaoNakraStateSpace ℓ) :
    (c • X).v = c • X.v := rfl
@[simp, grind =] theorem RaoNakraStateSpace.smul_w (c : ℂ) (X : RaoNakraStateSpace ℓ) :
    (c • X).w = c • X.w := rfl

/-- Forward map from `RaoNakraStateSpace ℓ` into the `L²`-product Hilbert space. -/
@[expose]
def RaoNakraStateSpace.toModel (X : RaoNakraStateSpace ℓ) :
    WithLp 2 (WithLp 2 (Lp ℂ 2 (volume.restrict (Ioo 0 ℓ)) ×
        Lp ℂ 2 (volume.restrict (Ioo 0 ℓ))) ×
      Lp ℂ 2 (volume.restrict (Ioo 0 ℓ))) :=
  WithLp.toLp 2 (WithLp.toLp 2 (X.u, X.v), X.w)

instance instNormedAddCommGroupRaoNakraStateSpace : NormedAddCommGroup (RaoNakraStateSpace ℓ) :=
  NormedAddCommGroup.induced (RaoNakraStateSpace ℓ)
    (WithLp 2 (WithLp 2 (Lp ℂ 2 (volume.restrict (Ioo 0 ℓ)) ×
        Lp ℂ 2 (volume.restrict (Ioo 0 ℓ))) ×
      Lp ℂ 2 (volume.restrict (Ioo 0 ℓ))))
    ({ toFun := RaoNakraStateSpace.toModel
       map_zero' := rfl
       map_add' := fun _ _ ↦ rfl } :
      RaoNakraStateSpace ℓ →+ _)
    (fun _ _ h ↦ by
      have h' := congrArg WithLp.ofLp h
      have h1 := congrArg (fun p ↦ WithLp.ofLp p.1) h'
      exact RaoNakraStateSpace.ext (congrArg Prod.fst h1) (congrArg Prod.snd h1)
        (congrArg Prod.snd h'))

instance instInnerProductSpaceComplexRaoNakraStateSpace :
    InnerProductSpace ℂ (RaoNakraStateSpace ℓ) where
  norm_smul_le c X := by
    have h1 : ‖c • X‖ = ‖RaoNakraStateSpace.toModel (c • X)‖ := rfl
    have h2 : ‖X‖ = ‖RaoNakraStateSpace.toModel X‖ := rfl
    have hsm : RaoNakraStateSpace.toModel (c • X) = c • RaoNakraStateSpace.toModel X := rfl
    rw [h1, h2, hsm]
    exact norm_smul_le c (RaoNakraStateSpace.toModel X)
  inner X Y := ⟪RaoNakraStateSpace.toModel X, RaoNakraStateSpace.toModel Y⟫_ℂ
  norm_sq_eq_re_inner X := norm_sq_eq_re_inner (RaoNakraStateSpace.toModel X)
  conj_inner_symm _ _ := inner_conj_symm _ _
  add_left X Y Z := by
    have hadd : RaoNakraStateSpace.toModel (X + Y) =
        RaoNakraStateSpace.toModel X + RaoNakraStateSpace.toModel Y := rfl
    change ⟪RaoNakraStateSpace.toModel (X + Y), RaoNakraStateSpace.toModel Z⟫_ℂ = _
    rw [hadd, inner_add_left]
  smul_left X Y c := by
    have hsm : RaoNakraStateSpace.toModel (c • X) = c • RaoNakraStateSpace.toModel X := rfl
    change ⟪RaoNakraStateSpace.toModel (c • X), RaoNakraStateSpace.toModel Y⟫_ℂ = _
    rw [hsm, inner_smul_left]

private lemma lp_real_smul_eq (r : ℝ) (f : Lp ℂ 2 (volume.restrict (Ioo 0 ℓ))) :
    r • f = (r : ℂ) • f :=
  Lp.ext <| by
    filter_upwards [Lp.coeFn_smul r f, Lp.coeFn_smul (r : ℂ) f] with x h1 h2
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]

@[simp, grind =] theorem RaoNakraStateSpace.smul_real_u (r : ℝ) (X : RaoNakraStateSpace ℓ) :
    (r • X).u = r • X.u := by
  change ((r : ℂ) • X).u = r • X.u
  exact (lp_real_smul_eq r X.u).symm

@[simp, grind =] theorem RaoNakraStateSpace.smul_real_v (r : ℝ) (X : RaoNakraStateSpace ℓ) :
    (r • X).v = r • X.v := by
  change ((r : ℂ) • X).v = r • X.v
  exact (lp_real_smul_eq r X.v).symm

@[simp, grind =] theorem RaoNakraStateSpace.smul_real_w (r : ℝ) (X : RaoNakraStateSpace ℓ) :
    (r • X).w = r • X.w := by
  change ((r : ℂ) • X).w = r • X.w
  exact (lp_real_smul_eq r X.w).symm

@[simp, grind =]
theorem RaoNakraStateSpace.inner_apply (X Y : RaoNakraStateSpace ℓ) :
    ⟪X, Y⟫_ℂ = ⟪X.u, Y.u⟫_ℂ + ⟪X.v, Y.v⟫_ℂ + ⟪X.w, Y.w⟫_ℂ := by
  have hdef : ⟪X, Y⟫_ℂ = ⟪RaoNakraStateSpace.toModel X, RaoNakraStateSpace.toModel Y⟫_ℂ := rfl
  rw [hdef, RaoNakraStateSpace.toModel, RaoNakraStateSpace.toModel,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply]

@[simp, grind =]
theorem RaoNakraStateSpace.norm_sq_eq (X : RaoNakraStateSpace ℓ) :
    ‖X‖ ^ 2 = ‖X.u‖ ^ 2 + ‖X.v‖ ^ 2 + ‖X.w‖ ^ 2 := by
  have hX : (⟪X, X⟫_ℂ).re = ‖X‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) X
  have hu : (⟪X.u, X.u⟫_ℂ).re = ‖X.u‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) X.u
  have hv : (⟪X.v, X.v⟫_ℂ).re = ‖X.v‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) X.v
  have hw : (⟪X.w, X.w⟫_ℂ).re = ‖X.w‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) X.w
  rw [← hX, RaoNakraStateSpace.inner_apply, Complex.add_re, Complex.add_re, hu, hv, hw]

private def RaoNakraStateSpace.toModelLinearIsometryEquiv :
    RaoNakraStateSpace ℓ ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (Lp ℂ 2 (volume.restrict (Ioo 0 ℓ)) ×
          Lp ℂ 2 (volume.restrict (Ioo 0 ℓ))) ×
        Lp ℂ 2 (volume.restrict (Ioo 0 ℓ))) where
  toFun := RaoNakraStateSpace.toModel
  invFun Y := ⟨(WithLp.ofLp (WithLp.ofLp Y).1).1, (WithLp.ofLp (WithLp.ofLp Y).1).2,
    (WithLp.ofLp Y).2⟩
  left_inv _ := RaoNakraStateSpace.ext rfl rfl rfl
  right_inv _ := WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 rfl) rfl)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' X := by
    have hsq : ‖RaoNakraStateSpace.toModel X‖ ^ 2 = ‖X‖ ^ 2 := by
      rw [RaoNakraStateSpace.toModel, WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_norm_sq_eq_of_L2, RaoNakraStateSpace.norm_sq_eq]; rfl
    exact le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq.le)
      (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq.symm.le)

instance instCompleteSpaceRaoNakraStateSpace : CompleteSpace (RaoNakraStateSpace ℓ) :=
  (Equiv.toUniformEquivOfIsUniformInducing
    (RaoNakraStateSpace.toModelLinearIsometryEquiv (ℓ := ℓ)).toEquiv
    (RaoNakraStateSpace.toModelLinearIsometryEquiv (ℓ := ℓ)).isometry.isUniformInducing
    ).completeSpace_iff.mpr inferInstance

/-- Continuous linear projection onto the `u`-component of `RaoNakraStateSpace ℓ`. -/
def raoNakraStateProjU (ℓ : ℝ) :
    RaoNakraStateSpace ℓ →L[ℂ] Lp ℂ 2 (volume.restrict (Ioo 0 ℓ)) :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ X.u
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun X ↦ by
      rw [one_mul]
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) <| by
        change ‖X.u‖ ^ 2 ≤ ‖X‖ ^ 2
        rw [RaoNakraStateSpace.norm_sq_eq]; nlinarith [sq_nonneg ‖X.v‖, sq_nonneg ‖X.w‖]

/-- Continuous linear projection onto the `v`-component of `RaoNakraStateSpace ℓ`. -/
def raoNakraStateProjV (ℓ : ℝ) :
    RaoNakraStateSpace ℓ →L[ℂ] Lp ℂ 2 (volume.restrict (Ioo 0 ℓ)) :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ X.v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun X ↦ by
      rw [one_mul]
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) <| by
        change ‖X.v‖ ^ 2 ≤ ‖X‖ ^ 2
        rw [RaoNakraStateSpace.norm_sq_eq]; nlinarith [sq_nonneg ‖X.u‖, sq_nonneg ‖X.w‖]

/-- Continuous linear projection onto the `w`-component of `RaoNakraStateSpace ℓ`. -/
def raoNakraStateProjW (ℓ : ℝ) :
    RaoNakraStateSpace ℓ →L[ℂ] Lp ℂ 2 (volume.restrict (Ioo 0 ℓ)) :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ X.w
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun X ↦ by
      rw [one_mul]
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) <| by
        change ‖X.w‖ ^ 2 ≤ ‖X‖ ^ 2
        rw [RaoNakraStateSpace.norm_sq_eq]; nlinarith [sq_nonneg ‖X.u‖, sq_nonneg ‖X.v‖]

@[simp, grind =] theorem raoNakraStateProjU_apply (X : RaoNakraStateSpace ℓ) :
    raoNakraStateProjU ℓ X = X.u := by
  dsimp [raoNakraStateProjU]
@[simp, grind =] theorem raoNakraStateProjV_apply (X : RaoNakraStateSpace ℓ) :
    raoNakraStateProjV ℓ X = X.v := by
  dsimp [raoNakraStateProjV]
@[simp, grind =] theorem raoNakraStateProjW_apply (X : RaoNakraStateSpace ℓ) :
    raoNakraStateProjW ℓ X = X.w := by
  dsimp [raoNakraStateProjW]

/-- `RaoNakraStateSpace ℓ` is nontrivial whenever `ℓ > 0`. -/
theorem nontrivial_raoNakraStateSpace {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Nontrivial (RaoNakraStateSpace ℓ) := by
  let _ : IsFiniteMeasure (volume.restrict (Ioo 0 ℓ)) := Real.isFiniteMeasure_restrict_Ioo 0 ℓ
  let f : Lp ℂ 2 (volume.restrict (Ioo 0 ℓ)) := Lp.const 2 (volume.restrict (Ioo 0 ℓ)) (1 : ℂ)
  refine ⟨⟨⟨f, 0, 0⟩, 0, fun h ↦ ?_⟩⟩
  have hf : f = 0 := congrArg RaoNakraStateSpace.u h
  have h1 : (f : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 ℓ)] fun _ ↦ (1 : ℂ) :=
    Lp.coeFn_const 2 (volume.restrict (Ioo 0 ℓ)) (1 : ℂ)
  have h0 : (f : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 ℓ)] 0 := by
    rw [hf]; exact Lp.coeFn_zero ℂ 2 _
  have hne : (ae (volume.restrict (Ioo 0 ℓ))).NeBot := ae_restrict_neBot.2 (by simp [hℓ])
  obtain ⟨_, hx1, hx0⟩ := (h1.and h0).exists
  exact one_ne_zero (hx1.symm.trans hx0)

end StateOps

end StateSpace

/-! ### Section 2: Energy space `V = H¹₀(0, ℓ; ℂ)² × H²₀(0, ℓ; ℂ)` and compact inclusion -/

section EnergySpace

/-- Concrete energy Hilbert space `V = H¹₀(0, ℓ; ℂ) × H¹₀(0, ℓ; ℂ) × H²₀(0, ℓ; ℂ)` equipped with
the weighted Rao–Nakra energy inner product `\eqref{302}`:
`⟪X, Y⟫_V = ϑ ⟪u_x, ũ_x⟫ + χ ⟪v_x, ṽ_x⟫ + ζ ⟪w_{xx}, w̃_{xx}⟫ +
k ⟪-u + v + γ w_x, -ũ + ṽ + γ w̃_x⟫`. -/
structure RaoNakraEnergySpace (ℓ ϑ χ ζ k γ : ℝ) (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (hχ : 0 < χ)
    (hζ : 0 < ζ) (hk : 0 ≤ k) where
  /-- Lower-layer longitudinal displacement in `H¹₀(0, ℓ; ℂ)`. -/
  u : H10Complex 0 ℓ
  /-- Upper-layer longitudinal displacement in `H¹₀(0, ℓ; ℂ)`. -/
  v : H10Complex 0 ℓ
  /-- Transverse displacement in `H²₀(0, ℓ; ℂ)`. -/
  w : H20Complex 0 ℓ

@[ext]
theorem RaoNakraEnergySpace.ext {ℓ ϑ χ ζ k γ : ℝ} {hℓ : 0 < ℓ} {hϑ : 0 < ϑ} {hχ : 0 < χ}
    {hζ : 0 < ζ} {hk : 0 ≤ k} {X Y : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk}
    (hu : X.u = Y.u) (hv : X.v = Y.v) (hw : X.w = Y.w) : X = Y := by
  cases X; cases Y; congr

section EnergyOps

variable {ℓ ϑ χ ζ k γ : ℝ} {hℓ : 0 < ℓ} {hϑ : 0 < ϑ} {hχ : 0 < χ} {hζ : 0 < ζ} {hk : 0 ≤ k}

instance instAddCommGroupRaoNakraEnergySpace :
    AddCommGroup (RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :=
  let _ : Zero (RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) := ⟨⟨0, 0, 0⟩⟩
  let _ : Add (RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :=
    ⟨fun X Y ↦ ⟨X.u + Y.u, X.v + Y.v, X.w + Y.w⟩⟩
  let _ : Neg (RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) := ⟨fun X ↦ ⟨-X.u, -X.v, -X.w⟩⟩
  let _ : Sub (RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :=
    ⟨fun X Y ↦ ⟨X.u - Y.u, X.v - Y.v, X.w - Y.w⟩⟩
  let _ : SMul ℕ (RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :=
    ⟨fun n X ↦ ⟨n • X.u, n • X.v, n • X.w⟩⟩
  let _ : SMul ℤ (RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :=
    ⟨fun n X ↦ ⟨n • X.u, n • X.v, n • X.w⟩⟩
  Function.Injective.addCommGroup
    (fun X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk ↦ ((X.u, X.v), X.w))
    (fun _ _ h ↦ RaoNakraEnergySpace.ext (congrArg (·.1.1) h) (congrArg (·.1.2) h)
      (congrArg (·.2) h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleComplexRaoNakraEnergySpace :
    Module ℂ (RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :=
  let _ : SMul ℂ (RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :=
    ⟨fun c X ↦ ⟨c • X.u, c • X.v, c • X.w⟩⟩
  Function.Injective.module ℂ
    { toFun := fun X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk ↦ ((X.u, X.v), X.w)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ RaoNakraEnergySpace.ext (congrArg (·.1.1) h) (congrArg (·.1.2) h)
      (congrArg (·.2) h))
    (fun _ _ ↦ rfl)

@[simp, grind =] theorem RaoNakraEnergySpace.zero_u :
    (0 : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).u = 0 := rfl
@[simp, grind =] theorem RaoNakraEnergySpace.zero_v :
    (0 : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).v = 0 := rfl
@[simp, grind =] theorem RaoNakraEnergySpace.zero_w :
    (0 : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).w = 0 := rfl
@[simp, grind =] theorem RaoNakraEnergySpace.add_u
    (X Y : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) : (X + Y).u = X.u + Y.u := rfl
@[simp, grind =] theorem RaoNakraEnergySpace.add_v
    (X Y : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) : (X + Y).v = X.v + Y.v := rfl
@[simp, grind =] theorem RaoNakraEnergySpace.add_w
    (X Y : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) : (X + Y).w = X.w + Y.w := rfl
@[simp, grind =] theorem RaoNakraEnergySpace.neg_u
    (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) : (-X).u = -X.u := rfl
@[simp, grind =] theorem RaoNakraEnergySpace.neg_v
    (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) : (-X).v = -X.v := rfl
@[simp, grind =] theorem RaoNakraEnergySpace.neg_w
    (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) : (-X).w = -X.w := rfl
@[simp, grind =] theorem RaoNakraEnergySpace.sub_u
    (X Y : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) : (X - Y).u = X.u - Y.u := rfl
@[simp, grind =] theorem RaoNakraEnergySpace.sub_v
    (X Y : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) : (X - Y).v = X.v - Y.v := rfl
@[simp, grind =] theorem RaoNakraEnergySpace.sub_w
    (X Y : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) : (X - Y).w = X.w - Y.w := rfl
@[simp, grind =] theorem RaoNakraEnergySpace.smul_u (c : ℂ)
    (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) : (c • X).u = c • X.u := rfl
@[simp, grind =] theorem RaoNakraEnergySpace.smul_v (c : ℂ)
    (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) : (c • X).v = c • X.v := rfl
@[simp, grind =] theorem RaoNakraEnergySpace.smul_w (c : ℂ)
    (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) : (c • X).w = c • X.w := rfl

/-- Core shear strain `-u + v + γ w_x` viewed in `H¹₀(0, ℓ; ℂ)`. -/
def RaoNakraEnergySpace.shearStrainH10
    (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) : H10Complex 0 ℓ :=
  -X.u + X.v + (γ : ℂ) • H20Complex.derivToH10ComplexL hℓ X.w

/-- Definitional unfolding of `RaoNakraEnergySpace.shearStrainH10`. -/
theorem RaoNakraEnergySpace.shearStrainH10_def
    (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :
    X.shearStrainH10 = -X.u + X.v + (γ : ℂ) • H20Complex.derivToH10ComplexL hℓ X.w := by
  unfold RaoNakraEnergySpace.shearStrainH10; rfl

/-- Core shear strain `-u + v + γ w_x` viewed in `L²(0, ℓ; ℂ)`. -/
def RaoNakraEnergySpace.shearStrain
    (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :
    Lp ℂ 2 (volume.restrict (Ioo 0 ℓ)) :=
  H10Complex.valueL 0 ℓ X.shearStrainH10

theorem RaoNakraEnergySpace.shearStrain_def
    (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :
    X.shearStrain = H10Complex.valueL 0 ℓ X.shearStrainH10 := by
  unfold RaoNakraEnergySpace.shearStrain; rfl

@[simp, grind =]
theorem RaoNakraEnergySpace.shearStrain_eq
    (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :
    X.shearStrain =
      -H10Complex.valueL 0 ℓ X.u + H10Complex.valueL 0 ℓ X.v +
        (γ : ℂ) • H20Complex.deriv1L 0 ℓ X.w := by
  rw [RaoNakraEnergySpace.shearStrain_def, RaoNakraEnergySpace.shearStrainH10_def, map_add,
    map_add, map_neg, map_smul, H20Complex.valueL_derivToH10ComplexL hℓ]

theorem RaoNakraEnergySpace.shearStrainH10_add
    (X Y : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :
    (X + Y).shearStrainH10 = X.shearStrainH10 + Y.shearStrainH10 := by
  simp only [RaoNakraEnergySpace.shearStrainH10_def, RaoNakraEnergySpace.add_u,
    RaoNakraEnergySpace.add_v, RaoNakraEnergySpace.add_w, map_add, smul_add]
  abel

theorem RaoNakraEnergySpace.shearStrainH10_smul (c : ℂ)
    (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :
    (c • X).shearStrainH10 = c • X.shearStrainH10 := by
  simp only [RaoNakraEnergySpace.shearStrainH10_def, RaoNakraEnergySpace.smul_u,
    RaoNakraEnergySpace.smul_v, RaoNakraEnergySpace.smul_w, map_smul, smul_add, smul_neg,
    smul_comm (γ : ℂ) c]

theorem RaoNakraEnergySpace.shearStrain_add
    (X Y : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :
    (X + Y).shearStrain = X.shearStrain + Y.shearStrain := by
  simp only [RaoNakraEnergySpace.shearStrain_def, RaoNakraEnergySpace.shearStrainH10_add, map_add]

theorem RaoNakraEnergySpace.shearStrain_smul (c : ℂ)
    (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :
    (c • X).shearStrain = c • X.shearStrain := by
  simp only [RaoNakraEnergySpace.shearStrain_def, RaoNakraEnergySpace.shearStrainH10_smul,
    map_smul]

/-- Forward energy map into `(L²(0, ℓ; ℂ))⁴`, scaling the four energy components by
`√ϑ`, `√χ`, `√ζ`, and `√k`. -/
@[expose]
def RaoNakraEnergySpace.toModel
    (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :
    WithLp 2 (WithLp 2 (Lp ℂ 2 (volume.restrict (Ioo 0 ℓ)) ×
          Lp ℂ 2 (volume.restrict (Ioo 0 ℓ))) ×
        WithLp 2 (Lp ℂ 2 (volume.restrict (Ioo 0 ℓ)) ×
          Lp ℂ 2 (volume.restrict (Ioo 0 ℓ)))) :=
  WithLp.toLp 2
    (WithLp.toLp 2 (((Real.sqrt ϑ : ℝ) : ℂ) • H10Complex.derivL 0 ℓ X.u,
        ((Real.sqrt χ : ℝ) : ℂ) • H10Complex.derivL 0 ℓ X.v),
      WithLp.toLp 2 (((Real.sqrt ζ : ℝ) : ℂ) • H20Complex.deriv2L 0 ℓ X.w,
        ((Real.sqrt k : ℝ) : ℂ) • X.shearStrain))

instance instNormedAddCommGroupRaoNakraEnergySpace :
    NormedAddCommGroup (RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :=
  NormedAddCommGroup.induced (RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)
    (WithLp 2 (WithLp 2 (Lp ℂ 2 (volume.restrict (Ioo 0 ℓ)) ×
        Lp ℂ 2 (volume.restrict (Ioo 0 ℓ))) ×
      WithLp 2 (Lp ℂ 2 (volume.restrict (Ioo 0 ℓ)) ×
        Lp ℂ 2 (volume.restrict (Ioo 0 ℓ)))))
    ({ toFun := RaoNakraEnergySpace.toModel
       map_zero' := WithLp.ofLp_injective 2 <| Prod.ext
         (WithLp.ofLp_injective 2 <| Prod.ext
           (by change ((Real.sqrt ϑ : ℝ) : ℂ) • H10Complex.derivL 0 ℓ 0 = 0
               rw [map_zero, smul_zero])
           (by change ((Real.sqrt χ : ℝ) : ℂ) • H10Complex.derivL 0 ℓ 0 = 0
               rw [map_zero, smul_zero]))
         (WithLp.ofLp_injective 2 <| Prod.ext
           (by change ((Real.sqrt ζ : ℝ) : ℂ) • H20Complex.deriv2L 0 ℓ 0 = 0
               rw [map_zero, smul_zero])
           (by change ((Real.sqrt k : ℝ) : ℂ) •
                 (0 : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).shearStrain = 0
               simp only [RaoNakraEnergySpace.shearStrain_eq, RaoNakraEnergySpace.zero_u,
                 RaoNakraEnergySpace.zero_v, RaoNakraEnergySpace.zero_w,
                 map_zero, neg_zero, add_zero, smul_zero]))
       map_add' := fun X Y ↦ WithLp.ofLp_injective 2 <| Prod.ext
         (WithLp.ofLp_injective 2 <| Prod.ext
           (by change ((Real.sqrt ϑ : ℝ) : ℂ) • H10Complex.derivL 0 ℓ (X.u + Y.u) = _
               rw [map_add, smul_add]; rfl)
           (by change ((Real.sqrt χ : ℝ) : ℂ) • H10Complex.derivL 0 ℓ (X.v + Y.v) = _
               rw [map_add, smul_add]; rfl))
         (WithLp.ofLp_injective 2 <| Prod.ext
           (by change ((Real.sqrt ζ : ℝ) : ℂ) • H20Complex.deriv2L 0 ℓ (X.w + Y.w) = _
               rw [map_add, smul_add]; rfl)
           (by change ((Real.sqrt k : ℝ) : ℂ) • (X + Y).shearStrain = _
               rw [RaoNakraEnergySpace.shearStrain_add, smul_add]; rfl)) } :
      RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk →+ _)
    (fun X Y hXY ↦ by
      have hp1 := congrArg (fun p ↦ (WithLp.ofLp (WithLp.ofLp p).1).1) hXY
      have hp2 := congrArg (fun p ↦ (WithLp.ofLp (WithLp.ofLp p).1).2) hXY
      have hp3 := congrArg (fun p ↦ (WithLp.ofLp (WithLp.ofLp p).2).1) hXY
      have hdu : H10Complex.derivL 0 ℓ (X.u - Y.u) = 0 := by
        change ((Real.sqrt ϑ : ℝ) : ℂ) • H10Complex.derivL 0 ℓ X.u =
            ((Real.sqrt ϑ : ℝ) : ℂ) • H10Complex.derivL 0 ℓ Y.u at hp1
        exact smul_eq_zero.mp (by rw [map_sub, smul_sub, sub_eq_zero]; exact hp1) |>.resolve_left
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hϑ).ne')
      have hdv : H10Complex.derivL 0 ℓ (X.v - Y.v) = 0 := by
        change ((Real.sqrt χ : ℝ) : ℂ) • H10Complex.derivL 0 ℓ X.v =
            ((Real.sqrt χ : ℝ) : ℂ) • H10Complex.derivL 0 ℓ Y.v at hp2
        exact smul_eq_zero.mp (by rw [map_sub, smul_sub, sub_eq_zero]; exact hp2) |>.resolve_left
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hχ).ne')
      have hdw : H20Complex.deriv2L 0 ℓ (X.w - Y.w) = 0 := by
        change ((Real.sqrt ζ : ℝ) : ℂ) • H20Complex.deriv2L 0 ℓ X.w =
            ((Real.sqrt ζ : ℝ) : ℂ) • H20Complex.deriv2L 0 ℓ Y.w at hp3
        exact smul_eq_zero.mp (by rw [map_sub, smul_sub, sub_eq_zero]; exact hp3) |>.resolve_left
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hζ).ne')
      have hu0 : X.u - Y.u = 0 := norm_eq_zero.mp <| le_antisymm
        ((H10Complex.norm_le_mul_norm_derivL hℓ (X.u - Y.u)).trans
          (by rw [hdu, norm_zero, mul_zero]))
        (norm_nonneg _)
      have hv0 : X.v - Y.v = 0 := norm_eq_zero.mp <| le_antisymm
        ((H10Complex.norm_le_mul_norm_derivL hℓ (X.v - Y.v)).trans
          (by rw [hdv, norm_zero, mul_zero]))
        (norm_nonneg _)
      have hw0 : X.w - Y.w = 0 := norm_eq_zero.mp <| le_antisymm
        ((H20Complex.norm_le_mul_norm_deriv2L hℓ (X.w - Y.w)).trans
          (by rw [hdw, norm_zero, mul_zero]))
        (norm_nonneg _)
      exact RaoNakraEnergySpace.ext (sub_eq_zero.mp hu0) (sub_eq_zero.mp hv0) (sub_eq_zero.mp hw0))

instance instInnerProductSpaceComplexRaoNakraEnergySpace :
    InnerProductSpace ℂ (RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) where
  norm_smul_le c X := by
    have h1 : ‖c • X‖ = ‖RaoNakraEnergySpace.toModel (c • X)‖ := rfl
    have h2 : ‖X‖ = ‖RaoNakraEnergySpace.toModel X‖ := rfl
    have hsm : RaoNakraEnergySpace.toModel (c • X) = c • RaoNakraEnergySpace.toModel X :=
      WithLp.ofLp_injective 2 <| Prod.ext
        (WithLp.ofLp_injective 2 <| Prod.ext
          (by change ((Real.sqrt ϑ : ℝ) : ℂ) • H10Complex.derivL 0 ℓ (c • X.u) = _
              rw [map_smul, smul_comm]; rfl)
          (by change ((Real.sqrt χ : ℝ) : ℂ) • H10Complex.derivL 0 ℓ (c • X.v) = _
              rw [map_smul, smul_comm]; rfl))
        (WithLp.ofLp_injective 2 <| Prod.ext
          (by change ((Real.sqrt ζ : ℝ) : ℂ) • H20Complex.deriv2L 0 ℓ (c • X.w) = _
              rw [map_smul, smul_comm]; rfl)
          (by change ((Real.sqrt k : ℝ) : ℂ) • (c • X).shearStrain = _
              rw [RaoNakraEnergySpace.shearStrain_smul, smul_comm]; rfl))
    rw [h1, h2, hsm]
    exact norm_smul_le c (RaoNakraEnergySpace.toModel X)
  inner X Y := ⟪RaoNakraEnergySpace.toModel X, RaoNakraEnergySpace.toModel Y⟫_ℂ
  norm_sq_eq_re_inner X := norm_sq_eq_re_inner (RaoNakraEnergySpace.toModel X)
  conj_inner_symm _ _ := inner_conj_symm _ _
  add_left X Y Z := by
    have hadd : RaoNakraEnergySpace.toModel (X + Y) =
        RaoNakraEnergySpace.toModel X + RaoNakraEnergySpace.toModel Y :=
      WithLp.ofLp_injective 2 <| Prod.ext
        (WithLp.ofLp_injective 2 <| Prod.ext
          (by change ((Real.sqrt ϑ : ℝ) : ℂ) • H10Complex.derivL 0 ℓ (X.u + Y.u) = _
              rw [map_add, smul_add]; rfl)
          (by change ((Real.sqrt χ : ℝ) : ℂ) • H10Complex.derivL 0 ℓ (X.v + Y.v) = _
              rw [map_add, smul_add]; rfl))
        (WithLp.ofLp_injective 2 <| Prod.ext
          (by change ((Real.sqrt ζ : ℝ) : ℂ) • H20Complex.deriv2L 0 ℓ (X.w + Y.w) = _
              rw [map_add, smul_add]; rfl)
          (by change ((Real.sqrt k : ℝ) : ℂ) • (X + Y).shearStrain = _
              rw [RaoNakraEnergySpace.shearStrain_add, smul_add]; rfl))
    change ⟪RaoNakraEnergySpace.toModel (X + Y), RaoNakraEnergySpace.toModel Z⟫_ℂ = _
    rw [hadd, inner_add_left]
  smul_left X Y c := by
    have hsm : RaoNakraEnergySpace.toModel (c • X) = c • RaoNakraEnergySpace.toModel X :=
      WithLp.ofLp_injective 2 <| Prod.ext
        (WithLp.ofLp_injective 2 <| Prod.ext
          (by change ((Real.sqrt ϑ : ℝ) : ℂ) • H10Complex.derivL 0 ℓ (c • X.u) = _
              rw [map_smul, smul_comm]; rfl)
          (by change ((Real.sqrt χ : ℝ) : ℂ) • H10Complex.derivL 0 ℓ (c • X.v) = _
              rw [map_smul, smul_comm]; rfl))
        (WithLp.ofLp_injective 2 <| Prod.ext
          (by change ((Real.sqrt ζ : ℝ) : ℂ) • H20Complex.deriv2L 0 ℓ (c • X.w) = _
              rw [map_smul, smul_comm]; rfl)
          (by change ((Real.sqrt k : ℝ) : ℂ) • (c • X).shearStrain = _
              rw [RaoNakraEnergySpace.shearStrain_smul, smul_comm]; rfl))
    change ⟪RaoNakraEnergySpace.toModel (c • X), RaoNakraEnergySpace.toModel Y⟫_ℂ = _
    rw [hsm, inner_smul_left]

@[simp, grind =] theorem RaoNakraEnergySpace.smul_real_u (r : ℝ)
    (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) : (r • X).u = r • X.u := by
  change ((r : ℂ) • X).u = r • X.u
  rw [RaoNakraEnergySpace.smul_u, Complex.coe_smul]

@[simp, grind =] theorem RaoNakraEnergySpace.smul_real_v (r : ℝ)
    (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) : (r • X).v = r • X.v := by
  change ((r : ℂ) • X).v = r • X.v
  rw [RaoNakraEnergySpace.smul_v, Complex.coe_smul]

@[simp, grind =] theorem RaoNakraEnergySpace.smul_real_w (r : ℝ)
    (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) : (r • X).w = r • X.w := by
  change ((r : ℂ) • X).w = r • X.w
  rw [RaoNakraEnergySpace.smul_w]
  exact (H20Complex.ext <| WkpComplex.ext
    (by change r • X.w.val.re - (0 : ℝ) • X.w.val.im = r • X.w.val.re; simp)
    (by change (0 : ℝ) • X.w.val.re + r • X.w.val.im = r • X.w.val.im; simp))

private lemma complex_sqrt_smul_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {c : ℝ} (hc : 0 ≤ c) (x y : E) :
    ⟪((Real.sqrt c : ℝ) : ℂ) • x, ((Real.sqrt c : ℝ) : ℂ) • y⟫_ℂ = (c : ℂ) * ⟪x, y⟫_ℂ := by
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hc]

/-- Exact weighted Rao–Nakra energy inner product `\eqref{302}`. -/
@[simp, grind =]
theorem RaoNakraEnergySpace.inner_apply
    (X Y : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :
    ⟪X, Y⟫_ℂ =
      (ϑ : ℂ) * ⟪H10Complex.derivL 0 ℓ X.u, H10Complex.derivL 0 ℓ Y.u⟫_ℂ +
      (χ : ℂ) * ⟪H10Complex.derivL 0 ℓ X.v, H10Complex.derivL 0 ℓ Y.v⟫_ℂ +
      (ζ : ℂ) * ⟪H20Complex.deriv2L 0 ℓ X.w, H20Complex.deriv2L 0 ℓ Y.w⟫_ℂ +
      (k : ℂ) * ⟪X.shearStrain, Y.shearStrain⟫_ℂ := by
  have hdef : ⟪X, Y⟫_ℂ = ⟪RaoNakraEnergySpace.toModel X, RaoNakraEnergySpace.toModel Y⟫_ℂ := rfl
  rw [hdef, RaoNakraEnergySpace.toModel, RaoNakraEnergySpace.toModel,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [complex_sqrt_smul_inner hϑ.le, complex_sqrt_smul_inner hχ.le,
    complex_sqrt_smul_inner hζ.le, complex_sqrt_smul_inner hk]
  ring

/-- Exact weighted Rao–Nakra energy squared norm. -/
@[simp, grind =]
theorem RaoNakraEnergySpace.norm_sq_eq (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :
    ‖X‖ ^ 2 =
      ϑ * ‖H10Complex.derivL 0 ℓ X.u‖ ^ 2 + χ * ‖H10Complex.derivL 0 ℓ X.v‖ ^ 2 +
      ζ * ‖H20Complex.deriv2L 0 ℓ X.w‖ ^ 2 + k * ‖X.shearStrain‖ ^ 2 := by
  have hX : (⟪X, X⟫_ℂ).re = ‖X‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) X
  have hu : (⟪H10Complex.derivL 0 ℓ X.u, H10Complex.derivL 0 ℓ X.u⟫_ℂ).re =
      ‖H10Complex.derivL 0 ℓ X.u‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (H10Complex.derivL 0 ℓ X.u)
  have hv : (⟪H10Complex.derivL 0 ℓ X.v, H10Complex.derivL 0 ℓ X.v⟫_ℂ).re =
      ‖H10Complex.derivL 0 ℓ X.v‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (H10Complex.derivL 0 ℓ X.v)
  have hw : (⟪H20Complex.deriv2L 0 ℓ X.w, H20Complex.deriv2L 0 ℓ X.w⟫_ℂ).re =
      ‖H20Complex.deriv2L 0 ℓ X.w‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (H20Complex.deriv2L 0 ℓ X.w)
  have hs : (⟪X.shearStrain, X.shearStrain⟫_ℂ).re = ‖X.shearStrain‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) X.shearStrain
  rw [← hX, RaoNakraEnergySpace.inner_apply, Complex.add_re, Complex.add_re, Complex.add_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, hu, hv, hw, hs]

private lemma toSobolevEquiv_fwd_bound (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :
    ‖WithLp.toLp 2 (WithLp.toLp 2 (X.u, X.v), X.w)‖ ≤
      Real.sqrt (max ((1 + ℓ ^ 2) / ϑ) (max ((1 + ℓ ^ 2) / χ) ((1 + ℓ ^ 2 + ℓ ^ 4) / ζ))) *
        ‖X‖ := by
  set M := max ((1 + ℓ ^ 2) / ϑ) (max ((1 + ℓ ^ 2) / χ) ((1 + ℓ ^ 2 + ℓ ^ 4) / ζ))
  have hM_nn : 0 ≤ M := by positivity
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt hM_nn, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  have hu_sq : ‖X.u‖ ^ 2 ≤ (1 + ℓ ^ 2) * ‖H10Complex.derivL 0 ℓ X.u‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (H10Complex.norm_le_mul_norm_derivL hℓ X.u) 2
    simpa only [sub_zero, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + ℓ ^ 2)] using h
  have hv_sq : ‖X.v‖ ^ 2 ≤ (1 + ℓ ^ 2) * ‖H10Complex.derivL 0 ℓ X.v‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (H10Complex.norm_le_mul_norm_derivL hℓ X.v) 2
    simpa only [sub_zero, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + ℓ ^ 2)] using h
  have hw_sq : ‖X.w‖ ^ 2 ≤ (1 + ℓ ^ 2 + ℓ ^ 4) * ‖H20Complex.deriv2L 0 ℓ X.w‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (H20Complex.norm_le_mul_norm_deriv2L hℓ X.w) 2
    simpa only [sub_zero, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + ℓ ^ 2 + ℓ ^ 4)] using h
  have hM1 : (1 + ℓ ^ 2) / ϑ ≤ M := le_max_left _ _
  have hM2 : (1 + ℓ ^ 2) / χ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : (1 + ℓ ^ 2 + ℓ ^ 4) / ζ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have h1 : ‖X.u‖ ^ 2 ≤ M * (ϑ * ‖H10Complex.derivL 0 ℓ X.u‖ ^ 2) := by
    calc ‖X.u‖ ^ 2 ≤ ((1 + ℓ ^ 2) / ϑ) * (ϑ * ‖H10Complex.derivL 0 ℓ X.u‖ ^ 2) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hϑ.ne']; exact hu_sq
      _ ≤ M * (ϑ * ‖H10Complex.derivL 0 ℓ X.u‖ ^ 2) := by gcongr
  have h2 : ‖X.v‖ ^ 2 ≤ M * (χ * ‖H10Complex.derivL 0 ℓ X.v‖ ^ 2) := by
    calc ‖X.v‖ ^ 2 ≤ ((1 + ℓ ^ 2) / χ) * (χ * ‖H10Complex.derivL 0 ℓ X.v‖ ^ 2) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hχ.ne']; exact hv_sq
      _ ≤ M * (χ * ‖H10Complex.derivL 0 ℓ X.v‖ ^ 2) := by gcongr
  have h3 : ‖X.w‖ ^ 2 ≤ M * (ζ * ‖H20Complex.deriv2L 0 ℓ X.w‖ ^ 2) := by
    calc ‖X.w‖ ^ 2 ≤ ((1 + ℓ ^ 2 + ℓ ^ 4) / ζ) * (ζ * ‖H20Complex.deriv2L 0 ℓ X.w‖ ^ 2) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hζ.ne']; exact hw_sq
      _ ≤ M * (ζ * ‖H20Complex.deriv2L 0 ℓ X.w‖ ^ 2) := by gcongr
  rw [RaoNakraEnergySpace.norm_sq_eq]
  change ‖X.u‖ ^ 2 + ‖X.v‖ ^ 2 + ‖X.w‖ ^ 2 ≤ _
  nlinarith [mul_nonneg hM_nn (mul_nonneg hk (sq_nonneg ‖X.shearStrain‖))]

private lemma norm_sq_le_bwd_const (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :
    ‖X‖ ^ 2 ≤ (ϑ + χ + ζ + 3 * k * (1 + γ ^ 2)) * (‖X.u‖ ^ 2 + ‖X.v‖ ^ 2 + ‖X.w‖ ^ 2) := by
  have hdu : ‖H10Complex.derivL 0 ℓ X.u‖ ^ 2 ≤ ‖X.u‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (H10Complex.norm_derivL_le 0 ℓ X.u) 2
  have hdv : ‖H10Complex.derivL 0 ℓ X.v‖ ^ 2 ≤ ‖X.v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (H10Complex.norm_derivL_le 0 ℓ X.v) 2
  have hdw : ‖H20Complex.deriv2L 0 ℓ X.w‖ ^ 2 ≤ ‖X.w‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (H20Complex.norm_deriv2L_le 0 ℓ X.w) 2
  have hu_val : ‖H10Complex.valueL 0 ℓ X.u‖ ^ 2 ≤ ‖X.u‖ ^ 2 := by
    rw [H10Complex.norm_sq_eq 0 ℓ X.u]; linarith [sq_nonneg ‖H10Complex.derivL 0 ℓ X.u‖]
  have hv_val : ‖H10Complex.valueL 0 ℓ X.v‖ ^ 2 ≤ ‖X.v‖ ^ 2 := by
    rw [H10Complex.norm_sq_eq 0 ℓ X.v]; linarith [sq_nonneg ‖H10Complex.derivL 0 ℓ X.v‖]
  have hw_d1 : ‖H20Complex.deriv1L 0 ℓ X.w‖ ^ 2 ≤ ‖X.w‖ ^ 2 := by
    rw [H20Complex.norm_sq_eq 0 ℓ X.w]
    linarith [sq_nonneg ‖H20Complex.valueL 0 ℓ X.w‖, sq_nonneg ‖H20Complex.deriv2L 0 ℓ X.w‖]
  have hs_tri : ‖X.shearStrain‖ ≤ ‖H10Complex.valueL 0 ℓ X.u‖ +
      ‖H10Complex.valueL 0 ℓ X.v‖ + |γ| * ‖H20Complex.deriv1L 0 ℓ X.w‖ := by
    rw [RaoNakraEnergySpace.shearStrain_eq]
    have h1 := norm_add_le (-H10Complex.valueL 0 ℓ X.u + H10Complex.valueL 0 ℓ X.v)
      ((γ : ℂ) • H20Complex.deriv1L 0 ℓ X.w)
    have h2 := norm_add_le (-H10Complex.valueL 0 ℓ X.u) (H10Complex.valueL 0 ℓ X.v)
    rw [norm_neg] at h2
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith
  have hs_sq : ‖X.shearStrain‖ ^ 2 ≤
      3 * (1 + γ ^ 2) * (‖X.u‖ ^ 2 + ‖X.v‖ ^ 2 + ‖X.w‖ ^ 2) := by
    have h3sq : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c ↦ by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    have h1 := (pow_le_pow_left₀ (norm_nonneg _) hs_tri 2).trans (h3sq _ _ _)
    rw [mul_pow, sq_abs] at h1
    have h1g : (1 : ℝ) ≤ 1 + γ ^ 2 := by linarith [sq_nonneg γ]
    have hg : γ ^ 2 ≤ 1 + γ ^ 2 := by linarith
    have hu1 : ‖H10Complex.valueL 0 ℓ X.u‖ ^ 2 ≤ (1 + γ ^ 2) * ‖X.u‖ ^ 2 :=
      hu_val.trans (le_mul_of_one_le_left (sq_nonneg _) h1g)
    have hv1 : ‖H10Complex.valueL 0 ℓ X.v‖ ^ 2 ≤ (1 + γ ^ 2) * ‖X.v‖ ^ 2 :=
      hv_val.trans (le_mul_of_one_le_left (sq_nonneg _) h1g)
    have hw1 : γ ^ 2 * ‖H20Complex.deriv1L 0 ℓ X.w‖ ^ 2 ≤ (1 + γ ^ 2) * ‖X.w‖ ^ 2 :=
      mul_le_mul hg hw_d1 (sq_nonneg _) (by positivity)
    linarith
  rw [RaoNakraEnergySpace.norm_sq_eq]
  have hp1 : 0 ≤ ϑ * ‖X.v‖ ^ 2 := by positivity
  have hp2 : 0 ≤ ϑ * ‖X.w‖ ^ 2 := by positivity
  have hp3 : 0 ≤ χ * ‖X.u‖ ^ 2 := by positivity
  have hp4 : 0 ≤ χ * ‖X.w‖ ^ 2 := by positivity
  have hp5 : 0 ≤ ζ * ‖X.u‖ ^ 2 := by positivity
  have hp6 : 0 ≤ ζ * ‖X.v‖ ^ 2 := by positivity
  calc ϑ * ‖H10Complex.derivL 0 ℓ X.u‖ ^ 2 + χ * ‖H10Complex.derivL 0 ℓ X.v‖ ^ 2 +
        ζ * ‖H20Complex.deriv2L 0 ℓ X.w‖ ^ 2 + k * ‖X.shearStrain‖ ^ 2
      ≤ ϑ * ‖X.u‖ ^ 2 + χ * ‖X.v‖ ^ 2 + ζ * ‖X.w‖ ^ 2 +
          k * (3 * (1 + γ ^ 2) * (‖X.u‖ ^ 2 + ‖X.v‖ ^ 2 + ‖X.w‖ ^ 2)) := by
        gcongr
    _ ≤ (ϑ + χ + ζ + 3 * k * (1 + γ ^ 2)) * ‖X.u‖ ^ 2 +
          (ϑ + χ + ζ + 3 * k * (1 + γ ^ 2)) * ‖X.v‖ ^ 2 +
          (ϑ + χ + ζ + 3 * k * (1 + γ ^ 2)) * ‖X.w‖ ^ 2 := by
        linarith
    _ = (ϑ + χ + ζ + 3 * k * (1 + γ ^ 2)) * (‖X.u‖ ^ 2 + ‖X.v‖ ^ 2 + ‖X.w‖ ^ 2) := by ring

private lemma toSobolevEquiv_bwd_bound
    (Y : WithLp 2 (WithLp 2 (H10Complex 0 ℓ × H10Complex 0 ℓ) × H20Complex 0 ℓ)) :
    ‖(⟨(WithLp.ofLp (WithLp.ofLp Y).1).1, (WithLp.ofLp (WithLp.ofLp Y).1).2,
        (WithLp.ofLp Y).2⟩ : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)‖ ≤
      Real.sqrt (ϑ + χ + ζ + 3 * k * (1 + γ ^ 2)) * ‖Y‖ := by
  let X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk :=
    ⟨(WithLp.ofLp (WithLp.ofLp Y).1).1, (WithLp.ofLp (WithLp.ofLp Y).1).2, (WithLp.ofLp Y).2⟩
  refine (sq_le_sq₀ (norm_nonneg X) (by positivity)).mp ?_
  have hCbwd : 0 ≤ ϑ + χ + ζ + 3 * k * (1 + γ ^ 2) := by positivity
  rw [mul_pow, Real.sq_sqrt hCbwd]
  have hY_sq : ‖Y‖ ^ 2 = ‖X.u‖ ^ 2 + ‖X.v‖ ^ 2 + ‖X.w‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; rfl
  rw [hY_sq]
  exact norm_sq_le_bwd_const X

/-- Continuous `ℂ`-linear isomorphism between `RaoNakraEnergySpace` and the unweighted Sobolev
product `H¹₀(0, ℓ)² × H²₀(0, ℓ)`. -/
def RaoNakraEnergySpace.toSobolevEquiv :
    RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk ≃L[ℂ]
      WithLp 2 (WithLp 2 (H10Complex 0 ℓ × H10Complex 0 ℓ) × H20Complex 0 ℓ) :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun := fun X ↦ WithLp.toLp 2 (WithLp.toLp 2 (X.u, X.v), X.w)
      invFun := fun Y ↦ ⟨(WithLp.ofLp (WithLp.ofLp Y).1).1,
        (WithLp.ofLp (WithLp.ofLp Y).1).2, (WithLp.ofLp Y).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 rfl) rfl)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (Real.sqrt (max ((1 + ℓ ^ 2) / ϑ) (max ((1 + ℓ ^ 2) / χ) ((1 + ℓ ^ 2 + ℓ ^ 4) / ζ))))
    (Real.sqrt (ϑ + χ + ζ + 3 * k * (1 + γ ^ 2)))
    toSobolevEquiv_fwd_bound toSobolevEquiv_bwd_bound

@[simp]
theorem RaoNakraEnergySpace.toSobolevEquiv_apply
    (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :
    RaoNakraEnergySpace.toSobolevEquiv X = WithLp.toLp 2 (WithLp.toLp 2 (X.u, X.v), X.w) := by
  unfold RaoNakraEnergySpace.toSobolevEquiv; rfl

@[simp]
theorem RaoNakraEnergySpace.toSobolevEquiv_symm_apply
    (Y : WithLp 2 (WithLp 2 (H10Complex 0 ℓ × H10Complex 0 ℓ) × H20Complex 0 ℓ)) :
    (RaoNakraEnergySpace.toSobolevEquiv (ℓ := ℓ) (ϑ := ϑ) (χ := χ) (ζ := ζ) (k := k) (γ := γ)
        (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk)).symm Y =
      ⟨(WithLp.ofLp (WithLp.ofLp Y).1).1,
        (WithLp.ofLp (WithLp.ofLp Y).1).2, (WithLp.ofLp Y).2⟩ := by
  unfold RaoNakraEnergySpace.toSobolevEquiv; rfl

instance instCompleteSpaceRaoNakraEnergySpace :
    CompleteSpace (RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) := by
  let e := RaoNakraEnergySpace.toSobolevEquiv
    (ℓ := ℓ) (ϑ := ϑ) (χ := χ) (ζ := ζ) (k := k) (γ := γ)
    (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk)
  let eU : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk ≃ᵤ
      WithLp 2 (WithLp 2 (H10Complex 0 ℓ × H10Complex 0 ℓ) × H20Complex 0 ℓ) :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  exact eU.completeSpace_iff.mpr inferInstance

private lemma raoNakra_poincare_sq_le
    (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :
    ‖H10Complex.valueL 0 ℓ X.u‖ ^ 2 + ‖H10Complex.valueL 0 ℓ X.v‖ ^ 2 +
        ‖H20Complex.valueL 0 ℓ X.w‖ ^ 2 ≤
      max (ℓ ^ 2 / ϑ) (max (ℓ ^ 2 / χ) (ℓ ^ 4 / ζ)) * ‖X‖ ^ 2 := by
  set M := max (ℓ ^ 2 / ϑ) (max (ℓ ^ 2 / χ) (ℓ ^ 4 / ζ))
  have hM_nn : 0 ≤ M := by positivity
  have hu : ‖H10Complex.valueL 0 ℓ X.u‖ ^ 2 ≤ ℓ ^ 2 * ‖H10Complex.derivL 0 ℓ X.u‖ ^ 2 := by
    simpa only [sub_zero, mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (H10Complex.norm_valueL_le hℓ X.u) 2
  have hv : ‖H10Complex.valueL 0 ℓ X.v‖ ^ 2 ≤ ℓ ^ 2 * ‖H10Complex.derivL 0 ℓ X.v‖ ^ 2 := by
    simpa only [sub_zero, mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (H10Complex.norm_valueL_le hℓ X.v) 2
  have hw : ‖H20Complex.valueL 0 ℓ X.w‖ ^ 2 ≤ ℓ ^ 4 * ‖H20Complex.deriv2L 0 ℓ X.w‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (H20Complex.norm_valueL_le hℓ X.w) 2
    simpa only [sub_zero, mul_pow, ← pow_mul] using h
  have hM1 : ℓ ^ 2 / ϑ ≤ M := le_max_left _ _
  have hM2 : ℓ ^ 2 / χ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : ℓ ^ 4 / ζ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have h1 : ‖H10Complex.valueL 0 ℓ X.u‖ ^ 2 ≤ M * (ϑ * ‖H10Complex.derivL 0 ℓ X.u‖ ^ 2) := by
    calc ‖H10Complex.valueL 0 ℓ X.u‖ ^ 2 ≤
          (ℓ ^ 2 / ϑ) * (ϑ * ‖H10Complex.derivL 0 ℓ X.u‖ ^ 2) := by
            rw [← mul_assoc, div_mul_cancel₀ _ hϑ.ne']; exact hu
      _ ≤ M * (ϑ * ‖H10Complex.derivL 0 ℓ X.u‖ ^ 2) := by gcongr
  have h2 : ‖H10Complex.valueL 0 ℓ X.v‖ ^ 2 ≤ M * (χ * ‖H10Complex.derivL 0 ℓ X.v‖ ^ 2) := by
    calc ‖H10Complex.valueL 0 ℓ X.v‖ ^ 2 ≤
          (ℓ ^ 2 / χ) * (χ * ‖H10Complex.derivL 0 ℓ X.v‖ ^ 2) := by
            rw [← mul_assoc, div_mul_cancel₀ _ hχ.ne']; exact hv
      _ ≤ M * (χ * ‖H10Complex.derivL 0 ℓ X.v‖ ^ 2) := by gcongr
  have h3 : ‖H20Complex.valueL 0 ℓ X.w‖ ^ 2 ≤ M * (ζ * ‖H20Complex.deriv2L 0 ℓ X.w‖ ^ 2) := by
    calc ‖H20Complex.valueL 0 ℓ X.w‖ ^ 2 ≤
          (ℓ ^ 4 / ζ) * (ζ * ‖H20Complex.deriv2L 0 ℓ X.w‖ ^ 2) := by
            rw [← mul_assoc, div_mul_cancel₀ _ hζ.ne']; exact hw
      _ ≤ M * (ζ * ‖H20Complex.deriv2L 0 ℓ X.w‖ ^ 2) := by gcongr
  rw [RaoNakraEnergySpace.norm_sq_eq]
  nlinarith [mul_nonneg hM_nn (mul_nonneg hk (sq_nonneg ‖X.shearStrain‖))]

private lemma raoNakraInclusion_norm_le
    (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :
    ‖(⟨H10Complex.valueL 0 ℓ X.u, H10Complex.valueL 0 ℓ X.v,
        H20Complex.valueL 0 ℓ X.w⟩ : RaoNakraStateSpace ℓ)‖ ≤
      Real.sqrt (max (ℓ ^ 2 / ϑ) (max (ℓ ^ 2 / χ) (ℓ ^ 4 / ζ))) * ‖X‖ := by
  set M := max (ℓ ^ 2 / ϑ) (max (ℓ ^ 2 / χ) (ℓ ^ 4 / ζ))
  have hM_nn : 0 ≤ M := by positivity
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt hM_nn, RaoNakraStateSpace.norm_sq_eq]
  exact raoNakra_poincare_sq_le X

/-- Canonical continuous `ℂ`-linear inclusion `RaoNakraEnergySpace ↪ RaoNakraStateSpace ℓ`. -/
def raoNakraInclusion (ℓ ϑ χ ζ k γ : ℝ) (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (hχ : 0 < χ)
    (hζ : 0 < ζ) (hk : 0 ≤ k) :
    RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk →L[ℂ] RaoNakraStateSpace ℓ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ ⟨H10Complex.valueL 0 ℓ X.u, H10Complex.valueL 0 ℓ X.v,
        H20Complex.valueL 0 ℓ X.w⟩
      map_add' := fun _ _ ↦ RaoNakraStateSpace.ext (map_add _ _ _) (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun _ _ ↦
        RaoNakraStateSpace.ext (map_smul _ _ _) (map_smul _ _ _) (map_smul _ _ _) }
    (Real.sqrt (max (ℓ ^ 2 / ϑ) (max (ℓ ^ 2 / χ) (ℓ ^ 4 / ζ)))) raoNakraInclusion_norm_le

@[simp, grind =]
theorem raoNakraInclusion_apply (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :
    raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk X =
      ⟨H10Complex.valueL 0 ℓ X.u, H10Complex.valueL 0 ℓ X.v, H20Complex.valueL 0 ℓ X.w⟩ := by
  dsimp [raoNakraInclusion]

/-- Injectivity of `raoNakraInclusion`. -/
theorem raoNakraInclusion_injective :
    Function.Injective (raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) := fun _ _ h ↦
  RaoNakraEnergySpace.ext
    (H10Complex.valueL_injective 0 ℓ (congrArg RaoNakraStateSpace.u h))
    (H10Complex.valueL_injective 0 ℓ (congrArg RaoNakraStateSpace.v h))
    (H20Complex.valueL_injective 0 ℓ (congrArg RaoNakraStateSpace.w h))

/-- Density of `range (raoNakraInclusion)` in `RaoNakraStateSpace ℓ`. -/
theorem denseRange_raoNakraInclusion :
    DenseRange (raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) := by
  change Dense (Set.range (raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk))
  rw [Metric.dense_iff]; intro Y ε hε
  obtain ⟨_, huB, ⟨u, rfl⟩⟩ :=
    Metric.dense_iff.mp (H10Complex.denseRange_valueL 0 ℓ : Dense _) Y.u (ε / 3) (by positivity)
  obtain ⟨_, hvB, ⟨v, rfl⟩⟩ :=
    Metric.dense_iff.mp (H10Complex.denseRange_valueL 0 ℓ : Dense _) Y.v (ε / 3) (by positivity)
  obtain ⟨_, hwB, ⟨w, rfl⟩⟩ :=
    Metric.dense_iff.mp (H20Complex.denseRange_valueL 0 ℓ : Dense _) Y.w (ε / 3) (by positivity)
  let X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk := ⟨u, v, w⟩
  refine ⟨raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk X, ?_, ⟨X, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm] at huB hvB hwB ⊢
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  rw [raoNakraInclusion_apply, show (⟨H10Complex.valueL 0 ℓ u, H10Complex.valueL 0 ℓ v,
      H20Complex.valueL 0 ℓ w⟩ : RaoNakraStateSpace ℓ) - Y =
    ⟨H10Complex.valueL 0 ℓ u - Y.u, H10Complex.valueL 0 ℓ v - Y.v,
      H20Complex.valueL 0 ℓ w - Y.w⟩ from rfl, RaoNakraStateSpace.norm_sq_eq]
  have hu2 := pow_lt_pow_left₀ huB (norm_nonneg _) two_ne_zero
  have hv2 := pow_lt_pow_left₀ hvB (norm_nonneg _) two_ne_zero
  have hw2 := pow_lt_pow_left₀ hwB (norm_nonneg _) two_ne_zero
  nlinarith

/-- Rellich–Kondrachov compactness of `raoNakraInclusion : V →L[ℂ] H`. -/
theorem isCompactOperator_raoNakraInclusion :
    IsCompactOperator (raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) := by
  let e := (RaoNakraEnergySpace.toSobolevEquiv (ℓ := ℓ) (ϑ := ϑ) (χ := χ) (ζ := ζ) (k := k)
    (γ := γ) (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk)).toContinuousLinearMap
  let projUV : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk →L[ℂ]
      WithLp 2 (H10Complex 0 ℓ × H10Complex 0 ℓ) :=
    (WithLp.fstL 2 ℂ _ _).comp e
  let projU : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk →L[ℂ] H10Complex 0 ℓ :=
    (WithLp.fstL 2 ℂ _ _).comp projUV
  let projV : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk →L[ℂ] H10Complex 0 ℓ :=
    (WithLp.sndL 2 ℂ _ _).comp projUV
  let projW : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk →L[ℂ] H20Complex 0 ℓ :=
    (WithLp.sndL 2 ℂ _ _).comp e
  let iU : Lp ℂ 2 (volume.restrict (Ioo 0 ℓ)) →L[ℂ] RaoNakraStateSpace ℓ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨f, 0, 0⟩
        map_add' := fun _ _ ↦ RaoNakraStateSpace.ext rfl (add_zero 0).symm (add_zero 0).symm
        map_smul' := fun c _ ↦ RaoNakraStateSpace.ext rfl (smul_zero c).symm (smul_zero c).symm }
      1 fun f ↦ by
        rw [one_mul]
        exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) <| by
          change ‖(⟨f, 0, 0⟩ : RaoNakraStateSpace ℓ)‖ ^ 2 ≤ ‖f‖ ^ 2
          rw [RaoNakraStateSpace.norm_sq_eq]; simp
  let iV : Lp ℂ 2 (volume.restrict (Ioo 0 ℓ)) →L[ℂ] RaoNakraStateSpace ℓ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨0, f, 0⟩
        map_add' := fun _ _ ↦ RaoNakraStateSpace.ext (add_zero 0).symm rfl (add_zero 0).symm
        map_smul' := fun c _ ↦ RaoNakraStateSpace.ext (smul_zero c).symm rfl (smul_zero c).symm }
      1 fun f ↦ by
        rw [one_mul]
        exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) <| by
          change ‖(⟨0, f, 0⟩ : RaoNakraStateSpace ℓ)‖ ^ 2 ≤ ‖f‖ ^ 2
          rw [RaoNakraStateSpace.norm_sq_eq]; simp
  let iW : Lp ℂ 2 (volume.restrict (Ioo 0 ℓ)) →L[ℂ] RaoNakraStateSpace ℓ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨0, 0, f⟩
        map_add' := fun _ _ ↦ RaoNakraStateSpace.ext (add_zero 0).symm (add_zero 0).symm rfl
        map_smul' := fun c _ ↦ RaoNakraStateSpace.ext (smul_zero c).symm (smul_zero c).symm rfl }
      1 fun f ↦ by
        rw [one_mul]
        exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) <| by
          change ‖(⟨0, 0, f⟩ : RaoNakraStateSpace ℓ)‖ ^ 2 ≤ ‖f‖ ^ 2
          rw [RaoNakraStateSpace.norm_sq_eq]; simp
  have hcU : IsCompactOperator (iU.comp ((H10Complex.valueL 0 ℓ).comp projU)) :=
    ((H10Complex.isCompactOperator_valueL hℓ).comp_clm projU).clm_comp iU
  have hcV : IsCompactOperator (iV.comp ((H10Complex.valueL 0 ℓ).comp projV)) :=
    ((H10Complex.isCompactOperator_valueL hℓ).comp_clm projV).clm_comp iV
  have hcW : IsCompactOperator (iW.comp ((H20Complex.valueL 0 ℓ).comp projW)) :=
    ((H20Complex.isCompactOperator_valueL hℓ).comp_clm projW).clm_comp iW
  have heq : (raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk :
      RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk → RaoNakraStateSpace ℓ) =
      (iU.comp ((H10Complex.valueL 0 ℓ).comp projU) +
        iV.comp ((H10Complex.valueL 0 ℓ).comp projV)) +
        iW.comp ((H20Complex.valueL 0 ℓ).comp projW) := funext fun X ↦ by
    have heX : e X = WithLp.toLp 2 (WithLp.toLp 2 (X.u, X.v), X.w) :=
      RaoNakraEnergySpace.toSobolevEquiv_apply X
    exact RaoNakraStateSpace.ext
      (by simp [iU, iV, iW, projU, projV, projW, projUV, heX])
      (by simp [iU, iV, iW, projU, projV, projW, projUV, heX])
      (by simp [iU, iV, iW, projU, projV, projW, projUV, heX])
  exact heq ▸ (hcU.add hcV).add hcW

/-- Explicit Poincaré coercivity constant `c₀ > 0` satisfying `c₀ * ‖j X‖_H ≤ ‖X‖_V`. -/
def raoNakraCoercivityConst (ℓ ϑ χ ζ : ℝ) : ℝ :=
  (Real.sqrt (max (ℓ ^ 2 / ϑ) (max (ℓ ^ 2 / χ) (ℓ ^ 4 / ζ))))⁻¹

theorem raoNakraCoercivityConst_pos (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) :
    0 < raoNakraCoercivityConst ℓ ϑ χ ζ := by
  have h1 : 0 < ℓ ^ 2 / ϑ := by positivity
  have hm : 0 < max (ℓ ^ 2 / ϑ) (max (ℓ ^ 2 / χ) (ℓ ^ 4 / ζ)) := h1.trans_le (le_max_left _ _)
  exact inv_pos.mpr (Real.sqrt_pos.mpr hm)

/-- Poincaré coercivity estimate `c₀ * ‖raoNakraInclusion X‖_H ≤ ‖X‖_V`. -/
theorem raoNakraCoercivityConst_mul_norm_inclusion_le
    (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :
    raoNakraCoercivityConst ℓ ϑ χ ζ *
        ‖raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk X‖ ≤ ‖X‖ := by
  set M := max (ℓ ^ 2 / ϑ) (max (ℓ ^ 2 / χ) (ℓ ^ 4 / ζ))
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity : 0 < ℓ ^ 2 / ϑ) (le_max_left _ _)
  have hsq_rt : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  rw [raoNakraCoercivityConst, inv_mul_le_iff₀ hsq_rt]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt hM_pos.le, raoNakraInclusion_apply, RaoNakraStateSpace.norm_sq_eq]
  exact raoNakra_poincare_sq_le X

end EnergyOps

end EnergySpace

end Papers.arxiv_2405_18619

end
