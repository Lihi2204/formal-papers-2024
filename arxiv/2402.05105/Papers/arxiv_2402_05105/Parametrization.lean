module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian L. von Blanckenburg, Philip K.
   Schwartz, "On gauge transformations in twistless-torsional Newton--Cartan geometry",
   arXiv:2402.05105 (v1), https://arxiv.org/abs/2402.05105v1, DOI:
   https://doi.org/10.1088/1361-6382/ae1801. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05105.CometricParametrization
public import TauCeti.Geometry.Manifold.Distribution.Annihilator
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Manifold.ContMDiff.LeftInverse
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# Twistless-Torsion Characterizations and Forward Parametrisations of TTNC Geometries

This module formalizes Subsection 4.1 (`\label{thm:param_TTNC}` and `\label{thm:param_TTNC_Sigma}`,
Eqs. 4.2–4.4) of von Blanckenburg and Schwartz (2025), proving the algebraic and Lie-bracket
characterizations of twistless torsion and constructing the forward local parametrisations of
twistless-torsional Newton--Cartan (`TTNC`) geometries up to gauge from `(h, v)` and `(Σ, γ)`.

## Main results

- `Papers.arxiv_2402_05105.isTwistlessTorsional_iff_ker_le_mextDeriv`,
  `Papers.arxiv_2402_05105.isTwistlessTorsional_iff_spaceMetric_condition`: characterizations
  of `τ ∧ dτ = 0` via `dτ|_{ker τ × ker τ} = 0` and Eq. (4.2).
- `Papers.arxiv_2402_05105.zeroBargmannForm`, `Papers.arxiv_2402_05105.thm_param_TTNC_forward`:
  Theorem 2 forward parametrisation of TTNC geometries from `(h, v)`.
- `Papers.arxiv_2402_05105.existsUnique_clockForm_of_integrableDistribution`,
  `Papers.arxiv_2402_05105.thm_param_TTNC_Sigma_forward`: Theorem 3 forward local
  parametrisation of TTNC geometries from an involutive distribution and Riemannian cometric
  `(Σ, γ)`.
-/

@[expose] public section

noncomputable section

open Bundle Filter Function Module Set TauCeti VectorField
open scoped ContDiff Manifold Topology BigOperators

namespace Papers.arxiv_2402_05105

section TwistlessTorsionCharacterizations

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

omit [FiniteDimensional ℝ E] in
/-- Pointwise algebraic equivalence at `x`: for a nonzero `1`-form `τ_x` and `2`-form `ω_x`,
`(τ ∧ ω)_x = 0` iff `ω_x` vanishes on `ker(τ_x) × ker(τ_x)`. -/
theorem wedge_one_two_eq_zero_iff_ker_le {x : M}
    {τx : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} (hτx : τx ≠ 0)
    (ωx : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ τx ωx = 0 ↔
      ∀ u w : TangentSpace I x, τx ![u] = 0 → τx ![w] = 0 → ωx ![u, w] = 0 := by
  let f : TangentSpace I x →L[ℝ] ℝ := covectorAt (fun _ ↦ τx) x
  have hf_apply (w : TangentSpace I x) : f w = τx ![w] := covectorAt_apply (fun _ ↦ τx) x w
  have hz : ∃ z : TangentSpace I x, f z = 1 := by
    by_contra hn; push Not at hn; apply hτx; ext v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, ← hf_apply]
    by_cases h0 : f (v 0) = 0
    · exact h0
    · exfalso; apply hn ((f (v 0))⁻¹ • v 0); rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h0]
  obtain ⟨z, hz1⟩ := hz
  constructor
  · intro hwedge u w hu hw
    have hvec := ContinuousAlternatingMap.pairedWedge_apply_vecCons_of_forall
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      τx ωx z ![u, w] (fun i ↦ by fin_cases i <;> assumption)
    rw [hwedge, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
      ContinuousLinearMap.mul_apply', ← hf_apply, hz1, one_mul] at hvec
    exact hvec.symm
  · intro hker
    ext y
    rw [ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
    let Ω := ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ τx ωx
    let a : Fin 3 → ℝ := fun i ↦ f (y i)
    let u : Fin 3 → TangentSpace I x := fun i ↦ y i - a i • z
    have hu : ∀ i, τx ![u i] = 0 := fun i ↦ by
      rw [← hf_apply]; simp only [u, map_sub, map_smul, smul_eq_mul, hz1, mul_one, a, sub_self]
    have h12 : ∀ p q : TangentSpace I x, τx ![p] = 0 → τx ![q] = 0 → Ω ![z, p, q] = 0 := by
      intro p q hp hq
      have hcast : (![z, p, q] : Fin 3 → TangentSpace I x) =
          Matrix.vecCons z ![p, q] ∘ Fin.cast (Nat.add_comm 1 2) := by
        ext i; fin_cases i <;> rfl
      rw [hcast]
      have hvec := ContinuousAlternatingMap.pairedWedge_apply_vecCons_of_forall
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        τx ωx z ![p, q] (fun i ↦ by fin_cases i <;> assumption)
      rw [hvec, ContinuousLinearMap.mul_apply', ← hf_apply, hz1, one_mul, hker p q hp hq]
    have h012 : Ω ![u 0, u 1, u 2] = 0 :=
      ContinuousAlternatingMap.pairedWedge_apply_eq_zero_of_forall
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        τx ωx ![u 0, u 1, u 2] (fun i ↦ by fin_cases i <;> exact hu _)
    have hswap01 (p q : TangentSpace I x) : Ω ![p, z, q] = -Ω ![z, p, q] := by
      have h := Ω.map_swap ![p, z, q] (by decide : (0 : Fin 3) ≠ 1)
      have hs : ![p, z, q] ∘ Equiv.swap (0 : Fin 3) 1 = ![z, p, q] := by ext i; fin_cases i <;> rfl
      rw [hs] at h; exact neg_eq_iff_eq_neg.mp h.symm
    have hswap02 (p q : TangentSpace I x) : Ω ![p, q, z] = -Ω ![z, q, p] := by
      have h := Ω.map_swap ![p, q, z] (by decide : (0 : Fin 3) ≠ 2)
      have hs : ![p, q, z] ∘ Equiv.swap (0 : Fin 3) 2 = ![z, q, p] := by ext i; fin_cases i <;> rfl
      rw [hs] at h; exact neg_eq_iff_eq_neg.mp h.symm
    have hz01 (q : TangentSpace I x) : Ω ![z, z, q] = 0 :=
      Ω.map_eq_zero_of_eq (v := ![z, z, q]) (i := 0) (j := 1) rfl (by decide)
    have hz02 (p : TangentSpace I x) : Ω ![z, p, z] = 0 :=
      Ω.map_eq_zero_of_eq (v := ![z, p, z]) (i := 0) (j := 2) rfl (by decide)
    have hz12 (p : TangentSpace I x) : Ω ![p, z, z] = 0 :=
      Ω.map_eq_zero_of_eq (v := ![p, z, z]) (i := 1) (j := 2) rfl (by decide)
    have hlin (i : Fin 3) (v : Fin 3 → TangentSpace I x) :
        Ω (Function.update v i (a i • z + u i)) =
          a i * Ω (Function.update v i z) + Ω (Function.update v i (u i)) := by
      rw [Ω.map_update_add, Ω.map_update_smul, smul_eq_mul]
    have hup0 (p q : TangentSpace I x) :
        Ω ![a 0 • z + u 0, p, q] = a 0 * Ω ![z, p, q] + Ω ![u 0, p, q] := by
      have h0 : Function.update ![a 0 • z + u 0, p, q] (0 : Fin 3) (a 0 • z + u 0) =
          ![a 0 • z + u 0, p, q] := by ext k; fin_cases k <;> rfl
      have h1 : Function.update ![a 0 • z + u 0, p, q] (0 : Fin 3) z = ![z, p, q] := by
        ext k; fin_cases k <;> rfl
      have h2 : Function.update ![a 0 • z + u 0, p, q] (0 : Fin 3) (u 0) = ![u 0, p, q] := by
        ext k; fin_cases k <;> rfl
      rw [← h0, hlin 0, h1, h2]
    have hup1 (p q : TangentSpace I x) :
        Ω ![p, a 1 • z + u 1, q] = a 1 * Ω ![p, z, q] + Ω ![p, u 1, q] := by
      have h0 : Function.update ![p, a 1 • z + u 1, q] (1 : Fin 3) (a 1 • z + u 1) =
          ![p, a 1 • z + u 1, q] := by ext k; fin_cases k <;> rfl
      have h1 : Function.update ![p, a 1 • z + u 1, q] (1 : Fin 3) z = ![p, z, q] := by
        ext k; fin_cases k <;> rfl
      have h2 : Function.update ![p, a 1 • z + u 1, q] (1 : Fin 3) (u 1) = ![p, u 1, q] := by
        ext k; fin_cases k <;> rfl
      rw [← h0, hlin 1, h1, h2]
    have hup2 (p q : TangentSpace I x) :
        Ω ![p, q, a 2 • z + u 2] = a 2 * Ω ![p, q, z] + Ω ![p, q, u 2] := by
      have h0 : Function.update ![p, q, a 2 • z + u 2] (2 : Fin 3) (a 2 • z + u 2) =
          ![p, q, a 2 • z + u 2] := by ext k; fin_cases k <;> rfl
      have h1 : Function.update ![p, q, a 2 • z + u 2] (2 : Fin 3) z = ![p, q, z] := by
        ext k; fin_cases k <;> rfl
      have h2 : Function.update ![p, q, a 2 • z + u 2] (2 : Fin 3) (u 2) = ![p, q, u 2] := by
        ext k; fin_cases k <;> rfl
      rw [← h0, hlin 2, h1, h2]
    have hy3 : y = ![a 0 • z + u 0, a 1 • z + u 1, a 2 • z + u 2] := by
      ext i; fin_cases i <;> simp [u]
    rw [hy3, hup0, hup1, hup1, hup2, hup2, hup2, hup2]
    simp only [hz01, hz02, hz12, hswap01, hswap02, h12 _ _ (hu _) (hu _), h012,
      mul_zero, add_zero, neg_zero]

omit [FiniteDimensional ℝ E] in
/-- **Twistless torsion via `ker τ` (`isTwistlessTorsional_iff_ker_le_mextDeriv`)**:
on any Galilei manifold `(M, τ, h)`, `τ ∧ dτ = 0` holds if and only if `dτ` vanishes on
`ker τ × ker τ`. -/
theorem isTwistlessTorsional_iff_ker_le_mextDeriv [IsManifold I 2 M] {r : ℕ∞} {n : ℕ}
    (G : GalileiManifold I M r n) :
    G.IsTwistlessTorsional ↔
      ∀ (x : M) (u w : TangentSpace I x),
        u ∈ G.clockForm.ker x → w ∈ G.clockForm.ker x →
        mextDeriv G.clockForm x ![u, w] = 0 := by
  simp only [GalileiManifold.isTwistlessTorsional_iff, RoughForm.mem_ker]
  constructor
  · intro h x u w hu hw
    have hx := congrFun h x
    rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply', Pi.zero_apply] at hx
    exact (wedge_one_two_eq_zero_iff_ker_le (G.clockForm_ne_zero x)
      (mextDeriv G.clockForm x)).mp hx u w hu hw
  · intro h; funext x
    rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply', Pi.zero_apply]
    exact (wedge_one_two_eq_zero_iff_ker_le (G.clockForm_ne_zero x)
      (mextDeriv G.clockForm x)).mpr (h x)

/-- Linear-map view of `G.sharp x` on `TangentSpace I x →L[ℝ] ℝ`. -/
def GalileiManifold.sharpₗ [IsManifold I 2 M] {r : ℕ∞} {n : ℕ}
    (G : GalileiManifold I M r n) (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] TangentSpace I x where
  toFun := G.sharp x
  map_add' := G.sharp_add x
  map_smul' c α := by simp

private theorem finrank_ker_oneForm_eq [IsManifold I 1 M] {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) (α : RoughForm I M ℝ 1) (x : M) (hα : α x ≠ 0) :
    Module.finrank ℝ (α.ker x) = n := by
  have hne : (α.eval x) ≠ 0 := fun h0 ↦ hα
    (RoughForm.ker_eq_top_iff.mp (by rw [RoughForm.ker_eq_ker_eval, h0, LinearMap.ker_zero]))
  obtain ⟨v, hv⟩ : ∃ v, α.eval x v ≠ 0 := by
    by_contra h; push Not at h; exact hne (LinearMap.ext h)
  have hle1 : Module.finrank ℝ (LinearMap.range (α.eval x)) ≤ 1 := by
    simpa using Submodule.finrank_le (α.eval x).range
  have hpos1 : 0 < Module.finrank ℝ (LinearMap.range (α.eval x)) :=
    Module.finrank_pos_iff.mpr ⟨⟨α.eval x v, ⟨v, rfl⟩⟩, ⟨0, Submodule.zero_mem _⟩,
      fun h0 ↦ hv (congrArg Subtype.val h0)⟩
  have hsum := LinearMap.finrank_range_add_finrank_ker (α.eval x)
  rw [← RoughForm.ker_eq_ker_eval, finrank_tangentSpace_eq x, hdim] at hsum
  omega

/-- At every point `x` of a Galilei manifold `G`, the range of `h_x^♯` equals `ker(τ_x)`. -/
theorem GalileiManifold.range_sharp_eq_ker [IsManifold I 2 M] {r : ℕ∞} {n : ℕ}
    (G : GalileiManifold I M r n) (x : M) :
    LinearMap.range (G.sharpₗ x) = G.clockForm.ker x := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨α, rfl⟩; exact RoughForm.mem_ker.mpr (G.clockForm_sharp x α)
  · have hker_sharp : LinearMap.ker (G.sharpₗ x) = Submodule.span ℝ {covectorAt G.clockForm x} := by
      apply le_antisymm
      · intro α hα; apply G.spaceMetric_ker_eq_span_clockForm
        rw [← G.apply_sharp x α α]; change α (G.sharpₗ x α) = 0
        rw [LinearMap.mem_ker.mp hα, map_zero]
      · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
        exact G.sharp_covectorAt_clockForm x
    have hτne : covectorAt G.clockForm x ≠ 0 := fun h0 ↦
      G.clockForm_ne_zero x ((covectorAt_eq_zero_iff G.clockForm x).mp h0)
    have hsum1 := LinearMap.finrank_range_add_finrank_ker (G.sharpₗ x)
    rw [hker_sharp, finrank_span_singleton hτne, finrank_cotangentSpace_eq x, G.dim_eq] at hsum1
    have hker_dim := finrank_ker_oneForm_eq G.dim_eq G.clockForm x (G.clockForm_ne_zero x)
    omega

/-- **Equation 4.2 (`IsTwistlessTorsionalSpaceMetric`)**: the coordinate-free formulation of the
twistless torsion condition `(γ⁻¹)_{μν} v^ν h^{λ[ρ} ∂_λ h^{σ]μ} = 0` in terms of `h` and `v`,
expressed via `(γ⁻¹)(v, [h^♯(α), h^♯(β)]) = 0` for local `C^r` `1`-forms `α, β`. -/
def IsTwistlessTorsionalSpaceMetric [IsManifold I 2 M] (r : ℕ∞)
    (h : ContravariantTwoTensor I M) (v : ∀ x : M, TangentSpace I x) : Prop :=
  ∀ (U : Set M) (α β : RoughForm I M ℝ 1), IsOpen U →
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) U →
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (β y)) U →
    ∀ x ∈ U,
      (cometricFlat (cometricAdd h (rankOneTensor v)) v) x
        ![mlieBracket I (fun y ↦ sharpOfTensor h y (covectorAt α y))
          (fun y ↦ sharpOfTensor h y (covectorAt β y)) x] = 0

/-- **Equation 4.2 (`isTwistlessTorsional_iff_spaceMetric_condition`)**:
on a Galilei manifold `(M, τ, h)` with a `C^r` unit timelike vector field `v`, twistless torsion
`τ ∧ dτ = 0` is equivalent to `(h^♯(α), h^♯(β))` annihilating `dτ` for all covectors `α, β`, and
also equivalent to `(γ⁻¹)(v, [h^♯(α), h^♯(β)]) = 0` for all local `C^r` `1`-forms `α, β`. -/
theorem isTwistlessTorsional_iff_spaceMetric_condition [T2Space M] [IsManifold I ∞ M]
    {r : ℕ∞} {n : ℕ} (G : GalileiManifold I M r n) {v : ∀ x : M, TangentSpace I x}
    (hv : G.IsUnitTimelike v) :
    (G.IsTwistlessTorsional ↔
      ∀ (x : M) (α β : TangentSpace I x →L[ℝ] ℝ),
        mextDeriv G.clockForm x ![G.sharp x α, G.sharp x β] = 0) ∧
    (G.IsTwistlessTorsional ↔
      IsTwistlessTorsionalSpaceMetric (I := I) r G.spaceMetric v) := by
  have hsharp_eq : ∀ (x : M) (α : TangentSpace I x →L[ℝ] ℝ),
      G.sharp x α = sharpOfTensor G.spaceMetric x α := fun x α ↦
    sharpOfTensor_ext fun β ↦ by
      simp [G.apply_sharp x α β, apply_sharpOfTensor G.spaceMetric x α β]
  have h1 : G.IsTwistlessTorsional ↔
      ∀ (x : M) (α β : TangentSpace I x →L[ℝ] ℝ),
        mextDeriv G.clockForm x ![G.sharp x α, G.sharp x β] = 0 := by
    rw [isTwistlessTorsional_iff_ker_le_mextDeriv]
    refine ⟨fun h x α β ↦ h x _ _ (RoughForm.mem_ker.mpr (G.clockForm_sharp x α))
      (RoughForm.mem_ker.mpr (G.clockForm_sharp x β)), fun h x u w hu hw ↦ ?_⟩
    rw [← G.range_sharp_eq_ker x] at hu hw
    obtain ⟨α, rfl⟩ := hu; obtain ⟨β, rfl⟩ := hw; exact h x α β
  have hflat : cometricFlat (cometricAdd G.spaceMetric (rankOneTensor v)) v = G.clockForm := by
    funext x
    rw [← ofCovectorAt_covectorAt G.clockForm x,
      ← ofCovectorAt_covectorAt (cometricFlat (cometricAdd G.spaceMetric (rankOneTensor v)) v) x]
    congr 1; symm
    refine cometricFlat_unique (isRiemannianCometric_cometricOfSpaceMetric G hv) v trivial
      fun β ↦ ?_
    simp [G.spaceMetric_clockForm x β, covectorAt_apply, hv x trivial]
  have hr1 : (1 : WithTop ℕ∞) ≤ r := by
    exact_mod_cast le_trans (by norm_num : (1 : ℕ∞) ≤ 2) G.two_le_reg
  have hτdiff : ∀ x : M, MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (G.clockForm y)) x := fun x ↦
    (((isSmoothForm_def r _).mp G.clockForm_smooth).of_le hr1).mdifferentiableAt one_ne_zero
  have hbr_of {U : Set M} (hU : IsOpen U) {α β : RoughForm I M ℝ 1}
      (hα : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) U)
      (hβ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (β y)) U) {x : M} (hx : x ∈ U) :
      (cometricFlat (cometricAdd G.spaceMetric (rankOneTensor v)) v) x
        ![mlieBracket I (fun y ↦ sharpOfTensor G.spaceMetric y (covectorAt α y))
          (fun y ↦ sharpOfTensor G.spaceMetric y (covectorAt β y)) x] =
        -mextDeriv G.clockForm x ![G.sharp x (covectorAt α x), G.sharp x (covectorAt β x)] := by
    have hXα := (contMDiffOn_sharpOfTensor hU G.spaceMetric_smooth hα).of_le hr1
    have hXβ := (contMDiffOn_sharpOfTensor hU G.spaceMetric_smooth hβ).of_le hr1
    have hbr := RoughForm.apply_mlieBracket_eq_neg_mextDeriv (hτdiff x)
      ((hXα.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt one_ne_zero)
      ((hXβ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt one_ne_zero)
      (Eventually.of_forall fun y ↦ RoughForm.mem_ker.mpr
        (by rw [← hsharp_eq]; exact G.clockForm_sharp y (covectorAt α y)))
      (Eventually.of_forall fun y ↦ RoughForm.mem_ker.mpr
        (by rw [← hsharp_eq]; exact G.clockForm_sharp y (covectorAt β y)))
    rw [hflat, hbr, ← hsharp_eq, ← hsharp_eq]
  have h2 : G.IsTwistlessTorsional ↔
      IsTwistlessTorsionalSpaceMetric (I := I) r G.spaceMetric v := by
    rw [h1]
    refine ⟨fun h U α β hU hα hβ x hx ↦ by rw [hbr_of hU hα hβ hx, h x _ _, neg_zero],
      fun h x α₀ β₀ ↦ ?_⟩
    let e := trivializationAt E (TangentSpace I) x
    have hxe : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
    let α : RoughForm I M ℝ 1 :=
      fun y ↦ ofCovectorAt ((α₀ ∘L e.symmL ℝ x) ∘L e.continuousLinearMapAt ℝ y)
    let β : RoughForm I M ℝ 1 :=
      fun y ↦ ofCovectorAt ((β₀ ∘L e.symmL ℝ x) ∘L e.continuousLinearMapAt ℝ y)
    have hconst_on (c₀ : E →L[ℝ] ℝ) :
        ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
          (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y
            (ofCovectorAt (c₀ ∘L e.continuousLinearMapAt ℝ y))) e.baseSet := by
      intro y hy
      let e' := trivializationAt E (TangentSpace I) y
      have hye' : y ∈ e'.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) y
      have hcc : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) r
          (fun z ↦ c₀ ∘L (e'.coordChangeL ℝ e z : E →L[ℝ] E)) y :=
        (ContinuousLinearMap.compL ℝ E E ℝ c₀).contDiff.contDiffAt.comp_contMDiffAt
          (contMDiffAt_coordChangeL hye' hy)
      refine (contMDiffAt_ofCovectorAt_comp_clm r y hcc).contMDiffWithinAt.congr_of_eventuallyEq
        ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds
          ((e.open_baseSet.inter e'.open_baseSet).mem_nhds ⟨hy, hye'⟩)] with z hz
        congr 1; ext w
        simp only [ofCovectorAt_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe]
        rw [e.continuousLinearMapAt_apply_of_mem ℝ hz.1,
          e'.continuousLinearMapAt_apply_of_mem ℝ hz.2,
          e'.coordChangeL_apply e ⟨hz.2, hz.1⟩,
          e'.symm_apply_apply_mk hz.2 (w 0)]
      · congr 1; ext w
        simp only [ofCovectorAt_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe]
        rw [e.continuousLinearMapAt_apply_of_mem ℝ hy,
          e'.continuousLinearMapAt_apply_of_mem ℝ hye',
          e'.coordChangeL_apply e ⟨hye', hy⟩,
          e'.symm_apply_apply_mk hye' (w 0)]
    have hα : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) e.baseSet :=
      hconst_on (α₀ ∘L e.symmL ℝ x)
    have hβ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (β y)) e.baseSet :=
      hconst_on (β₀ ∘L e.symmL ℝ x)
    have h0 := h e.baseSet α β e.open_baseSet hα hβ x hxe
    rw [hbr_of e.open_baseSet hα hβ hxe, neg_eq_zero] at h0
    have hαx : covectorAt α x = α₀ := by
      ext w; simp [α, Trivialization.symmL_apply, Trivialization.linearMapAt_apply, hxe,
        e.symm_apply_apply_mk hxe w]
    have hβx : covectorAt β x = β₀ := by
      ext w; simp [β, Trivialization.symmL_apply, Trivialization.linearMapAt_apply, hxe,
        e.symm_apply_apply_mk hxe w]
    rwa [hαx, hβx] at h0
  exact ⟨h1, h2⟩

end TwistlessTorsionCharacterizations

section ParametrizationTheorem2

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **Canonical zero-representative Bargmann form (`zeroBargmannForm`)**:
given a `C^{r+1}` Galilei manifold `(M, τ, h)` (`1 ≤ r`) and a global `C^r` unit timelike vector
field `v₀`, constructs the canonical `BargmannForm` whose representative with respect to `v₀`
vanishes (`a_{v₀} = 0`) and whose representative with respect to any local `C^r` unit timelike
vector field `v` is `a_v = β₀ + (1/2) h(β₀, β₀) τ`, where `β₀ = (γ₀⁻¹)(v₀ - v, ·)` for
`γ₀ = h + v₀ ⊗ v₀`. -/
def zeroBargmannForm [T2Space M] [IsManifold I ∞ M] {r : ℕ∞} {n : ℕ}
    (G : GalileiManifold I M (r + 1) n) (hr : 1 ≤ r)
    (v₀ : ∀ x : M, TangentSpace I x) (hv₀ : G.IsUnitTimelike v₀)
    (hv₀s : ContMDiff I I.tangent r (fun x ↦ (v₀ x : TangentBundle I M))) :
    BargmannForm G where
  one_le_reg := hr
  rep _U v :=
    let γ₀ := cometricOfSpaceMetric G v₀
    let β₀ := cometricFlat γ₀ (fun x ↦ v₀ x - v x)
    β₀ + fun x ↦ ((1 / 2 : ℝ) * G.spaceMetric x (covectorAt β₀ x) (covectorAt β₀ x)) •
      G.clockForm x
  rep_smooth {U v} hU _hv hvs := by
    let γ₀ := cometricOfSpaceMetric G v₀
    let β₀ := cometricFlat γ₀ (fun x ↦ v₀ x - v x)
    have hreg : (r : WithTop ℕ∞) ≤ ((r + 1 : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_self_add
    have hhs_r : IsContMDiffContravariantTwoTensor I r G.spaceMetric :=
      IsContMDiffContravariantTwoTensor.of_le le_self_add G.spaceMetric_smooth
    have hγ₀s : IsContMDiffContravariantTwoTensor I r γ₀ :=
      isContMDiffOn_cometricAdd hhs_r (isContMDiffOn_rankOneTensor isOpen_univ hv₀s.contMDiffOn)
    have hγ₀r : IsRiemannianCometricOn γ₀ U :=
      ⟨fun x _ α β ↦ (isRiemannianCometric_cometricOfSpaceMetric G hv₀).1 x trivial α β,
       fun x _ α ↦ (isRiemannianCometric_cometricOfSpaceMetric G hv₀).2.1 x trivial α,
       fun x _ α h ↦ (isRiemannianCometric_cometricOfSpaceMetric G hv₀).2.2 x trivial α h⟩
    have hdiff_v : ContMDiffOn I I.tangent r (fun x ↦ ((v₀ x - v x : TangentSpace I x) :
        TangentBundle I M)) U := by
      intro x hx; rw [contMDiffWithinAt_section_iff]
      let e := trivializationAt E (TangentSpace I) x
      have hxe := mem_baseSet_trivializationAt E (TangentSpace I) x
      have h1 := ((contMDiffAt_section_iff (F := E) (s := v₀) x).mp (hv₀s x)).contMDiffWithinAt
        (s := U)
      have h2 := ((contMDiffWithinAt_section_iff (F := E) (s := v)).mp (hvs x hx))
      refine (h1.sub h2).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (e.open_baseSet.mem_nhds hxe)] with y hy
        exact (e.linear ℝ hy).map_sub (v₀ y) (v y)
      · exact (e.linear ℝ hxe).map_sub (v₀ x) (v x)
    have hβ₀ := isContMDiffOn_cometricFlat hU hγ₀s hγ₀r hdiff_v
    have hnorm : ContMDiffOn I 𝓘(ℝ) r
        (fun x ↦ (1 / 2 : ℝ) * G.spaceMetric x (covectorAt β₀ x) (covectorAt β₀ x)) U :=
      fun x₀ hx₀ ↦
        (contMDiffAt_const.mul
          (contMDiffAt_pair_local_forms hhs_r hU hx₀ hβ₀ hβ₀)).contMDiffWithinAt
    have hτr : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
        (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) x (G.clockForm x)) U :=
      (((isSmoothForm_def (r + 1) _).mp G.clockForm_smooth).of_le hreg).contMDiffOn
    exact ContMDiffOn.add_section hβ₀ (hnorm.smul_section hτr)
  rep_congr_at {U U' v v' x} _ _ _ _ _ _ _ _ hvv' := by
    have hβeq : (cometricFlat (cometricOfSpaceMetric G v₀) fun x ↦ v₀ x - v x) x =
        (cometricFlat (cometricOfSpaceMetric G v₀) fun x ↦ v₀ x - v' x) x :=
      cometricFlat_congr_at (by rw [hvv'])
    have hcov : covectorAt (cometricFlat (cometricOfSpaceMetric G v₀) fun x ↦ v₀ x - v x) x =
        covectorAt (cometricFlat (cometricOfSpaceMetric G v₀) fun x ↦ v₀ x - v' x) x := by
      ext w; simp [covectorAt_apply, hβeq]
    simp only [Pi.add_apply, hβeq, hcov]
  milne_boost_law {U v v' β x} _ hx hv hv' _ _ hβv hβsharp := by
    let γ₀ := cometricOfSpaceMetric G v₀
    have hγ₀r : IsRiemannianCometricOn γ₀ univ := isRiemannianCometric_cometricOfSpaceMetric G hv₀
    let β₀ := covectorAt (cometricFlat γ₀ (fun y ↦ v₀ y - v y)) x
    let β₀' := covectorAt (cometricFlat γ₀ (fun y ↦ v₀ y - v' y)) x
    have hβ_props (w : ∀ y : M, TangentSpace I y) (hw : G.IsUnitTimelikeOn w U) :
        let η := covectorAt (cometricFlat γ₀ (fun y ↦ v₀ y - w y)) x
        (∀ ζ, γ₀ x η ζ = ζ (v₀ x - w x)) ∧ η (v₀ x) = 0 ∧ G.sharp x η = v₀ x - w x := by
      intro η
      have hspec : ∀ ζ, γ₀ x η ζ = ζ (v₀ x - w x) := cometricFlat_spec hγ₀r _ trivial
      have hv0 : η (v₀ x) = 0 := by
        simpa [γ₀, cometricOfSpaceMetric_apply, G.spaceMetric_symm, G.spaceMetric_clockForm,
          covectorAt_apply, hv₀ x trivial, hw x hx] using hspec (covectorAt G.clockForm x)
      refine ⟨hspec, hv0, sharpOfTensor_ext fun ζ ↦ ?_⟩
      exact (G.apply_sharp x η ζ).trans (by have h1 := hspec ζ; simpa [γ₀, hv0] using h1)
    obtain ⟨hβ₀_spec, _, hβ₀_sharp⟩ := hβ_props v hv
    obtain ⟨hβ₀'_spec, _, _⟩ := hβ_props v' hv'
    let cβ : ℝ := (covectorAt β x) (v₀ x)
    have hrel : β₀' = β₀ + covectorAt β x - cβ • covectorAt G.clockForm x := by
      let d := β₀' - (β₀ + covectorAt β x - cβ • covectorAt G.clockForm x)
      rw [← sub_eq_zero]; apply hγ₀r.2.2 x trivial d
      have h3 : γ₀ x (covectorAt β x) d = d (v x - v' x) + cβ * d (v₀ x) := by
        simp only [γ₀, cometricOfSpaceMetric_apply, ← G.apply_sharp, hβsharp, cβ]
      have h4 : γ₀ x (covectorAt G.clockForm x) d = d (v₀ x) := by
        simp [γ₀, cometricOfSpaceMetric_apply, G.spaceMetric_clockForm, covectorAt_apply,
          hv₀ x trivial]
      have hlin : γ₀ x d d = γ₀ x β₀' d - γ₀ x β₀ d - γ₀ x (covectorAt β x) d +
          cβ * γ₀ x (covectorAt G.clockForm x) d := by
        dsimp only [d]
        simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul]; ring
      rw [hlin, hβ₀'_spec d, hβ₀_spec d, h3, h4]; simp only [map_sub]; ring
    have hcβ_eq : cβ = G.spaceMetric x β₀ (covectorAt β x) := by
      have h1 : (covectorAt β x) (v₀ x - v x) = (covectorAt β x) (v₀ x) - (covectorAt β x) (v x) :=
        map_sub _ _ _
      rw [← hβ₀_sharp, G.apply_sharp, covectorAt_apply (v := v x), hβv, sub_zero] at h1
      exact h1.symm
    have hh_expand : G.spaceMetric x β₀' β₀' =
        G.spaceMetric x β₀ β₀ + 2 * cβ + G.spaceMetric x (covectorAt β x) (covectorAt β x) := by
      rw [hrel]
      simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
        G.spaceMetric_clockForm, G.spaceMetric_symm x _ (covectorAt G.clockForm x)]
      rw [G.spaceMetric_symm x (covectorAt β x) β₀, ← hcβ_eq]; ring
    simp only [Pi.add_apply]
    rw [← ofCovectorAt_covectorAt (cometricFlat (cometricOfSpaceMetric G v₀) _) x,
      ← ofCovectorAt_covectorAt (cometricFlat (cometricOfSpaceMetric G v₀) _) x,
      ← ofCovectorAt_covectorAt β x, ← ofCovectorAt_covectorAt G.clockForm x]
    ext w
    have hrelw := congrArg (fun f : TangentSpace I x →L[ℝ] ℝ ↦ f (w 0)) hrel
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul] at hrelw
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      ofCovectorAt_apply, smul_eq_mul]
    change β₀' (w 0) + ((1 / 2 : ℝ) * G.spaceMetric x β₀' β₀') * covectorAt G.clockForm x (w 0) =
      (β₀ (w 0) + ((1 / 2 : ℝ) * G.spaceMetric x β₀ β₀) * covectorAt G.clockForm x (w 0)) +
      (covectorAt β x) (w 0) +
      ((1 / 2 : ℝ) * G.spaceMetric x (covectorAt β x) (covectorAt β x)) *
        covectorAt G.clockForm x (w 0)
    rw [hrelw, hh_expand]; ring

@[simp]
theorem zeroBargmannForm_rep_self [T2Space M] [IsManifold I ∞ M] {r : ℕ∞} {n : ℕ}
    (G : GalileiManifold I M (r + 1) n) (hr : 1 ≤ r)
    (v₀ : ∀ x : M, TangentSpace I x) (hv₀ : G.IsUnitTimelike v₀)
    (hv₀s : ContMDiff I I.tangent r (fun x ↦ (v₀ x : TangentBundle I M))) :
    (zeroBargmannForm G hr v₀ hv₀ hv₀s).rep univ v₀ = 0 := by
  ext x w
  have hcov0 :
      covectorAt (cometricFlat (cometricOfSpaceMetric G v₀) (fun y ↦ v₀ y - v₀ y)) x = 0 := by
    apply (isRiemannianCometric_cometricOfSpaceMetric G hv₀).2.2 x trivial
    rw [cometricFlat_spec (isRiemannianCometric_cometricOfSpaceMetric G hv₀) _ trivial]
    simp only [sub_self, map_zero]
  have hβ0 : cometricFlat (cometricOfSpaceMetric G v₀) (fun y ↦ v₀ y - v₀ y) x = 0 := by
    rw [← ofCovectorAt_covectorAt (cometricFlat _ _) x, hcov0]; ext v; simp
  dsimp only [zeroBargmannForm, Pi.add_apply]
  rw [hβ0, hcov0]
  simp

/-- **Theorem 2 (`thm_param_TTNC_forward`, `\label{thm:param_TTNC}` forward direction)**:
given an `(n + 1)`-dimensional Hausdorff smooth manifold `M` (`1 ≤ n`, `1 ≤ r`), a `C^{r+1}`
symmetric positive-semidefinite contravariant `2`-tensor `h` of rank `n`, and a `C^{r+1}` vector
field `v` such that (i) `γ = h + v ⊗ v` is a Riemannian cometric and (ii) the twistless torsion
condition `IsTwistlessTorsionalSpaceMetric (r + 1) h v` (Eq. 4.2) holds, constructs the unique
twistless-torsional `GalileiManifold` `(M, τ, h)` with unit timelike `v` and the canonical
`BargmannForm` whose representative with respect to `v` vanishes (`a_v = 0`). -/
theorem thm_param_TTNC_forward [T2Space M] [IsManifold I ∞ M] {r : ℕ∞} {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) (hn : 1 ≤ n) (hr : 1 ≤ r)
    {h : ContravariantTwoTensor I M} (hhs : IsContMDiffContravariantTwoTensor I (r + 1) h)
    (hhsymm : ∀ x α β, h x α β = h x β α) (hhnonneg : ∀ x α, 0 ≤ h x α α)
    (hhrank : ∀ x, Module.finrank ℝ (LinearMap.range (sharpOfTensorₗ h x)) = n)
    {v : ∀ x : M, TangentSpace I x}
    (hvs : ContMDiff I I.tangent (r + 1) (fun x ↦ (v x : TangentBundle I M)))
    (hγ : IsRiemannianCometricOn (cometricAdd h (rankOneTensor v)) univ)
    (htt : IsTwistlessTorsionalSpaceMetric (I := I) (r + 1) h v) :
    ∃ (G : GalileiManifold I M (r + 1) n) (B : BargmannForm G),
      G.spaceMetric = h ∧ G.IsUnitTimelike v ∧ G.IsTwistlessTorsional ∧
      B.rep univ v = 0 := by
  have h2le : (2 : ℕ∞) ≤ r + 1 := by
    have h1 : (1 : ℕ∞) + 1 ≤ r + 1 := add_le_add_left hr 1
    simpa [one_add_one_eq_two] using h1
  let G := galileiManifoldOfSpaceMetricTimelike hdim hn h2le hhs hhsymm hhnonneg hhrank hvs hγ
  have hv := galileiManifoldOfSpaceMetricTimelike_isUnitTimelike
    hdim hn h2le hhs hhsymm hhnonneg hhrank hvs hγ
  have hvs_r : ContMDiff I I.tangent r (fun x ↦ (v x : TangentBundle I M)) :=
    hvs.of_le (by exact_mod_cast le_self_add)
  exact ⟨G, zeroBargmannForm G hr v hv hvs_r, rfl, hv,
    (isTwistlessTorsional_iff_spaceMetric_condition G hv).2.mpr htt,
    zeroBargmannForm_rep_self G hr v hv hvs_r⟩

end ParametrizationTheorem2

section ParametrizationTheorem3

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **Equation 4.3 (`existsUnique_clockForm_of_integrableDistribution`)**:
given a `C^{r+1}` involutive distribution `D` of rank `n` on an `(n + 1)`-dimensional Hausdorff
smooth manifold `M` (`1 ≤ n`, `1 ≤ r`) and a `C^{r+1}` Riemannian cometric `γ` on `M`, around any
point `x₀ ∈ M` with a chosen coorientation vector `u₀ ∉ D x₀`, there exists a connected open
neighborhood `U` of `x₀` and a unique `C^{r+1}` nowhere-vanishing `1`-form `τ` on `U` satisfying
`ker τ = D`, `γ(τ, τ) = 1`, `τ(u₀) > 0`, and `τ ∧ dτ = 0` on `U`. -/
theorem existsUnique_clockForm_of_integrableDistribution [T2Space M] [IsManifold I ∞ M]
    {r : ℕ∞} {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1)
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hD : IsContMDiffDistribution I (r + 1) n D)
    (hDi : IsInvolutiveDistribution I D)
    {γ : ContravariantTwoTensor I M}
    (hγs : IsContMDiffContravariantTwoTensor I (r + 1) γ)
    (hγr : IsRiemannianCometricOn γ univ)
    {x₀ : M} {u₀ : TangentSpace I x₀} (hu₀ : u₀ ∉ D x₀) :
    ∃ (U : TopologicalSpace.Opens M) (τ : RoughForm I M ℝ 1),
      x₀ ∈ U ∧ IsConnected (U : Set M) ∧
      ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) (r + 1)
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (τ y)) U ∧
      (∀ y ∈ U, τ y ≠ 0) ∧
      (∀ y ∈ U, τ.ker y = D y) ∧
      (∀ y ∈ U, γ y (covectorAt τ y) (covectorAt τ y) = 1) ∧
      0 < τ x₀ ![u₀] ∧
      (∀ y ∈ U, (τ.wedge (mextDeriv τ)) y = 0) ∧
      (∀ τ' : RoughForm I M ℝ 1,
        ContinuousOn (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (τ' y)) U →
        (∀ y ∈ U, τ'.ker y = D y) →
        (∀ y ∈ U, γ y (covectorAt τ' y) (covectorAt τ' y) = 1) →
        0 < τ' x₀ ![u₀] →
        ∀ y ∈ U, τ' y = τ y) := by
  have : IsManifold I ((r : WithTop ℕ∞) + 1 + 1) M :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : r + 1 + 1 ≤ ⊤))
  obtain ⟨U₀, hU₀, hx₀U₀, α, hαs, hαu₀, hαD⟩ := hD.exists_roughForm_apply_ne_zero hu₀
  let ψ := extChartAt I x₀
  let T : Set (range I) := Subtype.val ⁻¹' ψ.target
  have hT_open : IsOpen T := by
    have heq : T = Subtype.val ⁻¹' (I.symm ⁻¹' (chartAt H x₀).target) := by
      ext ⟨z, _⟩; simp [T, ψ, extChartAt]
    rw [heq]
    exact ((chartAt H x₀).open_target.preimage I.continuous_symm).preimage continuous_subtype_val
  have hpre_open : IsOpen (Subtype.val ⁻¹' (ψ.target ∩ ψ.symm ⁻¹' U₀) : Set (range I)) :=
    ((continuousOn_extChartAt_symm x₀).comp continuous_subtype_val.continuousOn
      (fun _ hz ↦ hz)).isOpen_inter_preimage hT_open hU₀
  obtain ⟨W, hWopen, hWeq⟩ := isOpen_induced_iff.mp hpre_open
  have hx₀W : ψ x₀ ∈ W := by
    have hmem : (⟨ψ x₀, mem_range_self _⟩ : range I) ∈
        Subtype.val ⁻¹' (ψ.target ∩ ψ.symm ⁻¹' U₀) :=
      ⟨mem_extChartAt_target x₀, by simp [ψ, hx₀U₀]⟩
    rwa [← hWeq] at hmem
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hWopen (ψ x₀) hx₀W
  let B : Set E := Metric.ball (ψ x₀) ε ∩ range I
  have hBsub : B ⊆ ψ.target ∩ ψ.symm ⁻¹' U₀ := by
    rintro z ⟨hzb, hzr⟩
    have hzW : (⟨z, hzr⟩ : range I) ∈ Subtype.val ⁻¹' W := hball hzb
    rwa [hWeq] at hzW
  let U : TopologicalSpace.Opens M :=
    ⟨ψ.source ∩ ψ ⁻¹' Metric.ball (ψ x₀) ε,
      (continuousOn_extChartAt x₀).isOpen_inter_preimage
        (isOpen_extChartAt_source x₀) Metric.isOpen_ball⟩
  have hx₀U : x₀ ∈ U := ⟨mem_extChartAt_source x₀, Metric.mem_ball_self hεpos⟩
  have hUU₀ : (U : Set M) ⊆ U₀ := fun y hy ↦ by
    have hmem := (hBsub ⟨hy.2, mem_range_self _⟩).2
    have hli : ψ.symm (ψ y) = y := (extChartAt I x₀).left_inv hy.1
    simpa [Set.mem_preimage, hli] using hmem
  have hUeq_im : (U : Set M) = ψ.symm '' B := by
    ext y
    refine ⟨fun hy ↦ ⟨ψ y, ⟨hy.2, mem_range_self _⟩, (extChartAt I x₀).left_inv hy.1⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    have hzt : z ∈ ψ.target := (hBsub hz).1
    have hri : ψ (ψ.symm z) = z := (extChartAt I x₀).right_inv hzt
    have hballz := hz.1
    exact ⟨(extChartAt I x₀).map_target hzt, by simpa [Set.mem_preimage, hri] using hballz⟩
  have hUconn : IsConnected (U : Set M) :=
    hUeq_im ▸ (((convex_ball (ψ x₀) ε).inter I.convex_range).isConnected
      ⟨ψ x₀, Metric.mem_ball_self hεpos, mem_range_self _⟩).image ψ.symm
      ((continuousOn_extChartAt_symm x₀).mono fun z hz ↦ (hBsub hz).1)
  let s₀ : ℝ := if 0 < α x₀ ![u₀] then 1 else -1
  let α₁ : RoughForm I M ℝ 1 := s₀ • α
  have hα₁u₀ : 0 < α₁ x₀ ![u₀] := by
    simp only [α₁, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, s₀]
    split_ifs with hp
    · linarith
    · push Not at hp; have hlt : α x₀ ![u₀] < 0 := lt_of_le_of_ne hp hαu₀; linarith
  have hα₁s : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) (r + 1)
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α₁ y)) U :=
    contMDiffOn_const.smul_section (hαs.mono hUU₀)
  have hα₁ker : ∀ y ∈ U, α₁ y ≠ 0 ∧ α₁.ker y = D y := by
    intro y hy
    obtain ⟨hne, hle⟩ := hαD y (hUU₀ hy)
    have hs₀ : s₀ ≠ 0 := by dsimp [s₀]; split_ifs <;> norm_num
    have hne1 : α₁ y ≠ 0 := smul_ne_zero hs₀ hne
    refine ⟨hne1, (Submodule.eq_of_le_of_finrank_eq
      (fun v hv ↦ RoughForm.mem_ker.mpr (by simp [α₁, RoughForm.mem_ker.mp (hle hv)]))
      ((hD.finrank_eq y).trans (finrank_ker_oneForm_eq hdim α₁ y hne1).symm)).symm⟩
  let c : M → ℝ := fun y ↦ γ y (covectorAt α₁ y) (covectorAt α₁ y)
  have hcpos : ∀ y ∈ U, 0 < c y := fun y hy ↦ by
    have hne : covectorAt α₁ y ≠ 0 := fun h0 ↦ (hα₁ker y hy).1 ((covectorAt_eq_zero_iff α₁ y).mp h0)
    exact lt_of_le_of_ne (hγr.2.1 y trivial _) (fun h0 ↦ hne (hγr.2.2 y trivial _ h0.symm))
  have hcs : ContMDiffOn I 𝓘(ℝ) (r + 1) c U :=
    fun y₀ hy₀ ↦ (contMDiffAt_pair_local_forms hγs U.isOpen hy₀ hα₁s hα₁s).contMDiffWithinAt
  let f : M → ℝ := fun y ↦ (Real.sqrt (c y))⁻¹
  have hfs : ContMDiffOn I 𝓘(ℝ) (r + 1) f U := fun y hy ↦ by
    have hsqrt : ContMDiffWithinAt I 𝓘(ℝ) (r + 1) (fun x ↦ Real.sqrt (c x)) U y :=
      (Real.contDiffAt_sqrt (ne_of_gt (hcpos y hy))).comp_contMDiffWithinAt (hcs y hy)
    exact ContMDiffWithinAt.inv₀ hsqrt (ne_of_gt (Real.sqrt_pos.mpr (hcpos y hy)))
  let τ : RoughForm I M ℝ 1 := fun y ↦ f y • α₁ y
  have hτs : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) (r + 1)
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (τ y)) U := hfs.smul_section hα₁s
  have hτne : ∀ y ∈ U, τ y ≠ 0 := fun y hy ↦
    smul_ne_zero (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (hcpos y hy)))) (hα₁ker y hy).1
  have hτker : ∀ y ∈ U, τ.ker y = D y := fun y hy ↦ by
    have hfne : f y ≠ 0 := inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (hcpos y hy)))
    rw [← (hα₁ker y hy).2]; ext v
    simp [τ, RoughForm.mem_ker, hfne]
  have hτnorm : ∀ y ∈ U, γ y (covectorAt τ y) (covectorAt τ y) = 1 := fun y hy ↦ by
    simp only [τ, covectorAt_smul, map_smul, smul_apply, smul_eq_mul, f]
    have hsq := Real.mul_self_sqrt (le_of_lt (hcpos y hy))
    rw [← mul_assoc, ← mul_inv, hsq, inv_mul_cancel₀ (ne_of_gt (hcpos y hy))]
  have hτu₀ : 0 < τ x₀ ![u₀] := mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hcpos x₀ hx₀U))) hα₁u₀
  have hτtt : ∀ y ∈ U, (τ.wedge (mextDeriv τ)) y = 0 := by
    intro y hy
    rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply',
      wedge_one_two_eq_zero_iff_ker_le (hτne y hy)]
    intro u w hu hw
    have hr1 : (r + 1 : WithTop ℕ∞) ≠ 0 := by simp
    refine hDi.mextDeriv_apply_eq_zero hD hr1
      ((hτs.contMDiffAt (U.isOpen.mem_nhds hy)).mdifferentiableAt hr1)
      ?_
      (hτker y hy ▸ RoughForm.mem_ker.mpr hu) (hτker y hy ▸ RoughForm.mem_ker.mpr hw)
    filter_upwards [U.isOpen.mem_nhds hy] with z hz
    rw [hτker z hz]
  refine ⟨U, τ, hx₀U, hUconn, hτs, hτne, hτker, hτnorm, hτu₀, hτtt, ?_⟩
  intro τ' hτ'c hτ'ker hτ'norm hτ'u₀ y hy
  let g : M → ℝ := fun z ↦ γ z (covectorAt τ' z) (covectorAt τ z)
  have hprop : ∀ z ∈ U, covectorAt τ' z = g z • covectorAt τ z ∧ (g z) ^ 2 = 1 := by
    intro z hz
    have hker_le : LinearMap.ker (covectorAt τ z).toLinearMap ≤
        LinearMap.ker (covectorAt τ' z).toLinearMap := by
      intro w hw
      have hw1 : w ∈ τ.ker z := RoughForm.mem_ker.mpr (by simpa [covectorAt_apply] using hw)
      rw [hτker z hz, ← hτ'ker z hz] at hw1
      simpa [covectorAt_apply] using RoughForm.mem_ker.mp hw1
    have hspan : (covectorAt τ' z).toLinearMap ∈
        Submodule.span ℝ
          ({(covectorAt τ z).toLinearMap} : Set (Module.Dual ℝ (TangentSpace I z))) := by
      simpa only [Set.range_const, iInf_const] using
        (mem_span_of_iInf_ker_le_ker (L := fun _ : Unit ↦ (covectorAt τ z).toLinearMap)
          (K := (covectorAt τ' z).toLinearMap) (by simpa only [iInf_const] using hker_le))
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hspan
    have hcov : covectorAt τ' z = k • covectorAt τ z :=
      ContinuousLinearMap.ext fun w ↦ (LinearMap.congr_fun hk w).symm
    have hgk : g z = k := by
      simp only [g, hcov, map_smul, smul_apply, smul_eq_mul, hτnorm z hz, mul_one]
    have hsq : (g z) ^ 2 = 1 := by
      have h1 := hτ'norm z hz
      simp only [hcov, map_smul, smul_apply, smul_eq_mul, hτnorm z hz] at h1
      rw [hgk]; nlinarith
    exact ⟨hgk ▸ hcov, hsq⟩
  have hgc : ContinuousOn g U := by
    intro z₀ hz₀
    let e := trivializationAt E (TangentSpace I) z₀
    have hz₀e : z₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) z₀
    let bE := Module.finBasis ℝ (E →L[ℝ] ℝ)
    let ev0 : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
      (ContinuousAlternatingMap.ofSubsingletonLIE
        (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let trivF := trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
      (fun z : M ↦ TangentSpace I z [⋀^Fin 1]→L[ℝ] ℝ) z₀
    have hcoeff (φ : RoughForm I M ℝ 1)
        (hφ : ContinuousOn (fun z ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) z (φ z)) U)
        (i : Fin (Module.finrank ℝ (E →L[ℝ] ℝ))) :
        ContinuousAt (fun z ↦ bE.repr (covectorAt φ z ∘L e.symmL ℝ z) i) z₀ := by
      have hsec_at : ContinuousAt (fun z ↦ (trivF ⟨z, φ z⟩).2) z₀ :=
        continuousAt_snd.comp
          ((trivF.continuousOn_toFun.continuousAt (trivF.open_source.mem_nhds
            (trivF.mem_source.mpr (mem_baseSet_trivializationAt _ _ z₀)))).comp
            (hφ.continuousAt (U.isOpen.mem_nhds hz₀)))
      refine (((bE.coord i).toContinuousLinearMap.comp ev0).continuous.continuousAt.comp
        hsec_at).congr ?_
      filter_upwards [e.open_baseSet.mem_nhds hz₀e] with z _
      refine congrArg (fun f : E →L[ℝ] ℝ ↦ bE.repr f i) ?_
      ext w
      simp only [ev0, trivF, ContinuousLinearMap.coe_comp, Function.comp_apply,
        FiberBundle.trivializationAt_continuousAlternatingMap_apply,
        ContinuousAlternatingMap.inCoordinates,
        Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Trivial M ℝ) z₀),
        Bundle.Trivial.continuousLinearMapAt_trivialization,
        ContinuousLinearMap.id_compContinuousAlternatingMap, covectorAt_apply]
      change (φ z) (⇑(e.symmL ℝ z) ∘ fun _ : Fin 1 ↦ w) = (φ z) ![e.symmL ℝ z w]
      congr 1; ext k; fin_cases k; rfl
    have hsum_ca : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → M → ℝ),
        (∀ i ∈ s, ContinuousAt (f i) z₀) → ContinuousAt (fun z ↦ ∑ i ∈ s, f i z) z₀ := by
      intro ι _ s f hf
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hsum : ContinuousAt
        (fun z ↦ ∑ i, ∑ j,
          bE.repr (covectorAt τ' z ∘L e.symmL ℝ z) i *
            bE.repr (covectorAt τ z ∘L e.symmL ℝ z) j *
            γ z (bE i ∘L e.continuousLinearMapAt ℝ z)
              (bE j ∘L e.continuousLinearMapAt ℝ z)) z₀ :=
      hsum_ca Finset.univ _ fun i _ ↦
        hsum_ca Finset.univ _ fun j _ ↦
          ((hcoeff τ' hτ'c i).mul (hcoeff τ hτs.continuousOn j)).mul
            ((contMDiffAt_tensor_basis hγs z₀ i j).of_le
              (WithTop.coe_le_coe.mpr bot_le)).continuousAt
    refine hsum.continuousWithinAt.congr_of_eventuallyEq ?_
      (tensor_pair_eq_sum_basis γ z₀ τ' τ hz₀e)
    filter_upwards [nhdsWithin_le_nhds
      ((U.isOpen.inter e.open_baseSet).mem_nhds ⟨hz₀, hz₀e⟩)] with z hz
    exact tensor_pair_eq_sum_basis γ z₀ τ' τ hz.2
  have hg_one : ∀ z ∈ U, g z = 1 := by
    let Spos : Set (U : Set M) := {z | 0 < g z.1}
    have hSopen : IsOpen Spos := isOpen_lt continuous_const hgc.domRestrict
    have hSclosed : IsClosed Spos := by
      have heq : Spos = {z : (U : Set M) | 0 ≤ (U : Set M).domRestrict g z} := by
        ext z; have hsq := (hprop z.1 z.2).2
        simp only [Spos, Set.domRestrict_apply, Set.mem_ofPred_eq]
        refine ⟨le_of_lt, fun hle ↦ ?_⟩
        rcases sq_eq_one_iff.mp hsq with h1 | hm1 <;> linarith
      rw [heq]; exact isClosed_le continuous_const hgc.domRestrict
    have hx₀_mem : (⟨x₀, hx₀U⟩ : (U : Set M)) ∈ Spos := by
      have hval : τ' x₀ ![u₀] = g x₀ * τ x₀ ![u₀] := by
        rw [← covectorAt_apply, (hprop x₀ hx₀U).1, smul_apply, covectorAt_apply, smul_eq_mul]
      rw [hval] at hτ'u₀; exact pos_of_mul_pos_left hτ'u₀ (le_of_lt hτu₀)
    have huniv : Spos = univ := by
      have : ConnectedSpace (U : Set M) := isConnected_iff_connectedSpace.mp hUconn
      exact IsClopen.eq_univ ⟨hSclosed, hSopen⟩ ⟨⟨x₀, hx₀U⟩, hx₀_mem⟩
    intro z hz
    have hzpos : 0 < g z := by
      have : (⟨z, hz⟩ : (U : Set M)) ∈ Spos := by rw [huniv]; trivial
      exact this
    rcases sq_eq_one_iff.mp (hprop z hz).2 with h1 | hm1 <;> linarith
  rw [← ofCovectorAt_covectorAt τ' y, ← ofCovectorAt_covectorAt τ y, (hprop y hy).1,
    hg_one y hy, one_smul]

/-- Pull back a contravariant `2`-tensor along the open inclusion `Subtype.val : U → M`. -/
def pullbackOpenCometric (U : TopologicalSpace.Opens M)
    (γ : ContravariantTwoTensor I M) : ContravariantTwoTensor I U := fun x ↦
  let e := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap
  mkBilinear (fun α β ↦ γ x.1 (α ∘L e) (β ∘L e))
    (fun α₁ α₂ β ↦ by
      have ha : (α₁ + α₂) ∘L e = α₁ ∘L e + α₂ ∘L e := by ext w; rfl
      rw [ha, map_add, add_apply])
    (fun c α β ↦ by
      have ha : (c • α) ∘L e = c • (α ∘L e) := by ext w; rfl
      rw [ha, map_smul, smul_apply, smul_eq_mul])
    (fun α β₁ β₂ ↦ by
      have hb : (β₁ + β₂) ∘L e = β₁ ∘L e + β₂ ∘L e := by ext w; rfl
      rw [hb, map_add])
    (fun c α β ↦ by
      have hb : (c • β) ∘L e = c • (β ∘L e) := by ext w; rfl
      rw [hb, map_smul, smul_eq_mul])

@[simp]
theorem pullbackOpenCometric_apply (U : TopologicalSpace.Opens M)
    (γ : ContravariantTwoTensor I M) (x : U) (α β : TangentSpace I x →L[ℝ] ℝ) :
    pullbackOpenCometric U γ x α β =
      γ x.1 (α ∘L (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap)
        (β ∘L (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap) := rfl

/-- **Theorem 3 (`thm_param_TTNC_Sigma_forward`, Eqs. 4.3–4.4 and `\label{thm:param_TTNC_Sigma}`
forward direction)**:
on an open submanifold `U : TopologicalSpace.Opens M` carrying a `C^{r+1}` Riemannian cometric `γ`
and a nowhere-vanishing `C^{r+1}` clock `1`-form `τ` with `γ(τ, τ) = 1` and `τ ∧ dτ = 0` on `U`,
defining `v := γ^♯(τ)` and `h := γ - v ⊗ v` (Eq. 4.4) equips `U` with a twistless-torsional
`GalileiManifold` structure `(U, τ, h)` (`1 ≤ n`, `1 ≤ r`) for which `v` is unit timelike and
`a_v = 0` defines a local `BargmannForm`. -/
theorem thm_param_TTNC_Sigma_forward [T2Space M] [IsManifold I ∞ M] {r : ℕ∞} {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (U : TopologicalSpace.Opens M)
    {γ : ContravariantTwoTensor I M}
    (hγs : IsContMDiffContravariantTwoTensor I (r + 1) γ)
    (hγr : IsRiemannianCometricOn γ U)
    {τ : RoughForm I M ℝ 1}
    (hτs : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) (r + 1)
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (τ y)) U)
    (_hτne : ∀ y ∈ U, τ y ≠ 0)
    (hτnorm : ∀ y ∈ U, γ y (covectorAt τ y) (covectorAt τ y) = 1)
    (hτtt : ∀ y ∈ U, (τ.wedge (mextDeriv τ)) y = 0) :
    let τU : RoughForm I U ℝ 1 := TauCeti.mpullback I I (Subtype.val : U → M) τ
    let γU : ContravariantTwoTensor I U := pullbackOpenCometric U γ
    let vU : ∀ x : U, TangentSpace I x := fun x ↦ sharpOfTensor γU x (covectorAt τU x)
    let hU : ContravariantTwoTensor I U := cometricSub γU (rankOneTensor vU)
    ∃ (GU : GalileiManifold I U (r + 1) n) (BU : BargmannForm GU),
      GU.clockForm = τU ∧ GU.spaceMetric = hU ∧
      GU.IsUnitTimelike vU ∧ GU.IsTwistlessTorsional ∧
      BU.rep univ vU = 0 := by
  classical
  intro τU γU vU hU
  have h2le : (2 : ℕ∞) ≤ r + 1 := by
    have h1 : (1 : ℕ∞) + 1 ≤ r + 1 := add_le_add_left hr 1
    simpa [one_add_one_eq_two] using h1
  have hγUr : IsRiemannianCometricOn γU univ := by
    refine ⟨fun x _ α β ↦ ?_, fun x _ α ↦ ?_, fun x _ α hα ↦ ?_⟩
    · simp only [γU, pullbackOpenCometric_apply]; exact hγr.1 x.1 x.2 _ _
    · simp only [γU, pullbackOpenCometric_apply]; exact hγr.2.1 x.1 x.2 _
    · simp only [γU, pullbackOpenCometric_apply] at hα
      have h1 := hγr.2.2 x.1 x.2 _ hα
      ext w
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply, zero_apply] using
        congrArg (fun f : TangentSpace I x.1 →L[ℝ] ℝ ↦
          f ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x) w)) h1
  have hτUnorm : ∀ x : U, γU x (covectorAt τU x) (covectorAt τU x) = 1 := by
    intro x
    have heq : covectorAt τU x ∘L
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap =
        covectorAt τ x.1 := by
      ext w; dsimp only [τU]
      rw [ContinuousLinearMap.comp_apply, covectorAt_apply, TauCeti.mpullback_apply,
        covectorAt_apply]
      congr 1; ext i; fin_cases i
      simp only [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
      change (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x)
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm w) = w
      exact ContinuousLinearEquiv.apply_symm_apply _ _
    have h1 : γU x (covectorAt τU x) (covectorAt τU x) =
        γ x.1 (covectorAt τ x.1) (covectorAt τ x.1) := by
      rw [← heq]; rfl
    exact h1.trans (hτnorm x.1 x.2)
  have hvU_unit : ∀ x : U, τU x ![vU x] = 1 := fun x ↦ by
    rw [← covectorAt_apply]
    exact (apply_sharpOfTensor γU x (covectorAt τU x) (covectorAt τU x)).trans (hτUnorm x)
  have hhU_symm : ∀ (x : U) (α β : TangentSpace I x →L[ℝ] ℝ), hU x α β = hU x β α :=
    fun x α β ↦ by
      simp only [hU, cometricSub_apply, rankOneTensor_apply]; rw [hγUr.1 x trivial α β, mul_comm]
  have hhU_τ : ∀ (x : U) (β : TangentSpace I x →L[ℝ] ℝ), hU x (covectorAt τU x) β = 0 :=
    fun x β ↦ by
      simp only [hU, cometricSub_apply, rankOneTensor_apply]
      change γU x (covectorAt τU x) β - (covectorAt τU x) (sharpOfTensor γU x (covectorAt τU x)) *
        β (sharpOfTensor γU x (covectorAt τU x)) = 0
      rw [apply_sharpOfTensor, apply_sharpOfTensor, hτUnorm x, hγUr.1 x trivial (covectorAt τU x) β]
      ring
  have hhU_quad : ∀ (x : U) (α : TangentSpace I x →L[ℝ] ℝ),
      hU x α α = γU x (α - α (vU x) • covectorAt τU x) (α - α (vU x) • covectorAt τU x) := by
    intro x α
    have hαγ : γU x α (covectorAt τU x) = α (vU x) :=
      (hγUr.1 x trivial α (covectorAt τU x)).trans
        (apply_sharpOfTensor γU x (covectorAt τU x) α).symm
    simp only [hU, cometricSub_apply, rankOneTensor_apply, map_sub, sub_apply, map_smul,
      smul_apply, smul_eq_mul, hαγ, hγUr.1 x trivial (covectorAt τU x) α, hτUnorm x]
    ring
  have hhU_nonneg : ∀ (x : U) (α : TangentSpace I x →L[ℝ] ℝ), 0 ≤ hU x α α := fun x α ↦ by
    rw [hhU_quad]; exact hγUr.2.1 x trivial _
  have hhU_null : ∀ (x : U) (α : TangentSpace I x →L[ℝ] ℝ),
      hU x α α = 0 → α ∈ Submodule.span ℝ {covectorAt τU x} := fun x α hα ↦ by
    rw [hhU_quad] at hα
    rw [sub_eq_zero.mp (hγUr.2.2 x trivial _ hα)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))
  have hhU_rank : ∀ x : U, Module.finrank ℝ (LinearMap.range (sharpOfTensorₗ hU x)) = n := by
    intro x
    have hker_eq : LinearMap.ker (sharpOfTensorₗ hU x) = Submodule.span ℝ {covectorAt τU x} := by
      apply le_antisymm
      · intro α hα; apply hhU_null x; rw [← apply_sharpOfTensor]
        change α (sharpOfTensorₗ hU x α) = 0; rw [LinearMap.mem_ker.mp hα, map_zero]
      · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
        exact sharpOfTensor_ext fun β ↦ by
          simp only [map_zero]; exact (apply_sharpOfTensor hU x _ β).trans (hhU_τ x _)
    have hτUne : covectorAt τU x ≠ 0 := fun h0 ↦ by
      have h1 := hvU_unit x; rw [← covectorAt_apply, h0, zero_apply] at h1; norm_num at h1
    have hsum := LinearMap.finrank_range_add_finrank_ker (sharpOfTensorₗ hU x)
    rw [hker_eq, finrank_span_singleton hτUne, finrank_cotangentSpace_eq x, hdim] at hsum; omega
  have hτUs : IsSmoothForm I (r + 1) τU := (isSmoothForm_def (r + 1) τU).mpr fun x ↦
    (hτs.contMDiffAt (U.isOpen.mem_nhds x.2)).mpullback_form
      (contMDiff_subtype_val.contMDiffAt (x := x)) le_top
  have hγUs : IsContMDiffContravariantTwoTensor I (r + 1) γU := by
    intro α β hα hβ x₀ _
    let sec : M → U := fun y ↦ if hy : y ∈ (U : Set M) then ⟨y, hy⟩ else x₀
    have hsec_at : ∀ y ∈ (U : Set M), ContMDiffAt I I ⊤ sec y := by
      intro y hy
      have hyeq : Subtype.val ∘ sec =ᶠ[𝓝 y] id := by
        filter_upwards [U.isOpen.mem_nhds hy] with z hz
        exact congrArg Subtype.val (dite_eq_left hz)
      have hcont : ContinuousAt sec y :=
        (U.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.continuousAt_iff).mpr
          (continuousAt_id.congr_of_eventuallyEq hyeq)
      rw [contMDiffAt_iff]
      have hsec_y : sec y = ⟨y, hy⟩ := dite_eq_left hy
      refine ⟨hcont, contDiffWithinAt_id.congr_of_eventuallyEq ?_ (by
        simp [hsec_y, TopologicalSpace.Opens.chartAt_eq])⟩
      have hmem1 : (extChartAt I y).symm ⁻¹' (U : Set M) ∈ 𝓝[range I] extChartAt I y y :=
        (continuousAt_extChartAt_symm y).continuousWithinAt.preimage_mem_nhdsWithin
          (by rw [extChartAt_to_inv]; exact U.isOpen.mem_nhds hy)
      filter_upwards [hmem1, extChartAt_target_mem_nhdsWithin y, self_mem_nhdsWithin] with
        z hzU hzT _
      have hsecz : sec ((extChartAt I y).symm z) = ⟨(extChartAt I y).symm z, hzU⟩ :=
        dite_eq_left hzU
      dsimp only [writtenInExtChartAt, Function.comp_apply]
      rw [hsec_y, hsecz]
      simp only [extChartAt, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.extend_coe_symm, TopologicalSpace.Opens.chartAt_eq, id_eq]
      exact (extChartAt I y).right_inv hzT
    have hsec_on : ContMDiffOn I I ⊤ sec (U : Set M) :=
      fun y hy ↦ (hsec_at y hy).contMDiffWithinAt
    have hmf_sec : ∀ (y : M) (hy : y ∈ (U : Set M)),
        mfderiv I I sec y =
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨y, hy⟩).symm.toContinuousLinearMap := by
      intro y hy
      have hyeq : Subtype.val ∘ sec =ᶠ[𝓝 y] id := by
        filter_upwards [U.isOpen.mem_nhds hy] with z hz
        exact congrArg Subtype.val (dite_eq_left hz)
      have hsec_y : sec y = ⟨y, hy⟩ := dite_eq_left hy
      have hy_val : (Subtype.val ∘ sec) y = y := congrArg Subtype.val hsec_y
      have hsub_md : MDifferentiableAt I I (Subtype.val : U → M) (sec y) := by
        rw [hsec_y]
        exact ((contMDiff_subtype_val (I := I) (U := U)).contMDiffAt
          (x := ⟨y, hy⟩)).mdifferentiableAt one_ne_zero
      have hcomp := mfderiv_comp y hsub_md ((hsec_at y hy).mdifferentiableAt (by simp))
      rw [hsec_y, hyeq.mfderiv_eq, mfderiv_id, TauCeti.Manifold.mfderiv_subtype_val] at hcomp
      generalize (Subtype.val ∘ sec) y = y' at hy_val hcomp
      subst y'; ext w
      exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨y, hy⟩).eq_symm_apply.mpr
        (DFunLike.congr_fun hcomp w).symm
    let liftForm (φ : RoughForm I U ℝ 1) : RoughForm I M ℝ 1 :=
      TauCeti.mpullbackWithin I I sec (U : Set M) φ
    have hlift_cov (φ : RoughForm I U ℝ 1) (y : U) :
        covectorAt (liftForm φ) y.1 =
          covectorAt φ y ∘L
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm.toContinuousLinearMap := by
      ext w; dsimp only [liftForm]
      rw [ContinuousLinearMap.comp_apply, covectorAt_apply, TauCeti.mpullbackWithin_apply,
        mfderivWithin_of_isOpen U.isOpen y.2, covectorAt_apply]
      have hsec_y : sec y.1 = y := dite_eq_left y.2
      have hgoal (z : U) (hz : z = y) (T : TangentSpace I y.1 →L[ℝ] TangentSpace I z)
          (hT : T = (hz ▸
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm.toContinuousLinearMap :
              TangentSpace I y.1 →L[ℝ] TangentSpace I z)) :
          (φ z) (fun i ↦ T (![w] i)) =
            (φ y) ![(TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm w] := by
        subst z; rw [hT]; congr 1; ext i; fin_cases i; rfl
      refine hgoal (sec y.1) hsec_y (mfderiv I I sec y.1) ?_
      rw [hmf_sec y.1 y.2]; generalize sec y.1 = z at hsec_y ⊢; subst z; rfl
    have hpair := contMDiffAt_pair_local_forms hγs U.isOpen x₀.2
      (hα.mpullbackWithin_form hsec_on le_top (mapsTo_univ _ _) U.isOpen.uniqueMDiffOn)
      (hβ.mpullbackWithin_form hsec_on le_top (mapsTo_univ _ _) U.isOpen.uniqueMDiffOn)
    have hpt (y : U) : γU y (covectorAt α y) (covectorAt β y) =
        γ y.1 (covectorAt (liftForm α) y.1) (covectorAt (liftForm β) y.1) := by
      rw [hlift_cov α y, hlift_cov β y]; rfl
    exact (hpair.comp x₀ contMDiff_subtype_val.contMDiffAt).contMDiffWithinAt.congr_of_eventuallyEq
      (Eventually.of_forall hpt) (hpt x₀)
  have hvUs : ContMDiff I I.tangent (r + 1) (fun x : U ↦ (vU x : TangentBundle I U)) :=
    contMDiffOn_univ.mp (contMDiffOn_sharpOfTensor isOpen_univ hγUs
      ((isSmoothForm_def (r + 1) τU).mp hτUs).contMDiffOn)
  have hhUs : IsContMDiffContravariantTwoTensor I (r + 1) hU :=
    isContMDiffOn_cometricSub hγUs (isContMDiffOn_rankOneTensor isOpen_univ hvUs.contMDiffOn)
  let GU : GalileiManifold I U (r + 1) n :=
    { dim_eq := hdim, one_le_dim := hn, two_le_reg := h2le,
      clockForm := τU, clockForm_smooth := hτUs,
      clockForm_ne_zero := fun x h0 ↦ by
        have h1 := hvU_unit x; rw [h0] at h1; norm_num at h1
      spaceMetric := hU, spaceMetric_smooth := hhUs, spaceMetric_symm := hhU_symm,
      spaceMetric_nonneg := hhU_nonneg, spaceMetric_clockForm := hhU_τ,
      spaceMetric_ker_eq_span_clockForm := hhU_null }
  have hGU_unit : GU.IsUnitTimelike vU := fun x _ ↦ hvU_unit x
  have hGU_tt : GU.IsTwistlessTorsional := by
    funext x
    have hτ1 : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (τ y)) x.1 :=
      (hτs.contMDiffAt (U.isOpen.mem_nhds x.2)).of_le (by exact_mod_cast le_add_left le_rfl)
    have hpull : TauCeti.mpullback I I (Subtype.val : U → M) (τ.wedge (mextDeriv τ)) x =
        (τU.wedge (mextDeriv τU)) x := by
      rw [TauCeti.mpullback_wedge]
      have hd := mpullback_mextDeriv_at (contMDiff_subtype_val.contMDiffAt (x := x)) hτ1
      rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply', RoughForm.wedge_def,
        RoughForm.wedgeWith_apply', hd]
    rw [← hpull]; ext w; rw [TauCeti.mpullback_apply, hτtt x.1 x.2]; rfl
  have hvUs_r : ContMDiff I I.tangent r (fun x : U ↦ (vU x : TangentBundle I U)) :=
    hvUs.of_le (by exact_mod_cast le_self_add)
  let BU : BargmannForm GU := zeroBargmannForm GU hr vU hGU_unit hvUs_r
  exact ⟨GU, BU, rfl, rfl, hGU_unit, hGU_tt, zeroBargmannForm_rep_self GU hr vU hGU_unit hvUs_r⟩

end ParametrizationTheorem3

end Papers.arxiv_2402_05105
