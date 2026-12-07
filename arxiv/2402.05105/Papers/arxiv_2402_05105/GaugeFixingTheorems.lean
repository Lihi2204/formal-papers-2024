module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian L. von Blanckenburg, Philip K.
   Schwartz, "On gauge transformations in twistless-torsional Newton--Cartan geometry",
   arXiv:2402.05105 (v3), https://arxiv.org/abs/2402.05105v3, DOI:
   https://doi.org/10.1088/1361-6382/ae1801. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05105.GaugeFixing

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Type I Gauge Fixing of `φ̂` to Zero and Section 3.2 Counterexamples (Sections 3–4.1)

This module formalizes the Section 3.2 coordinate analysis and counterexamples together with the
Type I Hamilton--Jacobi gauge-fixing theorem of Section 3.1 and Section 4.1 of von Blanckenburg
and Schwartz
(`arXiv:2402.05105v3`), under standard Lean axioms:

1. **Section 3.2 coordinate Lie derivative, repaired Eq. (3.10), and counterexamples**:
   evaluates `L_λ τ = (λ^a ∂_a f / f) τ` (Eq. 3.7) and `φ̂ ↦ φ̂ - λ^a ∂_a f / f` (Eq. 3.8) on
   `scaledModelGalileiManifold`, establishes the repaired spacelike vector field
   `λ^a = φ̂ δ^{ab} ∂_b ln f / ∑_c (∂_c ln f)^2` solving `λ^a ∂_a ln f = φ̂` (Eq. 3.9) on the
   non-stationary locus `∑_c (∂_c ln f)^2 ≠ 0`, and provides compiling Lean counterexamples
   (`counterexample_eq310_sqrt_denominator` and `counterexample_eq310_stationary_point`) to the
   unadjusted square-root denominator in Eq. (3.10) and to the `∂_a f(x₀) = 0` boundary case.
2. **Regularity restriction and smooth bump extensions**:
   `GalileiManifold.ofLe`, `BargmannForm.invariantVectorField`, `BargmannForm.invariantPotential`,
   `BargmannForm.ofLe`, `exists_bump_extension`, `exists_bump_extension_vectorField`, and
   `three_le_reg_arith`.
3. **Type I Hamilton--Jacobi reduction and Theorem 1 (`thm_Bargmann_gauge_v_0_typeI`,
   `thm_Bargmann_gauge_v_0_typeI_closed`,
   `BargmannForm.rep_eq_zero_iff_eq_invariantVectorFieldOn_and_potential_zero`)**:
   local existence of a Type I gauge-equivalent Bargmann form `𝐚` and unit timelike vector field
   `v` with `a_v = 0`, closure `dã_v = 0` in Type I, and the equivalence
   `a_v = 0 ↔ v = v̂ ∧ φ̂ = 0`.
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti
open scoped ContDiff Manifold Topology BigOperators

namespace Papers.arxiv_2402_05105

section Section32ModelAndCounterexamples

variable {n : ℕ}

private lemma dtCovector_apply (w : GalileiModelSpacetime n) : dtCovector n w = w.1 := rfl

private lemma spacelikeBasisVec_fst (a : Fin n) : (spacelikeBasisVec a).1 = 0 := rfl

private lemma scaledModel_clockForm (hn : 1 ≤ n) (f : GalileiModelSpacetime n → ℝ)
    (hf_cd : ContDiff ℝ ((⊤ : ℕ∞) + 1) f) (hf_ne : ∀ x, f x ≠ 0)
    (x : GalileiModelSpacetime n) :
    (scaledModelGalileiManifold hn f hf_cd hf_ne).clockForm x = f x • modelDtForm n x := rfl

private lemma scaledModel_spaceMetric (hn : 1 ≤ n) (f : GalileiModelSpacetime n → ℝ)
    (hf_cd : ContDiff ℝ ((⊤ : ℕ∞) + 1) f) (hf_ne : ∀ x, f x ≠ 0) :
    (scaledModelGalileiManifold hn f hf_cd hf_ne).spaceMetric = flatModelSpaceMetric n := rfl

private lemma scaledModelBargmannForm_rep (hn : 1 ≤ n) (f : GalileiModelSpacetime n → ℝ)
    (hf_cd : ContDiff ℝ ((⊤ : ℕ∞) + 1) f) (hf_ne : ∀ x, f x ≠ 0) (c₀ : ℝ)
    (U : Set (GalileiModelSpacetime n))
    (v : ∀ x : GalileiModelSpacetime n, TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x)
    (x : GalileiModelSpacetime n) :
    (scaledModelBargmannForm hn f hf_cd hf_ne c₀).rep U v x =
      c₀ • (scaledModelGalileiManifold hn f hf_cd hf_ne).clockForm x +
        (∑ a : Fin n, -((toModelVec (v x)).2.ofLp a) • modelDxForm a x) +
        ((1 / 2 : ℝ) * ∑ a : Fin n, ((toModelVec (v x)).2.ofLp a) ^ 2) •
          (scaledModelGalileiManifold hn f hf_cd hf_ne).clockForm x := rfl

/-- Smoothness of a coordinate spacelike vector field `λ = ∑_a λ^a ∂_a` on
`GalileiModelSpacetime n`. -/
theorem contMDiff_spacelike_lam (lamCoord : GalileiModelSpacetime n → Fin n → ℝ)
    (hlam_cd : ∀ a, ContDiff ℝ ((⊤ : ℕ∞) + 1) (lamCoord · a)) :
    let lam : ∀ y : GalileiModelSpacetime n, TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) y :=
      fun y ↦ ofModelVec y (0, WithLp.toLp 2 (lamCoord y))
    ContMDiff 𝓘(ℝ, GalileiModelSpacetime n) 𝓘(ℝ, GalileiModelSpacetime n).tangent ((⊤ : ℕ∞) + 1)
      (fun y ↦ (lam y : TangentBundle 𝓘(ℝ, GalileiModelSpacetime n)
        (GalileiModelSpacetime n))) := by
  intro lam
  have hvec : ContDiff ℝ ((⊤ : ℕ∞) + 1)
      (fun y : GalileiModelSpacetime n ↦ toModelVec (lam y)) :=
    contDiff_const.prodMk
      ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
        (contDiff_pi.mpr hlam_cd))
  exact contMDiffOn_univ.mp
    ((contMDiffOn_vectorSpace_iff_contDiffOn (V := lam)).mpr hvec.contDiffOn)

private lemma wedge_one_two_model_apply
    (α : RoughForm 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n) ℝ 1)
    (β : RoughForm 𝓘(ℝ, GalileiModelSpacetime n) (GalileiModelSpacetime n) ℝ 2)
    (x : GalileiModelSpacetime n) (v : Fin 3 → TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x) :
    (α.wedge β x) v = α x ![v 0] * β x ![v 1, v 2] -
      α x ![v 1] * β x ![v 0, v 2] + α x ![v 2] * β x ![v 0, v 1] := by
  rw [RoughForm.wedge_apply]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h1 : ∀ g : Fin 1 → TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x, g = ![g 0] :=
    fun g ↦ by ext i; fin_cases i; rfl
  have h2 : ∀ g : Fin 2 → TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) x, g = ![g 0, g 1] :=
    fun g ↦ by ext i; fin_cases i <;> rfl
  have hswap : ∀ u w, β x ![w, u] = -β x ![u, w] := fun u w ↦ by
    simpa using (β x).map_swap ![u, w] (i := 0) (j := 1) Fin.zero_ne_one
  have hs1 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
  have hs2 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := by decide
  have hs3 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := by decide
  have hca0 : Fin.castAdd 2 (0 : Fin 1) = (0 : Fin 3) := rfl
  have hna0 : Fin.natAdd 1 (0 : Fin 2) = (1 : Fin 3) := rfl
  have hna1 : Fin.natAdd 1 (1 : Fin 2) = (2 : Fin 3) := rfl
  simp only [Equiv.Perm.sign_one, Equiv.Perm.sign_mul, hs1, hs2, hs3, one_smul, smul_eq_mul]
  rw [h1 (fun i ↦ v _), h2 (fun i ↦ v _), h1 (fun i ↦ v _), h2 (fun i ↦ v _),
    h1 (fun i ↦ v _), h2 (fun i ↦ v _), h1 (fun i ↦ v _), h2 (fun i ↦ v _),
    h1 (fun i ↦ v _), h2 (fun i ↦ v _), h1 (fun i ↦ v _), h2 (fun i ↦ v _)]
  simp only [hca0, hna0, hna1, Equiv.Perm.coe_one, Equiv.Perm.coe_mul, Equiv.swap_apply_def,
    Function.comp_apply, id_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_ne_one,
    one_ne_zero]
  have hfac : ((↑(Nat.factorial 1) * ↑(Nat.factorial 2) : ℝ))⁻¹ = (2 : ℝ)⁻¹ := by
    norm_num [Nat.factorial]
  rw [hfac, hswap (v 1) (v 2), hswap (v 0) (v 2), hswap (v 0) (v 1)]
  simp only [Units.smul_def, Units.val_neg, Units.val_one, Units.val_mul]
  ring

private lemma scaledModel_mextDeriv_apply (hn : 1 ≤ n) (f : GalileiModelSpacetime n → ℝ)
    (hf_cd : ContDiff ℝ ((⊤ : ℕ∞) + 1) f) (hf_ne : ∀ x, f x ≠ 0)
    (x u w : GalileiModelSpacetime n) :
    mextDeriv (scaledModelGalileiManifold hn f hf_cd hf_ne).clockForm x
        ![ofModelVec x u, ofModelVec x w] =
      fderiv ℝ f x u * dtCovector n w - fderiv ℝ f x w * dtCovector n u := by
  let dt1 : GalileiModelSpacetime n [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := GalileiModelSpacetime n)
      (F := ℝ) (0 : Fin 1) (dtCovector n)
  let clockFormR : GalileiModelSpacetime n → GalileiModelSpacetime n [⋀^Fin 1]→L[ℝ] ℝ :=
    fun y ↦ f y • dt1
  have hω : (scaledModelGalileiManifold hn f hf_cd hf_ne).clockForm = clockFormR := by
    ext y v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, scaledModel_clockForm]
    change (f y • modelDtForm n y) ![v 0] = f y * dtCovector n (toModelVec (v 0))
    simp
  have hclock_cd : ContDiff ℝ ((⊤ : ℕ∞) + 1) clockFormR :=
    hf_cd.smul contDiff_const
  rw [hω, mextDeriv_eq_extDeriv clockFormR x]
  change (extDeriv clockFormR x) ![u, w] = _
  rw [extDeriv_apply_pair_of_differentiableAt
    (hclock_cd.differentiable (by decide : ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) ≠ 0) x) u w]
  have hf : ∀ v : GalileiModelSpacetime n,
      fderiv ℝ (fun y ↦ clockFormR y (fun _ ↦ v)) x = dtCovector n v • fderiv ℝ f x :=
    fun v ↦ by
      have heq : (fun y ↦ clockFormR y (fun _ ↦ v)) = fun y ↦ f y * dtCovector n v := by
        ext y; dsimp [clockFormR, dt1]; change (f y • dtCovector n) v = _; simp
      rw [heq, fderiv_mul_const
        (hf_cd.differentiable (by decide : ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) ≠ 0) x)]
  rw [hf w, hf u]; simp [mul_comm]

/-- Every scaled model Galilei manifold `(ℝ × ℝ^n, f(t, x) dt, δ^{ab} ∂_a ⊗ ∂_b)` satisfies the
twistless torsion condition `τ ∧ dτ = 0`. -/
theorem scaledModelGalileiManifold_isTwistlessTorsional (hn : 1 ≤ n)
    (f : GalileiModelSpacetime n → ℝ) (hf_cd : ContDiff ℝ ((⊤ : ℕ∞) + 1) f)
    (hf_ne : ∀ x, f x ≠ 0) :
    (scaledModelGalileiManifold hn f hf_cd hf_ne).IsTwistlessTorsional := by
  ext x v; rw [wedge_one_two_model_apply]; change _ = (0 : ℝ)
  have h0 : v 0 = ofModelVec x (toModelVec (v 0)) := rfl
  have h1 : v 1 = ofModelVec x (toModelVec (v 1)) := rfl
  have h2 : v 2 = ofModelVec x (toModelVec (v 2)) := rfl
  rw [h0, h1, h2, scaledModel_mextDeriv_apply, scaledModel_mextDeriv_apply,
    scaledModel_mextDeriv_apply]
  have hclock (w : GalileiModelSpacetime n) :
      (scaledModelGalileiManifold hn f hf_cd hf_ne).clockForm x ![ofModelVec x w] =
        f x * dtCovector n w := by
    rw [scaledModel_clockForm]; simp
  rw [hclock, hclock, hclock]
  ring

/-- **Coordinate Lie derivative along a spacelike vector field** (Eq. 3.7):
on `scaledModelGalileiManifold` with clock form `τ = f(t, x) dt` and a smooth spacelike vector
field `λ = ∑_a λ^a ∂_a`, `L_λ τ = (∑_a λ^a ∂_a f / f) • τ`. -/
theorem scaledModel_mlieDerivForm_spacelike (hn : 1 ≤ n)
    (f : GalileiModelSpacetime n → ℝ) (hf_cd : ContDiff ℝ ((⊤ : ℕ∞) + 1) f)
    (hf_ne : ∀ x, f x ≠ 0) (lamCoord : GalileiModelSpacetime n → Fin n → ℝ)
    (hlam_cd : ∀ a, ContDiff ℝ ((⊤ : ℕ∞) + 1) (lamCoord · a)) (x : GalileiModelSpacetime n) :
    let G := scaledModelGalileiManifold hn f hf_cd hf_ne
    let lam : ∀ y : GalileiModelSpacetime n, TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) y :=
      fun y ↦ ofModelVec y (0, WithLp.toLp 2 (lamCoord y))
    mlieDerivForm lam G.clockForm x =
      ((∑ a : Fin n, lamCoord x a * fderiv ℝ f x (0, EuclideanSpace.single a (1 : ℝ))) / f x) •
        G.clockForm x := by
  intro G lam
  have hτ1 : IsSmoothForm 𝓘(ℝ, GalileiModelSpacetime n) 1 G.clockForm :=
    G.clockForm_smooth.of_le
      (by exact_mod_cast le_trans (by norm_num : (1 : ℕ∞) ≤ 2) G.two_le_reg)
  have hlam_s := contMDiff_spacelike_lam lamCoord hlam_cd
  have hcartan := mlieDerivForm_eq_interior_mextDeriv_add
    (((isSmoothForm_def 1 _).mp hτ1).mdifferentiable one_ne_zero)
    (hlam_s.mdifferentiable (by decide : ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) ≠ 0))
  have hι0 : G.clockForm.interior lam = 0 := by
    ext y w
    have hw : ![lam y] = Matrix.vecCons (lam y) w := by ext i; fin_cases i; rfl
    rw [RoughForm.interior_apply, ← hw]
    dsimp only [G, lam]
    rw [scaledModel_clockForm]
    simp [dtCovector_apply]
  rw [hcartan, hι0, mextDeriv_zero, add_zero]
  ext u
  have hu : u = ![u 0] := by ext i; fin_cases i; rfl
  rw [hu, RoughForm.interior_apply]
  have hvec2 : Matrix.vecCons (lam x) ![u 0] = ![lam x, u 0] := by
    ext i; fin_cases i <;> rfl
  rw [hvec2]
  change mextDeriv G.clockForm x ![ofModelVec x (toModelVec (lam x)),
    ofModelVec x (toModelVec (u 0))] = _
  rw [scaledModel_mextDeriv_apply]
  have hdt_lam : dtCovector n (toModelVec (lam x)) = 0 := by simp [lam, dtCovector_apply]
  have hlam_decomp : toModelVec (lam x) =
      ∑ a : Fin n, lamCoord x a • ((0 : ℝ), EuclideanSpace.single a (1 : ℝ)) := by
    ext i
    · simp [lam, Prod.fst_sum]
    · simp [lam, Prod.snd_sum, EuclideanSpace.single, Pi.single_apply]
  have hdf_lam : fderiv ℝ f x (toModelVec (lam x)) =
      ∑ a : Fin n, lamCoord x a * fderiv ℝ f x (0, EuclideanSpace.single a (1 : ℝ)) := by
    rw [hlam_decomp, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hclock_u : G.clockForm x ![u 0] = f x * dtCovector n (toModelVec (u 0)) := by
    dsimp only [G]; rw [scaledModel_clockForm]; simp
  simp only [hdt_lam, mul_zero, sub_zero, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, hclock_u, hdf_lam]
  field_simp [hf_ne x]

/-- **Coordinate Type II potential shift** (Eq. 3.8):
under `ζ = λ = ∑_a λ^a ∂_a` on `scaledModelGalileiManifold`,
`φ̂ ↦ φ̂ - ∑_a λ^a ∂_a f / f`. -/
theorem scaledModel_invariantPotentialOn_spacelike_typeII (hn : 1 ≤ n)
    (f : GalileiModelSpacetime n → ℝ) (hf_cd : ContDiff ℝ ((⊤ : ℕ∞) + 1) f)
    (hf_ne : ∀ x, f x ≠ 0) (B : BargmannForm (scaledModelGalileiManifold hn f hf_cd hf_ne))
    (lamCoord : GalileiModelSpacetime n → Fin n → ℝ)
    (hlam_cd : ∀ a, ContDiff ℝ ((⊤ : ℕ∞) + 1) (lamCoord · a))
    (U : Set (GalileiModelSpacetime n))
    (v : ∀ y : GalileiModelSpacetime n, TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) y)
    (hv : (scaledModelGalileiManifold hn f hf_cd hf_ne).IsUnitTimelikeOn v U)
    {x : GalileiModelSpacetime n} (hx : x ∈ U) :
    let lam : ∀ y : GalileiModelSpacetime n, TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) y :=
      fun y ↦ ofModelVec y (0, WithLp.toLp 2 (lamCoord y))
    have hlam : ContMDiff 𝓘(ℝ, GalileiModelSpacetime n)
        𝓘(ℝ, GalileiModelSpacetime n).tangent ((⊤ : ℕ∞) + 1)
        (fun y ↦ (lam y : TangentBundle 𝓘(ℝ, GalileiModelSpacetime n)
          (GalileiModelSpacetime n))) :=
      contMDiff_spacelike_lam lamCoord hlam_cd
    (B.typeIIGauge lam hlam).invariantPotentialOn U v x =
      B.invariantPotentialOn U v x -
        (∑ a : Fin n, lamCoord x a * fderiv ℝ f x (0, EuclideanSpace.single a (1 : ℝ))) /
          f x := by
  intro lam hlam
  let G := scaledModelGalileiManifold hn f hf_cd hf_ne
  rw [B.invariantPotentialOn_typeIIGauge lam hlam U v x]
  have hL := scaledModel_mlieDerivForm_spacelike hn f hf_cd hf_ne lamCoord hlam_cd x
  dsimp only at hL
  set c := (∑ a : Fin n, lamCoord x a * fderiv ℝ f x (0, EuclideanSpace.single a (1 : ℝ))) / f x
  have hLv : mlieDerivForm lam G.clockForm x ![B.invariantVectorFieldOn U v x] = c := by
    rw [hL]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hvhat := B.isUnitTimelikeOn_invariantVectorFieldOn hv x hx
    change c * G.clockForm x ![B.invariantVectorFieldOn U v x] = c
    rw [hvhat, mul_one]
  have hLcov : covectorAt (mlieDerivForm lam G.clockForm) x = c • covectorAt G.clockForm x := by
    ext w
    rw [covectorAt_apply, hL, ContinuousAlternatingMap.smul_apply, smul_eq_mul, smul_apply,
      covectorAt_apply, smul_eq_mul]
  have hmet : G.spaceMetric x (covectorAt (mlieDerivForm lam G.clockForm) x)
      (covectorAt (mlieDerivForm lam G.clockForm) x) = 0 := by
    rw [hLcov]
    simp [G.spaceMetric_clockForm]
  rw [hLv, hmet]
  ring

/-- **Repaired Eq. (3.10) spacelike vector field solving `λ^a ∂_a ln f = φ̂` (Eq. 3.9)**:
on the non-stationary locus `∑_c (∂_c ln f)^2 ≠ 0`, setting
`λ^a = φ̂ δ^{ab} ∂_b ln f / ∑_c (∂_c ln f)^2` (with squared Euclidean norm in the denominator
rather than the square root printed in Eq. 3.10) cancels `φ̂` identically. -/
theorem repaired_eq310_solves_eq39 {n : ℕ} (phiHat : ℝ) (dlogf : Fin n → ℝ)
    (hne : (∑ c : Fin n, (dlogf c) ^ 2) ≠ 0) :
    let lam : Fin n → ℝ := fun a ↦ phiHat * dlogf a / (∑ c : Fin n, (dlogf c) ^ 2)
    ∑ a : Fin n, lam a * dlogf a = phiHat := by
  intro lam
  dsimp only [lam]
  have hsum : ∑ a : Fin n, (phiHat * dlogf a / ∑ c : Fin n, (dlogf c) ^ 2) * dlogf a =
      phiHat * (∑ a : Fin n, (dlogf a) ^ 2) / (∑ c : Fin n, (dlogf c) ^ 2) := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hsum, mul_div_cancel_right₀ _ hne]

private lemma scaledModelBargmannForm_potential_at_zero
    (f : GalileiModelSpacetime 1 → ℝ) (hf_cd : ContDiff ℝ ((⊤ : ℕ∞) + 1) f)
    (hf_ne : ∀ x, f x ≠ 0) (hf0 : f 0 = 1) :
    (scaledModelBargmannForm (le_rfl : 1 ≤ 1) f hf_cd hf_ne 1).invariantPotentialOn univ
      (fun x ↦ ofModelVec x ((f x)⁻¹, 0)) 0 = 1 := by
  let G := scaledModelGalileiManifold (le_rfl : 1 ≤ 1) f hf_cd hf_ne
  let B := scaledModelBargmannForm (le_rfl : 1 ≤ 1) f hf_cd hf_ne 1
  let v₀ : ∀ x : GalileiModelSpacetime 1, TangentSpace 𝓘(ℝ, GalileiModelSpacetime 1) x :=
    fun x ↦ ofModelVec x ((f x)⁻¹, 0)
  have hclock0 : G.clockForm 0 ![v₀ 0] = 1 := by
    dsimp only [G]; rw [scaledModel_clockForm]; simp [v₀, dtCovector_apply, hf0]
  have hclock_sp : G.clockForm 0 ![ofModelVec 0 (spacelikeBasisVec 0)] = 0 := by
    dsimp only [G]; rw [scaledModel_clockForm]; simp [dtCovector_apply, spacelikeBasisVec_fst]
  have h1 : B.rep univ v₀ 0 ![v₀ 0] = 1 := by
    dsimp only [B]; rw [scaledModelBargmannForm_rep]; simp [G, hclock0, v₀]
  have hsp : B.rep univ v₀ 0 ![ofModelVec 0 (spacelikeBasisVec 0)] = 0 := by
    dsimp only [B]; rw [scaledModelBargmannForm_rep]; simp [G, hclock_sp, v₀]
  have h2 : G.spaceMetric 0 (covectorAt (B.rep univ v₀) 0)
      (covectorAt (B.rep univ v₀) 0) = 0 := by
    dsimp only [G]; rw [scaledModel_spaceMetric, flatModelSpaceMetric_apply]; simp [hsp]
  rw [BargmannForm.invariantPotentialOn_def, h1, h2]
  norm_num

/-- **Counterexample 1 to Section 3.2 Eq. (3.10) (missing square in denominator)**:
on the genuine twistless-torsional Galilei manifold `scaledModelGalileiManifold` (`n = 1`) with
`τ = exp(2 x¹) dt` (`f(t, x¹) = exp(2 x¹)`) and Bargmann form `scaledModelBargmannForm` (`c₀ = 1`,
so `φ̂ = 1` along `v₀ = exp(-2 x¹) ∂_t`), `∂_1 ln f = 2`, so the unadjusted Eq. (3.10) formula
`λ_paper^1 = φ̂ (∂_1 ln f) / √((∂_1 ln f)^2) = 1` gives `λ_paper^a ∂_a ln f = 2 ≠ 1 = φ̂`. -/
theorem counterexample_eq310_sqrt_denominator :
    let hn : 1 ≤ 1 := le_rfl
    let f : GalileiModelSpacetime 1 → ℝ := fun x ↦ Real.exp (2 * x.2.ofLp 0)
    have hf_cd : ContDiff ℝ ((⊤ : ℕ∞) + 1) f :=
      Real.contDiff_exp.comp (contDiff_const.mul
        (((EuclideanSpace.proj (0 : Fin 1)).contDiff
          (n := ((⊤ : ℕ∞) + 1)) (𝕜 := ℝ)).comp contDiff_snd))
    have hf_ne : ∀ x, f x ≠ 0 := fun _ ↦ Real.exp_ne_zero _
    let G := scaledModelGalileiManifold hn f hf_cd hf_ne
    let B := scaledModelBargmannForm hn f hf_cd hf_ne 1
    let v₀ : ∀ x : GalileiModelSpacetime 1, TangentSpace 𝓘(ℝ, GalileiModelSpacetime 1) x :=
      fun x ↦ ofModelVec x ((f x)⁻¹, 0)
    let dlogf : Fin 1 → ℝ := fun a ↦ fderiv ℝ f 0 (0, EuclideanSpace.single a (1 : ℝ)) / f 0
    let lamPaper : Fin 1 → ℝ :=
      fun a ↦
        B.invariantPotentialOn univ v₀ 0 * dlogf a / Real.sqrt (∑ c : Fin 1, (dlogf c) ^ 2)
    G.IsTwistlessTorsional ∧
      ∑ a : Fin 1, lamPaper a * dlogf a ≠ B.invariantPotentialOn univ v₀ 0 := by
  intro hn f hf_cd hf_ne G B v₀ dlogf lamPaper
  let e₁ : GalileiModelSpacetime 1 := ((0 : ℝ), EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hderiv0 : fderiv ℝ f 0 e₁ = 2 := by
    have hline : HasDerivAt (fun s : ℝ ↦ f (s • e₁)) 2 0 := by
      have heq : (fun s : ℝ ↦ f (s • e₁)) = fun s : ℝ ↦ Real.exp (2 * s) := by
        ext s; simp [f, e₁, EuclideanSpace.single]
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).exp
    have hf : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • e₁) := by
      rw [zero_smul]
      exact (hf_cd.differentiable (by decide : ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) ≠ 0) 0).hasFDerivAt
    have hcomp := hf.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const e₁)
    simp only [id_eq, one_smul] at hcomp
    exact hcomp.unique hline
  have hf0 : f 0 = 1 := by simp [f]
  have hdlogf0 : dlogf 0 = 2 := by simp [dlogf, e₁, hderiv0, hf0]
  have hphi0 : B.invariantPotentialOn univ v₀ 0 = 1 :=
    scaledModelBargmannForm_potential_at_zero f hf_cd hf_ne hf0
  refine ⟨scaledModelGalileiManifold_isTwistlessTorsional hn f hf_cd hf_ne, ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, lamPaper,
    hdlogf0, hphi0, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- **Counterexample 2 to Section 3.2 Eq. (3.10) (spatial stationary point `∂_a f(x₀) = 0`)**:
on `scaledModelGalileiManifold` (`n = 1`) with `f(t, x¹) = exp((x¹)^2)` and `c₀ = 1`, `f` is not
locally spatially constant in any neighborhood of `0`, yet `∂_1 f(0) = 0`, so every smooth
spacelike vector field `λ` leaves `φ̂(0) = 1 ≠ 0` unchanged under a Type II gauge
transformation. -/
theorem counterexample_eq310_stationary_point :
    let hn : 1 ≤ 1 := le_rfl
    let f : GalileiModelSpacetime 1 → ℝ := fun x ↦ Real.exp ((x.2.ofLp 0) ^ 2)
    have hf_cd : ContDiff ℝ ((⊤ : ℕ∞) + 1) f :=
      Real.contDiff_exp.comp ((((EuclideanSpace.proj (0 : Fin 1)).contDiff
        (n := ((⊤ : ℕ∞) + 1)) (𝕜 := ℝ)).comp contDiff_snd).pow 2)
    have hf_ne : ∀ x, f x ≠ 0 := fun _ ↦ Real.exp_ne_zero _
    let G := scaledModelGalileiManifold hn f hf_cd hf_ne
    let B := scaledModelBargmannForm hn f hf_cd hf_ne 1
    let v₀ : ∀ x : GalileiModelSpacetime 1, TangentSpace 𝓘(ℝ, GalileiModelSpacetime 1) x :=
      fun x ↦ ofModelVec x ((f x)⁻¹, 0)
    G.IsTwistlessTorsional ∧
      (∀ U ∈ 𝓝 (0 : GalileiModelSpacetime 1),
        ∃ y ∈ U, fderiv ℝ f y (0, EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ≠ 0) ∧
      fderiv ℝ f 0 (0, EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 0 ∧
      ∀ (lam : ∀ y : GalileiModelSpacetime 1, TangentSpace 𝓘(ℝ, GalileiModelSpacetime 1) y),
        G.IsSpacelike lam →
        ∀ (hlam_cd : ContMDiff 𝓘(ℝ, GalileiModelSpacetime 1)
          𝓘(ℝ, GalileiModelSpacetime 1).tangent ((⊤ : ℕ∞) + 1)
          (fun y ↦ (lam y : TangentBundle 𝓘(ℝ, GalileiModelSpacetime 1)
            (GalileiModelSpacetime 1)))),
        (B.typeIIGauge lam hlam_cd).invariantPotentialOn univ v₀ 0 ≠ 0 := by
  intro hn f hf_cd hf_ne G B v₀
  let e₁ : GalileiModelSpacetime 1 := ((0 : ℝ), EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hderiv : ∀ y : GalileiModelSpacetime 1,
      fderiv ℝ f y e₁ = 2 * y.2.ofLp 0 * f y := fun y ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ f (y + s • e₁)) (2 * y.2.ofLp 0 * f y) 0 := by
      have heq : (fun s : ℝ ↦ f (y + s • e₁)) =
          fun s : ℝ ↦ Real.exp ((y.2.ofLp 0 + s) ^ 2) := by
        ext s; simp [f, e₁, EuclideanSpace.single]
      rw [heq]
      have hlin : HasDerivAt (fun s : ℝ ↦ y.2.ofLp 0 + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (y.2.ofLp 0)
      have hsq : HasDerivAt (fun s : ℝ ↦ (y.2.ofLp 0 + s) ^ 2) (2 * y.2.ofLp 0) 0 := by
        convert hlin.pow 2 using 1; ring
      convert hsq.exp using 1
      simp [f]; ring
    have hf : HasFDerivAt f (fderiv ℝ f y) y :=
      (hf_cd.differentiable (by decide : ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) ≠ 0) y).hasFDerivAt
    have hg : HasDerivAt (fun s : ℝ ↦ y + s • e₁) e₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₁).const_add y
    have hcomp : HasDerivAt (fun s : ℝ ↦ f (y + s • e₁)) (fderiv ℝ f y e₁) 0 :=
      hf.comp_hasDerivAt_of_eq 0 hg (by simp)
    exact hcomp.unique hline
  have hderiv0 : fderiv ℝ f 0 e₁ = 0 := by simp [hderiv]
  have hf0 : f 0 = 1 := by simp [f]
  have hphi0 : B.invariantPotentialOn univ v₀ 0 = 1 :=
    scaledModelBargmannForm_potential_at_zero f hf_cd hf_ne hf0
  refine ⟨scaledModelGalileiManifold_isTwistlessTorsional hn f hf_cd hf_ne, ?_, hderiv0, ?_⟩
  · intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hU
    let y : GalileiModelSpacetime 1 := (0, EuclideanSpace.single (0 : Fin 1) (ε / 2))
    have hyU : y ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
      have h1 : ‖(y.1 : ℝ)‖ = 0 := by simp [y]
      have h2 : ‖y.2‖ = ε / 2 := by
        rw [EuclideanSpace.norm_eq]
        simp [y, EuclideanSpace.single, Real.sqrt_sq (le_of_lt (half_pos hε))]
      rw [h1, h2, max_eq_right (le_of_lt (half_pos hε))]
      exact half_lt_self hε
    refine ⟨y, hyU, ?_⟩
    change fderiv ℝ f y e₁ ≠ 0
    rw [hderiv y, show y.2.ofLp 0 = ε / 2 by simp [y, EuclideanSpace.single]]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt (half_pos hε))) (hf_ne y)
  · intro lam hlam_sp hlam_cd
    let lamCoord : GalileiModelSpacetime 1 → Fin 1 → ℝ :=
      fun y a ↦ (toModelVec (lam y)).2.ofLp a
    have hlam_eq : (fun y : GalileiModelSpacetime 1 ↦
        ofModelVec y (0, WithLp.toLp 2 (lamCoord y))) = lam := by
      funext y
      rw [← ofModelVec_toModelVec (lam y)]
      congr 1; ext i
      · have h0 : G.clockForm y ![lam y] = 0 := hlam_sp y trivial
        dsimp only [G] at h0; rw [scaledModel_clockForm] at h0
        simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, modelDtForm_apply,
          Matrix.cons_val_zero, dtCovector_apply] at h0
        exact ((mul_eq_zero.mp h0).resolve_left (hf_ne y)).symm
      · rfl
    have hlam_coord_cd : ∀ a : Fin 1, ContDiff ℝ ((⊤ : ℕ∞) + 1) (lamCoord · a) := fun a ↦ by
      have hcd : ContDiff ℝ ((⊤ : ℕ∞) + 1) (fun y ↦ toModelVec (lam y)) :=
        (contMDiffOn_vectorSpace_iff_contDiffOn
          (V := fun y : GalileiModelSpacetime 1 ↦
            (lam y : TangentSpace 𝓘(ℝ, _) y))).mp hlam_cd.contMDiffOn |> contDiffOn_univ.mp
      exact (((EuclideanSpace.proj a).contDiff (n := ((⊤ : ℕ∞) + 1)) (𝕜 := ℝ)).comp
        contDiff_snd).comp hcd
    have hshift := scaledModel_invariantPotentialOn_spacelike_typeII hn f hf_cd hf_ne B lamCoord
      hlam_coord_cd univ v₀ (fun y _ ↦ by
        rw [scaledModel_clockForm]
        simp [v₀, dtCovector_apply, mul_inv_cancel₀ (hf_ne y)]) (mem_univ 0)
    dsimp only at hshift
    have hlam'_cd := contMDiff_spacelike_lam lamCoord hlam_coord_cd
    have hcongr : (B.typeIIGauge lam hlam_cd).invariantPotentialOn univ v₀ 0 =
        (B.typeIIGauge (fun y ↦ ofModelVec y (0, WithLp.toLp 2 (lamCoord y)))
          hlam'_cd).invariantPotentialOn univ v₀ 0 := by
      rw [BargmannForm.invariantPotentialOn_def, BargmannForm.invariantPotentialOn_def,
        BargmannForm.typeIIGauge_rep, BargmannForm.typeIIGauge_rep, hlam_eq]
    rw [hcongr, hshift, hphi0]
    simp [e₁] at hderiv0
    simp [hderiv0]

end Section32ModelAndCounterexamples

section RegularityRestrictionAndBump

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] [T2Space M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] [T2Space M] [IsManifold I ∞ M] in
private lemma covectorAt_congr_at {α β : RoughForm I M ℝ 1} {x : M} (h : α x = β x) :
    covectorAt α x = covectorAt β x := by
  ext u
  rw [covectorAt_apply, covectorAt_apply, h]

/-- Restrict the field regularity of a `GalileiManifold` from `r` to `r' ≤ r` (`2 ≤ r'`). -/
def GalileiManifold.ofLe {r r' : ℕ∞} {n : ℕ}
    (G : GalileiManifold I M r n) (hr2 : 2 ≤ r') (hrr' : r' ≤ r) :
    GalileiManifold I M r' n where
  dim_eq := G.dim_eq
  one_le_dim := G.one_le_dim
  two_le_reg := hr2
  clockForm := G.clockForm
  clockForm_smooth := G.clockForm_smooth.of_le (WithTop.coe_le_coe.mpr hrr')
  clockForm_ne_zero := G.clockForm_ne_zero
  spaceMetric := G.spaceMetric
  spaceMetric_smooth := IsContMDiffContravariantTwoTensor.of_le hrr' G.spaceMetric_smooth
  spaceMetric_symm := G.spaceMetric_symm
  spaceMetric_nonneg := G.spaceMetric_nonneg
  spaceMetric_clockForm := G.spaceMetric_clockForm
  spaceMetric_ker_eq_span_clockForm := G.spaceMetric_ker_eq_span_clockForm

@[simp]
theorem GalileiManifold.ofLe_clockForm {r r' : ℕ∞} {n : ℕ}
    (G : GalileiManifold I M r n) (hr2 : 2 ≤ r') (hrr' : r' ≤ r) :
    (G.ofLe hr2 hrr').clockForm = G.clockForm := by
  rfl

@[simp]
theorem GalileiManifold.ofLe_spaceMetric {r r' : ℕ∞} {n : ℕ}
    (G : GalileiManifold I M r n) (hr2 : 2 ≤ r') (hrr' : r' ≤ r) :
    (G.ofLe hr2 hrr').spaceMetric = G.spaceMetric := by
  rfl

@[simp]
theorem GalileiManifold.ofLe_sharp {r r' : ℕ∞} {n : ℕ}
    (G : GalileiManifold I M r n) (hr2 : 2 ≤ r') (hrr' : r' ≤ r)
    (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    (G.ofLe hr2 hrr').sharp x α = G.sharp x α :=
  sharpOfTensor_ext fun β ↦ by
    rw [GalileiManifold.apply_sharp, GalileiManifold.apply_sharp, ofLe_spaceMetric]

@[simp]
theorem GalileiManifold.isUnitTimelikeOn_ofLe {r r' : ℕ∞} {n : ℕ}
    (G : GalileiManifold I M r n) (hr2 : 2 ≤ r') (hrr' : r' ≤ r)
    (v : ∀ x : M, TangentSpace I x) (U : Set M) :
    (G.ofLe hr2 hrr').IsUnitTimelikeOn v U ↔ G.IsUnitTimelikeOn v U := by
  dsimp only [ofLe]
  exact Iff.rfl

@[simp]
theorem GalileiManifold.isUnitTimelike_ofLe {r r' : ℕ∞} {n : ℕ}
    (G : GalileiManifold I M r n) (hr2 : 2 ≤ r') (hrr' : r' ≤ r)
    (v : ∀ x : M, TangentSpace I x) :
    (G.ofLe hr2 hrr').IsUnitTimelike v ↔ G.IsUnitTimelike v := by
  dsimp only [ofLe]
  exact Iff.rfl

@[simp]
theorem GalileiManifold.isTwistlessTorsional_ofLe {r r' : ℕ∞} {n : ℕ}
    (G : GalileiManifold I M r n) (hr2 : 2 ≤ r') (hrr' : r' ≤ r) :
    (G.ofLe hr2 hrr').IsTwistlessTorsional ↔ G.IsTwistlessTorsional := by
  rw [GalileiManifold.isTwistlessTorsional_iff, GalileiManifold.isTwistlessTorsional_iff,
    ofLe_clockForm]

@[simp]
theorem GalileiManifold.hasAbsoluteTime_ofLe {r r' : ℕ∞} {n : ℕ}
    (G : GalileiManifold I M r n) (hr2 : 2 ≤ r') (hrr' : r' ≤ r) :
    (G.ofLe hr2 hrr').HasAbsoluteTime ↔ G.HasAbsoluteTime := by
  rw [GalileiManifold.hasAbsoluteTime_iff, GalileiManifold.hasAbsoluteTime_iff, ofLe_clockForm]

/-- Global locally Galilei-invariant unit timelike vector field `v̂` of a `BargmannForm` (Eq. 2.7),
glued from local smooth Galilei frames via `invariantVectorFieldOn_congr`. -/
def BargmannForm.invariantVectorField {r : ℕ∞} {n : ℕ}
    {G : GalileiManifold I M (r + 1) n} (B : BargmannForm G) (x : M) : TangentSpace I x := by
  have : IsManifold I ((r : WithTop ℕ∞) + 1 + 1) M :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : r + 1 + 1 ≤ ⊤))
  let hfr := G.exists_local_smooth_frame x
  exact B.invariantVectorFieldOn hfr.choose hfr.choose_spec.choose.timelike x

/-- Global locally Galilei-invariant potential `φ̂` of a `BargmannForm` (Eq. 2.8b), glued from
local smooth Galilei frames via `invariantPotentialOn_congr`. -/
def BargmannForm.invariantPotential {r : ℕ∞} {n : ℕ}
    {G : GalileiManifold I M (r + 1) n} (B : BargmannForm G) (x : M) : ℝ := by
  have : IsManifold I ((r : WithTop ℕ∞) + 1 + 1) M :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : r + 1 + 1 ≤ ⊤))
  let hfr := G.exists_local_smooth_frame x
  exact B.invariantPotentialOn hfr.choose hfr.choose_spec.choose.timelike x

theorem BargmannForm.invariantVectorField_eq_on
    {r : ℕ∞} {n : ℕ} {G : GalileiManifold I M (r + 1) n} (B : BargmannForm G)
    {U : Set M} (hU : IsOpen U) {v : ∀ y : M, TangentSpace I y}
    (hv : G.IsUnitTimelikeOn v U)
    (hvs : ContMDiffOn I I.tangent r (fun y ↦ (v y : TangentBundle I M)) U)
    {x : M} (hx : x ∈ U) :
    B.invariantVectorField x = B.invariantVectorFieldOn U v x := by
  have : IsManifold I ((r : WithTop ℕ∞) + 1 + 1) M :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : r + 1 + 1 ≤ ⊤))
  let hfr := G.exists_local_smooth_frame x
  let W := hfr.choose
  let F := hfr.choose_spec.choose
  have hW : IsOpen W := hfr.choose_spec.choose_spec.1
  have hxW : x ∈ W := hfr.choose_spec.choose_spec.2
  have hF_unit : G.IsUnitTimelikeOn F.timelike W := F.timelike_unit
  have hF_sm : ContMDiffOn I I.tangent r (fun y ↦ (F.timelike y : TangentBundle I M)) W :=
    F.timelike_smooth.of_le (WithTop.coe_le_coe.mpr le_self_add)
  have hF_inter : G.IsUnitTimelikeOn F.timelike (W ∩ U) := fun z hz ↦ hF_unit z hz.1
  have hv_inter : G.IsUnitTimelikeOn v (W ∩ U) := fun z hz ↦ hv z hz.2
  have hrepW : B.rep W F.timelike x = B.rep (W ∩ U) F.timelike x :=
    B.rep_congr_at hW (hW.inter hU) hxW ⟨hxW, hx⟩ hF_unit hF_inter hF_sm
      (hF_sm.mono inter_subset_left) rfl
  have hrepU : B.rep (W ∩ U) v x = B.rep U v x :=
    B.rep_congr_at (hW.inter hU) hU ⟨hxW, hx⟩ hx hv_inter hv
      (hvs.mono inter_subset_right) hvs rfl
  have h1 : B.invariantVectorFieldOn W F.timelike x =
      B.invariantVectorFieldOn (W ∩ U) F.timelike x := by
    rw [BargmannForm.invariantVectorFieldOn_def, BargmannForm.invariantVectorFieldOn_def,
      covectorAt_congr_at hrepW]
  have h2 : B.invariantVectorFieldOn (W ∩ U) v x = B.invariantVectorFieldOn U v x := by
    rw [BargmannForm.invariantVectorFieldOn_def, BargmannForm.invariantVectorFieldOn_def,
      covectorAt_congr_at hrepU]
  exact h1.trans ((B.invariantVectorFieldOn_congr (hW.inter hU) hF_inter hv_inter
    (hF_sm.mono inter_subset_left) (hvs.mono inter_subset_right) ⟨hxW, hx⟩).symm.trans h2)

theorem BargmannForm.invariantPotential_eq_on
    {r : ℕ∞} {n : ℕ} {G : GalileiManifold I M (r + 1) n} (B : BargmannForm G)
    {U : Set M} (hU : IsOpen U) {v : ∀ y : M, TangentSpace I y}
    (hv : G.IsUnitTimelikeOn v U)
    (hvs : ContMDiffOn I I.tangent r (fun y ↦ (v y : TangentBundle I M)) U)
    {x : M} (hx : x ∈ U) :
    B.invariantPotential x = B.invariantPotentialOn U v x := by
  have : IsManifold I ((r : WithTop ℕ∞) + 1 + 1) M :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : r + 1 + 1 ≤ ⊤))
  let hfr := G.exists_local_smooth_frame x
  let W := hfr.choose
  let F := hfr.choose_spec.choose
  have hW : IsOpen W := hfr.choose_spec.choose_spec.1
  have hxW : x ∈ W := hfr.choose_spec.choose_spec.2
  have hF_unit : G.IsUnitTimelikeOn F.timelike W := F.timelike_unit
  have hF_sm : ContMDiffOn I I.tangent r (fun y ↦ (F.timelike y : TangentBundle I M)) W :=
    F.timelike_smooth.of_le (WithTop.coe_le_coe.mpr le_self_add)
  have hF_inter : G.IsUnitTimelikeOn F.timelike (W ∩ U) := fun z hz ↦ hF_unit z hz.1
  have hv_inter : G.IsUnitTimelikeOn v (W ∩ U) := fun z hz ↦ hv z hz.2
  have hrepW : B.rep W F.timelike x = B.rep (W ∩ U) F.timelike x :=
    B.rep_congr_at hW (hW.inter hU) hxW ⟨hxW, hx⟩ hF_unit hF_inter hF_sm
      (hF_sm.mono inter_subset_left) rfl
  have hrepU : B.rep (W ∩ U) v x = B.rep U v x :=
    B.rep_congr_at (hW.inter hU) hU ⟨hxW, hx⟩ hx hv_inter hv
      (hvs.mono inter_subset_right) hvs rfl
  have h1 : B.invariantPotentialOn W F.timelike x =
      B.invariantPotentialOn (W ∩ U) F.timelike x := by
    rw [BargmannForm.invariantPotentialOn_def, BargmannForm.invariantPotentialOn_def, hrepW,
      covectorAt_congr_at hrepW]
  have h2 : B.invariantPotentialOn (W ∩ U) v x = B.invariantPotentialOn U v x := by
    rw [BargmannForm.invariantPotentialOn_def, BargmannForm.invariantPotentialOn_def, hrepU,
      covectorAt_congr_at hrepU]
  exact h1.trans ((B.invariantPotentialOn_congr (hW.inter hU) hF_inter hv_inter
    (hF_sm.mono inter_subset_left) (hvs.mono inter_subset_right) ⟨hxW, hx⟩).symm.trans h2)

theorem BargmannForm.isUnitTimelike_invariantVectorField
    {r : ℕ∞} {n : ℕ} {G : GalileiManifold I M (r + 1) n} (B : BargmannForm G) :
    G.IsUnitTimelike B.invariantVectorField := fun x _ ↦ by
  have : IsManifold I ((r : WithTop ℕ∞) + 1 + 1) M :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : r + 1 + 1 ≤ ⊤))
  let hfr := G.exists_local_smooth_frame x
  exact B.isUnitTimelikeOn_invariantVectorFieldOn hfr.choose_spec.choose.timelike_unit
    x hfr.choose_spec.choose_spec.2

theorem BargmannForm.contMDiff_invariantVectorField
    {r : ℕ∞} {n : ℕ} {G : GalileiManifold I M (r + 1) n} (B : BargmannForm G) :
    ContMDiff I I.tangent r (fun x ↦ (B.invariantVectorField x : TangentBundle I M)) := by
  have : IsManifold I ((r : WithTop ℕ∞) + 1 + 1) M :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : r + 1 + 1 ≤ ⊤))
  intro x₀
  obtain ⟨W, F, hW, hx₀W⟩ := G.exists_local_smooth_frame x₀
  have hF_sm : ContMDiffOn I I.tangent r (fun y ↦ (F.timelike y : TangentBundle I M)) W :=
    F.timelike_smooth.of_le (WithTop.coe_le_coe.mpr le_self_add)
  refine ((B.contMDiffOn_invariantVectorFieldOn hW F.timelike_unit hF_sm).contMDiffAt
    (hW.mem_nhds hx₀W)).congr_of_eventuallyEq ?_
  filter_upwards [hW.mem_nhds hx₀W] with y hy
  exact congrArg (fun u : TangentSpace I y ↦ (u : TangentBundle I M))
    (B.invariantVectorField_eq_on hW F.timelike_unit hF_sm hy)

theorem BargmannForm.contMDiff_invariantPotential
    {r : ℕ∞} {n : ℕ} {G : GalileiManifold I M (r + 1) n} (B : BargmannForm G) :
    ContMDiff I 𝓘(ℝ) r B.invariantPotential := by
  have : IsManifold I ((r : WithTop ℕ∞) + 1 + 1) M :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : r + 1 + 1 ≤ ⊤))
  have hh_reg : IsContMDiffContravariantTwoTensor I r G.spaceMetric :=
    IsContMDiffContravariantTwoTensor.of_le le_self_add G.spaceMetric_smooth
  intro x₀
  obtain ⟨W, F, hW, hx₀W⟩ := G.exists_local_smooth_frame x₀
  have hF_sm : ContMDiffOn I I.tangent r (fun y ↦ (F.timelike y : TangentBundle I M)) W :=
    F.timelike_smooth.of_le (WithTop.coe_le_coe.mpr le_self_add)
  have ha_sm := B.rep_smooth hW F.timelike_unit hF_sm
  have _ : IsManifold I ((r : WithTop ℕ∞) + 1) M :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : r + 1 ≤ ⊤))
  have hphi_W : ContMDiffOn I 𝓘(ℝ) r (B.invariantPotentialOn W F.timelike) W :=
    (contMDiffOn_form_apply_vector hW ha_sm hF_sm).add
      (contMDiffOn_mul_real (contMDiffOn_const (c := (1 / 2 : ℝ)))
        (contMDiffOn_pair_local_forms hh_reg hW ha_sm ha_sm))
  refine (hphi_W.contMDiffAt (hW.mem_nhds hx₀W)).congr_of_eventuallyEq ?_
  filter_upwards [hW.mem_nhds hx₀W] with y hy
  exact B.invariantPotential_eq_on hW F.timelike_unit hF_sm hy

/-- Restrict the regularity of a `BargmannForm` from `r` to `r' ≤ r` (`1 ≤ r'`) by extending
its representatives to all local `C^{r'}` unit timelike vector fields via `zeroBargmannForm` along
`B.invariantVectorField` plus `B.invariantPotential • τ`. -/
def BargmannForm.ofLe {r r' : ℕ∞} {n : ℕ}
    {G : GalileiManifold I M (r + 1) n} (B : BargmannForm G) (hr1 : 1 ≤ r') (hrr' : r' ≤ r) :
    BargmannForm (G.ofLe (by
      have h1 : (1 : ℕ∞) + 1 ≤ r' + 1 := add_le_add_left hr1 1
      simpa [one_add_one_eq_two] using h1) (add_le_add_left hrr' 1)) :=
  let G' := G.ofLe (by
      have h1 : (1 : ℕ∞) + 1 ≤ r' + 1 := add_le_add_left hr1 1
      simpa [one_add_one_eq_two] using h1) (add_le_add_left hrr' 1)
  let Z' := zeroBargmannForm G' hr1 B.invariantVectorField
    ((G.isUnitTimelike_ofLe _ _ _).mpr B.isUnitTimelike_invariantVectorField)
    (B.contMDiff_invariantVectorField.of_le (WithTop.coe_le_coe.mpr hrr'))
  { one_le_reg := hr1
    rep := fun U w ↦ Z'.rep U w + fun x ↦ B.invariantPotential x • G'.clockForm x
    rep_smooth := fun {U w} hU hw hws ↦ by
      have hτ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r'
          (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) x (G'.clockForm x)) U :=
        (((isSmoothForm_def (r' + 1) _).mp G'.clockForm_smooth).of_le
          (WithTop.coe_le_coe.mpr le_self_add)).contMDiffOn
      have hφ : ContMDiffOn I 𝓘(ℝ) r' B.invariantPotential U :=
        (B.contMDiff_invariantPotential.of_le (WithTop.coe_le_coe.mpr hrr')).contMDiffOn
      exact ContMDiffOn.add_section (Z'.rep_smooth hU hw hws) (hφ.smul_section hτ)
    rep_congr_at := fun hU hU' hx hx' hv hv' hvs hvs' hvv' ↦ by
      simp only [Pi.add_apply]
      rw [Z'.rep_congr_at hU hU' hx hx' hv hv' hvs hvs' hvv']
    milne_boost_law := fun hU hx hv hv' hvs hvs' hβv hβsharp ↦ by
      simp only [Pi.add_apply]
      rw [Z'.milne_boost_law hU hx hv hv' hvs hvs' hβv hβsharp]
      abel }

/-- On any open set `U` and `C^r` unit timelike vector field `v` on `U`, `B.ofLe` agrees with
`B.rep`. -/
theorem BargmannForm.ofLe_rep_eq {r r' : ℕ∞} {n : ℕ}
    {G : GalileiManifold I M (r + 1) n} (B : BargmannForm G) (hr1 : 1 ≤ r') (hrr' : r' ≤ r)
    {U : Set M} (hU : IsOpen U) {v : ∀ x : M, TangentSpace I x}
    (hv : G.IsUnitTimelikeOn v U)
    (hvs : ContMDiffOn I I.tangent r (fun x ↦ (v x : TangentBundle I M)) U)
    {x : M} (hx : x ∈ U) :
    (B.ofLe hr1 hrr').rep U v x = B.rep U v x := by
  let G' := G.ofLe (by
      have h1 : (1 : ℕ∞) + 1 ≤ r' + 1 := add_le_add_left hr1 1
      simpa [one_add_one_eq_two] using h1) (add_le_add_left hrr' 1)
  let B' := B.ofLe hr1 hrr'
  let vHat := B.invariantVectorField
  have hvHat_U : G.IsUnitTimelikeOn vHat U :=
    fun y _ ↦ B.isUnitTimelike_invariantVectorField y trivial
  have hvHat_sm : ContMDiffOn I I.tangent r (fun y ↦ (vHat y : TangentBundle I M)) U :=
    B.contMDiff_invariantVectorField.contMDiffOn
  have hB_vHat : B.rep U vHat x = B.invariantPotential x • G.clockForm x := by
    have hv_eq : vHat x = B.invariantVectorFieldOn U vHat x :=
      B.invariantVectorField_eq_on hU hvHat_U hvHat_sm hx
    have hφ_eq : B.invariantPotential x = B.invariantPotentialOn U vHat x :=
      B.invariantPotential_eq_on hU hvHat_U hvHat_sm hx
    rw [B.rep_congr_at hU hU hx hx hvHat_U (B.isUnitTimelikeOn_invariantVectorFieldOn hvHat_U)
      hvHat_sm (B.contMDiffOn_invariantVectorFieldOn hU hvHat_U hvHat_sm) hv_eq,
      B.rep_invariantVectorFieldOn_eq hU hvHat_U hvHat_sm hx, hφ_eq]
  have hB'_vHat : B'.rep U vHat x = B.invariantPotential x • G.clockForm x := by
    have hvHat_U' : G'.IsUnitTimelikeOn vHat U :=
      (G.isUnitTimelikeOn_ofLe _ _ _ _).mpr hvHat_U
    have hvHat_sm' : ContMDiffOn I I.tangent r' (fun y ↦ (vHat y : TangentBundle I M)) U :=
      (B.contMDiff_invariantVectorField.of_le (WithTop.coe_le_coe.mpr hrr')).contMDiffOn
    rw [B'.rep_congr_at hU isOpen_univ hx trivial hvHat_U'
      ((G.isUnitTimelike_ofLe _ _ _).mpr B.isUnitTimelike_invariantVectorField) hvHat_sm'
      (B.contMDiff_invariantVectorField.of_le (WithTop.coe_le_coe.mpr hrr')).contMDiffOn rfl]
    dsimp only [B', BargmannForm.ofLe]
    rw [Pi.add_apply, zeroBargmannForm_rep_self, Pi.zero_apply, zero_add]
    rfl
  let γ₀ := cometricOfSpaceMetric G vHat
  have hγ₀r : IsRiemannianCometricOn γ₀ univ :=
    isRiemannianCometric_cometricOfSpaceMetric G B.isUnitTimelike_invariantVectorField
  let β : RoughForm I M ℝ 1 := cometricFlat γ₀ (fun y ↦ vHat y - v y)
  have hspec : ∀ ζ, γ₀ x (covectorAt β x) ζ = ζ (vHat x - v x) :=
    cometricFlat_spec hγ₀r _ trivial
  have hβv : β x ![vHat x] = 0 := by
    have hτ := hspec (covectorAt G.clockForm x)
    simp only [γ₀, vHat, cometricOfSpaceMetric_apply, G.spaceMetric_symm, G.spaceMetric_clockForm,
      zero_add, map_sub, covectorAt_apply, B.isUnitTimelike_invariantVectorField x trivial, hv x hx,
      sub_self, mul_one] at hτ
    exact hτ
  have hβsharp : G.sharp x (covectorAt β x) = vHat x - v x :=
    sharpOfTensor_ext fun ζ ↦ by
      have hζ := hspec ζ
      rw [cometricOfSpaceMetric_apply, covectorAt_apply, hβv, zero_mul, add_zero] at hζ
      exact (G.apply_sharp x (covectorAt β x) ζ).trans hζ
  have hβsharp' : G'.sharp x (covectorAt β x) = vHat x - v x := by
    rw [GalileiManifold.ofLe_sharp]; exact hβsharp
  rw [B'.milne_boost_law hU hx ((G.isUnitTimelikeOn_ofLe _ _ _ _).mpr hvHat_U)
      ((G.isUnitTimelikeOn_ofLe _ _ _ _).mpr hv)
      (hvHat_sm.of_le (WithTop.coe_le_coe.mpr hrr')) (hvs.of_le (WithTop.coe_le_coe.mpr hrr'))
      hβv hβsharp',
    B.milne_boost_law hU hx hvHat_U hv hvHat_sm hvs hβv hβsharp,
    hB'_vHat, hB_vHat, GalileiManifold.ofLe_spaceMetric, GalileiManifold.ofLe_clockForm]

theorem BargmannForm.ofLe_invariantVectorFieldOn_eq
    {r r' : ℕ∞} {n : ℕ} {G : GalileiManifold I M (r + 1) n} (B : BargmannForm G)
    (hr1 : 1 ≤ r') (hrr' : r' ≤ r) {U : Set M} (hU : IsOpen U)
    {v : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelikeOn v U)
    (hvs : ContMDiffOn I I.tangent r (fun x ↦ (v x : TangentBundle I M)) U)
    {x : M} (hx : x ∈ U) :
    (B.ofLe hr1 hrr').invariantVectorFieldOn U v x = B.invariantVectorFieldOn U v x := by
  rw [BargmannForm.invariantVectorFieldOn_def, BargmannForm.invariantVectorFieldOn_def,
    GalileiManifold.ofLe_sharp, covectorAt_congr_at (B.ofLe_rep_eq hr1 hrr' hU hv hvs hx)]

theorem BargmannForm.ofLe_invariantPotentialOn_eq
    {r r' : ℕ∞} {n : ℕ} {G : GalileiManifold I M (r + 1) n} (B : BargmannForm G)
    (hr1 : 1 ≤ r') (hrr' : r' ≤ r) {U : Set M} (hU : IsOpen U)
    {v : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelikeOn v U)
    (hvs : ContMDiffOn I I.tangent r (fun x ↦ (v x : TangentBundle I M)) U)
    {x : M} (hx : x ∈ U) :
    (B.ofLe hr1 hrr').invariantPotentialOn U v x = B.invariantPotentialOn U v x := by
  have hrep := B.ofLe_rep_eq hr1 hrr' hU hv hvs hx
  rw [BargmannForm.invariantPotentialOn_def, BargmannForm.invariantPotentialOn_def,
    GalileiManifold.ofLe_spaceMetric, hrep, covectorAt_congr_at hrep]

omit [IsManifold I 2 M] in
/-- Extend a local `C^s` real function `g` around `x₀` to a globally `C^s` function `χ : M → ℝ`
agreeing with `g` on an open neighborhood `W₀ ⊆ U₀` of `x₀`. -/
theorem exists_bump_extension (x₀ : M)
    {U₀ : Set M} (hU₀ : IsOpen U₀) (hx₀ : x₀ ∈ U₀) {s : ℕ∞} {g : M → ℝ}
    (hg : ContMDiffOn I 𝓘(ℝ) s g U₀) :
    ∃ (χ : M → ℝ) (W₀ : Set M),
      IsOpen W₀ ∧ x₀ ∈ W₀ ∧ W₀ ⊆ U₀ ∧
      ContMDiff I 𝓘(ℝ) s χ ∧ ∀ x ∈ W₀, χ x = g x := by
  classical
  obtain ⟨ρ, -, hρ_tsupp⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp (hU₀.mem_nhds hx₀)
  let χ : M → ℝ := fun x ↦ if x ∈ U₀ then ρ x * g x else 0
  have hχ_U₀ : ContMDiffOn I 𝓘(ℝ) s χ U₀ :=
    (contMDiffOn_mul_real
      (ρ.contMDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contMDiffOn hg).congr
      fun x hx ↦ by simp only [χ, hx, ↓reduceIte]
  have hχ_compl : ContMDiffOn I 𝓘(ℝ) s χ (tsupport ρ)ᶜ :=
    (contMDiffOn_const (c := (0 : ℝ))).congr fun x hx ↦ by
      have hρ0 : ρ x = 0 := image_eq_zero_of_notMem_tsupport hx
      by_cases hxU : x ∈ U₀ <;> simp [χ, hxU, hρ0]
  have hχ : ContMDiff I 𝓘(ℝ) s χ := fun x ↦ by
    by_cases hx : x ∈ tsupport ρ
    · exact (hχ_U₀ x (hρ_tsupp hx)).contMDiffAt (hU₀.mem_nhds (hρ_tsupp hx))
    · exact (hχ_compl x hx).contMDiffAt (isClosed_closure.isOpen_compl.mem_nhds hx)
  let W₀ : Set M := interior (U₀ ∩ {x | ρ x = 1})
  have hx₀W₀ : x₀ ∈ W₀ :=
    mem_interior_iff_mem_nhds.mpr (Filter.inter_mem (hU₀.mem_nhds hx₀) ρ.eventuallyEq_one)
  refine ⟨χ, W₀, isOpen_interior, hx₀W₀, interior_subset.trans inter_subset_left, hχ,
    fun x hx ↦ ?_⟩
  obtain ⟨hxU, hρ1⟩ := interior_subset hx
  have hρx : ρ x = 1 := hρ1
  simp only [χ, hxU, ↓reduceIte, hρx, one_mul]

/-- Extend a local `C^s` tangent vector field `v₀` around `x₀` to a globally `C^s` vector field
agreeing with `v₀` on an open neighborhood `W₀ ⊆ U₀` of `x₀`. -/
theorem exists_bump_extension_vectorField (x₀ : M)
    {U₀ : Set M} (hU₀ : IsOpen U₀) (hx₀ : x₀ ∈ U₀) {s : ℕ∞}
    {v₀ : ∀ x : M, TangentSpace I x}
    (hv₀ : ContMDiffOn I I.tangent s (fun x ↦ (v₀ x : TangentBundle I M)) U₀) :
    ∃ (vExt : ∀ x : M, TangentSpace I x) (W₀ : Set M),
      IsOpen W₀ ∧ x₀ ∈ W₀ ∧ W₀ ⊆ U₀ ∧
      ContMDiff I I.tangent s (fun x ↦ (vExt x : TangentBundle I M)) ∧
      ∀ x ∈ W₀, vExt x = v₀ x := by
  classical
  obtain ⟨ρ, -, hρ_tsupp⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp (hU₀.mem_nhds hx₀)
  let vExt : ∀ x : M, TangentSpace I x := fun x ↦ if x ∈ U₀ then ρ x • v₀ x else 0
  have hv_U₀ : ContMDiffOn I I.tangent s (fun x ↦ (vExt x : TangentBundle I M)) U₀ :=
    ((ρ.contMDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contMDiffOn.smul_section hv₀).congr
      fun x hx ↦ by simp only [vExt, hx, ↓reduceIte]; rfl
  have hv_compl : ContMDiffOn I I.tangent s
      (fun x ↦ (vExt x : TangentBundle I M)) (tsupport ρ)ᶜ :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn.congr fun x hx ↦ by
      have hρ0 : ρ x = 0 := image_eq_zero_of_notMem_tsupport hx
      by_cases hxU : x ∈ U₀ <;> simp only [vExt, hxU, ↓reduceIte, hρ0, zero_smul] <;> rfl
  have hv : ContMDiff I I.tangent s (fun x ↦ (vExt x : TangentBundle I M)) := fun x ↦ by
    by_cases hx : x ∈ tsupport ρ
    · exact (hv_U₀ x (hρ_tsupp hx)).contMDiffAt (hU₀.mem_nhds (hρ_tsupp hx))
    · exact (hv_compl x hx).contMDiffAt (isClosed_closure.isOpen_compl.mem_nhds hx)
  let W₀ : Set M := interior (U₀ ∩ {x | ρ x = 1})
  have hx₀W₀ : x₀ ∈ W₀ :=
    mem_interior_iff_mem_nhds.mpr (Filter.inter_mem (hU₀.mem_nhds hx₀) ρ.eventuallyEq_one)
  refine ⟨vExt, W₀, isOpen_interior, hx₀W₀, interior_subset.trans inter_subset_left, hv,
    fun x hx ↦ ?_⟩
  obtain ⟨hxU, hρ1⟩ := interior_subset hx
  have hρx : ρ x = 1 := hρ1
  simp only [vExt, hxU, ↓reduceIte, hρx, one_smul]

/-- Regularity arithmetic for Hamilton--Jacobi gauge fixing at regularity `3 ≤ r` (`r ∈ ℕ∞`). -/
theorem three_le_reg_arith {r : ℕ∞} (hr : 3 ≤ r) :
    let m := r - 1
    let r' := r - 2
    1 ≤ r' ∧ r' ≤ r ∧ r' + 1 = m ∧ 1 ≤ m ∧ m + 1 = r := by
  cases r with
  | top => simp
  | coe k =>
    norm_cast at hr
    have hk1 : 1 ≤ k - 2 := by omega
    have hk2 : k - 2 ≤ k := by omega
    have hk3 : k - 2 + 1 = k - 1 := by omega
    have hk4 : 1 ≤ k - 1 := by omega
    have hk5 : k - 1 + 1 = k := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact_mod_cast ‹_›

end RegularityRestrictionAndBump

section TypeIGaugeFixing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] {r : ℕ∞} {n : ℕ}

/-- Coordinate Hamiltonian `H(t, x, p)` of Eq. (3.4) in a Frobenius chart `ψ` with `τ = f dt`. -/
def frobeniusTypeIHamiltonian (G : GalileiManifold I M (r + 1) n)
    (ψ : M → ℝ × EuclideanSpace ℝ (Fin n)) (Φ : ℝ × EuclideanSpace ℝ (Fin n) → M)
    (f : M → ℝ) (vHat : ∀ y : M, TangentSpace I y) (phiHat : M → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  let y := Φ (q.1, q.2.1)
  let η : TangentSpace I y →L[ℝ] ℝ :=
    ∑ a : Fin n, (q.2.2.ofLp a) •
      (((EuclideanSpace.proj a).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))).comp
        (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ y))
  (1 / 2 : ℝ) * f y * G.spaceMetric y η η + f y * η (vHat y) + f y * phiHat y

omit [FiniteDimensional ℝ E] in
@[simp]
theorem frobeniusTypeIHamiltonian_apply (G : GalileiManifold I M (r + 1) n)
    (ψ : M → ℝ × EuclideanSpace ℝ (Fin n)) (Φ : ℝ × EuclideanSpace ℝ (Fin n) → M)
    (f : M → ℝ) (vHat : ∀ y : M, TangentSpace I y) (phiHat : M → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    frobeniusTypeIHamiltonian G ψ Φ f vHat phiHat q =
      let y := Φ (q.1, q.2.1)
      let η : TangentSpace I y →L[ℝ] ℝ :=
        ∑ a : Fin n, (q.2.2.ofLp a) •
          (((EuclideanSpace.proj a).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))).comp
            (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ y))
      (1 / 2 : ℝ) * f y * G.spaceMetric y η η + f y * η (vHat y) + f y * phiHat y := by
  rfl

/-- **Theorem 1 (`thm_Bargmann_gauge_v_0_typeI`, Type I case, `\label{thm:Bargmann_gauge_v_0}` and
Section 3.1)**:
on any boundaryless `C^{r+1}` twistless-torsional Galilei manifold `(M, τ, h)` (`3 ≤ r`, finite
or `r = ∞`) with a `C^r` Bargmann form `B̃`, around every point `x₀ ∈ M` there exist an open
neighborhood `W₀` of `x₀`, a global `C^{r'+1}` gauge parameter `χ : M → ℝ` (`r' = r - 2`), and a
`C^{r'}` unit timelike vector field `v` on `W₀` such that the Type I gauge-transformed Bargmann
form `B := (B̃.ofLe ...).typeIGauge χ hχ` has vanishing invariant potential `φ̂ = 0` and vanishing
local representative `B.rep W₀ v y = 0` on `W₀`. -/
theorem thm_Bargmann_gauge_v_0_typeI [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    {G : GalileiManifold I M (r + 1) n} (htt : G.IsTwistlessTorsional)
    (B : BargmannForm G) (hr : 3 ≤ r) (x₀ : M) :
    let r' := r - 2
    have hr'1 : 1 ≤ r' := (three_le_reg_arith hr).1
    have hr'r : r' ≤ r := (three_le_reg_arith hr).2.1
    ∃ (W₀ : Set M) (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) (r' + 1) χ)
      (v : ∀ y : M, TangentSpace I y),
      IsOpen W₀ ∧ x₀ ∈ W₀ ∧
      (G.ofLe (by
        have h1 : (1 : ℕ∞) + 1 ≤ r' + 1 := add_le_add_left hr'1 1
        simpa [one_add_one_eq_two] using h1) (add_le_add_left hr'r 1)).IsUnitTimelikeOn v W₀ ∧
      ContMDiffOn I I.tangent r' (fun y ↦ (v y : TangentBundle I M)) W₀ ∧
      ∀ y ∈ W₀, ((B.ofLe hr'1 hr'r).typeIGauge χ hχ).rep W₀ v y = 0 := by
  intro r' hr'1 hr'r
  obtain ⟨_, _, hr'm, hm1, hmr⟩ := three_le_reg_arith hr
  set m := r - 1
  have : IsManifold I ((r : WithTop ℕ∞) + 1) M :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : r + 1 ≤ ⊤))
  have : IsManifold I (((r + 1 : ℕ∞) : WithTop ℕ∞) + 1) M :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : r + 1 + 1 ≤ ⊤))
  have : IsManifold I ((r : WithTop ℕ∞) + 1 + 1) M :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : r + 1 + 1 ≤ ⊤))
  obtain ⟨U_frob, ψ, f, hx₀U, hψ0, hψcd, hψbij, hfcd, hfne, hτeq⟩ :=
    G.exists_frobeniusChart htt x₀
  have hloc : IsLocalDiffeomorphAt I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) (r + 1) ψ x₀ := by
    have : FiniteDimensional ℝ (TangentSpace I x₀) := inferInstanceAs (FiniteDimensional ℝ E)
    have : FiniteDimensional ℝ
        (TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) (ψ x₀)) :=
      inferInstanceAs (FiniteDimensional ℝ (ℝ × EuclideanSpace ℝ (Fin n)))
    let e₀ : TangentSpace I x₀ ≃L[ℝ]
        TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) (ψ x₀) :=
      (LinearEquiv.ofBijective
        (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ x₀).toLinearMap
        (hψbij x₀ hx₀U)).toContinuousLinearEquiv
    exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (e := e₀) hψcd U_frob.isOpen hx₀U
      BoundarylessManifold.isInteriorPoint
      (by exact_mod_cast le_trans (by norm_num : (1 : ℕ∞) ≤ 2) G.two_le_reg) rfl
  let Φ := hloc.localInverse
  obtain ⟨U_fr, F₀, hU_fr, hx₀U_fr⟩ := G.exists_local_smooth_frame x₀
  let v₀ := F₀.timelike
  let U_pre : Set M := (U_frob : Set M) ∩ U_fr ∩ Φ.target ∩ ψ ⁻¹' Φ.source
  have hU_pre_open : IsOpen U_pre := by
    have h1 := hψcd.continuousOn.isOpen_inter_preimage U_frob.isOpen Φ.open_source
    have heq : U_pre = ((U_frob : Set M) ∩ ψ ⁻¹' Φ.source) ∩ (U_fr ∩ Φ.target) := by
      ext y; simp only [U_pre, mem_inter_iff, mem_preimage]; tauto
    rw [heq]; exact h1.inter (hU_fr.inter Φ.open_target)
  have hx₀_pre : x₀ ∈ U_pre :=
    ⟨⟨⟨hx₀U, hx₀U_fr⟩, hloc.localInverse_mem_target⟩, by
      simpa [hψ0] using hloc.localInverse_mem_source⟩
  let V_coord : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Φ.source ∩ Φ ⁻¹' U_pre
  have hV_open : IsOpen V_coord :=
    Φ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage Φ.open_source hU_pre_open
  have h0V : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) ∈ V_coord := by
    refine ⟨by simpa [hψ0] using hloc.localInverse_mem_source, ?_⟩
    have hΦ0 : Φ (0, 0) = x₀ := by
      rw [← hψ0]; exact hloc.localInverse_left_inv hloc.localInverse_mem_target
    simpa [V_coord, hΦ0] using hx₀_pre
  let vHat := B.invariantVectorFieldOn U_pre v₀
  let phiHat := B.invariantPotentialOn U_pre v₀
  let H_coord : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun q ↦ frobeniusTypeIHamiltonian G ψ Φ f vHat phiHat (q.1.1, q.1.2, q.2)
  have hU_pre_frob : U_pre ⊆ (U_frob : Set M) := fun _ hy ↦ hy.1.1.1
  have hU_pre_fr : U_pre ⊆ U_fr := fun _ hy ↦ hy.1.1.2
  have hv₀_unit : G.IsUnitTimelikeOn v₀ U_pre := fun y hy ↦ F₀.timelike_unit y (hU_pre_fr hy)
  have hv₀_sm : ContMDiffOn I I.tangent r (fun y ↦ (v₀ y : TangentBundle I M)) U_pre :=
    (F₀.timelike_smooth.mono hU_pre_fr).of_le (WithTop.coe_le_coe.mpr le_self_add)
  have hvHat_sm : ContMDiffOn I I.tangent r (fun y ↦ (vHat y : TangentBundle I M)) U_pre :=
    B.contMDiffOn_invariantVectorFieldOn hU_pre_open hv₀_unit hv₀_sm
  have hΦ_cd : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) I (r + 1) Φ V_coord :=
    Φ.contMDiffOn_toFun.mono inter_subset_left
  have hH_cd : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) H_coord
      (V_coord ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) := by
    have hmr_coe : ((m : WithTop ℕ∞) + 1) = (r : WithTop ℕ∞) := by exact_mod_cast hmr
    rw [hmr_coe]
    have hΦ_proj : ContMDiffOn
        𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) I r
        (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦ Φ q.1)
        (V_coord ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) := by
      have hfst : ContMDiffOn
          𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n))
          𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) r
          (Prod.fst : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
            ℝ × EuclideanSpace ℝ (Fin n))
          (V_coord ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
        (contDiff_fst (E := ℝ × EuclideanSpace ℝ (Fin n))
          (F := EuclideanSpace ℝ (Fin n))).contMDiff.contMDiffOn
      exact (hΦ_cd.of_le (WithTop.coe_le_coe.mpr le_self_add)).comp hfst (fun _ hq ↦ hq.1)
    have hΦ_maps : MapsTo
        (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦ Φ q.1)
        (V_coord ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) U_pre := fun _ hq ↦ hq.1.2
    have hf_comp : ContMDiffOn
        𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n))
        𝓘(ℝ) r
        (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦ f (Φ q.1))
        (V_coord ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) := by
      have hfcd_r : ContMDiffOn I 𝓘(ℝ) r f (U_frob : Set M) := by
        cases r with
        | top => exact hfcd
        | coe k => exact hfcd.of_le (WithTop.coe_le_coe.mpr (by simp))
      exact (hfcd_r.mono hU_pre_frob).comp hΦ_proj hΦ_maps
    have hdx_form : ∀ a : Fin n, ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y
          (mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).2.ofLp a)) y)) U_pre := fun a ↦ by
      have hcoord : ContMDiffOn I 𝓘(ℝ) (r + 1) (fun z ↦ (ψ z).2.ofLp a) U_pre :=
        (((EuclideanSpace.proj a).contDiff.comp contDiff_snd).contMDiff.comp_contMDiffOn
          (hψcd.mono hU_pre_frob))
      exact contMDiffOn_mextDeriv_ofFunction hU_pre_open hcoord
    have hdx_apply (a : Fin n) (y : M) (hy : y ∈ U_pre) (u : TangentSpace I y) :
        mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).2.ofLp a)) y ![u] =
          (((EuclideanSpace.proj a).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))).comp
            (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ y)) u := by
      have hψat : MDifferentiableAt I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ y :=
        ((hψcd.mono hU_pre_frob).contMDiffAt
          (hU_pre_open.mem_nhds hy)).mdifferentiableAt (by simp)
      rw [mextDeriv_ofFunction_apply]
      let L : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
        (EuclideanSpace.proj a).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))
      have hcomp := (L.hasMFDerivAt (x := ψ y)).comp y hψat.hasMFDerivAt
      exact congrArg (fun T : TangentSpace I y →L[ℝ] ℝ ↦ T u) hcomp.mfderiv
    have hp_cd : ∀ a : Fin n, ContMDiffOn
        𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) r
        (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦ q.2.ofLp a)
        (V_coord ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) := fun a ↦ by
      let L : ((ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
        (EuclideanSpace.proj a).comp
          (ContinuousLinearMap.snd ℝ (ℝ × EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
      exact (L.contDiff.contMDiff.of_le le_top).contMDiffOn
    have hh_reg : IsContMDiffContravariantTwoTensor I r G.spaceMetric :=
      IsContMDiffContravariantTwoTensor.of_le le_self_add G.spaceMetric_smooth
    have hh_ab : ∀ a b : Fin n, ContMDiffOn I 𝓘(ℝ) r
        (fun y ↦ G.spaceMetric y
          (covectorAt (mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).2.ofLp a))) y)
          (covectorAt (mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).2.ofLp b))) y)) U_pre :=
      fun a b ↦ contMDiffOn_pair_local_forms hh_reg hU_pre_open (hdx_form a) (hdx_form b)
    have hv_a : ∀ a : Fin n, ContMDiffOn I 𝓘(ℝ) r
        (fun y ↦
          mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).2.ofLp a)) y ![vHat y]) U_pre :=
      fun a ↦ contMDiffOn_form_apply_vector hU_pre_open (hdx_form a) hvHat_sm
    have hphi_sm : ContMDiffOn I 𝓘(ℝ) r phiHat U_pre := by
      have ha_sm := B.rep_smooth hU_pre_open hv₀_unit hv₀_sm
      have h1 := contMDiffOn_form_apply_vector hU_pre_open ha_sm hv₀_sm
      have h2 := contMDiffOn_pair_local_forms hh_reg hU_pre_open ha_sm ha_sm
      exact h1.add (contMDiffOn_mul_real (contMDiffOn_const (c := (1 / 2 : ℝ))) h2)
    have hH_eq : EqOn H_coord
        (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
          (1 / 2 : ℝ) * f (Φ q.1) *
            (∑ a : Fin n, ∑ b : Fin n, q.2.ofLp a * q.2.ofLp b *
              G.spaceMetric (Φ q.1)
                (covectorAt (mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).2.ofLp a)))
                  (Φ q.1))
                (covectorAt (mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).2.ofLp b)))
                  (Φ q.1))) +
          f (Φ q.1) *
            (∑ a : Fin n, q.2.ofLp a *
              mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).2.ofLp a)) (Φ q.1)
                ![vHat (Φ q.1)]) +
          f (Φ q.1) * phiHat (Φ q.1))
        (V_coord ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) := by
      intro q hq
      have hy : Φ q.1 ∈ U_pre := hq.1.2
      dsimp only [H_coord, frobeniusTypeIHamiltonian]
      have hη_eq : (∑ a : Fin n, (q.2.ofLp a) •
          (((EuclideanSpace.proj a).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))).comp
            (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ (Φ q.1)))) =
          ∑ a : Fin n, (q.2.ofLp a) •
            covectorAt (mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).2.ofLp a)))
              (Φ q.1) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1; ext u; rw [covectorAt_apply, hdx_apply a (Φ q.1) hy u]
      rw [hη_eq]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
        covectorAt_apply]
      congr 1
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [G.spaceMetric_symm]
        change 1 / 2 * f (Φ q.1) * _ = 1 / 2 * f (Φ q.1) * _
        ring
      · refine Finset.sum_congr rfl fun a _ ↦ rfl
    have hsum : ∀ {ι : Type} {s : Finset ι}
        {g : ι → (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) → ℝ},
        (∀ i ∈ s, ContMDiffOn
          𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) r
          (g i) (V_coord ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))))) →
        ContMDiffOn 𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) r
          (fun q ↦ ∑ i ∈ s, g i q) (V_coord ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) := by
      classical
      intro ι s g hg
      induction s using Finset.induction_on with
      | empty => simpa using contMDiffOn_const
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hg a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have h_rhs : ContMDiffOn
        𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) r
        (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
          (1 / 2 : ℝ) * f (Φ q.1) *
            (∑ a : Fin n, ∑ b : Fin n, q.2.ofLp a * q.2.ofLp b *
              G.spaceMetric (Φ q.1)
                (covectorAt (mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).2.ofLp a)))
                  (Φ q.1))
                (covectorAt (mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).2.ofLp b)))
                  (Φ q.1))) +
          f (Φ q.1) *
            (∑ a : Fin n, q.2.ofLp a *
              mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).2.ofLp a)) (Φ q.1)
                ![vHat (Φ q.1)]) +
          f (Φ q.1) * phiHat (Φ q.1))
        (V_coord ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) := by
      have hterm1 : ContMDiffOn
          𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) r
          (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
            (1 / 2 : ℝ) * f (Φ q.1) *
              (∑ a : Fin n, ∑ b : Fin n, q.2.ofLp a * q.2.ofLp b *
                G.spaceMetric (Φ q.1)
                  (covectorAt (mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).2.ofLp a)))
                    (Φ q.1))
                  (covectorAt (mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).2.ofLp b)))
                    (Φ q.1))))
          (V_coord ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
        contMDiffOn_mul_real
          (contMDiffOn_mul_real (contMDiffOn_const (c := (1 / 2 : ℝ))) hf_comp)
          (hsum fun a _ ↦ hsum fun b _ ↦
            contMDiffOn_mul_real (contMDiffOn_mul_real (hp_cd a) (hp_cd b))
              ((hh_ab a b).comp hΦ_proj hΦ_maps))
      have hterm2 : ContMDiffOn
          𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) r
          (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
            f (Φ q.1) *
              (∑ a : Fin n, q.2.ofLp a *
                mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).2.ofLp a)) (Φ q.1)
                  ![vHat (Φ q.1)]))
          (V_coord ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
        contMDiffOn_mul_real hf_comp (hsum fun a _ ↦
          contMDiffOn_mul_real (hp_cd a) ((hv_a a).comp hΦ_proj hΦ_maps))
      have hterm3 : ContMDiffOn
          𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) r
          (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
            f (Φ q.1) * phiHat (Φ q.1))
          (V_coord ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
        contMDiffOn_mul_real hf_comp (hphi_sm.comp hΦ_proj hΦ_maps)
      exact (hterm1.add hterm2).add hterm3
    exact contMDiffOn_iff_contDiffOn.mp (h_rhs.congr hH_eq)
  let H_prod : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun w ↦ H_coord ((w.1, w.2.1), w.2.2)
  let U_prod : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {w | ((w.1, w.2.1), w.2.2) ∈ V_coord ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))}
  have hU_prod_open : IsOpen U_prod :=
    (hV_open.prod isOpen_univ).preimage (by fun_prop)
  have h0_prod : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin n)), (0 : EuclideanSpace ℝ (Fin n))) ∈
      U_prod := ⟨h0V, trivial⟩
  have hH_prod : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) H_prod U_prod :=
    hH_cd.comp (by fun_prop : ContDiff ℝ ((m : WithTop ℕ∞) + 1)
      (fun w : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ((w.1, w.2.1), w.2.2))).contDiffOn (fun _ hw ↦ hw)
  obtain ⟨W_hj, χ_tilde, hW_hj, h0_hj, hχt_cd, _, hPDE, _⟩ :=
    exists_contDiffAt_hamiltonJacobi hm1 hU_prod_open h0_prod hH_prod
  let U_sol : Set M := U_pre ∩ ψ ⁻¹' (V_coord ∩ W_hj)
  have hU_sol_open : IsOpen U_sol := by
    have hψ_cont : ContinuousOn ψ U_pre :=
      (hψcd.continuousOn).mono hU_pre_frob
    exact hψ_cont.isOpen_inter_preimage hU_pre_open (hV_open.inter hW_hj)
  have hx₀_sol : x₀ ∈ U_sol :=
    ⟨hx₀_pre, by simpa [hψ0] using ⟨h0V, h0_hj⟩⟩
  have hχ_pull_cd : ContMDiffOn I 𝓘(ℝ) (r' + 1) (χ_tilde ∘ ψ) U_sol := by
    have hr'm_coe : (r' : WithTop ℕ∞) + 1 = (m : WithTop ℕ∞) := by exact_mod_cast hr'm
    rw [hr'm_coe]
    refine (contMDiffOn_iff_contDiffOn.mpr
      (hχt_cd.mono inter_subset_right)).comp
      ((hψcd.mono (inter_subset_left.trans hU_pre_frob)).of_le
        (WithTop.coe_le_coe.mpr (le_trans (tsub_le_self : r - 1 ≤ r) le_self_add)))
      (fun _ hy ↦ hy.2)
  obtain ⟨χ, W₀, hW₀_open, hx₀W₀, hW₀_sub, hχ_glob, hχ_eq⟩ :=
    exists_bump_extension x₀ hU_sol_open hx₀_sol hχ_pull_cd
  have hW₀_pre : W₀ ⊆ U_pre := hW₀_sub.trans inter_subset_left
  have hv₀_unit_W₀ : G.IsUnitTimelikeOn v₀ W₀ := fun y hy ↦ hv₀_unit y (hW₀_pre hy)
  have hv₀_sm_W₀ : ContMDiffOn I I.tangent r (fun y ↦ (v₀ y : TangentBundle I M)) W₀ :=
    hv₀_sm.mono hW₀_pre
  let G' := G.ofLe (by
    have h1 : (1 : ℕ∞) + 1 ≤ r' + 1 := add_le_add_left hr'1 1
    simpa [one_add_one_eq_two] using h1) (add_le_add_left hr'r 1)
  let B' := B.ofLe hr'1 hr'r
  let B_new := B'.typeIGauge χ hχ_glob
  have hphi_zero : ∀ y ∈ W₀, B_new.invariantPotentialOn W₀ v₀ y = 0 := by
    intro y hy
    have hy_sol : y ∈ U_sol := hW₀_sub hy
    have hy_pre : y ∈ U_pre := hy_sol.1
    have hψy_W : ψ y ∈ W_hj := hy_sol.2.2
    have hΦψy : Φ (ψ y) = y := hloc.localInverse_left_inv hy_pre.1.2
    have hrep_eq : B.rep W₀ v₀ y = B.rep U_pre v₀ y :=
      B.rep_congr_at hW₀_open hU_pre_open hy hy_pre hv₀_unit_W₀ hv₀_unit
        hv₀_sm_W₀ hv₀_sm rfl
    have hphi_eq : B'.invariantPotentialOn W₀ v₀ y = phiHat y := by
      dsimp only [B', phiHat]
      rw [B.ofLe_invariantPotentialOn_eq hr'1 hr'r hW₀_open hv₀_unit_W₀ hv₀_sm_W₀ hy,
        BargmannForm.invariantPotentialOn_def, BargmannForm.invariantPotentialOn_def,
        hrep_eq, covectorAt_congr_at hrep_eq]
    have hvHat_eq : B'.invariantVectorFieldOn W₀ v₀ y = vHat y := by
      dsimp only [B', vHat]
      rw [B.ofLe_invariantVectorFieldOn_eq hr'1 hr'r hW₀_open hv₀_unit_W₀ hv₀_sm_W₀ hy,
        BargmannForm.invariantVectorFieldOn_def, BargmannForm.invariantVectorFieldOn_def,
        covectorAt_congr_at hrep_eq]
    rw [B'.invariantPotentialOn_typeIGauge χ hχ_glob W₀ v₀ y]
    rw [GalileiManifold.ofLe_spaceMetric, hphi_eq, hvHat_eq]
    have hχ_ev : χ =ᶠ[𝓝 y] χ_tilde ∘ ψ :=
      Filter.eventuallyEq_of_mem (hW₀_open.mem_nhds hy) fun z hz ↦ hχ_eq z hz
    have hψ_at : MDifferentiableAt I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ y :=
      ((hψcd.mono hU_pre_frob).contMDiffAt
        (hU_pre_open.mem_nhds hy_pre)).mdifferentiableAt (by simp)
    have hχt_at : DifferentiableAt ℝ χ_tilde (ψ y) :=
      (hχt_cd.differentiableOn (by exact_mod_cast ne_of_gt (lt_of_lt_of_le zero_lt_one hm1))
        (ψ y) hψy_W).differentiableAt (hW_hj.mem_nhds hψy_W)
    have hmf_χ : mfderiv I 𝓘(ℝ) χ y =
        (fderiv ℝ χ_tilde (ψ y)).comp (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ y) := by
      rw [hχ_ev.mfderiv_eq]
      exact (hχt_at.hasFDerivAt.hasMFDerivAt.comp y hψ_at.hasMFDerivAt).mfderiv
    set t := (ψ y).1
    set x := (ψ y).2
    let p : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun a ↦ fderiv ℝ (fun z ↦ χ_tilde (t, z)) x (EuclideanSpace.single a 1))
    let dtΨ : TangentSpace I y →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).comp
        (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ y)
    let η_p : TangentSpace I y →L[ℝ] ℝ :=
      ∑ a : Fin n, (p.ofLp a) •
        (((EuclideanSpace.proj a).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))).comp
          (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ y))
    have hdχ_decomp : covectorAt (mextDeriv (RoughForm.ofFunction I χ)) y =
        deriv (fun s ↦ χ_tilde (s, x)) t • dtΨ + η_p := by
      ext u
      rw [covectorAt_apply, mextDeriv_ofFunction_apply]
      have h1 : mfderiv I 𝓘(ℝ) χ y u =
          fderiv ℝ χ_tilde (t, x) (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ y u) :=
        congrArg (fun L : TangentSpace I y →L[ℝ] ℝ ↦ L u) hmf_χ
      rw [h1]
      set w : ℝ × EuclideanSpace ℝ (Fin n) :=
        mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ y u
      have hw : w = w.1 • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) +
          ∑ a : Fin n, w.2.ofLp a • ((0 : ℝ), EuclideanSpace.single a 1) := by
        ext i
        · simp [Prod.fst_sum]
        · simp [Prod.snd_sum, EuclideanSpace.single, Pi.single_apply]
      have ht_deriv : fderiv ℝ χ_tilde (t, x) (1, 0) = deriv (fun s ↦ χ_tilde (s, x)) t := by
        have hcomp := hχt_at.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)
        have hder : HasDerivAt (fun s : ℝ ↦ χ_tilde (s, x)) (fderiv ℝ χ_tilde (t, x) (1, 0)) t :=
          hcomp.hasDerivAt
        exact hder.deriv.symm
      have hx_deriv : ∀ a : Fin n,
          fderiv ℝ χ_tilde (t, x) (0, EuclideanSpace.single a 1) = p.ofLp a := fun a ↦ by
        have hcomp := hχt_at.hasFDerivAt.comp x
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
        have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
          L (EuclideanSpace.single a 1)) hcomp.fderiv
        simpa [p, Function.comp_def] using h2.symm
      conv_lhs => rw [hw, map_add, map_sum]
      simp only [map_smul, smul_eq_mul, ht_deriv, hx_deriv, add_apply, smul_apply, sum_apply,
        dtΨ, η_p]
      have hf1 : (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n)) ∘L
          mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ y) u = w.1 := rfl
      have hf2 : ∀ a : Fin n,
          (((EuclideanSpace.proj a).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))).comp
            (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ y)) u = w.2.ofLp a := fun _ ↦ rfl
      simp only [hf1, hf2, mul_comm]
    have hdt_eq : ∀ u : TangentSpace I y,
        mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).1)) y ![u] = dtΨ u := fun u ↦ by
      rw [mextDeriv_ofFunction_apply]
      have hcomp :=
        ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).hasMFDerivAt.comp y
          hψ_at.hasMFDerivAt).mfderiv
      exact congrArg (fun L : TangentSpace I y →L[ℝ] ℝ ↦ L u) hcomp
    have hdt_vHat : f y * dtΨ (vHat y) = 1 := by
      have hv1 : G.clockForm y ![vHat y] = 1 :=
        B.isUnitTimelikeOn_invariantVectorFieldOn hv₀_unit y hy_pre
      rw [hτeq y hy_pre.1.1.1, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        hdt_eq (vHat y)] at hv1
      exact hv1
    have hmet_dt : ∀ γ : TangentSpace I y →L[ℝ] ℝ, G.spaceMetric y dtΨ γ = 0 := fun γ ↦ by
      have hτcov : covectorAt G.clockForm y = f y • dtΨ := by
        ext u
        rw [covectorAt_apply, hτeq y hy_pre.1.1.1, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul, hdt_eq u]
        rfl
      have h0 := G.spaceMetric_clockForm y γ
      rw [hτcov, map_smul, smul_apply, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hfne y hy_pre.1.1.1)
    have hmet_dt_right : ∀ γ : TangentSpace I y →L[ℝ] ℝ, G.spaceMetric y γ dtΨ = 0 := fun γ ↦ by
      rw [G.spaceMetric_symm, hmet_dt]
    have hdχ_vHat : mextDeriv (RoughForm.ofFunction I χ) y ![vHat y] =
        deriv (fun s ↦ χ_tilde (s, x)) t * dtΨ (vHat y) + η_p (vHat y) := by
      rw [← covectorAt_apply, hdχ_decomp]; rfl
    have hmet_dχ : G.spaceMetric y
        (covectorAt (mextDeriv (RoughForm.ofFunction I χ)) y)
        (covectorAt (mextDeriv (RoughForm.ofFunction I χ)) y) =
        G.spaceMetric y η_p η_p := by
      rw [hdχ_decomp]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hmet_dt, hmet_dt_right,
        mul_zero, zero_add, add_zero]
    rw [hdχ_vHat, hmet_dχ]
    apply mul_left_cancel₀ (hfne y hy_pre.1.1.1)
    rw [mul_zero]
    have hpde_eq := (hPDE t x hψy_W).2
    have hH_val : H_prod (t, x, p) =
        (1 / 2 : ℝ) * f y * G.spaceMetric y η_p η_p + f y * η_p (vHat y) + f y * phiHat y := by
      dsimp only [H_prod, H_coord, frobeniusTypeIHamiltonian]
      have htx_eq : (t, x) = ψ y := Prod.ext rfl rfl
      have hΦtx : Φ (t, x) = y := by rw [htx_eq, hΦψy]
      let F_pt (z : M) : ℝ :=
        let η_z : TangentSpace I z →L[ℝ] ℝ :=
          ∑ a : Fin n, (p.ofLp a) •
            (((EuclideanSpace.proj a).comp
              (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))).comp
              (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ z))
        (1 / 2 : ℝ) * f z * G.spaceMetric z η_z η_z + f z * η_z (vHat z) + f z * phiHat z
      change F_pt (Φ (t, x)) = F_pt y
      rw [hΦtx]
    rw [hH_val] at hpde_eq
    have hmul_lhs : f y *
        (phiHat y + (deriv (fun s ↦ χ_tilde (s, x)) t * dtΨ (vHat y) + η_p (vHat y)) +
          (1 / 2 : ℝ) * G.spaceMetric y η_p η_p) =
        deriv (fun s ↦ χ_tilde (s, x)) t * (f y * dtΨ (vHat y)) +
          ((1 / 2 : ℝ) * f y * G.spaceMetric y η_p η_p + f y * η_p (vHat y) +
            f y * phiHat y) := by
      ring
    rw [hmul_lhs, hdt_vHat, mul_one, hpde_eq]
  have hv₀_W₀ : G'.IsUnitTimelikeOn v₀ W₀ :=
    (G.isUnitTimelikeOn_ofLe _ _ _ _).mpr hv₀_unit_W₀
  let v := B_new.invariantVectorFieldOn W₀ v₀
  have hv_unit : G'.IsUnitTimelikeOn v W₀ :=
    B_new.isUnitTimelikeOn_invariantVectorFieldOn hv₀_W₀
  have hv_sm : ContMDiffOn I I.tangent r' (fun y ↦ (v y : TangentBundle I M)) W₀ :=
    B_new.contMDiffOn_invariantVectorFieldOn hW₀_open hv₀_W₀
      (hv₀_sm_W₀.of_le (WithTop.coe_le_coe.mpr hr'r))
  refine ⟨W₀, χ, hχ_glob, v, hW₀_open, hx₀W₀, hv_unit, hv_sm, fun y hy ↦ ?_⟩
  rw [B_new.rep_invariantVectorFieldOn_eq hW₀_open hv₀_W₀
    (hv₀_sm_W₀.of_le (WithTop.coe_le_coe.mpr hr'r)) hy, hphi_zero y hy, zero_smul]

/-- **Closure corollary of Theorem 1 in the Type I case** (Section 4.1):
around any point `x₀`, there exist an open neighborhood `W₀` and a `C^{r'}` unit timelike vector
field `v` on `W₀` such that the original local representative `ã` with respect to `v` is closed
(`dã = 0`) on `W₀`. -/
theorem thm_Bargmann_gauge_v_0_typeI_closed [T2Space M] [IsManifold I ∞ M]
    [BoundarylessManifold I M]
    {G : GalileiManifold I M (r + 1) n} (htt : G.IsTwistlessTorsional)
    (B : BargmannForm G) (hr : 3 ≤ r) (x₀ : M) :
    let r' := r - 2
    have hr'1 : 1 ≤ r' := (three_le_reg_arith hr).1
    have hr'r : r' ≤ r := (three_le_reg_arith hr).2.1
    ∃ (W₀ : Set M) (v : ∀ y : M, TangentSpace I y),
      IsOpen W₀ ∧ x₀ ∈ W₀ ∧
      (G.ofLe (by
        have h1 : (1 : ℕ∞) + 1 ≤ r' + 1 := add_le_add_left hr'1 1
        simpa [one_add_one_eq_two] using h1) (add_le_add_left hr'r 1)).IsUnitTimelikeOn v W₀ ∧
      ContMDiffOn I I.tangent r' (fun y ↦ (v y : TangentBundle I M)) W₀ ∧
      ∀ y ∈ W₀, mextDeriv ((B.ofLe hr'1 hr'r).rep W₀ v) y = 0 := by
  intro r' hr'1 hr'r
  obtain ⟨W₀, χ, hχ, v, hW₀, hx₀W₀, hv_unit, hv_sm, hrep0⟩ :=
    thm_Bargmann_gauge_v_0_typeI htt B hr x₀
  refine ⟨W₀, v, hW₀, hx₀W₀, hv_unit, hv_sm, fun y hy ↦ ?_⟩
  have hev : ∀ᶠ z in 𝓝 y, (B.ofLe hr'1 hr'r).rep W₀ v z =
      (-mextDeriv (RoughForm.ofFunction I χ)) z := by
    filter_upwards [hW₀.mem_nhds hy] with z hz
    have h0 := hrep0 z hz
    rw [BargmannForm.typeIGauge_rep, Pi.add_apply] at h0
    exact eq_neg_of_add_eq_zero_left h0
  rw [mextDeriv_congr_of_eventuallyEq hev, mextDeriv_neg]
  have h2le : (2 : ℕ∞) ≤ r' + 1 := by
    have h1 : (1 : ℕ∞) + 1 ≤ r' + 1 := add_le_add_left hr'1 1
    simpa [one_add_one_eq_two] using h1
  have hχ2 : IsSmoothForm I 2 (RoughForm.ofFunction I χ) :=
    ((isSmoothForm_ofFunction_iff (n := r' + 1) (f := χ)).mpr hχ).of_le
      (WithTop.coe_le_coe.mpr h2le)
  rw [mextDeriv_mextDeriv _ ((isSmoothBundleForm_def 2 _).mpr ((isSmoothForm_def 2 _).mp hχ2))]
  simp

/-- **Equivalence between vanishing Bargmann representative and vanishing invariant potential**
(Section 4.1):
for any unit timelike vector field `v` on `U` and `x ∈ U`, the local representative `a_v(x)`
vanishes if and only if `v(x) = v̂(x)` and `φ̂(x) = 0`. -/
theorem BargmannForm.rep_eq_zero_iff_eq_invariantVectorFieldOn_and_potential_zero
    {G : GalileiManifold I M (r + 1) n} (B : BargmannForm G)
    {U : Set M} {v : ∀ y : M, TangentSpace I y} (hv : G.IsUnitTimelikeOn v U)
    {x : M} (hx : x ∈ U) :
    B.rep U v x = 0 ↔ v x = B.invariantVectorFieldOn U v x ∧ B.invariantPotentialOn U v x = 0 := by
  constructor
  · intro h0
    have hcov0 : covectorAt (B.rep U v) x = 0 := by
      ext w; rw [covectorAt_apply, h0]; rfl
    refine ⟨?_, ?_⟩
    · rw [BargmannForm.invariantVectorFieldOn_def, hcov0, G.sharp_zero, add_zero]
    · rw [BargmannForm.invariantPotentialOn_def, hcov0, h0]
      simp
  · rintro ⟨hv_eq, hphi0⟩
    rw [BargmannForm.invariantVectorFieldOn_def] at hv_eq
    have hsharp0 : G.sharp x (covectorAt (B.rep U v) x) = 0 := by
      simpa using congrArg (fun u ↦ -v x + u) hv_eq.symm
    have hmet0 : G.spaceMetric x (covectorAt (B.rep U v) x) (covectorAt (B.rep U v) x) = 0 := by
      rw [← G.apply_sharp, hsharp0, map_zero]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (G.spaceMetric_ker_eq_span_clockForm x _ hmet0)
    have hc0 : c = 0 := by
      rw [BargmannForm.invariantPotentialOn_def, hmet0, mul_zero, add_zero,
        ← covectorAt_apply, ← hc, smul_apply, covectorAt_apply,
        hv x hx, smul_eq_mul, mul_one] at hphi0
      exact hphi0
    have hcov0 : covectorAt (B.rep U v) x = 0 := by
      rw [← hc, hc0, zero_smul]
    ext w
    have hw : w = ![w 0] := by ext i; fin_cases i; rfl
    rw [hw, ← covectorAt_apply, hcov0]
    rfl

end TypeIGaugeFixing

end Papers.arxiv_2402_05105
