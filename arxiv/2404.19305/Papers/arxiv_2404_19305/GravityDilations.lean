module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "Species of structure
   and physical dimensions", arXiv:2404.19305 (v1), https://arxiv.org/abs/2404.19305v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2404_19305.GravitySymmetries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dilation Isomorphisms and Similarity Automorphisms of Newtonian Gravity

Formalizes Section 5.2 (`sec:NGIA`, lines 1426–1515, equations `eomnorm` and `lineinv`) of
Schmidt's *Species of structure and physical dimensions* (`SSPDRevision.tex`, `arXiv:2404.19305v1`)
under standard Lean axioms. The Bourbaki species of structure `ΣN` is formalized in
`Papers.arxiv_2404_19305.GravitySpecies`.

## Main declarations

* `Papers.arxiv_2404_19305.dilateSpaceMetric`, `Papers.arxiv_2404_19305.dilateTimeMetric`,
  `Papers.arxiv_2404_19305.dilateMass`, `Papers.arxiv_2404_19305.dilateGamma`,
  `Papers.arxiv_2404_19305.eomnorm_dilateIso`,
  `Papers.arxiv_2404_19305.satisfiesGravAxiom_dilateIso_iff`,
  `Papers.arxiv_2404_19305.dilateModel`, and
  `Papers.arxiv_2404_19305.dilateModel_gravitationalConstant`: dilation isomorphisms mapping
  `Γ ↦ λ³ τ⁻² μ⁻¹ Γ`.
* `Papers.arxiv_2404_19305.simTransformExp`,
  `Papers.arxiv_2404_19305.similarity_automorphism_iff_lineinv`,
  `Papers.arxiv_2404_19305.kepler_third_law_similarity`,
  `Papers.arxiv_2404_19305.satisfiesGravAxiom_equalMassCircularOrbit`,
  `Papers.arxiv_2404_19305.kepler_third_law_nonvacuous_witness`, and
  `Papers.arxiv_2404_19305.pure_mass_dilation_not_automorphism`: similarity automorphisms
  (`λ³ τ⁻² μ⁻¹ = 1`), Kepler's third law with explicit non-vacuity witness, and exclusion of pure
  mass dilations `(1, 1, μ)` (`μ ≠ 1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_19305

universe u

open Module TensorProduct FiniteDimensional Filter Topology

/-! ### Positive dilation isomorphisms `(λ, τ, μ)` (`L1431–1465`) -/

section DilationIsomorphisms
variable {ℒ 𝒯 ℳ : Type u} [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯]
  [AddCommGroup ℳ] [Module ℝ ℳ] {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
  {V A T mathsfT Particles : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]

/-- Rescaling a `d`-dimensional Euclidean space by `c : PosReal` scales its inner product by
`c²`. -/
def dilateEuclideanSpace {d : ℕ} {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℝ 𝒱] {P𝒱 : Set 𝒱}
    {W : Type*} [AddCommGroup W] [Module ℝ W] (E : DimEuclideanSpace d P𝒱 W) (c : PosReal) :
    DimEuclideanSpace d P𝒱 W where
  posRay_𝒱 := E.posRay_𝒱
  finrank_V := E.finrank_V
  inner := (c.1 ^ 2) • E.inner
  inner_symm v₁ v₂ := by simp [E.inner_symm]
  inner_self_mem v hv := (isOneDimPosRay_tensorPos E.posRay_𝒱 E.posRay_𝒱).smul_mem
    (sq_pos_of_pos c.2) (E.inner_self_mem v hv)

@[simp] theorem dilateEuclideanSpace_posRay_𝒱 {d : ℕ} {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℝ 𝒱]
    {P𝒱 : Set 𝒱} {W : Type*} [AddCommGroup W] [Module ℝ W] (E : DimEuclideanSpace d P𝒱 W)
    (c : PosReal) : (dilateEuclideanSpace E c).posRay_𝒱 = E.posRay_𝒱 := by
  unfold dilateEuclideanSpace; rfl

@[simp] theorem dilateEuclideanSpace_finrank_V {d : ℕ} {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℝ 𝒱]
    {P𝒱 : Set 𝒱} {W : Type*} [AddCommGroup W] [Module ℝ W] (E : DimEuclideanSpace d P𝒱 W)
    (c : PosReal) : (dilateEuclideanSpace E c).finrank_V = E.finrank_V := by
  unfold dilateEuclideanSpace; rfl

@[simp] theorem dilateEuclideanSpace_inner {d : ℕ} {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℝ 𝒱]
    {P𝒱 : Set 𝒱} {W : Type*} [AddCommGroup W] [Module ℝ W] (E : DimEuclideanSpace d P𝒱 W)
    (c : PosReal) (v₁ v₂ : W) :
    (dilateEuclideanSpace E c).inner v₁ v₂ = (c.1 ^ 2) • E.inner v₁ v₂ := by
  unfold dilateEuclideanSpace; rfl

theorem dimNorm_dilateEuclideanSpace {d : ℕ} {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℝ 𝒱]
    {P𝒱 : Set 𝒱} {W : Type*} [AddCommGroup W] [Module ℝ W] (E : DimEuclideanSpace d P𝒱 W)
    (c : PosReal) (v : W) : (dilateEuclideanSpace E c).dimNorm v = c.1 • E.dimNorm v := by
  by_cases hv : v = 0; · simp [hv]
  rw [(dilateEuclideanSpace E c).dimNorm_of_ne_zero hv]
  refine sqrtQuantity_eq_of_tmul_self E.posRay_𝒱 ((dilateEuclideanSpace E c).inner_self_mem v hv)
    (E.posRay_𝒱.smul_mem c.2 (E.dimNorm_mem_pos hv)) ?_
  rw [smul_tmul_smul, ← sq, E.dimNorm_tmul_self]; rfl

/-- Spatial metric rescaled by length factor `λ > 0`: `⟨·, ·⟩_V^f = λ² ⟨·, ·⟩_V` (`L1443`). -/
abbrev dilateSpaceMetric (EV : ThreeDimEuclideanSpace Pℒ V) (lam : PosReal) :
    ThreeDimEuclideanSpace Pℒ V := dilateEuclideanSpace EV lam

/-- Temporal metric rescaled by time factor `τ > 0`: `⟨·, ·⟩_T^f = τ² ⟨·, ·⟩_T` (`L1442`). -/
abbrev dilateTimeMetric (ET : OneDimEuclideanSpace P𝒯 T) (tau : PosReal) :
    OneDimEuclideanSpace P𝒯 T := dilateEuclideanSpace ET tau

/-- Mass function rescaled by mass factor `μ > 0`: `m^f(p) = μ • m(p)` (`L1439–1440`). -/
def dilateMass (hPℳ : IsOneDimPosRay Pℳ) (mass : Particles → {m : ℳ // m ∈ Pℳ})
    (mu : PosReal) : Particles → {m : ℳ // m ∈ Pℳ} :=
  fun p ↦ ⟨mu.1 • (mass p).1, hPℳ.smul_mem mu.2 (mass p).2⟩

theorem dilateMass_def (hPℳ : IsOneDimPosRay Pℳ) (mass : Particles → {m : ℳ // m ∈ Pℳ})
    (mu : PosReal) :
    dilateMass hPℳ mass mu = fun p ↦ ⟨mu.1 • (mass p).1, hPℳ.smul_mem mu.2 (mass p).2⟩ := by
  unfold dilateMass; rfl

@[simp] theorem dilateMass_apply (hPℳ : IsOneDimPosRay Pℳ) (mass : Particles → {m : ℳ // m ∈ Pℳ})
    (mu : PosReal) (p : Particles) :
    (dilateMass hPℳ mass mu p).1 = mu.1 • (mass p).1 := by
  unfold dilateMass; rfl

theorem dilateMass_bijective (hPℳ : IsOneDimPosRay Pℳ) (mass : Particles → {m : ℳ // m ∈ Pℳ})
    (hm_bij : Function.Bijective mass) (mu : PosReal) :
    Function.Bijective (dilateMass hPℳ mass mu) := by
  have hsmul : Function.Bijective
      (fun m : {m : ℳ // m ∈ Pℳ} ↦ (⟨mu.1 • m.1, hPℳ.smul_mem mu.2 m.2⟩ :
        {m : ℳ // m ∈ Pℳ})) :=
    ⟨fun a b hab ↦ Subtype.ext (smul_right_injective ℳ mu.2.ne' (congrArg Subtype.val hab)),
      fun b ↦ ⟨⟨mu.1⁻¹ • b.1, hPℳ.smul_mem (inv_pos.mpr mu.2) b.2⟩,
        Subtype.ext (by simp [smul_smul, mu.2.ne'])⟩⟩
  exact hsmul.comp hm_bij

/-- Transformed gravitational constant `Γ^f = λ³ τ⁻² μ⁻¹ Γ` (`L1458`). -/
noncomputable def dilateGamma (lam tau mu : PosReal)
    (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim) :
    derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim :=
  (lam.1 ^ 3 * tau.1 ^ (-2 : ℤ) * mu.1 ^ (-1 : ℤ)) • Γ

theorem dilateGamma_def (lam tau mu : PosReal)
    (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim) :
    dilateGamma lam tau mu Γ = (lam.1 ^ 3 * tau.1 ^ (-2 : ℤ) * mu.1 ^ (-1 : ℤ)) • Γ := by
  unfold dilateGamma; rfl

theorem dilateGamma_mem_derivedPos (hPℒ : IsOneDimPosRay Pℒ) (hP𝒯 : IsOneDimPosRay P𝒯)
    (hPℳ : IsOneDimPosRay Pℳ) (lam tau mu : PosReal)
    {Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim}
    (hΓ : Γ ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) gammaDim) :
    dilateGamma lam tau mu Γ ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) gammaDim :=
  (isOneDimPosRay_derivedPos (isOneDimPosRay_mechPos hPℒ hP𝒯 hPℳ) gammaDim).smul_mem
    (mul_pos (mul_pos (pow_pos lam.2 3) (zpow_pos tau.2 (-2))) (zpow_pos mu.2 (-1))) hΓ

theorem unitTimeVec_dilateTimeMetric (ET : OneDimEuclideanSpace P𝒯 T) {PT : Set T}
    (hPT : IsOneDimPosRay PT) {u𝒯 : 𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) (tau : PosReal) :
    unitTimeVec (dilateTimeMetric ET tau) hPT hu𝒯 = tau.1⁻¹ • unitTimeVec ET hPT hu𝒯 := by
  refine (unitTimeVec_eq_of_mem_of_dimNorm (dilateTimeMetric ET tau) hPT hu𝒯
    (hPT.smul_mem (inv_pos.mpr tau.2) (unitTimeVec_mem ET hPT hu𝒯)) ?_).symm
  rw [dimNorm_dilateEuclideanSpace, ET.dimNorm_smul, abs_of_pos (inv_pos.mpr tau.2),
    dimNorm_unitTimeVec, smul_smul, mul_inv_cancel₀ tau.2.ne', one_smul]

private lemma hasVelocityAt_dilateTimeMetric {W P_sp : Type*} [AddCommGroup W] [Module ℝ W]
    [AddTorsor W P_sp] (ET : OneDimEuclideanSpace P𝒯 T) {PT : Set T} (hPT : IsOneDimPosRay PT)
    (tau : PosReal) (x : mathsfT → P_sp) (t : mathsfT) (v : W ⊗[ℝ] Dual ℝ 𝒯) :
    HasVelocityAt (dilateTimeMetric ET tau) hPT x t v ↔ HasVelocityAt ET hPT x t (tau.1 • v) := by
  simp only [hasVelocityAt_def, unitTimeVec_dilateTimeMetric, smul_smul]
  refine forall₃_congr fun u𝒯 hu𝒯 φ ↦ ?_
  have h0 := hasDerivAt_smul_arg x t (unitTimeVec ET hPT hu𝒯) φ (inv_ne_zero tau.2.ne')
    (w := tau.1 * φ ((velUnitEquiv W ET.posRay_𝒱 hu𝒯).symm v))
  rw [inv_mul_cancel_left₀ tau.2.ne'] at h0
  simpa only [map_smul, smul_eq_mul, mul_comm tau.1⁻¹] using h0

private lemma velocity_dilateTimeMetric {W P_sp : Type*} [AddCommGroup W] [Module ℝ W]
    [AddTorsor W P_sp] (ET : OneDimEuclideanSpace P𝒯 T) {PT : Set T} (hPT : IsOneDimPosRay PT)
    (tau : PosReal) (x : mathsfT → P_sp) (t : mathsfT) :
    velocity (dilateTimeMetric ET tau) hPT x t = tau.1⁻¹ • velocity ET hPT x t := by
  classical
  by_cases hex : ∃ v, HasVelocityAt ET hPT x t v
  · obtain ⟨v, hv⟩ := hex; rw [hv.velocity_eq]
    exact ((hasVelocityAt_dilateTimeMetric ET hPT tau x t (tau.1⁻¹ • v)).mpr
      (by rwa [smul_smul, mul_inv_cancel₀ tau.2.ne', one_smul])).velocity_eq
  · rw [velocity_eq_zero_of_not_exists hex, smul_zero, velocity_eq_zero_of_not_exists]
    rintro ⟨v, hv⟩; exact hex ⟨tau.1 • v, (hasVelocityAt_dilateTimeMetric ET hPT tau x t v).mp hv⟩

/-- Scaling of `accelerationOf` under temporal metric dilation: factor `τ⁻²`. -/
theorem accelerationOf_dilateTimeMetric (ET : OneDimEuclideanSpace P𝒯 T) (tau : PosReal)
    (x : mathsfT → A) (t : mathsfT) :
    accelerationOf (dilateTimeMetric ET tau) x t =
      (tau.1 ^ (-2 : ℤ)) • accelerationOf ET x t := by
  obtain ⟨PT, hPT⟩ := exists_timeOrientation ET
  rw [← acceleration_eq_accelerationOf (dilateTimeMetric ET tau) hPT,
    ← acceleration_eq_accelerationOf ET hPT, acceleration_def, acceleration_def]
  have hvel : velocity (dilateTimeMetric ET tau) hPT x =
      fun s ↦ tau.1⁻¹ • velocity ET hPT x s :=
    funext fun s ↦ velocity_dilateTimeMetric ET hPT tau x s
  rw [hvel, velocity_dilateTimeMetric (P_sp := V ⊗[ℝ] Dual ℝ 𝒯) ET hPT tau,
    velocity_smul ET hPT (inv_ne_zero tau.2.ne'), smul_smul, map_smul, zpow_neg, zpow_two,
    mul_inv]

/-- Scaling of `gravSum` under metric and mass dilations `(λ, μ)`: factor `λ⁻³ μ`. -/
theorem gravSum_dilateMetric (EV : ThreeDimEuclideanSpace Pℒ V) (hP𝒯 : IsOneDimPosRay P𝒯)
    (hPℳ : IsOneDimPosRay Pℳ) (mass : Particles → {m : ℳ // m ∈ Pℳ}) (lam mu : PosReal)
    {N : ℕ} (P : Fin N → Particles) (x : Fin N → mathsfT → A) (t : mathsfT) (i : Fin N) :
    gravSum (dilateSpaceMetric EV lam) hP𝒯 hPℳ (dilateMass hPℳ mass mu) P x t i =
      (lam.1 ^ (-3 : ℤ) * mu.1) • gravSum EV hP𝒯 hPℳ mass P x t i := by
  classical
  have huℒ := EV.posRay_𝒱.nonempty.some_mem; have hu𝒯 := hP𝒯.nonempty.some_mem
  have huℳ := hPℳ.nonempty.some_mem
  rw [gravSum_eq_sum_units (dilateSpaceMetric EV lam) hP𝒯 hPℳ (dilateMass hPℳ mass mu)
      huℒ hu𝒯 huℳ,
    gravSum_eq_sum_units EV hP𝒯 hPℳ mass huℒ hu𝒯 huℳ, smul_tmul', Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : x j t = x i t
  · simp [hij]
  · simp only [hij, ↓reduceIte, dilateMass, dimNorm_dilateEuclideanSpace, rayRatio_smul_left,
      mul_zpow, smul_smul]
    congr 1; ring

/-- Scaling of `gravAcc` under dilation isomorphism `(λ, τ, μ)` with `Γ ↦ λ³ τ⁻² μ⁻¹ Γ`:
factor `τ⁻²`, matching `accelerationOf_dilateTimeMetric`. -/
theorem gravAcc_dilateIso (EV : ThreeDimEuclideanSpace Pℒ V) (hP𝒯 : IsOneDimPosRay P𝒯)
    (hPℳ : IsOneDimPosRay Pℳ) (mass : Particles → {m : ℳ // m ∈ Pℳ}) (lam tau mu : PosReal)
    (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim) {N : ℕ} (P : Fin N → Particles)
    (x : Fin N → mathsfT → A) (t : mathsfT) (i : Fin N) :
    gravAcc (dilateSpaceMetric EV lam) hP𝒯 hPℳ (dilateMass hPℳ mass mu)
        (dilateGamma lam tau mu Γ) P x t i =
      (tau.1 ^ (-2 : ℤ)) • gravAcc EV hP𝒯 hPℳ mass Γ P x t i := by
  unfold dilateGamma
  rw [gravAcc_smul_gamma, gravAcc_def, gravSum_dilateMetric, map_smul, smul_smul, ← gravAcc_def]
  congr 1; have hl := lam.2.ne'; have hm := mu.2.ne'
  rw [show (lam.1 ^ 3 * tau.1 ^ (-2 : ℤ) * mu.1 ^ (-1 : ℤ)) * (lam.1 ^ (-3 : ℤ) * mu.1) =
    (lam.1 ^ (3 : ℤ) * lam.1 ^ (-3 : ℤ)) * (mu.1 ^ (-1 : ℤ) * mu.1) * tau.1 ^ (-2 : ℤ) by
      norm_cast; ring]
  simp [zpow_neg, hl, hm]

private lemma dimNorm_tensorScalar_dilateSpace (EV : ThreeDimEuclideanSpace Pℒ V)
    {𝒰 : Type*} [AddCommGroup 𝒰] [Module ℝ 𝒰] {P𝒰 : Set 𝒰} (hP𝒰 : IsOneDimPosRay P𝒰)
    (lam : PosReal) (z : V ⊗[ℝ] 𝒰) :
    ((dilateSpaceMetric EV lam).tensorScalar hP𝒰).dimNorm z =
      lam.1 • (EV.tensorScalar hP𝒰).dimNorm z := by
  obtain ⟨u₀, hu₀⟩ := hP𝒰.nonempty; have : FiniteDimensional ℝ 𝒰 := hP𝒰.finiteDimensional
  let b := FiniteDimensional.basisSingleton Unit hP𝒰.finrank_eq_one u₀ (hP𝒰.ne_zero_of_mem hu₀)
  have hz : ∃ v : V, z = v ⊗ₜ u₀ := by
    refine TensorProduct.inductionOn z (fun v u ↦ ⟨b.coord () u • v, ?_⟩)
      (fun x y ⟨vx, hx⟩ ⟨vy, hy⟩ ↦ ⟨vx + vy, by rw [hx, hy, ← add_tmul]⟩)
    rw [smul_tmul]; congr 1; simpa [b] using (b.sum_repr u).symm
  obtain ⟨v, rfl⟩ := hz
  rw [DimEuclideanSpace.tensorScalar_dimNorm_tmul (hu := hu₀),
    DimEuclideanSpace.tensorScalar_dimNorm_tmul (hu := hu₀),
    dimNorm_dilateEuclideanSpace, smul_tmul']

/-- Norm transformations in `eomnorm` under `(λ, τ, μ)`: `ℓ_i(t)` scales by `λ τ⁻²` and `r_i(t)`
scales by `λ⁻² μ` (`L1454–1458`). -/
theorem eomnorm_dilateIso (EV : ThreeDimEuclideanSpace Pℒ V) (ET : OneDimEuclideanSpace P𝒯 T)
    (hPℳ : IsOneDimPosRay Pℳ) (mass : Particles → {m : ℳ // m ∈ Pℳ}) (lam tau mu : PosReal)
    {N : ℕ} (P : Fin N → Particles) (x : Fin N → mathsfT → A) (t : mathsfT) (i : Fin N) :
    accNorm (dilateSpaceMetric EV lam) (dilateTimeMetric ET tau) x t i =
        (lam.1 * tau.1 ^ (-2 : ℤ)) • accNorm EV ET x t i ∧
      gravSumNorm (dilateSpaceMetric EV lam) ET.posRay_𝒱 hPℳ (dilateMass hPℳ mass mu) P x t i =
        (lam.1 ^ (-2 : ℤ) * mu.1) • gravSumNorm EV ET.posRay_𝒱 hPℳ mass P x t i := by
  refine ⟨?_, ?_⟩
  · rw [accNorm_def, accNorm_def, accelerationOf_dilateTimeMetric,
      dimNorm_tensorScalar_dilateSpace, DimEuclideanSpace.dimNorm_smul,
      abs_of_pos (zpow_pos tau.2 (-2)), smul_smul]
  · rw [gravSumNorm_def, gravSumNorm_def, gravSum_dilateMetric, dimNorm_tensorScalar_dilateSpace,
      DimEuclideanSpace.dimNorm_smul, abs_of_pos (mul_pos (zpow_pos lam.2 (-3)) mu.2), smul_smul]
    congr 1; have hl := lam.2.ne'; rw [zpow_neg, zpow_neg]; field_simp [hl]

/-- **Dilation isomorphism invariance** (`L1431–1461`): `SatisfiesGravAxiom` is preserved by
every positive dilation `(λ, τ, μ)` upon transforming `(EV, ET, mass, Γ)` to
`(λ² EV, τ² ET, μ mass, λ³ τ⁻² μ⁻¹ Γ)`. -/
theorem satisfiesGravAxiom_dilateIso_iff (EV : ThreeDimEuclideanSpace Pℒ V)
    (ET : OneDimEuclideanSpace P𝒯 T) (hPℳ : IsOneDimPosRay Pℳ)
    (mass : Particles → {m : ℳ // m ∈ Pℳ}) (lam tau mu : PosReal)
    (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim)
    (exp : GravitationalExperiment Particles mathsfT A) :
    SatisfiesGravAxiom (dilateSpaceMetric EV lam) (dilateTimeMetric ET tau) hPℳ
        (dilateMass hPℳ mass mu) (dilateGamma lam tau mu Γ) exp ↔
      SatisfiesGravAxiom EV ET hPℳ mass Γ exp := by
  simp only [satisfiesGravAxiom_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall₂_congr fun t _ ↦ forall_congr' fun i ↦ ?_
  rw [accelerationOf_dilateTimeMetric, gravAcc_dilateIso]
  exact (smul_right_injective _ (zpow_ne_zero (-2) tau.2.ne')).eq_iff

/-- Isomorphic `NewtonianGravityModel` obtained by rescaling `(EV, ET, mass)` by `(λ, τ, μ)`. -/
def dilateModel (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (lam tau mu : PosReal) : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles where
  posRay_ℳ := M.posRay_ℳ; spaceMetric := dilateSpaceMetric M.spaceMetric lam
  timeMetric := dilateTimeMetric M.timeMetric tau; mass := dilateMass M.posRay_ℳ M.mass mu
  mass_bijective := dilateMass_bijective M.posRay_ℳ M.mass M.mass_bijective mu
  experiments := M.experiments
  axTN := by
    obtain ⟨Γ, hΓ, hax⟩ := M.axTN
    refine ⟨dilateGamma lam tau mu Γ, dilateGamma_mem_derivedPos M.spaceMetric.posRay_𝒱
      M.timeMetric.posRay_𝒱 M.posRay_ℳ lam tau mu hΓ, fun exp ↦ ?_⟩
    rw [hax exp, satisfiesGravAxiom_dilateIso_iff]

@[simp] theorem dilateModel_posRay_ℳ (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (lam tau mu : PosReal) : (dilateModel M lam tau mu).posRay_ℳ = M.posRay_ℳ := rfl

@[simp] theorem dilateModel_spaceMetric
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles) (lam tau mu : PosReal) :
    (dilateModel M lam tau mu).spaceMetric = dilateSpaceMetric M.spaceMetric lam := by
  unfold dilateModel; rfl

@[simp] theorem dilateModel_timeMetric (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (lam tau mu : PosReal) :
    (dilateModel M lam tau mu).timeMetric = dilateTimeMetric M.timeMetric tau := by
  unfold dilateModel; rfl

@[simp] theorem dilateModel_mass (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (lam tau mu : PosReal) :
    (dilateModel M lam tau mu).mass = dilateMass M.posRay_ℳ M.mass mu := by
  unfold dilateModel; rfl

@[simp] theorem dilateModel_experiments
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles) (lam tau mu : PosReal) :
    (dilateModel M lam tau mu).experiments = M.experiments := by
  unfold dilateModel; rfl

/-- Under a dilation isomorphism `(λ, τ, μ)`, the unique gravitational constant of `dilateModel`
is `λ³ τ⁻² μ⁻¹ Γ`. -/
theorem dilateModel_gravitationalConstant
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles) (lam tau mu : PosReal)
    {Γ Γ' : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim}
    (hΓ : Γ ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) gammaDim)
    (hax : ∀ exp, exp ∈ M.experiments ↔
      SatisfiesGravAxiom M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ exp)
    (hax' : ∀ exp, exp ∈ (dilateModel M lam tau mu).experiments ↔
      SatisfiesGravAxiom (dilateModel M lam tau mu).spaceMetric
        (dilateModel M lam tau mu).timeMetric (dilateModel M lam tau mu).posRay_ℳ
        (dilateModel M lam tau mu).mass Γ' exp) :
    Γ' = dilateGamma lam tau mu Γ := by
  refine (unique_gravitationalConstant (dilateModel M lam tau mu)
    (dilateGamma_mem_derivedPos M.spaceMetric.posRay_𝒱 M.timeMetric.posRay_𝒱 M.posRay_ℳ
      lam tau mu hΓ) (fun exp ↦ ?_) hax').symm
  simp only [dilateModel_experiments, dilateModel_spaceMetric, dilateModel_timeMetric,
    dilateModel_mass, hax exp, satisfiesGravAxiom_dilateIso_iff]

/-- **Dilated-unit invariance of the numerical value of `Γ`** (`L1463–1465`): under any
positive dilation `(λ, τ, μ)`, the numerical coordinate of `dilateGamma λ τ μ Γ` relative to the
dilated fundamental units `(λ uℒ, τ u𝒯, μ uℳ)` equals that of `Γ` relative to `(uℒ, u𝒯, uℳ)`. -/
theorem mechRayRatio_dilateGamma_dilatedUnits (hPℒ : IsOneDimPosRay Pℒ)
    (hP𝒯 : IsOneDimPosRay P𝒯) (hPℳ : IsOneDimPosRay Pℳ)
    {uℒ : ℒ} (huℒ : uℒ ∈ Pℒ) {u𝒯 : 𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) {uℳ : ℳ} (huℳ : uℳ ∈ Pℳ)
    (lam tau mu : PosReal) (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim) :
    mechRayRatio hPℒ hP𝒯 hPℳ (hPℒ.smul_mem lam.2 huℒ) (hP𝒯.smul_mem tau.2 hu𝒯)
      (hPℳ.smul_mem mu.2 huℳ) (dilateGamma lam tau mu Γ) =
      mechRayRatio hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ Γ := by
  unfold dilateGamma
  rw [show mechRayRatio hPℒ hP𝒯 hPℳ (hPℒ.smul_mem lam.2 huℒ) (hP𝒯.smul_mem tau.2 hu𝒯)
      (hPℳ.smul_mem mu.2 huℳ) ((lam.1 ^ 3 * tau.1 ^ (-2 : ℤ) * mu.1 ^ (-1 : ℤ)) • Γ) =
      (lam.1 ^ 3 * tau.1 ^ (-2 : ℤ) * mu.1 ^ (-1 : ℤ)) *
        mechRayRatio hPℒ hP𝒯 hPℳ (hPℒ.smul_mem lam.2 huℒ) (hP𝒯.smul_mem tau.2 hu𝒯)
          (hPℳ.smul_mem mu.2 huℳ) Γ from rayRatio_smul_left _ _ _ _,
    mechRayRatio_change_units hPℒ hP𝒯 hPℳ huℒ (hPℒ.smul_mem lam.2 huℒ)
      hu𝒯 (hP𝒯.smul_mem tau.2 hu𝒯) huℳ (hPℳ.smul_mem mu.2 huℳ) Γ]
  simp only [rayRatio_smul_left, rayRatio_self, mul_one, gammaDim_zero, gammaDim_one,
    gammaDim_two, zpow_ofNat]
  have hne : lam.1 ^ 3 * tau.1 ^ (-2 : ℤ) * mu.1 ^ (-1 : ℤ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 3 lam.2.ne') (zpow_ne_zero (-2) tau.2.ne'))
      (zpow_ne_zero (-1) mu.2.ne')
  exact mul_div_cancel₀ _ hne
end DilationIsomorphisms

/-! ### Similarity automorphisms, `lineinv`, Kepler's third law, and mass dilations -/

section SimilarityAutomorphisms
variable {ℒ 𝒯 ℳ : Type u} [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯]
  [AddCommGroup ℳ] [Module ℝ ℳ] {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
  {V A T mathsfT Particles : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]

/-- Positive affine dilation centered at `p₀ : P` with scale factor `c : PosReal`. -/
noncomputable def affineDilate {W P : Type*} [AddCommGroup W] [Module ℝ W] [AddTorsor W P]
    (p₀ : P) (c : PosReal) : P ≃ᵃ[ℝ] P where
  toFun p := (c.1 • (p -ᵥ p₀)) +ᵥ p₀
  invFun p := (c.1⁻¹ • (p -ᵥ p₀)) +ᵥ p₀
  left_inv p := by simp [smul_smul, c.2.ne']
  right_inv p := by simp [smul_smul, c.2.ne']
  linear := smulLinearEquiv c.2.ne'
  map_vadd' p v := by simp [vadd_vsub_assoc, smul_add, vadd_vadd]

@[simp] theorem affineDilate_apply {W P : Type*} [AddCommGroup W] [Module ℝ W] [AddTorsor W P]
    (p₀ : P) (c : PosReal) (p : P) : affineDilate p₀ c p = (c.1 • (p -ᵥ p₀)) +ᵥ p₀ := by
  unfold affineDilate; rfl

@[simp] theorem affineDilate_symm_apply {W P : Type*} [AddCommGroup W] [Module ℝ W]
    [AddTorsor W P] (p₀ : P) (c : PosReal) (p : P) :
    (affineDilate p₀ c).symm p = (c.1⁻¹ • (p -ᵥ p₀)) +ᵥ p₀ := by
  unfold affineDilate; rfl

@[simp] theorem affineDilate_linear_apply {W P : Type*} [AddCommGroup W] [Module ℝ W]
    [AddTorsor W P] (p₀ : P) (c : PosReal) (w : W) :
    (affineDilate p₀ c).linear w = c.1 • w := by
  unfold affineDilate; rfl

/-- Similarity action `(λ, τ, μ)` on a `GravitationalExperiment` fixing `(A₀, t₀)` (`L1471–1482`):
`P' i = m⁻¹(μ m(P i))`, `I' = (τ(· - t₀) + t₀) '' I`, and
`x' i t' = λ (x i (τ⁻¹(t' - t₀) + t₀) - A₀) + A₀`. -/
noncomputable def simTransformExp (hPℳ : IsOneDimPosRay Pℳ)
    (mass : Particles → {m : ℳ // m ∈ Pℳ}) (hm_bij : Function.Bijective mass)
    (A₀ : A) (t₀ : mathsfT) (lam tau mu : PosReal)
    (exp : GravitationalExperiment Particles mathsfT A) :
    GravitationalExperiment Particles mathsfT A where
  numParticles := exp.numParticles
  particles i := (Equiv.ofBijective mass hm_bij).symm
    ⟨mu.1 • (mass (exp.particles i)).1, hPℳ.smul_mem mu.2 (mass (exp.particles i)).2⟩
  timeDomain := (affineDilate t₀ tau) '' exp.timeDomain
  trajectory i t' :=
    affineDilate A₀ lam (exp.trajectory i ((affineDilate t₀ tau).symm t'))

@[simp] theorem simTransformExp_numParticles (hPℳ : IsOneDimPosRay Pℳ)
    (mass : Particles → {m : ℳ // m ∈ Pℳ}) (hm_bij : Function.Bijective mass)
    (A₀ : A) (t₀ : mathsfT) (lam tau mu : PosReal)
    (exp : GravitationalExperiment Particles mathsfT A) :
    (simTransformExp hPℳ mass hm_bij A₀ t₀ lam tau mu exp).numParticles = exp.numParticles := by
  unfold simTransformExp; rfl

theorem simTransformExp_def (hPℳ : IsOneDimPosRay Pℳ)
    (mass : Particles → {m : ℳ // m ∈ Pℳ}) (hm_bij : Function.Bijective mass)
    (A₀ : A) (t₀ : mathsfT) (lam tau mu : PosReal)
    (exp : GravitationalExperiment Particles mathsfT A) :
    simTransformExp hPℳ mass hm_bij A₀ t₀ lam tau mu exp =
      ⟨exp.numParticles,
        fun i ↦ (Equiv.ofBijective mass hm_bij).symm
          ⟨mu.1 • (mass (exp.particles i)).1, hPℳ.smul_mem mu.2 (mass (exp.particles i)).2⟩,
        (affineDilate t₀ tau) '' exp.timeDomain,
        fun i t' ↦ affineDilate A₀ lam (exp.trajectory i ((affineDilate t₀ tau).symm t'))⟩ := by
  unfold simTransformExp; rfl

@[simp] theorem simTransformExp_particles (hPℳ : IsOneDimPosRay Pℳ)
    (mass : Particles → {m : ℳ // m ∈ Pℳ}) (hm_bij : Function.Bijective mass)
    (A₀ : A) (t₀ : mathsfT) (lam tau mu : PosReal)
    (exp : GravitationalExperiment Particles mathsfT A) (i : Fin exp.numParticles) :
    (simTransformExp hPℳ mass hm_bij A₀ t₀ lam tau mu exp).particles
        (i.cast (simTransformExp_numParticles hPℳ mass hm_bij A₀ t₀ lam tau mu exp).symm) =
      (Equiv.ofBijective mass hm_bij).symm
        ⟨mu.1 • (mass (exp.particles i)).1, hPℳ.smul_mem mu.2 (mass (exp.particles i)).2⟩ := by
  unfold simTransformExp; rfl

@[simp] theorem simTransformExp_timeDomain (hPℳ : IsOneDimPosRay Pℳ)
    (mass : Particles → {m : ℳ // m ∈ Pℳ}) (hm_bij : Function.Bijective mass)
    (A₀ : A) (t₀ : mathsfT) (lam tau mu : PosReal)
    (exp : GravitationalExperiment Particles mathsfT A) :
    (simTransformExp hPℳ mass hm_bij A₀ t₀ lam tau mu exp).timeDomain =
      (affineDilate t₀ tau) '' exp.timeDomain := by
  unfold simTransformExp; rfl

@[simp] theorem simTransformExp_trajectory (hPℳ : IsOneDimPosRay Pℳ)
    (mass : Particles → {m : ℳ // m ∈ Pℳ}) (hm_bij : Function.Bijective mass)
    (A₀ : A) (t₀ : mathsfT) (lam tau mu : PosReal)
    (exp : GravitationalExperiment Particles mathsfT A)
    (i : Fin exp.numParticles) (t' : mathsfT) :
    (simTransformExp hPℳ mass hm_bij A₀ t₀ lam tau mu exp).trajectory
        (i.cast (simTransformExp_numParticles hPℳ mass hm_bij A₀ t₀ lam tau mu exp).symm) t' =
      affineDilate A₀ lam (exp.trajectory i ((affineDilate t₀ tau).symm t')) := by
  unfold simTransformExp; rfl

/-- Scaling of `accelerationOf` under `simTransformExp`: factor `λ τ⁻²` (`L1489`). -/
theorem accelerationOf_simTransformExp (ET : OneDimEuclideanSpace P𝒯 T) (A₀ : A) (t₀ : mathsfT)
    (lam tau : PosReal) (x : mathsfT → A) (t : mathsfT) :
    accelerationOf ET (fun t' ↦ affineDilate A₀ lam (x ((affineDilate t₀ tau).symm t')))
        (affineDilate t₀ tau t) =
      (lam.1 * tau.1 ^ (-2 : ℤ)) • accelerationOf ET x t := by
  rw [accelerationOf_map_spaceEquiv ET (affineDilate A₀ lam),
    accelerationOf_comp_timeAffine ET (affineDilate t₀ tau) tau.2.ne'
      (fun w ↦ affineDilate_linear_apply t₀ tau w)]
  have hmap : TensorProduct.map (affineDilate A₀ lam).linear.toLinearMap
      (LinearMap.id : intTensorPow 𝒯 (-2) →ₗ[ℝ] intTensorPow 𝒯 (-2)) =
      lam.1 • LinearMap.id := TensorProduct.ext' fun v q ↦ by simp [smul_tmul']
  change (TensorProduct.map (affineDilate A₀ lam).linear.toLinearMap LinearMap.id) _ = _
  rw [hmap, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]

private lemma gravAcc_simTransformExp_raw (EV : ThreeDimEuclideanSpace Pℒ V)
    (hP𝒯 : IsOneDimPosRay P𝒯) (hPℳ : IsOneDimPosRay Pℳ)
    (mass : Particles → {m : ℳ // m ∈ Pℳ}) (hm_bij : Function.Bijective mass) (A₀ : A)
    (t₀ : mathsfT) (lam tau mu : PosReal) (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim)
    {N : ℕ} (P : Fin N → Particles) (x : Fin N → mathsfT → A) (t : mathsfT) (i : Fin N) :
    gravAcc EV hP𝒯 hPℳ mass Γ
        (fun j ↦ (Equiv.ofBijective mass hm_bij).symm
          ⟨mu.1 • (mass (P j)).1, hPℳ.smul_mem mu.2 (mass (P j)).2⟩)
        (fun j t' ↦ affineDilate A₀ lam (x j ((affineDilate t₀ tau).symm t')))
        (affineDilate t₀ tau t) i =
      (lam.1 ^ (-2 : ℤ) * mu.1) • gravAcc EV hP𝒯 hPℳ mass Γ P x t i := by
  classical
  have huℒ := EV.posRay_𝒱.nonempty.some_mem; have hu𝒯 := hP𝒯.nonempty.some_mem
  have huℳ := hPℳ.nonempty.some_mem
  have hm_eq (j : Fin N) :
      (mass ((Equiv.ofBijective mass hm_bij).symm
        ⟨mu.1 • (mass (P j)).1, hPℳ.smul_mem mu.2 (mass (P j)).2⟩)).1 =
        mu.1 • (mass (P j)).1 :=
    congrArg Subtype.val ((Equiv.ofBijective mass hm_bij).apply_symm_apply _)
  have hsum : gravSum EV hP𝒯 hPℳ mass (fun j ↦ (Equiv.ofBijective mass hm_bij).symm
        ⟨mu.1 • (mass (P j)).1, hPℳ.smul_mem mu.2 (mass (P j)).2⟩)
        (fun j t' ↦ affineDilate A₀ lam (x j ((affineDilate t₀ tau).symm t')))
        (affineDilate t₀ tau t) i =
      (lam.1 ^ (-2 : ℤ) * mu.1) • gravSum EV hP𝒯 hPℳ mass P x t i := by
    rw [gravSum_eq_sum_units EV hP𝒯 hPℳ mass huℒ hu𝒯 huℳ,
      gravSum_eq_sum_units EV hP𝒯 hPℳ mass huℒ hu𝒯 huℳ, smul_tmul', Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [AffineEquiv.symm_apply_apply]
    by_cases hij : x j t = x i t
    · simp [hij]
    · have hij' : affineDilate A₀ lam (x j t) ≠ affineDilate A₀ lam (x i t) :=
        (affineDilate A₀ lam).injective.ne hij
      simp only [hij, hij', ↓reduceIte, affineEquiv_vsub, affineDilate_linear_apply, hm_eq j,
        EV.dimNorm_smul, abs_of_pos lam.2, rayRatio_smul_left, mul_zpow, smul_smul]
      congr 1; have hl := lam.2.ne'
      rw [show mu.1 * rayRatio hPℳ huℳ (mass (P j)).1 *
          (lam.1 ^ (-3 : ℤ) * rayRatio EV.posRay_𝒱 huℒ _ ^ (-3 : ℤ)) * lam.1 =
          (lam.1 ^ (-3 : ℤ) * lam.1) * mu.1 * (rayRatio hPℳ huℳ (mass (P j)).1 *
            rayRatio EV.posRay_𝒱 huℒ _ ^ (-3 : ℤ)) by ring,
        show lam.1 ^ (-3 : ℤ) * lam.1 = lam.1 ^ (-2 : ℤ) by
          rw [zpow_neg, zpow_neg]; field_simp [hl]]
  rw [gravAcc_def, gravAcc_def, hsum, map_smul]

/-- Scaling of `gravAcc` under `simTransformExp` with fixed `Γ`: factor `λ⁻² μ` (`L1490`). -/
theorem gravAcc_simTransformExp (EV : ThreeDimEuclideanSpace Pℒ V) (hP𝒯 : IsOneDimPosRay P𝒯)
    (hPℳ : IsOneDimPosRay Pℳ) (mass : Particles → {m : ℳ // m ∈ Pℳ})
    (hm_bij : Function.Bijective mass) (A₀ : A) (t₀ : mathsfT) (lam tau mu : PosReal)
    (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim) {N : ℕ} (P : Fin N → Particles)
    (I : Set mathsfT) (x : Fin N → mathsfT → A) (t : mathsfT) (i : Fin N) :
    gravAcc EV hP𝒯 hPℳ mass Γ
        (simTransformExp hPℳ mass hm_bij A₀ t₀ lam tau mu ⟨N, P, I, x⟩).particles
        (simTransformExp hPℳ mass hm_bij A₀ t₀ lam tau mu ⟨N, P, I, x⟩).trajectory
        (affineDilate t₀ tau t)
        (Fin.cast (simTransformExp_numParticles hPℳ mass hm_bij A₀ t₀ lam tau mu
          ⟨N, P, I, x⟩).symm i) =
      (lam.1 ^ (-2 : ℤ) * mu.1) • gravAcc EV hP𝒯 hPℳ mass Γ P x t i := by
  unfold simTransformExp; dsimp only
  exact gravAcc_simTransformExp_raw EV hP𝒯 hPℳ mass hm_bij A₀ t₀ lam tau mu Γ P x t i

/-- Equivalence `λ τ⁻² = λ⁻² μ ↔ λ³ τ⁻² μ⁻¹ = 1` (`lineinv`, L1493–1496). -/
theorem lineinv_iff (lam tau mu : PosReal) :
    lam.1 * tau.1 ^ (-2 : ℤ) = lam.1 ^ (-2 : ℤ) * mu.1 ↔
      lam.1 ^ 3 * tau.1 ^ (-2 : ℤ) * mu.1 ^ (-1 : ℤ) = 1 := by
  have hl := lam.2.ne'; have ht := tau.2.ne'; have hm := mu.2.ne'
  rw [zpow_neg, zpow_neg, zpow_neg, zpow_one]
  constructor <;> intro h <;> field_simp at h ⊢ <;> nlinarith [lam.2, tau.2, mu.2]

private lemma satisfiesGravAxiom_simTransformExp_equiv (EV : ThreeDimEuclideanSpace Pℒ V)
    (ET : OneDimEuclideanSpace P𝒯 T) (hPℳ : IsOneDimPosRay Pℳ)
    (mass : Particles → {m : ℳ // m ∈ Pℳ}) (hm_bij : Function.Bijective mass)
    (A₀ : A) (t₀ : mathsfT) (lam tau mu : PosReal)
    (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim) {N : ℕ} (P : Fin N → Particles)
    (I : Set mathsfT) (x : Fin N → mathsfT → A) :
    SatisfiesGravAxiom EV ET hPℳ mass Γ
        (simTransformExp hPℳ mass hm_bij A₀ t₀ lam tau mu ⟨N, P, I, x⟩) ↔
      1 < N ∧ IsOpenTimeInterval T I ∧
      (∀ i, IsContDiffTrajectoryOn T V (2 : WithTop ℕ∞) I (x i)) ∧
      (∀ t ∈ I, ∀ i j, i ≠ j → x i t ≠ x j t) ∧
      (∀ t ∈ I, ∀ i, (lam.1 * tau.1 ^ (-2 : ℤ)) • accelerationOf ET (x i) t =
        (lam.1 ^ (-2 : ℤ) * mu.1) • gravAcc EV ET.posRay_𝒱 hPℳ mass Γ P x t i) ∧
      IsMaximalCollisionFree T V I x := by
  unfold simTransformExp; dsimp only
  exact satisfiesGravAxiom_map_affineEquivs_iff EV ET hPℳ mass (affineDilate A₀ lam)
    (affineDilate t₀ tau) tau.2.ne' (fun w ↦ affineDilate_linear_apply t₀ tau w) Γ _ I x
    (forall₂_congr fun t _ ↦ forall_congr' fun i ↦ by
      rw [accelerationOf_simTransformExp ET A₀ t₀ lam tau (x i) t,
        gravAcc_simTransformExp_raw EV ET.posRay_𝒱 hPℳ mass hm_bij A₀ t₀ lam tau mu Γ P x t i])

/-- **`similarity_automorphism_iff_lineinv`** (`\label{lineinv}`, L1493–1496): a `(λ, τ, μ)`
similarity transformation preserves `M.experiments` iff `λ τ⁻² = λ⁻² μ`. -/
theorem similarity_automorphism_iff_lineinv
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (A₀ : A) (t₀ : mathsfT) (lam tau mu : PosReal) :
    (∀ exp, simTransformExp M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ lam tau mu exp ∈
        M.experiments ↔ exp ∈ M.experiments) ↔
      lam.1 * tau.1 ^ (-2 : ℤ) = lam.1 ^ (-2 : ℤ) * mu.1 := by
  obtain ⟨Γ, hΓ, hax⟩ := M.axTN
  constructor
  · intro haut
    obtain ⟨m₀, hm₀⟩ := M.posRay_ℳ.nonempty; obtain ⟨p₀, _⟩ := M.mass_bijective.2 ⟨m₀, hm₀⟩
    let exp0 := circularTwoBodyOrbit (A := A) (mathsfT := mathsfT)
      M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ p₀ p₀
    have hN : exp0.numParticles = 2 := circularTwoBodyOrbit_numParticles _ _ _ _ _ _ _
    have hsat0 : SatisfiesGravAxiom M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ exp0 :=
      satisfiesGravAxiom_circularTwoBodyOrbit M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ
        hΓ p₀ p₀
    have hsim0 : SatisfiesGravAxiom M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ
        (simTransformExp M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ lam tau mu
          ⟨exp0.numParticles, exp0.particles, exp0.timeDomain, exp0.trajectory⟩) :=
      (hax _).mp ((haut exp0).mpr ((hax exp0).mpr hsat0))
    rcases hexp : exp0 with ⟨N, P, I, x⟩; rw [hexp] at hN hsat0 hsim0; subst hN
    rw [satisfiesGravAxiom_simTransformExp_equiv] at hsim0
    rw [satisfiesGravAxiom_def] at hsat0
    obtain ⟨_, hopen, _, hcoll, heom, _⟩ := hsat0
    rw [isOpenTimeInterval_iff_of_orient
      (Classical.choose_spec (exists_timeOrientation M.timeMetric))] at hopen
    obtain ⟨⟨t₁, ht₁⟩, _⟩ := hopen
    have heq := hsim0.2.2.2.2.1 t₁ ht₁ 0; rw [heom t₁ ht₁ 0] at heq
    exact smul_left_injective ℝ (gravAcc_ne_zero_of_numParticles_two M.spaceMetric
      M.timeMetric.posRay_𝒱 M.posRay_ℳ M.mass hΓ P x t₁ (hcoll t₁ ht₁ 0 1 zero_ne_one) 0) heq
  · intro hline exp; rcases exp with ⟨N, P, I, x⟩
    rw [hax _, hax ⟨N, P, I, x⟩, satisfiesGravAxiom_simTransformExp_equiv, satisfiesGravAxiom_def]
    have hnz : lam.1 * tau.1 ^ (-2 : ℤ) ≠ 0 :=
      mul_ne_zero lam.2.ne' (zpow_ne_zero (-2) tau.2.ne')
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall₂_congr fun t _ ↦
      forall_congr' fun i ↦ ?_
    rw [← hline, (smul_right_injective _ hnz).eq_iff]

/-- Equivalent form of `similarity_automorphism_iff_lineinv`: `λ³ τ⁻² μ⁻¹ = 1` (`L1494`). -/
theorem similarity_automorphism_iff_dilate_eq_one
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (A₀ : A) (t₀ : mathsfT) (lam tau mu : PosReal) :
    (∀ exp, simTransformExp M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ lam tau mu exp ∈
        M.experiments ↔ exp ∈ M.experiments) ↔
      lam.1 ^ 3 * tau.1 ^ (-2 : ℤ) * mu.1 ^ (-1 : ℤ) = 1 :=
  (similarity_automorphism_iff_lineinv M A₀ t₀ lam tau mu).trans (lineinv_iff lam tau mu)

/-- For `μ = 1`, similarity preservation reduces to `λ³ = τ²` (`L1502`). -/
theorem similarity_mu_one_iff
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (A₀ : A) (t₀ : mathsfT) (lam tau : PosReal) :
    (∀ exp, simTransformExp M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ lam tau 1 exp ∈
        M.experiments ↔ exp ∈ M.experiments) ↔ lam.1 ^ 3 = tau.1 ^ 2 := by
  rw [similarity_automorphism_iff_dilate_eq_one]; have ht := tau.2.ne'
  simp only [Positive.val_one, one_zpow, zpow_neg, zpow_two]
  constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

/-- Equal-mass two-body circular orbit of radius `r` and angular frequency `ω` relative to
orthogonal equal-length basis `b` and time unit `u𝒯`. -/
noncomputable def equalMassCircularOrbit (ET : OneDimEuclideanSpace P𝒯 T) {u𝒯 : 𝒯}
    (hu𝒯 : u𝒯 ∈ P𝒯) (b : Basis (Fin 3) ℝ V) (p₀ : Particles) (o : A) (t₀ : mathsfT)
    (r ω : ℝ) : GravitationalExperiment Particles mathsfT A :=
  let hPT := Classical.choose_spec (exists_timeOrientation ET)
  ⟨2, ![p₀, p₀], Set.univ,
    fun i t ↦ (![r, -r] i • rotVec b (ω * tCoord ET hPT hu𝒯 t₀ t)) +ᵥ o⟩

@[simp] theorem equalMassCircularOrbit_numParticles (ET : OneDimEuclideanSpace P𝒯 T) {u𝒯 : 𝒯}
    (hu𝒯 : u𝒯 ∈ P𝒯) (b : Basis (Fin 3) ℝ V) (p₀ : Particles) (o : A) (t₀ : mathsfT)
    (r ω : ℝ) : (equalMassCircularOrbit ET hu𝒯 b p₀ o t₀ r ω).numParticles = 2 := by
  unfold equalMassCircularOrbit; rfl

/-- Every `equalMassCircularOrbit` satisfies `SatisfiesGravAxiom` whenever `0 < r` and
`4 * ω² * r³ = γ * μ₀` (`L1502–1503`), proving non-vacuity of `kepler_third_law_similarity`. -/
theorem satisfiesGravAxiom_equalMassCircularOrbit (EV : ThreeDimEuclideanSpace Pℒ V)
    (ET : OneDimEuclideanSpace P𝒯 T) (hPℳ : IsOneDimPosRay Pℳ)
    (mass : Particles → {m : ℳ // m ∈ Pℳ}) {uℒ : ℒ} (huℒ : uℒ ∈ Pℒ) {u𝒯 : 𝒯} (hu𝒯 : u𝒯 ∈ P𝒯)
    {uℳ : ℳ} (huℳ : uℳ ∈ Pℳ) (b : Basis (Fin 3) ℝ V)
    (horth : ∀ i j, i ≠ j → EV.inner (b i) (b j) = 0) (hnorm : ∀ i, EV.dimNorm (b i) = uℒ)
    {Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim} (p₀ : Particles) (o : A) (t₀ : mathsfT)
    {r ω : ℝ} (hr : 0 < r)
    (hkepler : 4 * ω ^ 2 * r ^ 3 =
      mechRayRatio EV.posRay_𝒱 ET.posRay_𝒱 hPℳ huℒ hu𝒯 huℳ Γ * rayRatio hPℳ huℳ (mass p₀).1) :
    SatisfiesGravAxiom EV ET hPℳ mass Γ (equalMassCircularOrbit ET hu𝒯 b p₀ o t₀ r ω) := by
  have : FiniteDimensional ℝ V := EV.finiteDimensional_of_pos (by decide)
  rw [satisfiesGravAxiom_def]; unfold equalMassCircularOrbit; dsimp only
  set hPT := Classical.choose_spec (exists_timeOrientation ET)
  let he := hPT.ne_zero_of_mem (unitTimeVec_mem ET hPT hu𝒯)
  let s := tCoord ET hPT hu𝒯 t₀
  have hnorm_rot := dimNorm_rotVec EV b huℒ horth hnorm
  set x : Fin 2 → mathsfT → A := fun i t ↦ (![r, -r] i • rotVec b (ω * s t)) +ᵥ o
  have hdiff10 (t : mathsfT) : x 1 t -ᵥ x 0 t = (-2 * r) • rotVec b (ω * s t) := by
    dsimp [x]; rw [vadd_vsub_vadd_cancel_right, ← sub_smul]; congr 1; ring
  have h10_ne (t : mathsfT) : x 1 t ≠ x 0 t := fun h ↦ by
    have hz : EV.dimNorm (x 1 t -ᵥ x 0 t) = 0 := by rw [h, vsub_self, EV.dimNorm_zero]
    rw [hdiff10 t, EV.dimNorm_smul, abs_of_neg (by linarith), hnorm_rot,
      show -(-2 * r) = 2 * r by ring] at hz
    rcases smul_eq_zero.mp hz with h0 | hu0
    · linarith
    · exact EV.posRay_𝒱.ne_zero_of_mem huℒ hu0
  have hcoll (t : mathsfT) (i j : Fin 2) (hij : i ≠ j) : x i t ≠ x j t := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h10_ne t |
      exact (h10_ne t).symm
  refine ⟨by decide, isOpenTimeInterval_univ mathsfT ET, fun i ↦ ?_, fun t _ ↦ hcoll t,
    fun t _ i ↦ ?_, isMaximalCollisionFree_univ T V x⟩
  · rw [isContDiffTrajectoryOn_iff ET.finrank_V t₀ o he b]
    have hcω : ContDiff ℝ (2 : WithTop ℕ∞) (fun τ : ℝ ↦ ω * τ) := contDiff_const.mul contDiff_id
    refine (ContDiff.contDiffOn (contDiff_pi.mpr fun k ↦ ((contDiff_const (c :=
      ![r, -r] i * b.equivFun (b 0) k)).mul (Real.contDiff_cos.comp hcω)).add ((contDiff_const (c :=
        ![r, -r] i * b.equivFun (b 1) k)).mul (Real.contDiff_sin.comp hcω)))).congr fun τ _ ↦ ?_
    ext k
    rw [vadd_vsub, tCoord_smul_vadd, rotVec_def]
    simp only [map_smul, map_add, Pi.smul_apply, Pi.add_apply, Function.comp_apply, smul_eq_mul]
    ring
  · have hPγ := isOneDimPosRay_derivedPos (isOneDimPosRay_mechPos EV.posRay_𝒱 ET.posRay_𝒱 hPℳ)
      gammaDim
    have huγ := mechUnitMonomial_mem EV.posRay_𝒱 ET.posRay_𝒱 hPℳ huℒ hu𝒯 huℳ gammaDim
    have hacc := acc_rotVec ET hPT hu𝒯 b o t₀ (![r, -r] i) ω t
    change accelerationOf ET (x i) t = _ at hacc
    rw [hacc, ← rayRatio_smul_right hPγ huγ Γ, gravAcc_eq_with_units EV ET.posRay_𝒱 hPℳ mass
      huℒ hu𝒯 huℳ _ ![p₀, p₀] x t i (fun j hj ↦ hcoll t j i hj),
      show Finset.univ.erase i = {1 - i} by fin_cases i <;> decide, Finset.sum_singleton]
    congr 1; have h2r : (2 * r) ≠ 0 := by linarith
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [show (1 - 0 : Fin 2) = 1 from rfl, hdiff10 t, EV.dimNorm_smul, abs_of_neg (by linarith),
        hnorm_rot, rayRatio_smul_left, rayRatio_self, mul_one, smul_smul, smul_smul]
      congr 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [zpow_neg, show -(-2 * r) = 2 * r by ring,
        show (2 * r : ℝ) ^ (3 : ℤ) = (2 * r) ^ 3 by norm_cast]
      field_simp [h2r]; linarith
    · rw [show (1 - 1 : Fin 2) = 0 from rfl, show x 0 t -ᵥ x 1 t = (2 * r) • rotVec b (ω * s t) by
        rw [← neg_vsub_eq_vsub_rev, hdiff10 t, ← neg_smul]; congr 1; ring,
        EV.dimNorm_smul, abs_of_pos (by linarith), hnorm_rot, rayRatio_smul_left, rayRatio_self,
        mul_one, smul_smul, smul_smul]
      congr 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [zpow_neg, show (2 * r : ℝ) ^ (3 : ℤ) = (2 * r) ^ 3 by norm_cast]
      field_simp [h2r]; linarith

/-- **Kepler's third law** (`L1502–1503`): for two equal-mass `N = 2` circular orbits of radii
`r₁` and `r₂ = λ r₁` with angular speeds `ω₁` and `ω₂ > 0` solving `SatisfiesGravAxiom`,
`(ω₁ / ω₂)² = λ³`. -/
theorem kepler_third_law_similarity (EV : ThreeDimEuclideanSpace Pℒ V)
    (ET : OneDimEuclideanSpace P𝒯 T) (hPℳ : IsOneDimPosRay Pℳ)
    (mass : Particles → {m : ℳ // m ∈ Pℳ}) {uℒ : ℒ} (huℒ : uℒ ∈ Pℒ) {u𝒯 : 𝒯} (hu𝒯 : u𝒯 ∈ P𝒯)
    (b₁ b₂ : Basis (Fin 3) ℝ V) (hnorm₁ : ∀ i, EV.dimNorm (b₁ i) = uℒ)
    (hnorm₂ : ∀ i, EV.dimNorm (b₂ i) = uℒ)
    {Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim} (p₀ : Particles) (o₁ o₂ : A)
    (t₀ : mathsfT) (lam : PosReal) {r₁ r₂ ω₁ ω₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₂ = lam.1 * r₁)
    (hω₂ : 0 < ω₂)
    (hsat₁ : SatisfiesGravAxiom EV ET hPℳ mass Γ
      (equalMassCircularOrbit ET hu𝒯 b₁ p₀ o₁ t₀ r₁ ω₁))
    (hsat₂ : SatisfiesGravAxiom EV ET hPℳ mass Γ
      (equalMassCircularOrbit ET hu𝒯 b₂ p₀ o₂ t₀ r₂ ω₂)) :
    (ω₁ / ω₂) ^ 2 = lam.1 ^ 3 := by
  obtain ⟨uℳ, huℳ⟩ := hPℳ.nonempty
  have hPγ := isOneDimPosRay_derivedPos (isOneDimPosRay_mechPos EV.posRay_𝒱 ET.posRay_𝒱 hPℳ)
    gammaDim
  have huγ := mechUnitMonomial_mem EV.posRay_𝒱 ET.posRay_𝒱 hPℳ huℒ hu𝒯 huℳ gammaDim
  let γ := mechRayRatio EV.posRay_𝒱 ET.posRay_𝒱 hPℳ huℒ hu𝒯 huℳ Γ
  let μ₀ := rayRatio hPℳ huℳ (mass p₀).1
  have hlaw (b : Basis (Fin 3) ℝ V) (hnorm : ∀ i, EV.dimNorm (b i) = uℒ) (o : A) (r ω : ℝ)
      (hr : 0 < r) (hsat : SatisfiesGravAxiom EV ET hPℳ mass Γ
        (equalMassCircularOrbit ET hu𝒯 b p₀ o t₀ r ω)) : 4 * ω ^ 2 * r ^ 3 = γ * μ₀ := by
    let hPT := Classical.choose_spec (exists_timeOrientation ET)
    have hacc := acc_rotVec ET hPT hu𝒯 b o t₀ (![r, -r] 0) ω t₀
    rw [satisfiesGravAxiom_def] at hsat
    unfold equalMassCircularOrbit at hsat; dsimp only at hsat
    have heom := (hsat.2.2.2.2.1 t₀ (Set.mem_univ t₀) 0).symm.trans hacc
    have hcoll10 := hsat.2.2.2.1 t₀ (Set.mem_univ t₀) 1 0 one_ne_zero
    rw [eq_comm, (rayRatio_smul_right hPγ huγ Γ).symm,
      gravAcc_eq_with_units EV ET.posRay_𝒱 hPℳ mass huℒ hu𝒯 huℳ γ ![p₀, p₀] _ t₀ 0
        (fun j hj ↦ by fin_cases j; exacts [absurd rfl hj, hcoll10]),
      show (Finset.univ.erase (0 : Fin 2)) = {1} by decide, Finset.sum_singleton] at heom
    simp only [tCoord_self, mul_zero, rotVec_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
      at heom
    have hdiff : ((-r) • b 0 +ᵥ o) -ᵥ (r • b 0 +ᵥ o) = (-2 * r) • b 0 := by
      rw [vadd_vsub_vadd_cancel_right, ← sub_smul]; congr 1; ring
    have hdn : EV.dimNorm ((-2 * r) • b 0) = (2 * r) • uℒ := by
      rw [EV.dimNorm_smul, abs_of_neg (by linarith), hnorm 0]; ring_nf
    rw [hdiff, hdn, rayRatio_smul_left, rayRatio_self, mul_one, smul_smul, smul_smul] at heom
    let eqv := rTensorUnitEquiv V (finrank_intTensorPow ET.posRay_𝒱.finrank_eq_one (-2))
      (zpowQuantity_ne_zero ET.posRay_𝒱.finrank_eq_one (ET.posRay_𝒱.ne_zero_of_mem hu𝒯) (-2))
    have hvec := smul_left_injective ℝ (b.ne_zero 0)
      (eqv.injective (by simp only [eqv, rTensorUnitEquiv_apply]; exact heom))
    have hr2 : (2 * r) ≠ 0 := by linarith
    rw [zpow_neg, show (2 * r : ℝ) ^ (3 : ℤ) = (2 * r) ^ 3 by norm_cast] at hvec
    have hmul : r * ω ^ 2 = γ * μ₀ / (4 * r ^ 2) := by
      have : -(r * ω ^ 2) = γ * (μ₀ * ((2 * r) ^ 3)⁻¹) * (-2 * r) := hvec
      field_simp at this ⊢; linarith
    field_simp at hmul ⊢; linarith
  have h1 := hlaw b₁ hnorm₁ o₁ r₁ ω₁ hr₁ hsat₁
  have h2 : 4 * ω₂ ^ 2 * lam.1 ^ 3 * r₁ ^ 3 = γ * μ₀ := by
    have h20 := hlaw b₂ hnorm₂ o₂ r₂ ω₂ (hr₂ ▸ mul_pos lam.2 hr₁) hsat₂
    rw [hr₂] at h20; linear_combination h20
  have hω : ω₁ ^ 2 = ω₂ ^ 2 * lam.1 ^ 3 :=
    mul_right_cancel₀ (pow_ne_zero 3 hr₁.ne') (by linarith)
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hω₂.ne'), mul_comm]; exact hω

/-- Action of a `(λ, τ, 1)` similarity transformation fixing `(A₀, t₀)` on an equal-mass
circular orbit centered at `(A₀, t₀)` scales radius by `λ` and angular speed by `τ⁻¹`. -/
theorem simTransformExp_equalMassCircularOrbit (ET : OneDimEuclideanSpace P𝒯 T)
    (hPℳ : IsOneDimPosRay Pℳ) (mass : Particles → {m : ℳ // m ∈ Pℳ})
    (hm_bij : Function.Bijective mass) {u𝒯 : 𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) (b : Basis (Fin 3) ℝ V)
    (p₀ : Particles) (A₀ : A) (t₀ : mathsfT) (lam tau : PosReal) (r ω : ℝ) :
    simTransformExp hPℳ mass hm_bij A₀ t₀ lam tau 1
        (equalMassCircularOrbit ET hu𝒯 b p₀ A₀ t₀ r ω) =
      equalMassCircularOrbit ET hu𝒯 b p₀ A₀ t₀ (lam.1 * r) (ω / tau.1) := by
  unfold simTransformExp equalMassCircularOrbit; dsimp only; congr 1
  · funext i; simp only [Positive.val_one, one_smul]; fin_cases i <;> simp
  · ext t'; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨(affineDilate t₀ tau).symm t', (affineDilate t₀ tau).apply_symm_apply t'⟩
  · let hPT := Classical.choose_spec (exists_timeOrientation ET)
    let he0 := hPT.ne_zero_of_mem (unitTimeVec_mem ET hPT hu𝒯)
    funext i t'
    have hs : coordOfNonzero ET.finrank_V he0 (((affineDilate t₀ tau).symm t') -ᵥ t₀) =
        tau.1⁻¹ * coordOfNonzero ET.finrank_V he0 (t' -ᵥ t₀) := by
      simp [affineDilate_symm_apply, vadd_vsub]
    simp only [affineDilate_apply, vadd_vsub, hs]
    rw [show ω * (tau.1⁻¹ * coordOfNonzero _ he0 (t' -ᵥ t₀)) =
      (ω / tau.1) * coordOfNonzero _ he0 (t' -ᵥ t₀) by ring]
    fin_cases i <;> simp [smul_smul]

/-- Concrete numerical non-vacuity witness for `kepler_third_law_similarity` on
`canonicalNewtonianGravityModel` with `r₁ = 1`, `r₂ = 4`, `λ = 4`, `ω₁ = 1/2`, `ω₂ = 1/16`,
giving `(ω₁ / ω₂)² = 64 = 4³`. -/
theorem kepler_third_law_nonvacuous_witness :
    let M := canonicalNewtonianGravityModel
    let hu : (1 : ℝ) ∈ posRay ℝ := mem_posRay_iff.mpr one_pos
    let b := Pi.basisFun ℝ (Fin 3)
    let p₀ : {m : ℝ // m ∈ posRay ℝ} := ⟨1, hu⟩
    let exp₁ := equalMassCircularOrbit M.timeMetric hu b p₀ 0 0 1 (1 / 2 : ℝ)
    let exp₂ := equalMassCircularOrbit M.timeMetric hu b p₀ 0 0 4 (1 / 16 : ℝ)
    exp₁ ∈ M.experiments ∧ exp₂ ∈ M.experiments ∧
      ((1 / 2 : ℝ) / (1 / 16 : ℝ)) ^ 2 = (4 : ℝ) ^ 3 := by
  intro M hu b p₀ exp₁ exp₂
  let hP := isOneDimPosRay_posRay ℝ
  let Γ₀ := mechUnitMonomial hP hP hP hu hu hu gammaDim
  have horth : ∀ i j : Fin 3, i ≠ j → M.spaceMetric.inner (b i) (b j) = 0 := by
    intro i j hij
    rw [canonicalNewtonianGravityModel_spaceMetric, DimEuclideanSpace.ofFin_inner_apply]
    have hsum : ∑ k : Fin 3, b i k * b j k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        by_cases hki : i = k
        · subst hki; simp [b, hij.symm]
        · simp [b, hki]
    simp [hsum]
  have hnorm : ∀ i : Fin 3, M.spaceMetric.dimNorm (b i) = (1 : ℝ) := by
    intro i; rw [DimEuclideanSpace.dimNorm_of_ne_zero _ (b.ne_zero i)]
    refine sqrtQuantity_eq_of_tmul_self _ (M.spaceMetric.inner_self_mem _ (b.ne_zero i)) hu ?_
    rw [canonicalNewtonianGravityModel_spaceMetric, DimEuclideanSpace.ofFin_inner_apply]
    have hsum : ∑ k : Fin 3, b i k * b i k = 1 := by fin_cases i <;> simp [b, Fin.sum_univ_three]
    rw [hsum, one_smul]
  have hγ : mechRayRatio M.spaceMetric.posRay_𝒱 M.timeMetric.posRay_𝒱 M.posRay_ℳ hu hu hu Γ₀ =
      1 := by
    have hPγ := isOneDimPosRay_derivedPos (isOneDimPosRay_mechPos
      M.spaceMetric.posRay_𝒱 M.timeMetric.posRay_𝒱 M.posRay_ℳ) gammaDim
    have h1 : mechUnitMonomial M.spaceMetric.posRay_𝒱 M.timeMetric.posRay_𝒱 M.posRay_ℳ
        hu hu hu gammaDim = Γ₀ := rfl
    change rayRatio hPγ _ Γ₀ = 1
    rw [← h1]
    exact rayRatio_self hPγ _
  have hm : rayRatio M.posRay_ℳ hu (M.mass p₀).1 = 1 := by
    have hp0 : (M.mass p₀).1 = (1 : ℝ) := by
      rw [canonicalNewtonianGravityModel_mass]; rfl
    rw [hp0]
    exact rayRatio_self M.posRay_ℳ hu
  have hsat₁ : SatisfiesGravAxiom M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ₀ exp₁ :=
    satisfiesGravAxiom_equalMassCircularOrbit M.spaceMetric M.timeMetric M.posRay_ℳ M.mass hu hu hu
      b horth hnorm p₀ 0 0 (by norm_num) (by rw [hγ, hm]; norm_num)
  have hsat₂ : SatisfiesGravAxiom M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ₀ exp₂ :=
    satisfiesGravAxiom_equalMassCircularOrbit M.spaceMetric M.timeMetric M.posRay_ℳ M.mass hu hu hu
      b horth hnorm p₀ 0 0 (by norm_num) (by rw [hγ, hm]; norm_num)
  have hlaw := kepler_third_law_similarity M.spaceMetric M.timeMetric M.posRay_ℳ M.mass hu hu b b
    hnorm hnorm p₀ 0 0 0 ⟨4, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) hsat₁ hsat₂
  exact ⟨(canonicalNewtonianGravityModel_mem_experiments exp₁).mpr hsat₁,
    (canonicalNewtonianGravityModel_mem_experiments exp₂).mpr hsat₂, by simpa using hlaw⟩

/-- **Exclusion of pure mass dilations** (`L1504–1506`): a pure mass dilation `(1, 1, μ)` is a
similarity automorphism of `M` iff `μ = 1`. -/
theorem pure_mass_dilation_not_automorphism
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (A₀ : A) (t₀ : mathsfT) (mu : PosReal) :
    (∀ exp, simTransformExp M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ 1 1 mu exp ∈
        M.experiments ↔ exp ∈ M.experiments) ↔ mu = 1 := by
  rw [similarity_automorphism_iff_dilate_eq_one]; simp [Subtype.ext_iff, inv_eq_one]

/-- Every non-trivial pure mass dilation `(1, 1, μ)` with `μ ≠ 1` fails to preserve
`M.experiments`. -/
theorem pure_mass_dilation_ne_one_not_automorphism
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (A₀ : A) (t₀ : mathsfT) {mu : PosReal} (hmu : mu ≠ 1) :
    ¬ ∀ exp, simTransformExp M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ 1 1 mu exp ∈
        M.experiments ↔ exp ∈ M.experiments := by rwa [pure_mass_dilation_not_automorphism]
end SimilarityAutomorphisms

end Papers.arxiv_2404_19305
