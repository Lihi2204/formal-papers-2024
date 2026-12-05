module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shripad Garge, Uday Bhaskar Sharma, "A
   Frobenius-Type Formula for Compact Lie Groups", arXiv:2410.12282,
   https://arxiv.org/abs/2410.12282. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12282.TorusWeights

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.Torus.Exhaustion
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.RepresentationTheory.Compact.Character.Basis

/-!
# Torus Conjugation Jacobian and Uniform Character L² Box Bounds

Uniform `L²` bound on small coordinate boxes inside a maximal torus `T ≤ G` shifted by a regular
element `t₀ ∈ T` whose adjoint action `Ad(t₀⁻¹) - id` is invertible on a complementary subspace
`𝔪` of `Lie(T)`. Combining `L²`-orthonormality of irreducible characters with left-invariant
Riemannian volume density and the local diffeomorphism `(X, θ) ↦ exp(Ad(t₀⁻¹) X) exp(e_θ θ)
exp(-X)` yields a uniform bound independent of the representation `i : IrrepClass ℂ G`.

## Main declarations

* `Papers.«arxiv-2410.12282».exists_torus_box_character_sq_bound`: existence of a regular element
  `t₀ ∈ T`, box radius `ε > 0`, and uniform bound `M ≥ 0` controlling
  `∫ θ ∈ (-ε, ε)^r₀, ‖χ_i(t₀ * exp(e_θ θ))‖² dθ ≤ M` across all `i : IrrepClass ℂ G`.

## Source correspondence

* `main.tex` (`arXiv:2410.12282`):
  * Section 3, proof infrastructure for Theorem 3.6 (`lines 287–293`): Weyl-integration/Jacobian
    bound proving finiteness of weight-bounded irreducible character sets `Irr(G)_n`.

-/

public section

namespace Papers.arxiv_2410_12282

open Filter MeasureTheory TauCeti
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold Topology

section TorusConjugationL2Bound

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private lemma haarProb_eq_smul_riemannianVolume {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G]
    [LieGroup (𝓡 d) ∞ G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [Bundle.RiemannianBundle (fun x : G ↦ TangentSpace (𝓡 d) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
      (fun x : G ↦ TangentSpace (𝓡 d) x)]
    (hL : ∀ (x : G) (a c : TangentSpace (𝓡 d) 1),
      inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField c x) = inner ℝ a c) :
    let μR := riemannianVolume (𝓡 d) G
    0 < μR Set.univ ∧ μR Set.univ < ⊤ ∧ haarProb G = (μR Set.univ)⁻¹ • μR := by
  let _ : IsManifold (𝓡 d) 1 G := IsManifold.of_le (n := ∞) (by simp)
  dsimp only
  let μR := riemannianVolume (𝓡 d) G
  have hpos_u : 0 < μR Set.univ := isOpen_univ.measure_pos μR ⟨1, Set.mem_univ 1⟩
  have htop_u : μR Set.univ < ⊤ := measure_lt_top μR Set.univ
  have _ : μR.IsMulLeftInvariant := ⟨fun g ↦ by
    have hmap := ((mulLeftIsom hL g).measurePreserving_riemannianVolume).map_eq
    rwa [funext (mulLeftIsom_apply hL g)] at hmap⟩
  have _ : IsLocallyFiniteMeasure μR := isLocallyFiniteMeasure_riemannianVolume (I := 𝓡 d)
  have _ : μR.IsHaarMeasure := ⟨⟩
  let ν := (μR Set.univ)⁻¹ • μR
  have _ : ν.IsHaarMeasure := Measure.IsHaarMeasure.smul μR
    (ENNReal.inv_ne_zero.mpr htop_u.ne) (ENNReal.inv_ne_top.mpr hpos_u.ne')
  have _ : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_mul_cancel hpos_u.ne' htop_u.ne]⟩
  exact ⟨hpos_u, htop_u, Measure.isHaarMeasure_eq_of_isProbabilityMeasure (haarProb G) ν⟩

private lemma exists_regular_complement_equiv {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G]
    [LieGroup (𝓡 d) ∞ G] [T2Space G] [IsTopologicalGroup G]
    [FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G)]
    {T : Subgroup G} (hT : Lie.IsMaximalTorus T) :
    ∃ (t₀ : G) (_ : t₀ ∈ T) (𝔪 : Submodule ℝ (LeftInvariantDerivation (𝓡 d) G)),
      IsCompl (Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T).toSubmodule 𝔪 ∧
      ∃ α : 𝔪 ≃L[ℝ] 𝔪, ∀ X : 𝔪, (α X : LeftInvariantDerivation (𝓡 d) G) =
        Lie.Ad (I := 𝓡 d) t₀⁻¹ X.1 - X.1 := by
  let 𝔤 := LeftInvariantDerivation (𝓡 d) G
  let 𝔱 := Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T
  obtain ⟨t₀, ht₀, ht₀_gen⟩ := hT.isTorus.exists_closedZpowers_eq (𝓡 d)
  obtain ⟨B, -, hB_pos, hB_inv⟩ := Lie.exists_isSymm_bilinForm_Ad_invariant (I := 𝓡 d) (G := G)
  have hB_ad : ∀ (g : G) (X Y : 𝔤), B (Lie.Ad (I := 𝓡 d) g X) (Lie.Ad (I := 𝓡 d) g Y) = B X Y :=
    fun g X Y ↦ by
      rw [← Lie.continuousAdjointRepresentation_apply (I := 𝓡 d) g X,
        ← Lie.continuousAdjointRepresentation_apply (I := 𝓡 d) g Y]
      exact hB_inv.apply g X Y
  let Φ : 𝔤 →ₗ[ℝ] (𝔱 →ₗ[ℝ] ℝ) :=
    ⟨⟨fun X ↦ ⟨⟨fun Y ↦ B X Y.1, fun Y₁ Y₂ ↦ B.add_right X Y₁.1 Y₂.1⟩,
        fun c Y ↦ B.smul_right c X Y.1⟩,
      fun X₁ X₂ ↦ LinearMap.ext fun Y ↦ B.add_left X₁ X₂ Y.1⟩,
      fun c X ↦ LinearMap.ext fun Y ↦ B.smul_left c X Y.1⟩
  let 𝔪 : Submodule ℝ 𝔤 := LinearMap.ker Φ
  have hdisj : Disjoint 𝔱.toSubmodule 𝔪 := by
    rw [Submodule.disjoint_def]; intro X hXt hXm; by_contra hne
    exact (hB_pos X hne).ne' (congrArg (· ⟨X, hXt⟩) (LinearMap.mem_ker.mp hXm))
  have hΦ_inj : Function.Injective (Φ.comp 𝔱.toSubmodule.subtype) := fun X₁ X₂ h ↦ by
    by_contra hne
    exact (hB_pos _ (Subtype.coe_ne_coe.mpr (sub_ne_zero.mpr hne))).ne'
      (by simpa [Φ, sub_eq_zero] using congrArg (· (X₁ - X₂)) h)
  have hrange : Module.finrank ℝ (LinearMap.range Φ) = Module.finrank ℝ 𝔱 :=
    le_antisymm ((Submodule.finrank_le _).trans_eq
      (by rw [Module.finrank_linearMap, Module.finrank_self, mul_one]))
      ((LinearMap.finrank_range_of_inj hΦ_inj).symm.le.trans
        (Submodule.finrank_mono fun _ ⟨X, hX⟩ ↦ ⟨X.1, hX⟩))
  have hrank_null := LinearMap.finrank_range_add_finrank_ker Φ
  have hsup_dim : Module.finrank ℝ ↥(𝔱.toSubmodule ⊔ 𝔪) = Module.finrank ℝ 𝔤 := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq 𝔱.toSubmodule 𝔪
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
    exact hadd.trans ((congrArg (· + Module.finrank ℝ (LinearMap.ker Φ)) hrange.symm).trans
      hrank_null)
  have hcompl : IsCompl 𝔱.toSubmodule 𝔪 :=
    ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq hsup_dim)⟩
  have _ := hT.isTorus.isMulCommutative
  have hAd_mem : ∀ X ∈ 𝔪, Lie.Ad (I := 𝓡 d) t₀⁻¹ X ∈ 𝔪 := fun X hX ↦ by
    rw [LinearMap.mem_ker]; ext ⟨Y, hY⟩
    change B (Lie.Ad (I := 𝓡 d) t₀⁻¹ X) Y = 0
    rw [← Lie.Ad_apply_eq_self_of_mem_lieSubalgebraOfSubgroup (I := 𝓡 d) (T.inv_mem ht₀) hY,
      hB_ad t₀⁻¹ X Y]
    exact congrArg (· ⟨Y, hY⟩) (LinearMap.mem_ker.mp hX)
  let fLin : 𝔪 →ₗ[ℝ] 𝔪 :=
    ⟨⟨fun X ↦ ⟨Lie.Ad (I := 𝓡 d) t₀⁻¹ X.1 - X.1, 𝔪.sub_mem (hAd_mem X.1 X.2) X.2⟩,
      fun X₁ X₂ ↦ Subtype.ext (by simp only [Submodule.coe_add, map_add]; abel_nf)⟩,
      fun c X ↦ Subtype.ext (by
        simp only [SetLike.val_smul, RingHom.id_apply, map_smul, smul_sub])⟩
  have hf_inj : Function.Injective fLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨X, hXm⟩ hker
    have hfix_inv : Lie.Ad (I := 𝓡 d) t₀⁻¹ X = X :=
      sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp hker))
    have hfix : Lie.Ad (I := 𝓡 d) t₀ X = X := by
      have := congrArg (Lie.Ad (I := 𝓡 d) t₀) hfix_inv
      rwa [← LieEquiv.trans_apply, ← Lie.Ad_mul, mul_inv_cancel, Lie.Ad_one,
        LieEquiv.refl_apply, eq_comm] at this
    let H : Subgroup G :=
      { carrier := {g : G | Lie.Ad (I := 𝓡 d) g X = X}, one_mem' := by simp [Lie.Ad_one]
        mul_mem' := fun {a b} ha hb ↦ by
          change Lie.Ad (I := 𝓡 d) (a * b) X = X; rw [Lie.Ad_mul, LieEquiv.trans_apply, hb, ha]
        inv_mem' := fun {a} ha ↦ by
          have := congrArg (Lie.Ad (I := 𝓡 d) a⁻¹) ha.symm
          rwa [← LieEquiv.trans_apply, ← Lie.Ad_mul, inv_mul_cancel, Lie.Ad_one,
            LieEquiv.refl_apply] at this }
    have hH_cl : IsClosed (H : Set G) := isClosed_eq
      ((Lie.contMDiff_Ad_apply (I := 𝓡 d) (G := G)).continuous.comp
        (continuous_id.prodMk continuous_const)) continuous_const
    have hT_le : T ≤ H := ht₀_gen ▸ (closedZpowers_le hH_cl).mpr hfix
    have hX_comm : ∀ Y ∈ 𝔱, ⁅X, Y⁆ = 0 := fun Y hY ↦ by
      have horbit : (fun s : ℝ ↦ Lie.Ad (I := 𝓡 d) (lieExp (I := 𝓡 d) (s • Y)) X) = fun _ ↦ X :=
        funext fun s ↦ hT_le
          (Lie.lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup hT.isTorus.isClosed hY s)
      have hderiv := Lie.hasDerivAt_Ad_lieExp_smul_apply_zero (I := 𝓡 d) Y X
      rw [horbit] at hderiv; rw [← lie_skew X Y, hderiv.unique (hasDerivAt_const 0 X), neg_zero]
    exact Subtype.ext (Submodule.disjoint_def.mp hdisj X
      (hT.mem_lieSubalgebraOfSubgroup_of_forall_lie_eq_zero hX_comm) hXm)
  exact ⟨t₀, ht₀, 𝔪, hcompl,
    (LinearEquiv.ofBijective fLin ⟨hf_inj, LinearMap.surjective_of_injective hf_inj⟩)
      |>.toContinuousLinearEquiv, fun _ ↦ rfl⟩

private lemma piBasisFun_addHaar_eq_volume (r : ℕ) :
    (Pi.basisFun ℝ (Fin r)).addHaar = (volume : Measure (Fin r → ℝ)) := by
  rw [(Pi.basisFun ℝ (Fin r)).addHaar_eq_iff, MeasureTheory.volume_pi]
  have hp : parallelepiped (Pi.basisFun ℝ (Fin r)) = Set.Icc (0 : Fin r → ℝ) 1 := by
    rw [show (⇑(Pi.basisFun ℝ (Fin r)) : Fin r → (Fin r → ℝ)) =
        fun j ↦ Pi.single j ((1 : Fin r → ℝ) j) from funext (Pi.basisFun_apply ℝ (Fin r)),
      parallelepiped_single, Set.uIcc_of_le (fun _ ↦ zero_le_one)]
  rw [Module.Basis.coe_parallelepiped, hp, ← Set.pi_univ_Icc, Measure.pi_pi]
  exact Finset.prod_eq_one fun _ _ ↦ by simp [Real.volume_Icc]

private lemma integral_norm_character_sq_mul_left {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (i : IrrepClass ℂ G) (t₀ : G) :
    ∫⁻ g : G, ENNReal.ofReal (‖ContRepresentation.character (IrrepClass.model i).rep
      (IrrepClass.model i).continuous_rep (t₀ * g)‖ ^ 2) ∂haarProb G = 1 := by
  let M := IrrepClass.model i
  let χ := ContRepresentation.character M.rep M.continuous_rep
  have horth := ContRepresentation.character_orthonormal_self M.rep M.continuous_rep
    M.isIrreducible
  rw [ContRepresentation.characterLp_def, ContinuousMap.inner_toLp] at horth
  have horth' : ∫ g : G, ((‖χ g‖ ^ 2 : ℝ) : ℂ) ∂haarProb G = 1 :=
    (integral_congr_ae (Eventually.of_forall fun g ↦ by
      change ((‖χ g‖ ^ 2 : ℝ) : ℂ) = χ g * (starRingEnd ℂ) (χ g)
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq])).trans horth
  have horth_re : ∫ g : G, ‖χ g‖ ^ 2 ∂haarProb G = 1 :=
    Complex.ofReal_injective ((integral_ofReal (f := fun g : G ↦ ‖χ g‖ ^ 2)).symm.trans horth')
  have hshift : ∫ g : G, ‖χ (t₀ * g)‖ ^ 2 ∂haarProb G = 1 :=
    (integral_mul_left_eq_self (fun g : G ↦ ‖χ g‖ ^ 2) t₀).trans horth_re
  have hcont : Continuous fun g : G ↦ ‖χ (t₀ * g)‖ ^ 2 := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall fun _ ↦ sq_nonneg _), hshift, ENNReal.ofReal_one]

private noncomputable def torusConjMap {d r₀ : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G] [T2Space G]
    {T : Subgroup G} (t₀ : G) (𝔪 : Submodule ℝ (LeftInvariantDerivation (𝓡 d) G))
    (e_θ : (Fin r₀ → ℝ) ≃L[ℝ] (Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T).toSubmodule)
    (p : 𝔪 × (Fin r₀ → ℝ)) : G :=
  lieExp (I := 𝓡 d) (Lie.Ad (I := 𝓡 d) t₀⁻¹ p.1.1) *
    lieExp (I := 𝓡 d) (e_θ p.2 : LeftInvariantDerivation (𝓡 d) G) * lieExp (I := 𝓡 d) (-p.1.1)

private noncomputable def torusConjDerivEquiv {d r₀ : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G] [T2Space G]
    [FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G)]
    {T : Subgroup G} {𝔪 : Submodule ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hcompl : IsCompl (Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T).toSubmodule 𝔪)
    (α_𝔪 : 𝔪 ≃L[ℝ] 𝔪)
    (e_θ : (Fin r₀ → ℝ) ≃L[ℝ] (Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T).toSubmodule) :
    (𝔪 × (Fin r₀ → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let 𝔱 := Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T
  let splitEquiv : (𝔪 × (Fin r₀ → ℝ)) ≃L[ℝ] LeftInvariantDerivation (𝓡 d) G :=
    ((α_𝔪.toLinearEquiv.prodCongr e_θ.toLinearEquiv).trans
      (Submodule.prodEquivOfIsCompl 𝔪 𝔱.toSubmodule hcompl.symm)).toContinuousLinearEquiv
  splitEquiv.trans
    (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
      (I := 𝓡 d) (G := G)).toContinuousLinearEquiv

private lemma hasFDerivAt_torusConjugationCoord {d r₀ : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] [T2Space G]
    [FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G)]
    {T : Subgroup G} (t₀ : G)
    (𝔪 : Submodule ℝ (LeftInvariantDerivation (𝓡 d) G))
    (hcompl : IsCompl (Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T).toSubmodule 𝔪)
    (α_𝔪 : 𝔪 ≃L[ℝ] 𝔪)
    (hα_𝔪 : ∀ X : 𝔪,
      (α_𝔪 X : LeftInvariantDerivation (𝓡 d) G) = Lie.Ad (I := 𝓡 d) t₀⁻¹ X.1 - X.1)
    (e_θ : (Fin r₀ → ℝ) ≃L[ℝ] (Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T).toSubmodule) :
    ContMDiff 𝓘(ℝ, 𝔪 × (Fin r₀ → ℝ)) (𝓡 d) ∞ (torusConjMap (d := d) t₀ 𝔪 e_θ) ∧
      ContDiffAt ℝ ∞
        (fun p : 𝔪 × (Fin r₀ → ℝ) ↦ extChartAt (𝓡 d) (1 : G) (torusConjMap (d := d) t₀ 𝔪 e_θ p))
        0 ∧
      HasFDerivAt
        (fun p : 𝔪 × (Fin r₀ → ℝ) ↦ extChartAt (𝓡 d) (1 : G) (torusConjMap (d := d) t₀ 𝔪 e_θ p))
        (torusConjDerivEquiv (d := d) hcompl α_𝔪 e_θ :
          (𝔪 × (Fin r₀ → ℝ)) →L[ℝ] EuclideanSpace ℝ (Fin d)) 0 := by
  let 𝔤 := LeftInvariantDerivation (𝓡 d) G
  let 𝔱 := Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T
  let E := EuclideanSpace ℝ (Fin d)
  let V := 𝔪 × (Fin r₀ → ℝ)
  have hF_zero : torusConjMap (d := d) t₀ 𝔪 e_θ 0 = 1 := by simp [torusConjMap]
  have hF_smooth : ContMDiff 𝓘(ℝ, V) (𝓡 d) ∞ (torusConjMap (d := d) t₀ 𝔪 e_θ) := by
    let l₁ : V →L[ℝ] 𝔤 := LinearMap.toContinuousLinearMap ((Lie.Ad (I := 𝓡 d) t₀⁻¹).toLinearMap
      |>.comp (𝔪.subtype.comp (LinearMap.fst ℝ 𝔪 (Fin r₀ → ℝ))))
    let l₂ : V →L[ℝ] 𝔤 := (𝔱.toSubmodule.subtypeL.comp e_θ.toContinuousLinearMap).comp
      (ContinuousLinearMap.snd ℝ 𝔪 (Fin r₀ → ℝ))
    let l₃ : V →L[ℝ] 𝔤 := -(𝔪.subtypeL.comp (ContinuousLinearMap.fst ℝ 𝔪 (Fin r₀ → ℝ)))
    exact ((contMDiff_lieExp.comp (l₁.contDiff.contMDiff (n := ∞))).mul
      (contMDiff_lieExp.comp (l₂.contDiff.contMDiff (n := ∞)))).mul
      (contMDiff_lieExp.comp (l₃.contDiff.contMDiff (n := ∞)))
  have hF0_src : torusConjMap (d := d) t₀ 𝔪 e_θ 0 ∈ (chartAt E (1 : G)).source :=
    hF_zero ▸ mem_chart_source E (1 : G)
  have hCoord_smooth : ContDiffAt ℝ ∞
      (fun p : V ↦ extChartAt (𝓡 d) (1 : G) (torusConjMap (d := d) t₀ 𝔪 e_θ p)) 0 :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_iff_target_of_mem_source hF0_src).mp hF_smooth.contMDiffAt).2
  refine ⟨hF_smooth, hCoord_smooth, ?_⟩
  let L_iso := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := 𝓡 d) (G := G)
  have hdiff : DifferentiableAt ℝ
      (fun p : V ↦ extChartAt (𝓡 d) (1 : G) (torusConjMap (d := d) t₀ 𝔪 e_θ p)) 0 :=
    hCoord_smooth.differentiableAt (by simp)
  refine hdiff.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun ⟨x, θ⟩ ↦ ?_)
  rw [show (x, θ) = (x, (0 : Fin r₀ → ℝ)) + ((0 : 𝔪), θ) by ext <;> simp, map_add, map_add]
  congr 1
  · have hray1 : HasDerivAt (fun s : ℝ ↦ s • (x, (0 : Fin r₀ → ℝ))) (x, 0) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (x, (0 : Fin r₀ → ℝ))
    have hlhs1 := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hray1 (by simp)
    let X₁ := leftInvariantDerivationEquivGroupLieAlgebra BoundarylessManifold.isInteriorPoint
      (Lie.Ad (I := 𝓡 d) t₀⁻¹ x.1)
    let X₂ := leftInvariantDerivationEquivGroupLieAlgebra BoundarylessManifold.isInteriorPoint
      (-x.1)
    have hmul_d := (hasFDerivAt_extChartAt_mulInvariantExp_smul_mul_mulInvariantExp_smul_zero
      (I := 𝓡 d) (G := G) X₁ X₂).hasDerivAt
    have hmul_d' : HasDerivAt
        (fun s : ℝ ↦ extChartAt (𝓡 d) (1 : G) (torusConjMap (d := d) t₀ 𝔪 e_θ (s • (x, 0))))
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((show E from X₁) + (show E from X₂)) 1) 0 :=
      hmul_d.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        dsimp only [torusConjMap]
        rw [show (s • (x, (0 : Fin r₀ → ℝ))).1 = s • x from rfl,
          show (s • (x, (0 : Fin r₀ → ℝ))).2 = s • (0 : Fin r₀ → ℝ) from rfl,
          smul_zero, map_zero, Submodule.coe_zero, lieExp_zero, mul_one,
          SetLike.val_smul, map_smul, ← smul_neg,
          lieExp_eq_mulInvariantExp, lieExp_eq_mulInvariantExp, map_smul, map_smul])
    refine hlhs1.unique (hmul_d'.congr_deriv ?_)
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
    have hsum_iso : (show E from X₁) + (show E from X₂) =
        L_iso (Lie.Ad (I := 𝓡 d) t₀⁻¹ x.1 - x.1) := by
      dsimp only [X₁, X₂]
      rw [← leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply (I := 𝓡 d) (G := G),
        ← leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply (I := 𝓡 d) (G := G),
        ← map_add, ← sub_eq_add_neg]
    rw [hsum_iso]
    change L_iso (Lie.Ad (I := 𝓡 d) t₀⁻¹ x.1 - x.1) =
      L_iso ((Submodule.prodEquivOfIsCompl 𝔪 𝔱.toSubmodule hcompl.symm) (α_𝔪 x, e_θ 0))
    congr 1
    rw [Submodule.coe_prodEquivOfIsCompl', map_zero, Submodule.coe_zero, add_zero, hα_𝔪]
  · have hray2 : HasDerivAt (fun s : ℝ ↦ s • ((0 : 𝔪), θ)) (0, θ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const ((0 : 𝔪), θ)
    have hlhs2 := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hray2 (by simp)
    have hray_g : HasDerivAt (fun s : ℝ ↦ s • (e_θ θ : 𝔤)) (e_θ θ : 𝔤) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (e_θ θ : 𝔤)
    have hexp_d := (hasFDerivAt_extChartAt_lieExp_zero (I := 𝓡 d) (G := G))
      |>.comp_hasDerivAt_of_eq 0 hray_g (by simp)
    have hexp_d' : HasDerivAt
        (fun s : ℝ ↦ extChartAt (𝓡 d) (1 : G) (torusConjMap (d := d) t₀ 𝔪 e_θ (s • (0, θ))))
        (L_iso (e_θ θ : 𝔤)) 0 :=
      hexp_d.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        dsimp only [Function.comp_apply, torusConjMap]
        rw [show (s • ((0 : 𝔪), θ)).1 = s • (0 : 𝔪) from rfl,
          show (s • ((0 : 𝔪), θ)).2 = s • θ from rfl,
          smul_zero, Submodule.coe_zero, map_zero, lieExp_zero, one_mul, neg_zero,
          lieExp_zero, mul_one, map_smul, SetLike.val_smul])
    refine hlhs2.unique (hexp_d'.congr_deriv ?_)
    change L_iso (e_θ θ : 𝔤) =
      L_iso ((Submodule.prodEquivOfIsCompl 𝔪 𝔱.toSubmodule hcompl.symm) (α_𝔪 0, e_θ θ))
    congr 1
    rw [Submodule.coe_prodEquivOfIsCompl', map_zero, Submodule.coe_zero, zero_add]

private lemma setLIntegral_comp_extChartAt_symm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [mE : MeasurableSpace E] [BorelSpace E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) 1 G]
    [MeasurableSpace G] [BorelSpace G] [LindelofSpace G]
    [Bundle.RiemannianBundle (fun x : G ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace 𝓘(ℝ, E) x)]
    (α : G) {Ω : Set E} (hΩ : IsOpen Ω) (hΩt : Ω ⊆ (extChartAt 𝓘(ℝ, E) α).target)
    {m : ℝ} (hm : 0 < m)
    (hρ : ∀ y ∈ Ω, m ≤ chartVolumeDensity (I := 𝓘(ℝ, E)) α ((extChartAt 𝓘(ℝ, E) α).symm y))
    (φ : G → ℝ≥0∞) :
    ∫⁻ y in Ω, φ ((extChartAt 𝓘(ℝ, E) α).symm y) ∂(Module.finBasis ℝ E).addHaar ≤
      ENNReal.ofReal m⁻¹ * ∫⁻ x, φ x ∂riemannianVolume 𝓘(ℝ, E) G := by
  obtain rfl : mE = extChartAtMeasurableSpaceE := BorelSpace.measurable_eq
  exact setLIntegral_comp_extChartAt_symm_le_mul_lintegral (I := 𝓘(ℝ, E)) α hΩ hΩt hm hρ φ

private lemma integral_torus_box_le_of_chart_jac_density {d r₀ : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G]
    [LieGroup (𝓡 d) ∞ G] [T2Space G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G)]
    [Bundle.RiemannianBundle (fun x : G ↦ TangentSpace (𝓡 d) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
      (fun x : G ↦ TangentSpace (𝓡 d) x)]
    {T : Subgroup G} (t₀ : G) (𝔪 : Submodule ℝ (LeftInvariantDerivation (𝓡 d) G))
    [MeasurableSpace 𝔪] [BorelSpace 𝔪]
    (e_θ : (Fin r₀ → ℝ) ≃L[ℝ] (Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T).toSubmodule)
    (b_𝔪 : Module.Basis (Fin (Module.finrank ℝ 𝔪)) ℝ 𝔪)
    (b_V : Module.Basis (Fin d) ℝ (𝔪 × (Fin r₀ → ℝ)))
    (Ψ : (𝔪 × (Fin r₀ → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hΨ_basis : b_V.map Ψ.toLinearEquiv =
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin d))).reindex (finCongr finrank_euclideanSpace_fin))
    (hμV_eq : b_V.addHaar = b_𝔪.addHaar.prod (volume : Measure (Fin r₀ → ℝ)))
    (hL : ∀ (x : G) (a c : TangentSpace (𝓡 d) 1),
      inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField c x) = inner ℝ a c)
    (ε c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (U_oph : OpenPartialHomeomorph (𝔪 × (Fin r₀ → ℝ)) (𝔪 × (Fin r₀ → ℝ)))
    (hΦ_eq : ∀ p, U_oph p = Ψ.symm (extChartAt (𝓡 d) (1 : G) (torusConjMap (d := d) t₀ 𝔪 e_θ p)))
    (U_𝔪 : Set 𝔪) (B : Set (Fin r₀ → ℝ)) (hB_sub : B ⊆ Set.pi Set.univ fun _ ↦ Set.Icc (-ε) ε)
    (hU𝔪_pos : 0 < b_𝔪.addHaar U_𝔪) (hU𝔪_lt_top : b_𝔪.addHaar U_𝔪 < ⊤)
    (hS_open : IsOpen (U_𝔪 ×ˢ B)) (hS_sub : U_𝔪 ×ˢ B ⊆ U_oph.source)
    (hsrc_S : ∀ p ∈ U_𝔪 ×ˢ B,
      torusConjMap (d := d) t₀ 𝔪 e_θ p ∈ (extChartAt (𝓡 d) (1 : G)).source)
    (hdiff_S : ∀ p ∈ U_𝔪 ×ˢ B, DifferentiableAt ℝ (⇑U_oph) p)
    (hdet_S : ∀ p ∈ U_𝔪 ×ˢ B, c₁ ≤ |(fderiv ℝ (⇑U_oph) p).det|)
    (hρ_S : ∀ p ∈ U_𝔪 ×ˢ B,
      c₂ ≤ chartVolumeDensity (I := 𝓡 d) (1 : G) (torusConjMap (d := d) t₀ 𝔪 e_θ p))
    (i : IrrepClass ℂ G) :
    let μR := riemannianVolume (𝓡 d) G
    let M_enn : ℝ≥0∞ :=
      (ENNReal.ofReal c₁ * b_𝔪.addHaar U_𝔪)⁻¹ * (ENNReal.ofReal c₂⁻¹ * μR Set.univ)
    ∫ θ in B,
      ‖ContRepresentation.character (IrrepClass.model i).rep
        (IrrepClass.model i).continuous_rep
        (t₀ * lieExp (I := 𝓡 d) (e_θ θ : LeftInvariantDerivation (𝓡 d) G))‖ ^ 2 ∂volume ≤
      M_enn.toReal := by
  have _ : IsManifold (𝓡 d) 1 G := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let V := 𝔪 × (Fin r₀ → ℝ)
  let F_V := torusConjMap (d := d) t₀ 𝔪 e_θ
  let S : Set V := U_𝔪 ×ˢ B
  let Ω_V : Set V := U_oph '' S
  let E := EuclideanSpace ℝ (Fin d)
  let Ω_E : Set E := Ψ '' Ω_V
  let μR := riemannianVolume (𝓡 d) G
  obtain ⟨hμR_pos, hμR_top, hhaar_eq⟩ := haarProb_eq_smul_riemannianVolume (d := d) (G := G) hL
  have hΩ_V_open : IsOpen Ω_V := by
    have heq : Ω_V = U_oph.target ∩ U_oph.symm ⁻¹' S :=
      U_oph.image_eq_target_inter_inv_preimage hS_sub
    exact heq ▸ U_oph.continuousOn_symm.isOpen_inter_preimage U_oph.open_target hS_open
  have hΩ_E_open : IsOpen Ω_E := Ψ.toHomeomorph.isOpenMap _ hΩ_V_open
  have hΩ_E_tgt : Ω_E ⊆ (extChartAt (𝓡 d) (1 : G)).target := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [hΦ_eq p, Ψ.apply_symm_apply]
    exact (extChartAt (𝓡 d) (1 : G)).map_source (hsrc_S p hp)
  have hρ_Ω : ∀ y ∈ Ω_E,
      c₂ ≤ chartVolumeDensity (I := 𝓡 d) (1 : G) ((extChartAt (𝓡 d) (1 : G)).symm y) := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [hΦ_eq p, Ψ.apply_symm_apply, (extChartAt (𝓡 d) (1 : G)).left_inv (hsrc_S p hp)]
    exact hρ_S p hp
  have hmap_Ψ : Measure.map Ψ b_V.addHaar = (Module.finBasis ℝ E).addHaar := by
    rw [Module.Basis.map_addHaar, hΨ_basis, Module.Basis.addHaar_reindex]
  let M_enn : ℝ≥0∞ :=
    (ENNReal.ofReal c₁ * b_𝔪.addHaar U_𝔪)⁻¹ * (ENNReal.ofReal c₂⁻¹ * μR Set.univ)
  have hM_top : M_enn < ⊤ := ENNReal.mul_lt_top
    (ENNReal.inv_lt_top.mpr (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₁).ne' hU𝔪_pos.ne'))
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμR_top)
  let φG : G → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
    (‖ContRepresentation.character (IrrepClass.model i).rep
      (IrrepClass.model i).continuous_rep (t₀ * x)‖ ^ 2)
  have h1 := integral_norm_character_sq_mul_left i t₀
  rw [hhaar_eq, lintegral_smul_measure, smul_eq_mul] at h1
  have hμR_int : ∫⁻ x : G, φG x ∂μR = μR Set.univ := by
    rw [← one_mul (∫⁻ x : G, φG x ∂μR), ← ENNReal.mul_inv_cancel hμR_pos.ne' hμR_top.ne,
      mul_assoc, h1, mul_one]
  have hchart := setLIntegral_comp_extChartAt_symm_le (1 : G)
    hΩ_E_open hΩ_E_tgt hc₂ hρ_Ω φG
  rw [hμR_int] at hchart
  have hΨ_emb : MeasurableEmbedding (⇑Ψ) := Ψ.toHomeomorph.measurableEmbedding
  have hΨ_int : ∫⁻ y in Ω_E, φG ((extChartAt (𝓡 d) (1 : G)).symm y)
      ∂(Module.finBasis ℝ E).addHaar =
      ∫⁻ v in Ω_V, φG ((extChartAt (𝓡 d) (1 : G)).symm (Ψ v)) ∂b_V.addHaar := by
    rw [← hmap_Ψ, hΨ_emb.restrict_map, hΨ_emb.lintegral_map]
    simp [Ω_E, Set.preimage_image_eq _ Ψ.injective]
  have hjac := lintegral_image_eq_lintegral_abs_det_fderiv_mul b_V.addHaar hS_open.measurableSet
    (fun p hp ↦ (hdiff_S p hp).hasFDerivAt.hasFDerivWithinAt)
    (U_oph.injOn.mono hS_sub) (fun v ↦ φG ((extChartAt (𝓡 d) (1 : G)).symm (Ψ v)))
  have hlower : ENNReal.ofReal c₁ * ∫⁻ p in S, φG (F_V p) ∂b_V.addHaar ≤
      ∫⁻ v in Ω_V, φG ((extChartAt (𝓡 d) (1 : G)).symm (Ψ v)) ∂b_V.addHaar := by
    rw [hjac, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hS_open.measurableSet fun p hp ↦ ?_
    rw [hΦ_eq p, Ψ.apply_symm_apply, (extChartAt (𝓡 d) (1 : G)).left_inv (hsrc_S p hp)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hdet_S p hp)) bot_le
  let fθ : (Fin r₀ → ℝ) → ℝ := fun θ ↦
    ‖ContRepresentation.character (IrrepClass.model i).rep
      (IrrepClass.model i).continuous_rep
      (t₀ * lieExp (I := 𝓡 d) (e_θ θ : LeftInvariantDerivation (𝓡 d) G))‖ ^ 2
  have hfθ_cont : Continuous fθ := by
    dsimp only [fθ]
    have hexp_c : Continuous fun θ : Fin r₀ → ℝ ↦
        lieExp (I := 𝓡 d) (e_θ θ : LeftInvariantDerivation (𝓡 d) G) :=
      contMDiff_lieExp.continuous.comp (continuous_subtype_val.comp e_θ.continuous)
    fun_prop
  have hfθ_int : IntegrableOn fθ B volume :=
    (hfθ_cont.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set hB_sub
  have hF_conj : ∀ p : V, t₀ * F_V p = lieExp (I := 𝓡 d) p.1.1 *
      (t₀ * lieExp (I := 𝓡 d) (e_θ p.2 : LeftInvariantDerivation (𝓡 d) G)) *
      (lieExp (I := 𝓡 d) p.1.1)⁻¹ := fun p ↦ by
    have hconj := Lie.conj_lieExp (I := 𝓡 d) t₀⁻¹ p.1.1; rw [inv_inv] at hconj
    have hmul : t₀ * lieExp (I := 𝓡 d) (Lie.Ad (I := 𝓡 d) t₀⁻¹ p.1.1) =
        lieExp (I := 𝓡 d) p.1.1 * t₀ := by rw [← hconj]; group
    dsimp only [F_V, torusConjMap]; rw [← mul_assoc, ← mul_assoc, hmul, lieExp_neg]; group
  have hfub : ∫⁻ p in S, φG (F_V p) ∂b_V.addHaar =
      b_𝔪.addHaar U_𝔪 * ∫⁻ θ in B, ENNReal.ofReal (fθ θ) ∂volume := by
    simp_rw [show ∀ p : V, φG (F_V p) = ENNReal.ofReal (fθ p.2) from fun p ↦ by
      dsimp only [φG, fθ]; rw [hF_conj p, ContRepresentation.character_conj]]
    rw [hμV_eq, ← Measure.prod_restrict,
      lintegral_prod (fun p : V ↦ ENNReal.ofReal (fθ p.2)) (by fun_prop)]
    simp only [lintegral_const, Measure.restrict_apply_univ]
    rw [mul_comm]
  have hineq : (ENNReal.ofReal c₁ * b_𝔪.addHaar U_𝔪) *
      ∫⁻ θ in B, ENNReal.ofReal (fθ θ) ∂volume ≤ ENNReal.ofReal c₂⁻¹ * μR Set.univ := by
    rw [mul_assoc, ← hfub]; exact hlower.trans (hΨ_int.symm.le.trans hchart)
  have hlint_le : ∫⁻ θ in B, ENNReal.ofReal (fθ θ) ∂volume ≤ M_enn := by
    rw [← one_mul (∫⁻ θ in B, ENNReal.ofReal (fθ θ) ∂volume),
      ← ENNReal.inv_mul_cancel
        (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₁).ne' hU𝔪_pos.ne').ne'
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU𝔪_lt_top).ne, mul_assoc]
    exact mul_le_mul_of_nonneg_left hineq bot_le
  rw [← ofReal_integral_eq_lintegral_ofReal hfθ_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    at hlint_le
  exact (ENNReal.ofReal_le_iff_le_toReal hM_top.ne).mp hlint_le

private lemma exists_product_basis_equiv_finBasis {d r₀ : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [T2Space G] [FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G)]
    (𝔪 : Submodule ℝ (LeftInvariantDerivation (𝓡 d) G))
    (hdim : Module.finrank ℝ 𝔪 + r₀ = d) :
    ∃ (b_𝔪 : Module.Basis (Fin (Module.finrank ℝ 𝔪)) ℝ 𝔪)
      (b_V : Module.Basis (Fin d) ℝ (𝔪 × (Fin r₀ → ℝ)))
      (Ψ : (𝔪 × (Fin r₀ → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin d)),
      b_V.map Ψ.toLinearEquiv =
        (Module.finBasis ℝ (EuclideanSpace ℝ (Fin d))).reindex
          (finCongr finrank_euclideanSpace_fin) ∧
      (∀ [MeasurableSpace 𝔪] [BorelSpace 𝔪],
        b_V.addHaar = b_𝔪.addHaar.prod (volume : Measure (Fin r₀ → ℝ))) := by
  let V := 𝔪 × (Fin r₀ → ℝ)
  let E := EuclideanSpace ℝ (Fin d)
  let b_𝔪 := Module.finBasis ℝ 𝔪
  let b_V : Module.Basis (Fin d) ℝ V :=
    (b_𝔪.prod (Pi.basisFun ℝ (Fin r₀))).reindex (finSumFinEquiv.trans (finCongr hdim))
  let Ψ : V ≃L[ℝ] E := (b_V.equiv (Module.finBasis ℝ E)
    (finCongr finrank_euclideanSpace_fin.symm)).toContinuousLinearEquiv
  have hΨ_basis : b_V.map Ψ.toLinearEquiv =
      (Module.finBasis ℝ E).reindex (finCongr finrank_euclideanSpace_fin) := by
    refine DFunLike.ext _ _ fun j ↦ ?_
    rw [Module.Basis.map_apply]
    have heqv : Ψ.toLinearEquiv (b_V j) =
        (b_V.equiv (Module.finBasis ℝ E)
          (finCongr finrank_euclideanSpace_fin.symm)) (b_V j) := rfl
    rw [heqv, Module.Basis.equiv_apply, Module.Basis.reindex_apply]
    exact congrArg (Module.finBasis ℝ E) (Fin.ext rfl)
  have hμV_eq : ∀ [MeasurableSpace 𝔪] [BorelSpace 𝔪],
      b_V.addHaar = b_𝔪.addHaar.prod (volume : Measure (Fin r₀ → ℝ)) := fun {_ _} ↦ by
    rw [Module.Basis.addHaar_reindex, Module.Basis.prod_addHaar, piBasisFun_addHaar_eq_volume]
  exact ⟨b_𝔪, b_V, Ψ, hΨ_basis, hμV_eq⟩

private lemma continuous_continuousLinearMap_det {d : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (b_V : Module.Basis (Fin d) ℝ V) :
    Continuous (ContinuousLinearMap.det : (V →L[ℝ] V) → ℝ) := by
  let toMat : (V →L[ℝ] V) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    (LinearMap.toMatrix b_V b_V).comp (ContinuousLinearMap.coeLM ℝ)
  rw [show (ContinuousLinearMap.det : (V →L[ℝ] V) → ℝ) = Matrix.det ∘ toMat from
    funext fun A ↦ (LinearMap.det_toMatrix b_V (A : V →ₗ[ℝ] V)).symm]
  exact continuous_id.matrix_det.comp toMat.continuous_of_finiteDimensional

private lemma exists_torusConj_openPartialHomeomorph {d r₀ : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G]
    [LieGroup (𝓡 d) ∞ G] [T2Space G] [IsTopologicalGroup G]
    [FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G)]
    {T : Subgroup G} (hT : Lie.IsMaximalTorus T)
    (e_θ : (Fin r₀ → ℝ) ≃L[ℝ] (Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T).toSubmodule) :
    ∃ (t₀ : G) (_ : t₀ ∈ T) (𝔪 : Submodule ℝ (LeftInvariantDerivation (𝓡 d) G))
      (b_𝔪 : Module.Basis (Fin (Module.finrank ℝ 𝔪)) ℝ 𝔪)
      (b_V : Module.Basis (Fin d) ℝ (𝔪 × (Fin r₀ → ℝ)))
      (Ψ : (𝔪 × (Fin r₀ → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
      (U_oph : OpenPartialHomeomorph (𝔪 × (Fin r₀ → ℝ)) (𝔪 × (Fin r₀ → ℝ)))
      (c₁ : ℝ),
      0 < c₁ ∧
      b_V.map Ψ.toLinearEquiv =
        (Module.finBasis ℝ (EuclideanSpace ℝ (Fin d))).reindex
          (finCongr finrank_euclideanSpace_fin) ∧
      (∀ [MeasurableSpace 𝔪] [BorelSpace 𝔪],
        b_V.addHaar = b_𝔪.addHaar.prod (volume : Measure (Fin r₀ → ℝ))) ∧
      (∀ p, U_oph p =
        Ψ.symm (extChartAt (𝓡 d) (1 : G) (torusConjMap (d := d) t₀ 𝔪 e_θ p))) ∧
      (0 : 𝔪 × (Fin r₀ → ℝ)) ∈ U_oph.source ∧
      (∀ᶠ p in 𝓝 (0 : 𝔪 × (Fin r₀ → ℝ)),
        torusConjMap (d := d) t₀ 𝔪 e_θ p ∈ (extChartAt (𝓡 d) (1 : G)).source) ∧
      (∀ᶠ p in 𝓝 (0 : 𝔪 × (Fin r₀ → ℝ)), DifferentiableAt ℝ (⇑U_oph) p) ∧
      (∀ᶠ p in 𝓝 (0 : 𝔪 × (Fin r₀ → ℝ)), c₁ ≤ |(fderiv ℝ (⇑U_oph) p).det|) ∧
      ContMDiff 𝓘(ℝ, 𝔪 × (Fin r₀ → ℝ)) (𝓡 d) ∞ (torusConjMap (d := d) t₀ 𝔪 e_θ) ∧
      torusConjMap (d := d) t₀ 𝔪 e_θ 0 = 1 := by
  let 𝔤 := LeftInvariantDerivation (𝓡 d) G
  let 𝔱 := Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T
  let E := EuclideanSpace ℝ (Fin d)
  have hint :=
    ContMDiffMul.isInteriorPoint (I := 𝓡 d) (G := G) (n := (∞ : ℕ∞ω)) (by simp) (1 : G)
  obtain ⟨t₀, ht₀, 𝔪, hcompl, α_𝔪, hα_𝔪⟩ := exists_regular_complement_equiv (d := d) hT
  let V := 𝔪 × (Fin r₀ → ℝ)
  let F_V := torusConjMap (d := d) t₀ 𝔪 e_θ
  have hF_zero : F_V 0 = 1 := by simp [F_V, torusConjMap]
  obtain ⟨hF_smooth, hCoord_smooth, hCoord_fderiv⟩ :=
    hasFDerivAt_torusConjugationCoord t₀ 𝔪 hcompl α_𝔪 hα_𝔪 e_θ
  have hr₀_eq : Module.finrank ℝ 𝔱.toSubmodule = r₀ := e_θ.toLinearEquiv.finrank_eq.symm.trans
    (Module.finrank_fin_fun ℝ)
  have hdim_sum : Module.finrank ℝ 𝔪 + r₀ = d := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hcompl.symm
    have h2 : Module.finrank ℝ 𝔤 = d := by
      simpa [𝔤, finrank_euclideanSpace_fin] using
        finrank_leftInvariantDerivation_eq_modelVectorSpace (I := 𝓡 d) (G := G) hint
    rw [hr₀_eq, h2] at h1
    exact h1
  obtain ⟨b_𝔪, b_V, Ψ, hΨ_basis, hμV_eq⟩ :=
    exists_product_basis_equiv_finBasis (d := d) (r₀ := r₀) 𝔪 hdim_sum
  let Φ : V → V := fun p ↦ Ψ.symm (extChartAt (𝓡 d) (1 : G) (F_V p))
  let D_Φ : V ≃L[ℝ] V := (torusConjDerivEquiv (d := d) hcompl α_𝔪 e_θ).trans Ψ.symm
  have hΦ_c1 : ContDiffAt ℝ 1 Φ 0 :=
    (Ψ.symm.contDiff.contDiffAt.comp 0 hCoord_smooth).of_le (by simp)
  have hΦ_fderiv : HasFDerivAt Φ (D_Φ : V →L[ℝ] V) 0 :=
    (Ψ.symm.hasFDerivAt.comp 0 hCoord_fderiv).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hΦ_strict : HasStrictFDerivAt Φ (D_Φ : V →L[ℝ] V) 0 :=
    hΦ_c1.hasStrictFDerivAt hΦ_fderiv (by simp)
  let U_oph := hΦ_strict.toOpenPartialHomeomorph Φ
  have hU_coe : (⇑U_oph) = Φ := hΦ_strict.toOpenPartialHomeomorph_coe
  have hdet0 : 0 < |(D_Φ : V →L[ℝ] V).det| := abs_pos.mpr D_Φ.toLinearEquiv.isUnit_det'.ne_zero
  let c₁ : ℝ := |(D_Φ : V →L[ℝ] V).det| / 2
  have hc₁_pos : 0 < c₁ := half_pos hdet0
  have hdet_cont : Continuous (ContinuousLinearMap.det : (V →L[ℝ] V) → ℝ) :=
    continuous_continuousLinearMap_det b_V
  have hev_det : ∀ᶠ p in 𝓝 (0 : V), c₁ ≤ |(fderiv ℝ (⇑U_oph) p).det| := by
    rw [hU_coe]
    have h0 : c₁ < |(fderiv ℝ Φ 0).det| := by
      rw [hΦ_fderiv.fderiv]; exact half_lt_self hdet0
    exact (continuous_abs.continuousAt.comp (hdet_cont.continuousAt.comp
      (hΦ_c1.continuousAt_fderiv (by simp)))).eventually (le_mem_nhds h0)
  have hev_diff : ∀ᶠ p in 𝓝 (0 : V), DifferentiableAt ℝ (⇑U_oph) p := by
    rw [hU_coe]
    exact (hΦ_c1.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by simp)
  have hev_src : ∀ᶠ p in 𝓝 (0 : V), F_V p ∈ (extChartAt (𝓡 d) (1 : G)).source :=
    hF_smooth.continuous.continuousAt.preimage_mem_nhds
      (hF_zero ▸ extChartAt_source_mem_nhds (1 : G))
  exact ⟨t₀, ht₀, 𝔪, b_𝔪, b_V, Ψ, U_oph, c₁, hc₁_pos, hΨ_basis, hμV_eq,
    fun p ↦ by rw [hU_coe], hΦ_strict.mem_toOpenPartialHomeomorph_source, hev_src, hev_diff,
    hev_det, hF_smooth, hF_zero⟩

private lemma exists_torus_box_character_sq_bound_of_riemannian {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G]
    [LieGroup (𝓡 d) ∞ G] [T2Space G] [IsTopologicalGroup G]
    [FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G)]
    [Bundle.RiemannianBundle (fun x : G ↦ TangentSpace (𝓡 d) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
      (fun x : G ↦ TangentSpace (𝓡 d) x)]
    (hL : ∀ (x : G) (a c : TangentSpace (𝓡 d) 1),
      inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField c x) = inner ℝ a c)
    {T : Subgroup G} (hT : Lie.IsMaximalTorus T) {r₀ : ℕ}
    (e_θ : (Fin r₀ → ℝ) ≃L[ℝ] (Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T).toSubmodule) :
    ∃ (t₀ : G) (_ : t₀ ∈ T) (ε M : ℝ), 0 < ε ∧ 0 ≤ M ∧ ∀ i : IrrepClass ℂ G,
      ∫ θ in Set.pi Set.univ (fun _ ↦ Set.Ioo (-ε) ε),
        ‖ContRepresentation.character (IrrepClass.model i).rep
          (IrrepClass.model i).continuous_rep
          (t₀ * lieExp (I := 𝓡 d)
            ((e_θ θ : (Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T).toSubmodule) :
              LeftInvariantDerivation (𝓡 d) G))‖ ^ 2 ∂volume ≤ M := by
  obtain ⟨t₀, ht₀, 𝔪, b_𝔪, b_V, Ψ, U_oph, c₁, hc₁_pos, hΨ_basis, hμV_eq, hΦ_eq_S, h0_oph,
    hev_src, hev_diff, hev_det, hF_smooth, hF_zero⟩ :=
    exists_torusConj_openPartialHomeomorph (d := d) hT e_θ
  let E := EuclideanSpace ℝ (Fin d)
  let V := 𝔪 × (Fin r₀ → ℝ)
  let F_V := torusConjMap (d := d) t₀ 𝔪 e_θ
  let _ : MeasurableSpace G := borel G; have _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace 𝔪 := borel 𝔪; have _ : BorelSpace 𝔪 := ⟨rfl⟩
  have _ : IsManifold (𝓡 d) 1 G := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let μR := riemannianVolume (𝓡 d) G
  have h1_base : (1 : G) ∈ (trivializationAt E (TangentSpace (𝓡 d)) (1 : G)).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact mem_chart_source E (1 : G)
  have hρ0 : 0 < chartVolumeDensity (I := 𝓡 d) (1 : G) (1 : G) :=
    chartVolumeDensity_pos (1 : G) h1_base
  let c₂ : ℝ := chartVolumeDensity (I := 𝓡 d) (1 : G) (1 : G) / 2
  have hc₂_pos : 0 < c₂ := half_pos hρ0
  have hev_ρ : ∀ᶠ p in 𝓝 (0 : V), c₂ ≤ chartVolumeDensity (I := 𝓡 d) (1 : G) (F_V p) := by
    have _ : IsManifold (𝓡 d) (0 + 1) G := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
    have _ : IsContMDiffRiemannianBundle (𝓡 d) 0 E (fun x : G ↦ TangentSpace (𝓡 d) x) :=
      Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
    exact (((contMDiffOn_chartVolumeDensity (I := 𝓡 d) (n := 0) (1 : G)).continuousOn.continuousAt
      ((trivializationAt E (TangentSpace (𝓡 d)) (1 : G)).open_baseSet.mem_nhds h1_base))
      |>.comp_of_eq hF_smooth.continuous.continuousAt hF_zero).eventually
      (le_mem_nhds (by simpa [c₂, hF_zero] using half_lt_self hρ0))
  have hev_oph : ∀ᶠ p in 𝓝 (0 : V), p ∈ U_oph.source :=
    U_oph.open_source.mem_nhds h0_oph
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (hev_oph.and (hev_src.and (hev_diff.and (hev_det.and hev_ρ))))
  let U_𝔪 : Set 𝔪 := Metric.ball 0 ε
  let B : Set (Fin r₀ → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo (-ε) ε
  let S : Set V := U_𝔪 ×ˢ B
  have hB_meas : B = Metric.ball (0 : Fin r₀ → ℝ) ε := by
    ext θ; simp [B, Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε, abs_lt]
  have hS_ball : S = Metric.ball (0 : V) ε := by
    rw [show S = Metric.ball (0 : 𝔪) ε ×ˢ Metric.ball (0 : Fin r₀ → ℝ) ε by rw [← hB_meas],
      ball_prod_same]; rfl
  have hS_open : IsOpen S := hS_ball ▸ Metric.isOpen_ball
  have hS_sub : S ⊆ U_oph.source := fun p hp ↦ (hball (hS_ball ▸ hp)).1
  have hU𝔪_pos : 0 < b_𝔪.addHaar U_𝔪 :=
    Metric.isOpen_ball.measure_pos b_𝔪.addHaar ⟨0, Metric.mem_ball_self hε⟩
  have hU𝔪_lt_top : b_𝔪.addHaar U_𝔪 < ⊤ := measure_ball_lt_top
  have hB_sub : B ⊆ Set.pi Set.univ fun _ ↦ Set.Icc (-ε) ε :=
    fun θ hθ j _ ↦ ⟨(hθ j (Set.mem_univ j)).1.le, (hθ j (Set.mem_univ j)).2.le⟩
  have hsrc_S : ∀ p ∈ S, F_V p ∈ (extChartAt (𝓡 d) (1 : G)).source :=
    fun p hp ↦ (hball (hS_ball ▸ hp)).2.1
  have hdiff_S : ∀ p ∈ S, DifferentiableAt ℝ (⇑U_oph) p :=
    fun p hp ↦ (hball (hS_ball ▸ hp)).2.2.1
  have hdet_S : ∀ p ∈ S, c₁ ≤ |(fderiv ℝ (⇑U_oph) p).det| :=
    fun p hp ↦ (hball (hS_ball ▸ hp)).2.2.2.1
  have hρ_S : ∀ p ∈ S, c₂ ≤ chartVolumeDensity (I := 𝓡 d) (1 : G) (F_V p) :=
    fun p hp ↦ (hball (hS_ball ▸ hp)).2.2.2.2
  let M_enn : ℝ≥0∞ :=
    (ENNReal.ofReal c₁ * b_𝔪.addHaar U_𝔪)⁻¹ * (ENNReal.ofReal c₂⁻¹ * μR Set.univ)
  refine ⟨t₀, ht₀, ε, M_enn.toReal, hε, ENNReal.toReal_nonneg, fun i ↦ ?_⟩
  exact integral_torus_box_le_of_chart_jac_density t₀ 𝔪 e_θ b_𝔪 b_V Ψ hΨ_basis hμV_eq hL
    ε c₁ c₂ hc₁_pos hc₂_pos U_oph hΦ_eq_S U_𝔪 B hB_sub hU𝔪_pos hU𝔪_lt_top hS_open hS_sub
    hsrc_S hdiff_S hdet_S hρ_S i

/-- Uniform `L²` bound on small coordinate boxes `(-ε, ε)^r₀` inside a maximal torus `T ≤ G`
shifted by a regular torus element `t₀ ∈ T`: for a left-invariant Riemannian volume and the local
diffeomorphism induced by conjugation, `∫ θ ∈ (-ε, ε)^r₀, ‖χ_i(t₀ * exp(e_θ θ))‖² dθ ≤ M` holds
uniformly over all `i : IrrepClass ℂ G`. -/
theorem exists_torus_box_character_sq_bound {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G]
    [LieGroup (𝓡 d) ∞ G] [T2Space G] [IsTopologicalGroup G]
    {T : Subgroup G} (hT : Lie.IsMaximalTorus T) {r₀ : ℕ}
    (e_θ : (Fin r₀ → ℝ) ≃L[ℝ] (Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T).toSubmodule) :
    ∃ (t₀ : G) (_ : t₀ ∈ T) (ε M : ℝ), 0 < ε ∧ 0 ≤ M ∧ ∀ i : IrrepClass ℂ G,
      ∫ θ in Set.pi Set.univ (fun _ ↦ Set.Ioo (-ε) ε),
        ‖ContRepresentation.character (IrrepClass.model i).rep
          (IrrepClass.model i).continuous_rep
          (t₀ * lieExp (I := 𝓡 d)
            ((e_θ θ : (Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T).toSubmodule) :
              LeftInvariantDerivation (𝓡 d) G))‖ ^ 2 ∂volume ≤ M := by
  have _ : IsManifold (𝓡 d) 1 G := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := 𝓡 d) (G := G) (n := (∞ : ℕ∞ω)) (by simp) (1 : G))
  have hmn : (0 : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) := by simp
  obtain ⟨b_inner, hb_symm, hb_pos, -⟩ :=
    Lie.exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant (I := 𝓡 d) (G := G)
  let _ : Bundle.RiemannianBundle (fun x : G ↦ TangentSpace (𝓡 d) x) :=
    ⟨(leftInvariantMetric (I := 𝓡 d) (G := G) hmn b_inner hb_symm hb_pos).toRiemannianMetric⟩
  have _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
      (fun x : G ↦ TangentSpace (𝓡 d) x) :=
    Bundle.instIsContinuousRiemannianBundle
      (leftInvariantMetric (I := 𝓡 d) (G := G)
        hmn b_inner hb_symm hb_pos).toContinuousRiemannianMetric
  exact exists_torus_box_character_sq_bound_of_riemannian
    (inner_mulInvariantVectorField_leftInvariantMetric (I := 𝓡 d) (G := G)
      hmn b_inner hb_symm hb_pos) hT e_θ

end TorusConjugationL2Bound

end Papers.arxiv_2410_12282
