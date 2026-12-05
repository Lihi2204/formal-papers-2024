module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schenzel, "A note on Deligne's
   formula", arXiv:2406.18185, https://arxiv.org/abs/2406.18185, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107754. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.LocalCohomology.IdealTransform
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Localization.Module
public import Papers.arxiv_2406_18185.GlobalCech

import Mathlib.RingTheory.Ideal.Operations

/-!
# The Homomorphisms of the Ideal Transform and Čech Complex

This module formalizes Section 3 of Peter Schenzel, *A note on Deligne's formula*
(`arXiv:2406.18185`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_18185.cechRho`, `Papers.arxiv_2406_18185.injective_cechRho`,
  `Papers.arxiv_2406_18185.cechRho_comp_toIdealTransform`,
  `Papers.arxiv_2406_18185.cechRho_natural`,
  `Papers.arxiv_2406_18185.globalCechZeroIdealTransformEquiv_comp_cechRho`: the canonical
  injective `R`-linear homomorphism `\rho_M : \mathcal{D}_J(M) → \check{D}^0_x(M)`.
* `Papers.arxiv_2406_18185.locInvTransition`, `Papers.arxiv_2406_18185.locInvLim`,
  `Papers.arxiv_2406_18185.locInvLimProj`, `Papers.arxiv_2406_18185.locInvLimLift`,
  `Papers.arxiv_2406_18185.locInvLimMap`, `Papers.arxiv_2406_18185.injective_locInvLimMap`,
  `Papers.arxiv_2406_18185.exact_locInvLimMap`: the inverse system `{M_x}_{x ∈ J}` with
  transition maps `\alpha_{x,y} : M_y → M_x` for `x ∈ Rad(yR)`, its inverse limit
  `\varprojlim_{x ∈ J} M_x`, universal property, and left-exactness.
* `Papers.arxiv_2406_18185.invLimTheta`, `Papers.arxiv_2406_18185.invLimTheta_natural`,
  `Papers.arxiv_2406_18185.injective_invLimTheta`,
  `Papers.arxiv_2406_18185.injective_invLimTheta_span`: the canonical injective `R`-linear
  homomorphism `\theta_M : \mathcal{D}_J(M) → \varprojlim_{x ∈ J} M_x`.
* `Papers.arxiv_2406_18185.invLimSigma`, `Papers.arxiv_2406_18185.invLimSigma_comp_invLimTheta`,
  `Papers.arxiv_2406_18185.invLimSigma_natural`,
  `Papers.arxiv_2406_18185.injective_invLimSigma`,
  `Papers.arxiv_2406_18185.surjective_invLimSigma`,
  `Papers.arxiv_2406_18185.bijective_invLimSigma`,
  `Papers.arxiv_2406_18185.invLimSigmaEquiv`: the canonical `R`-linear isomorphism
  `\sigma_M : \varprojlim_{x ∈ J} M_x ≃ₗ[R] \check{D}^0_x(M)` factoring
  `\rho_M = \sigma_M ∘ \theta_M`.

## Source correspondence

In `arx-del.tex` (`arXiv:2406.18185`), Section 3 (lines 338–442):
* Proposition  (`\rho_M`): `cechRho`, `globalCechZeroCoord_cechRho_of`,
  `cechRho_comp_toIdealTransform`, `cechRho_natural`,
  `globalCechZeroIdealTransformEquiv_comp_cechRho`, `injective_cechRho`.
* Construction  (`{M_x}_{x ∈ J}`, `\alpha_{x,y}`, `\varprojlim_{x ∈ J} M_x`):
  `locInvTransition`, `locInvTransition_mk_pow`, `locInvTransition_mk_one`,
  `locInvTransition_refl`, `locInvTransition_comp`, `locInvTransition_natural`,
  `locInvTransition_eq_locOfDvd`, `locInvLim`, `locInvLimProj`, `locInvLimLift`, `locInvLimMap`,
  `injective_locInvLimMap`, `exact_locInvLimMap`.
* Proposition  (`\theta_M`): `invLimTheta`, `locInvLimProj_invLimTheta_of`,
  `invLimTheta_natural`, `injective_invLimTheta`, `injective_invLimTheta_span`.
* Proposition  (`\sigma_M`): `invLimSigma`, `globalCechZeroCoord_invLimSigma`,
  `invLimSigma_comp_invLimTheta`, `invLimSigma_natural`, `injective_invLimSigma`,
  `surjective_invLimSigma`, `bijective_invLimSigma`, `invLimSigmaEquiv`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_18185

universe u v w

/-! ### Private Helpers -/

section PrivateHelpers

variable {R : Type u} [CommRing R]

private theorem smul_pow_mk_pow (a : R) (M : Type v) [AddCommGroup M] [Module R M]
    (m : M) (n : ℕ) :
    a ^ n • LocalizedModule.mk m (⟨a ^ n, n, rfl⟩ : Submonoid.powers a) =
      LocalizedModule.mk m 1 := by
  rw [LocalizedModule.smul'_mk]
  exact LocalizedModule.mk_cancel (⟨a ^ n, n, rfl⟩ : Submonoid.powers a) m

private theorem mk_add_same_denom {S : Submonoid R} {M : Type v} [AddCommGroup M] [Module R M]
    (m₁ m₂ : M) (s : S) :
    LocalizedModule.mk (m₁ + m₂) s = LocalizedModule.mk m₁ s + LocalizedModule.mk m₂ s := by
  rw [LocalizedModule.mk_add_mk, ← smul_add]
  exact (LocalizedModule.mk_cancel_common_left s s (m₁ + m₂)).symm

private theorem localizedModuleMap_comp {S : Submonoid R} {M : Type v} {N : Type w} {P : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) (z : LocalizedModule S M) :
    LocalizedModule.map S (g ∘ₗ f) z = LocalizedModule.map S g (LocalizedModule.map S f z) := by
  induction z using LocalizedModule.induction_on with
  | h m s => simp [LocalizedModule.map_mk]

private theorem localizedModuleMap_injective {S : Submonoid R} {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {f : M →ₗ[R] N}
    (hf : Function.Injective f) :
    Function.Injective (LocalizedModule.map S f) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using LocalizedModule.induction_on with
  | h m s =>
    rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq] at hz
    rcases hz with ⟨u, hu⟩
    simp only [Submonoid.smul_def, one_smul, smul_zero] at hu
    have hmu : u.1 • m = 0 := hf (by rw [map_smul, map_zero]; exact hu)
    rw [← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq]
    exact ⟨u, by simp [Submonoid.smul_def, hmu]⟩

private theorem localizedModuleMap_exact {S : Submonoid R} {M₁ : Type v} {M₂ : Type w} {M₃ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃]
    [Module R M₃] {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hfg : Function.Exact f g) :
    Function.Exact (LocalizedModule.map S f) (LocalizedModule.map S g) := by
  intro z
  induction z using LocalizedModule.induction_on with
  | h m₂ s =>
    constructor
    · intro hz
      rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq] at hz
      rcases hz with ⟨u, hu⟩
      simp only [Submonoid.smul_def, one_smul, smul_zero] at hu
      have hgm : g (u.1 • m₂) = 0 := by rw [map_smul]; exact hu
      obtain ⟨m₁, hm₁⟩ := (hfg (u.1 • m₂)).mp hgm
      refine ⟨LocalizedModule.mk m₁ (u * s), ?_⟩
      rw [LocalizedModule.map_mk, hm₁]
      exact LocalizedModule.mk_cancel_common_left u s m₂
    · rintro ⟨w, hw⟩
      rw [← hw, ← localizedModuleMap_comp]
      have hgf : g ∘ₗ f = 0 := by ext m₁; exact (hfg (f m₁)).mpr ⟨m₁, rfl⟩
      rw [hgf]
      induction w using LocalizedModule.induction_on with
      | h m₁ t => simp

private theorem exists_pow_eq_mul_of_mem_radical {x y : R}
    (h : x ∈ (Ideal.span ({y} : Set R)).radical) :
    ∃ (d : ℕ) (r : R), x ^ d = y * r := by
  rcases h with ⟨d, hd⟩
  rcases Ideal.mem_span_singleton.mp hd with ⟨r, hr⟩
  exact ⟨d, r, hr⟩

private theorem isUnit_algebraMap_of_mem_radical {x y : R}
    (h : x ∈ (Ideal.span ({y} : Set R)).radical) (M : Type v) [AddCommGroup M] [Module R M]
    (s : Submonoid.powers y) :
    IsUnit (algebraMap R (Module.End R (LocalizedModule (.powers x) M)) s.1) := by
  rcases s with ⟨_, n, rfl⟩
  obtain ⟨d, r, hdr⟩ := exists_pow_eq_mul_of_mem_radical h
  have hunit : IsUnit (algebraMap R (Module.End R (LocalizedModule (.powers x) M))
      (x ^ (d * n))) :=
    (localizedModuleIsLocalizedModule (.powers x) (M := M)).map_units
      (⟨x ^ (d * n), d * n, rfl⟩ : Submonoid.powers x)
  have hpow : x ^ (d * n) = y ^ n * r ^ n := by rw [pow_mul, hdr, mul_pow]
  rw [hpow, map_mul] at hunit
  have hcomm : Commute (algebraMap R (Module.End R (LocalizedModule (.powers x) M)) (y ^ n))
      (algebraMap R (Module.End R (LocalizedModule (.powers x) M)) (r ^ n)) := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm (y ^ n)]
  exact (hcomm.isUnit_mul_iff.mp hunit).1

private theorem eq_of_locMulLeft_eq {k : ℕ} {x : Fin k → R} {M : Type v} [AddCommGroup M]
    [Module R M] {z : R} (hz : z ∈ Ideal.span (Set.range x))
    {u v : LocalizedModule (.powers z) M}
    (h : ∀ i : Fin k, locMulLeft z (x i) M u = locMulLeft z (x i) M v) : u = v := by
  rw [← sub_eq_zero]
  have hzero : ∀ w : LocalizedModule (.powers z) M,
      (∀ i : Fin k, locMulLeft z (x i) M w = 0) → w = 0 := by
    intro w hw
    induction w using LocalizedModule.induction_on with
    | h m s =>
      rcases s with ⟨_, p, rfl⟩
      have hci : ∀ i : Fin k, ∃ c : ℕ, (z * x i) ^ c • (x i ^ p • m) = 0 := by
        intro i
        have hi := hw i
        rw [locMulLeft_mk_pow, ← LocalizedModule.zero_mk (1 : Submonoid.powers (z * x i)),
          LocalizedModule.mk_eq] at hi
        rcases hi with ⟨⟨_, c, rfl⟩, hc⟩
        simp only [Submonoid.smul_def, one_smul, smul_zero] at hc
        exact ⟨c, hc⟩
      choose ci hci using hci
      let c : ℕ := Finset.univ.sup ci
      let m' : M := z ^ c • m
      let ann : Ideal R :=
        { carrier := { r : R | r • m' = 0 }
          add_mem' := fun {a b} ha hb ↦ by
            change (a + b) • m' = 0; rw [add_smul, ha, hb, add_zero]
          zero_mem' := zero_smul R m'
          smul_mem' := fun a {b} hb ↦ by change (a * b) • m' = 0; rw [mul_smul, hb, smul_zero] }
      have hle : Ideal.span (Set.range x) ≤ ann.radical := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        refine ⟨c + p, ?_⟩
        change x i ^ (c + p) • (z ^ c • m) = 0
        have hle_i : ci i ≤ c := Finset.le_sup (Finset.mem_univ i)
        have hcalc : x i ^ (c + p) • (z ^ c • m) =
            (z * x i) ^ (c - ci i) • ((z * x i) ^ ci i • (x i ^ p • m)) := by
          rw [← mul_smul, ← mul_smul, ← mul_smul]
          congr 1
          rw [← pow_add, Nat.sub_add_cancel hle_i, mul_pow, pow_add]
          ring
        rw [hcalc, hci i, smul_zero]
      rcases hle hz with ⟨q, hq⟩
      change z ^ q • (z ^ c • m) = 0 at hq
      rw [← LocalizedModule.zero_mk (1 : Submonoid.powers z), LocalizedModule.mk_eq]
      refine ⟨⟨z ^ (q + c), q + c, rfl⟩, ?_⟩
      simp only [Submonoid.smul_def, one_smul, smul_zero, pow_add, mul_smul]
      exact hq
  exact hzero (u - v) fun i ↦ by rw [map_sub, h i, sub_self]

end PrivateHelpers

/-! ### Proposition : The Homomorphism `\rho_M` -/

section PropOne

variable {R : Type u} [CommRing R] {k : ℕ}

private def cechRhoLevel (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] (n : ℕ) :
    (((Ideal.span (Set.range x)) ^ n : Ideal R) →ₗ[R] M) →ₗ[R] globalCechZero x M where
  toFun φ :=
    globalCechZeroMk x M
      (fun i ↦ LocalizedModule.mk
        (φ ⟨x i ^ n, Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) n⟩)
        ⟨x i ^ n, ⟨n, rfl⟩⟩)
      fun i j ↦ by
        rw [locMulLeft_mk_pow, locMulRight_mk_pow]
        congr 1
        rw [← map_smul, ← map_smul]
        congr 1
        apply Subtype.ext
        change x j ^ n * x i ^ n = x i ^ n * x j ^ n
        exact mul_comm _ _
  map_add' φ ψ := by
    ext i
    simp only [map_add, globalCechZeroCoord_mk, LinearMap.add_apply]
    exact mk_add_same_denom _ _ _
  map_smul' r φ := by
    ext i
    simp only [map_smul, RingHom.id_apply, globalCechZeroCoord_mk, LinearMap.smul_apply]
    exact (LocalizedModule.smul'_mk r _ _).symm

/-- The canonical `R`-linear homomorphism `\rho_M : \mathcal{D}_J(M) → \check{D}^0_x(M)` sending
the class of `\phi_n : J^n →ₗ[R] M` to `(\phi_n(x_i^n) / x_i^n)_{i = 1}^k`. -/
def cechRho (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    (Ideal.span (Set.range x)).idealTransform M →ₗ[R] globalCechZero x M :=
  Ideal.idealTransform.lift (Ideal.span (Set.range x)) M (cechRhoLevel x M) fun n m h φ ↦ by
    ext i
    simp only [cechRhoLevel, LinearMap.coe_mk, AddHom.coe_mk, globalCechZeroCoord_mk,
      LinearMap.comp_apply]
    rw [LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def]
    rw [← map_smul φ, ← map_smul φ]
    congr 1
    apply Subtype.ext
    change x i ^ n * x i ^ m = x i ^ m * x i ^ n
    exact mul_comm _ _

/-- Explicit coordinate formula for `cechRho` on generators of `\mathcal{D}_J(M)`. -/
@[simp]
theorem globalCechZeroCoord_cechRho_of (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (n : ℕ) (φ : ((Ideal.span (Set.range x)) ^ n : Ideal R) →ₗ[R] M) (i : Fin k) :
    globalCechZeroCoord x M i
        (cechRho x M (Ideal.idealTransform.of (Ideal.span (Set.range x)) M n φ)) =
      LocalizedModule.mk
        (φ ⟨x i ^ n, Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) n⟩)
        (⟨x i ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (x i)) := by
  rw [cechRho, Ideal.idealTransform.lift_of]
  simp [cechRhoLevel]

/-- Compatibility of `cechRho` with the canonical maps from `M`. -/
theorem cechRho_comp_toIdealTransform (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    cechRho x M ∘ₗ Ideal.idealTransform.toIdealTransform (Ideal.span (Set.range x)) M =
      toGlobalCechZero x M := by
  ext m i
  rw [LinearMap.comp_apply, Ideal.idealTransform.toIdealTransform_apply,
    globalCechZeroCoord_cechRho_of, globalCechZeroCoord_toGlobalCechZero,
    LocalizedModule.mkLinearMap_apply]
  have h1 : (⟨x i ^ 0, ⟨0, rfl⟩⟩ : Submonoid.powers (x i)) = 1 := Subtype.ext (pow_zero (x i))
  rw [h1]
  simp

/-- Naturality of `cechRho` in the `R`-module `M`. -/
theorem cechRho_natural (x : Fin k → R) {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    globalCechZeroMap x f ∘ₗ cechRho x M =
      cechRho x N ∘ₗ Ideal.idealTransform.map (Ideal.span (Set.range x)) f := by
  apply Ideal.idealTransform.hom_ext
  intro n
  ext φ i
  simp [Ideal.idealTransform.map_of, LocalizedModule.map_mk]

/-- Compatibility of `cechRho` with the localization equivalence
`\check{D}^0_x(M) ≃ₗ[R] \check{D}^0_x(\mathcal{D}_J(M))`. -/
theorem globalCechZeroIdealTransformEquiv_comp_cechRho (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] :
    (globalCechZeroIdealTransformEquiv x M).toLinearMap ∘ₗ cechRho x M =
      toGlobalCechZero x ((Ideal.span (Set.range x)).idealTransform M) := by
  apply Ideal.idealTransform.hom_ext
  intro n
  ext φ i
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, globalCechZeroIdealTransformEquiv_apply,
    globalCechZeroCoord_map, globalCechZeroCoord_cechRho_of, LocalizedModule.map_mk,
    globalCechZeroCoord_toGlobalCechZero, LocalizedModule.mkLinearMap_apply]
  rw [← Ideal.idealTransform.smul_pow_of_eq_toIdealTransform (Ideal.span (Set.range x))
    (Ideal.subset_span (Set.mem_range_self i)) n φ]
  exact LocalizedModule.mk_cancel (⟨x i ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (x i))
    (Ideal.idealTransform.of (Ideal.span (Set.range x)) M n φ)

/-- The canonical `R`-linear homomorphism `\rho_M : \mathcal{D}_J(M) → \check{D}^0_x(M)` is
injective. -/
theorem injective_cechRho (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    Function.Injective (cechRho x M) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, φ, rfl⟩ := Ideal.idealTransform.exists_of (Ideal.span (Set.range x)) M z
  let J : Ideal R := Ideal.span (Set.range x)
  let K : Ideal R := (LinearMap.ker φ).map (J ^ n).subtype
  have hle : J ≤ K.radical := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hi := congrArg (globalCechZeroCoord x M i) hz
    rw [globalCechZeroCoord_cechRho_of, map_zero,
      ← LocalizedModule.zero_mk (1 : Submonoid.powers (x i)), LocalizedModule.mk_eq] at hi
    rcases hi with ⟨⟨_, m, rfl⟩, hm⟩
    simp only [Submonoid.smul_def, one_smul, smul_zero] at hm
    refine ⟨m + n, ?_⟩
    have hmem : x i ^ (m + n) ∈ J ^ n :=
      Ideal.pow_le_pow_right (Nat.le_add_left n m)
        (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) (m + n))
    refine ⟨⟨x i ^ (m + n), hmem⟩, ?_, rfl⟩
    change φ ⟨x i ^ (m + n), hmem⟩ = 0
    have hsmul : (⟨x i ^ (m + n), hmem⟩ : (J ^ n : Ideal R)) =
        x i ^ m • ⟨x i ^ n, Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) n⟩ := by
      apply Subtype.ext
      change x i ^ (m + n) = x i ^ m * x i ^ n
      exact pow_add (x i) m n
    rw [hsmul, map_smul]
    exact hm
  obtain ⟨N, hN⟩ :=
    Ideal.exists_pow_le_of_le_radical_of_fg hle (Submodule.fg_span (Set.finite_range x))
  rw [Ideal.idealTransform.of_eq_zero_iff]
  refine ⟨n + N, Nat.le_add_right n N, ?_⟩
  ext a
  have haK : a.1 ∈ K := hN (Ideal.pow_le_pow_right (Nat.le_add_left N n) a.2)
  rcases haK with ⟨y, hy, hya⟩
  have hinc : Submodule.inclusion (Ideal.pow_le_pow_right (Nat.le_add_right n N)) a = y :=
    Subtype.ext hya.symm
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, hinc]
  exact hy

end PropOne

/-! ### Construction : The Inverse System `{M_x}_{x ∈ J}` and its Limit -/

section ConstructionXYZ

variable {R : Type u} [CommRing R]

/-- Transition homomorphism `\alpha_{x,y} : M_y →ₗ[R] M_x` for `x ∈ Rad(yR)`. -/
def locInvTransition {x y : R} (h : x ∈ (Ideal.span ({y} : Set R)).radical) (M : Type v)
    [AddCommGroup M] [Module R M] :
    LocalizedModule (.powers y) M →ₗ[R] LocalizedModule (.powers x) M :=
  LocalizedModule.lift (.powers y) (LocalizedModule.mkLinearMap (.powers x) M)
    (isUnit_algebraMap_of_mem_radical h M)

/-- `locInvTransition` sends `m / 1` to `m / 1`. -/
@[simp]
theorem locInvTransition_mk_one {x y : R} (h : x ∈ (Ideal.span ({y} : Set R)).radical) (M : Type v)
    [AddCommGroup M] [Module R M] (m : M) :
    locInvTransition h M (LocalizedModule.mk m 1) = LocalizedModule.mk m 1 := by
  simp [locInvTransition]

/-- `locInvTransition` commutes with the canonical localization maps `M → M_y` and `M → M_x`. -/
theorem locInvTransition_comp_mkLinearMap {x y : R} (h : x ∈ (Ideal.span ({y} : Set R)).radical)
    (M : Type v) [AddCommGroup M] [Module R M] :
    locInvTransition h M ∘ₗ LocalizedModule.mkLinearMap (.powers y) M =
      LocalizedModule.mkLinearMap (.powers x) M :=
  LocalizedModule.lift_comp (.powers y) _ _

/-- Explicit fraction formula for `\alpha_{x,y}` whenever `x^d = y * r`: it sends `m / y^n` to
`(r^n • m) / x^(d * n)`. -/
theorem locInvTransition_mk_pow {x y r : R} {d : ℕ} (hdr : x ^ d = y * r)
    (h : x ∈ (Ideal.span ({y} : Set R)).radical) (M : Type v) [AddCommGroup M] [Module R M]
    (m : M) (n : ℕ) :
    locInvTransition h M (LocalizedModule.mk m (⟨y ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers y)) =
      LocalizedModule.mk (r ^ n • m) (⟨x ^ (d * n), ⟨d * n, rfl⟩⟩ : Submonoid.powers x) := by
  rw [← sub_eq_zero]
  apply LocalizedModule.eq_zero_of_smul_eq_zero (x ^ (d * n))
    (⟨d * n, rfl⟩ : x ^ (d * n) ∈ Submonoid.powers x)
  rw [smul_sub, ← map_smul]
  have h1 : x ^ (d * n) • LocalizedModule.mk m (⟨y ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers y) =
      LocalizedModule.mk (r ^ n • m) 1 := by
    have hpow : x ^ (d * n) = r ^ n * y ^ n := by rw [pow_mul, hdr, mul_pow, mul_comm]
    rw [hpow, mul_smul, smul_pow_mk_pow, LocalizedModule.smul'_mk]
  rw [h1, locInvTransition_mk_one, smul_pow_mk_pow, sub_self]

/-- Identity law `\alpha_{x,x} = id_{M_x}`. -/
@[simp]
theorem locInvTransition_refl (x : R) (h : x ∈ (Ideal.span ({x} : Set R)).radical) (M : Type v)
    [AddCommGroup M] [Module R M] :
    locInvTransition h M = LinearMap.id :=
  LocalizedModule.lift_unique (.powers x) (LocalizedModule.mkLinearMap (.powers x) M)
    (isUnit_algebraMap_of_mem_radical h M) LinearMap.id rfl

/-- Composition law `\alpha_{x,y} ∘ \alpha_{y,z} = \alpha_{x,z}`. -/
@[simp]
theorem locInvTransition_comp {x y z : R}
    (hxy : x ∈ (Ideal.span ({y} : Set R)).radical)
    (hyz : y ∈ (Ideal.span ({z} : Set R)).radical) (M : Type v) [AddCommGroup M] [Module R M] :
    locInvTransition hxy M ∘ₗ locInvTransition hyz M =
      locInvTransition
        (Ideal.radical_le_radical_iff.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hyz))
          hxy) M := by
  have hxz : x ∈ (Ideal.span ({z} : Set R)).radical :=
    Ideal.radical_le_radical_iff.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hyz)) hxy
  symm
  refine LocalizedModule.lift_unique (.powers z) (LocalizedModule.mkLinearMap (.powers x) M)
    (isUnit_algebraMap_of_mem_radical hxz M) (locInvTransition hxy M ∘ₗ locInvTransition hyz M) ?_
  rw [LinearMap.comp_assoc, locInvTransition_comp_mkLinearMap, locInvTransition_comp_mkLinearMap]

/-- Naturality of `locInvTransition` in the `R`-module `M`. -/
theorem locInvTransition_natural {x y : R} (h : x ∈ (Ideal.span ({y} : Set R)).radical)
    {M : Type v} {N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (z : LocalizedModule (.powers y) M) :
    locInvTransition h N (LocalizedModule.map (.powers y) f z) =
      LocalizedModule.map (.powers x) f (locInvTransition h M z) := by
  obtain ⟨d, r, hdr⟩ := exists_pow_eq_mul_of_mem_radical h
  induction z using LocalizedModule.induction_on with
  | h m s =>
    rcases s with ⟨_, n, rfl⟩
    rw [LocalizedModule.map_mk, locInvTransition_mk_pow hdr h N, locInvTransition_mk_pow hdr h M,
      LocalizedModule.map_mk, map_smul]

/-- Agreement of `locInvTransition` with `locOfDvd` whenever `y ∣ x`. -/
theorem locInvTransition_eq_locOfDvd {x y : R} (hdvd : y ∣ x)
    (h : x ∈ (Ideal.span ({y} : Set R)).radical) (M : Type v) [AddCommGroup M] [Module R M] :
    locInvTransition h M = locOfDvd hdvd M :=
  LocalizedModule.lift_unique (.powers y) (LocalizedModule.mkLinearMap (.powers x) M)
    (isUnit_algebraMap_of_mem_radical h M) (locOfDvd hdvd M) (locOfDvd_comp_mkLinearMap hdvd M)

/-- The inverse limit `\varprojlim_{x ∈ J} M_x` of the inverse system `{M_x}_{x ∈ J}`, realized
as the `R`-submodule of compatible families in `∀ x : J, M_x`. -/
def locInvLim (J : Ideal R) (M : Type v) [AddCommGroup M] [Module R M] :
    Submodule R (∀ x : J, LocalizedModule (.powers x.1) M) where
  carrier := { f | ∀ (x y : J) (h : x.1 ∈ (Ideal.span ({y.1} : Set R)).radical),
    locInvTransition h M (f y) = f x }
  add_mem' {f g} hf hg x y h := by simp [hf x y h, hg x y h]
  zero_mem' x y h := by simp
  smul_mem' r {f} hf x y h := by simp [hf x y h]

/-- Membership characterization for `locInvLim J M`. -/
@[simp]
theorem mem_locInvLim_iff (J : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]
    (f : ∀ x : J, LocalizedModule (.powers x.1) M) :
    f ∈ locInvLim J M ↔
      ∀ (x y : J) (h : x.1 ∈ (Ideal.span ({y.1} : Set R)).radical),
        locInvTransition h M (f y) = f x := by
  rfl

/-- Canonical projection `\alpha_x : \varprojlim_{y ∈ J} M_y →ₗ[R] M_x`. -/
def locInvLimProj (J : Ideal R) (M : Type v) [AddCommGroup M] [Module R M] (x : J) :
    locInvLim J M →ₗ[R] LocalizedModule (.powers x.1) M :=
  (LinearMap.proj x).comp (locInvLim J M).subtype

/-- Definitional expansion of `locInvLimProj`. -/
theorem locInvLimProj_def (J : Ideal R) (M : Type v) [AddCommGroup M] [Module R M] (x : J) :
    locInvLimProj J M x = (LinearMap.proj x).comp (locInvLim J M).subtype := by
  rfl

/-- Evaluation of `locInvLimProj` on a family in `locInvLim J M`. -/
theorem locInvLimProj_apply (J : Ideal R) (M : Type v) [AddCommGroup M] [Module R M] (x : J)
    (f : locInvLim J M) :
    locInvLimProj J M x f = f.1 x := by
  rfl

/-- Compatibility of the canonical projections `\alpha_x` with the transition maps
`\alpha_{x,y}`. -/
@[simp]
theorem locInvLimProj_compat (J : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]
    {x y : J} (h : x.1 ∈ (Ideal.span ({y.1} : Set R)).radical) (f : locInvLim J M) :
    locInvTransition h M (locInvLimProj J M y f) = locInvLimProj J M x f :=
  f.2 x y h

/-- Extensionality for `\varprojlim_{x ∈ J} M_x` in terms of its projections `\alpha_x`. -/
@[ext]
theorem locInvLim_ext {J : Ideal R} {M : Type v} [AddCommGroup M] [Module R M]
    {f g : locInvLim J M}
    (h : ∀ x : J, locInvLimProj J M x f = locInvLimProj J M x g) : f = g :=
  Subtype.ext (funext h)

/-- Universal property of the inverse limit `\varprojlim_{x ∈ J} M_x`. -/
def locInvLimLift (J : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]
    {P : Type w} [AddCommMonoid P] [Module R P]
    (g : ∀ x : J, P →ₗ[R] LocalizedModule (.powers x.1) M)
    (hg : ∀ (x y : J) (h : x.1 ∈ (Ideal.span ({y.1} : Set R)).radical) (p : P),
      locInvTransition h M (g y p) = g x p) :
    P →ₗ[R] locInvLim J M where
  toFun p := ⟨fun x ↦ g x p, fun x y h ↦ hg x y h p⟩
  map_add' p q := by ext x; exact map_add (g x) p q
  map_smul' r p := by ext x; exact map_smul (g x) r p

/-- Projection formula for `locInvLimLift`. -/
@[simp]
theorem locInvLimProj_lift (J : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]
    {P : Type w} [AddCommMonoid P] [Module R P]
    (g : ∀ x : J, P →ₗ[R] LocalizedModule (.powers x.1) M)
    (hg : ∀ (x y : J) (h : x.1 ∈ (Ideal.span ({y.1} : Set R)).radical) (p : P),
      locInvTransition h M (g y p) = g x p) (x : J) (p : P) :
    locInvLimProj J M x (locInvLimLift J M g hg p) = g x p := by
  rfl

/-- Functorial action of `f : M →ₗ[R] N` on `\varprojlim_{x ∈ J} M_x`. -/
def locInvLimMap (J : Ideal R) {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    locInvLim J M →ₗ[R] locInvLim J N :=
  locInvLimLift J N
    (fun x ↦ (LocalizedModule.map (.powers x.1) f).restrictScalars R ∘ₗ locInvLimProj J M x)
    fun x y h a ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars]
      rw [locInvTransition_natural, locInvLimProj_compat]

/-- Projection formula for `locInvLimMap`. -/
@[simp]
theorem locInvLimProj_map (J : Ideal R) {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (x : J) (a : locInvLim J M) :
    locInvLimProj J N x (locInvLimMap J f a) =
      LocalizedModule.map (.powers x.1) f (locInvLimProj J M x a) := by
  rfl

@[simp]
theorem locInvLimMap_id (J : Ideal R) (M : Type v) [AddCommGroup M] [Module R M] :
    locInvLimMap J (LinearMap.id (R := R) (M := M)) = LinearMap.id := by
  ext a x; simp [LocalizedModule.map_id]

@[simp]
theorem locInvLimMap_comp (J : Ideal R) {M : Type v} {N : Type w} {P : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    locInvLimMap J (g ∘ₗ f) = locInvLimMap J g ∘ₗ locInvLimMap J f := by
  ext a x; simp [localizedModuleMap_comp]

/-- The functor `M ↦ \varprojlim_{x ∈ J} M_x` preserves injections. -/
theorem injective_locInvLimMap (J : Ideal R) {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {f : M →ₗ[R] N} (hf : Function.Injective f) :
    Function.Injective (locInvLimMap J f) := by
  intro a b hab
  ext x
  exact localizedModuleMap_injective hf
    (by simpa only [locInvLimProj_map] using congrArg (locInvLimProj J N x) hab)

/-- Left-exactness of `M ↦ \varprojlim_{x ∈ J} M_x`: if `0 → M₁ → M₂ → M₃` is exact, then
`0 → \varprojlim_{x ∈ J} (M₁)_x → \varprojlim_{x ∈ J} (M₂)_x → \varprojlim_{x ∈ J} (M₃)_x`
is exact. -/
theorem exact_locInvLimMap (J : Ideal R) {M₁ : Type v} {M₂ : Type w} {M₃ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃]
    [Module R M₃] {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hf : Function.Injective f)
    (hfg : Function.Exact f g) :
    Function.Exact (locInvLimMap J f) (locInvLimMap J g) := by
  intro b
  constructor
  · intro hb
    have hex : ∀ x : J, ∃ a : LocalizedModule (.powers x.1) M₁,
        LocalizedModule.map (.powers x.1) f a = locInvLimProj J M₂ x b := by
      intro x
      exact (localizedModuleMap_exact hfg (locInvLimProj J M₂ x b)).mp
        (by simpa only [locInvLimProj_map, map_zero] using congrArg (locInvLimProj J M₃ x) hb)
    choose a ha using hex
    have hcompat : ∀ (x y : J) (h : x.1 ∈ (Ideal.span ({y.1} : Set R)).radical),
        locInvTransition h M₁ (a y) = a x := by
      intro x y h
      apply localizedModuleMap_injective hf
      rw [← locInvTransition_natural, ha y, locInvLimProj_compat, ha x]
    refine ⟨⟨a, hcompat⟩, ?_⟩
    ext x
    exact ha x
  · rintro ⟨a, rfl⟩
    ext x
    rw [locInvLimProj_map, locInvLimProj_map, map_zero]
    exact (localizedModuleMap_exact hfg _).mpr ⟨locInvLimProj J M₁ x a, rfl⟩

end ConstructionXYZ

/-! ### Proposition : The Homomorphism `\theta_M` -/

section PropTwo

variable {R : Type u} [CommRing R]

private def invLimThetaLevel (J : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]
    (x : J) (n : ℕ) :
    ((J ^ n : Ideal R) →ₗ[R] M) →ₗ[R] LocalizedModule (.powers x.1) M where
  toFun φ := LocalizedModule.mk (φ ⟨x.1 ^ n, Ideal.pow_mem_pow x.2 n⟩) ⟨x.1 ^ n, ⟨n, rfl⟩⟩
  map_add' φ ψ := by simp only [LinearMap.add_apply]; exact mk_add_same_denom _ _ _
  map_smul' r φ := by
    simp only [RingHom.id_apply, LinearMap.smul_apply]
    exact (LocalizedModule.smul'_mk r _ _).symm

private def invLimThetaCoord (J : Ideal R) (M : Type v) [AddCommGroup M] [Module R M] (x : J) :
    J.idealTransform M →ₗ[R] LocalizedModule (.powers x.1) M :=
  Ideal.idealTransform.lift J M (invLimThetaLevel J M x) fun n m h φ ↦ by
    simp only [invLimThetaLevel, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
    rw [LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def]
    rw [← map_smul φ, ← map_smul φ]
    congr 1
    apply Subtype.ext
    change x.1 ^ n * x.1 ^ m = x.1 ^ m * x.1 ^ n
    exact mul_comm _ _

/-- The canonical `R`-linear homomorphism `\theta_M : \mathcal{D}_J(M) → \varprojlim_{x ∈ J} M_x`
sending the class of `\phi_n : J^n →ₗ[R] M` to `(\phi_n(x^n) / x^n)_{x ∈ J}`. -/
def invLimTheta (J : Ideal R) (M : Type v) [AddCommGroup M] [Module R M] :
    J.idealTransform M →ₗ[R] locInvLim J M :=
  locInvLimLift J M (invLimThetaCoord J M) fun x y h z ↦ by
    induction z using Ideal.idealTransform.induction_on with
    | ih n φ =>
      obtain ⟨d, r, hdr⟩ := exists_pow_eq_mul_of_mem_radical h
      simp only [invLimThetaCoord, Ideal.idealTransform.lift_of, invLimThetaLevel,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [locInvTransition_mk_pow hdr h M, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def]
      rw [← mul_smul, ← map_smul, ← map_smul]
      congr 1
      apply Subtype.ext
      change x.1 ^ n * r ^ n * y.1 ^ n = x.1 ^ (d * n) * x.1 ^ n
      calc
        x.1 ^ n * r ^ n * y.1 ^ n = x.1 ^ n * (y.1 * r) ^ n := by rw [mul_pow]; ring
        _ = x.1 ^ n * (x.1 ^ d) ^ n := by rw [hdr]
        _ = x.1 ^ (d * n) * x.1 ^ n := by rw [← pow_mul, mul_comm]

/-- Projection formula for `invLimTheta` on generators of `\mathcal{D}_J(M)`. -/
@[simp]
theorem locInvLimProj_invLimTheta_of (J : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]
    (n : ℕ) (φ : (J ^ n : Ideal R) →ₗ[R] M) (x : J) :
    locInvLimProj J M x (invLimTheta J M (Ideal.idealTransform.of J M n φ)) =
      LocalizedModule.mk (φ ⟨x.1 ^ n, Ideal.pow_mem_pow x.2 n⟩)
        (⟨x.1 ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers x.1) := by
  rw [invLimTheta, locInvLimProj_lift, invLimThetaCoord, Ideal.idealTransform.lift_of]
  rfl

/-- Naturality of `invLimTheta` in the `R`-module `M`. -/
theorem invLimTheta_natural (J : Ideal R) {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    locInvLimMap J f ∘ₗ invLimTheta J M = invLimTheta J N ∘ₗ Ideal.idealTransform.map J f := by
  apply Ideal.idealTransform.hom_ext
  intro n
  ext φ x
  simp [Ideal.idealTransform.map_of, LocalizedModule.map_mk]

/-- For any finitely generated ideal `J`, the canonical `R`-linear homomorphism
`\theta_M : \mathcal{D}_J(M) → \varprojlim_{x ∈ J} M_x` is injective. -/
theorem injective_invLimTheta {J : Ideal R} (hJ : J.FG) (M : Type v) [AddCommGroup M]
    [Module R M] :
    Function.Injective (invLimTheta J M) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, φ, rfl⟩ := Ideal.idealTransform.exists_of J M z
  let K : Ideal R := (LinearMap.ker φ).map (J ^ n).subtype
  have hle : J ≤ K.radical := by
    intro a ha
    have hax := congrArg (locInvLimProj J M ⟨a, ha⟩) hz
    rw [locInvLimProj_invLimTheta_of, map_zero,
      ← LocalizedModule.zero_mk (1 : Submonoid.powers a), LocalizedModule.mk_eq] at hax
    rcases hax with ⟨⟨_, m, rfl⟩, hm⟩
    simp only [Submonoid.smul_def, one_smul, smul_zero] at hm
    refine ⟨m + n, ?_⟩
    have hmem : a ^ (m + n) ∈ J ^ n :=
      Ideal.pow_le_pow_right (Nat.le_add_left n m) (Ideal.pow_mem_pow ha (m + n))
    refine ⟨⟨a ^ (m + n), hmem⟩, ?_, rfl⟩
    change φ ⟨a ^ (m + n), hmem⟩ = 0
    have hsmul : (⟨a ^ (m + n), hmem⟩ : (J ^ n : Ideal R)) =
        a ^ m • ⟨a ^ n, Ideal.pow_mem_pow ha n⟩ := by
      apply Subtype.ext
      change a ^ (m + n) = a ^ m * a ^ n
      exact pow_add a m n
    rw [hsmul, map_smul]
    exact hm
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle hJ
  rw [Ideal.idealTransform.of_eq_zero_iff]
  refine ⟨n + N, Nat.le_add_right n N, ?_⟩
  ext a
  have haK : a.1 ∈ K := hN (Ideal.pow_le_pow_right (Nat.le_add_left N n) a.2)
  rcases haK with ⟨y, hy, hya⟩
  have hinc : Submodule.inclusion (Ideal.pow_le_pow_right (Nat.le_add_right n N)) a = y :=
    Subtype.ext hya.symm
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, hinc]
  exact hy

/-- Injectivity of `\theta_M` for `J = Ideal.span (Set.range x)`. -/
theorem injective_invLimTheta_span {k : ℕ} (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] :
    Function.Injective (invLimTheta (Ideal.span (Set.range x)) M) :=
  injective_invLimTheta (Submodule.fg_span (Set.finite_range x)) M

end PropTwo

/-! ### Proposition : The Isomorphism `\sigma_M` -/

section PropThree

variable {R : Type u} [CommRing R] {k : ℕ}

private theorem locMulLeft_eq_locInvTransition (a b : R) (M : Type v) [AddCommGroup M]
    [Module R M] (h : a * b ∈ (Ideal.span ({a} : Set R)).radical) :
    locMulLeft a b M = locInvTransition h M := by
  rw [locInvTransition_eq_locOfDvd (dvd_mul_right a b) h M]
  ext z
  induction z using LocalizedModule.induction_on with
  | h m s => rcases s with ⟨_, n, rfl⟩; rw [locMulLeft_mk_pow, locOfDvd_mk_pow_of_mul rfl]

private theorem locMulRight_eq_locInvTransition (a b : R) (M : Type v) [AddCommGroup M]
    [Module R M] (h : a * b ∈ (Ideal.span ({b} : Set R)).radical) :
    locMulRight a b M = locInvTransition h M := by
  rw [locInvTransition_eq_locOfDvd (dvd_mul_left b a) h M]
  ext z
  induction z using LocalizedModule.induction_on with
  | h m s =>
    rcases s with ⟨_, n, rfl⟩
    rw [locMulRight_mk_pow, locOfDvd_mk_pow_of_mul (mul_comm a b)]

/-- The canonical `R`-linear homomorphism
`\sigma_M : \varprojlim_{y ∈ J} M_y → \check{D}^0_x(M)` evaluating a compatible family at the
generators `x_1, …, x_k`. -/
def invLimSigma (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    locInvLim (Ideal.span (Set.range x)) M →ₗ[R] globalCechZero x M where
  toFun f :=
    globalCechZeroMk x M
      (fun i ↦ locInvLimProj (Ideal.span (Set.range x)) M
        ⟨x i, Ideal.subset_span (Set.mem_range_self i)⟩ f)
      fun i j ↦ by
        let J : Ideal R := Ideal.span (Set.range x)
        let xi : J := ⟨x i, Ideal.subset_span (Set.mem_range_self i)⟩
        let xj : J := ⟨x j, Ideal.subset_span (Set.mem_range_self j)⟩
        let xij : J := ⟨x i * x j, Ideal.mul_mem_right (x j) J xi.2⟩
        have hi : x i * x j ∈ (Ideal.span ({x i} : Set R)).radical :=
          Ideal.le_radical (I := Ideal.span ({x i} : Set R))
            (Ideal.mem_span_singleton.mpr (dvd_mul_right (x i) (x j)))
        have hj : x i * x j ∈ (Ideal.span ({x j} : Set R)).radical :=
          Ideal.le_radical (I := Ideal.span ({x j} : Set R))
            (Ideal.mem_span_singleton.mpr (dvd_mul_left (x j) (x i)))
        rw [locMulLeft_eq_locInvTransition (x i) (x j) M hi,
          locMulRight_eq_locInvTransition (x i) (x j) M hj]
        exact (locInvLimProj_compat J M (x := xij) (y := xi) hi f).trans
          (locInvLimProj_compat J M (x := xij) (y := xj) hj f).symm
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

/-- Coordinate formula for `invLimSigma`. -/
@[simp]
theorem globalCechZeroCoord_invLimSigma (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (i : Fin k) (f : locInvLim (Ideal.span (Set.range x)) M) :
    globalCechZeroCoord x M i (invLimSigma x M f) =
      locInvLimProj (Ideal.span (Set.range x)) M
        ⟨x i, Ideal.subset_span (Set.mem_range_self i)⟩ f := by
  simp [invLimSigma]

/-- Factorization `\rho_M = \sigma_M ∘ \theta_M`. -/
theorem invLimSigma_comp_invLimTheta (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    invLimSigma x M ∘ₗ invLimTheta (Ideal.span (Set.range x)) M = cechRho x M := by
  apply Ideal.idealTransform.hom_ext
  intro n
  ext φ i
  simp only [LinearMap.comp_apply, globalCechZeroCoord_invLimSigma, globalCechZeroCoord_cechRho_of]
  exact locInvLimProj_invLimTheta_of (Ideal.span (Set.range x)) M n φ
    ⟨x i, Ideal.subset_span (Set.mem_range_self i)⟩

/-- Naturality of `invLimSigma` in the `R`-module `M`. -/
theorem invLimSigma_natural (x : Fin k → R) {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    globalCechZeroMap x f ∘ₗ invLimSigma x M =
      invLimSigma x N ∘ₗ locInvLimMap (Ideal.span (Set.range x)) f := by
  ext a i
  simp only [LinearMap.comp_apply, globalCechZeroCoord_map, globalCechZeroCoord_invLimSigma]
  exact (locInvLimProj_map (Ideal.span (Set.range x)) f
    ⟨x i, Ideal.subset_span (Set.mem_range_self i)⟩ a).symm

/-- Injectivity of `\sigma_M`. -/
theorem injective_invLimSigma (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    Function.Injective (invLimSigma x M) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext y
  rw [map_zero]
  apply eq_of_locMulLeft_eq y.2
  intro i
  let J : Ideal R := Ideal.span (Set.range x)
  let xi : J := ⟨x i, Ideal.subset_span (Set.mem_range_self i)⟩
  let yxi : J := ⟨y.1 * x i, Ideal.mul_mem_right (x i) J y.2⟩
  have hfi : locInvLimProj J M xi f = 0 := by
    simpa using congrArg (globalCechZeroCoord x M i) hf
  have hy : y.1 * x i ∈ (Ideal.span ({y.1} : Set R)).radical :=
    Ideal.le_radical (I := Ideal.span ({y.1} : Set R))
      (Ideal.mem_span_singleton.mpr (dvd_mul_right y.1 (x i)))
  have hxi : y.1 * x i ∈ (Ideal.span ({x i} : Set R)).radical :=
    Ideal.le_radical (I := Ideal.span ({x i} : Set R))
      (Ideal.mem_span_singleton.mpr (dvd_mul_left (x i) y.1))
  rw [map_zero, locMulLeft_eq_locInvTransition y.1 (x i) M hy,
    locInvLimProj_compat J M (x := yxi) (y := y) hy f,
    ← locInvLimProj_compat J M (x := yxi) (y := xi) hxi f, hfi, map_zero]

/-- Surjectivity of `\sigma_M`. -/
theorem surjective_invLimSigma (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    Function.Surjective (invLimSigma x M) := by
  intro a
  let J : Ideal R := Ideal.span (Set.range x)
  have hrep : ∀ i : Fin k, ∃ (m : M) (n : ℕ),
      globalCechZeroCoord x M i a =
        LocalizedModule.mk m (⟨x i ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (x i)) := by
    intro i
    induction globalCechZeroCoord x M i a using LocalizedModule.induction_on with
    | h m s => rcases s with ⟨_, n, rfl⟩; exact ⟨m, n, rfl⟩
  choose m₀ n₀ hm₀ using hrep
  let n : ℕ := Finset.univ.sup n₀
  let m₁ : Fin k → M := fun i ↦ x i ^ (n - n₀ i) • m₀ i
  have hm₁ : ∀ i : Fin k,
      globalCechZeroCoord x M i a =
        LocalizedModule.mk (m₁ i) (⟨x i ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (x i)) := by
    intro i
    rw [hm₀ i, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, m₁, ← mul_smul]
    congr 1
    rw [← pow_add, add_comm, Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i))]
  have hcompat_ij : ∀ p : Fin k × Fin k, ∃ c : ℕ,
      (x p.1 * x p.2) ^ c • (x p.2 ^ n • m₁ p.1) =
        (x p.1 * x p.2) ^ c • (x p.1 ^ n • m₁ p.2) := by
    rintro ⟨i, j⟩
    have hc := globalCechZeroCoord_compat x M a i j
    rw [hm₁ i, hm₁ j, locMulLeft_mk_pow, locMulRight_mk_pow, LocalizedModule.mk_eq] at hc
    rcases hc with ⟨⟨_, d, rfl⟩, hd⟩
    refine ⟨d + n, ?_⟩
    simpa only [Submonoid.smul_def, pow_add, mul_smul] using hd
  choose cij hcij using hcompat_ij
  let c : ℕ := Finset.univ.sup cij
  let N : ℕ := c + n
  let m : Fin k → M := fun i ↦ x i ^ c • m₁ i
  have hm : ∀ i : Fin k,
      globalCechZeroCoord x M i a =
        LocalizedModule.mk (m i) (⟨x i ^ N, ⟨N, rfl⟩⟩ : Submonoid.powers (x i)) := by
    intro i
    rw [hm₁ i, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, m, N, pow_add, ← mul_smul]
    congr 1
    ring
  have hcross : ∀ i j : Fin k, x j ^ N • m i = x i ^ N • m j := by
    intro i j
    have hle : cij (i, j) ≤ c := Finset.le_sup (Finset.mem_univ (i, j))
    have hstep : (x i * x j) ^ c • (x j ^ n • m₁ i) = (x i * x j) ^ c • (x i ^ n • m₁ j) := by
      have hsplit :
          (x i * x j) ^ c = (x i * x j) ^ (c - cij (i, j)) * (x i * x j) ^ cij (i, j) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hsplit, mul_smul, mul_smul, hcij (i, j)]
    have hlhs : x j ^ N • m i = (x i * x j) ^ c • (x j ^ n • m₁ i) := by
      simp only [N, m, ← mul_smul]
      congr 1
      rw [pow_add, mul_pow]
      ring
    have hrhs : x i ^ N • m j = (x i * x j) ^ c • (x i ^ n • m₁ j) := by
      simp only [N, m, ← mul_smul]
      congr 1
      rw [pow_add, mul_pow]
      ring
    rw [hlhs, hrhs, hstep]
  let IN : Ideal R := Ideal.span (Set.range (fun i : Fin k ↦ x i ^ N))
  have hJrad : J ≤ IN.radical := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨N, Ideal.subset_span ⟨i, rfl⟩⟩
  have hy_rep : ∀ y : J, ∃ (d : ℕ) (r : Fin k → R), y.1 ^ d = ∑ i : Fin k, r i * x i ^ N := by
    intro y
    rcases hJrad y.2 with ⟨d, hd⟩
    obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.mp hd
    exact ⟨d, r, hr.symm⟩
  choose dy ry hdy using hy_rep
  let my : J → M := fun y ↦ ∑ j : Fin k, ry y j • m j
  have hmy : ∀ (y : J) (i : Fin k), x i ^ N • my y = y.1 ^ dy y • m i := by
    intro y i
    simp only [my, Finset.smul_sum]
    calc
      ∑ j : Fin k, x i ^ N • (ry y j • m j) = ∑ j : Fin k, ry y j • (x i ^ N • m j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_comm]
      _ = ∑ j : Fin k, ry y j • (x j ^ N • m i) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hcross j i]
      _ = (∑ j : Fin k, ry y j * x j ^ N) • m i := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_smul]
      _ = y.1 ^ dy y • m i := by rw [← hdy y]
  let fFun : ∀ y : J, LocalizedModule (.powers y.1) M :=
    fun y ↦ LocalizedModule.mk (my y) ⟨y.1 ^ dy y, ⟨dy y, rfl⟩⟩
  have hf_compat : ∀ (z y : J) (h : z.1 ∈ (Ideal.span ({y.1} : Set R)).radical),
      locInvTransition h M (fFun y) = fFun z := by
    intro z y h
    obtain ⟨e, s, hes⟩ := exists_pow_eq_mul_of_mem_radical h
    apply eq_of_locMulLeft_eq z.2
    intro i
    have hlhs : locMulLeft z.1 (x i) M (locInvTransition h M (fFun y)) =
        locMulRight z.1 (x i) M
          (LocalizedModule.mk (m i) (⟨x i ^ N, ⟨N, rfl⟩⟩ : Submonoid.powers (x i))) := by
      simp only [fFun]
      rw [locInvTransition_mk_pow hes h M, locMulLeft_mk_pow, locMulRight_mk_pow,
        LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def]
      calc
        (z.1 * x i) ^ N • (x i ^ (e * dy y) • (s ^ dy y • my y)) =
            (z.1 ^ N * x i ^ (e * dy y) * s ^ dy y) • (x i ^ N • my y) := by
          rw [← mul_smul, ← mul_smul, ← mul_smul]
          congr 1
          rw [mul_pow]
          ring
        _ = (z.1 ^ N * x i ^ (e * dy y) * s ^ dy y) • (y.1 ^ dy y • m i) := by rw [hmy y i]
        _ = (z.1 * x i) ^ (e * dy y) • (z.1 ^ N • m i) := by
          rw [← mul_smul _ (y.1 ^ dy y) (m i), ← mul_smul _ (z.1 ^ N) (m i)]
          congr 1
          calc
            z.1 ^ N * x i ^ (e * dy y) * s ^ dy y * y.1 ^ dy y =
                z.1 ^ N * x i ^ (e * dy y) * (y.1 * s) ^ dy y := by rw [mul_pow]; ring
            _ = z.1 ^ N * x i ^ (e * dy y) * (z.1 ^ e) ^ dy y := by rw [hes]
            _ = (z.1 * x i) ^ (e * dy y) * z.1 ^ N := by rw [← pow_mul, mul_pow]; ring
    have hrhs : locMulLeft z.1 (x i) M (fFun z) =
        locMulRight z.1 (x i) M
          (LocalizedModule.mk (m i) (⟨x i ^ N, ⟨N, rfl⟩⟩ : Submonoid.powers (x i))) := by
      simp only [fFun]
      rw [locMulLeft_mk_pow, locMulRight_mk_pow, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def]
      calc
        (z.1 * x i) ^ N • (x i ^ dy z • my z) = (z.1 ^ N * x i ^ dy z) • (x i ^ N • my z) := by
          rw [← mul_smul, ← mul_smul]
          congr 1
          rw [mul_pow]
          ring
        _ = (z.1 ^ N * x i ^ dy z) • (z.1 ^ dy z • m i) := by rw [hmy z i]
        _ = (z.1 * x i) ^ dy z • (z.1 ^ N • m i) := by
          rw [← mul_smul _ (z.1 ^ dy z) (m i), ← mul_smul _ (z.1 ^ N) (m i)]
          congr 1
          rw [mul_pow]
          ring
    exact hlhs.trans hrhs.symm
  refine ⟨⟨fFun, hf_compat⟩, ?_⟩
  ext i
  rw [globalCechZeroCoord_invLimSigma, locInvLimProj_apply, hm i]
  change LocalizedModule.mk (my ⟨x i, Ideal.subset_span (Set.mem_range_self i)⟩) _ = _
  rw [LocalizedModule.mk_eq]
  refine ⟨1, ?_⟩
  simp only [one_smul, Submonoid.smul_def]
  exact hmy ⟨x i, Ideal.subset_span (Set.mem_range_self i)⟩ i

/-- Bijectivity of `\sigma_M`. -/
theorem bijective_invLimSigma (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    Function.Bijective (invLimSigma x M) :=
  ⟨injective_invLimSigma x M, surjective_invLimSigma x M⟩

/-- Canonical `R`-linear isomorphism
`\sigma_M : \varprojlim_{y ∈ J} M_y ≃ₗ[R] \check{D}^0_x(M)`. -/
def invLimSigmaEquiv (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    locInvLim (Ideal.span (Set.range x)) M ≃ₗ[R] globalCechZero x M :=
  LinearEquiv.ofBijective (invLimSigma x M) (bijective_invLimSigma x M)

/-- Evaluation of `invLimSigmaEquiv` equals `invLimSigma`. -/
@[simp]
theorem invLimSigmaEquiv_apply (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (f : locInvLim (Ideal.span (Set.range x)) M) :
    invLimSigmaEquiv x M f = invLimSigma x M f := by
  rfl

end PropThree

end Papers.arxiv_2406_18185
