module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timur Oikhberg, Mary Angelica Tursi,
   "Lattice renormings of $C_0(X)$ spaces", arXiv:2405.11148 (v1), https://arxiv.org/abs/2405.11148.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.LatticeIsomorphism.Bounded
public import PaperLib.Topology.ContinuousMap.Multiplier
public import Papers.arxiv_2405_11148.Defs

import PaperLib.Topology.ContinuousMap.Cocompact.Density

/-!
# $C_0(X, \mathbb{R})$ Cocycles, Local Equicontinuity, and Display Witnesses

This module bridges `PaperLib.Topology.ContinuousMap.LatticeIsomorphism.Basic` to
`Papers.arxiv_2405_11148.Defs`, sets up local equicontinuity on compact sets, and constructs
concrete infinite-dimensional and symmetry-breaking display witnesses inside
`Papers.arxiv_2405_11148`:

- **Weighted composition constructors**: `compHomeomorphLatticeIsometry` and
  `weightedBCFLatticeEquiv`.
- **$C_0(X, \mathbb{R})$ representation & cocycle laws**: `LatticeEquiv.latticeHomeomorph`,
  `LatticeEquiv.latticeWeight`, `LatticeEquiv.opNorm_eq_norm_latticeWeight`, and
  `LatticeIsometry.latticeHomeomorph`, with identity, contravariant multiplication, and inversion
  cocycle laws.
- **Local equicontinuity**: `IsLocallyEquicontinuous`, uniform equicontinuity on compacta, metric
  characterization, and group-inverse invariance `isLocallyEquicontinuous_inv_of_group`.
- **Witnesses**: `addRightRep`, `weightedRealSeminorm`, `swapFin3Rep`, and
  `hasDisplay_swapFin3Rep`.

## Main declarations

- `compHomeomorphLatticeIsometry`, `weightedBCFLatticeEquiv`
- `LatticeEquiv.latticeHomeomorph`, `LatticeEquiv.latticeWeight`,
  `LatticeEquiv.apply_eq_latticeWeight_mul`, `LatticeEquiv.latticeWeight_pos`,
  `LatticeEquiv.exists_lower_bound_latticeWeight`, `LatticeEquiv.opNorm_eq_norm_latticeWeight`
- `LatticeIsometry.latticeHomeomorph`, `LatticeIsometry.apply_eq_comp_latticeHomeomorph`,
  `LatticeIsometry.compHomeomorphLatticeIsometry_latticeHomeomorph`,
  `LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry`
- `IsLocallyEquicontinuous`, `isLocallyEquicontinuous_iff_metric`,
  `isLocallyEquicontinuous_inv_of_group`, `isLocallyEquicontinuous_symm_of_subgroup`
- `addRightRep`, `isTopologicallyFaithful_addRightRep`, `weightedRealSeminorm`,
  `isLatticeEquivNorm_weightedRealSeminorm`, `swapFin3Rep`, `hasDisplay_swapFin3Rep`,
  `isDisplayableOn_units_int_fin3`

## Source correspondence

- `\label{p:isomorphism-characterization}` (`arXiv:2405.11148v1`, Section 1, lines 217–220):
  `LatticeEquiv.latticeHomeomorph`, `LatticeEquiv.latticeWeight`,
  `LatticeEquiv.apply_eq_latticeWeight_mul`, `LatticeEquiv.exists_lower_bound_latticeWeight`,
  `LatticeEquiv.eq_latticeHomeomorph_and_latticeWeight_of_forall_apply_eq`.
- Section 2 (`arXiv:2405.11148v1`, line 316) and Section 6 (`arXiv:2405.11148v1`, lines
  1914–1916): `LatticeEquiv.latticeHomeomorph_mul`, `LatticeEquiv.latticeHomeomorph_inv`,
  `LatticeEquiv.latticeWeight_mul_apply`, `LatticeEquiv.latticeWeight_inv_apply`,
  `LatticeEquiv.opNorm_eq_norm_latticeWeight`, `LatticeIsometry.latticeHomeomorph`.
- `\label{s:intro}` (`arXiv:2405.11148v1`, line 249): `IsLocallyEquicontinuous`,
  `isLocallyEquicontinuous_inv_of_group`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_11148

open Filter Metric TopologicalSpace UniformSpace
open scoped Topology Uniformity ZeroAtInfty BoundedContinuousFunction

/-! ### 1. `C₀(X, ℝ)` weighted-composition constructors and cocycle identities -/

section Constructors

variable {X : Type*} [TopologicalSpace X]

/-- Composition `f ↦ f ∘ φ` along `φ : X ≃ₜ X` as an element of `LatticeIsometry C₀(X, ℝ)`. -/
def compHomeomorphLatticeIsometry (φ : X ≃ₜ X) : LatticeIsometry C₀(X, ℝ) :=
  let e : C₀(X, ℝ) ≃ₗ[ℝ] C₀(X, ℝ) :=
    { toFun := fun f ↦ f.comp φ.toCocompactMap
      invFun := fun g ↦ g.comp φ.symm.toCocompactMap
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun g ↦ by ext x; simp
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
  { toLinearIsometryEquiv :=
      { toLinearEquiv := e
        norm_map' := fun f ↦ by
          refine le_antisymm
            ((ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).mpr
              fun x ↦ ZeroAtInftyContinuousMap.norm_coe_le_norm f (φ x))
            ((ZeroAtInftyContinuousMap.norm_le
              (norm_nonneg (f.comp φ.toCocompactMap))).mpr fun x ↦ ?_)
          have hx : (f.comp φ.toCocompactMap) (φ.symm x) = f x := by simp
          exact hx ▸ ZeroAtInftyContinuousMap.norm_coe_le_norm
            (f.comp φ.toCocompactMap) (φ.symm x) }
    map_sup' := fun _ _ ↦ by ext x; rfl }

theorem compHomeomorphLatticeIsometry_def (φ : X ≃ₜ X) (f : C₀(X, ℝ)) :
    compHomeomorphLatticeIsometry φ f = f.comp φ.toCocompactMap := rfl

@[simp, grind =]
theorem compHomeomorphLatticeIsometry_apply (φ : X ≃ₜ X) (f : C₀(X, ℝ)) (x : X) :
    compHomeomorphLatticeIsometry φ f x = f (φ x) := rfl

@[simp]
theorem compHomeomorphLatticeIsometry_refl :
    compHomeomorphLatticeIsometry (Homeomorph.refl X) = 1 := by ext f x; simp

@[simp]
theorem compHomeomorphLatticeIsometry_trans (φ ψ : X ≃ₜ X) :
    compHomeomorphLatticeIsometry (φ.trans ψ) =
      compHomeomorphLatticeIsometry φ * compHomeomorphLatticeIsometry ψ := by ext f x; simp

@[simp]
theorem compHomeomorphLatticeIsometry_symm (φ : X ≃ₜ X) :
    compHomeomorphLatticeIsometry φ.symm = (compHomeomorphLatticeIsometry φ)⁻¹ := by
  ext f x; change f (φ.symm x) = f (φ.symm x); rfl

/-- Weighted composition `f ↦ (x ↦ a x * f (φ x))` bundled in `LatticeEquiv C₀(X, ℝ)`. -/
noncomputable def weightedBCFLatticeEquiv (φ : X ≃ₜ X) (a : X →ᵇ ℝ)
    (ha : ∃ m : ℝ, 0 < m ∧ ∀ x : X, m ≤ a x) : LatticeEquiv C₀(X, ℝ) :=
  let ha' : ∃ m M : ℝ, 0 < m ∧ ∀ x : X, m ≤ a.toContinuousMap x ∧ a.toContinuousMap x ≤ M :=
    let ⟨m, hm, hma⟩ := ha
    ⟨m, ‖a‖, hm, fun x ↦ ⟨hma x, (le_abs_self (a x)).trans (a.norm_coe_le_norm x)⟩⟩
  { toContinuousLinearEquiv :=
      ZeroAtInftyContinuousMap.toContinuousLinearEquiv
        (ZeroAtInftyContinuousMap.weightedLatticeEquiv φ a.toContinuousMap ha')
        (ZeroAtInftyContinuousMap.map_sup_weightedLatticeEquiv φ a.toContinuousMap ha')
    map_sup' := ZeroAtInftyContinuousMap.map_sup_weightedLatticeEquiv φ a.toContinuousMap ha' }

@[simp, grind =]
theorem weightedBCFLatticeEquiv_apply (φ : X ≃ₜ X) (a : X →ᵇ ℝ)
    (ha : ∃ m : ℝ, 0 < m ∧ ∀ x : X, m ≤ a x) (f : C₀(X, ℝ)) (x : X) :
    weightedBCFLatticeEquiv φ a ha f x = a x * f (φ x) := rfl

end Constructors

namespace LatticeEquiv

section C0Representation

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

/-- Underlying homeomorphism `φ_T : X ≃ₜ X` of `T : LatticeEquiv C₀(X, ℝ)`. -/
noncomputable def latticeHomeomorph (T : LatticeEquiv C₀(X, ℝ)) : X ≃ₜ X :=
  ZeroAtInftyContinuousMap.latticeHomeomorph T.toContinuousLinearEquiv.toLinearEquiv T.map_sup'

theorem latticeHomeomorph_def (T : LatticeEquiv C₀(X, ℝ)) :
    T.latticeHomeomorph =
      ZeroAtInftyContinuousMap.latticeHomeomorph T.toContinuousLinearEquiv.toLinearEquiv
        T.map_sup' := rfl

/-- Bounded continuous strictly positive weight `a_T : X →ᵇ ℝ` of `T : LatticeEquiv C₀(X, ℝ)`. -/
noncomputable def latticeWeight (T : LatticeEquiv C₀(X, ℝ)) : X →ᵇ ℝ :=
  let a :=
    ZeroAtInftyContinuousMap.latticeWeight T.toContinuousLinearEquiv.toLinearEquiv T.map_sup'
  let hb :=
    ZeroAtInftyContinuousMap.exists_bounds_latticeWeight T.toContinuousLinearEquiv.toLinearEquiv
      T.map_sup'
  BoundedContinuousFunction.ofNormedAddCommGroup a a.continuous hb.choose_spec.choose fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (ZeroAtInftyContinuousMap.latticeWeight_pos
      T.toContinuousLinearEquiv.toLinearEquiv T.map_sup' x)]
    exact (hb.choose_spec.choose_spec.2 x).2

@[simp]
theorem coe_latticeWeight (T : LatticeEquiv C₀(X, ℝ)) :
    (T.latticeWeight : X → ℝ) =
      ZeroAtInftyContinuousMap.latticeWeight T.toContinuousLinearEquiv.toLinearEquiv
        T.map_sup' := rfl

/-- Weighted-composition formula `(T f) x = T.latticeWeight x * f (T.latticeHomeomorph x)`. -/
theorem apply_eq_latticeWeight_mul (T : LatticeEquiv C₀(X, ℝ)) (f : C₀(X, ℝ)) (x : X) :
    T f x = T.latticeWeight x * f (T.latticeHomeomorph x) :=
  ZeroAtInftyContinuousMap.apply_eq_latticeWeight_mul T.toContinuousLinearEquiv.toLinearEquiv
    T.map_sup' f x

/-- `T.latticeWeight` is strictly positive at every point of `X`. -/
theorem latticeWeight_pos (T : LatticeEquiv C₀(X, ℝ)) (x : X) : 0 < T.latticeWeight x :=
  ZeroAtInftyContinuousMap.latticeWeight_pos T.toContinuousLinearEquiv.toLinearEquiv T.map_sup' x

/-- `T.latticeWeight` is uniformly bounded away from `0` on `X`. -/
theorem exists_lower_bound_latticeWeight (T : LatticeEquiv C₀(X, ℝ)) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : X, m ≤ T.latticeWeight x := by
  obtain ⟨m, _, hm, hbounds⟩ :=
    ZeroAtInftyContinuousMap.exists_bounds_latticeWeight T.toContinuousLinearEquiv.toLinearEquiv
      T.map_sup'
  exact ⟨m, hm, fun x ↦ (hbounds x).1⟩

/-- Uniqueness of `(φ, a)` in `(X ≃ₜ X) × (X →ᵇ ℝ)` representing `T : LatticeEquiv C₀(X, ℝ)`. -/
theorem eq_latticeHomeomorph_and_latticeWeight_of_forall_apply_eq (T : LatticeEquiv C₀(X, ℝ))
    {φ : X ≃ₜ X} {a : X →ᵇ ℝ} (ha_pos : ∀ x : X, 0 < a x)
    (hrep : ∀ (f : C₀(X, ℝ)) (x : X), T f x = a x * f (φ x)) :
    T.latticeHomeomorph = φ ∧ T.latticeWeight = a := by
  have hpt : ∀ x : X, φ x = T.latticeHomeomorph x ∧ a x = T.latticeWeight x := fun x ↦ by
    have hmul : ∀ f : C₀(X, ℝ), a x * f (φ x) = T.latticeWeight x * f (T.latticeHomeomorph x) :=
      fun f ↦ (hrep f x).symm.trans (T.apply_eq_latticeWeight_mul f x)
    have hx : φ x = T.latticeHomeomorph x := by
      by_contra hne
      obtain ⟨v, hv₁, hv₂⟩ :=
        ZeroAtInftyContinuousMap.exists_apply_eq_one_apply_eq_zero (𝕜 := ℝ) hne
      have hv := hmul v; rw [hv₁, mul_one, hv₂, mul_zero] at hv; exact (ha_pos x).ne' hv
    obtain ⟨u, hux, -⟩ := ZeroAtInftyContinuousMap.exists_apply_eq_one (𝕜 := ℝ) (φ x)
    have hu := hmul u; rw [hux, mul_one, ← hx, hux, mul_one] at hu; exact ⟨hx, hu⟩
  exact ⟨Homeomorph.ext fun x ↦ (hpt x).1.symm,
    BoundedContinuousFunction.ext fun x ↦ (hpt x).2.symm⟩

@[simp, grind =]
theorem latticeHomeomorph_weightedBCFLatticeEquiv (φ : X ≃ₜ X) (a : X →ᵇ ℝ)
    (ha : ∃ m : ℝ, 0 < m ∧ ∀ x : X, m ≤ a x) :
    (weightedBCFLatticeEquiv φ a ha).latticeHomeomorph = φ :=
  ((weightedBCFLatticeEquiv φ a ha).eq_latticeHomeomorph_and_latticeWeight_of_forall_apply_eq
    (fun x ↦ let ⟨_, hm, hma⟩ := ha; hm.trans_le (hma x)) fun _ _ ↦ rfl).1

@[simp, grind =]
theorem latticeWeight_weightedBCFLatticeEquiv (φ : X ≃ₜ X) (a : X →ᵇ ℝ)
    (ha : ∃ m : ℝ, 0 < m ∧ ∀ x : X, m ≤ a x) :
    (weightedBCFLatticeEquiv φ a ha).latticeWeight = a :=
  ((weightedBCFLatticeEquiv φ a ha).eq_latticeHomeomorph_and_latticeWeight_of_forall_apply_eq
    (fun x ↦ let ⟨_, hm, hma⟩ := ha; hm.trans_le (hma x)) fun _ _ ↦ rfl).2

/-- `φ_1 = Homeomorph.refl X` on `LatticeEquiv C₀(X, ℝ)`. -/
@[simp, grind =]
theorem latticeHomeomorph_one :
    (1 : LatticeEquiv C₀(X, ℝ)).latticeHomeomorph = Homeomorph.refl X :=
  ZeroAtInftyContinuousMap.latticeHomeomorph_refl

/-- `a_1 = 1` on `LatticeEquiv C₀(X, ℝ)`. -/
@[simp, grind =]
theorem latticeWeight_one :
    (1 : LatticeEquiv C₀(X, ℝ)).latticeWeight = 1 := by
  ext x
  change ZeroAtInftyContinuousMap.latticeWeight (LinearEquiv.refl ℝ C₀(X, ℝ)) (fun _ _ ↦ rfl) x = 1
  rw [ZeroAtInftyContinuousMap.latticeWeight_refl]; rfl

/-- Contravariant multiplication law `(S * T).latticeHomeomorph =
S.latticeHomeomorph.trans T.latticeHomeomorph` (`φ_{S * T} = φ_T ∘ φ_S`). -/
@[simp, grind =]
theorem latticeHomeomorph_mul (S T : LatticeEquiv C₀(X, ℝ)) :
    (S * T).latticeHomeomorph = S.latticeHomeomorph.trans T.latticeHomeomorph :=
  ZeroAtInftyContinuousMap.latticeHomeomorph_trans T.toContinuousLinearEquiv.toLinearEquiv
    T.map_sup' S.toContinuousLinearEquiv.toLinearEquiv S.map_sup' (S * T).map_sup'

/-- Inversion law `(T⁻¹).latticeHomeomorph = T.latticeHomeomorph.symm` on
`LatticeEquiv C₀(X, ℝ)`. -/
@[simp, grind =]
theorem latticeHomeomorph_inv (T : LatticeEquiv C₀(X, ℝ)) :
    T⁻¹.latticeHomeomorph = T.latticeHomeomorph.symm :=
  ZeroAtInftyContinuousMap.latticeHomeomorph_symm T.toContinuousLinearEquiv.toLinearEquiv
    T.map_sup' T⁻¹.map_sup'

/-- Multiplier cocycle law `a_{S * T}(x) = a_S(x) * a_T(φ_S(x))`. -/
@[simp, grind =]
theorem latticeWeight_mul_apply (S T : LatticeEquiv C₀(X, ℝ)) (x : X) :
    (S * T).latticeWeight x = S.latticeWeight x * T.latticeWeight (S.latticeHomeomorph x) :=
  ZeroAtInftyContinuousMap.latticeWeight_trans_apply T.toContinuousLinearEquiv.toLinearEquiv
    T.map_sup' S.toContinuousLinearEquiv.toLinearEquiv S.map_sup' (S * T).map_sup' x

/-- Inverse weight cocycle law `a_{T⁻¹}(x) = (a_T(φ_T⁻¹(x)))⁻¹`. -/
@[simp, grind =]
theorem latticeWeight_inv_apply (T : LatticeEquiv C₀(X, ℝ)) (x : X) :
    T⁻¹.latticeWeight x = (T.latticeWeight (T.latticeHomeomorph.symm x))⁻¹ :=
  ZeroAtInftyContinuousMap.latticeWeight_symm_apply T.toContinuousLinearEquiv.toLinearEquiv
    T.map_sup' T⁻¹.map_sup' x

/-- Operator norm identity `‖T‖ = ‖a_T‖_∞` on `C₀(X, ℝ)`. -/
theorem opNorm_eq_norm_latticeWeight (T : LatticeEquiv C₀(X, ℝ)) :
    ‖(T.toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ))‖ = ‖T.latticeWeight‖ := by
  let L : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ) := T.toContinuousLinearEquiv
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound L (norm_nonneg T.latticeWeight) fun f ↦ ?_
    refine (ZeroAtInftyContinuousMap.norm_le
      (mul_nonneg (norm_nonneg T.latticeWeight) (norm_nonneg f))).mpr fun x ↦ ?_
    change ‖T f x‖ ≤ ‖T.latticeWeight‖ * ‖f‖
    rw [T.apply_eq_latticeWeight_mul f x, norm_mul]
    exact mul_le_mul (T.latticeWeight.norm_coe_le_norm x)
      (ZeroAtInftyContinuousMap.norm_coe_le_norm f (T.latticeHomeomorph x))
      (norm_nonneg _) (norm_nonneg _)
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg L)).mpr fun x ↦ ?_
    obtain ⟨u, hux, hu_norm⟩ :=
      ZeroAtInftyContinuousMap.exists_apply_eq_one (𝕜 := ℝ) (T.latticeHomeomorph x)
    calc ‖T.latticeWeight x‖
        = ‖T.latticeWeight x * u (T.latticeHomeomorph x)‖ := by rw [hux, mul_one]
      _ = ‖L u x‖ := by rw [← T.apply_eq_latticeWeight_mul u x]; rfl
      _ ≤ ‖L u‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm (L u) x
      _ ≤ ‖L‖ * ‖u‖ := L.le_opNorm u
      _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left hu_norm (norm_nonneg L)
      _ = ‖L‖ := mul_one ‖L‖

end C0Representation

end LatticeEquiv

namespace LatticeIsometry

section C0Representation

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

/-- Underlying homeomorphism `φ_T : X ≃ₜ X` of `T : LatticeIsometry C₀(X, ℝ)`. -/
noncomputable def latticeHomeomorph (T : LatticeIsometry C₀(X, ℝ)) : X ≃ₜ X :=
  T.toLatticeEquiv.latticeHomeomorph

theorem latticeHomeomorph_def (T : LatticeIsometry C₀(X, ℝ)) :
    T.latticeHomeomorph = T.toLatticeEquiv.latticeHomeomorph := rfl

@[simp, grind =]
theorem latticeHomeomorph_toLatticeEquiv (T : LatticeIsometry C₀(X, ℝ)) :
    T.toLatticeEquiv.latticeHomeomorph = T.latticeHomeomorph := rfl

/-- Every `T : LatticeIsometry C₀(X, ℝ)` has unit weight `a_T = 1`. -/
@[simp, grind =]
theorem latticeWeight_toLatticeEquiv (T : LatticeIsometry C₀(X, ℝ)) :
    T.toLatticeEquiv.latticeWeight = 1 := by
  ext x
  change ZeroAtInftyContinuousMap.latticeWeight T.toLinearIsometryEquiv.toLinearEquiv T.map_sup' x =
    1
  rw [ZeroAtInftyContinuousMap.latticeWeight_eq_one_of_isometry T.toLinearIsometryEquiv T.map_sup']
  rfl

/-- Every `T : LatticeIsometry C₀(X, ℝ)` acts as `(T f) x = f (T.latticeHomeomorph x)`. -/
theorem apply_eq_comp_latticeHomeomorph (T : LatticeIsometry C₀(X, ℝ)) (f : C₀(X, ℝ)) (x : X) :
    T f x = f (T.latticeHomeomorph x) := by
  have h := T.toLatticeEquiv.apply_eq_latticeWeight_mul f x
  rw [latticeWeight_toLatticeEquiv, latticeHomeomorph_toLatticeEquiv] at h
  change T f x = (1 : ℝ) * f (T.latticeHomeomorph x) at h
  rwa [one_mul] at h

@[simp, grind =]
theorem compHomeomorphLatticeIsometry_latticeHomeomorph
    (T : LatticeIsometry C₀(X, ℝ)) :
    compHomeomorphLatticeIsometry T.latticeHomeomorph = T := by
  ext f x; simp [T.apply_eq_comp_latticeHomeomorph f x]

@[simp, grind =]
theorem latticeHomeomorph_compHomeomorphLatticeIsometry (φ : X ≃ₜ X) :
    (compHomeomorphLatticeIsometry φ).latticeHomeomorph = φ := by
  refine ((compHomeomorphLatticeIsometry φ).toLatticeEquiv
    |>.eq_latticeHomeomorph_and_latticeWeight_of_forall_apply_eq (φ := φ) (a := 1)
    (fun _ ↦ zero_lt_one) fun f x ↦ ?_).1
  simp

/-- `φ_1 = Homeomorph.refl X` on `LatticeIsometry C₀(X, ℝ)`. -/
@[simp, grind =]
theorem latticeHomeomorph_one :
    (1 : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph = Homeomorph.refl X :=
  LatticeEquiv.latticeHomeomorph_one

/-- Contravariant multiplication law `(S * T).latticeHomeomorph =
S.latticeHomeomorph.trans T.latticeHomeomorph` (`φ_{S * T} = φ_T ∘ φ_S`) on `LatticeIsometry`. -/
@[simp, grind =]
theorem latticeHomeomorph_mul (S T : LatticeIsometry C₀(X, ℝ)) :
    (S * T).latticeHomeomorph = S.latticeHomeomorph.trans T.latticeHomeomorph :=
  LatticeEquiv.latticeHomeomorph_mul S.toLatticeEquiv T.toLatticeEquiv

/-- Inversion law `T⁻¹.latticeHomeomorph = T.latticeHomeomorph.symm` on `LatticeIsometry`. -/
@[simp, grind =]
theorem latticeHomeomorph_inv (T : LatticeIsometry C₀(X, ℝ)) :
    T⁻¹.latticeHomeomorph = T.latticeHomeomorph.symm :=
  LatticeEquiv.latticeHomeomorph_inv T.toLatticeEquiv

end C0Representation

end LatticeIsometry

/-! ### 2. Local equicontinuity on compact subsets -/

section LocalEquicontinuity

/-- A family `F : ι → X → Y` is *locally equicontinuous* on `X` if `F` is equicontinuous on every
compact subset `K ⊆ X`. -/
def IsLocallyEquicontinuous {ι X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    (F : ι → X → Y) : Prop :=
  ∀ K : Set X, IsCompact K → EquicontinuousOn F K

theorem isLocallyEquicontinuous_def {ι X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    (F : ι → X → Y) :
    IsLocallyEquicontinuous F = (∀ K : Set X, IsCompact K → EquicontinuousOn F K) := rfl

@[simp, grind =]
theorem isLocallyEquicontinuous_iff {ι X Y : Type*} [TopologicalSpace X]
    [UniformSpace Y] {F : ι → X → Y} :
    IsLocallyEquicontinuous F ↔ ∀ K : Set X, IsCompact K → EquicontinuousOn F K := Iff.rfl

/-- By Heine–Cantor on `X → (ι →ᵤ Y)`, a locally equicontinuous family between uniform spaces is
uniformly equicontinuous on every compact set `K`. -/
theorem IsLocallyEquicontinuous.uniformEquicontinuousOn {ι X Y : Type*} [UniformSpace X]
    [UniformSpace Y] {F : ι → X → Y} (hF : IsLocallyEquicontinuous F) {K : Set X}
    (hK : IsCompact K) : UniformEquicontinuousOn F K := by
  rw [uniformEquicontinuousOn_iff_uniformContinuousOn]
  exact hK.uniformContinuousOn_of_continuous (equicontinuousOn_iff_continuousOn.mp (hF K hK))

/-- Metric `ε`-`δ` characterization of `IsLocallyEquicontinuous` on compact subsets. -/
theorem isLocallyEquicontinuous_iff_metric {ι X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {F : ι → X → Y} :
    IsLocallyEquicontinuous F ↔
      ∀ K : Set X, IsCompact K → ∀ ε > 0, ∃ δ > 0,
        ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → ∀ i : ι, dist (F i x) (F i y) < ε := by
  constructor
  · intro hF K hK ε hε
    rcases Filter.mem_inf_iff_superset.mp
        (hF.uniformEquicontinuousOn hK _ (Metric.dist_mem_uniformity hε)) with
      ⟨U, hU, V, hV, hUV⟩
    rcases Metric.mem_uniformity_dist.mp hU with ⟨δ, hδ, hδU⟩
    have hKV : K ×ˢ K ⊆ V := Filter.mem_principal.mp hV
    exact ⟨δ, hδ, fun x hx y hy hxy i ↦ hUV ⟨hδU hxy, hKV ⟨hx, hy⟩⟩ i⟩
  · intro h K hK
    refine UniformEquicontinuousOn.equicontinuousOn fun U hU ↦ ?_
    rcases Metric.mem_uniformity_dist.mp hU with ⟨ε, hε, hεU⟩
    obtain ⟨δ, hδ, hδ_bound⟩ := h K hK ε hε
    refine Filter.mem_inf_iff_superset.mpr
      ⟨{p : X × X | dist p.1 p.2 < δ}, Metric.dist_mem_uniformity hδ, K ×ˢ K,
        Filter.mem_principal_self _, ?_⟩
    rintro ⟨x, y⟩ ⟨hxy, hx, hy⟩ i
    exact hεU (hδ_bound x hx y hy hxy i)

/-- On locally compact spaces, `IsLocallyEquicontinuous F` coincides with `Equicontinuous F`. -/
theorem isLocallyEquicontinuous_iff_equicontinuous {ι X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [UniformSpace Y] {F : ι → X → Y} :
    IsLocallyEquicontinuous F ↔ Equicontinuous F := by
  refine ⟨fun hF x₀ U hU ↦ ?_, fun hF K _ ↦ hF.equicontinuousOn K⟩
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds x₀
  simpa only [nhdsWithin_eq_nhds.mpr hK_nhds] using hF K hK_comp x₀ (mem_of_mem_nhds hK_nhds) U hU

/-- Reindexing preserves `IsLocallyEquicontinuous`. -/
theorem IsLocallyEquicontinuous.comp_index {ι κ X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    {F : ι → X → Y} (hF : IsLocallyEquicontinuous F) (u : κ → ι) :
    IsLocallyEquicontinuous (fun k ↦ F (u k)) :=
  fun K hK x hx U hU ↦ (hF K hK x hx U hU).mono fun _ hy k ↦ hy (u k)

/-- If a group `G` acts by homeomorphisms `φ : G → X ≃ₜ X` with `φ g⁻¹ = (φ g).symm` and
`(φ g)_{g : G}` is locally equicontinuous, then `((φ g).symm)_{g : G}` is locally equicontinuous. -/
theorem isLocallyEquicontinuous_inv_of_group {G X : Type*} [Group G] [UniformSpace X]
    {φ : G → X ≃ₜ X} (hinv : ∀ g : G, φ g⁻¹ = (φ g).symm)
    (h : IsLocallyEquicontinuous (fun g : G ↦ (φ g : X → X))) :
    IsLocallyEquicontinuous (fun g : G ↦ ((φ g).symm : X → X)) := by
  have hcomp := h.comp_index (fun g : G ↦ g⁻¹)
  refine fun K hK x hx U hU ↦ (hcomp K hK x hx U hU).mono fun _ hy g ↦ ?_
  simpa only [hinv g] using hy g

/-- Specialization of `isLocallyEquicontinuous_inv_of_group` to any subgroup
`G : Subgroup (LatticeIsometry C₀(X, ℝ))` on a locally compact metric space `X`. -/
theorem isLocallyEquicontinuous_symm_of_subgroup {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    (h : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X))) :
    IsLocallyEquicontinuous
      (fun g : G ↦ (((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph).symm : X → X)) :=
  isLocallyEquicontinuous_inv_of_group
    (φ := fun g : G ↦ (g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph)
    (fun g ↦ by
      rw [Subgroup.coe_inv,
        LatticeIsometry.latticeHomeomorph_inv (g : LatticeIsometry C₀(X, ℝ))]) h

end LocalEquicontinuity

/-! ### 3. Concrete infinite-dimensional and symmetry-breaking display witnesses -/

section Witnesses

/-- Right-translation `f ↦ (x ↦ f (x + t))` in `LatticeIsometry C₀(ℝ, ℝ)`. -/
def addRightLatticeIsometry (t : ℝ) : LatticeIsometry C₀(ℝ, ℝ) :=
  compHomeomorphLatticeIsometry (Homeomorph.addRight t)

@[simp, grind =]
theorem addRightLatticeIsometry_apply (t : ℝ) (f : C₀(ℝ, ℝ)) (x : ℝ) :
    addRightLatticeIsometry t f x = f (x + t) := rfl

@[simp, grind =]
theorem latticeHomeomorph_addRightLatticeIsometry (t : ℝ) :
    (addRightLatticeIsometry t).latticeHomeomorph = Homeomorph.addRight t :=
  LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry (Homeomorph.addRight t)

/-- SOT-continuous representation `Multiplicative ℝ →ₜ* LatticeIsometry C₀(ℝ, ℝ)` by translations.
-/
noncomputable def addRightRep : Multiplicative ℝ →ₜ* LatticeIsometry C₀(ℝ, ℝ) where
  toFun g := addRightLatticeIsometry (Multiplicative.toAdd g)
  map_one' := by ext f x; simp [addRightLatticeIsometry]
  map_mul' _ _ := by ext f x; simp [addRightLatticeIsometry, add_assoc]
  continuous_toFun := by
    rw [LatticeIsometry.continuous_iff_forall_continuous_eval]
    intro f; rw [Metric.continuous_iff]; intro g₀ ε hε
    obtain ⟨δ, hδ, huc⟩ :=
      Metric.uniformContinuous_iff.mp (ZeroAtInftyContinuousMap.uniformContinuous f)
        (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun g hg ↦ ?_⟩
    have hdist_add : dist (Multiplicative.toAdd g) (Multiplicative.toAdd g₀) < δ := hg
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((ZeroAtInftyContinuousMap.norm_le (half_pos hε).le).mpr fun x ↦ ?_)
      (half_lt_self hε)
    have hpt : dist (x + Multiplicative.toAdd g) (x + Multiplicative.toAdd g₀) < δ := by
      simpa only [dist_add_left] using hdist_add
    simpa only [sub_apply, addRightLatticeIsometry_apply, ← dist_eq_norm]
      using (huc hpt).le

@[simp, grind =]
theorem addRightRep_apply (g : Multiplicative ℝ) (f : C₀(ℝ, ℝ)) (x : ℝ) :
    addRightRep g f x = f (x + Multiplicative.toAdd g) := rfl

@[simp, grind =]
theorem latticeHomeomorph_addRightRep (g : Multiplicative ℝ) :
    (addRightRep g).latticeHomeomorph = Homeomorph.addRight (Multiplicative.toAdd g) :=
  latticeHomeomorph_addRightLatticeIsometry (Multiplicative.toAdd g)

/-- `addRightRep : Multiplicative ℝ →ₜ* LatticeIsometry C₀(ℝ, ℝ)` is topologically faithful. -/
theorem isTopologicallyFaithful_addRightRep :
    IsTopologicallyFaithful addRightRep := by
  have hinj : Function.Injective addRightRep := fun g₁ g₂ h ↦ by
    let t₁ := Multiplicative.toAdd g₁
    let t₂ := Multiplicative.toAdd g₂
    let f₀ : C₀(ℝ, ℝ) := addRightLatticeIsometry (-t₂) ZeroAtInftyContinuousMap.invOneAddSq
    have hval : addRightRep g₁ f₀ 0 = addRightRep g₂ f₀ 0 := by rw [h]
    have hval' : (1 + (t₁ - t₂) ^ 2)⁻¹ = (1 : ℝ) := by
      simpa [f₀, t₁, t₂, sub_eq_add_neg] using hval
    have hsq : (t₁ - t₂) ^ 2 = 0 := by linarith [inv_eq_one.mp hval']
    exact Multiplicative.toAdd.injective (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  refine ⟨Topology.isInducing_iff_nhds.mpr fun g₀ ↦
    le_antisymm (addRightRep.continuous.tendsto g₀).le_comap ?_, hinj⟩
  intro U hU
  let t₀ := Multiplicative.toAdd g₀
  let f₀ : C₀(ℝ, ℝ) := addRightLatticeIsometry (-t₀) ZeroAtInftyContinuousMap.invOneAddSq
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hεU⟩
  let η : ℝ := 1 - (1 + ε ^ 2)⁻¹
  have hη_pos : 0 < η :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (sq_pos_of_pos hε)))
  have hev_cont : Continuous (fun T : LatticeIsometry C₀(ℝ, ℝ) ↦ T f₀ 0) :=
    ((continuous_eval_const (F := ℝ →ᵇ ℝ) (0 : ℝ)).comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous).comp
      (continuous_eval_const (F := LatticeIsometry C₀(ℝ, ℝ)) f₀)
  refine Filter.mem_comap.mpr
    ⟨(fun T : LatticeIsometry C₀(ℝ, ℝ) ↦ T f₀ 0) ⁻¹' Metric.ball (1 : ℝ) η,
      hev_cont.continuousAt.preimage_mem_nhds
        (Metric.mem_nhds_iff.mpr ⟨η, hη_pos, fun y hy ↦ by
          have hy' : dist y 1 < η := by
            simpa [addRightRep_apply, f₀, addRightLatticeIsometry_apply, t₀,
              ZeroAtInftyContinuousMap.invOneAddSq_apply] using hy
          exact Metric.mem_ball.mpr hy'⟩),
      fun g hg ↦ hεU ?_⟩
  · rw [Metric.mem_ball]; change |Multiplicative.toAdd g - t₀| < ε
    have hball : dist ((1 + (Multiplicative.toAdd g - t₀) ^ 2)⁻¹ : ℝ) 1 < η := by
      have hg' : dist (addRightRep g f₀ 0) 1 < η := Metric.mem_ball.mp hg
      simpa only [addRightRep_apply, f₀, addRightLatticeIsometry_apply, zero_add,
        ZeroAtInftyContinuousMap.invOneAddSq_apply, sub_eq_add_neg] using hg'
    have hgt_inv : (1 + ε ^ 2)⁻¹ < (1 + (Multiplicative.toAdd g - t₀) ^ 2)⁻¹ := by
      have hge1 : 1 ≤ 1 + (Multiplicative.toAdd g - t₀) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ hge1))] at hball
      linarith
    have hlt_sq : (Multiplicative.toAdd g - t₀) ^ 2 < ε ^ 2 := by
      have hpos_den : 0 < 1 + (Multiplicative.toAdd g - t₀) ^ 2 := by positivity
      have hpos_eps : 0 < 1 + ε ^ 2 := by positivity
      linarith [(inv_lt_inv₀ hpos_eps hpos_den).mp hgt_inv]
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hlt_sq hε.le)

/-- The homeomorphism family of `addRightRep` on `ℝ` is locally equicontinuous. -/
theorem isLocallyEquicontinuous_addRightRep :
    IsLocallyEquicontinuous
      (fun g : Multiplicative ℝ ↦ ((addRightRep g).latticeHomeomorph : ℝ → ℝ)) := by
  rw [isLocallyEquicontinuous_iff_metric]
  refine fun _ _ ε hε ↦ ⟨ε, hε, fun x _ y _ hxy g ↦ ?_⟩
  rw [latticeHomeomorph_addRightRep]
  change dist (x + Multiplicative.toAdd g) (y + Multiplicative.toAdd g) < ε
  rwa [dist_add_right]

/-- Weighted supremum seminorm `f ↦ ‖(2 + sin ·) f‖_∞` on `C₀(ℝ, ℝ)`. -/
noncomputable def weightedRealSeminorm : Seminorm ℝ C₀(ℝ, ℝ) :=
  (normSeminorm ℝ C₀(ℝ, ℝ)).comp
    (BoundedContinuousFunction.mulZeroAtInftyCLM BoundedContinuousFunction.shiftSinWeight
      ).toLinearMap

@[simp, grind =]
theorem weightedRealSeminorm_apply (f : C₀(ℝ, ℝ)) :
    weightedRealSeminorm f =
      ‖BoundedContinuousFunction.mulZeroAtInftyCLM BoundedContinuousFunction.shiftSinWeight f‖ :=
  rfl

/-- `weightedRealSeminorm` is an equivalent lattice norm on infinite-dimensional `C₀(ℝ, ℝ)`. -/
theorem isLatticeEquivNorm_weightedRealSeminorm :
    IsLatticeEquivNorm weightedRealSeminorm := by
  let M := BoundedContinuousFunction.mulZeroAtInftyCLM BoundedContinuousFunction.shiftSinWeight
  have hnorm_apply : ∀ (f : C₀(ℝ, ℝ)) (x : ℝ), ‖M f x‖ = (2 + Real.sin x) * |f x| := fun f x ↦ by
    change |(2 + Real.sin x) * f x| = _
    rw [abs_mul, abs_of_nonneg (by linarith [Real.neg_one_le_sin x])]
  refine ⟨fun f g hfg ↦ ?_, 1, 3, zero_lt_one, fun f ↦ ⟨?_, ?_⟩⟩
  · change ‖M f‖ ≤ ‖M g‖
    refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg (M g))).mpr fun x ↦ ?_
    rw [hnorm_apply f x]
    exact (mul_le_mul_of_nonneg_left (hfg x) (by linarith [Real.neg_one_le_sin x])).trans
      ((hnorm_apply g x).symm ▸ ZeroAtInftyContinuousMap.norm_coe_le_norm (M g) x)
  · rw [one_mul]; change ‖f‖ ≤ ‖M f‖
    refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg (M f))).mpr fun x ↦ ?_
    calc ‖f x‖ = 1 * |f x| := (one_mul |f x|).symm
      _ ≤ (2 + Real.sin x) * |f x| :=
          mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_sin x]) (abs_nonneg _)
      _ ≤ ‖M f‖ := (hnorm_apply f x).symm ▸ ZeroAtInftyContinuousMap.norm_coe_le_norm (M f) x
  · change ‖M f‖ ≤ 3 * ‖f‖
    refine (ZeroAtInftyContinuousMap.norm_le (mul_nonneg (by norm_num) (norm_nonneg f))).mpr
      fun x ↦ ?_
    rw [hnorm_apply f x]
    exact mul_le_mul (by linarith [Real.sin_le_one x])
      (ZeroAtInftyContinuousMap.norm_coe_le_norm f x) (abs_nonneg _) (by norm_num)

/-- Homeomorphism of `Fin 3` induced by `u : ℤˣ`: `1` is `refl` and `-1` swaps `0` and `1`. -/
def swapFin3Homeomorph (u : ℤˣ) : Fin 3 ≃ₜ Fin 3 where
  toEquiv := if u = 1 then Equiv.refl (Fin 3) else Equiv.swap 0 1
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

@[simp]
theorem swapFin3Homeomorph_apply (u : ℤˣ) (i : Fin 3) :
    swapFin3Homeomorph u i = (if u = 1 then Equiv.refl (Fin 3) else Equiv.swap 0 1) i := rfl

/-- Representation `ℤˣ →ₜ* LatticeIsometry C₀(Fin 3, ℝ)` acting by `swapFin3Homeomorph`. -/
noncomputable def swapFin3Rep : ℤˣ →ₜ* LatticeIsometry C₀(Fin 3, ℝ) where
  toFun u := compHomeomorphLatticeIsometry (swapFin3Homeomorph u)
  map_one' := by ext f i; simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> ext f i <;> fin_cases i <;> simp
  continuous_toFun := continuous_of_discreteTopology

@[simp, grind =]
theorem swapFin3Rep_apply (u : ℤˣ) (f : C₀(Fin 3, ℝ)) (i : Fin 3) :
    swapFin3Rep u f i = f (swapFin3Homeomorph u i) := rfl

/-- Symmetry-breaking equivalent lattice norm `f ↦ max |f 0| |f 1| + |f 2|` on `C₀(Fin 3, ℝ)`. -/
def fin3DisplaySeminorm : Seminorm ℝ C₀(Fin 3, ℝ) where
  toFun f := max |f 0| |f 1| + |f 2|
  map_zero' := by simp
  add_le' f g := by
    have h01 : max |(f + g) 0| |(f + g) 1| ≤ max |f 0| |f 1| + max |g 0| |g 1| :=
      max_le ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
        ((abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
    have h2 : |(f + g) 2| ≤ |f 2| + |g 2| := abs_add_le (f 2) (g 2)
    linarith
  neg' f := by simp
  smul' r f := by
    change max |r * f 0| |r * f 1| + |r * f 2| = |r| * (max |f 0| |f 1| + |f 2|)
    rw [abs_mul, abs_mul, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg r), mul_add]

@[simp, grind =]
theorem fin3DisplaySeminorm_apply (f : C₀(Fin 3, ℝ)) :
    fin3DisplaySeminorm f = max |f 0| |f 1| + |f 2| := rfl

/-- `fin3DisplaySeminorm` is an equivalent lattice norm on `C₀(Fin 3, ℝ)`. -/
theorem isLatticeEquivNorm_fin3DisplaySeminorm :
    IsLatticeEquivNorm fin3DisplaySeminorm := by
  refine ⟨fun f g hfg ↦ add_le_add (max_le_max (hfg 0) (hfg 1)) (hfg 2),
    1, 2, zero_lt_one, fun f ↦ ⟨?_, ?_⟩⟩
  · rw [one_mul]
    refine (ZeroAtInftyContinuousMap.norm_le
      (apply_nonneg fin3DisplaySeminorm f)).mpr fun i ↦ ?_
    fin_cases i
    · change |f 0| ≤ max |f 0| |f 1| + |f 2|; linarith [le_max_left |f 0| |f 1|, abs_nonneg (f 2)]
    · change |f 1| ≤ max |f 0| |f 1| + |f 2|; linarith [le_max_right |f 0| |f 1|, abs_nonneg (f 2)]
    · change |f 2| ≤ max |f 0| |f 1| + |f 2|; linarith [abs_nonneg (f 0), le_max_left |f 0| |f 1|]
  · have h01 : max |f 0| |f 1| ≤ ‖f‖ :=
      max_le (ZeroAtInftyContinuousMap.norm_coe_le_norm f 0)
        (ZeroAtInftyContinuousMap.norm_coe_le_norm f 1)
    have h2 : |f 2| ≤ ‖f‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm f 2
    change max |f 0| |f 1| + |f 2| ≤ 2 * ‖f‖; linarith

private def fin3Basis (k : Fin 3) : C₀(Fin 3, ℝ) where
  toFun i := if i = k then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by simp [cocompact_eq_bot]

@[simp]
private lemma fin3Basis_apply (k i : Fin 3) :
    fin3Basis k i = if i = k then 1 else 0 := rfl

private lemma fin3DisplaySeminorm_basis (k : Fin 3) :
    fin3DisplaySeminorm (fin3Basis k) = 1 := by fin_cases k <;> simp

/-- `swapFin3Rep : ℤˣ →ₜ* LatticeIsometry C₀(Fin 3, ℝ)` is a display of `ℤˣ`, witnessed by
`fin3DisplaySeminorm`. -/
theorem hasDisplay_swapFin3Rep : HasDisplay swapFin3Rep := by
  rw [hasDisplay_iff_exists_seminorm]
  have hinj : Function.Injective swapFin3Rep := fun u v h ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl
    · rfl
    · exfalso
      have h0 : swapFin3Rep 1 (fin3Basis 0) 0 = swapFin3Rep (-1) (fin3Basis 0) 0 := by rw [h]
      simp at h0
    · exfalso
      have h0 : swapFin3Rep (-1) (fin3Basis 0) 0 = swapFin3Rep 1 (fin3Basis 0) 0 := by rw [h]
      simp at h0
    · rfl
  refine ⟨(swapFin3Rep.continuous.isClosedEmbedding hinj).isEmbedding, fin3DisplaySeminorm,
    isLatticeEquivNorm_fin3DisplaySeminorm, ?_⟩
  ext T; constructor
  · rintro ⟨u, rfl⟩ f
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · simp only [LatticeIsometry.toLatticeEquiv_apply, fin3DisplaySeminorm_apply,
        swapFin3Rep_apply, swapFin3Homeomorph_apply]
      have hne : (-1 : ℤˣ) ≠ 1 := by decide
      have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
      simp [hne, h2, max_comm]
  · intro hT
    have ha_one : ∀ i : Fin 3, T.latticeWeight i = 1 := fun i ↦ by
      have himg : T (fin3Basis (T.latticeHomeomorph i)) = T.latticeWeight i • fin3Basis i := by
        ext j
        rw [T.apply_eq_latticeWeight_mul, smul_apply, smul_eq_mul,
          fin3Basis_apply, fin3Basis_apply]
        simp only [T.latticeHomeomorph.injective.eq_iff]
        split_ifs with hji
        · rw [hji]
        · ring
      have hN := hT (fin3Basis (T.latticeHomeomorph i))
      rw [himg, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (T.latticeWeight_pos i),
        fin3DisplaySeminorm_basis, fin3DisplaySeminorm_basis, mul_one] at hN
      exact hN
    have hpair : fin3DisplaySeminorm
        (fin3Basis (T.latticeHomeomorph 0) + fin3Basis (T.latticeHomeomorph 1)) = 1 := by
      have himg : T (fin3Basis (T.latticeHomeomorph 0) + fin3Basis (T.latticeHomeomorph 1)) =
          fin3Basis 0 + fin3Basis 1 := by
        ext j; rw [T.apply_eq_latticeWeight_mul, ha_one j, one_mul]
        change fin3Basis (T.latticeHomeomorph 0) (T.latticeHomeomorph j) +
          fin3Basis (T.latticeHomeomorph 1) (T.latticeHomeomorph j) =
          fin3Basis 0 j + fin3Basis 1 j
        simp only [fin3Basis_apply, T.latticeHomeomorph.injective.eq_iff]
      have hN := hT (fin3Basis (T.latticeHomeomorph 0) + fin3Basis (T.latticeHomeomorph 1))
      rw [himg] at hN
      have h01 : fin3DisplaySeminorm (fin3Basis 0 + fin3Basis 1) = 1 := by simp
      linarith
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin 3, T.latticeHomeomorph 0 = c₀ := ⟨_, rfl⟩
    obtain ⟨c₁, hc₁⟩ : ∃ c₁ : Fin 3, T.latticeHomeomorph 1 = c₁ := ⟨_, rfl⟩
    obtain ⟨c₂, hc₂⟩ : ∃ c₂ : Fin 3, T.latticeHomeomorph 2 = c₂ := ⟨_, rfl⟩
    have h01_ne : c₀ ≠ c₁ := fun h ↦ by
      have := T.latticeHomeomorph.injective (hc₀.trans (h.trans hc₁.symm)); omega
    have h02_ne : c₀ ≠ c₂ := fun h ↦ by
      have := T.latticeHomeomorph.injective (hc₀.trans (h.trans hc₂.symm)); omega
    have h12_ne : c₁ ≠ c₂ := fun h ↦ by
      have := T.latticeHomeomorph.injective (hc₁.trans (h.trans hc₂.symm)); omega
    rw [hc₀, hc₁] at hpair
    have hcases : (c₀ = 0 ∧ c₁ = 1 ∧ c₂ = 2) ∨ (c₀ = 1 ∧ c₁ = 0 ∧ c₂ = 2) := by
      fin_cases c₀ <;> fin_cases c₁ <;> fin_cases c₂ <;> simp_all [fin3DisplaySeminorm_apply]
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨1, LatticeEquiv.ext fun f ↦ ZeroAtInftyContinuousMap.ext fun i ↦ ?_⟩
      rw [T.apply_eq_latticeWeight_mul, ha_one i, one_mul]
      fin_cases i <;> simp [hc₀, hc₁, hc₂]
    · refine ⟨-1, LatticeEquiv.ext fun f ↦ ZeroAtInftyContinuousMap.ext fun i ↦ ?_⟩
      rw [T.apply_eq_latticeWeight_mul, ha_one i, one_mul]
      fin_cases i <;> simp [hne, h2, hc₀, hc₁, hc₂]

/-- `ℤˣ` is displayable on `C₀(Fin 3, ℝ)`. -/
theorem isDisplayableOn_units_int_fin3 :
    IsDisplayableOn ℤˣ C₀(Fin 3, ℝ) :=
  ⟨swapFin3Rep, hasDisplay_swapFin3Rep⟩

end Witnesses

end Papers.arxiv_2405_11148

end
