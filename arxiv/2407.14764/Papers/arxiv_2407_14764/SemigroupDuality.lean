module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Gouveia, Amy Wiebe, "A Yannakakis-type
   theorem for lifts of affine semigroups", arXiv:2407.14764, https://arxiv.org/abs/2407.14764,
   DOI: https://doi.org/10.1137/24m1683470. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.AffineMonoid.HilbertBasis
public import Papers.arxiv_2407_14764.EuclideanLattice

import TauCeti.Geometry.Convex.Cone.FiniteDuality
import TauCeti.Geometry.Convex.Cone.FiniteGeneration

/-!
# Dual Cones, Dual Semigroups, Positivity, Biduality, and Minimal Generating Sets

Duality theory and canonical minimal generating sets for affine semigroups in
`EuclideanSpace ℝ (Fin n)` under standard Lean axioms: ambient and intrinsic dual cones
(`ambientDualCone`, `dualCone`), dual affine semigroups (`dualSemigroup`), identification with
`ℕ`-valued additive homomorphisms (`dualSemigroupEquivHom`), failure of biduality on `ℤⁿ`
(`dualSemigroup_stdLatticeSemigroup`), positive affine semigroups (`IsPositiveSemigroup`,
`IsPositiveAffineSemigroup`), cone/lattice/semigroup biduality (`realCone_dualSemigroup`,
`diffLattice_dualSemigroup`, `dualSemigroup_dualSemigroup`), planar dual semigroup benchmarks
(`dualCone_ex22Semigroup`, `dualSemigroup_ex22Semigroup`), and existence/uniqueness of minimal
generating sets (`minGenSet`, `existsUnique_minimal_generating_set`, `IsMinimalGeneratingFamily`).

## Main declarations

- `Papers.«arxiv-2407.14764».ambientDualCone`, `Papers.«arxiv-2407.14764».dualCone`,
  `Papers.«arxiv-2407.14764».dualSemigroup`,
  `Papers.«arxiv-2407.14764».IsAffineSemigroup.dualSemigroup`,
  `Papers.«arxiv-2407.14764».isNormalSemigroup_dualSemigroup`
- `Papers.«arxiv-2407.14764».dualSemigroupEquivHom`,
  `Papers.«arxiv-2407.14764».dualSemigroupEquivHom_apply`,
  `Papers.«arxiv-2407.14764».coe_dualSemigroupEquivHom_apply`,
  `Papers.«arxiv-2407.14764».inner_dualSemigroupEquivHom_symm`
- `Papers.«arxiv-2407.14764».stdLatticeSemigroup`,
  `Papers.«arxiv-2407.14764».dualSemigroup_stdLatticeSemigroup`,
  `Papers.«arxiv-2407.14764».IsPositiveSemigroup`,
  `Papers.«arxiv-2407.14764».IsPositiveAffineSemigroup`
- `Papers.«arxiv-2407.14764».realCone_dualSemigroup`,
  `Papers.«arxiv-2407.14764».diffLattice_dualSemigroup`,
  `Papers.«arxiv-2407.14764».dualSemigroup_dualSemigroup`,
  `Papers.«arxiv-2407.14764».dualSemigroup_dualSemigroup_of_isNormal`,
  `Papers.«arxiv-2407.14764».dualCone_ex22Semigroup`,
  `Papers.«arxiv-2407.14764».dualSemigroup_ex22Semigroup`
- `Papers.«arxiv-2407.14764».minGenSet`,
  `Papers.«arxiv-2407.14764».existsUnique_minimal_generating_set`,
  `Papers.«arxiv-2407.14764».IsMinimalGeneratingFamily`,
  `Papers.«arxiv-2407.14764».isMinimalGeneratingFamily_iff`

## Source correspondence

Corresponds to `arXiv:2407.14764` (`Integer_slack.tex`):
- `\label{sec:bg}`: `ambientDualCone`, `dualCone`, `dualSemigroup`,
  `IsAffineSemigroup.dualSemigroup`, `isNormalSemigroup_dualSemigroup`,
  `dualSemigroupEquivHom`, `stdLatticeSemigroup`, `dualSemigroup_stdLatticeSemigroup`,
  `dualSemigroup_dualSemigroup_stdLatticeSemigroup`, `IsPositiveSemigroup`,
  `IsPositiveAffineSemigroup`.
- `\label{lem:semigroup_dual_properties}`: `realCone_dualSemigroup`, `diffLattice_dualSemigroup`,
  `dualSemigroup_dualSemigroup`, `dualSemigroup_dualSemigroup_of_isNormal`.
- `\label{ex:affine_dual}`: `isPositiveAffineSemigroup_ex22Semigroup`, `dualCone_ex22Semigroup`,
  `dualSemigroup_ex22Semigroup`.
- `\label{lem:pos_mingenset}`: `minGenSet`, `closure_minGenSet`, `minimal_minGenSet`,
  `zero_notMem_minGenSet`, `mem_minGenSet_iff`, `existsUnique_minimal_generating_set`,
  `finset_closure_eq_and_minimal_iff_eq_minGenSet`, `IsMinimalGeneratingFamily`,
  `isMinimalGeneratingFamily_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2407_14764

open Function
open scoped InnerProductSpace
local notation "E" => EuclideanSpace ℝ

/-! ### 4. Dual Cones, Dual Semigroups, Positivity, and Biduality -/

section Duality
variable {n : ℕ}

private lemma inner_eq_zero_of_mem_span {S : Set (E (Fin n))} {u z : E (Fin n)}
    (hS : ∀ x ∈ S, ⟪u, x⟫_ℝ = 0) (hz : z ∈ Submodule.span ℝ S) : ⟪u, z⟫_ℝ = 0 :=
  Submodule.span_induction hS (inner_zero_right u)
    (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
    (fun r _ _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hz

/-- The ambient dual cone `K* = {y ∈ ℝⁿ | ∀ x ∈ K, 0 ≤ ⟨x, y⟩}` of a pointed cone `K ⊆ ℝⁿ`. -/
noncomputable def ambientDualCone (K : PointedCone ℝ (E (Fin n))) : PointedCone ℝ (E (Fin n)) where
  carrier := {y | ∀ x ∈ K, 0 ≤ ⟪x, y⟫_ℝ}
  zero_mem' _ _ := by simp
  add_mem' hy₁ hy₂ x hx := by rw [inner_add_right]; exact add_nonneg (hy₁ x hx) (hy₂ x hx)
  smul_mem' c {y} hy x hx := by
    change 0 ≤ ⟪x, (c : ℝ) • y⟫_ℝ; rw [inner_smul_right]; exact mul_nonneg c.2 (hy x hx)
lemma ambientDualCone_def (K : PointedCone ℝ (E (Fin n))) :
    (ambientDualCone K : Set (E (Fin n))) = {y | ∀ x ∈ K, 0 ≤ ⟪x, y⟫_ℝ} := by rfl
@[simp, grind =] lemma mem_ambientDualCone_iff {K : PointedCone ℝ (E (Fin n))} {y : E (Fin n)} :
    y ∈ ambientDualCone K ↔ ∀ x ∈ K, 0 ≤ ⟪x, y⟫_ℝ := by rfl

/-- A vector lies in `ambientDualCone (PointedCone.hull ℝ S)` iff it has nonnegative inner product
with every generator in `S`. -/
@[grind =] theorem mem_ambientDualCone_hull_iff {S : Set (E (Fin n))} {y : E (Fin n)} :
    y ∈ ambientDualCone (PointedCone.hull ℝ S) ↔ ∀ x ∈ S, 0 ≤ ⟪x, y⟫_ℝ :=
  ⟨fun hy x hx ↦ hy x (PointedCone.subset_hull hx), fun hy _ hx ↦ Submodule.span_induction
    (p := fun w _ ↦ 0 ≤ ⟪w, y⟫_ℝ) (fun z hz ↦ hy z hz) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [inner_add_left]; exact add_nonneg ha hb)
    (fun c a _ ha ↦ by change 0 ≤ ⟪(c : ℝ) • a, y⟫_ℝ; rw [inner_smul_left]; exact mul_nonneg c.2 ha)
    hx⟩

/-- The intrinsic dual cone `K_Γ* = span(Λ_Γ) ∩ (K_Γ)*` inside `latticeSpan (diffLattice Γ)`. -/
noncomputable def dualCone (Γ : AddSubmonoid (E (Fin n))) : PointedCone ℝ (E (Fin n)) :=
  PointedCone.ofSubmodule (latticeSpan (diffLattice Γ)) ⊓ ambientDualCone (realCone Γ)
lemma dualCone_def (Γ : AddSubmonoid (E (Fin n))) : dualCone Γ =
    PointedCone.ofSubmodule (latticeSpan (diffLattice Γ)) ⊓ ambientDualCone (realCone Γ) := by rfl
@[simp, grind =] lemma mem_dualCone_iff {Γ : AddSubmonoid (E (Fin n))} {y : E (Fin n)} :
    y ∈ dualCone Γ ↔ y ∈ latticeSpan (diffLattice Γ) ∧ ∀ x ∈ realCone Γ, 0 ≤ ⟪x, y⟫_ℝ := by rfl

/-- When `latticeSpan (diffLattice Γ) = ⊤`, the intrinsic dual cone equals `ambientDualCone`. -/
theorem dualCone_eq_ambientDualCone_of_span_eq_top {Γ : AddSubmonoid (E (Fin n))}
    (hspan : latticeSpan (diffLattice Γ) = ⊤) : dualCone Γ = ambientDualCone (realCone Γ) := by
  ext y; simp [hspan]

/-- The dual semigroup `Γ* = Λ_Γ* ∩ K_Γ*` of an additive submonoid `Γ ⊆ ℝⁿ`. -/
noncomputable def dualSemigroup (Γ : AddSubmonoid (E (Fin n))) : AddSubmonoid (E (Fin n)) :=
  (dualLattice (diffLattice Γ)).toAddSubmonoid ⊓ (ambientDualCone (realCone Γ)).toAddSubmonoid
lemma dualSemigroup_def (Γ : AddSubmonoid (E (Fin n))) : dualSemigroup Γ =
    (dualLattice (diffLattice Γ)).toAddSubmonoid ⊓
      (ambientDualCone (realCone Γ)).toAddSubmonoid := by rfl
@[grind =] lemma mem_dualSemigroup_iff {Γ : AddSubmonoid (E (Fin n))} {y : E (Fin n)} :
    y ∈ dualSemigroup Γ ↔
      y ∈ dualLattice (diffLattice Γ) ∧ y ∈ ambientDualCone (realCone Γ) := by rfl

/-- `dualSemigroup Γ` coincides with `(dualLattice (diffLattice Γ)) ⊓ (dualCone Γ)`. -/
theorem dualSemigroup_eq_inf_dualCone (Γ : AddSubmonoid (E (Fin n))) :
    dualSemigroup Γ =
      (dualLattice (diffLattice Γ)).toAddSubmonoid ⊓ (dualCone Γ).toAddSubmonoid := by
  ext y; rw [mem_dualSemigroup_iff, AddSubmonoid.mem_inf, AddSubgroup.mem_toAddSubmonoid,
    Submodule.mem_toAddSubmonoid, mem_dualCone_iff, mem_ambientDualCone_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₁.1, h₂⟩, fun ⟨h₁, _, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Membership in `dualSemigroup Γ` is equivalent to membership in `dualLattice (diffLattice Γ)`
together with nonnegative inner product against every element of `Γ`. -/
theorem mem_dualSemigroup_iff_forall_mem {Γ : AddSubmonoid (E (Fin n))} {y : E (Fin n)} :
    y ∈ dualSemigroup Γ ↔ y ∈ dualLattice (diffLattice Γ) ∧ ∀ x ∈ Γ, 0 ≤ ⟪x, y⟫_ℝ := by
  rw [mem_dualSemigroup_iff, realCone_def, mem_ambientDualCone_hull_iff]
  simp only [SetLike.mem_coe]

/-- Additive homomorphism embedding integral characters of `subspaceLattice Λ` into `ℝⁿ`. -/
noncomputable def charToDual {Λ : AddSubgroup (E (Fin n))} (hΛ : IsEuclideanLattice Λ) :
    (subspaceLattice Λ →+ ℤ) →+ E (Fin n) :=
  (latticeSpan Λ).subtype.toAddMonoidHom.comp
    ((latticeSpanDualEquiv Λ).symm.toLinearMap.toAddMonoidHom.comp
      hΛ.isIntegralLattice_subspaceLattice.realCharacter)

private lemma inner_charToDual {Λ : AddSubgroup (E (Fin n))} (hΛ : IsEuclideanLattice Λ)
    (m : subspaceLattice Λ →+ ℤ) (u : latticeSpan Λ) :
    ⟪(u : E (Fin n)), charToDual hΛ m⟫_ℝ =
      hΛ.isIntegralLattice_subspaceLattice.realCharacter m u :=
  (real_inner_comm _ _).trans
    (inner_latticeSpanDualEquiv_symm (hΛ.isIntegralLattice_subspaceLattice.realCharacter m) u)

private lemma range_charToDual {Λ : AddSubgroup (E (Fin n))} (hΛ : IsEuclideanLattice Λ) :
    (charToDual hΛ).range = dualLattice Λ := by
  have hi := hΛ.isIntegralLattice_subspaceLattice; ext w
  simp only [AddMonoidHom.mem_range, mem_dualLattice_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨hwW, hwZ⟩ ↦ ?_⟩
  · subst hm; refine ⟨((latticeSpanDualEquiv Λ).symm (hi.realCharacter m)).2, fun v hv ↦ ?_⟩
    let u : subspaceLattice Λ := ⟨⟨v, Submodule.subset_span hv⟩, mem_subspaceLattice_iff.mpr hv⟩
    exact ⟨m u, (real_inner_comm _ _).trans
      ((inner_charToDual hΛ m u.1).trans (hi.realCharacter_apply m u))⟩
  · obtain ⟨m, hm⟩ := (hi.exists_realCharacter_eq_iff
      (φ := latticeSpanDualEquiv Λ ⟨w, hwW⟩)).mpr fun u ↦
        hwZ u.1.1 (mem_subspaceLattice_iff.mp u.2)
    exact ⟨m, show ((latticeSpanDualEquiv Λ).symm (hi.realCharacter m)).1 = w by
      rw [hm, LinearEquiv.symm_apply_apply]⟩

/-- The dual semigroup of any affine semigroup is itself an affine semigroup. -/
theorem IsAffineSemigroup.dualSemigroup {Γ : AddSubmonoid (E (Fin n))} (hΓ : IsAffineSemigroup Γ) :
    IsAffineSemigroup (Papers.arxiv_2407_14764.dualSemigroup Γ) := by
  refine ⟨?_, hΓ.2.dualLattice.mono ((AddSubgroup.closure_le (dualLattice (diffLattice Γ))).mpr
    fun _ hy ↦ (mem_dualSemigroup_iff.mp hy).1)⟩
  have hi := hΓ.2.isIntegralLattice_subspaceLattice; obtain ⟨s, hmap_σW⟩ := exists_subspaceCone hΓ.1
  let σW := PointedCone.hull ℝ ((subspaceLattice (diffLattice Γ)).subtype.toAddMonoidHom ''
    (s : Set (subspaceLattice (diffLattice Γ))))
  have hfg : (TauCeti.Toric.dualSemigroup hi σW).FG := (AddMonoid.fg_iff_addSubmonoid_fg _).mp
    ((TauCeti.Toric.isLatticeRational_iff.mpr ⟨s, rfl⟩).fg_dualSemigroup hi)
  have hmap : (TauCeti.Toric.dualSemigroup hi σW).map (charToDual hΓ.2) =
      Papers.arxiv_2407_14764.dualSemigroup Γ := by
    ext y; simp only [AddSubmonoid.mem_map, TauCeti.Toric.mem_dualSemigroup, mem_dualSemigroup_iff,
      mem_ambientDualCone_iff, ← hmap_σW, PointedCone.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine ⟨fun ⟨m, hm, hy⟩ ↦ hy ▸ ⟨range_charToDual hΓ.2 ▸ ⟨m, rfl⟩, fun u hu ↦ ?_⟩,
      fun ⟨hy_lat, hy_cone⟩ ↦ ?_⟩
    · rw [Submodule.coe_subtype, inner_charToDual]; exact hm hu
    · obtain ⟨m, rfl⟩ : y ∈ (charToDual hΓ.2).range := (range_charToDual hΓ.2).symm ▸ hy_lat
      exact ⟨m, fun u hu ↦ by rw [← inner_charToDual]; exact hy_cone u hu, rfl⟩
  exact hmap ▸ hfg.map (charToDual hΓ.2)

/-- The dual semigroup `dualSemigroup Γ` of any additive submonoid `Γ ⊆ ℝⁿ` is normal. -/
theorem isNormalSemigroup_dualSemigroup (Γ : AddSubmonoid (E (Fin n))) :
    IsNormalSemigroup (dualSemigroup Γ) :=
  le_antisymm (le_semigroupNormalization _) fun _ hy ↦ mem_dualSemigroup_iff.mpr
    ⟨(AddSubgroup.closure_le (dualLattice (diffLattice Γ))).mpr
      (fun _ hz ↦ (mem_dualSemigroup_iff.mp hz).1) hy.1,
     Submodule.span_le.mpr (fun _ hz ↦ (mem_dualSemigroup_iff.mp hz).2) hy.2⟩

/-- For `x ∈ Γ` and `y ∈ dualSemigroup Γ`, `⟨x, y⟩` is a nonnegative integer equal to the real cast
of its `ℕ`-floor. -/
@[simp, grind =] theorem coe_natFloor_inner_dualSemigroup {Γ : AddSubmonoid (E (Fin n))}
    (y : dualSemigroup Γ) (x : Γ) :
    ((⌊⟪(x : E (Fin n)), (y : E (Fin n))⟫_ℝ⌋₊ : ℕ) : ℝ) =
      ⟪(x : E (Fin n)), (y : E (Fin n))⟫_ℝ := by
  obtain ⟨hy_lat, hy_cone⟩ := mem_dualSemigroup_iff.mp y.2
  obtain ⟨k, hk⟩ := hy_lat.2 x.1 (AddSubgroup.subset_closure x.2)
  have hcomm : ⟪(x : E (Fin n)), (y : E (Fin n))⟫_ℝ = (k : ℝ) := (real_inner_comm _ _).trans hk
  have hk0 : 0 ≤ k := by
    exact_mod_cast (hcomm ▸ hy_cone x.1 (PointedCone.subset_hull x.2) : (0 : ℝ) ≤ k)
  rw [hcomm, ← (by exact_mod_cast Int.toNat_of_nonneg hk0 : (k.toNat : ℝ) = k), Nat.floor_natCast]

/-- Canonical additive equivalence identifying `dualSemigroup Γ` with `Γ →+ ℕ`. -/
noncomputable def dualSemigroupEquivHom {Γ : AddSubmonoid (E (Fin n))} (hΓ : IsAffineSemigroup Γ) :
    dualSemigroup Γ ≃+ (Γ →+ ℕ) :=
  AddEquiv.ofBijective
    ({ toFun := fun y ↦
         { toFun := fun x ↦ ⌊⟪(x : E (Fin n)), (y : E (Fin n))⟫_ℝ⌋₊
           map_zero' := by simp
           map_add' := fun x₁ x₂ ↦ Nat.cast_injective (R := ℝ) (by
             rw [Nat.cast_add, coe_natFloor_inner_dualSemigroup y (x₁ + x₂),
               coe_natFloor_inner_dualSemigroup y x₁, coe_natFloor_inner_dualSemigroup y x₂]
             exact inner_add_left x₁.1 x₂.1 y.1) }
       map_zero' := AddMonoidHom.ext fun _ ↦ by simp
       map_add' := fun y₁ y₂ ↦ AddMonoidHom.ext fun x ↦ Nat.cast_injective (R := ℝ) (by
         simp only [AddMonoidHom.add_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Nat.cast_add]
         rw [coe_natFloor_inner_dualSemigroup (y₁ + y₂) x, coe_natFloor_inner_dualSemigroup y₁ x,
           coe_natFloor_inner_dualSemigroup y₂ x]
         exact inner_add_right x.1 y₁.1 y₂.1) } : dualSemigroup Γ →+ (Γ →+ ℕ))
    (show Bijective _ from ⟨fun y₁ y₂ hy ↦ Subtype.ext <| by
      have horth : ∀ x ∈ (Γ : Set (E (Fin n))), ⟪y₁.1 - y₂.1, x⟫_ℝ = 0 := fun x hx ↦ by
        have hval := congrArg (Nat.cast (R := ℝ)) (DFunLike.congr_fun hy ⟨x, hx⟩)
        change ((⌊⟪x, y₁.1⟫_ℝ⌋₊ : ℕ) : ℝ) = ((⌊⟪x, y₂.1⟫_ℝ⌋₊ : ℕ) : ℝ) at hval
        rw [coe_natFloor_inner_dualSemigroup y₁ ⟨x, hx⟩,
          coe_natFloor_inner_dualSemigroup y₂ ⟨x, hx⟩] at hval
        change ⟪x, y₁.1⟫_ℝ = ⟪x, y₂.1⟫_ℝ at hval
        rw [inner_sub_left, real_inner_comm x y₁.1, real_inner_comm x y₂.1, hval, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp (inner_eq_zero_of_mem_span horth
        (latticeSpan_diffLattice Γ ▸ sub_mem (mem_dualSemigroup_iff.mp y₁.2).1.1
          (mem_dualSemigroup_iff.mp y₂.2).1.1))),
     fun φ ↦ by
      have hΛ : IsEuclideanLattice (diffLattice Γ) := hΓ.2
      let L := subspaceLattice (diffLattice Γ)
      choose a ha b hb hab using fun u : L ↦ mem_diffLattice_iff.mp (mem_subspaceLattice_iff.mp u.2)
      have hwd : ∀ (u : L) {x₁ x₂ : E (Fin n)} (hx₁ : x₁ ∈ Γ) (hx₂ : x₂ ∈ Γ), u.1.1 = x₁ - x₂ →
          (φ ⟨a u, ha u⟩ : ℤ) - φ ⟨b u, hb u⟩ = (φ ⟨x₁, hx₁⟩ : ℤ) - φ ⟨x₂, hx₂⟩ :=
        fun u _ _ hx₁ hx₂ hu ↦ by
          have hφ := congrArg φ (Subtype.ext
            (sub_eq_sub_iff_add_eq_add.mp ((hab u).symm.trans hu)) :
            (⟨a u, ha u⟩ : Γ) + ⟨_, hx₂⟩ = ⟨_, hx₁⟩ + ⟨b u, hb u⟩)
          simp only [map_add] at hφ; omega
      let m : L →+ ℤ :=
        { toFun := fun u ↦ (φ ⟨a u, ha u⟩ : ℤ) - φ ⟨b u, hb u⟩
          map_zero' := by rw [hwd 0 Γ.zero_mem Γ.zero_mem (sub_self 0).symm, sub_self]
          map_add' := fun u₁ u₂ ↦ by
            rw [hwd (u₁ + u₂) (Γ.add_mem (ha u₁) (ha u₂)) (Γ.add_mem (hb u₁) (hb u₂))
                (by change u₁.1.1 + u₂.1.1 = _; rw [hab u₁, hab u₂]; abel),
              show (⟨a u₁ + a u₂, Γ.add_mem (ha u₁) (ha u₂)⟩ : Γ) = ⟨a u₁, ha u₁⟩ + ⟨a u₂, ha u₂⟩
                from rfl, map_add,
              show (⟨b u₁ + b u₂, Γ.add_mem (hb u₁) (hb u₂)⟩ : Γ) = ⟨b u₁, hb u₁⟩ + ⟨b u₂, hb u₂⟩
                from rfl, map_add]
            push_cast; ring }
      let y := charToDual hΛ m
      have hy_in : ∀ x : Γ, ⟪x.1, y⟫_ℝ = (φ x : ℝ) := fun x ↦ by
        let u : L := ⟨⟨x.1, Submodule.subset_span (AddSubgroup.subset_closure x.2)⟩,
          mem_subspaceLattice_iff.mpr (AddSubgroup.subset_closure x.2)⟩
        rw [show x.1 = u.1.1 from rfl, inner_charToDual hΛ m u.1]
        change hΛ.isIntegralLattice_subspaceLattice.realCharacter m
          (L.subtype.toAddMonoidHom u) = (φ x : ℝ)
        rw [hΛ.isIntegralLattice_subspaceLattice.realCharacter_apply m u]
        have hw0 : m u = (φ x : ℤ) - (φ ⟨0, Γ.zero_mem⟩ : ℤ) :=
          hwd u x.2 Γ.zero_mem (sub_zero x.1).symm
        rw [show (⟨0, Γ.zero_mem⟩ : Γ) = 0 from rfl, map_zero, Nat.cast_zero, sub_zero] at hw0
        exact_mod_cast hw0
      have hy_mem : y ∈ dualSemigroup Γ := mem_dualSemigroup_iff_forall_mem.mpr
        ⟨range_charToDual hΛ ▸ ⟨m, rfl⟩, fun x hx ↦ by rw [hy_in ⟨x, hx⟩]; exact Nat.cast_nonneg _⟩
      refine ⟨⟨y, hy_mem⟩, AddMonoidHom.ext fun x ↦ Nat.cast_injective (R := ℝ) ?_⟩
      change ((⌊⟪x.1, y⟫_ℝ⌋₊ : ℕ) : ℝ) = (φ x : ℝ)
      rw [coe_natFloor_inner_dualSemigroup ⟨y, hy_mem⟩ x, hy_in x]⟩)

lemma dualSemigroupEquivHom_def {Γ : AddSubmonoid (E (Fin n))} (hΓ : IsAffineSemigroup Γ)
    (y : dualSemigroup Γ) (x : Γ) :
    dualSemigroupEquivHom hΓ y x = ⌊⟪(x : E (Fin n)), (y : E (Fin n))⟫_ℝ⌋₊ := by
  simp only [dualSemigroupEquivHom, AddEquiv.ofBijective_apply]; rfl

/-- Applying `dualSemigroupEquivHom` evaluates the Euclidean inner product `⟨x, y⟩` in `ℕ`. -/
@[simp, grind =] theorem dualSemigroupEquivHom_apply {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsAffineSemigroup Γ) (y : dualSemigroup Γ) (x : Γ) :
    dualSemigroupEquivHom hΓ y x = ⌊⟪(x : E (Fin n)), (y : E (Fin n))⟫_ℝ⌋₊ :=
  dualSemigroupEquivHom_def hΓ y x

/-- Evaluation of `dualSemigroupEquivHom` recovers the Euclidean inner product `⟨x, y⟩`. -/
@[grind =] theorem coe_dualSemigroupEquivHom_apply {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsAffineSemigroup Γ) (y : dualSemigroup Γ) (x : Γ) :
    ((dualSemigroupEquivHom hΓ y x : ℕ) : ℝ) = ⟪(x : E (Fin n)), (y : E (Fin n))⟫_ℝ := by
  rw [dualSemigroupEquivHom_apply, coe_natFloor_inner_dualSemigroup]

/-- Pairing `x ∈ Γ` with `(dualSemigroupEquivHom hΓ).symm φ` recovers `(φ x : ℝ)`. -/
@[simp, grind =] theorem inner_dualSemigroupEquivHom_symm {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsAffineSemigroup Γ) (φ : Γ →+ ℕ) (x : Γ) :
    ⟪(x : E (Fin n)), ((dualSemigroupEquivHom hΓ).symm φ : E (Fin n))⟫_ℝ = (φ x : ℝ) := by
  simpa only [AddEquiv.apply_symm_apply] using
    (coe_dualSemigroupEquivHom_apply hΓ ((dualSemigroupEquivHom hΓ).symm φ) x).symm

/-- The standard integer lattice `ℤⁿ` viewed as an additive submonoid of `ℝⁿ`. -/
noncomputable def stdLatticeSemigroup (n : ℕ) : AddSubmonoid (E (Fin n)) :=
  (stdLattice n).toAddSubmonoid
lemma stdLatticeSemigroup_def (n : ℕ) : stdLatticeSemigroup n = (stdLattice n).toAddSubmonoid :=
  by rfl
@[simp, grind =] lemma mem_stdLatticeSemigroup_iff {x : E (Fin n)} :
    x ∈ stdLatticeSemigroup n ↔ x ∈ stdLattice n := by rfl

/-- The dual semigroup of `ℤⁿ` is trivial: `(ℤⁿ)* = {0}`. -/
theorem dualSemigroup_stdLatticeSemigroup (n : ℕ) : dualSemigroup (stdLatticeSemigroup n) = ⊥ := by
  refine eq_bot_iff.mpr fun y hy ↦ AddSubmonoid.mem_bot.mpr ?_
  have hyc := (mem_dualSemigroup_iff_forall_mem.mp hy).2; ext i; simp only [PiLp.zero_apply]
  have h1 := hyc (intVecToEuclidean (Pi.single i 1)) ⟨Pi.single i 1, rfl⟩
  have h2 := hyc (intVecToEuclidean (-Pi.single i 1)) ⟨-Pi.single i 1, rfl⟩
  rw [PiLp.inner_apply] at h1 h2; simp [Pi.single_apply] at h1 h2; linarith

/-- The double dual of `ℤⁿ` is `{0}` (`((ℤⁿ)*)* = {0}`). -/
theorem dualSemigroup_dualSemigroup_stdLatticeSemigroup (n : ℕ) :
    dualSemigroup (dualSemigroup (stdLatticeSemigroup n)) = ⊥ := by
  rw [dualSemigroup_stdLatticeSemigroup]
  refine eq_bot_iff.mpr fun y hy ↦ AddSubmonoid.mem_bot.mpr ((Submodule.mem_bot ℝ).mp ?_)
  simpa [latticeSpan_diffLattice, Submodule.span_zero_singleton] using
    (mem_dualSemigroup_iff.mp hy).1.1

/-- An additive submonoid `Γ ⊆ ℝⁿ` is *positive* if `0` is the only `x ∈ Γ` with `-x ∈ Γ`. -/
def IsPositiveSemigroup (Γ : AddSubmonoid (E (Fin n))) : Prop := ∀ x ∈ Γ, -x ∈ Γ → x = 0
lemma isPositiveSemigroup_def (Γ : AddSubmonoid (E (Fin n))) :
    IsPositiveSemigroup Γ = (∀ x ∈ Γ, -x ∈ Γ → x = 0) := by rfl
@[grind =] lemma isPositiveSemigroup_iff {Γ : AddSubmonoid (E (Fin n))} :
    IsPositiveSemigroup Γ ↔ ∀ x ∈ Γ, -x ∈ Γ → x = 0 := by rfl

/-- An additive submonoid `Γ ⊆ ℝⁿ` is a *positive affine semigroup* if it is affine and positive. -/
def IsPositiveAffineSemigroup (Γ : AddSubmonoid (E (Fin n))) : Prop :=
  IsAffineSemigroup Γ ∧ IsPositiveSemigroup Γ
lemma isPositiveAffineSemigroup_def (Γ : AddSubmonoid (E (Fin n))) :
    IsPositiveAffineSemigroup Γ = (IsAffineSemigroup Γ ∧ IsPositiveSemigroup Γ) := by rfl
@[grind =] lemma isPositiveAffineSemigroup_iff {Γ : AddSubmonoid (E (Fin n))} :
    IsPositiveAffineSemigroup Γ ↔ IsAffineSemigroup Γ ∧ IsPositiveSemigroup Γ := by rfl

/-- Every positive affine semigroup has trivial additive units (`Subsingleton (AddUnits Γ)`). -/
theorem IsPositiveAffineSemigroup.subsingleton_addUnits {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) : Subsingleton (AddUnits Γ) :=
  (AddCommMonoid.subsingleton_addUnits_iff Γ).mpr fun x y hxy ↦ Subtype.ext <|
    hΓ.2 x.1 x.2 ((eq_neg_of_add_eq_zero_right (congrArg Subtype.val hxy)) ▸ y.2)

private lemma exists_strict_pos_dualSemigroup {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) :
    ∃ w ∈ dualSemigroup Γ, ∀ x ∈ realCone Γ, x ≠ 0 → 0 < ⟪x, w⟫_ℝ := by
  classical
  let _ := hΓ.1.isAffineAddMonoid
  obtain ⟨ν, hν⟩ := (AffineAddMonoid.subsingleton_addUnits_iff_exists_nat_grading Γ).mp
    hΓ.subsingleton_addUnits
  let w := (dualSemigroupEquivHom hΓ.1).symm ν
  obtain ⟨S, hS⟩ := AddSubmonoid.isAddFG_iff.mp hΓ.1.1; let S' := S.erase 0
  have hS'_pos : ∀ s ∈ S', 0 < ⟪s, w.1⟫_ℝ := fun s hs ↦ by
    have hsΓ : s ∈ Γ := hS ▸ AddSubmonoid.subset_closure (Finset.mem_of_mem_erase hs)
    have heq : ⟪s, w.1⟫_ℝ = (ν ⟨s, hsΓ⟩ : ℝ) := inner_dualSemigroupEquivHom_symm hΓ.1 ν ⟨s, hsΓ⟩
    rw [heq]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦
      (Finset.mem_erase.mp hs).1 (congrArg Subtype.val (hν _ h0)))
  refine ⟨w.1, w.2, ?_⟩
  rw [show realCone Γ = PointedCone.hull ℝ (S' : Set (E (Fin n))) by
    rw [← hS, Finset.coe_erase, ← realCone_closure, AddSubmonoid.closure_sdiff_singleton_zero]]
  intro x hx hx0; obtain ⟨c, hcsupp, hc0, hcsum⟩ := PointedCone.mem_hull_set.mp hx
  rw [Finsupp.sum] at hcsum
  obtain ⟨v, hv, hcv⟩ : ∃ v ∈ c.support, c v ≠ 0 := by
    by_contra! hall; exact hx0 (hcsum ▸ Finset.sum_eq_zero fun v hv ↦ by simp [hall v hv])
  rw [← hcsum, sum_inner]; refine Finset.sum_pos' (fun u hu ↦ ?_) ⟨v, hv, ?_⟩
  · rw [inner_smul_left]; exact mul_nonneg (hc0 u) (hS'_pos u (hcsupp hu)).le
  · rw [inner_smul_left]
    exact mul_pos (lt_of_le_of_ne (hc0 v) (Ne.symm hcv)) (hS'_pos v (hcsupp hv))

/-- If `Γ` is a positive affine semigroup, then `realCone Γ` is salient (`x, -x ∈ K_Γ → x = 0`). -/
theorem IsPositiveAffineSemigroup.eq_zero_of_mem_realCone_of_neg_mem {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {x : E (Fin n)} (hx : x ∈ realCone Γ)
    (hnx : -x ∈ realCone Γ) : x = 0 := by
  by_contra hx0; obtain ⟨w, hw, hwpos⟩ := exists_strict_pos_dualSemigroup hΓ
  have h1 := hwpos x hx hx0; have h2 := (mem_dualSemigroup_iff.mp hw).2 (-x) hnx
  rw [inner_neg_left] at h2; linarith

/-- The normalization of a positive affine semigroup is a positive affine semigroup. -/
theorem IsPositiveAffineSemigroup.semigroupNormalization {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) :
    IsPositiveAffineSemigroup (Papers.arxiv_2407_14764.semigroupNormalization Γ) :=
  ⟨hΓ.1.semigroupNormalization, fun _ hx hnx ↦
    hΓ.eq_zero_of_mem_realCone_of_neg_mem hx.2 hnx.2⟩

/-- The dual semigroup of a positive affine semigroup is a positive affine semigroup. -/
theorem IsPositiveAffineSemigroup.dualSemigroup {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) :
    IsPositiveAffineSemigroup (Papers.arxiv_2407_14764.dualSemigroup Γ) :=
  ⟨hΓ.1.dualSemigroup, fun y hy hny ↦ by
    have horth : ∀ x ∈ (Γ : Set (E (Fin n))), ⟪y, x⟫_ℝ = 0 := fun x hx ↦ by
      have h1 := (mem_dualSemigroup_iff_forall_mem.mp hy).2 x hx
      have h2 := (mem_dualSemigroup_iff_forall_mem.mp hny).2 x hx
      rw [inner_neg_right] at h2; rw [real_inner_comm]; linarith
    exact inner_self_eq_zero.mp (inner_eq_zero_of_mem_span horth
      (latticeSpan_diffLattice Γ ▸ (mem_dualSemigroup_iff.mp hy).1.1))⟩

/-- For a positive affine semigroup `Γ`, `realCone (dualSemigroup Γ) = dualCone Γ`. -/
theorem realCone_dualSemigroup {Γ : AddSubmonoid (E (Fin n))} (hΓ : IsPositiveAffineSemigroup Γ) :
    realCone (dualSemigroup Γ) = dualCone Γ := by
  refine le_antisymm (Submodule.span_le.mpr fun y hy ↦ ?_) fun y hy ↦ ?_
  · rw [SetLike.mem_coe, dualSemigroup_eq_inf_dualCone] at hy; exact hy.2
  · have hi := hΓ.1.2.isIntegralLattice_subspaceLattice
    obtain ⟨s, hmap_σW⟩ := exists_subspaceCone hΓ.1.1; let W := latticeSpan (diffLattice Γ)
    let σW := PointedCone.hull ℝ ((subspaceLattice (diffLattice Γ)).subtype.toAddMonoidHom ''
      (s : Set (subspaceLattice (diffLattice Γ))))
    obtain ⟨T, hT⟩ := hΓ.1.2.exists_finset_dual_hull_realCharacter s
    obtain ⟨hyW, hy_cone⟩ := mem_dualCone_iff.mp hy
    have hφ : latticeSpanDualEquiv (diffLattice Γ) ⟨y, hyW⟩ ∈
        PointedCone.dual (Module.Dual.eval ℝ W) σW := fun u hu ↦ by
      change 0 ≤ ⟪y, u.1⟫_ℝ; rw [real_inner_comm]; exact hy_cone u.1 (hmap_σW ▸ ⟨u, hu, rfl⟩)
    rw [hT] at hφ
    let f : Module.Dual ℝ W →ₗ[ℝ] E (Fin n) :=
      W.subtype.comp (latticeSpanDualEquiv (diffLattice Γ)).symm.toLinearMap
    have hmap_le : PointedCone.map f (PointedCone.hull ℝ (hi.realCharacter '' (T : Set _))) ≤
        realCone (dualSemigroup Γ) := by
      rw [PointedCone.map, PointedCone.hull, Submodule.map_span]
      refine Submodule.span_le.mpr ?_; rintro _ ⟨_, ⟨m, hmT, rfl⟩, rfl⟩
      refine PointedCone.subset_hull (mem_dualSemigroup_iff.mpr
        ⟨range_charToDual hΓ.1.2 ▸ ⟨m, rfl⟩, ?_⟩)
      rw [mem_ambientDualCone_iff, ← hmap_σW]; rintro _ ⟨u, hu, rfl⟩
      change 0 ≤ ⟪u.1, charToDual hΓ.1.2 m⟫_ℝ; rw [inner_charToDual]
      exact (hT.symm ▸ PointedCone.subset_hull ⟨m, hmT, rfl⟩ :
        hi.realCharacter m ∈ PointedCone.dual (Module.Dual.eval ℝ W) σW) hu
    exact hmap_le ⟨latticeSpanDualEquiv (diffLattice Γ) ⟨y, hyW⟩, hφ, by simp [f]⟩

/-- For a positive affine semigroup `Γ`, `diffLattice (dualSemigroup Γ) =
dualLattice (diffLattice Γ)`. -/
theorem diffLattice_dualSemigroup {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) :
    diffLattice (dualSemigroup Γ) = dualLattice (diffLattice Γ) := by
  classical
  refine le_antisymm ((AddSubgroup.closure_le _).mpr fun _ hy ↦ (mem_dualSemigroup_iff.mp hy).1) ?_
  intro u hu; obtain ⟨w, hw, hwpos⟩ := exists_strict_pos_dualSemigroup hΓ
  obtain ⟨S, hS⟩ := AddSubmonoid.isAddFG_iff.mp hΓ.1.1
  let N : ℕ := (S.erase 0).sup fun s ↦ ⌈-⟪s, u⟫_ℝ / ⟪s, w⟫_ℝ⌉₊
  have huNw : u + N • w ∈ dualSemigroup Γ := mem_dualSemigroup_iff_forall_mem.mpr
    ⟨add_mem hu (nsmul_mem (mem_dualSemigroup_iff.mp hw).1 N), by
      rw [← hS]; refine fun x hx ↦ AddSubmonoid.closure_induction (fun s hs ↦ ?_) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [inner_add_left]; exact add_nonneg ha hb) hx
      by_cases hs0 : s = 0
      · simp [hs0]
      · have hsw := hwpos s (PointedCone.subset_hull (hS ▸ AddSubmonoid.subset_closure hs)) hs0
        have hmul := (div_le_iff₀ hsw).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr
          (Finset.le_sup (f := fun t ↦ ⌈-⟪t, u⟫_ℝ / ⟪t, w⟫_ℝ⌉₊) (Finset.mem_erase.mpr ⟨hs0, hs⟩))))
        rw [inner_add_right, ← Nat.cast_smul_eq_nsmul ℝ, inner_smul_right]; linarith⟩
  exact mem_diffLattice_iff.mpr ⟨u + N • w, huNw, N • w, (dualSemigroup Γ).nsmul_mem hw N,
    (add_sub_cancel_right u (N • w)).symm⟩

/-- Biduality for positive affine semigroups: `dualSemigroup (dualSemigroup Γ) =
semigroupNormalization Γ`. -/
theorem dualSemigroup_dualSemigroup {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) :
    dualSemigroup (dualSemigroup Γ) = semigroupNormalization Γ := by
  have hdCone : dualCone (dualSemigroup Γ) = realCone Γ := by
    let W := latticeSpan (diffLattice Γ); obtain ⟨s, hmap_σW⟩ := exists_subspaceCone hΓ.1.1
    let σW : PointedCone ℝ W := PointedCone.hull ℝ
      ((subspaceLattice (diffLattice Γ)).subtype.toAddMonoidHom '' (s : Set _))
    have hσW_fg : σW.FG := ⟨s.image (subspaceLattice (diffLattice Γ)).subtype.toAddMonoidHom,
      by simp [σW]⟩
    let e := latticeSpanDualEquiv (diffLattice Γ)
    ext x; rw [mem_dualCone_iff, diffLattice_dualSemigroup hΓ, hΓ.1.2.latticeSpan_dualLattice,
      realCone_dualSemigroup hΓ]
    refine ⟨fun ⟨hxW, hx_dual⟩ ↦ ?_, fun hx ↦ ⟨span_realCone Γ ▸ Submodule.subset_span hx,
      fun y hy ↦ by rw [real_inner_comm]; exact (mem_dualCone_iff.mp hy).2 x hx⟩⟩
    have hbp : (⟨x, hxW⟩ : W) ∈ PointedCone.dual
        (LinearMap.id : Module.Dual ℝ W →ₗ[ℝ] Module.Dual ℝ W)
        (PointedCone.dual (LinearMap.id : Module.Dual ℝ W →ₗ[ℝ] Module.Dual ℝ W).flip σW) := by
      intro φ hφ
      have hz_dual : (e.symm φ).1 ∈ dualCone Γ := mem_dualCone_iff.mpr
        ⟨(e.symm φ).2, fun u hu ↦ by
          rw [← hmap_σW] at hu; obtain ⟨uW, huW, rfl⟩ := hu
          change 0 ≤ ⟪uW.1, (e.symm φ).1⟫_ℝ; rw [real_inner_comm]
          change 0 ≤ ⟪e.symm φ, uW⟫_ℝ; rw [inner_latticeSpanDualEquiv_symm]; exact hφ huW⟩
      have hz_x := hx_dual _ hz_dual
      change 0 ≤ ⟪e.symm φ, (⟨x, hxW⟩ : W)⟫_ℝ at hz_x
      rwa [inner_latticeSpanDualEquiv_symm] at hz_x
    rw [hσW_fg.cone_dual_dual_flip_id] at hbp; exact hmap_σW ▸ ⟨⟨x, hxW⟩, hbp, rfl⟩
  ext x; rw [dualSemigroup_eq_inf_dualCone, AddSubmonoid.mem_inf, AddSubgroup.mem_toAddSubmonoid,
    Submodule.mem_toAddSubmonoid, diffLattice_dualSemigroup hΓ, hΓ.1.2.dualLattice_dualLattice,
    hdCone, mem_semigroupNormalization_iff]

/-- If `Γ` is a positive normal affine semigroup, then `dualSemigroup (dualSemigroup Γ) = Γ`. -/
theorem dualSemigroup_dualSemigroup_of_isNormal {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) (hN : IsNormalSemigroup Γ) :
    dualSemigroup (dualSemigroup Γ) = Γ := by rw [dualSemigroup_dualSemigroup hΓ, ← hN]

/-- `ex22Semigroup` is a positive affine semigroup in `ℝ²`. -/
theorem isPositiveAffineSemigroup_ex22Semigroup : IsPositiveAffineSemigroup ex22Semigroup := by
  refine ⟨isAffineSemigroup_ex22Semigroup, fun v hv hnv ↦ ?_⟩
  rcases eq_zero_or_one_le_coord_zero_of_mem_ex22Semigroup hv with rfl | hv1
  · rfl
  · rcases eq_zero_or_one_le_coord_zero_of_mem_ex22Semigroup hnv with h0 | hnv1
    · exact neg_eq_zero.mp h0
    · simp only [PiLp.neg_apply] at hnv1; linarith

/-- The intrinsic dual cone of `ex22Semigroup` is spanned by `(0, 1)` and `(1, -1)`. -/
theorem dualCone_ex22Semigroup : dualCone ex22Semigroup =
    PointedCone.hull ℝ {realVecToEuclidean ![0, 1], realVecToEuclidean ![1, -1]} := by
  have hspan : latticeSpan (diffLattice ex22Semigroup) = ⊤ := by
    rw [diffLattice_ex22Semigroup, ← dualLattice_ex21Lattice,
      isEuclideanLattice_ex21Lattice.latticeSpan_dualLattice, latticeSpan_ex21Lattice]
  rw [dualCone_eq_ambientDualCone_of_span_eq_top hspan, realCone_ex22Semigroup]
  refine le_antisymm (fun y hy ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [mem_ambientDualCone_hull_iff] at hy
    have h10 : 0 ≤ y 0 := by
      simpa [PiLp.inner_apply, Fin.sum_univ_two] using hy (realVecToEuclidean ![1, 0]) (Or.inl rfl)
    have h11 : 0 ≤ y 0 + y 1 := by
      simpa [PiLp.inner_apply, Fin.sum_univ_two] using hy (realVecToEuclidean ![1, 1]) (Or.inr rfl)
    rw [show y = (y 0 + y 1) • realVecToEuclidean ![0, 1] + y 0 • realVecToEuclidean ![1, -1] by
      ext i; fin_cases i <;> simp]
    exact add_mem (PointedCone.smul_mem _ h11 (PointedCone.subset_hull (Or.inl rfl)))
      (PointedCone.smul_mem _ h10 (PointedCone.subset_hull (Or.inr rfl)))
  · rintro y (rfl | rfl) <;> rw [SetLike.mem_coe, mem_ambientDualCone_hull_iff]
    · rintro x (rfl | rfl) <;> simp [PiLp.inner_apply, Fin.sum_univ_two]
    · rintro x (rfl | rfl) <;> simp [PiLp.inner_apply, Fin.sum_univ_two]

/-- The dual semigroup of `ex22Semigroup` is generated by `(0, 2)` and `(1, -1)`. -/
theorem dualSemigroup_ex22Semigroup : dualSemigroup ex22Semigroup =
    AddSubmonoid.closure {realVecToEuclidean ![0, 2], realVecToEuclidean ![1, -1]} := by
  have hdlat : dualLattice (diffLattice ex22Semigroup) = ex21Lattice := by
    rw [diffLattice_ex22Semigroup, ← dualLattice_ex21Lattice,
      isEuclideanLattice_ex21Lattice.dualLattice_dualLattice]
  refine le_antisymm (fun y hy ↦ ?_) (AddSubmonoid.closure_le.mpr ?_)
  · rw [dualSemigroup_eq_inf_dualCone, AddSubmonoid.mem_inf, AddSubgroup.mem_toAddSubmonoid,
      Submodule.mem_toAddSubmonoid, hdlat, mem_ex21Lattice_iff, mem_dualCone_iff,
      realCone_ex22Semigroup] at hy
    obtain ⟨⟨z, rfl, k, hk⟩, -, hy_cone⟩ := hy
    have hz0R : (0 : ℝ) ≤ z 0 := by
      simpa [PiLp.inner_apply, Fin.sum_univ_two] using
        hy_cone (realVecToEuclidean ![1, 0]) (PointedCone.subset_hull (Or.inl rfl))
    have hz01R : (0 : ℝ) ≤ (z 0 : ℝ) + z 1 := by
      simpa [PiLp.inner_apply, Fin.sum_univ_two] using
        hy_cone (realVecToEuclidean ![1, 1]) (PointedCone.subset_hull (Or.inr rfl))
    have hz0 : 0 ≤ z 0 := by exact_mod_cast hz0R
    have hz01 : 0 ≤ z 0 + z 1 := by exact_mod_cast hz01R
    have hk_n : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    have hz0_n : (((z 0).toNat : ℕ) : ℝ) = z 0 := by exact_mod_cast Int.toNat_of_nonneg hz0
    have hkR : (z 0 : ℝ) + (z 1 : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk
    have hy_eq : intVecToEuclidean z =
        k.toNat • realVecToEuclidean ![0, 2] + (z 0).toNat • realVecToEuclidean ![1, -1] := by
      ext i; fin_cases i
      · simp [← Nat.cast_smul_eq_nsmul ℝ, hz0_n]
      · simp [← Nat.cast_smul_eq_nsmul ℝ, hk_n, hz0_n]; linarith
    exact hy_eq ▸ add_mem (nsmul_mem (AddSubmonoid.subset_closure (Or.inl rfl)) _)
      (nsmul_mem (AddSubmonoid.subset_closure (Or.inr rfl)) _)
  · rintro y (rfl | rfl) <;> rw [SetLike.mem_coe, dualSemigroup_eq_inf_dualCone,
      AddSubmonoid.mem_inf, AddSubgroup.mem_toAddSubmonoid, Submodule.mem_toAddSubmonoid, hdlat,
      mem_ex21Lattice_iff, dualCone_ex22Semigroup]
    · refine ⟨⟨![0, 2], by ext i; fin_cases i <;> simp, ⟨1, by simp⟩⟩, ?_⟩
      rw [show realVecToEuclidean ![0, 2] = (2 : ℝ) • realVecToEuclidean ![0, 1] by
        ext i; fin_cases i <;> simp]
      exact PointedCone.smul_mem _ (by norm_num) (PointedCone.subset_hull (Or.inl rfl))
    · exact ⟨⟨![1, -1], by ext i; fin_cases i <;> simp, ⟨0, by simp⟩⟩,
        PointedCone.subset_hull (Or.inr rfl)⟩

end Duality

/-! ### 5. Unique Minimal Generating Set of a Positive Affine Semigroup -/

section MinGenSet
variable {n k : ℕ}

/-- The canonical minimal generating set (Hilbert basis) of a positive affine semigroup `Γ ⊆ ℝⁿ`,
returning `∅` outside the pointed finitely generated domain. -/
noncomputable def minGenSet (Γ : AddSubmonoid (E (Fin n))) : Finset (E (Fin n)) :=
  @dite _ (Γ.FG ∧ Subsingleton (AddUnits Γ)) (Classical.propDecidable _)
    (fun h ↦ have _ := h.2; have _ := (AddMonoid.fg_iff_addSubmonoid_fg Γ).mpr h.1
      (AffineAddMonoid.hilbertBasis Γ).map ⟨Subtype.val, Subtype.val_injective⟩) (fun _ ↦ ∅)
lemma minGenSet_def (Γ : AddSubmonoid (E (Fin n))) :
    minGenSet Γ = @dite _ (Γ.FG ∧ Subsingleton (AddUnits Γ)) (Classical.propDecidable _)
      (fun h ↦ have _ := h.2; have _ := (AddMonoid.fg_iff_addSubmonoid_fg Γ).mpr h.1
        (AffineAddMonoid.hilbertBasis Γ).map ⟨Subtype.val, Subtype.val_injective⟩)
      (fun _ ↦ ∅) := by rfl

private lemma minGenSet_eq_map_hilbertBasis {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) : minGenSet Γ =
      have _ := hΓ.subsingleton_addUnits; have _ := (AddMonoid.fg_iff_addSubmonoid_fg Γ).mpr hΓ.1.1
      (AffineAddMonoid.hilbertBasis Γ).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  rw [minGenSet]; split_ifs with h
  · rfl
  · exact (h ⟨hΓ.1.1, hΓ.subsingleton_addUnits⟩).elim

/-- Every element of `minGenSet Γ` lies in `Γ`. -/
theorem minGenSet_subset (Γ : AddSubmonoid (E (Fin n))) :
    (minGenSet Γ : Set (E (Fin n))) ⊆ Γ := by
  rw [minGenSet_def]; split_ifs with h
  · intro y hy; rw [Finset.mem_coe, Finset.mem_map] at hy; rcases hy with ⟨x, -, rfl⟩; exact x.2
  · simp

/-- Membership in `minGenSet Γ` implies membership in `Γ`. -/
theorem mem_of_mem_minGenSet {Γ : AddSubmonoid (E (Fin n))} {x : E (Fin n)}
    (hx : x ∈ minGenSet Γ) : x ∈ Γ :=
  minGenSet_subset Γ hx

private lemma closure_preimage_eq_top_iff {Γ : AddSubmonoid (E (Fin n))} {A : Set (E (Fin n))} :
    AddSubmonoid.closure A = Γ ↔ A ⊆ Γ ∧ AddSubmonoid.closure (Subtype.val ⁻¹' A : Set Γ) = ⊤ := by
  refine ⟨fun hA ↦ ⟨hA ▸ AddSubmonoid.subset_closure, top_unique fun ⟨x, hx⟩ _ ↦ ?_⟩,
    fun ⟨hAΓ, htop⟩ ↦ ?_⟩
  · exact AddSubmonoid.closure_induction (motive := fun y hy ↦ (⟨y, hA ▸ hy⟩ : Γ) ∈
        AddSubmonoid.closure (Subtype.val ⁻¹' A : Set Γ))
      (fun _ ha ↦ AddSubmonoid.subset_closure ha) (zero_mem _) (fun _ _ _ _ ↦ add_mem)
      (hA.symm ▸ hx)
  · have himg : Subtype.val '' (Subtype.val ⁻¹' A : Set Γ) = A :=
      Set.ext fun x ↦ ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hAΓ hx⟩, hx, rfl⟩⟩
    have hmap_top : AddSubmonoid.map Γ.subtype ⊤ = Γ := by ext x; simp
    have hmap := congrArg (AddSubmonoid.map Γ.subtype) htop
    rwa [AddMonoidHom.map_mclosure, AddSubmonoid.coe_subtype, himg, hmap_top] at hmap

/-- For a positive affine semigroup `Γ`, `minGenSet Γ` generates `Γ`. -/
theorem closure_minGenSet {Γ : AddSubmonoid (E (Fin n))} (hΓ : IsPositiveAffineSemigroup Γ) :
    AddSubmonoid.closure (minGenSet Γ : Set (E (Fin n))) = Γ := by
  let _ := hΓ.1.isAffineAddMonoid; let _ := hΓ.subsingleton_addUnits
  rw [minGenSet_eq_map_hilbertBasis hΓ, Finset.coe_map, Function.Embedding.coeFn_mk,
    ← AddSubmonoid.coe_subtype, ← AddMonoidHom.map_mclosure, AffineAddMonoid.closure_hilbertBasis]
  ext x; simp

/-- Every generating set of a positive affine semigroup `Γ` contains `minGenSet Γ`. -/
theorem minGenSet_subset_of_closure_eq {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {A : Set (E (Fin n))} (hA : AddSubmonoid.closure A = Γ) :
    (minGenSet Γ : Set (E (Fin n))) ⊆ A := by
  let _ := hΓ.1.isAffineAddMonoid; let _ := hΓ.subsingleton_addUnits
  have hsub := AffineAddMonoid.hilbertBasis_subset_of_closure_eq_top
    (closure_preimage_eq_top_iff.mp hA).2
  rw [minGenSet_eq_map_hilbertBasis hΓ, Finset.coe_map]; rintro _ ⟨x, hx, rfl⟩; exact hsub hx

/-- `minGenSet Γ` is an inclusion-minimal generating set of `Γ`. -/
theorem minimal_minGenSet {Γ : AddSubmonoid (E (Fin n))} (hΓ : IsPositiveAffineSemigroup Γ) :
    Minimal (fun A : Set (E (Fin n)) ↦ AddSubmonoid.closure A = Γ)
      (minGenSet Γ : Set (E (Fin n))) :=
  ⟨closure_minGenSet hΓ, fun _ hA _ ↦ minGenSet_subset_of_closure_eq hΓ hA⟩

/-- Zero never belongs to `minGenSet Γ`. -/
theorem zero_notMem_minGenSet {Γ : AddSubmonoid (E (Fin n))} (hΓ : IsPositiveAffineSemigroup Γ) :
    (0 : E (Fin n)) ∉ minGenSet Γ := by
  let _ := hΓ.1.isAffineAddMonoid; let _ := hΓ.subsingleton_addUnits
  rw [minGenSet_eq_map_hilbertBasis hΓ, Finset.mem_map]
  rintro ⟨⟨_, _⟩, hmem, rfl⟩; exact AffineAddMonoid.zero_notMem_hilbertBasis hmem

/-- `x ∈ minGenSet Γ` iff `x` is a nonzero additively irreducible element of `Γ`. -/
@[grind =] theorem mem_minGenSet_iff {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {x : E (Fin n)} :
    x ∈ minGenSet Γ ↔ x ∈ Γ ∧ x ≠ 0 ∧ ∀ y ∈ Γ, ∀ z ∈ Γ, y + z = x → y = 0 ∨ z = 0 := by
  let _ := hΓ.1.isAffineAddMonoid; let _ := hΓ.subsingleton_addUnits
  rw [minGenSet_eq_map_hilbertBasis hΓ, Finset.mem_map]
  refine ⟨?_, fun ⟨hxΓ, hx0, hirr⟩ ↦ ⟨⟨x, hxΓ⟩, ?_, rfl⟩⟩
  · rintro ⟨⟨x, hxΓ⟩, hmem, rfl⟩
    simp only [AffineAddMonoid.mem_hilbertBasis_iff, addIrreducible_iff, isAddUnit_iff_eq_zero]
      at hmem
    refine ⟨hxΓ, fun hx0 ↦ hmem.1 (Subtype.ext hx0), fun y hy z hz hyz ↦ ?_⟩
    have hor : (⟨y, hy⟩ : Γ) = 0 ∨ (⟨z, hz⟩ : Γ) = 0 := hmem.2 (Subtype.ext hyz.symm)
    exact hor.imp (congrArg Subtype.val) (congrArg Subtype.val)
  · simp only [AffineAddMonoid.mem_hilbertBasis_iff, addIrreducible_iff, isAddUnit_iff_eq_zero]
    refine ⟨fun h0 ↦ hx0 (congrArg Subtype.val h0), fun {a b} hab ↦ ?_⟩
    exact (hirr a.1 a.2 b.1 b.2 (congrArg Subtype.val hab.symm)).imp Subtype.ext Subtype.ext

/-- **Uniqueness of minimal generating set**: every positive affine semigroup in `ℝⁿ` admits a
unique inclusion-minimal generating set. -/
theorem existsUnique_minimal_generating_set {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) :
    ∃! A : Set (E (Fin n)), Minimal (fun A ↦ AddSubmonoid.closure A = Γ) A := by
  refine ⟨(minGenSet Γ : Set (E (Fin n))), minimal_minGenSet hΓ, fun A hA ↦ ?_⟩
  have hsub := minGenSet_subset_of_closure_eq hΓ hA.prop
  exact Set.Subset.antisymm (hA.le_of_le (closure_minGenSet hΓ) hsub) hsub

/-- A finite subset `S` is an inclusion-minimal generating set of `Γ` iff `S = minGenSet Γ`. -/
theorem finset_closure_eq_and_minimal_iff_eq_minGenSet {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {S : Finset (E (Fin n))} :
    (AddSubmonoid.closure (S : Set (E (Fin n))) = Γ ∧
        ∀ T ⊆ S, AddSubmonoid.closure (T : Set (E (Fin n))) = Γ → T = S) ↔ S = minGenSet Γ :=
  ⟨fun ⟨hS, hmin⟩ ↦ (hmin (minGenSet Γ)
    (Finset.coe_subset.mp (minGenSet_subset_of_closure_eq hΓ hS)) (closure_minGenSet hΓ)).symm,
   fun h ↦ h ▸ ⟨closure_minGenSet hΓ, fun _ hT hTgen ↦
    Finset.Subset.antisymm hT (Finset.coe_subset.mp (minGenSet_subset_of_closure_eq hΓ hTgen))⟩⟩

/-- `a : Fin k → ℝⁿ` is a minimal generating family of `Γ` if its range generates `Γ` and no
generator lies in the submonoid generated by the remaining ones. -/
def IsMinimalGeneratingFamily (Γ : AddSubmonoid (E (Fin n))) (a : Fin k → E (Fin n)) : Prop :=
  AddSubmonoid.closure (Set.range a) = Γ ∧
    ∀ i : Fin k, a i ∉ AddSubmonoid.closure (a '' {j : Fin k | j ≠ i})
lemma isMinimalGeneratingFamily_def (Γ : AddSubmonoid (E (Fin n))) (a : Fin k → E (Fin n)) :
    IsMinimalGeneratingFamily Γ a = (AddSubmonoid.closure (Set.range a) = Γ ∧
      ∀ i : Fin k, a i ∉ AddSubmonoid.closure (a '' {j : Fin k | j ≠ i})) := by rfl
@[grind =] lemma isMinimalGeneratingFamily_iff_closure {Γ : AddSubmonoid (E (Fin n))}
    {a : Fin k → E (Fin n)} : IsMinimalGeneratingFamily Γ a ↔
      AddSubmonoid.closure (Set.range a) = Γ ∧
        ∀ i : Fin k, a i ∉ AddSubmonoid.closure (a '' {j : Fin k | j ≠ i}) := by rfl

/-- For a positive affine semigroup `Γ`, `a : Fin k → ℝⁿ` is a minimal generating family iff `a` is
injective and `Set.range a = minGenSet Γ`. -/
theorem isMinimalGeneratingFamily_iff {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {a : Fin k → E (Fin n)} :
    IsMinimalGeneratingFamily Γ a ↔
      Injective a ∧ Set.range a = (minGenSet Γ : Set (E (Fin n))) := by
  refine ⟨fun ⟨hgen, hmin⟩ ↦ ?_, fun ⟨hinj, hrange⟩ ↦ ?_⟩
  · refine ⟨fun i₁ i₂ heq ↦ by_contra fun hne ↦
      hmin i₁ (heq ▸ AddSubmonoid.subset_closure ⟨i₂, Ne.symm hne, rfl⟩),
      Set.Subset.antisymm ?_ (minGenSet_subset_of_closure_eq hΓ hgen)⟩
    rintro _ ⟨i, rfl⟩; by_contra hnotmem
    have hsub : (minGenSet Γ : Set (E (Fin n))) ⊆ a '' {j : Fin k | j ≠ i} := fun x hx ↦ by
      obtain ⟨j, rfl⟩ := minGenSet_subset_of_closure_eq hΓ hgen hx
      exact ⟨j, fun hji ↦ hnotmem (hji ▸ hx), rfl⟩
    have hmemΓ : a i ∈ Γ := hgen ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩
    rw [← closure_minGenSet hΓ] at hmemΓ; exact hmin i (AddSubmonoid.closure_mono hsub hmemΓ)
  · refine ⟨hrange ▸ closure_minGenSet hΓ, fun i hmem ↦ ?_⟩
    have hrl : Set.range a ⊆ AddSubmonoid.closure (a '' {j : Fin k | j ≠ i}) := by
      rintro _ ⟨j, rfl⟩
      exact if hji : j = i then hji ▸ hmem else AddSubmonoid.subset_closure ⟨j, hji, rfl⟩
    have hml : AddSubmonoid.closure (a '' {j : Fin k | j ≠ i}) ≤ Γ := by
      rw [← closure_minGenSet hΓ, ← hrange]
      exact AddSubmonoid.closure_mono (Set.image_subset_range a _)
    have hgen' := le_antisymm hml
      ((hrange ▸ closure_minGenSet hΓ) ▸ AddSubmonoid.closure_le.mpr hrl)
    have hai : a i ∈ (minGenSet Γ : Set (E (Fin n))) := hrange ▸ Set.mem_range_self i
    obtain ⟨j, hji, hja⟩ := minGenSet_subset_of_closure_eq hΓ hgen' hai; exact hji (hinj hja)

end MinGenSet

end Papers.arxiv_2407_14764
