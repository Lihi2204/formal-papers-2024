module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenbang Zuo, Gongxiang Liu, "Quotient
   Category of a Multiring Category", arXiv:2403.06244, https://arxiv.org/abs/2403.06244, DOI:
   https://doi.org/10.1080/00927872.2025.2595312. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Simple
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.FDRep
public import Papers.arxiv_2403_06244.Example47
public import TauCeti.RepresentationTheory.FDRep.Basic

import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Examples 4.7 and 4.13: Matrix Multitensor Categories and `Rep(k[ℤ₂])`

This module re-exports Example 4.7 (`Papers.arxiv_2403_06244.Example47`) and formalizes
Example 4.13 of Zhenbang Zuo and Gongxiang Liu, *Quotient Category of a Multiring Category*
(`arXiv:2403.06244`), on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under
standard Lean axioms.

## Main declarations

### Example 4.13: The representation category of `k[ℤ₂]`
* `Papers.arxiv_2403_06244.Z2`, `Papers.arxiv_2403_06244.z2Gen`: the cyclic group `ℤ₂ = {1, g}`
  realized as `Multiplicative (ZMod 2)`.
* `Papers.arxiv_2403_06244.W₁`, `Papers.arxiv_2403_06244.W₂`,
  `Papers.arxiv_2403_06244.W₂IsoUnit`: the two 1-dimensional irreducible representations of `ℤ₂`
  (corresponding to `k(1 - g)` and `k(1 + g) ≅ 𝟙`), together with `z2TensorIso : W₁ ⊗ W₁ ≅ W₂`
  matching `a(1 - g) ⊗ (1 - g) ↦ a(1 + g)`.
* `Papers.arxiv_2403_06244.simple_W₁`, `Papers.arxiv_2403_06244.simple_W₂`,
  `Papers.arxiv_2403_06244.isEmpty_W₁_iso_W₂`,
  `Papers.arxiv_2403_06244.z2_decomp_biproduct`, and
  `Papers.arxiv_2403_06244.z2_simple_iso_W₁_or_W₂`: semisimplicity and classification of simple
  objects in `FDRep k Z2` when `char k ≠ 2`.
* `Papers.arxiv_2403_06244.fdRepZ2_isTensorCategory`: `FDRep k Z2` is a tensor category over `k`.
* `Papers.arxiv_2403_06244.example413_mem_W₂_of_mem_W₁`,
  `Papers.arxiv_2403_06244.example413_eq_top_of_mem_W₁`,
  `Papers.arxiv_2403_06244.example413_not_mem_W₂_of_not_isZero_unit`,
  `Papers.arxiv_2403_06244.example413_not_mem_W₁_of_not_isZero_unit`, and
  `Papers.arxiv_2403_06244.example413_not_mem_W₁_W₂_of_isTensorCategory`: any Serre subcategory
  of `FDRep k Z2` admitting a monoidal Serre localization and containing `W₁` equals all of
  `FDRep k Z2`, while a localization with nonzero tensor unit (in particular, a tensor category)
  cannot contain `W₂` or `W₁`.
-/

public section

universe u v u' v'

namespace Papers.arxiv_2403_06244

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalPreadditive CategoryTheory.ObjectProperty ZeroObject
open scoped TensorProduct

section Example413

local instance instHasFiniteBiproductsFDRep (k : Type u) [Field k] (G : Type v) [Group G] :
    HasFiniteBiproducts (FDRep.{u} k G) :=
  Abelian.hasFiniteBiproducts

private instance instReflectsIso_actionForget (k : Type u) [Field k] (G : Type v) [Group G] :
    (Action.forget (FGModuleCat.{u} k) G).ReflectsIsomorphisms where
  reflects {X Y} f hf :=
    have : IsIso f.hom := hf
    ⟨⟨{ hom := inv f.hom
        comm g := by
          rw [IsIso.comp_inv_eq, Category.assoc, f.comm g, IsIso.inv_hom_id_assoc] },
      Action.Hom.ext (IsIso.hom_inv_id f.hom),
      Action.Hom.ext (IsIso.inv_hom_id f.hom)⟩⟩

/-- The cyclic group `ℤ₂ = {1, g}` realized canonically as `Multiplicative (ZMod 2)`. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The non-identity generator `g` of `Z2 = Multiplicative (ZMod 2)`. -/
@[expose]
def z2Gen : Z2 := Multiplicative.ofAdd (1 : ZMod 2)

theorem z2Gen_def : z2Gen = Multiplicative.ofAdd (1 : ZMod 2) := rfl

theorem z2Gen_ne_one : z2Gen ≠ (1 : Z2) := by
  decide

@[simp]
theorem z2Gen_mul_self : z2Gen * z2Gen = (1 : Z2) := by
  decide

/-- Every element of `Z2` is either `1` or `z2Gen`. -/
theorem z2_eq_one_or_gen (g : Z2) : g = 1 ∨ g = z2Gen := by
  match h : Multiplicative.toAdd g with
  | ⟨0, _⟩ =>
    left
    change Multiplicative.ofAdd (Multiplicative.toAdd g) = 1
    rw [h]; rfl
  | ⟨1, _⟩ =>
    right
    change Multiplicative.ofAdd (Multiplicative.toAdd g) = z2Gen
    rw [h]; rfl

section Representations

variable (k : Type u) [Field k]

/-- The 1-dimensional sign representation of `ℤ₂`, where `1` acts as `id` and `g` acts as `-id`
(corresponding to `k(1 - g) ⊂ k[ℤ₂]`). -/
@[expose]
def z2SignRep : Representation k Z2 k where
  toFun g := (if g = 1 then (1 : k) else -1) • LinearMap.id
  map_one' := by simp; rfl
  map_mul' g₁ g₂ := LinearMap.ext fun x ↦ by
    rcases z2_eq_one_or_gen g₁ with rfl | rfl <;> rcases z2_eq_one_or_gen g₂ with rfl | rfl <;>
      simp [z2Gen_ne_one]

@[simp]
theorem z2SignRep_apply (g : Z2) (x : k) :
    z2SignRep k g x = if g = 1 then x else -x := by
  by_cases hg : g = 1
  · subst hg; simp [z2SignRep]
  · simp [z2SignRep, hg]

/-- The 1-dimensional sign representation `W₁ = k(1 - g)` in `FDRep k Z2`. -/
noncomputable abbrev W₁ : FDRep.{u} k Z2 := FDRep.of (z2SignRep k)

/-- The 1-dimensional trivial representation `W₂ = k(1 + g)` in `FDRep k Z2`. -/
noncomputable abbrev W₂ : FDRep.{u} k Z2 := FDRep.of (Representation.trivial k Z2 k)

theorem W₁_ρ_apply (g : Z2) (x : k) :
    (W₁ k).ρ g x = if g = 1 then x else -x :=
  z2SignRep_apply k g x

@[simp]
theorem W₂_ρ_apply (g : Z2) (x : k) :
    (W₂ k).ρ g x = x := rfl

/-- The trivial representation `W₂ = k(1 + g)` is isomorphic to the tensor unit `𝟙_ (FDRep k Z2)`.
-/
noncomputable def W₂IsoUnit : W₂ k ≅ 𝟙_ (FDRep.{u} k Z2) :=
  LinearEquiv.toFDRepIso (LinearEquiv.refl k k) fun g x ↦ by
    change x = (𝟙_ (FDRep.{u} k Z2)).ρ g x
    rw [FDRep.tensorUnit_ρ]
    rfl

/-- The explicit `k[ℤ₂]`-isomorphism `φ : W₁ ⊗ W₁ ≅ W₂` sending `a ⊗ₜ b ↦ a * b` (matching
`a(1 - g) ⊗ (1 - g) ↦ a(1 + g)`). -/
noncomputable def z2TensorIso : W₁ k ⊗ W₁ k ≅ W₂ k where
  hom :=
    { hom := FGModuleCat.ofHom (TensorProduct.lid k k).toLinearMap
      comm g := FGModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul a b =>
          change TensorProduct.lid k k (((W₁ k ⊗ W₁ k : FDRep.{u} k Z2).ρ g) (a ⊗ₜ[k] b)) =
            (W₂ k).ρ g (TensorProduct.lid k k (a ⊗ₜ[k] b))
          rw [FDRep.tensor_ρ, TensorProduct.map_tmul]
          rcases z2_eq_one_or_gen g with rfl | rfl
          · simp
          · simp [z2Gen_ne_one]
        | add x y hx hy =>
          change TensorProduct.lid k k (((W₁ k ⊗ W₁ k : FDRep.{u} k Z2).ρ g) (x + y)) =
            (W₂ k).ρ g (TensorProduct.lid k k (x + y))
          rw [map_add, map_add, map_add, map_add]
          exact congrArg₂ (· + ·) hx hy }
  inv :=
    { hom := FGModuleCat.ofHom (TensorProduct.lid k k).symm.toLinearMap
      comm g := FGModuleCat.hom_ext <| LinearMap.ext fun a ↦ by
        change (1 : k) ⊗ₜ[k] ((W₂ k).ρ g a) =
          ((W₁ k ⊗ W₁ k : FDRep.{u} k Z2).ρ g) ((1 : k) ⊗ₜ[k] a)
        rw [FDRep.tensor_ρ, TensorProduct.map_tmul]
        rcases z2_eq_one_or_gen g with rfl | rfl
        · simp
        · simp [z2Gen_ne_one, TensorProduct.neg_tmul, TensorProduct.tmul_neg] }
  hom_inv_id := Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    change (TensorProduct.lid k k).symm (TensorProduct.lid k k x) = x
    exact (TensorProduct.lid k k).symm_apply_apply x
  inv_hom_id := Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun a ↦ by
    change (TensorProduct.lid k k) ((TensorProduct.lid k k).symm a) = a
    exact (TensorProduct.lid k k).apply_symm_apply a

theorem z2TensorIso_hom_tmul (a b : k) :
    (z2TensorIso k).hom.hom.hom (a ⊗ₜ[k] b) = a * b := by
  change TensorProduct.lid k k (a ⊗ₜ[k] b) = a * b
  simp

end Representations

section Semisimplicity

variable {k : Type u} [Field k]

private lemma fdRep_mono_injective {G : Type v} [Group G] {X Y : FDRep.{u} k G}
    (f : X ⟶ Y) [Mono f] : Function.Injective f.hom.hom.hom := by
  have : Mono f.hom := (Action.forget (FGModuleCat.{u} k) G).map_mono f
  have hmono_mod : Mono ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map f.hom) :=
    (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map_mono f.hom
  exact (ModuleCat.mono_iff_injective _).mp hmono_mod

/-- Any 1-dimensional object in `FDRep k G` is simple. -/
theorem simple_of_finrank_eq_one {G : Type v} [Group G] (V : FDRep.{u} k G)
    (hdim : Module.finrank k V = 1) : Simple V where
  mono_isIso_iff_nonzero {Y} f hf := by
    constructor
    · intro hiso h0
      have hid0 : (𝟙 V : V ⟶ V) = 0 :=
        (IsIso.inv_hom_id f).symm.trans ((congrArg (inv f ≫ ·) h0).trans (comp_zero))
      have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (hdim.symm ▸ Nat.zero_lt_one)
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have hv0 : v = 0 := congrArg (fun u : V ⟶ V ↦ u.hom.hom.hom v) hid0
      exact hv hv0
    · intro hne
      have hinj : Function.Injective f.hom.hom.hom := fdRep_mono_injective f
      have hrange_ne : LinearMap.range f.hom.hom.hom ≠ ⊥ := by
        intro hbot
        apply hne
        refine Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun y ↦ ?_
        have hy : f.hom.hom.hom y ∈ LinearMap.range f.hom.hom.hom := ⟨y, rfl⟩
        rw [hbot] at hy
        exact hy
      have hpos : 0 < Module.finrank k (LinearMap.range f.hom.hom.hom) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr (by
          obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrange_ne
          exact ⟨⟨v, hv⟩, fun h ↦ hv0 (congrArg Subtype.val h)⟩)
      have hle : Module.finrank k (LinearMap.range f.hom.hom.hom) ≤ Module.finrank k V :=
        Submodule.finrank_le _
      have heq : Module.finrank k (LinearMap.range f.hom.hom.hom) = Module.finrank k V := by omega
      have htop : LinearMap.range f.hom.hom.hom = ⊤ := Submodule.eq_top_of_finrank_eq heq
      have hsurj : Function.Surjective f.hom.hom.hom := LinearMap.range_eq_top.mp htop
      have hiso_mod : IsIso ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map f.hom) :=
        (ConcreteCategory.isIso_iff_bijective
          ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map f.hom)).mpr ⟨hinj, hsurj⟩
      have hiso_fg : IsIso ((Action.forget (FGModuleCat.{u} k) G).map f) :=
        isIso_of_reflects_iso f.hom (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k))
      exact isIso_of_reflects_iso f (Action.forget (FGModuleCat.{u} k) G)

/-- `W₁ = k(1 - g)` is a simple object in `FDRep k Z2`. -/
theorem simple_W₁ : Simple (W₁ k) :=
  simple_of_finrank_eq_one (W₁ k) (Module.finrank_self k)

/-- `W₂ = k(1 + g)` is a simple object in `FDRep k Z2`. -/
theorem simple_W₂ : Simple (W₂ k) :=
  simple_of_finrank_eq_one (W₂ k) (Module.finrank_self k)

/-- When `char k ≠ 2`, the sign representation `W₁` and trivial representation `W₂` are not
isomorphic. -/
theorem isEmpty_W₁_iso_W₂ [NeZero (2 : k)] : IsEmpty (W₁ k ≅ W₂ k) := by
  refine ⟨fun e ↦ ?_⟩
  have hcomm := congrArg (fun φ : k →ₗ[k] k ↦ φ (1 : k))
    (FDRep.hom_hom_hom_comm e.hom z2Gen)
  change e.hom.hom.hom ((W₁ k).ρ z2Gen (1 : k)) = (W₂ k).ρ z2Gen (e.hom.hom.hom (1 : k)) at hcomm
  rw [W₁_ρ_apply, W₂_ρ_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h z2Gen_ne_one),
    map_neg] at hcomm
  have h2 : (2 : k) * e.hom.hom.hom (1 : k) = 0 := by
    calc
      (2 : k) * e.hom.hom.hom (1 : k) = e.hom.hom.hom (1 : k) + e.hom.hom.hom (1 : k) := two_mul _
      _ = -(e.hom.hom.hom (1 : k)) + e.hom.hom.hom (1 : k) := congrArg (· + _) hcomm.symm
      _ = 0 := neg_add_cancel _
  have h10 : e.hom.hom.hom (1 : k) = 0 := (mul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : k))
  have hinv := congrArg (fun u : W₁ k ⟶ W₁ k ↦ u.hom.hom.hom (1 : k)) e.hom_inv_id
  change e.inv.hom.hom.hom (e.hom.hom.hom (1 : k)) = (1 : k) at hinv
  rw [h10, map_zero] at hinv
  exact zero_ne_one hinv

/-- The `+1`-eigenspace of the generator `g ∈ ℤ₂` acting on `V : FDRep k Z2`. -/
noncomputable def z2PosSpace (V : FDRep.{u} k Z2) : Submodule k V :=
  LinearMap.ker (V.ρ z2Gen - LinearMap.id)

/-- The `-1`-eigenspace of the generator `g ∈ ℤ₂` acting on `V : FDRep k Z2`. -/
noncomputable def z2NegSpace (V : FDRep.{u} k Z2) : Submodule k V :=
  LinearMap.ker (V.ρ z2Gen + LinearMap.id)

private lemma mem_z2PosSpace_iff (V : FDRep.{u} k Z2) (v : V) :
    v ∈ z2PosSpace V ↔ V.ρ z2Gen v = v := by
  simp [z2PosSpace, LinearMap.mem_ker, sub_eq_zero]

private lemma mem_z2NegSpace_iff (V : FDRep.{u} k Z2) (v : V) :
    v ∈ z2NegSpace V ↔ V.ρ z2Gen v = -v := by
  simp [z2NegSpace, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]

private lemma z2_rho_gen_involutive (V : FDRep.{u} k Z2) (v : V) :
    V.ρ z2Gen (V.ρ z2Gen v) = v := by
  have h := congrArg (fun φ : V →ₗ[k] V ↦ φ v) (V.ρ.map_mul z2Gen z2Gen).symm
  simpa [z2Gen_mul_self] using h

private noncomputable def z2ProjPos (V : FDRep.{u} k Z2) :
    V →ₗ[k] z2PosSpace V where
  toFun v := ⟨(2 : k)⁻¹ • (v + V.ρ z2Gen v), by
    rw [mem_z2PosSpace_iff, map_smul, map_add, z2_rho_gen_involutive, add_comm]⟩
  map_add' v w := by
    ext; simp only [Submodule.coe_add, map_add, smul_add]; abel
  map_smul' c v := by
    ext; simp only [SetLike.val_smul, RingHom.id_apply, map_smul, smul_add, smul_comm c]

private noncomputable def z2ProjNeg (V : FDRep.{u} k Z2) :
    V →ₗ[k] z2NegSpace V where
  toFun v := ⟨(2 : k)⁻¹ • (v - V.ρ z2Gen v), by
    rw [mem_z2NegSpace_iff, map_smul, map_sub, z2_rho_gen_involutive, ← smul_neg, neg_sub]⟩
  map_add' v w := by
    ext; simp only [Submodule.coe_add, map_add, smul_sub, smul_add]; abel
  map_smul' c v := by
    ext; simp only [SetLike.val_smul, RingHom.id_apply, map_smul, smul_sub, smul_comm c]

private lemma z2ProjPos_add_z2ProjNeg [NeZero (2 : k)] (V : FDRep.{u} k Z2) (v : V) :
    (z2ProjPos V v : V) + (z2ProjNeg V v : V) = v := by
  change (2 : k)⁻¹ • (v + V.ρ z2Gen v) + (2 : k)⁻¹ • (v - V.ρ z2Gen v) = v
  rw [← smul_add]
  have hadd : (v + V.ρ z2Gen v) + (v - V.ρ z2Gen v) = (2 : k) • v := by
    rw [two_smul]; abel
  rw [hadd, smul_smul, inv_mul_cancel₀ (NeZero.ne (2 : k)), one_smul]

private lemma z2ProjPos_of_pos [NeZero (2 : k)] (V : FDRep.{u} k Z2) (v : z2PosSpace V) :
    z2ProjPos V v = v := by
  ext
  have hv : V.ρ z2Gen v = v := (mem_z2PosSpace_iff V v).mp v.2
  change (2 : k)⁻¹ • ((v : V) + V.ρ z2Gen v) = v
  rw [hv, ← two_smul k (v : V), smul_smul, inv_mul_cancel₀ (NeZero.ne (2 : k)), one_smul]

private lemma z2ProjNeg_of_pos (V : FDRep.{u} k Z2) (v : z2PosSpace V) :
    z2ProjNeg V v = 0 := by
  ext
  have hv : V.ρ z2Gen v = v := (mem_z2PosSpace_iff V v).mp v.2
  change (2 : k)⁻¹ • ((v : V) - V.ρ z2Gen v) = 0
  rw [hv, sub_self, smul_zero]

private lemma z2ProjPos_of_neg (V : FDRep.{u} k Z2) (v : z2NegSpace V) :
    z2ProjPos V v = 0 := by
  ext
  have hv : V.ρ z2Gen v = -v := (mem_z2NegSpace_iff V v).mp v.2
  change (2 : k)⁻¹ • ((v : V) + V.ρ z2Gen v) = 0
  rw [hv, add_neg_cancel, smul_zero]

private lemma z2ProjNeg_of_neg [NeZero (2 : k)] (V : FDRep.{u} k Z2) (v : z2NegSpace V) :
    z2ProjNeg V v = v := by
  ext
  have hv : V.ρ z2Gen v = -v := (mem_z2NegSpace_iff V v).mp v.2
  change (2 : k)⁻¹ • ((v : V) - V.ρ z2Gen v) = v
  rw [hv, sub_neg_eq_add, ← two_smul k (v : V), smul_smul, inv_mul_cancel₀ (NeZero.ne (2 : k)),
    one_smul]

private lemma z2ProjPos_rho (V : FDRep.{u} k Z2) (g : Z2) (v : V) :
    z2ProjPos V (V.ρ g v) = z2ProjPos V v := by
  rcases z2_eq_one_or_gen g with rfl | rfl
  · simp
  · ext
    change (2 : k)⁻¹ • (V.ρ z2Gen v + V.ρ z2Gen (V.ρ z2Gen v)) = (2 : k)⁻¹ • (v + V.ρ z2Gen v)
    rw [z2_rho_gen_involutive, add_comm]

private lemma z2ProjNeg_rho (V : FDRep.{u} k Z2) (g : Z2) (v : V) :
    z2ProjNeg V (V.ρ g v) = if g = 1 then z2ProjNeg V v else -z2ProjNeg V v := by
  rcases z2_eq_one_or_gen g with rfl | rfl
  · simp
  · ext
    simp only [z2Gen_ne_one, ite_false, Submodule.coe_neg]
    change (2 : k)⁻¹ • (V.ρ z2Gen v - V.ρ z2Gen (V.ρ z2Gen v)) =
      -((2 : k)⁻¹ • (v - V.ρ z2Gen v))
    rw [z2_rho_gen_involutive, ← smul_neg, neg_sub]

@[reassoc]
private lemma biproduct_lift_comp_desc {C : Type u} [Category.{v} C] [Preadditive C]
    {J : Type*} [Fintype J] {X : C} {Y : J → C} [HasBiproduct Y]
    (f : ∀ j, X ⟶ Y j) (g : ∀ j, Y j ⟶ X) :
    biproduct.lift f ≫ biproduct.desc g = ∑ j : J, f j ≫ g j := by
  calc
    biproduct.lift f ≫ biproduct.desc g = biproduct.lift f ≫ 𝟙 (⨁ Y) ≫ biproduct.desc g := by
      rw [Category.id_comp]
    _ = biproduct.lift f ≫ (∑ j : J, biproduct.π Y j ≫ biproduct.ι Y j) ≫ biproduct.desc g := by
      rw [← biproduct.total]
    _ = ∑ j : J, f j ≫ g j := by
      simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
        biproduct.lift_π_assoc, biproduct.ι_desc]

private lemma fdRep_sum_apply {G : Type v} [Group G] {X Y : FDRep.{u} k G}
    {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) (x : X) :
    (∑ i ∈ s, f i).hom.hom.hom x = ∑ i ∈ s, (f i).hom.hom.hom x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).hom.hom.hom x + ·) ih

/-- Every finite-dimensional representation `V` of `ℤ₂` over a field `k` with `char k ≠ 2`
decomposes as a finite biproduct of copies of the trivial representation `W₂` (from the
`+1`-eigenspace) and copies of the sign representation `W₁` (from the `-1`-eigenspace). -/
theorem z2_decomp_biproduct [NeZero (2 : k)] (V : FDRep.{u} k Z2) :
    Nonempty (V ≅
      (⨁ fun _ : Fin (Module.finrank k (z2PosSpace V)) ↦ W₂ k) ⊞
      (⨁ fun _ : Fin (Module.finrank k (z2NegSpace V)) ↦ W₁ k)) := by
  set d₁ := Module.finrank k (z2PosSpace V)
  set d₂ := Module.finrank k (z2NegSpace V)
  let b₁ : Module.Basis (Fin d₁) k (z2PosSpace V) := Module.finBasis k (z2PosSpace V)
  let b₂ : Module.Basis (Fin d₂) k (z2NegSpace V) := Module.finBasis k (z2NegSpace V)
  let ι₁ : ∀ _ : Fin d₁, W₂ k ⟶ V := fun i ↦
    { hom := FGModuleCat.ofHom (LinearMap.toSpanSingleton k V (b₁ i : V))
      comm g := FGModuleCat.hom_ext <| LinearMap.ext fun a ↦ by
        change a • (b₁ i : V) = V.ρ g (a • (b₁ i : V))
        rw [map_smul]
        rcases z2_eq_one_or_gen g with rfl | rfl
        · simp
        · rw [(mem_z2PosSpace_iff V (b₁ i)).mp (b₁ i).2] }
  let ι₂ : ∀ _ : Fin d₂, W₁ k ⟶ V := fun j ↦
    { hom := FGModuleCat.ofHom (LinearMap.toSpanSingleton k V (b₂ j : V))
      comm g := FGModuleCat.hom_ext <| LinearMap.ext fun a ↦ by
        change ((W₁ k).ρ g a) • (b₂ j : V) = V.ρ g (a • (b₂ j : V))
        rw [W₁_ρ_apply, map_smul]
        rcases z2_eq_one_or_gen g with rfl | rfl
        · simp
        · simp only [z2Gen_ne_one, ite_false, neg_smul,
            (mem_z2NegSpace_iff V (b₂ j)).mp (b₂ j).2, smul_neg] }
  let π₁ : ∀ _ : Fin d₁, V ⟶ W₂ k := fun i ↦
    { hom := FGModuleCat.ofHom ((b₁.coord i).comp (z2ProjPos V))
      comm g := FGModuleCat.hom_ext <| LinearMap.ext fun v ↦ by
        change (b₁.coord i) (z2ProjPos V (V.ρ g v)) = (W₂ k).ρ g ((b₁.coord i) (z2ProjPos V v))
        rw [z2ProjPos_rho, W₂_ρ_apply] }
  let π₂ : ∀ _ : Fin d₂, V ⟶ W₁ k := fun j ↦
    { hom := FGModuleCat.ofHom ((b₂.coord j).comp (z2ProjNeg V))
      comm g := FGModuleCat.hom_ext <| LinearMap.ext fun v ↦ by
        change (b₂.coord j) (z2ProjNeg V (V.ρ g v)) = (W₁ k).ρ g ((b₂.coord j) (z2ProjNeg V v))
        rw [z2ProjNeg_rho, W₁_ρ_apply]
        by_cases hg : g = 1
        · simp [hg]
        · simp [hg] }
  let Φ : (⨁ fun _ : Fin d₁ ↦ W₂ k) ⊞ (⨁ fun _ : Fin d₂ ↦ W₁ k) ⟶ V :=
    biprod.desc (biproduct.desc ι₁) (biproduct.desc ι₂)
  let Ψ : V ⟶ (⨁ fun _ : Fin d₁ ↦ W₂ k) ⊞ (⨁ fun _ : Fin d₂ ↦ W₁ k) :=
    biprod.lift (biproduct.lift π₁) (biproduct.lift π₂)
  refine ⟨⟨Ψ, Φ, ?_, ?_⟩⟩
  · have hΨΦ : Ψ ≫ Φ =
        (∑ i : Fin d₁, π₁ i ≫ ι₁ i) + (∑ j : Fin d₂, π₂ j ≫ ι₂ j) := by
      simp only [Ψ, Φ, biprod.lift_desc, biproduct_lift_comp_desc]
    rw [hΨΦ]
    refine Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun v ↦ ?_
    have hsum₁ : (∑ i : Fin d₁, π₁ i ≫ ι₁ i).hom.hom.hom v = (z2ProjPos V v : V) := by
      rw [fdRep_sum_apply]
      calc
        ∑ i : Fin d₁, (π₁ i ≫ ι₁ i).hom.hom.hom v
            = ∑ i : Fin d₁, (((b₁.repr (z2ProjPos V v)) i • b₁ i : z2PosSpace V) : V) := rfl
        _ = ((∑ i : Fin d₁, (b₁.repr (z2ProjPos V v)) i • b₁ i : z2PosSpace V) : V) := by
          rw [Submodule.coe_sum]
        _ = (z2ProjPos V v : V) := congrArg Subtype.val (b₁.sum_repr (z2ProjPos V v))
    have hsum₂ : (∑ j : Fin d₂, π₂ j ≫ ι₂ j).hom.hom.hom v = (z2ProjNeg V v : V) := by
      rw [fdRep_sum_apply]
      calc
        ∑ j : Fin d₂, (π₂ j ≫ ι₂ j).hom.hom.hom v
            = ∑ j : Fin d₂, (((b₂.repr (z2ProjNeg V v)) j • b₂ j : z2NegSpace V) : V) := rfl
        _ = ((∑ j : Fin d₂, (b₂.repr (z2ProjNeg V v)) j • b₂ j : z2NegSpace V) : V) := by
          rw [Submodule.coe_sum]
        _ = (z2ProjNeg V v : V) := congrArg Subtype.val (b₂.sum_repr (z2ProjNeg V v))
    change (∑ i : Fin d₁, π₁ i ≫ ι₁ i).hom.hom.hom v +
        (∑ j : Fin d₂, π₂ j ≫ ι₂ j).hom.hom.hom v = v
    rw [hsum₁, hsum₂, z2ProjPos_add_z2ProjNeg]
  · apply biprod.hom_ext' <;> apply biprod.hom_ext
    · apply biproduct.hom_ext'; intro i
      apply biproduct.hom_ext; intro i'
      simp only [Φ, Ψ, Category.assoc, biprod.inl_desc_assoc, biprod.lift_fst_assoc,
        biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp, biprod.inl_fst_assoc,
        biproduct.ι_π]
      refine Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun a ↦ ?_
      change (b₁.coord i') (z2ProjPos V (a • (b₁ i : V))) = _
      have hproj : z2ProjPos V (a • (b₁ i : V)) = a • b₁ i := by
        rw [map_smul, z2ProjPos_of_pos]
      rw [hproj, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self]
      by_cases h : i = i'
      · subst h; simp
      · simp [h, Finsupp.single_eq_of_ne (Ne.symm h)]
    · apply biproduct.hom_ext'; intro i
      apply biproduct.hom_ext; intro j
      simp only [Φ, Ψ, Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd_assoc,
        biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp, biprod.inl_snd_assoc, zero_comp]
      refine Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun a ↦ ?_
      change (b₂.coord j) (z2ProjNeg V (a • (b₁ i : V))) = 0
      rw [map_smul, z2ProjNeg_of_pos, smul_zero, map_zero]
    · apply biproduct.hom_ext'; intro j
      apply biproduct.hom_ext; intro i
      simp only [Φ, Ψ, Category.assoc, biprod.inr_desc_assoc, biprod.lift_fst_assoc,
        biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp, biprod.inr_fst_assoc, zero_comp]
      refine Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun a ↦ ?_
      change (b₁.coord i) (z2ProjPos V (a • (b₂ j : V))) = 0
      rw [map_smul, z2ProjPos_of_neg, smul_zero, map_zero]
    · apply biproduct.hom_ext'; intro j
      apply biproduct.hom_ext; intro j'
      simp only [Φ, Ψ, Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd_assoc,
        biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp, biprod.inr_snd_assoc,
        biproduct.ι_π]
      refine Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun a ↦ ?_
      change (b₂.coord j') (z2ProjNeg V (a • (b₂ j : V))) = _
      have hproj : z2ProjNeg V (a • (b₂ j : V)) = a • b₂ j := by
        rw [map_smul, z2ProjNeg_of_neg]
      rw [hproj, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self]
      by_cases h : j = j'
      · subst h; simp
      · simp [h, Finsupp.single_eq_of_ne (Ne.symm h)]

/-- Every simple object in `FDRep k Z2` (with `char k ≠ 2`) is isomorphic to either `W₁` or `W₂`.
-/
theorem z2_simple_iso_W₁_or_W₂ [NeZero (2 : k)] (V : FDRep.{u} k Z2) [Simple V] :
    Nonempty (V ≅ W₁ k) ∨ Nonempty (V ≅ W₂ k) := by
  obtain ⟨e⟩ := z2_decomp_biproduct V
  let d₁ := Module.finrank k (z2PosSpace V)
  let d₂ := Module.finrank k (z2NegSpace V)
  let P₁ : FDRep.{u} k Z2 := ⨁ fun _ : Fin d₁ ↦ W₂ k
  let P₂ : FDRep.{u} k Z2 := ⨁ fun _ : Fin d₂ ↦ W₁ k
  by_cases h₁ : 0 < d₁
  · right
    let j₀ : Fin d₁ := ⟨0, h₁⟩
    let f : W₂ k ⟶ V :=
      biproduct.ι (fun _ : Fin d₁ ↦ W₂ k) j₀ ≫ (biprod.inl : P₁ ⟶ P₁ ⊞ P₂) ≫ e.inv
    have hmono : Mono f := by
      have : Mono (biproduct.ι (fun _ : Fin d₁ ↦ W₂ k) j₀) := inferInstance
      have : Mono (biprod.inl : P₁ ⟶ P₁ ⊞ P₂) := inferInstance
      have : Mono e.inv := inferInstance
      exact mono_comp _ _
    have hne : f ≠ 0 := by
      intro hf0
      have hsplit : f ≫ e.hom ≫ biprod.fst ≫ biproduct.π (fun _ : Fin d₁ ↦ W₂ k) j₀ = 𝟙 (W₂ k) :=
        by
          simp only [f, Category.assoc, Iso.inv_hom_id_assoc]
          rw [← Category.assoc (biprod.inl : P₁ ⟶ P₁ ⊞ P₂), biprod.inl_fst, Category.id_comp,
            biproduct.ι_π_self]
      rw [hf0, zero_comp] at hsplit
      have : Simple (W₂ k) := simple_W₂
      exact (Simple.not_isZero (W₂ k)) ((IsZero.iff_id_eq_zero _).mpr hsplit.symm)
    have : IsIso f := (Simple.mono_isIso_iff_nonzero f).mpr hne
    exact ⟨(asIso f).symm⟩
  · by_cases h₂ : 0 < d₂
    · left
      let j₀ : Fin d₂ := ⟨0, h₂⟩
      let f : W₁ k ⟶ V :=
        biproduct.ι (fun _ : Fin d₂ ↦ W₁ k) j₀ ≫ (biprod.inr : P₂ ⟶ P₁ ⊞ P₂) ≫ e.inv
      have hmono : Mono f := by
        have : Mono (biproduct.ι (fun _ : Fin d₂ ↦ W₁ k) j₀) := inferInstance
        have : Mono (biprod.inr : P₂ ⟶ P₁ ⊞ P₂) := inferInstance
        have : Mono e.inv := inferInstance
        exact mono_comp _ _
      have hne : f ≠ 0 := by
        intro hf0
        have hsplit :
            f ≫ e.hom ≫ biprod.snd ≫ biproduct.π (fun _ : Fin d₂ ↦ W₁ k) j₀ = 𝟙 (W₁ k) := by
          simp only [f, Category.assoc, Iso.inv_hom_id_assoc]
          rw [← Category.assoc (biprod.inr : P₂ ⟶ P₁ ⊞ P₂), biprod.inr_snd, Category.id_comp,
            biproduct.ι_π_self]
        rw [hf0, zero_comp] at hsplit
        have : Simple (W₁ k) := simple_W₁
        exact (Simple.not_isZero (W₁ k)) ((IsZero.iff_id_eq_zero _).mpr hsplit.symm)
      have : IsIso f := (Simple.mono_isIso_iff_nonzero f).mpr hne
      exact ⟨(asIso f).symm⟩
    · exfalso
      have hd₁ : d₁ = 0 := Nat.eq_zero_of_not_pos h₁
      have hd₂ : d₂ = 0 := Nat.eq_zero_of_not_pos h₂
      have hz₁ : IsZero P₁ := by
        rw [IsZero.iff_id_eq_zero]; apply biproduct.hom_ext; intro i; exact absurd i.isLt (by omega)
      have hz₂ : IsZero P₂ := by
        rw [IsZero.iff_id_eq_zero]; apply biproduct.hom_ext; intro i; exact absurd i.isLt (by omega)
      have hzb : IsZero (P₁ ⊞ P₂) := by
        rw [IsZero.iff_id_eq_zero]
        apply biprod.hom_ext'
        · exact hz₁.eq_of_src _ _
        · exact hz₂.eq_of_src _ _
      exact Simple.not_isZero V (hzb.of_iso e)

end Semisimplicity

section TensorCategoryStructure

variable (k : Type u) [Field k]

private instance instIsHomFiniteCategory_fdRep (G : Type v) [Group G] :
    IsHomFiniteCategory k (FDRep.{u} k G) where
  finiteDimensional_hom X Y := by
    let ι : (X ⟶ Y) →ₗ[k] (X.V ⟶ Y.V) :=
      { toFun f := f.hom
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have hinj : Function.Injective ι := fun f g h ↦ Action.Hom.ext h
    exact Module.Finite.of_injective ι hinj

private instance instIsLengthAbelianCat_fdRep (G : Type v) [Group G] :
    IsLengthAbelianCat (FDRep.{u} k G) :=
  isLengthAbelianCat_of_preservesMono_reflectsIso
    (Action.forget (FGModuleCat.{u} k) G)

/-- `FDRep k Z2` is a tensor category over `k` (in particular, a locally finite `k`-linear abelian
rigid monoidal category with `End(𝟙) ≃ k`, hence indecomposable). -/
theorem fdRepZ2_isTensorCategory :
    @IsTensorCategory k _ (FDRep.{u} k Z2) _ _ _ _ _ _
      BraidedCategory.rigidCategoryOfRightRigidCategory := by
  let : RigidCategory (FDRep.{u} k Z2) := BraidedCategory.rigidCategoryOfRightRigidCategory
  have : IsLocallyFiniteLinearAbelian k (FDRep.{u} k Z2) := {}
  have hbij : Function.Bijective
      (LinearMap.toSpanSingleton k (𝟙_ (FDRep.{u} k Z2) ⟶ 𝟙_ (FDRep.{u} k Z2))
        (𝟙 (𝟙_ (FDRep.{u} k Z2)))) := by
    let : RigidCategory (FGModuleCat.{u} k) := BraidedCategory.rigidCategoryOfRightRigidCategory
    have hfg : Function.Bijective
        (LinearMap.toSpanSingleton k (𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k))
          (𝟙 (𝟙_ (FGModuleCat.{u} k)))) :=
      (FGModuleCat.isTensorCategory k).bijective_toSpanSingleton_unit
    refine ⟨fun c₁ c₂ h ↦ ?_, fun f ↦ ?_⟩
    · apply hfg.injective
      exact congrArg (fun g : 𝟙_ (FDRep.{u} k Z2) ⟶ 𝟙_ (FDRep.{u} k Z2) ↦ g.hom) h
    · obtain ⟨c, hc⟩ := hfg.surjective f.hom
      refine ⟨c, Action.Hom.ext ?_⟩
      simpa [LinearMap.toSpanSingleton_apply] using hc
  exact { bijective_toSpanSingleton_unit := hbij }

end TensorCategoryStructure

section MainClaims

variable {k : Type u} [Field k]

private noncomputable def biproductFinSuccIso {A : Type u} [Category.{v} A] [Abelian A]
    [HasFiniteBiproducts A] (X : A) (n : ℕ) :
    (⨁ fun _ : Fin (n + 1) ↦ X) ≅ X ⊞ (⨁ fun _ : Fin n ↦ X) where
  hom := biprod.lift (biproduct.π (fun _ : Fin (n + 1) ↦ X) 0)
    (biproduct.lift fun i : Fin n ↦ biproduct.π (fun _ : Fin (n + 1) ↦ X) i.succ)
  inv := biprod.desc (biproduct.ι (fun _ : Fin (n + 1) ↦ X) 0)
    (biproduct.desc fun i : Fin n ↦ biproduct.ι (fun _ : Fin (n + 1) ↦ X) i.succ)
  hom_inv_id := by
    apply biproduct.hom_ext'; intro a
    apply biproduct.hom_ext; intro b
    simp only [biprod.lift_desc, Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
      biproduct.ι_π_assoc, Category.comp_id]
    rw [biproduct_lift_comp_desc_assoc]
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc, biproduct.ι_π_assoc]
    refine Fin.cases ?_ (fun i ↦ ?_) a
    · refine Fin.cases ?_ (fun j ↦ ?_) b
      · simp [Fin.succ_ne_zero]
      · simp [Fin.succ_ne_zero, eq_comm]
    · refine Fin.cases ?_ (fun j ↦ ?_) b
      · simp [Fin.succ_ne_zero i]
      · rw [Finset.sum_eq_single i]
        · simp [biproduct.ι_π, Fin.succ_ne_zero i]
        · intro l _ hli
          simp [Ne.symm hli]
        · intro hi; exact absurd (Finset.mem_univ i) hi
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp
    · apply biproduct.hom_ext; intro j
      simp [biproduct.ι_π_ne _ (Fin.succ_ne_zero j).symm]
    · apply biproduct.hom_ext'; intro i
      simp [biproduct.ι_π_ne _ (Fin.succ_ne_zero i)]
    · apply biproduct.hom_ext'; intro i
      apply biproduct.hom_ext; intro j
      simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd_assoc,
        biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp, biprod.inr_snd_assoc,
        biproduct.ι_π]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Fin.succ_inj.not.mpr h]

private lemma prop_biproduct_const {A : Type u} [Category.{v} A] [Abelian A]
    [HasFiniteBiproducts A] (P : ObjectProperty A) [P.IsSerreClass] {X : A} (hX : P X) :
    ∀ n : ℕ, P (⨁ fun _ : Fin n ↦ X)
  | 0 => P.prop_of_isZero (by
      rw [IsZero.iff_id_eq_zero]
      apply biproduct.hom_ext; intro i; exact absurd i.isLt (Nat.not_lt_zero _))
  | n + 1 => by
    have ih : P (⨁ fun _ : Fin n ↦ X) := prop_biproduct_const P hX n
    have hbip : P (X ⊞ (⨁ fun _ : Fin n ↦ X)) :=
      P.prop_X₂_of_shortExact (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact hX ih
    exact P.prop_of_iso (biproductFinSuccIso X n).symm hbip

/-- **Example 4.13 (key step)**: If `P` is a Serre subcategory of `FDRep k Z2` admitting a
monoidal Serre localization `T : FDRep k Z2 ⥤ B`, and `W₁ ∈ P`, then `W₂ ∈ P` via the
`k[ℤ₂]`-isomorphism `z2TensorIso : W₁ ⊗ W₁ ≅ W₂`. -/
theorem example413_mem_W₂_of_mem_W₁
    {P : ObjectProperty (FDRep.{u} k Z2)} [P.IsSerreClass]
    {B : Type u'} [Category.{v'} B] [Abelian B] [MonoidalCategory B]
    (T : FDRep.{u} k Z2 ⥤ B) [T.Additive] [T.IsLocalization P.isoModSerre] [T.Monoidal]
    (hW₁ : P (W₁ k)) :
    P (W₂ k) := by
  have hTW₁ : IsZero (T.obj (W₁ k)) := (isZero_obj_iff T (W₁ k)).mpr hW₁
  have hT0 : IsZero (T.obj (0 : FDRep.{u} k Z2)) :=
    T.map_isZero (isZero_zero (FDRep.{u} k Z2))
  let eW₁0 : T.obj (W₁ k) ≅ T.obj (0 : FDRep.{u} k Z2) := hTW₁.iso hT0
  have h0W₁ : IsZero ((0 : FDRep.{u} k Z2) ⊗ W₁ k) :=
    IsTwoSidedTensorIdeal.tensor_right (W₁ k) (isZero_zero (FDRep.{u} k Z2))
  have hT0W₁ : IsZero (T.obj ((0 : FDRep.{u} k Z2) ⊗ W₁ k)) := T.map_isZero h0W₁
  let e : T.obj (W₁ k ⊗ W₁ k) ≅ T.obj ((0 : FDRep.{u} k Z2) ⊗ W₁ k) :=
    (Functor.Monoidal.μIso T (W₁ k) (W₁ k)).symm ≪≫ (eW₁0 ⊗ᵢ Iso.refl (T.obj (W₁ k))) ≪≫
      Functor.Monoidal.μIso T (0 : FDRep.{u} k Z2) (W₁ k)
  have hTW₁W₁ : IsZero (T.obj (W₁ k ⊗ W₁ k)) := hT0W₁.of_iso e
  have hPtensor : P (W₁ k ⊗ W₁ k) := (isZero_obj_iff T (W₁ k ⊗ W₁ k)).mp hTW₁W₁
  exact P.prop_of_iso (z2TensorIso k) hPtensor

/-- **Example 4.13 (first conclusion)**: Over a field `k` with `char k ≠ 2`, if `P` is a Serre
subcategory of `FDRep k Z2` admitting a monoidal Serre localization `T : FDRep k Z2 ⥤ B`, and
`W₁ ∈ P`, then `P = ⊤` (every object of `FDRep k Z2` belongs to `P`). -/
theorem example413_eq_top_of_mem_W₁ [NeZero (2 : k)]
    {P : ObjectProperty (FDRep.{u} k Z2)} [P.IsSerreClass]
    {B : Type u'} [Category.{v'} B] [Abelian B] [MonoidalCategory B]
    (T : FDRep.{u} k Z2 ⥤ B) [T.Additive] [T.IsLocalization P.isoModSerre] [T.Monoidal]
    (hW₁ : P (W₁ k)) :
    P = ⊤ := by
  have hW₂ : P (W₂ k) := example413_mem_W₂_of_mem_W₁ T hW₁
  ext V
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨e⟩ := z2_decomp_biproduct V
  have hpos : P (⨁ fun _ : Fin (Module.finrank k (z2PosSpace V)) ↦ W₂ k) :=
    prop_biproduct_const P hW₂ _
  have hneg : P (⨁ fun _ : Fin (Module.finrank k (z2NegSpace V)) ↦ W₁ k) :=
    prop_biproduct_const P hW₁ _
  have hbiprod :
      P ((⨁ fun _ : Fin (Module.finrank k (z2PosSpace V)) ↦ W₂ k) ⊞
        (⨁ fun _ : Fin (Module.finrank k (z2NegSpace V)) ↦ W₁ k)) :=
    P.prop_X₂_of_shortExact (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact hpos hneg
  exact P.prop_of_iso e.symm hbiprod

/-- **Example 4.13 (second conclusion)**: If `T : FDRep k Z2 ⥤ B` is a monoidal Serre localization
at `P` and `𝟙_ B` is nonzero, then `W₂ ∉ P`. -/
theorem example413_not_mem_W₂_of_not_isZero_unit
    {P : ObjectProperty (FDRep.{u} k Z2)} [P.IsSerreClass]
    {B : Type u'} [Category.{v'} B] [Abelian B] [MonoidalCategory B]
    (T : FDRep.{u} k Z2 ⥤ B) [T.Additive] [T.IsLocalization P.isoModSerre] [T.Monoidal]
    (hunit : ¬ IsZero (𝟙_ B)) :
    ¬ P (W₂ k) := by
  intro hW₂
  have hPunit : P (𝟙_ (FDRep.{u} k Z2)) := P.prop_of_iso (W₂IsoUnit k) hW₂
  have hTunit : IsZero (T.obj (𝟙_ (FDRep.{u} k Z2))) := (isZero_obj_iff T _).mpr hPunit
  exact hunit (hTunit.of_iso (Functor.Monoidal.εIso T))

/-- Under the same hypotheses, `W₁ ∉ P` as well. -/
theorem example413_not_mem_W₁_of_not_isZero_unit
    {P : ObjectProperty (FDRep.{u} k Z2)} [P.IsSerreClass]
    {B : Type u'} [Category.{v'} B] [Abelian B] [MonoidalCategory B]
    (T : FDRep.{u} k Z2 ⥤ B) [T.Additive] [T.IsLocalization P.isoModSerre] [T.Monoidal]
    (hunit : ¬ IsZero (𝟙_ B)) :
    ¬ P (W₁ k) :=
  fun hW₁ ↦ example413_not_mem_W₂_of_not_isZero_unit T hunit
    (example413_mem_W₂_of_mem_W₁ T hW₁)

/-- In particular, if the monoidal Serre localization `B` of `FDRep k Z2` at `P` is a tensor
category over `k`, then neither `W₁` nor `W₂` lies in `P`. -/
theorem example413_not_mem_W₁_W₂_of_isTensorCategory
    {P : ObjectProperty (FDRep.{u} k Z2)} [P.IsSerreClass]
    {B : Type u'} [Category.{v'} B] [Abelian B] [Linear k B]
    [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] [RigidCategory B]
    [IsTensorCategory k B]
    (T : FDRep.{u} k Z2 ⥤ B) [T.Additive] [T.IsLocalization P.isoModSerre] [T.Monoidal] :
    ¬ P (W₁ k) ∧ ¬ P (W₂ k) :=
  ⟨example413_not_mem_W₁_of_not_isZero_unit T (IsRingCategory.not_isZero_unit (k := k) (A := B)),
   example413_not_mem_W₂_of_not_isZero_unit T (IsRingCategory.not_isZero_unit (k := k) (A := B))⟩

end MainClaims

end Example413

end Papers.arxiv_2403_06244
