module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmay Inamdar, "A Ramsey theorem for the
   reals", arXiv:2405.18431, https://arxiv.org/abs/2405.18431. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.CumulativeHierarchy.ElementaryClub
public import PaperLib.SetTheory.IteratedProperForcing.CountableIdeal
public import Papers.arxiv_2405_18431.LeftSeparation

/-!
# Embedding Point-Countable Bases into $H(\Omega)$, Elementary Submodel Selection, and Ideals

This module sets up the set-theoretic encoding and elementary submodel framework used to prove the
topological partition theorem for regular spaces with a point-countable basis, under standard Lean
axioms:

1. **ZFC encoding and trace map**: `subsetZF` and `familyZF` embed subsets `U : Set X` and
   families `ℬ : Set (Set X)` into `ZFSet.powerset X_zf` inside a hereditary stage `H_ Ω` via an
   embedding `e : X ↪ ZFSet.{u}`, while `embToH` and `traceX` project countable subsets of
   `(H_ Ω).toSubstructure` back to `Set.CountableSubset X`.
2. **Point-countable neighborhood absorption**: whenever `x` lies in the closure of `traceX M` for
   a countable elementary submodel `M` containing `familyZF X_zf e ℬ`, every member `U ∈ ℬ`
   containing `x` has its ZFC code `subsetZF X_zf e U` inside `ZFSet.ofCountableSubset (H_ Ω) M`.
3. **Poset of positive sets and fine normal ideals**: `MemC1` and `le₁` formalize pairs `(A, I)`
   with `I` a fine normal ideal on `Set.CountableSubset H` and `A ⊆ Λ₁` positive (`A ∉ I`),
   ordered by subset inclusion and ideal extension, together with ideal restriction and
   nonemptiness via `Set.CountableSubset.nonstationaryIdeal`.
4. **Standing elementary-submodel choice and pressing-down lemmas**:
   `exists_stationary_submodel_choice` constructs a regular `Ω > ℵ₀`, point-countable basis `ℬ`
   with countable local enumerations `U`, stationary family `Λ₁` of elementary submodels, and
   choice map `F` picking boundary closure points `F M ∈ closure (traceX M) \ traceX M`;
   `exists_subset_const_nbhd_of_memC1` stabilizes `U (F M) k` on a positive subset, and
   `fiber_eq_mem_ideal_of_memC1` proves every fiber `{M ∈ A | F M = x}` is `I`-null.

## Source correspondence

- `main.tex` (`arXiv:2405.18431`):
  - `\label{lemma42}` (`main.tex:510-515`): `subsetZF_mem_of_mem_closure_traceX`,
    `subsetZFToH_mem_of_mem_closure_traceX`, `exists_mem_of_mem_closure_traceX`.
  - Standing choice setup (`main.tex:517-532`): `exists_stationary_submodel_choice`.
  - `\label{defC1}` (`main.tex:534-545`): `MemC1`, `le₁`, `memC1_nonstationaryIdeal`.
  - `\label{lemma44}` (`main.tex:548-551`): `exists_subset_const_nbhd_of_memC1`.
  - `\label{lemma45}` (`main.tex:553-558`): `fiber_eq_mem_ideal_of_isFineIdeal`,
    `fiber_eq_mem_ideal_of_memC1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_18431

open Set
open scoped Cardinal ZFSet

universe u

/-! ### ZFC encoding of subsets, families, and submodel traces -/

section ZFCEncoding

/-- Encodes a subset `U : Set X` as the ZFC subset `{e x | x ∈ U} ∩ X_zf` of `X_zf`. -/
def subsetZF {X : Type u} (X_zf : ZFSet.{u}) (e : X ↪ ZFSet.{u}) (U : Set X) : ZFSet.{u} :=
  X_zf.sep fun z ↦ ∃ x ∈ U, e x = z

/-- Definitional unfolding of `subsetZF`. -/
theorem subsetZF_def {X : Type u} (X_zf : ZFSet.{u}) (e : X ↪ ZFSet.{u}) (U : Set X) :
    subsetZF X_zf e U = X_zf.sep fun z ↦ ∃ x ∈ U, e x = z := by rfl

/-- Unconditional membership characterization of `subsetZF`. -/
theorem mem_subsetZF_iff_exists {X : Type u} {X_zf : ZFSet.{u}} {e : X ↪ ZFSet.{u}}
    {U : Set X} {z : ZFSet.{u}} :
    z ∈ subsetZF X_zf e U ↔ z ∈ X_zf ∧ ∃ x ∈ U, e x = z := by
  rw [subsetZF_def, ZFSet.mem_sep]

/-- Membership of `e x` in `subsetZF X_zf e U` when `e` maps `X` into `X_zf`. -/
@[simp]
theorem mem_subsetZF_iff {X : Type u} {X_zf : ZFSet.{u}} {e : X ↪ ZFSet.{u}}
    (h_emb : ∀ x : X, e x ∈ X_zf) {U : Set X} {x : X} :
    e x ∈ subsetZF X_zf e U ↔ x ∈ U := by
  rw [mem_subsetZF_iff_exists]
  exact ⟨fun ⟨_, y, hyU, hyx⟩ ↦ (e.injective hyx) ▸ hyU, fun hxU ↦ ⟨h_emb x, x, hxU, rfl⟩⟩

/-- Every `subsetZF X_zf e U` is a subset of `X_zf`. -/
theorem subsetZF_subset {X : Type u} (X_zf : ZFSet.{u}) (e : X ↪ ZFSet.{u}) (U : Set X) :
    subsetZF X_zf e U ⊆ X_zf :=
  subsetZF_def X_zf e U ▸ ZFSet.sep_subset

/-- Every `subsetZF X_zf e U` belongs to `ZFSet.powerset X_zf`. -/
theorem subsetZF_mem_powerset {X : Type u} (X_zf : ZFSet.{u}) (e : X ↪ ZFSet.{u})
    (U : Set X) : subsetZF X_zf e U ∈ ZFSet.powerset X_zf :=
  ZFSet.mem_powerset.mpr (subsetZF_subset X_zf e U)

/-- `subsetZF X_zf e` is injective whenever `e` maps `X` into `X_zf`. -/
theorem subsetZF_injective {X : Type u} {X_zf : ZFSet.{u}} {e : X ↪ ZFSet.{u}}
    (h_emb : ∀ x : X, e x ∈ X_zf) : Function.Injective (subsetZF X_zf e) := by
  intro U V hUV
  ext x
  rw [← mem_subsetZF_iff h_emb, hUV, mem_subsetZF_iff h_emb]

/-- When `X_zf ∈ H_ Ω`, every `subsetZF X_zf e U` belongs to `H_ Ω`. -/
theorem subsetZF_mem_hereditarilyLt {X : Type u} {Ω : Cardinal.{u}} {X_zf : ZFSet.{u}}
    (e : X ↪ ZFSet.{u}) (hX : X_zf ∈ H_ Ω) (U : Set X) : subsetZF X_zf e U ∈ H_ Ω :=
  ZFSet.mem_hereditarilyLt_of_subset (subsetZF_subset X_zf e U) hX

/-- Encodes a family `ℬ : Set (Set X)` as a ZFC subset of `ZFSet.powerset X_zf`. -/
def familyZF {X : Type u} (X_zf : ZFSet.{u}) (e : X ↪ ZFSet.{u}) (ℬ : Set (Set X)) :
    ZFSet.{u} :=
  (ZFSet.powerset X_zf).sep fun S ↦ ∃ U ∈ ℬ, S = subsetZF X_zf e U

/-- Definitional unfolding of `familyZF`. -/
theorem familyZF_def {X : Type u} (X_zf : ZFSet.{u}) (e : X ↪ ZFSet.{u}) (ℬ : Set (Set X)) :
    familyZF X_zf e ℬ =
      (ZFSet.powerset X_zf).sep fun S ↦ ∃ U ∈ ℬ, S = subsetZF X_zf e U := by rfl

/-- Membership characterization of `familyZF`. -/
theorem mem_familyZF_iff {X : Type u} {X_zf : ZFSet.{u}} {e : X ↪ ZFSet.{u}}
    {ℬ : Set (Set X)} {S : ZFSet.{u}} :
    S ∈ familyZF X_zf e ℬ ↔ ∃ U ∈ ℬ, S = subsetZF X_zf e U := by
  rw [familyZF_def, ZFSet.mem_sep, and_iff_right_iff_imp]
  rintro ⟨U, _, rfl⟩
  exact subsetZF_mem_powerset X_zf e U

/-- Characterization of `subsetZF X_zf e U ∈ familyZF X_zf e ℬ` when `e` maps into `X_zf`. -/
@[simp]
theorem subsetZF_mem_familyZF_iff {X : Type u} {X_zf : ZFSet.{u}} {e : X ↪ ZFSet.{u}}
    (h_emb : ∀ x : X, e x ∈ X_zf) {ℬ : Set (Set X)} {U : Set X} :
    subsetZF X_zf e U ∈ familyZF X_zf e ℬ ↔ U ∈ ℬ := by
  rw [mem_familyZF_iff]
  exact ⟨fun ⟨V, hVℬ, hUV⟩ ↦ (subsetZF_injective h_emb hUV) ▸ hVℬ, fun hU ↦ ⟨U, hU, rfl⟩⟩

/-- Every `familyZF X_zf e ℬ` is a subset of `ZFSet.powerset X_zf`. -/
theorem familyZF_subset_powerset {X : Type u} (X_zf : ZFSet.{u}) (e : X ↪ ZFSet.{u})
    (ℬ : Set (Set X)) : familyZF X_zf e ℬ ⊆ ZFSet.powerset X_zf :=
  familyZF_def X_zf e ℬ ▸ ZFSet.sep_subset

/-- When `ZFSet.powerset X_zf ∈ H_ Ω`, `familyZF X_zf e ℬ` belongs to `H_ Ω`. -/
theorem familyZF_mem_hereditarilyLt {X : Type u} {Ω : Cardinal.{u}} {X_zf : ZFSet.{u}}
    (e : X ↪ ZFSet.{u}) (hpow : ZFSet.powerset X_zf ∈ H_ Ω) (ℬ : Set (Set X)) :
    familyZF X_zf e ℬ ∈ H_ Ω :=
  ZFSet.mem_hereditarilyLt_of_subset (familyZF_subset_powerset X_zf e ℬ) hpow

/-- Every embedded point `e x` belongs to `H_ Ω` whenever `e x ∈ X_zf ∈ H_ Ω`. -/
theorem emb_mem_hereditarilyLt {X : Type u} {Ω : Cardinal.{u}} {X_zf : ZFSet.{u}}
    {e : X ↪ ZFSet.{u}} (h_emb : ∀ x : X, e x ∈ X_zf) (hX_H : X_zf ∈ H_ Ω) (x : X) :
    e x ∈ H_ Ω :=
  (ZFSet.isTransitive_hereditarilyLt Ω).mem_trans (h_emb x) hX_H

/-- Lifts an embedding `e : X ↪ ZFSet.{u}` into `(H_ Ω).toSubstructure` via `X_zf ∈ H_ Ω`. -/
def embToH {X : Type u} {Ω : Cardinal.{u}} {X_zf : ZFSet.{u}} (e : X ↪ ZFSet.{u})
    (h_emb : ∀ x : X, e x ∈ X_zf) (hX_H : X_zf ∈ H_ Ω) (x : X) :
    (H_ Ω).toSubstructure :=
  ⟨e x, ZFSet.mem_toSubstructure_iff.mpr (emb_mem_hereditarilyLt h_emb hX_H x)⟩

/-- Definitional unfolding of `embToH`. -/
theorem embToH_def {X : Type u} {Ω : Cardinal.{u}} {X_zf : ZFSet.{u}} (e : X ↪ ZFSet.{u})
    (h_emb : ∀ x : X, e x ∈ X_zf) (hX_H : X_zf ∈ H_ Ω) (x : X) :
    embToH e h_emb hX_H x =
      ⟨e x, ZFSet.mem_toSubstructure_iff.mpr (emb_mem_hereditarilyLt h_emb hX_H x)⟩ := by rfl

/-- Coercion of `embToH e h_emb hX_H x` to `ZFSet.{u}` equals `e x`. -/
@[simp]
theorem coe_embToH {X : Type u} {Ω : Cardinal.{u}} {X_zf : ZFSet.{u}} (e : X ↪ ZFSet.{u})
    (h_emb : ∀ x : X, e x ∈ X_zf) (hX_H : X_zf ∈ H_ Ω) (x : X) :
    (embToH e h_emb hX_H x : ZFSet.{u}) = e x := by
  rw [embToH_def]

/-- `embToH e h_emb hX_H` is injective. -/
theorem embToH_injective {X : Type u} {Ω : Cardinal.{u}} {X_zf : ZFSet.{u}} (e : X ↪ ZFSet.{u})
    (h_emb : ∀ x : X, e x ∈ X_zf) (hX_H : X_zf ∈ H_ Ω) :
    Function.Injective (embToH e h_emb hX_H) :=
  fun _ _ h ↦ e.injective (congrArg Subtype.val h)

/-- Lifts `subsetZF X_zf e U` into `(H_ Ω).toSubstructure` when `X_zf ∈ H_ Ω`. -/
def subsetZFToH {X : Type u} {Ω : Cardinal.{u}} {X_zf : ZFSet.{u}} (e : X ↪ ZFSet.{u})
    (hX_H : X_zf ∈ H_ Ω) (U : Set X) : (H_ Ω).toSubstructure :=
  ⟨subsetZF X_zf e U, ZFSet.mem_toSubstructure_iff.mpr (subsetZF_mem_hereditarilyLt e hX_H U)⟩

/-- Definitional unfolding of `subsetZFToH`. -/
theorem subsetZFToH_def {X : Type u} {Ω : Cardinal.{u}} {X_zf : ZFSet.{u}} (e : X ↪ ZFSet.{u})
    (hX_H : X_zf ∈ H_ Ω) (U : Set X) :
    subsetZFToH e hX_H U =
      ⟨subsetZF X_zf e U,
        ZFSet.mem_toSubstructure_iff.mpr (subsetZF_mem_hereditarilyLt e hX_H U)⟩ := by rfl

/-- Coercion of `subsetZFToH e hX_H U` to `ZFSet.{u}` equals `subsetZF X_zf e U`. -/
@[simp]
theorem coe_subsetZFToH {X : Type u} {Ω : Cardinal.{u}} {X_zf : ZFSet.{u}} (e : X ↪ ZFSet.{u})
    (hX_H : X_zf ∈ H_ Ω) (U : Set X) :
    (subsetZFToH e hX_H U : ZFSet.{u}) = subsetZF X_zf e U := by
  rw [subsetZFToH_def]

/-- `subsetZFToH e hX_H` is injective whenever `e` maps `X` into `X_zf`. -/
theorem subsetZFToH_injective {X : Type u} {Ω : Cardinal.{u}} {X_zf : ZFSet.{u}}
    {e : X ↪ ZFSet.{u}} (h_emb : ∀ x : X, e x ∈ X_zf) (hX_H : X_zf ∈ H_ Ω) :
    Function.Injective (subsetZFToH e hX_H) :=
  fun _ _ h ↦ subsetZF_injective h_emb (congrArg Subtype.val h)

/-- Pulls back a countable subset `M` of `(H_ Ω).toSubstructure` along `embToH` to `X`. -/
def traceX {X : Type u} {Ω : Cardinal.{u}} {X_zf : ZFSet.{u}} (e : X ↪ ZFSet.{u})
    (h_emb : ∀ x : X, e x ∈ X_zf) (hX_H : X_zf ∈ H_ Ω)
    (M : Set.CountableSubset (H_ Ω).toSubstructure) : Set.CountableSubset X :=
  Set.CountableSubset.comap (embToH e h_emb hX_H) (embToH_injective e h_emb hX_H) M

/-- Definitional unfolding of `traceX`. -/
theorem traceX_def {X : Type u} {Ω : Cardinal.{u}} {X_zf : ZFSet.{u}} (e : X ↪ ZFSet.{u})
    (h_emb : ∀ x : X, e x ∈ X_zf) (hX_H : X_zf ∈ H_ Ω)
    (M : Set.CountableSubset (H_ Ω).toSubstructure) :
    traceX e h_emb hX_H M =
      Set.CountableSubset.comap (embToH e h_emb hX_H)
        (embToH_injective e h_emb hX_H) M := by rfl

/-- Membership in `traceX e h_emb hX_H M` characterized via `ZFSet.ofCountableSubset`. -/
theorem mem_traceX_iff {X : Type u} {Ω : Cardinal.{u}} {X_zf : ZFSet.{u}}
    {e : X ↪ ZFSet.{u}} {h_emb : ∀ x : X, e x ∈ X_zf} {hX_H : X_zf ∈ H_ Ω}
    {M : Set.CountableSubset (H_ Ω).toSubstructure} {x : X} :
    x ∈ traceX e h_emb hX_H M ↔ e x ∈ ZFSet.ofCountableSubset (H_ Ω) M := by
  rw [traceX_def, Set.CountableSubset.mem_comap_iff, ZFSet.mem_ofCountableSubset_iff]
  exact ⟨fun h ↦ ⟨(embToH e h_emb hX_H x).2, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Membership in `traceX e h_emb hX_H M` characterized directly in `M`. -/
theorem mem_traceX_iff_mem_substructure {X : Type u} {Ω : Cardinal.{u}} {X_zf : ZFSet.{u}}
    {e : X ↪ ZFSet.{u}} {h_emb : ∀ x : X, e x ∈ X_zf} {hX_H : X_zf ∈ H_ Ω}
    {M : Set.CountableSubset (H_ Ω).toSubstructure} {x : X} :
    x ∈ traceX e h_emb hX_H M ↔ embToH e h_emb hX_H x ∈ M := by
  rw [traceX_def, Set.CountableSubset.mem_comap_iff]

/-- `traceX e h_emb hX_H` is monotone with respect to subset inclusion. -/
theorem traceX_mono {X : Type u} {Ω : Cardinal.{u}} {X_zf : ZFSet.{u}} (e : X ↪ ZFSet.{u})
    (h_emb : ∀ x : X, e x ∈ X_zf) (hX_H : X_zf ∈ H_ Ω) :
    Monotone (traceX e h_emb hX_H) :=
  fun _ _ hMN _ hx ↦
    mem_traceX_iff_mem_substructure.mpr (hMN (mem_traceX_iff_mem_substructure.mp hx))

end ZFCEncoding

/-! ### Neighborhood absorption in countable elementary submodels -/

section PointCountableClosure

/-- If `ℬ` is a point-countable family of open subsets of `X` and `M` is a countable elementary
submodel of `H_ Ω` containing `familyZF X_zf e ℬ`, then for every `x` in the closure of
`traceX e h_emb hX_H M`, the ZFC code `subsetZF X_zf e U` of every `U ∈ ℬ` containing `x`
belongs to `ZFSet.ofCountableSubset (H_ Ω) M`. -/
theorem subsetZF_mem_of_mem_closure_traceX {X : Type u} [TopologicalSpace X]
    {Ω : Cardinal.{u}} (hΩ : Cardinal.aleph0 ≤ Ω) {X_zf : ZFSet.{u}} {e : X ↪ ZFSet.{u}}
    (h_emb : ∀ x : X, e x ∈ X_zf) (hX_H : X_zf ∈ H_ Ω) {ℬ : Set (Set X)}
    (hℬ_open : ∀ U ∈ ℬ, IsOpen U) (hℬ_cnt : ∀ x : X, {U ∈ ℬ | x ∈ U}.Countable)
    {M : Set.CountableSubset (H_ Ω).toSubstructure}
    (hM_elem : ZFSet.IsElementarySubmodel (ZFSet.ofCountableSubset (H_ Ω) M) (H_ Ω))
    (hℬ_mem : familyZF X_zf e ℬ ∈ ZFSet.ofCountableSubset (H_ Ω) M)
    {x : X} (hx : x ∈ closure (traceX e h_emb hX_H M : Set X)) :
    ∀ U ∈ ℬ, x ∈ U → subsetZF X_zf e U ∈ ZFSet.ofCountableSubset (H_ Ω) M := by
  intro U hUℬ hxU
  obtain ⟨y, hyU, hy_trace⟩ := mem_closure_iff.mp hx U (hℬ_open U hUℬ) hxU
  have hey_mem : e y ∈ ZFSet.ofCountableSubset (H_ Ω) M := mem_traceX_iff.mp hy_trace
  let famY : ZFSet.{u} := (familyZF X_zf e ℬ).sep fun S ↦ e y ∈ S
  have hfamY_mem : famY ∈ ZFSet.ofCountableSubset (H_ Ω) M :=
    hM_elem.sep_mem_mem hℬ_mem hey_mem
  let φ : ULift.{u + 1, u} ↥{V ∈ ℬ | y ∈ V} → ↥famY := fun v ↦
    ⟨subsetZF X_zf e v.down.1,
      ZFSet.mem_sep.mpr ⟨(subsetZF_mem_familyZF_iff h_emb).mpr v.down.2.1,
        (mem_subsetZF_iff h_emb).mpr v.down.2.2⟩⟩
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨S, hS⟩
    obtain ⟨hS_fam, heyS⟩ := ZFSet.mem_sep.mp hS
    obtain ⟨V, hVℬ, rfl⟩ := mem_familyZF_iff.mp hS_fam
    have hyV : y ∈ V := (mem_subsetZF_iff h_emb).mp heyS
    exact ⟨⟨⟨V, hVℬ, hyV⟩⟩, rfl⟩
  have hcard_le : #(famY : Type (u + 1)) ≤ #(ULift.{u + 1, u} ↥{V ∈ ℬ | y ∈ V}) :=
    Cardinal.mk_le_of_surjective hφ_surj
  rw [ZFSet.cardinalMk_coe_sort, Cardinal.mk_uLift] at hcard_le
  have hcnt_le : #{V ∈ ℬ | y ∈ V} ≤ Cardinal.aleph0.{u} :=
    Cardinal.le_aleph0_iff_set_countable.mpr (hℬ_cnt y)
  have hfamY_card : famY.card ≤ Cardinal.aleph0.{u} := by
    have hlift : Cardinal.lift.{u + 1, u} famY.card ≤ Cardinal.lift.{u + 1, u} Cardinal.aleph0 :=
      hcard_le.trans (Cardinal.lift_le.mpr hcnt_le)
    exact Cardinal.lift_le.mp hlift
  have hfamY_sub : famY ⊆ ZFSet.ofCountableSubset (H_ Ω) M :=
    hM_elem.subset_of_mem_of_card_le_aleph0 hΩ hfamY_mem hfamY_card
  exact hfamY_sub (ZFSet.mem_sep.mpr
    ⟨(subsetZF_mem_familyZF_iff h_emb).mpr hUℬ, (mem_subsetZF_iff h_emb).mpr hyU⟩)

/-- Corollary of `subsetZF_mem_of_mem_closure_traceX` landing in `M` via `subsetZFToH`. -/
theorem subsetZFToH_mem_of_mem_closure_traceX {X : Type u} [TopologicalSpace X]
    {Ω : Cardinal.{u}} (hΩ : Cardinal.aleph0 ≤ Ω) {X_zf : ZFSet.{u}} {e : X ↪ ZFSet.{u}}
    (h_emb : ∀ x : X, e x ∈ X_zf) (hX_H : X_zf ∈ H_ Ω) {ℬ : Set (Set X)}
    (hℬ_open : ∀ U ∈ ℬ, IsOpen U) (hℬ_cnt : ∀ x : X, {U ∈ ℬ | x ∈ U}.Countable)
    {M : Set.CountableSubset (H_ Ω).toSubstructure}
    (hM_elem : ZFSet.IsElementarySubmodel (ZFSet.ofCountableSubset (H_ Ω) M) (H_ Ω))
    (hℬ_mem : familyZF X_zf e ℬ ∈ ZFSet.ofCountableSubset (H_ Ω) M)
    {x : X} (hx : x ∈ closure (traceX e h_emb hX_H M : Set X)) :
    ∀ U ∈ ℬ, x ∈ U → subsetZFToH e hX_H U ∈ M := by
  intro U hUℬ hxU
  have hmem := subsetZF_mem_of_mem_closure_traceX hΩ h_emb hX_H hℬ_open hℬ_cnt
    hM_elem hℬ_mem hx U hUℬ hxU
  exact (ZFSet.mem_ofCountableSubset_iff.mp hmem).2

/-- Existential substructure form of `subsetZF_mem_of_mem_closure_traceX`. -/
theorem exists_mem_of_mem_closure_traceX {X : Type u} [TopologicalSpace X]
    {Ω : Cardinal.{u}} (hΩ : Cardinal.aleph0 ≤ Ω) {X_zf : ZFSet.{u}} {e : X ↪ ZFSet.{u}}
    (h_emb : ∀ x : X, e x ∈ X_zf) (hX_H : X_zf ∈ H_ Ω) {ℬ : Set (Set X)}
    (hℬ_open : ∀ U ∈ ℬ, IsOpen U) (hℬ_cnt : ∀ x : X, {U ∈ ℬ | x ∈ U}.Countable)
    {M : Set.CountableSubset (H_ Ω).toSubstructure}
    (hM_elem : ZFSet.IsElementarySubmodel (ZFSet.ofCountableSubset (H_ Ω) M) (H_ Ω))
    (hℬ_mem : familyZF X_zf e ℬ ∈ ZFSet.ofCountableSubset (H_ Ω) M)
    {x : X} (hx : x ∈ closure (traceX e h_emb hX_H M : Set X)) :
    ∀ U ∈ ℬ, x ∈ U →
      ∃ hU : subsetZF X_zf e U ∈ H_ Ω,
        (⟨subsetZF X_zf e U, hU⟩ : (H_ Ω).toSubstructure) ∈ M := by
  intro U hUℬ hxU
  exact ⟨subsetZF_mem_hereditarilyLt e hX_H U,
    subsetZFToH_mem_of_mem_closure_traceX hΩ h_emb hX_H hℬ_open hℬ_cnt
      hM_elem hℬ_mem hx U hUℬ hxU⟩

end PointCountableClosure

/-! ### The forcing-like poset `(C₁, ≤₁)` of positive sets and fine normal ideals -/

section ConditionsC1

/-- Membership predicate `MemC1 Λ₁ A I` for pairs `(A, I)` in the poset of `I`-positive subsets
of `Λ₁` paired with fine normal ideals on `Set.CountableSubset H`. -/
def MemC1 {H : Type*} (Λ₁ A : Set (Set.CountableSubset H))
    (I : Order.Ideal (Set (Set.CountableSubset H))) : Prop :=
  Set.CountableSubset.IsFineNormalIdeal I ∧ A ⊆ Λ₁ ∧ A ∉ I

/-- Definitional unfolding of `MemC1`. -/
theorem memC1_def {H : Type*} (Λ₁ A : Set (Set.CountableSubset H))
    (I : Order.Ideal (Set (Set.CountableSubset H))) :
    MemC1 Λ₁ A I = (Set.CountableSubset.IsFineNormalIdeal I ∧ A ⊆ Λ₁ ∧ A ∉ I) := by rfl

/-- Characterization of `MemC1`. -/
@[simp, grind =]
theorem memC1_iff {H : Type*} {Λ₁ A : Set (Set.CountableSubset H)}
    {I : Order.Ideal (Set (Set.CountableSubset H))} :
    MemC1 Λ₁ A I ↔ Set.CountableSubset.IsFineNormalIdeal I ∧ A ⊆ Λ₁ ∧ A ∉ I := by exact Iff.rfl

/-- The ideal `I` in a `MemC1 Λ₁ A I` condition is fine and normal. -/
theorem MemC1.isFineNormalIdeal {H : Type*} {Λ₁ A : Set (Set.CountableSubset H)}
    {I : Order.Ideal (Set (Set.CountableSubset H))} (h : MemC1 Λ₁ A I) :
    Set.CountableSubset.IsFineNormalIdeal I := h.1

/-- The set `A` in a `MemC1 Λ₁ A I` condition is a subset of `Λ₁`. -/
theorem MemC1.subset {H : Type*} {Λ₁ A : Set (Set.CountableSubset H)}
    {I : Order.Ideal (Set (Set.CountableSubset H))} (h : MemC1 Λ₁ A I) : A ⊆ Λ₁ := h.2.1

/-- The set `A` in a `MemC1 Λ₁ A I` condition is `I`-positive (`A ∉ I`). -/
theorem MemC1.notMem {H : Type*} {Λ₁ A : Set (Set.CountableSubset H)}
    {I : Order.Ideal (Set (Set.CountableSubset H))} (h : MemC1 Λ₁ A I) : A ∉ I := h.2.2

/-- Every `A` in a `MemC1 Λ₁ A I` condition is stationary. -/
theorem MemC1.isStationary {H : Type*} {Λ₁ A : Set (Set.CountableSubset H)}
    {I : Order.Ideal (Set (Set.CountableSubset H))} (h : MemC1 Λ₁ A I) :
    Set.CountableSubset.IsStationary A :=
  h.isFineNormalIdeal.isStationary_of_notMem h.notMem

/-- Shrinking `A` to an `I`-positive subset `B ⊆ A` preserves `MemC1`. -/
theorem MemC1.mono_subset {H : Type*} {Λ₁ A B : Set (Set.CountableSubset H)}
    {I : Order.Ideal (Set (Set.CountableSubset H))} (h : MemC1 Λ₁ A I)
    (hBA : B ⊆ A) (hB : B ∉ I) : MemC1 Λ₁ B I :=
  ⟨h.isFineNormalIdeal, hBA.trans h.subset, hB⟩

/-- Restricting a `MemC1 Λ₁ A I` condition to an `I`-positive subset `B ⊆ A` yields
`MemC1 Λ₁ B (I.restrict B)`. -/
theorem MemC1.restrict {H : Type*} {Λ₁ A B : Set (Set.CountableSubset H)}
    {I : Order.Ideal (Set (Set.CountableSubset H))} (h : MemC1 Λ₁ A I)
    (hBA : B ⊆ A) (hB : B ∉ I) : MemC1 Λ₁ B (I.restrict B) := by
  refine ⟨h.isFineNormalIdeal.restrict hB, hBA.trans h.subset, fun hmem ↦ ?_⟩
  rw [Order.Ideal.mem_restrict_iff, Set.inter_self] at hmem
  exact hB hmem

/-- Whenever `Λ₁` is stationary, `(Λ₁, nonstationaryIdeal H)` belongs to `MemC1 Λ₁`. -/
theorem memC1_nonstationaryIdeal {H : Type*} {Λ₁ : Set (Set.CountableSubset H)}
    (hΛ₁ : Set.CountableSubset.IsStationary Λ₁) :
    MemC1 Λ₁ Λ₁ (Set.CountableSubset.nonstationaryIdeal H) :=
  ⟨Set.CountableSubset.nonstationaryIdeal_isFineNormalIdeal H, Set.Subset.rfl,
    Set.CountableSubset.notMem_nonstationaryIdeal_iff_isStationary.mpr hΛ₁⟩

/-- Extension preorder `le₁ B J A I` expressing `B ⊆ A` and `I ≤ J`. -/
def le₁ {H : Type*} (B : Set (Set.CountableSubset H))
    (J : Order.Ideal (Set (Set.CountableSubset H))) (A : Set (Set.CountableSubset H))
    (I : Order.Ideal (Set (Set.CountableSubset H))) : Prop :=
  B ⊆ A ∧ I ≤ J

/-- Definitional unfolding of `le₁`. -/
theorem le₁_def {H : Type*} (B : Set (Set.CountableSubset H))
    (J : Order.Ideal (Set (Set.CountableSubset H))) (A : Set (Set.CountableSubset H))
    (I : Order.Ideal (Set (Set.CountableSubset H))) :
    le₁ B J A I = (B ⊆ A ∧ I ≤ J) := by rfl

/-- Characterization of `le₁`. -/
@[simp, grind =]
theorem le₁_iff {H : Type*} {B : Set (Set.CountableSubset H)}
    {J : Order.Ideal (Set (Set.CountableSubset H))} {A : Set (Set.CountableSubset H)}
    {I : Order.Ideal (Set (Set.CountableSubset H))} :
    le₁ B J A I ↔ B ⊆ A ∧ I ≤ J := by exact Iff.rfl

/-- Subset projection of `le₁`. -/
theorem le₁.subset {H : Type*} {B A : Set (Set.CountableSubset H)}
    {J I : Order.Ideal (Set (Set.CountableSubset H))} (h : le₁ B J A I) : B ⊆ A := h.1

/-- Ideal-inclusion projection of `le₁`. -/
theorem le₁.ideal_le {H : Type*} {B A : Set (Set.CountableSubset H)}
    {J I : Order.Ideal (Set (Set.CountableSubset H))} (h : le₁ B J A I) : I ≤ J := h.2

/-- Reflexivity of `le₁`. -/
theorem le₁.refl {H : Type*} (A : Set (Set.CountableSubset H))
    (I : Order.Ideal (Set (Set.CountableSubset H))) : le₁ A I A I :=
  ⟨Set.Subset.rfl, le_rfl⟩

/-- Transitivity of `le₁`. -/
theorem le₁.trans {H : Type*} {C B A : Set (Set.CountableSubset H)}
    {K J I : Order.Ideal (Set (Set.CountableSubset H))}
    (hCB : le₁ C K B J) (hBA : le₁ B J A I) : le₁ C K A I :=
  ⟨hCB.1.trans hBA.1, hBA.2.trans hCB.2⟩

/-- Antisymmetry of `le₁`. -/
theorem le₁.antisymm {H : Type*} {B A : Set (Set.CountableSubset H)}
    {J I : Order.Ideal (Set (Set.CountableSubset H))}
    (hBA : le₁ B J A I) (hAB : le₁ A I B J) : B = A ∧ J = I :=
  ⟨Set.Subset.antisymm hBA.1 hAB.1, le_antisymm hAB.2 hBA.2⟩

/-- Restricting `(A, I)` to `B ⊆ A` satisfies `le₁ B (I.restrict B) A I`. -/
theorem le₁_restrict {H : Type*} {B A : Set (Set.CountableSubset H)}
    (I : Order.Ideal (Set (Set.CountableSubset H))) (hBA : B ⊆ A) :
    le₁ B (I.restrict B) A I :=
  ⟨hBA, I.le_restrict B⟩

end ConditionsC1

/-! ### Standing elementary submodels, basis enumerations, and boundary selector -/

section StandingObjects

/-- Every nonempty countable set `S : Set α` is the range of a sequence `u : ℕ → α`. -/
theorem exists_nat_range_eq_of_countable_nonempty {α : Type*} {S : Set α}
    (hcnt : S.Countable) (hne : S.Nonempty) : ∃ u : ℕ → α, Set.range u = S :=
  let ⟨u, hu⟩ := hcnt.exists_eq_range hne
  ⟨u, hu.symm⟩

/-- Any point-countable topological basis `ℬ` on `X` admits a local enumeration
`U : X → ℕ → Set X` such that `U x` enumerates `{B ∈ ℬ | x ∈ B}` for each `x : X`. -/
theorem exists_enum_of_pointCountableBasis {X : Type*} [TopologicalSpace X]
    {ℬ : Set (Set X)} (hℬ : TopologicalSpace.IsTopologicalBasis ℬ)
    (hℬ_cnt : ∀ x : X, {B ∈ ℬ | x ∈ B}.Countable) :
    ∃ U : X → ℕ → Set X,
      ∀ x : X, (∀ k : ℕ, U x k ∈ ℬ ∧ x ∈ U x k) ∧
        (∀ B ∈ ℬ, x ∈ B → ∃ k : ℕ, U x k = B) := by
  have hex : ∀ x : X, ∃ u : ℕ → Set X, Set.range u = {B ∈ ℬ | x ∈ B} := fun x ↦ by
    obtain ⟨B, hBℬ, hxB, _⟩ := hℬ.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact exists_nat_range_eq_of_countable_nonempty (hℬ_cnt x) ⟨B, hBℬ, hxB⟩
  choose U hU using hex
  refine ⟨U, fun x ↦ ⟨fun k ↦ ?_, fun B hBℬ hxB ↦ ?_⟩⟩
  · have hmem : U x k ∈ {B ∈ ℬ | x ∈ B} := hU x ▸ Set.mem_range_self k
    exact hmem
  · have hmem : B ∈ Set.range (U x) := (hU x).symm ▸ ⟨hBℬ, hxB⟩
    exact hmem

/-- Constructs the standing regular stage `H_ Ω`, embedded point-countable basis `(ℬ, U)`,
stationary family `Λ₁` of countable elementary submodels of `H_ Ω` containing `X_zf` and
`familyZF X_zf e ℬ`, and boundary selector `F` choosing `F M ∈ closure (traceX M) \ traceX M`
for every `M ∈ Λ₁`. -/
theorem exists_stationary_submodel_choice (X : Type u) [TopologicalSpace X] [T1Space X]
    (hnl : ¬ IsLeftSeparated X) (hpcb : HasPointCountableBasis X) :
    ∃ (Ω : Cardinal.{u}) (X_zf ℬ_zf : ZFSet.{u}) (e : X ↪ ZFSet.{u}) (ℬ : Set (Set X))
      (U : X → ℕ → Set X) (Λ₁ : Set (Set.CountableSubset (H_ Ω).toSubstructure))
      (F : Set.CountableSubset (H_ Ω).toSubstructure → X),
      ∃ (hX_H : X_zf ∈ H_ Ω) (h_emb : ∀ x : X, e x ∈ X_zf),
        Cardinal.aleph0 < Ω ∧ Ω.IsRegular ∧
        TopologicalSpace.IsTopologicalBasis ℬ ∧
        (∀ x : X, {B ∈ ℬ | x ∈ B}.Countable) ∧
        ZFSet.powerset X_zf ∈ H_ Ω ∧
        ℬ_zf = familyZF X_zf e ℬ ∧
        ℬ_zf ∈ H_ Ω ∧
        (∀ x : X, (∀ k : ℕ, U x k ∈ ℬ ∧ x ∈ U x k) ∧
          (∀ B ∈ ℬ, x ∈ B → ∃ k : ℕ, U x k = B)) ∧
        Set.CountableSubset.IsStationary Λ₁ ∧
        (∀ M ∈ Λ₁,
          ZFSet.IsElementarySubmodel (ZFSet.ofCountableSubset (H_ Ω) M) (H_ Ω) ∧
          X_zf ∈ ZFSet.ofCountableSubset (H_ Ω) M ∧
          ℬ_zf ∈ ZFSet.ofCountableSubset (H_ Ω) M ∧
          (closure (traceX e h_emb hX_H M : Set X) \
            (traceX e h_emb hX_H M : Set X)).Nonempty) ∧
        (∀ M ∈ Λ₁,
          F M ∈ closure (traceX e h_emb hX_H M : Set X) \
            (traceX e h_emb hX_H M : Set X)) := by
  classical
  obtain ⟨ℬ, hℬ_basis, hℬ_cnt⟩ := hasPointCountableBasis_iff.mp hpcb
  obtain ⟨U, hU⟩ := exists_enum_of_pointCountableBasis hℬ_basis hℬ_cnt
  obtain ⟨Ω, X_zf, e, hΩ_aleph0, hΩ_reg, hX_H, hpow_H, h_emb, _⟩ :=
    ZFSet.exists_regular_hereditarilyLt_embedding X
  let ℬ_zf : ZFSet.{u} := familyZF X_zf e ℬ
  have hℬ_H : ℬ_zf ∈ H_ Ω := familyZF_mem_hereditarilyLt e hpow_H ℬ
  let Λ₀ : Set (Set.CountableSubset X) :=
    {N : Set.CountableSubset X | (closure (N : Set X) \ (N : Set X)).Nonempty}
  have hΛ₀ : Set.CountableSubset.IsStationary Λ₀ :=
    (not_isLeftSeparated_iff_isStationary_closure_sdiff X hpcb).mp hnl
  have hΛ_pre : Set.CountableSubset.IsStationary (traceX e h_emb hX_H ⁻¹' Λ₀) :=
    (Set.CountableSubset.isStationary_preimage_comap_iff
      (embToH_injective e h_emb hX_H)).mpr hΛ₀
  let seed : Set ZFSet.{u} := {X_zf, ℬ_zf}
  have hseed_sub : seed ⊆ H_ Ω := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz'
    · exact hX_H
    · exact (Set.mem_singleton_iff.mp hz') ▸ hℬ_H
  have hseed_cnt : seed.Countable := (Set.countable_singleton _).insert _
  let Λ₁ : Set (Set.CountableSubset (H_ Ω).toSubstructure) :=
    traceX e h_emb hX_H ⁻¹' Λ₀ ∩
      {M : Set.CountableSubset (H_ Ω).toSubstructure |
        ZFSet.IsElementarySubmodel (ZFSet.ofCountableSubset (H_ Ω) M) (H_ Ω) ∧
          ∀ z ∈ seed, z ∈ ZFSet.ofCountableSubset (H_ Ω) M}
  have hΛ₁ : Set.CountableSubset.IsStationary Λ₁ :=
    ZFSet.isStationary_inter_isElementarySubmodel_hereditarilyLt
      hΩ_aleph0.le hseed_sub hseed_cnt hΛ_pre
  obtain ⟨M₀, hM₀_trace, _⟩ := hΛ₁.nonempty
  obtain ⟨x₀, _⟩ := hM₀_trace
  let F : Set.CountableSubset (H_ Ω).toSubstructure → X := fun M ↦
    if hM : (closure (traceX e h_emb hX_H M : Set X) \ (traceX e h_emb hX_H M : Set X)).Nonempty
    then hM.some
    else x₀
  refine ⟨Ω, X_zf, ℬ_zf, e, ℬ, U, Λ₁, F, hX_H, h_emb, hΩ_aleph0, hΩ_reg,
    hℬ_basis, hℬ_cnt, hpow_H, rfl, hℬ_H, hU, hΛ₁, ?_, ?_⟩
  · intro M ⟨hM_trace, hM_elem, hM_seed⟩
    refine ⟨hM_elem,
      hM_seed X_zf (Set.mem_insert X_zf _),
      hM_seed ℬ_zf (Set.mem_insert_of_mem X_zf rfl),
      hM_trace⟩
  · intro M ⟨hM_trace, _⟩
    have hM_ne :
        (closure (traceX e h_emb hX_H M : Set X) \
          (traceX e h_emb hX_H M : Set X)).Nonempty := hM_trace
    dsimp only [F]
    split_ifs
    exact hM_ne.some_mem

end StandingObjects

/-! ### Pressing-down neighborhood stabilization and nullity of `F`-fibers -/

section PressingDownAndFibers

/-- Pressing-down stabilization: for any `(A, I)` satisfying `MemC1 Λ₁ A I` and any `k : ℕ`,
there exist a subset `B ⊆ A` with `MemC1 Λ₁ B I` (hence `le₁ B I A I`) and a basic open set
`V ∈ ℬ` such that `U (F M) k = V` for all `M ∈ B`. -/
theorem exists_subset_const_nbhd_of_memC1 {X : Type u} [TopologicalSpace X]
    {Ω : Cardinal.{u}} (hΩ : Cardinal.aleph0 ≤ Ω) {X_zf : ZFSet.{u}} {e : X ↪ ZFSet.{u}}
    (h_emb : ∀ x : X, e x ∈ X_zf) (hX_H : X_zf ∈ H_ Ω) {ℬ : Set (Set X)}
    (hℬ_open : ∀ V ∈ ℬ, IsOpen V) (hℬ_cnt : ∀ x : X, {V ∈ ℬ | x ∈ V}.Countable)
    {U : X → ℕ → Set X} (hU : ∀ x : X, ∀ k : ℕ, U x k ∈ ℬ ∧ x ∈ U x k)
    {Λ₁ A : Set (Set.CountableSubset (H_ Ω).toSubstructure)}
    {I : Order.Ideal (Set (Set.CountableSubset (H_ Ω).toSubstructure))}
    (hA : MemC1 Λ₁ A I) {F : Set.CountableSubset (H_ Ω).toSubstructure → X}
    (h_elem : ∀ M ∈ Λ₁, ZFSet.IsElementarySubmodel (ZFSet.ofCountableSubset (H_ Ω) M) (H_ Ω))
    (hℬ_mem : ∀ M ∈ Λ₁, familyZF X_zf e ℬ ∈ ZFSet.ofCountableSubset (H_ Ω) M)
    (h_F_cl : ∀ M ∈ Λ₁, F M ∈ closure (traceX e h_emb hX_H M : Set X)) (k : ℕ) :
    ∃ B : Set (Set.CountableSubset (H_ Ω).toSubstructure), ∃ V ∈ ℬ,
      MemC1 Λ₁ B I ∧ le₁ B I A I ∧ ∀ M ∈ B, U (F M) k = V := by
  let φ : Set.CountableSubset (H_ Ω).toSubstructure → (H_ Ω).toSubstructure :=
    fun M ↦ subsetZFToH e hX_H (U (F M) k)
  have hφ_reg : Set.CountableSubset.IsChoiceRegressiveOn φ A := fun M hMA ↦ by
    have hMΛ₁ : M ∈ Λ₁ := hA.subset hMA
    exact subsetZFToH_mem_of_mem_closure_traceX hΩ h_emb hX_H hℬ_open hℬ_cnt
      (h_elem M hMΛ₁) (hℬ_mem M hMΛ₁) (h_F_cl M hMΛ₁) (U (F M) k)
      (hU (F M) k).1 (hU (F M) k).2
  obtain ⟨z₀, hB_notMem⟩ :=
    hA.isFineNormalIdeal.isNormalIdeal.exists_notMem_fiber_of_isChoiceRegressiveOn
      hA.notMem hφ_reg
  let B : Set (Set.CountableSubset (H_ Ω).toSubstructure) := {M ∈ A | φ M = z₀}
  have hB_ne : B.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦
    hB_notMem (by change B ∈ I; rw [hemp]; exact I.bot_mem)
  obtain ⟨M₀, _, hφM₀⟩ := hB_ne
  let V : Set X := U (F M₀) k
  have hVℬ : V ∈ ℬ := (hU (F M₀) k).1
  have hBA : B ⊆ A := fun _ hM ↦ hM.1
  refine ⟨B, V, hVℬ, hA.mono_subset hBA hB_notMem, ⟨hBA, le_rfl⟩, fun M ⟨_, hφM⟩ ↦ ?_⟩
  have hsub_eq : subsetZFToH e hX_H (U (F M) k) = subsetZFToH e hX_H V :=
    hφM.trans hφM₀.symm
  exact subsetZFToH_injective h_emb hX_H hsub_eq

/-- Every fiber `{M ∈ A | F M = x}` belongs to `I` whenever `I` is a fine ideal, `A ⊆ Λ₁`, and
`F M ∉ traceX e h_emb hX_H M` on `Λ₁`. -/
theorem fiber_eq_mem_ideal_of_isFineIdeal {X : Type u} {Ω : Cardinal.{u}} {X_zf : ZFSet.{u}}
    {e : X ↪ ZFSet.{u}} (h_emb : ∀ x : X, e x ∈ X_zf) (hX_H : X_zf ∈ H_ Ω)
    {Λ₁ A : Set (Set.CountableSubset (H_ Ω).toSubstructure)}
    {I : Order.Ideal (Set (Set.CountableSubset (H_ Ω).toSubstructure))}
    (hI : Set.CountableSubset.IsFineIdeal I) (hAΛ₁ : A ⊆ Λ₁)
    {F : Set.CountableSubset (H_ Ω).toSubstructure → X}
    (h_F_notMem : ∀ M ∈ Λ₁, F M ∉ traceX e h_emb hX_H M) (x : X) :
    {M ∈ A | F M = x} ∈ I := by
  by_contra hB
  have hnot_mem : {M : Set.CountableSubset (H_ Ω).toSubstructure |
      embToH e h_emb hX_H x ∉ M} ∈ I :=
    hI.notMem_setOf_mem_ideal (embToH e h_emb hX_H x)
  have hsub : {M ∈ A | F M = x} ⊆
      {M : Set.CountableSubset (H_ Ω).toSubstructure | embToH e h_emb hX_H x ∉ M} := by
    intro M ⟨hMA, hFMx⟩ hxM
    exact h_F_notMem M (hAΛ₁ hMA) (hFMx ▸ mem_traceX_iff_mem_substructure.mpr hxM)
  exact hB (I.lower hsub hnot_mem)

/-- Every fiber `{M ∈ A | F M = x}` belongs to `I` for any `(A, I)` satisfying `MemC1 Λ₁ A I`. -/
theorem fiber_eq_mem_ideal_of_memC1 {X : Type u} {Ω : Cardinal.{u}} {X_zf : ZFSet.{u}}
    {e : X ↪ ZFSet.{u}} (h_emb : ∀ x : X, e x ∈ X_zf) (hX_H : X_zf ∈ H_ Ω)
    {Λ₁ A : Set (Set.CountableSubset (H_ Ω).toSubstructure)}
    {I : Order.Ideal (Set (Set.CountableSubset (H_ Ω).toSubstructure))}
    (hA : MemC1 Λ₁ A I) {F : Set.CountableSubset (H_ Ω).toSubstructure → X}
    (h_F_notMem : ∀ M ∈ Λ₁, F M ∉ traceX e h_emb hX_H M) (x : X) :
    {M ∈ A | F M = x} ∈ I :=
  fiber_eq_mem_ideal_of_isFineIdeal h_emb hX_H hA.isFineNormalIdeal.isFineIdeal hA.subset
    h_F_notMem x

end PressingDownAndFibers

end Papers.arxiv_2405_18431
