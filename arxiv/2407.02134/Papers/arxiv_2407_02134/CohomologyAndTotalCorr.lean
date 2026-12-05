module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Lang, Clélia de Mulatier, Rick Quax,
   Patrick Forré, "Abstract Markov Random Fields", arXiv:2407.02134 (v1),
   https://arxiv.org/abs/2407.02134v1, DOI: https://doi.org/10.46298/compositionality-8-1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2407_02134.FIndepAndDual
public import Papers.arxiv_2407_02134.HuTheorem
public import Papers.arxiv_2407_02134.RandomVariables
public import Papers.arxiv_2407_02134.Separoids

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Cohomological Classification and $CR$-Total Correlation

Formalization of Appendix A (`sec:classification_CR`) and Appendix B
(`sec:total_correlation_charac`) of Leon Lang, Clélia de Mulatier, Rick Quax, and
Patrick Forré, *Abstract Markov Random Fields* (`arXiv:2407.02134v1`,
DOI `10.46298/compositionality-8-1`), proved under standard Lean axioms.

## Main declarations

- `IsTopElem`, `isTopElem_def`, `isTopElem_iff`, `IsTopElem.idempotent`, `IsTopElem.unique`,
  `IsTopElem.mul_left`, `IsTopElem.mul_right`, `isTopElem_iff_forall_rvLE`.
- `IsChainRule.nsmul`, `IsChainRule.zsmul`, `IsChainRule.smul`, `ChainRuleFun`,
  `ChainRuleFun.coe_mk`, `ChainRuleFun.coe_zero`, `ChainRuleFun.coe_add`,
  `ChainRuleFun.coe_neg`, `ChainRuleFun.coe_sub`, `ChainRuleFun.coe_smul`.
- `annihilatedSubgroup`, `annihilatedSubgroup_def`, `mem_annihilatedSubgroup_iff`,
  `annihilatedSubgroup_coe_smul`.
- `IsMonoidModuleHom`, `isMonoidModuleHom_def`, `isMonoidModuleHom_iff`.
- `chainRulePhi`, `chainRulePhi_apply`, `chainRulePhi_isMonoidModuleHom`, `chainRulePsi`,
  `chainRulePsi_apply`, `chainRulePsi_isMonoidModuleHom`, `chainRulePsi_injective`,
  `chainRuleEquivAnnihilated`, `chainRulePhi_psi`, `chainRulePsi_phi`,
  `chainRulePhi_bijective`, `chainRulePsi_bijective`.
- `hochschildCoboundary0`, `hochschildCoboundary0_apply`, `hochschildCoboundary1`,
  `hochschildCoboundary1_apply`, `hochschildCoboundary1_hochschildCoboundary0`,
  `hochschildCoboundary1_comp_zero`, `mem_ker_hochschildCoboundary1_iff_isChainRule`,
  `range_hochschildCoboundary0_eq_ker`, `hochschildCoboundary0_injOn_annihilatedSubgroup`.
- `finsetTotalCorrelation_eq_sum`, `card_sub_one_smul_finsetIterCR_eq_sum`.
- `IsTorsionFreeGroup`, `isTorsionFreeGroup_def`, `isTorsionFreeGroup_iff`,
  `isTorsionFreeGroup_iff_eq_zero_or_eq_zero`, `isTorsionFreeGroup_iff_isAddTorsionFree`,
  `nsmul_one_zmod_eq_zero`, `not_isTorsionFreeGroup_zmod`.
- `tfae_isFCondMutIndep_totalCorrelation`, `isFCondMutIndep_iff_smul_totalCorrelation`,
  `isFCondMutIndep_iff_forall_finsetTotalCorrelation`,
  `tfae_isFCondMutIndep_totalCorrelation_of_isTorsionFreeGroup`.
- `torsionExFun`, `torsionExFun_def`, `isChainRule_torsionEx`, `isIdempotentElem_zmod2`,
  `totalCorrelation_torsionEx`, `iterCR_torsionEx_zero_zero`, `not_isFCondMutIndep_torsionEx`,
  `isTopElem_zero_zmod2`, `annihilatedSubgroup_zero_zmod2`, `torsionExFun_eq_chainRulePsi`,
  `torsionCounterexample`.

## Source correspondence

From `markov_random_fields.tex` (`arXiv:2407.02134v1`):
- `def:top_element` (L2827–2836): `IsTopElem`, `IsTopElem.idempotent`, `IsTopElem.unique`,
  `isTopElem_iff_forall_rvLE`.
- Appendix A notations (L2838–2864): `ChainRuleFun`, `annihilatedSubgroup`.
- `def:module_homomorphism` (L2866–2879): `IsMonoidModuleHom`.
- `pro:description_cocycles` (L2884–2939): `chainRulePhi`, `chainRulePsi`,
  `chainRuleEquivAnnihilated`, `chainRulePhi_isMonoidModuleHom`,
  `chainRulePsi_isMonoidModuleHom`.
- `rem:cohomological_interpretation` (L2941–2969): `hochschildCoboundary0`,
  `hochschildCoboundary1`, `hochschildCoboundary1_comp_zero`,
  `mem_ker_hochschildCoboundary1_iff_isChainRule`, `range_hochschildCoboundary0_eq_ker`,
  `hochschildCoboundary0_injOn_annihilatedSubgroup`.
- `pro:recursive_formula_total_correlation` (L2979–3014): `finsetTotalCorrelation_eq_sum`,
  `card_sub_one_smul_finsetIterCR_eq_sum`.
- `def:torsion_free` & Example (L3016–3030): `IsTorsionFreeGroup`,
  `isTorsionFreeGroup_iff_isAddTorsionFree`, `not_isTorsionFreeGroup_zmod`.
- `thm:inf_charac_mutual_independence` (L3033–3083): `tfae_isFCondMutIndep_totalCorrelation`,
  `isFCondMutIndep_iff_smul_totalCorrelation`, `isFCondMutIndep_iff_forall_finsetTotalCorrelation`.
- `exa:torsion_example` (L3090–3136): `torsionExFun`, `isChainRule_torsionEx`,
  `totalCorrelation_torsionEx`, `not_isFCondMutIndep_torsionEx`, `isTopElem_zero_zmod2`,
  `annihilatedSubgroup_zero_zmod2`, `torsionExFun_eq_chainRulePsi`, `torsionCounterexample`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_02134

open scoped BigOperators

section AppendixA

section TopElement

variable {M : Type*} [CommMonoid M]

/-- An element `t : M` is a top element of a commutative monoid `M` if `X * t = t` for all
`X : M` (`def:top_element`). -/
def IsTopElem (t : M) : Prop :=
  ∀ X : M, X * t = t

/-- Definitional equality for `IsTopElem`. -/
lemma isTopElem_def (t : M) : IsTopElem t = ∀ X : M, X * t = t := rfl

/-- Characterization of `IsTopElem`. -/
@[simp, grind =] lemma isTopElem_iff {t : M} : IsTopElem t ↔ ∀ X : M, X * t = t := Iff.rfl

/-- Every top element is idempotent. -/
theorem IsTopElem.idempotent {t : M} (ht : IsTopElem t) : IsIdempotentElem t :=
  ht t

/-- Top elements in a commutative monoid are unique. -/
theorem IsTopElem.unique {t₁ t₂ : M} (h₁ : IsTopElem t₁) (h₂ : IsTopElem t₂) : t₁ = t₂ :=
  (h₁ t₂).symm.trans ((mul_comm t₂ t₁).trans (h₂ t₁))

/-- Left absorption `X * t = t` for a top element `t`. -/
lemma IsTopElem.mul_left {t : M} (ht : IsTopElem t) (X : M) : X * t = t :=
  ht X

/-- Right absorption `t * X = t` for a top element `t`. -/
lemma IsTopElem.mul_right {t : M} (ht : IsTopElem t) (X : M) : t * X = t :=
  (mul_comm t X).trans (ht X)

/-- In `RVClass Ω`, `t` is a top element iff `rvLE x t` holds for all `x : RVClass Ω`
(`def:top_element`). -/
theorem isTopElem_iff_forall_rvLE {Ω : Type*} (t : RVClass Ω) :
    IsTopElem t ↔ ∀ x : RVClass Ω, rvLE x t := by
  simp only [isTopElem_iff, rvLE_def]

end TopElement

section ChainRuleGroup

/-- Natural scalar multiplication preserves `IsChainRule`. -/
theorem IsChainRule.nsmul {M G : Type*} [CommMonoid M] [AddCommGroup G] [DistribMulAction M G]
    {F : M → G} (hF : IsChainRule F) (k : ℕ) :
    IsChainRule (fun X ↦ k • F X) := by
  induction k with
  | zero =>
    intro X Y
    simp only [zero_smul, smul_zero, add_zero]
  | succ k ih =>
    intro X Y
    dsimp only
    rw [succ_nsmul, ih.apply X Y, hF.apply X Y, succ_nsmul, succ_nsmul, smul_add]
    abel

/-- Integer scalar multiplication preserves `IsChainRule`. -/
theorem IsChainRule.zsmul {M G : Type*} [CommMonoid M] [AddCommGroup G] [DistribMulAction M G]
    {F : M → G} (hF : IsChainRule F) (k : ℤ) :
    IsChainRule (fun X ↦ k • F X) := by
  cases k with
  | ofNat n =>
    intro X Y
    simp only [Int.ofNat_eq_natCast, natCast_zsmul]
    exact (hF.nsmul n).apply X Y
  | negSucc n =>
    intro X Y
    simp only [negSucc_zsmul, smul_neg, (hF.nsmul (n + 1)).apply X Y, neg_add]

/-- The monoid action `(X • F) Y = X • F Y` preserves `IsChainRule`. -/
theorem IsChainRule.smul {M G : Type*} [CommMonoid M] [AddCommGroup G] [DistribMulAction M G]
    {F : M → G} (hF : IsChainRule F) (X : M) :
    IsChainRule (fun Y ↦ X • F Y) := by
  rw [isChainRule_iff]
  intro Y Z
  rw [hF.apply Y Z, smul_add, ← mul_smul, mul_comm X Y, mul_smul]

/-- The abelian group `CR(M, G)` of functions `M → G` satisfying the chain rule `IsChainRule`. -/
@[ext] structure ChainRuleFun (M G : Type*) [CommMonoid M] [AddCommGroup G]
    [DistribMulAction M G] where
  /-- Underlying function `M → G`. -/
  toFun : M → G
  /-- Chain-rule proof for `toFun`. -/
  isChainRule : IsChainRule toFun

variable {M G : Type*} [CommMonoid M] [AddCommGroup G] [DistribMulAction M G]

instance : FunLike (ChainRuleFun M G) M G where
  coe := ChainRuleFun.toFun
  coe_injective _ _ h := ChainRuleFun.ext h

@[simp] lemma ChainRuleFun.coe_mk (f : M → G) (hf : IsChainRule f) :
    ⇑(ChainRuleFun.mk f hf) = f := rfl

instance : AddCommGroup (ChainRuleFun M G) where
  add F₁ F₂ := ⟨F₁ + F₂, F₁.isChainRule.add F₂.isChainRule⟩
  add_assoc F₁ F₂ F₃ := ChainRuleFun.ext <| funext fun X ↦ add_assoc (F₁ X) (F₂ X) (F₃ X)
  zero := ⟨0, isChainRule_zero⟩
  zero_add F := ChainRuleFun.ext <| funext fun X ↦ zero_add (F X)
  add_zero F := ChainRuleFun.ext <| funext fun X ↦ add_zero (F X)
  nsmul k F := ⟨fun X ↦ k • F X, F.isChainRule.nsmul k⟩
  nsmul_zero F := ChainRuleFun.ext <| funext fun X ↦ zero_smul ℕ (F X)
  nsmul_succ k F := ChainRuleFun.ext <| funext fun X ↦ succ_nsmul (F X) k
  neg F := ⟨-F, F.isChainRule.neg⟩
  sub F₁ F₂ := ⟨F₁ - F₂, F₁.isChainRule.sub F₂.isChainRule⟩
  sub_eq_add_neg F₁ F₂ := ChainRuleFun.ext <| funext fun X ↦ sub_eq_add_neg (F₁ X) (F₂ X)
  zsmul k F := ⟨fun X ↦ k • F X, F.isChainRule.zsmul k⟩
  zsmul_zero' F := ChainRuleFun.ext <| funext fun X ↦ zero_smul ℤ (F X)
  zsmul_succ' k F := ChainRuleFun.ext <| funext fun X ↦ by
    change ((k.succ : ℤ) • F X) = (k : ℤ) • F X + F X
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' k F := ChainRuleFun.ext <| funext fun X ↦ by
    change Int.negSucc k • F X = -((k.succ : ℤ) • F X)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel F := ChainRuleFun.ext <| funext fun X ↦ neg_add_cancel (F X)
  add_comm F₁ F₂ := ChainRuleFun.ext <| funext fun X ↦ add_comm (F₁ X) (F₂ X)

@[simp] lemma ChainRuleFun.coe_zero : ⇑(0 : ChainRuleFun M G) = 0 := rfl

@[simp] lemma ChainRuleFun.coe_add (F₁ F₂ : ChainRuleFun M G) :
    ⇑(F₁ + F₂) = F₁ + F₂ := rfl

@[simp] lemma ChainRuleFun.coe_neg (F : ChainRuleFun M G) : ⇑(-F) = -F := rfl

@[simp] lemma ChainRuleFun.coe_sub (F₁ F₂ : ChainRuleFun M G) :
    ⇑(F₁ - F₂) = F₁ - F₂ := rfl

instance : DistribMulAction M (ChainRuleFun M G) where
  smul X F := ⟨fun Y ↦ X • F Y, F.isChainRule.smul X⟩
  one_smul F := ChainRuleFun.ext <| funext fun Y ↦ one_smul M (F Y)
  mul_smul X₁ X₂ F := ChainRuleFun.ext <| funext fun Y ↦ mul_smul X₁ X₂ (F Y)
  smul_zero X := ChainRuleFun.ext <| funext fun _ ↦ smul_zero X
  smul_add X F₁ F₂ := ChainRuleFun.ext <| funext fun Y ↦ smul_add X (F₁ Y) (F₂ Y)

@[simp] lemma ChainRuleFun.coe_smul (X : M) (F : ChainRuleFun M G) (Y : M) :
    (X • F) Y = X • F Y := rfl

end ChainRuleGroup

section AnnihilatedSubgroupAndModuleHom

/-- Subgroup `G^t = { g ∈ G | t • g = 0 }` of elements annihilated by `t : M`. -/
def annihilatedSubgroup (M G : Type*) [CommMonoid M] [AddCommGroup G] [DistribMulAction M G]
    (t : M) : AddSubgroup G where
  carrier := { g : G | t • g = 0 }
  zero_mem' := smul_zero t
  add_mem' {a b} ha hb := by
    change t • (a + b) = 0
    rw [smul_add, ha, hb, add_zero]
  neg_mem' {a} ha := by
    change t • (-a) = 0
    rw [smul_neg, ha, neg_zero]

/-- Definitional equality for `annihilatedSubgroup`. -/
lemma annihilatedSubgroup_def (M G : Type*) [CommMonoid M] [AddCommGroup G] [DistribMulAction M G]
    (t : M) : (annihilatedSubgroup M G t : Set G) = { g : G | t • g = 0 } := rfl

/-- Membership characterization for `annihilatedSubgroup`. -/
@[simp, grind =] lemma mem_annihilatedSubgroup_iff {M G : Type*} [CommMonoid M] [AddCommGroup G]
    [DistribMulAction M G] {t : M} {g : G} :
    g ∈ annihilatedSubgroup M G t ↔ t • g = 0 := Iff.rfl

instance instSMulAnnihilatedSubgroup (M G : Type*) [CommMonoid M] [AddCommGroup G]
    [DistribMulAction M G] (t : M) : SMul M (annihilatedSubgroup M G t) where
  smul X g := ⟨X • (g : G), by
    rw [mem_annihilatedSubgroup_iff, ← mul_smul, mul_comm, mul_smul,
      mem_annihilatedSubgroup_iff.mp g.2, smul_zero]⟩

instance instDistribMulActionAnnihilatedSubgroup (M G : Type*) [CommMonoid M] [AddCommGroup G]
    [DistribMulAction M G] (t : M) : DistribMulAction M (annihilatedSubgroup M G t) :=
  Subtype.coe_injective.distribMulAction (annihilatedSubgroup M G t).subtype fun _ _ ↦ rfl

@[simp] lemma annihilatedSubgroup_coe_smul {M G : Type*} [CommMonoid M] [AddCommGroup G]
    [DistribMulAction M G] {t : M} (X : M) (g : annihilatedSubgroup M G t) :
    ((X • g : annihilatedSubgroup M G t) : G) = X • (g : G) := rfl

/-- An additive group homomorphism `φ : G →+ H` is an `M`-module homomorphism if it commutes
with the `M`-action (`def:module_homomorphism`). -/
def IsMonoidModuleHom (M G H : Type*) [CommMonoid M] [AddCommGroup G] [AddCommGroup H]
    [DistribMulAction M G] [DistribMulAction M H] (φ : G →+ H) : Prop :=
  ∀ (X : M) (g : G), φ (X • g) = X • φ g

/-- Definitional equality for `IsMonoidModuleHom`. -/
lemma isMonoidModuleHom_def (M G H : Type*) [CommMonoid M] [AddCommGroup G] [AddCommGroup H]
    [DistribMulAction M G] [DistribMulAction M H] (φ : G →+ H) :
    IsMonoidModuleHom M G H φ = ∀ (X : M) (g : G), φ (X • g) = X • φ g := rfl

/-- Characterization of `IsMonoidModuleHom`. -/
@[simp, grind =] lemma isMonoidModuleHom_iff {M G H : Type*} [CommMonoid M] [AddCommGroup G]
    [AddCommGroup H] [DistribMulAction M G] [DistribMulAction M H] {φ : G →+ H} :
    IsMonoidModuleHom M G H φ ↔ ∀ (X : M) (g : G), φ (X • g) = X • φ g := Iff.rfl

end AnnihilatedSubgroupAndModuleHom

section DescriptionCocycles

variable {M G : Type*} [CommMonoid M] [AddCommGroup G] [DistribMulAction M G]

/-- Evaluation map `Φ(F) = F t` sending `ChainRuleFun M G` into `annihilatedSubgroup M G t`
when `t` is a top element (`pro:description_cocycles`). -/
def chainRulePhi (t : M) (ht : IsTopElem t) :
    ChainRuleFun M G →+ annihilatedSubgroup M G t where
  toFun F := ⟨F t, F.isChainRule.smul_eq_zero_of_mul_eq ht.idempotent.eq⟩
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

@[simp] lemma chainRulePhi_apply (t : M) (ht : IsTopElem t) (F : ChainRuleFun M G) :
    (chainRulePhi t ht F : G) = F t := rfl

/-- `chainRulePhi` is an `M`-module homomorphism. -/
theorem chainRulePhi_isMonoidModuleHom (t : M) (ht : IsTopElem t) :
    IsMonoidModuleHom M (ChainRuleFun M G) (annihilatedSubgroup M G t) (chainRulePhi t ht) :=
  fun _ _ ↦ Subtype.ext rfl

/-- Coboundary map `Ψ(g)(X) = g - X • g` sending `annihilatedSubgroup M G t` into
`ChainRuleFun M G` (`pro:description_cocycles`). -/
def chainRulePsi (t : M) : annihilatedSubgroup M G t →+ ChainRuleFun M G where
  toFun g :=
    { toFun := fun X ↦ (g : G) - X • (g : G)
      isChainRule := fun X Y ↦ by
        dsimp only
        rw [mul_smul, smul_sub]
        abel }
  map_zero' := DFunLike.ext _ _ fun X ↦ by
    change (0 : G) - X • (0 : G) = 0
    simp only [smul_zero, sub_zero]
  map_add' g₁ g₂ := DFunLike.ext _ _ fun X ↦ by
    change ((g₁ : G) + (g₂ : G)) - X • ((g₁ : G) + (g₂ : G)) =
      ((g₁ : G) - X • (g₁ : G)) + ((g₂ : G) - X • (g₂ : G))
    rw [smul_add]
    abel

@[simp] lemma chainRulePsi_apply (t : M) (g : annihilatedSubgroup M G t) (X : M) :
    chainRulePsi t g X = (g : G) - X • (g : G) := rfl

/-- `chainRulePsi` is an `M`-module homomorphism. -/
theorem chainRulePsi_isMonoidModuleHom (t : M) :
    IsMonoidModuleHom M (annihilatedSubgroup M G t) (ChainRuleFun M G) (chainRulePsi t) := by
  intro X g
  refine DFunLike.ext _ _ fun Y ↦ ?_
  rw [ChainRuleFun.coe_smul, chainRulePsi_apply, chainRulePsi_apply,
    annihilatedSubgroup_coe_smul, ← mul_smul, mul_comm Y X, mul_smul, smul_sub]

/-- `chainRulePsi t` is injective for every `t : M`. -/
theorem chainRulePsi_injective (t : M) :
    Function.Injective (chainRulePsi t : _ → ChainRuleFun M G) := by
  intro g₁ g₂ h
  have ht := congrArg (fun F : ChainRuleFun M G ↦ F t) h
  rw [chainRulePsi_apply, chainRulePsi_apply, mem_annihilatedSubgroup_iff.mp g₁.2,
    mem_annihilatedSubgroup_iff.mp g₂.2, sub_zero, sub_zero] at ht
  exact Subtype.ext ht

/-- Additive equivalence `ChainRuleFun M G ≃+ annihilatedSubgroup M G t` when `t` is a top
element (`pro:description_cocycles`). -/
def chainRuleEquivAnnihilated (t : M) (ht : IsTopElem t) :
    ChainRuleFun M G ≃+ annihilatedSubgroup M G t where
  toFun := chainRulePhi t ht
  invFun := chainRulePsi t
  left_inv F := by
    refine DFunLike.ext _ _ fun X ↦ ?_
    have h := F.isChainRule X t
    rw [ht X] at h
    exact (eq_sub_of_add_eq h.symm).symm
  right_inv g := by
    refine Subtype.ext ?_
    rw [chainRulePhi_apply, chainRulePsi_apply, mem_annihilatedSubgroup_iff.mp g.2, sub_zero]
  map_add' := (chainRulePhi t ht).map_add

@[simp] lemma chainRuleEquivAnnihilated_apply (t : M) (ht : IsTopElem t)
    (F : ChainRuleFun M G) :
    chainRuleEquivAnnihilated t ht F = chainRulePhi t ht F := rfl

@[simp] lemma chainRuleEquivAnnihilated_symm_apply (t : M) (ht : IsTopElem t)
    (g : annihilatedSubgroup M G t) :
    (chainRuleEquivAnnihilated t ht).symm g = chainRulePsi t g := rfl

/-- Left inverse identity `chainRulePhi t ht (chainRulePsi t g) = g`. -/
theorem chainRulePhi_psi (t : M) (ht : IsTopElem t) (g : annihilatedSubgroup M G t) :
    chainRulePhi t ht (chainRulePsi t g) = g :=
  (chainRuleEquivAnnihilated t ht).right_inv g

/-- Right inverse identity `chainRulePsi t (chainRulePhi t ht F) = F`. -/
theorem chainRulePsi_phi (t : M) (ht : IsTopElem t) (F : ChainRuleFun M G) :
    chainRulePsi t (chainRulePhi t ht F) = F :=
  (chainRuleEquivAnnihilated t ht).left_inv F

/-- `chainRulePhi t ht` is bijective when `IsTopElem t`. -/
theorem chainRulePhi_bijective (t : M) (ht : IsTopElem t) :
    Function.Bijective (chainRulePhi t ht : ChainRuleFun M G → annihilatedSubgroup M G t) :=
  (chainRuleEquivAnnihilated t ht).bijective

/-- `chainRulePsi t` is bijective when `IsTopElem t`. -/
theorem chainRulePsi_bijective (t : M) (ht : IsTopElem t) :
    Function.Bijective (chainRulePsi t : annihilatedSubgroup M G t → ChainRuleFun M G) :=
  (chainRuleEquivAnnihilated t ht).symm.bijective

end DescriptionCocycles

section HochschildCohomology

variable (M G : Type*) [CommMonoid M] [AddCommGroup G] [DistribMulAction M G]

/-- Degree-0 Hochschild coboundary map `Ψ₀(g)(X) = g - X • g`
(`rem:cohomological_interpretation`). -/
def hochschildCoboundary0 : G →+ (M → G) where
  toFun g X := g - X • g
  map_zero' := by ext X; simp only [Pi.zero_apply, smul_zero, sub_zero]
  map_add' g₁ g₂ := by ext X; simp only [Pi.add_apply, smul_add]; abel

@[simp] lemma hochschildCoboundary0_apply (g : G) (X : M) :
    hochschildCoboundary0 M G g X = g - X • g := rfl

/-- Degree-1 Hochschild coboundary map `δ₁(F)(X, Y) = X • F Y - F (X * Y) + F X`
(`rem:cohomological_interpretation`). -/
def hochschildCoboundary1 : (M → G) →+ (M → M → G) where
  toFun F X Y := X • F Y - F (X * Y) + F X
  map_zero' := by ext X Y; simp only [Pi.zero_apply, smul_zero, sub_zero, add_zero]
  map_add' F₁ F₂ := by ext X Y; simp only [Pi.add_apply, smul_add]; abel

@[simp] lemma hochschildCoboundary1_apply (F : M → G) (X Y : M) :
    hochschildCoboundary1 M G F X Y = X • F Y - F (X * Y) + F X := rfl

variable {M G}

/-- Cochain complex condition `δ₁ (Ψ₀ g) = 0`. -/
theorem hochschildCoboundary1_hochschildCoboundary0 (g : G) :
    hochschildCoboundary1 M G (hochschildCoboundary0 M G g) = 0 := by
  ext X Y
  simp only [hochschildCoboundary1_apply, hochschildCoboundary0_apply, Pi.zero_apply,
    smul_sub, mul_smul]
  abel

/-- Cochain complex composition condition `δ₁ ∘ Ψ₀ = 0` (`rem:cohomological_interpretation`). -/
theorem hochschildCoboundary1_comp_zero :
    (hochschildCoboundary1 M G).comp (hochschildCoboundary0 M G) = 0 :=
  AddMonoidHom.ext hochschildCoboundary1_hochschildCoboundary0

/-- `F ∈ ker δ₁` iff `IsChainRule F` (`rem:cohomological_interpretation`). -/
theorem mem_ker_hochschildCoboundary1_iff_isChainRule {F : M → G} :
    F ∈ AddMonoidHom.ker (hochschildCoboundary1 M G) ↔ IsChainRule F := by
  rw [AddMonoidHom.mem_ker, funext_iff]
  simp_rw [funext_iff, hochschildCoboundary1_apply, Pi.zero_apply, isChainRule_iff]
  refine forall₂_congr fun X Y ↦ ?_
  have h : X • F Y - F (X * Y) + F X = F X + X • F Y - F (X * Y) := by abel
  rw [h, sub_eq_zero, eq_comm]

/-- Vanishing of the first Hochschild cohomology group `Im Ψ₀ = Ker δ₁` when `M` has a top
element (`rem:cohomological_interpretation`). -/
theorem range_hochschildCoboundary0_eq_ker {t : M} (ht : IsTopElem t) :
    AddMonoidHom.range (hochschildCoboundary0 M G) =
      AddMonoidHom.ker (hochschildCoboundary1 M G) := by
  ext F
  rw [AddMonoidHom.mem_range, mem_ker_hochschildCoboundary1_iff_isChainRule]
  constructor
  · rintro ⟨g, rfl⟩
    intro X Y
    rw [hochschildCoboundary0_apply, hochschildCoboundary0_apply, hochschildCoboundary0_apply,
      mul_smul, smul_sub]
    abel
  · intro hF
    refine ⟨F t, funext fun X ↦ ?_⟩
    have h := hF.apply X t
    rw [ht X] at h
    exact (eq_sub_of_add_eq h.symm).symm

/-- `hochschildCoboundary0` is injective when restricted to `annihilatedSubgroup M G t`. -/
theorem hochschildCoboundary0_injOn_annihilatedSubgroup (t : M) :
    Set.InjOn (hochschildCoboundary0 M G) (annihilatedSubgroup M G t : Set G) := by
  intro g₁ hg₁ g₂ hg₂ heq
  have ht := congrFun heq t
  rw [hochschildCoboundary0_apply, hochschildCoboundary0_apply,
    mem_annihilatedSubgroup_iff.mp hg₁, mem_annihilatedSubgroup_iff.mp hg₂, sub_zero, sub_zero]
    at ht
  exact ht

end HochschildCohomology

end AppendixA

section AppendixB

section RecursiveTotalCorrelation

variable {n : ℕ} {M G : Type*} [CommMonoid M] [AddCommGroup G] [DistribMulAction M G]

private lemma iterCR_congr_eq {F : M → G} {q₁ q₂ : ℕ} (hq : q₁ = q₂)
    (Y₁ : Fin (q₁ + 1) → M) (Y₂ : Fin (q₂ + 1) → M)
    (hY : ∀ j : Fin (q₁ + 1), Y₁ j = Y₂ ⟨j.val, by omega⟩) :
    iterCR F Y₁ = iterCR F Y₂ := by
  subst hq
  congr 1
  funext j
  exact hY j

private lemma finsetIterCR_map_orderEmb {k : ℕ} (F : M → G) (X : Fin n → M)
    (emb : Fin k ↪o Fin n) (K : Finset (Fin k)) (hK : K.Nonempty) :
    finsetIterCR F (fun j ↦ X (emb j)) K hK =
      finsetIterCR F X (K.map emb.toEmbedding) (Finset.map_nonempty.mpr hK) := by
  let L := K.map emb.toEmbedding
  have hL : L.Nonempty := Finset.map_nonempty.mpr hK
  have hcard : L.card = K.card := Finset.card_map emb.toEmbedding
  have hk_eq : K.card = (K.card - 1) + 1 := (Nat.sub_add_cancel hK.card_pos).symm
  have hL_eq : L.card = (K.card - 1) + 1 := hcard.trans hk_eq
  let f : Fin ((K.card - 1) + 1) → Fin n := fun r ↦ emb (K.orderEmbOfFin hk_eq r)
  have hf_mem : ∀ r, f r ∈ L := fun r ↦
    Finset.mem_map.mpr ⟨K.orderEmbOfFin hk_eq r, K.orderEmbOfFin_mem hk_eq r, rfl⟩
  have hf_mono : StrictMono f := emb.strictMono.comp (K.orderEmbOfFin hk_eq).strictMono
  have hf_eq : f = L.orderEmbOfFin hL_eq := Finset.orderEmbOfFin_unique hL_eq hf_mem hf_mono
  rw [finsetIterCR_def, finsetIterCR_def]
  refine iterCR_congr_eq (by rw [hcard]) _ _ fun r ↦ ?_
  have hr₁ : (K.orderIsoOfFin hk_eq r).1 = K.orderEmbOfFin hk_eq r := rfl
  have hr₂ : emb (K.orderEmbOfFin hk_eq r) = f r := rfl
  have hr₃ : L.orderEmbOfFin hL_eq r =
      L.orderEmbOfFin (Nat.sub_add_cancel hL.card_pos).symm ⟨r.val, by rw [hcard]; exact r.isLt⟩ :=
    Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
  have hr₄ : (L.orderIsoOfFin (Nat.sub_add_cancel hL.card_pos).symm
      ⟨r.val, by rw [hcard]; exact r.isLt⟩).1 =
      L.orderEmbOfFin (Nat.sub_add_cancel hL.card_pos).symm
        ⟨r.val, by rw [hcard]; exact r.isLt⟩ := rfl
  rw [hr₁, hr₂, hf_eq, hr₃, ← hr₄]

private lemma huMeasure_disk_eq {k : ℕ} {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X' : Fin k → M) (j : Fin k) :
    huMeasure F X' (disk j) = F (X' j) := by
  have h := huMeasure_eq_iterCR hF hidem X' ∅ (fun _ : Fin 1 ↦ {j})
  have hinter : (⋂ _ : Fin 1, unionDisk ({j} : Finset (Fin k))) \
      unionDisk (∅ : Finset (Fin k)) = disk j := by
    rw [unionDisk_empty, Set.sdiff_empty, Set.iInter_const, unionDisk_singleton]
  have hprod : (fun _ : Fin 1 ↦ finsetProd X' ({j} : Finset (Fin k))) = fun _ ↦ X' j := by
    funext _; exact finsetProd_singleton X' j
  rw [hinter, hprod, finsetProd_empty, one_smul, iterCR_zero] at h
  exact h

private lemma huMeasure_univ_eq {k : ℕ} {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X' : Fin k → M) :
    huMeasure F X' Set.univ = F (finsetProd X' Finset.univ) := by
  have h := huMeasure_eq_iterCR hF hidem X' ∅ (fun _ : Fin 1 ↦ Finset.univ)
  have hinter : (⋂ _ : Fin 1, unionDisk (Finset.univ : Finset (Fin k))) \
      unionDisk (∅ : Finset (Fin k)) = Set.univ := by
    rw [unionDisk_empty, Set.sdiff_empty, Set.iInter_const, unionDisk_univ]
  rw [hinter, finsetProd_empty, one_smul, iterCR_zero] at h
  exact h

/-- Recursive expansion of subset-indexed `CR`-total correlation in terms of higher-order
`CR`-interactions (`pro:recursive_formula_total_correlation`, part 1). Holds for every
`I : Finset (Fin n)`, including `I = ∅` where both sides vanish. -/
theorem finsetTotalCorrelation_eq_sum {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (I : Finset (Fin n)) :
    finsetTotalCorrelation F X I =
      ∑ L ∈ I.powerset.filter Finset.Nonempty,
        ((L.card : ℤ) - 1) •
          (finsetProd X (I \ L) •
            if hL : L.Nonempty then finsetIterCR F X L hL else 0) := by
  classical
  let k : ℕ := I.card
  let emb : Fin k ↪o Fin n := I.orderEmbOfFin rfl
  let X' : Fin k → M := fun j ↦ X (emb j)
  have htc : finsetTotalCorrelation F X I = totalCorrelation F X' := by
    simpa only [X', emb, Finset.coe_orderIsoOfFin_apply] using
      (totalCorrelation_comp_orderIsoOfFin F X I rfl).symm
  have hsum_j : (∑ j : Fin k, F (X' j)) =
      ∑ p : Atom k, (p.supp.card : ℤ) • huMeasure F X' {p} := by
    have hstep : (∑ j : Fin k, F (X' j)) =
        ∑ j : Fin k, ∑ p : Atom k, if j ∈ p.supp then huMeasure F X' {p} else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← huMeasure_disk_eq hF hidem X' j, huMeasure_eq_sum_atoms]
      have hfin : (Set.toFinite (disk j)).toFinset =
          Finset.univ.filter (fun p : Atom k ↦ j ∈ p.supp) := by
        ext p
        simp only [Set.Finite.mem_toFinset, mem_disk_iff, Finset.mem_filter, Finset.mem_univ,
          true_and]
      rw [hfin, Finset.sum_filter]
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      ← natCast_zsmul]
  have huniv : F (finsetProd X' Finset.univ) = ∑ p : Atom k, huMeasure F X' {p} := by
    rw [← huMeasure_univ_eq hF hidem X', huMeasure_eq_sum_atoms]
    have hfin : (Set.toFinite (Set.univ : Set (Atom k))).toFinset = Finset.univ := by
      ext p; simp only [Set.Finite.mem_toFinset, Set.mem_univ, Finset.mem_univ]
    rw [hfin]
  have htc_atoms : totalCorrelation F X' =
      ∑ p : Atom k, ((p.supp.card : ℤ) - 1) • huMeasure F X' {p} := by
    rw [totalCorrelation_def, hsum_j, huniv, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [sub_zsmul, one_zsmul, sub_eq_add_neg]
  rw [htc, htc_atoms]
  refine Finset.sum_bij (fun p _ ↦ p.supp.map emb.toEmbedding) ?_ ?_ ?_ ?_
  · intro p _
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.map_nonempty.mpr p.nonempty⟩
    rw [← Finset.map_orderEmbOfFin_univ I rfl]
    exact Finset.map_subset_map.mpr (Finset.subset_univ p.supp)
  · intro p₁ _ p₂ _ hp
    exact Atom.ext (Finset.map_injective emb.toEmbedding hp)
  · intro L hL
    obtain ⟨hLI, hLne⟩ := Finset.mem_filter.mp hL
    have hLI' := Finset.mem_powerset.mp hLI
    let K : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ emb j ∈ L
    have hKne : K.Nonempty := by
      obtain ⟨i, hiL⟩ := hLne
      have hi_range : i ∈ Set.range emb := by
        simpa only [emb, Finset.range_orderEmbOfFin] using Finset.mem_coe.mpr (hLI' hiL)
      obtain ⟨j, hj⟩ := hi_range
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj ▸ hiL⟩⟩
    refine ⟨⟨K, hKne⟩, Finset.mem_univ _, ?_⟩
    ext i
    simp only [K, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨j, hjL, hji⟩ ↦ hji ▸ hjL, fun hiL ↦ ?_⟩
    have hi_range : i ∈ Set.range emb := by
      simpa only [emb, Finset.range_orderEmbOfFin] using Finset.mem_coe.mpr (hLI' hiL)
    obtain ⟨j, hj⟩ := hi_range
    exact ⟨j, hj ▸ hiL, hj⟩
  · intro p _
    have hLne : (p.supp.map emb.toEmbedding).Nonempty := Finset.map_nonempty.mpr p.nonempty
    have hcard : (p.supp.map emb.toEmbedding).card = p.supp.card := Finset.card_map _
    have hsdiff_eq :
        I \ p.supp.map emb.toEmbedding = (Finset.univ \ p.supp).map emb.toEmbedding := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨hiI, hiP⟩
        have hi_range : i ∈ Set.range emb := by
          simpa only [emb, Finset.range_orderEmbOfFin] using Finset.mem_coe.mpr hiI
        obtain ⟨j, rfl⟩ := hi_range
        exact ⟨j, fun hj ↦ hiP ⟨j, hj, rfl⟩, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        refine ⟨?_, fun ⟨j', hj', hjj'⟩ ↦ hj (emb.injective hjj' ▸ hj')⟩
        exact Finset.mem_coe.mp (Finset.range_orderEmbOfFin I rfl ▸ ⟨j, rfl⟩)
    have hprod : finsetProd X' (Finset.univ \ p.supp) =
        finsetProd X (I \ p.supp.map emb.toEmbedding) := by
      rw [hsdiff_eq, finsetProd_def, finsetProd_def, Finset.prod_map]
      rfl
    have hiter : finsetIterCR F X' p.supp p.nonempty =
        if hL : (p.supp.map emb.toEmbedding).Nonempty then
          finsetIterCR F X (p.supp.map emb.toEmbedding) hL
        else 0 := by
      rw [dite_eq_left hLne]
      exact finsetIterCR_map_orderEmb F X emb p.supp p.nonempty
    rw [huMeasure_singleton_atom hF hidem X' p, hcard, hprod, hiter]

private lemma smul_nsmul_comm (m : M) (k : ℕ) (g : G) :
    m • (k • g) = k • (m • g) := by
  induction k with
  | zero => simp only [zero_smul, smul_zero]
  | succ k ih => simp only [succ_nsmul, smul_add, ih]

private lemma smul_zsmul_comm (m : M) (c : ℤ) (g : G) :
    m • (c • g) = c • (m • g) := by
  cases c with
  | ofNat n => simp only [Int.ofNat_eq_natCast, natCast_zsmul, smul_nsmul_comm]
  | negSucc n => simp only [negSucc_zsmul, smul_neg, smul_nsmul_comm]

private lemma neg_one_pow_sub_eq_mul {a b : ℕ} (hab : a ≤ b) :
    (-1 : ℤ) ^ (b - a) = (-1 : ℤ) ^ b * (-1 : ℤ) ^ a := by
  have hsq : (-1 : ℤ) ^ a * (-1 : ℤ) ^ a = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℤ) ^ (b - a)
      = (-1 : ℤ) ^ (b - a) * ((-1 : ℤ) ^ a * (-1 : ℤ) ^ a) := by rw [hsq, mul_one]
    _ = ((-1 : ℤ) ^ (b - a) * (-1 : ℤ) ^ a) * (-1 : ℤ) ^ a := by ring
    _ = (-1 : ℤ) ^ ((b - a) + a) * (-1 : ℤ) ^ a := by rw [pow_add]
    _ = (-1 : ℤ) ^ b * (-1 : ℤ) ^ a := by rw [Nat.sub_add_cancel hab]

/-- Möbius inversion formula expressing `(|I| - 1) • finsetIterCR F X I hI` as an alternating
sum of conditional `finsetTotalCorrelation` terms (`pro:recursive_formula_total_correlation`,
part 2). -/
theorem card_sub_one_smul_finsetIterCR_eq_sum {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (I : Finset (Fin n)) (hI : I.Nonempty) :
    ((I.card : ℤ) - 1) • finsetIterCR F X I hI =
      ∑ L ∈ I.powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ (I.card - L.card) • (finsetProd X (I \ L) • finsetTotalCorrelation F X L) := by
  let P := I.powerset.filter Finset.Nonempty
  let term : Finset (Fin n) → G := fun K ↦
    ((K.card : ℤ) - 1) • (finsetProd X (I \ K) •
      if hK : K.Nonempty then finsetIterCR F X K hK else 0)
  have hexp : ∀ L ∈ P,
      (-1 : ℤ) ^ (I.card - L.card) • (finsetProd X (I \ L) • finsetTotalCorrelation F X L) =
        ∑ K ∈ P, if K ⊆ L then (-1 : ℤ) ^ (I.card - L.card) • term K else 0 := by
    intro L hL
    have hLI : L ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hL).1
    rw [finsetTotalCorrelation_eq_sum hF hidem X L, Finset.smul_sum, Finset.smul_sum]
    have hfilter : L.powerset.filter Finset.Nonempty = P.filter (· ⊆ L) := by
      ext K
      simp only [P, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun ⟨hKL, hKne⟩ ↦ ⟨⟨hKL.trans hLI, hKne⟩, hKL⟩,
        fun ⟨⟨_, hKne⟩, hKL⟩ ↦ ⟨hKL, hKne⟩⟩
    rw [hfilter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    by_cases hKL : K ⊆ L
    · simp only [hKL, ↓reduceIte, term]
      rw [smul_zsmul_comm (finsetProd X (I \ L)), ← mul_smul (finsetProd X (I \ L)),
        ← finsetProd_union hidem]
      have hunion : (I \ L) ∪ (L \ K) = I \ K := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        refine ⟨fun h ↦ h.elim (fun ⟨hxI, hxL⟩ ↦ ⟨hxI, fun hxK ↦ hxL (hKL hxK)⟩)
            (fun ⟨hxL, hxK⟩ ↦ ⟨hLI hxL, hxK⟩),
          fun ⟨hxI, hxK⟩ ↦ ?_⟩
        by_cases hxL : x ∈ L
        · exact Or.inr ⟨hxL, hxK⟩
        · exact Or.inl ⟨hxI, hxL⟩
      rw [hunion]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hKL,
        ite_eq_right_iff.mpr fun h ↦ absurd h hKL]
  have hswap : (∑ L ∈ P, (-1 : ℤ) ^ (I.card - L.card) •
      (finsetProd X (I \ L) • finsetTotalCorrelation F X L)) =
      ∑ K ∈ P, (∑ L ∈ I.powerset.filter (K ⊆ ·), (-1 : ℤ) ^ (I.card - L.card)) • term K := by
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hKne : K.Nonempty := (Finset.mem_filter.mp hK).2
    have hP_filter : P.filter (K ⊆ ·) = I.powerset.filter (K ⊆ ·) := by
      ext L
      simp only [P, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun ⟨⟨hLI, _⟩, hKL⟩ ↦ ⟨hLI, hKL⟩,
        fun ⟨hLI, hKL⟩ ↦ ⟨⟨hLI, hKne.mono hKL⟩, hKL⟩⟩
    rw [← Finset.sum_filter, hP_filter]
    clear hP_filter hKne
    induction (I.powerset.filter (K ⊆ ·)) using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, zero_zsmul]
    | @insert L s hLs ih => simp only [Finset.sum_insert hLs, ih, add_zsmul]
  have hcoeff : ∀ K ∈ P,
      (∑ L ∈ I.powerset.filter (K ⊆ ·), (-1 : ℤ) ^ (I.card - L.card)) =
        if I = K then 1 else 0 := fun K hK ↦ by
    have hKI : K ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
    have hcongr : (∑ L ∈ I.powerset.filter (K ⊆ ·), (-1 : ℤ) ^ (I.card - L.card)) =
        (-1 : ℤ) ^ I.card * ∑ L ∈ I.powerset.filter (K ⊆ ·), (-1 : ℤ) ^ L.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun L hL ↦ ?_
      rw [neg_one_pow_sub_eq_mul (Finset.card_le_card (Finset.mem_powerset.mp
        (Finset.mem_filter.mp hL).1)), mul_comm]
    rw [hcongr, sum_neg_one_pow_card_Icc hKI]
    by_cases hIK : I = K
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hIK h,
        ite_eq_left_iff.mpr fun h ↦ absurd hIK h, ← hIK, ← pow_add, ← two_mul, pow_mul]
      norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hIK,
        ite_eq_right_iff.mpr fun h ↦ absurd h hIK, mul_zero]
  rw [hswap]
  have hcollapse : (∑ K ∈ P,
      (∑ L ∈ I.powerset.filter (K ⊆ ·), (-1 : ℤ) ^ (I.card - L.card)) • term K) =
      ∑ K ∈ P, if K = I then term I else 0 := by
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    rw [hcoeff K hK]
    by_cases hKI : K = I
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hKI.symm h,
        ite_eq_left_iff.mpr fun h ↦ absurd hKI h, one_zsmul, hKI]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hKI,
        ite_eq_right_iff.mpr fun h ↦ absurd h hKI, zero_zsmul]
  have hIP : I ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hI⟩
  rw [hcollapse, Finset.sum_ite_eq' P I fun _ ↦ term I,
    ite_eq_left_iff.mpr fun h ↦ absurd hIP h]
  simp only [term, Finset.sdiff_self, finsetProd_empty, one_smul, dite_eq_left hI]

end RecursiveTotalCorrelation

section TorsionFreeAndCharacterization

/-- An abelian group `G` is torsion-free if `0` is its only element of finite order
(`def:torsion_free`). -/
def IsTorsionFreeGroup (G : Type*) [AddCommGroup G] : Prop :=
  ∀ (k : ℕ) (g : G), 0 < k → k • g = 0 → g = 0

/-- Definitional equality for `IsTorsionFreeGroup`. -/
lemma isTorsionFreeGroup_def (G : Type*) [AddCommGroup G] :
    IsTorsionFreeGroup G = ∀ (k : ℕ) (g : G), 0 < k → k • g = 0 → g = 0 := rfl

/-- Characterization of `IsTorsionFreeGroup`. -/
@[simp, grind =] lemma isTorsionFreeGroup_iff {G : Type*} [AddCommGroup G] :
    IsTorsionFreeGroup G ↔ ∀ (k : ℕ) (g : G), 0 < k → k • g = 0 → g = 0 := Iff.rfl

/-- Alternative characterization of `IsTorsionFreeGroup`: `k • g = 0 → k = 0 ∨ g = 0`. -/
theorem isTorsionFreeGroup_iff_eq_zero_or_eq_zero {G : Type*} [AddCommGroup G] :
    IsTorsionFreeGroup G ↔ ∀ (k : ℕ) (g : G), k • g = 0 → k = 0 ∨ g = 0 := by
  refine ⟨fun h k g hk ↦ ?_, fun h k g hk_pos hk ↦ ?_⟩
  · rcases eq_or_ne k 0 with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr (h k g (Nat.pos_of_ne_zero hne) hk)
  · exact (h k g hk).resolve_left hk_pos.ne'

/-- Equivalence between `IsTorsionFreeGroup G` and Mathlib's `IsAddTorsionFree G`. -/
theorem isTorsionFreeGroup_iff_isAddTorsionFree (G : Type*) [AddCommGroup G] :
    IsTorsionFreeGroup G ↔ IsAddTorsionFree G := by
  constructor
  · intro h
    refine ⟨fun n hn a b _ hab ↦ ?_⟩
    have hsub : n • (a - b) = 0 := by rw [nsmul_sub, hab, sub_self]
    exact sub_eq_zero.mp (h n (a - b) (Nat.pos_of_ne_zero hn) hsub)
  · intro h k g hk hkg
    exact (nsmul_eq_zero_iff.mp hkg).resolve_right hk.ne'

/-- In `ZMod k`, `k • 1 = 0`. -/
lemma nsmul_one_zmod_eq_zero (k : ℕ) : k • (1 : ZMod k) = 0 := by
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]

/-- For `2 ≤ k`, `ZMod k` is not torsion-free (`(k : ℕ) • (1 : ZMod k) = 0` with `1 ≠ 0`). -/
theorem not_isTorsionFreeGroup_zmod {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsTorsionFreeGroup (ZMod k) := by
  intro h
  have : NeZero k := ⟨by omega⟩
  have h1 : (1 : ZMod k) = 0 := h k 1 (by omega) (nsmul_one_zmod_eq_zero k)
  have hcard : 1 < Fintype.card (ZMod k) := by rw [ZMod.card]; omega
  have : Nontrivial (ZMod k) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  exact one_ne_zero h1

private lemma smul_totalCorrelation_eq_zero_of_isFCondMutIndep
    {M G : Type*} [CommMonoid M] [AddCommGroup G] [DistribMulAction M G]
    {F : M → G} (hF : IsChainRule F) (hidem : ∀ m : M, IsIdempotentElem m) :
    ∀ {n : ℕ} (X : Fin n → M) (Y : M),
      IsFCondMutIndep F X Y → Y • totalCorrelation F X = 0
  | 0, X, Y, _ => by
    rw [totalCorrelation_zero_n hF X, smul_zero]
  | m + 1, X, Y, h => by
    have hsucc := (isCondMutIndep_succ_iff (isSeparoid_fIndep hF hidem) X Y).mp
      (isFCondMutIndep_iff.mp h)
    have hinit : IsFCondMutIndep F (Fin.init X) Y := isFCondMutIndep_iff.mpr hsucc.1
    have hlast : fIndep F (X (Fin.last m)) (finsetProd (Fin.init X) Finset.univ) Y := hsucc.2
    have hih := smul_totalCorrelation_eq_zero_of_isFCondMutIndep hF hidem
      (Fin.init X) Y hinit
    rw [totalCorrelation_def, smul_sub, sub_eq_zero] at hih
    have hpair := (fIndep_iff_smul_mul hF (X (Fin.last m))
      (finsetProd (Fin.init X) Finset.univ) Y).mp hlast
    have hprod : finsetProd X Finset.univ =
        X (Fin.last m) * finsetProd (Fin.init X) Finset.univ := by
      simp only [finsetProd_def, Fin.prod_univ_castSucc, Fin.init_def, mul_comm]
    rw [totalCorrelation_def, smul_sub, sub_eq_zero, Fin.sum_univ_castSucc, smul_add,
      Finset.smul_sum]
    have hsum_init : (∑ i : Fin m, Y • F (X i.castSucc)) =
        Y • ∑ i : Fin m, F (Fin.init X i) := (Finset.smul_sum).symm
    rw [hsum_init, hih, hprod, hpair, add_comm]

private lemma smul_finsetTotalCorrelation_of_smul_totalCorrelation
    {n : ℕ} {M G : Type*} [CommMonoid M] [AddCommGroup G] [DistribMulAction M G]
    {F : M → G} (hF : IsChainRule F) (hidem : ∀ m : M, IsIdempotentElem m)
    (X : Fin n → M) (Y : M) (hTC : Y • totalCorrelation F X = 0)
    (I : Finset (Fin n)) :
    (Y * finsetProd X (Finset.univ \ I)) • finsetTotalCorrelation F X I = 0 := by
  let Z := finsetProd X (Finset.univ \ I)
  have hZ : (Y * Z) • totalCorrelation F X = 0 := by
    rw [mul_comm Y Z, mul_smul, hTC, smul_zero]
  have hsplit : (∑ i : Fin n, Z • F (X i)) = ∑ i ∈ I, Z • F (X i) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ I), add_comm, add_eq_left]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hmul : Z * X i = Z := by
      dsimp only [Z]
      rw [← Finset.insert_erase hi, finsetProd_insert X (Finset.notMem_erase i _),
        mul_right_comm, (hidem (X i)).eq]
    exact hF.smul_eq_zero_of_mul_eq hmul
  have hprod : Z • F (finsetProd X Finset.univ) = Z • F (finsetProd X I) := by
    rw [finsetProd_univ_eq_mul_sdiff X I]
    change Z • F (Z * finsetProd X I) = Z • F (finsetProd X I)
    rw [hF.apply Z (finsetProd X I), smul_add, hF.smul_self_eq_zero hidem Z, zero_add,
      ← mul_smul, (hidem Z).eq]
  rw [totalCorrelation_def, mul_smul, smul_sub, Finset.smul_sum, hsplit, hprod,
    ← Finset.smul_sum, ← smul_sub, ← mul_smul] at hZ
  exact hZ

/-- Three-way characterization of conditional mutual `F`-independence via `CR`-total
correlation in a torsion-free abelian group (`thm:inf_charac_mutual_independence`). -/
theorem tfae_isFCondMutIndep_totalCorrelation {n : ℕ} {M G : Type*} [CommMonoid M]
    [AddCommGroup G] [DistribMulAction M G] [IsAddTorsionFree G] {F : M → G}
    (hF : IsChainRule F) (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (Y : M) :
    List.TFAE [
      IsFCondMutIndep F X Y,
      Y • totalCorrelation F X = 0,
      ∀ I : Finset (Fin n), I.Nonempty →
        (Y * finsetProd X (Finset.univ \ I)) • finsetTotalCorrelation F X I = 0
    ] := by
  tfae_have 1 → 2 := fun h ↦ smul_totalCorrelation_eq_zero_of_isFCondMutIndep hF hidem X Y h
  tfae_have 2 → 3 := fun hTC I _ ↦
    smul_finsetTotalCorrelation_of_smul_totalCorrelation hF hidem X Y hTC I
  tfae_have 3 → 1 := by
    intro h3
    rw [isFCondMutIndep_iff_finsetIterCR hF hidem X Y]
    intro I hI2
    have hI : I.Nonempty := Finset.card_pos.mp (by omega)
    let g := (Y * finsetProd X (Finset.univ \ I)) • finsetIterCR F X I hI
    have hzero : ((I.card : ℤ) - 1) • g = 0 := by
      dsimp only [g]
      rw [← smul_zsmul_comm, card_sub_one_smul_finsetIterCR_eq_sum hF hidem X I hI,
        Finset.smul_sum]
      refine Finset.sum_eq_zero fun L hL ↦ ?_
      obtain ⟨hLI, hLne⟩ := Finset.mem_filter.mp hL
      have hLI' : L ⊆ I := Finset.mem_powerset.mp hLI
      rw [smul_zsmul_comm, ← mul_smul, mul_assoc, ← finsetProd_union hidem]
      have hunion : (Finset.univ \ I) ∪ (I \ L) = Finset.univ \ L := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
        refine ⟨fun h ↦ h.elim (fun hxI hxL ↦ hxI (hLI' hxL)) (fun ⟨_, hxL⟩ ↦ hxL),
          fun hxL ↦ by by_cases hxI : x ∈ I <;> [exact Or.inr ⟨hxI, hxL⟩; exact Or.inl hxI]⟩
      rw [hunion, h3 L hLne, zsmul_zero]
    exact (IsAddTorsionFree.zsmul_eq_zero_iff_right (by omega : ((I.card : ℤ) - 1) ≠ 0)).mp hzero
  tfae_finish

/-- Equivalence between `IsFCondMutIndep F X Y` and `Y • totalCorrelation F X = 0` when `G` is
torsion-free. -/
theorem isFCondMutIndep_iff_smul_totalCorrelation {n : ℕ} {M G : Type*} [CommMonoid M]
    [AddCommGroup G] [DistribMulAction M G] [IsAddTorsionFree G] {F : M → G}
    (hF : IsChainRule F) (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (Y : M) :
    IsFCondMutIndep F X Y ↔ Y • totalCorrelation F X = 0 :=
  (tfae_isFCondMutIndep_totalCorrelation hF hidem X Y).out 1 2

/-- Equivalence between `IsFCondMutIndep F X Y` and vanishing of all nonempty conditional
`finsetTotalCorrelation` terms when `G` is torsion-free. -/
theorem isFCondMutIndep_iff_forall_finsetTotalCorrelation {n : ℕ} {M G : Type*} [CommMonoid M]
    [AddCommGroup G] [DistribMulAction M G] [IsAddTorsionFree G] {F : M → G}
    (hF : IsChainRule F) (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M) (Y : M) :
    IsFCondMutIndep F X Y ↔
      ∀ I : Finset (Fin n), I.Nonempty →
        (Y * finsetProd X (Finset.univ \ I)) • finsetTotalCorrelation F X I = 0 :=
  (tfae_isFCondMutIndep_totalCorrelation hF hidem X Y).out 1 3

/-- Version of `tfae_isFCondMutIndep_totalCorrelation` taking `IsTorsionFreeGroup G` explicitly. -/
theorem tfae_isFCondMutIndep_totalCorrelation_of_isTorsionFreeGroup {n : ℕ} {M G : Type*}
    [CommMonoid M] [AddCommGroup G] [DistribMulAction M G] (htf : IsTorsionFreeGroup G)
    {F : M → G} (hF : IsChainRule F) (hidem : ∀ m : M, IsIdempotentElem m)
    (X : Fin n → M) (Y : M) :
    List.TFAE [
      IsFCondMutIndep F X Y,
      Y • totalCorrelation F X = 0,
      ∀ I : Finset (Fin n), I.Nonempty →
        (Y * finsetProd X (Finset.univ \ I)) • finsetTotalCorrelation F X I = 0
    ] := by
  have : IsAddTorsionFree G := (isTorsionFreeGroup_iff_isAddTorsionFree G).mp htf
  exact tfae_isFCondMutIndep_totalCorrelation hF hidem X Y

end TorsionFreeAndCharacterization

section TorsionCounterexample

/-- Chain-rule function `F(x) = 1 - x` on `(ZMod 2, *)` valued in `(ZMod 2, +)`
(`exa:torsion_example`). -/
def torsionExFun (x : ZMod 2) : ZMod 2 := 1 - x

/-- Definitional equality for `torsionExFun`. -/
lemma torsionExFun_def (x : ZMod 2) : torsionExFun x = 1 - x := rfl

/-- `ZMod 2` is an idempotent commutative monoid under multiplication. -/
theorem isIdempotentElem_zmod2 (m : ZMod 2) : IsIdempotentElem m := by
  rw [isIdempotentElem_iff]
  fin_cases m <;> rfl

/-- `torsionExFun` satisfies `IsChainRule`. -/
theorem isChainRule_torsionEx : IsChainRule torsionExFun := by
  intro X Y
  rw [torsionExFun_def, torsionExFun_def, torsionExFun_def, smul_eq_mul]
  ring

/-- For `X = ![0, 0, 0]` in `ZMod 2`, `totalCorrelation torsionExFun X = 0`. -/
theorem totalCorrelation_torsionEx :
    totalCorrelation torsionExFun ![0, 0, 0] = 0 := by
  rw [totalCorrelation_def, Fin.sum_univ_three, finsetProd_def, Fin.prod_univ_three]
  decide

/-- The pairwise interaction `iterCR torsionExFun ![0, 0 * 0]` evaluates to `1 ≠ 0` in `ZMod 2`. -/
theorem iterCR_torsionEx_zero_zero :
    iterCR torsionExFun ![0, 0 * 0] = 1 := by
  rw [iterCR_two, smul_eq_mul, zero_mul, zero_mul, sub_zero, torsionExFun_def, sub_zero]

/-- `![0, 0, 0]` in `ZMod 2` is not mutually `torsionExFun`-independent given `1`. -/
theorem not_isFCondMutIndep_torsionEx :
    ¬ IsFCondMutIndep torsionExFun ![0, 0, 0] 1 := by
  intro h
  have h2 := (isCondMutIndep_iff.mp (isFCondMutIndep_iff.mp h)) (2 : Fin 3)
  have herase : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  rw [fIndep_iff, herase, finsetProd_insert _ (by decide), finsetProd_singleton] at h2
  change (1 : ZMod 2) • iterCR torsionExFun ![0, 0 * 0] = 0 at h2
  rw [one_smul, iterCR_torsionEx_zero_zero] at h2
  exact absurd h2 (by decide)

/-- `0` is the top element of the multiplicative monoid `ZMod 2`. -/
theorem isTopElem_zero_zmod2 : IsTopElem (0 : ZMod 2) := fun X ↦ mul_zero X

/-- Every element of `ZMod 2` is annihilated by the top element `0`, so
`annihilatedSubgroup (ZMod 2) (ZMod 2) 0 = ⊤`. -/
theorem annihilatedSubgroup_zero_zmod2 :
    annihilatedSubgroup (ZMod 2) (ZMod 2) 0 = ⊤ := by
  ext g
  simp only [mem_annihilatedSubgroup_iff, zero_smul, AddSubgroup.mem_top]

/-- `torsionExFun` arises as `chainRulePsi (0 : ZMod 2) ⟨1, ...⟩` from Appendix A. -/
theorem torsionExFun_eq_chainRulePsi :
    torsionExFun =
      ⇑(chainRulePsi (0 : ZMod 2)
        ⟨1, by rw [annihilatedSubgroup_zero_zmod2]; trivial⟩) := by
  ext x
  rw [torsionExFun_def, chainRulePsi_apply]
  change (1 : ZMod 2) - x = (1 : ZMod 2) - x • (1 : ZMod 2)
  rw [smul_eq_mul, mul_one]

/-- Combined counterexample showing that torsion-freeness cannot be dropped in
`tfae_isFCondMutIndep_totalCorrelation` (`exa:torsion_example`). -/
theorem torsionCounterexample :
    IsChainRule torsionExFun ∧
      (∀ m : ZMod 2, IsIdempotentElem m) ∧
      (1 : ZMod 2) • totalCorrelation torsionExFun ![0, 0, 0] = 0 ∧
      ¬ IsFCondMutIndep torsionExFun ![0, 0, 0] 1 :=
  ⟨isChainRule_torsionEx, isIdempotentElem_zmod2,
    by rw [totalCorrelation_torsionEx, smul_zero], not_isFCondMutIndep_torsionEx⟩

end TorsionCounterexample

end AppendixB

end Papers.arxiv_2407_02134
