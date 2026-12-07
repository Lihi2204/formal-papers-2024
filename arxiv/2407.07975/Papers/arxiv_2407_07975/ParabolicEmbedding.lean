module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Nicolaides, Peter Rowley, "The
   Bruhat Order of a Finite Coxeter Group and Elnitsky Tilings", arXiv:2407.07975,
   https://arxiv.org/abs/2407.07975v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Index
public import Papers.arxiv_2407_07975.StrongEmbedding
public import TauCeti.GroupTheory.Coxeter.ChainProperty

import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Parabolic Strong E-Embeddings and Elnitsky Tilings of Finite Coxeter Groups

Formalizes the parabolic permutation construction `φ_≪^J` on minimal right coset representatives
`ʲW` of a standard parabolic subgroup `W_J`, together with Lemma 3.3, Theorems 1.5 and 1.6, and
Theorem 1.1 of Robert Nicolaides and Peter Rowley, *The Bruhat Order of a Finite Coxeter Group and
Elnitsky Tilings* (`arXiv:2407.07975v2`), plus compiling counterexamples for three convention and
hypothesis discrepancies in the source paper.

## Main declarations

* Minimal right cosets and rank bijection: `MinimalRightCosets`, `oneMinimalRightCoset`,
  `minimalRightCosetEquivQuotient`, `card_minimalRightCosets_eq_index`, `rankPos`, `rankEquiv`,
  `rankPos_lt_iff`, `rankPos_one_eq_zero_iff`, `IsBruhatRefinement`.
* Parabolic and Cayley permutation representations: `parabolicRightCosetHom`, `parabolicPermHom`,
  `parabolicPermHom_simple_apply_rankPos`, `ker_parabolicPermHom_eq_normalCore`,
  `parabolicPermHom_injective_iff_normalCore_eq_bot`, `cayleyPermHom`, `cayleyPermHom_injective`.
* Main characterizations: `isStrongEHom_parabolicPermHom_iff`,
  `isStrongEEmbedding_parabolicPermHom_iff` (Theorem 1.6),
  `isStrongEHom_parabolicPermHom_of_subset`, `isStrongEEmbedding_parabolicPermHom_of_subset`
  (Lemma 3.3), `isStrongEEmbedding_cayleyPermHom_iff` (Theorem 1.5), and sharpness witness
  `exists_strongEEmbedding_not_bruhatRefinement_without_one_min`.
* Existence of Bruhat refinements and Theorem 1.1: `exists_bruhatRefinement_linearOrder`,
  `exists_strongEEmbedding_of_normalCore_eq_bot`, `exists_elnitsky_tiling_of_core_free`,
  `exists_elnitsky_tiling_of_core_free_pi_div_four`.
* Errata counterexamples: `leftCoset_rightMul_not_injective_sym3`,
  `rightAction_inv_formula_not_hom_sym3`, `parabolicPermHom_not_injective_A1xA1`.
-/

public section

namespace Papers.arxiv_2407_07975

open TauCeti

/-! ### Minimal Right Cosets and the Rank Bijection `L_≪^J` -/

section MinimalRightCosetsAndRank

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The set `ʲW` of minimal right coset representatives of `cs.parabolic J` in `W`: elements having
no left descent in `J`. -/
abbrev MinimalRightCosets (J : Set B) : Type _ :=
  {u : W // ∀ i ∈ J, ¬ cs.IsLeftDescent u i}

/-- The identity element `1` viewed as a minimal right coset representative in `ʲW`. -/
def oneMinimalRightCoset (J : Set B) : MinimalRightCosets cs J :=
  ⟨1, fun i _ ↦ cs.not_isLeftDescent_one i⟩

/-- Coercion of `oneMinimalRightCoset cs J` to `W` is `1`. -/
@[simp]
theorem oneMinimalRightCoset_coe (J : Set B) : (oneMinimalRightCoset cs J).1 = 1 := (rfl)

/-- Canonical bijection between minimal right coset representatives `ʲW` and left cosets
`W ⧸ cs.parabolic J`, sending `u ↦ u⁻¹ · W_J`. -/
noncomputable def minimalRightCosetEquivQuotient (J : Set B) :
    MinimalRightCosets cs J ≃ W ⧸ cs.parabolic J where
  toFun u := QuotientGroup.mk u.1⁻¹
  invFun q := Quotient.liftOn' q
    (fun w ↦ ⟨cs.minimalRightCosetRep J w⁻¹, cs.not_isLeftDescent_minimalRightCosetRep J w⁻¹⟩)
    fun w₁ w₂ h ↦ Subtype.ext <| by
      have hmem : w₁⁻¹ * w₂ ∈ cs.parabolic J := QuotientGroup.leftRel_apply.mp h
      have heq : w₂⁻¹ = (w₁⁻¹ * w₂)⁻¹ * w₁⁻¹ := by group
      rw [heq]
      exact (cs.minimalRightCosetRep_mul_left_of_mem (inv_mem hmem)).symm
  left_inv u := Subtype.ext <| by
    change cs.minimalRightCosetRep J (u.1⁻¹)⁻¹ = u.1
    rw [inv_inv]; exact cs.minimalRightCosetRep_eq_self_of_not_isLeftDescent u.2
  right_inv q := Quotient.inductionOn' q fun w ↦ by
    change QuotientGroup.mk (cs.minimalRightCosetRep J w⁻¹)⁻¹ = QuotientGroup.mk w
    rw [QuotientGroup.eq]
    have hprod : cs.minimalRightCosetRep J w⁻¹ * w = (cs.leftParabolicPart J w⁻¹)⁻¹ := by
      apply mul_left_cancel (a := cs.leftParabolicPart J w⁻¹)
      rw [← mul_assoc, cs.leftParabolicPart_mul_minimalRightCosetRep,
        inv_mul_cancel, mul_inv_cancel]
    rw [inv_inv, hprod]; exact inv_mem (cs.leftParabolicPart_mem J w⁻¹)

/-- The cardinality of `MinimalRightCosets cs J` equals the subgroup index `(cs.parabolic J).index`.
-/
theorem card_minimalRightCosets_eq_index (J : Set B) [Fintype (MinimalRightCosets cs J)] :
    Fintype.card (MinimalRightCosets cs J) = (cs.parabolic J).index := by
  rw [Subgroup.index, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (minimalRightCosetEquivQuotient cs J)

/-- The rank function `L_≪(u) = |{v | v ≪ u}|` of a total ordering `ord` on a finite type `α`,
valued in `Fin (Fintype.card α)`. -/
def rankPos {α : Type*} [Fintype α] (ord : LinearOrder α) (u : α) : Fin (Fintype.card α) :=
  let : LinearOrder α := ord
  ⟨(Finset.univ.filter (fun v : α ↦ v < u)).card, by
    refine Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h ↦ ?_⟩)
    have hu : u ∈ Finset.univ.filter (fun v : α ↦ v < u) := by rw [h]; exact Finset.mem_univ u
    exact lt_irrefl u (Finset.mem_filter.mp hu).2⟩

/-- `rankPos ord` strictly preserves and reflects the total order `ord`. -/
theorem rankPos_lt_iff {α : Type*} [Fintype α] (ord : LinearOrder α) {u v : α} :
    rankPos ord u < rankPos ord v ↔ ord.lt u v := by
  let : LinearOrder α := ord
  have hmono : ∀ a b : α, a < b → rankPos ord a < rankPos ord b := fun a b hab ↦ by
    change (Finset.univ.filter (fun x : α ↦ x < a)).card <
      (Finset.univ.filter (fun x : α ↦ x < b)).card
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.trans hab⟩
    · have ha : a ∈ Finset.univ.filter (fun x : α ↦ x < a) := by
        rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
      exact lt_irrefl a (Finset.mem_filter.mp ha).2
  refine ⟨fun h ↦ ?_, hmono u v⟩
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · exact hlt
  · exact absurd h (lt_irrefl _)
  · exact absurd (h.trans (hmono v u hgt)) (lt_irrefl _)

/-- `rankPos ord` preserves and reflects `ord.le`. -/
theorem rankPos_le_iff {α : Type*} [Fintype α] (ord : LinearOrder α) {u v : α} :
    rankPos ord u ≤ rankPos ord v ↔ ord.le u v := by
  let : LinearOrder α := ord; rw [← not_lt, ← not_lt, rankPos_lt_iff]

/-- `rankPos ord` is injective. -/
theorem rankPos_injective {α : Type*} [Fintype α] (ord : LinearOrder α) :
    Function.Injective (rankPos ord) := by
  let : LinearOrder α := ord
  intro u v huv
  rcases lt_trichotomy u v with hlt | heq | hgt
  · exact absurd ((rankPos_lt_iff ord).mpr hlt) (by rw [huv]; exact lt_irrefl _)
  · exact heq
  · exact absurd ((rankPos_lt_iff ord).mpr hgt) (by rw [huv]; exact lt_irrefl _)

/-- `rankPos ord` is bijective. -/
theorem rankPos_bijective {α : Type*} [Fintype α] (ord : LinearOrder α) :
    Function.Bijective (rankPos ord) :=
  (Fintype.bijective_iff_injective_and_card (rankPos ord)).mpr ⟨rankPos_injective ord, by simp⟩

/-- The rank bijection `α ≃ Fin (Fintype.card α)` induced by a total ordering `ord`. -/
noncomputable def rankEquiv {α : Type*} [Fintype α] (ord : LinearOrder α) :
    α ≃ Fin (Fintype.card α) :=
  Equiv.ofBijective (rankPos ord) (rankPos_bijective ord)

/-- Forward evaluation of `rankEquiv ord` is `rankPos ord`. -/
@[simp]
theorem rankEquiv_apply {α : Type*} [Fintype α] (ord : LinearOrder α) (u : α) :
    rankEquiv ord u = rankPos ord u := (rfl)

/-- An element has rank value `0` under `ord` if and only if it is the minimum element of `ord`. -/
theorem rankPos_val_eq_zero_iff {α : Type*} [Fintype α] (ord : LinearOrder α) {u : α} :
    (rankPos ord u).val = 0 ↔ ∀ v : α, ord.le u v := by
  let : LinearOrder α := ord
  change (Finset.univ.filter (fun v : α ↦ v < u)).card = 0 ↔ ∀ v : α, u ≤ v
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, true_implies, not_lt]

/-- `L_≪^J(1) = 0` holds if and only if `1` is the minimum element of `ord` on `ʲW`. -/
theorem rankPos_one_eq_zero_iff (J : Set B) [Fintype (MinimalRightCosets cs J)]
    (ord : LinearOrder (MinimalRightCosets cs J)) :
    (rankPos ord (oneMinimalRightCoset cs J)).val = 0 ↔
      ∀ u : MinimalRightCosets cs J, ord.le (oneMinimalRightCoset cs J) u :=
  rankPos_val_eq_zero_iff ord

/-- A total ordering `ord` on `MinimalRightCosets cs J` is a **Bruhat refinement** if `u <_B v`
implies `ord.lt u v` for all `u, v ∈ ʲW`. -/
def IsBruhatRefinement (J : Set B) (ord : LinearOrder (MinimalRightCosets cs J)) : Prop :=
  ∀ u v : MinimalRightCosets cs J, cs.BruhatLE u.1 v.1 → u ≠ v → ord.lt u v

/-- Definitional unfolding of `IsBruhatRefinement`. -/
theorem isBruhatRefinement_def (J : Set B) (ord : LinearOrder (MinimalRightCosets cs J)) :
    IsBruhatRefinement cs J ord =
      (∀ u v : MinimalRightCosets cs J, cs.BruhatLE u.1 v.1 → u ≠ v → ord.lt u v) := (rfl)

/-- Characterization of `IsBruhatRefinement`. -/
theorem isBruhatRefinement_iff {J : Set B} {ord : LinearOrder (MinimalRightCosets cs J)} :
    IsBruhatRefinement cs J ord ↔
      ∀ u v : MinimalRightCosets cs J, cs.BruhatLE u.1 v.1 → u ≠ v → ord.lt u v := Iff.rfl

/-- Every Bruhat refinement on `ʲW` places `1` at rank `0`. -/
theorem IsBruhatRefinement.rankPos_one_eq_zero {cs : CoxeterSystem M W} {J : Set B}
    [Fintype (MinimalRightCosets cs J)] {ord : LinearOrder (MinimalRightCosets cs J)}
    (hord : IsBruhatRefinement cs J ord) :
    (rankPos ord (oneMinimalRightCoset cs J)).val = 0 := by
  let : LinearOrder (MinimalRightCosets cs J) := ord
  rw [rankPos_one_eq_zero_iff]
  intro u
  rcases eq_or_ne (oneMinimalRightCoset cs J) u with rfl | hne
  · exact le_rfl
  · exact (hord _ u (cs.one_bruhatLE u.1) hne).le

end MinimalRightCosetsAndRank

/-! ### Parabolic and Cayley Permutation Representations `φ_≪^J` and `φ_≪` -/

section ParabolicPermHom

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The canonical permutation action `w ↦ (u ↦ ʲ(u * w⁻¹))` of `W` on `MinimalRightCosets cs J`.
Under Lean's left-action multiplication on `Equiv.Perm`, this is an exact group homomorphism. -/
noncomputable def parabolicRightCosetHom (J : Set B) :
    W →* Equiv.Perm (MinimalRightCosets cs J) where
  toFun w :=
    { toFun := fun u ↦ ⟨cs.minimalRightCosetRep J (u.1 * w⁻¹),
        cs.not_isLeftDescent_minimalRightCosetRep J _⟩
      invFun := fun u ↦ ⟨cs.minimalRightCosetRep J (u.1 * w),
        cs.not_isLeftDescent_minimalRightCosetRep J _⟩
      left_inv := fun u ↦ Subtype.ext <| by
        dsimp only
        have h := cs.minimalRightCosetRep_mul_left_of_mem (J := J)
          (p := cs.leftParabolicPart J (u.1 * w⁻¹))
          (w := cs.minimalRightCosetRep J (u.1 * w⁻¹) * w) (cs.leftParabolicPart_mem J _)
        rw [← mul_assoc, cs.leftParabolicPart_mul_minimalRightCosetRep, inv_mul_cancel_right] at h
        rw [← h, cs.minimalRightCosetRep_eq_self_of_not_isLeftDescent u.2]
      right_inv := fun u ↦ Subtype.ext <| by
        dsimp only
        have h := cs.minimalRightCosetRep_mul_left_of_mem (J := J)
          (p := cs.leftParabolicPart J (u.1 * w))
          (w := cs.minimalRightCosetRep J (u.1 * w) * w⁻¹) (cs.leftParabolicPart_mem J _)
        rw [← mul_assoc, cs.leftParabolicPart_mul_minimalRightCosetRep, mul_inv_cancel_right] at h
        rw [← h, cs.minimalRightCosetRep_eq_self_of_not_isLeftDescent u.2] }
  map_one' := Equiv.ext fun u ↦ Subtype.ext <| by
    simpa using cs.minimalRightCosetRep_eq_self_of_not_isLeftDescent u.2
  map_mul' w₁ w₂ := Equiv.ext fun u ↦ Subtype.ext <| by
    change cs.minimalRightCosetRep J (u.1 * (w₁ * w₂)⁻¹) =
      cs.minimalRightCosetRep J (cs.minimalRightCosetRep J (u.1 * w₂⁻¹) * w₁⁻¹)
    rw [mul_inv_rev]
    have h := cs.minimalRightCosetRep_mul_left_of_mem (J := J)
      (p := cs.leftParabolicPart J (u.1 * w₂⁻¹))
      (w := cs.minimalRightCosetRep J (u.1 * w₂⁻¹) * w₁⁻¹) (cs.leftParabolicPart_mem J _)
    rw [← mul_assoc, cs.leftParabolicPart_mul_minimalRightCosetRep, mul_assoc] at h
    exact h

/-- Evaluation of `parabolicRightCosetHom cs J`. -/
@[simp]
theorem parabolicRightCosetHom_apply (J : Set B) (w : W) (u : MinimalRightCosets cs J) :
    (parabolicRightCosetHom cs J w u).1 = cs.minimalRightCosetRep J (u.1 * w⁻¹) := (rfl)

/-- The parabolic permutation homomorphism `φ_≪^J : W →* Equiv.Perm (Fin |ʲW|)` induced by a total
ordering `ord` of `MinimalRightCosets cs J`, mapping `rankPos ord u ↦ rankPos ord ʲ(u * w⁻¹)`. -/
noncomputable def parabolicPermHom (J : Set B) [Fintype (MinimalRightCosets cs J)]
    (ord : LinearOrder (MinimalRightCosets cs J)) :
    W →* Equiv.Perm (Fin (Fintype.card (MinimalRightCosets cs J))) :=
  (Equiv.permCongrHom (rankEquiv ord)).toMonoidHom.comp (parabolicRightCosetHom cs J)

/-- Evaluation of `parabolicPermHom cs J ord` on ranked positions `rankPos ord u`. -/
@[simp]
theorem parabolicPermHom_apply_rankPos (J : Set B) [Fintype (MinimalRightCosets cs J)]
    (ord : LinearOrder (MinimalRightCosets cs J)) (w : W) (u : MinimalRightCosets cs J) :
    parabolicPermHom cs J ord w (rankPos ord u) =
      rankPos ord ⟨cs.minimalRightCosetRep J (u.1 * w⁻¹),
        cs.not_isLeftDescent_minimalRightCosetRep J _⟩ := by
  change (Equiv.permCongrHom (rankEquiv ord) (parabolicRightCosetHom cs J w)) (rankEquiv ord u) = _
  rw [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl

/-- Action of `parabolicPermHom cs J ord (cs.simple i)` on `rankPos ord u` when `u * sᵢ ∈ ʲW`. -/
theorem parabolicPermHom_simple_apply_rankPos_of_mem (J : Set B)
    [Fintype (MinimalRightCosets cs J)] (ord : LinearOrder (MinimalRightCosets cs J)) (i : B)
    (u : MinimalRightCosets cs J) (hus : ∀ j ∈ J, ¬ cs.IsLeftDescent (u.1 * cs.simple i) j) :
    parabolicPermHom cs J ord (cs.simple i) (rankPos ord u) =
      rankPos ord ⟨u.1 * cs.simple i, hus⟩ := by
  rw [parabolicPermHom_apply_rankPos]
  refine congrArg (rankPos ord) (Subtype.ext ?_)
  change cs.minimalRightCosetRep J (u.1 * (cs.simple i)⁻¹) = u.1 * cs.simple i
  rw [cs.inv_simple]; exact cs.minimalRightCosetRep_eq_self_of_not_isLeftDescent hus

/-- Action of `parabolicPermHom cs J ord (cs.simple i)` on `rankPos ord u` when `u * sᵢ ∉ ʲW`:
by the right-coset Deodhar lemma, `φ_≪^J(sᵢ)` fixes `rankPos ord u`. -/
theorem parabolicPermHom_simple_apply_rankPos_of_not_mem (J : Set B)
    [Fintype (MinimalRightCosets cs J)] (ord : LinearOrder (MinimalRightCosets cs J)) (i : B)
    (u : MinimalRightCosets cs J) (hus : ¬ ∀ j ∈ J, ¬ cs.IsLeftDescent (u.1 * cs.simple i) j) :
    parabolicPermHom cs J ord (cs.simple i) (rankPos ord u) = rankPos ord u := by
  rcases cs.mul_simple_not_isLeftDescent_or_exists_eq_simple_mul u.2 i with hmem | ⟨j, hj, heq⟩
  · exact absurd hmem hus
  · rw [parabolicPermHom_apply_rankPos]
    refine congrArg (rankPos ord) (Subtype.ext ?_)
    change cs.minimalRightCosetRep J (u.1 * (cs.simple i)⁻¹) = u.1
    rw [cs.inv_simple, heq, cs.minimalRightCosetRep_mul_left_of_mem (cs.simple_mem_parabolic hj),
      cs.minimalRightCosetRep_eq_self_of_not_isLeftDescent u.2]

/-- Dichotomy for the action of `parabolicPermHom cs J ord (cs.simple i)` on `rankPos ord u`:
either `u * sᵢ ∈ ʲW` (swapping `u` and `u * sᵢ`) or `φ_≪^J(sᵢ)` fixes `rankPos ord u`. -/
theorem parabolicPermHom_simple_apply_rankPos (J : Set B) [Fintype (MinimalRightCosets cs J)]
    (ord : LinearOrder (MinimalRightCosets cs J)) (i : B) (u : MinimalRightCosets cs J) :
    (∃ hus : ∀ j ∈ J, ¬ cs.IsLeftDescent (u.1 * cs.simple i) j,
      parabolicPermHom cs J ord (cs.simple i) (rankPos ord u) =
        rankPos ord ⟨u.1 * cs.simple i, hus⟩) ∨
    parabolicPermHom cs J ord (cs.simple i) (rankPos ord u) = rankPos ord u := by
  by_cases hus : ∀ j ∈ J, ¬ cs.IsLeftDescent (u.1 * cs.simple i) j
  · exact Or.inl ⟨hus, parabolicPermHom_simple_apply_rankPos_of_mem cs J ord i u hus⟩
  · exact Or.inr (parabolicPermHom_simple_apply_rankPos_of_not_mem cs J ord i u hus)

/-- The kernel of `parabolicPermHom cs J ord` is precisely the normal core of `cs.parabolic J`. -/
theorem ker_parabolicPermHom_eq_normalCore (J : Set B) [Fintype (MinimalRightCosets cs J)]
    (ord : LinearOrder (MinimalRightCosets cs J)) :
    (parabolicPermHom cs J ord).ker = (cs.parabolic J).normalCore := by
  ext w; rw [MonoidHom.mem_ker]; constructor
  · intro hw g
    set p : W := cs.leftParabolicPart J g
    set u : MinimalRightCosets cs J :=
      ⟨cs.minimalRightCosetRep J g, cs.not_isLeftDescent_minimalRightCosetRep J g⟩
    have hg : g = p * u.1 := (cs.leftParabolicPart_mul_minimalRightCosetRep J g).symm
    have hfix : parabolicPermHom cs J ord w (rankPos ord u) = rankPos ord u := by
      rw [hw, Equiv.Perm.coe_one, id_eq]
    rw [parabolicPermHom_apply_rankPos] at hfix
    have hu_eq : cs.minimalRightCosetRep J (u.1 * w⁻¹) = u.1 :=
      congrArg Subtype.val (rankPos_injective ord hfix)
    have hconj_u_inv : u.1 * w⁻¹ * u.1⁻¹ ∈ cs.parabolic J := by
      have hfac := cs.leftParabolicPart_mul_minimalRightCosetRep J (u.1 * w⁻¹)
      rw [hu_eq] at hfac
      have h' : u.1 * w⁻¹ * u.1⁻¹ = cs.leftParabolicPart J (u.1 * w⁻¹) := by
        conv_lhs => rw [← hfac]
        rw [mul_inv_cancel_right]
      exact h' ▸ cs.leftParabolicPart_mem J _
    have hconj_u : u.1 * w * u.1⁻¹ ∈ cs.parabolic J := by
      simpa [mul_assoc] using inv_mem hconj_u_inv
    have hg_eq : g * w * g⁻¹ = p * (u.1 * w * u.1⁻¹) * p⁻¹ := by rw [hg]; group
    rw [hg_eq]
    exact mul_mem (mul_mem (cs.leftParabolicPart_mem J g) hconj_u)
      (inv_mem (cs.leftParabolicPart_mem J g))
  · intro hw
    refine Equiv.ext fun k ↦ ?_
    obtain ⟨u, rfl⟩ := (rankPos_bijective ord).2 k
    rw [parabolicPermHom_apply_rankPos, Equiv.Perm.coe_one, id_eq]
    refine congrArg (rankPos ord) (Subtype.ext ?_)
    change cs.minimalRightCosetRep J (u.1 * w⁻¹) = u.1
    have hconj : u.1 * w⁻¹ * u.1⁻¹ ∈ cs.parabolic J := by simpa [mul_assoc] using inv_mem (hw u.1)
    have hmul : u.1 * w⁻¹ = (u.1 * w⁻¹ * u.1⁻¹) * u.1 := by group
    rw [hmul, cs.minimalRightCosetRep_mul_left_of_mem hconj,
      cs.minimalRightCosetRep_eq_self_of_not_isLeftDescent u.2]

/-- `parabolicPermHom cs J ord` is injective if and only if `cs.parabolic J` is core-free
(`(cs.parabolic J).normalCore = ⊥`). -/
theorem parabolicPermHom_injective_iff_normalCore_eq_bot (J : Set B)
    [Fintype (MinimalRightCosets cs J)] (ord : LinearOrder (MinimalRightCosets cs J)) :
    Function.Injective (parabolicPermHom cs J ord) ↔ (cs.parabolic J).normalCore = ⊥ := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_parabolicPermHom_eq_normalCore]

/-- Canonical identification `MinimalRightCosets cs ∅ ≃ W`. -/
def emptyMinimalRightCosetEquiv : MinimalRightCosets cs ∅ ≃ W where
  toFun := Subtype.val
  invFun w := ⟨w, by simp⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[instance_reducible]
private noncomputable def fintypeEmptyMinimalRightCosets [Fintype W] :
    Fintype (MinimalRightCosets cs ∅) :=
  Fintype.ofEquiv W (emptyMinimalRightCosetEquiv cs).symm

@[instance_reducible]
private noncomputable def linearOrderEmptyOfLinearOrder (ord : LinearOrder W) :
    LinearOrder (MinimalRightCosets cs ∅) :=
  @LinearOrder.lift' _ _ ord (emptyMinimalRightCosetEquiv cs)
    (emptyMinimalRightCosetEquiv cs).injective

/-- The Cayley permutation embedding `φ_≪ : W →* Equiv.Perm (Fin |W|)` induced by a total
ordering `ord` of `W`, obtained as the `J = ∅` specialization of `parabolicPermHom`. -/
noncomputable def cayleyPermHom [Fintype W] (ord : LinearOrder W) :
    W →* Equiv.Perm (Fin (Fintype.card W)) :=
  let : Fintype (MinimalRightCosets cs ∅) := fintypeEmptyMinimalRightCosets cs
  let hcard : Fintype.card (MinimalRightCosets cs ∅) = Fintype.card W :=
    Fintype.card_congr (emptyMinimalRightCosetEquiv cs)
  (Equiv.permCongrHom (finCongr hcard)).toMonoidHom.comp
    (parabolicPermHom cs ∅ (linearOrderEmptyOfLinearOrder cs ord))

private theorem rankPos_linearOrderEmpty_val [Fintype W] (ord : LinearOrder W)
    (u : MinimalRightCosets cs ∅) :
    let : Fintype (MinimalRightCosets cs ∅) := fintypeEmptyMinimalRightCosets cs
    (rankPos (linearOrderEmptyOfLinearOrder cs ord) u).val = (rankPos ord u.1).val := by
  let : Fintype (MinimalRightCosets cs ∅) := fintypeEmptyMinimalRightCosets cs
  let : LinearOrder W := ord
  change (Finset.univ.filter (fun v : MinimalRightCosets cs ∅ ↦ v.1 < u.1)).card =
    (Finset.univ.filter (fun v : W ↦ v < u.1)).card
  refine Finset.card_bij (fun v _ ↦ v.1)
    (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, by simp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩, rfl⟩)

/-- Evaluation of `cayleyPermHom cs ord` on ranked positions: `φ_≪(w)(L_≪(u)) = L_≪(u * w⁻¹)`. -/
@[simp]
theorem cayleyPermHom_apply_rankPos [Fintype W] (ord : LinearOrder W) (w u : W) :
    cayleyPermHom cs ord w (rankPos ord u) = rankPos ord (u * w⁻¹) := by
  let : Fintype (MinimalRightCosets cs ∅) := fintypeEmptyMinimalRightCosets cs
  let hcard : Fintype.card (MinimalRightCosets cs ∅) = Fintype.card W :=
    Fintype.card_congr (emptyMinimalRightCosetEquiv cs)
  let ord₀ := linearOrderEmptyOfLinearOrder cs ord
  let u₀ : MinimalRightCosets cs ∅ := ⟨u, by simp⟩
  have hcast_u : finCongr hcard (rankPos ord₀ u₀) = rankPos ord u :=
    Fin.ext (rankPos_linearOrderEmpty_val cs ord u₀)
  have hcast_uw : finCongr hcard (rankPos ord₀
      ⟨cs.minimalRightCosetRep ∅ (u * w⁻¹), cs.not_isLeftDescent_minimalRightCosetRep ∅ _⟩) =
      rankPos ord (u * w⁻¹) :=
    Fin.ext ((rankPos_linearOrderEmpty_val cs ord _).trans
      (congrArg (fun x ↦ (rankPos ord x).val) (cs.minimalRightCosetRep_empty (u * w⁻¹))))
  rw [← hcast_u, cayleyPermHom]
  change (Equiv.permCongrHom (finCongr hcard) (parabolicPermHom cs ∅ ord₀ w))
      (finCongr hcard (rankPos ord₀ u₀)) = _
  rw [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    parabolicPermHom_apply_rankPos]
  exact hcast_uw

/-- `cayleyPermHom cs ord` is always injective (since `W_∅ = ⊥` is trivially core-free). -/
theorem cayleyPermHom_injective [Fintype W] (ord : LinearOrder W) :
    Function.Injective (cayleyPermHom cs ord) := by
  let : Fintype (MinimalRightCosets cs ∅) := fintypeEmptyMinimalRightCosets cs
  let hcard : Fintype.card (MinimalRightCosets cs ∅) = Fintype.card W :=
    Fintype.card_congr (emptyMinimalRightCosetEquiv cs)
  rw [cayleyPermHom]
  refine (Equiv.permCongrHom (finCongr hcard)).injective.comp ?_
  rw [parabolicPermHom_injective_iff_normalCore_eq_bot, cs.parabolic_empty]
  exact le_antisymm (Subgroup.normalCore_le ⊥) bot_le

end ParabolicPermHom

/-! ### Theorem 1.6, Lemma 3.3, Theorem 1.5, and Theorem 1.1 -/

section MainTheorems

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private theorem exists_bruhatStep_minimalRightCoset_counterexample {J : Set B}
    (ord : LinearOrder (MinimalRightCosets cs J)) (hnot : ¬ IsBruhatRefinement cs J ord) :
    ∃ (w : MinimalRightCosets cs J) (t : W) (hwt_mem : ∀ i ∈ J, ¬ cs.IsLeftDescent (w.1 * t) i),
      cs.IsReflection t ∧ cs.BruhatLE w.1 (w.1 * t) ∧ ord.lt ⟨w.1 * t, hwt_mem⟩ w := by
  let : LinearOrder (MinimalRightCosets cs J) := ord
  have hex : ∃ n : ℕ, ∃ u v : MinimalRightCosets cs J,
      cs.length v.1 = n ∧ cs.BruhatLE u.1 v.1 ∧ u ≠ v ∧ v < u := by
    rw [isBruhatRefinement_iff] at hnot; push Not at hnot
    obtain ⟨u, v, huv, hne, hle⟩ := hnot
    exact ⟨cs.length v.1, u, v, rfl, huv, hne, lt_of_le_of_ne hle hne.symm⟩
  obtain ⟨n, u, v, hn, huv, hne, hvu⟩ := hex
  induction n using Nat.strong_induction_on generalizing u v with
  | _ n ih =>
    have hu_min : cs.IsMinimalCosetRep J u.1⁻¹ :=
      cs.isMinimalCosetRep_iff.mpr fun i hi hd ↦ u.2 i hi (cs.isRightDescent_inv_iff.mp hd)
    have hv_min : cs.IsMinimalCosetRep J v.1⁻¹ :=
      cs.isMinimalCosetRep_iff.mpr fun i hi hd ↦ v.2 i hi (cs.isRightDescent_inv_iff.mp hd)
    obtain ⟨z', hz'_min, huz', hzv', hz'_len⟩ :=
      hu_min.exists_bruhatStep_of_bruhatLE hv_min huv.inv (fun h ↦ hne (Subtype.ext (inv_inj.mp h)))
    let z : MinimalRightCosets cs J := ⟨z'⁻¹, fun i hi hd ↦
      cs.isMinimalCosetRep_iff.mp hz'_min i hi (cs.isLeftDescent_inv_iff.mp hd)⟩
    have huz : cs.BruhatLE u.1 z.1 := by simpa [z] using huz'.inv
    have hzv : cs.BruhatStep z.1 v.1 := by simpa [z] using hzv'.inv
    have hz_len : cs.length z.1 < n := by
      have h1 := cs.length_inv z'; have h2 := cs.length_inv v.1; dsimp only [z]; omega
    rcases lt_or_ge v z with hvz | hzv_ord
    · obtain ⟨r, hr, hvr, _⟩ := cs.bruhatStep_iff.mp hzv
      let t : W := z.1⁻¹ * r * z.1
      have ht : cs.IsReflection t := by simpa [t] using hr.conj z.1⁻¹
      have hzt : z.1 * t = v.1 := by simp only [t, hvr]; group
      refine ⟨z, t, hzt.symm ▸ v.2, ht, hzt.symm ▸ hzv.bruhatLE, ?_⟩
      convert hvz using 1; exact Subtype.ext hzt
    · have hzv_ne : z ≠ v := fun heq ↦ by rw [heq, hn] at hz_len; exact lt_irrefl _ hz_len
      have hzu : z < u := (lt_of_le_of_ne hzv_ord hzv_ne).trans hvu
      exact ih (cs.length z.1) hz_len u z rfl huz (fun heq ↦ lt_irrefl u (heq ▸ hzu)) hzu

/-- **Theorem 1.6 (homomorphism form)**: for any `J ⊆ B` and
total ordering `ord` on `MinimalRightCosets cs J` with `L_≪^J(1) = 0`, `parabolicPermHom cs J ord`
satisfies `IsStrongEHom` if and only if `ord` is a refinement of the Bruhat order on `ʲW`. -/
theorem isStrongEHom_parabolicPermHom_iff (J : Set B) [Fintype (MinimalRightCosets cs J)]
    (ord : LinearOrder (MinimalRightCosets cs J))
    (hone : (rankPos ord (oneMinimalRightCoset cs J)).val = 0) :
    IsStrongEHom cs (parabolicPermHom cs J ord) ↔ IsBruhatRefinement cs J ord := by
  let : LinearOrder (MinimalRightCosets cs J) := ord
  constructor
  · intro hstrong; by_contra hnot
    obtain ⟨w, t, hwt_mem, ht, hwt_le, hwt_lt⟩ :=
      exists_bruhatStep_minimalRightCoset_counterexample cs ord hnot
    let wt : MinimalRightCosets cs J := ⟨w.1 * t, hwt_mem⟩
    have hmul : parabolicPermHom cs J ord t * parabolicPermHom cs J ord t = 1 := by
      rw [← map_mul, ht.mul_self, map_one]
    obtain ⟨ts, hts⟩ := exists_isDisjointSwapDecomp_of_mul_self (parabolicPermHom cs J ord t) hmul
    have hab : rankPos ord wt < rankPos ord w := (rankPos_lt_iff ord).mpr hwt_lt
    have hφt_wt : parabolicPermHom cs J ord t (rankPos ord wt) = rankPos ord w := by
      rw [parabolicPermHom_apply_rankPos]
      refine congrArg (rankPos ord) (Subtype.ext ?_)
      change cs.minimalRightCosetRep J (w.1 * t * t⁻¹) = w.1
      rw [mul_inv_cancel_right]; exact cs.minimalRightCosetRep_eq_self_of_not_isLeftDescent w.2
    have hmem : Equiv.swap (rankPos ord wt) (rankPos ord w) ∈ ts :=
      (swap_mem_of_isDisjointSwapDecomp_iff hts hab).mpr hφt_wt
    have hlt := (perm_bruhatLE_mul_swap_iff hab).mp
      (((isStrongEHom_iff_bruhat cs).mp hstrong) w.1 t ht hwt_le ts hts _ hmem)
    rw [parabolicPermHom_apply_rankPos, parabolicPermHom_apply_rankPos] at hlt
    have hrhs : (rankPos ord ⟨cs.minimalRightCosetRep J (w.1 * w.1⁻¹),
        cs.not_isLeftDescent_minimalRightCosetRep J _⟩).val = 0 := by
      rw [← hone]
      refine congrArg (fun x ↦ (rankPos ord x).val) (Subtype.ext ?_)
      simp [mul_inv_cancel, cs.minimalRightCosetRep_one]
    have hlt_val : (rankPos ord ⟨cs.minimalRightCosetRep J (wt.1 * w.1⁻¹),
        cs.not_isLeftDescent_minimalRightCosetRep J _⟩).val <
        (rankPos ord ⟨cs.minimalRightCosetRep J (w.1 * w.1⁻¹),
          cs.not_isLeftDescent_minimalRightCosetRep J _⟩).val := Fin.lt_def.mp hlt
    rw [hrhs] at hlt_val
    exact Nat.not_lt_zero _ hlt_val
  · intro hord; rw [isStrongEHom_iff_apply_lt]
    intro w i hlen a b hab hφa
    obtain ⟨u, rfl⟩ := (rankPos_bijective ord).2 a; obtain ⟨v, rfl⟩ := (rankPos_bijective ord).2 b
    have huv_ord : u < v := (rankPos_lt_iff ord).mp hab
    rcases parabolicPermHom_simple_apply_rankPos cs J ord i u with ⟨hus, heq⟩ | hfix
    · rw [heq] at hφa
      have hv1 : v.1 = u.1 * cs.simple i := congrArg Subtype.val (rankPos_injective ord hφa).symm
      have hu_bruh : cs.BruhatLE u.1 (u.1 * cs.simple i) := by
        rcases cs.length_mul_simple u.1 i with hinc | hdec
        · exact (cs.bruhatStep_mul_simple i (by omega)).bruhatLE
        · have hstep := cs.bruhatStep_mul_simple_of_isRightDescent i
            (cs.isRightDescent_iff.mpr hdec)
          exact absurd (huv_ord.trans (hord v u (hv1 ▸ hstep.bruhatLE) huv_ord.ne')) (lt_irrefl _)
      have hw_bruh : cs.BruhatLE w (w * cs.simple i) :=
        (cs.bruhatStep_mul_simple i (by omega)).bruhatLE
      have hw_inv : cs.BruhatLE w⁻¹ (cs.simple i * w⁻¹) := by
        have h := hw_bruh.inv
        rwa [mul_inv_rev, cs.inv_simple] at h
      have hproj : cs.BruhatLE (cs.minimalRightCosetRep J (u.1 * w⁻¹))
          (cs.minimalRightCosetRep J (v.1 * w⁻¹)) :=
        hv1 ▸ (bruhatLE_mul_reflection_mul cs (cs.isReflection_simple i) hu_bruh
          hw_inv).minimalRightCosetRep J
      rw [parabolicPermHom_apply_rankPos, parabolicPermHom_apply_rankPos, rankPos_lt_iff]
      refine hord _ _ hproj fun hrep_eq ↦ huv_ord.ne ?_
      have hperm_eq : parabolicPermHom cs J ord w (rankPos ord u) =
          parabolicPermHom cs J ord w (rankPos ord v) := by
        rw [parabolicPermHom_apply_rankPos, parabolicPermHom_apply_rankPos, hrep_eq]
      exact rankPos_injective ord ((parabolicPermHom cs J ord w).injective hperm_eq)
    · rw [hfix] at hφa; exact absurd (rankPos_injective ord hφa) huv_ord.ne

/-- **Theorem 1.6**: when `cs.parabolic J` is core-free and
`L_≪^J(1) = 0`, `parabolicPermHom cs J ord` is a strong E-embedding if and only if `ord` is a
refinement of the Bruhat order restricted to `ʲW`. -/
theorem isStrongEEmbedding_parabolicPermHom_iff (J : Set B) [Fintype (MinimalRightCosets cs J)]
    (ord : LinearOrder (MinimalRightCosets cs J))
    (hcore : (cs.parabolic J).normalCore = ⊥)
    (hone : (rankPos ord (oneMinimalRightCoset cs J)).val = 0) :
    IsStrongEEmbedding cs (parabolicPermHom cs J ord) ↔ IsBruhatRefinement cs J ord := by
  rw [isStrongEEmbedding_iff, parabolicPermHom_injective_iff_normalCore_eq_bot,
    isStrongEHom_parabolicPermHom_iff cs J ord hone]
  simp [hcore]

/-- **Lemma 3.3 (homomorphism form)**: if `I ⊆ J`
and total orderings `ordI`, `ordJ` on `ⁱW` and `ʲW` agree on `ʲW` with `L_≪^I(1) = 0`, then
`IsStrongEHom cs (parabolicPermHom cs I ordI)` implies
`IsStrongEHom cs (parabolicPermHom cs J ordJ)`. -/
theorem isStrongEHom_parabolicPermHom_of_subset {I J : Set B} (hIJ : I ⊆ J)
    [Fintype (MinimalRightCosets cs I)] [Fintype (MinimalRightCosets cs J)]
    (ordI : LinearOrder (MinimalRightCosets cs I))
    (ordJ : LinearOrder (MinimalRightCosets cs J))
    (honeI : (rankPos ordI (oneMinimalRightCoset cs I)).val = 0)
    (hagree : ∀ u v : MinimalRightCosets cs J,
      ordI.lt ⟨u.1, minimalRightCoset_anti cs hIJ u.2⟩
        ⟨v.1, minimalRightCoset_anti cs hIJ v.2⟩ ↔ ordJ.lt u v)
    (hI : IsStrongEHom cs (parabolicPermHom cs I ordI)) :
    IsStrongEHom cs (parabolicPermHom cs J ordJ) := by
  have hordI := (isStrongEHom_parabolicPermHom_iff cs I ordI honeI).mp hI
  have hordJ : IsBruhatRefinement cs J ordJ := fun u v huv hne ↦
    (hagree u v).mp (hordI ⟨u.1, minimalRightCoset_anti cs hIJ u.2⟩
      ⟨v.1, minimalRightCoset_anti cs hIJ v.2⟩ huv fun h ↦
        hne (Subtype.ext (congrArg (Subtype.val : MinimalRightCosets cs I → W) h)))
  exact (isStrongEHom_parabolicPermHom_iff cs J ordJ hordJ.rankPos_one_eq_zero).mpr hordJ

/-- **Lemma 3.3 (repaired embedding form)**:
assuming additionally that `cs.parabolic J` is core-free (necessary in reducible Coxeter groups,
see `parabolicPermHom_not_injective_A1xA1`), restricting a strong E-embedding from `I` to `J ⊇ I`
yields a strong E-embedding. -/
theorem isStrongEEmbedding_parabolicPermHom_of_subset {I J : Set B} (hIJ : I ⊆ J)
    [Fintype (MinimalRightCosets cs I)] [Fintype (MinimalRightCosets cs J)]
    (ordI : LinearOrder (MinimalRightCosets cs I))
    (ordJ : LinearOrder (MinimalRightCosets cs J))
    (hcore : (cs.parabolic J).normalCore = ⊥)
    (honeI : (rankPos ordI (oneMinimalRightCoset cs I)).val = 0)
    (hagree : ∀ u v : MinimalRightCosets cs J,
      ordI.lt ⟨u.1, minimalRightCoset_anti cs hIJ u.2⟩
        ⟨v.1, minimalRightCoset_anti cs hIJ v.2⟩ ↔ ordJ.lt u v)
    (hI : IsStrongEEmbedding cs (parabolicPermHom cs I ordI)) :
    IsStrongEEmbedding cs (parabolicPermHom cs J ordJ) :=
  ⟨(parabolicPermHom_injective_iff_normalCore_eq_bot cs J ordJ).mpr hcore,
    isStrongEHom_parabolicPermHom_of_subset cs hIJ ordI ordJ honeI hagree hI.2⟩

/-- **Theorem 1.5**: for a finite Coxeter system `cs`
and a total ordering `ord` of `W` with `L_≪(1) = 0`, the Cayley embedding `cayleyPermHom cs ord`
is a strong E-embedding if and only if `ord` is a refinement of the Bruhat order on `W`. -/
theorem isStrongEEmbedding_cayleyPermHom_iff [Fintype W] (ord : LinearOrder W)
    (hone : (rankPos ord 1).val = 0) :
    IsStrongEEmbedding cs (cayleyPermHom cs ord) ↔
      ∀ u v : W, cs.BruhatLE u v → u ≠ v → ord.lt u v := by
  let : Fintype (MinimalRightCosets cs ∅) := fintypeEmptyMinimalRightCosets cs
  let hcard : Fintype.card (MinimalRightCosets cs ∅) = Fintype.card W :=
    Fintype.card_congr (emptyMinimalRightCosetEquiv cs)
  let ord₀ := linearOrderEmptyOfLinearOrder cs ord
  have hcore : (cs.parabolic (∅ : Set B)).normalCore = ⊥ := by
    rw [cs.parabolic_empty]; exact le_antisymm (Subgroup.normalCore_le ⊥) bot_le
  have hone₀ : (rankPos ord₀ (oneMinimalRightCoset cs ∅)).val = 0 := by
    rw [rankPos_linearOrderEmpty_val cs ord (oneMinimalRightCoset cs ∅)]; exact hone
  have heq : IsStrongEEmbedding cs (cayleyPermHom cs ord) ↔
      IsStrongEEmbedding cs (parabolicPermHom cs ∅ ord₀) := by
    rw [cayleyPermHom]; exact isStrongEEmbedding_permCongr_finCast cs hcard
  rw [heq, isStrongEEmbedding_parabolicPermHom_iff cs ∅ ord₀ hcore hone₀, isBruhatRefinement_iff]
  refine ⟨fun h u v huv hne ↦
      h ⟨u, by simp⟩ ⟨v, by simp⟩ huv (fun heq' ↦ hne (congrArg Subtype.val heq')),
    fun h u v huv hne ↦ h u.1 v.1 huv (fun heq' ↦ hne (Subtype.ext heq'))⟩

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private theorem perm_fin2_eq_one_or_swap (w : Equiv.Perm (Fin 2)) :
    w = 1 ∨ w = Equiv.swap (0 : Fin 2) 1 := by
  rcases fin2_cases (w 0) with h0 | h0
  · refine Or.inl (Equiv.ext fun i ↦ ?_)
    rcases fin2_cases i with rfl | rfl
    · exact h0
    · rcases fin2_cases (w 1) with h1 | h1
      · exact absurd (w.injective (h1.trans h0.symm)) (by decide)
      · exact h1
  · refine Or.inr (Equiv.ext fun i ↦ ?_)
    rcases fin2_cases i with rfl | rfl
    · exact h0
    · rcases fin2_cases (w 1) with h1 | h1
      · exact h1
      · exact absurd (w.injective (h1.trans h0.symm)) (by decide)

/-- Sharpness witness for Theorem 1.5: without the assumption `L_≪(1) = 0`, `cayleyPermHom` on
`TauCeti.permCoxeterSystem 2` (`A₁`) can be a strong E-embedding while `ord` reverses `1 <_B s₀`. -/
theorem exists_strongEEmbedding_not_bruhatRefinement_without_one_min :
    ∃ ord : LinearOrder (Equiv.Perm (Fin 2)),
      (rankPos ord (1 : Equiv.Perm (Fin 2))).val ≠ 0 ∧
        IsStrongEEmbedding (permCoxeterSystem 2) (cayleyPermHom (permCoxeterSystem 2) ord) ∧
        ¬ ∀ u v : Equiv.Perm (Fin 2),
            (permCoxeterSystem 2).BruhatLE u v → u ≠ v → ord.lt u v := by
  let key : Equiv.Perm (Fin 2) → ℕ := fun w ↦ if w = 1 then 1 else 0
  have hswap_ne : (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2)) ≠ 1 := by decide
  have hkey_inj : Function.Injective key := fun a b hab ↦ by
    rcases perm_fin2_eq_one_or_swap a with rfl | rfl <;>
      rcases perm_fin2_eq_one_or_swap b with rfl | rfl <;> simp [key, hswap_ne] at hab ⊢
  let ord : LinearOrder (Equiv.Perm (Fin 2)) := LinearOrder.lift' key hkey_inj
  let s : Equiv.Perm (Fin 2) := (permCoxeterSystem 2).simple (0 : Fin 1)
  have hs_eq : s = Equiv.swap (0 : Fin 2) 1 := by
    rw [show s = (permCoxeterSystem 2).simple (0 : Fin 1) from rfl,
      permCoxeterSystem_simple, BraidGroup.transposition_eq_swap_castSucc_succ]; rfl
  have hs_ne : s ≠ 1 := hs_eq ▸ hswap_ne
  refine ⟨ord, fun h0 ↦ ?_, ⟨cayleyPermHom_injective _ ord, ?_⟩, fun hall ↦ ?_⟩
  · have hle : key 1 ≤ key s := (rankPos_val_eq_zero_iff ord).mp h0 s
    simp [key, hs_ne] at hle
  · rw [isStrongEHom_iff_apply_lt]
    intro w i hlen a b hab _
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    have hw1 : w = 1 := by
      rcases perm_fin2_eq_one_or_swap w with rfl | hw
      · rfl
      · rw [← hs_eq] at hw; subst hw
        have h1 : s * s = 1 := (permCoxeterSystem 2).simple_mul_simple_self 0
        change (permCoxeterSystem 2).length (s * s) = (permCoxeterSystem 2).length s + 1 at hlen
        rw [h1, (permCoxeterSystem 2).length_one] at hlen; omega
    rw [hw1, map_one]; exact hab
  · have hlt : key 1 < key s := hall 1 s ((permCoxeterSystem 2).one_bruhatLE s) hs_ne.symm
    simp [key, hs_ne] at hlt

/-- Every finite set `MinimalRightCosets cs J` admits a total ordering refining the Bruhat order
(constructed by ordering first by Coxeter length and breaking ties arbitrarily). -/
theorem exists_bruhatRefinement_linearOrder (J : Set B) [Fintype (MinimalRightCosets cs J)] :
    ∃ ord : LinearOrder (MinimalRightCosets cs J),
      IsBruhatRefinement cs J ord ∧ (rankPos ord (oneMinimalRightCoset cs J)).val = 0 := by
  classical
  let e := (Fintype.truncEquivFin (MinimalRightCosets cs J)).out
  let key : MinimalRightCosets cs J → ℕ ×ₗ Fin (Fintype.card (MinimalRightCosets cs J)) :=
    fun u ↦ toLex (cs.length u.1, e u)
  have hkey_inj : Function.Injective key := fun u v h ↦
    e.injective (congrArg (fun p ↦ (ofLex p).2) h)
  let ord : LinearOrder (MinimalRightCosets cs J) := LinearOrder.lift' key hkey_inj
  have href : IsBruhatRefinement cs J ord := fun u v huv hne ↦
    Prod.Lex.left _ _ (huv.length_lt_of_ne (fun h ↦ hne (Subtype.ext h)))
  exact ⟨ord, href, href.rankPos_one_eq_zero⟩

/-- Every core-free standard parabolic subgroup `W_J` of a finite Coxeter group `W` induces a strong
E-embedding `φ : W →* Equiv.Perm (Fin [W : W_J])`. -/
theorem exists_strongEEmbedding_of_normalCore_eq_bot [Finite W] (J : Set B)
    (hcore : (cs.parabolic J).normalCore = ⊥) :
    ∃ φ : W →* Equiv.Perm (Fin (cs.parabolic J).index), IsStrongEEmbedding cs φ := by
  classical
  let : Fintype W := Fintype.ofFinite W
  obtain ⟨ord, hord, hone⟩ := exists_bruhatRefinement_linearOrder cs J
  have hcard := card_minimalRightCosets_eq_index cs J
  refine ⟨(Equiv.permCongrHom (finCongr hcard)).toMonoidHom.comp (parabolicPermHom cs J ord), ?_⟩
  rw [isStrongEEmbedding_permCongr_finCast cs hcard]
  exact (isStrongEEmbedding_parabolicPermHom_iff cs J ord hcore hone).mpr hord

/-- **Theorem 1.1**: for any finite Coxeter group `W` with a core-free
standard parabolic subgroup `W_J` of index `m = [W : W_J]` and any angle `α ∈ [π / 4, π / 2)`,
there exists an E-embedding `φ : W →* Equiv.Perm (Fin m)` producing a valid Elnitsky tiling of the
`2m`-polygon for every element `w : W` and every reduced word `ω` spelling `w`. -/
theorem exists_elnitsky_tiling_of_core_free [Finite W] (J : Set B)
    (hcore : (cs.parabolic J).normalCore = ⊥) {α : ℝ}
    (hα : α ∈ Set.Ico (Real.pi / 4) (Real.pi / 2)) :
    ∃ φ : W →* Equiv.Perm (Fin (cs.parabolic J).index),
      cs.IsEEmbedding φ ∧
        ∀ (w : W) (ω : List B), cs.IsReduced ω → cs.wordProd ω = w →
          Elnitsky.IsWordTiling cs φ α ω ∧
            Elnitsky.wordTiling cs φ α ω ∈ Elnitsky.tilingSet cs φ α w := by
  obtain ⟨φ, hφ_strong⟩ := exists_strongEEmbedding_of_normalCore_eq_bot cs J hcore
  have hφ : cs.IsEEmbedding φ := hφ_strong.isEEmbedding
  exact ⟨φ, hφ, fun w ω hω hw ↦
    ⟨hφ.isWordTiling_of_isReduced hα hω, Elnitsky.wordTiling_mem_tilingSet hφ hα hω hw⟩⟩

/-- Specialization of **Theorem 1.1** at the standard angle `α = π / 4`. -/
theorem exists_elnitsky_tiling_of_core_free_pi_div_four [Finite W] (J : Set B)
    (hcore : (cs.parabolic J).normalCore = ⊥) :
    ∃ φ : W →* Equiv.Perm (Fin (cs.parabolic J).index),
      cs.IsEEmbedding φ ∧
        ∀ (w : W) (ω : List B), cs.IsReduced ω → cs.wordProd ω = w →
          Elnitsky.IsWordTiling cs φ (Real.pi / 4) ω ∧
            Elnitsky.wordTiling cs φ (Real.pi / 4) ω ∈
              Elnitsky.tilingSet cs φ (Real.pi / 4) w :=
  exists_elnitsky_tiling_of_core_free cs J hcore ⟨le_rfl, by linarith [Real.pi_pos]⟩

end MainTheorems

/-! ### Compiling Counterexamples for Source Discrepancies -/

section ErrataCounterexamples

private theorem perm3_simple_zero :
    (permCoxeterSystem 3).simple (0 : Fin 2) = Equiv.swap (0 : Fin 3) 1 := by
  rw [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap_castSucc_succ]; rfl

private theorem perm3_simple_one :
    (permCoxeterSystem 3).simple (1 : Fin 2) = Equiv.swap (1 : Fin 3) 2 := by
  rw [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap_castSucc_succ]; rfl

/-- **Erratum 1 counterexample (left vs. right minimal coset representatives)**: on
`TauCeti.permCoxeterSystem 3` (`A₂`) with `J = {0}`, the distinct minimal *left* coset
representatives `s₁` and `s₀ * s₁` collapse to the same minimal left coset representative `1` under
`u ↦ minimalCosetRep J (u * s₁⁻¹)`. -/
theorem leftCoset_rightMul_not_injective_sym3 :
    let cs := permCoxeterSystem 3; let J : Set (Fin 2) := {0}
    let s₀ := cs.simple (0 : Fin 2); let s₁ := cs.simple (1 : Fin 2)
    cs.IsMinimalCosetRep J s₁ ∧ cs.IsMinimalCosetRep J (s₀ * s₁) ∧ s₁ ≠ s₀ * s₁ ∧
      cs.minimalCosetRep J (s₁ * s₁⁻¹) = cs.minimalCosetRep J ((s₀ * s₁) * s₁⁻¹) := by
  let cs := permCoxeterSystem 3; let J : Set (Fin 2) := {0}
  let s₀ := cs.simple (0 : Fin 2); let s₁ := cs.simple (1 : Fin 2)
  have hlen_s1 : cs.length s₁ = 1 := cs.length_simple 1
  have hlen_s1s0 : cs.length (s₁ * s₀) = 2 := by
    rw [permCoxeterSystem_length_eq_card_inversion]
    simp only [s₀, s₁, cs, perm3_simple_zero, perm3_simple_one]; decide
  have hlen_s0s1 : cs.length (s₀ * s₁) = 2 := by
    rw [permCoxeterSystem_length_eq_card_inversion]
    simp only [s₀, s₁, cs, perm3_simple_zero, perm3_simple_one]; decide
  have hlen_s0s1s0 : cs.length (s₀ * s₁ * s₀) = 3 := by
    rw [permCoxeterSystem_length_eq_card_inversion]
    simp only [s₀, s₁, cs, perm3_simple_zero, perm3_simple_one]; decide
  refine ⟨cs.isMinimalCosetRep_iff.mpr fun i hi hdesc ↦ ?_,
    cs.isMinimalCosetRep_iff.mpr fun i hi hdesc ↦ ?_, fun heq ↦ ?_, ?_⟩
  · obtain rfl : i = 0 := Set.mem_singleton_iff.mp hi
    change cs.length (s₁ * s₀) < cs.length s₁ at hdesc; omega
  · obtain rfl : i = 0 := Set.mem_singleton_iff.mp hi
    change cs.length (s₀ * s₁ * s₀) < cs.length (s₀ * s₁) at hdesc; omega
  · have : cs.length s₁ = cs.length (s₀ * s₁) := congrArg cs.length heq; omega
  · have h1 : cs.minimalCosetRep J (s₁ * s₁⁻¹) = 1 := by
      rw [mul_inv_cancel]; exact (cs.isMinimalCosetRep_one J).minimalCosetRep_eq cs
    have h2 : cs.minimalCosetRep J ((s₀ * s₁) * s₁⁻¹) = 1 := by
      rw [mul_inv_cancel_right]
      refine (cs.eq_minimalCosetRep_iff.mpr ⟨cs.isMinimalCosetRep_one J, ?_⟩).symm
      rw [mul_one, cs.inv_simple]; exact cs.simple_mem_parabolic (Set.mem_singleton (0 : Fin 2))
    rw [h1, h2]

/-- **Erratum 2 counterexample (right-action composition vs. `w⁻¹` formula)**: on
`Equiv.Perm (Fin 3)`, if `φ(w)` acts by `u ↦ u * w⁻¹`, then composing in right-action
(left-to-right) order `(u)φ(w₁)φ(w₂) = (u * w₁⁻¹) * w₂⁻¹` fails to equal `(u)φ(w₁ * w₂) =
u * (w₁ * w₂)⁻¹` at `w₁ = (0 1)`, `w₂ = (1 2)`, `u = 1`. -/
theorem rightAction_inv_formula_not_hom_sym3 :
    let f : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) := fun w u ↦ u * w⁻¹
    let w₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let w₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    f w₂ (f w₁ 1) ≠ f (w₁ * w₂) 1 := by decide

/-- The Coxeter matrix of the finite reducible type `A₁ × A₁` on `Fin 2`. -/
def coxeterMatrixA1xA1 : CoxeterMatrix (Fin 2) where
  M := Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else 2
  isSymm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  diagonal i := by fin_cases i <;> decide
  off_diagonal i j hij := by fin_cases i <;> fin_cases j <;> simp_all

private noncomputable def a1xA1MulEquiv :
    coxeterMatrixA1xA1.Group ≃* Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) := by
  let cs0 := coxeterMatrixA1xA1.toCoxeterSystem
  let g : Fin 2 → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) :=
    fun i ↦ if i = 0 then (Equiv.swap 0 1, 1) else (1, Equiv.swap 0 1)
  have hlift : coxeterMatrixA1xA1.IsLiftable g := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide
  let φ := cs0.lift ⟨g, hlift⟩; let s0 := cs0.simple 0; let s1 := cs0.simple 1
  have hs00 : s0 * s0 = 1 := cs0.simple_mul_simple_self 0
  have hs11 : s1 * s1 = 1 := cs0.simple_mul_simple_self 1
  have hcomm : s1 * s0 = s0 * s1 := by
    have hpow : (s0 * s1) ^ 2 = 1 := cs0.simple_mul_simple_pow 0 1
    rw [pow_two] at hpow
    calc s1 * s0 = s1 * s0 * ((s0 * s1) * (s0 * s1)) := by rw [hpow, mul_one]
      _ = s1 * (s0 * s0) * (s1 * (s0 * s1)) := by group
      _ = (s1 * s1) * (s0 * s1) := by rw [hs00, mul_one, ← mul_assoc]
      _ = s0 * s1 := by rw [hs11, one_mul]
  let ψ : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) → coxeterMatrixA1xA1.Group :=
    fun p ↦ (if p.1 = 1 then 1 else s0) * (if p.2 = 1 then 1 else s1)
  have hφ0 : φ s0 = (Equiv.swap 0 1, 1) := cs0.lift_apply_simple _ 0
  have hφ1 : φ s1 = (1, Equiv.swap 0 1) := cs0.lift_apply_simple _ 1
  have hmem : ∀ x : coxeterMatrixA1xA1.Group, x = 1 ∨ x = s0 ∨ x = s1 ∨ x = s0 * s1 := fun x ↦ by
    induction x using cs0.simple_induction_left with
    | one => exact Or.inl rfl
    | mul_simple_left x i ih =>
      rcases fin2_cases i with rfl | rfl <;> rcases ih with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl (mul_one s0))
      · exact Or.inl hs00
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl (by rw [← mul_assoc, hs00, one_mul])))
      · exact Or.inr (Or.inr (Or.inl (mul_one s1)))
      · exact Or.inr (Or.inr (Or.inr hcomm))
      · exact Or.inl hs11
      · exact Or.inr (Or.inl (by rw [← mul_assoc, hcomm, mul_assoc, hs11, mul_one]))
  have hswap_ne : (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2)) ≠ 1 := by decide
  exact
    { toFun := φ, invFun := ψ, map_mul' := φ.map_mul
      left_inv := fun x ↦ by
        rcases hmem x with rfl | rfl | rfl | rfl <;> simp [ψ, map_mul, hφ0, hφ1, hswap_ne]
      right_inv := fun ⟨a, b⟩ ↦ by
        rcases perm_fin2_eq_one_or_swap a with rfl | rfl <;>
          rcases perm_fin2_eq_one_or_swap b with rfl | rfl <;>
          simp [ψ, map_mul, hφ0, hφ1, hswap_ne, Prod.mk_one_one] }

/-- The finite reducible Coxeter system of type `A₁ × A₁` on
`Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)`. -/
noncomputable def coxeterSystemA1xA1 :
    CoxeterSystem coxeterMatrixA1xA1 (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) :=
  coxeterMatrixA1xA1.toCoxeterSystem.map a1xA1MulEquiv

/-- **Erratum 3 counterexample (missing core-free hypothesis in Lemma 3.3 and Theorem 1.6)**: on the
finite reducible Coxeter group `A₁ × A₁ ≃ Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)` with `I = ∅`
and `J = {0}`, there exist Bruhat-refining total orders `ordI` and `ordJ` agreeing on `ʲW` such that
`parabolicPermHom cs I ordI` is a strong E-embedding, yet `parabolicPermHom cs J ordJ` is not
injective and hence not a strong E-embedding. -/
theorem parabolicPermHom_not_injective_A1xA1 :
    let cs := coxeterSystemA1xA1; let I : Set (Fin 2) := ∅; let J : Set (Fin 2) := {0}
    ∃ (instI : Fintype (MinimalRightCosets cs I)) (instJ : Fintype (MinimalRightCosets cs J))
      (ordI : LinearOrder (MinimalRightCosets cs I))
      (ordJ : LinearOrder (MinimalRightCosets cs J)),
      IsBruhatRefinement cs I ordI ∧ IsBruhatRefinement cs J ordJ ∧
        (∀ u v : MinimalRightCosets cs J,
          ordI.lt ⟨u.1, minimalRightCoset_anti cs (Set.empty_subset J) u.2⟩
            ⟨v.1, minimalRightCoset_anti cs (Set.empty_subset J) v.2⟩ ↔ ordJ.lt u v) ∧
        @IsStrongEEmbedding _ _ _ _ cs _ (@parabolicPermHom _ _ _ _ cs I instI ordI) ∧
        ¬ Function.Injective (@parabolicPermHom _ _ _ _ cs J instJ ordJ) ∧
        ¬ @IsStrongEEmbedding _ _ _ _ cs _ (@parabolicPermHom _ _ _ _ cs J instJ ordJ) := by
  classical
  let cs := coxeterSystemA1xA1; let I : Set (Fin 2) := ∅; let J : Set (Fin 2) := {0}
  let instI : Fintype (MinimalRightCosets cs I) := inferInstance
  let instJ : Fintype (MinimalRightCosets cs J) := inferInstance
  obtain ⟨ordI, hordI, honeI⟩ := exists_bruhatRefinement_linearOrder cs I
  let emb : MinimalRightCosets cs J → MinimalRightCosets cs I :=
    fun u ↦ ⟨u.1, minimalRightCoset_anti cs (Set.empty_subset J) u.2⟩
  have hemb_inj : Function.Injective emb := fun u v h ↦
    Subtype.ext (congrArg (Subtype.val : MinimalRightCosets cs I → _) h)
  let ordJ : LinearOrder (MinimalRightCosets cs J) := @LinearOrder.lift' _ _ ordI emb hemb_inj
  have hagree : ∀ u v : MinimalRightCosets cs J, ordI.lt (emb u) (emb v) ↔ ordJ.lt u v :=
    fun _ _ ↦ Iff.rfl
  have hordJ : IsBruhatRefinement cs J ordJ := fun u v huv hne ↦
    (hagree u v).mp (hordI (emb u) (emb v) huv (hemb_inj.ne hne))
  have hcoreI : (cs.parabolic I).normalCore = ⊥ := by
    rw [show I = ∅ from rfl, cs.parabolic_empty]
    exact le_antisymm (Subgroup.normalCore_le ⊥) bot_le
  have hstrongI := (isStrongEEmbedding_parabolicPermHom_iff cs I ordI hcoreI honeI).mpr hordI
  have hcoreJ_ne : (cs.parabolic J).normalCore ≠ ⊥ := by
    intro hbot
    have hs0_mem : cs.simple (0 : Fin 2) ∈ (cs.parabolic J).normalCore := fun g ↦ by
      have hcomm : g * cs.simple (0 : Fin 2) * g⁻¹ = cs.simple (0 : Fin 2) := by
        rcases g with ⟨g1, g2⟩; rcases cs.simple (0 : Fin 2) with ⟨s1, s2⟩
        rcases perm_fin2_eq_one_or_swap g1 with rfl | rfl <;>
          rcases perm_fin2_eq_one_or_swap g2 with rfl | rfl <;>
          rcases perm_fin2_eq_one_or_swap s1 with rfl | rfl <;>
          rcases perm_fin2_eq_one_or_swap s2 with rfl | rfl <;> decide
      rw [hcomm]; exact cs.simple_mem_parabolic (Set.mem_singleton (0 : Fin 2))
    rw [hbot, Subgroup.mem_bot] at hs0_mem
    have hlen := cs.length_simple (0 : Fin 2); rw [hs0_mem, cs.length_one] at hlen; omega
  have hnot_inj : ¬ Function.Injective (parabolicPermHom cs J ordJ) :=
    (parabolicPermHom_injective_iff_normalCore_eq_bot cs J ordJ).not.mpr hcoreJ_ne
  exact ⟨instI, instJ, ordI, ordJ, hordI, hordJ, hagree, hstrongI, hnot_inj, fun h ↦ hnot_inj h.1⟩

end ErrataCounterexamples

end Papers.arxiv_2407_07975
