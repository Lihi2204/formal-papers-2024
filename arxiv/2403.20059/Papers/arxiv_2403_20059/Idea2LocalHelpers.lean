module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Perm

/-!
# Difference Distribution Tables, Differential Uniformity, APN Maps, and Affine Equivalence

This module develops the algebraic and combinatorial theory of difference distribution tables
(DDTs), differential uniformity, almost perfect nonlinear (APN) maps, and affine equivalence over
general additive groups and modules (Nyberg 1993; Carlet 2021):

1. **DDTs, differential uniformity, and APN maps**: `BooleanFunction.ddtEntry`, zero-shift and
   translation/negation symmetries, `BooleanFunction.ddtEntry_eq_card_filter`,
   `BooleanFunction.sum_ddtEntry`, symmetric sum formulas over exponent-$2$ codomains,
   `BooleanFunction.differentialUniformity` (bounds, attainment, `Finset.sup`), and
   `BooleanFunction.IsAPN`.
2. **Exponent-$2$ parity, $2 \le \delta_f$, and missing value $|G| - 2$**:
   `BooleanFunction.even_ddtEntry_of_add_self_eq_zero`, `BooleanFunction.even_ddtEntry_zmod2`,
   `BooleanFunction.even_differentialUniformity_zmod2`,
   `BooleanFunction.two_le_differentialUniformity_of_nontrivial`,
   `BooleanFunction.sum_univ_eq_zero_of_four_le_card`,
   `BooleanFunction.ddtEntry_ne_card_sub_two_of_bijective`,
   `BooleanFunction.differentialUniformity_ne_card_sub_two_of_bijective`, and
   `BooleanFunction.not_isAPN_of_bijective_of_card_eq_four`.
3. **Additive isomorphism conjugation and affine equivalence**:
   `BooleanFunction.ddtEntry_addEquiv_conj`, `BooleanFunction.differentialUniformity_addEquiv_conj`,
   `BooleanFunction.AreAffineEquivalent`, `BooleanFunction.ddtEntry_comp_affineEquiv`,
   `BooleanFunction.differentialUniformity_comp_affineEquiv`,
   `BooleanFunction.AreAffineEquivalent.differentialUniformity_eq`, and sharpness counterexamples
   (`BooleanFunction.ddtEntry_vaddConst_ne_apply_of_ne_zero`,
   `BooleanFunction.exists_affineEquiv_ddtEntry_ne_without_linear`).
4. **Extremal benchmarks, Gold cube APN permutation, and hypothesis sharpness**:
   `BooleanFunction.differentialUniformity_id`, non-abelian failure on
   `Additive (Equiv.Perm (Fin 3))`, `BooleanFunction.ddtEntry_id_zmod2_one_zero`,
   `BooleanFunction.andProjFin2`, and `BooleanFunction.goldCubeFin3` on `Fin 3 → ZMod 2`.

## Main declarations

- `BooleanFunction.ddtEntry`, `BooleanFunction.differentialUniformity`, `BooleanFunction.IsAPN`,
  `BooleanFunction.AreAffineEquivalent`, `BooleanFunction.ddtEntry_eq_card_filter`,
  `BooleanFunction.sum_ddtEntry`, `BooleanFunction.ddtEntry_eq_card_add_of_add_self_eq_zero`,
  `BooleanFunction.ddtEntry_eq_card_add_zmod2`, `BooleanFunction.ddtEntry_eq_card_filter_add_zmod2`.
- `BooleanFunction.ddtEntry_le_differentialUniformity`,
  `BooleanFunction.differentialUniformity_le_card`, `BooleanFunction.differentialUniformity_le_iff`,
  `BooleanFunction.exists_ddtEntry_eq_differentialUniformity`,
  `BooleanFunction.differentialUniformity_eq_finset_sup`.
- `BooleanFunction.even_ddtEntry_of_add_self_eq_zero`, `BooleanFunction.even_ddtEntry_zmod2`,
  `BooleanFunction.even_differentialUniformity_zmod2`,
  `BooleanFunction.two_le_differentialUniformity_of_nontrivial`,
  `BooleanFunction.ddtEntry_ne_card_sub_two_of_bijective`,
  `BooleanFunction.differentialUniformity_ne_card_sub_two_of_bijective`.
- `BooleanFunction.ddtEntry_addEquiv_conj`, `BooleanFunction.differentialUniformity_addEquiv_conj`,
  `BooleanFunction.ddtEntry_comp_affineEquiv`,
  `BooleanFunction.differentialUniformity_comp_affineEquiv`,
  `BooleanFunction.AreAffineEquivalent.differentialUniformity_eq`,
  `BooleanFunction.ddtEntry_vaddConst_ne_apply_of_ne_zero`.
- `BooleanFunction.differentialUniformity_id`, `BooleanFunction.goldCubeFin3`,
  `BooleanFunction.bijective_goldCubeFin3`, `BooleanFunction.differentialUniformity_goldCubeFin3`,
  `BooleanFunction.isAPN_goldCubeFin3`, `BooleanFunction.differentialUniformity_id_fin3_zmod2`.

## Source correspondence

`PaperLib/Combinatorics/BooleanFunction/DifferentialUniformity`:

- `\label{sec:diff_unif_overview}`,
  `\label{prop:diff_unif_exp_two_add}`: `ddtEntry`, `differentialUniformity`,
  `differentialUniformity_const_add`, `IsAPN`, and their row-sum, supremum, attainment, and
  exponent-$2$ APIs.
- `\label{subsec:diff_unif_parity_gap}`, `\label{cor:diff_unif_no_apn_perm_four}`:
  `exists_transversal_of_involutive`, `sum_over_transversal`,
  `even_ddtEntry_of_add_self_eq_zero`, `even_ddtEntry_zmod2`, `even_differentialUniformity_zmod2`,
  `two_le_differentialUniformity_of_nontrivial`, `four_dvd_card_of_four_le_card`,
  `sum_univ_eq_zero_of_four_le_card`, `ddtEntry_ne_card_sub_two_of_bijective`,
  `differentialUniformity_ne_card_sub_two_of_bijective`, `not_isAPN_of_bijective_of_card_eq_four`.
- `\label{subsec:diff_unif_affine_equiv}`,
  `\label{rem:diff_unif_ea_remark}`: `ddtEntry_addEquiv_conj`,
  `differentialUniformity_addEquiv_conj`, `AreAffineEquivalent`, `areAffineEquivalent_iff`,
  `ddtEntry_comp_affineEquiv`, `differentialUniformity_comp_affineEquiv`,
  `differentialUniformity_affineEquiv`, `ddtEntry_vaddConst_ne_apply_of_ne_zero`,
  `exists_affineEquiv_ddtEntry_ne_without_linear`.
- `\label{subsec:diff_unif_benchmarks}`, `\label{ex:diff_unif_gold_cube_table}`:
  `differentialUniformity_id`, `differentialUniformity_id_additive_perm_fin3_eq_three`,
  `differentialUniformity_id_additive_perm_fin3_ne_card`, `ddtEntry_id_zmod2_one_zero`,
  `andProjFin2`, `andProjFin2_def`, `andProjFin2_apply_zero`, `andProjFin2_apply_one`,
  `goldCubeFin3`, `bijective_goldCubeFin3`, `differentialUniformity_goldCubeFin3`,
  `isAPN_goldCubeFin3`, `differentialUniformity_id_fin3_zmod2`, `not_isAPN_id_fin3_zmod2`.

## Formalization Notes

None.
-/

noncomputable section

namespace Papers.arxiv_2403_20059

public section

open scoped Affine

namespace BooleanFunction

/-! ### Difference Distribution Tables, Differential Uniformity, and APN Maps -/

section AddGroup

variable {G H : Type*} [AddGroup G] [AddGroup H]

/-- Entry `(a, b)` of the difference distribution table (DDT) of `f : G → H`, defined as the
natural cardinality of `{x : G // f (x + a) - f x = b}`. -/
noncomputable def ddtEntry (f : G → H) (a : G) (b : H) : ℕ :=
  Nat.card {x : G // f (x + a) - f x = b}

theorem ddtEntry_def (f : G → H) (a : G) (b : H) :
    ddtEntry f a b = Nat.card {x : G // f (x + a) - f x = b} := by rw [ddtEntry]

/-- At shift `a = 0` and output difference `b = 0`, `ddtEntry f 0 0` equals `Nat.card G`. -/
@[simp, grind =]
theorem ddtEntry_zero_left_zero (f : G → H) : ddtEntry f 0 0 = Nat.card G := by
  rw [ddtEntry_def]; exact Nat.card_congr (Equiv.subtypeUnivEquiv fun x ↦ by simp)

/-- At shift `a = 0` and any nonzero output difference `b ≠ 0`, `ddtEntry f 0 b` vanishes. -/
@[simp, grind =]
theorem ddtEntry_zero_left_of_ne (f : G → H) {b : H} (hb : b ≠ 0) : ddtEntry f 0 b = 0 := by
  rw [ddtEntry_def]
  exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨x, hx⟩ ↦ hb (by simpa using hx.symm)⟩)

/-- Complete evaluation of row `a = 0` of the difference distribution table. -/
theorem ddtEntry_zero_left [DecidableEq H] (f : G → H) (b : H) :
    ddtEntry f 0 b = if b = 0 then Nat.card G else 0 := by
  split_ifs with hb
  · subst hb; exact ddtEntry_zero_left_zero f
  · exact ddtEntry_zero_left_of_ne f hb

/-- Right-translating output values of `f` by `c` leaves every DDT entry unchanged. -/
@[simp]
theorem ddtEntry_add_const (f : G → H) (c : H) (a : G) (b : H) :
    ddtEntry (fun x ↦ f x + c) a b = ddtEntry f a b := by
  simp only [ddtEntry_def, add_sub_add_right_eq_sub]

/-- Every DDT entry on a finite domain `G` is bounded above by `Nat.card G`. -/
theorem ddtEntry_le_card [Finite G] (f : G → H) (a : G) (b : H) :
    ddtEntry f a b ≤ Nat.card G :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- Computable `Finset.filter` formula for `ddtEntry`. -/
theorem ddtEntry_eq_card_filter [Fintype G] [DecidableEq H] (f : G → H) (a : G) (b : H) :
    ddtEntry f a b = (Finset.univ.filter fun x : G ↦ f (x + a) - f x = b).card := by
  rw [ddtEntry_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Fiberwise row-sum identity: summing `ddtEntry f a b` over `b : H` gives `Fintype.card G`. -/
theorem sum_ddtEntry [Fintype G] [Fintype H] (f : G → H) (a : G) :
    ∑ b : H, ddtEntry f a b = Fintype.card G := by
  classical
  simp_rw [ddtEntry_eq_card_filter]
  simpa using (Finset.card_eq_sum_card_fiberwise
    (f := fun x : G ↦ f (x + a) - f x) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)).symm

/-- `Nat.card` companion to `sum_ddtEntry` for finite groups `G` and `H`. -/
theorem sum_ddtEntry_eq_natCard [Finite G] [Fintype H] (f : G → H) (a : G) :
    ∑ b : H, ddtEntry f a b = Nat.card G := by
  cases nonempty_fintype G; rw [sum_ddtEntry, Nat.card_eq_fintype_card]

/-- The differential uniformity $\delta_f$ of `f : G → H`, defined as the supremum of
`ddtEntry f a b` over all nonzero shifts `a : G` (`a ≠ 0`) and output differences `b : H`. -/
noncomputable def differentialUniformity (f : G → H) : ℕ :=
  ⨆ (a : {a : G // a ≠ 0}) (b : H), ddtEntry f a.1 b

theorem differentialUniformity_def (f : G → H) :
    differentialUniformity f = ⨆ (a : {a : G // a ≠ 0}) (b : H), ddtEntry f a.1 b := by
  rw [differentialUniformity]

/-- On a subsingleton domain `G`, `differentialUniformity f = 0`. -/
@[simp, grind =]
theorem differentialUniformity_subsingleton [Subsingleton G] (f : G → H) :
    differentialUniformity f = 0 := by
  rw [differentialUniformity_def]
  have hEmpty : IsEmpty {a : G // a ≠ 0} := ⟨fun ⟨a, ha⟩ ↦ ha (Subsingleton.elim a 0)⟩
  simp

/-- Right-translating output values of `f` by `c` preserves differential uniformity. -/
@[simp]
theorem differentialUniformity_add_const (f : G → H) (c : H) :
    differentialUniformity (fun x ↦ f x + c) = differentialUniformity f := by
  simp only [differentialUniformity_def, ddtEntry_add_const]

private lemma bddAbove_ddtEntry_right [Finite G] (f : G → H) (a : G) :
    BddAbove (Set.range fun b : H ↦ ddtEntry f a b) :=
  ⟨Nat.card G, by rintro _ ⟨b, rfl⟩; exact ddtEntry_le_card f a b⟩

private lemma iSup_ddtEntry_right_le_card [Finite G] (f : G → H) (a : G) :
    (⨆ b : H, ddtEntry f a b) ≤ Nat.card G := ciSup_le fun b ↦ ddtEntry_le_card f a b

private lemma bddAbove_iSup_ddtEntry [Finite G] (f : G → H) :
    BddAbove (Set.range fun a : {a : G // a ≠ 0} ↦ ⨆ b : H, ddtEntry f a.1 b) :=
  ⟨Nat.card G, by rintro _ ⟨a, rfl⟩; exact iSup_ddtEntry_right_le_card f a.1⟩

/-- When `G` is finite, every nontrivial DDT entry (`a ≠ 0`) is bounded above by
`differentialUniformity f`. -/
theorem ddtEntry_le_differentialUniformity [Finite G] {f : G → H} {a : G} (ha : a ≠ 0) (b : H) :
    ddtEntry f a b ≤ differentialUniformity f := by
  rw [differentialUniformity_def]
  exact (le_ciSup (bddAbove_ddtEntry_right f a) b).trans
    (le_ciSup (bddAbove_iSup_ddtEntry f) ⟨a, ha⟩)

/-- When `G` is finite, `differentialUniformity f` is bounded above by `Nat.card G`. -/
theorem differentialUniformity_le_card [Finite G] (f : G → H) :
    differentialUniformity f ≤ Nat.card G := by
  rw [differentialUniformity_def]
  rcases isEmpty_or_nonempty {a : G // a ≠ 0} with _ | _
  · simp
  · exact ciSup_le fun a ↦ iSup_ddtEntry_right_le_card f a.1

/-- Universal upper-bound characterization of `differentialUniformity f` when `G` is finite. -/
theorem differentialUniformity_le_iff [Finite G] {f : G → H} {k : ℕ} :
    differentialUniformity f ≤ k ↔ ∀ a : G, a ≠ 0 → ∀ b : H, ddtEntry f a b ≤ k := by
  refine ⟨fun hk a ha b ↦ (ddtEntry_le_differentialUniformity ha b).trans hk, fun hk ↦ ?_⟩
  rw [differentialUniformity_def]
  rcases isEmpty_or_nonempty {a : G // a ≠ 0} with _ | _
  · simp
  · exact ciSup_le fun a ↦ ciSup_le fun b ↦ hk a.1 a.2 b

/-- Attainment of `differentialUniformity f`: on any finite nontrivial additive group `G`, some
`a ≠ 0` and `b : H` satisfy `ddtEntry f a b = differentialUniformity f` (even if `H` is infinite).
-/
theorem exists_ddtEntry_eq_differentialUniformity [Finite G] [Nontrivial G] (f : G → H) :
    ∃ a : G, a ≠ 0 ∧ ∃ b : H, ddtEntry f a b = differentialUniformity f := by
  let S : Set ℕ := {n : ℕ | ∃ a : G, a ≠ 0 ∧ ∃ b : H, ddtEntry f a b = n}
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : G)
  have hne : S.Nonempty := ⟨ddtEntry f a₀ 0, a₀, ha₀, 0, rfl⟩
  have hbdd : BddAbove S := ⟨Nat.card G, by rintro _ ⟨a, _, b, rfl⟩; exact ddtEntry_le_card f a b⟩
  obtain ⟨a, ha, b, hab⟩ := Nat.sSup_mem hne hbdd
  refine ⟨a, ha, b, le_antisymm (ddtEntry_le_differentialUniformity ha b) ?_⟩
  rw [hab, differentialUniformity_le_iff]
  exact fun a' ha' b' ↦ le_csSup hbdd ⟨a', ha', b', rfl⟩

/-- Computable `Finset.sup` representation of `differentialUniformity f` over finite groups. -/
theorem differentialUniformity_eq_finset_sup [Fintype G] [Fintype H] [DecidableEq G]
    (f : G → H) :
    differentialUniformity f =
      ((Finset.univ.erase 0) ×ˢ (Finset.univ : Finset H)).sup (fun p ↦ ddtEntry f p.1 p.2) := by
  apply le_antisymm
  · rw [differentialUniformity_le_iff]
    intro a ha b
    have hmem : (a, b) ∈ (Finset.univ.erase (0 : G)) ×ˢ (Finset.univ : Finset H) :=
      Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩, Finset.mem_univ b⟩
    exact Finset.le_sup (f := fun p : G × H ↦ ddtEntry f p.1 p.2) hmem
  · refine Finset.sup_le fun p hp ↦ ?_
    have ha : p.1 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1
    exact ddtEntry_le_differentialUniformity ha p.2

/-- A map `f : G → H` is almost perfect nonlinear (`IsAPN f`) if `differentialUniformity f ≤ 2`. -/
def IsAPN (f : G → H) : Prop := differentialUniformity f ≤ 2

theorem isAPN_def (f : G → H) : IsAPN f = (differentialUniformity f ≤ 2) := by rw [IsAPN]

@[simp, grind =]
theorem isAPN_iff {f : G → H} : IsAPN f ↔ differentialUniformity f ≤ 2 := Iff.rfl

/-- Pointwise DDT characterization of `IsAPN f` when `G` is finite. -/
theorem isAPN_iff_forall_ddtEntry_le_two [Finite G] {f : G → H} :
    IsAPN f ↔ ∀ a : G, a ≠ 0 → ∀ b : H, ddtEntry f a b ≤ 2 := by
  rw [isAPN_iff, differentialUniformity_le_iff]

/-- Every map out of a subsingleton additive group is vacuously APN. -/
theorem isAPN_subsingleton [Subsingleton G] (f : G → H) : IsAPN f := by simp [IsAPN]

end AddGroup

section CommAndExponentTwo

/-- Negating the shift in an abelian domain `G` negates the output difference in the DDT. -/
theorem ddtEntry_neg_left {G H : Type*} [AddCommGroup G] [AddGroup H]
    (f : G → H) (a : G) (b : H) :
    ddtEntry f (-a) b = ddtEntry f a (-b) := by
  rw [ddtEntry_def, ddtEntry_def]
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x - a, ?_⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨u + a, ?_⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (sub_add_cancel x a)
      right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (add_sub_cancel_right u a) }
  · rw [sub_add_cancel, ← neg_sub, sub_eq_add_neg x a, hx]
  · rw [add_neg_cancel_right, ← neg_sub, hu, neg_neg]

/-- Left-translating output values of `f` by `c` in an abelian codomain preserves `ddtEntry`. -/
@[simp]
theorem ddtEntry_const_add {G H : Type*} [AddGroup G] [AddCommGroup H]
    (f : G → H) (c : H) (a : G) (b : H) :
    ddtEntry (fun x ↦ c + f x) a b = ddtEntry f a b := by simp [add_comm c]

/-- Left-translating output values of `f` by `c` in an abelian codomain preserves differential
uniformity. -/
@[simp]
theorem differentialUniformity_const_add {G H : Type*} [AddGroup G] [AddCommGroup H]
    (f : G → H) (c : H) :
    differentialUniformity (fun x ↦ c + f x) = differentialUniformity f := by
  simp only [differentialUniformity_def, ddtEntry_const_add]

private lemma neg_eq_self_of_add_self_eq_zero {H : Type*} [AddGroup H] {y : H}
    (hy : y + y = 0) : -y = y := neg_eq_iff_add_eq_zero.mpr hy

private lemma zmod2_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (y : M) :
    y + y = 0 := by
  have h1 : (1 : ZMod 2) + 1 = 0 := by decide
  calc
    y + y = (1 : ZMod 2) • y + (1 : ZMod 2) • y := by simp
    _ = ((1 : ZMod 2) + 1) • y := (add_smul 1 1 y).symm
    _ = 0 := by rw [h1, zero_smul]

/-- When `∀ y : H, y + y = 0`, `ddtEntry` counts solutions to `f x + f (x + a) = b`. -/
theorem ddtEntry_eq_card_add_of_add_self_eq_zero {G H : Type*} [AddGroup G] [AddCommGroup H]
    (hH : ∀ y : H, y + y = 0) (f : G → H) (a : G) (b : H) :
    ddtEntry f a b = Nat.card {x : G // f x + f (x + a) = b} := by
  rw [ddtEntry_def]; refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  rw [sub_eq_add_neg, neg_eq_self_of_add_self_eq_zero (hH (f x)), add_comm]

/-- Over any `(ZMod 2)`-module `H`, `ddtEntry f a b` counts solutions to `f x + f (x + a) = b`. -/
theorem ddtEntry_eq_card_add_zmod2 {G H : Type*} [AddGroup G] [AddCommGroup H] [Module (ZMod 2) H]
    (f : G → H) (a : G) (b : H) :
    ddtEntry f a b = Nat.card {x : G // f x + f (x + a) = b} :=
  ddtEntry_eq_card_add_of_add_self_eq_zero zmod2_add_self f a b

/-- Computable `Finset.filter` version of `ddtEntry_eq_card_add_zmod2`. -/
theorem ddtEntry_eq_card_filter_add_zmod2 {G H : Type*} [AddGroup G] [AddCommGroup H]
    [Module (ZMod 2) H] [Fintype G] [DecidableEq H] (f : G → H) (a : G) (b : H) :
    ddtEntry f a b = (Finset.univ.filter fun x : G ↦ f x + f (x + a) = b).card := by
  rw [ddtEntry_eq_card_add_zmod2, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-! ### Exponent-$2$ Parity, the Lower Bound $2 \le \delta_f$, and Missing Value $|G| - 2$ -/

/-- Any finite set `s` equipped with a fixed-point-free involution `τ` admits a transversal
`t ⊆ s` partitioning `s` as the disjoint union `t ⊔ t.image τ`, with `s.card = 2 * t.card`. -/
theorem exists_transversal_of_involutive {α : Type*} [DecidableEq α] (s : Finset α)
    (τ : α → α) (hinv : ∀ x ∈ s, τ (τ x) = x) (hmem : ∀ x ∈ s, τ x ∈ s)
    (hne : ∀ x ∈ s, τ x ≠ x) :
    ∃ t : Finset α, t ⊆ s ∧ Disjoint t (t.image τ) ∧ s = t ∪ t.image τ ∧
      s.card = 2 * t.card := by
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨∅, Finset.Subset.refl _, Finset.disjoint_empty_left _, by simp,
        by simpa using hcard.symm⟩
    · have hy₀ : τ x₀ ∈ s := hmem x₀ hx₀
      have hxy : τ x₀ ≠ x₀ := hne x₀ hx₀
      have hyx : τ (τ x₀) = x₀ := hinv x₀ hx₀
      let s' := (s.erase x₀).erase (τ x₀)
      have hs'_card : s'.card + 2 = n := by
        have h1 : (s.erase x₀).card + 1 = s.card := Finset.card_erase_add_one hx₀
        have h2 : s'.card + 1 = (s.erase x₀).card :=
          Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hxy, hy₀⟩)
        omega
      have hs'_sub : s' ⊆ s :=
        (Finset.erase_subset (τ x₀) (s.erase x₀)).trans (Finset.erase_subset x₀ s)
      have hmem' : ∀ z ∈ s', τ z ∈ s' := by
        intro z hz
        have hzs : z ∈ s := hs'_sub hz
        have hzy : z ≠ τ x₀ := (Finset.mem_erase.mp hz).1
        have hzx : z ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
        refine Finset.mem_erase.mpr ⟨fun h ↦ hzx (by rw [← hinv z hzs, h, hyx]),
          Finset.mem_erase.mpr ⟨fun h ↦ hzy (by rw [← hinv z hzs, h]), hmem z hzs⟩⟩
      obtain ⟨t', ht'sub, hdisj', hs'eq, hs'2⟩ :=
        ih s'.card (by omega) s' (fun z hz ↦ hinv z (hs'_sub hz)) hmem'
          (fun z hz ↦ hne z (hs'_sub hz)) rfl
      have hx₀_not_s' : x₀ ∉ s' := by simp [s']
      have hy₀_not_s' : τ x₀ ∉ s' := by simp [s']
      have hx₀_not_t' : x₀ ∉ t' := fun h ↦ hx₀_not_s' (ht'sub h)
      have hy₀_not_t' : τ x₀ ∉ t' := fun h ↦ hy₀_not_s' (ht'sub h)
      have hx₀_not_img : x₀ ∉ t'.image τ := by
        rw [Finset.mem_image]; rintro ⟨z, hz, htz⟩
        exact hx₀_not_s' (htz ▸ hmem' z (ht'sub hz))
      refine ⟨insert x₀ t', Finset.insert_subset_iff.mpr ⟨hx₀, ht'sub.trans hs'_sub⟩, ?_, ?_, ?_⟩
      · rw [Finset.image_insert]
        exact Finset.disjoint_insert_left.mpr ⟨by simp [hxy.symm, hx₀_not_img],
          Finset.disjoint_insert_right.mpr ⟨hy₀_not_t', hdisj'⟩⟩
      · ext z
        by_cases hzx : z = x₀
        · subst hzx; simp [hx₀]
        · by_cases hzy : z = τ x₀
          · subst hzy; simp [hy₀]
          · have hz_iff : z ∈ s' ↔ z ∈ s := by simp [s', hzx, hzy]
            rw [← hz_iff, hs'eq]; simp [hzx, hzy]
      · rw [Finset.card_insert_of_notMem hx₀_not_t']; omega

/-- Pairwise sum decomposition over an involution transversal `s = t ⊔ t.image τ`. -/
theorem sum_over_transversal {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {s t : Finset α} {τ : α → α} (hsub : t ⊆ s) (hinv : ∀ x ∈ s, τ (τ x) = x)
    (hdisj : Disjoint t (t.image τ)) (hunion : s = t ∪ t.image τ) (g : α → M) :
    ∑ x ∈ s, g x = ∑ x ∈ t, (g x + g (τ x)) := by
  have hinj : Set.InjOn τ t := fun u hu v hv huv ↦ by rw [← hinv u (hsub hu), huv, hinv v (hsub hv)]
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]

/-- If `a ≠ 0` satisfies `a + a = 0` in a finite abelian group `G` and `∀ y : H, y + y = 0`, then
`ddtEntry f a b` is even for all `b : H`. -/
theorem even_ddtEntry_of_add_self_eq_zero {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Finite G] (f : G → H) {a : G} (ha : a ≠ 0) (ha2 : a + a = 0) (hH : ∀ y : H, y + y = 0)
    (b : H) : Even (ddtEntry f a b) := by
  classical
  cases nonempty_fintype G; rw [ddtEntry_eq_card_filter]
  let s := Finset.univ.filter fun x : G ↦ f (x + a) - f x = b
  change Even s.card
  obtain ⟨t, -, -, -, hcard⟩ := exists_transversal_of_involutive s (fun x ↦ x + a)
    (fun x _ ↦ by rw [add_assoc, ha2, add_zero])
    (fun x hx ↦ by
      rw [Finset.mem_filter] at hx ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      rw [add_assoc, ha2, add_zero, ← neg_sub,
        neg_eq_self_of_add_self_eq_zero (hH (f (x + a) - f x)), hx.2])
    (fun _ _ hxa ↦ ha (by simpa using hxa))
  rw [hcard]; exact even_two_mul t.card

/-- When `G` is finite and both `G` and `H` satisfy `z + z = 0`, `differentialUniformity f` is
even. -/
theorem even_differentialUniformity_of_add_self_eq_zero {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] [Finite G] (hG : ∀ x : G, x + x = 0) (hH : ∀ y : H, y + y = 0) (f : G → H) :
    Even (differentialUniformity f) := by
  rcases subsingleton_or_nontrivial G with _ | _
  · simp
  · obtain ⟨a, ha, b, hab⟩ := exists_ddtEntry_eq_differentialUniformity f
    exact hab ▸ even_ddtEntry_of_add_self_eq_zero f ha (hG a) hH b

/-- When `G` is finite and nontrivial and both `G` and `H` satisfy `z + z = 0`, every map
`f : G → H` satisfies `2 ≤ differentialUniformity f`. -/
theorem two_le_differentialUniformity_of_add_self_eq_zero {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] [Finite G] [Nontrivial G] (hG : ∀ x : G, x + x = 0)
    (hH : ∀ y : H, y + y = 0) (f : G → H) : 2 ≤ differentialUniformity f := by
  obtain ⟨a, ha⟩ := exists_ne (0 : G)
  let b := f (0 + a) - f 0
  have hpos : 1 ≤ ddtEntry f a b := by
    rw [ddtEntry_def]; exact Nat.card_pos_iff.mpr ⟨⟨⟨0, rfl⟩⟩, inferInstance⟩
  obtain ⟨k, hk⟩ := even_ddtEntry_of_add_self_eq_zero f ha (hG a) hH b
  exact (show 2 ≤ ddtEntry f a b by omega).trans (ddtEntry_le_differentialUniformity ha b)

section ZMod2Module

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Module (ZMod 2) G] [Module (ZMod 2) H]

/-- Over finite `(ZMod 2)`-modules, every nontrivial DDT entry (`a ≠ 0`) is even. -/
theorem even_ddtEntry_zmod2 [Finite G] (f : G → H) {a : G} (ha : a ≠ 0) (b : H) :
    Even (ddtEntry f a b) :=
  even_ddtEntry_of_add_self_eq_zero f ha (zmod2_add_self a) zmod2_add_self b

/-- Over `(ZMod 2)`-modules with `G` finite, `differentialUniformity f` is even. -/
theorem even_differentialUniformity_zmod2 [Finite G] (f : G → H) :
    Even (differentialUniformity f) :=
  even_differentialUniformity_of_add_self_eq_zero zmod2_add_self zmod2_add_self f

/-- Universal APN lower bound: on a finite nontrivial `(ZMod 2)`-module, `2 ≤ δ_f`. -/
theorem two_le_differentialUniformity_of_nontrivial [Finite G] [Nontrivial G] (f : G → H) :
    2 ≤ differentialUniformity f :=
  two_le_differentialUniformity_of_add_self_eq_zero zmod2_add_self zmod2_add_self f

/-- On a finite nontrivial `(ZMod 2)`-module `G`, `IsAPN f ↔ differentialUniformity f = 2`. -/
theorem isAPN_iff_differentialUniformity_eq_two [Finite G] [Nontrivial G] {f : G → H} :
    IsAPN f ↔ differentialUniformity f = 2 := by
  have h2 := two_le_differentialUniformity_of_nontrivial f; rw [isAPN_iff]; omega

end ZMod2Module

section MissingCardSubTwo

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]

private lemma nsmul_eq_zero_of_even (v : G) {k : ℕ} (hk : Even k) : k • v = 0 := by
  rcases hk with ⟨m, rfl⟩
  rw [← two_mul, mul_comm, mul_nsmul, two_nsmul, zmod2_add_self]

private lemma nsmul_eq_self_of_odd (v : G) {k : ℕ} (hk : Odd k) : k • v = v := by
  rcases hk with ⟨m, rfl⟩
  rw [add_nsmul, one_nsmul, nsmul_eq_zero_of_even v ⟨m, two_mul m⟩, zero_add]

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

/-- Every finite `(ZMod 2)`-vector space `G` with `4 ≤ Nat.card G` has cardinality divisible by
$4$. -/
theorem four_dvd_card_of_four_le_card [Finite G] (hcard : 4 ≤ Nat.card G) :
    4 ∣ Nat.card G := by
  classical
  cases nonempty_fintype G
  have hcard' : 4 ≤ Fintype.card G := by simpa [Nat.card_eq_fintype_card] using hcard
  have hNontriv : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : G)
  have hpair_lt : ({0, v} : Finset G).card < (Finset.univ : Finset G).card := by
    have hle : ({0, v} : Finset G).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ]; omega
  obtain ⟨w, -, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hpair_lt
  have hw0 : w ≠ 0 := fun h ↦ hw_not (by simp [h])
  have hvw : w ≠ v := fun h ↦ hw_not (by simp [h])
  let ψ : ZMod 2 × ZMod 2 →+ G :=
    { toFun := fun p ↦ p.1 • v + p.2 • w
      map_zero' := by simp
      map_add' := fun p q ↦ by simp [add_smul, add_add_add_comm] }
  have hinj : Function.Injective ψ := by
    intro p q hpq
    have hker : (p.1 - q.1) • v + (p.2 - q.2) • w = 0 := by
      have hsub := sub_eq_zero.mpr hpq
      simpa [ψ, sub_smul, sub_add_sub_comm] using hsub
    rcases zmod2_eq_zero_or_one (p.1 - q.1) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (p.2 - q.2) with h2 | h2
    · exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
    · rw [h1, h2, zero_smul, one_smul, zero_add] at hker; exact False.elim (hw0 hker)
    · rw [h1, h2, one_smul, zero_smul, add_zero] at hker; exact False.elim (hv hker)
    · rw [h1, h2, one_smul, one_smul] at hker
      exact False.elim (hvw (neg_eq_self_of_add_self_eq_zero (zmod2_add_self v) ▸
        eq_neg_of_add_eq_zero_right hker))
  have hcardK : Nat.card ψ.range = 4 := by
    have heq : Nat.card ψ.range = Nat.card (ZMod 2 × ZMod 2) :=
      (Nat.card_congr (Equiv.ofInjective ψ hinj)).symm
    have h4 : Nat.card (ZMod 2 × ZMod 2) = 4 := by rw [Nat.card_eq_fintype_card]; decide
    exact heq.trans h4
  rw [← hcardK]; exact AddSubgroup.card_addSubgroup_dvd_card ψ.range

/-- In any finite `(ZMod 2)`-vector space `G` with `4 ≤ Nat.card G`, `∑ x : G, x = 0`. -/
theorem sum_univ_eq_zero_of_four_le_card [Fintype G] (hcard : 4 ≤ Nat.card G) :
    ∑ x : G, x = 0 := by
  classical
  obtain ⟨m, hm⟩ := four_dvd_card_of_four_le_card hcard
  have hcard' : Fintype.card G = 4 * m := by rwa [← Nat.card_eq_fintype_card]
  have hNontriv : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : G)
  have hinv : ∀ x ∈ (Finset.univ : Finset G), (x + v) + v = x :=
    fun x _ ↦ by rw [add_assoc, zmod2_add_self, add_zero]
  obtain ⟨t, hsub, hdisj, hunion, htcard⟩ :=
    exists_transversal_of_involutive (Finset.univ : Finset G) (fun x ↦ x + v) hinv
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ hxv ↦ hv (by simpa using hxv))
  rw [sum_over_transversal hsub hinv hdisj hunion (fun x ↦ x)]
  simp_rw [show ∀ x : G, x + (x + v) = v from fun x ↦ by
    rw [← add_assoc, zmod2_add_self, zero_add], Finset.sum_const]
  exact nsmul_eq_zero_of_even v ⟨m, by rw [Finset.card_univ, hcard'] at htcard; omega⟩

/-- No bijection `f : G → G` on a finite `(ZMod 2)`-vector space of cardinality `4 ≤ Nat.card G`
can have a nontrivial DDT entry equal to `Nat.card G - 2`. -/
theorem ddtEntry_ne_card_sub_two_of_bijective [Finite G] {f : G → G}
    (hf : Function.Bijective f) (hcard : 4 ≤ Nat.card G) {a : G} (ha : a ≠ 0) (b : G) :
    ddtEntry f a b ≠ Nat.card G - 2 := by
  classical
  cases nonempty_fintype G; intro hEq
  obtain ⟨m, hm⟩ := four_dvd_card_of_four_le_card hcard
  have hcardF : Fintype.card G = 4 * m := by rwa [← Nat.card_eq_fintype_card]
  have hm_pos : 1 ≤ m := by rw [Nat.card_eq_fintype_card, hcardF] at hcard; omega
  rw [ddtEntry_eq_card_filter_add_zmod2, Nat.card_eq_fintype_card] at hEq
  let D := Finset.univ.filter fun x : G ↦ f x + f (x + a) = b
  have hDcard : D.card = Fintype.card G - 2 := hEq
  have hinvG : ∀ x ∈ (Finset.univ : Finset G), (x + a) + a = x :=
    fun x _ ↦ by rw [add_assoc, zmod2_add_self, add_zero]
  obtain ⟨t, hsub, hdisj, hunion, htcard⟩ :=
    exists_transversal_of_involutive (Finset.univ : Finset G) (fun x ↦ x + a) hinvG
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ hxa ↦ ha (by simpa using hxa))
  rw [Finset.card_univ] at htcard
  let tGood := t.filter fun x : G ↦ f x + f (x + a) = b
  let tBad := t \ tGood
  have hdisj_tb : Disjoint tGood tBad := disjoint_sdiff_self_right
  have hunion_tb : tGood ∪ tBad = t := Finset.union_sdiff_of_subset (Finset.filter_subset _ t)
  have ht_split : tGood.card + tBad.card = t.card := by
    rw [← Finset.card_union_of_disjoint hdisj_tb, hunion_tb]
  have hD_eq : D = tGood ∪ tGood.image (fun x ↦ x + a) := by
    ext z
    have hsymm : ∀ x : G, f (x + a) + f ((x + a) + a) = f x + f (x + a) := fun x ↦ by
      rw [add_assoc, zmod2_add_self, add_zero, add_comm]
    have hz_univ : z ∈ (Finset.univ : Finset G) := Finset.mem_univ z
    rw [hunion, Finset.mem_union] at hz_univ
    rcases hz_univ with hzt | hzimg
    · have hz_not_img : z ∉ tGood.image (fun x ↦ x + a) := fun hmem ↦
        Finset.disjoint_left.mp hdisj hzt
          (Finset.image_subset_image (Finset.filter_subset _ t) hmem)
      simp only [D, tGood, Finset.mem_union, hz_not_img, or_false, Finset.mem_filter,
        Finset.mem_univ, true_and, hzt]
    · obtain ⟨x, hxt, rfl⟩ := Finset.mem_image.mp hzimg
      have hxa_not_good : x + a ∉ tGood := fun hmem ↦
        Finset.disjoint_right.mp hdisj hzimg (Finset.filter_subset _ t hmem)
      simp only [D, tGood, Finset.mem_union, hxa_not_good, false_or, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hb' ↦ ⟨x, ⟨hxt, by rwa [hsymm] at hb'⟩, rfl⟩,
        fun ⟨x', ⟨_, hx'b⟩, hx'eq⟩ ↦ by cases add_right_cancel hx'eq; rwa [hsymm]⟩
  have hdisj_good : Disjoint tGood (tGood.image fun x ↦ x + a) :=
    hdisj.mono (Finset.filter_subset _ t) (Finset.image_subset_image (Finset.filter_subset _ t))
  have hD_twice : D.card = 2 * tGood.card := by
    rw [hD_eq, Finset.card_union_of_disjoint hdisj_good,
      Finset.card_image_of_injOn (fun _ _ _ _ h ↦ add_right_cancel h), two_mul]
  obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp (show tBad.card = 1 by omega)
  have hx₀_ne : f x₀ + f (x₀ + a) ≠ b := by
    have ⟨hxt, hxng⟩ := Finset.mem_sdiff.mp (by rw [hx₀_eq]; simp : x₀ ∈ tBad)
    exact fun hb' ↦ hxng (Finset.mem_filter.mpr ⟨hxt, hb'⟩)
  have hsum_f_zero : ∑ z : G, f z = 0 := by
    simpa [sum_univ_eq_zero_of_four_le_card hcard] using
      Equiv.sum_comp (Equiv.ofBijective f hf) (fun y : G ↦ y)
  have hsum_f_split : ∑ z : G, f z = b + (f x₀ + f (x₀ + a)) := by
    rw [sum_over_transversal hsub hinvG hdisj hunion f, ← hunion_tb, Finset.sum_union hdisj_tb,
      Finset.sum_congr rfl (s₁ := tGood) fun x hx ↦ (Finset.mem_filter.mp hx).2, Finset.sum_const,
      hx₀_eq, Finset.sum_singleton, nsmul_eq_self_of_odd b ⟨m - 1, by omega⟩]
  rw [hsum_f_zero] at hsum_f_split
  have hcancel := congrArg (fun y ↦ b + y) hsum_f_split.symm
  rw [← add_assoc, zmod2_add_self, zero_add, add_zero] at hcancel; exact hx₀_ne hcancel

/-- No bijection `f : G → G` on a finite `(ZMod 2)`-vector space with `4 ≤ Nat.card G` has
`differentialUniformity f = Nat.card G - 2`. -/
theorem differentialUniformity_ne_card_sub_two_of_bijective [Finite G] {f : G → G}
    (hf : Function.Bijective f) (hcard : 4 ≤ Nat.card G) :
    differentialUniformity f ≠ Nat.card G - 2 := by
  have hNontriv : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, ha, b, hab⟩ := exists_ddtEntry_eq_differentialUniformity f
  exact hab ▸ ddtEntry_ne_card_sub_two_of_bijective hf hcard ha b

/-- On a $4$-element `(ZMod 2)`-vector space, no bijection `f : G → G` is APN. -/
theorem not_isAPN_of_bijective_of_card_eq_four [Finite G] {f : G → G}
    (hf : Function.Bijective f) (hcard : Nat.card G = 4) : ¬ IsAPN f := by
  have hNontriv : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hne := differentialUniformity_ne_card_sub_two_of_bijective hf (by omega)
  rw [isAPN_iff_differentialUniformity_eq_two]; omega

/-- Every bijection `f : G → G` on a $4$-element `(ZMod 2)`-vector space has `δ_f = 4`. -/
theorem differentialUniformity_eq_four_of_bijective_of_card_eq_four [Finite G] {f : G → G}
    (hf : Function.Bijective f) (hcard : Nat.card G = 4) : differentialUniformity f = 4 := by
  have hNontriv : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hle : differentialUniformity f ≤ 4 := hcard ▸ differentialUniformity_le_card f
  have hge : 2 ≤ differentialUniformity f := two_le_differentialUniformity_of_nontrivial f
  have hne := differentialUniformity_ne_card_sub_two_of_bijective hf (by omega)
  obtain ⟨k, hk⟩ := even_differentialUniformity_zmod2 f; omega

end MissingCardSubTwo

end CommAndExponentTwo

/-! ### Additive Group Isomorphism Conjugation and Affine Equivalence -/

section AddEquivConj

variable {G₁ G₂ H₁ H₂ : Type*} [AddGroup G₁] [AddGroup G₂] [AddGroup H₁] [AddGroup H₂]

/-- Conjugating `f : G₂ → H₂` by additive group isomorphisms `φ : G₁ ≃+ G₂` and `ψ : H₁ ≃+ H₂`
transforms its DDT via `(a, b) ↦ (φ a, ψ b)`. -/
theorem ddtEntry_addEquiv_conj (φ : G₁ ≃+ G₂) (ψ : H₁ ≃+ H₂) (f : G₂ → H₂) (a : G₁) (b : H₁) :
    ddtEntry (ψ.symm ∘ f ∘ φ) a b = ddtEntry f (φ a) (ψ b) := by
  rw [ddtEntry_def, ddtEntry_def]
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨φ x, ?_⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨φ.symm u, ?_⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (φ.symm_apply_apply x)
      right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (φ.apply_symm_apply u) }
  · simp only [Function.comp_apply, map_add] at hx
    rw [← map_sub] at hx
    exact ψ.symm_apply_eq.mp hx
  · simp only [Function.comp_apply, map_add, φ.apply_symm_apply]
    rw [← map_sub, hu, ψ.symm_apply_apply]

/-- Differential uniformity is invariant under conjugation by additive group isomorphisms without
any finiteness assumptions on the domains or codomains. -/
@[simp]
theorem differentialUniformity_addEquiv_conj (φ : G₁ ≃+ G₂) (ψ : H₁ ≃+ H₂) (f : G₂ → H₂) :
    differentialUniformity (ψ.symm ∘ f ∘ φ) = differentialUniformity f := by
  rw [differentialUniformity_def, differentialUniformity_def]
  refine Equiv.iSup_congr
    { toFun := fun ⟨a, ha⟩ ↦ ⟨φ a, by simpa using ha⟩
      invFun := fun ⟨a', ha'⟩ ↦ ⟨φ.symm a', by simpa using ha'⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (φ.symm_apply_apply a)
      right_inv := fun ⟨a', _⟩ ↦ Subtype.ext (φ.apply_symm_apply a') } fun a ↦ ?_
  exact (Equiv.iSup_congr ψ.toEquiv fun b ↦ (ddtEntry_addEquiv_conj φ ψ f a.1 b).symm).symm

/-- APNness is preserved and reflected under additive group isomorphism conjugation. -/
theorem isAPN_addEquiv_conj_iff (φ : G₁ ≃+ G₂) (ψ : H₁ ≃+ H₂) {f : G₂ → H₂} :
    IsAPN (ψ.symm ∘ f ∘ φ) ↔ IsAPN f := by
  simp only [isAPN_iff, differentialUniformity_addEquiv_conj]

/-- Self-conjugation specialization of `ddtEntry_addEquiv_conj` for `f : G₂ → G₂`. -/
theorem ddtEntry_addEquiv_conj_self (φ : G₁ ≃+ G₂) (f : G₂ → G₂) (a b : G₁) :
    ddtEntry (φ.symm ∘ f ∘ φ) a b = ddtEntry f (φ a) (φ b) := ddtEntry_addEquiv_conj φ φ f a b

/-- Self-conjugation specialization of `differentialUniformity_addEquiv_conj` for `f : G₂ → G₂`. -/
theorem differentialUniformity_addEquiv_conj_self (φ : G₁ ≃+ G₂) (f : G₂ → G₂) :
    differentialUniformity (φ.symm ∘ f ∘ φ) = differentialUniformity f :=
  differentialUniformity_addEquiv_conj φ φ f

/-- Self-conjugation specialization of `isAPN_addEquiv_conj_iff` for `f : G₂ → G₂`. -/
theorem isAPN_addEquiv_conj_self_iff (φ : G₁ ≃+ G₂) {f : G₂ → G₂} :
    IsAPN (φ.symm ∘ f ∘ φ) ↔ IsAPN f := isAPN_addEquiv_conj_iff φ φ

end AddEquivConj

/-- Two maps `f, g : V → W` between $k$-modules are $k$-affinely equivalent if `g = β ∘ f ∘ α` for
some $k$-affine equivalences `α : V ≃ᵃ[k] V` and `β : W ≃ᵃ[k] W`. -/
def AreAffineEquivalent (k : Type*) {V W : Type*} [Ring k] [AddCommGroup V] [AddCommGroup W]
    [Module k V] [Module k W] (f g : V → W) : Prop :=
  ∃ (α : V ≃ᵃ[k] V) (β : W ≃ᵃ[k] W), g = β ∘ f ∘ α

section AffineEquiv

variable {k V W : Type*} [Ring k] [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]

theorem areAffineEquivalent_def (f g : V → W) :
    AreAffineEquivalent k f g = ∃ (α : V ≃ᵃ[k] V) (β : W ≃ᵃ[k] W), g = β ∘ f ∘ α := by
  rw [AreAffineEquivalent]

/-- Equivalence characterization of `AreAffineEquivalent`. -/
@[grind =]
theorem areAffineEquivalent_iff {f g : V → W} :
    AreAffineEquivalent k f g ↔ ∃ (α : V ≃ᵃ[k] V) (β : W ≃ᵃ[k] W), g = β ∘ f ∘ α := by
  rw [areAffineEquivalent_def]

/-- Reflexivity of $k$-affine equivalence. -/
@[refl, simp]
theorem AreAffineEquivalent.refl (f : V → W) : AreAffineEquivalent k f f :=
  ⟨AffineEquiv.refl k V, AffineEquiv.refl k W, rfl⟩

/-- Symmetry of $k$-affine equivalence. -/
@[symm]
theorem AreAffineEquivalent.symm {f g : V → W} (h : AreAffineEquivalent k f g) :
    AreAffineEquivalent k g f := by
  rcases h with ⟨α, β, rfl⟩; exact ⟨α.symm, β.symm, by ext x; simp⟩

/-- Transitivity of $k$-affine equivalence. -/
@[trans]
theorem AreAffineEquivalent.trans {f g h : V → W} (hfg : AreAffineEquivalent k f g)
    (hgh : AreAffineEquivalent k g h) : AreAffineEquivalent k f h := by
  rcases hfg with ⟨α₁, β₁, rfl⟩; rcases hgh with ⟨α₂, β₂, rfl⟩
  exact ⟨α₂.trans α₁, β₁.trans β₂, rfl⟩

/-- Symmetry equivalence for `AreAffineEquivalent`. -/
theorem areAffineEquivalent_comm {f g : V → W} :
    AreAffineEquivalent k f g ↔ AreAffineEquivalent k g f :=
  ⟨AreAffineEquivalent.symm, AreAffineEquivalent.symm⟩

variable (k V W) in
/-- `AreAffineEquivalent k` is an equivalence relation on `V → W`. -/
theorem AreAffineEquivalent.equivalence : Equivalence (AreAffineEquivalent k (V := V) (W := W)) :=
  ⟨AreAffineEquivalent.refl, AreAffineEquivalent.symm, AreAffineEquivalent.trans⟩

private lemma affineEquiv_apply_add (α : V ≃ᵃ[k] V) (x a : V) : α (x + a) = α x + α.linear a := by
  rw [add_comm x a, ← vadd_eq_add, α.map_vadd, vadd_eq_add, add_comm]

private lemma affineEquiv_sub_apply (β : W ≃ᵃ[k] W) (y₁ y₂ : W) :
    β y₁ - β y₂ = β.linear (y₁ - y₂) := by
  have hy : y₁ = (y₁ - y₂) +ᵥ y₂ := by rw [vadd_eq_add, sub_add_cancel]
  conv_lhs => rw [hy, β.map_vadd, vadd_eq_add, add_sub_cancel_right]

/-- Exact DDT transformation formula under $k$-affine equivalences `α : V ≃ᵃ[k] V` and
`β : W ≃ᵃ[k] W`: only the linear parts `α.linear` and `β.linear.symm` act on `(a, b)`. -/
theorem ddtEntry_comp_affineEquiv (α : V ≃ᵃ[k] V) (β : W ≃ᵃ[k] W) (f : V → W) (a : V) (b : W) :
    ddtEntry (β ∘ f ∘ α) a b = ddtEntry f (α.linear a) (β.linear.symm b) := by
  rw [ddtEntry_def, ddtEntry_def]
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨α x, ?_⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨α.symm u, ?_⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (α.symm_apply_apply x)
      right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (α.apply_symm_apply u) }
  · simp only [Function.comp_apply, affineEquiv_apply_add, affineEquiv_sub_apply] at hx
    exact β.linear.eq_symm_apply.mpr hx
  · simp only [Function.comp_apply, affineEquiv_apply_add, affineEquiv_sub_apply,
      α.apply_symm_apply]
    rw [hu, β.linear.apply_symm_apply]

/-- Differential uniformity is invariant under composition with $k$-affine equivalences `α` and
`β` (without any finiteness hypothesis on `V` or `W`). -/
@[simp]
theorem differentialUniformity_comp_affineEquiv (α : V ≃ᵃ[k] V) (β : W ≃ᵃ[k] W) (f : V → W) :
    differentialUniformity (β ∘ f ∘ α) = differentialUniformity f := by
  rw [differentialUniformity_def, differentialUniformity_def]
  refine Equiv.iSup_congr
    { toFun := fun ⟨a, ha⟩ ↦ ⟨α.linear a, by simpa using ha⟩
      invFun := fun ⟨a', ha'⟩ ↦ ⟨α.linear.symm a', by simpa using ha'⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (α.linear.symm_apply_apply a)
      right_inv := fun ⟨a', _⟩ ↦ Subtype.ext (α.linear.apply_symm_apply a') } fun a ↦ ?_
  exact (Equiv.iSup_congr β.linear.symm.toEquiv fun b ↦
    (ddtEntry_comp_affineEquiv α β f a.1 b).symm).symm

/-- APNness is invariant under composition with $k$-affine equivalences. -/
theorem isAPN_comp_affineEquiv_iff (α : V ≃ᵃ[k] V) (β : W ≃ᵃ[k] W) {f : V → W} :
    IsAPN (β ∘ f ∘ α) ↔ IsAPN f := by
  simp only [isAPN_iff, differentialUniformity_comp_affineEquiv]

/-- Two $k$-affinely equivalent maps `f, g : V → W` have equal differential uniformity. -/
theorem AreAffineEquivalent.differentialUniformity_eq {f g : V → W}
    (h : AreAffineEquivalent k f g) :
    differentialUniformity g = differentialUniformity f := by
  rcases h with ⟨α, β, rfl⟩
  exact differentialUniformity_comp_affineEquiv α β f

/-- $k$-affine equivalence preserves and reflects APNness. -/
theorem AreAffineEquivalent.isAPN_iff {f g : V → W} (h : AreAffineEquivalent k f g) :
    IsAPN g ↔ IsAPN f := by
  rw [BooleanFunction.isAPN_iff, BooleanFunction.isAPN_iff, h.differentialUniformity_eq]

end AffineEquiv

/-! ### Extremal Benchmarks, Gold Cube APN Permutation, and Sharpness Counterexamples -/

section Benchmarks

/-- On an abelian group `G`, `ddtEntry (id : G → G) a a = Nat.card G`. -/
@[simp, grind =]
theorem ddtEntry_id_self {G : Type*} [AddCommGroup G] (a : G) :
    ddtEntry (id : G → G) a a = Nat.card G := by
  rw [ddtEntry_def]; exact Nat.card_congr (Equiv.subtypeUnivEquiv fun x ↦ by simp)

/-- On an abelian group `G`, every off-diagonal DDT entry (`b ≠ a`) of `id : G → G` is zero. -/
@[simp, grind =]
theorem ddtEntry_id_of_ne {G : Type*} [AddCommGroup G] {a b : G} (h : b ≠ a) :
    ddtEntry (id : G → G) a b = 0 := by
  rw [ddtEntry_def]; exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨x, hx⟩ ↦ h (by simpa using hx.symm)⟩)

/-- On any finite nontrivial abelian group `G`, `differentialUniformity (id : G → G) = Nat.card G`.
-/
theorem differentialUniformity_id {G : Type*} [AddCommGroup G] [Finite G] [Nontrivial G] :
    differentialUniformity (id : G → G) = Nat.card G := by
  apply le_antisymm (differentialUniformity_le_card _)
  obtain ⟨a, ha⟩ := exists_ne (0 : G)
  simpa using ddtEntry_le_differentialUniformity (f := (id : G → G)) ha a

/-- Every $k$-affine equivalence `α : V ≃ᵃ[k] V` on a finite nontrivial $k$-module `V` has
`differentialUniformity = Nat.card V`. -/
theorem differentialUniformity_affineEquiv {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [Finite V] [Nontrivial V] (α : V ≃ᵃ[k] V) :
    differentialUniformity (⇑α : V → V) = Nat.card V := by
  have hcomp : (⇑α : V → V) = ⇑α ∘ (id : V → V) ∘ ⇑(AffineEquiv.refl k V) := rfl
  rw [hcomp, differentialUniformity_comp_affineEquiv, differentialUniformity_id]

/-- When `4 ≤ Nat.card V`, no $k$-affine automorphism `α : V ≃ᵃ[k] V` is APN. -/
theorem not_isAPN_affineEquiv_of_four_le_card {k V : Type*} [Ring k] [AddCommGroup V]
    [Module k V] [Finite V] (hcard : 4 ≤ Nat.card V) (α : V ≃ᵃ[k] V) : ¬ IsAPN (⇑α : V → V) := by
  have hNontriv : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  rw [isAPN_iff, differentialUniformity_affineEquiv]; omega

/-- On `Additive (Equiv.Perm (Fin 3))` (order $6$), `differentialUniformity id = 3`. -/
theorem differentialUniformity_id_additive_perm_fin3_eq_three :
    differentialUniformity
      (id : Additive (Equiv.Perm (Fin 3)) → Additive (Equiv.Perm (Fin 3))) = 3 := by
  rw [differentialUniformity_eq_finset_sup]; simp_rw [ddtEntry_eq_card_filter]; decide

/-- Commutativity cannot be omitted from `differentialUniformity_id`: on the non-abelian group
`Additive (Equiv.Perm (Fin 3))`, `differentialUniformity id ≠ Nat.card`. -/
theorem differentialUniformity_id_additive_perm_fin3_ne_card :
    differentialUniformity
      (id : Additive (Equiv.Perm (Fin 3)) → Additive (Equiv.Perm (Fin 3))) ≠
      Nat.card (Additive (Equiv.Perm (Fin 3))) := by
  rw [differentialUniformity_id_additive_perm_fin3_eq_three, Nat.card_eq_fintype_card,
    Fintype.card_additive]; decide

/-- Hypothesis-sharpness witness for `.linear` in `ddtEntry_comp_affineEquiv`: for any nonzero
translation `α = AffineEquiv.vaddConst (ZMod 2) v` on `Fin 2 → ZMod 2`, `β = refl`, and `f = id`,
replacing `(α.linear v, β.linear.symm 0)` by `(α v, β.symm 0)` yields `0 ≠ 4`. -/
theorem ddtEntry_vaddConst_ne_apply_of_ne_zero {v : Fin 2 → ZMod 2} (hv : v ≠ 0) :
    ddtEntry (⇑(AffineEquiv.refl (ZMod 2) (Fin 2 → ZMod 2)) ∘
        (id : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2)) ∘
        ⇑(AffineEquiv.vaddConst (ZMod 2) v)) v 0 ≠
      ddtEntry (id : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2))
        (AffineEquiv.vaddConst (ZMod 2) v v)
        ((AffineEquiv.refl (ZMod 2) (Fin 2 → ZMod 2)).symm 0) := by
  rw [ddtEntry_comp_affineEquiv]
  simp only [AffineEquiv.linear_vaddConst, LinearEquiv.refl_apply, AffineEquiv.linear_refl,
    LinearEquiv.refl_symm, ddtEntry_id_of_ne hv.symm, AffineEquiv.vaddConst_apply, vadd_eq_add,
    zmod2_add_self v, AffineEquiv.symm_refl, AffineEquiv.refl_apply, ddtEntry_zero_left_zero,
    Nat.card_eq_fintype_card]; decide

/-- Existential unconditional counterexample refuting omission of `.linear` in
`ddtEntry_comp_affineEquiv`. -/
theorem exists_affineEquiv_ddtEntry_ne_without_linear :
    ∃ (α β : (Fin 2 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 2 → ZMod 2))
      (f : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2)) (a b : Fin 2 → ZMod 2),
      ddtEntry (β ∘ f ∘ α) a b ≠ ddtEntry f (α a) (β.symm b) := by
  let v : Fin 2 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
  have hv : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h 0
  exact ⟨AffineEquiv.vaddConst (ZMod 2) v, AffineEquiv.refl (ZMod 2) _, id, v, 0,
    ddtEntry_vaddConst_ne_apply_of_ne_zero hv⟩

/-- Sharpness of `4 ≤ Nat.card G` in `ddtEntry_ne_card_sub_two_of_bijective`. -/
theorem ddtEntry_id_zmod2_one_zero :
    ddtEntry (id : ZMod 2 → ZMod 2) 1 0 = Nat.card (ZMod 2) - 2 := by
  rw [ddtEntry_id_of_ne (by decide : (0 : ZMod 2) ≠ 1), Nat.card_eq_fintype_card]; decide

/-- Quadratic conjunction projection `(x₀, x₁) ↦ (x₀ * x₁, 0)` on `Fin 2 → ZMod 2`. -/
@[expose] def andProjFin2 (x : Fin 2 → ZMod 2) : Fin 2 → ZMod 2 | 0 => x 0 * x 1 | 1 => 0

theorem andProjFin2_def (x : Fin 2 → ZMod 2) (i : Fin 2) :
    andProjFin2 x i = match i with | 0 => x 0 * x 1 | 1 => 0 := rfl

@[simp, grind =]
theorem andProjFin2_apply_zero (x : Fin 2 → ZMod 2) : andProjFin2 x 0 = x 0 * x 1 := rfl

@[simp, grind =]
theorem andProjFin2_apply_one (x : Fin 2 → ZMod 2) : andProjFin2 x 1 = 0 := rfl

/-- `andProjFin2` is not bijective on `Fin 2 → ZMod 2`. -/
theorem not_bijective_andProjFin2 : ¬ Function.Bijective andProjFin2 := by
  intro hbij
  have heq : andProjFin2 0 = andProjFin2 (fun i ↦ if i = 0 then 1 else 0) := by
    ext i; match i with | 0 => rfl | 1 => rfl
  have h0 := congrFun (hbij.1 heq) 0; simp at h0

/-- Sharpness of `Function.Bijective f` in `differentialUniformity_ne_card_sub_two_of_bijective`. -/
theorem differentialUniformity_andProjFin2 :
    differentialUniformity andProjFin2 = Nat.card (Fin 2 → ZMod 2) - 2 := by
  rw [differentialUniformity_eq_finset_sup, Nat.card_eq_fintype_card]
  simp_rw [ddtEntry_eq_card_filter]; decide

/-- `andProjFin2` is an APN non-bijection on `Fin 2 → ZMod 2`. -/
theorem isAPN_andProjFin2 : IsAPN andProjFin2 := by
  rw [isAPN_iff, differentialUniformity_andProjFin2, Nat.card_eq_fintype_card]; decide

/-- The Gold cubic APN permutation on `Fin 3 → ZMod 2`, representing $X \mapsto X^3$ on
$\mathbb{F}_8 \cong (\mathbb{Z}/2\mathbb{Z})[\alpha]/(\alpha^3 + \alpha + 1)$ in the basis
$(1, \alpha, \alpha^2)$. -/
@[expose] def goldCubeFin3 (x : Fin 3 → ZMod 2) : Fin 3 → ZMod 2
  | 0 => x 0 + x 1 + x 2 + x 1 * x 2
  | 1 => x 1 + x 0 * x 1 + x 0 * x 2
  | 2 => x 2 + x 0 * x 1

theorem goldCubeFin3_def (x : Fin 3 → ZMod 2) (i : Fin 3) :
    goldCubeFin3 x i = match i with
      | 0 => x 0 + x 1 + x 2 + x 1 * x 2
      | 1 => x 1 + x 0 * x 1 + x 0 * x 2
      | 2 => x 2 + x 0 * x 1 := rfl

@[simp, grind =]
theorem goldCubeFin3_apply_zero (x : Fin 3 → ZMod 2) :
    goldCubeFin3 x 0 = x 0 + x 1 + x 2 + x 1 * x 2 := rfl

@[simp, grind =]
theorem goldCubeFin3_apply_one (x : Fin 3 → ZMod 2) :
    goldCubeFin3 x 1 = x 1 + x 0 * x 1 + x 0 * x 2 := rfl

@[simp, grind =]
theorem goldCubeFin3_apply_two (x : Fin 3 → ZMod 2) :
    goldCubeFin3 x 2 = x 2 + x 0 * x 1 := rfl

private lemma fin3_eq_iff {x y : Fin 3 → ZMod 2} :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩,
   fun ⟨h0, h1, h2⟩ ↦ funext fun i ↦ match i with | 0 => h0 | 1 => h1 | 2 => h2⟩

private lemma goldCubeFin3_inj_aux :
    ∀ x0 x1 x2 y0 y1 y2 : ZMod 2,
      x0 + x1 + x2 + x1 * x2 = y0 + y1 + y2 + y1 * y2 →
      x1 + x0 * x1 + x0 * x2 = y1 + y0 * y1 + y0 * y2 →
      x2 + x0 * x1 = y2 + y0 * y1 → x0 = y0 ∧ x1 = y1 ∧ x2 = y2 := by decide

/-- `goldCubeFin3` is a bijection on `Fin 3 → ZMod 2`. -/
theorem bijective_goldCubeFin3 : Function.Bijective goldCubeFin3 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y hxy ↦ ?_, rfl⟩
  rw [fin3_eq_iff] at hxy ⊢
  exact goldCubeFin3_inj_aux (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) hxy.1 hxy.2.1 hxy.2.2

private lemma goldCubeFin3_deriv_kernel_aux :
    ∀ a0 a1 a2 u0 u1 u2 : ZMod 2, ¬(a0 = 0 ∧ a1 = 0 ∧ a2 = 0) →
      a2 * u1 + a1 * u2 = 0 → (a1 + a2) * u0 + a0 * u1 + a0 * u2 = 0 → a1 * u0 + a0 * u1 = 0 →
      (u0 = 0 ∧ u1 = 0 ∧ u2 = 0) ∨ (u0 = a0 ∧ u1 = a1 ∧ u2 = a2) := by decide

private lemma goldCubeFin3_deriv_coord0 :
    ∀ x0 x1 x2 a0 a1 a2 : ZMod 2,
      (x0 + x1 + x2 + x1 * x2) + ((x0 + a0) + (x1 + a1) + (x2 + a2) + (x1 + a1) * (x2 + a2)) =
        (a0 + a1 + a2 + a1 * a2) + (a2 * x1 + a1 * x2) := by decide

private lemma goldCubeFin3_deriv_coord1 :
    ∀ x0 x1 x2 a0 a1 a2 : ZMod 2,
      (x1 + x0 * x1 + x0 * x2) + ((x1 + a1) + (x0 + a0) * (x1 + a1) + (x0 + a0) * (x2 + a2)) =
        (a1 + a0 * a1 + a0 * a2) + ((a1 + a2) * x0 + a0 * x1 + a0 * x2) := by decide

private lemma goldCubeFin3_deriv_coord2 :
    ∀ x0 x1 x2 a0 a1 a2 : ZMod 2,
      (x2 + x0 * x1) + ((x2 + a2) + (x0 + a0) * (x1 + a1)) =
        (a2 + a0 * a1) + (a1 * x0 + a0 * x1) := by decide

private lemma goldCubeFin3_deriv_eq_iff {a x y : Fin 3 → ZMod 2} (ha : a ≠ 0)
    (hxy : goldCubeFin3 x + goldCubeFin3 (x + a) = goldCubeFin3 y + goldCubeFin3 (y + a)) :
    y = x ∨ y = x + a := by
  have ha' : ¬(a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0) := fun h ↦ ha (fin3_eq_iff.mpr h)
  obtain ⟨h0, h1, h2⟩ := fin3_eq_iff.mp hxy
  simp only [Pi.add_apply, goldCubeFin3_apply_zero, goldCubeFin3_apply_one,
    goldCubeFin3_apply_two] at h0 h1 h2
  rw [goldCubeFin3_deriv_coord0, goldCubeFin3_deriv_coord0, add_right_inj] at h0
  rw [goldCubeFin3_deriv_coord1, goldCubeFin3_deriv_coord1, add_right_inj] at h1
  rw [goldCubeFin3_deriv_coord2, goldCubeFin3_deriv_coord2, add_right_inj] at h2
  let u : Fin 3 → ZMod 2 := x + y
  have hu0 : a 2 * u 1 + a 1 * u 2 = 0 := by
    change a 2 * (x 1 + y 1) + a 1 * (x 2 + y 2) = 0
    rw [mul_add, mul_add, add_add_add_comm, h0, zmod2_add_self]
  have hu1 : (a 1 + a 2) * u 0 + a 0 * u 1 + a 0 * u 2 = 0 := by
    change (a 1 + a 2) * (x 0 + y 0) + a 0 * (x 1 + y 1) + a 0 * (x 2 + y 2) = 0
    rw [mul_add, mul_add, mul_add, add_add_add_comm ((a 1 + a 2) * x 0),
      add_add_add_comm ((a 1 + a 2) * x 0 + a 0 * x 1), h1, zmod2_add_self]
  have hu2 : a 1 * u 0 + a 0 * u 1 = 0 := by
    change a 1 * (x 0 + y 0) + a 0 * (x 1 + y 1) = 0
    rw [mul_add, mul_add, add_add_add_comm, h2, zmod2_add_self]
  have hy_eq : y = x + u := by
    ext i; change y i = x i + (x i + y i); rw [← add_assoc, zmod2_add_self, zero_add]
  rcases goldCubeFin3_deriv_kernel_aux (a 0) (a 1) (a 2) (u 0) (u 1) (u 2) ha' hu0 hu1 hu2 with
    hu_zero | hu_a
  · have hu0_vec : u = 0 := fin3_eq_iff.mpr hu_zero; left; rw [hy_eq, hu0_vec, add_zero]
  · have hua_vec : u = a := fin3_eq_iff.mpr hu_a; right; rw [hy_eq, hua_vec]

/-- `goldCubeFin3` is an APN permutation on `Fin 3 → ZMod 2`. -/
theorem isAPN_goldCubeFin3 : IsAPN goldCubeFin3 := by
  rw [isAPN_iff_forall_ddtEntry_le_two]; intro a ha b; rw [ddtEntry_eq_card_filter_add_zmod2]
  let F := Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦ goldCubeFin3 x + goldCubeFin3 (x + a) = b
  change F.card ≤ 2
  rcases F.eq_empty_or_nonempty with hF | ⟨x₀, hx₀⟩
  · simp [hF]
  · have hsub : F ⊆ ({x₀, x₀ + a} : Finset (Fin 3 → ZMod 2)) := fun y hy ↦ by
      rcases goldCubeFin3_deriv_eq_iff ha
        ((Finset.mem_filter.mp hx₀).2.trans (Finset.mem_filter.mp hy).2.symm) with rfl | rfl <;>
        simp
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- `goldCubeFin3` achieves the minimal nontrivial differential uniformity $2$ on `Fin 3 → ZMod 2`.
-/
theorem differentialUniformity_goldCubeFin3 : differentialUniformity goldCubeFin3 = 2 :=
  isAPN_iff_differentialUniformity_eq_two.mp isAPN_goldCubeFin3

/-- By contrast, the identity map on `Fin 3 → ZMod 2` has differential uniformity $8$. -/
theorem differentialUniformity_id_fin3_zmod2 :
    differentialUniformity (id : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2)) = 8 := by
  rw [differentialUniformity_id, Nat.card_eq_fintype_card]; decide

/-- The identity map on `Fin 3 → ZMod 2` is not APN. -/
theorem not_isAPN_id_fin3_zmod2 : ¬ IsAPN (id : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2)) := by
  rw [isAPN_iff, differentialUniformity_id_fin3_zmod2]; omega

end Benchmarks
end BooleanFunction

end

end Papers.arxiv_2403_20059

end
