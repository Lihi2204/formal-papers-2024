module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adenbaum, Jennifer Elder, Pamela E.
   Harris, J. Carlos Martínez Mori, "Boolean intervals in the weak Bruhat order of a finite
   Coxeter group", arXiv:2403.07989, https://arxiv.org/abs/2403.07989. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CoxeterPoset.WeakOrder
public import PaperLib.GroupTheory.Coxeter.ParabolicLattice
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.Combinatorics.CoxeterPoset.WeakLattice
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Boolean Intervals in the Right Weak Order of a Coxeter Group

This module formalizes under standard Lean axioms the uniform Coxeter-group characterization and
enumeration of Boolean intervals in the right weak order from Sections 1 and 2 of Adenbaum, Elder,
Harris, and Martínez Mori (`arXiv:2403.07989`).

Given an arbitrary Coxeter system `cs : CoxeterSystem M W` on a group `W` with generator index type
`B`, an interval `[v, w]` in the right weak order `cs.RightWeak` is Boolean of rank `k` when
`Set.Icc (RightWeak.ofElem v) (RightWeak.ofElem w)` is order-isomorphic to `Set (Fin k)` (and
Boolean when it is order-isomorphic to `Set I` for some type `I`, which is automatically finite by
finiteness of principal ideals in the right weak order).

## Main declarations

* `Papers.arxiv_2403_07989.IsBooleanRightWeakIntervalOfRank` and
  `Papers.arxiv_2403_07989.IsBooleanRightWeakInterval`: Boolean intervals of rank `k` and of
  arbitrary rank in the right weak order of `cs`.
* `Papers.arxiv_2403_07989.rightWeakIccLeftMulOrderIso`: left-translation order isomorphism
  `[1, v⁻¹ * w] ≃o [v, w]` whenever `cs.RightWeakLE v w`.
* `Papers.arxiv_2403_07989.rightDescentSet`: the right descent set
  `{s : B | cs.IsRightDescent w s}`.
* `Papers.arxiv_2403_07989.commute_simple_iff_not_adj`: two simple reflections commute if and
  only if their indices are non-adjacent in `M.graph`.
* `Papers.arxiv_2403_07989.indepProd`: the order-independent product of simple reflections over a
  finite independent set `J : Finset B` of `M.graph`, together with its length, parabolic support,
  left-inversion set, parabolic subgroup enumeration, and interval isomorphism
  `[1, indepProd] ≃o Set J`.
* `Papers.arxiv_2403_07989.isBooleanRightWeakIntervalOfRank_one_left_iff`: Tenner's
  characterization of lower-identity Boolean intervals `[1, u]` as products over independent sets of
  `M.graph`, proved unconditionally under standard Lean axioms.

## Source correspondence

* `\label{def:Coxeter graph}` (`main.tex`, Section 2.1):
  `CoxeterMatrix.graph` (from `TauCeti`) and `commute_simple_iff_not_adj`.
* `\label{thm: supp}` (`main.tex`, Sections 1 and 2.2):
  `support_inv_mul_inter_rightDescentSet_eq_empty`, `disjoint_support_inv_mul_rightDescentSet`,
  `isBooleanRightWeakIntervalOfRank_mul_indepProd`, `isBooleanRightWeakIntervalOfRank_mul_wordProd`.
* `\label{thm:local_bools_above}` (`main.tex`, Sections 1 and 2.2):
  `booleanRightWeakAboveOfRankEquivFinsetIndep`, `booleanRightWeakAboveEquivFinsetIndep`,
  `booleanRightWeakAboveEquivIndepSet`, `natCard_booleanRightWeakAbove_eq`.
* `\label{cor:global_bools_below}` (`main.tex`, Sections 1 and 2.2):
  `natCard_isMinimalCosetRep_mul_parabolic`, `natCard_isMinimalCosetRep`,
  `natCard_booleanRightWeakIntervalOfRank_mul_two_pow`, `two_pow_dvd_indepSet_mul_card`,
  `natCard_booleanRightWeakIntervalOfRank`, `ratCast_natCard_booleanRightWeakIntervalOfRank`,
  `card_booleanRightWeakIntervalOfRank_finset`,
  `ratCast_card_booleanRightWeakIntervalOfRank_finset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_07989

open CoxeterSystem

/-! ### Boolean intervals in the right weak order -/

section BooleanInterval

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The closed interval `[v, w]` in the right weak order of `cs` is Boolean of rank `k` if it is
order-isomorphic to the subset lattice `Set (Fin k)`. -/
def IsBooleanRightWeakIntervalOfRank (k : ℕ) (v w : W) : Prop :=
  Nonempty (Set.Icc (RightWeak.ofElem (cs := cs) v) (RightWeak.ofElem w) ≃o Set (Fin k))

/-- The closed interval `[v, w]` in the right weak order of `cs` is Boolean if it is Boolean of
some finite rank `k : ℕ`. -/
def IsBooleanRightWeakInterval (v w : W) : Prop :=
  ∃ k : ℕ, IsBooleanRightWeakIntervalOfRank cs k v w

/-- Definitional unfolding of `IsBooleanRightWeakIntervalOfRank`. -/
theorem isBooleanRightWeakIntervalOfRank_def (k : ℕ) (v w : W) :
    IsBooleanRightWeakIntervalOfRank cs k v w =
      Nonempty (Set.Icc (RightWeak.ofElem (cs := cs) v) (RightWeak.ofElem w) ≃o Set (Fin k)) := by
  rfl

/-- Definitional unfolding of `IsBooleanRightWeakInterval`. -/
theorem isBooleanRightWeakInterval_def (v w : W) :
    IsBooleanRightWeakInterval cs v w = ∃ k : ℕ, IsBooleanRightWeakIntervalOfRank cs k v w := by
  rfl

@[grind =]
theorem isBooleanRightWeakIntervalOfRank_iff_nonempty {k : ℕ} {v w : W} :
    IsBooleanRightWeakIntervalOfRank cs k v w ↔
      Nonempty (Set.Icc (RightWeak.ofElem (cs := cs) v) (RightWeak.ofElem w) ≃o Set (Fin k)) := by
  rfl

theorem isBooleanRightWeakInterval_iff {v w : W} :
    IsBooleanRightWeakInterval cs v w ↔ ∃ k : ℕ, IsBooleanRightWeakIntervalOfRank cs k v w := by
  rfl

private lemma finite_rightWeakIcc (v w : W) :
    Finite (Set.Icc (RightWeak.ofElem (cs := cs) v) (RightWeak.ofElem w)) := by
  have hfin : {u : W | cs.RightWeakLE u w}.Finite := cs.finite_setOf_rightWeakLE w
  let f : Set.Icc (RightWeak.ofElem (cs := cs) v) (RightWeak.ofElem w) →
      {u : W | cs.RightWeakLE u w} := fun x ↦ ⟨x.1.elem, x.2.2⟩
  have hf : Function.Injective f := fun x y hxy ↦
    Subtype.ext (RightWeak.ext (congrArg Subtype.val hxy))
  have : Finite {u : W | cs.RightWeakLE u w} := hfin.to_subtype
  exact Finite.of_injective f hf

private def setCongrOrderIso {α β : Type*} (e : α ≃ β) : Set α ≃o Set β where
  toFun s := e '' s
  invFun t := e.symm '' t
  left_inv s := by ext x; simp
  right_inv t := by ext y; simp
  map_rel_iff' := by
    intro s₁ s₂
    constructor
    · intro h x hx
      obtain ⟨y, hy, hyx⟩ := h ⟨x, hx, rfl⟩
      exact e.injective hyx ▸ hy
    · exact Set.image_mono

/-- An interval `[v, w]` in the right weak order is Boolean if and only if it is order-isomorphic
to `Set I` for some type `I`; finiteness of right weak principal ideals forces `I` to be finite. -/
theorem isBooleanRightWeakInterval_iff_exists_set_orderIso {v w : W} :
    IsBooleanRightWeakInterval cs v w ↔
      ∃ I : Type,
        Nonempty (Set.Icc (RightWeak.ofElem (cs := cs) v) (RightWeak.ofElem w) ≃o Set I) := by
  refine ⟨fun ⟨k, ⟨e⟩⟩ ↦ ⟨Fin k, ⟨e⟩⟩, fun ⟨I, ⟨e⟩⟩ ↦ ?_⟩
  have : Finite (Set.Icc (RightWeak.ofElem (cs := cs) v) (RightWeak.ofElem w)) :=
    finite_rightWeakIcc cs v w
  have : Finite (Set I) := Finite.of_equiv _ e.toEquiv
  have : Finite I := Finite.of_injective (fun i : I ↦ ({i} : Set I)) Set.singleton_injective
  exact ⟨Nat.card I, ⟨e.trans (setCongrOrderIso (Finite.equivFin I))⟩⟩

section Member

variable {cs}

/-- Any Boolean right weak interval `[v, w]` of rank `k` satisfies `cs.RightWeakLE v w`. -/
theorem IsBooleanRightWeakIntervalOfRank.rightWeakLE {k : ℕ} {v w : W}
    (h : IsBooleanRightWeakIntervalOfRank cs k v w) : cs.RightWeakLE v w := by
  obtain ⟨e⟩ := h
  exact (RightWeak.le_iff.mp (e.symm ∅).2.1).trans (RightWeak.le_iff.mp (e.symm ∅).2.2)

/-- Any Boolean right weak interval `[v, w]` satisfies `cs.RightWeakLE v w`. -/
theorem IsBooleanRightWeakInterval.rightWeakLE {v w : W}
    (h : IsBooleanRightWeakInterval cs v w) : cs.RightWeakLE v w :=
  let ⟨_, hk⟩ := h; hk.rightWeakLE

/-- Every Boolean right weak interval of rank `k` is a Boolean right weak interval. -/
theorem IsBooleanRightWeakIntervalOfRank.isBooleanRightWeakInterval {k : ℕ} {v w : W}
    (h : IsBooleanRightWeakIntervalOfRank cs k v w) : IsBooleanRightWeakInterval cs v w :=
  ⟨k, h⟩

end Member

/-- When `cs.RightWeakLE v w`, left multiplication `x ↦ v * x` defines an order isomorphism from
`[1, v⁻¹ * w]` onto `[v, w]` in the right weak order. -/
def rightWeakIccLeftMulOrderIso {v w : W} (hvw : cs.RightWeakLE v w) :
    Set.Icc (RightWeak.ofElem (cs := cs) 1) (RightWeak.ofElem (v⁻¹ * w)) ≃o
      Set.Icc (RightWeak.ofElem (cs := cs) v) (RightWeak.ofElem w) where
  toFun x := ⟨RightWeak.ofElem (v * x.1.elem), by
    set u := x.1.elem
    have hx2 : cs.RightWeakLE u (v⁻¹ * w) := RightWeak.le_iff.mp x.2.2
    have hlen_x : cs.length u + cs.length (u⁻¹ * (v⁻¹ * w)) =
        cs.length (v⁻¹ * w) := cs.rightWeakLE_iff.mp hx2
    have hlen_vw : cs.length v + cs.length (v⁻¹ * w) = cs.length w := cs.rightWeakLE_iff.mp hvw
    have hle_vx : cs.length (v * u) ≤ cs.length v + cs.length u := cs.length_mul_le v u
    have hle_w : cs.length w ≤ cs.length (v * u) + cs.length (u⁻¹ * (v⁻¹ * w)) := by
      have hprod : (v * u) * (u⁻¹ * (v⁻¹ * w)) = w := by simp [mul_assoc]
      simpa [hprod] using cs.length_mul_le (v * u) (u⁻¹ * (v⁻¹ * w))
    have hvx_eq : cs.length (v * u) = cs.length v + cs.length u := by omega
    refine ⟨?_, ?_⟩
    · change cs.RightWeakLE v (v * u)
      rw [cs.rightWeakLE_iff, inv_mul_cancel_left]
      exact hvx_eq.symm
    · change cs.RightWeakLE (v * u) w
      rw [cs.rightWeakLE_iff, mul_inv_rev, mul_assoc]
      omega⟩
  invFun y := ⟨RightWeak.ofElem (v⁻¹ * y.1.elem), by
    set u := y.1.elem
    refine ⟨cs.one_rightWeakLE _, ?_⟩
    have hy1 : cs.length v + cs.length (v⁻¹ * u) = cs.length u :=
      cs.rightWeakLE_iff.mp (RightWeak.le_iff.mp y.2.1)
    have hy2 : cs.length u + cs.length (u⁻¹ * w) = cs.length w :=
      cs.rightWeakLE_iff.mp (RightWeak.le_iff.mp y.2.2)
    have hlen_vw : cs.length v + cs.length (v⁻¹ * w) = cs.length w := cs.rightWeakLE_iff.mp hvw
    change cs.RightWeakLE (v⁻¹ * u) (v⁻¹ * w)
    rw [cs.rightWeakLE_iff, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
    omega⟩
  left_inv x := Subtype.ext (RightWeak.ext (inv_mul_cancel_left v x.1.elem))
  right_inv y := Subtype.ext (RightWeak.ext (mul_inv_cancel_left v y.1.elem))
  map_rel_iff' := by
    intro x₁ x₂
    have hx₁ : cs.RightWeakLE x₁.1.elem (v⁻¹ * w) := RightWeak.le_iff.mp x₁.2.2
    have hx₂ : cs.RightWeakLE x₂.1.elem (v⁻¹ * w) := RightWeak.le_iff.mp x₂.2.2
    have hlen_vw : cs.length v + cs.length (v⁻¹ * w) = cs.length w := cs.rightWeakLE_iff.mp hvw
    have hvx_len : ∀ u : W, cs.RightWeakLE u (v⁻¹ * w) →
        cs.length (v * u) = cs.length v + cs.length u := fun u hu ↦ by
      have h1 : cs.length u + cs.length (u⁻¹ * (v⁻¹ * w)) = cs.length (v⁻¹ * w) :=
        cs.rightWeakLE_iff.mp hu
      have h2 := cs.length_mul_le v u
      have h3 : cs.length w ≤ cs.length (v * u) + cs.length (u⁻¹ * (v⁻¹ * w)) := by
        have hp : (v * u) * (u⁻¹ * (v⁻¹ * w)) = w := by simp [mul_assoc]
        simpa [hp] using cs.length_mul_le (v * u) (u⁻¹ * (v⁻¹ * w))
      omega
    change cs.RightWeakLE (v * x₁.1.elem) (v * x₂.1.elem) ↔ cs.RightWeakLE x₁.1.elem x₂.1.elem
    rw [cs.rightWeakLE_iff, cs.rightWeakLE_iff, hvx_len _ hx₁, hvx_len _ hx₂,
      mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    omega

@[simp]
theorem rightWeakIccLeftMulOrderIso_apply_elem {v w : W} (hvw : cs.RightWeakLE v w)
    (x : Set.Icc (RightWeak.ofElem (cs := cs) 1) (RightWeak.ofElem (v⁻¹ * w))) :
    (rightWeakIccLeftMulOrderIso cs hvw x).1.elem = v * x.1.elem := by
  rfl

@[simp]
theorem rightWeakIccLeftMulOrderIso_symm_apply_elem {v w : W} (hvw : cs.RightWeakLE v w)
    (y : Set.Icc (RightWeak.ofElem (cs := cs) v) (RightWeak.ofElem w)) :
    ((rightWeakIccLeftMulOrderIso cs hvw).symm y).1.elem = v⁻¹ * y.1.elem := by
  rfl

/-- Left-translating `[v, w]` to `[1, v⁻¹ * w]` preserves rank-`k` Booleanity when `v ≤_R w`. -/
theorem isBooleanRightWeakIntervalOfRank_iff_one_inv_mul {k : ℕ} {v w : W} :
    IsBooleanRightWeakIntervalOfRank cs k v w ↔
      cs.RightWeakLE v w ∧ IsBooleanRightWeakIntervalOfRank cs k 1 (v⁻¹ * w) :=
  ⟨fun h ↦ ⟨h.rightWeakLE, ⟨(rightWeakIccLeftMulOrderIso cs h.rightWeakLE).trans h.some⟩⟩,
   fun ⟨hvw, ⟨e⟩⟩ ↦ ⟨(rightWeakIccLeftMulOrderIso cs hvw).symm.trans e⟩⟩

/-- Left-translating `[v, w]` to `[1, v⁻¹ * w]` preserves Booleanity when `v ≤_R w`. -/
theorem isBooleanRightWeakInterval_iff_one_inv_mul {v w : W} :
    IsBooleanRightWeakInterval cs v w ↔
      cs.RightWeakLE v w ∧ IsBooleanRightWeakInterval cs 1 (v⁻¹ * w) :=
  ⟨fun ⟨k, hk⟩ ↦
    let ⟨hvw, hk'⟩ := (isBooleanRightWeakIntervalOfRank_iff_one_inv_mul cs).mp hk
    ⟨hvw, k, hk'⟩,
   fun ⟨hvw, k, hk'⟩ ↦
    ⟨k, (isBooleanRightWeakIntervalOfRank_iff_one_inv_mul cs).mpr ⟨hvw, hk'⟩⟩⟩

/-! ### Rank uniqueness, rank 0, rank 1, and transport -/

private lemma strictMono_set_le_card {α : Type*} [Finite α] {m : ℕ}
    (f : Fin (m + 1) → Set α) (hf : StrictMono f) {T : Finset α}
    (hT : ∀ x ∈ f ⟨m, Nat.lt_succ_self m⟩, x ∈ T) : m ≤ T.card := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hmono : ∀ {i j : Fin (m + 1)}, i < j → (f i).toFinset.card < (f j).toFinset.card :=
    fun hij ↦ Finset.card_lt_card (Set.toFinset_ssubset_toFinset.mpr (hf hij))
  have hge : ∀ r : ℕ, (hr : r < m + 1) → r ≤ (f ⟨r, hr⟩).toFinset.card := by
    intro r; induction r with
    | zero => intro _; exact Nat.zero_le _
    | succ r ih =>
      intro hr
      have ih' := ih (Nat.lt_of_succ_lt hr)
      have hlt := hmono (i := ⟨r, Nat.lt_of_succ_lt hr⟩) (j := ⟨r + 1, hr⟩)
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
      omega
  have hm := hge m (Nat.lt_succ_self m)
  have hsub : (f ⟨m, Nat.lt_succ_self m⟩).toFinset ⊆ T := fun x hx ↦ hT x (Set.mem_toFinset.mp hx)
  exact hm.trans (Finset.card_le_card hsub)

private lemma wordProd_take_rightWeakLE {ω : List B} (hred : cs.IsReduced ω) (r : ℕ) :
    cs.RightWeakLE (cs.wordProd (ω.take r)) (cs.wordProd ω) := by
  have htd : ω.take r ++ ω.drop r = ω := List.take_append_drop r ω
  exact cs.rightWeakLE_iff_exists_isReduced_append.mpr
    ⟨ω.take r, ω.drop r, htd.symm ▸ hred, rfl, congrArg cs.wordProd htd⟩

private def reducedPrefixChain {u : W} {ω : List B} (hred : cs.IsReduced ω)
    (hle : cs.RightWeakLE (cs.wordProd ω) u) (j : Fin (ω.length + 1)) :
    Set.Icc (RightWeak.ofElem (cs := cs) 1) (RightWeak.ofElem u) :=
  ⟨RightWeak.ofElem (cs.wordProd (ω.take j.1)), cs.one_rightWeakLE _,
    RightWeak.le_iff.mpr ((wordProd_take_rightWeakLE cs hred j.1).trans hle)⟩

private lemma strictMono_reducedPrefixChain {u : W} {ω : List B} (hred : cs.IsReduced ω)
    (hle : cs.RightWeakLE (cs.wordProd ω) u) :
    StrictMono (reducedPrefixChain cs hred hle) := fun j₁ j₂ hj ↦ by
  change RightWeak.ofElem (cs := cs) (cs.wordProd (ω.take j₁.1)) <
    RightWeak.ofElem (cs.wordProd (ω.take j₂.1))
  rw [RightWeak.lt_iff, RightWeak.elem_ofElem, RightWeak.elem_ofElem]
  refine ⟨?_, fun heq ↦ ?_⟩
  · have hsp : ω.take j₁.1 ++ (ω.drop j₁.1).take (j₂.1 - j₁.1) = ω.take j₂.1 := by
      rw [← List.take_add, Nat.add_sub_of_le (le_of_lt hj)]
    exact cs.rightWeakLE_iff_exists_isReduced_append.mpr
      ⟨ω.take j₁.1, (ω.drop j₁.1).take (j₂.1 - j₁.1), hsp.symm ▸ hred.take j₂.1, rfl,
        congrArg cs.wordProd hsp⟩
  · have hlen := congrArg cs.length heq
    rw [(hred.take j₁.1).eq, (hred.take j₂.1).eq,
      List.length_take_of_le (Nat.le_of_lt_succ j₁.2),
      List.length_take_of_le (Nat.le_of_lt_succ j₂.2)] at hlen
    exact hj.ne (Fin.ext hlen)

/-- If `[v, w]` is a Boolean right weak interval of rank `k`, then
`cs.length v + k = cs.length w`. -/
theorem IsBooleanRightWeakIntervalOfRank.length_eq_add {cs : CoxeterSystem M W} {k : ℕ} {v w : W}
    (h : IsBooleanRightWeakIntervalOfRank cs k v w) : cs.length v + k = cs.length w := by
  have hvw : cs.RightWeakLE v w := h.rightWeakLE
  obtain ⟨e⟩ := h
  let c : Fin (k + 1) → Set (Fin k) := fun j ↦ {i : Fin k | i.1 < j.1}
  have hc : StrictMono c := fun j₁ j₂ hj ↦
    ⟨fun i hi ↦ lt_trans hi (Fin.lt_def.mp hj), fun hsub ↦
      Nat.lt_irrefl j₁.1 (hsub (show (⟨j₁.1, lt_of_lt_of_le (Fin.lt_def.mp hj)
        (Nat.le_of_lt_succ j₂.2)⟩ : Fin k) ∈ c j₂ from Fin.lt_def.mp hj))⟩
  have hchain : ∀ {j₁ j₂ : Fin (k + 1)}, j₁ < j₂ →
      cs.length (e.symm (c j₁)).1.elem < cs.length (e.symm (c j₂)).1.elem := fun hj ↦ by
    have hlt : (e.symm (c _)).1 < (e.symm (c _)).1 := e.symm.lt_iff_lt.mpr (hc hj)
    rw [RightWeak.lt_iff] at hlt
    exact hlt.1.length_lt_of_ne hlt.2
  have hbot : e.symm (c 0) = ⟨RightWeak.ofElem v, le_rfl, hvw⟩ := by
    apply le_antisymm
    · rw [← e.le_iff_le, OrderIso.apply_symm_apply]; rintro _ ⟨⟩
    · exact (e.symm (c 0)).2.1
  have hge : ∀ r : ℕ, (hr : r < k + 1) →
      cs.length v + r ≤ cs.length (e.symm (c ⟨r, hr⟩)).1.elem := by
    intro r; induction r with
    | zero => intro hr; change _ ≤ cs.length (e.symm (c 0)).1.elem; rw [hbot]; simp
    | succ r ih =>
      intro hr
      have ih' := ih (Nat.lt_of_succ_lt hr)
      have hlt := hchain (j₁ := ⟨r, Nat.lt_of_succ_lt hr⟩) (j₂ := ⟨r + 1, hr⟩)
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
      omega
  have hlow : cs.length v + k ≤ cs.length w := by
    have hk := hge k (Nat.lt_succ_self k)
    have hle_w : cs.length (e.symm (c ⟨k, Nat.lt_succ_self k⟩)).1.elem ≤ cs.length w :=
      (RightWeak.le_iff.mp (e.symm (c ⟨k, Nat.lt_succ_self k⟩)).2.2).length_le
    omega
  obtain ⟨ω, hred, hω⟩ := cs.exists_isReduced (v⁻¹ * w)
  let e₀ := (rightWeakIccLeftMulOrderIso cs hvw).trans e
  have hω_le : ω.length ≤ k := by
    have hcard := strictMono_set_le_card
      (fun j ↦ e₀ (reducedPrefixChain cs hred (hω ▸ cs.rightWeakLE_refl _) j))
      (fun j₁ j₂ hj ↦ e₀.lt_iff_lt.mpr (strictMono_reducedPrefixChain cs hred _ hj))
      (T := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    simpa using hcard
  have hlen_u : cs.length (v⁻¹ * w) = ω.length := by rw [hω, hred.eq]
  have hvw_eq : cs.length v + cs.length (v⁻¹ * w) = cs.length w := cs.rightWeakLE_iff.mp hvw
  omega

/-- The rank `k` of any Boolean right weak interval `[v, w]` equals `cs.length w - cs.length v`. -/
theorem IsBooleanRightWeakIntervalOfRank.length_sub_eq {cs : CoxeterSystem M W} {k : ℕ} {v w : W}
    (h : IsBooleanRightWeakIntervalOfRank cs k v w) : cs.length w - cs.length v = k := by
  have hlen := h.length_eq_add; omega

/-- An interval `[v, w]` is Boolean of rank `k` if and only if it is Boolean and
`cs.length w - cs.length v = k`. -/
theorem isBooleanRightWeakIntervalOfRank_iff {k : ℕ} {v w : W} :
    IsBooleanRightWeakIntervalOfRank cs k v w ↔
      IsBooleanRightWeakInterval cs v w ∧ cs.length w - cs.length v = k :=
  ⟨fun h ↦ ⟨⟨k, h⟩, h.length_sub_eq⟩, fun ⟨⟨_, hk'⟩, hlen⟩ ↦
    hk'.length_sub_eq.symm.trans hlen ▸ hk'⟩

/-- Rank-`0` Boolean intervals in the right weak order are precisely the singleton intervals
`[v, v]`. -/
@[simp]
theorem isBooleanRightWeakIntervalOfRank_zero_iff {v w : W} :
    IsBooleanRightWeakIntervalOfRank cs 0 v w ↔ v = w := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hvw := h.rightWeakLE
    have hlen := h.length_eq_add
    exact hvw.antisymm (by
      by_contra hnot
      exact absurd (hvw.length_lt_of_ne (fun heq ↦ hnot (heq ▸ cs.rightWeakLE_refl v))) (by omega))
  · rintro rfl
    refine ⟨{
      toFun := fun _ ↦ ∅
      invFun := fun _ ↦ ⟨RightWeak.ofElem v, le_rfl, le_rfl⟩
      left_inv := fun ⟨x, hx1, hx2⟩ ↦ by apply Subtype.ext; exact le_antisymm hx1 hx2
      right_inv := fun s ↦ (Set.eq_empty_of_isEmpty s).symm
      map_rel_iff' := fun {x y} ↦ by
        obtain rfl : x = ⟨RightWeak.ofElem v, le_rfl, le_rfl⟩ :=
          Subtype.ext (le_antisymm x.2.2 x.2.1)
        obtain rfl : y = ⟨RightWeak.ofElem v, le_rfl, le_rfl⟩ :=
          Subtype.ext (le_antisymm y.2.2 y.2.1)
        simp }⟩

/-- Rank-`1` Boolean intervals in the right weak order are precisely the cover relations
`v ⋖ w` in `cs.RightWeak`. -/
theorem isBooleanRightWeakIntervalOfRank_one_iff_covBy {v w : W} :
    IsBooleanRightWeakIntervalOfRank cs 1 v w ↔
      CovBy (RightWeak.ofElem (cs := cs) v) (RightWeak.ofElem w) := by
  refine ⟨fun h ↦ ?_, fun hcov ↦ ?_⟩
  · have hvw : cs.RightWeakLE v w := h.rightWeakLE
    have hlen : cs.length v + 1 = cs.length w := h.length_eq_add
    have hlt : RightWeak.ofElem (cs := cs) v < RightWeak.ofElem w := by
      rw [RightWeak.lt_iff, RightWeak.elem_ofElem, RightWeak.elem_ofElem]
      exact ⟨hvw, fun heq ↦ by have := congrArg cs.length heq; omega⟩
    refine ⟨hlt, fun c hvc hcw ↦ ?_⟩
    rw [RightWeak.lt_iff] at hvc hcw
    dsimp only [RightWeak.elem_ofElem] at hvc hcw
    have h1 := hvc.1.length_lt_of_ne hvc.2
    have h2 := hcw.1.length_lt_of_ne hcw.2
    omega
  · classical
    have hvw : RightWeak.ofElem (cs := cs) v ≤ RightWeak.ofElem w := hcov.le
    have hv_ne_w : RightWeak.ofElem (cs := cs) v ≠ RightWeak.ofElem w := hcov.ne
    let topIcc : Set.Icc (RightWeak.ofElem (cs := cs) v) (RightWeak.ofElem w) :=
      ⟨RightWeak.ofElem w, hvw, le_rfl⟩
    let botIcc : Set.Icc (RightWeak.ofElem (cs := cs) v) (RightWeak.ofElem w) :=
      ⟨RightWeak.ofElem v, le_rfl, hvw⟩
    have hne : topIcc ≠ botIcc := fun h ↦ hv_ne_w (congrArg (·.1) h.symm)
    have htwo : ∀ x : Set.Icc (RightWeak.ofElem (cs := cs) v) (RightWeak.ofElem w),
        x = botIcc ∨ x = topIcc := fun x ↦
      (hcov.eq_or_eq x.2.1 x.2.2).imp Subtype.ext Subtype.ext
    refine ⟨{
      toFun := fun x ↦ if x = botIcc then ∅ else Set.univ
      invFun := fun s ↦ if (0 : Fin 1) ∈ s then topIcc else botIcc
      left_inv := fun x ↦ by rcases htwo x with rfl | rfl <;> simp [hne]
      right_inv := fun s ↦ by
        by_cases h0 : (0 : Fin 1) ∈ s <;>
          { simp only [h0, ↓reduceIte, hne]; ext i; fin_cases i; simpa using h0 }
      map_rel_iff' := fun {x y} ↦ by
        rcases htwo x with rfl | rfl <;> rcases htwo y with rfl | rfl <;>
          simp [hne, show botIcc ≤ topIcc from hvw,
            show ¬(topIcc ≤ botIcc) from fun hle ↦ hv_ne_w (le_antisymm hvw hle)] }⟩

/-- Bijection between rank-`1` Boolean intervals in the right weak order and cover relations in
`cs.RightWeak`. -/
def booleanRightWeakIntervalOfRankOneEquivCovBy :
    {p : W × W // IsBooleanRightWeakIntervalOfRank cs 1 p.1 p.2} ≃
      {p : W × W // CovBy (RightWeak.ofElem (cs := cs) p.1) (RightWeak.ofElem p.2)} :=
  Equiv.subtypeEquivRight fun _ ↦ isBooleanRightWeakIntervalOfRank_one_iff_covBy cs

private lemma length_map_eq {W' : Type*} [Group W'] (e : W ≃* W') (x : W) :
    (cs.map e).length (e x) = cs.length x := by
  have hf : ∀ i j : B, M i j = M (id i) (id j) := fun _ _ ↦ rfl
  have hhom : cs.parabolicHom (cs.map e) hf = e.toMonoidHom :=
    cs.ext_simple fun i ↦ by simp
  have hlen := cs.length_parabolicHom (cs' := cs.map e) hf x
  rwa [hhom, MulEquiv.coe_toMonoidHom] at hlen

private lemma length_reindex_eq {B' : Type*} (e : B ≃ B') (x : W) :
    (cs.reindex e).length x = cs.length x := by
  have he : ∀ i j : B, M i j = M.reindex e (e i) (e j) := fun i j ↦ by
    simp [CoxeterMatrix.reindex_apply]
  have hlen := cs.length_parabolicHom (cs' := cs.reindex e) he x
  rwa [cs.parabolicHom_reindex e he, MonoidHom.id_apply] at hlen

private def rightWeakMapOrderIso {W' : Type*} [Group W'] (e : W ≃* W') :
    cs.RightWeak ≃o (cs.map e).RightWeak where
  toFun a := RightWeak.ofElem (e a.elem)
  invFun b := RightWeak.ofElem (e.symm b.elem)
  left_inv a := by simp
  right_inv b := by simp
  map_rel_iff' := by
    intro a b
    change (cs.map e).RightWeakLE (e a.elem) (e b.elem) ↔ cs.RightWeakLE a.elem b.elem
    rw [rightWeakLE_iff, rightWeakLE_iff, ← map_inv, ← map_mul, length_map_eq, length_map_eq,
      length_map_eq]

private def rightWeakReindexOrderIso {B' : Type*} (e : B ≃ B') :
    cs.RightWeak ≃o (cs.reindex e).RightWeak where
  toFun a := RightWeak.ofElem a.elem
  invFun b := RightWeak.ofElem b.elem
  left_inv a := rfl
  right_inv b := rfl
  map_rel_iff' := by
    intro a b
    change (cs.reindex e).RightWeakLE a.elem b.elem ↔ cs.RightWeakLE a.elem b.elem
    rw [rightWeakLE_iff, rightWeakLE_iff, length_reindex_eq, length_reindex_eq, length_reindex_eq]

private def iccOrderIsoOfOrderIso {α β : Type*} [Preorder α] [Preorder β] (f : α ≃o β) (a b : α) :
    Set.Icc a b ≃o Set.Icc (f a) (f b) where
  toFun x := ⟨f x.1, f.monotone x.2.1, f.monotone x.2.2⟩
  invFun y := ⟨f.symm y.1, by simpa using f.symm.monotone y.2.1,
    by simpa using f.symm.monotone y.2.2⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.1)
  right_inv y := Subtype.ext (f.apply_symm_apply y.1)
  map_rel_iff' := fun {x y} ↦ f.le_iff_le

/-- Transport of rank-`k` Boolean right weak intervals along `CoxeterSystem.map`. -/
@[simp]
theorem isBooleanRightWeakIntervalOfRank_map_iff {W' : Type*} [Group W'] (e : W ≃* W')
    {k : ℕ} {v w : W} :
    IsBooleanRightWeakIntervalOfRank (cs.map e) k (e v) (e w) ↔
      IsBooleanRightWeakIntervalOfRank cs k v w := by
  let φ := iccOrderIsoOfOrderIso (rightWeakMapOrderIso cs e) (RightWeak.ofElem v)
    (RightWeak.ofElem w)
  exact ⟨fun ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩, fun ⟨ψ⟩ ↦ ⟨φ.symm.trans ψ⟩⟩

/-- Transport of Boolean right weak intervals along `CoxeterSystem.map`. -/
@[simp]
theorem isBooleanRightWeakInterval_map_iff {W' : Type*} [Group W'] (e : W ≃* W') {v w : W} :
    IsBooleanRightWeakInterval (cs.map e) (e v) (e w) ↔ IsBooleanRightWeakInterval cs v w :=
  exists_congr fun _ ↦ isBooleanRightWeakIntervalOfRank_map_iff cs e

/-- Transport of rank-`k` Boolean right weak intervals along `CoxeterSystem.reindex`. -/
@[simp]
theorem isBooleanRightWeakIntervalOfRank_reindex_iff {B' : Type*} (e : B ≃ B') {k : ℕ} {v w : W} :
    IsBooleanRightWeakIntervalOfRank (cs.reindex e) k v w ↔
      IsBooleanRightWeakIntervalOfRank cs k v w := by
  let φ := iccOrderIsoOfOrderIso (rightWeakReindexOrderIso cs e) (RightWeak.ofElem v)
    (RightWeak.ofElem w)
  exact ⟨fun ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩, fun ⟨ψ⟩ ↦ ⟨φ.symm.trans ψ⟩⟩

/-- Transport of Boolean right weak intervals along `CoxeterSystem.reindex`. -/
@[simp]
theorem isBooleanRightWeakInterval_reindex_iff {B' : Type*} (e : B ≃ B') {v w : W} :
    IsBooleanRightWeakInterval (cs.reindex e) v w ↔ IsBooleanRightWeakInterval cs v w :=
  exists_congr fun _ ↦ isBooleanRightWeakIntervalOfRank_reindex_iff cs e

end BooleanInterval

/-! ### Right descent set, Coxeter graph commutation, and commuting generator products -/

section IndepProd

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The right descent set $\mathrm{Des}(w) = \{s \in B \mid \ell(w s) < \ell(w)\}$ of an element
`w : W`. -/
def rightDescentSet (w : W) : Set B :=
  {s : B | cs.IsRightDescent w s}

/-- Definitional unfolding of `rightDescentSet`. -/
theorem rightDescentSet_def (w : W) : rightDescentSet cs w = {s : B | cs.IsRightDescent w s} := by
  rfl

@[simp, grind =]
theorem mem_rightDescentSet_iff {w : W} {s : B} :
    s ∈ rightDescentSet cs w ↔ cs.IsRightDescent w s := by
  rfl

/-- An index `s` lies in `rightDescentSet cs w` if and only if
`cs.length (w * cs.simple s) + 1 = cs.length w`. -/
theorem mem_rightDescentSet_iff_length_add_one {w : W} {s : B} :
    s ∈ rightDescentSet cs w ↔ cs.length (w * cs.simple s) + 1 = cs.length w :=
  (mem_rightDescentSet_iff cs).trans cs.isRightDescent_iff

/-- An index `s` lies in `rightDescentSet cs w` if and only if
`cs.length (w * cs.simple s) = cs.length w - 1`. -/
theorem mem_rightDescentSet_iff_length_eq_sub_one {w : W} {s : B} :
    s ∈ rightDescentSet cs w ↔ cs.length (w * cs.simple s) = cs.length w - 1 := by
  rw [mem_rightDescentSet_iff_length_add_one]
  rcases eq_or_ne w 1 with rfl | hw
  · simp
  · have hpos : 0 < cs.length w := Nat.pos_of_ne_zero (mt cs.length_eq_zero_iff.mp hw)
    omega

/-- The right descent set of the identity element `1 : W` is empty. -/
@[simp]
theorem rightDescentSet_one_eq_empty : rightDescentSet cs 1 = ∅ := by
  ext s
  simp [cs.not_isRightDescent_one]

/-- The right descent set of `w` is empty if and only if `w = 1`. -/
@[simp]
theorem rightDescentSet_eq_empty_iff {w : W} : rightDescentSet cs w = ∅ ↔ w = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rightDescentSet_one_eq_empty cs⟩
  by_contra hw
  obtain ⟨s, hs⟩ := cs.exists_rightDescent_of_ne_one hw
  exact Set.notMem_empty s (h ▸ (mem_rightDescentSet_iff cs).mpr hs)

/-- Two simple reflections `cs.simple s` and `cs.simple s'` commute if and only if `s` and `s'` are
not adjacent in the Coxeter graph `M.graph`. -/
theorem commute_simple_iff_not_adj {s s' : B} :
    Commute (cs.simple s) (cs.simple s') ↔ ¬ M.graph.Adj s s' := by
  refine ⟨fun hcomm hadj ↦ ?_, cs.commute_simple_of_not_adj⟩
  rw [CoxeterMatrix.graph_adj] at hadj
  have hsq : (cs.simple s * cs.simple s') ^ 2 = 1 := by
    rw [sq, mul_assoc, ← mul_assoc (cs.simple s'), ← hcomm.eq, mul_assoc,
      cs.simple_mul_simple_self, mul_one, cs.simple_mul_simple_self]
  have hdvd : orderOf (cs.simple s * cs.simple s') ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  rw [cs.orderOf_simple_mul_simple] at hdvd
  have hne0 : M s s' ≠ 0 := fun h0 ↦ by simp [h0] at hdvd
  have hle : M s s' ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hne1 : M s s' ≠ 1 := M.off_diagonal s s' hadj.1
  exact hadj.2 (by omega)

private lemma pairwise_commute_of_isIndepSet (cs : CoxeterSystem M W) {J : Set B}
    (hJ : M.graph.IsIndepSet J) :
    J.Pairwise (Function.onFun Commute cs.simple) :=
  fun _ hx _ hy hxy ↦ cs.commute_simple_of_not_adj (hJ hx hy hxy)

/-- The canonical product $\prod_{s \in J} s$ of commuting simple reflections indexed by a finite
independent set `J : Finset B` of `M.graph`. -/
noncomputable def indepProd (cs : CoxeterSystem M W) (J : Finset B)
    (hJ : M.graph.IsIndepSet (J : Set B)) : W :=
  J.noncommProd cs.simple (pairwise_commute_of_isIndepSet cs hJ)

@[simp]
theorem indepProd_empty (hJ : M.graph.IsIndepSet ((∅ : Finset B) : Set B)) :
    indepProd cs ∅ hJ = 1 := by
  exact Finset.noncommProd_empty _ _

@[simp]
theorem indepProd_singleton (s : B) (hJ : M.graph.IsIndepSet (({s} : Finset B) : Set B)) :
    indepProd cs {s} hJ = cs.simple s := by
  exact Finset.noncommProd_singleton s cs.simple

theorem indepProd_insert [DecidableEq B] {s : B} {J : Finset B} (hs : s ∉ J)
    (hJ : M.graph.IsIndepSet ((insert s J : Finset B) : Set B)) :
    indepProd cs (insert s J) hJ =
      cs.simple s *
        indepProd cs J (hJ.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)) := by
  exact Finset.noncommProd_insert_of_notMem J s cs.simple _ hs

theorem indepProd_eq_wordProd_of_nodup [DecidableEq B] {l : List B} (hl : l.Nodup)
    (hJ : M.graph.IsIndepSet (l.toFinset : Set B)) :
    indepProd cs l.toFinset hJ = cs.wordProd l := by
  exact Finset.noncommProd_toFinset l cs.simple _ hl

/-- Every element `indepProd cs J hJ` lies in the standard parabolic subgroup `cs.parabolic J`. -/
theorem indepProd_mem_parabolic (J : Finset B) (hJ : M.graph.IsIndepSet (J : Set B)) :
    indepProd cs J hJ ∈ cs.parabolic (J : Set B) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [indepProd_empty]
    exact one_mem _
  | insert s J hs ih =>
    rw [indepProd_insert cs hs hJ]
    exact mul_mem (cs.simple_mem_parabolic (Finset.mem_insert_self s J))
      (cs.parabolic_mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
        (ih (hJ.mono (by intro x hx; exact Finset.mem_insert_of_mem hx))))

/-- Any product of commuting simple reflections is an involution. -/
@[simp]
theorem indepProd_mul_self (J : Finset B) (hJ : M.graph.IsIndepSet (J : Set B)) :
    indepProd cs J hJ * indepProd cs J hJ = 1 := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert s J hs ih =>
    have hJ' : M.graph.IsIndepSet (J : Set B) :=
      hJ.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    have hcomm : Commute (cs.simple s) (indepProd cs J hJ') := by
      dsimp only [indepProd]
      refine Finset.noncommProd_commute J cs.simple _ (cs.simple s) fun t ht ↦ ?_
      exact cs.commute_simple_of_not_adj
        (hJ (Finset.mem_insert_self s J) (Finset.mem_insert_of_mem ht)
          (ne_of_mem_of_not_mem ht hs).symm)
    rw [indepProd_insert cs hs hJ, mul_assoc, ← mul_assoc (indepProd cs J hJ'),
      ← hcomm.eq, mul_assoc, ih hJ', mul_one, cs.simple_mul_simple_self]

/-- Any product of commuting simple reflections equals its own inverse. -/
@[simp]
theorem indepProd_inv (J : Finset B) (hJ : M.graph.IsIndepSet (J : Set B)) :
    (indepProd cs J hJ)⁻¹ = indepProd cs J hJ :=
  inv_eq_of_mul_eq_one_right (indepProd_mul_self cs J hJ)

/-- The Coxeter length of `indepProd cs J hJ` equals `J.card`. -/
@[simp]
theorem length_indepProd (J : Finset B) (hJ : M.graph.IsIndepSet (J : Set B)) :
    cs.length (indepProd cs J hJ) = J.card := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert s J hs ih =>
    have hJ' : M.graph.IsIndepSet (J : Set B) :=
      hJ.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    have hdisj : Disjoint ({s} : Set B) (J : Set B) := by simp [hs]
    rw [indepProd_insert cs hs hJ,
      cs.length_mul_of_mem_parabolic_disjoint hdisj
        (cs.simple_mem_parabolic (Set.mem_singleton s)) (indepProd_mem_parabolic cs J hJ'),
      cs.length_simple, ih hJ', Finset.card_insert_of_notMem hs, add_comm]

/-- The parabolic support of `indepProd cs J hJ` is `(J : Set B)`. -/
@[simp]
theorem support_indepProd (J : Finset B) (hJ : M.graph.IsIndepSet (J : Set B)) :
    cs.support (indepProd cs J hJ) = (J : Set B) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert s J hs ih =>
    have hJ' : M.graph.IsIndepSet (J : Set B) :=
      hJ.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    have hdisj : Disjoint ({s} : Set B) (J : Set B) := by simp [hs]
    rw [indepProd_insert cs hs hJ,
      cs.support_mul_of_mem_parabolic_disjoint hdisj
        (cs.simple_mem_parabolic (Set.mem_singleton s)) (indepProd_mem_parabolic cs J hJ'),
      cs.support_simple, ih hJ', Finset.coe_insert, Set.singleton_union]

/-- The left reflection inversion set of `indepProd cs J hJ` is `cs.simple '' J`. -/
theorem leftInversions_indepProd (J : Finset B) (hJ : M.graph.IsIndepSet (J : Set B)) :
    cs.leftInversions (indepProd cs J hJ) = cs.simple '' (J : Set B) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert s J hs ih =>
    have hJ' : M.graph.IsIndepSet (J : Set B) :=
      hJ.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    have hnot : ¬ cs.IsLeftDescent (indepProd cs J hJ') s := fun hd ↦
      hs (cs.simple_mem_parabolic_iff.mp
        (cs.simple_mem_parabolic_of_isLeftDescent (indepProd_mem_parabolic cs J hJ') hd))
    rw [indepProd_insert cs hs hJ, cs.leftInversions_simple_mul_of_not_isLeftDescent hnot,
      ih hJ', Finset.coe_insert, Set.image_insert_eq]
    have hcomm : ∀ t ∈ J, Commute (cs.simple s) (cs.simple t) := fun t ht ↦
      cs.commute_simple_of_not_adj
        (hJ (Finset.mem_insert_self s J) (Finset.mem_insert_of_mem ht)
          (ne_of_mem_of_not_mem ht hs).symm)
    congr 1; ext x; simp only [Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, by rw [(hcomm t ht).eq, mul_assoc, cs.simple_mul_simple_self, mul_one]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨cs.simple t, ⟨t, ht, rfl⟩,
        by rw [(hcomm t ht).eq, mul_assoc, cs.simple_mul_simple_self, mul_one]⟩

/-- When `I ⊆ J` for an independent set `J`, `indepProd` on `I` precedes `indepProd` on `J` in the
right weak order, and the reverse holds as well. -/
theorem indepProd_rightWeakLE_iff {I J : Finset B}
    (hI : M.graph.IsIndepSet (I : Set B)) (hJ : M.graph.IsIndepSet (J : Set B)) :
    cs.RightWeakLE (indepProd cs I hI) (indepProd cs J hJ) ↔ I ⊆ J := by
  rw [cs.rightWeakLE_iff_leftInversions_subset, leftInversions_indepProd, leftInversions_indepProd,
    Set.image_subset_image_iff cs.simple_injective, Finset.coe_subset]

/-- Bijection between subsets `I ⊆ J` of an independent set `J : Finset B` and elements of the
standard parabolic subgroup `cs.parabolic J`. -/
noncomputable def parabolic_equiv_finset_of_isIndepSet (J : Finset B)
    (hJ : M.graph.IsIndepSet (J : Set B)) :
    {I : Finset B // I ⊆ J} ≃ cs.parabolic (J : Set B) := by
  classical
  refine Equiv.ofBijective
    (fun I ↦ ⟨indepProd cs I.1 (hJ.mono (Finset.coe_subset.mpr I.2)),
      cs.parabolic_mono (Finset.coe_subset.mpr I.2)
        (indepProd_mem_parabolic cs I.1 (hJ.mono (Finset.coe_subset.mpr I.2)))⟩)
    ⟨fun I₁ I₂ heq ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · have hsupp := congrArg cs.support (congrArg Subtype.val heq)
    rw [support_indepProd, support_indepProd, Finset.coe_inj] at hsupp
    exact Subtype.ext hsupp
  · obtain ⟨ω, hωJ, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hw
    suffices H : ∀ ω : List B, (∀ i ∈ ω, i ∈ J) →
        ∃ I : {I : Finset B // I ⊆ J},
          indepProd cs I.1 (hJ.mono (Finset.coe_subset.mpr I.2)) = cs.wordProd ω by
      obtain ⟨I, hI⟩ := H ω hωJ; exact ⟨I, Subtype.ext hI⟩
    intro ω; induction ω with
    | nil => intro _; exact ⟨⟨∅, Finset.empty_subset J⟩, by simp⟩
    | cons s ω ih =>
      intro hω
      have hsJ : s ∈ J := hω s List.mem_cons_self
      obtain ⟨⟨I, hIJ⟩, hIprod⟩ := ih fun i hi ↦ hω i (List.mem_cons_of_mem s hi)
      rw [cs.wordProd_cons, ← hIprod]
      by_cases hsI : s ∈ I
      · refine ⟨⟨I.erase s, (Finset.erase_subset s I).trans hIJ⟩, ?_⟩
        have hI_eq : insert s (I.erase s) = I := Finset.insert_erase hsI
        have hI_ind : M.graph.IsIndepSet (I : Set B) := hJ.mono (Finset.coe_subset.mpr hIJ)
        have herase_ind : M.graph.IsIndepSet ((I.erase s : Finset B) : Set B) :=
          hJ.mono (Finset.coe_subset.mpr ((Finset.erase_subset s I).trans hIJ))
        have hcongr : indepProd cs I hI_ind =
            indepProd cs (insert s (I.erase s)) (hI_eq.symm ▸ hI_ind) := by
          congr! 1; exact hI_eq.symm
        rw [hcongr, indepProd_insert cs (Finset.notMem_erase s I), cs.simple_mul_simple_cancel_left]
      · refine ⟨⟨insert s I, Finset.insert_subset hsJ hIJ⟩, ?_⟩
        rw [indepProd_insert cs hsI]

/-- The standard parabolic subgroup generated by a finite independent set `J : Finset B` of
`M.graph` has cardinality `2 ^ J.card`. -/
theorem natCard_parabolic_of_isIndepSet (J : Finset B) (hJ : M.graph.IsIndepSet (J : Set B)) :
    Nat.card (cs.parabolic (J : Set B)) = 2 ^ J.card := by
  classical
  rw [← Nat.card_congr (parabolic_equiv_finset_of_isIndepSet cs J hJ)]
  let e : {I : Finset B // I ⊆ J} ≃ {I : Finset B // I ∈ J.powerset} :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powerset.symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset]

private lemma exists_indepProd_of_rightWeakLE {J : Finset B}
    (hJ : M.graph.IsIndepSet (J : Set B)) {x : W}
    (hx : cs.RightWeakLE x (indepProd cs J hJ)) :
    ∃ (I : Finset B), ∃ (hIJ : I ⊆ J),
      x = indepProd cs I (hJ.mono (Finset.coe_subset.mpr hIJ)) := by
  have hx_mem : x ∈ cs.parabolic (J : Set B) := by
    obtain ⟨ω₁, ω₂, hred, rfl, hprod⟩ := cs.rightWeakLE_iff_exists_isReduced_append.mp hx
    refine cs.wordProd_mem_parabolic fun i hi ↦ ?_
    have hi' : i ∈ cs.support (indepProd cs J hJ) := by
      rw [← hprod, cs.mem_support_iff_of_isReduced hred]
      exact List.mem_append_left ω₂ hi
    rwa [support_indepProd] at hi'
  obtain ⟨⟨I, hIJ⟩, hIeq⟩ :=
    (parabolic_equiv_finset_of_isIndepSet cs J hJ).surjective ⟨x, hx_mem⟩
  exact ⟨I, hIJ, (congrArg Subtype.val hIeq).symm⟩

/-- Order isomorphism between `[1, indepProd cs J hJ]` in the right weak order and `Set J`. -/
noncomputable def rightWeakIccOneIndepProdOrderIso (J : Finset B)
    (hJ : M.graph.IsIndepSet (J : Set B)) :
    Set.Icc (RightWeak.ofElem (cs := cs) 1) (RightWeak.ofElem (indepProd cs J hJ)) ≃o Set J := by
  classical
  let toFin : Set J → Finset B := fun S ↦
    (J.attach.filter (· ∈ S)).map ⟨Subtype.val, Subtype.val_injective⟩
  have hmem_toFin : ∀ (S : Set J) (b : B), b ∈ toFin S ↔ ∃ hb : b ∈ J, (⟨b, hb⟩ : J) ∈ S :=
    fun S b ↦ by simp [toFin]
  have htoFin_sub : ∀ S : Set J, toFin S ⊆ J := fun S b hb ↦ ((hmem_toFin S b).mp hb).1
  have hS_ind : ∀ S : Set J, M.graph.IsIndepSet ((toFin S : Finset B) : Set B) :=
    fun S ↦ hJ.mono (Finset.coe_subset.mpr (htoFin_sub S))
  refine {
    toFun := fun x ↦ {s : J | cs.simple s.1 ∈ cs.leftInversions x.1.elem}
    invFun := fun S ↦ ⟨RightWeak.ofElem (indepProd cs (toFin S) (hS_ind S)),
      cs.one_rightWeakLE _,
      RightWeak.le_iff.mpr ((indepProd_rightWeakLE_iff cs (hS_ind S) hJ).mpr (htoFin_sub S))⟩
    left_inv := fun x ↦ by
      obtain ⟨I, hIJ, hx_eq⟩ := exists_indepProd_of_rightWeakLE cs hJ (RightWeak.le_iff.mp x.2.2)
      apply Subtype.ext; apply RightWeak.ext
      dsimp only [RightWeak.elem_ofElem]
      set Sx : Set J := {s : J | cs.simple s.1 ∈ cs.leftInversions x.1.elem}
      have hfin_eq : toFin Sx = I := by
        ext b; rw [hmem_toFin]
        refine ⟨fun ⟨_, hbS⟩ ↦ ?_, fun hbI ↦ ⟨hIJ hbI, ?_⟩⟩
        · have hb' : cs.simple b ∈ cs.leftInversions x.1.elem := hbS
          rw [hx_eq, leftInversions_indepProd] at hb'
          obtain ⟨t, ht, htb⟩ := hb'
          exact cs.simple_injective htb ▸ ht
        · change cs.simple b ∈ cs.leftInversions x.1.elem
          rw [hx_eq, leftInversions_indepProd]; exact ⟨b, hbI, rfl⟩
      have hcongr : indepProd cs (toFin Sx) (hS_ind Sx) =
          indepProd cs I (hJ.mono (Finset.coe_subset.mpr hIJ)) := by congr! 1
      exact hcongr.trans hx_eq.symm
    right_inv := fun S ↦ by
      ext ⟨b, hbJ⟩
      change cs.simple b ∈ cs.leftInversions (indepProd cs (toFin S) (hS_ind S)) ↔
        (⟨b, hbJ⟩ : J) ∈ S
      rw [leftInversions_indepProd]
      refine ⟨fun ⟨t, ht, htb⟩ ↦ ?_, fun hbS ↦ ⟨b, (hmem_toFin S b).mpr ⟨hbJ, hbS⟩, rfl⟩⟩
      obtain rfl := cs.simple_injective htb
      exact ((hmem_toFin S t).mp ht).2
    map_rel_iff' := fun {x y} ↦ by
      refine ⟨fun hsub ↦ ?_, fun hxy s hs ↦
        cs.rightWeakLE_iff_leftInversions_subset.mp (RightWeak.le_iff.mp hxy) hs⟩
      obtain ⟨Ix, hIxJ, hx_eq⟩ := exists_indepProd_of_rightWeakLE cs hJ (RightWeak.le_iff.mp x.2.2)
      obtain ⟨Iy, hIyJ, hy_eq⟩ := exists_indepProd_of_rightWeakLE cs hJ (RightWeak.le_iff.mp y.2.2)
      change cs.RightWeakLE x.1.elem y.1.elem
      rw [hx_eq, hy_eq, indepProd_rightWeakLE_iff]
      intro b hbIx
      have hmem : (⟨b, hIxJ hbIx⟩ : J) ∈ {s : J | cs.simple s.1 ∈ cs.leftInversions x.1.elem} := by
        change cs.simple b ∈ cs.leftInversions x.1.elem
        rw [hx_eq, leftInversions_indepProd]; exact ⟨b, hbIx, rfl⟩
      have hmem' : cs.simple b ∈ cs.leftInversions y.1.elem := hsub hmem
      rw [hy_eq, leftInversions_indepProd] at hmem'
      obtain ⟨t, ht, htb⟩ := hmem'
      exact cs.simple_injective htb ▸ ht }

/-- For any finite independent set `J : Finset B` of `M.graph`, `[1, indepProd cs J hJ]` is a
Boolean right weak interval of rank `J.card`. -/
theorem isBooleanRightWeakIntervalOfRank_one_indepProd (J : Finset B)
    (hJ : M.graph.IsIndepSet (J : Set B)) :
    IsBooleanRightWeakIntervalOfRank cs J.card 1 (indepProd cs J hJ) := by
  classical
  exact ⟨(rightWeakIccOneIndepProdOrderIso cs J hJ).trans
    (setCongrOrderIso (Fintype.equivFinOfCardEq (by simp)))⟩

end IndepProd

/-! ### Tenner's characterization of Boolean intervals in the right weak order -/

section Tenner

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma covBy_empty_iff_exists_singleton {α : Type*} {S : Set α} :
    CovBy (∅ : Set α) S ↔ ∃ a : α, S = {a} := by
  refine ⟨fun hcov ↦ ?_, ?_⟩
  · obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hcov.ne'
    have hlt : (∅ : Set α) < {a} :=
      lt_of_le_of_ne (Set.empty_subset _) (Set.singleton_ne_empty a).symm
    exact ⟨a, (hcov.eq_or_eq hlt.le (Set.singleton_subset_iff.mpr ha)).resolve_left hlt.ne' |>.symm⟩
  · rintro ⟨a, rfl⟩
    refine ⟨lt_of_le_of_ne (Set.empty_subset _) (Set.singleton_ne_empty a).symm, fun T h1 h2 ↦ ?_⟩
    obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr h1.ne'
    obtain rfl : b = a := Set.mem_singleton_iff.mp (h2.le hb)
    exact h2.ne (Set.Subset.antisymm h2.le (Set.singleton_subset_iff.mpr hb))

private lemma orderIso_covBy_iff {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β) {a b : α} :
    CovBy (e a) (e b) ↔ CovBy a b :=
  ⟨fun ⟨hlt, hmid⟩ ↦ ⟨e.lt_iff_lt.mp hlt, fun _ hac hcb ↦
      hmid (e.lt_iff_lt.mpr hac) (e.lt_iff_lt.mpr hcb)⟩,
   fun ⟨hlt, hmid⟩ ↦ ⟨e.lt_iff_lt.mpr hlt, fun c hac hcb ↦
      hmid (c := e.symm c) (by simpa using e.symm.lt_iff_lt.mpr hac)
        (by simpa using e.symm.lt_iff_lt.mpr hcb)⟩⟩

/-- Tenner's characterization at the identity: `[1, u]` is a Boolean right weak interval of rank `k`
if and only if `u = indepProd cs J hJ` for a finite independent set `J : Finset B` of `M.graph` of
cardinality `k`. -/
theorem isBooleanRightWeakIntervalOfRank_one_left_iff {k : ℕ} {u : W} :
    IsBooleanRightWeakIntervalOfRank cs k 1 u ↔
      ∃ (J : Finset B) (hJ : M.graph.IsIndepSet (J : Set B)),
        J.card = k ∧ u = indepProd cs J hJ := by
  refine ⟨fun h ↦ ?_, fun ⟨J, hJ, hcard, hu⟩ ↦ by
    subst hcard; subst hu; exact isBooleanRightWeakIntervalOfRank_one_indepProd cs J hJ⟩
  classical
  have hlen_u : cs.length u = k := by simpa using h.length_eq_add.symm
  obtain ⟨e⟩ := h
  let botIcc : Set.Icc (RightWeak.ofElem (cs := cs) 1) (RightWeak.ofElem u) :=
    ⟨RightWeak.ofElem 1, le_rfl, cs.one_rightWeakLE u⟩
  have he_bot : e botIcc = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have hx' := (e.le_iff_le.mpr (e.symm ∅).2.1) hx
    rwa [OrderIso.apply_symm_apply] at hx'
  have hL_sub : cs.simple '' {i : B | cs.IsLeftDescent u i} ⊆ cs.leftInversions u := by
    rintro _ ⟨i, hi, rfl⟩
    exact cs.mem_leftInversions.mpr ((cs.isLeftInversion_simple_iff_isLeftDescent u i).mpr hi)
  have hL_fin : {i : B | cs.IsLeftDescent u i}.Finite :=
    ((cs.finite_leftInversions u).subset hL_sub).of_finite_image cs.simple_injective.injOn
  let L : Finset B := hL_fin.toFinset
  have hmem_L : ∀ i : B, i ∈ L ↔ cs.IsLeftDescent u i := fun i ↦ hL_fin.mem_toFinset
  let atomIcc : ∀ i : B, cs.IsLeftDescent u i →
      Set.Icc (RightWeak.ofElem (cs := cs) 1) (RightWeak.ofElem u) :=
    fun i hi ↦ ⟨RightWeak.ofElem (cs.simple i), cs.one_rightWeakLE _,
      cs.simple_rightWeakLE_iff_isLeftDescent.mpr hi⟩
  have hcov_atom : ∀ (i : B) (hi : cs.IsLeftDescent u i), CovBy botIcc (atomIcc i hi) := by
    intro i hi
    have hcovW : CovBy (RightWeak.ofElem (cs := cs) 1) (RightWeak.ofElem (cs.simple i)) :=
      cs.covBy_rightWeak_iff.mpr ⟨i, (one_mul _).symm, by simp⟩
    exact ⟨hcovW.lt, fun c hbc hca ↦ hcovW.2 (c := c.1) hbc hca⟩
  have hcov_unbundle : ∀ y : Set.Icc (RightWeak.ofElem (cs := cs) 1) (RightWeak.ofElem u),
      CovBy botIcc y → ∃ i ∈ L, y.1.elem = cs.simple i := fun y hcov ↦ by
    have hcovW' : CovBy (RightWeak.ofElem (cs := cs) 1) y.1 :=
      ⟨hcov.lt, fun c h1c hcy ↦ hcov.2 (c := ⟨c, h1c.le, hcy.le.trans y.2.2⟩) h1c hcy⟩
    have hcovW : CovBy (RightWeak.ofElem (cs := cs) 1) (RightWeak.ofElem y.1.elem) :=
      (RightWeak.ofElem_elem y.1).symm ▸ hcovW'
    obtain ⟨i, hi_eq, -⟩ := cs.covBy_rightWeak_iff.mp hcovW
    rw [one_mul] at hi_eq
    exact ⟨i, (hmem_L i).mpr (cs.simple_rightWeakLE_iff_isLeftDescent.mp
      (hi_eq ▸ RightWeak.le_iff.mp y.2.2)), hi_eq⟩
  have hk_le_L : k ≤ L.card := by
    have hex : ∀ x : Fin k, ∃ i : L, (e.symm {x}).1.elem = cs.simple i.1 := fun x ↦ by
      have hcov_set : CovBy (e botIcc) ({x} : Set (Fin k)) :=
        he_bot ▸ covBy_empty_iff_exists_singleton.mpr ⟨x, rfl⟩
      have hcov_y : CovBy botIcc (e.symm {x}) := by
        simpa using (orderIso_covBy_iff e.symm).mpr hcov_set
      obtain ⟨i, hiL, hieq⟩ := hcov_unbundle (e.symm {x}) hcov_y
      exact ⟨⟨i, hiL⟩, hieq⟩
    choose g hg using hex
    have hginj : Function.Injective g := fun x y hxy ↦ Set.singleton_injective
      (e.symm.injective (Subtype.ext (RightWeak.ext (by rw [hg x, hg y, hxy]))))
    simpa using Fintype.card_le_of_injective g hginj
  have hL_indep : M.graph.IsIndepSet (L : Set B) := fun i hiL j hjL hij ↦ by
    have hi : cs.IsLeftDescent u i := (hmem_L i).mp hiL
    have hj : cs.IsLeftDescent u j := (hmem_L j).mp hjL
    have hi_le : cs.RightWeakLE (cs.simple i) u := cs.simple_rightWeakLE_iff_isLeftDescent.mpr hi
    have hj_le : cs.RightWeakLE (cs.simple j) u := cs.simple_rightWeakLE_iff_isLeftDescent.mpr hj
    obtain ⟨xi, hxi⟩ := covBy_empty_iff_exists_singleton.mp
      (he_bot ▸ (orderIso_covBy_iff e).mpr (hcov_atom i hi))
    obtain ⟨xj, hxj⟩ := covBy_empty_iff_exists_singleton.mp
      (he_bot ▸ (orderIso_covBy_iff e).mpr (hcov_atom j hj))
    let z := e.symm ({xi, xj} : Set (Fin k))
    have hai_z : cs.RightWeakLE (cs.simple i) z.1.elem := by
      have hle : atomIcc i hi ≤ z := by
        rw [← e.le_iff_le, hxi, OrderIso.apply_symm_apply]
        exact Set.singleton_subset_iff.mpr (Or.inl rfl)
      exact RightWeak.le_iff.mp hle
    have haj_z : cs.RightWeakLE (cs.simple j) z.1.elem := by
      have hle : atomIcc j hj ≤ z := by
        rw [← e.le_iff_le, hxj, OrderIso.apply_symm_apply]
        exact Set.singleton_subset_iff.mpr (Or.inr rfl)
      exact RightWeak.le_iff.mp hle
    have hpos : 0 < M i j := cs.matrix_pos_of_simple_rightWeakLE_pair hij hi_le hj_le
    let ω := alternatingWord i j (M i j)
    have hdz : cs.RightWeakLE (cs.wordProd ω) z.1.elem :=
      cs.wordProd_alternatingWord_rightWeakLE hij hai_z haj_z
    have hdu : cs.RightWeakLE (cs.wordProd ω) u := hdz.trans (RightWeak.le_iff.mp z.2.2)
    have hω_len : ω.length = M i j := CoxeterSystem.length_alternatingWord i j (M i j)
    have hω_red : cs.IsReduced ω :=
      (cs.length_wordProd_alternatingWord_of_simple_rightWeakLE_pair hij hi_le hj_le).trans
        hω_len.symm
    have htop_z : reducedPrefixChain cs hω_red hdu ⟨ω.length, Nat.lt_succ_self _⟩ ≤ z :=
      Subtype.mk_le_mk.mpr (RightWeak.le_iff.mpr
        ((wordProd_take_rightWeakLE cs hω_red ω.length).trans hdz))
    have hω_le2 : ω.length ≤ ({xi, xj} : Finset (Fin k)).card :=
      strictMono_set_le_card (fun r ↦ e (reducedPrefixChain cs hω_red hdu r))
        (fun r₁ r₂ hr ↦ e.lt_iff_lt.mpr (strictMono_reducedPrefixChain cs hω_red hdu hr))
        fun x hx ↦ by
          have hx' : x ∈ e z := e.le_iff_le.mpr htop_z hx
          rw [OrderIso.apply_symm_apply] at hx'
          rcases hx' with rfl | hxj'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hxj')
    have hM_le2 : M i j ≤ 2 := hω_len ▸ hω_le2.trans Finset.card_le_two
    have hM_ne1 : M i j ≠ 1 := M.off_diagonal i j hij
    have hM2 : M i j = 2 := by omega
    intro hadj
    exact (M.graph_adj.mp hadj).2 hM2
  have hprod_le_u : cs.RightWeakLE (indepProd cs L hL_indep) u := by
    rw [cs.rightWeakLE_iff_leftInversions_subset, leftInversions_indepProd]
    rintro _ ⟨i, hiL, rfl⟩
    exact hL_sub ⟨i, (hmem_L i).mp hiL, rfl⟩
  have hL_le_k : L.card ≤ k := by
    have := hprod_le_u.length_le; rwa [length_indepProd, hlen_u] at this
  have hL_card : L.card = k := le_antisymm hL_le_k hk_le_L
  have hu_eq : indepProd cs L hL_indep = u := by
    by_contra hne
    have hlt := hprod_le_u.length_lt_of_ne hne
    rw [length_indepProd, hL_card, hlen_u] at hlt
    exact Nat.lt_irrefl k hlt
  exact ⟨L, hL_indep, hL_card, hu_eq.symm⟩

/-- General Tenner characterization of rank-`k` Boolean intervals `[v, w]` in the right weak
order. -/
theorem isBooleanRightWeakIntervalOfRank_iff_exists_indepProd {k : ℕ} {v w : W} :
    IsBooleanRightWeakIntervalOfRank cs k v w ↔
      cs.RightWeakLE v w ∧
        ∃ (J : Finset B) (hJ : M.graph.IsIndepSet (J : Set B)),
          J.card = k ∧ v⁻¹ * w = indepProd cs J hJ := by
  rw [isBooleanRightWeakIntervalOfRank_iff_one_inv_mul,
    isBooleanRightWeakIntervalOfRank_one_left_iff]

/-- General Tenner characterization of Boolean intervals `[v, w]` in the right weak order. -/
theorem isBooleanRightWeakInterval_iff_exists_indepProd {v w : W} :
    IsBooleanRightWeakInterval cs v w ↔
      cs.RightWeakLE v w ∧
        ∃ (J : Finset B) (hJ : M.graph.IsIndepSet (J : Set B)),
          v⁻¹ * w = indepProd cs J hJ := by
  rw [isBooleanRightWeakInterval_iff_one_inv_mul, isBooleanRightWeakInterval_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨k, hk⟩
    obtain ⟨J, hJ, -, hprod⟩ := (isBooleanRightWeakIntervalOfRank_one_left_iff cs).mp hk
    exact ⟨J, hJ, hprod⟩
  · rintro ⟨J, hJ, hprod⟩
    exact ⟨J.card, (isBooleanRightWeakIntervalOfRank_one_left_iff cs).mpr ⟨J, hJ, rfl, hprod⟩⟩

end Tenner

/-! ### Support-descent characterization and local/global enumeration -/

section MainResults

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- If `[v, w]` is a Boolean interval in the right weak order of `cs`, then the parabolic support of
`v⁻¹ * w` is disjoint from the right descent set of `v`. -/
theorem support_inv_mul_inter_rightDescentSet_eq_empty {v w : W}
    (h : IsBooleanRightWeakInterval cs v w) :
    cs.support (v⁻¹ * w) ∩ rightDescentSet cs v = ∅ := by
  classical
  obtain ⟨hvw, J, hJ, hprod⟩ := (isBooleanRightWeakInterval_iff_exists_indepProd cs).mp h
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro s ⟨hs_supp, hs_des⟩
  rw [hprod, support_indepProd] at hs_supp
  have hsJ : s ∈ J := hs_supp
  have hJ_eq : insert s (J.erase s) = J := Finset.insert_erase hsJ
  have herase_ind : M.graph.IsIndepSet ((J.erase s : Finset B) : Set B) :=
    hJ.mono (Finset.coe_subset.mpr (Finset.erase_subset s J))
  have hins : indepProd cs J hJ = cs.simple s * indepProd cs (J.erase s) herase_ind := by
    have hcongr : indepProd cs J hJ = indepProd cs (insert s (J.erase s)) (hJ_eq.symm ▸ hJ) := by
      congr! 1; exact hJ_eq.symm
    rw [hcongr, indepProd_insert cs (Finset.notMem_erase s J)]
  have hw_eq : w = (v * cs.simple s) * indepProd cs (J.erase s) herase_ind := by
    calc w = v * (v⁻¹ * w) := (mul_inv_cancel_left v w).symm
      _ = v * (cs.simple s * indepProd cs (J.erase s) herase_ind) := by rw [hprod, hins]
      _ = (v * cs.simple s) * indepProd cs (J.erase s) herase_ind := (mul_assoc _ _ _).symm
  have hlen_vs : cs.length (v * cs.simple s) + 1 = cs.length v :=
    (mem_rightDescentSet_iff_length_add_one cs).mp hs_des
  have hlen_w_le : cs.length w ≤
      cs.length (v * cs.simple s) + cs.length (indepProd cs (J.erase s) herase_ind) := by
    simpa [← hw_eq] using cs.length_mul_le (v * cs.simple s) (indepProd cs (J.erase s) herase_ind)
  rw [length_indepProd, Finset.card_erase_of_mem hsJ] at hlen_w_le
  have hlen_vw : cs.length v + J.card = cs.length w := by
    have h1 := cs.rightWeakLE_iff.mp hvw
    rwa [hprod, length_indepProd] at h1
  have hpos : 1 ≤ J.card := Finset.card_pos.mpr ⟨s, hsJ⟩
  omega

/-- Disjointness formulation of `support_inv_mul_inter_rightDescentSet_eq_empty`. -/
theorem disjoint_support_inv_mul_rightDescentSet {v w : W}
    (h : IsBooleanRightWeakInterval cs v w) :
    Disjoint (cs.support (v⁻¹ * w)) (rightDescentSet cs v) :=
  Set.disjoint_iff_inter_eq_empty.mpr (support_inv_mul_inter_rightDescentSet_eq_empty cs h)

/-- For any finite independent set `J : Finset B` of `M.graph` disjoint from `rightDescentSet cs v`,
the interval `[v, v * indepProd cs J hJ]` is Boolean of rank `J.card` in the right weak order. -/
theorem isBooleanRightWeakIntervalOfRank_mul_indepProd {v : W} (J : Finset B)
    (hJ : M.graph.IsIndepSet (J : Set B))
    (hdisj : (J : Set B) ∩ rightDescentSet cs v = ∅) :
    IsBooleanRightWeakIntervalOfRank cs J.card v (v * indepProd cs J hJ) := by
  have hmin : cs.IsMinimalCosetRep (J : Set B) v :=
    cs.isMinimalCosetRep_iff.mpr fun s hsJ hdes ↦
      Set.notMem_empty s (hdisj ▸ ⟨hsJ, (mem_rightDescentSet_iff cs).mpr hdes⟩)
  have hvw : cs.RightWeakLE v (v * indepProd cs J hJ) := by
    rw [cs.rightWeakLE_iff, inv_mul_cancel_left]
    exact (cs.length_mul_of_isMinimalCosetRep hmin (indepProd_mem_parabolic cs J hJ)).symm
  rw [isBooleanRightWeakIntervalOfRank_iff_one_inv_mul]
  refine ⟨hvw, ?_⟩
  rw [inv_mul_cancel_left]
  exact isBooleanRightWeakIntervalOfRank_one_indepProd cs J hJ

/-- Duplicate-free word version of `isBooleanRightWeakIntervalOfRank_mul_indepProd`: if `l : List B`
is duplicate-free, consists of pairwise commuting simple generators, and has letter set disjoint
from `rightDescentSet cs v`, then `[v, v * cs.wordProd l]` is Boolean of rank `l.length`. -/
theorem isBooleanRightWeakIntervalOfRank_mul_wordProd {v : W} (l : List B) (hl : l.Nodup)
    (hcomm : ∀ s ∈ l, ∀ s' ∈ l, Commute (cs.simple s) (cs.simple s'))
    (hdisj : {s : B | s ∈ l} ∩ rightDescentSet cs v = ∅) :
    IsBooleanRightWeakIntervalOfRank cs l.length v (v * cs.wordProd l) := by
  classical
  have hJ : M.graph.IsIndepSet (l.toFinset : Set B) := fun s hs s' hs' _ ↦
    (commute_simple_iff_not_adj cs).mp
      (hcomm s (List.mem_toFinset.mp hs) s' (List.mem_toFinset.mp hs'))
  have hset : (l.toFinset : Set B) = {s : B | s ∈ l} := by ext s; simp
  rw [← List.toFinset_card_of_nodup hl, ← indepProd_eq_wordProd_of_nodup cs hl hJ]
  exact isBooleanRightWeakIntervalOfRank_mul_indepProd cs l.toFinset hJ (hset ▸ hdisj)

private lemma isIndepSet_map_val_of_induce {S : Set B} {I : Finset S}
    (hI : (M.graph.induce S).IsIndepSet (I : Set S)) :
    M.graph.IsIndepSet ((I.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset B) : Set B) := by
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  exact hI ha hb (Subtype.val_injective.ne_iff.mp hxy)

private lemma map_val_inter_rightDescentSet_eq_empty (v : W)
    (I : Finset {s : B // s ∉ rightDescentSet cs v}) :
    ((I.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset B) : Set B) ∩
      rightDescentSet cs v = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨hsI, hsv⟩
  obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hsI
  exact a.2 hsv

private noncomputable def liftFinsetComplRightDescent {v : W} (J : Finset B)
    (hdisj : (J : Set B) ∩ rightDescentSet cs v = ∅) :
    Finset {s : B // s ∉ rightDescentSet cs v} :=
  J.attach.map ⟨fun x ↦ ⟨x.1, fun hsv ↦ Set.notMem_empty x.1 (hdisj ▸ ⟨x.2, hsv⟩)⟩,
    fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)⟩

private lemma map_val_liftFinsetComplRightDescent {v : W} (J : Finset B)
    (hdisj : (J : Set B) ∩ rightDescentSet cs v = ∅) :
    (liftFinsetComplRightDescent cs J hdisj).map ⟨Subtype.val, Subtype.val_injective⟩ = J := by
  ext b
  constructor
  · intro hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨y, -, hy⟩ := Finset.mem_map.mp hx
    have hyval : y.1 = x.1 := congrArg (·.1) hy
    change x.1 ∈ J
    rw [← hyval]
    exact y.2
  · intro hb
    refine Finset.mem_map.mpr ⟨⟨b, fun hsv ↦ Set.notMem_empty b (hdisj ▸ ⟨hb, hsv⟩)⟩, ?_, rfl⟩
    exact Finset.mem_map.mpr ⟨⟨b, hb⟩, Finset.mem_attach J ⟨b, hb⟩, rfl⟩

private lemma isIndepSet_liftFinsetComplRightDescent {v : W} {J : Finset B}
    (hJ : M.graph.IsIndepSet (J : Set B))
    (hdisj : (J : Set B) ∩ rightDescentSet cs v = ∅) :
    (M.graph.induce {s : B | s ∉ rightDescentSet cs v}).IsIndepSet
      (liftFinsetComplRightDescent cs J hdisj : Set _) := by
  intro x hx y hy hxy
  have hmap := map_val_liftFinsetComplRightDescent cs J hdisj
  have hxJ : x.1 ∈ J := hmap ▸ Finset.mem_map_of_mem ⟨Subtype.val, Subtype.val_injective⟩ hx
  have hyJ : y.1 ∈ J := hmap ▸ Finset.mem_map_of_mem ⟨Subtype.val, Subtype.val_injective⟩ hy
  exact hJ hxJ hyJ (Subtype.val_injective.ne hxy)

/-- Bijection between elements `w ≥_R v` forming a rank-`k` Boolean interval `[v, w]` and `k`-vertex
independent sets of the induced subgraph `M.graph.induce {s : B | s ∉ rightDescentSet cs v}`. -/
noncomputable def booleanRightWeakAboveOfRankEquivFinsetIndep (v : W) (k : ℕ) :
    {w : W // cs.RightWeakLE v w ∧ IsBooleanRightWeakIntervalOfRank cs k v w} ≃
      {I : Finset {s : B // s ∉ rightDescentSet cs v} //
        (M.graph.induce {s : B | s ∉ rightDescentSet cs v}).IsNIndepSet k I} := by
  classical
  symm
  refine Equiv.ofBijective
    (fun I ↦
      let J : Finset B := I.1.map ⟨Subtype.val, Subtype.val_injective⟩
      let hJ : M.graph.IsIndepSet (J : Set B) := isIndepSet_map_val_of_induce I.2.isIndepSet
      have hcard : J.card = k := (Finset.card_map _).trans I.2.card_eq
      have hbool : IsBooleanRightWeakIntervalOfRank cs k v (v * indepProd cs J hJ) :=
        hcard ▸ isBooleanRightWeakIntervalOfRank_mul_indepProd cs J hJ
          (map_val_inter_rightDescentSet_eq_empty cs v I.1)
      ⟨v * indepProd cs J hJ, hbool.rightWeakLE, hbool⟩)
    ⟨fun I₁ I₂ heq ↦ ?_, fun ⟨w, _, hbool⟩ ↦ ?_⟩
  · have hsupp := congrArg cs.support (mul_left_cancel (congrArg Subtype.val heq))
    rw [support_indepProd, support_indepProd, Finset.coe_inj] at hsupp
    exact Subtype.ext (Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ hsupp)
  · obtain ⟨_, J, hJ, hcard, hprod⟩ :=
      (isBooleanRightWeakIntervalOfRank_iff_exists_indepProd cs).mp hbool
    have hdisj := support_inv_mul_inter_rightDescentSet_eq_empty cs ⟨k, hbool⟩
    rw [hprod, support_indepProd] at hdisj
    let I := liftFinsetComplRightDescent cs J hdisj
    have hmap_I := map_val_liftFinsetComplRightDescent cs J hdisj
    have hI_ind := isIndepSet_liftFinsetComplRightDescent cs hJ hdisj
    have hI_card : I.card = k := by
      have hc := congrArg Finset.card hmap_I
      rwa [Finset.card_map, hcard] at hc
    refine ⟨⟨I, hI_ind, hI_card⟩, Subtype.ext ?_⟩
    dsimp only
    have hcongr : indepProd cs (I.map ⟨Subtype.val, Subtype.val_injective⟩)
        (isIndepSet_map_val_of_induce hI_ind) = indepProd cs J hJ := by congr! 1
    rw [hcongr, ← hprod, mul_inv_cancel_left]

/-- Bijection between elements `w ≥_R v` forming a Boolean interval `[v, w]` of arbitrary rank and
finite independent sets of `M.graph.induce {s : B | s ∉ rightDescentSet cs v}`. -/
noncomputable def booleanRightWeakAboveEquivFinsetIndep (v : W) :
    {w : W // cs.RightWeakLE v w ∧ IsBooleanRightWeakInterval cs v w} ≃
      {I : Finset {s : B // s ∉ rightDescentSet cs v} //
        (M.graph.induce {s : B | s ∉ rightDescentSet cs v}).IsIndepSet (I : Set _)} := by
  classical
  symm
  refine Equiv.ofBijective
    (fun I ↦
      let J : Finset B := I.1.map ⟨Subtype.val, Subtype.val_injective⟩
      let hJ : M.graph.IsIndepSet (J : Set B) := isIndepSet_map_val_of_induce I.2
      have hbool := isBooleanRightWeakIntervalOfRank_mul_indepProd cs J hJ
        (map_val_inter_rightDescentSet_eq_empty cs v I.1)
      ⟨v * indepProd cs J hJ, hbool.rightWeakLE, J.card, hbool⟩)
    ⟨fun I₁ I₂ heq ↦ ?_, fun ⟨w, _, hbool⟩ ↦ ?_⟩
  · have hsupp := congrArg cs.support (mul_left_cancel (congrArg Subtype.val heq))
    rw [support_indepProd, support_indepProd, Finset.coe_inj] at hsupp
    exact Subtype.ext (Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ hsupp)
  · obtain ⟨_, J, hJ, hprod⟩ :=
      (isBooleanRightWeakInterval_iff_exists_indepProd cs).mp hbool
    have hdisj := support_inv_mul_inter_rightDescentSet_eq_empty cs hbool
    rw [hprod, support_indepProd] at hdisj
    let I := liftFinsetComplRightDescent cs J hdisj
    have hmap_I := map_val_liftFinsetComplRightDescent cs J hdisj
    have hI_ind := isIndepSet_liftFinsetComplRightDescent cs hJ hdisj
    refine ⟨⟨I, hI_ind⟩, Subtype.ext ?_⟩
    dsimp only
    have hcongr : indepProd cs (I.map ⟨Subtype.val, Subtype.val_injective⟩)
        (isIndepSet_map_val_of_induce hI_ind) = indepProd cs J hJ := by congr! 1
    rw [hcongr, ← hprod, mul_inv_cancel_left]

/-- When the generator index type `B` is finite, elements `w ≥_R v` forming a Boolean interval
`[v, w]` are in bijection with all independent sets of the induced subgraph
`M.graph.induce {s : B | s ∉ rightDescentSet cs v}`. -/
noncomputable def booleanRightWeakAboveEquivIndepSet [Finite B] (v : W) :
    {w : W // cs.RightWeakLE v w ∧ IsBooleanRightWeakInterval cs v w} ≃
      {I : Set {s : B // s ∉ rightDescentSet cs v} //
        (M.graph.induce {s : B | s ∉ rightDescentSet cs v}).IsIndepSet I} := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  let _ : Fintype {s : B // s ∉ rightDescentSet cs v} := Fintype.ofFinite _
  refine (booleanRightWeakAboveEquivFinsetIndep cs v).trans
    { toFun := fun I ↦ ⟨(I.1 : Set _), I.2⟩
      invFun := fun S ↦ ⟨S.1.toFinset, by simpa using S.2⟩
      left_inv := fun I ↦ by apply Subtype.ext; ext x; simp
      right_inv := fun S ↦ by apply Subtype.ext; ext x; simp }

/-- Cardinality form of `booleanRightWeakAboveEquivIndepSet` for `[Finite B]`. -/
theorem natCard_booleanRightWeakAbove_eq [Finite B] (v : W) :
    Nat.card {w : W // cs.RightWeakLE v w ∧ IsBooleanRightWeakInterval cs v w} =
      Nat.card {I : Set {s : B // s ∉ rightDescentSet cs v} //
        (M.graph.induce {s : B | s ∉ rightDescentSet cs v}).IsIndepSet I} :=
  Nat.card_congr (booleanRightWeakAboveEquivIndepSet cs v)

/-- Unqualified upper-endpoint cardinality form of `natCard_booleanRightWeakAbove_eq` (since
`IsBooleanRightWeakInterval cs v w` already implies `cs.RightWeakLE v w`). -/
theorem natCard_isBooleanRightWeakInterval_above_eq [Finite B] (v : W) :
    Nat.card {w : W // IsBooleanRightWeakInterval cs v w} =
      Nat.card {I : Set {s : B // s ∉ rightDescentSet cs v} //
        (M.graph.induce {s : B | s ∉ rightDescentSet cs v}).IsIndepSet I} := by
  have heq : {w : W // IsBooleanRightWeakInterval cs v w} ≃
      {w : W // cs.RightWeakLE v w ∧ IsBooleanRightWeakInterval cs v w} :=
    Equiv.subtypeEquivRight fun _ ↦ ⟨fun h ↦ ⟨h.rightWeakLE, h⟩, fun h ↦ h.2⟩
  rw [Nat.card_congr heq, natCard_booleanRightWeakAbove_eq]

/-! ### Global enumeration of rank-`k` Boolean intervals in finite Coxeter groups -/

/-- For a finite Coxeter group `W`, the number of minimal left coset representatives for
`cs.parabolic J` times the order of `cs.parabolic J` equals `Nat.card W`. -/
theorem natCard_isMinimalCosetRep_mul_parabolic [Finite W] (J : Set B) :
    Nat.card {u : W // cs.IsMinimalCosetRep J u} * Nat.card (cs.parabolic J) = Nat.card W := by
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite {u : W // cs.IsMinimalCosetRep J u}
  let _ := Fintype.ofFinite (cs.parabolic J)
  simp only [Nat.card_eq_fintype_card, ← Fintype.card_prod]
  exact Fintype.card_congr (cs.minimalCosetRepProdParabolicEquiv J)

/-- For a finite Coxeter group `W`, `Nat.card {u : W // cs.IsMinimalCosetRep J u}` equals
`Nat.card W / Nat.card (cs.parabolic J)`. -/
theorem natCard_isMinimalCosetRep [Finite W] (J : Set B) :
    Nat.card {u : W // cs.IsMinimalCosetRep J u} = Nat.card W / Nat.card (cs.parabolic J) := by
  rw [← natCard_isMinimalCosetRep_mul_parabolic cs J, Nat.mul_div_cancel _ Nat.card_pos]

/-- Bijection decomposing all rank-`k` Boolean right weak intervals by the `k`-element independent
support `J` of `v⁻¹ * w` and the minimal coset representative `v ∈ W^J`. -/
noncomputable def booleanRightWeakIntervalOfRankEquivSigma (k : ℕ) :
    {p : W × W // IsBooleanRightWeakIntervalOfRank cs k p.1 p.2} ≃
      Σ J : {J : Finset B // M.graph.IsNIndepSet k J},
        {v : W // cs.IsMinimalCosetRep (J.1 : Set B) v} := by
  classical
  symm
  refine Equiv.ofBijective
    (fun ⟨⟨J, hJn⟩, ⟨v, hv⟩⟩ ↦
      ⟨(v, v * indepProd cs J hJn.isIndepSet), by
        have hdisj : (J : Set B) ∩ rightDescentSet cs v = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun s ⟨hsJ, hsv⟩ ↦
            cs.isMinimalCosetRep_iff.mp hv s hsJ ((mem_rightDescentSet_iff cs).mp hsv)
        have hbool := isBooleanRightWeakIntervalOfRank_mul_indepProd cs J hJn.isIndepSet hdisj
        rwa [hJn.card_eq] at hbool⟩)
    ⟨?_, ?_⟩
  · rintro ⟨⟨J₁, hJ₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨J₂, hJ₂⟩, ⟨v₂, hv₂⟩⟩ heq
    have hval := congrArg Subtype.val heq
    dsimp only at hval
    obtain ⟨rfl, hmul⟩ := Prod.mk.inj hval
    have hsupp := congrArg cs.support (mul_left_cancel hmul)
    rw [support_indepProd, support_indepProd, Finset.coe_inj] at hsupp
    subst hsupp
    rfl
  · rintro ⟨⟨v, w⟩, hbool⟩
    obtain ⟨_, J, hJ, hcard, hprod⟩ :=
      (isBooleanRightWeakIntervalOfRank_iff_exists_indepProd cs).mp hbool
    have hdisj := support_inv_mul_inter_rightDescentSet_eq_empty cs ⟨k, hbool⟩
    rw [hprod, support_indepProd] at hdisj
    have hv : cs.IsMinimalCosetRep (J : Set B) v :=
      cs.isMinimalCosetRep_iff.mpr fun s hsJ hsv ↦
        Set.notMem_empty s (hdisj ▸ ⟨hsJ, (mem_rightDescentSet_iff cs).mpr hsv⟩)
    refine ⟨⟨⟨J, hJ, hcard⟩, ⟨v, hv⟩⟩, Subtype.ext ?_⟩
    dsimp only
    rw [← hprod, mul_inv_cancel_left]

private noncomputable def finBoolEquivParabolicOfIsNIndepSet {k : ℕ} (J : Finset B)
    (hJn : M.graph.IsNIndepSet k J) :
    (Fin k → Bool) ≃ cs.parabolic (J : Set B) := by
  classical
  let eFin : J ≃ Fin k := Fintype.equivFinOfCardEq (by simp [hJn.card_eq])
  let eSub : (Fin k → Bool) ≃ {I : Finset B // I ⊆ J} :=
    { toFun := fun f ↦
        ⟨(J.attach.filter (fun x ↦ f (eFin x))).map ⟨Subtype.val, Subtype.val_injective⟩,
          fun b hb ↦ by obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hb; exact x.2⟩
      invFun := fun I i ↦ decide ((eFin.symm i).1 ∈ I.1)
      left_inv := fun f ↦ by ext i; cases hf : f i <;> simp [hf]
      right_inv := fun I ↦ by
        apply Subtype.ext; ext b
        refine ⟨fun hb ↦ ?_, fun hbI ↦ ?_⟩
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hb
          simpa using (Finset.mem_filter.mp hx).2
        · refine Finset.mem_map.mpr
            ⟨⟨b, I.2 hbI⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
          simpa using hbI }
  exact eSub.trans (parabolic_equiv_finset_of_isIndepSet cs J hJn.isIndepSet)

/-- Multiplicative form of the global rank-`k` Boolean interval count for finite `W`:
`Nat.card {p : W × W // IsBooleanRightWeakIntervalOfRank cs k p.1 p.2} * 2 ^ k =
  Nat.card {J : Finset B // M.graph.IsNIndepSet k J} * Nat.card W`. -/
theorem natCard_booleanRightWeakIntervalOfRank_mul_two_pow [Finite W] (k : ℕ) :
    Nat.card {p : W × W // IsBooleanRightWeakIntervalOfRank cs k p.1 p.2} * 2 ^ k =
      Nat.card {J : Finset B // M.graph.IsNIndepSet k J} * Nat.card W := by
  have : Finite B := Finite.of_injective cs.simple cs.simple_injective
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite B
  let _ := Fintype.ofFinite {p : W × W // IsBooleanRightWeakIntervalOfRank cs k p.1 p.2}
  let _ := Fintype.ofFinite {J : Finset B // M.graph.IsNIndepSet k J}
  have hbij :
      {p : W × W // IsBooleanRightWeakIntervalOfRank cs k p.1 p.2} × (Fin k → Bool) ≃
        {J : Finset B // M.graph.IsNIndepSet k J} × W :=
    (Equiv.prodCongrLeft fun _ ↦ booleanRightWeakIntervalOfRankEquivSigma cs k).trans <|
      ({ toFun := fun ⟨⟨J, v⟩, f⟩ ↦ ⟨J, v, f⟩
         invFun := fun ⟨J, v, f⟩ ↦ ⟨⟨J, v⟩, f⟩
         left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
         right_inv := fun ⟨_, _, _⟩ ↦ rfl } : _ ≃ _).trans <|
      (Equiv.sigmaCongrRight fun J ↦
        (Equiv.prodCongrRight fun _ ↦ finBoolEquivParabolicOfIsNIndepSet cs J.1 J.2).trans
          (cs.minimalCosetRepProdParabolicEquiv (J.1 : Set B))).trans
      (Equiv.sigmaEquivProd _ _)
  have hcard := Fintype.card_congr hbij
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  simpa only [Nat.card_eq_fintype_card] using hcard

/-- In any finite Coxeter group `W`, `2 ^ k` divides `i_k(Γ_W) * |W|`. -/
theorem two_pow_dvd_indepSet_mul_card (cs : CoxeterSystem M W) [Finite W] (k : ℕ) :
    2 ^ k ∣ Nat.card {J : Finset B // M.graph.IsNIndepSet k J} * Nat.card W :=
  ⟨Nat.card {p : W × W // IsBooleanRightWeakIntervalOfRank cs k p.1 p.2}, by
    rw [mul_comm (2 ^ k), natCard_booleanRightWeakIntervalOfRank_mul_two_pow cs k]⟩

/-- Exact `ℕ`-division formula for the number of rank-`k` Boolean intervals in the right weak order
of a finite Coxeter group `W`. -/
theorem natCard_booleanRightWeakIntervalOfRank [Finite W] (k : ℕ) :
    Nat.card {p : W × W // IsBooleanRightWeakIntervalOfRank cs k p.1 p.2} =
      Nat.card {J : Finset B // M.graph.IsNIndepSet k J} * Nat.card W / 2 ^ k := by
  have hpos : 0 < 2 ^ k := by positivity
  rw [← natCard_booleanRightWeakIntervalOfRank_mul_two_pow cs k, Nat.mul_div_cancel _ hpos]

/-- Exact `ℚ`-division formula for the number of rank-`k` Boolean intervals in the right weak order
of a finite Coxeter group `W`. -/
theorem ratCast_natCard_booleanRightWeakIntervalOfRank [Finite W] (k : ℕ) :
    (Nat.card {p : W × W // IsBooleanRightWeakIntervalOfRank cs k p.1 p.2} : ℚ) =
      (Nat.card {J : Finset B // M.graph.IsNIndepSet k J} * Nat.card W : ℚ) / 2 ^ k := by
  have hmul :
      (Nat.card {p : W × W // IsBooleanRightWeakIntervalOfRank cs k p.1 p.2} : ℚ) * 2 ^ k =
        (Nat.card {J : Finset B // M.graph.IsNIndepSet k J} * Nat.card W : ℚ) := by
    exact_mod_cast natCard_booleanRightWeakIntervalOfRank_mul_two_pow cs k
  exact eq_div_of_mul_eq (pow_ne_zero k (by norm_num)) hmul

private lemma natCard_isNIndepSet_eq_card_indepSetFinset [Fintype B] [DecidableEq B]
    [DecidableRel M.graph.Adj] (k : ℕ) :
    Nat.card {J : Finset B // M.graph.IsNIndepSet k J} = (M.graph.indepSetFinset k).card := by
  let e : {J : Finset B // M.graph.IsNIndepSet k J} ≃
      {J : Finset B // J ∈ M.graph.indepSetFinset k} :=
    Equiv.subtypeEquivRight fun _ ↦ SimpleGraph.mem_indepSetFinset_iff.symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Finset-enumerated `ℕ`-division formula for the number of rank-`k` Boolean intervals using
`(M.graph.indepSetFinset k).card` and `Fintype.card W`. -/
theorem card_booleanRightWeakIntervalOfRank_finset [Fintype W] [Fintype B] [DecidableEq B]
    [DecidableRel M.graph.Adj] (k : ℕ) :
    Nat.card {p : W × W // IsBooleanRightWeakIntervalOfRank cs k p.1 p.2} =
      (M.graph.indepSetFinset k).card * Fintype.card W / 2 ^ k := by
  rw [natCard_booleanRightWeakIntervalOfRank cs k,
    natCard_isNIndepSet_eq_card_indepSetFinset, Nat.card_eq_fintype_card]

/-- Finset-enumerated `ℚ`-division formula for the number of rank-`k` Boolean intervals:
`((M.graph.indepSetFinset k).card * Fintype.card W : ℚ) / 2 ^ k`. -/
theorem ratCast_card_booleanRightWeakIntervalOfRank_finset [Fintype W] [Fintype B] [DecidableEq B]
    [DecidableRel M.graph.Adj] (k : ℕ) :
    (Nat.card {p : W × W // IsBooleanRightWeakIntervalOfRank cs k p.1 p.2} : ℚ) =
      ((M.graph.indepSetFinset k).card * Fintype.card W : ℚ) / 2 ^ k := by
  rw [ratCast_natCard_booleanRightWeakIntervalOfRank cs k,
    natCard_isNIndepSet_eq_card_indepSetFinset, Nat.card_eq_fintype_card]

end MainResults

/-! ### Concrete non-vacuity and enumeration check on `Equiv.Perm (Fin 4)` -/

section NonVacuity

/-- On the symmetric group `Equiv.Perm (Fin 4)` equipped with `TauCeti.permCoxeterSystem 4`
(type `A₃` on `Fin 3`), the commuting adjacent transpositions `s₀` and `s₂` span a concrete rank-`2`
Boolean interval `[1, s₀ * s₂]`, and the global rank-`2` Boolean interval count equals
`1 * 24 / 4 = 6`. -/
theorem permCoxeterSystem_four_rank_two_booleanIntervals :
    let cs := TauCeti.permCoxeterSystem 4
    IsBooleanRightWeakIntervalOfRank cs 2 1 (cs.simple 0 * cs.simple 2) ∧
      Nat.card {p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) //
        IsBooleanRightWeakIntervalOfRank cs 2 p.1 p.2} = 6 := by
  let cs := TauCeti.permCoxeterSystem 4
  have hnot02 : ¬ (CoxeterMatrix.A 3).graph.Adj 0 2 := fun h ↦
    ((CoxeterMatrix.A 3).graph_adj.mp h).2 (TauCeti.coxeterMatrixA_eq_two (Or.inl (by decide)))
  have hadj01 : (CoxeterMatrix.A 3).graph.Adj 0 1 := (CoxeterMatrix.A 3).graph_adj.mpr
    ⟨by decide, by rw [TauCeti.coxeterMatrixA_eq_three (Or.inl (by decide))]; decide⟩
  have hadj12 : (CoxeterMatrix.A 3).graph.Adj 1 2 := (CoxeterMatrix.A 3).graph_adj.mpr
    ⟨by decide, by rw [TauCeti.coxeterMatrixA_eq_three (Or.inl (by decide))]; decide⟩
  have hcomm : ∀ s ∈ ([0, 2] : List (Fin 3)), ∀ s' ∈ ([0, 2] : List (Fin 3)),
      Commute (cs.simple s) (cs.simple s') := fun s hs s' hs' ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs hs'
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
    · exact Commute.refl _
    · exact cs.commute_simple_of_not_adj hnot02
    · exact cs.commute_simple_of_not_adj fun h ↦ hnot02 h.symm
    · exact Commute.refl _
  have hdisj : {s : Fin 3 | s ∈ ([0, 2] : List (Fin 3))} ∩ rightDescentSet cs 1 = ∅ := by
    rw [rightDescentSet_one_eq_empty, Set.inter_empty]
  have hbool : IsBooleanRightWeakIntervalOfRank cs 2 1 (cs.simple 0 * cs.simple 2) := by
    simpa [cs.wordProd_cons] using
      isBooleanRightWeakIntervalOfRank_mul_wordProd cs (v := 1) [0, 2] (by decide) hcomm hdisj
  let decAdj : DecidableRel (CoxeterMatrix.A 3).graph.Adj := fun i j ↦
    decidable_of_iff (i ≠ j ∧ CoxeterMatrix.A 3 i j ≠ 2)
      ((CoxeterMatrix.A 3).graph_adj (i := i) (j := j)).symm
  have hind_eq : @SimpleGraph.indepSetFinset _ _ _ _ decAdj 2 = {{0, 2}} := by
    ext J; rw [@SimpleGraph.mem_indepSetFinset_iff _ _ _ _ decAdj, Finset.mem_singleton]
    refine ⟨fun ⟨hJind, hJcard⟩ ↦ ?_, ?_⟩
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hJcard
      have hnadj := hJind (Finset.mem_insert_self a {b})
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) hab
      fin_cases a <;> fin_cases b <;>
        first | exact absurd rfl hab | exact absurd hadj01 hnadj | exact absurd hadj01.symm hnadj |
          exact absurd hadj12 hnadj | exact absurd hadj12.symm hnadj | rfl |
          exact Finset.pair_comm 2 0
    · rintro rfl; refine ⟨fun x hx y hy hxy ↦ ?_, by decide⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact absurd rfl hxy | exact hnot02 | exact fun h ↦ hnot02 h.symm
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Fintype.card_perm, Fintype.card_fin]; decide
  refine ⟨hbool, ?_⟩
  rw [@card_booleanRightWeakIntervalOfRank_finset _ _ _ _ cs _ _ _ decAdj 2, hind_eq,
    Finset.card_singleton, hcard_perm]
  decide

end NonVacuity

end Papers.arxiv_2403_07989
