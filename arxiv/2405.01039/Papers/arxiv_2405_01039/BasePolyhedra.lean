module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasuko Matsui, Takeshi Naitoh, Ping Zhan,
   "A first efficient algorithm for enumerating all the extreme points of a bisubmodular
   polyhedron", arXiv:2405.01039, https://arxiv.org/abs/2405.01039. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2405_01039.ExtremePoints

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base Polyhedra Decomposition and Tight `2^n n!` Vertex Bound

This module formalizes eq. `eq:orth` and the Proposition (eq. `eq:bisub_strict_ex`) in Section 2.1
of Yasuko Matsui, Takeshi Naitoh, and Ping Zhan, *"A first efficient algorithm for enumerating
all the extreme points of a bisubmodular polyhedron"* (`arXiv:2405.01039`):

## Main results

* `finite_extremePoints_bisubmodularPolyhedron`: `P_*(f)` has finitely many extreme points.
* `bisubmodularPolyhedron_eq_convexHull_extremePoints`: `P_*(f)` is the convex hull of its
  extreme points.
* `bisubmodularPolyhedron_eq_convexHull_basePolyhedra` (eq. `eq:orth`):
  `P_*(f) = convexHull ℝ (⋃_{(S, T) orthant} B_{(S, T)}(f))`.
* `ncard_extremePoints_bisubmodularPolyhedron_le`, `strictBisubmodularEx`,
  `isStrictBisubmodular_strictBisubmodularEx`, `ncard_extremePoints_strictBisubmodularEx_eq`
  (Proposition, Section 2.1, eq. `eq:bisub_strict_ex`):
  `|extremePoints ℝ (P_*(f))| ≤ 2^n n!`, attained with equality by
  `f'(X, Y) = ∑_{i=1}^{|X ∪ Y|} (n + 1 - i)`.
-/

public section

namespace Papers.arxiv_2405_01039

open Finset Set

section BasePolyhedra

variable {N : Type*} [Fintype N]

/-- Build a maximal signed chain from a sign assignment `σ : N → Bool` and an ordering
`π : Fin (Fintype.card N) ≃ N`. -/
def chainOfSignedPerm (σ : N → Bool) (π : Fin (Fintype.card N) ≃ N) :
    Fin (Fintype.card N + 1) → SignedSubset N := fun k =>
  { pos := Finset.univ.filter (fun i => (π.symm i).val < k.val ∧ σ i = true)
    neg := Finset.univ.filter (fun i => (π.symm i).val < k.val ∧ σ i = false)
    disjoint := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have e1 := (Finset.mem_filter.1 h1).2.2
      have e2 := (Finset.mem_filter.1 h2).2.2
      exact Bool.noConfusion (e1.symm.trans e2) }

theorem isMaximalSignedChain_chainOfSignedPerm (σ : N → Bool) (π : Fin (Fintype.card N) ≃ N) :
    IsMaximalSignedChain (chainOfSignedPerm σ π) := by
  classical
  refine isMaximalSignedChain_iff.2 ⟨?_, ?_⟩
  · ext i <;> simp [chainOfSignedPerm]
  · intro a b hab
    refine SignedSubset.lt_iff_le_and_support_ssubset.2 ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi
      simp only [chainOfSignedPerm, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨lt_trans hi.1 hab, hi.2⟩
    · intro i hi
      simp only [chainOfSignedPerm, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨lt_trans hi.1 hab, hi.2⟩
    · have hsupp : ∀ r : Fin (Fintype.card N + 1),
          (chainOfSignedPerm σ π r).support =
            Finset.univ.filter (fun i => (π.symm i).val < r.val) := by
        intro r; ext i
        simp only [chainOfSignedPerm, SignedSubset.mem_support, Finset.mem_filter,
          Finset.mem_univ, true_and]
        cases σ i <;> simp
      rw [hsupp a, hsupp b]
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun i hi => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact lt_trans hi hab
      · have ha_lt : a.val < Fintype.card N := by omega
        let i₀ := π ⟨a.val, ha_lt⟩
        have h1 : i₀ ∈ Finset.univ.filter (fun i => (π.symm i).val < b.val) := by
          simp [i₀, hab]
        have h2 : i₀ ∉ Finset.univ.filter (fun i => (π.symm i).val < a.val) := by
          simp [i₀]
        exact h2 (heq ▸ h1)

/-- Every maximal signed chain equals `chainOfSignedPerm σ π` for some sign assignment `σ`
and ordering `π`. -/
theorem exists_chainOfSignedPerm_eq {c : Fin (Fintype.card N + 1) → SignedSubset N}
    (hc : IsMaximalSignedChain c) :
    ∃ (σ : N → Bool) (π : Fin (Fintype.card N) ≃ N), c = chainOfSignedPerm σ π := by
  classical
  have hstep := fun k => step_of_isMaximalSignedChain hc k
  choose elem helem_not helem_eq using hstep
  have hmem_succ : ∀ k : Fin (Fintype.card N), elem k ∈ (c k.succ).support := by
    intro k
    rcases helem_eq k with hp | hn
    · rw [hp, SignedSubset.support_insertPos]; exact Finset.mem_insert_self _ _
    · rw [hn, SignedSubset.support_insertNeg]; exact Finset.mem_insert_self _ _
  have hinj : Function.Injective elem := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : a.succ ≤ b.castSucc := Fin.succ_le_castSucc_iff.2 hlt
      exact helem_not b
        (hab ▸ SignedSubset.support_mono ((isMaximalSignedChain_iff.1 hc).2.monotone hle)
          (hmem_succ a))
    · have hle : b.succ ≤ a.castSucc := Fin.succ_le_castSucc_iff.2 hgt
      exact helem_not a
        (hab.symm ▸ SignedSubset.support_mono ((isMaximalSignedChain_iff.1 hc).2.monotone hle)
          (hmem_succ b))
  let π : Fin (Fintype.card N) ≃ N :=
    Equiv.ofBijective elem ((Fintype.bijective_iff_injective_and_card elem).2
      ⟨hinj, Fintype.card_fin _⟩)
  let σ : N → Bool := fun i => decide (i ∈ (c (Fin.last (Fintype.card N))).pos)
  refine ⟨σ, π, ?_⟩
  funext ⟨k, hk⟩
  induction k with
  | zero =>
    change c 0 = chainOfSignedPerm σ π 0
    rw [(isMaximalSignedChain_iff.1 hc).1]
    ext i <;> simp [chainOfSignedPerm]
  | succ m ih =>
    let kf : Fin (Fintype.card N) := ⟨m, Nat.lt_of_succ_lt_succ hk⟩
    have hprev := ih (Nat.lt_of_succ_lt hk)
    change c kf.succ = chainOfSignedPerm σ π kf.succ
    have hprev' : c kf.castSucc = chainOfSignedPerm σ π kf.castSucc := hprev
    have helem_k : elem kf = π kf := rfl
    have hlast_le : c kf.succ ≤ c (Fin.last (Fintype.card N)) :=
      (isMaximalSignedChain_iff.1 hc).2.monotone (Fin.le_last _)
    rcases helem_eq kf with hpos | hneg
    · have hσe : σ (elem kf) = true := by
        simp only [σ, decide_eq_true_eq]
        exact hlast_le.1 (by
          rw [hpos, SignedSubset.pos_insertPos]; exact Finset.mem_insert_self _ _)
      ext i
      · rw [hpos, SignedSubset.pos_insertPos, hprev']
        simp only [chainOfSignedPerm, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.val_castSucc, Fin.val_succ]
        constructor
        · rintro (rfl | ⟨hlt, hσ⟩)
          · refine ⟨?_, hσe⟩
            rw [helem_k, Equiv.symm_apply_apply]; exact Nat.lt_succ_self _
          · exact ⟨Nat.lt_succ_of_lt hlt, hσ⟩
        · rintro ⟨hlt, hσ⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt' | heq
          · exact Or.inr ⟨hlt', hσ⟩
          · left
            have hsym : π.symm i = kf := Fin.ext heq
            calc i = π (π.symm i) := (π.apply_symm_apply i).symm
              _ = π kf := congrArg π hsym
              _ = elem kf := rfl
      · rw [hpos, SignedSubset.neg_insertPos, hprev']
        simp only [chainOfSignedPerm, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.val_castSucc, Fin.val_succ]
        constructor
        · rintro ⟨_, hlt, hσ⟩
          exact ⟨Nat.lt_succ_of_lt hlt, hσ⟩
        · rintro ⟨hlt, hσ⟩
          have hne : i ≠ elem kf := by
            intro h; subst h; exact Bool.noConfusion (hσ.symm.trans hσe)
          refine ⟨hne, ?_, hσ⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt' | heq
          · exact hlt'
          · exfalso; apply hne
            have hsym : π.symm i = kf := Fin.ext heq
            calc i = π (π.symm i) := (π.apply_symm_apply i).symm
              _ = π kf := congrArg π hsym
              _ = elem kf := rfl
    · have hσe : σ (elem kf) = false := by
        simp only [σ, decide_eq_false_iff_not]
        have hmem_neg : elem kf ∈ (c (Fin.last (Fintype.card N))).neg :=
          hlast_le.2 (by rw [hneg, SignedSubset.neg_insertNeg]; exact Finset.mem_insert_self _ _)
        exact Finset.disjoint_right.1 (c (Fin.last _)).disjoint hmem_neg
      ext i
      · rw [hneg, SignedSubset.pos_insertNeg, hprev']
        simp only [chainOfSignedPerm, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.val_castSucc, Fin.val_succ]
        constructor
        · rintro ⟨_, hlt, hσ⟩
          exact ⟨Nat.lt_succ_of_lt hlt, hσ⟩
        · rintro ⟨hlt, hσ⟩
          have hne : i ≠ elem kf := by
            intro h; subst h; exact Bool.noConfusion (hσ.symm.trans hσe)
          refine ⟨hne, ?_, hσ⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt' | heq
          · exact hlt'
          · exfalso; apply hne
            have hsym : π.symm i = kf := Fin.ext heq
            calc i = π (π.symm i) := (π.apply_symm_apply i).symm
              _ = π kf := congrArg π hsym
              _ = elem kf := rfl
      · rw [hneg, SignedSubset.neg_insertNeg, hprev']
        simp only [chainOfSignedPerm, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.val_castSucc, Fin.val_succ]
        constructor
        · rintro (rfl | ⟨hlt, hσ⟩)
          · refine ⟨?_, hσe⟩
            rw [helem_k, Equiv.symm_apply_apply]; exact Nat.lt_succ_self _
          · exact ⟨Nat.lt_succ_of_lt hlt, hσ⟩
        · rintro ⟨hlt, hσ⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt' | heq
          · exact Or.inr ⟨hlt', hσ⟩
          · left
            have hsym : π.symm i = kf := Fin.ext heq
            calc i = π (π.symm i) := (π.apply_symm_apply i).symm
              _ = π kf := congrArg π hsym
              _ = elem kf := rfl

/-- The extreme points of `P_*(f)` are contained in the image of `(N → Bool) × (Fin n ≃ N)`. -/
theorem extremePoints_subset_range_signedPerm [DecidableEq N] {f : SignedSubset N → ℝ}
    (hf : IsBisubmodularSystem f) :
    extremePoints ℝ (bisubmodularPolyhedron f) ⊆
      Set.range (fun p : (N → Bool) × (Fin (Fintype.card N) ≃ N) =>
        chainVector f (chainOfSignedPerm p.1 p.2)) := by
  intro x hx
  obtain ⟨c, hc, hm⟩ := (mem_extremePoints_bisubmodularPolyhedron_iff hf).1 hx
  obtain ⟨σ, π, rfl⟩ := exists_chainOfSignedPerm_eq hc
  refine ⟨(σ, π), ?_⟩
  exact eq_of_matchesChain hf.map_empty hc (matchesChain_chainVector hc) hm

/-- **Proposition (Section 2.1, upper bound)**: The number of extreme points of `P_*(f)` is at
most `2^n n!`. -/
theorem ncard_extremePoints_bisubmodularPolyhedron_le [DecidableEq N] {f : SignedSubset N → ℝ}
    (hf : IsBisubmodularSystem f) :
    (extremePoints ℝ (bisubmodularPolyhedron f)).ncard ≤
      2 ^ Fintype.card N * (Fintype.card N).factorial := by
  let g : (N → Bool) × (Fin (Fintype.card N) ≃ N) → (N → ℝ) :=
    fun p => chainVector f (chainOfSignedPerm p.1 p.2)
  have h1 : (extremePoints ℝ (bisubmodularPolyhedron f)).ncard ≤ (Set.range g).ncard :=
    Set.ncard_le_ncard (extremePoints_subset_range_signedPerm hf) (Set.finite_range g)
  have h2 : (Set.range g).ncard ≤
      Fintype.card ((N → Bool) × (Fin (Fintype.card N) ≃ N)) := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.toFinite _)).trans
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  have hcard : Fintype.card ((N → Bool) × (Fin (Fintype.card N) ≃ N)) =
      2 ^ Fintype.card N * (Fintype.card N).factorial := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_equiv (Fintype.equivFin N).symm, Fintype.card_fin]
  exact h1.trans (h2.trans hcard.le)

/-- The tightness witness function `f'(X, Y) = ∑_{i=1}^{|X ∪ Y|} (n + 1 - i)`
(Proposition, Section 2.1, eq. `eq:bisub_strict_ex`). -/
def strictBisubmodularEx [DecidableEq N] (A : SignedSubset N) : ℝ :=
  ∑ i ∈ Finset.range A.support.card, ((Fintype.card N - i : ℕ) : ℝ)

private lemma strictBisubmodularEx_formula (k : ℕ) (hk : k ≤ Fintype.card N) :
    2 * ∑ i ∈ Finset.range k, ((Fintype.card N - i : ℕ) : ℝ) =
      (k : ℝ) * (2 * (Fintype.card N : ℝ) + 1 - (k : ℝ)) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih (Nat.le_of_succ_le hk)]
    have hcast : ((Fintype.card N - m : ℕ) : ℝ) = (Fintype.card N : ℝ) - (m : ℝ) :=
      Nat.cast_sub (Nat.le_of_succ_le hk)
    rw [hcast]
    push_cast
    ring

/-- `f'` from eq. `eq:bisub_strict_ex` is strictly bisubmodular. -/
theorem isStrictBisubmodular_strictBisubmodularEx [DecidableEq N] :
    IsStrictBisubmodular (strictBisubmodularEx (N := N)) := by
  have hcards : ∀ A B : SignedSubset N,
      let a := A.support.card
      let b := B.support.card
      let c := (A.support ∩ B.support).card
      let d := ((A.pos ∩ B.neg) ∪ (A.neg ∩ B.pos)).card
      (A.reducedUnion B).support.card + d = a + b - c ∧
      (A.reducedInter B).support.card + d = c ∧
      d ≤ c ∧ c ≤ a ∧ c ≤ b ∧ a + b - c ≤ Fintype.card N := by
    intro A B
    let C := (A.pos ∩ B.neg) ∪ (A.neg ∩ B.pos)
    have hC_sub : C ⊆ A.support ∩ B.support := by
      intro i hi
      simp only [C, Finset.mem_union, Finset.mem_inter, SignedSubset.mem_support] at hi ⊢
      tauto
    have hI_eq : (A.reducedInter B).support = (A.support ∩ B.support) \ C := by
      ext i
      simp only [C, SignedSubset.mem_support, SignedSubset.mem_reducedInter_pos,
        SignedSubset.mem_reducedInter_neg, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
      have hA : i ∈ A.pos → i ∉ A.neg := fun h => Finset.disjoint_left.1 A.disjoint h
      have hB : i ∈ B.pos → i ∉ B.neg := fun h => Finset.disjoint_left.1 B.disjoint h
      tauto
    have hU_eq : (A.reducedUnion B).support = (A.support ∪ B.support) \ C := by
      ext i
      simp only [C, SignedSubset.mem_support, SignedSubset.mem_reducedUnion_pos,
        SignedSubset.mem_reducedUnion_neg, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      have hA : i ∈ A.pos → i ∉ A.neg := fun h => Finset.disjoint_left.1 A.disjoint h
      have hB : i ∈ B.pos → i ∉ B.neg := fun h => Finset.disjoint_left.1 B.disjoint h
      tauto
    have hC_sub_u : C ⊆ A.support ∪ B.support :=
      hC_sub.trans (Finset.inter_subset_left.trans Finset.subset_union_left)
    have hcu := Finset.card_union_add_card_inter A.support B.support
    have hcardU := Finset.card_sdiff_add_card_eq_card hC_sub_u
    have hcardI := Finset.card_sdiff_add_card_eq_card hC_sub
    have hle_univ : (A.support ∪ B.support).card ≤ Fintype.card N := Finset.card_le_univ _
    have hle_a : (A.support ∩ B.support).card ≤ A.support.card :=
      Finset.card_le_card Finset.inter_subset_left
    have hle_b : (A.support ∩ B.support).card ≤ B.support.card :=
      Finset.card_le_card Finset.inter_subset_right
    have hd_le : C.card ≤ (A.support ∩ B.support).card := Finset.card_le_card hC_sub
    refine ⟨?_, ?_, hd_le, hle_a, hle_b, by omega⟩
    · rw [hU_eq]
      change ((A.support ∪ B.support) \ C).card + C.card = _
      omega
    · rw [hI_eq]; exact hcardI
  have hdiff : ∀ A B : SignedSubset N,
      2 * (strictBisubmodularEx A + strictBisubmodularEx B -
        strictBisubmodularEx (A.reducedUnion B) - strictBisubmodularEx (A.reducedInter B)) =
      2 * (((A.pos ∩ B.neg) ∪ (A.neg ∩ B.pos)).card : ℝ) *
        (2 * (Fintype.card N : ℝ) + 1 - (A.support.card : ℝ) - (B.support.card : ℝ) +
          (((A.pos ∩ B.neg) ∪ (A.neg ∩ B.pos)).card : ℝ)) +
      2 * ((A.support.card : ℝ) - ((A.support ∩ B.support).card : ℝ)) *
        ((B.support.card : ℝ) - ((A.support ∩ B.support).card : ℝ)) := by
    intro A B
    have hc := hcards A B
    set a := A.support.card
    set b := B.support.card
    set c := (A.support ∩ B.support).card
    set d := ((A.pos ∩ B.neg) ∪ (A.neg ∩ B.pos)).card
    set u := (A.reducedUnion B).support.card
    set v := (A.reducedInter B).support.card
    have hfa := strictBisubmodularEx_formula (N := N) a (Finset.card_le_univ _)
    have hfb := strictBisubmodularEx_formula (N := N) b (Finset.card_le_univ _)
    have hfu := strictBisubmodularEx_formula (N := N) u (Finset.card_le_univ _)
    have hfv := strictBisubmodularEx_formula (N := N) v (Finset.card_le_univ _)
    have hu_eq : (u : ℝ) = (a : ℝ) + (b : ℝ) - (c : ℝ) - (d : ℝ) := by
      have : u + c + d = a + b := by omega
      have hR : (u : ℝ) + (c : ℝ) + (d : ℝ) = (a : ℝ) + (b : ℝ) := by exact_mod_cast this
      linarith
    have hv_eq : (v : ℝ) = (c : ℝ) - (d : ℝ) := by
      have : v + d = c := hc.2.1
      have hR : (v : ℝ) + (d : ℝ) = (c : ℝ) := by exact_mod_cast this
      linarith
    unfold strictBisubmodularEx
    linear_combination hfa + hfb - hfu - hfv +
      ((u : ℝ) + (a : ℝ) + (b : ℝ) - (c : ℝ) - (d : ℝ) - 2 * (Fintype.card N : ℝ) - 1) * hu_eq +
      ((v : ℝ) + (c : ℝ) - (d : ℝ) - 2 * (Fintype.card N : ℝ) - 1) * hv_eq
  rw [isStrictBisubmodular_iff]
  refine ⟨isBisubmodular_iff.2 fun A B => ?_, fun A B hAB hBA => ?_⟩
  · have hc := hcards A B
    have hd := hdiff A B
    set a := A.support.card
    set b := B.support.card
    set c := (A.support ∩ B.support).card
    set d := ((A.pos ∩ B.neg) ∪ (A.neg ∩ B.pos)).card
    have h1 : (0 : ℝ) ≤ (a : ℝ) - (c : ℝ) := sub_nonneg.2 (Nat.cast_le.2 hc.2.2.2.1)
    have h2 : (0 : ℝ) ≤ (b : ℝ) - (c : ℝ) := sub_nonneg.2 (Nat.cast_le.2 hc.2.2.2.2.1)
    have h3 : (1 : ℝ) ≤ 2 * (Fintype.card N : ℝ) + 1 - (a : ℝ) - (b : ℝ) + (d : ℝ) := by
      have haR : (a : ℝ) ≤ (Fintype.card N : ℝ) := Nat.cast_le.2 (Finset.card_le_univ _)
      have hbR : (b : ℝ) ≤ (Fintype.card N : ℝ) := Nat.cast_le.2 (Finset.card_le_univ _)
      have hdR : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
      linarith
    have h4 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hc := hcards A B
    have hd := hdiff A B
    set a := A.support.card
    set b := B.support.card
    set c := (A.support ∩ B.support).card
    set d := ((A.pos ∩ B.neg) ∪ (A.neg ∩ B.pos)).card
    have h1 : (0 : ℝ) ≤ (a : ℝ) - (c : ℝ) := sub_nonneg.2 (Nat.cast_le.2 hc.2.2.2.1)
    have h2 : (0 : ℝ) ≤ (b : ℝ) - (c : ℝ) := sub_nonneg.2 (Nat.cast_le.2 hc.2.2.2.2.1)
    have h3 : (1 : ℝ) ≤ 2 * (Fintype.card N : ℝ) + 1 - (a : ℝ) - (b : ℝ) + (d : ℝ) := by
      have haR : (a : ℝ) ≤ (Fintype.card N : ℝ) := Nat.cast_le.2 (Finset.card_le_univ _)
      have hbR : (b : ℝ) ≤ (Fintype.card N : ℝ) := Nat.cast_le.2 (Finset.card_le_univ _)
      have hdR : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
      linarith
    by_cases hd0 : 0 < d
    · have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd0
      nlinarith
    · push Not at hd0
      have hd_eq : d = 0 := Nat.eq_zero_of_le_zero hd0
      have hC_empty : (A.pos ∩ B.neg) ∪ (A.neg ∩ B.pos) = ∅ := Finset.card_eq_zero.1 hd_eq
      have hca : c < a := by
        by_contra hge
        have heq : A.support ∩ B.support = A.support :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hsub : A.support ⊆ B.support := Finset.inter_eq_left.1 heq
        apply hAB
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · rcases SignedSubset.mem_support.1
            (hsub (SignedSubset.mem_support.2 (Or.inl hi))) with hp | hn
          · exact hp
          · exfalso
            have hmem : i ∈ (A.pos ∩ B.neg) ∪ (A.neg ∩ B.pos) :=
              Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hi, hn⟩)
            rw [hC_empty] at hmem; exact Finset.notMem_empty i hmem
        · rcases SignedSubset.mem_support.1
            (hsub (SignedSubset.mem_support.2 (Or.inr hi))) with hp | hn
          · exfalso
            have hmem : i ∈ (A.pos ∩ B.neg) ∪ (A.neg ∩ B.pos) :=
              Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hi, hp⟩)
            rw [hC_empty] at hmem; exact Finset.notMem_empty i hmem
          · exact hn
      have hcb : c < b := by
        by_contra hge
        have heq : A.support ∩ B.support = B.support :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        have hsub : B.support ⊆ A.support := Finset.inter_eq_right.1 heq
        apply hBA
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · rcases SignedSubset.mem_support.1
            (hsub (SignedSubset.mem_support.2 (Or.inl hi))) with hp | hn
          · exact hp
          · exfalso
            have hmem : i ∈ (A.pos ∩ B.neg) ∪ (A.neg ∩ B.pos) :=
              Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hn, hi⟩)
            rw [hC_empty] at hmem; exact Finset.notMem_empty i hmem
        · rcases SignedSubset.mem_support.1
            (hsub (SignedSubset.mem_support.2 (Or.inr hi))) with hp | hn
          · exfalso
            have hmem : i ∈ (A.pos ∩ B.neg) ∪ (A.neg ∩ B.pos) :=
              Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hp, hi⟩)
            rw [hC_empty] at hmem; exact Finset.notMem_empty i hmem
          · exact hn
      have h1' : (0 : ℝ) < (a : ℝ) - (c : ℝ) := sub_pos.2 (Nat.cast_lt.2 hca)
      have h2' : (0 : ℝ) < (b : ℝ) - (c : ℝ) := sub_pos.2 (Nat.cast_lt.2 hcb)
      nlinarith

/-- `f'` from eq. `eq:bisub_strict_ex` forms a bisubmodular system (`f'(∅, ∅) = 0`). -/
theorem isBisubmodularSystem_strictBisubmodularEx [DecidableEq N] :
    IsBisubmodularSystem (strictBisubmodularEx (N := N)) :=
  isBisubmodularSystem_iff.2
    ⟨isStrictBisubmodular_strictBisubmodularEx.isBisubmodular, by simp [strictBisubmodularEx]⟩

/-- **Proposition (Section 2.1, tightness)**: The strict bisubmodular function `f'` of
eq. `eq:bisub_strict_ex` attains exactly `2^n n!` extreme points. -/
theorem ncard_extremePoints_strictBisubmodularEx_eq [DecidableEq N] :
    (extremePoints ℝ (bisubmodularPolyhedron (strictBisubmodularEx (N := N)))).ncard =
      2 ^ Fintype.card N * (Fintype.card N).factorial := by
  let f' := strictBisubmodularEx (N := N)
  have hf' : IsBisubmodularSystem f' := isBisubmodularSystem_strictBisubmodularEx
  let g : (N → Bool) × (Fin (Fintype.card N) ≃ N) → (N → ℝ) :=
    fun p => chainVector f' (chainOfSignedPerm p.1 p.2)
  have hg_eval : ∀ (σ : N → Bool) (π : Fin (Fintype.card N) ≃ N) (k : Fin (Fintype.card N)),
      g (σ, π) (π k) = (if σ (π k) then 1 else -1) * ((Fintype.card N - k.val : ℕ) : ℝ) := by
    intro σ π k
    have hc := isMaximalSignedChain_chainOfSignedPerm σ π
    have hm := matchesChain_chainVector (f := f') hc
    have hall := (matchesChain_iff_forall_evalSigned_eq hf'.map_empty hc).1 hm
    have hcard_c : ∀ r : Fin (Fintype.card N + 1), (chainOfSignedPerm σ π r).support.card = r.val :=
      card_support_of_isMaximalSignedChain hc
    have hfdiff : f' (chainOfSignedPerm σ π k.succ) - f' (chainOfSignedPerm σ π k.castSucc) =
        ((Fintype.card N - k.val : ℕ) : ℝ) := by
      unfold f' strictBisubmodularEx
      rw [hcard_c k.succ, hcard_c k.castSucc, Fin.val_succ, Fin.val_castSucc,
        Finset.sum_range_succ]
      ring
    have he_not : π k ∉ (chainOfSignedPerm σ π k.castSucc).support := by
      simp [chainOfSignedPerm, SignedSubset.mem_support]
    have hsucc_eq : chainOfSignedPerm σ π k.succ =
        if σ (π k) then (chainOfSignedPerm σ π k.castSucc).insertPos (π k)
        else (chainOfSignedPerm σ π k.castSucc).insertNeg (π k) := by
      cases hσ : σ (π k)
      · ext i
        · simp only [Bool.false_eq_true, ↓reduceIte, chainOfSignedPerm, SignedSubset.pos_insertNeg,
            Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, Fin.val_succ,
            Fin.val_castSucc]
          constructor
          · rintro ⟨hlt, hσi⟩
            have hne : i ≠ π k := fun h => by rw [h, hσ] at hσi; exact Bool.noConfusion hσi
            refine ⟨hne, ?_, hσi⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt' | heq
            · exact hlt'
            · exact absurd (by rw [← π.apply_symm_apply i, Fin.ext heq]) hne
          · rintro ⟨_, hlt, hσi⟩; exact ⟨Nat.lt_succ_of_lt hlt, hσi⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, chainOfSignedPerm, SignedSubset.neg_insertNeg,
            Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, true_and, Fin.val_succ,
            Fin.val_castSucc]
          constructor
          · rintro ⟨hlt, hσi⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt' | heq
            · exact Or.inr ⟨hlt', hσi⟩
            · left; rw [← π.apply_symm_apply i, Fin.ext heq]
          · rintro (rfl | ⟨hlt, hσi⟩)
            · simp [hσ]
            · exact ⟨Nat.lt_succ_of_lt hlt, hσi⟩
      · ext i
        · simp only [↓reduceIte, chainOfSignedPerm, SignedSubset.pos_insertPos,
            Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, true_and, Fin.val_succ,
            Fin.val_castSucc]
          constructor
          · rintro ⟨hlt, hσi⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt' | heq
            · exact Or.inr ⟨hlt', hσi⟩
            · left; rw [← π.apply_symm_apply i, Fin.ext heq]
          · rintro (rfl | ⟨hlt, hσi⟩)
            · simp [hσ]
            · exact ⟨Nat.lt_succ_of_lt hlt, hσi⟩
        · simp only [↓reduceIte, chainOfSignedPerm, SignedSubset.neg_insertPos,
            Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, Fin.val_succ,
            Fin.val_castSucc]
          constructor
          · rintro ⟨hlt, hσi⟩
            have hne : i ≠ π k := fun h => by rw [h, hσ] at hσi; exact Bool.noConfusion hσi
            refine ⟨hne, ?_, hσi⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt' | heq
            · exact hlt'
            · exact absurd (by rw [← π.apply_symm_apply i, Fin.ext heq]) hne
          · rintro ⟨_, hlt, hσi⟩; exact ⟨Nat.lt_succ_of_lt hlt, hσi⟩
    have hdiff_x : evalSigned (g (σ, π)) (chainOfSignedPerm σ π k.succ) -
        evalSigned (g (σ, π)) (chainOfSignedPerm σ π k.castSucc) =
        ((Fintype.card N - k.val : ℕ) : ℝ) := by
      rw [hall k.succ, hall k.castSucc, hfdiff]
    rw [hsucc_eq] at hdiff_x
    cases hσ : σ (π k) <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hdiff_x ⊢
    · rw [evalSigned_insertNeg_of_notMem _ he_not] at hdiff_x; linarith
    · rw [evalSigned_insertPos_of_notMem _ he_not] at hdiff_x; linarith
  have hginj : Function.Injective g := by
    intro ⟨σ₁, π₁⟩ ⟨σ₂, π₂⟩ heq
    have habs : ∀ i : N, |g (σ₁, π₁) i| = ((Fintype.card N - (π₁.symm i).val : ℕ) : ℝ) := by
      intro i
      have h := hg_eval σ₁ π₁ (π₁.symm i)
      rw [π₁.apply_symm_apply] at h
      rw [h, abs_mul, Nat.abs_cast]
      cases σ₁ i <;> simp
    have habs2 : ∀ i : N, |g (σ₂, π₂) i| = ((Fintype.card N - (π₂.symm i).val : ℕ) : ℝ) := by
      intro i
      have h := hg_eval σ₂ π₂ (π₂.symm i)
      rw [π₂.apply_symm_apply] at h
      rw [h, abs_mul, Nat.abs_cast]
      cases σ₂ i <;> simp
    have hπ : π₁ = π₂ := by
      apply Equiv.symm_bijective.injective
      ext i
      have h1 : ((Fintype.card N - (π₁.symm i).val : ℕ) : ℝ) =
          ((Fintype.card N - (π₂.symm i).val : ℕ) : ℝ) := by
        rw [← habs i, heq, habs2 i]
      have h2 : Fintype.card N - (π₁.symm i).val = Fintype.card N - (π₂.symm i).val :=
        Nat.cast_injective h1
      have hlt1 := (π₁.symm i).isLt
      have hlt2 := (π₂.symm i).isLt
      omega
    subst hπ
    have hσ : σ₁ = σ₂ := by
      funext i
      have h1 := hg_eval σ₁ π₁ (π₁.symm i)
      have h2 := hg_eval σ₂ π₁ (π₁.symm i)
      rw [π₁.apply_symm_apply] at h1 h2
      have hpos : (0 : ℝ) < (Fintype.card N : ℝ) - ((π₁.symm i).val : ℝ) := by
        have hsub : (0 : ℝ) < ((Fintype.card N - (π₁.symm i).val : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_pos_of_lt (π₁.symm i).isLt
        rw [Nat.cast_sub (le_of_lt (π₁.symm i).isLt)] at hsub
        exact hsub
      have hval := congrFun heq i
      rw [h1, h2] at hval
      rw [Nat.cast_sub (le_of_lt (π₁.symm i).isLt)] at hval
      cases h1' : σ₁ i <;> cases h2' : σ₂ i <;> simp [h1', h2'] at hval ⊢
      · linarith
      · linarith
    simp [hσ]
  have hrange_eq : extremePoints ℝ (bisubmodularPolyhedron f') = Set.range g := by
    refine Subset.antisymm (extremePoints_subset_range_signedPerm hf') ?_
    rintro _ ⟨⟨σ, π⟩, rfl⟩
    exact (mem_extremePoints_bisubmodularPolyhedron_iff hf').2
      ⟨chainOfSignedPerm σ π, isMaximalSignedChain_chainOfSignedPerm σ π,
        matchesChain_chainVector (isMaximalSignedChain_chainOfSignedPerm σ π)⟩
  rw [hrange_eq, Set.ncard_range_of_injective hginj, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_equiv (Fintype.equivFin N).symm, Fintype.card_fin]

end BasePolyhedra

section FiniteHull

variable {N : Type*} [DecidableEq N]

/-- Every bisubmodular polyhedron on a finite ground set has finitely many extreme points. -/
theorem finite_extremePoints_bisubmodularPolyhedron [Finite N] {f : SignedSubset N → ℝ}
    (hf : IsBisubmodularSystem f) :
    (extremePoints ℝ (bisubmodularPolyhedron f)).Finite := by
  have := Fintype.ofFinite N
  exact (Set.finite_range _).subset (extremePoints_subset_range_signedPerm hf)

/-- `P_*(f)` is the convex hull of its extreme points. -/
theorem bisubmodularPolyhedron_eq_convexHull_extremePoints [Finite N] {f : SignedSubset N → ℝ}
    (hf : IsBisubmodularSystem f) :
    bisubmodularPolyhedron f = convexHull ℝ (extremePoints ℝ (bisubmodularPolyhedron f)) := by
  have := Fintype.ofFinite N
  have hkm := closure_convexHull_extremePoints (isCompact_bisubmodularPolyhedron f)
    (convex_bisubmodularPolyhedron f)
  have hclosed : IsClosed (convexHull ℝ (extremePoints ℝ (bisubmodularPolyhedron f))) :=
    ((finite_extremePoints_bisubmodularPolyhedron hf).isCompact_convexHull ℝ).isClosed
  rw [hclosed.closure_eq] at hkm
  exact hkm.symm

/-- **Equation `eq:orth` (Section 2.1)**: `P_*(f)` is the convex hull of the union of its
orthant base polyhedra `B_{(S, T)}(f)`. -/
theorem bisubmodularPolyhedron_eq_convexHull_basePolyhedra [Fintype N] {f : SignedSubset N → ℝ}
    (hf : IsBisubmodularSystem f) :
    bisubmodularPolyhedron f =
      convexHull ℝ (⋃ (A : SignedSubset N) (_ : IsOrthant A), basePolyhedron f A) := by
  refine Subset.antisymm ?_ ?_
  · rw [bisubmodularPolyhedron_eq_convexHull_extremePoints hf]
    refine convexHull_mono fun x hx => ?_
    obtain ⟨O, hO, hOm⟩ := exists_orthant_mem_tightFamily_of_extreme hf hx
    exact Set.mem_iUnion₂.2 ⟨O, hO, mem_basePolyhedron_iff.2 ⟨hx.1, mem_tightFamily_iff.1 hOm⟩⟩
  · refine convexHull_min ?_ (convex_bisubmodularPolyhedron f)
    intro x hx
    obtain ⟨O, _, hxO⟩ := Set.mem_iUnion₂.1 hx
    exact (mem_basePolyhedron_iff.1 hxO).1

end FiniteHull

end Papers.arxiv_2405_01039
