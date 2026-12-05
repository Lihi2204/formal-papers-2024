module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, Kurt Mehlhorn, Nidhi
   Rathi, "Welfare-Optimal Serial Dictatorships have Polynomial Query Complexity",
   arXiv:2407.04474, https://arxiv.org/abs/2407.04474. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.RandomAssignment.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2407_04474.Algorithm
public import Papers.arxiv_2407_04474.Defs
public import Papers.arxiv_2407_04474.Invariants
public import Papers.arxiv_2407_04474.PoSD

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank Metrics, Observation 4.11, and Progress Lemma (Lemma 4.8)

This module formalizes the rank-distance metrics, Observation 4.11 (`obs:rank`), and the repaired
Progress Lemma (Lemma 4.8, `lem:progress`) of Caragiannis, Mehlhorn, and Rathi
(`arXiv:2407.04474`):

* **Observation 4.11** (`obs:rank`, `main.tex:561-565`): bounds on both the `ℓ₁` rank distance
  `∑ j, |r'_i(j) - r_i(j)| ≤ n^2` and the inversion count `rankInversions ≤ n(n - 1)/2 ≤ n^2`.
* **Case (C4) swap strict decrease**: swapping an inverted pair `(m, t)` strictly decreases
  `rankInversions`, `knownRankInversions`, and the squared `ℓ₂` rank distance `rankL2DistSq`.
* **Lemma 4.8** (`lem:progress`, `main.tex:514-541`, repaired): every non-terminating while-loop
  iteration strictly increases `|E*|`, strictly decreases `w'(i, M'(i)) - w(i, M'(i))`, or
  strictly decreases both `rankInversions` and `rankL2DistSq`; moreover, `w'(M')` is
  non-increasing and `w'(M*)` is non-decreasing.
* **Agent rank potential**: `agentRankPotential` and its upper-bound and transition lemmas used
  in `Complexity.lean`.
-/

public section

namespace Papers.arxiv_2407_04474

open Cslib.GameTheory.RandomAssignment

/-! ### Rank metrics and Observation 4.11 -/

/-- The `ℓ₁` rank distance `∑ j, |r'_i(j) - r_i(j)|` between proxy and true rankings of agent `i`
(`main.tex:519, 562`). -/
@[expose] def rankL1Dist {n : ℕ} (p' p : Profile n) (i : Fin n) : ℕ :=
  ∑ j : Fin n, Int.natAbs ((((p' i).symm j).val : ℤ) - (((p i).symm j).val : ℤ))

/-- Evaluation of `rankL1Dist` for `n = 3`. -/
lemma rankL1Dist_fin_three (p' p : Profile 3) (i : Fin 3) :
    rankL1Dist p' p i =
      Int.natAbs ((((p' i).symm 0).val : ℤ) - (((p i).symm 0).val : ℤ)) +
      Int.natAbs ((((p' i).symm 1).val : ℤ) - (((p i).symm 1).val : ℤ)) +
      Int.natAbs ((((p' i).symm 2).val : ℤ) - (((p i).symm 2).val : ℤ)) :=
  Fin.sum_univ_three fun j => Int.natAbs ((((p' i).symm j).val : ℤ) - (((p i).symm j).val : ℤ))

/-- The squared `ℓ₂` rank distance `∑ j, (r'_i(j) - r_i(j))^2` for agent `i`. -/
@[expose] def rankL2DistSq {n : ℕ} (p' p : Profile n) (i : Fin n) : ℕ :=
  ∑ j : Fin n, Int.natAbs ((((p' i).symm j).val : ℤ) - (((p i).symm j).val : ℤ)) ^ 2

/-- The inversion count `|{(j₁, j₂) : r'_i(j₁) < r'_i(j₂) ∧ r_i(j₂) < r_i(j₁)}|` for agent `i`. -/
@[expose] def rankInversions {n : ℕ} (p' p : Profile n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun pair : Fin n × Fin n =>
    (p' i).symm pair.1 < (p' i).symm pair.2 ∧ (p i).symm pair.2 < (p i).symm pair.1).card

/-- Known equal-weight inversions for agent `i`. -/
@[expose] noncomputable def knownRankInversions {n : ℕ} (G : OSMInstance n) (px : ProxyState n)
    (i : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun pair : Fin n × Fin n =>
    (i, pair.1) ∈ px.knownEdges ∧ (i, pair.2) ∈ px.knownEdges ∧
    G.weight i pair.1 = G.weight i pair.2 ∧
    (px.profile' i).symm pair.1 < (px.profile' i).symm pair.2 ∧
    (G.profile i).symm pair.2 < (G.profile i).symm pair.1).card

/-- Unordered pairs of equal-weight items for agent `i` not yet both in `E*`. -/
@[expose] noncomputable def unrevealedEqualPairs {n : ℕ} (G : OSMInstance n)
    (E : Finset (Fin n × Fin n)) (i : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun pair : Fin n × Fin n =>
    pair.1 < pair.2 ∧ G.weight i pair.1 = G.weight i pair.2 ∧
    ¬ ((i, pair.1) ∈ E ∧ (i, pair.2) ∈ E)).card

/-- The rank potential term for agent `i`: known equal-weight inversions plus unrevealed
equal-weight pairs. -/
@[expose] noncomputable def agentRankPotential {n : ℕ} (G : OSMInstance n)
    (px : ProxyState n) (i : Fin n) : ℕ :=
  knownRankInversions G px i + unrevealedEqualPairs G px.knownEdges i

/-- **Observation 4.11** (`obs:rank`, `main.tex:561-565`): the `ℓ₁` rank distance is bounded
above by `n^2` (in fact by `n * (n - 1)`). -/
theorem obs_rank_l1_le_sq {n : ℕ} (p' p : Profile n) (i : Fin n) :
    rankL1Dist p' p i ≤ n ^ 2 := by
  unfold rankL1Dist
  calc
    ∑ j : Fin n, Int.natAbs ((((p' i).symm j).val : ℤ) - (((p i).symm j).val : ℤ))
      ≤ ∑ _j : Fin n, n := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : ((p' i).symm j).val < n := ((p' i).symm j).isLt
        have h2 : ((p i).symm j).val < n := ((p i).symm j).isLt
        omega
    _ = n ^ 2 := by simp [sq]

private lemma sq_sub_self_eq (n : ℕ) : n ^ 2 - n = n * (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [sq, Nat.add_sub_cancel]
    have h : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega

private lemma card_fin_offDiag (n : ℕ) :
    (Finset.univ.filter fun pair : Fin n × Fin n => pair.1 ≠ pair.2).card = n * (n - 1) := by
  have hdisj : Disjoint
      (Finset.univ.filter fun pair : Fin n × Fin n => pair.1 ≠ pair.2)
      (Finset.univ.filter fun pair : Fin n × Fin n => pair.1 = pair.2) := by
    rw [Finset.disjoint_filter]
    intro _ _ hne heq
    exact hne heq
  have hunion :
      (Finset.univ.filter fun pair : Fin n × Fin n => pair.1 ≠ pair.2) ∪
      (Finset.univ.filter fun pair : Fin n × Fin n => pair.1 = pair.2) = Finset.univ := by
    ext pair
    by_cases h : pair.1 = pair.2 <;> simp [h]
  have hdiag : (Finset.univ.filter fun pair : Fin n × Fin n => pair.1 = pair.2).card = n := by
    have hbij : (Finset.univ.filter fun pair : Fin n × Fin n => pair.1 = pair.2).card =
        (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_nbij Prod.fst ?_ ?_ ?_
      · intro _ _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Prod.ext hab (by rw [← ha, ← hb, hab])
      · intro x _
        exact ⟨(x, x), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩), rfl⟩
    rw [hbij]
    simp
  have htot := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, hdiag] at htot
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  have hmul := sq_sub_self_eq n
  rw [sq] at hmul
  omega

private lemma disjoint_image_swap_of_asymm {α : Type*} [DecidableEq α]
    (S : Finset (α × α)) (hasymm : ∀ p ∈ S, (p.2, p.1) ∉ S) :
    Disjoint S (S.image Prod.swap) := by
  rw [Finset.disjoint_left]
  intro pair h1 h2
  rw [Finset.mem_image] at h2
  obtain ⟨q, hq, rfl⟩ := h2
  exact hasymm q hq h1

/-- The inversion count `rankInversions p' p i` is bounded above by `n * (n - 1) / 2`. -/
theorem obs_rank_inversions_le_choose {n : ℕ} (p' p : Profile n) (i : Fin n) :
    rankInversions p' p i ≤ n * (n - 1) / 2 := by
  let S := Finset.univ.filter fun pair : Fin n × Fin n =>
    (p' i).symm pair.1 < (p' i).symm pair.2 ∧ (p i).symm pair.2 < (p i).symm pair.1
  let S' := S.image Prod.swap
  have hcard' : S'.card = S.card := Finset.card_image_of_injective S Prod.swap_injective
  have hdisj : Disjoint S S' := disjoint_image_swap_of_asymm S fun q hq hq' => by
    rw [Finset.mem_filter] at hq hq'
    exact lt_asymm hq.2.1 hq'.2.1
  have hsub : S ∪ S' ⊆ Finset.univ.filter fun pair : Fin n × Fin n => pair.1 ≠ pair.2 := by
    intro pair hp
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hp with h1 | h2
    · rw [Finset.mem_filter] at h1
      intro heq
      rw [heq] at h1
      exact lt_irrefl _ h1.2.1
    · rw [Finset.mem_image] at h2
      obtain ⟨q, hq, hqeq⟩ := h2
      rw [Finset.mem_filter] at hq
      intro heq
      have hqeq' : q.1 = q.2 := by
        have hp1 : q.2 = pair.1 := congrArg Prod.fst hqeq
        have hp2 : q.1 = pair.2 := congrArg Prod.snd hqeq
        rw [hp2, hp1, heq]
      rw [hqeq'] at hq
      exact lt_irrefl _ hq.2.1
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hcard', card_fin_offDiag] at hle
  change S.card ≤ n * (n - 1) / 2
  omega

/-- Companion bound to Observation 4.11: `rankInversions p' p i ≤ n^2`. -/
theorem obs_rank_inversions_le_sq {n : ℕ} (p' p : Profile n) (i : Fin n) :
    rankInversions p' p i ≤ n ^ 2 := by
  have h := obs_rank_inversions_le_choose p' p i
  have hle : n * (n - 1) / 2 ≤ n * n := by
    calc
      n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
      _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  rw [sq]
  omega

/-! ### Case (C4) swap strict decrease for inversions and squared `ℓ₂` distance -/

/-- Symmetric inversion indicator for a symmetric relation `R` on `Fin n`. -/
private def symRelInv {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (π' π : Equiv.Perm (Fin n)) (x y : Fin n) : ℕ :=
  if R x y ∧ ((π'.symm x < π'.symm y ∧ π.symm y < π.symm x) ∨
      (π'.symm y < π'.symm x ∧ π.symm x < π.symm y))
  then 1 else 0

private lemma sum_symRelInv_eq_two_mul {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (hRsym : ∀ x y, R x y → R y x) (π' π : Equiv.Perm (Fin n)) :
    (∑ x : Fin n, ∑ y : Fin n, symRelInv R π' π x y) =
      2 * (Finset.univ.filter fun pair : Fin n × Fin n =>
        R pair.1 pair.2 ∧ π'.symm pair.1 < π'.symm pair.2 ∧ π.symm pair.2 < π.symm pair.1).card :=
  by
  let S := Finset.univ.filter fun pair : Fin n × Fin n =>
    R pair.1 pair.2 ∧ π'.symm pair.1 < π'.symm pair.2 ∧ π.symm pair.2 < π.symm pair.1
  let S' := S.image Prod.swap
  have hcard' : S'.card = S.card := Finset.card_image_of_injective S Prod.swap_injective
  have hdisj : Disjoint S S' := disjoint_image_swap_of_asymm S fun q hq hq' => by
    rw [Finset.mem_filter] at hq hq'
    exact lt_asymm hq.2.2.1 hq'.2.2.1
  have hsum_prod :
      (∑ x : Fin n, ∑ y : Fin n, symRelInv R π' π x y) =
        ∑ pair : Fin n × Fin n, symRelInv R π' π pair.1 pair.2 :=
    (Fintype.sum_prod_type (fun pair : Fin n × Fin n => symRelInv R π' π pair.1 pair.2)).symm
  rw [hsum_prod]
  have hfilt :
      (∑ pair : Fin n × Fin n, symRelInv R π' π pair.1 pair.2) =
        (Finset.univ.filter fun pair : Fin n × Fin n =>
          R pair.1 pair.2 ∧
            ((π'.symm pair.1 < π'.symm pair.2 ∧ π.symm pair.2 < π.symm pair.1) ∨
             (π'.symm pair.2 < π'.symm pair.1 ∧ π.symm pair.1 < π.symm pair.2))).card := by
    rw [Finset.card_filter]
    rfl
  rw [hfilt]
  have hunion :
      (Finset.univ.filter fun pair : Fin n × Fin n =>
        R pair.1 pair.2 ∧
          ((π'.symm pair.1 < π'.symm pair.2 ∧ π.symm pair.2 < π.symm pair.1) ∨
           (π'.symm pair.2 < π'.symm pair.1 ∧ π.symm pair.1 < π.symm pair.2))) = S ∪ S' := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      S, S', Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨hR, h1 | h2⟩
      · exact Or.inl ⟨hR, h1⟩
      · exact Or.inr ⟨y, x, ⟨hRsym x y hR, h2⟩, rfl, rfl⟩
    · rintro (⟨hR, h1⟩ | ⟨a, b, ⟨hR, h2⟩, rfl, rfl⟩)
      · exact ⟨hR, Or.inl h1⟩
      · exact ⟨hRsym a b hR, Or.inr h2⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard', two_mul]

private lemma nat_swap_pair_inv_le {A B C X Y Z : ℕ} (hAB : A < B) (hYX : Y < X) :
    (if (B < C ∧ Z < X) ∨ (C < B ∧ X < Z) then 1 else 0) +
    (if (A < C ∧ Z < Y) ∨ (C < A ∧ Y < Z) then 1 else 0) ≤
    (if (A < C ∧ Z < X) ∨ (C < A ∧ X < Z) then 1 else 0) +
    (if (B < C ∧ Z < Y) ∨ (C < B ∧ Y < Z) then 1 else 0) := by
  split_ifs <;> omega

/-- Swapping an inverted pair `(m, t)` (`π'.symm m < π'.symm t`, `π.symm t < π.symm m`) strictly
decreases `R`-restricted inversion count whenever `R` is symmetric, holds on `(m, t)`, and treats
`m` and `t` identically against every other item `z`. -/
private lemma relInversions_swap_lt {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (hRsym : ∀ x y, R x y → R y x) (π' π : Equiv.Perm (Fin n)) {m t : Fin n}
    (hRmt : R m t) (hR_eq : ∀ z : Fin n, R m z ↔ R t z)
    (hproxy : π'.symm m < π'.symm t) (htrue : π.symm t < π.symm m) :
    (Finset.univ.filter fun pair : Fin n × Fin n =>
      R pair.1 pair.2 ∧
        (π'.trans (Equiv.swap t m)).symm pair.1 < (π'.trans (Equiv.swap t m)).symm pair.2 ∧
        π.symm pair.2 < π.symm pair.1).card <
    (Finset.univ.filter fun pair : Fin n × Fin n =>
      R pair.1 pair.2 ∧ π'.symm pair.1 < π'.symm pair.2 ∧ π.symm pair.2 < π.symm pair.1).card := by
  let π'' := π'.trans (Equiv.swap t m)
  have hne : m ≠ t := fun h => by rw [h] at hproxy; exact lt_irrefl _ hproxy
  suffices htwo :
      (∑ x : Fin n, ∑ y : Fin n, symRelInv R π'' π x y) + 2 ≤
      (∑ x : Fin n, ∑ y : Fin n, symRelInv R π' π x y) by
    rw [sum_symRelInv_eq_two_mul R hRsym π'' π, sum_symRelInv_eq_two_mul R hRsym π' π] at htwo
    dsimp only [π''] at htwo
    omega
  have hsymm_swap : ∀ x : Fin n, π''.symm x = π'.symm (Equiv.swap t m x) := fun x => by
    simp [π'']
  have hsym_inv : ∀ (σ : Equiv.Perm (Fin n)) (x y : Fin n),
      symRelInv R σ π x y = symRelInv R σ π y x := by
    intro σ x y
    unfold symRelInv
    by_cases hR : R x y
    · have hR' : R y x := hRsym x y hR
      simp only [hR, hR', true_and]
      by_cases h : (σ.symm x < σ.symm y ∧ π.symm y < π.symm x) ∨
          (σ.symm y < σ.symm x ∧ π.symm x < π.symm y)
      · have h' : (σ.symm y < σ.symm x ∧ π.symm x < π.symm y) ∨
            (σ.symm x < σ.symm y ∧ π.symm y < π.symm x) := h.symm
        simp [h, h']
      · have h' : ¬ ((σ.symm y < σ.symm x ∧ π.symm x < π.symm y) ∨
            (σ.symm x < σ.symm y ∧ π.symm y < π.symm x)) := fun hc => h hc.symm
        simp [h, h']
    · have hR' : ¬ R y x := fun hc => hR (hRsym y x hc)
      simp [hR, hR']
  have hdiag : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n), symRelInv R σ π x x = 0 := by
    intro σ x; simp [symRelInv]
  have hmt_before : symRelInv R π' π m t = 1 := by
    simp [symRelInv, hRmt, hproxy, htrue]
  have htm_before : symRelInv R π' π t m = 1 := by
    rw [hsym_inv]; exact hmt_before
  have hmt_after : symRelInv R π'' π m t = 0 := by
    have hp1 : π''.symm m = π'.symm t := by simp [hsymm_swap]
    have hp2 : π''.symm t = π'.symm m := by simp [hsymm_swap]
    simp only [symRelInv, hp1, hp2]
    split_ifs with h
    · exfalso
      rcases h.2 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact lt_asymm h1 hproxy
      · exact lt_asymm h2 htrue
    · rfl
  have htm_after : symRelInv R π'' π t m = 0 := by
    rw [hsym_inv]; exact hmt_after
  have hpair_le : ∀ z : Fin n, z ≠ m → z ≠ t →
      symRelInv R π'' π m z + symRelInv R π'' π t z ≤
        symRelInv R π' π m z + symRelInv R π' π t z := by
    intro z hzm hzt
    have hp_m : π''.symm m = π'.symm t := by simp [hsymm_swap]
    have hp_t : π''.symm t = π'.symm m := by simp [hsymm_swap]
    have hp_z : π''.symm z = π'.symm z := by
      rw [hsymm_swap, Equiv.swap_apply_of_ne_of_ne hzt hzm]
    by_cases hRmz : R m z
    · have hRtz : R t z := (hR_eq z).mp hRmz
      unfold symRelInv
      simp only [hRmz, hRtz, hp_m, hp_t, hp_z, true_and, Fin.lt_def]
      exact nat_swap_pair_inv_le (Fin.lt_def.mp hproxy) (Fin.lt_def.mp htrue)
    · have hnotRtz : ¬ R t z := fun h => hRmz ((hR_eq z).mpr h)
      simp [symRelInv, hRmz, hnotRtz]
  have hrest_eq : ∀ x y : Fin n, x ≠ m → x ≠ t → y ≠ m → y ≠ t →
      symRelInv R π'' π x y = symRelInv R π' π x y := by
    intro x y hxm hxt hym hyt
    have hx : π''.symm x = π'.symm x := by
      rw [hsymm_swap, Equiv.swap_apply_of_ne_of_ne hxt hxm]
    have hy : π''.symm y = π'.symm y := by
      rw [hsymm_swap, Equiv.swap_apply_of_ne_of_ne hyt hym]
    simp [symRelInv, hx, hy]
  let rest : Finset (Fin n) := (Finset.univ.erase m).erase t
  have hsplit : ∀ f : Fin n → ℕ, (∑ x : Fin n, f x) = f m + f t + ∑ z ∈ rest, f z := by
    intro f
    have h1 : (∑ x : Fin n, f x) = f m + ∑ x ∈ Finset.univ.erase m, f x :=
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ m)).symm
    have ht_mem : t ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t⟩
    have h2 : (∑ x ∈ Finset.univ.erase m, f x) = f t + ∑ z ∈ rest, f z :=
      (Finset.add_sum_erase (Finset.univ.erase m) f ht_mem).symm
    omega
  have htotal : ∀ σ : Equiv.Perm (Fin n),
      (∑ x : Fin n, ∑ y : Fin n, symRelInv R σ π x y) =
        symRelInv R σ π m t + symRelInv R σ π t m +
        2 * (∑ z ∈ rest, (symRelInv R σ π m z + symRelInv R σ π t z)) +
        ∑ x ∈ rest, ∑ y ∈ rest, symRelInv R σ π x y := by
    intro σ
    rw [hsplit (fun x => ∑ y : Fin n, symRelInv R σ π x y)]
    rw [hsplit (symRelInv R σ π m), hsplit (symRelInv R σ π t)]
    have hrest_inner :
        (∑ x ∈ rest, ∑ y : Fin n, symRelInv R σ π x y) =
          (∑ x ∈ rest, (symRelInv R σ π x m + symRelInv R σ π x t)) +
            ∑ x ∈ rest, ∑ y ∈ rest, symRelInv R σ π x y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hsplit (symRelInv R σ π x)]
    have hsym_sum :
        (∑ x ∈ rest, (symRelInv R σ π x m + symRelInv R σ π x t)) =
          ∑ z ∈ rest, (symRelInv R σ π m z + symRelInv R σ π t z) :=
      Finset.sum_congr rfl fun z _ => by rw [hsym_inv σ z m, hsym_inv σ z t]
    rw [hrest_inner, hsym_sum, hdiag σ m, hdiag σ t, Finset.sum_add_distrib]
    omega
  rw [htotal π'', htotal π', hmt_after, htm_after, hmt_before, htm_before]
  have hsum_pair_le :
      (∑ z ∈ rest, (symRelInv R π'' π m z + symRelInv R π'' π t z)) ≤
        ∑ z ∈ rest, (symRelInv R π' π m z + symRelInv R π' π t z) := by
    refine Finset.sum_le_sum fun z hz => ?_
    have hzt : z ≠ t := (Finset.mem_erase.mp hz).1
    have hzm : z ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    exact hpair_le z hzm hzt
  have hsum_rest_eq :
      (∑ x ∈ rest, ∑ y ∈ rest, symRelInv R π'' π x y) =
        ∑ x ∈ rest, ∑ y ∈ rest, symRelInv R π' π x y := by
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    have hxt : x ≠ t := (Finset.mem_erase.mp hx).1
    have hxm : x ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hyt : y ≠ t := (Finset.mem_erase.mp hy).1
    have hym : y ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
    exact hrest_eq x y hxm hxt hym hyt
  rw [hsum_rest_eq]
  omega

/-- Case (C4) swap strictly decreases `rankInversions`. -/
lemma rankInversions_swap_lt {n : ℕ} (p' p : Profile n) {a m t : Fin n}
    (hproxy : (p' a).symm m < (p' a).symm t) (htrue : (p a).symm t < (p a).symm m) :
    rankInversions (swapProfileItems p' a t m) p a < rankInversions p' p a := by
  have h := relInversions_swap_lt (fun _ _ : Fin n => True) (fun _ _ _ => trivial)
    (p' a) (p a) trivial (fun _ => Iff.rfl) hproxy htrue
  have hfl :
      (Finset.univ.filter fun pair : Fin n × Fin n =>
        (swapProfileItems p' a t m a).symm pair.1 < (swapProfileItems p' a t m a).symm pair.2 ∧
          (p a).symm pair.2 < (p a).symm pair.1) =
      Finset.univ.filter fun pair : Fin n × Fin n =>
        True ∧ ((p' a).trans (Equiv.swap t m)).symm pair.1 <
            ((p' a).trans (Equiv.swap t m)).symm pair.2 ∧
          (p a).symm pair.2 < (p a).symm pair.1 := by
    ext pair
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapProfileItems_symm_apply,
      Equiv.symm_trans_apply, Equiv.symm_swap]
  have hfr :
      (Finset.univ.filter fun pair : Fin n × Fin n =>
        (p' a).symm pair.1 < (p' a).symm pair.2 ∧ (p a).symm pair.2 < (p a).symm pair.1) =
      Finset.univ.filter fun pair : Fin n × Fin n =>
        True ∧ (p' a).symm pair.1 < (p' a).symm pair.2 ∧ (p a).symm pair.2 < (p a).symm pair.1 := by
    ext pair
    simp
  unfold rankInversions
  rw [hfl, hfr]
  exact h

/-- Case (C4) swap strictly decreases `knownRankInversions`. -/
lemma knownRankInversions_swap_lt {n : ℕ} {G : OSMInstance n} {px : ProxyState n}
    {a m t : Fin n} (hmE : (a, m) ∈ px.knownEdges) (htE : (a, t) ∈ px.knownEdges)
    (hw : G.weight a m = G.weight a t)
    (hproxy : (px.profile' a).symm m < (px.profile' a).symm t)
    (htrue : (G.profile a).symm t < (G.profile a).symm m) :
    knownRankInversions G { px with profile' := swapProfileItems px.profile' a t m } a <
      knownRankInversions G px a := by
  classical
  let R : Fin n → Fin n → Prop := fun x y =>
    (a, x) ∈ px.knownEdges ∧ (a, y) ∈ px.knownEdges ∧ G.weight a x = G.weight a y
  have hRsym : ∀ x y, R x y → R y x := fun _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩
  have hRmt : R m t := ⟨hmE, htE, hw⟩
  have hReq : ∀ z : Fin n, R m z ↔ R t z := fun z =>
    ⟨fun ⟨_, hz, hwz⟩ => ⟨htE, hz, hw.symm.trans hwz⟩,
     fun ⟨_, hz, hwz⟩ => ⟨hmE, hz, hw.trans hwz⟩⟩
  have h := relInversions_swap_lt R hRsym (px.profile' a) (G.profile a) hRmt hReq hproxy htrue
  have hfl :
      (Finset.univ.filter fun pair : Fin n × Fin n =>
        (a, pair.1) ∈ px.knownEdges ∧ (a, pair.2) ∈ px.knownEdges ∧
        G.weight a pair.1 = G.weight a pair.2 ∧
        (swapProfileItems px.profile' a t m a).symm pair.1 <
          (swapProfileItems px.profile' a t m a).symm pair.2 ∧
        (G.profile a).symm pair.2 < (G.profile a).symm pair.1) =
      Finset.univ.filter fun pair : Fin n × Fin n =>
        R pair.1 pair.2 ∧
        ((px.profile' a).trans (Equiv.swap t m)).symm pair.1 <
          ((px.profile' a).trans (Equiv.swap t m)).symm pair.2 ∧
        (G.profile a).symm pair.2 < (G.profile a).symm pair.1 := by
    ext pair
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, swapProfileItems_symm_apply,
      Equiv.symm_trans_apply, Equiv.symm_swap, and_assoc]
  have hfr :
      (Finset.univ.filter fun pair : Fin n × Fin n =>
        (a, pair.1) ∈ px.knownEdges ∧ (a, pair.2) ∈ px.knownEdges ∧
        G.weight a pair.1 = G.weight a pair.2 ∧
        (px.profile' a).symm pair.1 < (px.profile' a).symm pair.2 ∧
        (G.profile a).symm pair.2 < (G.profile a).symm pair.1) =
      Finset.univ.filter fun pair : Fin n × Fin n =>
        R pair.1 pair.2 ∧
        (px.profile' a).symm pair.1 < (px.profile' a).symm pair.2 ∧
        (G.profile a).symm pair.2 < (G.profile a).symm pair.1 := by
    ext pair
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, and_assoc]
  unfold knownRankInversions
  dsimp only
  rw [hfl, hfr]
  exact h

/-- Case (C4) swap strictly decreases the squared `ℓ₂` rank distance `rankL2DistSq`. -/
lemma rankL2DistSq_swap_lt {n : ℕ} (p' p : Profile n) {a m t : Fin n}
    (hproxy : (p' a).symm m < (p' a).symm t) (htrue : (p a).symm t < (p a).symm m) :
    rankL2DistSq (swapProfileItems p' a t m) p a < rankL2DistSq p' p a := by
  have hne : m ≠ t := fun h => by rw [h] at hproxy; exact lt_irrefl _ hproxy
  let rest : Finset (Fin n) := (Finset.univ.erase m).erase t
  have hsplit : ∀ f : Fin n → ℕ, (∑ j : Fin n, f j) = f m + f t + ∑ z ∈ rest, f z := by
    intro f
    have h1 : (∑ j : Fin n, f j) = f m + ∑ j ∈ Finset.univ.erase m, f j :=
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ m)).symm
    have ht_mem : t ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t⟩
    have h2 : (∑ j ∈ Finset.univ.erase m, f j) = f t + ∑ z ∈ rest, f z :=
      (Finset.add_sum_erase (Finset.univ.erase m) f ht_mem).symm
    omega
  unfold rankL2DistSq
  rw [hsplit, hsplit]
  have hrest :
      (∑ z ∈ rest,
        Int.natAbs ((((swapProfileItems p' a t m a).symm z).val : ℤ) -
          (((p a).symm z).val : ℤ)) ^ 2) =
      ∑ z ∈ rest,
        Int.natAbs ((((p' a).symm z).val : ℤ) - (((p a).symm z).val : ℤ)) ^ 2 := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have hzt : z ≠ t := (Finset.mem_erase.mp hz).1
    have hzm : z ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    rw [swapProfileItems_symm_apply, Equiv.swap_apply_of_ne_of_ne hzt hzm]
  rw [hrest]
  have hm_swap : (swapProfileItems p' a t m a).symm m = (p' a).symm t := by
    rw [swapProfileItems_symm_apply, Equiv.swap_apply_right]
  have ht_swap : (swapProfileItems p' a t m a).symm t = (p' a).symm m := by
    rw [swapProfileItems_symm_apply, Equiv.swap_apply_left]
  rw [hm_swap, ht_swap]
  suffices hpair :
      Int.natAbs ((((p' a).symm t).val : ℤ) - (((p a).symm m).val : ℤ)) ^ 2 +
      Int.natAbs ((((p' a).symm m).val : ℤ) - (((p a).symm t).val : ℤ)) ^ 2 <
      Int.natAbs ((((p' a).symm m).val : ℤ) - (((p a).symm m).val : ℤ)) ^ 2 +
      Int.natAbs ((((p' a).symm t).val : ℤ) - (((p a).symm t).val : ℤ)) ^ 2 by
    omega
  have h1 : (((p' a).symm m).val : ℤ) < (((p' a).symm t).val : ℤ) := by
    exact_mod_cast (Fin.lt_def.mp hproxy)
  have h2 : (((p a).symm t).val : ℤ) < (((p a).symm m).val : ℤ) := by
    exact_mod_cast (Fin.lt_def.mp htrue)
  have hz :
      ((Int.natAbs ((((p' a).symm t).val : ℤ) - (((p a).symm m).val : ℤ)) : ℤ) ^ 2 +
       (Int.natAbs ((((p' a).symm m).val : ℤ) - (((p a).symm t).val : ℤ)) : ℤ) ^ 2) <
      ((Int.natAbs ((((p' a).symm m).val : ℤ) - (((p a).symm m).val : ℤ)) : ℤ) ^ 2 +
       (Int.natAbs ((((p' a).symm t).val : ℤ) - (((p a).symm t).val : ℤ)) : ℤ) ^ 2) := by
    simp only [Int.natAbs_sq]
    nlinarith
  exact_mod_cast hz

/-! ### Lemma 4.8 (repaired progress lemma and monotonicity) -/

/-- **Lemma 4.8 (repaired)** (`lem:progress`, `main.tex:514-541`): every non-terminating iteration
of the while-loop strictly increases `|E*|`, strictly decreases `w'(i, M'(i)) - w(i, M'(i))`, or
strictly decreases both `rankInversions` and `rankL2DistSq` for some agent `i`. -/
theorem lem_progress {n : ℕ} {G : OSMInstance n} {st : AlgState n}
    (hinv : AlgInvariant G st) (hd : st.done = false) (hnot : ¬ CondC1 G st) :
    (whileStep G.queryOracle st).proxy.knownEdges.card = st.proxy.knownEdges.card + 1 ∨
    (∃ i : Fin n,
      (whileStep G.queryOracle st).proxy.weight' i
          ((mwpo st.proxy.weight' st.proxy.profile').1 i) -
        G.weight i ((mwpo st.proxy.weight' st.proxy.profile').1 i) <
        st.proxy.weight' i ((mwpo st.proxy.weight' st.proxy.profile').1 i) -
          G.weight i ((mwpo st.proxy.weight' st.proxy.profile').1 i)) ∨
    (∃ i : Fin n,
      rankInversions (whileStep G.queryOracle st).proxy.profile' G.profile i <
        rankInversions st.proxy.profile' G.profile i ∧
      rankL2DistSq (whileStep G.queryOracle st).proxy.profile' G.profile i <
        rankL2DistSq st.proxy.profile' G.profile i) := by
  let Mstar := maxMatchingIn st.proxy.weight' st.proxy.knownEdges
  let pair := mwpo st.proxy.weight' st.proxy.profile'
  let M' := pair.1
  let π := pair.2
  have hsw_sum : ∑ k : Fin n, (G.queryOracle (prefixQuery π k)).1 = socialWelfare G π := by
    have hcongr : ∑ k : Fin n, (G.queryOracle (prefixQuery π k)).1 =
        ∑ k : Fin n, queryValue G (prefixQuery π k) :=
      Finset.sum_congr rfl fun k _ => G.queryOracle_fst (prefixQuery π k)
    rw [hcongr]
    exact sum_queryValue_prefixQuery_eq_socialWelfare G π
  have hnotcond : ¬ ((∑ k : Fin n, (G.queryOracle (prefixQuery π k)).1) =
        matchingWeight st.proxy.weight' M' ∧
        matchingWeight st.proxy.weight' M' = matchingWeight st.proxy.weight' Mstar) := by
    rw [hsw_sum]; exact hnot
  obtain ⟨k, hk⟩ := firstDeviatingIndex_eq_some_of_not_condC1 hinv hnot
  let a := π k
  let v := queryValue G (prefixQuery π k)
  let t := queryItem G.profile (prefixQuery π k)
  let m := M' a
  have hqv : (G.queryOracle (prefixQuery π k)).1 = v := G.queryOracle_fst _
  have hqt : (G.queryOracle (prefixQuery π k)).2 = t := G.queryOracle_snd _
  by_cases ht_mem : (a, t) ∈ st.proxy.knownEdges
  · have hne : t ≠ m := by
      have hspec := (firstDeviatingIndex_eq_some_spec hk).1
      rw [hqt] at hspec
      rcases hspec with hnot' | hne
      · exact (hnot' ht_mem).elim
      · exact hne
    obtain ⟨_, _, hranks, hw_bounds⟩ := deviating_step_bounds hinv hk
    obtain ⟨hr_true, hr_proxy⟩ := hranks hne
    obtain ⟨_, hw2, hw3⟩ := hw_bounds ht_mem hne
    have hvw : v = G.weight a t := by simp [v, a, t, queryValue_eq]
    have hv_le : v ≤ st.proxy.weight' a m := by linarith
    rcases lt_or_eq_of_le hv_le with hlt | heq
    · refine Or.inr (Or.inl ⟨a, ?_⟩)
      have hstep := whileStep_of_c3 G.queryOracle hd hnotcond hk
        (by rw [hqt]; exact ht_mem) (by rw [hqv]; exact hlt)
      simp only [OSMInstance.queryOracle_fst] at hstep
      rw [hstep]
      change updateEdgeWeight st.proxy.weight' a m v a m - G.weight a m <
        st.proxy.weight' a m - G.weight a m
      rw [updateEdgeWeight_self]
      linarith
    · refine Or.inr (Or.inr ⟨a, ?_⟩)
      have hstep := whileStep_of_c4 G.queryOracle hd hnotcond hk
        (by rw [hqt]; exact ht_mem) (by rw [hqv]; exact heq)
      simp only [OSMInstance.queryOracle_snd] at hstep
      rw [hstep]
      exact ⟨rankInversions_swap_lt st.proxy.profile' G.profile hr_proxy hr_true,
        rankL2DistSq_swap_lt st.proxy.profile' G.profile hr_proxy hr_true⟩
  · left
    have hstep := whileStep_of_c2 G.queryOracle hd hnotcond hk (by rw [hqt]; exact ht_mem)
    simp only [OSMInstance.queryOracle_snd] at hstep
    rw [hstep]
    exact Finset.card_insert_of_notMem ht_mem

/-- Proxy weights are pointwise non-increasing and `E*` is non-decreasing across `whileStep`. -/
lemma whileStep_monotone {n : ℕ} {G : OSMInstance n} {st : AlgState n}
    (hinv : AlgInvariant G st) :
    (∀ i j : Fin n, (whileStep G.queryOracle st).proxy.weight' i j ≤ st.proxy.weight' i j) ∧
      st.proxy.knownEdges ⊆ (whileStep G.queryOracle st).proxy.knownEdges := by
  by_cases hdone : st.done = true
  · rw [whileStep_of_done G.queryOracle hdone]
    exact ⟨fun _ _ => le_rfl, Finset.Subset.refl _⟩
  · have hd : st.done = false := Bool.eq_false_iff.mpr hdone
    let Mstar := maxMatchingIn st.proxy.weight' st.proxy.knownEdges
    let pair := mwpo st.proxy.weight' st.proxy.profile'
    let M' := pair.1
    let π := pair.2
    have hsw_sum : ∑ k : Fin n, (G.queryOracle (prefixQuery π k)).1 = socialWelfare G π := by
      have hcongr : ∑ k : Fin n, (G.queryOracle (prefixQuery π k)).1 =
          ∑ k : Fin n, queryValue G (prefixQuery π k) :=
        Finset.sum_congr rfl fun k _ => G.queryOracle_fst (prefixQuery π k)
      rw [hcongr]
      exact sum_queryValue_prefixQuery_eq_socialWelfare G π
    by_cases hc1 : CondC1 G st
    · have h1 : (∑ k : Fin n, (G.queryOracle (prefixQuery π k)).1) =
          matchingWeight st.proxy.weight' M' := by rw [hsw_sum]; exact hc1.1
      rw [whileStep_of_c1 G.queryOracle hd h1 hc1.2]
      exact ⟨fun _ _ => le_rfl, Finset.Subset.refl _⟩
    · have hnotcond : ¬ ((∑ k : Fin n, (G.queryOracle (prefixQuery π k)).1) =
          matchingWeight st.proxy.weight' M' ∧
          matchingWeight st.proxy.weight' M' = matchingWeight st.proxy.weight' Mstar) := by
        rw [hsw_sum]; exact hc1
      obtain ⟨k, hk⟩ := firstDeviatingIndex_eq_some_of_not_condC1 hinv hc1
      let a := π k
      let v := queryValue G (prefixQuery π k)
      let t := queryItem G.profile (prefixQuery π k)
      let m := M' a
      have hqv : (G.queryOracle (prefixQuery π k)).1 = v := G.queryOracle_fst _
      have hqt : (G.queryOracle (prefixQuery π k)).2 = t := G.queryOracle_snd _
      have hvw : v = G.weight a t := by simp [v, a, t, queryValue_eq]
      by_cases ht_mem : (a, t) ∈ st.proxy.knownEdges
      · have hne : t ≠ m := by
          have hspec := (firstDeviatingIndex_eq_some_spec hk).1
          rw [hqt] at hspec
          rcases hspec with hnot' | hne
          · exact (hnot' ht_mem).elim
          · exact hne
        obtain ⟨_, _, _, hw_bounds⟩ := deviating_step_bounds hinv hk
        obtain ⟨_, hw2, hw3⟩ := hw_bounds ht_mem hne
        have hv_le : v ≤ st.proxy.weight' a m := by linarith
        rcases lt_or_eq_of_le hv_le with hlt | heq
        · have hstep := whileStep_of_c3 G.queryOracle hd hnotcond hk
            (by rw [hqt]; exact ht_mem) (by rw [hqv]; exact hlt)
          simp only [OSMInstance.queryOracle_fst] at hstep
          rw [hstep]
          refine ⟨fun i j => ?_, Finset.Subset.refl _⟩
          dsimp only
          by_cases hij : i = a ∧ j = m
          · rw [hij.1, hij.2, updateEdgeWeight_self]; exact hlt.le
          · have hor : i ≠ a ∨ j ≠ m := by tauto
            rw [updateEdgeWeight_of_ne _ _ _ _ hor]
        · have hstep := whileStep_of_c4 G.queryOracle hd hnotcond hk
            (by rw [hqt]; exact ht_mem) (by rw [hqv]; exact heq)
          rw [hstep]
          exact ⟨fun _ _ => le_rfl, Finset.Subset.refl _⟩
      · have hstep := whileStep_of_c2 G.queryOracle hd hnotcond hk (by rw [hqt]; exact ht_mem)
        simp only [OSMInstance.queryOracle_fst, OSMInstance.queryOracle_snd] at hstep
        rw [hstep]
        refine ⟨fun i j => ?_, Finset.subset_insert _ _⟩
        dsimp only
        by_cases hij : i = a ∧ j = t
        · rw [hij.1, hij.2, updateEdgeWeight_self]
          change v ≤ st.proxy.weight' a t
          rw [hvw]
          exact hinv.proxy_inv.overestimate a t
        · have hor : i ≠ a ∨ j ≠ t := by tauto
          rw [updateEdgeWeight_of_ne _ _ _ _ hor]

/-- **Lemma 4.8 (monotonicity companion)** (`main.tex:524`, repaired): across iterations of
Algorithm 1, `w'(M')` is non-increasing and `w'(M*) = w(M*)` is non-decreasing. -/
theorem lem_progress_monotonicity {n : ℕ} (G : OSMInstance n) (t : ℕ) :
    matchingWeight (iterState G.queryOracle (t + 1)).proxy.weight'
        (mwpo (iterState G.queryOracle (t + 1)).proxy.weight'
          (iterState G.queryOracle (t + 1)).proxy.profile').1 ≤
      matchingWeight (iterState G.queryOracle t).proxy.weight'
        (mwpo (iterState G.queryOracle t).proxy.weight'
          (iterState G.queryOracle t).proxy.profile').1 ∧
    matchingWeight (iterState G.queryOracle t).proxy.weight'
        (maxMatchingIn (iterState G.queryOracle t).proxy.weight'
          (iterState G.queryOracle t).proxy.knownEdges) ≤
      matchingWeight (iterState G.queryOracle (t + 1)).proxy.weight'
        (maxMatchingIn (iterState G.queryOracle (t + 1)).proxy.weight'
          (iterState G.queryOracle (t + 1)).proxy.knownEdges) := by
  have hinv := algInvariant_iterState G t
  have hinv' := algInvariant_iterState G (t + 1)
  have hmono := whileStep_monotone hinv
  rw [← iterState_succ] at hmono
  let st := iterState G.queryOracle t
  let st' := iterState G.queryOracle (t + 1)
  let M' := (mwpo st.proxy.weight' st.proxy.profile').1
  let M'' := (mwpo st'.proxy.weight' st'.proxy.profile').1
  let Mstar := maxMatchingIn st.proxy.weight' st.proxy.knownEdges
  let Mstar' := maxMatchingIn st'.proxy.weight' st'.proxy.knownEdges
  have hM'_max := mwpo_isMaxWeightMatching hinv.proxy_inv.rank_consistent
  have hMstar_spec := maxMatchingIn_spec (w' := st.proxy.weight') hinv.has_pm
  have hMstar'_spec := maxMatchingIn_spec (w' := st'.proxy.weight') hinv'.has_pm
  constructor
  · calc
      matchingWeight st'.proxy.weight' M'' ≤ matchingWeight st.proxy.weight' M'' :=
        matchingWeight_le_of_le M'' hmono.1
      _ ≤ matchingWeight st.proxy.weight' M' := hM'_max M''
  · have hMstar_in' : MatchingIn st'.proxy.knownEdges Mstar :=
      fun i => hmono.2 (hMstar_spec.1 i)
    have heq_w : matchingWeight st.proxy.weight' Mstar = matchingWeight st'.proxy.weight' Mstar :=
      matchingWeight_eq_of_eq_on fun i => by
        rw [hinv.proxy_inv.eq_on_known (i, Mstar i) (hMstar_spec.1 i),
          hinv'.proxy_inv.eq_on_known (i, Mstar i) (hMstar_in' i)]
    rw [heq_w]
    exact hMstar'_spec.2 Mstar hMstar_in'

/-! ### Agent rank potential bounds and transition lemmas -/

private noncomputable def pairRankScore {n : ℕ} (G : OSMInstance n) (px : ProxyState n)
    (i x y : Fin n) : ℕ := by
  classical
  exact
    (if (i, x) ∈ px.knownEdges ∧ (i, y) ∈ px.knownEdges ∧ G.weight i x = G.weight i y ∧
        (((px.profile' i).symm x < (px.profile' i).symm y ∧
            (G.profile i).symm y < (G.profile i).symm x) ∨
         ((px.profile' i).symm y < (px.profile' i).symm x ∧
            (G.profile i).symm x < (G.profile i).symm y))
      then 1 else 0) +
    (if x ≠ y ∧ G.weight i x = G.weight i y ∧
        ¬ ((i, x) ∈ px.knownEdges ∧ (i, y) ∈ px.knownEdges)
      then 1 else 0)

private lemma pairRankScore_le_one {n : ℕ} (G : OSMInstance n) (px : ProxyState n)
    (i x y : Fin n) : pairRankScore G px i x y ≤ 1 := by
  classical
  unfold pairRankScore
  by_cases hboth : (i, x) ∈ px.knownEdges ∧ (i, y) ∈ px.knownEdges
  · have h2 : ¬ (x ≠ y ∧ G.weight i x = G.weight i y ∧
        ¬ ((i, x) ∈ px.knownEdges ∧ (i, y) ∈ px.knownEdges)) := fun h => h.2.2 hboth
    simp only [h2, ↓reduceIte, add_zero]
    split_ifs <;> omega
  · have h1 : ¬ ((i, x) ∈ px.knownEdges ∧ (i, y) ∈ px.knownEdges ∧ G.weight i x = G.weight i y ∧
        (((px.profile' i).symm x < (px.profile' i).symm y ∧
            (G.profile i).symm y < (G.profile i).symm x) ∨
         ((px.profile' i).symm y < (px.profile' i).symm x ∧
            (G.profile i).symm x < (G.profile i).symm y))) := fun h => hboth ⟨h.1, h.2.1⟩
    simp only [h1, ↓reduceIte, zero_add]
    split_ifs <;> omega

private lemma sum_agentRankPotential_eq_double {n : ℕ} (G : OSMInstance n) (px : ProxyState n)
    (i : Fin n) :
    2 * agentRankPotential G px i = ∑ x : Fin n, ∑ y : Fin n, pairRankScore G px i x y := by
  classical
  let R : Fin n → Fin n → Prop := fun x y =>
    (i, x) ∈ px.knownEdges ∧ (i, y) ∈ px.knownEdges ∧ G.weight i x = G.weight i y
  have h1 : 2 * knownRankInversions G px i =
      ∑ x : Fin n, ∑ y : Fin n, symRelInv R (px.profile' i) (G.profile i) x y := by
    have h := (sum_symRelInv_eq_two_mul R (fun _ _ ⟨a, b, c⟩ => ⟨b, a, c.symm⟩)
      (px.profile' i) (G.profile i)).symm
    have hfeq :
        (Finset.univ.filter fun pair : Fin n × Fin n =>
          (i, pair.1) ∈ px.knownEdges ∧ (i, pair.2) ∈ px.knownEdges ∧
          G.weight i pair.1 = G.weight i pair.2 ∧
          (px.profile' i).symm pair.1 < (px.profile' i).symm pair.2 ∧
          (G.profile i).symm pair.2 < (G.profile i).symm pair.1) =
        Finset.univ.filter fun pair : Fin n × Fin n =>
          R pair.1 pair.2 ∧
          (px.profile' i).symm pair.1 < (px.profile' i).symm pair.2 ∧
          (G.profile i).symm pair.2 < (G.profile i).symm pair.1 := by
      ext pair
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, and_assoc]
    unfold knownRankInversions
    rw [hfeq]
    exact h
  have h2 : 2 * unrevealedEqualPairs G px.knownEdges i =
      ∑ x : Fin n, ∑ y : Fin n,
        if x ≠ y ∧ G.weight i x = G.weight i y ∧
          ¬ ((i, x) ∈ px.knownEdges ∧ (i, y) ∈ px.knownEdges)
        then 1 else 0 := by
    let U := Finset.univ.filter fun pair : Fin n × Fin n =>
      pair.1 < pair.2 ∧ G.weight i pair.1 = G.weight i pair.2 ∧
      ¬ ((i, pair.1) ∈ px.knownEdges ∧ (i, pair.2) ∈ px.knownEdges)
    let U' := U.image Prod.swap
    have hcard' : U'.card = U.card := Finset.card_image_of_injective U Prod.swap_injective
    have hdisj : Disjoint U U' := disjoint_image_swap_of_asymm U fun q hq hq' => by
      rw [Finset.mem_filter] at hq hq'
      exact lt_asymm hq.2.1 hq'.2.1
    have hunion :
        (Finset.univ.filter fun pair : Fin n × Fin n =>
          pair.1 ≠ pair.2 ∧ G.weight i pair.1 = G.weight i pair.2 ∧
          ¬ ((i, pair.1) ∈ px.knownEdges ∧ (i, pair.2) ∈ px.knownEdges)) = U ∪ U' := by
      ext ⟨x, y⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        U, U', Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨hne, hw, hnot⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hlt, hw, hnot⟩
        · exact Or.inr ⟨y, x, ⟨hgt, hw.symm, fun ⟨a, b⟩ => hnot ⟨b, a⟩⟩, rfl, rfl⟩
      · rintro (⟨hlt, hw, hnot⟩ | ⟨a, b, ⟨hlt, hw, hnot⟩, rfl, rfl⟩)
        · exact ⟨ne_of_lt hlt, hw, hnot⟩
        · exact ⟨(ne_of_lt hlt).symm, hw.symm, fun ⟨h1, h2⟩ => hnot ⟨h2, h1⟩⟩
    have hsum_eq :
        (∑ x : Fin n, ∑ y : Fin n,
          if x ≠ y ∧ G.weight i x = G.weight i y ∧
            ¬ ((i, x) ∈ px.knownEdges ∧ (i, y) ∈ px.knownEdges)
          then 1 else 0) =
        (Finset.univ.filter fun pair : Fin n × Fin n =>
          pair.1 ≠ pair.2 ∧ G.weight i pair.1 = G.weight i pair.2 ∧
          ¬ ((i, pair.1) ∈ px.knownEdges ∧ (i, pair.2) ∈ px.knownEdges)).card := by
      rw [← Fintype.sum_prod_type (fun pair : Fin n × Fin n =>
        if pair.1 ≠ pair.2 ∧ G.weight i pair.1 = G.weight i pair.2 ∧
          ¬ ((i, pair.1) ∈ px.knownEdges ∧ (i, pair.2) ∈ px.knownEdges)
        then 1 else 0), Finset.card_filter]
    rw [hsum_eq, hunion, Finset.card_union_of_disjoint hdisj, hcard', two_mul]
    rfl
  unfold agentRankPotential
  rw [mul_add, h1, h2]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  unfold pairRankScore symRelInv
  simp only [R, and_assoc]

/-- Each agent's rank potential is bounded above by `n * (n - 1) / 2`. -/
lemma agentRankPotential_le_choose {n : ℕ} (G : OSMInstance n) (px : ProxyState n)
    (i : Fin n) : agentRankPotential G px i ≤ n * (n - 1) / 2 := by
  classical
  have h2 := sum_agentRankPotential_eq_double G px i
  have hle : 2 * agentRankPotential G px i ≤
      (Finset.univ.filter fun pair : Fin n × Fin n => pair.1 ≠ pair.2).card := by
    rw [h2, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    by_cases hxy : x = y
    · subst hxy
      simp [pairRankScore]
    · simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte]
      exact pairRankScore_le_one G px i x y
  rw [card_fin_offDiag] at hle
  omega

/-- When incident edge weights are pairwise distinct, `agentRankPotential` vanishes identically. -/
lemma agentRankPotential_zero_of_distinct {n : ℕ} {G : OSMInstance n}
    (hdist : IsDistinctWeights G.weight) (px : ProxyState n) (i : Fin n) :
    agentRankPotential G px i = 0 := by
  classical
  have h2 := sum_agentRankPotential_eq_double G px i
  have hzero : 2 * agentRankPotential G px i = 0 := by
    rw [h2]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hxy : x = y
    · subst hxy; simp [pairRankScore]
    · have hne : G.weight i x ≠ G.weight i y := fun hw => hxy (hdist i x y hw)
      simp [pairRankScore, hne]
  omega

/-- Case `(C2)` edge insertion with top-of-bucket reinsertion never increases
`agentRankPotential`. -/
lemma agentRankPotential_insert_top_le {n : ℕ} (G : OSMInstance n) (px : ProxyState n)
    {a t : Fin n} (ht_not : (a, t) ∉ px.knownEdges) (v : ℝ) (i : Fin n) :
    agentRankPotential G
        { weight' := updateEdgeWeight px.weight' a t v
          profile' := reinsertProfileTop px.profile' px.weight' a t v
          knownEdges := insert (a, t) px.knownEdges } i ≤
      agentRankPotential G px i := by
  classical
  let px' : ProxyState n :=
    { weight' := updateEdgeWeight px.weight' a t v
      profile' := reinsertProfileTop px.profile' px.weight' a t v
      knownEdges := insert (a, t) px.knownEdges }
  change agentRankPotential G px' i ≤ agentRankPotential G px i
  suffices hle2 : 2 * agentRankPotential G px' i ≤ 2 * agentRankPotential G px i by omega
  rw [sum_agentRankPotential_eq_double G px' i, sum_agentRankPotential_eq_double G px i]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases hi : i = a
  · subst hi
    by_cases hxy : x = y
    · subst hxy; simp [pairRankScore]
    · by_cases hw : G.weight i x = G.weight i y
      · by_cases hxt : x = t
        · subst hxt
          have hold : pairRankScore G px i x y = 1 := by
            simp [pairRankScore, ht_not, hxy, hw]
          rw [hold]
          exact pairRankScore_le_one G px' i x y
        · by_cases hyt : y = t
          · subst hyt
            have hold : pairRankScore G px i x y = 1 := by
              simp [pairRankScore, ht_not, hxy, hw]
            rw [hold]
            exact pairRankScore_le_one G px' i x y
          · have hx_mem : (i, x) ∈ px'.knownEdges ↔ (i, x) ∈ px.knownEdges := by
              simp [px', hxt]
            have hy_mem : (i, y) ∈ px'.knownEdges ↔ (i, y) ∈ px.knownEdges := by
              simp [px', hyt]
            have hlt1 : (px'.profile' i).symm x < (px'.profile' i).symm y ↔
                (px.profile' i).symm x < (px.profile' i).symm y :=
              reinsertProfileTop_rank_lt_iff_of_ne px.profile' px.weight' i t v hxt hyt
            have hlt2 : (px'.profile' i).symm y < (px'.profile' i).symm x ↔
                (px.profile' i).symm y < (px.profile' i).symm x :=
              reinsertProfileTop_rank_lt_iff_of_ne px.profile' px.weight' i t v hyt hxt
            unfold pairRankScore
            simp only [hx_mem, hy_mem, hlt1, hlt2, le_rfl]
      · simp [pairRankScore, hw]
  · have hx_mem : (i, x) ∈ px'.knownEdges ↔ (i, x) ∈ px.knownEdges := by simp [px', hi]
    have hy_mem : (i, y) ∈ px'.knownEdges ↔ (i, y) ∈ px.knownEdges := by simp [px', hi]
    have hp_eq : px'.profile' i = px.profile' i :=
      reinsertProfileTop_apply_ne px.profile' px.weight' a t v hi
    unfold pairRankScore
    simp only [hx_mem, hy_mem, hp_eq, le_rfl]

/-- Case `(C3)` weight decrease on an unknown edge with bottom-of-bucket reinsertion leaves
`agentRankPotential` unchanged. -/
lemma agentRankPotential_reinsert_bottom_eq {n : ℕ} (G : OSMInstance n) (px : ProxyState n)
    {a m : Fin n} (hm_not : (a, m) ∉ px.knownEdges) (v : ℝ) (i : Fin n) :
    agentRankPotential G
        { px with
          weight' := updateEdgeWeight px.weight' a m v
          profile' := reinsertProfileBottom px.profile' px.weight' a m v } i =
      agentRankPotential G px i := by
  classical
  unfold agentRankPotential
  congr 1
  unfold knownRankInversions
  by_cases hi : i = a
  · subst hi
    congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hy, hw, hpr, htr⟩
      have hxm : x ≠ m := fun h => hm_not (h ▸ hx)
      have hym : y ≠ m := fun h => hm_not (h ▸ hy)
      exact ⟨hx, hy, hw,
        (reinsertProfileBottom_rank_lt_iff_of_ne _ _ i m v hxm hym).mp hpr, htr⟩
    · rintro ⟨hx, hy, hw, hpr, htr⟩
      have hxm : x ≠ m := fun h => hm_not (h ▸ hx)
      have hym : y ≠ m := fun h => hm_not (h ▸ hy)
      exact ⟨hx, hy, hw,
        (reinsertProfileBottom_rank_lt_iff_of_ne _ _ i m v hxm hym).mpr hpr, htr⟩
  · have hp_eq : reinsertProfileBottom px.profile' px.weight' a m v i = px.profile' i :=
      reinsertProfileBottom_apply_ne px.profile' px.weight' a m v hi
    congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp_eq]

/-- Case `(C4)` swap strictly decreases `agentRankPotential` for the deviating agent `a`. -/
lemma agentRankPotential_swap_lt {n : ℕ} {G : OSMInstance n} {px : ProxyState n}
    {a m t : Fin n} (hmE : (a, m) ∈ px.knownEdges) (htE : (a, t) ∈ px.knownEdges)
    (hw : G.weight a m = G.weight a t)
    (hproxy : (px.profile' a).symm m < (px.profile' a).symm t)
    (htrue : (G.profile a).symm t < (G.profile a).symm m) :
    agentRankPotential G { px with profile' := swapProfileItems px.profile' a t m } a <
      agentRankPotential G px a := by
  unfold agentRankPotential
  dsimp only
  have hlt := knownRankInversions_swap_lt hmE htE hw hproxy htrue
  omega

/-- Case `(C4)` swap on agent `a` leaves `agentRankPotential` unchanged for every `i ≠ a`. -/
lemma agentRankPotential_swap_eq_of_ne {n : ℕ} (G : OSMInstance n) (px : ProxyState n)
    {a t m i : Fin n} (hi : i ≠ a) :
    agentRankPotential G { px with profile' := swapProfileItems px.profile' a t m } i =
      agentRankPotential G px i := by
  classical
  unfold agentRankPotential
  congr 1
  unfold knownRankInversions
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    swapProfileItems_apply_ne px.profile' a t m hi]

end Papers.arxiv_2407_04474
