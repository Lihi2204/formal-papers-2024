/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Ma, Jianfeng Wang, Guang Li, Sandi
   Klavžar, "On $\ell$-distance-balancedness of cubic Cayley graphs of dihedral groups",
   arXiv:2412.18893v1, https://arxiv.org/abs/2412.18893v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18893.DihedralBasic
public import PaperLib.Combinatorics.SimpleGraph.HighlyDistanceBalanced
public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Combinatorics.SimpleGraph.Prod

import TauCeti.Data.ZMod.FinEquiv

/-!
# Prism Isomorphism, Exact Distances, and Claims 1 and 2 for Type-One Dihedral Cayley Graphs

This module establishes the prism isomorphism
$\mathrm{Cay}(D_n; S_1) \cong C_n \mathbin{\square} K_2$ for $n \ge 1$, induced cycle
isomorphisms on $V_1$ and $V_2$, exact shortest-path distances on $\mathrm{Cay}(D_n; S_1)$, and
Claims 1 and 2 in the proof of Theorem 1 from Gang Ma, Jianfeng Wang, Guang Li, and Sandi
Klavžar, *On $\ell$-distance-balancedness of cubic Cayley graphs of dihedral groups*,
`arXiv:2412.18893`.

## Main declarations

* `zmodCycleDist` and API (`_def`, `_self`, `_comm`, `_eq_cycleDist`, `_shift`, `_neg`,
  `_sub_left`): circular shortest-path distance on `ZMod n`.
* `typeOnePrismIso`, `induceRotCycleIso`, `induceReflCycleIso`, and `dist_cayleyTypeOne_*`.
* `closerSet_cayleyTypeOne_one_r`, `closerSet_cayleyTypeOne_r_one`, `cayleyTypeOne_claim1`,
  `cayleyTypeOne_claim1_nat`: Claim 1 (`main.tex:297-310`).
* `cayleyTypeOne_claim2_case1`, `cayleyTypeOne_claim2_case2`, `cayleyTypeOne_claim2_case3`,
  `cayleyTypeOne_claimA`, `cayleyTypeOne_claimB`, `cayleyTypeOne_claim2_case4`,
  `cayleyTypeOne_claim2`: Claim 2 (`main.tex:313-477`).

## Source correspondence

`main.tex` (`arXiv:2412.18893`):
* `main.tex:293-295`: `induceRotCycleIso`, `induceReflCycleIso`, `typeOnePrismIso`.
* Claim 1 (`main.tex:297-310`): `closerSet_cayleyTypeOne_{one_r,r_one}`,
  `cayleyTypeOne_claim1{,_nat}`.
* Claim 2 (`main.tex:313-477`): Case 1 (`317-318`), Case 2 (`321-336`), Case 3 (`339-352`),
  and Case 4 with Claims A and B (`355-477`).

-/

public section

namespace Papers.arxiv_2412_18893

open DihedralGroup SimpleGraph

/-! ### 1. Circular Distance on `ZMod n` -/

section ZModCycleDist

/-- Circular shortest-path distance on `ZMod n`: `min (j - i).val (i - j).val`. -/
@[expose] def zmodCycleDist (n : ℕ) (i j : ZMod n) : ℕ := min (j - i).val (i - j).val

/-- Definitional unfolding of `zmodCycleDist`. -/
theorem zmodCycleDist_def (n : ℕ) (i j : ZMod n) :
    zmodCycleDist n i j = min (j - i).val (i - j).val := rfl

@[simp, grind =]
theorem zmodCycleDist_self (n : ℕ) (i : ZMod n) : zmodCycleDist n i i = 0 := by
  simp [zmodCycleDist_def]

/-- Circular distance on `ZMod n` is symmetric. -/
theorem zmodCycleDist_comm (n : ℕ) (i j : ZMod n) :
    zmodCycleDist n i j = zmodCycleDist n j i := Nat.min_comm _ _

private lemma zmod_finEquiv_symm_sub_val {n : ℕ} [NeZero n] (a b : ZMod n) :
    ((ZMod.finEquiv n).symm b - (ZMod.finEquiv n).symm a).val = (b - a).val := by
  let x := (ZMod.finEquiv n).symm b - (ZMod.finEquiv n).symm a
  have hx : (ZMod.finEquiv n) x = b - a := by
    rw [ZMod.finEquiv_apply, Fin.val_sub, ZMod.natCast_mod, Nat.cast_add,
      Nat.cast_sub ((ZMod.finEquiv n).symm a).isLt.le, ZMod.natCast_self,
      ZMod.finEquiv_symm_apply_val, ZMod.finEquiv_symm_apply_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    ring
  rw [← hx, ZMod.finEquiv_apply, ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]

/-- Equality between `zmodCycleDist` and `SimpleGraph.cycleDist` via `ZMod.finEquiv`. -/
theorem zmodCycleDist_eq_cycleDist {n : ℕ} [NeZero n] (i j : ZMod n) :
    zmodCycleDist n i j =
      cycleDist n ((ZMod.finEquiv n).symm i) ((ZMod.finEquiv n).symm j) := by
  rw [zmodCycleDist_def, cycleDist_def, zmod_finEquiv_symm_sub_val i j,
    zmod_finEquiv_symm_sub_val j i]

/-- Left translation invariance of `zmodCycleDist`. -/
theorem zmodCycleDist_shift (n : ℕ) (a i j : ZMod n) :
    zmodCycleDist n (a + i) (a + j) = zmodCycleDist n i j := by
  simp only [zmodCycleDist_def, add_sub_add_left_eq_sub]

/-- Negation invariance of `zmodCycleDist`. -/
theorem zmodCycleDist_neg (n : ℕ) (i j : ZMod n) :
    zmodCycleDist n (-i) (-j) = zmodCycleDist n i j := by
  simp only [zmodCycleDist_def, neg_sub_neg, Nat.min_comm]

/-- Left-subtraction invariance of `zmodCycleDist`. -/
theorem zmodCycleDist_sub_left (n : ℕ) (a i j : ZMod n) :
    zmodCycleDist n (a - i) (a - j) = zmodCycleDist n i j := by
  simp only [zmodCycleDist_def, sub_sub_sub_cancel_left, Nat.min_comm]

private lemma zmodCycleDist_sub_comm (n : ℕ) (a b c : ZMod n) :
    zmodCycleDist n a (b - c) = zmodCycleDist n c (b - a) := by
  rw [← zmodCycleDist_sub_left n b a (b - c), sub_sub_cancel, zmodCycleDist_comm]

private lemma zmodCycleDist_zero_cast {n k : ℕ} (hk : k < n) :
    zmodCycleDist n 0 (k : ZMod n) = min k (n - k) := by
  have _ : NeZero n := ⟨by omega⟩
  rw [zmodCycleDist_def, sub_zero, zero_sub, ZMod.val_natCast_of_lt hk]
  rcases Nat.eq_zero_or_pos k with rfl | _
  · simp
  · rw [show -(k : ZMod n) = ((n - k : ℕ) : ZMod n) by
      rw [Nat.cast_sub hk.le, ZMod.natCast_self, zero_sub], ZMod.val_natCast_of_lt (by omega)]

private lemma zmodCycleDist_one_cast {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    zmodCycleDist n 1 (k : ZMod n) = min (k - 1) (n - (k - 1)) := by
  have hsub : (k : ZMod n) - 1 = ((k - 1 : ℕ) : ZMod n) := by rw [Nat.cast_sub hk1, Nat.cast_one]
  rw [zmodCycleDist_def, hsub, show (1 : ZMod n) - (k : ZMod n) = -((k - 1 : ℕ) : ZMod n) by
    rw [← neg_sub, hsub]]
  simpa [zmodCycleDist_def] using zmodCycleDist_zero_cast (n := n) (by omega : k - 1 < n)

private lemma zmodCycleDist_one_zero {n : ℕ} (hn : 2 ≤ n) : zmodCycleDist n 1 0 = 1 := by
  have _ : Fact (1 < n) := ⟨by omega⟩
  rw [zmodCycleDist_def, zero_sub, sub_zero, ZMod.val_one,
    show (-1 : ZMod n) = ((n - 1 : ℕ) : ZMod n) by
      rw [Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self, zero_sub, Nat.cast_one],
    ZMod.val_natCast_of_lt (by omega)]
  exact Nat.min_eq_right (by omega)

end ZModCycleDist

/-! ### 2. Prism Graph Isomorphism and Induced Cycle Subgraphs -/

section PrismIso

private lemma typeOnePrismIso_map_rel_iff_one (r : ℕ) (u v : DihedralGroup 1) :
    (mulCayley (typeOneGenSet 1 r)).Adj u v ↔
      (cycleGraph 1 □ (⊤ : SimpleGraph (Fin 2))).Adj
        (match u with
        | DihedralGroup.r i => ((ZMod.finEquiv 1).symm i, 0)
        | DihedralGroup.sr i => ((ZMod.finEquiv 1).symm ((r : ZMod 1) - i), 1))
        (match v with
        | DihedralGroup.r i => ((ZMod.finEquiv 1).symm i, 0)
        | DihedralGroup.sr i => ((ZMod.finEquiv 1).symm ((r : ZMod 1) - i), 1)) := by
  rcases u with i | i <;> rcases v with j | j
  · obtain rfl : i = j := Subsingleton.elim i j; simp
  · simp only [mulCayley_adj, ne_eq, reduceCtorEq, not_false_eq_true, true_and, boxProd_adj,
      cycleGraph_one_adj, zero_ne_one, and_false, top_adj, false_or]
    have h2 : (DihedralGroup.r i)⁻¹ * DihedralGroup.sr j ∈ typeOneGenSet 1 r := by
      rw [mem_typeOneGenSet_iff le_rfl, DihedralGroup.inv_r, DihedralGroup.r_mul_sr]
      exact Or.inr (Or.inr (congrArg DihedralGroup.sr (Subsingleton.elim _ _)))
    exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Or.inl h2⟩
  · simp only [mulCayley_adj, ne_eq, reduceCtorEq, not_false_eq_true, true_and, boxProd_adj,
      cycleGraph_one_adj, one_ne_zero, and_false, top_adj, false_or]
    have h2 : (DihedralGroup.sr i)⁻¹ * DihedralGroup.r j ∈ typeOneGenSet 1 r := by
      rw [mem_typeOneGenSet_iff le_rfl, DihedralGroup.inv_sr, DihedralGroup.sr_mul_r]
      exact Or.inr (Or.inr (congrArg DihedralGroup.sr (Subsingleton.elim _ _)))
    exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Or.inl h2⟩
  · obtain rfl : i = j := Subsingleton.elim i j; simp

private lemma zmod_finEquiv_symm_cycleGraph_adj {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (a b : ZMod n) :
    (cycleGraph n).Adj ((ZMod.finEquiv n).symm a) ((ZMod.finEquiv n).symm b) ↔
      b - a = 1 ∨ b - a = -1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have _ : Fact (1 < m + 2) := ⟨by omega⟩
  have hdiff (x y : ZMod (m + 2)) :
      (ZMod.finEquiv (m + 2)).symm x - (ZMod.finEquiv (m + 2)).symm y = 1 ↔ x - y = 1 := by
    rw [Fin.ext_iff, zmod_finEquiv_symm_sub_val, Fin.val_one, ← ZMod.val_one (m + 2)]
    exact ⟨fun h ↦ ZMod.val_injective (m + 2) h, fun h ↦ congrArg ZMod.val h⟩
  rw [cycleGraph_adj, hdiff a b, hdiff b a, or_comm]
  exact or_congr_right (by rw [← neg_sub, neg_eq_iff_eq_neg])

private lemma cycle_sub_adj_iff {n : ℕ} (hn : 2 ≤ n) [NeZero n] (r i j : ZMod n) :
    (cycleGraph n).Adj ((ZMod.finEquiv n).symm ((r : ZMod n) - i))
        ((ZMod.finEquiv n).symm ((r : ZMod n) - j)) ↔
      (cycleGraph n).Adj ((ZMod.finEquiv n).symm i) ((ZMod.finEquiv n).symm j) := by
  rw [zmod_finEquiv_symm_cycleGraph_adj hn, zmod_finEquiv_symm_cycleGraph_adj hn,
    show ((r : ZMod n) - j) - ((r : ZMod n) - i) = -(j - i) by ring]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by rw [← h1, neg_neg]))
      (fun h2 ↦ Or.inl (by rw [← neg_neg (j - i), h2, neg_neg])),
    fun h ↦ h.elim (fun h1 ↦ Or.inr (by rw [h1])) (fun h2 ↦ Or.inl (by rw [h2, neg_neg]))⟩

private lemma typeOnePrismIso_map_rel_iff_ge_two {n : ℕ} (r : ℕ) (hn : 2 ≤ n) [NeZero n]
    (u v : DihedralGroup n) :
    (mulCayley (typeOneGenSet n r)).Adj u v ↔
      (cycleGraph n □ (⊤ : SimpleGraph (Fin 2))).Adj
        (match u with
        | DihedralGroup.r i => ((ZMod.finEquiv n).symm i, 0)
        | DihedralGroup.sr i => ((ZMod.finEquiv n).symm ((r : ZMod n) - i), 1))
        (match v with
        | DihedralGroup.r i => ((ZMod.finEquiv n).symm i, 0)
        | DihedralGroup.sr i => ((ZMod.finEquiv n).symm ((r : ZMod n) - i), 1)) := by
  rw [mulCayley_adj_iff_mem_of_inv_eq (one_notMem_typeOneGenSet hn)
    (typeOneGenSet_inv_eq (by omega)), mem_typeOneGenSet_iff (by omega)]
  rcases u with i | i <;> rcases v with j | j
  · rw [DihedralGroup.inv_r, DihedralGroup.r_mul_r]
    simp only [DihedralGroup.r.injEq, reduceCtorEq, or_false, boxProd_adj_left,
      zmod_finEquiv_symm_cycleGraph_adj hn, neg_add_eq_sub]
  · rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr]
    simp only [reduceCtorEq, false_or, DihedralGroup.sr.injEq, boxProd_adj, zero_ne_one,
      and_false, top_adj, ne_eq, not_false_eq_true, true_and,
      (ZMod.finEquiv n).symm.injective.eq_iff, sub_neg_eq_add, add_comm]
    exact ⟨fun h ↦ by rw [← h]; ring, fun h ↦ by rw [h]; ring⟩
  · rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_r]
    simp only [reduceCtorEq, false_or, DihedralGroup.sr.injEq, boxProd_adj, one_ne_zero,
      and_false, top_adj, ne_eq, not_false_eq_true, true_and,
      (ZMod.finEquiv n).symm.injective.eq_iff]
    exact ⟨fun h ↦ by rw [← h]; ring, fun h ↦ by rw [← h]; ring⟩
  · rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr]
    simp only [DihedralGroup.r.injEq, reduceCtorEq, or_false, boxProd_adj_left,
      cycle_sub_adj_iff hn, zmod_finEquiv_symm_cycleGraph_adj hn]

/-- Explicit prism graph isomorphism
`mulCayley (typeOneGenSet n r) ≃g cycleGraph n □ (⊤ : SimpleGraph (Fin 2))` for `1 ≤ n`. -/
@[expose] def typeOnePrismIso (n r : ℕ) (hn : 1 ≤ n) :
    mulCayley (typeOneGenSet n r) ≃g cycleGraph n □ (⊤ : SimpleGraph (Fin 2)) :=
  let _ : NeZero n := ⟨by omega⟩
  { toFun := fun g ↦ match g with
      | DihedralGroup.r i => ((ZMod.finEquiv n).symm i, 0)
      | DihedralGroup.sr i => ((ZMod.finEquiv n).symm ((r : ZMod n) - i), 1)
    invFun := fun p ↦ if p.2 = 0 then DihedralGroup.r (ZMod.finEquiv n p.1)
      else DihedralGroup.sr ((r : ZMod n) - ZMod.finEquiv n p.1)
    left_inv := fun g ↦ by
      cases g with
      | r i => change DihedralGroup.r (ZMod.finEquiv n ((ZMod.finEquiv n).symm i)) = _
               rw [RingEquiv.apply_symm_apply]
      | sr i => change DihedralGroup.sr
                  ((r : ZMod n) - ZMod.finEquiv n ((ZMod.finEquiv n).symm _)) = _
                rw [RingEquiv.apply_symm_apply, sub_sub_cancel]
    right_inv := fun ⟨x, b⟩ ↦ by
      rcases b with ⟨_ | _ | k, hb⟩
      · exact Prod.ext (RingEquiv.symm_apply_apply _ _) rfl
      · exact Prod.ext (by
          change (ZMod.finEquiv n).symm
            ((r : ZMod n) - ((r : ZMod n) - ZMod.finEquiv n x)) = x
          rw [sub_sub_cancel, RingEquiv.symm_apply_apply]) rfl
      · exact absurd hb (by omega)
    map_rel_iff' := fun {u v} ↦ by
      dsimp only [Equiv.coe_fn_mk]
      rcases Nat.eq_or_lt_of_le hn with rfl | hn2
      · convert (typeOnePrismIso_map_rel_iff_one r u v).symm
        · rcases u with _ | _ <;> exact Prod.ext (Subsingleton.elim _ _) rfl
        · rcases v with _ | _ <;> exact Prod.ext (Subsingleton.elim _ _) rfl
      · exact (typeOnePrismIso_map_rel_iff_ge_two r hn2 u v).symm }

/-- Definitional unfolding of `typeOnePrismIso`. -/
theorem typeOnePrismIso_def (n r : ℕ) (hn : 1 ≤ n) :
    typeOnePrismIso n r hn =
      let _ : NeZero n := ⟨by omega⟩
      { toFun := fun g ↦ match g with
          | DihedralGroup.r i => ((ZMod.finEquiv n).symm i, 0)
          | DihedralGroup.sr i => ((ZMod.finEquiv n).symm ((r : ZMod n) - i), 1)
        invFun := fun p ↦ if p.2 = 0 then DihedralGroup.r (ZMod.finEquiv n p.1)
          else DihedralGroup.sr ((r : ZMod n) - ZMod.finEquiv n p.1)
        left_inv := (typeOnePrismIso n r hn).left_inv
        right_inv := (typeOnePrismIso n r hn).right_inv
        map_rel_iff' := (typeOnePrismIso n r hn).map_rel_iff' } := rfl

@[simp, grind =]
theorem typeOnePrismIso_r (n r : ℕ) (hn : 1 ≤ n) [NeZero n] (i : ZMod n) :
    typeOnePrismIso n r hn (DihedralGroup.r i) = ((ZMod.finEquiv n).symm i, 0) := rfl

@[simp, grind =]
theorem typeOnePrismIso_sr (n r : ℕ) (hn : 1 ≤ n) [NeZero n] (i : ZMod n) :
    typeOnePrismIso n r hn (DihedralGroup.sr i) =
      ((ZMod.finEquiv n).symm ((r : ZMod n) - i), 1) := rfl

@[simp, grind =]
theorem typeOnePrismIso_symm_zero (n r : ℕ) (hn : 1 ≤ n) [NeZero n] (x : Fin n) :
    (typeOnePrismIso n r hn).symm (x, 0) = DihedralGroup.r (ZMod.finEquiv n x) := rfl

@[simp, grind =]
theorem typeOnePrismIso_symm_one (n r : ℕ) (hn : 1 ≤ n) [NeZero n] (x : Fin n) :
    (typeOnePrismIso n r hn).symm (x, 1) =
      DihedralGroup.sr ((r : ZMod n) - ZMod.finEquiv n x) := rfl

/-- Cycle graph isomorphism on the induced subgraph $\Gamma_1 = \Gamma[V_1]$. -/
@[expose] def induceRotCycleIso (n r : ℕ) (hn : 1 ≤ n) :
    (mulCayley (typeOneGenSet n r)).induce (rotVertexSet n) ≃g cycleGraph n :=
  let _ : NeZero n := ⟨by omega⟩
  { toFun := fun x ↦ (typeOnePrismIso n r hn x.1).1
    invFun := fun j ↦ ⟨DihedralGroup.r (ZMod.finEquiv n j), r_mem_rotVertexSet _⟩
    left_inv := fun ⟨_, hg⟩ ↦ by
      obtain ⟨i, rfl⟩ := mem_rotVertexSet_iff.mp hg
      dsimp only; rw [typeOnePrismIso_r, RingEquiv.apply_symm_apply]
    right_inv := fun j ↦ by
      change (typeOnePrismIso n r hn (DihedralGroup.r (ZMod.finEquiv n j))).1 = j
      rw [typeOnePrismIso_r, RingEquiv.symm_apply_apply]
    map_rel_iff' := fun {x y} ↦ by
      rcases x with ⟨_, hx⟩; rcases y with ⟨_, hy⟩
      obtain ⟨i, rfl⟩ := mem_rotVertexSet_iff.mp hx
      obtain ⟨j, rfl⟩ := mem_rotVertexSet_iff.mp hy
      change (cycleGraph n).Adj (typeOnePrismIso n r hn (DihedralGroup.r i)).1
        (typeOnePrismIso n r hn (DihedralGroup.r j)).1 ↔
        (mulCayley (typeOneGenSet n r)).Adj (DihedralGroup.r i) (DihedralGroup.r j)
      rw [typeOnePrismIso_r, typeOnePrismIso_r, ← (typeOnePrismIso n r hn).map_rel_iff,
        typeOnePrismIso_r, typeOnePrismIso_r, boxProd_adj_left] }

/-- Definitional unfolding of `induceRotCycleIso`. -/
theorem induceRotCycleIso_def (n r : ℕ) (hn : 1 ≤ n) :
    induceRotCycleIso n r hn =
      let _ : NeZero n := ⟨by omega⟩
      { toFun := fun x ↦ (typeOnePrismIso n r hn x.1).1
        invFun := fun j ↦ ⟨DihedralGroup.r (ZMod.finEquiv n j), r_mem_rotVertexSet _⟩
        left_inv := (induceRotCycleIso n r hn).left_inv
        right_inv := (induceRotCycleIso n r hn).right_inv
        map_rel_iff' := (induceRotCycleIso n r hn).map_rel_iff' } := rfl

@[simp, grind =]
theorem induceRotCycleIso_apply (n r : ℕ) (hn : 1 ≤ n) [NeZero n] (i : ZMod n)
    (hi : DihedralGroup.r i ∈ rotVertexSet n) :
    induceRotCycleIso n r hn ⟨DihedralGroup.r i, hi⟩ = (ZMod.finEquiv n).symm i := rfl

@[simp, grind =]
theorem induceRotCycleIso_symm_apply (n r : ℕ) (hn : 1 ≤ n) [NeZero n] (j : Fin n) :
    (induceRotCycleIso n r hn).symm j =
      ⟨DihedralGroup.r (ZMod.finEquiv n j), r_mem_rotVertexSet _⟩ := rfl

/-- Cycle graph isomorphism on the induced subgraph $\Gamma_2 = \Gamma[V_2]$. -/
@[expose] def induceReflCycleIso (n r : ℕ) (hn : 1 ≤ n) :
    (mulCayley (typeOneGenSet n r)).induce (reflVertexSet n) ≃g cycleGraph n :=
  let _ : NeZero n := ⟨by omega⟩
  { toFun := fun x ↦ match x.1 with
      | DihedralGroup.r _ => 0
      | DihedralGroup.sr i => (ZMod.finEquiv n).symm i
    invFun := fun j ↦ ⟨DihedralGroup.sr (ZMod.finEquiv n j), sr_mem_reflVertexSet _⟩
    left_inv := fun ⟨_, hg⟩ ↦ by
      obtain ⟨i, rfl⟩ := mem_reflVertexSet_iff.mp hg
      dsimp only; rw [RingEquiv.apply_symm_apply]
    right_inv := fun j ↦ by dsimp only; rw [RingEquiv.symm_apply_apply]
    map_rel_iff' := fun {x y} ↦ by
      rcases x with ⟨_, hx⟩; rcases y with ⟨_, hy⟩
      obtain ⟨i, rfl⟩ := mem_reflVertexSet_iff.mp hx
      obtain ⟨j, rfl⟩ := mem_reflVertexSet_iff.mp hy
      change (cycleGraph n).Adj ((ZMod.finEquiv n).symm i) ((ZMod.finEquiv n).symm j) ↔
        (mulCayley (typeOneGenSet n r)).Adj (DihedralGroup.sr i) (DihedralGroup.sr j)
      rw [← (typeOnePrismIso n r hn).map_rel_iff, typeOnePrismIso_sr, typeOnePrismIso_sr,
        boxProd_adj_left]
      rcases Nat.eq_or_lt_of_le hn with rfl | hn2
      · simp [cycleGraph_one_adj]
      · exact (cycle_sub_adj_iff hn2 _ _ _).symm }

/-- Definitional unfolding of `induceReflCycleIso`. -/
theorem induceReflCycleIso_def (n r : ℕ) (hn : 1 ≤ n) :
    induceReflCycleIso n r hn =
      let _ : NeZero n := ⟨by omega⟩
      { toFun := fun x ↦ match x.1 with
          | DihedralGroup.r _ => 0
          | DihedralGroup.sr i => (ZMod.finEquiv n).symm i
        invFun := fun j ↦ ⟨DihedralGroup.sr (ZMod.finEquiv n j), sr_mem_reflVertexSet _⟩
        left_inv := (induceReflCycleIso n r hn).left_inv
        right_inv := (induceReflCycleIso n r hn).right_inv
        map_rel_iff' := (induceReflCycleIso n r hn).map_rel_iff' } := rfl

@[simp, grind =]
theorem induceReflCycleIso_apply (n r : ℕ) (hn : 1 ≤ n) [NeZero n] (i : ZMod n)
    (hi : DihedralGroup.sr i ∈ reflVertexSet n) :
    induceReflCycleIso n r hn ⟨DihedralGroup.sr i, hi⟩ = (ZMod.finEquiv n).symm i := rfl

@[simp, grind =]
theorem induceReflCycleIso_symm_apply (n r : ℕ) (hn : 1 ≤ n) [NeZero n] (j : Fin n) :
    (induceReflCycleIso n r hn).symm j =
      ⟨DihedralGroup.sr (ZMod.finEquiv n j), sr_mem_reflVertexSet _⟩ := rfl

/-- The induced subgraph $\Gamma_1 = \Gamma[V_1]$ is connected for `1 ≤ n`. -/
theorem connected_induce_rotVertexSet {n r : ℕ} (hn : 1 ≤ n) :
    ((mulCayley (typeOneGenSet n r)).induce (rotVertexSet n)).Connected :=
  (induceRotCycleIso n r hn).connected_iff.mpr (connected_cycleGraph hn)

/-- The induced subgraph $\Gamma_2 = \Gamma[V_2]$ is connected for `1 ≤ n`. -/
theorem connected_induce_reflVertexSet {n r : ℕ} (hn : 1 ≤ n) :
    ((mulCayley (typeOneGenSet n r)).induce (reflVertexSet n)).Connected :=
  (induceReflCycleIso n r hn).connected_iff.mpr (connected_cycleGraph hn)

/-- Exact distance in $\Gamma_1 = \Gamma[V_1]$ equals `zmodCycleDist n i j`. -/
theorem dist_induce_rotVertexSet {n r : ℕ} (hn : 1 ≤ n) (i j : ZMod n)
    (hi : DihedralGroup.r i ∈ rotVertexSet n) (hj : DihedralGroup.r j ∈ rotVertexSet n) :
    ((mulCayley (typeOneGenSet n r)).induce (rotVertexSet n)).dist
      ⟨DihedralGroup.r i, hi⟩ ⟨DihedralGroup.r j, hj⟩ = zmodCycleDist n i j := by
  have _ : NeZero n := ⟨by omega⟩
  rw [← (induceRotCycleIso n r hn).dist_eq, induceRotCycleIso_apply, induceRotCycleIso_apply,
    dist_cycleGraph, zmodCycleDist_eq_cycleDist]

/-- Exact distance in $\Gamma_2 = \Gamma[V_2]$ equals `zmodCycleDist n i j`. -/
theorem dist_induce_reflVertexSet {n r : ℕ} (hn : 1 ≤ n) (i j : ZMod n)
    (hi : DihedralGroup.sr i ∈ reflVertexSet n) (hj : DihedralGroup.sr j ∈ reflVertexSet n) :
    ((mulCayley (typeOneGenSet n r)).induce (reflVertexSet n)).dist
      ⟨DihedralGroup.sr i, hi⟩ ⟨DihedralGroup.sr j, hj⟩ = zmodCycleDist n i j := by
  have _ : NeZero n := ⟨by omega⟩
  rw [← (induceReflCycleIso n r hn).dist_eq, induceReflCycleIso_apply, induceReflCycleIso_apply,
    dist_cycleGraph, zmodCycleDist_eq_cycleDist]

end PrismIso

/-! ### 3. Exact Distances in `mulCayley (typeOneGenSet n r)` -/

section ExactDistances

/-- Rotation-to-rotation distance in `mulCayley (typeOneGenSet n r)`. -/
theorem dist_cayleyTypeOne_r_r {n r : ℕ} (hn : 1 ≤ n) (i j : ZMod n) :
    (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.r i) (DihedralGroup.r j) =
      zmodCycleDist n i j := by
  have _ : NeZero n := ⟨by omega⟩
  rw [← (typeOnePrismIso n r hn).dist_eq, typeOnePrismIso_r, typeOnePrismIso_r,
    SimpleGraph.dist, edist_boxProd, edist_cycleGraph, edist_top, ← zmodCycleDist_eq_cycleDist]
  simp

/-- Reflection-to-reflection distance in `mulCayley (typeOneGenSet n r)`. -/
theorem dist_cayleyTypeOne_sr_sr {n r : ℕ} (hn : 1 ≤ n) (i j : ZMod n) :
    (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.sr i) (DihedralGroup.sr j) =
      zmodCycleDist n i j := by
  have _ : NeZero n := ⟨by omega⟩
  rw [← (typeOnePrismIso n r hn).dist_eq, typeOnePrismIso_sr, typeOnePrismIso_sr,
    SimpleGraph.dist, edist_boxProd, edist_cycleGraph, edist_top]
  dsimp only; rw [← zmodCycleDist_eq_cycleDist, zmodCycleDist_sub_left]; simp

/-- Rotation-to-reflection distance in `mulCayley (typeOneGenSet n r)`. -/
theorem dist_cayleyTypeOne_r_sr {n r : ℕ} (hn : 1 ≤ n) (i j : ZMod n) :
    (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.r i) (DihedralGroup.sr j) =
      zmodCycleDist n i ((r : ZMod n) - j) + 1 := by
  have _ : NeZero n := ⟨by omega⟩
  rw [← (typeOnePrismIso n r hn).dist_eq, typeOnePrismIso_r, typeOnePrismIso_sr,
    SimpleGraph.dist, edist_boxProd, edist_cycleGraph, edist_top]
  dsimp only; rw [← zmodCycleDist_eq_cycleDist]; simp

/-- Reflection-to-rotation distance in `mulCayley (typeOneGenSet n r)`. -/
theorem dist_cayleyTypeOne_sr_r {n r : ℕ} (hn : 1 ≤ n) (i j : ZMod n) :
    (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.sr i) (DihedralGroup.r j) =
      zmodCycleDist n ((r : ZMod n) - i) j + 1 := by
  rw [SimpleGraph.dist_comm, dist_cayleyTypeOne_r_sr hn, zmodCycleDist_comm]

/-- Distance from `1` to `DihedralGroup.r i` in `mulCayley (typeOneGenSet n r)`. -/
theorem dist_cayleyTypeOne_one_r {n r : ℕ} (hn : 1 ≤ n) (i : ZMod n) :
    (mulCayley (typeOneGenSet n r)).dist 1 (DihedralGroup.r i) = zmodCycleDist n 0 i := by
  rw [DihedralGroup.one_def, dist_cayleyTypeOne_r_r hn]

/-- Distance from `1` to `DihedralGroup.sr i` in `mulCayley (typeOneGenSet n r)`. -/
theorem dist_cayleyTypeOne_one_sr {n r : ℕ} (hn : 1 ≤ n) (i : ZMod n) :
    (mulCayley (typeOneGenSet n r)).dist 1 (DihedralGroup.sr i) =
      zmodCycleDist n (r : ZMod n) i + 1 := by
  rw [DihedralGroup.one_def, dist_cayleyTypeOne_r_sr hn,
    ← zmodCycleDist_sub_left n (r : ZMod n) (r : ZMod n) i, sub_self,
    zmodCycleDist_comm n 0 ((r : ZMod n) - i)]

end ExactDistances

/-! ### 4. Claim 1 (`closerSet 1 (r s)` vs `closerSet (r s) 1`) -/

section Claim1

private lemma dist_induce_rot_one_left {n r : ℕ} (hn : 1 ≤ n) (i : ZMod n)
    (h1 : (1 : DihedralGroup n) ∈ rotVertexSet n) (hi : DihedralGroup.r i ∈ rotVertexSet n) :
    ((mulCayley (typeOneGenSet n r)).induce (rotVertexSet n)).dist
      ⟨1, h1⟩ ⟨DihedralGroup.r i, hi⟩ = zmodCycleDist n 0 i := by
  have h1eq : (⟨1, h1⟩ : rotVertexSet n) = ⟨DihedralGroup.r 0, r_mem_rotVertexSet 0⟩ :=
    Subtype.ext DihedralGroup.one_def
  rw [h1eq, dist_induce_rotVertexSet hn]

private lemma dist_r_one_eq_induce_rot {n r : ℕ} (hn : 1 ≤ n) (i : ZMod n)
    (hi : DihedralGroup.r i ∈ rotVertexSet n) (h1 : (1 : DihedralGroup n) ∈ rotVertexSet n) :
    (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.r i) 1 =
      ((mulCayley (typeOneGenSet n r)).induce (rotVertexSet n)).dist
        ⟨DihedralGroup.r i, hi⟩ ⟨1, h1⟩ := by
  rw [SimpleGraph.dist_comm (v := 1), dist_cayleyTypeOne_one_r hn,
    ← dist_induce_rot_one_left hn i h1 hi, SimpleGraph.dist_comm]

private lemma dist_sr_r_eq_induce_refl {n r : ℕ} (hn : 1 ≤ n) (i j : ZMod n)
    (hi : DihedralGroup.sr i ∈ reflVertexSet n)
    (hrj : DihedralGroup.sr ((r : ZMod n) - j) ∈ reflVertexSet n) :
    (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.sr i) (DihedralGroup.r j) =
      ((mulCayley (typeOneGenSet n r)).induce (reflVertexSet n)).dist
        ⟨DihedralGroup.sr i, hi⟩ ⟨DihedralGroup.sr ((r : ZMod n) - j), hrj⟩ + 1 := by
  rw [dist_cayleyTypeOne_sr_r hn, dist_induce_reflVertexSet hn,
    zmodCycleDist_sub_comm n i (r : ZMod n) j, zmodCycleDist_comm n ((r : ZMod n) - i) j]

private lemma ext_rot_refl_union {n : ℕ} (A : Set (rotVertexSet n))
    (B : Set (reflVertexSet n)) (C : Set (DihedralGroup n))
    (hr : ∀ i, DihedralGroup.r i ∈ C ↔ ⟨DihedralGroup.r i, r_mem_rotVertexSet i⟩ ∈ A)
    (hsr : ∀ i, DihedralGroup.sr i ∈ C ↔ ⟨DihedralGroup.sr i, sr_mem_reflVertexSet i⟩ ∈ B) :
    C = (Subtype.val '' A) ∪ (Subtype.val '' B) := by
  ext w; simp only [Set.mem_union, Set.mem_image, Subtype.exists]
  rcases w with i | i
  · rw [hr]
    exact ⟨fun h ↦ Or.inl ⟨DihedralGroup.r i, r_mem_rotVertexSet i, h, rfl⟩,
      fun h ↦ h.elim (fun ⟨_, _, h, rfl⟩ ↦ h)
        fun ⟨_, hg, _, e⟩ ↦ absurd (e ▸ hg) (r_notMem_reflVertexSet i)⟩
  · rw [hsr]
    exact ⟨fun h ↦ Or.inr ⟨DihedralGroup.sr i, sr_mem_reflVertexSet i, h, rfl⟩,
      fun h ↦ h.elim (fun ⟨_, hg, _, e⟩ ↦ absurd (e ▸ hg) (sr_notMem_rotVertexSet i))
        fun ⟨_, _, h, rfl⟩ ↦ h⟩

private lemma closerSet_one_r_pair {n r : ℕ} (hn : 1 ≤ n) (s : ZMod n) :
    (mulCayley (typeOneGenSet n r)).closerSet 1 (DihedralGroup.r s) =
      (Subtype.val '' ((mulCayley (typeOneGenSet n r)).induce (rotVertexSet n)).closerSet
        ⟨1, DihedralGroup.one_def ▸ r_mem_rotVertexSet 0⟩
        ⟨DihedralGroup.r s, r_mem_rotVertexSet s⟩) ∪
      (Subtype.val '' ((mulCayley (typeOneGenSet n r)).induce (reflVertexSet n)).closerSet
        ⟨DihedralGroup.sr (r : ZMod n), sr_mem_reflVertexSet _⟩
        ⟨DihedralGroup.sr ((r : ZMod n) - s), sr_mem_reflVertexSet _⟩) ∧
    (mulCayley (typeOneGenSet n r)).closerSet (DihedralGroup.r s) 1 =
      (Subtype.val '' ((mulCayley (typeOneGenSet n r)).induce (rotVertexSet n)).closerSet
        ⟨DihedralGroup.r s, r_mem_rotVertexSet s⟩
        ⟨1, DihedralGroup.one_def ▸ r_mem_rotVertexSet 0⟩) ∪
      (Subtype.val '' ((mulCayley (typeOneGenSet n r)).induce (reflVertexSet n)).closerSet
        ⟨DihedralGroup.sr ((r : ZMod n) - s), sr_mem_reflVertexSet _⟩
        ⟨DihedralGroup.sr (r : ZMod n), sr_mem_reflVertexSet _⟩) := by
  have hc := connected_cayleyTypeOne (r := r) hn
  have hc1 := connected_induce_rotVertexSet (r := r) hn
  have hc2 := connected_induce_reflVertexSet (r := r) hn
  refine ⟨ext_rot_refl_union _ _ _ (fun i ↦ ?_) (fun i ↦ ?_),
    ext_rot_refl_union _ _ _ (fun i ↦ ?_) (fun i ↦ ?_)⟩
  all_goals first
    | rw [hc.mem_closerSet_iff, hc1.mem_closerSet_iff,
        dist_r_one_eq_induce_rot hn i (r_mem_rotVertexSet i) _, dist_cayleyTypeOne_r_r hn,
        ← dist_induce_rotVertexSet hn i s (r_mem_rotVertexSet i) (r_mem_rotVertexSet s)]
    | rw [hc.mem_closerSet_iff, hc2.mem_closerSet_iff, SimpleGraph.dist_comm (v := 1),
        dist_cayleyTypeOne_one_sr hn, zmodCycleDist_comm,
        ← dist_induce_reflVertexSet hn i (r : ZMod n) (sr_mem_reflVertexSet i) _,
        dist_sr_r_eq_induce_refl hn i s (sr_mem_reflVertexSet i) _, add_lt_add_iff_right]

/-- Closer-set decomposition of `closerSet 1 (r s)` into the induced rotation and reflection
subgraphs. -/
theorem closerSet_cayleyTypeOne_one_r {n r : ℕ} (hn : 1 ≤ n) (s : ZMod n) :
    (mulCayley (typeOneGenSet n r)).closerSet 1 (DihedralGroup.r s) =
      (Subtype.val ''
        ((mulCayley (typeOneGenSet n r)).induce (rotVertexSet n)).closerSet
          ⟨1, DihedralGroup.one_def ▸ r_mem_rotVertexSet 0⟩
          ⟨DihedralGroup.r s, r_mem_rotVertexSet s⟩) ∪
      (Subtype.val ''
        ((mulCayley (typeOneGenSet n r)).induce (reflVertexSet n)).closerSet
          ⟨DihedralGroup.sr (r : ZMod n), sr_mem_reflVertexSet _⟩
          ⟨DihedralGroup.sr ((r : ZMod n) - s), sr_mem_reflVertexSet _⟩) :=
  (closerSet_one_r_pair hn s).1

/-- Closer-set decomposition of `closerSet (r s) 1` into the induced rotation and reflection
subgraphs. -/
theorem closerSet_cayleyTypeOne_r_one {n r : ℕ} (hn : 1 ≤ n) (s : ZMod n) :
    (mulCayley (typeOneGenSet n r)).closerSet (DihedralGroup.r s) 1 =
      (Subtype.val ''
        ((mulCayley (typeOneGenSet n r)).induce (rotVertexSet n)).closerSet
          ⟨DihedralGroup.r s, r_mem_rotVertexSet s⟩
          ⟨1, DihedralGroup.one_def ▸ r_mem_rotVertexSet 0⟩) ∪
      (Subtype.val ''
        ((mulCayley (typeOneGenSet n r)).induce (reflVertexSet n)).closerSet
          ⟨DihedralGroup.sr ((r : ZMod n) - s), sr_mem_reflVertexSet _⟩
          ⟨DihedralGroup.sr (r : ZMod n), sr_mem_reflVertexSet _⟩) :=
  (closerSet_one_r_pair hn s).2

private lemma disjoint_rot_refl_val_image {n : ℕ}
    (A : Set (rotVertexSet n)) (B : Set (reflVertexSet n)) :
    Disjoint (Subtype.val '' A) (Subtype.val '' B) := by
  refine Set.disjoint_left.mpr fun g hA hB ↦ ?_
  obtain ⟨⟨_, hg1⟩, _, rfl⟩ := hA
  obtain ⟨⟨_, hg2⟩, _, hEq⟩ := hB
  obtain ⟨i, rfl⟩ := mem_rotVertexSet_iff.mp hg1
  dsimp only at hEq; rw [hEq] at hg2; exact r_notMem_reflVertexSet i hg2

/-- The identity `1` and any rotation `DihedralGroup.r s` are distance-balanced in
`mulCayley (typeOneGenSet n r)`. -/
theorem cayleyTypeOne_claim1 {n r : ℕ} (hn : 1 ≤ n) (s : ZMod n) :
    (mulCayley (typeOneGenSet n r)).AreDistanceBalanced 1 (DihedralGroup.r s) := by
  have _ : NeZero n := ⟨by omega⟩
  rw [areDistanceBalanced_iff_ncard_eq, closerSet_cayleyTypeOne_one_r hn s,
    closerSet_cayleyTypeOne_r_one hn s,
    Set.ncard_union_eq (disjoint_rot_refl_val_image _ _),
    Set.ncard_union_eq (disjoint_rot_refl_val_image _ _),
    Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_image_of_injective _ Subtype.val_injective]
  have hbal1 := (induceRotCycleIso n r hn).areDistanceBalanced_iff.mp
    (areDistanceBalanced_cycleGraph
      (induceRotCycleIso n r hn ⟨DihedralGroup.r 0, r_mem_rotVertexSet 0⟩)
      (induceRotCycleIso n r hn ⟨DihedralGroup.r s, r_mem_rotVertexSet s⟩))
  have hbal2 := (induceReflCycleIso n r hn).areDistanceBalanced_iff.mp
    (areDistanceBalanced_cycleGraph
      (induceReflCycleIso n r hn ⟨DihedralGroup.sr (r : ZMod n), sr_mem_reflVertexSet _⟩)
      (induceReflCycleIso n r hn ⟨DihedralGroup.sr ((r : ZMod n) - s), sr_mem_reflVertexSet _⟩))
  have h1eq : (⟨DihedralGroup.r 0, r_mem_rotVertexSet 0⟩ : rotVertexSet n) =
      ⟨1, DihedralGroup.one_def ▸ r_mem_rotVertexSet 0⟩ := Subtype.ext DihedralGroup.one_def.symm
  rw [h1eq] at hbal1; rw [areDistanceBalanced_iff_ncard_eq] at hbal1 hbal2; rw [hbal1, hbal2]

/-- Natural-exponent form of distance balance between `1` and `aGen n ^ s` in
`mulCayley (typeOneGenSet n r)`. -/
theorem cayleyTypeOne_claim1_nat {n r s : ℕ} (hn : 1 ≤ n) :
    (mulCayley (typeOneGenSet n r)).AreDistanceBalanced 1 (aGen n ^ s) := by
  rw [aGen_pow]; exact cayleyTypeOne_claim1 hn (s : ZMod n)

end Claim1

/-! ### 5. Claim 2 (`closerSet 1 (sr s)` vs `closerSet (sr s) 1`) -/

section Claim2

private lemma ncard_rot_eq_refl (n : ℕ) :
    (rotVertexSet n).ncard = Nat.card (ZMod n) ∧
    (reflVertexSet n).ncard = Nat.card (ZMod n) := by
  have h1 : rotVertexSet n = Set.range (DihedralGroup.r : ZMod n → DihedralGroup n) := by
    ext g; simp [eq_comm]
  have h2 : reflVertexSet n = Set.range (DihedralGroup.sr : ZMod n → DihedralGroup n) := by
    ext g; simp [eq_comm]
  exact ⟨h1 ▸ Set.ncard_range_of_injective (fun _ _ h ↦ DihedralGroup.r.inj h),
    h2 ▸ Set.ncard_range_of_injective (fun _ _ h ↦ DihedralGroup.sr.inj h)⟩

private def typeOneConjIso (n r : ℕ) (hn : 1 ≤ n) :
    mulCayley (typeOneGenSet n r) ≃g mulCayley (typeOneGenSet n r) where
  toFun g := DihedralGroup.sr (r : ZMod n) * g * DihedralGroup.sr (r : ZMod n)
  invFun g := DihedralGroup.sr (r : ZMod n) * g * DihedralGroup.sr (r : ZMod n)
  left_inv g := by
    simp only [mul_assoc, DihedralGroup.sr_mul_self, mul_one]
    rw [← mul_assoc, DihedralGroup.sr_mul_self, one_mul]
  right_inv g := by
    simp only [mul_assoc, DihedralGroup.sr_mul_self, mul_one]
    rw [← mul_assoc, DihedralGroup.sr_mul_self, one_mul]
  map_rel_iff' {u v} := by
    have hconj (x : DihedralGroup n) :
        DihedralGroup.sr (r : ZMod n) * x * DihedralGroup.sr (r : ZMod n) ∈
            typeOneGenSet n r ↔ x ∈ typeOneGenSet n r := by
      rw [mem_typeOneGenSet_iff hn, mem_typeOneGenSet_iff hn]
      rcases x with i | i
      · rw [DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr,
          show (r : ZMod n) - ((r : ZMod n) + i) = -i by ring]
        simp only [DihedralGroup.r.injEq, reduceCtorEq, or_false, neg_eq_iff_eq_neg, neg_neg]
        exact or_comm
      · rw [DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr]
        simp only [reduceCtorEq, false_or, DihedralGroup.sr.injEq]
        exact ⟨fun h ↦ by
            calc i = 2 * (r : ZMod n) - ((r : ZMod n) - (i - (r : ZMod n))) := by ring
              _ = 2 * (r : ZMod n) - (r : ZMod n) := by rw [h]
              _ = (r : ZMod n) := by ring,
          fun h ↦ by rw [h]; ring⟩
    have hcalc (x y : DihedralGroup n) :
        (DihedralGroup.sr (r : ZMod n) * x * DihedralGroup.sr (r : ZMod n))⁻¹ *
          (DihedralGroup.sr (r : ZMod n) * y * DihedralGroup.sr (r : ZMod n)) =
          DihedralGroup.sr (r : ZMod n) * (x⁻¹ * y) * DihedralGroup.sr (r : ZMod n) := by
      rw [mul_inv_rev, mul_inv_rev, DihedralGroup.inv_sr]
      simp only [mul_assoc]
      rw [← mul_assoc (DihedralGroup.sr (r : ZMod n)) (DihedralGroup.sr (r : ZMod n)),
        DihedralGroup.sr_mul_self, one_mul]
    have hne : DihedralGroup.sr (r : ZMod n) * u * DihedralGroup.sr (r : ZMod n) ≠
        DihedralGroup.sr (r : ZMod n) * v * DihedralGroup.sr (r : ZMod n) ↔ u ≠ v := by
      simp [mul_left_inj, mul_right_inj]
    simp only [Equiv.coe_fn_mk, mulCayley_adj, hne, hcalc u v, hcalc v u, hconj]

private lemma typeOneConjIso_r (n r : ℕ) (hn : 1 ≤ n) (i : ZMod n) :
    typeOneConjIso n r hn (DihedralGroup.r i) = DihedralGroup.r (-i) := by
  change DihedralGroup.sr (r : ZMod n) * DihedralGroup.r i * DihedralGroup.sr (r : ZMod n) = _
  rw [DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]; congr 1; ring

private lemma typeOneConjIso_sr (n r : ℕ) (hn : 1 ≤ n) (i : ZMod n) :
    typeOneConjIso n r hn (DihedralGroup.sr i) = DihedralGroup.sr (2 * (r : ZMod n) - i) := by
  change DihedralGroup.sr (r : ZMod n) * DihedralGroup.sr i * DihedralGroup.sr (r : ZMod n) = _
  rw [DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr]; congr 1; ring

private lemma typeOneConjIso_one (n r : ℕ) (hn : 1 ≤ n) : typeOneConjIso n r hn 1 = 1 := by
  rw [DihedralGroup.one_def, typeOneConjIso_r, neg_zero]

private lemma typeOneConjIso_sr_sub_one (n r : ℕ) (hn : 1 ≤ n) :
    typeOneConjIso n r hn (DihedralGroup.sr ((r : ZMod n) - 1)) =
      DihedralGroup.sr ((r : ZMod n) + 1) := by
  rw [typeOneConjIso_sr]; congr 1; ring

private lemma typeOneConjIso_involutive (n r : ℕ) (hn : 1 ≤ n) (w : DihedralGroup n) :
    typeOneConjIso n r hn (typeOneConjIso n r hn w) = w :=
  (typeOneConjIso n r hn).left_inv w

/-! #### Case 1: `s = r` -/

/-- For `s = r`, the closer set `closerSet 1 (sr r)` equals `rotVertexSet n`. -/
theorem closerSet_cayleyTypeOne_one_sr_eq {n r : ℕ} (hn : 1 ≤ n) :
    (mulCayley (typeOneGenSet n r)).closerSet 1 (DihedralGroup.sr (r : ZMod n)) =
      rotVertexSet n := by
  have hconn := connected_cayleyTypeOne (r := r) hn
  ext w; rw [hconn.mem_closerSet_iff, mem_rotVertexSet_iff]
  rcases w with i | i
  · simp only [DihedralGroup.r.injEq, exists_eq', iff_true]
    rw [SimpleGraph.dist_comm (v := 1), dist_cayleyTypeOne_one_r hn, dist_cayleyTypeOne_r_sr hn,
      sub_self, zmodCycleDist_comm n 0 i]; omega
  · simp only [reduceCtorEq, exists_false, iff_false, not_lt]
    rw [SimpleGraph.dist_comm (v := 1), dist_cayleyTypeOne_one_sr hn, dist_cayleyTypeOne_sr_sr hn,
      zmodCycleDist_comm n (r : ZMod n) i]; omega

/-- For `s = r`, the closer set `closerSet (sr r) 1` equals `reflVertexSet n`. -/
theorem closerSet_cayleyTypeOne_sr_eq_one {n r : ℕ} (hn : 1 ≤ n) :
    (mulCayley (typeOneGenSet n r)).closerSet (DihedralGroup.sr (r : ZMod n)) 1 =
      reflVertexSet n := by
  have hconn := connected_cayleyTypeOne (r := r) hn
  ext w; rw [hconn.mem_closerSet_iff, mem_reflVertexSet_iff]
  rcases w with i | i
  · simp only [reduceCtorEq, exists_false, iff_false, not_lt]
    rw [SimpleGraph.dist_comm (v := 1), dist_cayleyTypeOne_one_r hn, dist_cayleyTypeOne_r_sr hn,
      sub_self, zmodCycleDist_comm n 0 i]; omega
  · simp only [DihedralGroup.sr.injEq, exists_eq', iff_true]
    rw [SimpleGraph.dist_comm (v := 1), dist_cayleyTypeOne_one_sr hn, dist_cayleyTypeOne_sr_sr hn,
      zmodCycleDist_comm n (r : ZMod n) i]; omega

/-- The identity `1` and reflection `sr r` are distance-balanced in
`mulCayley (typeOneGenSet n r)`. -/
theorem cayleyTypeOne_claim2_case1 {n r : ℕ} (hn : 1 ≤ n) :
    (mulCayley (typeOneGenSet n r)).AreDistanceBalanced 1 (DihedralGroup.sr (r : ZMod n)) := by
  rw [areDistanceBalanced_def, closerSet_cayleyTypeOne_one_sr_eq hn,
    closerSet_cayleyTypeOne_sr_eq_one hn]
  refine ⟨{
    toFun := fun ⟨g, _⟩ ↦
      ⟨DihedralGroup.sr (match g with | .r i => i | .sr i => i), sr_mem_reflVertexSet _⟩
    invFun := fun ⟨g, _⟩ ↦
      ⟨DihedralGroup.r (match g with | .r i => i | .sr i => i), r_mem_rotVertexSet _⟩
    left_inv := fun ⟨_, hg⟩ ↦ by obtain ⟨i, rfl⟩ := mem_rotVertexSet_iff.mp hg; rfl
    right_inv := fun ⟨_, hg⟩ ↦ by obtain ⟨i, rfl⟩ := mem_reflVertexSet_iff.mp hg; rfl }⟩

/-! #### Case 2: `s = r - 1` (`2 ≤ n`) -/

private lemma dist_one_r_vs_sr_sub_one {n r k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.r (k : ZMod n)) 1 = min k (n - k) ∧
    (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.r (k : ZMod n))
        (DihedralGroup.sr ((r : ZMod n) - 1)) =
      if k = 0 then 2 else min (k - 1) (n - (k - 1)) + 1 := by
  rw [SimpleGraph.dist_comm (v := 1), dist_cayleyTypeOne_one_r (by omega),
    dist_cayleyTypeOne_r_sr (by omega), sub_sub_cancel, zmodCycleDist_zero_cast hk]
  refine ⟨rfl, ?_⟩; rw [zmodCycleDist_comm]
  split_ifs with hk0
  · subst hk0; rw [Nat.cast_zero, zmodCycleDist_one_zero hn]
  · rw [zmodCycleDist_one_cast (by omega) hk]

private lemma dist_one_sr_vs_sr_sub_one {n r k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.sr ((r : ZMod n) + (k : ZMod n))) 1 =
      min k (n - k) + 1 ∧
    (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.sr ((r : ZMod n) + (k : ZMod n)))
        (DihedralGroup.sr ((r : ZMod n) - 1)) =
      if k + 1 = n then 0 else min (k + 1) (n - (k + 1)) := by
  rw [SimpleGraph.dist_comm (v := 1), dist_cayleyTypeOne_one_sr (by omega),
    dist_cayleyTypeOne_sr_sr (by omega)]
  have h1 : zmodCycleDist n (r : ZMod n) ((r : ZMod n) + (k : ZMod n)) = min k (n - k) := by
    rw [← zmodCycleDist_shift n (-(r : ZMod n))]; simp [zmodCycleDist_zero_cast hk]
  have h2 : zmodCycleDist n ((r : ZMod n) + (k : ZMod n)) ((r : ZMod n) - 1) =
      if k + 1 = n then 0 else min (k + 1) (n - (k + 1)) := by
    rw [sub_eq_add_neg, zmodCycleDist_shift, zmodCycleDist_comm,
      show zmodCycleDist n (-1) (k : ZMod n) = zmodCycleDist n 0 ((k + 1 : ℕ) : ZMod n) by
        rw [← zmodCycleDist_shift n (1 : ZMod n), add_neg_cancel, Nat.cast_add, Nat.cast_one,
          add_comm 1 (k : ZMod n)]]
    split_ifs with hkn
    · rw [hkn, ZMod.natCast_self, zmodCycleDist_self]
    · exact zmodCycleDist_zero_cast (by omega)
  exact ⟨by rw [h1], h2⟩

private lemma dist_one_r_eq_sr_sub_one {n r i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hi2 : i ≤ n / 2) :
    (mulCayley (typeOneGenSet n r)).dist 1 (DihedralGroup.r (i : ZMod n)) =
      (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.sr ((r : ZMod n) - 1))
        (DihedralGroup.r (i : ZMod n)) := by
  have hp := dist_one_r_vs_sr_sub_one (r := r) hn (by omega : i < n)
  rw [SimpleGraph.dist_comm (v := DihedralGroup.r _),
    SimpleGraph.dist_comm (v := DihedralGroup.r _), hp.1, hp.2]
  simp only [show i ≠ 0 by omega, ↓reduceIte]; omega

private lemma dist_one_sr_eq_sr_sub_one {n r i : ℕ} (hn : 2 ≤ n) (hi1 : r ≤ i)
    (hi2 : i ≤ r + n / 2 - 1) :
    (mulCayley (typeOneGenSet n r)).dist 1 (DihedralGroup.sr (i : ZMod n)) =
      (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.sr ((r : ZMod n) - 1))
        (DihedralGroup.sr (i : ZMod n)) := by
  let k := i - r
  have hik : (i : ZMod n) = (r : ZMod n) + (k : ZMod n) := by
    rw [← Nat.cast_add, Nat.add_sub_cancel' hi1]
  have hp := dist_one_sr_vs_sr_sub_one (r := r) hn (by dsimp [k]; omega : k < n)
  rw [hik, SimpleGraph.dist_comm (u := 1), SimpleGraph.dist_comm (v := DihedralGroup.sr _),
    hp.1, hp.2]
  simp only [show k + 1 ≠ n by dsimp [k]; omega, ↓reduceIte]; dsimp [k]; omega

/-- For even `n ≥ 2` and `1 ≤ i ≤ n / 2`, the rotation `a^i` is equidistant from `1` and
`ba^{r-1}`. -/
theorem dist_cayleyTypeOne_one_r_eq_sr_sub_one_of_even {n r : ℕ} (hn : 2 ≤ n) (heven : Even n)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n / 2) :
    (mulCayley (typeOneGenSet n r)).dist 1 (DihedralGroup.r (i : ZMod n)) =
      (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.sr ((r : ZMod n) - 1))
        (DihedralGroup.r (i : ZMod n)) := by
  obtain ⟨m, rfl⟩ := heven; exact dist_one_r_eq_sr_sub_one hn hi1 hi2

/-- For even `n ≥ 2` and `r ≤ i ≤ r + n / 2 - 1`, the reflection `ba^i` is equidistant from `1`
and `ba^{r-1}`. -/
theorem dist_cayleyTypeOne_one_sr_eq_sr_sub_one_of_even {n r : ℕ} (hn : 2 ≤ n) (heven : Even n)
    {i : ℕ} (hi1 : r ≤ i) (hi2 : i ≤ r + n / 2 - 1) :
    (mulCayley (typeOneGenSet n r)).dist 1 (DihedralGroup.sr (i : ZMod n)) =
      (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.sr ((r : ZMod n) - 1))
        (DihedralGroup.sr (i : ZMod n)) := by
  obtain ⟨m, rfl⟩ := heven; exact dist_one_sr_eq_sr_sub_one hn hi1 hi2

/-- For odd `n ≥ 2` and `1 ≤ i ≤ (n - 1) / 2`, the rotation `a^i` is equidistant from `1` and
`ba^{r-1}`. -/
theorem dist_cayleyTypeOne_one_r_eq_sr_sub_one_of_odd {n r : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ (n - 1) / 2) :
    (mulCayley (typeOneGenSet n r)).dist 1 (DihedralGroup.r (i : ZMod n)) =
      (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.sr ((r : ZMod n) - 1))
        (DihedralGroup.r (i : ZMod n)) := by
  obtain ⟨m, rfl⟩ := hodd; exact dist_one_r_eq_sr_sub_one hn hi1 (by omega)

/-- For odd `n ≥ 2` and `r ≤ i ≤ r + (n - 1) / 2 - 1`, the reflection `ba^i` is equidistant from
`1` and `ba^{r-1}`. -/
theorem dist_cayleyTypeOne_one_sr_eq_sr_sub_one_of_odd {n r : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    {i : ℕ} (hi1 : r ≤ i) (hi2 : i ≤ r + (n - 1) / 2 - 1) :
    (mulCayley (typeOneGenSet n r)).dist 1 (DihedralGroup.sr (i : ZMod n)) =
      (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.sr ((r : ZMod n) - 1))
        (DihedralGroup.sr (i : ZMod n)) := by
  obtain ⟨m, rfl⟩ := hodd; exact dist_one_sr_eq_sr_sub_one hn hi1 (by omega)

private lemma closerSet_one_sr_sub_one_common {n r : ℕ} (hn : 2 ≤ n) :
    (mulCayley (typeOneGenSet n r)).closerSet 1 (DihedralGroup.sr ((r : ZMod n) - 1)) =
      rotVertexSet n \ {g | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n / 2 ∧ g = DihedralGroup.r (i : ZMod n)} ∧
    (mulCayley (typeOneGenSet n r)).closerSet (DihedralGroup.sr ((r : ZMod n) - 1)) 1 =
      reflVertexSet n \
        {g | ∃ i : ℕ, r ≤ i ∧ i ≤ r + n / 2 - 1 ∧ g = DihedralGroup.sr (i : ZMod n)} := by
  have _ : NeZero n := ⟨by omega⟩
  have hc := connected_cayleyTypeOne (r := r) (by omega : 1 ≤ n)
  refine ⟨?_, ?_⟩
  · ext w; rw [hc.mem_closerSet_iff, Set.mem_sdiff, mem_rotVertexSet_iff, Set.mem_ofPred_eq]
    rcases w with z | z
    · have hp := dist_one_r_vs_sr_sub_one (r := r) hn z.val_lt
      rw [ZMod.natCast_zmod_val] at hp; rw [hp.1, hp.2]
      simp only [DihedralGroup.r.injEq, exists_eq', true_and]
      refine ⟨fun hlt ⟨i, hi1, hi2, hEq⟩ ↦ ?_, fun hnot ↦ ?_⟩
      · have hv : z.val = i := by rw [hEq, ZMod.val_natCast_of_lt (by omega)]
        rw [← hv] at hi1 hi2; simp only [show z.val ≠ 0 by omega, ↓reduceIte] at hlt; omega
      · have : ¬ (1 ≤ z.val ∧ z.val ≤ n / 2) :=
          fun ⟨h1, h2⟩ ↦ hnot ⟨z.val, h1, h2, by rw [ZMod.natCast_zmod_val]⟩
        split_ifs <;> omega
    · have hp := dist_one_sr_vs_sr_sub_one (r := r) hn (z - (r : ZMod n)).val_lt
      rw [ZMod.natCast_zmod_val, add_sub_cancel] at hp; rw [hp.1, hp.2]
      simp only [reduceCtorEq, exists_false, false_and, iff_false, not_lt]; split_ifs <;> omega
  · ext w; rw [hc.mem_closerSet_iff, Set.mem_sdiff, mem_reflVertexSet_iff, Set.mem_ofPred_eq]
    rcases w with z | z
    · have hp := dist_one_r_vs_sr_sub_one (r := r) hn z.val_lt
      rw [ZMod.natCast_zmod_val] at hp; rw [hp.1, hp.2]
      simp only [reduceCtorEq, exists_false, false_and, iff_false, not_lt]; split_ifs <;> omega
    · have hp := dist_one_sr_vs_sr_sub_one (r := r) hn (z - (r : ZMod n)).val_lt
      rw [ZMod.natCast_zmod_val, add_sub_cancel] at hp; rw [hp.1, hp.2]
      simp only [DihedralGroup.sr.injEq, exists_eq', true_and]
      refine ⟨fun hlt ⟨i, hi1, hi2, hEq⟩ ↦ ?_, fun hnot ↦ ?_⟩
      · rw [show (z - (r : ZMod n)).val = i - r by
          rw [show z - (r : ZMod n) = ((i - r : ℕ) : ZMod n) by rw [hEq, ← Nat.cast_sub hi1],
            ZMod.val_natCast_of_lt (by omega)]] at hlt
        simp only [show i - r + 1 ≠ n by omega, ↓reduceIte] at hlt; omega
      · have : ¬ (z - (r : ZMod n)).val ≤ n / 2 - 1 := fun hle ↦
          hnot ⟨r + (z - (r : ZMod n)).val, Nat.le_add_right _ _, by omega, by
            rw [Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel]⟩
        split_ifs <;> omega

/-- Exact formula for `closerSet 1 (sr (r - 1))` when `n ≥ 2` is even. -/
theorem closerSet_cayleyTypeOne_one_sr_sub_one_of_even {n r : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (mulCayley (typeOneGenSet n r)).closerSet 1 (DihedralGroup.sr ((r : ZMod n) - 1)) =
      rotVertexSet n \ {g | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n / 2 ∧ g = DihedralGroup.r (i : ZMod n)} := by
  obtain ⟨m, rfl⟩ := heven; exact (closerSet_one_sr_sub_one_common hn).1

/-- Exact formula for `closerSet (sr (r - 1)) 1` when `n ≥ 2` is even. -/
theorem closerSet_cayleyTypeOne_sr_sub_one_one_of_even {n r : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (mulCayley (typeOneGenSet n r)).closerSet (DihedralGroup.sr ((r : ZMod n) - 1)) 1 =
      reflVertexSet n \
        {g | ∃ i : ℕ, r ≤ i ∧ i ≤ r + n / 2 - 1 ∧ g = DihedralGroup.sr (i : ZMod n)} := by
  obtain ⟨m, rfl⟩ := heven; exact (closerSet_one_sr_sub_one_common hn).2

/-- Exact formula for `closerSet 1 (sr (r - 1))` when `n ≥ 2` is odd. -/
theorem closerSet_cayleyTypeOne_one_sr_sub_one_of_odd {n r : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    (mulCayley (typeOneGenSet n r)).closerSet 1 (DihedralGroup.sr ((r : ZMod n) - 1)) =
      rotVertexSet n \
        {g | ∃ i : ℕ, 1 ≤ i ∧ i ≤ (n - 1) / 2 ∧ g = DihedralGroup.r (i : ZMod n)} := by
  have hdiv : (n - 1) / 2 = n / 2 := by obtain ⟨m, rfl⟩ := hodd; omega
  rw [hdiv]; exact (closerSet_one_sr_sub_one_common hn).1

/-- Exact formula for `closerSet (sr (r - 1)) 1` when `n ≥ 2` is odd. -/
theorem closerSet_cayleyTypeOne_sr_sub_one_one_of_odd {n r : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    (mulCayley (typeOneGenSet n r)).closerSet (DihedralGroup.sr ((r : ZMod n) - 1)) 1 =
      reflVertexSet n \
        {g | ∃ i : ℕ, r ≤ i ∧ i ≤ r + (n - 1) / 2 - 1 ∧ g = DihedralGroup.sr (i : ZMod n)} := by
  have hdiv : (n - 1) / 2 = n / 2 := by obtain ⟨m, rfl⟩ := hodd; omega
  rw [hdiv]; exact (closerSet_one_sr_sub_one_common hn).2

/-- The identity `1` and reflection `sr (r - 1)` are distance-balanced in
`mulCayley (typeOneGenSet n r)` for `2 ≤ n`. -/
theorem cayleyTypeOne_claim2_case2 {n r : ℕ} (hn : 2 ≤ n) :
    (mulCayley (typeOneGenSet n r)).AreDistanceBalanced 1
      (DihedralGroup.sr ((r : ZMod n) - 1)) := by
  have _ : NeZero n := ⟨by omega⟩
  rw [areDistanceBalanced_iff_ncard_eq,
    (closerSet_one_sr_sub_one_common (r := r) hn).1,
    (closerSet_one_sr_sub_one_common (r := r) hn).2]
  let f₁ : Fin (n / 2) → DihedralGroup n := fun k ↦ DihedralGroup.r ((k.val + 1 : ℕ) : ZMod n)
  let f₂ : Fin (n / 2) → DihedralGroup n := fun k ↦ DihedralGroup.sr ((r + k.val : ℕ) : ZMod n)
  have hf1_inj : Function.Injective f₁ := fun k₁ k₂ h ↦ by
    have hv := congrArg ZMod.val (DihedralGroup.r.inj h)
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact Fin.ext (by omega)
  have hf2_inj : Function.Injective f₂ := fun k₁ k₂ h ↦ by
    have h' := DihedralGroup.sr.inj h; push_cast at h'
    have hv := congrArg ZMod.val (add_left_cancel h')
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact Fin.ext hv
  have hf1 : {g | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n / 2 ∧ g = DihedralGroup.r (i : ZMod n)} =
      f₁ '' Set.univ := by
    ext g; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, f₁]
    exact ⟨by rintro ⟨i, hi1, hi2, rfl⟩; exact ⟨⟨i - 1, by omega⟩, by
        simp [Nat.sub_add_cancel hi1]⟩,
      fun ⟨k, hk⟩ ↦ ⟨k.val + 1, by omega, by omega, hk.symm⟩⟩
  have hf2 : {g | ∃ i : ℕ, r ≤ i ∧ i ≤ r + n / 2 - 1 ∧ g = DihedralGroup.sr (i : ZMod n)} =
      f₂ '' Set.univ := by
    ext g; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, f₂]
    exact ⟨by rintro ⟨i, hi1, hi2, rfl⟩; exact ⟨⟨i - r, by omega⟩, by
        simp [Nat.add_sub_cancel' hi1]⟩,
      fun ⟨k, hk⟩ ↦ ⟨r + k.val, Nat.le_add_right _ _, by omega, hk.symm⟩⟩
  rw [hf1, hf2,
    Set.ncard_sdiff (by rintro _ ⟨k, _, rfl⟩; exact r_mem_rotVertexSet _),
    Set.ncard_sdiff (by rintro _ ⟨k, _, rfl⟩; exact sr_mem_reflVertexSet _),
    Set.ncard_image_of_injective _ hf1_inj, Set.ncard_image_of_injective _ hf2_inj,
    (ncard_rot_eq_refl n).1, (ncard_rot_eq_refl n).2]

/-! #### Case 3: `s = r + 1` (`2 ≤ n`), via `typeOneConjIso` -/

private lemma dist_one_r_neg_eq_sr_add_one {n r i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i)
    (hi2 : i ≤ n / 2) :
    (mulCayley (typeOneGenSet n r)).dist 1 (DihedralGroup.r ((n - i : ℕ) : ZMod n)) =
      (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.sr ((r : ZMod n) + 1))
        (DihedralGroup.r ((n - i : ℕ) : ZMod n)) := by
  have hr : typeOneConjIso n r (by omega) (DihedralGroup.r (i : ZMod n)) =
      DihedralGroup.r ((n - i : ℕ) : ZMod n) := by
    rw [typeOneConjIso_r, Nat.cast_sub (by omega : i ≤ n), ZMod.natCast_self, zero_sub]
  rw [← typeOneConjIso_one n r (by omega), ← hr, ← typeOneConjIso_sr_sub_one n r (by omega),
    (typeOneConjIso n r (by omega)).dist_eq, (typeOneConjIso n r (by omega)).dist_eq]
  exact dist_one_r_eq_sr_sub_one hn hi1 hi2

private lemma dist_one_sr_sub_eq_sr_add_one {n r i : ℕ} (hn : 2 ≤ n) (hi2 : i ≤ n / 2 - 1) :
    (mulCayley (typeOneGenSet n r)).dist 1 (DihedralGroup.sr ((r : ZMod n) - (i : ZMod n))) =
      (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.sr ((r : ZMod n) + 1))
        (DihedralGroup.sr ((r : ZMod n) - (i : ZMod n))) := by
  have hsr : typeOneConjIso n r (by omega) (DihedralGroup.sr ((r + i : ℕ) : ZMod n)) =
      DihedralGroup.sr ((r : ZMod n) - (i : ZMod n)) := by
    rw [typeOneConjIso_sr]; congr 1; push_cast; ring
  rw [← typeOneConjIso_one n r (by omega), ← hsr, ← typeOneConjIso_sr_sub_one n r (by omega),
    (typeOneConjIso n r (by omega)).dist_eq, (typeOneConjIso n r (by omega)).dist_eq]
  exact dist_one_sr_eq_sr_sub_one hn (Nat.le_add_right r i) (by omega)

/-- For even `n ≥ 2` and `1 ≤ i ≤ n / 2`, the rotation `a^{n-i}` is equidistant from `1` and
`ba^{r+1}`. -/
theorem dist_cayleyTypeOne_one_r_neg_eq_sr_add_one_of_even {n r : ℕ} (hn : 2 ≤ n)
    (heven : Even n) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n / 2) :
    (mulCayley (typeOneGenSet n r)).dist 1 (DihedralGroup.r ((n - i : ℕ) : ZMod n)) =
      (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.sr ((r : ZMod n) + 1))
        (DihedralGroup.r ((n - i : ℕ) : ZMod n)) := by
  obtain ⟨m, rfl⟩ := heven; exact dist_one_r_neg_eq_sr_add_one hn hi1 hi2

/-- For even `n ≥ 2` and `0 ≤ i ≤ n / 2 - 1`, the reflection `ba^{r-i}` is equidistant from `1`
and `ba^{r+1}`. -/
theorem dist_cayleyTypeOne_one_sr_sub_eq_sr_add_one_of_even {n r : ℕ} (hn : 2 ≤ n)
    (heven : Even n) {i : ℕ} (hi2 : i ≤ n / 2 - 1) :
    (mulCayley (typeOneGenSet n r)).dist 1 (DihedralGroup.sr ((r : ZMod n) - (i : ZMod n))) =
      (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.sr ((r : ZMod n) + 1))
        (DihedralGroup.sr ((r : ZMod n) - (i : ZMod n))) := by
  obtain ⟨m, rfl⟩ := heven; exact dist_one_sr_sub_eq_sr_add_one hn hi2

/-- For odd `n ≥ 2` and `1 ≤ i ≤ (n - 1) / 2`, the rotation `a^{n-i}` is equidistant from `1` and
`ba^{r+1}`. -/
theorem dist_cayleyTypeOne_one_r_neg_eq_sr_add_one_of_odd {n r : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ (n - 1) / 2) :
    (mulCayley (typeOneGenSet n r)).dist 1 (DihedralGroup.r ((n - i : ℕ) : ZMod n)) =
      (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.sr ((r : ZMod n) + 1))
        (DihedralGroup.r ((n - i : ℕ) : ZMod n)) := by
  obtain ⟨m, rfl⟩ := hodd; exact dist_one_r_neg_eq_sr_add_one hn hi1 (by omega)

/-- For odd `n ≥ 2` and `0 ≤ i ≤ (n - 1) / 2 - 1`, the reflection `ba^{r-i}` is equidistant from
`1` and `ba^{r+1}`. -/
theorem dist_cayleyTypeOne_one_sr_sub_eq_sr_add_one_of_odd {n r : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    {i : ℕ} (hi2 : i ≤ (n - 1) / 2 - 1) :
    (mulCayley (typeOneGenSet n r)).dist 1 (DihedralGroup.sr ((r : ZMod n) - (i : ZMod n))) =
      (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.sr ((r : ZMod n) + 1))
        (DihedralGroup.sr ((r : ZMod n) - (i : ZMod n))) :=
  dist_one_sr_sub_eq_sr_add_one hn (by obtain ⟨m, rfl⟩ := hodd; omega)

private lemma closerSet_one_sr_add_one_common {n r : ℕ} (hn : 2 ≤ n) :
    (mulCayley (typeOneGenSet n r)).closerSet 1 (DihedralGroup.sr ((r : ZMod n) + 1)) =
      rotVertexSet n \
        {g | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n / 2 ∧ g = DihedralGroup.r ((n - i : ℕ) : ZMod n)} ∧
    (mulCayley (typeOneGenSet n r)).closerSet (DihedralGroup.sr ((r : ZMod n) + 1)) 1 =
      reflVertexSet n \
        {g | ∃ i : ℕ, i ≤ n / 2 - 1 ∧ g = DihedralGroup.sr ((r : ZMod n) - (i : ZMod n))} := by
  have hi1 := (typeOneConjIso n r (by omega)).preimage_closerSet
    1 (DihedralGroup.sr ((r : ZMod n) - 1))
  have hi2 := (typeOneConjIso n r (by omega)).preimage_closerSet
    (DihedralGroup.sr ((r : ZMod n) - 1)) 1
  rw [typeOneConjIso_one, typeOneConjIso_sr_sub_one] at hi1 hi2
  have hsub := closerSet_one_sr_sub_one_common (r := r) hn
  refine ⟨?_, ?_⟩
  · ext w
    have hm : typeOneConjIso n r (by omega) w ∈
        (mulCayley (typeOneGenSet n r)).closerSet 1 (DihedralGroup.sr ((r : ZMod n) - 1)) ↔
        w ∈ (mulCayley (typeOneGenSet n r)).closerSet 1
          (DihedralGroup.sr ((r : ZMod n) + 1)) := by
      rw [← hi1, Set.mem_preimage, typeOneConjIso_involutive]
    rw [← hm, hsub.1, Set.mem_sdiff, Set.mem_sdiff, mem_rotVertexSet_iff, mem_rotVertexSet_iff,
      Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    rcases w with z | z
    · rw [typeOneConjIso_r]; simp only [DihedralGroup.r.injEq, exists_eq', true_and]
      refine not_congr ⟨fun ⟨i, a, b, e⟩ ↦ ⟨i, a, b, ?_⟩, fun ⟨i, a, b, e⟩ ↦ ⟨i, a, b, ?_⟩⟩
      · rw [Nat.cast_sub (by omega : i ≤ n), ZMod.natCast_self, zero_sub, ← e, neg_neg]
      · rw [e, Nat.cast_sub (by omega : i ≤ n), ZMod.natCast_self, zero_sub, neg_neg]
    · rw [typeOneConjIso_sr]; simp
  · ext w
    have hm : typeOneConjIso n r (by omega) w ∈
        (mulCayley (typeOneGenSet n r)).closerSet (DihedralGroup.sr ((r : ZMod n) - 1)) 1 ↔
        w ∈ (mulCayley (typeOneGenSet n r)).closerSet
          (DihedralGroup.sr ((r : ZMod n) + 1)) 1 := by
      rw [← hi2, Set.mem_preimage, typeOneConjIso_involutive]
    rw [← hm, hsub.2, Set.mem_sdiff, Set.mem_sdiff, mem_reflVertexSet_iff,
      mem_reflVertexSet_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    rcases w with z | z
    · rw [typeOneConjIso_r]; simp
    · rw [typeOneConjIso_sr]; simp only [DihedralGroup.sr.injEq, exists_eq', true_and]
      refine not_congr ⟨fun ⟨i, hi1, hi2, e⟩ ↦ ⟨i - r, by omega, ?_⟩,
        fun ⟨i, hi2, e⟩ ↦ ⟨r + i, Nat.le_add_right _ _, by omega, ?_⟩⟩
      · rw [Nat.cast_sub hi1]
        calc z = 2 * (r : ZMod n) - (2 * (r : ZMod n) - z) := by ring
          _ = 2 * (r : ZMod n) - (i : ZMod n) := by rw [e]
          _ = (r : ZMod n) - ((i : ZMod n) - (r : ZMod n)) := by ring
      · rw [Nat.cast_add, e]; ring

/-- Exact formula for `closerSet 1 (sr (r + 1))` when `n ≥ 2` is even. -/
theorem closerSet_cayleyTypeOne_one_sr_add_one_of_even {n r : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (mulCayley (typeOneGenSet n r)).closerSet 1 (DihedralGroup.sr ((r : ZMod n) + 1)) =
      rotVertexSet n \
        {g | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n / 2 ∧ g = DihedralGroup.r ((n - i : ℕ) : ZMod n)} := by
  obtain ⟨m, rfl⟩ := heven; exact (closerSet_one_sr_add_one_common hn).1

/-- Exact formula for `closerSet (sr (r + 1)) 1` when `n ≥ 2` is even. -/
theorem closerSet_cayleyTypeOne_sr_add_one_one_of_even {n r : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (mulCayley (typeOneGenSet n r)).closerSet (DihedralGroup.sr ((r : ZMod n) + 1)) 1 =
      reflVertexSet n \
        {g | ∃ i : ℕ, i ≤ n / 2 - 1 ∧ g = DihedralGroup.sr ((r : ZMod n) - (i : ZMod n))} := by
  obtain ⟨m, rfl⟩ := heven; exact (closerSet_one_sr_add_one_common hn).2

/-- Exact formula for `closerSet 1 (sr (r + 1))` when `n ≥ 2` is odd. -/
theorem closerSet_cayleyTypeOne_one_sr_add_one_of_odd {n r : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    (mulCayley (typeOneGenSet n r)).closerSet 1 (DihedralGroup.sr ((r : ZMod n) + 1)) =
      rotVertexSet n \
        {g | ∃ i : ℕ, 1 ≤ i ∧ i ≤ (n - 1) / 2 ∧
          g = DihedralGroup.r ((n - i : ℕ) : ZMod n)} := by
  have hdiv : (n - 1) / 2 = n / 2 := by obtain ⟨m, rfl⟩ := hodd; omega
  rw [hdiv]; exact (closerSet_one_sr_add_one_common hn).1

/-- Exact formula for `closerSet (sr (r + 1)) 1` when `n ≥ 2` is odd. -/
theorem closerSet_cayleyTypeOne_sr_add_one_one_of_odd {n r : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    (mulCayley (typeOneGenSet n r)).closerSet (DihedralGroup.sr ((r : ZMod n) + 1)) 1 =
      reflVertexSet n \
        {g | ∃ i : ℕ, i ≤ (n - 1) / 2 - 1 ∧
          g = DihedralGroup.sr ((r : ZMod n) - (i : ZMod n))} := by
  have hdiv : (n - 1) / 2 = n / 2 := by obtain ⟨m, rfl⟩ := hodd; omega
  rw [hdiv]; exact (closerSet_one_sr_add_one_common hn).2

/-- The identity `1` and reflection `sr (r + 1)` are distance-balanced in
`mulCayley (typeOneGenSet n r)` for `2 ≤ n`. -/
theorem cayleyTypeOne_claim2_case3 {n r : ℕ} (hn : 2 ≤ n) :
    (mulCayley (typeOneGenSet n r)).AreDistanceBalanced 1
      (DihedralGroup.sr ((r : ZMod n) + 1)) := by
  rw [← typeOneConjIso_one n r (by omega), ← typeOneConjIso_sr_sub_one n r (by omega)]
  exact (typeOneConjIso n r (by omega)).areDistanceBalanced_iff.mpr
    (cayleyTypeOne_claim2_case2 hn)

/-! #### Case 4: General `s` (`s ∉ {r, r - 1, r + 1}`), Claims A and B -/

/-- Exact decomposition of `closerSet 1 (sr s)` in terms of distances in the induced rotation and
reflection subgraphs. -/
theorem closerSet_cayleyTypeOne_one_sr_eq_union {n r : ℕ} (hn : 1 ≤ n) (s : ZMod n) :
    (mulCayley (typeOneGenSet n r)).closerSet 1 (DihedralGroup.sr s) =
      {g | ∃ i : ZMod n, g = DihedralGroup.r i ∧
        ((mulCayley (typeOneGenSet n r)).induce (rotVertexSet n)).dist
          ⟨1, DihedralGroup.one_def ▸ r_mem_rotVertexSet 0⟩
          ⟨DihedralGroup.r i, r_mem_rotVertexSet i⟩ <
        ((mulCayley (typeOneGenSet n r)).induce (rotVertexSet n)).dist
          ⟨DihedralGroup.r ((r : ZMod n) - s), r_mem_rotVertexSet _⟩
          ⟨DihedralGroup.r i, r_mem_rotVertexSet i⟩ + 1} ∪
      {g | ∃ i : ZMod n, g = DihedralGroup.sr i ∧
        ((mulCayley (typeOneGenSet n r)).induce (reflVertexSet n)).dist
          ⟨DihedralGroup.sr (r : ZMod n), sr_mem_reflVertexSet _⟩
          ⟨DihedralGroup.sr i, sr_mem_reflVertexSet i⟩ + 1 <
        ((mulCayley (typeOneGenSet n r)).induce (reflVertexSet n)).dist
          ⟨DihedralGroup.sr s, sr_mem_reflVertexSet s⟩
          ⟨DihedralGroup.sr i, sr_mem_reflVertexSet i⟩} := by
  have hconn := connected_cayleyTypeOne (r := r) hn
  ext w; simp only [hconn.mem_closerSet_iff, Set.mem_union, Set.mem_ofPred_eq]
  rcases w with i | i
  · simp only [DihedralGroup.r.injEq, reduceCtorEq, false_and, exists_false, or_false,
      exists_eq_left']
    rw [dist_induce_rot_one_left hn, dist_induce_rotVertexSet hn,
      SimpleGraph.dist_comm (v := 1), dist_cayleyTypeOne_one_r hn,
      dist_cayleyTypeOne_r_sr hn, zmodCycleDist_comm n ((r : ZMod n) - s) i]
  · simp only [DihedralGroup.sr.injEq, reduceCtorEq, false_and, exists_false, false_or,
      exists_eq_left']
    rw [dist_induce_reflVertexSet hn, dist_induce_reflVertexSet hn,
      SimpleGraph.dist_comm (v := 1), dist_cayleyTypeOne_one_sr hn,
      SimpleGraph.dist_comm (v := DihedralGroup.sr s), dist_cayleyTypeOne_sr_sr hn]

/-- Exact decomposition of `closerSet (sr s) 1` in terms of distances in the induced rotation and
reflection subgraphs. -/
theorem closerSet_cayleyTypeOne_sr_one_eq_union {n r : ℕ} (hn : 1 ≤ n) (s : ZMod n) :
    (mulCayley (typeOneGenSet n r)).closerSet (DihedralGroup.sr s) 1 =
      {g | ∃ i : ZMod n, g = DihedralGroup.r i ∧
        ((mulCayley (typeOneGenSet n r)).induce (rotVertexSet n)).dist
          ⟨DihedralGroup.r ((r : ZMod n) - s), r_mem_rotVertexSet _⟩
          ⟨DihedralGroup.r i, r_mem_rotVertexSet i⟩ + 1 <
        ((mulCayley (typeOneGenSet n r)).induce (rotVertexSet n)).dist
          ⟨1, DihedralGroup.one_def ▸ r_mem_rotVertexSet 0⟩
          ⟨DihedralGroup.r i, r_mem_rotVertexSet i⟩} ∪
      {g | ∃ i : ZMod n, g = DihedralGroup.sr i ∧
        ((mulCayley (typeOneGenSet n r)).induce (reflVertexSet n)).dist
          ⟨DihedralGroup.sr s, sr_mem_reflVertexSet s⟩
          ⟨DihedralGroup.sr i, sr_mem_reflVertexSet i⟩ <
        ((mulCayley (typeOneGenSet n r)).induce (reflVertexSet n)).dist
          ⟨DihedralGroup.sr (r : ZMod n), sr_mem_reflVertexSet _⟩
          ⟨DihedralGroup.sr i, sr_mem_reflVertexSet i⟩ + 1} := by
  have hconn := connected_cayleyTypeOne (r := r) hn
  ext w; simp only [hconn.mem_closerSet_iff, Set.mem_union, Set.mem_ofPred_eq]
  rcases w with i | i
  · simp only [DihedralGroup.r.injEq, reduceCtorEq, false_and, exists_false, or_false,
      exists_eq_left']
    rw [dist_induce_rotVertexSet hn, dist_induce_rot_one_left hn,
      dist_cayleyTypeOne_r_sr hn, SimpleGraph.dist_comm (v := 1),
      dist_cayleyTypeOne_one_r hn, zmodCycleDist_comm n ((r : ZMod n) - s) i]
  · simp only [DihedralGroup.sr.injEq, reduceCtorEq, false_and, exists_false, false_or,
      exists_eq_left']
    rw [dist_induce_reflVertexSet hn, dist_induce_reflVertexSet hn,
      SimpleGraph.dist_comm (v := DihedralGroup.sr s), dist_cayleyTypeOne_sr_sr hn,
      SimpleGraph.dist_comm (v := 1), dist_cayleyTypeOne_one_sr hn]

/-- Distance-swap identity `d(ba^s, ba^{s+i}) = d(1, a^i)` in `mulCayley (typeOneGenSet n r)`. -/
theorem dist_cayleyTypeOne_sr_sr_shift {n r : ℕ} (hn : 1 ≤ n) (s i : ZMod n) :
    (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.sr s) (DihedralGroup.sr (s + i)) =
      (mulCayley (typeOneGenSet n r)).dist 1 (DihedralGroup.r i) := by
  rw [dist_cayleyTypeOne_sr_sr hn, dist_cayleyTypeOne_one_r hn, ← zmodCycleDist_shift n (-s)]
  simp

/-- Distance-swap identity `d(1, ba^{s+i}) = d(ba^s, a^i)` in `mulCayley (typeOneGenSet n r)`. -/
theorem dist_cayleyTypeOne_one_sr_shift {n r : ℕ} (hn : 1 ≤ n) (s i : ZMod n) :
    (mulCayley (typeOneGenSet n r)).dist 1 (DihedralGroup.sr (s + i)) =
      (mulCayley (typeOneGenSet n r)).dist (DihedralGroup.sr s) (DihedralGroup.r i) := by
  rw [dist_cayleyTypeOne_one_sr hn, dist_cayleyTypeOne_sr_r hn]
  congr 1; simp only [zmodCycleDist_def]
  rw [show s + i - (r : ZMod n) = i - ((r : ZMod n) - s) by ring,
    show (r : ZMod n) - (s + i) = ((r : ZMod n) - s) - i by ring]

/-- Closer-set correspondence `a^i ∈ closerSet 1 (ba^s) ↔ ba^{s+i} ∈ closerSet (ba^s) 1`. -/
theorem cayleyTypeOne_claimA {n r : ℕ} (hn : 1 ≤ n) (s i : ZMod n) :
    DihedralGroup.r i ∈ (mulCayley (typeOneGenSet n r)).closerSet 1 (DihedralGroup.sr s) ↔
      DihedralGroup.sr (s + i) ∈
        (mulCayley (typeOneGenSet n r)).closerSet (DihedralGroup.sr s) 1 := by
  have hconn := connected_cayleyTypeOne (r := r) hn
  rw [hconn.mem_closerSet_iff, hconn.mem_closerSet_iff, SimpleGraph.dist_comm (v := 1),
    SimpleGraph.dist_comm (u := DihedralGroup.r i),
    SimpleGraph.dist_comm (u := DihedralGroup.sr (s + i)),
    SimpleGraph.dist_comm (u := DihedralGroup.sr (s + i)),
    dist_cayleyTypeOne_sr_sr_shift hn, dist_cayleyTypeOne_one_sr_shift hn]

/-- Closer-set correspondence `a^i ∈ closerSet (ba^s) 1 ↔ ba^{s+i} ∈ closerSet 1 (ba^s)`. -/
theorem cayleyTypeOne_claimB {n r : ℕ} (hn : 1 ≤ n) (s i : ZMod n) :
    DihedralGroup.r i ∈ (mulCayley (typeOneGenSet n r)).closerSet (DihedralGroup.sr s) 1 ↔
      DihedralGroup.sr (s + i) ∈
        (mulCayley (typeOneGenSet n r)).closerSet 1 (DihedralGroup.sr s) := by
  have hconn := connected_cayleyTypeOne (r := r) hn
  rw [hconn.mem_closerSet_iff, hconn.mem_closerSet_iff,
    SimpleGraph.dist_comm (u := DihedralGroup.r i), SimpleGraph.dist_comm (v := 1),
    SimpleGraph.dist_comm (u := DihedralGroup.sr (s + i)),
    SimpleGraph.dist_comm (u := DihedralGroup.sr (s + i)),
    dist_cayleyTypeOne_one_sr_shift hn, dist_cayleyTypeOne_sr_sr_shift hn]

/-- Explicit involutive bijection `a^i ↔ ba^{s+i}` proving distance balance between `1` and `sr s`
in `mulCayley (typeOneGenSet n r)`. -/
theorem cayleyTypeOne_claim2_case4 {n r : ℕ} (hn : 1 ≤ n) (s : ZMod n) :
    (mulCayley (typeOneGenSet n r)).AreDistanceBalanced 1 (DihedralGroup.sr s) := by
  let swap : DihedralGroup n → DihedralGroup n
    | DihedralGroup.r i => DihedralGroup.sr (s + i)
    | DihedralGroup.sr j => DihedralGroup.r (j - s)
  have hinv (w : DihedralGroup n) : swap (swap w) = w := by
    cases w with | r i => simp [swap, add_sub_cancel_left] | sr j => simp [swap, add_sub_cancel]
  refine ⟨{
    toFun := fun ⟨w, hw⟩ ↦ ⟨swap w, ?_⟩
    invFun := fun ⟨w, hw⟩ ↦ ⟨swap w, ?_⟩
    left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (hinv w)
    right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (hinv w) }⟩
  · cases w with
    | r i => exact (cayleyTypeOne_claimA hn s i).mp hw
    | sr j => exact (cayleyTypeOne_claimB hn s (j - s)).mpr (by simpa [add_sub_cancel] using hw)
  · cases w with
    | r i => exact (cayleyTypeOne_claimB hn s i).mp hw
    | sr j => exact (cayleyTypeOne_claimA hn s (j - s)).mpr (by simpa [add_sub_cancel] using hw)

/-- The identity `1` and any reflection `DihedralGroup.sr s` are distance-balanced in
`mulCayley (typeOneGenSet n r)` for all `1 ≤ n` and `s : ZMod n`. -/
theorem cayleyTypeOne_claim2 {n r : ℕ} (hn : 1 ≤ n) (s : ZMod n) :
    (mulCayley (typeOneGenSet n r)).AreDistanceBalanced 1 (DihedralGroup.sr s) := by
  by_cases h1 : s = (r : ZMod n)
  · subst h1; exact cayleyTypeOne_claim2_case1 hn
  · rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · exact absurd (Subsingleton.elim s (r : ZMod 1)) h1
    · by_cases h2 : s = (r : ZMod n) - 1
      · rw [h2]; exact cayleyTypeOne_claim2_case2 hn2
      · by_cases h3 : s = (r : ZMod n) + 1
        · rw [h3]; exact cayleyTypeOne_claim2_case3 hn2
        · exact cayleyTypeOne_claim2_case4 hn s

end Claim2

end Papers.arxiv_2412_18893
