module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenjiro Takazawa, "Pure Nash Equilibria in
   Weighted Congestion Games with Complementarities and Beyond", arXiv:2401.03861 (v1),
   https://arxiv.org/abs/2401.03861. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03861.ComplementarityGame

import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith

/-!
# Preorders Induced by Aggregation Functions and Local Exchange Moves

This module formalizes Definition 3.6 and Lemma 3.7 from Section 3.2 of
Kenjiro Takazawa, *Pure Nash Equilibria in Weighted Congestion Games with Complementarities and
Beyond* (`arXiv:2401.03861v1`), under standard Lean axioms:

- **Definition 3.6 (`main.tex:878-891`)**: Total preorder `aggLe` (`≼_g`), indifference `aggEquiv`
  (`∼_g`), strict preorder `aggLt` (`≺_g`), and coordinatewise monotonicity (`g_le_of_aggLe`,
  `evalSymmetric_le_of_equiv_aggLe`).
- **Lemma 3.7 (`\label{LEMlocal}`, `main.tex:896-985`)**: `IsImprovingMove`,
  `IsImprovingLocalMove`, the bottleneck-tie counterexample
  (`exists_not_isPureNashEquilibrium_and_not_exists_isImprovingLocalMove`), unconditional Brualdi
  local exchange (`exists_local_exchange_aggLt_of_not_isPureNashEquilibrium`), and strict-context
  simultaneous exchange (`IsStrictlyMonotoneWrtPreorder`,
  `isStrictlyMonotoneWrtPreorder_lpAggregation`,
  `exists_isImprovingLocalMove_of_not_isPureNashEquilibrium`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2401.03861v1`):

- `Definition 3.6` (`main.tex:873-891`): `aggLe`, `aggEquiv`, `aggLt`, `aggLe_refl`, `aggLe_trans`,
  `aggLe_total`, `g_le_of_aggLe`, `evalSymmetric_le_of_equiv_aggLe`.
- `\label{LEMlocal}` (`main.tex:896-985`, `\eqref{EQelef}`, `\eqref{EQ2}`):
  `SetFunctionalComplementarityGame.IsImprovingMove`,
  `SetFunctionalComplementarityGame.IsImprovingLocalMove`,
  `exists_not_isPureNashEquilibrium_and_not_exists_isImprovingLocalMove`,
  `SetFunctionalComplementarityGame.exists_local_exchange_aggLt_of_not_isPureNashEquilibrium`,
  `IsStrictlyMonotoneWrtPreorder`, `isStrictlyMonotoneWrtPreorder_lpAggregation`,
  `SetFunctionalComplementarityGame.exists_isImprovingLocalMove_of_not_isPureNashEquilibrium`.

## Formalization Notes

In Lemma 3.7 (`\label{LEMlocal}`, `arXiv:2401.03861v1`, `main.tex:904-985`), equation `(6)`
(`\eqref{EQelef}`, `main.tex:963-968`) infers `c_{e*}(N_{e*}(S)) ≼_g c_{f*}(N_{f*}(S'))` from a
single-context inequality `g((c_e(N_e(S)))_{e ∈ S_i \ {e*}}, c_{e*}(N_{e*}(S))) ≤
g((c_e(N_e(S)))_{e ∈ S_i \ {e*}}, c_{f*}(N_{f*}(S')))`. Under weakly monotone aggregations with
ties (such as `bottleneckAggregation 2`), a high-cost resource retained in `S_i \ {e*}` can mask
`c_{f*}(N_{f*}(S')) ≺_g c_{e*}(N_{e*}(S))`, so no strictly cost-decreasing move with
`|S_i' \ S_i| = 1` need exist
(`exists_not_isPureNashEquilibrium_and_not_exists_isImprovingLocalMove`). Theorem 3.3 remains
valid without extra assumptions via Brualdi's bijective basis exchange, which unconditionally
produces a feasible single-element exchange satisfying `\eqref{EQ2}`
(`SetFunctionalComplementarityGame.exists_local_exchange_aggLt_of_not_isPureNashEquilibrium`),
while Takazawa's simultaneous-exchange proof yields a strictly cost-decreasing local move whenever
`IsStrictlyMonotoneWrtPreorder G.agg` holds
(`SetFunctionalComplementarityGame.exists_isImprovingLocalMove_of_not_isPureNashEquilibrium`).
-/

public section

namespace Papers.arxiv_2401_03861

open scoped NNReal

/-! ### Section 3.2: Total Preorder `≼_g` Induced by an Aggregation Function -/

/-- Total preorder `x ≼_g y` on `ℝ≥0` induced by an aggregation function `g`:
`g(appendLast v' x) ≤ g(appendLast v' y)` for all `(r - 1)`-tuples `v'`. -/
def aggLe {r : ℕ} (g : (Fin r → ℝ≥0) → ℝ) (x y : ℝ≥0) : Prop :=
  ∀ v' : Fin (r - 1) → ℝ≥0, g (appendLast v' x) ≤ g (appendLast v' y)

/-- Definitional equality for `aggLe`. -/
theorem aggLe_def {r : ℕ} (g : (Fin r → ℝ≥0) → ℝ) (x y : ℝ≥0) :
    aggLe g x y = ∀ v' : Fin (r - 1) → ℝ≥0, g (appendLast v' x) ≤ g (appendLast v' y) := by rfl

@[simp, grind =]
theorem aggLe_iff {r : ℕ} {g : (Fin r → ℝ≥0) → ℝ} {x y : ℝ≥0} :
    aggLe g x y ↔ ∀ v' : Fin (r - 1) → ℝ≥0, g (appendLast v' x) ≤ g (appendLast v' y) := by rfl

/-- Indifference relation `x ∼_g y` (`aggLe g x y ∧ aggLe g y x`) induced by `g`. -/
def aggEquiv {r : ℕ} (g : (Fin r → ℝ≥0) → ℝ) (x y : ℝ≥0) : Prop :=
  aggLe g x y ∧ aggLe g y x

/-- Definitional equality for `aggEquiv`. -/
theorem aggEquiv_def {r : ℕ} (g : (Fin r → ℝ≥0) → ℝ) (x y : ℝ≥0) :
    aggEquiv g x y = (aggLe g x y ∧ aggLe g y x) := by rfl

@[simp, grind =]
theorem aggEquiv_iff {r : ℕ} {g : (Fin r → ℝ≥0) → ℝ} {x y : ℝ≥0} :
    aggEquiv g x y ↔ aggLe g x y ∧ aggLe g y x := by rfl

/-- Strict preorder relation `x ≺_g y` (`aggLe g x y ∧ ¬ aggLe g y x`) induced by `g`. -/
def aggLt {r : ℕ} (g : (Fin r → ℝ≥0) → ℝ) (x y : ℝ≥0) : Prop :=
  aggLe g x y ∧ ¬ aggLe g y x

/-- Definitional equality for `aggLt`. -/
theorem aggLt_def {r : ℕ} (g : (Fin r → ℝ≥0) → ℝ) (x y : ℝ≥0) :
    aggLt g x y = (aggLe g x y ∧ ¬ aggLe g y x) := by rfl

@[simp, grind =]
theorem aggLt_iff {r : ℕ} {g : (Fin r → ℝ≥0) → ℝ} {x y : ℝ≥0} :
    aggLt g x y ↔ aggLe g x y ∧ ¬ aggLe g y x := by rfl

/-- Reflexivity of `aggLe g`. -/
theorem aggLe_refl {r : ℕ} (g : (Fin r → ℝ≥0) → ℝ) (x : ℝ≥0) : aggLe g x x := fun _ ↦ le_rfl

/-- Transitivity of `aggLe g`. -/
theorem aggLe_trans {r : ℕ} {g : (Fin r → ℝ≥0) → ℝ} {x y z : ℝ≥0}
    (hxy : aggLe g x y) (hyz : aggLe g y z) : aggLe g x z :=
  fun v' ↦ (hxy v').trans (hyz v')

/-- Totality of `aggLe g` when `g` is weakly monotone. -/
theorem aggLe_total {r : ℕ} {g : (Fin r → ℝ≥0) → ℝ} (hwm : IsWeaklyMonotone g) (x y : ℝ≥0) :
    aggLe g x y ∨ aggLe g y x := isWeaklyMonotone_iff.mp hwm x y

/-- Reflexivity of `aggEquiv g`. -/
theorem aggEquiv_refl {r : ℕ} (g : (Fin r → ℝ≥0) → ℝ) (x : ℝ≥0) : aggEquiv g x x :=
  ⟨aggLe_refl g x, aggLe_refl g x⟩

/-- Symmetry of `aggEquiv g`. -/
theorem aggEquiv_symm {r : ℕ} {g : (Fin r → ℝ≥0) → ℝ} {x y : ℝ≥0} (h : aggEquiv g x y) :
    aggEquiv g y x := ⟨h.2, h.1⟩

/-- Transitivity of `aggEquiv g`. -/
theorem aggEquiv_trans {r : ℕ} {g : (Fin r → ℝ≥0) → ℝ} {x y z : ℝ≥0}
    (hxy : aggEquiv g x y) (hyz : aggEquiv g y z) : aggEquiv g x z :=
  ⟨aggLe_trans hxy.1 hyz.1, aggLe_trans hyz.2 hxy.2⟩

/-- Under weak monotonicity of `g`, `aggLt g x y` holds iff `¬ aggLe g y x`. -/
theorem aggLt_iff_not_aggLe {r : ℕ} {g : (Fin r → ℝ≥0) → ℝ} (hwm : IsWeaklyMonotone g)
    {x y : ℝ≥0} : aggLt g x y ↔ ¬ aggLe g y x :=
  ⟨fun h ↦ h.2, fun hnot ↦ ⟨(aggLe_total hwm x y).resolve_right hnot, hnot⟩⟩

/-- Under weak monotonicity of `g`, `aggLt g x y` iff `g(v', x) < g(v', y)` for some `v'`. -/
theorem aggLt_iff_exists_lt {r : ℕ} {g : (Fin r → ℝ≥0) → ℝ} (hwm : IsWeaklyMonotone g)
    {x y : ℝ≥0} :
    aggLt g x y ↔ ∃ v' : Fin (r - 1) → ℝ≥0, g (appendLast v' x) < g (appendLast v' y) := by
  rw [aggLt_iff_not_aggLe hwm, aggLe_iff, not_forall]; exact exists_congr fun _ ↦ not_le

/-- Irreflexivity of `aggLt g`. -/
theorem aggLt_irrefl {r : ℕ} (g : (Fin r → ℝ≥0) → ℝ) (x : ℝ≥0) : ¬ aggLt g x x := fun h ↦ h.2 h.1

/-- Transitivity of `aggLt g`. -/
theorem aggLt_trans {r : ℕ} {g : (Fin r → ℝ≥0) → ℝ} {x y z : ℝ≥0}
    (hxy : aggLt g x y) (hyz : aggLt g y z) : aggLt g x z :=
  ⟨aggLe_trans hxy.1 hyz.1, fun hzx ↦ hyz.2 (aggLe_trans hzx hxy.1)⟩

/-- Compatibility of `aggLt` on the left with `aggEquiv` on the right. -/
theorem aggLt_of_aggLt_of_aggEquiv {r : ℕ} {g : (Fin r → ℝ≥0) → ℝ} {x y z : ℝ≥0}
    (hxy : aggLt g x y) (hyz : aggEquiv g y z) : aggLt g x z :=
  ⟨aggLe_trans hxy.1 hyz.1, fun hzx ↦ hxy.2 (aggLe_trans hyz.1 hzx)⟩

/-- Compatibility of `aggEquiv` on the left with `aggLt` on the right. -/
theorem aggLt_of_aggEquiv_of_aggLt {r : ℕ} {g : (Fin r → ℝ≥0) → ℝ} {x y z : ℝ≥0}
    (hxy : aggEquiv g x y) (hyz : aggLt g y z) : aggLt g x z :=
  ⟨aggLe_trans hxy.1 hyz.1, fun hzx ↦ hyz.2 (aggLe_trans hzx hxy.1)⟩

/-- Monotonicity with respect to `g` implies `aggLe g (c x) (c y)` whenever `x ≤ y`. -/
theorem IsMonotoneWrt.aggLe {α : Type*} [Preorder α] {r : ℕ} {g : (Fin r → ℝ≥0) → ℝ}
    {c : α → ℝ≥0} (hc : IsMonotoneWrt g c) {x y : α} (hxy : x ≤ y) : aggLe g (c x) (c y) :=
  isMonotoneWrt_iff.mp hc hxy

private lemma exists_v'_g_update_eq {r : ℕ} (hr : 0 < r) {g : (Fin r → ℝ≥0) → ℝ}
    (hsym : IsSymmetricAggregation g) (w : Fin r → ℝ≥0) (j : Fin r) :
    ∃ v' : Fin (r - 1) → ℝ≥0, ∀ z : ℝ≥0, g (Function.update w j z) = g (appendLast v' z) := by
  let jLast : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
  let σ : Equiv.Perm (Fin r) := Equiv.swap j jLast
  let v' : Fin (r - 1) → ℝ≥0 := fun k ↦ w (σ ⟨k.1, by omega⟩)
  refine ⟨v', fun z ↦ ?_⟩
  rw [← isSymmetricAggregation_iff.mp hsym (Function.update w j z) σ]
  congr 1; ext m
  by_cases hm : m.1 < r - 1
  · have hm_ne : m ≠ jLast := fun h ↦ by
      have hv := congr_arg Fin.val h; dsimp [jLast] at hv; omega
    have hσm_ne : σ m ≠ j := fun hEq ↦
      hm_ne (σ.injective (hEq.trans (Equiv.swap_apply_right j jLast).symm))
    simp [Function.comp_apply, Function.update_of_ne hσm_ne, hm, v']
  · have hm_eq : m = jLast := Fin.ext (by dsimp [jLast]; omega)
    subst hm_eq
    simp [Function.comp_apply, σ, Equiv.swap_apply_right,
      appendLast_apply_ge v' z jLast (le_rfl : r - 1 ≤ jLast.1)]

/-- Coordinatewise `aggLe` monotonicity of any symmetric aggregation function `g`. -/
theorem g_le_of_aggLe {r : ℕ} {g : (Fin r → ℝ≥0) → ℝ} (hsym : IsSymmetricAggregation g)
    {u v : Fin r → ℝ≥0} (huv : ∀ j : Fin r, aggLe g (u j) (v j)) : g u ≤ g v := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have huv_eq : u = v := funext fun j ↦ Fin.elim0 j
    rw [huv_eq]
  · let w : ℕ → Fin r → ℝ≥0 := fun k j ↦ if j.1 < k then v j else u j
    have hw_le : ∀ k : ℕ, k ≤ r → g u ≤ g (w k) := by
      intro k; induction k with
      | zero => intro _; rw [show w 0 = u by ext j; simp [w]]
      | succ k ih =>
        intro hk
        have hkr : k < r := Nat.lt_of_succ_le hk
        let jk : Fin r := ⟨k, hkr⟩
        obtain ⟨v', hv'⟩ := exists_v'_g_update_eq hr hsym (w k) jk
        have hupd_u : Function.update (w k) jk (u jk) = w k := by
          ext j; by_cases hj : j = jk <;> simp [hj, w, jk]
        have hupd_v : Function.update (w k) jk (v jk) = w (k + 1) := by
          ext j; by_cases hj : j = jk
          · subst hj; simp [w, jk]
          · have hj_ne : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
            simp [hj, w, show j.1 < k ↔ j.1 < k + 1 by omega]
        exact (ih (Nat.le_of_lt hkr)).trans
          (by rw [← hupd_u, ← hupd_v, hv' (u jk), hv' (v jk)]; exact huv jk v')
    simpa [show w r = v by ext j; simp [w, j.2]] using hw_le r le_rfl

/-- Evaluating a symmetric aggregation `g` along `σ : B₁ ≃ B₂` preserves `≤` under pointwise
`aggLe`. -/
theorem evalSymmetric_le_of_equiv_aggLe {E₁ E₂ : Type*} {r : ℕ} {g : (Fin r → ℝ≥0) → ℝ}
    (hsym : IsSymmetricAggregation g) {B₁ : Set E₁} {B₂ : Set E₂} [Finite B₁] [Finite B₂]
    {f₁ : E₁ → ℝ≥0} {f₂ : E₂ → ℝ≥0} (σ : B₁ ≃ B₂)
    (h : ∀ x : B₁, aggLe g (f₁ x) (f₂ (σ x))) :
    evalSymmetric r g B₁ f₁ ≤ evalSymmetric r g B₂ f₂ := by
  classical
  have hcard_eq : B₁.ncard = B₂.ncard := by
    rw [← Nat.card_coe_set_eq B₁, ← Nat.card_coe_set_eq B₂, Nat.card_congr σ]
  by_cases hcard : B₁.ncard = r
  · let τ₁ : Fin r ≃ B₁ := (Finite.equivFinOfCardEq ((Nat.card_coe_set_eq B₁).trans hcard)).symm
    rw [evalSymmetric_eq_of_equiv hsym f₁ τ₁, evalSymmetric_eq_of_equiv hsym f₂ (τ₁.trans σ)]
    exact g_le_of_aggLe hsym fun j ↦ h (τ₁ j)
  · rw [evalSymmetric_def, evalSymmetric_def]
    simp [hcard, show B₂.ncard ≠ r from fun h₂ ↦ hcard (hcard_eq.trans h₂)]

/-! ### Improving Moves, Bottleneck-Tie Counterexample, and Local-Exchange Formulations -/

/-- Strategy `B` is an *improving move* for player `i` in `S` if `B ∈ G.strategies i` and
`G.cost i (Function.update S i B) < G.cost i S`. -/
def SetFunctionalComplementarityGame.IsImprovingMove {N E : Type*} [DecidableEq N]
    (G : SetFunctionalComplementarityGame N E) (S : N → Set E) (i : N) (B : Set E) : Prop :=
  B ∈ G.strategies i ∧ G.cost i (Function.update S i B) < G.cost i S

/-- Definitional equality for `SetFunctionalComplementarityGame.IsImprovingMove`. -/
theorem SetFunctionalComplementarityGame.isImprovingMove_def {N E : Type*} [DecidableEq N]
    (G : SetFunctionalComplementarityGame N E) (S : N → Set E) (i : N) (B : Set E) :
    G.IsImprovingMove S i B =
      (B ∈ G.strategies i ∧ G.cost i (Function.update S i B) < G.cost i S) := by rfl

@[simp, grind =]
theorem SetFunctionalComplementarityGame.isImprovingMove_iff {N E : Type*} [DecidableEq N]
    {G : SetFunctionalComplementarityGame N E} {S : N → Set E} {i : N} {B : Set E} :
    G.IsImprovingMove S i B ↔
      B ∈ G.strategies i ∧ G.cost i (Function.update S i B) < G.cost i S := by rfl

/-- Strategy `B` is an *improving local move* for `i` in `S` if it is an improving move with
`(B \ S i).ncard = 1`. -/
def SetFunctionalComplementarityGame.IsImprovingLocalMove {N E : Type*} [DecidableEq N]
    (G : SetFunctionalComplementarityGame N E) (S : N → Set E) (i : N) (B : Set E) : Prop :=
  G.IsImprovingMove S i B ∧ (B \ S i).ncard = 1

/-- Definitional equality for `SetFunctionalComplementarityGame.IsImprovingLocalMove`. -/
theorem SetFunctionalComplementarityGame.isImprovingLocalMove_def {N E : Type*} [DecidableEq N]
    (G : SetFunctionalComplementarityGame N E) (S : N → Set E) (i : N) (B : Set E) :
    G.IsImprovingLocalMove S i B = (G.IsImprovingMove S i B ∧ (B \ S i).ncard = 1) := by rfl

@[simp, grind =]
theorem SetFunctionalComplementarityGame.isImprovingLocalMove_iff {N E : Type*} [DecidableEq N]
    {G : SetFunctionalComplementarityGame N E} {S : N → Set E} {i : N} {B : Set E} :
    G.IsImprovingLocalMove S i B ↔ G.IsImprovingMove S i B ∧ (B \ S i).ncard = 1 := by rfl

private noncomputable def extendSdiffEquiv {E : Type*} {A B : Set E}
    (φ : ↑(A \ B) ≃ ↑(B \ A)) : A ≃ B := by
  classical
  refine
    { toFun := fun z ↦ if hz : (z : E) ∈ B then ⟨z.1, hz⟩
        else ⟨(φ ⟨z.1, ⟨z.2, hz⟩⟩).1, (φ ⟨z.1, ⟨z.2, hz⟩⟩).2.1⟩
      invFun := fun w ↦ if hw : (w : E) ∈ A then ⟨w.1, hw⟩
        else ⟨(φ.symm ⟨w.1, ⟨w.2, hw⟩⟩).1, (φ.symm ⟨w.1, ⟨w.2, hw⟩⟩).2.1⟩
      left_inv := fun z ↦ by
        by_cases hz : (z : E) ∈ B
        · simp [hz, z.2]
        · simp [hz, (φ ⟨z.1, ⟨z.2, hz⟩⟩).2.2]
      right_inv := fun w ↦ by
        by_cases hw : (w : E) ∈ A
        · simp [hw, w.2]
        · simp [hw, (φ.symm ⟨w.1, ⟨w.2, hw⟩⟩).2.2] }

/-- Genuine-carrier counterexample to unguarded strictly-cost-decreasing local exchange under
tie-permitting weakly monotone aggregations: a 2-player, 4-resource, rank-2 uniform matroid game
with bottleneck aggregation and strictly positive monotone costs admits a feasible non-equilibrium
profile with no cost-improving local move. -/
theorem exists_not_isPureNashEquilibrium_and_not_exists_isImprovingLocalMove :
    ∃ (G : SetFunctionalComplementarityGame (Fin 2) (Fin 4)) (S : Fin 2 → Set (Fin 4)),
      GameTheory.IsMatroidStrategyFamily G.strategies ∧
      IsWeaklyMonotone G.agg ∧
      (∀ e, IsMonotoneWrt G.agg (G.resourceCost e)) ∧
      (∀ e, Monotone (G.resourceCost e)) ∧
      (∀ i, S i ∈ G.strategies i) ∧
      ¬ G.IsPureNashEquilibrium S ∧
      ¬ ∃ i B, G.IsImprovingLocalMove S i B := by
  let c : Fin 4 → Set (Fin 2) → ℝ≥0 :=
    fun e X ↦ if e.1 < 2 then 10 * (X.ncard : ℝ≥0) + 10 else (X.ncard : ℝ≥0) + 1
  have hc_mono : ∀ e : Fin 4, Monotone (c e) := fun e X Y hXY ↦ by
    have hcard : (X.ncard : ℝ≥0) ≤ (Y.ncard : ℝ≥0) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard hXY (Set.toFinite Y))
    dsimp [c]; split_ifs
    · exact add_le_add_left (mul_le_mul_of_nonneg_left hcard (by norm_num)) 10
    · exact add_le_add_left hcard 1
  have hpair01 : ({0, 1} : Set (Fin 4)).ncard = 2 := Set.ncard_pair (by decide)
  have hpair23 : ({2, 3} : Set (Fin 4)).ncard = 2 := Set.ncard_pair (by decide)
  let G : SetFunctionalComplementarityGame (Fin 2) (Fin 4) :=
    { rank := 2, rank_pos := by decide, strategies := fun _ ↦ {B | B.ncard = 2},
      strategies_nonempty := fun _ ↦ ⟨{0, 1}, hpair01⟩, strategies_card := fun _ _ hB ↦ hB,
      resourceCost := c, agg := bottleneckAggregation 2,
      agg_symm := isSymmetricAggregation_bottleneckAggregation }
  let S : Fin 2 → Set (Fin 4) := fun _ ↦ {0, 1}
  have hmat : GameTheory.IsMatroidStrategyFamily G.strategies := by
    rw [isMatroidStrategyFamily_iff_exchange]
    refine fun i ↦ ⟨G.strategies_nonempty i, fun B₁ B₂ hB₁ hB₂ e he ↦ ?_⟩
    have hnot_sub : ¬ B₂ ⊆ B₁ := fun hsub ↦ he.2
      ((Set.eq_of_subset_of_ncard_le hsub (by dsimp [G] at hB₁ hB₂; omega)
        (Set.toFinite B₁)) ▸ he.1)
    obtain ⟨f, hfB₂, hfB₁⟩ := Set.not_subset.mp hnot_sub
    refine ⟨f, ⟨hfB₂, hfB₁⟩, ?_⟩
    dsimp [G] at hB₁ ⊢
    have hnot : f ∉ B₁ \ {e} := fun h ↦ hfB₁ h.1
    rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _),
      Set.ncard_sdiff_singleton_of_mem he.1, hB₁]
  have hcard_univ : (Set.univ : Set (Fin 2)).ncard = 2 := by rw [Set.ncard_univ, Nat.card_fin]
  have hce_S : ∀ e : Fin 4, e ∈ ({0, 1} : Set (Fin 4)) →
      (c e (GameTheory.playersUsing S e) : ℝ) = 30 := fun e he ↦ by
    have hp : GameTheory.playersUsing S e = Set.univ := by ext j; simp [S, he]
    have hlt2 : e.1 < 2 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl <;> decide
    rw [hp]; simp only [c, hlt2, ↓reduceIte, hcard_univ]; norm_num
  have hcost_S : ∀ i : Fin 2, G.cost i S = 30 := fun i ↦ by
    rw [SetFunctionalComplementarityGame.cost_def]; dsimp [G, S]
    rw [evalSymmetric_bottleneckAggregation (Set.toFinite _) hpair01]
    have himg : ((fun e ↦ (c e (GameTheory.playersUsing S e) : ℝ)) '' ({0, 1} : Set (Fin 4))) =
        {30} := by
      ext z; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨e, he, hz⟩ ↦ hz.symm.trans (hce_S e he),
        fun hz ↦ ⟨0, by simp, (hce_S 0 (by simp)).trans hz.symm⟩⟩
    rw [himg, csSup_singleton]
  have hnot_pne : ¬ G.IsPureNashEquilibrium S := by
    rw [SetFunctionalComplementarityGame.isPureNashEquilibrium_iff]
    rintro ⟨-, hopt⟩
    have hle := hopt 0 ({2, 3} : Set (Fin 4)) hpair23
    rw [hcost_S 0, SetFunctionalComplementarityGame.cost_def, Function.update_self] at hle
    dsimp [G] at hle
    rw [evalSymmetric_bottleneckAggregation (Set.toFinite _) hpair23] at hle
    have hce' : ∀ e : Fin 4, e ∈ ({2, 3} : Set (Fin 4)) →
        (c e (GameTheory.playersUsing (Function.update S 0 {2, 3}) e) : ℝ) = 2 := fun e he ↦ by
      have he23 : e = 2 ∨ e = 3 := by simpa using he
      have hnot01 : e ∉ ({0, 1} : Set (Fin 4)) := by rcases he23 with rfl | rfl <;> decide
      have hnlt2 : ¬ e.1 < 2 := by rcases he23 with rfl | rfl <;> decide
      have hp : GameTheory.playersUsing (Function.update S 0 {2, 3}) e = {0} := by
        rw [GameTheory.playersUsing_update_of_mem he]
        ext j; simp [S, hnot01]
      rw [hp]; simp only [c, hnlt2, ↓reduceIte, Set.ncard_singleton]; norm_num
    have himg : ((fun e ↦ (c e (GameTheory.playersUsing (Function.update S 0 {2, 3}) e) : ℝ)) ''
        ({2, 3} : Set (Fin 4))) = {2} := by
      ext z; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨e, he, hz⟩ ↦ hz.symm.trans (hce' e he),
        fun hz ↦ ⟨2, by simp, (hce' 2 (by simp)).trans hz.symm⟩⟩
    rw [himg, csSup_singleton] at hle; linarith
  have hno_local : ¬ ∃ i B, G.IsImprovingLocalMove S i B := by
    rintro ⟨i, B, hloc⟩
    rw [SetFunctionalComplementarityGame.isImprovingLocalMove_iff,
      SetFunctionalComplementarityGame.isImprovingMove_iff] at hloc
    obtain ⟨⟨hB, hlt⟩, hsdiff⟩ := hloc
    dsimp [G] at hB
    have hinter_ne : (B ∩ {0, 1}).Nonempty := by
      have hdisj : Disjoint (B \ {0, 1}) (B ∩ {0, 1}) :=
        Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 hx₂.2
      have hunion : (B \ {0, 1} ∪ B ∩ {0, 1}).ncard =
          (B \ {0, 1}).ncard + (B ∩ {0, 1}).ncard :=
        Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
      rw [Set.sdiff_union_inter] at hunion
      dsimp [S] at hsdiff
      exact Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨e₀, he₀B, he₀01⟩ := hinter_ne
    have hlt2 : e₀.1 < 2 := by
      have he01 : e₀ = 0 ∨ e₀ = 1 := by simpa using he₀01
      rcases he01 with rfl | rfl <;> decide
    have hp : GameTheory.playersUsing (Function.update S i B) e₀ = Set.univ := by
      ext j; by_cases hji : j = i
      · subst hji; simp [he₀B]
      · simp [hji, S, he₀01]
    have hce₀ : (c e₀ (GameTheory.playersUsing (Function.update S i B) e₀) : ℝ) = 30 := by
      rw [hp]; simp only [c, hlt2, ↓reduceIte, hcard_univ]; norm_num
    rw [hcost_S i, SetFunctionalComplementarityGame.cost_def, Function.update_self] at hlt
    dsimp [G] at hlt
    rw [evalSymmetric_bottleneckAggregation (Set.toFinite _) hB] at hlt
    have hge30 : (30 : ℝ) ≤ sSup ((fun e : Fin 4 ↦
        (c e (GameTheory.playersUsing (Function.update S i B) e) : ℝ)) '' B) := by
      rw [← hce₀]
      exact le_csSup (Set.toFinite _).bddAbove (Set.mem_image_of_mem _ he₀B)
    linarith
  exact ⟨G, S, hmat, isWeaklyMonotone_bottleneckAggregation,
    fun e ↦ isMonotoneWrt_of_monotone monotone_bottleneckAggregation (hc_mono e),
    hc_mono, fun _ ↦ hpair01, hnot_pne, hno_local⟩

/-- Unconditional Brualdi local exchange: in any matroid game `G` on a finite resource set with
weakly monotone aggregation, every feasible non-equilibrium profile `S` admits a feasible
single-element exchange `insert fStar (S i \ {eStar})` strictly lowering the exchanged resource cost
in `aggLt` while keeping player `i`'s aggregated cost nonincreasing. -/
theorem SetFunctionalComplementarityGame.exists_local_exchange_aggLt_of_not_isPureNashEquilibrium
    {N E : Type*} [Finite E] [DecidableEq N]
    (G : SetFunctionalComplementarityGame N E)
    (hmat : GameTheory.IsMatroidStrategyFamily G.strategies)
    (hwm : IsWeaklyMonotone G.agg)
    {S : N → Set E} (hfeas : ∀ i, S i ∈ G.strategies i)
    (hnot : ¬ G.IsPureNashEquilibrium S) :
    ∃ (i : N) (eStar fStar : E),
      eStar ∈ S i ∧ fStar ∉ S i ∧
      insert fStar (S i \ {eStar}) ∈ G.strategies i ∧
      aggLt G.agg
        (G.resourceCost fStar
          (GameTheory.playersUsing (Function.update S i (insert fStar (S i \ {eStar}))) fStar))
        (G.resourceCost eStar (GameTheory.playersUsing S eStar)) ∧
      G.cost i (Function.update S i (insert fStar (S i \ {eStar}))) ≤ G.cost i S := by
  rw [SetFunctionalComplementarityGame.isPureNashEquilibrium_iff] at hnot
  push Not at hnot
  obtain ⟨i, B, hB, hlt⟩ := hnot hfeas
  obtain ⟨M, hM⟩ := GameTheory.isMatroidStrategyFamily_iff.mp hmat
  have hSi_base : (M i).IsBase (S i) := by have h := hfeas i; rwa [hM i] at h
  have hB_base : (M i).IsBase B := by rwa [hM i] at hB
  obtain ⟨φ, hφ⟩ := hSi_base.exists_exchange_equiv hB_base (Set.toFinite _)
  have hex_x : ∃ x : ↑(S i \ B), aggLt G.agg
      (G.resourceCost (φ x : E) (GameTheory.playersUsing
        (Function.update S i (insert (φ x : E) (S i \ {(x : E)}))) (φ x : E)))
      (G.resourceCost (x : E) (GameTheory.playersUsing S (x : E))) := by
    by_contra! hno
    let ψ : ↑(S i) ≃ ↑B := extendSdiffEquiv φ
    have hpw : ∀ z : ↑(S i), aggLe G.agg
        (G.resourceCost (z : E) (GameTheory.playersUsing S (z : E)))
        (G.resourceCost (ψ z : E)
          (GameTheory.playersUsing (Function.update S i B) (ψ z : E))) := by
      intro z; dsimp [ψ, extendSdiffEquiv]; split_ifs with hzB
      · rw [GameTheory.playersUsing_update_ne ⟨fun _ ↦ z.2, fun _ ↦ hzB⟩]
        exact aggLe_refl G.agg _
      · let x : ↑(S i \ B) := ⟨z.1, ⟨z.2, hzB⟩⟩
        have hle : aggLe G.agg (G.resourceCost (x : E) (GameTheory.playersUsing S (x : E)))
            (G.resourceCost (φ x : E) (GameTheory.playersUsing
              (Function.update S i (insert (φ x : E) (S i \ {(x : E)}))) (φ x : E))) :=
          by_contra fun hnle ↦ hno x ((aggLt_iff_not_aggLe hwm).mpr hnle)
        have hpu : GameTheory.playersUsing
              (Function.update S i (insert (φ x : E) (S i \ {(x : E)}))) (φ x : E) =
            GameTheory.playersUsing (Function.update S i B) (φ x : E) := by
          rw [GameTheory.playersUsing_update_of_mem (Set.mem_insert _ _),
            GameTheory.playersUsing_update_of_mem (φ x).2.1]
        rw [hpu] at hle
        exact hle
    have hle_cost : G.cost i S ≤ G.cost i (Function.update S i B) := by
      rw [SetFunctionalComplementarityGame.cost_def, SetFunctionalComplementarityGame.cost_def,
        Function.update_self]
      exact evalSymmetric_le_of_equiv_aggLe G.agg_symm ψ hpw
    exact not_le_of_gt hlt hle_cost
  obtain ⟨x, hx_lt⟩ := hex_x
  let eStar : E := x.1
  let fStar : E := (φ x).1
  let T : Set E := insert fStar (S i \ {eStar})
  have heStar : eStar ∈ S i := x.2.1
  have hfStar : fStar ∉ S i := (φ x).2.2
  refine ⟨i, eStar, fStar, heStar, hfStar, by rw [hM i]; exact hφ x, hx_lt, ?_⟩
  rw [SetFunctionalComplementarityGame.cost_def, SetFunctionalComplementarityGame.cost_def,
    Function.update_self]
  have hcard_Si : (S i).ncard = G.rank := G.strategies_card i (S i) (hfeas i)
  let σ' := equivSdiffSingleton (Set.toFinite (S i)) hcard_Si heStar
  rw [evalSymmetric_insert_sdiff_singleton G.rank_pos G.agg_symm (Set.toFinite _) hcard_Si heStar
      (fun h ↦ hfStar h.1) _ σ',
    evalSymmetric_eq_appendLast G.rank_pos G.agg_symm (Set.toFinite _) hcard_Si heStar _ σ']
  have hsame : (fun j ↦ G.resourceCost (σ' j : E)
      (GameTheory.playersUsing (Function.update S i T) (σ' j : E))) =
      fun j ↦ G.resourceCost (σ' j : E) (GameTheory.playersUsing S (σ' j : E)) := by
    ext j; rw [GameTheory.playersUsing_update_ne
      ⟨fun _ ↦ (σ' j).2.1, fun _ ↦ Set.mem_insert_of_mem _ (σ' j).2⟩]
  rw [hsame]; exact hx_lt.1 _

/-- Strict context monotonicity of `g` with respect to `aggLt g`. -/
def IsStrictlyMonotoneWrtPreorder {r : ℕ} (g : (Fin r → ℝ≥0) → ℝ) : Prop :=
  ∀ ⦃x y : ℝ≥0⦄, aggLt g x y →
    ∀ v' : Fin (r - 1) → ℝ≥0, g (appendLast v' x) < g (appendLast v' y)

/-- Definitional equality for `IsStrictlyMonotoneWrtPreorder`. -/
theorem isStrictlyMonotoneWrtPreorder_def {r : ℕ} (g : (Fin r → ℝ≥0) → ℝ) :
    IsStrictlyMonotoneWrtPreorder g = ∀ ⦃x y : ℝ≥0⦄, aggLt g x y →
      ∀ v' : Fin (r - 1) → ℝ≥0, g (appendLast v' x) < g (appendLast v' y) := by rfl

@[simp, grind =]
theorem isStrictlyMonotoneWrtPreorder_iff {r : ℕ} {g : (Fin r → ℝ≥0) → ℝ} :
    IsStrictlyMonotoneWrtPreorder g ↔ ∀ ⦃x y : ℝ≥0⦄, aggLt g x y →
      ∀ v' : Fin (r - 1) → ℝ≥0, g (appendLast v' x) < g (appendLast v' y) := by rfl

/-- For `0 < r` and `0 < p`, `lpAggregation r p` satisfies `IsStrictlyMonotoneWrtPreorder`. -/
theorem isStrictlyMonotoneWrtPreorder_lpAggregation {r : ℕ} {p : ℝ} (hr : 0 < r) (hp : 0 < p) :
    IsStrictlyMonotoneWrtPreorder (lpAggregation r p) := by
  rw [isStrictlyMonotoneWrtPreorder_iff]
  intro x y hlt v'
  have hxy : x < y := lt_of_not_ge fun hyx ↦
    hlt.2 fun w' ↦ monotone_lpAggregation hp (appendLast_mono (le_refl w') hyx)
  rw [lpAggregation_def, lpAggregation_def]
  let jLast : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
  refine Real.rpow_lt_rpow
    (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) p)
    (Finset.sum_lt_sum (fun j _ ↦ Real.rpow_le_rpow (NNReal.coe_nonneg _)
      (NNReal.coe_le_coe.mpr (appendLast_mono (le_refl v') hxy.le j)) hp.le)
      ⟨jLast, Finset.mem_univ jLast, ?_⟩)
    (one_div_pos.mpr hp)
  rw [appendLast_apply_ge v' x jLast (le_rfl : r - 1 ≤ jLast.1),
    appendLast_apply_ge v' y jLast (le_rfl : r - 1 ≤ jLast.1)]
  exact Real.rpow_lt_rpow (NNReal.coe_nonneg x) (NNReal.coe_lt_coe.mpr hxy) hp

/-- Simultaneous-exchange improving local move: under `IsWeaklyMonotone G.agg` and
`IsStrictlyMonotoneWrtPreorder G.agg`, every feasible non-equilibrium profile in a matroid game on
a finite resource set admits a strictly cost-improving local move. -/
theorem SetFunctionalComplementarityGame.exists_isImprovingLocalMove_of_not_isPureNashEquilibrium
    {N E : Type*} [Finite E] [DecidableEq N]
    (G : SetFunctionalComplementarityGame N E)
    (hmat : GameTheory.IsMatroidStrategyFamily G.strategies)
    (hwm : IsWeaklyMonotone G.agg)
    (hstrict : IsStrictlyMonotoneWrtPreorder G.agg)
    {S : N → Set E} (hfeas : ∀ i, S i ∈ G.strategies i)
    (hnot : ¬ G.IsPureNashEquilibrium S) :
    ∃ i B, G.IsImprovingLocalMove S i B := by
  classical
  rw [SetFunctionalComplementarityGame.isPureNashEquilibrium_iff] at hnot
  push Not at hnot
  obtain ⟨i, B₀, hB₀, hlt₀⟩ := hnot hfeas
  let imprSet : Finset (Set E) := (Set.toFinite {B : Set E | G.IsImprovingMove S i B}).toFinset
  obtain ⟨B', hB'_mem, hB'_min⟩ := imprSet.exists_min_image (fun B ↦ (B \ S i).ncard)
    ⟨B₀, (Set.Finite.mem_toFinset _).mpr
      (SetFunctionalComplementarityGame.isImprovingMove_iff.mpr ⟨hB₀, hlt₀⟩)⟩
  obtain ⟨hB'_strat, hB'_lt⟩ :=
    SetFunctionalComplementarityGame.isImprovingMove_iff.mp
      ((Set.Finite.mem_toFinset _).mp hB'_mem)
  have hcard_Si : (S i).ncard = G.rank := G.strategies_card i (S i) (hfeas i)
  have hcard_B' : B'.ncard = G.rank := G.strategies_card i B' hB'_strat
  have hpos_sdiff : 1 ≤ (B' \ S i).ncard := by
    by_contra hlt1
    have hsub : B' ⊆ S i := Set.sdiff_eq_empty.mp
      ((Set.ncard_eq_zero (Set.toFinite _)).mp (by omega))
    have hEq : B' = S i := Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
    subst hEq; rw [Function.update_eq_self] at hB'_lt; exact lt_irrefl _ hB'_lt
  refine ⟨i, B', SetFunctionalComplementarityGame.isImprovingLocalMove_iff.mpr
    ⟨SetFunctionalComplementarityGame.isImprovingMove_iff.mpr ⟨hB'_strat, hB'_lt⟩, ?_⟩⟩
  by_contra hne1
  obtain ⟨M, hM⟩ := GameTheory.isMatroidStrategyFamily_iff.mp hmat
  have hsdiff_eq : (S i \ B').ncard = (B' \ S i).ncard := by
    have hSi_b : (M i).IsBase (S i) := by have h := hfeas i; rwa [hM i] at h
    have hB'_b : (M i).IsBase B' := by rwa [hM i] at hB'_strat
    exact hSi_b.ncard_sdiff_eq hB'_b
  obtain ⟨eStar, heStar⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (S i \ B').ncard ≠ 0)
  obtain ⟨fStar, hfStar, hT_strat, hT'_strat⟩ :=
    isMatroidStrategyFamily_simultaneous_exchange hmat (hfeas i) hB'_strat heStar
  let T : Set E := insert fStar (S i \ {eStar})
  let T' : Set E := insert eStar (B' \ {fStar})
  have hT_not_impr : G.cost i S ≤ G.cost i (Function.update S i T) := by
    by_contra! hlt_T
    have hmin_T := hB'_min T ((Set.Finite.mem_toFinset _).mpr
      (SetFunctionalComplementarityGame.isImprovingMove_iff.mpr ⟨hT_strat, hlt_T⟩))
    have hT_sdiff : T \ S i = {fStar} := by
      ext z; simp only [T, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun h ↦ (h2 h.1).elim, fun h ↦ ⟨Or.inl h, h ▸ hfStar.2⟩⟩
    rw [hT_sdiff, Set.ncard_singleton] at hmin_T; omega
  have hT'_not_impr : G.cost i S ≤ G.cost i (Function.update S i T') := by
    by_contra! hlt_T'
    have hmin_T' := hB'_min T' ((Set.Finite.mem_toFinset _).mpr
      (SetFunctionalComplementarityGame.isImprovingMove_iff.mpr ⟨hT'_strat, hlt_T'⟩))
    have hT'_sdiff : T' \ S i = (B' \ S i) \ {fStar} := by
      ext z; simp only [T', Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ (h2 (h ▸ heStar.1)).elim) fun h ↦ ⟨⟨h.1, h2⟩, h.2⟩,
        fun ⟨⟨hzB', hzSi⟩, hzf⟩ ↦ ⟨Or.inr ⟨hzB', hzf⟩, hzSi⟩⟩
    rw [hT'_sdiff, Set.ncard_sdiff_singleton_of_mem hfStar] at hmin_T'; omega
  let S' : N → Set E := Function.update S i B'
  have helez : aggLe G.agg (G.resourceCost eStar (GameTheory.playersUsing S eStar))
      (G.resourceCost fStar (GameTheory.playersUsing S' fStar)) := by
    by_contra hnot_le
    let σ₁ := equivSdiffSingleton (Set.toFinite (S i)) hcard_Si heStar.1
    have hcost_T : G.cost i (Function.update S i T) = G.agg (appendLast
        (fun j ↦ G.resourceCost (σ₁ j : E) (GameTheory.playersUsing S (σ₁ j : E)))
        (G.resourceCost fStar (GameTheory.playersUsing S' fStar))) := by
      rw [SetFunctionalComplementarityGame.cost_def, Function.update_self,
        evalSymmetric_insert_sdiff_singleton G.rank_pos G.agg_symm (Set.toFinite _) hcard_Si
          heStar.1 (fun h ↦ hfStar.2 h.1) _ σ₁]
      congr 1; ext j; by_cases hj : j.1 < G.rank - 1
      · simp only [appendLast_apply_lt _ _ j hj]
        have hm := (σ₁ ⟨j.1, hj⟩).2
        rw [GameTheory.playersUsing_update_ne ⟨fun _ ↦ hm.1, fun _ ↦ Set.mem_insert_of_mem _ hm⟩]
      · simp only [appendLast_apply_ge _ _ j (not_lt.mp hj)]
        rw [GameTheory.playersUsing_update_of_mem (Set.mem_insert _ _),
          GameTheory.playersUsing_update_of_mem hfStar.1]
    have hcost_Si : G.cost i S = G.agg (appendLast
        (fun j ↦ G.resourceCost (σ₁ j : E) (GameTheory.playersUsing S (σ₁ j : E)))
        (G.resourceCost eStar (GameTheory.playersUsing S eStar))) := by
      rw [SetFunctionalComplementarityGame.cost_def,
        evalSymmetric_eq_appendLast G.rank_pos G.agg_symm (Set.toFinite _) hcard_Si heStar.1 _ σ₁]
    have hstrict_ineq := isStrictlyMonotoneWrtPreorder_iff.mp hstrict
      ((aggLt_iff_not_aggLe hwm).mpr hnot_le)
      (fun j ↦ G.resourceCost (σ₁ j : E) (GameTheory.playersUsing S (σ₁ j : E)))
    linarith
  let σ₂ := equivSdiffSingleton (Set.toFinite B') hcard_B' hfStar.1
  have hcost_S' : G.cost i S' = G.agg (appendLast
      (fun j ↦ G.resourceCost (σ₂ j : E) (GameTheory.playersUsing S' (σ₂ j : E)))
      (G.resourceCost fStar (GameTheory.playersUsing S' fStar))) := by
    rw [SetFunctionalComplementarityGame.cost_def,
      show S' i = B' from Function.update_self i B' S,
      evalSymmetric_eq_appendLast G.rank_pos G.agg_symm (Set.toFinite _) hcard_B' hfStar.1 _ σ₂]
  have hcost_T' : G.cost i (Function.update S i T') = G.agg (appendLast
      (fun j ↦ G.resourceCost (σ₂ j : E) (GameTheory.playersUsing S' (σ₂ j : E)))
      (G.resourceCost eStar (GameTheory.playersUsing S eStar))) := by
    rw [SetFunctionalComplementarityGame.cost_def, Function.update_self,
      evalSymmetric_insert_sdiff_singleton G.rank_pos G.agg_symm (Set.toFinite _) hcard_B'
        hfStar.1 (fun h ↦ heStar.2 h.1) _ σ₂]
    congr 1; ext j; by_cases hj : j.1 < G.rank - 1
    · simp only [appendLast_apply_lt _ _ j hj]
      have hm := (σ₂ ⟨j.1, hj⟩).2
      rw [GameTheory.playersUsing_update_of_mem (Set.mem_insert_of_mem _ hm),
        GameTheory.playersUsing_update_of_mem hm.1]
    · simp only [appendLast_apply_ge _ _ j (not_lt.mp hj)]
      rw [GameTheory.playersUsing_update_of_mem (Set.mem_insert _ _),
        Set.insert_eq_of_mem (GameTheory.mem_playersUsing_iff.mpr heStar.1)]
  have hle_v₂ := helez (fun j ↦ G.resourceCost (σ₂ j : E) (GameTheory.playersUsing S' (σ₂ j : E)))
  have hS'_lt_T' : G.cost i S' < G.cost i (Function.update S i T') :=
    hB'_lt.trans_le hT'_not_impr
  linarith

end Papers.arxiv_2401_03861
