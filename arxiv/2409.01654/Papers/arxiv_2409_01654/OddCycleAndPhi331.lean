module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xizhi Liu, Jie Ma, Tianhen Wang, Tianming
   Zhu, "Uniquely colorable hypergraphs", arXiv:2409.01654, https://arxiv.org/abs/2409.01654v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2409_01654.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd-Cycle Unique Colorability and the Upper Bound $\Phi_{3,3,1} \le \frac{1}{18}$

This module formalizes Section 4 of Xizhi Liu, Jie Ma, Tianhen Wang, and Tianming Zhu,
*Uniquely colorable hypergraphs* (`arXiv:2409.01654`), proved in Lean with standard Lean axioms:

1. **Odd-cycle automorphisms and `tightCycle` bridge**: the cyclic-arc characterization
   `(SimpleGraph.cycleGraph (2 * k + 1)).toUniformHypergraph = tightCycle 2 (2 * k + 1)` and
   dihedral automorphisms (`x ↦ x + c` and `x ↦ -x + c`) of odd cycles.
2. **Repaired Lai theorem (`lai_odd_cycle_unique_surj_colorable`)**: for $k \ge 2$, every
   surjectively $C_{2k+1}$-colorable $n$-vertex graph $G$ (automatically having $n \ge 2k + 1$) with
   $\delta(G) > n / (k + 1)$ is uniquely surjectively $C_{2k+1}$-colorable.
3. **12-vertex counterexample and optimality (`lai_odd_cycle_non_strict_counterexample`,
   `lai_odd_cycle_optimal`)**: an explicit $12$-vertex blowup of $C_7 \times C_7$ with
   $\delta(G) = 3 = 12 / (3 + 1)$ refuting non-strict $\delta(G) \ge n / (k + 1)$, together with
   general weighted blowups establishing optimality of the constant $1 / (k + 1)$ for all $k \ge 2$.
4. **Upper bound for $\Phi_{3,3,1}$ (`unique_three_colorable_of_minDegree_gt`,
   `phiIDegree_three_three_one_le`)**: every $3$-partite $3$-graph $H$ on a nonempty finite vertex
   set with $\delta(H) > n^2 / 18$ is uniquely $3$-colorable, yielding $\Phi_{3,3,1} \le 1 / 18$.

## Main declarations

- `cycleGraph_toUniformHypergraph_eq_tightCycle`, `cycleGraph_isAut_add_const`,
  `cycleGraph_isAut_neg_add_const`
- `lai_odd_cycle_unique_surj_colorable`
- `laiCounterexampleGraph`, `laiCounterexampleGraph_minDegree`,
  `lai_odd_cycle_non_strict_counterexample`, `lai_odd_cycle_optimal`
- `unique_three_colorable_of_minDegree_gt`, `phiIDegree_three_three_one_le`

## Source correspondence

- `main.tex` lines `3234–3411`:
  - `\label{THM:Lai-odd-cycle-1}`: `lai_odd_cycle_unique_surj_colorable` (repaired strict
    inequality), `lai_odd_cycle_non_strict_counterexample`, `lai_odd_cycle_optimal`.
  - `\label{THM:Phi-331}` (upper bound): `unique_three_colorable_of_minDegree_gt`,
    `phiIDegree_three_three_one_le`.

## Formalization Notes

- In `main.tex` lines `3243–3250`,
  the minimum-degree condition is written as the non-strict inequality $\delta(G) \ge n / (k + 1)$.
  For $k = 3$ and $n = 12$, the $12$-vertex blowup `laiCounterexampleGraph` of
  `(0,0), (1,1), (2,2), (3,3), (4,4), (5,5), (6,6), (0,2)` in $C_7 \times C_7$ with weights
  `(1, 3, 1, 1, 2, 2, 1, 1)` is surjectively $C_7$-colorable and satisfies
  $\delta(G) = 3 = 12 / (3 + 1)$, yet admits two inequivalent surjective homomorphisms to $C_7$
  (`lai_odd_cycle_non_strict_counterexample`). The theorem holds with the strict bound
  $\delta(G) > n / (k + 1)$ (`lai_odd_cycle_unique_surj_colorable`), and the constant $1 / (k + 1)$
  remains optimal for all $k \ge 2$ (`lai_odd_cycle_optimal`).
- No errata in the upper-bound proof of `\label{THM:Phi-331}` (`main.tex` lines `3278–3408`).
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2409_01654

/-! ### 1. Odd-cycle automorphisms and `tightCycle` correspondence -/

section OddCycleAutomorphisms

private lemma cycleGraph_adj_iff_zmod {k : ℕ} (hk : 1 ≤ k) {u v : Fin (2 * k + 1)} :
    (SimpleGraph.cycleGraph (2 * k + 1)).Adj u v ↔
      ZMod.finEquiv (2 * k + 1) u - ZMod.finEquiv (2 * k + 1) v = 1 ∨
        ZMod.finEquiv (2 * k + 1) u - ZMod.finEquiv (2 * k + 1) v = -1 := by
  let eZ := ZMod.finEquiv (2 * k + 1)
  rw [SimpleGraph.cycleGraph_adj']
  have h1 : ∀ a b : Fin (2 * k + 1), (a - b).val = 1 ↔ eZ a - eZ b = 1 := fun a b ↦ by
    have hval : (a - b).val = (eZ a - eZ b).val := by rw [← map_sub eZ a b]; rfl
    have hone : (1 : ZMod (2 * k + 1)).val = 1 := by
      rw [show (1 : ZMod (2 * k + 1)) = ((1 : ℕ) : ZMod (2 * k + 1)) by norm_num,
        ZMod.val_natCast_of_lt (by omega)]
    rw [hval]
    exact ⟨fun hv ↦ ZMod.val_injective (2 * k + 1) (hv.trans hone.symm), fun h ↦ by rw [h, hone]⟩
  rw [h1 u v, h1 v u]; refine or_congr_right ?_
  rw [← neg_sub (eZ u) (eZ v), neg_eq_iff_eq_neg, eq_comm]

/-- For every $k \ge 1$, the `2`-uniform hypergraph of `SimpleGraph.cycleGraph (2 * k + 1)` agrees
with the `2`-uniform tight cycle `tightCycle 2 (2 * k + 1)`. -/
theorem cycleGraph_toUniformHypergraph_eq_tightCycle {k : ℕ} (hk : 1 ≤ k) :
    (SimpleGraph.cycleGraph (2 * k + 1)).toUniformHypergraph =
      tightCycle 2 (2 * k + 1) (by omega) := by
  ext e; rw [SimpleGraph.mem_toUniformHypergraph_edges, mem_tightCycle_edges_iff]
  let eZ := ZMod.finEquiv (2 * k + 1)
  have hpair_arc : ∀ a : Fin (2 * k + 1),
      cyclicArcFinset (2 * k + 1) 2 a = {a, eZ.symm (eZ a + 1)} := fun a ↦ by
    have hsucc : (eZ.symm (eZ a + 1)).1 = (a.1 + 1) % (2 * k + 1) := by
      have ha : (eZ a).val = a.1 := rfl
      change (eZ (eZ.symm (eZ a + 1))).val = (a.1 + 1) % (2 * k + 1)
      rw [eZ.apply_symm_apply, ← ZMod.natCast_zmod_val (eZ a),
        show (1 : ZMod (2 * k + 1)) = ((1 : ℕ) : ZMod (2 * k + 1)) from Nat.cast_one.symm,
        ← Nat.cast_add, ZMod.val_natCast, ha]
    ext x; simp only [mem_cyclicArcFinset_iff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨j, hj, hxj⟩
      by_cases hj0 : j = 0
      · left; exact Fin.ext (by simpa [hj0, Nat.mod_eq_of_lt a.2] using hxj.symm)
      · right; exact Fin.ext (by rw [hsucc, ← hxj, show j = 1 by omega])
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, by simp [Nat.mod_eq_of_lt x.2]⟩
      · exact ⟨1, by decide, hsucc.symm⟩
  constructor
  · intro he; rcases Finset.card_eq_two.mp he.card_eq with ⟨u, v, huv, rfl⟩
    have hadj : (SimpleGraph.cycleGraph (2 * k + 1)).Adj u v := he.1
      (mem_coe.mpr (mem_insert_self u {v})) (mem_coe.mpr (mem_insert_of_mem (mem_singleton_self v)))
      huv
    rcases (cycleGraph_adj_iff_zmod hk).mp hadj with h | h
    · exact ⟨v, by rw [pair_comm, hpair_arc v, eZ.injective (by
        rw [eZ.apply_symm_apply]; exact sub_eq_iff_eq_add'.mp h : eZ u = eZ (eZ.symm (eZ v + 1)))]⟩
    · exact ⟨u, by rw [hpair_arc u, eZ.injective (by
        rw [eZ.apply_symm_apply]; calc eZ v = eZ u - (eZ u - eZ v) := by ring
          _ = eZ u + 1 := by rw [h]; ring : eZ v = eZ (eZ.symm (eZ u + 1)))]⟩
  · rintro ⟨i, rfl⟩
    rw [hpair_arc i, ← SimpleGraph.mem_toUniformHypergraph_edges,
      SimpleGraph.insert_mem_toUniformHypergraph_edges, cycleGraph_adj_iff_zmod hk]
    right; simp [eZ]

/-- Rotation $x \mapsto x + c$ on `Fin (2 * k + 1)` is an automorphism of the odd cycle
`SimpleGraph.cycleGraph (2 * k + 1)` when $k \ge 1$. -/
theorem cycleGraph_isAut_add_const {k : ℕ} (hk : 1 ≤ k) (c : Fin (2 * k + 1)) :
    IsAut (SimpleGraph.cycleGraph (2 * k + 1)).toUniformHypergraph (fun x ↦ x + c) := by
  refine isAut_iff.mpr ⟨fun y ↦ ⟨y - c, sub_add_cancel y c⟩, ?_⟩
  rw [SimpleGraph.isHom_toUniformHypergraph_iff]; intro a b hab
  rw [cycleGraph_adj_iff_zmod hk] at hab ⊢; simpa [map_add] using hab

/-- Reflection $x \mapsto -x + c$ on `Fin (2 * k + 1)` is an automorphism of the odd cycle
`SimpleGraph.cycleGraph (2 * k + 1)` when $k \ge 1$. -/
theorem cycleGraph_isAut_neg_add_const {k : ℕ} (hk : 1 ≤ k) (c : Fin (2 * k + 1)) :
    IsAut (SimpleGraph.cycleGraph (2 * k + 1)).toUniformHypergraph (fun x ↦ -x + c) := by
  refine isAut_iff.mpr ⟨fun y ↦ ⟨-y + c, by
    dsimp only; rw [neg_add, neg_neg, add_assoc, neg_add_cancel, add_zero]⟩, ?_⟩
  rw [SimpleGraph.isHom_toUniformHypergraph_iff]; intro a b hab
  rw [cycleGraph_adj_iff_zmod hk] at hab ⊢
  have hsub : ZMod.finEquiv (2 * k + 1) (-a + c) - ZMod.finEquiv (2 * k + 1) (-b + c) =
      -(ZMod.finEquiv (2 * k + 1) a - ZMod.finEquiv (2 * k + 1) b) := by
    simp only [map_add, map_neg]; ring
  rw [hsub]; exact hab.elim (fun h ↦ Or.inr (by rw [h])) (fun h ↦ Or.inl (by rw [h, neg_neg]))

end OddCycleAutomorphisms

/-! ### 2. Repaired Lai odd-cycle unique colorability theorem -/

section LaiOddCycleTheorem

private def Near {m : ℕ} (x y : ZMod m) : Prop := x - y = 0 ∨ x - y = 1 ∨ x - y = -1

private lemma near_symm {m : ℕ} {x y : ZMod m} (h : Near x y) : Near y x :=
  h.elim (fun h0 ↦ Or.inl (by rw [← neg_sub x y, h0, neg_zero]))
    (·.elim (fun h1 ↦ Or.inr (Or.inr (by rw [← neg_sub x y, h1])))
      (fun hm1 ↦ Or.inr (Or.inl (by rw [← neg_sub x y, hm1, neg_neg]))))

private def BoxNear {m : ℕ} (p q : ZMod m × ZMod m) : Prop := Near p.1 q.1 ∧ Near p.2 q.2

private lemma zmod_natCast_eq_val_iff {m : ℕ} {a b : ℕ} (ha : a < m) (hb : b < m) :
    (a : ZMod m) = (b : ZMod m) ↔ a = b :=
  ⟨fun h ↦ by
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv, fun h ↦ by rw [h]⟩

private lemma zmod_neg_one_eq_natCast {m : ℕ} [NeZero m] :
    (-1 : ZMod m) = ((m - 1 : ℕ) : ZMod m) := by
  symm; refine add_eq_zero_iff_eq_neg.mp ?_
  rw [show (1 : ZMod m) = ((1 : ℕ) : ZMod m) from Nat.cast_one.symm, ← Nat.cast_add,
    Nat.sub_add_cancel (Nat.one_le_of_lt (NeZero.pos m)), ZMod.natCast_self]

private lemma not_near_natCast_of_bounds {m : ℕ} (hm : 3 ≤ m) {a b : ℕ} (h1 : a + 2 ≤ b)
    (h2 : b ≤ a + (m - 2)) (x₀ : ZMod m) :
    ¬ Near (x₀ + (a : ZMod m)) (x₀ + (b : ZMod m)) := by
  have : NeZero m := ⟨by omega⟩
  intro h; have h' := near_symm h
  have hsub : x₀ + (b : ZMod m) - (x₀ + (a : ZMod m)) = ((b - a : ℕ) : ZMod m) := by
    rw [add_sub_add_left_eq_sub, ← Nat.cast_sub (by omega)]
  have hd_lt : b - a < m := by omega
  rcases h' with h0 | h1' | hm1
  · rw [hsub, ← Nat.cast_zero, zmod_natCast_eq_val_iff hd_lt (by omega)] at h0; omega
  · rw [hsub, ← Nat.cast_one, zmod_natCast_eq_val_iff hd_lt (by omega)] at h1'; omega
  · rw [hsub, zmod_neg_one_eq_natCast, zmod_natCast_eq_val_iff hd_lt (by omega)] at hm1; omega

private lemma near_and_near_add_one {m : ℕ} (hm : 4 ≤ m) {z y : ZMod m}
    (hz1 : Near z y) (hz2 : Near z (y + 1)) : z = y ∨ z = y + 1 := by
  rcases hz1 with h0 | h1 | hm1
  · exact Or.inl (sub_eq_zero.mp h0)
  · exact Or.inr (sub_eq_iff_eq_add'.mp h1)
  · exfalso
    have hdiff : z - (y + 1) = -2 := by rw [← sub_sub, hm1]; ring
    have hc : ∀ (d : ℕ), 1 ≤ d → d < m → (d : ZMod m) ≠ 0 := fun d hd1 hdm h0 ↦ by
      rw [← Nat.cast_zero, zmod_natCast_eq_val_iff hdm (by omega)] at h0; omega
    rcases hz2 with h0' | h1' | hm1'
    · exact hc 2 (by omega) (by omega) (by
        calc ((2 : ℕ) : ZMod m) = -(-2 : ZMod m) := by norm_num
          _ = -(z - (y + 1)) := by rw [hdiff]
          _ = 0 := by rw [h0', neg_zero])
    · exact hc 3 (by omega) (by omega) (by
        calc ((3 : ℕ) : ZMod m) = 1 - (-2 : ZMod m) := by norm_num
          _ = 1 - (z - (y + 1)) := by rw [hdiff]
          _ = 0 := by rw [h1', sub_self])
    · exact hc 1 (by omega) (by omega) (by
        calc ((1 : ℕ) : ZMod m) = -1 - (-2 : ZMod m) := by norm_num
          _ = -1 - (z - (y + 1)) := by rw [hdiff]
          _ = 0 := by rw [hm1', sub_self])

private lemma exists_subset_pair_of_pairwise_near {m : ℕ} (hm : 4 ≤ m) (A : Finset (ZMod m))
    (hne : A.Nonempty) (hnear : ∀ y₁ ∈ A, ∀ y₂ ∈ A, Near y₁ y₂) :
    ∃ y : ZMod m, A ⊆ {y, y + 1} := by
  rcases hne with ⟨y₁, hy₁⟩
  by_cases hprev : y₁ - 1 ∈ A
  · refine ⟨y₁ - 1, fun z hz ↦ ?_⟩
    simpa [sub_add_cancel] using near_and_near_add_one hm (hnear z hz (y₁ - 1) hprev)
      (by simpa [sub_add_cancel] using hnear z hz y₁ hy₁)
  · refine ⟨y₁, fun z hz ↦ ?_⟩
    rcases hnear z hz y₁ hy₁ with h0 | h1 | hm1
    · simp [sub_eq_zero.mp h0]
    · simp [sub_eq_iff_eq_add'.mp h1]
    · exfalso; rw [sub_eq_iff_eq_add, neg_add_eq_sub] at hm1; exact hprev (hm1 ▸ hz)

private lemma zmod_add_const_of_succ_step {m : ℕ} (hm : 1 ≤ m) (g : ZMod m → ZMod m) (d : ZMod m)
    (hd : ∀ x, g (x + 1) - g x = d) (x : ZMod m) : g x = (x.val : ZMod m) * d + g 0 := by
  have : NeZero m := ⟨by omega⟩
  have hnat : ∀ t : ℕ, g (t : ZMod m) = (t : ZMod m) * d + g 0 := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.cast_succ, ← sub_add_cancel (g ((t : ZMod m) + 1)) (g (t : ZMod m)), hd, ih]; ring
  simpa [ZMod.natCast_zmod_val x] using hnat x.val

private lemma zmod_split_arc {k : ℕ} (hk : 1 ≤ k) (x₀ x : ZMod (2 * k + 1)) :
    x = x₀ ∨ (∃ t < k, x = x₀ + 1 + (t : ZMod (2 * k + 1))) ∨
      (∃ t < k, x = x₀ - 1 - (t : ZMod (2 * k + 1))) := by
  let d := (x - x₀).val
  have hd : d < 2 * k + 1 := ZMod.val_lt (x - x₀)
  have hdx : x = x₀ + (d : ZMod (2 * k + 1)) := by rw [ZMod.natCast_zmod_val, add_sub_cancel]
  by_cases hd0 : d = 0
  · left; rw [hdx, hd0, Nat.cast_zero, add_zero]
  · by_cases hdk : d ≤ k
    · right; left; refine ⟨d - 1, by omega, ?_⟩
      have hd_cast : (d : ZMod (2 * k + 1)) = 1 + ((d - 1 : ℕ) : ZMod (2 * k + 1)) := by
        rw [show (1 : ZMod (2 * k + 1)) = ((1 : ℕ) : ZMod (2 * k + 1)) from Nat.cast_one.symm,
          ← Nat.cast_add, Nat.add_sub_cancel' (by omega)]
      rw [hdx, hd_cast, add_assoc]
    · right; right; refine ⟨2 * k - d, by omega, ?_⟩
      have hsum : (d : ZMod (2 * k + 1)) + (1 + ((2 * k - d : ℕ) : ZMod (2 * k + 1))) = 0 := by
        rw [← add_assoc, show (1 : ZMod (2 * k + 1)) = ((1 : ℕ) : ZMod (2 * k + 1)) from
          Nat.cast_one.symm, ← Nat.cast_add, ← Nat.cast_add,
          show d + 1 + (2 * k - d) = 2 * k + 1 by omega, ZMod.natCast_self]
      rw [hdx, eq_neg_of_add_eq_zero_left hsum]; ring

private lemma exists_not_boxNear_from_two_fibers {k : ℕ} (hk : 2 ≤ k)
    {S : Finset (ZMod (2 * k + 1) × ZMod (2 * k + 1))}
    (hFne : ∀ x : ZMod (2 * k + 1), ∃ y, (x, y) ∈ S)
    {x₀ x₁ y₀ y₁ : ZMod (2 * k + 1)} (hy₀ : (x₀, y₀) ∈ S) (hy₁ : (x₁, y₁) ∈ S)
    (hny : ¬ Near y₀ y₁) (coord : Fin (k + 1) → ℕ)
    (hc0 : x₀ + (coord ⟨0, by omega⟩ : ZMod (2 * k + 1)) = x₀)
    (hc1 : x₀ + (coord ⟨1, by omega⟩ : ZMod (2 * k + 1)) = x₁)
    (hstep : ∀ i j : Fin (k + 1), i.1 < j.1 → ¬ (i.1 = 0 ∧ j.1 = 1) →
      coord i + 2 ≤ coord j ∧ coord j ≤ coord i + (2 * k - 1)) :
    ∃ p : Fin (k + 1) → ZMod (2 * k + 1) × ZMod (2 * k + 1),
      (∀ i, p i ∈ S) ∧ ∀ i j, i ≠ j → ¬ BoxNear (p i) (p j) := by
  classical
  let m := 2 * k + 1
  let pickY : Fin (k + 1) → ZMod m := fun i ↦
    if i.1 = 0 then y₀ else if i.1 = 1 then y₁ else (hFne (x₀ + (coord i : ZMod m))).choose
  refine ⟨fun i ↦ (x₀ + (coord i : ZMod m), pickY i), fun i ↦ ?_, fun i j hij hbox ↦ ?_⟩
  · dsimp only [pickY]; split_ifs with h0 h1
    · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, hc0]; exact hy₀
    · rw [show i = ⟨1, by omega⟩ from Fin.ext h1, hc1]; exact hy₁
    · exact (hFne (x₀ + (coord i : ZMod m))).choose_spec
  · wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm ⟨near_symm hbox.1, near_symm hbox.2⟩
        (lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ hij (Fin.ext h.symm))
    by_cases hi0 : i.1 = 0 ∧ j.1 = 1
    · have h2 := hbox.2; dsimp [pickY] at h2
      rw [ite_eq_left hi0.1, ite_eq_right (by omega : j.1 ≠ 0), ite_eq_left hi0.2] at h2
      exact hny h2
    · exact not_near_natCast_of_bounds (by omega) (hstep i j hlt hi0).1
        (by simpa [m] using (hstep i j hlt hi0).2) x₀ hbox.1

private lemma arc_step_bound {m : ℕ} (F : ZMod m → Finset (ZMod m))
    (hFne : ∀ x, (F x).Nonempty) (x₀ y₀ : ZMod m) (dir : ZMod m)
    (hbase : ∀ z ∈ F (x₀ + dir), z = y₀ ∨ z = y₀ + 1)
    (hadj : ∀ t : ℕ, ∀ w ∈ F (x₀ + dir + dir * (t : ZMod m)),
      ∀ z ∈ F (x₀ + dir + dir * ((t + 1 : ℕ) : ZMod m)), Near w z)
    (t : ℕ) (z : ZMod m) (hz : z ∈ F (x₀ + dir + dir * (t : ZMod m))) :
    ∃ j ≤ 2 * t + 1, z = y₀ - (t : ZMod m) + (j : ZMod m) := by
  induction t generalizing z with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero] at hz ⊢
    exact (hbase z hz).elim (fun h ↦ ⟨0, by omega, by simp [h]⟩)
      (fun h ↦ ⟨1, by omega, by simp [h]⟩)
  | succ t ih =>
    rcases hFne (x₀ + dir + dir * (t : ZMod m)) with ⟨w, hw⟩
    rcases ih w hw with ⟨j, hj, hw_eq⟩
    rcases near_symm (hadj t w hw z hz) with h0 | h1 | hm1
    · exact ⟨j + 1, by omega, by
        rw [sub_eq_zero.mp h0, hw_eq]; simp only [Nat.cast_add, Nat.cast_one]; ring⟩
    · exact ⟨j + 2, by omega, by
        rw [sub_eq_iff_eq_add'.mp h1, hw_eq]
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring⟩
    · exact ⟨j, by omega, by
        rw [sub_eq_iff_eq_add'.mp hm1, hw_eq]; simp only [Nat.cast_add, Nat.cast_one]; ring⟩

private lemma exists_pairwise_not_boxNear_of_surj_proj {k : ℕ} (hk : 2 ≤ k)
    (S : Finset (ZMod (2 * k + 1) × ZMod (2 * k + 1)))
    (hs1 : ∀ x : ZMod (2 * k + 1), ∃ y, (x, y) ∈ S)
    (hs2 : ∀ y : ZMod (2 * k + 1), ∃ x, (x, y) ∈ S)
    (hnot_plus : ¬ ∃ c : ZMod (2 * k + 1), ∀ p ∈ S, p.2 = p.1 + c)
    (hnot_minus : ¬ ∃ c : ZMod (2 * k + 1), ∀ p ∈ S, p.2 = -p.1 + c) :
    ∃ p : Fin (k + 1) → ZMod (2 * k + 1) × ZMod (2 * k + 1),
      (∀ i, p i ∈ S) ∧ ∀ i j, i ≠ j → ¬ BoxNear (p i) (p j) := by
  classical
  let m := 2 * k + 1
  let F : ZMod m → Finset (ZMod m) := fun x ↦ (S.filter (·.1 = x)).image Prod.snd
  have hFne : ∀ x : ZMod m, (F x).Nonempty := fun x ↦
    let ⟨y, hy⟩ := hs1 x; ⟨y, mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨hy, rfl⟩, rfl⟩⟩
  have hFmem : ∀ {x y : ZMod m}, y ∈ F x → (x, y) ∈ S := fun {x y} hy ↦ by
    rcases mem_image.mp hy with ⟨q, hq, rfl⟩; exact (mem_filter.mp hq).2 ▸ (mem_filter.mp hq).1
  by_cases hC1 : ∃ x₀ : ZMod m, ∃ y₁ ∈ F x₀, ∃ y₂ ∈ F x₀, ¬ Near y₁ y₂
  · rcases hC1 with ⟨x₀, y₁, hy₁, y₂, hy₂, hny⟩
    let coord : Fin (k + 1) → ℕ := fun i ↦ if i.1 ≤ 1 then 0 else 2 * (i.1 - 1)
    exact exists_not_boxNear_from_two_fibers hk hs1 (hFmem hy₁) (hFmem hy₂) hny coord
      (by simp [coord]) (by simp [coord]) fun i j hij h01 ↦ by
        have hjlt : j.1 < k + 1 := j.2; dsimp [coord]; split_ifs <;> omega
  · by_cases hC2 : ∃ x₀ : ZMod m, ∃ y₁ ∈ F x₀, ∃ y₂ ∈ F (x₀ + 1), ¬ Near y₁ y₂
    · rcases hC2 with ⟨x₀, y₁, hy₁, y₂, hy₂, hny⟩
      let coord : Fin (k + 1) → ℕ := fun i ↦
        if i.1 = 0 then 0 else if i.1 = 1 then 1 else 2 * (i.1 - 2) + 3
      exact exists_not_boxNear_from_two_fibers hk hs1 (hFmem hy₁) (hFmem hy₂) hny coord
        (by simp [coord]) (by simp [coord]) fun i j hij h01 ↦ by
          have hjlt : j.1 < k + 1 := j.2; dsimp [coord]; split_ifs <;> omega
    · exfalso; push Not at hC1 hC2
      by_cases hcard : ∀ x : ZMod m, #(F x) ≤ 1
      · let g : ZMod m → ZMod m := fun x ↦ (hFne x).choose
        have hg_eq : ∀ x : ZMod m, F x = {g x} := fun x ↦ eq_singleton_iff_unique_mem.mpr
          ⟨(hFne x).choose_spec,
            fun y hy ↦ card_le_one.mp (hcard x) y hy (g x) (hFne x).choose_spec⟩
        have hg_inj : Function.Injective g := Finite.injective_iff_surjective.mpr fun y ↦
          let ⟨x, hx⟩ := hs2 y; ⟨x, (mem_singleton.mp (hg_eq x ▸ mem_image.mpr
            ⟨(x, y), mem_filter.mpr ⟨hx, rfl⟩, rfl⟩)).symm⟩
        have hstep : ∀ x : ZMod m, g (x + 1) - g x = 1 ∨ g (x + 1) - g x = -1 := fun x ↦ by
          rcases near_symm (hC2 x (g x) (hFne x).choose_spec
              (g (x + 1)) (hFne (x + 1)).choose_spec) with h0 | h1 | hm1
          · exfalso
            have h10 : ((1 : ℕ) : ZMod m) = ((0 : ℕ) : ZMod m) := by
              rw [Nat.cast_one, Nat.cast_zero]
              calc (1 : ZMod m) = (x + 1) - x := by ring
                _ = 0 := by rw [hg_inj (sub_eq_zero.mp h0), sub_self]
            rw [zmod_natCast_eq_val_iff (by omega) (by omega)] at h10; omega
          · exact Or.inl h1
          · exact Or.inr hm1
        by_cases hall1 : ∀ x : ZMod m, g (x + 1) - g x = 1
        · refine hnot_plus ⟨g 0, fun p hp ↦ ?_⟩
          have hpF : p.2 = g p.1 := mem_singleton.mp (hg_eq p.1 ▸
            mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, rfl⟩, rfl⟩)
          rw [hpF, zmod_add_const_of_succ_step (by omega) g 1 hall1 p.1, mul_one,
            ZMod.natCast_zmod_val]
        · by_cases hallm1 : ∀ x : ZMod m, g (x + 1) - g x = -1
          · refine hnot_minus ⟨g 0, fun p hp ↦ ?_⟩
            have hpF : p.2 = g p.1 := mem_singleton.mp (hg_eq p.1 ▸
              mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, rfl⟩, rfl⟩)
            rw [hpF, zmod_add_const_of_succ_step (by omega) g (-1) hallm1 p.1, mul_neg_one,
              ZMod.natCast_zmod_val]
          · push Not at hall1 hallm1
            rcases hall1 with ⟨x_m, hxm⟩; rcases hallm1 with ⟨x_p, hxp⟩
            have hex : ∃ t : ℕ, g (x_p + (t : ZMod m) + 1) - g (x_p + (t : ZMod m)) ≠ 1 :=
              ⟨(x_m - x_p).val, by simpa [ZMod.natCast_zmod_val, add_sub_cancel] using hxm⟩
            let t₀ := Nat.find hex
            have ht0 : g (x_p + (t₀ : ZMod m) + 1) - g (x_p + (t₀ : ZMod m)) ≠ 1 :=
              Nat.find_spec hex
            have ht0_pos : 0 < t₀ := by
              by_contra h0; push Not at h0
              rw [show t₀ = 0 by omega, Nat.cast_zero, add_zero] at ht0
              exact ht0 ((hstep x_p).resolve_right hxp)
            have hprev1 : g (x_p + ((t₀ - 1 : ℕ) : ZMod m) + 1) -
                g (x_p + ((t₀ - 1 : ℕ) : ZMod m)) = 1 :=
              by_contra fun hne ↦ Nat.find_min hex (by omega) hne
            let u := x_p + ((t₀ - 1 : ℕ) : ZMod m)
            have hu1 : u + 1 = x_p + (t₀ : ZMod m) := by
              dsimp [u]; rw [add_assoc, show (1 : ZMod m) = ((1 : ℕ) : ZMod m) from
                Nat.cast_one.symm, ← Nat.cast_add, Nat.sub_add_cancel ht0_pos]
            have hm1 : g (u + 1 + 1) - g (u + 1) = -1 := by
              rw [hu1]; exact (hstep _).resolve_left ht0
            have hgu : g (u + 1 + 1) = g u := by
              calc g (u + 1 + 1) = (g (u + 1 + 1) - g (u + 1)) + (g (u + 1) - g u) + g u := by ring
                _ = g u := by rw [hm1, hprev1]; ring
            have h20 : ((2 : ℕ) : ZMod m) = ((0 : ℕ) : ZMod m) := by
              rw [Nat.cast_ofNat, Nat.cast_zero]
              calc (2 : ZMod m) = (u + 1 + 1) - u := by ring
                _ = 0 := by rw [hg_inj hgu, sub_self]
            rw [zmod_natCast_eq_val_iff (by omega) (by omega)] at h20; omega
      · push Not at hcard; rcases hcard with ⟨x₀, hx0_card⟩
        rcases exists_subset_pair_of_pairwise_near (by omega) (F x₀) (hFne x₀) (hC1 x₀) with
          ⟨y₀, hy0_sub⟩
        have hy0_eq : F x₀ = {y₀, y₀ + 1} :=
          eq_of_subset_of_card_le hy0_sub (card_le_two.trans hx0_card)
        have hy0_mem : y₀ ∈ F x₀ := hy0_eq ▸ mem_insert_self y₀ {y₀ + 1}
        have hy1_mem : y₀ + 1 ∈ F x₀ := hy0_eq ▸ mem_insert_of_mem (mem_singleton_self _)
        have hright := arc_step_bound F hFne x₀ y₀ 1
          (fun z hz ↦ near_and_near_add_one (by omega) (near_symm (hC2 x₀ y₀ hy0_mem z hz))
            (near_symm (hC2 x₀ (y₀ + 1) hy1_mem z hz)))
          (fun t w hw z hz ↦ hC2 (x₀ + 1 + 1 * (t : ZMod m)) w hw z (by
            simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hz))
        have hleft := arc_step_bound F hFne x₀ y₀ (-1)
          (fun z hz ↦ near_and_near_add_one (by omega)
            (hC2 (x₀ + -1) z hz y₀ (by simpa [add_assoc] using hy0_mem))
            (hC2 (x₀ + -1) z hz (y₀ + 1) (by simpa [add_assoc] using hy1_mem)))
          (fun t w hw z hz ↦ near_symm (hC2 (x₀ + -1 + (-1) * ((t + 1 : ℕ) : ZMod m)) z hz w (by
            simpa [Nat.cast_add, Nat.cast_one, mul_add, add_assoc] using hw)))
        have hcover : ∀ x : ZMod m, ∀ z ∈ F x,
            ∃ j ≤ 2 * k - 1, z = y₀ - ((k - 1 : ℕ) : ZMod m) + (j : ZMod m) := fun x z hz ↦ by
          have hkt : ∀ t < k, ((k - 1 - t : ℕ) : ZMod m) = ((k - 1 : ℕ) : ZMod m) - (t : ZMod m) :=
            fun t ht ↦ Nat.cast_sub (by omega)
          rcases zmod_split_arc (by omega) x₀ x with rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
          · rw [hy0_eq, mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact ⟨k - 1, by omega, by ring⟩
            · refine ⟨k, by omega, ?_⟩
              rw [show (k : ZMod m) = ((k - 1 : ℕ) : ZMod m) + 1 by
                rw [show (1 : ZMod m) = ((1 : ℕ) : ZMod m) from Nat.cast_one.symm,
                  ← Nat.cast_add, Nat.sub_add_cancel (by omega)]]; ring
          · rcases hright t z (by simpa using hz) with ⟨j, hj, rfl⟩
            exact ⟨j + (k - 1 - t), by omega, by rw [Nat.cast_add, hkt t ht]; ring⟩
          · rcases hleft t z (by simpa [sub_eq_add_neg, add_assoc] using hz) with ⟨j, hj, rfl⟩
            exact ⟨j + (k - 1 - t), by omega, by rw [Nat.cast_add, hkt t ht]; ring⟩
        let target : ZMod m := y₀ - ((k - 1 : ℕ) : ZMod m) + ((2 * k : ℕ) : ZMod m)
        rcases hs2 target with ⟨x, hx⟩
        rcases hcover x target (mem_image.mpr ⟨(x, target), mem_filter.mpr ⟨hx, rfl⟩, rfl⟩) with
          ⟨j, hj, hEq⟩
        have h2k : ((2 * k : ℕ) : ZMod m) = (j : ZMod m) := by
          calc ((2 * k : ℕ) : ZMod m) = target - (y₀ - ((k - 1 : ℕ) : ZMod m)) := by ring
            _ = (j : ZMod m) := by rw [hEq]; ring
        rw [zmod_natCast_eq_val_iff (by omega) (by omega)] at h2k; omega

private lemma boxNear_of_common_neighbor {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 1 ≤ k) (G : SimpleGraph V) [DecidableRel G.Adj] {ψ₁ ψ₂ : V → Fin (2 * k + 1)}
    (h₁ : G.toUniformHypergraph.IsHom (SimpleGraph.cycleGraph (2 * k + 1)).toUniformHypergraph ψ₁)
    (h₂ : G.toUniformHypergraph.IsHom (SimpleGraph.cycleGraph (2 * k + 1)).toUniformHypergraph ψ₂)
    {v w x : V} (hvx : G.Adj v x) (hwx : G.Adj w x) :
    let eZ := ZMod.finEquiv (2 * k + 1)
    let inv2 : ZMod (2 * k + 1) := ((k + 1 : ℕ) : ZMod (2 * k + 1))
    BoxNear (inv2 * eZ (ψ₁ v), inv2 * eZ (ψ₂ v)) (inv2 * eZ (ψ₁ w), inv2 * eZ (ψ₂ w)) := by
  intro eZ inv2
  have h2inv : (2 : ZMod (2 * k + 1)) * inv2 = 1 := by
    dsimp [inv2]; rw [show (2 : ZMod (2 * k + 1)) = ((2 : ℕ) : ZMod (2 * k + 1)) by norm_num,
      ← Nat.cast_mul, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Nat.cast_add,
      ZMod.natCast_self, zero_add, Nat.cast_one]
  have hcoord : ∀ {ψ : V → Fin (2 * k + 1)},
      G.toUniformHypergraph.IsHom (SimpleGraph.cycleGraph (2 * k + 1)).toUniformHypergraph ψ →
      Near (inv2 * eZ (ψ v)) (inv2 * eZ (ψ w)) := fun {ψ} hψ ↦ by
    rw [SimpleGraph.isHom_toUniformHypergraph_iff] at hψ
    have hvx' := (cycleGraph_adj_iff_zmod hk).mp (hψ v x hvx)
    have hwx' := (cycleGraph_adj_iff_zmod hk).mp (hψ w x hwx)
    have hdiff : inv2 * eZ (ψ v) - inv2 * eZ (ψ w) =
        inv2 * ((eZ (ψ v) - eZ (ψ x)) - (eZ (ψ w) - eZ (ψ x))) := by ring
    rcases hvx' with hv1 | hv1 <;> rcases hwx' with hw1 | hw1
    · exact Or.inl (by rw [hdiff, hv1, hw1, sub_self, mul_zero])
    · exact Or.inr (Or.inl (by
        rw [hdiff, hv1, hw1]
        calc inv2 * (1 - (-1 : ZMod (2 * k + 1))) = 2 * inv2 := by ring
          _ = 1 := h2inv))
    · exact Or.inr (Or.inr (by
        rw [hdiff, hv1, hw1]
        calc inv2 * ((-1 : ZMod (2 * k + 1)) - 1) = -(2 * inv2) := by ring
          _ = -1 := by rw [h2inv]))
    · exact Or.inl (by rw [hdiff, hv1, hw1, sub_self, mul_zero])
  exact ⟨hcoord h₁, hcoord h₂⟩

/-- **Repaired Lai odd-cycle unique colorability theorem**: for $k \ge 2$, every surjectively
$C_{2k+1}$-colorable finite simple graph $G$ (which automatically has $|V| \ge 2k + 1$) with
$\delta(G) > |V| / (k + 1)$ is uniquely surjectively $C_{2k+1}$-colorable. -/
theorem lai_odd_cycle_unique_surj_colorable {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcol : IsSurjColorable G.toUniformHypergraph
      (SimpleGraph.cycleGraph (2 * k + 1)).toUniformHypergraph)
    (hdeg : (Fintype.card V : ℝ) / ((k : ℝ) + 1) < (G.minDegree : ℝ)) :
    IsUniquelySurjColorable G.toUniformHypergraph
      (SimpleGraph.cycleGraph (2 * k + 1)).toUniformHypergraph := by
  classical
  refine isUniquelySurjColorable_iff.mpr ⟨hcol, fun ψ₁ ψ₂ hψ₁ hψ₂ ↦ ?_⟩
  rcases isSurjHom_iff.mp hψ₁ with ⟨hsurj₁, hhom₁⟩
  rcases isSurjHom_iff.mp hψ₂ with ⟨hsurj₂, hhom₂⟩
  by_contra hnot_eq
  let eZ := ZMod.finEquiv (2 * k + 1)
  let inv2 : ZMod (2 * k + 1) := ((k + 1 : ℕ) : ZMod (2 * k + 1))
  have h2inv : (2 : ZMod (2 * k + 1)) * inv2 = 1 := by
    dsimp [inv2]; rw [show (2 : ZMod (2 * k + 1)) = ((2 : ℕ) : ZMod (2 * k + 1)) by norm_num,
      ← Nat.cast_mul, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Nat.cast_add,
      ZMod.natCast_self, zero_add, Nat.cast_one]
  let a : V → ZMod (2 * k + 1) := fun v ↦ inv2 * eZ (ψ₁ v)
  let b : V → ZMod (2 * k + 1) := fun v ↦ inv2 * eZ (ψ₂ v)
  let S : Finset (ZMod (2 * k + 1) × ZMod (2 * k + 1)) := univ.image (fun v ↦ (a v, b v))
  have hinv_cancel : ∀ x : ZMod (2 * k + 1), inv2 * (2 * x) = x := fun x ↦ by
    rw [← mul_assoc, mul_comm inv2 2, h2inv, one_mul]
  have hs1 : ∀ x, ∃ y, (x, y) ∈ S := fun x ↦ let ⟨v, hv⟩ := hsurj₁ (eZ.symm (2 * x))
    ⟨b v, mem_image.mpr ⟨v, mem_univ v, Prod.ext (by simp [a, hv, hinv_cancel]) rfl⟩⟩
  have hs2 : ∀ y, ∃ x, (x, y) ∈ S := fun y ↦ let ⟨v, hv⟩ := hsurj₂ (eZ.symm (2 * y))
    ⟨a v, mem_image.mpr ⟨v, mem_univ v, Prod.ext rfl (by simp [b, hv, hinv_cancel])⟩⟩
  have hnot_plus : ¬ ∃ c : ZMod (2 * k + 1), ∀ p ∈ S, p.2 = p.1 + c := by
    rintro ⟨c, hc⟩
    refine hnot_eq (homEquiv_iff.mpr ⟨fun x ↦ x + eZ.symm (2 * c),
      cycleGraph_isAut_add_const (by omega) _, funext fun v ↦ eZ.injective ?_⟩)
    have hbv : b v = a v + c := hc (a v, b v) (mem_image.mpr ⟨v, mem_univ v, rfl⟩)
    simp only [Function.comp_apply, map_add, eZ.apply_symm_apply]; dsimp [a, b] at hbv
    calc eZ (ψ₁ v) + 2 * c = (2 * inv2) * eZ (ψ₁ v) + 2 * c := by rw [h2inv, one_mul]
      _ = 2 * (inv2 * eZ (ψ₁ v) + c) := by ring
      _ = 2 * (inv2 * eZ (ψ₂ v)) := by rw [← hbv]
      _ = eZ (ψ₂ v) := by rw [← mul_assoc, h2inv, one_mul]
  have hnot_minus : ¬ ∃ c : ZMod (2 * k + 1), ∀ p ∈ S, p.2 = -p.1 + c := by
    rintro ⟨c, hc⟩
    refine hnot_eq (homEquiv_iff.mpr ⟨fun x ↦ -x + eZ.symm (2 * c),
      cycleGraph_isAut_neg_add_const (by omega) _, funext fun v ↦ eZ.injective ?_⟩)
    have hbv : b v = -a v + c := hc (a v, b v) (mem_image.mpr ⟨v, mem_univ v, rfl⟩)
    simp only [Function.comp_apply, map_add, map_neg, eZ.apply_symm_apply]; dsimp [a, b] at hbv
    calc -eZ (ψ₁ v) + 2 * c = -(2 * inv2) * eZ (ψ₁ v) + 2 * c := by rw [h2inv]; ring
      _ = 2 * (-(inv2 * eZ (ψ₁ v)) + c) := by ring
      _ = 2 * (inv2 * eZ (ψ₂ v)) := by rw [← hbv]
      _ = eZ (ψ₂ v) := by rw [← mul_assoc, h2inv, one_mul]
  rcases exists_pairwise_not_boxNear_of_surj_proj hk S hs1 hs2 hnot_plus hnot_minus with
    ⟨p, hpS, hp_nbox⟩
  have hz : ∀ i : Fin (k + 1), ∃ v : V, (a v, b v) = p i := fun i ↦
    let ⟨v, _, hv⟩ := mem_image.mp (hpS i); ⟨v, hv⟩
  choose z hz_eq using hz
  have hdisj : ((univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))).PairwiseDisjoint
      (fun i ↦ G.neighborFinset (z i)) := fun i _ j _ hij ↦ disjoint_left.mpr fun x hxi hxj ↦ by
    rw [SimpleGraph.mem_neighborFinset] at hxi hxj
    have hbox := boxNear_of_common_neighbor (by omega) G hhom₁ hhom₂ hxi hxj
    change BoxNear (a (z i), b (z i)) (a (z j), b (z j)) at hbox
    rw [hz_eq i, hz_eq j] at hbox; exact hp_nbox i j hij hbox
  have hsum_le : (k + 1) * G.minDegree ≤ Fintype.card V := by
    calc (k + 1) * G.minDegree = ∑ _i : Fin (k + 1), G.minDegree := by simp
      _ ≤ ∑ i : Fin (k + 1), #(G.neighborFinset (z i)) := sum_le_sum fun i _ ↦ by
            rw [G.card_neighborFinset_eq_degree]; exact G.minDegree_le_degree (z i)
      _ = #((univ : Finset (Fin (k + 1))).biUnion (fun i ↦ G.neighborFinset (z i))) :=
          (card_biUnion hdisj).symm
      _ ≤ Fintype.card V := card_le_univ _
  have hcast : (G.minDegree : ℝ) * ((k : ℝ) + 1) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (by simpa [mul_comm] using hsum_le : G.minDegree * (k + 1) ≤ Fintype.card V)
  linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp hdeg]

end LaiOddCycleTheorem

/-! ### 3. 12-vertex counterexample and optimality of $\frac{1}{k+1}$ -/

section CounterexampleAndOptimality

private def cycleBasePt (k : ℕ) (a : Fin (2 * k + 2)) : Fin (2 * k + 1) × Fin (2 * k + 1) :=
  if h : a.1 < 2 * k + 1 then (⟨a.1, h⟩, ⟨a.1, h⟩)
  else (0, ⟨2 % (2 * k + 1), Nat.mod_lt _ (by omega)⟩)

private def cycleBaseAdj (k : ℕ) (a b : Fin (2 * k + 2)) : Prop :=
  (SimpleGraph.cycleGraph (2 * k + 1)).Adj (cycleBasePt k a).1 (cycleBasePt k b).1 ∧
    (SimpleGraph.cycleGraph (2 * k + 1)).Adj (cycleBasePt k a).2 (cycleBasePt k b).2

private instance instDecidableRelCycleBaseAdj (k : ℕ) : DecidableRel (cycleBaseAdj k) :=
  fun _ _ ↦ by unfold cycleBaseAdj; infer_instance

private lemma cycleBasePt_lt {k : ℕ} {a : Fin (2 * k + 2)} (ha : a.1 < 2 * k + 1) :
    cycleBasePt k a = (⟨a.1, ha⟩, ⟨a.1, ha⟩) := dite_eq_left ha

private lemma cycleBasePt_last {k : ℕ} (hk : 1 ≤ k) :
    cycleBasePt k (Fin.last (2 * k + 1)) = (0, ⟨2, by omega⟩) := by
  have hnot : ¬ (Fin.last (2 * k + 1)).1 < 2 * k + 1 := by simp
  refine Prod.ext (by simp [cycleBasePt]) (Fin.ext ?_)
  simp [cycleBasePt, Nat.mod_eq_of_lt (by omega : 2 < 2 * k + 1)]

private lemma cycleBaseAdj_lt_lt {k : ℕ} {a b : Fin (2 * k + 2)} (ha : a.1 < 2 * k + 1)
    (hb : b.1 < 2 * k + 1) :
    cycleBaseAdj k a b ↔ (SimpleGraph.cycleGraph (2 * k + 1)).Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
  simp [cycleBaseAdj, cycleBasePt_lt ha, cycleBasePt_lt hb]

private lemma zmod_fin_cast {k : ℕ} {c : ℕ} (hc : c < 2 * k + 1) :
    ZMod.finEquiv (2 * k + 1) ⟨c, hc⟩ = ((c : ℕ) : ZMod (2 * k + 1)) :=
  ZMod.val_injective (2 * k + 1) (by
    have hv : (ZMod.finEquiv (2 * k + 1) ⟨c, hc⟩).val = c := rfl
    rw [hv, ZMod.val_natCast_of_lt hc])

private lemma cycleBaseAdj_lt_last_iff {k : ℕ} (hk : 2 ≤ k) {a : Fin (2 * k + 2)}
    (ha : a.1 < 2 * k + 1) :
    cycleBaseAdj k a (Fin.last (2 * k + 1)) ↔ a.1 = 1 := by
  rw [cycleBaseAdj, cycleBasePt_lt ha, cycleBasePt_last (by omega)]
  dsimp only; rw [cycleGraph_adj_iff_zmod (by omega), cycleGraph_adj_iff_zmod (by omega)]
  let eZ := ZMod.finEquiv (2 * k + 1)
  have h2val := zmod_fin_cast (by omega : 2 < 2 * k + 1)
  have h1val := zmod_fin_cast (by omega : 1 < 2 * k + 1)
  have h0val : eZ 0 = (0 : ZMod (2 * k + 1)) := map_zero eZ
  rw [h0val, h2val, sub_zero, Nat.cast_ofNat]
  constructor
  · rintro ⟨h0, h2⟩
    rcases h0 with h | h
    · exact congrArg Fin.val (eZ.injective (h.trans (by simpa [Nat.cast_one] using h1val.symm)))
    · exfalso; rw [h] at h2
      rcases h2 with h2' | h2'
      · have hc : ((4 : ℕ) : ZMod (2 * k + 1)) = ((0 : ℕ) : ZMod (2 * k + 1)) := by
          rw [Nat.cast_ofNat, Nat.cast_zero]
          calc (4 : ZMod (2 * k + 1)) = 1 - (-1 - 2) := by ring
            _ = 0 := by rw [h2', sub_self]
        rw [zmod_natCast_eq_val_iff (by omega) (by omega)] at hc; omega
      · have hc : ((2 : ℕ) : ZMod (2 * k + 1)) = ((0 : ℕ) : ZMod (2 * k + 1)) := by
          rw [Nat.cast_ofNat, Nat.cast_zero]
          calc (2 : ZMod (2 * k + 1)) = -1 - (-1 - 2) := by ring
            _ = 0 := by rw [h2', sub_self]
        rw [zmod_natCast_eq_val_iff (by omega) (by omega)] at hc; omega
  · intro ha1
    have hax : eZ ⟨a.1, ha⟩ = 1 := by
      rw [show (⟨a.1, ha⟩ : Fin (2 * k + 1)) = ⟨1, by omega⟩ from Fin.ext ha1, h1val, Nat.cast_one]
    rw [hax]; exact ⟨Or.inl rfl, Or.inr (by ring)⟩

/-- The `12`-vertex counterexample graph to the non-strict bound $\delta(G) \ge n / 4$
at $k = 3$ ($C_7$), formed by blowing up `(0,0), (1,1), (2,2), (3,3), (4,4), (5,5), (6,6), (0,2)`
in $C_7 \times C_7$ with vertex weights `(1, 3, 1, 1, 2, 2, 1, 1)`. -/
@[expose] def laiCounterexampleGraph : SimpleGraph (Fin 12) where
  Adj u v :=
    let pt : Fin 12 → Fin 7 × Fin 7 := fun i ↦ #[(0, 0), (1, 1), (1, 1), (1, 1), (2, 2),
      (3, 3), (4, 4), (4, 4), (5, 5), (5, 5), (6, 6), (0, 2)][i]
    (SimpleGraph.cycleGraph 7).Adj (pt u).1 (pt v).1 ∧
      (SimpleGraph.cycleGraph 7).Adj (pt u).2 (pt v).2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

instance : DecidableRel laiCounterexampleGraph.Adj := fun u v ↦ by
  let pt : Fin 12 → Fin 7 × Fin 7 := fun i ↦ #[(0, 0), (1, 1), (1, 1), (1, 1), (2, 2),
    (3, 3), (4, 4), (4, 4), (5, 5), (5, 5), (6, 6), (0, 2)][i]
  exact inferInstanceAs (Decidable ((SimpleGraph.cycleGraph 7).Adj (pt u).1 (pt v).1 ∧
    (SimpleGraph.cycleGraph 7).Adj (pt u).2 (pt v).2))

/-- The minimum degree of `laiCounterexampleGraph` is `3`. -/
theorem laiCounterexampleGraph_minDegree : laiCounterexampleGraph.minDegree = 3 := by
  have hdeg : ∀ u : Fin 12, laiCounterexampleGraph.degree u =
      #(univ.filter (fun v : Fin 12 ↦ laiCounterexampleGraph.Adj u v)) := fun u ↦ by
    rw [← laiCounterexampleGraph.card_neighborFinset_eq_degree]
    congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
  have h1 : laiCounterexampleGraph.degree 1 = 3 := by rw [hdeg 1]; decide
  have hall : ∀ u : Fin 12, 3 ≤ laiCounterexampleGraph.degree u := by
    simp_rw [hdeg]; decide
  have := (laiCounterexampleGraph.minDegree_le_degree 1).trans_eq h1
  have := SimpleGraph.le_minDegree_of_forall_le_degree _ 3 hall; omega

/-- At $k = 3$ and $n = 12$, the graph `laiCounterexampleGraph` is surjectively $C_7$-colorable and
satisfies $\delta(G) = 3 = 12 / (3 + 1)$, yet is not uniquely surjectively $C_7$-colorable. -/
theorem lai_odd_cycle_non_strict_counterexample :
    2 ≤ 3 ∧ 2 * 3 + 1 ≤ Fintype.card (Fin 12) ∧
    IsSurjColorable laiCounterexampleGraph.toUniformHypergraph
      (SimpleGraph.cycleGraph 7).toUniformHypergraph ∧
    (Fintype.card (Fin 12) : ℝ) / ((3 : ℝ) + 1) ≤ (laiCounterexampleGraph.minDegree : ℝ) ∧
    ¬ IsUniquelySurjColorable laiCounterexampleGraph.toUniformHypergraph
      (SimpleGraph.cycleGraph 7).toUniformHypergraph := by
  let pt : Fin 12 → Fin 7 × Fin 7 := fun i ↦ #[(0, 0), (1, 1), (1, 1), (1, 1), (2, 2),
    (3, 3), (4, 4), (4, 4), (5, 5), (5, 5), (6, 6), (0, 2)][i]
  let ψ₁ : Fin 12 → Fin 7 := fun u ↦ (pt u).1
  let ψ₂ : Fin 12 → Fin 7 := fun u ↦ (pt u).2
  have hsurj : ∀ f : Fin 12 → Fin 7, f 0 = 0 → f 1 = 1 → f 4 = 2 → f 5 = 3 → f 6 = 4 →
      f 8 = 5 → f 10 = 6 → Function.Surjective f := fun f h0 h1 h4 h5 h6 h8 h10 c ↦
    ⟨#[0, 1, 4, 5, 6, 8, 10][c], by fin_cases c <;> simp_all⟩
  have hs₁ : IsSurjHom laiCounterexampleGraph.toUniformHypergraph
      (SimpleGraph.cycleGraph 7).toUniformHypergraph ψ₁ :=
    isSurjHom_iff.mpr ⟨hsurj ψ₁ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), SimpleGraph.isHom_toUniformHypergraph_iff.mpr fun _ _ h ↦ h.1⟩
  have hs₂ : IsSurjHom laiCounterexampleGraph.toUniformHypergraph
      (SimpleGraph.cycleGraph 7).toUniformHypergraph ψ₂ :=
    isSurjHom_iff.mpr ⟨hsurj ψ₂ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), SimpleGraph.isHom_toUniformHypergraph_iff.mpr fun _ _ h ↦ h.2⟩
  refine ⟨by decide, by decide, isSurjColorable_iff.mpr ⟨ψ₁, hs₁⟩, ?_, fun huniq ↦ ?_⟩
  · rw [laiCounterexampleGraph_minDegree, Fintype.card_fin]; norm_num
  · rcases homEquiv_iff.mp ((isUniquelySurjColorable_iff.mp huniq).2 ψ₁ ψ₂ hs₁ hs₂) with
      ⟨η, _, hEq⟩
    have h0 := congrFun hEq 0; have h11 := congrFun hEq 11
    simp only [Function.comp_apply] at h0 h11
    rw [show ψ₁ 0 = 0 by decide, show ψ₂ 0 = 0 by decide] at h0
    rw [show ψ₁ 11 = 0 by decide, show ψ₂ 11 = 2 by decide] at h11
    exact absurd (h0.symm.trans h11) (by decide)

private lemma exists_blowup_cycle_graph {k : ℕ} (hk : 2 ≤ k) (w : ℕ → ℕ)
    (hw_pos : ∀ i < 2 * k + 2, 1 ≤ w i) (m : ℕ)
    (hdeg : ∀ a : Fin (2 * k + 2), m ≤ ∑ b ∈ univ.filter (cycleBaseAdj k a), w b.1) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      n = ∑ i : Fin (2 * k + 2), w i.1 ∧ 2 * k + 1 ≤ n ∧
      IsSurjColorable G.toUniformHypergraph
        (SimpleGraph.cycleGraph (2 * k + 1)).toUniformHypergraph ∧
      m ≤ G.minDegree ∧
      ¬ IsUniquelySurjColorable G.toUniformHypergraph
        (SimpleGraph.cycleGraph (2 * k + 1)).toUniformHypergraph := by
  classical
  let n : ℕ := ∑ i : Fin (2 * k + 2), w i.1
  let e : (Σ i : Fin (2 * k + 2), Fin (w i.1)) ≃ Fin n :=
    Fintype.equivFinOfCardEq (by simp [n, Fintype.card_sigma])
  let grp : Fin n → Fin (2 * k + 2) := fun u ↦ (e.symm u).1
  have hgrp_fib : ∀ i : Fin (2 * k + 2),
      #((univ : Finset (Fin n)).filter (fun u ↦ grp u = i)) = w i.1 := fun i ↦ by
    have h_eq : #(univ : Finset (Fin (w i.1))) =
        #((univ : Finset (Fin n)).filter (fun u ↦ grp u = i)) := by
      refine Finset.card_bij (fun j _ ↦ e ⟨i, j⟩)
        (fun j _ ↦ mem_filter.mpr ⟨mem_univ _, by simp [grp]⟩)
        (fun j₁ _ j₂ _ hEq ↦ eq_of_heq (Sigma.mk.inj (e.injective hEq)).2) fun u hu ↦ ?_
      have h1 : (e.symm u).1 = i := (mem_filter.mp hu).2
      generalize hpu : e.symm u = p at h1; rcases p with ⟨i', j⟩; dsimp only at h1; subst h1
      exact ⟨j, mem_univ _, by rw [← hpu, e.apply_symm_apply]⟩
    simpa [Fintype.card_fin] using h_eq.symm
  have hgrp_ne : ∀ i : Fin (2 * k + 2), ∃ u : Fin n, grp u = i := fun i ↦ by
    have hpos : ((univ : Finset (Fin n)).filter (fun u ↦ grp u = i)).Nonempty :=
      Finset.card_pos.mp (by rw [hgrp_fib i]; exact hw_pos i.1 i.2)
    rcases hpos with ⟨u, hu⟩; exact ⟨u, (mem_filter.mp hu).2⟩
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ cycleBaseAdj k (grp u) (grp v)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩, loopless := ⟨fun _ h ↦ h.1.ne rfl⟩ }
  let decG : DecidableRel G.Adj := Classical.decRel G.Adj
  have hn_ge : 2 * k + 1 ≤ n := by
    have hle : ∑ _i : Fin (2 * k + 2), 1 ≤ ∑ i : Fin (2 * k + 2), w i.1 :=
      sum_le_sum fun i _ ↦ hw_pos i.1 i.2
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle; omega
  let ψ₁ : Fin n → Fin (2 * k + 1) := fun u ↦ (cycleBasePt k (grp u)).1
  let ψ₂ : Fin n → Fin (2 * k + 1) := fun u ↦ (cycleBasePt k (grp u)).2
  have hs₁ : IsSurjHom G.toUniformHypergraph
      (SimpleGraph.cycleGraph (2 * k + 1)).toUniformHypergraph ψ₁ :=
    isSurjHom_iff.mpr ⟨fun c ↦ let ⟨u, hu⟩ := hgrp_ne ⟨c.1, by omega⟩
      ⟨u, by simp only [ψ₁, hu, cycleBasePt_lt (k := k) (a := ⟨c.1, by omega⟩) c.2]⟩,
      SimpleGraph.isHom_toUniformHypergraph_iff.mpr fun _ _ huv ↦ huv.1⟩
  have hs₂ : IsSurjHom G.toUniformHypergraph
      (SimpleGraph.cycleGraph (2 * k + 1)).toUniformHypergraph ψ₂ :=
    isSurjHom_iff.mpr ⟨fun c ↦ let ⟨u, hu⟩ := hgrp_ne ⟨c.1, by omega⟩
      ⟨u, by simp only [ψ₂, hu, cycleBasePt_lt (k := k) (a := ⟨c.1, by omega⟩) c.2]⟩,
      SimpleGraph.isHom_toUniformHypergraph_iff.mpr fun _ _ huv ↦ huv.2⟩
  have hG_deg : ∀ u : Fin n, m ≤ G.degree u := fun u ↦ by
    let N := (univ : Finset (Fin (2 * k + 2))).filter (cycleBaseAdj k (grp u))
    have hsub : G.neighborFinset u = N.biUnion (fun i ↦ univ.filter (fun v : Fin n ↦ grp v = i)) :=
      by ext v; simp only [SimpleGraph.mem_neighborFinset, mem_biUnion, mem_filter, mem_univ,
           true_and, N, G]; exact ⟨fun h ↦ ⟨grp v, h, rfl⟩, fun ⟨i, hi, hvi⟩ ↦ hvi ▸ hi⟩
    have hdisj : (N : Set (Fin (2 * k + 2))).PairwiseDisjoint
        (fun i ↦ univ.filter (fun v : Fin n ↦ grp v = i)) := fun i _ j _ hij ↦
      disjoint_left.mpr fun v hvi hvj ↦
        hij ((mem_filter.mp hvi).2.symm.trans (mem_filter.mp hvj).2)
    rw [← G.card_neighborFinset_eq_degree, hsub, card_biUnion hdisj,
      sum_congr rfl fun i _ ↦ hgrp_fib i]; exact hdeg (grp u)
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  refine ⟨n, G, decG, rfl, hn_ge, isSurjColorable_iff.mpr ⟨ψ₁, hs₁⟩,
    G.le_minDegree_of_forall_le_degree m hG_deg, fun huniq ↦ ?_⟩
  rcases homEquiv_iff.mp ((isUniquelySurjColorable_iff.mp huniq).2 ψ₁ ψ₂ hs₁ hs₂) with ⟨η, _, hEq⟩
  rcases hgrp_ne 0 with ⟨u₀, hu₀⟩; rcases hgrp_ne (Fin.last (2 * k + 1)) with ⟨u₁, hu₁⟩
  have h0 := congrFun hEq u₀; have h1 := congrFun hEq u₁
  simp only [Function.comp_apply] at h0 h1
  rw [show ψ₁ u₀ = 0 by simp [ψ₁, hu₀, cycleBasePt_lt (k := k) (a := 0) (by simp)],
    show ψ₂ u₀ = 0 by simp [ψ₂, hu₀, cycleBasePt_lt (k := k) (a := 0) (by simp)]] at h0
  rw [show ψ₁ u₁ = 0 by simp [ψ₁, hu₁, cycleBasePt_last (by omega : 1 ≤ k)],
    show ψ₂ u₁ = ⟨2, by omega⟩ by simp [ψ₂, hu₁, cycleBasePt_last (by omega : 1 ≤ k)]] at h1
  have hv := congrArg Fin.val (h0.symm.trans h1); dsimp at hv; omega

private lemma cycleBaseAdj_sum_last {k : ℕ} (hk : 2 ≤ k) (w : ℕ → ℕ) :
    ∑ b ∈ univ.filter (cycleBaseAdj k (Fin.last (2 * k + 1))), w b.1 = w 1 := by
  have hfilt : univ.filter (cycleBaseAdj k (Fin.last (2 * k + 1))) = {⟨1, by omega⟩} := by
    ext b; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    by_cases hb : b.1 < 2 * k + 1
    · rw [show cycleBaseAdj k (Fin.last (2 * k + 1)) b ↔ cycleBaseAdj k b (Fin.last (2 * k + 1))
        from ⟨fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩,
        cycleBaseAdj_lt_last_iff hk hb, Fin.ext_iff]
    · have hb_eq : b = Fin.last (2 * k + 1) := Fin.ext (by have := b.2; simp; omega)
      subst hb_eq; simp only [cycleBaseAdj, SimpleGraph.irrefl, and_self, false_iff]
      intro hEq; have hv := congrArg Fin.val hEq; simp at hv; omega
  rw [hfilt, sum_singleton]

private lemma cycleBaseAdj_sum_one {k : ℕ} (hk : 2 ≤ k) (w : ℕ → ℕ) :
    ∑ b ∈ univ.filter (cycleBaseAdj k ⟨1, by omega⟩), w b.1 = w 0 + w 2 + w (2 * k + 1) := by
  let a0 : Fin (2 * k + 2) := 0; let a2 : Fin (2 * k + 2) := ⟨2, by omega⟩
  let al : Fin (2 * k + 2) := Fin.last (2 * k + 1)
  have hfilt : univ.filter (cycleBaseAdj k ⟨1, by omega⟩) = {a0, a2, al} := by
    ext b; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    by_cases hb : b.1 < 2 * k + 1
    · rw [cycleBaseAdj_lt_lt (by omega : 1 < 2 * k + 1) hb, cycleGraph_adj_iff_zmod (by omega)]
      rw [zmod_fin_cast (by omega : 1 < 2 * k + 1), zmod_fin_cast hb, Nat.cast_one]
      constructor
      · rintro (h | h)
        · left; apply Fin.ext
          have hb0 : ((b.1 : ℕ) : ZMod (2 * k + 1)) = ((0 : ℕ) : ZMod (2 * k + 1)) := by
            rw [Nat.cast_zero]; calc ((b.1 : ℕ) : ZMod (2 * k + 1)) = 1 - (1 - b.1) := by ring
              _ = 0 := by rw [h, sub_self]
          exact (zmod_natCast_eq_val_iff hb (by omega : 0 < 2 * k + 1)).mp hb0
        · right; left; apply Fin.ext
          have hb2 : ((b.1 : ℕ) : ZMod (2 * k + 1)) = ((2 : ℕ) : ZMod (2 * k + 1)) := by
            rw [Nat.cast_ofNat]; calc ((b.1 : ℕ) : ZMod (2 * k + 1)) = 1 - (1 - b.1) := by ring
              _ = 2 := by rw [h]; norm_num
          exact (zmod_natCast_eq_val_iff hb (by omega : 2 < 2 * k + 1)).mp hb2
      · rintro (rfl | rfl | rfl)
        · left; simp [a0]
        · right; simp [a2]; ring
        · exfalso; simp only [al, Fin.val_last] at hb; omega
    · have hbl : b = al := Fin.ext (by have := b.2; simp [al]; omega)
      subst hbl; refine ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ ?_⟩
      exact (cycleBaseAdj_lt_last_iff hk (a := ⟨1, by omega⟩)
        (by change 1 < 2 * k + 1; omega)).mpr rfl
  have h02 : a0 ≠ a2 := fun h ↦ by have hv := congrArg Fin.val h; simp [a0, a2] at hv
  have h0l : a0 ≠ al := fun h ↦ by have hv := congrArg Fin.val h; simp [a0, al] at hv
  have h2l : a2 ≠ al := fun h ↦ by have hv := congrArg Fin.val h; simp [a2, al] at hv
  rw [hfilt, sum_insert (by simp [h02, h0l]), sum_insert (by simp [h2l]), sum_singleton, add_assoc]
  rfl

private lemma cycleBaseAdj_sum_ge_pair {k : ℕ} (hk : 2 ≤ k) (w : ℕ → ℕ)
    {a : Fin (2 * k + 2)} (ha : a.1 < 2 * k + 1) :
    w (if a.1 = 0 then 2 * k else a.1 - 1) + w (if a.1 = 2 * k then 0 else a.1 + 1) ≤
      ∑ b ∈ univ.filter (cycleBaseAdj k a), w b.1 := by
  let prevVal := if a.1 = 0 then 2 * k else a.1 - 1
  let nextVal := if a.1 = 2 * k then 0 else a.1 + 1
  have hp_lt : prevVal < 2 * k + 1 := by dsimp [prevVal]; split_ifs <;> omega
  have hn_lt : nextVal < 2 * k + 1 := by dsimp [nextVal]; split_ifs <;> omega
  let prev : Fin (2 * k + 2) := ⟨prevVal, by omega⟩
  let next : Fin (2 * k + 2) := ⟨nextVal, by omega⟩
  have hne : prev ≠ next := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [prev, next, prevVal, nextVal] at hv
    split_ifs at hv <;> omega
  have hmem_prev : prev ∈ univ.filter (cycleBaseAdj k a) := by
    rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
    rw [cycleBaseAdj_lt_lt ha (by dsimp [prev]; exact hp_lt), cycleGraph_adj_iff_zmod (by omega)]
    left; rw [zmod_fin_cast ha, zmod_fin_cast hp_lt]; dsimp [prev, prevVal]; split_ifs with ha0
    · rw [ha0, Nat.cast_zero, zero_sub]
      calc -((2 * k : ℕ) : ZMod (2 * k + 1)) =
            ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) - ((2 * k : ℕ) : ZMod (2 * k + 1)) := by
              rw [ZMod.natCast_self, zero_sub]
        _ = ((2 * k + 1 - 2 * k : ℕ) : ZMod (2 * k + 1)) := by rw [← Nat.cast_sub (by omega)]
        _ = 1 := by norm_num
    · rw [← Nat.cast_sub (by omega : a.1 - 1 ≤ a.1), show a.1 - (a.1 - 1) = 1 by omega,
        Nat.cast_one]
  have hmem_next : next ∈ univ.filter (cycleBaseAdj k a) := by
    rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
    rw [cycleBaseAdj_lt_lt ha (by dsimp [next]; exact hn_lt), cycleGraph_adj_iff_zmod (by omega)]
    right; rw [zmod_fin_cast ha, zmod_fin_cast hn_lt]; dsimp [next, nextVal]; split_ifs with hal
    · rw [hal, Nat.cast_zero, sub_zero]
      calc ((2 * k : ℕ) : ZMod (2 * k + 1)) =
            ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) - 1 := by rw [Nat.cast_add, Nat.cast_one]; ring
        _ = -1 := by rw [ZMod.natCast_self, zero_sub]
    · rw [Nat.cast_add, Nat.cast_one]; ring
  have hsub : {prev, next} ⊆ univ.filter (cycleBaseAdj k a) := fun x hx ↦
    (mem_insert.mp hx).elim (· ▸ hmem_prev) (fun h ↦ mem_singleton.mp h ▸ hmem_next)
  exact (by rw [sum_pair hne] : w prevVal + w nextVal = ∑ b ∈ {prev, next}, w b.1).trans_le
    (sum_le_sum_of_subset hsub)

private def oddCycleWeight (k m a : ℕ) : ℕ :=
  if a = 0 then 1 else if a = 1 then m else if a = 2 then 1
  else if a ≤ 2 * k then if (a - 3) % 4 = 0 ∨ (a - 3) % 4 = 3 then 1 else m - 1
  else m - 2

private def evenCycleWeight (k m a : ℕ) : ℕ :=
  if a = 0 then 1 else if a = 1 then m
  else if a ≤ 2 * k then
    if (a - 1) % 4 = 0 then 1 else if (a - 1) % 4 = 1 then m - 2
    else if (a - 1) % 4 = 2 then m - 1 else 2
  else 1

private lemma sum_mod4_block (f : ℕ → ℕ) (C : ℕ)
    (h4 : ∀ j, f j + f (j + 1) + f (j + 2) + f (j + 3) = C) (t : ℕ) :
    ∑ j ∈ range (4 * t), f j = t * C := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 4 * (t + 1) = 4 * t + 4 by omega, sum_range_add, ih]
    have h0 := h4 (4 * t)
    simp only [sum_range_succ, sum_range_zero, zero_add, add_zero] at *; linarith

private lemma oddCycleWeight_sum {k m : ℕ} (hodd : Odd k) (hm : 3 ≤ m) :
    ∑ a : Fin (2 * k + 2), oddCycleWeight k m a.1 = (k + 1) * m := by
  rcases hodd with ⟨t, rfl⟩
  let f : ℕ → ℕ := fun j ↦ if j % 4 = 0 ∨ j % 4 = 3 then 1 else m - 1
  have htail := sum_mod4_block f (2 * m) (fun j ↦ by
    dsimp [f]; rcases (by omega : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3) with
      h | h | h | h <;> simp [Nat.add_mod, h] <;> omega) t
  rw [Fin.sum_univ_eq_sum_range (oddCycleWeight (2 * t + 1) m),
    show 2 * (2 * t + 1) + 2 = 3 + 4 * t + 1 by omega, sum_range_succ, sum_range_add]
  have h012 : ∑ i ∈ range 3, oddCycleWeight (2 * t + 1) m i = 1 + m + 1 := by
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
    simp [oddCycleWeight]
  have hmid : ∑ j ∈ range (4 * t), oddCycleWeight (2 * t + 1) m (3 + j) = t * (2 * m) := by
    rw [← htail]; refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj; dsimp [oddCycleWeight, f]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have hlast : oddCycleWeight (2 * t + 1) m (3 + 4 * t) = m - 2 := by
    simp [oddCycleWeight]; split_ifs <;> omega
  rw [h012, hmid, hlast, show 1 + m + 1 + t * (2 * m) + (m - 2) = t * (2 * m) + (1 + m + 1 +
    (m - 2)) by ring, show 1 + m + 1 + (m - 2) = 2 * m by omega]; ring

private lemma evenCycleWeight_sum {k m : ℕ} (hk : 2 ≤ k) (heven : Even k) (hm : 3 ≤ m) :
    ∑ a : Fin (2 * k + 2), evenCycleWeight k m a.1 = (k + 1) * m + 1 := by
  rcases heven with ⟨t, rfl⟩; have ht : 1 ≤ t := by omega
  let f : ℕ → ℕ := fun j ↦
    if j % 4 = 0 then 1 else if j % 4 = 1 then m - 2 else if j % 4 = 2 then m - 1 else 2
  have hblock := sum_mod4_block f (2 * m) (fun j ↦ by
    dsimp [f]; rcases (by omega : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3) with
      h | h | h | h <;> simp [Nat.add_mod, h] <;> omega) t
  rw [Fin.sum_univ_eq_sum_range (evenCycleWeight (t + t) m),
    show 2 * (t + t) + 2 = 2 + (4 * t - 1) + 1 by omega, sum_range_succ, sum_range_add]
  have h01 : ∑ i ∈ range 2, evenCycleWeight (t + t) m i = 1 + m := by
    rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add]; simp [evenCycleWeight]
  have hlast : evenCycleWeight (t + t) m (2 + (4 * t - 1)) = 1 := by
    simp [evenCycleWeight]; split_ifs <;> omega
  have hmid : 1 + ∑ j ∈ range (4 * t - 1), evenCycleWeight (t + t) m (2 + j) = t * (2 * m) := by
    rw [show 4 * t = 1 + (4 * t - 1) by omega, sum_range_add, sum_range_one,
      show f 0 = 1 by simp [f]] at hblock
    rw [← hblock]; congr 1; refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj; dsimp [evenCycleWeight, f]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show 2 + j - 1 = 1 + j by omega]
  rw [h01, hlast, show ∑ j ∈ range (4 * t - 1), evenCycleWeight (t + t) m (2 + j) = t * (2 * m) - 1
    by omega]
  zify [show 1 ≤ t * (2 * m) by nlinarith]; ring

private lemma oddCycleWeight_deg {k m : ℕ} (hk : 2 ≤ k) (hodd : Odd k) (hm : 3 ≤ m)
    (a : Fin (2 * k + 2)) :
    m ≤ ∑ b ∈ univ.filter (cycleBaseAdj k a), oddCycleWeight k m b.1 := by
  rcases hodd with ⟨t, rfl⟩; have ht : 1 ≤ t := by omega
  have hmid : ∀ x, 3 ≤ x → x ≤ 2 * (2 * t + 1) → oddCycleWeight (2 * t + 1) m x =
      if (x - 3) % 4 = 0 ∨ (x - 3) % 4 = 3 then 1 else m - 1 := fun x hx1 hx2 ↦ by
    dsimp [oddCycleWeight]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hx2]
  by_cases ha_last : a = Fin.last (2 * (2 * t + 1) + 1)
  · rw [ha_last, cycleBaseAdj_sum_last hk]; simp [oddCycleWeight]
  · have ha_lt : a.1 < 2 * (2 * t + 1) + 1 := by
      have := a.2; by_contra hge; exact ha_last (Fin.ext (by simp; omega))
    by_cases ha1 : a.1 = 1
    · rw [show a = ⟨1, by omega⟩ from Fin.ext ha1, cycleBaseAdj_sum_one hk,
        show oddCycleWeight (2 * t + 1) m 0 = 1 from rfl,
        show oddCycleWeight (2 * t + 1) m 2 = 1 from rfl,
        show oddCycleWeight (2 * t + 1) m (2 * (2 * t + 1) + 1) = m - 2 by simp [oddCycleWeight]]
      omega
    · refine le_trans ?_ (cycleBaseAdj_sum_ge_pair hk (oddCycleWeight (2 * t + 1) m) ha_lt)
      by_cases ha0 : a.1 = 0
      · rw [ha0, ite_eq_left rfl, ite_eq_right (by omega : ¬ (0 : ℕ) = 2 * (2 * t + 1)),
          show oddCycleWeight (2 * t + 1) m 1 = m from rfl]; omega
      · by_cases ha2 : a.1 = 2
        · rw [ha2, ite_eq_right (by omega), ite_eq_right (by omega),
            show oddCycleWeight (2 * t + 1) m 1 = m from rfl]; omega
        · by_cases ha3 : a.1 = 3
          · rw [ite_eq_right ha0, ite_eq_right (by omega), ha3,
              show oddCycleWeight (2 * t + 1) m 2 = 1 from rfl,
              hmid 4 (by omega) (by omega), ite_eq_right (by decide)]; omega
          · by_cases halast' : a.1 = 2 * (2 * t + 1)
            · rw [ite_eq_right ha0, ite_eq_left halast',
                show oddCycleWeight (2 * t + 1) m 0 = 1 from rfl,
                hmid (a.1 - 1) (by omega) (by omega), ite_eq_right (by omega)]; omega
            · rw [ite_eq_right ha0, ite_eq_right halast',
                hmid (a.1 - 1) (by omega) (by omega), hmid (a.1 + 1) (by omega) (by omega)]
              have hr : (a.1 - 3) % 4 = 0 ∨ (a.1 - 3) % 4 = 1 ∨
                  (a.1 - 3) % 4 = 2 ∨ (a.1 - 3) % 4 = 3 := by omega
              rcases hr with hr | hr | hr | hr
              · rw [ite_eq_left (Or.inr (by omega)), ite_eq_right (by omega)]; omega
              · rw [ite_eq_left (Or.inl (by omega)), ite_eq_right (by omega)]; omega
              · rw [ite_eq_right (by omega), ite_eq_left (Or.inr (by omega))]; omega
              · rw [ite_eq_right (by omega), ite_eq_left (Or.inl (by omega))]; omega

private lemma evenCycleWeight_deg {k m : ℕ} (hk : 2 ≤ k) (heven : Even k) (hm : 3 ≤ m)
    (a : Fin (2 * k + 2)) :
    m ≤ ∑ b ∈ univ.filter (cycleBaseAdj k a), evenCycleWeight k m b.1 := by
  rcases heven with ⟨t, rfl⟩; have ht : 1 ≤ t := by omega
  have hmid : ∀ x, 2 ≤ x → x ≤ 2 * (t + t) → evenCycleWeight (t + t) m x =
      if (x - 1) % 4 = 0 then 1 else if (x - 1) % 4 = 1 then m - 2
      else if (x - 1) % 4 = 2 then m - 1 else 2 := fun x hx1 hx2 ↦ by
    dsimp [evenCycleWeight]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hx2]
  by_cases ha_last : a = Fin.last (2 * (t + t) + 1)
  · rw [ha_last, cycleBaseAdj_sum_last hk]; simp [evenCycleWeight]
  · have ha_lt : a.1 < 2 * (t + t) + 1 := by
      have := a.2; by_contra hge; exact ha_last (Fin.ext (by simp; omega))
    by_cases ha1 : a.1 = 1
    · rw [show a = ⟨1, by omega⟩ from Fin.ext ha1, cycleBaseAdj_sum_one hk,
        show evenCycleWeight (t + t) m 0 = 1 from rfl,
        show evenCycleWeight (t + t) m 2 = m - 2 by rw [hmid 2 (by omega) (by omega)]; simp,
        show evenCycleWeight (t + t) m (2 * (t + t) + 1) = 1 by simp [evenCycleWeight]; omega]
      omega
    · refine le_trans ?_ (cycleBaseAdj_sum_ge_pair hk (evenCycleWeight (t + t) m) ha_lt)
      by_cases ha0 : a.1 = 0
      · rw [ha0, ite_eq_left rfl, ite_eq_right (by omega : ¬ (0 : ℕ) = 2 * (t + t)),
          show evenCycleWeight (t + t) m 1 = m from rfl]; omega
      · by_cases ha2 : a.1 = 2
        · rw [ha2, ite_eq_right (by omega), ite_eq_right (by omega),
            show evenCycleWeight (t + t) m 1 = m from rfl]; omega
        · by_cases halast' : a.1 = 2 * (t + t)
          · rw [ite_eq_right ha0, ite_eq_left halast',
              show evenCycleWeight (t + t) m 0 = 1 from rfl,
              hmid (a.1 - 1) (by omega) (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
          · rw [ite_eq_right ha0, ite_eq_right halast',
              hmid (a.1 - 1) (by omega) (by omega), hmid (a.1 + 1) (by omega) (by omega)]
            have hr : (a.1 - 1) % 4 = 0 ∨ (a.1 - 1) % 4 = 1 ∨
                (a.1 - 1) % 4 = 2 ∨ (a.1 - 1) % 4 = 3 := by omega
            rcases hr with hr | hr | hr | hr
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_left (by omega)]; omega
            · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_left (by omega)]; omega
            · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega)]; omega
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
                ite_eq_left (by omega)]; omega

/-- **Optimality of $\frac{1}{k+1}$**: for every $k \ge 2$ and $\varepsilon > 0$, there exists
$n \ge 2k + 1$ and a surjectively $C_{2k+1}$-colorable $n$-vertex graph $G$ with
$\delta(G) > (\frac{1}{k+1} - \varepsilon) n$ that is not uniquely surjectively
$C_{2k+1}$-colorable. -/
theorem lai_odd_cycle_optimal {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      2 * k + 1 ≤ n ∧
      IsSurjColorable G.toUniformHypergraph
        (SimpleGraph.cycleGraph (2 * k + 1)).toUniformHypergraph ∧
      (1 / ((k : ℝ) + 1) - ε) * (n : ℝ) < (G.minDegree : ℝ) ∧
      ¬ IsUniquelySurjColorable G.toUniformHypergraph
        (SimpleGraph.cycleGraph (2 * k + 1)).toUniformHypergraph := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (ε * ((k : ℝ) + 1) ^ 2))
  let m : ℕ := max 3 M; have hm3 : 3 ≤ m := le_max_left 3 M
  have hm_real : 1 / (ε * ((k : ℝ) + 1) ^ 2) < (m : ℝ) :=
    lt_of_lt_of_le hM (by exact_mod_cast le_max_right 3 M)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkey_real : ∀ {n : ℕ}, (k + 1) * m ≤ n → n ≤ (k + 1) * m + 1 →
      (1 / ((k : ℝ) + 1) - ε) * (n : ℝ) < (m : ℝ) := fun {n} hn_lo hn_hi ↦ by
    have hn_lo_r : ((k : ℝ) + 1) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lo
    have hn_hi_r : (n : ℝ) ≤ ((k : ℝ) + 1) * (m : ℝ) + 1 := by exact_mod_cast hn_hi
    have h1 : (1 / ((k : ℝ) + 1) - ε) * (n : ℝ) = (n : ℝ) / ((k : ℝ) + 1) - ε * (n : ℝ) := by ring
    have h2 : (n : ℝ) / ((k : ℝ) + 1) ≤ (m : ℝ) + 1 / ((k : ℝ) + 1) := by
      rw [div_le_iff₀ hk1_pos]
      calc (n : ℝ) ≤ ((k : ℝ) + 1) * (m : ℝ) + 1 := hn_hi_r
        _ = ((m : ℝ) + 1 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) := by field_simp
    have hmul : 1 < (m : ℝ) * (ε * ((k : ℝ) + 1) ^ 2) := (div_lt_iff₀ (by positivity)).mp hm_real
    have h3 : 1 / ((k : ℝ) + 1) < ε * ((k : ℝ) + 1) * (m : ℝ) := by
      rw [div_lt_iff₀ hk1_pos]; nlinarith
    have h4 : ε * ((k : ℝ) + 1) * (m : ℝ) ≤ ε * (n : ℝ) := by nlinarith
    linarith
  rcases Nat.even_or_odd k with heven | hodd
  · rcases exists_blowup_cycle_graph hk (evenCycleWeight k m)
        (fun i _ ↦ by dsimp [evenCycleWeight]; split_ifs <;> omega) m
        (evenCycleWeight_deg hk heven hm3) with
      ⟨n, G, inst, hnsum, hn_ge, hsurj, hmindeg, hnot_uniq⟩
    have hn_eq : n = (k + 1) * m + 1 := hnsum.trans (evenCycleWeight_sum hk heven hm3)
    have hlt := hkey_real (n := n) (by rw [hn_eq]; exact Nat.le_succ _) (by rw [hn_eq])
    exact ⟨n, G, inst, hn_ge, hsurj, lt_of_lt_of_le hlt (by exact_mod_cast hmindeg), hnot_uniq⟩
  · rcases exists_blowup_cycle_graph hk (oddCycleWeight k m)
        (fun i _ ↦ by dsimp [oddCycleWeight]; split_ifs <;> omega) m
        (oddCycleWeight_deg hk hodd hm3) with
      ⟨n, G, inst, hnsum, hn_ge, hsurj, hmindeg, hnot_uniq⟩
    have hn_eq : n = (k + 1) * m := hnsum.trans (oddCycleWeight_sum hodd hm3)
    have hlt := hkey_real (n := n) (by rw [hn_eq]) (by rw [hn_eq]; exact Nat.le_succ _)
    exact ⟨n, G, inst, hn_ge, hsurj, lt_of_lt_of_le hlt (by exact_mod_cast hmindeg), hnot_uniq⟩

end CounterexampleAndOptimality

/-! ### 4. Upper bound of $\Phi_{3,3,1}$ -/

section PhiThreeThreeOneUpper

private lemma mem_edges_triple_iff {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {ψ : V → Fin 3} (hψ : H.IsHom (complete 3 (Fin 3)) ψ)
    {c₀ c₁ c₂ : Fin 3} (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc12 : c₁ ≠ c₂)
    {v : V} (hv : ψ v = c₀) {e : Finset V} (he : e ∈ H.incEdges v) :
    ∃ u ∈ fiberFinset ψ c₁, ∃ w ∈ fiberFinset ψ c₂, e = {v, u, w} := by
  rcases mem_incEdges_iff.mp he with ⟨heH, hve⟩
  have himg : e.image ψ = univ := eq_univ_of_card _
    (by rw [card_image_of_injOn (hψ.injOn heH), H.edge_card e heH, Fintype.card_fin])
  rcases mem_image.mp (himg ▸ mem_univ c₁) with ⟨u, hue, hψu⟩
  rcases mem_image.mp (himg ▸ mem_univ c₂) with ⟨w, hwe, hψw⟩
  refine ⟨u, mem_fiberFinset_iff.mpr hψu, w, mem_fiberFinset_iff.mpr hψw, ?_⟩
  have hvu : v ≠ u := fun h ↦ hc01 (hv.symm.trans (h ▸ hψu))
  have hvw : v ≠ w := fun h ↦ hc02 (hv.symm.trans (h ▸ hψw))
  have huw : u ≠ w := fun h ↦ hc12 (hψu.symm.trans (h ▸ hψw))
  have hsub : {v, u, w} ⊆ e := fun z hz ↦
    (mem_insert.mp hz).elim (· ▸ hve) fun h1 ↦
      (mem_insert.mp h1).elim (· ▸ hue) fun h2 ↦ mem_singleton.mp h2 ▸ hwe
  have hcard : #{v, u, w} = 3 := by rw [card_insert_of_notMem (by simp [hvu, hvw]), card_pair huw]
  exact (eq_of_subset_of_card_le hsub (by rw [hcard, H.edge_card e heH])).symm

private lemma triple_injOn_fibers {V : Type*} [Fintype V] [DecidableEq V]
    {ψ : V → Fin 3} {c₀ c₁ c₂ : Fin 3} (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc12 : c₁ ≠ c₂)
    {v : V} (hv : ψ v = c₀) :
    Set.InjOn (fun p : V × V ↦ ({v, p.1, p.2} : Finset V))
      (fiberFinset ψ c₁ ×ˢ fiberFinset ψ c₂) := fun p hp q hq hEq ↦ by
  simp only [Set.mem_prod, mem_coe, mem_fiberFinset_iff] at hp hq; dsimp only at hEq
  have hp1_mem : p.1 ∈ ({v, q.1, q.2} : Finset V) := by rw [← hEq]; simp
  have hp2_mem : p.2 ∈ ({v, q.1, q.2} : Finset V) := by rw [← hEq]; simp
  have h1 : p.1 = q.1 := (mem_insert.mp hp1_mem).elim
    (fun h ↦ absurd (hp.1.symm.trans (h ▸ hv)) hc01.symm) fun h ↦
    (mem_insert.mp h).elim id fun h' ↦ by
      rw [mem_singleton.mp h'] at hp; exact absurd (hp.1.symm.trans hq.2) hc12
  have h2 : p.2 = q.2 := (mem_insert.mp hp2_mem).elim
    (fun h ↦ absurd (hp.2.symm.trans (h ▸ hv)) hc02.symm) fun h ↦
    (mem_insert.mp h).elim (fun h' ↦ by rw [h'] at hp; exact absurd (hq.1.symm.trans hp.2) hc12)
      mem_singleton.mp
  exact Prod.ext h1 h2

private lemma degree_eq_card_filter_fibers {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {ψ : V → Fin 3} (hψ : H.IsHom (complete 3 (Fin 3)) ψ)
    {c₀ c₁ c₂ : Fin 3} (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc12 : c₁ ≠ c₂)
    {v : V} (hv : ψ v = c₀) :
    H.degree v =
      #((fiberFinset ψ c₁ ×ˢ fiberFinset ψ c₂).filter (fun p ↦ {v, p.1, p.2} ∈ H.edges)) := by
  let S := (fiberFinset ψ c₁ ×ˢ fiberFinset ψ c₂).filter (fun p ↦ {v, p.1, p.2} ∈ H.edges)
  have heq : H.incEdges v = S.image (fun p : V × V ↦ ({v, p.1, p.2} : Finset V)) := by
    ext e; simp only [mem_incEdges_iff, mem_image, mem_filter, mem_product, S]
    constructor
    · intro he; rw [← mem_incEdges_iff] at he
      rcases mem_edges_triple_iff hψ hc01 hc02 hc12 hv he with ⟨u, hu, w, hw, he_eq⟩
      exact ⟨(u, w), ⟨⟨hu, hw⟩, he_eq ▸ (mem_incEdges_iff.mp he).1⟩, he_eq.symm⟩
    · rintro ⟨⟨u, w⟩, ⟨_, heH⟩, rfl⟩; exact ⟨heH, mem_insert_self v _⟩
  rw [degree_def, heq, card_image_of_injOn]
  have hinj := triple_injOn_fibers hc01 hc02 hc12 hv; rw [← coe_product] at hinj
  exact hinj.mono (coe_subset.mpr (filter_subset _ _))

private lemma exists_perm_sorted_fibers {V : Type*} [Fintype V] (φ : V → Fin 3) :
    ∃ σ : Equiv.Perm (Fin 3),
      #(fiberFinset (σ ∘ φ) 2) ≤ #(fiberFinset (σ ∘ φ) 1) ∧
        #(fiberFinset (σ ∘ φ) 1) ≤ #(fiberFinset (σ ∘ φ) 0) := by
  have hfib : ∀ (ψ : V → Fin 3) (a b c : Fin 3),
      #(fiberFinset (Equiv.swap a b ∘ ψ) c) = #(fiberFinset ψ (Equiv.swap a b c)) := fun ψ a b c ↦
    congrArg card (by
      ext v; simp only [mem_fiberFinset_iff, Function.comp_apply]
      rw [← Equiv.eq_symm_apply (Equiv.swap a b), Equiv.symm_swap, eq_comm])
  let s1 := if #(fiberFinset φ 0) < #(fiberFinset φ 1) then Equiv.swap (0 : Fin 3) 1 else 1
  let φ₁ := s1 ∘ φ
  have h10 : #(fiberFinset φ₁ 1) ≤ #(fiberFinset φ₁ 0) := by
    dsimp [φ₁, s1]; split_ifs with h
    · rw [hfib, hfib]; simpa using h.le
    · exact not_lt.mp h
  let s2 := if #(fiberFinset φ₁ 0) < #(fiberFinset φ₁ 2) then Equiv.swap (0 : Fin 3) 2 else 1
  let φ₂ := s2 ∘ φ₁
  have h20 : #(fiberFinset φ₂ 1) ≤ #(fiberFinset φ₂ 0) ∧
      #(fiberFinset φ₂ 2) ≤ #(fiberFinset φ₂ 0) := by
    dsimp [φ₂, s2]; split_ifs with h
    · rw [hfib, hfib, hfib]; simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)]
      exact ⟨h10.trans h.le, h.le⟩
    · exact ⟨h10, not_lt.mp h⟩
  let s3 := if #(fiberFinset φ₂ 1) < #(fiberFinset φ₂ 2) then Equiv.swap (1 : Fin 3) 2 else 1
  refine ⟨s3 * s2 * s1, ?_, ?_⟩
  · change #(fiberFinset (s3 ∘ φ₂) 2) ≤ #(fiberFinset (s3 ∘ φ₂) 1)
    dsimp [s3]; split_ifs with h
    · rw [hfib, hfib]; simpa using h.le
    · exact not_lt.mp h
  · change #(fiberFinset (s3 ∘ φ₂) 1) ≤ #(fiberFinset (s3 ∘ φ₂) 0)
    dsimp [s3]; split_ifs with h
    · rw [hfib, hfib]; simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne
        (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)]; exact h20.2
    · exact h20.1

private def maxFiber {V : Type*} [Fintype V] (ψ : V → Fin 3) : ℕ :=
  (univ.image (fun c : Fin 3 ↦ #(fiberFinset ψ c))).max' (univ_nonempty.image _)

private lemma le_maxFiber {V : Type*} [Fintype V] (ψ : V → Fin 3) (c : Fin 3) :
    #(fiberFinset ψ c) ≤ maxFiber ψ := by
  dsimp [maxFiber]
  exact le_max' (univ.image fun c : Fin 3 ↦ #(fiberFinset ψ c)) _ (mem_image_of_mem _ (mem_univ c))

private lemma maxFiber_comp_perm {V : Type*} [Fintype V] (ψ : V → Fin 3)
    (σ : Equiv.Perm (Fin 3)) : maxFiber (σ ∘ ψ) = maxFiber ψ := by
  dsimp [maxFiber]; congr 1; ext m; simp only [mem_image, mem_univ, true_and]; constructor
  · rintro ⟨c, rfl⟩; refine ⟨σ.symm c, congrArg card ?_⟩
    ext v; simp [mem_fiberFinset_iff, Equiv.eq_symm_apply]
  · rintro ⟨c, rfl⟩; refine ⟨σ c, congrArg card ?_⟩; ext v; simp [mem_fiberFinset_iff]

private lemma card_fiber_sum_three {V : Type*} [Fintype V] (ψ : V → Fin 3) :
    #(fiberFinset ψ 0) + #(fiberFinset ψ 1) + #(fiberFinset ψ 2) = Fintype.card V := by
  classical
  have hdisj : ((univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
      (fun c ↦ fiberFinset ψ c) := fun (a : Fin 3) _ (b : Fin 3) _ hab ↦
    disjoint_left.mpr fun v hva hvb ↦
      hab ((mem_fiberFinset_iff.mp hva).symm.trans (mem_fiberFinset_iff.mp hvb))
  have hunion : (univ : Finset (Fin 3)).biUnion (fun c ↦ fiberFinset ψ c) = univ := by
    ext v; simp [mem_biUnion, mem_fiberFinset_iff]
  have hsum : ∑ c : Fin 3, #(fiberFinset ψ c) = Fintype.card V := by
    rw [← card_biUnion (s := (univ : Finset (Fin 3))) hdisj, hunion, card_univ]
  rw [show (univ : Finset (Fin 3)) = {0, 1, 2} by decide, sum_insert (by decide),
    sum_insert (by decide), sum_singleton, ← add_assoc] at hsum; exact hsum

private lemma fin3_eq_of_ne_pair (x y z w : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hwy : w ≠ y) (hwz : w ≠ z) : w = x := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;> simp_all

private lemma fin3_eq_of_ne_zero_ne_flip (j c : Fin 3) (hj : j ≠ 0) (hc0 : c ≠ 0)
    (hcf : c ≠ if j = 1 then 2 else 1) : c = j := by fin_cases j <;> fin_cases c <;> simp_all

private lemma fin3_pair_cases (a b : Fin 3) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by fin_cases a <;> fin_cases b <;> simp_all

private lemma fin3_swap_bij (i j : Fin 3) (hi : i ≠ 0) (hj : j ≠ 0) :
    Function.Bijective (fun c : Fin 3 ↦
      if c = 0 then (0 : Fin 3) else if c = i then (if j = 1 then 2 else 1) else j) := by
  rw [Fintype.bijective_iff_surjective_and_card]; refine ⟨fun y ↦ ?_, rfl⟩
  exact (by decide : ∀ i j : Fin 3, i ≠ 0 → j ≠ 0 → ∀ y : Fin 3, ∃ c : Fin 3,
    (if c = 0 then (0 : Fin 3) else if c = i then (if j = 1 then 2 else 1) else j) = y)
    i j hi hj y

private lemma phi331_real_contradiction {n n0 δ n11 n12 n21 n22 : ℝ}
    (hn_pos : 0 < n) (hn0_pos : 0 < n0) (hn0_le_n : n0 ≤ n) (hn_le_3n0 : n ≤ 3 * n0)
    (hsum : n11 + n12 + n21 + n22 = n - n0)
    (h11 : δ ≤ n0 * n11) (h12 : δ ≤ n0 * n12) (h21 : δ ≤ n0 * n21) (h22 : δ ≤ n0 * n22)
    (hV0 : δ ≤ n11 * n22 + n12 * n21)
    (h16δ : 16 * δ ≤ n ^ 2) (hdeg : n ^ 2 / 18 < δ) : False := by
  let u := (n11 + n22) / 2; let w := (n12 + n21) / 2; let A := (n - n0) / 2
  have huw_sum : u + w = A := by dsimp [u, w, A]; linarith
  have hδ_uw : δ ≤ u ^ 2 + w ^ 2 := by
    have ha : n11 * n22 ≤ u ^ 2 := by dsimp [u]; nlinarith [sq_nonneg (n11 - n22)]
    have hb : n12 * n21 ≤ w ^ 2 := by dsimp [w]; nlinarith [sq_nonneg (n12 - n21)]
    linarith
  let x := min u w
  have hx_eq : u ^ 2 + w ^ 2 = x ^ 2 + (A - x) ^ 2 := by
    rcases le_total u w with huw | hwu
    · rw [show x = u from min_eq_left huw, show A - u = w by linarith]
    · rw [show x = w from min_eq_right hwu, show A - w = u by linarith, add_comm]
  have hx_lo : δ / n0 ≤ x := by
    rw [le_min_iff, div_le_iff₀ hn0_pos, div_le_iff₀ hn0_pos]
    exact ⟨by dsimp [u]; nlinarith, by dsimp [w]; nlinarith⟩
  have hx_hi : x ≤ A / 2 := by linarith [min_le_left u w, min_le_right u w]
  have hquad_mono : x ^ 2 + (A - x) ^ 2 ≤ (δ / n0) ^ 2 + (A - δ / n0) ^ 2 := by
    have hdiff : (δ / n0) ^ 2 + (A - δ / n0) ^ 2 - (x ^ 2 + (A - x) ^ 2) =
        2 * (x - δ / n0) * (A - x - δ / n0) := by ring
    linarith [mul_nonneg (by linarith : 0 ≤ 2 * (x - δ / n0)) (by linarith : 0 ≤ A - x - δ / n0)]
  have hrearr : 0 ≤ (n - n0) ^ 2 * n0 / 4 + 2 * δ ^ 2 / n0 - n * δ := by
    have h1 : n0 * δ ≤ n0 * ((δ / n0) ^ 2 + (A - δ / n0) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hn0_pos.le
    have hid : n0 * ((δ / n0) ^ 2 + (A - δ / n0) ^ 2) - n0 * δ =
        (n - n0) ^ 2 * n0 / 4 + 2 * δ ^ 2 / n0 - n * δ := by dsimp [A]; field_simp; ring
    linarith
  have hcubic : (n - n0) ^ 2 * n0 / 4 ≤ n ^ 3 / 27 := by
    have hid : n ^ 3 / 27 - (n - n0) ^ 2 * n0 / 4 = (3 * n0 - n) ^ 2 * (4 * n - 3 * n0) / 108 := by
      ring
    have h4n : 0 ≤ 4 * n - 3 * n0 := by linarith
    linarith [show 0 ≤ (3 * n0 - n) ^ 2 * (4 * n - 3 * n0) / 108 by positivity]
  have hquad_n : 2 * δ ^ 2 / n0 ≤ 6 * δ ^ 2 / n := by
    have hmul := mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hn0_pos hn_pos).mpr (by linarith) :
      1 / n0 ≤ 3 / n) (by positivity : 0 ≤ 2 * δ ^ 2)
    linarith [show 2 * δ ^ 2 * (1 / n0) = 2 * δ ^ 2 / n0 by ring,
      show 2 * δ ^ 2 * (3 / n) = 6 * δ ^ 2 / n by ring]
  have hid : n ^ 3 / 27 + 6 * δ ^ 2 / n - n * δ = (6 / n) * (δ - n ^ 2 / 18) * (δ - n ^ 2 / 9) := by
    field_simp; ring
  have hprod_neg : (6 / n) * (δ - n ^ 2 / 18) * (δ - n ^ 2 / 9) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (div_pos (by norm_num) hn_pos) (by linarith))
      (by have : 0 < n ^ 2 := sq_pos_of_pos hn_pos; linarith)
  linarith

private lemma not_homEquiv_three_contradiction_ordered {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {H : UniformHypergraph 3 V}
    (hdeg : (Fintype.card V : ℝ) ^ 2 / 18 < (H.minDegree : ℝ))
    {φ ϑ : V → Fin 3} (hφ : H.IsHom (complete 3 (Fin 3)) φ)
    (hϑ : H.IsHom (complete 3 (Fin 3)) ϑ)
    (hnot : ¬ HomEquiv H (complete 3 (Fin 3)) φ ϑ)
    (hmax : maxFiber ϑ ≤ maxFiber φ) : False := by
  obtain ⟨σ₁, hV21, hV10⟩ := exists_perm_sorted_fibers φ
  let φ' : V → Fin 3 := σ₁ ∘ φ
  have hφ' : H.IsHom (complete 3 (Fin 3)) φ' :=
    (isAut_iff.mp (isAut_complete_iff_bijective.mpr σ₁.bijective)).2.comp hφ
  have hnot' : ¬ HomEquiv H (complete 3 (Fin 3)) φ' ϑ := fun heq ↦
    hnot ((homEquiv_complete_iff_exists_perm.mpr ⟨σ₁, fun _ ↦ rfl⟩).trans heq)
  have hmax' : maxFiber ϑ ≤ maxFiber φ' := by rwa [maxFiber_comp_perm]
  let V0 := fiberFinset φ' 0; let V1 := fiberFinset φ' 1; let V2 := fiberFinset φ' 2
  have hV21' : #V2 ≤ #V1 := hV21; have hV10' : #V1 ≤ #V0 := hV10
  have hsum_V : #V0 + #V1 + #V2 = Fintype.card V := card_fiber_sum_three φ'
  have hV0_ge : Fintype.card V ≤ 3 * #V0 := by omega
  have hV0_ne : V0.Nonempty := card_pos.mp (by have := Fintype.card_pos (α := V); omega)
  have hmax_φ' : maxFiber φ' = #V0 := by
    refine le_antisymm ?_ (le_maxFiber φ' 0)
    rw [maxFiber, max'_le_iff]; intro m hm; rcases mem_image.mp hm with ⟨c, _, rfl⟩
    fin_cases c
    · exact le_rfl
    · exact hV10'
    · exact hV21'.trans hV10'
  have hδ_pos : 0 < H.minDegree := by
    by_contra h0; push Not at h0
    have : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 / 18 := by
      have : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos; positivity
    rw [show H.minDegree = 0 by omega, Nat.cast_zero] at hdeg; linarith
  have hclaim44 : ∀ v₁ ∈ V0, ∀ v₂ ∈ V0, v₁ ≠ v₂ →
      ∃ u ∈ V1, ∃ w ∈ V2, {v₁, u, w} ∈ H.edges ∧ {v₂, u, w} ∈ H.edges := by
    intro v₁ hv₁ v₂ hv₂ _; by_contra hno; push Not at hno
    let B₁ := (V1 ×ˢ V2).filter (fun p ↦ {v₁, p.1, p.2} ∈ H.edges)
    let B₂ := (V1 ×ˢ V2).filter (fun p ↦ {v₂, p.1, p.2} ∈ H.edges)
    have hdisj : Disjoint B₁ B₂ := disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      rcases mem_filter.mp hp₁ with ⟨hp12, he₁⟩
      exact hno p.1 (mem_product.mp hp12).1 p.2 (mem_product.mp hp12).2 he₁ (mem_filter.mp hp₂).2
    have h2δ : 2 * H.minDegree ≤ #V1 * #V2 := by
      have hB1 := degree_eq_card_filter_fibers hφ' (c₀ := 0) (c₁ := 1) (c₂ := 2)
        (by decide) (by decide) (by decide) (mem_fiberFinset_iff.mp hv₁)
      have hB2 := degree_eq_card_filter_fibers hφ' (c₀ := 0) (c₁ := 1) (c₂ := 2)
        (by decide) (by decide) (by decide) (mem_fiberFinset_iff.mp hv₂)
      calc 2 * H.minDegree ≤ H.degree v₁ + H.degree v₂ := by
            have := H.minDegree_le_degree v₁; have := H.minDegree_le_degree v₂; omega
        _ = #(B₁ ∪ B₂) := by rw [hB1, hB2, (card_union_of_disjoint hdisj).symm]
        _ ≤ #V1 * #V2 := (card_le_card (union_subset (filter_subset _ _)
            (filter_subset _ _))).trans_eq (card_product V1 V2)
    have h18δ : 18 * (H.minDegree : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
      have hnat : 18 * H.minDegree ≤ 9 * (#V1 * #V2) ∧ 4 * (#V1 * #V2) ≤ (#V1 + #V2) ^ 2 ∧
          3 * (#V1 + #V2) ≤ 2 * Fintype.card V := by
        refine ⟨by omega, ?_, by omega⟩; zify; nlinarith [sq_nonneg ((#V1 : ℤ) - (#V2 : ℤ))]
      have hr1 : (18 * H.minDegree : ℝ) ≤ 9 * (#V1 * #V2 : ℝ) := by exact_mod_cast hnat.1
      have hr2 : (4 : ℝ) * (#V1 * #V2 : ℝ) ≤ ((#V1 : ℝ) + (#V2 : ℝ)) ^ 2 := by
        exact_mod_cast hnat.2.1
      have hr3 : (3 : ℝ) * ((#V1 : ℝ) + (#V2 : ℝ)) ≤ 2 * (Fintype.card V : ℝ) := by
        exact_mod_cast hnat.2.2
      nlinarith
    linarith
  have hconst_V0 : ∀ v₁ ∈ V0, ∀ v₂ ∈ V0, ϑ v₁ = ϑ v₂ := fun v₁ hv₁ v₂ hv₂ ↦ by
    by_cases hEq : v₁ = v₂
    · rw [hEq]
    · rcases hclaim44 v₁ hv₁ v₂ hv₂ hEq with ⟨u, hu, w, hw, he₁, he₂⟩
      have hne : ∀ {a b} {ca cb : Fin 3}, φ' a = ca → φ' b = cb → ca ≠ cb → a ≠ b :=
        fun ha hb hne h ↦ hne (ha.symm.trans (h ▸ hb))
      have hinj1 := hϑ.injOn he₁; have hinj2 := hϑ.injOn he₂
      have m01 := mem_fiberFinset_iff.mp hv₁; have m02 := mem_fiberFinset_iff.mp hv₂
      have mu := mem_fiberFinset_iff.mp hu; have mw := mem_fiberFinset_iff.mp hw
      exact (fin3_eq_of_ne_pair (ϑ v₁) (ϑ u) (ϑ w) (ϑ v₂)
        (fun h ↦ hne m01 mu (by decide) (hinj1 (by simp) (by simp) h))
        (fun h ↦ hne m01 mw (by decide) (hinj1 (by simp) (by simp) h))
        (fun h ↦ hne mu mw (by decide) (hinj1 (by simp) (by simp) h))
        (fun h ↦ hne m02 mu (by decide) (hinj2 (by simp) (by simp) h))
        (fun h ↦ hne m02 mw (by decide) (hinj2 (by simp) (by simp) h))).symm
  rcases hV0_ne with ⟨v₀, hv₀⟩
  let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap (ϑ v₀) 0; let ϑ' : V → Fin 3 := σ₂ ∘ ϑ
  have hϑ' : H.IsHom (complete 3 (Fin 3)) ϑ' :=
    (isAut_iff.mp (isAut_complete_iff_bijective.mpr σ₂.bijective)).2.comp hϑ
  have hnot'' : ¬ HomEquiv H (complete 3 (Fin 3)) φ' ϑ' := fun heq ↦
    hnot' (heq.trans (homEquiv_complete_iff_exists_perm.mpr ⟨σ₂.symm, fun v ↦ by simp [ϑ']⟩))
  have hmax'' : maxFiber ϑ' ≤ #V0 := by rwa [maxFiber_comp_perm, ← hmax_φ']
  have hfib0_eq : fiberFinset ϑ' 0 = V0 := (eq_of_subset_of_card_le (fun v hv ↦ by
    rw [mem_fiberFinset_iff]; dsimp [ϑ', σ₂]; rw [hconst_V0 v hv v₀ hv₀, Equiv.swap_apply_left])
    ((le_maxFiber ϑ' 0).trans hmax'')).symm
  have hϑ0_iff : ∀ v : V, ϑ' v = 0 ↔ φ' v = 0 := fun v ↦ by
    simpa [mem_fiberFinset_iff, V0] using Finset.ext_iff.mp hfib0_eq v
  let flip : Fin 3 → Fin 3 := fun c ↦ if c = 1 then 2 else 1
  have hflip_ne0 : ∀ {c : Fin 3}, c ≠ 0 → flip c ≠ 0 := fun _ ↦ by
    dsimp [flip]; split_ifs <;> decide
  have hflip_ne : ∀ {c : Fin 3}, c ≠ 0 → flip c ≠ c := fun {c} _ ↦ by
    fin_cases c <;> simp_all [flip]
  have hflip_other : ∀ {c d : Fin 3}, c ≠ 0 → d ≠ 0 → d ≠ c → d = flip c := fun {c d} _ _ _ ↦ by
    fin_cases c <;> fin_cases d <;> simp_all [flip]
  have hflip_invol : ∀ {c : Fin 3}, c ≠ 0 → flip (flip c) = c := fun {c} _ ↦ by
    fin_cases c <;> simp_all [flip]
  let Vij : Fin 3 → Fin 3 → Finset V := fun i j ↦ fiberFinset φ' i ∩ fiberFinset ϑ' j
  have hdeg_vij : ∀ {i j : Fin 3}, i ≠ 0 → j ≠ 0 → ∀ u ∈ Vij i j,
      H.minDegree ≤ #V0 * #(Vij (flip i) (flip j)) := by
    intro i j hi hj u hu; rcases mem_inter.mp hu with ⟨hu_i, hu_j⟩
    have hφu : φ' u = i := mem_fiberFinset_iff.mp hu_i
    have hϑu : ϑ' u = j := mem_fiberFinset_iff.mp hu_j
    have hsub : H.incEdges u ⊆
        (V0 ×ˢ Vij (flip i) (flip j)).image (fun p : V × V ↦ ({u, p.1, p.2} : Finset V)) := by
      intro e he
      rcases mem_edges_triple_iff hφ' (c₀ := i) (c₁ := 0) (c₂ := flip i)
          hi (hflip_ne hi).symm (hflip_ne0 hi).symm hφu he with ⟨a, ha, b, hb, rfl⟩
      have hφb : φ' b = flip i := mem_fiberFinset_iff.mp hb
      have hϑa : ϑ' a = 0 := (hϑ0_iff a).mpr (mem_fiberFinset_iff.mp ha)
      have hinjϑ := hϑ'.injOn (mem_incEdges_iff.mp he).1
      have hϑb0 : ϑ' b ≠ 0 := fun h ↦ hflip_ne0 hi
        (hφb.symm.trans ((hinjϑ (by simp) (by simp) (h.trans hϑa.symm)).symm ▸
          mem_fiberFinset_iff.mp ha))
      have hϑbj : ϑ' b ≠ j := fun h ↦ hflip_ne hi
        (hφb.symm.trans ((hinjϑ (by simp) (by simp) (h.trans hϑu.symm)).symm ▸ hφu))
      exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, mem_inter.mpr ⟨hb,
        mem_fiberFinset_iff.mpr (hflip_other hj hϑb0 hϑbj)⟩⟩, rfl⟩
    exact ((H.minDegree_le_degree u).trans_eq (degree_def H u)).trans
      (((card_le_card hsub).trans card_image_le).trans_eq (card_product _ _))
  have hclaim45 : ∀ {i j : Fin 3}, i ≠ 0 → j ≠ 0 → (Vij i j).Nonempty := by
    intro i j hi hj; by_contra h_empty; rw [not_nonempty_iff_eq_empty] at h_empty
    by_cases hother_ne : (Vij (flip i) (flip j)).Nonempty
    · rcases hother_ne with ⟨u, hu⟩
      have hle := hdeg_vij (hflip_ne0 hi) (hflip_ne0 hj) u hu
      rw [hflip_invol hi, hflip_invol hj, h_empty, card_empty, mul_zero] at hle; omega
    · rw [not_nonempty_iff_eq_empty] at hother_ne
      let σ₃ : Fin 3 → Fin 3 := fun c ↦ if c = 0 then 0 else if c = i then flip j else j
      refine hnot'' (homEquiv_complete_iff_exists_perm.mpr
        ⟨Equiv.ofBijective σ₃ (fin3_swap_bij i j hi hj), fun v ↦ ?_⟩)
      dsimp only [Equiv.ofBijective, Function.comp_apply, Equiv.coe_fn_mk, σ₃]
      by_cases hv0' : φ' v = 0
      · rw [ite_eq_left hv0']; exact (hϑ0_iff v).mpr hv0'
      · have hϑne0 : ϑ' v ≠ 0 := fun h ↦ hv0' ((hϑ0_iff v).mp h)
        by_cases hvi : φ' v = i
        · rw [ite_eq_right hv0', ite_eq_left hvi]
          exact hflip_other hj hϑne0 fun h ↦ notMem_empty v (h_empty ▸ mem_inter.mpr
            ⟨mem_fiberFinset_iff.mpr hvi, mem_fiberFinset_iff.mpr h⟩)
        · rw [ite_eq_right hv0', ite_eq_right hvi]
          exact fin3_eq_of_ne_zero_ne_flip j (ϑ' v) hj hϑne0 fun h ↦
            notMem_empty v (hother_ne ▸ mem_inter.mpr
              ⟨mem_fiberFinset_iff.mpr (hflip_other hi hv0' hvi), mem_fiberFinset_iff.mpr h⟩)
  have hlower_vij : ∀ {i j : Fin 3}, i ≠ 0 → j ≠ 0 → H.minDegree ≤ #V0 * #(Vij i j) := by
    intro i j hi hj; rcases hclaim45 (hflip_ne0 hi) (hflip_ne0 hj) with ⟨u, hu⟩
    have hle := hdeg_vij (hflip_ne0 hi) (hflip_ne0 hj) u hu
    rwa [hflip_invol hi, hflip_invol hj] at hle
  have hpart_i : ∀ {i : Fin 3}, i ≠ 0 → #(fiberFinset φ' i) = #(Vij i 1) + #(Vij i 2) := by
    intro i hi
    have hdisj : Disjoint (Vij i 1) (Vij i 2) := disjoint_left.mpr fun v hv1 hv2 ↦
      absurd ((mem_fiberFinset_iff.mp (mem_inter.mp hv1).2).symm.trans
        (mem_fiberFinset_iff.mp (mem_inter.mp hv2).2)) (by decide)
    have hunion : Vij i 1 ∪ Vij i 2 = fiberFinset φ' i := by
      ext v; simp only [mem_union, mem_inter, mem_fiberFinset_iff, Vij]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hv ↦ ?_⟩
      have hϑne : ϑ' v ≠ 0 := fun h ↦ hi (hv.symm.trans ((hϑ0_iff v).mp h))
      generalize hcϑ : ϑ' v = cϑ at hϑne
      fin_cases cϑ
      · exact absurd rfl hϑne
      · exact Or.inl ⟨hv, rfl⟩
      · exact Or.inr ⟨hv, rfl⟩
    rw [← hunion, card_union_of_disjoint hdisj]
  have hV1_sum : #V1 = #(Vij 1 1) + #(Vij 1 2) := hpart_i (by decide)
  have hV2_sum : #V2 = #(Vij 2 1) + #(Vij 2 2) := hpart_i (by decide)
  have h11 := hlower_vij (i := 1) (j := 1) (by decide) (by decide)
  have h12 := hlower_vij (i := 1) (j := 2) (by decide) (by decide)
  have h21 := hlower_vij (i := 2) (j := 1) (by decide) (by decide)
  have h22 := hlower_vij (i := 2) (j := 2) (by decide) (by decide)
  have h16δ : 16 * (H.minDegree : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    have h4δ : 4 * H.minDegree ≤ #V0 * (#V1 + #V2) := by
      calc 4 * H.minDegree ≤ #V0 * #(Vij 1 1) + #V0 * #(Vij 1 2) +
            #V0 * #(Vij 2 1) + #V0 * #(Vij 2 2) := by omega
        _ = #V0 * (#V1 + #V2) := by rw [hV1_sum, hV2_sum]; ring
    exact_mod_cast (by zify at h4δ hsum_V; nlinarith [sq_nonneg ((#V0 : ℤ) - ((#V1 : ℤ) +
      (#V2 : ℤ)))] : 16 * (H.minDegree : ℤ) ≤ (Fintype.card V : ℤ) ^ 2)
  have hV0_bound : H.minDegree ≤ #(Vij 1 1) * #(Vij 2 2) + #(Vij 1 2) * #(Vij 2 1) := by
    have hsub : H.incEdges v₀ ⊆ ((Vij 1 1 ×ˢ Vij 2 2) ∪ (Vij 1 2 ×ˢ Vij 2 1)).image
        (fun p : V × V ↦ ({v₀, p.1, p.2} : Finset V)) := by
      intro e he
      rcases mem_edges_triple_iff hφ' (c₀ := 0) (c₁ := 1) (c₂ := 2)
          (by decide) (by decide) (by decide) (mem_fiberFinset_iff.mp hv₀) he with
        ⟨a, ha, b, hb, rfl⟩
      have hinjϑ := hϑ'.injOn (mem_incEdges_iff.mp he).1
      have hϑv0 : ϑ' v₀ = 0 := (hϑ0_iff v₀).mpr (mem_fiberFinset_iff.mp hv₀)
      have hϑa0 : ϑ' a ≠ 0 := fun h ↦ absurd ((mem_fiberFinset_iff.mp hv₀).symm.trans
        ((hinjϑ (by simp) (by simp) (hϑv0.trans h.symm)) ▸ mem_fiberFinset_iff.mp ha)) (by decide)
      have hϑb0 : ϑ' b ≠ 0 := fun h ↦ absurd ((mem_fiberFinset_iff.mp hv₀).symm.trans
        ((hinjϑ (by simp) (by simp) (hϑv0.trans h.symm)) ▸ mem_fiberFinset_iff.mp hb)) (by decide)
      have hϑab : ϑ' a ≠ ϑ' b := fun h ↦ absurd ((mem_fiberFinset_iff.mp ha).symm.trans
        ((hinjϑ (by simp) (by simp) h) ▸ mem_fiberFinset_iff.mp hb)) (by decide)
      refine mem_image.mpr ⟨(a, b), mem_union.mpr ?_, rfl⟩
      rcases fin3_pair_cases (ϑ' a) (ϑ' b) hϑa0 hϑb0 hϑab with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
      · exact Or.inl (mem_product.mpr ⟨mem_inter.mpr ⟨ha, mem_fiberFinset_iff.mpr ha1⟩,
          mem_inter.mpr ⟨hb, mem_fiberFinset_iff.mpr hb2⟩⟩)
      · exact Or.inr (mem_product.mpr ⟨mem_inter.mpr ⟨ha, mem_fiberFinset_iff.mpr ha2⟩,
          mem_inter.mpr ⟨hb, mem_fiberFinset_iff.mpr hb1⟩⟩)
    calc H.minDegree ≤ #(H.incEdges v₀) := (H.minDegree_le_degree v₀).trans_eq (degree_def H v₀)
      _ ≤ #((Vij 1 1 ×ˢ Vij 2 2) ∪ (Vij 1 2 ×ˢ Vij 2 1)) := (card_le_card hsub).trans card_image_le
      _ ≤ #(Vij 1 1) * #(Vij 2 2) + #(Vij 1 2) * #(Vij 2 1) :=
          (card_union_le _ _).trans (by rw [card_product, card_product])
  have hsum_nij : (#(Vij 1 1) : ℝ) + #(Vij 1 2) + #(Vij 2 1) + #(Vij 2 2) =
      (Fintype.card V : ℝ) - (#V0 : ℝ) := by
    have hr_sum : (#(Vij 1 1) : ℝ) + #(Vij 1 2) + #(Vij 2 1) + #(Vij 2 2) + (#V0 : ℝ) =
        (Fintype.card V : ℝ) := by exact_mod_cast (by omega :
      #(Vij 1 1) + #(Vij 1 2) + #(Vij 2 1) + #(Vij 2 2) + #V0 = Fintype.card V)
    linarith
  exact phi331_real_contradiction (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr (card_pos.mpr ⟨v₀, hv₀⟩))
    (by exact_mod_cast (by omega : #V0 ≤ Fintype.card V)) (by exact_mod_cast hV0_ge)
    hsum_nij (by exact_mod_cast h11) (by exact_mod_cast h12) (by exact_mod_cast h21)
    (by exact_mod_cast h22) (by exact_mod_cast hV0_bound) h16δ hdeg

/-- Every $3$-colorable $3$-uniform hypergraph $H$ on a nonempty finite vertex set $V$ with
$\delta(H) > |V|^2 / 18$ is uniquely $3$-colorable. -/
theorem unique_three_colorable_of_minDegree_gt {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {H : UniformHypergraph 3 V} (hcol : H.IsKPartite 3)
    (hdeg : (Fintype.card V : ℝ) ^ 2 / 18 < (H.minDegree : ℝ)) :
    IsUniquelyKColorable 3 H := by
  refine isUniquelyKColorable_iff.mpr ⟨hcol, fun φ ϑ hφ hϑ ↦ ?_⟩
  by_contra hnot
  rcases le_total (maxFiber ϑ) (maxFiber φ) with hle | hle
  · exact not_homEquiv_three_contradiction_ordered hdeg hφ hϑ hnot hle
  · exact not_homEquiv_three_contradiction_ordered hdeg hϑ hφ (fun heq ↦ hnot heq.symm) hle

/-- **Upper bound of $\Phi_{3,3,1}$**: $\Phi_{3,3,1} \le \frac{1}{18}$. -/
theorem phiIDegree_three_three_one_le : phiIDegree 3 3 1 ≤ (1 : ℝ) / 18 := by
  refine (isLeast_phiIDegree (k := 3) (r := 3) (i := 1) (by decide) (by decide) le_rfl).2 ?_
  rw [mem_iDegreeThresholdSet_iff]; intro n hn H hcol hno hlt
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine unique_three_colorable_of_minDegree_gt hcol ?_
  rw [Fintype.card_fin, ← minPosDegree_one_eq_minDegree (by decide) hno]
  simpa [show (3 - 1 : ℕ) = 2 by decide, div_eq_mul_inv, mul_comm] using hlt

end PhiThreeThreeOneUpper

end Papers.arxiv_2409_01654
