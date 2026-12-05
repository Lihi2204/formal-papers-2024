module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Böhm, Zachary Friggstad, Tobias
   Mömke, Joachim Spoerhase, "Approximating Traveling Salesman Problems Using a Bridge Lemma",
   arXiv:2405.12876, https://arxiv.org/abs/2405.12876. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2405_12876.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-!
# Matching Polytope Cut API, Odd-Set Shrinking, and Gluing

Defines undirected cut predicates on `Sym2 V`, `IsOJoin`, `IsMultigraphPM`, `IsFractionalPM`, and
proves odd-set shrinking (`shrink_isFractionalPM`) and convex-combination gluing along a tight odd
cut (`glue_pm_convex_comb`) for Edmonds's (1965) matching polytope theorem.

## Main definitions

- `sym2CrossesBool`, `sym2InsideBool`: Boolean cut-crossing and interior predicates on `Sym2 V`.
- `IsOJoin`, `sym2CutSum`, `sym2VecCost`, `sym2SetCost`: `O`-join predicate and edge-cost API.
- `IsMultigraphPM`, `IsFractionalPM`: integral and fractional perfect matchings on loopless
  multigraphs.

## Main results

- `shrink_isFractionalPM`: shrinking a tight odd cut preserves membership in the matching polytope.
- `glue_pm_convex_comb`: gluing matching convex combinations across a tight odd cut.
-/

public section

namespace Papers.arxiv_2405_12876

open scoped BigOperators

section Sym2CutAPI

variable {V : Type*} [DecidableEq V]

/-- Mapping a function over an unordered pair `s(a, b)`. -/
private theorem sym2_map_mk {α β : Type*} (f : α → β) (a b : α) :
    Sym2.map f s(a, b) = s(f a, f b) := rfl

/-- Every element of `Sym2 α` is `s(a, b)` for some `a, b : α`. -/
theorem sym2_exists_eq {α : Type*} (s : Sym2 α) : ∃ a b : α, s = s(a, b) := by
  induction s using Sym2.ind with
  | _ a b => exact ⟨a, b, rfl⟩

/-- Boolean test whether an unordered pair `e : Sym2 V` crosses `U : Finset V`. -/
def sym2CrossesBool (U : Finset V) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v ↦ decide (u ∈ U) != decide (v ∈ U),
    fun u v ↦ by by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu, hv]⟩

/-- Boolean test whether both endpoints of `e : Sym2 V` lie in `U : Finset V`. -/
def sym2InsideBool (U : Finset V) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v ↦ decide (u ∈ U) && decide (v ∈ U), fun _ _ ↦ by simp [Bool.and_comm]⟩

theorem sym2CrossesBool_mk (U : Finset V) (u v : V) :
    sym2CrossesBool U s(u, v) = (decide (u ∈ U) != decide (v ∈ U)) := by
  unfold sym2CrossesBool; rfl

theorem sym2InsideBool_mk (U : Finset V) (u v : V) :
    sym2InsideBool U s(u, v) = (decide (u ∈ U) && decide (v ∈ U)) := by
  unfold sym2InsideBool; rfl

theorem sym2CrossesBool_eq_true_iff (U : Finset V) (u v : V) :
    sym2CrossesBool U s(u, v) = true ↔ (u ∈ U ∧ v ∉ U) ∨ (u ∉ U ∧ v ∈ U) := by
  rw [sym2CrossesBool_mk]
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu, hv]

theorem sym2InsideBool_eq_true_iff (U : Finset V) (u v : V) :
    sym2InsideBool U s(u, v) = true ↔ u ∈ U ∧ v ∈ U := by
  rw [sym2InsideBool_mk]
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu, hv]

theorem sym2CrossesBool_compl [Fintype V] (U : Finset V) (e : Sym2 V) :
    sym2CrossesBool (Finset.univ \ U) e = sym2CrossesBool U e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [sym2CrossesBool_mk, sym2CrossesBool_mk]
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu, hv]

theorem sym2CrossesBool_singleton (v : V) {e : Sym2 V} (hnd : ¬ e.IsDiag) :
    sym2CrossesBool {v} e = true ↔ v ∈ e := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
    rw [sym2CrossesBool_eq_true_iff]
    simp only [Finset.mem_singleton, Sym2.mem_iff]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, hab.symm⟩
      · exact Or.inr ⟨hab, rfl⟩

/-- Single-edge handshake identity: for a loopless edge `e`, the number of endpoints of `e` in `U`
equals `2 * inside(U, e) + crosses(U, e)`. -/
private theorem edge_handshake_real (U : Finset V) {e : Sym2 V} (hnd : ¬ e.IsDiag) :
    (∑ v ∈ U, if v ∈ e then (1 : ℝ) else 0) =
      2 * (if sym2InsideBool U e = true then (1 : ℝ) else 0) +
      (if sym2CrossesBool U e = true then (1 : ℝ) else 0) := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
    have hsum : (∑ v ∈ U, if v ∈ s(a, b) then (1 : ℝ) else 0) =
        (if a ∈ U then (1 : ℝ) else 0) + (if b ∈ U then (1 : ℝ) else 0) := by
      have hfilt : U.filter (fun v ↦ v ∈ s(a, b)) =
          (if a ∈ U then {a} else ∅) ∪ (if b ∈ U then {b} else ∅) := by
        ext v
        by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
        · simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_union, ha, hb, ↓reduceIte,
            Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
        · simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_union, ha, hb, ↓reduceIte,
            Finset.mem_singleton, Finset.notMem_empty, or_false]
          exact ⟨fun ⟨hv, h⟩ ↦ h.resolve_right fun hvb ↦ hb (hvb ▸ hv),
            fun hva ↦ ⟨hva ▸ ha, Or.inl hva⟩⟩
        · simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_union, ha, hb, ↓reduceIte,
            Finset.mem_singleton, Finset.notMem_empty, false_or]
          exact ⟨fun ⟨hv, h⟩ ↦ h.resolve_left fun hva ↦ ha (hva ▸ hv),
            fun hvb ↦ ⟨hvb ▸ hb, Or.inr hvb⟩⟩
        · simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_union, ha, hb, ↓reduceIte,
            Finset.notMem_empty, or_self, iff_false, not_and]
          rintro hv (rfl | rfl)
          · exact ha hv
          · exact hb hv
      rw [← Finset.sum_filter, hfilt, Finset.sum_union]
      · by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp [ha, hb]
      · rw [Finset.disjoint_left]
        intro v hv1 hv2
        by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
        · simp only [ha, hb, ↓reduceIte, Finset.mem_singleton] at hv1 hv2
          exact hab (hv1.symm.trans hv2)
        · simp only [hb, ↓reduceIte, Finset.notMem_empty] at hv2
        · simp only [ha, ↓reduceIte, Finset.notMem_empty] at hv1
        · simp only [ha, ↓reduceIte, Finset.notMem_empty] at hv1
    rw [hsum]
    have hins : sym2InsideBool U s(a, b) = true ↔ a ∈ U ∧ b ∈ U :=
      sym2InsideBool_eq_true_iff U a b
    have hcr : sym2CrossesBool U s(a, b) = true ↔ (a ∈ U ∧ b ∉ U) ∨ (a ∉ U ∧ b ∈ U) :=
      sym2CrossesBool_eq_true_iff U a b
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
      simp [ha, hb, hins, hcr]
    norm_num

/-- A loopless edge set `J : Finset (Sym2 V)` is an `O`-join if its odd-degree vertices are
precisely `O`. -/
@[expose] def IsOJoin (O : Finset V) (J : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ J, ¬ e.IsDiag) ∧ ∀ v : V, Odd (J.filter fun e ↦ v ∈ e).card ↔ v ∈ O

/-- Cut sum `y(δ(U))` of a fractional vector `y : Sym2 V → ℝ` over loopless unordered pairs. -/
@[expose] def sym2CutSum [Fintype V] (U : Finset V) (y : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag ∧ sym2CrossesBool U e = true),
    y e

/-- Fractional edge cost `∑_{e loopless} w(e) * y(e)`. -/
@[expose] def sym2VecCost [Fintype V] (w : Sym2 V → ℝ) (y : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag), w e * y e

/-- Cut sum `y(δ(U))` equals the double sum over ordered pairs `(u, v) ∈ U × (V \ U)`. -/
theorem sym2CutSum_eq_sum_prod [Fintype V] (U : Finset V) (y : Sym2 V → ℝ) :
    sym2CutSum U y = ∑ u ∈ U, ∑ v ∈ Finset.univ \ U, y s(u, v) := by
  dsimp only [sym2CutSum]
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_).symm
  · intro p hp
    have hu := (Finset.mem_product.1 hp).1
    have hv := (Finset.mem_sdiff.1 (Finset.mem_product.1 hp).2).2
    have hne : p.1 ≠ p.2 := fun h ↦ hv (h ▸ hu)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [Sym2.mk_isDiag_iff, hne],
      (sym2CrossesBool_eq_true_iff U p.1 p.2).2 (Or.inl ⟨hu, hv⟩)⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    have hv₁ := (Finset.mem_sdiff.1 (Finset.mem_product.1 hp₁).2).2
    have hu₂ := (Finset.mem_product.1 hp₂).1
    rcases Sym2.eq_iff.1 hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact (hv₁ (h2 ▸ hu₂)).elim
  · intro e he
    have hcr := (Finset.mem_filter.1 he).2.2
    obtain ⟨a, b, rfl⟩ := sym2_exists_eq e
    rw [sym2CrossesBool_eq_true_iff] at hcr
    rcases hcr with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨(a, b), Finset.mem_product.2 ⟨ha, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hb⟩⟩, rfl⟩
    · exact ⟨(b, a), Finset.mem_product.2 ⟨hb, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ha⟩⟩,
        Sym2.eq_swap⟩
  · intro _ _; rfl

/-- Twice `sym2VecCost w y` equals the sum over ordered distinct pairs `(u, v)`. -/
theorem two_mul_sym2VecCost_eq_sum [Fintype V] (w y : Sym2 V → ℝ) :
    2 * sym2VecCost w y = ∑ u : V, ∑ v : V, if u = v then 0 else w s(u, v) * y s(u, v) := by
  have hpair : ∑ u : V, ∑ v : V, (if u = v then (0 : ℝ) else w s(u, v) * y s(u, v)) =
      ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2),
        w s(p.1, p.2) * y s(p.1, p.2) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      by_cases h : u = v <;> simp [h]
  rw [hpair]
  dsimp only [sym2VecCost]
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag))
    (g := fun p : V × V ↦ s(p.1, p.2))]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hnd := (Finset.mem_filter.1 he).2
    obtain ⟨a, b, rfl⟩ := sym2_exists_eq e
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
    have hset : ((Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2)).filter
        (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨p₁, p₂⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, Finset.sum_pair (by intro h; exact hab (Prod.mk.inj h).1), Sym2.eq_swap]
    ring
  · intro p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      by simp [Sym2.mk_isDiag_iff, (Finset.mem_filter.1 hp).2]⟩

end Sym2CutAPI

/-- Integral edge-set cost `∑_{e ∈ J} w(e)`. -/
@[expose] def sym2SetCost {V : Type*} (w : Sym2 V → ℝ) (J : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ J, w e

/-- Express `sym2SetCost w J` as a `List.sum` over `J.toList`. -/
theorem sym2SetCost_eq_toList_sum {V : Type*} (w : Sym2 V → ℝ) (J : Finset (Sym2 V)) :
    sym2SetCost w J = (J.toList.map w).sum := by
  dsimp only [sym2SetCost]
  rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList J, Multiset.map_coe, Multiset.sum_coe]

section PerfectMatchingPolytope

/-- A perfect matching in a finite loopless multigraph `(V, E, ends)`. -/
@[expose] def IsMultigraphPM {V E : Type*} [DecidableEq V] (ends : E → Sym2 V)
    (M : Finset E) : Prop :=
  ∀ v : V, (M.filter fun e ↦ v ∈ ends e).card = 1

/-- Membership in Edmonds's perfect matching polytope for a finite loopless multigraph
`(V, E, ends)`. -/
structure IsFractionalPM {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (x : E → ℝ) : Prop where
  /-- Edge weights are nonnegative. -/
  nonneg : ∀ e, 0 ≤ x e
  /-- Incident edge weights sum to `1` at every vertex. -/
  deg_one : ∀ v : V, ∑ e ∈ Finset.univ.filter (fun e ↦ v ∈ ends e), x e = 1
  /-- Every odd-cardinality cut has weight at least `1`. -/
  odd_cut : ∀ U : Finset V, Odd U.card →
    1 ≤ ∑ e ∈ Finset.univ.filter (fun e ↦ sym2CrossesBool U (ends e) = true), x e

/-- Handshake identity for a fractional vector `x : E → ℝ` on a loopless multigraph. -/
theorem multigraph_handshake {V E : Type*} [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} (hloop : ∀ e, ¬ (ends e).IsDiag) (x : E → ℝ) (U : Finset V) :
    (∑ v ∈ U, ∑ e ∈ Finset.univ.filter (fun e ↦ v ∈ ends e), x e) =
      2 * (∑ e ∈ Finset.univ.filter (fun e ↦ sym2InsideBool U (ends e) = true), x e) +
      (∑ e ∈ Finset.univ.filter (fun e ↦ sym2CrossesBool U (ends e) = true), x e) := by
  calc
    (∑ v ∈ U, ∑ e ∈ Finset.univ.filter (fun e ↦ v ∈ ends e), x e)
      = ∑ v ∈ U, ∑ e : E, (if v ∈ ends e then (1 : ℝ) else 0) * x e := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
    _ = ∑ e : E, (∑ v ∈ U, if v ∈ ends e then (1 : ℝ) else 0) * x e := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ ↦ by rw [Finset.sum_mul]
    _ = ∑ e : E, (2 * (if sym2InsideBool U (ends e) = true then (1 : ℝ) else 0) +
          (if sym2CrossesBool U (ends e) = true then (1 : ℝ) else 0)) * x e := by
          refine Finset.sum_congr rfl fun e _ ↦ by rw [edge_handshake_real U (hloop e)]
    _ = 2 * (∑ e : E, if sym2InsideBool U (ends e) = true then x e else 0) +
          (∑ e : E, if sym2CrossesBool U (ends e) = true then x e else 0) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ ↦ by
            split_ifs <;> ring
    _ = _ := by rw [Finset.sum_filter, Finset.sum_filter]

/-- Under unit degree at every vertex, `cut(U) ≥ 1 ↔ inside(U) ≤ (|U| - 1) / 2`. -/
theorem odd_cut_ge_one_iff_inside_le {V E : Type*} [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} (hloop : ∀ e, ¬ (ends e).IsDiag) {x : E → ℝ}
    (hdeg : ∀ v : V, ∑ e ∈ Finset.univ.filter (fun e ↦ v ∈ ends e), x e = 1) (U : Finset V) :
    (1 ≤ ∑ e ∈ Finset.univ.filter (fun e ↦ sym2CrossesBool U (ends e) = true), x e) ↔
      (∑ e ∈ Finset.univ.filter (fun e ↦ sym2InsideBool U (ends e) = true), x e) ≤
        ((U.card : ℝ) - 1) / 2 := by
  have hh := multigraph_handshake hloop x U
  have hL : (∑ v ∈ U, ∑ e ∈ Finset.univ.filter (fun e ↦ v ∈ ends e), x e) = (U.card : ℝ) := by
    simp [hdeg]
  rw [hL] at hh
  constructor <;> intro h <;> linarith

/-- Under unit degree at every vertex, `cut(U) = 1 ↔ inside(U) = (|U| - 1) / 2`. -/
theorem odd_cut_eq_one_iff_inside_eq {V E : Type*} [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} (hloop : ∀ e, ¬ (ends e).IsDiag) {x : E → ℝ}
    (hdeg : ∀ v : V, ∑ e ∈ Finset.univ.filter (fun e ↦ v ∈ ends e), x e = 1) (U : Finset V) :
    (∑ e ∈ Finset.univ.filter (fun e ↦ sym2CrossesBool U (ends e) = true), x e = 1) ↔
      (∑ e ∈ Finset.univ.filter (fun e ↦ sym2InsideBool U (ends e) = true), x e =
        ((U.card : ℝ) - 1) / 2) := by
  have hh := multigraph_handshake hloop x U
  have hL : (∑ v ∈ U, ∑ e ∈ Finset.univ.filter (fun e ↦ v ∈ ends e), x e) = (U.card : ℝ) := by
    simp [hdeg]
  rw [hL] at hh
  constructor <;> intro h <;> linarith

/-- Every fractional perfect matching on `V` forces `Fintype.card V` to be even. -/
theorem even_card_of_isFractionalPM {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} {x : E → ℝ} (hx : IsFractionalPM ends x) : Even (Fintype.card V) := by
  by_contra hnot
  have hodd : Odd (Finset.univ : Finset V).card := by
    simpa [Finset.card_univ] using Nat.not_even_iff_odd.1 hnot
  have h1 := hx.odd_cut Finset.univ hodd
  have h0 : (Finset.univ : Finset E).filter
      (fun e ↦ sym2CrossesBool Finset.univ (ends e) = true) = ∅ := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    induction ends e using Sym2.ind with
    | _ u v => simp [sym2CrossesBool_mk]
  rw [h0, Finset.sum_empty] at h1
  linarith

/-- Contracting a tight odd cut `U` produces a valid fractional perfect matching on the shrunk
multigraph `G / U` with vertex set `Option {v : V // v ∉ U}`. -/
theorem shrink_isFractionalPM {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} (hloop : ∀ e, ¬ (ends e).IsDiag) {x : E → ℝ}
    (hx : IsFractionalPM ends x) {U : Finset V} (hU_odd : Odd U.card)
    (hU_tight : ∑ e ∈ Finset.univ.filter (fun e ↦ sym2CrossesBool U (ends e) = true), x e = 1) :
    let V₁ := Option { v : V // v ∉ U }
    let E₁ := { e : E // sym2InsideBool U (ends e) = false }
    let φ : V → V₁ := fun v ↦ if hv : v ∈ U then none else some ⟨v, hv⟩
    let ends₁ : E₁ → Sym2 V₁ := fun e ↦ (ends e.1).map φ
    (∀ e, ¬ (ends₁ e).IsDiag) ∧ IsFractionalPM ends₁ (fun e ↦ x e.1) := by
  intro V₁ E₁ φ ends₁
  have hloop₁ : ∀ e : E₁, ¬ (ends₁ e).IsDiag := by
    intro ⟨e, he⟩
    have hnd := hloop e
    obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
    dsimp only [ends₁]
    rw [hab_eq] at he hnd ⊢
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
    rw [sym2_map_mk, Sym2.mk_isDiag_iff]
    intro hφ
    dsimp only [φ] at hφ
    split_ifs at hφ with ha hb
    · rw [sym2InsideBool_mk] at he; simp [ha, hb] at he
    · exact hab (congrArg Subtype.val (Option.some.inj hφ))
  refine ⟨hloop₁, fun e ↦ hx.nonneg e.1, ?_, ?_⟩
  · intro v₁
    cases v₁ with
    | none =>
      have hbij : ∑ e ∈ (Finset.univ : Finset E₁).filter (fun e ↦ none ∈ ends₁ e), x e.1 =
          ∑ e ∈ (Finset.univ : Finset E).filter (fun e ↦ sym2CrossesBool U (ends e) = true),
            x e := by
        refine Finset.sum_bij (fun e _ ↦ e.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
        · intro ⟨e, he⟩ hmem
          have hnone : none ∈ (ends e).map φ := (Finset.mem_filter.1 hmem).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
          rw [hab_eq] at he hnone ⊢
          rw [sym2_map_mk, Sym2.mem_iff] at hnone
          rw [sym2InsideBool_mk] at he
          rw [sym2CrossesBool_eq_true_iff]
          by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp [φ, ha, hb] at he hnone ⊢
        · intro e hmem
          have hcr : sym2CrossesBool U (ends e) = true := (Finset.mem_filter.1 hmem).2
          have hnotIn : sym2InsideBool U (ends e) = false := by
            obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
            rw [hab_eq] at hcr ⊢
            rw [sym2CrossesBool_eq_true_iff] at hcr
            rw [sym2InsideBool_mk]
            rcases hcr with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
          refine ⟨⟨e, hnotIn⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
          dsimp only [ends₁]
          rw [hab_eq] at hcr ⊢
          rw [sym2CrossesBool_eq_true_iff] at hcr
          rw [sym2_map_mk, Sym2.mem_iff]
          rcases hcr with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl (by simp [φ, ha])
          · exact Or.inr (by simp [φ, hb])
      rw [hbij, hU_tight]
    | some v =>
      have hbij : ∑ e ∈ (Finset.univ : Finset E₁).filter (fun e ↦ some v ∈ ends₁ e), x e.1 =
          ∑ e ∈ (Finset.univ : Finset E).filter (fun e ↦ v.1 ∈ ends e), x e := by
        refine Finset.sum_bij (fun e _ ↦ e.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
        · intro ⟨e, _⟩ hmem
          have hs : some v ∈ (ends e).map φ := (Finset.mem_filter.1 hmem).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
          rw [hab_eq] at hs ⊢
          rw [sym2_map_mk, Sym2.mem_iff] at hs
          rw [Sym2.mem_iff]
          rcases hs with h | h
          · left; dsimp only [φ] at h
            split_ifs at h
            exact congrArg Subtype.val (Option.some.inj h)
          · right; dsimp only [φ] at h
            split_ifs at h
            exact congrArg Subtype.val (Option.some.inj h)
        · intro e hmem
          have hv : v.1 ∈ ends e := (Finset.mem_filter.1 hmem).2
          have hnotIn : sym2InsideBool U (ends e) = false := by
            obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
            rw [hab_eq] at hv ⊢
            simp only [Sym2.mem_iff] at hv
            rw [sym2InsideBool_mk]
            rcases hv with rfl | rfl <;> simp [v.2]
          refine ⟨⟨e, hnotIn⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
          dsimp only [ends₁]
          rw [hab_eq] at hv ⊢
          rw [sym2_map_mk, Sym2.mem_iff]
          rw [Sym2.mem_iff] at hv
          rcases hv with rfl | rfl
          · exact Or.inl (by simp [φ, v.2])
          · exact Or.inr (by simp [φ, v.2])
      rw [hbij, hx.deg_one v.1]
  · intro S₁ hS₁_odd
    let S : Finset V := Finset.univ.filter fun v ↦ φ v ∈ S₁
    have hS_odd : Odd S.card := by
      have hcard_out : (S.filter fun v ↦ v ∉ U).card = (S₁.erase none).card := by
        refine Finset.card_bij (fun v _ ↦ φ v) ?_ ?_ ?_
        · intro v hv
          obtain ⟨hvS, hvU⟩ := Finset.mem_filter.1 hv
          exact Finset.mem_erase.2 ⟨by simp [φ, hvU], (Finset.mem_filter.1 hvS).2⟩
        · intro v₁ hv₁ v₂ hv₂ hEq
          have h1 := (Finset.mem_filter.1 hv₁).2
          have h2 := (Finset.mem_filter.1 hv₂).2
          simp only [φ, h1, h2, ↓reduceDIte] at hEq
          exact congrArg Subtype.val (Option.some.inj hEq)
        · intro y hy
          obtain ⟨hne, hyS₁⟩ := Finset.mem_erase.1 hy
          cases y with
          | none => exact (hne rfl).elim
          | some w =>
            refine ⟨w.1, Finset.mem_filter.2
              ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [φ, w.2] using hyS₁⟩, w.2⟩,
              by simp [φ, w.2]⟩
      have hdisj : Disjoint (S.filter fun v ↦ v ∈ U) (S.filter fun v ↦ v ∉ U) :=
        Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h2 h1
      have hunion : (S.filter fun v ↦ v ∈ U) ∪ (S.filter fun v ↦ v ∉ U) = S := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hsplit : S.card = (S.filter fun v ↦ v ∈ U).card + (S.filter fun v ↦ v ∉ U).card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      by_cases hnone : none ∈ S₁
      · have hSU : S.filter (fun v ↦ v ∈ U) = U := by
          ext v
          simp only [Finset.mem_filter, S, Finset.mem_univ, true_and]
          constructor
          · exact And.right
          · intro hv; exact ⟨by simp [φ, hv, hnone], hv⟩
        have hS1_eq : (S₁.erase none).card + 1 = S₁.card := by
          have hpos : 0 < S₁.card := Finset.card_pos.2 ⟨none, hnone⟩
          rw [Finset.card_erase_of_mem hnone]; omega
        rw [hsplit, hSU, hcard_out]
        obtain ⟨k₁, hk₁⟩ := hU_odd
        obtain ⟨k₂, hk₂⟩ := hS₁_odd
        refine ⟨k₁ + k₂, ?_⟩
        omega
      · have hSU : S.filter (fun v ↦ v ∈ U) = ∅ := by
          ext v
          simp only [Finset.mem_filter, S, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro h hv; simp [φ, hv, hnone] at h
        rw [hsplit, hSU, Finset.card_empty, zero_add, hcard_out,
          Finset.erase_eq_of_notMem hnone]
        exact hS₁_odd
    have hbij : ∑ e ∈ (Finset.univ : Finset E₁).filter
          (fun e ↦ sym2CrossesBool S₁ (ends₁ e) = true), x e.1 =
        ∑ e ∈ (Finset.univ : Finset E).filter (fun e ↦ sym2CrossesBool S (ends e) = true), x e := by
      refine Finset.sum_bij (fun e _ ↦ e.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
      · intro ⟨e, _⟩ hmem
        have hcr := (Finset.mem_filter.1 hmem).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
        dsimp only [ends₁] at hcr
        rw [hab_eq] at hcr ⊢
        rw [sym2_map_mk, sym2CrossesBool_eq_true_iff] at hcr
        rw [sym2CrossesBool_eq_true_iff]
        simpa [S] using hcr
      · intro e hmem
        have hcr := (Finset.mem_filter.1 hmem).2
        have hnotIn : sym2InsideBool U (ends e) = false := by
          obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
          rw [hab_eq] at hcr ⊢
          rw [sym2CrossesBool_eq_true_iff] at hcr
          rw [sym2InsideBool_mk]
          by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
          · exfalso
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, φ, ha, hb,
              ↓reduceDIte] at hcr
            tauto
          · simp [ha, hb]
          · simp [ha, hb]
          · simp [ha, hb]
        refine ⟨⟨e, hnotIn⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
        dsimp only [ends₁]
        rw [hab_eq] at hcr ⊢
        rw [sym2CrossesBool_eq_true_iff] at hcr
        rw [sym2_map_mk, sym2CrossesBool_eq_true_iff]
        simpa [S] using hcr
    rw [hbij]
    exact hx.odd_cut S hS_odd

/-- Gluing convex combinations of perfect matchings of `G / U` and `G / Uᶜ` along a tight odd cut
`U` yields a convex combination of perfect matchings of `G` with the exact marginal `x`. -/
theorem glue_pm_convex_comb {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {ends : E → Sym2 V} {x : E → ℝ}
    (hx : IsFractionalPM ends x) {U : Finset V}
    (hU_tight : ∑ e ∈ Finset.univ.filter (fun e ↦ sym2CrossesBool U (ends e) = true), x e = 1)
    {q₁ q₂ : ℕ}
    {M₁ : Fin q₁ → Finset { e : E // sym2InsideBool U (ends e) = false }}
    {lam₁ : Fin q₁ → ℝ}
    {M₂ : Fin q₂ → Finset { e : E // sym2InsideBool (Finset.univ \ U) (ends e) = false }}
    {lam₂ : Fin q₂ → ℝ}
    (hM₁ : ∀ i, IsMultigraphPM
      (fun e : { e : E // sym2InsideBool U (ends e) = false } ↦
        (ends e.1).map (fun v : V ↦ (if hv : v ∈ U then none else some ⟨v, hv⟩ :
          Option { v : V // v ∉ U }))) (M₁ i))
    (hlam₁_nn : ∀ i, 0 ≤ lam₁ i)
    (hlam₁_eq : ∀ e : { e : E // sym2InsideBool U (ends e) = false },
      ∑ i ∈ Finset.univ.filter (fun i ↦ e ∈ M₁ i), lam₁ i = x e.1)
    (hM₂ : ∀ j, IsMultigraphPM
      (fun e : { e : E // sym2InsideBool (Finset.univ \ U) (ends e) = false } ↦
        (ends e.1).map (fun v : V ↦ (if hv : v ∈ Finset.univ \ U then none else some ⟨v, hv⟩ :
          Option { v : V // v ∉ Finset.univ \ U }))) (M₂ j))
    (hlam₂_nn : ∀ j, 0 ≤ lam₂ j)
    (hlam₂_eq : ∀ e : { e : E // sym2InsideBool (Finset.univ \ U) (ends e) = false },
      ∑ j ∈ Finset.univ.filter (fun j ↦ e ∈ M₂ j), lam₂ j = x e.1) :
    ∃ (q : ℕ) (M : Fin q → Finset E) (lam : Fin q → ℝ),
      (∀ k, IsMultigraphPM ends (M k)) ∧
      (∀ k, 0 ≤ lam k) ∧ (∑ k : Fin q, lam k = 1) ∧
      (∀ e : E, ∑ k ∈ Finset.univ.filter (fun k ↦ e ∈ M k), lam k = x e) := by
  classical
  let φ₁ : V → Option { v : V // v ∉ U } := fun v ↦ if hv : v ∈ U then none else some ⟨v, hv⟩
  let φ₂ : V → Option { v : V // v ∉ Finset.univ \ U } :=
    fun v ↦ if hv : v ∈ Finset.univ \ U then none else some ⟨v, hv⟩
  -- For every `i`, `M₁ i` has a unique edge `e₁ i` crossing `U`.
  have hcr_iff₁ : ∀ e : { e : E // sym2InsideBool U (ends e) = false },
      none ∈ (ends e.1).map φ₁ ↔ sym2CrossesBool U (ends e.1) = true := by
    intro ⟨e, he⟩
    obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
    rw [hab_eq] at he ⊢
    rw [sym2InsideBool_mk] at he
    rw [sym2_map_mk, Sym2.mem_iff, sym2CrossesBool_eq_true_iff]
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp [φ₁, ha, hb] at he ⊢
  have hcr_iff₂ : ∀ e : { e : E // sym2InsideBool (Finset.univ \ U) (ends e) = false },
      none ∈ (ends e.1).map φ₂ ↔ sym2CrossesBool U (ends e.1) = true := by
    intro ⟨e, he⟩
    rw [← sym2CrossesBool_compl U]
    obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
    rw [hab_eq] at he ⊢
    rw [sym2InsideBool_mk] at he
    rw [sym2_map_mk, Sym2.mem_iff, sym2CrossesBool_eq_true_iff]
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
      simp [φ₂, ha, hb] at he ⊢
  have hex_e₁ : ∀ i : Fin q₁, ∃! e : E,
      ∃ he : sym2InsideBool U (ends e) = false,
        ⟨e, he⟩ ∈ M₁ i ∧ sym2CrossesBool U (ends e) = true := by
    intro i
    obtain ⟨e, he⟩ := Finset.card_eq_one.1 (hM₁ i none)
    refine ⟨e.1, ⟨e.2, ?_, ?_⟩, ?_⟩
    · have hm : e ∈ (M₁ i).filter (fun f ↦ none ∈ (ends f.1).map φ₁) := by rw [he]; simp
      exact (Finset.mem_filter.1 hm).1
    · have hm : e ∈ (M₁ i).filter (fun f ↦ none ∈ (ends f.1).map φ₁) := by rw [he]; simp
      exact (hcr_iff₁ e).1 (Finset.mem_filter.1 hm).2
    · rintro e' ⟨he', hm', hcr'⟩
      have hmem : (⟨e', he'⟩ : { e : E // sym2InsideBool U (ends e) = false }) ∈
          (M₁ i).filter (fun f ↦ none ∈ (ends f.1).map φ₁) :=
        Finset.mem_filter.2 ⟨hm', (hcr_iff₁ ⟨e', he'⟩).2 hcr'⟩
      rw [he, Finset.mem_singleton] at hmem
      exact congrArg Subtype.val hmem
  have hex_e₂ : ∀ j : Fin q₂, ∃! e : E,
      ∃ he : sym2InsideBool (Finset.univ \ U) (ends e) = false,
        ⟨e, he⟩ ∈ M₂ j ∧ sym2CrossesBool U (ends e) = true := by
    intro j
    obtain ⟨e, he⟩ := Finset.card_eq_one.1 (hM₂ j none)
    refine ⟨e.1, ⟨e.2, ?_, ?_⟩, ?_⟩
    · have hm : e ∈ (M₂ j).filter (fun f ↦ none ∈ (ends f.1).map φ₂) := by rw [he]; simp
      exact (Finset.mem_filter.1 hm).1
    · have hm : e ∈ (M₂ j).filter (fun f ↦ none ∈ (ends f.1).map φ₂) := by rw [he]; simp
      exact (hcr_iff₂ e).1 (Finset.mem_filter.1 hm).2
    · rintro e' ⟨he', hm', hcr'⟩
      have hmem : (⟨e', he'⟩ : { e : E // sym2InsideBool (Finset.univ \ U) (ends e) = false }) ∈
          (M₂ j).filter (fun f ↦ none ∈ (ends f.1).map φ₂) :=
        Finset.mem_filter.2 ⟨hm', (hcr_iff₂ ⟨e', he'⟩).2 hcr'⟩
      rw [he, Finset.mem_singleton] at hmem
      exact congrArg Subtype.val hmem
  let e₁ : Fin q₁ → E := fun i ↦ (hex_e₁ i).choose
  let e₂ : Fin q₂ → E := fun j ↦ (hex_e₂ j).choose
  have he₁_spec : ∀ i, ∃ he, ⟨e₁ i, he⟩ ∈ M₁ i ∧ sym2CrossesBool U (ends (e₁ i)) = true :=
    fun i ↦ (hex_e₁ i).choose_spec.1
  have he₁_uniq : ∀ i e he, ⟨e, he⟩ ∈ M₁ i → sym2CrossesBool U (ends e) = true → e = e₁ i :=
    fun i e he hm hcr ↦ (hex_e₁ i).choose_spec.2 e ⟨he, hm, hcr⟩
  have he₂_spec : ∀ j, ∃ he, ⟨e₂ j, he⟩ ∈ M₂ j ∧ sym2CrossesBool U (ends (e₂ j)) = true :=
    fun j ↦ (hex_e₂ j).choose_spec.1
  have he₂_uniq : ∀ j e he, ⟨e, he⟩ ∈ M₂ j → sym2CrossesBool U (ends e) = true → e = e₂ j :=
    fun j e he hm hcr ↦ (hex_e₂ j).choose_spec.2 e ⟨he, hm, hcr⟩
  -- For each crossing edge `e`, the `lam₁`-sum over `e₁ i = e` equals `x e`, and same for `lam₂`!
  have hsum_e₁ : ∀ e : E, sym2CrossesBool U (ends e) = true →
      ∑ i ∈ Finset.univ.filter (fun i ↦ e₁ i = e), lam₁ i = x e := by
    intro e hcr
    have hnotIn : sym2InsideBool U (ends e) = false := by
      obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
      rw [hab_eq] at hcr ⊢
      rw [sym2CrossesBool_eq_true_iff] at hcr; rw [sym2InsideBool_mk]
      rcases hcr with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
    have hfilt : (Finset.univ : Finset (Fin q₁)).filter (fun i ↦ e₁ i = e) =
        Finset.univ.filter (fun i ↦ (⟨e, hnotIn⟩ : _) ∈ M₁ i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; obtain ⟨he', hm', _⟩ := he₁_spec i; subst h; exact hm'
      · intro hm; exact (he₁_uniq i e hnotIn hm hcr).symm
    rw [hfilt]
    exact hlam₁_eq ⟨e, hnotIn⟩
  have hsum_e₂ : ∀ e : E, sym2CrossesBool U (ends e) = true →
      ∑ j ∈ Finset.univ.filter (fun j ↦ e₂ j = e), lam₂ j = x e := by
    intro e hcr
    have hnotIn : sym2InsideBool (Finset.univ \ U) (ends e) = false := by
      obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
      rw [hab_eq] at hcr ⊢
      rw [sym2CrossesBool_eq_true_iff] at hcr; rw [sym2InsideBool_mk]
      rcases hcr with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
    have hfilt : (Finset.univ : Finset (Fin q₂)).filter (fun j ↦ e₂ j = e) =
        Finset.univ.filter (fun j ↦ (⟨e, hnotIn⟩ : _) ∈ M₂ j) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; obtain ⟨he', hm', _⟩ := he₂_spec j; subst h; exact hm'
      · intro hm; exact (he₂_uniq j e hnotIn hm hcr).symm
    rw [hfilt]
    exact hlam₂_eq ⟨e, hnotIn⟩
  let Mpair : Fin q₁ × Fin q₂ → Finset E :=
    fun p ↦ (M₁ p.1).image Subtype.val ∪ (M₂ p.2).image Subtype.val
  have hMpair_pm : ∀ p : Fin q₁ × Fin q₂, e₁ p.1 = e₂ p.2 → IsMultigraphPM ends (Mpair p) := by
    intro ⟨i, j⟩ heq v
    by_cases hv : v ∈ U
    · have hv_not : v ∉ Finset.univ \ U := by simp [hv]
      have hcard₂ := hM₂ j (some ⟨v, hv_not⟩)
      have hfilt_eq : (Mpair (i, j)).filter (fun e ↦ v ∈ ends e) =
          ((M₂ j).filter (fun f ↦ some ⟨v, hv_not⟩ ∈ (ends f.1).map φ₂)).image Subtype.val := by
        ext e
        simp only [Mpair, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Subtype.exists]
        constructor
        · rintro ⟨(⟨e', he₁, hm₁, hEq'⟩ | ⟨e', he₂, hm₂, hEq'⟩), hve⟩
          · subst e'
            have hcr : sym2CrossesBool U (ends e) = true := by
              obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
              rw [hab_eq] at he₁ hve ⊢
              simp only [Sym2.mem_iff] at hve
              rw [sym2InsideBool_mk] at he₁
              rw [sym2CrossesBool_eq_true_iff]
              rcases hve with rfl | rfl
              · by_cases hb : b ∈ U <;> simp [hv, hb] at he₁ ⊢
              · by_cases ha : a ∈ U <;> simp [hv, ha] at he₁ ⊢
            have he_eq : e = e₂ j := (he₁_uniq i e he₁ hm₁ hcr).trans heq
            obtain ⟨he₂, hm₂, _⟩ := he₂_spec j
            have he₂' : sym2InsideBool (Finset.univ \ U) (ends e) = false := he_eq.symm ▸ he₂
            have hm₂' : (⟨e, he₂'⟩ : { e : E // sym2InsideBool (Finset.univ \ U) (ends e) =
              false }) ∈
                M₂ j := by
              subst he_eq; exact hm₂
            refine ⟨e, he₂', ⟨hm₂', ?_⟩, rfl⟩
            obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
            rw [hab_eq] at hve ⊢
            rw [sym2_map_mk, Sym2.mem_iff]
            rw [Sym2.mem_iff] at hve
            rcases hve with rfl | rfl
            · exact Or.inl (by simp [φ₂, hv])
            · exact Or.inr (by simp [φ₂, hv])
          · subst e'
            refine ⟨e, he₂, ⟨hm₂, ?_⟩, rfl⟩
            obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
            rw [hab_eq] at hve ⊢
            rw [sym2_map_mk, Sym2.mem_iff]
            rw [Sym2.mem_iff] at hve
            rcases hve with rfl | rfl
            · exact Or.inl (by simp [φ₂, hv])
            · exact Or.inr (by simp [φ₂, hv])
        · rintro ⟨e, he₂, ⟨hm₂, hmap⟩, rfl⟩
          refine ⟨Or.inr ⟨e, he₂, hm₂, rfl⟩, ?_⟩
          obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
          rw [hab_eq] at hmap ⊢
          rw [sym2_map_mk, Sym2.mem_iff] at hmap
          rw [Sym2.mem_iff]
          rcases hmap with h | h
          · left; dsimp only [φ₂] at h; split_ifs at h
            exact congrArg Subtype.val (Option.some.inj h)
          · right; dsimp only [φ₂] at h; split_ifs at h
            exact congrArg Subtype.val (Option.some.inj h)
      rw [hfilt_eq, Finset.card_image_of_injective _ Subtype.val_injective, hcard₂]
    · have hcard₁ := hM₁ i (some ⟨v, hv⟩)
      have hfilt_eq : (Mpair (i, j)).filter (fun e ↦ v ∈ ends e) =
          ((M₁ i).filter (fun f ↦ some ⟨v, hv⟩ ∈ (ends f.1).map φ₁)).image Subtype.val := by
        ext e
        simp only [Mpair, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Subtype.exists]
        constructor
        · rintro ⟨(⟨e', he₁, hm₁, hEq'⟩ | ⟨e', he₂, hm₂, hEq'⟩), hve⟩
          · subst e'
            refine ⟨e, he₁, ⟨hm₁, ?_⟩, rfl⟩
            obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
            rw [hab_eq] at hve ⊢
            rw [sym2_map_mk, Sym2.mem_iff]
            rw [Sym2.mem_iff] at hve
            rcases hve with rfl | rfl
            · exact Or.inl (by simp [φ₁, hv])
            · exact Or.inr (by simp [φ₁, hv])
          · subst e'
            have hcr : sym2CrossesBool U (ends e) = true := by
              obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
              rw [hab_eq] at he₂ hve ⊢
              simp only [Sym2.mem_iff] at hve
              rw [sym2InsideBool_mk] at he₂
              rw [sym2CrossesBool_eq_true_iff]
              rcases hve with rfl | rfl
              · by_cases hb : b ∈ U <;> simp [hv, hb] at he₂ ⊢
              · by_cases ha : a ∈ U <;> simp [hv, ha] at he₂ ⊢
            have he_eq : e = e₁ i := (he₂_uniq j e he₂ hm₂ hcr).trans heq.symm
            obtain ⟨he₁, hm₁, _⟩ := he₁_spec i
            have he₁' : sym2InsideBool U (ends e) = false := he_eq.symm ▸ he₁
            have hm₁' : (⟨e, he₁'⟩ : { e : E // sym2InsideBool U (ends e) = false }) ∈ M₁ i := by
              subst he_eq; exact hm₁
            refine ⟨e, he₁', ⟨hm₁', ?_⟩, rfl⟩
            obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
            rw [hab_eq] at hve ⊢
            rw [sym2_map_mk, Sym2.mem_iff]
            rw [Sym2.mem_iff] at hve
            rcases hve with rfl | rfl
            · exact Or.inl (by simp [φ₁, hv])
            · exact Or.inr (by simp [φ₁, hv])
        · rintro ⟨e, he₁, ⟨hm₁, hmap⟩, rfl⟩
          refine ⟨Or.inl ⟨e, he₁, hm₁, rfl⟩, ?_⟩
          obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
          rw [hab_eq] at hmap ⊢
          rw [sym2_map_mk, Sym2.mem_iff] at hmap
          rw [Sym2.mem_iff]
          rcases hmap with h | h
          · left; dsimp only [φ₁] at h; split_ifs at h
            exact congrArg Subtype.val (Option.some.inj h)
          · right; dsimp only [φ₁] at h; split_ifs at h
            exact congrArg Subtype.val (Option.some.inj h)
      rw [hfilt_eq, Finset.card_image_of_injective _ Subtype.val_injective, hcard₁]
  -- Collect valid pairs `P := {(i, j) | e₁ i = e₂ j ∧ 0 < x (e₁ i)}`!
  let P : Finset (Fin q₁ × Fin q₂) :=
    Finset.univ.filter fun p ↦ e₁ p.1 = e₂ p.2 ∧ 0 < x (e₁ p.1)
  let w : { p : Fin q₁ × Fin q₂ // p ∈ P } → ℝ :=
    fun p ↦ lam₁ p.1.1 * lam₂ p.1.2 / x (e₁ p.1.1)
  have hw_nn : ∀ p, 0 ≤ w p := by
    intro p
    have hpos : 0 < x (e₁ p.1.1) := (Finset.mem_filter.1 p.2).2.2
    exact div_nonneg (mul_nonneg (hlam₁_nn p.1.1) (hlam₂_nn p.1.2)) hpos.le
  -- Helper: for any `i`, summing `w(i, j)` over `j` gives `lam₁ i` (if `0 < x (e₁ i)`) else `0`!
  have hsum_j_of_i : ∀ i : Fin q₁,
      ∑ j ∈ Finset.univ.filter (fun j ↦ (i, j) ∈ P),
        lam₁ i * lam₂ j / x (e₁ i) = if 0 < x (e₁ i) then lam₁ i else 0 := by
    intro i
    by_cases hpos : 0 < x (e₁ i)
    · simp only [hpos, ↓reduceIte]
      have hfilt : (Finset.univ : Finset (Fin q₂)).filter (fun j ↦ (i, j) ∈ P) =
          Finset.univ.filter (fun j ↦ e₂ j = e₁ i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
        constructor
        · rintro ⟨h, _⟩; exact h.symm
        · intro h; exact ⟨h.symm, hpos⟩
      rw [hfilt]
      have hcr : sym2CrossesBool U (ends (e₁ i)) = true := (he₁_spec i).choose_spec.2
      calc
        ∑ j ∈ Finset.univ.filter (fun j ↦ e₂ j = e₁ i), lam₁ i * lam₂ j / x (e₁ i)
          = (lam₁ i / x (e₁ i)) * ∑ j ∈ Finset.univ.filter (fun j ↦ e₂ j = e₁ i), lam₂ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (lam₁ i / x (e₁ i)) * x (e₁ i) := by rw [hsum_e₂ (e₁ i) hcr]
        _ = lam₁ i := div_mul_cancel₀ _ hpos.ne'
    · simp only [hpos, ↓reduceIte]
      have hfilt : (Finset.univ : Finset (Fin q₂)).filter (fun j ↦ (i, j) ∈ P) = ∅ := by
        ext j; simp [P, hpos]
      rw [hfilt, Finset.sum_empty]
  have hsum_i_of_j : ∀ j : Fin q₂,
      ∑ i ∈ Finset.univ.filter (fun i ↦ (i, j) ∈ P),
        lam₁ i * lam₂ j / x (e₁ i) = if 0 < x (e₂ j) then lam₂ j else 0 := by
    intro j
    by_cases hpos : 0 < x (e₂ j)
    · simp only [hpos, ↓reduceIte]
      have hfilt : (Finset.univ : Finset (Fin q₁)).filter (fun i ↦ (i, j) ∈ P) =
          Finset.univ.filter (fun i ↦ e₁ i = e₂ j) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
        constructor
        · rintro ⟨h, _⟩; exact h
        · intro h; exact ⟨h, h ▸ hpos⟩
      rw [hfilt]
      have hcr : sym2CrossesBool U (ends (e₂ j)) = true := (he₂_spec j).choose_spec.2
      calc
        ∑ i ∈ Finset.univ.filter (fun i ↦ e₁ i = e₂ j), lam₁ i * lam₂ j / x (e₁ i)
          = (lam₂ j / x (e₂ j)) * ∑ i ∈ Finset.univ.filter (fun i ↦ e₁ i = e₂ j), lam₁ i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [(Finset.mem_filter.1 hi).2]; ring
        _ = (lam₂ j / x (e₂ j)) * x (e₂ j) := by rw [hsum_e₁ (e₂ j) hcr]
        _ = lam₂ j := div_mul_cancel₀ _ hpos.ne'
    · simp only [hpos, ↓reduceIte]
      have hfilt : (Finset.univ : Finset (Fin q₁)).filter (fun i ↦ (i, j) ∈ P) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Finset.notMem_empty,
          iff_false, not_and]
        intro heq; rw [heq]; exact hpos
      rw [hfilt, Finset.sum_empty]
  -- If `x (e₁ i) = 0`, then `lam₁ i = 0`!
  have hlam₁_zero : ∀ i, ¬ (0 < x (e₁ i)) → lam₁ i = 0 := by
    intro i hnot
    have hx0 : x (e₁ i) = 0 := le_antisymm (not_lt.1 hnot) (hx.nonneg (e₁ i))
    have hcr : sym2CrossesBool U (ends (e₁ i)) = true := (he₁_spec i).choose_spec.2
    have hsum0 : ∑ i' ∈ Finset.univ.filter (fun i' ↦ e₁ i' = e₁ i), lam₁ i' = 0 := by
      rw [hsum_e₁ (e₁ i) hcr, hx0]
    have hle : lam₁ i ≤ ∑ i' ∈ Finset.univ.filter (fun i' ↦ e₁ i' = e₁ i), lam₁ i' :=
      Finset.single_le_sum (f := lam₁) (fun i' _ ↦ hlam₁_nn i')
        (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩)
    linarith [hlam₁_nn i]
  have hlam₂_zero : ∀ j, ¬ (0 < x (e₂ j)) → lam₂ j = 0 := by
    intro j hnot
    have hx0 : x (e₂ j) = 0 := le_antisymm (not_lt.1 hnot) (hx.nonneg (e₂ j))
    have hcr : sym2CrossesBool U (ends (e₂ j)) = true := (he₂_spec j).choose_spec.2
    have hsum0 : ∑ j' ∈ Finset.univ.filter (fun j' ↦ e₂ j' = e₂ j), lam₂ j' = 0 := by
      rw [hsum_e₂ (e₂ j) hcr, hx0]
    have hle : lam₂ j ≤ ∑ j' ∈ Finset.univ.filter (fun j' ↦ e₂ j' = e₂ j), lam₂ j' :=
      Finset.single_le_sum (f := lam₂) (fun j' _ ↦ hlam₂_nn j')
        (Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl⟩)
    linarith [hlam₂_nn j]
  -- Total weight `∑ p ∈ P, w p = 1`!
  have hw_sum : ∑ p : { p : Fin q₁ × Fin q₂ // p ∈ P }, w p = 1 := by
    have h1 : ∑ p : { p : Fin q₁ × Fin q₂ // p ∈ P }, w p =
        ∑ p ∈ P, lam₁ p.1 * lam₂ p.2 / x (e₁ p.1) := by
      rw [← Finset.sum_attach P]; rfl
    rw [h1]
    have h2 : ∑ p ∈ P, lam₁ p.1 * lam₂ p.2 / x (e₁ p.1) =
        ∑ i : Fin q₁, ∑ j ∈ Finset.univ.filter (fun j ↦ (i, j) ∈ P),
          lam₁ i * lam₂ j / x (e₁ i) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ by
        simp [P]
    rw [h2]
    have h3 : (∑ i : Fin q₁, ∑ j ∈ Finset.univ.filter (fun j ↦ (i, j) ∈ P),
        lam₁ i * lam₂ j / x (e₁ i)) = ∑ i : Fin q₁, lam₁ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsum_j_of_i i]
      split_ifs with hpos
      · rfl
      · exact (hlam₁_zero i hpos).symm
    rw [h3]
    have hpart : ∑ i : Fin q₁, lam₁ i =
        ∑ e ∈ Finset.univ.filter (fun e ↦ sym2CrossesBool U (ends e) = true),
          ∑ i ∈ Finset.univ.filter (fun i ↦ e₁ i = e), lam₁ i :=
      (Finset.sum_fiberwise_of_maps_to
        (t := Finset.univ.filter fun e ↦ sym2CrossesBool U (ends e) = true)
        (g := e₁)
        (fun i _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (he₁_spec i).choose_spec.2⟩)
        lam₁).symm
    rw [hpart]
    calc
      ∑ e ∈ Finset.univ.filter (fun e ↦ sym2CrossesBool U (ends e) = true),
          ∑ i ∈ Finset.univ.filter (fun i ↦ e₁ i = e), lam₁ i
        = ∑ e ∈ Finset.univ.filter (fun e ↦ sym2CrossesBool U (ends e) = true), x e :=
            Finset.sum_congr rfl fun e he ↦ hsum_e₁ e (Finset.mem_filter.1 he).2
      _ = 1 := hU_tight
  -- Marginal on every edge `e : E` equals `x e`!
  have hw_marg : ∀ e : E,
      ∑ p ∈ (Finset.univ : Finset { p : Fin q₁ × Fin q₂ // p ∈ P }).filter
        (fun p ↦ e ∈ Mpair p.1), w p = x e := by
    intro e
    have h1 : (∑ p ∈ (Finset.univ : Finset { p : Fin q₁ × Fin q₂ // p ∈ P }).filter
        (fun p ↦ e ∈ Mpair p.1), w p) =
        ∑ p ∈ P.filter (fun p ↦ e ∈ Mpair p), lam₁ p.1 * lam₂ p.2 / x (e₁ p.1) := by
      refine Finset.sum_bij (fun p _ ↦ p.1)
        (fun p hp ↦ Finset.mem_filter.2 ⟨p.2, (Finset.mem_filter.1 hp).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.1 hp).1⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [h1]
    by_cases hInU : sym2InsideBool U (ends e) = true
    · have hnotInC : sym2InsideBool (Finset.univ \ U) (ends e) = false := by
        obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
        rw [hab_eq] at hInU ⊢
        rw [sym2InsideBool_eq_true_iff] at hInU; rw [sym2InsideBool_mk]
        simp [hInU.1, hInU.2]
      have hfilt : P.filter (fun p ↦ e ∈ Mpair p) =
          P.filter (fun p ↦ (⟨e, hnotInC⟩ : _) ∈ M₂ p.2) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Mpair, Finset.mem_union, Finset.mem_image, Subtype.exists]
        constructor
        · rintro ⟨hp, (⟨e', he₁, _, hEq'⟩ | ⟨e', he₂, hm₂, hEq'⟩)⟩
          · subst e'; rw [hInU] at he₁; exact Bool.noConfusion he₁
          · subst e'; exact ⟨hp, hm₂⟩
        · rintro ⟨hp, hm₂⟩; exact ⟨hp, Or.inr ⟨e, hnotInC, hm₂, rfl⟩⟩
      rw [hfilt]
      have hsum_split : ∑ p ∈ P.filter (fun p ↦ (⟨e, hnotInC⟩ : _) ∈ M₂ p.2),
            lam₁ p.1 * lam₂ p.2 / x (e₁ p.1) =
          ∑ j ∈ Finset.univ.filter (fun j ↦ (⟨e, hnotInC⟩ : _) ∈ M₂ j),
            ∑ i ∈ Finset.univ.filter (fun i ↦ (i, j) ∈ P), lam₁ i * lam₂ j / x (e₁ i) := by
        have hP : ∑ p ∈ P.filter (fun p ↦ (⟨e, hnotInC⟩ : _) ∈ M₂ p.2),
              lam₁ p.1 * lam₂ p.2 / x (e₁ p.1) =
            ∑ p : Fin q₁ × Fin q₂,
              if p ∈ P ∧ (⟨e, hnotInC⟩ : _) ∈ M₂ p.2 then
                lam₁ p.1 * lam₂ p.2 / x (e₁ p.1)
              else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext p; simp
        rw [hP, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : (⟨e, hnotInC⟩ : _) ∈ M₂ j
        · simp only [hj, and_true, ↓reduceIte, Finset.sum_filter]
        · simp [hj]
      rw [hsum_split]
      have hsum_j : ∑ j ∈ Finset.univ.filter (fun j ↦ (⟨e, hnotInC⟩ : _) ∈ M₂ j),
            ∑ i ∈ Finset.univ.filter (fun i ↦ (i, j) ∈ P), lam₁ i * lam₂ j / x (e₁ i) =
          ∑ j ∈ Finset.univ.filter (fun j ↦ (⟨e, hnotInC⟩ : _) ∈ M₂ j), lam₂ j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsum_i_of_j j]
        split_ifs with hpos
        · rfl
        · exact (hlam₂_zero j hpos).symm
      rw [hsum_j]
      exact hlam₂_eq ⟨e, hnotInC⟩
    · have hnotInU : sym2InsideBool U (ends e) = false := Bool.eq_false_iff.2 hInU
      have hfilt : P.filter (fun p ↦ e ∈ Mpair p) =
          P.filter (fun p ↦ (⟨e, hnotInU⟩ : _) ∈ M₁ p.1) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Mpair, Finset.mem_union, Finset.mem_image, Subtype.exists]
        constructor
        · rintro ⟨hp, (⟨e', he₁, hm₁, hEq'⟩ | ⟨e', he₂, hm₂, hEq'⟩)⟩
          · subst e'; exact ⟨hp, hm₁⟩
          · subst e'
            have hcr : sym2CrossesBool U (ends e) = true := by
              obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
              rw [hab_eq] at hnotInU he₂ ⊢
              rw [sym2InsideBool_mk] at hnotInU he₂; rw [sym2CrossesBool_eq_true_iff]
              by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp [ha, hb] at hnotInU he₂ ⊢
            have he_eq : e = e₁ i :=
              (he₂_uniq j e he₂ hm₂ hcr).trans (Finset.mem_filter.1 hp).2.1.symm
            obtain ⟨he₁, hm₁, _⟩ := he₁_spec i
            refine ⟨hp, ?_⟩
            subst he_eq; exact hm₁
        · rintro ⟨hp, hm₁⟩; exact ⟨hp, Or.inl ⟨e, hnotInU, hm₁, rfl⟩⟩
      rw [hfilt]
      have hsum_split : ∑ p ∈ P.filter (fun p ↦ (⟨e, hnotInU⟩ : _) ∈ M₁ p.1),
            lam₁ p.1 * lam₂ p.2 / x (e₁ p.1) =
          ∑ i ∈ Finset.univ.filter (fun i ↦ (⟨e, hnotInU⟩ : _) ∈ M₁ i),
            ∑ j ∈ Finset.univ.filter (fun j ↦ (i, j) ∈ P), lam₁ i * lam₂ j / x (e₁ i) := by
        have hP : ∑ p ∈ P.filter (fun p ↦ (⟨e, hnotInU⟩ : _) ∈ M₁ p.1),
              lam₁ p.1 * lam₂ p.2 / x (e₁ p.1) =
            ∑ p : Fin q₁ × Fin q₂,
              if p ∈ P ∧ (⟨e, hnotInU⟩ : _) ∈ M₁ p.1 then
                lam₁ p.1 * lam₂ p.2 / x (e₁ p.1)
              else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext p; simp
        rw [hP, Fintype.sum_prod_type, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : (⟨e, hnotInU⟩ : _) ∈ M₁ i
        · simp only [hi, and_true, ↓reduceIte, Finset.sum_filter]
        · simp [hi]
      rw [hsum_split]
      have hsum_i : ∑ i ∈ Finset.univ.filter (fun i ↦ (⟨e, hnotInU⟩ : _) ∈ M₁ i),
            ∑ j ∈ Finset.univ.filter (fun j ↦ (i, j) ∈ P), lam₁ i * lam₂ j / x (e₁ i) =
          ∑ i ∈ Finset.univ.filter (fun i ↦ (⟨e, hnotInU⟩ : _) ∈ M₁ i), lam₁ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hsum_j_of_i i]
        split_ifs with hpos
        · rfl
        · exact (hlam₁_zero i hpos).symm
      rw [hsum_i]
      exact hlam₁_eq ⟨e, hnotInU⟩
  -- Reindex `{p // p ∈ P}` by `Fin (Fintype.card _)`!
  let ι := { p : Fin q₁ × Fin q₂ // p ∈ P }
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun k ↦ Mpair (eι k).1, fun k ↦ w (eι k),
    fun k ↦ hMpair_pm (eι k).1 (Finset.mem_filter.1 (eι k).2).2.1,
    fun k ↦ hw_nn (eι k),
    by rw [Fintype.sum_equiv eι _ w (fun _ ↦ rfl)]; exact hw_sum,
    fun e ↦ ?_⟩
  rw [← hw_marg e]
  refine Finset.sum_bij (fun k _ ↦ eι k)
    (fun k hk ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2⟩)
    (fun _ _ _ _ h ↦ eι.injective h)
    (fun p hp ↦ ⟨eι.symm p, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      by simpa using (Finset.mem_filter.1 hp).2⟩, eι.apply_symm_apply p⟩)
    (fun _ _ ↦ rfl)


end PerfectMatchingPolytope

end Papers.arxiv_2405_12876
