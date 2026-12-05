module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Podrug, "Horadam cubes",
   arXiv:2410.03193, https://arxiv.org/abs/2410.03193. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03193.Decomposition
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# Edge Counts, Generating Functions, and Binomial Identities for Horadam Cubes

This module formalizes Section 4 of Luka Podrug, *"Horadam cubes"* (`arXiv:2410.03193v1`),
under standard Lean axioms:

* **Edge count carrier and base cases**: `horadamEdgeCount` ($e^{a,b}_n$), exact values at
  $n = 0$ (`horadamEdgeCount_zero`), $n = 1$ (`horadamEdgeCount_one`), and $n = 2$ for $a \ge 1$
  (`horadamEdgeCount_two`), together with the boundary value `horadamEdgeCount_zero_left_two` at
  $a = 0$;
* **Recurrence and generating function**: the second-order recurrence `horadamEdgeCount_add_two`
  (and `horadamEdgeCount_add_two_nat`), the ordinary generating function `horadamEdgePowerSeries`,
  its polynomial-denominator identity `denom_sq_mul_horadamEdgePowerSeries`,
  `horadamEdgePowerSeries_eq_mul_sq`, the rational identity `horadamEdgePowerSeries_rat_eq`, and
  the explicit Table 1 formulas for $n = 1, \dots, 6$;
* **Convolution formula (Theorem 4) and specializations**: `horadamEdgeCount_eq_sum_horadamCount`
  (and `ℕ` version), Fibonacci cubes (`horadamEdgeCount_one_one`), general $a = 1$ cubes
  (`horadamEdgeCount_one_left`, `horadamEdgeCount_one_left_int` via `horadamCountInt`), and
  Jacobsthal cubes (`horadamEdgeCount_one_two` via `jacobsthalSeq`);
* **Binomial edge formula (Theorem 5)**: the alternating binomial representation of
  $s^{a,b}_{n+1} - s^{a,b}_n$ (`horadamCount_succ_sub_eq_sum_choose`) and Theorem 5
  (`horadamEdgeCount_eq_sum_choose`, plus `Int.ceil`/`Int.floor` cast equivalence);
* **Derivative identity at $a = 2$ and Pell edge count**: `two_mul_horadamEdgePowerSeries_two_left`,
  `two_mul_horadamEdgeCount_two_left`, and the Pell specialization via `pellSeq`.

## Main declarations

* `Papers.arxiv_2410_03193.horadamEdgeCount`,
  `Papers.arxiv_2410_03193.horadamEdgeCount_zero`,
  `Papers.arxiv_2410_03193.horadamEdgeCount_one`,
  `Papers.arxiv_2410_03193.horadamEdgeCount_two`,
  `Papers.arxiv_2410_03193.horadamEdgeCount_add_two`,
  `Papers.arxiv_2410_03193.horadamEdgeCount_add_two_nat`
* `Papers.arxiv_2410_03193.horadamEdgePowerSeries`,
  `Papers.arxiv_2410_03193.denom_sq_mul_horadamEdgePowerSeries`,
  `Papers.arxiv_2410_03193.horadamEdgePowerSeries_eq_mul_sq`,
  `Papers.arxiv_2410_03193.horadamEdgePowerSeries_rat_eq`,
  `Papers.arxiv_2410_03193.horadamEdgeCount_three`,
  `Papers.arxiv_2410_03193.horadamEdgeCount_four`,
  `Papers.arxiv_2410_03193.horadamEdgeCount_five`,
  `Papers.arxiv_2410_03193.horadamEdgeCount_six`
* `Papers.arxiv_2410_03193.horadamEdgeCount_eq_sum_horadamCount`,
  `Papers.arxiv_2410_03193.horadamEdgeCount_one_one`,
  `Papers.arxiv_2410_03193.horadamCountInt`,
  `Papers.arxiv_2410_03193.horadamEdgeCount_one_left`,
  `Papers.arxiv_2410_03193.horadamEdgeCount_one_left_int`,
  `Papers.arxiv_2410_03193.jacobsthalSeq`,
  `Papers.arxiv_2410_03193.horadamEdgeCount_one_two`
* `Papers.arxiv_2410_03193.horadamCount_succ_sub_eq_sum_choose`,
  `Papers.arxiv_2410_03193.horadamEdgeCount_eq_sum_choose`,
  `Papers.arxiv_2410_03193.horadamEdgeCount_eq_sum_choose_ceil_floor`
* `Papers.arxiv_2410_03193.two_mul_horadamEdgePowerSeries_two_left`,
  `Papers.arxiv_2410_03193.two_mul_horadamEdgeCount_two_left`,
  `Papers.arxiv_2410_03193.pellSeq`,
  `Papers.arxiv_2410_03193.two_mul_horadamEdgeCount_two_one`

## Source correspondence

Corresponds to Section 4 (lines 564–644) of `main.tex`
(`arXiv:2410.03193v1`), including recurrence `\label{eq:Horadam_number_of edges_recursive}`,
generating function `\label{eq:hor_number_of_edg_gen}`, Table 1, Theorem 4
(`tm:horadam_number_of_edges_using_s_n`), Theorem 5 (binomial formula), and the $a = 2$
derivative identity / Pell edge formula.

## Formalization notes

1. In `main.tex` lines 566–638, Section 2 sets $a, b \ge 0$, yet $e^{a,b}_2 = 2a^2 - 2a + b$,
   Table 1, Theorem 4, and Theorem 5 all require $1 \le a$. When $a = 0, b = 2$, the graph
   $\Pi^{0,2}_2$ has vertex set $\{00, 01\}$ and a single edge ($e^{0,2}_2 = 1$), whereas
   $2 \cdot 0^2 - 2 \cdot 0 + 2 = 2$ (and $e^{0,2}_1 = 0 \ne -1$). Here `1 ≤ a` is stated
   explicitly on those theorems, and `horadamEdgeCount_zero_left_two` establishes
   $e^{0,b}_2 = b - 1$ (specifically $e^{0,2}_2 = 1$).
2. Minor typographical slips in `main.tex`: line 569 omits the subscript $n$ on the left-hand side
   $e^{a,b}$ of `\label{eq:Horadam_number_of edges_recursive}`, and Table 1 (line 577) labels the
   column $e^a_n$ instead of $e^{a,b}_n$.
-/

public section

namespace Papers.arxiv_2410_03193

open SimpleGraph

/-! ### 1. Edge count carrier and base cases -/

/-- Number of edges $e^{a,b}_n = |E(\Pi^{a,b}_n)|$ in the Horadam cube `horadamCube a b n`. -/
def horadamEdgeCount (a b n : ℕ) : ℕ :=
  (horadamCube a b n).edgeFinset.card

/-- Definitional unfolding of `horadamEdgeCount`. -/
theorem horadamEdgeCount_def (a b n : ℕ) :
    horadamEdgeCount a b n = (horadamCube a b n).edgeFinset.card := by
  rfl

private lemma card_edgeFinset_pathGraph_local (n : ℕ) :
    (pathGraph n).edgeFinset.card = n - 1 := by
  cases n with
  | zero =>
    rw [Finset.card_eq_zero]
    ext e
    simp only [mem_edgeFinset, Finset.notMem_empty, iff_false]
    intro he
    rcases e with ⟨u, v⟩
    exact Fin.elim0 u
  | succ m =>
    have htree : (pathGraph (m + 1)).IsTree := isTree_pathGraph.mpr (Nat.succ_ne_zero m)
    have hcard := htree.card_edgeFinset
    rw [Fintype.card_fin] at hcard
    omega

private lemma card_edgeFinset_boxProd_local {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β)
    [Fintype G.edgeSet] [Fintype H.edgeSet] [Fintype (G □ H).edgeSet] :
    (G □ H).edgeFinset.card =
      G.edgeFinset.card * Fintype.card β + Fintype.card α * H.edgeFinset.card := by
  classical
  have h1 : ∑ p : α × β, (G □ H).degree p = 2 * (G □ H).edgeFinset.card := by
    convert sum_degrees_eq_twice_card_edges (G □ H)
  have hdeg : ∀ p : α × β, (G □ H).degree p = G.degree p.1 + H.degree p.2 := fun p ↦ by
    convert degree_boxProd p
  have hsum :
      ∑ p : α × β, (G □ H).degree p =
        Fintype.card β * (∑ x : α, G.degree x) + Fintype.card α * (∑ y : β, H.degree y) := by
    simp_rw [hdeg]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_add_distrib]
    have hleft : (∑ x : α, ∑ _y : β, G.degree x) = Fintype.card β * ∑ x : α, G.degree x := by
      simp [Finset.sum_const, Finset.mul_sum]
    have hright : (∑ _x : α, ∑ y : β, H.degree y) = Fintype.card α * ∑ y : β, H.degree y := by
      simp [Finset.sum_const]
    rw [hleft, hright]
  have hG : ∑ x : α, G.degree x = 2 * G.edgeFinset.card := by
    convert sum_degrees_eq_twice_card_edges G
  have hH : ∑ y : β, H.degree y = 2 * H.edgeFinset.card := by
    convert sum_degrees_eq_twice_card_edges H
  rw [hsum, hG, hH] at h1
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by linarith)

/-- At length `n = 0`, `horadamCube a b 0` is edgeless: `horadamEdgeCount a b 0 = 0`. -/
@[simp, grind =]
theorem horadamEdgeCount_zero (a b : ℕ) : horadamEdgeCount a b 0 = 0 := by
  rw [horadamEdgeCount_def, Finset.card_eq_zero]
  ext e
  simp only [mem_edgeFinset, Finset.notMem_empty, iff_false]
  intro he
  rcases e with ⟨u, v⟩
  exact (horadamCube a b 0).ne_of_adj he (Subsingleton.elim u v)

/-- At length `n = 1`, `horadamEdgeCount a b 1 = a - 1` via `horadamCubeOneIsoPathGraph`. -/
theorem horadamEdgeCount_one (a b : ℕ) : horadamEdgeCount a b 1 = a - 1 := by
  rw [horadamEdgeCount_def, (horadamCubeOneIsoPathGraph a b).card_edgeFinset_eq,
    card_edgeFinset_pathGraph_local]

/-- Integer form of `horadamEdgeCount_one` valid when `1 ≤ a`. -/
theorem horadamEdgeCount_one_int {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    (horadamEdgeCount a b 1 : ℤ) = (a : ℤ) - 1 := by
  rw [horadamEdgeCount_one]
  omega

private lemma horadamVertex_zero_left_head {b n : ℕ} (v : HoradamVertex 0 b (n + 2)) :
    v.1 0 = 0 := by
  by_contra h0
  have hv := v.2
  rw [List.ofFn_succ, List.ofFn_succ] at hv
  have hlt := ((isHoradamList_cons_single_iff (by simp [h0])).mp hv).1
  omega

/-- Boundary graph isomorphism at `a = 0, n = 2`: $\Pi^{0,b}_2 \simeq_g P_b$. -/
private def horadamCubeZeroLeftTwoIsoPathGraph (b : ℕ) :
    horadamCube 0 b 2 ≃g pathGraph b where
  toFun v := ⟨v.1 1, by simpa only [Nat.zero_add] using horadamVertex_lt v 1⟩
  invFun y := ⟨Fin.cons 0 (Fin.cons y.val Fin.elim0), by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact IsHoradamList.cons_pair (Nat.zero_le _) (by omega) IsHoradamList.nil⟩
  left_inv v := by
    apply Subtype.ext
    ext i
    have hv0 := horadamVertex_zero_left_head v
    fin_cases i
    · simpa using hv0.symm
    · simp
  right_inv y := Fin.ext rfl
  map_rel_iff' {u v} := by
    have hu0 := horadamVertex_zero_left_head u
    have hv0 := horadamVertex_zero_left_head v
    rw [pathGraph_adj, horadamCube_adj]
    constructor
    · intro h
      refine ⟨1, ?_, fun j hj ↦ ?_⟩
      · simpa using h
      · cases j using Fin.cases with
        | zero => exact hu0.trans hv0.symm
        | succ k => exact False.elim (hj (congrArg Fin.succ (Fin.eq_zero k)))
    · rintro ⟨i, hi, _⟩
      cases i using Fin.cases with
      | zero => simp [hu0, hv0] at hi
      | succ j =>
        rw [Fin.eq_zero j] at hi
        simpa using hi

/-- At `a = 0, n = 2`, `horadamEdgeCount 0 b 2 = b - 1` (in particular, $e^{0,2}_2 = 1 \ne 2$). -/
theorem horadamEdgeCount_zero_left_two (b : ℕ) : horadamEdgeCount 0 b 2 = b - 1 := by
  rw [horadamEdgeCount_def, (horadamCubeZeroLeftTwoIsoPathGraph b).card_edgeFinset_eq,
    card_edgeFinset_pathGraph_local]

/-! ### 2. Recursive relation for edge counts and `n = 2` base case -/

/-- When `1 ≤ a`, the Horadam vertex counts `horadamCount a b` are monotone nondecreasing. -/
theorem horadamCount_le_succ {a : ℕ} (ha : 1 ≤ a) (b n : ℕ) :
    horadamCount a b n ≤ horadamCount a b (n + 1) := by
  cases n with
  | zero => simpa using ha
  | succ m =>
    rw [horadamCount_add_two]
    calc
      horadamCount a b (m + 1) = 1 * horadamCount a b (m + 1) := (one_mul _).symm
      _ ≤ a * horadamCount a b (m + 1) := Nat.mul_le_mul_right _ ha
      _ ≤ a * horadamCount a b (m + 1) + b * horadamCount a b m := Nat.le_add_right _ _

private lemma two_mul_card_edgeFinset_eq_sum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] :
    2 * G.edgeFinset.card = ∑ u : V, ∑ v : V, if G.Adj u v then 1 else 0 := by
  classical
  have h :
      2 * G.edgeFinset.card = (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).card := by
    convert two_mul_card_edgeFinset G
  rw [h, Finset.card_filter, Fintype.sum_prod_type]

private lemma sum_adj_one_eq_card {α : Type*} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] [Fintype G.edgeSet] :
    (∑ x : α, ∑ y : α, if G.Adj x y then 1 else 0) = 2 * G.edgeFinset.card :=
  (two_mul_card_edgeFinset_eq_sum G).symm

/-- **Recursive relation for edge counts**:
for `1 ≤ a`, $e^{a,b}_{n+2} = a e^{a,b}_{n+1} + b e^{a,b}_n + s^{a,b}_{n+2} - s^{a,b}_{n+1}$. -/
theorem horadamEdgeCount_add_two {a : ℕ} (ha : 1 ≤ a) (b n : ℕ) :
    (horadamEdgeCount a b (n + 2) : ℤ) =
      (a : ℤ) * horadamEdgeCount a b (n + 1) + (b : ℤ) * horadamEdgeCount a b n +
        horadamCount a b (n + 2) - horadamCount a b (n + 1) := by
  classical
  let e := horadamVertexDecompEquiv a b n
  let G := horadamCube a b (n + 2)
  let G₁ := pathGraph a □ horadamCube a b (n + 1)
  let G₂ := pathGraph b □ horadamCube a b n
  have hdouble :
      2 * horadamEdgeCount a b (n + 2) =
        ∑ p : (Fin a × HoradamVertex a b (n + 1)) ⊕ (Fin b × HoradamVertex a b n),
          ∑ q : (Fin a × HoradamVertex a b (n + 1)) ⊕ (Fin b × HoradamVertex a b n),
            if G.Adj (e.symm p) (e.symm q) then 1 else 0 := by
    rw [horadamEdgeCount_def, two_mul_card_edgeFinset_eq_sum]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact (Equiv.sum_comp e.symm fun q ↦ if G.Adj (e.symm p) q then 1 else 0).symm
  rw [Fintype.sum_sum_type] at hdouble
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib] at hdouble
  have h11 :
      (∑ x : Fin a × HoradamVertex a b (n + 1), ∑ y : Fin a × HoradamVertex a b (n + 1),
          if G.Adj (e.symm (Sum.inl x)) (e.symm (Sum.inl y)) then 1 else 0) =
        2 * G₁.edgeFinset.card := by
    rw [← sum_adj_one_eq_card G₁]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hadj : G.Adj (e.symm (Sum.inl x)) (e.symm (Sum.inl y)) ↔ G₁.Adj x y := by
      have hd := horadamCube_decomp_adj_iff a b n (e.symm (Sum.inl x)) (e.symm (Sum.inl y))
      dsimp only [G, e] at hd ⊢
      simp only [(horadamVertexDecompEquiv a b n).apply_symm_apply, sum_adj_inl] at hd
      rw [hd]
      refine ⟨fun h ↦ h.elim id fun ⟨_, _, _, hs⟩ ↦ ?_, Or.inl⟩
      rcases Sym2.eq_iff.mp hs with ⟨_, hc⟩ | ⟨hc, _⟩ <;> cases hc
    simp only [hadj]
  have h22 :
      (∑ x : Fin b × HoradamVertex a b n, ∑ y : Fin b × HoradamVertex a b n,
          if G.Adj (e.symm (Sum.inr x)) (e.symm (Sum.inr y)) then 1 else 0) =
        2 * G₂.edgeFinset.card := by
    rw [← sum_adj_one_eq_card G₂]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hadj : G.Adj (e.symm (Sum.inr x)) (e.symm (Sum.inr y)) ↔ G₂.Adj x y := by
      have hd := horadamCube_decomp_adj_iff a b n (e.symm (Sum.inr x)) (e.symm (Sum.inr y))
      dsimp only [G, e] at hd ⊢
      simp only [(horadamVertexDecompEquiv a b n).apply_symm_apply, sum_adj_inr] at hd
      rw [hd]
      refine ⟨fun h ↦ h.elim id fun ⟨_, _, _, hs⟩ ↦ ?_, Or.inl⟩
      rcases Sym2.eq_iff.mp hs with ⟨hc, _⟩ | ⟨_, hc⟩ <;> cases hc
    simp only [hadj]
  have h12 :
      (∑ x : Fin a × HoradamVertex a b (n + 1), ∑ y : Fin b × HoradamVertex a b n,
          if G.Adj (e.symm (Sum.inl x)) (e.symm (Sum.inr y)) then 1 else 0) =
        if b = 0 then 0 else horadamCount a b n := by
    by_cases hb0 : b = 0
    · subst hb0
      simp
    · have hb : 1 ≤ b := Nat.pos_of_ne_zero hb0
      simp only [hb0, ↓reduceIte]
      have hterm :
          ∀ (x : Fin a × HoradamVertex a b (n + 1)) (y : Fin b × HoradamVertex a b n),
            (G.Adj (e.symm (Sum.inl x)) (e.symm (Sum.inr y)) ↔
              x.1 = ⟨0, ha⟩ ∧ y.1 = ⟨0, hb⟩ ∧
                x.2 = horadamVertexConsSingle (Nat.sub_lt ha zero_lt_one) y.2) := fun x y ↦ by
        dsimp only [G, e]
        rw [horadamVertexDecompEquiv_symm_inl, horadamVertexDecompEquiv_symm_inr]
        exact horadamCube_consSingle_adj_consPair_iff ha hb x.1 x.2 y.1 y.2
      calc
        ∑ x : Fin a × HoradamVertex a b (n + 1), ∑ y : Fin b × HoradamVertex a b n,
            (if G.Adj (e.symm (Sum.inl x)) (e.symm (Sum.inr y)) then 1 else 0)
          = ∑ y : Fin b × HoradamVertex a b n, ∑ x : Fin a × HoradamVertex a b (n + 1),
              (if x = (⟨0, ha⟩, horadamVertexConsSingle (Nat.sub_lt ha zero_lt_one) y.2) ∧
                  y.1 = ⟨0, hb⟩ then 1 else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
            have heq :
                (G.Adj (e.symm (Sum.inl x)) (e.symm (Sum.inr y))) ↔
                  (x = (⟨0, ha⟩, horadamVertexConsSingle (Nat.sub_lt ha zero_lt_one) y.2) ∧
                    y.1 = ⟨0, hb⟩) := by
              rw [hterm x y, Prod.ext_iff]
              tauto
            simp only [heq]
        _ = ∑ y : Fin b × HoradamVertex a b n, if y.1 = ⟨0, hb⟩ then 1 else 0 := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            by_cases hy : y.1 = ⟨0, hb⟩
            · simp [hy]
            · simp [hy]
        _ = ∑ y₁ : Fin b, ∑ _y₂ : HoradamVertex a b n, if y₁ = ⟨0, hb⟩ then 1 else 0 :=
            Fintype.sum_prod_type _
        _ = horadamCount a b n := by
            rw [Finset.sum_comm]
            simp [card_horadamVertex]
  have h21 :
      (∑ x : Fin b × HoradamVertex a b n, ∑ y : Fin a × HoradamVertex a b (n + 1),
          if G.Adj (e.symm (Sum.inr x)) (e.symm (Sum.inl y)) then 1 else 0) =
        if b = 0 then 0 else horadamCount a b n := by
    rw [Finset.sum_comm]
    calc
      ∑ y : Fin a × HoradamVertex a b (n + 1), ∑ x : Fin b × HoradamVertex a b n,
          (if G.Adj (e.symm (Sum.inr x)) (e.symm (Sum.inl y)) then 1 else 0)
        = ∑ y : Fin a × HoradamVertex a b (n + 1), ∑ x : Fin b × HoradamVertex a b n,
            (if G.Adj (e.symm (Sum.inl y)) (e.symm (Sum.inr x)) then 1 else 0) := by
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [G.adj_comm]
      _ = if b = 0 then 0 else horadamCount a b n := h12
  have hG1 : G₁.edgeFinset.card =
      (a - 1) * horadamCount a b (n + 1) + a * horadamEdgeCount a b (n + 1) := by
    rw [card_edgeFinset_boxProd_local, card_edgeFinset_pathGraph_local, card_horadamVertex,
      Fintype.card_fin, horadamEdgeCount_def]
  have hG2 : G₂.edgeFinset.card =
      (b - 1) * horadamCount a b n + b * horadamEdgeCount a b n := by
    rw [card_edgeFinset_boxProd_local, card_edgeFinset_pathGraph_local, card_horadamVertex,
      Fintype.card_fin, horadamEdgeCount_def]
  rw [h11, h12, h21, h22, hG1, hG2] at hdouble
  by_cases hb0 : b = 0
  · subst hb0
    simp only [↓reduceIte, zero_tsub, zero_mul, add_zero] at hdouble
    have hnat : horadamEdgeCount a 0 (n + 2) =
        (a - 1) * horadamCount a 0 (n + 1) + a * horadamEdgeCount a 0 (n + 1) := by omega
    zify [ha] at hnat
    rw [horadamCount_add_two]
    push_cast
    linarith
  · have hb : 1 ≤ b := Nat.pos_of_ne_zero hb0
    simp only [hb0, ↓reduceIte] at hdouble
    have hnat : horadamEdgeCount a b (n + 2) =
        (a - 1) * horadamCount a b (n + 1) + a * horadamEdgeCount a b (n + 1) +
          (b - 1) * horadamCount a b n + b * horadamEdgeCount a b n + horadamCount a b n := by
      omega
    zify [ha, hb] at hnat
    rw [horadamCount_add_two]
    push_cast
    linarith

/-- Natural-number form of `horadamEdgeCount_add_two` for `1 ≤ a`. -/
theorem horadamEdgeCount_add_two_nat {a : ℕ} (ha : 1 ≤ a) (b n : ℕ) :
    horadamEdgeCount a b (n + 2) =
      a * horadamEdgeCount a b (n + 1) + b * horadamEdgeCount a b n +
        horadamCount a b (n + 2) - horadamCount a b (n + 1) := by
  have hle : horadamCount a b (n + 1) ≤ horadamCount a b (n + 2) :=
    horadamCount_le_succ ha b (n + 1)
  have hz := horadamEdgeCount_add_two ha b n
  omega

/-- Integer form of `horadamEdgeCount_two` valid for `1 ≤ a`. -/
theorem horadamEdgeCount_two_int {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    (horadamEdgeCount a b 2 : ℤ) = 2 * (a : ℤ) ^ 2 - 2 * a + b := by
  have h := horadamEdgeCount_add_two ha b 0
  rw [horadamEdgeCount_one_int ha, horadamEdgeCount_zero, horadamCount_add_two,
    horadamCount_one, horadamCount_zero] at h
  push_cast at h
  linarith

/-- At length `n = 2` and `1 ≤ a`, `horadamEdgeCount a b 2 = 2 * a ^ 2 - 2 * a + b`. -/
theorem horadamEdgeCount_two {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    horadamEdgeCount a b 2 = 2 * a ^ 2 - 2 * a + b := by
  have hrec := horadamEdgeCount_two_int ha b
  have hle : 2 * a ≤ 2 * a ^ 2 := by nlinarith [ha]
  zify [hle]
  exact hrec

/-! ### 3. Generating function and Table 1 -/

/-- Ordinary generating function $E(X) = \sum_{n \ge 0} e^{a,b}_n X^n$ in `PowerSeries ℤ`. -/
def horadamEdgePowerSeries (a b : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (horadamEdgeCount a b n : ℤ)

/-- Definitional unfolding of `horadamEdgePowerSeries`. -/
theorem horadamEdgePowerSeries_def (a b : ℕ) :
    horadamEdgePowerSeries a b = PowerSeries.mk fun n ↦ (horadamEdgeCount a b n : ℤ) := by
  rfl

/-- The `n`-th coefficient of `horadamEdgePowerSeries a b` is `(horadamEdgeCount a b n : ℤ)`. -/
@[simp, grind =]
theorem coeff_horadamEdgePowerSeries (a b n : ℕ) :
    PowerSeries.coeff n (horadamEdgePowerSeries a b) = (horadamEdgeCount a b n : ℤ) :=
  PowerSeries.coeff_mk n _

private lemma mul_horadamEdgePowerSeries_eq {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    (1 - PowerSeries.C (a : ℤ) * PowerSeries.X - PowerSeries.C (b : ℤ) * PowerSeries.X ^ 2) *
        horadamEdgePowerSeries a b =
      (1 - PowerSeries.X) * horadamSeqPowerSeries a b - 1 := by
  ext n
  have hexp :
      (1 - PowerSeries.C (a : ℤ) * PowerSeries.X - PowerSeries.C (b : ℤ) * PowerSeries.X ^ 2) *
          horadamEdgePowerSeries a b =
        horadamEdgePowerSeries a b -
          PowerSeries.C (a : ℤ) * (PowerSeries.X * horadamEdgePowerSeries a b) -
          PowerSeries.C (b : ℤ) *
            (PowerSeries.X * (PowerSeries.X * horadamEdgePowerSeries a b)) := by
    ring
  have hrhs :
      (1 - PowerSeries.X) * horadamSeqPowerSeries a b - 1 =
        horadamSeqPowerSeries a b - PowerSeries.X * horadamSeqPowerSeries a b - 1 := by
    ring
  rw [hexp, hrhs, map_sub, map_sub, map_sub, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul]
  rcases n with _ | _ | m
  · simp
  · simp [PowerSeries.coeff_succ_X_mul, horadamEdgeCount_one_int ha]
  · simp only [PowerSeries.coeff_succ_X_mul, coeff_horadamEdgePowerSeries,
      coeff_horadamSeqPowerSeries, PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, sub_zero]
    rw [horadamEdgeCount_add_two ha b m, horadamCount_add_two]
    push_cast
    ring

/-- Polynomial-denominator identity: for `1 ≤ a`,
$(1 - a X - b X^2)^2 E(X) = (a - 1) X + b X^2$. -/
theorem denom_sq_mul_horadamEdgePowerSeries {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    (1 - PowerSeries.C (a : ℤ) * PowerSeries.X - PowerSeries.C (b : ℤ) * PowerSeries.X ^ 2) ^ 2 *
        horadamEdgePowerSeries a b =
      PowerSeries.C ((a : ℤ) - 1) * PowerSeries.X + PowerSeries.C (b : ℤ) * PowerSeries.X ^ 2 := by
  have h1 := mul_horadamEdgePowerSeries_eq ha b
  have hS := denom_mul_horadamSeqPowerSeries a b
  set D : PowerSeries ℤ :=
    1 - PowerSeries.C (a : ℤ) * PowerSeries.X - PowerSeries.C (b : ℤ) * PowerSeries.X ^ 2
  calc
    D ^ 2 * horadamEdgePowerSeries a b = D * (D * horadamEdgePowerSeries a b) := by ring
    _ = D * ((1 - PowerSeries.X) * horadamSeqPowerSeries a b - 1) := by rw [h1]
    _ = (1 - PowerSeries.X) * (D * horadamSeqPowerSeries a b) - D := by ring
    _ = (1 - PowerSeries.X) * 1 - D := by rw [hS]
    _ = PowerSeries.C ((a : ℤ) - 1) * PowerSeries.X +
          PowerSeries.C (b : ℤ) * PowerSeries.X ^ 2 := by
      simp only [D, map_sub, map_one]
      ring

/-- Squared generating-function factorization in `PowerSeries ℤ` for `1 ≤ a`:
$E(X) = ((a - 1) X + b X^2) S(X)^2$. -/
theorem horadamEdgePowerSeries_eq_mul_sq {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    horadamEdgePowerSeries a b =
      (PowerSeries.C ((a : ℤ) - 1) * PowerSeries.X + PowerSeries.C (b : ℤ) * PowerSeries.X ^ 2) *
        (horadamSeqPowerSeries a b) ^ 2 := by
  have hS := denom_mul_horadamSeqPowerSeries a b
  have hE := denom_sq_mul_horadamEdgePowerSeries ha b
  set D : PowerSeries ℤ :=
    1 - PowerSeries.C (a : ℤ) * PowerSeries.X - PowerSeries.C (b : ℤ) * PowerSeries.X ^ 2
  calc
    horadamEdgePowerSeries a b =
        (D * horadamSeqPowerSeries a b) ^ 2 * horadamEdgePowerSeries a b := by
      rw [hS, one_pow, one_mul]
    _ = (horadamSeqPowerSeries a b) ^ 2 * (D ^ 2 * horadamEdgePowerSeries a b) := by ring
    _ = (horadamSeqPowerSeries a b) ^ 2 *
          (PowerSeries.C ((a : ℤ) - 1) * PowerSeries.X +
            PowerSeries.C (b : ℤ) * PowerSeries.X ^ 2) := by rw [hE]
    _ = (PowerSeries.C ((a : ℤ) - 1) * PowerSeries.X +
          PowerSeries.C (b : ℤ) * PowerSeries.X ^ 2) * (horadamSeqPowerSeries a b) ^ 2 := by ring

/-- Rational generating-function identity in `PowerSeries ℚ` for `1 ≤ a`:
$E(X) = ((a - 1) X + b X^2) (1 - a X - b X^2)^{-2}$. -/
theorem horadamEdgePowerSeries_rat_eq {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    PowerSeries.mk (fun n ↦ (horadamEdgeCount a b n : ℚ)) =
      (PowerSeries.C ((a : ℚ) - 1) * PowerSeries.X + PowerSeries.C (b : ℚ) * PowerSeries.X ^ 2) *
        ((1 - PowerSeries.C (a : ℚ) * PowerSeries.X -
          PowerSeries.C (b : ℚ) * PowerSeries.X ^ 2)⁻¹) ^ 2 := by
  have hmap :
      PowerSeries.mk (fun n ↦ (horadamEdgeCount a b n : ℚ)) =
        PowerSeries.map (Int.castRingHom ℚ) (horadamEdgePowerSeries a b) := by
    ext n
    simp
  have hS :
      PowerSeries.map (Int.castRingHom ℚ) (horadamSeqPowerSeries a b) =
        (1 - PowerSeries.C (a : ℚ) * PowerSeries.X -
          PowerSeries.C (b : ℚ) * PowerSeries.X ^ 2)⁻¹ := by
    rw [← horadamSeqPowerSeries_rat_eq_inv]
    ext n
    simp
  rw [hmap, horadamEdgePowerSeries_eq_mul_sq ha b, map_mul, map_add, map_mul, map_mul, map_pow,
    map_pow, PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_X, hS]
  simp

/-- Table 1 entry (`n = 3`, `1 ≤ a`): $e^{a,b}_3 = 3a^3 - 3a^2 + 4ab - 2b$. -/
theorem horadamEdgeCount_three {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    (horadamEdgeCount a b 3 : ℤ) = 3 * (a : ℤ) ^ 3 - 3 * a ^ 2 + 4 * a * b - 2 * b := by
  have h := horadamEdgeCount_add_two ha b 1
  rw [horadamEdgeCount_two_int ha, horadamEdgeCount_one_int ha, horadamCount_add_two,
    horadamCount_add_two, horadamCount_one, horadamCount_zero] at h
  push_cast at h
  linarith

/-- Table 1 entry (`n = 4`, `1 ≤ a`): $e^{a,b}_4 = 4a^4 - 4a^3 + 9a^2b - 6ab + 2b^2$. -/
theorem horadamEdgeCount_four {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    (horadamEdgeCount a b 4 : ℤ) =
      4 * (a : ℤ) ^ 4 - 4 * a ^ 3 + 9 * a ^ 2 * b - 6 * a * b + 2 * b ^ 2 := by
  have h := horadamEdgeCount_add_two ha b 2
  rw [horadamEdgeCount_three ha, horadamEdgeCount_two_int ha, horadamCount_add_two,
    horadamCount_add_two, horadamCount_add_two, horadamCount_one, horadamCount_zero] at h
  push_cast at h
  linarith

/-- Table 1 entry (`n = 5`, `1 ≤ a`): $e^{a,b}_5 = 5a^5 - 5a^4 + 16a^3b - 12a^2b + 9ab^2 - 3b^2$. -/
theorem horadamEdgeCount_five {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    (horadamEdgeCount a b 5 : ℤ) =
      5 * (a : ℤ) ^ 5 - 5 * a ^ 4 + 16 * a ^ 3 * b - 12 * a ^ 2 * b +
        9 * a * b ^ 2 - 3 * b ^ 2 := by
  have h := horadamEdgeCount_add_two ha b 3
  rw [horadamEdgeCount_four ha, horadamEdgeCount_three ha, horadamCount_add_two,
    horadamCount_add_two, horadamCount_add_two, horadamCount_add_two, horadamCount_one,
    horadamCount_zero] at h
  push_cast at h
  linarith

/-- Table 1 entry (`n = 6`, `1 ≤ a`):
$e^{a,b}_6 = 6a^6 - 6a^5 + 25a^4b - 20a^3b + 24a^2b^2 - 12ab^2 + 3b^3$. -/
theorem horadamEdgeCount_six {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    (horadamEdgeCount a b 6 : ℤ) =
      6 * (a : ℤ) ^ 6 - 6 * a ^ 5 + 25 * a ^ 4 * b - 20 * a ^ 3 * b +
        24 * a ^ 2 * b ^ 2 - 12 * a * b ^ 2 + 3 * b ^ 3 := by
  have h := horadamEdgeCount_add_two ha b 4
  rw [horadamEdgeCount_five ha, horadamEdgeCount_four ha, horadamCount_add_two,
    horadamCount_add_two, horadamCount_add_two, horadamCount_add_two, horadamCount_add_two,
    horadamCount_one, horadamCount_zero] at h
  push_cast at h
  linarith

/-! ### 4. Theorem 4: Edge-count convolution formula and specializations -/

/-- **Theorem 4**: for `1 ≤ a`,
$e^{a,b}_n = \sum_{k=0}^{n-1} s^{a,b}_k (s^{a,b}_{n-k} - s^{a,b}_{n-1-k})$. -/
theorem horadamEdgeCount_eq_sum_horadamCount {a : ℕ} (ha : 1 ≤ a) (b n : ℕ) :
    (horadamEdgeCount a b n : ℤ) =
      ∑ k ∈ Finset.range n,
        (horadamCount a b k : ℤ) *
          ((horadamCount a b (n - k) : ℤ) - (horadamCount a b (n - 1 - k) : ℤ)) := by
  have hcoeff := congrArg (PowerSeries.coeff n) (horadamEdgePowerSeries_eq_mul_sq ha b)
  rw [coeff_horadamEdgePowerSeries] at hcoeff
  have hmul :
      (PowerSeries.C ((a : ℤ) - 1) * PowerSeries.X + PowerSeries.C (b : ℤ) * PowerSeries.X ^ 2) *
          (horadamSeqPowerSeries a b) ^ 2 =
        PowerSeries.C (a : ℤ) * (PowerSeries.X * (horadamSeqPowerSeries a b) ^ 2) +
          PowerSeries.C (b : ℤ) *
            (PowerSeries.X * (PowerSeries.X * (horadamSeqPowerSeries a b) ^ 2)) -
          PowerSeries.X * (horadamSeqPowerSeries a b) ^ 2 := by
    rw [map_sub, map_one]
    ring
  rw [hmul, map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hcoeff
  have hsq : ∀ m : ℕ,
      PowerSeries.coeff m ((horadamSeqPowerSeries a b) ^ 2) =
        ∑ k ∈ Finset.range (m + 1), (horadamCount a b k : ℤ) * (horadamCount a b (m - k) : ℤ) := by
    intro m
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_horadamSeqPowerSeries]
  rcases n with _ | _ | m
  · simp at hcoeff ⊢
  · simp [PowerSeries.coeff_succ_X_mul, hsq 0] at hcoeff ⊢
    linarith
  · simp only [PowerSeries.coeff_succ_X_mul, hsq] at hcoeff
    rw [hcoeff]
    have hsplit :
        (a : ℤ) * ∑ k ∈ Finset.range (m + 2),
            (horadamCount a b k : ℤ) * (horadamCount a b (m + 1 - k) : ℤ) +
          (b : ℤ) * ∑ k ∈ Finset.range (m + 1),
            (horadamCount a b k : ℤ) * (horadamCount a b (m - k) : ℤ) -
          ∑ k ∈ Finset.range (m + 2),
            (horadamCount a b k : ℤ) * (horadamCount a b (m + 1 - k) : ℤ) =
        ∑ k ∈ Finset.range (m + 2),
          (horadamCount a b k : ℤ) *
            ((horadamCount a b (m + 2 - k) : ℤ) - (horadamCount a b (m + 1 - k) : ℤ)) := by
      have hlast :
          ∑ k ∈ Finset.range (m + 2),
              (horadamCount a b k : ℤ) * (horadamCount a b (m + 1 - k) : ℤ) =
            (∑ k ∈ Finset.range (m + 1),
              (horadamCount a b k : ℤ) * (horadamCount a b (m + 1 - k) : ℤ)) +
              (horadamCount a b (m + 1) : ℤ) * (horadamCount a b 0 : ℤ) := by
        rw [Finset.sum_range_succ]
        simp
      have hrhs :
          ∑ k ∈ Finset.range (m + 2),
              (horadamCount a b k : ℤ) *
                ((horadamCount a b (m + 2 - k) : ℤ) - (horadamCount a b (m + 1 - k) : ℤ)) =
            (∑ k ∈ Finset.range (m + 1),
              (horadamCount a b k : ℤ) *
                ((horadamCount a b (m + 2 - k) : ℤ) - (horadamCount a b (m + 1 - k) : ℤ))) +
              (horadamCount a b (m + 1) : ℤ) *
                ((horadamCount a b 1 : ℤ) - (horadamCount a b 0 : ℤ)) := by
        rw [Finset.sum_range_succ]
        simp
      rw [hlast, hrhs, mul_add, Finset.mul_sum, Finset.mul_sum]
      have hsum :
          ∑ k ∈ Finset.range (m + 1),
              (horadamCount a b k : ℤ) *
                ((horadamCount a b (m + 2 - k) : ℤ) - (horadamCount a b (m + 1 - k) : ℤ)) =
            (∑ k ∈ Finset.range (m + 1),
              (a : ℤ) * ((horadamCount a b k : ℤ) * (horadamCount a b (m + 1 - k) : ℤ))) +
            (∑ k ∈ Finset.range (m + 1),
              (b : ℤ) * ((horadamCount a b k : ℤ) * (horadamCount a b (m - k) : ℤ))) -
            ∑ k ∈ Finset.range (m + 1),
              (horadamCount a b k : ℤ) * (horadamCount a b (m + 1 - k) : ℤ) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hmk : m + 2 - k = (m - k) + 2 := by omega
        have hmk1 : m + 1 - k = (m - k) + 1 := by omega
        rw [hmk, hmk1, horadamCount_add_two]
        push_cast
        ring
      rw [hsum, horadamCount_one, horadamCount_zero]
      push_cast
      ring
    exact hsplit

/-- Natural-number form of `horadamEdgeCount_eq_sum_horadamCount` for `1 ≤ a`. -/
theorem horadamEdgeCount_eq_sum_horadamCount_nat {a : ℕ} (ha : 1 ≤ a) (b n : ℕ) :
    horadamEdgeCount a b n =
      ∑ k ∈ Finset.range n,
        horadamCount a b k * (horadamCount a b (n - k) - horadamCount a b (n - 1 - k)) := by
  have hz := horadamEdgeCount_eq_sum_horadamCount ha b n
  have hcast :
      ((∑ k ∈ Finset.range n,
          horadamCount a b k * (horadamCount a b (n - k) - horadamCount a b (n - 1 - k)) : ℕ) :
          ℤ) =
        ∑ k ∈ Finset.range n,
          (horadamCount a b k : ℤ) *
            ((horadamCount a b (n - k) : ℤ) - (horadamCount a b (n - 1 - k) : ℤ)) := by
    rw [Nat.cast_sum]
    push_cast
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hnk : n - k = (n - 1 - k) + 1 := by omega
    have hle : horadamCount a b (n - 1 - k) ≤ horadamCount a b (n - k) := by
      rw [hnk]
      exact horadamCount_le_succ ha b _
    rw [Nat.cast_sub hle]
  rw [← hcast] at hz
  exact Nat.cast_injective hz

/-- Integer-indexed extension of `horadamCount` matching `main.tex` line 116 ($s^{a,b}_m = 0$
for $m < 0$). -/
def horadamCountInt (a b : ℕ) (m : ℤ) : ℕ :=
  if 0 ≤ m then horadamCount a b m.toNat else 0

/-- Definitional unfolding of `horadamCountInt`. -/
theorem horadamCountInt_def (a b : ℕ) (m : ℤ) :
    horadamCountInt a b m = if 0 ≤ m then horadamCount a b m.toNat else 0 := by
  rfl

/-- Agreement of `horadamCountInt` with `horadamCount` at nonnegative indices. -/
@[simp, grind =]
theorem horadamCountInt_ofNat (a b n : ℕ) : horadamCountInt a b (n : ℤ) = horadamCount a b n := by
  simp [horadamCountInt_def]

/-- Vanishing of `horadamCountInt` at negative integer indices. -/
@[simp, grind =]
theorem horadamCountInt_neg (a b : ℕ) {m : ℤ} (hm : m < 0) : horadamCountInt a b m = 0 := by
  have hnot : ¬ (0 : ℤ) ≤ m := by omega
  simp [horadamCountInt_def, hnot]

/-- Specialization of Theorem 4 to `a = 1` (shifted natural-number form):
$e^{1,b}_n = b \sum_{k=0}^{n-2} s^{1,b}_k s^{1,b}_{n-2-k}$. -/
theorem horadamEdgeCount_one_left (b n : ℕ) :
    horadamEdgeCount 1 b n =
      b * ∑ k ∈ Finset.range (n - 1), horadamCount 1 b k * horadamCount 1 b (n - 2 - k) := by
  rw [horadamEdgeCount_eq_sum_horadamCount_nat (le_refl 1) b n]
  rcases n with _ | _ | m
  · simp
  · simp
  · simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ, Finset.mul_sum]
    have hlast : m + 2 - (m + 1) = 1 := by omega
    have hlast1 : m + 1 - (m + 1) = 0 := by omega
    rw [hlast, hlast1, horadamCount_one, horadamCount_zero, tsub_self, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hm2 : m + 2 - k = (m - k) + 2 := by omega
    have hm1 : m + 1 - k = (m - k) + 1 := by omega
    have hsub2 : m + 1 + 1 - 2 - k = m - k := by omega
    rw [hm2, hm1, hsub2, horadamCount_add_two, one_mul]
    have hsub :
        horadamCount 1 b (m - k + 1) + b * horadamCount 1 b (m - k) -
          horadamCount 1 b (m - k + 1) =
        b * horadamCount 1 b (m - k) := by omega
    rw [hsub]
    ring

/-- Unshifted `a = 1` specialization of Theorem 4 matching `main.tex` line 608:
$e^{1,b}_n = b \sum_{k=0}^{n-1} s^{1,b}_{k-1} s^{1,b}_{n-k-1}$. -/
theorem horadamEdgeCount_one_left_int (b n : ℕ) :
    horadamEdgeCount 1 b n =
      b * ∑ k ∈ Finset.range n,
        horadamCountInt 1 b ((k : ℤ) - 1) * horadamCountInt 1 b ((n : ℤ) - k - 1) := by
  rw [horadamEdgeCount_one_left]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ']
    have h0 : horadamCountInt 1 b (((0 : ℕ) : ℤ) - 1) = 0 :=
      horadamCountInt_neg 1 b (by omega)
    rw [h0, zero_mul, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk1 : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
    have hnk : ((m + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) - 1 = ((m - 1 - k : ℕ) : ℤ) := by
      omega
    have hm2 : m + 1 - 2 - k = m - 1 - k := by omega
    rw [hk1, hnk, hm2, horadamCountInt_ofNat, horadamCountInt_ofNat]

/-- Specialization of Theorem 4 to Fibonacci cubes (`a = 1, b = 1`):
$e^{1,1}_n = \sum_{k=0}^n F_k F_{n-k}$. -/
theorem horadamEdgeCount_one_one (n : ℕ) :
    horadamEdgeCount 1 1 n = ∑ k ∈ Finset.range (n + 1), Nat.fib k * Nat.fib (n - k) := by
  rw [horadamEdgeCount_one_left, one_mul]
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ, Nat.sub_self, Nat.fib_zero, mul_zero, add_zero,
      Finset.sum_range_succ', Nat.fib_zero, zero_mul, add_zero]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hm1 : m + 1 - (k + 1) = (m - 1 - k) + 1 := by omega
    have hm2 : m + 1 - 2 - k = m - 1 - k := by omega
    rw [hm1, hm2, horadamCount_one_one, horadamCount_one_one]

/-- The standard Jacobsthal sequence $J_n$ (OEIS A001045): $J_0 = 0$, $J_1 = 1$, and
$J_{n+2} = J_{n+1} + 2 J_n$. -/
def jacobsthalSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => jacobsthalSeq (n + 1) + 2 * jacobsthalSeq n

/-- Definitional unfolding of `jacobsthalSeq`. -/
theorem jacobsthalSeq_def (n : ℕ) :
    jacobsthalSeq n = match n with
      | 0 => 0
      | 1 => 1
      | m + 2 => jacobsthalSeq (m + 1) + 2 * jacobsthalSeq m := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Base value `jacobsthalSeq 0 = 0`. -/
@[simp, grind =]
theorem jacobsthalSeq_zero : jacobsthalSeq 0 = 0 := by rfl

/-- Base value `jacobsthalSeq 1 = 1`. -/
@[simp, grind =]
theorem jacobsthalSeq_one : jacobsthalSeq 1 = 1 := by rfl

/-- Second-order recurrence `jacobsthalSeq (n + 2) = jacobsthalSeq (n + 1) + 2 * jacobsthalSeq n`.
-/
@[simp, grind =]
theorem jacobsthalSeq_add_two (n : ℕ) :
    jacobsthalSeq (n + 2) = jacobsthalSeq (n + 1) + 2 * jacobsthalSeq n := by rfl

/-- Shifted identification `jacobsthalSeq (n + 1) = horadamCount 1 2 n`. -/
theorem jacobsthalSeq_succ_eq_horadamCount (n : ℕ) :
    jacobsthalSeq (n + 1) = horadamCount 1 2 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [jacobsthalSeq_add_two, ih1, ih0, horadamCount_add_two, one_mul]

/-- Specialization of Theorem 4 to Jacobsthal cubes (`a = 1, b = 2`, OEIS A095977):
$e^{1,2}_n = 2 \sum_{k=0}^n J_k J_{n-k}$. -/
theorem horadamEdgeCount_one_two (n : ℕ) :
    horadamEdgeCount 1 2 n =
      2 * ∑ k ∈ Finset.range (n + 1), jacobsthalSeq k * jacobsthalSeq (n - k) := by
  rw [horadamEdgeCount_one_left]
  congr 1
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ, Nat.sub_self, jacobsthalSeq_zero, mul_zero, add_zero,
      Finset.sum_range_succ', jacobsthalSeq_zero, zero_mul, add_zero]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hm1 : m + 1 - (k + 1) = (m - 1 - k) + 1 := by omega
    have hm2 : m + 1 - 2 - k = m - 1 - k := by omega
    rw [hm1, hm2, jacobsthalSeq_succ_eq_horadamCount, jacobsthalSeq_succ_eq_horadamCount]

/-! ### 5. Theorem 5: Alternating binomial formula for edge counts -/

private lemma sum_range_succ_eq_even_add_odd (f : ℕ → ℤ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), f j =
      (∑ k ∈ Finset.range (m / 2 + 1), f (2 * k)) +
        (∑ k ∈ Finset.range ((m + 1) / 2), f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd (m + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
    · have h2r : m + 1 = 2 * r := by omega
      have hdiv1 : (m + 1) / 2 + 1 = r + 1 := by omega
      have hdiv2 : m / 2 + 1 = r := by omega
      have hdiv3 : (m + 1 + 1) / 2 = r := by omega
      have hdiv4 : (m + 1) / 2 = r := by omega
      rw [hdiv1, hdiv2, hdiv3, hdiv4, h2r]
      simp only [Finset.sum_range_succ]
      ring
    · have hdiv1 : (m + 1) / 2 + 1 = r + 1 := by omega
      have hdiv2 : m / 2 + 1 = r + 1 := by omega
      have hdiv3 : (m + 1 + 1) / 2 = r + 1 := by omega
      have hdiv4 : (m + 1) / 2 = r := by omega
      rw [hdiv1, hdiv2, hdiv3, hdiv4, hr]
      simp only [Finset.sum_range_succ]
      ring

/-- Alternating binomial formula for $s^{a,b}_{n+1} - s^{a,b}_n$ (`main.tex` lines 623–629):
$s^{a,b}_{n+1} - s^{a,b}_n = \sum_{k=0}^{n+1} (-1)^{n+1-k} \binom{\lfloor (n+1+k)/2 \rfloor}{k}
a^k b^{\lfloor (n+1-k)/2 \rfloor}$. -/
theorem horadamCount_succ_sub_eq_sum_choose (a b n : ℕ) :
    (horadamCount a b (n + 1) : ℤ) - (horadamCount a b n : ℤ) =
      ∑ k ∈ Finset.range (n + 2),
        (-1 : ℤ) ^ (n + 1 - k) * (Nat.choose ((n + 1 + k) / 2) k : ℤ) *
          (a : ℤ) ^ k * (b : ℤ) ^ ((n + 1 - k) / 2) := by
  let g : ℕ → ℤ := fun j ↦
    (-1 : ℤ) ^ j * (Nat.choose (n + 1 - (j + 1) / 2) (j / 2) : ℤ) *
      (a : ℤ) ^ (n + 1 - j) * (b : ℤ) ^ (j / 2)
  have hdiff :
      (horadamCount a b (n + 1) : ℤ) - (horadamCount a b n : ℤ) =
        ∑ j ∈ Finset.range (n + 2), g j := by
    rw [sum_range_succ_eq_even_add_odd g (n + 1)]
    have heven :
        ∑ k ∈ Finset.range ((n + 1) / 2 + 1), g (2 * k) = (horadamCount a b (n + 1) : ℤ) := by
      rw [horadamCount_eq_sum_choose]
      push_cast
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [g, Nat.mul_div_right _ (by decide : 0 < 2)]
      have hdiv : (2 * k + 1) / 2 = k := by omega
      have hpow : (-1 : ℤ) ^ (2 * k) = 1 := by
        rw [pow_mul]
        norm_num
      rw [hdiv, hpow, one_mul]
    have hodd :
        ∑ k ∈ Finset.range ((n + 1 + 1) / 2), g (2 * k + 1) = -(horadamCount a b n : ℤ) := by
      rw [horadamCount_eq_sum_choose]
      have hdiv_r : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
      rw [hdiv_r]
      push_cast
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [g]
      have hdiv1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have hdiv2 : (2 * k + 1) / 2 = k := by omega
      have hsub1 : n + 1 - (k + 1) = n - k := by omega
      have hsub2 : n + 1 - (2 * k + 1) = n - 2 * k := by omega
      have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
        rw [pow_succ, pow_mul]
        norm_num
      rw [hdiv1, hdiv2, hsub1, hsub2, hpow]
      ring
    rw [heven, hodd]
    ring
  rw [hdiff, ← Finset.sum_range_reflect g (n + 2)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hle : k ≤ n + 1 := by omega
  have hj : n + 2 - 1 - k = n + 1 - k := by omega
  rw [hj]
  simp only [g]
  have hsub : n + 1 - (n + 1 - k) = k := by omega
  have hcho :
      Nat.choose (n + 1 - (n + 1 - k + 1) / 2) ((n + 1 - k) / 2) =
        Nat.choose ((n + 1 + k) / 2) k := by
    have htop : n + 1 - (n + 1 - k + 1) / 2 = (n + 1 + k) / 2 := by omega
    have hbot : (n + 1 + k) / 2 - (n + 1 - k) / 2 = k := by omega
    have hle_cho : (n + 1 - k) / 2 ≤ (n + 1 + k) / 2 := by omega
    rw [htop, ← Nat.choose_symm hle_cho, hbot]
  rw [hsub, hcho]

/-- **Theorem 5**: alternating binomial formula for the number of edges in $\Pi^{a,b}_n$
when `1 ≤ a`:
$e^{a,b}_n = \sum_{k=0}^n (-1)^{n-k} \lceil \frac{n+k}{2} \rceil \binom{\lfloor (n+k)/2 \rfloor}{k}
a^k b^{\lfloor (n-k)/2 \rfloor}$. -/
theorem horadamEdgeCount_eq_sum_choose {a : ℕ} (ha : 1 ≤ a) (b n : ℕ) :
    (horadamEdgeCount a b n : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - k) * (((n + k + 1) / 2 : ℕ) : ℤ) *
          (Nat.choose ((n + k) / 2) k : ℤ) *
          (a : ℤ) ^ k * (b : ℤ) ^ ((n - k) / 2) := by
  let E : ℕ → ℤ := fun m ↦
    ∑ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ (m - k) * (((m + k + 1) / 2 : ℕ) : ℤ) *
        (Nat.choose ((m + k) / 2) k : ℤ) *
        (a : ℤ) ^ k * (b : ℤ) ^ ((m - k) / 2)
  change (horadamEdgeCount a b n : ℤ) = E n
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [E]
  | one =>
    rw [horadamEdgeCount_one_int ha]
    simp only [E, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
    ring
  | more m ih0 ih1 =>
    rw [horadamEdgeCount_add_two ha b m, ih0, ih1]
    have hpart1 :
        (a : ℤ) * E (m + 1) =
          ∑ k ∈ Finset.range (m + 3),
            if k = 0 then 0 else
              (-1 : ℤ) ^ (m + 2 - k) * (((m + k + 1) / 2 : ℕ) : ℤ) *
                (Nat.choose ((m + k) / 2) (k - 1) : ℤ) *
                (a : ℤ) ^ k * (b : ℤ) ^ ((m + 2 - k) / 2) := by
      simp only [E, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : m + 1 - k = m + 2 - (k + 1) := by omega
      have h2 : m + 1 + k + 1 = m + (k + 1) + 1 := by omega
      have h3 : m + 1 + k = m + (k + 1) := by omega
      rw [h1, h2, h3, Nat.add_sub_cancel, pow_succ']
      ring
    have hpart2 :
        (b : ℤ) * E m =
          ∑ k ∈ Finset.range (m + 3),
            (-1 : ℤ) ^ (m + 2 - k) * (((m + k + 1) / 2 : ℕ) : ℤ) *
              (Nat.choose ((m + k) / 2) k : ℤ) *
              (a : ℤ) ^ k * (b : ℤ) ^ ((m + 2 - k) / 2) := by
      simp only [E, Finset.mul_sum]
      have hsub :
          ∑ k ∈ Finset.range (m + 1),
              (b : ℤ) * ((-1 : ℤ) ^ (m - k) * (((m + k + 1) / 2 : ℕ) : ℤ) *
                (Nat.choose ((m + k) / 2) k : ℤ) * (a : ℤ) ^ k * (b : ℤ) ^ ((m - k) / 2)) =
            ∑ k ∈ Finset.range (m + 1),
              (-1 : ℤ) ^ (m + 2 - k) * (((m + k + 1) / 2 : ℕ) : ℤ) *
                (Nat.choose ((m + k) / 2) k : ℤ) * (a : ℤ) ^ k * (b : ℤ) ^ ((m + 2 - k) / 2) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hp1 : m + 2 - k = (m - k) + 2 := by omega
        have hp2 : (m + 2 - k) / 2 = (m - k) / 2 + 1 := by omega
        have hneg : (-1 : ℤ) ^ (m - k + 2) = (-1 : ℤ) ^ (m - k) := by
          rw [pow_add]
          norm_num
        rw [hp2, hp1, hneg, pow_succ]
        ring
      rw [hsub]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
      rw [Finset.mem_range] at hk hnot
      have hlt : (m + k) / 2 < k := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    have hsum12 :
        (a : ℤ) * E (m + 1) + (b : ℤ) * E m =
          ∑ k ∈ Finset.range (m + 3),
            (-1 : ℤ) ^ (m + 2 - k) * (((m + k + 1) / 2 : ℕ) : ℤ) *
              (Nat.choose ((m + 2 + k) / 2) k : ℤ) *
              (a : ℤ) ^ k * (b : ℤ) ^ ((m + 2 - k) / 2) := by
      rw [hpart1, hpart2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases k with
      | zero =>
        simp
      | succ j =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have htop : (m + 2 + (j + 1)) / 2 = (m + (j + 1)) / 2 + 1 := by omega
        rw [htop, Nat.choose_succ_succ']
        push_cast
        ring
    have hdiff :
        (horadamCount a b (m + 2) : ℤ) - (horadamCount a b (m + 1) : ℤ) =
          ∑ k ∈ Finset.range (m + 3),
            (-1 : ℤ) ^ (m + 2 - k) * (Nat.choose ((m + 2 + k) / 2) k : ℤ) *
              (a : ℤ) ^ k * (b : ℤ) ^ ((m + 2 - k) / 2) :=
      horadamCount_succ_sub_eq_sum_choose a b (m + 1)
    rw [add_sub_assoc, hdiff, hsum12]
    change _ = E (m + 2)
    simp only [E, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : m + 1 + 1 = m + 2 := rfl
    have h2 : (m + 2 + k + 1) / 2 = (m + k + 1) / 2 + 1 := by omega
    rw [h1, h2]
    push_cast
    ring

private lemma ceil_div_two_nat (m : ℕ) :
    Int.ceil ((m : ℚ) / 2) = (((m + 1) / 2 : ℕ) : ℤ) := by
  rw [Int.ceil_eq_iff]
  have h1 : (2 : ℚ) * (((m + 1) / 2 : ℕ) : ℚ) ≤ (m : ℚ) + 1 := by
    exact_mod_cast Nat.mul_div_le (m + 1) 2
  have h2 : (m : ℚ) ≤ 2 * (((m + 1) / 2 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : m ≤ 2 * ((m + 1) / 2))
  simp only [Int.cast_natCast]
  constructor <;> linarith

private lemma floor_div_two_nat (m : ℕ) :
    (Int.floor ((m : ℚ) / 2)).toNat = m / 2 := by
  have hfl : Int.floor ((m : ℚ) / 2) = ((m / 2 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have h1 : (2 : ℚ) * ((m / 2 : ℕ) : ℚ) ≤ m := by
      exact_mod_cast Nat.mul_div_le m 2
    have h2 : (m : ℚ) < 2 * ((m / 2 : ℕ) : ℚ) + 2 := by
      exact_mod_cast (by omega : m < 2 * (m / 2) + 2)
    simp only [Int.cast_natCast]
    constructor <;> linarith
  rw [hfl, Int.toNat_natCast]

/-- Integer ceiling / floor cast form of Theorem 5 matching the exact notation
$\lceil (n+k)/2 \rceil$, $\lfloor (n+k)/2 \rfloor$, and $\lfloor (n-k)/2 \rfloor$ in `main.tex`. -/
theorem horadamEdgeCount_eq_sum_choose_ceil_floor {a : ℕ} (ha : 1 ≤ a) (b n : ℕ) :
    (horadamEdgeCount a b n : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - k) *
          Int.ceil (((n + k : ℕ) : ℚ) / 2) *
          (Nat.choose (Int.floor (((n + k : ℕ) : ℚ) / 2)).toNat k : ℤ) *
          (a : ℤ) ^ k * (b : ℤ) ^ (Int.floor (((n - k : ℕ) : ℚ) / 2)).toNat := by
  rw [horadamEdgeCount_eq_sum_choose ha b n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ceil_div_two_nat, floor_div_two_nat, floor_div_two_nat]

/-! ### 6. Derivative identity at `a = 2`, Pell specialization, and witnesses -/

/-- Generating-function derivative identity at `a = 2` (`main.tex` line 640):
$2 E(X) = X S'(X)$ in `PowerSeries ℤ`. -/
theorem two_mul_horadamEdgePowerSeries_two_left (b : ℕ) :
    2 * horadamEdgePowerSeries 2 b =
      PowerSeries.X * PowerSeries.derivative (horadamSeqPowerSeries 2 b) := by
  set S : PowerSeries ℤ := horadamSeqPowerSeries 2 b
  set D : PowerSeries ℤ :=
    1 - PowerSeries.C (2 : ℤ) * PowerSeries.X - PowerSeries.C (b : ℤ) * PowerSeries.X ^ 2
  have hS : D * S = 1 := denom_mul_horadamSeqPowerSeries 2 b
  have hd : PowerSeries.derivative (D * S) = 0 := by
    rw [hS, PowerSeries.derivative_one]
  have hleib :
      PowerSeries.derivative (D * S) =
        D * PowerSeries.derivative S + PowerSeries.derivative D * S := by
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  have hdD :
      PowerSeries.derivative D =
        -(PowerSeries.C (2 : ℤ) + 2 * PowerSeries.C (b : ℤ) * PowerSeries.X) := by
    dsimp only [D]
    rw [map_sub, map_sub, PowerSeries.derivative_one, Derivation.leibniz,
      Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X,
      PowerSeries.derivative_C, PowerSeries.derivative_pow, PowerSeries.derivative_X]
    simp only [smul_eq_mul, mul_zero, mul_one, Nat.cast_ofNat, zero_sub]
    ring
  rw [hleib, hdD] at hd
  have hDS' :
      D * PowerSeries.derivative S =
        (PowerSeries.C (2 : ℤ) + 2 * PowerSeries.C (b : ℤ) * PowerSeries.X) * S := by
    linear_combination hd
  have hS' :
      PowerSeries.derivative S =
        (PowerSeries.C (2 : ℤ) + 2 * PowerSeries.C (b : ℤ) * PowerSeries.X) * S ^ 2 := by
    calc
      PowerSeries.derivative S = (D * S) * PowerSeries.derivative S := by rw [hS, one_mul]
      _ = S * (D * PowerSeries.derivative S) := by ring
      _ = S * ((PowerSeries.C (2 : ℤ) + 2 * PowerSeries.C (b : ℤ) * PowerSeries.X) * S) := by
        rw [hDS']
      _ = (PowerSeries.C (2 : ℤ) + 2 * PowerSeries.C (b : ℤ) * PowerSeries.X) * S ^ 2 := by ring
  rw [horadamEdgePowerSeries_eq_mul_sq (by decide : 1 ≤ 2) b, hS']
  norm_num
  ring

/-- Edge-count identity at `a = 2` (`main.tex` line 641):
$2 e^{2,b}_n = n s^{2,b}_n$ for every `b n : ℕ`. -/
theorem two_mul_horadamEdgeCount_two_left (b n : ℕ) :
    2 * horadamEdgeCount 2 b n = n * horadamCount 2 b n := by
  have h := congrArg (PowerSeries.coeff n) (two_mul_horadamEdgePowerSeries_two_left b)
  rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul] at h
  cases n with
  | zero =>
    simp at h ⊢
  | succ m =>
    simp only [coeff_horadamEdgePowerSeries, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, coeff_horadamSeqPowerSeries] at h
    have hz : ((2 * horadamEdgeCount 2 b (m + 1) : ℕ) : ℤ) =
        (((m + 1) * horadamCount 2 b (m + 1) : ℕ) : ℤ) := by
      push_cast
      linarith
    exact Nat.cast_injective hz

/-- The Pell sequence $P_n$ (OEIS A000129): $P_0 = 0$, $P_1 = 1$, and
$P_{n+2} = 2 P_{n+1} + P_n$. -/
def pellSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pellSeq (n + 1) + pellSeq n

/-- Definitional unfolding of `pellSeq`. -/
theorem pellSeq_def (n : ℕ) :
    pellSeq n = match n with
      | 0 => 0
      | 1 => 1
      | m + 2 => 2 * pellSeq (m + 1) + pellSeq m := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Base value `pellSeq 0 = 0`. -/
@[simp, grind =]
theorem pellSeq_zero : pellSeq 0 = 0 := by rfl

/-- Base value `pellSeq 1 = 1`. -/
@[simp, grind =]
theorem pellSeq_one : pellSeq 1 = 1 := by rfl

/-- Second-order recurrence `pellSeq (n + 2) = 2 * pellSeq (n + 1) + pellSeq n`. -/
@[simp, grind =]
theorem pellSeq_add_two (n : ℕ) : pellSeq (n + 2) = 2 * pellSeq (n + 1) + pellSeq n := by rfl

/-- Shifted identification `pellSeq (n + 1) = horadamCount 2 1 n`. -/
theorem pellSeq_succ_eq_horadamCount (n : ℕ) : pellSeq (n + 1) = horadamCount 2 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [pellSeq_add_two, ih1, ih0, horadamCount_add_two, one_mul]

/-- Pell cube edge-count identity (`main.tex` line 641):
$2 e^{2,1}_n = n P_{n+1}$. -/
theorem two_mul_horadamEdgeCount_two_one (n : ℕ) :
    2 * horadamEdgeCount 2 1 n = n * pellSeq (n + 1) := by
  rw [pellSeq_succ_eq_horadamCount]
  exact two_mul_horadamEdgeCount_two_left 1 n

/-- Binomial and Pell edge-count identity (`main.tex` line 641):
$2 \sum_{k=0}^n (-1)^{n-k} \lceil (n+k)/2 \rceil \binom{\lfloor (n+k)/2 \rfloor}{k} 2^k
= n P_{n+1}$. -/
theorem two_mul_horadamEdgeCount_two_one_eq_sum_choose (n : ℕ) :
    2 * (∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n - k) * (((n + k + 1) / 2 : ℕ) : ℤ) *
        (Nat.choose ((n + k) / 2) k : ℤ) * 2 ^ k) =
      (n : ℤ) * pellSeq (n + 1) := by
  have h1 := horadamEdgeCount_eq_sum_choose (by decide : 1 ≤ 2) 1 n
  have h2 : 2 * (horadamEdgeCount 2 1 n : ℤ) = (n : ℤ) * (pellSeq (n + 1) : ℤ) := by
    exact_mod_cast two_mul_horadamEdgeCount_two_one n
  rw [← h2, h1]
  simp only [Nat.cast_ofNat, Nat.cast_one, one_pow, mul_one]

/-! ### 7. Concrete sanity checks and boundary witness -/

/-- Boundary witness (`a = 0, b = 2, n = 2`): $\Pi^{0,2}_2 \simeq_g P_2$ has $1$ edge, whereas the
paper's unguarded formula $2a^2 - 2a + b$ evaluates to $2 \ne 1$. -/
example : horadamEdgeCount 0 2 2 = 1 ∧ 2 * 0 ^ 2 - 2 * 0 + 2 = 2 := by
  exact ⟨horadamEdgeCount_zero_left_two 2, by decide⟩

/-- Jacobsthal cube $\Pi^{1,2}_5$ has $32$ edges ($2 \sum_{k=0}^5 J_k J_{5-k} = 32$). -/
example : horadamEdgeCount 1 2 5 = 32 := by
  rw [horadamEdgeCount_one_two]
  decide

/-- Horadam cube $\Pi^{3,2}_3$ has $74$ edges ($3 \cdot 27 - 3 \cdot 9 + 4 \cdot 6 - 4 = 74$). -/
example : horadamEdgeCount 3 2 3 = 74 := by
  have h := horadamEdgeCount_three (by decide : 1 ≤ 3) 2
  norm_num at h
  have h74 : (horadamEdgeCount 3 2 3 : ℤ) = 74 := by linarith
  exact Nat.cast_injective h74

/-- Pell specialization check at $n = 4$: $2 e^{2,1}_4 = 4 P_5 = 4 \cdot 29 = 116$, so
$e^{2,1}_4 = 58$. -/
example : horadamEdgeCount 2 1 4 = 58 ∧ pellSeq 5 = 29 := by
  have h := two_mul_horadamEdgeCount_two_one 4
  have hp : pellSeq 5 = 29 := by decide
  change 2 * horadamEdgeCount 2 1 4 = 4 * pellSeq 5 at h
  omega

end Papers.arxiv_2410_03193
