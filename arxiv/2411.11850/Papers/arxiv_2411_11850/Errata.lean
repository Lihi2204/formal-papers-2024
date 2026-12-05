module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waqar Ali, Mohamad Nazri Bin Husin,
   Muhammad Faisal Nadeem, "Extremal Values of the Atom-Bond Connectivity Index for Trees with
   Given Roman Domination Numbers", arXiv:2411.11850 (v1), https://arxiv.org/abs/2411.11850.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.RomanDominationFamilies
public import PaperLib.Combinatorics.TopologicalIndex.AtomBondConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Source Discrepancies for `arXiv:2411.11850v1`

Formal Lean 4 counterexamples documenting every genuine mathematical discrepancy in Ali, Husin,
and Nadeem (*Extremal Values of the Atom-Bond Connectivity Index for Trees with Given Roman
Domination Numbers*, `arXiv:2411.11850v1`):

1. `erratum_lem2_increasing`: for $b = 3 \ge 2$, the neighbor-degree shift
   $$q(a) = \sqrt{\frac{a + b - 2}{ab}} - \sqrt{\frac{a + b - 3}{(a - 1)b}}$$
   satisfies $q(3) < q(4)$, refuting Lemma 2's assertion that $q(a)$ decreases in $a \ge 3$.
2. `erratum_lem6_boundary`: at $a = 4 \ge 4$ and $b = 3 \le \lceil 2 \cdot 4 / 3 \rceil$,
   $$m(4) = \sqrt{a - b - 1}\sqrt{a - b - 2} - \sqrt{a - b + 1}\sqrt{a - b} = -\sqrt{2} > -2,$$
   refuting Lemma 6's strict bound $m(a) < -2$ when $a - b = 1$.
3. `erratum_them2_order_two`: $ABC(P_2) = 0 < 1/\sqrt{2} = f_{\min}(2, 2)$, refuting Theorem 2 at
   $n = 2$.
4. `erratum_them3_order_one`: $f_{\max}(1, 1) = 1/2 - 3/\sqrt{5} < 0 = ABC(P_1)$, refuting
   Theorem 3 at $n = 1$.
5. `erratum_them3_fMax_four_three`: $f_{\max}(4, 3) = \sqrt{2} + 3/\sqrt{5} - 1/2 \approx 2.2559$,
   correcting the misprint $f_{\max}(4, 3) = 2.44$ in Section 3.
6. `counterexampleTree13` and `erratum_them2_counterexample_order_thirteen`: an explicit
   $13$-vertex tree $T$ with spine $0 - 1 - 2$ and five pendant $P_3$ legs achieving
   $\gamma_R(T) = 10$ and $ABC(T) = 10/\sqrt{2} + 4/3 < 13/\sqrt{2} - 3/4 = f_{\min}(13, 10)$,
   demonstrating that Theorem 2 requires additional structural hypotheses beyond
   $n \ge 3$ and $\lceil 2n / 3 \rceil \le \gamma_R(T)$.
-/

public section

namespace Papers.arxiv_2411_11850

open SimpleGraph
open scoped Finset

/-! ### 1. Calculus and Small-Order Boundary Counterexamples -/

/-- Refutation of Lemma 2: for $b = 3 \ge 2$, the shift $q(a)$ satisfies $q(3) < q(4)$,
contradicting the claim that $q(a)$ is decreasing in $a \ge 3$. -/
theorem erratum_lem2_increasing :
    let q : ℝ → ℝ := fun a ↦
      Real.sqrt ((a + 3 - 2) / (a * 3)) - Real.sqrt ((a + 3 - 3) / ((a - 1) * 3))
    q 3 < q 4 := by
  dsimp only
  have h49 : Real.sqrt (((3 : ℝ) + 3 - 2) / (3 * 3)) = 2 / 3 := by
    rw [show ((3 : ℝ) + 3 - 2) / (3 * 3) = (2 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h36 : Real.sqrt (((3 : ℝ) + 3 - 3) / ((3 - 1) * 3)) = Real.sqrt (1 / 2) := by
    congr 1; norm_num
  have h49' : Real.sqrt (((4 : ℝ) + 3 - 3) / ((4 - 1) * 3)) = 2 / 3 := by
    rw [show ((4 : ℝ) + 3 - 3) / ((4 - 1) * 3) = (2 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h512 : Real.sqrt (((4 : ℝ) + 3 - 2) / (4 * 3)) = Real.sqrt (5 / 12) := by
    congr 1; norm_num
  rw [h49, h36, h49', h512]
  have hs1 : (7 : ℝ) / 10 < Real.sqrt (1 / 2) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2 : (16 : ℝ) / 25 < Real.sqrt (5 / 12) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

/-- Refutation of Lemma 6 at the boundary $a - b = 1$: for $a = 4 \ge 4$ and
$b = 3 \le \lceil 2 \cdot 4 / 3 \rceil$, $m(4) = -\sqrt{2} > -2$. -/
theorem erratum_lem6_boundary :
    let m : ℝ → ℝ := fun a ↦
      Real.sqrt (a - 3 - 1) * Real.sqrt (a - 3 - 2) -
        Real.sqrt (a - 3 + 1) * Real.sqrt (a - 3)
    (-2) < m 4 := by
  dsimp only
  have h0 : Real.sqrt ((4 : ℝ) - 3 - 1) = 0 := by norm_num
  have h2 : Real.sqrt ((4 : ℝ) - 3 + 1) = Real.sqrt 2 := by congr 1; norm_num
  have h1 : Real.sqrt ((4 : ℝ) - 3) = 1 := by norm_num
  rw [h0, h2, h1]
  have hsq2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

/-- Refutation of Theorem 2 at $n = 2$: $ABC(P_2) = 0 < 1/\sqrt{2} = f_{\min}(2, 2)$. -/
theorem erratum_them2_order_two :
    (pathGraph 2).abcIndex <
      (1 / Real.sqrt 2) * (2 - 1) +
        (⌈(2 * (2 : ℝ)) / 3⌉ : ℝ) * (3 / 4 - 1 / Real.sqrt 2) +
        ((pathGraph 2).romanDominationNumber : ℝ) * (1 / Real.sqrt 2 - 3 / 4) := by
  rw [abcIndex_pathGraph_two, romanDominationNumber_pathGraph]
  have hceil : (⌈(2 * (2 : ℝ)) / 3⌉ : ℤ) = 2 := by
    rw [Int.ceil_eq_iff]
    norm_num
  rw [hceil]
  norm_num
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  linarith

/-- Refutation of Theorem 3 at $n = 1$: $f_{\max}(1, 1) = 1/2 - 3/\sqrt{5} < 0 = ABC(P_1)$. -/
theorem erratum_them3_order_one :
    Real.sqrt ((1 : ℝ) - ((pathGraph 1).romanDominationNumber : ℝ) + 1) *
        Real.sqrt ((1 : ℝ) - ((pathGraph 1).romanDominationNumber : ℝ)) -
      (((pathGraph 1).romanDominationNumber : ℝ) - 2) * (1 / 2 - 3 / Real.sqrt 5) <
      (pathGraph 1).abcIndex := by
  rw [abcIndex_pathGraph_one, romanDominationNumber_pathGraph]
  norm_num
  have hsq5 : Real.sqrt 5 < 6 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num) hpos]
  linarith

/-- Correction of the numerical misprint $f_{\max}(4, 3) = 2.44$ in Section 3:
$f_{\max}(4, 3) = \sqrt{2} + 3/\sqrt{5} - 1/2 \in (2.25, 2.44)$. -/
theorem erratum_them3_fMax_four_three :
    let f43 :=
      Real.sqrt ((4 : ℝ) - 3 + 1) * Real.sqrt ((4 : ℝ) - 3) -
        (3 - 2) * (1 / 2 - 3 / Real.sqrt 5)
    f43 ≠ 244 / 100 ∧ 225 / 100 < f43 := by
  dsimp only
  have h2 : Real.sqrt ((4 : ℝ) - 3 + 1) = Real.sqrt 2 := by congr 1; norm_num
  have h1 : Real.sqrt ((4 : ℝ) - 3) = 1 := by norm_num
  rw [h2, h1]
  have hpos5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_lo : (141 : ℝ) / 100 < Real.sqrt 2 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsq2_hi : Real.sqrt 2 < 142 / 100 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsq5_hi : Real.sqrt 5 < 150 / 67 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsq5_lo : (20 : ℝ) / 9 < Real.sqrt 5 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hdiv_lo : (134 : ℝ) / 100 < 3 / Real.sqrt 5 := by
    rw [div_lt_div_iff₀ (by norm_num) hpos5]
    linarith
  have hdiv_hi : 3 / Real.sqrt 5 < (135 : ℝ) / 100 := by
    rw [div_lt_div_iff₀ hpos5 (by norm_num)]
    linarith
  refine ⟨ne_of_lt ?_, ?_⟩ <;> linarith

/-! ### 2. 13-Vertex Counterexample Tree to Theorem 2 -/

/-- Symmetric adjacency predicate on `Fin 13` for the 13-vertex counterexample tree:
spine `0 - 1 - 2` with five pendant $P_3$ legs `(3, 4)`, `(5, 6)`, `(7, 8)`, `(9, 10)`,
`(11, 12)`. -/
abbrev tree13Adj (u v : Fin 13) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 | 1, 2 | 2, 1
  | 0, 3 | 3, 0 | 3, 4 | 4, 3
  | 0, 5 | 5, 0 | 5, 6 | 6, 5
  | 1, 7 | 7, 1 | 7, 8 | 8, 7
  | 2, 9 | 9, 2 | 9, 10 | 10, 9
  | 2, 11 | 11, 2 | 11, 12 | 12, 11 => true
  | _, _ => false

/-- Explicit 13-vertex tree with 3-vertex spine `0 - 1 - 2` and five pendant $P_3$ legs
`(3, 4)`, `(5, 6)` at `0`, `(7, 8)` at `1`, and `(9, 10)`, `(11, 12)` at `2`. -/
abbrev counterexampleTree13 : SimpleGraph (Fin 13) where
  Adj u v := tree13Adj u v = true
  symm := ⟨fun u v ↦ by revert u v; decide⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

instance instDecidableRelCounterexampleTree13Adj :
    DecidableRel counterexampleTree13.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (tree13Adj u v = true))

private lemma not_reachable_of_isolated {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hiso : ∀ w, ¬G.Adj w v) : ¬G.Reachable u v := by
  rintro ⟨p⟩
  have hlast : ∀ {a b : V} (r : G.Walk a b), a ≠ b → ∃ c, G.Adj c b := by
    intro a b r
    induction r with
    | nil => intro h; exact absurd rfl h
    | @cons x y z hxy r ih =>
      intro _
      by_cases hyz : y = z
      · subst hyz; exact ⟨x, hxy⟩
      · exact ih hyz
  obtain ⟨c, hc⟩ := hlast p hne
  exact hiso c hc

private structure BoolGraph13 where
  adj : Fin 13 → Fin 13 → Bool
  symm : ∀ u v, adj u v = true → adj v u = true
  loopless : ∀ u, adj u u ≠ true

private abbrev BoolGraph13.toSimpleGraph (G : BoolGraph13) : SimpleGraph (Fin 13) where
  Adj u v := G.adj u v = true
  symm := ⟨fun u v h ↦ G.symm u v h⟩
  loopless := ⟨fun u h ↦ G.loopless u h⟩

private abbrev setEdgeBool13 (adj : Fin 13 → Fin 13 → Bool) (a b : Fin 13)
    (u v : Fin 13) : Bool :=
  adj u v || (u == a && v == b) || (u == b && v == a)

private def BoolGraph13.setEdge (G : BoolGraph13) (a b : Fin 13) (hab : a ≠ b) :
    BoolGraph13 where
  adj := setEdgeBool13 G.adj a b
  symm u v h := by
    simp only [setEdgeBool13, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
    rcases h with (h1 | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact Or.inl (Or.inl (G.symm u v h1))
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
  loopless u h := by
    simp only [setEdgeBool13, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (h1 | ⟨rfl, h2⟩) | ⟨rfl, h2⟩
    · exact G.loopless u h1
    · exact hab h2
    · exact hab h2.symm

private lemma BoolGraph13.setEdge_toSimpleGraph_eq_sup (G : BoolGraph13) (a b : Fin 13)
    (hab : a ≠ b) :
    (G.setEdge a b hab).toSimpleGraph = G.toSimpleGraph ⊔ edge a b := by
  ext u v
  simp only [BoolGraph13.toSimpleGraph, BoolGraph13.setEdge, setEdgeBool13, sup_adj,
    edge_adj, ne_eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ((h | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hab.symm⟩
  · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr ⟨rfl, rfl⟩

private lemma BoolGraph13.isAcyclic_setEdge_of_isolated {G : BoolGraph13}
    (hacyc : G.toSimpleGraph.IsAcyclic) {a b : Fin 13} (hab : a ≠ b)
    (hiso : ∀ w : Fin 13, G.adj w b ≠ true) :
    (G.setEdge a b hab).toSimpleGraph.IsAcyclic := by
  rw [BoolGraph13.setEdge_toSimpleGraph_eq_sup]
  exact hacyc.sup_edge_of_not_reachable (not_reachable_of_isolated hab hiso)

private abbrev bg0 : BoolGraph13 := ⟨fun _ _ ↦ false, by decide, by decide⟩

private lemma isAcyclic_counterexampleTree13 : counterexampleTree13.IsAcyclic := by
  let bg1 := bg0.setEdge 0 1 (by decide)
  let bg2 := bg1.setEdge 1 2 (by decide)
  let bg3 := bg2.setEdge 0 3 (by decide)
  let bg4 := bg3.setEdge 3 4 (by decide)
  let bg5 := bg4.setEdge 0 5 (by decide)
  let bg6 := bg5.setEdge 5 6 (by decide)
  let bg7 := bg6.setEdge 1 7 (by decide)
  let bg8 := bg7.setEdge 7 8 (by decide)
  let bg9 := bg8.setEdge 2 9 (by decide)
  let bg10 := bg9.setEdge 9 10 (by decide)
  let bg11 := bg10.setEdge 2 11 (by decide)
  let bg12 := bg11.setEdge 11 12 (by decide)
  have h0 : bg0.toSimpleGraph.IsAcyclic :=
    (show bg0.toSimpleGraph = ⊥ by ext u v; simp) ▸ isAcyclic_bot
  have h1 := bg0.isAcyclic_setEdge_of_isolated h0 (a := 0) (b := 1) (by decide) (by decide)
  have h2 := bg1.isAcyclic_setEdge_of_isolated h1 (a := 1) (b := 2) (by decide) (by decide)
  have h3 := bg2.isAcyclic_setEdge_of_isolated h2 (a := 0) (b := 3) (by decide) (by decide)
  have h4 := bg3.isAcyclic_setEdge_of_isolated h3 (a := 3) (b := 4) (by decide) (by decide)
  have h5 := bg4.isAcyclic_setEdge_of_isolated h4 (a := 0) (b := 5) (by decide) (by decide)
  have h6 := bg5.isAcyclic_setEdge_of_isolated h5 (a := 5) (b := 6) (by decide) (by decide)
  have h7 := bg6.isAcyclic_setEdge_of_isolated h6 (a := 1) (b := 7) (by decide) (by decide)
  have h8 := bg7.isAcyclic_setEdge_of_isolated h7 (a := 7) (b := 8) (by decide) (by decide)
  have h9 := bg8.isAcyclic_setEdge_of_isolated h8 (a := 2) (b := 9) (by decide) (by decide)
  have h10 := bg9.isAcyclic_setEdge_of_isolated h9 (a := 9) (b := 10) (by decide) (by decide)
  have h11 := bg10.isAcyclic_setEdge_of_isolated h10 (a := 2) (b := 11) (by decide) (by decide)
  have h12 := bg11.isAcyclic_setEdge_of_isolated h11 (a := 11) (b := 12) (by decide) (by decide)
  exact (show counterexampleTree13 = bg12.toSimpleGraph by ext u v; revert u v; decide) ▸ h12

private lemma reachable_zero_counterexampleTree13 (v : Fin 13) :
    counterexampleTree13.Reachable 0 v := by
  have step : ∀ {a b : Fin 13}, counterexampleTree13.Adj a b →
      counterexampleTree13.Reachable 0 a → counterexampleTree13.Reachable 0 b :=
    fun h r ↦ r.trans (Adj.reachable h)
  have r0 : counterexampleTree13.Reachable 0 0 := Reachable.refl 0
  have r1 : counterexampleTree13.Reachable 0 1 := step (by decide) r0
  have r2 : counterexampleTree13.Reachable 0 2 := step (by decide) r1
  have r3 : counterexampleTree13.Reachable 0 3 := step (by decide) r0
  have r5 : counterexampleTree13.Reachable 0 5 := step (by decide) r0
  have r7 : counterexampleTree13.Reachable 0 7 := step (by decide) r1
  have r9 : counterexampleTree13.Reachable 0 9 := step (by decide) r2
  have r11 : counterexampleTree13.Reachable 0 11 := step (by decide) r2
  fin_cases v
  exacts [r0, r1, r2, r3, step (by decide) r3, r5, step (by decide) r5,
    r7, step (by decide) r7, r9, step (by decide) r9, r11, step (by decide) r11]

/-- `counterexampleTree13` is a tree on `13` vertices. -/
theorem isTree_counterexampleTree13 : counterexampleTree13.IsTree where
  connected := Connected.mk fun u v ↦
    (reachable_zero_counterexampleTree13 u).symm.trans (reachable_zero_counterexampleTree13 v)
  isAcyclic := isAcyclic_counterexampleTree13

private abbrev tree13EdgeFinset : Finset (Sym2 (Fin 13)) :=
  Finset.cons s(0, 1) (Finset.cons s(1, 2) (Finset.cons s(0, 3) (Finset.cons s(3, 4)
    (Finset.cons s(0, 5) (Finset.cons s(5, 6) (Finset.cons s(1, 7) (Finset.cons s(7, 8)
      (Finset.cons s(2, 9) (Finset.cons s(9, 10) (Finset.cons s(2, 11)
        (Finset.cons s(11, 12) ∅ (by decide)) (by decide)) (by decide)) (by decide))
      (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide))
    (by decide)) (by decide)

private lemma edgeFinset_counterexampleTree13 :
    counterexampleTree13.edgeFinset = tree13EdgeFinset := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_cons, Finset.notMem_empty,
      or_false, Sym2.eq_iff]
    revert u v
    decide

private lemma abcWeight_three_three : abcWeight 3 3 = 2 / 3 := by
  rw [abcWeight_def, show ((3 : ℝ) + 3 - 2) / (3 * 3) = (2 / 3) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private lemma abcWeight_three_two : abcWeight 3 2 = 1 / Real.sqrt 2 := by
  rw [abcWeight_def, show ((3 : ℝ) + 2 - 2) / (3 * 2) = 1 / 2 by norm_num,
    Real.sqrt_div (by norm_num), Real.sqrt_one]

private lemma abcWeight_two_one : abcWeight 2 1 = 1 / Real.sqrt 2 := by
  rw [abcWeight_def, show ((2 : ℝ) + 1 - 2) / (2 * 1) = 1 / 2 by norm_num,
    Real.sqrt_div (by norm_num), Real.sqrt_one]

/-- Exact atom-bond connectivity index of `counterexampleTree13`:
$ABC(T) = 10 / \sqrt{2} + 4 / 3$. -/
theorem abcIndex_counterexampleTree13 :
    counterexampleTree13.abcIndex = 10 / Real.sqrt 2 + 4 / 3 := by
  rw [abcIndex_eq_sum_edgeFinset, edgeFinset_counterexampleTree13]
  simp only [Finset.sum_cons, Finset.sum_empty, Sym2.lift_mk]
  have hdeg : ∀ v : Fin 13, counterexampleTree13.degree v =
      match v.val with
      | 0 | 1 | 2 => 3
      | 3 | 5 | 7 | 9 | 11 => 2
      | _ => 1 := by
    intro v
    fin_cases v <;> decide
  simp only [hdeg]
  dsimp
  simp only [Nat.cast_ofNat, Nat.cast_one, abcWeight_three_three, abcWeight_three_two,
    abcWeight_two_one]
  ring

private abbrev tree13RomanWitness : Fin 13 → ℕ
  | 3 | 5 | 7 | 9 | 11 => 2
  | _ => 0

private lemma isRomanDomination_tree13RomanWitness :
    counterexampleTree13.IsRomanDomination tree13RomanWitness := by
  rw [isRomanDomination_iff]
  decide

private lemma leg_pair_bound {f : Fin 13 → ℕ}
    (hf : counterexampleTree13.IsRomanDomination f) {u a b : Fin 13}
    (hleaf : ∀ w, counterexampleTree13.Adj b w → w = a)
    (hmid : ∀ w, counterexampleTree13.Adj a w → w = u ∨ w = b) :
    (2 ≤ f a + f b) ∨ (f a = 0 ∧ f b = 1 ∧ f u = 2) := by
  by_cases hb0 : f b = 0
  · obtain ⟨w, hw2, hadj⟩ := hf.exists_adj_eq_two hb0
    have hwa : w = a := hleaf w hadj
    subst hwa
    omega
  · have hb_le : f b ≤ 2 := hf.le_two b
    by_cases ha0 : f a = 0
    · by_cases hb2 : f b = 2
      · left; omega
      · have hb1 : f b = 1 := by omega
        obtain ⟨w, hw2, hadj⟩ := hf.exists_adj_eq_two ha0
        rcases hmid w hadj with rfl | rfl
        · right; exact ⟨ha0, hb1, hw2⟩
        · exfalso; omega
    · left; omega

private lemma sum_fin_thirteen (g : Fin 13 → ℕ) :
    ∑ i : Fin 13, g i =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 + g 12 := by
  simp [Fin.sum_univ_succ]
  omega

/-- Exact Roman domination number of `counterexampleTree13`: $\gamma_R(T) = 10$. -/
theorem romanDominationNumber_counterexampleTree13 :
    counterexampleTree13.romanDominationNumber = 10 := by
  refine le_antisymm ?_ ?_
  · calc
      counterexampleTree13.romanDominationNumber ≤ ∑ v : Fin 13, tree13RomanWitness v :=
        counterexampleTree13.romanDominationNumber_le_of_isRomanDomination
          isRomanDomination_tree13RomanWitness
      _ = 10 := by decide
  · obtain ⟨f, hf, hwt⟩ :=
      counterexampleTree13.exists_isRomanDomination_sum_eq_romanDominationNumber
    rw [← hwt, sum_fin_thirteen]
    have h34 := leg_pair_bound hf (u := 0) (a := 3) (b := 4)
      (by intro w; revert w; decide) (by intro w; revert w; decide)
    have h56 := leg_pair_bound hf (u := 0) (a := 5) (b := 6)
      (by intro w; revert w; decide) (by intro w; revert w; decide)
    have h78 := leg_pair_bound hf (u := 1) (a := 7) (b := 8)
      (by intro w; revert w; decide) (by intro w; revert w; decide)
    have h910 := leg_pair_bound hf (u := 2) (a := 9) (b := 10)
      (by intro w; revert w; decide) (by intro w; revert w; decide)
    have h1112 := leg_pair_bound hf (u := 2) (a := 11) (b := 12)
      (by intro w; revert w; decide) (by intro w; revert w; decide)
    omega

/-- Counterexample to Theorem 2 at $n = 13$: `counterexampleTree13` is a tree on $13$
vertices with $\gamma_R(T) = 10 \ge \lceil 2 \cdot 13 / 3 \rceil = 9$, yet
$ABC(T) = 10/\sqrt{2} + 4/3 < 13/\sqrt{2} - 3/4 = f_{\min}(13, 10)$. -/
theorem erratum_them2_counterexample_order_thirteen :
    counterexampleTree13.abcIndex <
      (1 / Real.sqrt 2) * (13 - 1) +
        (⌈(2 * (13 : ℝ)) / 3⌉ : ℝ) * (3 / 4 - 1 / Real.sqrt 2) +
        (counterexampleTree13.romanDominationNumber : ℝ) * (1 / Real.sqrt 2 - 3 / 4) := by
  rw [abcIndex_counterexampleTree13, romanDominationNumber_counterexampleTree13]
  have hceil : (⌈(2 * (13 : ℝ)) / 3⌉ : ℤ) = 9 := by
    rw [Int.ceil_eq_iff]
    norm_num
  rw [hceil]
  have hpos2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 < 36 / 25 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hdiv : (25 : ℝ) / 12 < 3 / Real.sqrt 2 := by
    rw [div_lt_div_iff₀ (by norm_num) hpos2]
    linarith
  have hring :
      (1 / Real.sqrt 2) * ((13 : ℝ) - 1) +
        ((9 : ℤ) : ℝ) * (3 / 4 - 1 / Real.sqrt 2) +
        ((10 : ℕ) : ℝ) * (1 / Real.sqrt 2 - 3 / 4) -
        (10 / Real.sqrt 2 + 4 / 3) =
      3 / Real.sqrt 2 - 25 / 12 := by
    push_cast
    ring
  linarith

end Papers.arxiv_2411_11850
