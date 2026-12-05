module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Adenyo, Mireille E. Schnitzer,
   David Berger, Jason R. Guertin, Bernard Candas, and Denis Talbot, "Longitudinal efficient
   adjustment sets for time-varying treatment effect estimation in nonparametric causal
   graphical models" (arXiv metadata title: "Efficient adjustment sets for time-dependent
   treatment effect estimation in nonparametric causal graphical model"), arXiv:2410.01000v2,
   https://arxiv.org/abs/2410.01000. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01000.SWIG

/-!
# Benchmark Longitudinal Causal DAGs (Examples 1 and 2)

Formalization of the two benchmark longitudinal causal directed acyclic graphs studied in
`arXiv:2410.01000v2` under standard Lean axioms:
1. The seven-vertex two-stage confounding DAG (`Ex1Node`, `ex1DAG`), its SWIG sequential
   exchangeability classification (`ex1Table1Def1`, `ex1_isSWIGSeqExchangeable_iff`), Algorithm 1
   backward-elimination modified DAG (`ex1ModifiedDAG`), and the Table 1 Set 5 vs Set 14
   $d$-separations (`ex1_thm43_set5_vs_set14`).
2. The six-vertex Rotnitzky–Smucler DAG (`Ex2Node`, `ex2DAG`), its SWIG sequential exchangeability
   classification (`ex2Table2Def1`, `ex2_isSWIGSeqExchangeable_iff`), graphical non-comparability
   witnesses (`ex2_not_dSep_a1_h_given_a0_q`, `ex2_not_dSep_a0_h_given_r`), and the Table 2 Set 1
   and Set 8 vs Set 24 $d$-separations (`ex2_thm43_set1_and_set8_vs_set24`).

## Main declarations

- `Papers.«arxiv-2410.01000».Ex1Node`, `Papers.«arxiv-2410.01000».ex1DAG`,
  `Papers.«arxiv-2410.01000».isAcyclic_ex1DAG`, `Papers.«arxiv-2410.01000».ex1Trt`,
  `Papers.«arxiv-2410.01000».ex1_swig_ex1_part1_k0`,
  `Papers.«arxiv-2410.01000».ex1_swig_ex1_part1_k1`,
  `Papers.«arxiv-2410.01000».ex1Table1Def1`,
  `Papers.«arxiv-2410.01000».ex1_isSWIGSeqExchangeable_iff`,
  `Papers.«arxiv-2410.01000».ex1_isSWIGSeqExchangeable_table1`,
  `Papers.«arxiv-2410.01000».ex1_dSep_y_c02`,
  `Papers.«arxiv-2410.01000».ex1ModifiedDAG`,
  `Papers.«arxiv-2410.01000».ex1_not_dSep_modified_y_c02_given_a0`,
  `Papers.«arxiv-2410.01000».ex1_thm43_set5_vs_set14`
- `Papers.«arxiv-2410.01000».Ex2Node`, `Papers.«arxiv-2410.01000».ex2DAG`,
  `Papers.«arxiv-2410.01000».isAcyclic_ex2DAG`, `Papers.«arxiv-2410.01000».ex2Trt`,
  `Papers.«arxiv-2410.01000».ex2Table2Def1`,
  `Papers.«arxiv-2410.01000».ex2_isSWIGSeqExchangeable_iff`,
  `Papers.«arxiv-2410.01000».ex2_isSWIGSeqExchangeable_table2`,
  `Papers.«arxiv-2410.01000».ex2_dSep_a0_h_empty`,
  `Papers.«arxiv-2410.01000».ex2_dSep_y_a0_given_q_a1`,
  `Papers.«arxiv-2410.01000».ex2_dSep_y_a0_h_given_q_a1`,
  `Papers.«arxiv-2410.01000».ex2_not_dSep_a1_h_given_a0_q`,
  `Papers.«arxiv-2410.01000».ex2_thm43_set1_and_set8_vs_set24`

## Source correspondence

`Main.tex` (`arXiv:2410.01000v2`), Sections 2–4:
- Section 2 (`\label{fig1}`, `\label{ex:1}`): `Ex1Node`, `ex1DAG`, `ex1_swig_ex1_part1_k0`,
  `ex1_swig_ex1_part1_k1`.
- Section 3 (`\label{alg:1}`, `\label{ex:1c}`, `\label{fig2}`): `ex1_dSep_y_c02`,
  `ex1ModifiedDAG`, `ex1ModifiedDAG_adj_iff`, `ex1_not_dSep_modified_y_c02_given_a0`.
- Section 4 (`\label{ex:1d}`, `\label{tab:1}`, `\label{ex:2}`, `\label{fig4}`, `\label{tab:2}`):
  `ex1Table1Def1`, `ex1_isSWIGSeqExchangeable_iff`, `ex1_thm43_set5_vs_set14`, `Ex2Node`,
  `ex2DAG`, `ex2Table2Def1`, `ex2_isSWIGSeqExchangeable_iff`, `ex2_thm43_set1_and_set8_vs_set24`.
-/

public section

namespace Papers.arxiv_2410_01000

open Digraph Function Relation

private lemma forall_fin_two {P : Fin 2 → Prop} : (∀ k : Fin 2, P k) ↔ P 0 ∧ P 1 :=
  ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ k ↦ by fin_cases k <;> assumption⟩

private lemma fin_two_iUnion_le_zero {α : Type*} (f : Fin 2 → Set α) :
    (⋃ j ≤ (0 : Fin 2), f j) = f 0 := by ext x; simp

private lemma fin_two_iUnion_lt_zero {α : Type*} (f : Fin 2 → Set α) :
    (⋃ j < (0 : Fin 2), f j) = ∅ := by ext x; simp

private lemma fin_two_iUnion_le_one {α : Type*} (f : Fin 2 → Set α) :
    (⋃ j ≤ (1 : Fin 2), f j) = f 0 ∪ f 1 := by
  ext x; simp only [Set.mem_iUnion, Set.mem_union]
  exact ⟨fun ⟨j, _, hj⟩ ↦ by fin_cases j <;> [exact .inl hj; exact .inr hj],
    fun h ↦ h.elim (fun h0 ↦ ⟨0, by decide, h0⟩) (fun h1 ↦ ⟨1, by decide, h1⟩)⟩

private lemma fin_two_iUnion_lt_one {α : Type*} (f : Fin 2 → Set α) :
    (⋃ j < (1 : Fin 2), f j) = f 0 := by
  ext x; simp only [Set.mem_iUnion]
  exact ⟨fun ⟨j, hj, hxj⟩ ↦ by fin_cases j; exacts [hxj, (lt_irrefl _ hj).elim],
    fun h0 ↦ ⟨0, by decide, h0⟩⟩

/-! ### 1. Benchmark Longitudinal Causal DAG 1 (Seven-Vertex Two-Stage Confounding Graph) -/

section Example1

/-- Vertex set $\{C_{0,1}, C_{0,2}, A_0, C_{1,1}, C_{1,2}, A_1, Y\}$ of the seven-node two-stage
longitudinal causal graph. -/
inductive Ex1Node : Type
  | /-- Baseline covariate $C_{0,1}$. -/ c01
  | /-- Baseline covariate $C_{0,2}$. -/ c02
  | /-- Baseline treatment $A_0$. -/ a0
  | /-- Post-baseline covariate $C_{1,1}$. -/ c11
  | /-- Post-baseline covariate $C_{1,2}$. -/ c12
  | /-- Second-stage treatment $A_1$. -/ a1
  | /-- End-of-study outcome $Y$. -/ y
  deriving DecidableEq, Repr

/-- Explicit `Fintype` enumeration of the seven vertices of `Ex1Node`. -/
instance instFintypeEx1Node : Fintype Ex1Node where
  elems := {.c01, .c02, .a0, .c11, .c12, .a1, .y}
  complete := by rintro (_ | _ | _ | _ | _ | _ | _) <;> decide

/-- The seven-vertex longitudinal causal DAG with 11 directed arcs:
$C_{0,1} \to A_0$, $C_{0,1} \to C_{0,2}$, $C_{0,2} \to A_1$, $C_{0,2} \to C_{1,1}$,
$A_0 \to Y$, $A_0 \to A_1$, $A_0 \to C_{1,1}$, $C_{1,1} \to A_1$, $C_{1,1} \to C_{1,2}$,
$C_{1,2} \to Y$, and $A_1 \to Y$. -/
def ex1DAG : Digraph Ex1Node where
  Adj u v :=
    (u = .c01 ∧ v = .a0) ∨ (u = .c01 ∧ v = .c02) ∨
    (u = .c02 ∧ v = .a1) ∨ (u = .c02 ∧ v = .c11) ∨
    (u = .a0 ∧ v = .y) ∨ (u = .a0 ∧ v = .a1) ∨ (u = .a0 ∧ v = .c11) ∨
    (u = .c11 ∧ v = .a1) ∨ (u = .c11 ∧ v = .c12) ∨
    (u = .c12 ∧ v = .y) ∨ (u = .a1 ∧ v = .y)

lemma ex1DAG_def :
    ex1DAG = ⟨fun u v ↦
      (u = .c01 ∧ v = .a0) ∨ (u = .c01 ∧ v = .c02) ∨
      (u = .c02 ∧ v = .a1) ∨ (u = .c02 ∧ v = .c11) ∨
      (u = .a0 ∧ v = .y) ∨ (u = .a0 ∧ v = .a1) ∨ (u = .a0 ∧ v = .c11) ∨
      (u = .c11 ∧ v = .a1) ∨ (u = .c11 ∧ v = .c12) ∨
      (u = .c12 ∧ v = .y) ∨ (u = .a1 ∧ v = .y)⟩ := by rfl

@[simp, grind =]
lemma ex1DAG_adj (u v : Ex1Node) :
    ex1DAG.Adj u v ↔
      (u = .c01 ∧ v = .a0) ∨ (u = .c01 ∧ v = .c02) ∨
      (u = .c02 ∧ v = .a1) ∨ (u = .c02 ∧ v = .c11) ∨
      (u = .a0 ∧ v = .y) ∨ (u = .a0 ∧ v = .a1) ∨ (u = .a0 ∧ v = .c11) ∨
      (u = .c11 ∧ v = .a1) ∨ (u = .c11 ∧ v = .c12) ∨
      (u = .c12 ∧ v = .y) ∨ (u = .a1 ∧ v = .y) := by rfl

/-- Decidable adjacency relation on `ex1DAG`. -/
instance instDecidableRelEx1DAGAdj : DecidableRel ex1DAG.Adj :=
  fun u v ↦ decidable_of_iff
    ((u = .c01 ∧ v = .a0) ∨ (u = .c01 ∧ v = .c02) ∨
      (u = .c02 ∧ v = .a1) ∨ (u = .c02 ∧ v = .c11) ∨
      (u = .a0 ∧ v = .y) ∨ (u = .a0 ∧ v = .a1) ∨ (u = .a0 ∧ v = .c11) ∨
      (u = .c11 ∧ v = .a1) ∨ (u = .c11 ∧ v = .c12) ∨
      (u = .c12 ∧ v = .y) ∨ (u = .a1 ∧ v = .y)) (ex1DAG_adj u v).symm

/-- `ex1DAG` is directed acyclic. -/
theorem isAcyclic_ex1DAG : ex1DAG.IsAcyclic :=
  isAcyclic_of_topoRank
    (fun | .c01 => 0 | .c02 => 1 | .a0 => 2 | .c11 => 3 | .c12 => 4 | .a1 => 5 | .y => 6)
    (by intro u v huv; fin_cases u <;> fin_cases v <;> simp_all)

/-- Two-stage treatment node sequence `![.a0, .a1]` on `Ex1Node`. -/
def ex1Trt : Fin 2 → Ex1Node := ![.a0, .a1]

lemma ex1Trt_def : ex1Trt = ![.a0, .a1] := by rfl

@[simp, grind =]
lemma ex1Trt_zero : ex1Trt 0 = .a0 := by rfl

@[simp, grind =]
lemma ex1Trt_one : ex1Trt 1 = .a1 := by rfl

@[simp, grind =]
lemma range_ex1Trt : Set.range ex1Trt = {.a0, .a1} := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ by fin_cases k <;> [exact .inl hk.symm; exact .inr hk.symm],
    fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) (fun h1 ↦ ⟨1, h1.symm⟩)⟩

/-- The Single World Intervention Graph `swigDigraph ex1DAG ex1Trt` is directed acyclic. -/
theorem isAcyclic_swigDigraph_ex1DAG : (swigDigraph ex1DAG ex1Trt).IsAcyclic :=
  isAcyclic_swigDigraph isAcyclic_ex1DAG ex1Trt

private instance instDecidableRelEx1DeleteOut :
    DecidableRel (ex1DAG.deleteOutEdges ({.a0, .a1} : Set Ex1Node)).Adj := fun u v ↦
  decidable_of_iff (u ∉ ({.a0, .a1} : Finset Ex1Node) ∧ ex1DAG.Adj u v) (by simp)

private lemma ex1_deleteOut_dSep_k0 {Z0 : Set Ex1Node} (hZ0_sub : Z0 ⊆ {.c01, .c02})
    (hZ0_ne : Z0.Nonempty) :
    (ex1DAG.deleteOutEdges (Set.range ex1Trt)).DSeparated {.y} {.a0} Z0 := by
  rw [range_ex1Trt]
  have hacyc : (ex1DAG.deleteOutEdges ({.a0, .a1} : Set Ex1Node)).IsAcyclic :=
    isAcyclic_ex1DAG.deleteOutEdges _
  obtain ⟨w, hw⟩ := hZ0_ne
  rcases hZ0_sub hw with rfl | rfl
  · refine dSeparated_of_ancestral_moral_cut hacyc {.c01} {.c01, .c02, .a0, .c11, .c12, .y}
      {.y, .c12, .c11, .c02} (by simp) (by simp)
      (fun x hx ↦ by rcases hZ0_sub hx with rfl | rfl <;> simp)
      (by simpa using hw) (by simp) (by simp) (by decide)
  · refine dSeparated_of_ancestral_moral_cut hacyc {.c02} {.c01, .c02, .a0, .c11, .c12, .y}
      {.y, .c12, .c11} (by simp) (by simp)
      (fun x hx ↦ by rcases hZ0_sub hx with rfl | rfl <;> simp)
      (by simpa using hw) (by simp) (by simp) (by decide)

private lemma ex1_deleteOut_dSep_k1 {C : Set Ex1Node}
    (hC_hit : Ex1Node.c11 ∈ C ∨ Ex1Node.c12 ∈ C) :
    (ex1DAG.deleteOutEdges (Set.range ex1Trt)).DSeparated {.y} {.a1} C := by
  rw [range_ex1Trt]
  have hacyc : (ex1DAG.deleteOutEdges ({.a0, .a1} : Set Ex1Node)).IsAcyclic :=
    isAcyclic_ex1DAG.deleteOutEdges _
  rcases hC_hit with hc11 | hc12
  · exact dSeparated_of_moral_cut_subset hacyc {.c11} {.y, .c12}
      (by simpa using hc11) (by simp) (by simp) (by decide)
  · exact dSeparated_of_moral_cut_subset hacyc {.c12} {.y}
      (by simpa using hc12) (by simp) (by simp) (by decide)

/-- First-stage SWIG $d$-separation $Y^{\mathbf{a}} \perp\!\!\!\perp A_0 \mid C_{0,2}$ in
`swigDigraph ex1DAG ex1Trt` (with fixed interventional nodes `Set.range Sum.inr` blocked). -/
theorem ex1_swig_ex1_part1_k0 :
    (swigDigraph ex1DAG ex1Trt).DSeparated {.inl .y} {.inl .a0}
      ({.inl .c02} ∪ Set.range .inr) := by
  have heq : ({Sum.inl Ex1Node.c02} : Set (Ex1Node ⊕ Fin 2)) =
      Sum.inl '' ({.c02} : Set Ex1Node) := Set.image_singleton.symm
  rw [heq, dSeparated_swigDigraph_singleton_iff_deleteOutEdges]
  exact ex1_deleteOut_dSep_k0 (by simp) ⟨.c02, rfl⟩

/-- Second-stage SWIG $d$-separation
$Y^{\mathbf{a}} \perp\!\!\!\perp A_1^{a_0} \mid C_{1,2}^{a_0}, C_{0,2}, A_0$ in
`swigDigraph ex1DAG ex1Trt` (with fixed interventional nodes `Set.range Sum.inr` blocked). -/
theorem ex1_swig_ex1_part1_k1 :
    (swigDigraph ex1DAG ex1Trt).DSeparated {.inl .y} {.inl .a1}
      ({.inl .c12, .inl .c02, .inl .a0} ∪ Set.range .inr) := by
  have heq : ({Sum.inl Ex1Node.c12, Sum.inl .c02, Sum.inl .a0} : Set (Ex1Node ⊕ Fin 2)) =
      Sum.inl '' ({.c12, .c02, .a0} : Set Ex1Node) := by ext x; simp
  rw [heq, dSeparated_swigDigraph_singleton_iff_deleteOutEdges]
  exact ex1_deleteOut_dSep_k1 (.inr (by simp))

/-- The nine cumulative covariate adjustment families `(Z₀, Z₁)` on `ex1DAG` satisfying
`IsSWIGSeqExchangeable ex1DAG ex1Trt .y`, indexed by `Fin 9`. -/
def ex1Table1Def1 : Fin 9 → Fin 2 → Set Ex1Node
  | 0 => ![{.c01}, {.c11}] | 1 => ![{.c01}, {.c12}] | 2 => ![{.c01}, {.c11, .c12}]
  | 3 => ![{.c02}, {.c11}] | 4 => ![{.c02}, {.c12}] | 5 => ![{.c02}, {.c11, .c12}]
  | 6 => ![{.c01, .c02}, {.c11}] | 7 => ![{.c01, .c02}, {.c12}] | 8 => ![{.c01, .c02}, {.c11, .c12}]

lemma ex1Table1Def1_def (i : Fin 9) :
    ex1Table1Def1 i = match i with
      | 0 => ![{.c01}, {.c11}] | 1 => ![{.c01}, {.c12}] | 2 => ![{.c01}, {.c11, .c12}]
      | 3 => ![{.c02}, {.c11}] | 4 => ![{.c02}, {.c12}] | 5 => ![{.c02}, {.c11, .c12}]
      | 6 => ![{.c01, .c02}, {.c11}] | 7 => ![{.c01, .c02}, {.c12}]
      | 8 => ![{.c01, .c02}, {.c11, .c12}] := by rfl

/-- Complete characterization of sequential conditional exchangeability on `ex1DAG` over
time-ordered covariate subsets `Z 0 ⊆ {.c01, .c02}` and `Z 1 ⊆ {.c11, .c12}`: exchangeability holds
if and only if both `Z 0` and `Z 1` are nonempty. -/
theorem ex1_isSWIGSeqExchangeable_iff {Z : Fin 2 → Set Ex1Node}
    (hZ0 : Z 0 ⊆ {.c01, .c02}) (hZ1 : Z 1 ⊆ {.c11, .c12}) :
    IsSWIGSeqExchangeable ex1DAG ex1Trt .y Z ↔ (Z 0).Nonempty ∧ (Z 1).Nonempty := by
  rw [isSWIGSeqExchangeable_iff_deleteOutEdges, forall_fin_two,
    fin_two_iUnion_le_zero, fin_two_iUnion_lt_zero, Set.union_empty,
    fin_two_iUnion_le_one, fin_two_iUnion_lt_one, ex1Trt_zero, ex1Trt_one]
  constructor
  · rintro ⟨hk0, hk1⟩
    refine ⟨?_, ?_⟩
    · by_contra h0
      rw [Set.not_nonempty_iff_eq_empty] at h0
      rw [h0, range_ex1Trt,
        dSeparated_iff_isDSeparated_of_isAcyclic (isAcyclic_ex1DAG.deleteOutEdges _)] at hk0
      have e1 : (ex1DAG.deleteOutEdges {.a0, .a1}).Adj .c12 .y := by decide
      have e2 : (ex1DAG.deleteOutEdges {.a0, .a1}).Adj .c11 .c12 := by decide
      have e3 : (ex1DAG.deleteOutEdges {.a0, .a1}).Adj .c02 .c11 := by decide
      have e4 : (ex1DAG.deleteOutEdges {.a0, .a1}).Adj .c01 .c02 := by decide
      have e5 : (ex1DAG.deleteOutEdges {.a0, .a1}).Adj .c01 .a0 := by decide
      exact hk0 ⟨.y, rfl, .a0, rfl,
        .consBwd e1 (.consBwd e2 (.consBwd e3 (.consBwd e4 (.consFwd e5 .nil)))), by simp⟩
    · by_contra h1
      rw [Set.not_nonempty_iff_eq_empty] at h1
      rw [h1, Set.union_empty, range_ex1Trt,
        dSeparated_iff_isDSeparated_of_isAcyclic (isAcyclic_ex1DAG.deleteOutEdges _)] at hk1
      have e1 : (ex1DAG.deleteOutEdges {.a0, .a1}).Adj .c12 .y := by decide
      have e2 : (ex1DAG.deleteOutEdges {.a0, .a1}).Adj .c11 .c12 := by decide
      have e3 : (ex1DAG.deleteOutEdges {.a0, .a1}).Adj .c11 .a1 := by decide
      have hnotMem : ∀ x ∈ ({.y, .c12, .c11, .a1} : Set Ex1Node), x ∉ Z 0 ∪ {.a0} := by
        rintro x hx (hxZ0 | rfl)
        · rcases hZ0 hxZ0 with rfl | rfl <;> simp at hx
        · simp at hx
      exact hk1 ⟨.y, rfl, .a1, rfl, .consBwd e1 (.consBwd e2 (.consFwd e3 .nil)),
        hnotMem .y (by simp), hnotMem .c12 (by simp), hnotMem .c11 (by simp),
        hnotMem .a1 (by simp)⟩
  · rintro ⟨hne0, ⟨w, hw1⟩⟩
    refine ⟨ex1_deleteOut_dSep_k0 hZ0 hne0, ex1_deleteOut_dSep_k1 ?_⟩
    rcases hZ1 hw1 with rfl | rfl
    exacts [.inl (.inl (.inr hw1)), .inr (.inl (.inr hw1))]

/-- All nine cumulative adjustment sets `ex1Table1Def1 i` (`i : Fin 9`) satisfy sequential
conditional exchangeability on `swigDigraph ex1DAG ex1Trt`. -/
theorem ex1_isSWIGSeqExchangeable_table1 (i : Fin 9) :
    IsSWIGSeqExchangeable ex1DAG ex1Trt .y (ex1Table1Def1 i) := by
  have hmem : (ex1Table1Def1 i 0 ⊆ {.c01, .c02}) ∧ (ex1Table1Def1 i 1 ⊆ {.c11, .c12}) ∧
      (ex1Table1Def1 i 0).Nonempty ∧ (ex1Table1Def1 i 1).Nonempty := by
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | n, hi⟩
    · exact ⟨by simp [ex1Table1Def1], by simp [ex1Table1Def1], ⟨.c01, rfl⟩, ⟨.c11, rfl⟩⟩
    · exact ⟨by simp [ex1Table1Def1], by simp [ex1Table1Def1], ⟨.c01, rfl⟩, ⟨.c12, rfl⟩⟩
    · exact ⟨by simp [ex1Table1Def1], Set.Subset.rfl, ⟨.c01, rfl⟩, ⟨.c11, .inl rfl⟩⟩
    · exact ⟨by simp [ex1Table1Def1], by simp [ex1Table1Def1], ⟨.c02, rfl⟩, ⟨.c11, rfl⟩⟩
    · exact ⟨by simp [ex1Table1Def1], by simp [ex1Table1Def1], ⟨.c02, rfl⟩, ⟨.c12, rfl⟩⟩
    · exact ⟨by simp [ex1Table1Def1], Set.Subset.rfl, ⟨.c02, rfl⟩, ⟨.c11, .inl rfl⟩⟩
    · exact ⟨Set.Subset.rfl, by simp [ex1Table1Def1], ⟨.c01, .inl rfl⟩, ⟨.c11, rfl⟩⟩
    · exact ⟨Set.Subset.rfl, by simp [ex1Table1Def1], ⟨.c01, .inl rfl⟩, ⟨.c12, rfl⟩⟩
    · exact ⟨Set.Subset.rfl, Set.Subset.rfl, ⟨.c01, .inl rfl⟩, ⟨.c11, .inl rfl⟩⟩
    · omega
  exact (ex1_isSWIGSeqExchangeable_iff hmem.1 hmem.2.1).mpr hmem.2.2

/-- Omitting baseline covariates (`Z 0 = ∅`) violates sequential conditional exchangeability on
`swigDigraph ex1DAG ex1Trt`. -/
theorem ex1_not_isSWIGSeqExchangeable_empty_k0 :
    ¬ IsSWIGSeqExchangeable ex1DAG ex1Trt .y ![∅, {.c12}] := by
  rw [ex1_isSWIGSeqExchangeable_iff (by simp) (by simp)]; simp

/-- Omitting second-stage covariates (`Z 1 = ∅`) violates sequential conditional exchangeability on
`swigDigraph ex1DAG ex1Trt`. -/
theorem ex1_not_isSWIGSeqExchangeable_empty_k1 :
    ¬ IsSWIGSeqExchangeable ex1DAG ex1Trt .y ![{.c02}, ∅] := by
  rw [ex1_isSWIGSeqExchangeable_iff (by simp) (by simp)]; simp

/-- General stage-1 outcome $d$-separation on `ex1DAG`: `{.y}` is $d$-separated from every subset
`B₁ ⊆ {.c01, .c02}` given `G₁ ∪ {.a1}` whenever `.a0 ∈ G₁` and `.c11 ∈ G₁ ∨ .c12 ∈ G₁`
(justifying all 15 reduced adjustment sets on `ex1DAG`). -/
theorem ex1_dSep_y_c01_c02_of_a0_and_c11_or_c12 {B₁ G₁ : Set Ex1Node}
    (hB₁ : B₁ ⊆ {.c01, .c02}) (ha0 : Ex1Node.a0 ∈ G₁)
    (hhit : Ex1Node.c11 ∈ G₁ ∨ Ex1Node.c12 ∈ G₁) :
    ex1DAG.DSeparated {.y} B₁ (G₁ ∪ {.a1}) := by
  rcases hhit with hc11 | hc12
  · refine dSeparated_of_moral_cut_subset isAcyclic_ex1DAG {.a0, .c11, .a1} {.y, .c12}
      (fun x hx ↦ ?_) (by simp)
      (fun b hb hbR ↦ by rcases hB₁ hb with rfl | rfl <;> simp at hbR) (by decide)
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl; exacts [.inl ha0, .inl hc11, .inr rfl]
  · refine dSeparated_of_moral_cut_subset isAcyclic_ex1DAG {.a0, .c12, .a1} {.y}
      (fun x hx ↦ ?_) (by simp)
      (fun b hb hbR ↦ by rcases hB₁ hb with rfl | rfl <;> simp at hbR) (by decide)
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl; exacts [.inl ha0, .inl hc12, .inr rfl]

/-- In `ex1DAG`, `{.y}` and `{.c02}` are $d$-separated given `{.a1, .c12, .a0}`, justifying
exclusion of $C_{0,2}$ from the inner conditional outcome regression at stage $k = 1$. -/
theorem ex1_dSep_y_c02 : ex1DAG.DSeparated {.y} {.c02} {.a1, .c12, .a0} := by
  have hcomm : ({.a1, .c12, .a0} : Set Ex1Node) = ({.c12, .a0} : Set Ex1Node) ∪ {.a1} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]; tauto
  rw [hcomm]
  exact ex1_dSep_y_c01_c02_of_a0_and_c11_or_c12 (by simp) (.inr rfl) (.inr (.inl rfl))

/-- Omitting `.a0` from `{.a1, .c12, .a0}` opens the confounding trail
`.y ← .a0 ← .c01 → .c02` in `ex1DAG`, so `{.y}` and `{.c02}` are not $d$-separated given
`{.a1, .c12}`. -/
theorem ex1_not_dSep_y_c02_without_a0 : ¬ ex1DAG.DSeparated {.y} {.c02} {.a1, .c12} := by
  rw [dSeparated_iff_isDSeparated_of_isAcyclic isAcyclic_ex1DAG]
  have e1 : ex1DAG.Adj .a0 .y := by decide
  have e2 : ex1DAG.Adj .c01 .a0 := by decide
  have e3 : ex1DAG.Adj .c01 .c02 := by decide
  exact fun h ↦ h ⟨.y, rfl, .c02, rfl, .consBwd e1 (.consBwd e2 (.consFwd e3 .nil)), by simp⟩

/-- The modified directed acyclic graph obtained on `Ex1Node` after replacing incoming arcs into
`.y` (representing $Q_1$) by `{.c12, .a0}` and removing all arcs incident to `.a1`. -/
def ex1ModifiedDAG : Digraph Ex1Node := alg1ModifiedDAG ex1DAG .y .a1 {.c12, .a0}

lemma ex1ModifiedDAG_def : ex1ModifiedDAG = alg1ModifiedDAG ex1DAG .y .a1 {.c12, .a0} := by rfl

/-- Exact seven-arc characterization of `ex1ModifiedDAG`: $C_{0,1} \to A_0$, $C_{0,1} \to C_{0,2}$,
$C_{0,2} \to C_{1,1}$, $A_0 \to Q_1$, $A_0 \to C_{1,1}$, $C_{1,1} \to C_{1,2}$, and
$C_{1,2} \to Q_1$ (with `.y` representing $Q_1$ and `.a1` isolated). -/
theorem ex1ModifiedDAG_adj_iff (u v : Ex1Node) :
    ex1ModifiedDAG.Adj u v ↔
      (u = .c01 ∧ v = .a0) ∨ (u = .c01 ∧ v = .c02) ∨ (u = .c02 ∧ v = .c11) ∨
      (u = .a0 ∧ v = .y) ∨ (u = .a0 ∧ v = .c11) ∨ (u = .c11 ∧ v = .c12) ∨
      (u = .c12 ∧ v = .y) := by
  rw [ex1ModifiedDAG_def, alg1ModifiedDAG_adj]
  fin_cases u <;> fin_cases v <;> simp

/-- `ex1ModifiedDAG` is directed acyclic. -/
theorem isAcyclic_ex1ModifiedDAG : ex1ModifiedDAG.IsAcyclic := by
  rw [ex1ModifiedDAG_def]; exact isAcyclic_alg1ModifiedDAG isAcyclic_ex1DAG _ _ _

/-- In `ex1ModifiedDAG`, `{.y}` (representing $Q_1$) and `{.c02}` are not $d$-separated given
`{.a0}`, witnessed by the active directed path $C_{0,2} \to C_{1,1} \to C_{1,2} \to Q_1$. -/
theorem ex1_not_dSep_modified_y_c02_given_a0 :
    ¬ ex1ModifiedDAG.DSeparated {.y} {.c02} {.a0} := by
  rw [dSeparated_iff_isDSeparated_of_isAcyclic isAcyclic_ex1ModifiedDAG]
  have e1 : ex1ModifiedDAG.Adj .c12 .y := (ex1ModifiedDAG_adj_iff .c12 .y).mpr (by simp)
  have e2 : ex1ModifiedDAG.Adj .c11 .c12 := (ex1ModifiedDAG_adj_iff .c11 .c12).mpr (by simp)
  have e3 : ex1ModifiedDAG.Adj .c02 .c11 := (ex1ModifiedDAG_adj_iff .c02 .c11).mpr (by simp)
  exact fun h ↦ h ⟨.y, rfl, .c02, rfl, .consBwd e1 (.consBwd e2 (.consBwd e3 .nil)), by simp⟩

/-- Graphical $d$-separation conditions comparing `B = (![{.c02}, {.c12, .a0, .c02}])` and
`G = (![{.c02}, {.c12, .a0}])` in `ex1DAG`. -/
theorem ex1_thm43_set5_vs_set14 :
    ex1DAG.DSeparated {.a0} ∅ {.c02} ∧
      ex1DAG.DSeparated {.a1} ∅ {.c12, .a0, .c02} ∧
      ex1DAG.DSeparated {.y} {.c02} {.c12, .a0, .a1} ∧
      ex1DAG.DSeparated {.c12, .a0} ∅ {.c02, .a0} := by
  have hcomm : ({.c12, .a0, .a1} : Set Ex1Node) = {.a1, .c12, .a0} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  exact ⟨ex1DAG.dSeparated_empty_right _ _, ex1DAG.dSeparated_empty_right _ _,
    hcomm ▸ ex1_dSep_y_c02, ex1DAG.dSeparated_empty_right _ _⟩

end Example1

/-! ### 2. Benchmark Longitudinal Causal DAG 2 (Six-Vertex Rotnitzky–Smucler Graph) -/

section Example2

/-- Vertex set $\{A_0, H, R, Q, A_1, Y\}$ of the six-node Rotnitzky–Smucler longitudinal causal
graph. -/
inductive Ex2Node : Type
  | /-- Baseline treatment $A_0$. -/ a0
  | /-- Confounder $H$. -/ h
  | /-- Intermediate mediator-collider $R$. -/ r
  | /-- Outcome-proximal mediator $Q$. -/ q
  | /-- Second-stage treatment $A_1$. -/ a1
  | /-- End-of-study outcome $Y$. -/ y
  deriving DecidableEq, Repr

/-- Explicit `Fintype` enumeration of the six vertices of `Ex2Node`. -/
instance instFintypeEx2Node : Fintype Ex2Node where
  elems := {.a0, .h, .r, .q, .a1, .y}
  complete := by rintro (_ | _ | _ | _ | _ | _) <;> decide

/-- The six-vertex Rotnitzky–Smucler longitudinal causal DAG with six directed arcs:
$A_0 \to R$, $H \to R$, $R \to Q$, $H \to A_1$, $Q \to Y$, and $A_1 \to Y$. -/
def ex2DAG : Digraph Ex2Node where
  Adj u v :=
    (u = .a0 ∧ v = .r) ∨ (u = .h ∧ v = .r) ∨ (u = .r ∧ v = .q) ∨
    (u = .h ∧ v = .a1) ∨ (u = .q ∧ v = .y) ∨ (u = .a1 ∧ v = .y)

lemma ex2DAG_def :
    ex2DAG = ⟨fun u v ↦
      (u = .a0 ∧ v = .r) ∨ (u = .h ∧ v = .r) ∨ (u = .r ∧ v = .q) ∨
      (u = .h ∧ v = .a1) ∨ (u = .q ∧ v = .y) ∨ (u = .a1 ∧ v = .y)⟩ := by rfl

@[simp, grind =]
lemma ex2DAG_adj (u v : Ex2Node) :
    ex2DAG.Adj u v ↔
      (u = .a0 ∧ v = .r) ∨ (u = .h ∧ v = .r) ∨ (u = .r ∧ v = .q) ∨
      (u = .h ∧ v = .a1) ∨ (u = .q ∧ v = .y) ∨ (u = .a1 ∧ v = .y) := by rfl

/-- Decidable adjacency relation on `ex2DAG`. -/
instance instDecidableRelEx2DAGAdj : DecidableRel ex2DAG.Adj :=
  fun u v ↦ decidable_of_iff
    ((u = .a0 ∧ v = .r) ∨ (u = .h ∧ v = .r) ∨ (u = .r ∧ v = .q) ∨
      (u = .h ∧ v = .a1) ∨ (u = .q ∧ v = .y) ∨ (u = .a1 ∧ v = .y)) (ex2DAG_adj u v).symm

/-- `ex2DAG` is directed acyclic. -/
theorem isAcyclic_ex2DAG : ex2DAG.IsAcyclic :=
  isAcyclic_of_topoRank
    (fun | .a0 => 0 | .h => 1 | .r => 2 | .q => 3 | .a1 => 4 | .y => 5)
    (by intro u v huv; fin_cases u <;> fin_cases v <;> simp_all)

/-- Two-stage treatment node sequence `![.a0, .a1]` on `Ex2Node`. -/
def ex2Trt : Fin 2 → Ex2Node := ![.a0, .a1]

lemma ex2Trt_def : ex2Trt = ![.a0, .a1] := by rfl

@[simp, grind =]
lemma ex2Trt_zero : ex2Trt 0 = .a0 := by rfl

@[simp, grind =]
lemma ex2Trt_one : ex2Trt 1 = .a1 := by rfl

@[simp, grind =]
lemma range_ex2Trt : Set.range ex2Trt = {.a0, .a1} := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ by fin_cases k <;> [exact .inl hk.symm; exact .inr hk.symm],
    fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) (fun h1 ↦ ⟨1, h1.symm⟩)⟩

/-- The Single World Intervention Graph `swigDigraph ex2DAG ex2Trt` is directed acyclic. -/
theorem isAcyclic_swigDigraph_ex2DAG : (swigDigraph ex2DAG ex2Trt).IsAcyclic :=
  isAcyclic_swigDigraph isAcyclic_ex2DAG ex2Trt

private instance instDecidableRelEx2DeleteOut :
    DecidableRel (ex2DAG.deleteOutEdges ({.a0, .a1} : Set Ex2Node)).Adj := fun u v ↦
  decidable_of_iff (u ∉ ({.a0, .a1} : Finset Ex2Node) ∧ ex2DAG.Adj u v) (by simp)

private lemma ex2_deleteOut_dSep_k0 (Z0 : Set Ex2Node) :
    (ex2DAG.deleteOutEdges (Set.range ex2Trt)).DSeparated {.y} {.a0} Z0 := by
  rw [range_ex2Trt]
  exact dSeparated_of_moral_cut_subset (isAcyclic_ex2DAG.deleteOutEdges _) ∅
    {.y, .q, .r, .h, .a1} (by simp) (by simp) (by simp) (by decide)

private lemma ex2_deleteOut_dSep_k1 {C : Set Ex2Node}
    (hhit : Ex2Node.q ∈ C ∨ Ex2Node.r ∈ C ∨ Ex2Node.h ∈ C) :
    (ex2DAG.deleteOutEdges (Set.range ex2Trt)).DSeparated {.y} {.a1} C := by
  rw [range_ex2Trt]
  have hacyc : (ex2DAG.deleteOutEdges ({.a0, .a1} : Set Ex2Node)).IsAcyclic :=
    isAcyclic_ex2DAG.deleteOutEdges _
  rcases hhit with hq | hr | hh
  · exact dSeparated_of_moral_cut_subset hacyc {.q} {.y}
      (by simpa using hq) (by simp) (by simp) (by decide)
  · exact dSeparated_of_moral_cut_subset hacyc {.r} {.y, .q}
      (by simpa using hr) (by simp) (by simp) (by decide)
  · exact dSeparated_of_moral_cut_subset hacyc {.h} {.y, .q, .r}
      (by simpa using hh) (by simp) (by simp) (by decide)

/-- The eleven disjoint time-ordered covariate adjustment families `(Z₀, Z₁)` on `ex2DAG`
satisfying `IsSWIGSeqExchangeable ex2DAG ex2Trt .y`, indexed by `Fin 11`. -/
def ex2Table2Def1 : Fin 11 → Fin 2 → Set Ex2Node
  | 0 => ![∅, {.q}] | 1 => ![∅, {.r}] | 2 => ![∅, {.h}] | 3 => ![∅, {.q, .r}]
  | 4 => ![∅, {.q, .h}] | 5 => ![∅, {.r, .h}] | 6 => ![∅, {.q, .r, .h}]
  | 7 => ![{.h}, {.q}] | 8 => ![{.h}, {.r}] | 9 => ![{.h}, {.r, .q}] | 10 => ![{.h}, ∅]

lemma ex2Table2Def1_def (i : Fin 11) :
    ex2Table2Def1 i = match i with
      | 0 => ![∅, {.q}] | 1 => ![∅, {.r}] | 2 => ![∅, {.h}] | 3 => ![∅, {.q, .r}]
      | 4 => ![∅, {.q, .h}] | 5 => ![∅, {.r, .h}] | 6 => ![∅, {.q, .r, .h}]
      | 7 => ![{.h}, {.q}] | 8 => ![{.h}, {.r}] | 9 => ![{.h}, {.r, .q}]
      | 10 => ![{.h}, ∅] := by rfl

/-- Complete characterization of sequential conditional exchangeability on `ex2DAG` over
covariate subsets `Z 0 ⊆ {.h}` and `Z 1 ⊆ {.q, .r, .h}`: exchangeability holds if and only if
`Z 0 ∪ Z 1` is nonempty. -/
theorem ex2_isSWIGSeqExchangeable_iff {Z : Fin 2 → Set Ex2Node}
    (hZ0 : Z 0 ⊆ {.h}) (hZ1 : Z 1 ⊆ {.q, .r, .h}) :
    IsSWIGSeqExchangeable ex2DAG ex2Trt .y Z ↔ (Z 0 ∪ Z 1).Nonempty := by
  rw [isSWIGSeqExchangeable_iff_deleteOutEdges, forall_fin_two,
    fin_two_iUnion_le_zero, fin_two_iUnion_lt_zero, Set.union_empty,
    fin_two_iUnion_le_one, fin_two_iUnion_lt_one, ex2Trt_zero, ex2Trt_one]
  constructor
  · rintro ⟨-, hk1⟩
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Set.empty_union, range_ex2Trt,
      dSeparated_iff_isDSeparated_of_isAcyclic (isAcyclic_ex2DAG.deleteOutEdges _)] at hk1
    have e1 : (ex2DAG.deleteOutEdges {.a0, .a1}).Adj .q .y := by decide
    have e2 : (ex2DAG.deleteOutEdges {.a0, .a1}).Adj .r .q := by decide
    have e3 : (ex2DAG.deleteOutEdges {.a0, .a1}).Adj .h .r := by decide
    have e4 : (ex2DAG.deleteOutEdges {.a0, .a1}).Adj .h .a1 := by decide
    exact hk1 ⟨.y, rfl, .a1, rfl, .consBwd e1 (.consBwd e2 (.consBwd e3 (.consFwd e4 .nil))),
      by simp⟩
  · rintro ⟨w, hw⟩
    refine ⟨ex2_deleteOut_dSep_k0 (Z 0), ex2_deleteOut_dSep_k1 ?_⟩
    have hw_sub : w ∈ ({.q, .r, .h} : Set Ex2Node) := by
      rcases hw with hw0 | hw1
      · exact .inr (.inr (Set.mem_singleton_iff.mp (hZ0 hw0)))
      · exact hZ1 hw1
    rcases hw_sub with rfl | rfl | rfl
    exacts [.inl (.inl hw), .inr (.inl (.inl hw)), .inr (.inr (.inl hw))]

/-- All eleven cumulative adjustment sets `ex2Table2Def1 i` (`i : Fin 11`) satisfy sequential
conditional exchangeability on `swigDigraph ex2DAG ex2Trt`. -/
theorem ex2_isSWIGSeqExchangeable_table2 (i : Fin 11) :
    IsSWIGSeqExchangeable ex2DAG ex2Trt .y (ex2Table2Def1 i) := by
  have hmem : (ex2Table2Def1 i 0 ⊆ {.h}) ∧ (ex2Table2Def1 i 1 ⊆ {.q, .r, .h}) ∧
      (ex2Table2Def1 i 0 ∪ ex2Table2Def1 i 1).Nonempty := by
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, hi⟩
    · exact ⟨by simp [ex2Table2Def1], by simp [ex2Table2Def1], .q, .inr rfl⟩
    · exact ⟨by simp [ex2Table2Def1], by simp [ex2Table2Def1], .r, .inr rfl⟩
    · exact ⟨by simp [ex2Table2Def1], by simp [ex2Table2Def1], .h, .inr rfl⟩
    · exact ⟨by simp [ex2Table2Def1], by intro x hx; simp [ex2Table2Def1] at hx ⊢; tauto,
        .q, .inr (.inl rfl)⟩
    · exact ⟨by simp [ex2Table2Def1], by intro x hx; simp [ex2Table2Def1] at hx ⊢; tauto,
        .q, .inr (.inl rfl)⟩
    · exact ⟨by simp [ex2Table2Def1], by intro x hx; simp [ex2Table2Def1] at hx ⊢; tauto,
        .r, .inr (.inl rfl)⟩
    · exact ⟨by simp [ex2Table2Def1], Set.Subset.rfl, .q, .inr (.inl rfl)⟩
    · exact ⟨Set.Subset.rfl, by simp [ex2Table2Def1], .h, .inl rfl⟩
    · exact ⟨Set.Subset.rfl, by simp [ex2Table2Def1], .h, .inl rfl⟩
    · exact ⟨Set.Subset.rfl, by intro x hx; simp [ex2Table2Def1] at hx ⊢; tauto, .h, .inl rfl⟩
    · exact ⟨Set.Subset.rfl, by simp [ex2Table2Def1], .h, .inl rfl⟩
    · omega
  exact (ex2_isSWIGSeqExchangeable_iff hmem.1 hmem.2.1).mpr hmem.2.2

/-- The empty covariate family `![∅, ∅]` violates sequential conditional exchangeability on
`swigDigraph ex2DAG ex2Trt` via the unblocked confounding path $Y \leftarrow Q \leftarrow R
\leftarrow H \to A_1$. -/
theorem ex2_not_isSWIGSeqExchangeable_empty :
    ¬ IsSWIGSeqExchangeable ex2DAG ex2Trt .y ![∅, ∅] := by
  rw [ex2_isSWIGSeqExchangeable_iff (by simp) (by simp)]; simp

/-- Marginal $d$-separation $A_0 \perp\!\!\!\perp H \mid \varnothing$ in `ex2DAG`, since both
paths between `.a0` and `.h` contain unconditioned colliders (`.r` and `.y`). -/
theorem ex2_dSep_a0_h_empty : ex2DAG.DSeparated {.a0} {.h} ∅ :=
  dSeparated_of_ancestral_moral_cut isAcyclic_ex2DAG ∅ {.a0, .h} {.a0}
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by decide)

/-- General stage-1 outcome $d$-separation on `ex2DAG`: `{.y}` is $d$-separated from every subset
`B₁ ⊆ {.a0, .h}` given `G₁ ∪ {.a1}` whenever `.q ∈ G₁ ∨ .r ∈ G₁` (justifying all reduced
adjustment sets on `ex2DAG`). -/
theorem ex2_dSep_y_of_q_or_r_mem {B₁ G₁ : Set Ex2Node}
    (hB₁ : B₁ ⊆ {.a0, .h}) (hhit : Ex2Node.q ∈ G₁ ∨ Ex2Node.r ∈ G₁) :
    ex2DAG.DSeparated {.y} B₁ (G₁ ∪ {.a1}) := by
  rcases hhit with hq | hr
  · refine dSeparated_of_moral_cut_subset isAcyclic_ex2DAG {.q, .a1} {.y}
      (fun x hx ↦ ?_) (by simp)
      (fun b hb hbR ↦ by rcases hB₁ hb with rfl | rfl <;> simp at hbR) (by decide)
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl; exacts [.inl hq, .inr rfl]
  · refine dSeparated_of_moral_cut_subset isAcyclic_ex2DAG {.r, .a1} {.y, .q}
      (fun x hx ↦ ?_) (by simp)
      (fun b hb hbR ↦ by rcases hB₁ hb with rfl | rfl <;> simp at hbR) (by decide)
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl; exacts [.inl hr, .inr rfl]

/-- Outcome $d$-separation $Y \perp\!\!\!\perp A_0 \mid Q, A_1$ in `ex2DAG`. -/
theorem ex2_dSep_y_a0_given_q_a1 : ex2DAG.DSeparated {.y} {.a0} {.q, .a1} := by
  simpa only [Set.singleton_union] using
    (ex2_dSep_y_of_q_or_r_mem (B₁ := {.a0}) (G₁ := {.q}) (by simp) (.inl rfl))

/-- Joint outcome $d$-separation $Y \perp\!\!\!\perp (A_0, H) \mid Q, A_1$ in `ex2DAG`. -/
theorem ex2_dSep_y_a0_h_given_q_a1 : ex2DAG.DSeparated {.y} {.a0, .h} {.q, .a1} := by
  simpa only [Set.singleton_union] using
    (ex2_dSep_y_of_q_or_r_mem (B₁ := {.a0, .h}) (G₁ := {.q}) Set.Subset.rfl (.inl rfl))

/-- Joint outcome $d$-separation $Y \perp\!\!\!\perp (A_0, H) \mid R, A_1$ in `ex2DAG`. -/
theorem ex2_dSep_y_a0_h_given_r_a1 : ex2DAG.DSeparated {.y} {.a0, .h} {.r, .a1} := by
  simpa only [Set.singleton_union] using
    (ex2_dSep_y_of_q_or_r_mem (B₁ := {.a0, .h}) (G₁ := {.r}) Set.Subset.rfl (.inr rfl))

/-- Direct-arc non-separation $A_1 \not\perp\!\!\!\perp H \mid A_0, Q$ in `ex2DAG` along
$H \to A_1$, obstructing graphical variance ordering between cumulative adjustment sets
`(∅, {A₀, Q})` and `({H}, {A₀, Q, H})`. -/
theorem ex2_not_dSep_a1_h_given_a0_q : ¬ ex2DAG.DSeparated {.a1} {.h} {.a0, .q} := by
  rw [dSeparated_iff_isDSeparated_of_isAcyclic isAcyclic_ex2DAG]
  have eh : ex2DAG.Adj .h .a1 := by decide
  exact fun h ↦ h ⟨.a1, rfl, .h, rfl, .consBwd eh .nil, by simp⟩

/-- Collider-activation non-separation $A_0 \not\perp\!\!\!\perp H \mid R$ in `ex2DAG` along
$A_0 \to R \leftarrow H$. -/
theorem ex2_not_dSep_a0_h_given_r : ¬ ex2DAG.DSeparated {.a0} {.h} {.r} := by
  rw [dSeparated_iff_isDSeparated_of_isAcyclic isAcyclic_ex2DAG]
  have ea0 : ex2DAG.Adj .a0 .r := by decide
  have eh : ex2DAG.Adj .h .r := by decide
  exact fun h ↦ h ⟨.a0, rfl, .h, rfl, .consFwd ea0 (.consBwd eh .nil),
    by simp, ex2DAG.subset_ancestorSet {.r} rfl, by simp⟩

/-- Graphical $d$-separation conditions comparing both `(∅, {.a0, .q})` and `({.h}, {.a0, .q, .h})`
against the reduced adjustment set `({.h}, {.q})` in `ex2DAG`. -/
theorem ex2_thm43_set1_and_set8_vs_set24 :
    (ex2DAG.DSeparated {.a0} {.h} ∅ ∧
      ex2DAG.DSeparated {.a1} ∅ {.a0, .q} ∧
      ex2DAG.DSeparated {.y} {.a0} {.q, .a1} ∧
      ex2DAG.DSeparated {.q} ∅ {.h, .a0}) ∧
    (ex2DAG.DSeparated {.a0} ∅ {.h} ∧
      ex2DAG.DSeparated {.a1} ∅ {.a0, .q, .h} ∧
      ex2DAG.DSeparated {.y} {.a0, .h} {.q, .a1} ∧
      ex2DAG.DSeparated {.q} ∅ {.h, .a0}) :=
  ⟨⟨ex2_dSep_a0_h_empty, ex2DAG.dSeparated_empty_right _ _,
    ex2_dSep_y_a0_given_q_a1, ex2DAG.dSeparated_empty_right _ _⟩,
   ⟨ex2DAG.dSeparated_empty_right _ _, ex2DAG.dSeparated_empty_right _ _,
    ex2_dSep_y_a0_h_given_q_a1, ex2DAG.dSeparated_empty_right _ _⟩⟩

end Example2

end Papers.arxiv_2410_01000
