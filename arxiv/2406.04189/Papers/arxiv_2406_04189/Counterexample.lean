module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartłomiej Bosek, Aleksander Katan, "A Note
   About Majority Colorings of Countable DAGs", arXiv:2406.04189 (v1),
   https://arxiv.org/abs/2406.04189v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04189.OrGadget
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Prod.Lex.Basic

/-!
# The Counterexample Countable DAG, Lemma 2, and Theorem 3

This module formalizes the counterexample countable acyclic digraph $G$ (Section 2.1, Figure 2),
Lemma 2, Theorem 3, and Section 3 of
Bosek and Katan, *A note about majority colorings of countable DAGs* (`arXiv:2406.04189v1`):

1. **Construction of the counterexample digraph $G$ (Section 2.1, Figure 2)**:
   `GadgetIndex` indexing pairs $(i, j) \in \mathbb{N}^2$ with $2 \le i < j$; the vertex type
   `CounterexampleVertex` consisting of the sink vertex `T`, the infinite directed path vertices
   `v (i : ℕ+)` ($v_1, v_2, v_3, \dots$), and for each $2 \le i < j$ the internal intermediate and
   stage-output vertices `mid idx s` and `out idx s` of $\mathrm{OR}_{i, j} =
   \mathrm{OR}^T(v_i, \dots, v_j)$, whose output vertex `gadgetOutput idx` is joined by a directed
   edge from $v_{i-1}$; the digraph `counterexampleDigraph`; and its countability instance
   `instCountableCounterexampleVertex`.
2. **Validity of every $\mathrm{OR}_{i, j}$ in $G$ and specialized Lemma 1**:
   `counterexampleValidOrGadget idx` witnessing that every $\mathrm{OR}_{i, j}$ is a valid OR
   gadget in `counterexampleDigraph`, and `colorTrue_gadgetOutput_iff` showing that under any
   majority $2$-coloring $\phi$ of $G$, the output of $\mathrm{OR}_{i, j}$ is colored true if and
   only if $\phi^T(v_k)$ holds for some $k \in [i, j]$.
3. **Lemma 2 (`\label{lem:constraint}`, `colorTrue_v_iff_forall_gt_not_colorTrue`)**:
   under any majority $2$-coloring $\phi$ of $G$, for each $i \in \mathbb{N}_+$, $\phi^T(v_i)$ is
   true if and only if for each $j > i$, $\phi^T(v_j)$ is not true.
4. **Theorem 3 (`counterexampleDigraph_isAcyclic`,
   `not_isMajorityColorable_two_counterexampleDigraph`, `counterexampleDigraph_main_theorem`)**:
   acyclicity of $G$ via the lexicographical topological sort
   $\sigma : V(G - \{T\}) \to \mathbb{N} \times_{\mathrm{lex}} (\mathbb{N} \times_{\mathrm{lex}}
   \mathbb{N})$ (`sigmaTriplet`, `sigmaTriplet_lt_of_adj`), proof that $G$ is not majority
   $2$-colorable, and explicit verification that $G$ is majority $3$-colorable
   (`counterexampleDigraph_isMajorityColorable_three`).
-/

@[expose] public section

namespace Papers.arxiv_2406_04189

open Digraph Function Relation
open scoped Cardinal

section Construction

/-- An index pair `(i, j)` for a gadget $\mathrm{OR}_{i, j} = \mathrm{OR}^T(v_i, \dots, v_j)$ in the
counterexample digraph $G$ (Section 2.1), consisting of natural numbers `i, j : ℕ` satisfying
`2 ≤ i` and `i < j`. -/
structure GadgetIndex where
  /-- Starting path index $i \ge 2$ of $\mathrm{OR}_{i, j}$. -/
  i : ℕ
  /-- Ending path index $j > i$ of $\mathrm{OR}_{i, j}$. -/
  j : ℕ
  /-- Lower bound $2 \le i$. -/
  two_le_i : 2 ≤ i
  /-- Strict inequality $i < j$. -/
  i_lt_j : i < j
  deriving DecidableEq

/-- Extensionality for `GadgetIndex`. -/
@[ext] theorem GadgetIndex.ext {a b : GadgetIndex} (hi : a.i = b.i) (hj : a.j = b.j) : a = b := by
  cases a; cases b; cases hi; cases hj; rfl

/-- The parameter $n = j - i - 1$ such that $\mathrm{OR}_{i, j}$ has $n + 1 = j - i$ stages and
$n + 2 = j - i + 1$ inputs $v_i, \dots, v_j$. -/
def GadgetIndex.numStages (idx : GadgetIndex) : ℕ :=
  idx.j - idx.i - 1

/-- Definitional unfolding of `GadgetIndex.numStages`. -/
lemma GadgetIndex.numStages_def (idx : GadgetIndex) :
    idx.numStages = idx.j - idx.i - 1 := rfl

/-- For any `idx : GadgetIndex`, `idx.numStages + 1 = idx.j - idx.i`. -/
theorem GadgetIndex.numStages_add_one (idx : GadgetIndex) :
    idx.numStages + 1 = idx.j - idx.i := by
  have := idx.i_lt_j
  dsimp [GadgetIndex.numStages]
  omega

/-- `GadgetIndex` is countable as it injects into `ℕ × ℕ`. -/
instance instCountableGadgetIndex : Countable GadgetIndex :=
  Function.Injective.countable (f := fun idx : GadgetIndex ↦ (idx.i, idx.j))
    fun _ _ h ↦ GadgetIndex.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

/-- The vertex type $V(G)$ of the Bosek–Katan counterexample digraph $G$ (Section 2.1, Figure 2):
- `T`: the reference sink vertex $T$,
- `v (i : ℕ+)`: the vertices $v_1, v_2, v_3, \dots$ of the infinite directed path,
- `mid idx s`: the $s$-th intermediate vertex of $\mathrm{OR}_{i, j}$,
- `out idx s`: the $s$-th stage-output vertex of $\mathrm{OR}_{i, j}$. -/
inductive CounterexampleVertex : Type
  | T : CounterexampleVertex
  | v (i : ℕ+) : CounterexampleVertex
  | mid (idx : GadgetIndex) (s : Fin (idx.numStages + 1)) : CounterexampleVertex
  | out (idx : GadgetIndex) (s : Fin (idx.numStages + 1)) : CounterexampleVertex
  deriving DecidableEq

/-- `CounterexampleVertex` is a countable vertex type. -/
instance instCountableCounterexampleVertex : Countable CounterexampleVertex := by
  let f : CounterexampleVertex →
      Unit ⊕ ℕ+ ⊕ (Σ idx : GadgetIndex, Fin (idx.numStages + 1)) ⊕
        (Σ idx : GadgetIndex, Fin (idx.numStages + 1))
    | .T => Sum.inl ()
    | .v i => Sum.inr (Sum.inl i)
    | .mid idx s => Sum.inr (Sum.inr (Sum.inl ⟨idx, s⟩))
    | .out idx s => Sum.inr (Sum.inr (Sum.inr ⟨idx, s⟩))
  refine Function.Injective.countable (f := f) ?_
  intro x y h
  cases x <;> cases y <;>
    simp only [f, Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, reduceCtorEq] at h
  · rfl
  · exact congrArg CounterexampleVertex.v h
  · rcases h with ⟨rfl, h2⟩
    rcases eq_of_heq h2 with rfl
    rfl
  · rcases h with ⟨rfl, h2⟩
    rcases eq_of_heq h2 with rfl
    rfl

/-- The input vector $(v_i, v_{i+1}, \dots, v_j)$ of length `idx.numStages + 2 = j - i + 1` fed
into the gadget $\mathrm{OR}_{i, j}$. -/
def gadgetInputs (idx : GadgetIndex) (r : Fin (idx.numStages + 2)) : CounterexampleVertex :=
  .v ⟨idx.i + r.1, by have := idx.two_le_i; omega⟩

/-- Definitional unfolding of `gadgetInputs`. -/
lemma gadgetInputs_def (idx : GadgetIndex) (r : Fin (idx.numStages + 2)) :
    gadgetInputs idx r = .v ⟨idx.i + r.1, by have := idx.two_le_i; omega⟩ := rfl

/-- The output vertex $o$ of the gadget $\mathrm{OR}_{i, j}$ in $G$. -/
def gadgetOutput (idx : GadgetIndex) : CounterexampleVertex :=
  .out idx ⟨idx.numStages, Nat.lt_succ_self _⟩

/-- Definitional unfolding of `gadgetOutput`. -/
lemma gadgetOutput_def (idx : GadgetIndex) :
    gadgetOutput idx = .out idx ⟨idx.numStages, Nat.lt_succ_self _⟩ := rfl

/-- Adjacency relation of the counterexample digraph $G$ (Section 2.1, Figure 2):
- directed path edges $v_i \to v_{i+1}$ for all $i \in \mathbb{N}_+$,
- edges $v_{i-1} \to o(\mathrm{OR}_{i, j})$ from $v_{i-1}$ to the output of $\mathrm{OR}_{i, j}$ for
  all $2 \le i < j$,
- internal $\mathrm{OR}_{i, j}$ edges $o_s \to m_s$, $m_s \to T$, $m_0 \to v_i$, $m_0 \to v_{i+1}$,
  $m_s \to v_{i+s+1}$, and $m_{s+1} \to o_s$. -/
def counterexampleAdj : CounterexampleVertex → CounterexampleVertex → Prop
  | .v i, .v i' => i'.1 = i.1 + 1
  | .v i, .out idx s => idx.i = i.1 + 1 ∧ s.1 = idx.numStages
  | .out idx s, .mid idx' s' => idx = idx' ∧ s.1 = s'.1
  | .mid _ _, .T => True
  | .mid idx s, .v k =>
      (s.1 = 0 ∧ (k.1 = idx.i ∨ k.1 = idx.i + 1)) ∨ k.1 = idx.i + s.1 + 1
  | .mid idx s, .out idx' s' => idx = idx' ∧ s.1 = s'.1 + 1
  | _, _ => False

/-- The Bosek–Katan counterexample digraph $G$ (Section 2.1, Figure 2). -/
def counterexampleDigraph : Digraph CounterexampleVertex where
  Adj := counterexampleAdj

/-- Definitional unfolding of `counterexampleDigraph`. -/
lemma counterexampleDigraph_def : counterexampleDigraph = ⟨counterexampleAdj⟩ := rfl

end Construction

section ValidityAndLemmaOne

private theorem v_mk_eq_v_mk_iff {a b : ℕ} {ha : 0 < a} {hb : 0 < b} :
    CounterexampleVertex.v ⟨a, ha⟩ = CounterexampleVertex.v ⟨b, hb⟩ ↔ a = b :=
  ⟨fun h ↦ congrArg PNat.val (CounterexampleVertex.v.inj h), fun h ↦ by subst h; rfl⟩

/-- Every gadget $\mathrm{OR}_{i, j}$ ($2 \le i < j$) is a valid OR gadget in the counterexample
digraph $G$ (Section 2.2: "Note that every $\mathrm{OR}_{i, j}$ is valid in $G$"). -/
def counterexampleValidOrGadget (idx : GadgetIndex) :
    ValidOrGadget counterexampleDigraph .T (gadgetInputs idx) where
  mid := .mid idx
  out := .out idx
  out_outNeighborSet s := by
    ext x
    cases x with
    | T | v _ | out _ _ =>
      simp [Digraph.mem_outNeighborSet_iff, counterexampleDigraph, counterexampleAdj]
    | mid idx' s' =>
      simp only [Digraph.mem_outNeighborSet_iff, counterexampleDigraph, counterexampleAdj,
        Set.mem_singleton_iff, CounterexampleVertex.mid.injEq]
      constructor
      · rintro ⟨rfl, hs⟩
        exact ⟨rfl, heq_of_eq (Fin.ext hs.symm)⟩
      · rintro ⟨rfl, hs⟩
        rcases eq_of_heq hs with rfl
        exact ⟨rfl, rfl⟩
  mid_zero_outNeighborSet := by
    ext x
    cases x with
    | T =>
      simp [Digraph.mem_outNeighborSet_iff, counterexampleDigraph, counterexampleAdj]
    | v k =>
      rcases k with ⟨k, hk⟩
      simp [Digraph.mem_outNeighborSet_iff, counterexampleDigraph, counterexampleAdj,
        gadgetInputs, v_mk_eq_v_mk_iff]
    | mid _ _ | out _ _ =>
      simp [Digraph.mem_outNeighborSet_iff, counterexampleDigraph, counterexampleAdj,
        gadgetInputs]
  u_zero_ne_T := by rintro ⟨⟩
  u_one_ne_T := by rintro ⟨⟩
  u_zero_ne_u_one h := by
    have : idx.i + 0 = idx.i + 1 := congrArg PNat.val (CounterexampleVertex.v.inj h)
    omega
  mid_succ_outNeighborSet s hs := by
    ext x
    cases x with
    | T =>
      simp [Digraph.mem_outNeighborSet_iff, counterexampleDigraph, counterexampleAdj]
    | v k =>
      rcases k with ⟨k, hk⟩
      simp [Digraph.mem_outNeighborSet_iff, counterexampleDigraph, counterexampleAdj,
        gadgetInputs, v_mk_eq_v_mk_iff]
      omega
    | mid _ _ =>
      simp [Digraph.mem_outNeighborSet_iff, counterexampleDigraph, counterexampleAdj,
        gadgetInputs]
    | out idx' s' =>
      simp only [Digraph.mem_outNeighborSet_iff, counterexampleDigraph, counterexampleAdj,
        gadgetInputs, Set.mem_insert_iff, Set.mem_singleton_iff, CounterexampleVertex.out.injEq,
        reduceCtorEq, false_or, or_false]
      constructor
      · rintro ⟨rfl, hval⟩
        refine ⟨rfl, heq_of_eq (Fin.ext ?_)⟩
        change s'.1 = s
        change s + 1 = s'.1 + 1 at hval
        omega
      · rintro ⟨rfl, hheq⟩
        rcases eq_of_heq hheq with rfl
        exact ⟨rfl, rfl⟩
  out_ne_T _ _ := by rintro ⟨⟩
  u_succ_ne_T _ _ := by rintro ⟨⟩
  out_ne_u_succ _ _ := by rintro ⟨⟩

/-- The output vertex of `counterexampleValidOrGadget idx` is `gadgetOutput idx`. -/
@[simp] theorem counterexampleValidOrGadget_output (idx : GadgetIndex) :
    (counterexampleValidOrGadget idx).output = gadgetOutput idx := rfl

/-- **Lemma 1 specialized to $\mathrm{OR}_{i, j}$ in $G$**: under any
majority $2$-coloring `φ` of `counterexampleDigraph`, the output vertex `gadgetOutput idx` of
$\mathrm{OR}_{i, j}$ is colored true if and only if some path vertex $v_k$ with $i \le k \le j$ is
colored true. -/
theorem colorTrue_gadgetOutput_iff {φ : CounterexampleVertex → Fin 2}
    (hφ : counterexampleDigraph.IsMajorityColoring φ) (idx : GadgetIndex) :
    colorTrue φ .T (gadgetOutput idx) ↔
      ∃ k : ℕ+, idx.i ≤ k.1 ∧ k.1 ≤ idx.j ∧ colorTrue φ .T (.v k) := by
  rw [← counterexampleValidOrGadget_output idx,
    (counterexampleValidOrGadget idx).colorTrue_output_iff hφ]
  have hstages := idx.numStages_add_one
  have hi2 := idx.two_le_i
  constructor
  · rintro ⟨⟨r, hr⟩, hcol⟩
    refine ⟨⟨idx.i + r, by omega⟩, show idx.i ≤ idx.i + r by omega,
      show idx.i + r ≤ idx.j by omega, hcol⟩
  · rintro ⟨k, hle1, hle2, hcol⟩
    refine ⟨⟨k.1 - idx.i, by omega⟩, ?_⟩
    have heq : (⟨idx.i + (k.1 - idx.i), by omega⟩ : ℕ+) = k := by
      ext
      change idx.i + (k.1 - idx.i) = k.1
      omega
    simpa [gadgetInputs, heq] using hcol

end ValidityAndLemmaOne

section LemmaTwo

private theorem cardinal_le_of_injective_nat {A B : Type} {g : A → ℕ} (hg : Injective g)
    {f : ℕ → B} (hf : Injective f) : #A ≤ #B :=
  Cardinal.mk_le_of_injective (hf.comp hg)

private theorem not_cardinal_le_of_injective_nat_of_injective_fin {A B : Type} {m : ℕ}
    {f : ℕ → B} (hf : Injective f) {g : A → Fin m} (hg : Injective g) : ¬ (#B ≤ #A) := by
  intro hle
  have h1 : (⊤ : ℕ∞) ≤ ENat.card B := by
    rw [← ENat.card_eq_top_of_infinite (α := ℕ)]
    exact ENat.card_le_card_of_injective hf
  have h2 : ENat.card B ≤ ENat.card A := by
    rw [← Cardinal.toENat_mk B, ← Cardinal.toENat_mk A]
    exact OrderHomClass.mono Cardinal.toENat hle
  have h3 : ENat.card A ≤ ENat.card (Fin m) := ENat.card_le_card_of_injective hg
  have h4 : ENat.card (Fin m) < ⊤ := ENat.card_lt_top_of_finite
  exact not_le_of_gt (lt_of_le_of_lt (h1.trans (h2.trans h3)) h4) le_rfl

private def diffOutIndexVal : CounterexampleVertex → ℕ
  | .out idx _ => idx.j + 1
  | _ => 0

/-- **Lemma 2**: let `φ` be a majority $2$-coloring of the counterexample
digraph $G$. For each $i \in \mathbb{N}_+$, $\phi^T(v_i)$ is true if and only if for each $j > i$,
$\phi^T(v_j)$ is not true. -/
theorem colorTrue_v_iff_forall_gt_not_colorTrue {φ : CounterexampleVertex → Fin 2}
    (hφ : counterexampleDigraph.IsMajorityColoring φ) (i : ℕ+) :
    colorTrue φ .T (.v i) ↔ ∀ j : ℕ+, i < j → ¬ colorTrue φ .T (.v j) := by
  constructor
  · intro hi j hij hj
    have hi_pos : 0 < i.1 := i.2
    have hij_val : i.1 < j.1 := hij
    let idxOf (n : ℕ) : GadgetIndex :=
      ⟨i.1 + 1, j.1 + 1 + n, by omega, by omega⟩
    let f (n : ℕ) : counterexampleDigraph.sameColorOutNeighborSet φ (.v i) :=
      ⟨gadgetOutput (idxOf n), by
        refine ⟨⟨rfl, rfl⟩, ?_⟩
        have hout : colorTrue φ .T (gadgetOutput (idxOf n)) :=
          (colorTrue_gadgetOutput_iff hφ (idxOf n)).mpr
            ⟨j, by dsimp [idxOf]; omega, by dsimp [idxOf]; omega, hj⟩
        exact hout.trans hi.symm⟩
    have hf : Injective f := by
      intro n₁ n₂ hfn
      have hout : gadgetOutput (idxOf n₁) = gadgetOutput (idxOf n₂) := congrArg Subtype.val hfn
      have hidx : idxOf n₁ = idxOf n₂ := (CounterexampleVertex.out.inj hout).1
      have hj_eq : (idxOf n₁).j = (idxOf n₂).j := congrArg GadgetIndex.j hidx
      dsimp [idxOf] at hj_eq
      omega
    have hdiff_bound : ∀ w : counterexampleDigraph.diffColorOutNeighborSet φ (.v i),
        w.1 = .v (i + 1) ∨
          ∃ idx : GadgetIndex, idx.i = i.1 + 1 ∧ idx.j < j.1 ∧ w.1 = gadgetOutput idx := by
      rintro ⟨w, hadj, hne⟩
      have hnotw : ¬ colorTrue φ .T w := fun hw ↦ hne (hw.trans hi.symm)
      cases w with
      | T | mid _ _ =>
        cases hadj
      | v i' =>
        change i'.1 = i.1 + 1 at hadj
        left
        exact congrArg CounterexampleVertex.v (PNat.eq hadj)
      | out idx s =>
        rcases hadj with ⟨hidx_i, hs_eq⟩
        have hw_eq : CounterexampleVertex.out idx s = gadgetOutput idx := by
          rw [gadgetOutput_def]
          congr 1
          exact Fin.ext hs_eq
        right
        refine ⟨idx, hidx_i, ?_, hw_eq⟩
        by_contra hge
        have htrue : colorTrue φ .T (gadgetOutput idx) :=
          (colorTrue_gadgetOutput_iff hφ idx).mpr ⟨j, by omega, by omega, hj⟩
        exact hnotw (hw_eq ▸ htrue)
    have hg_lt : ∀ w : counterexampleDigraph.diffColorOutNeighborSet φ (.v i),
        diffOutIndexVal w.1 < j.1 + 1 := by
      intro w
      rcases hdiff_bound w with hw | ⟨idx, _, hlt, hw⟩
      · rw [hw]
        dsimp [diffOutIndexVal]
        omega
      · rw [hw, gadgetOutput_def]
        dsimp [diffOutIndexVal]
        omega
    let g (w : counterexampleDigraph.diffColorOutNeighborSet φ (.v i)) : Fin (j.1 + 1) :=
      ⟨diffOutIndexVal w.1, hg_lt w⟩
    have hg : Injective g := by
      intro w₁ w₂ hgeq
      have hval : diffOutIndexVal w₁.1 = diffOutIndexVal w₂.1 := congrArg Fin.val hgeq
      ext
      rcases hdiff_bound w₁ with hw1 | ⟨idx₁, hi₁, _, hw1⟩ <;>
        rcases hdiff_bound w₂ with hw2 | ⟨idx₂, hi₂, _, hw2⟩
      · rw [hw1, hw2]
      · rw [hw1, hw2, gadgetOutput_def] at hval
        dsimp [diffOutIndexVal] at hval
        omega
      · rw [hw1, hw2, gadgetOutput_def] at hval
        dsimp [diffOutIndexVal] at hval
        omega
      · rw [hw1, hw2]
        rw [hw1, hw2, gadgetOutput_def, gadgetOutput_def] at hval
        dsimp [diffOutIndexVal] at hval
        have hidx : idx₁ = idx₂ := GadgetIndex.ext (hi₁.trans hi₂.symm) (by omega)
        rw [hidx]
    exact not_cardinal_le_of_injective_nat_of_injective_fin hf hg (hφ (.v i))
  · intro hall
    by_contra hnoti
    have hout_false : ∀ w : CounterexampleVertex, counterexampleDigraph.Adj (.v i) w →
        ¬ colorTrue φ .T w := by
      intro w hadj
      cases w with
      | T | mid _ _ => cases hadj
      | v i' =>
        change i'.1 = i.1 + 1 at hadj
        have hlt : i < i' := by change i.1 < i'.1; omega
        exact hall i' hlt
      | out idx s =>
        rcases hadj with ⟨hidx_i, hs_eq⟩
        have hw_eq : CounterexampleVertex.out idx s = gadgetOutput idx := by
          rw [gadgetOutput_def]
          congr 1
          exact Fin.ext hs_eq
        rw [hw_eq, colorTrue_gadgetOutput_iff hφ idx]
        rintro ⟨k, hle1, _, hk_true⟩
        have hlt : i < k := by change i.1 < k.1; omega
        exact hall k hlt hk_true
    have hdiff_empty : counterexampleDigraph.diffColorOutNeighborSet φ (.v i) = ∅ := by
      ext w
      simp only [Digraph.mem_diffColorOutNeighborSet_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hadj
      exact not_not.mpr (eq_of_not_colorTrue_of_not_colorTrue (hout_false w hadj) hnoti)
    have hsame_mem : .v (i + 1) ∈ counterexampleDigraph.sameColorOutNeighborSet φ (.v i) := by
      have hadj : counterexampleDigraph.Adj (.v i) (.v (i + 1)) := rfl
      exact ⟨hadj, eq_of_not_colorTrue_of_not_colorTrue (hout_false (.v (i + 1)) hadj) hnoti⟩
    have h1 : (1 : ℕ∞) ≤ ENat.card (counterexampleDigraph.sameColorOutNeighborSet φ (.v i)) :=
      (ENat.one_le_card_iff_nonempty _).mpr ⟨⟨.v (i + 1), hsame_mem⟩⟩
    have h2 : ENat.card (counterexampleDigraph.sameColorOutNeighborSet φ (.v i)) ≤
        ENat.card (counterexampleDigraph.diffColorOutNeighborSet φ (.v i)) := by
      rw [← Cardinal.toENat_mk, ← Cardinal.toENat_mk]
      exact OrderHomClass.mono Cardinal.toENat (hφ (.v i))
    have h3 : ENat.card (counterexampleDigraph.diffColorOutNeighborSet φ (.v i)) = 0 := by
      rw [hdiff_empty]
      exact (ENat.card_eq_zero_iff_empty _).mpr inferInstance
    have h10 : (1 : ℕ∞) ≤ 0 := h3 ▸ h1.trans h2
    exact absurd h10 (by decide)

end LemmaTwo

section TheoremThree

/-- The reference vertex `T` has out-degree $0$ (`counterexampleDigraph.IsSink .T`). -/
theorem counterexampleDigraph_isSink_T : counterexampleDigraph.IsSink .T := by
  intro w hadj
  cases w <;> cases hadj

/-- The lexicographical topological sort
$\sigma : V(G - \{T\}) \to \mathbb{N} \times_{\mathrm{lex}} (\mathbb{N} \times_{\mathrm{lex}}
\mathbb{N})$ defined in the proof of Theorem 3 (lines 127–132 of `arXiv:2406.04189v1`):
- $\sigma(v_i) = (i, 0, 0)$,
- for $v \in V(\mathrm{OR}_{i, j}) - \{v_k : k \in \mathbb{N}_+\}$,
  $\sigma(v) = (i - 1, j, \sigma_{i, j}(v))$. -/
def sigmaTriplet (x : {u : CounterexampleVertex // u ≠ .T}) : ℕ ×ₗ (ℕ ×ₗ ℕ) :=
  match x.1, x.2 with
  | .T, h => False.elim (h rfl)
  | .v i, _ => toLex (i.1, toLex (0, 0))
  | .mid idx s, _ => toLex (idx.i - 1, toLex (idx.j, orGadgetMidRank idx.numStages s))
  | .out idx s, _ => toLex (idx.i - 1, toLex (idx.j, orGadgetOutRank idx.numStages s))

/-- Every directed edge $u \to w$ of $G - \{T\}$ strictly increases `sigmaTriplet` in the
lexicographical order $<_L$ (verifying the four edge cases in lines 134–153 of
`arXiv:2406.04189v1`). -/
theorem sigmaTriplet_lt_of_adj {x y : {u : CounterexampleVertex // u ≠ .T}}
    (h : (counterexampleDigraph.induce {u | u ≠ .T}).Adj x y) :
    sigmaTriplet x < sigmaTriplet y := by
  have hadj : counterexampleDigraph.Adj x.1 y.1 := counterexampleDigraph.induce_adj.mp h
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  cases x with
  | T => exact False.elim (hx rfl)
  | v i =>
    cases y with
    | T => exact False.elim (hy rfl)
    | v i' =>
      -- Edge case 1: v_i -> v_{i+1}
      change i'.1 = i.1 + 1 at hadj
      dsimp [sigmaTriplet]
      rw [Prod.Lex.toLex_lt_toLex]
      left
      omega
    | mid _ _ => cases hadj
    | out idx s =>
      -- Edge case 2: v_i -> o where o is the output of OR_{i+1, j}
      rcases hadj with ⟨hidx_i, _⟩
      have hlt_j : 0 < idx.j := by have := idx.i_lt_j; omega
      dsimp [sigmaTriplet]
      rw [Prod.Lex.toLex_lt_toLex]
      right
      refine ⟨by omega, ?_⟩
      rw [Prod.Lex.toLex_lt_toLex]
      left
      exact hlt_j
  | mid idx s =>
    cases y with
    | T => exact False.elim (hy rfl)
    | v k =>
      -- Edge case 3: u -> v_k where u in V(OR_{i, j}) - {v_m} and k in [i, j]
      change (s.1 = 0 ∧ (k.1 = idx.i ∨ k.1 = idx.i + 1)) ∨ k.1 = idx.i + s.1 + 1 at hadj
      have hi2 := idx.two_le_i
      dsimp [sigmaTriplet]
      rw [Prod.Lex.toLex_lt_toLex]
      left
      omega
    | mid _ _ => cases hadj
    | out idx' s' =>
      -- Edge case 4a: internal edge mid (s' + 1) -> out s' inside OR_{i, j}
      rcases hadj with ⟨rfl, hs_eq⟩
      dsimp [sigmaTriplet]
      rw [Prod.Lex.toLex_lt_toLex]
      right
      refine ⟨rfl, ?_⟩
      rw [Prod.Lex.toLex_lt_toLex]
      right
      refine ⟨rfl, ?_⟩
      rw [orGadgetMidRank_def, orGadgetOutRank_def]
      omega
  | out idx s =>
    cases y with
    | T => exact False.elim (hy rfl)
    | v _ | out _ _ => cases hadj
    | mid idx' s' =>
      -- Edge case 4b: internal edge out s -> mid s inside OR_{i, j}
      rcases hadj with ⟨rfl, hs_eq⟩
      dsimp [sigmaTriplet]
      rw [Prod.Lex.toLex_lt_toLex]
      right
      refine ⟨rfl, ?_⟩
      rw [Prod.Lex.toLex_lt_toLex]
      right
      refine ⟨rfl, ?_⟩
      rw [orGadgetMidRank_def, orGadgetOutRank_def]
      omega

/-- The induced subdigraph $G - \{T\}$ is acyclic. -/
theorem counterexampleDigraph_induce_compl_T_isAcyclic :
    (counterexampleDigraph.induce {u : CounterexampleVertex | u ≠ .T}).IsAcyclic := by
  have hlt : ∀ {x y : {u : CounterexampleVertex // u ≠ .T}},
      TransGen (counterexampleDigraph.induce {u | u ≠ .T}).Adj x y →
        sigmaTriplet x < sigmaTriplet y := by
    intro x y hxy
    induction hxy with
    | single h => exact sigmaTriplet_lt_of_adj h
    | tail _ hbc ih => exact ih.trans (sigmaTriplet_lt_of_adj hbc)
  intro v hv
  exact lt_irrefl _ (hlt hv)

/-- **Theorem 3 (Acyclicity)**: the counterexample digraph $G$ is acyclic. -/
theorem counterexampleDigraph_isAcyclic : counterexampleDigraph.IsAcyclic :=
  IsAcyclic.of_induce_compl_singleton_isSink counterexampleDigraph_isSink_T
    counterexampleDigraph_induce_compl_T_isAcyclic

/-- The counterexample digraph $G$ is simple (loopless). -/
theorem counterexampleDigraph_isLoopless : counterexampleDigraph.IsLoopless :=
  counterexampleDigraph_isAcyclic.isLoopless

/-- **Theorem 3 (Non-majority-$2$-colorability)**: the counterexample digraph $G$ is not majority
$2$-colorable. -/
theorem not_isMajorityColorable_two_counterexampleDigraph :
    ¬ counterexampleDigraph.IsMajorityColorable 2 := by
  rintro ⟨φ, hφ⟩
  -- Step 1: If any v_k were colored true, then v_{k+1} would also satisfy the constraint of Lemma 2
  -- and be colored true, contradicting that all v_j for j > k are colored false.
  have hall_false : ∀ k : ℕ+, ¬ colorTrue φ .T (.v k) := by
    intro k hk
    have hgt : ∀ j : ℕ+, k < j → ¬ colorTrue φ .T (.v j) :=
      (colorTrue_v_iff_forall_gt_not_colorTrue hφ k).mp hk
    have hnot_succ : ¬ colorTrue φ .T (.v (k + 1)) :=
      hgt (k + 1) (by change k.1 < k.1 + 1; omega)
    have htrue_succ : colorTrue φ .T (.v (k + 1)) :=
      (colorTrue_v_iff_forall_gt_not_colorTrue hφ (k + 1)).mpr fun j hj ↦
        hgt j (by change k.1 < j.1; have : k.1 + 1 < j.1 := hj; omega)
    exact hnot_succ htrue_succ
  -- Step 2: Since all v_j are colored false, v_1 satisfies the constraint of Lemma 2 and must be
  -- colored true, contradiction.
  have htrue_one : colorTrue φ .T (.v 1) :=
    (colorTrue_v_iff_forall_gt_not_colorTrue hφ 1).mpr fun j _ ↦ hall_false j
  exact hall_false 1 htrue_one

/-- Explicit majority $3$-coloring of the counterexample digraph $G$:
`T` and all stage-output vertices `out idx s` receive color `0`, all intermediate vertices
`mid idx s` receive color `1`, and all path vertices `v i` receive color `2`. -/
def counterexampleThreeColoring : CounterexampleVertex → Fin 3
  | .T => 0
  | .out _ _ => 0
  | .mid _ _ => 1
  | .v _ => 2

/-- `counterexampleThreeColoring` is a majority $3$-coloring of `counterexampleDigraph`. -/
theorem isMajorityColoring_counterexampleThreeColoring :
    counterexampleDigraph.IsMajorityColoring counterexampleThreeColoring := by
  intro x
  cases x with
  | T =>
    rw [counterexampleDigraph.sameColorOutNeighborSet_eq_empty_of_isSink
      counterexampleDigraph_isSink_T]
    simp
  | out idx s =>
    have hs : counterexampleDigraph.sameColorOutNeighborSet counterexampleThreeColoring
        (.out idx s) = ∅ := by
      ext w
      cases w <;>
        simp [Digraph.mem_sameColorOutNeighborSet_iff, counterexampleDigraph, counterexampleAdj,
          counterexampleThreeColoring]
    rw [hs]
    simp
  | mid idx s =>
    have hs : counterexampleDigraph.sameColorOutNeighborSet counterexampleThreeColoring
        (.mid idx s) = ∅ := by
      ext w
      cases w <;>
        simp [Digraph.mem_sameColorOutNeighborSet_iff, counterexampleDigraph, counterexampleAdj,
          counterexampleThreeColoring]
    rw [hs]
    simp
  | v i =>
    have hi_pos : 0 < i.1 := i.2
    let g : counterexampleDigraph.sameColorOutNeighborSet counterexampleThreeColoring (.v i) → ℕ :=
      fun _ ↦ 0
    have hg : Injective g := by
      rintro ⟨w₁, hadj₁, hcol₁⟩ ⟨w₂, hadj₂, hcol₂⟩ _
      have hw₁ : w₁ = .v (i + 1) := by
        cases w₁ with
        | T | mid _ _ => cases hadj₁
        | out _ _ => simp [counterexampleThreeColoring] at hcol₁
        | v i' =>
          change i'.1 = i.1 + 1 at hadj₁
          exact congrArg CounterexampleVertex.v (PNat.eq hadj₁)
      have hw₂ : w₂ = .v (i + 1) := by
        cases w₂ with
        | T | mid _ _ => cases hadj₂
        | out _ _ => simp [counterexampleThreeColoring] at hcol₂
        | v i' =>
          change i'.1 = i.1 + 1 at hadj₂
          exact congrArg CounterexampleVertex.v (PNat.eq hadj₂)
      exact Subtype.ext (hw₁.trans hw₂.symm)
    let idxOf (n : ℕ) : GadgetIndex := ⟨i.1 + 1, i.1 + 2 + n, by omega, by omega⟩
    let f : ℕ →
        counterexampleDigraph.diffColorOutNeighborSet counterexampleThreeColoring (.v i) :=
      fun n ↦ ⟨gadgetOutput (idxOf n), ⟨rfl, rfl⟩, show (0 : Fin 3) ≠ 2 by decide⟩
    have hf : Injective f := by
      intro n₁ n₂ hfn
      have hout : gadgetOutput (idxOf n₁) = gadgetOutput (idxOf n₂) := congrArg Subtype.val hfn
      have hidx : idxOf n₁ = idxOf n₂ := (CounterexampleVertex.out.inj hout).1
      have hj_eq : (idxOf n₁).j = (idxOf n₂).j := congrArg GadgetIndex.j hidx
      dsimp [idxOf] at hj_eq
      omega
    exact cardinal_le_of_injective_nat hg hf

/-- The counterexample digraph $G$ is majority $3$-colorable, so $3$ colors are both necessary and
sufficient to majority-color $G$. -/
theorem counterexampleDigraph_isMajorityColorable_three :
    counterexampleDigraph.IsMajorityColorable 3 :=
  ⟨counterexampleThreeColoring, isMajorityColoring_counterexampleThreeColoring⟩

/-- **Theorem 3 (Main Theorem of `arXiv:2406.04189v1`)**: the graph $G$ (`counterexampleDigraph`) is
a simple (loopless), countable, acyclic digraph that is not majority $2$-colorable (while admitting
a majority $3$-coloring). -/
theorem counterexampleDigraph_main_theorem :
    Countable CounterexampleVertex ∧
      counterexampleDigraph.IsLoopless ∧
      counterexampleDigraph.IsAcyclic ∧
      ¬ counterexampleDigraph.IsMajorityColorable 2 ∧
      counterexampleDigraph.IsMajorityColorable 3 :=
  ⟨inferInstance, counterexampleDigraph_isLoopless, counterexampleDigraph_isAcyclic,
    not_isMajorityColorable_two_counterexampleDigraph,
    counterexampleDigraph_isMajorityColorable_three⟩

/-- **Existential form of Theorem 3**: there exists a simple countable acyclic digraph that is not
majority $2$-colorable. -/
theorem exists_countable_isAcyclic_not_isMajorityColorable_two :
    ∃ (V : Type) (_ : Countable V) (G : Digraph V),
      G.IsLoopless ∧ G.IsAcyclic ∧ ¬ G.IsMajorityColorable 2 :=
  ⟨CounterexampleVertex, inferInstance, counterexampleDigraph,
    counterexampleDigraph_isLoopless, counterexampleDigraph_isAcyclic,
    not_isMajorityColorable_two_counterexampleDigraph⟩

end TheoremThree

end Papers.arxiv_2406_04189
