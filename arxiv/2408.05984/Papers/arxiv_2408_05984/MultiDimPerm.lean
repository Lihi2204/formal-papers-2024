module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Dun Qiu, "On a family of
   universal cycles for multi-dimensional permutations", arXiv:2408.05984,
   https://arxiv.org/abs/2408.05984. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Eulerian
public import PaperLib.Combinatorics.Words.Standardization
public import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.PiLex
import Mathlib.Tactic.FinCases

/-!
# Multi-Dimensional Permutations, Row-Wise Reduced Forms, and Universal Cycles

This module formalizes the foundational definitions and background results of Sections 1.1, 1.4,
and 2 of Sergey Kitaev and Dun Qiu, *"On a family of universal cycles for multi-dimensional
permutations"* (`arXiv:2408.05984`), under standard Lean axioms:

1. **Eulerian digraph characterization (Section 1.1)**:
   `eulerian_digraph_iff_balanced_and_connected` and
   `eulerian_digraph_iff_balanced_and_strongly_connected` instantiate Euler's directed circuit
   theorem on finite digraphs (`Digraph.exists_closed_isEulerianTrail_iff` and
   `Digraph.IsBalanced.reflTransGen_iff_reachable`), establishing that a balanced finite digraph is
   Eulerian if and only if its active vertices are weakly (equivalently, strongly) connected.
2. **Multi-dimensional permutations and $d$-line matrix notation (Section 1.4)**:
   `MultiDimPerm d n` represents the set $S^d_n$ of $d$-dimensional permutations of length $n$ as
   $(d - 1)$-tuples $(\pi^2, \dots, \pi^d)$ of permutations in `Equiv.Perm (Fin n)`, equipped with
   the identity $d$-dimensional permutation `MultiDimPerm.identity`, the $d \times n$ matrix
   embedding `MultiDimPerm.fullMatrix` with increasing top row $1, 2, \dots, n$, and the
   cardinality formula `MultiDimPerm.card`.
3. **Word matrices and row-wise reduced form (Section 2)**:
   `WordMatrix r m α` models $r \times m$ matrices over an ordered alphabet `α`, with row
   distinctness `WordMatrix.HasDistinctRows` and row-wise reduced form `WordMatrix.red` defined via
   Schensted's standard permutation `List.stdPerm`. We establish the strict-order characterization
   `WordMatrix.red_apply_lt_iff`, the injective simplification
   `WordMatrix.red_apply_lt_iff_of_injective`, uniqueness `WordMatrix.eq_red_of_lt_iff`, invariance
   under strictly monotone entrywise maps `WordMatrix.red_map_strictMono`, and fixed-point
   identities `WordMatrix.red_perm` and `WordMatrix.red_identity`.
4. **Universal words, universal cycles, lexicographic column order, and concrete witnesses
   (Section 2, Definitions 2.1–2.2)**:
   `WordMatrix.window` and `WordMatrix.cyclicWindow` extract non-cyclic and cyclic consecutive
   column blocks; `IsMultiDimPermUniversalWord` and `IsMultiDimPermUniversalCycle` formalize
   universal words $U'_{d;n}$ and universal cycles $U_{d;n}$; `colLexLt` and `colLexLinearOrder`
   formalize lexicographic comparison of $(d - 1)$-dimensional columns; and `example_uword_3_2` and
   `example_ucycle_3_2` verify the explicit $3$-dimensional $2$-permutation examples $U'_{3,2}$ and
   $U_{3,2}$.

## Main declarations

- `eulerian_digraph_iff_balanced_and_connected`,
  `eulerian_digraph_iff_balanced_and_strongly_connected`,
  `IsEulerianTrail.reflTransGen_between_active`
- `MultiDimPerm`, `MultiDimPerm.identity`, `MultiDimPerm.fullMatrix`,
  `MultiDimPerm.fullMatrix_injective`, `MultiDimPerm.card`
- `WordMatrix`, `WordMatrix.HasDistinctRows`, `WordMatrix.red`, `WordMatrix.red_apply_lt_iff`,
  `WordMatrix.red_apply_lt_iff_of_injective`, `WordMatrix.eq_red_of_lt_iff`,
  `WordMatrix.red_map_strictMono`, `WordMatrix.red_perm`, `WordMatrix.red_identity`
- `WordMatrix.window`, `WordMatrix.cyclicWindow`, `IsMultiDimPermUniversalWord`,
  `IsMultiDimPermUniversalCycle`, `IsMultiDimPermUniversalCycle.of_orderIso_uWord`,
  `colLexLt`, `isStrictTotalOrder_colLexLt`, `colLexLinearOrder`,
  `example_uword_3_2`, `example_ucycle_3_2`
-/

public section

namespace Papers.arxiv_2408_05984

open Finset Function Relation

section EulerianDigraphs

/-- **Euler's directed circuit characterization**: a finite digraph `D` admits a closed directed
Eulerian trail based at `v` if and only if `D` is balanced and every active vertex of `D` is
reachable from `v` in the underlying undirected graph `D.toSimpleGraphInclusive`. -/
theorem eulerian_digraph_iff_balanced_and_connected {V : Type*} [Fintype V]
    (D : Digraph V) (v : V) :
    (∃ p : TauCeti.ArrowWalk D.AdjHom v v, D.IsEulerianTrail p) ↔
      D.IsBalanced ∧ ∀ u : V, D.IsActive u → D.toSimpleGraphInclusive.Reachable v u :=
  D.exists_closed_isEulerianTrail_iff v

/-- **Strong-connectivity version of Euler's directed circuit characterization**: a finite digraph
`D` admits a closed directed Eulerian trail based at `v` if and only if `D` is balanced and every
active vertex of `D` is reachable from `v` by a directed walk (`ReflTransGen D.Adj v u`). -/
theorem eulerian_digraph_iff_balanced_and_strongly_connected {V : Type*} [Fintype V]
    (D : Digraph V) (v : V) :
    (∃ p : TauCeti.ArrowWalk D.AdjHom v v, D.IsEulerianTrail p) ↔
      D.IsBalanced ∧ ∀ u : V, D.IsActive u → ReflTransGen D.Adj v u := by
  rw [eulerian_digraph_iff_balanced_and_connected]
  exact ⟨fun ⟨hbal, hreach⟩ ↦ ⟨hbal, fun u hu ↦ hbal.reflTransGen_iff_reachable.mpr (hreach u hu)⟩,
    fun ⟨hbal, hstr⟩ ↦ ⟨hbal, fun u hu ↦ hbal.reflTransGen_iff_reachable.mp (hstr u hu)⟩⟩

/-- Any two active vertices in a finite digraph admitting a closed Eulerian trail are mutually
reachable by directed walks. -/
theorem IsEulerianTrail.reflTransGen_between_active {V : Type*} [Finite V] {D : Digraph V} {v : V}
    {p : TauCeti.ArrowWalk D.AdjHom v v} (hp : D.IsEulerianTrail p) {u w : V}
    (hu : D.IsActive u) (hw : D.IsActive w) :
    ReflTransGen D.Adj u w := by
  have := Fintype.ofFinite V
  obtain ⟨hbal, hstr⟩ := (eulerian_digraph_iff_balanced_and_strongly_connected D v).mp ⟨p, hp⟩
  exact (hbal.reflTransGen_comm.mp (hstr u hu)).trans (hstr w hw)

end EulerianDigraphs

section MultiDimensionalPermutations

/-- A $d$-dimensional permutation of length $n$ ($d \ge 2$), represented without the increasing top
row as an ordered $(d - 1)$-tuple $(\pi^2, \dots, \pi^d)$ of permutations of `Fin n`. -/
abbrev MultiDimPerm (d n : ℕ) : Type := Fin (d - 1) → Equiv.Perm (Fin n)

/-- The identity $d$-dimensional $n$-permutation $I_{d;n}$, whose $d - 1$ rows are all the
identity permutation on `Fin n`. -/
@[expose] def MultiDimPerm.identity (d n : ℕ) : MultiDimPerm d n := fun _ ↦ 1

lemma MultiDimPerm.identity_def (d n : ℕ) :
    MultiDimPerm.identity d n = fun _ ↦ 1 := rfl

@[simp, grind =]
theorem MultiDimPerm.identity_apply (d n : ℕ) (j : Fin (d - 1)) :
    MultiDimPerm.identity d n j = 1 := rfl

/-- The full $d \times n$ matrix representation of a $d$-dimensional permutation $P$, obtained by
prepending the identity row $\pi^1 = (0, 1, \dots, n - 1)$ as row `0`. -/
def MultiDimPerm.fullMatrix {d n : ℕ} (P : MultiDimPerm d n) : Matrix (Fin d) (Fin n) (Fin n) :=
  Matrix.of fun i j ↦
    match d, i with
    | 0, i => Fin.elim0 i
    | _ + 1, i => Fin.cases j (fun k ↦ P k j) i

@[simp, grind =]
theorem MultiDimPerm.fullMatrix_zero {d n : ℕ} (hd : 1 ≤ d) (P : MultiDimPerm d n) (j : Fin n) :
    P.fullMatrix ⟨0, hd⟩ j = j := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rfl

@[simp, grind =]
theorem MultiDimPerm.fullMatrix_succ {d n : ℕ} (P : MultiDimPerm d n) (k : Fin (d - 1))
    (j : Fin n) :
    P.fullMatrix ⟨k.1 + 1, by omega⟩ j = P k j := by
  have hk := k.2
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rfl

/-- Prepending the identity top row embeds `MultiDimPerm d n` injectively into $d \times n$
matrices over `Fin n`. -/
theorem MultiDimPerm.fullMatrix_injective {d n : ℕ} :
    Function.Injective (@MultiDimPerm.fullMatrix d n) := by
  intro P₁ P₂ h
  funext k
  refine Equiv.Perm.ext_iff.mpr fun j ↦ ?_
  have hcol := congrFun (congrFun h ⟨k.1 + 1, by omega⟩) j
  simpa using hcol

/-- The number of $d$-dimensional permutations of length $n$ equals $(n!)^{d - 1}$. -/
theorem MultiDimPerm.card (d n : ℕ) :
    Fintype.card (MultiDimPerm d n) = (n.factorial) ^ (d - 1) := by
  rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

end MultiDimensionalPermutations

section WordMatricesAndReducedForm

/-- An $r \times m$ word matrix with entries in `α`, viewed row-by-row as `Fin r → Fin m → α`. -/
abbrev WordMatrix (r m : ℕ) (α : Type*) : Type _ := Fin r → Fin m → α

/-- A word matrix has distinct elements in each row if every row map `M j : Fin m → α` is
injective. -/
@[expose] def WordMatrix.HasDistinctRows {r m : ℕ} {α : Type*} (M : WordMatrix r m α) : Prop :=
  ∀ j : Fin r, Function.Injective (M j)

lemma WordMatrix.hasDistinctRows_def {r m : ℕ} {α : Type*} (M : WordMatrix r m α) :
    M.HasDistinctRows = ∀ j : Fin r, Function.Injective (M j) := rfl

@[grind =]
theorem WordMatrix.hasDistinctRows_iff {r m : ℕ} {α : Type*} {M : WordMatrix r m α} :
    M.HasDistinctRows ↔ ∀ j : Fin r, Function.Injective (M j) := .rfl

/-- Row-wise reduced form $\mathrm{red}(M)$ of an $r \times m$ word matrix $M$ over a linearly
ordered alphabet, defined by applying Schensted's standardization `List.stdPerm` to each row. -/
@[expose] def WordMatrix.red {r m : ℕ} {α : Type*} [LinearOrder α] (M : WordMatrix r m α) :
    Fin r → Equiv.Perm (Fin m) :=
  fun j ↦ (finCongr (List.length_ofFn (f := M j))).permCongr (List.ofFn (M j)).stdPerm

lemma WordMatrix.red_def {r m : ℕ} {α : Type*} [LinearOrder α] (M : WordMatrix r m α) :
    M.red = fun j ↦
      (finCongr (List.length_ofFn (f := M j))).permCongr (List.ofFn (M j)).stdPerm := rfl

/-- Complete strict-order characterization of the row-wise reduced form `M.red`: within row `j`,
strictly smaller entries receive strictly smaller values and equal entries break ties from left to
right. -/
@[simp, grind =]
theorem WordMatrix.red_apply_lt_iff {r m : ℕ} {α : Type*} [LinearOrder α]
    (M : WordMatrix r m α) (j : Fin r) (i₁ i₂ : Fin m) :
    M.red j i₁ < M.red j i₂ ↔ M j i₁ < M j i₂ ∨ (M j i₁ = M j i₂ ∧ i₁ < i₂) := by
  let e : Fin (List.ofFn (M j)).length ≃ Fin m := finCongr (List.length_ofFn (f := M j))
  have he_lt : ∀ a b : Fin (List.ofFn (M j)).length, e a < e b ↔ a < b := fun _ _ ↦ .rfl
  have he_symm_lt : e.symm i₁ < e.symm i₂ ↔ i₁ < i₂ := .rfl
  have hget₁ : (List.ofFn (M j)).get (e.symm i₁) = M j i₁ := by simp [e]
  have hget₂ : (List.ofFn (M j)).get (e.symm i₂) = M j i₂ := by simp [e]
  change e ((List.ofFn (M j)).stdPerm (e.symm i₁)) < e ((List.ofFn (M j)).stdPerm (e.symm i₂)) ↔ _
  rw [he_lt, List.stdPerm_lt_iff, hget₁, hget₂, he_symm_lt]

/-- When row `j` of `M` has distinct entries, `M.red j` strictly preserves the entry order of row
`j`. -/
theorem WordMatrix.red_apply_lt_iff_of_injective {r m : ℕ} {α : Type*} [LinearOrder α]
    {M : WordMatrix r m α} {j : Fin r} (hj : Function.Injective (M j)) (i₁ i₂ : Fin m) :
    M.red j i₁ < M.red j i₂ ↔ M j i₁ < M j i₂ := by
  rw [WordMatrix.red_apply_lt_iff]
  refine ⟨fun h ↦ h.elim id fun ⟨heq, hlt⟩ ↦ absurd (hj heq) hlt.ne, Or.inl⟩

/-- Uniqueness of the row-wise reduced form `M.red` from the strict tie-breaking order condition. -/
theorem WordMatrix.eq_red_of_lt_iff {r m : ℕ} {α : Type*} [LinearOrder α]
    {M : WordMatrix r m α} {σ : Fin r → Equiv.Perm (Fin m)}
    (hσ : ∀ (j : Fin r) (i₁ i₂ : Fin m),
      σ j i₁ < σ j i₂ ↔ M j i₁ < M j i₂ ∨ (M j i₁ = M j i₂ ∧ i₁ < i₂)) :
    σ = M.red := by
  funext j
  let e : Fin (List.ofFn (M j)).length ≃ Fin m := finCongr (List.length_ofFn (f := M j))
  have hstd : e.symm.permCongr (σ j) = (List.ofFn (M j)).stdPerm := by
    apply List.eq_stdPerm_of_lt_iff
    intro a b
    have ha : (List.ofFn (M j)).get a = M j (e a) := by rw [List.get_ofFn]; rfl
    have hb : (List.ofFn (M j)).get b = M j (e b) := by rw [List.get_ofFn]; rfl
    have hab : a < b ↔ e a < e b := .rfl
    have hperm : (e.symm.permCongr (σ j)) a < (e.symm.permCongr (σ j)) b ↔
        σ j (e a) < σ j (e b) := .rfl
    rw [hperm, hσ j (e a) (e b), ha, hb, hab]
  calc
    σ j = e.permCongr (e.symm.permCongr (σ j)) := by ext i; simp
    _ = e.permCongr (List.ofFn (M j)).stdPerm := congrArg e.permCongr hstd
    _ = M.red j := rfl

/-- Two word matrices with the same row-wise strict order relations have identical reduced forms. -/
theorem WordMatrix.red_eq_red_of_lt_iff {r m : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {M₁ : WordMatrix r m α} {M₂ : WordMatrix r m β}
    (h : ∀ (j : Fin r) (i₁ i₂ : Fin m), M₁ j i₁ < M₁ j i₂ ↔ M₂ j i₁ < M₂ j i₂) :
    M₁.red = M₂.red := by
  apply WordMatrix.eq_red_of_lt_iff
  intro j i₁ i₂
  have heq : M₁ j i₁ = M₁ j i₂ ↔ M₂ j i₁ = M₂ j i₂ := by
    simp only [eq_iff_le_not_lt, ← not_lt, h j i₁ i₂, h j i₂ i₁]
  rw [WordMatrix.red_apply_lt_iff, h j i₁ i₂, heq]

/-- Applying a strictly monotone map entrywise preserves the row-wise reduced form. -/
theorem WordMatrix.red_map_strictMono {r m : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (M : WordMatrix r m α) {f : α → β} (hf : StrictMono f) :
    WordMatrix.red (fun j i ↦ f (M j i)) = M.red :=
  WordMatrix.red_eq_red_of_lt_iff fun _ _ _ ↦ hf.lt_iff_lt

/-- Every $d$-dimensional permutation $P$ is fixed by `WordMatrix.red` when viewed as a
$(d - 1) \times n$ matrix of natural numbers. -/
@[simp]
theorem WordMatrix.red_perm {d n : ℕ} (P : MultiDimPerm d n) :
    WordMatrix.red (fun j i ↦ (P j i : ℕ)) = P := by
  symm
  apply WordMatrix.eq_red_of_lt_iff
  intro j i₁ i₂
  simp only [Fin.val_fin_lt, Fin.val_inj, (P j).injective.eq_iff]
  refine ⟨Or.inl, fun h ↦ h.elim id fun ⟨heq, hlt⟩ ↦ absurd heq hlt.ne⟩

/-- The matrix with every row equal to $0, 1, \dots, n - 1$ reduces to
`MultiDimPerm.identity d n`. -/
@[simp]
theorem WordMatrix.red_identity (d n : ℕ) :
    WordMatrix.red (fun (_ : Fin (d - 1)) (i : Fin n) ↦ (i : ℕ)) =
      MultiDimPerm.identity d n :=
  WordMatrix.red_perm (MultiDimPerm.identity d n)

end WordMatricesAndReducedForm

section WindowsUniversalCyclesAndLexOrder

/-- Non-cyclic window of `m` consecutive columns starting at column `k` in an $r \times L$ word
matrix `M`. -/
@[expose] def WordMatrix.window {r L : ℕ} {α : Type*} (M : WordMatrix r L α) (k m : ℕ)
    (hk : k + m ≤ L) :
    WordMatrix r m α :=
  fun j i ↦ M j ⟨k + i.1, by omega⟩

lemma WordMatrix.window_def {r L : ℕ} {α : Type*} (M : WordMatrix r L α) (k m : ℕ)
    (hk : k + m ≤ L) :
    M.window k m hk = fun j i ↦ M j ⟨k + i.1, by omega⟩ := rfl

@[simp, grind =]
theorem WordMatrix.window_apply {r L : ℕ} {α : Type*} (M : WordMatrix r L α) (k m : ℕ)
    (hk : k + m ≤ L) (j : Fin r) (i : Fin m) :
    M.window k m hk j i = M j ⟨k + i.1, by omega⟩ := rfl

/-- Cyclic window of `m` consecutive columns starting at column `k` (wrapping modulo `L`) in an
$r \times L$ word matrix `M` with `0 < L`. -/
@[expose] def WordMatrix.cyclicWindow {r L : ℕ} {α : Type*} (M : WordMatrix r L α) (k m : ℕ)
    (hL : 0 < L) :
    WordMatrix r m α :=
  fun j i ↦ M j ⟨(k + i.1) % L, Nat.mod_lt _ hL⟩

lemma WordMatrix.cyclicWindow_def {r L : ℕ} {α : Type*} (M : WordMatrix r L α) (k m : ℕ)
    (hL : 0 < L) :
    M.cyclicWindow k m hL = fun j i ↦ M j ⟨(k + i.1) % L, Nat.mod_lt _ hL⟩ := rfl

@[simp, grind =]
theorem WordMatrix.cyclicWindow_apply {r L : ℕ} {α : Type*} (M : WordMatrix r L α) (k m : ℕ)
    (hL : 0 < L) (j : Fin r) (i : Fin m) :
    M.cyclicWindow k m hL j i = M j ⟨(k + i.1) % L, Nat.mod_lt _ hL⟩ := rfl

/-- For `k + m ≤ L`, the cyclic window at `k` coincides with the non-cyclic window at `k`. -/
theorem WordMatrix.cyclicWindow_eq_window {r L : ℕ} {α : Type*} (M : WordMatrix r L α) (k m : ℕ)
    (hk : k + m ≤ L) (hL : 0 < L) :
    M.cyclicWindow k m hL = M.window k m hk := by
  funext j i
  simp only [WordMatrix.cyclicWindow_apply, WordMatrix.window_apply]
  congr 1
  ext
  exact Nat.mod_eq_of_lt (by omega)

/-- **Definition 2.1 (Universal word / u-word for $d$-dimensional $n$-permutations)**: a
$(d - 1) \times L$ matrix $U'_{d;n}$ of length $L = (n!)^{d - 1} + n - 1$ such that every
non-cyclic window of $n$ consecutive columns has distinct elements in each row and its row-wise
reduced form induces a bijection from $\{0, \dots, (n!)^{d - 1} - 1\}$ onto
`MultiDimPerm d n`. -/
@[expose] def IsMultiDimPermUniversalWord (d n : ℕ) {L : ℕ} (U : WordMatrix (d - 1) L ℕ) :
    Prop :=
  ∃ hL : L = (n.factorial) ^ (d - 1) + n - 1,
    (∀ k : Fin ((n.factorial) ^ (d - 1)),
      (U.window k.1 n
        (by
          have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n)
          omega)).HasDistinctRows) ∧
    Function.Bijective
      (fun k : Fin ((n.factorial) ^ (d - 1)) ↦
        (U.window k.1 n
          (by
            have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n)
            omega)).red)

@[grind =]
theorem isMultiDimPermUniversalWord_iff {d n L : ℕ} {U : WordMatrix (d - 1) L ℕ} :
    IsMultiDimPermUniversalWord d n U ↔
      ∃ hL : L = (n.factorial) ^ (d - 1) + n - 1,
        (∀ k : Fin ((n.factorial) ^ (d - 1)),
          (U.window k.1 n
            (by
              have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n)
              omega)).HasDistinctRows) ∧
        Function.Bijective
          (fun k : Fin ((n.factorial) ^ (d - 1)) ↦
            (U.window k.1 n
              (by
                have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n)
                omega)).red) :=
  .rfl

theorem IsMultiDimPermUniversalWord.length_eq {d n L : ℕ} {U : WordMatrix (d - 1) L ℕ}
    (hU : IsMultiDimPermUniversalWord d n U) :
    L = (n.factorial) ^ (d - 1) + n - 1 := hU.1

theorem IsMultiDimPermUniversalWord.hasDistinctRows {d n L : ℕ}
    {U : WordMatrix (d - 1) L ℕ} (hU : IsMultiDimPermUniversalWord d n U)
    (k : Fin ((n.factorial) ^ (d - 1))) :
    (U.window k.1 n
      (by
        have := hU.1
        have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n)
        omega)).HasDistinctRows :=
  hU.2.1 k

theorem IsMultiDimPermUniversalWord.exists_unique_window {d n L : ℕ} {U : WordMatrix (d - 1) L ℕ}
    (hU : IsMultiDimPermUniversalWord d n U) (P : MultiDimPerm d n) :
    ∃! k : Fin ((n.factorial) ^ (d - 1)),
      (U.window k.1 n
        (by
          have := hU.1
          have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n)
          omega)).red = P :=
  hU.2.2.existsUnique P

/-- **Definition 2.2 (Universal cycle / u-cycle for $d$-dimensional $n$-permutations)**: a
$(d - 1) \times L$ matrix $U_{d;n}$ of length $L = (n!)^{d - 1}$ such that every cyclic window
of $n$ consecutive columns has distinct elements in each row and its row-wise reduced form
induces a bijection from $\{0, \dots, (n!)^{d - 1} - 1\}$ onto `MultiDimPerm d n`. -/
@[expose] def IsMultiDimPermUniversalCycle (d n : ℕ) {L : ℕ} (U : WordMatrix (d - 1) L ℕ) :
    Prop :=
  ∃ hL : L = (n.factorial) ^ (d - 1),
    (∀ k : Fin ((n.factorial) ^ (d - 1)),
      (U.cyclicWindow k.1 n
        (by have := Nat.factorial_pos n; exact hL ▸ Nat.pow_pos this)).HasDistinctRows) ∧
    Function.Bijective
      (fun k : Fin ((n.factorial) ^ (d - 1)) ↦
        (U.cyclicWindow k.1 n
          (by have := Nat.factorial_pos n; exact hL ▸ Nat.pow_pos this)).red)

@[grind =]
theorem isMultiDimPermUniversalCycle_iff {d n L : ℕ} {U : WordMatrix (d - 1) L ℕ} :
    IsMultiDimPermUniversalCycle d n U ↔
      ∃ hL : L = (n.factorial) ^ (d - 1),
        (∀ k : Fin ((n.factorial) ^ (d - 1)),
          (U.cyclicWindow k.1 n
            (by have := Nat.factorial_pos n; exact hL ▸ Nat.pow_pos this)).HasDistinctRows) ∧
        Function.Bijective
          (fun k : Fin ((n.factorial) ^ (d - 1)) ↦
            (U.cyclicWindow k.1 n
              (by have := Nat.factorial_pos n; exact hL ▸ Nat.pow_pos this)).red) :=
  .rfl

theorem IsMultiDimPermUniversalCycle.length_eq {d n L : ℕ} {U : WordMatrix (d - 1) L ℕ}
    (hU : IsMultiDimPermUniversalCycle d n U) :
    L = (n.factorial) ^ (d - 1) := hU.1

theorem IsMultiDimPermUniversalCycle.hasDistinctRows {d n L : ℕ}
    {U : WordMatrix (d - 1) L ℕ} (hU : IsMultiDimPermUniversalCycle d n U)
    (k : Fin ((n.factorial) ^ (d - 1))) :
    (U.cyclicWindow k.1 n
      (by
        have hL := hU.1
        have hpos := Nat.factorial_pos n
        exact hL ▸ Nat.pow_pos hpos)).HasDistinctRows :=
  hU.2.1 k

theorem IsMultiDimPermUniversalCycle.exists_unique_cyclicWindow {d n L : ℕ}
    {U : WordMatrix (d - 1) L ℕ} (hU : IsMultiDimPermUniversalCycle d n U)
    (P : MultiDimPerm d n) :
    ∃! k : Fin ((n.factorial) ^ (d - 1)),
      (U.cyclicWindow k.1 n
        (by
          have hL := hU.1
          have hpos := Nat.factorial_pos n
          exact hL ▸ Nat.pow_pos hpos)).red = P :=
  hU.2.2.existsUnique P

/-- If `U` has length $N = (n!)^{d - 1}$ and every cyclic $n$-window of `U` is row-wise strictly
order-isomorphic to the corresponding non-cyclic $n$-window of a u-word `U'`, then `U` is a
u-cycle for $d$-dimensional $n$-permutations. -/
theorem IsMultiDimPermUniversalCycle.of_orderIso_uWord {d n L L' : ℕ}
    {U : WordMatrix (d - 1) L ℕ} {U' : WordMatrix (d - 1) L' ℕ}
    (hU' : IsMultiDimPermUniversalWord d n U')
    (hL : L = (n.factorial) ^ (d - 1))
    (hiso : ∀ (k : Fin ((n.factorial) ^ (d - 1))) (j : Fin (d - 1)) (i₁ i₂ : Fin n),
      U.cyclicWindow k.1 n (by have := Nat.factorial_pos n; exact hL ▸ Nat.pow_pos this) j i₁ <
        U.cyclicWindow k.1 n (by have := Nat.factorial_pos n; exact hL ▸ Nat.pow_pos this) j i₂ ↔
      U'.window k.1 n
        (by
          have := hU'.1
          have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n)
          omega) j i₁ <
        U'.window k.1 n
          (by
            have := hU'.1
            have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n)
            omega) j i₂) :
    IsMultiDimPermUniversalCycle d n U := by
  have hL_pos : 0 < L := by
    have := Nat.factorial_pos n
    exact hL ▸ Nat.pow_pos this
  have hdist : ∀ k : Fin ((n.factorial) ^ (d - 1)),
      (U.cyclicWindow k.1 n hL_pos).HasDistinctRows := by
    intro k j i₁ i₂ heq
    have hnot1 : ¬ U'.window k.1 n
        (by
          have := hU'.1
          have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n)
          omega) j i₁ <
        U'.window k.1 n
          (by
            have := hU'.1
            have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n)
            omega) j i₂ :=
      (hiso k j i₁ i₂).not.mp (by rw [heq]; exact lt_irrefl _)
    have hnot2 : ¬ U'.window k.1 n
        (by
          have := hU'.1
          have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n)
          omega) j i₂ <
        U'.window k.1 n
          (by
            have := hU'.1
            have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n)
            omega) j i₁ :=
      (hiso k j i₂ i₁).not.mp (by rw [heq]; exact lt_irrefl _)
    exact hU'.2.1 k j (le_antisymm (not_lt.mp hnot2) (not_lt.mp hnot1))
  refine ⟨hL, hdist, ?_⟩
  have hfun :
      (fun k : Fin ((n.factorial) ^ (d - 1)) ↦
        (U.cyclicWindow k.1 n hL_pos).red) =
      (fun k : Fin ((n.factorial) ^ (d - 1)) ↦
        (U'.window k.1 n
          (by
            have := hU'.1
            have := Nat.one_le_pow (d - 1) n.factorial (Nat.factorial_pos n)
            omega)).red) := by
    funext k
    exact WordMatrix.red_eq_red_of_lt_iff (hiso k)
  rw [hfun]
  exact hU'.2.2

/-- **Lexicographic column comparison** (Section 2): for two columns $u, v \in \alpha^r$,
$u <_{\mathrm{lex}} v$ if at the first coordinate $j$ where $u$ and $v$ differ, $u_j < v_j$. -/
@[expose] def colLexLt {r : ℕ} {α : Type*} [LT α] (u v : Fin r → α) : Prop :=
  ∃ j : Fin r, (∀ i : Fin r, i < j → u i = v i) ∧ u j < v j

lemma colLexLt_def {r : ℕ} {α : Type*} [LT α] (u v : Fin r → α) :
    colLexLt u v = ∃ j : Fin r, (∀ i : Fin r, i < j → u i = v i) ∧ u j < v j := rfl

@[grind =]
theorem colLexLt_iff {r : ℕ} {α : Type*} [LT α] {u v : Fin r → α} :
    colLexLt u v ↔ ∃ j : Fin r, (∀ i : Fin r, i < j → u i = v i) ∧ u j < v j := .rfl

/-- Bridge between `colLexLt` and Mathlib's `Pi.Lex`. -/
theorem colLexLt_iff_piLex {r : ℕ} {α : Type*} [LT α] (u v : Fin r → α) :
    colLexLt u v ↔ @Pi.Lex (Fin r) (fun _ ↦ α) (· < ·) (· < ·) u v := .rfl

theorem colLexLt_irrefl {r : ℕ} {α : Type*} [Preorder α] (u : Fin r → α) :
    ¬ colLexLt u u := by
  rintro ⟨j, _, hj⟩
  exact lt_irrefl _ hj

theorem colLexLt_asymm {r : ℕ} {α : Type*} [PartialOrder α] {u v : Fin r → α}
    (huv : colLexLt u v) : ¬ colLexLt v u := by
  rintro ⟨j₂, heq₂, hlt₂⟩
  obtain ⟨j₁, heq₁, hlt₁⟩ := huv
  rcases lt_trichotomy j₁ j₂ with h12 | rfl | h21
  · exact hlt₁.ne (heq₂ j₁ h12).symm
  · exact asymm hlt₁ hlt₂
  · exact hlt₂.ne (heq₁ j₂ h21).symm

theorem colLexLt_trans {r : ℕ} {α : Type*} [PartialOrder α] {u v w : Fin r → α}
    (huv : colLexLt u v) (hvw : colLexLt v w) : colLexLt u w := by
  obtain ⟨j₁, heq₁, hlt₁⟩ := huv
  obtain ⟨j₂, heq₂, hlt₂⟩ := hvw
  rcases lt_trichotomy j₁ j₂ with h12 | rfl | h21
  · refine ⟨j₁, fun i hi ↦ (heq₁ i hi).trans (heq₂ i (hi.trans h12)), ?_⟩
    rw [← heq₂ j₁ h12]
    exact hlt₁
  · exact ⟨j₁, fun i hi ↦ (heq₁ i hi).trans (heq₂ i hi), hlt₁.trans hlt₂⟩
  · refine ⟨j₂, fun i hi ↦ (heq₁ i (hi.trans h21)).trans (heq₂ i hi), ?_⟩
    rw [heq₁ j₂ h21]
    exact hlt₂

theorem colLexLt_trichotomous {r : ℕ} {α : Type*} [LinearOrder α] (u v : Fin r → α) :
    colLexLt u v ∨ u = v ∨ colLexLt v u := by
  by_cases huv : u = v
  · exact Or.inr (Or.inl huv)
  · have hex : ∃ i : Fin r, u i ≠ v i := by
      by_contra hall
      push Not at hall
      exact huv (funext hall)
    let j : Fin r := Finset.min' (Finset.univ.filter fun i : Fin r ↦ u i ≠ v i)
      (let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    have hj_mem : j ∈ Finset.univ.filter (fun i : Fin r ↦ u i ≠ v i) := Finset.min'_mem _ _
    have hj_ne : u j ≠ v j := (Finset.mem_filter.mp hj_mem).2
    have hj_min : ∀ i : Fin r, i < j → u i = v i := by
      intro i hi
      by_contra hne
      have hle : j ≤ i := Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      exact not_lt_of_ge hle hi
    rcases lt_trichotomy (u j) (v j) with hlt | heq | hgt
    · exact Or.inl ⟨j, hj_min, hlt⟩
    · exact absurd heq hj_ne
    · exact Or.inr (Or.inr ⟨j, fun i hi ↦ (hj_min i hi).symm, hgt⟩)

/-- `colLexLt` defines a strict partial order on `Fin r → α` for any `PartialOrder α`. -/
theorem isStrictOrder_colLexLt (r : ℕ) (α : Type*) [PartialOrder α] :
    IsStrictOrder (Fin r → α) colLexLt where
  irrefl := colLexLt_irrefl
  trans _ _ _ := colLexLt_trans

/-- `colLexLt` defines a strict total order on `Fin r → α` for any `LinearOrder α`. -/
theorem isStrictTotalOrder_colLexLt (r : ℕ) (α : Type*) [LinearOrder α] :
    IsStrictTotalOrder (Fin r → α) colLexLt where
  irrefl := colLexLt_irrefl
  trans _ _ _ := colLexLt_trans
  trichotomous a b h1 h2 := (colLexLt_trichotomous a b).resolve_left h1 |>.resolve_right h2

/-- Explicit `LinearOrder` structure on columns `Fin r → α` induced by `colLexLt`. -/
noncomputable abbrev colLexLinearOrder (r : ℕ) (α : Type*) [LinearOrder α] :
    LinearOrder (Fin r → α) :=
  LinearOrder.lift' toLex (Equiv.injective toLex)

theorem colLexLinearOrder_lt_iff {r : ℕ} {α : Type*} [LinearOrder α] (u v : Fin r → α) :
    @LT.lt (Fin r → α) (colLexLinearOrder r α).toLT u v ↔ colLexLt u v := .rfl

/-- Explicit $2$-row expansion of lexicographic column comparison for $3$-dimensional
permutations. -/
theorem colLexLt_iff_fin_two {α : Type*} [LT α] (u v : Fin 2 → α) :
    colLexLt u v ↔ u 0 < v 0 ∨ (u 0 = v 0 ∧ u 1 < v 1) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨j, heq, hlt⟩
    fin_cases j
    · exact Or.inl hlt
    · exact Or.inr ⟨heq 0 (by decide), hlt⟩
  · rintro (h0 | ⟨heq0, h1⟩)
    · exact ⟨0, fun i hi ↦ absurd hi (by omega), h0⟩
    · refine ⟨1, fun i hi ↦ ?_, h1⟩
      fin_cases i
      · exact heq0
      · exact absurd hi (lt_irrefl _)

end WindowsUniversalCyclesAndLexOrder

section PaperExamples

/-- The $2 \times 5$ universal word $U'_{3,2}$ for $3$-dimensional $2$-permutations from
Section 2 of the paper. -/
@[expose] def exampleUWord32 : WordMatrix 2 5 ℕ :=
  ![![5, 4, 1, 2, 3], ![5, 1, 4, 2, 3]]

/-- The $2 \times 4$ universal cycle $U_{3,2}$ for $3$-dimensional $2$-permutations from
Section 2 of the paper. -/
@[expose] def exampleUCycle32 : WordMatrix 2 4 ℕ :=
  ![![4, 3, 1, 2], ![4, 1, 3, 2]]

private lemma perm_fin2_eq_ite (σ : Equiv.Perm (Fin 2)) :
    σ = if σ 0 < σ 1 then 1 else Equiv.swap 0 1 := by
  ext i
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  rcases h0 : σ 0 with ⟨a, ha⟩
  rcases h1 : σ 1 with ⟨b, hb⟩
  fin_cases i <;> interval_cases a <;> interval_cases b <;> simp_all

private lemma wordMatrix_red_fin2_eq {M : WordMatrix 2 2 ℕ} (hM : M.HasDistinctRows) :
    M.red = ![if M 0 0 < M 0 1 then 1 else Equiv.swap 0 1,
      if M 1 0 < M 1 1 then 1 else Equiv.swap 0 1] := by
  funext j
  fin_cases j
  · dsimp [Matrix.cons_val_zero]
    rw [perm_fin2_eq_ite (M.red 0)]
    simp_rw [WordMatrix.red_apply_lt_iff_of_injective (hM 0)]
  · dsimp [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [perm_fin2_eq_ite (M.red 1)]
    simp_rw [WordMatrix.red_apply_lt_iff_of_injective (hM 1)]

private lemma exampleUWord32_hasDistinctRows : exampleUWord32.HasDistinctRows := by
  intro j i₁ i₂ h
  fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;> simp_all [exampleUWord32]

private lemma exampleUWord32_window_red (k : Fin 4) :
    (exampleUWord32.window k.1 2 (by omega)).red =
      ![if exampleUWord32 0 ⟨k.1, by omega⟩ < exampleUWord32 0 ⟨k.1 + 1, by omega⟩
          then 1 else Equiv.swap 0 1,
        if exampleUWord32 1 ⟨k.1, by omega⟩ < exampleUWord32 1 ⟨k.1 + 1, by omega⟩
          then 1 else Equiv.swap 0 1] := by
  refine wordMatrix_red_fin2_eq fun j i₁ i₂ h ↦ ?_
  have hrow := exampleUWord32_hasDistinctRows j h
  exact Fin.ext (by simpa [Fin.ext_iff] using hrow)

/-- Verification of the explicit $3$-dimensional $2$-permutation universal word $U'_{3,2}$ from
Section 2 of the paper. -/
theorem example_uword_3_2 : IsMultiDimPermUniversalWord 3 2 exampleUWord32 := by
  refine ⟨rfl, fun k j i₁ i₂ h ↦ ?_, ?_, ?_⟩
  · have hrow := exampleUWord32_hasDistinctRows j h
    exact Fin.ext (by simpa [Fin.ext_iff] using hrow)
  · intro k₁ k₂ h
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) (congrFun h 0)
    have h1 := congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) (congrFun h 1)
    dsimp only at h0 h1
    rw [exampleUWord32_window_red k₁, exampleUWord32_window_red k₂] at h0 h1
    fin_cases k₁ <;> fin_cases k₂ <;> simp_all [exampleUWord32]
  · intro P
    have hP : P = ![P 0, P 1] := by
      funext j
      fin_cases j <;> rfl
    by_cases h0 : P 0 0 < P 0 1 <;> by_cases h1 : P 1 0 < P 1 1
    · refine ⟨(3 : Fin 4), ?_⟩
      dsimp only
      rw [exampleUWord32_window_red (3 : Fin 4), hP,
        perm_fin2_eq_ite (P 0), perm_fin2_eq_ite (P 1)]
      simp [exampleUWord32, h0, h1]
    · refine ⟨(2 : Fin 4), ?_⟩
      dsimp only
      rw [exampleUWord32_window_red (2 : Fin 4), hP,
        perm_fin2_eq_ite (P 0), perm_fin2_eq_ite (P 1)]
      simp [exampleUWord32, h0, h1]
    · refine ⟨(1 : Fin 4), ?_⟩
      dsimp only
      rw [exampleUWord32_window_red (1 : Fin 4), hP,
        perm_fin2_eq_ite (P 0), perm_fin2_eq_ite (P 1)]
      simp [exampleUWord32, h0, h1]
    · refine ⟨(0 : Fin 4), ?_⟩
      dsimp only
      rw [exampleUWord32_window_red (0 : Fin 4), hP,
        perm_fin2_eq_ite (P 0), perm_fin2_eq_ite (P 1)]
      simp [exampleUWord32, h0, h1]

/-- Verification of the explicit $3$-dimensional $2$-permutation universal cycle $U_{3,2}$ from
Section 2 of the paper, deduced from `example_uword_3_2` via order-isomorphism of cyclic $2$-windows
with the linear $2$-windows of $U'_{3,2}$. -/
theorem example_ucycle_3_2 : IsMultiDimPermUniversalCycle 3 2 exampleUCycle32 := by
  refine IsMultiDimPermUniversalCycle.of_orderIso_uWord example_uword_3_2 rfl ?_
  intro k j i₁ i₂
  fin_cases k <;> fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;>
    simp [exampleUCycle32, exampleUWord32]

end PaperExamples

end Papers.arxiv_2408_05984
