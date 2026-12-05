module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Arnau, J. M. Calabuig, L. M. García
   Raffi, E. A. Sánchez Pérez, S. Sanjuan, "A Bellman-Ford algorithm for the
   path-length-weighted distance in graphs", arXiv:2411.00819v1, https://arxiv.org/abs/2411.00819v1,
   DOI: https://doi.org/10.3390/math12162590. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import CslibFrontier.Algorithms.Lean.BellmanFord.Basic
public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.List
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Path-Length-Weighted Distance in Directed Acyclic Graphs: Core Definitions

Core mathematical structures from Sections 1, 2, and 6 of R. Arnau, J. M. Calabuig,
L. M. García Raffi, E. A. Sánchez Pérez, and S. Sanjuan, *"A Bellman-Ford algorithm for the
path-length-weighted distance in graphs"* (`arXiv:2411.00819v1`, `main.tex`).

## Main definitions

* `Papers.arxiv_2411_00819.IsExtendedQuasiMetric`: extended quasi-metric axioms (Section 1).
* `Papers.arxiv_2411_00819.Walk`: directed paths in a `Digraph V` with length `Walk.length`,
  concatenation `Walk.append`, vertex sequence `Walk.support`, edge-weight sum `Walk.weightSum`,
  path-length-weighted distance `Walk.totalDist`, and mean edge weight `Walk.meanEdgeWeight`.
* `Papers.arxiv_2411_00819.plwDist`: the path-length-weighted extended quasi-metric `d_φ(a, b)`.
* `Papers.arxiv_2411_00819.invPowWeight` and `Papers.arxiv_2411_00819.invLengthWeight`:
  the inverse-power weights `W_t = t⁻ᵏ` and average weights `W_t = t⁻¹` (Section 6).

## Main results

* `Papers.arxiv_2411_00819.Walk.isDipath_support_of_acyclic`: every directed walk in an acyclic
  digraph has duplicate-free support forming a `Digraph.IsDipath`.
* `Papers.arxiv_2411_00819.Walk.length_lt_card_of_acyclic`: in a finite acyclic digraph, every
  directed walk has length strictly less than `Fintype.card V`.
* `Papers.arxiv_2411_00819.isExtendedQuasiMetric_plwDist`: `plwDist` is an extended
  quasi-metric on every acyclic digraph for any non-increasing weight sequence `W`.
* `Papers.arxiv_2411_00819.plwDist_const_weights` and
  `Papers.arxiv_2411_00819.plwDist_const_weights_eq_bellmanFord`: for constant path-length
  weights `W`, `plwDist` reduces to a scalar multiple of the standard shortest-path distance.
-/

public section

namespace Papers.arxiv_2411_00819

open scoped NNReal ENNReal

section QuasiMetric

/-- An extended quasi-metric `d : Ω → Ω → ℝ≥0∞` (Section 1, `main.tex:145-150`):
1. `d a b = 0 ∧ d b a = 0 ↔ a = b`,
2. `d a b ≤ d a c + d c b`. -/
def IsExtendedQuasiMetric {Ω : Type*} (d : Ω → Ω → ℝ≥0∞) : Prop :=
  (∀ a b, (d a b = 0 ∧ d b a = 0) ↔ a = b) ∧
  (∀ a b c, d a b ≤ d a c + d c b)

/-- Characterization of `IsExtendedQuasiMetric` by its two axioms. -/
theorem isExtendedQuasiMetric_iff {Ω : Type*} {d : Ω → Ω → ℝ≥0∞} :
    IsExtendedQuasiMetric d ↔
      (∀ a b, (d a b = 0 ∧ d b a = 0) ↔ a = b) ∧
      (∀ a b c, d a b ≤ d a c + d c b) := by
  rfl

/-- An extended quasi-metric vanishes on the diagonal. -/
theorem IsExtendedQuasiMetric.self {Ω : Type*} {d : Ω → Ω → ℝ≥0∞}
    (hd : IsExtendedQuasiMetric d) (a : Ω) : d a a = 0 :=
  ((hd.1 a a).mpr rfl).1

/-- Separation axiom for an extended quasi-metric. -/
theorem IsExtendedQuasiMetric.eq_of_zero {Ω : Type*} {d : Ω → Ω → ℝ≥0∞}
    (hd : IsExtendedQuasiMetric d) {a b : Ω} (hab : d a b = 0) (hba : d b a = 0) : a = b :=
  (hd.1 a b).mp ⟨hab, hba⟩

/-- Triangle inequality for an extended quasi-metric. -/
theorem IsExtendedQuasiMetric.triangle {Ω : Type*} {d : Ω → Ω → ℝ≥0∞}
    (hd : IsExtendedQuasiMetric d) (a b c : Ω) : d a b ≤ d a c + d c b :=
  hd.2 a b c

end QuasiMetric

section Walks

variable {V : Type*}

/-- A directed walk `P = (x₀, x₁, ..., xₙ)` in a digraph `G` from `a` to `b` (`main.tex:192`).
In an acyclic digraph every directed walk is a simple directed path. -/
inductive Walk (G : Digraph V) : V → V → Type _
  | nil {u : V} : Walk G u u
  | cons {u v w : V} (h : G.Adj u v) (p : Walk G v w) : Walk G u w

namespace Walk

variable {G : Digraph V}

/-- The single-edge walk `(u, v)`. -/
def single {u v : V} (h : G.Adj u v) : Walk G u v :=
  .cons h .nil

/-- The length `l(P)` (number of edges) of a directed walk (`main.tex:194`). -/
def length {a b : V} : Walk G a b → ℕ
  | .nil => 0
  | .cons _ p => p.length + 1

/-- Concatenation `P ⊔ Q` of directed walks (`main.tex:207`). -/
def append {a b c : V} : Walk G a b → Walk G b c → Walk G a c
  | .nil, q => q
  | .cons h p, q => .cons h (p.append q)

/-- The ordered list of vertices `(x₀, x₁, ..., xₙ)` visited by a directed walk. -/
def support {a b : V} : Walk G a b → List V
  | .nil => [a]
  | .cons _ p => a :: p.support

/-- The sum of edge weights `s(P) = ∑ᵢ φ(xᵢ₋₁, xᵢ)` along a directed walk (`main.tex:198`). -/
def weightSum (φ : V → V → ℝ≥0) {a b : V} : Walk G a b → ℝ≥0
  | .nil => 0
  | .cons (u := u) (v := v) _ p => φ u v + p.weightSum φ

/-- The path-length-weighted total distance `d(P) = W_{l(P)} · s(P)` (`main.tex:196`). -/
def totalDist (W : ℕ → ℝ≥0) (φ : V → V → ℝ≥0) {a b : V} (p : Walk G a b) : ℝ≥0 :=
  W p.length * p.weightSum φ

/-- The mean edge weight `s(P) / l(P)` of a directed walk. -/
noncomputable def meanEdgeWeight (φ : V → V → ℝ≥0) {a b : V} (p : Walk G a b) : ℝ≥0 :=
  p.weightSum φ / (p.length : ℝ≥0)

@[simp] theorem length_nil {u : V} : (Walk.nil : Walk G u u).length = 0 := by rfl

@[simp] theorem length_cons {u v w : V} (h : G.Adj u v) (p : Walk G v w) :
    (Walk.cons h p).length = p.length + 1 := by rfl

@[simp] theorem length_single {u v : V} (h : G.Adj u v) : (Walk.single h).length = 1 := by rfl

@[simp] theorem length_append {a b c : V} (p : Walk G a b) (q : Walk G b c) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp [append]
  | cons h p ih =>
    simp only [append, length_cons, ih]
    omega

@[simp] theorem nil_append {a b : V} (q : Walk G a b) :
    (Walk.nil : Walk G a a).append q = q := by rfl

@[simp] theorem cons_append {a b c d : V} (h : G.Adj a b) (p : Walk G b c) (q : Walk G c d) :
    (Walk.cons h p).append q = Walk.cons h (p.append q) := by rfl

@[simp] theorem single_append {a b c : V} (h : G.Adj a b) (q : Walk G b c) :
    (Walk.single h).append q = Walk.cons h q := by rfl

/-- A single-edge walk equals `Walk.cons h Walk.nil`. -/
theorem single_eq_cons {u v : V} (h : G.Adj u v) : Walk.single h = Walk.cons h Walk.nil := by rfl

@[simp] theorem append_nil {a b : V} (p : Walk G a b) : p.append Walk.nil = p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [ih]

/-- Walk concatenation is associative. -/
theorem append_assoc {a b c d : V} (p : Walk G a b) (q : Walk G b c) (r : Walk G c d) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [ih]

@[simp] theorem weightSum_nil (φ : V → V → ℝ≥0) {u : V} :
    (Walk.nil : Walk G u u).weightSum φ = 0 := by rfl

@[simp] theorem weightSum_cons (φ : V → V → ℝ≥0) {u v w : V} (h : G.Adj u v) (p : Walk G v w) :
    (Walk.cons h p).weightSum φ = φ u v + p.weightSum φ := by rfl

@[simp] theorem weightSum_single (φ : V → V → ℝ≥0) {u v : V} (h : G.Adj u v) :
    (Walk.single h).weightSum φ = φ u v := by
  simp [single]

@[simp] theorem weightSum_append (φ : V → V → ℝ≥0) {a b c : V} (p : Walk G a b) (q : Walk G b c) :
    (p.append q).weightSum φ = p.weightSum φ + q.weightSum φ := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_assoc]

@[simp] theorem totalDist_nil (W : ℕ → ℝ≥0) (φ : V → V → ℝ≥0) {u : V} :
    (Walk.nil : Walk G u u).totalDist W φ = 0 := by
  simp [totalDist]

/-- Unfolding identity `d(P) = W_{l(P)} · s(P)`. -/
theorem totalDist_eq (W : ℕ → ℝ≥0) (φ : V → V → ℝ≥0) {a b : V} (p : Walk G a b) :
    p.totalDist W φ = W p.length * p.weightSum φ := by rfl

@[simp] theorem totalDist_single (W : ℕ → ℝ≥0) (φ : V → V → ℝ≥0) {u v : V} (h : G.Adj u v) :
    (Walk.single h).totalDist W φ = W 1 * φ u v := by
  simp [totalDist, single]

/-- Formula for the mean edge weight `s(P) / l(P)`. -/
theorem meanEdgeWeight_eq (φ : V → V → ℝ≥0) {a b : V} (p : Walk G a b) :
    p.meanEdgeWeight φ = p.weightSum φ / (p.length : ℝ≥0) := by rfl

@[simp] theorem meanEdgeWeight_single (φ : V → V → ℝ≥0) {u v : V} (h : G.Adj u v) :
    (Walk.single h).meanEdgeWeight φ = φ u v := by
  simp [meanEdgeWeight]

/-- For positive-length walks, `s(P) = l(P) · meanEdgeWeight φ p`. -/
theorem weightSum_eq_length_mul_meanEdgeWeight (φ : V → V → ℝ≥0) {a b : V} (p : Walk G a b)
    (hp : 1 ≤ p.length) :
    p.weightSum φ = (p.length : ℝ≥0) * p.meanEdgeWeight φ := by
  have hne : (p.length : ℝ≥0) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  rw [meanEdgeWeight_eq, mul_div_cancel₀ _ hne]

@[simp] theorem support_nil {u : V} : (Walk.nil : Walk G u u).support = [u] := by rfl

@[simp] theorem support_cons {u v w : V} (h : G.Adj u v) (p : Walk G v w) :
    (Walk.cons h p).support = u :: p.support := by rfl

@[simp] theorem support_single {u v : V} (h : G.Adj u v) : (Walk.single h).support = [u, v] := by
  rfl

@[simp] theorem length_support {a b : V} (p : Walk G a b) : p.support.length = p.length + 1 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

@[simp] theorem head?_support {a b : V} (p : Walk G a b) : p.support.head? = some a := by
  cases p <;> rfl

@[simp] theorem getLast?_support {a b : V} (p : Walk G a b) : p.support.getLast? = some b := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    rw [support_cons]
    cases p with
    | nil => rfl
    | cons h' p' => exact ih

/-- The start vertex belongs to `p.support`. -/
theorem start_mem_support {a b : V} (p : Walk G a b) : a ∈ p.support := by
  cases p <;> simp

/-- The end vertex belongs to `p.support`. -/
theorem end_mem_support {a b : V} (p : Walk G a b) : b ∈ p.support := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- A directed walk is uniquely determined by its vertex sequence `support`. -/
theorem support_injective {a b : V} : Function.Injective (support : Walk G a b → List V) := by
  intro p
  induction p with
  | nil =>
    intro q hq
    cases q with
    | nil => rfl
    | cons _ q' =>
      simp only [support_nil, support_cons, List.cons.injEq] at hq
      cases q' <;> simp at hq
  | cons h p ih =>
    intro q hq
    cases q with
    | nil =>
      simp only [support_nil, support_cons, List.cons.injEq] at hq
      cases p <;> simp at hq
    | cons h' q' =>
      simp only [support_cons, List.cons.injEq] at hq
      have hhead : p.support.head? = q'.support.head? := congrArg List.head? hq.2
      simp only [head?_support, Option.some.injEq] at hhead
      subst hhead
      congr 1
      exact ih hq.2

/-- Consecutive vertices in `p.support` are adjacent in `G`. -/
theorem isChain_support {a b : V} (p : Walk G a b) : p.support.IsChain G.Adj := by
  induction p with
  | nil => simp
  | cons h p ih =>
    cases p with
    | nil => simp [h]
    | cons h' p' =>
      rw [support_cons, support_cons, List.isChain_cons_cons]
      exact ⟨h, ih⟩

/-- Every walk of positive length witnesses a step in `Relation.TransGen G.Adj`. -/
theorem transGen_of_length_pos {a b : V} (p : Walk G a b) (hp : 0 < p.length) :
    Relation.TransGen G.Adj a b := by
  induction p with
  | nil => simp at hp
  | cons h p ih =>
    cases p with
    | nil => exact Relation.TransGen.single h
    | cons h' p' =>
      exact Relation.TransGen.head h (ih (by simp))

/-- Every vertex in the tail of a walk is reachable via `Relation.TransGen G.Adj`. -/
theorem transGen_of_mem_support_tail {a b c x : V} (h : G.Adj a b) (p : Walk G b c)
    (hx : x ∈ p.support) : Relation.TransGen G.Adj a x := by
  induction p generalizing a with
  | nil =>
    simp only [support_nil, List.mem_singleton] at hx
    subst hx
    exact Relation.TransGen.single h
  | cons h' p' ih =>
    simp only [support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact Relation.TransGen.single h
    · exact Relation.TransGen.head h (ih h' hx')

/-- In an acyclic digraph, every walk visits distinct vertices. -/
theorem support_nodup_of_acyclic (hacyc : Relation.Acyclic G.Adj) {a b : V} (p : Walk G a b) :
    p.support.Nodup := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [support_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, ih⟩
    exact hacyc.irrefl _ (transGen_of_mem_support_tail h p hmem)

/-- In an acyclic digraph, the vertex list of every walk is a simple directed path
(`Digraph.IsDipath` from `CslibFrontier`). -/
theorem isDipath_support_of_acyclic (hacyc : Relation.Acyclic G.Adj) {a b : V} (p : Walk G a b) :
    G.IsDipath a b p.support :=
  ⟨support_nodup_of_acyclic hacyc p, head?_support p, getLast?_support p, isChain_support p⟩

/-- In a finite acyclic digraph, the set of directed walks between any two vertices is finite. -/
theorem finite_of_acyclic [Finite V] (hacyc : Relation.Acyclic G.Adj) (a b : V) :
    Finite (Walk G a b) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine Finite.of_injective
    (fun p : Walk G a b ↦
      (⟨p.support, support_nodup_of_acyclic hacyc p⟩ : { l : List V // l.Nodup }))
    (fun p q h ↦ support_injective (congrArg Subtype.val h))

/-- In a finite acyclic digraph, every directed walk has length strictly less than
`Fintype.card V`. -/
theorem length_lt_card_of_acyclic [Fintype V] (hacyc : Relation.Acyclic G.Adj) {a b : V}
    (p : Walk G a b) : p.length < Fintype.card V := by
  have hnodup := support_nodup_of_acyclic hacyc p
  have hle : p.support.length ≤ Fintype.card V := hnodup.length_le_card
  rw [length_support] at hle
  omega

/-- In an acyclic digraph, every closed walk is trivial (`Walk.nil`). -/
theorem eq_nil_of_acyclic (hacyc : Relation.Acyclic G.Adj) {a : V} (p : Walk G a a) :
    p = Walk.nil := by
  cases p with
  | nil => rfl
  | cons h p =>
    exfalso
    exact hacyc.irrefl _ (transGen_of_length_pos (.cons h p) (by simp))

/-- In an acyclic digraph, distinct vertices cannot be mutually reachable. -/
theorem not_nonempty_both_of_acyclic (hacyc : Relation.Acyclic G.Adj) {a b : V} (hab : a ≠ b) :
    ¬ (Nonempty (Walk G a b) ∧ Nonempty (Walk G b a)) := by
  rintro ⟨⟨p⟩, ⟨q⟩⟩
  cases p with
  | nil => exact hab rfl
  | cons h p' =>
    have hpos : 0 < ((Walk.cons h p').append q).length := by simp
    exact hacyc.irrefl _ (transGen_of_length_pos ((Walk.cons h p').append q) hpos)

/-- A walk of length `0` is necessarily `Walk.nil` (with equal endpoints). -/
theorem eq_nil_of_length_eq_zero {a b : V} (p : Walk G a b) (hp : p.length = 0) :
    ∃ h : a = b, p = h ▸ Walk.nil := by
  cases p with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ => simp at hp

/-- A closed walk has length `0` iff it is `Walk.nil`. -/
theorem length_eq_zero_iff_eq {a : V} (p : Walk G a a) : p.length = 0 ↔ p = Walk.nil := by
  cases p <;> simp

end Walk

end Walks

section PathLengthWeightedDistance

variable {V : Type*}

/-- The path-length-weighted distance `d_φ(a, b) = inf { d(P) : P ∈ 𝒫(a, b) }` in `ℝ≥0∞`,
with `inf ∅ = ⊤` (`main.tex:202-204`). -/
noncomputable def plwDist (G : Digraph V) (W : ℕ → ℝ≥0) (φ : V → V → ℝ≥0) (a b : V) : ℝ≥0∞ :=
  ⨅ p : Walk G a b, (p.totalDist W φ : ℝ≥0∞)

/-- `d_φ(a, b)` is bounded above by the total distance of any walk from `a` to `b`. -/
theorem plwDist_le_totalDist {G : Digraph V} {W : ℕ → ℝ≥0} {φ : V → V → ℝ≥0} {a b : V}
    (p : Walk G a b) : plwDist G W φ a b ≤ (p.totalDist W φ : ℝ≥0∞) :=
  iInf_le (fun q : Walk G a b ↦ (q.totalDist W φ : ℝ≥0∞)) p

/-- `d_φ(a, b) = ∞` whenever there is no directed walk from `a` to `b`. -/
theorem plwDist_eq_top_of_isEmpty {G : Digraph V} {W : ℕ → ℝ≥0} {φ : V → V → ℝ≥0} {a b : V}
    (h : IsEmpty (Walk G a b)) : plwDist G W φ a b = ⊤ := by
  simp [plwDist]

/-- Lower bound characterization of `d_φ(a, b)`. -/
theorem le_plwDist_iff {G : Digraph V} {W : ℕ → ℝ≥0} {φ : V → V → ℝ≥0} {a b : V} {x : ℝ≥0∞} :
    x ≤ plwDist G W φ a b ↔ ∀ p : Walk G a b, x ≤ (p.totalDist W φ : ℝ≥0∞) :=
  le_iInf_iff

/-- Diagonal distance vanishes: `d_φ(a, a) = 0`. -/
@[simp] theorem plwDist_self (G : Digraph V) (W : ℕ → ℝ≥0) (φ : V → V → ℝ≥0) (a : V) :
    plwDist G W φ a a = 0 := by
  apply le_antisymm _ zero_le
  calc
    plwDist G W φ a a ≤ ((Walk.nil : Walk G a a).totalDist W φ : ℝ≥0∞) := plwDist_le_totalDist .nil
    _ = 0 := by simp

/-- Subadditivity of path total distance under concatenation for non-increasing weights `W`. -/
theorem Walk.totalDist_append_le {G : Digraph V} {W : ℕ → ℝ≥0} {φ : V → V → ℝ≥0}
    (hW : AntitoneOn W (Set.Ici 1)) {a b c : V} (p : Walk G a b) (q : Walk G b c) :
    (p.append q).totalDist W φ ≤ p.totalDist W φ + q.totalDist W φ := by
  cases p with
  | nil => simp
  | cons hp p' =>
    cases q with
    | nil => simp
    | cons hq q' =>
      have hp_ge : 1 ≤ (Walk.cons hp p').length := by simp
      have hq_ge : 1 ≤ (Walk.cons hq q').length := by simp
      have hlen_ge : 1 ≤ ((Walk.cons hp p').append (Walk.cons hq q')).length := by
        simp only [Walk.length_append, Walk.length_cons]
        omega
      have hWp : W ((Walk.cons hp p').append (Walk.cons hq q')).length ≤
          W (Walk.cons hp p').length :=
        hW hp_ge hlen_ge (by simp only [Walk.length_append, Walk.length_cons]; omega)
      have hWq : W ((Walk.cons hp p').append (Walk.cons hq q')).length ≤
          W (Walk.cons hq q').length :=
        hW hq_ge hlen_ge (by simp only [Walk.length_append, Walk.length_cons]; omega)
      simp only [Walk.totalDist, Walk.weightSum_append, mul_add]
      gcongr

/-- **Triangle inequality** for `plwDist` when `W` is non-increasing on `{1, 2, ...}`. -/
theorem plwDist_triangle {G : Digraph V} {W : ℕ → ℝ≥0} {φ : V → V → ℝ≥0}
    (hW : AntitoneOn W (Set.Ici 1)) (a b c : V) :
    plwDist G W φ a b ≤ plwDist G W φ a c + plwDist G W φ c b := by
  simp only [plwDist]
  rw [ENNReal.iInf_add]
  refine le_iInf fun p ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q ↦ ?_
  calc
    (⨅ r : Walk G a b, (r.totalDist W φ : ℝ≥0∞))
      ≤ ((p.append q).totalDist W φ : ℝ≥0∞) := iInf_le _ (p.append q)
    _ ≤ ((p.totalDist W φ + q.totalDist W φ : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast Walk.totalDist_append_le hW p q
    _ = (p.totalDist W φ : ℝ≥0∞) + (q.totalDist W φ : ℝ≥0∞) := by push_cast; rfl

/-- On any acyclic digraph with non-increasing path-length weights `W`, the path-length-weighted
distance `plwDist G W φ` is an extended quasi-metric (`main.tex:145-160, 200-204`). -/
theorem isExtendedQuasiMetric_plwDist {G : Digraph V} {W : ℕ → ℝ≥0} {φ : V → V → ℝ≥0}
    (hacyc : Relation.Acyclic G.Adj) (hW : AntitoneOn W (Set.Ici 1)) :
    IsExtendedQuasiMetric (plwDist G W φ) := by
  refine ⟨fun a b ↦ ⟨fun ⟨hab, hba⟩ ↦ ?_, ?_⟩, plwDist_triangle hW⟩
  · by_contra hne
    have hnot := Walk.not_nonempty_both_of_acyclic hacyc hne
    by_cases hp : Nonempty (Walk G a b)
    · have hq : IsEmpty (Walk G b a) := not_nonempty_iff.mp fun hq ↦ hnot ⟨hp, hq⟩
      rw [plwDist_eq_top_of_isEmpty hq] at hba
      exact ENNReal.top_ne_zero hba
    · have hp' : IsEmpty (Walk G a b) := not_nonempty_iff.mp hp
      rw [plwDist_eq_top_of_isEmpty hp'] at hab
      exact ENNReal.top_ne_zero hab
  · rintro rfl
    exact ⟨plwDist_self G W φ a, plwDist_self G W φ a⟩

/-- **Constant-weight special case (`main.tex:551`)**: when `W_n = c` for all `n ≥ 1`,
`d_φ(a, b)` equals `c` times the standard weighted shortest-path distance. -/
theorem plwDist_const_weights {G : Digraph V} {W : ℕ → ℝ≥0} {φ : V → V → ℝ≥0} {c : ℝ≥0}
    (hc : c ≠ 0) (hW : ∀ n, 1 ≤ n → W n = c) (a b : V) :
    plwDist G W φ a b = (c : ℝ≥0∞) * ⨅ p : Walk G a b, (p.weightSum φ : ℝ≥0∞) := by
  have hc_top : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hc_zero : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc
  rw [ENNReal.mul_iInf_of_ne hc_zero hc_top]
  simp only [plwDist]
  refine iInf_congr fun p ↦ ?_
  cases p with
  | nil => simp
  | cons h p' =>
    simp only [Walk.totalDist, Walk.length_cons, hW _ (Nat.succ_pos _), ENNReal.coe_mul]

/-- Canonical coercion from `WithTop ℝ≥0` into `ℝ≥0∞`. -/
def withTopToENNReal : WithTop ℝ≥0 → ℝ≥0∞
  | ⊤ => ⊤
  | (r : ℝ≥0) => (r : ℝ≥0∞)

@[simp] theorem withTopToENNReal_top : withTopToENNReal ⊤ = ⊤ := by rfl

theorem withTopToENNReal_coe (r : ℝ≥0) : withTopToENNReal (r : WithTop ℝ≥0) = (r : ℝ≥0∞) :=
  by rfl

private theorem withTopToENNReal_mono {x y : WithTop ℝ≥0} (h : x ≤ y) :
    withTopToENNReal x ≤ withTopToENNReal y := by
  cases x with
  | top =>
    cases y with
    | top => exact le_rfl
    | coe _ => exact absurd h (not_le.mpr (WithTop.coe_lt_top _))
  | coe a =>
    cases y with
    | top => exact le_top
    | coe b =>
      simp only [withTopToENNReal_coe, ENNReal.coe_le_coe]
      exact WithTop.coe_le_coe.mp h

private def walkOfBellmanFordWalk {adj : V → List (V × ℝ≥0)} {G : Digraph V} {φ : V → V → ℝ≥0}
    (hadj : ∀ u v w, (v, w) ∈ adj u ↔ G.Adj u v ∧ φ u v = w) (a : V) :
    ∀ {b : V}, Cslib.Algorithms.Lean.BellmanFord.Walk adj a b → Walk G a b
  | _, .nil => .nil
  | _, .cons p e =>
    (walkOfBellmanFordWalk hadj a p).append (Walk.single ((hadj _ _ _).mp e.2).1)

private theorem weightSum_walkOfBellmanFordWalk {adj : V → List (V × ℝ≥0)} {G : Digraph V}
    {φ : V → V → ℝ≥0} (hadj : ∀ u v w, (v, w) ∈ adj u ↔ G.Adj u v ∧ φ u v = w) {a b : V}
    (p : Cslib.Algorithms.Lean.BellmanFord.Walk adj a b) :
    (walkOfBellmanFordWalk hadj a p).weightSum φ =
      Cslib.Algorithms.Lean.BellmanFord.walkWeight p := by
  refine Cslib.Algorithms.Lean.BellmanFord.Walk.induction ?_ ?_ p
  · simp [walkOfBellmanFordWalk]
  · intro v x w q hq ih
    have hw : φ v x = w := ((hadj v x w).mp hq).2
    change ((walkOfBellmanFordWalk hadj a q).append (Walk.single _)).weightSum φ =
      Cslib.Algorithms.Lean.BellmanFord.walkWeight (q.snoc hq)
    rw [Walk.weightSum_append, Walk.weightSum_single, ih, hw,
      Cslib.Algorithms.Lean.BellmanFord.walkWeight_snoc]

private def bellmanFordWalkOfWalk {adj : V → List (V × ℝ≥0)} {G : Digraph V} {φ : V → V → ℝ≥0}
    (hadj : ∀ u v w, (v, w) ∈ adj u ↔ G.Adj u v ∧ φ u v = w) :
    ∀ {a b : V}, Walk G a b → Cslib.Algorithms.Lean.BellmanFord.Walk adj a b
  | _, _, .nil => .nil
  | _, _, .cons h p =>
    Quiver.Path.comp (Cslib.Algorithms.Lean.BellmanFord.Walk.snoc Quiver.Path.nil
      ((hadj _ _ _).mpr ⟨h, rfl⟩)) (bellmanFordWalkOfWalk hadj p)

private theorem walkWeight_bellmanFordWalkOfWalk {adj : V → List (V × ℝ≥0)} {G : Digraph V}
    {φ : V → V → ℝ≥0} (hadj : ∀ u v w, (v, w) ∈ adj u ↔ G.Adj u v ∧ φ u v = w) {a b : V}
    (p : Walk G a b) :
    Cslib.Algorithms.Lean.BellmanFord.walkWeight (bellmanFordWalkOfWalk hadj p) =
      p.weightSum φ := by
  induction p with
  | nil => simp [bellmanFordWalkOfWalk]
  | cons h p ih =>
    simp only [bellmanFordWalkOfWalk, Cslib.Algorithms.Lean.BellmanFord.walkWeight_comp,
      Cslib.Algorithms.Lean.BellmanFord.walkWeight_snoc,
      Cslib.Algorithms.Lean.BellmanFord.walkWeight_nil, zero_add, ih, Walk.weightSum_cons]

/-- **Bridge to `CslibFrontier` Bellman–Ford (`main.tex:551`)**: for constant positive weights
`W_n = c`, if `d` is the standard shortest-path distance certified by
`Cslib.Algorithms.Lean.BellmanFord.IsShortestDist`, then `plwDist G W φ a b = c · d`. -/
theorem plwDist_const_weights_eq_bellmanFord {adj : V → List (V × ℝ≥0)} {G : Digraph V}
    {W : ℕ → ℝ≥0} {φ : V → V → ℝ≥0} {c : ℝ≥0} (hc : c ≠ 0) (hW : ∀ n, 1 ≤ n → W n = c)
    (hadj : ∀ u v w, (v, w) ∈ adj u ↔ G.Adj u v ∧ φ u v = w)
    {a b : V} {d : WithTop ℝ≥0}
    (hd : Cslib.Algorithms.Lean.BellmanFord.IsShortestDist adj a b d) :
    plwDist G W φ a b = (c : ℝ≥0∞) * withTopToENNReal d := by
  rw [plwDist_const_weights hc hW a b]
  congr 1
  apply le_antisymm
  · rcases hd.1 with rfl | ⟨p, hp⟩
    · exact le_top
    · rw [← hp]
      calc
        (⨅ q : Walk G a b, (q.weightSum φ : ℝ≥0∞))
          ≤ ((walkOfBellmanFordWalk hadj a p).weightSum φ : ℝ≥0∞) := iInf_le _ _
        _ = withTopToENNReal ((Cslib.Algorithms.Lean.BellmanFord.walkWeight p : ℝ≥0) : WithTop ℝ≥0)
            := by
          rw [weightSum_walkOfBellmanFordWalk hadj p, withTopToENNReal_coe]
  · refine le_iInf fun p ↦ ?_
    have hmem : ((p.weightSum φ : ℝ≥0) : WithTop ℝ≥0) ∈
        insert ⊤ (Set.range fun q : Cslib.Algorithms.Lean.BellmanFord.Walk adj a b ↦
          ((Cslib.Algorithms.Lean.BellmanFord.walkWeight q : ℝ≥0) : WithTop ℝ≥0)) :=
      Set.mem_insert_of_mem _ ⟨bellmanFordWalkOfWalk hadj p, by
        dsimp only
        rw [walkWeight_bellmanFordWalkOfWalk hadj p]⟩
    have hle := withTopToENNReal_mono (hd.2 hmem)
    rw [withTopToENNReal_coe] at hle
    exact hle

end PathLengthWeightedDistance

section PowerWeights

/-- Inverse-power path-length weights `W_t = 1 / t^k` (`main.tex:553`). -/
noncomputable def invPowWeight (k : ℝ) (n : ℕ) : ℝ≥0 :=
  ((n : ℝ≥0) ^ k)⁻¹

/-- Inverse-length (average) path-length weights `W_t = 1 / t` (`main.tex:246`). -/
noncomputable def invLengthWeight (n : ℕ) : ℝ≥0 :=
  invPowWeight 1 n

/-- Formula for `invPowWeight k n`. -/
theorem invPowWeight_eq (k : ℝ) (n : ℕ) : invPowWeight k n = ((n : ℝ≥0) ^ k)⁻¹ := by rfl

/-- Equality `invLengthWeight = invPowWeight 1`. -/
theorem invLengthWeight_eq_invPowWeight : invLengthWeight = invPowWeight 1 := by rfl

/-- Formula for `invLengthWeight n = n⁻¹`. -/
theorem invLengthWeight_eq (n : ℕ) : invLengthWeight n = (n : ℝ≥0)⁻¹ := by
  simp [invLengthWeight, invPowWeight]

/-- At length `1`, every inverse-power weight equals `1`. -/
@[simp] theorem invPowWeight_one (k : ℝ) : invPowWeight k 1 = 1 := by
  simp [invPowWeight]

/-- Inverse-power weights are strictly positive for all lengths `n ≥ 1`. -/
theorem invPowWeight_pos (k : ℝ) {n : ℕ} (hn : 1 ≤ n) : 0 < invPowWeight k n := by
  rw [invPowWeight_eq]
  have hnpos : (0 : ℝ≥0) < (n : ℝ≥0) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  exact inv_pos.mpr (NNReal.rpow_pos hnpos)

/-- Inverse-power weights are nonzero for all lengths `n ≥ 1`. -/
theorem invPowWeight_ne_zero (k : ℝ) {n : ℕ} (hn : 1 ≤ n) : invPowWeight k n ≠ 0 :=
  (invPowWeight_pos k hn).ne'

/-- Inverse-power weights `n ↦ n⁻ᵏ` are non-increasing on `{1, 2, ...}` for `k ≥ 0`. -/
theorem invPowWeight_antitoneOn {k : ℝ} (hk : 0 ≤ k) :
    AntitoneOn (invPowWeight k) (Set.Ici 1) := by
  intro m hm n _ hmn
  rw [Set.mem_Ici] at hm
  rw [invPowWeight_eq, invPowWeight_eq]
  have hmpos : (0 : ℝ≥0) < (m : ℝ≥0) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hmn' : (m : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast hmn
  exact inv_anti₀ (NNReal.rpow_pos hmpos) (NNReal.rpow_le_rpow hmn' hk)

/-- Average weights `n ↦ n⁻¹` are non-increasing on `{1, 2, ...}`. -/
theorem invLengthWeight_antitoneOn : AntitoneOn invLengthWeight (Set.Ici 1) :=
  invPowWeight_antitoneOn zero_le_one

/-- Average weights `n ↦ n⁻¹` are strictly positive for `n ≥ 1`. -/
theorem invLengthWeight_pos {n : ℕ} (hn : 1 ≤ n) : 0 < invLengthWeight n :=
  invPowWeight_pos 1 hn

/-- Total distance under inverse-power weights `W_t = t⁻ᵏ` equals `s(P) / l(P)^k`. -/
theorem totalDist_invPowWeight {V : Type*} {G : Digraph V} (k : ℝ) (φ : V → V → ℝ≥0)
    {a b : V} (p : Walk G a b) :
    p.totalDist (invPowWeight k) φ = p.weightSum φ / ((p.length : ℝ≥0) ^ k) := by
  rw [Walk.totalDist_eq, invPowWeight_eq, div_eq_inv_mul]

/-- Total distance under average weights `W_t = t⁻¹` equals `meanEdgeWeight φ p`. -/
theorem totalDist_invLengthWeight {V : Type*} {G : Digraph V} (φ : V → V → ℝ≥0)
    {a b : V} (p : Walk G a b) :
    p.totalDist invLengthWeight φ = p.meanEdgeWeight φ := by
  rw [Walk.totalDist_eq, invLengthWeight_eq, Walk.meanEdgeWeight_eq, div_eq_inv_mul]

end PowerWeights

end Papers.arxiv_2411_00819
