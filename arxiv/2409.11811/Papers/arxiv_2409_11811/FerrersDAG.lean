module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Selig and Haoyue Zhu,
"Abelian and stochastic sandpile models on complete bipartite graphs",
arXiv:2409.11811 (v1), https://arxiv.org/abs/2409.11811.
Original paper copyright (c) 2024 Thomas Selig and Haoyue Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2409_11811/README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Papers.arxiv_2409_11811.Ferrers

/-!
# Bipolar Compatibility DAGs and Strong Ferrers Compatibility for the ASM

Bipolar directed acyclic graphs $\mathrm{DAG}^{\mathrm{SR}}_{m, n}$ and
$\mathrm{DAG}^{\mathrm{DR}}_{m, n}$ representing compatible and strongly compatible pairs of
Ferrers diagrams, together with the strong-compatibility Ferrers bijection $\Psi$ for sorted
deterministically recurrent sandpile configurations on $K_{m, n}^0$ and red-edge (`Add`-step)
path-level identities.

## Main declarations

- `DagSRVert`, `DagSREdge`, `dagSR`, `isAcyclic_dagSR`, `sourceFerrers`, `sinkFerrers`,
  `dagSRSource`, `dagSRSink`, `dagSR_isSource_iff`, `dagSR_isSink_iff`, `stoSortedRecDagSREquiv`,
  `DagSRPath`, `DagSRPath.redEdgeCount`, `level_eq_redEdgeCount_stoSortedRecDagSREquiv`,
  `card_dagSRVert_three_three`, `ex33DagSRPath`, `ex33_dagSR_properties`: bipolar compatibility
  DAG $\mathrm{DAG}^{\mathrm{SR}}_{m, n}$, acyclicity, unique source and sink, path-level identity,
  and concrete $K_{3, 3}^0$ witnesses.
- `isDetRecBipartite_iff_isStronglyCompatible`, `detSortedRecFerrersEquiv`,
  `level_eq_area_sub_detSortedRecFerrersEquiv`, `level_eq_addCount_detSortedRecFerrersEquiv`,
  `ex45DetSortedRec`, `ex45_properties`: strong-compatibility characterisation and bijection $\Psi$
  for deterministically recurrent configurations.
- `DagDREdge`, `dagDR`, `isAcyclic_dagDR`, `dagDR_isSource_iff`, `dagDR_isSink_iff`,
  `detSortedRecDagDREquiv`, `DagDRPath`, `DagDRPath.redEdgeCount`,
  `level_eq_redEdgeCount_detSortedRecDagDREquiv`, `card_ferrers_three_three`, `ex45DagDRPath`,
  `ex45_dagDR_properties`: bipolar compatibility DAG $\mathrm{DAG}^{\mathrm{DR}}_{m, n}$ for the
  ASM, acyclicity, unique source and sink, path-level identity, and concrete $K_{3, 3}^0$
  witnesses.

## Source correspondence

- `SSM_CompBip_ArXiv.tex` (`arXiv:2409.11811v1`):
  `\label{sec:Ferrers}`,
  `\label{fig:dag_ASM}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_11811

/-! ### 1. The bipolar compatibility DAG `DAG^{SR}_{m, n}` -/

section StoDAG

/-- Vertex type of $\mathrm{DAG}^{\mathrm{SR}}_{m, n}$: Ferrers diagrams in
$\mathrm{Ferrers}_{\le m, n}$ of area at least $m$. -/
def DagSRVert (m n : ℕ) : Type := {F : FerrersLe m n // m ≤ F.1.area}
  deriving DecidableEq

/-- Computable `Fintype` instance on `DagSRVert m n`. -/
instance instFintypeDagSRVert (m n : ℕ) : Fintype (DagSRVert m n) :=
  Subtype.fintype fun F : FerrersLe m n ↦ m ≤ F.1.area

/-- Directed edge relation on $\mathrm{DAG}^{\mathrm{SR}}_{m, n}$ (`Shift` or `Add`). -/
def DagSREdge {m n : ℕ} (u v : DagSRVert m n) : Prop := FerrersLegalStep u.1.1 v.1.1

theorem dagSREdge_def {m n : ℕ} (u v : DagSRVert m n) :
    DagSREdge u v = FerrersLegalStep u.1.1 v.1.1 := rfl

/-- The bipolar directed graph $\mathrm{DAG}^{\mathrm{SR}}_{m, n}$ on `DagSRVert m n`. -/
def dagSR (m n : ℕ) : Digraph (DagSRVert m n) where
  Adj := DagSREdge

@[simp, grind =] theorem dagSR_adj {m n : ℕ} (u v : DagSRVert m n) :
    (dagSR m n).Adj u v ↔ DagSREdge u v := Iff.rfl

private def dagSRPotential {m n : ℕ} (u : DagSRVert m n) : ℕ :=
  u.1.1.area * (m * n * n + 1) + (m * n * n - ∑ j : Fin n, u.1.1.row j * j.1)

private theorem dagSRPotential_lt_of_dagSREdge {m n : ℕ} {u v : DagSRVert m n}
    (h : DagSREdge u v) : dagSRPotential u < dagSRPotential v := by
  have hmb : ∀ F : FerrersLe m n, ∑ j : Fin n, F.1.row j * j.1 ≤ m * n * n := fun F ↦
    (Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul (F.row_le j) j.2.le).trans_eq (by
      simp
      ring)
  have hmu := hmb u.1
  have hmv := hmb v.1
  rcases h with hs | ha
  · simp only [dagSRPotential, area_eq_of_ferrersShiftStep hs]
    have := moment_lt_of_ferrersShiftStep hs
    omega
  · simp only [dagSRPotential, area_eq_add_one_of_ferrersAddStep ha, Nat.succ_mul]
    omega

/-- **Acyclicity of $\mathrm{DAG}^{\mathrm{SR}}_{m, n}$**. -/
theorem dagSREdge_irrefl_transGen {m n : ℕ} (u : DagSRVert m n) :
    ¬ Relation.TransGen DagSREdge u u := by
  intro hcyc
  have hlt : ∀ a b : DagSRVert m n, Relation.TransGen DagSREdge a b →
      dagSRPotential a < dagSRPotential b := fun a b hab ↦ by
    induction hab with
    | single hs => exact dagSRPotential_lt_of_dagSREdge hs
    | tail _ hs ih => exact ih.trans (dagSRPotential_lt_of_dagSREdge hs)
  exact lt_irrefl _ (hlt u u hcyc)

/-- **Acyclicity of `dagSR m n` (`Digraph.IsAcyclic`)**. -/
theorem isAcyclic_dagSR (m n : ℕ) : (dagSR m n).IsAcyclic :=
  Digraph.isAcyclic_iff.mpr fun u ↦ dagSREdge_irrefl_transGen u

/-- Directed reachability in $\mathrm{DAG}^{\mathrm{SR}}_{m, n}$ coincides with `IsCompatible`. -/
theorem reflTransGen_dagSREdge_iff_isCompatible {m n : ℕ} (u v : DagSRVert m n) :
    Relation.ReflTransGen DagSREdge u v ↔ IsCompatible u.1.1 v.1.1 := by
  refine ⟨fun h ↦ ?_, fun hcomp ↦ ?_⟩
  · induction h with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail hs
  · obtain ⟨G, hshift, hG_le⟩ := exists_shift_chain_to_le_of_forall_prefix_le
      ((isCompatible_iff_forall_prefix_le u.1.1 v.1.1).mp hcomp)
    have hshift_dag : ∀ H : FerrersDiagram n, Relation.ReflTransGen FerrersShiftStep u.1.1 H →
        ∃ w : DagSRVert m n, w.1.1 = H ∧ Relation.ReflTransGen DagSREdge u w := fun H hH ↦ by
      induction hH with
      | refl => exact ⟨u, rfl, .refl⟩
      | @tail _ H₂ _ hs ih =>
        obtain ⟨w₁, rfl, hw₁⟩ := ih
        exact ⟨⟨⟨H₂, row_le_of_ferrersShiftStep hs w₁.1.row_le⟩,
          (area_eq_of_ferrersShiftStep hs).symm ▸ w₁.2⟩, rfl, hw₁.tail (Or.inl hs)⟩
    obtain ⟨wG, hwG_eq, hu_wG⟩ := hshift_dag G hshift
    have hadd_dag : ∀ H : FerrersDiagram n,
        Relation.ReflTransGen
          (fun G₁ G₂ : FerrersDiagram n ↦ FerrersAddStep G₁ G₂ ∧
            (∀ j, wG.1.1.row j ≤ G₂.row j) ∧ (∀ j, G₂.row j ≤ v.1.1.row j)) wG.1.1 H →
        ∃ w : DagSRVert m n, w.1.1 = H ∧ Relation.ReflTransGen DagSREdge wG w := fun H hH ↦ by
      induction hH with
      | refl => exact ⟨wG, rfl, .refl⟩
      | @tail _ H₂ _ hs ih =>
        obtain ⟨w₁, rfl, hw₁⟩ := ih
        exact ⟨⟨⟨H₂, fun j ↦ (hs.2.2 j).trans (v.1.row_le j)⟩,
          wG.2.trans (Finset.sum_le_sum fun j _ ↦ hs.2.1 j)⟩, rfl, hw₁.tail (Or.inr hs.1)⟩
    obtain ⟨wv, hwv_eq, hwG_wv⟩ := hadd_dag v.1.1
      (reflTransGen_bounded_add_of_forall_le (hwG_eq.symm ▸ hG_le))
    exact Subtype.ext (FerrersLe.ext (congrArg FerrersDiagram.row hwv_eq)) ▸ hu_wG.trans hwG_wv

/-- Source Ferrers diagram $F(0, \dots, 0, m) \in \mathrm{Ferrers}_{m, n}$. -/
def sourceFerrers (m n : ℕ) [NeZero n] : Ferrers m n :=
  ⟨⟨fun j ↦ if j.1 = n - 1 then m else 0, fun j₁ j₂ hj ↦ by
      by_cases h1 : j₁.1 = n - 1
      · have h2 : j₂.1 = n - 1 := by
          have : j₁.1 ≤ j₂.1 := hj
          have := j₂.2
          omega
        simp [h1, h2]
      · simp [h1]⟩, by simp⟩

/-- Sink Ferrers diagram $F(m, \dots, m) \in \mathrm{Ferrers}_{m, n}$. -/
def sinkFerrers (m n : ℕ) [NeZero n] : Ferrers m n :=
  ⟨⟨fun _ ↦ m, monotone_const⟩, rfl⟩

/-- Unique source vertex $F(0, \dots, 0, m)$ of $\mathrm{DAG}^{\mathrm{SR}}_{m, n}$. -/
def dagSRSource (m n : ℕ) [NeZero n] : DagSRVert m n :=
  ⟨(sourceFerrers m n).toFerrersLe, (sourceFerrers m n).area_ge⟩

/-- Unique sink vertex $F(m, \dots, m)$ of $\mathrm{DAG}^{\mathrm{SR}}_{m, n}$. -/
def dagSRSink (m n : ℕ) [NeZero n] : DagSRVert m n :=
  ⟨(sinkFerrers m n).toFerrersLe, (sinkFerrers m n).area_ge⟩

/-- Every vertex of $\mathrm{DAG}^{\mathrm{SR}}_{m, n}$ is reachable from `dagSRSource m n` and
reaches `dagSRSink m n`. -/
theorem reflTransGen_dagSREdge_source_and_sink {m n : ℕ} [NeZero n] (u : DagSRVert m n) :
    Relation.ReflTransGen DagSREdge (dagSRSource m n) u ∧
      Relation.ReflTransGen DagSREdge u (dagSRSink m n) := by
  refine ⟨?_, (reflTransGen_dagSREdge_iff_isCompatible _ _).mpr
    (((isStronglyCompatible_iff_forall_le _ _).mpr u.1.row_le).isCompatible)⟩
  rw [reflTransGen_dagSREdge_iff_isCompatible, isCompatible_iff_forall_prefix_le]
  intro j
  by_cases hj : j.1 = n - 1
  · have hall : Finset.univ.filter (fun r : Fin n ↦ r ≤ j) = Finset.univ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Fin.mk_le_of_le_val (by
        have := r.2
        omega)
    let j_last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    have hpt : ∀ r : Fin n, (dagSRSource m n).1.1.row r = if r = j_last then m else 0 :=
      fun r ↦ by
        change (if r.1 = n - 1 then m else 0) = if r = j_last then m else 0
        by_cases hr : r = j_last
        · subst hr
          simp [j_last]
        · simp [hr, show r.1 ≠ n - 1 from fun h ↦ hr (Fin.ext h)]
    rw [hall, show ∑ r : Fin n, (dagSRSource m n).1.1.row r = m by simp [hpt]]
    exact u.2
  · rw [Finset.sum_eq_zero fun r hr ↦ ?_]
    · exact Nat.zero_le _
    · have hr_lt : r.1 < n - 1 := by
        have : r.1 ≤ j.1 := (Finset.mem_filter.mp hr).2
        have := j.2
        omega
      change (if r.1 = n - 1 then m else 0) = 0
      simp [hr_lt.ne]

/-- **Unique source of $\mathrm{DAG}^{\mathrm{SR}}_{m, n}$**: `v` has in-degree `0` iff
`v = dagSRSource m n`. -/
theorem isSource_dagSR_iff {m n : ℕ} [NeZero n] (v : DagSRVert m n) :
    (∀ u : DagSRVert m n, ¬ DagSREdge u v) ↔ v = dagSRSource m n := by
  refine ⟨fun hno ↦ ?_, ?_⟩
  · rcases (reflTransGen_dagSREdge_source_and_sink v).1.cases_tail with rfl | ⟨u, -, huv⟩
    · rfl
    · exact False.elim (hno u huv)
  · rintro rfl u hu
    exact dagSREdge_irrefl_transGen (dagSRSource m n)
      (Relation.TransGen.tail' (reflTransGen_dagSREdge_source_and_sink u).1 hu)

/-- **Unique source of `dagSR m n` (`Digraph.IsSource`)**. -/
theorem dagSR_isSource_iff {m n : ℕ} [NeZero n] (v : DagSRVert m n) :
    (dagSR m n).IsSource v ↔ v = dagSRSource m n :=
  Digraph.isSource_iff.trans (isSource_dagSR_iff v)

/-- **Unique sink of $\mathrm{DAG}^{\mathrm{SR}}_{m, n}$**: `u` has out-degree `0` iff
`u = dagSRSink m n`. -/
theorem isSink_dagSR_iff {m n : ℕ} [NeZero n] (u : DagSRVert m n) :
    (∀ v : DagSRVert m n, ¬ DagSREdge u v) ↔ u = dagSRSink m n := by
  refine ⟨fun hno ↦ ?_, ?_⟩
  · rcases Relation.ReflTransGen.cases_head
      (reflTransGen_dagSREdge_source_and_sink u).2 with rfl | ⟨v, huv, -⟩
    · rfl
    · exact False.elim (hno v huv)
  · rintro rfl v hv
    exact dagSREdge_irrefl_transGen (dagSRSink m n)
      (Relation.TransGen.head' hv (reflTransGen_dagSREdge_source_and_sink v).2)

/-- **Unique sink of `dagSR m n` (`Digraph.IsSink`)**. -/
theorem dagSR_isSink_iff {m n : ℕ} [NeZero n] (u : DagSRVert m n) :
    (dagSR m n).IsSink u ↔ u = dagSRSink m n :=
  Digraph.isSink_iff.trans (isSink_dagSR_iff u)

/-- Bijection between `StoSortedRec m n` and directed-reachable pairs `(u, v)` in
$\mathrm{DAG}^{\mathrm{SR}}_{m, n}$ whose starting diagram `u` has `m` columns. -/
def stoSortedRecDagSREquiv (m n : ℕ) [NeZero n] :
    StoSortedRec m n ≃ {P : DagSRVert m n × DagSRVert m n //
      P.1.1.1.row ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ = m ∧
        Relation.ReflTransGen DagSREdge P.1 P.2} :=
  (stoSortedRecFerrersEquiv m n).trans
    { toFun := fun P ↦
        let u : DagSRVert m n := ⟨P.1.1.toFerrersLe, P.1.1.area_ge⟩
        let v : DagSRVert m n := ⟨P.1.2, P.1.1.area_ge.trans (area_le_of_isCompatible P.2)⟩
        ⟨(u, v), P.1.1.row_last, (reflTransGen_dagSREdge_iff_isCompatible u v).mpr P.2⟩
      invFun := fun Q ↦ ⟨(⟨Q.1.1.1.1, Q.2.1⟩, Q.1.2.1),
        (reflTransGen_dagSREdge_iff_isCompatible Q.1.1 Q.1.2).mp Q.2.2⟩
      left_inv := fun _ ↦ Subtype.ext (Prod.ext (Ferrers.ext rfl) (FerrersLe.ext rfl))
      right_inv := fun _ ↦ Subtype.ext (Prod.ext
        (Subtype.ext (FerrersLe.ext rfl)) (Subtype.ext (FerrersLe.ext rfl))) }

/-- Typed directed path in $\mathrm{DAG}^{\mathrm{SR}}_{m, n}$ with blue (`Shift`) and red (`Add`)
edges. -/
inductive DagSRPath {m n : ℕ} : DagSRVert m n → DagSRVert m n → Type
  | nil (u : DagSRVert m n) : DagSRPath u u
  | blue {u v w : DagSRVert m n} (h : FerrersShiftStep u.1.1 v.1.1)
      (rest : DagSRPath v w) : DagSRPath u w
  | red {u v w : DagSRVert m n} (h : FerrersAddStep u.1.1 v.1.1)
      (rest : DagSRPath v w) : DagSRPath u w

/-- Number of red (`Add`) edges along a directed path `p : DagSRPath u v`. -/
def DagSRPath.redEdgeCount {m n : ℕ} : {u v : DagSRVert m n} → DagSRPath u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .blue _ rest => rest.redEdgeCount
  | _, _, .red _ rest => rest.redEdgeCount + 1

/-- Number of blue (`Shift`) edges along a directed path `p : DagSRPath u v`. -/
def DagSRPath.blueEdgeCount {m n : ℕ} : {u v : DagSRVert m n} → DagSRPath u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .blue _ rest => rest.blueEdgeCount + 1
  | _, _, .red _ rest => rest.blueEdgeCount

@[simp] theorem DagSRPath.redEdgeCount_nil {m n : ℕ} (u : DagSRVert m n) :
    (DagSRPath.nil u).redEdgeCount = 0 := rfl

@[simp] theorem DagSRPath.redEdgeCount_blue {m n : ℕ} {u v w : DagSRVert m n}
    (h : FerrersShiftStep u.1.1 v.1.1) (rest : DagSRPath v w) :
    (DagSRPath.blue h rest).redEdgeCount = rest.redEdgeCount := rfl

@[simp] theorem DagSRPath.redEdgeCount_red {m n : ℕ} {u v w : DagSRVert m n}
    (h : FerrersAddStep u.1.1 v.1.1) (rest : DagSRPath v w) :
    (DagSRPath.red h rest).redEdgeCount = rest.redEdgeCount + 1 := rfl

/-- Along any directed path `p : DagSRPath u v`, `v.1.1.area = u.1.1.area + p.redEdgeCount`. -/
theorem DagSRPath.area_eq_add_redEdgeCount {m n : ℕ} {u v : DagSRVert m n}
    (p : DagSRPath u v) : v.1.1.area = u.1.1.area + p.redEdgeCount := by
  induction p with
  | nil _ => simp
  | blue hs _ ih =>
    simp only [DagSRPath.redEdgeCount_blue]
    rw [ih, area_eq_of_ferrersShiftStep hs]
  | red ha _ ih =>
    simp only [DagSRPath.redEdgeCount_red]
    have := area_eq_add_one_of_ferrersAddStep ha
    omega

/-- Path-independence of red-edge count in $\mathrm{DAG}^{\mathrm{SR}}_{m, n}$. -/
theorem DagSRPath.redEdgeCount_eq_area_sub {m n : ℕ} {u v : DagSRVert m n}
    (p : DagSRPath u v) : p.redEdgeCount = v.1.1.area - u.1.1.area := by
  have := p.area_eq_add_redEdgeCount
  omega

/-- Nonemptiness of `DagSRPath u v` coincides with directed reachability in
$\mathrm{DAG}^{\mathrm{SR}}_{m, n}$. -/
theorem nonempty_dagSRPath_iff_reflTransGen {m n : ℕ} (u v : DagSRVert m n) :
    Nonempty (DagSRPath u v) ↔ Relation.ReflTransGen DagSREdge u v := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil _ => exact .refl
    | blue hs _ ih => exact .head (Or.inl hs) ih
    | red ha _ ih => exact .head (Or.inr ha) ih
  · intro h
    have happ : ∀ {a b c : DagSRVert m n}, DagSRPath a b → DagSRPath b c → DagSRPath a c := by
      intro _ _ _ p₁ p₂
      induction p₁ with
      | nil _ => exact p₂
      | blue hs _ ihp => exact .blue hs (ihp p₂)
      | red ha _ ihp => exact .red ha (ihp p₂)
    induction h with
    | refl => exact ⟨.nil u⟩
    | tail _ hs ih =>
      rcases ih with ⟨p⟩
      rcases hs with hsh | had
      · exact ⟨happ p (.blue hsh (.nil _))⟩
      · exact ⟨happ p (.red had (.nil _))⟩

/-- Every directed path in $\mathrm{DAG}^{\mathrm{SR}}_{m, n}$ between the diagrams of
`c : StoSortedRec m n` has red-edge count equal to `level c.1.1`. -/
theorem level_eq_redEdgeCount_stoSortedRecDagSREquiv {m n : ℕ} [NeZero n] (c : StoSortedRec m n)
    (p : DagSRPath (stoSortedRecDagSREquiv m n c).1.1 (stoSortedRecDagSREquiv m n c).1.2) :
    level c.1.1 = (p.redEdgeCount : ℤ) := by
  rw [level_eq_area_sub_stoSortedRecFerrersEquiv c]
  have hp := p.area_eq_add_redEdgeCount
  change (stoSortedRecFerrersEquiv m n c).1.2.1.area =
    (stoSortedRecFerrersEquiv m n c).1.1.1.area + p.redEdgeCount at hp
  omega

/-- The graph $\mathrm{DAG}^{\mathrm{SR}}_{3, 3}$ depicted in Figure 4 has `16` vertices. -/
theorem card_dagSRVert_three_three : Fintype.card (DagSRVert 3 3) = 16 := by decide

/-- Intermediate vertex $F(1, 2, 2)$ in $\mathrm{DAG}^{\mathrm{SR}}_{3, 3}$. -/
def ex33MidDagSRVert : DagSRVert 3 3 :=
  ⟨⟨ex33MidFerrers, by decide⟩, by decide⟩

/-- Explicit blue-then-red path $F(1, 1, 3) \to F(1, 2, 2) \to F(2, 2, 2)$ in
$\mathrm{DAG}^{\mathrm{SR}}_{3, 3}$ corresponding to `ex33StoSortedRec`. -/
def ex33DagSRPath :
    DagSRPath (stoSortedRecDagSREquiv 3 3 ex33StoSortedRec).1.1
      (stoSortedRecDagSREquiv 3 3 ex33StoSortedRec).1.2 :=
  DagSRPath.blue (v := ex33MidDagSRVert) ex33_properties.2.2.2.2.1
    (DagSRPath.red (v := (stoSortedRecDagSREquiv 3 3 ex33StoSortedRec).1.2)
      ex33_properties.2.2.2.2.2.1 (.nil _))

/-- Concrete positive edge and path witnesses in $\mathrm{DAG}^{\mathrm{SR}}_{3, 3}$:
`DagSREdge` holds along both steps of `ex33DagSRPath`, `blueEdgeCount = 1`, and
`redEdgeCount = 1 = level ex33StoSortedRec.1.1`. -/
theorem ex33_dagSR_properties :
    DagSREdge (stoSortedRecDagSREquiv 3 3 ex33StoSortedRec).1.1 ex33MidDagSRVert ∧
    DagSREdge ex33MidDagSRVert (stoSortedRecDagSREquiv 3 3 ex33StoSortedRec).1.2 ∧
    ex33DagSRPath.blueEdgeCount = 1 ∧
    ex33DagSRPath.redEdgeCount = 1 :=
  ⟨Or.inl ex33_properties.2.2.2.2.1, Or.inr ex33_properties.2.2.2.2.2.1, rfl, rfl⟩

end StoDAG

/-! ### 2. Strong compatibility bijection for `DetSortedRec_{m, n}` and `DAG^{DR}_{m, n}` -/

section DetBijectionAndDAG

/-- **Strong-compatibility characterisation of `IsDetRecBipartite`**: a stable configuration
$c \in \mathrm{Stable}_{m, n}$ on $K_{m, n}^0$ (`n ≥ 1`) is deterministically recurrent if and only
if $(F(k), F(\mathrm{inc}(c^b)))$ is strongly compatible. -/
theorem isDetRecBipartite_iff_isStronglyCompatible {m n : ℕ} [NeZero n]
    (c : StableBipartiteConfig m n) :
    IsDetRecBipartite c ↔
      IsStronglyCompatible (ferrersOfTop c.1.top c.top_lt).1
        ⟨inc c.1.bot, monotone_inc c.1.bot⟩ := by
  rw [isDetRecBipartite_iff_forall_thresholdCount_le, isStronglyCompatible_iff_forall_le]
  rfl

/-- **Bijection $\Psi$ between `DetSortedRec m n` and strongly compatible Ferrers diagram pairs**
$(F, F') \in \mathrm{Ferrers}_{m, n} \times \mathrm{Ferrers}_{m, n}$. -/
def detSortedRecFerrersEquiv (m n : ℕ) [NeZero n] :
    DetSortedRec m n ≃ {P : Ferrers m n × Ferrers m n // IsStronglyCompatible P.1.1 P.2.1} where
  toFun c := ⟨(ferrersOfTop c.1.1.top c.1.top_lt,
      ⟨⟨c.1.1.bot, c.isSorted.2⟩, bot_last_eq_of_detSortedRec c⟩),
     (isStronglyCompatible_iff_forall_le _ _).mpr c.thresholdCount_le_bot⟩
  invFun P :=
    let raw : BipartiteConfig m n := ⟨topOfFerrers P.1.1, P.1.2.1.row⟩
    have hstab : IsBipartiteStable raw :=
      ⟨(topOfFerrers_monotone_and_lt P.1.1).2, fun j ↦ Nat.lt_succ_of_le (P.1.2.row_le j)⟩
    have hsort : IsSorted raw := ⟨(topOfFerrers_monotone_and_lt P.1.1).1, P.1.2.1.monotone_row⟩
    let cs : StableBipartiteConfig m n := ⟨raw, hstab⟩
    ⟨cs, hsort, by
      rw [isDetRecBipartite_iff_forall_thresholdCount_le_of_isSorted hsort]
      have hF : ferrersOfTop raw.top hstab.1 = P.1.1 := ferrersOfTop_topOfFerrers P.1.1
      intro j
      rw [show thresholdCount raw.top n j = P.1.1.1.row j from
        congrFun (congrArg (fun G ↦ G.1.row) hF) j]
      exact (isStronglyCompatible_iff_forall_le P.1.1.1 P.1.2.1).mp P.2 j⟩
  left_inv c := by
    apply DetSortedRec.ext
    refine BipartiteConfig.ext ?_ rfl
    exact (topOfFerrers_ferrersOfTop c.1.1.top c.1.top_lt).trans
      (inc_eq_self_of_monotone c.isSorted.1)
  right_inv P := Subtype.ext (Prod.ext (ferrersOfTop_topOfFerrers P.1.1) (Ferrers.ext rfl))

@[simp] theorem detSortedRecFerrersEquiv_fst_row {m n : ℕ} [NeZero n] (c : DetSortedRec m n)
    (j : Fin n) :
    (detSortedRecFerrersEquiv m n c).1.1.1.row j = thresholdCount c.1.1.top n j := rfl

@[simp] theorem detSortedRecFerrersEquiv_snd_row {m n : ℕ} [NeZero n] (c : DetSortedRec m n)
    (j : Fin n) : (detSortedRecFerrersEquiv m n c).1.2.1.row j = c.1.1.bot j := rfl

/-- **Level-area identity for $\Psi$ on `DetSortedRec m n`**:
$\mathrm{level}(c) = \mathrm{Area}(F(c^b)) - \mathrm{Area}(F(k))$. -/
theorem level_eq_area_sub_detSortedRecFerrersEquiv {m n : ℕ} [NeZero n] (c : DetSortedRec m n) :
    level c.1.1 = (((detSortedRecFerrersEquiv m n c).1.2.1.area : ℤ) -
      ((detSortedRecFerrersEquiv m n c).1.1.1.area : ℤ)) := by
  rw [level_eq_sum_bot_sub_sum_thresholdCount c.1.2]
  simp [FerrersDiagram.area_def]

/-- Along any legal move sequence `seq` from $F(k)$ to $F(c^b)$ for `c : DetSortedRec m n`,
`level c.1.1 = seq.addCount`. -/
theorem level_eq_addCount_detSortedRecFerrersEquiv {m n : ℕ} [NeZero n] (c : DetSortedRec m n)
    (seq : LegalMoveSeq (detSortedRecFerrersEquiv m n c).1.1.1
      (detSortedRecFerrersEquiv m n c).1.2.1) :
    level c.1.1 = (seq.addCount : ℤ) := by
  rw [level_eq_area_sub_detSortedRecFerrersEquiv c]
  have := seq.area_add_addCount
  omega

/-- Concrete sorted deterministically recurrent configuration $c = (0, 2, 2; 2, 2, 3)$ on
$K_{3, 3}^0$. -/
def ex45DetSortedRec : DetSortedRec 3 3 :=
  let cs : StableBipartiteConfig 3 3 := ⟨⟨![0, 2, 2], ![2, 2, 3]⟩, ⟨by decide, by decide⟩⟩
  have hsort : IsSorted cs.1 := ⟨by decide, by decide⟩
  ⟨cs, hsort, by
    rw [isDetRecBipartite_iff_forall_thresholdCount_le_of_isSorted hsort]
    decide⟩

/-- Intermediate Ferrers diagram $F(1, 2, 3) \in \mathrm{Ferrers}_{3, 3}$. -/
def ex45MidFerrers : Ferrers 3 3 := ⟨⟨![1, 2, 3], by decide⟩, rfl⟩

/-- Verification on $c = (0, 2, 2; 2, 2, 3) \in \mathrm{DetSortedRec}_{3, 3}$:
$F(1, 1, 3) \xrightarrow{\mathrm{Add}} F(1, 2, 3) \xrightarrow{\mathrm{Add}} F(2, 2, 3)$ and
$\mathrm{level}(c) = 2$. -/
theorem ex45_properties :
    (detSortedRecFerrersEquiv 3 3 ex45DetSortedRec).1.1.1.row = ![1, 1, 3] ∧
    (detSortedRecFerrersEquiv 3 3 ex45DetSortedRec).1.2.1.row = ![2, 2, 3] ∧
    FerrersAddStep (detSortedRecFerrersEquiv 3 3 ex45DetSortedRec).1.1.1 ex45MidFerrers.1 ∧
    FerrersAddStep ex45MidFerrers.1 (detSortedRecFerrersEquiv 3 3 ex45DetSortedRec).1.2.1 ∧
    IsStronglyCompatible (detSortedRecFerrersEquiv 3 3 ex45DetSortedRec).1.1.1
      (detSortedRecFerrersEquiv 3 3 ex45DetSortedRec).1.2.1 ∧
    level ex45DetSortedRec.1.1 = 2 := by
  refine ⟨?_, ?_, ⟨1, ?_⟩, ⟨0, ?_⟩, (detSortedRecFerrersEquiv 3 3 ex45DetSortedRec).2, by decide⟩
  · funext j
    fin_cases j <;> decide
  · funext j
    fin_cases j <;> decide
  · funext j
    fin_cases j <;> decide
  · funext j
    fin_cases j <;> decide

/-- Directed `Add`-edge relation on $\mathrm{DAG}^{\mathrm{DR}}_{m, n}$ (`Ferrers m n`). -/
def DagDREdge {m n : ℕ} [NeZero n] (u v : Ferrers m n) : Prop := FerrersAddStep u.1 v.1

theorem dagDREdge_def {m n : ℕ} [NeZero n] (u v : Ferrers m n) :
    DagDREdge u v = FerrersAddStep u.1 v.1 := rfl

/-- The bipolar directed graph $\mathrm{DAG}^{\mathrm{DR}}_{m, n}$ on `Ferrers m n`. -/
def dagDR (m n : ℕ) [NeZero n] : Digraph (Ferrers m n) where
  Adj := DagDREdge

@[simp, grind =] theorem dagDR_adj {m n : ℕ} [NeZero n] (u v : Ferrers m n) :
    (dagDR m n).Adj u v ↔ DagDREdge u v := Iff.rfl

/-- **Acyclicity of $\mathrm{DAG}^{\mathrm{DR}}_{m, n}$**. -/
theorem dagDREdge_irrefl_transGen {m n : ℕ} [NeZero n] (u : Ferrers m n) :
    ¬ Relation.TransGen DagDREdge u u := by
  intro hcyc
  have hlt : ∀ a b : Ferrers m n, Relation.TransGen DagDREdge a b → a.1.area < b.1.area :=
    fun a b hab ↦ by
      induction hab with
      | single hs =>
        rw [area_eq_add_one_of_ferrersAddStep hs]
        exact Nat.lt_succ_self _
      | tail _ hs ih =>
        rw [area_eq_add_one_of_ferrersAddStep hs]
        omega
  exact lt_irrefl _ (hlt u u hcyc)

/-- **Acyclicity of `dagDR m n` (`Digraph.IsAcyclic`)**. -/
theorem isAcyclic_dagDR (m n : ℕ) [NeZero n] : (dagDR m n).IsAcyclic :=
  Digraph.isAcyclic_iff.mpr fun u ↦ dagDREdge_irrefl_transGen u

/-- Directed reachability in $\mathrm{DAG}^{\mathrm{DR}}_{m, n}$ coincides with
`IsStronglyCompatible`. -/
theorem reflTransGen_dagDREdge_iff_isStronglyCompatible {m n : ℕ} [NeZero n]
    (u v : Ferrers m n) :
    Relation.ReflTransGen DagDREdge u v ↔ IsStronglyCompatible u.1 v.1 := by
  refine ⟨fun h ↦ ?_, fun hsc ↦ ?_⟩
  · induction h with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail hs
  · have hlift : ∀ H : FerrersDiagram n,
        Relation.ReflTransGen
          (fun G₁ G₂ : FerrersDiagram n ↦ FerrersAddStep G₁ G₂ ∧
            (∀ j, u.1.row j ≤ G₂.row j) ∧ (∀ j, G₂.row j ≤ v.1.row j)) u.1 H →
        ∃ w : Ferrers m n, w.1 = H ∧ Relation.ReflTransGen DagDREdge u w := fun H hH ↦ by
      induction hH with
      | refl => exact ⟨u, rfl, .refl⟩
      | @tail _ H₂ _ hs ih =>
        obtain ⟨w₁, rfl, hw₁⟩ := ih
        let j_last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
        have hlast : H₂.row j_last = m := by
          have h1 := hs.2.1 j_last
          have h2 := hs.2.2 j_last
          rw [u.row_last] at h1
          rw [v.row_last] at h2
          omega
        exact ⟨⟨H₂, hlast⟩, rfl, hw₁.tail hs.1⟩
    obtain ⟨wv, hwv_eq, hu_wv⟩ := hlift v.1 (reflTransGen_bounded_add_of_forall_le
      ((isStronglyCompatible_iff_forall_le u.1 v.1).mp hsc))
    exact Ferrers.ext (congrArg FerrersDiagram.row hwv_eq) ▸ hu_wv

/-- Every vertex of $\mathrm{DAG}^{\mathrm{DR}}_{m, n}$ is reachable from `sourceFerrers m n` and
reaches `sinkFerrers m n`. -/
theorem reflTransGen_dagDREdge_source_and_sink {m n : ℕ} [NeZero n] (u : Ferrers m n) :
    Relation.ReflTransGen DagDREdge (sourceFerrers m n) u ∧
      Relation.ReflTransGen DagDREdge u (sinkFerrers m n) := by
  rw [reflTransGen_dagDREdge_iff_isStronglyCompatible,
    reflTransGen_dagDREdge_iff_isStronglyCompatible,
    isStronglyCompatible_iff_forall_le, isStronglyCompatible_iff_forall_le]
  refine ⟨fun j ↦ ?_, u.row_le⟩
  change (if j.1 = n - 1 then m else 0) ≤ u.1.row j
  by_cases hj : j.1 = n - 1
  · simp only [hj, ↓reduceIte]
    rw [show j = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ from Fin.ext hj, u.row_last]
  · simp [hj]

/-- **Unique source of $\mathrm{DAG}^{\mathrm{DR}}_{m, n}$**: `v` has in-degree `0` iff
`v = sourceFerrers m n`. -/
theorem isSource_dagDR_iff {m n : ℕ} [NeZero n] (v : Ferrers m n) :
    (∀ u : Ferrers m n, ¬ DagDREdge u v) ↔ v = sourceFerrers m n := by
  refine ⟨fun hno ↦ ?_, ?_⟩
  · rcases (reflTransGen_dagDREdge_source_and_sink v).1.cases_tail with rfl | ⟨u, -, huv⟩
    · rfl
    · exact False.elim (hno u huv)
  · rintro rfl u hu
    exact dagDREdge_irrefl_transGen (sourceFerrers m n)
      (Relation.TransGen.tail' (reflTransGen_dagDREdge_source_and_sink u).1 hu)

/-- **Unique source of `dagDR m n` (`Digraph.IsSource`)**. -/
theorem dagDR_isSource_iff {m n : ℕ} [NeZero n] (v : Ferrers m n) :
    (dagDR m n).IsSource v ↔ v = sourceFerrers m n :=
  Digraph.isSource_iff.trans (isSource_dagDR_iff v)

/-- **Unique sink of $\mathrm{DAG}^{\mathrm{DR}}_{m, n}$**: `u` has out-degree `0` iff
`u = sinkFerrers m n`. -/
theorem isSink_dagDR_iff {m n : ℕ} [NeZero n] (u : Ferrers m n) :
    (∀ v : Ferrers m n, ¬ DagDREdge u v) ↔ u = sinkFerrers m n := by
  refine ⟨fun hno ↦ ?_, ?_⟩
  · rcases Relation.ReflTransGen.cases_head
      (reflTransGen_dagDREdge_source_and_sink u).2 with rfl | ⟨v, huv, -⟩
    · rfl
    · exact False.elim (hno v huv)
  · rintro rfl v hv
    exact dagDREdge_irrefl_transGen (sinkFerrers m n)
      (Relation.TransGen.head' hv (reflTransGen_dagDREdge_source_and_sink v).2)

/-- **Unique sink of `dagDR m n` (`Digraph.IsSink`)**. -/
theorem dagDR_isSink_iff {m n : ℕ} [NeZero n] (u : Ferrers m n) :
    (dagDR m n).IsSink u ↔ u = sinkFerrers m n :=
  Digraph.isSink_iff.trans (isSink_dagDR_iff u)

/-- Bijection between `DetSortedRec m n` and directed-reachable pairs in
$\mathrm{DAG}^{\mathrm{DR}}_{m, n}$. -/
def detSortedRecDagDREquiv (m n : ℕ) [NeZero n] :
    DetSortedRec m n ≃
      {P : Ferrers m n × Ferrers m n // Relation.ReflTransGen DagDREdge P.1 P.2} :=
  (detSortedRecFerrersEquiv m n).trans
    (Equiv.subtypeEquivRight fun P ↦
      (reflTransGen_dagDREdge_iff_isStronglyCompatible P.1 P.2).symm)

/-- Typed directed path of red (`Add`) edges in $\mathrm{DAG}^{\mathrm{DR}}_{m, n}$. -/
inductive DagDRPath {m n : ℕ} [NeZero n] : Ferrers m n → Ferrers m n → Type
  | nil (u : Ferrers m n) : DagDRPath u u
  | cons {u v w : Ferrers m n} (h : DagDREdge u v) (rest : DagDRPath v w) : DagDRPath u w

/-- Number of red (`Add`) edges along a directed path `p : DagDRPath u v`. -/
def DagDRPath.redEdgeCount {m n : ℕ} [NeZero n] : {u v : Ferrers m n} → DagDRPath u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ rest => rest.redEdgeCount + 1

@[simp] theorem DagDRPath.redEdgeCount_nil {m n : ℕ} [NeZero n] (u : Ferrers m n) :
    (DagDRPath.nil u).redEdgeCount = 0 := rfl

@[simp] theorem DagDRPath.redEdgeCount_cons {m n : ℕ} [NeZero n] {u v w : Ferrers m n}
    (h : DagDREdge u v) (rest : DagDRPath v w) :
    (DagDRPath.cons h rest).redEdgeCount = rest.redEdgeCount + 1 := rfl

/-- Along any directed path `p : DagDRPath u v`, `v.1.area = u.1.area + p.redEdgeCount`. -/
theorem DagDRPath.area_eq_add_redEdgeCount {m n : ℕ} [NeZero n] {u v : Ferrers m n}
    (p : DagDRPath u v) : v.1.area = u.1.area + p.redEdgeCount := by
  induction p with
  | nil _ => simp
  | cons h _ ih =>
    simp only [DagDRPath.redEdgeCount_cons]
    have := area_eq_add_one_of_ferrersAddStep h
    omega

/-- Path-independence of red-edge count in $\mathrm{DAG}^{\mathrm{DR}}_{m, n}$. -/
theorem DagDRPath.redEdgeCount_eq_area_sub {m n : ℕ} [NeZero n] {u v : Ferrers m n}
    (p : DagDRPath u v) : p.redEdgeCount = v.1.area - u.1.area := by
  have := p.area_eq_add_redEdgeCount
  omega

/-- Nonemptiness of `DagDRPath u v` coincides with directed reachability in
$\mathrm{DAG}^{\mathrm{DR}}_{m, n}$. -/
theorem nonempty_dagDRPath_iff_reflTransGen {m n : ℕ} [NeZero n] (u v : Ferrers m n) :
    Nonempty (DagDRPath u v) ↔ Relation.ReflTransGen DagDREdge u v := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil _ => exact .refl
    | cons h _ ih => exact .head h ih
  · intro h
    have happ : ∀ {a b c : Ferrers m n}, DagDRPath a b → DagDRPath b c → DagDRPath a c := by
      intro _ _ _ p₁ p₂
      induction p₁ with
      | nil _ => exact p₂
      | cons h _ ihp => exact .cons h (ihp p₂)
    induction h with
    | refl => exact ⟨.nil u⟩
    | tail _ hs ih =>
      rcases ih with ⟨p⟩
      exact ⟨happ p (.cons hs (.nil _))⟩

/-- Every directed path in $\mathrm{DAG}^{\mathrm{DR}}_{m, n}$ between the diagrams of
`c : DetSortedRec m n` has red-edge count equal to `level c.1.1`. -/
theorem level_eq_redEdgeCount_detSortedRecDagDREquiv {m n : ℕ} [NeZero n] (c : DetSortedRec m n)
    (p : DagDRPath (detSortedRecDagDREquiv m n c).1.1 (detSortedRecDagDREquiv m n c).1.2) :
    level c.1.1 = (p.redEdgeCount : ℤ) := by
  rw [level_eq_area_sub_detSortedRecFerrersEquiv c]
  have hp := p.area_eq_add_redEdgeCount
  change (detSortedRecFerrersEquiv m n c).1.2.1.area =
    (detSortedRecFerrersEquiv m n c).1.1.1.area + p.redEdgeCount at hp
  omega

/-- The graph $\mathrm{DAG}^{\mathrm{DR}}_{3, 3}$ depicted in Figure 6 has `10` vertices. -/
theorem card_ferrers_three_three : Fintype.card (Ferrers 3 3) = 10 := by decide

/-- Explicit two-step red path $F(1, 1, 3) \to F(1, 2, 3) \to F(2, 2, 3)$ in
$\mathrm{DAG}^{\mathrm{DR}}_{3, 3}$ corresponding to `ex45DetSortedRec`. -/
def ex45DagDRPath :
    DagDRPath (detSortedRecDagDREquiv 3 3 ex45DetSortedRec).1.1
      (detSortedRecDagDREquiv 3 3 ex45DetSortedRec).1.2 :=
  DagDRPath.cons (v := ex45MidFerrers) ex45_properties.2.2.1
    (DagDRPath.cons ex45_properties.2.2.2.1 (.nil _))

/-- Concrete positive edge and path witnesses in $\mathrm{DAG}^{\mathrm{DR}}_{3, 3}$:
`DagDREdge` holds along both steps of `ex45DagDRPath` and
`ex45DagDRPath.redEdgeCount = 2 = level ex45DetSortedRec.1.1`. -/
theorem ex45_dagDR_properties :
    DagDREdge (detSortedRecDagDREquiv 3 3 ex45DetSortedRec).1.1 ex45MidFerrers ∧
    DagDREdge ex45MidFerrers (detSortedRecDagDREquiv 3 3 ex45DetSortedRec).1.2 ∧
    ex45DagDRPath.redEdgeCount = 2 :=
  ⟨ex45_properties.2.2.1, ex45_properties.2.2.2.1, rfl⟩

end DetBijectionAndDAG

end Papers.arxiv_2409_11811
