module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carles Cardó, "A note on the probability of a groupoid having deficient sets", arXiv:2407.16766
(v1, 2024-07-23), https://arxiv.org/abs/2407.16766v1. Original paper copyright (c) 2024 Carles
Cardó,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/


public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2407_16766.PartialGroupoid

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Lemma 2.9 Counterexamples, Realization Counts, and Class-Sum Asymptotics

Formalizes Section 2 (lines 240--310) of `anotedef.tex`
(`arXiv:2407.16766v1`, 2024-07-23): counterexamples refuting the literal and union-of-squares
readings of $\alpha$ and the spanning-path claim in the proof of Lemma 2.9,
realization counts `card_realizes_le` and `card_realizes_disjoint`, and convergence of the $k$-th
inclusion-exclusion sum to $(7/2)^k / k!$.

## Main declarations

- `Papers.arxiv_2407_16766.lemma3_literalAlpha_counterexample`,
  `Papers.arxiv_2407_16766.lemma3_unionEdgeAlpha_counterexample`,
  `Papers.arxiv_2407_16766.lemma3_unionEdgeAlpha_not_invariant`,
  `Papers.arxiv_2407_16766.starK13Diagram`,
  `Papers.arxiv_2407_16766.starK13_no_hamiltonian_path`:
  explicit finite counterexamples to the literal $\alpha$ formula, the union-of-squares variant,
  and the spanning-path assumption for connected diagrams.
- `Papers.arxiv_2407_16766.card_realizes_le`, `Papers.arxiv_2407_16766.card_realizes_disjoint`,
  `Papers.arxiv_2407_16766.intersectionSum`, `Papers.arxiv_2407_16766.nonDisjointSum`,
  `Papers.arxiv_2407_16766.disjointSum`,
  `Papers.arxiv_2407_16766.intersectionSum_eq_sum_config`,
  `Papers.arxiv_2407_16766.tendsto_nonDisjointSum_zero`,
  `Papers.arxiv_2407_16766.tendsto_disjointSum_eq`,
  `Papers.arxiv_2407_16766.tendsto_intersectionSum_eq`: realization counting and class-sum limits.

## Source correspondence

Source file: `anotedef.tex` (`arXiv:2407.16766v1`):
- Section 2, Lemma 2.9 (`\label{Lemma3}`, lines 240--250): `lemma3_literalAlpha_counterexample`,
  `lemma3_unionEdgeAlpha_counterexample`, `lemma3_unionEdgeAlpha_not_invariant`.
- Section 2, Lemma 2.9 proof (lines 255--260): `starK13_no_hamiltonian_path`.
- Section 2, Theorem 2.11 proof (`\label{TheoremProb}`, lines 286--310): `card_realizes_le`,
  `card_realizes_disjoint`, `intersectionSum`, `intersectionSum_eq_sum_config`,
  `tendsto_nonDisjointSum_zero`, `tendsto_disjointSum_eq`, `tendsto_intersectionSum_eq`.

## Formalization Notes

Three discrepancies in Section 2 (`anotedef.tex`, lines 240--260,
`arXiv:2407.16766v1`):
1. Line 241 defines $\alpha(C) = |(\bigcup C) \cdot (\bigcup C)|$. For a disjoint 2-configuration
   on `Fin 12`, off-diagonal products between distinct edges can take 8 additional distinct values,
   giving `literalAlpha op C = 12 > 4 = 2 * k = k + c` (`lemma3_literalAlpha_counterexample`).
2. Replacing $(\bigcup C) \cdot (\bigcup C)$ by $\bigcup_{D \in C} (D \cdot D)$ can also fail
   Lemma 2.9(ii) and equivalence invariance when disjoint edges share output values on `Fin 4`,
   giving `unionEdgeAlpha op C = 2 ≠ 4 = 2 * k` (`lemma3_unionEdgeAlpha_counterexample`,
   `lemma3_unionEdgeAlpha_not_invariant`).
3. Line 256 asserts that every connected diagram is obtained by adding edges to a spanning path
   diagram; the connected 4-vertex star diagram $K_{1,3}$ has no Hamiltonian path or spanning
   subgraph isomorphic to `pathGraph 4` (`starK13_no_hamiltonian_path`).
-/

@[expose] public section

namespace Papers.arxiv_2407_16766

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped Nat

private lemma eq_of_pair_eq_of_lt {A : Type*} [LinearOrder A] {i₁ j₁ i₂ j₂ : A}
    (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) (heq : ({i₁, j₁} : Finset A) = {i₂, j₂}) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hi₁ : i₁ ∈ ({i₂, j₂} : Finset A) := heq ▸ Finset.mem_insert_self i₁ {j₁}
  have hj₁ : j₁ ∈ ({i₂, j₂} : Finset A) :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
  have hi₂ : i₂ ∈ ({i₁, j₁} : Finset A) := heq.symm ▸ Finset.mem_insert_self i₂ {j₂}
  have hj₂ : j₂ ∈ ({i₁, j₁} : Finset A) :=
    heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁ hj₁ hi₂ hj₂
  rcases hi₁ with rfl | rfl <;> rcases hi₂ with h | h <;> rcases hj₁ with h' | h' <;>
    rcases hj₂ with h'' | h'' <;> exact ⟨by order, by order⟩

private lemma fin2_ne_eq {a b c : Fin 2} (hac : a ≠ c) (hbc : b ≠ c) : a = b := by omega

private lemma exists_pat_eq_zero_and_one (t : Fin 7) :
    (∃ a b : Fin 2, properTypePattern t a b = 0) ∧
      (∃ a b : Fin 2, properTypePattern t a b = 1) := by fin_cases t <;> decide

/-! ### Partial groupoid graphs, candidate $\alpha$ functions, and diagram parameter quotient -/

/-! ### Lemma 3 errata counterexamples -/

section Lemma3Errata

private def exOp1 : Fin 4 → Fin 4 → Fin 4 := fun a b ↦
  if (a = 0 ∧ b = 0) ∨ (a = 2 ∧ b = 2) then 0 else 1

private def exOp2 : Fin 4 → Fin 4 → Fin 4 := fun a b ↦
  if a = 0 ∧ b = 0 then 0 else if (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) then 1
  else if a = 2 ∧ b = 2 then 2 else 3

private lemma hasProperType_one_of_eq {n : ℕ} (op : Fin n → Fin n → Fin n) {a b : Fin n}
    (x y : Fin n) (hab : a < b) (hxy : x ≠ y)
    (h00 : op a a = x) (h01 : op a b = y) (h10 : op b a = y) (h11 : op b b = y) :
    HasProperType op {a, b} 0 := by
  rw [hasProperType_iff]
  exact ⟨a, b, hab, rfl, (hasPairType_one_iff op a b).mpr ⟨x, y, hxy, h00, h01, h10, h11⟩⟩

private def exConfig4 : Config 2 4 where
  edges := {{0, 1}, {2, 3}}
  card_edges := by rw [Finset.card_insert_of_notMem (by decide), Finset.card_singleton]
  edge_card_two D hD := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD; rcases hD with rfl | rfl <;> decide
  label _ := 0
  realizable := by
    refine ⟨exOp1, fun D hD ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl
    · exact hasProperType_one_of_eq exOp1 0 1 (by decide) (by decide) rfl rfl rfl rfl
    · exact hasProperType_one_of_eq exOp1 0 1 (by decide) (by decide) rfl rfl rfl rfl

private lemma exConfig4_isDisjoint : exConfig4.IsDisjoint := by
  intro D₁ h1 D₂ h2 hne
  simp only [exConfig4, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact False.elim (hne rfl)
  · decide
  · decide
  · exact False.elim (hne rfl)

private lemma exConfig4_realizes_exOp1 : exConfig4.Realizes exOp1 := fun D hD ↦ by
  change HasProperType exOp1 D 0
  simp only [exConfig4, Finset.mem_insert, Finset.mem_singleton] at hD
  rcases hD with rfl | rfl <;> exact hasProperType_one_of_eq exOp1 0 1 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private lemma exConfig4_unionEdgeAlpha_exOp1 : unionEdgeAlpha exOp1 exConfig4 = 2 := by
  have hbi : (exConfig4.edges.biUnion fun D ↦ opImage exOp1 D) = {0, 1} := by
    ext z; simp only [Finset.mem_biUnion, exConfig4, Finset.mem_insert,
      Finset.mem_singleton, mem_opImage_iff]; fin_cases z <;> decide
  rw [unionEdgeAlpha_def, hbi]; decide

/-- Counterexample for `literalAlpha op C = |(⋃ C) · (⋃ C)|`: there is a disjoint
2-configuration `C` on `Fin 12` realized by `op` with `literalAlpha op C = 12 > 4 =
2 * C.diagram.k = C.diagram.k + C.diagram.c`. -/
theorem lemma3_literalAlpha_counterexample :
    ∃ (C : Config 2 12) (op : Fin 12 → Fin 12 → Fin 12),
      C.IsDisjoint ∧ C.Realizes op ∧ literalAlpha op C = 12 ∧
        2 * C.diagram.k < literalAlpha op C ∧ C.diagram.k + C.diagram.c < literalAlpha op C := by
  let op : Fin 12 → Fin 12 → Fin 12 := fun a b ↦
    if a = 0 ∧ b = 0 then 0 else if (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) then 1
    else if a = 2 ∧ b = 2 then 2 else if (a = 2 ∨ a = 3) ∧ (b = 2 ∨ b = 3) then 3
    else if a = 0 ∧ b = 2 then 4 else if a = 0 ∧ b = 3 then 5
    else if a = 1 ∧ b = 2 then 6 else if a = 1 ∧ b = 3 then 7
    else if a = 2 ∧ b = 0 then 8 else if a = 2 ∧ b = 1 then 9
    else if a = 3 ∧ b = 0 then 10 else if a = 3 ∧ b = 1 then 11 else 0
  have hreal : ∀ D ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 12))), HasProperType op D 0 := by
    intro D hD; simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl
    · exact hasProperType_one_of_eq op 0 1 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    · exact hasProperType_one_of_eq op 2 3 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
  let C : Config 2 12 :=
    { edges := {{0, 1}, {2, 3}}
      card_edges := by rw [Finset.card_insert_of_notMem (by decide), Finset.card_singleton]
      edge_card_two := fun D hD ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hD
        rcases hD with rfl | rfl <;> decide
      label := fun _ ↦ 0, realizable := ⟨op, hreal⟩ }
  have hdisj : C.IsDisjoint := by
    intro D₁ h1 D₂ h2 hne
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact False.elim (hne rfl)
    · decide
    · decide
    · exact False.elim (hne rfl)
  have hmem : ∀ x ∈ ({0, 1, 2, 3} : Finset (Fin 12)), x ∈ C.support := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact Config.mem_support_iff.mpr (by
      first | exact ⟨{0, 1}, by simp [C], by decide⟩ | exact ⟨{2, 3}, by simp [C], by decide⟩)
  let wit : Fin 12 → Fin 12 × Fin 12 :=
    ![(0, 0), (0, 1), (2, 2), (2, 3), (0, 2), (0, 3),
      (1, 2), (1, 3), (2, 0), (2, 1), (3, 0), (3, 1)]
  have him : opImage op C.support = Finset.univ := by
    ext z; simp only [mem_opImage_iff, Finset.mem_univ, iff_true]
    refine ⟨(wit z).1, hmem _ (by fin_cases z <;> decide),
      (wit z).2, hmem _ (by fin_cases z <;> decide), by fin_cases z <;> decide⟩
  have halpha : literalAlpha op C = 12 := by
    rw [literalAlpha_def, him, Finset.card_univ, Fintype.card_fin]
  have hk : C.diagram.k = 2 := C.diagram_k_eq
  have hc : C.diagram.c = 2 := (C.diagram_c_eq_k_iff_isDisjoint.mpr hdisj).symm ▸ rfl
  refine ⟨C, op, hdisj, fun D hD ↦ hreal D hD, halpha, by omega, by omega⟩

/-- Counterexample for `unionEdgeAlpha op C = |⋃_{D ∈ C} (D · D)|`: there is a disjoint
2-configuration `C` on `Fin 4` realized by `op` with
`unionEdgeAlpha op C = 2 ≠ 4 = 2 * C.diagram.k`. -/
theorem lemma3_unionEdgeAlpha_counterexample :
    ∃ (C : Config 2 4) (op : Fin 4 → Fin 4 → Fin 4),
      C.IsDisjoint ∧ C.Realizes op ∧ unionEdgeAlpha op C = 2 ∧
        C.diagram.k = 2 ∧ unionEdgeAlpha op C ≠ 2 * C.diagram.k :=
  ⟨exConfig4, exOp1, exConfig4_isDisjoint, exConfig4_realizes_exOp1,
    exConfig4_unionEdgeAlpha_exOp1, exConfig4.diagram_k_eq, by
    rw [exConfig4_unionEdgeAlpha_exOp1, exConfig4.diagram_k_eq]; omega⟩

/-- **Non-invariance of `unionEdgeAlpha`**: two operations `op₁, op₂` on `Fin 4` realizing the
same disjoint 2-configuration give different values `2` and `4` for `unionEdgeAlpha`. -/
theorem lemma3_unionEdgeAlpha_not_invariant :
    ∃ (C : Config 2 4) (op₁ op₂ : Fin 4 → Fin 4 → Fin 4),
      C.IsDisjoint ∧ C.Realizes op₁ ∧ C.Realizes op₂ ∧
        unionEdgeAlpha op₁ C = 2 ∧ unionEdgeAlpha op₂ C = 4 := by
  have hreal₂ : exConfig4.Realizes exOp2 := fun D hD ↦ by
    change HasProperType exOp2 D 0
    simp only [exConfig4, Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl
    · exact hasProperType_one_of_eq exOp2 0 1 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    · exact hasProperType_one_of_eq exOp2 2 3 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
  have hbi₂ : (exConfig4.edges.biUnion fun D ↦ opImage exOp2 D) = Finset.univ := by
    ext z; simp only [Finset.mem_biUnion, exConfig4, Finset.mem_insert,
      Finset.mem_singleton, mem_opImage_iff, Finset.mem_univ, iff_true]; fin_cases z <;> decide
  exact ⟨exConfig4, exOp1, exOp2, exConfig4_isDisjoint, exConfig4_realizes_exOp1, hreal₂,
    exConfig4_unionEdgeAlpha_exOp1,
    by rw [unionEdgeAlpha_def, hbi₂, Finset.card_univ, Fintype.card_fin]⟩

/-- The connected 4-vertex star diagram $K_{1,3}$ on `Fin 4` centered at `0` with all edges
labelled $T_1$. -/
def starK13Diagram : GroupoidDiagram (Fin 4) where
  graph := SimpleGraph.starGraph (0 : Fin 4)
  no_isolated v := by by_cases hv : v = 0 <;> [exact ⟨1, by simp [hv]⟩; exact ⟨0, by simp [hv]⟩]
  label _ := 0

/-- `starK13Diagram` is connected. -/
theorem starK13Diagram_connected : starK13Diagram.graph.Connected :=
  SimpleGraph.connected_starGraph 0

/-- `starK13Diagram` is realized by a 3-configuration on `Fin 4`. -/
theorem starK13Diagram_realizable :
    ∃ C : Config 3 4, Nonempty (C.diagram.Equiv starK13Diagram) := by
  let edges : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}}
  let op : Fin 4 → Fin 4 → Fin 4 := fun a b ↦ if a = 0 ∧ b = 0 then 0 else 1
  have hreal : ∀ D ∈ edges, HasProperType op D 0 := fun D hD ↦ by
    simp only [edges, Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl <;> exact hasProperType_one_of_eq op 0 1 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  let C : Config 3 4 :=
    { edges := edges, card_edges := by decide
      edge_card_two := fun D hD ↦ by
        simp only [edges, Finset.mem_insert, Finset.mem_singleton] at hD
        rcases hD with rfl | rfl | rfl <;> decide
      label := fun _ ↦ 0, realizable := ⟨op, hreal⟩ }
  have hsup : ∀ x : Fin 4, x ∈ C.support := fun x ↦ by
    simp only [Config.mem_support_iff, C, edges, Finset.mem_insert, Finset.mem_singleton]
    fin_cases x <;> [exact ⟨{0, 1}, Or.inl rfl, by decide⟩;
      exact ⟨{0, 1}, Or.inl rfl, by decide⟩;
      exact ⟨{0, 2}, Or.inr (Or.inl rfl), by decide⟩;
      exact ⟨{0, 3}, Or.inr (Or.inr rfl), by decide⟩]
  let iso : ↥C.support ≃o Fin 4 :=
    ⟨⟨fun x ↦ x.1, fun x ↦ ⟨x, hsup x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  refine ⟨C, ⟨{ toOrderIso := iso, map_adj_iff := ?_, map_label := ?_ }⟩⟩
  · intro ⟨u, _⟩ ⟨v, _⟩
    dsimp only [starK13Diagram, iso]; rw [Config.diagram_adj_iff]
    change (SimpleGraph.starGraph (0 : Fin 4)).Adj u v ↔ ({u, v} : Finset (Fin 4)) ∈ edges
    fin_cases u <;> fin_cases v <;> decide
  · intro e he; induction e using Sym2.ind with | _ u v =>
    rw [Config.diagram_label_mk C he]; rfl

/-- The connected 4-vertex star diagram $K_{1,3}$ has no Hamiltonian path and no spanning
subgraph isomorphic to `SimpleGraph.pathGraph 4`. -/
theorem starK13_no_hamiltonian_path :
    (∀ u v : Fin 4, ∀ p : starK13Diagram.graph.Walk u v, ¬ p.IsHamiltonian) ∧
    (∀ H : SimpleGraph (Fin 4), H ≤ starK13Diagram.graph →
      IsEmpty (H ≃g SimpleGraph.pathGraph 4)) := by
  refine ⟨fun u v p hp ↦ ?_, fun H hle ↦ ⟨fun e ↦ ?_⟩⟩
  · have hlen : p.length = 3 := by simpa using hp.length_eq
    have hnodup : p.support.Nodup := hp.isPath.support_nodup
    rcases p with _ | ⟨h01, q1⟩; · simp at hlen
    rcases q1 with _ | ⟨h12, q2⟩; · simp at hlen
    rcases q2 with _ | ⟨h23, q3⟩; · simp at hlen
    rcases q3 with _ | ⟨_, _⟩
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
      rcases (SimpleGraph.starGraph_adj.mp h01).2 with h | h <;>
        rcases (SimpleGraph.starGraph_adj.mp h23).2 with h' | h'
      · exact absurd (h.trans h'.symm) hnodup.1.2.1
      · exact absurd (h.trans h'.symm) hnodup.1.2.2
      · exact absurd (h.trans h'.symm) hnodup.2.1.1
      · exact absurd (h.trans h'.symm) hnodup.2.1.2
    · simp only [SimpleGraph.Walk.length_cons] at hlen; omega
  · have h01 := hle ((e.symm.map_adj_iff).mpr (by decide : (SimpleGraph.pathGraph 4).Adj 0 1))
    have h23 := hle ((e.symm.map_adj_iff).mpr (by decide : (SimpleGraph.pathGraph 4).Adj 2 3))
    rcases (SimpleGraph.starGraph_adj.mp h01).2 with h | h <;>
      rcases (SimpleGraph.starGraph_adj.mp h23).2 with h' | h' <;>
      exact absurd (e.symm.injective (h.trans h'.symm)) (by decide)

end Lemma3Errata

/-! ### Realization counting and class-sum asymptotics (lines 286--310) -/

section RealizationAsymptotics

private lemma realizes_eq_on_paramRel_eqvGen {k n : ℕ} {C : Config k n}
    {op : Fin n → Fin n → Fin n} (hop : C.Realizes op) :
    ∀ {p q : DiagramDomain C.diagram},
      Relation.EqvGen (paramRel C.diagram) p q → op p.1.1.1 p.1.2.1 = op q.1.1.1 q.1.2.1 := by
  intro p q hpq
  induction hpq with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel p q hrel =>
    obtain ⟨i, j, hij, hadj, hp1, hp2, hq1, hq2, hpat⟩ := hrel
    have hD : ({i.1, j.1} : Finset (Fin n)) ∈ C.edges := (C.diagram_adj_iff i j).mp hadj
    have hprop := hop {i.1, j.1} hD; rw [hasProperType_iff] at hprop
    obtain ⟨i', j', hij', heq', x, y, -, h00, h01, h10, h11⟩ := hprop
    obtain ⟨rfl, rfl⟩ := eq_of_pair_eq_of_lt (show i.1 < j.1 from hij) hij' heq'
    rw [C.diagram_label_mk hadj] at hpat
    have hval : ∀ z : DiagramDomain C.diagram,
        (z.1.1 = i ∨ z.1.1 = j) → (z.1.2 = i ∨ z.1.2 = j) →
          op z.1.1.1 z.1.2.1 =
            if properTypePattern (C.label ⟨{i.1, j.1}, hD⟩)
                (if z.1.1 = i then 0 else 1) (if z.1.2 = i then 0 else 1) = 0
              then x else y := fun z hz1 hz2 ↦ by
      rcases hz1 with hza | hza <;> rcases hz2 with hzb | hzb <;>
        simp [hza, hzb, hij.ne.symm, h00, h01, h10, h11, properTypePattern_def]
    rw [hval p hp1 hp2, hval q hq1 hq2]; convert congrArg (fun b ↦ if b = 0 then x else y) hpat

private def configDomainFinset {k n : ℕ} (C : Config k n) : Finset (Fin n × Fin n) :=
  C.edges.biUnion fun D ↦ D ×ˢ D

private lemma mem_configDomainFinset_iff {k n : ℕ} (C : Config k n) {p : Fin n × Fin n} :
    p ∈ configDomainFinset C ↔ ∃ D ∈ C.edges, p.1 ∈ D ∧ p.2 ∈ D := by simp [configDomainFinset]

private lemma mem_configDomainFinset_iff_diagramDomain {k n : ℕ} (C : Config k n)
    {p : Fin n × Fin n} :
    p ∈ configDomainFinset C ↔
      ∃ (h₁ : p.1 ∈ C.support) (h₂ : p.2 ∈ C.support),
        (⟨⟨p.1, h₁⟩, ⟨p.2, h₂⟩⟩ : ↥C.support × ↥C.support) ∈ DiagramDomain C.diagram := by
  rw [mem_configDomainFinset_iff]; constructor
  · rintro ⟨D, hD, hp1, hp2⟩
    refine ⟨Config.mem_support_iff.mpr ⟨D, hD, hp1⟩, Config.mem_support_iff.mpr ⟨D, hD, hp2⟩, ?_⟩
    rw [mem_diagramDomain_iff]; by_cases heq : p.1 = p.2
    · exact Or.inl (Subtype.ext heq)
    · right; rw [Config.diagram_adj_iff]
      have hsub : ({p.1, p.2} : Finset (Fin n)) ⊆ D := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hDeq := Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair heq, C.edge_card_two D hD])
      simpa [hDeq] using hD
  · rintro ⟨h1, h2, hdom⟩; rw [mem_diagramDomain_iff] at hdom
    rcases hdom with heq | hadj
    · obtain ⟨D, hD, hp1⟩ := Config.mem_support_iff.mp h1
      have hpeq : p.1 = p.2 := congrArg Subtype.val heq
      exact ⟨D, hD, hp1, hpeq ▸ hp1⟩
    · rw [Config.diagram_adj_iff] at hadj
      exact ⟨{p.1, p.2}, hadj, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

private def configDomainEquivDiagramDomain {k n : ℕ} (C : Config k n) :
    configDomainFinset C ≃ DiagramDomain C.diagram where
  toFun p :=
    have h := (mem_configDomainFinset_iff_diagramDomain C).mp p.2
    ⟨⟨⟨p.1.1, h.1⟩, ⟨p.1.2, h.2.1⟩⟩, h.2.2⟩
  invFun q := ⟨(q.1.1.1, q.1.2.1),
    (mem_configDomainFinset_iff_diagramDomain C).mpr ⟨q.1.1.2, q.1.2.2, q.2⟩⟩
  left_inv _ := Subtype.ext (Prod.ext rfl rfl)
  right_inv _ := Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))

private lemma card_configDomainFinset {k n : ℕ} (C : Config k n) :
    (configDomainFinset C).card = 2 * k + C.gamma := by
  rw [← Fintype.card_coe, Fintype.card_congr (configDomainEquivDiagramDomain C),
    card_diagramDomain, C.diagram_k_eq, C.gamma_eq_diagram_v]

private lemma two_mul_k_add_gamma_le_sq {k n : ℕ} (C : Config k n) :
    2 * k + C.gamma ≤ n ^ 2 := by
  rw [← card_configDomainFinset C]
  calc (configDomainFinset C).card ≤ Fintype.card (Fin n × Fin n) := Finset.card_le_univ _
    _ = n ^ 2 := by rw [Fintype.card_prod, Fintype.card_fin, sq]

/-- Upper bound on the number of labelled groupoids of order `n` realizing a $k$-configuration `C`:
`#{op | C.Realizes op} ≤ n ^ C.alpha * n ^ (n ^ 2 - 2 * k - C.gamma)`. -/
theorem card_realizes_le {k n : ℕ} (C : Config k n)
    [DecidablePred (fun op : Fin n → Fin n → Fin n ↦ C.Realizes op)] :
    #{op : Fin n → Fin n → Fin n | C.Realizes op} ≤
      n ^ C.alpha * n ^ (n ^ 2 - 2 * k - C.gamma) := by
  classical
  let Q := Quotient (Relation.EqvGen.setoid (paramRel C.diagram))
  let dom := configDomainFinset C
  let Φ : {op : Fin n → Fin n → Fin n // C.Realizes op} →
      (Q → Fin n) × ({p : Fin n × Fin n // p ∉ dom} → Fin n) := fun op ↦
    (Quotient.lift (fun p ↦ op.1 p.1.1.1 p.1.2.1)
      (fun _ _ h ↦ realizes_eq_on_paramRel_eqvGen op.2 h), fun p ↦ op.1 p.1.1 p.1.2)
  have hinj : Function.Injective Φ := fun op₁ op₂ h ↦ by
    apply Subtype.ext; funext a; funext b
    by_cases hab : (a, b) ∈ dom
    · exact congrFun (congrArg Prod.fst h)
        (Quotient.mk _ (configDomainEquivDiagramDomain C ⟨(a, b), hab⟩))
    · exact congrFun (congrArg Prod.snd h) ⟨(a, b), hab⟩
  have hQ : Fintype.card Q = C.alpha := by
    rw [← Nat.card_eq_fintype_card, Config.alpha_def, paramAlpha_def]
  have hout : Fintype.card {p : Fin n × Fin n // p ∉ dom} = n ^ 2 - 2 * k - C.gamma := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, ← sq,
      Fintype.card_coe, card_configDomainFinset C, Nat.sub_sub]
  rw [← Fintype.card_subtype]
  calc Fintype.card {op : Fin n → Fin n → Fin n // C.Realizes op}
      ≤ Fintype.card ((Q → Fin n) × ({p : Fin n × Fin n // p ∉ dom} → Fin n)) :=
        Fintype.card_le_of_injective Φ hinj
    _ = n ^ C.alpha * n ^ (n ^ 2 - 2 * k - C.gamma) := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, hQ, hout]

private def TwoByTwoMatch {n : ℕ} (t : Fin 7) (M : Fin 2 → Fin 2 → Fin n) : Prop :=
  ∃ x y : Fin n, x ≠ y ∧ ∀ a b : Fin 2, M a b = if properTypePattern t a b = 0 then x else y

private lemma natCard_twoByTwoMatch {n : ℕ} (t : Fin 7) :
    Nat.card {M : Fin 2 → Fin 2 → Fin n // TwoByTwoMatch t M} = n * (n - 1) := by
  classical
  obtain ⟨a0, b0, hab0⟩ := (exists_pat_eq_zero_and_one t).1
  obtain ⟨a1, b1, hab1⟩ := (exists_pat_eq_zero_and_one t).2
  let e : {M : Fin 2 → Fin 2 → Fin n // TwoByTwoMatch t M} ≃
      {p : Fin n × Fin n // p.1 ≠ p.2} :=
    { toFun := fun M ↦ ⟨(M.1 a0 b0, M.1 a1 b1), by
        obtain ⟨x, y, hxy, hM⟩ := M.2
        simp only [hM a0 b0, hM a1 b1, hab0, hab1, ↓reduceIte]; exact hxy⟩
      invFun := fun p ↦ ⟨fun a b ↦ if properTypePattern t a b = 0 then p.1.1 else p.1.2,
        ⟨p.1.1, p.1.2, p.2, fun _ _ ↦ rfl⟩⟩
      left_inv := fun ⟨M, x, y, _, hM⟩ ↦ Subtype.ext (funext fun a ↦ funext fun b ↦ by
        simp only [hM a0 b0, hM a1 b1, hab0, hab1, ↓reduceIte, one_ne_zero, hM a b])
      right_inv := fun p ↦ Subtype.ext (Prod.ext
        (by simp only [hab0, ↓reduceIte]) (by simp only [hab1, one_ne_zero, ↓reduceIte])) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  have hdiag : Fintype.card {p : Fin n × Fin n // p.1 = p.2} = n := by
    let ed : {p : Fin n × Fin n // p.1 = p.2} ≃ Fin n :=
      ⟨fun p ↦ p.1.1, fun x ↦ ⟨(x, x), rfl⟩,
       fun p ↦ Subtype.ext (Prod.ext rfl p.2), fun _ ↦ rfl⟩
    rw [Fintype.card_congr ed, Fintype.card_fin]
  rw [Fintype.card_prod, Fintype.card_fin, hdiag]
  cases n with | zero => simp | succ m => simp [mul_comm, Nat.succ_mul]

/-- Exact count of labelled groupoids of order `n` realizing a disjoint $k$-configuration `C`:
`#{op | C.Realizes op} = (n * (n - 1)) ^ k * n ^ (n ^ 2 - 4 * k)`. -/
theorem card_realizes_disjoint {k n : ℕ} {C : Config k n} (hdisj : C.IsDisjoint)
    [DecidablePred (fun op : Fin n → Fin n → Fin n ↦ C.Realizes op)] :
    #{op : Fin n → Fin n → Fin n | C.Realizes op} =
      (n * (n - 1)) ^ k * n ^ (n ^ 2 - 4 * k) := by
  classical
  let dom := configDomainFinset C
  have hdomCard : dom.card = 4 * k := by
    have hdisjPair : (C.edges : Set (Finset (Fin n))).PairwiseDisjoint (fun D ↦ D ×ˢ D) :=
      fun D₁ h1 D₂ h2 hne ↦ by
        rw [Function.onFun, Finset.disjoint_left]; intro ⟨a, _⟩ ha hb
        exact Finset.disjoint_left.mp (hdisj D₁ h1 D₂ h2 hne) (Finset.mem_product.mp ha).1
          (Finset.mem_product.mp hb).1
    rw [show dom = C.edges.biUnion (fun D ↦ D ×ˢ D) from rfl, Finset.card_biUnion hdisjPair]
    calc ∑ D ∈ C.edges, (D ×ˢ D).card
        = ∑ _D ∈ C.edges, 4 := Finset.sum_congr rfl fun D hD ↦ by
            rw [Finset.card_product, C.edge_card_two D hD]
      _ = 4 * k := by rw [Finset.sum_const, C.card_edges, smul_eq_mul, mul_comm]
  have hmemEdge : ∀ p : Fin n × Fin n, p ∈ dom →
      ∃! D : C.edges, p.1 ∈ D.1 ∧ p.2 ∈ D.1 := fun p hp ↦ by
    obtain ⟨D, hD, hp1, hp2⟩ := (mem_configDomainFinset_iff C).mp hp
    refine ⟨⟨D, hD⟩, ⟨hp1, hp2⟩, fun D' hD' ↦ Subtype.ext ?_⟩
    by_contra hne; exact Finset.disjoint_left.mp (hdisj D'.1 D'.2 D hD hne) hD'.1 hp1
  have orderIsoOfFin_pair : ∀ {D : Finset (Fin n)} (hD : D.card = 2),
      ({(D.orderIsoOfFin hD 0).1, (D.orderIsoOfFin hD 1).1} : Finset (Fin n)) = D := by
    intro D hD
    let iso := D.orderIsoOfFin hD; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ h.elim (fun hx ↦ hx ▸ (iso 0).2) (fun hx ↦ hx ▸ (iso 1).2), fun hx ↦ ?_⟩
    obtain ⟨i, hi⟩ := iso.surjective ⟨z, hx⟩
    fin_cases i <;> [exact Or.inl (congrArg Subtype.val hi.symm);
      exact Or.inr (congrArg Subtype.val hi.symm)]
  let edgeIso (D : C.edges) : Fin 2 ≃o ↥D.1 := D.1.orderIsoOfFin (C.edge_card_two D.1 D.2)
  have hRealiff : ∀ op : Fin n → Fin n → Fin n, C.Realizes op ↔ ∀ D : C.edges,
      TwoByTwoMatch (C.label D) (fun a b ↦ op (edgeIso D a).1 (edgeIso D b).1) := fun op ↦ by
    rw [Config.realizes_iff]; constructor
    · intro h ⟨D, hD⟩
      have hprop := h D hD; rw [hasProperType_iff] at hprop
      obtain ⟨i, j, hij, heq, x, y, hxy, h00, h01, h10, h11⟩ := hprop
      have h01lt : (edgeIso ⟨D, hD⟩ 0).1 < (edgeIso ⟨D, hD⟩ 1).1 :=
        (edgeIso ⟨D, hD⟩).strictMono (by decide : (0 : Fin 2) < 1)
      obtain ⟨rfl, rfl⟩ := eq_of_pair_eq_of_lt h01lt hij
        ((orderIsoOfFin_pair (C.edge_card_two D hD)).trans heq)
      refine ⟨x, y, hxy (Fin.succ_ne_zero _), fun a b ↦ ?_⟩
      fin_cases a <;> fin_cases b <;> [exact h00; exact h01; exact h10; exact h11]
    · intro h D hD
      obtain ⟨x, y, hxy, hM⟩ := h ⟨D, hD⟩
      have h01lt : (edgeIso ⟨D, hD⟩ 0).1 < (edgeIso ⟨D, hD⟩ 1).1 :=
        (edgeIso ⟨D, hD⟩).strictMono (by decide : (0 : Fin 2) < 1)
      rw [hasProperType_iff]
      refine ⟨(edgeIso ⟨D, hD⟩ 0).1, (edgeIso ⟨D, hD⟩ 1).1, h01lt,
        (orderIsoOfFin_pair (C.edge_card_two D hD)).symm, x, y, fun _ ↦ hxy,
        hM 0 0, hM 0 1, hM 1 0, hM 1 1⟩
  let eOp : (Fin n → Fin n → Fin n) ≃
      (∀ D : C.edges, Fin 2 → Fin 2 → Fin n) × ({p : Fin n × Fin n // p ∉ dom} → Fin n) :=
    { toFun := fun op ↦ (fun D a b ↦ op (edgeIso D a).1 (edgeIso D b).1, fun p ↦ op p.1.1 p.1.2)
      invFun := fun q a b ↦
        if h : (a, b) ∈ dom then
          let D := (hmemEdge (a, b) h).choose; let hD := (hmemEdge (a, b) h).choose_spec.1
          q.1 D ((edgeIso D).symm ⟨a, hD.1⟩) ((edgeIso D).symm ⟨b, hD.2⟩)
        else q.2 ⟨(a, b), h⟩
      left_inv := fun op ↦ funext fun a ↦ funext fun b ↦ by
        dsimp only; split_ifs with h <;> simp [OrderIso.apply_symm_apply]
      right_inv := fun ⟨f, g⟩ ↦ Prod.ext (funext fun D ↦ funext fun a ↦ funext fun b ↦ by
        have hab : ((edgeIso D a).1, (edgeIso D b).1) ∈ dom :=
          (mem_configDomainFinset_iff C).mpr ⟨D.1, D.2, (edgeIso D a).2, (edgeIso D b).2⟩
        dsimp only; simp only [hab, ↓reduceDIte]
        have hfg : ∀ (D' : C.edges) (h' : (edgeIso D a).1 ∈ D'.1 ∧ (edgeIso D b).1 ∈ D'.1),
            D' = D →
              f D' ((edgeIso D').symm ⟨_, h'.1⟩) ((edgeIso D').symm ⟨_, h'.2⟩) = f D a b := by
          rintro D' h' rfl; simp only [Subtype.eta, OrderIso.symm_apply_apply]
        exact hfg _ (hmemEdge _ hab).choose_spec.1
          ((hmemEdge _ hab).choose_spec.2 D ⟨(edgeIso D a).2, (edgeIso D b).2⟩).symm)
        (funext fun p ↦ by dsimp only; exact dite_eq_right p.2) }
  let eSub : {op : Fin n → Fin n → Fin n // C.Realizes op} ≃
      (∀ D : C.edges, {M : Fin 2 → Fin 2 → Fin n // TwoByTwoMatch (C.label D) M}) ×
        ({p : Fin n × Fin n // p ∉ dom} → Fin n) :=
    { toFun := fun op ↦ (fun D ↦ ⟨(eOp op.1).1 D, (hRealiff op.1).mp op.2 D⟩, (eOp op.1).2)
      invFun := fun q ↦ ⟨eOp.symm (fun D ↦ (q.1 D).1, q.2), (hRealiff _).mpr fun D ↦ by
        have hD : (eOp (eOp.symm (fun D ↦ (q.1 D).1, q.2))).1 D = (q.1 D).1 :=
          congrFun (congrArg Prod.fst (eOp.apply_symm_apply (fun D ↦ (q.1 D).1, q.2))) D
        change TwoByTwoMatch (C.label D) ((eOp (eOp.symm (fun D ↦ (q.1 D).1, q.2))).1 D)
        rw [hD]; exact (q.1 D).2⟩
      left_inv := fun op ↦ Subtype.ext (eOp.symm_apply_apply op.1)
      right_inv := fun ⟨f, g⟩ ↦ by
        dsimp only
        have h := eOp.apply_symm_apply (fun D ↦ (f D).1, g)
        exact Prod.ext (funext fun D ↦ Subtype.ext (congrFun (congrArg Prod.fst h) D))
          (congrArg Prod.snd h : (eOp (eOp.symm (fun D ↦ (f D).1, g))).2 = g) }
  have hout : Fintype.card {p : Fin n × Fin n // p ∉ dom} = n ^ 2 - 4 * k := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, ← sq,
      Fintype.card_coe, hdomCard]
  rw [← Fintype.card_subtype, Fintype.card_congr eSub, Fintype.card_prod, Fintype.card_pi]
  simp_rw [← Nat.card_eq_fintype_card (α := {M // TwoByTwoMatch _ M}), natCard_twoByTwoMatch,
    Finset.prod_const, Finset.card_univ, Fintype.card_coe, C.card_edges, Fintype.card_fun,
    Fintype.card_fin, hout]

/-- The $k$-th inclusion-exclusion sum over all $k$-element collections of 2-element subsets of
`Fin n` requiring each 2-element subset to have a proper type $T_1, \dots, T_7$. -/
noncomputable def intersectionSum (k n : ℕ) : ℝ :=
  ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard 2).powersetCard k,
    (uniformGroupoidMeasure n).real {op | ∀ D ∈ S, ∃ t : Fin 7, HasProperType op D t}

/-- Unfolding identity for `intersectionSum`. -/
theorem intersectionSum_def (k n : ℕ) :
    intersectionSum k n =
      ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard 2).powersetCard k,
        (uniformGroupoidMeasure n).real {op | ∀ D ∈ S, ∃ t : Fin 7, HasProperType op D t} := rfl

/-- Contribution of non-disjoint $k$-configurations to `intersectionSum`. -/
noncomputable def nonDisjointSum (k n : ℕ) : ℝ :=
  ∑ C : {C : Config k n // ¬ C.IsDisjoint}, (uniformGroupoidMeasure n).real {op | C.1.Realizes op}

/-- Unfolding identity for `nonDisjointSum`. -/
theorem nonDisjointSum_def (k n : ℕ) :
    nonDisjointSum k n =
      ∑ C : {C : Config k n // ¬ C.IsDisjoint},
        (uniformGroupoidMeasure n).real {op | C.1.Realizes op} := rfl

/-- Contribution of disjoint $k$-configurations to `intersectionSum`. -/
noncomputable def disjointSum (k n : ℕ) : ℝ :=
  ∑ C : {C : Config k n // C.IsDisjoint}, (uniformGroupoidMeasure n).real {op | C.1.Realizes op}

/-- Unfolding identity for `disjointSum`. -/
theorem disjointSum_def (k n : ℕ) :
    disjointSum k n =
      ∑ C : {C : Config k n // C.IsDisjoint},
        (uniformGroupoidMeasure n).real {op | C.1.Realizes op} := rfl

/-- Decomposition of `intersectionSum k n` as the sum over all realizable $k$-configurations on
`Fin n`. -/
theorem intersectionSum_eq_sum_config (k n : ℕ) :
    intersectionSum k n =
      ∑ C : Config k n, (uniformGroupoidMeasure n).real {op | C.Realizes op} := by
  classical
  let Sk := ((Finset.univ : Finset (Fin n)).powersetCard 2).powersetCard k
  let RealLbl (S : Finset (Finset (Fin n))) :=
    {lbl : S → Fin 7 // ∃ op : Fin n → Fin n → Fin n,
      ∀ D (hD : D ∈ S), HasProperType op D (lbl ⟨D, hD⟩)}
  have hfiber : ∀ S ∈ Sk,
      (uniformGroupoidMeasure n).real {op | ∀ D ∈ S, ∃ t : Fin 7, HasProperType op D t} =
        ∑ lbl : RealLbl S, (uniformGroupoidMeasure n).real
          {op | ∀ D (hD : D ∈ S), HasProperType op D (lbl.1 ⟨D, hD⟩)} := fun S _ ↦ by
    let F (lbl : RealLbl S) : Finset (Fin n → Fin n → Fin n) :=
      Finset.univ.filter fun op ↦ ∀ D (hD : D ∈ S), HasProperType op D (lbl.1 ⟨D, hD⟩)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (RealLbl S))) F :=
      fun lbl₁ _ lbl₂ _ hne ↦ by
        rw [Function.onFun, Finset.disjoint_left]; intro op hop₁ hop₂
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hop₁ hop₂
        apply hne; apply Subtype.ext; funext ⟨D, hD⟩
        exact Fin.succ_inj.mp (hasTwoSetType_unique (hop₁ D hD) (hop₂ D hD))
    have hbi : (Finset.univ : Finset (RealLbl S)).biUnion F =
        Finset.univ.filter fun op ↦ ∀ D ∈ S, ∃ t : Fin 7, HasProperType op D t := by
      ext op; simp only [F, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨lbl, hop⟩ D hD ↦ ⟨lbl.1 ⟨D, hD⟩, hop D hD⟩,
        fun hop ↦ ⟨⟨fun ⟨D, hD⟩ ↦ (hop D hD).choose, op, fun D hD ↦ (hop D hD).choose_spec⟩,
          fun D hD ↦ (hop D hD).choose_spec⟩⟩
    rw [uniformGroupoidMeasure_real_apply]; simp_rw [uniformGroupoidMeasure_real_apply]
    have hcard : (Finset.univ.filter (· ∈ {op : Fin n → Fin n → Fin n |
          ∀ D ∈ S, ∃ t : Fin 7, HasProperType op D t})).card =
        ∑ lbl : RealLbl S, (F lbl).card := by
      change (Finset.univ.filter fun op : Fin n → Fin n → Fin n ↦
        ∀ D ∈ S, ∃ t : Fin 7, HasProperType op D t).card = _
      rw [← hbi, Finset.card_biUnion hdisj]
    rw [hcard, Nat.cast_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  let e : Config k n ≃ Σ S : ↥Sk, RealLbl S.1 :=
    { toFun := fun C ↦ ⟨⟨C.edges, Finset.mem_powersetCard.mpr
        ⟨fun D hD ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, C.edge_card_two D hD⟩,
         C.card_edges⟩⟩, ⟨C.label, C.realizable⟩⟩
      invFun := fun p ↦ ⟨p.1.1, (Finset.mem_powersetCard.mp p.1.2).2,
        fun D hD ↦ (Finset.mem_powersetCard.mp ((Finset.mem_powersetCard.mp p.1.2).1 hD)).2,
        p.2.1, p.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [intersectionSum_def, Finset.sum_congr rfl hfiber, ← Finset.sum_coe_sort Sk,
    ← Fintype.sum_sigma']
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

/-- Splitting of `intersectionSum k n` into non-disjoint and disjoint configuration sums. -/
theorem intersectionSum_eq_nonDisjoint_add_disjoint (k n : ℕ) :
    intersectionSum k n = nonDisjointSum k n + disjointSum k n := by
  classical
  rw [intersectionSum_eq_sum_config, nonDisjointSum_def, disjointSum_def]
  let e : Config k n ≃ {C : Config k n // ¬ C.IsDisjoint} ⊕ {C : Config k n // C.IsDisjoint} :=
    ⟨fun C ↦ if h : C.IsDisjoint then Sum.inr ⟨C, h⟩ else Sum.inl ⟨C, h⟩,
     Sum.elim Subtype.val Subtype.val,
     fun C ↦ by by_cases h : C.IsDisjoint <;> simp [h],
     fun s ↦ by rcases s with ⟨C, h⟩ | ⟨C, h⟩ <;> simp [h]⟩
  rw [Fintype.sum_equiv e _ (Sum.elim (fun C : {C : Config k n // ¬ C.IsDisjoint} ↦
      (uniformGroupoidMeasure n).real {op | C.1.Realizes op})
      (fun C : {C : Config k n // C.IsDisjoint} ↦
      (uniformGroupoidMeasure n).real {op | C.1.Realizes op}))
    (fun C ↦ by by_cases h : C.IsDisjoint <;> simp [e, h]), Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]

/-- Vanishing of the non-disjoint contribution:
$\lim_{n \to \infty} \mathrm{nonDisjointSum}(k, n) = 0$ for all `k : ℕ`. -/
theorem tendsto_nonDisjointSum_zero (k : ℕ) :
    Tendsto (fun n : ℕ ↦ nonDisjointSum k n) atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hzero : ∀ n : ℕ, nonDisjointSum 0 n = 0 := fun n ↦ by
      have : IsEmpty {C : Config 0 n // ¬ C.IsDisjoint} := ⟨fun C ↦ C.2 fun D hD ↦ by
        simp [Finset.card_eq_zero.mp C.1.card_edges] at hD⟩
      simp [nonDisjointSum_def]
    simp_rw [hzero]; exact tendsto_const_nhds
  · have hconst : Tendsto (fun n : ℕ ↦
        ((7 ^ k * 2 ^ (2 * k ^ 2 - k) : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by
        rw [nonDisjointSum_def]; exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_) hconst
    classical
    rw [nonDisjointSum_def]
    have hn0 : (0 : ℝ) < n := by positivity
    have hterm : ∀ C : {C : Config k n // ¬ C.IsDisjoint},
        (uniformGroupoidMeasure n).real {op | C.1.Realizes op} ≤
          (n : ℝ) ^ (2 * k - 1) / ((n : ℝ) ^ (2 * k) * (n : ℝ) ^ C.1.gamma) := fun C ↦ by
      rw [uniformGroupoidMeasure_real_apply]
      have hfilt : (Finset.univ.filter (· ∈ {op : Fin n → Fin n → Fin n |
            C.1.Realizes op})).card ≤ n ^ C.1.alpha * n ^ (n ^ 2 - 2 * k - C.1.gamma) :=
        card_realizes_le C.1
      have hpow : ((n ^ (n ^ 2) : ℕ) : ℝ) =
          (n : ℝ) ^ (2 * k + C.1.gamma) * (n : ℝ) ^ (n ^ 2 - 2 * k - C.1.gamma) := by
        rw [Nat.cast_pow, ← pow_add, Nat.sub_sub, Nat.add_sub_of_le (two_mul_k_add_gamma_le_sq C.1)]
      have halpha : C.1.alpha ≤ 2 * k - 1 := by
        have := C.1.alpha_le_k_add_c; have := Config.diagram_c_lt_k_of_not_isDisjoint C.2; omega
      have hposRem : (0 : ℝ) < (n : ℝ) ^ (n ^ 2 - 2 * k - C.1.gamma) := by positivity
      refine (div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hfilt)
        (by positivity)).trans ?_
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hpow,
        mul_div_mul_right _ _ hposRem.ne', pow_add]
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hn) halpha)
        (by positivity)
    have hpart := Finset.sum_fiberwise_eq_sum_filter
      (Finset.univ : Finset {C : Config k n // ¬ C.IsDisjoint})
      (Finset.univ : Finset (Quotient (nonDisjointConfigSetoid k n)))
      (Quotient.mk (nonDisjointConfigSetoid k n))
      (fun C ↦ (n : ℝ) ^ (2 * k - 1) / ((n : ℝ) ^ (2 * k) * (n : ℝ) ^ C.1.gamma))
    simp only [Finset.mem_univ, Finset.filter_true] at hpart
    have hfib : ∑ C : {C : Config k n // ¬ C.IsDisjoint},
          (n : ℝ) ^ (2 * k - 1) / ((n : ℝ) ^ (2 * k) * (n : ℝ) ^ C.1.gamma) ≤
        ∑ _q : Quotient (nonDisjointConfigSetoid k n), (1 : ℝ) / (n : ℝ) := by
      rw [← hpart]; refine Finset.sum_le_sum fun q _ ↦ ?_
      obtain ⟨C₀, rfl⟩ := Quotient.exists_rep q
      let q' := Quotient.mk (configSetoid k n) C₀.1
      let eFib : {C : {C : Config k n // ¬ C.IsDisjoint} //
          C ∈ Finset.univ.filter (fun C ↦ Quotient.mk (nonDisjointConfigSetoid k n) C =
            Quotient.mk (nonDisjointConfigSetoid k n) C₀)} ≃
          {C : Config k n // Quotient.mk (configSetoid k n) C = q'} :=
        { toFun := fun ⟨⟨C, _⟩, hq⟩ ↦ ⟨C, Quotient.sound (s := configSetoid k n)
            (Quotient.exact (s := nonDisjointConfigSetoid k n) (Finset.mem_filter.mp hq).2)⟩
          invFun := fun ⟨C, hq⟩ ↦ ⟨⟨C, fun hd ↦ C₀.2 ((Config.isDisjoint_iff_of_equiv
              (Quotient.exact (s := configSetoid k n) hq)).mp hd)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Quotient.sound (s := nonDisjointConfigSetoid k n)
                (Quotient.exact (s := configSetoid k n) hq)⟩⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
      have hcardFib : (Finset.univ.filter (fun C : {C : Config k n // ¬ C.IsDisjoint} ↦
            Quotient.mk (nonDisjointConfigSetoid k n) C =
              Quotient.mk (nonDisjointConfigSetoid k n) C₀)).card = n.choose C₀.1.gamma := by
        rw [← Fintype.card_coe, Fintype.card_congr eFib, card_configClass_eq_choose q',
          quotientGamma_mk]
      have hsumEq : ∑ C ∈ Finset.univ.filter (fun C : {C : Config k n // ¬ C.IsDisjoint} ↦
            Quotient.mk (nonDisjointConfigSetoid k n) C =
              Quotient.mk (nonDisjointConfigSetoid k n) C₀),
            (n : ℝ) ^ (2 * k - 1) / ((n : ℝ) ^ (2 * k) * (n : ℝ) ^ C.1.gamma) =
          (n.choose C₀.1.gamma : ℝ) *
            ((n : ℝ) ^ (2 * k - 1) / ((n : ℝ) ^ (2 * k) * (n : ℝ) ^ C₀.1.gamma)) := by
        rw [← hcardFib, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun C hC ↦ by
          rw [Config.gamma_eq_of_equiv (Quotient.exact (s := nonDisjointConfigSetoid k n)
            (Finset.mem_filter.mp hC).2)]
      rw [hsumEq]
      have hch : (n.choose C₀.1.gamma : ℝ) ≤ (n : ℝ) ^ C₀.1.gamma := by
        exact_mod_cast Nat.choose_le_pow n C₀.1.gamma
      refine (mul_le_mul_of_nonneg_right hch (by positivity)).trans_eq ?_
      rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ]
      have hcancel : (n : ℝ) ^ (2 * k - 1) / ((n : ℝ) ^ (2 * k - 1) * n * (n : ℝ) ^ C₀.1.gamma) =
          1 / (n : ℝ) / (n : ℝ) ^ C₀.1.gamma := by field_simp [hn0.ne']
      calc (n : ℝ) ^ C₀.1.gamma * ((n : ℝ) ^ (2 * k - 1) /
            ((n : ℝ) ^ (2 * k - 1) * (n : ℝ) * (n : ℝ) ^ C₀.1.gamma))
          = (n : ℝ) ^ C₀.1.gamma * (1 / (n : ℝ) / (n : ℝ) ^ C₀.1.gamma) := by rw [hcancel]
        _ = 1 / (n : ℝ) := by field_simp [hn0.ne']
    have hqBound : Fintype.card (Quotient (nonDisjointConfigSetoid k n)) ≤
        7 ^ k * 2 ^ (2 * k ^ 2 - k) := by
      have hsplit := Fintype.card_congr (quotientConfigEquivSum k n)
      rw [Fintype.card_sum] at hsplit
      exact (Nat.le_add_right _ _).trans (hsplit.symm.trans_le (card_configQuotient_le k n))
    refine (Finset.sum_le_sum fun C _ ↦ hterm C).trans (hfib.trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
    exact div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hqBound) (by positivity)

private lemma tendsto_choose_div_pow (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.choose m : ℝ) / (n : ℝ) ^ m) atTop (𝓝 (1 / (m ! : ℝ))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp
  · have h1 : Tendsto (fun n : ℕ ↦ 1 - ((m : ℝ) - 1) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h1
    have hbase : Tendsto (fun n : ℕ ↦ ((1 - ((m : ℝ) - 1) / (n : ℝ)) ^ m) / (m ! : ℝ))
        atTop (𝓝 (1 / (m ! : ℝ))) := by simpa using ((h1.pow m).div_const (m ! : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbase tendsto_const_nhds
      (eventually_atTop.mpr ⟨m + 1, fun n hn ↦ ?_⟩)
      (eventually_atTop.mpr ⟨m + 1, fun n hn ↦ ?_⟩)
    · have hnpos : 0 < n := by omega
      have hn0 : (0 : ℝ) < n := by positivity
      have hpow : (((n + 1 - m : ℕ) ^ m : ℕ) : ℝ) / (m ! : ℝ) ≤ (n.choose m : ℝ) := by
        simpa using (Nat.pow_le_choose (α := ℝ) m n)
      rw [div_le_iff₀ (by positivity)] at hpow
      have hcast : ((n + 1 - m : ℕ) : ℝ) = (n : ℝ) * (1 - ((m : ℝ) - 1) / (n : ℝ)) := by
        rw [Nat.cast_sub (by omega : m ≤ n + 1), Nat.cast_add, Nat.cast_one]
        field_simp [hn0.ne']; ring
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc ((1 - ((m : ℝ) - 1) / (n : ℝ)) ^ m) * (n : ℝ) ^ m
          = (((n : ℝ) * (1 - ((m : ℝ) - 1) / (n : ℝ))) ^ m) := by rw [mul_pow]; ring
        _ = ((n + 1 - m : ℕ) : ℝ) ^ m := by rw [← hcast]
        _ ≤ (n.choose m : ℝ) * (m ! : ℝ) := by simpa using hpow
    · have hnpos : 0 < n := by omega
      have hup : (n.choose m : ℝ) ≤ (n : ℝ) ^ m / (m ! : ℝ) := by
        simpa using (Nat.choose_le_pow_div (α := ℝ) m n)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [le_div_iff₀ (by positivity)] at hup; linarith

private lemma factorial_two_mul_eq (k : ℕ) : (2 * k)! = (2 ^ k * k !) * (2 * k - 1)‼ := by
  cases k with
  | zero => simp
  | succ k =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_eq_mul_doubleFactorial,
      ← show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.doubleFactorial_two_mul,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

/-- Convergence of the disjoint contribution:
$\lim_{n \to \infty} \mathrm{disjointSum}(k, n) = \frac{(7 / 2)^k}{k!}$ for all `k : ℕ`. -/
theorem tendsto_disjointSum_eq (k : ℕ) :
    Tendsto (fun n : ℕ ↦ disjointSum k n) atTop (𝓝 ((7 / 2 : ℝ) ^ k / (k ! : ℝ))) := by
  classical
  have hterm : Tendsto (fun n : ℕ ↦
      ((7 ^ k * (2 * k - 1)‼ : ℕ) : ℝ) * ((n.choose (2 * k) : ℝ) / (n : ℝ) ^ (2 * k)) *
        (1 - 1 / (n : ℝ)) ^ k) atTop (𝓝 ((7 / 2 : ℝ) ^ k / (k ! : ℝ))) := by
    have hsub : Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) ^ k) atTop (𝓝 ((1 - 0 : ℝ) ^ k)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).pow k
    rw [sub_zero, one_pow] at hsub
    have hprod := (tendsto_const_nhds (x := ((7 ^ k * (2 * k - 1)‼ : ℕ) : ℝ)).mul
      (tendsto_choose_div_pow (2 * k))).mul hsub
    have hlim : ((7 ^ k * (2 * k - 1)‼ : ℕ) : ℝ) * (1 / ((2 * k)! : ℝ)) * 1 =
        (7 / 2 : ℝ) ^ k / (k ! : ℝ) := by
      rw [mul_one, factorial_two_mul_eq k, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, div_pow]
      have hdf : ((2 * k - 1)‼ : ℝ) ≠ 0 := by positivity
      have hkfac : (k ! : ℝ) ≠ 0 := by positivity
      field_simp [hdf, hkfac]
    rwa [hlim] at hprod
  refine hterm.congr' (eventually_atTop.mpr ⟨max 1 (2 * k), fun n hn ↦ ?_⟩)
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnk : 2 * k ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : (0 : ℝ) < n := by positivity
  dsimp only
  have hpart := Finset.sum_fiberwise_eq_sum_filter
    (Finset.univ : Finset {C : Config k n // C.IsDisjoint})
    (Finset.univ : Finset (Quotient (disjointConfigSetoid k n)))
    (Quotient.mk (disjointConfigSetoid k n))
    (fun C ↦ (uniformGroupoidMeasure n).real {op | C.1.Realizes op})
  simp only [Finset.mem_univ, Finset.filter_true] at hpart
  rw [disjointSum_def, ← hpart]
  have htermC : ∀ C : {C : Config k n // C.IsDisjoint},
      (uniformGroupoidMeasure n).real {op | C.1.Realizes op} =
        ((n : ℝ) * ((n : ℝ) - 1)) ^ k / (n : ℝ) ^ (4 * k) := fun C ↦ by
    rw [uniformGroupoidMeasure_real_apply]
    have hfilt : (Finset.univ.filter (· ∈ {op : Fin n → Fin n → Fin n | C.1.Realizes op})).card =
        #{op : Fin n → Fin n → Fin n | C.1.Realizes op} := rfl
    have h4k : 4 * k ≤ n ^ 2 := by
      rcases Nat.eq_zero_or_pos k with rfl | _
      · simp
      · nlinarith
    have hpow : ((n ^ (n ^ 2) : ℕ) : ℝ) = (n : ℝ) ^ (4 * k) * (n : ℝ) ^ (n ^ 2 - 4 * k) := by
      rw [Nat.cast_pow, ← pow_add, Nat.add_sub_of_le h4k]
    rw [hfilt, card_realizes_disjoint C.2, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul,
      Nat.cast_sub hn1, Nat.cast_one, Nat.cast_pow, hpow]
    exact mul_div_mul_right _ _ (by positivity)
  have hfib : ∀ q : Quotient (disjointConfigSetoid k n),
      (∑ C ∈ Finset.univ.filter (fun C : {C : Config k n // C.IsDisjoint} ↦
            Quotient.mk (disjointConfigSetoid k n) C = q),
          (uniformGroupoidMeasure n).real {op | C.1.Realizes op}) =
        (n.choose (2 * k) : ℝ) * (((n : ℝ) * ((n : ℝ) - 1)) ^ k / (n : ℝ) ^ (4 * k)) := fun q ↦ by
    have hsub : {C : {C : Config k n // C.IsDisjoint} //
          C ∈ Finset.univ.filter (fun C ↦ Quotient.mk (disjointConfigSetoid k n) C = q)} ≃
        {C : {C : Config k n // C.IsDisjoint} //
          Quotient.mk (disjointConfigSetoid k n) C = q} :=
      ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
       fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
       fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    have hcard : (Finset.univ.filter (fun C : {C : Config k n // C.IsDisjoint} ↦
          Quotient.mk (disjointConfigSetoid k n) C = q)).card = n.choose (2 * k) := by
      rw [← Fintype.card_coe, Fintype.card_congr hsub, card_disjointConfigClass_eq_choose q]
    rw [Finset.sum_congr rfl fun C _ ↦ htermC C, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [Finset.sum_congr rfl fun q _ ↦ hfib q, Finset.sum_const, Finset.card_univ,
    card_disjointConfigQuotient_eq_of_le hnk, nsmul_eq_mul,
    show 4 * k = 2 * k + 2 * k by ring, pow_add]
  have hsq : ((n : ℝ) * ((n : ℝ) - 1)) ^ k = (n : ℝ) ^ (2 * k) * (1 - 1 / (n : ℝ)) ^ k := by
    calc ((n : ℝ) * ((n : ℝ) - 1)) ^ k
        = ((n : ℝ) ^ 2 * (1 - 1 / (n : ℝ))) ^ k := by congr 1; field_simp [hn0.ne']
      _ = (n : ℝ) ^ (2 * k) * (1 - 1 / (n : ℝ)) ^ k := by rw [mul_pow, ← pow_mul, mul_comm 2 k]
  rw [hsq, mul_div_mul_left _ _ (by positivity : (n : ℝ) ^ (2 * k) ≠ 0)]
  ring

/-- Convergence of the $k$-th intersection sum:
$\lim_{n \to \infty} \mathrm{intersectionSum}(k, n) = \frac{(7 / 2)^k}{k!}$ for all `k : ℕ`
(in particular for all $k \ge 1$). -/
theorem tendsto_intersectionSum_eq (k : ℕ) :
    Tendsto (fun n : ℕ ↦ intersectionSum k n) atTop (𝓝 ((7 / 2 : ℝ) ^ k / (k ! : ℝ))) := by
  simp_rw [intersectionSum_eq_nonDisjoint_add_disjoint]
  simpa using (tendsto_nonDisjointSum_zero k).add (tendsto_disjointSum_eq k)

end RealizationAsymptotics

end Papers.arxiv_2407_16766
