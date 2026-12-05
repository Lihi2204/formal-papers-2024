module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Gabriel González, Praful
   Gagrani, "Identifying Self-Amplifying Hypergraph Structures through Mathematical
   Optimization", arXiv:2412.15776 (v2), https://arxiv.org/abs/2412.15776. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15776.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.ENNReal.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Compactness.Compact

/-!
# Optimal Self-Sufficient Subhypergraphs and the Joint Dinkelbach MILP Algorithm

Formalizes Section 4.1 and the iterative mixed-integer Dinkelbach method of Section 4.2 of Blanco,
González, and Gagrani (`arXiv:2412.15776v2`) under standard Lean axioms.

## Main declarations
- Section 4.1 MINLP: `IsBinaryNodeVec`, `selectedNodes`, `selectedArcs`, `selectedSubhypergraph`,
  `IsMINLPStructural`, `IsMINLPFeasible`, `nonlinear_eq5_iff_linear_eq5`,
  `linear_eq4_imp_nonlinear_eq4`, `isSelfSufficient_of_isMINLPStructural`,
  `isSelfAmplifying_of_isMINLPFeasible_gt_one`.
- Section 4.2 Algorithm 2 & repair: `IsAlg3LiteralAuxFeasible`,
  `alg3LiteralAux_rho_eq_zero_of_proper_subset`, `exists_counterexample_alg3_literal_aux`,
  `minlpDomain`, `jointAmpObj`, `jointResidual`, `optMINLPVal`, `IsAlg3Seq`,
  `isCompact_minlpDomain`, `mem_minlpDomain_inFlow_bounds`,
  `jointResidual_eq_zero_iff_eq_optMINLPVal`, `sub_jointAmpObj_le_pow_mul_of_isAlg3Seq`,
  `tendsto_jointAmpObj_of_isAlg3Seq`, `alg3_finite_termination_on_finset`.

## Source correspondence
- `arXiv:2412.15776v2`: Section 4.1 (MINLP formulation and linearizations) and Section 4.2
  (Algorithm 2 and the repaired joint Dinkelbach MILP method via `jointResidual` and
  `selectedArcs`; see `README.md` `Formalization Notes` for the counterexample to the literal
  $y_v$-multiplied auxiliary constraint).
-/

public section

open Filter Set Topology
open scoped ENNReal Finset

namespace Papers.arxiv_2412_15776

section MINLPFormulation
variable {V A : Type*}

/-- Binary node-indicator predicate vanishing outside `H.nodes` and valued in `{0, 1}` on
`H.nodes`. -/
def IsBinaryNodeVec (H : MultiDirectedHypergraph V A) (y : V → ℝ) : Prop :=
  (∀ v ∉ H.nodes, y v = 0) ∧ ∀ v ∈ H.nodes, y v = 0 ∨ y v = 1
theorem isBinaryNodeVec_def (H : MultiDirectedHypergraph V A) (y : V → ℝ) :
    IsBinaryNodeVec H y = ((∀ v ∉ H.nodes, y v = 0) ∧ ∀ v ∈ H.nodes, y v = 0 ∨ y v = 1) := by rfl
@[simp, grind =] theorem isBinaryNodeVec_iff {H : MultiDirectedHypergraph V A} {y : V → ℝ} :
    IsBinaryNodeVec H y ↔ (∀ v ∉ H.nodes, y v = 0) ∧ ∀ v ∈ H.nodes, y v = 0 ∨ y v = 1 := by rfl
theorem IsBinaryNodeVec.nonneg {H : MultiDirectedHypergraph V A} {y : V → ℝ}
    (hy : IsBinaryNodeVec H y) (v : V) : 0 ≤ y v := by
  by_cases hv : v ∈ H.nodes
  · rcases (isBinaryNodeVec_iff.mp hy).2 v hv with h0 | h1 <;> linarith
  · linarith [(isBinaryNodeVec_iff.mp hy).1 v hv]

/-- The finite subset `{v ∈ H.nodes | y v = 1}` of nodes selected by `y`. -/
noncomputable def selectedNodes (H : MultiDirectedHypergraph V A) (y : V → ℝ) : Finset V :=
  @Finset.filter V (fun v ↦ y v = 1) (Classical.decPred _) H.nodes
theorem selectedNodes_def (H : MultiDirectedHypergraph V A) (y : V → ℝ) :
    selectedNodes H y = @Finset.filter V (fun v ↦ y v = 1) (Classical.decPred _) H.nodes := by rfl
@[simp, grind =] theorem mem_selectedNodes_iff {H : MultiDirectedHypergraph V A} {y : V → ℝ}
    {v : V} :
    v ∈ selectedNodes H y ↔ v ∈ H.nodes ∧ y v = 1 := by
  rw [selectedNodes_def]; exact @Finset.mem_filter V (fun v ↦ y v = 1) (Classical.decPred _) _ v
theorem selectedNodes_subset_nodes (H : MultiDirectedHypergraph V A) (y : V → ℝ) :
    selectedNodes H y ⊆ H.nodes := fun _ hv ↦ (mem_selectedNodes_iff.mp hv).1

/-- The finite subset `{a ∈ H.arcs | 0 < x a}` of strictly active hyperarcs under `x`. -/
noncomputable def selectedArcs (H : MultiDirectedHypergraph V A) (x : A → ℝ) : Finset A :=
  @Finset.filter A (fun a ↦ 0 < x a) (Classical.decPred _) H.arcs
theorem selectedArcs_def (H : MultiDirectedHypergraph V A) (x : A → ℝ) :
    selectedArcs H x = @Finset.filter A (fun a ↦ 0 < x a) (Classical.decPred _) H.arcs := by rfl
@[simp, grind =] theorem mem_selectedArcs_iff {H : MultiDirectedHypergraph V A} {x : A → ℝ}
    {a : A} :
    a ∈ selectedArcs H x ↔ a ∈ H.arcs ∧ 0 < x a := by
  rw [selectedArcs_def]; exact @Finset.mem_filter A (fun a ↦ 0 < x a) (Classical.decPred _) _ a
theorem selectedArcs_subset_arcs (H : MultiDirectedHypergraph V A) (x : A → ℝ) :
    selectedArcs H x ⊆ H.arcs := fun _ ha ↦ (mem_selectedArcs_iff.mp ha).1

/-- The arc-induced subhypergraph of `H` spanned by `selectedArcs H x`. -/
noncomputable def selectedSubhypergraph (H : MultiDirectedHypergraph V A) (x : A → ℝ) :
    MultiDirectedHypergraph V A := H.induceArcs (selectedArcs H x)
theorem selectedSubhypergraph_def (H : MultiDirectedHypergraph V A) (x : A → ℝ) :
    selectedSubhypergraph H x = H.induceArcs (selectedArcs H x) := by rfl
theorem selectedSubhypergraph_le (H : MultiDirectedHypergraph V A) (x : A → ℝ) :
    selectedSubhypergraph H x ≤ H := by rw [selectedSubhypergraph_def]; exact H.induceArcs_le _
@[simp, grind =] theorem selectedSubhypergraph_arcs (H : MultiDirectedHypergraph V A) (x : A → ℝ) :
    (selectedSubhypergraph H x).arcs = selectedArcs H x := by
  ext a; rw [selectedSubhypergraph_def, H.mem_induceArcs_arcs_iff, mem_selectedArcs_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
theorem mem_selectedSubhypergraph_arcs_iff {H : MultiDirectedHypergraph V A} {x : A → ℝ} {a : A} :
    a ∈ (selectedSubhypergraph H x).arcs ↔ a ∈ H.arcs ∧ 0 < x a := by
  rw [selectedSubhypergraph_arcs, mem_selectedArcs_iff]

/-- Nonlinear product entity self-sufficiency constraint on `(x, y)`. -/
def IsNonlinearEq4 (H : MultiDirectedHypergraph V A) (x : A → ℝ) (y : V → ℝ) : Prop :=
  ∀ v ∈ H.nodes, y v ≤ (∑ a ∈ H.arcs, if 0 < H.outMult v a then x a else 0) *
    (∑ a ∈ H.arcs, if 0 < H.inMult v a then x a else 0)
theorem isNonlinearEq4_def (H : MultiDirectedHypergraph V A) (x : A → ℝ) (y : V → ℝ) :
    IsNonlinearEq4 H x y = (∀ v ∈ H.nodes,
      y v ≤ (∑ a ∈ H.arcs, if 0 < H.outMult v a then x a else 0) *
        (∑ a ∈ H.arcs, if 0 < H.inMult v a then x a else 0)) := by rfl
@[simp, grind =] theorem isNonlinearEq4_iff {H : MultiDirectedHypergraph V A} {x : A → ℝ}
    {y : V → ℝ} :
    IsNonlinearEq4 H x y ↔ ∀ v ∈ H.nodes,
      y v ≤ (∑ a ∈ H.arcs, if 0 < H.outMult v a then x a else 0) *
        (∑ a ∈ H.arcs, if 0 < H.inMult v a then x a else 0) := by rfl

/-- Linearized entity self-sufficiency constraints on `(x, y)`. -/
def IsLinearEq4 (H : MultiDirectedHypergraph V A) (x : A → ℝ) (y : V → ℝ) : Prop :=
  ∀ v ∈ H.nodes, y v ≤ (∑ a ∈ H.arcs, if 0 < H.outMult v a then x a else 0) ∧
    y v ≤ (∑ a ∈ H.arcs, if 0 < H.inMult v a then x a else 0)
theorem isLinearEq4_def (H : MultiDirectedHypergraph V A) (x : A → ℝ) (y : V → ℝ) :
    IsLinearEq4 H x y = (∀ v ∈ H.nodes,
      y v ≤ (∑ a ∈ H.arcs, if 0 < H.outMult v a then x a else 0) ∧
      y v ≤ (∑ a ∈ H.arcs, if 0 < H.inMult v a then x a else 0)) := by rfl
@[simp, grind =] theorem isLinearEq4_iff {H : MultiDirectedHypergraph V A} {x : A → ℝ} {y : V → ℝ} :
    IsLinearEq4 H x y ↔ ∀ v ∈ H.nodes,
      y v ≤ (∑ a ∈ H.arcs, if 0 < H.outMult v a then x a else 0) ∧
      y v ≤ (∑ a ∈ H.arcs, if 0 < H.inMult v a then x a else 0) := by rfl

/-- Nonlinear product hyperarc self-sufficiency constraint with box bound `Δ`. -/
def IsNonlinearEq5 (H : MultiDirectedHypergraph V A) (Δ : ℝ) (x : A → ℝ) (y : V → ℝ) : Prop :=
  ∀ a ∈ H.arcs, x a ≤ Δ * (∑ v ∈ H.nodes, if 0 < H.inMult v a then y v else 0) *
    (∑ v ∈ H.nodes, if 0 < H.outMult v a then y v else 0)
theorem isNonlinearEq5_def (H : MultiDirectedHypergraph V A) (Δ : ℝ) (x : A → ℝ) (y : V → ℝ) :
    IsNonlinearEq5 H Δ x y = (∀ a ∈ H.arcs,
      x a ≤ Δ * (∑ v ∈ H.nodes, if 0 < H.inMult v a then y v else 0) *
        (∑ v ∈ H.nodes, if 0 < H.outMult v a then y v else 0)) := by rfl
@[simp, grind =] theorem isNonlinearEq5_iff {H : MultiDirectedHypergraph V A} {Δ : ℝ} {x : A → ℝ}
    {y : V → ℝ} : IsNonlinearEq5 H Δ x y ↔ ∀ a ∈ H.arcs,
      x a ≤ Δ * (∑ v ∈ H.nodes, if 0 < H.inMult v a then y v else 0) *
        (∑ v ∈ H.nodes, if 0 < H.outMult v a then y v else 0) := by rfl

/-- Linearized hyperarc self-sufficiency constraints with box bound `Δ`. -/
def IsLinearEq5 (H : MultiDirectedHypergraph V A) (Δ : ℝ) (x : A → ℝ) (y : V → ℝ) : Prop :=
  ∀ a ∈ H.arcs, x a ≤ Δ * (∑ v ∈ H.nodes, if 0 < H.outMult v a then y v else 0) ∧
    x a ≤ Δ * (∑ v ∈ H.nodes, if 0 < H.inMult v a then y v else 0)
theorem isLinearEq5_def (H : MultiDirectedHypergraph V A) (Δ : ℝ) (x : A → ℝ) (y : V → ℝ) :
    IsLinearEq5 H Δ x y = (∀ a ∈ H.arcs,
      x a ≤ Δ * (∑ v ∈ H.nodes, if 0 < H.outMult v a then y v else 0) ∧
      x a ≤ Δ * (∑ v ∈ H.nodes, if 0 < H.inMult v a then y v else 0)) := by rfl
@[simp, grind =] theorem isLinearEq5_iff {H : MultiDirectedHypergraph V A} {Δ : ℝ} {x : A → ℝ}
    {y : V → ℝ} : IsLinearEq5 H Δ x y ↔ ∀ a ∈ H.arcs,
      x a ≤ Δ * (∑ v ∈ H.nodes, if 0 < H.outMult v a then y v else 0) ∧
      x a ≤ Δ * (∑ v ∈ H.nodes, if 0 < H.inMult v a then y v else 0) := by rfl

private lemma binary_sum_zero_or_ge_one {H : MultiDirectedHypergraph V A} {y : V → ℝ}
    (hy : IsBinaryNodeVec H y) (p : V → Prop) [DecidablePred p] :
    (∑ v ∈ H.nodes, if p v then y v else 0) = 0 ∨ 1 ≤ ∑ v ∈ H.nodes, if p v then y v else 0 := by
  by_cases hall : ∀ v ∈ H.nodes, (if p v then y v else 0) = 0
  · exact Or.inl (Finset.sum_eq_zero hall)
  · push Not at hall; rcases hall with ⟨v₀, hv₀, hne⟩
    have hp : p v₀ := by by_contra hnp; simp [hnp] at hne
    have h1 := ((isBinaryNodeVec_iff.mp hy).2 v₀ hv₀).resolve_left fun h0 ↦ by simp [hp, h0] at hne
    have hle := Finset.single_le_sum (f := fun v ↦ if p v then y v else 0)
      (fun v _ ↦ by split_ifs <;> [exact hy.nonneg v; exact le_rfl]) hv₀
    exact Or.inr (by simpa [hp, h1] using hle)

/-- Exact equivalence of the nonlinear and linearized hyperarc self-sufficiency constraints. -/
theorem nonlinear_eq5_iff_linear_eq5 {H : MultiDirectedHypergraph V A} {Δ : ℝ} {x : A → ℝ}
    {y : V → ℝ} (hΔ : 0 ≤ Δ) (hx : ∀ a ∈ H.arcs, 0 ≤ x a ∧ x a ≤ Δ)
    (hy : IsBinaryNodeVec H y) : IsNonlinearEq5 H Δ x y ↔ IsLinearEq5 H Δ x y := by
  rw [isNonlinearEq5_iff, isLinearEq5_iff]; refine ⟨fun hnl a ha ↦ ?_, fun hlin a ha ↦ ?_⟩
  · have hxa := hnl a ha
    rcases binary_sum_zero_or_ge_one hy (fun v ↦ 0 < H.inMult v a) with h0 | h1 <;>
      rcases binary_sum_zero_or_ge_one hy (fun v ↦ 0 < H.outMult v a) with h0' | h1'
    · exact ⟨by simpa [h0, h0'] using hxa, by simpa [h0, h0'] using hxa⟩
    · have hx0 : x a ≤ 0 := by simpa [h0] using hxa
      exact ⟨hx0.trans (by nlinarith), by simpa [h0] using hx0⟩
    · have hx0 : x a ≤ 0 := by simpa [h0'] using hxa
      exact ⟨by simpa [h0'] using hx0, hx0.trans (by nlinarith)⟩
    · exact ⟨(hx a ha).2.trans (by nlinarith), (hx a ha).2.trans (by nlinarith)⟩
  · rcases binary_sum_zero_or_ge_one hy (fun v ↦ 0 < H.inMult v a) with h0 | h1
    · simpa [h0] using (show x a ≤ 0 by simpa [h0] using (hlin a ha).2)
    · rcases binary_sum_zero_or_ge_one hy (fun v ↦ 0 < H.outMult v a) with h0' | h1'
      · simpa [h0'] using (show x a ≤ 0 by simpa [h0'] using (hlin a ha).1)
      · exact (hx a ha).2.trans (by rw [mul_assoc]; exact le_mul_of_one_le_right hΔ (by nlinarith))

private lemma exists_of_ite_sum_ne_zero {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) {p : ι → Prop} [DecidablePred p]
    (hne : (∑ i ∈ s, if p i then w i else 0) ≠ 0) : ∃ i ∈ s, p i ∧ 0 < w i := by
  obtain ⟨i, hi, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  by_cases hp : p i
  · exact ⟨i, hi, hp, lt_of_le_of_ne (hw i hi) (Ne.symm (by simpa [hp] using hi_ne))⟩
  · simp [hp] at hi_ne

/-- Nonlinear entity self-sufficiency inequality implies combinatorial entity self-sufficiency. -/
theorem isEntitySelfSufficient_of_isNonlinearEq4 {H : MultiDirectedHypergraph V A} {x : A → ℝ}
    {y : V → ℝ} (hx : ∀ a ∈ H.arcs, 0 ≤ x a) (hnl : IsNonlinearEq4 H x y) :
    IsEntitySelfSufficient (selectedSubhypergraph H x) (selectedNodes H y) := by
  rw [isEntitySelfSufficient_iff]; intro v hv
  rcases mem_selectedNodes_iff.mp hv with ⟨hvn, hyv⟩
  have hprod := hyv ▸ isNonlinearEq4_iff.mp hnl v hvn
  obtain ⟨a, ha, ho, hxa⟩ := exists_of_ite_sum_ne_zero hx (p := fun a ↦ 0 < H.outMult v a)
    (by intro h0; rw [h0, zero_mul] at hprod; linarith)
  obtain ⟨a', ha', hi, hxa'⟩ := exists_of_ite_sum_ne_zero hx (p := fun a ↦ 0 < H.inMult v a)
    (by intro h0; rw [h0, mul_zero] at hprod; linarith)
  have ha_s := mem_selectedSubhypergraph_arcs_iff.mpr ⟨ha, hxa⟩
  have ha'_s := mem_selectedSubhypergraph_arcs_iff.mpr ⟨ha', hxa'⟩
  exact ⟨⟨a, ha_s, ((selectedSubhypergraph_le H x).outMult_eq ha_s v).symm ▸ ho⟩,
    ⟨a', ha'_s, ((selectedSubhypergraph_le H x).inMult_eq ha'_s v).symm ▸ hi⟩⟩

/-- Linearized entity self-sufficiency implies the nonlinear product inequality and enforces
`IsEntitySelfSufficient (selectedSubhypergraph H x) (selectedNodes H y)`. -/
theorem linear_eq4_imp_nonlinear_eq4 {H : MultiDirectedHypergraph V A} {x : A → ℝ} {y : V → ℝ}
    (hx : ∀ a ∈ H.arcs, 0 ≤ x a) (hy : IsBinaryNodeVec H y) (hlin : IsLinearEq4 H x y) :
    IsNonlinearEq4 H x y ∧
      IsEntitySelfSufficient (selectedSubhypergraph H x) (selectedNodes H y) := by
  have hnl : IsNonlinearEq4 H x y := isNonlinearEq4_iff.mpr fun v hv ↦ by
    have ⟨ho, hi⟩ := isLinearEq4_iff.mp hlin v hv
    rcases (isBinaryNodeVec_iff.mp hy).2 v hv with h0 | h1
    · rw [h0]; exact mul_nonneg (h0 ▸ ho) (h0 ▸ hi)
    · rw [h1] at ho hi ⊢; nlinarith
  exact ⟨hnl, isEntitySelfSufficient_of_isNonlinearEq4 hx hnl⟩

/-- Structural mixed-integer linear constraint set for `(x, y)` with upper intensity bound `Δ`. -/
def IsMINLPStructural (H : MultiDirectedHypergraph V A) (Δ : ℝ) (x : A → ℝ) (y : V → ℝ) : Prop :=
  (∀ a ∉ H.arcs, x a = 0) ∧ (∀ a ∈ H.arcs, 0 ≤ x a ∧ x a ≤ Δ) ∧ IsBinaryNodeVec H y ∧
    1 ≤ ∑ v ∈ H.nodes, y v ∧ (∀ v ∈ H.nodes, y v ≤ H.inFlow x v) ∧
    IsLinearEq4 H x y ∧ IsLinearEq5 H Δ x y ∧ 1 ≤ ∑ a ∈ H.arcs, x a
theorem isMINLPStructural_def (H : MultiDirectedHypergraph V A) (Δ : ℝ) (x : A → ℝ) (y : V → ℝ) :
    IsMINLPStructural H Δ x y =
      ((∀ a ∉ H.arcs, x a = 0) ∧ (∀ a ∈ H.arcs, 0 ≤ x a ∧ x a ≤ Δ) ∧ IsBinaryNodeVec H y ∧
        1 ≤ ∑ v ∈ H.nodes, y v ∧ (∀ v ∈ H.nodes, y v ≤ H.inFlow x v) ∧
        IsLinearEq4 H x y ∧ IsLinearEq5 H Δ x y ∧ 1 ≤ ∑ a ∈ H.arcs, x a) := by rfl
@[simp, grind =] theorem isMINLPStructural_iff {H : MultiDirectedHypergraph V A} {Δ : ℝ}
    {x : A → ℝ} {y : V → ℝ} : IsMINLPStructural H Δ x y ↔
      (∀ a ∉ H.arcs, x a = 0) ∧ (∀ a ∈ H.arcs, 0 ≤ x a ∧ x a ≤ Δ) ∧ IsBinaryNodeVec H y ∧
        1 ≤ ∑ v ∈ H.nodes, y v ∧ (∀ v ∈ H.nodes, y v ≤ H.inFlow x v) ∧
        IsLinearEq4 H x y ∧ IsLinearEq5 H Δ x y ∧ 1 ≤ ∑ a ∈ H.arcs, x a := by rfl

/-- Full MINLP feasibility of `(x, y, α)` combining structural constraints with `0 ≤ α` and
`α * y v * H.inFlow x v ≤ H.outFlow x v`. -/
def IsMINLPFeasible (H : MultiDirectedHypergraph V A) (Δ : ℝ) (x : A → ℝ) (y : V → ℝ)
    (α : ℝ) : Prop :=
  IsMINLPStructural H Δ x y ∧ 0 ≤ α ∧ ∀ v ∈ H.nodes, α * y v * H.inFlow x v ≤ H.outFlow x v
theorem isMINLPFeasible_def (H : MultiDirectedHypergraph V A) (Δ : ℝ) (x : A → ℝ) (y : V → ℝ)
    (α : ℝ) : IsMINLPFeasible H Δ x y α = (IsMINLPStructural H Δ x y ∧ 0 ≤ α ∧
      ∀ v ∈ H.nodes, α * y v * H.inFlow x v ≤ H.outFlow x v) := by rfl
@[simp, grind =] theorem isMINLPFeasible_iff {H : MultiDirectedHypergraph V A} {Δ : ℝ} {x : A → ℝ}
    {y : V → ℝ} {α : ℝ} : IsMINLPFeasible H Δ x y α ↔ IsMINLPStructural H Δ x y ∧ 0 ≤ α ∧
      ∀ v ∈ H.nodes, α * y v * H.inFlow x v ≤ H.outFlow x v := by rfl

/-- Soundness of structural MINLP feasibility: nonemptiness of `selectedNodes` and
`selectedArcs`, self-sufficiency of `selectedSubhypergraph`, and flow preservation. -/
theorem isSelfSufficient_of_isMINLPStructural {H : MultiDirectedHypergraph V A} {Δ : ℝ}
    {x : A → ℝ} {y : V → ℝ} (hS : IsMINLPStructural H Δ x y) :
    (selectedNodes H y).Nonempty ∧ (selectedArcs H x).Nonempty ∧
      IsSelfSufficient (selectedSubhypergraph H x) (selectedNodes H y) ∧
      ∀ v ∈ H.nodes, (selectedSubhypergraph H x).inFlow x v = H.inFlow x v ∧
        (selectedSubhypergraph H x).outFlow x v = H.outFlow x v := by
  rcases isMINLPStructural_iff.mp hS with ⟨_, hx_box, hy_bin, hy_sum, _, heq4, heq5, hx_sum⟩
  have hx_nn : ∀ a ∈ H.arcs, 0 ≤ x a := fun a ha ↦ (hx_box a ha).1
  obtain ⟨v₀, hv₀, hvy₀⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (by linarith : ∑ v ∈ H.nodes, y v ≠ 0)
  obtain ⟨a₀, ha₀, hxa₀⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (by linarith : ∑ a ∈ H.arcs, x a ≠ 0)
  have hent := (linear_eq4_imp_nonlinear_eq4 hx_nn hy_bin heq4).2
  have hsub := selectedSubhypergraph_le H x
  have hnode : ∀ (a : A) (m m' : V → ℕ), a ∈ (selectedSubhypergraph H x).arcs →
      (∀ v, m' v = m v) → x a ≤ Δ * (∑ v ∈ H.nodes, if 0 < m v then y v else 0) →
      ∃ v ∈ selectedNodes H y, 0 < m' v := fun a m m' ha_s hm hle ↦ by
    have hpos := (mem_selectedSubhypergraph_arcs_iff.mp ha_s).2
    obtain ⟨v, hv, hm_v, hyv⟩ := exists_of_ite_sum_ne_zero (fun v _ ↦ hy_bin.nonneg v)
      (p := fun v ↦ 0 < m v) (by intro h0; rw [h0, mul_zero] at hle; linarith)
    exact ⟨v, mem_selectedNodes_iff.mpr
      ⟨hv, ((isBinaryNodeVec_iff.mp hy_bin).2 v hv).resolve_left hyv.ne'⟩, (hm v).symm ▸ hm_v⟩
  have harc : IsArcSelfSufficient (selectedSubhypergraph H x) (selectedNodes H y) :=
    isArcSelfSufficient_iff.mpr fun a ha_s ↦
      have ⟨ho, hi⟩ := isLinearEq5_iff.mp heq5 a (mem_selectedSubhypergraph_arcs_iff.mp ha_s).1
      ⟨hnode a (H.outMult · a) ((selectedSubhypergraph H x).outMult · a) ha_s
          (hsub.outMult_eq ha_s) ho,
       hnode a (H.inMult · a) ((selectedSubhypergraph H x).inMult · a) ha_s
          (hsub.inMult_eq ha_s) hi⟩
  have hM_sub : selectedNodes H y ⊆ (selectedSubhypergraph H x).nodes := fun v hv ↦ by
    rcases (isEntitySelfSufficient_iff.mp hent v hv).1 with ⟨a, _, hp⟩
    exact (selectedSubhypergraph H x).mem_nodes_of_mem_tgt
      (MultiDirectedHypergraph.outMult_pos_iff.mp hp)
  have harcs_sub : (selectedSubhypergraph H x).arcs ⊆ H.arcs :=
    selectedSubhypergraph_arcs H x ▸ selectedArcs_subset_arcs H x
  have hzero : ∀ a ∈ H.arcs, a ∉ (selectedSubhypergraph H x).arcs → x a = 0 := fun a ha hna ↦
    le_antisymm (not_lt.mp fun hp ↦ hna (mem_selectedSubhypergraph_arcs_iff.mpr ⟨ha, hp⟩))
      (hx_nn a ha)
  refine ⟨⟨v₀, mem_selectedNodes_iff.mpr
      ⟨hv₀, ((isBinaryNodeVec_iff.mp hy_bin).2 v₀ hv₀).resolve_left hvy₀⟩⟩,
    ⟨a₀, mem_selectedArcs_iff.mpr ⟨ha₀, lt_of_le_of_ne (hx_nn a₀ ha₀) (Ne.symm hxa₀)⟩⟩,
    isSelfSufficient_iff.mpr ⟨hM_sub, harc, hent⟩, fun v _ ↦ ⟨?_, ?_⟩⟩
  · rw [(selectedSubhypergraph H x).inFlow_def, H.inFlow_def,
      ← Finset.sum_subset harcs_sub fun a ha hna ↦ by simp [hzero a ha hna]]
    exact Finset.sum_congr rfl fun a ha ↦ by rw [hsub.inMult_eq ha]
  · rw [(selectedSubhypergraph H x).outFlow_def, H.outFlow_def,
      ← Finset.sum_subset harcs_sub fun a ha hna ↦ by simp [hzero a ha hna]]
    exact Finset.sum_congr rfl fun a ha ↦ by rw [hsub.outMult_eq ha]

/-- Soundness of full MINLP feasibility: lower bound on `ampFactor` and self-amplification when
`1 < α`. -/
theorem isSelfAmplifying_of_isMINLPFeasible_gt_one {H : MultiDirectedHypergraph V A} {Δ : ℝ}
    {x : A → ℝ} {y : V → ℝ} {α : ℝ} (hF : IsMINLPFeasible H Δ x y α) :
    ENNReal.ofReal α ≤ ampFactor (selectedSubhypergraph H x) (selectedNodes H y) x ∧
      (1 < α → IsSelfAmplifying H (selectedSubhypergraph H x) (selectedNodes H y)) := by
  rcases isMINLPFeasible_iff.mp hF with ⟨hS, _, hamp⟩
  obtain ⟨hM_ne, _, hSS, hflows⟩ := isSelfSufficient_of_isMINLPStructural hS
  rcases isMINLPStructural_iff.mp hS with ⟨_, _, _, _, hin_ge, _⟩
  set H' := selectedSubhypergraph H x; set M := selectedNodes H y
  have hx_pos : ∀ a ∈ H'.arcs, 0 < x a := fun _ ha ↦ (mem_selectedSubhypergraph_arcs_iff.mp ha).2
  have hin_pos : ∀ v ∈ M, 0 < H'.inFlow x v := fun v hv ↦ by
    rcases mem_selectedNodes_iff.mp hv with ⟨hvn, hyv⟩
    have h1 := hin_ge v hvn; rw [hyv, ← (hflows v hvn).1] at h1; linarith
  have hle_out : ∀ v ∈ M, α * H'.inFlow x v ≤ H'.outFlow x v := fun v hv ↦ by
    rcases mem_selectedNodes_iff.mp hv with ⟨hvn, hyv⟩
    have h := hamp v hvn; rwa [hyv, mul_one, ← (hflows v hvn).1, ← (hflows v hvn).2] at h
  have hreal_ge : α ≤ ampFactorReal H' M x := by
    rw [ampFactorReal_apply, Optimization.Fractional.le_genFracObj_iff_forall_mul_le hM_ne hin_pos]
    exact hle_out
  have hamp_eq := (ampFactor_eq_ofReal_ampFactorReal hM_ne (fun a ha ↦ (hx_pos a ha).le) hin_pos).2
  refine ⟨hamp_eq ▸ ENNReal.ofReal_le_ofReal hreal_ge, fun _ ↦ isSelfAmplifying_iff.mpr
    ⟨selectedSubhypergraph_le H x, hSS, isNetPosRealizable_iff.mpr ⟨x, hx_pos, fun v hv ↦ ?_⟩⟩⟩
  rw [H'.netFlow_eq_outFlow_sub_inFlow]; nlinarith [hle_out v hv, hin_pos v hv]

end MINLPFormulation

section Algorithm2AndRepair
variable {V A : Type*}

/-- Literal `y v`-multiplied auxiliary subproblem feasibility condition. -/
def IsAlg3LiteralAuxFeasible (H : MultiDirectedHypergraph V A) (Δ α_it ρ : ℝ)
    (x : A → ℝ) (y : V → ℝ) : Prop :=
  IsMINLPStructural H Δ x y ∧ 0 ≤ ρ ∧
    ∀ v ∈ H.nodes, ρ ≤ H.outFlow x v * y v - α_it * H.inFlow x v * y v
theorem isAlg3LiteralAuxFeasible_def (H : MultiDirectedHypergraph V A) (Δ α_it ρ : ℝ)
    (x : A → ℝ) (y : V → ℝ) :
    IsAlg3LiteralAuxFeasible H Δ α_it ρ x y = (IsMINLPStructural H Δ x y ∧ 0 ≤ ρ ∧
      ∀ v ∈ H.nodes, ρ ≤ H.outFlow x v * y v - α_it * H.inFlow x v * y v) := by rfl
@[simp, grind =] theorem isAlg3LiteralAuxFeasible_iff {H : MultiDirectedHypergraph V A}
    {Δ α_it ρ : ℝ} {x : A → ℝ} {y : V → ℝ} :
    IsAlg3LiteralAuxFeasible H Δ α_it ρ x y ↔ IsMINLPStructural H Δ x y ∧ 0 ≤ ρ ∧
      ∀ v ∈ H.nodes, ρ ≤ H.outFlow x v * y v - α_it * H.inFlow x v * y v := by rfl

/-- Collapse of the literal `y v`-multiplied auxiliary subproblem whenever some `v ∈ H.nodes`
has `y v = 0`. -/
theorem alg3LiteralAux_rho_eq_zero_of_proper_subset {H : MultiDirectedHypergraph V A}
    {Δ α_it ρ : ℝ} {x : A → ℝ} {y : V → ℝ} (hprop : ∃ v ∈ H.nodes, y v = 0)
    (hfeas : IsAlg3LiteralAuxFeasible H Δ α_it ρ x y) : ρ = 0 := by
  rcases hprop with ⟨v, hv, hyv⟩
  rcases isAlg3LiteralAuxFeasible_iff.mp hfeas with ⟨_, _, hbound⟩
  have hv_le := hbound v hv; rw [hyv, mul_zero, mul_zero, sub_zero] at hv_le; linarith

private def cwIn : Fin 3 → Fin 3 → ℕ
  | 0, 0 => 3 | 0, 1 => 1 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => 1
  | 1, 2 => 0 | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1
private def cwOut : Fin 3 → Fin 3 → ℕ
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 3 | 1, 0 => 1 | 1, 1 => 0
  | 1, 2 => 0 | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 0

private lemma cw_mult_eq (v a : Fin 3) :
    MultiDirectedHypergraph.cycleWitness.inMult v a = cwIn v a ∧
      MultiDirectedHypergraph.cycleWitness.outMult v a = cwOut v a := by
  rcases MultiDirectedHypergraph.cycleWitness_def with ⟨_, _, hs0, hs1, hs2, ht0, ht1, ht2⟩
  rw [MultiDirectedHypergraph.inMult_def, MultiDirectedHypergraph.outMult_def,
    Subsingleton.elim (Classical.decEq (Fin 3)) inferInstance]
  match a with
  | 0 => rw [hs0, ht0]; fin_cases v <;> decide
  | 1 => rw [hs1, ht1]; fin_cases v <;> decide
  | 2 => rw [hs2, ht2]; fin_cases v <;> decide

/-- Premature-termination counterexample on `MultiDirectedHypergraph.cycleWitness` (`Δ = 4`,
`α_it = 1`): every feasible `(ρ, x, y)` of the literal auxiliary problem has `ρ = 0`, whereas
`x* = ![0, 3, 2]`, `y* = ![1, 0, 1]` achieves `IsMINLPFeasible` with `α = 3 / 2 > 1`. -/
theorem exists_counterexample_alg3_literal_aux :
    IsMINLPFeasible MultiDirectedHypergraph.cycleWitness 4 (fun _ ↦ 1) (fun _ ↦ 1) 1 ∧
      (∀ (ρ : ℝ) (x y : Fin 3 → ℝ),
        IsAlg3LiteralAuxFeasible MultiDirectedHypergraph.cycleWitness 4 1 ρ x y → ρ = 0) ∧
      IsMINLPFeasible MultiDirectedHypergraph.cycleWitness 4 (![0, 3, 2]) (![1, 0, 1]) (3 / 2) := by
  rcases MultiDirectedHypergraph.cycleWitness_def with ⟨hnodes, harcs, _, _, _, _, _, _⟩
  have hci : ∀ v a, MultiDirectedHypergraph.cycleWitness.inMult v a = cwIn v a :=
    fun v a ↦ (cw_mult_eq v a).1
  have hco : ∀ v a, MultiDirectedHypergraph.cycleWitness.outMult v a = cwOut v a :=
    fun v a ↦ (cw_mult_eq v a).2
  refine ⟨?_, ?_, ?_⟩; swap
  · intro ρ x y hfeas
    by_cases hzero : ∃ v ∈ MultiDirectedHypergraph.cycleWitness.nodes, y v = 0
    · exact alg3LiteralAux_rho_eq_zero_of_proper_subset hzero hfeas
    · push Not at hzero; rcases isAlg3LiteralAuxFeasible_iff.mp hfeas with ⟨hS, _, hbound⟩
      have hy1 : ∀ v : Fin 3, y v = 1 := fun v ↦
        ((isBinaryNodeVec_iff.mp (isMINLPStructural_iff.mp hS).2.2.1).2 v
          (hnodes ▸ Finset.mem_univ v)).resolve_left (hzero v (hnodes ▸ Finset.mem_univ v))
      have hb : ∀ v : Fin 3, ρ ≤ MultiDirectedHypergraph.cycleWitness.outFlow x v -
          MultiDirectedHypergraph.cycleWitness.inFlow x v := fun v ↦ by
        simpa [hy1 v] using hbound v (hnodes ▸ Finset.mem_univ v)
      have h0 := hb 0; have h1 := hb 1; have h2 := hb 2
      simp only [MultiDirectedHypergraph.outFlow_def, MultiDirectedHypergraph.inFlow_def, harcs,
        hco, hci, Fin.sum_univ_three, cwOut, cwIn, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat] at h0 h1 h2
      linarith
  all_goals
    simp only [isMINLPFeasible_iff, isMINLPStructural_iff, isBinaryNodeVec_iff, isLinearEq4_iff,
      isLinearEq5_iff, hnodes, harcs, Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff,
      forall_true_left, MultiDirectedHypergraph.inFlow_def, MultiDirectedHypergraph.outFlow_def,
      hci, hco, Fin.sum_univ_three]
    exact ⟨⟨fun _ ↦ trivial, fun a ↦ by fin_cases a <;> norm_num,
      ⟨fun _ ↦ trivial, fun v ↦ by fin_cases v <;> norm_num⟩, by norm_num,
      fun v ↦ by fin_cases v <;> norm_num [cwIn],
      fun v ↦ by fin_cases v <;> norm_num [cwOut, cwIn],
      fun a ↦ by fin_cases a <;> norm_num [cwOut, cwIn], by norm_num⟩,
      by norm_num, fun v ↦ by fin_cases v <;> norm_num [cwOut, cwIn]⟩

/-- The feasible `(x, y)` domain `{p | IsMINLPStructural H Δ p.1 p.2}` of the bounded MINLP. -/
def minlpDomain (H : MultiDirectedHypergraph V A) (Δ : ℝ) : Set ((A → ℝ) × (V → ℝ)) :=
  {p | IsMINLPStructural H Δ p.1 p.2}
theorem minlpDomain_def (H : MultiDirectedHypergraph V A) (Δ : ℝ) :
    minlpDomain H Δ = {p | IsMINLPStructural H Δ p.1 p.2} := by rfl
@[simp, grind =] theorem mem_minlpDomain_iff {H : MultiDirectedHypergraph V A} {Δ : ℝ}
    {p : (A → ℝ) × (V → ℝ)} : p ∈ minlpDomain H Δ ↔ IsMINLPStructural H Δ p.1 p.2 := by rfl

/-- Joint real-valued amplification objective `(x, y) ↦ ampFactorReal H (selectedNodes H y) x`. -/
noncomputable def jointAmpObj (H : MultiDirectedHypergraph V A) (p : (A → ℝ) × (V → ℝ)) : ℝ :=
  ampFactorReal H (selectedNodes H p.2) p.1
theorem jointAmpObj_def (H : MultiDirectedHypergraph V A) :
    jointAmpObj H = fun p ↦ ampFactorReal H (selectedNodes H p.2) p.1 := by rfl
@[simp, grind =] theorem jointAmpObj_apply (H : MultiDirectedHypergraph V A)
    (p : (A → ℝ) × (V → ℝ)) : jointAmpObj H p = ampFactorReal H (selectedNodes H p.2) p.1 := by rfl

/-- Repaired Dinkelbach residual over the active selected node set `selectedNodes H p.2`. -/
noncomputable def jointResidual (H : MultiDirectedHypergraph V A) (α_it : ℝ)
    (p : (A → ℝ) × (V → ℝ)) : ℝ :=
  Optimization.Fractional.dinkelbachResidual (selectedNodes H p.2)
    (fun v z ↦ H.outFlow z v) (fun v z ↦ H.inFlow z v) α_it p.1
theorem jointResidual_def (H : MultiDirectedHypergraph V A) (α_it : ℝ) :
    jointResidual H α_it = fun p ↦ Optimization.Fractional.dinkelbachResidual (selectedNodes H p.2)
      (fun v z ↦ H.outFlow z v) (fun v z ↦ H.inFlow z v) α_it p.1 := by rfl
@[simp, grind =] theorem jointResidual_apply (H : MultiDirectedHypergraph V A) (α_it : ℝ)
    (p : (A → ℝ) × (V → ℝ)) : jointResidual H α_it p =
      Optimization.Fractional.dinkelbachResidual (selectedNodes H p.2)
        (fun v z ↦ H.outFlow z v) (fun v z ↦ H.inFlow z v) α_it p.1 := by rfl

/-- Optimal objective value `sup_{(x, y) ∈ minlpDomain H Δ} jointAmpObj H (x, y)` of the MINLP. -/
noncomputable def optMINLPVal (H : MultiDirectedHypergraph V A) (Δ : ℝ) : ℝ :=
  sSup (jointAmpObj H '' minlpDomain H Δ)
theorem optMINLPVal_def (H : MultiDirectedHypergraph V A) (Δ : ℝ) :
    optMINLPVal H Δ = sSup (jointAmpObj H '' minlpDomain H Δ) := by rfl

/-- Iterative sequence predicate for the repaired joint Dinkelbach MILP algorithm. -/
def IsAlg3Seq (H : MultiDirectedHypergraph V A) (Δ : ℝ) (pSeq : ℕ → (A → ℝ) × (V → ℝ)) : Prop :=
  pSeq 0 ∈ minlpDomain H Δ ∧ ∀ k, pSeq (k + 1) ∈ minlpDomain H Δ ∧
    IsMaxOn (jointResidual H (jointAmpObj H (pSeq k))) (minlpDomain H Δ) (pSeq (k + 1))
theorem isAlg3Seq_def (H : MultiDirectedHypergraph V A) (Δ : ℝ) (pSeq : ℕ → (A → ℝ) × (V → ℝ)) :
    IsAlg3Seq H Δ pSeq = (pSeq 0 ∈ minlpDomain H Δ ∧ ∀ k, pSeq (k + 1) ∈ minlpDomain H Δ ∧
      IsMaxOn (jointResidual H (jointAmpObj H (pSeq k))) (minlpDomain H Δ)
        (pSeq (k + 1))) := by rfl
@[simp, grind =] theorem isAlg3Seq_iff {H : MultiDirectedHypergraph V A} {Δ : ℝ}
    {pSeq : ℕ → (A → ℝ) × (V → ℝ)} : IsAlg3Seq H Δ pSeq ↔
      pSeq 0 ∈ minlpDomain H Δ ∧ ∀ k, pSeq (k + 1) ∈ minlpDomain H Δ ∧
        IsMaxOn (jointResidual H (jointAmpObj H (pSeq k))) (minlpDomain H Δ)
          (pSeq (k + 1)) := by rfl
theorem IsAlg3Seq.mem {H : MultiDirectedHypergraph V A} {Δ : ℝ} {pSeq : ℕ → (A → ℝ) × (V → ℝ)}
    (hseq : IsAlg3Seq H Δ pSeq) : ∀ k, pSeq k ∈ minlpDomain H Δ
  | 0 => (isAlg3Seq_iff.mp hseq).1 | k + 1 => ((isAlg3Seq_iff.mp hseq).2 k).1

private lemma continuous_sum_fn {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : α ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma isClosed_ball {ι α : Type*} [TopologicalSpace α] {p : ι → Prop}
    {Q : ι → α → Prop} (hQ : ∀ i, p i → IsClosed {x | Q i x}) :
    IsClosed {x | ∀ i, p i → Q i x} := by
  have heq : {x | ∀ i, p i → Q i x} = ⋂ i, ⋂ (_ : p i), {x | Q i x} := by ext x; simp
  exact heq ▸ isClosed_iInter fun i ↦ isClosed_iInter fun hi ↦ hQ i hi

private lemma continuous_inFlow (H : MultiDirectedHypergraph V A) (v : V) :
    Continuous (fun x : A → ℝ ↦ H.inFlow x v) := by
  simp only [H.inFlow_def]
  exact continuous_sum_fn _ fun a _ ↦ continuous_const.mul (continuous_apply a)

private lemma continuous_outFlow (H : MultiDirectedHypergraph V A) (v : V) :
    Continuous (fun x : A → ℝ ↦ H.outFlow x v) := by
  simp only [H.outFlow_def]
  exact continuous_sum_fn _ fun a _ ↦ continuous_const.mul (continuous_apply a)

/-- Compactness of the structural MINLP feasible set `minlpDomain H Δ`. -/
theorem isCompact_minlpDomain (H : MultiDirectedHypergraph V A) (Δ : ℝ) :
    IsCompact (minlpDomain H Δ) := by
  classical
  let box : Set ((A → ℝ) × (V → ℝ)) :=
    (Set.pi Set.univ fun a ↦ if a ∈ H.arcs then Set.Icc 0 Δ else {0}) ×ˢ
      (Set.pi Set.univ fun v ↦ if v ∈ H.nodes then ({0, 1} : Set ℝ) else {0})
  have hbox : IsCompact box :=
    (isCompact_univ_pi fun a ↦ by
        split_ifs <;> [exact isCompact_Icc; exact isCompact_singleton]).prod
      (isCompact_univ_pi fun v ↦ by
        split_ifs <;> [exact isCompact_singleton.insert 0; exact isCompact_singleton])
  have hsub : minlpDomain H Δ ⊆ box := fun ⟨x, y⟩ hp ↦ by
    rcases isMINLPStructural_iff.mp (mem_minlpDomain_iff.mp hp) with ⟨hx0, hxB, hyB, _⟩
    rcases isBinaryNodeVec_iff.mp hyB with ⟨hy0, hy01⟩
    exact ⟨fun a _ ↦ by dsimp only; split_ifs with ha <;> [exact hxB a ha; exact hx0 a ha],
      fun v _ ↦ by dsimp only; split_ifs with hv <;> [exact hy01 v hv; exact hy0 v hv]⟩
  refine hbox.of_isClosed_subset ?_ hsub
  simp only [minlpDomain_def, isMINLPStructural_iff, isBinaryNodeVec_iff, isLinearEq4_iff,
    isLinearEq5_iff]
  have cx : ∀ a, Continuous (fun p : (A → ℝ) × (V → ℝ) ↦ p.1 a) :=
    fun a ↦ (continuous_apply a).comp continuous_fst
  have cy : ∀ v, Continuous (fun p : (A → ℝ) × (V → ℝ) ↦ p.2 v) :=
    fun v ↦ (continuous_apply v).comp continuous_snd
  have cIteX : ∀ m : A → ℕ, Continuous (fun p : (A → ℝ) × (V → ℝ) ↦
      ∑ a ∈ H.arcs, if 0 < m a then p.1 a else 0) := fun _ ↦
    continuous_sum_fn _ fun a _ ↦ by split_ifs <;> [exact cx a; exact continuous_const]
  have cIteY : ∀ m : V → ℕ, Continuous (fun p : (A → ℝ) × (V → ℝ) ↦
      Δ * ∑ v ∈ H.nodes, if 0 < m v then p.2 v else 0) := fun _ ↦
    continuous_const.mul (continuous_sum_fn _ fun v _ ↦ by
      split_ifs <;> [exact cy v; exact continuous_const])
  exact (isClosed_ball fun a _ ↦ isClosed_eq (cx a) continuous_const).inter <|
    (isClosed_ball fun a _ ↦ (isClosed_le continuous_const (cx a)).inter
      (isClosed_le (cx a) continuous_const)).inter <|
    ((isClosed_ball fun v _ ↦ isClosed_eq (cy v) continuous_const).inter
      (isClosed_ball fun v _ ↦ (isClosed_eq (cy v) continuous_const).union
        (isClosed_eq (cy v) continuous_const))).inter <|
    (isClosed_le continuous_const (continuous_sum_fn _ fun v _ ↦ cy v)).inter <|
    (isClosed_ball fun v _ ↦ isClosed_le (cy v)
      ((continuous_inFlow H v).comp continuous_fst)).inter <|
    (isClosed_ball fun v _ ↦ (isClosed_le (cy v) (cIteX _)).inter
      (isClosed_le (cy v) (cIteX _))).inter <|
    (isClosed_ball fun a _ ↦ (isClosed_le (cx a) (cIteY _)).inter
      (isClosed_le (cx a) (cIteY _))).inter <|
    isClosed_le continuous_const (continuous_sum_fn _ fun a _ ↦ cx a)

/-- Fiberwise continuity of `jointAmpObj H` on every fixed-`y` slice of `minlpDomain H Δ`. -/
theorem continuousOn_jointAmpObj_fiber (H : MultiDirectedHypergraph V A) (Δ : ℝ) (y : V → ℝ) :
    ContinuousOn (jointAmpObj H) {p ∈ minlpDomain H Δ | p.2 = y} := by
  rcases ({p ∈ minlpDomain H Δ | p.2 = y}).eq_empty_or_nonempty with hF | ⟨p₀, hp₀⟩
  · rw [hF]; exact continuousOn_empty _
  · have hM_ne := hp₀.2 ▸ (isSelfSufficient_of_isMINLPStructural (mem_minlpDomain_iff.mp hp₀.1)).1
    refine (ContinuousOn.genFracObj hM_ne
      (fun v _ ↦ ((continuous_outFlow H v).comp continuous_fst).continuousOn)
      (fun v _ ↦ ((continuous_inFlow H v).comp continuous_fst).continuousOn) fun p hp v hv ↦ ?_)
        |>.congr fun p hp ↦ by rw [jointAmpObj_apply, hp.2, ampFactorReal_apply]; rfl
    have hin := (isMINLPStructural_iff.mp (mem_minlpDomain_iff.mp hp.1)).2.2.2.2.1
      v (mem_selectedNodes_iff.mp hv).1
    rw [hp.2, (mem_selectedNodes_iff.mp hv).2] at hin
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one hin)

private lemma continuousOn_jointResidual_fiber (H : MultiDirectedHypergraph V A) (Δ α_it : ℝ)
    (y : V → ℝ) : ContinuousOn (jointResidual H α_it) {p ∈ minlpDomain H Δ | p.2 = y} := by
  rcases ({p ∈ minlpDomain H Δ | p.2 = y}).eq_empty_or_nonempty with hF | ⟨p₀, hp₀⟩
  · rw [hF]; exact continuousOn_empty _
  · have hM_ne := hp₀.2 ▸ (isSelfSufficient_of_isMINLPStructural (mem_minlpDomain_iff.mp hp₀.1)).1
    exact (ContinuousOn.dinkelbachResidual hM_ne
      (fun v _ ↦ ((continuous_outFlow H v).comp continuous_fst).continuousOn)
      (fun v _ ↦ ((continuous_inFlow H v).comp continuous_fst).continuousOn) α_it).congr
      fun p hp ↦ by rw [jointResidual_apply, hp.2]; rfl

private lemma exists_isMaxOn_of_fiber_continuous (H : MultiDirectedHypergraph V A) (Δ : ℝ)
    (hne : (minlpDomain H Δ).Nonempty) {φ : (A → ℝ) × (V → ℝ) → ℝ}
    (hcont : ∀ y : V → ℝ, ContinuousOn φ {p ∈ minlpDomain H Δ | p.2 = y}) :
    ∃ p ∈ minlpDomain H Δ, IsMaxOn φ (minlpDomain H Δ) p := by
  classical
  let yOf : Finset V → V → ℝ := fun M v ↦ if v ∈ M then 1 else 0
  let fib : Finset V → Set ((A → ℝ) × (V → ℝ)) := fun M ↦ {p ∈ minlpDomain H Δ | p.2 = yOf M}
  have hy_eq : ∀ p ∈ minlpDomain H Δ, p ∈ fib (selectedNodes H p.2) := fun p hp ↦ by
    refine ⟨hp, funext fun v ↦ ?_⟩
    have hy_bin := (isMINLPStructural_iff.mp (mem_minlpDomain_iff.mp hp)).2.2.1
    by_cases hv : v ∈ selectedNodes H p.2
    · simp [yOf, hv, (mem_selectedNodes_iff.mp hv).2]
    · simp only [yOf, hv, ↓reduceIte]; by_cases hvn : v ∈ H.nodes
      · exact ((isBinaryNodeVec_iff.mp hy_bin).2 v hvn).resolve_right
          fun h1 ↦ hv (mem_selectedNodes_iff.mpr ⟨hvn, h1⟩)
      · exact (isBinaryNodeVec_iff.mp hy_bin).1 v hvn
  let K := H.nodes.powerset.filter fun M ↦ (fib M).Nonempty
  have hK : K.Nonempty := by
    rcases hne with ⟨p, hp⟩
    exact ⟨selectedNodes H p.2, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (selectedNodes_subset_nodes H p.2), ⟨p, hy_eq p hp⟩⟩⟩
  choose pBest hpBest_mem hpBest_max using fun m : K ↦
    (isCompact_minlpDomain H Δ).inter_right (isClosed_eq continuous_snd continuous_const)
      |>.exists_isMaxOn (Finset.mem_filter.mp m.2).2 (hcont (yOf m.1))
  obtain ⟨mStar, _, hmStar_max⟩ := Finset.exists_max_image (Finset.univ : Finset K)
    (fun m ↦ φ (pBest m)) (Finset.univ_nonempty_iff.mpr hK.to_subtype)
  refine ⟨pBest mStar, (hpBest_mem mStar).1, isMaxOn_iff.mpr fun q hq ↦ ?_⟩
  let m : K := ⟨selectedNodes H q.2, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (selectedNodes_subset_nodes H q.2), ⟨q, hy_eq q hq⟩⟩⟩
  exact (isMaxOn_iff.mp (hpBest_max m) q (hy_eq q hq)).trans (hmStar_max m (Finset.mem_univ m))

/-- Attainment of the global MINLP maximum `optMINLPVal H Δ` on nonempty `minlpDomain H Δ`. -/
theorem exists_isMaxOn_jointAmpObj {H : MultiDirectedHypergraph V A} {Δ : ℝ}
    (hne : (minlpDomain H Δ).Nonempty) :
    ∃ p ∈ minlpDomain H Δ, IsMaxOn (jointAmpObj H) (minlpDomain H Δ) p ∧
      jointAmpObj H p = optMINLPVal H Δ := by
  obtain ⟨p, hp, hmax⟩ :=
    exists_isMaxOn_of_fiber_continuous H Δ hne (continuousOn_jointAmpObj_fiber H Δ)
  have hlub : IsLUB (jointAmpObj H '' minlpDomain H Δ) (jointAmpObj H p) := by
    simpa only [Set.image] using hmax.isLUB hp
  exact ⟨p, hp, hmax, ((optMINLPVal_def H Δ).trans (hlub.csSup_eq ⟨_, p, hp, rfl⟩)).symm⟩

/-- Attainment of each repaired Dinkelbach MILP subproblem on nonempty `minlpDomain H Δ`. -/
theorem exists_isMaxOn_jointResidual {H : MultiDirectedHypergraph V A} {Δ : ℝ}
    (hne : (minlpDomain H Δ).Nonempty) (α_it : ℝ) :
    ∃ p ∈ minlpDomain H Δ, IsMaxOn (jointResidual H α_it) (minlpDomain H Δ) p :=
  exists_isMaxOn_of_fiber_continuous H Δ hne (continuousOn_jointResidual_fiber H Δ α_it)

/-- Every `(x, y) ∈ minlpDomain H Δ` selects a nonempty node set with uniform input-flow bounds. -/
theorem mem_minlpDomain_inFlow_bounds {H : MultiDirectedHypergraph V A} {Δ : ℝ}
    {p : (A → ℝ) × (V → ℝ)} (hp : p ∈ minlpDomain H Δ) :
    (selectedNodes H p.2).Nonempty ∧ ∀ v ∈ selectedNodes H p.2, 1 ≤ H.inFlow p.1 v ∧
      H.inFlow p.1 v ≤ max 1 (Δ * ((H.nodes.sup fun u ↦ ∑ a ∈ H.arcs, H.inMult u a : ℕ) : ℝ)) := by
  obtain ⟨hM_ne, ⟨a₀, ha₀⟩, _, _⟩ :=
    isSelfSufficient_of_isMINLPStructural (mem_minlpDomain_iff.mp hp)
  rcases isMINLPStructural_iff.mp (mem_minlpDomain_iff.mp hp) with ⟨_, hx_box, _, _, hin_ge, _⟩
  have hΔ_nn : 0 ≤ Δ :=
    (mem_selectedArcs_iff.mp ha₀).2.le.trans (hx_box a₀ (mem_selectedArcs_iff.mp ha₀).1).2
  refine ⟨hM_ne, fun v hv ↦ ⟨(mem_selectedNodes_iff.mp hv).2 ▸
    hin_ge v (mem_selectedNodes_iff.mp hv).1, ?_⟩⟩
  have h1 : H.inFlow p.1 v ≤ Δ * ((∑ a ∈ H.arcs, H.inMult v a : ℕ) : ℝ) := by
    rw [H.inFlow_def, mul_comm, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (hx_box a ha).2 (Nat.cast_nonneg _)
  have h2 : ((∑ a ∈ H.arcs, H.inMult v a : ℕ) : ℝ) ≤
      ((H.nodes.sup fun u ↦ ∑ a ∈ H.arcs, H.inMult u a : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Finset.le_sup (f := fun u ↦ ∑ a ∈ H.arcs, H.inMult u a)
      (mem_selectedNodes_iff.mp hv).1)
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 hΔ_nn).trans (le_max_right _ _))

private lemma jointResidual_self_eq_zero {H : MultiDirectedHypergraph V A} {Δ : ℝ}
    {p : (A → ℝ) × (V → ℝ)} (hp : p ∈ minlpDomain H Δ) :
    jointResidual H (jointAmpObj H p) p = 0 := by
  obtain ⟨hM_ne, hb⟩ := mem_minlpDomain_inFlow_bounds hp
  rw [jointResidual_apply, jointAmpObj_apply, ampFactorReal_apply]
  exact Optimization.Fractional.dinkelbachResidual_genFracObj hM_ne
    fun v hv ↦ lt_of_lt_of_le zero_lt_one (hb v hv).1

private lemma le_jointAmpObj_of_nonneg_residual {H : MultiDirectedHypergraph V A} {Δ α : ℝ}
    {p : (A → ℝ) × (V → ℝ)} (hp : p ∈ minlpDomain H Δ) (hr : 0 ≤ jointResidual H α p) :
    α ≤ jointAmpObj H p := by
  obtain ⟨hM_ne, hb⟩ := mem_minlpDomain_inFlow_bounds hp
  rw [jointAmpObj_apply, ampFactorReal_apply]
  exact (Optimization.Fractional.le_genFracObj_iff_nonneg_dinkelbachResidual hM_ne
    (fun v hv ↦ lt_of_lt_of_le zero_lt_one (hb v hv).1)).mpr (by rwa [← jointResidual_apply])

private lemma jointResidual_bounds_of_le {H : MultiDirectedHypergraph V A} {Δ : ℝ}
    {p : (A → ℝ) × (V → ℝ)} (hp : p ∈ minlpDomain H Δ) {α : ℝ} (hα : α ≤ jointAmpObj H p) :
    jointAmpObj H p - α ≤ jointResidual H α p ∧ jointResidual H α p ≤
      max 1 (Δ * ((H.nodes.sup fun u ↦ ∑ a ∈ H.arcs, H.inMult u a : ℕ) : ℝ)) *
        (jointAmpObj H p - α) := by
  obtain ⟨hM_ne, hb⟩ := mem_minlpDomain_inFlow_bounds hp
  have hsub := Optimization.Fractional.dinkelbachResidual_sub_bounds hM_ne
    (f := fun v z ↦ H.outFlow z v) (g := fun v z ↦ H.inFlow z v) (x := p.1)
    (fun v hv ↦ (hb v hv).1) (fun v hv ↦ (hb v hv).2) (lam₁ := α) (lam₂ := jointAmpObj H p) hα
  have h0 := jointResidual_self_eq_zero hp; rw [jointResidual_apply] at h0 ⊢
  exact ⟨by linarith [hsub.1], by linarith [hsub.2]⟩

/-- Exact stopping criterion for the repaired joint Dinkelbach MILP algorithm. -/
theorem jointResidual_eq_zero_iff_eq_optMINLPVal {H : MultiDirectedHypergraph V A} {Δ : ℝ}
    {p pBar : (A → ℝ) × (V → ℝ)} (hp : p ∈ minlpDomain H Δ) (hpBar : pBar ∈ minlpDomain H Δ)
    (hmax : IsMaxOn (jointResidual H (jointAmpObj H p)) (minlpDomain H Δ) pBar) :
    jointResidual H (jointAmpObj H p) pBar = 0 ↔ jointAmpObj H p = optMINLPVal H Δ := by
  obtain ⟨pStar, hpStar, hStar_max, hStar_eq⟩ := exists_isMaxOn_jointAmpObj ⟨p, hp⟩
  have hres_nn : 0 ≤ jointResidual H (jointAmpObj H p) pBar := by
    have := isMaxOn_iff.mp hmax p hp; rwa [jointResidual_self_eq_zero hp] at this
  refine ⟨fun hzero ↦ by
      linarith [(jointResidual_bounds_of_le hpStar (isMaxOn_iff.mp hStar_max p hp)).1,
        isMaxOn_iff.mp hmax pStar hpStar, isMaxOn_iff.mp hStar_max p hp, hStar_eq], fun heq ↦ ?_⟩
  obtain ⟨hM_ne, hb⟩ := mem_minlpDomain_inFlow_bounds hpBar
  have hpBar_le : jointAmpObj H pBar ≤ jointAmpObj H p := by
    rw [heq, ← hStar_eq]; exact isMaxOn_iff.mp hStar_max pBar hpBar
  have hnonpos : jointResidual H (jointAmpObj H p) pBar ≤ 0 := by
    rw [jointResidual_apply]
    exact (Optimization.Fractional.genFracObj_le_iff_dinkelbachResidual_nonpos hM_ne
      (fun v hv ↦ lt_of_lt_of_le zero_lt_one (hb v hv).1)).mp
      (by simpa [jointAmpObj_apply, ampFactorReal_apply] using hpBar_le)
  linarith

/-- Global q-linear contraction along any repaired joint Dinkelbach sequence `IsAlg3Seq`. -/
theorem sub_jointAmpObj_le_pow_mul_of_isAlg3Seq {H : MultiDirectedHypergraph V A} {Δ : ℝ}
    {pSeq : ℕ → (A → ℝ) × (V → ℝ)} (hseq : IsAlg3Seq H Δ pSeq) (k : ℕ) :
    0 ≤ optMINLPVal H Δ - jointAmpObj H (pSeq k) ∧
      optMINLPVal H Δ - jointAmpObj H (pSeq k) ≤
        (1 - 1 / max 1 (Δ * ((H.nodes.sup fun v ↦ ∑ a ∈ H.arcs, H.inMult v a : ℕ) : ℝ))) ^ k *
          (optMINLPVal H Δ - jointAmpObj H (pSeq 0)) := by
  set U := max 1 (Δ * ((H.nodes.sup fun v ↦ ∑ a ∈ H.arcs, H.inMult v a : ℕ) : ℝ))
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hr_nn : 0 ≤ 1 - 1 / U := sub_nonneg.mpr (div_le_one_of_le₀ (le_max_left _ _) hU_pos.le)
  obtain ⟨pStar, hpStar, hStar_max, hStar_eq⟩ := exists_isMaxOn_jointAmpObj ⟨pSeq 0, hseq.mem 0⟩
  refine ⟨by rw [← hStar_eq]; linarith [isMaxOn_iff.mp hStar_max (pSeq k) (hseq.mem k)], ?_⟩
  induction k with
  | zero => simp
  | succ n ih =>
      have hn := hseq.mem n; have hn1 := hseq.mem (n + 1)
      have hmax := ((isAlg3Seq_iff.mp hseq).2 n).2
      have hmono := le_jointAmpObj_of_nonneg_residual hn1
        (by have := isMaxOn_iff.mp hmax (pSeq n) hn; rwa [jointResidual_self_eq_zero hn] at this)
      have hdiv : (optMINLPVal H Δ - jointAmpObj H (pSeq n)) / U ≤
          jointAmpObj H (pSeq (n + 1)) - jointAmpObj H (pSeq n) := by
        rw [div_le_iff₀ hU_pos]; linarith [hStar_eq, isMaxOn_iff.mp hmax pStar hpStar,
          (jointResidual_bounds_of_le hpStar (isMaxOn_iff.mp hStar_max (pSeq n) hn)).1,
          (jointResidual_bounds_of_le hn1 hmono).2]
      have hstep : optMINLPVal H Δ - jointAmpObj H (pSeq (n + 1)) ≤
          (1 - 1 / U) * (optMINLPVal H Δ - jointAmpObj H (pSeq n)) := by
        have : (1 - 1 / U) * (optMINLPVal H Δ - jointAmpObj H (pSeq n)) =
          (optMINLPVal H Δ - jointAmpObj H (pSeq n)) -
            (optMINLPVal H Δ - jointAmpObj H (pSeq n)) / U := by ring
        linarith
      rw [pow_succ', mul_assoc]; exact hstep.trans (mul_le_mul_of_nonneg_left ih hr_nn)

/-- Convergence of `jointAmpObj H (pSeq k)` to `optMINLPVal H Δ` along any `IsAlg3Seq`. -/
theorem tendsto_jointAmpObj_of_isAlg3Seq {H : MultiDirectedHypergraph V A} {Δ : ℝ}
    {pSeq : ℕ → (A → ℝ) × (V → ℝ)} (hseq : IsAlg3Seq H Δ pSeq) :
    Tendsto (fun k ↦ jointAmpObj H (pSeq k)) atTop (nhds (optMINLPVal H Δ)) := by
  set U := max 1 (Δ * ((H.nodes.sup fun v ↦ ∑ a ∈ H.arcs, H.inMult v a : ℕ) : ℝ))
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr (div_le_one_of_le₀ (le_max_left _ _) hU_pos.le))
    (sub_lt_self 1 (div_pos zero_lt_one hU_pos))).mul_const
      (optMINLPVal H Δ - jointAmpObj H (pSeq 0))
  rw [zero_mul] at hpow
  have hzero := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun k ↦ (sub_jointAmpObj_le_pow_mul_of_isAlg3Seq hseq k).1)
    (fun k ↦ (sub_jointAmpObj_le_pow_mul_of_isAlg3Seq hseq k).2)
  simpa only [sub_zero, sub_sub_cancel] using (tendsto_const_nhds (x := optMINLPVal H Δ)).sub hzero

/-- Exact finite-step termination on any finite candidate subset `S ⊆ minlpDomain H Δ`. -/
theorem alg3_finite_termination_on_finset {H : MultiDirectedHypergraph V A} {Δ : ℝ}
    {S : Finset ((A → ℝ) × (V → ℝ))} (hS : (S : Set ((A → ℝ) × (V → ℝ))) ⊆ minlpDomain H Δ)
    {pSeq : ℕ → (A → ℝ) × (V → ℝ)} (hp0 : pSeq 0 ∈ S)
    (hstep : ∀ k, pSeq (k + 1) ∈ S ∧
      IsMaxOn (jointResidual H (jointAmpObj H (pSeq k))) (S : Set _) (pSeq (k + 1)))
    {n : ℕ} (hn : S.card - 1 ≤ n) :
    IsMaxOn (jointAmpObj H) (S : Set _) (pSeq n) ∧
      jointAmpObj H (pSeq n) = sSup (jointAmpObj H '' (S : Set _)) := by
  classical
  have hmem : ∀ k, pSeq k ∈ S | 0 => hp0 | k + 1 => (hstep k).1
  obtain ⟨qStar, hqStar_mem, hqStar_max⟩ := S.exists_max_image (jointAmpObj H) ⟨pSeq 0, hp0⟩
  have hqStar_sup : jointAmpObj H qStar = sSup (jointAmpObj H '' (S : Set _)) := by
    have hmax : IsMaxOn (jointAmpObj H) (S : Set _) qStar :=
      isMaxOn_iff.mpr fun q hq ↦ hqStar_max q (Finset.mem_coe.mp hq)
    have hlub : IsLUB (jointAmpObj H '' (S : Set _)) (jointAmpObj H qStar) := by
      simpa only [Set.image] using hmax.isLUB hqStar_mem
    exact (hlub.csSup_eq ⟨_, qStar, hqStar_mem, rfl⟩).symm
  have hmono : Monotone (fun k ↦ jointAmpObj H (pSeq k)) := monotone_nat_of_le_succ fun k ↦
    le_jointAmpObj_of_nonneg_residual (hS (hmem (k + 1))) (by
      have := isMaxOn_iff.mp (hstep k).2 (pSeq k) (hmem k)
      rwa [jointResidual_self_eq_zero (hS (hmem k))] at this)
  have h_at_pred : jointAmpObj H (pSeq (S.card - 1)) = jointAmpObj H qStar := by
    by_contra hne
    have hlt_pred := lt_of_le_of_ne (hqStar_max _ (hmem _)) hne
    have hstrict : StrictMonoOn (fun k ↦ jointAmpObj H (pSeq k))
        (Finset.range (S.card + 1) : Set ℕ) := fun a _ b hb hab ↦ by
      have ha_lt : a < S.card := lt_of_lt_of_le hab (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))
      have ha_Star := lt_of_le_of_lt (hmono (Nat.le_sub_one_of_lt ha_lt)) hlt_pred
      have hlow := (jointResidual_bounds_of_le (hS hqStar_mem) ha_Star.le).1
      have hmid := isMaxOn_iff.mp (hstep a).2 qStar hqStar_mem
      obtain ⟨hM_ne, hb1⟩ := mem_minlpDomain_inFlow_bounds (hS (hmem (a + 1)))
      have hstep_lt : jointAmpObj H (pSeq a) < jointAmpObj H (pSeq (a + 1)) := by
        rw [jointAmpObj_apply H (pSeq (a + 1)), ampFactorReal_apply]
        exact (Optimization.Fractional.lt_genFracObj_iff_pos_dinkelbachResidual hM_ne
          (fun v hv ↦ lt_of_lt_of_le zero_lt_one (hb1 v hv).1)).mpr
          (by rw [← jointResidual_apply]; linarith)
      exact lt_of_lt_of_le hstep_lt (hmono (Nat.succ_le_of_lt hab))
    have hinj : Set.InjOn pSeq (Finset.range (S.card + 1) : Set ℕ) := fun a ha b hb hab ↦
      hstrict.injOn ha hb (congrArg (jointAmpObj H) hab)
    have hcard := Finset.card_le_card (s := (Finset.range (S.card + 1)).image pSeq) (t := S)
      fun p hp ↦ by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp; exact hmem k
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard; omega
  have hn_eq : jointAmpObj H (pSeq n) = jointAmpObj H qStar :=
    le_antisymm (hqStar_max _ (hmem n)) (h_at_pred ▸ hmono hn)
  exact ⟨isMaxOn_iff.mpr fun q hq ↦ hn_eq ▸ hqStar_max q (Finset.mem_coe.mp hq),
    hn_eq.trans hqStar_sup⟩

end Algorithm2AndRepair

end Papers.arxiv_2412_15776
