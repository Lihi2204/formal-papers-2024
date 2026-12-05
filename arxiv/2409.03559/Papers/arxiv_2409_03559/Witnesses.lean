module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Vizuete, Julien M. Hendrickx,
   "Nonlinear identifiability of directed acyclic graphs with partial excitation and
   measurement", arXiv:2409.03559, https://arxiv.org/abs/2409.03559. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03559.DAGIdentifiability

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Counterexamples and Identifiability Witnesses on Paper DAGs

This module formalizes all concrete network examples and counterexamples in Section 5 of
`arXiv:2409.03559` (Renato Vizuete and Julien M. Hendrickx, "Nonlinear identifiability of directed
acyclic graphs with partial excitation and measurement"):

1. **Particular-choice unidentifiability witness (`figThreeDAG_ex_particular_choice_witness`)**:
   on the 6-vertex DAG (`fig:DAG_unidentifiable`) with `P = ({0, 1}, {2, 3, 4, 5})`, all
   conditions of `thm_DAG` except `GenericNetworkMatrix` hold (including
   `HasDisjointPathsFromExcited` and `P.numActions = 6`), yet choosing `f 5 4 x = x ^ 3`,
   `f 5 3 x = 2 * x ^ 9`, and `x ^ 3` on all other edges with `m 5 3 = 2` (other delays `1`,
   aligned delays at node `5`) yields an unidentifiable family in `PureNonlinear`, and hence
   `¬ GenericNetworkMatrix`.
2. **Diamond counterexample (`figFiveDiamond_ex_counterexample_witness`)**:
   on the 4-vertex diamond DAG (`fig:DAG_bridge`) with full measurement and source-only excitation
   `P = ({0}, univ)`, any pure-cubic family `f i j x = a i j * x ^ 3` (`a i j ≠ 0`) fails
   identifiability whenever delays along the two paths `0 → 1 → 3` and `0 → 2 → 3` agree, and
   `HasDisjointPathsFromExcited G P` fails at sink `3`.
3. **5-vertex DAG identifiable in `PureNonlinear` (`figSixDAG_identifiable_witness`)**:
   on the 5-vertex DAG (`fig:DAG_unidentifiable_linear`) with `P = ({0, 1}, {2, 3, 4})`
   (`P.numActions = 5`), `f i j x = x ^ 3 + x` has a generic nonlinear network matrix at `vStar = 0`
   (verified across all submatrices via symbolic LGV nonvanishing and exact `ℤ`-minor
   verification) and disjoint paths from `P.excited` to every in-neighborhood, so `thm_DAG`
   establishes `NetworkIdentifiableAt` for every delay assignment `m`.

## Main declarations

* `pureNonlinear_pow_nine`, `figSixDigraph`.
* `figThreeDAG_ex_particular_choice_witness`.
* `figFiveDiamond_ex_counterexample_witness`.
* `figSixDAG_identifiable_witness`.

## Source correspondence

* `arXiv.tex` (`arXiv:2409.03559v1`, Sections 5.2 and 5.3):
  - Fig. 3 (`fig:DAG_unidentifiable`) and Example 1 (`ex:particular_choice`, `arXiv.tex:650-698`):
    `figThreeDAG_ex_particular_choice_witness`.
  - Fig. 5 (`fig:DAG_bridge`) and Example 2 (`ex:counterexample`, `arXiv.tex:720-764`):
    `figFiveDiamond_ex_counterexample_witness`.
  - Fig. 6 (`fig:DAG_unidentifiable_linear`, `arXiv.tex:854-889`):
    `figSixDigraph`, `figSixDAG_identifiable_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation Set
open scoped Matrix

namespace Papers.arxiv_2409_03559

/-! ### 1. Auxiliary `PureNonlinear` Witness -/

section Helpers

private lemma pow_nine_surjective : Function.Surjective (fun x : ℝ ↦ x ^ 9) := by
  intro y
  let M : ℝ := |y| + 1
  have habs : 0 ≤ |y| := abs_nonneg y
  have hle : -M ≤ M := by simp only [M]; linarith
  have hM1 : 1 ≤ M := by simp only [M]; linarith
  have hM3 : M ≤ M ^ 3 := by
    have : M ^ 3 - M = M * (M - 1) * (M + 1) := by ring
    have hp : 0 ≤ M * (M - 1) * (M + 1) := by positivity
    linarith
  have hM9 : M ^ 3 ≤ M ^ 9 := by
    have : M ^ 9 - M ^ 3 = M ^ 3 * (M ^ 6 - 1) := by ring
    have hM6 : 1 ≤ M ^ 6 := one_le_pow₀ hM1
    have hp : 0 ≤ M ^ 3 * (M ^ 6 - 1) := by positivity
    linarith
  have hub : y ≤ M ^ 9 := (le_abs_self y).trans (by linarith)
  have hlb : (-M) ^ 9 ≤ y := by
    have hpow : (-M) ^ 9 = -(M ^ 9) := by ring
    have hy : -|y| ≤ y := neg_abs_le y
    linarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle ((continuous_pow 9).continuousOn) ⟨hlb, hub⟩
  exact ⟨x, hx⟩

/-- Concrete witness: `x ↦ x ^ 9` belongs to `PureNonlinear`. -/
theorem pureNonlinear_pow_nine : PureNonlinear (fun x : ℝ ↦ x ^ 9) := by
  rw [pureNonlinear_iff_not_exists_mul]
  refine ⟨fun _ _ ↦ analyticAt_id.pow 9, by norm_num, ?_, pow_nine_surjective⟩
  rintro ⟨a, ha⟩
  have h1 : (1 : ℝ) ^ 9 = a * 1 := ha 1
  have h2 : (2 : ℝ) ^ 9 = a * 2 := ha 2
  linarith

private lemma mul_pow_nine_surjective {a : ℝ} (ha : a ≠ 0) :
    PureNonlinear (fun x : ℝ ↦ a * x ^ 9) :=
  pureNonlinear_pow_nine.const_mul ha

private lemma arrowWalk_vertices_eq_rec {V : Type*} {Q : V → V → Type*} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (p : TauCeti.ArrowWalk Q a b) :
    TauCeti.ArrowWalk.vertices (ha ▸ hb ▸ p) = TauCeti.ArrowWalk.vertices p := by
  cases ha; cases hb; rfl

end Helpers

/-! ### 2. Example 1 (`fig:DAG_unidentifiable`): Non-Generic Failure Case -/

section ExampleOne

/-- Concrete witness for Example 1 (`fig:DAG_unidentifiable`): on the 6-vertex DAG with edges
`0 → 2`, `0 → 3`, `1 → 2`, `1 → 3`, `2 → 4`, `3 → 5`, `4 → 5` and minimal 6-action pattern
`({0, 1}, {2, 3, 4, 5})`, all hypotheses of `thm_DAG` other than `GenericNetworkMatrix` hold
(including `HasDisjointPathsFromExcited` and aligned delays at `5` when `m 5 3 = 2` and other
delays are `1`), yet the family `f 5 4 x = x ^ 3`, `f 5 3 x = 2 * x ^ 9` (with `x ^ 3` on all other
edges) fails identifiability in `PureNonlinear`, and consequently fails `GenericNetworkMatrix`. -/
theorem figThreeDAG_ex_particular_choice_witness :
    let G : Digraph (Fin 6) :=
      ⟨fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
        (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 5) ∨ (u = 4 ∧ v = 5)⟩
    let P : IdentificationPattern (Fin 6) := ⟨{0, 1}, {2, 3, 4, 5}⟩
    let m : Fin 6 → Fin 6 → ℕ+ := fun i j ↦ if i = 5 ∧ j = 3 then 2 else 1
    let f : Fin 6 → Fin 6 → ℝ → ℝ := fun i j x ↦
      if i = 5 ∧ j = 3 then 2 * x ^ 9 else x ^ 3
    let T : Fin 6 → Fin 6 → ℕ := fun i _ ↦
      if i = 5 then 4 else if i = 4 then 3 else if i = 2 ∨ i = 3 then 2 else 1
    ∃ hG : G.IsAcyclic,
      G.toSimpleGraphInclusive.Connected ∧
      P.numActions = 6 ∧
      Disjoint P.excited P.measured ∧
      (∀ v : Fin 6, G.IsSource v → v ∈ P.excited) ∧
      (∀ v : Fin 6, G.IsSink v → v ∈ P.measured) ∧
      (∀ v : Fin 6, v ∈ P.excited ∨ v ∈ P.measured) ∧
      HasDisjointPathsFromExcited G P ∧
      HasAlignedDelays G m 5 P.excited T ∧
      EdgeInClass G PureNonlinear f ∧
      ¬ NetworkIdentifiableAt hG m P PureNonlinear f ∧
      ¬ NetworkIdentifiable hG m P PureNonlinear ∧
      ¬ GenericNetworkMatrix hG f P.excited := by
  intro G P m f T
  have hG : G.IsAcyclic :=
    Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, by
      rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide⟩
  have h02 : G.Adj 0 2 := Or.inl ⟨rfl, rfl⟩
  have h03 : G.Adj 0 3 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h12 : G.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h13 : G.Adj 1 3 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h24 : G.Adj 2 4 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have h35 : G.Adj 3 5 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  have h45 : G.Adj 4 5 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
  have hconn : G.toSimpleGraphInclusive.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hadj : ∀ a b : Fin 6, G.Adj a b → G.toSimpleGraphInclusive.Reachable a b :=
      fun a b hab ↦ SimpleGraph.Adj.reachable ⟨fun h ↦ hG.isLoopless.not_adj_self a (h ▸ hab),
        Or.inl hab⟩
    have h0 : ∀ w : Fin 6, G.toSimpleGraphInclusive.Reachable 0 w := fun w ↦ by
      fin_cases w
      · exact .refl 0
      · exact (hadj 0 2 h02).trans (hadj 1 2 h12).symm
      · exact hadj 0 2 h02
      · exact hadj 0 3 h03
      · exact (hadj 0 2 h02).trans (hadj 2 4 h24)
      · exact (hadj 0 3 h03).trans (hadj 3 5 h35)
    exact (h0 u).symm.trans (h0 v)
  have hsrc : ∀ v : Fin 6, G.IsSource v → v ∈ P.excited := by
    intro v hv
    fin_cases v
    · decide
    · decide
    · exact absurd h02 (hv 0)
    · exact absurd h03 (hv 0)
    · exact absurd h24 (hv 2)
    · exact absurd h35 (hv 3)
  have hsink : ∀ v : Fin 6, G.IsSink v → v ∈ P.measured := by
    intro v hv
    fin_cases v
    · exact absurd h02 (hv 2)
    · exact absurd h12 (hv 2)
    · exact absurd h24 (hv 4)
    · exact absurd h35 (hv 5)
    · exact absurd h45 (hv 5)
    · decide
  have hcover : ∀ v : Fin 6, v ∈ P.excited ∨ v ∈ P.measured := fun v ↦ by
    fin_cases v <;> simp [P]
  have hdisj : HasDisjointPathsFromExcited G P := by
    intro i
    fin_cases i
    · refine ⟨fun j ↦ False.elim (by have hj := mem_inNeighbors_iff.mp j.2; simp [G] at hj),
        fun j ↦ False.elim (by have hj := mem_inNeighbors_iff.mp j.2; simp [G] at hj),
        fun j₁ _ _ ↦ False.elim (by have hj := mem_inNeighbors_iff.mp j₁.2; simp [G] at hj)⟩
    · refine ⟨fun j ↦ False.elim (by have hj := mem_inNeighbors_iff.mp j.2; simp [G] at hj),
        fun j ↦ False.elim (by have hj := mem_inNeighbors_iff.mp j.2; simp [G] at hj),
        fun j₁ _ _ ↦ False.elim (by have hj := mem_inNeighbors_iff.mp j₁.2; simp [G] at hj)⟩
    · have hmem : ∀ j : ↥(inNeighbors G 2), j.1 ∈ P.excited := fun j ↦ by
        obtain ⟨v, hv⟩ := j; rw [mem_inNeighbors_iff] at hv
        have h01 : v = 0 ∨ v = 1 := by fin_cases v <;> simp_all [G]
        rcases h01 with rfl | rfl <;> simp [P]
      refine ⟨fun j ↦ ⟨j.1, hmem j⟩, fun j ↦ TauCeti.ArrowWalk.nil j.1, fun j₁ j₂ hne ↦ ?_⟩
      dsimp only
      rw [TauCeti.areVertexDisjoint_iff]
      intro v hv₁ hv₂
      rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hv₁ hv₂
      exact hne (Subtype.ext (hv₁.symm.trans hv₂))
    · have hmem : ∀ j : ↥(inNeighbors G 3), j.1 ∈ P.excited := fun j ↦ by
        obtain ⟨v, hv⟩ := j; rw [mem_inNeighbors_iff] at hv
        have h01 : v = 0 ∨ v = 1 := by fin_cases v <;> simp_all [G]
        rcases h01 with rfl | rfl <;> simp [P]
      refine ⟨fun j ↦ ⟨j.1, hmem j⟩, fun j ↦ TauCeti.ArrowWalk.nil j.1, fun j₁ j₂ hne ↦ ?_⟩
      dsimp only
      rw [TauCeti.areVertexDisjoint_iff]
      intro v hv₁ hv₂
      rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hv₁ hv₂
      exact hne (Subtype.ext (hv₁.symm.trans hv₂))
    · have hj2 : ∀ j : ↥(inNeighbors G 4), (2 : Fin 6) = j.1 := fun j ↦ by
        obtain ⟨v, hv⟩ := j; rw [mem_inNeighbors_iff] at hv; fin_cases v <;> simp_all [G]
      refine ⟨fun _ ↦ ⟨0, by simp [P]⟩,
        fun j ↦ TauCeti.ArrowWalk.castTarget (hj2 j) ((TauCeti.ArrowWalk.nil 0).cons ⟨h02⟩),
        fun j₁ j₂ hne ↦ absurd (Subtype.ext ((hj2 j₁).symm.trans (hj2 j₂))) hne⟩
    · let src5 : ↥(inNeighbors G 5) → ↥P.excited := fun j ↦
        if j.1 = 3 then ⟨1, by simp [P]⟩ else ⟨0, by simp [P]⟩
      have h34 : ∀ j : ↥(inNeighbors G 5), j.1 = 3 ∨ j.1 = 4 := fun j ↦ by
        obtain ⟨v, hv⟩ := j; rw [mem_inNeighbors_iff] at hv; fin_cases v <;> simp_all [G]
      let walk5 : ∀ j : ↥(inNeighbors G 5), TauCeti.ArrowWalk G.AdjHom (src5 j).1 j.1 := fun j ↦
        if hj3 : j.1 = 3 then
          have hs : (src5 j).1 = 1 := by simp [src5, hj3]
          hs ▸ hj3 ▸ ((TauCeti.ArrowWalk.nil (1 : Fin 6)).cons ⟨h13⟩)
        else
          have hj4 : j.1 = 4 := (h34 j).resolve_left hj3
          have hs : (src5 j).1 = 0 := by simp [src5, hj3]
          hs ▸ hj4 ▸ (((TauCeti.ArrowWalk.nil (0 : Fin 6)).cons ⟨h02⟩).cons ⟨h24⟩)
      refine ⟨src5, walk5, fun j₁ j₂ hne ↦ ?_⟩
      dsimp only
      rw [TauCeti.areVertexDisjoint_iff]
      intro v hv₁ hv₂
      have hw_eq3 : ∀ (j : ↥(inNeighbors G 5)), j.1 = 3 → (walk5 j).vertices = [1, 3] := by
        intro j h
        dsimp only [walk5]
        split_ifs
        exact (arrowWalk_vertices_eq_rec _ _ _).trans rfl
      have hw_eq4 : ∀ (j : ↥(inNeighbors G 5)), j.1 ≠ 3 → (walk5 j).vertices = [0, 2, 4] := by
        intro j h
        dsimp only [walk5]
        split_ifs with hj3
        · exact False.elim (h hj3)
        · exact (arrowWalk_vertices_eq_rec _ _ _).trans rfl
      by_cases h1 : j₁.1 = 3 <;> by_cases h2 : j₂.1 = 3
      · exact hne (Subtype.ext (h1.trans h2.symm))
      · have hw1 := hw_eq3 j₁ h1
        have hw2 := hw_eq4 j₂ h2
        rw [hw1] at hv₁; rw [hw2] at hv₂
        fin_cases v <;> simp_all
      · have hw1 := hw_eq4 j₁ h1
        have hw2 := hw_eq3 j₂ h2
        rw [hw1] at hv₁; rw [hw2] at hv₂
        fin_cases v <;> simp_all
      · exact hne (Subtype.ext (((h34 j₁).resolve_left h1).trans
          ((h34 j₂).resolve_left h2).symm))
  have halign : HasAlignedDelays G m 5 P.excited T := by
    let φ : Fin 6 → ℕ := fun | 0 | 1 => 0 | 2 | 3 => 1 | 4 => 2 | 5 => 3
    have hφ : ∀ ⦃a b : Fin 6⦄, G.Adj a b → φ b = φ a + (m b a : ℕ) := by
      rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [φ, m]
    have hpot := hasAlignedDelays_of_potential G m φ hφ 5 P.excited
    intro r hr p hp
    have h := hpot r hr p hp
    have hr01 : r = 0 ∨ r = 1 := by simpa [P] using hr
    rcases hr01 with rfl | rfl <;> simpa [φ, T] using h
  have hf : EdgeInClass G PureNonlinear f := by
    intro a b _
    by_cases h53 : a = 5 ∧ b = 3
    · obtain ⟨rfl, rfl⟩ := h53
      simpa [f] using mul_pow_nine_surjective two_ne_zero
    · have hfn : f a b = fun x ↦ x ^ 3 := by ext x; simp [f, h53]
      rw [hfn]; exact pureNonlinear_pow_three
  let f' : Fin 6 → Fin 6 → ℝ → ℝ := fun i j x ↦
    if i = 5 ∧ j = 4 then 2 * x ^ 3 else if i = 5 ∧ j = 3 then x ^ 9 else x ^ 3
  have hf' : EdgeInClass G PureNonlinear f' := by
    intro a b _
    by_cases h54 : a = 5 ∧ b = 4
    · obtain ⟨rfl, rfl⟩ := h54
      simpa [f'] using pureNonlinear_mul_pow_three two_ne_zero
    · by_cases h53 : a = 5 ∧ b = 3
      · obtain ⟨rfl, rfl⟩ := h53
        simpa [f'] using pureNonlinear_pow_nine
      · have hfn : f' a b = fun x ↦ x ^ 3 := by ext x; simp [f', h54, h53]
        rw [hfn]; exact pureNonlinear_pow_three
  have hm_eq : ∀ q ∈ P.measured, ioMap hG m f P.excited q = ioMap hG m f' P.excited q := by
    have hin0 : inNeighbors G 0 = ∅ := by ext x; simp [G]
    have hin1 : inNeighbors G 1 = ∅ := by ext x; simp [G]
    have hin2 : inNeighbors G 2 = {0, 1} := by ext x; fin_cases x <;> simp [G]
    have hin3 : inNeighbors G 3 = {0, 1} := by ext x; fin_cases x <;> simp [G]
    have hin4 : inNeighbors G 4 = {2} := by ext x; fin_cases x <;> simp [G]
    have hin5 : inNeighbors G 5 = {3, 4} := by ext x; fin_cases x <;> simp [G]
    have heval0123 : ∀ u : Fin 6 → ℕ → ℝ, ∀ q : Fin 6, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 →
        ∀ d : ℕ, evalOutput hG m f (excSignal P.excited u) q d =
          evalOutput hG m f' (excSignal P.excited u) q d := by
      intro u q hq d
      refine evalOutput_congr_reach hG m (excSignal P.excited u) q (fun a b haq _ ↦ ?_) d
      have ha5 : a ≠ 5 := by
        intro ha5; subst ha5
        have hnot : ∀ q₀ : Fin 6,
            (q₀ = 0 ∨ q₀ = 1 ∨ q₀ = 2 ∨ q₀ = 3 ∨ q₀ = 4) →
            ¬ Relation.ReflTransGen G.Adj 5 q₀ := by
          intro q₀ hq₀ hr
          cases Relation.ReflTransGen.cases_head hr with
          | inl h => rcases hq₀ with rfl | rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
          | inr h =>
            rcases h with ⟨w, h5w, _⟩
            rcases h5w with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
              exact absurd h (by decide)
        exact hnot q hq haq
      ext x; simp [f, f', ha5]
    intro q _
    funext u
    rcases (by fin_cases q <;> decide : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · simp [ioMap_def, hin0]
    · simp [ioMap_def, hin1]
    · rw [ioMap_def, ioMap_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj01 : j = 0 ∨ j = 1 := by rw [hin2] at hj; simpa using hj
      have hff' : f 2 j = f' 2 j := by ext x; simp [f, f']
      rw [hff', heval0123 u j (hj01.elim Or.inl (Or.inr ∘ Or.inl)) (m 2 j)]
    · rw [ioMap_def, ioMap_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj01 : j = 0 ∨ j = 1 := by rw [hin3] at hj; simpa using hj
      have hff' : f 3 j = f' 3 j := by ext x; simp [f, f']
      rw [hff', heval0123 u j (hj01.elim Or.inl (Or.inr ∘ Or.inl)) (m 3 j)]
    · rw [ioMap_def, ioMap_def, hin4, Finset.sum_singleton, Finset.sum_singleton]
      have hff' : f 4 2 = f' 4 2 := by ext x; simp [f, f']
      rw [hff', heval0123 u 2 (Or.inr (Or.inr (Or.inl rfl))) (m 4 2)]
    · rw [ioMap_def, ioMap_def, hin5, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      have hm53 : (m 5 3 : ℕ) = 2 := by simp [m]
      have hm54 : (m 5 4 : ℕ) = 1 := by simp [m]
      have hev2 (g : Fin 6 → Fin 6 → ℝ → ℝ) (hg20 : g 2 0 = fun x ↦ x ^ 3)
          (hg21 : g 2 1 = fun x ↦ x ^ 3) :
          evalOutput hG m g (excSignal P.excited u) 2 2 =
            (u 0 4) ^ 3 + (u 1 4) ^ 3 := by
        rw [evalOutput_eq, hin2, Finset.sum_pair (by decide),
          excSignal_apply_of_notMem (by decide : (2 : Fin 6) ∉ P.excited), add_zero,
          evalOutput_eq, hin0, Finset.sum_empty, zero_add, excSignal_apply_of_mem (by decide),
          evalOutput_eq, hin1, Finset.sum_empty, zero_add, excSignal_apply_of_mem (by decide)]
        have hm20 : (m 2 0 : ℕ) = 1 := by simp [m]
        have hm21 : (m 2 1 : ℕ) = 1 := by simp [m]
        rw [hm20, hm21, hg20, hg21]
      have hev3 (g : Fin 6 → Fin 6 → ℝ → ℝ) (hg30 : g 3 0 = fun x ↦ x ^ 3)
          (hg31 : g 3 1 = fun x ↦ x ^ 3) :
          evalOutput hG m g (excSignal P.excited u) 3 2 =
            (u 0 4) ^ 3 + (u 1 4) ^ 3 := by
        rw [evalOutput_eq, hin3, Finset.sum_pair (by decide),
          excSignal_apply_of_notMem (by decide : (3 : Fin 6) ∉ P.excited), add_zero,
          evalOutput_eq, hin0, Finset.sum_empty, zero_add, excSignal_apply_of_mem (by decide),
          evalOutput_eq, hin1, Finset.sum_empty, zero_add, excSignal_apply_of_mem (by decide)]
        have hm30 : (m 3 0 : ℕ) = 1 := by simp [m]
        have hm31 : (m 3 1 : ℕ) = 1 := by simp [m]
        rw [hm30, hm31, hg30, hg31]
      have hev4 (g : Fin 6 → Fin 6 → ℝ → ℝ) (hg42 : g 4 2 = fun x ↦ x ^ 3)
          (hg20 : g 2 0 = fun x ↦ x ^ 3) (hg21 : g 2 1 = fun x ↦ x ^ 3) :
          evalOutput hG m g (excSignal P.excited u) 4 1 =
            ((u 0 4) ^ 3 + (u 1 4) ^ 3) ^ 3 := by
        rw [evalOutput_eq, hin4, Finset.sum_singleton,
          excSignal_apply_of_notMem (by decide : (4 : Fin 6) ∉ P.excited), add_zero]
        have hm42 : (m 4 2 : ℕ) = 1 := by simp [m]
        rw [hm42, hev2 g hg20 hg21, hg42]
      rw [hm53, hm54,
        hev3 f (by ext x; simp [f]) (by ext x; simp [f]),
        hev4 f (by ext x; simp [f]) (by ext x; simp [f]) (by ext x; simp [f]),
        hev3 f' (by ext x; simp [f']) (by ext x; simp [f']),
        hev4 f' (by ext x; simp [f']) (by ext x; simp [f']) (by ext x; simp [f'])]
      have hf53 : f 5 3 = fun x ↦ 2 * x ^ 9 := by ext x; simp [f]
      have hf54 : f 5 4 = fun x ↦ x ^ 3 := by ext x; simp [f]
      have hf'53 : f' 5 3 = fun x ↦ x ^ 9 := by ext x; simp [f']
      have hf'54 : f' 5 4 = fun x ↦ 2 * x ^ 3 := by ext x; simp [f']
      rw [hf53, hf54, hf'53, hf'54]
      ring
  have hnotAt : ¬ NetworkIdentifiableAt hG m P PureNonlinear f := by
    intro hid
    rw [networkIdentifiableAt_iff] at hid
    have h54 := congrFun (hid f' hf' hm_eq h45) 1
    dsimp only [f, f'] at h54
    norm_num at h54
  have hnotGen : ¬ GenericNetworkMatrix hG f P.excited :=
    fun hgen ↦ hnotAt (thm_DAG hG m hf hgen hsink hcover hdisj)
  exact ⟨hG, hconn, by decide, by decide, hsrc, hsink, hcover, hdisj, halign, hf, hnotAt,
    fun h ↦ hnotAt (h f hf), hnotGen⟩

end ExampleOne

/-! ### 3. Example 2 (`fig:DAG_bridge`): Failure of Full-Measurement Symmetry -/

section ExampleTwo

/-- Concrete witness for Example 2 (`fig:DAG_bridge`): on the 4-vertex diamond DAG
`0 → 1 → 3`, `0 → 2 → 3` with full measurement and source-only excitation `P = ({0}, univ)` and
aligned path delays `m 3 1 + m 1 0 = m 3 2 + m 2 0`, every pure-cubic family
`f i j x = a i j * x ^ 3` (`a i j ≠ 0`) fails identifiability in `PureNonlinear`, and
`HasDisjointPathsFromExcited G P` fails at sink `3`. -/
theorem figFiveDiamond_ex_counterexample_witness (m : Fin 4 → Fin 4 → ℕ+)
    (hm_align : (m 3 1 : ℕ) + m 1 0 = m 3 2 + m 2 0)
    {a10 a20 a31 a32 : ℝ} (ha10 : a10 ≠ 0) (ha20 : a20 ≠ 0) (ha31 : a31 ≠ 0) (ha32 : a32 ≠ 0) :
    let G : Digraph (Fin 4) :=
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)⟩
    let P : IdentificationPattern (Fin 4) := ⟨{0}, Finset.univ⟩
    let f : Fin 4 → Fin 4 → ℝ → ℝ := fun i j x ↦
      if i = 1 ∧ j = 0 then a10 * x ^ 3
      else if i = 2 ∧ j = 0 then a20 * x ^ 3
      else if i = 3 ∧ j = 1 then a31 * x ^ 3
      else a32 * x ^ 3
    ∃ hG : G.IsAcyclic,
      G.toSimpleGraphInclusive.Connected ∧
      (∀ v : Fin 4, G.IsSource v → v ∈ P.excited) ∧
      (∀ v : Fin 4, G.IsSink v → v ∈ P.measured) ∧
      (∀ v : Fin 4, v ∈ P.excited ∨ v ∈ P.measured) ∧
      ¬ HasDisjointPathsFromExcited G P ∧
      EdgeInClass G PureNonlinear f ∧
      ¬ NetworkIdentifiableAt hG m P PureNonlinear f ∧
      ¬ NetworkIdentifiable hG m P PureNonlinear := by
  intro G P f
  have hG : G.IsAcyclic :=
    Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, by
      rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide⟩
  have h01 : G.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h02 : G.Adj 0 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h13 : G.Adj 1 3 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h23 : G.Adj 2 3 := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hconn : G.toSimpleGraphInclusive.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hadj : ∀ a b : Fin 4, G.Adj a b → G.toSimpleGraphInclusive.Reachable a b :=
      fun a b hab ↦ SimpleGraph.Adj.reachable ⟨fun h ↦ hG.isLoopless.not_adj_self a (h ▸ hab),
        Or.inl hab⟩
    have h0 : ∀ w : Fin 4, G.toSimpleGraphInclusive.Reachable 0 w := fun w ↦ by
      fin_cases w
      · exact .refl 0
      · exact hadj 0 1 h01
      · exact hadj 0 2 h02
      · exact (hadj 0 1 h01).trans (hadj 1 3 h13)
    exact (h0 u).symm.trans (h0 v)
  have hsrc : ∀ v : Fin 4, G.IsSource v → v ∈ P.excited := by
    intro v hv
    fin_cases v
    · decide
    · exact absurd h01 (hv 0)
    · exact absurd h02 (hv 0)
    · exact absurd h13 (hv 1)
  have hnot_disj : ¬ HasDisjointPathsFromExcited G P := by
    intro h
    obtain ⟨src, _, hwalk⟩ := h 3
    let j1 : ↥(inNeighbors G 3) := ⟨1, mem_inNeighbors_iff.mpr h13⟩
    let j2 : ↥(inNeighbors G 3) := ⟨2, mem_inNeighbors_iff.mpr h23⟩
    have h12 : (1 : Fin 4) ≠ 2 := by decide
    have hne : j1 ≠ j2 := fun heq ↦ h12 (congrArg Subtype.val heq)
    have hdisj := hwalk hne
    dsimp only at hdisj
    have hs1 : (src j1).1 = 0 := Finset.mem_singleton.mp (src j1).2
    have hs2 : (src j2).1 = 0 := Finset.mem_singleton.mp (src j2).2
    rw [TauCeti.areVertexDisjoint_iff] at hdisj
    exact hdisj 0 (hs1 ▸ @Quiver.Path.start_mem_vertices _ ⟨G.AdjHom⟩ _ _ _)
      (hs2 ▸ @Quiver.Path.start_mem_vertices _ ⟨G.AdjHom⟩ _ _ _)
  have hf : EdgeInClass G PureNonlinear f := by
    intro a b _
    dsimp only [f]
    split_ifs
    · exact pureNonlinear_mul_pow_three ha10
    · exact pureNonlinear_mul_pow_three ha20
    · exact pureNonlinear_mul_pow_three ha31
    · exact pureNonlinear_mul_pow_three ha32
  let γ : ℝ := if a31 + (a32 / 2) * (a20 / a10) ^ 3 ≠ 0 then a32 / 2 else -a32
  have hγ_ne : γ ≠ 0 := by
    dsimp only [γ]
    split_ifs <;> simp [ha32]
  have ha31'_ne : a31 + γ * (a20 / a10) ^ 3 ≠ 0 := by
    dsimp only [γ]
    split_ifs with h
    · exact h
    · rw [not_ne_iff] at h
      have hratio : (a20 / a10) ^ 3 ≠ 0 := pow_ne_zero 3 (div_ne_zero ha20 ha10)
      intro h0
      have hdiff : (3 / 2 : ℝ) * (a32 * (a20 / a10) ^ 3) = 0 := by linarith
      exact absurd hdiff (mul_ne_zero (by norm_num) (mul_ne_zero ha32 hratio))
  have ha32'_ne : a32 - γ ≠ 0 := by
    dsimp only [γ]
    split_ifs <;> intro h0 <;> apply ha32 <;> linarith
  let f' : Fin 4 → Fin 4 → ℝ → ℝ := fun i j x ↦
    if i = 1 ∧ j = 0 then a10 * x ^ 3
    else if i = 2 ∧ j = 0 then a20 * x ^ 3
    else if i = 3 ∧ j = 1 then (a31 + γ * (a20 / a10) ^ 3) * x ^ 3
    else (a32 - γ) * x ^ 3
  have hf' : EdgeInClass G PureNonlinear f' := by
    intro a b _
    dsimp only [f']
    split_ifs
    · exact pureNonlinear_mul_pow_three ha10
    · exact pureNonlinear_mul_pow_three ha20
    · exact pureNonlinear_mul_pow_three ha31'_ne
    · exact pureNonlinear_mul_pow_three ha32'_ne
  have hm_eq : ∀ q ∈ P.measured, ioMap hG m f P.excited q = ioMap hG m f' P.excited q := by
    have hin0 : inNeighbors G 0 = ∅ := by ext x; simp [G]
    have hin1 : inNeighbors G 1 = {0} := by ext x; fin_cases x <;> simp [G]
    have hin2 : inNeighbors G 2 = {0} := by ext x; fin_cases x <;> simp [G]
    have hin3 : inNeighbors G 3 = {1, 2} := by ext x; fin_cases x <;> simp [G]
    intro q _
    funext u
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by fin_cases q <;> decide
    rcases hq with rfl | rfl | rfl | rfl
    · simp [ioMap_def, hin0]
    · rw [ioMap_def, ioMap_def, hin1, Finset.sum_singleton, Finset.sum_singleton,
        evalOutput_eq, evalOutput_eq, hin0, Finset.sum_empty, zero_add]
      simp [f, f']
    · rw [ioMap_def, ioMap_def, hin2, Finset.sum_singleton, Finset.sum_singleton,
        evalOutput_eq, evalOutput_eq, hin0, Finset.sum_empty, zero_add]
      simp [f, f']
    · rw [ioMap_def, ioMap_def, hin3, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      have hev1 (g : Fin 4 → Fin 4 → ℝ → ℝ) (hg : g 1 0 = fun x ↦ a10 * x ^ 3) (d : ℕ) :
          evalOutput hG m g (excSignal P.excited u) 1 d =
            a10 * (u 0 (d + m 1 0 + 1)) ^ 3 := by
        rw [evalOutput_eq, hin1, Finset.sum_singleton,
          excSignal_apply_of_notMem (by decide : (1 : Fin 4) ∉ P.excited), add_zero,
          evalOutput_eq, hin0, Finset.sum_empty, zero_add, excSignal_apply_of_mem (by decide),
          hg]
      have hev2 (g : Fin 4 → Fin 4 → ℝ → ℝ) (hg : g 2 0 = fun x ↦ a20 * x ^ 3) (d : ℕ) :
          evalOutput hG m g (excSignal P.excited u) 2 d =
            a20 * (u 0 (d + m 2 0 + 1)) ^ 3 := by
        rw [evalOutput_eq, hin2, Finset.sum_singleton,
          excSignal_apply_of_notMem (by decide : (2 : Fin 4) ∉ P.excited), add_zero,
          evalOutput_eq, hin0, Finset.sum_empty, zero_add, excSignal_apply_of_mem (by decide),
          hg]
      have h10f : f 1 0 = fun x ↦ a10 * x ^ 3 := by ext x; simp [f]
      have h20f : f 2 0 = fun x ↦ a20 * x ^ 3 := by ext x; simp [f]
      have h10f' : f' 1 0 = fun x ↦ a10 * x ^ 3 := by ext x; simp [f']
      have h20f' : f' 2 0 = fun x ↦ a20 * x ^ 3 := by ext x; simp [f']
      rw [hev1 f h10f (m 3 1), hev2 f h20f (m 3 2), hev1 f' h10f' (m 3 1), hev2 f' h20f' (m 3 2)]
      have hlag : (m 3 1 : ℕ) + (m 1 0 : ℕ) + 1 = (m 3 2 : ℕ) + (m 2 0 : ℕ) + 1 := by omega
      rw [hlag]
      have h31f : f 3 1 = fun x ↦ a31 * x ^ 3 := by ext x; simp [f]
      have h32f : f 3 2 = fun x ↦ a32 * x ^ 3 := by ext x; simp [f]
      have h31f' : f' 3 1 = fun x ↦ (a31 + γ * (a20 / a10) ^ 3) * x ^ 3 := by ext x; simp [f']
      have h32f' : f' 3 2 = fun x ↦ (a32 - γ) * x ^ 3 := by ext x; simp [f']
      rw [h31f, h32f, h31f', h32f']
      field_simp [ha10]
      ring
  have hnotAt : ¬ NetworkIdentifiableAt hG m P PureNonlinear f := by
    intro hid
    rw [networkIdentifiableAt_iff] at hid
    have h32 := congrFun (hid f' hf' hm_eq h23) 1
    dsimp only [f, f'] at h32
    norm_num at h32
    exact hγ_ne (by linarith)
  exact ⟨hG, hconn, hsrc, fun _ _ ↦ Finset.mem_univ _, fun _ ↦ Or.inr (Finset.mem_univ _),
    hnot_disj, hf, hnotAt, fun h ↦ hnotAt (h f hf)⟩

end ExampleTwo

/-! ### 4. 5-Vertex DAG (`fig:DAG_unidentifiable_linear`) Identifiable via `thm_DAG` -/

section FigSixDAG

/-- The 5-vertex directed acyclic graph (`fig:DAG_unidentifiable_linear`) with arcs `1 → 0`,
`0 → 2`, `1 → 2`, `1 → 3`, `2 → 4`, and `3 → 4`. -/
def figSixDigraph : Digraph (Fin 5) :=
  ⟨fun u v ↦ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
    (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4)⟩

private lemma isAcyclic_figSixDigraph : figSixDigraph.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_equiv_fin.mpr
    ⟨⟨![1, 0, 2, 3, 4], ![1, 0, 2, 3, 4],
      fun i ↦ by fin_cases i <;> rfl,
      fun i ↦ by fin_cases i <;> rfl⟩,
      by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩) <;> decide⟩

private def reach5 : Fin 5 → Fin 5 → Bool
  | 0, 0 | 0, 2 | 0, 4 => true
  | 1, _ => true
  | 2, 2 | 2, 4 => true
  | 3, 3 | 3, 4 => true
  | 4, 4 => true
  | _, _ => false

private lemma reach5_of_reflTransGen {b a : Fin 5}
    (h : Relation.ReflTransGen figSixDigraph.Adj b a) : reach5 b a = true := by
  induction h with
  | refl => fin_cases b <;> rfl
  | @tail c d _ hcd ih =>
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals (fin_cases b <;> simp_all [reach5])

private def figSixNumInvInt : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun
  | 0, 0 | 0, 1 => 1
  | 1, 1 => 1
  | 2, 0 | 2, 2 => 1
  | 2, 1 => 2
  | 3, 1 | 3, 3 => 1
  | 4, 0 | 4, 2 | 4, 3 | 4, 4 => 1
  | 4, 1 => 3
  | _, _ => 0

private def fastDet {R : Type*} [CommRing R] : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) R → R
  | 0, _ => 1
  | n + 1, M => ∑ j : Fin (n + 1), (-1 : R) ^ (j : ℕ) * M 0 j *
      fastDet (M.submatrix Fin.succ j.succAbove)

private lemma fastDet_eq_det {R : Type*} [CommRing R] :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) R), fastDet M = M.det
  | 0, M => by simp [fastDet]
  | n + 1, M => by
    rw [fastDet, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fastDet_eq_det]

private def fig6GoodLists (k : ℕ) (R C : List (Fin 5)) : Bool :=
  if hRC : R.length = k ∧ C.length = k then
    decide (fastDet (figSixNumInvInt.submatrix (fun i : Fin k ↦ R[i.1]'(by omega))
      (fun j : Fin k ↦ C[j.1]'(by omega))) ≠ 0) ||
    !C.sublists.all (fun S ↦ S.length ≤ (R.filter fun a ↦ S.any fun b ↦ reach5 b a).length) ||
    ((4 : Fin 5) ∈ R && (4 : Fin 5) ∉ C && (2 : Fin 5) ∈ R && (3 : Fin 5) ∈ R) ||
    ((4 : Fin 5) ∈ R && (4 : Fin 5) ∉ C && (2 : Fin 5) ∈ R && (3 : Fin 5) ∉ C &&
      ((1 : Fin 5) ∉ C || (1 : Fin 5) ∈ R))
  else true

private lemma fig6_k0 : ((List.finRange 5).sublistsLen 0).all
    (fun R ↦ ((List.finRange 5).sublistsLen 0).all fun C ↦ fig6GoodLists 0 R C) = true := by decide

private lemma fig6_k1 : ((List.finRange 5).sublistsLen 1).all
    (fun R ↦ ((List.finRange 5).sublistsLen 1).all fun C ↦ fig6GoodLists 1 R C) = true := by decide

private lemma fig6_k2 : ((List.finRange 5).sublistsLen 2).all
    (fun R ↦ ((List.finRange 5).sublistsLen 2).all fun C ↦ fig6GoodLists 2 R C) = true := by decide

private lemma fig6_k3 : ((List.finRange 5).sublistsLen 3).all
    (fun R ↦ ((List.finRange 5).sublistsLen 3).all fun C ↦ fig6GoodLists 3 R C) = true := by decide

private lemma fig6_k4 : ((List.finRange 5).sublistsLen 4).all
    (fun R ↦ ((List.finRange 5).sublistsLen 4).all fun C ↦ fig6GoodLists 4 R C) = true := by decide

private lemma fig6_all_k {k : ℕ} (hk : k ≤ 4) {R C : List (Fin 5)}
    (hR : R ∈ (List.finRange 5).sublistsLen k) (hC : C ∈ (List.finRange 5).sublistsLen k) :
    fig6GoodLists k R C = true := by
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp (List.all_eq_true.mp fig6_k0 R hR) C hC
  · exact List.all_eq_true.mp (List.all_eq_true.mp fig6_k1 R hR) C hC
  · exact List.all_eq_true.mp (List.all_eq_true.mp fig6_k2 R hR) C hC
  · exact List.all_eq_true.mp (List.all_eq_true.mp fig6_k3 R hR) C hC
  · exact List.all_eq_true.mp (List.all_eq_true.mp fig6_k4 R hR) C hC

private lemma mem_vertices_two_of_reach_four {b : Fin 5} (hb : b = 0 ∨ b = 2)
    (p : TauCeti.ArrowWalk figSixDigraph.AdjHom b 4) : (2 : Fin 5) ∈ p.vertices := by
  cases p with
  | nil =>
    rcases hb with h0 | h2
    · exact absurd h0 (by decide)
    · exact absurd h2 (by decide)
  | @cons c _ q e =>
    have hc : c = 2 ∨ c = 3 := by
      rcases e.down with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        first | exact absurd h (by decide) | simp
    rcases hc with rfl | rfl
    · change (2 : Fin 5) ∈ (TauCeti.ArrowWalk.cons q e).vertices
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
      exact List.mem_append_left _ (@Quiver.Path.end_mem_vertices _ ⟨figSixDigraph.AdjHom⟩ _ _ q)
    · exfalso
      have hreach : Relation.ReflTransGen figSixDigraph.Adj b 3 :=
        figSixDigraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q⟩
      have hr := reach5_of_reflTransGen hreach
      rcases hb with rfl | rfl <;> simp [reach5] at hr

private lemma mem_two_or_three_of_arrowWalk_four {b : Fin 5} (hb : b ≠ 4)
    (q : TauCeti.ArrowWalk figSixDigraph.AdjHom b 4) :
    (2 : Fin 5) ∈ q.vertices ∨ (3 : Fin 5) ∈ q.vertices := by
  cases q with
  | nil => exact absurd rfl hb
  | @cons c _ q' e =>
    have hc : c = 2 ∨ c = 3 := by
      rcases e.down with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        first | exact absurd h (by decide) | simp
    have hmem : c ∈ (TauCeti.ArrowWalk.cons q' e).vertices := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
      exact List.mem_append_left _ (@Quiver.Path.end_mem_vertices _ ⟨figSixDigraph.AdjHom⟩ _ _ q')
    rcases hc with rfl | rfl
    · exact Or.inl hmem
    · exact Or.inr hmem

private lemma exists_submatrix_det_ne_zero_of_rank' {K m n : Type*} [Field K] [Finite m]
    [Fintype n] (M : Matrix m n K) :
    ∃ (r_idx : Fin M.rank → m) (c_idx : Fin M.rank → n), (M.submatrix r_idx c_idx).det ≠ 0 := by
  cases nonempty_fintype m
  classical
  obtain ⟨κ, r, hr_inj, hr_span, hr_li⟩ := exists_linearIndependent' K M.row
  have : Finite κ := Finite.of_injective r hr_inj
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = M.rank := by
    have h1 := finrank_span_eq_card hr_li
    rw [hr_span, ← Matrix.rank_eq_finrank_span_row] at h1
    exact h1.symm
  let e : Fin M.rank ≃ κ := (Fintype.equivOfCardEq (by simpa [Fintype.card_fin] using hcard)).symm
  let r_idx : Fin M.rank → m := r ∘ e
  have hr_li' : LinearIndependent K (M.submatrix r_idx id).row := by
    have hrow : (M.submatrix r_idx id).row = (M.row ∘ r) ∘ e := rfl
    rw [hrow]; exact hr_li.comp e e.injective
  have hrank_sub : (M.submatrix r_idx id).rank = Fintype.card (Fin M.rank) := hr_li'.rank_matrix
  obtain ⟨c_idx, _, hdet⟩ := Matrix.exists_submatrix_col_det_ne_zero_of_rank_eq_card_rows hrank_sub
  exact ⟨r_idx, c_idx, hdet⟩

private lemma figSixNumInvInt_det_submatrix_ne_zero {k : ℕ} {A' B' : Fin k → Fin 5}
    {σ : Equiv.Perm (Fin k)} (P : TauCeti.PathTuple figSixDigraph.AdjHom B' A' σ)
    (hP : TauCeti.IsNonIntersecting P) :
    (figSixNumInvInt.submatrix A' B').det ≠ 0 := by
  have hBinj : Function.Injective B' := Digraph.injective_left_of_isNonIntersecting hP
  have hAinj : Function.Injective A' := Digraph.injective_right_of_isNonIntersecting hP
  have hk_le : k ≤ 5 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective A' hAinj
  by_cases hk5 : k = 5
  · subst hk5
    let eA : Equiv.Perm (Fin 5) := Equiv.ofBijective A' (Finite.injective_iff_bijective.mp hAinj)
    let eB : Equiv.Perm (Fin 5) := Equiv.ofBijective B' (Finite.injective_iff_bijective.mp hBinj)
    have hsub : figSixNumInvInt.submatrix A' B' =
        (figSixNumInvInt.submatrix eA id).submatrix id eB := rfl
    have hdet1 : figSixNumInvInt.det = 1 := by rw [← fastDet_eq_det]; decide
    rw [hsub, Matrix.det_permute', Matrix.det_permute, hdet1]
    intro h0
    have h1 : ((Equiv.Perm.sign eB : ℤ) * ((Equiv.Perm.sign eA : ℤ) * 1)) = 0 := h0
    have hu : IsUnit ((Equiv.Perm.sign eB : ℤ) * ((Equiv.Perm.sign eA : ℤ) * 1)) :=
      (Equiv.Perm.sign eB).isUnit.mul ((Equiv.Perm.sign eA).isUnit.mul isUnit_one)
    exact absurd (h1 ▸ hu) not_isUnit_zero
  · have hk4 : k ≤ 4 := by omega
    let mask (f : Fin k → Fin 5) : List (Fin 5) :=
      (List.finRange 5).filter (fun x ↦ decide (∃ i, f i = x))
    have hmask_nodup (f : Fin k → Fin 5) : (mask f).Nodup :=
      (List.nodup_finRange 5).filter _
    have hmask_mem (f : Fin k → Fin 5) (x : Fin 5) : x ∈ mask f ↔ ∃ i, f i = x := by
      simp [mask, List.mem_filter]
    have hmask_len (f : Fin k → Fin 5) (hf : Function.Injective f) : (mask f).length = k := by
      have hcard : (mask f).toFinset.card = k := by
        have hfin : (mask f).toFinset = Finset.univ.image f := by
          ext x; simp [hmask_mem f x]
        rw [hfin, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
      rw [← hcard, List.toFinset_card_of_nodup (hmask_nodup f)]
    let R := mask A'
    let C := mask B'
    have hRlen : R.length = k := hmask_len A' hAinj
    have hClen : C.length = k := hmask_len B' hBinj
    have hRsub : R ∈ (List.finRange 5).sublistsLen k :=
      List.mem_sublistsLen.mpr ⟨List.filter_sublist, hRlen⟩
    have hCsub : C ∈ (List.finRange 5).sublistsLen k :=
      List.mem_sublistsLen.mpr ⟨List.filter_sublist, hClen⟩
    have hgood := fig6_all_k hk4 hRsub hCsub
    dsimp only [fig6GoodLists] at hgood
    split_ifs at hgood with hRC
    swap
    · exact False.elim (hRC ⟨hRlen, hClen⟩)
    let A'' : Fin k → Fin 5 := fun i ↦ R[i.1]'(by omega)
    let B'' : Fin k → Fin 5 := fun j ↦ C[j.1]'(by omega)
    have hA''_inj : Function.Injective A'' := fun i₁ i₂ heq ↦
      Fin.ext ((hmask_nodup A').getElem_inj_iff.mp heq)
    have hB''_inj : Function.Injective B'' := fun j₁ j₂ heq ↦
      Fin.ext ((hmask_nodup B').getElem_inj_iff.mp heq)
    have hHall : C.sublists.all
        (fun S ↦ S.length ≤ (R.filter fun a ↦ S.any fun b ↦ reach5 b a).length) = true := by
      rw [List.all_eq_true]
      intro S hSC
      have hSub : S.Sublist C := List.mem_sublists.mp hSC
      have hSsub : S ⊆ C := hSub.subset
      have hSnodup : S.Nodup := hSub.nodup (hmask_nodup B')
      have hSmem : ∀ b ∈ S, ∃ j : Fin k, B' j = b := fun b hb ↦
        (hmask_mem B' b).mp (hSsub hb)
      choose idx hidx using fun b (hb : b ∈ S) ↦ hSmem b hb
      let mapS : Fin S.length → Fin 5 := fun t ↦ A' (σ (idx S[t.1] (List.getElem_mem t.2)))
      have hmapS_inj : Function.Injective mapS := by
        intro t₁ t₂ heq
        have hidx_eq : idx S[t₁.1] (List.getElem_mem t₁.2) = idx S[t₂.1] (List.getElem_mem t₂.2) :=
          σ.injective (hAinj heq)
        have hS_eq : S[t₁.1] = S[t₂.1] := by
          rw [← hidx S[t₁.1] (List.getElem_mem t₁.2),
            ← hidx S[t₂.1] (List.getElem_mem t₂.2), hidx_eq]
        exact Fin.ext (hSnodup.getElem_inj_iff.mp hS_eq)
      have hmapS_mem : ∀ t : Fin S.length,
          mapS t ∈ R.filter fun a ↦ S.any fun b ↦ reach5 b a := by
        intro t
        rw [List.mem_filter]
        refine ⟨(hmask_mem A' _).mpr ⟨_, rfl⟩, List.any_eq_true.mpr ?_⟩
        refine ⟨S[t.1], List.getElem_mem t.2, reach5_of_reflTransGen ?_⟩
        rw [← hidx S[t.1] (List.getElem_mem t.2)]
        exact figSixDigraph.nonempty_arrowWalk_iff_reflTransGen.mp
          ⟨P (idx S[t.1] (List.getElem_mem t.2))⟩
      have hsub_fin : (Finset.univ.image mapS).card ≤
          (R.filter fun a ↦ S.any fun b ↦ reach5 b a).toFinset.card := by
        refine Finset.card_le_card fun a ha ↦ ?_
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ha
        exact List.mem_toFinset.mpr (hmapS_mem t)
      have hle_len := (Finset.card_image_of_injective _ hmapS_inj).symm.trans_le
        (hsub_fin.trans (List.toFinset_card_le _))
      simpa only [Finset.card_univ, Fintype.card_fin, decide_eq_true_eq] using hle_len
    have hnot_b : ¬ ((4 : Fin 5) ∈ R ∧ (4 : Fin 5) ∉ C ∧ (2 : Fin 5) ∈ R ∧ (3 : Fin 5) ∈ R) := by
      rintro ⟨h4R, h4C, h2R, h3R⟩
      obtain ⟨i4, hi4⟩ := (hmask_mem A' 4).mp h4R
      obtain ⟨i2, hi2⟩ := (hmask_mem A' 2).mp h2R
      obtain ⟨i3, hi3⟩ := (hmask_mem A' 3).mp h3R
      let j4 := σ.symm i4
      have h4end : A' (σ j4) = 4 := by simp [j4, hi4]
      have hB4 : B' j4 ≠ 4 := fun h ↦ h4C ((hmask_mem B' 4).mpr ⟨j4, h⟩)
      have h23_mem := mem_two_or_three_of_arrowWalk_four hB4 ((P j4).castTarget h4end)
      rw [TauCeti.ArrowWalk.vertices_castTarget (p := P j4) (h := h4end)] at h23_mem
      rcases h23_mem with hc_mem | hc_mem
      · have hne : j4 ≠ σ.symm i2 := fun h ↦ by
          have := congrArg (fun t ↦ A' (σ t)) h
          simp only [j4, Equiv.apply_symm_apply, hi4, hi2] at this
          exact absurd this (by decide)
        have heq : A' (σ (σ.symm i2)) = 2 := by simp [hi2]
        have h2end : (2 : Fin 5) ∈ (P (σ.symm i2)).vertices :=
          heq ▸ @Quiver.Path.end_mem_vertices _ ⟨figSixDigraph.AdjHom⟩ _ _ (P (σ.symm i2))
        exact TauCeti.areVertexDisjoint_iff.mp (hP hne) 2 hc_mem h2end
      · have hne : j4 ≠ σ.symm i3 := fun h ↦ by
          have := congrArg (fun t ↦ A' (σ t)) h
          simp only [j4, Equiv.apply_symm_apply, hi4, hi3] at this
          exact absurd this (by decide)
        have heq : A' (σ (σ.symm i3)) = 3 := by simp [hi3]
        have h3end : (3 : Fin 5) ∈ (P (σ.symm i3)).vertices :=
          heq ▸ @Quiver.Path.end_mem_vertices _ ⟨figSixDigraph.AdjHom⟩ _ _ (P (σ.symm i3))
        exact TauCeti.areVertexDisjoint_iff.mp (hP hne) 3 hc_mem h3end
    have hnot_c : ¬ ((4 : Fin 5) ∈ R ∧ (4 : Fin 5) ∉ C ∧ (2 : Fin 5) ∈ R ∧ (3 : Fin 5) ∉ C ∧
        ((1 : Fin 5) ∉ C ∨ (1 : Fin 5) ∈ R)) := by
      rintro ⟨h4R, h4C, h2R, h3C, h1⟩
      obtain ⟨i4, hi4⟩ := (hmask_mem A' 4).mp h4R
      obtain ⟨i2, hi2⟩ := (hmask_mem A' 2).mp h2R
      let j4 := σ.symm i4
      have h4end : A' (σ j4) = 4 := by simp [j4, hi4]
      have hne42 : j4 ≠ σ.symm i2 := fun h ↦ by
        have := congrArg (fun t ↦ A' (σ t)) h
        simp only [j4, Equiv.apply_symm_apply, hi4, hi2] at this
        exact absurd this (by decide)
      have hB4_ne1 : B' j4 ≠ 1 := by
        intro hB1
        rcases h1 with h1C | h1R
        · exact h1C ((hmask_mem B' 1).mpr ⟨j4, hB1⟩)
        · obtain ⟨i1, hi1⟩ := (hmask_mem A' 1).mp h1R
          let j1 := σ.symm i1
          have h1end : A' (σ j1) = 1 := by simp [j1, hi1]
          have hB1' : B' j1 = 1 := by
            have hr := reach5_of_reflTransGen
              (figSixDigraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨P j1⟩)
            rw [h1end] at hr
            have hbj1 : B' j1 = 0 ∨ B' j1 = 1 ∨ B' j1 = 2 ∨ B' j1 = 3 ∨ B' j1 = 4 := by
              generalize B' j1 = b
              fin_cases b <;> decide
            rcases hbj1 with h | h | h | h | h <;> simp_all [reach5]
          have hne14 : j1 ≠ j4 := fun h ↦ by
            have := congrArg (fun t ↦ A' (σ t)) h
            rw [h1end, h4end] at this
            exact absurd this (by decide)
          exact hne14 (hBinj (hB1'.trans hB1.symm))
      have hB4_02 : B' j4 = 0 ∨ B' j4 = 2 := by
        have hB4_ne4 : B' j4 ≠ 4 := fun h ↦ h4C ((hmask_mem B' 4).mpr ⟨j4, h⟩)
        have hB4_ne3 : B' j4 ≠ 3 := fun h ↦ h3C ((hmask_mem B' 3).mpr ⟨j4, h⟩)
        have hcases : B' j4 = 0 ∨ B' j4 = 1 ∨ B' j4 = 2 ∨ B' j4 = 3 ∨ B' j4 = 4 := by
          generalize B' j4 = b
          fin_cases b <;> decide
        rcases hcases with h | h | h | h | h
        · exact Or.inl h
        · exact absurd h hB4_ne1
        · exact Or.inr h
        · exact absurd h hB4_ne3
        · exact absurd h hB4_ne4
      have h2mem : (2 : Fin 5) ∈ (P j4).vertices := by
        rw [← TauCeti.ArrowWalk.vertices_castTarget (p := P j4) (h := h4end)]
        exact mem_vertices_two_of_reach_four hB4_02 ((P j4).castTarget h4end)
      have heq : A' (σ (σ.symm i2)) = 2 := by simp [hi2]
      have h2end : (2 : Fin 5) ∈ (P (σ.symm i2)).vertices :=
        heq ▸ @Quiver.Path.end_mem_vertices _ ⟨figSixDigraph.AdjHom⟩ _ _ (P (σ.symm i2))
      exact TauCeti.areVertexDisjoint_iff.mp (hP hne42) 2 h2mem h2end
    have hdet'' : (figSixNumInvInt.submatrix A'' B'').det ≠ 0 := by
      rw [← fastDet_eq_det]
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hgood
      rcases hgood with ((hdet | hHall_false) | ⟨⟨⟨h4R, h4C⟩, h2R⟩, h3R⟩) |
          ⟨⟨⟨⟨h4R, h4C⟩, h2R⟩, h3C⟩, h1⟩
      · exact hdet
      · exact absurd hHall (by simp [hHall_false])
      · exact absurd ⟨h4R, h4C, h2R, h3R⟩ hnot_b
      · exact absurd ⟨h4R, h4C, h2R, h3C, h1⟩ hnot_c
    have hbijA : ∃ τA : Equiv.Perm (Fin k), A' = A'' ∘ τA := by
      have hsurj : ∀ i : Fin k, ∃ j : Fin k, A'' j = A' i := fun i ↦ by
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem ((hmask_mem A' (A' i)).mpr ⟨i, rfl⟩)
        have hlt : idx < k := hRlen ▸ hidx_lt
        exact ⟨⟨idx, hlt⟩, hidx_eq⟩
      choose f hf using hsurj
      have hfinj : Function.Injective f := fun i₁ i₂ h ↦
        hAinj (by rw [← hf i₁, ← hf i₂, h])
      let e : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      exact ⟨e, funext fun i ↦ (hf i).symm⟩
    have hbijB : ∃ τB : Equiv.Perm (Fin k), B' = B'' ∘ τB := by
      have hsurj : ∀ j : Fin k, ∃ i : Fin k, B'' i = B' j := fun j ↦ by
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem ((hmask_mem B' (B' j)).mpr ⟨j, rfl⟩)
        have hlt : idx < k := hClen ▸ hidx_lt
        exact ⟨⟨idx, hlt⟩, hidx_eq⟩
      choose g hg using hsurj
      have hginj : Function.Injective g := fun j₁ j₂ h ↦
        hBinj (by rw [← hg j₁, ← hg j₂, h])
      let e : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
      exact ⟨e, funext fun j ↦ (hg j).symm⟩
    obtain ⟨τA, hτA⟩ := hbijA
    obtain ⟨τB, hτB⟩ := hbijB
    have hsub : figSixNumInvInt.submatrix A' B' =
        ((figSixNumInvInt.submatrix A'' B'').submatrix τA id).submatrix id τB := by
      rw [hτA, hτB]; rfl
    rw [hsub, Matrix.det_permute', Matrix.det_permute]
    intro h0
    have hprod := mul_eq_zero.mp h0
    rcases hprod with h | h
    · simp at h
    · rcases mul_eq_zero.mp h with h' | h'
      · simp at h'
      · exact hdet'' h'

/-- Concrete witness for Fig. 6 (`fig:DAG_unidentifiable_linear`): on the 5-vertex DAG with edges
`1 → 0`, `0 → 2`, `1 → 2`, `1 → 3`, `2 → 4`, `3 → 4` and minimal 5-action pattern
`({0, 1}, {2, 3, 4})`, the edge family `f i j x = x ^ 3 + x` belongs to `PureNonlinear`, has a
generic nonlinear network matrix at `vStar = 0`, and admits vertex-disjoint paths from `{0, 1}`
to every node's in-neighbors, so by `thm_DAG_of_numActions_eq_card` the network is identifiable at
`f` for every delay assignment `m`. -/
theorem figSixDAG_identifiable_witness :
    let G := figSixDigraph
    let P : IdentificationPattern (Fin 5) := ⟨{0, 1}, {2, 3, 4}⟩
    let f : Fin 5 → Fin 5 → ℝ → ℝ := fun _ _ x ↦ x ^ 3 + x
    ∃ hG : G.IsAcyclic,
      G.toSimpleGraphInclusive.Connected ∧
      P.numActions = 5 ∧
      Disjoint P.excited P.measured ∧
      EdgeInClass G PureNonlinear f ∧
      GenericNetworkMatrix hG f P.excited ∧
      HasDisjointPathsFromExcited G P ∧
      ∀ m : Fin 5 → Fin 5 → ℕ+,
        NetworkIdentifiableAt hG m P PureNonlinear f ∧ Disjoint P.excited P.measured := by
  intro G P f
  have hG : G.IsAcyclic := isAcyclic_figSixDigraph
  have h10 : G.Adj 1 0 := Or.inl ⟨rfl, rfl⟩
  have h02 : G.Adj 0 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h12 : G.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h13 : G.Adj 1 3 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h24 : G.Adj 2 4 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have h34 : G.Adj 3 4 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have hconn : G.toSimpleGraphInclusive.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hadj : ∀ a b : Fin 5, G.Adj a b → G.toSimpleGraphInclusive.Reachable a b :=
      fun a b hab ↦ SimpleGraph.Adj.reachable ⟨fun h ↦ hG.isLoopless.not_adj_self a (h ▸ hab),
        Or.inl hab⟩
    have h1 : ∀ w : Fin 5, G.toSimpleGraphInclusive.Reachable 1 w := fun w ↦ by
      fin_cases w
      · exact hadj 1 0 h10
      · exact .refl 1
      · exact hadj 1 2 h12
      · exact hadj 1 3 h13
      · exact (hadj 1 3 h13).trans (hadj 3 4 h34)
    exact (h1 u).symm.trans (h1 v)
  have hf : EdgeInClass G PureNonlinear f := fun _ _ _ ↦ pureNonlinear_pow_three_add_id
  have hgen : GenericNetworkMatrix hG f P.excited := by
    refine ⟨fun _ ↦ 0, fun r c A B ↦ ?_⟩
    have hy0 : ∀ i : Fin 5, steadyState hG f P.excited (fun _ ↦ 0) i = 0 := by
      intro i
      induction i using (wellFounded_transGen_adj hG).induction with
      | h i ih =>
        classical
        rw [steadyState_eq]
        have hsum : ∑ j ∈ inNeighbors G i, f i j (steadyState hG f P.excited (fun _ ↦ 0) j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [ih j (.single (mem_inNeighbors_iff.mp hj))]; simp [f]
        simp [hsum]
    have hderiv0 : deriv (fun x : ℝ ↦ x ^ 3 + x) 0 = 1 := by
      have hd : HasDerivAt (fun x : ℝ ↦ x ^ 3 + x) (3 * (0 : ℝ) ^ 2 + 1) 0 :=
        (hasDerivAt_pow 3 (0 : ℝ)).fun_add (hasDerivAt_id (0 : ℝ))
      rw [hd.deriv]; norm_num
    have hinv : (1 - nonlinearNetworkMatrix hG f P.excited (fun _ ↦ 0))⁻¹ =
        figSixNumInvInt.map (Int.castRingHom ℝ) := by
      classical
      have hJ (i j : Fin 5) :
          nonlinearNetworkMatrix hG f P.excited (fun _ ↦ 0) i j =
            if G.Adj j i then 1 else 0 := by
        rw [nonlinearNetworkMatrix_apply]
        simp [hy0, f, hderiv0]
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_five]
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply, hJ]
      fin_cases i <;> fin_cases j <;> simp [G, figSixDigraph, figSixNumInvInt] <;> norm_num
    refine le_antisymm
      (rank_submatrix_inv_one_sub_nonlinearNetworkMatrix_le_symbolic hG f P.excited (fun _ ↦ 0) A B)
      ?_
    let F_sym := FractionRing (MvPolynomial (Fin 5 × Fin 5) ℝ)
    let T_sym :=
      ((1 - (G.symbolicAdj ℝ)ᵀ)⁻¹).map (algebraMap (MvPolynomial (Fin 5 × Fin 5) ℝ) F_sym)
    obtain ⟨r_idx, c_idx, hdet_sym⟩ := exists_submatrix_det_ne_zero_of_rank' (T_sym.submatrix A B)
    let A' : Fin (T_sym.submatrix A B).rank → Fin 5 := A ∘ r_idx
    let B' : Fin (T_sym.submatrix A B).rank → Fin 5 := B ∘ c_idx
    have hdet_poly : (((1 - (G.symbolicAdj ℝ)ᵀ)⁻¹).submatrix A' B').det ≠ 0 := by
      intro h0; apply hdet_sym
      have hsub : (T_sym.submatrix A B).submatrix r_idx c_idx =
          (((1 - (G.symbolicAdj ℝ)ᵀ)⁻¹).submatrix A' B').map
            (algebraMap (MvPolynomial (Fin 5 × Fin 5) ℝ) F_sym) := rfl
      rw [hsub, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    obtain ⟨σ, P_tup, hP_tup⟩ :=
      (hG.det_submatrix_inv_one_sub_transpose_symbolicAdj_ne_zero_iff ℝ B' A').mp hdet_poly
    have hdet_int : (figSixNumInvInt.submatrix A' B').det ≠ 0 :=
      figSixNumInvInt_det_submatrix_ne_zero P_tup hP_tup
    have hdet_num :
        ((((1 - nonlinearNetworkMatrix hG f P.excited (fun _ ↦ 0))⁻¹).submatrix A B).submatrix
          r_idx c_idx).det ≠ 0 := by
      have hsub_num :
          (((1 - nonlinearNetworkMatrix hG f P.excited (fun _ ↦ 0))⁻¹).submatrix A B).submatrix
            r_idx c_idx = (figSixNumInvInt.submatrix A' B').map (Int.castRingHom ℝ) := by
        rw [hinv]; rfl
      rw [hsub_num, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact Int.cast_ne_zero.mpr hdet_int
    have hrank_sub :
        ((((1 - nonlinearNetworkMatrix hG f P.excited (fun _ ↦ 0))⁻¹).submatrix A B).submatrix
          r_idx c_idx).rank = (T_sym.submatrix A B).rank := by
      simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet_num
    rw [← hrank_sub]
    exact Matrix.rank_submatrix_le _ r_idx c_idx
  have hsink : ∀ v : Fin 5, G.IsSink v → v ∈ P.measured := by
    intro v hv
    fin_cases v
    · exact absurd h02 (hv 2)
    · exact absurd h10 (hv 0)
    · exact absurd h24 (hv 4)
    · exact absurd h34 (hv 4)
    · decide
  have hcover : ∀ v : Fin 5, v ∈ P.excited ∨ v ∈ P.measured := fun v ↦ by
    fin_cases v <;> simp [P]
  have hdisj : HasDisjointPathsFromExcited G P := by
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · have hj1 : ∀ j : ↥(inNeighbors G 0), (1 : Fin 5) = j.1 := fun j ↦ by
        obtain ⟨v, hv⟩ := j; rw [mem_inNeighbors_iff] at hv
        fin_cases v <;> simp_all [G, figSixDigraph]
      refine ⟨fun _ ↦ ⟨1, by simp [P]⟩,
        fun j ↦ TauCeti.ArrowWalk.castTarget (hj1 j) (TauCeti.ArrowWalk.nil 1),
        fun j₁ j₂ hne ↦ absurd (Subtype.ext ((hj1 j₁).symm.trans (hj1 j₂))) hne⟩
    · refine ⟨fun j ↦ False.elim (by
          have hj := mem_inNeighbors_iff.mp j.2; obtain ⟨v, _⟩ := j
          fin_cases v <;> simp_all [G, figSixDigraph]),
        fun j ↦ False.elim (by
          have hj := mem_inNeighbors_iff.mp j.2; obtain ⟨v, _⟩ := j
          fin_cases v <;> simp_all [G, figSixDigraph]),
        fun j₁ _ _ ↦ False.elim (by
          have hj := mem_inNeighbors_iff.mp j₁.2; obtain ⟨v, _⟩ := j₁
          fin_cases v <;> simp_all [G, figSixDigraph])⟩
    · have hmem : ∀ j : ↥(inNeighbors G 2), j.1 ∈ P.excited := fun j ↦ by
        obtain ⟨v, hv⟩ := j; rw [mem_inNeighbors_iff] at hv
        have h01 : v = 0 ∨ v = 1 := by fin_cases v <;> simp_all [G, figSixDigraph]
        rcases h01 with rfl | rfl <;> simp [P]
      refine ⟨fun j ↦ ⟨j.1, hmem j⟩, fun j ↦ TauCeti.ArrowWalk.nil j.1, fun j₁ j₂ hne ↦ ?_⟩
      dsimp only
      rw [TauCeti.areVertexDisjoint_iff]
      intro v hv₁ hv₂
      rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hv₁ hv₂
      exact hne (Subtype.ext (hv₁.symm.trans hv₂))
    · have hj1 : ∀ j : ↥(inNeighbors G 3), (1 : Fin 5) = j.1 := fun j ↦ by
        obtain ⟨v, hv⟩ := j; rw [mem_inNeighbors_iff] at hv
        fin_cases v <;> simp_all [G, figSixDigraph]
      refine ⟨fun _ ↦ ⟨1, by simp [P]⟩,
        fun j ↦ TauCeti.ArrowWalk.castTarget (hj1 j) (TauCeti.ArrowWalk.nil 1),
        fun j₁ j₂ hne ↦ absurd (Subtype.ext ((hj1 j₁).symm.trans (hj1 j₂))) hne⟩
    · let src4 : ↥(inNeighbors G 4) → ↥P.excited := fun j ↦
        if j.1 = 2 then ⟨0, by simp [P]⟩ else ⟨1, by simp [P]⟩
      have h23 : ∀ j : ↥(inNeighbors G 4), j.1 = 2 ∨ j.1 = 3 := fun j ↦ by
        obtain ⟨v, hv⟩ := j; rw [mem_inNeighbors_iff] at hv
        fin_cases v <;> simp_all [G, figSixDigraph]
      let walk4 : ∀ j : ↥(inNeighbors G 4), TauCeti.ArrowWalk G.AdjHom (src4 j).1 j.1 := fun j ↦
        if hj2 : j.1 = 2 then
          have hs : (src4 j).1 = 0 := by simp [src4, hj2]
          hs ▸ hj2 ▸ ((TauCeti.ArrowWalk.nil (0 : Fin 5)).cons ⟨h02⟩)
        else
          have hj3 : j.1 = 3 := (h23 j).resolve_left hj2
          have hs : (src4 j).1 = 1 := by simp [src4, hj2]
          hs ▸ hj3 ▸ ((TauCeti.ArrowWalk.nil (1 : Fin 5)).cons ⟨h13⟩)
      refine ⟨src4, walk4, fun j₁ j₂ hne ↦ ?_⟩
      dsimp only
      rw [TauCeti.areVertexDisjoint_iff]
      intro v hv₁ hv₂
      have hw_eq2 : ∀ (j : ↥(inNeighbors G 4)), j.1 = 2 → (walk4 j).vertices = [0, 2] := by
        intro j h
        dsimp only [walk4]
        split_ifs
        exact (arrowWalk_vertices_eq_rec _ _ _).trans rfl
      have hw_eq3 : ∀ (j : ↥(inNeighbors G 4)), j.1 ≠ 2 → (walk4 j).vertices = [1, 3] := by
        intro j h
        dsimp only [walk4]
        split_ifs with hj2
        · exact False.elim (h hj2)
        · exact (arrowWalk_vertices_eq_rec _ _ _).trans rfl
      by_cases h1 : j₁.1 = 2 <;> by_cases h2 : j₂.1 = 2
      · exact hne (Subtype.ext (h1.trans h2.symm))
      · have hw1 := hw_eq2 j₁ h1
        have hw2 := hw_eq3 j₂ h2
        rw [hw1] at hv₁; rw [hw2] at hv₂
        fin_cases v <;> simp_all
      · have hw1 := hw_eq3 j₁ h1
        have hw2 := hw_eq2 j₂ h2
        rw [hw1] at hv₁; rw [hw2] at hv₂
        fin_cases v <;> simp_all
      · exact hne (Subtype.ext (((h23 j₁).resolve_left h1).trans
          ((h23 j₂).resolve_left h2).symm))
  have hnum : P.numActions = Fintype.card (Fin 5) := by decide
  exact ⟨hG, hconn, by decide, by decide, hf, hgen, hdisj, fun m ↦
    thm_DAG_of_numActions_eq_card hG m hf hgen hsink hcover hdisj hnum⟩

end FigSixDAG

end Papers.arxiv_2409_03559
