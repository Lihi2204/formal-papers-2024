module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Maarten De Boeck, Francesco
   Pavese, Andrea Švob, "q-Analogs of divisible design graphs and Deza graphs",
   arXiv:2405.13230, https://arxiv.org/abs/2405.13230v3, DOI:
   https://doi.org/10.1016/j.jcta.2025.106047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13230.HyperplaneConfig

import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Example `\label{badex}`: The Bad Hyperplane Configuration in $\mathrm{PG}(4, 2)$

Formalization of Example `\label{badex}` (`main.tex` lines 622–632)
and the three distinguishing solids of Remark `\label{prop-badex}` (lines 634–635) of Crnković,
De Boeck, Pavese, and Švob, *$q$-Analogs of divisible design graphs and Deza graphs*
(`arXiv:2405.13230`), under standard Lean axioms (`{propext, Classical.choice, Quot.sound}`).

## Main declarations

- `badexP1`–`badexP7`, `badexQ`, `badexLines`, `badexEll`, `badexGamma`, `badexM`.
- `isSubspaceGraph_badexLines`, `ncard_badexQ`, `ncard_badexLines`,
  `ncard_badexLines_through_eq_three_of_mem_badexQ`,
  `ncard_badexLines_through_eq_one_of_notMem_badexQ`, `finrank_badexEll_and_vertices`,
  `finrank_badexGamma_and_mem`, `badexEll_inf_badexGamma`, `badexM_props`,
  `badexLines_thirteen_two_partition`.
- `stabilizerGL_badexLines_nonempty_mulEquiv_perm`, `natCard_stabilizerGL_badexLines`,
  `stabilizerPGL_badexLines_nonempty_mulEquiv_perm`, `natCard_stabilizerPGL_badexLines`.
- `badexSolid1`, `badexSolid2`, `badexSolid3`, `badexSolid_characterization`,
  `badexSolid_stabilizerGL_action`.
-/

public section

namespace Papers.arxiv_2405_13230

open PaperLib.SubspaceGraph
open scoped Matrix

section ExampleBadex

private def vP1 : Fin 5 → ZMod 2 := ![(1 : ZMod 2), 0, 0, 0, 0]
private def vP2 : Fin 5 → ZMod 2 := ![(0 : ZMod 2), 1, 0, 0, 0]
private def vP3 : Fin 5 → ZMod 2 := ![(0 : ZMod 2), 0, 1, 0, 0]
private def vP4 : Fin 5 → ZMod 2 := ![(0 : ZMod 2), 0, 0, 1, 0]
private def vP5 : Fin 5 → ZMod 2 := ![(0 : ZMod 2), 0, 0, 0, 1]
private def vP6 : Fin 5 → ZMod 2 := ![(1 : ZMod 2), 1, 0, 0, 1]
private def vP7 : Fin 5 → ZMod 2 := ![(0 : ZMod 2), 0, 1, 1, 0]

/-- First basis point $P_1 = e_0$ of Example `\ref{badex}` in $\mathrm{PG}(4, 2)$. -/
noncomputable def badexP1 : Vertex (ZMod 2) (Fin 5 → ZMod 2) :=
  lineVertex (ZMod 2) (by decide : vP1 ≠ 0)
/-- Second basis point $P_2 = e_1$ of Example `\ref{badex}` in $\mathrm{PG}(4, 2)$. -/
noncomputable def badexP2 : Vertex (ZMod 2) (Fin 5 → ZMod 2) :=
  lineVertex (ZMod 2) (by decide : vP2 ≠ 0)
/-- Third basis point $P_3 = e_2$ of Example `\ref{badex}` in $\mathrm{PG}(4, 2)$. -/
noncomputable def badexP3 : Vertex (ZMod 2) (Fin 5 → ZMod 2) :=
  lineVertex (ZMod 2) (by decide : vP3 ≠ 0)
/-- Fourth basis point $P_4 = e_3$ of Example `\ref{badex}` in $\mathrm{PG}(4, 2)$. -/
noncomputable def badexP4 : Vertex (ZMod 2) (Fin 5 → ZMod 2) :=
  lineVertex (ZMod 2) (by decide : vP4 ≠ 0)
/-- Fifth basis point $P_5 = e_4$ of Example `\ref{badex}` in $\mathrm{PG}(4, 2)$. -/
noncomputable def badexP5 : Vertex (ZMod 2) (Fin 5 → ZMod 2) :=
  lineVertex (ZMod 2) (by decide : vP5 ≠ 0)
/-- Point $P_6 = P_1 + P_2 + P_5$ of Example `\ref{badex}` in $\mathrm{PG}(4, 2)$. -/
noncomputable def badexP6 : Vertex (ZMod 2) (Fin 5 → ZMod 2) :=
  lineVertex (ZMod 2) (by decide : vP6 ≠ 0)
/-- Point $P_7 = P_3 + P_4$ of Example `\ref{badex}` in $\mathrm{PG}(4, 2)$. -/
noncomputable def badexP7 : Vertex (ZMod 2) (Fin 5 → ZMod 2) :=
  lineVertex (ZMod 2) (by decide : vP7 ≠ 0)

lemma badexP1_def : badexP1 =
    lineVertex (ZMod 2) (by decide : (![(1 : ZMod 2), 0, 0, 0, 0] : Fin 5 → ZMod 2) ≠ 0) :=
  by unfold badexP1; rfl
lemma badexP2_def : badexP2 =
    lineVertex (ZMod 2) (by decide : (![(0 : ZMod 2), 1, 0, 0, 0] : Fin 5 → ZMod 2) ≠ 0) :=
  by unfold badexP2; rfl
lemma badexP3_def : badexP3 =
    lineVertex (ZMod 2) (by decide : (![(0 : ZMod 2), 0, 1, 0, 0] : Fin 5 → ZMod 2) ≠ 0) :=
  by unfold badexP3; rfl
lemma badexP4_def : badexP4 =
    lineVertex (ZMod 2) (by decide : (![(0 : ZMod 2), 0, 0, 1, 0] : Fin 5 → ZMod 2) ≠ 0) :=
  by unfold badexP4; rfl
lemma badexP5_def : badexP5 =
    lineVertex (ZMod 2) (by decide : (![(0 : ZMod 2), 0, 0, 0, 1] : Fin 5 → ZMod 2) ≠ 0) :=
  by unfold badexP5; rfl
lemma badexP6_def : badexP6 =
    lineVertex (ZMod 2) (by decide : (![(1 : ZMod 2), 1, 0, 0, 1] : Fin 5 → ZMod 2) ≠ 0) :=
  by unfold badexP6; rfl
lemma badexP7_def : badexP7 =
    lineVertex (ZMod 2) (by decide : (![(0 : ZMod 2), 0, 1, 1, 0] : Fin 5 → ZMod 2) ≠ 0) :=
  by unfold badexP7; rfl

@[simp, grind =] lemma coe_badexP1 :
    (badexP1 : Submodule (ZMod 2) (Fin 5 → ZMod 2)) = (ZMod 2) ∙ ![1, 0, 0, 0, 0] := by
  rw [badexP1_def, coe_lineVertex]
@[simp, grind =] lemma coe_badexP2 :
    (badexP2 : Submodule (ZMod 2) (Fin 5 → ZMod 2)) = (ZMod 2) ∙ ![0, 1, 0, 0, 0] := by
  rw [badexP2_def, coe_lineVertex]
@[simp, grind =] lemma coe_badexP3 :
    (badexP3 : Submodule (ZMod 2) (Fin 5 → ZMod 2)) = (ZMod 2) ∙ ![0, 0, 1, 0, 0] := by
  rw [badexP3_def, coe_lineVertex]
@[simp, grind =] lemma coe_badexP4 :
    (badexP4 : Submodule (ZMod 2) (Fin 5 → ZMod 2)) = (ZMod 2) ∙ ![0, 0, 0, 1, 0] := by
  rw [badexP4_def, coe_lineVertex]
@[simp, grind =] lemma coe_badexP5 :
    (badexP5 : Submodule (ZMod 2) (Fin 5 → ZMod 2)) = (ZMod 2) ∙ ![0, 0, 0, 0, 1] := by
  rw [badexP5_def, coe_lineVertex]
@[simp, grind =] lemma coe_badexP6 :
    (badexP6 : Submodule (ZMod 2) (Fin 5 → ZMod 2)) = (ZMod 2) ∙ ![1, 1, 0, 0, 1] := by
  rw [badexP6_def, coe_lineVertex]
@[simp, grind =] lemma coe_badexP7 :
    (badexP7 : Submodule (ZMod 2) (Fin 5 → ZMod 2)) = (ZMod 2) ∙ ![0, 0, 1, 1, 0] := by
  rw [badexP7_def, coe_lineVertex]

/-- The $7$-point set $\mathcal{Q} = \{P_1, \dots, P_7\}$ of Example `\ref{badex}`. -/
noncomputable def badexQ : Set (Vertex (ZMod 2) (Fin 5 → ZMod 2)) :=
  {badexP1, badexP2, badexP3, badexP4, badexP5, badexP6, badexP7}

lemma badexQ_def :
    badexQ = {badexP1, badexP2, badexP3, badexP4, badexP5, badexP6, badexP7} := by
  unfold badexQ; rfl

@[simp, grind =] lemma mem_badexQ_iff {P : Vertex (ZMod 2) (Fin 5 → ZMod 2)} :
    P ∈ badexQ ↔ P = badexP1 ∨ P = badexP2 ∨ P = badexP3 ∨ P = badexP4 ∨
      P = badexP5 ∨ P = badexP6 ∨ P = badexP7 := by
  rw [badexQ_def]; rfl

private def lineOfBits (a b : Fin 32) : Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
  Submodule.span (ZMod 2) {vec5Equiv.symm a, vec5Equiv.symm b}

private lemma lineOfBits_def (a b : Fin 32) :
    lineOfBits a b = Submodule.span (ZMod 2) {vec5Equiv.symm a, vec5Equiv.symm b} := rfl

private def badexLinePairs : List (Fin 32 × Fin 32) :=
  [(1, 2), (2, 4), (4, 8), (8, 16), (16, 1), (1, 19), (19, 12),
   (2, 5), (4, 10), (12, 23), (8, 20), (16, 9), (19, 13), (11, 22), (21, 26)]

private def bitInLine (k : Fin 32) (p : Fin 32 × Fin 32) : Bool :=
  k == p.1 || k == p.2 || k == bitAdd5 p.1 p.2

/-- The $15$-line set $\mathcal{R}$ of Example `\ref{badex}` in $\mathrm{PG}(4, 2)$. -/
def badexLines : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)) :=
  { Submodule.span (ZMod 2) {![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0]},
    Submodule.span (ZMod 2) {![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0]},
    Submodule.span (ZMod 2) {![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0]},
    Submodule.span (ZMod 2) {![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]},
    Submodule.span (ZMod 2) {![0, 0, 0, 0, 1], ![1, 0, 0, 0, 0]},
    Submodule.span (ZMod 2) {![1, 0, 0, 0, 0], ![1, 1, 0, 0, 1]},
    Submodule.span (ZMod 2) {![1, 1, 0, 0, 1], ![0, 0, 1, 1, 0]},
    Submodule.span (ZMod 2) {![0, 1, 0, 0, 0], ![1, 0, 1, 0, 0]},
    Submodule.span (ZMod 2) {![0, 0, 1, 0, 0], ![0, 1, 0, 1, 0]},
    Submodule.span (ZMod 2) {![0, 0, 1, 1, 0], ![1, 1, 1, 0, 1]},
    Submodule.span (ZMod 2) {![0, 0, 0, 1, 0], ![0, 0, 1, 0, 1]},
    Submodule.span (ZMod 2) {![0, 0, 0, 0, 1], ![1, 0, 0, 1, 0]},
    Submodule.span (ZMod 2) {![1, 1, 0, 0, 1], ![1, 0, 1, 1, 0]},
    Submodule.span (ZMod 2) {![1, 1, 0, 1, 0], ![0, 1, 1, 0, 1]},
    Submodule.span (ZMod 2) {![1, 0, 1, 0, 1], ![0, 1, 0, 1, 1]} }

lemma badexLines_def :
    badexLines =
      { Submodule.span (ZMod 2) {![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0]},
        Submodule.span (ZMod 2) {![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0]},
        Submodule.span (ZMod 2) {![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0]},
        Submodule.span (ZMod 2) {![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]},
        Submodule.span (ZMod 2) {![0, 0, 0, 0, 1], ![1, 0, 0, 0, 0]},
        Submodule.span (ZMod 2) {![1, 0, 0, 0, 0], ![1, 1, 0, 0, 1]},
        Submodule.span (ZMod 2) {![1, 1, 0, 0, 1], ![0, 0, 1, 1, 0]},
        Submodule.span (ZMod 2) {![0, 1, 0, 0, 0], ![1, 0, 1, 0, 0]},
        Submodule.span (ZMod 2) {![0, 0, 1, 0, 0], ![0, 1, 0, 1, 0]},
        Submodule.span (ZMod 2) {![0, 0, 1, 1, 0], ![1, 1, 1, 0, 1]},
        Submodule.span (ZMod 2) {![0, 0, 0, 1, 0], ![0, 0, 1, 0, 1]},
        Submodule.span (ZMod 2) {![0, 0, 0, 0, 1], ![1, 0, 0, 1, 0]},
        Submodule.span (ZMod 2) {![1, 1, 0, 0, 1], ![1, 0, 1, 1, 0]},
        Submodule.span (ZMod 2) {![1, 1, 0, 1, 0], ![0, 1, 1, 0, 1]},
        Submodule.span (ZMod 2) {![1, 0, 1, 0, 1], ![0, 1, 0, 1, 1]} } := by
  unfold badexLines; rfl

@[simp, grind =] lemma mem_badexLines_iff {e : Submodule (ZMod 2) (Fin 5 → ZMod 2)} :
    e ∈ badexLines ↔
      e = Submodule.span (ZMod 2) {![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0]} ∨
      e = Submodule.span (ZMod 2) {![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0]} ∨
      e = Submodule.span (ZMod 2) {![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0]} ∨
      e = Submodule.span (ZMod 2) {![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]} ∨
      e = Submodule.span (ZMod 2) {![0, 0, 0, 0, 1], ![1, 0, 0, 0, 0]} ∨
      e = Submodule.span (ZMod 2) {![1, 0, 0, 0, 0], ![1, 1, 0, 0, 1]} ∨
      e = Submodule.span (ZMod 2) {![1, 1, 0, 0, 1], ![0, 0, 1, 1, 0]} ∨
      e = Submodule.span (ZMod 2) {![0, 1, 0, 0, 0], ![1, 0, 1, 0, 0]} ∨
      e = Submodule.span (ZMod 2) {![0, 0, 1, 0, 0], ![0, 1, 0, 1, 0]} ∨
      e = Submodule.span (ZMod 2) {![0, 0, 1, 1, 0], ![1, 1, 1, 0, 1]} ∨
      e = Submodule.span (ZMod 2) {![0, 0, 0, 1, 0], ![0, 0, 1, 0, 1]} ∨
      e = Submodule.span (ZMod 2) {![0, 0, 0, 0, 1], ![1, 0, 0, 1, 0]} ∨
      e = Submodule.span (ZMod 2) {![1, 1, 0, 0, 1], ![1, 0, 1, 1, 0]} ∨
      e = Submodule.span (ZMod 2) {![1, 1, 0, 1, 0], ![0, 1, 1, 0, 1]} ∨
      e = Submodule.span (ZMod 2) {![1, 0, 1, 0, 1], ![0, 1, 0, 1, 1]} := by
  rw [badexLines_def]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma symm_bit_eq {k : Fin 32} {v : Fin 5 → ZMod 2} (h : vec5Equiv v = k) :
    vec5Equiv.symm k = v := h ▸ vec5Equiv.symm_apply_apply v

private lemma badexLines_eq_image :
    badexLines = (fun p : Fin 32 × Fin 32 ↦ lineOfBits p.1 p.2) '' {p | p ∈ badexLinePairs} := by
  rw [badexLines_def]; ext e
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq,
    badexLinePairs, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, lineOfBits_def,
    symm_bit_eq (by decide : vec5Equiv ![(1 : ZMod 2), 0, 0, 0, 0] = 1),
    symm_bit_eq (by decide : vec5Equiv ![(0 : ZMod 2), 1, 0, 0, 0] = 2),
    symm_bit_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 1, 0, 0] = 4),
    symm_bit_eq (by decide : vec5Equiv ![(1 : ZMod 2), 0, 1, 0, 0] = 5),
    symm_bit_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 0, 1, 0] = 8),
    symm_bit_eq (by decide : vec5Equiv ![(1 : ZMod 2), 0, 0, 1, 0] = 9),
    symm_bit_eq (by decide : vec5Equiv ![(0 : ZMod 2), 1, 0, 1, 0] = 10),
    symm_bit_eq (by decide : vec5Equiv ![(1 : ZMod 2), 1, 0, 1, 0] = 11),
    symm_bit_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 1, 1, 0] = 12),
    symm_bit_eq (by decide : vec5Equiv ![(1 : ZMod 2), 0, 1, 1, 0] = 13),
    symm_bit_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 0, 0, 1] = 16),
    symm_bit_eq (by decide : vec5Equiv ![(1 : ZMod 2), 1, 0, 0, 1] = 19),
    symm_bit_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 1, 0, 1] = 20),
    symm_bit_eq (by decide : vec5Equiv ![(1 : ZMod 2), 0, 1, 0, 1] = 21),
    symm_bit_eq (by decide : vec5Equiv ![(0 : ZMod 2), 1, 1, 0, 1] = 22),
    symm_bit_eq (by decide : vec5Equiv ![(1 : ZMod 2), 1, 1, 0, 1] = 23),
    symm_bit_eq (by decide : vec5Equiv ![(0 : ZMod 2), 1, 0, 1, 1] = 26), eq_comm (a := e)]

/-- The line $\ell = P_3 P_4$ containing $\{P_3, P_4, P_7\}$ in Example `\ref{badex}`. -/
noncomputable def badexEll : Submodule (ZMod 2) (Fin 5 → ZMod 2) := badexP3.1 ⊔ badexP4.1

lemma badexEll_def : badexEll = badexP3.1 ⊔ badexP4.1 := by unfold badexEll; rfl

@[simp, grind =] lemma mem_badexEll_iff {v : Fin 5 → ZMod 2} :
    v ∈ badexEll ↔ v = 0 ∨ v = ![0, 0, 1, 0, 0] ∨ v = ![0, 0, 0, 1, 0] ∨
      v = ![0, 0, 1, 1, 0] := by
  rw [badexEll_def, coe_badexP3, coe_badexP4, ← Submodule.span_union, Set.singleton_union,
    mem_span_pair_zmod_two, show (![(0 : ZMod 2), 0, 1, 0, 0] + ![0, 0, 0, 1, 0]) =
      ![0, 0, 1, 1, 0] by decide]

/-- The plane $\gamma = \langle P_1, P_2, P_5 \rangle$ containing $\{P_1, P_2, P_5, P_6\}$ in
Example `\ref{badex}`. -/
noncomputable def badexGamma : Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
  badexP1.1 ⊔ badexP2.1 ⊔ badexP5.1

lemma badexGamma_def : badexGamma = badexP1.1 ⊔ badexP2.1 ⊔ badexP5.1 := by
  unfold badexGamma; rfl

@[simp, grind =] lemma mem_badexGamma_iff {v : Fin 5 → ZMod 2} :
    v ∈ badexGamma ↔ v 2 = 0 ∧ v 3 = 0 := by
  rw [badexGamma_def, coe_badexP1, coe_badexP2, coe_badexP5]
  refine ⟨fun hv ↦ ?_, fun ⟨h2, h3⟩ ↦ ?_⟩
  · rw [Submodule.mem_sup] at hv; obtain ⟨w, hw, z, hz, rfl⟩ := hv
    rw [← Submodule.span_union, Set.singleton_union, mem_span_pair_zmod_two] at hw
    rw [mem_span_singleton_zmod_two] at hz
    rcases hw with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl <;> decide
  · have hv : v = v 0 • ![(1 : ZMod 2), 0, 0, 0, 0] + v 1 • ![0, 1, 0, 0, 0] +
        v 4 • ![0, 0, 0, 0, 1] := by ext i; fin_cases i <;> simp [h2, h3]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))

/-- The complement line $m$ of $\{P_1, P_2, P_5, P_6\}$ in $\gamma$ (spanned by $P_1+P_2$ and
$P_1+P_5$, noting $P_5 + P_6 = P_1 + P_2$). -/
def badexM : Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
  Submodule.span (ZMod 2) {![(1 : ZMod 2), 1, 0, 0, 0], ![(1 : ZMod 2), 0, 0, 0, 1]}

lemma badexM_def :
    badexM = Submodule.span (ZMod 2) {![(1 : ZMod 2), 1, 0, 0, 0], ![(1 : ZMod 2), 0, 0, 0, 1]} :=
  by unfold badexM; rfl

@[simp, grind =] lemma mem_badexM_iff {v : Fin 5 → ZMod 2} :
    v ∈ badexM ↔ v = 0 ∨ v = ![1, 1, 0, 0, 0] ∨ v = ![1, 0, 0, 0, 1] ∨
      v = ![0, 1, 0, 0, 1] := by
  rw [badexM_def, mem_span_pair_zmod_two,
    show (![(1 : ZMod 2), 1, 0, 0, 0] + ![1, 0, 0, 0, 1]) = ![0, 1, 0, 0, 1] by decide]

private noncomputable def bitOfVtx (P : Vertex (ZMod 2) (Fin 5 → ZMod 2)) : Fin 32 :=
  vec5Equiv (nonzeroVec5EquivVertex.symm P).1

private lemma bitOfVtx_ne_zero (P : Vertex (ZMod 2) (Fin 5 → ZMod 2)) : bitOfVtx P ≠ 0 := fun h ↦
  (nonzeroVec5EquivVertex.symm P).2 ((vec5Equiv_eq_zero_iff _).mp h)

private lemma bitOfVtx_injective : Function.Injective bitOfVtx := fun _ _ h ↦
  nonzeroVec5_inj (vec5Equiv.injective h)

private lemma bitOfVtx_lineVertex {v : Fin 5 → ZMod 2} (hv : v ≠ 0) :
    bitOfVtx (lineVertex (ZMod 2) hv) = vec5Equiv v := by
  simp [bitOfVtx, nonzeroVec5EquivVertex_symm_lineVertex hv]

private lemma symm_bit_ne_zero {a : Fin 32} (ha : a ≠ 0) : vec5Equiv.symm a ≠ 0 := fun h ↦
  ha ((vec5Equiv.apply_symm_apply a).symm.trans ((congrArg vec5Equiv h).trans vec5Equiv_zero))

private lemma lineOfBits_finrank {a b : Fin 32} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    Module.finrank (ZMod 2) (lineOfBits a b) = 2 := by
  have ha' := symm_bit_ne_zero ha; have hb' := symm_bit_ne_zero hb
  have hne : lineVertex (ZMod 2) ha' ≠ lineVertex (ZMod 2) hb' := fun h ↦ hab (by
    have h' := congrArg vec5Equiv ((lineVertex_eq_iff_zmod_two ha' hb').mp h)
    rwa [vec5Equiv.apply_symm_apply, vec5Equiv.apply_symm_apply] at h')
  rw [lineOfBits_def, ← span_pair_eq_sup_zmod_two ha' hb']; exact finrank_sup_vertex hne

private lemma le_lineOfBits_iff {P : Vertex (ZMod 2) (Fin 5 → ZMod 2)} {a b : Fin 32} :
    P.1 ≤ lineOfBits a b ↔ bitInLine (bitOfVtx P) (a, b) = true := by
  rw [vertex_le_iff_nonzeroVec5_mem, lineOfBits_def, mem_span_pair_zmod_two]
  have h0 : (nonzeroVec5EquivVertex.symm P).1 ≠ 0 := (nonzeroVec5EquivVertex.symm P).2
  have hadd : vec5Equiv.symm a + vec5Equiv.symm b = vec5Equiv.symm (bitAdd5 a b) :=
    vec5Equiv.injective (by simp)
  rw [hadd]; simp only [bitInLine, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro (h | h | h | h)
    · exact absurd h h0
    · left; left; rw [bitOfVtx]; simpa using congrArg vec5Equiv h
    · left; right; rw [bitOfVtx]; simpa using congrArg vec5Equiv h
    · right; rw [bitOfVtx]; simpa using congrArg vec5Equiv h
  · rintro ((h | h) | h)
    · right; left; exact vec5Equiv.injective (by rw [vec5Equiv.apply_symm_apply]; exact h)
    · right; right; left; exact vec5Equiv.injective (by rw [vec5Equiv.apply_symm_apply]; exact h)
    · right; right; right
      exact vec5Equiv.injective (by rw [vec5Equiv.apply_symm_apply]; exact h)

private lemma ncard_vtx_of_bitPred (p : Vertex (ZMod 2) (Fin 5 → ZMod 2) → Prop)
    (f : Fin 32 → Bool) (hf : ∀ P, p P ↔ f (bitOfVtx P) = true) :
    ({P | p P}).ncard = ((List.finRange 32).filter (fun k ↦ k != 0 && f k)).length := by
  let L := (List.finRange 32).filter (fun k ↦ k != 0 && f k)
  rw [← Set.ncard_image_of_injective _ bitOfVtx_injective]
  have himg : bitOfVtx '' {P | p P} = (L.toFinset : Set (Fin 32)) := by
    ext k; simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, L,
      List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨fun ⟨P, hP, hPk⟩ ↦ ⟨hPk ▸ bitOfVtx_ne_zero P, hPk ▸ (hf P).mp hP⟩, fun ⟨hk0, hfk⟩ ↦ ?_⟩
    have hkv := symm_bit_ne_zero hk0
    have hk_eq : bitOfVtx (lineVertex (ZMod 2) hkv) = k := by
      rw [bitOfVtx_lineVertex hkv, vec5Equiv.apply_symm_apply]
    exact ⟨lineVertex (ZMod 2) hkv, (hf _).mpr (hk_eq.symm ▸ hfk), hk_eq⟩
  rw [himg, Set.ncard_coe_finset, List.toFinset_card_of_nodup ((List.nodup_finRange 32).filter _)]

private lemma badexLinePairs_valid : ∀ p ∈ badexLinePairs, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 := by
  have h : badexLinePairs.all (fun p ↦ p.1 != 0 && p.2 != 0 && p.1 != p.2) = true := by decide
  intro p hp; have h' := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h'; exact ⟨h'.1.1, h'.1.2, h'.2⟩

private lemma badexLinePairs_bit0 : ∀ p ∈ badexLinePairs, bitInLine 0 p = false := by
  have h : badexLinePairs.all (fun p ↦ !bitInLine 0 p) = true := by decide
  intro p hp; simpa using List.all_eq_true.mp h p hp

private lemma badexLinePairs_inj {p₁ p₂ : Fin 32 × Fin 32}
    (hp₁ : p₁ ∈ badexLinePairs) (hp₂ : p₂ ∈ badexLinePairs)
    (heq : lineOfBits p₁.1 p₁.2 = lineOfBits p₂.1 p₂.2) : p₁ = p₂ := by
  have hbit : ∀ k : Fin 32, bitInLine k p₁ = bitInLine k p₂ := fun k ↦ by
    by_cases hk0 : k = 0
    · subst hk0; rw [badexLinePairs_bit0 p₁ hp₁, badexLinePairs_bit0 p₂ hp₂]
    · have hk' := symm_bit_ne_zero hk0
      have hP : bitOfVtx (lineVertex (ZMod 2) hk') = k := by
        rw [bitOfVtx_lineVertex hk', vec5Equiv.apply_symm_apply]
      rw [Bool.eq_iff_iff, ← hP, ← le_lineOfBits_iff, ← le_lineOfBits_iff, heq]
  have hdec : badexLinePairs.all (fun a ↦ badexLinePairs.all (fun b ↦
      !(List.finRange 32).all (fun k ↦ bitInLine k a == bitInLine k b) || a == b)) = true := by
    decide
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hdec p₁ hp₁) p₂ hp₂
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, beq_iff_eq] at h1
  exact h1.resolve_left fun hneg ↦ hneg (List.all_eq_true.mpr fun k _ ↦ beq_iff_eq.mpr (hbit k))

private lemma ncard_lineOfBits_filter (f : Fin 32 × Fin 32 → Bool) :
    ({e ∈ badexLines | ∃ p ∈ badexLinePairs, f p = true ∧ e = lineOfBits p.1 p.2}).ncard =
      (badexLinePairs.filter f).length := by
  have hset : {e ∈ badexLines | ∃ p ∈ badexLinePairs, f p = true ∧ e = lineOfBits p.1 p.2} =
      (((badexLinePairs.filter f).toFinset.image (fun p ↦ lineOfBits p.1 p.2)) :
        Set (Submodule (ZMod 2) (Fin 5 → ZMod 2))) := by
    ext e; simp only [Set.mem_ofPred_eq, badexLines_eq_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_image, List.mem_toFinset, List.mem_filter]
    refine ⟨by rintro ⟨_, p, hp, hfp, rfl⟩; exact ⟨p, ⟨hp, hfp⟩, rfl⟩, ?_⟩
    rintro ⟨p, ⟨hp, hfp⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, p, hp, hfp, rfl⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn (fun p₁ hp₁ p₂ hp₂ h ↦
      badexLinePairs_inj (List.mem_filter.mp (List.mem_toFinset.mp hp₁)).1
        (List.mem_filter.mp (List.mem_toFinset.mp hp₂)).1 h),
    List.toFinset_card_of_nodup (List.Nodup.filter _ (by decide))]

private def badexQBits : List (Fin 32) := [1, 2, 4, 8, 16, 19, 12]

private lemma mem_badexQ_iff_bit (P : Vertex (ZMod 2) (Fin 5 → ZMod 2)) :
    P ∈ badexQ ↔ bitOfVtx P ∈ badexQBits := by
  have h : (bitOfVtx badexP1 = 1 ∧ bitOfVtx badexP2 = 2 ∧ bitOfVtx badexP3 = 4 ∧
      bitOfVtx badexP4 = 8 ∧ bitOfVtx badexP5 = 16 ∧ bitOfVtx badexP6 = 19 ∧
      bitOfVtx badexP7 = 12) := by
    simp only [badexP1_def, badexP2_def, badexP3_def, badexP4_def, badexP5_def, badexP6_def,
      badexP7_def, bitOfVtx_lineVertex]; decide
  simp only [mem_badexQ_iff, badexQBits, List.mem_cons, List.not_mem_nil, or_false,
    ← bitOfVtx_injective.eq_iff, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2]

/-- `badexLines` is a subspace graph (all `15` members are `2`-dimensional). -/
theorem isSubspaceGraph_badexLines : IsSubspaceGraph badexLines := by
  rw [isSubspaceGraph_iff]
  intro e he; rw [badexLines_eq_image] at he; obtain ⟨p, hp, rfl⟩ := he
  obtain ⟨h1, h2, h12⟩ := badexLinePairs_valid p hp; exact lineOfBits_finrank h1 h2 h12

/-- `badexQ` has cardinality `7`. -/
theorem ncard_badexQ : badexQ.ncard = 7 := by
  rw [show badexQ = {P | P ∈ badexQ} from rfl,
    ncard_vtx_of_bitPred (· ∈ badexQ) (fun k ↦ k ∈ badexQBits)
      (fun P ↦ by simpa using mem_badexQ_iff_bit P)]; decide

/-- `badexLines` has cardinality `15`. -/
theorem ncard_badexLines : badexLines.ncard = 15 := by
  rw [show badexLines = {e ∈ badexLines | ∃ p ∈ badexLinePairs,
      (fun _ ↦ true) p = true ∧ e = lineOfBits p.1 p.2} from by
    ext e; simp only [Set.mem_ofPred_eq, true_and]
    refine ⟨fun he ↦ ?_, And.left⟩
    obtain ⟨p, hp, hpe⟩ := badexLines_eq_image.subset he
    exact ⟨he, p, hp, hpe.symm⟩, ncard_lineOfBits_filter]; decide

private lemma ncard_badexLines_through_eq_length (P : Vertex (ZMod 2) (Fin 5 → ZMod 2)) :
    ({e ∈ badexLines | P.1 ≤ e}).ncard =
      (badexLinePairs.filter (fun p ↦ bitInLine (bitOfVtx P) p)).length := by
  rw [← ncard_lineOfBits_filter]; congr 1; ext e
  simp only [Set.mem_ofPred_eq, badexLines_eq_image, Set.mem_image]
  exact ⟨by rintro ⟨⟨p, hp, rfl⟩, hPe⟩; exact ⟨⟨p, hp, rfl⟩, p, hp, le_lineOfBits_iff.mp hPe, rfl⟩,
    by rintro ⟨he, p, hp, hbp, rfl⟩; exact ⟨he, le_lineOfBits_iff.mpr hbp⟩⟩

private def planeOfLinear (c0 c1 : Fin 5 → ZMod 2) : Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
  LinearMap.ker
    ({ toFun := fun v ↦ ![c0 ⬝ᵥ v, c1 ⬝ᵥ v]
       map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [dotProduct_add]
       map_smul' := fun a v ↦ by ext i; fin_cases i <;> simp [dotProduct_smul, smul_eq_mul] } :
      (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2))

private lemma planeOfLinear_finrank {c0 c1 a0 a1 : Fin 5 → ZMod 2}
    (h00 : c0 ⬝ᵥ a0 = 1) (h10 : c1 ⬝ᵥ a0 = 0)
    (h01 : c0 ⬝ᵥ a1 = 0) (h11 : c1 ⬝ᵥ a1 = 1) :
    Module.finrank (ZMod 2) (planeOfLinear c0 c1) = 3 := by
  let f : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    { toFun := fun v ↦ ![c0 ⬝ᵥ v, c1 ⬝ᵥ v]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [dotProduct_add]
      map_smul' := fun a v ↦ by ext i; fin_cases i <;> simp [dotProduct_smul, smul_eq_mul] }
  have hr : Module.finrank (ZMod 2) (LinearMap.range f) = 2 := by
    rw [LinearMap.range_eq_top.mpr fun y ↦ ⟨y 0 • a0 + y 1 • a1, by
      ext i; fin_cases i <;> simp [f, dotProduct_add, dotProduct_smul, h00, h01, h10, h11]⟩,
      finrank_top, Module.finrank_fin_fun]
  have hd := LinearMap.finrank_range_add_finrank_ker f
  have hker : LinearMap.ker f = planeOfLinear c0 c1 := rfl
  rw [hr, hker, Module.finrank_fin_fun] at hd; omega

/-- Every point of `badexQ` is incident to `3` coplanar lines of `badexLines`. -/
theorem ncard_badexLines_through_eq_three_of_mem_badexQ
    {P : Vertex (ZMod 2) (Fin 5 → ZMod 2)} (hP : P ∈ badexQ) :
    ({e ∈ badexLines | P.1 ≤ e}).ncard = 3 ∧
      ∃ π : Submodule (ZMod 2) (Fin 5 → ZMod 2),
        Module.finrank (ZMod 2) π = 3 ∧ ∀ e ∈ badexLines, P.1 ≤ e → e ≤ π := by
  refine ⟨?_, ?_⟩
  · rw [ncard_badexLines_through_eq_length]
    have hdec : badexQBits.all (fun k ↦
        (badexLinePairs.filter (fun p ↦ bitInLine k p)).length == 3) = true := by decide
    simpa using List.all_eq_true.mp hdec (bitOfVtx P) ((mem_badexQ_iff_bit P).mp hP)
  · have plane_ok : ∀ (c0 c1 a0 a1 : Fin 5 → ZMod 2) (k : Fin 32), bitOfVtx P = k →
        (decide (c0 ⬝ᵥ a0 = 1 ∧ c1 ⬝ᵥ a0 = 0 ∧ c0 ⬝ᵥ a1 = 0 ∧ c1 ⬝ᵥ a1 = 1) &&
        (badexLinePairs.filter (fun p ↦ bitInLine k p)).all (fun p ↦
          decide (c0 ⬝ᵥ vec5Equiv.symm p.1 = 0 ∧ c1 ⬝ᵥ vec5Equiv.symm p.1 = 0 ∧
            c0 ⬝ᵥ vec5Equiv.symm p.2 = 0 ∧ c1 ⬝ᵥ vec5Equiv.symm p.2 = 0))) = true →
        ∃ π : Submodule (ZMod 2) (Fin 5 → ZMod 2),
          Module.finrank (ZMod 2) π = 3 ∧ ∀ e ∈ badexLines, P.1 ≤ e → e ≤ π := by
      intro c0 c1 a0 a1 k hk hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
      refine ⟨planeOfLinear c0 c1,
        planeOfLinear_finrank hok.1.1 hok.1.2.1 hok.1.2.2.1 hok.1.2.2.2, fun e he hPe ↦ ?_⟩
      rw [badexLines_eq_image] at he; obtain ⟨p, hp, rfl⟩ := he
      have hp' := hok.2 p (List.mem_filter.mpr ⟨hp, hk ▸ le_lineOfBits_iff.mp hPe⟩)
      dsimp only; rw [lineOfBits_def, Submodule.span_le]; rintro x (rfl | rfl) <;>
      · rw [SetLike.mem_coe, planeOfLinear, LinearMap.mem_ker]
        ext i; fin_cases i <;> simp [hp']
    rw [mem_badexQ_iff] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact plane_ok ![0, 0, 1, 0, 0] ![0, 0, 0, 1, 0] ![0, 0, 1, 0, 0] ![0, 0, 0, 1, 0] 1
        (by rw [badexP1_def, bitOfVtx_lineVertex]; decide) (by decide)
    · exact plane_ok ![0, 0, 0, 1, 0] ![0, 0, 0, 0, 1] ![0, 0, 0, 1, 0] ![0, 0, 0, 0, 1] 2
        (by rw [badexP2_def, bitOfVtx_lineVertex]; decide) (by decide)
    · exact plane_ok ![1, 0, 0, 0, 0] ![0, 0, 0, 0, 1] ![1, 0, 0, 0, 0] ![0, 0, 0, 0, 1] 4
        (by rw [badexP3_def, bitOfVtx_lineVertex]; decide) (by decide)
    · exact plane_ok ![1, 0, 0, 0, 0] ![0, 1, 0, 0, 0] ![1, 0, 0, 0, 0] ![0, 1, 0, 0, 0] 8
        (by rw [badexP4_def, bitOfVtx_lineVertex]; decide) (by decide)
    · exact plane_ok ![0, 1, 0, 0, 0] ![0, 0, 1, 0, 0] ![0, 1, 0, 0, 0] ![0, 0, 1, 0, 0] 16
        (by rw [badexP5_def, bitOfVtx_lineVertex]; decide) (by decide)
    · exact plane_ok ![0, 1, 0, 0, 1] ![0, 0, 1, 1, 0] ![0, 1, 0, 0, 0] ![0, 0, 1, 0, 0] 19
        (by rw [badexP6_def, bitOfVtx_lineVertex]; decide) (by decide)
    · exact plane_ok ![1, 1, 0, 0, 0] ![1, 0, 0, 0, 1] ![0, 1, 0, 0, 0] ![0, 0, 0, 0, 1] 12
        (by rw [badexP7_def, bitOfVtx_lineVertex]; decide) (by decide)

/-- Every point outside `badexQ` is incident to a unique line of `badexLines`. -/
theorem ncard_badexLines_through_eq_one_of_notMem_badexQ
    {P : Vertex (ZMod 2) (Fin 5 → ZMod 2)} (hP : P ∉ badexQ) :
    ({e ∈ badexLines | P.1 ≤ e}).ncard = 1 := by
  rw [ncard_badexLines_through_eq_length]
  have hdec : (List.finRange 32).all (fun k ↦
      k == 0 || k ∈ badexQBits ||
        (badexLinePairs.filter (fun p ↦ bitInLine k p)).length == 1) = true := by decide
  have hk := List.all_eq_true.mp hdec (bitOfVtx P) (List.mem_finRange _)
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
  rcases hk with (h0 | hq) | h1
  · exact absurd h0 (bitOfVtx_ne_zero P)
  · exact absurd hq fun h ↦ hP ((mem_badexQ_iff_bit P).mpr h)
  · exact h1

/-- `badexEll` is a line (`finrank = 2`) whose vertices are precisely $\{P_3, P_4, P_7\}$. -/
theorem finrank_badexEll_and_vertices :
    Module.finrank (ZMod 2) badexEll = 2 ∧
      {P : Vertex (ZMod 2) (Fin 5 → ZMod 2) | P.1 ≤ badexEll} =
        {badexP3, badexP4, badexP7} := by
  have hell : badexEll = lineOfBits 4 8 := by
    rw [badexEll_def, coe_badexP3, coe_badexP4, ← Submodule.span_union, Set.singleton_union,
      lineOfBits_def, symm_bit_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 1, 0, 0] = 4),
      symm_bit_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 0, 1, 0] = 8)]
  have hb : bitOfVtx badexP3 = 4 ∧ bitOfVtx badexP4 = 8 ∧ bitOfVtx badexP7 = 12 := by
    simp only [badexP3_def, badexP4_def, badexP7_def, bitOfVtx_lineVertex]; decide
  refine ⟨hell ▸ lineOfBits_finrank (by decide) (by decide) (by decide), Set.ext fun P ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hell, le_lineOfBits_iff,
    ← bitOfVtx_injective.eq_iff, hb.1, hb.2.1, hb.2.2]
  have hdec : (List.finRange 32).all (fun k ↦
      bitInLine k (4, 8) == (k == 4 || k == 8 || k == 12)) = true := by decide
  have hk := List.all_eq_true.mp hdec (bitOfVtx P) (List.mem_finRange _)
  have hk' := congrArg (· = true) (beq_iff_eq.mp hk)
  simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hk'

/-- `badexGamma` is a plane (`finrank = 3`) containing $P_1, P_2, P_5, P_6$. -/
theorem finrank_badexGamma_and_mem :
    Module.finrank (ZMod 2) badexGamma = 3 ∧
      badexP1.1 ≤ badexGamma ∧ badexP2.1 ≤ badexGamma ∧
      badexP5.1 ≤ badexGamma ∧ badexP6.1 ≤ badexGamma := by
  have hker : badexGamma = planeOfLinear ![0, 0, 1, 0, 0] ![0, 0, 0, 1, 0] := by
    ext v; rw [mem_badexGamma_iff]; unfold planeOfLinear
    change _ ↔ ![![(0 : ZMod 2), 0, 1, 0, 0] ⬝ᵥ v, ![(0 : ZMod 2), 0, 0, 1, 0] ⬝ᵥ v] = 0
    simp [dotProduct, Fin.sum_univ_five, Matrix.cons_eq_zero_iff]
  refine ⟨hker ▸ planeOfLinear_finrank (a0 := ![0, 0, 1, 0, 0]) (a1 := ![0, 0, 0, 1, 0])
      (by decide) (by decide) (by decide) (by decide), ?_, ?_, ?_, ?_⟩ <;>
  · rw [vertex_le_iff_nonzeroVec5_mem, mem_badexGamma_iff]
    simp [badexP1_def, badexP2_def, badexP5_def, badexP6_def,
      nonzeroVec5EquivVertex_symm_lineVertex]

/-- The line $\ell$ and plane $\gamma$ of Example `\ref{badex}` are disjoint. -/
theorem badexEll_inf_badexGamma : badexEll ⊓ badexGamma = ⊥ := by
  rw [eq_bot_iff]; intro v ⟨hv1, hv2⟩
  simp only [SetLike.mem_coe, mem_badexEll_iff] at hv1
  simp only [SetLike.mem_coe, mem_badexGamma_iff] at hv2
  rcases hv1 with rfl | rfl | rfl | rfl <;> simp_all

/-- `badexM` is a line inside `badexGamma`, and $\gamma \setminus \mathcal{Q} = m$. -/
theorem badexM_props :
    Module.finrank (ZMod 2) badexM = 2 ∧ badexM ≤ badexGamma ∧
      {P : Vertex (ZMod 2) (Fin 5 → ZMod 2) | P.1 ≤ badexGamma} \ badexQ =
        {P : Vertex (ZMod 2) (Fin 5 → ZMod 2) | P.1 ≤ badexM} := by
  have hM : badexM = lineOfBits 3 17 := by
    rw [badexM_def, lineOfBits_def,
      symm_bit_eq (by decide : vec5Equiv ![(1 : ZMod 2), 1, 0, 0, 0] = 3),
      symm_bit_eq (by decide : vec5Equiv ![(1 : ZMod 2), 0, 0, 0, 1] = 17)]
  have hle : badexM ≤ badexGamma := fun v hv ↦ by
    rw [mem_badexM_iff] at hv; rw [mem_badexGamma_iff]
    rcases hv with rfl | rfl | rfl | rfl <;> decide
  refine ⟨hM ▸ lineOfBits_finrank (by decide) (by decide) (by decide), hle, Set.ext fun P ↦ ?_⟩
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_badexQ_iff_bit, hM, le_lineOfBits_iff]
  have hsymm : vec5Equiv.symm (bitOfVtx P) = (nonzeroVec5EquivVertex.symm P).1 := by
    rw [bitOfVtx, vec5Equiv.symm_apply_apply]
  have hgam : P.1 ≤ badexGamma ↔
      vec5Equiv.symm (bitOfVtx P) 2 = 0 ∧ vec5Equiv.symm (bitOfVtx P) 3 = 0 := by
    rw [vertex_le_iff_nonzeroVec5_mem, mem_badexGamma_iff, hsymm]
  rw [hgam]
  have hdec : (List.finRange 32).all (fun k ↦ k == 0 || decide
      (((vec5Equiv.symm k 2 = 0 ∧ vec5Equiv.symm k 3 = 0) ∧ ¬ k ∈ badexQBits) ↔
        bitInLine k (3, 17) = true)) = true := by decide
  have hk := List.all_eq_true.mp hdec (bitOfVtx P) (List.mem_finRange _)
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
  exact hk.resolve_left (bitOfVtx_ne_zero P)

/-- Exactly `13` lines of `badexLines` meet `badexQ`, those `13` lines cover `25` points, and the
remaining `6` points of $\mathrm{PG}(4, 2)$ partition into the final `2` lines of `badexLines`. -/
theorem badexLines_thirteen_two_partition :
    ({e ∈ badexLines | ∃ P ∈ badexQ, P.1 ≤ e}).ncard = 13 ∧
    ({P : Vertex (ZMod 2) (Fin 5 → ZMod 2) |
        ∃ e ∈ badexLines, (∃ Q ∈ badexQ, Q.1 ≤ e) ∧ P.1 ≤ e}).ncard = 25 ∧
    ({P : Vertex (ZMod 2) (Fin 5 → ZMod 2) |
        ∀ e ∈ badexLines, (∃ Q ∈ badexQ, Q.1 ≤ e) → ¬ P.1 ≤ e}).ncard = 6 ∧
    {e ∈ badexLines | ¬ ∃ P ∈ badexQ, P.1 ≤ e} =
      {Submodule.span (ZMod 2) {![1, 1, 0, 1, 0], ![0, 1, 1, 0, 1]},
       Submodule.span (ZMod 2) {![1, 0, 1, 0, 1], ![0, 1, 0, 1, 1]}} ∧
    {P : Vertex (ZMod 2) (Fin 5 → ZMod 2) |
        ∀ e ∈ badexLines, (∃ Q ∈ badexQ, Q.1 ≤ e) → ¬ P.1 ≤ e} =
      {P | P.1 ≤ Submodule.span (ZMod 2) {![1, 1, 0, 1, 0], ![0, 1, 1, 0, 1]} ∨
           P.1 ≤ Submodule.span (ZMod 2) {![1, 0, 1, 0, 1], ![0, 1, 0, 1, 1]}} := by
  let meetPair (p : Fin 32 × Fin 32) : Bool := badexQBits.any (fun q ↦ bitInLine q p)
  have hmeet_iff : ∀ p ∈ badexLinePairs,
      (∃ P ∈ badexQ, P.1 ≤ lineOfBits p.1 p.2) ↔ meetPair p = true := fun p _ ↦ by
    simp only [meetPair, List.any_eq_true]
    refine ⟨fun ⟨P, hPQ, hPe⟩ ↦ ⟨bitOfVtx P, (mem_badexQ_iff_bit P).mp hPQ,
        le_lineOfBits_iff.mp hPe⟩, fun ⟨q, hq, hqp⟩ ↦ ?_⟩
    have hq0 : q ≠ 0 := by
      have h : badexQBits.all (· != 0) = true := by decide
      simpa using List.all_eq_true.mp h q hq
    have hqv := symm_bit_ne_zero hq0
    refine ⟨lineVertex (ZMod 2) hqv, (mem_badexQ_iff_bit _).mpr ?_, le_lineOfBits_iff.mpr ?_⟩ <;>
    · rwa [bitOfVtx_lineVertex hqv, vec5Equiv.apply_symm_apply]
  have h13 : ({e ∈ badexLines | ∃ P ∈ badexQ, P.1 ≤ e}).ncard = 13 := by
    rw [show {e ∈ badexLines | ∃ P ∈ badexQ, P.1 ≤ e} = {e ∈ badexLines |
        ∃ p ∈ badexLinePairs, meetPair p = true ∧ e = lineOfBits p.1 p.2} from by
      ext e; simp only [Set.mem_ofPred_eq, badexLines_eq_image, Set.mem_image]
      exact ⟨by rintro ⟨⟨p, hp, rfl⟩, hex⟩; exact ⟨⟨p, hp, rfl⟩, p, hp, (hmeet_iff p hp).mp hex,
          rfl⟩,
        by rintro ⟨he, p, hp, hm, rfl⟩; exact ⟨he, (hmeet_iff p hp).mpr hm⟩⟩,
      ncard_lineOfBits_filter]; decide
  let covBit (k : Fin 32) : Bool := (badexLinePairs.filter meetPair).any (fun p ↦ bitInLine k p)
  have hcov_iff : ∀ P : Vertex (ZMod 2) (Fin 5 → ZMod 2),
      (∃ e ∈ badexLines, (∃ Q ∈ badexQ, Q.1 ≤ e) ∧ P.1 ≤ e) ↔ covBit (bitOfVtx P) = true := by
    intro P; simp only [covBit, List.any_eq_true, List.mem_filter, badexLines_eq_image,
      Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, hex, hPe⟩ ↦ ⟨p, ⟨hp, (hmeet_iff p hp).mp hex⟩,
        le_lineOfBits_iff.mp hPe⟩,
      fun ⟨p, ⟨hp, hm⟩, hbp⟩ ↦ ⟨lineOfBits p.1 p.2, ⟨p, hp, rfl⟩, (hmeet_iff p hp).mpr hm,
        le_lineOfBits_iff.mpr hbp⟩⟩
  have h25 : ({P : Vertex (ZMod 2) (Fin 5 → ZMod 2) |
      ∃ e ∈ badexLines, (∃ Q ∈ badexQ, Q.1 ≤ e) ∧ P.1 ≤ e}).ncard = 25 := by
    rw [ncard_vtx_of_bitPred _ covBit hcov_iff]; decide
  have h6 : ({P : Vertex (ZMod 2) (Fin 5 → ZMod 2) |
      ∀ e ∈ badexLines, (∃ Q ∈ badexQ, Q.1 ≤ e) → ¬ P.1 ≤ e}).ncard = 6 := by
    rw [ncard_vtx_of_bitPred _ (fun k ↦ !covBit k) fun P ↦ by
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      change _ ↔ ¬ (covBit (bitOfVtx P) = true)
      rw [← hcov_iff P]; push Not; rfl]; decide
  have hL14 : lineOfBits 11 22 =
      Submodule.span (ZMod 2) {![1, 1, 0, 1, 0], ![0, 1, 1, 0, 1]} := by
    rw [lineOfBits_def, symm_bit_eq (by decide : vec5Equiv ![(1 : ZMod 2), 1, 0, 1, 0] = 11),
      symm_bit_eq (by decide : vec5Equiv ![(0 : ZMod 2), 1, 1, 0, 1] = 22)]
  have hL15 : lineOfBits 21 26 =
      Submodule.span (ZMod 2) {![1, 0, 1, 0, 1], ![0, 1, 0, 1, 1]} := by
    rw [lineOfBits_def, symm_bit_eq (by decide : vec5Equiv ![(1 : ZMod 2), 0, 1, 0, 1] = 21),
      symm_bit_eq (by decide : vec5Equiv ![(0 : ZMod 2), 1, 0, 1, 1] = 26)]
  have h2 : {e ∈ badexLines | ¬ ∃ P ∈ badexQ, P.1 ≤ e} =
      {Submodule.span (ZMod 2) {![1, 1, 0, 1, 0], ![0, 1, 1, 0, 1]},
       Submodule.span (ZMod 2) {![1, 0, 1, 0, 1], ![0, 1, 0, 1, 1]}} := by
    have hfilt : badexLinePairs.filter (fun p ↦ !meetPair p) = [(11, 22), (21, 26)] := by decide
    ext e; simp only [Set.mem_ofPred_eq, badexLines_eq_image, Set.mem_image, Set.mem_insert_iff,
      Set.mem_singleton_iff, ← hL14, ← hL15]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hno⟩
      have hmem : p ∈ [(11, 22), (21, 26)] := hfilt ▸ List.mem_filter.mpr ⟨hp,
        by rw [Bool.not_eq_true', Bool.eq_false_iff]; exact fun h ↦ hno ((hmeet_iff p hp).mpr h)⟩
      rcases List.mem_cons.mp hmem with rfl | hmem
      · left; rfl
      · right; rw [List.mem_singleton.mp hmem]
    · rintro (rfl | rfl)
      · exact ⟨⟨(11, 22), by decide, rfl⟩, fun h ↦ by
          have := (hmeet_iff (11, 22) (by decide)).mp h; revert this; decide⟩
      · exact ⟨⟨(21, 26), by decide, rfl⟩, fun h ↦ by
          have := (hmeet_iff (21, 26) (by decide)).mp h; revert this; decide⟩
  have h6eq : {P : Vertex (ZMod 2) (Fin 5 → ZMod 2) |
        ∀ e ∈ badexLines, (∃ Q ∈ badexQ, Q.1 ≤ e) → ¬ P.1 ≤ e} =
      {P | P.1 ≤ Submodule.span (ZMod 2) {![1, 1, 0, 1, 0], ![0, 1, 1, 0, 1]} ∨
           P.1 ≤ Submodule.span (ZMod 2) {![1, 0, 1, 0, 1], ![0, 1, 0, 1, 1]}} := by
    ext P; simp only [Set.mem_ofPred_eq, ← hL14, ← hL15, le_lineOfBits_iff]
    rw [show (∀ e ∈ badexLines, (∃ Q ∈ badexQ, Q.1 ≤ e) → ¬ P.1 ≤ e) ↔
        covBit (bitOfVtx P) = false from by rw [← Bool.not_eq_true, ← hcov_iff P]; push Not; rfl]
    have hdec : (List.finRange 32).all (fun k ↦ k == 0 || decide (covBit k = false ↔
        bitInLine k (11, 22) = true ∨ bitInLine k (21, 26) = true)) = true := by decide
    have hk := List.all_eq_true.mp hdec (bitOfVtx P) (List.mem_finRange _)
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
    exact hk.resolve_left (bitOfVtx_ne_zero P)
  exact ⟨h13, h25, h6, h2, h6eq⟩

private def ellVecs : Fin 3 → Fin 5 → ZMod 2 := ![vP3, vP4, vP7]
private def gammaVecs : Fin 3 → Fin 5 → ZMod 2 := ![vP2, vP5, vP6]
private def ellBits : Fin 3 → Fin 32 := ![4, 8, 12]
private def gammaBits : Fin 3 → Fin 32 := ![2, 16, 19]

private def other3 (i j : Fin 3) : Fin 3 :=
  if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2

private def eval3 (a b k : Fin 3) : Fin 3 :=
  if k = 0 then a else if k = 1 then b else other3 a b

private lemma perm_inv_eq_eval3 (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    σ⁻¹ k = eval3 (σ⁻¹ 0) (σ⁻¹ 1) k := by
  have h01 : σ⁻¹ 0 ≠ σ⁻¹ 1 := σ⁻¹.injective.ne (by decide)
  have h02 : σ⁻¹ 0 ≠ σ⁻¹ 2 := σ⁻¹.injective.ne (by decide)
  have h12 : σ⁻¹ 1 ≠ σ⁻¹ 2 := σ⁻¹.injective.ne (by decide)
  fin_cases k
  · rfl
  · rfl
  · change σ⁻¹ 2 = eval3 (σ⁻¹ 0) (σ⁻¹ 1) 2
    revert h01 h02 h12; generalize σ⁻¹ 0 = a; generalize σ⁻¹ 1 = b
    generalize σ⁻¹ 2 = c; revert a b c; decide

private def badexMat (i j : Fin 3) : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  ![vP1, gammaVecs i, ellVecs i, ellVecs j, gammaVecs j]

private def badexBitMat (i j : Fin 3) : Fin 5 → Fin 32 :=
  ![1, gammaBits i, ellBits i, ellBits j, gammaBits j]

private lemma matrix5ToBit_badexMat (i j : Fin 3) :
    matrix5ToBit (badexMat i j) = badexBitMat i j := by
  fin_cases i <;> fin_cases j <;> ext r <;> fin_cases r <;> decide

private lemma badexBitMat_preserves (i j : Fin 3) (hij : i ≠ j) :
    ∀ p ∈ badexLinePairs, ∃ q ∈ badexLinePairs,
      bitInLine (bitVec5Mul p.1 (badexBitMat i j)) q = true ∧
      bitInLine (bitVec5Mul p.2 (badexBitMat i j)) q = true ∧
      bitVec5Mul p.1 (badexBitMat i j) ≠ 0 ∧
      bitVec5Mul p.2 (badexBitMat i j) ≠ 0 ∧
      bitVec5Mul p.1 (badexBitMat i j) ≠ bitVec5Mul p.2 (badexBitMat i j) := by
  have hdec : (List.finRange 3).all (fun i ↦ (List.finRange 3).all (fun j ↦
      (i == j) || badexLinePairs.all (fun p ↦ badexLinePairs.any (fun q ↦
        bitInLine (bitVec5Mul p.1 (badexBitMat i j)) q &&
        bitInLine (bitVec5Mul p.2 (badexBitMat i j)) q &&
        bitVec5Mul p.1 (badexBitMat i j) != 0 &&
        bitVec5Mul p.2 (badexBitMat i j) != 0 &&
        bitVec5Mul p.1 (badexBitMat i j) != bitVec5Mul p.2 (badexBitMat i j))))) = true := by
    decide
  intro p hp
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hdec i (List.mem_finRange _)) j
    (List.mem_finRange _)
  simp only [Bool.or_eq_true, beq_iff_eq] at h1
  have h2 := List.all_eq_true.mp (h1.resolve_left hij) p hp
  simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h2
  obtain ⟨q, hq, hq'⟩ := h2; exact ⟨q, hq, hq'.1.1.1.1, hq'.1.1.1.2, hq'.1.1.2, hq'.1.2, hq'.2⟩

private lemma badexMat_mul (σ₁ σ₂ : Equiv.Perm (Fin 3)) :
    badexMat (σ₁⁻¹ 0) (σ₁⁻¹ 1) * badexMat (σ₂⁻¹ 0) (σ₂⁻¹ 1) =
      badexMat ((σ₁ * σ₂)⁻¹ 0) ((σ₁ * σ₂)⁻¹ 1) := by
  have hdec : (List.finRange 3).all (fun a₁ ↦ (List.finRange 3).all (fun b₁ ↦
      (List.finRange 3).all (fun a₂ ↦ (List.finRange 3).all (fun b₂ ↦
        (a₁ == b₁) || (a₂ == b₂) || (List.finRange 5).all fun r ↦
          bitMatMul5 (badexBitMat a₁ b₁) (badexBitMat a₂ b₂) r ==
            badexBitMat (eval3 a₂ b₂ a₁) (eval3 a₂ b₂ b₁) r)))) = true := by decide
  have hm := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp hdec (σ₁⁻¹ 0) (List.mem_finRange _)) (σ₁⁻¹ 1) (List.mem_finRange _))
    (σ₂⁻¹ 0) (List.mem_finRange _)) (σ₂⁻¹ 1) (List.mem_finRange _)
  simp only [Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hm
  have hm' := hm.resolve_left (not_or.mpr ⟨σ₁⁻¹.injective.ne (by decide),
    σ₂⁻¹.injective.ne (by decide)⟩)
  apply matrix5ToBit_injective
  rw [matrix5ToBit_mul, matrix5ToBit_badexMat, matrix5ToBit_badexMat, matrix5ToBit_badexMat]
  ext1 r; rw [hm' r (List.mem_finRange r), mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply,
    Function.comp_apply, ← perm_inv_eq_eval3, ← perm_inv_eq_eval3]

private lemma badexMat_one :
    badexMat ((1 : Equiv.Perm (Fin 3))⁻¹ 0) ((1 : Equiv.Perm (Fin 3))⁻¹ 1) =
      (1 : Matrix (Fin 5) (Fin 5) (ZMod 2)) := by
  apply matrix5ToBit_injective; rw [matrix5ToBit_badexMat]; decide

private def permToGL (σ : Equiv.Perm (Fin 3)) : GL (Fin 5) (ZMod 2) :=
  ⟨badexMat (σ⁻¹ 0) (σ⁻¹ 1), badexMat ((σ⁻¹)⁻¹ 0) ((σ⁻¹)⁻¹ 1),
    by rw [badexMat_mul, mul_inv_cancel, badexMat_one],
    by rw [badexMat_mul, inv_mul_cancel, badexMat_one]⟩

private lemma map_lineOfBits_eq (g : GL (Fin 5) (ZMod 2)) (p : Fin 32 × Fin 32) :
    (lineOfBits p.1 p.2).map (rowEquiv g).toLinearMap =
      lineOfBits (bitVec5Mul p.1 (matrix5ToBit g.1)) (bitVec5Mul p.2 (matrix5ToBit g.1)) := by
  rw [lineOfBits_def, lineOfBits_def, Submodule.map_span, Set.image_insert_eq,
    Set.image_singleton]
  have hmap : ∀ k : Fin 32, (rowEquiv g) (vec5Equiv.symm k) =
      vec5Equiv.symm (bitVec5Mul k (matrix5ToBit g.1)) := fun k ↦ by
    apply vec5Equiv.injective; change vec5Equiv (vec5Equiv.symm k ᵥ* g.1) = _
    rw [vec5Equiv_vecMul, vec5Equiv.apply_symm_apply, vec5Equiv.apply_symm_apply]
  rw [LinearEquiv.coe_coe, hmap, hmap]

private lemma map_submodule_injective (e : (Fin 5 → ZMod 2) ≃ₗ[ZMod 2] (Fin 5 → ZMod 2)) :
    Function.Injective (Submodule.map e.toLinearMap) := fun _ _ h ↦ by
  have h' := congrArg (Submodule.map e.symm.toLinearMap) h
  ext x; simpa using Submodule.ext_iff.mp h' x

private lemma permToGL_mem_stabilizer (σ : Equiv.Perm (Fin 3)) :
    permToGL σ ∈ stabilizerGL badexLines := by
  rw [mem_stabilizerGL_iff]
  have hsub : Submodule.map (rowEquiv (permToGL σ)).toLinearMap '' badexLines ⊆ badexLines := by
    rintro _ ⟨e, he, rfl⟩; rw [badexLines_eq_image] at he ⊢; obtain ⟨p, hp, rfl⟩ := he
    have hne : σ⁻¹ 0 ≠ σ⁻¹ 1 := σ⁻¹.injective.ne (by decide)
    obtain ⟨q, hq, hq1, hq2, hnz1, hnz2, hq12⟩ := badexBitMat_preserves (σ⁻¹ 0) (σ⁻¹ 1) hne p hp
    have hmat : matrix5ToBit (permToGL σ).1 = badexBitMat (σ⁻¹ 0) (σ⁻¹ 1) :=
      matrix5ToBit_badexMat _ _
    have hqv := badexLinePairs_valid q hq
    have hle : lineOfBits (bitVec5Mul p.1 (badexBitMat (σ⁻¹ 0) (σ⁻¹ 1)))
        (bitVec5Mul p.2 (badexBitMat (σ⁻¹ 0) (σ⁻¹ 1))) ≤ lineOfBits q.1 q.2 := by
      rw [lineOfBits_def, Submodule.span_le]; rintro x (rfl | rfl)
      · rw [SetLike.mem_coe, ← lineVertex_le_iff_mem (symm_bit_ne_zero hnz1), le_lineOfBits_iff,
          bitOfVtx_lineVertex (symm_bit_ne_zero hnz1), vec5Equiv.apply_symm_apply]; exact hq1
      · rw [SetLike.mem_coe, ← lineVertex_le_iff_mem (symm_bit_ne_zero hnz2), le_lineOfBits_iff,
          bitOfVtx_lineVertex (symm_bit_ne_zero hnz2), vec5Equiv.apply_symm_apply]; exact hq2
    have hfin2 := lineOfBits_finrank hqv.1 hqv.2.1 hqv.2.2
    have : FiniteDimensional (ZMod 2) (lineOfBits q.1 q.2) :=
      Module.finite_of_finrank_pos (by rw [hfin2]; decide)
    have heq_q := Submodule.eq_of_le_of_finrank_eq hle
      ((lineOfBits_finrank hnz1 hnz2 hq12).trans hfin2.symm)
    exact ⟨q, hq, ((map_lineOfBits_eq (permToGL σ) p).trans (by rw [hmat]; exact heq_q)).symm⟩
  refine Set.eq_of_subset_of_ncard_le hsub ?_ ?_
  · rw [Set.ncard_image_of_injective badexLines (map_submodule_injective _)]
  · exact Set.finite_of_ncard_pos (by rw [ncard_badexLines]; decide)

private def permToStab : Equiv.Perm (Fin 3) →* stabilizerGL badexLines where
  toFun σ := ⟨permToGL σ, permToGL_mem_stabilizer σ⟩
  map_one' := Subtype.ext (Matrix.GeneralLinearGroup.ext (fun i j ↦
    congrFun (congrFun badexMat_one i) j))
  map_mul' σ₁ σ₂ := Subtype.ext (Matrix.GeneralLinearGroup.ext (fun i j ↦
    congrFun (congrFun (badexMat_mul σ₁ σ₂).symm i) j))

private lemma map_le_map_iff (e : (Fin 5 → ZMod 2) ≃ₗ[ZMod 2] (Fin 5 → ZMod 2))
    (U V : Submodule (ZMod 2) (Fin 5 → ZMod 2)) :
    U.map e.toLinearMap ≤ V.map e.toLinearMap ↔ U ≤ V :=
  ⟨fun h x hx ↦ by
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (h (Submodule.mem_map_of_mem hx))
    exact e.injective hyx ▸ hy, Submodule.map_mono⟩

private lemma mapVertex_mem_badexQ_iff {g : GL (Fin 5) (ZMod 2)} (hg : g ∈ stabilizerGL badexLines)
    (P : Vertex (ZMod 2) (Fin 5 → ZMod 2)) :
    mapVertex (rowEquiv g) P ∈ badexQ ↔ P ∈ badexQ := by
  have heq : {e ∈ badexLines | (mapVertex (rowEquiv g) P).1 ≤ e} =
      (Submodule.map (rowEquiv g).toLinearMap) '' {e ∈ badexLines | P.1 ≤ e} := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_image, coe_mapVertex]
    constructor
    · rintro ⟨he, hPe⟩; rw [← mem_stabilizerGL_iff.mp hg] at he
      obtain ⟨e₀, he₀, rfl⟩ := he
      exact ⟨e₀, ⟨he₀, (map_le_map_iff _ _ _).mp hPe⟩, rfl⟩
    · rintro ⟨e₀, ⟨he₀, hPe₀⟩, rfl⟩
      exact ⟨(mem_stabilizerGL_iff.mp hg) ▸ Set.mem_image_of_mem _ he₀, Submodule.map_mono hPe₀⟩
  have hnc : ({e ∈ badexLines | (mapVertex (rowEquiv g) P).1 ≤ e}).ncard =
      ({e ∈ badexLines | P.1 ≤ e}).ncard := by
    rw [heq, Set.ncard_image_of_injective _ (map_submodule_injective _)]
  have h3 : ∀ Q : Vertex (ZMod 2) (Fin 5 → ZMod 2),
      Q ∈ badexQ ↔ ({e ∈ badexLines | Q.1 ≤ e}).ncard = 3 := fun Q ↦
    ⟨fun hQ ↦ (ncard_badexLines_through_eq_three_of_mem_badexQ hQ).1,
     fun hQ ↦ by_contra fun hn ↦ by
       have := ncard_badexLines_through_eq_one_of_notMem_badexQ hn; omega⟩
  rw [h3, h3, hnc]

private lemma stabilizer_preserves_badexEll {g : GL (Fin 5) (ZMod 2)}
    (hg : g ∈ stabilizerGL badexLines) :
    badexEll.map (rowEquiv g).toLinearMap = badexEll := by
  have hell_eq : badexEll = lineOfBits 4 8 := by
    rw [badexEll_def, coe_badexP3, coe_badexP4, ← Submodule.span_union, Set.singleton_union,
      lineOfBits_def, symm_bit_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 1, 0, 0] = 4),
      symm_bit_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 0, 1, 0] = 8)]
  have hell_mem : badexEll ∈ badexLines :=
    badexLines_eq_image.symm.subset ⟨(4, 8), by decide, hell_eq.symm⟩
  have hell_sub : ∀ e ∈ badexLines,
      (∀ P : Vertex (ZMod 2) (Fin 5 → ZMod 2), P.1 ≤ e → P ∈ badexQ) ↔ e = badexEll := by
    intro e he; rw [badexLines_eq_image] at he; obtain ⟨p, hp, rfl⟩ := he; rw [hell_eq]
    constructor
    · intro hsub
      have hdec : badexLinePairs.all (fun p ↦
          !(List.finRange 32).all (fun k ↦ !bitInLine k p || k ∈ badexQBits) || p == (4, 8)) =
          true := by decide
      have hp' := List.all_eq_true.mp hdec p hp
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, beq_iff_eq] at hp'
      have hp48 : p = (4, 8) := hp'.resolve_left fun hneg ↦ hneg
        (List.all_eq_true.mpr fun k _ ↦ by
          by_cases hk : bitInLine k p = true
          · have hk0 : k ≠ 0 := fun hk0 ↦ by
              rw [hk0, badexLinePairs_bit0 p hp] at hk; cases hk
            have hkv := symm_bit_ne_zero hk0
            have hmem := hsub (lineVertex (ZMod 2) hkv) (le_lineOfBits_iff.mpr (by
              rwa [bitOfVtx_lineVertex hkv, vec5Equiv.apply_symm_apply]))
            rw [mem_badexQ_iff_bit, bitOfVtx_lineVertex hkv, vec5Equiv.apply_symm_apply] at hmem
            simp [hmem]
          · simp [hk])
      dsimp only; rw [hp48]
    · intro heq P hPe; rw [heq, ← hell_eq] at hPe
      have hmem : P ∈ ({P : Vertex (ZMod 2) (Fin 5 → ZMod 2) | P.1 ≤ badexEll}) := hPe
      rw [finrank_badexEll_and_vertices.2] at hmem
      rcases hmem with rfl | rfl | rfl <;> simp [mem_badexQ_iff]
  have hmap_mem : badexEll.map (rowEquiv g).toLinearMap ∈ badexLines :=
    (mem_stabilizerGL_iff.mp hg) ▸ Set.mem_image_of_mem _ hell_mem
  refine (hell_sub _ hmap_mem).mp fun P hPe ↦ ?_
  let P₀ := (mapVertex (rowEquiv g)).symm P
  have hP₀ : P₀.1 ≤ badexEll := by
    have hP' : P.1 = (mapVertex (rowEquiv g) P₀).1 :=
      congrArg Subtype.val ((mapVertex (rowEquiv g)).apply_symm_apply P).symm
    rw [hP', coe_mapVertex] at hPe; exact (map_le_map_iff _ _ _).mp hPe
  simpa [P₀] using
    (mapVertex_mem_badexQ_iff hg P₀).mpr ((hell_sub badexEll hell_mem).mpr rfl P₀ hP₀)

private lemma single_one_ne_zero (r : Fin 5) :
    (Pi.single (M := fun _ : Fin 5 ↦ ZMod 2) r (1 : ZMod 2)) ≠ 0 := fun h ↦
  (by decide : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h r)

private lemma bitOfVtx_map_single (g : GL (Fin 5) (ZMod 2)) (r : Fin 5) :
    bitOfVtx (mapVertex (rowEquiv g) (lineVertex (ZMod 2) (single_one_ne_zero r))) =
      matrix5ToBit g.1 r := by
  have hmap : mapVertex (rowEquiv g) (lineVertex (ZMod 2) (single_one_ne_zero r)) =
      lineVertex (ZMod 2)
        ((LinearEquiv.map_ne_zero_iff (rowEquiv g)).mpr (single_one_ne_zero r)) :=
    Subtype.ext (by
      rw [coe_mapVertex, coe_lineVertex, coe_lineVertex, Submodule.map_span, Set.image_singleton]
      rfl)
  rw [hmap, bitOfVtx_lineVertex, rowEquiv_apply, Matrix.single_one_vecMul]; rfl

private lemma badex_stab_candidates (r0 r1 r2 r3 r4 : Fin 32)
    (h0 : r0 ∈ ([1, 2, 16, 19] : List (Fin 32))) (h1 : r1 ∈ ([1, 2, 16, 19] : List (Fin 32)))
    (h2 : r2 ∈ ([4, 8, 12] : List (Fin 32))) (h3 : r3 ∈ ([4, 8, 12] : List (Fin 32)))
    (h4 : r4 ∈ ([1, 2, 16, 19] : List (Fin 32))) (h23 : r2 ≠ r3)
    (hlines : ∀ p ∈ badexLinePairs, ∃ q ∈ badexLinePairs,
      bitInLine (bitVec5Mul p.1 ![r0, r1, r2, r3, r4]) q = true ∧
      bitInLine (bitVec5Mul p.2 ![r0, r1, r2, r3, r4]) q = true) :
    ∃ i j : Fin 3, i ≠ j ∧ ![r0, r1, r2, r3, r4] = badexBitMat i j := by
  have hdec : (([1, 2, 16, 19] : List (Fin 32)).all fun a0 ↦
      ([1, 2, 16, 19] : List (Fin 32)).all fun a1 ↦
      ([4, 8, 12] : List (Fin 32)).all fun a2 ↦
      ([4, 8, 12] : List (Fin 32)).all fun a3 ↦
      ([1, 2, 16, 19] : List (Fin 32)).all fun a4 ↦
        let B : Fin 5 → Fin 32 := ![a0, a1, a2, a3, a4]
        !(a2 != a3 && badexLinePairs.all fun p ↦ badexLinePairs.any fun q ↦
          bitInLine (bitVec5Mul p.1 B) q && bitInLine (bitVec5Mul p.2 B) q) ||
        (List.finRange 3).any fun i ↦ (List.finRange 3).any fun j ↦
          i != j && (List.finRange 5).all fun r ↦ B r == badexBitMat i j r) = true := by
    decide
  have h5 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hdec r0 h0) r1 h1) r2 h2) r3 h3) r4 h4
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Bool.and_eq_true,
    bne_iff_ne, ne_eq, List.any_eq_true, List.all_eq_true, beq_iff_eq] at h5
  obtain ⟨i, _, j, _, hij, hB⟩ := h5.resolve_left (fun hneg ↦ hneg ⟨h23, hlines⟩)
  exact ⟨i, j, hij, funext fun r ↦ hB r (List.mem_finRange r)⟩

private lemma permToStab_bijective : Function.Bijective permToStab := by
  refine ⟨fun σ₁ σ₂ h ↦ ?_, fun g ↦ ?_⟩
  · have hm : badexMat (σ₁⁻¹ 0) (σ₁⁻¹ 1) = badexMat (σ₂⁻¹ 0) (σ₂⁻¹ 1) :=
      congrArg (fun x : stabilizerGL badexLines ↦ x.1.1) h
    have hinj : Function.Injective ellVecs := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
    have h0 : σ₁⁻¹ 0 = σ₂⁻¹ 0 := hinj (congrFun hm 2)
    have h1 : σ₁⁻¹ 1 = σ₂⁻¹ 1 := hinj (congrFun hm 3)
    have hinv : σ₁⁻¹ = σ₂⁻¹ := Equiv.ext fun i ↦ by
      rw [perm_inv_eq_eval3 σ₁, perm_inv_eq_eval3 σ₂, h0, h1]
    simpa using congrArg (fun τ : Equiv.Perm (Fin 3) ↦ τ⁻¹) hinv
  · let B : Fin 5 → Fin 32 := matrix5ToBit g.1.1
    have hBeq : ![B 0, B 1, B 2, B 3, B 4] = B := funext fun r ↦ by fin_cases r <;> rfl
    have hell_eq : badexEll = lineOfBits 4 8 := by
      rw [badexEll_def, coe_badexP3, coe_badexP4, ← Submodule.span_union, Set.singleton_union,
        lineOfBits_def, symm_bit_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 1, 0, 0] = 4),
        symm_bit_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 0, 1, 0] = 8)]
    have hmap_ell_iff : ∀ r : Fin 5,
        (mapVertex (rowEquiv g.1) (lineVertex (ZMod 2) (single_one_ne_zero r))).1 ≤ badexEll ↔
          (lineVertex (ZMod 2) (single_one_ne_zero r)).1 ≤ badexEll := fun r ↦ by
      rw [coe_mapVertex]; conv_lhs => rhs; rw [← stabilizer_preserves_badexEll g.2]
      exact map_le_map_iff _ _ _
    have hsingle_ell : ∀ r : Fin 5, r = 2 ∨ r = 3 → B r ∈ ([4, 8, 12] : List (Fin 32)) :=
      fun r hr ↦ by
        have hPr : (lineVertex (ZMod 2) (single_one_ne_zero r)).1 ≤ badexEll := by
          rw [hell_eq, le_lineOfBits_iff, bitOfVtx_lineVertex]; rcases hr with rfl | rfl <;> decide
        have himg := (hmap_ell_iff r).mpr hPr
        rw [hell_eq, le_lineOfBits_iff, bitOfVtx_map_single] at himg
        have hdec : (List.finRange 32).all (fun k ↦ k == 0 ||
            !bitInLine k (4, 8) || k ∈ ([4, 8, 12] : List (Fin 32))) = true := by decide
        have hk := List.all_eq_true.mp hdec (B r) (List.mem_finRange _)
        simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, beq_iff_eq,
          decide_eq_true_eq] at hk
        exact hk.resolve_left (not_or.mpr ⟨by
          dsimp only [B]; rw [← bitOfVtx_map_single g.1 r]; exact bitOfVtx_ne_zero _,
          not_not.mpr himg⟩)
    have h23 : B 2 ≠ B 3 := fun heq ↦ by
      have hm := bitOfVtx_injective ((bitOfVtx_map_single g.1 2).trans
        (heq.trans (bitOfVtx_map_single g.1 3).symm))
      have hp := congrArg bitOfVtx ((mapVertex (rowEquiv g.1)).injective hm)
      rw [bitOfVtx_lineVertex, bitOfVtx_lineVertex] at hp; exact absurd hp (by decide)
    have hsingle_q : ∀ r : Fin 5, r = 0 ∨ r = 1 ∨ r = 4 →
        B r ∈ ([1, 2, 16, 19] : List (Fin 32)) := fun r hr ↦ by
      let Pr := lineVertex (ZMod 2) (single_one_ne_zero r)
      have hPrQ : Pr ∈ badexQ := by
        rw [mem_badexQ_iff_bit, bitOfVtx_lineVertex]; rcases hr with rfl | rfl | rfl <;> decide
      have hnot_ell : ¬ Pr.1 ≤ badexEll := by
        rw [hell_eq, le_lineOfBits_iff, bitOfVtx_lineVertex]; rcases hr with rfl | rfl | rfl <;>
          decide
      have himgQ := (mem_badexQ_iff_bit _).mp ((mapVertex_mem_badexQ_iff g.2 Pr).mpr hPrQ)
      have hnot_bit : bitInLine (B r) (4, 8) = false := by
        dsimp only [B]
        rw [← bitOfVtx_map_single g.1 r, ← Bool.not_eq_true, ← le_lineOfBits_iff, ← hell_eq]
        exact fun h ↦ hnot_ell ((hmap_ell_iff r).mp h)
      have hq_mem : B r ∈ badexQBits := by
        dsimp only [B]; rw [← bitOfVtx_map_single g.1 r]; exact himgQ
      have hdec : badexQBits.all (fun k ↦
          bitInLine k (4, 8) || k ∈ ([1, 2, 16, 19] : List (Fin 32))) = true := by decide
      have hk := List.all_eq_true.mp hdec (B r) hq_mem
      simp only [Bool.or_eq_true, decide_eq_true_eq, hnot_bit, Bool.false_eq_true, false_or] at hk
      exact hk
    have hlines : ∀ p ∈ badexLinePairs, ∃ q ∈ badexLinePairs,
        bitInLine (bitVec5Mul p.1 B) q = true ∧
        bitInLine (bitVec5Mul p.2 B) q = true := fun p hp ↦ by
      have himg : (lineOfBits p.1 p.2).map (rowEquiv g.1).toLinearMap ∈ badexLines :=
        (mem_stabilizerGL_iff.mp g.2).subset
          (Set.mem_image_of_mem _ (badexLines_eq_image.symm.subset ⟨p, hp, rfl⟩))
      rw [map_lineOfBits_eq] at himg
      obtain ⟨q, hq, hqeq⟩ := (Set.mem_image _ _ _).mp (badexLines_eq_image.subset himg)
      have hmem : ∀ c : Fin 32, c ≠ 0 → vec5Equiv.symm (bitVec5Mul c B) ∈ lineOfBits q.1 q.2 →
          bitInLine (bitVec5Mul c B) q = true := fun c hc0 hle ↦ by
        have hnz : bitVec5Mul c B ≠ 0 := fun hz ↦
          symm_bit_ne_zero hc0 ((LinearEquiv.map_eq_zero_iff (rowEquiv g.1)).mp (by
            apply vec5Equiv.injective; rw [vec5Equiv_zero]
            change vec5Equiv (vec5Equiv.symm c ᵥ* g.1.1) = 0
            rw [vec5Equiv_vecMul, vec5Equiv.apply_symm_apply]; exact hz))
        rwa [← lineVertex_le_iff_mem (symm_bit_ne_zero hnz), le_lineOfBits_iff,
          bitOfVtx_lineVertex (symm_bit_ne_zero hnz), vec5Equiv.apply_symm_apply] at hle
      refine ⟨q, hq, hmem p.1 (badexLinePairs_valid _ hp).1
          (hqeq ▸ Submodule.subset_span (Set.mem_insert _ _)),
        hmem p.2 (badexLinePairs_valid _ hp).2.1
          (hqeq ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩
    obtain ⟨i, j, hij, hB_eq⟩ := badex_stab_candidates (B 0) (B 1) (B 2) (B 3) (B 4)
      (hsingle_q 0 (Or.inl rfl)) (hsingle_q 1 (Or.inr (Or.inl rfl)))
      (hsingle_ell 2 (Or.inl rfl)) (hsingle_ell 3 (Or.inr rfl))
      (hsingle_q 4 (Or.inr (Or.inr rfl))) h23 (by simpa only [hBeq] using hlines)
    have hf_gen : ∀ (a b : Fin 3), a ≠ b → Function.Injective ![a, b, other3 a b] := by
      intro a b hab x y hxy; revert hab hxy; revert a b x y; decide
    let τ : Equiv.Perm (Fin 3) := Equiv.ofBijective ![i, j, other3 i j]
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf_gen i j hij, rfl⟩)
    refine ⟨τ⁻¹, Subtype.ext (Matrix.GeneralLinearGroup.ext fun r c ↦ ?_)⟩
    have hmat : matrix5ToBit (permToStab τ⁻¹).1.1 = matrix5ToBit g.1.1 := by
      change matrix5ToBit (badexMat ((τ⁻¹)⁻¹ 0) ((τ⁻¹)⁻¹ 1)) = B
      rw [inv_inv, matrix5ToBit_badexMat]; exact hBeq ▸ hB_eq.symm
    exact congrFun (congrFun (matrix5ToBit_injective hmat) r) c

/-- The stabilizer of `badexLines` in $\mathrm{GL}(5, 2)$ is isomorphic to $S_3$. -/
theorem stabilizerGL_badexLines_nonempty_mulEquiv_perm :
    Nonempty (stabilizerGL badexLines ≃* Equiv.Perm (Fin 3)) :=
  ⟨(MulEquiv.ofBijective permToStab permToStab_bijective).symm⟩

/-- $|\mathrm{Stab}_{\mathrm{GL}(5, 2)}(\mathcal{R})| = 6$. -/
theorem natCard_stabilizerGL_badexLines : Nat.card (stabilizerGL badexLines) = 6 := by
  obtain ⟨e⟩ := stabilizerGL_badexLines_nonempty_mulEquiv_perm
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

/-- The projective stabilizer of `badexLines` in $\mathrm{PGL}(5, 2)$ is isomorphic to $S_3$. -/
theorem stabilizerPGL_badexLines_nonempty_mulEquiv_perm :
    Nonempty (stabilizerPGL badexLines ≃* Equiv.Perm (Fin 3)) := by
  obtain ⟨e⟩ := stabilizerGL_badexLines_nonempty_mulEquiv_perm
  exact ⟨(stabilizerGL_mulEquiv_stabilizerPGL badexLines).symm.trans e⟩

/-- $|\mathrm{Stab}_{\mathrm{PGL}(5, 2)}(\mathcal{R})| = 6$. -/
theorem natCard_stabilizerPGL_badexLines : Nat.card (stabilizerPGL badexLines) = 6 := by
  rw [natCard_stabilizerPGL, natCard_stabilizerGL_badexLines]

/-- First solid $\langle m, P_3, P_2 + P_4 \rangle$ containing a unique line of `badexLines`. -/
noncomputable def badexSolid1 : Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
  badexM ⊔ badexP3.1 ⊔ (ZMod 2) ∙ ![0, 1, 0, 1, 0]

/-- Second solid $\langle m, P_4, P_3 + P_5 \rangle$ containing a unique line of `badexLines`. -/
noncomputable def badexSolid2 : Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
  badexM ⊔ badexP4.1 ⊔ (ZMod 2) ∙ ![0, 0, 1, 0, 1]

/-- Third solid $\langle m, P_7, P_3 + P_6 \rangle$ containing a unique line of `badexLines`. -/
noncomputable def badexSolid3 : Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
  badexM ⊔ badexP7.1 ⊔ (ZMod 2) ∙ ![1, 1, 1, 0, 1]

lemma badexSolid1_def : badexSolid1 = badexM ⊔ badexP3.1 ⊔ (ZMod 2) ∙ ![0, 1, 0, 1, 0] := by
  unfold badexSolid1; rfl
lemma badexSolid2_def : badexSolid2 = badexM ⊔ badexP4.1 ⊔ (ZMod 2) ∙ ![0, 0, 1, 0, 1] := by
  unfold badexSolid2; rfl
lemma badexSolid3_def : badexSolid3 = badexM ⊔ badexP7.1 ⊔ (ZMod 2) ∙ ![1, 1, 1, 0, 1] := by
  unfold badexSolid3; rfl

private def dotZeroBit (c k : Fin 32) : Bool :=
  (List.finRange 5).foldl
    (fun acc i ↦ if (((c.1 &&& k.1) >>> i.1) &&& 1) == 1 then !acc else acc) true

private lemma dotZeroBit_eq_true_iff (c k : Fin 32) :
    dotZeroBit c k = true ↔ vec5Equiv.symm c ⬝ᵥ vec5Equiv.symm k = 0 := by
  revert c k; decide

private def solidOfNormal (c : Fin 5 → ZMod 2) : Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
  LinearMap.ker
    ({ toFun := fun v ↦ c ⬝ᵥ v
       map_add' := fun u v ↦ by simp [dotProduct_add]
       map_smul' := fun a v ↦ by simp [dotProduct_smul, smul_eq_mul] } :
      (Fin 5 → ZMod 2) →ₗ[ZMod 2] ZMod 2)

private lemma mem_solidOfNormal_iff (c v : Fin 5 → ZMod 2) :
    v ∈ solidOfNormal c ↔ c ⬝ᵥ v = 0 := Iff.rfl

private lemma finrank_solidOfNormal {c : Fin 5 → ZMod 2} (hc : c ≠ 0) :
    Module.finrank (ZMod 2) (solidOfNormal c) = 4 := by
  let f : (Fin 5 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v ↦ c ⬝ᵥ v
      map_add' := fun u v ↦ by simp [dotProduct_add]
      map_smul' := fun a v ↦ by simp [dotProduct_smul, smul_eq_mul] }
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  have hi1 : c i = 1 := (zmod_two_eq_zero_or_one (c i)).resolve_left hi
  have hr : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr fun y ↦
    ⟨y • Pi.single i 1, by simp [f, hi1]⟩
  have hd := LinearMap.finrank_range_add_finrank_ker f
  have hker : LinearMap.ker f = solidOfNormal c := rfl
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun, hker] at hd; omega

private lemma eq_solidOfNormal_of_finrank_four {S : Submodule (ZMod 2) (Fin 5 → ZMod 2)}
    (hS : Module.finrank (ZMod 2) S = 4) :
    ∃ c : Fin 5 → ZMod 2, c ≠ 0 ∧ S = solidOfNormal c := by
  have hq := Submodule.finrank_quotient_add_finrank S (R := ZMod 2) (M := Fin 5 → ZMod 2)
  rw [hS, Module.finrank_fin_fun] at hq
  let e : ((Fin 5 → ZMod 2) ⧸ S) ≃ₗ[ZMod 2] ZMod 2 :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_self]; omega)
  let g : (Fin 5 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := e.toLinearMap.comp (Submodule.mkQ S)
  let c : Fin 5 → ZMod 2 := fun i ↦ g (Pi.single i 1)
  have hdot : ∀ v : Fin 5 → ZMod 2, g v = c ⬝ᵥ v := fun v ↦ by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, c, mul_comm]
  have hker : LinearMap.ker g = S := by ext v; simp [g]
  have hc : c ≠ 0 := fun hc0 ↦ by
    have htop : S = ⊤ := hker ▸ LinearMap.ker_eq_top.mpr (LinearMap.ext fun v ↦ by
      simp [hdot v, hc0])
    have h5 := congrArg (fun U : Submodule (ZMod 2) (Fin 5 → ZMod 2) ↦ Module.finrank (ZMod 2) U)
      htop
    rw [hS, finrank_top, Module.finrank_fin_fun] at h5; omega
  exact ⟨c, hc, by rw [← hker]; ext v; rw [LinearMap.mem_ker, hdot v, mem_solidOfNormal_iff]⟩

private lemma badexSolid_eq_normal_of_gens {P : Vertex (ZMod 2) (Fin 5 → ZMod 2)}
    {p d : Fin 5 → ZMod 2} (hP : P.1 = (ZMod 2) ∙ p) (c : Fin 32)
    (hc : (vec5Equiv.symm c ⬝ᵥ ![1, 1, 0, 0, 0] == 0) &&
          (vec5Equiv.symm c ⬝ᵥ ![1, 0, 0, 0, 1] == 0) &&
          (vec5Equiv.symm c ⬝ᵥ p == 0) && (vec5Equiv.symm c ⬝ᵥ d == 0) = true)
    (hgen : ∀ v : Fin 5 → ZMod 2, vec5Equiv.symm c ⬝ᵥ v = 0 →
      ∃ k1 k2 k3 k4 : ZMod 2,
        v = k1 • ![1, 1, 0, 0, 0] + k2 • ![1, 0, 0, 0, 1] + k3 • p + k4 • d) :
    badexM ⊔ P.1 ⊔ (ZMod 2) ∙ d = solidOfNormal (vec5Equiv.symm c) := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  apply le_antisymm
  · refine sup_le (sup_le ?_ ?_) ?_
    · rw [badexM_def, Submodule.span_le]; rintro x (rfl | rfl)
      · exact hc.1.1.1
      · exact hc.1.1.2
    · rw [hP, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        mem_solidOfNormal_iff]; exact hc.1.2
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        mem_solidOfNormal_iff]; exact hc.2
  · intro v hv; obtain ⟨k1, k2, k3, k4, rfl⟩ := hgen v hv
    refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.add_mem _
        (Submodule.smul_mem _ _ (by
          rw [badexM_def]; exact Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (by
          rw [badexM_def]; exact Submodule.subset_span (Set.mem_insert_of_mem _
            (Set.mem_singleton _))))))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (by
        rw [hP]; exact Submodule.mem_span_singleton_self p)))))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self d)))

private lemma badexSolid1_eq_normal : badexSolid1 = solidOfNormal (vec5Equiv.symm 27) := by
  rw [badexSolid1_def]
  exact badexSolid_eq_normal_of_gens coe_badexP3 27 (by decide) fun v hv ↦
    ⟨v 1 + v 3, v 4, v 2, v 3, by revert v hv; decide⟩

private lemma badexSolid2_eq_normal : badexSolid2 = solidOfNormal (vec5Equiv.symm 23) := by
  rw [badexSolid2_def]
  exact badexSolid_eq_normal_of_gens coe_badexP4 23 (by decide) fun v hv ↦
    ⟨v 1, v 2 + v 4, v 3, v 2, by revert v hv; decide⟩

private lemma badexSolid3_eq_normal : badexSolid3 = solidOfNormal (vec5Equiv.symm 31) := by
  rw [badexSolid3_def]
  exact badexSolid_eq_normal_of_gens coe_badexP7 31 (by decide) fun v hv ↦
    ⟨v 1 + v 2 + v 3, v 4 + v 2 + v 3, v 3, v 2 + v 3, by revert v hv; decide⟩

@[simp, grind =] lemma mem_badexSolid1_iff {v : Fin 5 → ZMod 2} :
    v ∈ badexSolid1 ↔ v 0 + v 1 + v 3 + v 4 = 0 := by
  rw [badexSolid1_eq_normal, mem_solidOfNormal_iff,
    symm_bit_eq (by decide : vec5Equiv ![(1 : ZMod 2), 1, 0, 1, 1] = 27)]
  simp [dotProduct, Fin.sum_univ_five]

@[simp, grind =] lemma mem_badexSolid2_iff {v : Fin 5 → ZMod 2} :
    v ∈ badexSolid2 ↔ v 0 + v 1 + v 2 + v 4 = 0 := by
  rw [badexSolid2_eq_normal, mem_solidOfNormal_iff,
    symm_bit_eq (by decide : vec5Equiv ![(1 : ZMod 2), 1, 1, 0, 1] = 23)]
  simp [dotProduct, Fin.sum_univ_five]

@[simp, grind =] lemma mem_badexSolid3_iff {v : Fin 5 → ZMod 2} :
    v ∈ badexSolid3 ↔ v 0 + v 1 + v 2 + v 3 + v 4 = 0 := by
  rw [badexSolid3_eq_normal, mem_solidOfNormal_iff,
    symm_bit_eq (by decide : vec5Equiv ![(1 : ZMod 2), 1, 1, 1, 1] = 31)]
  simp [dotProduct, Fin.sum_univ_five]

private lemma lineOfBits_le_solidOfNormal_iff (c : Fin 32) (p : Fin 32 × Fin 32) :
    lineOfBits p.1 p.2 ≤ solidOfNormal (vec5Equiv.symm c) ↔
      dotZeroBit c p.1 = true ∧ dotZeroBit c p.2 = true := by
  rw [lineOfBits_def, Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff,
    SetLike.mem_coe, SetLike.mem_coe, mem_solidOfNormal_iff, mem_solidOfNormal_iff,
    dotZeroBit_eq_true_iff, dotZeroBit_eq_true_iff]

private lemma vertex_le_solidOfNormal_iff (c : Fin 32) (P : Vertex (ZMod 2) (Fin 5 → ZMod 2)) :
    P.1 ≤ solidOfNormal (vec5Equiv.symm c) ↔ dotZeroBit c (bitOfVtx P) = true := by
  rw [vertex_le_iff_nonzeroVec5_mem, mem_solidOfNormal_iff, dotZeroBit_eq_true_iff, bitOfVtx,
    vec5Equiv.symm_apply_apply]

private lemma ncard_badexLines_le_solid_eq_length (c : Fin 32) :
    ({e ∈ badexLines | e ≤ solidOfNormal (vec5Equiv.symm c)}).ncard =
      (badexLinePairs.filter (fun p ↦ dotZeroBit c p.1 && dotZeroBit c p.2)).length := by
  rw [← ncard_lineOfBits_filter]; congr 1; ext e
  simp only [Set.mem_ofPred_eq, badexLines_eq_image, Set.mem_image, Bool.and_eq_true,
    ← lineOfBits_le_solidOfNormal_iff]
  exact ⟨by rintro ⟨⟨p, hp, rfl⟩, hle⟩; exact ⟨⟨p, hp, rfl⟩, p, hp, hle, rfl⟩,
    by rintro ⟨he, p, hp, hle, rfl⟩; exact ⟨he, hle⟩⟩

/-- The three solids `badexSolid1`, `badexSolid2`, `badexSolid3` are precisely the solids of
$\mathrm{PG}(4, 2)$ containing a unique line of `badexLines`. Each has dimension `4`, contains
`badexM`, contains neither `badexGamma` nor `badexEll`, meets `badexEll` in a single point,
meets `badexQ` in a single point (lying on that unique line and outside `badexGamma`). -/
theorem badexSolid_characterization :
    {S : Submodule (ZMod 2) (Fin 5 → ZMod 2) |
        Module.finrank (ZMod 2) S = 4 ∧ ({e ∈ badexLines | e ≤ S}).ncard = 1} =
      {badexSolid1, badexSolid2, badexSolid3} ∧
    ∀ S ∈ ({badexSolid1, badexSolid2, badexSolid3} :
        Set (Submodule (ZMod 2) (Fin 5 → ZMod 2))),
      Module.finrank (ZMod 2) S = 4 ∧ ({e ∈ badexLines | e ≤ S}).ncard = 1 ∧
      badexM ≤ S ∧ ¬ badexGamma ≤ S ∧ ¬ badexEll ≤ S ∧
      ({P ∈ badexQ | P.1 ≤ S}).ncard = 1 ∧
      ({P ∈ badexQ | P.1 ≤ badexGamma ∧ P.1 ≤ S} = ∅) ∧
      ({P : Vertex (ZMod 2) (Fin 5 → ZMod 2) | P.1 ≤ badexEll ∧ P.1 ≤ S}).ncard = 1 ∧
      (∀ e ∈ badexLines, e ≤ S → ({P ∈ badexQ | P.1 ≤ e}).ncard = 1) := by
  have hdec1 : (List.finRange 32).all (fun c ↦ (c == 0) ||
      (((badexLinePairs.filter (fun p ↦ dotZeroBit c p.1 && dotZeroBit c p.2)).length == 1) ==
        (c == 27 || c == 23 || c == 31))) = true := by decide
  have hchar : ∀ c : Fin 32, c ≠ 0 →
      ((badexLinePairs.filter (fun p ↦ dotZeroBit c p.1 && dotZeroBit c p.2)).length = 1 ↔
        c = 27 ∨ c = 23 ∨ c = 31) := fun c hc ↦ by
    have h := List.all_eq_true.mp hdec1 c (List.mem_finRange _)
    simp only [Bool.or_eq_true, beq_iff_eq, hc, false_or] at h
    simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using congrArg (· = true) h
  have hset : {S : Submodule (ZMod 2) (Fin 5 → ZMod 2) |
      Module.finrank (ZMod 2) S = 4 ∧ ({e ∈ badexLines | e ≤ S}).ncard = 1} =
      {badexSolid1, badexSolid2, badexSolid3} := by
    ext S; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hdim, h1⟩
      obtain ⟨v, hv, rfl⟩ := eq_solidOfNormal_of_finrank_four hdim
      let c := vec5Equiv v
      have hc : c ≠ 0 := fun h ↦ hv ((vec5Equiv_eq_zero_iff v).mp h)
      have hvs : solidOfNormal v = solidOfNormal (vec5Equiv.symm c) := by
        simp [c, vec5Equiv.symm_apply_apply]
      rw [hvs, ncard_badexLines_le_solid_eq_length] at h1
      rcases (hchar c hc).mp h1 with h27 | h23 | h31
      · left; rw [hvs, h27, ← badexSolid1_eq_normal]
      · right; left; rw [hvs, h23, ← badexSolid2_eq_normal]
      · right; right; rw [hvs, h31, ← badexSolid3_eq_normal]
    · rintro (rfl | rfl | rfl)
      · rw [badexSolid1_eq_normal, ncard_badexLines_le_solid_eq_length]
        exact ⟨finrank_solidOfNormal (symm_bit_ne_zero (by decide)),
          (hchar 27 (by decide)).mpr (Or.inl rfl)⟩
      · rw [badexSolid2_eq_normal, ncard_badexLines_le_solid_eq_length]
        exact ⟨finrank_solidOfNormal (symm_bit_ne_zero (by decide)),
          (hchar 23 (by decide)).mpr (Or.inr (Or.inl rfl))⟩
      · rw [badexSolid3_eq_normal, ncard_badexLines_le_solid_eq_length]
        exact ⟨finrank_solidOfNormal (symm_bit_ne_zero (by decide)),
          (hchar 31 (by decide)).mpr (Or.inr (Or.inr rfl))⟩
  refine ⟨hset, fun S hS ↦ ?_⟩
  have h1 := hset ▸ hS
  have hprop_c : ∀ c ∈ ([27, 23, 31] : List (Fin 32)),
      let U := solidOfNormal (vec5Equiv.symm c)
      badexM ≤ U ∧ ¬ badexGamma ≤ U ∧ ¬ badexEll ≤ U ∧
      ({P ∈ badexQ | P.1 ≤ U}).ncard = 1 ∧
      ({P ∈ badexQ | P.1 ≤ badexGamma ∧ P.1 ≤ U} = ∅) ∧
      ({P : Vertex (ZMod 2) (Fin 5 → ZMod 2) | P.1 ≤ badexEll ∧ P.1 ≤ U}).ncard = 1 ∧
      (∀ e ∈ badexLines, e ≤ U → ({P ∈ badexQ | P.1 ≤ e}).ncard = 1) := fun c hc ↦ by
    have hflt_q : (List.finRange 32).filter (fun k ↦ k != 0 && ((k ∈ badexQBits) &&
        dotZeroBit c k)) = badexQBits.filter (fun k ↦ dotZeroBit c k) := by revert c hc; decide
    have hflt_ell : (List.finRange 32).filter (fun k ↦ k != 0 &&
        ((k ∈ ([4, 8, 12] : List (Fin 32))) && dotZeroBit c k)) =
        ([4, 8, 12] : List (Fin 32)).filter (fun k ↦ dotZeroBit c k) := by revert c hc; decide
    have hflt_p : ∀ p ∈ badexLinePairs, ((List.finRange 32).filter (fun k ↦ k != 0 &&
        ((k ∈ badexQBits) && bitInLine k p))).length =
        (badexQBits.filter (fun k ↦ bitInLine k p)).length := fun p hp ↦ by
      have hdec : badexLinePairs.all (fun p ↦ ((List.finRange 32).filter (fun k ↦ k != 0 &&
          ((k ∈ badexQBits) && bitInLine k p))).length ==
          (badexQBits.filter (fun k ↦ bitInLine k p)).length) = true := by decide
      exact beq_iff_eq.mp (List.all_eq_true.mp hdec p hp)
    have hnb_dec : ([4, 8, 12] : List (Fin 32)).all (fun k ↦
        !(decide (vec5Equiv.symm k 2 = 0 ∧ vec5Equiv.symm k 3 = 0))) = true := by decide
    have hM_dec : ([27, 23, 31] : List (Fin 32)).all (fun c ↦
        dotZeroBit c 3 && dotZeroBit c 17 && !dotZeroBit c 1 &&
        !(dotZeroBit c 4 && dotZeroBit c 8) &&
        ((badexQBits.filter (fun k ↦ dotZeroBit c k)).length == 1) &&
        ((badexQBits.filter (fun k ↦ !(k ∈ ([4, 8, 12] : List (Fin 32))) &&
          dotZeroBit c k)).length == 0) &&
        (([4, 8, 12] : List (Fin 32)).filter (fun k ↦ dotZeroBit c k)).length == 1 &&
        ((badexLinePairs.filter (fun p ↦ dotZeroBit c p.1 && dotZeroBit c p.2)).all fun p ↦
          (badexQBits.filter (fun k ↦ bitInLine k p)).length == 1)) = true := by decide
    have hd := List.all_eq_true.mp hM_dec c hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, beq_iff_eq,
      List.length_eq_zero_iff, List.all_eq_true] at hd
    rcases hd with ⟨⟨⟨⟨⟨⟨⟨h3, h17⟩, h1_not⟩, h48⟩, hqlen⟩, hqgam⟩, helllen⟩, hlines⟩
    have hMle : badexM ≤ solidOfNormal (vec5Equiv.symm c) := fun v hv ↦ by
      rw [mem_badexM_iff] at hv
      have h3m : ![1, 1, 0, 0, 0] ∈ solidOfNormal (vec5Equiv.symm c) := by
        rw [← symm_bit_eq (by decide : vec5Equiv ![(1 : ZMod 2), 1, 0, 0, 0] = 3),
          mem_solidOfNormal_iff, ← dotZeroBit_eq_true_iff]; exact h3
      have h17m : ![1, 0, 0, 0, 1] ∈ solidOfNormal (vec5Equiv.symm c) := by
        rw [← symm_bit_eq (by decide : vec5Equiv ![(1 : ZMod 2), 0, 0, 0, 1] = 17),
          mem_solidOfNormal_iff, ← dotZeroBit_eq_true_iff]; exact h17
      rcases hv with rfl | rfl | rfl | rfl
      · exact Submodule.zero_mem _
      · exact h3m
      · exact h17m
      · exact (show ![0, 1, 0, 0, 1] = ![(1 : ZMod 2), 1, 0, 0, 0] + ![1, 0, 0, 0, 1] by decide) ▸
          Submodule.add_mem _ h3m h17m
    have hngam : ¬ badexGamma ≤ solidOfNormal (vec5Equiv.symm c) := fun hle ↦
      h1_not ((dotZeroBit_eq_true_iff c 1).mpr (hle (by
        rw [symm_bit_eq (by decide : vec5Equiv ![(1 : ZMod 2), 0, 0, 0, 0] = 1),
          mem_badexGamma_iff]; decide)))
    have hnell : ¬ badexEll ≤ solidOfNormal (vec5Equiv.symm c) := fun hle ↦
      h48 ((Bool.and_eq_true _ _).mpr
        ⟨(dotZeroBit_eq_true_iff c 4).mpr (hle (by
          rw [symm_bit_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 1, 0, 0] = 4),
            mem_badexEll_iff]; simp)),
         (dotZeroBit_eq_true_iff c 8).mpr (hle (by
          rw [symm_bit_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 0, 1, 0] = 8),
            mem_badexEll_iff]; simp))⟩)
    have hq1 : ({P ∈ badexQ | P.1 ≤ solidOfNormal (vec5Equiv.symm c)}).ncard = 1 := by
      rw [show {P ∈ badexQ | P.1 ≤ solidOfNormal (vec5Equiv.symm c)} =
          {P | P ∈ badexQ ∧ P.1 ≤ solidOfNormal (vec5Equiv.symm c)} from rfl,
        ncard_vtx_of_bitPred _ (fun k ↦ (k ∈ badexQBits) && dotZeroBit c k) fun P ↦ by
          rw [mem_badexQ_iff_bit, vertex_le_solidOfNormal_iff]; simp]
      rw [hflt_q]; exact hqlen
    have hdisj : {P ∈ badexQ | P.1 ≤ badexGamma ∧ P.1 ≤ solidOfNormal (vec5Equiv.symm c)} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; rintro P ⟨hPQ, hPg, hPc⟩
      have hnb : ¬ bitOfVtx P ∈ ([4, 8, 12] : List (Fin 32)) := fun h48m ↦ by
        rw [vertex_le_iff_nonzeroVec5_mem, mem_badexGamma_iff,
          show (nonzeroVec5EquivVertex.symm P).1 = vec5Equiv.symm (bitOfVtx P) by
            rw [bitOfVtx, vec5Equiv.symm_apply_apply]] at hPg
        have hn := List.all_eq_true.mp hnb_dec (bitOfVtx P) h48m
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hn; exact hn hPg
      have hmem : bitOfVtx P ∈ badexQBits.filter
          (fun k ↦ !(k ∈ ([4, 8, 12] : List (Fin 32))) && dotZeroBit c k) :=
        List.mem_filter.mpr ⟨(mem_badexQ_iff_bit P).mp hPQ, Bool.and_eq_true _ _ |>.mpr
          ⟨by simpa using hnb, (vertex_le_solidOfNormal_iff c P).mp hPc⟩⟩
      rw [hqgam] at hmem; cases hmem
    have hell1 : ({P : Vertex (ZMod 2) (Fin 5 → ZMod 2) |
        P.1 ≤ badexEll ∧ P.1 ≤ solidOfNormal (vec5Equiv.symm c)}).ncard = 1 := by
      have hell_bits : ∀ P : Vertex (ZMod 2) (Fin 5 → ZMod 2),
          P.1 ≤ badexEll ↔ bitOfVtx P ∈ ([4, 8, 12] : List (Fin 32)) := fun P ↦ by
        rw [← Set.mem_ofPred_eq (p := fun Q : Vertex (ZMod 2) (Fin 5 → ZMod 2) ↦
          Q.1 ≤ badexEll), finrank_badexEll_and_vertices.2]
        have hb : bitOfVtx badexP3 = 4 ∧ bitOfVtx badexP4 = 8 ∧ bitOfVtx badexP7 = 12 := by
          simp only [badexP3_def, badexP4_def, badexP7_def, bitOfVtx_lineVertex]; decide
        simp [← bitOfVtx_injective.eq_iff, hb.1, hb.2.1, hb.2.2]
      rw [ncard_vtx_of_bitPred _ (fun k ↦ (k ∈ ([4, 8, 12] : List (Fin 32))) && dotZeroBit c k)
          fun P ↦ by rw [hell_bits, vertex_le_solidOfNormal_iff]; simp]
      rw [hflt_ell]; exact helllen
    have he1 : ∀ e ∈ badexLines, e ≤ solidOfNormal (vec5Equiv.symm c) →
        ({P ∈ badexQ | P.1 ≤ e}).ncard = 1 := fun e he heS ↦ by
      rw [badexLines_eq_image] at he; obtain ⟨p, hp, rfl⟩ := he
      rw [lineOfBits_le_solidOfNormal_iff] at heS
      have hlen := hlines p (List.mem_filter.mpr ⟨hp, Bool.and_eq_true _ _ |>.mpr heS⟩)
      rw [show {P ∈ badexQ | P.1 ≤ lineOfBits p.1 p.2} =
          {P | P ∈ badexQ ∧ P.1 ≤ lineOfBits p.1 p.2} from rfl,
        ncard_vtx_of_bitPred _ (fun k ↦ (k ∈ badexQBits) && bitInLine k p) fun P ↦ by
          rw [mem_badexQ_iff_bit, le_lineOfBits_iff]; simp]
      rw [hflt_p p hp]; exact hlen
    exact ⟨hMle, hngam, hnell, hq1, hdisj, hell1, he1⟩
  rcases hS with rfl | rfl | rfl
  · exact ⟨h1.1, h1.2, by rw [badexSolid1_eq_normal]; exact hprop_c 27 (by decide)⟩
  · exact ⟨h1.1, h1.2, by rw [badexSolid2_eq_normal]; exact hprop_c 23 (by decide)⟩
  · exact ⟨h1.1, h1.2, by rw [badexSolid3_eq_normal]; exact hprop_c 31 (by decide)⟩

/-- `stabilizerGL badexLines` preserves and acts transitively on
`{badexSolid1, badexSolid2, badexSolid3}`. -/
theorem badexSolid_stabilizerGL_action :
    (∀ g ∈ stabilizerGL badexLines,
      ∀ S ∈ ({badexSolid1, badexSolid2, badexSolid3} :
        Set (Submodule (ZMod 2) (Fin 5 → ZMod 2))),
      S.map (rowEquiv g).toLinearMap ∈ ({badexSolid1, badexSolid2, badexSolid3} :
        Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)))) ∧
    (∀ S₁ ∈ ({badexSolid1, badexSolid2, badexSolid3} :
        Set (Submodule (ZMod 2) (Fin 5 → ZMod 2))),
      ∀ S₂ ∈ ({badexSolid1, badexSolid2, badexSolid3} :
        Set (Submodule (ZMod 2) (Fin 5 → ZMod 2))),
      ∃ g ∈ stabilizerGL badexLines, S₁.map (rowEquiv g).toLinearMap = S₂) := by
  have hmap_le : ∀ (g : GL (Fin 5) (ZMod 2)) (c₁ c₂ : Fin 32), c₁ ≠ 0 → c₂ ≠ 0 →
      ((List.finRange 32).all fun k ↦ !dotZeroBit c₁ k ||
        dotZeroBit c₂ (bitVec5Mul k (matrix5ToBit g.1))) = true →
      (solidOfNormal (vec5Equiv.symm c₁)).map (rowEquiv g).toLinearMap =
        solidOfNormal (vec5Equiv.symm c₂) := fun g c₁ c₂ hc₁ hc₂ hdec ↦ by
    have : FiniteDimensional (ZMod 2) (solidOfNormal (vec5Equiv.symm c₂)) :=
      Module.finite_of_finrank_pos (by rw [finrank_solidOfNormal (symm_bit_ne_zero hc₂)]; decide)
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, mem_solidOfNormal_iff, ← vec5Equiv.symm_apply_apply v,
        ← dotZeroBit_eq_true_iff] at hv
      have hd := List.all_eq_true.mp hdec (vec5Equiv v) (List.mem_finRange _)
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, hv] at hd
      rw [mem_solidOfNormal_iff, LinearEquiv.coe_coe, rowEquiv_apply,
        ← vec5Equiv.symm_apply_apply (v ᵥ* g.1), ← dotZeroBit_eq_true_iff, vec5Equiv_vecMul]
      exact hd.resolve_left (not_not.mpr rfl)
    · rw [LinearEquiv.finrank_map_eq, finrank_solidOfNormal (symm_bit_ne_zero hc₁),
        finrank_solidOfNormal (symm_bit_ne_zero hc₂)]
  have hdec_stab : (List.finRange 3).all (fun i ↦ (List.finRange 3).all (fun j ↦
      (i == j) || ([27, 23, 31] : List (Fin 32)).all (fun c₁ ↦
        ([27, 23, 31] : List (Fin 32)).any (fun c₂ ↦ (List.finRange 32).all fun k ↦
          !dotZeroBit c₁ k || dotZeroBit c₂ (bitVec5Mul k (badexBitMat i j)))))) = true := by
    decide
  have hdec_trans : ([27, 23, 31] : List (Fin 32)).all (fun c₁ ↦
      ([27, 23, 31] : List (Fin 32)).all (fun c₂ ↦
        (List.finRange 3).any (fun i ↦ (List.finRange 3).any (fun j ↦
          i != j && (List.finRange 32).all fun k ↦
            !dotZeroBit c₁ k || dotZeroBit c₂ (bitVec5Mul k (badexBitMat i j)))))) = true := by
    decide
  have hsolid_of_mem : ∀ S ∈ ({badexSolid1, badexSolid2, badexSolid3} :
      Set (Submodule (ZMod 2) (Fin 5 → ZMod 2))),
      ∃ c ∈ ([27, 23, 31] : List (Fin 32)), S = solidOfNormal (vec5Equiv.symm c) := by
    rintro S (rfl | rfl | rfl)
    · exact ⟨27, by decide, badexSolid1_eq_normal⟩
    · exact ⟨23, by decide, badexSolid2_eq_normal⟩
    · exact ⟨31, by decide, badexSolid3_eq_normal⟩
  have hmem_of_c : ∀ c ∈ ([27, 23, 31] : List (Fin 32)),
      solidOfNormal (vec5Equiv.symm c) ∈ ({badexSolid1, badexSolid2, badexSolid3} :
        Set (Submodule (ZMod 2) (Fin 5 → ZMod 2))) := by
    rintro c hc; rcases List.mem_cons.mp hc with rfl | hc
    · left; exact badexSolid1_eq_normal.symm
    · rcases List.mem_cons.mp hc with rfl | hc
      · right; left; exact badexSolid2_eq_normal.symm
      · rw [List.mem_singleton.mp hc]; right; right; exact badexSolid3_eq_normal.symm
  have hne0 : ∀ c ∈ ([27, 23, 31] : List (Fin 32)), c ≠ 0 := by
    intro c hc h0; rw [h0] at hc; revert hc; decide
  refine ⟨fun g hg S hS ↦ ?_, fun S₁ h₁ S₂ h₂ ↦ ?_⟩
  · obtain ⟨σ, hσ⟩ := permToStab_bijective.2 ⟨g, hg⟩
    have hg_eq : g = permToGL σ := congrArg Subtype.val hσ.symm
    subst hg_eq
    obtain ⟨c₁, hc₁, rfl⟩ := hsolid_of_mem S hS
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hdec_stab (σ⁻¹ 0) (List.mem_finRange _))
      (σ⁻¹ 1) (List.mem_finRange _)
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    have h2 := List.all_eq_true.mp (h1.resolve_left (σ⁻¹.injective.ne (by decide))) c₁ hc₁
    obtain ⟨c₂, hc₂, hdec⟩ := List.any_eq_true.mp h2
    rw [hmap_le (permToGL σ) c₁ c₂ (hne0 c₁ hc₁) (hne0 c₂ hc₂) (by
      simpa [permToGL, matrix5ToBit_badexMat] using hdec)]
    exact hmem_of_c c₂ hc₂
  · obtain ⟨c₁, hc₁, rfl⟩ := hsolid_of_mem S₁ h₁
    obtain ⟨c₂, hc₂, rfl⟩ := hsolid_of_mem S₂ h₂
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hdec_trans c₁ hc₁) c₂ hc₂
    simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
    obtain ⟨i, _, j, _, hij, hdec⟩ := h1
    have hf_gen : ∀ (a b : Fin 3), a ≠ b → Function.Injective ![a, b, other3 a b] := by
      intro a b hab x y hxy; revert hab hxy; revert a b x y; decide
    let τ : Equiv.Perm (Fin 3) := Equiv.ofBijective ![i, j, other3 i j]
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf_gen i j hij, rfl⟩)
    refine ⟨permToGL τ⁻¹, permToGL_mem_stabilizer τ⁻¹,
      hmap_le (permToGL τ⁻¹) c₁ c₂ (hne0 c₁ hc₁) (hne0 c₂ hc₂) ?_⟩
    simpa [permToGL, matrix5ToBit_badexMat, τ] using hdec

end ExampleBadex

end Papers.arxiv_2405_13230
