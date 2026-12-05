module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Gabrielle Tauscheck,
   "Distance Critical Graphs", arXiv:2405.09656, https://arxiv.org/abs/2405.09656, DOI:
   https://doi.org/10.1007/s00373-025-02943-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2405_09656.Basic

/-!
# Graph Products of Distance Critical Graphs

This module formalizes Section 4 of Joshua Cooper and Gabrielle Tauscheck,
*Distance Critical Graphs* (`arXiv:2405.09656`), establishing preservation of distance criticality
under Cartesian (`SimpleGraph.boxProd`), tensor (`SimpleGraph.tensorProd`), and strong
(`SimpleGraph.strongProd`) products, together with sharpness counterexamples.

## Main declarations

* `IsDistanceCritical.boxProd_left`, `IsDistanceCritical.boxProd_right`: Lemma
  `\label{cartesianprod}`, the Cartesian product $G \Box H$ of a distance critical graph $G$ with
  any graph $H$ is distance critical.
* `IsDistanceCritical.tensorProd`: Lemma `\label{tensorprod}`, the tensor product $G \times H$ of
  two distance critical graphs is distance critical.
* `IsDistanceCritical.strongProd`: Lemma `\label{strongprod}`, the strong product $G \boxtimes H$
  of two distance critical graphs is distance critical.
* `not_isDistanceCritical_tensorProd_cycleGraph_five_four`,
  `not_isDistanceCritical_strongProd_cycleGraph_five_four`: Counterexamples showing $C_5 \times C_4$
  and $C_5 \boxtimes C_4$ are not distance critical.

## Source correspondence

* `main.tex` (`\label{sec:products}`, lines 248–295):
  - Definition (lines 250–256) & Lemma `\label{cartesianprod}` (lines 258–264):
    `IsDistanceCritical.boxProd_left`, `IsDistanceCritical.boxProd_right`.
  - Definition (lines 266–268) & Lemma `\label{tensorprod}` (lines 270–276):
    `IsDistanceCritical.tensorProd`.
  - Definition (lines 278–284) & Lemma `\label{strongprod}` (lines 286–292):
    `IsDistanceCritical.strongProd`.
  - Remark (line 294): `not_isDistanceCritical_tensorProd_cycleGraph_five_four`,
    `not_isDistanceCritical_strongProd_cycleGraph_five_four`.

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2405_09656

section GraphProducts

variable {α β : Type*}

/-- **Lemma**: The Cartesian product $G \Box H$ of a distance critical
graph $G$ and any graph $H$ is distance critical. -/
theorem IsDistanceCritical.boxProd_left {G : SimpleGraph α} (hG : IsDistanceCritical G)
    (H : SimpleGraph β) : IsDistanceCritical (G □ H) := by
  rw [isDistanceCritical_iff_forall_hasDeterminingPair] at hG ⊢
  rintro ⟨v, w⟩
  obtain ⟨a, b, hab⟩ := hasDeterminingPair_def G v |>.mp (hG v)
  rw [hasDeterminingPair_def]
  refine ⟨(a, w), (b, w), ?_⟩
  rw [isDeterminingPair_def]
  refine ⟨fun h ↦ hab.ne (congrArg Prod.fst h), ?_, ?_, ?_, ?_⟩
  · simp [boxProd_adj, hab.not_adj]
  · simp [boxProd_adj, hab.adj_left]
  · simp [boxProd_adj, hab.adj_right]
  · rintro ⟨x, y⟩ hxa hxb
    simp only [boxProd_adj] at hxa hxb
    rcases hxa with ⟨hxaG, rfl⟩ | ⟨hyw, rfl⟩
    · rcases hxb with ⟨hxbG, _⟩ | ⟨hyw, _⟩
      · exact Prod.ext (hab.eq_of_adj hxaG hxbG) rfl
      · exact absurd hyw (H.loopless.irrefl _)
    · rcases hxb with ⟨habG, _⟩ | ⟨_, hab_eq⟩
      · exact absurd habG hab.not_adj
      · exact absurd hab_eq hab.ne

/-- The Cartesian product $G \Box H$ of any graph $G$ and a distance critical graph $H$ is
distance critical. -/
theorem IsDistanceCritical.boxProd_right (G : SimpleGraph α) {H : SimpleGraph β}
    (hH : IsDistanceCritical H) : IsDistanceCritical (G □ H) :=
  (Iso.isDistanceCritical_iff (boxProdComm G H)).mp (hH.boxProd_left G)

/-- **Lemma**: If $G$ and $H$ are both distance critical, then their
tensor product $G \times H$ (`SimpleGraph.tensorProd`) is also distance critical. -/
theorem IsDistanceCritical.tensorProd {G : SimpleGraph α} {H : SimpleGraph β}
    (hG : IsDistanceCritical G) (hH : IsDistanceCritical H) :
    IsDistanceCritical (G.tensorProd H) := by
  rw [isDistanceCritical_iff_forall_hasDeterminingPair] at hG hH ⊢
  rintro ⟨v, w⟩
  obtain ⟨a, b, hab⟩ := hasDeterminingPair_def G v |>.mp (hG v)
  obtain ⟨c, d, hcd⟩ := hasDeterminingPair_def H w |>.mp (hH w)
  rw [hasDeterminingPair_def]
  refine ⟨(a, c), (b, d), ?_⟩
  rw [isDeterminingPair_def]
  refine ⟨fun h ↦ hab.ne (congrArg Prod.fst h), ?_, ?_, ?_, ?_⟩
  · simp [SimpleGraph.tensorProd_adj, hab.not_adj]
  · rw [SimpleGraph.tensorProd_adj]
    exact ⟨hab.adj_left, hcd.adj_left⟩
  · rw [SimpleGraph.tensorProd_adj]
    exact ⟨hab.adj_right, hcd.adj_right⟩
  · rintro ⟨x, y⟩ hxa hxb
    rw [SimpleGraph.tensorProd_adj] at hxa hxb
    exact Prod.ext (hab.eq_of_adj hxa.1 hxb.1) (hcd.eq_of_adj hxa.2 hxb.2)

/-- **Lemma**: If $G$ and $H$ are both distance critical, then their
strong product $G \boxtimes H$ (`SimpleGraph.strongProd`) is also distance critical. -/
theorem IsDistanceCritical.strongProd {G : SimpleGraph α} {H : SimpleGraph β}
    (hG : IsDistanceCritical G) (hH : IsDistanceCritical H) :
    IsDistanceCritical (G ⊠ H) := by
  rw [isDistanceCritical_iff_forall_hasDeterminingPair] at hG hH ⊢
  rintro ⟨v, w⟩
  obtain ⟨a, b, hab⟩ := hasDeterminingPair_def G v |>.mp (hG v)
  obtain ⟨c, d, hcd⟩ := hasDeterminingPair_def H w |>.mp (hH w)
  have hne_ac_bd : (a, c) ≠ (b, d) := fun h ↦ hab.ne (congrArg Prod.fst h)
  have hne_vw_ac : (v, w) ≠ (a, c) := fun h ↦ hab.ne_left (congrArg Prod.fst h).symm
  have hne_vw_bd : (v, w) ≠ (b, d) := fun h ↦ hab.ne_right (congrArg Prod.fst h).symm
  rw [hasDeterminingPair_def]
  refine ⟨(a, c), (b, d), ?_⟩
  rw [isDeterminingPair_def]
  refine ⟨hne_ac_bd, ?_, ?_, ?_, ?_⟩
  · simp [SimpleGraph.strongProd_adj, hab.ne, hab.not_adj]
  · rw [SimpleGraph.strongProd_adj]
    exact ⟨hne_vw_ac, Or.inr hab.adj_left, Or.inr hcd.adj_left⟩
  · rw [SimpleGraph.strongProd_adj]
    exact ⟨hne_vw_bd, Or.inr hab.adj_right, Or.inr hcd.adj_right⟩
  · rintro ⟨x, y⟩ hxa hxb
    rw [SimpleGraph.strongProd_adj] at hxa hxb
    rcases hxa with ⟨_, hx1, hy1⟩
    rcases hxb with ⟨_, hx2, hy2⟩
    have hxG1 : G.Adj x a := by
      rcases hx1 with rfl | hx1
      · rcases hx2 with hab_eq | habG
        · exact absurd hab_eq hab.ne
        · exact absurd habG hab.not_adj
      · exact hx1
    have hxG2 : G.Adj x b := by
      rcases hx2 with rfl | hx2
      · rcases hx1 with hba_eq | hbaG
        · exact absurd hba_eq.symm hab.ne
        · exact absurd hbaG.symm hab.not_adj
      · exact hx2
    have hyH1 : H.Adj y c := by
      rcases hy1 with rfl | hy1
      · rcases hy2 with hcd_eq | hcdH
        · exact absurd hcd_eq hcd.ne
        · exact absurd hcdH hcd.not_adj
      · exact hy1
    have hyH2 : H.Adj y d := by
      rcases hy2 with rfl | hy2
      · rcases hy1 with hdc_eq | hdcH
        · exact absurd hdc_eq.symm hcd.ne
        · exact absurd hdcH.symm hcd.not_adj
      · exact hy2
    exact Prod.ext (hab.eq_of_adj hxG1 hxG2) (hcd.eq_of_adj hyH1 hyH2)

/-- The tensor product $C_5 \times C_4$ is not distance critical, showing that both factors must
be assumed distance critical in Lemma `\label{tensorprod}`. -/
theorem not_isDistanceCritical_tensorProd_cycleGraph_five_four :
    ¬IsDistanceCritical ((cycleGraph 5).tensorProd (cycleGraph 4)) := by
  rw [isDistanceCritical_iff_forall_hasDeterminingPair]
  simp only [hasDeterminingPair_def, isDeterminingPair_def]
  decide

/-- The strong product $C_5 \boxtimes C_4$ is not distance critical, showing that both factors
must be assumed distance critical in Lemma `\label{strongprod}`. -/
theorem not_isDistanceCritical_strongProd_cycleGraph_five_four :
    ¬IsDistanceCritical ((cycleGraph 5) ⊠ (cycleGraph 4)) := by
  rw [isDistanceCritical_iff_forall_hasDeterminingPair]
  simp only [hasDeterminingPair_def, isDeterminingPair_def]
  decide

end GraphProducts

end Papers.arxiv_2405_09656
