module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Maarten De Boeck, Francesco
   Pavese, Andrea Švob, "q-Analogs of divisible design graphs and Deza graphs",
   arXiv:2405.13230, https://arxiv.org/abs/2405.13230v1, DOI:
   https://doi.org/10.1016/j.jcta.2025.106047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13230.Case1Polarity

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Case 1 Classification of $(6, 2, 1, 0; 2)$ $q$-Deza Graphs via $\mathcal{H}(2)$

Formalization of Case 1 of the classification proposition (`main.tex`, lines 675–680) of Crnković,
De Boeck, Pavese, and Švob, *$q$-Analogs of divisible design graphs and Deza graphs*
(`arXiv:2405.13230`), under standard Lean axioms (`{propext, Classical.choice, Quot.sound}`).

Using the symplectic Witt coordinate equivalence from `Case1Polarity`, we identify the transported
graph with `splitCayleyGraph` (`projEquiv_splitCayleyGraph_of_case1`), prove directly from the
hyperplane hypothesis that $\Gamma(\mathcal{E})$ contains no pentagons and its Levi graph
contains no decagons (`not_exists_pentagon_of_case1`, `not_exists_decagon_leviGraph_of_case1`),
and deduce by incidence isomorphism that the point-line geometry is a generalized hexagon of order
`(2, 2)` (`isMetricGeneralizedHexagonOfOrder_of_case1`).

## Main declarations

- `Papers.arxiv_2405_13230.projEquiv_splitCayleyGraph_of_case1`: in Case 1, $\mathcal{E}$ is
  projectively equivalent to `splitCayleyGraph`.
- `Papers.arxiv_2405_13230.not_exists_pentagon_of_case1`: no $5$-cycles in `simpleGraph E`.
- `Papers.arxiv_2405_13230.not_exists_decagon_leviGraph_of_case1`: no $10$-cycles in the Levi
  incidence graph.
- `Papers.arxiv_2405_13230.isMetricGeneralizedHexagonOfOrder_of_case1`: in Case 1,
  `(Vertex (ZMod 2) W, {e : Submodule (ZMod 2) W // e ∈ E})` is a generalized hexagon of order
  `(2, 2)`.
-/

public section

namespace Papers.arxiv_2405_13230

open PaperLib.SubspaceGraph
open scoped Papers.arxiv_2405_13230

section SplitCayleyIdentification

private lemma mem_piH2_iff {x : Fin 6 → ZMod 2} (hx : x ≠ 0) (y : Fin 6 → ZMod 2) :
    y ∈ isRegular_splitCayleyGraph.nhdSubspace (lineVertex (ZMod 2) hx) ↔
      splitCayleyPairRel x y := by
  by_cases hy : y = 0
  · subst hy
    simp only [Submodule.zero_mem, true_iff]
    rw [splitCayleyPairRel_iff_coords]
    simp
  · rw [← lineVertex_le_iff_mem hy,
      ← isRegular_splitCayleyGraph.mem_closedNhd_iff_le_nhdSubspace,
      mem_closedNhd_splitCayleyGraph_iff, nonzeroVec6EquivVertex_symm_lineVertex hx,
      nonzeroVec6EquivVertex_symm_lineVertex hy]

private lemma submodule_eq_of_three_mem {M N : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    (hM : Module.finrank (ZMod 2) M = 3) (hN : Module.finrank (ZMod 2) N = 3)
    {a b c : Fin 6 → ZMod 2} (hli : LinearIndependent (ZMod 2) ![a, b, c])
    (haM : a ∈ M) (hbM : b ∈ M) (hcM : c ∈ M)
    (haN : a ∈ N) (hbN : b ∈ N) (hcN : c ∈ N) : M = N := by
  let S := Submodule.span (ZMod 2) (Set.range ![a, b, c])
  have hS_dim : Module.finrank (ZMod 2) S = 3 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hS_M : S ≤ M := Submodule.span_le.mpr (by
    rintro z ⟨i, rfl⟩
    fin_cases i <;> assumption)
  have hS_N : S ≤ N := Submodule.span_le.mpr (by
    rintro z ⟨i, rfl⟩
    fin_cases i <;> assumption)
  have hSM : S = M := Submodule.eq_of_le_of_finrank_eq hS_M (hS_dim.trans hM.symm)
  have hSN : S = N := Submodule.eq_of_le_of_finrank_eq hS_N (hS_dim.trans hN.symm)
  exact hSM.symm.trans hSN

private lemma splitCayleyGraph_eq_of_witt_data
    {E' : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))} (hE' : IsQDeza E' 2 1 0)
    (hiso : ∀ X : Vertex (ZMod 2) (Fin 6 → ZMod 2),
      ∀ z ∈ hE'.isRegular.nhdSubspace X, ∀ w ∈ hE'.isRegular.nhdSubspace X,
        splitCayleySympVec z w = 0)
    (hperp : ∀ x y : Fin 6 → ZMod 2, ∀ (hx : x ≠ 0) (hy : y ≠ 0),
      splitCayleySympVec x y = 0 ↔
        hE'.isRegular.nhdSubspace (lineVertex (ZMod 2) hx) ⊓
          hE'.isRegular.nhdSubspace (lineVertex (ZMod 2) hy) ≠ ⊥)
    (hf1_e0 : eVec6 4 ∈ hE'.isRegular.nhdSubspace (lineVertex (ZMod 2) (eVec6_ne_zero 0)))
    (hf2_e0 : eVec6 5 ∈ hE'.isRegular.nhdSubspace (lineVertex (ZMod 2) (eVec6_ne_zero 0)))
    (he1_f0 : eVec6 1 ∈ hE'.isRegular.nhdSubspace (lineVertex (ZMod 2) (eVec6_ne_zero 3)))
    (he2_f0 : eVec6 2 ∈ hE'.isRegular.nhdSubspace (lineVertex (ZMod 2) (eVec6_ne_zero 3)))
    (he2_f1 : eVec6 2 ∈ hE'.isRegular.nhdSubspace (lineVertex (ZMod 2) (eVec6_ne_zero 4)))
    (he1_f2 : eVec6 1 ∈ hE'.isRegular.nhdSubspace (lineVertex (ZMod 2) (eVec6_ne_zero 5))) :
    E' = splitCayleyGraph := by
  let piV : ∀ {x : Fin 6 → ZMod 2}, x ≠ 0 → Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
    fun hx ↦ hE'.isRegular.nhdSubspace (lineVertex (ZMod 2) hx)
  let piH2 : ∀ {x : Fin 6 → ZMod 2}, x ≠ 0 → Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
    fun hx ↦ isRegular_splitCayleyGraph.nhdSubspace (lineVertex (ZMod 2) hx)
  have hpiV_dim : ∀ {x : Fin 6 → ZMod 2} (hx : x ≠ 0),
      Module.finrank (ZMod 2) (piV hx) = 3 :=
    fun hx ↦ hE'.isRegular.finrank_nhdSubspace _
  have hpiH2_dim : ∀ {x : Fin 6 → ZMod 2} (hx : x ≠ 0),
      Module.finrank (ZMod 2) (piH2 hx) = 3 :=
    fun hx ↦ isRegular_splitCayleyGraph.finrank_nhdSubspace _
  have hself : ∀ {x : Fin 6 → ZMod 2} (hx : x ≠ 0), x ∈ piV hx := fun {x} hx ↦
    (hE'.isRegular.le_nhdSubspace_self (lineVertex (ZMod 2) hx))
      (by rw [coe_lineVertex]; exact Submodule.mem_span_singleton_self x)
  have hsymm : ∀ {x y : Fin 6 → ZMod 2} (hx : x ≠ 0) (hy : y ≠ 0),
      y ∈ piV hx ↔ x ∈ piV hy := fun hx hy ↦ by
    rw [← lineVertex_le_iff_mem hy, ← lineVertex_le_iff_mem hx]
    exact hE'.isRegular.le_nhdSubspace_comm
  have hfin1 : ∀ {x y : Fin 6 → ZMod 2} (hx : x ≠ 0) (hy : y ≠ 0),
      splitCayleySympVec x y = 0 → y ∉ piV hx →
        Module.finrank (ZMod 2) ↥(piV hx ⊓ piV hy) = 1 := by
    intro x y hx hy hsymp hnot
    have hne_bot : piV hx ⊓ piV hy ≠ ⊥ := (hperp x y hx hy).mp hsymp
    have hne : lineVertex (ZMod 2) hx ≠ lineVertex (ZMod 2) hy := fun h ↦ by
      have hxy : x = y := (lineVertex_eq_iff_zmod_two hx hy).mp h
      subst hxy
      exact hnot (hself hx)
    have hnadj : ¬ Adj E' (lineVertex (ZMod 2) hx) (lineVertex (ZMod 2) hy) := fun hadj ↦
      hnot ((lineVertex_le_iff_mem hy).mp
        (hE'.isRegular.adj_iff_ne_and_le_nhdSubspace.mp hadj).2)
    have hqb := hE'.isRegular.ncard_commonNeighbors_of_not_adj hne hnadj
    rw [ZMod.card, qBinom_two_right'] at hqb
    change _ = 2 ^ Module.finrank (ZMod 2) ↥(piV hx ⊓ piV hy) - 1 at hqb
    have hpos : 0 < Module.finrank (ZMod 2) ↥(piV hx ⊓ piV hy) :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne_bot)
    rcases hE'.commonNeighbors_eq hne with h0 | h1
    · rw [h0] at hqb
      have h2 : 2 ≤ 2 ^ Module.finrank (ZMod 2) ↥(piV hx ⊓ piV hy) :=
        (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) hpos)
      omega
    · rw [h1] at hqb
      have hge : 1 ≤ 2 ^ Module.finrank (ZMod 2) ↥(piV hx ⊓ piV hy) :=
        Nat.one_le_pow _ 2 (by decide)
      exact (Nat.pow_right_inj (by decide : 1 < 2)).mp (by omega : 2 ^ _ = 2 ^ 1)
  have huniq_perp : ∀ {x y w z₀ : Fin 6 → ZMod 2} (hx : x ≠ 0) (hy : y ≠ 0),
      splitCayleySympVec x y = 0 → x ∉ piV hy → w ∈ piV hx → piV hy = piH2 hy →
      (∀ z : Fin 6 → ZMod 2, z ≠ 0 → splitCayleyPairRelB y z = true →
        splitCayleySympVec x z = 0 → splitCayleySympVec w z = 0 → z = z₀) →
      z₀ ∈ piV hx := by
    intro x y w z₀ hx hy hsymp hnot hw hpiy huniq
    have hsymp' : splitCayleySympVec y x = 0 := by
      have := hsymp
      rw [splitCayleySympVec_expand] at this ⊢
      linear_combination this
    have hdim1 : Module.finrank (ZMod 2) ↥(piV hy ⊓ piV hx) = 1 :=
      hfin1 hy hx hsymp' hnot
    have hne_bot : piV hy ⊓ piV hx ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim1; omega
    obtain ⟨z, hz_mem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hzy : splitCayleyPairRelB y z = true := by
      rw [splitCayleyPairRelB_iff, ← mem_piH2_iff hy]
      change z ∈ piH2 hy
      rw [← hpiy]
      exact hz_mem.1
    have hxz : splitCayleySympVec x z = 0 := hiso _ x (hself hx) z hz_mem.2
    have hwz : splitCayleySympVec w z = 0 := hiso _ w hw z hz_mem.2
    rw [← huniq z hz0 hzy hxz hwz]
    exact hz_mem.2
  have hli_check : ∀ a b c : Fin 6 → ZMod 2,
      (∀ f : Fin 3 → ZMod 2,
        f 0 • a + f 1 • b + f 2 • c = 0 → f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0) →
      LinearIndependent (ZMod 2) ![a, b, c] := by
    intro a b c hf
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : g 0 • a + g 1 • b + g 2 • c = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hg
    obtain ⟨h0, h1, h2⟩ := hf g hg'
    fin_cases i <;> assumption
  have mk_pi : ∀ {x a b c : Fin 6 → ZMod 2} (hx : x ≠ 0),
      a ∈ piV hx → b ∈ piV hx → c ∈ piV hx →
      (∀ f : Fin 3 → ZMod 2,
        f 0 • a + f 1 • b + f 2 • c = 0 → f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0) →
      splitCayleyPairRelB x a = true → splitCayleyPairRelB x b = true →
      splitCayleyPairRelB x c = true → piV hx = piH2 hx := by
    intro x a b c hx ha hb hc hli ha2 hb2 hc2
    refine submodule_eq_of_three_mem (hpiV_dim hx) (hpiH2_dim hx) (hli_check a b c hli)
      ha hb hc ?_ ?_ ?_
    · rw [mem_piH2_iff hx, ← splitCayleyPairRelB_iff]; exact ha2
    · rw [mem_piH2_iff hx, ← splitCayleyPairRelB_iff]; exact hb2
    · rw [mem_piH2_iff hx, ← splitCayleyPairRelB_iff]; exact hc2
  -- Step A: `e₀, f₀, f₁, f₂, f₁+f₂, e₁, e₂, e₁+e₂`
  have hpi_e0 : piV (eVec6_ne_zero 0) = piH2 (eVec6_ne_zero 0) :=
    mk_pi (eVec6_ne_zero 0) (hself _) hf1_e0 hf2_e0
      (by intro f; revert f; decide) (by decide) (by decide) (by decide)
  have hpi_f0 : piV (eVec6_ne_zero 3) = piH2 (eVec6_ne_zero 3) :=
    mk_pi (eVec6_ne_zero 3) (hself _) he1_f0 he2_f0
      (by intro f; revert f; decide) (by decide) (by decide) (by decide)
  have he0_f1 : eVec6 0 ∈ piV (eVec6_ne_zero 4) := (hsymm _ _).mp hf1_e0
  have he0_f2 : eVec6 0 ∈ piV (eVec6_ne_zero 5) := (hsymm _ _).mp hf2_e0
  have hpi_f1 : piV (eVec6_ne_zero 4) = piH2 (eVec6_ne_zero 4) :=
    mk_pi (eVec6_ne_zero 4) (hself _) he0_f1 he2_f1
      (by intro f; revert f; decide) (by decide) (by decide) (by decide)
  have hpi_f2 : piV (eVec6_ne_zero 5) = piH2 (eVec6_ne_zero 5) :=
    mk_pi (eVec6_ne_zero 5) (hself _) he0_f2 he1_f2
      (by intro f; revert f; decide) (by decide) (by decide) (by decide)
  have hf12_ne : eVec6 4 + eVec6 5 ≠ 0 := by decide
  have he0_f12 : eVec6 0 ∈ piV hf12_ne :=
    (hsymm _ _).mp ((piV (eVec6_ne_zero 0)).add_mem hf1_e0 hf2_e0)
  have he12_f12 : eVec6 1 + eVec6 2 ∈ piV hf12_ne :=
    huniq_perp hf12_ne (eVec6_ne_zero 3) (by rw [splitCayleySympVec_expand]; decide)
      (by rw [hpi_f0, mem_piH2_iff, ← splitCayleyPairRelB_iff]; decide)
      he0_f12 hpi_f0 (fun z hz hrel hs1 hs2 ↦ by
        rw [splitCayleySympVec_expand] at hs1 hs2; revert z hz hrel hs1 hs2; decide)
  have hpi_f12 : piV hf12_ne = piH2 hf12_ne :=
    mk_pi hf12_ne (hself _) he0_f12 he12_f12
      (by intro f; revert f; decide) (by decide) (by decide) (by decide)
  have hf0_e1 : eVec6 3 ∈ piV (eVec6_ne_zero 1) := (hsymm _ _).mp he1_f0
  have hf2_e1 : eVec6 5 ∈ piV (eVec6_ne_zero 1) := (hsymm _ _).mp he1_f2
  have hpi_e1 : piV (eVec6_ne_zero 1) = piH2 (eVec6_ne_zero 1) :=
    mk_pi (eVec6_ne_zero 1) (hself _) hf0_e1 hf2_e1
      (by intro f; revert f; decide) (by decide) (by decide) (by decide)
  have hf0_e2 : eVec6 3 ∈ piV (eVec6_ne_zero 2) := (hsymm _ _).mp he2_f0
  have hf1_e2 : eVec6 4 ∈ piV (eVec6_ne_zero 2) := (hsymm _ _).mp he2_f1
  have hpi_e2 : piV (eVec6_ne_zero 2) = piH2 (eVec6_ne_zero 2) :=
    mk_pi (eVec6_ne_zero 2) (hself _) hf0_e2 hf1_e2
      (by intro f; revert f; decide) (by decide) (by decide) (by decide)
  have he12_ne : eVec6 1 + eVec6 2 ≠ 0 := by decide
  have hf0_e12 : eVec6 3 ∈ piV he12_ne :=
    (hsymm _ _).mp ((piV (eVec6_ne_zero 3)).add_mem he1_f0 he2_f0)
  have hf12_e12 : eVec6 4 + eVec6 5 ∈ piV he12_ne := (hsymm _ _).mp he12_f12
  have hpi_e12 : piV he12_ne = piH2 he12_ne :=
    mk_pi he12_ne (hself _) hf0_e12 hf12_e12
      (by intro f; revert f; decide) (by decide) (by decide) (by decide)
  -- Step B: remaining `(u, 0)` and `(0, v)` points
  have he01_ne : eVec6 0 + eVec6 1 ≠ 0 := by decide
  have hf2_e01 : eVec6 5 ∈ piV he01_ne :=
    (hsymm _ _).mp ((piV (eVec6_ne_zero 5)).add_mem he0_f2 he1_f2)
  have hf01_e01 : eVec6 3 + eVec6 4 ∈ piV he01_ne :=
    huniq_perp he01_ne (eVec6_ne_zero 2) (by rw [splitCayleySympVec_expand]; decide)
      (by rw [hpi_e2, mem_piH2_iff, ← splitCayleyPairRelB_iff]; decide)
      hf2_e01 hpi_e2 (fun z hz hrel hs1 hs2 ↦ by
        rw [splitCayleySympVec_expand] at hs1 hs2; revert z hz hrel hs1 hs2; decide)
  have hpi_e01 : piV he01_ne = piH2 he01_ne :=
    mk_pi he01_ne (hself _) hf2_e01 hf01_e01
      (by intro f; revert f; decide) (by decide) (by decide) (by decide)
  have he02_ne : eVec6 0 + eVec6 2 ≠ 0 := by decide
  have hf1_e02 : eVec6 4 ∈ piV he02_ne :=
    (hsymm _ _).mp ((piV (eVec6_ne_zero 4)).add_mem he0_f1 he2_f1)
  have hf02_e02 : eVec6 3 + eVec6 5 ∈ piV he02_ne :=
    huniq_perp he02_ne (eVec6_ne_zero 1) (by rw [splitCayleySympVec_expand]; decide)
      (by rw [hpi_e1, mem_piH2_iff, ← splitCayleyPairRelB_iff]; decide)
      hf1_e02 hpi_e1 (fun z hz hrel hs1 hs2 ↦ by
        rw [splitCayleySympVec_expand] at hs1 hs2; revert z hz hrel hs1 hs2; decide)
  have hpi_e02 : piV he02_ne = piH2 he02_ne :=
    mk_pi he02_ne (hself _) hf1_e02 hf02_e02
      (by intro f; revert f; decide) (by decide) (by decide) (by decide)
  have he012_ne : eVec6 0 + eVec6 1 + eVec6 2 ≠ 0 := by decide
  have hf12_e012 : eVec6 4 + eVec6 5 ∈ piV he012_ne := by
    refine (hsymm hf12_ne he012_ne).mp ?_
    rw [add_assoc]
    exact (piV hf12_ne).add_mem he0_f12 he12_f12
  have hf02_e012 : eVec6 3 + eVec6 5 ∈ piV he012_ne :=
    huniq_perp he012_ne (eVec6_ne_zero 1) (by rw [splitCayleySympVec_expand]; decide)
      (by rw [hpi_e1, mem_piH2_iff, ← splitCayleyPairRelB_iff]; decide)
      hf12_e012 hpi_e1 (fun z hz hrel hs1 hs2 ↦ by
        rw [splitCayleySympVec_expand] at hs1 hs2; revert z hz hrel hs1 hs2; decide)
  have hpi_e012 : piV he012_ne = piH2 he012_ne :=
    mk_pi he012_ne (hself _) hf12_e012 hf02_e012
      (by intro f; revert f; decide) (by decide) (by decide) (by decide)
  have hf01_ne : eVec6 3 + eVec6 4 ≠ 0 := by decide
  have he2_f01 : eVec6 2 ∈ piV hf01_ne :=
    (hsymm _ _).mp ((piV (eVec6_ne_zero 2)).add_mem hf0_e2 hf1_e2)
  have he01_f01 : eVec6 0 + eVec6 1 ∈ piV hf01_ne := (hsymm _ _).mp hf01_e01
  have hpi_f01 : piV hf01_ne = piH2 hf01_ne :=
    mk_pi hf01_ne (hself _) he2_f01 he01_f01
      (by intro f; revert f; decide) (by decide) (by decide) (by decide)
  have hf02_ne : eVec6 3 + eVec6 5 ≠ 0 := by decide
  have he1_f02 : eVec6 1 ∈ piV hf02_ne :=
    (hsymm _ _).mp ((piV (eVec6_ne_zero 1)).add_mem hf0_e1 hf2_e1)
  have he02_f02 : eVec6 0 + eVec6 2 ∈ piV hf02_ne := (hsymm _ _).mp hf02_e02
  have hpi_f02 : piV hf02_ne = piH2 hf02_ne :=
    mk_pi hf02_ne (hself _) he1_f02 he02_f02
      (by intro f; revert f; decide) (by decide) (by decide) (by decide)
  have hf012_ne : eVec6 3 + eVec6 4 + eVec6 5 ≠ 0 := by decide
  have he01_f012 : eVec6 0 + eVec6 1 ∈ piV hf012_ne := by
    refine (hsymm he01_ne hf012_ne).mp ?_
    have hm : eVec6 3 + eVec6 4 + eVec6 5 = (eVec6 3 + eVec6 4) + eVec6 5 := rfl
    rw [hm]
    exact (piV he01_ne).add_mem hf01_e01 hf2_e01
  have he02_f012 : eVec6 0 + eVec6 2 ∈ piV hf012_ne := by
    refine (hsymm he02_ne hf012_ne).mp ?_
    have hm : eVec6 3 + eVec6 4 + eVec6 5 = (eVec6 3 + eVec6 5) + eVec6 4 := by
      rw [add_assoc, add_comm (eVec6 4) (eVec6 5), ← add_assoc]
    rw [hm]
    exact (piV he02_ne).add_mem hf02_e02 hf1_e02
  have hpi_f012 : piV hf012_ne = piH2 hf012_ne :=
    mk_pi hf012_ne (hself _) he01_f012 he02_f012
      (by intro f; revert f; decide) (by decide) (by decide) (by decide)
  have hpi_congr : ∀ {a b : Fin 6 → ZMod 2} {ha : a ≠ 0} {hb : b ≠ 0},
      a = b → piV hb = piH2 hb → piV ha = piH2 ha := fun hab h ↦ by subst hab; exact h
  have hpi_u0 : ∀ (u : Fin 3 → ZMod 2) (hx : splitVec6Equiv.symm (u, 0) ≠ 0),
      piV hx = piH2 hx := by
    intro u hx
    have hu0 : u ≠ 0 := fun h ↦ hx (by simp [h])
    rcases zmod_two_eq_zero_or_one (u 0) with h0 | h0 <;>
      rcases zmod_two_eq_zero_or_one (u 1) with h1 | h1 <;>
      rcases zmod_two_eq_zero_or_one (u 2) with h2 | h2
    · exact absurd (by ext i; fin_cases i <;> assumption) hu0
    · exact hpi_congr (by ext i; fin_cases i <;> simp [eVec6_apply, h0, h1, h2]) hpi_e2
    · exact hpi_congr (by ext i; fin_cases i <;> simp [eVec6_apply, h0, h1, h2]) hpi_e1
    · exact hpi_congr (by ext i; fin_cases i <;> simp [eVec6_apply, h0, h1, h2]) hpi_e12
    · exact hpi_congr (by ext i; fin_cases i <;> simp [eVec6_apply, h0, h1, h2]) hpi_e0
    · exact hpi_congr (by ext i; fin_cases i <;> simp [eVec6_apply, h0, h1, h2]) hpi_e02
    · exact hpi_congr (by ext i; fin_cases i <;> simp [eVec6_apply, h0, h1, h2]) hpi_e01
    · exact hpi_congr (by ext i; fin_cases i <;> simp [eVec6_apply, h0, h1, h2]) hpi_e012
  have hpi_0v : ∀ (v : Fin 3 → ZMod 2) (hx : splitVec6Equiv.symm (0, v) ≠ 0),
      piV hx = piH2 hx := by
    intro v hx
    have hv0 : v ≠ 0 := fun h ↦ hx (by simp [h])
    rcases zmod_two_eq_zero_or_one (v 0) with h0 | h0 <;>
      rcases zmod_two_eq_zero_or_one (v 1) with h1 | h1 <;>
      rcases zmod_two_eq_zero_or_one (v 2) with h2 | h2
    · exact absurd (by ext i; fin_cases i <;> assumption) hv0
    · exact hpi_congr (by ext i; fin_cases i <;> simp [eVec6_apply, h0, h1, h2]) hpi_f2
    · exact hpi_congr (by ext i; fin_cases i <;> simp [eVec6_apply, h0, h1, h2]) hpi_f1
    · exact hpi_congr (by ext i; fin_cases i <;> simp [eVec6_apply, h0, h1, h2]) hpi_f12
    · exact hpi_congr (by ext i; fin_cases i <;> simp [eVec6_apply, h0, h1, h2]) hpi_f0
    · exact hpi_congr (by ext i; fin_cases i <;> simp [eVec6_apply, h0, h1, h2]) hpi_f02
    · exact hpi_congr (by ext i; fin_cases i <;> simp [eVec6_apply, h0, h1, h2]) hpi_f01
    · exact hpi_congr (by ext i; fin_cases i <;> simp [eVec6_apply, h0, h1, h2]) hpi_f012
  let perp3 : (Fin 3 → ZMod 2) → Submodule (ZMod 2) (Fin 3 → ZMod 2) := fun w ↦
    LinearMap.ker
      ({ toFun := fun z ↦ w ⬝ᵥ z
         map_add' := fun a b ↦ dotProduct_add w a b
         map_smul' := fun c a ↦ by simp only [dotProduct_smul, RingHom.id_apply] } :
        (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2)
  have mem_perp3_iff : ∀ (w z : Fin 3 → ZMod 2), z ∈ perp3 w ↔ w ⬝ᵥ z = 0 := fun _ _ ↦ Iff.rfl
  have hperp_dim2 : ∀ w : Fin 3 → ZMod 2, w ≠ 0 →
      Module.finrank (ZMod 2) (perp3 w) = 2 := by
    intro w hw0
    let f : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun z ↦ w ⬝ᵥ z
        map_add' := fun a b ↦ dotProduct_add w a b
        map_smul' := fun c a ↦ by simp only [dotProduct_smul, RingHom.id_apply] }
    have hfr1 : Module.finrank (ZMod 2) (LinearMap.range f) = 1 := by
      have hne : LinearMap.range f ≠ ⊥ := fun hbot ↦ by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hw0
        have h0 : f (Pi.single i 1) = 0 := by
          have : f (Pi.single i 1) ∈ LinearMap.range f := ⟨Pi.single i 1, rfl⟩
          rw [hbot, Submodule.mem_bot] at this
          exact this
        change w ⬝ᵥ Pi.single i 1 = 0 at h0
        rw [dotProduct_single, mul_one] at h0
        exact hi h0
      have hge : 1 ≤ Module.finrank (ZMod 2) (LinearMap.range f) :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
      have hle : Module.finrank (ZMod 2) (LinearMap.range f) ≤ 1 := by
        simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range f)
      omega
    have hd := LinearMap.finrank_range_add_finrank_ker f
    change Module.finrank (ZMod 2) (LinearMap.range f) + Module.finrank (ZMod 2) (perp3 w) =
      Module.finrank (ZMod 2) (Fin 3 → ZMod 2) at hd
    rw [hfr1, Module.finrank_fin_fun] at hd
    omega
  have hcross_z0 : ∀ a : Fin 3 → ZMod 2, cross3 0 a = 0 := by decide
  have hcross_0z : ∀ a : Fin 3 → ZMod 2, cross3 a 0 = 0 := by decide
  have hcross_self : ∀ a : Fin 3 → ZMod 2, cross3 a a = 0 := by decide
  -- Step C: all points `(u, v)` with `u ⬝ᵥ v = 0`
  have hpi_dot0 : ∀ {x : Fin 6 → ZMod 2} (hx : x ≠ 0),
      (splitVec6Equiv x).1 ⬝ᵥ (splitVec6Equiv x).2 = 0 → piV hx = piH2 hx := by
    intro x hx hdot
    set u := (splitVec6Equiv x).1
    set v := (splitVec6Equiv x).2
    by_cases hv0 : v = 0
    · have hxeq : x = splitVec6Equiv.symm (u, 0) :=
        splitVec6Equiv.injective (by
          simp only [splitVec6Equiv.apply_symm_apply]; exact Prod.ext rfl hv0)
      exact hpi_congr hxeq (hpi_u0 u (hxeq ▸ hx))
    by_cases hu0 : u = 0
    · have hxeq : x = splitVec6Equiv.symm (0, v) :=
        splitVec6Equiv.injective (by
          simp only [splitVec6Equiv.apply_symm_apply]; exact Prod.ext hu0 rfl)
      exact hpi_congr hxeq (hpi_0v v (hxeq ▸ hx))
    let xu : Fin 6 → ZMod 2 := splitVec6Equiv.symm (u, 0)
    let xv : Fin 6 → ZMod 2 := splitVec6Equiv.symm (0, v)
    have hxu0 : xu ≠ 0 := fun h ↦ hu0 (by
      simpa [xu] using congrArg (fun z ↦ (splitVec6Equiv z).1) h)
    have hxv0 : xv ≠ 0 := fun h ↦ hv0 (by
      simpa [xv] using congrArg (fun z ↦ (splitVec6Equiv z).2) h)
    have hxu_mem_H2 : x ∈ piH2 hxu0 := by
      rw [mem_piH2_iff hxu0, splitCayleyPairRel_def]
      simp [xu, u, v, hdot, hcross_z0, hcross_self]
    have hxv_mem_H2 : x ∈ piH2 hxv0 := by
      rw [mem_piH2_iff hxv0, splitCayleyPairRel_def]
      simp [xv, u, v, dotProduct_comm v u, hdot, hcross_z0, hcross_self]
    have hxu_mem : xu ∈ piV hx := by
      rw [hsymm hx hxu0, hpi_u0 u hxu0]
      exact hxu_mem_H2
    have hxv_mem : xv ∈ piV hx := by
      rw [hsymm hx hxv0, hpi_0v v hxv0]
      exact hxv_mem_H2
    let S : Submodule (ZMod 2) (Fin 6 → ZMod 2) := (ZMod 2 ∙ xu) ⊔ (ZMod 2 ∙ xv)
    have hS_disj : (ZMod 2 ∙ xu) ⊓ (ZMod 2 ∙ xv) = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro z hz
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hz.1
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hz.2
      have hab : a • xu = b • xv := ha.trans hb.symm
      have ha0 := congrArg (fun z ↦ (splitVec6Equiv z).1) hab
      simp only [map_smul, Prod.smul_fst, splitVec6Equiv.apply_symm_apply, smul_zero, xu, xv]
        at ha0
      have ha_zero : a = 0 := (smul_eq_zero.mp ha0).resolve_right hu0
      rw [← ha, ha_zero, zero_smul]
    have hS_dim : Module.finrank (ZMod 2) S = 2 := by
      have hid := Submodule.finrank_sup_add_finrank_inf_eq (ZMod 2 ∙ xu) (ZMod 2 ∙ xv)
      change Module.finrank (ZMod 2) S + _ = _ at hid
      rw [hS_disj, finrank_bot, add_zero, finrank_span_singleton hxu0,
        finrank_span_singleton hxv0] at hid
      exact hid
    have hS_V : S ≤ piV hx := sup_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxu_mem))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxv_mem))
    have hS_H2 : S ≤ piH2 hx := by
      have hvu_dot : v ⬝ᵥ u = 0 := (dotProduct_comm v u).trans hdot
      refine sup_le ?_ ?_ <;> rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        mem_piH2_iff hx, splitCayleyPairRel_def]
      · simp [xu, u, v, hdot, hvu_dot, hcross_0z, hcross_self]
      · simp [xv, u, v, hdot, hcross_0z, hcross_self]
    have hS_lt_V : S < piV hx := lt_of_le_of_ne hS_V fun h ↦ by
      have hd := congrArg (fun M : Submodule (ZMod 2) (Fin 6 → ZMod 2) ↦
        Module.finrank (ZMod 2) ↥M) h
      rw [hS_dim, hpiV_dim hx] at hd; omega
    obtain ⟨y, hy_V, hy_not⟩ := IsConcreteLE.not_le_iff_exists.mp
      (show ¬ piV hx ≤ S from fun h ↦ hS_lt_V.ne' (le_antisymm h hS_V))
    have hS_lt_H2 : S < piH2 hx := lt_of_le_of_ne hS_H2 fun h ↦ by
      have hd := congrArg (fun M : Submodule (ZMod 2) (Fin 6 → ZMod 2) ↦
        Module.finrank (ZMod 2) ↥M) h
      rw [hS_dim, hpiH2_dim hx] at hd; omega
    obtain ⟨y2, hy2_H2, hy2_not⟩ := IsConcreteLE.not_le_iff_exists.mp
      (show ¬ piH2 hx ≤ S from fun h ↦ hS_lt_H2.ne' (le_antisymm h hS_H2))
    have hcross_nz : ∀ a b : Fin 3 → ZMod 2, a ≠ 0 → b ≠ 0 → a ≠ b → cross3 a b ≠ 0 := by decide
    have hcross_col : ∀ p q : Fin 3 → ZMod 2, p ≠ 0 → cross3 p q = 0 → q = 0 ∨ q = p := by decide
    have hy_prop : ∀ z : Fin 6 → ZMod 2, z ∈ piV hx → z ∉ S →
        v ⬝ᵥ (splitVec6Equiv z).1 = 0 ∧ u ⬝ᵥ (splitVec6Equiv z).2 = 0 ∧
          (splitVec6Equiv z).1 ∉ (ZMod 2 ∙ u) ∧ (splitVec6Equiv z).2 ∉ (ZMod 2 ∙ v) := by
      intro z hz_V hz_not
      set u' := (splitVec6Equiv z).1; set v' := (splitVec6Equiv z).2
      have huv' : u ⬝ᵥ v' = 0 := by
        simpa [splitCayleySympVec_def, xu, u', v'] using hiso _ xu hxu_mem z hz_V
      have hvu' : v ⬝ᵥ u' = 0 := by
        simpa [splitCayleySympVec_def, xv, u', v'] using hiso _ xv hxv_mem z hz_V
      have hu'_not : u' ∉ ZMod 2 ∙ u := by
        intro hu'_mem
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hu'_mem
        have hdiff : z - a • xu = splitVec6Equiv.symm (0, v') := by
          apply splitVec6Equiv.injective
          ext i <;> simp [xu, u', v', ← ha]
        have hdiff_ne : z - a • xu ≠ 0 := fun h0 ↦ hz_not (by
          rw [sub_eq_zero.mp h0]
          exact Submodule.mem_sup_left (Submodule.smul_mem _ _
            (Submodule.mem_span_singleton_self _)))
        have hv'_ne : v' ≠ 0 := fun h ↦ hdiff_ne (by rw [hdiff, h]; simp)
        have hdiff_V : z - a • xu ∈ piV hx :=
          (piV hx).sub_mem hz_V ((piV hx).smul_mem _ hxu_mem)
        have hx_in_0v' : x ∈ piH2 (show splitVec6Equiv.symm (0, v') ≠ 0 from hdiff ▸ hdiff_ne) :=
          by
          rw [← hpi_0v v' (hdiff ▸ hdiff_ne), ← hsymm hx (hdiff ▸ hdiff_ne), ← hdiff]
          exact hdiff_V
        rw [mem_piH2_iff, splitCayleyPairRel_def] at hx_in_0v'
        have hv_eq : v = v' := by
          have hc := hx_in_0v'.2.2.1
          simp only [splitVec6Equiv.apply_symm_apply, zero_dotProduct, zero_smul, smul_zero,
            zero_add] at hc
          by_cases hv_eq' : v' = v
          · exact hv_eq'.symm
          · exact absurd hc (hcross_nz v' v hv'_ne hv0 hv_eq')
        have hz_eq : z = a • xu + xv := by
          apply splitVec6Equiv.injective
          refine Prod.ext ?_ ?_
          · change u' = _; simp [xu, xv, ha]
          · change v' = _; simp [xu, xv, hv_eq]
        exact hz_not (hz_eq ▸ S.add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _
          (Submodule.mem_span_singleton_self _))) (Submodule.mem_sup_right
            (Submodule.mem_span_singleton_self _)))
      have hv'_not : v' ∉ ZMod 2 ∙ v := by
        intro hv'_mem
        obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hv'_mem
        have hdiff : z - b • xv = splitVec6Equiv.symm (u', 0) := by
          apply splitVec6Equiv.injective
          ext i <;> simp [xv, u', v', ← hb]
        have hdiff_ne : z - b • xv ≠ 0 := fun h0 ↦ hz_not (by
          rw [sub_eq_zero.mp h0]
          exact Submodule.mem_sup_right (Submodule.smul_mem _ _
            (Submodule.mem_span_singleton_self _)))
        have hu'_ne : u' ≠ 0 := fun h ↦ hdiff_ne (by rw [hdiff, h]; simp)
        have hdiff_V : z - b • xv ∈ piV hx :=
          (piV hx).sub_mem hz_V ((piV hx).smul_mem _ hxv_mem)
        have hx_in_u'0 : x ∈ piH2 (show splitVec6Equiv.symm (u', 0) ≠ 0 from hdiff ▸ hdiff_ne) :=
          by
          rw [← hpi_u0 u' (hdiff ▸ hdiff_ne), ← hsymm hx (hdiff ▸ hdiff_ne), ← hdiff]
          exact hdiff_V
        rw [mem_piH2_iff, splitCayleyPairRel_def] at hx_in_u'0
        have hu_eq : u = u' := by
          have hc := hx_in_u'0.2.2.2
          simp only [splitVec6Equiv.apply_symm_apply, dotProduct_zero, zero_smul, smul_zero,
            zero_add] at hc
          by_cases hu_eq' : u' = u
          · exact hu_eq'.symm
          · exact absurd hc (hcross_nz u' u hu'_ne hu0 hu_eq')
        have hz_eq : z = xu + b • xv := by
          apply splitVec6Equiv.injective
          refine Prod.ext ?_ ?_
          · change u' = _; simp [xu, xv, hu_eq]
          · change v' = _; simp [xu, xv, hb]
        exact hz_not (hz_eq ▸ S.add_mem (Submodule.mem_sup_left
          (Submodule.mem_span_singleton_self _)) (Submodule.mem_sup_right
            (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))))
      exact ⟨hvu', huv', hu'_not, hv'_not⟩
    set u1 := (splitVec6Equiv y).1; set v1 := (splitVec6Equiv y).2
    obtain ⟨hvu1, huv1, hu1_not, hv1_not⟩ := hy_prop y hy_V hy_not
    have hy2_rel : splitCayleyPairRel x y2 := (mem_piH2_iff hx y2).mp hy2_H2
    rw [splitCayleyPairRel_def] at hy2_rel
    set u2 := (splitVec6Equiv y2).1; set v2 := (splitVec6Equiv y2).2
    have huv2 : u ⬝ᵥ v2 = 0 := by
      have h1 := hy2_rel.1; simp only [u, v, u2, v2, hdot, zero_mul, zero_add] at h1; exact h1
    have hvu2 : v ⬝ᵥ u2 = 0 := by
      have h2 := hy2_rel.2.1; simp only [u, v, u2, v2, hdot, zero_mul, zero_add] at h2; exact h2
    have h3_rel : (u2 ⬝ᵥ v2) • u + cross3 v v2 = 0 := by
      have h3 := hy2_rel.2.2.1
      simp only [u, v, u2, v2, hdot, zero_smul, zero_add] at h3; exact h3
    have h4_rel : (u2 ⬝ᵥ v2) • v + cross3 u u2 = 0 := by
      have h4 := hy2_rel.2.2.2
      simp only [u, v, u2, v2, hdot, zero_smul, zero_add] at h4; exact h4
    have hu2_not : u2 ∉ ZMod 2 ∙ u := by
      intro hu2_mem
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hu2_mem
      have hb0 : u2 ⬝ᵥ v2 = 0 := by
        rw [← ha, smul_dotProduct, huv2, smul_zero]
      rw [hb0, zero_smul, zero_add] at h3_rel
      have hv2_mem : v2 ∈ ZMod 2 ∙ v :=
        mem_span_singleton_zmod_two.mpr (hcross_col v v2 hv0 h3_rel)
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hv2_mem
      have hy2_eq : y2 = a • xu + b • xv := by
        apply splitVec6Equiv.injective
        refine Prod.ext ?_ ?_
        · change u2 = _; simp [xu, xv, ha]
        · change v2 = _; simp [xu, xv, hb]
      exact hy2_not (hy2_eq ▸ S.add_mem
        (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))))
    have hv2_not : v2 ∉ ZMod 2 ∙ v := by
      intro hv2_mem
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hv2_mem
      have hb0 : u2 ⬝ᵥ v2 = 0 := by
        rw [← hb, dotProduct_smul, dotProduct_comm u2 v, hvu2, smul_zero]
      rw [hb0, zero_smul, zero_add] at h4_rel
      have hu2_mem : u2 ∈ ZMod 2 ∙ u :=
        mem_span_singleton_zmod_two.mpr (hcross_col u u2 hu0 h4_rel)
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hu2_mem
      have hy2_eq : y2 = a • xu + b • xv := by
        apply splitVec6Equiv.injective
        refine Prod.ext ?_ ?_
        · change u2 = _; simp [xu, xv, ha]
        · change v2 = _; simp [xu, xv, hb]
      exact hy2_not (hy2_eq ▸ S.add_mem
        (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))))
    have hperp_v_eq : (ZMod 2 ∙ u) ⊔ (ZMod 2 ∙ u1) = perp3 v :=
      Submodule.sup_span_singleton_eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          ((mem_perp3_iff v u).mpr ((dotProduct_comm v u).trans hdot))))
        ((mem_perp3_iff v u1).mpr hvu1) hu1_not
        (by rw [hperp_dim2 v hv0, finrank_span_singleton hu0])
    have hperp_u_eq : (ZMod 2 ∙ v) ⊔ (ZMod 2 ∙ v1) = perp3 u :=
      Submodule.sup_span_singleton_eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ((mem_perp3_iff u v).mpr hdot)))
        ((mem_perp3_iff u v1).mpr huv1) hv1_not
        (by rw [hperp_dim2 u hu0, finrank_span_singleton hv0])
    have hu2_decomp : ∃ c : ZMod 2, u2 = u1 + c • u := by
      have hu2_in : u2 ∈ (ZMod 2 ∙ u) ⊔ (ZMod 2 ∙ u1) :=
        hperp_v_eq.symm ▸ ((mem_perp3_iff v u2).mpr hvu2)
      obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Submodule.mem_sup.mp hu2_in
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
      rcases zmod_two_eq_zero_or_one d with rfl | rfl
      · exact absurd (by
          rw [← hw12, zero_smul, add_zero]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) hu2_not
      · exact ⟨c, by rw [← hw12, one_smul, add_comm]⟩
    have hv2_decomp : ∃ d : ZMod 2, v2 = v1 + d • v := by
      have hv2_in : v2 ∈ (ZMod 2 ∙ v) ⊔ (ZMod 2 ∙ v1) :=
        hperp_u_eq.symm ▸ ((mem_perp3_iff u v2).mpr huv2)
      obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Submodule.mem_sup.mp hv2_in
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
      rcases zmod_two_eq_zero_or_one d with rfl | rfl
      · exact absurd (by
          rw [← hw12, zero_smul, add_zero]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) hv2_not
      · exact ⟨c, by rw [← hw12, one_smul, add_comm]⟩
    obtain ⟨c, hc_eq⟩ := hu2_decomp
    obtain ⟨d, hd_eq⟩ := hv2_decomp
    have hy2_in_V : y2 ∈ piV hx := by
      have hy2_eq : y2 = y + c • xu + d • xv := by
        apply splitVec6Equiv.injective
        refine Prod.ext ?_ ?_
        · change u2 = _; simpa [xu, xv] using hc_eq
        · change v2 = _; simpa [xu, xv] using hd_eq
      rw [hy2_eq]
      exact (piV hx).add_mem ((piV hx).add_mem hy_V ((piV hx).smul_mem c hxu_mem))
        ((piV hx).smul_mem d hxv_mem)
    have hV_eq : S ⊔ (ZMod 2 ∙ y2) = piV hx :=
      Submodule.sup_span_singleton_eq_of_le_of_finrank_eq hS_V hy2_in_V hy2_not
        (by rw [hpiV_dim hx, hS_dim])
    have hH2_eq : S ⊔ (ZMod 2 ∙ y2) = piH2 hx :=
      Submodule.sup_span_singleton_eq_of_le_of_finrank_eq hS_H2 hy2_H2 hy2_not
        (by rw [hpiH2_dim hx, hS_dim])
    exact hV_eq.symm.trans hH2_eq
  -- Step D: all nonzero `x`
  have hpi_all : ∀ {x : Fin 6 → ZMod 2} (hx : x ≠ 0), piV hx = piH2 hx := by
    intro x hx
    set u := (splitVec6Equiv x).1
    set v := (splitVec6Equiv x).2
    rcases zmod_two_eq_zero_or_one (u ⬝ᵥ v) with h0 | h1
    · exact hpi_dot0 hx h0
    · have hu0 : u ≠ 0 := fun h ↦ by simp [h] at h1
      have hdim2 : Module.finrank (ZMod 2) (perp3 u) = 2 := hperp_dim2 u hu0
      have hne_bot : perp3 u ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim2; omega
      obtain ⟨v1, hv1_perp, hv1_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      have hnot_le : ¬ perp3 u ≤ ZMod 2 ∙ v1 := fun hle ↦ by
        have hle_dim := Submodule.finrank_mono hle
        rw [hdim2, finrank_span_singleton hv1_ne] at hle_dim
        omega
      obtain ⟨v2, hv2_perp, hv2_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
      have hv2_ne : v2 ≠ 0 := fun h ↦ hv2_not (h ▸ Submodule.zero_mem _)
      let z1 : Fin 6 → ZMod 2 := splitVec6Equiv.symm (cross3 v v1, v1)
      let z2 : Fin 6 → ZMod 2 := splitVec6Equiv.symm (cross3 v v2, v2)
      have hz1_ne : z1 ≠ 0 := fun h ↦ hv1_ne (by
        simpa [z1] using congrArg (fun z ↦ (splitVec6Equiv z).2) h)
      have hz2_ne : z2 ≠ 0 := fun h ↦ hv2_ne (by
        simpa [z2] using congrArg (fun z ↦ (splitVec6Equiv z).2) h)
      have hstepD_decide : ∀ a b w : Fin 3 → ZMod 2,
          a ⬝ᵥ b = 1 → a ⬝ᵥ w = 0 →
            (cross3 b w) ⬝ᵥ w = 0 ∧
            splitCayleyPairRelB (splitVec6Equiv.symm (cross3 b w, w))
              (splitVec6Equiv.symm (a, b)) = true ∧
            splitCayleyPairRelB (splitVec6Equiv.symm (a, b))
              (splitVec6Equiv.symm (cross3 b w, w)) = true := by
        decide
      have hx_uv : splitVec6Equiv.symm (u, v) = x := splitVec6Equiv.symm_apply_apply x
      obtain ⟨hz1_dot, hz1_rel1, hz1_rel2⟩ :=
        hstepD_decide u v v1 h1 ((mem_perp3_iff u v1).mp hv1_perp)
      obtain ⟨hz2_dot, hz2_rel1, hz2_rel2⟩ :=
        hstepD_decide u v v2 h1 ((mem_perp3_iff u v2).mp hv2_perp)
      have hz1_dot' : (splitVec6Equiv z1).1 ⬝ᵥ (splitVec6Equiv z1).2 = 0 := by
        simpa [z1] using hz1_dot
      have hz2_dot' : (splitVec6Equiv z2).1 ⬝ᵥ (splitVec6Equiv z2).2 = 0 := by
        simpa [z2] using hz2_dot
      have hz1_V : z1 ∈ piV hx := by
        rw [hsymm hx hz1_ne, hpi_dot0 hz1_ne hz1_dot', mem_piH2_iff hz1_ne,
          ← splitCayleyPairRelB_iff]
        simpa [z1, hx_uv] using hz1_rel1
      have hz2_V : z2 ∈ piV hx := by
        rw [hsymm hx hz2_ne, hpi_dot0 hz2_ne hz2_dot', mem_piH2_iff hz2_ne,
          ← splitCayleyPairRelB_iff]
        simpa [z2, hx_uv] using hz2_rel1
      have hx_H2 : x ∈ piH2 hx :=
        (isRegular_splitCayleyGraph.le_nhdSubspace_self (lineVertex (ZMod 2) hx))
          (by rw [coe_lineVertex]; exact Submodule.mem_span_singleton_self x)
      have hz1_H2 : z1 ∈ piH2 hx := by
        rw [mem_piH2_iff hx, ← splitCayleyPairRelB_iff]
        simpa [z1, hx_uv] using hz1_rel2
      have hz2_H2 : z2 ∈ piH2 hx := by
        rw [mem_piH2_iff hx, ← splitCayleyPairRelB_iff]
        simpa [z2, hx_uv] using hz2_rel2
      have hli : LinearIndependent (ZMod 2) ![x, z1, z2] := by
        refine hli_check x z1 z2 fun f hf ↦ ?_
        have hf2 : f 0 • v + f 1 • v1 + f 2 • v2 = 0 := by
          have h := congrArg (fun z ↦ (splitVec6Equiv z).2) hf
          simpa [u, v, z1, z2] using h
        have hdot_u := congrArg (fun w ↦ u ⬝ᵥ w) hf2
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero, h1,
          (mem_perp3_iff u v1).mp hv1_perp, (mem_perp3_iff u v2).mp hv2_perp,
          mul_one, mul_zero, add_zero] at hdot_u
        have hf2_zero : f 2 = 0 := by
          by_contra hf2_ne
          have hf2_one : f 2 = 1 := by
            rcases zmod_two_eq_zero_or_one (f 2) with h | h
            · exact absurd h hf2_ne
            · exact h
          have hv2_in : v2 ∈ ZMod 2 ∙ v1 := by
            rw [hdot_u, zero_smul, zero_add, hf2_one, one_smul] at hf2
            have hv2_eq : v2 = f 1 • v1 := by
              rw [eq_neg_of_add_eq_zero_right hf2, ← neg_smul,
                (by decide : ∀ t : ZMod 2, -t = t) (f 1)]
            rw [hv2_eq]
            exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
          exact hv2_not hv2_in
        have hf1_zero : f 1 = 0 := by
          rw [hdot_u, hf2_zero, zero_smul, zero_smul, zero_add, add_zero] at hf2
          exact (smul_eq_zero.mp hf2).resolve_right hv1_ne
        exact ⟨hdot_u, hf1_zero, hf2_zero⟩
      exact submodule_eq_of_three_mem (hpiV_dim hx) (hpiH2_dim hx) hli
        (hself hx) hz1_V hz2_V hx_H2 hz1_H2 hz2_H2
  -- Step E: identify edge sets
  ext e
  constructor
  · intro he
    have he2 := hE'.isSubspaceGraph.finrank_eq he
    have hne_bot : e ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at he2; omega
    obtain ⟨x, hx_mem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hXe : (lineVertex (ZMod 2) hx0).1 ≤ e := (lineVertex_le_iff_mem hx0).mpr hx_mem
    have hleV := (hE'.isRegular.mem_iff_le_nhdSubspace he2 hXe).mp he
    change e ≤ piV hx0 at hleV
    rw [hpi_all hx0] at hleV
    exact (isRegular_splitCayleyGraph.mem_iff_le_nhdSubspace he2 hXe).mpr hleV
  · intro he
    have he2 := isSubspaceGraph_splitCayleyGraph.finrank_eq he
    have hne_bot : e ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at he2; omega
    obtain ⟨x, hx_mem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hXe : (lineVertex (ZMod 2) hx0).1 ≤ e := (lineVertex_le_iff_mem hx0).mpr hx_mem
    have hleH2 := (isRegular_splitCayleyGraph.mem_iff_le_nhdSubspace he2 hXe).mp he
    change e ≤ piH2 hx0 at hleH2
    rw [← hpi_all hx0] at hleH2
    exact (hE'.isRegular.mem_iff_le_nhdSubspace he2 hXe).mpr hleH2

end SplitCayleyIdentification

section Case1Main

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

private def configurationIsoOfProjEquiv
    {E₁ : Set (Submodule (ZMod 2) W)}
    {E₂ : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))}
    (φ : W ≃ₗ[ZMod 2] (Fin 6 → ZMod 2))
    (hφ : (Submodule.map φ.toLinearMap) '' E₁ = E₂) :
    Configuration.Iso (Vertex (ZMod 2) W) {e : Submodule (ZMod 2) W // e ∈ E₁}
      (Vertex (ZMod 2) (Fin 6 → ZMod 2))
      {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) // e ∈ E₂} where
  pointEquiv := mapVertex φ
  lineEquiv :=
    { toFun := fun e ↦ ⟨e.1.map φ.toLinearMap, hφ ▸ ⟨e.1, e.2, rfl⟩⟩
      invFun := fun e ↦ ⟨e.1.map φ.symm.toLinearMap, by
        obtain ⟨u, hu, hu_eq⟩ : ∃ u ∈ E₁, u.map φ.toLinearMap = e.1 := by
          simpa [← hφ] using e.2
        have hcomp : u = e.1.map φ.symm.toLinearMap := by
          rw [← hu_eq]; ext z; simp
        rwa [← hcomp]⟩
      left_inv := fun e ↦ Subtype.ext (by ext x; simp)
      right_inv := fun e ↦ Subtype.ext (by ext y; simp) }
  mem_iff' {p l} := by
    change (mapVertex φ p).1 ≤ l.1.map φ.toLinearMap ↔ p.1 ≤ l.1
    rw [coe_mapVertex]
    refine ⟨fun h x hx ↦ ?_, Submodule.map_mono⟩
    have hm : φ x ∈ l.1.map φ.toLinearMap := h (Submodule.mem_map_of_mem hx)
    obtain ⟨y, hy, hyx⟩ := hm
    exact (φ.injective hyx) ▸ hy

/-- **Case 1 of the classification proposition** (`main.tex`, lines 675–680): if every
hyperplane $H$ of $\mathrm{PG}(5, 2)$ satisfies $\mathcal{S}_H \subseteq \pi_P$ for some point
$P$, then $\mathcal{E}$ is projectively equivalent to the split Cayley hexagon
`splitCayleyGraph`. -/
theorem projEquiv_splitCayleyGraph_of_case1
    (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0)
    (hcase1 : ∀ H : Submodule (ZMod 2) W, Module.finrank (ZMod 2) H = 5 →
      ∃ P : Vertex (ZMod 2) W, hyperplaneSpecialPts hE.isRegular H ⊆
        {Q : Vertex (ZMod 2) W | Q.1 ≤ hE.isRegular.nhdSubspace P}) :
    ProjEquiv E splitCayleyGraph := by
  have hcase1' := case1_of_forall_hyperplane_subset hW hE hcase1
  obtain ⟨φ, hiso, hperp, h1, h2, h3, h4, h5, h6⟩ :=
    exists_witt_equiv_of_case1 hW hE hcase1'
  exact projEquiv_iff.mpr
    ⟨φ, splitCayleyGraph_eq_of_witt_data (isQDeza_map hE φ) hiso hperp h1 h2 h3 h4 h5 h6⟩

private lemma finrank_sup_five_vertices_le (hW : Module.finrank (ZMod 2) W = 6)
    (X₀ X₁ X₂ X₃ X₄ : Vertex (ZMod 2) W) :
    Module.finrank (ZMod 2) ↥(X₀.1 ⊔ X₁.1 ⊔ X₂.1 ⊔ X₃.1 ⊔ X₄.1) ≤ 5 := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have hle2 : ∀ A B : Submodule (ZMod 2) W,
      Module.finrank (ZMod 2) ↥(A ⊔ B) ≤
        Module.finrank (ZMod 2) A + Module.finrank (ZMod 2) B := fun A B ↦ by
    have := Submodule.finrank_sup_add_finrank_inf_eq A B
    omega
  have h1 := hle2 (X₀.1 ⊔ X₁.1 ⊔ X₂.1 ⊔ X₃.1) X₄.1
  have h2 := hle2 (X₀.1 ⊔ X₁.1 ⊔ X₂.1) X₃.1
  have h3 := hle2 (X₀.1 ⊔ X₁.1) X₂.1
  have h4 := hle2 X₀.1 X₁.1
  rw [X₀.2, X₁.2, X₂.2, X₃.2, X₄.2] at *
  omega

/-- Direct Case 1 pentagon exclusion (`main.tex`, lines 675–680): in Case 1, `simpleGraph E`
contains no $5$-cycle. -/
theorem not_exists_pentagon_of_case1
    (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0)
    (hcase1 : ∀ H : Submodule (ZMod 2) W, Module.finrank (ZMod 2) H = 5 →
      ∃ P : Vertex (ZMod 2) W, hyperplaneSpecialPts hE.isRegular H ⊆
        {Q : Vertex (ZMod 2) W | Q.1 ≤ hE.isRegular.nhdSubspace P}) :
    ¬ ∃ (X₀ : Vertex (ZMod 2) W) (c : (simpleGraph E).Walk X₀ X₀),
      c.IsCycle ∧ c.length = 5 := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite (ZMod 2)
  rintro ⟨X₀, c, hc, hlen⟩
  rcases c with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  rename_i X₁ X₂ X₃ X₄
  have hnd := hc.support_nodup
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨h12, h13, h14, _⟩, ⟨h23, h24, h20⟩, ⟨h34, h30⟩, h40, -⟩ := hnd
  have hadj01 : Adj E X₀ X₁ := simpleGraph_adj.mp a0
  have hadj12 : Adj E X₁ X₂ := simpleGraph_adj.mp a1
  have hadj23 : Adj E X₂ X₃ := simpleGraph_adj.mp a2
  have hadj34 : Adj E X₃ X₄ := simpleGraph_adj.mp a3
  have hadj40 : Adj E X₄ X₀ := simpleGraph_adj.mp a4
  let U : Submodule (ZMod 2) W := X₀.1 ⊔ X₁.1 ⊔ X₂.1 ⊔ X₃.1 ⊔ X₄.1
  have hU_le : Module.finrank (ZMod 2) U ≤ 5 := finrank_sup_five_vertices_le hW X₀ X₁ X₂ X₃ X₄
  obtain ⟨H, hH_dim, hHU⟩ := Submodule.exists_finrank_eq_add_and_inf_eq U U le_rfl
    (d := 5 - Module.finrank (ZMod 2) U) (by rw [hW]; omega)
  have hH : Module.finrank (ZMod 2) H = 5 := by omega
  have hUH : U ≤ H := inf_eq_right.mp hHU
  rw [sup_le_iff, sup_le_iff, sup_le_iff, sup_le_iff] at hUH
  obtain ⟨⟨⟨⟨hX0_H, hX1_H⟩, hX2_H⟩, hX3_H⟩, hX4_H⟩ := hUH
  let e0 : Submodule (ZMod 2) W := X₀.1 ⊔ X₁.1
  let e1 : Submodule (ZMod 2) W := X₁.1 ⊔ X₂.1
  let e2 : Submodule (ZMod 2) W := X₂.1 ⊔ X₃.1
  let e3 : Submodule (ZMod 2) W := X₃.1 ⊔ X₄.1
  let e4 : Submodule (ZMod 2) W := X₄.1 ⊔ X₀.1
  have mk_EH : ∀ {A B : Vertex (ZMod 2) W}, Adj E A B → A.1 ≤ H → B.1 ≤ H →
      A.1 ⊔ B.1 ∈ hyperplaneLines E H := fun hAB hA hB ↦
    mem_hyperplaneLines_iff.mpr ⟨hAB.sup_mem, sup_le hA hB⟩
  have he0_EH := mk_EH hadj01 hX0_H hX1_H
  have he1_EH := mk_EH hadj12 hX1_H hX2_H
  have he2_EH := mk_EH hadj23 hX2_H hX3_H
  have he3_EH := mk_EH hadj34 hX3_H hX4_H
  have he4_EH := mk_EH hadj40 hX4_H hX0_H
  have no_two_cn : ∀ {A B C D : Vertex (ZMod 2) W},
      A ≠ B → C ≠ D → Adj E A C → Adj E B C → Adj E A D → Adj E B D → False := by
    intro A B C D hAB hCD hAC hBC hAD hBD
    have hsub : ({C, D} : Set (Vertex (ZMod 2) W)) ⊆ (simpleGraph E).commonNeighbors A B := by
      intro Z hZ
      rcases hZ with rfl | rfl
      · exact ⟨simpleGraph_adj.mpr hAC, simpleGraph_adj.mpr hBC⟩
      · exact ⟨simpleGraph_adj.mpr hAD, simpleGraph_adj.mpr hBD⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hCD] at hle
    rcases hE.commonNeighbors_eq hAB with h0 | h1 <;> omega
  have he_ne : ∀ {A B C D F : Vertex (ZMod 2) W},
      A ≠ C → A ≠ D → C ≠ F → Adj E B C → Adj E C D → Adj E D F → Adj E F A →
      A.1 ⊔ B.1 ≠ B.1 ⊔ C.1 := by
    intro A B C D F hAC hAD hCF hBC hCD hDF hFA heq
    have hAC_adj : Adj E A C := adj_of_mem_edge hE.isSubspaceGraph hBC.sup_mem hAC
      (heq ▸ le_sup_left) le_sup_right
    exact no_two_cn hAD hCF hAC_adj hCD.symm hFA.symm hDF
  have he01_ne : e0 ≠ e1 := he_ne (Ne.symm h20) (Ne.symm h30) h24 hadj12 hadj23 hadj34 hadj40
  have he12_ne : e1 ≠ e2 := he_ne h13 h14 h30 hadj23 hadj34 hadj40 hadj01
  have he23_ne : e2 ≠ e3 := he_ne h24 h20 (Ne.symm h14) hadj34 hadj40 hadj01 hadj12
  have he34_ne : e3 ≠ e4 := he_ne h30 (Ne.symm h13) (Ne.symm h20) hadj40 hadj01 hadj12 hadj23
  have he40_ne : e4 ≠ e0 := he_ne (Ne.symm h14) (Ne.symm h24) h13 hadj01 hadj12 hadj23 hadj34
  have hmem_S : ∀ {Q : Vertex (ZMod 2) W} {l₁ l₂ : Submodule (ZMod 2) W},
      Q.1 ≤ H → l₁ ∈ hyperplaneLines E H → l₂ ∈ hyperplaneLines E H →
      l₁ ≠ l₂ → Q.1 ≤ l₁ → Q.1 ≤ l₂ → Q ∈ hyperplaneSpecialPts hE.isRegular H := by
    intro Q l₁ l₂ hQH hl₁ hl₂ hne hQl₁ hQl₂
    have hsub : ({l₁, l₂} : Set (Submodule (ZMod 2) W)) ⊆
        {e ∈ hyperplaneLines E H | Q.1 ≤ e} := by
      intro e he
      rcases he with rfl | rfl
      exacts [⟨hl₁, hQl₁⟩, ⟨hl₂, hQl₂⟩]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hne] at hle
    rcases ncard_hyperplaneLines_through_eq_one_or_three hW hE hH hQH with h1 | h3
    · omega
    · exact (ncard_hyperplaneLines_through_eq_three_iff hW hE hH hQH).mp h3
  have hX0_S := hmem_S hX0_H he4_EH he0_EH he40_ne le_sup_right le_sup_left
  have hX1_S := hmem_S hX1_H he0_EH he1_EH he01_ne le_sup_right le_sup_left
  have hX2_S := hmem_S hX2_H he1_EH he2_EH he12_ne le_sup_right le_sup_left
  have hX3_S := hmem_S hX3_H he2_EH he3_EH he23_ne le_sup_right le_sup_left
  obtain ⟨P, -, hSH_eq⟩ := case1_of_forall_hyperplane_subset hW hE hcase1 H hH
  have hle_P : ∀ {Q : Vertex (ZMod 2) W},
      Q ∈ hyperplaneSpecialPts hE.isRegular H → Q.1 ≤ hE.isRegular.nhdSubspace P := fun hQ ↦ by
    rwa [hSH_eq] at hQ
  have he0_le : e0 ≤ hE.isRegular.nhdSubspace P := sup_le (hle_P hX0_S) (hle_P hX1_S)
  have he1_le : e1 ≤ hE.isRegular.nhdSubspace P := sup_le (hle_P hX1_S) (hle_P hX2_S)
  have he2_le : e2 ≤ hE.isRegular.nhdSubspace P := sup_le (hle_P hX2_S) (hle_P hX3_S)
  have hP_e0 : P.1 ≤ e0 := vertex_le_of_edge_le_nhdSubspace hW hE hadj01.sup_mem he0_le
  have hP_e1 : P.1 ≤ e1 := vertex_le_of_edge_le_nhdSubspace hW hE hadj12.sup_mem he1_le
  have hP_e2 : P.1 ≤ e2 := vertex_le_of_edge_le_nhdSubspace hW hE hadj23.sup_mem he2_le
  have eq_of_common : ∀ {A : Vertex (ZMod 2) W} {l₁ l₂ : Submodule (ZMod 2) W},
      l₁ ∈ E → l₂ ∈ E → l₁ ≠ l₂ →
      P.1 ≤ l₁ → P.1 ≤ l₂ → A.1 ≤ l₁ → A.1 ≤ l₂ → P = A := by
    intro A l₁ l₂ hl₁ hl₂ hne hPl₁ hPl₂ hAl₁ hAl₂
    by_contra hPA
    exact hne ((line_eq_sup_of_mem hE.isSubspaceGraph hl₁ hPA hPl₁ hAl₁).trans
      (line_eq_sup_of_mem hE.isSubspaceGraph hl₂ hPA hPl₂ hAl₂).symm)
  have hPX1 : P = X₁ :=
    eq_of_common hadj01.sup_mem hadj12.sup_mem he01_ne hP_e0 hP_e1 le_sup_right le_sup_left
  have hPX2 : P = X₂ :=
    eq_of_common hadj12.sup_mem hadj23.sup_mem he12_ne hP_e1 hP_e2 le_sup_right le_sup_left
  exact h12 (hPX1.symm.trans hPX2)

/-- Direct Case 1 decagon exclusion (`main.tex`, lines 675–680): in Case 1, the Levi incidence
graph of `(Vertex (ZMod 2) W, {e : Submodule (ZMod 2) W // e ∈ E})` contains no $10$-cycle. -/
theorem not_exists_decagon_leviGraph_of_case1
    (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0)
    (hcase1 : ∀ H : Submodule (ZMod 2) W, Module.finrank (ZMod 2) H = 5 →
      ∃ P : Vertex (ZMod 2) W, hyperplaneSpecialPts hE.isRegular H ⊆
        {Q : Vertex (ZMod 2) W | Q.1 ≤ hE.isRegular.nhdSubspace P}) :
    ¬ ∃ (u : Vertex (ZMod 2) W ⊕ {e : Submodule (ZMod 2) W // e ∈ E})
      (c : (Configuration.leviGraph (Vertex (ZMod 2) W)
        {e : Submodule (ZMod 2) W // e ∈ E}).Walk u u),
      c.IsCycle ∧ c.length = 10 := by
  let P := Vertex (ZMod 2) W
  let L := {e : Submodule (ZMod 2) W // e ∈ E}
  let G := Configuration.leviGraph P L
  have step2 : ∀ {A : P} {v w : P ⊕ L}, G.Adj (Sum.inl A) v → G.Adj v w →
      ∃ (l : L) (B : P), v = Sum.inr l ∧ w = Sum.inl B ∧ A.1 ≤ l.1 ∧ B.1 ≤ l.1 := by
    intro A v w av vw
    rcases v with _ | l
    · exact absurd av Configuration.not_leviGraph_adj_inl_inl
    · rcases w with B | _
      · exact ⟨l, B, rfl, rfl,
          mem_subspaceEdge_iff.mp (Configuration.leviGraph_adj_inl_inr.mp av),
          mem_subspaceEdge_iff.mp (Configuration.leviGraph_adj_inr_inl.mp vw)⟩
      · exact absurd vw Configuration.not_leviGraph_adj_inr_inr
  suffices hpt : ∀ (X₀ : P) (c : G.Walk (Sum.inl X₀) (Sum.inl X₀)),
      c.IsCycle → c.length = 10 → False by
    rintro ⟨u, c, hc, hlen⟩
    rcases u with X₀ | l₀
    · exact hpt X₀ c hc hlen
    · rcases c with _ | ⟨hadj0, c'⟩
      · simp at hlen
      · rename_i v₁
        rcases v₁ with X₀ | _
        · have hmem : Sum.inl X₀ ∈ (SimpleGraph.Walk.cons hadj0 c').support := by simp
          exact hpt X₀ _ (hc.rotate hmem) ((SimpleGraph.Walk.length_rotate _ _ hmem).trans hlen)
        · exact absurd hadj0 Configuration.not_leviGraph_adj_inr_inr
  intro X₀ c hc hlen
  rcases c with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ |
      ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  obtain ⟨l0, X₁, rfl, rfl, h0a, h1a⟩ := step2 a0 a1
  obtain ⟨l1, X₂, rfl, rfl, h1b, h2b⟩ := step2 a2 a3
  obtain ⟨l2, X₃, rfl, rfl, h2c, h3c⟩ := step2 a4 a5
  obtain ⟨l3, X₄, rfl, rfl, h3d, h4d⟩ := step2 a6 a7
  obtain ⟨l4, X₀', rfl, h0eq, h4e, h0e⟩ := step2 a8 a9
  have hX0' : X₀' = X₀ := (Sum.inl.inj h0eq).symm
  subst X₀'
  have hnd := hc.support_nodup
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have h01 : X₀ ≠ X₁ := fun h ↦ by rw [h] at hnd; simp at hnd
  have h12 : X₁ ≠ X₂ := fun h ↦ by rw [h] at hnd; simp at hnd
  have h23 : X₂ ≠ X₃ := fun h ↦ by rw [h] at hnd; simp at hnd
  have h34 : X₃ ≠ X₄ := fun h ↦ by rw [h] at hnd; simp at hnd
  have h40 : X₄ ≠ X₀ := fun h ↦ by rw [h] at hnd; simp at hnd
  have h02 : X₀ ≠ X₂ := fun h ↦ by rw [h] at hnd; simp at hnd
  have h03 : X₀ ≠ X₃ := fun h ↦ by rw [h] at hnd; simp at hnd
  have h13 : X₁ ≠ X₃ := fun h ↦ by rw [h] at hnd; simp at hnd
  have h14 : X₁ ≠ X₄ := fun h ↦ by rw [h] at hnd; simp at hnd
  have h24 : X₂ ≠ X₄ := fun h ↦ by rw [h] at hnd; simp at hnd
  have mk_adj : ∀ {l : L} {A B : P}, A ≠ B → A.1 ≤ l.1 → B.1 ≤ l.1 →
      (simpleGraph E).Adj A B := fun {l A B} hne hA hB ↦
    simpleGraph_adj.mpr (adj_of_mem_edge hE.isSubspaceGraph l.2 hne hA hB)
  have hadj01 := mk_adj h01 h0a h1a
  have hadj12 := mk_adj h12 h1b h2b
  have hadj23 := mk_adj h23 h2c h3c
  have hadj34 := mk_adj h34 h3d h4d
  have hadj40 := mk_adj h40 h4e h0e
  let w : (simpleGraph E).Walk X₀ X₀ :=
    .cons hadj01 (.cons hadj12 (.cons hadj23 (.cons hadj34 (.cons hadj40 .nil))))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨SimpleGraph.Walk.IsPath.mk' ?_, by simp [w]⟩
    rw [SimpleGraph.Walk.support_tail_of_not_nil _ (by simp [w])]
    simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨h12, h13, h14, h01.symm⟩, ⟨h23, h24, h02.symm⟩, ⟨h34, h03.symm⟩, h40,
      not_false, List.nodup_nil⟩
  exact not_exists_pentagon_of_case1 hW hE hcase1 ⟨X₀, w, hw, by simp [w]⟩

/-- In Case 1 of the classification proposition (`main.tex`, lines 675–680), the point-line
incidence structure `(Vertex (ZMod 2) W, {e : Submodule (ZMod 2) W // e ∈ E})` is a generalized
hexagon of order `(2, 2)`. -/
theorem isMetricGeneralizedHexagonOfOrder_of_case1
    (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0)
    (hcase1 : ∀ H : Submodule (ZMod 2) W, Module.finrank (ZMod 2) H = 5 →
      ∃ P : Vertex (ZMod 2) W, hyperplaneSpecialPts hE.isRegular H ⊆
        {Q : Vertex (ZMod 2) W | Q.1 ≤ hE.isRegular.nhdSubspace P}) :
    Configuration.IsMetricGeneralizedHexagonOfOrder (Vertex (ZMod 2) W)
      {e : Submodule (ZMod 2) W // e ∈ E} 2 2 := by
  obtain ⟨φ, hφ⟩ := projEquiv_iff.mp (projEquiv_splitCayleyGraph_of_case1 hW hE hcase1)
  exact (Configuration.Iso.isMetricGeneralizedHexagonOfOrder_iff
    (configurationIsoOfProjEquiv φ hφ)).mpr isMetricGeneralizedHexagonOfOrder_splitCayleyGraph

end Case1Main

end Papers.arxiv_2405_13230
