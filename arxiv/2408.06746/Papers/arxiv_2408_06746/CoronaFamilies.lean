module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dian Kastika Syofyan, Suhadi Wido Saputro, Edy Tri Baskoro, and Ira Apni Purwasih,
"On the locating-chromatic number of corona product of graphs", arXiv:2408.06746 (2024-08-13),
https://arxiv.org/abs/2408.06746. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_06746.GeneralCorona

import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# Tightness and Strict-Intermediate Corona Families

Formalization of the tightness theorems and intermediate-value construction in Section 2 of
Dian Kastika Syofyan, Suhadi Wido Saputro, Edy Tri Baskoro, and Ira Apni Purwasih, *On the
locating-chromatic number of corona product of graphs*
(`locating_corona.tex`, `arXiv:2408.06746`):

1. **Lower-bound tightness (Section 2, L162–203)**: exact join evaluations
   `locatingChromaticNumber_pathGraph_two_join_top_unit` (`χ_L(P_2 + K_1) = 3`) and
   `locatingChromaticNumber_cycleGraph_four_join_top_unit` (`χ_L(C_4 + K_1) = 5`), together with
   `locatingChromaticNumber_pathGraph_three_corona_sum` (`χ_L(P_3 ⊙ (P_2 ⊔ C_4)) = 5`) and
   `exists_corona_locatingChromaticNumber_eq_iSup_join`.
2. **Upper-bound tightness (Section 2, L205–214)**:
   `locatingChromaticNumber_pathGraph_two_corona_pathGraph_two` (`χ_L(P_2 ⊙ P_2) = 4`) and
   `exists_corona_locatingChromaticNumber_eq_add_finsum`.
3. **Strict intermediate family (`\label{teo2}`, L217–251)**:
   `locatingChromaticNumber_corona_compl_top_eq_add_one` (`χ_L(G ⊙ K̄_k) = k + 1` for connected
   `G` on `1 ≤ |V| ≤ k + 1` vertices with `2 ≤ k`), yielding both
   `exists_corona_locatingChromaticNumber_strict_between` (`P_3 ⊙ K̄_2` with `2 < 3 < 5`) and
   `exists_corona_locatingChromaticNumber_between`, together with the
   counterexample `erratum2_teo2_l244_counterexample` to the L244 proof step.

## Main declarations

- `Papers.arxiv_2408_06746.locatingChromaticNumber_pathGraph_two_join_top_unit`
- `Papers.arxiv_2408_06746.locatingChromaticNumber_cycleGraph_four_join_top_unit`
- `Papers.arxiv_2408_06746.locatingChromaticNumber_pathGraph_three_corona_sum`
- `Papers.arxiv_2408_06746.exists_corona_locatingChromaticNumber_eq_iSup_join`
- `Papers.arxiv_2408_06746.locatingChromaticNumber_pathGraph_two_corona_pathGraph_two`
- `Papers.arxiv_2408_06746.exists_corona_locatingChromaticNumber_eq_add_finsum`
- `Papers.arxiv_2408_06746.locatingChromaticNumber_corona_compl_top_eq_add_one`
- `Papers.arxiv_2408_06746.exists_corona_locatingChromaticNumber_strict_between`
- `Papers.arxiv_2408_06746.exists_corona_locatingChromaticNumber_between`
- `Papers.arxiv_2408_06746.erratum2_teo2_l244_counterexample`

## Source correspondence

- Section 2, L162–203: `exists_corona_locatingChromaticNumber_eq_iSup_join`.
- Section 2, L205–214: `exists_corona_locatingChromaticNumber_eq_add_finsum`.
- Section 2, Theorem (`\label{teo2}`, L217–251):
  `exists_corona_locatingChromaticNumber_between` and
  `exists_corona_locatingChromaticNumber_strict_between`.

## Formalization Notes

Documents and bypasses the L244 proof-step discrepancy in `\label{teo2}` via
`erratum2_teo2_l244_counterexample`; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2408_06746

open SimpleGraph

/-! ### 1. Component-Join Evaluations (`P_2 + K_1` and `C_4 + K_1`) -/

section JoinEvaluations

/-- Exact locating-chromatic number `χ_L(P_2 + K_1) = 3`. -/
theorem locatingChromaticNumber_pathGraph_two_join_top_unit :
    ((pathGraph 2).join (⊤ : SimpleGraph Unit)).locatingChromaticNumber = 3 := by
  let Q := (pathGraph 2).join (⊤ : SimpleGraph Unit)
  have hconn : Q.Connected := (connected_pathGraph.mpr (by decide : 2 ≠ 0)).join_right _
  have hle : Q.locatingChromaticNumber ≤ 3 := by
    simpa using Q.locatingChromaticNumber_le_card
  have hcard : 3 ≤ Nat.card (Fin 2 ⊕ Unit) := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hge : 3 ≤ Q.locatingChromaticNumber :=
    hconn.three_le_locatingChromaticNumber_of_three_le_card hcard
  exact le_antisymm hle hge

private lemma cycleGraph_four_not_adj_common_nbr :
    ∀ a b k : Fin 4, a ≠ b → ¬ (cycleGraph 4).Adj a b → k ≠ a → k ≠ b →
      (cycleGraph 4).Adj a k ∧ (cycleGraph 4).Adj b k := by
  decide

/-- Exact locating-chromatic number `χ_L(C_4 + K_1) = 5`. -/
theorem locatingChromaticNumber_cycleGraph_four_join_top_unit :
    ((cycleGraph 4).join (⊤ : SimpleGraph Unit)).locatingChromaticNumber = 5 := by
  let Q := (cycleGraph 4).join (⊤ : SimpleGraph Unit)
  refine le_antisymm (by simpa using Q.locatingChromaticNumber_le_card) ?_
  rw [le_locatingChromaticNumber_iff]
  intro l hl ⟨c, hc⟩
  have hinj : Function.Injective c := by
    rintro (a | ⟨⟩) (b | ⟨⟩) hcab
    · by_cases hab_eq : a = b
      · subst hab_eq; rfl
      · by_cases hadj : (cycleGraph 4).Adj a b
        · exact absurd hcab (hc.isProperColoring (join_adj_inl.mpr hadj))
        · exfalso
          refine hc.ne_of_edist_eq (Sum.inl_injective.ne hab_eq) ?_ hcab
          rintro (k | ⟨⟩) hka hkb
          · obtain ⟨hak, hbk⟩ := cycleGraph_four_not_adj_common_nbr a b k hab_eq hadj
              (fun h ↦ hka (congrArg Sum.inl h)) (fun h ↦ hkb (congrArg Sum.inl h))
            rw [edist_eq_one_iff_adj.mpr (join_adj_inl.mpr hak),
              edist_eq_one_iff_adj.mpr (join_adj_inl.mpr hbk)]
          · rw [edist_join_inl_inr, edist_join_inl_inr]
    · exact absurd hcab (hc.isProperColoring (join_adj_inl_inr a ()))
    · exact absurd hcab (hc.isProperColoring (join_adj_inr_inl () b))
    · rfl
  have hcard := Fintype.card_le_of_injective c hinj
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hcard
  omega

end JoinEvaluations

/-! ### 2. Lower-Bound Tightness (`P_3 ⊙ (P_2 ⊔ C_4)`) -/

section LowerTightness

private abbrev V21 := Fin 3 ⊕ (Fin 3 × (Fin 2 ⊕ Fin 4))

private def adj21Bool : V21 → V21 → Bool
  | .inl u, .inl v => decide ((pathGraph 3).Adj u v)
  | .inl u, .inr (v, _) => decide (u = v)
  | .inr (u, _), .inl v => decide (u = v)
  | .inr (u, .inl w₁), .inr (v, .inl w₂) => decide (u = v ∧ (pathGraph 2).Adj w₁ w₂)
  | .inr (u, .inr w₁), .inr (v, .inr w₂) => decide (u = v ∧ (cycleGraph 4).Adj w₁ w₂)
  | .inr _, .inr _ => false

private lemma adj21_iff (x y : V21) :
    ((pathGraph 3).corona ((pathGraph 2) ⊕g (cycleGraph 4))).Adj x y ↔ adj21Bool x y = true := by
  rcases x with u | ⟨u, w₁ | w₁⟩ <;> rcases y with v | ⟨v, w₂ | w₂⟩
  · simp [adj21Bool]
  · simp [adj21Bool]
  · simp [adj21Bool]
  · simp [adj21Bool]
  · simp [adj21Bool]
  · simp [adj21Bool]
  · simp [adj21Bool]
  · simp [adj21Bool]
  · simp [adj21Bool]

private def lowerWitnessCol : V21 → Fin 5
  | .inl 0 => 4
  | .inl 1 => 0
  | .inl 2 => 2
  | .inr (_, .inl 0) => 1
  | .inr (_, .inl 1) => 3
  | .inr (0, .inr 0) => 0
  | .inr (0, .inr 1) => 1
  | .inr (0, .inr 2) => 2
  | .inr (0, .inr 3) => 3
  | .inr (1, .inr 0) => 2
  | .inr (1, .inr 1) => 1
  | .inr (1, .inr 2) => 3
  | .inr (1, .inr 3) => 4
  | .inr (2, .inr 0) => 0
  | .inr (2, .inr 1) => 3
  | .inr (2, .inr 2) => 1
  | .inr (2, .inr 3) => 4

private def lowerWitnessNbrMask : V21 → Fin 5 → Bool
  | .inl 0, a => a ≠ 4
  | .inl 1, a => a ≠ 0
  | .inl 2, a => a ≠ 2
  | .inr (0, .inl 0), a => a == 3 || a == 4
  | .inr (1, .inl 0), a => a == 0 || a == 3
  | .inr (2, .inl 0), a => a == 2 || a == 3
  | .inr (0, .inl 1), a => a == 1 || a == 4
  | .inr (1, .inl 1), a => a == 0 || a == 1
  | .inr (2, .inl 1), a => a == 1 || a == 2
  | .inr (0, .inr 0), a => a == 1 || a == 3 || a == 4
  | .inr (0, .inr 1), a => a == 0 || a == 2 || a == 4
  | .inr (0, .inr 2), a => a == 1 || a == 3 || a == 4
  | .inr (0, .inr 3), a => a == 0 || a == 2 || a == 4
  | .inr (1, .inr 0), a => a == 0 || a == 1 || a == 4
  | .inr (1, .inr 1), a => a == 0 || a == 2 || a == 3
  | .inr (1, .inr 2), a => a == 0 || a == 1 || a == 4
  | .inr (1, .inr 3), a => a == 0 || a == 2 || a == 3
  | .inr (2, .inr 0), a => a == 2 || a == 3 || a == 4
  | .inr (2, .inr 1), a => a == 0 || a == 1 || a == 2
  | .inr (2, .inr 2), a => a == 2 || a == 3 || a == 4
  | .inr (2, .inr 3), a => a == 0 || a == 1 || a == 2

private def lowerWitnessNbr : V21 → Fin 5 → V21
  | .inl 0, 0 => .inl 1
  | .inl 0, 1 => .inr (0, .inl 0)
  | .inl 0, 2 => .inr (0, .inr 2)
  | .inl 0, 3 => .inr (0, .inl 1)
  | .inl 0, 4 => .inl 0
  | .inl 1, 0 => .inl 1
  | .inl 1, 1 => .inr (1, .inl 0)
  | .inl 1, 2 => .inl 2
  | .inl 1, 3 => .inr (1, .inl 1)
  | .inl 1, 4 => .inl 0
  | .inl 2, 0 => .inl 1
  | .inl 2, 1 => .inr (2, .inl 0)
  | .inl 2, 2 => .inl 2
  | .inl 2, 3 => .inr (2, .inl 1)
  | .inl 2, 4 => .inr (2, .inr 3)
  | .inr (0, .inl 0), 3 => .inr (0, .inl 1)
  | .inr (0, .inl 0), _ => .inl 0
  | .inr (1, .inl 0), 0 => .inl 1
  | .inr (1, .inl 0), _ => .inr (1, .inl 1)
  | .inr (2, .inl 0), 2 => .inl 2
  | .inr (2, .inl 0), _ => .inr (2, .inl 1)
  | .inr (0, .inl 1), 1 => .inr (0, .inl 0)
  | .inr (0, .inl 1), _ => .inl 0
  | .inr (1, .inl 1), 0 => .inl 1
  | .inr (1, .inl 1), _ => .inr (1, .inl 0)
  | .inr (2, .inl 1), 1 => .inr (2, .inl 0)
  | .inr (2, .inl 1), _ => .inl 2
  | .inr (0, .inr 0), 1 => .inr (0, .inr 1)
  | .inr (0, .inr 0), 3 => .inr (0, .inr 3)
  | .inr (0, .inr 0), _ => .inl 0
  | .inr (0, .inr 1), 0 => .inr (0, .inr 0)
  | .inr (0, .inr 1), 2 => .inr (0, .inr 2)
  | .inr (0, .inr 1), _ => .inl 0
  | .inr (0, .inr 2), 1 => .inr (0, .inr 1)
  | .inr (0, .inr 2), 3 => .inr (0, .inr 3)
  | .inr (0, .inr 2), _ => .inl 0
  | .inr (0, .inr 3), 0 => .inr (0, .inr 0)
  | .inr (0, .inr 3), 2 => .inr (0, .inr 2)
  | .inr (0, .inr 3), _ => .inl 0
  | .inr (1, .inr 0), 1 => .inr (1, .inr 1)
  | .inr (1, .inr 0), 4 => .inr (1, .inr 3)
  | .inr (1, .inr 0), _ => .inl 1
  | .inr (1, .inr 1), 2 => .inr (1, .inr 0)
  | .inr (1, .inr 1), 3 => .inr (1, .inr 2)
  | .inr (1, .inr 1), _ => .inl 1
  | .inr (1, .inr 2), 1 => .inr (1, .inr 1)
  | .inr (1, .inr 2), 4 => .inr (1, .inr 3)
  | .inr (1, .inr 2), _ => .inl 1
  | .inr (1, .inr 3), 2 => .inr (1, .inr 0)
  | .inr (1, .inr 3), 3 => .inr (1, .inr 2)
  | .inr (1, .inr 3), _ => .inl 1
  | .inr (2, .inr 0), 3 => .inr (2, .inr 1)
  | .inr (2, .inr 0), 4 => .inr (2, .inr 3)
  | .inr (2, .inr 0), _ => .inl 2
  | .inr (2, .inr 1), 0 => .inr (2, .inr 0)
  | .inr (2, .inr 1), 1 => .inr (2, .inr 2)
  | .inr (2, .inr 1), _ => .inl 2
  | .inr (2, .inr 2), 3 => .inr (2, .inr 1)
  | .inr (2, .inr 2), 4 => .inr (2, .inr 3)
  | .inr (2, .inr 2), _ => .inl 2
  | .inr (2, .inr 3), 0 => .inr (2, .inr 0)
  | .inr (2, .inr 3), 1 => .inr (2, .inr 2)
  | .inr (2, .inr 3), _ => .inl 2

private def lowerWitnessDecode (c : Fin 5) (b0 b1 b2 b3 b4 : Bool) : V21 :=
  match c, b0, b1, b2, b3, b4 with
  | 0, false, true, true, true, true => .inl 1
  | 0, false, true, false, true, true => .inr (0, .inr 0)
  | 0, false, false, true, true, true => .inr (2, .inr 0)
  | 1, false, false, false, true, true => .inr (0, .inl 0)
  | 1, true, false, false, true, false => .inr (1, .inl 0)
  | 1, false, false, true, true, false => .inr (2, .inl 0)
  | 1, true, false, true, false, true => .inr (0, .inr 1)
  | 1, true, false, true, true, false => .inr (1, .inr 1)
  | 1, false, false, true, true, true => .inr (2, .inr 2)
  | 2, true, true, false, true, true => .inl 2
  | 2, false, true, false, true, true => .inr (0, .inr 2)
  | 2, true, true, false, false, true => .inr (1, .inr 0)
  | 3, false, true, false, false, true => .inr (0, .inl 1)
  | 3, true, true, false, false, false => .inr (1, .inl 1)
  | 3, false, true, true, false, false => .inr (2, .inl 1)
  | 3, true, false, true, false, true => .inr (0, .inr 3)
  | 3, true, true, false, false, true => .inr (1, .inr 2)
  | 3, true, true, true, false, false => .inr (2, .inr 1)
  | 4, true, true, true, true, false => .inl 0
  | 4, true, false, true, true, false => .inr (1, .inr 3)
  | 4, true, true, true, false, false => .inr (2, .inr 3)
  | _, _, _, _, _, _ => .inl 0

private lemma lowerWitnessCol_proper :
    ((pathGraph 3).corona ((pathGraph 2) ⊕g (cycleGraph 4))).IsProperColoring lowerWitnessCol := by
  intro x y hadj
  rw [adj21_iff] at hadj
  rcases x with u | ⟨u, w₁ | w₁⟩ <;> rcases y with v | ⟨v, w₂ | w₂⟩
  · revert u v hadj; decide
  · revert u v w₂ hadj; decide
  · revert u v w₂ hadj; decide
  · revert u v w₁ hadj; decide
  · revert u v w₁ w₂ hadj; decide
  · simp [adj21Bool] at hadj
  · revert u v w₁ hadj; decide
  · simp [adj21Bool] at hadj
  · revert u v w₁ w₂ hadj; decide

private lemma lowerWitnessNbr_spec (x : V21) (a : Fin 5) (h : lowerWitnessNbrMask x a = true) :
    ((pathGraph 3).corona ((pathGraph 2) ⊕g (cycleGraph 4))).Adj x (lowerWitnessNbr x a) ∧
      lowerWitnessCol (lowerWitnessNbr x a) = a := by
  rw [adj21_iff]
  rcases x with u | ⟨u, w | w⟩
  · revert u a h; decide
  · revert u w a h; decide
  · revert u w a h; decide

private lemma lowerWitness_adj_mask (x y : V21)
    (h : ((pathGraph 3).corona ((pathGraph 2) ⊕g (cycleGraph 4))).Adj x y) :
    lowerWitnessNbrMask x (lowerWitnessCol y) = true := by
  rw [adj21_iff] at h
  rcases x with u | ⟨u, w₁ | w₁⟩ <;> rcases y with v | ⟨v, w₂ | w₂⟩
  · revert u v h; decide
  · revert u v w₂ h; decide
  · revert u v w₂ h; decide
  · revert u v w₁ h; decide
  · revert u v w₁ w₂ h; decide
  · simp [adj21Bool] at h
  · revert u v w₁ h; decide
  · simp [adj21Bool] at h
  · revert u v w₁ w₂ h; decide

private lemma lowerWitness_decode_leftInv (x : V21) :
    lowerWitnessDecode (lowerWitnessCol x) (lowerWitnessNbrMask x 0) (lowerWitnessNbrMask x 1)
      (lowerWitnessNbrMask x 2) (lowerWitnessNbrMask x 3) (lowerWitnessNbrMask x 4) = x := by
  rcases x with u | ⟨u, w | w⟩
  · revert u; decide
  · revert u w; decide
  · revert u w; decide

private lemma lowerWitness_self_mask_false (x : V21) :
    lowerWitnessNbrMask x (lowerWitnessCol x) = false := by
  rcases x with u | ⟨u, w | w⟩
  · revert u; decide
  · revert u w; decide
  · revert u w; decide

private lemma isLocatingColoring_lowerWitnessCol :
    ((pathGraph 3).corona ((pathGraph 2) ⊕g (cycleGraph 4))).IsLocatingColoring
      lowerWitnessCol := by
  refine isLocatingColoring_of_adj_color lowerWitnessCol_proper fun u v huv hcol ↦ ?_
  have hmask_ne : lowerWitnessNbrMask u ≠ lowerWitnessNbrMask v := by
    intro heq
    apply huv
    calc u = lowerWitnessDecode (lowerWitnessCol u) (lowerWitnessNbrMask u 0)
            (lowerWitnessNbrMask u 1) (lowerWitnessNbrMask u 2)
            (lowerWitnessNbrMask u 3) (lowerWitnessNbrMask u 4) :=
              (lowerWitness_decode_leftInv u).symm
      _ = lowerWitnessDecode (lowerWitnessCol v) (lowerWitnessNbrMask v 0)
            (lowerWitnessNbrMask v 1) (lowerWitnessNbrMask v 2)
            (lowerWitnessNbrMask v 3) (lowerWitnessNbrMask v 4) := by rw [hcol, heq]
      _ = v := lowerWitness_decode_leftInv v
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hmask_ne
  have hau : a ≠ lowerWitnessCol u := fun h ↦ by
    subst h
    rw [lowerWitness_self_mask_false u, hcol, lowerWitness_self_mask_false v] at ha
    exact ha rfl
  refine ⟨a, hau, ?_⟩
  cases hmu : lowerWitnessNbrMask u a <;> cases hmv : lowerWitnessNbrMask v a
  · exact absurd (hmu.trans hmv.symm) ha
  · refine Or.inr ⟨⟨lowerWitnessNbr v a, lowerWitnessNbr_spec v a hmv⟩, fun w hwu hcw ↦ ?_⟩
    have htrue := lowerWitness_adj_mask u w hwu
    rw [hcw, hmu] at htrue
    exact Bool.false_ne_true htrue
  · refine Or.inl ⟨⟨lowerWitnessNbr u a, lowerWitnessNbr_spec u a hmu⟩, fun w hwv hcw ↦ ?_⟩
    have htrue := lowerWitness_adj_mask v w hwv
    rw [hcw, hmv] at htrue
    exact Bool.false_ne_true htrue
  · exact absurd (hmu.trans hmv.symm) ha

private lemma cycleGraph_four_sum_component_iso :
    let H := (pathGraph 2) ⊕g (cycleGraph 4)
    let C : H.ConnectedComponent := H.connectedComponentMk (.inr 0)
    Nonempty (C.toSimpleGraph ≃g cycleGraph 4) := by
  let H := (pathGraph 2) ⊕g (cycleGraph 4)
  let C : H.ConnectedComponent := H.connectedComponentMk (.inr 0)
  have hC_mem : ∀ i : Fin 4, Sum.inr i ∈ C.supp := fun i ↦ by
    rw [C.mem_supp_iff]
    exact ConnectedComponent.eq.mpr
      (((preconnected_cycleGraph (n := 4) 0 i).map Embedding.sumInr.toHom).symm)
  have hC_not_inl : ∀ i : Fin 2, Sum.inl i ∉ C.supp := fun i hi ↦ by
    rw [C.mem_supp_iff] at hi
    exact not_reachable_sum_inl_inr i 0 (ConnectedComponent.eq.mp hi)
  refine ⟨{
    toFun := fun ⟨x, hx⟩ ↦ match x, hx with
      | .inr i, _ => i
      | .inl i, hx => absurd hx (hC_not_inl i)
    invFun := fun i ↦ ⟨.inr i, hC_mem i⟩
    left_inv := fun ⟨x, hx⟩ ↦ by
      rcases x with i | i
      · exact absurd hx (hC_not_inl i)
      · rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := by
      rintro ⟨i | i, hi⟩ ⟨j | j, hj⟩
      · exact absurd hi (hC_not_inl i)
      · exact absurd hi (hC_not_inl i)
      · exact absurd hj (hC_not_inl j)
      · exact (C.toSimpleGraph_adj hi hj).symm }⟩

/-- Exact locating-chromatic number `χ_L(P_3 ⊙ (P_2 ⊔ C_4)) = 5`. -/
theorem locatingChromaticNumber_pathGraph_three_corona_sum :
    ((pathGraph 3).corona ((pathGraph 2) ⊕g (cycleGraph 4))).locatingChromaticNumber = 5 := by
  let G := pathGraph 3
  let H := (pathGraph 2) ⊕g (cycleGraph 4)
  refine le_antisymm
    (locatingChromaticNumber_le ⟨lowerWitnessCol, isLocatingColoring_lowerWitnessCol⟩) ?_
  let C : H.ConnectedComponent := H.connectedComponentMk (.inr 0)
  obtain ⟨isoC⟩ := cycleGraph_four_sum_component_iso
  have hC5 : (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber = 5 := by
    rw [(isoC.joinCongr Iso.refl).locatingChromaticNumber_eq,
      locatingChromaticNumber_cycleGraph_four_join_top_unit]
  calc 5 = (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber := hC5.symm
    _ ≤ ⨆ C' : H.ConnectedComponent,
          (C'.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber :=
        le_ciSup (f := fun C' : H.ConnectedComponent ↦
          (C'.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber)
          (Set.Finite.bddAbove (Set.finite_range _)) C
    _ ≤ (G.corona H).locatingChromaticNumber := iSup_join_locatingChromaticNumber_le_corona G H

/-- **Lower-bound tightness (Section 2, L162–164)**: there exist a finite connected graph `G` with
`2 ≤ Nat.card V` and a finite graph `H` such that `χ_L(G ⊙ H) = sup_C χ_L(C + K_1)`. -/
theorem exists_corona_locatingChromaticNumber_eq_iSup_join :
    ∃ (V W : Type) (_ : Finite V) (_ : Finite W) (G : SimpleGraph V) (H : SimpleGraph W),
      G.Connected ∧ 2 ≤ Nat.card V ∧
        (G.corona H).locatingChromaticNumber =
          ⨆ C : H.ConnectedComponent,
            (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber := by
  refine ⟨Fin 3, Fin 2 ⊕ Fin 4, inferInstance, inferInstance, pathGraph 3,
    (pathGraph 2) ⊕g (cycleGraph 4), connected_pathGraph.mpr (by decide), by simp, ?_⟩
  refine le_antisymm ?_ (iSup_join_locatingChromaticNumber_le_corona _ _)
  rw [locatingChromaticNumber_pathGraph_three_corona_sum]
  let H := (pathGraph 2) ⊕g (cycleGraph 4)
  let C : H.ConnectedComponent := H.connectedComponentMk (.inr 0)
  obtain ⟨isoC⟩ := cycleGraph_four_sum_component_iso
  calc 5 = ((cycleGraph 4).join (⊤ : SimpleGraph Unit)).locatingChromaticNumber :=
        locatingChromaticNumber_cycleGraph_four_join_top_unit.symm
    _ = (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber :=
        (isoC.joinCongr Iso.refl).locatingChromaticNumber_eq.symm
    _ ≤ ⨆ C' : H.ConnectedComponent,
          (C'.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber :=
        le_ciSup (f := fun C' : H.ConnectedComponent ↦
          (C'.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber)
          (Set.Finite.bddAbove (Set.finite_range _)) C

end LowerTightness

/-! ### 3. Upper-Bound Tightness (`P_2 ⊙ P_2`) -/

section UpperTightness

private lemma pathGraph_two_component_iso :
    ∀ C : (pathGraph 2).ConnectedComponent,
      (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber = 3 := by
  intro C
  obtain ⟨x, hx⟩ := C.nonempty_supp
  have hsupp : ∀ i : Fin 2, i ∈ C.supp := fun i ↦ by
    rw [C.mem_supp_iff, ← (C.mem_supp_iff x).mp hx]
    exact ConnectedComponent.eq.mpr ((connected_pathGraph.mpr (by decide : 2 ≠ 0)).preconnected i x)
  let isoC : C.toSimpleGraph ≃g pathGraph 2 :=
    { toFun := Subtype.val
      invFun := fun i ↦ ⟨i, hsupp i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ C.toSimpleGraph_adj a.2 b.2 }
  rw [(isoC.joinCongr Iso.refl).locatingChromaticNumber_eq,
    locatingChromaticNumber_pathGraph_two_join_top_unit]

/-- Exact locating-chromatic number `χ_L(P_2 ⊙ P_2) = 4`. -/
theorem locatingChromaticNumber_pathGraph_two_corona_pathGraph_two :
    ((pathGraph 2).corona (pathGraph 2)).locatingChromaticNumber = 4 := by
  let G := pathGraph 2
  have hsub : Subsingleton G.ConnectedComponent := by
    refine ⟨fun C₁ C₂ ↦ ?_⟩
    obtain ⟨x, hx⟩ := C₁.nonempty_supp
    obtain ⟨y, hy⟩ := C₂.nonempty_supp
    rw [← (C₁.mem_supp_iff x).mp hx, ← (C₂.mem_supp_iff y).mp hy]
    exact ConnectedComponent.eq.mpr ((connected_pathGraph.mpr (by decide : 2 ≠ 0)) x y)
  let C0 : G.ConnectedComponent := G.connectedComponentMk 0
  have hup : (G.corona G).locatingChromaticNumber ≤ 4 := by
    calc (G.corona G).locatingChromaticNumber
        ≤ G.locatingChromaticNumber +
            ∑ᶠ C : G.ConnectedComponent,
              ((C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber - 1) :=
          corona_locatingChromaticNumber_le_add_finsum G G
      _ = 2 + (3 - 1) := by
          rw [locatingChromaticNumber_pathGraph_two, finsum_eq_single _ C0 (fun C hC ↦
            absurd (Subsingleton.elim C C0) hC), pathGraph_two_component_iso C0]
      _ = 4 := rfl
  refine le_antisymm hup ?_
  rw [le_locatingChromaticNumber_iff]
  intro l hl ⟨c, hc⟩
  have h0_1 : c (.inl 0) ≠ c (.inl 1) :=
    hc.isProperColoring (corona_adj_inl_inl.mpr (by decide : (pathGraph 2).Adj 0 1))
  have h0_f0 : c (.inl 0) ≠ c (.inr (0, 0)) :=
    hc.isProperColoring (corona_adj_inl_inr.mpr rfl)
  have h0_f1 : c (.inl 0) ≠ c (.inr (0, 1)) :=
    hc.isProperColoring (corona_adj_inl_inr.mpr rfl)
  have hf0_f1 : c (.inr (0, 0)) ≠ c (.inr (0, 1)) :=
    hc.isProperColoring (corona_adj_inr_inr.mpr ⟨rfl, (by decide : (pathGraph 2).Adj 0 1)⟩)
  have h1_g0 : c (.inl 1) ≠ c (.inr (1, 0)) :=
    hc.isProperColoring (corona_adj_inl_inr.mpr rfl)
  have h1_g1 : c (.inl 1) ≠ c (.inr (1, 1)) :=
    hc.isProperColoring (corona_adj_inl_inr.mpr rfl)
  have hg0_g1 : c (.inr (1, 0)) ≠ c (.inr (1, 1)) :=
    hc.isProperColoring (corona_adj_inr_inr.mpr ⟨rfl, (by decide : (pathGraph 2).Adj 0 1)⟩)
  have hl3 : l = 3 := by
    let f3 : Fin 3 → Fin l := fun i ↦ match i with
      | 0 => c (.inl 0)
      | 1 => c (.inr (0, 0))
      | 2 => c (.inr (0, 1))
    have hinj3 : Function.Injective f3 := by
      intro a b h
      fin_cases a <;> fin_cases b <;> first
        | rfl | exact absurd h h0_f0 | exact absurd h h0_f1 | exact absurd h hf0_f1
        | exact absurd h.symm h0_f0 | exact absurd h.symm h0_f1 | exact absurd h.symm hf0_f1
    have hcard := Fintype.card_le_of_injective f3 hinj3
    rw [Fintype.card_fin, Fintype.card_fin] at hcard
    omega
  subst hl3
  have hex_x : ∃ x : Fin 2 ⊕ (Fin 2 × Fin 2), (x = .inr (0, 0) ∨ x = .inr (0, 1)) ∧
      c x ≠ c (.inl 0) ∧ c x ≠ c (.inl 1) := by
    by_cases hA : c (.inr (0, 0)) = c (.inl 1)
    · refine ⟨.inr (0, 1), Or.inr rfl, h0_f1.symm, fun h ↦ hf0_f1 (hA.trans h.symm)⟩
    · exact ⟨.inr (0, 0), Or.inl rfl, h0_f0.symm, hA⟩
  have hex_y : ∃ y : Fin 2 ⊕ (Fin 2 × Fin 2), (y = .inr (1, 0) ∨ y = .inr (1, 1)) ∧
      c y ≠ c (.inl 0) ∧ c y ≠ c (.inl 1) := by
    by_cases hB : c (.inr (1, 0)) = c (.inl 0)
    · refine ⟨.inr (1, 1), Or.inr rfl, fun h ↦ hg0_g1 (hB.trans h.symm), h1_g1.symm⟩
    · exact ⟨.inr (1, 0), Or.inl rfl, hB, h1_g0.symm⟩
  obtain ⟨x, hx_mem, hx0, hx1⟩ := hex_x
  obtain ⟨y, hy_mem, hy0, hy1⟩ := hex_y
  have hcxy : c x = c y := by
    have ha := (c x).isLt; have hb := (c y).isLt
    have h0 := (c (.inl 0)).isLt; have h1 := (c (.inl 1)).isLt
    have hne01 := Fin.val_ne_of_ne h0_1
    have hnex0 := Fin.val_ne_of_ne hx0; have hnex1 := Fin.val_ne_of_ne hx1
    have hney0 := Fin.val_ne_of_ne hy0; have hney1 := Fin.val_ne_of_ne hy1
    exact Fin.ext (by omega)
  have hxy_ne : x ≠ y := by
    rcases hx_mem with rfl | rfl <;> rcases hy_mem with rfl | rfl <;> decide
  have hx_nbr0 : (G.corona G).Adj x (.inl 0) := by
    rcases hx_mem with rfl | rfl <;> exact corona_adj_inr_inl.mpr rfl
  have hx_nbr1 : ∃ x', (G.corona G).Adj x x' ∧ c x' = c (.inl 1) := by
    rcases hx_mem with rfl | rfl
    · refine ⟨.inr (0, 1), corona_adj_inr_inr.mpr ⟨rfl, by decide⟩, ?_⟩
      have ha := (c (.inr (0, 1))).isLt; have h0 := (c (.inl 0)).isLt
      have h1 := (c (.inl 1)).isLt; have hx := (c (.inr (0, 0))).isLt
      have h01 := Fin.val_ne_of_ne h0_1
      have h0f := Fin.val_ne_of_ne h0_f1
      have hff := Fin.val_ne_of_ne hf0_f1
      have hx0' := Fin.val_ne_of_ne hx0
      have hx1' := Fin.val_ne_of_ne hx1
      exact Fin.ext (by omega)
    · refine ⟨.inr (0, 0), corona_adj_inr_inr.mpr ⟨rfl, by decide⟩, ?_⟩
      have ha := (c (.inr (0, 0))).isLt; have h0 := (c (.inl 0)).isLt
      have h1 := (c (.inl 1)).isLt; have hx := (c (.inr (0, 1))).isLt
      have h01 := Fin.val_ne_of_ne h0_1
      have h0f := Fin.val_ne_of_ne h0_f0
      have hff := Fin.val_ne_of_ne hf0_f1
      have hx0' := Fin.val_ne_of_ne hx0
      have hx1' := Fin.val_ne_of_ne hx1
      exact Fin.ext (by omega)
  have hy_nbr1 : (G.corona G).Adj y (.inl 1) := by
    rcases hy_mem with rfl | rfl <;> exact corona_adj_inr_inl.mpr rfl
  have hy_nbr0 : ∃ y', (G.corona G).Adj y y' ∧ c y' = c (.inl 0) := by
    rcases hy_mem with rfl | rfl
    · refine ⟨.inr (1, 1), corona_adj_inr_inr.mpr ⟨rfl, by decide⟩, ?_⟩
      have ha := (c (.inr (1, 1))).isLt; have h0 := (c (.inl 0)).isLt
      have h1 := (c (.inl 1)).isLt; have hy := (c (.inr (1, 0))).isLt
      have h01 := Fin.val_ne_of_ne h0_1
      have h1g := Fin.val_ne_of_ne h1_g1
      have hgg := Fin.val_ne_of_ne hg0_g1
      have hy0' := Fin.val_ne_of_ne hy0
      have hy1' := Fin.val_ne_of_ne hy1
      exact Fin.ext (by omega)
    · refine ⟨.inr (1, 0), corona_adj_inr_inr.mpr ⟨rfl, by decide⟩, ?_⟩
      have ha := (c (.inr (1, 0))).isLt; have h0 := (c (.inl 0)).isLt
      have h1 := (c (.inl 1)).isLt; have hy := (c (.inr (1, 1))).isLt
      have h01 := Fin.val_ne_of_ne h0_1
      have h1g := Fin.val_ne_of_ne h1_g0
      have hgg := Fin.val_ne_of_ne hg0_g1
      have hy0' := Fin.val_ne_of_ne hy0
      have hy1' := Fin.val_ne_of_ne hy1
      exact Fin.ext (by omega)
  apply hxy_ne
  refine hc.injective_colorCode (funext fun a ↦ ?_)
  rcases (by
    have ha := a.isLt; have h0 := (c (.inl 0)).isLt
    have h1 := (c (.inl 1)).isLt; have hx := (c x).isLt
    have h01 := Fin.val_ne_of_ne h0_1
    have hx0' := Fin.val_ne_of_ne hx0; have hx1' := Fin.val_ne_of_ne hx1
    have hcas : a.val = (c x).val ∨ a.val = (c (.inl 0)).val ∨ a.val = (c (.inl 1)).val := by
      omega
    exact hcas.imp Fin.ext (Or.imp Fin.ext Fin.ext)) with rfl | rfl | rfl
  · rw [colorCode_apply, colorCode_apply, colorClassEDist_self, hcxy, colorClassEDist_self]
  · obtain ⟨y', hy', hcy'⟩ := hy_nbr0
    rw [colorCode_apply, colorCode_apply,
      colorClassEDist_eq_one_of_adj hx_nbr0 rfl hx0,
      colorClassEDist_eq_one_of_adj hy' hcy' hy0]
  · obtain ⟨x', hx', hcx'⟩ := hx_nbr1
    rw [colorCode_apply, colorCode_apply,
      colorClassEDist_eq_one_of_adj hx' hcx' hx1,
      colorClassEDist_eq_one_of_adj hy_nbr1 rfl hy1]

/-- **Upper-bound tightness (Section 2, L205–207)**: there exist a finite connected graph `G` with
`2 ≤ Nat.card V` and a finite graph `H` such that
`χ_L(G ⊙ H) = χ_L(G) + ∑ᶠ C, (χ_L(C + K_1) - 1)`. -/
theorem exists_corona_locatingChromaticNumber_eq_add_finsum :
    ∃ (V W : Type) (_ : Finite V) (_ : Finite W) (G : SimpleGraph V) (H : SimpleGraph W),
      G.Connected ∧ 2 ≤ Nat.card V ∧
        (G.corona H).locatingChromaticNumber =
          G.locatingChromaticNumber +
            ∑ᶠ C : H.ConnectedComponent,
              ((C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber - 1) := by
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, pathGraph 2, pathGraph 2,
    connected_pathGraph.mpr (by decide), by simp, ?_⟩
  let G := pathGraph 2
  have hsub : Subsingleton G.ConnectedComponent := by
    refine ⟨fun C₁ C₂ ↦ ?_⟩
    obtain ⟨x, hx⟩ := C₁.nonempty_supp
    obtain ⟨y, hy⟩ := C₂.nonempty_supp
    rw [← (C₁.mem_supp_iff x).mp hx, ← (C₂.mem_supp_iff y).mp hy]
    exact ConnectedComponent.eq.mpr ((connected_pathGraph.mpr (by decide : 2 ≠ 0)) x y)
  let C0 : G.ConnectedComponent := G.connectedComponentMk 0
  rw [locatingChromaticNumber_pathGraph_two_corona_pathGraph_two,
    locatingChromaticNumber_pathGraph_two, finsum_eq_single _ C0 (fun C hC ↦
      absurd (Subsingleton.elim C C0) hC), pathGraph_two_component_iso C0]

end UpperTightness

/-! ### 4. Strict Intermediate Family and Theorem `\label{teo2}` -/

section IntermediateFamily

private lemma compl_top_corona_coloring_aux {V : Type*} [Finite V]
    (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) (hn : Nat.card V ≤ k + 1) :
    (G.corona (⊤ : SimpleGraph (Fin k))ᶜ).locatingChromaticNumber ≤ k + 1 := by
  let H := (⊤ : SimpleGraph (Fin k))ᶜ
  let n := Nat.card V
  let e : V ≃ Fin n := Finite.equivFin V
  let col : V ⊕ (V × Fin k) → Fin (k + 1)
    | .inl u => ⟨(e u).val, (e u).isLt.trans_le hn⟩
    | .inr (u, j) =>
      if (e u).val = j.val then ⟨k, Nat.lt_succ_self k⟩
      else ⟨j.val, j.isLt.trans (Nat.lt_succ_self k)⟩
  have hprop : (G.corona H).IsProperColoring col := by
    rintro (u | ⟨u, j₁⟩) (v | ⟨v, j₂⟩) hadj heq
    · exact G.ne_of_adj (corona_adj_inl_inl.mp hadj)
        (e.injective (Fin.ext (by simpa [col] using congrArg Fin.val heq)))
    · obtain rfl : u = v := corona_adj_inl_inr.mp hadj
      dsimp only [col] at heq
      have hval := congrArg Fin.val heq
      have hlt : (e u).val < k + 1 := (e u).isLt.trans_le hn
      split_ifs at hval with h1
      · change (e u).val = k at hval
        have := j₂.isLt
        omega
      · exact h1 hval
    · obtain rfl : u = v := corona_adj_inr_inl.mp hadj
      dsimp only [col] at heq
      have hval := congrArg Fin.val heq
      have hlt : (e u).val < k + 1 := (e u).isLt.trans_le hn
      split_ifs at hval with h1
      · change k = (e u).val at hval
        have := j₁.isLt
        omega
      · exact h1 hval.symm
    · obtain ⟨_, hadjH⟩ := corona_adj_inr_inr.mp hadj
      simp [H] at hadjH
  have hcol_inr_inj : ∀ (u : V), Function.Injective (fun j : Fin k ↦ col (.inr (u, j))) := by
    intro u j₁ j₂ heq
    dsimp only [col] at heq
    have hval := congrArg Fin.val heq
    split_ifs at hval with h1 h2 h2
    · exact Fin.ext (h1.symm.trans h2)
    · change k = j₂.val at hval; have := j₂.isLt; omega
    · change j₁.val = k at hval; have := j₁.isLt; omega
    · exact Fin.ext hval
  have hloc : (G.corona H).IsLocatingColoring col := by
    refine isLocatingColoring_of_adj_color hprop fun x y hxy heq ↦ ?_
    rcases x with u | ⟨u, j⟩ <;> rcases y with v | ⟨v, q⟩
    · exact absurd (e.injective (Fin.ext (by simpa [col] using congrArg Fin.val heq)))
        (fun h ↦ hxy (congrArg Sum.inl h))
    · let j0 : Fin k := ⟨0, by omega⟩
      let j1 : Fin k := ⟨1, by omega⟩
      have hadj0 : (G.corona H).Adj (.inl u) (.inr (u, j0)) := corona_adj_inl_inr.mpr rfl
      have hadj1 : (G.corona H).Adj (.inl u) (.inr (u, j1)) := corona_adj_inl_inr.mpr rfl
      have hne01 : col (.inr (u, j0)) ≠ col (.inr (u, j1)) :=
        fun h ↦ absurd (congrArg Fin.val (hcol_inr_inj u h)) (by simp [j0, j1])
      by_cases h0v : col (.inr (u, j0)) = col (.inl v)
      · refine ⟨col (.inr (u, j1)), fun h ↦ hprop hadj1 h.symm,
          Or.inl ⟨⟨.inr (u, j1), hadj1, rfl⟩, fun w hw ↦ ?_⟩⟩
        rcases w with w | ⟨w, jw⟩
        · obtain rfl : v = w := corona_adj_inr_inl.mp hw
          exact fun hc ↦ hne01 (h0v.trans hc)
        · obtain ⟨_, hadjH⟩ := corona_adj_inr_inr.mp hw
          simp [H] at hadjH
      · refine ⟨col (.inr (u, j0)), fun h ↦ hprop hadj0 h.symm,
          Or.inl ⟨⟨.inr (u, j0), hadj0, rfl⟩, fun w hw ↦ ?_⟩⟩
        rcases w with w | ⟨w, jw⟩
        · obtain rfl : v = w := corona_adj_inr_inl.mp hw
          exact fun hc ↦ h0v hc.symm
        · obtain ⟨_, hadjH⟩ := corona_adj_inr_inr.mp hw
          simp [H] at hadjH
    · let j0 : Fin k := ⟨0, by omega⟩
      let j1 : Fin k := ⟨1, by omega⟩
      have hadj0 : (G.corona H).Adj (.inl v) (.inr (v, j0)) := corona_adj_inl_inr.mpr rfl
      have hadj1 : (G.corona H).Adj (.inl v) (.inr (v, j1)) := corona_adj_inl_inr.mpr rfl
      have hne01 : col (.inr (v, j0)) ≠ col (.inr (v, j1)) :=
        fun h ↦ absurd (congrArg Fin.val (hcol_inr_inj v h)) (by simp [j0, j1])
      by_cases h0u : col (.inr (v, j0)) = col (.inl u)
      · refine ⟨col (.inr (v, j1)), fun h ↦ hprop hadj1 (heq.symm.trans h.symm),
          Or.inr ⟨⟨.inr (v, j1), hadj1, rfl⟩, fun w hw ↦ ?_⟩⟩
        rcases w with w | ⟨w, jw⟩
        · obtain rfl : u = w := corona_adj_inr_inl.mp hw
          exact fun hc ↦ hne01 (h0u.trans hc)
        · obtain ⟨_, hadjH⟩ := corona_adj_inr_inr.mp hw
          simp [H] at hadjH
      · refine ⟨col (.inr (v, j0)), fun h ↦ hprop hadj0 (heq.symm.trans h.symm),
          Or.inr ⟨⟨.inr (v, j0), hadj0, rfl⟩, fun w hw ↦ ?_⟩⟩
        rcases w with w | ⟨w, jw⟩
        · obtain rfl : u = w := corona_adj_inr_inl.mp hw
          exact fun hc ↦ h0u hc.symm
        · obtain ⟨_, hadjH⟩ := corona_adj_inr_inr.mp hw
          simp [H] at hadjH
    · have huv : u ≠ v := fun huv ↦ by
        subst huv
        exact hxy (congrArg (fun t ↦ Sum.inr (u, t)) (hcol_inr_inj u heq))
      have hadj_u : (G.corona H).Adj (.inr (u, j)) (.inl u) := corona_adj_inr_inl.mpr rfl
      refine ⟨col (.inl u), fun h ↦ hprop hadj_u h.symm,
        Or.inl ⟨⟨.inl u, hadj_u, rfl⟩, fun w hw ↦ ?_⟩⟩
      rcases w with w | ⟨w, jw⟩
      · obtain rfl : v = w := corona_adj_inr_inl.mp hw
        exact fun h ↦ huv (e.injective (Fin.ext (by simpa [col] using congrArg Fin.val h.symm)))
      · obtain ⟨_, hadjH⟩ := corona_adj_inr_inr.mp hw
        simp [H] at hadjH
  exact locatingChromaticNumber_le ⟨col, hloc⟩

/-- **Exact locating-chromatic number of `G ⊙ K̄_k`** (`locating_corona.tex` L223–251): for any
finite connected graph `G` with `1 ≤ Nat.card V ≤ k + 1` and `2 ≤ k`,
`χ_L(G ⊙ K̄_k) = k + 1`. -/
theorem locatingChromaticNumber_corona_compl_top_eq_add_one {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {k : ℕ} (hk : 2 ≤ k) (hn : Nat.card V ≤ k + 1) :
    (G.corona (⊤ : SimpleGraph (Fin k))ᶜ).locatingChromaticNumber = k + 1 := by
  let H := (⊤ : SimpleGraph (Fin k))ᶜ
  refine le_antisymm (compl_top_corona_coloring_aux G hk hn) ?_
  obtain ⟨u⟩ := hG.nonempty
  have hconn : (G.corona H).Connected := hG.corona H
  have hleaves : {Sum.inr (u, j) | j : Fin k} ⊆ (G.corona H).leafNeighbors (.inl u) := by
    rintro _ ⟨j, rfl⟩
    refine ⟨corona_adj_inl_inr.mpr rfl, isLeaf_iff.mpr ⟨.inl u, corona_adj_inr_inl.mpr rfl, ?_⟩⟩
    rintro (w | ⟨w, w'⟩) hw
    · exact congrArg Sum.inl (corona_adj_inr_inl.mp hw).symm
    · obtain ⟨_, hadjH⟩ := corona_adj_inr_inr.mp hw
      simp [H] at hadjH
  have hk_le : k ≤ ((G.corona H).leafNeighbors (.inl u)).ncard := by
    calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
      _ = (Set.range fun j : Fin k ↦ (Sum.inr (u, j) : V ⊕ (V × Fin k))).ncard := by
          rw [Set.ncard_range_of_injective (fun a b h ↦
            (Prod.mk.inj (Sum.inr.inj h)).2), Nat.card_eq_fintype_card]
      _ ≤ ((G.corona H).leafNeighbors (.inl u)).ncard :=
          Set.ncard_le_ncard (by simpa [Set.range] using hleaves)
  exact add_one_le_locatingChromaticNumber_of_le_ncard_leafNeighbors hconn hk_le

private lemma compl_top_fin_two_component_iso :
    ∀ C : ((⊤ : SimpleGraph (Fin 2))ᶜ).ConnectedComponent,
      (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber = 2 := by
  classical
  intro C
  obtain ⟨x, hx⟩ := C.nonempty_supp
  have hsub : Subsingleton C := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
    have hr := ConnectedComponent.eq.mp (((C.mem_supp_iff a).mp ha).trans
      ((C.mem_supp_iff b).mp hb).symm)
    obtain ⟨p⟩ := hr
    cases p with
    | nil => rfl
    | @cons _ w _ hadj _ => simp at hadj⟩
  have hcard : Nat.card (C ⊕ Unit) = 2 := by
    have : Unique C := ⟨⟨⟨x, hx⟩⟩, fun y ↦ Subsingleton.elim y ⟨x, hx⟩⟩
    rw [Nat.card_sum, Nat.card_unique, Nat.card_unique]
  have hle : (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber ≤ 2 :=
    (locatingChromaticNumber_le_natCard _).trans_eq hcard
  have hnt : Nontrivial (C ⊕ Unit) := ⟨⟨.inl ⟨x, hx⟩, .inr (), Sum.inl_ne_inr⟩⟩
  have hge : 2 ≤ (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber :=
    two_le_locatingChromaticNumber_of_nontrivial _
  omega

/-- **Strict intermediate witness (Section 2, L215 & L223)**: `P_3 ⊙ K̄_2` satisfies
`sup_C χ_L(C + K_1) = 2 < 3 = χ_L(P_3 ⊙ K̄_2) < 5 = χ_L(P_3) + ∑ᶠ C, (χ_L(C + K_1) - 1)`. -/
theorem exists_corona_locatingChromaticNumber_strict_between :
    ∃ (V W : Type) (_ : Finite V) (_ : Finite W) (G : SimpleGraph V) (H : SimpleGraph W),
      G.Connected ∧ 2 ≤ Nat.card V ∧
        (⨆ C : H.ConnectedComponent,
            (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber) <
          (G.corona H).locatingChromaticNumber ∧
        (G.corona H).locatingChromaticNumber <
          G.locatingChromaticNumber +
            ∑ᶠ C : H.ConnectedComponent,
              ((C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber - 1) := by
  classical
  refine ⟨Fin 3, Fin 2, inferInstance, inferInstance, pathGraph 3,
    (⊤ : SimpleGraph (Fin 2))ᶜ, connected_pathGraph.mpr (by decide), by simp, ?_⟩
  let H : SimpleGraph (Fin 2) := (⊤ : SimpleGraph (Fin 2))ᶜ
  have hchi : ((pathGraph 3).corona H).locatingChromaticNumber = 3 :=
    locatingChromaticNumber_corona_compl_top_eq_add_one
      (connected_pathGraph.mpr (by decide)) le_rfl (by simp)
  have hsup : (⨆ C : H.ConnectedComponent,
      (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber) = 2 := by
    refine le_antisymm (ciSup_le fun C ↦ (compl_top_fin_two_component_iso C).le) ?_
    calc 2 = ((H.connectedComponentMk 0).toSimpleGraph.join
            (⊤ : SimpleGraph Unit)).locatingChromaticNumber :=
          (compl_top_fin_two_component_iso _).symm
      _ ≤ _ := le_ciSup (f := fun C : H.ConnectedComponent ↦
          (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber)
          (Set.Finite.bddAbove (Set.finite_range _)) (H.connectedComponentMk 0)
  have hbij : Function.Bijective H.connectedComponentMk := by
    refine ⟨fun a b hab ↦ ?_, Quot.mk_surjective⟩
    obtain ⟨p⟩ := ConnectedComponent.eq.mp hab
    cases p with
    | nil => rfl
    | @cons _ w _ hadj _ => simp [H] at hadj
  have hcardC : Nat.card H.ConnectedComponent = 2 := by
    rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_fin]
  have hsum : (∑ᶠ C : H.ConnectedComponent,
      ((C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber - 1)) = 2 := by
    have : Fintype H.ConnectedComponent := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype]
    have hconst : ∀ C : H.ConnectedComponent,
        (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber - 1 = 1 :=
      fun C ↦ by rw [compl_top_fin_two_component_iso C]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card]
    exact hcardC
  rw [hchi, hsup, hsum, locatingChromaticNumber_pathGraph (by decide)]
  decide

/-- **Intermediate-value theorem (`\label{teo2}`, L217–219)**: there exist a finite connected
graph `G` with `2 ≤ Nat.card V` and a finite graph `H` such that `χ_L(G ⊙ H)` satisfies the
bounds of `\label{teo1}` (strictly, as established by
`exists_corona_locatingChromaticNumber_strict_between`). -/
theorem exists_corona_locatingChromaticNumber_between :
    ∃ (V W : Type) (_ : Finite V) (_ : Finite W) (G : SimpleGraph V) (H : SimpleGraph W)
      (l : ℕ), G.Connected ∧ 2 ≤ Nat.card V ∧
        (G.corona H).locatingChromaticNumber = l ∧
        (⨆ C : H.ConnectedComponent,
            (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber) ≤ l ∧
        l ≤ G.locatingChromaticNumber +
          ∑ᶠ C : H.ConnectedComponent,
            ((C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber - 1) := by
  obtain ⟨V, W, _, _, G, H, hconn, hn, hlt1, hlt2⟩ :=
    exists_corona_locatingChromaticNumber_strict_between
  exact ⟨V, W, inferInstance, inferInstance, G, H, (G.corona H).locatingChromaticNumber,
    hconn, hn, rfl, hlt1.le, hlt2.le⟩

end IntermediateFamily

/-! ### 5. Section 2 Erratum 2 Counterexample -/

section ErratumTwo

/-- **Counterexample to proof step of Theorem `\label{teo2}` (`locating_corona.tex` L244)**:
on `P_3 ⊙ K̄_2` (`n = 3 = k + 1` with `k = 2`), the coloring of L229–235 assigns both
`x = .inl 0` (`u_1`) and `y = .inr (2, 0)` (`(u_3, v_1)`) color `0` (`1` in 1-indexed notation),
and **both** are adjacent to a vertex of color `2` (`k + 1` in 1-indexed notation): `x` is
adjacent to `.inr (0, 0)`, and `y` is adjacent to `.inl 2`. Thus
`d(x, C_{k+1}) = 1 = d(y, C_{k+1})`, refuting L244's claim that `d(x, C_{k+1}) ≠ d(y, C_{k+1})`. -/
theorem erratum2_teo2_l244_counterexample :
    let G := pathGraph 3
    let H : SimpleGraph (Fin 2) := (⊤ : SimpleGraph (Fin 2))ᶜ
    let c : Fin 3 ⊕ (Fin 3 × Fin 2) → Fin 3
      | .inl u => ⟨u.val, u.isLt⟩
      | .inr (u, j) => if u.val = j.val then 2 else ⟨j.val, j.isLt.trans (by decide)⟩
    c (.inl 0) = c (.inr (2, 0)) ∧
    (G.corona H).colorClassEDist c (.inl 0) 2 = 1 ∧
    (G.corona H).colorClassEDist c (.inr (2, 0)) 2 = 1 := by
  dsimp only
  have hadj1 : ((pathGraph 3).corona (⊤ : SimpleGraph (Fin 2))ᶜ).Adj (.inl 0) (.inr (0, 0)) :=
    corona_adj_inl_inr.mpr rfl
  have hadj2 : ((pathGraph 3).corona (⊤ : SimpleGraph (Fin 2))ᶜ).Adj (.inr (2, 0)) (.inl 2) :=
    corona_adj_inr_inl.mpr rfl
  refine ⟨rfl, ?_, ?_⟩
  · exact colorClassEDist_eq_one_of_adj hadj1 (by decide) (by decide)
  · exact colorClassEDist_eq_one_of_adj hadj2 (by decide) (by decide)

end ErratumTwo

end Papers.arxiv_2408_06746
