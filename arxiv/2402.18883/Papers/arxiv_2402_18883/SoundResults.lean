module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yang Hung, Chih-Ya Shen, "Efficient
   Processing of Subsequent Densest Subgraph Query", arXiv:2402.18883,
   https://arxiv.org/abs/2402.18883. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18883.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sound Lemmas of `arXiv:2402.18883`

This module proves the mathematically valid lemmas from Section 6 of Chia-Yang Hung and Chih-Ya
Shen, *Efficient Processing of Subsequent Densest Subgraph Query* (`arXiv:2402.18883`,
`main.tex`), together with sound auxiliary sub-claims used in Algorithm 1 and Section 6, plus
non-degenerate joint-hypothesis non-vacuity witnesses.

## Main results

- `easiest_case` (`\label{easiest_case}`, `main.tex:307-321`): if `α(𝔽) ≤ α(OPT₁)` and
  `α(𝔽) ≤ α(OPT₂)` for disjoint graphs `G₁, G₂`, then `F₁ ∪ F₂` is a `1/3`-approximation for
  EDCMSP on `G₁ ∪ G₂` with size constraint `p₁ + p₂`.
- `weighted_sum` (`\label{weighted_sum}`, `main.tex:323-335`): for disjoint vertex sets `A, B`,
  `α(A) < α(B)` implies `α(A) < α(A ∪ B)`.
- `dcsel_reuse_isThirdApprox` (`main.tex:252-254`): when `p₁ ≤ p₂` and `p₂ < |F₁|`, reusing `F₁`
  preserves the `1/3`-approximation ratio.
- `incidentWeight_le_avgSimilarity_of_isOptimal` (`main.tex:347`): for an optimal DCMSP solution
  `Fopt`, any outside vertex `u` whose insertion preserves feasibility has `I_{Fopt}(u) ≤ α(Fopt)`.
- `easiest_case_nonvacuity`, `weighted_sum_nonvacuity`: unconditional non-degenerate
  joint-hypothesis inhabitation witnesses.
-/

public section

open Finset

namespace Papers.arxiv_2402_18883

section MainSoundLemmas

variable {V : Type*}

/-- **Lemma 1 (`\label{easiest_case}`, `main.tex:307-321`) — ratio inequality**:
if `F₁, F₂` are disjoint nonempty vertex sets with `α(F₁) ≥ α(OPT₁) / 3`, `α(F₂) ≥ α(OPT₂) / 3`,
`α(Fopt) ≤ α(OPT₁)`, and `α(Fopt) ≤ α(OPT₂)`, then `α(F₁ ∪ F₂) ≥ α(Fopt) / 3`. -/
theorem easiest_case_ratio [DecidableEq V] (G : SimilarityGraph V)
    {F₁ F₂ OPT₁ OPT₂ Fopt : Finset V}
    (hdisj : Disjoint F₁ F₂) (hF₁ne : F₁.Nonempty) (hF₂ne : F₂.Nonempty)
    (happrox₁ : avgSimilarity G OPT₁ / 3 ≤ avgSimilarity G F₁)
    (happrox₂ : avgSimilarity G OPT₂ / 3 ≤ avgSimilarity G F₂)
    (hle₁ : avgSimilarity G Fopt ≤ avgSimilarity G OPT₁)
    (hle₂ : avgSimilarity G Fopt ≤ avgSimilarity G OPT₂) :
    avgSimilarity G Fopt / 3 ≤ avgSimilarity G (F₁ ∪ F₂) := by
  have hc₁ : (0 : ℝ) < (F₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hF₁ne)
  have hc₂ : (0 : ℝ) < (F₂.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hF₂ne)
  have hc_sum : (0 : ℝ) < (F₁.card : ℝ) + (F₂.card : ℝ) := by linarith
  have hcard : ((F₁ ∪ F₂).card : ℝ) = (F₁.card : ℝ) + (F₂.card : ℝ) := by
    rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  have hW₁ : avgSimilarity G Fopt / 3 * (F₁.card : ℝ) ≤ totalWeight G F₁ := by
    rw [← avgSimilarity_mul_card G hF₁ne]
    nlinarith
  have hW₂ : avgSimilarity G Fopt / 3 * (F₂.card : ℝ) ≤ totalWeight G F₂ := by
    rw [← avgSimilarity_mul_card G hF₂ne]
    nlinarith
  have hcut : 0 ≤ cutWeight G F₁ F₂ := cutWeight_nonneg G F₁ F₂
  rw [avgSimilarity_eq_div G (F₁ ∪ F₂), hcard, totalWeight_union_of_disjoint G hdisj,
    le_div_iff₀ hc_sum]
  nlinarith

/-- **Lemma 1 (`\label{easiest_case}`, `main.tex:307-321`)**:
Given disjoint vertex domains `G₁, G₂`, `1/3`-approximation solutions `F₁, F₂` on `(G₁, s, p₁)`
and `(G₂, s, p₂)`, optimal solutions `OPT₁, OPT₂` on `G₁, G₂`, and an optimal solution `Fopt` of
EDCMSP on `(G₁ ∪ G₂, s, p₁ + p₂)` satisfying `α(Fopt) ≤ α(OPT₁)` and `α(Fopt) ≤ α(OPT₂)`,
the union `F₁ ∪ F₂` is a `1/3`-approximation solution of EDCMSP on `(G₁ ∪ G₂, s, p₁ + p₂)`. -/
theorem easiest_case [DecidableEq V] (G : SimilarityGraph V)
    {G₁ G₂ F₁ F₂ OPT₁ OPT₂ Fopt : Finset V} {s : ℝ} {p₁ p₂ : ℕ}
    (hGdisj : Disjoint G₁ G₂)
    (hF₁ : IsThirdApproxDCMSP G G₁ s p₁ F₁)
    (hF₂ : IsThirdApproxDCMSP G G₂ s p₂ F₂)
    (hOPT₁ : IsOptimalDCMSP G G₁ s p₁ OPT₁)
    (hOPT₂ : IsOptimalDCMSP G G₂ s p₂ OPT₂)
    (hFopt : IsOptimalDCMSP G (G₁ ∪ G₂) s (p₁ + p₂) Fopt)
    (hle₁ : avgSimilarity G Fopt ≤ avgSimilarity G OPT₁)
    (hle₂ : avgSimilarity G Fopt ≤ avgSimilarity G OPT₂) :
    IsThirdApproxDCMSP G (G₁ ∪ G₂) s (p₁ + p₂) (F₁ ∪ F₂) := by
  rw [isThirdApproxDCMSP_iff] at hF₁ hF₂
  rw [isOptimalDCMSP_iff] at hOPT₁ hOPT₂
  have hFdisj : Disjoint F₁ F₂ := Disjoint.mono hF₁.1 hF₂.1 hGdisj
  rw [isThirdApproxDCMSP_iff_of_isOptimal hFopt]
  refine ⟨Finset.union_subset_union hF₁.1 hF₂.1,
    hF₁.2.1.union_of_disjoint hF₂.2.1 hFdisj, ?_⟩
  exact easiest_case_ratio G hFdisj hF₁.2.1.nonempty hF₂.2.1.nonempty
    (hF₁.2.2 OPT₁ hOPT₁.1 hOPT₁.2.1) (hF₂.2.2 OPT₂ hOPT₂.1 hOPT₂.2.1) hle₁ hle₂

/-- **Lemma 2 (`\label{weighted_sum}`, `main.tex:323-335`)**:
For any two disjoint vertex subsets `A` and `B` of `G`, if `α(A) < α(B)`, then
`α(A) < α(A ∪ B)`. -/
theorem weighted_sum [DecidableEq V] (G : SimilarityGraph V) {A B : Finset V}
    (hdisj : Disjoint A B) (hlt : avgSimilarity G A < avgSimilarity G B) :
    avgSimilarity G A < avgSimilarity G (A ∪ B) := by
  have hBne : B.Nonempty :=
    nonempty_of_avgSimilarity_pos G (lt_of_le_of_lt (avgSimilarity_nonneg G A) hlt)
  by_cases hAne : A.Nonempty
  · have hcA : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hAne)
    have hcB : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hBne)
    have hc_sum : (0 : ℝ) < (A.card : ℝ) + (B.card : ℝ) := by linarith
    have hcard : ((A ∪ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
      rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    have hWA : totalWeight G A = avgSimilarity G A * (A.card : ℝ) :=
      (avgSimilarity_mul_card G hAne).symm
    have hWB : totalWeight G B = avgSimilarity G B * (B.card : ℝ) :=
      (avgSimilarity_mul_card G hBne).symm
    have hcut : 0 ≤ cutWeight G A B := cutWeight_nonneg G A B
    rw [avgSimilarity_eq_div G (A ∪ B), hcard, totalWeight_union_of_disjoint G hdisj,
      lt_div_iff₀ hc_sum]
    nlinarith
  · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
    subst hAe
    simpa using hlt

/-- **Sound early-return branch of DCSEL (`main.tex:252-254`)**:
when the size constraint increases from `p₁` to `p₂` (`p₁ ≤ p₂`) and the existing
`1/3`-approximation `F₁` already satisfies `p₂ < |F₁|`, returning `F₁` unchanged yields a
`1/3`-approximation for `(G, D, s, p₂)`. -/
theorem dcsel_reuse_isThirdApprox (G : SimilarityGraph V) {D F₁ : Finset V} {s : ℝ} {p₁ p₂ : ℕ}
    (hp : p₁ ≤ p₂) (hcard : p₂ < F₁.card) (hF₁ : IsThirdApproxDCMSP G D s p₁ F₁) :
    IsThirdApproxDCMSP G D s p₂ F₁ := by
  rw [isThirdApproxDCMSP_iff] at hF₁ ⊢
  refine ⟨hF₁.1, ?_, fun H hHD hH ↦ hF₁.2.2 H hHD (hH.mono_size hp)⟩
  rw [isDCMSPFeasible_iff]
  exact ⟨hcard, (isDCMSPFeasible_iff.mp hF₁.2.1).2⟩

/-- **Optimality boundary condition from the proof of Theorem 1 (`main.tex:347`)**:
if `Fopt` is optimal for DCMSP on `(G, D, s, p)`, then every vertex `u ∈ D \ Fopt` whose addition
preserves feasibility satisfies `I_{Fopt}(u) ≤ α(Fopt)`. -/
theorem incidentWeight_le_avgSimilarity_of_isOptimal [DecidableEq V] (G : SimilarityGraph V)
    {D Fopt : Finset V} {s : ℝ} {p : ℕ} (hopt : IsOptimalDCMSP G D s p Fopt)
    {u : V} (huD : u ∈ D) (hu : u ∉ Fopt) (hfeas : IsDCMSPFeasible G s p (insert u Fopt)) :
    incidentWeight G Fopt u ≤ avgSimilarity G Fopt := by
  rw [isOptimalDCMSP_iff] at hopt
  by_contra hlt
  push Not at hlt
  have hinc : avgSimilarity G Fopt < avgSimilarity G (insert u Fopt) :=
    (avgSimilarity_lt_insert_iff G hopt.2.1.nonempty hu).mpr hlt
  have hle : avgSimilarity G (insert u Fopt) ≤ avgSimilarity G Fopt :=
    hopt.2.2 (insert u Fopt) (Finset.insert_subset huD hopt.1) hfeas
  linarith

end MainSoundLemmas

section NonVacuityWitnesses

/-- Concrete 10-vertex graph `K₅ ⊔ K₅` (two disjoint unit-weight 5-cliques) witnessing joint
non-vacuity of Lemma 1 (`easiest_case`). -/
def easiestCaseWitnessGraph : SimilarityGraph (Fin 5 ⊕ Fin 5) where
  topology := ⊤
  weight u v :=
    match u, v with
    | .inl a, .inl b => if a ≠ b then 1 else 0
    | .inr a, .inr b => if a ≠ b then 1 else 0
    | _, _ => 0
  weight_nonneg u v := by
    cases u <;> cases v <;> dsimp only <;> (try split_ifs) <;> norm_num
  weight_le_one u v := by
    cases u <;> cases v <;> dsimp only <;> (try split_ifs) <;> norm_num
  weight_symm u v := by
    cases u with
    | inl a =>
      cases v with
      | inl b => dsimp only; by_cases h : a = b <;> simp [h, ne_comm]
      | inr b => rfl
    | inr a =>
      cases v with
      | inl b => rfl
      | inr b => dsimp only; by_cases h : a = b <;> simp [h, ne_comm]
  weight_self v := by
    cases v <;> simp

private theorem easiestCaseWitnessGraph_avg_le_two (F : Finset (Fin 5 ⊕ Fin 5)) :
    avgSimilarity easiestCaseWitnessGraph F ≤ 2 := by
  have hdeg : ∀ u ∈ F, incidentWeight easiestCaseWitnessGraph F u ≤ 4 := by
    intro u _
    have hle : incidentWeight easiestCaseWitnessGraph F u ≤
        incidentWeight easiestCaseWitnessGraph Finset.univ u :=
      incidentWeight_mono easiestCaseWitnessGraph (Finset.subset_univ F) u
    refine hle.trans ?_
    rw [incidentWeight_eq_sum, Fintype.sum_sum_type]
    cases u with
    | inl a =>
      have hright : (∑ b : Fin 5, easiestCaseWitnessGraph.weight (.inl a) (.inr b)) = 0 := by
        simp [easiestCaseWitnessGraph]
      rw [hright, add_zero]
      have hleft : (∑ b : Fin 5, easiestCaseWitnessGraph.weight (.inl a) (.inl b)) = 4 := by
        simp only [easiestCaseWitnessGraph]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        have hcongr : (∑ b ∈ Finset.univ.erase a, if a ≠ b then (1 : ℝ) else 0) =
            ∑ _b ∈ Finset.univ.erase a, (1 : ℝ) :=
          Finset.sum_congr rfl fun b hb ↦ by simp [(Finset.ne_of_mem_erase hb).symm]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_fin]
        norm_num
      linarith
    | inr a =>
      have hleft : (∑ b : Fin 5, easiestCaseWitnessGraph.weight (.inr a) (.inl b)) = 0 := by
        simp [easiestCaseWitnessGraph]
      rw [hleft, zero_add]
      have hright : (∑ b : Fin 5, easiestCaseWitnessGraph.weight (.inr a) (.inr b)) = 4 := by
        simp only [easiestCaseWitnessGraph]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        have hcongr : (∑ b ∈ Finset.univ.erase a, if a ≠ b then (1 : ℝ) else 0) =
            ∑ _b ∈ Finset.univ.erase a, (1 : ℝ) :=
          Finset.sum_congr rfl fun b hb ↦ by simp [(Finset.ne_of_mem_erase hb).symm]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_fin]
        norm_num
      linarith
  have h := avgSimilarity_le_of_forall_incidentWeight_le easiestCaseWitnessGraph
    (M := 4) (by norm_num) hdeg
  linarith

/-- Joint non-vacuity witness for Lemma 1 (`easiest_case`): on the 10-vertex graph
`K₅ ⊔ K₅` with `s = 1/2`, `p₁ = p₂ = 2`, non-optimal `1/3`-approximations `F₁ ⊂ G₁`, `F₂ ⊂ G₂`
of size `3` (`α = 1 ≥ 2/3`), `OPT₁ = G₁`, `OPT₂ = G₂`, and `Fopt = G₁ ∪ G₂`, all hypotheses of
`easiest_case` hold simultaneously. -/
theorem easiest_case_nonvacuity :
    ∃ (G₁ G₂ F₁ F₂ OPT₁ OPT₂ Fopt : Finset (Fin 5 ⊕ Fin 5)),
      Disjoint G₁ G₂ ∧
      F₁ ≠ OPT₁ ∧ F₂ ≠ OPT₂ ∧
      IsThirdApproxDCMSP easiestCaseWitnessGraph G₁ (1 / 2) 2 F₁ ∧
      IsThirdApproxDCMSP easiestCaseWitnessGraph G₂ (1 / 2) 2 F₂ ∧
      IsOptimalDCMSP easiestCaseWitnessGraph G₁ (1 / 2) 2 OPT₁ ∧
      IsOptimalDCMSP easiestCaseWitnessGraph G₂ (1 / 2) 2 OPT₂ ∧
      IsOptimalDCMSP easiestCaseWitnessGraph (G₁ ∪ G₂) (1 / 2) 4 Fopt ∧
      avgSimilarity easiestCaseWitnessGraph Fopt ≤ avgSimilarity easiestCaseWitnessGraph OPT₁ ∧
      avgSimilarity easiestCaseWitnessGraph Fopt ≤ avgSimilarity easiestCaseWitnessGraph OPT₂ := by
  let G₁ : Finset (Fin 5 ⊕ Fin 5) := Finset.univ.map Function.Embedding.inl
  let G₂ : Finset (Fin 5 ⊕ Fin 5) := Finset.univ.map Function.Embedding.inr
  let S₃ : Finset (Fin 5) := {0, 1, 2}
  let F₁ : Finset (Fin 5 ⊕ Fin 5) := S₃.map Function.Embedding.inl
  let F₂ : Finset (Fin 5 ⊕ Fin 5) := S₃.map Function.Embedding.inr
  have hdisj : Disjoint G₁ G₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [G₁, G₂, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hx₁ hx₂
    obtain ⟨a, rfl⟩ := hx₁
    obtain ⟨b, hb⟩ := hx₂
    cases hb
  have hS₃card : S₃.card = 3 := by decide
  have hF₁card : F₁.card = 3 := by simp [F₁, hS₃card]
  have hF₂card : F₂.card = 3 := by simp [F₂, hS₃card]
  have hG₁card : G₁.card = 5 := by simp [G₁]
  have hG₂card : G₂.card = 5 := by simp [G₂]
  have hF₁neG₁ : F₁ ≠ G₁ := fun h ↦ by
    have := congrArg Finset.card h
    omega
  have hF₂neG₂ : F₂ ≠ G₂ := fun h ↦ by
    have := congrArg Finset.card h
    omega
  have hunif_inl : ∀ {S : Finset (Fin 5)} {u v : Fin 5 ⊕ Fin 5},
      u ∈ S.map Function.Embedding.inl → v ∈ S.map Function.Embedding.inl → u ≠ v →
      easiestCaseWitnessGraph.weight u v = 1 := by
    intro S u v hu hv hne
    simp only [Finset.mem_map, Function.Embedding.inl_apply] at hu hv
    obtain ⟨a, _, rfl⟩ := hu
    obtain ⟨b, _, rfl⟩ := hv
    have hab : a ≠ b := fun h ↦ hne (congrArg Sum.inl h)
    simp [easiestCaseWitnessGraph, hab]
  have hunif_inr : ∀ {S : Finset (Fin 5)} {u v : Fin 5 ⊕ Fin 5},
      u ∈ S.map Function.Embedding.inr → v ∈ S.map Function.Embedding.inr → u ≠ v →
      easiestCaseWitnessGraph.weight u v = 1 := by
    intro S u v hu hv hne
    simp only [Finset.mem_map, Function.Embedding.inr_apply] at hu hv
    obtain ⟨a, _, rfl⟩ := hu
    obtain ⟨b, _, rfl⟩ := hv
    have hab : a ≠ b := fun h ↦ hne (congrArg Sum.inr h)
    simp [easiestCaseWitnessGraph, hab]
  have hF₁feas : IsDCMSPFeasible easiestCaseWitnessGraph (1 / 2) 2 F₁ := by
    rw [isDCMSPFeasible_iff]
    refine ⟨by omega, fun v hv ↦ ?_⟩
    simp only [F₁, Finset.mem_map, Function.Embedding.inl_apply] at hv
    obtain ⟨a, _, rfl⟩ := hv
    have hex : ∃ b ∈ S₃, b ≠ a := by
      by_cases h0 : a = 0
      · exact ⟨1, by decide, by omega⟩
      · exact ⟨0, by decide, fun h ↦ h0 h.symm⟩
    obtain ⟨b, hb, hba⟩ := hex
    refine ⟨.inl b, Finset.mem_map.mpr ⟨b, hb, rfl⟩, by simp [hba], ?_⟩
    simp only [easiestCaseWitnessGraph, ne_eq, hba, not_false_eq_true, ↓reduceIte]
    norm_num
  have hF₂feas : IsDCMSPFeasible easiestCaseWitnessGraph (1 / 2) 2 F₂ := by
    rw [isDCMSPFeasible_iff]
    refine ⟨by omega, fun v hv ↦ ?_⟩
    simp only [F₂, Finset.mem_map, Function.Embedding.inr_apply] at hv
    obtain ⟨a, _, rfl⟩ := hv
    have hex : ∃ b ∈ S₃, b ≠ a := by
      by_cases h0 : a = 0
      · exact ⟨1, by decide, by omega⟩
      · exact ⟨0, by decide, fun h ↦ h0 h.symm⟩
    obtain ⟨b, hb, hba⟩ := hex
    refine ⟨.inr b, Finset.mem_map.mpr ⟨b, hb, rfl⟩, by simp [hba], ?_⟩
    simp only [easiestCaseWitnessGraph, ne_eq, hba, not_false_eq_true, ↓reduceIte]
    norm_num
  have hG₁feas : IsDCMSPFeasible easiestCaseWitnessGraph (1 / 2) 2 G₁ := by
    rw [isDCMSPFeasible_iff]
    refine ⟨by omega, fun v hv ↦ ?_⟩
    simp only [G₁, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inl_apply] at hv
    obtain ⟨a, rfl⟩ := hv
    have hex : ∃ b : Fin 5, b ≠ a := by
      by_cases h0 : a = 0
      · exact ⟨1, by omega⟩
      · exact ⟨0, fun h ↦ h0 h.symm⟩
    obtain ⟨b, hba⟩ := hex
    refine ⟨.inl b, Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩, by simp [hba], ?_⟩
    simp only [easiestCaseWitnessGraph, ne_eq, hba, not_false_eq_true, ↓reduceIte]
    norm_num
  have hG₂feas : IsDCMSPFeasible easiestCaseWitnessGraph (1 / 2) 2 G₂ := by
    rw [isDCMSPFeasible_iff]
    refine ⟨by omega, fun v hv ↦ ?_⟩
    simp only [G₂, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inr_apply] at hv
    obtain ⟨a, rfl⟩ := hv
    have hex : ∃ b : Fin 5, b ≠ a := by
      by_cases h0 : a = 0
      · exact ⟨1, by omega⟩
      · exact ⟨0, fun h ↦ h0 h.symm⟩
    obtain ⟨b, hba⟩ := hex
    refine ⟨.inr b, Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩, by simp [hba], ?_⟩
    simp only [easiestCaseWitnessGraph, ne_eq, hba, not_false_eq_true, ↓reduceIte]
    norm_num
  have hWG₁ : totalWeight easiestCaseWitnessGraph G₁ = 10 := by
    rw [totalWeight_eq_of_uniform easiestCaseWitnessGraph (c := 1)
      (fun u hu v hv hne ↦ hunif_inl hu hv hne), hG₁card]
    norm_num
  have hWG₂ : totalWeight easiestCaseWitnessGraph G₂ = 10 := by
    rw [totalWeight_eq_of_uniform easiestCaseWitnessGraph (c := 1)
      (fun u hu v hv hne ↦ hunif_inr hu hv hne), hG₂card]
    norm_num
  have hαG₁ : avgSimilarity easiestCaseWitnessGraph G₁ = 2 := by
    rw [avgSimilarity_eq_div, hWG₁, hG₁card]
    norm_num
  have hαG₂ : avgSimilarity easiestCaseWitnessGraph G₂ = 2 := by
    rw [avgSimilarity_eq_div, hWG₂, hG₂card]
    norm_num
  have hαF₁ : avgSimilarity easiestCaseWitnessGraph F₁ = 1 := by
    rw [avgSimilarity_eq_of_uniform easiestCaseWitnessGraph hF₁feas.nonempty (c := 1)
      (fun u hu v hv hne ↦ hunif_inl hu hv hne), hF₁card]
    norm_num
  have hαF₂ : avgSimilarity easiestCaseWitnessGraph F₂ = 1 := by
    rw [avgSimilarity_eq_of_uniform easiestCaseWitnessGraph hF₂feas.nonempty (c := 1)
      (fun u hu v hv hne ↦ hunif_inr hu hv hne), hF₂card]
    norm_num
  have hcut : cutWeight easiestCaseWitnessGraph G₁ G₂ = 0 := by
    refine cutWeight_eq_zero_of_forall_zero easiestCaseWitnessGraph fun u hu v hv ↦ ?_
    simp only [G₁, G₂, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hu hv
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    rfl
  have hαUnion : avgSimilarity easiestCaseWitnessGraph (G₁ ∪ G₂) = 2 := by
    rw [avgSimilarity_eq_div, totalWeight_union_of_disjoint easiestCaseWitnessGraph hdisj,
      Finset.card_union_of_disjoint hdisj, hWG₁, hWG₂, hcut, hG₁card, hG₂card]
    norm_num
  refine ⟨G₁, G₂, F₁, F₂, G₁, G₂, G₁ ∪ G₂, hdisj, hF₁neG₁, hF₂neG₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isThirdApproxDCMSP_iff]
    refine ⟨Finset.map_subset_map.mpr (Finset.subset_univ S₃), hF₁feas, fun H _ _ ↦ ?_⟩
    linarith [easiestCaseWitnessGraph_avg_le_two H]
  · rw [isThirdApproxDCMSP_iff]
    refine ⟨Finset.map_subset_map.mpr (Finset.subset_univ S₃), hF₂feas, fun H _ _ ↦ ?_⟩
    linarith [easiestCaseWitnessGraph_avg_le_two H]
  · rw [isOptimalDCMSP_iff]
    exact ⟨Finset.Subset.rfl, hG₁feas, fun H _ _ ↦ by
      linarith [easiestCaseWitnessGraph_avg_le_two H]⟩
  · rw [isOptimalDCMSP_iff]
    exact ⟨Finset.Subset.rfl, hG₂feas, fun H _ _ ↦ by
      linarith [easiestCaseWitnessGraph_avg_le_two H]⟩
  · rw [isOptimalDCMSP_iff]
    refine ⟨Finset.Subset.rfl, hG₁feas.union_of_disjoint hG₂feas hdisj, fun H _ _ ↦ ?_⟩
    linarith [easiestCaseWitnessGraph_avg_le_two H]
  · linarith
  · linarith

/-- Concrete 6-vertex graph witnessing joint non-vacuity of Lemma 2 (`weighted_sum`): two disjoint
triangles with edge weights `1/2` (`α = 1/2`) and `1` (`α = 1`). -/
noncomputable def weightedSumWitnessGraph : SimilarityGraph (Fin 3 ⊕ Fin 3) where
  topology := ⊤
  weight u v :=
    match u, v with
    | .inl a, .inl b => if a ≠ b then 1 / 2 else 0
    | .inr a, .inr b => if a ≠ b then 1 else 0
    | _, _ => 0
  weight_nonneg u v := by
    cases u <;> cases v <;> dsimp only <;> (try split_ifs) <;> norm_num
  weight_le_one u v := by
    cases u <;> cases v <;> dsimp only <;> (try split_ifs) <;> norm_num
  weight_symm u v := by
    cases u with
    | inl a =>
      cases v with
      | inl b => dsimp only; by_cases h : a = b <;> simp [h, ne_comm]
      | inr b => rfl
    | inr a =>
      cases v with
      | inl b => rfl
      | inr b => dsimp only; by_cases h : a = b <;> simp [h, ne_comm]
  weight_self v := by
    cases v <;> simp

/-- Non-degenerate joint-hypothesis witness for Lemma 2 (`weighted_sum`): disjoint 3-vertex
subgraphs `A, B` with `α(A) = 1/2 < 1 = α(B)` and `α(A) < α(A ∪ B)`. -/
theorem weighted_sum_nonvacuity :
    ∃ (A B : Finset (Fin 3 ⊕ Fin 3)),
      Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
      avgSimilarity weightedSumWitnessGraph A < avgSimilarity weightedSumWitnessGraph B ∧
      avgSimilarity weightedSumWitnessGraph A < avgSimilarity weightedSumWitnessGraph (A ∪ B) := by
  let A : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.map Function.Embedding.inl
  let B : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.map Function.Embedding.inr
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [A, B, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hx₁ hx₂
    obtain ⟨a, rfl⟩ := hx₁
    obtain ⟨b, hb⟩ := hx₂
    cases hb
  have hAne : A.Nonempty := ⟨.inl 0, Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
  have hBne : B.Nonempty := ⟨.inr 0, Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
  have hαA : avgSimilarity weightedSumWitnessGraph A = 1 / 2 := by
    have hunif : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → weightedSumWitnessGraph.weight u v = 1 / 2 := by
      intro u hu v hv hne
      simp only [A, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.inl_apply] at hu hv
      obtain ⟨a, rfl⟩ := hu
      obtain ⟨b, rfl⟩ := hv
      have hab : a ≠ b := fun h ↦ hne (congrArg Sum.inl h)
      simp [weightedSumWitnessGraph, hab]
    rw [avgSimilarity_eq_of_uniform weightedSumWitnessGraph hAne hunif]
    have hcard : A.card = 3 := by simp [A]
    rw [hcard]
    norm_num
  have hαB : avgSimilarity weightedSumWitnessGraph B = 1 := by
    have hunif : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → weightedSumWitnessGraph.weight u v = 1 := by
      intro u hu v hv hne
      simp only [B, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.inr_apply] at hu hv
      obtain ⟨a, rfl⟩ := hu
      obtain ⟨b, rfl⟩ := hv
      have hab : a ≠ b := fun h ↦ hne (congrArg Sum.inr h)
      simp [weightedSumWitnessGraph, hab]
    rw [avgSimilarity_eq_of_uniform weightedSumWitnessGraph hBne hunif]
    have hcard : B.card = 3 := by simp [B]
    rw [hcard]
    norm_num
  have hlt : avgSimilarity weightedSumWitnessGraph A < avgSimilarity weightedSumWitnessGraph B := by
    linarith
  exact ⟨A, B, hdisj, hAne, hBne, hlt, weighted_sum weightedSumWitnessGraph hdisj hlt⟩

end NonVacuityWitnesses

end Papers.arxiv_2402_18883
