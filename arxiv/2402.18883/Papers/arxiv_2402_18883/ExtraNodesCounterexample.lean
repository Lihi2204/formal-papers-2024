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
# Counterexample and Disproof of Theorem 3 (Extra Nodes `G ∪ G'`) in `arXiv:2402.18883`

This module constructs an explicit 96-vertex heterogeneous similarity graph `extraNodesGraph`
(`(Fin 80 ⊕ Unit) ⊕ Fin 15`, complete topology `E = ⊤`, all similarity edge weights in `(0, 1]`)
formally disproving Theorem 3 (`main.tex:375-380`) of Chia-Yang Hung and Chih-Ya Shen,
*Efficient Processing of Subsequent Densest Subgraph Query* (`arXiv:2402.18883`, `main.tex`),
together with a standing-hypothesis non-vacuity witness.

## Construction

- Original graph `G = K ∪ {z}` (81 vertices): `K` is an `80`-clique of weight `1/100`
  (`α(K) = 79/200`), and `z` connects to `0 ∈ K` with weight `1/200` (`> s = 1/1000`).
- Added graph `G' = K₁₅` (15 vertices): `15`-clique of weight `1` (`α(G') = 7`).
- On `G` with `(s = 1/1000, p = 3)`, `F₁ = K` (`|F₁| = 80`) is both the exact optimal solution and
  the unique Modified SGSEL output (regardless of tie-breaking or `includeInit`).
- On `G ∪ G'`, **every** superset `F_out ⊇ F₁` has `|F_out| ≥ 80` and `W(F_out) ≤ 27321/200`, so
  `α(F_out) ≤ 27321/16000 < 7/3 = α(G') / 3 ≤ α(OPT(G ∪ G')) / 3`.

## Main results

- `not_theorem_extra_nodes`: refutation of Theorem 3 (`main.tex:375-380`).
- `standing_hypotheses_nonvacuity`: unconditional non-degenerate inhabitation witness for all
  standing hypotheses of the paper.
-/

public section

open Finset

namespace Papers.arxiv_2402_18883

section ExtraNodes

/-- Vertex type `(Fin 80 ⊕ Unit) ⊕ Fin 15` (96 vertices) for the Theorem 3 counterexample. -/
abbrev ExtraV : Type := (Fin 80 ⊕ Unit) ⊕ Fin 15

/-- Clique `K` (80 vertices) inside the original graph `G`. -/
def extraBlockK : Finset ExtraV :=
  Finset.univ.map (Function.Embedding.inl.trans Function.Embedding.inl)

/-- Pendant vertex `{z}` inside the original graph `G`. -/
def extraBlockZ : Finset ExtraV :=
  {.inl (.inr ())}

/-- Vertex domain of the original graph `G = K ∪ {z}` (81 vertices). -/
def extraDomainG : Finset ExtraV :=
  extraBlockK ∪ extraBlockZ

/-- Vertex domain of the added graph `G'` (`K₁₅`, 15 vertices). -/
def extraDomainG' : Finset ExtraV :=
  Finset.univ.map Function.Embedding.inr

/-- Explicit 96-vertex heterogeneous similarity graph representing `G ∪ G'` (`E = ⊤`, all weights
in `(0, 1]`) refuting Theorem 3 (`main.tex:375-380`). -/
noncomputable def extraNodesGraph : SimilarityGraph ExtraV where
  topology := ⊤
  weight u v :=
    match u, v with
    | .inl (.inl k₁), .inl (.inl k₂) => if k₁ ≠ k₂ then 1 / 100 else 0
    | .inl (.inl k), .inl (.inr ()) => if k = 0 then 1 / 200 else 0
    | .inl (.inr ()), .inl (.inl k) => if k = 0 then 1 / 200 else 0
    | .inr c₁, .inr c₂ => if c₁ ≠ c₂ then 1 else 0
    | _, _ => 0
  weight_nonneg u v := by
    rcases u with (k | ⟨⟩) | c <;> rcases v with (k' | ⟨⟩) | c' <;>
      dsimp only <;> (try split_ifs) <;> norm_num
  weight_le_one u v := by
    rcases u with (k | ⟨⟩) | c <;> rcases v with (k' | ⟨⟩) | c' <;>
      dsimp only <;> (try split_ifs) <;> norm_num
  weight_symm u v := by
    cases u with
    | inl u' =>
      cases u' with
      | inl k =>
        cases v with
        | inl v' =>
          cases v' with
          | inl k' => dsimp only; by_cases hne : k = k' <;> simp [hne, ne_comm]
          | inr w' => cases w'; rfl
        | inr c' => rfl
      | inr w =>
        cases w
        cases v with
        | inl v' => cases v' with | inl k' => rfl | inr w' => cases w'; rfl
        | inr c' => rfl
    | inr c =>
      cases v with
      | inl v' => cases v' with | inl k' => rfl | inr w' => cases w'; rfl
      | inr c' => dsimp only; by_cases hne : c = c' <;> simp [hne, ne_comm]
  weight_self v := by
    rcases v with (k | ⟨⟩) | c <;> simp

private theorem mem_extraBlockK {x : ExtraV} :
    x ∈ extraBlockK ↔ ∃ k : Fin 80, x = .inl (.inl k) := by
  simp only [extraBlockK, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.trans_apply, Function.Embedding.inl_apply, eq_comm]

private theorem mem_extraBlockZ {x : ExtraV} :
    x ∈ extraBlockZ ↔ x = .inl (.inr ()) := by
  simp [extraBlockZ]

private theorem mem_extraDomainG' {x : ExtraV} :
    x ∈ extraDomainG' ↔ ∃ c : Fin 15, x = .inr c := by
  simp only [extraDomainG', Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.inr_apply, eq_comm]

private theorem card_extraBlockK : extraBlockK.card = 80 := by
  rw [extraBlockK, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem card_extraDomainG' : extraDomainG'.card = 15 := by
  rw [extraDomainG', Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem disjoint_extraK_Z : Disjoint extraBlockK extraBlockZ := by
  rw [Finset.disjoint_left]
  intro x hxK hxZ
  obtain ⟨_, rfl⟩ := mem_extraBlockK.mp hxK
  rw [mem_extraBlockZ] at hxZ
  cases hxZ

private theorem disjoint_extraG_G' : Disjoint extraDomainG extraDomainG' := by
  rw [Finset.disjoint_left]
  intro x hxG hxG'
  obtain ⟨_, rfl⟩ := mem_extraDomainG'.mp hxG'
  rcases Finset.mem_union.mp hxG with hxK | hxZ
  · obtain ⟨_, h⟩ := mem_extraBlockK.mp hxK; cases h
  · rw [mem_extraBlockZ] at hxZ; cases hxZ

private theorem union_extraDomains :
    extraDomainG ∪ extraDomainG' = (Finset.univ : Finset ExtraV) := by
  ext x
  simp only [extraDomainG, Finset.mem_union, mem_extraBlockK, mem_extraBlockZ, mem_extraDomainG',
    Finset.mem_univ, iff_true]
  rcases x with (k | ⟨⟩) | c
  · exact Or.inl (Or.inl ⟨k, rfl⟩)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr ⟨c, rfl⟩

private theorem extraGraph_weight_K {u v : ExtraV} (hu : u ∈ extraBlockK) (hv : v ∈ extraBlockK)
    (hne : u ≠ v) : extraNodesGraph.weight u v = 1 / 100 := by
  obtain ⟨k, rfl⟩ := mem_extraBlockK.mp hu
  obtain ⟨k', rfl⟩ := mem_extraBlockK.mp hv
  have hk : k ≠ k' := fun h ↦ hne (congrArg (fun x ↦ Sum.inl (Sum.inl x)) h)
  simp [extraNodesGraph, hk]

private theorem extraGraph_weight_G' {u v : ExtraV} (hu : u ∈ extraDomainG')
    (hv : v ∈ extraDomainG') (hne : u ≠ v) : extraNodesGraph.weight u v = 1 := by
  obtain ⟨c, rfl⟩ := mem_extraDomainG'.mp hu
  obtain ⟨c', rfl⟩ := mem_extraDomainG'.mp hv
  have hc : c ≠ c' := fun h ↦ hne (congrArg Sum.inr h)
  simp [extraNodesGraph, hc]

private theorem extraGraph_weight_G_G'_zero {u v : ExtraV}
    (hu : u ∈ extraDomainG) (hv : v ∈ extraDomainG') :
    extraNodesGraph.weight u v = 0 := by
  obtain ⟨c, rfl⟩ := mem_extraDomainG'.mp hv
  rcases Finset.mem_union.mp hu with hK | hZ
  · obtain ⟨k, rfl⟩ := mem_extraBlockK.mp hK; rfl
  · rw [mem_extraBlockZ.mp hZ]; rfl

private theorem extraGraph_simFiltered_G :
    simFiltered extraNodesGraph extraDomainG (1 / 1000) = extraDomainG := by
  ext x
  rw [mem_simFiltered, and_iff_left_iff_imp]
  intro hx
  rcases Finset.mem_union.mp hx with hK | hZ
  · obtain ⟨k, rfl⟩ := mem_extraBlockK.mp hK
    have hex : ∃ k' : Fin 80, k' ≠ k := by
      by_cases h0 : k = 0
      · exact ⟨1, by omega⟩
      · exact ⟨0, fun h ↦ h0 h.symm⟩
    obtain ⟨k', hne⟩ := hex
    refine ⟨.inl (.inl k'), Finset.mem_union_left extraBlockZ (mem_extraBlockK.mpr ⟨k', rfl⟩),
      by simp [hne], ?_⟩
    simp only [extraNodesGraph, ne_eq, hne, not_false_eq_true, ↓reduceIte]
    norm_num
  · rw [mem_extraBlockZ.mp hZ]
    refine ⟨.inl (.inl 0), Finset.mem_union_left extraBlockZ (mem_extraBlockK.mpr ⟨0, rfl⟩),
      by simp, ?_⟩
    simp only [extraNodesGraph, ↓reduceIte]
    norm_num

private theorem extraGraph_totalWeight_K :
    totalWeight extraNodesGraph extraBlockK = 158 / 5 := by
  rw [totalWeight_eq_of_uniform extraNodesGraph (c := 1 / 100)
    (fun _ hu _ hv hne ↦ extraGraph_weight_K hu hv hne), card_extraBlockK]
  norm_num

private theorem extraGraph_avg_K :
    avgSimilarity extraNodesGraph extraBlockK = 79 / 200 := by
  rw [avgSimilarity_eq_div, extraGraph_totalWeight_K, card_extraBlockK]
  norm_num

private theorem extraGraph_totalWeight_G' :
    totalWeight extraNodesGraph extraDomainG' = 105 := by
  rw [totalWeight_eq_of_uniform extraNodesGraph (c := 1)
    (fun _ hu _ hv hne ↦ extraGraph_weight_G' hu hv hne), card_extraDomainG']
  norm_num

private theorem extraGraph_avg_G' :
    avgSimilarity extraNodesGraph extraDomainG' = 7 := by
  rw [avgSimilarity_eq_div, extraGraph_totalWeight_G', card_extraDomainG']
  norm_num

private theorem extraGraph_inc_Z_in_K :
    incidentWeight extraNodesGraph extraBlockK (.inl (.inr ())) = 1 / 200 := by
  rw [incidentWeight_eq_sum,
    ← Finset.add_sum_erase extraBlockK _ (mem_extraBlockK.mpr ⟨0, rfl⟩)]
  have h0 : extraNodesGraph.weight (.inl (.inr ())) (.inl (.inl 0)) = 1 / 200 := by
    simp [extraNodesGraph]
  have hrest : ∑ t ∈ extraBlockK.erase (.inl (.inl 0)),
      extraNodesGraph.weight (.inl (.inr ())) t = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hne : t ≠ .inl (.inl 0) := Finset.ne_of_mem_erase ht
    obtain ⟨k, rfl⟩ := mem_extraBlockK.mp (Finset.mem_of_mem_erase ht)
    have hk : k ≠ 0 := fun h ↦ hne (by simp [h])
    simp [extraNodesGraph, hk]
  linarith

private theorem extraGraph_inc_K_in_K {u : ExtraV} (hu : u ∈ extraBlockK) :
    incidentWeight extraNodesGraph extraBlockK u = 79 / 100 := by
  rw [incidentWeight_eq_sum, ← Finset.add_sum_erase extraBlockK _ hu,
    extraNodesGraph.weight_self, zero_add]
  have hcongr : ∑ t ∈ extraBlockK.erase u, extraNodesGraph.weight u t =
      ∑ _t ∈ extraBlockK.erase u, (1 / 100 : ℝ) :=
    Finset.sum_congr rfl fun t ht ↦
      extraGraph_weight_K hu (Finset.mem_of_mem_erase ht) (Finset.ne_of_mem_erase ht).symm
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hu, card_extraBlockK, nsmul_eq_mul]
  norm_num

private theorem extraGraph_totalWeight_univ :
    totalWeight extraNodesGraph Finset.univ = 27321 / 200 := by
  rw [← union_extraDomains]
  have hcut1 : cutWeight extraNodesGraph extraDomainG extraDomainG' = 0 :=
    cutWeight_eq_zero_of_forall_zero extraNodesGraph fun _ hu _ hv ↦
      extraGraph_weight_G_G'_zero hu hv
  have hcutKZ : cutWeight extraNodesGraph extraBlockK extraBlockZ = 1 / 200 := by
    rw [cutWeight_symm, cutWeight_eq_sum]
    simpa [extraBlockZ, incidentWeight_eq_sum] using extraGraph_inc_Z_in_K
  have hWZ : totalWeight extraNodesGraph extraBlockZ = 0 := by
    rw [extraBlockZ, totalWeight_singleton]
  rw [totalWeight_union_of_disjoint extraNodesGraph disjoint_extraG_G', hcut1,
    extraDomainG, totalWeight_union_of_disjoint extraNodesGraph disjoint_extraK_Z,
    extraGraph_totalWeight_K, hWZ, hcutKZ, extraGraph_totalWeight_G']
  norm_num

private theorem extraGraph_feasible_K :
    IsDCMSPFeasible extraNodesGraph (1 / 1000) 3 extraBlockK := by
  rw [isDCMSPFeasible_iff]
  refine ⟨by rw [card_extraBlockK]; omega, fun v hv ↦ ?_⟩
  obtain ⟨k, rfl⟩ := mem_extraBlockK.mp hv
  have hex : ∃ k' : Fin 80, k' ≠ k := by
    by_cases h0 : k = 0
    · exact ⟨1, by omega⟩
    · exact ⟨0, fun h ↦ h0 h.symm⟩
  obtain ⟨k', hne⟩ := hex
  refine ⟨.inl (.inl k'), mem_extraBlockK.mpr ⟨k', rfl⟩, by simp [hne], ?_⟩
  simp only [extraNodesGraph, ne_eq, hne, not_false_eq_true, ↓reduceIte]
  norm_num

private theorem extraGraph_feasible_G' :
    IsDCMSPFeasible extraNodesGraph (1 / 1000) 3 extraDomainG' := by
  rw [isDCMSPFeasible_iff]
  refine ⟨by rw [card_extraDomainG']; omega, fun v hv ↦ ?_⟩
  obtain ⟨c, rfl⟩ := mem_extraDomainG'.mp hv
  have hex : ∃ c' : Fin 15, c' ≠ c := by
    by_cases h0 : c = 0
    · exact ⟨1, by omega⟩
    · exact ⟨0, fun h ↦ h0 h.symm⟩
  obtain ⟨c', hne⟩ := hex
  refine ⟨.inr c', mem_extraDomainG'.mpr ⟨c', rfl⟩, by simp [hne], ?_⟩
  simp only [extraNodesGraph, ne_eq, hne, not_false_eq_true, ↓reduceIte]
  norm_num

private theorem extraGraph_strict_max_K {F : Finset ExtraV} (hFsub : F ⊆ extraDomainG)
    (hFne : F.Nonempty) (hF : F ≠ extraBlockK) :
    avgSimilarity extraNodesGraph F < 79 / 200 := by
  have hWK_le : ∀ S : Finset ExtraV, S ⊆ extraBlockK →
      totalWeight extraNodesGraph S ≤ (79 / 200 : ℝ) * (S.card : ℝ) := by
    intro S hSK
    have h1 := totalWeight_le_of_forall_le extraNodesGraph (F := S) (c := 1 / 100)
      fun _ hu _ hv hne ↦ (extraGraph_weight_K (hSK hu) (hSK hv) hne).le
    have hcS : S.card ≤ 80 := (Finset.card_le_card hSK).trans_eq card_extraBlockK
    have hcS_r : (S.card : ℝ) ≤ 80 := by exact_mod_cast hcS
    have h0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  by_cases hz : (.inl (.inr ()) : ExtraV) ∈ F
  · let SK := F.erase (.inl (.inr ()))
    have hSKsub : SK ⊆ extraBlockK := by
      intro x hx
      have hxne : x ≠ .inl (.inr ()) := Finset.ne_of_mem_erase hx
      rcases Finset.mem_union.mp (hFsub (Finset.mem_of_mem_erase hx)) with hK | hZ
      · exact hK
      · exact absurd (mem_extraBlockZ.mp hZ) hxne
    have hWF : totalWeight extraNodesGraph F =
        totalWeight extraNodesGraph SK + incidentWeight extraNodesGraph SK (.inl (.inr ())) := by
      have h := totalWeight_insert extraNodesGraph (F := SK) (u := .inl (.inr ()))
        (Finset.notMem_erase _ _)
      rwa [Finset.insert_erase hz] at h
    have hinc_le : incidentWeight extraNodesGraph SK (.inl (.inr ())) ≤ 1 / 200 := by
      calc
        incidentWeight extraNodesGraph SK (.inl (.inr ()))
          ≤ incidentWeight extraNodesGraph extraBlockK (.inl (.inr ())) :=
            incidentWeight_mono extraNodesGraph hSKsub _
        _ = 1 / 200 := extraGraph_inc_Z_in_K
    have hcard : (F.card : ℝ) = (SK.card : ℝ) + 1 := by
      have h1 : SK.card + 1 = F.card := Finset.card_erase_add_one hz
      exact_mod_cast h1.symm
    have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hFne)
    rw [avgSimilarity_eq_div, div_lt_iff₀ hFpos, hWF, hcard]
    linarith [hWK_le SK hSKsub]
  · have hFK : F ⊆ extraBlockK := by
      intro x hx
      rcases Finset.mem_union.mp (hFsub hx) with hK | hZ
      · exact hK
      · rw [mem_extraBlockZ] at hZ; exact absurd (hZ ▸ hx) hz
    have hcFlt : F.card < 80 := by
      by_contra hge
      exact hF (Finset.eq_of_subset_of_card_le hFK (by rw [card_extraBlockK]; omega))
    have h1 := totalWeight_le_of_forall_le extraNodesGraph (F := F) (c := 1 / 100)
      fun _ hu _ hv hne ↦ (extraGraph_weight_K (hFK hu) (hFK hv) hne).le
    have hcF_r : (F.card : ℝ) ≤ 79 := by exact_mod_cast (Nat.lt_succ_iff.mp hcFlt)
    have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hFne)
    rw [avgSimilarity_eq_div, div_lt_iff₀ hFpos]
    nlinarith

private theorem extraGraph_opt_K :
    IsOptimalDCMSP extraNodesGraph extraDomainG (1 / 1000) 3 extraBlockK := by
  rw [isOptimalDCMSP_iff]
  refine ⟨Finset.subset_union_left, extraGraph_feasible_K, fun F hFsub hF ↦ ?_⟩
  by_cases hFK : F = extraBlockK
  · subst hFK; exact le_rfl
  · rw [extraGraph_avg_K]; exact (extraGraph_strict_max_K hFsub hF.nonempty hFK).le

private theorem extraGraph_sgsel_K (includeInit : Bool) :
    IsModifiedSGSELOutput extraNodesGraph extraDomainG (1 / 1000) 3 includeInit extraBlockK := by
  refine (isModifiedSGSELOutput_iff_eq_of_strict_unique_opt includeInit extraGraph_feasible_K
    (fun F hFsub hF hne ↦ by
      rw [extraGraph_avg_K]; exact extraGraph_strict_max_K hFsub hF.nonempty hne)
    (fun seq htrace ↦ ?_) extraBlockK).mpr rfl
  rw [extraGraph_simFiltered_G] at htrace
  have htrace' : IsPeelingTrace extraNodesGraph (extraBlockZ ∪ extraBlockK) seq := by
    rwa [extraDomainG, Finset.union_comm] at htrace
  have hZne : extraBlockZ.Nonempty := Finset.singleton_nonempty _
  refine mem_tail_of_isPeelingTrace_dom disjoint_extraK_Z.symm hZne (fun v hv u hu ↦ ?_) htrace'
  rw [mem_extraBlockZ.mp hv, Finset.union_comm,
    incidentWeight_union_of_disjoint extraNodesGraph disjoint_extraK_Z,
    extraGraph_inc_Z_in_K, extraGraph_inc_K_in_K hu]
  have hzz : incidentWeight extraNodesGraph extraBlockZ (.inl (.inr ())) = 0 := by
    simp [extraBlockZ, incidentWeight_eq_sum, extraNodesGraph.weight_self]
  linarith

/-- **Refutation of Theorem 3 (`main.tex:375-380`, extra nodes `G ∪ G'`)**:
On `extraNodesGraph` partitioned into disjoint graphs `G = extraDomainG` (81 vertices) and
`G' = extraDomainG'` (15 vertices) with `s = 1/1000` and `p = 3`:
- `F₁ = extraBlockK` (`|F₁| = 80`) is both the exact optimal solution and the unique Modified
  SGSEL output on `G` (for both `includeInit = false` and `true`);
- **every** superset `F_out ⊇ F₁` in `G ∪ G'` (regardless of which nodes from `(G ∪ G') \ F₁`
  are added to `F₁`) fails to be a `1/3`-approximation on `G ∪ G'`. -/
theorem not_theorem_extra_nodes (includeInit : Bool) :
    ∃ (F₁ : Finset ExtraV),
      Disjoint extraDomainG extraDomainG' ∧
      IsOptimalDCMSP extraNodesGraph extraDomainG (1 / 1000) 3 F₁ ∧
      IsModifiedSGSELOutput extraNodesGraph extraDomainG (1 / 1000) 3 includeInit F₁ ∧
      (∃ F_out, IsSupersetUpdate (extraDomainG ∪ extraDomainG') F₁ F_out) ∧
      ∀ F_out, IsSupersetUpdate (extraDomainG ∪ extraDomainG') F₁ F_out →
        ¬ IsThirdApproxDCMSP extraNodesGraph (extraDomainG ∪ extraDomainG') (1 / 1000) 3 F_out := by
  refine ⟨extraBlockK, disjoint_extraG_G', extraGraph_opt_K, extraGraph_sgsel_K includeInit,
    ⟨extraBlockK, isSupersetUpdate_iff.mpr
      ⟨Finset.Subset.rfl, Finset.subset_union_left.trans Finset.subset_union_left⟩⟩, ?_⟩
  intro F_out hsup happrox
  rw [isSupersetUpdate_iff] at hsup
  rw [union_extraDomains] at happrox
  rw [isThirdApproxDCMSP_iff] at happrox
  have hlb := happrox.2.2 extraDomainG' (Finset.subset_univ _) extraGraph_feasible_G'
  rw [extraGraph_avg_G'] at hlb
  have hcard_ge : 80 ≤ F_out.card := by
    have h := Finset.card_le_card hsup.1
    rwa [card_extraBlockK] at h
  have hcard_r : (80 : ℝ) ≤ (F_out.card : ℝ) := by exact_mod_cast hcard_ge
  have hFpos : (0 : ℝ) < (F_out.card : ℝ) := by linarith
  have hW_le : totalWeight extraNodesGraph F_out ≤ 27321 / 200 := by
    have h := totalWeight_mono extraNodesGraph (Finset.subset_univ F_out)
    rwa [extraGraph_totalWeight_univ] at h
  have hα_le : avgSimilarity extraNodesGraph F_out ≤ (27321 / 200 : ℝ) / 80 := by
    rw [avgSimilarity_eq_div, div_le_iff₀ hFpos]
    nlinarith
  linarith

end ExtraNodes

section StandingNonVacuity

/-- Unconditional non-degenerate standing-hypothesis non-vacuity witness: the paper's standing
hypotheses (`SimilarityGraph` with weights in `(0, 1]` and complete topology, similarity threshold
`s ∈ (0, 1)`, positive size constraint `p > 0`, and a nontrivial `F₁` that is simultaneously
MSP-feasible, DCMSP-optimal, and a Modified SGSEL output) are jointly inhabited. -/
theorem standing_hypotheses_nonvacuity :
    ∃ (G : SimilarityGraph ExtraV) (s : ℝ) (p : ℕ) (F₁ : Finset ExtraV),
      0 < s ∧ s < 1 ∧ 0 < p ∧
      IsMSPFeasible G s p F₁ ∧
      IsOptimalDCMSP G extraDomainG s p F₁ ∧
      IsModifiedSGSELOutput G extraDomainG s p false F₁ ∧
      IsModifiedSGSELOutput G extraDomainG s p true F₁ := by
  refine ⟨extraNodesGraph, 1 / 1000, 3, extraBlockK, by norm_num, by norm_num, by omega,
    ?_, extraGraph_opt_K, extraGraph_sgsel_K false, extraGraph_sgsel_K true⟩
  rw [isMSPFeasible_iff]
  refine ⟨extraGraph_feasible_K, fun _ _ _ _ hne ↦ hne⟩

end StandingNonVacuity

end Papers.arxiv_2402_18883
