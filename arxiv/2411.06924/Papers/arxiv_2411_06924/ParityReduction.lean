module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Mehlhorn, "Maximizing Nash Social
   Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case", arXiv:2411.06924,
   https://arxiv.org/abs/2411.06924. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06924.ParityWalkFlip

/-!
# Parity-Matching Reduction for Small Bundles (`main.tex:975–980, 1004–1009`)

This module formalizes **Lemma `parity matching` (`main.tex:975–980`)** and the fixed-`k`
parity-matching reduction (`main.tex:1004–1009`) of Kurt Mehlhorn, *"Maximizing Nash Social
Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case"* (`arXiv:2411.06924`).

## Main results

* `Papers.arxiv_2411_06924.counterexample_parity_matching_literal`: 4-agent Case-1 counterexample
  showing that the literal unrestricted forward direction of `main.tex:975–980` fails when every
  bundle in `A_1` is heavy-only.
* `Papers.arxiv_2411_06924.recombine_from_parity_matching_fixed_k`: constructive recombination
  increasing `halfCount` by `2` from a fixed-`k` parity-matching witness `C`.
* `Papers.arxiv_2411_06924.lemma_parity_matching_fixed_k`: exact fixed-`k` parity-matching
  characterization (`main.tex:1004–1009`).
* `Papers.arxiv_2411_06924.lemma_parity_matching`: repaired **Lemma `parity matching`
  (`main.tex:975–980`)** assuming a light-containing bundle in `A_1` (`main.tex:1002`).
-/

namespace Papers.arxiv_2411_06924

public section

open Cslib.GameTheory.FairDivision.Indivisible

section ParityReduction

variable {n m : ℕ} {I : HalfIntInstance n m}

/-! ### Case-1 Disproof of the Literal Statement of Lemma `parity matching` (`main.tex:975–980`) -/

/-- Counterexample instance for the literal unrestricted statement of **Lemma `parity matching`
(`main.tex:975–980`)**: `4` agents, `18` goods (`7` heavy + `11` light), `q = 1` (`s = 3/2`,
`heavyDoubled = 3`), `twoX = 10` (`x = 5`).
- Goods `0, 1, 2`: heavy only for agent `0`.
- Good `3`: heavy for agents `0, 1`.
- Good `4`: heavy only for agent `1`.
- Good `5`: heavy for agents `2, 3`.
- Good `6`: heavy only for agent `2`.
- Goods `7..17`: `11` light goods. -/
private def parityCeInst : HalfIntInstance 4 18 where
  q := 1
  hq := le_rfl
  isHeavy a g :=
    if g.1 ≤ 2 then a.1 == 0
    else if g.1 = 3 then a.1 == 0 || a.1 == 1
    else if g.1 = 4 then a.1 == 1
    else if g.1 = 5 then a.1 == 2 || a.1 == 3
    else if g.1 = 6 then a.1 == 2
    else false

private def parityCeH : HeavyAlloc parityCeInst where
  owner g :=
    if g.1.1 ≤ 2 then 0
    else if g.1.1 ≤ 4 then 1
    else if g.1.1 = 5 then 3
    else 2
  heavy_mem := fun ⟨g, hg⟩ => by
    obtain ⟨a, ha⟩ := hg
    fin_cases g <;> simp [parityCeInst] at ha ⊢

private def parityCeOwnerB : Fin 18 → Fin 4 := fun g =>
  if g.1 ≤ 2 then 0
  else if g.1 ≤ 4 then 1
  else if g.1 = 5 then 3
  else if g.1 = 6 then 2
  else if g.1 ≤ 7 then 0
  else if g.1 ≤ 9 then 1
  else if g.1 ≤ 13 then 2
  else 3

private def parityCeOwnerA : Fin 18 → Fin 4 := fun g =>
  if g.1 ≤ 3 then 0
  else if g.1 = 4 then 1
  else if g.1 ≤ 6 then 2
  else if g.1 ≤ 10 then 1
  else if g.1 ≤ 12 then 2
  else 3

private def parityCeB : BundleAllocation 4 18 := BundleAllocation.ofAssignment parityCeOwnerB

private def parityCeA : BundleAllocation 4 18 := BundleAllocation.ofAssignment parityCeOwnerA

private theorem parityCe_hdeg_vals :
    (parityCeH.hdeg 0 = 3 ∧ parityCeH.hdeg 1 = 2 ∧ parityCeH.hdeg 2 = 1 ∧ parityCeH.hdeg 3 = 1) ∧
    (parityCeInst.hdeg parityCeB 0 = 3 ∧ parityCeInst.hdeg parityCeB 1 = 2 ∧
      parityCeInst.hdeg parityCeB 2 = 1 ∧ parityCeInst.hdeg parityCeB 3 = 1) ∧
    (parityCeInst.ldeg parityCeB 0 = 1 ∧ parityCeInst.ldeg parityCeB 1 = 2 ∧
      parityCeInst.ldeg parityCeB 2 = 4 ∧ parityCeInst.ldeg parityCeB 3 = 4) := by
  decide

private theorem parityCe_A_vals :
    (parityCeInst.hdeg parityCeA 0 = 4 ∧ parityCeInst.hdeg parityCeA 1 = 1 ∧
      parityCeInst.hdeg parityCeA 2 = 2 ∧ parityCeInst.hdeg parityCeA 3 = 0) ∧
    (parityCeInst.ldeg parityCeA 0 = 0 ∧ parityCeInst.ldeg parityCeA 1 = 4 ∧
      parityCeInst.ldeg parityCeA 2 = 2 ∧ parityCeInst.ldeg parityCeA 3 = 5) := by
  decide

private theorem parityCe_hr :
    parityCeInst.IsHeavyRespecting parityCeB ∧ parityCeInst.IsHeavyRespecting parityCeA := by
  constructor
  · refine ⟨BundleAllocation.isComplete_ofAssignment parityCeOwnerB, fun a g hg hgood => ?_⟩
    obtain ⟨b, hb⟩ := hgood
    have ha : parityCeOwnerB g = a := BundleAllocation.mem_ofAssignment.1 hg
    subst ha
    fin_cases g <;> simp [parityCeInst, parityCeOwnerB] at hb ⊢
  · refine ⟨BundleAllocation.isComplete_ofAssignment parityCeOwnerA, fun a g hg hgood => ?_⟩
    obtain ⟨b, hb⟩ := hgood
    have ha : parityCeOwnerA g = a := BundleAllocation.mem_ofAssignment.1 hg
    subst ha
    fin_cases g <;> simp [parityCeInst, parityCeOwnerA] at hb ⊢

/-- **Disproof of the literal unrestricted Lemma `parity matching` (`main.tex:975–980`)**:
under ALL standing hypotheses (`H.IsLexMin`, `I.IsGreedyLightExt H B hn`,
`I.IsSmallBundleCandidate B hn A`, `smallAgents B hn = Finset.univ`, `A_0 ≠ ∅`, `A_1 ≠ ∅`):
there exists a 4-agent, 18-good half-integer instance (`s = 3/2`, `x = 5`) and a suboptimal
`{5, 11/2, 6}`-allocation `A` (values `(12, 11, 10, 10)`, beaten by `(11, 10, 11, 11)`) for which
NO `(C^H, i, j)` satisfies both bullets of `main.tex:975–980` (because `A_1 =
  {0}` is heavy-only). -/
theorem counterexample_parity_matching_literal :
    ∃ (n m : ℕ) (hn : 0 < n) (I : HalfIntInstance n m) (H : HeavyAlloc I)
      (B A : BundleAllocation n m),
      H.IsLexMin ∧
      I.IsGreedyLightExt H B hn ∧
      I.IsSmallBundleCandidate B hn A ∧
      I.smallAgents B hn = Finset.univ ∧
      0 < I.minDoubledVal B hn ∧
      (∃ v : Fin n, I.doubledVal A v = I.minDoubledVal B hn) ∧
      (∃ v : Fin n, I.doubledVal A v = I.minDoubledVal B hn + 2) ∧
      ¬ I.IsNSWOptimal A ∧
      ¬ ∃ (C : HeavyAlloc I) (i j : Fin n),
        i ≠ j ∧
        I.doubledVal A i ≠ I.minDoubledVal B hn + 1 ∧
        I.doubledVal A j ≠ I.minDoubledVal B hn + 1 ∧
        (∀ v : Fin n,
          (I.doubledVal A v = I.minDoubledVal B hn + 1 ∨ v = i ∨ v = j) →
          I.PermissibleHeavy (I.minDoubledVal B hn + 1) (C.hdeg v)) ∧
        (∀ v : Fin n,
          v ≠ i → v ≠ j → I.doubledVal A v ≠ I.minDoubledVal B hn + 1 →
          I.PermissibleHeavy (I.doubledVal A v) (C.hdeg v)) ∧
        ((I.doubledVal A i = I.minDoubledVal B hn ∧ I.doubledVal A j = I.minDoubledVal B hn) →
          ∃ k : Fin n, I.doubledVal A k = I.minDoubledVal B hn + 2 ∧ 0 < I.ldeg A k) ∧
        ((I.doubledVal A i = I.minDoubledVal B hn + 2 ∧
          I.doubledVal A j = I.minDoubledVal B hn + 2) →
          ∃ k : Fin n, I.doubledVal A k = I.minDoubledVal B hn) := by
  let I := parityCeInst
  let H := parityCeH
  let B := parityCeB
  let A := parityCeA
  obtain ⟨hH_deg, hB_hd, hB_ld⟩ := parityCe_hdeg_vals
  obtain ⟨hA_hd, hA_ld⟩ := parityCe_A_vals
  obtain ⟨hB_hr, hA_hr⟩ := parityCe_hr
  change H.hdeg 0 = 3 ∧ H.hdeg 1 = 2 ∧ H.hdeg 2 = 1 ∧ H.hdeg 3 = 1 at hH_deg
  change I.hdeg B 0 = 3 ∧ I.hdeg B 1 = 2 ∧ I.hdeg B 2 = 1 ∧ I.hdeg B 3 = 1 at hB_hd
  change I.ldeg B 0 = 1 ∧ I.ldeg B 1 = 2 ∧ I.ldeg B 2 = 4 ∧ I.ldeg B 3 = 4 at hB_ld
  change I.hdeg A 0 = 4 ∧ I.hdeg A 1 = 1 ∧ I.hdeg A 2 = 2 ∧ I.hdeg A 3 = 0 at hA_hd
  change I.ldeg A 0 = 0 ∧ I.ldeg A 1 = 4 ∧ I.ldeg A 2 = 2 ∧ I.ldeg A 3 = 5 at hA_ld
  have hhd_val : I.heavyDoubled = 3 := rfl
  have hB_dv : I.doubledVal B 0 = 11 ∧ I.doubledVal B 1 = 10 ∧
      I.doubledVal B 2 = 11 ∧ I.doubledVal B 3 = 11 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [HalfIntInstance.doubledVal_eq_mul_add] <;> rw [hhd_val] <;> omega
  have hA_dv : I.doubledVal A 0 = 12 ∧ I.doubledVal A 1 = 11 ∧
      I.doubledVal A 2 = 10 ∧ I.doubledVal A 3 = 10 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [HalfIntInstance.doubledVal_eq_mul_add] <;> rw [hhd_val] <;> omega
  -- `H` is lex-min (via `isLexMin_iff_hasNoAugmentingPath`!): edges only connect `0 ↔ 1` (deg 3,2)
  -- and `2 ↔ 3` (deg 1,1), so every reachable pair has `|hdeg u - hdeg v| ≤ 1`!
  have hH_lex : H.IsLexMin := by
    rw [HeavyAlloc.isLexMin_iff_hasNoAugmentingPath]
    intro u v hge hreach
    have hstep_comp : ∀ x y : Fin 4, H.TransferEdge x y →
        (x.1 ≤ 1 ∧ y.1 ≤ 1) ∨ (2 ≤ x.1 ∧ 2 ≤ y.1) := by
      rintro x y ⟨⟨g, hg⟩, hown, hhv⟩
      subst hown
      fin_cases g <;> fin_cases y <;> simp [H, parityCeH, parityCeInst] at hhv ⊢
    have hcomp : (u.1 ≤ 1 ∧ v.1 ≤ 1) ∨ (2 ≤ u.1 ∧ 2 ≤ v.1) := by
      clear hge
      induction hreach using Relation.ReflTransGen.head_induction_on with
      | refl => omega
      | @head x y hxy _ ih =>
        have hc := hstep_comp x y hxy
        omega
    fin_cases u <;> fin_cases v <;> simp at hcomp hge <;> omega
  have hB_min : I.minDoubledVal B (by decide) = 10 := by
    refine le_antisymm ?_ ?_
    · have := I.minDoubledVal_le B (by decide) 1; omega
    · obtain ⟨i₀, hi₀⟩ := I.exists_eq_minDoubledVal B (by decide)
      fin_cases i₀ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi₀ <;> omega
  have hB_greedy : I.IsGreedyLightExt H B (by decide) := by
    refine ⟨hB_hr, fun ⟨g, hg⟩ => ?_, fun i hld => ?_⟩
    · obtain ⟨b, hb⟩ := hg
      dsimp only [B, parityCeB]
      rw [BundleAllocation.mem_ofAssignment]
      fin_cases g <;> simp [H, parityCeH, I, parityCeInst, parityCeOwnerB] at hb ⊢
    · rw [hB_min]; fin_cases i <;> simp at hld ⊢ <;> omega
  have hsmall_univ : I.smallAgents B (by decide) = Finset.univ := by
    ext v; simp only [I.mem_smallAgents, Finset.mem_univ, iff_true, hB_min]
    fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  have hA_cand : I.IsSmallBundleCandidate B (by decide) A := by
    refine ⟨hA_hr, fun v hvL => ?_, fun v _ => ?_⟩
    · exfalso
      have h1 : v ∈ I.smallAgents B (by decide) := by rw [hsmall_univ]; exact Finset.mem_univ v
      exact Finset.disjoint_left.1 (I.disjoint_smallAgents_largeAgents B (by decide)) h1 hvL
    · rw [hB_min]
      fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  have hA_sub : ¬ I.IsNSWOptimal A := by
    intro hopt
    have hle : I.doubledProd B ≤ I.doubledProd A :=
      (I.nsw_le_nsw_iff_doubledProd_le (by decide) hB_hr hA_hr).1 (hopt.2 B hB_hr)
    have hprodB : I.doubledProd B = 13310 := by
      simp [HalfIntInstance.doubledProd_eq_prod, Fin.prod_univ_four, hB_dv]
    have hprodA : I.doubledProd A = 13200 := by
      simp [HalfIntInstance.doubledProd_eq_prod, Fin.prod_univ_four, hA_dv]
    omega
  refine ⟨4, 18, by decide, I, H, B, A, hH_lex, hB_greedy, hA_cand, hsmall_univ, by omega,
    ⟨2, by omega⟩, ⟨0, by omega⟩, hA_sub, ?_⟩
  rintro ⟨C, i, j, hij, hi_nh, hj_nh, hhalfC, hotherC, h00, _⟩
  rw [hB_min] at hi_nh hj_nh hhalfC hotherC h00
  -- Goods `0, 1, 2` are heavy ONLY for agent `0`, so `C.owner g = 0` for `g ∈ {0, 1, 2}`.
  have hC012 (g : { g : Fin 18 // I.IsHeavyGood g }) (hg : g.1.1 ≤ 2) : C.owner g = 0 := by
    have hm := C.heavy_mem g
    rcases g with ⟨g, hgood⟩
    fin_cases g <;> dsimp only at hg hm ⊢ <;> first | omega | simpa [I, parityCeInst] using hm
  -- Good `4` is heavy ONLY for agent `1`, and goods `0,1,2,5,6` are NOT heavy for `1`.
  have hC4 (g : { g : Fin 18 // I.IsHeavyGood g }) (hg : g.1.1 = 4) : C.owner g = 1 := by
    have hm := C.heavy_mem g
    rcases g with ⟨g, hgood⟩
    fin_cases g <;> dsimp only at hg hm ⊢ <;>
      first | omega | exact Fin.ext (by simpa [I, parityCeInst] using hm)
  have hC_only1 (g : { g : Fin 18 // I.IsHeavyGood g }) (hown : C.owner g = 1) :
      g.1.1 = 3 ∨ g.1.1 = 4 := by
    have hm := hown ▸ C.heavy_mem g
    rcases g with ⟨g, hgood⟩
    fin_cases g <;> simp [I, parityCeInst] at hm ⊢
  have hC_only0 (g : { g : Fin 18 // I.IsHeavyGood g }) (hown : C.owner g = 0) :
      g.1.1 ≤ 3 := by
    have hm := hown ▸ C.heavy_mem g
    rcases g with ⟨g, hgood⟩
    fin_cases g <;> simp [I, parityCeInst] at hm ⊢
  -- Deduce `C.hdeg 1 ≤ 2` and `1 ≤ C.hdeg 1`.
  have hC_deg1_ge : 1 ≤ C.hdeg 1 := by
    have hg4 : I.IsHeavyGood ⟨4, by decide⟩ := ⟨1, by simp [I, parityCeInst]⟩
    have hmem : (⟨⟨4, by decide⟩, hg4⟩ : { g : Fin 18 // I.IsHeavyGood g }) ∈
        Finset.univ.filter fun g => C.owner g = 1 :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hC4 ⟨⟨4, by decide⟩, hg4⟩ rfl⟩
    exact Finset.card_pos.2 ⟨_, hmem⟩
  have hC_deg1_le : C.hdeg 1 ≤ 2 := by
    have hsub : (Finset.univ.filter fun g : { g : Fin 18 // I.IsHeavyGood g } => C.owner g =
      1).image
        (fun g => g.1.1) ⊆ {3, 4} := by
      intro x hx
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
      have h := hC_only1 g (Finset.mem_filter.1 hg).2
      simp [h]
    have hinj : Function.Injective (fun g : { g : Fin 18 // I.IsHeavyGood g } => g.1.1) :=
      fun x y h => Subtype.ext (Fin.ext h)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj] at hc
    simpa [HeavyAlloc.hdeg_eq_card] using hc
  -- Since agent `1 ∈ A_{1/2}`, `C.hdeg 1 ∈ N_{1/2}` (`% 2 = 1`), forcing `C.hdeg 1 = 1`!
  have hC_deg1_eq : C.hdeg 1 = 1 := by
    obtain ⟨l, hl⟩ := I.permissibleHeavy_iff_exists_light.1 (hhalfC 1 (Or.inl hA_dv.2.1))
    have hhd : I.heavyDoubled = 3 := rfl
    rw [hhd] at hl; omega
  -- Therefore good `3` cannot be owned by `1`, hence `C.owner 3 = 0`!
  have hg3_good : I.IsHeavyGood ⟨3, by decide⟩ := ⟨0, by simp [I, parityCeInst]⟩
  have hC3 : C.owner ⟨⟨3, by decide⟩, hg3_good⟩ = 0 := by
    have hm' : C.owner ⟨⟨3, by decide⟩, hg3_good⟩ = 0 ∨
        (C.owner ⟨⟨3, by decide⟩, hg3_good⟩).1 = 1 := by
      simpa [I, parityCeInst] using C.heavy_mem ⟨⟨3, by decide⟩, hg3_good⟩
    have hne1 : C.owner ⟨⟨3, by decide⟩, hg3_good⟩ ≠ 1 := by
      intro h1
      have hg4 : I.IsHeavyGood ⟨4, by decide⟩ := ⟨1, by simp [I, parityCeInst]⟩
      have hsub : ({⟨⟨3, by decide⟩, hg3_good⟩, ⟨⟨4, by decide⟩, hg4⟩} :
          Finset { g : Fin 18 // I.IsHeavyGood g }) ⊆
          Finset.univ.filter fun g => C.owner g = 1 := by
        intro g hg
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hC4 _ rfl⟩
      have hne34 : (⟨⟨3, by decide⟩, hg3_good⟩ : { g : Fin 18 // I.IsHeavyGood g }) ≠
          ⟨⟨4, by decide⟩, hg4⟩ := by intro h; simp at h
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hne34] at hc
      change 2 ≤ C.hdeg 1 at hc; omega
    rcases hm' with h0 | h1
    · exact h0
    · exact absurd (Fin.ext h1) hne1
  -- Hence agent `0` owns goods `0, 1, 2, 3` (and nothing else), so `C.hdeg 0 = 4`!
  have hC_deg0_eq : C.hdeg 0 = 4 := by
    have hge : 4 ≤ C.hdeg 0 := by
      let g0 : { g : Fin 18 // I.IsHeavyGood g } := ⟨⟨0, by decide⟩, ⟨0, by simp [I, parityCeInst]⟩⟩
      let g1 : { g : Fin 18 // I.IsHeavyGood g } := ⟨⟨1, by decide⟩, ⟨0, by simp [I, parityCeInst]⟩⟩
      let g2 : { g : Fin 18 // I.IsHeavyGood g } := ⟨⟨2, by decide⟩, ⟨0, by simp [I, parityCeInst]⟩⟩
      let g3 : { g : Fin 18 // I.IsHeavyGood g } := ⟨⟨3, by decide⟩, hg3_good⟩
      have hsub : ({g0, g1, g2, g3} : Finset { g : Fin 18 // I.IsHeavyGood g }) ⊆
          Finset.univ.filter fun g => C.owner g = 0 := by
        intro g hg
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hC012 g0 (by decide)⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hC012 g1 (by decide)⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hC012 g2 (by decide)⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hC3⟩
      have hc := Finset.card_le_card hsub
      have h4 : ({g0, g1, g2, g3} : Finset { g : Fin 18 // I.IsHeavyGood g }).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [g0, g1, g2, g3]),
          Finset.card_insert_of_notMem (by simp [g1, g2, g3]),
          Finset.card_insert_of_notMem (by simp [g2, g3]), Finset.card_singleton]
      rw [h4] at hc; exact hc
    have hle : C.hdeg 0 ≤ 4 := by
      have hsub : (Finset.univ.filter fun g : { g : Fin 18 // I.IsHeavyGood g } => C.owner g =
        0).image
          (fun g => g.1.1) ⊆ {0, 1, 2, 3} := by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
        have h := hC_only0 g (Finset.mem_filter.1 hg).2
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hinj : Function.Injective (fun g : { g : Fin 18 // I.IsHeavyGood g } => g.1.1) :=
        fun x y h => Subtype.ext (Fin.ext h)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj] at hc
      simpa [HeavyAlloc.hdeg_eq_card] using hc
    omega
  -- Since `C.hdeg 0 = 4` has even parity, `0 ∉ {i, j}`!
  have h0_ne_i : i ≠ 0 := by
    intro h; subst h
    obtain ⟨l, hl⟩ := I.permissibleHeavy_iff_exists_light.1 (hhalfC 0 (Or.inr (Or.inl rfl)))
    have hhd : I.heavyDoubled = 3 := rfl
    rw [hhd] at hl; omega
  have h0_ne_j : j ≠ 0 := by
    intro h; subst h
    obtain ⟨l, hl⟩ := I.permissibleHeavy_iff_exists_light.1 (hhalfC 0 (Or.inr (Or.inr rfl)))
    have hhd : I.heavyDoubled = 3 := rfl
    rw [hhd] at hl; omega
  have h1_ne_i : i ≠ 1 := by intro h; subst h; exact hi_nh hA_dv.2.1
  have h1_ne_j : j ≠ 1 := by intro h; subst h; exact hj_nh hA_dv.2.1
  -- So `i, j ∈ {2, 3} ⊆ A_0`!
  have hi_dv0 : I.doubledVal A i = 10 := by
    fin_cases i <;> simp at h0_ne_i h1_ne_i ⊢ <;> omega
  have hj_dv0 : I.doubledVal A j = 10 := by
    fin_cases j <;> simp at h0_ne_j h1_ne_j ⊢ <;> omega
  -- Bullet 2 (`h00`) now demands `k` with `doubledVal A k = 12` and `0 < ldeg A k` — impossible!
  obtain ⟨k, hk12, hkld⟩ := h00 ⟨hi_dv0, hj_dv0⟩
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk12 hkld <;> omega

/-! ### Repaired Lemma `parity matching` (`main.tex:975–980`) & Fixed-`k` (`main.tex:1004–1009`) -/

/-- Constructive recombination for the fixed-`k` parity matching conditions (`main.tex:1004–1009`):
given `C` satisfying the fixed-`k` parity matching conditions for a pair `(i, j)` in `A_0 ∪ A_1`,
recombining `C` with the light goods of `N_s` yields a small-bundle candidate `A'` with
`halfCount A' = halfCount A + 2`. -/
theorem recombine_from_parity_matching_fixed_k {B A : BundleAllocation n m} {hn : 0 < n}
    (hA : I.IsSmallBundleCandidate B hn A)
    {i j : Fin n} (hij : i ≠ j)
    (hiS : i ∈ I.smallAgents B hn) (hjS : j ∈ I.smallAgents B hn)
    (hi_nh : I.doubledVal A i ≠ I.minDoubledVal B hn + 1)
    (hj_nh : I.doubledVal A j ≠ I.minDoubledVal B hn + 1)
    (k : Fin n) (hkS : k ∈ I.smallAgents B hn)
    (hki : k ≠ i) (hkj : k ≠ j)
    (C : HeavyAlloc I)
    (hC_out : ∀ g : { g : Fin m // I.IsHeavyGood g },
      ((HeavyAlloc.ofBundle A hA.1).owner g ∈ I.smallAgents B hn ↔
        C.owner g ∈ I.smallAgents B hn) ∧
      ((HeavyAlloc.ofBundle A hA.1).owner g ∉ I.smallAgents B hn →
        C.owner g = (HeavyAlloc.ofBundle A hA.1).owner g))
    (hC_half : ∀ v ∈ I.smallAgents B hn,
      (I.doubledVal A v = I.minDoubledVal B hn + 1 ∨ v = i ∨ v = j) →
      I.PermissibleHeavy (I.minDoubledVal B hn + 1) (C.hdeg v))
    (hC_k : (I.doubledVal A i = I.doubledVal A j) →
      I.PermissibleHeavy (I.minDoubledVal B hn) (C.hdeg k) ∧
      (I.doubledVal A i = I.minDoubledVal B hn → I.doubledVal A k = I.minDoubledVal B hn + 2) ∧
      (I.doubledVal A i = I.minDoubledVal B hn + 2 → I.doubledVal A k = I.minDoubledVal B hn))
    (hC_oth : ∀ v ∈ I.smallAgents B hn,
      v ≠ i → v ≠ j → I.doubledVal A v ≠ I.minDoubledVal B hn + 1 →
      (I.doubledVal A i = I.doubledVal A j → v ≠ k) →
      I.PermissibleHeavy (I.doubledVal A v) (C.hdeg v)) :
    ∃ A' : BundleAllocation n m,
      I.IsSmallBundleCandidate B hn A' ∧
      I.halfCount B hn A' = I.halfCount B hn A + 2 := by
  classical
  set twoX := I.minDoubledVal B hn
  set S := I.smallAgents B hn
  have hiR := hA.2.2 i hiS; have hjR := hA.2.2 j hjS
  let t : Fin n → ℕ := fun v =>
    if v = i ∨ v = j then twoX + 1
    else if I.doubledVal A i = I.doubledVal A j ∧ v = k then
      (if I.doubledVal A i = twoX then twoX else twoX + 2)
    else I.doubledVal A v
  have ht_sum : ∑ v ∈ S, t v = ∑ v ∈ S, I.doubledVal A v := by
    by_cases hsame : I.doubledVal A i = I.doubledVal A j
    · have hj_in : j ∈ S.erase i := Finset.mem_erase.2 ⟨hij.symm, hjS⟩
      have hk_in : k ∈ (S.erase i).erase j :=
        Finset.mem_erase.2 ⟨hkj, Finset.mem_erase.2 ⟨hki, hkS⟩⟩
      have hexp (f : Fin n → ℕ) :
          ∑ v ∈ S, f v = f i + f j + f k + ∑ v ∈ ((S.erase i).erase j).erase k, f v := by
        rw [← Finset.add_sum_erase S f hiS, ← Finset.add_sum_erase (S.erase i) f hj_in,
          ← Finset.add_sum_erase ((S.erase i).erase j) f hk_in]; omega
      rw [hexp t, hexp (I.doubledVal A)]
      have hrest : ∑ v ∈ ((S.erase i).erase j).erase k, t v =
          ∑ v ∈ ((S.erase i).erase j).erase k, I.doubledVal A v :=
        Finset.sum_congr rfl fun v hv => by
          have hvk := (Finset.mem_erase.1 hv).1
          have hvj := (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).1
          have hvi := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).2).1
          simp [t, hvi, hvj, hvk]
      rw [hrest]
      have ⟨_, hk0, hk2⟩ := hC_k hsame
      have hti : t i = twoX + 1 := by simp [t]
      have htj : t j = twoX + 1 := by simp [t]
      have htk : t k = if I.doubledVal A i = twoX then twoX else twoX + 2 := by
        simp [t, hki, hkj, hsame]
      rw [hti, htj, htk]
      by_cases hi0 : I.doubledVal A i = twoX
      · simp only [hi0, ↓reduceIte]; have := hk0 hi0; omega
      · have hi2 : I.doubledVal A i = twoX + 2 := by omega
        simp only [hi0, ↓reduceIte]; have := hk2 hi2; omega
    · have hj_in : j ∈ S.erase i := Finset.mem_erase.2 ⟨hij.symm, hjS⟩
      have hexp (f : Fin n → ℕ) : ∑ v ∈ S, f v = f i + f j + ∑ v ∈ (S.erase i).erase j, f v := by
        rw [← Finset.add_sum_erase S f hiS, ← Finset.add_sum_erase (S.erase i) f hj_in]; omega
      rw [hexp t, hexp (I.doubledVal A)]
      have hrest : ∑ v ∈ (S.erase i).erase j, t v = ∑ v ∈ (S.erase i).erase j, I.doubledVal A v :=
        Finset.sum_congr rfl fun v hv => by
          have hvj := (Finset.mem_erase.1 hv).1
          have hvi := (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).1
          simp [t, hvi, hvj, hsame]
      rw [hrest]; simp only [t, true_or, or_true, ↓reduceIte]; omega
  have ht_feas : ∀ v ∈ S, I.heavyDoubled * C.hdeg v ≤ t v ∧
      (t v - I.heavyDoubled * C.hdeg v) % 2 = 0 := by
    intro v hv
    have hperm_to (w : Fin n) (twoW : ℕ) (hp : I.PermissibleHeavy twoW (C.hdeg w)) :
        I.heavyDoubled * C.hdeg w ≤ twoW ∧ (twoW - I.heavyDoubled * C.hdeg w) % 2 = 0 := by
      obtain ⟨l, hl⟩ := I.permissibleHeavy_iff_exists_light.1 hp
      rw [mul_comm] at hl; exact ⟨by omega, by omega⟩
    by_cases hvij : v = i ∨ v = j
    · simp only [t, hvij, ↓reduceIte]
      exact hperm_to v _ (hC_half v hv (Or.inr hvij))
    · simp only [t, hvij, ↓reduceIte]
      push Not at hvij
      by_cases hvk : I.doubledVal A i = I.doubledVal A j ∧ v = k
      · simp only [hvk, and_self, ↓reduceIte]
        have hk0 := (hC_k hvk.1).1
        split_ifs
        · exact hperm_to k _ hk0
        · exact hperm_to k _ (I.permissibleHeavy_mono_two hk0)
      · simp only [hvk, ↓reduceIte]
        by_cases hvh : I.doubledVal A v = twoX + 1
        · rw [hvh]; exact hperm_to v _ (hC_half v hv (Or.inl hvh))
        · exact hperm_to v _ (hC_oth v hv hvij.1 hvij.2 hvh (fun hs hvk' => hvk ⟨hs, hvk'⟩))
  obtain ⟨A', hA'hr, hA'out, _, _, hA'dv⟩ :=
    recombine_on_subset hA.1 C (fun g => (hC_out g).2) (fun g h => (hC_out g).1.1 h) t
      ht_sum ht_feas
  have hA'cand : I.IsSmallBundleCandidate B hn A' := by
    refine ⟨hA'hr, fun v hvL => ?_, fun v hvS => ?_⟩
    · have hvnot : v ∉ S := by
        rw [I.mem_largeAgents] at hvL; rw [I.mem_smallAgents]; omega
      rw [hA'out v hvnot, hA.2.1 v hvL]
    · rw [hA'dv v hvS]
      dsimp only [t]
      split_ifs <;> [omega; omega; omega; exact hA.2.2 v hvS]
  refine ⟨A', hA'cand, ?_⟩
  have hset : S.filter (fun v => I.doubledVal A' v = twoX + 1) =
      insert i (insert j (S.filter fun v => I.doubledVal A v = twoX + 1)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hvS, hvd⟩
      rw [hA'dv v hvS] at hvd
      by_cases hvi : v = i
      · exact Or.inl hvi
      · by_cases hvj : v = j
        · exact Or.inr (Or.inl hvj)
        · dsimp only [t] at hvd
          simp only [hvi, hvj, or_self, ↓reduceIte] at hvd
          by_cases hvk : I.doubledVal A i = I.doubledVal A j ∧ v = k
          · simp only [hvk, and_self, ↓reduceIte] at hvd
            split_ifs at hvd <;> omega
          · simp only [hvk, ↓reduceIte] at hvd
            exact Or.inr (Or.inr ⟨hvS, hvd⟩)
    · rintro (rfl | rfl | ⟨hvS, hvd⟩)
      · exact ⟨hiS, by rw [hA'dv _ hiS]; simp [t]⟩
      · exact ⟨hjS, by rw [hA'dv _ hjS]; simp [t]⟩
      · have hvi : v ≠ i := by intro h; subst h; exact hi_nh hvd
        have hvj : v ≠ j := by intro h; subst h; exact hj_nh hvd
        refine ⟨hvS, ?_⟩
        rw [hA'dv v hvS]
        have hnotk : ¬ (I.doubledVal A i = I.doubledVal A j ∧ v = k) := by
          rintro ⟨hs, rfl⟩
          have ⟨_, hk0, hk2⟩ := hC_k hs
          by_cases hi0 : I.doubledVal A i = twoX
          · have := hk0 hi0; omega
          · have := hk2 (by omega); omega
        simp [t, hvi, hvj, hnotk, hvd]
  have hi_not : i ∉ insert j (S.filter fun v => I.doubledVal A v = twoX + 1) := by
    simp only [Finset.mem_insert,
      Finset.mem_filter]; exact fun h => h.elim hij (fun h' => hi_nh h'.2)
  have hj_not : j ∉ S.filter fun v => I.doubledVal A v = twoX + 1 := by
    simp only [Finset.mem_filter]; exact fun h => hj_nh h.2
  change (S.filter fun v => I.doubledVal A' v = twoX + 1).card =
    (S.filter fun v => I.doubledVal A v = twoX + 1).card + 2
  rw [hset, Finset.card_insert_of_notMem hi_not, Finset.card_insert_of_notMem hj_not]


/-- **Fixed-`k` Parity Matching Reduction (`main.tex:1004–1009`)**: given a small-bundle candidate
`A` (`0 < twoX`) together with fixed agents `k₀ ∈ A_0` and `k₁ ∈ A_1` (with `0 < ldeg A k₁`),
`A` is suboptimal IF AND ONLY IF there exist distinct agents `i, j ∈ (A_0 ∪ A_1) ∩ N_s` and a
heavy allocation `C` agreeing with `A` outside `N_s` satisfying the exact fixed-`k` parity
matching conditions of `main.tex:1004–1009` (requiring `C.hdeg k₁ ∈ N_0` when `i, j ∈ A_0` and
`C.hdeg k₀ ∈ N_0` when `i, j ∈ A_1`). -/
theorem lemma_parity_matching_fixed_k {H : HeavyAlloc I} {B A : BundleAllocation n m} {hn : 0 < n}
    (hH : H.IsLexMin) (hB : I.IsGreedyLightExt H B hn)
    (hA : I.IsSmallBundleCandidate B hn A) (htwoX : 0 < I.minDoubledVal B hn)
    {k₀ k₁ : Fin n} (hk₀S : k₀ ∈ I.smallAgents B hn) (hk₁S : k₁ ∈ I.smallAgents B hn)
    (hk₀ : I.doubledVal A k₀ = I.minDoubledVal B hn)
    (hk₁ : I.doubledVal A k₁ = I.minDoubledVal B hn + 2) (hk₁_ld : 0 < I.ldeg A k₁) :
    ¬ I.IsNSWOptimal A ↔
      ∃ (C : HeavyAlloc I) (i j : Fin n),
        i ≠ j ∧ i ∈ I.smallAgents B hn ∧ j ∈ I.smallAgents B hn ∧
        I.doubledVal A i ≠ I.minDoubledVal B hn + 1 ∧
        I.doubledVal A j ≠ I.minDoubledVal B hn + 1 ∧
        (∀ g : { g : Fin m // I.IsHeavyGood g },
          ((HeavyAlloc.ofBundle A hA.1).owner g ∈ I.smallAgents B hn ↔
            C.owner g ∈ I.smallAgents B hn) ∧
          ((HeavyAlloc.ofBundle A hA.1).owner g ∉ I.smallAgents B hn →
            C.owner g = (HeavyAlloc.ofBundle A hA.1).owner g)) ∧
        (∀ v ∈ I.smallAgents B hn,
          (I.doubledVal A v = I.minDoubledVal B hn + 1 ∨ v = i ∨ v = j) →
          I.PermissibleHeavy (I.minDoubledVal B hn + 1) (C.hdeg v)) ∧
        ((I.doubledVal A i = I.minDoubledVal B hn ∧ I.doubledVal A j = I.minDoubledVal B hn) →
          I.PermissibleHeavy (I.minDoubledVal B hn) (C.hdeg k₁)) ∧
        ((I.doubledVal A i = I.minDoubledVal B hn + 2 ∧
          I.doubledVal A j = I.minDoubledVal B hn + 2) →
          I.PermissibleHeavy (I.minDoubledVal B hn) (C.hdeg k₀)) ∧
        (∀ v ∈ I.smallAgents B hn,
          v ≠ i → v ≠ j → I.doubledVal A v ≠ I.minDoubledVal B hn + 1 →
          I.PermissibleHeavy (I.doubledVal A v) (C.hdeg v)) := by
  constructor
  · intro hsub
    obtain ⟨O, hO, hlt⟩ :=
      (not_isNSWOptimal_iff_exists_candidate_halfCount_lt hH hB hA htwoX).1 hsub
    obtain ⟨C, i, j, hij, hiS, hjS, hi_nh, hj_nh, hC_out, hC_half, hC_0k, hC_1⟩ :=
      exists_parity_matching_of_halfCount_lt hA hO hlt hk₁S hk₁ hk₁_ld
    refine ⟨C, i, j, hij, hiS, hjS, hi_nh, hj_nh, hC_out, hC_half, ?_, ?_, ?_⟩
    · rintro ⟨hi0, hj0⟩
      exact hC_0k k₁ hk₁S (by intro h; subst h; omega) (by intro h; subst h; omega) (Or.inr rfl)
    · rintro ⟨hi2, hj2⟩
      exact hC_0k k₀ hk₀S (by intro h; subst h; omega) (by intro h; subst h; omega) (Or.inl hk₀)
    · intro v hvS hvi hvj hvnh
      have hvR := hA.2.2 v hvS
      have : I.doubledVal A v = I.minDoubledVal B hn ∨
          I.doubledVal A v = I.minDoubledVal B hn + 2 := by omega
      rcases this with h0 | h2
      · rw [h0]; exact hC_0k v hvS hvi hvj (Or.inl h0)
      · rw [h2]; exact hC_1 v hvS hvi hvj h2
  · rintro ⟨C, i, j, hij, hiS, hjS, hi_nh, hj_nh, hC_out, hC_half, hCk1, hCk0, hCoth⟩
    let k := if I.doubledVal A i = I.minDoubledVal B hn then k₁ else k₀
    have hkS : k ∈ I.smallAgents B hn := by dsimp only [k]; split_ifs <;> assumption
    have hsame_ne : I.doubledVal A i = I.doubledVal A j → k ≠ i ∧ k ≠ j := by
      intro hs
      have hiR := hA.2.2 i hiS
      dsimp only [k]; split_ifs with hi0
      · exact ⟨by intro h; subst h; omega, by intro h; subst h; omega⟩
      · exact ⟨by intro h; subst h; omega, by intro h; subst h; omega⟩
    by_cases hs : I.doubledVal A i = I.doubledVal A j
    · obtain ⟨hki, hkj⟩ := hsame_ne hs
      obtain ⟨A', hA'cand, hA'half⟩ := recombine_from_parity_matching_fixed_k hA hij hiS hjS
        hi_nh hj_nh k hkS hki hkj C hC_out hC_half
        (fun _ => by
          have hiR := hA.2.2 i hiS
          dsimp only [k]; split_ifs with hi0
          · exact ⟨hCk1 ⟨hi0, hs.symm.trans hi0⟩, fun _ => hk₁, fun h => by omega⟩
          · exact ⟨hCk0 ⟨by omega, by omega⟩, fun h => absurd h hi0, fun _ => hk₀⟩)
        (fun v hvS hvi hvj hvnh _ => hCoth v hvS hvi hvj hvnh)
      exact (not_isNSWOptimal_iff_exists_candidate_halfCount_lt hH hB hA htwoX).2
        ⟨A', hA'cand, by omega⟩
    · -- Mixed case (`i ∈ A_0, j ∈ A_1` or vice versa): no `k` needed; pass any dummy `k ∉ {i, j}`?
      -- Even simpler: recombine directly on `S` with `t i = t j = twoX + 1` and others unchanged!
      set twoX := I.minDoubledVal B hn
      set S := I.smallAgents B hn
      have hiR := hA.2.2 i hiS; have hjR := hA.2.2 j hjS
      let t : Fin n → ℕ := fun v => if v = i ∨ v = j then twoX + 1 else I.doubledVal A v
      have ht_sum : ∑ v ∈ S, t v = ∑ v ∈ S, I.doubledVal A v := by
        have hj_in : j ∈ S.erase i := Finset.mem_erase.2 ⟨hij.symm, hjS⟩
        have hexp (f : Fin n → ℕ) : ∑ v ∈ S, f v = f i + f j + ∑ v ∈ (S.erase i).erase j, f v := by
          rw [← Finset.add_sum_erase S f hiS, ← Finset.add_sum_erase (S.erase i) f hj_in]; omega
        rw [hexp t, hexp (I.doubledVal A)]
        have hrest : ∑ v ∈ (S.erase i).erase j, t v = ∑ v ∈ (S.erase i).erase j, I.doubledVal A v :=
          Finset.sum_congr rfl fun v hv => by
            have hvj := (Finset.mem_erase.1 hv).1
            have hvi := (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).1
            simp [t, hvi, hvj]
        rw [hrest]; simp only [t, true_or, or_true, ↓reduceIte]; omega
      have ht_feas : ∀ v ∈ S, I.heavyDoubled * C.hdeg v ≤ t v ∧
          (t v - I.heavyDoubled * C.hdeg v) % 2 = 0 := by
        intro v hv
        have hperm_to (twoW : ℕ) (hp : I.PermissibleHeavy twoW (C.hdeg v)) :
            I.heavyDoubled * C.hdeg v ≤ twoW ∧ (twoW - I.heavyDoubled * C.hdeg v) % 2 = 0 := by
          obtain ⟨l, hl⟩ := I.permissibleHeavy_iff_exists_light.1 hp
          rw [mul_comm] at hl; exact ⟨by omega, by omega⟩
        by_cases hvij : v = i ∨ v = j
        · simp only [t, hvij, ↓reduceIte]; exact hperm_to _ (hC_half v hv (Or.inr hvij))
        · simp only [t, hvij, ↓reduceIte]; push Not at hvij
          by_cases hvh : I.doubledVal A v = twoX + 1
          · rw [hvh]; exact hperm_to _ (hC_half v hv (Or.inl hvh))
          · exact hperm_to _ (hCoth v hv hvij.1 hvij.2 hvh)
      obtain ⟨A', hA'hr, hA'out, _, _, hA'dv⟩ :=
        recombine_on_subset hA.1 C (fun g => (hC_out g).2) (fun g h => (hC_out g).1.1 h) t
          ht_sum ht_feas
      have hA'cand : I.IsSmallBundleCandidate B hn A' := by
        refine ⟨hA'hr, fun v hvL => ?_, fun v hvS => ?_⟩
        · have hvnot : v ∉ S := by rw [I.mem_largeAgents] at hvL; rw [I.mem_smallAgents]; omega
          rw [hA'out v hvnot, hA.2.1 v hvL]
        · rw [hA'dv v hvS]; dsimp only [t]; split_ifs <;> [omega; exact hA.2.2 v hvS]
      have hhalf_lt : I.halfCount B hn A < I.halfCount B hn A' := by
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun v hv => ?_).2
          ⟨i, Finset.mem_filter.2 ⟨hiS, by rw [hA'dv i hiS]; simp [t, twoX]⟩,
            fun hm => hi_nh (Finset.mem_filter.1 hm).2⟩)
        have hvS := (Finset.mem_filter.1 hv).1; have hvd := (Finset.mem_filter.1 hv).2
        have hvi : v ≠ i := fun h => hi_nh (h ▸ hvd)
        have hvj : v ≠ j := fun h => hj_nh (h ▸ hvd)
        exact Finset.mem_filter.2 ⟨hvS, by rw [hA'dv v hvS]; simp [t, hvi, hvj, hvd]⟩
      exact (not_isNSWOptimal_iff_exists_candidate_halfCount_lt hH hB hA htwoX).2
        ⟨A', hA'cand, hhalf_lt⟩

/-- **Repaired Lemma `parity matching` (`main.tex:975–980`)**: assuming `N_s` contains at least one
light-containing bundle of value `x + 1` (the precondition of `main.tex:1002`, shown necessary by
`counterexample_parity_matching_literal`), a small-bundle candidate `A` (`0 < twoX`) is suboptimal
IF AND ONLY IF there exist a heavy allocation `C` on `N_s` and distinct `i, j ∈ (A_0 ∪ A_1) ∩ N_s`
satisfying BOTH verbatim bullets of `main.tex:975–980`. -/
theorem lemma_parity_matching {H : HeavyAlloc I} {B A : BundleAllocation n m} {hn : 0 < n}
    (hH : H.IsLexMin) (hB : I.IsGreedyLightExt H B hn)
    (hA : I.IsSmallBundleCandidate B hn A) (htwoX : 0 < I.minDoubledVal B hn)
    (hex_light1 : ∃ k₁ ∈ I.smallAgents B hn,
      I.doubledVal A k₁ = I.minDoubledVal B hn + 2 ∧ 0 < I.ldeg A k₁) :
    ¬ I.IsNSWOptimal A ↔
      ∃ (C : HeavyAlloc I) (i j : Fin n),
        i ≠ j ∧ i ∈ I.smallAgents B hn ∧ j ∈ I.smallAgents B hn ∧
        I.doubledVal A i ≠ I.minDoubledVal B hn + 1 ∧
        I.doubledVal A j ≠ I.minDoubledVal B hn + 1 ∧
        (∀ g : { g : Fin m // I.IsHeavyGood g },
          ((HeavyAlloc.ofBundle A hA.1).owner g ∈ I.smallAgents B hn ↔
            C.owner g ∈ I.smallAgents B hn) ∧
          ((HeavyAlloc.ofBundle A hA.1).owner g ∉ I.smallAgents B hn →
            C.owner g = (HeavyAlloc.ofBundle A hA.1).owner g)) ∧
        (∀ v ∈ I.smallAgents B hn,
          (I.doubledVal A v = I.minDoubledVal B hn + 1 ∨ v = i ∨ v = j) →
          I.PermissibleHeavy (I.minDoubledVal B hn + 1) (C.hdeg v)) ∧
        (∀ v ∈ I.smallAgents B hn,
          v ≠ i → v ≠ j → I.doubledVal A v ≠ I.minDoubledVal B hn + 1 →
          I.PermissibleHeavy (I.doubledVal A v) (C.hdeg v)) ∧
        ((I.doubledVal A i = I.minDoubledVal B hn ∧ I.doubledVal A j = I.minDoubledVal B hn) →
          ∃ k ∈ I.smallAgents B hn,
            I.doubledVal A k = I.minDoubledVal B hn + 2 ∧ 0 < I.ldeg A k) ∧
        ((I.doubledVal A i = I.minDoubledVal B hn + 2 ∧
          I.doubledVal A j = I.minDoubledVal B hn + 2) →
          ∃ k ∈ I.smallAgents B hn, I.doubledVal A k = I.minDoubledVal B hn) := by
  classical
  set twoX := I.minDoubledVal B hn
  set S := I.smallAgents B hn
  obtain ⟨k₁, hk₁S, hk₁_dv, hk₁_ld⟩ := hex_light1
  constructor
  · intro hsub
    -- Since `A` is suboptimal, `A_0` is nonempty by `lemma_easy_case_candidate`.
    have hex_A0 : ∃ k₀ ∈ S, I.doubledVal A k₀ = twoX := by
      by_contra hno; push Not at hno
      exact hsub (lemma_easy_case_candidate hH hB hA (Or.inl hno))
    obtain ⟨k₀, hk₀S, hk₀_dv⟩ := hex_A0
    obtain ⟨C, i, j, hij, hiS, hjS, hi_nh, hj_nh, hC_out, hC_half, _, _, hC_oth⟩ :=
      (lemma_parity_matching_fixed_k hH hB hA htwoX hk₀S hk₁S hk₀_dv hk₁_dv hk₁_ld).1 hsub
    exact ⟨C, i, j, hij, hiS, hjS, hi_nh, hj_nh, hC_out, hC_half, hC_oth,
      fun _ => ⟨k₁, hk₁S, hk₁_dv, hk₁_ld⟩, fun _ => ⟨k₀, hk₀S, hk₀_dv⟩⟩
  · -- `←` direction: holds verbatim even if `C.hdeg k₁ ∉ N_0` (Subcase 3b via symDiff path)!
    rintro ⟨C, i, j, hij, hiS, hjS, hi_nh, hj_nh, hC_out, hC_half, hC_oth, h00, h11⟩
    by_cases hsame : I.doubledVal A i = I.doubledVal A j
    · have hiR := hA.2.2 i hiS
      by_cases hi0 : I.doubledVal A i = twoX
      · -- Case `i, j ∈ A_0`!
        have hj0 : I.doubledVal A j = twoX := hsame.symm.trans hi0
        by_cases hex_k0 : ∃ k' ∈ S, I.doubledVal A k' = twoX + 2 ∧
          I.PermissibleHeavy twoX (C.hdeg k')
        · obtain ⟨k', hk'S, hk'2, hk'perm⟩ := hex_k0
          have hki : k' ≠ i := by intro h; subst h; omega
          have hkj : k' ≠ j := by intro h; subst h; omega
          obtain ⟨A', hA'cand, hA'half⟩ := recombine_from_parity_matching_fixed_k hA hij hiS hjS
            hi_nh hj_nh k' hk'S hki hkj C hC_out hC_half
            (fun _ => ⟨hk'perm, fun _ => hk'2, fun h => by omega⟩)
            (fun v hvS hvi hvj hvnh _ => hC_oth v hvS hvi hvj hvnh)
          exact (not_isNSWOptimal_iff_exists_candidate_halfCount_lt hH hB hA htwoX).2
            ⟨A', hA'cand, by omega⟩
        · -- Subcase 3b: every `v ∈ A_1` has `C.hdeg v ∉ N_0`, so `C.hdeg v * heavyDoubled = 2x+2`.
          -- In particular `I.hdeg A k₁ < C.hdeg k₁`; take a path in `C ⊕ HA` from `k₁` to some `u`
          -- with `C.hdeg u < I.hdeg A u`!
          push Not at hex_k0
          set HA := HeavyAlloc.ofBundle A hA.1
          have hodd : I.heavyDoubled % 2 = 1 := I.heavyDoubled_mod_two
          have hA1_Ctop : ∀ v ∈ S, I.doubledVal A v = twoX + 2 →
              C.hdeg v * I.heavyDoubled = twoX + 2 := by
            intro v hvS hv2
            have hvi : v ≠ i := by intro h; subst h; omega
            have hvj : v ≠ j := by intro h; subst h; omega
            have hperm := hC_oth v hvS hvi hvj (by omega)
            rw [hv2] at hperm
            obtain ⟨l, hl⟩ := I.permissibleHeavy_iff_exists_light.1 hperm
            have hnot0 := hex_k0 v hvS hv2
            have hgt : twoX < C.hdeg v * I.heavyDoubled := by
              by_contra hle
              exact hnot0 (I.permissibleHeavy_iff_exists_light.2 ⟨l - 1, by omega⟩)
            omega
          have hk1_lt : HA.hdeg k₁ < C.hdeg k₁ := by
            rw [HeavyAlloc.ofBundle_hdeg hA.1]
            have h1 : I.hdeg A k₁ * I.heavyDoubled ≤ twoX := by
              have hdv : I.doubledVal A k₁ = I.heavyDoubled * I.hdeg A k₁ + 2 * I.ldeg A k₁ := rfl
              rw [mul_comm]; omega
            have h2 := hA1_Ctop k₁ hk₁S hk₁_dv
            by_contra hge
            have hmul := Nat.mul_le_mul_right I.heavyDoubled (show C.hdeg k₁ ≤ I.hdeg A k₁ by omega)
            omega
          obtain ⟨u, C', hu_lt, hC'k, hC'u, hC'oth, _, horC⟩ :=
            exists_symDiff_path_of_gt C HA hk1_lt
          obtain ⟨HA', hsum_deg, _, horA, hkeep⟩ := symDiff_dual_heavyAlloc C HA C' horC
          have huS : u ∈ S := by
            by_contra hnotS
            have heq : C.hdeg u = HA.hdeg u := by
              simp only [HeavyAlloc.hdeg_eq_card]; congr 1; ext g
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hCu
                have hnotA : HA.owner g ∉ S := fun hA_in => hnotS (hCu ▸ (hC_out g).1.1 hA_in)
                exact (hC_out g).2 hnotA ▸ hCu
              · intro hAu
                exact ((hC_out g).2 (hAu.symm ▸ hnotS)).trans hAu
            omega
          have hC'_out (g : { g : Fin m // I.IsHeavyGood g }) :
              (HA.owner g ∈ S ↔ C'.owner g ∈ S) ∧ (HA.owner g ∉ S → C'.owner g = HA.owner g) := by
            rcases horC g with h1 | h1
            · rw [h1]; exact hC_out g
            · rw [h1]; exact ⟨Iff.rfl, fun _ => rfl⟩
          have hHA'_out (g : { g : Fin m // I.IsHeavyGood g }) :
              (HA.owner g ∈ S ↔ HA'.owner g ∈ S) ∧ (HA.owner g ∉ S → HA'.owner g = HA.owner g) := by
            rcases horA g with h1 | h1
            · rw [h1]; exact ⟨Iff.rfl, fun _ => rfl⟩
            · rw [h1]; exact hC_out g
          have huR := hA.2.2 u huS
          -- `u ∉ A_1` because every `v ∈ A_1` has `C.hdeg v * hd = twoX + 2 ≥ HA.hdeg v * hd`!
          have hu_not1 : I.doubledVal A u ≠ twoX + 2 := by
            intro hu2
            have hCtop := hA1_Ctop u huS hu2
            have hAle : I.hdeg A u * I.heavyDoubled ≤ twoX + 2 := by
              have hdv : I.doubledVal A u = I.heavyDoubled * I.hdeg A u + 2 * I.ldeg A u := rfl
              rw [mul_comm]; omega
            rw [HeavyAlloc.ofBundle_hdeg hA.1] at hu_lt
            have hmul := Nat.mul_le_mul_right I.heavyDoubled (show C.hdeg u + 1 ≤
              I.hdeg A u by omega)
            rw [Nat.add_mul, one_mul] at hmul
            have : 1 ≤ I.heavyDoubled := I.heavyDoubled_pos
            omega
          by_cases hu0 : I.doubledVal A u = twoX
          · -- `u ∈ A_0` and `k₁ ∈ A_1`: flip onto `HA'` to move BOTH `u` and `k₁` to `twoX + 1`!
            have hHA'k : HA'.hdeg k₁ = I.hdeg A k₁ + 1 := by
              have h1 := hsum_deg k₁
              have hha : HA.hdeg k₁ = I.hdeg A k₁ := HeavyAlloc.ofBundle_hdeg hA.1 k₁
              omega
            have hHA'u : HA'.hdeg u + 1 = I.hdeg A u := by
              have h1 := hsum_deg u
              have hha : HA.hdeg u = I.hdeg A u := HeavyAlloc.ofBundle_hdeg hA.1 u
              omega
            have hHA'oth (v : Fin n) (hvk : v ≠ k₁) (hvu : v ≠ u) : HA'.hdeg v = I.hdeg A v := by
              have h1 := hsum_deg v; have h2 := hC'oth v hvk hvu
              have hha : HA.hdeg v = I.hdeg A v := HeavyAlloc.ofBundle_hdeg hA.1 v
              omega
            have hku : k₁ ≠ u := by intro h; subst h; omega
            let t : Fin n → ℕ := fun v => if v = k₁ ∨ v = u then twoX + 1 else I.doubledVal A v
            have ht_sum : ∑ v ∈ S, t v = ∑ v ∈ S, I.doubledVal A v := by
              have hu_in : u ∈ S.erase k₁ := Finset.mem_erase.2 ⟨hku.symm, huS⟩
              have hexp (f : Fin n → ℕ) :
                  ∑ v ∈ S, f v = f k₁ + f u + ∑ v ∈ (S.erase k₁).erase u, f v := by
                rw [← Finset.add_sum_erase S f hk₁S,
                  ← Finset.add_sum_erase (S.erase k₁) f hu_in]; omega
              rw [hexp t, hexp (I.doubledVal A)]
              have hrest : ∑ v ∈ (S.erase k₁).erase u, t v =
                  ∑ v ∈ (S.erase k₁).erase u, I.doubledVal A v :=
                Finset.sum_congr rfl fun v hv => by
                  have hvu := (Finset.mem_erase.1 hv).1
                  have hvk := (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).1
                  simp [t, hvk, hvu]
              rw [hrest]; simp only [t, true_or, or_true, ↓reduceIte]; omega
            have ht_feas : ∀ v ∈ S, I.heavyDoubled * HA'.hdeg v ≤ t v ∧
                (t v - I.heavyDoubled * HA'.hdeg v) % 2 = 0 := by
              intro v hv
              have hhd_def : I.heavyDoubled = 2 * I.q + 1 := rfl
              by_cases hvk : v = k₁
              · rw [hvk]; simp only [t, true_or, ↓reduceIte, hHA'k, mul_add, mul_one]
                have h1 : I.doubledVal A k₁ = I.heavyDoubled * I.hdeg A k₁ + 2 * I.ldeg A k₁ := rfl
                have htop := hA1_Ctop k₁ hk₁S hk₁_dv
                have hle : I.hdeg A k₁ + 1 ≤ C.hdeg k₁ := by
                  rw [HeavyAlloc.ofBundle_hdeg hA.1] at hk1_lt; omega
                have hmul : (I.hdeg A k₁ + 1) * I.heavyDoubled ≤ twoX + 2 := by
                  rw [← htop]; exact Nat.mul_le_mul_right _ hle
                have hmul_mod : (I.heavyDoubled * (I.hdeg A k₁ + 1)) % 2 =
                    (I.hdeg A k₁ + 1) % 2 := by
                  rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod]
                have hA_mod : (I.heavyDoubled * I.hdeg A k₁) % 2 = I.hdeg A k₁ % 2 := by
                  rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod]
                rw [mul_comm] at hmul
                rw [mul_add, mul_one] at hmul hmul_mod
                clear h00 h11; omega
              · by_cases hvu : v = u
                · rw [hvu]; simp only [t, or_true, ↓reduceIte]
                  have h1 : I.doubledVal A u = I.heavyDoubled * I.hdeg A u + 2 * I.ldeg A u := rfl
                  have h2 : I.heavyDoubled * HA'.hdeg u + I.heavyDoubled =
                    I.heavyDoubled * I.hdeg A u := by
                    rw [← hHA'u, mul_add, mul_one]
                  omega
                · simp only [t, hvk, hvu, or_self, ↓reduceIte, hHA'oth v hvk hvu]
                  have h1 : I.doubledVal A v = I.heavyDoubled * I.hdeg A v + 2 * I.ldeg A v := rfl
                  omega
            obtain ⟨A', hA'hr, hA'out, _, _, hA'dv⟩ :=
              recombine_on_subset hA.1 HA' (fun g => (hHA'_out g).2) (fun g h => (hHA'_out g).1.1 h)
                t ht_sum ht_feas
            have hA'cand : I.IsSmallBundleCandidate B hn A' := by
              refine ⟨hA'hr, fun v hvL => ?_, fun v hvS => ?_⟩
              · have hvnot : v ∉ S := by
                  have hgt := I.mem_largeAgents.1 hvL
                  rw [I.mem_smallAgents]; omega
                rw [hA'out v hvnot, hA.2.1 v hvL]
              · rw [hA'dv v hvS]; dsimp only [t]; split_ifs <;> [omega; exact hA.2.2 v hvS]
            have hhalf_lt : I.halfCount B hn A < I.halfCount B hn A' := by
              refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun v hv => ?_).2
                ⟨k₁, Finset.mem_filter.2 ⟨hk₁S, by rw [hA'dv k₁ hk₁S]; simp [t, twoX]⟩,
                  fun hm => by have := (Finset.mem_filter.1 hm).2; omega⟩)
              have hvS := (Finset.mem_filter.1 hv).1; have hvd := (Finset.mem_filter.1 hv).2
              have hvk : v ≠ k₁ := by intro h; subst h; omega
              have hvu : v ≠ u := by intro h; subst h; omega
              exact Finset.mem_filter.2 ⟨hvS, by rw [hA'dv v hvS]; simp [t, hvk, hvu, hvd]⟩
            exact (not_isNSWOptimal_iff_exists_candidate_halfCount_lt hH hB hA htwoX).2
              ⟨A', hA'cand, hhalf_lt⟩
          · -- `u ∈ A_{1/2}`: use `C'` with `w_i = w_j = w_{k₁} = twoX + 1`, `w_u = twoX`!
            have hu_half : I.doubledVal A u = twoX + 1 := by omega
            have hui : u ≠ i := by intro h; subst h; omega
            have huj : u ≠ j := by intro h; subst h; omega
            have huk : u ≠ k₁ := by intro h; subst h; omega
            have hki : k₁ ≠ i := by intro h; subst h; omega
            have hkj : k₁ ≠ j := by intro h; subst h; omega
            let t : Fin n → ℕ := fun v =>
              if v = i ∨ v = j ∨ v = k₁ then twoX + 1
              else if v = u then twoX
              else I.doubledVal A v
            have ht_sum : ∑ v ∈ S, t v = ∑ v ∈ S, I.doubledVal A v := by
              have hj_in : j ∈ S.erase i := Finset.mem_erase.2 ⟨hij.symm, hjS⟩
              have hk_in : k₁ ∈ (S.erase i).erase j :=
                Finset.mem_erase.2 ⟨hkj, Finset.mem_erase.2 ⟨hki, hk₁S⟩⟩
              have hu_in : u ∈ ((S.erase i).erase j).erase k₁ :=
                Finset.mem_erase.2 ⟨huk, Finset.mem_erase.2 ⟨huj, Finset.mem_erase.2 ⟨hui, huS⟩⟩⟩
              have hexp (f : Fin n → ℕ) : ∑ v ∈ S, f v =
                  f i + f j + f k₁ + f u + ∑ v ∈ (((S.erase i).erase j).erase k₁).erase u, f v := by
                rw [← Finset.add_sum_erase S f hiS, ← Finset.add_sum_erase (S.erase i) f hj_in,
                  ← Finset.add_sum_erase ((S.erase i).erase j) f hk_in,
                  ← Finset.add_sum_erase (((S.erase i).erase j).erase k₁) f hu_in]; omega
              rw [hexp t, hexp (I.doubledVal A)]
              have hrest : ∑ v ∈ (((S.erase i).erase j).erase k₁).erase u, t v =
                  ∑ v ∈ (((S.erase i).erase j).erase k₁).erase u, I.doubledVal A v :=
                Finset.sum_congr rfl fun v hv => by
                  have hvu := (Finset.mem_erase.1 hv).1
                  have hvk := (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).1
                  have hvj :=
                    (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).2).1
                  have hvi :=
                    (Finset.mem_erase.1
                      (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).2).2).1
                  simp [t, hvi, hvj, hvk, hvu]
              rw [hrest]; simp only [t, true_or, or_true, hui, huj, huk, or_self, ↓reduceIte]; omega
            have ht_feas : ∀ v ∈ S, I.heavyDoubled * C'.hdeg v ≤ t v ∧
                (t v - I.heavyDoubled * C'.hdeg v) % 2 = 0 := by
              intro v hv
              have hperm_to (w : Fin n) (twoW : ℕ) (hp : I.PermissibleHeavy twoW (C'.hdeg w)) :
                  I.heavyDoubled * C'.hdeg w ≤ twoW ∧
                    (twoW - I.heavyDoubled * C'.hdeg w) % 2 = 0 := by
                obtain ⟨l, hl⟩ := I.permissibleHeavy_iff_exists_light.1 hp
                rw [mul_comm] at hl; exact ⟨by omega, by omega⟩
              have hhd_def : I.heavyDoubled = 2 * I.q + 1 := rfl
              by_cases hvk : v = k₁
              · rw [hvk]; simp only [t, or_true, ↓reduceIte]
                have htop := hA1_Ctop k₁ hk₁S hk₁_dv
                have h1 : I.heavyDoubled * C'.hdeg k₁ + I.heavyDoubled = twoX + 2 := by
                  rw [← htop, mul_comm (C.hdeg k₁), ← hC'k, mul_add, mul_one]
                omega
              · by_cases hvu : v = u
                · rw [hvu]; simp only [t, hui, huj, huk, or_self, ↓reduceIte]
                  have hAle : I.hdeg A u * I.heavyDoubled ≤ twoX + 1 := by
                    have hdv : I.doubledVal A u = I.heavyDoubled * I.hdeg A u + 2 * I.ldeg A u :=
                      rfl
                    rw [mul_comm]; omega
                  have hCle : C'.hdeg u ≤ I.hdeg A u := by
                    rw [HeavyAlloc.ofBundle_hdeg hA.1] at hu_lt; omega
                  have hmul : C'.hdeg u * I.heavyDoubled ≤ twoX + 1 :=
                    le_trans (Nat.mul_le_mul_right _ hCle) hAle
                  obtain ⟨lu, hlu⟩ :=
                    I.permissibleHeavy_iff_exists_light.1 (hC_half u huS (Or.inl hu_half))
                  have hmod : (C'.hdeg u * I.heavyDoubled) % 2 = C'.hdeg u % 2 := by
                    rw [Nat.mul_mod, hodd, mul_one, Nat.mod_mod]
                  have hmodC : (C.hdeg u * I.heavyDoubled) % 2 = C.hdeg u % 2 := by
                    rw [Nat.mul_mod, hodd, mul_one, Nat.mod_mod]
                  rw [mul_comm]; omega
                · have hCeq : C'.hdeg v = C.hdeg v := hC'oth v hvk hvu
                  by_cases hvij : v = i ∨ v = j
                  · rcases hvij with hvi | hvj
                    · rw [hvi]; simp only [t, true_or, ↓reduceIte]
                      exact hperm_to i _ ((hvi ▸ hCeq).symm ▸ hC_half i hiS (Or.inr (Or.inl rfl)))
                    · rw [hvj]; simp only [t, true_or, or_true, ↓reduceIte]
                      exact hperm_to j _ ((hvj ▸ hCeq).symm ▸ hC_half j hjS (Or.inr (Or.inr rfl)))
                  · push Not at hvij
                    simp only [t, hvij.1, hvij.2, hvk, hvu, or_self, ↓reduceIte]
                    by_cases hvh : I.doubledVal A v = twoX + 1
                    · rw [hvh]; exact hperm_to v _ (hCeq.symm ▸ hC_half v hv (Or.inl hvh))
                    · exact hperm_to v _ (hCeq.symm ▸ hC_oth v hv hvij.1 hvij.2 hvh)
            obtain ⟨A', hA'hr, hA'out, _, _, hA'dv⟩ :=
              recombine_on_subset hA.1 C' (fun g => (hC'_out g).2) (fun g h => (hC'_out g).1.1 h) t
                ht_sum ht_feas
            have hA'cand : I.IsSmallBundleCandidate B hn A' := by
              refine ⟨hA'hr, fun v hvL => ?_, fun v hvS => ?_⟩
              · have hvnot : v ∉ S := by
                  have hgt := I.mem_largeAgents.1 hvL
                  rw [I.mem_smallAgents]; omega
                rw [hA'out v hvnot, hA.2.1 v hvL]
              · rw [hA'dv v hvS]; dsimp only [t]; split_ifs <;> [omega; omega; exact hA.2.2 v hvS]
            have hhalf_lt : I.halfCount B hn A < I.halfCount B hn A' := by
              have hset : S.filter (fun v => I.doubledVal A' v = twoX + 1) =
                  insert i (insert j (insert k₁
                    ((S.filter fun v => I.doubledVal A v = twoX + 1).erase u))) := by
                ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro ⟨hvS, hvd⟩
                  rw [hA'dv v hvS] at hvd
                  by_cases hvi : v = i
                  · exact Or.inl hvi
                  · by_cases hvj : v = j
                    · exact Or.inr (Or.inl hvj)
                    · by_cases hvk : v = k₁
                      · exact Or.inr (Or.inr (Or.inl hvk))
                      · by_cases hvu : v = u
                        · simp only [hvu, t, hui, huj, huk, or_self, ↓reduceIte] at hvd; omega
                        · simp only [t, hvi, hvj, hvk, hvu, or_self, ↓reduceIte] at hvd
                          exact Or.inr (Or.inr (Or.inr ⟨hvu, hvS, hvd⟩))
                · rintro (rfl | rfl | rfl | ⟨hvu, hvS, hvd⟩)
                  · exact ⟨hiS, by rw [hA'dv _ hiS]; simp [t]⟩
                  · exact ⟨hjS, by rw [hA'dv _ hjS]; simp [t]⟩
                  · exact ⟨hk₁S, by rw [hA'dv _ hk₁S]; simp [t]⟩
                  · have hvi : v ≠ i := fun h => hi_nh (h ▸ hvd)
                    have hvj : v ≠ j := fun h => hj_nh (h ▸ hvd)
                    have hvk : v ≠ k₁ := by intro h; subst h; omega
                    exact ⟨hvS, by rw [hA'dv v hvS]; simp [t, hvi, hvj, hvk, hvu, hvd]⟩
              have hi_not : i ∉ insert j (insert k₁
                  ((S.filter fun v => I.doubledVal A v = twoX + 1).erase u)) := by
                simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_filter]
                exact fun h => h.elim hij (fun h => h.elim hki.symm (fun h => hi_nh h.2.2))
              have hj_not : j ∉ insert k₁
                  ((S.filter fun v => I.doubledVal A v = twoX + 1).erase u) := by
                simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_filter]
                exact fun h => h.elim hkj.symm (fun h => hj_nh h.2.2)
              have hk_not : k₁ ∉ (S.filter fun v => I.doubledVal A v = twoX + 1).erase u := by
                simp only [Finset.mem_erase, Finset.mem_filter]; omega
              have hu_mem : u ∈ S.filter fun v => I.doubledVal A v = twoX + 1 :=
                Finset.mem_filter.2 ⟨huS, hu_half⟩
              change (S.filter fun v => I.doubledVal A v = twoX + 1).card <
                (S.filter fun v => I.doubledVal A' v = twoX + 1).card
              rw [hset, Finset.card_insert_of_notMem hi_not, Finset.card_insert_of_notMem hj_not,
                Finset.card_insert_of_notMem hk_not, Finset.card_erase_of_mem hu_mem]
              have : 0 < (S.filter fun v => I.doubledVal A v = twoX + 1).card :=
                Finset.card_pos.2 ⟨u, hu_mem⟩
              omega
            exact (not_isNSWOptimal_iff_exists_candidate_halfCount_lt hH hB hA htwoX).2
              ⟨A', hA'cand, hhalf_lt⟩
      · -- Case `i, j ∈ A_1`: by `h11`, `∃ k₀ ∈ A_0`, and `C.hdeg k₀ ∈ N_0` ALREADY!
        have hiR' : twoX ≤ I.doubledVal A i ∧ I.doubledVal A i ≤ twoX + 2 := hiR
        have hi2 : I.doubledVal A i = twoX + 2 := by clear h00 h11; omega
        have hj2 : I.doubledVal A j = twoX + 2 := hsame.symm.trans hi2
        obtain ⟨k₀, hk₀S, hk₀_dv⟩ := h11 ⟨hi2, hj2⟩
        have hk₀_dv' : I.doubledVal A k₀ = twoX := hk₀_dv
        have hki : k₀ ≠ i := by intro h; subst h; clear h00 h11; omega
        have hkj : k₀ ≠ j := by intro h; subst h; clear h00 h11; omega
        have hk₀_perm : I.PermissibleHeavy twoX (C.hdeg k₀) :=
          hk₀_dv' ▸ hC_oth k₀ hk₀S hki hkj (by clear h00 h11; omega)
        obtain ⟨A', hA'cand, hA'half⟩ := recombine_from_parity_matching_fixed_k hA hij hiS hjS
          hi_nh hj_nh k₀ hk₀S hki hkj C hC_out hC_half
          (fun _ => ⟨hk₀_perm, fun h => by clear h00 h11; omega, fun _ => hk₀_dv'⟩)
          (fun v hvS hvi hvj hvnh _ => hC_oth v hvS hvi hvj hvnh)
        exact (not_isNSWOptimal_iff_exists_candidate_halfCount_lt hH hB hA htwoX).2
          ⟨A', hA'cand, by clear h00 h11; omega⟩
    · -- Mixed case (`i ∈ A_0, j ∈ A_1` or vice versa): use `lemma_parity_matching_fixed_k`.
      have hiR : twoX ≤ I.doubledVal A i ∧ I.doubledVal A i ≤ twoX + 2 := hA.2.2 i hiS
      have hjR : twoX ≤ I.doubledVal A j ∧ I.doubledVal A j ≤ twoX + 2 := hA.2.2 j hjS
      have hex_A0 : ∃ k₀ ∈ S, I.doubledVal A k₀ = twoX := by
        by_cases hi0 : I.doubledVal A i = twoX
        · exact ⟨i, hiS, hi0⟩
        · exact ⟨j, hjS, by clear h00 h11; omega⟩
      obtain ⟨k₀, hk₀S, hk₀_dv⟩ := hex_A0
      exact (lemma_parity_matching_fixed_k hH hB hA htwoX hk₀S hk₁S hk₀_dv hk₁_dv hk₁_ld).2
        ⟨C, i, j, hij, hiS, hjS, hi_nh, hj_nh, hC_out, hC_half,
          fun ⟨h1, h2⟩ => absurd (h1.trans h2.symm) hsame,
          fun ⟨h1, h2⟩ => absurd (h1.trans h2.symm) hsame,
          hC_oth⟩

end ParityReduction

end

end Papers.arxiv_2411_06924
