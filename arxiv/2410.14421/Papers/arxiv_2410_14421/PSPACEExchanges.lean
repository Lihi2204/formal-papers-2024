module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish Chandramouleeswaran, Prajakta
   Nimbhorkar, Nidhi Rathi, "Fair Division in a Variable Setting", arXiv:2410.14421,
   https://arxiv.org/abs/2410.14421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14421.Section5Reduction
public import Papers.arxiv_2410_14421.PMRHardness
public import Papers.arxiv_2410_14421.PSPACEMembership
import Mathlib.Data.List.GetD

/-!
# Section 5 PSPACE-Completeness of `EF1-Restoration` with Transfers and Exchanges

This module proves the exact correctness of the Section 5 reduction (`pmrToEF1`,
`main.tex:568-661`) from Perfect Matching Reconfiguration (`PMRLang`) to `EF1-Restoration` with
transfers and exchanges (`EF1RestorationExchangeLang`), yielding Theorem 5.1 (`thm_pspace`)
unconditionally under standard Lean axioms.

## Main definitions

* `IsMatchingAlloc`: exact correspondence between a perfect matching `m` of `I : PMRInstance` and
  an allocation of `buildSection5Inst I` (`A_0 = ∅`, `A_{1+i} = {a_i, ā_i, b_{m(i)}}`,
  `A_{n+1} = {r₁, r₂}`, `A_{n+2} = {r₃, r₄}`).
* `sec5CounterexPMR`: 2-vertex bipartite `PMR` witness demonstrating that the Section 5 instance
  admits an additional (unreachable) envy-free / EF1 allocation beyond the target matching
  allocation `Z` (`main.tex:643`).

## Main results

* `section5_no_valid_transfer`: from any non-target matching allocation of `buildSection5Inst I`,
  no single-item transfer preserves near-EF1 (`main.tex:645`).
* `pmrStep_to_validOperation` & `validOperation_from_matching`: exact 1-to-1 correspondence between
  `PMR` 4-cycle flips and valid near-EF1 operations from non-target matching allocations
  (`main.tex:646-656`).
* `section5_alternative_ef1_allocation`: compiling witness that the Section 5 instance has a second
  envy-free / EF1 allocation distinct from `Z` (clarifying `main.tex:643` to unique *reachable*
  EF1).
* `mem_pmrToEF1_iff`: exact yes/no equivalence `I ∈ PMRLang ↔ pmrToEF1 I ∈
  EF1RestorationExchangeLang`.
* `thm_pspace`: `PSPACEComplete encMonotoneBinaryInstance EF1RestorationExchangeLang` (Theorem 5.1).
-/

public section

namespace Papers.arxiv_2410_14421

open Cslib.GameTheory.FairDivision.Indivisible
open Cslib.Complexity
open _root_.Turing.MultiTapeTM

/-! ### Fixed NO-Instance Proof (`noEF1ExchangeInst_not_mem`) -/

/-- `noEF1ExchangeInst` is not in `EF1RestorationExchangeLang`: it starts near-EF1 and not EF1,
and has neither a valid transfer nor a valid exchange. -/
theorem noEF1ExchangeInst_not_mem : noEF1ExchangeInst ∉ EF1RestorationExchangeLang := by
  rintro ⟨hu, hInit, _, _, B, hReach, hEF1⟩
  let A₀ := noEF1ExchangeInst.ownerToAlloc noEF1ExchangeInst.initial hInit
  have hNoStep : ∀ Y, ¬ IsValidOperation noEF1ExchangeInst.valuation
      ⟨noEF1ExchangeInst.unhappy, hu⟩ A₀ Y := by
    intro Y hStep
    have hCompY : Y.IsComplete := by
      rcases hStep.2.1 with hTr | hEx
      · exact hTr.isComplete (noEF1ExchangeInst.ownerToAlloc_isComplete _ hInit)
      · exact hEx.isComplete (noEF1ExchangeInst.ownerToAlloc_isComplete _ hInit)
    let o' := noEF1ExchangeInst.allocToOwner Y hCompY
    have ho'V := noEF1ExchangeInst.allocToOwner_valid Y hCompY
    have hLen' : o'.length = 6 := ho'V.1
    have hCheck : noEF1ExchangeInst.checkValidOperation noEF1ExchangeInst.initial o' = true := by
      rw [noEF1ExchangeInst.checkValidOperation_eq_true_iff hu]
      refine ⟨hInit, ho'V, ?_⟩
      rw [noEF1ExchangeInst.ownerToAlloc_allocToOwner]
      exact hStep
    simp only [MonotoneBinaryInstance.checkValidOperation_eq, Bool.and_eq_true,
      Bool.or_eq_true] at hCheck
    have hNear : noEF1ExchangeInst.checkIsNearEF1 o' 0 = true := hCheck.2
    rcases hCheck.1.1 with hSingle | hExch
    · have hAllTr : ∀ (idx : Fin 6) (v : Fin 4),
          v.val ≠ noEF1ExchangeInst.initial[idx.val] →
          noEF1ExchangeInst.checkIsNearEF1
            (noEF1ExchangeInst.initial.set idx.val v.val) 0 = false := by
        decide
      obtain ⟨_, _, a, b, g, hg, hab, hEqY⟩ :=
        (noEF1ExchangeInst.checkSingleTransfer_eq_true_iff _ _).1 hSingle
      have ho'_eq : o' = noEF1ExchangeInst.initial.set g.val b.val := by
        refine List.ext_getElem (by rw [List.length_set, noEF1ExchangeInst_initial_length, hLen'])
          fun idx h1 h2 => ?_
        have hidx : idx < noEF1ExchangeInst.numItems := by
          rw [noEF1ExchangeInst_numItems]; omega
        let xf : Fin noEF1ExchangeInst.numItems := ⟨idx, hidx⟩
        let cur : Fin noEF1ExchangeInst.numAgents := ⟨o'[idx], ho'V.2 _ (List.getElem_mem h1)⟩
        have hmem : xf ∈ (A₀.transferGood a b g hg).bundle cur := by
          rw [← hEqY]; exact (noEF1ExchangeInst.mem_ownerToAlloc_iff o' ho'V cur xf).2 rfl
        by_cases hgx : idx = g.val
        · subst hgx; rw [List.getElem_set_self]
          have hgTgt : xf ∈ (A₀.transferGood a b g hg).bundle b := by
            have : xf = g := Fin.ext rfl
            rw [this, BundleAllocation.transferGood_bundle_target]; exact Finset.mem_insert_self _ _
          exact congrArg Fin.val ((A₀.transferGood a b g hg).eq_of_mem_bundle hmem hgTgt)
        · rw [List.getElem_set_ne (Ne.symm hgx)]
          let orig : Fin noEF1ExchangeInst.numAgents :=
            ⟨noEF1ExchangeInst.initial[idx], hInit.2 _ (List.getElem_mem hidx)⟩
          have horig : xf ∈ A₀.bundle orig :=
            (noEF1ExchangeInst.mem_ownerToAlloc_iff _ hInit orig xf).2 rfl
          have horig2 : xf ∈ (A₀.transferGood a b g hg).bundle orig := by
            rcases eq_or_ne orig b with rfl | hob
            · rw [BundleAllocation.transferGood_bundle_target]; exact Finset.mem_insert_of_mem horig
            · rcases eq_or_ne orig a with rfl | hoa
              · rw [BundleAllocation.transferGood_bundle_source _ _ hg hab]
                exact Finset.mem_sdiff.2 ⟨horig, by simp [Fin.ext_iff, xf, hgx]⟩
              · rw [BundleAllocation.transferGood_bundle_other _ _ hg hob hoa]; exact horig
          exact congrArg Fin.val ((A₀.transferGood a b g hg).eq_of_mem_bundle hmem horig2)
      have hba : b.val ≠ noEF1ExchangeInst.initial[g.val] := by
        have haEq := (noEF1ExchangeInst.mem_ownerToAlloc_iff _ hInit a g).1 hg
        intro hEq; exact hab (Fin.ext (haEq.symm.trans hEq.symm))
      rw [ho'_eq, hAllTr ⟨g.val, g.isLt⟩ ⟨b.val, b.isLt⟩ hba] at hNear
      exact Bool.noConfusion hNear
    · have hAllEx : ∀ (x1 x2 : Fin 6),
          noEF1ExchangeInst.initial[x1.val] ≠ noEF1ExchangeInst.initial[x2.val] →
          noEF1ExchangeInst.checkIsNearEF1
            ((noEF1ExchangeInst.initial.set x1.val noEF1ExchangeInst.initial[x2.val]).set
              x2.val noEF1ExchangeInst.initial[x1.val]) 0 = false := by
        decide
      simp only [MonotoneBinaryInstance.checkSingleExchange_eq, Bool.and_eq_true, List.any_eq_true,
        List.mem_range, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hExch
      obtain ⟨_, g1, hg1, g2, hg2, ⟨⟨⟨hdiff, hsw1⟩, hsw2⟩, hrest⟩⟩ := hExch
      have hL0 : noEF1ExchangeInst.initial.length = 6 := rfl
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hdiff
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hsw1
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hsw2
      have ho'_eq : o' =
          (noEF1ExchangeInst.initial.set g1 noEF1ExchangeInst.initial[g2]).set
            g2 noEF1ExchangeInst.initial[g1] := by
        refine List.ext_getElem (by simp [hLen', hL0]) fun idx h1 h2 => ?_
        by_cases hx2 : idx = g2
        · subst hx2; rw [List.getElem_set_self, hsw2]
        · rw [List.getElem_set_ne (Ne.symm hx2)]
          by_cases hx1 : idx = g1
          · subst hx1; rw [List.getElem_set_self, hsw1]
          · rw [List.getElem_set_ne (Ne.symm hx1)]
            rcases hrest idx (by omega) with (h | h) | h
            · exact absurd h hx1
            · exact absurd h hx2
            · rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ (by omega)] at h
      rw [ho'_eq, hAllEx ⟨g1, hg1⟩ ⟨g2, hg2⟩ hdiff] at hNear
      exact Bool.noConfusion hNear
  have hEqB : B = A₀ := by
    cases hReach using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ => exact absurd hstep (hNoStep _)
  subst hEqB
  have hEF1Check : noEF1ExchangeInst.checkIsEF1 noEF1ExchangeInst.initial = true :=
    (noEF1ExchangeInst.checkIsEF1_eq_true_iff _ hInit).2 hEF1
  have hFalse : noEF1ExchangeInst.checkIsEF1 noEF1ExchangeInst.initial = false := by decide
  rw [hFalse] at hEF1Check
  exact Bool.noConfusion hEF1Check

/-! ### Private Agent/Item Indexing Helpers and Exact Valuation Characterizations -/

private abbrev ag0 (I : PMRInstance) : Fin (buildSection5Inst I).numAgents :=
  ⟨0, by rw [buildSection5Inst_numAgents]; omega⟩

private abbrev agM (I : PMRInstance) (i : ℕ) (hi : i < I.initial.length) :
    Fin (buildSection5Inst I).numAgents :=
  ⟨1 + i, by rw [buildSection5Inst_numAgents]; omega⟩

private abbrev agR1 (I : PMRInstance) : Fin (buildSection5Inst I).numAgents :=
  ⟨I.initial.length + 1, by rw [buildSection5Inst_numAgents]; omega⟩

private abbrev agR2 (I : PMRInstance) : Fin (buildSection5Inst I).numAgents :=
  ⟨I.initial.length + 2, by rw [buildSection5Inst_numAgents]; omega⟩

private abbrev itA (I : PMRInstance) (i : ℕ) (hi : i < I.initial.length) :
    Fin (buildSection5Inst I).numItems :=
  ⟨3 * i, by rw [buildSection5Inst_numItems]; omega⟩

private abbrev itAB (I : PMRInstance) (i : ℕ) (hi : i < I.initial.length) :
    Fin (buildSection5Inst I).numItems :=
  ⟨3 * i + 1, by rw [buildSection5Inst_numItems]; omega⟩

private abbrev itB (I : PMRInstance) (j : ℕ) (hj : j < I.initial.length) :
    Fin (buildSection5Inst I).numItems :=
  ⟨3 * j + 2, by rw [buildSection5Inst_numItems]; omega⟩

private abbrev itR1 (I : PMRInstance) : Fin (buildSection5Inst I).numItems :=
  ⟨3 * I.initial.length, by rw [buildSection5Inst_numItems]; omega⟩

private abbrev itR2 (I : PMRInstance) : Fin (buildSection5Inst I).numItems :=
  ⟨3 * I.initial.length + 1, by rw [buildSection5Inst_numItems]; omega⟩

private abbrev itR3 (I : PMRInstance) : Fin (buildSection5Inst I).numItems :=
  ⟨3 * I.initial.length + 2, by rw [buildSection5Inst_numItems]; omega⟩

private abbrev itR4 (I : PMRInstance) : Fin (buildSection5Inst I).numItems :=
  ⟨3 * I.initial.length + 3, by rw [buildSection5Inst_numItems]; omega⟩

private theorem agent_cases (I : PMRInstance) (a : Fin (buildSection5Inst I).numAgents) :
    a = ag0 I ∨
      (∃ (i : ℕ) (hi : i < I.initial.length), a = agM I i hi) ∨
      a = agR1 I ∨ a = agR2 I := by
  have ha := a.isLt
  have hN := buildSection5Inst_numAgents I
  by_cases h0 : a.val = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases hlt : a.val < I.initial.length + 1
    · exact Or.inr (Or.inl ⟨a.val - 1, by omega, Fin.ext (by dsimp only; omega)⟩)
    · by_cases hr1 : a.val = I.initial.length + 1
      · exact Or.inr (Or.inr (Or.inl (Fin.ext hr1)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext (by dsimp only; omega))))

private theorem not_ef1Envies_of_val_eq_one (J : MonotoneBinaryInstance)
    (A : BundleAllocation J.numAgents J.numItems) (u v : Fin J.numAgents)
    (h1 : J.valuation.val u (A.bundle u) = 1) : ¬ EF1Envies J.valuation A u v := by
  rintro ⟨⟨g, hg⟩, hlt⟩
  have hlt' := hlt g hg
  rw [h1] at hlt'
  rcases J.valuation_zero_or_one u (A.bundle v \ {g}) with h0 | h1' <;> omega

private theorem buildSection5Inst_gen0 (I : PMRInstance) :
    (buildSection5Inst I).generators[(ag0 I).val] = sec5Gen0 I := by
  let pre := sec5Gen0 I :: (List.range I.initial.length).map (sec5GenAgent I)
  have hpre : pre.length = I.initial.length + 1 := by simp [pre]
  change (pre ++ [sec5GenReserve1 I, sec5GenReserve2 I.initial.length])[0]'(by simp [pre]) = _
  rw [List.getElem_append_left (by omega)]
  rfl

private theorem buildSection5Inst_genAgent (I : PMRInstance) (i : ℕ) (hi : i < I.initial.length) :
    (buildSection5Inst I).generators[(agM I i hi).val] = sec5GenAgent I i := by
  let pre := sec5Gen0 I :: (List.range I.initial.length).map (sec5GenAgent I)
  have hpre : pre.length = I.initial.length + 1 := by simp [pre]
  change (pre ++ [sec5GenReserve1 I, sec5GenReserve2 I.initial.length])[1 + i]'(by
    simp [pre]; omega) = _
  rw [List.getElem_append_left (by omega)]
  have h1i : 1 + i = i + 1 := by omega
  simp only [pre, h1i, List.getElem_cons_succ, List.getElem_map, List.getElem_range]

private theorem buildSection5Inst_genR1 (I : PMRInstance) :
    (buildSection5Inst I).generators[(agR1 I).val] = sec5GenReserve1 I := by
  let pre := sec5Gen0 I :: (List.range I.initial.length).map (sec5GenAgent I)
  have hpre : pre.length = I.initial.length + 1 := by simp [pre]
  change (pre ++ [sec5GenReserve1 I, sec5GenReserve2 I.initial.length])[I.initial.length + 1]'(by
    simp [pre]) = _
  rw [List.getElem_append_right (by omega)]
  simp [hpre]

private theorem buildSection5Inst_genR2 (I : PMRInstance) :
    (buildSection5Inst I).generators[(agR2 I).val] = sec5GenReserve2 I.initial.length := by
  let pre := sec5Gen0 I :: (List.range I.initial.length).map (sec5GenAgent I)
  have hpre : pre.length = I.initial.length + 1 := by simp [pre]
  change (pre ++ [sec5GenReserve1 I, sec5GenReserve2 I.initial.length])[I.initial.length + 2]'(by
    simp [pre]) = _
  rw [List.getElem_append_right (by omega)]
  have hsub : I.initial.length + 2 - pre.length = 1 := by omega
  simp [hsub]

private theorem sec5_val_agent0_iff (I : PMRInstance)
    (S : Finset (Fin (buildSection5Inst I).numItems)) :
    (buildSection5Inst I).valuation.val (ag0 I) S = 1 ↔
      (∃ (i : ℕ) (hi : i < I.initial.length) (j : ℕ) (hj : j < I.initial.length),
        itA I i hi ∈ S ∧ itAB I i hi ∈ S ∧ itB I j hj ∈ S) ∨
      (∃ (i : ℕ) (hi : i < I.initial.length) (j : ℕ) (hj : j < I.initial.length),
        j ≠ I.target.getD i 0 ∧
          ((itA I i hi ∈ S ∧ itAB I i hi ∈ S) ∨
           (itA I i hi ∈ S ∧ itB I j hj ∈ S) ∨
           (itAB I i hi ∈ S ∧ itB I j hj ∈ S))) := by
  rw [MonotoneBinaryInstance.val_eq_one_iff, buildSection5Inst_gen0]
  constructor
  · rintro ⟨G, hG, _, hall⟩
    rw [mem_sec5Gen0_iff] at hG
    rcases hG with ⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, hjt, rfl | rfl | rfl⟩
    · left
      obtain ⟨_, h1⟩ := hall (3 * i) (by simp)
      obtain ⟨_, h2⟩ := hall (3 * i + 1) (by simp)
      obtain ⟨_, h3⟩ := hall (3 * j + 2) (by simp)
      exact ⟨i, hi, j, hj, h1, h2, h3⟩
    · right
      obtain ⟨_, h1⟩ := hall (3 * i) (by simp)
      obtain ⟨_, h2⟩ := hall (3 * i + 1) (by simp)
      exact ⟨i, hi, j, hj, hjt, Or.inl ⟨h1, h2⟩⟩
    · right
      obtain ⟨_, h1⟩ := hall (3 * i) (by simp)
      obtain ⟨_, h3⟩ := hall (3 * j + 2) (by simp)
      exact ⟨i, hi, j, hj, hjt, Or.inr (Or.inl ⟨h1, h3⟩)⟩
    · right
      obtain ⟨_, h2⟩ := hall (3 * i + 1) (by simp)
      obtain ⟨_, h3⟩ := hall (3 * j + 2) (by simp)
      exact ⟨i, hi, j, hj, hjt, Or.inr (Or.inr ⟨h2, h3⟩)⟩
  · rintro (⟨i, hi, j, hj, h1, h2, h3⟩ | ⟨i, hi, j, hj, hjt, hpair⟩)
    · refine ⟨[3 * i, 3 * i + 1, 3 * j + 2],
        (mem_sec5Gen0_iff I _).2 (Or.inl ⟨i, hi, j, hj, rfl⟩), by simp, fun g hg => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact ⟨(itA I i hi).isLt, h1⟩
      · exact ⟨(itAB I i hi).isLt, h2⟩
      · exact ⟨(itB I j hj).isLt, h3⟩
    · rcases hpair with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
      · refine ⟨[3 * i, 3 * i + 1],
          (mem_sec5Gen0_iff I _).2 (Or.inr ⟨i, hi, j, hj, hjt, Or.inl rfl⟩),
          by simp, fun g hg => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact ⟨(itA I i hi).isLt, h1⟩
        · exact ⟨(itAB I i hi).isLt, h2⟩
      · refine ⟨[3 * i, 3 * j + 2],
          (mem_sec5Gen0_iff I _).2 (Or.inr ⟨i, hi, j, hj, hjt, Or.inr (Or.inl rfl)⟩),
          by simp, fun g hg => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact ⟨(itA I i hi).isLt, h1⟩
        · exact ⟨(itB I j hj).isLt, h3⟩
      · refine ⟨[3 * i + 1, 3 * j + 2],
          (mem_sec5Gen0_iff I _).2 (Or.inr ⟨i, hi, j, hj, hjt, Or.inr (Or.inr rfl)⟩),
          by simp, fun g hg => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact ⟨(itAB I i hi).isLt, h2⟩
        · exact ⟨(itB I j hj).isLt, h3⟩

private theorem sec5_val_agenti_iff (I : PMRInstance) (i : ℕ) (hi : i < I.initial.length)
    (S : Finset (Fin (buildSection5Inst I).numItems)) :
    (buildSection5Inst I).valuation.val (agM I i hi) S = 1 ↔
      itR3 I ∈ S ∨ itR4 I ∈ S ∨
      ∃ (j : ℕ) (hj : j < I.initial.length),
        (i, j) ∈ I.edges ∧ itA I i hi ∈ S ∧ itAB I i hi ∈ S ∧ itB I j hj ∈ S := by
  rw [MonotoneBinaryInstance.val_eq_one_iff, buildSection5Inst_genAgent]
  constructor
  · rintro ⟨G, hG, _, hall⟩
    rw [mem_sec5GenAgent_iff] at hG
    rcases hG with rfl | rfl | ⟨j, hj, he, rfl⟩
    · obtain ⟨_, hr3⟩ := hall (3 * I.initial.length + 2) (by simp)
      exact Or.inl hr3
    · obtain ⟨_, hr4⟩ := hall (3 * I.initial.length + 3) (by simp)
      exact Or.inr (Or.inl hr4)
    · obtain ⟨_, h1⟩ := hall (3 * i) (by simp)
      obtain ⟨_, h2⟩ := hall (3 * i + 1) (by simp)
      obtain ⟨_, h3⟩ := hall (3 * j + 2) (by simp)
      exact Or.inr (Or.inr ⟨j, hj, he, h1, h2, h3⟩)
  · rintro (hr3 | hr4 | ⟨j, hj, he, h1, h2, h3⟩)
    · refine ⟨[3 * I.initial.length + 2], (mem_sec5GenAgent_iff I i _).2 (Or.inl rfl),
        by simp, fun g hg => ?_⟩
      simp only [List.mem_singleton] at hg; subst hg; exact ⟨(itR3 I).isLt, hr3⟩
    · refine ⟨[3 * I.initial.length + 3], (mem_sec5GenAgent_iff I i _).2 (Or.inr (Or.inl rfl)),
        by simp, fun g hg => ?_⟩
      simp only [List.mem_singleton] at hg; subst hg; exact ⟨(itR4 I).isLt, hr4⟩
    · refine ⟨[3 * i, 3 * i + 1, 3 * j + 2],
        (mem_sec5GenAgent_iff I i _).2 (Or.inr (Or.inr ⟨j, hj, he, rfl⟩)),
        by simp, fun g hg => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact ⟨(itA I i hi).isLt, h1⟩
      · exact ⟨(itAB I i hi).isLt, h2⟩
      · exact ⟨(itB I j hj).isLt, h3⟩

private theorem sec5_val_reserve1_iff (I : PMRInstance)
    (S : Finset (Fin (buildSection5Inst I).numItems)) :
    (buildSection5Inst I).valuation.val (agR1 I) S = 1 ↔
      (itR1 I ∈ S ∧ itR2 I ∈ S) ∨
      ∃ (i : ℕ) (hi : i < I.initial.length) (j : ℕ) (hj : j < I.initial.length),
        j ≠ I.target.getD i 0 ∧
          ((itA I i hi ∈ S ∧ itAB I i hi ∈ S) ∨
           (itA I i hi ∈ S ∧ itB I j hj ∈ S) ∨
           (itAB I i hi ∈ S ∧ itB I j hj ∈ S)) := by
  rw [MonotoneBinaryInstance.val_eq_one_iff, buildSection5Inst_genR1]
  constructor
  · rintro ⟨G, hG, _, hall⟩
    rw [mem_sec5GenReserve1_iff] at hG
    rcases hG with rfl | ⟨i, hi, j, hj, hjt, rfl | rfl | rfl⟩
    · obtain ⟨_, hr1⟩ := hall (3 * I.initial.length) (by simp)
      obtain ⟨_, hr2⟩ := hall (3 * I.initial.length + 1) (by simp)
      exact Or.inl ⟨hr1, hr2⟩
    · right
      obtain ⟨_, h1⟩ := hall (3 * i) (by simp)
      obtain ⟨_, h2⟩ := hall (3 * i + 1) (by simp)
      exact ⟨i, hi, j, hj, hjt, Or.inl ⟨h1, h2⟩⟩
    · right
      obtain ⟨_, h1⟩ := hall (3 * i) (by simp)
      obtain ⟨_, h3⟩ := hall (3 * j + 2) (by simp)
      exact ⟨i, hi, j, hj, hjt, Or.inr (Or.inl ⟨h1, h3⟩)⟩
    · right
      obtain ⟨_, h2⟩ := hall (3 * i + 1) (by simp)
      obtain ⟨_, h3⟩ := hall (3 * j + 2) (by simp)
      exact ⟨i, hi, j, hj, hjt, Or.inr (Or.inr ⟨h2, h3⟩)⟩
  · rintro (⟨hr1, hr2⟩ | ⟨i, hi, j, hj, hjt, hpair⟩)
    · refine ⟨[3 * I.initial.length, 3 * I.initial.length + 1],
        (mem_sec5GenReserve1_iff I _).2 (Or.inl rfl), by simp, fun g hg => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact ⟨(itR1 I).isLt, hr1⟩
      · exact ⟨(itR2 I).isLt, hr2⟩
    · rcases hpair with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
      · refine ⟨[3 * i, 3 * i + 1],
          (mem_sec5GenReserve1_iff I _).2 (Or.inr ⟨i, hi, j, hj, hjt, Or.inl rfl⟩),
          by simp, fun g hg => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact ⟨(itA I i hi).isLt, h1⟩
        · exact ⟨(itAB I i hi).isLt, h2⟩
      · refine ⟨[3 * i, 3 * j + 2],
          (mem_sec5GenReserve1_iff I _).2 (Or.inr ⟨i, hi, j, hj, hjt, Or.inr (Or.inl rfl)⟩),
          by simp, fun g hg => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact ⟨(itA I i hi).isLt, h1⟩
        · exact ⟨(itB I j hj).isLt, h3⟩
      · refine ⟨[3 * i + 1, 3 * j + 2],
          (mem_sec5GenReserve1_iff I _).2 (Or.inr ⟨i, hi, j, hj, hjt, Or.inr (Or.inr rfl)⟩),
          by simp, fun g hg => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact ⟨(itAB I i hi).isLt, h2⟩
        · exact ⟨(itB I j hj).isLt, h3⟩

private theorem sec5_val_reserve2_iff (I : PMRInstance)
    (S : Finset (Fin (buildSection5Inst I).numItems)) :
    (buildSection5Inst I).valuation.val (agR2 I) S = 1 ↔
      (itR3 I ∈ S ∧ itR4 I ∈ S) ∨ itR1 I ∈ S ∨ itR2 I ∈ S := by
  rw [MonotoneBinaryInstance.val_eq_one_iff, buildSection5Inst_genR2]
  constructor
  · rintro ⟨G, hG, _, hall⟩
    rw [mem_sec5GenReserve2_iff] at hG
    rcases hG with rfl | rfl | rfl
    · obtain ⟨_, hr3⟩ := hall (3 * I.initial.length + 2) (by simp)
      obtain ⟨_, hr4⟩ := hall (3 * I.initial.length + 3) (by simp)
      exact Or.inl ⟨hr3, hr4⟩
    · obtain ⟨_, hr1⟩ := hall (3 * I.initial.length) (by simp)
      exact Or.inr (Or.inl hr1)
    · obtain ⟨_, hr2⟩ := hall (3 * I.initial.length + 1) (by simp)
      exact Or.inr (Or.inr hr2)
  · rintro (⟨hr3, hr4⟩ | hr1 | hr2)
    · refine ⟨[3 * I.initial.length + 2, 3 * I.initial.length + 3],
        (mem_sec5GenReserve2_iff _ _).2 (Or.inl rfl), by simp, fun g hg => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact ⟨(itR3 I).isLt, hr3⟩
      · exact ⟨(itR4 I).isLt, hr4⟩
    · refine ⟨[3 * I.initial.length],
        (mem_sec5GenReserve2_iff _ _).2 (Or.inr (Or.inl rfl)), by simp, fun g hg => ?_⟩
      simp only [List.mem_singleton] at hg; subst hg; exact ⟨(itR1 I).isLt, hr1⟩
    · refine ⟨[3 * I.initial.length + 1],
        (mem_sec5GenReserve2_iff _ _).2 (Or.inr (Or.inr rfl)), by simp, fun g hg => ?_⟩
      simp only [List.mem_singleton] at hg; subst hg; exact ⟨(itR2 I).isLt, hr2⟩

/-! ### Matching Allocations and Core EF1 / Near-EF1 Characterizations -/

/-- Exact correspondence between a perfect matching `m` of `I : PMRInstance` and an allocation
of `buildSection5Inst I` (`main.tex:577, 636`): `A_0 = ∅`, `A_{1+i} = {a_i, ā_i, b_{m(i)}}`,
`A_{n+1} = {r₁, r₂}`, `A_{n+2} = {r₃, r₄}`. -/
@[expose] def IsMatchingAlloc (I : PMRInstance) (m : List ℕ)
    (A : BundleAllocation (buildSection5Inst I).numAgents (buildSection5Inst I).numItems) : Prop :=
  I.IsPerfectMatching m ∧
  A.bundle ⟨0, by rw [buildSection5Inst_numAgents]; omega⟩ = ∅ ∧
  (∀ (i : ℕ) (hi : i < I.initial.length) (hm : m.getD i 0 < I.initial.length),
    A.bundle ⟨1 + i, by rw [buildSection5Inst_numAgents]; omega⟩ =
      {⟨3 * i, by rw [buildSection5Inst_numItems]; omega⟩,
       ⟨3 * i + 1, by rw [buildSection5Inst_numItems]; omega⟩,
       ⟨3 * (m.getD i 0) + 2, by rw [buildSection5Inst_numItems]; omega⟩}) ∧
  A.bundle ⟨I.initial.length + 1, by rw [buildSection5Inst_numAgents]; omega⟩ =
    {⟨3 * I.initial.length, by rw [buildSection5Inst_numItems]; omega⟩,
     ⟨3 * I.initial.length + 1, by rw [buildSection5Inst_numItems]; omega⟩} ∧
  A.bundle ⟨I.initial.length + 2, by rw [buildSection5Inst_numAgents]; omega⟩ =
    {⟨3 * I.initial.length + 2, by rw [buildSection5Inst_numItems]; omega⟩,
     ⟨3 * I.initial.length + 3, by rw [buildSection5Inst_numItems]; omega⟩}

private theorem pm_getD_lt {I : PMRInstance} (hI : I.Valid) {m : List ℕ}
    (hm : I.IsPerfectMatching m) {i : ℕ} (hi : i < I.initial.length) :
    m.getD i 0 < I.initial.length := by
  have hL1 : I.initial.length = I.n := hI.2.1.length_eq
  have hLm : m.length = I.n := hm.length_eq
  rw [List.getD_eq_getElem _ _ (by omega)]
  have := hm.lt_n (List.getElem_mem (by omega : i < m.length))
  omega

private theorem sec5InitialOwner_getD_val (I : PMRInstance) (hI : I.Valid)
    (g : Fin (buildSection5Inst I).numItems) :
    let v := (sec5InitialOwner I).getD g.val 0
    (∃ q < I.initial.length, (g.val = 3 * q ∨ g.val = 3 * q + 1) ∧ v = 1 + q) ∨
    (∃ j < I.initial.length, g.val = 3 * (I.initial.getD j 0) + 2 ∧ v = 1 + j) ∨
    ((g.val = 3 * I.initial.length ∨ g.val = 3 * I.initial.length + 1) ∧
      v = I.initial.length + 1) ∨
    ((g.val = 3 * I.initial.length + 2 ∨ g.val = 3 * I.initial.length + 3) ∧
      v = I.initial.length + 2) := by
  have hLenI : I.initial.length = I.n := hI.2.1.length_eq
  have hLenS : (sec5InitialOwner I).length = 3 * I.initial.length + 4 := sec5InitialOwner_length I
  have hLt : g.val < 3 * I.initial.length + 4 := by
    have := g.isLt; have := buildSection5Inst_numItems I; omega
  by_cases hlt : g.val < 3 * I.initial.length
  · set q := g.val / 3
    have hq : q < I.initial.length := by omega
    obtain ⟨h0, h1, h2⟩ := sec5InitialOwner_getElem_triple I hq
    have hmod : g.val % 3 = 0 ∨ g.val % 3 = 1 ∨ g.val % 3 = 2 := by omega
    rcases hmod with hm | hm | hm
    · have hE : g.val = 3 * q := by omega
      exact Or.inl ⟨q, hq, Or.inl hE, by rw [hE, List.getD_eq_getElem _ 0 (by omega)]; exact h0⟩
    · have hE : g.val = 3 * q + 1 := by omega
      exact Or.inl ⟨q, hq, Or.inr hE, by rw [hE, List.getD_eq_getElem _ 0 (by omega)]; exact h1⟩
    · have hE : g.val = 3 * q + 2 := by omega
      have hMem : q ∈ I.initial := hI.2.1.1.symm.subset (List.mem_range.2 (by omega))
      obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.1 hMem
      have hGetD : I.initial.getD j 0 = q := by rw [List.getD_eq_getElem _ _ hj, hjEq]
      have hOB : sec5OwnerOfB I q = 1 + j := by
        rw [← hGetD]; exact sec5OwnerOfB_eq I hI.2.1.1 rfl (by omega)
      refine Or.inr (Or.inl ⟨j, hj, by rw [hGetD]; exact hE, ?_⟩)
      rw [hE, List.getD_eq_getElem _ 0 (by omega), h2, hOB]
  · obtain ⟨r1, r2, r3, r4⟩ := sec5InitialOwner_getElem_reserve I
    have hrem : g.val = 3 * I.initial.length ∨ g.val = 3 * I.initial.length + 1 ∨
        g.val = 3 * I.initial.length + 2 ∨ g.val = 3 * I.initial.length + 3 := by omega
    rcases hrem with hE | hE | hE | hE
    · exact Or.inr (Or.inr (Or.inl ⟨Or.inl hE,
        by rw [hE, List.getD_eq_getElem _ 0 (by omega)]; exact r1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨Or.inr hE,
        by rw [hE, List.getD_eq_getElem _ 0 (by omega)]; exact r2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨Or.inl hE,
        by rw [hE, List.getD_eq_getElem _ 0 (by omega)]; exact r3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨Or.inr hE,
        by rw [hE, List.getD_eq_getElem _ 0 (by omega)]; exact r4⟩))

/-- The initial allocation of `buildSection5Inst I` is the matching allocation for `I.initial`. -/
theorem matchingAlloc_initial (I : PMRInstance) (hI : I.Valid) :
    IsMatchingAlloc I I.initial
      ((buildSection5Inst I).ownerToAlloc (buildSection5Inst I).initial
        (buildSection5Inst_validOwner_initial I hI)) := by
  have hLenI : I.initial.length = I.n := hI.2.1.length_eq
  have hLenS : (sec5InitialOwner I).length = 3 * I.initial.length + 4 := sec5InitialOwner_length I
  have hGetD (g : Fin (buildSection5Inst I).numItems) :
      (buildSection5Inst I).initial[g.val]'(by
        have := (buildSection5Inst_validOwner_initial I hI).1; omega) =
        (sec5InitialOwner I).getD g.val 0 :=
    (List.getD_eq_getElem (sec5InitialOwner I) 0 (by
      have := g.isLt; have := buildSection5Inst_numItems I; omega)).symm
  refine ⟨hI.2.1, ?_, ?_, ?_, ?_⟩
  · ext g
    rw [MonotoneBinaryInstance.mem_ownerToAlloc_iff, hGetD]
    simp only [Finset.notMem_empty, iff_false]
    rcases sec5InitialOwner_getD_val I hI g with
        ⟨_, _, _, hv⟩ | ⟨_, _, _, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ <;> omega
  · intro i hi hmi
    ext g
    rw [MonotoneBinaryInstance.mem_ownerToAlloc_iff, hGetD]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    constructor
    · intro hOwn
      rcases sec5InitialOwner_getD_val I hI g with
          ⟨q, hq, hE | hE, hv⟩ | ⟨j, hj, hE, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩
      · left; omega
      · right; left; omega
      · right; right; have hji : j = i := by omega
        subst hji; exact hE
      · omega
      · omega
    · rintro (hE | hE | hE)
      · obtain ⟨h0, _, _⟩ := sec5InitialOwner_getElem_triple I hi
        rw [hE, List.getD_eq_getElem _ 0 (by omega)]; exact h0
      · obtain ⟨_, h1, _⟩ := sec5InitialOwner_getElem_triple I hi
        rw [hE, List.getD_eq_getElem _ 0 (by omega)]; exact h1
      · obtain ⟨_, _, h2⟩ := sec5InitialOwner_getElem_triple I hmi
        rw [hE, List.getD_eq_getElem _ 0 (by omega), h2]
        exact sec5OwnerOfB_eq I hI.2.1.1 rfl (by omega)
  · ext g
    rw [MonotoneBinaryInstance.mem_ownerToAlloc_iff, hGetD]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    constructor
    · intro hOwn
      rcases sec5InitialOwner_getD_val I hI g with
          ⟨q, hq, _, hv⟩ | ⟨j, hj, _, hv⟩ | ⟨hE, _⟩ | ⟨_, hv⟩
      · omega
      · omega
      · exact hE
      · omega
    · rintro (hE | hE)
      · obtain ⟨r1, _, _, _⟩ := sec5InitialOwner_getElem_reserve I
        rw [hE, List.getD_eq_getElem _ 0 (by omega)]; exact r1
      · obtain ⟨_, r2, _, _⟩ := sec5InitialOwner_getElem_reserve I
        rw [hE, List.getD_eq_getElem _ 0 (by omega)]; exact r2
  · ext g
    rw [MonotoneBinaryInstance.mem_ownerToAlloc_iff, hGetD]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    constructor
    · intro hOwn
      rcases sec5InitialOwner_getD_val I hI g with
          ⟨q, hq, _, hv⟩ | ⟨j, hj, _, hv⟩ | ⟨_, hv⟩ | ⟨hE, _⟩
      · omega
      · omega
      · omega
      · exact hE
    · rintro (hE | hE)
      · obtain ⟨_, _, r3, _⟩ := sec5InitialOwner_getElem_reserve I
        rw [hE, List.getD_eq_getElem _ 0 (by omega)]; exact r3
      · obtain ⟨_, _, _, r4⟩ := sec5InitialOwner_getElem_reserve I
        rw [hE, List.getD_eq_getElem _ 0 (by omega)]; exact r4

/-- Every matching allocation of `buildSection5Inst I` is near-EF1 with unhappy agent `0`
(every agent `a ≠ 0` has value `1` for her own bundle). -/
theorem matchingAlloc_isNearEF1 {I : PMRInstance} (hI : I.Valid) {m : List ℕ}
    {A : BundleAllocation (buildSection5Inst I).numAgents (buildSection5Inst I).numItems}
    (hA : IsMatchingAlloc I m A) :
    IsNearEF1 (buildSection5Inst I).valuation
      ⟨(buildSection5Inst I).unhappy, by
        rw [buildSection5Inst_numAgents, buildSection5Inst_unhappy]; omega⟩ A := by
  intro a ha0 b
  apply not_ef1Envies_of_val_eq_one
  rcases agent_cases I a with rfl | ⟨i, hi, rfl⟩ | rfl | rfl
  · exact absurd rfl ha0
  · rw [sec5_val_agenti_iff]
    have hmi := pm_getD_lt hI hA.1 hi
    have hLenI : I.initial.length = I.n := hI.2.1.length_eq
    have hLm : m.length = I.n := hA.1.length_eq
    have hEdge : (i, m.getD i 0) ∈ I.edges := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hA.1.2 i (by omega)
    have hB := hA.2.2.1 i hi hmi
    right; right
    refine ⟨m.getD i 0, hmi, hEdge, ?_, ?_, ?_⟩ <;> (rw [hB]; simp)
  · rw [sec5_val_reserve1_iff]
    left
    have hB := hA.2.2.2.1
    exact ⟨by rw [hB]; simp, by rw [hB]; simp⟩
  · rw [sec5_val_reserve2_iff]
    left
    have hB := hA.2.2.2.2
    exact ⟨by rw [hB]; simp, by rw [hB]; simp⟩

/-- A matching allocation for `m` is EF1 iff `m = I.target`. -/
theorem matchingAlloc_isEF1_iff {I : PMRInstance} (hI : I.Valid) {m : List ℕ}
    {A : BundleAllocation (buildSection5Inst I).numAgents (buildSection5Inst I).numItems}
    (hA : IsMatchingAlloc I m A) :
    (buildSection5Inst I).valuation.IsEF1 A ↔ m = I.target := by
  have hLenI : I.initial.length = I.n := hI.2.1.length_eq
  have hLm : m.length = I.n := hA.1.length_eq
  have hLt : I.target.length = I.n := hI.2.2.length_eq
  constructor
  · intro hEF1
    refine List.ext_getElem (by omega) fun i h1 h2 => ?_
    by_contra hne
    have hi : i < I.initial.length := by omega
    have hmi := pm_getD_lt hI hA.1 hi
    have hneD : m.getD i 0 ≠ I.target.getD i 0 := by
      rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
    have hNotEnv := (isEF1_iff_forall_isEF1Happy _ _).1 hEF1 (ag0 I) (agM I i hi)
    apply hNotEnv
    have hB := hA.2.2.1 i hi hmi
    have hVal0 : (buildSection5Inst I).valuation.val (ag0 I) (A.bundle (ag0 I)) = 0 := by
      rw [hA.2.1, MonotoneBinaryInstance.valuation_empty]
    refine ⟨⟨itA I i hi, by rw [hB]; simp⟩, fun x _ => ?_⟩
    rw [hVal0]
    suffices h1 : (buildSection5Inst I).valuation.val (ag0 I) (A.bundle (agM I i hi) \ {x}) = 1 by
      omega
    rw [sec5_val_agent0_iff]
    right
    refine ⟨i, hi, m.getD i 0, hmi, hneD, ?_⟩
    have hA_in : itA I i hi ∈ A.bundle (agM I i hi) := by rw [hB]; simp
    have hAB_in : itAB I i hi ∈ A.bundle (agM I i hi) := by rw [hB]; simp
    have hB_in : itB I (m.getD i 0) hmi ∈ A.bundle (agM I i hi) := by rw [hB]; simp
    by_cases hxA : x = itA I i hi
    · right; right
      refine ⟨Finset.mem_sdiff.2 ⟨hAB_in, ?_⟩, Finset.mem_sdiff.2 ⟨hB_in, ?_⟩⟩
      · simp [hxA, Fin.ext_iff]
      · simp [hxA, Fin.ext_iff]; omega
    · by_cases hxAB : x = itAB I i hi
      · right; left
        refine ⟨Finset.mem_sdiff.2 ⟨hA_in, ?_⟩, Finset.mem_sdiff.2 ⟨hB_in, ?_⟩⟩
        · simp [hxAB, Fin.ext_iff]
        · simp [hxAB, Fin.ext_iff]; omega
      · left
        exact ⟨Finset.mem_sdiff.2 ⟨hA_in, Finset.notMem_singleton.2 (Ne.symm hxA)⟩,
          Finset.mem_sdiff.2 ⟨hAB_in, Finset.notMem_singleton.2 (Ne.symm hxAB)⟩⟩
  · rintro rfl
    rw [isEF1_iff_forall_isEF1Happy]
    intro a b
    by_cases ha0 : a = ag0 I
    · subst ha0
      have hVal0 : (buildSection5Inst I).valuation.val (ag0 I) (A.bundle (ag0 I)) = 0 := by
        rw [hA.2.1, MonotoneBinaryInstance.valuation_empty]
      have hRes0 : ∀ S : Finset (Fin (buildSection5Inst I).numItems),
          (∀ y ∈ S, 3 * I.initial.length ≤ y.val) →
          (buildSection5Inst I).valuation.val (ag0 I) S ≠ 1 := by
        intro S hGe hVal1
        rw [sec5_val_agent0_iff] at hVal1
        rcases hVal1 with ⟨i', hi', _, _, h1, _, _⟩ |
            ⟨i', hi', _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩⟩
        · have := hGe _ h1; dsimp only at this; omega
        · have := hGe _ h1; dsimp only at this; omega
        · have := hGe _ h1; dsimp only at this; omega
        · have := hGe _ h2; dsimp only at this; omega
      rcases agent_cases I b with rfl | ⟨i, hi, rfl⟩ | rfl | rfl
      · exact not_ef1Envies_self _ _ _
      · intro hEnv
        have hmi := pm_getD_lt hI hA.1 hi
        have hB := hA.2.2.1 i hi hmi
        have hA_in : itA I i hi ∈ A.bundle (agM I i hi) := by rw [hB]; simp
        have hlt := hEnv.2 (itA I i hi) hA_in
        rw [hVal0] at hlt
        have hVal1 : (buildSection5Inst I).valuation.val (ag0 I)
            (A.bundle (agM I i hi) \ {itA I i hi}) = 1 := by
          rcases (buildSection5Inst I).valuation_zero_or_one (ag0 I)
            (A.bundle (agM I i hi) \ {itA I i hi}) with h0 | h1 <;> omega
        rw [sec5_val_agent0_iff] at hVal1
        have hMemS : ∀ y ∈ A.bundle (agM I i hi) \ {itA I i hi},
            y.val = 3 * i + 1 ∨ y.val = 3 * (I.target.getD i 0) + 2 := by
          intro y hy
          rw [Finset.mem_sdiff, Finset.mem_singleton, hB] at hy
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hy
          rcases hy.1 with h1 | h2 | h3
          · exact absurd h1 hy.2
          · exact Or.inl h2
          · exact Or.inr h3
        rcases hVal1 with ⟨i', hi', j', hj', h1, _, _⟩ |
            ⟨i', hi', j', hj', hne, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h2, h3⟩⟩
        · have := hMemS _ h1; dsimp only at this; omega
        · have := hMemS _ h1; dsimp only at this; omega
        · have := hMemS _ h1; dsimp only at this; omega
        · have h2' := hMemS _ h2; have h3' := hMemS _ h3
          dsimp only at h2' h3'
          have hiEq : i' = i := by omega
          have hjEq : j' = I.target.getD i 0 := by omega
          subst hiEq; exact hne hjEq
      · intro hEnv
        have hB := hA.2.2.2.1
        have hlt := hEnv.2 (itR1 I) (by rw [hB]; simp)
        rw [hVal0] at hlt
        have hVal1 : (buildSection5Inst I).valuation.val (ag0 I)
            (A.bundle (agR1 I) \ {itR1 I}) = 1 := by
          rcases (buildSection5Inst I).valuation_zero_or_one (ag0 I)
            (A.bundle (agR1 I) \ {itR1 I}) with h0 | h1 <;> omega
        exact hRes0 _ (fun y hy => by
          rw [Finset.mem_sdiff, hB] at hy
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hy
          rcases hy.1 with h1 | h2 <;> omega) hVal1
      · intro hEnv
        have hB := hA.2.2.2.2
        have hlt := hEnv.2 (itR3 I) (by rw [hB]; simp)
        rw [hVal0] at hlt
        have hVal1 : (buildSection5Inst I).valuation.val (ag0 I)
            (A.bundle (agR2 I) \ {itR3 I}) = 1 := by
          rcases (buildSection5Inst I).valuation_zero_or_one (ag0 I)
            (A.bundle (agR2 I) \ {itR3 I}) with h0 | h1 <;> omega
        exact hRes0 _ (fun y hy => by
          rw [Finset.mem_sdiff, hB] at hy
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hy
          rcases hy.1 with h1 | h2 <;> omega) hVal1
    · exact matchingAlloc_isNearEF1 hI hA a ha0 b

/-! ### Core Triggers, No Valid Transfers, and Exact 4-Cycle Exchange Equivalence -/

private theorem perm_ne_exists_two {n : ℕ} {m t : List ℕ}
    (hm : m.Perm (List.range n)) (ht : t.Perm (List.range n)) (hne : m ≠ t) :
    ∃ i1 i2 : ℕ, i1 < n ∧ i2 < n ∧ i1 ≠ i2 ∧
      m.getD i1 0 ≠ t.getD i1 0 ∧ m.getD i2 0 ≠ t.getD i2 0 := by
  have hLm : m.length = n := by simpa using hm.length_eq
  have hLt : t.length = n := by simpa using ht.length_eq
  have hex1 : ∃ i1 < n, m.getD i1 0 ≠ t.getD i1 0 := by
    by_contra hall
    push Not at hall
    apply hne
    refine List.ext_getElem (by omega) fun i h1 h2 => ?_
    have := hall i (by omega)
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  obtain ⟨i1, hi1, hdiff1⟩ := hex1
  have ht1_mem : t[i1]'(by omega) ∈ m :=
    (ht.trans hm.symm).subset (List.mem_iff_getElem.2 ⟨i1, by omega, rfl⟩)
  obtain ⟨i2, hi2, hm2Eq⟩ := List.mem_iff_getElem.1 ht1_mem
  have h12 : i1 ≠ i2 := by
    intro hEq
    subst hEq
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hdiff1
    exact hdiff1 hm2Eq
  have htNodup : t.Nodup := ht.nodup_iff.2 List.nodup_range
  have htInj := List.nodup_iff_injective_getElem.1 htNodup
  have hdiff2 : m.getD i2 0 ≠ t.getD i2 0 := by
    rw [List.getD_eq_getElem _ _ hi2, List.getD_eq_getElem _ _ (by omega), hm2Eq]
    intro hEq
    have := congrArg Fin.val (@htInj ⟨i1, by omega⟩ ⟨i2, by omega⟩ hEq)
    exact h12 this
  exact ⟨i1, i2, hi1, by omega, h12, hdiff1, hdiff2⟩

private theorem trigger_agentM_vs_R2 {I : PMRInstance}
    {B : BundleAllocation (buildSection5Inst I).numAgents (buildSection5Inst I).numItems}
    (hNear : IsNearEF1 (buildSection5Inst I).valuation (ag0 I) B)
    (i : ℕ) (hi : i < I.initial.length)
    (hr3 : itR3 I ∈ B.bundle (agR2 I)) (hr4 : itR4 I ∈ B.bundle (agR2 I)) :
    (buildSection5Inst I).valuation.val (agM I i hi) (B.bundle (agM I i hi)) = 1 := by
  rcases (buildSection5Inst I).valuation_zero_or_one (agM I i hi) (B.bundle (agM I i hi)) with
      h0 | h1
  · exfalso
    have hne : agM I i hi ≠ ag0 I :=
      fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    apply hNear (agM I i hi) hne (agR2 I)
    refine ⟨⟨itR3 I, hr3⟩, fun x _ => ?_⟩
    rw [h0]
    suffices hv1 : (buildSection5Inst I).valuation.val (agM I i hi) (B.bundle (agR2 I) \ {x}) = 1 by
      omega
    rw [sec5_val_agenti_iff]
    by_cases hx3 : x = itR3 I
    · right; left
      exact Finset.mem_sdiff.2 ⟨hr4, by simp [hx3, Fin.ext_iff]⟩
    · left
      exact Finset.mem_sdiff.2 ⟨hr3, Finset.notMem_singleton.2 (Ne.symm hx3)⟩
  · exact h1

private theorem trigger_R2_vs_R1 {I : PMRInstance}
    {B : BundleAllocation (buildSection5Inst I).numAgents (buildSection5Inst I).numItems}
    (hNear : IsNearEF1 (buildSection5Inst I).valuation (ag0 I) B)
    (hr1 : itR1 I ∈ B.bundle (agR1 I)) (hr2 : itR2 I ∈ B.bundle (agR1 I)) :
    (buildSection5Inst I).valuation.val (agR2 I) (B.bundle (agR2 I)) = 1 := by
  rcases (buildSection5Inst I).valuation_zero_or_one (agR2 I) (B.bundle (agR2 I)) with h0 | h1
  · exfalso
    have hne : agR2 I ≠ ag0 I := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    apply hNear (agR2 I) hne (agR1 I)
    refine ⟨⟨itR1 I, hr1⟩, fun x _ => ?_⟩
    rw [h0]
    suffices hv1 : (buildSection5Inst I).valuation.val (agR2 I) (B.bundle (agR1 I) \ {x}) = 1 by
      omega
    rw [sec5_val_reserve2_iff]
    by_cases hx1 : x = itR1 I
    · right; right
      exact Finset.mem_sdiff.2 ⟨hr2, by simp [hx1, Fin.ext_iff]⟩
    · right; left
      exact Finset.mem_sdiff.2 ⟨hr1, Finset.notMem_singleton.2 (Ne.symm hx1)⟩
  · exact h1

private theorem trigger_R1_vs_agentM {I : PMRInstance}
    {B : BundleAllocation (buildSection5Inst I).numAgents (buildSection5Inst I).numItems}
    (hNear : IsNearEF1 (buildSection5Inst I).valuation (ag0 I) B)
    (i : ℕ) (hi : i < I.initial.length) (j : ℕ) (hj : j < I.initial.length)
    (hjt : j ≠ I.target.getD i 0)
    (h1 : itA I i hi ∈ B.bundle (agM I i hi))
    (h2 : itAB I i hi ∈ B.bundle (agM I i hi))
    (h3 : itB I j hj ∈ B.bundle (agM I i hi)) :
    (buildSection5Inst I).valuation.val (agR1 I) (B.bundle (agR1 I)) = 1 := by
  rcases (buildSection5Inst I).valuation_zero_or_one (agR1 I) (B.bundle (agR1 I)) with h0 | hval1
  · exfalso
    have hne : agR1 I ≠ ag0 I := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    apply hNear (agR1 I) hne (agM I i hi)
    refine ⟨⟨itA I i hi, h1⟩, fun x _ => ?_⟩
    rw [h0]
    suffices hv1 : (buildSection5Inst I).valuation.val (agR1 I)
        (B.bundle (agM I i hi) \ {x}) = 1 by
      omega
    rw [sec5_val_reserve1_iff]
    right
    refine ⟨i, hi, j, hj, hjt, ?_⟩
    by_cases hxA : x = itA I i hi
    · right; right
      refine ⟨Finset.mem_sdiff.2 ⟨h2, ?_⟩, Finset.mem_sdiff.2 ⟨h3, ?_⟩⟩
      · simp [hxA, Fin.ext_iff]
      · simp [hxA, Fin.ext_iff]; omega
    · by_cases hxAB : x = itAB I i hi
      · right; left
        refine ⟨Finset.mem_sdiff.2 ⟨h1, ?_⟩, Finset.mem_sdiff.2 ⟨h3, ?_⟩⟩
        · simp [hxAB, Fin.ext_iff]
        · simp [hxAB, Fin.ext_iff]; omega
      · left
        exact ⟨Finset.mem_sdiff.2 ⟨h1, Finset.notMem_singleton.2 (Ne.symm hxA)⟩,
          Finset.mem_sdiff.2 ⟨h2, Finset.notMem_singleton.2 (Ne.symm hxAB)⟩⟩
  · exact hval1

/-- **No valid transfers from a non-target matching allocation (`main.tex:645`)**:
from any matching allocation `A` with `m ≠ I.target`, no single-item transfer preserves near-EF1. -/
theorem section5_no_valid_transfer {I : PMRInstance} (hI : I.Valid) {m : List ℕ}
    {A B : BundleAllocation (buildSection5Inst I).numAgents (buildSection5Inst I).numItems}
    (hA : IsMatchingAlloc I m A) (hmNe : m ≠ I.target)
    (hTr : IsSingleTransfer A B)
    (hNearB : IsNearEF1 (buildSection5Inst I).valuation
      ⟨(buildSection5Inst I).unhappy, by
        rw [buildSection5Inst_numAgents, buildSection5Inst_unhappy]; omega⟩ B) :
    False := by
  obtain ⟨u, w, g, hg, huw, rfl⟩ := hTr
  have hSub (k : Fin (buildSection5Inst I).numAgents) (hku : k ≠ u) :
      A.bundle k ⊆ (A.transferGood u w g hg).bundle k := by
    rcases eq_or_ne k w with rfl | hkw
    · rw [BundleAllocation.transferGood_bundle_target]; exact Finset.subset_insert _ _
    · rw [BundleAllocation.transferGood_bundle_other _ _ hg hkw hku]
  rcases agent_cases I u with rfl | ⟨i, hi, rfl⟩ | rfl | rfl
  · rw [hA.2.1] at hg; exact Finset.notMem_empty _ hg
  · have hmi := pm_getD_lt hI hA.1 hi
    have hSubR2 : A.bundle (agR2 I) ⊆ (A.transferGood (agM I i hi) w g hg).bundle (agR2 I) :=
      hSub (agR2 I) (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    have hr3 : itR3 I ∈ (A.transferGood (agM I i hi) w g hg).bundle (agR2 I) :=
      hSubR2 (by rw [hA.2.2.2.2]; simp)
    have hr4 : itR4 I ∈ (A.transferGood (agM I i hi) w g hg).bundle (agR2 I) :=
      hSubR2 (by rw [hA.2.2.2.2]; simp)
    have hv1 := trigger_agentM_vs_R2 hNearB i hi hr3 hr4
    rw [BundleAllocation.transferGood_bundle_source _ _ hg huw, sec5_val_agenti_iff] at hv1
    have hB := hA.2.2.1 i hi hmi
    have hMemS : ∀ y ∈ A.bundle (agM I i hi) \ {g},
        y ∈ ({itA I i hi, itAB I i hi, itB I (m.getD i 0) hmi} :
          Finset (Fin (buildSection5Inst I).numItems)) ∧ y ≠ g := by
      intro y hy
      rw [Finset.mem_sdiff, Finset.mem_singleton, hB] at hy
      exact hy
    rcases hv1 with h3 | h4 | ⟨j, hj, _, ha1, ha2, hb⟩
    · have hlt := (hMemS _ h3).1
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hlt; omega
    · have hlt := (hMemS _ h4).1
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hlt; omega
    · have hga := (hMemS _ ha1).2
      have hgab := (hMemS _ ha2).2
      have hgb := (hMemS _ hb).2
      have hbj := (hMemS _ hb).1
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hbj
      have hjEq : j = m.getD i 0 := by omega
      subst hjEq
      rw [hB] at hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · exact hga rfl
      · exact hgab rfl
      · exact hgb rfl
  · have hLenI : I.initial.length = I.n := hI.2.1.length_eq
    obtain ⟨i1, _, hi1, _, _, hdiff1, _⟩ := perm_ne_exists_two hA.1.1 hI.2.2.1 hmNe
    have hi1' : i1 < I.initial.length := by omega
    have hmi1 := pm_getD_lt hI hA.1 hi1'
    have hSubM : A.bundle (agM I i1 hi1') ⊆
        (A.transferGood (agR1 I) w g hg).bundle (agM I i1 hi1') :=
      hSub (agM I i1 hi1') (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    have hBm := hA.2.2.1 i1 hi1' hmi1
    have hv1 := trigger_R1_vs_agentM hNearB i1 hi1' (m.getD i1 0) hmi1 hdiff1
      (hSubM (by rw [hBm]; simp))
      (hSubM (by rw [hBm]; simp))
      (hSubM (by rw [hBm]; simp))
    rw [BundleAllocation.transferGood_bundle_source _ _ hg huw, sec5_val_reserve1_iff] at hv1
    have hB1 := hA.2.2.2.1
    rcases hv1 with ⟨hr1, hr2⟩ | ⟨i', hi', j', hj', _, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩⟩
    · rw [hB1] at hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact (Finset.mem_sdiff.1 hr1).2 (Finset.mem_singleton_self _)
      · exact (Finset.mem_sdiff.1 hr2).2 (Finset.mem_singleton_self _)
    · have hm1 := (Finset.mem_sdiff.1 h1).1; rw [hB1] at hm1
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm1; omega
    · have hm1 := (Finset.mem_sdiff.1 h1).1; rw [hB1] at hm1
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm1; omega
    · have hm2 := (Finset.mem_sdiff.1 h2).1; rw [hB1] at hm2
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm2; omega
  · have hSubR1 : A.bundle (agR1 I) ⊆ (A.transferGood (agR2 I) w g hg).bundle (agR1 I) :=
      hSub (agR1 I) (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    have hv1 := trigger_R2_vs_R1 hNearB
      (hSubR1 (by rw [hA.2.2.2.1]; simp))
      (hSubR1 (by rw [hA.2.2.2.1]; simp))
    rw [BundleAllocation.transferGood_bundle_source _ _ hg huw, sec5_val_reserve2_iff] at hv1
    have hB2 := hA.2.2.2.2
    rcases hv1 with ⟨hr3, hr4⟩ | hr1 | hr2
    · rw [hB2] at hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact (Finset.mem_sdiff.1 hr3).2 (Finset.mem_singleton_self _)
      · exact (Finset.mem_sdiff.1 hr4).2 (Finset.mem_singleton_self _)
    · have hm1 := (Finset.mem_sdiff.1 hr1).1; rw [hB2] at hm1
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm1; omega
    · have hm2 := (Finset.mem_sdiff.1 hr2).1; rw [hB2] at hm2
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm2; omega

private theorem matchingAlloc_after_swap {I : PMRInstance} (hI : I.Valid) {m m' : List ℕ}
    {A : BundleAllocation (buildSection5Inst I).numAgents (buildSection5Inst I).numItems}
    (hA : IsMatchingAlloc I m A) (hm' : I.IsPerfectMatching m')
    {i j : ℕ} (hi : i < I.initial.length) (hj : j < I.initial.length)
    (hsw1 : m'.getD i 0 = m.getD j 0) (hsw2 : m'.getD j 0 = m.getD i 0)
    (hrest : ∀ k < I.n, k ≠ i → k ≠ j → m'.getD k 0 = m.getD k 0)
    (hmi : m.getD i 0 < I.initial.length) (hmj : m.getD j 0 < I.initial.length)
    (huw : agM I i hi ≠ agM I j hj)
    (hg1 : itB I (m.getD i 0) hmi ∈ A.bundle (agM I i hi))
    (hg2 : itB I (m.getD j 0) hmj ∈ A.bundle (agM I j hj)) :
    IsMatchingAlloc I m' (exchangeGood A (agM I i hi) (agM I j hj) huw _ hg1 _ hg2) := by
  have hLenI : I.initial.length = I.n := hI.2.1.length_eq
  have hBi := hA.2.2.1 i hi hmi
  have hBj := hA.2.2.1 j hj hmj
  refine ⟨hm', ?_, ?_, ?_, ?_⟩
  · rw [exchangeGood_bundle_other A huw hg1 hg2
      (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)]
    exact hA.2.1
  · intro k hk hmk
    by_cases hki : k = i
    · subst hki
      rw [exchangeGood_bundle_left, hBi]
      ext x
      simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, Fin.ext_iff, hsw1]
      constructor <;> intro hx <;> omega
    · by_cases hkj : k = j
      · subst hkj
        rw [exchangeGood_bundle_right, hBj]
        ext x
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, Fin.ext_iff, hsw2]
        constructor <;> intro hx <;> omega
      · have hneI : agM I k hk ≠ agM I i hi :=
          fun h => hki (by have := congrArg Fin.val h; dsimp only at this; omega)
        have hneJ : agM I k hk ≠ agM I j hj :=
          fun h => hkj (by have := congrArg Fin.val h; dsimp only at this; omega)
        rw [exchangeGood_bundle_other A huw hg1 hg2 hneI hneJ]
        have hEqD : m'.getD k 0 = m.getD k 0 := hrest k (by omega) hki hkj
        have hmk0 : m.getD k 0 < I.initial.length := by omega
        rw [hA.2.2.1 k hk hmk0]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hEqD]
  · rw [exchangeGood_bundle_other A huw hg1 hg2
      (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)]
    exact hA.2.2.2.1
  · rw [exchangeGood_bundle_other A huw hg1 hg2
      (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)]
    exact hA.2.2.2.2

/-- **Completeness of one step (`main.tex:646-650`)**: every `PMR` 4-cycle flip `m → m'`
corresponds to a single valid exchange between matching allocations. -/
theorem pmrStep_to_validOperation {I : PMRInstance} (hI : I.Valid) {m m' : List ℕ}
    {A : BundleAllocation (buildSection5Inst I).numAgents (buildSection5Inst I).numItems}
    (hA : IsMatchingAlloc I m A) (hStep : I.PMRStep m m') :
    ∃ A', IsMatchingAlloc I m' A' ∧
      IsValidOperation (buildSection5Inst I).valuation
        ⟨(buildSection5Inst I).unhappy, by
        rw [buildSection5Inst_numAgents, buildSection5Inst_unhappy]; omega⟩ A A' := by
  obtain ⟨_, hm', i, j, hi, hj, hij, hsw1, hsw2, hrest⟩ := hStep
  have hLenI : I.initial.length = I.n := hI.2.1.length_eq
  have hi' : i < I.initial.length := by omega
  have hj' : j < I.initial.length := by omega
  have hmi := pm_getD_lt hI hA.1 hi'
  have hmj := pm_getD_lt hI hA.1 hj'
  have huw : agM I i hi' ≠ agM I j hj' :=
    fun h => hij (by have := congrArg Fin.val h; dsimp only at this; omega)
  have hg1 : itB I (m.getD i 0) hmi ∈ A.bundle (agM I i hi') := by rw [hA.2.2.1 i hi' hmi]; simp
  have hg2 : itB I (m.getD j 0) hmj ∈ A.bundle (agM I j hj') := by rw [hA.2.2.1 j hj' hmj]; simp
  have hA' := matchingAlloc_after_swap hI hA hm' hi' hj' hsw1 hsw2 hrest hmi hmj huw hg1 hg2
  exact ⟨_, hA', matchingAlloc_isNearEF1 hI hA,
    Or.inr ⟨agM I i hi', agM I j hj', huw, _, hg1, _, hg2, rfl⟩,
    matchingAlloc_isNearEF1 hI hA'⟩

private theorem exchange_from_R1_impossible {I : PMRInstance} (hI : I.Valid) {m : List ℕ}
    {A : BundleAllocation (buildSection5Inst I).numAgents (buildSection5Inst I).numItems}
    (hA : IsMatchingAlloc I m A) (hmNe : m ≠ I.target)
    {w : Fin (buildSection5Inst I).numAgents} (hw : agR1 I ≠ w)
    {g : Fin (buildSection5Inst I).numItems} (hg : g ∈ A.bundle (agR1 I))
    {h : Fin (buildSection5Inst I).numItems} (hh : h ∈ A.bundle w)
    (hNear : IsNearEF1 (buildSection5Inst I).valuation (ag0 I)
      (exchangeGood A (agR1 I) w hw g hg h hh)) : False := by
  have hLenI : I.initial.length = I.n := hI.2.1.length_eq
  obtain ⟨i1, i2, hi1, hi2, h12, hdiff1, hdiff2⟩ := perm_ne_exists_two hA.1.1 hI.2.2.1 hmNe
  have hi1' : i1 < I.initial.length := by omega
  have hi2' : i2 < I.initial.length := by omega
  -- Pick `i ∈ {i1, i2}` such that `agM I i ≠ w`, so agent `1 + i` is untouched.
  have hPick : ∃ (i : ℕ) (hi : i < I.initial.length),
      agM I i hi ≠ w ∧ m.getD i 0 ≠ I.target.getD i 0 := by
    by_cases hw1 : agM I i1 hi1' = w
    · refine ⟨i2, hi2', ?_, hdiff2⟩
      intro hw2
      have := congrArg Fin.val (hw1.trans hw2.symm)
      dsimp only at this; exact h12 (by omega)
    · exact ⟨i1, hi1', hw1, hdiff1⟩
  obtain ⟨i, hi, hneW, hdiff⟩ := hPick
  have hmi := pm_getD_lt hI hA.1 hi
  have hUntouched : (exchangeGood A (agR1 I) w hw g hg h hh).bundle (agM I i hi) =
      A.bundle (agM I i hi) :=
    exchangeGood_bundle_other A hw hg hh
      (fun hEq => by have := congrArg Fin.val hEq; dsimp only at this; omega) hneW
  have hBm := hA.2.2.1 i hi hmi
  have hv1 := trigger_R1_vs_agentM hNear i hi (m.getD i 0) hmi hdiff
    (by rw [hUntouched, hBm]; simp)
    (by rw [hUntouched, hBm]; simp)
    (by rw [hUntouched, hBm]; simp)
  rw [exchangeGood_bundle_left, sec5_val_reserve1_iff] at hv1
  have hB1 := hA.2.2.2.1
  have hhNotR1 : h ∉ A.bundle (agR1 I) := fun hmem => hw (A.eq_of_mem_bundle hmem hh)
  rcases hv1 with ⟨hr1, hr2⟩ | ⟨i', hi', j', hj', _, hpair⟩
  · have hMem1 : ∀ y ∈ insert h (A.bundle (agR1 I) \ {g}),
        y = h ∨ (y ∈ A.bundle (agR1 I) ∧ y ≠ g) := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at hy
      exact hy
    rw [hB1] at hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · rcases hMem1 _ hr1 with hEq | ⟨_, hne⟩
      · exact hhNotR1 (hEq ▸ by rw [hB1]; simp)
      · exact hne rfl
    · rcases hMem1 _ hr2 with hEq | ⟨_, hne⟩
      · exact hhNotR1 (hEq ▸ by rw [hB1]; simp)
      · exact hne rfl
  · -- Any two distinct items in `insert h (A.bundle (agR1 I) \ {g})` must include one `≥ 3n`.
    have hLtH : ∀ x y : Fin (buildSection5Inst I).numItems,
        x ∈ insert h (A.bundle (agR1 I) \ {g}) →
        y ∈ insert h (A.bundle (agR1 I) \ {g}) →
        x.val < 3 * I.initial.length → y.val < 3 * I.initial.length → x = y := by
      intro x y hx hy hxlt hylt
      have hNotIn : ∀ z : Fin (buildSection5Inst I).numItems,
          z.val < 3 * I.initial.length → z ∉ A.bundle (agR1 I) \ {g} := by
        intro z hzlt hz
        have hz1 := (Finset.mem_sdiff.1 hz).1; rw [hB1] at hz1
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hz1; omega
      have hxh : x = h := by
        rcases Finset.mem_insert.1 hx with rfl | hm; · rfl
        · exact absurd hm (hNotIn x hxlt)
      have hyh : y = h := by
        rcases Finset.mem_insert.1 hy with rfl | hm; · rfl
        · exact absurd hm (hNotIn y hylt)
      exact hxh.trans hyh.symm
    rcases hpair with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have := congrArg Fin.val (hLtH _ _ hx hy (by dsimp only; omega) (by dsimp only; omega))
      dsimp only at this; omega
    · have := congrArg Fin.val (hLtH _ _ hx hy (by dsimp only; omega) (by dsimp only; omega))
      dsimp only at this; omega
    · have := congrArg Fin.val (hLtH _ _ hx hy (by dsimp only; omega) (by dsimp only; omega))
      dsimp only at this; omega

private theorem exchange_from_R2_impossible {I : PMRInstance} {m : List ℕ}
    {A : BundleAllocation (buildSection5Inst I).numAgents (buildSection5Inst I).numItems}
    (hA : IsMatchingAlloc I m A)
    {w : Fin (buildSection5Inst I).numAgents} (hw : agR2 I ≠ w)
    (hwR1 : w ≠ agR1 I)
    {g : Fin (buildSection5Inst I).numItems} (hg : g ∈ A.bundle (agR2 I))
    {h : Fin (buildSection5Inst I).numItems} (hh : h ∈ A.bundle w)
    (hNear : IsNearEF1 (buildSection5Inst I).valuation (ag0 I)
      (exchangeGood A (agR2 I) w hw g hg h hh)) : False := by
  have hUntouched : (exchangeGood A (agR2 I) w hw g hg h hh).bundle (agR1 I) =
      A.bundle (agR1 I) :=
    exchangeGood_bundle_other A hw hg hh
      (fun hEq => by have := congrArg Fin.val hEq; dsimp only at this; omega) hwR1.symm
  have hv1 := trigger_R2_vs_R1 hNear
    (by rw [hUntouched, hA.2.2.2.1]; simp)
    (by rw [hUntouched, hA.2.2.2.1]; simp)
  rw [exchangeGood_bundle_left, sec5_val_reserve2_iff] at hv1
  have hB2 := hA.2.2.2.2
  have hhNotR2 : h ∉ A.bundle (agR2 I) := fun hmem => hw (A.eq_of_mem_bundle hmem hh)
  have hhNotR1 : h ∉ A.bundle (agR1 I) := fun hmem => hwR1 (A.eq_of_mem_bundle hh hmem)
  rcases hv1 with ⟨hr3, hr4⟩ | hr1 | hr2
  · rw [hB2] at hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · rcases Finset.mem_insert.1 hr3 with hEq | hsd
      · exact hhNotR2 (hEq ▸ by rw [hB2]; simp)
      · exact (Finset.mem_sdiff.1 hsd).2 (Finset.mem_singleton_self _)
    · rcases Finset.mem_insert.1 hr4 with hEq | hsd
      · exact hhNotR2 (hEq ▸ by rw [hB2]; simp)
      · exact (Finset.mem_sdiff.1 hsd).2 (Finset.mem_singleton_self _)
  · rcases Finset.mem_insert.1 hr1 with hEq | hsd
    · exact hhNotR1 (hEq ▸ by rw [hA.2.2.2.1]; simp)
    · have hm := (Finset.mem_sdiff.1 hsd).1; rw [hB2] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm; omega
  · rcases Finset.mem_insert.1 hr2 with hEq | hsd
    · exact hhNotR1 (hEq ▸ by rw [hA.2.2.2.1]; simp)
    · have hm := (Finset.mem_sdiff.1 hsd).1; rw [hB2] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm; omega

private theorem exchangeGood_symm {n m : ℕ} (A : BundleAllocation n m) {i j : Fin n}
    (hij : i ≠ j) {g h : Fin m} (hg : g ∈ A.bundle i) (hh : h ∈ A.bundle j) :
    exchangeGood A i j hij g hg h hh = exchangeGood A j i hij.symm h hh g hg := by
  ext k x
  rcases eq_or_ne k i with rfl | hki
  · rw [exchangeGood_bundle_left, exchangeGood_bundle_right]
  · rcases eq_or_ne k j with rfl | hkj
    · rw [exchangeGood_bundle_right, exchangeGood_bundle_left]
    · rw [exchangeGood_bundle_other A hij hg hh hki hkj,
        exchangeGood_bundle_other A hij.symm hh hg hkj hki]

/-- **Soundness of one step (`main.tex:651-656`)**: from any non-target matching allocation `A`,
every valid operation must be an exchange corresponding to a valid `PMR` 4-cycle flip `m → m'`. -/
theorem validOperation_from_matching {I : PMRInstance} (hI : I.Valid) {m : List ℕ}
    {A B : BundleAllocation (buildSection5Inst I).numAgents (buildSection5Inst I).numItems}
    (hA : IsMatchingAlloc I m A) (hmNe : m ≠ I.target)
    (hOp : IsValidOperation (buildSection5Inst I).valuation
      ⟨(buildSection5Inst I).unhappy, by
        rw [buildSection5Inst_numAgents, buildSection5Inst_unhappy]; omega⟩ A B) :
    ∃ m', I.PMRStep m m' ∧ IsMatchingAlloc I m' B := by
  rcases hOp.2.1 with hTr | hEx
  · exact absurd (section5_no_valid_transfer hI hA hmNe hTr hOp.2.2) id
  · obtain ⟨u, w, huw, g, hg, h, hh, rfl⟩ := hEx
    have hNear := hOp.2.2
    -- Rule out `0`, `agR1`, and `agR2` on either side of the exchange.
    rcases agent_cases I u with rfl | ⟨i, hi, rfl⟩ | rfl | rfl
    · rw [hA.2.1] at hg; exact (Finset.notMem_empty _ hg).elim
    · rcases agent_cases I w with rfl | ⟨j, hj, rfl⟩ | rfl | rfl
      · rw [hA.2.1] at hh; exact (Finset.notMem_empty _ hh).elim
      · -- Both `u = agM I i hi` and `w = agM I j hj` with `i ≠ j`!
        have hij : i ≠ j := fun hEq => huw (Fin.ext (by simp [hEq]))
        have hmi := pm_getD_lt hI hA.1 hi
        have hmj := pm_getD_lt hI hA.1 hj
        have hUntR2 : (exchangeGood A (agM I i hi) (agM I j hj) huw g hg h hh).bundle (agR2 I) =
            A.bundle (agR2 I) :=
          exchangeGood_bundle_other A huw hg hh
            (fun hEq => by have := congrArg Fin.val hEq; dsimp only at this; omega)
            (fun hEq => by have := congrArg Fin.val hEq; dsimp only at this; omega)
        have hr3 : itR3 I ∈ (exchangeGood A _ _ huw g hg h hh).bundle (agR2 I) := by
          rw [hUntR2, hA.2.2.2.2]; simp
        have hr4 : itR4 I ∈ (exchangeGood A _ _ huw g hg h hh).bundle (agR2 I) := by
          rw [hUntR2, hA.2.2.2.2]; simp
        have hvi := trigger_agentM_vs_R2 hNear i hi hr3 hr4
        have hvj := trigger_agentM_vs_R2 hNear j hj hr3 hr4
        rw [exchangeGood_bundle_left, sec5_val_agenti_iff] at hvi
        rw [exchangeGood_bundle_right, sec5_val_agenti_iff] at hvj
        -- Helper: characterize items in `insert y (A_{1+p} \ {x})` when `y ∈ A_{1+q}` (`p ≠ q`).
        have hForce : ∀ (p : ℕ) (hp : p < I.initial.length) (q : ℕ) (hq : q < I.initial.length)
            (hpq : p ≠ q) (hmp : m.getD p 0 < I.initial.length)
            (hmq : m.getD q 0 < I.initial.length)
            (x y : Fin (buildSection5Inst I).numItems),
            x ∈ A.bundle (agM I p hp) → y ∈ A.bundle (agM I q hq) →
            (itR3 I ∈ insert y (A.bundle (agM I p hp) \ {x}) ∨
              itR4 I ∈ insert y (A.bundle (agM I p hp) \ {x}) ∨
              ∃ (r : ℕ) (hr : r < I.initial.length),
                (p, r) ∈ I.edges ∧
                itA I p hp ∈ insert y (A.bundle (agM I p hp) \ {x}) ∧
                itAB I p hp ∈ insert y (A.bundle (agM I p hp) \ {x}) ∧
                itB I r hr ∈ insert y (A.bundle (agM I p hp) \ {x})) →
            x = itB I (m.getD p 0) hmp ∧ y = itB I (m.getD q 0) hmq ∧
              (p, m.getD q 0) ∈ I.edges := by
          intro p hp q hq hpq hmp hmq x y hx hy hDisj
          have hBp := hA.2.2.1 p hp hmp
          have hBq := hA.2.2.1 q hq hmq
          have hyVals : y.val = 3 * q ∨ y.val = 3 * q + 1 ∨ y.val = 3 * (m.getD q 0) + 2 := by
            rw [hBq] at hy; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hy
            exact hy
          have hLt3n : ∀ z ∈ insert y (A.bundle (agM I p hp) \ {x}),
              z.val < 3 * I.initial.length := by
            intro z hz
            rcases Finset.mem_insert.1 hz with rfl | hsd
            · omega
            · have hz' := (Finset.mem_sdiff.1 hsd).1; rw [hBp] at hz'
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hz'; omega
          rcases hDisj with h3 | h4 | ⟨r, hr, hEdge, haIn, habIn, hbIn⟩
          · have := hLt3n _ h3; dsimp only at this; omega
          · have := hLt3n _ h4; dsimp only at this; omega
          · have hA_notY : itA I p hp ≠ y := fun hEq => by
              have := congrArg Fin.val hEq; dsimp only at this; omega
            have hAB_notY : itAB I p hp ≠ y := fun hEq => by
              have := congrArg Fin.val hEq; dsimp only at this; omega
            have hxNeA : itA I p hp ≠ x := by
              rcases Finset.mem_insert.1 haIn with hEq | hsd
              · exact absurd hEq hA_notY
              · exact fun h => (Finset.mem_sdiff.1 hsd).2 (Finset.mem_singleton.2 h)
            have hxNeAB : itAB I p hp ≠ x := by
              rcases Finset.mem_insert.1 habIn with hEq | hsd
              · exact absurd hEq hAB_notY
              · exact fun h => (Finset.mem_sdiff.1 hsd).2 (Finset.mem_singleton.2 h)
            have hxEq : x = itB I (m.getD p 0) hmp := by
              rw [hBp] at hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact absurd rfl hxNeA
              · exact absurd rfl hxNeAB
              · rfl
            have hbEqY : itB I r hr = y := by
              rcases Finset.mem_insert.1 hbIn with hEq | hsd
              · exact hEq
              · exfalso
                obtain ⟨hbP, hbNeX⟩ := Finset.mem_sdiff.1 hsd
                rw [hBp] at hbP
                simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hbP
                rcases hbP with h1 | h2 | h3
                · omega
                · omega
                · have hrEq : r = m.getD p 0 := by omega
                  subst hrEq
                  exact hbNeX (Finset.mem_singleton.2 (by rw [hxEq]))
            have hrVal := congrArg Fin.val hbEqY
            dsimp only at hrVal
            have hrEq : r = m.getD q 0 := by omega
            subst hrEq
            exact ⟨hxEq, hbEqY.symm, hEdge⟩
        obtain ⟨hgEq, hhEq, hEdgeI⟩ := hForce i hi j hj hij hmi hmj g h hg hh hvi
        obtain ⟨_, _, hEdgeJ⟩ := hForce j hj i hi hij.symm hmj hmi h g hh hg hvj
        -- Construct the swapped perfect matching `m'`.
        have hLenI : I.initial.length = I.n := hI.2.1.length_eq
        have hLm : m.length = I.n := hA.1.length_eq
        let m' := (m.set i (m.getD j 0)).set j (m.getD i 0)
        have hLm' : m'.length = I.n := by simp [m', hLm]
        have hm'_getD : ∀ k < I.n,
            m'.getD k 0 =
              if k = j then m.getD i 0 else if k = i then m.getD j 0 else m.getD k 0 := by
          intro k hk
          dsimp only [m']
          rw [List.getD_eq_getElem _ _ (by simp [hLm]; omega)]
          by_cases hkj : k = j
          · subst hkj; simp [List.getElem_set_self]
          · rw [ite_eq_right hkj, List.getElem_set_ne (Ne.symm hkj)]
            by_cases hki : k = i
            · subst hki; simp [List.getElem_set_self]
            · rw [ite_eq_right hki, List.getElem_set_ne (Ne.symm hki)]
              exact (List.getD_eq_getElem m 0 (by omega)).symm
        have hm'PM : I.IsPerfectMatching m' := by
          refine ⟨(PMRInstance.perm_range_iff_length_and_forall_mem m' I.n).2
            ⟨hLm', fun v hv => ?_⟩, fun k hk => ?_⟩
          · have hvMem : v ∈ m := hA.1.1.symm.subset (List.mem_range.2 hv)
            obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.1 hvMem
            have hkD : m.getD k 0 = v := by rw [List.getD_eq_getElem _ _ hk, hkv]
            by_cases hki : k = i
            · subst hki
              have hEq : m'[j]'(by omega) = v := by
                rw [← List.getD_eq_getElem _ 0 (by omega), hm'_getD j (by omega),
                  ite_eq_left rfl, hkD]
              exact hEq ▸ List.getElem_mem (by omega)
            · by_cases hkj : k = j
              · subst hkj
                have hEq : m'[i]'(by omega) = v := by
                  rw [← List.getD_eq_getElem _ 0 (by omega), hm'_getD i (by omega),
                    ite_eq_right hij, ite_eq_left rfl, hkD]
                exact hEq ▸ List.getElem_mem (by omega)
              · have hEq : m'[k]'(by omega) = v := by
                  rw [← List.getD_eq_getElem _ 0 (by omega), hm'_getD k (by omega),
                    ite_eq_right hkj, ite_eq_right hki, hkD]
                exact hEq ▸ List.getElem_mem (by omega)
          · have hD := hm'_getD k (by omega)
            rw [List.getD_eq_getElem _ _ hk] at hD
            rw [hD]
            by_cases hkj : k = j
            · subst hkj; simpa using hEdgeJ
            · rw [ite_eq_right hkj]
              by_cases hki : k = i
              · subst hki; simpa using hEdgeI
              · rw [ite_eq_right hki, List.getD_eq_getElem _ _ (by omega)]
                exact hA.1.2 k (by omega)
        have hsw1 : m'.getD i 0 = m.getD j 0 := by
          rw [hm'_getD i (by omega), ite_eq_right hij, ite_eq_left rfl]
        have hsw2 : m'.getD j 0 = m.getD i 0 := by
          rw [hm'_getD j (by omega), ite_eq_left rfl]
        have hrest : ∀ k < I.n, k ≠ i → k ≠ j → m'.getD k 0 = m.getD k 0 := fun k hk hki hkj => by
          rw [hm'_getD k hk, ite_eq_right hkj, ite_eq_right hki]
        have hStep : I.PMRStep m m' :=
          ⟨hA.1, hm'PM, i, j, by omega, by omega, hij, hsw1, hsw2, hrest⟩
        subst hgEq; subst hhEq
        exact ⟨m', hStep,
          matchingAlloc_after_swap hI hA hm'PM hi hj hsw1 hsw2 hrest hmi hmj huw hg hh⟩
      · rw [exchangeGood_symm] at hNear
        exact (exchange_from_R1_impossible hI hA hmNe huw.symm hh hg hNear).elim
      · rw [exchangeGood_symm] at hNear
        exact (exchange_from_R2_impossible hA huw.symm
          (fun hEq => by have := congrArg Fin.val hEq; dsimp only at this; omega) hh hg hNear).elim
    · exact (exchange_from_R1_impossible hI hA hmNe huw hg hh hNear).elim
    · rcases eq_or_ne w (agR1 I) with rfl | hwR1
      · rw [exchangeGood_symm] at hNear
        exact (exchange_from_R1_impossible hI hA hmNe huw.symm hh hg hNear).elim
      · exact (exchange_from_R2_impossible hA huw hwR1 hg hh hNear).elim

/-! ### Formalization Note Witness: Additional Unreachable EF1 Allocation (`main.tex:643`) -/

/-- Minimal `n = 2` bipartite `PMR` instance (`K_{2,2}`, `M₀ = [0, 1]`, `M* = [1, 0]`) used to
witness that `buildSection5Inst` admits an additional (unreachable) envy-free / EF1 allocation
distinct from the target matching allocation `Z` (`main.tex:643`). -/
@[expose] def sec5CounterexPMR : PMRInstance :=
  ⟨2, [(0, 0), (0, 1), (1, 0), (1, 1)], [0, 1], [1, 0]⟩

/-- Witness ownership list on `buildSection5Inst sec5CounterexPMR` (`10` items, `5` agents):
`W_0 = {a₀, ā₀, b₀, b₁, r₂}`, `W_1 = {r₃}`, `W_2 = {r₄}`, `W_3 = {a₁, ā₁}`, `W_4 = {r₁}`. -/
@[expose] def sec5AlternativeEF1Owner : List ℕ :=
  [0, 0, 0, 3, 3, 0, 4, 0, 1, 2]

/-- **Clarification of `main.tex:643`**: `sec5CounterexPMR` is a valid `PMR` instance whose
Section 5 fair-division instance admits a complete allocation `W` that is envy-free (hence EF1)
yet distinct from the target matching allocation `Z` (`W_0 ≠ ∅`). Thus `Z` is the unique
*reachable* EF1 allocation from the initial allocation, not the unique EF1 allocation globally. -/
theorem section5_alternative_ef1_allocation :
    sec5CounterexPMR.Valid ∧
    ∃ (hW : (buildSection5Inst sec5CounterexPMR).ValidOwner sec5AlternativeEF1Owner),
      let W := (buildSection5Inst sec5CounterexPMR).ownerToAlloc sec5AlternativeEF1Owner hW
      (buildSection5Inst sec5CounterexPMR).valuation.IsEnvyFree W ∧
      (buildSection5Inst sec5CounterexPMR).valuation.IsEF1 W ∧
      ¬ IsMatchingAlloc sec5CounterexPMR sec5CounterexPMR.target W := by
  have hValid : sec5CounterexPMR.Valid :=
    (PMRInstance.checkValid_eq_true_iff sec5CounterexPMR).1 (by decide)
  have hW : (buildSection5Inst sec5CounterexPMR).ValidOwner sec5AlternativeEF1Owner :=
    ((buildSection5Inst sec5CounterexPMR).checkValidOwner_eq_true_iff _).1 (by decide)
  refine ⟨hValid, hW, ?_, ?_, ?_⟩
  · -- Every agent `i ∈ {0..4}` has value `1` for her own bundle, hence `IsEnvyFree`.
    intro i j
    have hValOwn : (buildSection5Inst sec5CounterexPMR).checkValBundle
        sec5AlternativeEF1Owner i.val i.val = true := by
      have hAll : (List.range 5).all (fun k =>
          (buildSection5Inst sec5CounterexPMR).checkValBundle
            sec5AlternativeEF1Owner k k) = true := by
        decide
      exact (List.all_eq_true.1 hAll) i.val (List.mem_range.2 i.isLt)
    have h1 : (buildSection5Inst sec5CounterexPMR).valuation.val i
        (((buildSection5Inst sec5CounterexPMR).ownerToAlloc sec5AlternativeEF1Owner hW).bundle i) =
        1 :=
      ((buildSection5Inst sec5CounterexPMR).checkValBundle_eq_true_iff _ hW i i).1 hValOwn
    rw [h1]
    rcases (buildSection5Inst sec5CounterexPMR).valuation_zero_or_one i
        (((buildSection5Inst sec5CounterexPMR).ownerToAlloc sec5AlternativeEF1Owner hW).bundle j)
      with h0 | h1' <;> omega
  · exact ((buildSection5Inst sec5CounterexPMR).checkIsEF1_eq_true_iff _ hW).1 (by decide)
  · intro hMatch
    have h0in : (⟨0, by decide⟩ : Fin (buildSection5Inst sec5CounterexPMR).numItems) ∈
        ((buildSection5Inst sec5CounterexPMR).ownerToAlloc sec5AlternativeEF1Owner hW).bundle
          ⟨0, by decide⟩ :=
      ((buildSection5Inst sec5CounterexPMR).mem_ownerToAlloc_iff _ hW _ _).2 rfl
    rw [hMatch.2.1] at h0in
    exact Finset.notMem_empty _ h0in

/-! ### Exact Equivalence and Theorem 5.1 (`thm_pspace`) -/

/-- Exact yes/no equivalence between `PMRLang` and `EF1RestorationExchangeLang` under `pmrToEF1`. -/
theorem mem_pmrToEF1_iff (I : PMRInstance) :
    I ∈ PMRLang ↔ pmrToEF1 I ∈ EF1RestorationExchangeLang := by
  by_cases hV : I.checkValid = true
  · rw [pmrToEF1_of_checkValid hV]
    have hI : I.Valid := (PMRInstance.checkValid_eq_true_iff I).1 hV
    have hWF := buildSection5Inst_wellFormed I hI
    have hInit := buildSection5Inst_validOwner_initial I hI
    let A₀ := (buildSection5Inst I).ownerToAlloc (buildSection5Inst I).initial hInit
    have hM0 : IsMatchingAlloc I I.initial A₀ := matchingAlloc_initial I hI
    have hu : (buildSection5Inst I).unhappy < (buildSection5Inst I).numAgents := hWF.1
    have hNear0 :
        IsNearEF1 (buildSection5Inst I).valuation ⟨(buildSection5Inst I).unhappy, hu⟩ A₀ :=
      matchingAlloc_isNearEF1 hI hM0
    constructor
    · rintro ⟨_, hReach⟩
      refine ⟨hu, hInit, hWF.2.1, hNear0, ?_⟩
      -- Induction along `PMRStep` path from `I.initial` to `I.target`.
      have hLift : ∀ m, Relation.ReflTransGen I.PMRStep I.initial m →
          ∃ A, IsMatchingAlloc I m A ∧
            Relation.ReflTransGen
              (IsValidOperation (buildSection5Inst I).valuation ⟨(buildSection5Inst I).unhappy, hu⟩)
              A₀ A := by
        intro m hR
        induction hR with
        | refl => exact ⟨A₀, hM0, .refl⟩
        | tail _ hStep ih =>
          obtain ⟨A, hMA, hPath⟩ := ih
          obtain ⟨A', hMA', hOp⟩ := pmrStep_to_validOperation hI hMA hStep
          exact ⟨A', hMA', hPath.tail hOp⟩
      obtain ⟨B, hMB, hPath⟩ := hLift I.target hReach
      exact ⟨B, hPath, (matchingAlloc_isEF1_iff hI hMB).2 rfl⟩
    · rintro ⟨_, _, _, _, B, hReach, hEF1⟩
      refine ⟨hI, ?_⟩
      -- Soundness: along any valid-operation path from `A₀`, either `I.target` is already
      -- `PMR`-reachable or the current allocation is a reachable matching allocation.
      have hInv : ∀ C,
          Relation.ReflTransGen
            (IsValidOperation (buildSection5Inst I).valuation ⟨(buildSection5Inst I).unhappy, hu⟩)
            A₀ C →
          Relation.ReflTransGen I.PMRStep I.initial I.target ∨
            ∃ m, IsMatchingAlloc I m C ∧ Relation.ReflTransGen I.PMRStep I.initial m := by
        intro C hR
        induction hR with
        | refl => exact Or.inr ⟨I.initial, hM0, .refl⟩
        | tail _ hOp ih =>
          rcases ih with hDone | ⟨m, hMC, hPMR⟩
          · exact Or.inl hDone
          · by_cases hmT : m = I.target
            · exact Or.inl (hmT ▸ hPMR)
            · obtain ⟨m', hStep, hMC'⟩ := validOperation_from_matching hI hMC hmT hOp
              exact Or.inr ⟨m', hMC', hPMR.tail hStep⟩
      rcases hInv B hReach with hDone | ⟨m, hMB, hPMR⟩
      · exact hDone
      · have hmEq : m = I.target := (matchingAlloc_isEF1_iff hI hMB).1 hEF1
        exact hmEq ▸ hPMR
  · rw [pmrToEF1_of_not_checkValid hV]
    constructor
    · rintro ⟨hI, _⟩
      exact absurd ((PMRInstance.checkValid_eq_true_iff I).2 hI) hV
    · intro hMem
      exact absurd hMem noEF1ExchangeInst_not_mem

/-- `PMRLang` polynomial-time reduces to `EF1RestorationExchangeLang` via the Section 5
construction `pmrToEF1`. -/
theorem polyTimeReducible_PMR_EF1RestorationExchange :
    PolyTimeReducible encPMRInstance encMonotoneBinaryInstance PMRLang EF1RestorationExchangeLang :=
  ⟨pmrToEF1, computableInPolyTime_pmrToEF1, mem_pmrToEF1_iff⟩

/-- **Theorem 5.1 (`thm:pspace`, `main.tex:549-661`)**: `EF1-Restoration` with monotone binary
valuations under valid transfers and exchanges preserving near-EF1 is `PSPACEComplete`
(proved unconditionally under standard Lean axioms). -/
theorem thm_pspace :
    PSPACEComplete encMonotoneBinaryInstance EF1RestorationExchangeLang :=
  ⟨ef1RestorationExchangeLang_mem_PSPACE,
    pmr_pspaceComplete.2.trans polyTimeReducible_PMR_EF1RestorationExchange⟩

end Papers.arxiv_2410_14421
