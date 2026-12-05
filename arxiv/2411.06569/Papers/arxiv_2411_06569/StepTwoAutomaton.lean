module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G V Sumukha Bharadwaj, S Raja, "Randomized
   Black-Box PIT for Small Depth +-Regular Non-commutative Circuits", arXiv:2411.06569,
   https://arxiv.org/abs/2411.06569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06569.StepTwoBase

import Mathlib.Algebra.BigOperators.Fin

/-!
# Step 2: Multi-block output, Lemma `chi signature lemma`, and diagram self-loop witness

This module completes Section 3.2 (`main.tex:780-805`, `Product_sparsification.pdf`) of
`arXiv:2411.06569` unconditionally under standard Lean axioms:

1. `stepTwoAutomaton_output_xiPatterns`: exact multi-block output of the `(4s - 1)`-state
   `stepTwoAutomaton` on a concatenation of `D₂` `XiPattern`s.
2. **Lemma `chi signature lemma`** (`main.tex:797-800`, with the typo `= 0` fixed to `≠ 0`):
   on any structured polynomial `f̂₁ = ∑ i, ∏ j, Q_{i,j}` with homogeneous `XiPattern` factors
   (`s - 1 ≤ D₂`, `3 ≤ s`), the automaton outputs `f̂'₁ = ∑_{|J| = s - 1} χ_J · g_J` and
   satisfies `f̂₁ ≠ 0 ↔ f̂'₁ ≠ 0` (`chi_signature_lemma`).
3. `literal_fig_product_sparsification_selfloop_defect`: explicit witness justifying the `r.1 > 0`
   guard on `Pos`-state self-loops repairing the literal `Product_sparsification.pdf` diagram.
-/

public section

namespace Papers.arxiv_2411_06569

open FreeAlgebra Finset

/-! ### Part 1: Prefix-step helpers and multi-block output (`main.tex:798`) -/

/-- Lifting `sparsifyProd` across an appended last factor not in `J`. -/
private theorem stepTwo_sp_cast_not {K : Type*} [CommSemiring K] {s m : ℕ}
    (ps : Fin (m + 1) → XiPattern s) (J : Finset (Fin m)) :
    let castEmb : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
    liftZetaAlg (sparsifyProd
      (fun j : Fin (m + 1) => FreeMonoid.lift (FreeAlgebra.ι K) (ps j).toWord)
      (J.map castEmb)) =
    liftZetaAlg (sparsifyProd
      (fun j : Fin m => FreeMonoid.lift (FreeAlgebra.ι K) (ps j.castSucc).toWord) J) *
      (liftZetaCoeff (abelianize (FreeMonoid.lift (FreeAlgebra.ι K)
        (ps (Fin.last m)).toWord : FreeAlgebra K (Fin s))) • 1) := by
  classical
  dsimp only
  let castEmb : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
  have hofFn : (List.ofFn fun j : Fin (m + 1) =>
      if j ∈ J.map castEmb then
        liftToCommScalars (FreeMonoid.lift (FreeAlgebra.ι K) (ps j).toWord)
      else algebraMap (MvPolynomial (Fin s) K) _
        (abelianize (FreeMonoid.lift (FreeAlgebra.ι K) (ps j).toWord :
          FreeAlgebra K (Fin s)))) =
    (List.ofFn fun j : Fin m =>
      if j ∈ J then
        liftToCommScalars (FreeMonoid.lift (FreeAlgebra.ι K) (ps j.castSucc).toWord)
      else algebraMap (MvPolynomial (Fin s) K) _
        (abelianize (FreeMonoid.lift (FreeAlgebra.ι K) (ps j.castSucc).toWord :
          FreeAlgebra K (Fin s)))) ++
      [algebraMap (MvPolynomial (Fin s) K) _
        (abelianize (FreeMonoid.lift (FreeAlgebra.ι K) (ps (Fin.last m)).toWord :
          FreeAlgebra K (Fin s)))] := by
    refine List.ext_getElem (by simp) fun i h1 _ => ?_
    simp only [List.length_ofFn] at h1
    rw [List.getElem_ofFn]
    by_cases hi : i < m
    · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
      have hmem : (⟨i, h1⟩ : Fin (m + 1)) ∈ J.map castEmb ↔ (⟨i, hi⟩ : Fin m) ∈ J := by
        simp only [Finset.mem_map, castEmb, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨a, ha, heq⟩ => by convert ha; exact (congrArg Fin.val heq).symm,
          fun h => ⟨⟨i, hi⟩, h, rfl⟩⟩
      simp only [hmem]; rfl
    · have him : i = m := by omega
      subst i
      rw [List.getElem_append_right (by simp)]
      have hnot : (⟨m, h1⟩ : Fin (m + 1)) ∉ J.map castEmb := by
        intro h; rcases Finset.mem_map.mp h with ⟨x, _, hx⟩
        exact Fin.castSucc_ne_last x hx
      simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero, hnot, ↓reduceIte]
      rfl
  rw [sparsifyProd_eq_prod, sparsifyProd_eq_prod, hofFn, List.prod_append, List.prod_singleton,
    map_mul, liftZetaAlg_algebraMap]

/-- Lifting `sparsifyProd` across an appended last factor included in `J`. -/
private theorem stepTwo_sp_cast_in {K : Type*} [CommSemiring K] {s m : ℕ}
    (ps : Fin (m + 1) → XiPattern s) (J : Finset (Fin m)) :
    let castEmb : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
    liftZetaAlg (sparsifyProd
      (fun j : Fin (m + 1) => FreeMonoid.lift (FreeAlgebra.ι K) (ps j).toWord)
      (insert (Fin.last m) (J.map castEmb))) =
    liftZetaAlg (sparsifyProd
      (fun j : Fin m => FreeMonoid.lift (FreeAlgebra.ι K) (ps j.castSucc).toWord) J) *
      FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) (ps (Fin.last m)).toWord := by
  classical
  dsimp only
  let castEmb : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
  have hofFn : (List.ofFn fun j : Fin (m + 1) =>
      if j ∈ insert (Fin.last m) (J.map castEmb) then
        liftToCommScalars (FreeMonoid.lift (FreeAlgebra.ι K) (ps j).toWord)
      else algebraMap (MvPolynomial (Fin s) K) _
        (abelianize (FreeMonoid.lift (FreeAlgebra.ι K) (ps j).toWord :
          FreeAlgebra K (Fin s)))) =
    (List.ofFn fun j : Fin m =>
      if j ∈ J then
        liftToCommScalars (FreeMonoid.lift (FreeAlgebra.ι K) (ps j.castSucc).toWord)
      else algebraMap (MvPolynomial (Fin s) K) _
        (abelianize (FreeMonoid.lift (FreeAlgebra.ι K) (ps j.castSucc).toWord :
          FreeAlgebra K (Fin s)))) ++
      [liftToCommScalars (FreeMonoid.lift (FreeAlgebra.ι K) (ps (Fin.last m)).toWord)] := by
    refine List.ext_getElem (by simp) fun i h1 _ => ?_
    simp only [List.length_ofFn] at h1
    rw [List.getElem_ofFn]
    by_cases hi : i < m
    · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
      have hmem : (⟨i, h1⟩ : Fin (m + 1)) ∈ insert (Fin.last m) (J.map castEmb) ↔
          (⟨i, hi⟩ : Fin m) ∈ J := by
        simp only [Finset.mem_insert, Finset.mem_map, castEmb, Function.Embedding.coeFn_mk]
        constructor
        · rintro (h | ⟨a, ha, heq⟩)
          · exfalso; have := congrArg Fin.val h; simp at this; omega
          · convert ha; exact (congrArg Fin.val heq).symm
        · intro h; exact Or.inr ⟨⟨i, hi⟩, h, rfl⟩
      simp only [hmem]; rfl
    · have him : i = m := by omega
      subst i
      rw [List.getElem_append_right (by simp)]
      have hmem : (⟨m, h1⟩ : Fin (m + 1)) ∈ insert (Fin.last m) (J.map castEmb) :=
        Finset.mem_insert_self (Fin.last m) _
      simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero, hmem, ↓reduceIte]
      rfl
  rw [sparsifyProd_eq_prod, sparsifyProd_eq_prod, hofFn, List.prod_append, List.prod_singleton,
    map_mul, liftToCommScalars_monomial, liftZetaAlg_monomial]

/-- Updating `partialChiMonomial` when the appended last factor is commutative (`∉ J`). -/
private theorem stepTwo_chi_cast_not {K : Type*} [CommSemiring K] {s m : ℕ}
    (J : Finset (Fin m)) (hc : #J < s) :
    let castEmb : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
    partialChiMonomial K (J.map castEmb) (by rwa [Finset.card_map]) =
      partialChiMonomial K J hc * MvPolynomial.X (Sum.inr ⟨#J, hc⟩) := by
  classical
  dsimp only
  let castEmb : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
  rw [partialChiMonomial_eq, partialChiMonomial_eq]
  have hnot_last : Fin.last m ∉ J.map castEmb := by
    intro h; rcases Finset.mem_map.mp h with ⟨x, _, hx⟩
    exact Fin.castSucc_ne_last x hx
  have hfilt : (Finset.univ.filter fun j : Fin (m + 1) => j ∉ J.map castEmb) =
      insert (Fin.last m) ((Finset.univ.filter fun j : Fin m => j ∉ J).map castEmb) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_map, castEmb]
    cases j using Fin.lastCases
    · simp only [true_or, iff_true]; exact Finset.mem_map.not.mp hnot_last
    · rename_i j'
      have hne : j'.castSucc ≠ Fin.last m := Fin.castSucc_ne_last j'
      simp [hne, Fin.castSucc_inj]
  have hnot_mem_map :
      Fin.last m ∉ (Finset.univ.filter fun j : Fin m => j ∉ J).map castEmb := by
    intro h
    rcases Finset.mem_map.mp h with ⟨x, _, hx⟩
    exact Fin.castSucc_ne_last x hx
  rw [hfilt, Finset.prod_insert hnot_mem_map, Finset.prod_map, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    congr 2; ext; dsimp [castEmb]
    have heq : ((J.map castEmb).filter fun u => u < j.castSucc) =
        (J.filter fun u => u < j).map castEmb := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_map, castEmb, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hlt⟩; exact ⟨a, ⟨ha, hlt⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hlt⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hlt⟩
    rw [heq, Finset.card_map]
  · congr 2; ext; dsimp
    have heq : ((J.map castEmb).filter fun u => u < Fin.last m) = J.map castEmb := by
      ext u; simp only [Finset.mem_filter, and_iff_left_iff_imp, Finset.mem_map]
      rintro ⟨a, _, rfl⟩; exact Fin.castSucc_lt_last a
    rw [heq, Finset.card_map]

/-- Updating `partialChiMonomial` when the appended last factor is non-commutative (`∈ J`). -/
private theorem stepTwo_chi_cast_in {K : Type*} [CommSemiring K] {s m : ℕ}
    (J : Finset (Fin m)) (hc : #J + 1 < s) :
    let castEmb : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
    partialChiMonomial K (insert (Fin.last m) (J.map castEmb))
      (by
        have hnot : Fin.last m ∉ J.map castEmb := by
          intro h; rcases Finset.mem_map.mp h with ⟨x, _, hx⟩; exact Fin.castSucc_ne_last x hx
        rw [Finset.card_insert_of_notMem hnot, Finset.card_map]; exact hc) =
      partialChiMonomial K J (by omega) := by
  classical
  dsimp only
  let castEmb : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
  rw [partialChiMonomial_eq, partialChiMonomial_eq]
  have hfilt : (Finset.univ.filter fun j : Fin (m + 1) =>
        j ∉ insert (Fin.last m) (J.map castEmb)) =
      (Finset.univ.filter fun j : Fin m => j ∉ J).map castEmb := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or,
      Finset.mem_map, castEmb]
    cases j using Fin.lastCases
    · simp
    · rename_i j'
      simp [Fin.castSucc_ne_last, Fin.castSucc_inj]
  rw [hfilt, Finset.prod_map]
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 2; ext; dsimp [castEmb]
  have heq : ((insert (Fin.last m) (J.map castEmb)).filter fun u => u < j.castSucc) =
      (J.filter fun u => u < j).map castEmb := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_map, castEmb]
    constructor
    · rintro ⟨rfl | ⟨a, ha, rfl⟩, hlt⟩
      · exact (not_lt_of_ge (le_of_lt (Fin.castSucc_lt_last j)) hlt).elim
      · exact ⟨a, ⟨ha, hlt⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hlt⟩, rfl⟩
      exact ⟨Or.inr ⟨a, ha, rfl⟩, hlt⟩
  rw [heq, Finset.card_map]

/-- Target state vector of `stepTwoAutomaton` after processing `m` `XiPattern`s. -/
private noncomputable def stepTwoPrefixVal {K : Type*} [CommSemiring K] {s m : ℕ}
    (ps : Fin m → XiPattern s) : StepTwoState s → StepTwoAlg K s
  | .start => if m = 0 then 1 else 0
  | .commZero _ => 0
  | .ncZero _ => 0
  | .commPos k =>
    if hm : 0 < m then
      ∑ J ∈ ((Finset.univ : Finset (Fin m)).powersetCard k.1).attach,
        if (⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ : Fin m) ∉ J.1 then
          partialChiMonomial K J.1 (by rw [(Finset.mem_powersetCard.mp J.2).2]; exact k.2) •
            liftZetaAlg (sparsifyProd
              (fun j => FreeMonoid.lift (FreeAlgebra.ι K) (ps j).toWord) J.1)
        else 0
    else 0
  | .ncPos k =>
    if hm : 0 < m then
      ∑ J ∈ ((Finset.univ : Finset (Fin m)).powersetCard (k.1 + 1)).attach,
        if (⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ : Fin m) ∈ J.1 then
          partialChiMonomial (s := s) K J.1
            (by have hk := k.2; rw [(Finset.mem_powersetCard.mp J.2).2]; omega) •
            liftZetaAlg (sparsifyProd
              (fun j => FreeMonoid.lift (FreeAlgebra.ι K) (ps j).toWord) J.1)
        else 0
    else 0

/-- Induction step at `q = .commPos r` for `stepTwoAutomaton_output_xiPatterns`. -/
private theorem stepTwo_step_commPos {K : Type*} [CommSemiring K] {s m : ℕ} (hs : 3 ≤ s)
    (ps : Fin (m + 1) → XiPattern s) (r : Fin s) :
    let wLast := (ps (Fin.last m)).toWord
    let cLast : StepTwoAlg K s :=
      (MvPolynomial.X (Sum.inr r) *
        liftZetaCoeff (abelianize (FreeMonoid.lift (FreeAlgebra.ι K) wLast :
          FreeAlgebra K (Fin s)))) • 1
    (if m = 0 then (stepTwoAutomaton K s hs).evalWord wLast .start (.commPos r) else 0) +
      stepTwoPrefixVal (K := K) (fun j : Fin m => ps j.castSucc) (.commPos r) * cLast +
      (if hr0 : 0 < r.1 then
        stepTwoPrefixVal (K := K) (fun j : Fin m => ps j.castSucc) (.ncPos ⟨r.1 - 1, by omega⟩) *
          cLast
      else 0) =
      stepTwoPrefixVal (K := K) ps (.commPos r) := by
  classical
  dsimp only
  have hlast := stepTwoAutomaton_evalWord_xiPattern (K := K) hs (ps (Fin.last m))
  let castEmb : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
  cases m with
  | zero =>
    simp only [↓reduceIte, hlast.1, stepTwoPrefixVal, Nat.lt_irrefl, ↓reduceDIte, zero_mul,
      dite_eq_ite, ite_self, add_zero, Nat.zero_lt_succ, Nat.sub_self]
    by_cases hr0 : r.1 = 0
    · have hs0 : 0 < s := by omega
      have hr_eq : r = ⟨0, hs0⟩ := Fin.ext hr0
      rw [hr_eq]
      simp only [↓reduceIte]
      have hmem0 : (∅ : Finset (Fin 1)) ∈ (Finset.univ : Finset (Fin 1)).powersetCard 0 :=
        Finset.mem_powersetCard.mpr ⟨Finset.empty_subset _, by simp⟩
      rw [Finset.sum_eq_single_of_mem ⟨∅, hmem0⟩ (Finset.mem_attach _ _)]
      · simp only [Finset.notMem_empty, not_false_eq_true, ↓reduceIte]
        rw [partialChiMonomial_eq, sparsifyProd_eq_prod]
        have hfilt0 : (Finset.univ.filter fun j : Fin 1 => j ∉ (∅ : Finset (Fin 1))) = {0} := by
          ext j; fin_cases j; simp
        rw [hfilt0, Finset.prod_singleton]
        have hofFn0 : (List.ofFn fun j : Fin 1 =>
            if j ∈ (∅ : Finset (Fin 1)) then
              liftToCommScalars (FreeMonoid.lift (FreeAlgebra.ι K) (ps j).toWord)
            else algebraMap (MvPolynomial (Fin s) K) _
              (abelianize (FreeMonoid.lift (FreeAlgebra.ι K) (ps j).toWord :
                FreeAlgebra K (Fin s)))).prod =
          algebraMap (MvPolynomial (Fin s) K) _
            (abelianize (FreeMonoid.lift (FreeAlgebra.ι K) (ps (Fin.last 0)).toWord :
              FreeAlgebra K (Fin s))) := by
          simp [List.ofFn_succ, Fin.last]
        rw [hofFn0, liftZetaAlg_algebraMap, smul_smul]; rfl
      · intro J _ hne
        have hcard : #J.1 = 0 := (Finset.mem_powersetCard.mp J.2).2
        exact (hne (Subtype.ext (Finset.card_eq_zero.mp hcard))).elim
    · have hne : StepTwoState.commPos r ≠ StepTwoState.commPos ⟨0, by omega⟩ := fun h =>
        hr0 (congrArg Fin.val (StepTwoState.commPos.inj h))
      simp only [hne, ↓reduceIte, reduceCtorEq]
      symm
      refine Finset.sum_eq_zero fun J _ => ?_
      have hcard := (Finset.mem_powersetCard.mp J.2).2
      have hle : #J.1 ≤ 1 := (Finset.card_le_univ _).trans (by simp)
      have h1 : r.1 = 1 := by omega
      have hJ_univ : J.1 = Finset.univ := Finset.eq_univ_of_card J.1 (by simp [hcard, h1])
      simp [hJ_univ]
  | succ m' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
    have hnc_val :
        (if hr0 : 0 < r.1 then
          stepTwoPrefixVal (K := K) (fun j : Fin (m' + 1) => ps j.castSucc)
            (.ncPos ⟨r.1 - 1, by omega⟩) *
            ((MvPolynomial.X (Sum.inr r) *
              liftZetaCoeff (abelianize (FreeMonoid.lift (FreeAlgebra.ι K)
                (ps (Fin.last (m' + 1))).toWord : FreeAlgebra K (Fin s)))) • 1)
        else 0) =
        (∑ J ∈ ((Finset.univ : Finset (Fin (m' + 1))).powersetCard r.1).attach,
          if (⟨m', Nat.lt_succ_self m'⟩ : Fin (m' + 1)) ∈ J.1 then
            partialChiMonomial K J.1 (by rw [(Finset.mem_powersetCard.mp J.2).2]; exact r.2) •
              liftZetaAlg (sparsifyProd
                (fun j => FreeMonoid.lift (FreeAlgebra.ι K) (ps j.castSucc).toWord) J.1)
          else 0) *
          ((MvPolynomial.X (Sum.inr r) *
            liftZetaCoeff (abelianize (FreeMonoid.lift (FreeAlgebra.ι K)
              (ps (Fin.last (m' + 1))).toWord : FreeAlgebra K (Fin s)))) • 1) := by
      by_cases hr0 : 0 < r.1
      · simp only [hr0, ↓reduceDIte, stepTwoPrefixVal, Nat.zero_lt_succ]
        have hr1 : r.1 - 1 + 1 = r.1 := by omega
        congr 1
        refine Finset.sum_bij (fun J _ =>
            ⟨J.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
              by rw [(Finset.mem_powersetCard.mp J.2).2, hr1]⟩⟩)
          (fun _ _ => Finset.mem_attach _ _)
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun J _ => ⟨⟨J.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            by rw [(Finset.mem_powersetCard.mp J.2).2]; exact hr1.symm⟩⟩,
            Finset.mem_attach _ _, rfl⟩)
          (fun _ _ => by simp only [Nat.add_sub_cancel])
      · simp only [hr0, ↓reduceDIte]
        symm
        rw [Finset.sum_eq_zero, zero_mul]
        intro J _
        have hcard : #J.1 = 0 := by rw [(Finset.mem_powersetCard.mp J.2).2]; omega
        have hempty : J.1 = ∅ := Finset.card_eq_zero.mp hcard
        simp [hempty]
    rw [hnc_val]
    simp only [stepTwoPrefixVal, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
    rw [← add_mul, ← Finset.sum_add_distrib]
    have hcombine : (∑ J ∈ ((Finset.univ : Finset (Fin (m' + 1))).powersetCard r.1).attach,
        ((if (⟨m', Nat.lt_succ_self m'⟩ : Fin (m' + 1)) ∉ J.1 then
            partialChiMonomial K J.1 (by rw [(Finset.mem_powersetCard.mp J.2).2]; exact r.2) •
              liftZetaAlg (sparsifyProd
                (fun j => FreeMonoid.lift (FreeAlgebra.ι K) (ps j.castSucc).toWord) J.1)
          else 0) +
         (if (⟨m', Nat.lt_succ_self m'⟩ : Fin (m' + 1)) ∈ J.1 then
            partialChiMonomial K J.1 (by rw [(Finset.mem_powersetCard.mp J.2).2]; exact r.2) •
              liftZetaAlg (sparsifyProd
                (fun j => FreeMonoid.lift (FreeAlgebra.ι K) (ps j.castSucc).toWord) J.1)
          else 0))) =
        ∑ J ∈ ((Finset.univ : Finset (Fin (m' + 1))).powersetCard r.1).attach,
          partialChiMonomial K J.1 (by rw [(Finset.mem_powersetCard.mp J.2).2]; exact r.2) •
            liftZetaAlg (sparsifyProd
              (fun j => FreeMonoid.lift (FreeAlgebra.ι K) (ps j.castSucc).toWord) J.1) :=
      Finset.sum_congr rfl fun J _ => by
        by_cases h : (⟨m', Nat.lt_succ_self m'⟩ : Fin (m' + 1)) ∈ J.1 <;> simp [h]
    rw [hcombine, Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_bij (fun J _ =>
        ⟨J.1.map castEmb, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          by rw [Finset.card_map, (Finset.mem_powersetCard.mp J.2).2]⟩⟩)
      (fun J _ => Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, by
        intro h; rcases Finset.mem_map.mp h with ⟨x, _, hx⟩
        exact Fin.castSucc_ne_last x hx⟩)
      (fun _ _ _ _ h => Subtype.ext (Finset.map_injective castEmb (congrArg Subtype.val h)))
      (fun J hJ => by
        have hnot : Fin.last (m' + 1) ∉ J.1 := (Finset.mem_filter.mp hJ).2
        let J0 : Finset (Fin (m' + 1)) := J.1.preimage castEmb castEmb.injective.injOn
        have hJ0_map : J0.map castEmb = J.1 := by
          ext x; simp only [Finset.mem_map, J0, Finset.mem_preimage]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro hx
            cases x using Fin.lastCases
            · exact (hnot hx).elim
            · rename_i a; exact ⟨a, hx, rfl⟩
        have hJ0_card : #J0 = r.1 := by
          have := congrArg Finset.card hJ0_map
          rw [Finset.card_map, (Finset.mem_powersetCard.mp J.2).2] at this
          exact this
        exact ⟨⟨J0, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJ0_card⟩⟩,
          Finset.mem_attach _ _, Subtype.ext hJ0_map⟩)
      (fun J _ => by
        have hc := (Finset.mem_powersetCard.mp J.2).2
        rw [stepTwo_sp_cast_not ps J.1, stepTwo_chi_cast_not J.1 (by rw [hc]; exact r.2)]
        have hr_eq : (⟨#J.1, by rw [hc]; exact r.2⟩ : Fin s) = r := Fin.ext hc
        rw [hr_eq, smul_mul_smul_comm, mul_one, Algebra.mul_smul_comm, mul_one, smul_smul,
          mul_assoc])

/-- Induction step at `q = .ncPos r` for `stepTwoAutomaton_output_xiPatterns`. -/
private theorem stepTwo_step_ncPos {K : Type*} [CommSemiring K] {s m : ℕ} (hs : 3 ≤ s)
    (ps : Fin (m + 1) → XiPattern s) (r : Fin (s - 1)) :
    let wLast := (ps (Fin.last m)).toWord
    let ncLast : StepTwoAlg K s := FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) wLast
    (if m = 0 then (stepTwoAutomaton K s hs).evalWord wLast .start (.ncPos r) else 0) +
      stepTwoPrefixVal (K := K) (fun j : Fin m => ps j.castSucc) (.commPos ⟨r.1, by omega⟩) *
        ncLast +
      (if hr0 : 0 < r.1 then
        stepTwoPrefixVal (K := K) (fun j : Fin m => ps j.castSucc) (.ncPos ⟨r.1 - 1, by omega⟩) *
          ncLast
      else 0) =
      stepTwoPrefixVal (K := K) ps (.ncPos r) := by
  classical
  dsimp only
  have hlast := stepTwoAutomaton_evalWord_xiPattern (K := K) hs (ps (Fin.last m))
  let castEmb : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
  cases m with
  | zero =>
    simp only [↓reduceIte, hlast.1, stepTwoPrefixVal, Nat.lt_irrefl, ↓reduceDIte, zero_mul,
      dite_eq_ite, ite_self, add_zero, reduceCtorEq, Nat.zero_lt_succ, Nat.sub_self]
    by_cases hr0 : r.1 = 0
    · have hs1 : 0 < s - 1 := by omega
      have hr_eq : r = ⟨0, hs1⟩ := Fin.ext hr0
      rw [hr_eq]
      simp only [↓reduceIte]
      have hmem1 : (Finset.univ : Finset (Fin 1)) ∈ (Finset.univ : Finset (Fin 1)).powersetCard 1 :=
        Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl _, by simp⟩
      rw [Finset.sum_eq_single_of_mem ⟨Finset.univ, hmem1⟩ (Finset.mem_attach _ _)]
      · simp only [Finset.mem_univ, ↓reduceIte]
        rw [partialChiMonomial_eq]
        have hfilt : (Finset.univ.filter fun j : Fin 1 => j ∉ (Finset.univ : Finset (Fin 1))) =
            ∅ := by ext j; simp
        rw [hfilt, Finset.prod_empty, one_smul, sparsifyProd_eq_prod]
        simp only [Finset.mem_univ, ↓reduceIte, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
          List.prod_nil, mul_one, liftToCommScalars_monomial, liftZetaAlg_monomial]; rfl
      · intro J _ hne
        have hcard : #J.1 = 1 := (Finset.mem_powersetCard.mp J.2).2
        exact (hne (Subtype.ext (Finset.eq_univ_of_card J.1 (by simp [hcard])))).elim
    · have hne : StepTwoState.ncPos r ≠ StepTwoState.ncPos ⟨0, by omega⟩ := fun h =>
        hr0 (congrArg Fin.val (StepTwoState.ncPos.inj h))
      simp only [hne, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun J _ => ?_
      have hcard := (Finset.mem_powersetCard.mp J.2).2
      have hle : #J.1 ≤ 1 := (Finset.card_le_univ _).trans (by simp)
      omega
  | succ m' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
    have hnc_val :
        (if hr0 : 0 < r.1 then
          stepTwoPrefixVal (K := K) (fun j : Fin (m' + 1) => ps j.castSucc)
            (.ncPos ⟨r.1 - 1, by omega⟩) *
            FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) (ps (Fin.last (m' + 1))).toWord
        else 0) =
        (∑ J ∈ ((Finset.univ : Finset (Fin (m' + 1))).powersetCard r.1).attach,
          if (⟨m', Nat.lt_succ_self m'⟩ : Fin (m' + 1)) ∈ J.1 then
            partialChiMonomial (s := s) K J.1
              (by have hr2 := r.2; rw [(Finset.mem_powersetCard.mp J.2).2]; omega) •
              liftZetaAlg (sparsifyProd
                (fun j => FreeMonoid.lift (FreeAlgebra.ι K) (ps j.castSucc).toWord) J.1)
          else 0) *
          FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) (ps (Fin.last (m' + 1))).toWord := by
      by_cases hr0 : 0 < r.1
      · simp only [hr0, ↓reduceDIte, stepTwoPrefixVal, Nat.zero_lt_succ]
        have hr1 : r.1 - 1 + 1 = r.1 := by omega
        congr 1
        refine Finset.sum_bij (fun J _ =>
            ⟨J.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
              by rw [(Finset.mem_powersetCard.mp J.2).2, hr1]⟩⟩)
          (fun _ _ => Finset.mem_attach _ _)
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun J _ => ⟨⟨J.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            by rw [(Finset.mem_powersetCard.mp J.2).2]; exact hr1.symm⟩⟩,
            Finset.mem_attach _ _, rfl⟩)
          (fun _ _ => by simp only [Nat.add_sub_cancel])
      · simp only [hr0, ↓reduceDIte]
        symm
        rw [Finset.sum_eq_zero, zero_mul]
        intro J _
        have hcard : #J.1 = 0 := by rw [(Finset.mem_powersetCard.mp J.2).2]; omega
        have hempty : J.1 = ∅ := Finset.card_eq_zero.mp hcard
        simp [hempty]
    rw [hnc_val]
    simp only [stepTwoPrefixVal, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
    rw [← add_mul, ← Finset.sum_add_distrib]
    have hcombine : (∑ J ∈ ((Finset.univ : Finset (Fin (m' + 1))).powersetCard r.1).attach,
        ((if (⟨m', Nat.lt_succ_self m'⟩ : Fin (m' + 1)) ∉ J.1 then
            partialChiMonomial (s := s) K J.1
              (by have hr2 := r.2; rw [(Finset.mem_powersetCard.mp J.2).2]; omega) •
              liftZetaAlg (sparsifyProd
                (fun j => FreeMonoid.lift (FreeAlgebra.ι K) (ps j.castSucc).toWord) J.1)
          else 0) +
         (if (⟨m', Nat.lt_succ_self m'⟩ : Fin (m' + 1)) ∈ J.1 then
            partialChiMonomial (s := s) K J.1
              (by have hr2 := r.2; rw [(Finset.mem_powersetCard.mp J.2).2]; omega) •
              liftZetaAlg (sparsifyProd
                (fun j => FreeMonoid.lift (FreeAlgebra.ι K) (ps j.castSucc).toWord) J.1)
          else 0))) =
        ∑ J ∈ ((Finset.univ : Finset (Fin (m' + 1))).powersetCard r.1).attach,
          partialChiMonomial (s := s) K J.1
            (by have hr2 := r.2; rw [(Finset.mem_powersetCard.mp J.2).2]; omega) •
            liftZetaAlg (sparsifyProd
              (fun j => FreeMonoid.lift (FreeAlgebra.ι K) (ps j.castSucc).toWord) J.1) :=
      Finset.sum_congr rfl fun J _ => by
        by_cases h : (⟨m', Nat.lt_succ_self m'⟩ : Fin (m' + 1)) ∈ J.1 <;> simp [h]
    rw [hcombine, Finset.sum_mul, ← Finset.sum_filter]
    have hnot_last :
        ∀ (S : Finset (Fin (m' + 1))), Fin.last (m' + 1) ∉ S.map castEmb := fun S h => by
      rcases Finset.mem_map.mp h with ⟨x, _, hx⟩
      exact Fin.castSucc_ne_last x hx
    refine Finset.sum_bij (fun J _ =>
        ⟨insert (Fin.last (m' + 1)) (J.1.map castEmb), Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by
            rw [Finset.card_insert_of_notMem (hnot_last J.1), Finset.card_map,
              (Finset.mem_powersetCard.mp J.2).2]⟩⟩)
      (fun J _ => Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
        Finset.mem_insert_self (Fin.last (m' + 1)) _⟩)
      (fun J₁ _ J₂ _ h => by
        have heq := congrArg Subtype.val h
        have hmap : J₁.1.map castEmb = J₂.1.map castEmb := by
          have := congrArg (fun S : Finset (Fin (m' + 2)) => S.erase (Fin.last (m' + 1))) heq
          simpa [Finset.erase_insert (hnot_last J₁.1), Finset.erase_insert (hnot_last J₂.1)] using
            this
        exact Subtype.ext (Finset.map_injective castEmb hmap))
      (fun J hJ => by
        have hmem : Fin.last (m' + 1) ∈ J.1 := (Finset.mem_filter.mp hJ).2
        let J0 : Finset (Fin (m' + 1)) :=
          (J.1.erase (Fin.last (m' + 1))).preimage castEmb castEmb.injective.injOn
        have hJ0_map : insert (Fin.last (m' + 1)) (J0.map castEmb) = J.1 := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_map, J0, Finset.mem_preimage,
            Finset.mem_erase, castEmb]
          cases x using Fin.lastCases
          · simp [hmem]
          · rename_i a
            simp [Fin.castSucc_ne_last, Fin.castSucc_inj]
        have hJ0_card : #J0 = r.1 := by
          have := congrArg Finset.card hJ0_map
          rw [Finset.card_insert_of_notMem (hnot_last J0), Finset.card_map,
            (Finset.mem_powersetCard.mp J.2).2] at this
          omega
        exact ⟨⟨J0, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJ0_card⟩⟩,
          Finset.mem_attach _ _, Subtype.ext hJ0_map⟩)
      (fun J _ => by
        have hc := (Finset.mem_powersetCard.mp J.2).2
        rw [stepTwo_sp_cast_in ps J.1, stepTwo_chi_cast_in J.1 (by rw [hc]; omega), smul_mul_assoc])

/-- Exact multi-block state vector of `stepTwoAutomaton` after `m` `XiPattern`s. -/
private theorem stepTwoAutomaton_evalWord_prefix {K : Type*} [CommSemiring K] {s : ℕ}
    (hs : 3 ≤ s) : ∀ (m : ℕ) (ps : Fin m → XiPattern s) (q : StepTwoState s),
      (stepTwoAutomaton K s hs).evalWord (List.ofFn fun j => (ps j).toWord).prod .start q =
        stepTwoPrefixVal (K := K) ps q := by
  intro m
  induction m with
  | zero =>
    intro ps q
    simp only [List.ofFn_zero, List.prod_nil, SubstitutionNFA.evalWord_one, Matrix.one_apply]
    cases q <;> simp [stepTwoPrefixVal]
  | succ m ih =>
    intro ps q
    have hsplit : (List.ofFn fun j : Fin (m + 1) => (ps j).toWord).prod =
        (List.ofFn fun j : Fin m => (ps j.castSucc).toWord).prod * (ps (Fin.last m)).toWord := by
      have h1 : (List.ofFn fun j : Fin (m + 1) => (ps j).toWord) =
          (List.ofFn fun j : Fin m => (ps j.castSucc).toWord) ++ [(ps (Fin.last m)).toWord] := by
        refine List.ext_getElem (by simp) fun i h1 _ => ?_
        simp only [List.length_ofFn] at h1
        rw [List.getElem_ofFn]
        by_cases hi : i < m
        · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]; rfl
        · have him : i = m := by omega
          subst him
          rw [List.getElem_append_right (by simp)]; simp [Fin.last]
      rw [h1, List.prod_append, List.prod_singleton]
    rw [hsplit, SubstitutionNFA.evalWord_mul, Matrix.mul_apply]
    have hlast := stepTwoAutomaton_evalWord_xiPattern (K := K) hs (ps (Fin.last m))
    simp_rw [ih (fun j => ps j.castSucc)]
    rw [sum_stepTwoState]
    have hz1 : ∀ k : Fin s,
        stepTwoPrefixVal (K := K) (fun j : Fin m => ps j.castSucc) (.commZero k) = 0 :=
      fun _ => rfl
    have hz2 : ∀ k : Fin (s - 1),
        stepTwoPrefixVal (K := K) (fun j : Fin m => ps j.castSucc) (.ncZero k) = 0 :=
      fun _ => rfl
    have hst : stepTwoPrefixVal (K := K) (fun j : Fin m => ps j.castSucc) .start =
        if m = 0 then 1 else 0 := rfl
    simp_rw [hz1, hz2, hst, zero_mul, Finset.sum_const_zero, add_zero]
    cases q with
    | start =>
      have h0 : (stepTwoAutomaton K s hs).evalWord (ps (Fin.last m)).toWord .start .start = 0 := by
        rw [hlast.1]; simp
      have h1 : ∀ k : Fin s,
          (stepTwoAutomaton K s hs).evalWord (ps (Fin.last m)).toWord (.commPos k) .start = 0 :=
        fun k => by rw [hlast.2.1]; by_cases hk : k.1 < s - 1 <;> simp [hk]
      have h2 : ∀ k : Fin (s - 1),
          (stepTwoAutomaton K s hs).evalWord (ps (Fin.last m)).toWord (.ncPos k) .start = 0 :=
        fun k => by rw [hlast.2.2]; by_cases hk : k.1 + 1 < s - 1 <;> simp [hk]
      simp_rw [h0, h1, h2, mul_zero, Finset.sum_const_zero]
      simp [stepTwoPrefixVal]
    | commZero r =>
      have h0 : (stepTwoAutomaton K s hs).evalWord (ps (Fin.last m)).toWord .start (.commZero r) =
          0 := by rw [hlast.1]; simp
      have h1 : ∀ k : Fin s,
          (stepTwoAutomaton K s hs).evalWord (ps (Fin.last m)).toWord (.commPos k) (.commZero r) =
            0 := fun k => by rw [hlast.2.1]; by_cases hk : k.1 < s - 1 <;> simp [hk]
      have h2 : ∀ k : Fin (s - 1),
          (stepTwoAutomaton K s hs).evalWord (ps (Fin.last m)).toWord (.ncPos k) (.commZero r) =
            0 := fun k => by rw [hlast.2.2]; by_cases hk : k.1 + 1 < s - 1 <;> simp [hk]
      simp_rw [h0, h1, h2, mul_zero, Finset.sum_const_zero]
      simp [stepTwoPrefixVal]
    | ncZero r =>
      have h0 : (stepTwoAutomaton K s hs).evalWord (ps (Fin.last m)).toWord .start (.ncZero r) =
          0 := by rw [hlast.1]; simp
      have h1 : ∀ k : Fin s,
          (stepTwoAutomaton K s hs).evalWord (ps (Fin.last m)).toWord (.commPos k) (.ncZero r) =
            0 := fun k => by rw [hlast.2.1]; by_cases hk : k.1 < s - 1 <;> simp [hk]
      have h2 : ∀ k : Fin (s - 1),
          (stepTwoAutomaton K s hs).evalWord (ps (Fin.last m)).toWord (.ncPos k) (.ncZero r) =
            0 := fun k => by rw [hlast.2.2]; by_cases hk : k.1 + 1 < s - 1 <;> simp [hk]
      simp_rw [h0, h1, h2, mul_zero, Finset.sum_const_zero]
      simp [stepTwoPrefixVal]
    | commPos r =>
      have hstart_t :
          (if m = 0 then (1 : StepTwoAlg K s) else 0) *
            (stepTwoAutomaton K s hs).evalWord (ps (Fin.last m)).toWord .start (.commPos r) =
          if m = 0 then
            (stepTwoAutomaton K s hs).evalWord (ps (Fin.last m)).toWord .start (.commPos r)
          else 0 := by split_ifs <;> simp
      have hcomm_sum : ∑ k : Fin s,
          stepTwoPrefixVal (K := K) (fun j : Fin m => ps j.castSucc) (.commPos k) *
            (stepTwoAutomaton K s hs).evalWord (ps (Fin.last m)).toWord (.commPos k) (.commPos r) =
          stepTwoPrefixVal (K := K) (fun j : Fin m => ps j.castSucc) (.commPos r) *
            ((MvPolynomial.X (Sum.inr r) *
              liftZetaCoeff (abelianize (FreeMonoid.lift (FreeAlgebra.ι K)
                (ps (Fin.last m)).toWord : FreeAlgebra K (Fin s)))) • 1) := by
        have hterm : ∀ k : Fin s,
            (stepTwoAutomaton K s hs).evalWord (ps (Fin.last m)).toWord (.commPos k) (.commPos r) =
              if k = r then
                (MvPolynomial.X (Sum.inr r) *
                  liftZetaCoeff (abelianize (FreeMonoid.lift (FreeAlgebra.ι K)
                    (ps (Fin.last m)).toWord : FreeAlgebra K (Fin s)))) • 1
              else 0 := by
          intro k; rw [hlast.2.1 k (.commPos r)]
          by_cases hkr : k = r
          · subst hkr; simp
          · have hne : StepTwoState.commPos r ≠ StepTwoState.commPos k := fun h =>
              hkr (StepTwoState.commPos.inj h).symm
            by_cases hk : k.1 < s - 1 <;> simp [hkr, hne, hk]
        simp_rw [hterm, mul_ite, mul_zero]
        simp
      have hnc_sum : ∑ k : Fin (s - 1),
          stepTwoPrefixVal (K := K) (fun j : Fin m => ps j.castSucc) (.ncPos k) *
            (stepTwoAutomaton K s hs).evalWord (ps (Fin.last m)).toWord (.ncPos k) (.commPos r) =
          if hr0 : 0 < r.1 then
            stepTwoPrefixVal (K := K) (fun j : Fin m => ps j.castSucc)
              (.ncPos ⟨r.1 - 1, by omega⟩) *
              ((MvPolynomial.X (Sum.inr r) *
                liftZetaCoeff (abelianize (FreeMonoid.lift (FreeAlgebra.ι K)
                  (ps (Fin.last m)).toWord : FreeAlgebra K (Fin s)))) • 1)
          else 0 := by
        have hterm : ∀ k : Fin (s - 1),
            (stepTwoAutomaton K s hs).evalWord (ps (Fin.last m)).toWord (.ncPos k) (.commPos r) =
              if k.1 + 1 = r.1 then
                (MvPolynomial.X (Sum.inr r) *
                  liftZetaCoeff (abelianize (FreeMonoid.lift (FreeAlgebra.ι K)
                    (ps (Fin.last m)).toWord : FreeAlgebra K (Fin s)))) • 1
              else 0 := by
          intro k; rw [hlast.2.2 k (.commPos r)]
          by_cases hkr : k.1 + 1 = r.1
          · have hr_eq : (⟨k.1 + 1, by omega⟩ : Fin s) = r := Fin.ext hkr
            rw [hr_eq]; simp [hkr]
          · have hne : StepTwoState.commPos r ≠ StepTwoState.commPos ⟨k.1 + 1, by omega⟩ := by
              intro h; exact hkr (congrArg Fin.val (StepTwoState.commPos.inj h)).symm
            by_cases hk : k.1 + 1 < s - 1 <;> simp [hkr, hne, hk]
        simp_rw [hterm, mul_ite, mul_zero]
        by_cases hr0 : 0 < r.1
        · simp only [hr0, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨r.1 - 1, by omega⟩]
          · simp [show r.1 - 1 + 1 = r.1 by omega]
          · intro k _ hne
            have hne' : k.1 + 1 ≠ r.1 := fun h => hne (Fin.ext (by dsimp; omega))
            simp [hne']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [hr0, ↓reduceDIte]
          refine Finset.sum_eq_zero fun k _ => ?_
          have : k.1 + 1 ≠ r.1 := by omega
          simp [this]
      change (if m = 0 then (1 : StepTwoAlg K s) else 0) * _ + _ + _ = _
      rw [hstart_t, hcomm_sum, hnc_sum]
      exact stepTwo_step_commPos hs ps r
    | ncPos r =>
      have hstart_t :
          (if m = 0 then (1 : StepTwoAlg K s) else 0) *
            (stepTwoAutomaton K s hs).evalWord (ps (Fin.last m)).toWord .start (.ncPos r) =
          if m = 0 then
            (stepTwoAutomaton K s hs).evalWord (ps (Fin.last m)).toWord .start (.ncPos r)
          else 0 := by split_ifs <;> simp
      have hcomm_sum : ∑ k : Fin s,
          stepTwoPrefixVal (K := K) (fun j : Fin m => ps j.castSucc) (.commPos k) *
            (stepTwoAutomaton K s hs).evalWord (ps (Fin.last m)).toWord (.commPos k) (.ncPos r) =
          stepTwoPrefixVal (K := K) (fun j : Fin m => ps j.castSucc) (.commPos ⟨r.1, by omega⟩) *
            FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) (ps (Fin.last m)).toWord := by
        have hterm : ∀ k : Fin s,
            (stepTwoAutomaton K s hs).evalWord (ps (Fin.last m)).toWord (.commPos k) (.ncPos r) =
              if k = ⟨r.1, by omega⟩ then
                FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) (ps (Fin.last m)).toWord
              else 0 := by
          intro k; rw [hlast.2.1 k (.ncPos r)]
          by_cases hk : k.1 < s - 1
          · simp only [reduceCtorEq, ↓reduceIte, hk, ↓reduceDIte]
            have hiff : StepTwoState.ncPos r = StepTwoState.ncPos ⟨k.1, hk⟩ ↔
                k = ⟨r.1, by omega⟩ := by simp [Fin.ext_iff, eq_comm]
            exact if_congr hiff rfl rfl
          · have hne : k ≠ ⟨r.1, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            simp [hk, hne]
        simp_rw [hterm, mul_ite, mul_zero]; simp
      have hnc_sum : ∑ k : Fin (s - 1),
          stepTwoPrefixVal (K := K) (fun j : Fin m => ps j.castSucc) (.ncPos k) *
            (stepTwoAutomaton K s hs).evalWord (ps (Fin.last m)).toWord (.ncPos k) (.ncPos r) =
          if hr0 : 0 < r.1 then
            stepTwoPrefixVal (K := K) (fun j : Fin m => ps j.castSucc)
              (.ncPos ⟨r.1 - 1, by omega⟩) *
              FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) (ps (Fin.last m)).toWord
          else 0 := by
        have hterm : ∀ k : Fin (s - 1),
            (stepTwoAutomaton K s hs).evalWord (ps (Fin.last m)).toWord (.ncPos k) (.ncPos r) =
              if k.1 + 1 = r.1 then
                FreeMonoid.lift (FreeAlgebra.ι (StepTwoCoeff K s)) (ps (Fin.last m)).toWord
              else 0 := by
          intro k; rw [hlast.2.2 k (.ncPos r)]
          by_cases hk : k.1 + 1 < s - 1
          · simp only [reduceCtorEq, ↓reduceIte, hk, ↓reduceDIte]
            have hiff : StepTwoState.ncPos r = StepTwoState.ncPos ⟨k.1 + 1, hk⟩ ↔
                k.1 + 1 = r.1 := by simp [Fin.ext_iff, eq_comm]
            exact if_congr hiff rfl rfl
          · have hne : k.1 + 1 ≠ r.1 := by omega
            simp [hk, hne]
        simp_rw [hterm, mul_ite, mul_zero]
        by_cases hr0 : 0 < r.1
        · simp only [hr0, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨r.1 - 1, by omega⟩]
          · simp [show r.1 - 1 + 1 = r.1 by omega]
          · intro k _ hne
            have hne' : k.1 + 1 ≠ r.1 := fun h => hne (Fin.ext (by dsimp; omega))
            simp [hne']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [hr0, ↓reduceDIte]
          refine Finset.sum_eq_zero fun k _ => ?_
          have : k.1 + 1 ≠ r.1 := by omega
          simp [this]
      change (if m = 0 then (1 : StepTwoAlg K s) else 0) * _ + _ + _ = _
      rw [hstart_t, hcomm_sum, hnc_sum]
      exact stepTwo_step_ncPos hs ps r

/-- Exact multi-block output of `stepTwoAutomaton` on a concatenation of `D₂` `XiPattern`s
(`main.tex:798`). -/
theorem stepTwoAutomaton_output_xiPatterns {K : Type*} [CommSemiring K] {s D₂ : ℕ}
    (hs : 3 ≤ s) (pats : Fin D₂ → XiPattern s) :
    (stepTwoAutomaton K s hs).output
      (FreeMonoid.lift (FreeAlgebra.ι K) (List.ofFn fun j => (pats j).toWord).prod) =
    ∑ J ∈ ((Finset.univ : Finset (Fin D₂)).powersetCard (s - 1)).attach,
      chiMonomial K J.1 (Finset.mem_powersetCard.mp J.2).2 •
        liftZetaAlg (sparsifyProd
          (fun j => FreeMonoid.lift (FreeAlgebra.ι K) (pats j).toWord) J.1) := by
  classical
  rw [SubstitutionNFA.output_eq_sum, stepTwoAutomaton_accept, stepTwoAutomaton_start,
    Finset.sum_pair (by simp), SubstitutionNFA.evalPoly_monomial,
    stepTwoAutomaton_evalWord_prefix hs D₂ pats, stepTwoAutomaton_evalWord_prefix hs D₂ pats]
  simp only [stepTwoPrefixVal]
  by_cases hD₂ : 0 < D₂
  · simp only [hD₂, ↓reduceDIte]
    have hs1 : s - 2 + 1 = s - 1 := by omega
    have hreidx : (∑ J ∈ ((Finset.univ : Finset (Fin D₂)).powersetCard (s - 2 + 1)).attach,
        if (⟨D₂ - 1, Nat.sub_lt hD₂ Nat.zero_lt_one⟩ : Fin D₂) ∈ J.1 then
          partialChiMonomial (s := s) K J.1
            (by rw [(Finset.mem_powersetCard.mp J.2).2]; omega) •
            liftZetaAlg (sparsifyProd
              (fun j => FreeMonoid.lift (FreeAlgebra.ι K) (pats j).toWord) J.1)
        else 0) =
      ∑ J ∈ ((Finset.univ : Finset (Fin D₂)).powersetCard (s - 1)).attach,
        if (⟨D₂ - 1, Nat.sub_lt hD₂ Nat.zero_lt_one⟩ : Fin D₂) ∈ J.1 then
          partialChiMonomial (s := s) K J.1
            (by rw [(Finset.mem_powersetCard.mp J.2).2]; omega) •
            liftZetaAlg (sparsifyProd
              (fun j => FreeMonoid.lift (FreeAlgebra.ι K) (pats j).toWord) J.1)
        else 0 := by
      refine Finset.sum_bij (fun J _ =>
          ⟨J.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            by rw [(Finset.mem_powersetCard.mp J.2).2, hs1]⟩⟩)
        (fun _ _ => Finset.mem_attach _ _)
        (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun J _ => ⟨⟨J.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          by rw [(Finset.mem_powersetCard.mp J.2).2]; exact hs1.symm⟩⟩, Finset.mem_attach _ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hreidx, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hc := (Finset.mem_powersetCard.mp J.2).2
    rw [partialChiMonomial_eq_chiMonomial (Nat.le_of_succ_le hs) J.1 hc]
    by_cases hmem : (⟨D₂ - 1, Nat.sub_lt hD₂ Nat.zero_lt_one⟩ : Fin D₂) ∈ J.1 <;> simp [hmem]
  · have hD0 : D₂ = 0 := by omega
    subst hD0
    simp only [hD₂, ↓reduceDIte, add_zero]
    symm
    refine Finset.sum_eq_zero fun J _ => ?_
    have hc := (Finset.mem_powersetCard.mp J.2).2
    have hle : #J.1 ≤ 0 := (Finset.card_le_univ _).trans (by simp)
    omega

/-! ### Part 2: Lemma `chi signature lemma` (`main.tex:797-800`) -/

/-- **Lemma `chi signature lemma`** (`main.tex:797-800`, with the typo `= 0` fixed to `≠ 0`):
Let `f̂₁ = ∑ i : Fin t, ∏ j : Fin D₂, Q i j` over a field `K` (`3 ≤ s`, `t ≤ s`, `s - 1 ≤ D₂`),
where each `Q i j` is homogeneous of degree `D₁` and supported on `XiPattern`s. Then:
1. `(stepTwoAutomaton K s hs).output f̂₁` equals
   `∑_{|J| = s - 1} χ_J · liftZetaAlg (∑ i, sparsifyProd Qᵢ J)`.
2. `f̂₁ ≠ 0 ↔ (stepTwoAutomaton K s hs).output f̂₁ ≠ 0`. -/
theorem chi_signature_lemma {K : Type*} [Field K] {s t D₁ D₂ : ℕ}
    (hs : 3 ≤ s) (ht : t ≤ s) (hD₂ : s - 1 ≤ D₂)
    (Q : Fin t → Fin D₂ → FreeAlgebra K (Fin s))
    (hpat : ∀ i j w, FreeAlgebra.coeff w (Q i j) ≠ 0 → ∃ p : XiPattern s, w = p.toWord)
    (hhom : ∀ i j, (Q i j).IsHomogeneous D₁) :
    let fHat₁ : FreeAlgebra K (Fin s) := ∑ i : Fin t, (List.ofFn fun j => Q i j).prod
    (stepTwoAutomaton K s hs).output fHat₁ =
      ∑ J ∈ ((Finset.univ : Finset (Fin D₂)).powersetCard (s - 1)).attach,
        chiMonomial K J.1 (Finset.mem_powersetCard.mp J.2).2 •
          liftZetaAlg (∑ i : Fin t, sparsifyProd (Q i) J.1) ∧
    (fHat₁ ≠ 0 ↔ (stepTwoAutomaton K s hs).output fHat₁ ≠ 0) := by
  classical
  dsimp only
  have hlin_sum : ∀ {ι : Type} (u : Finset ι) (g : ι → FreeAlgebra K (Fin s)),
      (stepTwoAutomaton K s hs).output (∑ i ∈ u, g i) =
        ∑ i ∈ u, (stepTwoAutomaton K s hs).output (g i) := by
    intro ι u g
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      rw [Finset.sum_insert ha, SubstitutionNFA.output_add, ih, Finset.sum_insert ha]
  have hformula : (stepTwoAutomaton K s hs).output
      (∑ i : Fin t, (List.ofFn fun j => Q i j).prod) =
      ∑ J ∈ ((Finset.univ : Finset (Fin D₂)).powersetCard (s - 1)).attach,
        chiMonomial K J.1 (Finset.mem_powersetCard.mp J.2).2 •
          liftZetaAlg (∑ i : Fin t, sparsifyProd (Q i) J.1) := by
    rw [hlin_sum]
    have hprod_one : ∀ i : Fin t,
        (stepTwoAutomaton K s hs).output (List.ofFn fun j => Q i j).prod =
          ∑ J ∈ ((Finset.univ : Finset (Fin D₂)).powersetCard (s - 1)).attach,
            chiMonomial K J.1 (Finset.mem_powersetCard.mp J.2).2 •
              liftZetaAlg (sparsifyProd (Q i) J.1) := by
      intro i
      have hexp : ∀ (m : ℕ) (P : Fin m → FreeAlgebra K (Fin s)),
          (List.ofFn P).prod =
            ∑ ws ∈ Fintype.piFinset (fun j : Fin m => wordSupport (P j)),
              (∏ j : Fin m, FreeAlgebra.coeff (ws j) (P j)) •
                (FreeMonoid.lift (FreeAlgebra.ι K) (List.ofFn ws).prod :
                  FreeAlgebra K (Fin s)) := by
        intro m
        induction m with
        | zero =>
          intro P
          have hpi : Fintype.piFinset (fun j : Fin 0 => wordSupport (P j)) = {Fin.elim0} := by
            ext f; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
            exact ⟨fun _ => funext fun x => x.elim0, fun _ x => x.elim0⟩
          rw [hpi, Finset.sum_singleton]; simp
        | succ m ih =>
          intro P
          rw [List.ofFn_succ, List.prod_cons]
          conv_lhs => rw [freeAlgebra_eq_sum_monomials (P 0), ih (fun j => P j.succ)]
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← map_mul]
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2)
            (fun p hp => by
              rw [Finset.mem_product] at hp; rw [Fintype.mem_piFinset]
              intro j; cases j using Fin.cases
              · simpa using hp.1
              · simpa using (Fintype.mem_piFinset.mp hp.2) _)
            (fun _ _ _ _ h => by
              ext1
              · simpa using congrFun h 0
              · funext j; simpa using congrFun h j.succ)
            (fun ws hws => by
              rw [Fintype.mem_piFinset] at hws
              refine ⟨(ws 0, fun j => ws j.succ), Finset.mem_product.mpr ⟨hws 0,
                Fintype.mem_piFinset.mpr fun j => hws j.succ⟩, ?_⟩
              funext j; cases j using Fin.cases <;> simp)
            (fun p _ => by
              simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ,
                List.prod_cons])
      have hexp_sp : ∀ (J : Finset (Fin D₂)),
          sparsifyProd (Q i) J =
            ∑ ws ∈ Fintype.piFinset (fun j : Fin D₂ => wordSupport (Q i j)),
              (∏ j : Fin D₂, FreeAlgebra.coeff (ws j) (Q i j)) •
                sparsifyProd (fun j => FreeMonoid.lift (FreeAlgebra.ι K) (ws j)) J := by
        intro J
        have hgen : ∀ (m : ℕ) (P : Fin m → FreeAlgebra K (Fin s)) (S : Finset (Fin m)),
            sparsifyProd P S =
              ∑ ws ∈ Fintype.piFinset (fun j : Fin m => wordSupport (P j)),
                (∏ j : Fin m, FreeAlgebra.coeff (ws j) (P j)) •
                  sparsifyProd (fun j => FreeMonoid.lift (FreeAlgebra.ι K) (ws j)) S := by
          intro m
          induction m with
          | zero =>
            intro P S
            have hpi : Fintype.piFinset (fun j : Fin 0 => wordSupport (P j)) = {Fin.elim0} := by
              ext f; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
              exact ⟨fun _ => funext fun x => x.elim0, fun _ x => x.elim0⟩
            rw [hpi, Finset.sum_singleton]; simp [sparsifyProd_eq_prod]
          | succ m ih =>
            intro P S
            let S' : Finset (Fin m) := S.preimage Fin.succ (Fin.succ_injective m).injOn
            have hhead : (if (0 : Fin (m + 1)) ∈ S then liftToCommScalars (P 0)
                else algebraMap (MvPolynomial (Fin s) K) _ (abelianize (P 0))) =
                ∑ w ∈ wordSupport (P 0), FreeAlgebra.coeff w (P 0) •
                  (if (0 : Fin (m + 1)) ∈ S then
                    liftToCommScalars (FreeMonoid.lift (FreeAlgebra.ι K) w)
                  else algebraMap (MvPolynomial (Fin s) K) _
                    (abelianize (FreeMonoid.lift (FreeAlgebra.ι K) w :
                      FreeAlgebra K (Fin s)))) := by
              split_ifs
              · conv_lhs => rw [freeAlgebra_eq_sum_monomials (P 0)]
                rw [map_sum]; exact Finset.sum_congr rfl fun w _ => map_smul _ _ _
              · conv_lhs => rw [freeAlgebra_eq_sum_monomials (P 0)]
                rw [map_sum, map_sum]
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [map_smul, Algebra.algebraMap_eq_smul_one, smul_assoc,
                  ← Algebra.algebraMap_eq_smul_one]
            rw [sparsifyProd_eq_prod, List.ofFn_succ, List.prod_cons, hhead]
            have htail : (List.ofFn fun j : Fin m =>
                if j.succ ∈ S then liftToCommScalars (P j.succ)
                else algebraMap (MvPolynomial (Fin s) K) _ (abelianize (P j.succ))).prod =
                sparsifyProd (fun j => P j.succ) S' := by
              rw [sparsifyProd_eq_prod]; congr 1
              refine List.ext_getElem (by simp) fun _ _ _ => ?_
              simp [S']
            rw [htail, ih (fun j => P j.succ) S', Finset.sum_mul]
            simp_rw [Finset.mul_sum, smul_mul_smul_comm]
            rw [← Finset.sum_product']
            refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2)
              (fun p hp => by
                rw [Finset.mem_product] at hp; rw [Fintype.mem_piFinset]
                intro j; cases j using Fin.cases
                · simpa using hp.1
                · simpa using (Fintype.mem_piFinset.mp hp.2) _)
              (fun _ _ _ _ h => by
                ext1
                · simpa using congrFun h 0
                · funext j; simpa using congrFun h j.succ)
              (fun ws hws => by
                rw [Fintype.mem_piFinset] at hws
                refine ⟨(ws 0, fun j => ws j.succ), Finset.mem_product.mpr ⟨hws 0,
                  Fintype.mem_piFinset.mpr fun j => hws j.succ⟩, ?_⟩
                funext j; cases j using Fin.cases <;> simp)
              (fun p _ => by
                simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
                congr 1
                conv_rhs => rw [sparsifyProd_eq_prod, List.ofFn_succ, List.prod_cons]
                simp only [Fin.cons_zero, Fin.cons_succ]
                congr 1; rw [sparsifyProd_eq_prod]; congr 1
                refine List.ext_getElem (by simp) fun _ _ _ => by simp [S'])
        exact hgen D₂ (Q i) J
      rw [hexp D₂ (Q i), hlin_sum]
      have hterm : ∀ ws ∈ Fintype.piFinset (fun j : Fin D₂ => wordSupport (Q i j)),
          (stepTwoAutomaton K s hs).output
            ((∏ j : Fin D₂, FreeAlgebra.coeff (ws j) (Q i j)) •
              (FreeMonoid.lift (FreeAlgebra.ι K) (List.ofFn ws).prod)) =
          ∑ J ∈ ((Finset.univ : Finset (Fin D₂)).powersetCard (s - 1)).attach,
            chiMonomial K J.1 (Finset.mem_powersetCard.mp J.2).2 •
              ((∏ j : Fin D₂, FreeAlgebra.coeff (ws j) (Q i j)) •
                liftZetaAlg (sparsifyProd
                  (fun j => FreeMonoid.lift (FreeAlgebra.ι K) (ws j)) J.1)) := by
        intro ws hws
        have hex : ∀ j : Fin D₂, ∃ p : XiPattern s, ws j = p.toWord := fun j =>
          hpat i j (ws j) (mem_wordSupport.mp ((Fintype.mem_piFinset.mp hws) j))
        choose pats hpats using hex
        have hws_eq : ws = fun j => (pats j).toWord := funext hpats
        rw [SubstitutionNFA.output_smul, hws_eq, stepTwoAutomaton_output_xiPatterns hs pats,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [smul_comm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [← Finset.smul_sum, hexp_sp J.1, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun ws _ => (map_smul liftZetaAlg _ _).symm
    rw [Finset.sum_congr rfl fun i _ => hprod_one i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← Finset.smul_sum, ← map_sum]
  refine ⟨hformula, ?_⟩
  constructor
  · intro hne hout0
    rw [hformula] at hout0
    have hord : ∀ i j, IsOrderedPowerSum (Q i j) := by
      intro i j
      rw [isOrderedPowerSum_iff]
      intro w hw
      obtain ⟨p, rfl⟩ := hpat i j w hw
      exact p.isOrderedWord_toWord
    obtain ⟨J₀, hJ₀card, hJ₀ne⟩ := product_sparsification Q hord hhom hne
    have hJ₀_le : #J₀ ≤ s - 1 := le_trans hJ₀card (by omega)
    obtain ⟨J, hsub, hJcard⟩ := Finset.exists_superset_card_eq hJ₀_le (by simpa using hD₂)
    have hJne : ∑ i : Fin t, sparsifyProd (Q i) J ≠ 0 := by
      have h1 := sparsifyProd_subset_mono (deg := fun _ => D₁) (fun _ => (1 : K)) Q hhom hsub
        (by simpa using hJ₀ne)
      simpa using h1
    obtain ⟨w, hw⟩ := FreeAlgebra.exists_coeff_ne_zero hJne
    obtain ⟨μ, hμ⟩ : ∃ μ : Fin s →₀ ℕ,
        (FreeAlgebra.coeff w (∑ i : Fin t, sparsifyProd (Q i) J)).coeff μ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hw (MvPolynomial.ext _ _ fun m => by
        rw [hall m]; simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply])
    let μ_full : StepTwoVar s →₀ ℕ :=
      μ.mapDomain Sum.inl + ∑ k : Fin s, Finsupp.single (Sum.inr k) (chiExp J hJcard k)
    have hcoeff_chi_lift : ∀ (J' : Finset (Fin D₂)) (hJ' : #J' = s - 1)
        (p : MvPolynomial (Fin s) K),
        (chiMonomial K J' hJ' * liftZetaCoeff p).coeff μ_full =
          if J' = J then p.coeff μ else 0 := by
      intro J' hJ' p
      let ν' : StepTwoVar s →₀ ℕ := ∑ k : Fin s, Finsupp.single (Sum.inr k) (chiExp J' hJ' k)
      have hchi_mon : chiMonomial K J' hJ' = MvPolynomial.monomial ν' (1 : K) := by
        rw [chiMonomial_eq]
        have hgen : ∀ (u : Finset (Fin s)),
            (∏ k ∈ u, (MvPolynomial.X (Sum.inr k) : StepTwoCoeff K s) ^ (chiExp J' hJ' k)) =
            MvPolynomial.monomial (∑ k ∈ u, Finsupp.single (Sum.inr k) (chiExp J' hJ' k)) 1 := by
          intro u
          induction u using Finset.induction_on with
          | empty => simp [MvPolynomial.monomial_zero']
          | insert a u ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul_monomial, one_mul]
        exact hgen Finset.univ
      rw [hchi_mon, MvPolynomial.coeff_monomial_mul']
      by_cases hle : ν' ≤ μ_full
      · simp only [hle, ↓reduceIte, one_mul]
        have hlift_coeff : ∀ (d : StepTwoVar s →₀ ℕ),
            (liftZetaCoeff p).coeff d =
              if (∀ k : Fin s, d (Sum.inr k) = 0) then p.coeff (d.comapDomain Sum.inl
                (Sum.inl_injective.injOn)) else 0 := by
          intro d
          have hexp_p : p = ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m) :=
            p.as_sum
          conv_lhs => rw [hexp_p]
          rw [map_sum, MvPolynomial.coeff_sum]
          simp_rw [liftZetaCoeff_monomial, MvPolynomial.coeff_monomial]
          by_cases hzr : ∀ k : Fin s, d (Sum.inr k) = 0
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hzr)]
            have hd_eq : (d.comapDomain Sum.inl Sum.inl_injective.injOn).mapDomain Sum.inl = d := by
              ext x; cases x with
              | inl r =>
                rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
                  Finsupp.comapDomain_apply]
              | inr k =>
                rw [hzr k]
                exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
            have hiff : ∀ m, m.mapDomain Sum.inl = d ↔
                m = d.comapDomain Sum.inl Sum.inl_injective.injOn := fun m =>
              ⟨fun h => by
                ext r; rw [Finsupp.comapDomain_apply, ← h,
                  Finsupp.mapDomain_apply_of_injective Sum.inl_injective],
               fun h => h ▸ hd_eq⟩
            simp_rw [hiff]
            rw [Finset.sum_ite_eq']
            split_ifs with hm
            · rfl
            · exact (MvPolynomial.notMem_support_iff.mp hm).symm
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hzr)]
            refine Finset.sum_eq_zero fun m _ => ?_
            have hne : m.mapDomain Sum.inl ≠ d := by
              intro h; apply hzr; intro k
              rw [← h]; exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
            simp [hne]
        rw [hlift_coeff]
        have hright_eval : ∀ (f : Fin s → ℕ) (k : Fin s),
            (∑ r : Fin s, Finsupp.single (Sum.inr r) (f r) : StepTwoVar s →₀ ℕ) (Sum.inr k) =
              f k := by
          intro f k
          change Finsupp.applyAddHom (Sum.inr k) (∑ r : Fin s, Finsupp.single (Sum.inr r) (f r)) = _
          rw [map_sum]; simp [Finsupp.applyAddHom_apply, Finsupp.single_apply]
        have hleft_eval : ∀ (f : Fin s → ℕ) (r : Fin s),
            (∑ k : Fin s, Finsupp.single (Sum.inr k) (f k) : StepTwoVar s →₀ ℕ) (Sum.inl r) =
              0 := by
          intro f r
          change Finsupp.applyAddHom (Sum.inl r) (∑ k : Fin s, Finsupp.single (Sum.inr k) (f k)) = _
          rw [map_sum]; simp [Finsupp.applyAddHom_apply]
        have hiff_eq : (∀ k : Fin s, (μ_full - ν') (Sum.inr k) = 0) ↔ J' = J := by
          constructor
          · intro hzr
            refine chiExp_injective (Nat.le_of_succ_le hs) hJ' hJcard (funext fun k => ?_)
            have h1 := hzr k
            have h2 := hle (Sum.inr k)
            simp only [Finsupp.tsub_apply, μ_full, ν', Finsupp.add_apply, hright_eval,
              Finsupp.mapDomain_of_notMem_range _ _ (by simp : Sum.inr k ∉ Set.range Sum.inl),
              zero_add] at h1 h2
            omega
          · rintro rfl; intro k
            simp only [Finsupp.tsub_apply, μ_full, ν', Finsupp.add_apply, hright_eval,
              Finsupp.mapDomain_of_notMem_range _ _ (by simp : Sum.inr k ∉ Set.range Sum.inl),
              zero_add, Nat.sub_self]
        by_cases hzr : ∀ k : Fin s, (μ_full - ν') (Sum.inr k) = 0
        · have hJJ : J' = J := hiff_eq.mp hzr
          rw [ite_eq_left_of_eq_true _ _ (eq_true hzr), ite_eq_left_of_eq_true _ _ (eq_true hJJ)]
          congr 1
          ext r
          rw [Finsupp.comapDomain_apply, Finsupp.tsub_apply]
          simp only [μ_full, ν', Finsupp.add_apply,
            Finsupp.mapDomain_apply_of_injective Sum.inl_injective, hleft_eval, add_zero, tsub_zero]
        · have hne : J' ≠ J := fun h => hzr (hiff_eq.mpr h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hzr),
            ite_eq_right_of_eq_false _ _ (eq_false hne)]
      · simp only [hle, ↓reduceIte]
        have hne : J' ≠ J := by
          rintro rfl
          apply hle
          intro x; simp only [μ_full, ν', Finsupp.add_apply]; omega
        simp [hne]
    have hcoeff0 := congrArg (fun g : StepTwoAlg K s => (FreeAlgebra.coeff w g).coeff μ_full) hout0
    rw [map_zero, map_sum, MvPolynomial.coeff_sum] at hcoeff0
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff0
    have hterm_c : ∀ J' ∈ ((Finset.univ : Finset (Fin D₂)).powersetCard (s - 1)).attach,
        (FreeAlgebra.coeff w (chiMonomial K J'.1 (Finset.mem_powersetCard.mp J'.2).2 •
          liftZetaAlg (∑ i : Fin t, sparsifyProd (Q i) J'.1))).coeff μ_full =
        if J'.1 = J then
          (FreeAlgebra.coeff w (∑ i : Fin t, sparsifyProd (Q i) J)).coeff μ
        else 0 := by
      intro J' _
      rw [map_smul, coeff_liftZetaAlg, smul_eq_mul, hcoeff_chi_lift]
      split_ifs with heq
      · subst heq; rfl
      · rfl
    rw [Finset.sum_congr rfl hterm_c] at hcoeff0
    let Jmem : {x // x ∈ (Finset.univ : Finset (Fin D₂)).powersetCard (s - 1)} :=
      ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJcard⟩⟩
    rw [Finset.sum_eq_single Jmem] at hcoeff0
    · simp only [Jmem, ↓reduceIte] at hcoeff0
      exact hμ hcoeff0
    · intro J' _ hne
      have hne' : J'.1 ≠ J := fun h => hne (Subtype.ext h)
      simp [hne']
    · intro h; exact (h (Finset.mem_attach _ _)).elim
  · intro hne h0
    rw [h0, SubstitutionNFA.output_zero] at hne
    exact hne rfl

/-! ### Part 3: Witness for the literal `Product_sparsification.pdf` self-loop diagram defect -/

/-- The literal self-loop at state `2` (`commPos 0`) in `Product_sparsification.pdf` accepts all
`ξ_i` including `ξ₀`. We show explicitly that such a self-loop swallows two consecutive
`XiPattern`s inside a single commutative block while emitting `χ₀` only once (instead of `χ₀²`),
justifying the repaired `r.1 > 0` guard in `stepTwoAutomaton`. -/
theorem literal_fig_product_sparsification_selfloop_defect {K : Type*} [CommSemiring K]
    [Nontrivial K] :
    let z0 : Fin 3 := 0
    let z1 : Fin 3 := 1
    ((MvPolynomial.X (Sum.inr (0 : Fin 3)) *
        MvPolynomial.X (Sum.inl z0) ^ 2 * MvPolynomial.X (Sum.inl z1) ^ 2 : StepTwoCoeff K 3) ≠
      (MvPolynomial.X (Sum.inr (0 : Fin 3)) ^ 2 *
        MvPolynomial.X (Sum.inl z0) ^ 2 * MvPolynomial.X (Sum.inl z1) ^ 2 : StepTwoCoeff K 3)) := by
  intro z0 z1 heq
  let d : StepTwoVar 3 →₀ ℕ :=
    Finsupp.single (Sum.inr 0) 1 + Finsupp.single (Sum.inl z0) 2 + Finsupp.single (Sum.inl z1) 2
  have hc := congrArg (fun p : StepTwoCoeff K 3 => p.coeff d) heq
  have hlhs : (MvPolynomial.X (Sum.inr (0 : Fin 3)) *
      MvPolynomial.X (Sum.inl z0) ^ 2 * MvPolynomial.X (Sum.inl z1) ^ 2 : StepTwoCoeff K 3) =
      MvPolynomial.monomial d 1 := by
    simp only [d, MvPolynomial.X, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial,
      one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hrhs : (MvPolynomial.X (Sum.inr (0 : Fin 3)) ^ 2 *
      MvPolynomial.X (Sum.inl z0) ^ 2 * MvPolynomial.X (Sum.inl z1) ^ 2 : StepTwoCoeff K 3) =
      MvPolynomial.monomial (Finsupp.single (Sum.inr 0) 2 + Finsupp.single (Sum.inl z0) 2 +
        Finsupp.single (Sum.inl z1) 2) 1 := by
    simp only [MvPolynomial.X, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial,
      one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hlhs, hrhs, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hc
  have hne : (Finsupp.single (Sum.inr 0) 2 + Finsupp.single (Sum.inl z0) 2 +
      Finsupp.single (Sum.inl z1) 2 : StepTwoVar 3 →₀ ℕ) ≠ d := by
    intro h
    have h0 := congrArg (fun f : StepTwoVar 3 →₀ ℕ => f (Sum.inr 0)) h
    simp [d] at h0
  simp only [↓reduceIte, hne] at hc
  exact one_ne_zero hc

end Papers.arxiv_2411_06569
