module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsófia Dornai, Miklós Pintér, "TU-games
   with utilities: the prenucleolus and its characterization set", arXiv:2407.15372 (v1),
   https://arxiv.org/abs/2407.15372. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15372.LexiCenter

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Linarith

/-!
# $\mathbf{u}$-Essential Coalitions, Sublevel Sets, and Restriction Lemmas

This module formalizes the first part of Section 8 (`\label{sec:essential}`) of Dornai and Pintér
(`arXiv:2407.15372v1`):

- Parametric `u`-essentiality (`IsUEssentialOn`, `uEssentialCoalitionsOn`, covering both
  `\label{def:u-ess}` on `uCore` and `\label{rem:szukmag}` on the `u`-least-core) and classical
  specialization `isUEssential_id_univ_iff_isEssential`.
- Partition restriction lemmas (`lemma_rest1_on`, `lemma_rest1` for `\label{lemma:rest1}`, and
  `lemma_rest2` for `\label{lemma:rest2}`).
- Sublevel sets `sublevelSet` (`X(\mathcal{S}, t)`), monotonicity
  (`sublevelSet_mono_val` / `\label{lemma:X(t')<=X(t")}`), convexity/closedness/nonemptiness
  (`sublevelSet_convex_closed_nonempty` / `\label{lemma:convex}`), strict convexity
  monotonicity (`uExcess_strict_convexComb` / `\label{lemma:monotone}`), first-step reduction
  (`sublevelSet_t1_eq_on` / `\label{lemma:X1=X1'}`, `sublevelSet_eq_empty_of_lt_t1_on` /
  `\label{lemma:t<t_1:X1=X1'}`, `first_step_uEssential_eq_on` / `\label{prop:X1=Y1}`), and
  balancedness inheritance (`isBalancedSystem_uEssentialCoalitionsOn`,
  `isBalancedSystem_uEssentialCoalitions`).

## Main declarations

- `Papers.«arxiv-2407.15372».feasiblePartitions_univ_eq_empty_iff`.
- `Papers.«arxiv-2407.15372».IsUEssentialOn`, `Papers.«arxiv-2407.15372».uEssentialCoalitionsOn`,
  `Papers.«arxiv-2407.15372».isUEssential_id_univ_iff_isEssential`.
- `Papers.«arxiv-2407.15372».lemma_rest1_on`, `Papers.«arxiv-2407.15372».lemma_rest1`,
  `Papers.«arxiv-2407.15372».lemma_rest2`.
- `Papers.«arxiv-2407.15372».sublevelSet`, `Papers.«arxiv-2407.15372».sublevelSet_t1_eq_on`,
  `Papers.«arxiv-2407.15372».first_step_uEssential_eq_on`,
  `Papers.«arxiv-2407.15372».isBalancedSystem_uEssentialCoalitionsOn`,
  `Papers.«arxiv-2407.15372».isBalancedSystem_uEssentialCoalitions`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15372v1`), Section 8
(`\label{sec:essential}`), lines 682–721 and 815–1077 (`\label{def:ess}` through
`\label{lemma:rest2}`; the Huberman characterization theorems lines 1079–1125 live in
`Papers/arxiv-2407.15372/Huberman.lean`).

Note: In Section 8 (`\label{lemma:convex}` at line 904, `\label{lemma:X1=X1'}` at line 950,
`\label{lemma:t<t_1:X1=X1'}` at line 1025, and `\label{prop:X1=Y1}` at line 1052), the paper
assumes only that `v` is `u`-balanced, without explicitly requiring `nontrivialCoalitions 𝒜` to
be balanced. Without `IsBalancedSystem 𝒜*`, `t_1` and `X_1, ..., X_k` need not exist
(counterexample in `Papers/arxiv-2407.15372/Huberman.lean`). The formalization adds the sharp
hypothesis `IsBalancedSystem (nontrivialCoalitions 𝒜)`.
-/

public section

namespace Papers.arxiv_2407_15372

open scoped BigOperators

section PartitionHelpers

variable {N : Type*} [Fintype N] [DecidableEq N]

omit [Fintype N] in
private lemma sum_coalitionSum_finpartition {S : Finset N} (P : Finpartition S) (x : N → ℝ) :
    ∑ T ∈ P.parts, coalitionSum x T = coalitionSum x S := by
  simp_rw [coalitionSum_apply]
  conv_rhs => rw [← P.biUnion_parts]
  exact (Finset.sum_biUnion (f := fun i ↦ x i) P.supIndep.pairwiseDisjoint).symm

omit [Fintype N] in
private lemma sum_charVec_finpartition {S : Finset N} (P : Finpartition S) :
    ∑ T ∈ P.parts, charVec T = charVec S := by
  ext i
  simp only [Finset.sum_apply, charVec_apply]
  by_cases hi : i ∈ S
  · obtain ⟨T₀, ⟨hT₀, hiT₀⟩, huniq⟩ := P.existsUnique_mem hi
    rw [Finset.sum_eq_single T₀]
    · simp [hi, hiT₀]
    · intro T hT hne
      have hnot : i ∉ T := fun hiT ↦ hne (huniq T ⟨hT, hiT⟩)
      simp [hnot]
    · intro hnot
      exact False.elim (hnot hT₀)
  · have hite : (if i ∈ S then (1 : ℝ) else 0) = 0 := by simp [hi]
    rw [hite]
    exact Finset.sum_eq_zero fun T hT ↦ by
      have hnot : i ∉ T := fun hiT ↦ hi (P.le hT hiT)
      simp [hnot]

private lemma card_parts_ge_two_of_mem_feasiblePartitions {𝒜 : Finset (Finset N)} {S : Finset N}
    (hSne : S ≠ ∅) {P : Finpartition S} (hP : P ∈ feasiblePartitions 𝒜 S) :
    2 ≤ P.parts.card := by
  rw [mem_feasiblePartitions_iff] at hP
  have hPne : P.parts.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    apply hSne
    rw [← P.sup_parts, he, Finset.sup_empty]
    rfl
  by_contra hlt
  rw [not_le] at hlt
  have h1 : P.parts.card = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hPne.card_pos
  obtain ⟨T, hT⟩ := Finset.card_eq_one.mp h1
  have hTS : T = S := by
    have hs := P.sup_parts
    rw [hT, Finset.sup_singleton, id_eq] at hs
    exact hs
  rw [hTS] at hT
  exact hP.1 hT

private lemma splice_finpartition {𝒜 : Finset (Finset N)} {S T₀ : Finset N}
    {P : Finpartition S} (hP : P ∈ feasiblePartitions 𝒜 S) (hT₀ : T₀ ∈ P.parts)
    {Q : Finpartition T₀} (hQ : Q ∈ feasiblePartitions 𝒜 T₀) :
    ∃ P' ∈ feasiblePartitions 𝒜 S, P.parts.card < P'.parts.card ∧
      ∀ f : Finset N → ℝ, f T₀ ≤ ∑ U ∈ Q.parts, f U →
        ∑ T ∈ P.parts, f T ≤ ∑ U ∈ P'.parts, f U := by
  let F : ∀ T ∈ P.parts, Finpartition T := fun T hT ↦
    if h : T = T₀ then h ▸ Q else Finpartition.indiscrete (P.ne_bot hT)
  let P' : Finpartition S := P.bind F
  have hF_parts_eq : (F T₀ hT₀).parts = Q.parts := by
    dsimp only [F]
    simp
  have hF_parts_ne {T : Finset N} (hT : T ∈ P.parts) (hne : T ≠ T₀) :
      (F T hT).parts = {T} := by
    dsimp only [F]
    simp [hne]
  have hSne : S ≠ ∅ := by
    intro h0
    have hT₀ne : T₀ ≠ ∅ := P.ne_empty hT₀
    exact hT₀ne (Finset.subset_empty.mp ((P.le hT₀).trans_eq h0))
  have hT₀ne : T₀ ≠ ∅ := P.ne_empty hT₀
  have hQcard : 2 ≤ Q.parts.card := card_parts_ge_two_of_mem_feasiblePartitions hT₀ne hQ
  have hcard_gt : P.parts.card < P'.parts.card := by
    rw [show P'.parts.card = ∑ A ∈ P.parts.attach, (F A.1 A.2).parts.card from
      Finpartition.card_bind F]
    have hsum1 : P.parts.card = ∑ _A ∈ P.parts.attach, (1 : ℕ) := by
      simp [Finset.card_attach]
    rw [hsum1]
    refine Finset.sum_lt_sum (fun A _ ↦ ?_) ⟨⟨T₀, hT₀⟩, Finset.mem_attach _ _, ?_⟩
    · by_cases hA : A.1 = T₀
      · subst hA
        rw [hF_parts_eq]
        omega
      · rw [hF_parts_ne A.2 hA, Finset.card_singleton]
    · rw [hF_parts_eq]
      omega
  have hP'_feas : P' ∈ feasiblePartitions 𝒜 S := by
    rw [mem_feasiblePartitions_iff]
    refine ⟨?_, fun U hU ↦ ?_⟩
    · intro heq
      have hcardP : 2 ≤ P.parts.card := card_parts_ge_two_of_mem_feasiblePartitions hSne hP
      have h1 : P'.parts.card = 1 := by rw [heq, Finset.card_singleton]
      omega
    · rw [Finpartition.mem_bind] at hU
      rcases hU with ⟨A, hA, hUA⟩
      by_cases hAT₀ : A = T₀
      · subst hAT₀
        rw [hF_parts_eq] at hUA
        exact (mem_feasiblePartitions_iff.mp hQ).2 U hUA
      · rw [hF_parts_ne hA hAT₀, Finset.mem_singleton] at hUA
        rw [hUA]
        exact (mem_feasiblePartitions_iff.mp hP).2 A hA
  refine ⟨P', hP'_feas, hcard_gt, fun f hQf ↦ ?_⟩
  have hP'_sum : ∑ U ∈ P'.parts, f U = ∑ A ∈ P.parts.attach, ∑ U ∈ (F A.1 A.2).parts, f U := by
    change ∑ U ∈ (Finpartition.combine (fun i : P.parts ↦ F i.1 i.2) P.supIndep.attach).parts,
      f U = _
    rw [Finpartition.sum_combine]
  rw [hP'_sum]
  have hP_sum : ∑ T ∈ P.parts, f T = ∑ A ∈ P.parts.attach, f A.1 :=
    (Finset.sum_attach P.parts f).symm
  rw [hP_sum]
  refine Finset.sum_le_sum fun A _ ↦ ?_
  by_cases hA : A.1 = T₀
  · have hA_eq : A = ⟨T₀, hT₀⟩ := Subtype.ext hA
    rw [hA_eq, hF_parts_eq]
    exact hQf
  · rw [hF_parts_ne A.2 hA, Finset.sum_singleton]

private lemma exists_discrete_pair_finpartition {S : Finset N}
    (hSne : S ≠ ∅) (hcard : 2 ≤ S.card) :
    (feasiblePartitions (Finset.univ : Finset (Finset N)) S).Nonempty := by
  obtain ⟨a, haS⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
  have hErase_ne : (S.erase a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem haS]
    omega
  have ha_ne_erase : ({a} : Finset N) ≠ S.erase a := by
    intro heq
    have := Finset.mem_singleton_self a
    rw [heq] at this
    exact Finset.notMem_erase a S this
  let parts : Finset (Finset N) := {{a}, S.erase a}
  let P : Finpartition S := Finpartition.ofExistsUnique parts
    (fun p hp ↦ by
      simp only [parts, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Finset.singleton_subset_iff.mpr haS
      · exact Finset.erase_subset a S)
    (fun b hb ↦ by
      by_cases hba : b = a
      · subst hba
        refine ⟨{b}, ⟨by simp [parts], Finset.mem_singleton_self b⟩, ?_⟩
        rintro t ⟨ht, hbt⟩
        simp only [parts, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · rfl
        · exact False.elim (Finset.notMem_erase b S hbt)
      · refine ⟨S.erase a, ⟨by simp [parts], Finset.mem_erase.mpr ⟨hba, hb⟩⟩, ?_⟩
        rintro t ⟨ht, hbt⟩
        simp only [parts, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact False.elim (hba (Finset.mem_singleton.mp hbt))
        · rfl)
    (by
      simp only [parts, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(Finset.singleton_ne_empty a).symm, (Finset.nonempty_iff_ne_empty.mp hErase_ne).symm⟩)
  refine ⟨P, mem_feasiblePartitions_iff.mpr ⟨?_, fun T hT ↦ ?_⟩⟩
  · intro heq
    have haP : ({a} : Finset N) ∈ P.parts := by simp [P, parts]
    rw [heq, Finset.mem_singleton] at haP
    have h1 : S.card = 1 := by rw [← haP, Finset.card_singleton]
    omega
  · simp only [P, Finpartition.ofExistsUnique_parts, parts, Finset.mem_insert,
      Finset.mem_singleton] at hT
    rw [mem_nontrivialCoalitions_iff]
    rcases hT with rfl | rfl
    · refine ⟨Finset.mem_univ _, Finset.singleton_ne_empty a, fun h ↦ ?_⟩
      obtain ⟨b, hb⟩ := hErase_ne
      have hb_univ : b ∈ ({a} : Finset N) := h.symm ▸ Finset.mem_univ b
      exact (Finset.mem_erase.mp hb).1 (Finset.mem_singleton.mp hb_univ)
    · refine ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mp hErase_ne, fun h ↦ ?_⟩
      have ha_univ : a ∈ S.erase a := h.symm ▸ Finset.mem_univ a
      exact Finset.notMem_erase a S ha_univ

/-- For a nontrivial coalition `S` in the full coalition system `Finset.univ`,
`feasiblePartitions Finset.univ S = ∅` if and only if `S.card = 1`. -/
theorem feasiblePartitions_univ_eq_empty_iff {S : Finset N}
    (hS : S ∈ nontrivialCoalitions (Finset.univ : Finset (Finset N))) :
    feasiblePartitions (Finset.univ : Finset (Finset N)) S = ∅ ↔ S.card = 1 := by
  have hSne : S ≠ ∅ := (mem_nontrivialCoalitions_iff.mp hS).2.1
  constructor
  · intro hempty
    by_contra hne1
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
    have hge2 : 2 ≤ S.card := by omega
    obtain ⟨P, hP⟩ := exists_discrete_pair_finpartition hSne hge2
    rw [hempty] at hP
    exact Set.notMem_empty P hP
  · intro hcard1
    rw [Set.eq_empty_iff_forall_notMem]
    intro P hP
    have hle : P.parts.card ≤ S.card := P.card_parts_le_card
    have hge : 2 ≤ P.parts.card := card_parts_ge_two_of_mem_feasiblePartitions hSne hP
    omega

end PartitionHelpers

section EssentialOnDefs

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Parametric `u`-essentiality of a coalition `S ∈ 𝒜*` relative to an arbitrary test set
`X ⊆ N → ℝ` (generalizing `\label{def:u-ess}` on `uCore 𝒜 v u` and `\label{rem:szukmag}` on the
`u`-least-core `lexiSet 𝒜 v u 1`). -/
def IsUEssentialOn (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ)
    (X : Set (N → ℝ)) (S : Finset N) : Prop :=
  S ∈ nontrivialCoalitions 𝒜 ∧
    (feasiblePartitions 𝒜 S = ∅ ∨
      ∃ x ∈ X, ∀ P ∈ feasiblePartitions 𝒜 S,
        ∑ T ∈ P.parts, uExcess v u T x < uExcess v u S x)

theorem isUEssentialOn_def (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ)
    (X : Set (N → ℝ)) (S : Finset N) :
    IsUEssentialOn 𝒜 v u X S =
      (S ∈ nontrivialCoalitions 𝒜 ∧
        (feasiblePartitions 𝒜 S = ∅ ∨
          ∃ x ∈ X, ∀ P ∈ feasiblePartitions 𝒜 S,
            ∑ T ∈ P.parts, uExcess v u T x < uExcess v u S x)) := by
  rfl

theorem isUEssentialOn_iff {𝒜 : Finset (Finset N)} {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ}
    {X : Set (N → ℝ)} {S : Finset N} :
    IsUEssentialOn 𝒜 v u X S ↔
      S ∈ nontrivialCoalitions 𝒜 ∧
        (feasiblePartitions 𝒜 S = ∅ ∨
          ∃ x ∈ X, ∀ P ∈ feasiblePartitions 𝒜 S,
            ∑ T ∈ P.parts, uExcess v u T x < uExcess v u S x) := by
  rfl

/-- The finite collection `ℰ_X^u` of coalitions satisfying `IsUEssentialOn 𝒜 v u X`. -/
noncomputable def uEssentialCoalitionsOn (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (X : Set (N → ℝ)) : Finset (Finset N) := by
  classical exact (nontrivialCoalitions 𝒜).filter fun S ↦ IsUEssentialOn 𝒜 v u X S

@[simp]
theorem mem_uEssentialCoalitionsOn_iff {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {X : Set (N → ℝ)} {S : Finset N} :
    S ∈ uEssentialCoalitionsOn 𝒜 v u X ↔ IsUEssentialOn 𝒜 v u X S := by
  classical
  simp only [uEssentialCoalitionsOn, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(isUEssentialOn_iff.mp h).1, h⟩⟩

theorem uEssentialCoalitionsOn_subset (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (X : Set (N → ℝ)) :
    uEssentialCoalitionsOn 𝒜 v u X ⊆ nontrivialCoalitions 𝒜 := by
  classical
  exact Finset.filter_subset _ _

theorem isUEssentialOn_uCore_iff (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (S : Finset N) :
    IsUEssentialOn 𝒜 v u (uCore 𝒜 v u) S ↔ IsUEssential 𝒜 v u S := by
  rw [isUEssentialOn_iff, isUEssential_def]

@[simp]
theorem uEssentialCoalitionsOn_uCore (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) :
    uEssentialCoalitionsOn 𝒜 v u (uCore 𝒜 v u) = uEssentialCoalitions 𝒜 v u := by
  ext S
  simp only [mem_uEssentialCoalitionsOn_iff, mem_uEssentialCoalitions_iff]
  exact isUEssentialOn_uCore_iff 𝒜 v u S

theorem isUEssentialOn_mono {𝒜 : Finset (Finset N)} {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ}
    {X₁ X₂ : Set (N → ℝ)} (hsub : X₁ ⊆ X₂) {S : Finset N}
    (hS : IsUEssentialOn 𝒜 v u X₁ S) : IsUEssentialOn 𝒜 v u X₂ S := by
  rw [isUEssentialOn_iff] at hS ⊢
  refine ⟨hS.1, hS.2.elim Or.inl fun ⟨x, hx, hP⟩ ↦ Or.inr ⟨x, hsub hx, hP⟩⟩

theorem uEssentialCoalitionsOn_mono {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {X₁ X₂ : Set (N → ℝ)} (hsub : X₁ ⊆ X₂) :
    uEssentialCoalitionsOn 𝒜 v u X₁ ⊆ uEssentialCoalitionsOn 𝒜 v u X₂ := by
  intro S hS
  rw [mem_uEssentialCoalitionsOn_iff] at hS ⊢
  exact isUEssentialOn_mono hsub hS

/-- For balanced classical TU-games (`𝒜 = Finset.univ`, `u = idUtility`, nonempty core),
`u`-essentiality coincides with classical essentiality (`main.tex:718`). -/
theorem isUEssential_id_univ_iff_isEssential {v : Finset N → ℝ}
    (hcore : (uCore (Finset.univ : Finset (Finset N)) v idUtility).Nonempty) {S : Finset N} :
    IsUEssential (Finset.univ : Finset (Finset N)) v idUtility S ↔ IsEssential v S := by
  rw [isUEssential_def, isEssential_def]
  refine and_congr_right fun hS ↦ ?_
  have hsum_eq : ∀ (x : N → ℝ) (P : Finpartition S),
      ∑ T ∈ P.parts, uExcess v idUtility T x =
        (∑ T ∈ P.parts, v T) - coalitionSum x S := by
    intro x P
    simp only [uExcess_apply, idUtility_apply, excess_apply, Finset.sum_sub_distrib,
      sum_coalitionSum_finpartition]
  have hS_eq : ∀ x : N → ℝ, uExcess v idUtility S x = v S - coalitionSum x S := by
    intro x
    simp
  rw [← feasiblePartitions_univ_eq_empty_iff hS]
  by_cases hempty : feasiblePartitions (Finset.univ : Finset (Finset N)) S = ∅
  · simp [hempty]
  · simp only [hempty, false_or]
    have hP_iff : ∀ P : Finpartition S,
        P ∈ feasiblePartitions (Finset.univ : Finset (Finset N)) S ↔ P.parts ≠ {S} := by
      intro P
      rw [mem_feasiblePartitions_iff]
      refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, fun T hT ↦ ?_⟩⟩
      rw [mem_nontrivialCoalitions_iff]
      refine ⟨Finset.mem_univ _, P.ne_empty hT, fun hTun ↦ ?_⟩
      have hsub : Finset.univ ⊆ S := hTun ▸ P.le hT
      exact (mem_nontrivialCoalitions_iff.mp hS).2.2
        (Finset.eq_univ_iff_forall.mpr fun i ↦ hsub (Finset.mem_univ i))
    constructor
    · rintro ⟨x, _, hx⟩ P hP
      have hlt := hx P ((hP_iff P).mpr hP)
      rw [hsum_eq x P, hS_eq x] at hlt
      linarith
    · intro hall
      obtain ⟨x₀, hx₀⟩ := hcore
      refine ⟨x₀, hx₀, fun P hP ↦ ?_⟩
      rw [hsum_eq x₀ P, hS_eq x₀]
      linarith [hall P ((hP_iff P).mp hP)]

theorem uEssentialCoalitions_id_univ_eq_essentialCoalitions {v : Finset N → ℝ}
    (hcore : (uCore (Finset.univ : Finset (Finset N)) v idUtility).Nonempty) :
    uEssentialCoalitions (Finset.univ : Finset (Finset N)) v idUtility =
      essentialCoalitions v := by
  ext S
  simp only [mem_uEssentialCoalitions_iff, mem_essentialCoalitions_iff]
  exact isUEssential_id_univ_iff_isEssential hcore

/-- Under `IsUBalanced 𝒜 v u` and `IsBalancedSystem 𝒜*`, `t₁ = lexiOptVal 𝒜 v u 1 ≤ 0`. -/
theorem lexiOptVal_one_nonpos_of_isUBalanced [Nonempty N] {𝒜 : Finset (Finset N)}
    {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (hubal : IsUBalanced 𝒜 v u) :
    lexiOptVal 𝒜 v u 1 ≤ 0 := by
  have h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty := isBalancedSystem_nonempty hbal
  have hrem0 : (lexiRem 𝒜 v u 0).Nonempty := by simpa [lexiRem_zero] using h𝒜ne
  obtain ⟨x₁, hx₁⟩ := exists_isOptimal_lexiStep hu hbal 0 hrem0
  obtain ⟨xc, hxc⟩ := (uCore_nonempty_iff_isUBalanced hu).mpr hubal
  obtain ⟨hxc_pre, hxc_le⟩ := mem_uCore_iff.mp hxc
  have hx₁_min := (isOptimalMinMaxUExcess_iff.mp hx₁).2.2
  refine hx₁_min xc (by simpa [lexiSet_zero] using hxc_pre) 0 fun S hS ↦ ?_
  rw [nontrivialCoalitions_eq_self (lexiRem_subset 𝒜 v u 0), lexiRem_zero] at hS
  exact hxc_le S hS

/-- Under `IsUBalanced 𝒜 v u` and `IsBalancedSystem 𝒜*`, the `u`-least-core `lexiSet 𝒜 v u 1`
is contained in `uCore 𝒜 v u`. -/
theorem lexiSet_one_subset_uCore_of_isUBalanced [Nonempty N] {𝒜 : Finset (Finset N)}
    {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (hubal : IsUBalanced 𝒜 v u) :
    lexiSet 𝒜 v u 1 ⊆ uCore 𝒜 v u := by
  have h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty := isBalancedSystem_nonempty hbal
  have hrem0 : (lexiRem 𝒜 v u 0).Nonempty := by simpa [lexiRem_zero] using h𝒜ne
  have hmin := hasMinMaxUExcess_lexiStep hu hbal 0 hrem0
  obtain ⟨hXeq, _, _⟩ := lexiSet_succ_eq_of_hasMinMax hrem0 hmin
  have ht₁ : lexiOptVal 𝒜 v u 1 ≤ 0 := lexiOptVal_one_nonpos_of_isUBalanced hu hbal hubal
  intro x hx
  rw [hXeq] at hx
  rw [mem_uCore_iff]
  refine ⟨lexiSet_subset_preimputations 𝒜 v u 0 hx.1, fun S hS ↦ ?_⟩
  have hle : uExcess v u S x ≤ lexiOptVal 𝒜 v u 1 := hx.2 S (by simpa [lexiRem_zero] using hS)
  exact hle.trans ht₁

end EssentialOnDefs

section SublevelAndRestriction

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Parametric partition restriction lemma (`\label{lemma:rest1}`): if `S ∈ 𝒜* \ ℰ_X^u` and
`x ∈ X`, there exists a nontrivial partition `ℬ* ∈ 𝒟_S^{𝒜*}` whose parts all lie in `ℰ_X^u`
and satisfy `u_S(e(S, x)) ≤ ∑ T ∈ ℬ*, u_T(e(T, x))`. -/
theorem lemma_rest1_on {𝒜 : Finset (Finset N)} {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ}
    {X : Set (N → ℝ)} {S : Finset N} (hS : S ∈ nontrivialCoalitions 𝒜)
    (hnot : S ∉ uEssentialCoalitionsOn 𝒜 v u X) {x : N → ℝ} (hx : x ∈ X) :
    ∃ P ∈ feasiblePartitions 𝒜 S, (∀ T ∈ P.parts, T ∈ uEssentialCoalitionsOn 𝒜 v u X) ∧
      uExcess v u S x ≤ ∑ T ∈ P.parts, uExcess v u T x := by
  have hnotEss : ¬ IsUEssentialOn 𝒜 v u X S := fun h ↦
    hnot (mem_uEssentialCoalitionsOn_iff.mpr h)
  rw [isUEssentialOn_iff] at hnotEss
  push Not at hnotEss
  obtain ⟨hne_emp, hex⟩ := hnotEss hS
  obtain ⟨P₀, hP₀_feas, hP₀_le⟩ := hex x hx
  have hStrong : ∀ m : ℕ, ∀ P ∈ feasiblePartitions 𝒜 S, S.card - P.parts.card ≤ m →
      uExcess v u S x ≤ ∑ T ∈ P.parts, uExcess v u T x →
      ∃ P' ∈ feasiblePartitions 𝒜 S, (∀ T ∈ P'.parts, T ∈ uEssentialCoalitionsOn 𝒜 v u X) ∧
        uExcess v u S x ≤ ∑ T ∈ P'.parts, uExcess v u T x := by
    intro m
    induction m with
    | zero =>
        intro P hP hm hsum
        refine ⟨P, hP, fun T hT ↦ ?_, hsum⟩
        by_contra hTnot
        have hTA : T ∈ nontrivialCoalitions 𝒜 := (mem_feasiblePartitions_iff.mp hP).2 T hT
        have hTnotEss : ¬ IsUEssentialOn 𝒜 v u X T := fun h ↦
          hTnot (mem_uEssentialCoalitionsOn_iff.mpr h)
        rw [isUEssentialOn_iff] at hTnotEss
        push Not at hTnotEss
        obtain ⟨_, hexT⟩ := hTnotEss hTA
        obtain ⟨Q, hQ_feas, hQ_le⟩ := hexT x hx
        obtain ⟨P', _, hcard_gt, _⟩ := splice_finpartition hP hT hQ_feas
        have hle1 : P'.parts.card ≤ S.card := P'.card_parts_le_card
        have hle2 : S.card ≤ P.parts.card := by omega
        omega
    | succ m ih =>
        intro P hP hm hsum
        by_cases hall : ∀ T ∈ P.parts, T ∈ uEssentialCoalitionsOn 𝒜 v u X
        · exact ⟨P, hP, hall, hsum⟩
        · push Not at hall
          obtain ⟨T₀, hT₀, hT₀not⟩ := hall
          have hT₀A : T₀ ∈ nontrivialCoalitions 𝒜 := (mem_feasiblePartitions_iff.mp hP).2 T₀ hT₀
          have hT₀notEss : ¬ IsUEssentialOn 𝒜 v u X T₀ := fun h ↦
            hT₀not (mem_uEssentialCoalitionsOn_iff.mpr h)
          rw [isUEssentialOn_iff] at hT₀notEss
          push Not at hT₀notEss
          obtain ⟨_, hexT⟩ := hT₀notEss hT₀A
          obtain ⟨Q, hQ_feas, hQ_le⟩ := hexT x hx
          obtain ⟨P', hP'_feas, hcard_gt, hsum'⟩ := splice_finpartition hP hT₀ hQ_feas
          have hle_P' : P'.parts.card ≤ S.card := P'.card_parts_le_card
          refine ih P' hP'_feas (by omega) ?_
          exact hsum.trans (hsum' (fun T ↦ uExcess v u T x) hQ_le)
  exact hStrong (S.card - P₀.parts.card) P₀ hP₀_feas le_rfl hP₀_le

/-- Original `\label{lemma:rest1}` on `uCore 𝒜 v u`. -/
theorem lemma_rest1 {𝒜 : Finset (Finset N)} {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ}
    {S : Finset N} (hS : S ∈ nontrivialCoalitions 𝒜)
    (hnot : S ∉ uEssentialCoalitions 𝒜 v u) {x : N → ℝ} (hx : x ∈ uCore 𝒜 v u) :
    ∃ P ∈ feasiblePartitions 𝒜 S, (∀ T ∈ P.parts, T ∈ uEssentialCoalitions 𝒜 v u) ∧
      uExcess v u S x ≤ ∑ T ∈ P.parts, uExcess v u T x := by
  rw [← uEssentialCoalitionsOn_uCore] at hnot ⊢
  exact lemma_rest1_on hS hnot hx

omit [DecidableEq N] in
/-- Sublevel set `X(𝒮, t) = {x ∈ I*(v) | ∀ S ∈ 𝒮, u_S(e_v(S, x)) ≤ t}` (`main.tex:890`). -/
def sublevelSet (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ) (𝒮 : Finset (Finset N))
    (t : ℝ) : Set (N → ℝ) :=
  {x ∈ preimputations v | ∀ S ∈ 𝒮, uExcess v u S x ≤ t}

omit [DecidableEq N] in
theorem sublevelSet_def (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ) (𝒮 : Finset (Finset N))
    (t : ℝ) :
    sublevelSet v u 𝒮 t = {x ∈ preimputations v | ∀ S ∈ 𝒮, uExcess v u S x ≤ t} := by
  rfl

omit [DecidableEq N] in
@[simp]
theorem mem_sublevelSet_iff {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ}
    {𝒮 : Finset (Finset N)} {t : ℝ} {x : N → ℝ} :
    x ∈ sublevelSet v u 𝒮 t ↔ x ∈ preimputations v ∧ ∀ S ∈ 𝒮, uExcess v u S x ≤ t := by
  rfl

omit [DecidableEq N] in
theorem sublevelSet_antitone_coalitions (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ)
    {𝒮₁ 𝒮₂ : Finset (Finset N)} (hsub : 𝒮₁ ⊆ 𝒮₂) (t : ℝ) :
    sublevelSet v u 𝒮₂ t ⊆ sublevelSet v u 𝒮₁ t := fun _ hx ↦
  ⟨hx.1, fun S hS ↦ hx.2 S (hsub hS)⟩

omit [DecidableEq N] in
/-- Monotonicity of `X(𝒮, t)` in `t` (`\label{lemma:X(t')<=X(t")}`). -/
theorem sublevelSet_mono_val (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ)
    (𝒮 : Finset (Finset N)) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    sublevelSet v u 𝒮 t₁ ⊆ sublevelSet v u 𝒮 t₂ := fun _ hx ↦
  ⟨hx.1, fun S hS ↦ (hx.2 S hS).trans ht⟩

/-- Convexity of `sublevelSet v u 𝒮 t` for any `𝒮 ⊆ 𝒜*` and `t : ℝ`. -/
theorem sublevelSet_convex {𝒜 : Finset (Finset N)} (v : Finset N → ℝ)
    {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u) {𝒮 : Finset (Finset N)}
    (h𝒮 : 𝒮 ⊆ nontrivialCoalitions 𝒜) (t : ℝ) :
    Convex ℝ (sublevelSet v u 𝒮 t) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, fun S hS ↦ ?_⟩
  · exact (isConvexPolyhedron_preimputations (N := N) v).convex hx.1 hy.1 ha hb hab
  · have hSA := h𝒮 hS
    have hx_le := hx.2 S hS
    have hy_le := hy.2 S hS
    rw [uExcess_apply] at hx_le hy_le ⊢
    have hcomb : excess v S (a • x + b • y) = a * excess v S x + b * excess v S y :=
      excess_affine_comb v S x y hab
    have hm_le : a * excess v S x + b * excess v S y ≤ max (excess v S x) (excess v S y) := by
      have h1 : a * excess v S x ≤ a * max (excess v S x) (excess v S y) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) ha
      have h2 : b * excess v S y ≤ b * max (excess v S x) (excess v S y) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hb
      calc a * excess v S x + b * excess v S y
          ≤ a * max (excess v S x) (excess v S y) + b * max (excess v S x) (excess v S y) :=
            add_le_add h1 h2
        _ = (a + b) * max (excess v S x) (excess v S y) := (add_mul _ _ _).symm
        _ = max (excess v S x) (excess v S y) := by rw [hab, one_mul]
    rw [hcomb]
    have hmono := (hu.strictMono hSA).monotone hm_le
    rcases le_total (excess v S x) (excess v S y) with hxy | hyx
    · rw [max_eq_right hxy] at hmono
      exact hmono.trans hy_le
    · rw [max_eq_left hyx] at hmono
      exact hmono.trans hx_le

omit [Fintype N] [DecidableEq N] in
private lemma continuous_coalitionSum (T : Finset N) :
    Continuous fun x : N → ℝ ↦ coalitionSum x T := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa [coalitionSum_empty] using continuous_const
  | insert i T hi ih =>
      have hsum : (fun x : N → ℝ ↦ coalitionSum x (insert i T)) =
          fun x ↦ x i + coalitionSum x T := by
        ext x
        simp [coalitionSum_apply, Finset.sum_insert hi]
      rw [hsum]
      exact (continuous_apply i).add ih

/-- Closedness of `sublevelSet v u 𝒮 t` for any `𝒮 ⊆ 𝒜*` and `t : ℝ`. -/
theorem sublevelSet_isClosed {𝒜 : Finset (Finset N)} (v : Finset N → ℝ)
    {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u) {𝒮 : Finset (Finset N)}
    (h𝒮 : 𝒮 ⊆ nontrivialCoalitions 𝒜) (t : ℝ) :
    IsClosed (sublevelSet v u 𝒮 t) := by
  have heq : sublevelSet v u 𝒮 t =
      preimputations v ∩ ⋂ S ∈ 𝒮, {x : N → ℝ | uExcess v u S x ≤ t} := by
    ext x
    simp [mem_sublevelSet_iff]
  rw [heq]
  refine (isConvexPolyhedron_preimputations (N := N) v).isClosed.inter ?_
  refine isClosed_biInter fun S hS ↦ ?_
  have hcont_exc : Continuous fun x : N → ℝ ↦ excess v S x := by
    simp_rw [excess_apply]
    exact continuous_const.sub (continuous_coalitionSum S)
  have hcont_uexc : Continuous fun x : N → ℝ ↦ uExcess v u S x := by
    simp_rw [uExcess_apply]
    exact (hu.continuous (h𝒮 hS)).comp hcont_exc
  exact isClosed_le hcont_uexc continuous_const

theorem lexiSet_one_eq_sublevelSet [Nonempty N] {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) :
    lexiSet 𝒜 v u 1 = sublevelSet v u (nontrivialCoalitions 𝒜) (lexiOptVal 𝒜 v u 1) := by
  have h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty := isBalancedSystem_nonempty hbal
  have hrem0 : (lexiRem 𝒜 v u 0).Nonempty := by simpa [lexiRem_zero] using h𝒜ne
  have hmin := hasMinMaxUExcess_lexiStep hu hbal 0 hrem0
  obtain ⟨hXeq, _, _⟩ := lexiSet_succ_eq_of_hasMinMax hrem0 hmin
  rw [hXeq, lexiSet_zero, lexiRem_zero]
  rfl

/-- Nonemptiness, convexity, and closedness of `X(𝒮, t)` (`\label{lemma:convex}`, repaired with
`IsBalancedSystem 𝒜*` so `t₁ = lexiOptVal 𝒜 v u 1` exists). -/
theorem sublevelSet_convex_closed_nonempty [Nonempty N] {𝒜 : Finset (Finset N)}
    {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) {𝒮 : Finset (Finset N)}
    (h𝒮 : 𝒮 ⊆ nontrivialCoalitions 𝒜) {t : ℝ} (ht : lexiOptVal 𝒜 v u 1 ≤ t) :
    (sublevelSet v u 𝒮 t).Nonempty ∧ Convex ℝ (sublevelSet v u 𝒮 t) ∧
      IsClosed (sublevelSet v u 𝒮 t) := by
  refine ⟨?_, sublevelSet_convex v hu h𝒮 t, sublevelSet_isClosed v hu h𝒮 t⟩
  obtain ⟨x₁, hx₁⟩ := lexiSet_nonempty hu hbal 1
  rw [lexiSet_one_eq_sublevelSet hu hbal] at hx₁
  exact ⟨x₁, sublevelSet_antitone_coalitions v u h𝒮 t (sublevelSet_mono_val v u _ ht hx₁)⟩

/-- Strict monotonicity of `u_S(e_v(S, ·))` along proper convex combinations
(`\label{lemma:monotone}`). -/
theorem uExcess_strict_convexComb {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u) {S : Finset N}
    (hS : S ∈ nontrivialCoalitions 𝒜) {x₁ x₂ : N → ℝ}
    (hlt : uExcess v u S x₁ < uExcess v u S x₂) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    uExcess v u S x₁ < uExcess v u S (a • x₁ + b • x₂) ∧
      uExcess v u S (a • x₁ + b • x₂) < uExcess v u S x₂ := by
  rw [uExcess_apply, uExcess_apply] at hlt
  have hexc : excess v S x₁ < excess v S x₂ := (hu.strictMono hS).lt_iff_lt.mp hlt
  have hcomb : excess v S (a • x₁ + b • x₂) = a * excess v S x₁ + b * excess v S x₂ :=
    excess_affine_comb v S x₁ x₂ hab
  have h1 : excess v S x₁ < excess v S (a • x₁ + b • x₂) := by
    rw [hcomb]
    have hmul : a * excess v S x₁ + b * excess v S x₁ = excess v S x₁ := by
      calc a * excess v S x₁ + b * excess v S x₁ = (a + b) * excess v S x₁ :=
            (add_mul _ _ _).symm
        _ = excess v S x₁ := by rw [hab, one_mul]
    nlinarith [mul_lt_mul_of_pos_left hexc hb]
  have h2 : excess v S (a • x₁ + b • x₂) < excess v S x₂ := by
    rw [hcomb]
    have hmul : a * excess v S x₂ + b * excess v S x₂ = excess v S x₂ := by
      calc a * excess v S x₂ + b * excess v S x₂ = (a + b) * excess v S x₂ :=
            (add_mul _ _ _).symm
        _ = excess v S x₂ := by rw [hab, one_mul]
    nlinarith [mul_lt_mul_of_pos_left hexc ha]
  simp only [uExcess_apply]
  exact ⟨hu.strictMono hS h1, hu.strictMono hS h2⟩

/-- Parametric equality at `t₁` (`\label{lemma:X1=X1'}`): under `[Nonempty N]`, balanced `𝒜*`,
`u`-balanced `v`, and `lexiSet 𝒜 v u 1 ⊆ X`, restricting to `ℰ_X^u` does not enlarge
`X(·, t₁)`. -/
theorem sublevelSet_t1_eq_on [Nonempty N] {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {X : Set (N → ℝ)} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (hubal : IsUBalanced 𝒜 v u)
    (hXsub : lexiSet 𝒜 v u 1 ⊆ X) :
    sublevelSet v u (nontrivialCoalitions 𝒜) (lexiOptVal 𝒜 v u 1) =
      sublevelSet v u (uEssentialCoalitionsOn 𝒜 v u X) (lexiOptVal 𝒜 v u 1) := by
  let t₁ := lexiOptVal 𝒜 v u 1
  let ℰ := uEssentialCoalitionsOn 𝒜 v u X
  let K₁ := sublevelSet v u (nontrivialCoalitions 𝒜) t₁
  let K₂ := sublevelSet v u ℰ t₁
  have ht₁_nonpos : t₁ ≤ 0 := lexiOptVal_one_nonpos_of_isUBalanced hu hbal hubal
  have h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty := isBalancedSystem_nonempty hbal
  have hrem0 : (lexiRem 𝒜 v u 0).Nonempty := by simpa [lexiRem_zero] using h𝒜ne
  have ht₁_range : t₁ ∈ utilityRange 𝒜 u := lexiOptVal_mem_utilityRange hu hbal 0 hrem0
  refine Set.Subset.antisymm (sublevelSet_antitone_coalitions v u
    (uEssentialCoalitionsOn_subset 𝒜 v u X) t₁) fun x₁ hx₁K₂ ↦ ?_
  by_contra hx₁notK₁
  have hK₁_prop := sublevelSet_convex_closed_nonempty (v := v) (t := t₁) hu hbal
    (Finset.Subset.rfl : nontrivialCoalitions 𝒜 ⊆ _) le_rfl
  rcases hK₁_prop with ⟨hK₁_ne, hK₁_conv, hK₁_closed⟩
  let K : Set (EuclideanSpace ℝ N) := (fun w : EuclideanSpace ℝ N ↦ w.ofLp) ⁻¹' K₁
  have hKne : K.Nonempty := by
    obtain ⟨y, hy⟩ := hK₁_ne
    exact ⟨WithLp.toLp 2 y, hy⟩
  have hKclosed : IsClosed K :=
    hK₁_closed.preimage (PiLp.continuous_ofLp 2 (fun _ : N ↦ ℝ))
  have hKconv : Convex ℝ K := fun u₀ hu₀ v₀ hv₀ a b ha hb hab ↦
    hK₁_conv hu₀ hv₀ ha hb hab
  obtain ⟨vStar, hvStar, hvStar_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hKne hKclosed.isComplete hKconv (WithLp.toLp 2 x₁)
  let xStar : N → ℝ := vStar.ofLp
  have hxStarK₁ : xStar ∈ K₁ := hvStar
  have hxStarX : xStar ∈ X := hXsub (by rwa [lexiSet_one_eq_sublevelSet hu hbal])
  let 𝒮₁ : Finset (Finset N) := (nontrivialCoalitions 𝒜).filter fun S ↦ t₁ < uExcess v u S x₁
  have h𝒮₁_ne : 𝒮₁.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
    apply hx₁notK₁
    exact mem_sublevelSet_iff.mpr ⟨(mem_sublevelSet_iff.mp hx₁K₂).1, fun S hS ↦
      not_lt.mp (hempty hS)⟩
  let sFun : Finset N → ℝ := fun S ↦
    (uInv u S t₁ - excess v S xStar) / (excess v S x₁ - excess v S xStar)
  obtain ⟨S₁, hS₁_mem, hS₁_eq⟩ := Finset.exists_mem_eq_inf' h𝒮₁_ne sFun
  let sStar : ℝ := 𝒮₁.inf' h𝒮₁_ne sFun
  have hS₁_props : ∀ S ∈ 𝒮₁, excess v S xStar ≤ uInv u S t₁ ∧
      uInv u S t₁ < excess v S x₁ ∧ 0 ≤ sFun S ∧ sFun S < 1 := by
    intro S hS
    have hSA := (Finset.mem_filter.mp hS).1
    have hgt : t₁ < uExcess v u S x₁ := (Finset.mem_filter.mp hS).2
    have hle : uExcess v u S xStar ≤ t₁ := (mem_sublevelSet_iff.mp hxStarK₁).2 S hSA
    have he₁ : excess v S xStar ≤ uInv u S t₁ :=
      (u_le_iff_le_uInv hu hSA ht₁_range).mp (uExcess_apply v u S xStar ▸ hle)
    have he₂ : uInv u S t₁ < excess v S x₁ := by
      rw [uExcess_apply, ← u_uInv hu hSA ht₁_range] at hgt
      exact (hu.strictMono hSA).lt_iff_lt.mp hgt
    have hden : 0 < excess v S x₁ - excess v S xStar := by linarith
    refine ⟨he₁, he₂, div_nonneg (by linarith) hden.le, (div_lt_one hden).mpr (by linarith)⟩
  have hsStar_ge : 0 ≤ sStar := by
    rw [show sStar = sFun S₁ from hS₁_eq]
    exact (hS₁_props S₁ hS₁_mem).2.2.1
  have hsStar_lt : sStar < 1 := by
    rw [show sStar = sFun S₁ from hS₁_eq]
    exact (hS₁_props S₁ hS₁_mem).2.2.2
  let x₂ : N → ℝ := (1 - sStar) • xStar + sStar • x₁
  have hsum1 : (1 - sStar) + sStar = 1 := by ring
  have hK₂_conv : Convex ℝ K₂ :=
    sublevelSet_convex v hu (uEssentialCoalitionsOn_subset 𝒜 v u X) t₁
  have hxStarK₂ : xStar ∈ K₂ :=
    sublevelSet_antitone_coalitions v u (uEssentialCoalitionsOn_subset 𝒜 v u X) t₁ hxStarK₁
  have hx₂K₂ : x₂ ∈ K₂ := hK₂_conv hxStarK₂ hx₁K₂ (by linarith) hsStar_ge hsum1
  have hx₂_pre : x₂ ∈ preimputations v := (mem_sublevelSet_iff.mp hx₂K₂).1
  have hx₂_le : ∀ S ∈ nontrivialCoalitions 𝒜, uExcess v u S x₂ ≤ t₁ := by
    intro S hSA
    by_cases hS₁' : S ∈ 𝒮₁
    · obtain ⟨_, _, _, _⟩ := hS₁_props S hS₁'
      have hle_s : sStar ≤ sFun S := Finset.inf'_le sFun hS₁'
      have hden : 0 < excess v S x₁ - excess v S xStar := by
        linarith [(hS₁_props S hS₁').1, (hS₁_props S hS₁').2.1]
      have hcomb : excess v S x₂ =
          (1 - sStar) * excess v S xStar + sStar * excess v S x₁ :=
        excess_affine_comb v S xStar x₁ hsum1
      have hlin : (1 - sStar) * excess v S xStar + sStar * excess v S x₁ ≤ uInv u S t₁ := by
        have hstep : sStar * (excess v S x₁ - excess v S xStar) ≤
            sFun S * (excess v S x₁ - excess v S xStar) :=
          mul_le_mul_of_nonneg_right hle_s hden.le
        rw [show sFun S * (excess v S x₁ - excess v S xStar) = uInv u S t₁ - excess v S xStar from
          div_mul_cancel₀ _ hden.ne'] at hstep
        linarith
      rw [uExcess_apply]
      exact (u_le_iff_le_uInv hu hSA ht₁_range).mpr (hcomb ▸ hlin)
    · have hx₁_le : uExcess v u S x₁ ≤ t₁ := by
        by_contra hgt
        rw [not_le] at hgt
        exact hS₁' (Finset.mem_filter.mpr ⟨hSA, hgt⟩)
      have hxStar_le : uExcess v u S xStar ≤ t₁ := (mem_sublevelSet_iff.mp hxStarK₁).2 S hSA
      have hexc₁ : excess v S x₁ ≤ uInv u S t₁ :=
        (u_le_iff_le_uInv hu hSA ht₁_range).mp (uExcess_apply v u S x₁ ▸ hx₁_le)
      have hexcStar : excess v S xStar ≤ uInv u S t₁ :=
        (u_le_iff_le_uInv hu hSA ht₁_range).mp (uExcess_apply v u S xStar ▸ hxStar_le)
      have hcomb : excess v S x₂ =
          (1 - sStar) * excess v S xStar + sStar * excess v S x₁ :=
        excess_affine_comb v S xStar x₁ hsum1
      have hlin : (1 - sStar) * excess v S xStar + sStar * excess v S x₁ ≤ uInv u S t₁ := by
        have h1 : (1 - sStar) * excess v S xStar ≤ (1 - sStar) * uInv u S t₁ :=
          mul_le_mul_of_nonneg_left hexcStar (by linarith)
        have h2 : sStar * excess v S x₁ ≤ sStar * uInv u S t₁ :=
          mul_le_mul_of_nonneg_left hexc₁ hsStar_ge
        linarith
      rw [uExcess_apply]
      exact (u_le_iff_le_uInv hu hSA ht₁_range).mpr (hcomb ▸ hlin)
  have hx₂K₁ : x₂ ∈ K₁ := mem_sublevelSet_iff.mpr ⟨hx₂_pre, hx₂_le⟩
  have hS₁A : S₁ ∈ nontrivialCoalitions 𝒜 := (Finset.mem_filter.mp hS₁_mem).1
  have hS₁_notEss : S₁ ∉ ℰ := by
    intro hmem
    have hle := (mem_sublevelSet_iff.mp hx₁K₂).2 S₁ hmem
    linarith [(Finset.mem_filter.mp hS₁_mem).2]
  have hx₂_S₁ : uExcess v u S₁ x₂ = t₁ := by
    have hden : 0 < excess v S₁ x₁ - excess v S₁ xStar := by
      linarith [(hS₁_props S₁ hS₁_mem).1, (hS₁_props S₁ hS₁_mem).2.1]
    have hcomb : excess v S₁ x₂ =
        (1 - sStar) * excess v S₁ xStar + sStar * excess v S₁ x₁ :=
      excess_affine_comb v S₁ xStar x₁ hsum1
    have hs_eq :
        sStar * (excess v S₁ x₁ - excess v S₁ xStar) = uInv u S₁ t₁ - excess v S₁ xStar := by
      rw [show sStar = sFun S₁ from hS₁_eq]
      exact div_mul_cancel₀ _ hden.ne'
    have hexc_eq : excess v S₁ x₂ = uInv u S₁ t₁ := by linarith
    rw [uExcess_apply, hexc_eq, u_uInv hu hS₁A ht₁_range]
  obtain ⟨ℬ, hℬ_feas, hℬ_ess, hℬ_sum⟩ := lemma_rest1_on hS₁A hS₁_notEss hxStarX
  have hS₁_ne : S₁ ≠ ∅ := (mem_nontrivialCoalitions_iff.mp hS₁A).2.1
  have hℬ_card : 2 ≤ ℬ.parts.card := card_parts_ge_two_of_mem_feasiblePartitions hS₁_ne hℬ_feas
  have hℬ_each_le : ∀ T ∈ ℬ.parts, uExcess v u T x₂ ≤ t₁ := fun T hT ↦
    (mem_sublevelSet_iff.mp hx₂K₂).2 T (hℬ_ess T hT)
  have hℬ_sum_le : ∑ T ∈ ℬ.parts, uExcess v u T x₂ ≤ t₁ := by
    calc ∑ T ∈ ℬ.parts, uExcess v u T x₂
        ≤ ∑ _T ∈ ℬ.parts, t₁ := Finset.sum_le_sum fun T hT ↦ hℬ_each_le T hT
      _ = (ℬ.parts.card : ℝ) * t₁ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * t₁ := mul_le_mul_of_nonpos_right (by exact_mod_cast Nat.le_of_lt hℬ_card) ht₁_nonpos
      _ = t₁ := one_mul t₁
  rcases lt_or_eq_of_le (hℬ_sum_le.trans_eq hx₂_S₁.symm) with hlt_case | heq_case
  · by_cases hs0 : sStar = 0
    · have hx₂_eq : x₂ = xStar := by simp [x₂, hs0]
      rw [hx₂_eq] at hlt_case
      linarith
    · have hs_pos : 0 < sStar := lt_of_le_of_ne hsStar_ge (Ne.symm hs0)
      have hinner : @inner ℝ (EuclideanSpace ℝ N) _ (WithLp.toLp 2 x₁ - vStar)
          (WithLp.toLp 2 x₂ - vStar) ≤ 0 :=
        (norm_eq_iInf_iff_real_inner_le_zero hKconv hvStar).mp hvStar_min
          (WithLp.toLp 2 x₂) hx₂K₁
      have hvStar_eq : vStar = WithLp.toLp 2 xStar := rfl
      have hdiff_eq : WithLp.toLp 2 x₂ - vStar = sStar • (WithLp.toLp 2 x₁ - vStar) := by
        ext i
        change x₂ i - xStar i = sStar * (x₁ i - xStar i)
        dsimp only [x₂]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hdiff_eq, inner_smul_right, real_inner_self_eq_norm_sq] at hinner
      have hsq_nonpos : ‖WithLp.toLp 2 x₁ - vStar‖ ^ 2 ≤ 0 := by nlinarith
      have hnorm0 : ‖WithLp.toLp 2 x₁ - vStar‖ = 0 := by
        nlinarith [norm_nonneg (WithLp.toLp 2 x₁ - vStar)]
      have heqLp : WithLp.toLp 2 x₁ = vStar := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
      have hx₁_eq : x₁ = xStar := by
        ext i
        exact congrFun (congrArg WithLp.ofLp heqLp) i
      exact hx₁notK₁ (hx₁_eq ▸ hxStarK₁)
  · have ht₁_zero : t₁ = 0 := by
      have hchain : (ℬ.parts.card : ℝ) * t₁ = t₁ := by
        have h1 : ∑ T ∈ ℬ.parts, uExcess v u T x₂ ≤ (ℬ.parts.card : ℝ) * t₁ := by
          calc ∑ T ∈ ℬ.parts, uExcess v u T x₂
              ≤ ∑ _T ∈ ℬ.parts, t₁ := Finset.sum_le_sum fun T hT ↦ hℬ_each_le T hT
            _ = (ℬ.parts.card : ℝ) * t₁ := by simp [Finset.sum_const, nsmul_eq_mul]
        have h2 : (ℬ.parts.card : ℝ) * t₁ ≤ 1 * t₁ :=
          mul_le_mul_of_nonpos_right (by exact_mod_cast Nat.le_of_lt hℬ_card) ht₁_nonpos
        linarith
      have hcard_ne : ((ℬ.parts.card : ℝ) - 1) ≠ 0 := by
        have : (2 : ℝ) ≤ (ℬ.parts.card : ℝ) := by exact_mod_cast hℬ_card
        linarith
      have hmul0 : ((ℬ.parts.card : ℝ) - 1) * t₁ = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left hcard_ne
    have hℬ_each_zero : ∀ T ∈ ℬ.parts, uExcess v u T x₂ = 0 := by
      intro T hT
      have hle0 : uExcess v u T x₂ ≤ 0 := ht₁_zero ▸ hℬ_each_le T hT
      by_contra hne0
      have hlt0 : uExcess v u T x₂ < 0 := lt_of_le_of_ne hle0 hne0
      have hlt_sum : ∑ R ∈ ℬ.parts, uExcess v u R x₂ < 0 := by
        calc ∑ R ∈ ℬ.parts, uExcess v u R x₂
            < ∑ _R ∈ ℬ.parts, (0 : ℝ) :=
              Finset.sum_lt_sum (fun R hR ↦ ht₁_zero ▸ hℬ_each_le R hR) ⟨T, hT, hlt0⟩
          _ = 0 := Finset.sum_const_zero
      linarith [heq_case, hx₂_S₁, ht₁_zero]
    have hS₁_lt_x₁ : t₁ < uExcess v u S₁ x₁ := (Finset.mem_filter.mp hS₁_mem).2
    have hexc_S₁ : excess v S₁ x₂ < excess v S₁ x₁ := by
      rw [← hx₂_S₁, uExcess_apply, uExcess_apply] at hS₁_lt_x₁
      exact (hu.strictMono hS₁A).lt_iff_lt.mp hS₁_lt_x₁
    have hsum_S₁ : coalitionSum x₁ S₁ < coalitionSum x₂ S₁ := by
      simp only [excess_apply] at hexc_S₁
      linarith
    rw [← sum_coalitionSum_finpartition ℬ x₁, ← sum_coalitionSum_finpartition ℬ x₂] at hsum_S₁
    have hex_T' : ∃ T' ∈ ℬ.parts, coalitionSum x₁ T' < coalitionSum x₂ T' := by
      by_contra hnone
      push Not at hnone
      exact not_le_of_gt hsum_S₁ (Finset.sum_le_sum hnone)
    obtain ⟨T', hT', hT'lt⟩ := hex_T'
    have hT'A : T' ∈ nontrivialCoalitions 𝒜 := (mem_feasiblePartitions_iff.mp hℬ_feas).2 T' hT'
    have hexc_T' : excess v T' x₂ < excess v T' x₁ := by
      simp only [excess_apply]
      linarith
    have hu_T' := hu.strictMono hT'A hexc_T'
    rw [← uExcess_apply v u T' x₂, ← uExcess_apply v u T' x₁, hℬ_each_zero T' hT'] at hu_T'
    have hT'le : uExcess v u T' x₁ ≤ 0 := ht₁_zero ▸ (mem_sublevelSet_iff.mp hx₁K₂).2 T'
      (hℬ_ess T' hT')
    linarith

/-- Below `t₁`, both sublevel sets `X(𝒜*, t)` and `X(ℰ_X^u, t)` are empty
(`\label{lemma:t<t_1:X1=X1'}`). -/
theorem sublevelSet_eq_empty_of_lt_t1_on [Nonempty N] {𝒜 : Finset (Finset N)}
    {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ} {X : Set (N → ℝ)} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (hubal : IsUBalanced 𝒜 v u)
    (hXsub : lexiSet 𝒜 v u 1 ⊆ X) {t : ℝ} (ht : t < lexiOptVal 𝒜 v u 1) :
    sublevelSet v u (nontrivialCoalitions 𝒜) t = ∅ ∧
      sublevelSet v u (uEssentialCoalitionsOn 𝒜 v u X) t = ∅ := by
  have h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty := isBalancedSystem_nonempty hbal
  have hrem0 : (lexiRem 𝒜 v u 0).Nonempty := by simpa [lexiRem_zero] using h𝒜ne
  obtain ⟨_, _, hx₁_min⟩ :=
    isOptimalMinMaxUExcess_iff.mp (exists_isOptimal_lexiStep hu hbal 0 hrem0).choose_spec
  have hAempty : sublevelSet v u (nontrivialCoalitions 𝒜) t = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hle := hx₁_min x ((lexiSet_zero 𝒜 v u).symm ▸ (mem_sublevelSet_iff.mp hx).1) t
      fun S hS ↦ by
      rw [nontrivialCoalitions_eq_self (lexiRem_subset 𝒜 v u 0), lexiRem_zero] at hS
      exact (mem_sublevelSet_iff.mp hx).2 S hS
    linarith
  have hsub : sublevelSet v u (uEssentialCoalitionsOn 𝒜 v u X) t ⊆
      sublevelSet v u (nontrivialCoalitions 𝒜) t := by
    intro x hx
    have hx_t1 : x ∈ sublevelSet v u (nontrivialCoalitions 𝒜) (lexiOptVal 𝒜 v u 1) := by
      rw [sublevelSet_t1_eq_on hu hbal hubal hXsub]
      exact sublevelSet_mono_val v u _ ht.le hx
    have hx_X : x ∈ X := hXsub (by rwa [lexiSet_one_eq_sublevelSet hu hbal])
    have ht_nonpos : t ≤ 0 := ht.le.trans (lexiOptVal_one_nonpos_of_isUBalanced hu hbal hubal)
    refine mem_sublevelSet_iff.mpr ⟨(mem_sublevelSet_iff.mp hx).1, fun S hS ↦ ?_⟩
    by_cases hSE : S ∈ uEssentialCoalitionsOn 𝒜 v u X
    · exact (mem_sublevelSet_iff.mp hx).2 S hSE
    · obtain ⟨ℬ, hℬ_feas, hℬ_ess, hℬ_sum⟩ := lemma_rest1_on hS hSE hx_X
      have hSne : S ≠ ∅ := (mem_nontrivialCoalitions_iff.mp hS).2.1
      have hℬ_card : 2 ≤ ℬ.parts.card := card_parts_ge_two_of_mem_feasiblePartitions hSne hℬ_feas
      have hℬ_le : ∑ T ∈ ℬ.parts, uExcess v u T x ≤ t := by
        calc ∑ T ∈ ℬ.parts, uExcess v u T x
            ≤ ∑ _T ∈ ℬ.parts, t :=
              Finset.sum_le_sum fun T hT ↦ (mem_sublevelSet_iff.mp hx).2 T (hℬ_ess T hT)
          _ = (ℬ.parts.card : ℝ) * t := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * t := mul_le_mul_of_nonpos_right (by exact_mod_cast Nat.le_of_lt hℬ_card) ht_nonpos
          _ = t := one_mul t
      exact hℬ_sum.trans hℬ_le
  exact ⟨hAempty, Set.subset_empty_iff.mp (hsub.trans_eq hAempty)⟩

/-- Balancedness is inherited by `uEssentialCoalitionsOn 𝒜 v u X` when `𝒜*` is balanced and
`lexiSet 𝒜 v u 1 ⊆ X`. -/
theorem isBalancedSystem_uEssentialCoalitionsOn [Nonempty N] {𝒜 : Finset (Finset N)}
    {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ} {X : Set (N → ℝ)} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (hXsub : lexiSet 𝒜 v u 1 ⊆ X) :
    IsBalancedSystem (uEssentialCoalitionsOn 𝒜 v u X) := by
  classical
  let ℰ := uEssentialCoalitionsOn 𝒜 v u X
  obtain ⟨xc, hxc_lex⟩ := lexiSet_nonempty hu hbal 1
  have hxc : xc ∈ X := hXsub hxc_lex
  obtain ⟨lam, hlam⟩ := isBalancedSystem_iff.mp hbal
  obtain ⟨hlam_pos, hlam_sum⟩ := isBalancingWeights_iff.mp hlam
  have hpart_ex : ∀ S : Finset N, ∃ P : Finpartition S,
      S ∈ nontrivialCoalitions 𝒜 → (∀ T ∈ P.parts, T ∈ ℰ) ∧ (S ∈ ℰ → S ∈ P.parts) := by
    intro S
    by_cases hSA : S ∈ nontrivialCoalitions 𝒜
    · by_cases hSE : S ∈ ℰ
      · have hSne : S ≠ ∅ := (mem_nontrivialCoalitions_iff.mp hSA).2.1
        refine ⟨Finpartition.indiscrete hSne, fun _ ↦ ⟨fun T hT ↦ ?_, fun _ ↦ ?_⟩⟩
        · rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hT
          rwa [hT]
        · rw [Finpartition.indiscrete_parts]
          exact Finset.mem_singleton_self S
      · obtain ⟨P, _, hPess, _⟩ := lemma_rest1_on hSA hSE hxc
        exact ⟨P, fun _ ↦ ⟨hPess, fun h ↦ False.elim (hSE h)⟩⟩
    · refine ⟨⊥, fun h ↦ False.elim (hSA h)⟩
  choose P hP using hpart_ex
  let μ : Finset N → ℝ := fun T ↦
    ∑ S ∈ nontrivialCoalitions 𝒜, if T ∈ (P S).parts then lam S else 0
  rw [isBalancedSystem_iff]
  refine ⟨μ, isBalancingWeights_iff.mpr ⟨fun T hTE ↦ ?_, ?_⟩⟩
  · have hTA : T ∈ nontrivialCoalitions 𝒜 := uEssentialCoalitionsOn_subset 𝒜 v u X hTE
    have hT_mem : T ∈ (P T).parts := ((hP T hTA).2 hTE)
    have hnonneg : ∀ S ∈ nontrivialCoalitions 𝒜,
        0 ≤ (if T ∈ (P S).parts then lam S else 0) := by
      intro S hS
      split_ifs
      · exact (hlam_pos S hS).le
      · exact le_rfl
    have hsingle := Finset.single_le_sum hnonneg hTA
    have hite : (if T ∈ (P T).parts then lam T else 0) = lam T := by simp [hT_mem]
    rw [hite] at hsingle
    exact lt_of_lt_of_le (hlam_pos T hTA) hsingle
  · calc ∑ T ∈ ℰ, μ T • charVec T
        = ∑ T ∈ ℰ, ∑ S ∈ nontrivialCoalitions 𝒜,
            (if T ∈ (P S).parts then lam S • charVec T else 0) := by
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            simp only [μ, Finset.sum_smul]
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            split_ifs with h <;> simp
      _ = ∑ S ∈ nontrivialCoalitions 𝒜, ∑ T ∈ ℰ,
            (if T ∈ (P S).parts then lam S • charVec T else 0) := Finset.sum_comm
      _ = ∑ S ∈ nontrivialCoalitions 𝒜, lam S • charVec S := by
            refine Finset.sum_congr rfl fun S hSA ↦ ?_
            have hsub : (P S).parts ⊆ ℰ := (hP S hSA).1
            have hfilter : ℰ.filter (· ∈ (P S).parts) = (P S).parts := by
              ext T
              simp only [Finset.mem_filter, and_iff_right_iff_imp]
              exact fun hT ↦ hsub hT
            calc ∑ T ∈ ℰ, (if T ∈ (P S).parts then lam S • charVec T else 0)
                = ∑ T ∈ ℰ.filter (· ∈ (P S).parts), lam S • charVec T := by
                    rw [Finset.sum_filter]
              _ = ∑ T ∈ (P S).parts, lam S • charVec T := by rw [hfilter]
              _ = lam S • ∑ T ∈ (P S).parts, charVec T := (Finset.smul_sum).symm
              _ = lam S • charVec S := by rw [sum_charVec_finpartition (P S)]
      _ = charVec Finset.univ := hlam_sum

theorem isBalancedSystem_uEssentialCoalitions [Nonempty N] {𝒜 : Finset (Finset N)}
    {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (hubal : IsUBalanced 𝒜 v u) :
    IsBalancedSystem (uEssentialCoalitions 𝒜 v u) := by
  rw [← uEssentialCoalitionsOn_uCore]
  exact isBalancedSystem_uEssentialCoalitionsOn hu hbal
    (lexiSet_one_subset_uCore_of_isUBalanced hu hbal hubal)

theorem isFeasibleCoalitions_insert_empty_univ (ℰ : Finset (Finset N)) :
    IsFeasibleCoalitions (insert ∅ (insert Finset.univ ℰ)) :=
  isFeasibleCoalitions_iff.mpr
    ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩

theorem nontrivialCoalitions_insert_empty_univ {𝒜 ℰ : Finset (Finset N)}
    (hℰ : ℰ ⊆ nontrivialCoalitions 𝒜) :
    nontrivialCoalitions (insert ∅ (insert Finset.univ ℰ)) = ℰ := by
  ext S
  simp only [mem_nontrivialCoalitions_iff, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | rfl | hS, hne0, hne1⟩
    · exact False.elim (hne0 rfl)
    · exact False.elim (hne1 rfl)
    · exact hS
  · intro hS
    have hSA := mem_nontrivialCoalitions_iff.mp (hℰ hS)
    exact ⟨Or.inr (Or.inr hS), hSA.2.1, hSA.2.2⟩

theorem IsUtilityFn.of_nontrivial_subset {𝒜 𝒜' : Finset (Finset N)} {u : Finset N → ℝ → ℝ}
    (hu : IsUtilityFn 𝒜 u) (hsub : nontrivialCoalitions 𝒜' ⊆ nontrivialCoalitions 𝒜) :
    IsUtilityFn 𝒜' u :=
  isUtilityFn_iff.mpr
    ⟨fun S hS ↦ (isUtilityFn_iff.mp hu).1 S (hsub hS),
      fun S hS T hT ↦ (isUtilityFn_iff.mp hu).2 S (hsub hS) T (hsub hT)⟩

/-- First-step equivalence (`\label{prop:X1=Y1}`): under `[Nonempty N]`, balanced `𝒜*`,
`u`-balanced `v`, and `lexiSet 𝒜 v u 1 ⊆ X`, any coalition collection `𝒜'` with
`nontrivialCoalitions 𝒜' = uEssentialCoalitionsOn 𝒜 v u X` yields `t₁' = t₁` and `X₁' = X₁`. -/
theorem first_step_uEssential_eq_on [Nonempty N] {𝒜 𝒜' : Finset (Finset N)}
    {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ} {X : Set (N → ℝ)} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (hubal : IsUBalanced 𝒜 v u)
    (hXsub : lexiSet 𝒜 v u 1 ⊆ X)
    (h𝒜' : nontrivialCoalitions 𝒜' = uEssentialCoalitionsOn 𝒜 v u X) :
    lexiOptVal 𝒜' v u 1 = lexiOptVal 𝒜 v u 1 ∧ lexiSet 𝒜' v u 1 = lexiSet 𝒜 v u 1 := by
  have hu' : IsUtilityFn 𝒜' u :=
    hu.of_nontrivial_subset (h𝒜' ▸ uEssentialCoalitionsOn_subset 𝒜 v u X)
  have hbal' : IsBalancedSystem (nontrivialCoalitions 𝒜') :=
    h𝒜' ▸ isBalancedSystem_uEssentialCoalitionsOn hu hbal hXsub
  have h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty := isBalancedSystem_nonempty hbal
  have h𝒜'ne : (nontrivialCoalitions 𝒜').Nonempty := isBalancedSystem_nonempty hbal'
  have hrem0 : (lexiRem 𝒜 v u 0).Nonempty := by simpa [lexiRem_zero] using h𝒜ne
  have hrem0' : (lexiRem 𝒜' v u 0).Nonempty := by simpa [lexiRem_zero] using h𝒜'ne
  obtain ⟨x₁, hx₁⟩ := lexiSet_nonempty hu hbal 1
  obtain ⟨x₁', hx₁'⟩ := lexiSet_nonempty hu' hbal' 1
  have hX₁_eq : lexiSet 𝒜 v u 1 = sublevelSet v u (nontrivialCoalitions 𝒜) (lexiOptVal 𝒜 v u 1) :=
    lexiSet_one_eq_sublevelSet hu hbal
  have hX₁'_eq : lexiSet 𝒜' v u 1 =
      sublevelSet v u (nontrivialCoalitions 𝒜') (lexiOptVal 𝒜' v u 1) :=
    lexiSet_one_eq_sublevelSet hu' hbal'
  obtain ⟨_, _, hmin'⟩ :=
    isOptimalMinMaxUExcess_iff.mp (exists_isOptimal_lexiStep hu' hbal' 0 hrem0').choose_spec
  have ht'_le : lexiOptVal 𝒜' v u 1 ≤ lexiOptVal 𝒜 v u 1 := by
    refine hmin' x₁ ((lexiSet_zero 𝒜' v u).symm ▸ lexiSet_subset_preimputations 𝒜 v u 1 hx₁)
      (lexiOptVal 𝒜 v u 1) fun S hS ↦ ?_
    rw [nontrivialCoalitions_eq_self (lexiRem_subset 𝒜' v u 0), lexiRem_zero, h𝒜'] at hS
    have hSA : S ∈ nontrivialCoalitions 𝒜 := uEssentialCoalitionsOn_subset 𝒜 v u X hS
    exact (mem_sublevelSet_iff.mp (hX₁_eq ▸ hx₁)).2 S hSA
  have ht_le : lexiOptVal 𝒜 v u 1 ≤ lexiOptVal 𝒜' v u 1 := by
    by_contra hlt
    rw [not_le] at hlt
    have hempty := (sublevelSet_eq_empty_of_lt_t1_on hu hbal hubal hXsub hlt).2
    rw [hX₁'_eq, h𝒜', hempty] at hx₁'
    exact Set.notMem_empty x₁' hx₁'
  have ht_eq : lexiOptVal 𝒜' v u 1 = lexiOptVal 𝒜 v u 1 := le_antisymm ht'_le ht_le
  refine ⟨ht_eq, ?_⟩
  rw [hX₁'_eq, hX₁_eq, h𝒜', ht_eq, sublevelSet_t1_eq_on hu hbal hubal hXsub]

/-- Second partition restriction lemma (`\label{lemma:rest2}`): if `1 ≤ k`,
`S ∈ 𝒜* \ lexiCumFixed 𝒜 v u (k - 1)`, and `P ∈ feasiblePartitions 𝒜 S`, then at least one
part `T ∈ P.parts` has not yet been fixed at step `k - 1`. -/
theorem lemma_rest2 [Nonempty N] {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) {k : ℕ} (hk : 1 ≤ k) {S : Finset N}
    (hS : S ∈ nontrivialCoalitions 𝒜 \ lexiCumFixed 𝒜 v u (k - 1))
    {P : Finpartition S} (hP : P ∈ feasiblePartitions 𝒜 S) :
    ∃ T ∈ P.parts, T ∉ lexiCumFixed 𝒜 v u (k - 1) := by
  obtain ⟨hSA, hSnot⟩ := Finset.mem_sdiff.mp hS
  rcases Nat.eq_or_lt_of_le hk with rfl | hk_gt
  · have hSne : S ≠ ∅ := (mem_nontrivialCoalitions_iff.mp hSA).2.1
    have hPne : P.parts.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      apply hSne
      rw [← P.sup_parts, he, Finset.sup_empty]
      rfl
    obtain ⟨T, hT⟩ := hPne
    exact ⟨T, hT, by simp [lexiCumFixed_zero]⟩
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
    subst hm
    rw [show m + 2 - 1 = m + 1 from rfl] at hSnot ⊢
    by_contra hall
    push Not at hall
    have hconst_part : ∀ T : P.parts, ∃ c : ℝ,
        ∀ x ∈ lexiSet 𝒜 v u (m + 1), uExcess v u T.1 x = c := fun T ↦
      exists_const_on_lexiSet_of_mem_cumFixed (hall T.1 T.2)
    choose c hc using hconst_part
    let c₀ : ℝ :=
      u S (v S - ∑ T ∈ P.parts.attach, (v T.1 - uInv u T.1 (c T)))
    have hS_const : ∀ x ∈ lexiSet 𝒜 v u (m + 1), uExcess v u S x = c₀ := by
      intro x hx
      have hsum_eq : coalitionSum x S =
          ∑ T ∈ P.parts.attach, (v T.1 - uInv u T.1 (c T)) := by
        calc coalitionSum x S
            = ∑ T ∈ P.parts, coalitionSum x T := (sum_coalitionSum_finpartition P x).symm
          _ = ∑ T ∈ P.parts.attach, coalitionSum x T.1 :=
              (Finset.sum_attach P.parts (fun T ↦ coalitionSum x T)).symm
          _ = ∑ T ∈ P.parts.attach, (v T.1 - uInv u T.1 (c T)) := by
              refine Finset.sum_congr rfl fun T _ ↦ ?_
              have hTA : T.1 ∈ nontrivialCoalitions 𝒜 :=
                (mem_feasiblePartitions_iff.mp hP).2 T.1 T.2
              have hu_eq : u T.1 (excess v T.1 x) = c T := by
                rw [← uExcess_apply v u T.1 x]
                exact hc T x hx
              have hexc_eq : excess v T.1 x = uInv u T.1 (c T) := by
                rw [← uInv_u hu hTA (excess v T.1 x), hu_eq]
              simp only [excess_apply] at hexc_eq
              linarith
      rw [uExcess_apply, excess_apply, hsum_eq]
    have hS_fixedAt : S ∈ fixedCoalitionsAt 𝒜 v u (lexiSet 𝒜 v u (m + 1)) :=
      mem_fixedCoalitionsAt_iff.mpr ⟨hSA, c₀, hS_const⟩
    have hS_not_m : S ∉ lexiCumFixed 𝒜 v u m := fun hmem ↦
      hSnot (lexiCumFixed_mono 𝒜 v u (Nat.le_succ m) hmem)
    have hrem : (lexiRem 𝒜 v u m).Nonempty :=
      ⟨S, mem_lexiRem_iff.mpr ⟨hSA, hS_not_m⟩⟩
    have hmin := hasMinMaxUExcess_lexiStep hu hbal m hrem
    obtain ⟨_, _, hfix_eq⟩ := lexiSet_succ_eq_of_hasMinMax hrem hmin
    have hS_cum : S ∈ lexiCumFixed 𝒜 v u (m + 1) :=
      lexiFixed_subset_cum 𝒜 v u (m + 1) (hfix_eq ▸ hS_fixedAt)
    exact hSnot hS_cum

end SublevelAndRestriction

end Papers.arxiv_2407_15372
