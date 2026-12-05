module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne-Marie George, Nic Wilson, Barry
   O'Sullivan, "Towards Fast Algorithms for the Preference Consistency Problem Based on
   Hierarchical Models", arXiv:2410.23934, https://arxiv.org/abs/2410.23934. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2410_23934.Pruning
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Computable Recursive Algorithms (`PC-check`) for `C(t)`-PCP

This module implements and verifies the greedy `C(1)` singleton-sequence algorithm and the
two recursive algorithms from Section 4 of `arXiv:2410.23934` (`main.tex:299-306, 464-473,
520-553`):

* `greedySingletons`: computes a maximal `Γ^(≤)`-satisfying singleton sequence on `avail`
  (`main.tex:300-303, 465`), verified to be maximal (`greedySingletons_isMaximal`) and to
  decide `C(1)`-PCP (`greedySingletons_satisfies_iff_consistent_one`);
* `pcCheckAux` and `pcCheck`: the recursive algorithm `PC-check(C, Γ, ⊕, t, S, s)` from
  Figure 1 (`main.tex:530-553`), with `pcCheckBasic` (`s = 0`) realizing `PC-check(C, Γ, ⊕, t)`
  without conflicting sets;
* **Soundness** (`pcCheck_sound`), **Completeness** (`pcCheck_complete`), and **Decision
  Equivalence** (`pcCheck_isSome_iff_consistent`): for every `t ≥ 1` and every conflicting-set
  bound `s : ℕ`, `(pcCheck S Γ t s).isSome ↔ S.Consistent t Γ`;
* **Conflicting-set cardinality bound** (`card_confSets_le_sum_choose`, `main.tex:528`):
  any family of subsets of `avail` of cardinality in `[2, s]` has size at most
  `∑ k ∈ Finset.Icc 2 (min s avail.card), avail.card.choose k`.

## Main definitions

* `Papers.«arxiv-2410.23934».greedySingletons`: greedy maximal `Γ^(≤)`-satisfying singleton
  sequence builder.
* `Papers.«arxiv-2410.23934».pcCheck`: recursive `PC-check(C, Γ, ⊕, t, S = ∅, s)` algorithm.
* `Papers.«arxiv-2410.23934».pcCheckBasic`: recursive `PC-check(C, Γ, ⊕, t)` algorithm
  without conflicting sets (`s = 0`).

## Main results

* `Papers.«arxiv-2410.23934».greedySingletons_isMaximal`: `greedySingletons` outputs a
  maximal `Γ^(≤)`-satisfying singleton sequence.
* `Papers.«arxiv-2410.23934».pcCheck_sound`: any model returned by `pcCheck` belongs to
  `C(t)` and satisfies `Γ`.
* `Papers.«arxiv-2410.23934».pcCheck_complete`: whenever `1 ≤ t` and `Γ` is
  `C(t)`-consistent, `pcCheck` returns a `Γ`-satisfying model.
* `Papers.«arxiv-2410.23934».pcCheck_isSome_iff_consistent`: exact decision correctness of
  both `pcCheck` and `pcCheckBasic`.
-/

public section

namespace Papers.arxiv_2410_23934

universe u v w

/-! ### Greedy maximal singleton-sequence algorithm (`main.tex:300-303, 465`) -/

section Greedy

variable {A : Type u} {I : Type v} {D : Type w} [LinearOrder D] [LinearOrder I]

/-- Check whether appending singleton `{c}` to `acc` preserves `Γ^(≤)`. -/
def canExtendSingleton (S : HCLPStructure A I D) (Γ : Finset (PrefStmt A))
    (acc : HCLPModel I) (c : I) : Bool :=
  decide (∀ φ ∈ Γ, acc.equiv S φ.lhs φ.rhs → S.eval c φ.lhs ≤ S.eval c φ.rhs)

/-- Characterization of `canExtendSingleton` in terms of `append`. -/
theorem canExtendSingleton_eq_true_iff (S : HCLPStructure A I D) (Γ : Finset (PrefStmt A))
    {acc : HCLPModel I} (hacc : acc.SatisfiesSet S (destrict (Γ : Set (PrefStmt A))))
    {c : I} (hc : c ∉ acc.support) :
    canExtendSingleton S Γ acc c = true ↔
      (acc.append (HCLPModel.singletonLevel {c})
        (disjoint_singleton_of_notMem_support hc)).SatisfiesSet S
          (destrict (Γ : Set (PrefStmt A))) := by
  rw [canExtendSingleton, decide_eq_true_eq, HCLPModel.satisfiesSet_destrict_iff]
  constructor
  · intro h φ hφ
    rw [HCLPModel.preceq_append_iff, HCLPModel.preceq_singletonLevel_iff,
      S.levelLe_singleton_iff]
    have hpre := (acc.satisfiesSet_destrict_iff S (Γ : Set (PrefStmt A))).mp hacc φ hφ
    rcases (acc.preceq_iff_prec_or_equiv S φ.lhs φ.rhs).mp hpre with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, h φ hφ heq⟩
  · intro h φ hφ heq
    have hpre := h φ hφ
    rw [HCLPModel.preceq_append_iff, HCLPModel.preceq_singletonLevel_iff,
      S.levelLe_singleton_iff] at hpre
    rcases hpre with hlt | ⟨_, hle⟩
    · exfalso
      exact (acc.prec_iff_not_preceq S φ.lhs φ.rhs).mp hlt
        ((acc.equiv_iff_preceq_and_preceq S φ.lhs φ.rhs).mp heq).2
    · exact hle

/-- Recursive loop for `greedySingletons`: repeatedly appends the first available evaluation
`c ∈ rem` that does not oppose any currently indifferent statement in `Γ`. -/
def greedySingletonsAux (S : HCLPStructure A I D) (Γ : Finset (PrefStmt A))
    (rem : Finset I) (acc : HCLPModel I) (hdisj : Disjoint acc.support rem) : HCLPModel I :=
  match hfind : (rem.sort (· ≤ ·)).find? (canExtendSingleton S Γ acc) with
  | none => acc
  | some c =>
    have hc_mem : c ∈ rem := by
      have hmem_sort := List.mem_of_find?_eq_some hfind
      exact (Finset.mem_sort (r := (· ≤ ·))).mp hmem_sort
    have hc_not_acc : c ∉ acc.support := Finset.disjoint_right.mp hdisj hc_mem
    let acc' := acc.append (HCLPModel.singletonLevel {c})
      (disjoint_singleton_of_notMem_support hc_not_acc)
    have hdisj' : Disjoint acc'.support (rem.erase c) := by
      rw [HCLPModel.append_support, HCLPModel.singletonLevel_support, Finset.disjoint_union_left]
      exact ⟨hdisj.mono_right (Finset.erase_subset c rem), Finset.disjoint_singleton_left.mpr
        (Finset.notMem_erase c rem)⟩
    have _hcard : (rem.erase c).card < rem.card := Finset.card_erase_lt_of_mem hc_mem
    greedySingletonsAux S Γ (rem.erase c) acc' hdisj'
termination_by rem.card

/-- Compute a maximal `Γ^(≤)`-satisfying singleton sequence on `avail` (`main.tex:300-303, 465`). -/
def greedySingletons (S : HCLPStructure A I D) (avail : Finset I)
    (Γ : Finset (PrefStmt A)) : HCLPModel I :=
  greedySingletonsAux S Γ avail HCLPModel.empty (by simp)

/-- Loop invariant for `greedySingletonsAux`: produces an inclusion-maximal `Γ^(≤)`-satisfying
singleton sequence on `acc.support ∪ rem`. -/
theorem greedySingletonsAux_spec (S : HCLPStructure A I D) (Γ : Finset (PrefStmt A))
    (rem : Finset I) (acc : HCLPModel I) (hdisj : Disjoint acc.support rem)
    (hsing : IsSingletonModel acc)
    (hsat : acc.SatisfiesSet S (destrict (Γ : Set (PrefStmt A)))) :
    IsInclusionMaximalSingletonSeq S (acc.support ∪ rem) (Γ : Set (PrefStmt A))
      (greedySingletonsAux S Γ rem acc hdisj) := by
  unfold greedySingletonsAux
  split
  · rename_i hfind
    have hacc1 : acc.InClassOn (acc.support ∪ rem) 1 := by
      rw [HCLPModel.inClassOn_iff_support]
      exact ⟨Finset.subset_union_left,
        fun C hC ↦ le_of_eq ((isSingletonModel_iff acc).mp hsing C hC)⟩
    rw [isInclusionMaximalSingletonSeq_iff]
    refine ⟨hsing, hacc1, hsat, fun c hc hdisj_c hsatExt ↦ ?_⟩
    have hc_rem : c ∈ rem := by
      have hmem := Finset.mem_sdiff.mp hc
      exact (Finset.mem_union.mp hmem.1).resolve_left hmem.2
    have hcan : canExtendSingleton S Γ acc c = true :=
      (canExtendSingleton_eq_true_iff S Γ hsat (Finset.mem_sdiff.mp hc).2).mpr hsatExt
    have hmem_sort : c ∈ rem.sort (· ≤ ·) := (Finset.mem_sort (r := (· ≤ ·))).mpr hc_rem
    have hfalse := List.find?_eq_none.mp hfind c hmem_sort
    rw [hcan] at hfalse
    exact hfalse rfl
  · rename_i c hfind
    have hc_mem : c ∈ rem :=
      (Finset.mem_sort (r := (· ≤ ·))).mp (List.mem_of_find?_eq_some hfind)
    have hc_not_acc : c ∉ acc.support := Finset.disjoint_right.mp hdisj hc_mem
    have hcan : canExtendSingleton S Γ acc c = true := List.find?_some hfind
    let acc' := acc.append (HCLPModel.singletonLevel {c})
      (disjoint_singleton_of_notMem_support hc_not_acc)
    have hsing' : IsSingletonModel acc' := by
      rw [isSingletonModel_iff]
      intro C hC
      rw [HCLPModel.append_levels, HCLPModel.singletonLevel_levels] at hC
      rcases List.mem_append.mp hC with hC | hC
      · exact (isSingletonModel_iff acc).mp hsing C hC
      · rw [List.mem_singleton.mp hC]
        exact Finset.card_singleton c
    have hsat' : acc'.SatisfiesSet S (destrict (Γ : Set (PrefStmt A))) :=
      (canExtendSingleton_eq_true_iff S Γ hsat hc_not_acc).mp hcan
    have hdisj' : Disjoint acc'.support (rem.erase c) := by
      rw [HCLPModel.append_support, HCLPModel.singletonLevel_support, Finset.disjoint_union_left]
      exact ⟨hdisj.mono_right (Finset.erase_subset c rem),
        Finset.disjoint_singleton_left.mpr (Finset.notMem_erase c rem)⟩
    have hunion : acc'.support ∪ rem.erase c = acc.support ∪ rem := by
      rw [HCLPModel.append_support, HCLPModel.singletonLevel_support]
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
      by_cases hxc : x = c
      · subst hxc
        simp [hc_mem]
      · simp [hxc]
    have _hcard : (rem.erase c).card < rem.card := Finset.card_erase_lt_of_mem hc_mem
    have hrec := greedySingletonsAux_spec S Γ (rem.erase c) acc' hdisj' hsing' hsat'
    rwa [hunion] at hrec
termination_by rem.card

/-- `greedySingletons` returns a maximal `Γ^(≤)`-satisfying singleton sequence on `avail`
(`main.tex:300-303, 465`). -/
theorem greedySingletons_isMaximal (S : HCLPStructure A I D) (avail : Finset I)
    (Γ : Finset (PrefStmt A)) :
    IsMaximalSingletonSeq S avail (Γ : Set (PrefStmt A)) (greedySingletons S avail Γ) := by
  rw [isMaximalSingletonSeq_iff_inclusion]
  have hsing : IsSingletonModel (HCLPModel.empty : HCLPModel I) := by
    rw [isSingletonModel_iff]
    intro C hC
    rw [HCLPModel.empty_levels] at hC
    exact absurd hC (List.not_mem_nil)
  have hsat : (HCLPModel.empty : HCLPModel I).SatisfiesSet S
      (destrict (Γ : Set (PrefStmt A))) := by
    rw [HCLPModel.satisfiesSet_destrict_iff]
    intro φ _
    exact HCLPModel.empty_preceq S φ.lhs φ.rhs
  have h := greedySingletonsAux_spec S Γ avail HCLPModel.empty (by simp) hsing hsat
  simpa [greedySingletons] using h

/-- The greedy singleton algorithm decides `C(1)`-consistency (`main.tex:299-303`). -/
theorem greedySingletons_satisfies_iff_consistent_one (S : HCLPStructure A I D)
    (avail : Finset I) (Γ : Finset (PrefStmt A)) :
    (greedySingletons S avail Γ).SatisfiesSet S (Γ : Set (PrefStmt A)) ↔
      S.ConsistentOn avail 1 (Γ : Set (PrefStmt A)) :=
  (consistentOn_one_iff_of_maximalSingletonSeq (greedySingletons_isMaximal S avail Γ)).symm

end Greedy

/-! ### Recursive Algorithms `PC-check` (Figure 1, `main.tex:530-553`) -/

section PCCheck

variable {A : Type u} {I : Type v} {D : Type w} [LinearOrder D] [LinearOrder I]

/-- Enumerate all candidate next level sets `C ⊆ rem` with `2 ≤ |C| ≤ t` that do not oppose
any statement `φ ∈ Γ` that is currently indifferent under `H₀` (`main.tex:536`). -/
def candidateLevels (S : HCLPStructure A I D) (rem : Finset I) (Γ : Finset (PrefStmt A))
    (H₀ : HCLPModel I) (t : ℕ) : List (Finset I) :=
  (((rem.sort (· ≤ ·)).sublists).map List.toFinset).filter fun C ↦
    decide (2 ≤ C.card ∧ C.card ≤ t ∧
      ∀ φ ∈ Γ, H₀.equiv S φ.lhs φ.rhs → S.levelLe C φ.lhs φ.rhs)

/-- Every element of `candidateLevels` is a valid `2 ≤ |C| ≤ t` subset of `rem` not opposing
indifferent statements in `Γ`. -/
theorem mem_candidateLevels_iff (S : HCLPStructure A I D) (rem : Finset I)
    (Γ : Finset (PrefStmt A)) (H₀ : HCLPModel I) (t : ℕ) (C : Finset I) :
    C ∈ candidateLevels S rem Γ H₀ t ↔
      C ⊆ rem ∧ 2 ≤ C.card ∧ C.card ≤ t ∧
        ∀ φ ∈ Γ, H₀.equiv S φ.lhs φ.rhs → S.levelLe C φ.lhs φ.rhs := by
  unfold candidateLevels
  simp only [List.mem_filter, List.mem_map, List.mem_sublists, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨l, hlsub, rfl⟩, h2, hle, hopp⟩
    refine ⟨?_, h2, hle, hopp⟩
    intro x hx
    exact (Finset.mem_sort (r := (· ≤ ·))).mp (hlsub.subset (List.mem_toFinset.mp hx))
  · rintro ⟨hsub, h2, hle, hopp⟩
    refine ⟨⟨(rem.sort (· ≤ ·)).filter (fun x ↦ decide (x ∈ C)), List.filter_sublist, ?_⟩,
      h2, hle, hopp⟩
    ext x
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_sort, decide_eq_true_eq,
      and_iff_right_iff_imp]
    exact fun hxC ↦ hsub hxC

/-- Helper: check if `C` contains any conflicting set in `confSets`. -/
def containsConflict (confSets : Finset (Finset I)) (C : Finset I) : Bool :=
  decide (∃ K ∈ confSets, K ⊆ C)

/-- Helper: loop over candidate next level sets `cands`, calling a provided recursive solver
`recSolve` on smaller evaluation pools and updating the local conflicting-set family `curConf`
when a candidate fails (`main.tex:536-550`). -/
def tryCandidates (S : HCLPStructure A I D) (avail : Finset I) (Γ : Finset (PrefStmt A))
    (H₀ : HCLPModel I) (s : ℕ)
    (recSolve : ∀ (avail' : Finset I), avail'.card < avail.card →
      Finset (PrefStmt A) → Finset (Finset I) → Option (HCLPModel I)) :
    (cands : List (Finset I)) →
    (hcands : ∀ C ∈ cands, C ⊆ avail \ H₀.support ∧ 2 ≤ C.card) →
    Finset (Finset I) → Option (HCLPModel I)
  | [], _, _ => none
  | C :: rest, hcands, curConf =>
    have hC := hcands C (List.mem_cons_self ..)
    have hrest : ∀ D ∈ rest, D ⊆ avail \ H₀.support ∧ 2 ≤ D.card :=
      fun D hD ↦ hcands D (List.mem_cons_of_mem _ hD)
    if containsConflict curConf C then
      tryCandidates S avail Γ H₀ s recSolve rest hrest curConf
    else
      have hdisjC : ∀ C₁ ∈ H₀.levels, ∀ C₂ ∈ (HCLPModel.singletonLevel C).levels,
          Disjoint C₁ C₂ := by
        intro C₁ hC₁ C₂ hC₂
        rw [HCLPModel.singletonLevel_levels] at hC₂
        rw [List.mem_singleton.mp hC₂]
        exact Disjoint.mono (H₀.subset_support_of_mem hC₁) hC.1 disjoint_sdiff_self_right
      let H₁ := H₀.append (HCLPModel.singletonLevel C) hdisjC
      if ∀ φ ∈ Γ, H₁.Satisfies S φ then
        some H₁
      else
        let Γ' := Γ.filter (fun φ ↦ decide (H₁.equiv S φ.lhs φ.rhs))
        let avail' := avail \ H₁.support
        have hlt_card : avail'.card < avail.card := by
          have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨c, hcC⟩ := hCne
          have hc_avail : c ∈ avail := (Finset.mem_sdiff.mp (hC.1 hcC)).1
          have hc_H1 : c ∈ H₁.support := by
            rw [HCLPModel.append_support, HCLPModel.singletonLevel_support]
            exact Finset.mem_union_right _ hcC
          exact Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦
              (Finset.mem_sdiff.mp (heq.symm ▸ hc_avail)).2 hc_H1⟩)
        match recSolve avail' hlt_card Γ' curConf with
        | some R =>
          if hdisjR : ∀ C₁ ∈ H₁.levels, ∀ C₂ ∈ R.levels, Disjoint C₁ C₂ then
            some (H₁.append R hdisjR)
          else
            none
        | none =>
          let nextConf := if C.card ≤ s then insert C curConf else curConf
          tryCandidates S avail Γ H₀ s recSolve rest hrest nextConf

/-- The recursive algorithm `PC-check(C, Γ, ⊕, t, S, s)` from Figure 1 (`main.tex:530-553`),
operating on available evaluations `avail`, statements `Γ`, level-size bound `t`,
conflicting-set cardinality bound `s`, and current conflicting sets `confSets`. -/
def pcCheckAux (S : HCLPStructure A I D) (t s : ℕ) (avail : Finset I)
    (Γ : Finset (PrefStmt A)) (confSets : Finset (Finset I)) : Option (HCLPModel I) :=
  let H₀ := greedySingletons S avail Γ
  if ∀ φ ∈ Γ, H₀.Satisfies S φ then
    some H₀
  else
    let cands := candidateLevels S (avail \ H₀.support) Γ H₀ t
    have hcands : ∀ C ∈ cands, C ⊆ avail \ H₀.support ∧ 2 ≤ C.card := fun C hC ↦ by
      have h := (mem_candidateLevels_iff S (avail \ H₀.support) Γ H₀ t C).mp hC
      exact ⟨h.1, h.2.1⟩
    tryCandidates S avail Γ H₀ s
      (fun avail' _hlt Γ' cs ↦ pcCheckAux S t s avail' Γ' cs) cands hcands confSets
termination_by avail.card

/-- Top-level `PC-check(C, Γ, ⊕, t, S = ∅, s)` algorithm (`main.tex:533`). -/
def pcCheck (S : HCLPStructure A I D) (Γ : Finset (PrefStmt A)) (t s : ℕ) :
    Option (HCLPModel I) :=
  pcCheckAux S t s S.evals Γ ∅

/-- Top-level `PC-check(C, Γ, ⊕, t)` algorithm without conflicting-set maintenance
(`s = 0`, `main.tex:464-473, 533`). -/
def pcCheckBasic (S : HCLPStructure A I D) (Γ : Finset (PrefStmt A)) (t : ℕ) :
    Option (HCLPModel I) :=
  pcCheck S Γ t 0

/-! ### Soundness of `PC-check` -/

private theorem tryCandidates_sound (S : HCLPStructure A I D) (avail : Finset I)
    (Γ : Finset (PrefStmt A)) (H₀ : HCLPModel I) (t s : ℕ)
    (ht : 1 ≤ t) (hH₀ : H₀.InClassOn avail 1)
    (hH₀sat : H₀.SatisfiesSet S (destrict (Γ : Set (PrefStmt A))))
    (recSolve : ∀ (avail' : Finset I), avail'.card < avail.card →
      Finset (PrefStmt A) → Finset (Finset I) → Option (HCLPModel I))
    (hrec_sound : ∀ avail' hlt Γ' cs R, recSolve avail' hlt Γ' cs = some R →
      R.InClassOn avail' t ∧ R.SatisfiesSet S (Γ' : Set (PrefStmt A)))
    (cands : List (Finset I))
    (hcands : ∀ C ∈ cands, C ⊆ avail \ H₀.support ∧ 2 ≤ C.card)
    (hcands_valid : ∀ C ∈ cands, C.card ≤ t ∧
      ∀ φ ∈ Γ, H₀.equiv S φ.lhs φ.rhs → S.levelLe C φ.lhs φ.rhs)
    (curConf : Finset (Finset I)) {H : HCLPModel I}
    (hres : tryCandidates S avail Γ H₀ s recSolve cands hcands curConf = some H) :
    H.InClassOn avail t ∧ H.SatisfiesSet S (Γ : Set (PrefStmt A)) := by
  induction cands generalizing curConf with
  | nil => simp [tryCandidates] at hres
  | cons C rest ih =>
    unfold tryCandidates at hres
    dsimp only at hres
    have hC := hcands C (List.mem_cons_self ..)
    have hCv := hcands_valid C (List.mem_cons_self ..)
    by_cases hconf : containsConflict curConf C = true
    · simp only [hconf, ↓reduceIte] at hres
      exact ih _ (fun D hD ↦ hcands_valid D (List.mem_cons_of_mem _ hD)) curConf hres
    · simp only [hconf, Bool.false_eq_true, ↓reduceIte] at hres
      let hdisjC : ∀ C₁ ∈ H₀.levels, ∀ C₂ ∈ (HCLPModel.singletonLevel C).levels,
          Disjoint C₁ C₂ := by
        intro C₁ hC₁ C₂ hC₂
        rw [HCLPModel.singletonLevel_levels] at hC₂
        rw [List.mem_singleton.mp hC₂]
        exact Disjoint.mono (H₀.subset_support_of_mem hC₁) hC.1 disjoint_sdiff_self_right
      let H₁ := H₀.append (HCLPModel.singletonLevel C) hdisjC
      have hH₁_class : H₁.InClassOn avail t := by
        refine HCLPModel.append_inClassOn hdisjC (hH₀.mono_bound ht) ?_
        rw [HCLPModel.singletonLevel_inClassOn_iff]
        exact ⟨hC.1.trans Finset.sdiff_subset, hCv.1⟩
      by_cases hsat1 : ∀ φ ∈ Γ, H₁.Satisfies S φ
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hsat1)] at hres
        cases hres
        exact ⟨hH₁_class,
          (HCLPModel.satisfiesSet_iff _ S (Γ : Set (PrefStmt A))).mpr fun φ hφ ↦ hsat1 φ hφ⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hsat1)] at hres
        have hH₁_dest : H₁.SatisfiesSet S (destrict (Γ : Set (PrefStmt A))) := by
          rw [HCLPModel.satisfiesSet_destrict_iff]
          intro φ hφ
          rw [HCLPModel.preceq_append_iff, HCLPModel.preceq_singletonLevel_iff]
          have hpre0 := (H₀.satisfiesSet_destrict_iff S (Γ : Set (PrefStmt A))).mp hH₀sat φ hφ
          rcases (H₀.preceq_iff_prec_or_equiv S φ.lhs φ.rhs).mp hpre0 with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr ⟨heq, hCv.2 φ hφ heq⟩
        cases hmatch : recSolve (avail \ H₁.support) _
            (Γ.filter (fun φ ↦ decide (H₁.equiv S φ.lhs φ.rhs))) curConf with
        | none =>
          rw [hmatch] at hres
          dsimp only at hres
          exact ih _ (fun D hD ↦ hcands_valid D (List.mem_cons_of_mem _ hD)) _ hres
        | some R =>
          rw [hmatch] at hres
          dsimp only at hres
          by_cases hdisjR : ∀ C₁ ∈ H₁.levels, ∀ C₂ ∈ R.levels, Disjoint C₁ C₂
          · rw [dite_eq_left_of_eq_true (eq_true hdisjR)] at hres
            cases hres
            have ⟨hRclass, hRsat⟩ := hrec_sound _ _ _ _ R hmatch
            refine ⟨HCLPModel.append_inClassOn hdisjR hH₁_class
              (hRclass.mono_avail Finset.sdiff_subset), ?_⟩
            rw [HCLPModel.satisfiesSet_iff]
            intro φ hφ
            by_cases hH₁lt : H₁.prec S φ.lhs φ.rhs
            · exact (H₁.append R hdisjR).satisfies_of_prec S
                ((H₁.prec_append_iff R hdisjR S φ.lhs φ.rhs).mpr (Or.inl hH₁lt))
            · have hH₁le := (H₁.satisfiesSet_destrict_iff S
                (Γ : Set (PrefStmt A))).mp hH₁_dest φ hφ
              have hH₁eq := ((H₁.preceq_iff_prec_or_equiv S φ.lhs φ.rhs).mp hH₁le).resolve_left
                hH₁lt
              have hφ' : φ ∈ Γ.filter (fun φ ↦ decide (H₁.equiv S φ.lhs φ.rhs)) :=
                Finset.mem_filter.mpr ⟨hφ, decide_eq_true hH₁eq⟩
              have hRφ := (R.satisfiesSet_iff S _).mp hRsat φ hφ'
              rw [HCLPModel.satisfies_iff] at hRφ ⊢
              split_ifs at hRφ ⊢
              · exact (H₁.prec_append_iff R hdisjR S φ.lhs φ.rhs).mpr (Or.inr ⟨hH₁eq, hRφ⟩)
              · exact (H₁.preceq_append_iff R hdisjR S φ.lhs φ.rhs).mpr (Or.inr ⟨hH₁eq, hRφ⟩)
          · rw [dite_eq_right_of_eq_false (eq_false hdisjR)] at hres
            cases hres

/-- Soundness of `pcCheckAux`: any returned model lies in `C(t)` on `avail` and satisfies `Γ`. -/
theorem pcCheckAux_sound (S : HCLPStructure A I D) (t s : ℕ) (ht : 1 ≤ t)
    (avail : Finset I) (Γ : Finset (PrefStmt A)) (confSets : Finset (Finset I))
    {H : HCLPModel I} (hres : pcCheckAux S t s avail Γ confSets = some H) :
    H.InClassOn avail t ∧ H.SatisfiesSet S (Γ : Set (PrefStmt A)) := by
  unfold pcCheckAux at hres
  dsimp only at hres
  have ⟨_, hH₀class, hH₀sat, _⟩ :=
    (isMaximalSingletonSeq_iff S avail (Γ : Set (PrefStmt A)) _).mp
      (greedySingletons_isMaximal S avail Γ)
  split_ifs at hres with hsat0
  · cases hres
    exact ⟨hH₀class.mono_bound ht,
      (HCLPModel.satisfiesSet_iff _ S (Γ : Set (PrefStmt A))).mpr fun φ hφ ↦ hsat0 φ hφ⟩
  · refine tryCandidates_sound S avail Γ (greedySingletons S avail Γ) t s ht
      hH₀class hH₀sat _ ?_ _ _ ?_ confSets hres
    · intro avail' _hlt Γ' cs R hR
      exact pcCheckAux_sound S t s ht avail' Γ' cs hR
    · intro C hC
      have h := (mem_candidateLevels_iff S (avail \ (greedySingletons S avail Γ).support)
        Γ (greedySingletons S avail Γ) t C).mp hC
      exact ⟨h.2.2.1, h.2.2.2⟩
termination_by avail.card

/-- **Soundness of `PC-check`**: whenever `pcCheck S Γ t s = some H` (with `1 ≤ t`),
`H` is a valid HCLP model in `C(t)` satisfying `Γ` (`main.tex:472, 541-549`). -/
theorem pcCheck_sound (S : HCLPStructure A I D) (Γ : Finset (PrefStmt A)) {t : ℕ}
    (ht : 1 ≤ t) (s : ℕ) {H : HCLPModel I} (hres : pcCheck S Γ t s = some H) :
    H.InClass S t ∧ H.SatisfiesSet S (Γ : Set (PrefStmt A)) := by
  have h := pcCheckAux_sound S t s ht S.evals Γ ∅ hres
  exact ⟨(H.inClass_iff_inClassOn S t).mpr h.1, h.2⟩

/-! ### Completeness of `PC-check` -/

/-- Helper: given a `Γ`-satisfying model `H'` in `C(t)` on `avail` avoiding `confSets`
and a maximal `Γ^(≤)`-satisfying singleton sequence `H₀` that does not yet satisfy `Γ`,
there exists a nonempty tail `T` (with nonempty level sets in `avail \ σ(H₀)`, size `≤ t`,
avoiding `confSets`, and head set `C₁ ∈ candidateLevels`) such that `H₀ ++ T` satisfies `Γ`. -/
private theorem exists_valid_tail_of_consistent (S : HCLPStructure A I D) (avail : Finset I)
    (Γ : Finset (PrefStmt A)) {t : ℕ} (ht : 1 ≤ t)
    (confSets : Finset (Finset I))
    {H₀ H' : HCLPModel I}
    (hmax : IsMaximalSingletonSeq S avail (Γ : Set (PrefStmt A)) H₀)
    (hnot0 : ¬ H₀.SatisfiesSet S (Γ : Set (PrefStmt A)))
    (hH't : H'.InClassOn avail t) (hH'sat : H'.SatisfiesSet S (Γ : Set (PrefStmt A)))
    (hH'avoid : ∀ C ∈ H'.levels, ∀ K ∈ confSets, ¬ (K ⊆ C)) :
    ∃ (T : HCLPModel I) (hPT : ∀ C₁ ∈ H₀.levels, ∀ C₂ ∈ T.levels, Disjoint C₁ C₂)
      (C₁ : Finset I) (rest : List (Finset I)),
      T.levels = C₁ :: rest ∧
      (H₀.append T hPT).InClassOn avail t ∧
      (H₀.append T hPT).SatisfiesSet S (Γ : Set (PrefStmt A)) ∧
      (∀ C ∈ T.levels, ∀ K ∈ confSets, ¬ (K ⊆ C)) ∧
      C₁ ∈ candidateLevels S (avail \ H₀.support) Γ H₀ t := by
  have ⟨_, hH₀class, hH₀sat, _⟩ :=
    (isMaximalSingletonSeq_iff S avail (Γ : Set (PrefStmt A)) H₀).mp hmax
  have hcomb := singletons_first_on ht hH₀class hH₀sat hH't hH'sat
  let T : HCLPModel I := {
    levels := (H'.levels.map (· \ H₀.support)).filter (fun C ↦ decide C.Nonempty)
    pairwise_disjoint :=
      (List.pairwise_map.mpr
        (H'.pairwise_disjoint.imp fun h ↦ h.mono Finset.sdiff_subset Finset.sdiff_subset)).filter _
  }
  have hT_sub_rem : ∀ C ∈ T.levels, C ⊆ avail \ H₀.support := by
    intro C hC
    obtain ⟨C', hC'mem, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hC).1
    exact Finset.sdiff_subset_sdiff (hH't.subset_avail hC'mem) Finset.Subset.rfl
  have hT_card : ∀ C ∈ T.levels, C.card ≤ t := by
    intro C hC
    obtain ⟨C', hC'mem, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hC).1
    exact (Finset.card_le_card Finset.sdiff_subset).trans (hH't.card_le hC'mem)
  have hT_nonempty : ∀ C ∈ T.levels, C.Nonempty := fun C hC ↦
    of_decide_eq_true (List.mem_filter.mp hC).2
  have hT_avoid : ∀ C ∈ T.levels, ∀ K ∈ confSets, ¬ (K ⊆ C) := by
    intro C hC K hK hKC
    obtain ⟨C', hC'mem, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hC).1
    exact hH'avoid C' hC'mem K hK (hKC.trans Finset.sdiff_subset)
  have hPT : ∀ C₁ ∈ H₀.levels, ∀ C₂ ∈ T.levels, Disjoint C₁ C₂ := fun C₁ hC₁ C₂ hC₂ ↦
    Disjoint.mono (H₀.subset_support_of_mem hC₁) (hT_sub_rem C₂ hC₂) disjoint_sdiff_self_right
  have hApp_class : (H₀.append T hPT).InClassOn avail t :=
    HCLPModel.append_inClassOn hPT (hH₀class.mono_bound ht)
      ((T.inClassOn_iff avail t).mpr
        ⟨fun C hC ↦ (hT_sub_rem C hC).trans Finset.sdiff_subset, hT_card⟩)
  have hApp_sat : (H₀.append T hPT).SatisfiesSet S (Γ : Set (PrefStmt A)) := by
    rw [HCLPModel.satisfiesSet_iff]
    intro φ hφ
    have hcomb_φ := (HCLPModel.satisfiesSet_iff _ S _).mp hcomb.2.1 φ hφ
    rw [HCLPModel.satisfies_iff, HCLPModel.prec_iff_listLt, HCLPModel.preceq_iff_listLe,
      HCLPModel.combine_levels, HCLPModel.listLt_append, HCLPModel.listLe_append] at hcomb_φ
    rw [HCLPModel.satisfies_iff, HCLPModel.prec_iff_listLt, HCLPModel.preceq_iff_listLe,
      HCLPModel.append_levels, HCLPModel.listLt_append, HCLPModel.listLe_append]
    split_ifs at hcomb_φ ⊢
    · rcases hcomb_φ with hlt | ⟨heq, htail⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, (HCLPModel.listLt_filter_nonempty S _ φ.lhs φ.rhs).mpr htail⟩
    · rcases hcomb_φ with hlt | ⟨heq, htail⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, (HCLPModel.listLe_filter_nonempty S _ φ.lhs φ.rhs).mpr htail⟩
  cases hT_eq : T.levels with
  | nil =>
    exfalso
    apply hnot0
    rw [HCLPModel.satisfiesSet_iff]
    intro φ hφ
    have hφ' := (HCLPModel.satisfiesSet_iff _ S _).mp hApp_sat φ hφ
    rw [HCLPModel.satisfies_iff, HCLPModel.prec_iff_listLt, HCLPModel.preceq_iff_listLe,
      HCLPModel.append_levels, hT_eq, List.append_nil] at hφ'
    rw [HCLPModel.satisfies_iff, HCLPModel.prec_iff_listLt, HCLPModel.preceq_iff_listLe]
    exact hφ'
  | cons C₁ rest =>
    have hC₁_mem : C₁ ∈ T.levels := by rw [hT_eq]; exact List.mem_cons_self ..
    have hC₁_ne : C₁.Nonempty := hT_nonempty C₁ hC₁_mem
    have hC₁_sub : C₁ ⊆ avail \ H₀.support := hT_sub_rem C₁ hC₁_mem
    have hC₁_le : C₁.card ≤ t := hT_card C₁ hC₁_mem
    have hC₁_opp : ∀ φ ∈ Γ, H₀.equiv S φ.lhs φ.rhs → S.levelLe C₁ φ.lhs φ.rhs := by
      intro φ hφ heq0
      have hpre := (H₀.append T hPT).preceq_of_satisfies S
        ((HCLPModel.satisfiesSet_iff _ S _).mp hApp_sat φ hφ)
      rw [HCLPModel.preceq_iff_listLe, HCLPModel.append_levels, hT_eq,
        HCLPModel.listLe_append, HCLPModel.listLe_cons_iff] at hpre
      have hnotlt : ¬ HCLPModel.listLt S H₀.levels φ.lhs φ.rhs := by
        rw [← H₀.prec_iff_listLt, H₀.prec_iff_not_preceq]
        exact not_not.mpr ((H₀.equiv_iff_preceq_and_preceq S φ.lhs φ.rhs).mp heq0).2
      rcases hpre with hlt | ⟨_, hC₁lt | ⟨hC₁eq, _⟩⟩
      · exact absurd hlt hnotlt
      · exact (S.levelLe_iff_lt_or_equiv C₁ φ.lhs φ.rhs).mpr (Or.inl hC₁lt)
      · exact (S.levelLe_iff_lt_or_equiv C₁ φ.lhs φ.rhs).mpr (Or.inr hC₁eq)
    have hC₁_ge2 : 2 ≤ C₁.card := by
      by_contra hlt2
      have hpos : 1 ≤ C₁.card := Finset.one_le_card.mpr hC₁_ne
      have hcard1 : C₁.card = 1 := by omega
      obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hc_rem : c ∈ avail \ H₀.support := hC₁_sub (Finset.mem_singleton_self c)
      have ⟨_, _, _, hnoext⟩ :=
        (isInclusionMaximalSingletonSeq_iff S avail (Γ : Set (PrefStmt A)) H₀).mp
          ((isMaximalSingletonSeq_iff_inclusion S avail (Γ : Set (PrefStmt A)) H₀).mp hmax)
      have hdisj_c := disjoint_singleton_of_notMem_support (Finset.mem_sdiff.mp hc_rem).2
      refine hnoext c hc_rem hdisj_c ?_
      rw [HCLPModel.satisfiesSet_destrict_iff]
      intro φ hφ
      rw [HCLPModel.preceq_append_iff, HCLPModel.preceq_singletonLevel_iff]
      have hpre0 := (H₀.satisfiesSet_destrict_iff S (Γ : Set (PrefStmt A))).mp hH₀sat φ hφ
      rcases (H₀.preceq_iff_prec_or_equiv S φ.lhs φ.rhs).mp hpre0 with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, hC₁_opp φ hφ heq⟩
    have hC₁_cand : C₁ ∈ candidateLevels S (avail \ H₀.support) Γ H₀ t :=
      (mem_candidateLevels_iff S (avail \ H₀.support) Γ H₀ t C₁).mpr
        ⟨hC₁_sub, hC₁_ge2, hC₁_le, hC₁_opp⟩
    exact ⟨T, hPT, C₁, rest, hT_eq, hApp_class, hApp_sat, hT_avoid, hC₁_cand⟩

private theorem tryCandidates_complete (S : HCLPStructure A I D) (avail : Finset I)
    (Γ : Finset (PrefStmt A)) (H₀ : HCLPModel I) (t s : ℕ)
    (ht : 1 ≤ t) (hH₀ : H₀.InClassOn avail 1)
    (hH₀sat : H₀.SatisfiesSet S (destrict (Γ : Set (PrefStmt A))))
    (recSolve : ∀ (avail' : Finset I), avail'.card < avail.card →
      Finset (PrefStmt A) → Finset (Finset I) → Option (HCLPModel I))
    (hrec_sound : ∀ (avail' : Finset I) (hlt : avail'.card < avail.card)
      (Γ' : Finset (PrefStmt A)) (cs : Finset (Finset I)) (R : HCLPModel I),
      recSolve avail' hlt Γ' cs = some R →
      R.InClassOn avail' t ∧ R.SatisfiesSet S (Γ' : Set (PrefStmt A)))
    (hrec_complete : ∀ (avail' : Finset I) (hlt : avail'.card < avail.card)
      (Γ' : Finset (PrefStmt A)) (cs : Finset (Finset I)),
      (∃ R : HCLPModel I, R.InClassOn avail' t ∧ R.SatisfiesSet S (Γ' : Set (PrefStmt A)) ∧
        ∀ C ∈ R.levels, ∀ K ∈ cs, ¬ (K ⊆ C)) →
      (recSolve avail' hlt Γ' cs).isSome = true)
    (cands : List (Finset I))
    (hcands : ∀ C ∈ cands, C ⊆ avail \ H₀.support ∧ 2 ≤ C.card)
    (hcands_valid : ∀ C ∈ cands, C.card ≤ t ∧
      ∀ φ ∈ Γ, H₀.equiv S φ.lhs φ.rhs → S.levelLe C φ.lhs φ.rhs)
    (curConf : Finset (Finset I))
    {T : HCLPModel I} (hPT : ∀ C₁ ∈ H₀.levels, ∀ C₂ ∈ T.levels, Disjoint C₁ C₂)
    {C₁ : Finset I} {restT : List (Finset I)} (hT_eq : T.levels = C₁ :: restT)
    (hApp_class : (H₀.append T hPT).InClassOn avail t)
    (hApp_sat : (H₀.append T hPT).SatisfiesSet S (Γ : Set (PrefStmt A)))
    (hT_avoid : ∀ C ∈ T.levels, ∀ K ∈ curConf, ¬ (K ⊆ C))
    (hC₁_mem : C₁ ∈ cands) :
    (tryCandidates S avail Γ H₀ s recSolve cands hcands curConf).isSome = true := by
  induction cands generalizing curConf with
  | nil => exact absurd hC₁_mem List.not_mem_nil
  | cons C rest ih =>
    unfold tryCandidates
    dsimp only
    have hC := hcands C (List.mem_cons_self ..)
    have hCv := hcands_valid C (List.mem_cons_self ..)
    have hrest_v : ∀ D ∈ rest, D.card ≤ t ∧
        ∀ φ ∈ Γ, H₀.equiv S φ.lhs φ.rhs → S.levelLe D φ.lhs φ.rhs :=
      fun D hD ↦ hcands_valid D (List.mem_cons_of_mem _ hD)
    by_cases hconf : containsConflict curConf C = true
    · simp only [hconf, ↓reduceIte]
      have hne : C₁ ≠ C := by
        rintro rfl
        rw [containsConflict, decide_eq_true_eq] at hconf
        obtain ⟨K, hK, hKC⟩ := hconf
        exact hT_avoid C₁ (by rw [hT_eq]; exact List.mem_cons_self ..) K hK hKC
      have hC₁_rest : C₁ ∈ rest := (List.mem_cons.mp hC₁_mem).resolve_left hne
      exact ih _ hrest_v curConf hT_avoid hC₁_rest
    · simp only [hconf, Bool.false_eq_true, ↓reduceIte]
      let hdisjC : ∀ C₁ ∈ H₀.levels, ∀ C₂ ∈ (HCLPModel.singletonLevel C).levels,
          Disjoint C₁ C₂ := by
        intro C₁ hC₁ C₂ hC₂
        rw [HCLPModel.singletonLevel_levels] at hC₂
        rw [List.mem_singleton.mp hC₂]
        exact Disjoint.mono (H₀.subset_support_of_mem hC₁) hC.1 disjoint_sdiff_self_right
      let H₁ := H₀.append (HCLPModel.singletonLevel C) hdisjC
      by_cases hsat1 : ∀ φ ∈ Γ, H₁.Satisfies S φ
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hsat1)]
        rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hsat1)]
        have hH₁_class : H₁.InClassOn avail t := by
          refine HCLPModel.append_inClassOn hdisjC (hH₀.mono_bound ht) ?_
          rw [HCLPModel.singletonLevel_inClassOn_iff]
          exact ⟨hC.1.trans Finset.sdiff_subset, hCv.1⟩
        have hH₁_dest : H₁.SatisfiesSet S (destrict (Γ : Set (PrefStmt A))) := by
          rw [HCLPModel.satisfiesSet_destrict_iff]
          intro φ hφ
          rw [HCLPModel.preceq_append_iff, HCLPModel.preceq_singletonLevel_iff]
          have hpre0 := (H₀.satisfiesSet_destrict_iff S (Γ : Set (PrefStmt A))).mp hH₀sat φ hφ
          rcases (H₀.preceq_iff_prec_or_equiv S φ.lhs φ.rhs).mp hpre0 with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr ⟨heq, hCv.2 φ hφ heq⟩
        cases hmatch : recSolve (avail \ H₁.support) _
            (Γ.filter (fun φ ↦ decide (H₁.equiv S φ.lhs φ.rhs))) curConf with
        | some R =>
          dsimp only
          have ⟨hRclass, _⟩ := hrec_sound _ _ _ _ R hmatch
          have hdisjR : ∀ C₁ ∈ H₁.levels, ∀ C₂ ∈ R.levels, Disjoint C₁ C₂ := fun C₁ hC₁ C₂ hC₂ ↦
            Disjoint.mono (H₁.subset_support_of_mem hC₁) (hRclass.subset_avail hC₂)
              disjoint_sdiff_self_right
          rw [dite_eq_left_of_eq_true (eq_true hdisjR)]
          rfl
        | none =>
          dsimp only
          have hnoext : ∀ (R : HCLPModel I)
              (hdisj : ∀ C₁ ∈ H₁.levels, ∀ C₂ ∈ R.levels, Disjoint C₁ C₂),
              (H₁.append R hdisj).InClassOn avail t →
              (∀ D ∈ R.levels, ∀ K ∈ curConf, ¬ (K ⊆ D)) →
              ¬ (H₁.append R hdisj).SatisfiesSet S (Γ : Set (PrefStmt A)) := by
            intro R hdisj hR_app_class hR_avoid hR_app_sat
            have hR_class' : R.InClassOn (avail \ H₁.support) t := by
              rw [HCLPModel.inClassOn_iff]
              refine ⟨fun D hD ↦ ?_, fun D hD ↦ hR_app_class.card_le
                (by rw [HCLPModel.append_levels]; exact List.mem_append_right _ hD)⟩
              intro c hcD
              refine Finset.mem_sdiff.mpr ⟨hR_app_class.subset_avail
                (by rw [HCLPModel.append_levels]; exact List.mem_append_right _ hD) hcD, ?_⟩
              intro hcH₁
              obtain ⟨E, hE, hcE⟩ := H₁.mem_support_iff.mp hcH₁
              exact Finset.disjoint_left.mp (hdisj E hE D hD) hcE hcD
            have hR_sat' : R.SatisfiesSet S
                ((Γ.filter (fun φ ↦ decide (H₁.equiv S φ.lhs φ.rhs)) : Finset (PrefStmt A)) :
                  Set (PrefStmt A)) := by
              rw [HCLPModel.satisfiesSet_iff]
              intro φ hφ
              have hφ_mem : φ ∈ Γ := (Finset.mem_filter.mp hφ).1
              have hH₁eq : H₁.equiv S φ.lhs φ.rhs := of_decide_eq_true (Finset.mem_filter.mp hφ).2
              have hH₁notlt : ¬ H₁.prec S φ.lhs φ.rhs := by
                rw [H₁.prec_iff_not_preceq]
                exact not_not.mpr ((H₁.equiv_iff_preceq_and_preceq S φ.lhs φ.rhs).mp hH₁eq).2
              have hAppφ := (HCLPModel.satisfiesSet_iff _ S _).mp hR_app_sat φ hφ_mem
              rw [HCLPModel.satisfies_iff] at hAppφ ⊢
              split_ifs at hAppφ ⊢
              · rw [H₁.prec_append_iff R hdisj S φ.lhs φ.rhs] at hAppφ
                exact (hAppφ.resolve_left hH₁notlt).2
              · rw [H₁.preceq_append_iff R hdisj S φ.lhs φ.rhs] at hAppφ
                exact (hAppφ.resolve_left hH₁notlt).2
            have hlt_card : (avail \ H₁.support).card < avail.card := by
              obtain ⟨c, hcC⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
              have hc_avail : c ∈ avail := (Finset.mem_sdiff.mp (hC.1 hcC)).1
              have hc_H1 : c ∈ H₁.support := by
                rw [HCLPModel.append_support, HCLPModel.singletonLevel_support]
                exact Finset.mem_union_right _ hcC
              exact Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦
                  (Finset.mem_sdiff.mp (heq.symm ▸ hc_avail)).2 hc_H1⟩)
            have hsome := hrec_complete (avail \ H₁.support) hlt_card
              (Γ.filter (fun φ ↦ decide (H₁.equiv S φ.lhs φ.rhs))) curConf
              ⟨R, hR_class', hR_sat', hR_avoid⟩
            rw [hmatch] at hsome
            simp at hsome
          have hnotCsub : ∀ D ∈ T.levels, ¬ (C ⊆ D) :=
            conf_sets_avoiding curConf hdisjC hH₁_class hH₁_dest hnoext hPT hApp_class hApp_sat
              hT_avoid
          have hC₁_ne : C₁ ≠ C := by
            rintro rfl
            exact hnotCsub C₁ (by rw [hT_eq]; exact List.mem_cons_self ..) Finset.Subset.rfl
          have hC₁_rest : C₁ ∈ rest := (List.mem_cons.mp hC₁_mem).resolve_left hC₁_ne
          have hT_avoid' : ∀ D ∈ T.levels,
              ∀ K ∈ (if C.card ≤ s then insert C curConf else curConf), ¬ (K ⊆ D) := by
            intro D hD K hK
            split_ifs at hK
            · rcases Finset.mem_insert.mp hK with rfl | hK'
              · exact hnotCsub D hD
              · exact hT_avoid D hD K hK'
            · exact hT_avoid D hD K hK
          exact ih _ hrest_v _ hT_avoid' hC₁_rest

/-- Completeness of `pcCheckAux` with respect to any conflicting-set family `confSets` avoided
by some `Γ`-satisfying model in `C(t)` on `avail`. -/
theorem pcCheckAux_complete (S : HCLPStructure A I D) (t s : ℕ) (ht : 1 ≤ t)
    (avail : Finset I) (Γ : Finset (PrefStmt A)) (confSets : Finset (Finset I))
    (hex : ∃ H' : HCLPModel I, H'.InClassOn avail t ∧
      H'.SatisfiesSet S (Γ : Set (PrefStmt A)) ∧
      ∀ C ∈ H'.levels, ∀ K ∈ confSets, ¬ (K ⊆ C)) :
    (pcCheckAux S t s avail Γ confSets).isSome = true := by
  unfold pcCheckAux
  dsimp only
  have hmax := greedySingletons_isMaximal S avail Γ
  have ⟨_, hH₀class, hH₀sat, _⟩ :=
    (isMaximalSingletonSeq_iff S avail (Γ : Set (PrefStmt A)) _).mp hmax
  split_ifs with hsat0
  · rfl
  · obtain ⟨H', hH't, hH'sat, hH'avoid⟩ := hex
    have hnot0 : ¬ (greedySingletons S avail Γ).SatisfiesSet S (Γ : Set (PrefStmt A)) := by
      intro h
      exact hsat0 fun φ hφ ↦ (HCLPModel.satisfiesSet_iff _ S _).mp h φ hφ
    obtain ⟨T, hPT, C₁, restT, hT_eq, hApp_class, hApp_sat, hT_avoid, hC₁_cand⟩ :=
      exists_valid_tail_of_consistent S avail Γ ht confSets hmax hnot0 hH't hH'sat hH'avoid
    refine tryCandidates_complete S avail Γ (greedySingletons S avail Γ) t s ht
      hH₀class hH₀sat _ ?_ ?_ _ _ ?_ confSets hPT hT_eq hApp_class hApp_sat hT_avoid hC₁_cand
    · intro avail' _hlt Γ' cs R hR
      exact pcCheckAux_sound S t s ht avail' Γ' cs hR
    · intro avail' _hlt Γ' cs hex'
      exact pcCheckAux_complete S t s ht avail' Γ' cs hex'
    · intro C hC
      have h := (mem_candidateLevels_iff S (avail \ (greedySingletons S avail Γ).support)
        Γ (greedySingletons S avail Γ) t C).mp hC
      exact ⟨h.2.2.1, h.2.2.2⟩
termination_by avail.card

/-- **Completeness of `PC-check`**: whenever `1 ≤ t` and `Γ` is `C(t)`-consistent,
`pcCheck S Γ t s` returns `some H` (`main.tex:472-473, 520-550`). -/
theorem pcCheck_complete (S : HCLPStructure A I D) (Γ : Finset (PrefStmt A)) {t : ℕ}
    (ht : 1 ≤ t) (s : ℕ) (hcons : S.Consistent t (Γ : Set (PrefStmt A))) :
    (pcCheck S Γ t s).isSome = true := by
  obtain ⟨H', hH't, hH'sat⟩ := (S.consistent_iff t _).mp hcons
  exact pcCheckAux_complete S t s ht S.evals Γ ∅
    ⟨H', (H'.inClass_iff_inClassOn S t).mp hH't, hH'sat, fun _ _ _ hK ↦ absurd hK (by simp)⟩

/-- **Decision equivalence of `PC-check(C, Γ, ⊕, t, S = ∅, s)`**: for any `t ≥ 1` and any
conflicting-set cardinality bound `s`, `pcCheck S Γ t s` returns a model if and only if `Γ`
is `C(t)`-consistent (`main.tex:464-473, 520-553`). -/
theorem pcCheck_isSome_iff_consistent (S : HCLPStructure A I D) (Γ : Finset (PrefStmt A))
    {t : ℕ} (ht : 1 ≤ t) (s : ℕ) :
    (pcCheck S Γ t s).isSome = true ↔ S.Consistent t (Γ : Set (PrefStmt A)) := by
  constructor
  · intro hsome
    obtain ⟨H, hH⟩ := Option.isSome_iff_exists.mp hsome
    have ⟨hclass, hsat⟩ := pcCheck_sound S Γ ht s hH
    exact (S.consistent_iff t _).mpr ⟨H, hclass, hsat⟩
  · exact pcCheck_complete S Γ ht s

/-- **Decision equivalence of `PC-check(C, Γ, ⊕, t)`** (without conflicting sets, `s = 0`). -/
theorem pcCheckBasic_isSome_iff_consistent (S : HCLPStructure A I D) (Γ : Finset (PrefStmt A))
    {t : ℕ} (ht : 1 ≤ t) :
    (pcCheckBasic S Γ t).isSome = true ↔ S.Consistent t (Γ : Set (PrefStmt A)) :=
  pcCheck_isSome_iff_consistent S Γ ht 0

end PCCheck

/-! ### Conflicting-set space bound (`main.tex:528`) -/

/-- Exact combinatorial upper bound on the number of maintained conflicting sets of size
`2 ≤ |C| ≤ s` drawn from `avail` (`main.tex:528`):
`|S| ≤ ∑_{k=2}^{\min(s, n)} \binom{n}{k}`, where `n = |avail|`. -/
theorem card_confSets_le_sum_choose {I : Type v} (avail : Finset I) (s : ℕ)
    (confSets : Finset (Finset I))
    (hsub : ∀ C ∈ confSets, C ⊆ avail)
    (hcard : ∀ C ∈ confSets, 2 ≤ C.card ∧ C.card ≤ s) :
    confSets.card ≤ ∑ k ∈ Finset.Icc 2 (min s avail.card), avail.card.choose k := by
  classical
  have hsub_biUnion : confSets ⊆
      (Finset.Icc 2 (min s avail.card)).biUnion (fun k ↦ avail.powersetCard k) := by
    intro C hC
    refine Finset.mem_biUnion.mpr ⟨C.card, ?_, Finset.mem_powersetCard.mpr ⟨hsub C hC, rfl⟩⟩
    exact Finset.mem_Icc.mpr
      ⟨(hcard C hC).1, le_min (hcard C hC).2 (Finset.card_le_card (hsub C hC))⟩
  calc
    confSets.card ≤ ((Finset.Icc 2 (min s avail.card)).biUnion
        (fun k ↦ avail.powersetCard k)).card := Finset.card_le_card hsub_biUnion
    _ ≤ ∑ k ∈ Finset.Icc 2 (min s avail.card), (avail.powersetCard k).card :=
        Finset.card_biUnion_le
    _ = ∑ k ∈ Finset.Icc 2 (min s avail.card), avail.card.choose k :=
        Finset.sum_congr rfl fun k _ ↦ Finset.card_powersetCard k avail

/-- Closed-form conflicting-set bound for `s ≤ n / 2` (`main.tex:528`):
`|S| ≤ s * \binom{n}{s}`, where `n = |avail|`. -/
theorem card_confSets_le_mul_choose_of_le_half {I : Type v} (avail : Finset I) {s : ℕ}
    (hs : s ≤ avail.card / 2) (confSets : Finset (Finset I))
    (hsub : ∀ C ∈ confSets, C ⊆ avail)
    (hcard : ∀ C ∈ confSets, 2 ≤ C.card ∧ C.card ≤ s) :
    confSets.card ≤ s * avail.card.choose s := by
  have hmono : ∀ {m k : ℕ}, m ≤ avail.card / 2 → k ≤ m →
      avail.card.choose k ≤ avail.card.choose m := by
    intro m k hm hkm
    induction m, hkm using Nat.le_induction with
    | base => exact le_rfl
    | succ r hkr ih =>
      have hr_lt : r < avail.card / 2 := lt_of_lt_of_le (Nat.lt_succ_self r) hm
      exact (ih (le_trans (Nat.le_succ r) hm)).trans (Nat.choose_le_succ_of_lt_half_left hr_lt)
  have hsum := card_confSets_le_sum_choose avail s confSets hsub hcard
  have hle : ∑ k ∈ Finset.Icc 2 (min s avail.card), avail.card.choose k ≤
      ∑ _k ∈ Finset.Icc 2 (min s avail.card), avail.card.choose s :=
    Finset.sum_le_sum fun k hk ↦ hmono hs ((Finset.mem_Icc.mp hk).2.trans (min_le_left s _))
  have hcard_icc : (Finset.Icc 2 (min s avail.card)).card ≤ s := by
    rw [Nat.card_Icc]
    omega
  calc
    confSets.card ≤ ∑ _k ∈ Finset.Icc 2 (min s avail.card), avail.card.choose s := hsum.trans hle
    _ = (Finset.Icc 2 (min s avail.card)).card * avail.card.choose s := by
        simp [Finset.sum_const]
    _ ≤ s * avail.card.choose s := Nat.mul_le_mul_right _ hcard_icc

/-- General closed-form conflicting-set bound (`main.tex:528`):
`|S| ≤ s * \binom{n}{\lfloor n/2 \rfloor}` for all `s`, where `n = |avail|`. -/
theorem card_confSets_le_mul_choose_middle {I : Type v} (avail : Finset I) (s : ℕ)
    (confSets : Finset (Finset I))
    (hsub : ∀ C ∈ confSets, C ⊆ avail)
    (hcard : ∀ C ∈ confSets, 2 ≤ C.card ∧ C.card ≤ s) :
    confSets.card ≤ s * avail.card.choose (avail.card / 2) := by
  have hsum := card_confSets_le_sum_choose avail s confSets hsub hcard
  have hle : ∑ k ∈ Finset.Icc 2 (min s avail.card), avail.card.choose k ≤
      ∑ _k ∈ Finset.Icc 2 (min s avail.card), avail.card.choose (avail.card / 2) :=
    Finset.sum_le_sum fun k _ ↦ Nat.choose_le_middle k avail.card
  have hcard_icc : (Finset.Icc 2 (min s avail.card)).card ≤ s := by
    rw [Nat.card_Icc]
    omega
  calc
    confSets.card ≤ ∑ _k ∈ Finset.Icc 2 (min s avail.card), avail.card.choose (avail.card / 2) :=
        hsum.trans hle
    _ = (Finset.Icc 2 (min s avail.card)).card * avail.card.choose (avail.card / 2) := by
        simp [Finset.sum_const]
    _ ≤ s * avail.card.choose (avail.card / 2) := Nat.mul_le_mul_right _ hcard_icc

end Papers.arxiv_2410_23934
