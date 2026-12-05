module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Célia Biane, Greg Hampikian, Sergey
   Kirgizov, Khaydar Nurligareev, "Endhered patterns in matchings and RNA", arXiv:2404.18802,
   https://arxiv.org/abs/2404.18802, DOI: https://doi.org/10.1089/cmb.2024.0658. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18802.ArcExpansion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Arc contraction and surjectivity of arc expansion

This module defines the arc-contraction procedure on perfect matchings that collapses maximal runs
of `pattern21` occurrences into single arcs, proving that every matching `μ` of size `n` arises as
`expandMatching β w` for a `pattern21`-avoiding matching `β` of size
`m = n - occurrenceCount μ pattern21` and weights `w : Fin m → ℕ` with `m + totalExtra w = n`.

## Main declarations

* `Papers.arxiv_2404_18802.expandMatching_surj`: surjectivity of `expandMatching` onto
  size-`n` perfect matchings.

## Source correspondence

* Section 2.5 (proof of Theorem 2.20)

## Formalization Notes

None.
-/

public section

open scoped Nat

namespace Papers.arxiv_2404_18802

section ArcContraction

private def contractKeepPred {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (v : Fin (2 * n)) : Prop :=
  if isStart μ v then ¬ isPattern21Start μ v
  else ¬ isPattern21Start μ (μ.val v)

private instance instDecidableContractKeepPred {n : ℕ}
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) : DecidablePred (contractKeepPred μ) :=
  fun v ↦ if h : isStart μ v then
    decidable_of_iff (¬ isPattern21Start μ v) (by simp only [contractKeepPred, h, ↓reduceIte])
  else decidable_of_iff (¬ isPattern21Start μ (μ.val v))
    (by simp only [contractKeepPred, h, ↓reduceIte])

private theorem contractKeepPred_apply_iff {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (v : Fin (2 * n)) : contractKeepPred μ (μ.val v) ↔ contractKeepPred μ v := by
  by_cases hv : isStart μ v
  · have hnv : ¬ isStart μ (μ.val v) :=
      (isStart_iff_not_isEnd μ _).not.mpr (not_not.mpr ((isEnd_apply_iff_isStart μ v).mpr hv))
    simp only [contractKeepPred, hv, ↓reduceIte, hnv, μ.apply_apply]
  · have hbv : isStart μ (μ.val v) :=
      (isStart_apply_iff_isEnd μ v).mpr ((isEnd_iff_not_isStart μ v).mpr hv)
    simp only [contractKeepPred, hv, ↓reduceIte, hbv]

private theorem contractKeepPred_of_isStart {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    {v : Fin (2 * n)} (hv : isStart μ v) :
    contractKeepPred μ v ↔ ¬ isPattern21Start μ v := by
  simp only [contractKeepPred, hv, ↓reduceIte]

private theorem card_filter_contractKeepPred_isStart {n : ℕ}
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    (Finset.univ.filter fun v : Fin (2 * n) ↦ isStart μ v ∧ contractKeepPred μ v).card =
      n - occurrenceCount μ pattern21 := by
  rw [occurrenceCount_pattern21_eq_card_start]
  have hsub : Finset.univ.filter (isPattern21Start μ) ⊆
      Finset.univ.filter (fun v : Fin (2 * n) ↦ isStart μ v) := by
    intro v hv
    rcases (isPattern21Start_def μ v).mp (Finset.mem_filter.mp hv).2 with ⟨_, hlt, heq⟩
    have hlt_v : v.1 < (μ.val v).1 := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isStart_iff μ v).mpr (Fin.lt_def.mpr hlt_v)⟩
  have hdiff : Finset.univ.filter (fun v : Fin (2 * n) ↦ isStart μ v ∧ contractKeepPred μ v) =
      Finset.univ.filter (fun v : Fin (2 * n) ↦ isStart μ v) \
        Finset.univ.filter (isPattern21Start μ) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨hvs, hkeep⟩
      exact ⟨hvs, (contractKeepPred_of_isStart μ hvs).mp hkeep⟩
    · rintro ⟨hvs, hn21⟩
      exact ⟨hvs, (contractKeepPred_of_isStart μ hvs).mpr hn21⟩
  rw [hdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_filter_isStart]

private theorem card_filter_contractKeepPred {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    (Finset.univ.filter (contractKeepPred μ)).card = 2 * (n - occurrenceCount μ pattern21) := by
  let S := Finset.univ.filter (fun v : Fin (2 * n) ↦ isStart μ v ∧ contractKeepPred μ v)
  let E := Finset.univ.filter (fun v : Fin (2 * n) ↦ ¬ isStart μ v ∧ contractKeepPred μ v)
  have hdisj : Disjoint S E := by
    rw [Finset.disjoint_filter]
    intro v _ h1 h2
    exact h2.1 h1.1
  have hunion : S ∪ E = Finset.univ.filter (contractKeepPred μ) := by
    ext v
    simp only [S, E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hE_eq : E.card = S.card := by
    refine Finset.card_bij (fun v _ ↦ μ.val v) ?_ ?_ ?_
    · intro v hv
      simp only [E, S, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact ⟨(isStart_apply_iff_isEnd μ v).mpr ((isEnd_iff_not_isStart μ v).mpr hv.1),
        (contractKeepPred_apply_iff μ v).mpr hv.2⟩
    · intro a _ b _ h; exact μ.val.injective h
    · intro u hu
      simp only [S, E, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨μ.val u,
        ⟨(isStart_iff_not_isEnd μ _).not.mpr (not_not.mpr ((isEnd_apply_iff_isStart μ u).mpr hu.1)),
          (contractKeepPred_apply_iff μ u).mpr hu.2⟩,
        μ.apply_apply u⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hE_eq, card_filter_contractKeepPred_isStart]
  omega

private def runIdOf {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) (v : Fin (2 * n)) : ℕ :=
  if hs : isStart μ v then
    if hp : isPattern21Start μ v then
      have hpi : v.1 + 1 < 2 * n := ((isPattern21Start_def μ v).mp hp).choose
      have hs1 : isStart μ ⟨v.1 + 1, hpi⟩ := by
        rcases ((isPattern21Start_def μ v).mp hp).choose_spec with ⟨hlt, _⟩
        rw [isStart_iff, Fin.lt_def]; exact hlt
      runIdOf μ ⟨v.1 + 1, hpi⟩
    else v.1
  else
    if hp : isPattern21Start μ (μ.val v) then
      have hv_dec : v.1 - 1 < v.1 := by
        rcases (isPattern21Start_def μ (μ.val v)).mp hp with ⟨hi1, _, heq⟩
        have h0 : (μ.val (μ.val v)).1 = v.1 := congrArg Fin.val (μ.apply_apply v)
        omega
      have hns1 : ¬ isStart μ ⟨v.1 - 1, by omega⟩ := by
        rcases (isPattern21Start_def μ (μ.val v)).mp hp with ⟨hi1, hlt', heq'⟩
        have h0 : (μ.val (μ.val v)).1 = v.1 := congrArg Fin.val (μ.apply_apply v)
        have hfin : (⟨v.1 - 1, by omega⟩ : Fin (2 * n)) = μ.val ⟨(μ.val v).1 + 1, hi1⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin, isStart_iff, Fin.lt_def, μ.apply_apply]
        dsimp; omega
      runIdOf μ ⟨v.1 - 1, by omega⟩
    else v.1
termination_by if isStart μ v then 2 * n - 1 - v.1 else v.1
decreasing_by
  · simp only [hs, hs1, ↓reduceIte]; omega
  · simp only [hs, hns1, ↓reduceIte]; exact hv_dec

private theorem runIdOf_eq {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) (v : Fin (2 * n)) :
    runIdOf μ v =
      if hs : isStart μ v then
        if hp : isPattern21Start μ v then
          runIdOf μ ⟨v.1 + 1, ((isPattern21Start_def μ v).mp hp).choose⟩
        else v.1
      else
        if hp : isPattern21Start μ (μ.val v) then
          runIdOf μ ⟨v.1 - 1, by
            rcases (isPattern21Start_def μ (μ.val v)).mp hp with ⟨hi1, _, heq⟩
            have h0 : (μ.val (μ.val v)).1 = v.1 := congrArg Fin.val (μ.apply_apply v)
            omega⟩
        else v.1 := by
  conv_lhs => rw [runIdOf]

private theorem runIdOf_of_keep {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    {v : Fin (2 * n)} (hk : contractKeepPred μ v) : runIdOf μ v = v.1 := by
  by_cases hs : isStart μ v
  · have hn21 := (contractKeepPred_of_isStart μ hs).mp hk
    rw [runIdOf_eq]
    simp only [hs, ↓reduceDIte, hn21]
  · simp only [contractKeepPred, hs, ↓reduceIte] at hk
    rw [runIdOf_eq]
    simp only [hs, ↓reduceDIte, hk]

private theorem isStart_runIdOf {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (v : Fin (2 * n)) :
    ∃ hlt : runIdOf μ v < 2 * n,
      contractKeepPred μ ⟨runIdOf μ v, hlt⟩ ∧
      (isStart μ ⟨runIdOf μ v, hlt⟩ ↔ isStart μ v) ∧
      (isStart μ v → v.1 ≤ runIdOf μ v ∧
        (∀ t : ℕ, v.1 ≤ t → t ≤ runIdOf μ v → ∃ ht : t < 2 * n,
          isStart μ ⟨t, ht⟩ ∧ (t < runIdOf μ v → isPattern21Start μ ⟨t, ht⟩)) ∧
        (∀ (t : ℕ) (_ht1 : v.1 ≤ t) (_ht2 : t < runIdOf μ v),
          ∃ htm : (μ.val ⟨t, by omega⟩).1 - 1 < 2 * n,
            (μ.val ⟨t + 1, by omega⟩).1 = (μ.val ⟨t, by omega⟩).1 - 1 ∧
            μ.val ⟨t + 1, by omega⟩ = ⟨(μ.val ⟨t, by omega⟩).1 - 1, htm⟩)) ∧
      (¬ isStart μ v → runIdOf μ v ≤ v.1 ∧
        (∀ t : ℕ, runIdOf μ v ≤ t → t ≤ v.1 → ∃ ht : t < 2 * n,
          ¬ isStart μ ⟨t, ht⟩ ∧
          (runIdOf μ v < t → isPattern21Start μ (μ.val ⟨t, ht⟩)))) := by
  by_cases hs : isStart μ v
  · induction hv_rem : 2 * n - 1 - v.1 using Nat.strong_induction_on generalizing v with
    | _ rem ih =>
      by_cases h21 : isPattern21Start μ v
      · have hi1 : v.1 + 1 < 2 * n := ((isPattern21Start_def μ v).mp h21).choose
        let v' : Fin (2 * n) := ⟨v.1 + 1, hi1⟩
        have hs' : isStart μ v' := by
          rcases (isPattern21Start_def μ v).mp h21 with ⟨_, hlt, _⟩
          rw [isStart_iff, Fin.lt_def]; exact hlt
        have hrem : 2 * n - 1 - v'.1 < rem := by rw [← hv_rem]; dsimp [v']; omega
        have ih' := ih (2 * n - 1 - v'.1) hrem v' hs' rfl
        have hstep : runIdOf μ v = runIdOf μ v' := by
          conv_lhs => rw [runIdOf_eq]
          simp only [hs, ↓reduceDIte, h21]
          rfl
        suffices H : ∀ r : ℕ, r = runIdOf μ v' →
            ∃ hlt : r < 2 * n,
              contractKeepPred μ ⟨r, hlt⟩ ∧
              (isStart μ ⟨r, hlt⟩ ↔ isStart μ v) ∧
              (isStart μ v → v.1 ≤ r ∧
                (∀ t : ℕ, v.1 ≤ t → t ≤ r → ∃ ht : t < 2 * n,
                  isStart μ ⟨t, ht⟩ ∧ (t < r → isPattern21Start μ ⟨t, ht⟩)) ∧
                (∀ (t : ℕ) (_ht1 : v.1 ≤ t) (_ht2 : t < r),
                  ∃ htm : (μ.val ⟨t, by omega⟩).1 - 1 < 2 * n,
                    (μ.val ⟨t + 1, by omega⟩).1 = (μ.val ⟨t, by omega⟩).1 - 1 ∧
                    μ.val ⟨t + 1, by omega⟩ = ⟨(μ.val ⟨t, by omega⟩).1 - 1, htm⟩)) ∧
              (¬ isStart μ v → r ≤ v.1 ∧
                (∀ t : ℕ, r ≤ t → t ≤ v.1 → ∃ ht : t < 2 * n,
                  ¬ isStart μ ⟨t, ht⟩ ∧
                  (r < t → isPattern21Start μ (μ.val ⟨t, ht⟩)))) from
          H (runIdOf μ v) hstep
        intro r hr
        subst hr
        rcases ih' with ⟨hlt, hkeep, hst_eq, hfwd, _⟩
        obtain ⟨hle, hseg, hdec⟩ := hfwd hs'
        have hv'_val : v'.1 = v.1 + 1 := rfl
        refine ⟨hlt, hkeep, ⟨fun _ ↦ hs, fun _ ↦ hst_eq.mpr hs'⟩,
          fun _ ↦ ⟨by omega, fun t ht1 ht2 ↦ ?_, fun t ht1 ht2 ↦ ?_⟩,
          fun hn ↦ absurd hs hn⟩
        · by_cases htv : t = v.1
          · subst htv
            refine ⟨v.2, hs, fun _ ↦ h21⟩
          · exact hseg t (by omega) ht2
        · by_cases htv : t = v.1
          · subst htv
            rcases (isPattern21Start_def μ v).mp h21 with ⟨hi1', hlt', heq'⟩
            have hfin1 : (⟨v.1 + 1, by omega⟩ : Fin (2 * n)) = ⟨v.1 + 1, hi1'⟩ := Fin.ext rfl
            have hfin0 : (⟨v.1, by omega⟩ : Fin (2 * n)) = v := Fin.ext rfl
            rw [hfin1, hfin0]
            have htm : (μ.val v).1 - 1 < 2 * n := by have := (μ.val v).2; omega
            refine ⟨htm, by omega, Fin.ext (by dsimp; omega)⟩
          · exact hdec t (by omega) ht2
      · have hkeep : contractKeepPred μ v := (contractKeepPred_of_isStart μ hs).mpr h21
        have hstep : runIdOf μ v = v.1 := runIdOf_of_keep μ hkeep
        refine ⟨by rw [hstep]; exact v.2, ?_, ?_,
          fun _ ↦ ⟨le_of_eq hstep.symm, fun t ht1 ht2 ↦ ?_, fun t ht1 ht2 ↦ by omega⟩,
          fun hn ↦ absurd hs hn⟩
        · have hfin : (⟨runIdOf μ v, by rw [hstep]; exact v.2⟩ : Fin (2 * n)) = v := Fin.ext hstep
          rwa [hfin]
        · have hfin : (⟨runIdOf μ v, by rw [hstep]; exact v.2⟩ : Fin (2 * n)) = v := Fin.ext hstep
          rw [hfin]
        · have htv : t = v.1 := by omega
          subst htv
          exact ⟨v.2, hs, fun hlt ↦ by omega⟩
  · induction hv_val : v.1 using Nat.strong_induction_on generalizing v with
    | _ kv ih =>
      by_cases h21 : isPattern21Start μ (μ.val v)
      · rcases (isPattern21Start_def μ (μ.val v)).mp h21 with ⟨hi1, hlt', heq'⟩
        have hv_eq : v.1 = (μ.val ⟨(μ.val v).1 + 1, hi1⟩).1 + 1 := by
          have h0 : (μ.val (μ.val v)).1 = v.1 := congrArg Fin.val (μ.apply_apply v)
          omega
        have hpos : 0 < v.1 := by omega
        let v' : Fin (2 * n) := ⟨v.1 - 1, by omega⟩
        have hv'_eq : v' = μ.val ⟨(μ.val v).1 + 1, hi1⟩ := Fin.ext (by dsimp [v']; omega)
        have hs' : ¬ isStart μ v' := by
          rw [hv'_eq, isStart_iff, Fin.lt_def, μ.apply_apply]
          dsimp
          omega
        have hstep : runIdOf μ v = runIdOf μ v' := by
          conv_lhs => rw [runIdOf_eq]
          have h21' : isPattern21Start μ (μ.val v) :=
            (isPattern21Start_def μ (μ.val v)).mpr ⟨hi1, hlt', heq'⟩
          simp only [hs, ↓reduceDIte, h21']
          rfl
        have hlt_val : v'.1 < kv := by rw [← hv_val]; dsimp [v']; omega
        have ih' := ih v'.1 hlt_val v' hs' rfl
        rw [← hv_val]
        suffices H : ∀ r : ℕ, r = runIdOf μ v' →
            ∃ hlt : r < 2 * n,
              contractKeepPred μ ⟨r, hlt⟩ ∧
              (isStart μ ⟨r, hlt⟩ ↔ isStart μ v) ∧
              (isStart μ v → v.1 ≤ r ∧
                (∀ t : ℕ, v.1 ≤ t → t ≤ r → ∃ ht : t < 2 * n,
                  isStart μ ⟨t, ht⟩ ∧ (t < r → isPattern21Start μ ⟨t, ht⟩)) ∧
                (∀ (t : ℕ) (_ht1 : v.1 ≤ t) (_ht2 : t < r),
                  ∃ htm : (μ.val ⟨t, by omega⟩).1 - 1 < 2 * n,
                    (μ.val ⟨t + 1, by omega⟩).1 = (μ.val ⟨t, by omega⟩).1 - 1 ∧
                    μ.val ⟨t + 1, by omega⟩ = ⟨(μ.val ⟨t, by omega⟩).1 - 1, htm⟩)) ∧
              (¬ isStart μ v → r ≤ v.1 ∧
                (∀ t : ℕ, r ≤ t → t ≤ v.1 → ∃ ht : t < 2 * n,
                  ¬ isStart μ ⟨t, ht⟩ ∧
                  (r < t → isPattern21Start μ (μ.val ⟨t, ht⟩)))) from
          H (runIdOf μ v) hstep
        intro r hr
        subst hr
        rcases ih' with ⟨hlt, hkeep, hst_eq, _, hbwd⟩
        obtain ⟨hle, hseg⟩ := hbwd hs'
        have hv'_val : v'.1 = v.1 - 1 := rfl
        refine ⟨hlt, hkeep, ⟨fun h ↦ absurd (hst_eq.mp h) hs', fun h ↦ absurd h hs⟩,
          fun h ↦ absurd h hs, fun _ ↦ ⟨by omega, fun t ht1 ht2 ↦ ?_⟩⟩
        · by_cases htv : t = v.1
          · subst htv
            refine ⟨v.2, hs, fun _ ↦ (isPattern21Start_def μ (μ.val v)).mpr ⟨hi1, hlt', heq'⟩⟩
          · exact hseg t ht1 (by omega)
      · have hkeep : contractKeepPred μ v := by
          simp only [contractKeepPred, hs, ↓reduceIte]; exact h21
        have hstep : runIdOf μ v = v.1 := runIdOf_of_keep μ hkeep
        refine ⟨by rw [hstep]; exact v.2, ?_, ?_, fun h ↦ absurd h hs,
          fun _ ↦ ⟨by rw [hstep, hv_val], fun t ht1 ht2 ↦ ?_⟩⟩
        · have hfin : (⟨runIdOf μ v, by rw [hstep]; exact v.2⟩ : Fin (2 * n)) = v := Fin.ext hstep
          rwa [hfin]
        · have hfin : (⟨runIdOf μ v, by rw [hstep]; exact v.2⟩ : Fin (2 * n)) = v := Fin.ext hstep
          rw [hfin]
        · have htv : t = v.1 := by omega
          subst htv
          exact ⟨v.2, hs, fun hlt ↦ by omega⟩

private theorem runIdOf_val_apply_of_isStart {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    {v : Fin (2 * n)} (hs : isStart μ v) :
    let h1 := (isStart_runIdOf μ v).1
    let h2 := (isStart_runIdOf μ (μ.val v)).1
    μ.val ⟨runIdOf μ v, h1⟩ = ⟨runIdOf μ (μ.val v), h2⟩ := by
  have hb_ns : ¬ isStart μ (μ.val v) :=
    (isStart_iff_not_isEnd μ _).not.mpr (not_not.mpr ((isEnd_apply_iff_isStart μ v).mpr hs))
  obtain ⟨h1, hk1, hst1, hfwd, _⟩ := isStart_runIdOf μ v
  obtain ⟨h2, hk2, hst2, _, hbwd⟩ := isStart_runIdOf μ (μ.val v)
  obtain ⟨hle1, hseg1, hdec1⟩ := hfwd hs
  obtain ⟨hle2, hseg2⟩ := hbwd hb_ns
  have hdiff : ∀ (d : ℕ) (hd : v.1 + d ≤ runIdOf μ v),
      μ.val ⟨v.1 + d, lt_of_le_of_lt hd h1⟩ = ⟨(μ.val v).1 - d, by omega⟩ ∧
      runIdOf μ (μ.val v) ≤ (μ.val v).1 - d := by
    intro d hd
    induction d with
    | zero =>
      refine ⟨Fin.ext (by simp), hle2⟩
    | succ d ih =>
      obtain ⟨ih_eq, ih_le⟩ := ih (by omega)
      obtain ⟨htm, _, hstep⟩ := hdec1 (v.1 + d) (by omega) (by omega)
      have hfin_d0 : (⟨v.1 + d, by omega⟩ : Fin (2 * n)) =
          ⟨v.1 + d, lt_of_le_of_lt (by omega : v.1 + d ≤ runIdOf μ v) h1⟩ := Fin.ext rfl
      have hval_d : (μ.val ⟨v.1 + d, by omega⟩).1 = (μ.val v).1 - d := by
        rw [hfin_d0]; exact congrArg Fin.val ih_eq
      have hmu_succ : μ.val ⟨v.1 + (d + 1), lt_of_le_of_lt hd h1⟩ =
          ⟨(μ.val v).1 - (d + 1), by omega⟩ := by
        have hs_d := congrArg Fin.val hstep
        have hfin_d1 : (⟨v.1 + (d + 1), lt_of_le_of_lt hd h1⟩ : Fin (2 * n)) =
            ⟨v.1 + d + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin_d1]
        apply Fin.ext
        dsimp at hs_d ⊢
        omega
      refine ⟨hmu_succ, ?_⟩
      obtain ⟨ht_d, hst_d, hp21_d⟩ := hseg1 (v.1 + d) (by omega) (by omega)
      have h21_d : isPattern21Start μ ⟨v.1 + d, ht_d⟩ := hp21_d (by omega)
      have hpos_d : 0 < (μ.val v).1 - d := by
        rw [isStart_iff, Fin.lt_def] at hst_d
        have hfin_d' : (⟨v.1 + d, ht_d⟩ : Fin (2 * n)) = ⟨v.1 + d, by omega⟩ := Fin.ext rfl
        rw [hfin_d'] at hst_d
        dsimp at hst_d
        omega
      by_contra hlt
      rw [not_le] at hlt
      have heq_run : runIdOf μ (μ.val v) = (μ.val v).1 - d := by omega
      have hfin_run : (⟨runIdOf μ (μ.val v), h2⟩ : Fin (2 * n)) = μ.val ⟨v.1 + d, ht_d⟩ := by
        apply Fin.ext
        have hfin_d' : (⟨v.1 + d, ht_d⟩ : Fin (2 * n)) = ⟨v.1 + d, by omega⟩ := Fin.ext rfl
        rw [hfin_d']
        dsimp
        omega
      have hns_run : ¬ isStart μ ⟨runIdOf μ (μ.val v), h2⟩ := fun h ↦ hb_ns (hst2.mp h)
      simp only [contractKeepPred, hns_run, ↓reduceIte] at hk2
      rw [hfin_run, μ.apply_apply] at hk2
      exact hk2 h21_d
  obtain ⟨h_eq, h_le2⟩ := hdiff (runIdOf μ v - v.1) (by omega)
  have hfin1 : (⟨v.1 + (runIdOf μ v - v.1),
      lt_of_le_of_lt (by omega : v.1 + (runIdOf μ v - v.1) ≤ runIdOf μ v) h1⟩ :
      Fin (2 * n)) = ⟨runIdOf μ v, h1⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hfin1] at h_eq
  have h_eq' : (μ.val ⟨runIdOf μ v, h1⟩).1 = (μ.val v).1 - (runIdOf μ v - v.1) :=
    congrArg Fin.val h_eq
  by_cases hlt2 : runIdOf μ (μ.val v) < (μ.val v).1 - (runIdOf μ v - v.1)
  · exfalso
    obtain ⟨ht_lt, _, h21_at⟩ :=
      hseg2 ((μ.val v).1 - (runIdOf μ v - v.1)) (le_of_lt hlt2) (by omega)
    have h21' := h21_at hlt2
    have hfin_end : (⟨(μ.val v).1 - (runIdOf μ v - v.1), ht_lt⟩ : Fin (2 * n)) =
        μ.val ⟨runIdOf μ v, h1⟩ := Fin.ext h_eq'.symm
    rw [hfin_end, μ.apply_apply] at h21'
    have hks : isStart μ ⟨runIdOf μ v, h1⟩ := hst1.mpr hs
    exact (contractKeepPred_of_isStart μ hks).mp hk1 h21'
  · exact Fin.ext (by dsimp; omega)

private theorem runIdOf_val_apply {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (v : Fin (2 * n)) :
    let h1 := (isStart_runIdOf μ v).1
    let h2 := (isStart_runIdOf μ (μ.val v)).1
    μ.val ⟨runIdOf μ v, h1⟩ = ⟨runIdOf μ (μ.val v), h2⟩ := by
  by_cases hs : isStart μ v
  · exact runIdOf_val_apply_of_isStart μ hs
  · have hbv : isStart μ (μ.val v) :=
      (isStart_apply_iff_isEnd μ v).mpr ((isEnd_iff_not_isStart μ v).mpr hs)
    have h := runIdOf_val_apply_of_isStart μ hbv
    dsimp only at h ⊢
    have hfin : (⟨runIdOf μ (μ.val (μ.val v)), (isStart_runIdOf μ (μ.val (μ.val v))).1⟩ :
        Fin (2 * n)) = ⟨runIdOf μ v, (isStart_runIdOf μ v).1⟩ :=
      Fin.ext (by dsimp; rw [μ.apply_apply])
    exact μ.apply_eq_of_apply_eq (h.trans hfin)

private theorem runIdOf_eq_iff {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (v₁ v₂ : Fin (2 * n)) :
    runIdOf μ v₁ = runIdOf μ v₂ ↔
      (isStart μ v₁ ↔ isStart μ v₂) ∧
      ((v₁ ≤ v₂ ∧ ∀ t : ℕ, v₁.1 ≤ t → t < v₂.1 →
        if isStart μ v₁ then ∃ ht : t < 2 * n, isPattern21Start μ ⟨t, ht⟩
        else ∃ ht : t + 1 < 2 * n, isPattern21Start μ (μ.val ⟨t + 1, ht⟩)) ∨
       (v₂ ≤ v₁ ∧ ∀ t : ℕ, v₂.1 ≤ t → t < v₁.1 →
        if isStart μ v₁ then ∃ ht : t < 2 * n, isPattern21Start μ ⟨t, ht⟩
        else ∃ ht : t + 1 < 2 * n, isPattern21Start μ (μ.val ⟨t + 1, ht⟩))) := by
  have hr_eq_of_le_start : ∀ u₁ u₂ : Fin (2 * n), isStart μ u₁ → u₁ ≤ u₂ → u₂.1 ≤ runIdOf μ u₁ →
      runIdOf μ u₁ = runIdOf μ u₂ := by
    intro u₁ u₂ hs₁ hle hu₂
    induction hdiff : runIdOf μ u₁ - u₁.1 using Nat.strong_induction_on generalizing u₁ with
    | _ d ih =>
      by_cases hu : u₁ = u₂
      · subst hu; rfl
      · have h21 : isPattern21Start μ u₁ := by
          obtain ⟨_, _, _, hfwd, _⟩ := isStart_runIdOf μ u₁
          obtain ⟨_, hseg, _⟩ := hfwd hs₁
          have hlt : u₁.1 < runIdOf μ u₁ :=
            lt_of_lt_of_le (Fin.lt_def.mp (lt_of_le_of_ne hle hu)) hu₂
          exact (hseg u₁.1 le_rfl (le_of_lt hlt)).2.2 hlt
        have hi1 : u₁.1 + 1 < 2 * n := ((isPattern21Start_def μ u₁).mp h21).choose
        let u₁' : Fin (2 * n) := ⟨u₁.1 + 1, hi1⟩
        have hs₁' : isStart μ u₁' := by
          rcases (isPattern21Start_def μ u₁).mp h21 with ⟨_, hlt, _⟩
          rw [isStart_iff, Fin.lt_def]; exact hlt
        have hstep : runIdOf μ u₁ = runIdOf μ u₁' := by
          conv_lhs => rw [runIdOf_eq]; simp only [hs₁, ↓reduceDIte, h21]
        rw [hstep]
        have hlt_u2 : u₁.1 < u₂.1 := Fin.lt_def.mp (lt_of_le_of_ne hle hu)
        have hu₁'_val : u₁'.1 = u₁.1 + 1 := rfl
        have hu₂' : u₂.1 ≤ runIdOf μ u₁' := hstep ▸ hu₂
        have hd' : runIdOf μ u₁' - u₁'.1 < d := by
          rw [← hdiff, hstep, hu₁'_val]; omega
        exact ih (runIdOf μ u₁' - u₁'.1) hd' u₁' hs₁'
          (Fin.le_def.mpr (by dsimp [u₁']; omega)) hu₂' rfl
  have hr_eq_of_le_end : ∀ u₁ u₂ : Fin (2 * n), ¬ isStart μ u₁ → runIdOf μ u₁ ≤ u₂.1 → u₂ ≤ u₁ →
      runIdOf μ u₁ = runIdOf μ u₂ := by
    intro u₁ u₂ hns₁ hu₂ hle
    induction hdiff : u₁.1 - runIdOf μ u₁ using Nat.strong_induction_on generalizing u₁ with
    | _ d ih =>
      by_cases hu : u₂ = u₁
      · subst hu; rfl
      · obtain ⟨hlt1, _, _, _, hbwd⟩ := isStart_runIdOf μ u₁
        obtain ⟨hle1, hseg1⟩ := hbwd hns₁
        have hlt_u : runIdOf μ u₁ < u₁.1 :=
          lt_of_le_of_lt hu₂ (Fin.lt_def.mp (lt_of_le_of_ne hle hu))
        have h21 : isPattern21Start μ (μ.val u₁) := (hseg1 u₁.1 hle1 le_rfl).2.2 hlt_u
        rcases (isPattern21Start_def μ (μ.val u₁)).mp h21 with ⟨hi1, hlt', heq'⟩
        have hv_eq : u₁.1 = (μ.val ⟨(μ.val u₁).1 + 1, hi1⟩).1 + 1 := by
          have h0 : (μ.val (μ.val u₁)).1 = u₁.1 := congrArg Fin.val (μ.apply_apply u₁)
          omega
        let u₁' : Fin (2 * n) := ⟨u₁.1 - 1, by omega⟩
        have hv'_eq : u₁' = μ.val ⟨(μ.val u₁).1 + 1, hi1⟩ := Fin.ext (by dsimp [u₁']; omega)
        have hns₁' : ¬ isStart μ u₁' := by
          rw [hv'_eq, isStart_iff, Fin.lt_def, μ.apply_apply]; dsimp; omega
        have hstep : runIdOf μ u₁ = runIdOf μ u₁' := by
          conv_lhs => rw [runIdOf_eq]
          have h21' : isPattern21Start μ (μ.val u₁) :=
            (isPattern21Start_def μ (μ.val u₁)).mpr ⟨hi1, hlt', heq'⟩
          simp only [hns₁, ↓reduceDIte, h21']; rfl
        rw [hstep]
        have hlt_u2 : u₂.1 < u₁.1 := Fin.lt_def.mp (lt_of_le_of_ne hle hu)
        have hu₁'_val : u₁'.1 = u₁.1 - 1 := rfl
        have hu₂' : runIdOf μ u₁' ≤ u₂.1 := hstep ▸ hu₂
        have hd' : u₁'.1 - runIdOf μ u₁' < d := by
          rw [← hdiff, hstep, hu₁'_val]; omega
        exact ih (u₁'.1 - runIdOf μ u₁') hd' u₁' hns₁' hu₂'
          (Fin.le_def.mpr (by dsimp [u₁']; omega)) rfl
  constructor
  · intro heq
    obtain ⟨hlt₁, hk₁, hst₁, hfwd₁, hbwd₁⟩ := isStart_runIdOf μ v₁
    obtain ⟨hlt₂, hk₂, hst₂, hfwd₂, hbwd₂⟩ := isStart_runIdOf μ v₂
    have hfin : (⟨runIdOf μ v₁, hlt₁⟩ : Fin (2 * n)) = ⟨runIdOf μ v₂, hlt₂⟩ := Fin.ext heq
    have hs12 : isStart μ v₁ ↔ isStart μ v₂ := by
      rw [← hst₁, ← hst₂, hfin]
    refine ⟨hs12, ?_⟩
    by_cases hs₁ : isStart μ v₁
    · have hs₂ : isStart μ v₂ := hs12.mp hs₁
      obtain ⟨hle₁, hseg₁, _⟩ := hfwd₁ hs₁
      obtain ⟨hle₂, hseg₂, _⟩ := hfwd₂ hs₂
      rcases le_total v₁ v₂ with h12 | h21
      · left; refine ⟨h12, fun t ht1 ht2 ↦ ?_⟩
        simp only [hs₁, ↓reduceIte]
        have ht_lt : t < runIdOf μ v₁ := by rw [heq]; exact lt_of_lt_of_le ht2 hle₂
        obtain ⟨htN, _, hp⟩ := hseg₁ t ht1 (le_of_lt ht_lt)
        exact ⟨htN, hp ht_lt⟩
      · right; refine ⟨h21, fun t ht1 ht2 ↦ ?_⟩
        simp only [hs₁, ↓reduceIte]
        have ht_lt : t < runIdOf μ v₂ := by rw [← heq]; exact lt_of_lt_of_le ht2 hle₁
        obtain ⟨htN, _, hp⟩ := hseg₂ t ht1 (le_of_lt ht_lt)
        exact ⟨htN, hp ht_lt⟩
    · have hs₂ : ¬ isStart μ v₂ := fun h ↦ hs₁ (hs12.mpr h)
      obtain ⟨hle₁, hseg₁⟩ := hbwd₁ hs₁
      obtain ⟨hle₂, hseg₂⟩ := hbwd₂ hs₂
      rcases le_total v₁ v₂ with h12 | h21
      · left; refine ⟨h12, fun t ht1 ht2 ↦ ?_⟩
        simp only [hs₁, ↓reduceIte]
        have hlt2 : runIdOf μ v₂ < t + 1 := by omega
        have ht1_le : t + 1 ≤ v₂.1 := ht2
        obtain ⟨htN, _, hp⟩ := hseg₂ (t + 1) (le_of_lt hlt2) ht1_le
        exact ⟨htN, hp hlt2⟩
      · right; refine ⟨h21, fun t ht1 ht2 ↦ ?_⟩
        simp only [hs₁, ↓reduceIte]
        have hlt1 : runIdOf μ v₁ < t + 1 := by omega
        have ht1_le : t + 1 ≤ v₁.1 := ht2
        obtain ⟨htN, _, hp⟩ := hseg₁ (t + 1) (le_of_lt hlt1) ht1_le
        exact ⟨htN, hp hlt1⟩
  · rintro ⟨hs12, ⟨h12, hseg⟩ | ⟨h21, hseg⟩⟩
    · by_cases hs₁ : isStart μ v₁
      · have hle : v₂.1 ≤ runIdOf μ v₁ := by
          by_contra hlt
          rw [not_le] at hlt
          obtain ⟨hle₁, _, _⟩ := (isStart_runIdOf μ v₁).2.2.2.1 hs₁
          have ht_le : runIdOf μ v₁ < v₂.1 := hlt
          have htmp := hseg (runIdOf μ v₁) hle₁ ht_le
          simp only [hs₁, ↓reduceIte] at htmp
          obtain ⟨htN, hp⟩ := htmp
          have hk := (isStart_runIdOf μ v₁).2.1
          have hks : isStart μ ⟨runIdOf μ v₁, htN⟩ := (isStart_runIdOf μ v₁).2.2.1.mpr hs₁
          have hfin : (⟨runIdOf μ v₁, (isStart_runIdOf μ v₁).1⟩ : Fin (2 * n)) =
              ⟨runIdOf μ v₁, htN⟩ := Fin.ext rfl
          rw [hfin] at hk
          exact (contractKeepPred_of_isStart μ hks).mp hk hp
        exact hr_eq_of_le_start v₁ v₂ hs₁ h12 hle
      · have hs₂ : ¬ isStart μ v₂ := fun h ↦ hs₁ (hs12.mpr h)
        have hle : runIdOf μ v₂ ≤ v₁.1 := by
          by_contra hlt
          rw [not_le] at hlt
          obtain ⟨hle₂, _⟩ := (isStart_runIdOf μ v₂).2.2.2.2 hs₂
          have ht_le : v₁.1 ≤ runIdOf μ v₂ - 1 := by omega
          have hlt2 : runIdOf μ v₂ - 1 < v₂.1 := by omega
          have htmp := hseg (runIdOf μ v₂ - 1) ht_le hlt2
          simp only [hs₁, ↓reduceIte] at htmp
          obtain ⟨htN, hp⟩ := htmp
          have hk := (isStart_runIdOf μ v₂).2.1
          have hns : ¬ isStart μ ⟨runIdOf μ v₂, (isStart_runIdOf μ v₂).1⟩ :=
            fun h ↦ hs₂ ((isStart_runIdOf μ v₂).2.2.1.mp h)
          have hfin : (⟨runIdOf μ v₂ - 1 + 1, htN⟩ : Fin (2 * n)) =
              ⟨runIdOf μ v₂, (isStart_runIdOf μ v₂).1⟩ := Fin.ext (by dsimp; omega)
          rw [hfin] at hp
          simp only [contractKeepPred, hns, ↓reduceIte] at hk
          exact hk hp
        exact (hr_eq_of_le_end v₂ v₁ hs₂ hle h12).symm
    · by_cases hs₁ : isStart μ v₁
      · have hs₂ : isStart μ v₂ := hs12.mp hs₁
        have hle : v₁.1 ≤ runIdOf μ v₂ := by
          by_contra hlt
          rw [not_le] at hlt
          obtain ⟨hle₂, _, _⟩ := (isStart_runIdOf μ v₂).2.2.2.1 hs₂
          have htmp := hseg (runIdOf μ v₂) hle₂ hlt
          simp only [hs₁, ↓reduceIte] at htmp
          obtain ⟨htN, hp⟩ := htmp
          have hk := (isStart_runIdOf μ v₂).2.1
          have hks : isStart μ ⟨runIdOf μ v₂, htN⟩ := (isStart_runIdOf μ v₂).2.2.1.mpr hs₂
          have hfin : (⟨runIdOf μ v₂, (isStart_runIdOf μ v₂).1⟩ : Fin (2 * n)) =
              ⟨runIdOf μ v₂, htN⟩ := Fin.ext rfl
          rw [hfin] at hk
          exact (contractKeepPred_of_isStart μ hks).mp hk hp
        exact (hr_eq_of_le_start v₂ v₁ hs₂ h21 hle).symm
      · have hle : runIdOf μ v₁ ≤ v₂.1 := by
          by_contra hlt
          rw [not_le] at hlt
          obtain ⟨hle₁, _⟩ := (isStart_runIdOf μ v₁).2.2.2.2 hs₁
          have ht_le : v₂.1 ≤ runIdOf μ v₁ - 1 := by omega
          have hlt2 : runIdOf μ v₁ - 1 < v₁.1 := by omega
          have htmp := hseg (runIdOf μ v₁ - 1) ht_le hlt2
          simp only [hs₁, ↓reduceIte] at htmp
          obtain ⟨htN, hp⟩ := htmp
          have hk := (isStart_runIdOf μ v₁).2.1
          have hns : ¬ isStart μ ⟨runIdOf μ v₁, (isStart_runIdOf μ v₁).1⟩ :=
            fun h ↦ hs₁ ((isStart_runIdOf μ v₁).2.2.1.mp h)
          have hfin : (⟨runIdOf μ v₁ - 1 + 1, htN⟩ : Fin (2 * n)) =
              ⟨runIdOf μ v₁, (isStart_runIdOf μ v₁).1⟩ := Fin.ext (by dsimp; omega)
          rw [hfin] at hp
          simp only [contractKeepPred, hns, ↓reduceIte] at hk
          exact hk hp
        exact hr_eq_of_le_end v₁ v₂ hs₁ hle h21

private theorem runIdOf_strictMono_on_keep {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    ∀ a b : {v : Fin (2 * n) // contractKeepPred μ v},
      a < b → runIdOf μ a.1 < runIdOf μ b.1 := by
  intro a b hab
  rw [runIdOf_of_keep μ a.2, runIdOf_of_keep μ b.2]
  exact hab

private theorem isPattern21Start_restrict_contract {n : ℕ}
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    let m := n - occurrenceCount μ pattern21
    let e : {v : Fin (2 * n) // contractKeepPred μ v} ≃o Fin (2 * m) :=
      (Set.orderIsoOfEq (Set.ofPred (contractKeepPred μ))
        (↑(Finset.univ.filter (contractKeepPred μ))) (by ext x; simp)).trans
        (Finset.orderIsoOfFin (Finset.univ.filter (contractKeepPred μ))
          (card_filter_contractKeepPred μ)).symm
    let βInv : Fin (2 * m) → Fin (2 * m) := fun y ↦
      e ⟨μ.val (e.symm y).1, (contractKeepPred_apply_iff μ _).mpr (e.symm y).2⟩
    ∀ hinv : Function.Involutive βInv,
    ∀ hne : ∀ y, βInv y ≠ y,
    occurrenceCount (TauCeti.PerfectMatching.ofInvolutive hinv hne) pattern21 = 0 := by
  intro m e βInv hinv hne
  rw [occurrenceCount_eq_zero_iff (by omega)]
  intro i j hij
  rcases (hasOccurrence_pattern21_iff _ i j).mp hij with ⟨_, _, hi, hi1, h0, h1⟩
  let u₀ : {v : Fin (2 * n) // contractKeepPred μ v} := e.symm ⟨i, hi⟩
  let u₁ : {v : Fin (2 * n) // contractKeepPred μ v} := e.symm ⟨i + 1, hi1⟩
  have hu_lt : u₀ < u₁ := e.symm.strictMono (Fin.lt_def.mpr (by dsimp; omega))
  have hno_between : ∀ z : Fin (2 * n), u₀.1 < z → z < u₁.1 → ¬ contractKeepPred μ z := by
    intro z hzu0 hzu1 hzk
    have hlt0 : ⟨i, hi⟩ < e ⟨z, hzk⟩ := by
      have : e u₀ < e ⟨z, hzk⟩ := e.strictMono hzu0
      rwa [e.apply_symm_apply] at this
    have hlt1 : e ⟨z, hzk⟩ < ⟨i + 1, hi1⟩ := by
      have : e ⟨z, hzk⟩ < e u₁ := e.strictMono hzu1
      rwa [e.apply_symm_apply] at this
    rw [Fin.lt_def] at hlt0 hlt1
    dsimp at hlt0 hlt1
    omega
  have hpartner_lt : (e ⟨μ.val u₁.1, (contractKeepPred_apply_iff μ _).mpr u₁.2⟩).1 <
      (e ⟨μ.val u₀.1, (contractKeepPred_apply_iff μ _).mpr u₀.2⟩).1 := by
    change (βInv ⟨i + 1, hi1⟩).1 < (βInv ⟨i, hi⟩).1
    have hβ0 : ((TauCeti.PerfectMatching.ofInvolutive hinv hne).val ⟨i, hi⟩).1 = (βInv ⟨i, hi⟩).1 :=
      congrArg Fin.val (TauCeti.PerfectMatching.ofInvolutive_apply hinv hne ⟨i, hi⟩)
    have hβ1 : ((TauCeti.PerfectMatching.ofInvolutive hinv hne).val ⟨i + 1, hi1⟩).1 =
        (βInv ⟨i + 1, hi1⟩).1 :=
      congrArg Fin.val (TauCeti.PerfectMatching.ofInvolutive_apply hinv hne ⟨i + 1, hi1⟩)
    omega
  have hpartner_eq : (e ⟨μ.val u₁.1, (contractKeepPred_apply_iff μ _).mpr u₁.2⟩).1 + 1 =
      (e ⟨μ.val u₀.1, (contractKeepPred_apply_iff μ _).mpr u₀.2⟩).1 := by
    change (βInv ⟨i + 1, hi1⟩).1 + 1 = (βInv ⟨i, hi⟩).1
    have hβ0 : ((TauCeti.PerfectMatching.ofInvolutive hinv hne).val ⟨i, hi⟩).1 = (βInv ⟨i, hi⟩).1 :=
      congrArg Fin.val (TauCeti.PerfectMatching.ofInvolutive_apply hinv hne ⟨i, hi⟩)
    have hβ1 : ((TauCeti.PerfectMatching.ofInvolutive hinv hne).val ⟨i + 1, hi1⟩).1 =
        (βInv ⟨i + 1, hi1⟩).1 :=
      congrArg Fin.val (TauCeti.PerfectMatching.ofInvolutive_apply hinv hne ⟨i + 1, hi1⟩)
    omega
  let w₁ : {v : Fin (2 * n) // contractKeepPred μ v} :=
    ⟨μ.val u₁.1, (contractKeepPred_apply_iff μ _).mpr u₁.2⟩
  let w₀ : {v : Fin (2 * n) // contractKeepPred μ v} :=
    ⟨μ.val u₀.1, (contractKeepPred_apply_iff μ _).mpr u₀.2⟩
  have hw_lt : w₁ < w₀ := e.strictMono.lt_iff_lt.mp (Fin.lt_def.mpr hpartner_lt)
  have hno_between_w : ∀ z : Fin (2 * n), w₁.1 < z → z < w₀.1 → ¬ contractKeepPred μ z := by
    intro z hzw1 hzw0 hzk
    have hlt1 : (e w₁).1 < (e ⟨z, hzk⟩).1 := Fin.lt_def.mp (e.strictMono hzw1)
    have hlt0 : (e ⟨z, hzk⟩).1 < (e w₀).1 := Fin.lt_def.mp (e.strictMono hzw0)
    have hpe : (e w₁).1 + 1 = (e w₀).1 := hpartner_eq
    omega
  have hu₁_start : isStart μ u₁.1 := by
    have hlt : i + 1 < (βInv ⟨i + 1, hi1⟩).1 := by
      have hβ1 : ((TauCeti.PerfectMatching.ofInvolutive hinv hne).val ⟨i + 1, hi1⟩).1 =
          (βInv ⟨i + 1, hi1⟩).1 :=
        congrArg Fin.val (TauCeti.PerfectMatching.ofInvolutive_apply hinv hne ⟨i + 1, hi1⟩)
      rw [← hβ1, h1]
      rcases (hasOccurrence_pattern21_iff _ i j).mp hij with ⟨hij', _⟩
      omega
    have he : e u₁ < e w₁ := by
      rw [e.apply_symm_apply]
      exact Fin.lt_def.mpr hlt
    exact (isStart_iff μ u₁.1).mpr (e.strictMono.lt_iff_lt.mp he)
  have hu₀_start : isStart μ u₀.1 := by
    have hlt : i < (βInv ⟨i, hi⟩).1 := by
      have hβ0 : ((TauCeti.PerfectMatching.ofInvolutive hinv hne).val ⟨i, hi⟩).1 =
          (βInv ⟨i, hi⟩).1 :=
        congrArg Fin.val (TauCeti.PerfectMatching.ofInvolutive_apply hinv hne ⟨i, hi⟩)
      rw [← hβ0, h0]
      rcases (hasOccurrence_pattern21_iff _ i j).mp hij with ⟨hij', _⟩
      omega
    have he : e u₀ < e w₀ := by
      rw [e.apply_symm_apply]
      exact Fin.lt_def.mpr hlt
    exact (isStart_iff μ u₀.1).mpr (e.strictMono.lt_iff_lt.mp he)
  have hw₀_end : ¬ isStart μ w₀.1 :=
    (isStart_iff_not_isEnd μ _).not.mpr
      (not_not.mpr ((isEnd_apply_iff_isStart μ u₀.1).mpr hu₀_start))
  have hw₁_end : ¬ isStart μ w₁.1 :=
    (isStart_iff_not_isEnd μ _).not.mpr
      (not_not.mpr ((isEnd_apply_iff_isStart μ u₁.1).mpr hu₁_start))
  have hgap_pos : w₁.1.1 + 1 ≤ w₀.1.1 := Fin.lt_def.mp hw_lt
  have hall_end : ∀ z : Fin (2 * n), w₁.1 < z → z < w₀.1 → ¬ isStart μ z := by
    intro z hzw1 hzw0 hzs
    obtain ⟨hltz, hk_z, hst_z, hfwd_z, _⟩ := isStart_runIdOf μ z
    obtain ⟨hle_z, hseg_z, _⟩ := hfwd_z hzs
    let z' : Fin (2 * n) := ⟨runIdOf μ z, hltz⟩
    have hz'_lt : z' < w₀.1 := by
      by_contra hge
      rw [not_lt] at hge
      have hw0_le : w₀.1.1 ≤ runIdOf μ z := Fin.le_def.mp hge
      obtain ⟨_, hw0_start, _⟩ := hseg_z w₀.1.1 (by have := Fin.lt_def.mp hzw0; omega) hw0_le
      exact hw₀_end hw0_start
    have hw1_lt_z' : w₁.1 < z' := lt_of_lt_of_le hzw1 (Fin.le_def.mpr hle_z)
    exact hno_between_w z' hw1_lt_z' hz'_lt hk_z
  have hstep_w : ∀ k : ℕ, k ≤ w₀.1.1 - w₁.1.1 - 1 →
      k ≤ u₁.1.1 ∧
      (∃ hk : u₁.1.1 - k < 2 * n,
        isStart μ ⟨u₁.1.1 - k, hk⟩ ∧
        (μ.val ⟨u₁.1.1 - k, hk⟩).1 = w₁.1.1 + k) := by
    intro k hk_le
    induction k with
    | zero =>
      refine ⟨Nat.zero_le _, u₁.1.2, hu₁_start, ?_⟩
      change (μ.val u₁.1).1 = w₁.1.1 + 0
      simp [w₁]
    | succ k ih =>
      obtain ⟨hku, hlt_k, _, heq_k⟩ := ih (by omega)
      let zk : Fin (2 * n) := ⟨w₁.1.1 + k + 1, by omega⟩
      have hzk1 : w₁.1 < zk := Fin.lt_def.mpr (by dsimp [zk]; omega)
      have hzk0 : zk < w₀.1 := Fin.lt_def.mpr (by dsimp [zk]; omega)
      have hzk_ns : ¬ isStart μ zk := hall_end zk hzk1 hzk0
      have hzk_nk : ¬ contractKeepPred μ zk := fun hc ↦ hno_between_w zk hzk1 hzk0 hc
      simp only [contractKeepPred, hzk_ns, ↓reduceIte, not_not] at hzk_nk
      rcases (isPattern21Start_def μ (μ.val zk)).mp hzk_nk with ⟨hi1', _, heq'⟩
      have hzk_val : (μ.val (μ.val zk)).1 = zk.1 := congrArg Fin.val (μ.apply_apply zk)
      have hfin_eq : μ.val ⟨(μ.val zk).1 + 1, hi1'⟩ = ⟨w₁.1.1 + k, by omega⟩ := by
        apply Fin.ext
        have hzk_1 : zk.1 = w₁.1.1 + k + 1 := rfl
        dsimp at heq' ⊢
        omega
      have hfin_k : μ.val ⟨u₁.1.1 - k, hlt_k⟩ = ⟨w₁.1.1 + k, by omega⟩ := Fin.ext heq_k
      have hinj : (⟨(μ.val zk).1 + 1, hi1'⟩ : Fin (2 * n)) = ⟨u₁.1.1 - k, hlt_k⟩ :=
        μ.val.injective (hfin_eq.trans hfin_k.symm)
      have hval_succ : (μ.val zk).1 + 1 = u₁.1.1 - k := congrArg Fin.val hinj
      have hk1_le : k + 1 ≤ u₁.1.1 := by omega
      have hlt_k1 : u₁.1.1 - (k + 1) < 2 * n := by omega
      have heq_uk1 : (⟨u₁.1.1 - (k + 1), hlt_k1⟩ : Fin (2 * n)) = μ.val zk :=
        Fin.ext (by dsimp; omega)
      have hst_uk1 : isStart μ ⟨u₁.1.1 - (k + 1), hlt_k1⟩ := by
        rw [heq_uk1, isStart_iff, Fin.lt_def, μ.apply_apply]
        have hzk_1 : zk.1 = w₁.1.1 + k + 1 := rfl
        have hlt_zk : (μ.val zk).1 < zk.1 := by omega
        exact hlt_zk
      refine ⟨hk1_le, hlt_k1, hst_uk1, ?_⟩
      rw [heq_uk1, μ.apply_apply]
      rfl
  obtain ⟨hDu, hlt_t1, hst_t1, heq_t1⟩ := hstep_w (w₀.1.1 - w₁.1.1 - 1) le_rfl
  let t₁ : Fin (2 * n) := ⟨u₁.1.1 - (w₀.1.1 - w₁.1.1 - 1), hlt_t1⟩
  have hmu_t1 : (μ.val t₁).1 = w₀.1.1 - 1 := by
    change (μ.val ⟨u₁.1.1 - (w₀.1.1 - w₁.1.1 - 1), hlt_t1⟩).1 = _
    rw [heq_t1]
    omega
  have hu0_lt_t1 : u₀.1 < t₁ := by
    by_contra hle
    rw [not_lt] at hle
    have ht1_le_u0 : t₁.1 ≤ u₀.1.1 := Fin.le_def.mp hle
    have hu0_lt_u1 : u₀.1.1 < u₁.1.1 := Fin.lt_def.mp hu_lt
    let j := u₁.1.1 - u₀.1.1
    have hj_le : j ≤ w₀.1.1 - w₁.1.1 - 1 := by dsimp [t₁, j] at ht1_le_u0 ⊢; omega
    obtain ⟨_, hlt_j, _, heq_j⟩ := hstep_w j hj_le
    have hfin_u0 : (⟨u₁.1.1 - j, hlt_j⟩ : Fin (2 * n)) = u₀.1 :=
      Fin.ext (by dsimp [j]; omega)
    rw [hfin_u0] at heq_j
    have hw0_eq : (μ.val u₀.1).1 = w₀.1.1 := rfl
    have hj_eq' : w₁.1.1 + j = w₀.1.1 := heq_j.symm.trans hw0_eq
    omega
  have hu0_succ_lt_t1 : u₀.1.1 + 1 < t₁.1 := by
    by_contra hle
    rw [not_lt] at hle
    have hu0_succ_eq : u₀.1.1 + 1 = t₁.1 := by have := Fin.lt_def.mp hu0_lt_t1; omega
    have hu0_succ_lt : u₀.1.1 + 1 < 2 * n := by rw [hu0_succ_eq]; exact t₁.2
    have hu0_21 : isPattern21Start μ u₀.1 := by
      rw [isPattern21Start_def]
      refine ⟨hu0_succ_lt, ?_, ?_⟩
      · have hfin : (⟨u₀.1.1 + 1, hu0_succ_lt⟩ : Fin (2 * n)) = t₁ := Fin.ext hu0_succ_eq
        rw [hfin]
        have hlt_t : t₁.1 < (μ.val t₁).1 := Fin.lt_def.mp ((isStart_iff μ t₁).mp hst_t1)
        omega
      · have hfin : (⟨u₀.1.1 + 1, hu0_succ_lt⟩ : Fin (2 * n)) = t₁ := Fin.ext hu0_succ_eq
        rw [hfin, hmu_t1]
        change w₀.1.1 = (w₀.1.1 - 1) + 1
        omega
    exact (contractKeepPred_of_isStart μ hu₀_start).mp u₀.2 hu0_21
  let z : Fin (2 * n) := ⟨t₁.1 - 1, by omega⟩
  have hzu0 : u₀.1 < z := Fin.lt_def.mpr (by dsimp [z]; omega)
  have ht1_le_u1 : t₁.1 ≤ u₁.1.1 := by dsimp [t₁]; exact Nat.sub_le _ _
  have hzu1 : z < u₁.1 := Fin.lt_def.mpr (by dsimp [z]; omega)
  have hz_nk : ¬ contractKeepPred μ z := fun hc ↦ hno_between z hzu0 hzu1 hc
  have hz_ns : ¬ isStart μ z := by
    intro hzs
    have hz21 : isPattern21Start μ z :=
      not_not.mp ((contractKeepPred_of_isStart μ hzs).not.mp hz_nk)
    rcases (isPattern21Start_def μ z).mp hz21 with ⟨hi1', _, heq'⟩
    have hfin_z1 : (⟨z.1 + 1, hi1'⟩ : Fin (2 * n)) = t₁ := Fin.ext (by dsimp [z]; omega)
    rw [hfin_z1, hmu_t1] at heq'
    have hmu_eq : μ.val z = μ.val u₀.1 := Fin.ext (by change (μ.val z).1 = w₀.1.1; omega)
    have heq_zu0 := μ.val.injective hmu_eq
    exact ne_of_gt hzu0 heq_zu0
  simp only [contractKeepPred, hz_ns, ↓reduceIte, not_not] at hz_nk
  obtain ⟨hlt_z, hk_z, _, _, hbwd_z⟩ := isStart_runIdOf μ z
  obtain ⟨hle_z, hseg_z⟩ := hbwd_z hz_ns
  let z_end : Fin (2 * n) := ⟨runIdOf μ z, hlt_z⟩
  have hu0_lt_zend : u₀.1 < z_end := by
    by_contra hle
    rw [not_lt] at hle
    have hu0_ge : z_end.1 ≤ u₀.1.1 := Fin.le_def.mp hle
    have hu0_le : u₀.1.1 ≤ z.1 := Fin.le_def.mp (le_of_lt hzu0)
    obtain ⟨htN, hu0_ns, _⟩ := hseg_z u₀.1.1 hu0_ge hu0_le
    have hfin : (⟨u₀.1.1, htN⟩ : Fin (2 * n)) = u₀.1 := Fin.ext rfl
    rw [hfin] at hu0_ns
    exact hu0_ns hu₀_start
  have hzend_lt_u1 : z_end < u₁.1 := lt_of_le_of_lt (Fin.le_def.mpr hle_z) hzu1
  exact hno_between z_end hu0_lt_zend hzend_lt_u1 hk_z

private theorem filter_runIdOf_eq_interval {n : ℕ}
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) {u : Fin (2 * n)}
    (hku : contractKeepPred μ u) (hsu : isStart μ u) :
    ∃ v₀ : Fin (2 * n), v₀ ≤ u ∧
      (∀ t : Fin (2 * n), runIdOf μ t = u.1 ↔ v₀.1 ≤ t.1 ∧ t.1 ≤ u.1) ∧
      (∀ d : ℕ, d ≤ u.1 - v₀.1 →
        ∃ hd : u.1 - d < 2 * n, ∃ hmd : (μ.val u).1 + d < 2 * n,
          μ.val ⟨u.1 - d, hd⟩ = ⟨(μ.val u).1 + d, hmd⟩) := by
  let S := Finset.univ.filter fun t : Fin (2 * n) ↦ runIdOf μ t = u.1
  have hu_mem : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, runIdOf_of_keep μ hku⟩
  have hne : S.Nonempty := ⟨u, hu_mem⟩
  let v₀ := S.min' hne
  have hv₀_mem : v₀ ∈ S := Finset.min'_mem S hne
  have hv₀_run : runIdOf μ v₀ = u.1 := (Finset.mem_filter.mp hv₀_mem).2
  have hv₀_spec := isStart_runIdOf μ v₀
  have hv₀_start : isStart μ v₀ := by
    have hfin : (⟨runIdOf μ v₀, hv₀_spec.1⟩ : Fin (2 * n)) = u := Fin.ext hv₀_run
    rw [← hv₀_spec.2.2.1, hfin]
    exact hsu
  obtain ⟨hv₀_le, hv₀_seg, _⟩ := hv₀_spec.2.2.2.1 hv₀_start
  have hv₀_le_u : v₀ ≤ u := Fin.le_def.mpr (hv₀_run ▸ hv₀_le)
  have hiff : ∀ t : Fin (2 * n), runIdOf μ t = u.1 ↔ v₀.1 ≤ t.1 ∧ t.1 ≤ u.1 := by
    intro t
    constructor
    · intro ht
      have ht_mem : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
      have hmin := Fin.le_def.mp (Finset.min'_le S t ht_mem)
      have ht_spec := isStart_runIdOf μ t
      have ht_start : isStart μ t := by
        have hfin : (⟨runIdOf μ t, ht_spec.1⟩ : Fin (2 * n)) = u := Fin.ext ht
        rw [← ht_spec.2.2.1, hfin]
        exact hsu
      exact ⟨hmin, ht ▸ (ht_spec.2.2.2.1 ht_start).1⟩
    · rintro ⟨ht1, ht2⟩
      have hle_t : v₀ ≤ t := Fin.le_def.mpr ht1
      have hr : runIdOf μ v₀ = runIdOf μ t := by
        rw [runIdOf_eq_iff]
        refine ⟨⟨fun _ ↦ (hv₀_seg t.1 ht1 (hv₀_run ▸ ht2)).2.1, fun _ ↦ hv₀_start⟩,
          Or.inl ⟨hle_t, fun s hs1 hs2 ↦ ?_⟩⟩
        simp only [hv₀_start, ↓reduceIte]
        have hs_lt : s < runIdOf μ v₀ := by omega
        obtain ⟨hsN, _, h21⟩ := hv₀_seg s hs1 (le_of_lt hs_lt)
        exact ⟨hsN, h21 hs_lt⟩
      rw [← hr, hv₀_run]
  refine ⟨v₀, hv₀_le_u, hiff, ?_⟩
  have hval_v0 : ∀ k : ℕ, v₀.1 + k ≤ u.1 →
      ∃ hk : v₀.1 + k < 2 * n, ∃ hmk : k ≤ (μ.val v₀).1,
        μ.val ⟨v₀.1 + k, hk⟩ = ⟨(μ.val v₀).1 - k, by omega⟩ := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨v₀.2, Nat.zero_le _, Fin.ext (by simp)⟩
    | succ k ih =>
      obtain ⟨hk', hmk', ih_eq⟩ := ih (by omega)
      have hlt_u : v₀.1 + k < runIdOf μ v₀ := by omega
      obtain ⟨hsN, hst_s, h21_f⟩ := hv₀_seg (v₀.1 + k) (by omega) (by omega)
      have h21_k : isPattern21Start μ ⟨v₀.1 + k, hsN⟩ := h21_f hlt_u
      rcases (isPattern21Start_def μ ⟨v₀.1 + k, hsN⟩).mp h21_k with ⟨hi1', hlt', heq'⟩
      have hfin_k : (⟨v₀.1 + k, hsN⟩ : Fin (2 * n)) = ⟨v₀.1 + k, hk'⟩ := Fin.ext rfl
      have hfin_k1 : (⟨(⟨v₀.1 + k, hsN⟩ : Fin (2 * n)).1 + 1, hi1'⟩ : Fin (2 * n)) =
          ⟨v₀.1 + (k + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      have heq_0 : (μ.val ⟨v₀.1 + k, hk'⟩).1 =
          (μ.val ⟨(⟨v₀.1 + k, hsN⟩ : Fin (2 * n)).1 + 1, hi1'⟩).1 + 1 := by
        simpa only [hfin_k] using heq'
      rw [ih_eq] at heq_0
      have heq' := heq_0
      have hle_1 : 1 ≤ (μ.val v₀).1 - k := by dsimp at heq'; omega
      refine ⟨by omega, by omega, ?_⟩
      apply Fin.ext
      rw [← hfin_k1]
      dsimp at heq' ⊢
      omega
  obtain ⟨huN, hmu_le, heq_u⟩ := hval_v0 (u.1 - v₀.1) (by omega)
  have hfin_u : (⟨v₀.1 + (u.1 - v₀.1), huN⟩ : Fin (2 * n)) = u :=
    Fin.ext (by dsimp; omega)
  rw [hfin_u] at heq_u
  have hmu_val : (μ.val u).1 = (μ.val v₀).1 - (u.1 - v₀.1) := congrArg Fin.val heq_u
  intro d hd
  let k := (u.1 - v₀.1) - d
  obtain ⟨hk', hmk', heq_k⟩ := hval_v0 k (by dsimp [k]; omega)
  have hd_eq : u.1 - d = v₀.1 + k := by dsimp [k]; omega
  have hmd_eq : (μ.val u).1 + d = (μ.val v₀).1 - k := by
    dsimp [k]; rw [hmu_val]; omega
  have hmd_lt : (μ.val u).1 + d < 2 * n := by rw [hmd_eq]; omega
  refine ⟨by omega, hmd_lt, ?_⟩
  have hfin_d : (⟨u.1 - d, by omega⟩ : Fin (2 * n)) = ⟨v₀.1 + k, hk'⟩ := Fin.ext hd_eq
  rw [hfin_d, heq_k]
  exact Fin.ext hmd_eq.symm

private theorem filter_runIdOf_apply_eq {n : ℕ}
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) {u : Fin (2 * n)} :
    (Finset.univ.filter fun t : Fin (2 * n) ↦ runIdOf μ t = (μ.val u).1).card =
      (Finset.univ.filter fun t : Fin (2 * n) ↦ runIdOf μ t = u.1).card := by
  refine Finset.card_bij (fun t _ ↦ μ.val t) ?_ ?_ ?_
  · intro t ht
    have hrt : runIdOf μ t = (μ.val u).1 := (Finset.mem_filter.mp ht).2
    have hval := runIdOf_val_apply μ t
    dsimp only at hval
    have hfin : (⟨runIdOf μ t, (isStart_runIdOf μ t).1⟩ : Fin (2 * n)) = μ.val u := Fin.ext hrt
    rw [hfin, μ.apply_apply] at hval
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Fin.val hval.symm⟩
  · intro a _ b _ h; exact μ.val.injective h
  · intro s hs
    have hrs : runIdOf μ s = u.1 := (Finset.mem_filter.mp hs).2
    have hval := runIdOf_val_apply μ s
    dsimp only at hval
    have hfin : (⟨runIdOf μ s, (isStart_runIdOf μ s).1⟩ : Fin (2 * n)) = u := Fin.ext hrs
    rw [hfin] at hval
    exact ⟨μ.val s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Fin.val hval.symm⟩,
      μ.apply_apply s⟩

private theorem strictMono_fin_eq_finCongr {a b : ℕ} (h : a = b) (f : Fin a → Fin b)
    (hf : StrictMono f) : ∀ i : Fin a, (f i).1 = i.1 := by
  subst h
  have hge : ∀ i : Fin a, i.1 ≤ (f i).1 := by
    intro i
    induction hi : i.1 generalizing i with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk : k < a := by omega
      have hlt : (⟨k, hk⟩ : Fin a) < i := Fin.lt_def.mpr (by dsimp; omega)
      have ih' := ih ⟨k, hk⟩ rfl
      have hflt := Fin.lt_def.mp (hf hlt)
      omega
  have hle : ∀ i : Fin a, (f i).1 ≤ i.1 := by
    intro i
    induction hd : a - 1 - i.1 generalizing i with
    | zero =>
      have h2 := (f i).2
      omega
    | succ d ih =>
      have hi1 : i.1 + 1 < a := by omega
      have hlt : i < ⟨i.1 + 1, hi1⟩ := Fin.lt_def.mpr (by dsimp; omega)
      have ih' : (f ⟨i.1 + 1, hi1⟩).1 ≤ i.1 + 1 := ih ⟨i.1 + 1, hi1⟩ (by dsimp; omega)
      have hflt : (f i).1 < (f ⟨i.1 + 1, hi1⟩).1 := Fin.lt_def.mp (hf hlt)
      omega
  intro i
  exact le_antisymm (hle i) (hge i)

private theorem card_fin_lt_eq {N : ℕ} (i : Fin N) :
    (Finset.univ.filter fun j : Fin N ↦ j < i).card = i.1 := by
  refine (Finset.card_bij (t := Finset.range i.1) (fun j _ ↦ j.1)
    (fun _ hj ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hj).2))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp hk)⟩,
      rfl⟩)).trans (Finset.card_range i.1)

/-- Surjectivity of `expandMatching`: every matching `μ` of size `n` is obtained by expanding a
`pattern21`-avoiding matching `β` of size `m ≤ n` with weights `w` satisfying `m + ∑ w = n`. -/
theorem expandMatching_surj {n : ℕ}
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    ∃ m ≤ n, ∃ β : TauCeti.PerfectMatching (Fin (2 * m)),
      occurrenceCount β pattern21 = 0 ∧
      ∃ w : Fin m → ℕ, ∃ hmn : m + totalExtra w = n,
        TauCeti.PerfectMatching.congr (finCongr (congrArg (2 * ·) hmn))
          (expandMatching β w) = μ := by
  let m := n - occurrenceCount μ pattern21
  have hm_le : m ≤ n := Nat.sub_le _ _
  let eKeep' : {v : Fin (2 * n) // contractKeepPred μ v} ≃o Fin (2 * m) :=
    (Set.orderIsoOfEq (Set.ofPred (contractKeepPred μ))
      (↑(Finset.univ.filter (contractKeepPred μ))) (by ext x; simp)).trans
      (Finset.orderIsoOfFin (Finset.univ.filter (contractKeepPred μ))
        (card_filter_contractKeepPred μ)).symm
  let βInv : Fin (2 * m) → Fin (2 * m) := fun y ↦
    eKeep' ⟨μ.val (eKeep'.symm y).1, (contractKeepPred_apply_iff μ _).mpr (eKeep'.symm y).2⟩
  have hβ_inv : Function.Involutive βInv := fun y ↦ by
    dsimp only [βInv]
    rw [eKeep'.symm_apply_apply]
    have hsub : (⟨μ.val (μ.val (eKeep'.symm y).1),
        (contractKeepPred_apply_iff μ _).mpr
          ((contractKeepPred_apply_iff μ _).mpr (eKeep'.symm y).2)⟩ :
        {v : Fin (2 * n) // contractKeepPred μ v}) = eKeep'.symm y :=
      Subtype.ext (μ.apply_apply _)
    rw [hsub, eKeep'.apply_symm_apply]
  have hβ_ne : ∀ y, βInv y ≠ y := fun y h ↦ by
    have h1 := congrArg eKeep'.symm h
    rw [eKeep'.symm_apply_apply] at h1
    exact μ.apply_ne _ (congrArg Subtype.val h1)
  let β : TauCeti.PerfectMatching (Fin (2 * m)) :=
    TauCeti.PerfectMatching.ofInvolutive hβ_inv hβ_ne
  have hβ_no21 : occurrenceCount β pattern21 = 0 :=
    isPattern21Start_restrict_contract μ hβ_inv hβ_ne
  let blockCard : Fin (2 * m) → ℕ := fun y ↦
    (Finset.univ.filter fun t : Fin (2 * n) ↦ runIdOf μ t = (eKeep'.symm y).1.1).card
  let w : Fin m → ℕ := fun r ↦ blockCard (startOrderIso β r).1 - 1
  have hβ_val : ∀ y, β.val y = βInv y := fun y ↦ TauCeti.PerfectMatching.ofInvolutive_apply _ _ y
  have hkeep_eq_block : ∀ y : Fin (2 * m), blockCard (β.val y) = blockCard y := fun y ↦ by
    dsimp only [blockCard]
    rw [hβ_val y]
    dsimp only [βInv]
    rw [eKeep'.symm_apply_apply]
    exact filter_runIdOf_apply_eq μ
  have hwt_eq : ∀ y : Fin (2 * m), vertexWeight β w y = blockCard y := fun y ↦ by
    have hpos : 0 < blockCard y := by
      rw [Finset.card_pos]
      exact ⟨(eKeep'.symm y).1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, runIdOf_of_keep μ (eKeep'.symm y).2⟩⟩
    by_cases hy : isStart β y
    · rw [vertexWeight_of_isStart β w hy]
      dsimp only [w]
      have hstart_eq : (startOrderIso β (arcIndexOfStart β y hy)).1 = y :=
        startOrderIso_arcIndex β y hy
      rw [hstart_eq]
      omega
    · have hby : isStart β (β.val y) :=
        (isStart_apply_iff_isEnd β y).mpr ((isEnd_iff_not_isStart β y).mpr hy)
      rw [← vertexWeight_apply β w y, vertexWeight_of_isStart β w hby]
      dsimp only [w]
      have hstart_eq : (startOrderIso β (arcIndexOfStart β (β.val y) hby)).1 = β.val y :=
        startOrderIso_arcIndex β (β.val y) hby
      rw [hstart_eq, hkeep_eq_block y]
      omega
  have hsum_block : ∑ y : Fin (2 * m), blockCard y = 2 * n := by
    have huniv : Finset.univ.biUnion
        (fun y : Fin (2 * m) ↦ Finset.univ.filter fun t : Fin (2 * n) ↦
          runIdOf μ t = (eKeep'.symm y).1.1) = Finset.univ := by
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      obtain ⟨hlt, hk, _⟩ := isStart_runIdOf μ t
      refine ⟨eKeep' ⟨⟨runIdOf μ t, hlt⟩, hk⟩, ?_⟩
      rw [eKeep'.symm_apply_apply]
    have hdisj : ((Finset.univ : Finset (Fin (2 * m))) : Set (Fin (2 * m))).PairwiseDisjoint
        (fun y ↦ Finset.univ.filter fun t : Fin (2 * n) ↦ runIdOf μ t = (eKeep'.symm y).1.1) := by
      intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      intro t _ h1 h2
      have heq12 : (eKeep'.symm y₁).1.1 = (eKeep'.symm y₂).1.1 := h1.symm.trans h2
      exact hne (eKeep'.symm.injective (Subtype.ext (Fin.ext heq12)))
    have hcard_bi : ∑ y : Fin (2 * m), (Finset.univ.filter fun t : Fin (2 * n) ↦
        runIdOf μ t = (eKeep'.symm y).1.1).card =
        (Finset.univ : Finset (Fin (2 * n))).card := by
      rw [← Finset.card_biUnion (fun y₁ hy₁ y₂ hy₂ hne ↦ hdisj hy₁ hy₂ hne), huniv]
    simpa [blockCard, Finset.card_univ, Fintype.card_fin] using hcard_bi
  have hmn : m + totalExtra w = n := by
    have htot := sum_vertexWeight β w
    have hsum_wt : ∑ y : Fin (2 * m), vertexWeight β w y = 2 * n := by
      rw [Finset.sum_congr rfl fun y _ ↦ hwt_eq y, hsum_block]
    omega
  have hpart : ∀ (y₁ y₂ : Fin (2 * m)) (t₁ t₂ : Fin (2 * n)),
      y₁ < y₂ → runIdOf μ t₁ = (eKeep'.symm y₁).1.1 → runIdOf μ t₂ = (eKeep'.symm y₂).1.1 →
      t₁ < t₂ := by
    intro y₁ y₂ t₁ t₂ hy12 ht1 ht2
    let u₁ := (eKeep'.symm y₁).1
    let u₂ := (eKeep'.symm y₂).1
    have hu12 : u₁ < u₂ := eKeep'.symm.strictMono hy12
    have hk₁ : contractKeepPred μ u₁ := (eKeep'.symm y₁).2
    have hk₂ : contractKeepPred μ u₂ := (eKeep'.symm y₂).2
    obtain ⟨hlt₁, _, hst₁, hfwd₁, hbwd₁⟩ := isStart_runIdOf μ t₁
    obtain ⟨hlt₂, _, hst₂, hfwd₂, hbwd₂⟩ := isStart_runIdOf μ t₂
    have hfin₁ : (⟨runIdOf μ t₁, hlt₁⟩ : Fin (2 * n)) = u₁ := Fin.ext ht1
    have hfin₂ : (⟨runIdOf μ t₂, hlt₂⟩ : Fin (2 * n)) = u₂ := Fin.ext ht2
    have hst_u1 : isStart μ t₁ ↔ isStart μ u₁ := (hfin₁ ▸ hst₁).symm
    have hst_u2 : isStart μ t₂ ↔ isStart μ u₂ := (hfin₂ ▸ hst₂).symm
    by_cases hs1 : isStart μ t₁ <;> by_cases hs2 : isStart μ t₂
    · obtain ⟨hle₁, _, _⟩ := hfwd₁ hs1
      obtain ⟨_, hseg₂, _⟩ := hfwd₂ hs2
      by_contra hle
      rw [not_lt] at hle
      have ht2_le_u1 : t₂.1 ≤ u₁.1 := le_trans (Fin.le_def.mp hle) (ht1 ▸ hle₁)
      have hu1_lt_u2 : u₁.1 < runIdOf μ t₂ := ht2 ▸ Fin.lt_def.mp hu12
      obtain ⟨hu1N, _, h21_u1⟩ := hseg₂ u₁.1 ht2_le_u1 (le_of_lt hu1_lt_u2)
      have hfin' : (⟨u₁.1, hu1N⟩ : Fin (2 * n)) = u₁ := Fin.ext rfl
      rw [hfin'] at h21_u1
      exact (contractKeepPred_of_isStart μ (hst_u1.mp hs1)).mp hk₁ (h21_u1 hu1_lt_u2)
    · obtain ⟨hle₁, _, _⟩ := hfwd₁ hs1
      obtain ⟨hle₂, _⟩ := hbwd₂ hs2
      exact Fin.lt_def.mpr (lt_of_le_of_lt (ht1 ▸ hle₁)
        (lt_of_lt_of_le (Fin.lt_def.mp hu12) (ht2 ▸ hle₂)))
    · obtain ⟨_, hseg₁⟩ := hbwd₁ hs1
      obtain ⟨_, hseg₂, _⟩ := hfwd₂ hs2
      by_contra hle
      rw [not_lt] at hle
      have hle' : t₂.1 ≤ t₁.1 := Fin.le_def.mp hle
      by_cases htu : t₂ ≤ u₁
      · have hu1_lt : u₁.1 < runIdOf μ t₂ := ht2 ▸ Fin.lt_def.mp hu12
        obtain ⟨hu1N, hu1_st, _⟩ := hseg₂ u₁.1 (Fin.le_def.mp htu) (le_of_lt hu1_lt)
        have hfin' : (⟨u₁.1, hu1N⟩ : Fin (2 * n)) = u₁ := Fin.ext rfl
        rw [hfin'] at hu1_st
        exact hs1 (hst_u1.mpr hu1_st)
      · rw [not_le] at htu
        have hlt_u1 : runIdOf μ t₁ < t₂.1 := ht1 ▸ Fin.lt_def.mp htu
        obtain ⟨ht2N, ht2_ns, _⟩ := hseg₁ t₂.1 (le_of_lt hlt_u1) hle'
        have hfin' : (⟨t₂.1, ht2N⟩ : Fin (2 * n)) = t₂ := Fin.ext rfl
        rw [hfin'] at ht2_ns
        exact ht2_ns hs2
    · obtain ⟨_, hseg₁⟩ := hbwd₁ hs1
      obtain ⟨hle₂, _⟩ := hbwd₂ hs2
      by_contra hle
      rw [not_lt] at hle
      have hu2_le_t1 : u₂.1 ≤ t₁.1 := le_trans (ht2 ▸ hle₂) (Fin.le_def.mp hle)
      have hu1_lt_u2 : runIdOf μ t₁ < u₂.1 := ht1 ▸ Fin.lt_def.mp hu12
      obtain ⟨hu2N, hu2_ns, h21_u2⟩ := hseg₁ u₂.1 (le_of_lt hu1_lt_u2) hu2_le_t1
      have hfin' : (⟨u₂.1, hu2N⟩ : Fin (2 * n)) = u₂ := Fin.ext rfl
      rw [hfin'] at hu2_ns h21_u2
      simp only [contractKeepPred, hu2_ns, ↓reduceIte] at hk₂
      exact hk₂ (h21_u2 hu1_lt_u2)
  let blockIso : ∀ y : Fin (2 * m), Fin (vertexWeight β w y) ≃o
      {t : Fin (2 * n) // runIdOf μ t = (eKeep'.symm y).1.1} := fun y ↦
    (Finset.orderIsoOfFin
      (Finset.univ.filter fun t : Fin (2 * n) ↦ runIdOf μ t = (eKeep'.symm y).1.1)
      (hwt_eq y).symm).trans
      (Set.orderIsoOfEq
        (↑(Finset.univ.filter fun t : Fin (2 * n) ↦ runIdOf μ t = (eKeep'.symm y).1.1))
        (Set.ofPred fun t : Fin (2 * n) ↦ runIdOf μ t = (eKeep'.symm y).1.1)
        (by ext t; simp))
  let g : ((y : Fin (2 * m)) × Fin (vertexWeight β w y)) → Fin (2 * n) :=
    fun p ↦ (blockIso p.1 p.2).1
  have hg_lt : ∀ a b : (y : Fin (2 * m)) × Fin (vertexWeight β w y),
      expandFinEquiv β w a < expandFinEquiv β w b → g a < g b := by
    intro a b hab
    rw [expandFinEquiv_lt_iff] at hab
    rcases hab with hy | ⟨hyeq, hk⟩
    · exact hpart a.1 b.1 (g a) (g b) hy (blockIso a.1 a.2).2 (blockIso b.1 b.2).2
    · cases a with | mk ya ka =>
      cases b with | mk yb kb =>
      dsimp only at hyeq hk
      subst hyeq
      have hlt_fin : ka < kb := Fin.lt_def.mpr hk
      exact (blockIso ya).strictMono hlt_fin
  let Φ : Fin (2 * (m + totalExtra w)) → Fin (2 * n) :=
    fun i ↦ g ((expandFinEquiv β w).symm i)
  have hΦ_mono : StrictMono Φ := by
    intro i j hij
    refine hg_lt _ _ ?_
    simpa only [Equiv.apply_symm_apply] using hij
  have hΦ_eq : ∀ i : Fin (2 * (m + totalExtra w)),
      Φ i = finCongr (congrArg (2 * ·) hmn) i := by
    intro i
    apply Fin.ext
    rw [finCongr_apply, Fin.val_cast]
    exact strictMono_fin_eq_finCongr (congrArg (2 * ·) hmn) Φ hΦ_mono i
  have hg_eq : ∀ p : (y : Fin (2 * m)) × Fin (vertexWeight β w y),
      g p = finCongr (congrArg (2 * ·) hmn) (expandFinEquiv β w p) := by
    intro p
    have h := hΦ_eq (expandFinEquiv β w p)
    dsimp only [Φ] at h
    rwa [Equiv.symm_apply_apply] at h
  have hby : ∀ y : Fin (2 * m), isStart β y → ∀ u : Fin (2 * n), u = (eKeep'.symm y).1 →
      isStart μ u → ∀ (d : ℕ) (hd : d < vertexWeight β w y),
        (blockIso y ⟨vertexWeight β w y - 1 - d, by omega⟩).1 = ⟨u.1 - d, by omega⟩ ∧
        (μ.val (blockIso y ⟨vertexWeight β w y - 1 - d, by omega⟩).1).1 =
          (μ.val u).1 + d := by
    intro y _ u hu hsu d hd
    obtain ⟨v₀, hv₀_le, hv₀_iff, hv₀_dec⟩ :=
      filter_runIdOf_eq_interval μ (hu ▸ (eKeep'.symm y).2) hsu
    have hcard_eq : vertexWeight β w y = u.1 - v₀.1 + 1 := by
      rw [hwt_eq y]
      dsimp only [blockCard]
      have hfilt_eq : (Finset.univ.filter fun t : Fin (2 * n) ↦
          runIdOf μ t = (eKeep'.symm y).1.1) =
          Finset.univ.filter fun t : Fin (2 * n) ↦ v₀.1 ≤ t.1 ∧ t.1 ≤ u.1 := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [← hu]; exact hv₀_iff t
      rw [hfilt_eq]
      refine (Finset.card_bij (t := Finset.Icc v₀.1 u.1) (fun t _ ↦ t.1)
        (fun t ht ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp ht).2)
        (fun _ _ _ _ hab ↦ Fin.ext hab)
        (fun a ha ↦ ⟨⟨a, by have := (Finset.mem_Icc.mp ha).2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp ha⟩, rfl⟩)).trans ?_
      rw [Nat.card_Icc]
      have hle := Fin.le_def.mp hv₀_le
      omega
    have hlt_u : u.1 - d < 2 * n := by omega
    have hidx_bij : ∀ t : Fin (2 * n),
        runIdOf μ t = (eKeep'.symm y).1.1 ↔ v₀.1 ≤ t.1 ∧ t.1 ≤ u.1 := by
      intro t; rw [← hu]; exact hv₀_iff t
    have hpos_val : (blockIso y ⟨vertexWeight β w y - 1 - d, by omega⟩).1.1 = u.1 - d := by
      let i₀ : Fin (vertexWeight β w y) := ⟨vertexWeight β w y - 1 - d, by omega⟩
      let t₀ : {t : Fin (2 * n) // runIdOf μ t = (eKeep'.symm y).1.1} :=
        ⟨⟨u.1 - d, hlt_u⟩, (hidx_bij ⟨u.1 - d, hlt_u⟩).mpr (by dsimp; omega)⟩
      have hcard_i : (Finset.univ.filter fun j : Fin (vertexWeight β w y) ↦ j < i₀).card =
          (Finset.univ.filter fun s : {t : Fin (2 * n) // runIdOf μ t = (eKeep'.symm y).1.1} ↦
            s < blockIso y i₀).card := by
        refine Finset.card_bij (fun j _ ↦ blockIso y j) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact (blockIso y).strictMono hj
        · intro _ _ _ _ h; exact (blockIso y).injective h
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          refine ⟨(blockIso y).symm s, ?_, (blockIso y).apply_symm_apply s⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (blockIso y).strictMono.lt_iff_lt.mp
            (by rw [(blockIso y).apply_symm_apply]; exact hs)
      have hcard_t : (Finset.univ.filter fun s :
            {t : Fin (2 * n) // runIdOf μ t = (eKeep'.symm y).1.1} ↦ s < t₀).card =
          u.1 - d - v₀.1 := by
        refine (Finset.card_bij (t := Finset.Ico v₀.1 (u.1 - d)) (fun s _ ↦ s.1.1) ?_ ?_ ?_).trans
          (Nat.card_Ico _ _)
        · intro s hs
          have hs1 := (hidx_bij s.1).mp s.2
          have hs2 := Fin.lt_def.mp ((Subtype.mk_lt_mk).mp (Finset.mem_filter.mp hs).2)
          exact Finset.mem_Ico.mpr ⟨hs1.1, hs2⟩
        · intro _ _ _ _ hab; exact Subtype.ext (Fin.ext hab)
        · intro a ha
          have ha1 := (Finset.mem_Ico.mp ha).1
          have ha2 := (Finset.mem_Ico.mp ha).2
          have ha2' : a < u.1 - d := ha2
          have hu2n : u.1 < 2 * n := u.2
          have ha_lt : a < 2 * n := by omega
          refine ⟨⟨⟨a, ha_lt⟩, (hidx_bij ⟨a, ha_lt⟩).mpr
            ⟨ha1, Nat.le_of_lt (lt_of_lt_of_le ha2' (Nat.sub_le _ _))⟩⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Subtype.mk_lt_mk.mpr (Fin.lt_def.mpr ha2)
      have hlt_eq : (Finset.univ.filter fun s :
            {t : Fin (2 * n) // runIdOf μ t = (eKeep'.symm y).1.1} ↦ s < blockIso y i₀).card =
          (Finset.univ.filter fun s :
            {t : Fin (2 * n) // runIdOf μ t = (eKeep'.symm y).1.1} ↦ s < t₀).card := by
        rw [← hcard_i, card_fin_lt_eq i₀, hcard_t]
        dsimp only [i₀]
        omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : (Finset.univ.filter fun s :
            {t : Fin (2 * n) // runIdOf μ t = (eKeep'.symm y).1.1} ↦ s < blockIso y i₀) ⊂
            (Finset.univ.filter fun s :
            {t : Fin (2 * n) // runIdOf μ t = (eKeep'.symm y).1.1} ↦ s < t₀) := by
          refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨blockIso y i₀, ?_, ?_⟩
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            exact lt_trans hs (Subtype.mk_lt_mk.mpr (Fin.lt_def.mpr hlt))
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact Subtype.mk_lt_mk.mpr (Fin.lt_def.mpr hlt)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
        have := Finset.card_lt_card hsub
        omega
      · have hsub : (Finset.univ.filter fun s :
            {t : Fin (2 * n) // runIdOf μ t = (eKeep'.symm y).1.1} ↦ s < t₀) ⊂
            (Finset.univ.filter fun s :
            {t : Fin (2 * n) // runIdOf μ t = (eKeep'.symm y).1.1} ↦ s < blockIso y i₀) := by
          refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨t₀, ?_, ?_⟩
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            exact lt_trans hs (Subtype.mk_lt_mk.mpr (Fin.lt_def.mpr hgt))
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact Subtype.mk_lt_mk.mpr (Fin.lt_def.mpr hgt)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
        have := Finset.card_lt_card hsub
        omega
    refine ⟨Fin.ext hpos_val, ?_⟩
    obtain ⟨hd', _, heq_d⟩ := hv₀_dec d (by omega)
    have hfin_b : (blockIso y ⟨vertexWeight β w y - 1 - d, by omega⟩).1 = ⟨u.1 - d, hd'⟩ :=
      Fin.ext hpos_val
    rw [hfin_b, heq_d]
  have hext_eq : ∀ y : Fin (2 * m), isStart β y →
      ∀ k : Fin (vertexWeight β w y),
        μ.val (g ⟨y, k⟩) = g (expandSigmaInv β w ⟨y, k⟩) := by
    intro y hy k
    let d := vertexWeight β w y - 1 - k.1
    have hd : d < vertexWeight β w y := by have := k.2; dsimp [d]; omega
    have hsu : isStart μ (eKeep'.symm y).1 := by
      rw [isStart_iff] at hy ⊢
      rw [hβ_val y] at hy
      have hlt' := eKeep'.symm.strictMono hy
      dsimp only [βInv] at hlt'
      rwa [eKeep'.symm_apply_apply] at hlt'
    obtain ⟨_, hmu_blk⟩ := hby y hy (eKeep'.symm y).1 rfl hsu d hd
    have hk_eq : (⟨vertexWeight β w y - 1 - d, by omega⟩ : Fin (vertexWeight β w y)) = k :=
      Fin.ext (by dsimp [d]; have := k.2; omega)
    have hval_k : (μ.val (g ⟨y, k⟩)).1 = (μ.val (eKeep'.symm y).1).1 + d := by
      change (μ.val (blockIso y k).1).1 = _
      rw [← hk_eq]
      exact hmu_blk
    have hrun_partner : runIdOf μ (μ.val (g ⟨y, k⟩)) = (eKeep'.symm (β.val y)).1.1 := by
      have hval := runIdOf_val_apply μ (g ⟨y, k⟩)
      dsimp only at hval
      have hr1 : runIdOf μ (g ⟨y, k⟩) = (eKeep'.symm y).1.1 := (blockIso y k).2
      have hfin : (⟨runIdOf μ (g ⟨y, k⟩), (isStart_runIdOf μ (g ⟨y, k⟩)).1⟩ : Fin (2 * n)) =
          (eKeep'.symm y).1 := Fin.ext hr1
      rw [hfin] at hval
      have hβy : (eKeep'.symm (β.val y)).1 = μ.val (eKeep'.symm y).1 := by
        rw [hβ_val y]; dsimp only [βInv]; rw [eKeep'.symm_apply_apply]
      rw [hβy]
      exact congrArg Fin.val hval.symm
    let q_mem : {t : Fin (2 * n) // runIdOf μ t = (eKeep'.symm (β.val y)).1.1} :=
      ⟨μ.val (g ⟨y, k⟩), hrun_partner⟩
    have hcard_q : (Finset.univ.filter fun s :
          {t : Fin (2 * n) // runIdOf μ t = (eKeep'.symm (β.val y)).1.1} ↦ s < q_mem).card = d := by
      have hbij_q : (Finset.univ.filter fun s :
            {t : Fin (2 * n) // runIdOf μ t = (eKeep'.symm (β.val y)).1.1} ↦ s < q_mem).card =
          (Finset.univ.filter fun r :
            {t : Fin (2 * n) // runIdOf μ t = (eKeep'.symm y).1.1} ↦
            blockIso y k < r).card := by
        have hs_mem : ∀ s : {t : Fin (2 * n) // runIdOf μ t = (eKeep'.symm (β.val y)).1.1},
            runIdOf μ (μ.val s.1) = (eKeep'.symm y).1.1 := by
          intro s
          have hval := runIdOf_val_apply μ s.1
          have h1 : (⟨runIdOf μ s.1, (isStart_runIdOf μ s.1).1⟩ : Fin (2 * n)) =
              (eKeep'.symm (β.val y)).1 := Fin.ext s.2
          have hβy : (eKeep'.symm (β.val y)).1 = μ.val (eKeep'.symm y).1 := by
            rw [hβ_val y]; dsimp only [βInv]; rw [eKeep'.symm_apply_apply]
          have hμ_eq : μ.val ⟨runIdOf μ s.1, (isStart_runIdOf μ s.1).1⟩ =
              (eKeep'.symm y).1 := by
            calc μ.val ⟨runIdOf μ s.1, (isStart_runIdOf μ s.1).1⟩
                = μ.val (eKeep'.symm (β.val y)).1 := congrArg μ.val h1
              _ = μ.val (μ.val (eKeep'.symm y).1) := congrArg μ.val hβy
              _ = (eKeep'.symm y).1 := μ.apply_apply _
          exact congrArg Fin.val (hval.symm.trans hμ_eq)
        refine Finset.card_bij (fun s _ ↦ ⟨μ.val s.1, hs_mem s⟩) ?_ ?_ ?_
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          let s_idx := (blockIso y).symm ⟨μ.val s.1, hs_mem s⟩
          have hs_idx : blockIso y s_idx = ⟨μ.val s.1, _⟩ := (blockIso y).apply_symm_apply _
          have hd_s : vertexWeight β w y - 1 - s_idx.1 < vertexWeight β w y := by
            have := s_idx.2; omega
          obtain ⟨_, hmu_s⟩ := hby y hy (eKeep'.symm y).1 rfl hsu
            (vertexWeight β w y - 1 - s_idx.1) hd_s
          have hfin_s : (⟨vertexWeight β w y - 1 - (vertexWeight β w y - 1 - s_idx.1),
              by omega⟩ : Fin (vertexWeight β w y)) = s_idx :=
            Fin.ext (by dsimp; have := s_idx.2; omega)
          rw [hfin_s, hs_idx, μ.apply_apply] at hmu_s
          have hs_lt : s.1.1 < (μ.val (g ⟨y, k⟩)).1 := Fin.lt_def.mp (Subtype.mk_lt_mk.mp hs)
          rw [hmu_s, hval_k] at hs_lt
          have hk_lt_s : k < s_idx := Fin.lt_def.mpr (by omega)
          change blockIso y k < (⟨μ.val s.1, _⟩ :
            {t : Fin (2 * n) // runIdOf μ t = (eKeep'.symm y).1.1})
          rw [← hs_idx]
          exact (blockIso y).strictMono hk_lt_s
        · intro _ _ _ _ h; exact Subtype.ext (μ.val.injective (congrArg Subtype.val h))
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          let r_idx := (blockIso y).symm r
          have hr_gt : k < r_idx :=
            (blockIso y).strictMono.lt_iff_lt.mp
              (by change (blockIso y) k < (blockIso y) ((blockIso y).symm r)
                  rw [(blockIso y).apply_symm_apply]; exact hr)
          have hr_val : (μ.val r.1).1 = (μ.val (eKeep'.symm y).1).1 +
              (vertexWeight β w y - 1 - r_idx.1) := by
            have hdd : vertexWeight β w y - 1 - r_idx.1 < vertexWeight β w y := by
              have := r_idx.2; omega
            obtain ⟨_, hmu_r⟩ := hby y hy (eKeep'.symm y).1 rfl hsu
              (vertexWeight β w y - 1 - r_idx.1) hdd
            have hfin_r : (⟨vertexWeight β w y - 1 - (vertexWeight β w y - 1 - r_idx.1),
                by omega⟩ : Fin (vertexWeight β w y)) = r_idx :=
              Fin.ext (by dsimp; have := r_idx.2; omega)
            rw [hfin_r] at hmu_r
            have hb_r : blockIso y r_idx = r := (blockIso y).apply_symm_apply r
            rw [hb_r] at hmu_r
            exact hmu_r
          have hr_mem : runIdOf μ (μ.val r.1) = (eKeep'.symm (β.val y)).1.1 := by
            have hval := runIdOf_val_apply μ r.1
            have h1 : (⟨runIdOf μ r.1, (isStart_runIdOf μ r.1).1⟩ : Fin (2 * n)) =
                (eKeep'.symm y).1 := Fin.ext r.2
            have hβy : (eKeep'.symm (β.val y)).1 = μ.val (eKeep'.symm y).1 := by
              rw [hβ_val y]; dsimp only [βInv]; rw [eKeep'.symm_apply_apply]
            exact congrArg Fin.val (hval.symm.trans (congrArg μ.val h1 |>.trans hβy.symm))
          refine ⟨⟨μ.val r.1, hr_mem⟩, ?_, Subtype.ext (μ.apply_apply r.1)⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine Subtype.mk_lt_mk.mpr (Fin.lt_def.mpr ?_)
            rw [hr_val, hval_k]
            have := Fin.lt_def.mp hr_gt
            dsimp [d]
            omega
      rw [hbij_q]
      have hbij_idx : (Finset.univ.filter fun r :
            {t : Fin (2 * n) // runIdOf μ t = (eKeep'.symm y).1.1} ↦ blockIso y k < r).card =
          (Finset.univ.filter fun i : Fin (vertexWeight β w y) ↦ k < i).card := by
        refine Finset.card_bij (fun r _ ↦ (blockIso y).symm r) ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          exact (blockIso y).strictMono.lt_iff_lt.mp
            (by rw [(blockIso y).apply_symm_apply]; exact hr)
        · intro _ _ _ _ h; exact (blockIso y).symm.injective h
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨blockIso y i,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (blockIso y).strictMono hi⟩,
            (blockIso y).symm_apply_apply i⟩
      rw [hbij_idx]
      refine (Finset.card_bij (t := Finset.Ico (k.1 + 1) (vertexWeight β w y))
        (fun i _ ↦ i.1)
        (fun i hi ↦ Finset.mem_Ico.mpr
          ⟨Fin.lt_def.mp (Finset.mem_filter.mp hi).2, i.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun a ha ↦ ⟨⟨a, (Finset.mem_Ico.mp ha).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Fin.lt_def (a := k) (b := ⟨a, (Finset.mem_Ico.mp ha).2⟩)).mpr
              (Finset.mem_Ico.mp ha).1⟩, rfl⟩)).trans ?_
      rw [Nat.card_Ico]
      have := k.2
      dsimp [d]
      omega
    let j₀ : Fin (vertexWeight β w (β.val y)) := ⟨d, by rw [vertexWeight_apply]; exact hd⟩
    have hidx_j : (blockIso (β.val y)).symm q_mem = j₀ := by
      apply Fin.ext
      dsimp only [j₀]
      have hcard_j : (Finset.univ.filter fun i : Fin (vertexWeight β w (β.val y)) ↦
            i < (blockIso (β.val y)).symm q_mem).card =
          (Finset.univ.filter fun s :
            {t : Fin (2 * n) // runIdOf μ t = (eKeep'.symm (β.val y)).1.1} ↦ s < q_mem).card := by
        refine Finset.card_bij (fun i _ ↦ blockIso (β.val y) i) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have h1 : blockIso (β.val y) i < blockIso (β.val y) ((blockIso (β.val y)).symm q_mem) :=
            (blockIso (β.val y)).strictMono hi
          rwa [(blockIso (β.val y)).apply_symm_apply] at h1
        · intro _ _ _ _ h; exact (blockIso (β.val y)).injective h
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          refine ⟨(blockIso (β.val y)).symm s, ?_, (blockIso (β.val y)).apply_symm_apply s⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (blockIso (β.val y)).strictMono.lt_iff_lt.mp
            (by rw [(blockIso (β.val y)).apply_symm_apply, (blockIso (β.val y)).apply_symm_apply]
                exact hs)
      rw [card_fin_lt_eq, hcard_q] at hcard_j
      exact hcard_j
    have hq_eq : blockIso (β.val y) j₀ = q_mem := by
      rw [← hidx_j, (blockIso (β.val y)).apply_symm_apply]
    have hfin_j : expandSigmaInv β w ⟨y, k⟩ = ⟨β.val y, j₀⟩ :=
      expandSigmaInv_eq β w y k j₀ rfl
    rw [hfin_j]
    change μ.val (g ⟨y, k⟩) = (blockIso (β.val y) j₀).1
    rw [hq_eq]
  refine ⟨m, hm_le, β, hβ_no21, w, hmn, ?_⟩
  refine Subtype.ext (Equiv.ext fun v ↦ ?_)
  set p := (expandFinEquiv β w).symm ((finCongr (congrArg (2 * ·) hmn)).symm v)
  have hpv : finCongr (congrArg (2 * ·) hmn) (expandFinEquiv β w p) = v := by simp [p]
  have hcongr_val : ((TauCeti.PerfectMatching.congr (finCongr (congrArg (2 * ·) hmn))
      (expandMatching β w)).val v) =
      finCongr (congrArg (2 * ·) hmn) (expandFinEquiv β w (expandSigmaInv β w p)) := by
    rw [TauCeti.PerfectMatching.congr_val_apply]
    have hp_apply : (expandFinEquiv β w) p = (finCongr (congrArg (2 * ·) hmn)).symm v := by
      dsimp only [p]; exact (expandFinEquiv β w).apply_symm_apply _
    rw [← hp_apply, expandMatching_val_apply]
  rw [hcongr_val, ← hg_eq (expandSigmaInv β w p), ← hpv, ← hg_eq p]
  rcases p with ⟨y, k⟩
  by_cases hy : isStart β y
  · exact (hext_eq y hy k).symm
  · have hby : isStart β (β.val y) :=
      (isStart_apply_iff_isEnd β y).mpr ((isEnd_iff_not_isStart β y).mpr hy)
    let k' : Fin (vertexWeight β w (β.val y)) :=
      ⟨vertexWeight β w y - 1 - k.1, by rw [vertexWeight_apply]; have := k.2; omega⟩
    have hp'_eq : expandSigmaInv β w ⟨y, k⟩ = ⟨β.val y, k'⟩ :=
      expandSigmaInv_eq β w y k k' rfl
    have hinv := hext_eq (β.val y) hby k'
    have hinv_eq : expandSigmaInv β w ⟨β.val y, k'⟩ = ⟨y, k⟩ := by
      rw [← hp'_eq]; exact expandSigmaInv_involutive β w ⟨y, k⟩
    rw [hinv_eq] at hinv
    rw [hp'_eq]
    exact (μ.apply_eq_of_apply_eq hinv).symm


end ArcContraction

end Papers.arxiv_2404_18802
