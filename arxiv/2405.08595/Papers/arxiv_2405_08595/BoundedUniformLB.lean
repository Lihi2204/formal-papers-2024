module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, G. Wessel van der Heijden,
   "Online busy time scheduling with flexible jobs", arXiv:2405.08595,
   https://arxiv.org/abs/2405.08595. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08595.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1 Lower Bound — Bounded Parallelism with Uniform Jobs

Formalization of Lemma `lem:bounded_uniform_lb` (`main.tex:373-405`) of
"Online Busy Time Scheduling with Flexible Jobs" by Susanne Albers and
G. Wessel van der Heijden (`arXiv:2405.08595`).

## Main results

- `bounded_uniform_lower_bound` (`lem:bounded_uniform_lb`, `main.tex:373-375`): No online
  algorithm has competitive ratio strictly less than `√2` for bounded parallelism `g ≥ 2` and
  uniform processing time `p > 0`.
-/

public section

namespace Papers.arxiv_2405_08595

open MeasureTheory Set

/-! ### Lower Bound of `√2` (`lem:bounded_uniform_lb`, `main.tex:373-405`) -/

private theorem bounded_uniform_lower_bound_unit {g : ℕ} (hg : 2 ≤ g)
    (A : OnlineAlgorithm (g : ℕ∞) 0 (IsUniform 1)) {c : ℝ} (hc : c < Real.sqrt 2) :
    ¬ A.IsCompetitive c := by
  intro hcomp
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_gt1 : 1 < Real.sqrt 2 := by nlinarith
  have hsqrt_lt15 : Real.sqrt 2 < 3 / 2 := by nlinarith
  let α : ℝ := Real.sqrt 2 - 1
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_lt : α < 1 / 2 := by dsimp [α]; linarith
  let jRigid : Job := ⟨0, 1, 1, by norm_num, by norm_num⟩
  let jFlex : Job := ⟨0, 3, 1, by norm_num, by norm_num⟩
  let J₁ : JobInstance g := fun i ↦ if i.val + 1 < g then jRigid else jFlex
  have hJ₁ : IsUniform 1 J₁ := isUniform_iff.mpr fun i ↦ by
    dsimp [J₁]; split_ifs <;> rfl
  let S₁star : Schedule g := { start := fun _ ↦ 0, machine := fun _ ↦ 0 }
  have hS₁star_feas : IsFeasible (g : ℕ∞) J₁ S₁star :=
    { release_le := fun i ↦ by dsimp [J₁, S₁star]; split_ifs <;> norm_num
      end_le_deadline := fun i ↦ by dsimp [J₁, S₁star]; split_ifs <;> norm_num
      parallelism_le := fun m t ↦ by
        have hle : (runningOn J₁ S₁star m t).card ≤ g := by
          simpa using Finset.card_le_univ (runningOn J₁ S₁star m t)
        exact_mod_cast hle }
  have hS₁star_busy : busyTime J₁ S₁star ≤ 1 := by
    rw [busyTime_single_machine J₁ S₁star 0 (fun _ ↦ rfl)]
    have hsub : (⋃ i : Fin g, jobInterval J₁ S₁star i) ⊆ Ico 0 1 := by
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      rw [mem_jobInterval] at hi
      have hp := hJ₁.proc_eq i
      dsimp [S₁star] at hi
      exact ⟨hi.1, by linarith [hi.2, hp]⟩
    calc span (⋃ i : Fin g, jobInterval J₁ S₁star i)
        ≤ span (Ico (0 : ℝ) 1) :=
          span_mono_of_ne_top hsub (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      _ = 1 := by rw [span_Ico_of_le (by norm_num)]; ring
  let S₁ := A.run J₁ hJ₁
  have hS₁_feas : IsFeasible (g : ℕ∞) J₁ S₁ := A.feasible J₁ hJ₁
  have hS₁_bound := hcomp.bound J₁ hJ₁ S₁star hS₁star_feas
  have hS₁_rigid : ∀ i : Fin g, i.val + 1 < g → S₁.start i = 0 := by
    intro i hi
    have h1 := hS₁_feas.release_le i
    have h2 := hS₁_feas.end_le_deadline i
    have hJeq : J₁ i = jRigid := by dsimp [J₁]; simp only [hi, ↓reduceIte]
    rw [hJeq] at h1 h2
    dsimp [jRigid] at h1 h2
    linarith
  let i₀ : Fin g := ⟨0, by omega⟩
  let iFlex : Fin g := ⟨g - 1, by omega⟩
  have hi₀_rigid : S₁.start i₀ = 0 := hS₁_rigid i₀ (by dsimp [i₀]; omega)
  let s₂ : ℝ := S₁.start iFlex
  let m₀ : ℕ := S₁.machine iFlex
  have hs₂_ge : 0 ≤ s₂ := by
    have h1 := hS₁_feas.release_le iFlex
    have hJeq : J₁ iFlex = jFlex := by
      dsimp [J₁, iFlex]; simp only [show ¬(g - 1 + 1 < g) by omega, ↓reduceIte]
    rw [hJeq] at h1; exact h1
  have hspan_ge1_of_mem : ∀ {n : ℕ} (J : JobInstance n) (hU : IsUniform 1 J) (S : Schedule n)
      (m : ℕ) (i : Fin n), S.machine i = m → 1 ≤ machineSpan J S m := by
    intro n J hU S m i hmi
    have hsub : Ico (S.start i) (S.start i + 1) ⊆ machineBusySet J S m := by
      intro x hx
      rw [mem_machineBusySet]
      exact ⟨i, hmi, by rw [mem_jobInterval, hU.proc_eq i]; exact hx⟩
    rw [machineSpan_eq]
    calc (1 : ℝ) = span (Ico (S.start i) (S.start i + 1)) := by
          rw [span_Ico_of_le (by linarith)]; ring
      _ ≤ span (machineBusySet J S m) :=
          span_mono_of_ne_top hsub (volume_machineBusySet_ne_top J S m)
  by_cases hc0 : c ≤ 0
  · have hALG1 : 1 ≤ busyTime J₁ S₁ := by
      have hge := hspan_ge1_of_mem J₁ hJ₁ S₁ m₀ iFlex rfl
      have hmem : m₀ ∈ usedMachines S₁ := mem_usedMachines.mpr ⟨iFlex, rfl⟩
      rw [busyTime_eq_sum]
      exact le_trans hge (Finset.single_le_sum (fun m _ ↦ machineSpan_nonneg J₁ S₁ m) hmem)
    have hopt_nn : 0 ≤ busyTime J₁ S₁star := busyTime_nonneg J₁ S₁star
    have : c * busyTime J₁ S₁star ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0 hopt_nn
    linarith
  have hc_pos : 0 < c := lt_of_not_ge hc0
  have hS₁_le_c : busyTime J₁ S₁ ≤ c := by
    have : c * busyTime J₁ S₁star ≤ c * 1 :=
      mul_le_mul_of_nonneg_left hS₁star_busy (le_of_lt hc_pos)
    linarith
  by_cases hall_same : ∀ i : Fin g, S₁.machine i = m₀
  · by_cases hs₂_gt : α < s₂
    · have hm₀_ge : Real.sqrt 2 < machineSpan J₁ S₁ m₀ := by
        have hsub : Ico (0 : ℝ) 1 ∪ Ico s₂ (s₂ + 1) ⊆ machineBusySet J₁ S₁ m₀ := by
          intro x hx
          rw [mem_machineBusySet]
          rcases hx with hx1 | hx2
          · exact ⟨i₀, hall_same i₀, by
              rw [mem_jobInterval, hi₀_rigid, hJ₁.proc_eq i₀]
              exact ⟨hx1.1, by linarith [hx1.2]⟩⟩
          · exact ⟨iFlex, rfl, by rw [mem_jobInterval, hJ₁.proc_eq iFlex]; exact hx2⟩
        have hsp_union : Real.sqrt 2 < span (Ico (0 : ℝ) 1 ∪ Ico s₂ (s₂ + 1)) := by
          by_cases hs1 : s₂ ≤ 1
          · have hEq : Ico (0 : ℝ) 1 ∪ Ico s₂ (s₂ + 1) = Ico 0 (s₂ + 1) := by
              ext x; simp only [Set.mem_union, Set.mem_Ico]
              constructor
              · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
              · rintro ⟨h1, h2⟩
                by_cases hx1 : x < 1
                · exact Or.inl ⟨h1, hx1⟩
                · exact Or.inr ⟨by linarith, h2⟩
            rw [hEq, span_Ico_of_le (by linarith)]
            dsimp [α] at hs₂_gt; linarith
          · have hdisj : Disjoint (Ico (0 : ℝ) 1) (Ico s₂ (s₂ + 1)) :=
              Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1]
            have hEq : (Ico (0 : ℝ) 1 ∪ Ico s₂ (s₂ + 1)) =
                ⋃ b ∈ ({false, true} : Finset Bool), if b then Ico s₂ (s₂ + 1) else Ico 0 1 := by
              ext x; simp [Set.mem_union]
            rw [hEq, span_biUnion_finset_eq]
            · simp [span_Ico_of_le (by linarith : (0 : ℝ) ≤ 1),
                span_Ico_of_le (by linarith : s₂ ≤ s₂ + 1)]
              linarith
            · intro b₁ _ b₂ _ hne
              change Disjoint _ _
              cases b₁ <;> cases b₂
              · exact absurd rfl hne
              · exact hdisj
              · exact hdisj.symm
              · exact absurd rfl hne
            · intro b _; cases b <;> exact measurableSet_Ico
            · intro b _; cases b <;> (dsimp; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
        rw [machineSpan_eq]
        exact lt_of_lt_of_le hsp_union
          (span_mono_of_ne_top hsub (volume_machineBusySet_ne_top J₁ S₁ m₀))
      have hbt_ge : machineSpan J₁ S₁ m₀ ≤ busyTime J₁ S₁ := by
        rw [busyTime_eq_sum]
        exact Finset.single_le_sum (fun m _ ↦ machineSpan_nonneg J₁ S₁ m)
          (mem_usedMachines.mpr ⟨iFlex, rfl⟩)
      linarith
    · -- Case 2: all `g` jobs on `m₀` and `s₂ ≤ α`.
      have hs₂_le : s₂ ≤ α := le_of_not_gt hs₂_gt
      have hΔ_pos : 0 < (3 + s₂) - c * (2 + s₂) := by
        by_cases hc1 : c ≤ 1
        · nlinarith
        · have h1 : (3 + α) - c * (2 + α) ≤ (3 + s₂) - c * (2 + s₂) := by nlinarith
          have h2 : (2 + α) * Real.sqrt 2 = 3 + α := by dsimp [α]; nlinarith
          have h3 : 0 < 2 + α := by linarith
          nlinarith
      let Δ : ℝ := (3 + s₂) - c * (2 + s₂)
      let ε : ℝ := min (1 / 4) (Δ / (2 * (c + 1)))
      have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
      have hε_le : ε ≤ 1 / 4 := min_le_left _ _
      have hε_Δ : c * ε < Δ := by
        have h1 : ε ≤ Δ / (2 * (c + 1)) := min_le_right _ _
        have hden : 0 < 2 * (c + 1) := by linarith
        have h2 : ε * (2 * (c + 1)) ≤ Δ := (le_div_iff₀ hden).mp h1
        nlinarith
      let j₃ : Job := ⟨s₂ + ε, s₂ + 1 + ε, 1, by norm_num, by linarith⟩
      let j₄ : Job := ⟨2, 3, 1, by norm_num, by norm_num⟩
      let J₂ : JobInstance (g + 2) := fun i ↦
        if h : i.val < g then J₁ ⟨i.val, h⟩
        else if i.val = g then j₃ else j₄
      have hJ₂ : IsUniform 1 J₂ := isUniform_iff.mpr fun i ↦ by
        dsimp [J₂]; split_ifs with h
        · exact hJ₁.proc_eq ⟨i.val, h⟩
        · rfl
        · rfl
      let S₂ := A.run J₂ hJ₂
      have hS₂_feas : IsFeasible (g : ℕ∞) J₂ S₂ := A.feasible J₂ hJ₂
      have hpref_agree : ∀ i : Fin g,
          S₂.start (Fin.castLE (by omega) i) = S₁.start i ∧
          S₂.machine (Fin.castLE (by omega) i) = S₁.machine i := by
        intro i
        have hc := A.causal (by omega : g ≤ g + 2) J₁ J₂ hJ₁ hJ₂ s₂
          (fun k ↦ by dsimp [J₂]; simp only [k.isLt, ↓reduceIte])
          (fun j hj ↦ by
            dsimp [J₂]
            have hnot : ¬ j.val < g := by omega
            simp only [hnot, ↓reduceDIte]
            split_ifs <;> (dsimp [j₃, j₄]; linarith))
          i
        have hle_s2 : S₁.start i ≤ s₂ := by
          by_cases hlt : i.val + 1 < g
          · rw [hS₁_rigid i hlt]; exact hs₂_ge
          · have : i = iFlex := Fin.ext (by have := i.isLt; dsimp [iFlex]; omega)
            rw [this]
        exact hc.2 hle_s2
      let idx3 : Fin (g + 2) := ⟨g, by omega⟩
      let idx4 : Fin (g + 2) := ⟨g + 1, by omega⟩
      have hS₂_j3 : S₂.start idx3 = s₂ + ε := by
        have h1 := hS₂_feas.release_le idx3
        have h2 := hS₂_feas.end_le_deadline idx3
        have hjeq : J₂ idx3 = j₃ := by dsimp [J₂, idx3]; simp
        rw [hjeq] at h1 h2; dsimp [j₃] at h1 h2; linarith
      have hS₂_j4 : S₂.start idx4 = 2 := by
        have h1 := hS₂_feas.release_le idx4
        have h2 := hS₂_feas.end_le_deadline idx4
        have hjeq : J₂ idx4 = j₄ := by dsimp [J₂, idx4]; simp
        rw [hjeq] at h1 h2; dsimp [j₄] at h1 h2; linarith
      -- Machine of `j₃` must be different from `m₀`.
      let m₁ : ℕ := S₂.machine idx3
      have hm₁_ne : m₁ ≠ m₀ := by
        intro hm_eq
        let runSet : Finset (Fin (g + 2)) :=
          Finset.univ.filter fun i : Fin (g + 2) ↦ i.val ≤ g
        have hsub_run : runSet ⊆ runningOn J₂ S₂ m₀ (s₂ + ε) := by
          intro i hi
          have hile : i.val ≤ g := (Finset.mem_filter.mp hi).2
          rw [mem_runningOn, mem_jobInterval, hJ₂.proc_eq i]
          by_cases hlt : i.val < g
          · let i' : Fin g := ⟨i.val, hlt⟩
            have hcast : Fin.castLE (by omega) i' = i := Fin.ext rfl
            rcases hpref_agree i' with ⟨hs_eq, hm_eq'⟩
            rw [hcast] at hs_eq hm_eq'
            refine ⟨hm_eq'.trans (hall_same i'), ?_, ?_⟩
            · rw [hs_eq]
              by_cases hrig : i'.val + 1 < g
              · rw [hS₁_rigid i' hrig]; linarith
              · have : i' = iFlex := Fin.ext (by dsimp [iFlex]; omega)
                rw [this]; linarith
            · rw [hs_eq]
              by_cases hrig : i'.val + 1 < g
              · rw [hS₁_rigid i' hrig]; linarith
              · have : i' = iFlex := Fin.ext (by dsimp [iFlex]; omega)
                rw [this]; linarith
          · have hieq : i = idx3 := Fin.ext (by dsimp [idx3]; omega)
            rw [hieq, hS₂_j3]
            exact ⟨hm_eq, le_rfl, by linarith⟩
        have hcard_run : runSet.card = g + 1 := by
          have hbi : runSet = (Finset.univ : Finset (Fin (g + 1))).map
              ⟨Fin.castLE (by omega), Fin.castLE_injective (by omega)⟩ := by
            ext i
            simp only [runSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Function.Embedding.coeFn_mk]
            constructor
            · intro hle; exact ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩
            · rintro ⟨j, rfl⟩; exact Nat.le_of_lt_succ j.isLt
          rw [hbi, Finset.card_map, Finset.card_fin]
        have hpar := hS₂_feas.parallelism_le m₀ (s₂ + ε)
        have hcard_le : (runningOn J₂ S₂ m₀ (s₂ + ε)).card ≤ g := by exact_mod_cast hpar
        have := Finset.card_le_card hsub_run
        omega
      -- Lower bound `busyTime J₂ S₂ ≥ 3 + s₂`.
      have hm₀_cov : Ico (0 : ℝ) (s₂ + 1) ⊆ machineBusySet J₂ S₂ m₀ := by
        intro x hx
        rw [mem_machineBusySet]
        by_cases hx1 : x < 1
        · exact ⟨Fin.castLE (by omega) i₀, (hpref_agree i₀).2.trans (hall_same i₀), by
            rw [mem_jobInterval, (hpref_agree i₀).1, hi₀_rigid, hJ₂.proc_eq]
            exact ⟨hx.1, by linarith⟩⟩
        · exact ⟨Fin.castLE (by omega) iFlex, (hpref_agree iFlex).2, by
            rw [mem_jobInterval, (hpref_agree iFlex).1, hJ₂.proc_eq]
            exact ⟨by linarith, hx.2⟩⟩
      have hm₁_cov : Ico (s₂ + ε) (s₂ + 1 + ε) ⊆ machineBusySet J₂ S₂ m₁ := by
        intro x hx
        rw [mem_machineBusySet]
        exact ⟨idx3, rfl, by
          rw [mem_jobInterval, hS₂_j3, hJ₂.proc_eq]; exact ⟨hx.1, by linarith [hx.2]⟩⟩
      have hsp_m₀_ge : 1 + s₂ ≤ machineSpan J₂ S₂ m₀ := by
        rw [machineSpan_eq]
        calc (1 + s₂ : ℝ) = span (Ico (0 : ℝ) (s₂ + 1)) := by
              rw [span_Ico_of_le (by linarith)]; ring
          _ ≤ span (machineBusySet J₂ S₂ m₀) :=
              span_mono_of_ne_top hm₀_cov (volume_machineBusySet_ne_top J₂ S₂ m₀)
      have hsp_m₁_ge : 1 ≤ machineSpan J₂ S₂ m₁ :=
        hspan_ge1_of_mem J₂ hJ₂ S₂ m₁ idx3 rfl
      have hspan_disj_pair : ∀ (a b c' d : ℝ), a ≤ b → b ≤ c' → c' ≤ d →
          span (Ico a b ∪ Ico c' d) = (b - a) + (d - c') := by
        intro a b c' d hab hbc hcd
        have hdisj : Disjoint (Ico a b) (Ico c' d) :=
          Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1]
        have hEq : Ico a b ∪ Ico c' d =
            ⋃ u ∈ ({false, true} : Finset Bool), if u then Ico c' d else Ico a b := by
          ext x; simp [Set.mem_union]
        rw [hEq, span_biUnion_finset_eq]
        · simp [span_Ico_of_le hab, span_Ico_of_le hcd]
        · intro u₁ _ u₂ _ hne
          change Disjoint _ _
          cases u₁ <;> cases u₂
          · exact absurd rfl hne
          · exact hdisj
          · exact hdisj.symm
          · exact absurd rfl hne
        · intro u _; cases u <;> exact measurableSet_Ico
        · intro u _; cases u <;> (dsimp; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      have hALG₂_ge : 3 + s₂ ≤ busyTime J₂ S₂ := by
        let m₄ := S₂.machine idx4
        have hm₄_cov : Ico (2 : ℝ) 3 ⊆ machineBusySet J₂ S₂ m₄ := by
          intro x hx
          rw [mem_machineBusySet]
          exact ⟨idx4, rfl, by
            rw [mem_jobInterval, hS₂_j4, hJ₂.proc_eq]; exact ⟨hx.1, by linarith [hx.2]⟩⟩
        have hm₀_used : m₀ ∈ usedMachines S₂ :=
          mem_usedMachines.mpr ⟨Fin.castLE (by omega) iFlex, (hpref_agree iFlex).2⟩
        have hm₁_used : m₁ ∈ usedMachines S₂ := mem_usedMachines.mpr ⟨idx3, rfl⟩
        have hm₄_used : m₄ ∈ usedMachines S₂ := mem_usedMachines.mpr ⟨idx4, rfl⟩
        rw [busyTime_eq_sum]
        by_cases h40 : m₄ = m₀
        · have hsub0 : Ico (0 : ℝ) (s₂ + 1) ∪ Ico 2 3 ⊆ machineBusySet J₂ S₂ m₀ :=
            Set.union_subset hm₀_cov (h40 ▸ hm₄_cov)
          have hsp0 : 2 + s₂ ≤ machineSpan J₂ S₂ m₀ := by
            rw [machineSpan_eq]
            have := span_mono_of_ne_top hsub0 (volume_machineBusySet_ne_top J₂ S₂ m₀)
            rw [hspan_disj_pair 0 (s₂ + 1) 2 3 (by linarith) (by linarith) (by norm_num)] at this
            linarith
          have hpair : ({m₀, m₁} : Finset ℕ) ⊆ usedMachines S₂ := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hsum := Finset.sum_le_sum_of_subset_of_nonneg hpair
            (fun m _ _ ↦ machineSpan_nonneg J₂ S₂ m)
          rw [Finset.sum_pair hm₁_ne.symm] at hsum
          linarith
        · by_cases h41 : m₄ = m₁
          · have hsub1 : Ico (s₂ + ε) (s₂ + 1 + ε) ∪ Ico 2 3 ⊆ machineBusySet J₂ S₂ m₁ :=
              Set.union_subset hm₁_cov (h41 ▸ hm₄_cov)
            have hsp1 : 2 ≤ machineSpan J₂ S₂ m₁ := by
              rw [machineSpan_eq]
              have := span_mono_of_ne_top hsub1 (volume_machineBusySet_ne_top J₂ S₂ m₁)
              rw [hspan_disj_pair (s₂ + ε) (s₂ + 1 + ε) 2 3
                (by linarith) (by linarith) (by norm_num)] at this
              linarith
            have hpair : ({m₀, m₁} : Finset ℕ) ⊆ usedMachines S₂ := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hsum := Finset.sum_le_sum_of_subset_of_nonneg hpair
              (fun m _ _ ↦ machineSpan_nonneg J₂ S₂ m)
            rw [Finset.sum_pair hm₁_ne.symm] at hsum
            linarith
          · have hsp4 : 1 ≤ machineSpan J₂ S₂ m₄ := hspan_ge1_of_mem J₂ hJ₂ S₂ m₄ idx4 rfl
            have htri : ({m₀, m₁, m₄} : Finset ℕ) ⊆ usedMachines S₂ := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have hsum := Finset.sum_le_sum_of_subset_of_nonneg htri
              (fun m _ _ ↦ machineSpan_nonneg J₂ S₂ m)
            have hnot1 : m₀ ∉ ({m₁, m₄} : Finset ℕ) := by
              simp [hm₁_ne.symm, Ne.symm h40]
            rw [Finset.sum_insert hnot1, Finset.sum_pair (Ne.symm h41)] at hsum
            linarith
      -- Explicit optimal-style schedule `S₂*` with busy time `≤ 2 + s₂ + ε`.
      let S₂star : Schedule (g + 2) :=
        { start := fun i ↦
            if i.val + 1 < g then 0
            else if i.val = g - 1 then 2
            else if i.val = g then s₂ + ε
            else 2
          machine := fun i ↦
            if i.val + 1 < g ∨ i.val = g then 0 else 1 }
      have hS₂star_feas : IsFeasible (g : ℕ∞) J₂ S₂star :=
        { release_le := fun i ↦ by
            dsimp [J₂, S₂star, J₁, jRigid, jFlex, j₃, j₄]
            split_ifs <;> first | (norm_num; done) | linarith
          end_le_deadline := fun i ↦ by
            dsimp [J₂, S₂star, J₁, jRigid, jFlex, j₃, j₄]
            split_ifs <;> first | (norm_num; done) | linarith | omega
          parallelism_le := fun m t ↦ by
            have hle : (runningOn J₂ S₂star m t).card ≤ g := by
              by_cases hm0 : m = 0
              · subst hm0
                have hsub : runningOn J₂ S₂star 0 t ⊆
                    Finset.univ.filter (fun i : Fin (g + 2) ↦ i.val + 1 < g ∨ i.val = g) := by
                  intro i hi
                  have hm_i := (mem_runningOn.mp hi).1
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  dsimp [S₂star] at hm_i
                  by_contra hnot
                  simp only [hnot, ↓reduceIte] at hm_i
                  omega
                have hcard_le : (Finset.univ.filter
                    (fun i : Fin (g + 2) ↦ i.val + 1 < g ∨ i.val = g)).card ≤ g := by
                  have hsub2 : Finset.univ.filter
                      (fun i : Fin (g + 2) ↦ i.val + 1 < g ∨ i.val = g) ⊆
                      Finset.univ \ ({⟨g - 1, by omega⟩, ⟨g + 1, by omega⟩} :
                        Finset (Fin (g + 2))) := by
                    intro i hi
                    have hcond := (Finset.mem_filter.mp hi).2
                    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
                    simp only [Finset.mem_insert, Finset.mem_singleton]
                    rintro (heq | heq) <;>
                      (have := congrArg Fin.val heq; dsimp at this; omega)
                  have hne : (⟨g - 1, by omega⟩ : Fin (g + 2)) ≠ ⟨g + 1, by omega⟩ := by
                    intro heq; have := congrArg Fin.val heq; dsimp at this; omega
                  have hcard_sdiff :
                      (Finset.univ \ ({⟨g - 1, by omega⟩, ⟨g + 1, by omega⟩} :
                        Finset (Fin (g + 2)))).card = g := by
                    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin,
                      Finset.card_pair hne]
                    omega
                  exact le_trans (Finset.card_le_card hsub2) (le_of_eq hcard_sdiff)
                exact le_trans (Finset.card_le_card hsub) hcard_le
              · by_cases hm1 : m = 1
                · subst hm1
                  have hsub : runningOn J₂ S₂star 1 t ⊆
                      ({⟨g - 1, by omega⟩, ⟨g + 1, by omega⟩} : Finset (Fin (g + 2))) := by
                    intro i hi
                    have hm_i := (mem_runningOn.mp hi).1
                    dsimp [S₂star] at hm_i
                    have hnot : ¬(i.val + 1 < g ∨ i.val = g) := by
                      intro hc'; simp only [hc', ↓reduceIte] at hm_i; omega
                    rw [not_or] at hnot
                    simp only [Finset.mem_insert, Finset.mem_singleton]
                    have := i.isLt
                    by_cases h1 : i.val = g - 1
                    · exact Or.inl (Fin.ext h1)
                    · exact Or.inr (Fin.ext (by dsimp only; omega))
                  exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_le_two) hg)
                · have hemp : runningOn J₂ S₂star m t = ∅ := by
                    rw [Finset.eq_empty_iff_forall_notMem]
                    intro i hi
                    have hm_i := (mem_runningOn.mp hi).1
                    dsimp [S₂star] at hm_i
                    split_ifs at hm_i <;> omega
                  rw [hemp, Finset.card_empty]; exact Nat.zero_le _
            exact_mod_cast hle }
      have hS₂star_busy : busyTime J₂ S₂star ≤ 2 + s₂ + ε := by
        have hused : usedMachines S₂star ⊆ ({0, 1} : Finset ℕ) := by
          intro m hm
          rcases mem_usedMachines.mp hm with ⟨i, rfl⟩
          dsimp [S₂star]; split_ifs <;> simp
        rw [busyTime_eq_sum_of_subset J₂ S₂star hused, Finset.sum_pair (by norm_num)]
        have hsp0 : machineSpan J₂ S₂star 0 ≤ 1 + s₂ + ε := by
          have hsub : machineBusySet J₂ S₂star 0 ⊆ Ico 0 (s₂ + 1 + ε) := by
            intro x hx
            rcases mem_machineBusySet.mp hx with ⟨i, hmi, hxi⟩
            rw [mem_jobInterval, hJ₂.proc_eq i] at hxi
            dsimp [S₂star] at hmi hxi
            split_ifs at hmi hxi <;> try omega
            · exact ⟨hxi.1, by linarith [hxi.2]⟩
            · exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
          rw [machineSpan_eq]
          calc span (machineBusySet J₂ S₂star 0)
              ≤ span (Ico (0 : ℝ) (s₂ + 1 + ε)) :=
                span_mono_of_ne_top hsub (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
            _ = 1 + s₂ + ε := by rw [span_Ico_of_le (by linarith)]; ring
        have hsp1 : machineSpan J₂ S₂star 1 ≤ 1 := by
          have hsub : machineBusySet J₂ S₂star 1 ⊆ Ico 2 3 := by
            intro x hx
            rcases mem_machineBusySet.mp hx with ⟨i, hmi, hxi⟩
            rw [mem_jobInterval, hJ₂.proc_eq i] at hxi
            dsimp [S₂star] at hmi hxi
            have hnot : ¬(i.val + 1 < g ∨ i.val = g) := by
              intro hc'; simp only [hc', ↓reduceIte] at hmi; omega
            have h1 : ¬ i.val + 1 < g := fun h ↦ hnot (Or.inl h)
            have h3 : i.val ≠ g := fun h ↦ hnot (Or.inr h)
            simp only [h1, h3, ↓reduceIte] at hxi
            split_ifs at hxi <;> exact ⟨hxi.1, by linarith [hxi.2]⟩
          rw [machineSpan_eq]
          calc span (machineBusySet J₂ S₂star 1)
              ≤ span (Ico (2 : ℝ) 3) :=
                span_mono_of_ne_top hsub (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
            _ = 1 := by rw [span_Ico_of_le (by norm_num)]; ring
        linarith
      have hbound2 := hcomp.bound J₂ hJ₂ S₂star hS₂star_feas
      have hmul2 : c * busyTime J₂ S₂star ≤ c * (2 + s₂ + ε) :=
        mul_le_mul_of_nonneg_left hS₂star_busy (le_of_lt hc_pos)
      have hlt2 : c * (2 + s₂ + ε) < 3 + s₂ := by dsimp [Δ] at hε_Δ; linarith
      linarith
  · -- Case 1: at least two distinct machines are used on `J₁`.
    push Not at hall_same
    rcases hall_same with ⟨i₁, hi₁_ne⟩
    let m₁ := S₁.machine i₁
    have hsp0 : 1 ≤ machineSpan J₁ S₁ m₀ := hspan_ge1_of_mem J₁ hJ₁ S₁ m₀ iFlex rfl
    have hsp1 : 1 ≤ machineSpan J₁ S₁ m₁ := hspan_ge1_of_mem J₁ hJ₁ S₁ m₁ i₁ rfl
    have hpair : ({m₀, m₁} : Finset ℕ) ⊆ usedMachines S₁ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_usedMachines.mpr ⟨iFlex, rfl⟩
      · exact mem_usedMachines.mpr ⟨i₁, rfl⟩
    have hbt_ge2 : 2 ≤ busyTime J₁ S₁ := by
      rw [busyTime_eq_sum]
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hpair
        (fun m _ _ ↦ machineSpan_nonneg J₁ S₁ m)
      rw [Finset.sum_pair (Ne.symm hi₁_ne)] at hsum
      linarith
    linarith

/-- Lemma (`lem:bounded_uniform_lb`, `main.tex:373-375`):
No online algorithm has competitive ratio less than `√2` for busy time scheduling with
bounded parallelism `g ≥ 2` and uniform processing time `p > 0`. -/
public theorem bounded_uniform_lower_bound {g : ℕ} (hg : 2 ≤ g) {p : ℝ} (hp : 0 < p)
    (A : OnlineAlgorithm (g : ℕ∞) 0 (IsUniform p)) {c : ℝ} (hc : c < Real.sqrt 2) :
    ¬ A.IsCompetitive c := by
  have hinv : 0 < p⁻¹ := inv_pos.mpr hp
  have hp0 : p ≠ 0 := ne_of_gt hp
  have hdom : ∀ {n : ℕ} (J : JobInstance n), IsUniform 1 J → IsUniform p (scaleInstance hp J) :=
    fun J hJ ↦ isUniform_iff.mpr fun j ↦ by
      rw [scaleInstance_apply, scaleJob_proc, hJ.proc_eq j, mul_one]
  let A1 : OnlineAlgorithm (g : ℕ∞) 0 (IsUniform 1) :=
    { run := fun J hJ ↦ scaleSchedule p⁻¹ (A.run (scaleInstance hp J) (hdom J hJ))
      feasible := fun J hJ ↦ by
        have hfeas := A.feasible (scaleInstance hp J) (hdom J hJ)
        have hfeas' :=
          (isFeasible_scale_iff hinv (scaleInstance hp J) (A.run _ (hdom J hJ))).mpr hfeas
        rwa [scaleInstance_inv hp J] at hfeas'
      causal := fun h J₁ J₂ hJ₁ hJ₂ t hpref hnew i ↦ by
        have hct := A.causal h (scaleInstance hp J₁) (scaleInstance hp J₂)
          (hdom J₁ hJ₁) (hdom J₂ hJ₂) (p * t)
          (fun k ↦ by rw [scaleInstance_apply, scaleInstance_apply, hpref k])
          (fun j hj ↦ by
            rw [scaleInstance_apply, scaleJob_release, add_zero]
            have := hnew j hj; rw [add_zero] at this
            exact mul_lt_mul_of_pos_left this hp)
          i
        simp only [scaleSchedule_start, scaleSchedule_machine]
        have hle_iff : ∀ u : ℝ, p⁻¹ * u ≤ t ↔ u ≤ p * t := fun u ↦ by
          constructor
          · intro h1
            simpa [mul_inv_cancel_left₀ hp0] using mul_le_mul_of_nonneg_left h1 (le_of_lt hp)
          · intro h1
            simpa [inv_mul_cancel_left₀ hp0] using mul_le_mul_of_nonneg_left h1 (le_of_lt hinv)
        rw [hle_iff, hle_iff]
        refine ⟨hct.1, fun h1 ↦ ?_⟩
        rcases hct.2 h1 with ⟨hs, hm⟩
        exact ⟨by rw [hs], hm⟩ }
  intro hcomp
  apply bounded_uniform_lower_bound_unit hg A1 hc
  rw [OnlineAlgorithm.isCompetitive_iff]
  intro n J hJ S hS
  have hS_sc : IsFeasible (g : ℕ∞) (scaleInstance hp J) (scaleSchedule p S) :=
    (isFeasible_scale_iff hp J S).mpr hS
  have hbound := hcomp.bound (scaleInstance hp J) (hdom J hJ) (scaleSchedule p S) hS_sc
  have hbt1 : busyTime J (A1.run J hJ) =
      p⁻¹ * busyTime (scaleInstance hp J) (A.run (scaleInstance hp J) (hdom J hJ)) := by
    have h := busyTime_scale hinv (scaleInstance hp J) (A.run _ (hdom J hJ))
    rwa [scaleInstance_inv hp J] at h
  have hbt2 : busyTime (scaleInstance hp J) (scaleSchedule p S) = p * busyTime J S :=
    busyTime_scale hp J S
  rw [hbt1]
  rw [hbt2] at hbound
  have := mul_le_mul_of_nonneg_left hbound (le_of_lt hinv)
  simpa [mul_left_comm, inv_mul_cancel_left₀ hp0] using this


end Papers.arxiv_2405_08595
