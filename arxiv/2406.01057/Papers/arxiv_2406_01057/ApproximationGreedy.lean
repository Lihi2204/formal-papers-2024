module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palash Dey, Ashlesha Hota, Sudeshna Kolay,
   Sipra Singh, "Knapsack with Vertex Cover, Set Cover, and Hitting Set", arXiv:2406.01057,
   https://arxiv.org/abs/2406.01057, DOI: https://doi.org/10.1016/j.tcs.2026.116321. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2406_01057.ApproximationCore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Dual-Fitting Set Cover and Algorithm 2

Formalization of Algorithm 2 and Theorem `\label{hgapprosetcover}`
(lines 1015–1127) of Dey, Hota, Kolay, and Singh, *Knapsack with Vertex Cover, Set Cover, and
Hitting Set* (`arXiv:2406.01057`).

## Main definitions

* `greedySetCoverPhase`, `greedySetCoverPhaseSteps`: greedy Set Cover phase minimizing
  `w i / |S i ∩ remU|` together with dual pricing.
* `greedyDualFitApprox`, `greedyDualFitApproxSteps`: Algorithm 2, running
  `knapsackCoverPhase` followed by `greedySetCoverPhase`.

## Main results

* `greedySetCoverPhase_cost_le`: dual-fitting `H_g`-approximation bound for greedy Set Cover.
* `greedyDualFitApprox_cost_le`: Algorithm 2 achieves `(2 + H_g) * OPT` in `≤ m + |U|` iterations.
* `greedyDualFitApprox_not_max_two_harmonic_approx`: counterexample refuting the source's
  `max(2, H_g) * OPT` bound for both `g = 1` (`200 < 287`) and `g = 4` (`25/12 * 100 < 287`).
-/

public section

namespace Papers.arxiv_2406_01057

private lemma rat_harmonic_mono {a b : ℕ} (hab : a ≤ b) : (harmonic a : ℝ) ≤ (harmonic b : ℝ) :=
  Rat.cast_le.mpr <| by
    unfold harmonic
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦ by positivity

private lemma nat_sub_div_le_harmonic_sub {a' a : ℕ} (ha' : a' ≤ a) :
    ((a - a' : ℕ) : ℝ) / (a : ℝ) ≤ (harmonic a : ℝ) - (harmonic a' : ℝ) := by
  have hq : harmonic a - harmonic a' = ∑ k ∈ Finset.Ico a' a, ((k + 1 : ℕ) : ℚ)⁻¹ := by
    have hs := Finset.sum_Ico_consecutive (fun k : ℕ ↦ ((k + 1 : ℕ) : ℚ)⁻¹) (Nat.zero_le a') ha'
    simp only [← Finset.range_eq_Ico] at hs
    have h1 : harmonic a = ∑ k ∈ Finset.range a, ((k + 1 : ℕ) : ℚ)⁻¹ := rfl
    have h2 : harmonic a' = ∑ k ∈ Finset.range a', ((k + 1 : ℕ) : ℚ)⁻¹ := rfl
    linarith
  rw [← Rat.cast_sub, hq, Rat.cast_sum,
    show ((a - a' : ℕ) : ℝ) / (a : ℝ) = ∑ _ ∈ Finset.Ico a' a, (a : ℝ)⁻¹ by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, div_eq_mul_inv]]
  exact Finset.sum_le_sum fun k hk ↦ by
    simpa using inv_anti₀ (by positivity : (0 : ℝ) < (k + 1 : ℕ))
      (by exact_mod_cast (Finset.mem_Ico.mp hk).2 : ((k + 1 : ℕ) : ℝ) ≤ a)

section GreedyDualFitting

variable {ι β : Type*}

/-- Recursive worker for `greedySetCoverPhase`. -/
noncomputable def greedySetCoverPhaseAux [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (S : ι → Finset β) (w : ι → ℝ) : ℕ → Finset β → Finset ι × (β → ℝ) × ℕ
  | 0, _ => (∅, 0, 0)
  | k + 1, remU =>
    if _hU : remU.Nonempty then
      let cand := Finset.univ.filter (fun i ↦ (S i ∩ remU).Nonempty)
      if hc : cand.Nonempty then
        let l := argminFinset cand hc (fun i ↦ w i / ((S i ∩ remU).card : ℝ))
        let cov := S l ∩ remU; let price := w l / (cov.card : ℝ)
        let res := greedySetCoverPhaseAux S w k (remU \ cov)
        (insert l res.1, (fun e ↦ if e ∈ cov then price else res.2.1 e), res.2.2 + 1)
      else (∅, 0, 0)
    else (∅, 0, 0)

/-- Greedy Set Cover phase minimizing `w i / (S i ∩ remU).card`, returning `(I, y)`. -/
noncomputable def greedySetCoverPhase [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (U : Finset β) (S : ι → Finset β) (w : ι → ℝ) : Finset ι × (β → ℝ) :=
  let res := greedySetCoverPhaseAux S w U.card U; (res.1, res.2.1)

/-- Number of iterations executed by `greedySetCoverPhase`. -/
noncomputable def greedySetCoverPhaseSteps [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (U : Finset β) (S : ι → Finset β) (w : ι → ℝ) : ℕ :=
  (greedySetCoverPhaseAux S w U.card U).2.2

private lemma greedySetCoverPhaseAux_step [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (S : ι → Finset β) (w : ι → ℝ) (k : ℕ) (remU : Finset β) (hU : remU.Nonempty)
    (hc : (Finset.univ.filter fun i ↦ (S i ∩ remU).Nonempty).Nonempty) {l : ι}
    (hl : argminFinset (Finset.univ.filter fun i ↦ (S i ∩ remU).Nonempty) hc
      (fun i ↦ w i / ((S i ∩ remU).card : ℝ)) = l) :
    greedySetCoverPhaseAux S w (k + 1) remU =
      let cov := S l ∩ remU; let price := w l / (cov.card : ℝ)
      let res := greedySetCoverPhaseAux S w k (remU \ cov)
      (insert l res.1, (fun e ↦ if e ∈ cov then price else res.2.1 e), res.2.2 + 1) := by
  dsimp [greedySetCoverPhaseAux]; split_ifs; subst hl; rfl

private lemma greedySetCoverPhaseAux_inv [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (S : ι → Finset β) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∀ (fuel : ℕ) (remU : Finset β), remU.card ≤ fuel → IsSetCover remU S Finset.univ →
      let res := greedySetCoverPhaseAux S w fuel remU
      IsSetCover remU S res.1 ∧ res.2.2 ≤ remU.card ∧
        (∀ i ∈ res.1, (S i ∩ remU).Nonempty) ∧
        (∀ e ∈ remU, 0 ≤ res.2.1 e) ∧ (∀ e ∉ remU, res.2.1 e = 0) ∧
        ∑ i ∈ res.1, w i = ∑ e ∈ remU, res.2.1 e ∧
        ∀ i : ι, ∑ e ∈ remU ∩ S i, res.2.1 e ≤ (harmonic (S i ∩ remU).card : ℝ) * w i := by
  intro fuel; induction fuel with
  | zero =>
    intro remU hfuel _; rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hfuel)]
    simp [greedySetCoverPhaseAux, isSetCover_empty]
  | succ k ih =>
    intro remU hfuel hcov; dsimp [greedySetCoverPhaseAux]; split_ifs with hU hc
    · let cand := Finset.univ.filter (fun i ↦ (S i ∩ remU).Nonempty)
      change cand.Nonempty at hc
      let l := argminFinset cand hc (fun i ↦ w i / ((S i ∩ remU).card : ℝ))
      let cov := S l ∩ remU; let price := w l / (cov.card : ℝ); let remU' := remU \ cov
      have hcov_ne : cov.Nonempty := (Finset.mem_filter.mp (argminFinset_mem hc _)).2
      have hcov_sub : cov ⊆ remU := Finset.inter_subset_right
      have hcov_pos : (0 : ℝ) < (cov.card : ℝ) := by exact_mod_cast hcov_ne.card_pos
      have hrem'_lt : remU'.card < remU.card :=
        Finset.card_lt_card (Finset.sdiff_ssubset hcov_sub hcov_ne)
      obtain ⟨hcov_rest, hsteps_rest, hne_rest, hy_nn_rest, hy_out_rest, hsum_rest, hharm_rest⟩ :=
        ih remU' (by omega) (fun e he ↦ (isSetCover_iff.mp hcov) e (Finset.sdiff_subset he))
      set res := greedySetCoverPhaseAux S w k remU'
      have hl_notMem : l ∉ res.1 := fun hl_in ↦ by
        obtain ⟨e₀, he₀⟩ := hne_rest l hl_in
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp he₀).2).2
          (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he₀).1,
            Finset.sdiff_subset (Finset.mem_inter.mp he₀).2⟩)
      have hcov_out : IsSetCover remU S (insert l res.1) := fun e he ↦ by
        by_cases hec : e ∈ cov
        exacts [⟨l, Finset.mem_insert_self _ _, (Finset.mem_inter.mp hec).1⟩,
          let ⟨i, hi, hei⟩ := hcov_rest e (Finset.mem_sdiff.mpr ⟨he, hec⟩)
          ⟨i, Finset.mem_insert_of_mem hi, hei⟩]
      have hne_out : ∀ i ∈ insert l res.1, (S i ∩ remU).Nonempty := fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hi
        exacts [hcov_ne, let ⟨e₀, he₀⟩ := hne_rest i hi; ⟨e₀, Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp he₀).1, Finset.sdiff_subset (Finset.mem_inter.mp he₀).2⟩⟩]
      have hsum_out : ∑ i ∈ insert l res.1, w i =
          ∑ e ∈ remU, if e ∈ cov then price else res.2.1 e := by
        rw [Finset.sum_insert hl_notMem, hsum_rest]
        have hpart : ∑ e ∈ remU, (if e ∈ cov then price else res.2.1 e) =
            ∑ e ∈ cov, price + ∑ e ∈ remU', res.2.1 e := by
          rw [← Finset.sum_sdiff hcov_sub, add_comm]
          exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun e he ↦ by simp [he])
            (Finset.sum_congr rfl fun e he ↦ by simp [(Finset.mem_sdiff.mp he).2])
        rw [hpart, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcov_pos.ne']
      have hharm_out : ∀ i : ι, ∑ e ∈ remU ∩ S i, (if e ∈ cov then price else res.2.1 e) ≤
          (harmonic (S i ∩ remU).card : ℝ) * w i := fun i ↦ by
        let a := (S i ∩ remU).card; let a' := (S i ∩ remU').card
        have ha'a : a' ≤ a := Finset.card_le_card
          (Finset.inter_subset_inter Finset.Subset.rfl Finset.sdiff_subset)
        have hpart_i : remU ∩ S i = (S i ∩ cov) ∪ (remU' ∩ S i) := by
          ext e; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, remU']; tauto
        have hdisj_i : Disjoint (S i ∩ cov) (remU' ∩ S i) := Finset.disjoint_left.mpr fun e h1 h2 ↦
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).2
        have hcard_i : (S i ∩ cov).card + a' = a := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun e h1 h2 ↦
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2)]
          congr 1; ext e; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
        have hc1 : ∑ e ∈ S i ∩ cov, (if e ∈ cov then price else res.2.1 e) =
            ((S i ∩ cov).card : ℝ) * price := by
          rw [Finset.sum_congr rfl fun e he ↦ by
            split_ifs with h
            · rfl
            · exact absurd (Finset.mem_inter.mp he).2 h, Finset.sum_const, nsmul_eq_mul]
        have hc2 : ∑ e ∈ remU' ∩ S i, (if e ∈ cov then price else res.2.1 e) =
            ∑ e ∈ remU' ∩ S i, res.2.1 e := Finset.sum_congr rfl fun e he ↦ by
          simp [(Finset.mem_sdiff.mp (Finset.mem_inter.mp he).1).2]
        rw [hpart_i, Finset.sum_union hdisj_i, hc1, hc2]
        by_cases ha0 : a = 0
        · have ha'0 : a' = 0 := by omega
          have hcov0 : (S i ∩ cov).card = 0 := by omega
          have hre : remU' ∩ S i = ∅ := by
            rw [Finset.inter_comm]; exact Finset.card_eq_zero.mp ha'0
          rw [hcov0, hre]; simp only [Nat.cast_zero, zero_mul, Finset.sum_empty, add_zero]
          exact mul_nonneg (by simpa using rat_harmonic_mono (Nat.zero_le _)) (hw i)
        · have hmin_le := argminFinset_le hc (fun j ↦ w j / ((S j ∩ remU).card : ℝ))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (Nat.pos_of_ne_zero ha0)⟩)
          have h1 : ((S i ∩ cov).card : ℝ) * price ≤ ((a - a' : ℕ) : ℝ) * (w i / (a : ℝ)) :=
            (show (S i ∩ cov).card = a - a' by omega) ▸
              mul_le_mul_of_nonneg_left hmin_le (Nat.cast_nonneg _)
          have h3 : ((a - a' : ℕ) : ℝ) / (a : ℝ) + (harmonic a' : ℝ) ≤ (harmonic a : ℝ) := by
            linarith [nat_sub_div_le_harmonic_sub ha'a]
          exact (add_le_add h1 (hharm_rest i)).trans (le_trans (by
            rw [show ((a - a' : ℕ) : ℝ) * (w i / (a : ℝ)) + (harmonic a' : ℝ) * w i =
              (((a - a' : ℕ) : ℝ) / (a : ℝ) + (harmonic a' : ℝ)) * w i by ring])
            (mul_le_mul_of_nonneg_right h3 (hw i)))
      refine ⟨hcov_out, (Nat.add_le_add_right hsteps_rest 1).trans (by omega), hne_out,
        fun e he ↦ ?_, fun e he ↦ ?_, hsum_out, hharm_out⟩
      · dsimp only; split_ifs with hec
        exacts [div_nonneg (hw l) hcov_pos.le, hy_nn_rest e (Finset.mem_sdiff.mpr ⟨he, hec⟩)]
      · dsimp only; split_ifs with hec
        exacts [absurd (hcov_sub hec) he, hy_out_rest e (fun h ↦ he (Finset.sdiff_subset h))]
    · exfalso
      obtain ⟨i, _, hei⟩ := (isSetCover_iff.mp hcov) hU.choose hU.choose_spec
      exact hc ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨hU.choose, Finset.mem_inter.mpr ⟨hei, hU.choose_spec⟩⟩⟩⟩
    · have hrem : remU = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU; subst hrem
      simp [isSetCover_empty]

/-- **Dual Fitting for Greedy Set Cover**: `greedySetCoverPhase U' S w` runs in `≤ U'.card` steps
with cost `≤ (harmonic g : ℝ) * setCoverOpt U' S w`. -/
theorem greedySetCoverPhase_cost_le [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {U' : Finset β} {S : ι → Finset β} {w : ι → ℝ} {g : ℕ}
    (hw : ∀ i, 0 ≤ w i) (hcard : ∀ i, (S i).card ≤ g) (hfeas : ∃ I : Finset ι, IsSetCover U' S I) :
    IsSetCover U' S (greedySetCoverPhase U' S w).1 ∧ greedySetCoverPhaseSteps U' S w ≤ U'.card ∧
      ∑ i ∈ (greedySetCoverPhase U' S w).1, w i ≤ (harmonic g : ℝ) * setCoverOpt U' S w := by
  obtain ⟨Iopt, hIopt⟩ := hfeas
  have hinv :=
    greedySetCoverPhaseAux_inv S w hw U'.card U' le_rfl (hIopt.mono (Finset.subset_univ _))
  dsimp only at hinv; rcases hinv with ⟨hIcov, hsteps, _, hy_nn, _, hsum_eq, hharm⟩
  refine ⟨hIcov, hsteps, ?_⟩
  set I := (greedySetCoverPhase U' S w).1; set y := (greedySetCoverPhase U' S w).2
  by_cases hU' : U' = ∅
  · subst hU'; have hI0 : I = ∅ := by simp [greedySetCoverPhase, greedySetCoverPhaseAux, I]
    have hh_nn : 0 ≤ (harmonic g : ℝ) := by simpa using rat_harmonic_mono (Nat.zero_le g)
    simpa [hI0] using mul_nonneg hh_nn
      (le_setCoverOpt ⟨Iopt, hIopt⟩ fun _ _ ↦ Finset.sum_nonneg fun i _ ↦ hw i)
  · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hU'
    obtain ⟨i₀, _, he₀S⟩ := hIopt e₀ he₀
    have hg_pos : 0 < g := lt_of_lt_of_le (Finset.card_pos.mpr ⟨e₀, he₀S⟩) (hcard i₀)
    have hhg_pos : (0 : ℝ) < (harmonic g : ℝ) := by
      have h1 : (harmonic 1 : ℝ) ≤ (harmonic g : ℝ) := rat_harmonic_mono hg_pos
      have h1e : (harmonic 1 : ℝ) = 1 := by simp
      linarith
    have hdual_le : ∑ e ∈ U', y e / (harmonic g : ℝ) ≤ setCoverOpt U' S w :=
      le_setCoverOpt ⟨Iopt, hIopt⟩ fun J hJ ↦ by
        have h1 : ∑ e ∈ U', y e / (harmonic g : ℝ) ≤
            ∑ e ∈ U', (y e / (harmonic g : ℝ)) * ((J.filter fun i ↦ e ∈ S i).card : ℝ) :=
          Finset.sum_le_sum fun e he ↦ let ⟨i, hiJ, hei⟩ := hJ e he
            le_mul_of_one_le_right (div_nonneg (hy_nn e he) hhg_pos.le)
              (by exact_mod_cast Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiJ, hei⟩⟩)
        have h2 : ∑ e ∈ U', (y e / (harmonic g : ℝ)) * ((J.filter fun i ↦ e ∈ S i).card : ℝ) =
            ∑ i ∈ J, ∑ e ∈ U' ∩ S i, y e / (harmonic g : ℝ) := by
          rw [sum_filter_inter_swap]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        have h3 : ∑ i ∈ J, ∑ e ∈ U' ∩ S i, y e / (harmonic g : ℝ) ≤ ∑ i ∈ J, w i :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [← Finset.sum_div, div_le_iff₀ hhg_pos, mul_comm (w i)]
            exact (hharm i).trans (mul_le_mul_of_nonneg_right
              (rat_harmonic_mono ((Finset.card_le_card Finset.inter_subset_left).trans (hcard i)))
              (hw i))
        exact h1.trans (h2.symm ▸ h3)
    calc ∑ i ∈ I, w i = ∑ e ∈ U', y e := hsum_eq
      _ = (harmonic g : ℝ) * ∑ e ∈ U', y e / (harmonic g : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ (mul_div_cancel₀ _ hhg_pos.ne').symm
      _ ≤ (harmonic g : ℝ) * setCoverOpt U' S w := mul_le_mul_of_nonneg_left hdual_le hhg_pos.le

/-- Paper's Algorithm 2: `knapsackCoverPhase` then `greedySetCoverPhase`. -/
noncomputable def greedyDualFitApprox [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (U : Finset β) (S : ι → Finset β) (w α : ι → ℝ) (d : ℝ) : Finset ι :=
  let X := (knapsackCoverPhase ∅ w α d).1; X ∪ (greedySetCoverPhase (U \ X.biUnion S) S w).1

/-- Total iteration count of `greedyDualFitApprox`. -/
noncomputable def greedyDualFitApproxSteps [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (U : Finset β) (S : ι → Finset β) (w α : ι → ℝ) (d : ℝ) : ℕ :=
  let X := (knapsackCoverPhase ∅ w α d).1
  knapsackCoverPhaseSteps ∅ w α d + greedySetCoverPhaseSteps (U \ X.biUnion S) S w

/-- Feasibility, iteration bound `≤ m + U.card`, and corrected `(2 + H_g)`-approximation bound
for `greedyDualFitApprox`. -/
theorem greedyDualFitApprox_cost_le [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {U : Finset β} {S : ι → Finset β} {w α : ι → ℝ} {d : ℝ} {g : ℕ}
    (hw : ∀ i, 0 ≤ w i) (hα : ∀ i, 0 ≤ α i) (hcard : ∀ i, (S i).card ≤ g)
    (hfeas : ∃ I : Finset ι, IsSetCoverKTVFeasible U S α d I) :
    IsSetCoverKTVFeasible U S α d (greedyDualFitApprox U S w α d) ∧
      greedyDualFitApproxSteps U S w α d ≤ Fintype.card ι + U.card ∧
      ∑ i ∈ greedyDualFitApprox U S w α d, w i ≤
        (2 + (harmonic g : ℝ)) * setCoverKTVOpt U S w α d := by
  obtain ⟨hd_univ, _⟩ := feasible_univ_bounds hα hfeas; obtain ⟨Iopt, hIopt⟩ := hfeas
  obtain ⟨_, hXd, hk_steps, hySet_nn, hySet_dual, hX_cost⟩ :=
    knapsackCoverPhase_spec (A₀ := (∅ : Finset ι)) hw hα hd_univ
  set X := (knapsackCoverPhase ∅ w α d).1; set ySet := (knapsackCoverPhase ∅ w α d).2
  let U' := U \ X.biUnion S
  obtain ⟨hIcov, hg_steps, hI_cost⟩ := greedySetCoverPhase_cost_le (U' := U') hw hcard
    ⟨Iopt, fun e he ↦ (isSetCoverKTVFeasible_iff.mp hIopt).1 e (Finset.sdiff_subset he)⟩
  set I := (greedySetCoverPhase U' S w).1
  have hcov_all : IsSetCover U S (X ∪ I) := fun e he ↦ by
    by_cases heX : e ∈ X.biUnion S
    exacts [let ⟨i, hiX, hei⟩ := Finset.mem_biUnion.mp heX; ⟨i, Finset.mem_union_left _ hiX, hei⟩,
      let ⟨i, hiI, hei⟩ := hIcov e (Finset.mem_sdiff.mpr ⟨he, heX⟩)
      ⟨i, Finset.mem_union_right _ hiI, hei⟩]
  have hdual1 := kc_phase_dual_opt hα ⟨Iopt, hIopt⟩ hySet_nn hySet_dual
  have hopt_le : setCoverOpt U' S w ≤ setCoverKTVOpt U S w α d := le_setCoverKTVOpt ⟨Iopt, hIopt⟩
    fun J hJ ↦
      setCoverOpt_le fun e he ↦ (isSetCoverKTVFeasible_iff.mp hJ).1 e (Finset.sdiff_subset he)
  rw [Finset.sdiff_empty] at hX_cost
  have hh_nn : 0 ≤ (harmonic g : ℝ) := by simpa using rat_harmonic_mono (Nat.zero_le g)
  have hunion_le : ∑ i ∈ X ∪ I, w i ≤ ∑ i ∈ X, w i + ∑ i ∈ I, w i := by
    rw [← Finset.sum_sdiff (Finset.subset_union_left : X ⊆ X ∪ I),
      show (X ∪ I) \ X = I \ X by ext x; simp, add_comm]
    exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (s := I \ X) (t := I)
      Finset.sdiff_subset fun i _ _ ↦ hw i)
  refine ⟨⟨hcov_all, hXd.trans (Finset.sum_le_sum_of_subset_of_nonneg
      Finset.subset_union_left fun i _ _ ↦ hα i)⟩, ?_, ?_⟩
  · change knapsackCoverPhaseSteps ∅ w α d + greedySetCoverPhaseSteps U' S w ≤
      Fintype.card ι + U.card
    exact Nat.add_le_add (hk_steps.trans (Nat.sub_le _ _))
      (hg_steps.trans (Finset.card_le_card Finset.sdiff_subset))
  · rw [greedyDualFitApprox]; change ∑ i ∈ X ∪ I, w i ≤ _
    have h1 := hunion_le.trans (add_le_add hX_cost hI_cost)
    have h2 := add_le_add (mul_le_mul_of_nonneg_left hdual1 (by norm_num : (0 : ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hopt_le hh_nn)
    linarith

private lemma fin4_greedy_singleton {β : Type*} [DecidableEq β] (e₀ : β) (S : Fin 4 → Finset β)
    (h0 : e₀ ∉ S 0) (h1 : e₀ ∉ S 1) (h2 : e₀ ∈ S 2) (h3 : e₀ ∈ S 3) :
    (greedySetCoverPhase ({e₀} : Finset β) S ![89, 99, 100, 99]).1 = {3} := by
  rw [greedySetCoverPhase, Finset.card_singleton]
  have hne : ({e₀} : Finset β).Nonempty := ⟨e₀, Finset.mem_singleton_self _⟩
  have hcand : (Finset.univ.filter fun i : Fin 4 ↦ (S i ∩ {e₀}).Nonempty) = {2, 3} := by
    ext i; fin_cases i <;> simp [h0, h1, h2, h3]
  have hcd : (Finset.univ.filter fun i : Fin 4 ↦ (S i ∩ {e₀}).Nonempty).Nonempty := by
    rw [hcand]; simp
  have hmin : argminFinset (Finset.univ.filter fun i : Fin 4 ↦ (S i ∩ {e₀}).Nonempty) hcd
      (fun i ↦ (![89, 99, 100, 99] : Fin 4 → ℝ) i / ((S i ∩ {e₀}).card : ℝ)) = 3 := by
    refine argminFinset_eq_of_unique hcd _ (by rw [hcand]; simp) fun j hj hj3 ↦ ?_
    rw [hcand] at hj; rcases Finset.mem_insert.mp hj with rfl | hj'
    · rw [Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr h2),
        Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr h3), Finset.card_singleton]
      norm_num
    · exact absurd (Finset.mem_singleton.mp hj') hj3
  rw [greedySetCoverPhaseAux_step S _ 0 {e₀} hne hcd hmin]; dsimp only
  rw [show ({e₀} : Finset β) \ (S 3 ∩ {e₀}) = ∅ by ext x; simp [h3]]
  simp [greedySetCoverPhaseAux]

private lemma fin4_greedyDualFit_eval {β : Type*} [DecidableEq β] (U : Finset β)
    (S : Fin 4 → Finset β) (e₀ : β) (hrem : U \ ({0, 1} : Finset (Fin 4)).biUnion S = {e₀})
    (h0 : e₀ ∉ S 0) (h1 : e₀ ∉ S 1) (h2 : e₀ ∈ S 2) (h3 : e₀ ∈ S 3) :
    greedyDualFitApprox U S ![89, 99, 100, 99] ![9, 10, 100, 0] 10 = {0, 1, 3} ∧
      ∑ i ∈ greedyDualFitApprox U S ![89, 99, 100, 99] ![9, 10, 100, 0] 10,
        (![89, 99, 100, 99] : Fin 4 → ℝ) i = 287 := by
  have halg : greedyDualFitApprox U S ![89, 99, 100, 99] ![9, 10, 100, 0] 10 = {0, 1, 3} := by
    rw [greedyDualFitApprox, knapsackCoverPhase_fin4_witness]
    rw [hrem, fin4_greedy_singleton e₀ S h0 h1 h2 h3]; ext x; fin_cases x <;> simp
  exact ⟨halg, by rw [halg]; simp; norm_num⟩

/-- Counterexample refuting `max 2 (harmonic g) * OPT` for `greedyDualFitApprox`, proved for
both `g = 1` (`2 * 100 < 287`) and `g = 4`
(`(25 / 12) * 100 < 287`). -/
theorem greedyDualFitApprox_not_max_two_harmonic_approx :
    (let U₁ : Finset (Fin 1) := {0}
     let S₁ : Fin 4 → Finset (Fin 1) := ![∅, ∅, {0}, {0}]
     let w : Fin 4 → ℝ := ![89, 99, 100, 99]
     let α : Fin 4 → ℝ := ![9, 10, 100, 0]
     (∀ i, (S₁ i).card ≤ 1) ∧ setCoverKTVOpt U₁ S₁ w α 10 = 100 ∧
       greedyDualFitApprox U₁ S₁ w α 10 = {0, 1, 3} ∧
       ∑ i ∈ greedyDualFitApprox U₁ S₁ w α 10, w i = 287 ∧
       max 2 (harmonic 1 : ℝ) * setCoverKTVOpt U₁ S₁ w α 10 <
         ∑ i ∈ greedyDualFitApprox U₁ S₁ w α 10, w i) ∧
    (let U₄ : Finset (Fin 4) := Finset.univ
     let S₄ : Fin 4 → Finset (Fin 4) := ![{0, 1, 2}, {0, 1, 2}, {0, 1, 2, 3}, {3}]
     let w : Fin 4 → ℝ := ![89, 99, 100, 99]
     let α : Fin 4 → ℝ := ![9, 10, 100, 0]
     (∀ i, (S₄ i).card ≤ 4) ∧ setCoverKTVOpt U₄ S₄ w α 10 = 100 ∧
       greedyDualFitApprox U₄ S₄ w α 10 = {0, 1, 3} ∧
       ∑ i ∈ greedyDualFitApprox U₄ S₄ w α 10, w i = 287 ∧
       max 2 (harmonic 4 : ℝ) * setCoverKTVOpt U₄ S₄ w α 10 <
         ∑ i ∈ greedyDualFitApprox U₄ S₄ w α 10, w i) := by
  constructor
  · intro U₁ S₁ w α
    have hopt₁ := setCoverKTVOpt_fin4_eq_100 U₁ S₁
      (fun e he ↦ ⟨2, Finset.mem_singleton_self _, by simp [S₁, Finset.mem_singleton.mp he]⟩)
      (fun I hI h2 ↦ by
        obtain ⟨i, hiI, hei⟩ := hI 0 (Finset.mem_singleton_self _)
        fin_cases i <;> [simp [S₁] at hei; simp [S₁] at hei; exact absurd hiI h2; exact hiI])
    obtain ⟨halg₁, hcost₁⟩ := fin4_greedyDualFit_eval U₁ S₁ 0
      (by ext x; fin_cases x; simp [U₁, S₁]) (by simp [S₁]) (by simp [S₁]) (by simp [S₁])
      (by simp [S₁])
    refine ⟨fun i ↦ by fin_cases i <;> decide, hopt₁, halg₁, hcost₁, ?_⟩
    rw [hopt₁, hcost₁, show (harmonic 1 : ℝ) = 1 by simp]; norm_num
  · intro U₄ S₄ w α
    have hopt₄ := setCoverKTVOpt_fin4_eq_100 U₄ S₄
      (fun e _ ↦ ⟨2, Finset.mem_singleton_self _, by fin_cases e <;> simp [S₄]⟩)
      (fun I hI h2 ↦ by
        obtain ⟨i, hiI, hei⟩ := hI 3 (Finset.mem_univ _)
        fin_cases i <;> [simp [S₄] at hei; simp [S₄] at hei; exact absurd hiI h2; exact hiI])
    obtain ⟨halg₄, hcost₄⟩ := fin4_greedyDualFit_eval U₄ S₄ 3
      (by ext x; fin_cases x <;> simp [U₄, S₄]) (by simp [S₄]) (by simp [S₄]) (by simp [S₄])
      (by simp [S₄])
    refine ⟨fun i ↦ by fin_cases i <;> decide, hopt₄, halg₄, hcost₄, ?_⟩
    rw [hopt₄, hcost₄, show (harmonic 4 : ℝ) = 25 / 12 by
      simp [harmonic, Finset.sum_range_succ]; norm_num]; norm_num

end GreedyDualFitting

end Papers.arxiv_2406_01057
