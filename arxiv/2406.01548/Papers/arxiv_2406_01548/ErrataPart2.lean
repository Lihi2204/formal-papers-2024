module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadek Belamfedel Alaoui, Adnane Saoud, "How
   to discretize continuous state-action spaces in Q-learning: A symbolic control approach",
   arXiv:2406.01548 (v1), https://arxiv.org/abs/2406.01548. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Papers.arxiv_2406_01548.CaseStudies
public import Papers.arxiv_2406_01548.ErrataPart1

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries

/-!
# Source Statement Discrepancies and Sharp Counterexamples (Part 2, arXiv:2406.01548v1)

Formal verification of Discrepancies 4–8 in `main.tex`
(`arXiv:2406.01548v1`), with counterexamples on canonical Mathlib carriers and proofs of the
sharp repaired theorems under standard Lean axioms:

1. **Discrepancy 4** (`\label{THM5}`–`\label{Cor3}`): `erratum4_thm5_counterexample`,
   `erratum4_cor3_counterexample`, `symmQErrorBound`, `erratum4_thm5_repaired`,
   `erratum4_cor3_repaired`.
2. **Discrepancy 5**: `paperLipMatrix`, `trueLipMatrix`,
   `erratum5_thm6_stability_counterexample`, `erratum5_thm6_equilibrium_counterexample`,
   `erratum5_thm6_repaired`.
3. **Discrepancy 6**: `erratum6_mountainCar_lipschitz_counterexample`,
   `erratum6_mountainCar_lipschitz_repaired` (stated on `CaseStudies.lean`'s canonical
   `mountainCarState`, `mountainCarAction`, and `mountainCarDyn`).
4. **Discrepancy 7** (Algorithm 3): `undampedTDUpdate`, `watkinsTDUpdate`,
   `erratum7_alg3_missing_td_subtraction`, `erratum7_alg3_lower_reward_typo`.
5. **Discrepancy 8** (Proposition 3 & `\label{Eq6}`): `erratum8_prop3_eq6_counterexample`
   (refuting the printed $\overline{g}(s, \pi(s))$/$\underline{g}(s, \pi(s))$ stage-reward and
   $\max_{a'}$ continuation formulas on a compact Lipschitz symbolic plant, paired with the sharp
   repairs `prop3_symPolicyQConsistency` and `symPolicyQBellmanEq` in `SymbolicAbstraction.lean`).
-/

@[expose] public section
noncomputable section

open Matrix
open scoped BigOperators Topology Matrix

namespace Papers.arxiv_2406_01548

/-! ### Discrepancy 4: Discretization Tightness Bound and Precision Corollary -/

section Discrepancy4

private abbrev erratum4State : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 2)
private abbrev erratum4Action : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 1)
private abbrev erratum4S0 : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 1)
private abbrev erratum4S1 : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 1) (fun _ ↦ 2)
private abbrev erratum4SD : Set (Set (Fin 1 → ℝ)) := {erratum4S0, erratum4S1}
private abbrev erratum4A0 : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 1)
private abbrev erratum4AD : Set (Set (Fin 1 → ℝ)) := {erratum4A0}
private abbrev erratum4Dyn (ξ _ : Fin 1 → ℝ) : Fin 1 → ℝ := fun _ ↦ 1 / 2 * ξ 0 + 5 / 8
private abbrev erratum4Rew (ξ _ : Fin 1 → ℝ) : ℝ := ξ 0
private abbrev e4Adm := enabledInputs erratum4State erratum4Action erratum4Dyn
private abbrev e4Lo (η μ : ℝ) := symmLowerQIter erratum4State erratum4SD erratum4AD
  erratum4Dyn erratum4Rew (1 / 2) 0 η μ (1 / 2) (fun _ _ ↦ 0)
private abbrev e4Hi (η μ : ℝ) := symmUpperQIter erratum4State erratum4SD erratum4AD
  erratum4Dyn erratum4Rew (1 / 2) 0 η μ (1 / 2) (fun _ _ ↦ 0)

private lemma erratum4_proj_reward_Icc {c d : ℝ} (hcd : c ≤ d) :
    symmLowerReward erratum4Rew (boxCell (fun _ ↦ c) (fun _ ↦ d)) erratum4A0 = c ∧
      symmUpperReward erratum4Rew (boxCell (fun _ ↦ c) (fun _ ↦ d)) erratum4A0 = d := by
  have himg : (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ erratum4Rew p.1 p.2) ''
      (boxCell (fun _ ↦ c) (fun _ ↦ d) ×ˢ erratum4A0) = Set.Icc c d := by
    ext y; simp only [erratum4Rew, erratum4A0, Set.mem_image, Set.mem_prod, Prod.exists,
      mem_boxCell_iff, Fin.forall_fin_one, Set.mem_Icc]
    exact ⟨by rintro ⟨ξ, _, ⟨hξ, _⟩, rfl⟩; exact hξ,
      fun hy ↦ ⟨fun _ ↦ y, 0, ⟨hy, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩⟩
  rw [symmLowerReward_def, symmUpperReward_def, himg, csInf_Icc hcd, csSup_Icc hcd]
  exact ⟨rfl, rfl⟩

private lemma erratum4_enabled_eq {η μ : ℝ} (hη_hi : η ≤ 1) (_ : 0 ≤ μ) :
    symmEnabled erratum4State erratum4AD erratum4Dyn (1 / 2) 0 η μ erratum4S0 = {erratum4A0} ∧
      symmEnabled erratum4State erratum4AD erratum4Dyn (1 / 2) 0 η μ erratum4S1 = {erratum4A0} := by
  have hmid0 : boxMidpoint (boxCell (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)) = fun _ ↦ 1 / 2 := by
    rw [boxMidpoint_boxCell (fun _ ↦ zero_le_one)]; ext _; norm_num
  have hmid1 : boxMidpoint (boxCell (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 2)) = fun _ ↦ 3 / 2 := by
    rw [boxMidpoint_boxCell (fun _ ↦ by norm_num)]; ext _; norm_num
  refine ⟨?_, ?_⟩
  · ext a; simp only [mem_symmEnabled_iff, Set.mem_singleton_iff, and_iff_left_iff_imp]
    rintro rfl y hy; rw [mem_symmReachBall_iff, hmid0] at hy
    have h0 := norm_le_pi_norm (y - erratum4Dyn (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2)) 0
    rw [Pi.sub_apply, Real.norm_eq_abs] at h0
    have hy0 := abs_le.mp (by linarith : |y 0 - 7 / 8| ≤ 1 / 2 * η)
    exact mem_boxCell_iff.mpr fun i ↦ by fin_cases i; dsimp; exact ⟨by linarith, by linarith⟩
  · ext a; simp only [mem_symmEnabled_iff, Set.mem_singleton_iff, and_iff_left_iff_imp]
    rintro rfl y hy; rw [mem_symmReachBall_iff, hmid1, hmid0] at hy
    have h0 := norm_le_pi_norm (y - erratum4Dyn (fun _ ↦ 3 / 2) (fun _ ↦ 1 / 2)) 0
    rw [Pi.sub_apply, Real.norm_eq_abs] at h0
    have hy0 := abs_le.mp (by linarith : |y 0 - 11 / 8| ≤ 1 / 2 * η)
    exact mem_boxCell_iff.mpr fun i ↦ by fin_cases i; dsimp; exact ⟨by linarith, by linarith⟩

private lemma erratum4_witness_values {η μ : ℝ} (hη_lo : 1 / 2 ≤ η) (hη_hi : η ≤ 1) (hμ0 : 0 ≤ μ) :
    symmTrans erratum4SD erratum4Dyn (1 / 2) 0 η μ erratum4S0 erratum4A0 =
        {erratum4S0, erratum4S1} ∧
      e4Lo η μ 2 erratum4S0 erratum4A0 = 0 ∧ e4Hi η μ 2 erratum4S0 erratum4A0 = 2 ∧
      contQIter erratum4Dyn erratum4Rew e4Adm (1 / 2) (fun _ _ ↦ 0) 2 (0 : Fin 1 → ℝ) 0 =
        5 / 16 ∧
      contQIter erratum4Dyn erratum4Rew e4Adm (1 / 2) (fun _ _ ↦ 0) 2 (1 : Fin 1 → ℝ) 0 =
        25 / 16 := by
  have hmid0 : boxMidpoint (boxCell (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)) = fun _ ↦ 1 / 2 := by
    rw [boxMidpoint_boxCell (fun _ ↦ zero_le_one)]; ext _; norm_num
  have hmid1 : boxMidpoint (boxCell (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 2)) = fun _ ↦ 3 / 2 := by
    rw [boxMidpoint_boxCell (fun _ ↦ by norm_num)]; ext _; norm_num
  obtain ⟨ha0_en0, ha0_en1⟩ := erratum4_enabled_eq hη_hi hμ0
  have htrans0 : symmTrans erratum4SD erratum4Dyn (1 / 2) 0 η μ erratum4S0 erratum4A0 =
      {erratum4S0, erratum4S1} := by
    ext s; simp only [mem_symmTrans_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hs, _⟩ ↦ hs, fun hs ↦ ⟨hs, ?_⟩⟩
    rcases hs with rfl | rfl
    · refine ⟨fun _ ↦ 7 / 8, mem_boxCell_iff.mpr fun _ ↦ by norm_num, ?_⟩
      rw [mem_symmReachBall_iff, hmid0, norm_fin1_eq_abs, Pi.sub_apply]
      norm_num [erratum4Dyn]; linarith
    · refine ⟨fun _ ↦ 9 / 8, mem_boxCell_iff.mpr fun _ ↦ by norm_num, ?_⟩
      rw [mem_symmReachBall_iff, hmid0, norm_fin1_eq_abs, Pi.sub_apply]
      norm_num [erratum4Dyn]; linarith
  have hs1_trans1 : erratum4S1 ∈ symmTrans erratum4SD erratum4Dyn (1 / 2) 0 η μ
      erratum4S1 erratum4A0 := by
    refine ⟨Set.mem_insert_of_mem _ rfl, ⟨fun _ ↦ 11 / 8, mem_boxCell_iff.mpr fun _ ↦ by norm_num,
      ?_⟩⟩
    rw [mem_symmReachBall_iff, hmid1, hmid0, norm_fin1_eq_abs, Pi.sub_apply]
    norm_num [erratum4Dyn]; linarith
  obtain ⟨hrew_lo0, hrew_hi0⟩ := erratum4_proj_reward_Icc zero_le_one
  obtain ⟨hrew_lo1, hrew_hi1⟩ := erratum4_proj_reward_Icc (by norm_num : (1 : ℝ) ≤ 2)
  have himg_zero : (fun s' ↦ sSup ((fun _ : Set (Fin 1 → ℝ) ↦ (0 : ℝ)) ''
        symmEnabled erratum4State erratum4AD erratum4Dyn (1 / 2) 0 η μ s')) ''
        symmTrans erratum4SD erratum4Dyn (1 / 2) 0 η μ erratum4S1 erratum4A0 = {0} := by
    ext y; rw [Set.mem_image, Set.mem_singleton_iff]
    refine ⟨?_, fun hy ↦ ⟨erratum4S1, hs1_trans1, by rw [hy, ha0_en1, Set.image_singleton,
      csSup_singleton]⟩⟩
    rintro ⟨s', ⟨rfl | rfl, _⟩, rfl⟩
    · rw [ha0_en0, Set.image_singleton, csSup_singleton]
    · rw [ha0_en1, Set.image_singleton, csSup_singleton]
  have hlo1_0 : e4Lo η μ 1 erratum4S0 erratum4A0 = 0 := by
    rw [e4Lo, symmLowerQIter_succ, hrew_lo0, htrans0]
    simp only [symmLowerQIter_zero, ha0_en0, ha0_en1, Set.image_insert_eq, Set.image_singleton,
      csSup_singleton, csInf_pair]; norm_num
  have hlo1_1 : e4Lo η μ 1 erratum4S1 erratum4A0 = 1 := by
    rw [e4Lo, symmLowerQIter_succ, hrew_lo1]
    simp only [symmLowerQIter_zero, himg_zero, csInf_singleton]; norm_num
  have hhi1_0 : e4Hi η μ 1 erratum4S0 erratum4A0 = 1 := by
    rw [e4Hi, symmUpperQIter_succ, hrew_hi0, htrans0]
    simp only [symmUpperQIter_zero, ha0_en0, ha0_en1, Set.image_insert_eq, Set.image_singleton,
      csSup_singleton, csSup_pair]; norm_num
  have hhi1_1 : e4Hi η μ 1 erratum4S1 erratum4A0 = 2 := by
    rw [e4Hi, symmUpperQIter_succ, hrew_hi1]
    simp only [symmUpperQIter_zero, himg_zero, csSup_singleton]; norm_num
  have hlo2 : e4Lo η μ 2 erratum4S0 erratum4A0 = 0 := by
    rw [e4Lo, symmLowerQIter_succ, hrew_lo0, htrans0]
    simp only [Set.image_insert_eq, Set.image_singleton, ha0_en0, ha0_en1, csSup_singleton]
    change 0 + 1 / 2 * sInf {e4Lo η μ 1 erratum4S0 erratum4A0, e4Lo η μ 1 erratum4S1 erratum4A0} = 0
    rw [hlo1_0, hlo1_1, csInf_pair]; norm_num
  have hhi2 : e4Hi η μ 2 erratum4S0 erratum4A0 = 2 := by
    rw [e4Hi, symmUpperQIter_succ, hrew_hi0, htrans0]
    simp only [Set.image_insert_eq, Set.image_singleton, ha0_en0, ha0_en1, csSup_singleton]
    change 1 + 1 / 2 * sSup {e4Hi η μ 1 erratum4S0 erratum4A0, e4Hi η μ 1 erratum4S1 erratum4A0} = 2
    rw [hhi1_0, hhi1_1, csSup_pair]; norm_num
  have hadm_eq : ∀ ξ ∈ erratum4State, e4Adm ξ = erratum4Action := fun ξ hξ ↦ by
    have hξ0 := (mem_boxCell_iff.mp hξ) 0
    ext v; rw [e4Adm, mem_enabledInputs_iff, mem_boxCell_iff, mem_boxCell_iff,
      Fin.forall_fin_one, Fin.forall_fin_one]
    exact and_iff_left_of_imp fun _ ↦ ⟨by dsimp [erratum4Dyn]; linarith,
      by dsimp [erratum4Dyn]; linarith⟩
  have h0A : (0 : Fin 1 → ℝ) ∈ erratum4Action := mem_boxCell_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hcont1 : ∀ ξ ∈ erratum4State, ∀ v ∈ erratum4Action,
      contQIter erratum4Dyn erratum4Rew e4Adm (1 / 2) (fun _ _ ↦ 0) 1 ξ v = ξ 0 := by
    intro ξ hξ v hv; have hfx : erratum4Dyn ξ v ∈ erratum4State := (hadm_eq ξ hξ ▸ hv).2
    have hne_fx : (e4Adm (erratum4Dyn ξ v)).Nonempty := by
      rw [hadm_eq _ hfx]; exact boxCell_nonempty fun _ ↦ zero_le_one
    obtain ⟨w, hw⟩ := hne_fx
    have himg : (fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) '' e4Adm (erratum4Dyn ξ v) = {0} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun hy ↦ ⟨w, hw, hy.symm⟩⟩
    rw [contQIter_succ]; simp [contQIter_zero, himg]
  have hcont2 : ∀ ξ ∈ erratum4State,
      contQIter erratum4Dyn erratum4Rew e4Adm (1 / 2) (fun _ _ ↦ 0) 2 ξ 0 =
        5 / 4 * ξ 0 + 5 / 16 := by
    intro ξ hξ; have hfx : erratum4Dyn ξ 0 ∈ erratum4State := (hadm_eq ξ hξ ▸ h0A).2
    have himg : (fun v' ↦ contQIter erratum4Dyn erratum4Rew e4Adm (1 / 2)
        (fun _ _ ↦ 0) 1 (erratum4Dyn ξ 0) v') '' e4Adm (erratum4Dyn ξ 0) =
        {1 / 2 * ξ 0 + 5 / 8} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      refine ⟨by rintro ⟨v', hv', rfl⟩; rw [hcont1 _ hfx v' ((hadm_eq _ hfx) ▸ hv')],
        fun hy ↦ ⟨0, (hadm_eq _ hfx).symm ▸ h0A, by rw [hcont1 _ hfx 0 h0A]; exact hy.symm⟩⟩
    rw [contQIter_succ, himg, csSup_singleton]
    change ξ 0 + (1 / 2 : ℝ) * (1 / 2 * ξ 0 + 5 / 8) = 5 / 4 * ξ 0 + 5 / 16; ring
  have h0S : (0 : Fin 1 → ℝ) ∈ erratum4State := mem_boxCell_iff.mpr fun _ ↦ ⟨le_rfl, by norm_num⟩
  have h1S : (1 : Fin 1 → ℝ) ∈ erratum4State :=
    mem_boxCell_iff.mpr fun _ ↦ ⟨zero_le_one, by norm_num⟩
  refine ⟨htrans0, hlo2, hhi2, ?_, ?_⟩
  · rw [hcont2 0 h0S]; norm_num
  · rw [hcont2 1 h1S]; norm_num

private lemma erratum4_sys_props :
    IsDynamicsLipschitz erratum4State (fun _ ↦ erratum4Action) erratum4Dyn (1 / 2) 0 ∧
      IsAdmissibleHausdorffLipschitz erratum4State e4Adm 0 ∧
      IsRewardLipschitz erratum4State (fun _ ↦ erratum4Action) erratum4Rew 1 0 := by
  refine ⟨⟨by norm_num, le_rfl, fun ξ _ ξ' _ _ _ _ _ ↦ ?_⟩,
    isAdmissibleHausdorffLipschitz_enabledInputs_of_invariant _ _ _ fun ξ hξ _ _ ↦ ?_,
    ⟨zero_le_one, le_rfl, fun ξ _ ξ' _ _ _ _ _ ↦ by simpa using norm_le_pi_norm (ξ - ξ') 0⟩⟩
  · have hξ0 : |ξ 0 - ξ' 0| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 0
    rw [norm_fin1_eq_abs (erratum4Dyn ξ _ - erratum4Dyn ξ' _)]
    change |(1 / 2 * ξ 0 + 5 / 8) - (1 / 2 * ξ' 0 + 5 / 8)| ≤ 1 / 2 * ‖ξ - ξ'‖ + 0 * ‖_‖
    rw [show (1 / 2 * ξ 0 + 5 / 8) - (1 / 2 * ξ' 0 + 5 / 8) = 1 / 2 * (ξ 0 - ξ' 0) by ring,
      abs_mul, abs_of_pos (by norm_num)]; linarith
  · have hξ0 := (mem_boxCell_iff.mp hξ) 0
    exact mem_boxCell_iff.mpr fun i ↦ by
      fin_cases i; dsimp [erratum4Dyn]; constructor <;> linarith

/-- Counterexample showing that `|q̲^(k)(s, a) - q̄^(k)(s, a)| ≤ Lξ^(k) η + Lv^(k) μ` fails when
`Δ(s, a)` spans multiple cells on `S = [0, 2] = [0, 1] ∪ [1, 2]`. -/
theorem erratum4_thm5_counterexample :
    let S : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 2)
    let A : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 1)
    let s₀ : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 1)
    let s₁ : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 1) (fun _ ↦ 2)
    let S_D : Set (Set (Fin 1 → ℝ)) := {s₀, s₁}
    let a₀ : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 1)
    let A_D : Set (Set (Fin 1 → ℝ)) := {a₀}
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun ξ _ _ ↦ 1 / 2 * ξ 0 + 5 / 8
    let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun ξ _ ↦ ξ 0
    let q₀ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 0
    let q₀_symm : Set (Fin 1 → ℝ) → Set (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 0
    IsDynamicsLipschitz S (fun _ ↦ A) f (1 / 2) 0 ∧
      IsAdmissibleHausdorffLipschitz S (enabledInputs S A f) 0 ∧
      IsRewardLipschitz S (fun _ ↦ A) g 1 0 ∧ IsQInitLipschitz S (enabledInputs S A f) q₀ 0 0 ∧
      (∀ p ∈ ({(1 / 2, 1 / 2), (1, 1)} : Finset (ℝ × ℝ)),
        symmTrans S_D f (1 / 2) 0 p.1 p.2 s₀ a₀ = {s₀, s₁} ∧
        |symmLowerQIter S S_D A_D f g (1 / 2) 0 p.1 p.2 (1 / 2) q₀_symm 2 s₀ a₀ -
          symmUpperQIter S S_D A_D f g (1 / 2) 0 p.1 p.2 (1 / 2) q₀_symm 2 s₀ a₀| = 2 ∧
        contQLipState (1 / 2) (1 / 2) 0 0 1 0 0 0 2 * p.1 +
          contQLipAction (1 / 2) (1 / 2) 0 0 1 0 0 0 2 * p.2 ≤ 5 / 4 ∧
        contQLipState (1 / 2) (1 / 2) 0 0 1 0 0 0 2 * p.1 +
          contQLipAction (1 / 2) (1 / 2) 0 0 1 0 0 0 2 * p.2 <
          |symmLowerQIter S S_D A_D f g (1 / 2) 0 p.1 p.2 (1 / 2) q₀_symm 2 s₀ a₀ -
            symmUpperQIter S S_D A_D f g (1 / 2) 0 p.1 p.2 (1 / 2) q₀_symm 2 s₀ a₀|) := by
  obtain ⟨hdyn, hadm, hrew⟩ := erratum4_sys_props
  have hL2 : contQLipState (1 / 2) (1 / 2) 0 0 1 0 0 0 2 = 5 / 4 ∧
      contQLipAction (1 / 2) (1 / 2) 0 0 1 0 0 0 2 = 0 := by
    simp [contQLipState_succ, contQLipAction_succ]; norm_num
  refine ⟨hdyn, hadm, hrew, isQInitLipschitz_zero erratum4State _, fun p hp ↦ ?_⟩
  have hgen : ∀ η μ : ℝ, 1 / 2 ≤ η → η ≤ 1 → 0 ≤ μ →
      symmTrans erratum4SD erratum4Dyn (1 / 2) 0 η μ erratum4S0 erratum4A0 =
        {erratum4S0, erratum4S1} ∧
      |e4Lo η μ 2 erratum4S0 erratum4A0 - e4Hi η μ 2 erratum4S0 erratum4A0| = 2 ∧
      (5 / 4 * η + 0 * μ ≤ 5 / 4 ∧
        5 / 4 * η + 0 * μ <
          |e4Lo η μ 2 erratum4S0 erratum4A0 - e4Hi η μ 2 erratum4S0 erratum4A0|) := by
    intro η μ h1 h2 h3; obtain ⟨htr, hlo, hhi, _, _⟩ := erratum4_witness_values h1 h2 h3
    rw [htr, hlo, hhi]; refine ⟨rfl, by norm_num, by linarith, ?_⟩; norm_num; linarith
  rw [hL2.1, hL2.2]
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact hgen (1 / 2) (1 / 2) le_rfl (by norm_num) (by norm_num)
  · rcases Finset.mem_singleton.mp hp with rfl
    exact hgen 1 1 (by norm_num) le_rfl zero_le_one

/-- Counterexample showing that the $\varepsilon$-precision corollary fails for
`ε = Lξ^max η + Lv^max μ` on the two-cell system for both `(1/2, 1/2)` and `(1, 1)`. -/
theorem erratum4_cor3_counterexample :
    let S : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 2)
    let A : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 1)
    let s₀ : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 1)
    let s₁ : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 1) (fun _ ↦ 2)
    let S_D : Set (Set (Fin 1 → ℝ)) := {s₀, s₁}
    let a₀ : Set (Fin 1 → ℝ) := boxCell (fun _ ↦ 0) (fun _ ↦ 1)
    let A_D : Set (Set (Fin 1 → ℝ)) := {a₀}
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun ξ _ _ ↦ 1 / 2 * ξ 0 + 5 / 8
    let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun ξ _ ↦ ξ 0
    let q₀ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 0
    let q₀_symm : Set (Fin 1 → ℝ) → Set (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 0
    let LξMax : ℝ := 5 / 4; let LvMax : ℝ := 0
    (∀ k ∈ ({1, 2} : Finset ℕ),
      contQLipState (1 / 2) (1 / 2) 0 0 1 0 0 0 k ≤ LξMax ∧
      contQLipAction (1 / 2) (1 / 2) 0 0 1 0 0 0 k ≤ LvMax) ∧
    (∀ p ∈ ({(1 / 2, 1 / 2), (1, 1)} : Finset (ℝ × ℝ)),
      let ε : ℝ := LξMax * p.1 + LvMax * p.2
      0 < ε ∧ LξMax * p.1 + LvMax * p.2 ≤ ε ∧
      (0 : Fin 1 → ℝ) ∈ s₀ ∧ (1 : Fin 1 → ℝ) ∈ s₀ ∧ (0 : Fin 1 → ℝ) ∈ a₀ ∧
      ε < |symmLowerQIter S S_D A_D f g (1 / 2) 0 p.1 p.2 (1 / 2) q₀_symm 2 s₀ a₀ -
        symmUpperQIter S S_D A_D f g (1 / 2) 0 p.1 p.2 (1 / 2) q₀_symm 2 s₀ a₀| ∧
      ε < |contQIter f g (enabledInputs S A f) (1 / 2) q₀ 2 (0 : Fin 1 → ℝ) 0 -
        symmUpperQIter S S_D A_D f g (1 / 2) 0 p.1 p.2 (1 / 2) q₀_symm 2 s₀ a₀| ∧
      ε < |symmLowerQIter S S_D A_D f g (1 / 2) 0 p.1 p.2 (1 / 2) q₀_symm 2 s₀ a₀ -
        contQIter f g (enabledInputs S A f) (1 / 2) q₀ 2 (1 : Fin 1 → ℝ) 0|) := by
  have hL1 : contQLipState (1 / 2) (1 / 2) 0 0 1 0 0 0 1 = 1 := by simp [contQLipState_succ]
  have hL2 : contQLipState (1 / 2) (1 / 2) 0 0 1 0 0 0 2 = 5 / 4 := by
    simp [contQLipState_succ, contQLipAction_succ]; norm_num
  have hV1 : contQLipAction (1 / 2) (1 / 2) 0 0 1 0 0 0 1 = 0 := by simp [contQLipAction_succ]
  have hV2 : contQLipAction (1 / 2) (1 / 2) 0 0 1 0 0 0 2 = 0 := by simp [contQLipAction_succ]
  refine ⟨fun k hk ↦ ?_, fun p hp ↦ ?_⟩
  · rcases Finset.mem_insert.mp hk with rfl | hk
    · rw [hL1, hV1]; exact ⟨by norm_num, le_rfl⟩
    · rcases Finset.mem_singleton.mp hk with rfl; rw [hL2, hV2]; exact ⟨le_rfl, le_rfl⟩
  · have h0s : (0 : Fin 1 → ℝ) ∈ erratum4S0 := mem_boxCell_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
    have h1s : (1 : Fin 1 → ℝ) ∈ erratum4S0 := mem_boxCell_iff.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩
    have h0a : (0 : Fin 1 → ℝ) ∈ erratum4A0 := mem_boxCell_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
    have hgen : ∀ η μ : ℝ, 1 / 2 ≤ η → η ≤ 1 → 0 ≤ μ →
        let ε : ℝ := (5 / 4 : ℝ) * η + 0 * μ
        0 < ε ∧ (5 / 4 : ℝ) * η + 0 * μ ≤ ε ∧
        (0 : Fin 1 → ℝ) ∈ erratum4S0 ∧ (1 : Fin 1 → ℝ) ∈ erratum4S0 ∧
        (0 : Fin 1 → ℝ) ∈ erratum4A0 ∧
        ε < |e4Lo η μ 2 erratum4S0 erratum4A0 - e4Hi η μ 2 erratum4S0 erratum4A0| ∧
        ε < |contQIter erratum4Dyn erratum4Rew e4Adm (1 / 2) (fun _ _ ↦ 0) 2 (0 : Fin 1 → ℝ) 0 -
          e4Hi η μ 2 erratum4S0 erratum4A0| ∧
        ε < |e4Lo η μ 2 erratum4S0 erratum4A0 -
          contQIter erratum4Dyn erratum4Rew e4Adm (1 / 2) (fun _ _ ↦ 0) 2 (1 : Fin 1 → ℝ) 0| := by
      intro η μ h1 h2 h3; obtain ⟨_, hlo, hhi, hq0, hq1⟩ := erratum4_witness_values h1 h2 h3
      dsimp only; rw [hlo, hhi, hq0, hq1]
      refine ⟨by linarith, le_rfl, h0s, h1s, h0a, ?_, ?_, ?_⟩ <;> norm_num <;> linarith
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hgen (1 / 2) (1 / 2) le_rfl (by norm_num) (by norm_num)
    · rcases Finset.mem_singleton.mp hp with rfl
      exact hgen 1 1 (by norm_num) le_rfl zero_le_one

/-- Corrected recursive discretization error bound `symmQErrorBound`. -/
def symmQErrorBound (γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ η μ dS dA E₀ : ℝ) : ℕ → ℝ
  | 0 => E₀
  | k + 1 => γ * symmQErrorBound γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ η μ dS dA E₀ k +
      (Lgξ * dS + Lgv * dA) + 2 * γ * (contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k +
        contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * LA) * (Lfξ * η + Lfv * μ)
/-- Base step of `symmQErrorBound` at `k = 0`. -/
@[simp, grind =] theorem symmQErrorBound_zero (γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ η μ dS dA E₀ : ℝ) :
    symmQErrorBound γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ η μ dS dA E₀ 0 = E₀ := rfl
/-- Recursive step of `symmQErrorBound` at `k + 1`. -/
@[simp, grind =] theorem symmQErrorBound_succ (γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ η μ dS dA E₀ : ℝ)
    (k : ℕ) : symmQErrorBound γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ η μ dS dA E₀ (k + 1) =
      γ * symmQErrorBound γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ η μ dS dA E₀ k + (Lgξ * dS + Lgv * dA) +
        2 * γ * (contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k +
          contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * LA) * (Lfξ * η + Lfv * μ) := rfl

private lemma symmReward_diff_le {n m : ℕ} {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {Lgξ Lgv dS dA : ℝ}
    (hg : IsRewardLipschitz S (fun _ ↦ A) g Lgξ Lgv)
    {s : Set (Fin n → ℝ)} (hsS : s ⊆ S) {a : Set (Fin m → ℝ)} (haA : a ⊆ A)
    (hs_diam : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ dS) (ha_diam : ∀ u ∈ a, ∀ w ∈ a, ‖u - w‖ ≤ dA)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ s) {v : Fin m → ℝ} (hv : v ∈ a) :
    symmUpperReward g s a - g ξ v ≤ Lgξ * dS + Lgv * dA ∧
      g ξ v - symmLowerReward g s a ≤ Lgξ * dS + Lgv * dA := by
  let fn : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun p ↦ g p.1 p.2
  have hne : (s ×ˢ a).Nonempty := ⟨⟨ξ, v⟩, ⟨hξ, hv⟩⟩; refine ⟨?_, ?_⟩
  · have hhi : symmUpperReward g s a ≤ g ξ v + (Lgξ * dS + Lgv * dA) := by
      refine csSup_le (hne.image fn) ?_
      rintro _ ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩; change x ∈ s at hx; change u ∈ a at hu
      have hlip := hg.bound (hsS hx) (hsS hξ) (haA hu) (haA hv)
      have h1 := mul_le_mul_of_nonneg_left (hs_diam x hx ξ hξ) hg.nonneg_state
      have h2 := mul_le_mul_of_nonneg_left (ha_diam u hu v hv) hg.nonneg_action
      have hpt : g x u ≤ g ξ v + (Lgξ * dS + Lgv * dA) := by linarith [(abs_le.mp hlip).2]
      exact hpt
    linarith
  · have hlo : g ξ v - (Lgξ * dS + Lgv * dA) ≤ symmLowerReward g s a := by
      refine le_csInf (hne.image fn) ?_
      rintro _ ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩; change x ∈ s at hx; change u ∈ a at hu
      have hlip := hg.bound (hsS hx) (hsS hξ) (haA hu) (haA hv)
      have h1 := mul_le_mul_of_nonneg_left (hs_diam x hx ξ hξ) hg.nonneg_state
      have h2 := mul_le_mul_of_nonneg_left (ha_diam u hu v hv) hg.nonneg_action
      have hpt : g ξ v - (Lgξ * dS + Lgv * dA) ≤ g x u := by linarith [(abs_le.mp hlip).1]
      exact hpt
    linarith

private lemma symmReach_pair_dist {n m : ℕ} {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    (hf : IsDynamicsLipschitz S (fun _ ↦ A) f Lfξ Lfv)
    {s : Set (Fin n → ℝ)} (hsS : s ⊆ S) {a : Set (Fin m → ℝ)} (haA : a ⊆ A)
    (hs_mid : boxMidpoint s ∈ S) (ha_mid : boxMidpoint a ∈ A)
    (hs_rad : ∀ y ∈ s, ‖y - boxMidpoint s‖ ≤ η) (ha_rad : ∀ u ∈ a, ‖u - boxMidpoint a‖ ≤ μ)
    {ξ xhat : Fin n → ℝ} (hξ : ξ ∈ s) {v : Fin m → ℝ} (hv : v ∈ a)
    (hxhat : xhat ∈ symmReachBall f Lfξ Lfv η μ s a) :
    ‖xhat - f ξ v‖ ≤ 2 * (Lfξ * η + Lfv * μ) := by
  rw [mem_symmReachBall_iff] at hxhat
  have hlip := hf.bound (hsS hξ) hs_mid (haA hv) ha_mid
  have h1 := mul_le_mul_of_nonneg_left (hs_rad ξ hξ) hf.nonneg_state
  have h2 := mul_le_mul_of_nonneg_left (ha_rad v hv) hf.nonneg_action
  have htri := norm_sub_le_norm_sub_add_norm_sub xhat (f (boxMidpoint s) (boxMidpoint a)) (f ξ v)
  rw [norm_sub_rev (f (boxMidpoint s) (boxMidpoint a)) (f ξ v)] at htri; linarith

private lemma symmQ_bellman_spread {n m : ℕ} {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ η μ : ℝ}
    (hγ : 0 ≤ γ) (hne_adm : ∀ ξ ∈ S, (enabledInputs S A f ξ).Nonempty)
    (hcomp_adm : ∀ ξ ∈ S, IsCompact (enabledInputs S A f ξ))
    (hf : IsDynamicsLipschitz S (enabledInputs S A f) f Lfξ Lfv)
    (hA_lip : IsAdmissibleHausdorffLipschitz S (enabledInputs S A f) LA)
    (hg : IsRewardLipschitz S (enabledInputs S A f) g Lgξ Lgv)
    (hq₀ : IsQInitLipschitz S (enabledInputs S A f) q₀ Lξ₀ Lv₀) (k : ℕ)
    {x₁ x₂ : Fin n → ℝ} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    {u₁ : Fin m → ℝ} (hu₁ : u₁ ∈ enabledInputs S A f x₁)
    (hdist : ‖x₁ - x₂‖ ≤ 2 * (Lfξ * η + Lfv * μ)) :
    ∃ u₂ ∈ enabledInputs S A f x₂,
      contQIter f g (enabledInputs S A f) γ q₀ k x₁ u₁ -
        contQIter f g (enabledInputs S A f) γ q₀ k x₂ u₂ ≤
      (contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k +
        contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * LA) * (2 * (Lfξ * η + Lfv * μ)) := by
  have hnonneg_k := contQLip_nonneg hγ hf.nonneg_state hf.nonneg_action hA_lip.nonneg
    hg.nonneg_state hg.nonneg_action hq₀.1 hq₀.2.1 k
  have hC_nonneg : 0 ≤ contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k +
      contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * LA :=
    add_nonneg hnonneg_k.1 (mul_nonneg hnonneg_k.2 hA_lip.nonneg)
  obtain ⟨u₂, hu₂, hu₂_dist⟩ := hA_lip.exists_near hx₁ hx₂ hu₁
  have hqlip := (le_abs_self _).trans (contQIter_lipschitz (g := g) (q₀ := q₀)
    hγ (fun _ _ _ hmem ↦ (mem_enabledInputs_iff.mp hmem).2) hne_adm hcomp_adm
    hf hA_lip hg hq₀ k hx₁ hx₂ hu₁ hu₂)
  have hact := mul_le_mul_of_nonneg_left hu₂_dist hnonneg_k.2
  exact ⟨u₂, hu₂, (by linarith :
    contQIter f g (enabledInputs S A f) γ q₀ k x₁ u₁ -
      contQIter f g (enabledInputs S A f) γ q₀ k x₂ u₂ ≤
    (contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k +
      contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * LA) * ‖x₁ - x₂‖).trans
    (mul_le_mul_of_nonneg_left hdist hC_nonneg)⟩

/-- Sharp repaired discretization error bound with `symmQErrorBound`. -/
theorem erratum4_thm5_repaired {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A : Set (Fin m → ℝ)} {S_D : Set (Set (Fin n → ℝ))} {A_D : Set (Set (Fin m → ℝ))}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {q₀_lo q₀_hi : Set (Fin n → ℝ) → Set (Fin m → ℝ) → ℝ}
    {Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ η μ dS dA E₀ γ : ℝ}
    (hγ : 0 ≤ γ) (hS : IsCompact S) (hA : IsCompact A) (hS_fin : S_D.Finite) (hA_fin : A_D.Finite)
    (hS_sub : ∀ s ∈ S_D, s ⊆ S) (hS_cover : ∀ ξ ∈ S, ∃ s ∈ S_D, ξ ∈ s)
    (hs_ne : ∀ s ∈ S_D, s.Nonempty) (hA_sub : ∀ a ∈ A_D, a ⊆ A) (ha_ne : ∀ a ∈ A_D, a.Nonempty)
    (hs_mid : ∀ s ∈ S_D, boxMidpoint s ∈ S) (ha_mid : ∀ a ∈ A_D, boxMidpoint a ∈ A)
    (hs_rad : ∀ s ∈ S_D, ∀ ξ ∈ s, ‖ξ - boxMidpoint s‖ ≤ η)
    (ha_rad : ∀ a ∈ A_D, ∀ v ∈ a, ‖v - boxMidpoint a‖ ≤ μ)
    (hs_diam : ∀ s ∈ S_D, ∀ ξ ∈ s, ∀ ξ' ∈ s, ‖ξ - ξ'‖ ≤ dS)
    (ha_diam : ∀ a ∈ A_D, ∀ v ∈ a, ∀ v' ∈ a, ‖v - v'‖ ≤ dA)
    (hne_adm : ∀ ξ ∈ S, (enabledInputs S A f ξ).Nonempty)
    (hcomp_adm : ∀ ξ ∈ S, IsCompact (enabledInputs S A f ξ))
    (h_cover_act : ∀ s' ∈ S_D, ∀ ξ' ∈ s', ∀ v' ∈ enabledInputs S A f ξ',
      ∃ a' ∈ symmEnabled S A_D f Lfξ Lfv η μ s', v' ∈ a')
    (hf : IsDynamicsLipschitz S (fun _ ↦ A) f Lfξ Lfv)
    (hA_lip : IsAdmissibleHausdorffLipschitz S (enabledInputs S A f) LA)
    (hg : IsRewardLipschitz S (fun _ ↦ A) g Lgξ Lgv)
    (hq₀ : IsQInitLipschitz S (enabledInputs S A f) q₀ Lξ₀ Lv₀)
    (hinit_lo : ∀ s ∈ S_D, ∀ a ∈ A_D, ∀ ξ ∈ s, ∀ v ∈ a,
      q₀_lo s a ≤ q₀ ξ v ∧ q₀ ξ v - q₀_lo s a ≤ E₀)
    (hinit_hi : ∀ s ∈ S_D, ∀ a ∈ A_D, ∀ ξ ∈ s, ∀ v ∈ a,
      q₀ ξ v ≤ q₀_hi s a ∧ q₀_hi s a - q₀ ξ v ≤ E₀) :
    ∀ k : ℕ, ∀ s ∈ S_D, ∀ a ∈ symmEnabled S A_D f Lfξ Lfv η μ s,
      (∀ ξ ∈ s, ∀ v ∈ a,
        |symmUpperQIter S S_D A_D f g Lfξ Lfv η μ γ q₀_hi k s a -
            contQIter f g (enabledInputs S A f) γ q₀ k ξ v| ≤
          symmQErrorBound γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ η μ dS dA E₀ k ∧
        |contQIter f g (enabledInputs S A f) γ q₀ k ξ v -
            symmLowerQIter S S_D A_D f g Lfξ Lfv η μ γ q₀_lo k s a| ≤
          symmQErrorBound γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ η μ dS dA E₀ k) ∧
      |symmLowerQIter S S_D A_D f g Lfξ Lfv η μ γ q₀_lo k s a -
          symmUpperQIter S S_D A_D f g Lfξ Lfv η μ γ q₀_hi k s a| ≤
        2 * symmQErrorBound γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ η μ dS dA E₀ k := by
  have h_en_ne : ∀ s ∈ S_D, (symmEnabled S A_D f Lfξ Lfv η μ s).Nonempty := by
    intro s hs; obtain ⟨ξ, hξ⟩ := hs_ne s hs; obtain ⟨v, hv⟩ := hne_adm ξ (hS_sub s hs hξ)
    obtain ⟨a, ha, _⟩ := h_cover_act s hs ξ hξ v hv; exact ⟨a, ha⟩
  have hf_adm : IsDynamicsLipschitz S (enabledInputs S A f) f Lfξ Lfv :=
    ⟨hf.1, hf.2.1, fun ξ hξ ξ' hξ' v hv v' hv' ↦ hf.bound hξ hξ' hv.1 hv'.1⟩
  have hg_adm : IsRewardLipschitz S (enabledInputs S A f) g Lgξ Lgv :=
    ⟨hg.1, hg.2.1, fun ξ hξ ξ' hξ' v hv v' hv' ↦ hg.bound hξ hξ' hv.1 hv'.1⟩
  have hinv_adm : ∀ ξ ∈ S, ∀ v ∈ enabledInputs S A f ξ, f ξ v ∈ S := fun _ _ _ hv ↦ hv.2
  have hsand := erratum3_thm3_repaired hγ hS hA hS_fin hA_fin hS_sub hS_cover hs_ne hA_sub ha_ne
    hs_mid ha_mid hs_rad ha_rad hne_adm h_cover_act hf hg hq₀
    (fun s hs a ha ξ hξ v hv ↦ (hinit_lo s hs a ha ξ hξ v hv).1)
    (fun s hs a ha ξ hξ v hv ↦ (hinit_hi s hs a ha ξ hξ v hv).1)
  have hbound_diff : ∀ k : ℕ, ∀ s ∈ S_D, ∀ a ∈ symmEnabled S A_D f Lfξ Lfv η μ s,
      ∀ ξ ∈ s, ∀ v ∈ a,
        symmUpperQIter S S_D A_D f g Lfξ Lfv η μ γ q₀_hi k s a -
            contQIter f g (enabledInputs S A f) γ q₀ k ξ v ≤
          symmQErrorBound γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ η μ dS dA E₀ k ∧
        contQIter f g (enabledInputs S A f) γ q₀ k ξ v -
            symmLowerQIter S S_D A_D f g Lfξ Lfv η μ γ q₀_lo k s a ≤
          symmQErrorBound γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ η μ dS dA E₀ k := by
    let qHi := symmUpperQIter S S_D A_D f g Lfξ Lfv η μ γ q₀_hi
    let qLo := symmLowerQIter S S_D A_D f g Lfξ Lfv η μ γ q₀_lo
    let qC := contQIter f g (enabledInputs S A f) γ q₀
    let err := symmQErrorBound γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ η μ dS dA E₀
    intro k; induction k with
    | zero =>
        intro s hs a ha ξ hξ v hv; have ha_mem := (mem_symmEnabled_iff.mp ha).1
        exact ⟨(hinit_hi s hs a ha_mem ξ hξ v hv).2, (hinit_lo s hs a ha_mem ξ hξ v hv).2⟩
    | succ k ih =>
        intro s hs a ha ξ hξ v hv; have ha_mem := (mem_symmEnabled_iff.mp ha).1
        obtain ⟨hv_adm, hball⟩ := mem_enabledInputs_of_mem_symmEnabled hS_sub hA_sub
          hs_mid ha_mid hs_rad ha_rad hf hs ha hξ hv
        have hrew_diff := symmReward_diff_le hg (hS_sub s hs) (hA_sub a ha_mem)
          (hs_diam s hs) (ha_diam a ha_mem) hξ hv
        obtain ⟨s₀, hs₀, hfx_s₀⟩ := hS_cover (f ξ v) hv_adm.2
        have htrans_ne : (symmTrans S_D f Lfξ Lfv η μ s a).Nonempty :=
          ⟨s₀, mem_symmTrans_iff.mpr ⟨hs₀, ⟨f ξ v, hfx_s₀, hball⟩⟩⟩
        have hbdd_cont := contQIter_bddAbove (g := g) (q₀ := q₀) hγ hinv_adm hne_adm hcomp_adm
          hf_adm hA_lip hg_adm hq₀ k hv_adm.2
        have herr_succ : err (k + 1) = γ * err k + (Lgξ * dS + Lgv * dA) + 2 * γ *
            (contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k +
              contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * LA) * (Lfξ * η + Lfv * μ) :=
          symmQErrorBound_succ _ _ _ _ _ _ _ _ _ _ _ _ _ k
        have hcont_succ : qC (k + 1) ξ v = g ξ v +
            γ * sSup ((qC k (f ξ v)) '' enabledInputs S A f (f ξ v)) :=
          contQIter_succ _ _ _ _ _ k ξ v
        refine ⟨?_, ?_⟩
        · obtain ⟨s', hs'_tr, a', ha', hstep_hi⟩ :=
            symmUpperStep_eq hS_fin hA_fin h_en_ne htrans_ne k
          obtain ⟨hs', xhat, hxhat_s', hxhat_ball⟩ := mem_symmTrans_iff.mp hs'_tr
          obtain ⟨vhat, hvhat⟩ := ha_ne a' (mem_symmEnabled_iff.mp ha').1
          obtain ⟨hvhat_adm, _⟩ := mem_enabledInputs_of_mem_symmEnabled hS_sub hA_sub
            hs_mid ha_mid hs_rad ha_rad hf hs' ha' hxhat_s' hvhat
          obtain ⟨u', hu', hq_spread⟩ := symmQ_bellman_spread hγ hne_adm hcomp_adm hf_adm hA_lip
            hg_adm hq₀ k (hS_sub s' hs' hxhat_s') hv_adm.2 hvhat_adm
            (symmReach_pair_dist hf (hS_sub s hs) (hA_sub a ha_mem) (hs_mid s hs) (ha_mid a ha_mem)
              (hs_rad s hs) (ha_rad a ha_mem) hξ hv hxhat_ball)
          have hih_hi : qHi k s' a' - qC k xhat vhat ≤ err k :=
            (ih s' hs' a' ha' xhat hxhat_s' vhat hvhat).1
          have hle_sup : qC k (f ξ v) u' ≤ sSup ((qC k (f ξ v)) '' enabledInputs S A f (f ξ v)) :=
            le_csSup hbdd_cont ⟨u', hu', rfl⟩
          have hstep_hi' : qHi (k + 1) s a = symmUpperReward g s a + γ * qHi k s' a' := hstep_hi
          have hmul := mul_le_mul_of_nonneg_left (by linarith :
            qHi k s' a' - sSup ((qC k (f ξ v)) '' enabledInputs S A f (f ξ v)) ≤ err k +
              (contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k +
                contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * LA) *
                (2 * (Lfξ * η + Lfv * μ))) hγ
          change qHi (k + 1) s a - qC (k + 1) ξ v ≤ err (k + 1)
          rw [hstep_hi', hcont_succ, herr_succ]; linarith [hrew_diff.1]
        · obtain ⟨uStar, huStar, huStar_max⟩ := exists_mem_attains_contQIter (g := g) (q₀ := q₀)
            hγ hinv_adm hne_adm hcomp_adm hf_adm hA_lip hg_adm hq₀ k hv_adm.2
          have hsup_eq : sSup ((qC k (f ξ v)) '' enabledInputs S A f (f ξ v)) =
              qC k (f ξ v) uStar :=
            sSup_contQIter_eq_of_isMaxOn hbdd_cont huStar huStar_max
          obtain ⟨s_, hs__tr, hstep_lo⟩ := symmLowerInf_eq hS_fin htrans_ne k
          obtain ⟨hs_, xtilde, hxtilde_s_, hxtilde_ball⟩ := mem_symmTrans_iff.mp hs__tr
          have hxtilde_dist : ‖f ξ v - xtilde‖ ≤ 2 * (Lfξ * η + Lfv * μ) := by
            rw [norm_sub_rev]
            exact symmReach_pair_dist hf (hS_sub s hs) (hA_sub a ha_mem) (hs_mid s hs)
              (ha_mid a ha_mem) (hs_rad s hs) (ha_rad a ha_mem) hξ hv hxtilde_ball
          obtain ⟨vtilde, hvtilde_adm, hq_spread⟩ := symmQ_bellman_spread hγ hne_adm hcomp_adm
            hf_adm hA_lip hg_adm hq₀ k hv_adm.2 (hS_sub s_ hs_ hxtilde_s_) huStar hxtilde_dist
          obtain ⟨atilde, hatilde, hvtilde_atilde⟩ :=
            h_cover_act s_ hs_ xtilde hxtilde_s_ vtilde hvtilde_adm
          have hih_lo : qC k xtilde vtilde - qLo k s_ atilde ≤ err k :=
            (ih s_ hs_ atilde hatilde xtilde hxtilde_s_ vtilde hvtilde_atilde).2
          have hle_sup : qLo k s_ atilde ≤
              sSup ((qLo k s_) '' symmEnabled S A_D f Lfξ Lfv η μ s_) :=
            le_sSup_finite_image (hA_fin.sep _) hatilde
          have hstep_lo' : qLo (k + 1) s a = symmLowerReward g s a +
              γ * sSup ((qLo k s_) '' symmEnabled S A_D f Lfξ Lfv η μ s_) := hstep_lo
          have hmul := mul_le_mul_of_nonneg_left (by linarith :
            qC k (f ξ v) uStar - sSup ((qLo k s_) '' symmEnabled S A_D f Lfξ Lfv η μ s_) ≤ err k +
              (contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k +
                contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * LA) *
                (2 * (Lfξ * η + Lfv * μ))) hγ
          change qC (k + 1) ξ v - qLo (k + 1) s a ≤ err (k + 1)
          rw [hcont_succ, hstep_lo', herr_succ, hsup_eq]; linarith [hrew_diff.2]
  intro k s hs a ha
  refine ⟨fun ξ hξ v hv ↦ ?_, ?_⟩
  · obtain ⟨hs_lo, hs_hi⟩ := hsand k s hs a ha ξ hξ v hv
    obtain ⟨hd_hi, hd_lo⟩ := hbound_diff k s hs a ha ξ hξ v hv
    exact ⟨by rwa [abs_of_nonneg (sub_nonneg.mpr hs_hi)],
      by rwa [abs_of_nonneg (sub_nonneg.mpr hs_lo)]⟩
  · obtain ⟨ξ, hξ⟩ := hs_ne s hs; obtain ⟨v, hv⟩ := ha_ne a (mem_symmEnabled_iff.mp ha).1
    obtain ⟨hs_lo, hs_hi⟩ := hsand k s hs a ha ξ hξ v hv
    obtain ⟨hd_hi, hd_lo⟩ := hbound_diff k s hs a ha ξ hξ v hv
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hs_lo.trans hs_hi))]; linarith

/-- Sharp repaired precision corollary: whenever `2 * symmQErrorBound ... k ≤ ε` on `k ≤ N`, all
three symbolic-to-continuous approximation bounds hold within `ε` on `[0, N]`. -/
theorem erratum4_cor3_repaired {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A : Set (Fin m → ℝ)} {S_D : Set (Set (Fin n → ℝ))} {A_D : Set (Set (Fin m → ℝ))}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {q₀_lo q₀_hi : Set (Fin n → ℝ) → Set (Fin m → ℝ) → ℝ}
    {Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ η μ dS dA E₀ γ ε : ℝ} {N : ℕ}
    (hγ : 0 ≤ γ) (hS : IsCompact S) (hA : IsCompact A) (hS_fin : S_D.Finite) (hA_fin : A_D.Finite)
    (hS_sub : ∀ s ∈ S_D, s ⊆ S) (hS_cover : ∀ ξ ∈ S, ∃ s ∈ S_D, ξ ∈ s)
    (hs_ne : ∀ s ∈ S_D, s.Nonempty) (hA_sub : ∀ a ∈ A_D, a ⊆ A) (ha_ne : ∀ a ∈ A_D, a.Nonempty)
    (hs_mid : ∀ s ∈ S_D, boxMidpoint s ∈ S) (ha_mid : ∀ a ∈ A_D, boxMidpoint a ∈ A)
    (hs_rad : ∀ s ∈ S_D, ∀ ξ ∈ s, ‖ξ - boxMidpoint s‖ ≤ η)
    (ha_rad : ∀ a ∈ A_D, ∀ v ∈ a, ‖v - boxMidpoint a‖ ≤ μ)
    (hs_diam : ∀ s ∈ S_D, ∀ ξ ∈ s, ∀ ξ' ∈ s, ‖ξ - ξ'‖ ≤ dS)
    (ha_diam : ∀ a ∈ A_D, ∀ v ∈ a, ∀ v' ∈ a, ‖v - v'‖ ≤ dA)
    (hne_adm : ∀ ξ ∈ S, (enabledInputs S A f ξ).Nonempty)
    (hcomp_adm : ∀ ξ ∈ S, IsCompact (enabledInputs S A f ξ))
    (h_cover_act : ∀ s' ∈ S_D, ∀ ξ' ∈ s', ∀ v' ∈ enabledInputs S A f ξ',
      ∃ a' ∈ symmEnabled S A_D f Lfξ Lfv η μ s', v' ∈ a')
    (hf : IsDynamicsLipschitz S (fun _ ↦ A) f Lfξ Lfv)
    (hA_lip : IsAdmissibleHausdorffLipschitz S (enabledInputs S A f) LA)
    (hg : IsRewardLipschitz S (fun _ ↦ A) g Lgξ Lgv)
    (hq₀ : IsQInitLipschitz S (enabledInputs S A f) q₀ Lξ₀ Lv₀)
    (hinit_lo : ∀ s ∈ S_D, ∀ a ∈ A_D, ∀ ξ ∈ s, ∀ v ∈ a,
      q₀_lo s a ≤ q₀ ξ v ∧ q₀ ξ v - q₀_lo s a ≤ E₀)
    (hinit_hi : ∀ s ∈ S_D, ∀ a ∈ A_D, ∀ ξ ∈ s, ∀ v ∈ a,
      q₀ ξ v ≤ q₀_hi s a ∧ q₀_hi s a - q₀ ξ v ≤ E₀)
    (hε : ∀ k ≤ N, 2 * symmQErrorBound γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ η μ dS dA E₀ k ≤ ε) :
    ∀ k ≤ N, ∀ s ∈ S_D, ∀ a ∈ symmEnabled S A_D f Lfξ Lfv η μ s,
      |symmLowerQIter S S_D A_D f g Lfξ Lfv η μ γ q₀_lo k s a -
          symmUpperQIter S S_D A_D f g Lfξ Lfv η μ γ q₀_hi k s a| ≤ ε ∧
      ∀ ξ ∈ s, ∀ v ∈ a,
        |contQIter f g (enabledInputs S A f) γ q₀ k ξ v -
            symmUpperQIter S S_D A_D f g Lfξ Lfv η μ γ q₀_hi k s a| ≤ ε ∧
        |symmLowerQIter S S_D A_D f g Lfξ Lfv η μ γ q₀_lo k s a -
            contQIter f g (enabledInputs S A f) γ q₀ k ξ v| ≤ ε := by
  have hmain := erratum4_thm5_repaired hγ hS hA hS_fin hA_fin hS_sub hS_cover hs_ne hA_sub ha_ne
    hs_mid ha_mid hs_rad ha_rad hs_diam ha_diam hne_adm hcomp_adm h_cover_act hf hA_lip hg hq₀
    hinit_lo hinit_hi
  intro k hk s hs a ha
  obtain ⟨hpt, hgap⟩ := hmain k s hs a ha
  have hEk : symmQErrorBound γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ η μ dS dA E₀ k ≤
      2 * symmQErrorBound γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ η μ dS dA E₀ k := by
    have hnonneg : 0 ≤ 2 * symmQErrorBound γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ η μ dS dA E₀ k :=
      (abs_nonneg _).trans hgap
    linarith
  refine ⟨hgap.trans (hε k hk), fun ξ hξ v hv ↦ ?_⟩
  obtain ⟨hhi, hlo⟩ := hpt ξ hξ v hv; rw [abs_sub_comm] at hhi hlo
  exact ⟨hhi.trans (hEk.trans (hε k hk)), hlo.trans (hEk.trans (hε k hk))⟩

end Discrepancy4

/-! ### Discrepancy 5: Lyapunov Matrix and Equilibrium in Lipschitz Stability -/

section Discrepancy5

/-- Erroneous $2 \times 2$ matrix with identical rows `(Lfξ, LA)` used in the un-repaired LMI. -/
def paperLipMatrix (Lfξ LA : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then Lfξ else LA
/-- Definitional unfolding of `paperLipMatrix`. -/
theorem paperLipMatrix_def (Lfξ LA : ℝ) :
    paperLipMatrix Lfξ LA = Matrix.of fun _ j ↦ if j = 0 then Lfξ else LA := rfl
/-- Entrywise evaluation of `paperLipMatrix`. -/
@[simp, grind =] theorem paperLipMatrix_apply (Lfξ LA : ℝ) (i j : Fin 2) :
    paperLipMatrix Lfξ LA i j = if j = 0 then Lfξ else LA := rfl

/-- True rank-1 $2 \times 2$ transition matrix governing `(Lξ^(k), Lv^(k))` in `contQLipPair`. -/
def trueLipMatrix (Lfξ Lfv LA : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Lfξ else LA * Lfξ) else (if j = 0 then Lfv else LA * Lfv)
/-- Definitional unfolding of `trueLipMatrix`. -/
theorem trueLipMatrix_def (Lfξ Lfv LA : ℝ) : trueLipMatrix Lfξ Lfv LA = Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Lfξ else LA * Lfξ) else (if j = 0 then Lfv else LA * Lfv) := rfl
/-- Entrywise evaluation of `trueLipMatrix`. -/
@[simp, grind =] theorem trueLipMatrix_apply (Lfξ Lfv LA : ℝ) (i j : Fin 2) :
    trueLipMatrix Lfξ Lfv LA i j =
      if i = 0 then (if j = 0 then Lfξ else LA * Lfξ) else (if j = 0 then Lfv else LA * Lfv) := rfl

private lemma finsupp_quad_eq_dotProduct (M : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) :
    ((Finsupp.onFinset Finset.univ w fun _ _ ↦ Finset.mem_univ _).sum
      fun i xi ↦ (Finsupp.onFinset Finset.univ w fun _ _ ↦ Finset.mem_univ _).sum
        fun j xj ↦ star xi * M i j * xj) = w ⬝ᵥ (M *ᵥ w) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma posDef_fin2_of_quad {M : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hquad : ∀ x : Fin 2 → ℝ, star x ⬝ᵥ (M *ᵥ x) = a * x 0 ^ 2 + b * x 1 ^ 2)
    (hsymm : M.IsSymm) : M.PosDef := by
  rw [Matrix.PosDef]; refine ⟨hsymm, fun x hx ↦ ?_⟩
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) =
      star (x : Fin 2 → ℝ) ⬝ᵥ (M *ᵥ (x : Fin 2 → ℝ)) := by
    simp [Matrix.mulVec, dotProduct, Finsupp.sum_fintype, Fin.sum_univ_two]; ring
  rw [hsum, hquad]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> tauto
  rcases hne with h0 | h1
  · have hsq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (x 1)]
  · have hsq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg (x 0)]

/-- Counterexample showing `P - γ^2 A_paperᵀ P A_paper > 0` does not imply Lipschitz stability. -/
theorem erratum5_thm6_stability_counterexample :
    let γ : ℝ := 1 / 2; let A_paper : Matrix (Fin 2) (Fin 2) ℝ := paperLipMatrix 0 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    P.PosDef ∧
      (P - γ ^ 2 • A_paperᵀ * P * A_paper).PosDef ∧
      (∀ k : ℕ, (5 : ℝ) ^ k ≤ contQLipAction γ 0 10 1 1 1 0 1 k) ∧
      Filter.Tendsto (fun k : ℕ ↦ contQLipAction γ 0 10 1 1 1 0 1 k)
        Filter.atTop Filter.atTop := by
  intro γ A_paper P
  have hM_pos : (P - γ ^ 2 • A_paperᵀ * P * A_paper).PosDef :=
    posDef_fin2_of_quad zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      (fun x ↦ by
        simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, P, A_paper, γ,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.one_apply, paperLipMatrix_apply]; norm_num; ring)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [P, A_paper, γ, Matrix.mul_apply])
  have hgrow : ∀ k : ℕ, (5 : ℝ) ^ k ≤ contQLipAction γ 0 10 1 1 1 0 1 k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
        rw [contQLipAction_succ, pow_succ']
        have hnonneg := @contQLipState_nonneg (1 / 2) 0 10 1 1 1 0 1 (by norm_num) le_rfl
          (by norm_num) zero_le_one zero_le_one zero_le_one le_rfl zero_le_one k
        have hstep : contQLipAction γ 0 10 1 1 1 0 1 (k + 1) =
            5 * contQLipAction γ 0 10 1 1 1 0 1 k +
              (5 * contQLipState γ 0 10 1 1 1 0 1 k + 1) := by
          simp only [contQLipAction_succ, γ]; ring
        dsimp only [γ]; linarith
  exact ⟨Matrix.PosDef.one, hM_pos, hgrow,
    Filter.tendsto_atTop_mono hgrow (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))⟩

/-- Counterexample showing that even when the LMI holds for both matrices, `Lξ^(k) → 2 ≠ 1`. -/
theorem erratum5_thm6_equilibrium_counterexample :
    let γ : ℝ := 1 / 2; let A_paper : Matrix (Fin 2) (Fin 2) ℝ := paperLipMatrix 1 0
    let A_true : Matrix (Fin 2) (Fin 2) ℝ := trueLipMatrix 1 0 0
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    P.PosDef ∧
      (P - γ ^ 2 • A_paperᵀ * P * A_paper).PosDef ∧
      (P - γ ^ 2 • A_trueᵀ * P * A_true).PosDef ∧
      Filter.Tendsto (fun k : ℕ ↦ contQLipState γ 1 0 0 1 0 0 0 k) Filter.atTop (𝓝 2) ∧
      (2 : ℝ) ≠ 1 := by
  intro γ A_paper A_true P
  have hM_pos : (P - γ ^ 2 • A_paperᵀ * P * A_paper).PosDef :=
    posDef_fin2_of_quad (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
      (fun x ↦ by
        simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, P, A_paper, γ,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.one_apply, paperLipMatrix_apply]; norm_num; ring)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [P, A_paper, γ, Matrix.mul_apply])
  have hM_true_pos : (P - γ ^ 2 • A_trueᵀ * P * A_true).PosDef :=
    posDef_fin2_of_quad (by norm_num : (0 : ℝ) < 3 / 4) zero_lt_one
      (fun x ↦ by
        simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, P, A_true, γ,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.one_apply, trueLipMatrix_apply]; norm_num; ring)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [P, A_true, γ, Matrix.mul_apply])
  have hclosed : ∀ k : ℕ, contQLipState γ 1 0 0 1 0 0 0 k = 2 - 2 * (1 / 2 : ℝ) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [contQLipState_succ, ih]; simp only [γ]; rw [pow_succ']; ring
  have htend : Filter.Tendsto (fun k : ℕ ↦ contQLipState γ 1 0 0 1 0 0 0 k)
      Filter.atTop (𝓝 2) := by
    have hlim : Filter.Tendsto (fun k : ℕ ↦ 2 - 2 * (1 / 2 : ℝ) ^ k) Filter.atTop (𝓝 (2 - 2 * 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
    norm_num at hlim; exact hlim.congr fun k ↦ (hclosed k).symm
  refine ⟨Matrix.PosDef.one, hM_pos, hM_true_pos, htend, by norm_num⟩

private lemma trueLipMatrix_mul_self (Lfξ Lfv LA : ℝ) :
    trueLipMatrix Lfξ Lfv LA * trueLipMatrix Lfξ Lfv LA =
      (Lfξ + LA * Lfv) • trueLipMatrix Lfξ Lfv LA := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trueLipMatrix_apply] <;> ring

private lemma smul_trueLipMatrix_pow_succ (γ Lfξ Lfv LA : ℝ) (k : ℕ) :
    (γ • trueLipMatrix Lfξ Lfv LA) ^ (k + 1) =
      (γ * (γ * (Lfξ + LA * Lfv)) ^ k) • trueLipMatrix Lfξ Lfv LA := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, trueLipMatrix_mul_self, smul_smul,
        smul_smul, pow_succ]; congr 1; ring

private lemma contQLip_error_eq (γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ : ℝ)
    (hρ : 1 - γ * (Lfξ + LA * Lfv) ≠ 0) :
    let ρ : ℝ := γ * (Lfξ + LA * Lfv)
    let LξStar : ℝ := Lgξ + γ * Lfξ * (Lgξ + LA * Lgv) / (1 - ρ)
    let LvStar : ℝ := Lgv + γ * Lfv * (Lgξ + LA * Lgv) / (1 - ρ)
    let d₀ : ℝ := (Lξ₀ - LξStar) + LA * (Lv₀ - LvStar)
    ∀ k : ℕ,
      contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ (k + 1) - LξStar = γ * Lfξ * ρ ^ k * d₀ ∧
      contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ (k + 1) - LvStar = γ * Lfv * ρ ^ k * d₀ := by
  intro ρ LξStar LvStar d₀ k; induction k with
  | zero =>
      simp only [contQLipState_succ, contQLipAction_succ, contQLipState_zero, contQLipAction_zero,
        pow_zero, mul_one]
      exact ⟨by simp only [LξStar, LvStar, d₀, ρ]; field_simp [hρ]; ring,
        by simp only [LξStar, LvStar, d₀, ρ]; field_simp [hρ]; ring⟩
  | succ k ih =>
      obtain ⟨ihξ, ihv⟩ := ih
      have hs_next : contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ (k + 1 + 1) =
          γ * (contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ (k + 1) +
            contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ (k + 1) * LA) * Lfξ + Lgξ := rfl
      have ha_next : contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ (k + 1 + 1) =
          γ * (contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ (k + 1) +
            contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ (k + 1) * LA) * Lfv + Lgv := rfl
      have hstate : contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ (k + 1) =
          LξStar + γ * Lfξ * ρ ^ k * d₀ := by linarith
      have hact : contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ (k + 1) =
          LvStar + γ * Lfv * ρ ^ k * d₀ := by linarith
      rw [hs_next, ha_next, hstate, hact, pow_succ]
      exact ⟨by simp only [LξStar, LvStar, ρ]; field_simp [hρ]; ring,
        by simp only [LξStar, LvStar, ρ]; field_simp [hρ]; ring⟩

/-- Sharp repaired Lipschitz stability theorem via `DiscreteLyapunov`: `Matrix.steinLinearMap`
solvability iff `ρ < 1`, implying `(γ • A).IsSchurStable` and convergence to `(LξStar, LvStar)`. -/
theorem erratum5_thm6_repaired {γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ : ℝ}
    (hγ : 0 ≤ γ) (hLfξ : 0 ≤ Lfξ) (hLfv : 0 ≤ Lfv) (hLA : 0 ≤ LA) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := trueLipMatrix Lfξ Lfv LA
    let ρ : ℝ := γ * (Lfξ + LA * Lfv)
    let LξStar : ℝ := Lgξ + γ * Lfξ * (Lgξ + LA * Lgv) / (1 - ρ)
    let LvStar : ℝ := Lgv + γ * Lfv * (Lgξ + LA * Lgv) / (1 - ρ)
    ((∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧
        (Matrix.steinLinearMap (γ • A) P).PosDef) ↔ ρ < 1) ∧
      ((∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧
        (Matrix.steinLinearMap (γ • A) P).PosDef) →
        (γ • A).IsSchurStable ∧
        Filter.Tendsto (fun k : ℕ ↦ contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k)
          Filter.atTop (𝓝 LξStar) ∧
        Filter.Tendsto (fun k : ℕ ↦ contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k)
          Filter.atTop (𝓝 LvStar)) := by
  intro A ρ LξStar LvStar
  have hρ_nonneg : 0 ≤ ρ := by positivity
  have hiff : (∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧
      (Matrix.steinLinearMap (γ • A) P).PosDef) ↔ ρ < 1 := by
    constructor
    · rintro ⟨P, hP, hLMI⟩
      let w : Fin 2 → ℝ := fun i ↦ if i = 0 then Lfξ else Lfv; by_cases hw : w = 0
      · have h0 : Lfξ = 0 := by simpa [w] using congrFun hw 0
        have h1 : Lfv = 0 := by simpa [w] using congrFun hw 1
        simp [ρ, h0, h1]
      · have heig : (γ • A) *ᵥ w = ρ • w := by
          ext i; fin_cases i
          · simp [w, A, ρ, Matrix.mulVec, dotProduct]; ring
          · simp [w, A, ρ, Matrix.mulVec, dotProduct]; ring
        have hquad : w ⬝ᵥ (Matrix.steinLinearMap (γ • A) P *ᵥ w) =
            (1 - ρ ^ 2) * (w ⬝ᵥ (P *ᵥ w)) := by
          rw [← Matrix.dotProduct_steinLinearMap_mulVec (γ • A) P w, heig,
            Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
        let wf : Fin 2 →₀ ℝ := Finsupp.onFinset Finset.univ w fun _ _ ↦ Finset.mem_univ _
        have hwf : wf ≠ 0 := fun h ↦ hw (funext fun i ↦ by
          have hi := DFunLike.congr_fun h i; simpa [wf] using hi)
        have hpos_lmi : 0 < w ⬝ᵥ (Matrix.steinLinearMap (γ • A) P *ᵥ w) := by
          rw [← finsupp_quad_eq_dotProduct]; exact @hLMI.2 wf hwf
        have hpos_P : 0 < w ⬝ᵥ (P *ᵥ w) := by
          rw [← finsupp_quad_eq_dotProduct]; exact @hP.2 wf hwf
        rw [hquad] at hpos_lmi; have h1m : 0 < 1 - ρ ^ 2 := by nlinarith
        nlinarith
    · intro hρ_lt
      have hschur : (γ • A).IsSchurStable := by
        rw [Matrix.isSchurStable_iff, ← Filter.tendsto_add_atTop_iff_nat 1]
        have ht0 : Filter.Tendsto (fun k : ℕ ↦ (γ * ρ ^ k) • A) Filter.atTop (𝓝 ((γ * 0) • A)) :=
          (tendsto_const_nhds.mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt)).smul_const A
        rw [mul_zero, zero_smul] at ht0
        exact ht0.congr fun k ↦ (smul_trueLipMatrix_pow_succ γ Lfξ Lfv LA k).symm
      obtain ⟨P, Q, hP, hQ, hPQ⟩ :=
        Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mp hschur
      exact ⟨P, hP, hPQ ▸ hQ⟩
  refine ⟨hiff, fun hex ↦ ?_⟩
  have hρ_lt : ρ < 1 := hiff.mp hex; have hρ_ne : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ_lt.ne'
  have hschur : (γ • A).IsSchurStable := by
    obtain ⟨P, hP, hLMI⟩ := hex
    exact Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
      ⟨P, Matrix.steinLinearMap (γ • A) P, hP, hLMI, rfl⟩
  have herr := contQLip_error_eq γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ hρ_ne
  have htρ : Filter.Tendsto (fun k : ℕ ↦ ρ ^ k) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt
  have htend_seq : ∀ (u : ℕ → ℝ) (uStar c : ℝ), (∀ k, u (k + 1) - uStar = c * ρ ^ k) →
      Filter.Tendsto u Filter.atTop (𝓝 uStar) := by
    intro u uStar c hu; rw [← Filter.tendsto_add_atTop_iff_nat 1]
    have hlim : Filter.Tendsto (fun k : ℕ ↦ uStar + c * ρ ^ k) Filter.atTop (𝓝 (uStar + c * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul htρ)
    rw [mul_zero, add_zero] at hlim; exact hlim.congr fun k ↦ by linarith [hu k]
  refine ⟨hschur,
    htend_seq _ LξStar (γ * Lfξ * ((Lξ₀ - LξStar) + LA * (Lv₀ - LvStar))) (fun k ↦ ?_),
    htend_seq _ LvStar (γ * Lfv * ((Lξ₀ - LξStar) + LA * (Lv₀ - LvStar))) (fun k ↦ ?_)⟩
  · rw [(herr k).1]; ring
  · rw [(herr k).2]; ring

end Discrepancy5

/-! ### Discrepancy 6: Mountain Car Lipschitz Constant -/

section Discrepancy6

/-- Counterexample showing `Lfξ = 1.0025` is not an $\ell_\infty$ state Lipschitz constant for
`mountainCarDyn`: at `ξ = (0.01, 0.01)`, `ξ' = (0, 0)`, `v = 0`, the norm difference is `0.02`. -/
theorem erratum6_mountainCar_lipschitz_counterexample :
    let ξ : Fin 2 → ℝ := fun _ ↦ 0.01; let ξ' : Fin 2 → ℝ := 0; let v : Fin 1 → ℝ := 0
    ξ ∈ mountainCarState ∧ ξ' ∈ mountainCarState ∧ v ∈ mountainCarAction ∧
      ‖mountainCarDyn ξ v - mountainCarDyn ξ' v‖ = 0.02 ∧
      1.0025 * ‖ξ - ξ'‖ + 0.001 * ‖v - v‖ < ‖mountainCarDyn ξ v - mountainCarDyn ξ' v‖ ∧
      ¬ IsDynamicsLipschitz mountainCarState (fun _ ↦ mountainCarAction)
          mountainCarDyn 1.0025 0.001 := by
  intro ξ ξ' v
  have hξ : ξ ∈ mountainCarState :=
    (mem_mountainCarState_iff ξ).mpr fun i ↦ by fin_cases i <;> simp [ξ] <;> norm_num
  have hξ' : ξ' ∈ mountainCarState :=
    (mem_mountainCarState_iff ξ').mpr fun i ↦ by fin_cases i <;> simp [ξ'] <;> norm_num
  have hv : v ∈ mountainCarAction := (mem_mountainCarAction_iff v).mpr fun _ ↦ by simp [v]
  have hnorm_ξ : ‖ξ - ξ'‖ = 0.01 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [ξ, ξ'] <;> norm_num
    · have h0 := norm_le_pi_norm (ξ - ξ') 0
      rw [Pi.sub_apply, Real.norm_eq_abs] at h0
      have h0' : (0.01 : ℝ) = |ξ 0 - ξ' 0| := by simp [ξ, ξ']; norm_num
      rw [h0']; exact h0
  have hnorm_dyn : ‖mountainCarDyn ξ v - mountainCarDyn ξ' v‖ = 0.02 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i
      · change |(0.01 + 0.01 : ℝ) - (0 + 0)| ≤ 0.02; norm_num
      · change |(0.01 - 1 / 400 * Real.cos (3 * 0.01) + 1 / 1000 * 0) -
            (0 - 1 / 400 * Real.cos (3 * 0) + 1 / 1000 * 0)| ≤ 0.02
        rw [show (3 * (0 : ℝ)) = 0 by ring, Real.cos_zero]
        have hc1 := Real.abs_cos_le_one (3 * (0.01 : ℝ))
        rw [abs_le] at hc1 ⊢; exact ⟨by linarith, by linarith⟩
    · have h0 := norm_le_pi_norm (mountainCarDyn ξ v - mountainCarDyn ξ' v) 0
      rw [Pi.sub_apply, Real.norm_eq_abs] at h0
      have h0' : (0.02 : ℝ) = |mountainCarDyn ξ v 0 - mountainCarDyn ξ' v 0| := by
        simp [mountainCarDyn_apply, ξ, ξ']; norm_num
      rw [h0']; exact h0
  have hlt : 1.0025 * ‖ξ - ξ'‖ + 0.001 * ‖v - v‖ <
      ‖mountainCarDyn ξ v - mountainCarDyn ξ' v‖ := by
    rw [hnorm_ξ, hnorm_dyn, sub_self, norm_zero]; norm_num
  refine ⟨hξ, hξ', hv, hnorm_dyn, hlt, fun hlip ↦ ?_⟩
  have hle := hlip.bound hξ hξ' hv hv; linarith

/-- Sharp repaired Mountain Car Lipschitz bound: `(Lfξ, Lfv) = (2, 0.001)` holds globally. -/
theorem erratum6_mountainCar_lipschitz_repaired :
    (∀ ξ ξ' : Fin 2 → ℝ, ∀ v v' : Fin 1 → ℝ,
      ‖mountainCarDyn ξ v - mountainCarDyn ξ' v'‖ ≤ 2 * ‖ξ - ξ'‖ + 0.001 * ‖v - v'‖) ∧
    IsDynamicsLipschitz mountainCarState (fun _ ↦ mountainCarAction) mountainCarDyn 2 0.001 := by
  have hglobal : ∀ ξ ξ' : Fin 2 → ℝ, ∀ v v' : Fin 1 → ℝ,
      ‖mountainCarDyn ξ v - mountainCarDyn ξ' v'‖ ≤ 2 * ‖ξ - ξ'‖ + 0.001 * ‖v - v'‖ := by
    intro ξ ξ' v v'
    have h0 : |ξ 0 - ξ' 0| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 0
    have h1 : |ξ 1 - ξ' 1| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 1
    have hu : |v 0 - v' 0| ≤ ‖v - v'‖ := by simpa using norm_le_pi_norm (v - v') 0
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; fin_cases i
    · change |(ξ 0 + ξ 1) - (ξ' 0 + ξ' 1)| ≤ 2 * ‖ξ - ξ'‖ + 0.001 * ‖v - v'‖
      have habs := abs_add_le (ξ 0 - ξ' 0) (ξ 1 - ξ' 1)
      rw [show (ξ 0 + ξ 1) - (ξ' 0 + ξ' 1) = (ξ 0 - ξ' 0) + (ξ 1 - ξ' 1) by ring]
      linarith [norm_nonneg (v - v')]
    · change |(ξ 1 - 1 / 400 * Real.cos (3 * ξ 0) + 1 / 1000 * v 0) -
          (ξ' 1 - 1 / 400 * Real.cos (3 * ξ' 0) + 1 / 1000 * v' 0)| ≤
        2 * ‖ξ - ξ'‖ + 0.001 * ‖v - v'‖
      have hcos : |Real.cos (3 * ξ 0) - Real.cos (3 * ξ' 0)| ≤ 3 * |ξ 0 - ξ' 0| := by
        simpa [← mul_sub, abs_mul] using Real.abs_cos_sub_cos_le (3 * ξ 0) (3 * ξ' 0)
      have habs1 := abs_add_le (ξ 1 - ξ' 1)
        (-1 / 400 * (Real.cos (3 * ξ 0) - Real.cos (3 * ξ' 0)) + 1 / 1000 * (v 0 - v' 0))
      have habs2 := abs_add_le (-1 / 400 * (Real.cos (3 * ξ 0) - Real.cos (3 * ξ' 0)))
        (1 / 1000 * (v 0 - v' 0))
      have hmul1 : |-1 / 400 * (Real.cos (3 * ξ 0) - Real.cos (3 * ξ' 0))| ≤ 0.0075 * ‖ξ - ξ'‖ := by
        rw [abs_mul, show |(-1 / 400 : ℝ)| = 1 / 400 by norm_num]; linarith
      have hmul2 : |1 / 1000 * (v 0 - v' 0)| ≤ 0.001 * ‖v - v'‖ := by
        rw [abs_mul, show |(1 / 1000 : ℝ)| = 1 / 1000 by norm_num]; linarith
      rw [show (ξ 1 - 1 / 400 * Real.cos (3 * ξ 0) + 1 / 1000 * v 0) -
          (ξ' 1 - 1 / 400 * Real.cos (3 * ξ' 0) + 1 / 1000 * v' 0) =
          (ξ 1 - ξ' 1) +
            (-1 / 400 * (Real.cos (3 * ξ 0) - Real.cos (3 * ξ' 0)) +
              1 / 1000 * (v 0 - v' 0)) by ring]
      linarith [norm_nonneg (ξ - ξ')]
  exact ⟨hglobal, ⟨by norm_num, by norm_num, fun ξ _ ξ' _ v _ v' _ ↦ hglobal ξ ξ' v v'⟩⟩

end Discrepancy6

/-! ### Discrepancy 7: Missing TD Subtraction and Lower-Reward Copy-Paste Typo -/

section Discrepancy7

/-- Undamped Q-learning update without subtracting `Q_k`: `Q_{k+1} = Q_k + α_k (g + γ Q_k)`. -/
def undampedTDUpdate (g γ : ℝ) (α : ℕ → ℝ) (q₀ : ℝ) : ℕ → ℝ
  | 0 => q₀
  | k + 1 => undampedTDUpdate g γ α q₀ k + α k * (g + γ * undampedTDUpdate g γ α q₀ k)
/-- Definitional unfolding of `undampedTDUpdate`. -/
theorem undampedTDUpdate_def (g γ : ℝ) (α : ℕ → ℝ) (q₀ : ℝ) :
    undampedTDUpdate g γ α q₀ = Nat.rec q₀ (fun k q ↦ q + α k * (g + γ * q)) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [undampedTDUpdate, ih]
/-- Base step of `undampedTDUpdate`. -/
@[simp, grind =] theorem undampedTDUpdate_zero (g γ : ℝ) (α : ℕ → ℝ) (q₀ : ℝ) :
    undampedTDUpdate g γ α q₀ 0 = q₀ := rfl
/-- Recursive step of `undampedTDUpdate`. -/
@[simp, grind =] theorem undampedTDUpdate_succ (g γ : ℝ) (α : ℕ → ℝ) (q₀ : ℝ) (k : ℕ) :
    undampedTDUpdate g γ α q₀ (k + 1) =
      undampedTDUpdate g γ α q₀ k + α k * (g + γ * undampedTDUpdate g γ α q₀ k) := rfl

/-- Standard damped Watkins Q-learning update: `Q_{k+1} = (1 - α_k) Q_k + α_k (g + γ Q_k)`. -/
def watkinsTDUpdate (g γ : ℝ) (α : ℕ → ℝ) (q₀ : ℝ) : ℕ → ℝ
  | 0 => q₀
  | k + 1 => (1 - α k) * watkinsTDUpdate g γ α q₀ k + α k * (g + γ * watkinsTDUpdate g γ α q₀ k)
/-- Definitional unfolding of `watkinsTDUpdate`. -/
theorem watkinsTDUpdate_def (g γ : ℝ) (α : ℕ → ℝ) (q₀ : ℝ) :
    watkinsTDUpdate g γ α q₀ = Nat.rec q₀ (fun k q ↦ (1 - α k) * q + α k * (g + γ * q)) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [watkinsTDUpdate, ih]
/-- Base step of `watkinsTDUpdate`. -/
@[simp, grind =] theorem watkinsTDUpdate_zero (g γ : ℝ) (α : ℕ → ℝ) (q₀ : ℝ) :
    watkinsTDUpdate g γ α q₀ 0 = q₀ := rfl
/-- Recursive step of `watkinsTDUpdate`. -/
@[simp, grind =] theorem watkinsTDUpdate_succ (g γ : ℝ) (α : ℕ → ℝ) (q₀ : ℝ) (k : ℕ) :
    watkinsTDUpdate g γ α q₀ (k + 1) =
      (1 - α k) * watkinsTDUpdate g γ α q₀ k + α k * (g + γ * watkinsTDUpdate g γ α q₀ k) := rfl

private lemma watkinsTDUpdate_zero_discount_eq (g q₀ : ℝ) (k : ℕ) :
    watkinsTDUpdate g 0 (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) q₀ (k + 1) = g := by
  induction k with
  | zero =>
      simp only [watkinsTDUpdate_succ, watkinsTDUpdate_zero, CharP.cast_eq_zero, zero_add,
        div_one, sub_self, zero_mul, add_zero, one_mul]
  | succ k ih => rw [watkinsTDUpdate_succ, ih]; ring

/-- Divergence witness for the missing `-Q_k` subtraction in the TD error (`g = 1, γ = 0`). -/
theorem erratum7_alg3_missing_td_subtraction (q₀ : ℝ) :
    let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    Filter.Tendsto (undampedTDUpdate 1 0 α q₀) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (watkinsTDUpdate 1 0 α q₀) Filter.atTop (𝓝 1) := by
  intro α
  have hsum_eq : ∀ k : ℕ,
      undampedTDUpdate 1 0 α q₀ k = q₀ + ∑ j ∈ Finset.range k, (1 / ((j : ℝ) + 1)) := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [undampedTDUpdate_succ, ih, Finset.sum_range_succ]; simp [α]; ring
  exact ⟨(tendsto_const_nhds.add_atTop Real.tendsto_sum_range_one_div_nat_succ_atTop).congr
      fun k ↦ (hsum_eq k).symm,
    (Filter.tendsto_add_atTop_iff_nat 1).mp
      (tendsto_const_nhds.congr fun k ↦ (watkinsTDUpdate_zero_discount_eq 1 q₀ k).symm)⟩

/-- Witness for the lower-reward copy-paste typo in the upper Q-table update (`g̲ = 0 < 1 = ḡ`). -/
theorem erratum7_alg3_lower_reward_typo (q₀ : ℝ) :
    let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    Filter.Tendsto (watkinsTDUpdate 0 0 α q₀) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (watkinsTDUpdate 1 0 α q₀) Filter.atTop (𝓝 1) ∧
      (0 : ℝ) ≠ 1 :=
  ⟨(Filter.tendsto_add_atTop_iff_nat 1).mp
      (tendsto_const_nhds.congr fun k ↦ (watkinsTDUpdate_zero_discount_eq 0 q₀ k).symm),
    (erratum7_alg3_missing_td_subtraction q₀).2, zero_ne_one⟩

end Discrepancy7

/-! ### Discrepancy 8: Proposition 3 Stage-Reward Argument and Eq. (6) Continuation Operator -/

section Discrepancy8

/-- Counterexample to the literal printed formulas in Section V-B Proposition 3 (`main.tex`
lines 501–502, printing $\overline{g}(s, \pi(s)), \underline{g}(s, \pi(s))$ instead of
$\overline{g}(s, a), \underline{g}(s, a)$) and Eq. (6) (`\label{Eq6}`, `main.tex` lines 510–511,
additionally printing $\max_{a' \in \mathcal{A}_{\mathrm{D}}(s')}$ instead of evaluating at
$\pi(s')$) on a compact Lipschitz continuous control plant (`S = A = [0, 1]`, 1 state cell,
2 action cells `[0, 1/2]` and `[1/2, 1]`, `f(ξ, v) = 1/2`, `g(ξ, v) = v`, `γ = 1/2`, and
stationary policy `π(0) = 0`), where all standing assumptions hold while the sharp repaired
identities `prop3_symPolicyQConsistency` and `symPolicyQBellmanEq` hold. -/
theorem erratum8_prop3_eq6_counterexample :
    let S : Set (Fin 1 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 1
    let A : Set (Fin 1 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 1
    let cellS : Fin 1 → Set (Fin 1 → ℝ) := fun _ ↦ S
    let centerS : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
    let cellA : Fin 2 → Set (Fin 1 → ℝ) := fun j ↦
      Set.univ.pi fun _ ↦ if j = 0 then Set.Icc 0 (1 / 2) else Set.Icc (1 / 2) 1
    let centerA : Fin 2 → Fin 1 → ℝ := fun j _ ↦ if j = 0 then 1 / 4 else 3 / 4
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ ↦ 1 / 2
    let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ v ↦ v 0
    let E := symEnabled S f 0 0 (1 / 2) (1 / 4) centerS centerA
    let Δ := symTrans cellS f 0 0 (1 / 2) (1 / 4) centerS centerA
    IsCompact S ∧ IsCompact A ∧
      IsDynamicsLipschitz S (fun _ ↦ A) f 0 0 ∧
      IsAdmissibleHausdorffLipschitz S (fun _ ↦ A) 0 ∧
      IsRewardLipschitz S (fun _ ↦ A) g 0 1 ∧
      S = ⋃ i, cellS i ∧ A = ⋃ j, cellA j ∧
      (∀ i, centerS i ∈ cellS i) ∧ (∀ j, centerA j ∈ cellA j) ∧
      (∀ i, ∀ ξ ∈ cellS i, ‖ξ - centerS i‖ ≤ 1 / 2) ∧
      (∀ j, ∀ v ∈ cellA j, ‖v - centerA j‖ ≤ 1 / 4) ∧
      ∃ (hE : ∀ i, (E i).Nonempty) (hE0 : (0 : Fin 2) ∈ E 0) (hE1 : (1 : Fin 2) ∈ E 0)
        (hΔ : ∀ i, ∀ j ∈ E i, (Δ i j).Nonempty)
        (hγ₀ : (0 : ℝ) ≤ 1 / 2) (hγ₁ : (1 / 2 : ℝ) < 1),
        let π : ∀ i : Fin 1, {j : Fin 2 // j ∈ E i} :=
          fun i ↦ ⟨0, Subsingleton.elim 0 i ▸ hE0⟩
        let vMax := symMaxPolicyValue S cellS cellA f g 0 0 (1 / 2) (1 / 4)
          centerS centerA hΔ hγ₀ hγ₁ π
        let vMin := symMinPolicyValue S cellS cellA f g 0 0 (1 / 2) (1 / 4)
          centerS centerA hΔ hγ₀ hγ₁ π
        let qMax := symMaxPolicyQValue S cellS cellA f g 0 0 (1 / 2) (1 / 4)
          centerS centerA hΔ hγ₀ hγ₁ π
        let qMin := symMinPolicyQValue S cellS cellA f g 0 0 (1 / 2) (1 / 4)
          centerS centerA hΔ hγ₀ hγ₁ π
        qMax ⟨0, ⟨1, hE1⟩⟩ ≠
          symRewardMax cellS cellA g 0 (π 0).1 +
            (1 / 2) * (Δ 0 1).sup' (hΔ 0 1 hE1) vMax ∧
        qMin ⟨0, ⟨1, hE1⟩⟩ ≠
          symRewardMin cellS cellA g 0 (π 0).1 +
            (1 / 2) * (Δ 0 1).inf' (hΔ 0 1 hE1) vMin ∧
        qMax ⟨0, π 0⟩ ≠
          symRewardMax cellS cellA g 0 (π 0).1 +
            (1 / 2) * (Δ 0 (π 0).1).sup' (hΔ 0 (π 0).1 (π 0).2) (fun i' ↦
              (E i').attach.sup' (hE i').attach (fun j' ↦ qMax ⟨i', j'⟩)) ∧
        qMin ⟨0, π 0⟩ ≠
          symRewardMin cellS cellA g 0 (π 0).1 +
            (1 / 2) * (Δ 0 (π 0).1).inf' (hΔ 0 (π 0).1 (π 0).2) (fun i' ↦
              (E i').attach.sup' (hE i').attach (fun j' ↦ qMin ⟨i', j'⟩)) := by
  intro S A cellS centerS cellA centerA f g E Δ
  have hScomp : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hAcomp : IsCompact A := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hf : IsDynamicsLipschitz S (fun _ ↦ A) f 0 0 :=
    ⟨le_rfl, le_rfl, fun _ _ _ _ _ _ _ _ ↦ by simp [f]⟩
  have hadm : IsAdmissibleHausdorffLipschitz S (fun _ ↦ A) 0 :=
    isAdmissibleHausdorffLipschitz_const S A
  have hg : IsRewardLipschitz S (fun _ ↦ A) g 0 1 := by
    refine ⟨le_rfl, zero_le_one, fun _ _ _ _ v _ v' _ ↦ ?_⟩
    simpa [g] using norm_le_pi_norm (v - v') 0
  have hcovS : S = ⋃ i, cellS i := by ext x; simp [cellS]
  have hcovA : A = ⋃ j, cellA j := by
    ext v; simp only [A, cellA, Set.mem_univ_pi, Set.mem_iUnion, Set.mem_Icc, Fin.forall_fin_one]
    constructor
    · intro hv
      by_cases hle : v 0 ≤ 1 / 2
      · exact ⟨0, by dsimp; exact ⟨hv.1, hle⟩⟩
      · exact ⟨1, by dsimp; exact ⟨by linarith, hv.2⟩⟩
    · rintro ⟨j, hj⟩
      fin_cases j <;> dsimp at hj <;> exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hcenS : ∀ i, centerS i ∈ cellS i :=
    fun _ ↦ Set.mem_univ_pi.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hcenA : ∀ j, centerA j ∈ cellA j := fun j ↦ by
    refine Set.mem_univ_pi.mpr fun _ ↦ ?_
    fin_cases j <;> dsimp [centerA] <;> rw [Set.mem_Icc] <;> norm_num
  have hradS : ∀ i, ∀ ξ ∈ cellS i, ‖ξ - centerS i‖ ≤ 1 / 2 := by
    intro _ ξ hξ
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
    have hk := Set.mem_univ_pi.mp hξ k
    rw [Set.mem_Icc] at hk
    simpa [centerS, Real.norm_eq_abs] using abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hradA : ∀ j, ∀ v ∈ cellA j, ‖v - centerA j‖ ≤ 1 / 4 := by
    intro j v hv
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
    have hk := Set.mem_univ_pi.mp hv k
    fin_cases j <;> dsimp [cellA, centerA] at hk ⊢ <;> rw [Set.mem_Icc] at hk <;>
      exact abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hreach : ∀ i j, reachBall f 0 0 (1 / 2) (1 / 4) centerS centerA i j ⊆ S := by
    intro i j x hx
    rw [mem_reachBall_iff, dist_eq_norm] at hx
    have h0 : ‖x - f (centerS i) (centerA j)‖ ≤ 0 := by linarith
    have hxeq : x = f (centerS i) (centerA j) := sub_eq_zero.mp (norm_le_zero_iff.mp h0)
    rw [hxeq]
    exact Set.mem_univ_pi.mpr fun _ ↦ ⟨by norm_num [f], by norm_num [f]⟩
  have hE_univ : ∀ i, E i = Finset.univ := symEnabled_eq_univ_of_invariant hreach
  have hE0 : (0 : Fin 2) ∈ E 0 := by rw [hE_univ 0]; exact Finset.mem_univ 0
  have hE1 : (1 : Fin 2) ∈ E 0 := by rw [hE_univ 0]; exact Finset.mem_univ 1
  have hE : ∀ i, (E i).Nonempty := fun i ↦ ⟨0, Subsingleton.elim 0 i ▸ hE0⟩
  have hΔ : ∀ i, ∀ j ∈ E i, (Δ i j).Nonempty :=
    fun _ _ hj ↦ symTrans_nonempty_of_enabled (by norm_num) hcovS hj
  have hcompA : ∀ j, IsCompact (cellA j) := fun j ↦ by
    fin_cases j <;> simpa [cellA] using (isCompact_univ_pi fun _ : Fin 1 ↦ isCompact_Icc)
  have hneA : ∀ j, (cellA j).Nonempty := fun j ↦ ⟨centerA j, hcenA j⟩
  have hsubA : ∀ j, cellA j ⊆ A := fun j v hv ↦ hcovA ▸ Set.mem_iUnion.mpr ⟨j, hv⟩
  have hgMax0 : symRewardMax cellS cellA g 0 0 = 1 / 2 := by
    obtain ⟨ξ, _, v, hv, hmax⟩ := exists_mem_attains_symRewardMax hg ⟨centerS 0, hcenS 0⟩ hScomp
      (hneA 0) (hcompA 0) (hsubS := Set.Subset.rfl) (fun _ _ ↦ hsubA 0)
    have hv0 : g ξ v ≤ 1 / 2 := by
      have h := Set.mem_univ_pi.mp hv 0; dsimp [cellA, g] at h ⊢; rw [Set.mem_Icc] at h
      linarith [h.2]
    have hlow : (1 / 2 : ℝ) ≤ symRewardMax cellS cellA g 0 0 :=
      (symRewardMin_le_reward_le_symRewardMax (cellState := cellS) (i := 0) (j := 0)
        hg hScomp (hcompA 0) Set.Subset.rfl (fun _ _ ↦ hsubA 0) (hcenS 0) (v := fun _ ↦ 1 / 2)
        (Set.mem_univ_pi.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩)).2
    linarith
  have hgMin0 : symRewardMin cellS cellA g 0 0 = 0 := by
    obtain ⟨ξ, _, v, hv, hmin⟩ := exists_mem_attains_symRewardMin hg ⟨centerS 0, hcenS 0⟩ hScomp
      (hneA 0) (hcompA 0) (hsubS := Set.Subset.rfl) (fun _ _ ↦ hsubA 0)
    have hv0 : 0 ≤ g ξ v := by
      have h := Set.mem_univ_pi.mp hv 0; dsimp [cellA, g] at h ⊢; rw [Set.mem_Icc] at h
      linarith [h.1]
    have hupp : symRewardMin cellS cellA g 0 0 ≤ 0 :=
      (symRewardMin_le_reward_le_symRewardMax (cellState := cellS) (i := 0) (j := 0)
        hg hScomp (hcompA 0) Set.Subset.rfl (fun _ _ ↦ hsubA 0) (hcenS 0) (v := fun _ ↦ 0)
        (Set.mem_univ_pi.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩)).1
    linarith
  have hgMax1 : symRewardMax cellS cellA g 0 1 = 1 := by
    obtain ⟨ξ, _, v, hv, hmax⟩ := exists_mem_attains_symRewardMax hg ⟨centerS 0, hcenS 0⟩ hScomp
      (hneA 1) (hcompA 1) (hsubS := Set.Subset.rfl) (fun _ _ ↦ hsubA 1)
    have hv1 : g ξ v ≤ 1 := by
      have h := Set.mem_univ_pi.mp hv 0; dsimp [cellA, g] at h ⊢; rw [Set.mem_Icc] at h
      linarith [h.2]
    have hlow : (1 : ℝ) ≤ symRewardMax cellS cellA g 0 1 :=
      (symRewardMin_le_reward_le_symRewardMax (cellState := cellS) (i := 0) (j := 1)
        hg hScomp (hcompA 1) Set.Subset.rfl (fun _ _ ↦ hsubA 1) (hcenS 0) (v := fun _ ↦ 1)
        (Set.mem_univ_pi.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩)).2
    linarith
  have hgMin1 : symRewardMin cellS cellA g 0 1 = 1 / 2 := by
    obtain ⟨ξ, _, v, hv, hmin⟩ := exists_mem_attains_symRewardMin hg ⟨centerS 0, hcenS 0⟩ hScomp
      (hneA 1) (hcompA 1) (hsubS := Set.Subset.rfl) (fun _ _ ↦ hsubA 1)
    have hv1 : 1 / 2 ≤ g ξ v := by
      have h := Set.mem_univ_pi.mp hv 0; dsimp [cellA, g] at h ⊢; rw [Set.mem_Icc] at h
      linarith [h.1]
    have hupp : symRewardMin cellS cellA g 0 1 ≤ 1 / 2 :=
      (symRewardMin_le_reward_le_symRewardMax (cellState := cellS) (i := 0) (j := 1)
        hg hScomp (hcompA 1) Set.Subset.rfl (fun _ _ ↦ hsubA 1) (hcenS 0) (v := fun _ ↦ 1 / 2)
        (Set.mem_univ_pi.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩)).1
    linarith
  have hsup1 : ∀ (t : Finset (Fin 1)) (ht : t.Nonempty) (F : Fin 1 → ℝ), t.sup' ht F = F 0 := by
    intro t ht F
    have hts : t = {0} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Subsingleton.elim ht.choose 0 ▸ ht.choose_spec, fun x _ ↦ Subsingleton.elim x 0⟩
    subst hts; exact Finset.sup'_singleton F
  have hinf1 : ∀ (t : Finset (Fin 1)) (ht : t.Nonempty) (F : Fin 1 → ℝ), t.inf' ht F = F 0 := by
    intro t ht F
    have hts : t = {0} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Subsingleton.elim ht.choose 0 ▸ ht.choose_spec, fun x _ ↦ Subsingleton.elim x 0⟩
    subst hts; exact Finset.inf'_singleton F
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨hScomp, hAcomp, hf, hadm, hg, hcovS, hcovA, hcenS, hcenA, hradS, hradA,
    hE, hE0, hE1, hΔ, hγ₀, hγ₁, ?_⟩
  intro π vMax vMin qMax qMin
  obtain ⟨hvMax0, hvMin0⟩ := prop2_symPolicyBellmanEq S cellS cellA f g 0 0 (1 / 2) (1 / 4)
    centerS centerA hΔ hγ₀ hγ₁ π 0
  obtain ⟨hqMax_eq, hqMin_eq, _, _⟩ := prop3_symPolicyQConsistency S cellS cellA f g 0 0
    (1 / 2) (1 / 4) centerS centerA hΔ hγ₀ hγ₁ π
  rw [hsup1, show (π 0).1 = 0 from rfl, hgMax0] at hvMax0
  rw [hinf1, show (π 0).1 = 0 from rfl, hgMin0] at hvMin0
  have hvMax_val : vMax 0 = 1 := by dsimp [vMax]; linarith
  have hvMin_val : vMin 0 = 0 := by dsimp [vMin]; linarith
  have hqMax0 : qMax ⟨0, ⟨0, hE0⟩⟩ = 1 := by
    have h := hqMax_eq 0 ⟨0, hE0⟩
    rw [hsup1, hgMax0] at h
    dsimp [qMax, vMax] at hvMax_val ⊢; linarith
  have hqMax1 : qMax ⟨0, ⟨1, hE1⟩⟩ = 3 / 2 := by
    have h := hqMax_eq 0 ⟨1, hE1⟩
    rw [hsup1, hgMax1] at h
    dsimp [qMax, vMax] at hvMax_val ⊢; linarith
  have hqMin0 : qMin ⟨0, ⟨0, hE0⟩⟩ = 0 := by
    have h := hqMin_eq 0 ⟨0, hE0⟩
    rw [hinf1, hgMin0] at h
    dsimp [qMin, vMin] at hvMin_val ⊢; linarith
  have hqMin1 : qMin ⟨0, ⟨1, hE1⟩⟩ = 1 / 2 := by
    have h := hqMin_eq 0 ⟨1, hE1⟩
    rw [hinf1, hgMin1] at h
    dsimp [qMin, vMin] at hvMin_val ⊢; linarith
  have hsupQMax : (E 0).attach.sup' (hE 0).attach (fun j' ↦ qMax ⟨0, j'⟩) = 3 / 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun j' _ ↦ ?_) ?_
    · rcases j' with ⟨j, hj⟩
      fin_cases j <;> dsimp
      · rw [hqMax0]; norm_num
      · rw [hqMax1]
    · have hle := Finset.le_sup' (f := fun j' : {j : Fin 2 // j ∈ E 0} ↦ qMax ⟨0, j'⟩)
        (Finset.mem_attach (E 0) ⟨1, hE1⟩)
      linarith [hqMax1]
  have hsupQMin : (E 0).attach.sup' (hE 0).attach (fun j' ↦ qMin ⟨0, j'⟩) = 1 / 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun j' _ ↦ ?_) ?_
    · rcases j' with ⟨j, hj⟩
      fin_cases j <;> dsimp
      · rw [hqMin0]; norm_num
      · rw [hqMin1]
    · have hle := Finset.le_sup' (f := fun j' : {j : Fin 2 // j ∈ E 0} ↦ qMin ⟨0, j'⟩)
        (Finset.mem_attach (E 0) ⟨1, hE1⟩)
      linarith [hqMin1]
  have hπ0 : π 0 = ⟨0, hE0⟩ := Subtype.ext rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hqMax1, hsup1, show (π 0).1 = 0 from rfl, hgMax0, hvMax_val]; norm_num
  · rw [hqMin1, hinf1, show (π 0).1 = 0 from rfl, hgMin0, hvMin_val]; norm_num
  · rw [hsup1, hsupQMax, hπ0, hqMax0, hgMax0]; norm_num
  · rw [hinf1, hsupQMin, hπ0, hqMin0, hgMin0]; norm_num

end Discrepancy8

end Papers.arxiv_2406_01548

end
