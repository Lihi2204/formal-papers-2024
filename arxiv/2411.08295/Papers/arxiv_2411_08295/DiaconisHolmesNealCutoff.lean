module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Max Hird, Youjia Wang,
   "Improving the Convergence of Markov Chains via Permutations and Projections",
   arXiv:2411.08295v2, https://arxiv.org/abs/2411.08295v2, DOI: https://doi.org/10.1002/rsa.70016.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08295.DiaconisHolmesNealTree

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Section 8.1: Diaconis–Holmes–Neal Permuted-Mixture Entropy Rate and Cutoff

Completes the formalization of Proposition 8.3 (`main_May2025_black.tex:1330–1339`) of
Choi–Hird–Wang (`arXiv:2411.08295`):

* `Papers.«arxiv-2411.08295».asymptoticPermutedMixtureEntropyLowerBound_dhnWalk`:
  unconditionally under standard Lean axioms, proves via finite-depth tree injectivity and
  `Papers.«arxiv-2411.08295».ucEntropy_ge` that the average time-normalized entropy rate of
  $\overline{\mathrm{dhnWalk}_n}(Q_\sigma)^t$ is asymptotically at least $\ln 2$ (in fact
  $\ln(256/121) > \ln 2$).
* `Papers.«arxiv-2411.08295».dhnWalk_permutedMixture_cutoff`:
  deduces the Section 8.1 logarithmic mixing-time bound for `permutedMixture` on `dhnWalk n`
  from `ProbabilityTheory.DubailGeneralPermutedMixtureCutoffHypothesis` (Dubail 2024b,
  `arXiv:2402.03415`, cited in `main_May2025_black.tex:75, 120`).
-/

public section

namespace Papers.arxiv_2411_08295

open scoped BigOperators Matrix Topology Nat
open Finset Filter Matrix ProbabilityTheory PaperLib.ProbabilityTheory

section DiaconisHolmesNealCutoff

private lemma walk_sim_and_inj (n t : ℕ) (ht1 : 1 ≤ t) (σ : Equiv.Perm (Fin (n + 2)))
    (x : Fin (n + 2)) (hx1 : t + 1 ≤ x.val) (hx2 : x.val + t + 1 ≤ n + 1)
    (heval : evalTree σ (buildLayerLoop n t (fun _ ↦ x) [[]] [] 0 t) = true) :
    let anchorMap : UCState → Fin (n + 2) := fun s ↦
      ⟨(((branchAnchor n σ x s.2).val : ℤ) + s.1).toNat % (n + 2), Nat.mod_lt _ (by omega)⟩
    (∀ w : Fin t → Fin 4, walkEval n σ x w = anchorMap (ucEval w)) ∧
    Set.InjOn anchorMap ((univ : Finset (Fin t → Fin 4)).image ucEval : Set UCState) := by
  have hinit_len : ∀ L ∈ ([[]] : List (List (Bool × ℤ))), L.length ≤ 0 := by
    intro L hL; simp only [List.mem_singleton] at hL; subst hL; simp
  have hinit_cov : ∀ L ∈ branchLayers t 0, L ∈ ([[]] : List (List (Bool × ℤ))) := by
    intro L hL; rw [branchLayers_zero] at hL; exact hL
  have hinit_bd : ∀ L ∈ ([[]] : List (List (Bool × ℤ))),
      t + 1 ≤ ((fun _ ↦ x) L).val ∧ ((fun _ ↦ x) L).val + t + 1 ≤ n + 1 := by
    intro L hL; simp only [List.mem_singleton] at hL; subst hL; exact ⟨hx1, hx2⟩
  have hinit_sep : ∀ L₁ ∈ ([[]] : List (List (Bool × ℤ))),
      ∀ L₂ ∈ ([[]] : List (List (Bool × ℤ))), L₁ ≠ L₂ →
        2 * (t : ℤ) < |(((fun _ ↦ x) L₁).val : ℤ) - (((fun _ ↦ x) L₂).val : ℤ)| := by
    intro L₁ h1 L₂ h2 hne
    simp only [List.mem_singleton] at h1 h2
    exact absurd (h1.trans h2.symm) hne
  obtain ⟨ancF, doneF, _, hcovF, hbdF, hsepF, hanchF⟩ :=
    evalTree_buildLayerLoop_true n t σ x t 0 (fun _ ↦ x) [[]] []
      (List.nodup_singleton []) hinit_len hinit_cov hinit_bd hinit_sep
      (fun L hL ↦ by
        simp only [List.mem_singleton] at hL; subst hL; exact (branchAnchor_nil n σ x).symm)
      heval
  have hcov_all : ∀ {L : List (Bool × ℤ)}, L.length ≤ t →
      (∀ q ∈ L, -(t : ℤ) ≤ q.2 ∧ q.2 ≤ (t : ℤ)) → L ∈ doneF := by
    intro L hlen hbd
    exact hcovF L.length hlen L (by simpa using mem_branchLayers_of_bound t L hbd)
  have hbd_of_wt : ∀ {s : UCState}, ucWeight s ≤ t →
      s.2 ∈ doneF ∧ -(t : ℤ) ≤ s.1 ∧ s.1 ≤ (t : ℤ) ∧
      t + 1 ≤ (branchAnchor n σ x s.2).val ∧
      (branchAnchor n σ x s.2).val + t + 1 ≤ n + 1 := by
    intro s hs
    rw [ucWeight_def] at hs
    have hLlen : s.2.length ≤ t := by omega
    have hs1 : -(t : ℤ) ≤ s.1 ∧ s.1 ≤ (t : ℤ) := by omega
    have hLbd : ∀ q ∈ s.2, -(t : ℤ) ≤ q.2 ∧ q.2 ≤ (t : ℤ) := by
      intro q hq
      have hq_le : q.2.natAbs ≤ (s.2.map fun p ↦ p.2.natAbs).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hq)
      omega
    have hL_done := hcov_all hLlen hLbd
    have hbdL := hbdF s.2 hL_done
    rw [hanchF s.2 hL_done] at hbdL
    exact ⟨hL_done, hs1.1, hs1.2, hbdL.1, hbdL.2⟩
  dsimp only
  let anchorMap : UCState → Fin (n + 2) := fun s ↦
    ⟨(((branchAnchor n σ x s.2).val : ℤ) + s.1).toNat % (n + 2), Nat.mod_lt _ (by omega)⟩
  have hsim_gen : ∀ (k : ℕ), k ≤ t → ∀ w : Fin k → Fin 4,
      walkEval n σ x w = anchorMap (ucEval w) := by
    intro k hk
    induction k with
    | zero =>
      intro w
      rw [walkEval_zero, ucEval_zero]
      ext
      have hanch0 : branchAnchor n σ x [] = x := branchAnchor_nil n σ x
      have hval := shift_val_eq (branchAnchor n σ x []) 0
        (by rw [hanch0]; exact hx1) (by rw [hanch0]; exact hx2) (by omega) (by omega)
      dsimp only [anchorMap] at hval ⊢
      rw [hanch0] at hval ⊢
      omega
    | succ k ih =>
      intro w
      let w' : Fin k → Fin 4 := fun i ↦ w i.castSucc
      have hk_le : k ≤ t := by omega
      have hih := ih hk_le w'
      have hwt' : ucWeight (ucEval w') ≤ k := ucWeight_ucEval_le w'
      have hwt_lt : ucWeight (ucEval w') < t := by omega
      have hdata := hbd_of_wt hwt_lt.le
      have ha1 : -(t : ℤ) ≤ (ucEval w').1 ∧ (ucEval w').1 ≤ (t : ℤ) := ⟨hdata.2.1, hdata.2.2.1⟩
      have hw'_val : ((walkEval n σ x w').val : ℤ) =
          ((branchAnchor n σ x (ucEval w').2).val : ℤ) + (ucEval w').1 := by
        rw [hih]
        exact shift_val_eq _ _ hdata.2.2.2.1 hdata.2.2.2.2 ha1.1 ha1.2
      have hw'_bd : 1 ≤ (walkEval n σ x w').val ∧ (walkEval n σ x w').val ≤ n := by
        omega
      have hwt_next : ucWeight (ucEval w) ≤ k + 1 := ucWeight_ucEval_le w
      rw [walkEval_succ, ucEval_succ]
      have hcases : w (Fin.last k) = 0 ∨ w (Fin.last k) = 1 ∨
          w (Fin.last k) = 2 ∨ w (Fin.last k) = 3 := by
        rcases (by omega : (w (Fin.last k)).1 = 0 ∨ (w (Fin.last k)).1 = 1 ∨
          (w (Fin.last k)).1 = 2 ∨ (w (Fin.last k)).1 = 3) with h | h | h | h
        · left; exact Fin.ext h
        · right; left; exact Fin.ext h
        · right; right; left; exact Fin.ext h
        · right; right; right; exact Fin.ext h
      rcases hcases with h | h | h | h
      · rw [h, dhnMixMove_zero, ucMove_zero]
        have hstepL : (dhnStepLeft n (walkEval n σ x w')).val = (walkEval n σ x w').val - 1 := by
          rw [dhnStepLeft_val]; split_ifs <;> omega
        have hwt_l : ucWeight ((ucEval w').1 - 1, (ucEval w').2) ≤ t := by
          simpa [h, ucEval_succ, ucMove_zero] using hwt_next.trans hk
        have hdl := hbd_of_wt hwt_l
        have hright : ((anchorMap ((ucEval w').1 - 1, (ucEval w').2)).val : ℤ) =
            ((branchAnchor n σ x (ucEval w').2).val : ℤ) + ((ucEval w').1 - 1) :=
          shift_val_eq (branchAnchor n σ x (ucEval w').2) ((ucEval w').1 - 1)
            hdata.2.2.2.1 hdata.2.2.2.2 hdl.2.1 hdl.2.2.1
        ext
        zify
        rw [hright, hstepL, Nat.cast_sub hw'_bd.1, Nat.cast_one, hw'_val]
        ring
      · rw [h, dhnMixMove_one, ucMove_one]
        have hstepR : (dhnStepRight n (walkEval n σ x w')).val = (walkEval n σ x w').val + 1 := by
          rw [dhnStepRight_val]; split_ifs <;> omega
        have hwt_r : ucWeight ((ucEval w').1 + 1, (ucEval w').2) ≤ t := by
          simpa [h, ucEval_succ, ucMove_one] using hwt_next.trans hk
        have hdr := hbd_of_wt hwt_r
        have hright : ((anchorMap ((ucEval w').1 + 1, (ucEval w').2)).val : ℤ) =
            ((branchAnchor n σ x (ucEval w').2).val : ℤ) + ((ucEval w').1 + 1) :=
          shift_val_eq (branchAnchor n σ x (ucEval w').2) ((ucEval w').1 + 1)
            hdata.2.2.2.1 hdata.2.2.2.2 hdr.2.1 hdr.2.2.1
        ext
        zify
        rw [hright, hstepR, Nat.cast_add, Nat.cast_one, hw'_val]
        ring
      · rw [h, dhnMixMove_two, ucMove_two]
        have hwalk_eq : walkEval n σ x w' =
            ⟨(((branchAnchor n σ x (ucEval w').2).val : ℤ) + (ucEval w').1).toNat % (n + 2),
              Nat.mod_lt _ (by omega)⟩ := hih
        have hanch_eq : σ (dhnStepLeft n (σ (walkEval n σ x w'))) =
            branchAnchor n σ x ((false, (ucEval w').1) :: (ucEval w').2) := by
          rw [branchAnchor_cons]
          dsimp only
          simp only [Bool.false_eq_true, ↓reduceIte, ← hwalk_eq]
        rw [hanch_eq]
        have hdata2 : ucWeight (0, (false, (ucEval w').1) :: (ucEval w').2) ≤ t := by
          simpa [h, ucEval_succ, ucMove_two] using hwt_next.trans hk
        have hd2 := hbd_of_wt hdata2
        have hright : ((anchorMap (0, (false, (ucEval w').1) :: (ucEval w').2)).val : ℤ) =
            ((branchAnchor n σ x ((false, (ucEval w').1) :: (ucEval w').2)).val : ℤ) + 0 :=
          shift_val_eq
            (branchAnchor n σ x ((false, (ucEval w').1) :: (ucEval w').2)) 0
            hd2.2.2.2.1 hd2.2.2.2.2 (by omega) (by omega)
        ext
        zify
        rw [hright, add_zero]
      · rw [h, dhnMixMove_three, ucMove_three]
        have hwalk_eq : walkEval n σ x w' =
            ⟨(((branchAnchor n σ x (ucEval w').2).val : ℤ) + (ucEval w').1).toNat % (n + 2),
              Nat.mod_lt _ (by omega)⟩ := hih
        have hanch_eq : σ (dhnStepRight n (σ (walkEval n σ x w'))) =
            branchAnchor n σ x ((true, (ucEval w').1) :: (ucEval w').2) := by
          rw [branchAnchor_cons]
          dsimp only
          simp only [↓reduceIte, ← hwalk_eq]
        rw [hanch_eq]
        have hdata2 : ucWeight (0, (true, (ucEval w').1) :: (ucEval w').2) ≤ t := by
          simpa [h, ucEval_succ, ucMove_three] using hwt_next.trans hk
        have hd2 := hbd_of_wt hdata2
        have hright : ((anchorMap (0, (true, (ucEval w').1) :: (ucEval w').2)).val : ℤ) =
            ((branchAnchor n σ x ((true, (ucEval w').1) :: (ucEval w').2)).val : ℤ) + 0 :=
          shift_val_eq
            (branchAnchor n σ x ((true, (ucEval w').1) :: (ucEval w').2)) 0
            hd2.2.2.2.1 hd2.2.2.2.2 (by omega) (by omega)
        ext
        zify
        rw [hright, add_zero]
  refine ⟨hsim_gen t le_rfl, ?_⟩
  intro s₁ hs₁ s₂ hs₂ heq
  rw [mem_coe, mem_image] at hs₁ hs₂
  rcases hs₁ with ⟨w₁, _, rfl⟩
  rcases hs₂ with ⟨w₂, _, rfl⟩
  have hd1 := hbd_of_wt (ucWeight_ucEval_le w₁)
  have hd2 := hbd_of_wt (ucWeight_ucEval_le w₂)
  have hv1 : ((anchorMap (ucEval w₁)).val : ℤ) =
      ((branchAnchor n σ x (ucEval w₁).2).val : ℤ) + (ucEval w₁).1 :=
    shift_val_eq (branchAnchor n σ x (ucEval w₁).2) (ucEval w₁).1
      hd1.2.2.2.1 hd1.2.2.2.2 hd1.2.1 hd1.2.2.1
  have hv2 : ((anchorMap (ucEval w₂)).val : ℤ) =
      ((branchAnchor n σ x (ucEval w₂).2).val : ℤ) + (ucEval w₂).1 :=
    shift_val_eq (branchAnchor n σ x (ucEval w₂).2) (ucEval w₂).1
      hd2.2.2.2.1 hd2.2.2.2.2 hd2.2.1 hd2.2.2.1
  have hval_eq : (anchorMap (ucEval w₁)).val = (anchorMap (ucEval w₂)).val := congrArg Fin.val heq
  by_cases hL : (ucEval w₁).2 = (ucEval w₂).2
  · have h1 : (ucEval w₁).1 = (ucEval w₂).1 := by
      rw [hL] at hv1
      omega
    exact Prod.ext h1 hL
  · have hsep := hsepF (ucEval w₁).2 hd1.1 (ucEval w₂).2 hd2.1 hL
    rw [hanchF _ hd1.1, hanchF _ hd2.1] at hsep
    rcases lt_abs.mp hsep with hsep | hsep <;> omega

/-- Unconditional asymptotic entropy lower bound for `permutedMixture` on `dhnWalk`: the
time-normalized average Shannon entropy rate over `σ ∈ Sym(Fin (n + 2))` is asymptotically
at least `Real.log 2` (since the universal-cover entropy rate is at least
`Real.log (256 / 121) > Real.log 2`). -/
theorem asymptoticPermutedMixtureEntropyLowerBound_dhnWalk :
    asymptoticPermutedMixtureEntropyLowerBound dhnWalk (Real.log 2) := by
  rw [asymptoticPermutedMixtureEntropyLowerBound_def]
  intro η hη
  have hlog_lt : Real.log 2 < Real.log (256 / 121 : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hgap : 0 < Real.log (256 / 121 : ℝ) - Real.log 2 := sub_pos.mpr hlog_lt
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.log 27 / (Real.log (256 / 121 : ℝ) - Real.log 2))
  refine ⟨max N₀ 1, le_max_right _ _, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_right N₀ 1).trans ht
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
  have ht_gap : Real.log 27 ≤ (t : ℝ) * (Real.log (256 / 121 : ℝ) - Real.log 2) := by
    have h1 : Real.log 27 / (Real.log (256 / 121 : ℝ) - Real.log 2) ≤ (t : ℝ) :=
      hN₀.le.trans (by exact_mod_cast (le_max_left N₀ 1).trans ht)
    exact (div_le_iff₀ hgap).mp h1
  have ht_ent : (t : ℝ) * Real.log 2 ≤ (t : ℝ) * Real.log (256 / 121 : ℝ) - Real.log 27 := by
    linarith
  let D := remDepth t 0 t
  let maxA := 1 + 2 * remKeysCount t 0 t
  let maxU := remKeysCount t 0 t
  let K := 2 * t + 2 + maxA * (4 * t + 1) + maxU * (2 * (t + 1) + 1)
  have hD_eq : D = 3 * remKeysCount t 0 t := remDepth_eq_three_mul t 0 t
  have hlim_a : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 2 * (t : ℝ)) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    have hrew : (fun n : ℕ ↦ ((n : ℝ) - 2 * (t : ℝ)) / ((n : ℝ) + 2)) =
        fun n : ℕ ↦ 1 - (2 * (t : ℝ) + 2) / ((n : ℝ) + 2) := by
      ext n
      have hne : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hne]
      ring
    rw [hrew]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := 2 * (t : ℝ) + 2)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  have hlim_b : Tendsto
      (fun n : ℕ ↦ 1 - ((D * K : ℕ) : ℝ) / ((n : ℝ) + 2 - (D : ℝ))) atTop (𝓝 1) := by
    have hrew : (fun n : ℕ ↦ 1 - ((D * K : ℕ) : ℝ) / ((n : ℝ) + 2 - (D : ℝ))) =
        fun n : ℕ ↦ 1 - ((D * K : ℕ) : ℝ) / ((n : ℝ) + (2 - (D : ℝ))) := by
      ext n; ring
    rw [hrew]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := ((D * K : ℕ) : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ) - (D : ℝ)))))
  have hlim : Tendsto
      (fun n : ℕ ↦ (((n : ℝ) - 2 * (t : ℝ)) / ((n : ℝ) + 2)) *
        (1 - ((D * K : ℕ) : ℝ) / ((n : ℝ) + 2 - (D : ℝ))) * Real.log 2)
      atTop (𝓝 (1 * 1 * Real.log 2)) :=
    (hlim_a.mul hlim_b).mul (tendsto_const_nhds (x := Real.log 2))
  rw [one_mul, one_mul] at hlim
  have hev_lt := (tendsto_order.mp hlim).1 (Real.log 2 - η) (by linarith)
  have hev_big : ∀ᶠ n : ℕ in atTop, 2 * t + D + D * K + 4 ≤ n :=
    eventually_ge_atTop _
  filter_upwards [hev_lt, hev_big] with n hlt hbig
  have hlog_bd : Real.log 2 - η ≤
      (((n : ℝ) - 2 * (t : ℝ)) / ((n : ℝ) + 2)) *
        (1 - ((D * K : ℕ) : ℝ) / ((n : ℝ) + 2 - (D : ℝ))) * Real.log 2 := hlt.le
  let goodX : Finset (Fin (n + 2)) :=
    univ.filter fun x : Fin (n + 2) ↦ t + 1 ≤ x.val ∧ x.val + t + 1 ≤ n + 1
  have hgoodX_card : n - 2 * t ≤ goodX.card := by
    rw [← card_range (n - 2 * t)]
    refine card_le_card_of_injOn
      (fun j ↦ ⟨(j + t + 1) % (n + 2), Nat.mod_lt _ (by omega)⟩) ?_ ?_
    · intro j hj
      rw [mem_coe, mem_range] at hj
      rw [mem_coe, mem_filter]
      have hmod : (j + t + 1) % (n + 2) = j + t + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨mem_univ _, ?_, ?_⟩ <;> dsimp <;> rw [hmod] <;> omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [mem_coe, mem_range] at hj₁ hj₂
      have hm1 : (j₁ + t + 1) % (n + 2) = j₁ + t + 1 := Nat.mod_eq_of_lt (by omega)
      have hm2 : (j₂ + t + 1) % (n + 2) = j₂ + t + 1 := Nat.mod_eq_of_lt (by omega)
      have hv := congrArg Fin.val h
      dsimp at hv
      rw [hm1, hm2] at hv
      omega
  have hgood_row : ∀ x ∈ goodX,
      ((n + 2)! : ℝ) * (1 - ((D * K : ℕ) : ℝ) / ((n : ℝ) + 2 - (D : ℝ))) *
          ((t : ℝ) * Real.log 2) ≤
        ∑ σ : Equiv.Perm (Fin (n + 2)),
          InformationTheory.finiteShannonEntropy
            (((permutedMixture (uniformDist (Fin (n + 2)))
              (σ.permMatrix ℝ) (dhnWalk n)) ^ t) x) := by
    intro x hx
    rw [mem_filter] at hx
    rcases hx.2 with ⟨hx1, hx2⟩
    let T := buildLayerLoop n t (fun _ ↦ x) [[]] [] 0 t
    let badPerms := univ.filter fun σ : Equiv.Perm (Fin (n + 2)) ↦ evalTree σ T = false
    let goodPerms := univ.filter fun σ : Equiv.Perm (Fin (n + 2)) ↦ evalTree σ T = true
    have hTvalid : TreeValid K (∅ : Finset (Fin (n + 2))) id T := by
      refine buildLayerLoop_valid n t ht1 t 0 ∅ id (fun _ ↦ x) [[]] []
        (by dsimp; omega) (by dsimp; omega)
        (by simp)
        (List.nodup_singleton _)
        (fun L hL ↦ by simp only [List.mem_singleton] at hL; subst hL; simp)
        (fun L hL ↦ by rw [branchLayers_zero] at hL; exact hL)
        (fun L hL ↦ by simp only [List.mem_singleton] at hL; subst hL; exact ⟨hx1, hx2⟩)
        (fun L₁ h1 L₂ h2 hne ↦ by
          simp only [List.mem_singleton] at h1 h2; exact absurd (h1.trans h2.symm) hne)
        (fun _ _ _ h ↦ False.elim (List.not_mem_nil h))
        (fun _ h ↦ False.elim (notMem_empty _ h))
    have hbad_nat : badPerms.card * (n + 2 - D) ≤ D * K * (n + 2)! := by
      have hcb := card_bad_perm_le D ∅ id
        (by simp)
        (by simp only [Finset.card_empty, zero_add]; omega) T hTvalid
      simpa [badPerms] using hcb
    have hgood_nat : goodPerms.card + badPerms.card = (n + 2)! := by
      have hdisj : Disjoint goodPerms badPerms := by
        rw [Finset.disjoint_left]
        intro σ h1 h2
        rw [mem_filter] at h1 h2
        have := h1.2.symm.trans h2.2
        contradiction
      have hunion : goodPerms ∪ badPerms = univ := by
        ext σ
        simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, goodPerms, badPerms]
        exact (Bool.dichotomy (evalTree σ T)).symm
      rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_perm, Fintype.card_fin]
    have hgood_real : ((n + 2)! : ℝ) * (1 - ((D * K : ℕ) : ℝ) / ((n : ℝ) + 2 - (D : ℝ))) ≤
        (goodPerms.card : ℝ) := by
      have hden_pos : (0 : ℝ) < (n : ℝ) + 2 - (D : ℝ) := by
        have : D < n + 2 := by omega
        linarith [show (D : ℝ) < (n : ℝ) + 2 from by exact_mod_cast this]
      have hbadR : (badPerms.card : ℝ) * ((n : ℝ) + 2 - (D : ℝ)) ≤
          ((D * K : ℕ) : ℝ) * ((n + 2)! : ℝ) := by
        have hbadR' : ((badPerms.card * (n + 2 - D) : ℕ) : ℝ) ≤
            ((D * K * (n + 2)! : ℕ) : ℝ) := by
          exact_mod_cast hbad_nat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_ofNat]
          at hbadR'
        exact hbadR'
      have hbad_div : (badPerms.card : ℝ) ≤
          ((n + 2)! : ℝ) * (((D * K : ℕ) : ℝ) / ((n : ℝ) + 2 - (D : ℝ))) := by
        rw [mul_div_assoc', le_div_iff₀ hden_pos]
        linarith
      have hsumR : (goodPerms.card : ℝ) + (badPerms.card : ℝ) = ((n + 2)! : ℝ) := by
        exact_mod_cast hgood_nat
      linarith
    have hrow_nn : ∀ σ : Equiv.Perm (Fin (n + 2)),
        0 ≤ InformationTheory.finiteShannonEntropy
          (((permutedMixture (uniformDist (Fin (n + 2)))
            (σ.permMatrix ℝ) (dhnWalk n)) ^ t) x) := by
      intro σ
      have hM : IsStochasticMatrix
          ((permutedMixture (uniformDist (Fin (n + 2))) (σ.permMatrix ℝ) (dhnWalk n)) ^ t) :=
        (isStochasticMatrix_permutedMixture_uniformDist σ
          (isStochasticMatrix_dhnWalk n) (isStationaryMeasure_dhnWalk n)).pow t
      exact InformationTheory.finiteShannonEntropy_nonneg ⟨hM.1 x, hM.2 x⟩
    have hgood_term : ∀ σ ∈ goodPerms,
        (t : ℝ) * Real.log 2 ≤ InformationTheory.finiteShannonEntropy
          (((permutedMixture (uniformDist (Fin (n + 2)))
            (σ.permMatrix ℝ) (dhnWalk n)) ^ t) x) := by
      intro σ hσ
      rw [mem_filter] at hσ
      obtain ⟨hsim, hinj⟩ := walk_sim_and_inj n t ht1 σ x hx1 hx2 hσ.2
      rw [InformationTheory.finiteShannonEntropy_def]
      exact ht_ent.trans (row_entropy_ge_ucEntropy_of_inj n t σ x _ hsim hinj)
    calc ((n + 2)! : ℝ) * (1 - ((D * K : ℕ) : ℝ) / ((n : ℝ) + 2 - (D : ℝ))) *
            ((t : ℝ) * Real.log 2)
        ≤ (goodPerms.card : ℝ) * ((t : ℝ) * Real.log 2) := by
          gcongr
      _ = ∑ _σ ∈ goodPerms, (t : ℝ) * Real.log 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ goodPerms, InformationTheory.finiteShannonEntropy
            (((permutedMixture (uniformDist (Fin (n + 2)))
              (σ.permMatrix ℝ) (dhnWalk n)) ^ t) x) :=
          sum_le_sum hgood_term
      _ ≤ ∑ σ : Equiv.Perm (Fin (n + 2)), InformationTheory.finiteShannonEntropy
            (((permutedMixture (uniformDist (Fin (n + 2)))
              (σ.permMatrix ℝ) (dhnWalk n)) ^ t) x) :=
          sum_le_univ_sum_of_nonneg hrow_nn
  have hsum_swap :
      (∑ σ : Equiv.Perm (Fin (n + 2)),
        InformationTheory.markovEntropyRate (uniformDist (Fin (n + 2)))
          ((permutedMixture (uniformDist (Fin (n + 2))) (σ.permMatrix ℝ) (dhnWalk n)) ^ t)) =
      (1 / ((n : ℝ) + 2)) * ∑ x : Fin (n + 2), ∑ σ : Equiv.Perm (Fin (n + 2)),
        InformationTheory.finiteShannonEntropy
          (((permutedMixture (uniformDist (Fin (n + 2)))
            (σ.permMatrix ℝ) (dhnWalk n)) ^ t) x) := by
    simp_rw [InformationTheory.markovEntropyRate_eq_sum_finiteShannonEntropy,
      uniformDist_apply, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat, one_div]
    rw [sum_comm, mul_sum]
    simp_rw [mul_sum]
  have hpos_rhs :
      0 ≤ ((n + 2)! : ℝ) * (1 - ((D * K : ℕ) : ℝ) / ((n : ℝ) + 2 - (D : ℝ))) *
        ((t : ℝ) * Real.log 2) := by
    have hden : (0 : ℝ) < (n : ℝ) + 2 - (D : ℝ) := by
      have : D < n + 2 := by omega
      linarith [show (D : ℝ) < (n : ℝ) + 2 from by exact_mod_cast this]
    have hnum : ((D * K : ℕ) : ℝ) ≤ (n : ℝ) + 2 - (D : ℝ) := by
      have : D * K + D ≤ n + 2 := by omega
      have hR : ((D * K : ℕ) : ℝ) + (D : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast this
      linarith
    have hdiv : ((D * K : ℕ) : ℝ) / ((n : ℝ) + 2 - (D : ℝ)) ≤ 1 := (div_le_one hden).mpr hnum
    have hpos1 : 0 ≤ 1 - ((D * K : ℕ) : ℝ) / ((n : ℝ) + 2 - (D : ℝ)) := by linarith
    have hpos2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    positivity
  have hsum_all :
      (n - 2 * t : ℕ) * (((n + 2)! : ℝ) * (1 - ((D * K : ℕ) : ℝ) / ((n : ℝ) + 2 - (D : ℝ))) *
          ((t : ℝ) * Real.log 2)) ≤
        ∑ x : Fin (n + 2), ∑ σ : Equiv.Perm (Fin (n + 2)),
          InformationTheory.finiteShannonEntropy
            (((permutedMixture (uniformDist (Fin (n + 2)))
              (σ.permMatrix ℝ) (dhnWalk n)) ^ t) x) := by
    have h1 : ((n - 2 * t : ℕ) : ℝ) * (((n + 2)! : ℝ) *
        (1 - ((D * K : ℕ) : ℝ) / ((n : ℝ) + 2 - (D : ℝ))) * ((t : ℝ) * Real.log 2)) ≤
        (goodX.card : ℝ) * (((n + 2)! : ℝ) *
          (1 - ((D * K : ℕ) : ℝ) / ((n : ℝ) + 2 - (D : ℝ))) * ((t : ℝ) * Real.log 2)) := by
      gcongr
    refine h1.trans ?_
    calc (goodX.card : ℝ) * (((n + 2)! : ℝ) *
          (1 - ((D * K : ℕ) : ℝ) / ((n : ℝ) + 2 - (D : ℝ))) * ((t : ℝ) * Real.log 2))
        = ∑ _x ∈ goodX, ((n + 2)! : ℝ) *
            (1 - ((D * K : ℕ) : ℝ) / ((n : ℝ) + 2 - (D : ℝ))) * ((t : ℝ) * Real.log 2) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ goodX, ∑ σ : Equiv.Perm (Fin (n + 2)),
            InformationTheory.finiteShannonEntropy
              (((permutedMixture (uniformDist (Fin (n + 2)))
                (σ.permMatrix ℝ) (dhnWalk n)) ^ t) x) :=
          sum_le_sum hgood_row
      _ ≤ ∑ x : Fin (n + 2), ∑ σ : Equiv.Perm (Fin (n + 2)),
            InformationTheory.finiteShannonEntropy
              (((permutedMixture (uniformDist (Fin (n + 2)))
                (σ.permMatrix ℝ) (dhnWalk n)) ^ t) x) := by
          refine sum_le_univ_sum_of_nonneg fun x ↦ sum_nonneg fun σ _ ↦ ?_
          have hM : IsStochasticMatrix
              ((permutedMixture (uniformDist (Fin (n + 2))) (σ.permMatrix ℝ) (dhnWalk n)) ^ t) :=
            (isStochasticMatrix_permutedMixture_uniformDist σ
              (isStochasticMatrix_dhnWalk n) (isStationaryMeasure_dhnWalk n)).pow t
          exact InformationTheory.finiteShannonEntropy_nonneg ⟨hM.1 x, hM.2 x⟩
  have hcast_n : ((n - 2 * t : ℕ) : ℝ) = (n : ℝ) - 2 * (t : ℝ) := by
    have : 2 * t ≤ n := by omega
    rw [Nat.cast_sub this]
    push_cast
    rfl
  have hcard_perm : (Fintype.card (Equiv.Perm (Fin (n + 2))) : ℝ) = ((n + 2)! : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hfact_pos : (0 : ℝ) < ((n + 2)! : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 2)
  have hden_pos : (0 : ℝ) < (t : ℝ) * (Fintype.card (Equiv.Perm (Fin (n + 2))) : ℝ) := by
    rw [hcard_perm]; positivity
  refine hlog_bd.trans ?_
  rw [hsum_swap, le_div_iff₀ hden_pos]
  calc (((n : ℝ) - 2 * (t : ℝ)) / ((n : ℝ) + 2)) *
        (1 - ((D * K : ℕ) : ℝ) / ((n : ℝ) + 2 - (D : ℝ))) * Real.log 2 *
        ((t : ℝ) * (Fintype.card (Equiv.Perm (Fin (n + 2))) : ℝ))
      = (1 / ((n : ℝ) + 2)) * (((n - 2 * t : ℕ) : ℝ) * (((n + 2)! : ℝ) *
          (1 - ((D * K : ℕ) : ℝ) / ((n : ℝ) + 2 - (D : ℝ))) * ((t : ℝ) * Real.log 2))) := by
        rw [hcast_n, hcard_perm]; ring
    _ ≤ (1 / ((n : ℝ) + 2)) * ∑ x : Fin (n + 2), ∑ σ : Equiv.Perm (Fin (n + 2)),
          InformationTheory.finiteShannonEntropy
            (((permutedMixture (uniformDist (Fin (n + 2)))
              (σ.permMatrix ℝ) (dhnWalk n)) ^ t) x) := by
        gcongr

/-- Explicit hypothesis from Dubail's unrefereed preprint (`arXiv:2402.03415`, cited as `[D24b]`
in `main_May2025_black.tex:75, 120`): for any sequence of primitive uniform-stationary Markov
chains with uniformly bounded row support, uniformly lower-bounded nonzero transition entries,
and asymptotic permuted-mixture entropy rate at least $h > 0$, the non-reversible permuted
mixture $\overline{P_n}(Q_\sigma)$ mixes below $\varepsilon \in (0, 1)$ within
$\frac{\ln |S_n|}{h} + C \sqrt{\ln |S_n|}$ steps with probability tending to $1$ over uniform
$\sigma \in \mathrm{Sym}(S_n)$. -/
def _root_.ProbabilityTheory.DubailGeneralPermutedMixtureCutoffHypothesis : Prop :=
  ∀ {S : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    (P : ∀ n : ℕ, Matrix (S n) (S n) ℝ) (h : ℝ),
    0 < h →
    (∃ K : ℕ, ∀ n (x : S n), (univ.filter fun y : S n ↦ P n x y ≠ 0).card ≤ K) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ n (x y : S n), P n x y ≠ 0 → δ ≤ P n x y) →
    (∀ n, IsStochasticMatrix (P n)) →
    (∀ n, IsStationaryMeasure (P n) (uniformDist (S n))) →
    (∀ n, (P n).IsPrimitive) →
    asymptoticPermutedMixtureEntropyLowerBound P h →
    ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ C : ℝ,
        Tendsto (fun n : ℕ ↦
          (Nat.card {σ : Equiv.Perm (S n) //
            ∃ t : ℕ,
              (t : ℝ) ≤ Real.log (Fintype.card (S n) : ℝ) / h +
                C * √(Real.log (Fintype.card (S n) : ℝ)) ∧
              (permutedMixture (uniformDist (S n)) (σ.permMatrix ℝ) (P n)).maxTvDist
                (uniformDist (S n)) t < ε} : ℝ) /
            (Fintype.card (Equiv.Perm (S n)) : ℝ))
          atTop (𝓝 1)

/-- **Proposition 8.3** (`main_May2025_black.tex:1330–1339`, non-reversible permuted-mixture
cutoff for the Diaconis–Holmes–Neal walk): under the hypothesis from Dubail's unrefereed
`arXiv`-only preprint (`ProbabilityTheory.DubailGeneralPermutedMixtureCutoffHypothesis`, Dubail
2024b, `arXiv:2402.03415`), for every `0 < ε < 1` there exists `C : ℝ` such that with probability
converging to `1` over uniform `σ ∈ Sym(Fin (n + 2))`, the permuted mixture
`permutedMixture (uniformDist _) (σ.permMatrix ℝ) (dhnWalk n)` achieves `maxTvDist < ε` by step
`Real.log (n + 2) / Real.log 2 + C * √(Real.log (n + 2))`, and hence has `strictMixingTime`
at most `Real.log (n + 2) / Real.log 2 + C * √(Real.log (n + 2))`. -/
theorem dhnWalk_permutedMixture_cutoff
    (hDubail : ProbabilityTheory.DubailGeneralPermutedMixtureCutoffHypothesis)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ,
      Tendsto (fun n : ℕ ↦
        (Nat.card {σ : Equiv.Perm (Fin (n + 2)) //
          (strictMixingTime
            (permutedMixture (uniformDist (Fin (n + 2))) (σ.permMatrix ℝ) (dhnWalk n))
            (uniformDist (Fin (n + 2))) ε : ℝ) ≤
            Real.log (n + 2 : ℝ) / Real.log 2 + C * √(Real.log (n + 2 : ℝ)) ∧
          ∃ t : ℕ, (t : ℝ) ≤ Real.log (n + 2 : ℝ) / Real.log 2 + C * √(Real.log (n + 2 : ℝ)) ∧
            (permutedMixture (uniformDist (Fin (n + 2))) (σ.permMatrix ℝ) (dhnWalk n)).maxTvDist
              (uniformDist (Fin (n + 2))) t < ε} : ℝ) /
          (Fintype.card (Equiv.Perm (Fin (n + 2))) : ℝ))
        atTop (𝓝 1) := by
  unfold ProbabilityTheory.DubailGeneralPermutedMixtureCutoffHypothesis at hDubail
  obtain ⟨C, hC⟩ := hDubail dhnWalk (Real.log 2) (Real.log_pos (by norm_num))
    ⟨2, dhnWalk_row_support_card_le_two⟩
    ⟨1 / 2, by norm_num, dhnWalk_entry_ge_half⟩
    isStochasticMatrix_dhnWalk
    isStationaryMeasure_dhnWalk
    isPrimitive_dhnWalk
    asymptoticPermutedMixtureEntropyLowerBound_dhnWalk
    hε0 hε1
  refine ⟨C, ?_⟩
  have hcard : ∀ n : ℕ,
      Nat.card {σ : Equiv.Perm (Fin (n + 2)) //
        (strictMixingTime
          (permutedMixture (uniformDist (Fin (n + 2))) (σ.permMatrix ℝ) (dhnWalk n))
          (uniformDist (Fin (n + 2))) ε : ℝ) ≤
          Real.log (n + 2 : ℝ) / Real.log 2 + C * √(Real.log (n + 2 : ℝ)) ∧
        ∃ t : ℕ, (t : ℝ) ≤ Real.log (n + 2 : ℝ) / Real.log 2 + C * √(Real.log (n + 2 : ℝ)) ∧
          (permutedMixture (uniformDist (Fin (n + 2))) (σ.permMatrix ℝ) (dhnWalk n)).maxTvDist
            (uniformDist (Fin (n + 2))) t < ε} =
      Nat.card {σ : Equiv.Perm (Fin (n + 2)) //
        ∃ t : ℕ, (t : ℝ) ≤ Real.log (n + 2 : ℝ) / Real.log 2 + C * √(Real.log (n + 2 : ℝ)) ∧
          (permutedMixture (uniformDist (Fin (n + 2))) (σ.permMatrix ℝ) (dhnWalk n)).maxTvDist
            (uniformDist (Fin (n + 2))) t < ε} := fun n ↦
    Nat.card_congr
      { toFun := fun ⟨σ, _, h⟩ ↦ ⟨σ, h⟩
        invFun := fun ⟨σ, h⟩ ↦ ⟨σ, strictMixingTime_le_of_exists_lt h, h⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  simpa [hcard] using hC

end DiaconisHolmesNealCutoff

end Papers.arxiv_2411_08295
