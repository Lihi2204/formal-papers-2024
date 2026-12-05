module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, Miha Moškon, Miha Mraz,
   "On maximal almost balanced non-overlapping codes and non-overlapping codes with restricted
   run-lengths", arXiv:2410.18458 (v1), https://arxiv.org/abs/2410.18458v1, DOI:
   https://doi.org/10.1007/s40314-024-03055-0. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18458.MaximalBalancedLeftChain

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Characterization of Maximal Almost Balanced Non-Overlapping Codes

Completes Proposition 10 (`\label{proposition:maximal_epsilon_balanced}`, L360–L398) of
Lidija Stanovnik, Miha Moškon, and Miha Mraz, *"On maximal almost balanced non-overlapping codes
and non-overlapping codes with restricted run-lengths"* (`arXiv:2410.18458v1`), under standard
Lean axioms, building on `MaximalBalanced.lean`, `MaximalBalancedSufficiency.lean`,
`MaximalBalancedRightBranch.lean`, and `MaximalBalancedLeftChain.lean`.

## Main declarations

- `Papers.arxiv_2410_18458.FimmelPartition.maximal_epsBalancedCode_left_branch`:
  left-block necessity branch (`y ∈ L`) showing that any maximal extension of a non-prefix chain
  forces `k = 0`, `2 * i₀ = n`, `2 * j₀ = p`, and `L_{i₀}^{j₀} ∪ R_{i₀}^{j₀} = {x₀}`.
- `Papers.arxiv_2410_18458.FimmelPartition.maximal_epsBalancedCode_iff`:
  necessary and sufficient characterization of maximality of `P.epsBalancedCode posSet ε` inside
  `epsBalancedNonOverlappingCodes α posSet n ε` for `0 ≤ ε ≤ 0.5`.
- `Papers.arxiv_2410_18458.exists_maximal_epsBalancedCode_witness`:
  concrete non-degenerate witness of a nonempty maximal binary polarity-balanced non-overlapping
  code of length `4`.

## Source correspondence

Corresponds to `main.tex` (`\label{section:balanced}`, L357–L398):
- `\label{proposition:maximal_epsilon_balanced}` (Proposition 10, L360–L398) —
  `FimmelPartition.maximal_epsBalancedCode_left_branch`,
  `FimmelPartition.maximal_epsBalancedCode_iff`, `exists_maximal_epsBalancedCode_witness`.

## Formalization Notes

None for the formalized statements; the real divisions `n / 2` and `p / 2` in
`\label{proposition:maximal_epsilon_balanced}` are formalized via `2 * i₀ = n ∧ 2 * j₀ = p`, and
the typo `j₀ = n / 4` on L397 of the informal proof is `2 * j₀ = p` (`p / 2`).
-/

public section

namespace Papers.arxiv_2410_18458

open Finset

/-! ### Proposition 10: Left-branch necessity, characterization, and witness -/

section Proposition10

namespace FimmelPartition

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (P : FimmelPartition α n)

include P in
/-- Left-block branch of Proposition 10 (`(⇒)`): when `P.epsBalancedCode posSet ε` is maximal
(`0 ≤ ε ≤ 0.5`), if a left block `y` extends a non-prefix chain `B_x` of left blocks to an
`ε`-balanced word of length `n`, then necessarily `B_x.length = 1`, `2 * B_x.flatten.length = n`,
`2 * posCount posSet B_x.flatten = posCount posSet (y ++ B_x.flatten)`, and
`P.leftBal ... ∪ P.rightBal ... = {B_x.flatten}`. -/
lemma maximal_epsBalancedCode_left_branch {posSet : Finset α} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε5 : ε ≤ 0.5)
    (hmax : IsMaximalIn (· ∈ epsBalancedNonOverlappingCodes α posSet n ε)
      (P.epsBalancedCode posSet ε))
    {B_x : List (List α)} (hB_ne : B_x ≠ [])
    (hB_L : ∀ x ∈ B_x, P.IsLeftBlock x)
    (hB_np : ∀ j < B_x.length, ¬ IsCodePrefix (P.epsBalancedCode posSet ε) (B_x.drop j).flatten)
    {y : List α} (hy_L : P.IsLeftBlock y)
    (hflat_len : B_x.flatten.length + y.length = n)
    (hbal_w : IsEpsBalanced posSet ε (B_x.flatten ++ y)) :
    B_x.length = 1 ∧ 2 * B_x.flatten.length = n ∧
      2 * posCount posSet B_x.flatten = posCount posSet (y ++ B_x.flatten) ∧
      P.leftBal posSet B_x.flatten.length (posCount posSet B_x.flatten) ∪
        P.rightBal posSet B_x.flatten.length (posCount posSet B_x.flatten) = {B_x.flatten} := by
  classical
  let L₀ := y :: B_x
  have hL₀_len : 2 ≤ L₀.length := by
    have := List.length_pos_of_ne_nil hB_ne
    dsimp only [L₀]; simp only [List.length_cons]; omega
  have hL₀_L : ∀ x ∈ L₀, P.IsLeftBlock x := fun x hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hxB
    · exact hy_L
    · exact hB_L x hxB
  have hL₀_flat : L₀.flatten.length = n := by
    simp only [L₀, List.flatten_cons, List.length_append]
    omega
  have hL₀_pos : posCount posSet L₀.flatten = posCount posSet (B_x.flatten ++ y) := by
    simp only [L₀, List.flatten_cons, posCount_append]; ring
  have hL₀_bal : IsEpsBalanced posSet ε L₀.flatten := by
    rw [isEpsBalanced_def, hL₀_flat, hL₀_pos]
    rw [isEpsBalanced_def, List.length_append, hflat_len] at hbal_w
    exact hbal_w
  have hL₀_np : ∀ s, 1 ≤ s → s < L₀.length →
      ¬ IsCodePrefix (P.epsBalancedCode posSet ε) (L₀.drop s).flatten := by
    intro s hs1 hslt
    simp only [L₀, List.length_cons] at hslt
    have hdrop : L₀.drop s = B_x.drop (s - 1) := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0) with ⟨s', rfl⟩
      simp [L₀]
    rw [hdrop]
    exact hB_np (s - 1) (by omega)
  by_cases hnonconst : ∃ a ∈ L₀, ∃ b ∈ L₀, a ≠ b
  · exact False.elim (P.leftChain_nonconst_contradiction hmax hL₀_len hL₀_L hL₀_flat hL₀_bal
      hL₀_np hnonconst)
  · have hconst : ∀ x ∈ L₀, x = y := by
      intro x hx
      by_contra hne
      exact hnonconst ⟨x, hx, y, List.mem_cons_self, hne⟩
    have hB_rep : B_x = List.replicate B_x.length y :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ hconst x (List.mem_cons_of_mem y hx)⟩
    let m := B_x.length
    have hm1 : 1 ≤ m := List.length_pos_of_ne_nil hB_ne
    let iz := y.length
    have hiz1 : 1 ≤ iz := P.isLeftBlock_pos hy_L
    have hrep_stats : ∀ k : ℕ, (List.replicate k y).flatten.length = k * iz ∧
        posCount posSet (List.replicate k y).flatten = k * posCount posSet y := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        simp only [List.replicate_succ, List.flatten_cons, List.length_append, posCount_append,
          ih.1, ih.2, Nat.succ_mul]
        exact ⟨Nat.add_comm _ _, Nat.add_comm _ _⟩
    have hB_fl_len : B_x.flatten.length = m * iz := by
      conv_lhs => rw [hB_rep]
      exact (hrep_stats m).1
    have hB_fl_pos : posCount posSet B_x.flatten = m * posCount posSet y := by
      conv_lhs => rw [hB_rep]
      exact (hrep_stats m).2
    have hn_eq : (m + 1) * iz = n := by rw [Nat.add_mul, Nat.one_mul, ← hB_fl_len]; exact hflat_len
    rcases eq_or_lt_of_le hiz1 with hiz_eq1 | hiz2
    · exfalso
      have hy_sing : ∃ c : α, y = [c] := by
        rcases y with _ | ⟨c, _ | _⟩
        · simp [iz] at hiz_eq1
        · exact ⟨c, rfl⟩
        · simp [iz] at hiz_eq1
      rcases hy_sing with ⟨c, hcy⟩
      rcases lt_or_eq_of_le hε5 with hε_lt | rfl
      · have hn2 : 2 ≤ n := P.two_le_n
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hpos_y : posCount posSet y = 0 ∨ posCount posSet y = 1 := by
          rw [hcy, posCount_cons, posCount_nil, zero_add]
          split_ifs <;> simp
        rcases hpos_y with hpy0 | hpy1
        · have hp_zero : posCount posSet L₀.flatten = 0 := by
            dsimp only [L₀]
            rw [List.flatten_cons, posCount_append, hB_fl_pos, hpy0]; ring
          have h1 := (isEpsBalanced_def _ _ _).mp hL₀_bal
          rw [hL₀_flat, hp_zero, epsMinPos_le_iff_le] at h1
          have hpos_eps : (0 : ℝ) < 0.5 - ε := by linarith
          nlinarith
        · have hp_full : posCount posSet L₀.flatten = n := by
            dsimp only [L₀]
            rw [List.flatten_cons, posCount_append, hB_fl_pos, hpy1, ← hn_eq, ← hiz_eq1]
            ring
          have h1 := (isEpsBalanced_def _ _ _).mp hL₀_bal
          have hnn : 0 ≤ (0.5 + ε) * n := mul_nonneg (by linarith) hn_pos.le
          rw [hL₀_flat, hp_full, le_epsMaxPos_iff_le hnn] at h1
          nlinarith
      · obtain ⟨r, hr1⟩ := P.right_one_nonempty
        have hr_len : r.length = 1 := P.length_of_mem_right hr1
        have hflat_r : B_x.flatten.length + r.length = n := by
          rw [hB_fl_len, hr_len, ← hn_eq, ← hiz_eq1]; ring
        exact P.maximal_epsBalancedCode_right_branch hmax hB_ne hB_L hB_np
          (P.isRightBlock_iff.mpr ⟨1, hr1⟩) hflat_r (isEpsBalanced_half posSet _)
    · rcases eq_or_lt_of_le hm1 with hm_eq1 | hm2
      · have hm1_eq : m = 1 := hm_eq1.symm
        have hB_sing : B_x = [y] := by
          calc B_x = List.replicate B_x.length y := hB_rep
            _ = List.replicate 1 y := by rw [show B_x.length = 1 from hm1_eq]
            _ = [y] := rfl
        have hB_y : B_x.flatten = y := by rw [hB_sing, List.flatten_singleton]
        have h2len : 2 * B_x.flatten.length = n := by rw [hB_fl_len, ← hn_eq, hm1_eq]; ring
        have h2pos : 2 * posCount posSet B_x.flatten = posCount posSet (y ++ B_x.flatten) := by
          rw [hB_y, posCount_append]; ring
        refine ⟨hm1_eq, h2len, h2pos, ?_⟩
        by_contra hnot_sing
        have hy_mem_L : y ∈ P.leftBal posSet B_x.flatten.length (posCount posSet B_x.flatten) := by
          rcases P.isLeftBlock_iff.mp hy_L with ⟨iy, hiy⟩
          have hlen_iy : iy = B_x.flatten.length := by
            rw [← P.length_of_mem_left hiy, hB_y]
          rw [hlen_iy] at hiy
          exact P.mem_leftBal_iff.mpr ⟨hiy, by rw [hB_y]⟩
        have hB_y_mem :
            B_x.flatten ∈ P.leftBal posSet B_x.flatten.length (posCount posSet B_x.flatten) := by
          simpa [hB_y] using hy_mem_L
        have hex_z : ∃ z ∈ P.leftBal posSet B_x.flatten.length (posCount posSet B_x.flatten) ∪
            P.rightBal posSet B_x.flatten.length (posCount posSet B_x.flatten),
            z ≠ B_x.flatten := by
          by_contra hnone
          push Not at hnone
          apply hnot_sing
          ext w
          simp only [Finset.mem_singleton]
          refine ⟨fun hw ↦ hnone w hw, fun hw ↦ by rw [hw]; exact Finset.mem_union_left _ hB_y_mem⟩
        obtain ⟨z, hz_mem, hz_ne⟩ := hex_z
        rcases Finset.mem_union.mp hz_mem with hzL | hzR
        · rw [P.mem_leftBal_iff] at hzL
          have hL_pair : ∀ x ∈ [z, y], P.IsLeftBlock x := fun x hx ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact P.isLeftBlock_iff.mpr ⟨_, hzL.1⟩
            · exact hy_L
          have hlen_pair : ([z, y] : List (List α)).flatten.length = n := by
            simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
              P.length_of_mem_left hzL.1]
            omega
          have hbal_pair : IsEpsBalanced posSet ε ([z, y] : List (List α)).flatten := by
            have h1 : ([z, y] : List (List α)).flatten.length = L₀.flatten.length := by
              rw [hlen_pair, hL₀_flat]
            have h2 : posCount posSet ([z, y] : List (List α)).flatten =
                posCount posSet L₀.flatten := by
              dsimp only [L₀]
              simp only [List.flatten_cons, List.flatten_nil, List.append_nil, posCount_append,
                hzL.2, hB_y]
            rw [isEpsBalanced_def, h1, h2]
            exact (isEpsBalanced_def _ _ _).mp hL₀_bal
          have hnp_pair : ∀ s, 1 ≤ s → s < ([z, y] : List (List α)).length →
              ¬ IsCodePrefix (P.epsBalancedCode posSet ε)
                (([z, y] : List (List α)).drop s).flatten :=
            fun s hs1 hslt ↦ by
              have hs_eq : s = 1 := by simp at hslt; omega
              rw [hs_eq]
              simpa [hB_sing] using hB_np 0 (by simp [hB_sing])
          exact P.leftChain_nonconst_contradiction hmax (by simp) hL_pair hlen_pair hbal_pair
            hnp_pair ⟨z, List.mem_cons_self, y, by simp, hB_y ▸ hz_ne⟩
        · rw [P.mem_rightBal_iff] at hzR
          have hflat_z : B_x.flatten.length + z.length = n := by
            rw [P.length_of_mem_right hzR.1]; omega
          have hbal_z : IsEpsBalanced posSet ε (B_x.flatten ++ z) := by
            have h1 : (B_x.flatten ++ z).length = L₀.flatten.length := by
              rw [List.length_append, hflat_z, hL₀_flat]
            have h2 : posCount posSet (B_x.flatten ++ z) = posCount posSet L₀.flatten := by
              dsimp only [L₀]
              rw [List.flatten_cons, posCount_append, posCount_append, hzR.2, hB_y, add_comm]
            rw [isEpsBalanced_def, h1, h2]
            exact (isEpsBalanced_def _ _ _).mp hL₀_bal
          exact P.maximal_epsBalancedCode_right_branch hmax hB_ne hB_L hB_np
            (P.isRightBlock_iff.mpr ⟨_, hzR.1⟩) hflat_z hbal_z
      · exfalso
        obtain ⟨a, b, l, r, ha1, hb1, hl, hr, hlr_eq⟩ :=
          P.mem_levelUnion_decomp (P.isLeftBlock_allWords hy_L) hiz2
        have hl_len : l.length = a := P.length_of_mem_left hl
        have hr_len : r.length = b := P.length_of_mem_right hr
        have hab_eq : a + b = iz := by
          have := congrArg List.length hlr_eq
          rw [List.length_append, hl_len, hr_len] at this
          exact this
        let powZ : ℕ → List α := fun k ↦ (List.replicate k y).flatten
        let S_L : Finset ℕ := (Finset.Icc 1 (m - 1)).filter fun k ↦ P.IsLeftBlock (powZ k ++ r)
        have hstep_LR : ∀ k : ℕ, k ≤ m - 1 →
            (∀ t ∈ Finset.Icc 1 k, t ∉ S_L) → powZ k ++ r ∈ P.right (k * iz + b) := by
          intro k
          induction k with
          | zero => intro _ _; simpa [powZ] using hr
          | succ k ih =>
            intro hk hnot
            have hk_sub : k ≤ m - 1 := by omega
            have hr_k := ih hk_sub fun t ht ↦ by
              rcases Finset.mem_Icc.mp ht with ⟨ht1, htk⟩
              exact hnot t (Finset.mem_Icc.mpr ⟨ht1, by omega⟩)
            have hlt_n : iz + (k * iz + b) < n := by
              have hb_lt : b < iz := by omega
              have hk_mul : (k + 1) * iz ≤ (m - 1) * iz := Nat.mul_le_mul_right iz hk
              have hm_mul : (m - 1) * iz + iz = m * iz := by
                calc (m - 1) * iz + iz = (m - 1 + 1) * iz := by rw [Nat.add_mul, Nat.one_mul]
                  _ = m * iz := by rw [Nat.sub_add_cancel hm1]
              have h_step : iz + (k * iz + b) < (k + 1) * iz + iz := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              have h_tot : m * iz + iz = n := by rw [← hn_eq, Nat.add_mul, Nat.one_mul]
              omega
            obtain ⟨iz', hiz'⟩ := P.isLeftBlock_iff.mp hy_L
            have hy_len' : iz' = iz := (P.length_of_mem_left hiz').symm
            subst hy_len'
            have hu := (P.mem_levelUnion_or_code_append hiz' hr_k).1 hlt_n
            have heq_w : y ++ (powZ k ++ r) = powZ (k + 1) ++ r := by
              simp only [powZ, List.replicate_succ, List.flatten_cons, List.append_assoc]
            have heq_idx : iz + (k * iz + b) = (k + 1) * iz + b := by ring
            rw [heq_w, heq_idx] at hu
            rcases Finset.mem_union.mp hu with hL_k | hR_k
            · exfalso
              exact hnot (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
                (Finset.mem_filter.mpr
                  ⟨Finset.mem_Icc.mpr ⟨by omega, hk⟩, P.isLeftBlock_iff.mpr ⟨_, hL_k⟩⟩)
            · exact hR_k
        by_cases hS_ne : S_L.Nonempty
        · let k₀ := S_L.min' hS_ne
          have hk₀_mem := S_L.min'_mem hS_ne
          rw [Finset.mem_filter, Finset.mem_Icc] at hk₀_mem
          have hk₀_1 : 1 ≤ k₀ := hk₀_mem.1.1
          have hk₀_m : k₀ ≤ m - 1 := hk₀_mem.1.2
          have hk₀_L : P.IsLeftBlock (powZ k₀ ++ r) := hk₀_mem.2
          let w_mid := powZ k₀ ++ r
          let L_new := [l, w_mid] ++ List.replicate (m - k₀) y
          have hL_new_len : 2 ≤ L_new.length := by simp [L_new]
          have hL_new_L : ∀ x ∈ L_new, P.IsLeftBlock x := by
            intro x hx
            simp only [L_new, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_replicate] at hx
            rcases hx with (rfl | rfl) | ⟨_, rfl⟩
            · exact P.isLeftBlock_iff.mpr ⟨a, hl⟩
            · exact hk₀_L
            · exact hy_L
          have hL_new_flat : L_new.flatten.length = n := by
            simp only [L_new, List.flatten_append, List.flatten_cons, List.flatten_nil,
              List.append_nil, List.length_append, w_mid, powZ, (hrep_stats k₀).1,
              (hrep_stats (m - k₀)).1, hl_len, hr_len]
            calc a + (k₀ * iz + b) + (m - k₀) * iz
                = (k₀ + (m - k₀)) * iz + (a + b) := by ring
              _ = m * iz + iz := by rw [Nat.add_sub_of_le (by omega : k₀ ≤ m), hab_eq]
              _ = n := by rw [← hn_eq, Nat.add_mul, Nat.one_mul]
          have hL_new_pos : posCount posSet L_new.flatten = posCount posSet L₀.flatten := by
            have hpy : posCount posSet l + posCount posSet r = posCount posSet y := by
              rw [← posCount_append, hlr_eq]
            simp only [L_new, List.flatten_append, List.flatten_cons, List.flatten_nil,
              List.append_nil, posCount_append, w_mid, powZ, (hrep_stats k₀).2,
              (hrep_stats (m - k₀)).2]
            dsimp only [L₀]
            rw [List.flatten_cons, posCount_append, hB_fl_pos]
            calc posCount posSet l + (k₀ * posCount posSet y + posCount posSet r) +
                  (m - k₀) * posCount posSet y
                = (k₀ + (m - k₀)) * posCount posSet y +
                    (posCount posSet l + posCount posSet r) := by ring
              _ = m * posCount posSet y + posCount posSet y := by
                  rw [Nat.add_sub_of_le (by omega : k₀ ≤ m), hpy]
              _ = posCount posSet y + m * posCount posSet y := Nat.add_comm _ _
          have hL_new_bal : IsEpsBalanced posSet ε L_new.flatten := by
            rw [isEpsBalanced_def, hL_new_flat, hL_new_pos]
            rw [isEpsBalanced_def, hL₀_flat] at hL₀_bal
            exact hL₀_bal
          have hL_new_np : ∀ s, 1 ≤ s → s < L_new.length →
              ¬ IsCodePrefix (P.epsBalancedCode posSet ε) (L_new.drop s).flatten := by
            intro s hs1 hslt
            rcases eq_or_lt_of_le hs1 with rfl | hs2
            · have hy_pref_drop : y <+: (L_new.drop 1).flatten := by
                have hk₀_pos : k₀ = (k₀ - 1) + 1 := by omega
                have hdrop1 : L_new.drop 1 = w_mid :: List.replicate (m - k₀) y := rfl
                rw [hdrop1, List.flatten_cons]
                dsimp only [w_mid, powZ]
                rw [hk₀_pos, List.replicate_succ, List.flatten_cons, List.append_assoc,
                  List.append_assoc]
                exact List.prefix_append _ _
              intro hpref
              have hy_pref : IsCodePrefix (P.epsBalancedCode posSet ε) y :=
                isCodePrefix_of_prefix hy_pref_drop hpref
              have hBm1 : (B_x.drop (m - 1)).flatten = y := by
                rw [hB_rep, List.drop_replicate, show m - (m - 1) = 1 by omega]
                simp
              exact hB_np (m - 1) (by omega) (hBm1 ▸ hy_pref)
            · have hdrop_sub : L_new.drop s = B_x.drop (s - 2 + k₀) := by
                have h1 : L_new = [l, w_mid] ++ List.replicate (m - k₀) y := rfl
                rw [h1, List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append,
                  List.drop_replicate, hB_rep, List.drop_replicate]
                simp only [List.length_cons, List.length_nil]
                congr 1; omega
              rw [hdrop_sub]
              simp only [L_new, List.length_append, List.length_cons, List.length_nil,
                List.length_replicate] at hslt
              exact hB_np (s - 2 + k₀) (by omega)
          have hl_ne_y : l ≠ y := fun h ↦ by
            have h1 := congrArg List.length h
            rw [hl_len] at h1
            omega
          exact P.leftChain_nonconst_contradiction hmax hL_new_len hL_new_L hL_new_flat hL_new_bal
            hL_new_np ⟨l, by simp [L_new], y, List.mem_append.mpr
              (Or.inr (List.mem_replicate.mpr ⟨by omega, rfl⟩)), hl_ne_y⟩
        · have hnot_mem : ∀ t ∈ Finset.Icc 1 (m - 1), t ∉ S_L := fun t ht hmem ↦
            hS_ne ⟨t, hmem⟩
          have hr' := hstep_LR (m - 1) le_rfl hnot_mem
          let r' := powZ (m - 1) ++ r
          have ha_plus : a + ((m - 1) * iz + b) = m * iz := by
            have : (m - 1) * iz + iz = m * iz := by
              calc (m - 1) * iz + iz = (m - 1 + 1) * iz := by rw [Nat.add_mul, Nat.one_mul]
                _ = m * iz := by rw [Nat.sub_add_cancel hm1]
            omega
          have hlt_n : a + ((m - 1) * iz + b) < n := by
            rw [ha_plus, ← hn_eq, Nat.add_mul, Nat.one_mul]
            omega
          have hu_lr := (P.mem_levelUnion_or_code_append hl hr').1 hlt_n
          let u := l ++ r'
          rw [ha_plus] at hu_lr
          have hu_len : u.length = m * iz := by
            simp only [u, r', powZ, List.length_append, hl_len, hr_len, (hrep_stats (m - 1)).1]
            exact ha_plus
          have hu_pos : posCount posSet u + posCount posSet y = posCount posSet L₀.flatten := by
            have hpy : posCount posSet l + posCount posSet r = posCount posSet y := by
              rw [← posCount_append, hlr_eq]
            simp only [u, r', powZ, posCount_append, (hrep_stats (m - 1)).2]
            dsimp only [L₀]
            rw [List.flatten_cons, posCount_append, hB_fl_pos]
            calc posCount posSet l + ((m - 1) * posCount posSet y + posCount posSet r) +
                  posCount posSet y
                = (m - 1) * posCount posSet y + posCount posSet y +
                    (posCount posSet l + posCount posSet r) := by ring
              _ = m * posCount posSet y + posCount posSet y := by
                  have hmul_p : (m - 1) * posCount posSet y + posCount posSet y =
                      m * posCount posSet y := by
                    calc (m - 1) * posCount posSet y + posCount posSet y
                        = (m - 1 + 1) * posCount posSet y := by rw [Nat.add_mul, Nat.one_mul]
                      _ = m * posCount posSet y := by rw [Nat.sub_add_cancel hm1]
                  rw [hmul_p, hpy]
              _ = posCount posSet y + m * posCount posSet y := Nat.add_comm _ _
          rcases Finset.mem_union.mp hu_lr with huL | huR
          · let L_pair := [u, y]
            have hL_pair_L : ∀ x ∈ L_pair, P.IsLeftBlock x := fun x hx ↦ by
              simp only [L_pair, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact P.isLeftBlock_iff.mpr ⟨m * iz, huL⟩
              · exact hy_L
            have hL_pair_flat : L_pair.flatten.length = n := by
              simp only [L_pair, List.flatten_cons, List.flatten_nil, List.append_nil,
                List.length_append, hu_len, ← hn_eq]
              ring
            have hL_pair_bal : IsEpsBalanced posSet ε L_pair.flatten := by
              have h1 : L_pair.flatten.length = L₀.flatten.length := by rw [hL_pair_flat, hL₀_flat]
              have h2 : posCount posSet L_pair.flatten = posCount posSet L₀.flatten := by
                simpa [L_pair] using hu_pos
              rw [isEpsBalanced_def, h1, h2]
              exact (isEpsBalanced_def _ _ _).mp hL₀_bal
            have hL_pair_np : ∀ s, 1 ≤ s → s < L_pair.length →
                ¬ IsCodePrefix (P.epsBalancedCode posSet ε) (L_pair.drop s).flatten :=
              fun s hs1 hslt ↦ by
                have hs_eq : s = 1 := by simp [L_pair] at hslt; omega
                rw [hs_eq]
                have hBm1 : (B_x.drop (m - 1)).flatten = y := by
                  rw [hB_rep, List.drop_replicate, show m - (m - 1) = 1 by omega]; simp
                simpa [L_pair, hBm1] using hB_np (m - 1) (by omega)
            have hu_ne_y : u ≠ y := fun h ↦ by
              have h1 := congrArg List.length h
              rw [hu_len] at h1
              nlinarith
            exact P.leftChain_nonconst_contradiction hmax (by simp [L_pair]) hL_pair_L
              hL_pair_flat hL_pair_bal hL_pair_np
              ⟨u, by simp [L_pair], y, by simp [L_pair], hu_ne_y⟩
          · have hBm1_eq : B_x.drop (m - 1) = [y] := by
              rw [hB_rep, List.drop_replicate, show m - (m - 1) = 1 by omega]; rfl
            have hBy_L : ∀ x ∈ [y], P.IsLeftBlock x := fun x hx ↦ by
              rw [List.mem_singleton] at hx; exact hx ▸ hy_L
            have hBy_np : ∀ j < ([y] : List (List α)).length,
                ¬ IsCodePrefix (P.epsBalancedCode posSet ε)
                  (([y] : List (List α)).drop j).flatten :=
              fun j hj ↦ by
                have hj0 : j = 0 := by simp at hj; omega
                rw [hj0, List.drop_zero, List.flatten_singleton]
                have hBm1_fl : (B_x.drop (m - 1)).flatten = y := by
                  rw [hBm1_eq, List.flatten_singleton]
                exact hBm1_fl ▸ hB_np (m - 1) (by omega)
            have hflat_yu : ([y] : List (List α)).flatten.length + u.length = n := by
              rw [List.flatten_singleton, hu_len, ← hn_eq]; ring
            have hbal_yu : IsEpsBalanced posSet ε (([y] : List (List α)).flatten ++ u) := by
              have h1 : (([y] : List (List α)).flatten ++ u).length = L₀.flatten.length := by
                rw [List.length_append, hflat_yu, hL₀_flat]
              have h2 : posCount posSet (([y] : List (List α)).flatten ++ u) =
                  posCount posSet L₀.flatten := by
                rw [List.flatten_singleton, posCount_append, add_comm]
                exact hu_pos
              rw [isEpsBalanced_def, h1, h2]
              exact (isEpsBalanced_def _ _ _).mp hL₀_bal
            exact P.maximal_epsBalancedCode_right_branch hmax (by simp) hBy_L hBy_np
              (P.isRightBlock_iff.mpr ⟨m * iz, huR⟩) hflat_yu hbal_yu

private lemma maximalLeftCond_of_maximal {posSet : Finset α} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε5 : ε ≤ 0.5)
    (hmax : IsMaximalIn (· ∈ epsBalancedNonOverlappingCodes α posSet n ε)
      (P.epsBalancedCode posSet ε)) :
    P.MaximalLeftCond posSet ε := by
  classical
  rw [maximalLeftCond_def]
  dsimp only
  rintro i₀ j₀ x₀ hx₀ hx₀_np k iSeq jSeq p hi_lt hj_le hp_min hp_max ⟨xSeq, hx0_eq, hchain⟩
  have hstep_blocks : ∀ l : Fin k, ∃ a ∈ P.leftBal posSet (iSeq l) (jSeq l),
      xSeq l.succ = a ++ xSeq l.castSucc := fun l ↦ by
    rcases mem_wordMul.mp (hchain l).2 with ⟨a, ha, b, hb, hab⟩
    rw [Finset.mem_singleton] at hb
    exact ⟨a, ha, by rw [← hab, hb]⟩
  let aBlock : Fin k → List α := fun l ↦ Classical.choose (hstep_blocks l)
  have haBlock_spec : ∀ l : Fin k,
      aBlock l ∈ P.leftBal posSet (iSeq l) (jSeq l) ∧
        xSeq l.succ = aBlock l ++ xSeq l.castSucc :=
    fun l ↦ Classical.choose_spec (hstep_blocks l)
  let B_x : List (List α) :=
    (List.ofFn fun m : Fin k ↦ aBlock ⟨k - 1 - m.1, by omega⟩) ++ [x₀]
  have hB_len : B_x.length = k + 1 := by simp [B_x]
  have hB_ne : B_x ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hx₀_L : P.IsLeftBlock x₀ := P.isLeftBlock_iff.mpr ⟨i₀, (P.mem_leftBal_iff.mp hx₀).1⟩
  have hB_L : ∀ x ∈ B_x, P.IsLeftBlock x := by
    intro x hx
    simp only [B_x, List.mem_append, List.mem_ofFn, List.mem_singleton] at hx
    rcases hx with ⟨m, rfl⟩ | rfl
    · exact P.isLeftBlock_iff.mpr ⟨iSeq _, (P.mem_leftBal_iff.mp (haBlock_spec _).1).1⟩
    · exact hx₀_L
  have hdrop_xSeq : ∀ m : ℕ, (hm : m ≤ k) →
      (B_x.drop (k - m)).flatten = xSeq ⟨m, by omega⟩ := by
    intro m
    induction m with
    | zero =>
      intro _
      have h1 : B_x.drop (k - 0) = [x₀] := by
        dsimp only [B_x]
        rw [Nat.sub_zero, List.drop_append,
          List.drop_of_length_le (by simp [List.length_ofFn]), List.nil_append]
        simp [List.length_ofFn]
      have hx0' : xSeq ⟨0, by omega⟩ = x₀ := hx0_eq
      rw [h1, List.flatten_singleton, hx0']
    | succ m ih =>
      intro hm
      have hidx : k - (m + 1) < B_x.length := by rw [hB_len]; omega
      have hcons := List.drop_eq_getElem_cons hidx
      have hel : B_x[k - (m + 1)]'hidx = aBlock ⟨m, hm⟩ := by
        have hlt_of : k - (m + 1) < (List.ofFn fun t : Fin k ↦
            aBlock ⟨k - 1 - t.1, by omega⟩).length := by
          rw [List.length_ofFn]; omega
        rw [show B_x[k - (m + 1)]'hidx =
            (List.ofFn fun t : Fin k ↦ aBlock ⟨k - 1 - t.1, by omega⟩)[k - (m + 1)]'hlt_of
          from List.getElem_append_left hlt_of, List.getElem_ofFn]
        congr 1; ext; dsimp; omega
      rw [hcons, List.flatten_cons, hel, show k - (m + 1) + 1 = k - m by omega, ih (by omega)]
      exact (haBlock_spec ⟨m, hm⟩).2.symm
  have hB_np : ∀ j < B_x.length,
      ¬ IsCodePrefix (P.epsBalancedCode posSet ε) (B_x.drop j).flatten := by
    intro j hj
    rcases eq_or_lt_of_le (show j ≤ k by rw [hB_len] at hj; omega) with hjk_eq | hjk
    · have h1 := hdrop_xSeq 0 (Nat.zero_le k)
      have hx0' : xSeq ⟨0, by omega⟩ = x₀ := hx0_eq
      rw [Nat.sub_zero, hx0'] at h1
      rwa [hjk_eq, h1]
    · have h1 := hdrop_xSeq (k - j) (by omega)
      rw [show k - (k - j) = j by omega] at h1
      rw [h1]
      have hl : k - 1 - j < k := by omega
      have h2 := (hchain ⟨k - 1 - j, hl⟩).1
      simpa [show (⟨k - 1 - j, hl⟩ : Fin k).succ = ⟨k - j, by omega⟩ by ext; dsimp; omega] using h2
  have hxSeq_stats : ∀ m : ℕ, (hm : m ≤ k) →
      (xSeq ⟨m, by omega⟩).length = i₀ + ∑ l : Fin m, iSeq ⟨l.1, by omega⟩ ∧
        posCount posSet (xSeq ⟨m, by omega⟩) = j₀ + ∑ l : Fin m, jSeq ⟨l.1, by omega⟩ := by
    intro m
    induction m with
    | zero =>
      intro _
      have hx0' : xSeq ⟨0, by omega⟩ = x₀ := hx0_eq
      have hlen0 : (xSeq ⟨0, by omega⟩).length = i₀ := by
        rw [hx0']; exact P.length_of_mem_left (P.mem_leftBal_iff.mp hx₀).1
      have hpos0 : posCount posSet (xSeq ⟨0, by omega⟩) = j₀ := by
        rw [hx0']; exact (P.mem_leftBal_iff.mp hx₀).2
      exact ⟨by simpa using hlen0, by simpa using hpos0⟩
    | succ m ih =>
      intro hm
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have ha_spec := haBlock_spec ⟨m, hm⟩
      have ha_bal := P.mem_leftBal_iff.mp ha_spec.1
      have ha_len : (aBlock ⟨m, hm⟩).length = iSeq ⟨m, hm⟩ := P.length_of_mem_left ha_bal.1
      have hstep : xSeq ⟨m + 1, by omega⟩ = aBlock ⟨m, hm⟩ ++ xSeq ⟨m, by omega⟩ := ha_spec.2
      rw [hstep, List.length_append, posCount_append, ha_len, ha_bal.2, ih1, ih2,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      exact ⟨by omega, by omega⟩
  have hB_stats : B_x.flatten.length = i₀ + ∑ l : Fin k, iSeq l ∧
      posCount posSet B_x.flatten = j₀ + ∑ l : Fin k, jSeq l := by
    have h0 := hdrop_xSeq k le_rfl
    rw [Nat.sub_self, List.drop_zero] at h0
    have h1 := hxSeq_stats k le_rfl
    rw [h0]
    exact ⟨by simpa using h1.1, by simpa using h1.2⟩
  by_cases hmt : P.rightBal posSet (n - (i₀ + ∑ l : Fin k, iSeq l))
      (p - (j₀ + ∑ l : Fin k, jSeq l)) ∪
      P.leftBal posSet (n - (i₀ + ∑ l : Fin k, iSeq l))
      (p - (j₀ + ∑ l : Fin k, jSeq l)) = ∅
  · exact Or.inl hmt
  · right
    obtain ⟨y, hy_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hmt
    rcases Finset.mem_union.mp hy_mem with hyR | hyL
    · rw [P.mem_rightBal_iff] at hyR
      have hflat_len : B_x.flatten.length + y.length = n := by
        rw [hB_stats.1, P.length_of_mem_right hyR.1]; omega
      have hbal_w : IsEpsBalanced posSet ε (B_x.flatten ++ y) := by
        rw [isEpsBalanced_def, List.length_append, hflat_len, posCount_append, hB_stats.2, hyR.2,
          Nat.add_sub_of_le hj_le]
        exact ⟨hp_min, hp_max⟩
      exact False.elim (P.maximal_epsBalancedCode_right_branch hmax hB_ne hB_L hB_np
        (P.isRightBlock_iff.mpr ⟨_, hyR.1⟩) hflat_len hbal_w)
    · rw [P.mem_leftBal_iff] at hyL
      have hflat_len : B_x.flatten.length + y.length = n := by
        rw [hB_stats.1, P.length_of_mem_left hyL.1]; omega
      have hbal_w : IsEpsBalanced posSet ε (B_x.flatten ++ y) := by
        rw [isEpsBalanced_def, List.length_append, hflat_len, posCount_append, hB_stats.2, hyL.2,
          Nat.add_sub_of_le hj_le]
        exact ⟨hp_min, hp_max⟩
      obtain ⟨hB1, h2len, h2pos, hsing⟩ := P.maximal_epsBalancedCode_left_branch hε0 hε5 hmax
        hB_ne hB_L hB_np (P.isLeftBlock_iff.mpr ⟨_, hyL.1⟩) hflat_len hbal_w
      have hk0 : k = 0 := by omega
      have hB_fl_eq : B_x.flatten = x₀ := by
        have h0 := hdrop_xSeq k le_rfl
        rw [Nat.sub_self, List.drop_zero] at h0
        simpa [hk0, hx0_eq] using h0
      have hp_eq : posCount posSet (y ++ B_x.flatten) = p := by
        rw [posCount_append, hB_stats.2, hyL.2]; omega
      have hi0_eq : B_x.flatten.length = i₀ := by
        rw [hB_fl_eq]; exact P.length_of_mem_left (P.mem_leftBal_iff.mp hx₀).1
      have hj0_eq : posCount posSet B_x.flatten = j₀ := by
        rw [hB_fl_eq]; exact (P.mem_leftBal_iff.mp hx₀).2
      refine ⟨hk0, ?_, ?_, ?_⟩
      · rw [← hi0_eq]; exact h2len
      · rw [← hj0_eq, ← hp_eq]; exact h2pos
      · rw [← hi0_eq, ← hj0_eq, ← hB_fl_eq]; exact hsing

/-- **Proposition 10** (`\label{proposition:maximal_epsilon_balanced}`, L360–L398): for
`0 ≤ ε ≤ 0.5`, the `ε`-balanced non-overlapping code `P.epsBalancedCode posSet ε` extracted from
`P : FimmelPartition α n` is maximal among all `ε`-balanced non-overlapping codes of length `n` over
`α` if and only if both `P.MaximalLeftCond posSet ε` and `P.MaximalRightCond posSet ε` hold. -/
theorem maximal_epsBalancedCode_iff {posSet : Finset α} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε5 : ε ≤ 0.5) :
    IsMaximalIn (· ∈ epsBalancedNonOverlappingCodes α posSet n ε)
        (P.epsBalancedCode posSet ε) ↔
      P.MaximalLeftCond posSet ε ∧ P.MaximalRightCond posSet ε := by
  refine ⟨fun hmax ↦ ⟨P.maximalLeftCond_of_maximal hε0 hε5 hmax, ?_⟩,
    fun ⟨hL, hR⟩ ↦ P.maximal_epsBalancedCode_of_conds hL hR⟩
  have hmax_symm := (P.symm_isMaximalIn_iff posSet ε).mpr hmax
  exact (P.symm_maximalLeftCond_iff posSet ε).mp
    (P.symm.maximalLeftCond_of_maximal hε0 hε5 hmax_symm)

end FimmelPartition

/-- Concrete non-vacuity witness for Proposition 10: a binary `FimmelPartition` of block length `4`
whose polarity-balanced (`ε = 0`) extraction `{[false, false, true, true]}` is nonempty and maximal
among all polarity-balanced non-overlapping codes of length `4`, satisfying both `MaximalLeftCond`
and `MaximalRightCond`. -/
theorem exists_maximal_epsBalancedCode_witness :
    ∃ (P : FimmelPartition Bool 4),
      (P.epsBalancedCode ({true} : Finset Bool) 0).Nonempty ∧
      IsMaximalIn (· ∈ epsBalancedNonOverlappingCodes Bool ({true} : Finset Bool) 4 0)
        (P.epsBalancedCode ({true} : Finset Bool) 0) ∧
      P.MaximalLeftCond ({true} : Finset Bool) 0 ∧
      P.MaximalRightCond ({true} : Finset Bool) 0 := by
  let P : FimmelPartition Bool 4 :=
    { left := fun i ↦ match i with
        | 1 => {[false]}
        | 3 => {[false, false, true]}
        | _ => ∅
      right := fun i ↦ match i with
        | 1 => {[true]}
        | 2 => {[false, true]}
        | _ => ∅
      left_one_nonempty := ⟨[false], by simp⟩
      right_one_nonempty := ⟨[true], by simp⟩
      disjoint_one := by decide
      union_one := by
        ext w
        simp only [Finset.mem_union, Finset.mem_singleton, List.mem_wordsOfLength]
        constructor
        · rintro (rfl | rfl) <;> rfl
        · intro hw
          rcases w with _ | ⟨b, _ | _⟩
          · simp at hw
          · cases b <;> simp
          · simp at hw
      disjoint_step := fun {i} hi2 hi4 ↦ by
        have hi_eq : i = 2 ∨ i = 3 := by omega
        rcases hi_eq with rfl | rfl <;> decide
      union_step := fun {i} hi2 hi4 ↦ by
        have hi_eq : i = 2 ∨ i = 3 := by omega
        ext w
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, mem_wordMul]
        rcases hi_eq with rfl | rfl
        · constructor
          · rintro (h | h)
            · simp at h
            · simp only [Finset.mem_singleton] at h; subst h
              exact ⟨1, ⟨le_rfl, le_rfl⟩, [false], by simp, [true], by simp, rfl⟩
          · rintro ⟨j, ⟨hj1, hj2⟩, u, hu, v, hv, rfl⟩
            have hj : j = 1 := by omega
            subst hj
            simp only [Finset.mem_singleton] at hu hv
            subst hu hv
            exact Or.inr (Finset.mem_singleton_self _)
        · constructor
          · rintro (h | h)
            · simp only [Finset.mem_singleton] at h; subst h
              exact ⟨1, ⟨by omega, by omega⟩, [false], by simp, [false, true], by simp, rfl⟩
            · simp at h
          · rintro ⟨j, ⟨hj1, hj2⟩, u, hu, v, hv, rfl⟩
            rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
            · simp only [Finset.mem_singleton] at hu hv
              subst hu hv
              exact Or.inl (Finset.mem_singleton_self _)
            · simp at hu
      outside_empty := fun {i} hi ↦ by
        rcases hi with rfl | hi4
        · simp
        · rcases i with _ | _ | _ | _ | k
          · simp
          · omega
          · omega
          · omega
          · simp }
  have hcode : P.code = {[false, false, true, true]} := by
    ext w
    simp only [FimmelPartition.code_def, FimmelPartition.levelUnion_def, Finset.mem_biUnion,
      Finset.mem_Icc, mem_wordMul, Finset.mem_singleton]
    constructor
    · rintro ⟨i, ⟨hi1, hi3⟩, u, hu, v, hv, rfl⟩
      rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
      · simp [P] at hv
      · simp [P] at hu
      · simp only [P, Finset.mem_singleton] at hu hv
        subst hu hv
        rfl
    · rintro rfl
      exact ⟨3, ⟨by omega, le_rfl⟩, [false, false, true], Finset.mem_singleton_self _, [true],
        Finset.mem_singleton_self _, rfl⟩
  have hbal_eq : P.epsBalancedCode ({true} : Finset Bool) 0 = {[false, false, true, true]} := by
    ext w
    rw [P.epsBalancedCode_eq_filter, Finset.mem_filter, hcode, Finset.mem_singleton]
    constructor
    · exact And.left
    · rintro rfl
      refine ⟨rfl, ?_⟩
      rw [isEpsBalanced_zero_iff_even (by decide), posCount_bool_singleton_true]
      decide
  have hmax : IsMaximalIn
      (· ∈ epsBalancedNonOverlappingCodes Bool ({true} : Finset Bool) 4 0)
      (P.epsBalancedCode ({true} : Finset Bool) 0) := by
    rw [isMaximalIn_iff_not_insert fun {_ _} hsub hD ↦ by
      rw [mem_epsBalancedNonOverlappingCodes_iff] at hD ⊢
      exact ⟨hD.1.subset hsub, fun w hw ↦ hD.2 w (hsub hw)⟩]
    refine ⟨mem_epsBalancedNonOverlappingCodes_iff.mpr
        ⟨P.epsBalancedCode_isNonOverlapping _ _, P.epsBalancedCode_isEpsBalanced _ _⟩,
      fun w hw_not hins ↦ ?_⟩
    rw [hbal_eq] at hw_not hins
    rw [mem_epsBalancedNonOverlappingCodes_iff] at hins
    have hno := hins.1
    have hbal_w := hins.2 w (Finset.mem_insert_self _ _)
    have hw_len : w.length = 4 := (isNonOverlapping_iff.mp hno).1 w (Finset.mem_insert_self _ _)
    have hw_cnt : w.count true = 2 := by
      have hb := hbal_w
      rw [isEpsBalanced_zero_iff_even (by rw [hw_len]; decide), hw_len,
        posCount_bool_singleton_true] at hb
      exact hb
    rcases w with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | _⟩⟩⟩⟩
    · simp at hw_len
    · simp at hw_len
    · simp at hw_len
    · simp at hw_len
    · cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
        (try exact absurd hw_cnt (by decide))
      · exact hw_not (Finset.mem_singleton_self _)
      · exact (isNonOverlapping_iff.mp hno).2 _ (Finset.mem_insert_self _ _) _
          (Finset.mem_insert_self _ _) [false, true] (by decide) (by decide) (by decide) (by decide)
      · exact (isNonOverlapping_iff.mp hno).2 _ (Finset.mem_insert_self _ _) _
          (Finset.mem_insert_self _ _) [false] (by decide) (by decide) (by decide) (by decide)
      · exact (isNonOverlapping_iff.mp hno).2 _ (Finset.mem_insert_self _ _) _
          (Finset.mem_insert_self _ _) [true] (by decide) (by decide) (by decide) (by decide)
      · exact (isNonOverlapping_iff.mp hno).2 _ (Finset.mem_insert_self _ _) _
          (Finset.mem_insert_self _ _) [true, false] (by decide) (by decide) (by decide) (by decide)
      · exact (isNonOverlapping_iff.mp hno).2 _ (Finset.mem_insert_self _ _) _
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          [true, true] (by decide) (by decide) (by decide) (by decide)
    · simp at hw_len
  have hconds := (P.maximal_epsBalancedCode_iff (by norm_num) (by norm_num)).mp hmax
  exact ⟨P, by rw [hbal_eq]; exact ⟨_, Finset.mem_singleton_self _⟩, hmax, hconds.1, hconds.2⟩

end Proposition10

end Papers.arxiv_2410_18458
