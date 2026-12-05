module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Heinlein, Sankaranarayanan
   Subramanian, Sergio Lucia, "Robust Model Predictive Control Exploiting Monotonicity
   Properties", arXiv:2408.17348 (v1), https://arxiv.org/abs/2408.17348, DOI:
   https://doi.org/10.1109/TAC.2025.3558137. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_17348.Defs

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Recursive Feasibility and Closed-Loop Constraint Satisfaction (Theorems 1 & 2)

Formalizes the shifting construction, one-step recursive feasibility proofs, and closed-loop
state/input constraint satisfaction theorems for partitioned robust MPC on monotone and
mixed-monotone systems in Sections III and IV-A of Heinlein, Subramanian, and Lucia
(`arXiv:2408.17348v1`):

## Main declarations

1. **One-step enclosure and horizon shifting**: `Papers.arxiv_2408_17348.step_reach_le`,
   `Papers.arxiv_2408_17348.init_and_oneStep_reach`, `Papers.arxiv_2408_17348.shiftBoxes`,
   `Papers.arxiv_2408_17348.shiftCtrls`, `Papers.arxiv_2408_17348.shiftBoxes_last`,
   `Papers.arxiv_2408_17348.shift_step_cases`, `Papers.arxiv_2408_17348.step_feasible_on_one`,
   and `Papers.arxiv_2408_17348.step_feasible_on_add_two`.
2. **Closed-loop invariance and recursive feasibility (Theorems 1 & 2)**:
   `Papers.arxiv_2408_17348.mixedMonotoneMPC_step_feasible`,
   `Papers.arxiv_2408_17348.closedLoop_invariant_of_step`,
   `Papers.arxiv_2408_17348.mixedMonotoneMPC_closedLoop_invariant`,
   `Papers.arxiv_2408_17348.monotoneMPC_closedLoop_invariant`, and
   `Papers.arxiv_2408_17348.openLoopMonotoneMPC_closedLoop_invariant`.
3. **Multi-region non-vacuity witness**:
   `Papers.arxiv_2408_17348.exists_fin2_partitionedMPC_feasible_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.17348v1`):
- Theorem 1 (`\label{thm:Closed_loop}`, lines 1021–1025): `monotoneMPC_closedLoop_invariant` and
  `openLoopMonotoneMPC_closedLoop_invariant`.
- Theorem 2 (`\label{thm:Closed_loop_Mixed}`, lines 1146–1156):
  `mixedMonotoneMPC_step_feasible` and `mixedMonotoneMPC_closedLoop_invariant`.

## Formalization Notes

In lines 1020 and 1145 of `arXiv:2408.17348v1`, the control law is printed as `u_0^{0*}`; since
subregion indices are 1-based (`s ∈ {1, ..., μ_s}`), the initial control input is `u 0 (sFirst μ_s)`
(equal to `u 0 s` for every `s` by eq. (4g)/(8g)). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2408_17348

open Dynamics

section RecursiveFeasibility

private lemma decomp_subbox_bounds {n_x n_u n_p : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {pMin pMax : Fin n_p → ℝ}
    (hd : IsDecompositionFun f d 𝕏 𝕌 (Set.Icc pMin pMax)) (hp : pMin ≤ pMax)
    {xL xU x : Fin n_x → ℝ} (hsub : Set.Icc xL xU ⊆ 𝕏) (hx : x ∈ Set.Icc xL xU)
    {u : Fin n_u → ℝ} (hu : u ∈ 𝕌) :
    d xL pMin u xU pMax ≤ d x pMin u x pMax ∧ d x pMax u x pMin ≤ d xU pMax u xL pMin := by
  have hxL := hsub (Set.left_mem_Icc.mpr (hx.1.trans hx.2))
  have hxU := hsub (Set.right_mem_Icc.mpr (hx.1.trans hx.2))
  have hxm := hsub hx; have hpL := Set.left_mem_Icc.mpr hp; have hpU := Set.right_mem_Icc.mpr hp
  exact ⟨(hd.mono_left hxL hxm hxU hx.1 hpL hpL hpU le_rfl hu).trans
      (hd.anti_right hxm hxm hxU hx.2 hpL hpU hpU le_rfl hu),
    (hd.mono_left hxm hxU hxm hx.2 hpU hpU hpL le_rfl hu).trans
      (hd.anti_right hxU hxL hxm hx.1 hpU hpL hpL le_rfl hu)⟩

/-- One-step reachability endpoint ordering under `IsBoxPartitionConstraint`. -/
theorem step_reach_le {n_x n_u n_p μ_s n_h : ℕ} [NeZero μ_s]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {pMin pMax : Fin n_p → ℝ}
    {h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)}
    (hd : IsDecompositionFun f d 𝕏 𝕌 (Set.Icc pMin pMax)) (hp : pMin ≤ pMax)
    (hh : IsBoxPartitionConstraint h)
    {xMinusK xPlusK xMinusNext xPlusNext : Fin μ_s → (Fin n_x → ℝ)} {uK : Fin μ_s → (Fin n_u → ℝ)}
    (hub : ∀ s, d (xPlusK s) pMax (uK s) (xMinusK s) pMin ≤ xPlusNext (sLast μ_s))
    (hlb : ∀ s, xMinusNext (sFirst μ_s) ≤ d (xMinusK s) pMin (uK s) (xPlusK s) pMax)
    (hstate : Set.Icc (xMinusK (sFirst μ_s)) (xPlusK (sLast μ_s)) ⊆ 𝕏)
    (hu : ∀ s, uK s ∈ 𝕌) (hpart : h (fun s ↦ (xMinusK s, xPlusK s)) ≤ 0) :
    xMinusNext (sFirst μ_s) ≤ xPlusNext (sLast μ_s) := by
  have hle := hh.sub_le hpart (sFirst μ_s)
  have hsub := (hh.subbox_subset_outer hpart (sFirst μ_s)).trans hstate
  have hreach := apply_mem_Icc_of_isDecompositionFun hd hsub Set.Subset.rfl
    (Set.left_mem_Icc.mpr hle) (hu (sFirst μ_s)) (Set.left_mem_Icc.mpr hp)
  exact (hlb (sFirst μ_s)).trans ((hreach.1.trans hreach.2).trans (hub (sFirst μ_s)))

/-- Initial box collapse and one-step reachability under `IsDecompositionFun`. -/
theorem init_and_oneStep_reach {n_x n_u n_p μ_s N : ℕ} [NeZero μ_s] [NeZero N]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {pMin pMax : Fin n_p → ℝ}
    (hd : IsDecompositionFun f d 𝕏 𝕌 (Set.Icc pMin pMax)) {x : Fin n_x → ℝ}
    {xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)}
    {u : Fin N → Fin μ_s → (Fin n_u → ℝ)}
    (hx0m : ∀ s, xMinus 0 s = x) (hx0p : ∀ s, xPlus 0 s = x)
    (hub0 : d (xPlus 0 (sFirst μ_s)) pMax (u 0 (sFirst μ_s)) (xMinus 0 (sFirst μ_s)) pMin ≤
      xPlus (0 : Fin N).succ (sLast μ_s))
    (hlb0 : xMinus (0 : Fin N).succ (sFirst μ_s) ≤
      d (xMinus 0 (sFirst μ_s)) pMin (u 0 (sFirst μ_s)) (xPlus 0 (sFirst μ_s)) pMax)
    (hstate0 : Set.Icc (xMinus 0 (sFirst μ_s)) (xPlus 0 (sLast μ_s)) ⊆ 𝕏)
    (hu0 : u 0 (sFirst μ_s) ∈ 𝕌) :
    x ∈ 𝕏 ∧ u 0 (sFirst μ_s) ∈ 𝕌 ∧
      ∀ p ∈ Set.Icc pMin pMax, f x (u 0 (sFirst μ_s)) p ∈
        Set.Icc (xMinus (0 : Fin N).succ (sFirst μ_s)) (xPlus (0 : Fin N).succ (sLast μ_s)) := by
  have hx_mem : x ∈ 𝕏 := hstate0 (by rw [hx0m, hx0p]; exact Set.left_mem_Icc.mpr le_rfl)
  refine ⟨hx_mem, hu0, fun p hp ↦ ?_⟩
  have hsubx : Set.Icc x x ⊆ 𝕏 := fun y hy ↦ by
    rw [Set.Icc_self, Set.mem_singleton_iff] at hy; exact hy ▸ hx_mem
  have hreach := apply_mem_Icc_of_isDecompositionFun hd hsubx Set.Subset.rfl
    (Set.left_mem_Icc.mpr le_rfl) hu0 hp
  rw [hx0m (sFirst μ_s), hx0p (sFirst μ_s)] at hlb0 hub0
  exact ⟨hlb0.trans hreach.1, hreach.2.trans hub0⟩

/-- One-step shifted state box sequence for horizon `N = m + 2`. -/
def shiftBoxes {n_x μ_s : ℕ} (m : ℕ) (xNext : Fin n_x → ℝ)
    (xSeq : Fin (m + 3) → Fin μ_s → (Fin n_x → ℝ)) (termSeq : Fin μ_s → (Fin n_x → ℝ)) :
    Fin (m + 3) → Fin μ_s → (Fin n_x → ℝ) :=
  fun k ↦ if hk0 : k.val = 0 then fun _ ↦ xNext
    else if hkm : k.val < m + 1 then xSeq ⟨k.val + 1, by omega⟩ else termSeq

/-- One-step shifted control sequence for horizon `N = m + 2`. -/
def shiftCtrls {n_u μ_s : ℕ} (m : ℕ) (uFirst : Fin n_u → ℝ)
    (uSeq : Fin (m + 2) → Fin μ_s → (Fin n_u → ℝ)) (termCtrl : Fin μ_s → (Fin n_u → ℝ)) :
    Fin (m + 2) → Fin μ_s → (Fin n_u → ℝ) :=
  fun k ↦ if hk0 : k.val = 0 then fun _ ↦ uFirst
    else if hkm : k.val < m + 1 then uSeq ⟨k.val + 1, by omega⟩ else termCtrl

private lemma shiftBoxes_mid {n_x μ_s : ℕ} (m : ℕ) (xNext : Fin n_x → ℝ)
    (xSeq : Fin (m + 3) → Fin μ_s → (Fin n_x → ℝ)) (termSeq : Fin μ_s → (Fin n_x → ℝ))
    {k : Fin (m + 3)} (hk0 : k.val ≠ 0) (hkm : k.val < m + 1) :
    shiftBoxes m xNext xSeq termSeq k = xSeq ⟨k.val + 1, by omega⟩ := by
  simp only [shiftBoxes, hk0, hkm, ↓reduceDIte]

private lemma shiftBoxes_ge {n_x μ_s : ℕ} (m : ℕ) (xNext : Fin n_x → ℝ)
    (xSeq : Fin (m + 3) → Fin μ_s → (Fin n_x → ℝ)) (termSeq : Fin μ_s → (Fin n_x → ℝ))
    {k : Fin (m + 3)} (hkm : m + 1 ≤ k.val) :
    shiftBoxes m xNext xSeq termSeq k = termSeq := by
  have hk0 : k.val ≠ 0 := by omega
  have hlt : ¬ k.val < m + 1 := by omega
  simp only [shiftBoxes, hk0, hlt, ↓reduceDIte]

/-- Terminal value of `shiftBoxes` at `Fin.last (m + 2)` equals `termSeq`. -/
theorem shiftBoxes_last {n_x μ_s : ℕ} (m : ℕ) (xNext : Fin n_x → ℝ)
    (xSeq : Fin (m + 3) → Fin μ_s → (Fin n_x → ℝ)) (termSeq : Fin μ_s → (Fin n_x → ℝ)) :
    shiftBoxes m xNext xSeq termSeq (Fin.last (m + 2)) = termSeq :=
  shiftBoxes_ge m xNext xSeq termSeq (by simp)

private lemma shiftCtrls_mid {n_u μ_s : ℕ} (m : ℕ) (uFirst : Fin n_u → ℝ)
    (uSeq : Fin (m + 2) → Fin μ_s → (Fin n_u → ℝ)) (termCtrl : Fin μ_s → (Fin n_u → ℝ))
    {k : Fin (m + 2)} (hk0 : k.val ≠ 0) (hkm : k.val < m + 1) :
    shiftCtrls m uFirst uSeq termCtrl k = uSeq ⟨k.val + 1, by omega⟩ := by
  simp only [shiftCtrls, hk0, hkm, ↓reduceDIte]

private lemma shiftCtrls_last {n_u μ_s : ℕ} (m : ℕ) (uFirst : Fin n_u → ℝ)
    (uSeq : Fin (m + 2) → Fin μ_s → (Fin n_u → ℝ)) (termCtrl : Fin μ_s → (Fin n_u → ℝ))
    {k : Fin (m + 2)} (hkm : k.val = m + 1) :
    shiftCtrls m uFirst uSeq termCtrl k = termCtrl := by
  have hk0 : k.val ≠ 0 := by omega
  have hlt : ¬ k.val < m + 1 := by omega
  simp only [shiftCtrls, hk0, hlt, ↓reduceDIte]

/-- Case analysis on horizon step `k : Fin (m + 2)` for shifted box and control sequences. -/
theorem shift_step_cases {n_x n_u μ_s : ℕ} (m : ℕ) (xNext : Fin n_x → ℝ)
    (xMinus xPlus : Fin (m + 3) → Fin μ_s → (Fin n_x → ℝ))
    (termMinus termPlus : Fin μ_s → (Fin n_x → ℝ))
    (uFirst : Fin n_u → ℝ) (uSeq : Fin (m + 2) → Fin μ_s → (Fin n_u → ℝ))
    (termCtrl : Fin μ_s → (Fin n_u → ℝ)) (k : Fin (m + 2)) :
    (shiftBoxes m xNext xMinus termMinus k.castSucc = (fun _ ↦ xNext) ∧
      shiftBoxes m xNext xPlus termPlus k.castSucc = (fun _ ↦ xNext) ∧
      shiftCtrls m uFirst uSeq termCtrl k = (fun _ ↦ uFirst) ∧
      ((m = 0 ∧ shiftBoxes m xNext xMinus termMinus k.succ = termMinus ∧
          shiftBoxes m xNext xPlus termPlus k.succ = termPlus) ∨
        (0 < m ∧ shiftBoxes m xNext xMinus termMinus k.succ = xMinus 2 ∧
          shiftBoxes m xNext xPlus termPlus k.succ = xPlus 2))) ∨
    (∃ k' : Fin (m + 2), k'.val = k.val + 1 ∧
      shiftBoxes m xNext xMinus termMinus k.castSucc = xMinus k'.castSucc ∧
      shiftBoxes m xNext xPlus termPlus k.castSucc = xPlus k'.castSucc ∧
      shiftCtrls m uFirst uSeq termCtrl k = uSeq k' ∧
      ((k.val < m ∧ shiftBoxes m xNext xMinus termMinus k.succ = xMinus k'.succ ∧
          shiftBoxes m xNext xPlus termPlus k.succ = xPlus k'.succ) ∨
        (k.val = m ∧ k' = Fin.last (m + 1) ∧
          shiftBoxes m xNext xMinus termMinus k.succ = termMinus ∧
          shiftBoxes m xNext xPlus termPlus k.succ = termPlus))) ∨
    (shiftBoxes m xNext xMinus termMinus k.castSucc = termMinus ∧
      shiftBoxes m xNext xPlus termPlus k.castSucc = termPlus ∧
      shiftCtrls m uFirst uSeq termCtrl k = termCtrl ∧
      shiftBoxes m xNext xMinus termMinus k.succ = termMinus ∧
      shiftBoxes m xNext xPlus termPlus k.succ = termPlus) := by
  have hklt := k.isLt
  by_cases hk0 : k.val = 0
  · obtain rfl : k = 0 := Fin.ext hk0
    refine Or.inl ⟨rfl, rfl, rfl, ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Or.inl ⟨rfl, shiftBoxes_ge 0 _ _ _ (by simp), shiftBoxes_ge 0 _ _ _ (by simp)⟩
    · exact Or.inr ⟨hm, shiftBoxes_mid m _ _ _ (by simp) (by simp [hm]),
        shiftBoxes_mid m _ _ _ (by simp) (by simp [hm])⟩
  · by_cases hkm : k.val ≤ m
    · refine Or.inr (Or.inl ⟨⟨k.val + 1, by omega⟩, rfl, ?_, ?_, ?_, ?_⟩)
      · exact shiftBoxes_mid m _ _ _ (by simp [hk0]) (by simp [hkm])
      · exact shiftBoxes_mid m _ _ _ (by simp [hk0]) (by simp [hkm])
      · exact shiftCtrls_mid m _ _ _ hk0 (by omega)
      · by_cases hlt : k.val < m
        · exact Or.inl ⟨hlt, shiftBoxes_mid m _ _ _ (by simp) (by simp [hlt]),
            shiftBoxes_mid m _ _ _ (by simp) (by simp [hlt])⟩
        · have hkeq : k.val = m := by omega
          refine Or.inr ⟨hkeq, Fin.ext (by simp [hkeq]),
            shiftBoxes_ge m _ _ _ (by simp [hkeq]), shiftBoxes_ge m _ _ _ (by simp [hkeq])⟩
    · have hkeq : k.val = m + 1 := by omega
      exact Or.inr (Or.inr ⟨shiftBoxes_ge m _ _ _ (by simp [hkeq]),
        shiftBoxes_ge m _ _ _ (by simp [hkeq]), shiftCtrls_last m _ _ _ hkeq,
        shiftBoxes_ge m _ _ _ (by simp [hkeq]), shiftBoxes_ge m _ _ _ (by simp [hkeq])⟩)

/-- One-step shifted trajectory feasibility for horizon `N = 1`. -/
theorem step_feasible_on_one {n_x n_u n_p μ_s n_h : ℕ} [NeZero μ_s]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)}
    {pMin pMax : Fin n_p → ℝ} {xRCISMin xRCISMax : Fin n_x → ℝ}
    {h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)}
    {xRCISMinus xRCISPlus : Fin μ_s → (Fin n_x → ℝ)} {uRCIS : Fin μ_s → (Fin n_u → ℝ)}
    (hd : IsDecompositionFun f d 𝕏 𝕌 (Set.Icc pMin pMax)) (hh : IsBoxPartitionConstraint h)
    (hRCIS : IsMixedMonotoneTerminalSetOn d 𝕏 𝕌 pMin pMax
      xRCISMin xRCISMax h xRCISMinus xRCISPlus uRCIS)
    {x : Fin n_x → ℝ} {xMinus xPlus : Fin 2 → Fin μ_s → (Fin n_x → ℝ)}
    {u : Fin 1 → Fin μ_s → (Fin n_u → ℝ)}
    (hfeas : IsMixedMonotoneMPCFeasibleOn (N := 1) d 𝕏 𝕌 pMin pMax
      xRCISMin xRCISMax h x xMinus xPlus u) :
    x ∈ 𝕏 ∧ u 0 (sFirst μ_s) ∈ 𝕌 ∧
      ∀ p ∈ Set.Icc pMin pMax, f x (u 0 (sFirst μ_s)) p ∈ 𝕏 ∧
        ∃ sStar : Fin μ_s, f x (u 0 (sFirst μ_s)) p ∈ Set.Icc (xRCISMinus sStar) (xRCISPlus sStar) ∧
          IsMixedMonotoneMPCFeasibleOn (N := 1) d 𝕏 𝕌 pMin pMax
            xRCISMin xRCISMax h (f x (u 0 (sFirst μ_s)) p)
            ![fun _ ↦ f x (u 0 (sFirst μ_s)) p, xRCISMinus]
            ![fun _ ↦ f x (u 0 (sFirst μ_s)) p, xRCISPlus]
            ![fun _ ↦ uRCIS sStar] := by
  rw [isMixedMonotoneMPCFeasibleOn_iff] at hfeas
  rw [isMixedMonotoneTerminalSetOn_iff] at hRCIS
  rcases hfeas with ⟨hx0m, hx0p, hub, hlb, hstate, hu, hterm, _, _⟩
  rcases hRCIS with ⟨rfl, rfl, hsub_rcis, hpart_rcis, hu_rcis, hlb_rcis, hub_rcis⟩
  obtain ⟨hx_mem, hu0, hreach⟩ := init_and_oneStep_reach hd hx0m hx0p
    (hub 0 (sFirst μ_s)) (hlb 0 (sFirst μ_s)) (hstate 0) (hu 0 (sFirst μ_s))
  refine ⟨hx_mem, hu0, fun p hp ↦ ?_⟩
  set xNext := f x (u 0 (sFirst μ_s)) p
  have hxNext_rcis : xNext ∈ Set.Icc (xRCISMinus (sFirst μ_s)) (xRCISPlus (sLast μ_s)) :=
    hterm (hreach p hp)
  obtain ⟨sStar, hsStar⟩ := hh.exists_mem_Icc hpart_rcis hxNext_rcis
  have hbnds := decomp_subbox_bounds hd (hp.1.trans hp.2)
    ((hh.subbox_subset_outer hpart_rcis sStar).trans hsub_rcis) hsStar (hu_rcis sStar)
  refine ⟨hsub_rcis hxNext_rcis, sStar, hsStar, ?_⟩
  rw [isMixedMonotoneMPCFeasibleOn_iff]
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun k _ ↦ ?_, fun k _ ↦ ?_, fun k ↦ ?_,
    fun k _ ↦ ?_, Set.Subset.rfl, fun _ ↦ rfl, fun k ↦ ?_⟩
  · rw [Subsingleton.elim k 0]; exact hbnds.2.trans (hub_rcis sStar).2
  · rw [Subsingleton.elim k 0]; exact (hlb_rcis sStar).1.trans hbnds.1
  · rw [Subsingleton.elim k 0]
    simpa only [Fin.castSucc_zero, Matrix.cons_val_zero, Set.Icc_self, Set.singleton_subset_iff]
      using hsub_rcis hxNext_rcis
  · rw [Subsingleton.elim k 0]; exact hu_rcis sStar
  · rw [Subsingleton.elim k 0]; exact hh.const_feasible xNext

/-- One-step shifted trajectory feasibility for horizon `N = m + 2 ≥ 2`. -/
theorem step_feasible_on_add_two {n_x n_u n_p μ_s n_h m : ℕ} [NeZero μ_s]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)}
    {pMin pMax : Fin n_p → ℝ} {xRCISMin xRCISMax : Fin n_x → ℝ}
    {h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)}
    {xRCISMinus xRCISPlus : Fin μ_s → (Fin n_x → ℝ)} {uRCIS : Fin μ_s → (Fin n_u → ℝ)}
    (hd : IsDecompositionFun f d 𝕏 𝕌 (Set.Icc pMin pMax)) (hh : IsBoxPartitionConstraint h)
    (hRCIS : IsMixedMonotoneTerminalSetOn d 𝕏 𝕌 pMin pMax
      xRCISMin xRCISMax h xRCISMinus xRCISPlus uRCIS)
    {x : Fin n_x → ℝ} {xMinus xPlus : Fin (m + 3) → Fin μ_s → (Fin n_x → ℝ)}
    {u : Fin (m + 2) → Fin μ_s → (Fin n_u → ℝ)}
    (hfeas : IsMixedMonotoneMPCFeasibleOn (N := m + 2) d 𝕏 𝕌 pMin pMax
      xRCISMin xRCISMax h x xMinus xPlus u) :
    x ∈ 𝕏 ∧ u 0 (sFirst μ_s) ∈ 𝕌 ∧
      ∀ p ∈ Set.Icc pMin pMax, f x (u 0 (sFirst μ_s)) p ∈ 𝕏 ∧
        ∃ sStar : Fin μ_s, f x (u 0 (sFirst μ_s)) p ∈ Set.Icc (xMinus 1 sStar) (xPlus 1 sStar) ∧
          xRCISMinus (sFirst μ_s) ≤ xMinus (Fin.last (m + 2)) (sFirst μ_s) ∧
          xPlus (Fin.last (m + 2)) (sLast μ_s) ≤ xRCISPlus (sLast μ_s) ∧
          ∃ (xMinusNext xPlusNext : Fin (m + 3) → Fin μ_s → (Fin n_x → ℝ))
            (uNext : Fin (m + 2) → Fin μ_s → (Fin n_u → ℝ)),
            xMinusNext (Fin.last (m + 2)) = xRCISMinus ∧
            xPlusNext (Fin.last (m + 2)) = xRCISPlus ∧
            IsMixedMonotoneMPCFeasibleOn (N := m + 2) d 𝕏 𝕌 pMin pMax
              xRCISMin xRCISMax h (f x (u 0 (sFirst μ_s)) p) xMinusNext xPlusNext uNext := by
  rw [isMixedMonotoneMPCFeasibleOn_iff] at hfeas
  rw [isMixedMonotoneTerminalSetOn_iff] at hRCIS
  rcases hfeas with ⟨hx0m, hx0p, hub, hlb, hstate, hu, hterm, _, hpart⟩
  rcases hRCIS with ⟨rfl, rfl, hsub_rcis, hpart_rcis, hu_rcis, hlb_rcis, hub_rcis⟩
  obtain ⟨hx_mem, hu0, hreach⟩ := init_and_oneStep_reach hd hx0m hx0p
    (hub 0 (sFirst μ_s)) (hlb 0 (sFirst μ_s)) (hstate 0) (hu 0 (sFirst μ_s))
  refine ⟨hx_mem, hu0, fun p hp ↦ ?_⟩
  set xNext := f x (u 0 (sFirst μ_s)) p
  have hp_le : pMin ≤ pMax := hp.1.trans hp.2
  have hxNext_1 : xNext ∈ Set.Icc (xMinus 1 (sFirst μ_s)) (xPlus 1 (sLast μ_s)) := hreach p hp
  have hxNext_box : xNext ∈ 𝕏 := hstate 1 hxNext_1
  obtain ⟨sStar, hsStar⟩ := hh.exists_mem_Icc (hpart 1) hxNext_1
  have hbnds := decomp_subbox_bounds hd hp_le
    ((hh.subbox_subset_outer (hpart 1) sStar).trans (hstate 1)) hsStar (hu 1 sStar)
  have hterm_le : xMinus (Fin.last (m + 2)) (sFirst μ_s) ≤
      xPlus (Fin.last (m + 2)) (sLast μ_s) :=
    step_reach_le hd hp_le hh (hub (Fin.last (m + 1))) (hlb (Fin.last (m + 1)))
      (hstate (Fin.last (m + 1))) (hu (Fin.last (m + 1))) (hpart (Fin.last (m + 1)))
  have hterm_min : xRCISMinus (sFirst μ_s) ≤ xMinus (Fin.last (m + 2)) (sFirst μ_s) :=
    (hterm (Set.left_mem_Icc.mpr hterm_le)).1
  have hterm_max : xPlus (Fin.last (m + 2)) (sLast μ_s) ≤ xRCISPlus (sLast μ_s) :=
    (hterm (Set.right_mem_Icc.mpr hterm_le)).2
  have hsc := shift_step_cases m xNext xMinus xPlus xRCISMinus xRCISPlus (u 1 sStar) u uRCIS
  refine ⟨hxNext_box, sStar, hsStar, hterm_min, hterm_max,
    shiftBoxes m xNext xMinus xRCISMinus, shiftBoxes m xNext xPlus xRCISPlus,
    shiftCtrls m (u 1 sStar) u uRCIS,
    shiftBoxes_last _ _ _ _, shiftBoxes_last _ _ _ _, ?_⟩
  rw [isMixedMonotoneMPCFeasibleOn_iff]
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun k s ↦ ?_, fun k s ↦ ?_, fun k ↦ ?_, fun k s ↦ ?_,
    ?_, fun _ ↦ rfl, fun k ↦ ?_⟩
  · rcases hsc k with ⟨hm, hp', hu', ⟨rfl, _, hps⟩ | ⟨_, _, hps⟩⟩ |
      ⟨k', _, hm, hp', hu', ⟨_, _, hps⟩ | ⟨_, rfl, _, hps⟩⟩ | ⟨hm, hp', hu', _, hps⟩
    · rw [hm, hp', hu', hps]
      have h2 : (1 : Fin 2).succ = Fin.last 2 := by ext; simp
      exact (hbnds.2.trans (h2 ▸ hub 1 sStar)).trans hterm_max
    · rw [hm, hp', hu', hps]; exact hbnds.2.trans (hub 1 sStar)
    · rw [hm, hp', hu', hps]; exact hub k' s
    · rw [hm, hp', hu', hps]; exact (hub (Fin.last (m + 1)) s).trans hterm_max
    · rw [hm, hp', hu', hps]; exact (hub_rcis s).2
  · rcases hsc k with ⟨hm, hp', hu', ⟨rfl, hms, _⟩ | ⟨_, hms, _⟩⟩ |
      ⟨k', _, hm, hp', hu', ⟨_, hms, _⟩ | ⟨_, rfl, hms, _⟩⟩ | ⟨hm, hp', hu', hms, _⟩
    · rw [hm, hp', hu', hms]
      have h2 : (1 : Fin 2).succ = Fin.last 2 := by ext; simp
      exact hterm_min.trans ((h2 ▸ hlb 1 sStar).trans hbnds.1)
    · rw [hm, hp', hu', hms]; exact (hlb 1 sStar).trans hbnds.1
    · rw [hm, hp', hu', hms]; exact hlb k' s
    · rw [hm, hp', hu', hms]; exact hterm_min.trans (hlb (Fin.last (m + 1)) s)
    · rw [hm, hp', hu', hms]; exact (hlb_rcis s).1
  · rcases hsc k with ⟨hm, hp', _⟩ | ⟨k', _, hm, hp', _⟩ | ⟨hm, hp', _⟩
    · rw [hm, hp']; simpa only [Set.Icc_self, Set.singleton_subset_iff] using hxNext_box
    · rw [hm, hp']; exact hstate k'
    · rw [hm, hp']; exact hsub_rcis
  · rcases hsc k with ⟨_, _, hu', _⟩ | ⟨k', _, _, _, hu', _⟩ | ⟨_, _, hu', _⟩
    · rw [hu']; exact hu 1 sStar
    · rw [hu']; exact hu k' s
    · rw [hu']; exact hu_rcis s
  · rw [shiftBoxes_last, shiftBoxes_last]
  · rcases hsc k with ⟨hm, hp', _⟩ | ⟨k', _, hm, hp', _⟩ | ⟨hm, hp', _⟩
    · rw [hm, hp']; exact hh.const_feasible xNext
    · rw [hm, hp']; exact hpart k'
    · rw [hm, hp']; exact hpart_rcis

/-- One-step recursive feasibility and constraint satisfaction for partitioned closed-loop
mixed-monotone robust MPC (`N ≥ 1`). -/
theorem mixedMonotoneMPC_step_feasible {n_x n_u n_p μ_s n_h N : ℕ} [NeZero μ_s] [NeZero N]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {xMin xMax : Fin n_x → ℝ} {𝕌 : Set (Fin n_u → ℝ)} {pMin pMax : Fin n_p → ℝ}
    {xRCISMin xRCISMax : Fin n_x → ℝ}
    {h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)}
    {xRCISMinus xRCISPlus : Fin μ_s → (Fin n_x → ℝ)} {uRCIS : Fin μ_s → (Fin n_u → ℝ)}
    (hd : IsDecompositionFun f d (Set.Icc xMin xMax) 𝕌 (Set.Icc pMin pMax))
    (hh : IsBoxPartitionConstraint h)
    (hRCIS : IsMixedMonotoneTerminalSet d xMin xMax 𝕌 pMin pMax
      xRCISMin xRCISMax h xRCISMinus xRCISPlus uRCIS)
    {x : Fin n_x → ℝ} {xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)}
    {u : Fin N → Fin μ_s → (Fin n_u → ℝ)}
    (hfeas : IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax
      xRCISMin xRCISMax h x xMinus xPlus u) :
    x ∈ Set.Icc xMin xMax ∧ u 0 (sFirst μ_s) ∈ 𝕌 ∧
      ∀ p ∈ Set.Icc pMin pMax, f x (u 0 (sFirst μ_s)) p ∈ Set.Icc xMin xMax ∧
        ∃ (xMinus' xPlus' : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
          (u' : Fin N → Fin μ_s → (Fin n_u → ℝ)),
          IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax
            xRCISMin xRCISMax h (f x (u 0 (sFirst μ_s)) p) xMinus' xPlus' u' := by
  rw [isMixedMonotoneTerminalSet_iff] at hRCIS
  rw [isMixedMonotoneMPCFeasible_iff] at hfeas
  simp only [isMixedMonotoneMPCFeasible_iff]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rcases k with _ | m
  · have h1 := step_feasible_on_one hd hh hRCIS hfeas
    exact ⟨h1.1, h1.2.1, fun p hp ↦ let ⟨hx, _, _, hf'⟩ := h1.2.2 p hp; ⟨hx, _, _, _, hf'⟩⟩
  · have h2 := step_feasible_on_add_two hd hh hRCIS hfeas
    exact ⟨h2.1, h2.2.1, fun p hp ↦
      let ⟨hx, _, _, _, _, _, _, _, _, _, hf'⟩ := h2.2.2 p hp; ⟨hx, _, _, _, hf'⟩⟩

/-- Generic closed-loop invariance induction from a one-step feasibility preservation lemma. -/
theorem closedLoop_invariant_of_step {n_x n_u n_p μ_s N : ℕ} [NeZero μ_s] [NeZero N]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {pMin pMax : Fin n_p → ℝ}
    (P : (Fin n_x → ℝ) → (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) →
      (Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ)) → (Fin N → Fin μ_s → (Fin n_u → ℝ)) → Prop)
    (hstep : ∀ x xm xp u, P x xm xp u → x ∈ 𝕏 ∧ u 0 (sFirst μ_s) ∈ 𝕌 ∧
      ∀ pk ∈ Set.Icc pMin pMax, f x (u 0 (sFirst μ_s)) pk ∈ 𝕏 ∧
        ∃ xm' xp' u', P (f x (u 0 (sFirst μ_s)) pk) xm' xp' u')
    {π : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    (hπ : ∀ x, (∃ xm xp u, P x xm xp u) → ∃ xm xp u, P x xm xp u ∧ π x = u 0 (sFirst μ_s))
    {x₀ : Fin n_x → ℝ} (hx₀ : ∃ xm xp u, P x₀ xm xp u)
    {p : ℕ → Fin n_p → ℝ} (hp : ∀ k, p k ∈ Set.Icc pMin pMax) (k : ℕ) :
    closedLoopState f π p x₀ k ∈ 𝕏 ∧ π (closedLoopState f π p x₀ k) ∈ 𝕌 ∧
      ∃ xm xp u, P (closedLoopState f π p x₀ k) xm xp u := by
  have hall : ∀ m, ∃ xm xp u, P (closedLoopState f π p x₀ m) xm xp u := by
    intro m; induction m with
    | zero => simpa only [closedLoopState_zero] using hx₀
    | succ m ih =>
        obtain ⟨xm, xp, u, hf, hpi⟩ := hπ _ ih
        rw [closedLoopState_succ, hpi]; exact ((hstep _ xm xp u hf).2.2 (p m) (hp m)).2
  obtain ⟨xm, xp, u, hf, hpi⟩ := hπ _ (hall k)
  have hs := hstep _ xm xp u hf
  exact ⟨hs.1, hpi ▸ hs.2.1, xm, xp, u, hf⟩

/-- **Theorem 2**: closed-loop state/input constraint
satisfaction and recursive feasibility for partitioned closed-loop mixed-monotone MPC
`𝒫_N^{CL_d}(x)`. -/
theorem mixedMonotoneMPC_closedLoop_invariant {n_x n_u n_p μ_s n_h N : ℕ} [NeZero μ_s] [NeZero N]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {xMin xMax : Fin n_x → ℝ} {𝕌 : Set (Fin n_u → ℝ)} {pMin pMax : Fin n_p → ℝ}
    {xRCISMin xRCISMax : Fin n_x → ℝ}
    {h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)}
    {xRCISMinus xRCISPlus : Fin μ_s → (Fin n_x → ℝ)} {uRCIS : Fin μ_s → (Fin n_u → ℝ)}
    (hd : IsDecompositionFun f d (Set.Icc xMin xMax) 𝕌 (Set.Icc pMin pMax))
    (hh : IsBoxPartitionConstraint h)
    (hRCIS : IsMixedMonotoneTerminalSet d xMin xMax 𝕌 pMin pMax
      xRCISMin xRCISMax h xRCISMinus xRCISPlus uRCIS)
    {π : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    (hπ : ∀ x, (∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
        (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
        IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax
          xRCISMin xRCISMax h x xMinus xPlus u) →
      ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
        (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
        IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax
          xRCISMin xRCISMax h x xMinus xPlus u ∧ π x = u 0 (sFirst μ_s))
    {x₀ : Fin n_x → ℝ}
    (hx₀ : ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
      (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
      IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax
        xRCISMin xRCISMax h x₀ xMinus xPlus u)
    {p : ℕ → Fin n_p → ℝ} (hp : ∀ k, p k ∈ Set.Icc pMin pMax) (k : ℕ) :
    closedLoopState f π p x₀ k ∈ Set.Icc xMin xMax ∧
      π (closedLoopState f π p x₀ k) ∈ 𝕌 ∧
      ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
        (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
        IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax
          xRCISMin xRCISMax h (closedLoopState f π p x₀ k) xMinus xPlus u :=
  closedLoop_invariant_of_step
    (IsMixedMonotoneMPCFeasible d xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h)
    (fun _ _ _ _ hf ↦ mixedMonotoneMPC_step_feasible hd hh hRCIS hf) hπ hx₀ hp k

/-- **Theorem 1**: closed-loop state/input constraint satisfaction and
recursive feasibility for partitioned closed-loop monotone MPC `𝒫_N^{CL}(x)`. -/
theorem monotoneMPC_closedLoop_invariant {n_x n_u n_p μ_s n_h N : ℕ} [NeZero μ_s] [NeZero N]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {xMin xMax : Fin n_x → ℝ} {𝕌 : Set (Fin n_u → ℝ)} {pMin pMax : Fin n_p → ℝ}
    {xRCISMin xRCISMax : Fin n_x → ℝ}
    {h : (Fin μ_s → (Fin n_x → ℝ) × (Fin n_x → ℝ)) → (Fin n_h → ℝ)}
    {xRCISMinus xRCISPlus : Fin μ_s → (Fin n_x → ℝ)} {uRCIS : Fin μ_s → (Fin n_u → ℝ)}
    (hf : IsMonotoneSystemOn f (Set.Icc xMin xMax) 𝕌 (Set.Icc pMin pMax))
    (hcont : ContinuousOn
      (fun q : (Fin n_x → ℝ) × (Fin n_u → ℝ) × (Fin n_p → ℝ) ↦ f q.1 q.2.1 q.2.2)
      (Set.Icc xMin xMax ×ˢ 𝕌 ×ˢ Set.Icc pMin pMax))
    (hh : IsBoxPartitionConstraint h)
    (hRCIS : IsMixedMonotoneTerminalSet (fun x p u _ _ ↦ f x u p)
      xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax h xRCISMinus xRCISPlus uRCIS)
    {π : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    (hπ : ∀ x, (∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
        (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
        IsMonotoneMPCFeasible f xMin xMax 𝕌 pMin pMax
          xRCISMin xRCISMax h x xMinus xPlus u) →
      ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
        (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
        IsMonotoneMPCFeasible f xMin xMax 𝕌 pMin pMax
          xRCISMin xRCISMax h x xMinus xPlus u ∧ π x = u 0 (sFirst μ_s))
    {x₀ : Fin n_x → ℝ}
    (hx₀ : ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
      (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
      IsMonotoneMPCFeasible f xMin xMax 𝕌 pMin pMax
        xRCISMin xRCISMax h x₀ xMinus xPlus u)
    {p : ℕ → Fin n_p → ℝ} (hp : ∀ k, p k ∈ Set.Icc pMin pMax) (k : ℕ) :
    closedLoopState f π p x₀ k ∈ Set.Icc xMin xMax ∧
      π (closedLoopState f π p x₀ k) ∈ 𝕌 ∧
      ∃ (xMinus xPlus : Fin (N + 1) → Fin μ_s → (Fin n_x → ℝ))
        (u : Fin N → Fin μ_s → (Fin n_u → ℝ)),
        IsMonotoneMPCFeasible f xMin xMax 𝕌 pMin pMax
          xRCISMin xRCISMax h (closedLoopState f π p x₀ k) xMinus xPlus u := by
  simp only [isMonotoneMPCFeasible_iff] at hπ hx₀ ⊢
  exact mixedMonotoneMPC_closedLoop_invariant (IsDecompositionFun.of_isMonotoneSystemOn hf hcont)
    hh hRCIS hπ hx₀ hp k

/-- Open-loop (`μ_s = 1`) specialization `𝒫_N^{OL}(x)` of Theorem 1 (Section III). -/
theorem openLoopMonotoneMPC_closedLoop_invariant {n_x n_u n_p N : ℕ} [NeZero N]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_x → ℝ)}
    {xMin xMax : Fin n_x → ℝ} {𝕌 : Set (Fin n_u → ℝ)} {pMin pMax : Fin n_p → ℝ}
    {xRCISMin xRCISMax : Fin n_x → ℝ} {uRCIS : Fin 1 → (Fin n_u → ℝ)}
    (hf : IsMonotoneSystemOn f (Set.Icc xMin xMax) 𝕌 (Set.Icc pMin pMax))
    (hcont : ContinuousOn
      (fun q : (Fin n_x → ℝ) × (Fin n_u → ℝ) × (Fin n_p → ℝ) ↦ f q.1 q.2.1 q.2.2)
      (Set.Icc xMin xMax ×ˢ 𝕌 ×ˢ Set.Icc pMin pMax))
    (hRCIS : IsMixedMonotoneTerminalSet (fun x p u _ _ ↦ f x u p)
      xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax
      (fun boxes : Fin 1 → (Fin n_x → ℝ) × (Fin n_x → ℝ) ↦
        (boxes (sFirst 1)).1 - (boxes (sLast 1)).2)
      (fun _ ↦ xRCISMin) (fun _ ↦ xRCISMax) uRCIS)
    {π : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    (hπ : ∀ x, (∃ (xMinus xPlus : Fin (N + 1) → Fin 1 → (Fin n_x → ℝ))
        (u : Fin N → Fin 1 → (Fin n_u → ℝ)),
        IsMonotoneMPCFeasible f xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax
          (fun boxes : Fin 1 → (Fin n_x → ℝ) × (Fin n_x → ℝ) ↦
            (boxes (sFirst 1)).1 - (boxes (sLast 1)).2) x xMinus xPlus u) →
      ∃ (xMinus xPlus : Fin (N + 1) → Fin 1 → (Fin n_x → ℝ))
        (u : Fin N → Fin 1 → (Fin n_u → ℝ)),
        IsMonotoneMPCFeasible f xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax
          (fun boxes : Fin 1 → (Fin n_x → ℝ) × (Fin n_x → ℝ) ↦
            (boxes (sFirst 1)).1 - (boxes (sLast 1)).2) x xMinus xPlus u ∧
        π x = u 0 (sFirst 1))
    {x₀ : Fin n_x → ℝ}
    (hx₀ : ∃ (xMinus xPlus : Fin (N + 1) → Fin 1 → (Fin n_x → ℝ))
      (u : Fin N → Fin 1 → (Fin n_u → ℝ)),
      IsMonotoneMPCFeasible f xMin xMax 𝕌 pMin pMax xRCISMin xRCISMax
        (fun boxes : Fin 1 → (Fin n_x → ℝ) × (Fin n_x → ℝ) ↦
          (boxes (sFirst 1)).1 - (boxes (sLast 1)).2) x₀ xMinus xPlus u)
    {p : ℕ → Fin n_p → ℝ} (hp : ∀ k, p k ∈ Set.Icc pMin pMax) (k : ℕ) :
    closedLoopState f π p x₀ k ∈ Set.Icc xMin xMax ∧
      π (closedLoopState f π p x₀ k) ∈ 𝕌 := by
  have hinv := monotoneMPC_closedLoop_invariant hf hcont isBoxPartitionConstraint_fin1
    hRCIS hπ hx₀ hp k
  exact ⟨hinv.1, hinv.2.1⟩

/-- Non-vacuity witness for multi-region (`μ_s = 2`) `BoxSplitTree`, `IsMixedMonotoneTerminalSet`,
and `IsMixedMonotoneMPCFeasible` (for `x_{k+1} = (3/2) x_k + u_k + p_k` with `u ∈ [-1, 1]` and
`p ∈ [-1/4, 1/4]`, which has no single-input RCIS on `[-1, 1]` yet is stabilized by partitioned
recourse `u = 3/4` on `[-1, 0]` and `u = -3/4` on `[0, 1]`). -/
theorem exists_fin2_partitionedMPC_feasible_witness :
    ∃ (t : BoxSplitTree 1)
      (xRCISMinus xRCISPlus : Fin t.leafCount → (Fin 1 → ℝ))
      (uRCIS : Fin t.leafCount → (Fin 1 → ℝ))
      (xMinus xPlus : Fin 2 → Fin t.leafCount → (Fin 1 → ℝ))
      (u : Fin 1 → Fin t.leafCount → (Fin 1 → ℝ)),
      t.leafCount = 2 ∧
      IsBoxPartitionConstraint t.constraintFun ∧
      IsMixedMonotoneTerminalSet (fun x p u _ _ ↦ ((3 / 2 : ℝ) • x + u + p : Fin 1 → ℝ))
        (fun _ ↦ -2) (fun _ ↦ 2) (Set.Icc (fun _ ↦ -1) (fun _ ↦ 1))
        (fun _ ↦ -1 / 4) (fun _ ↦ 1 / 4) (fun _ ↦ -1) (fun _ ↦ 1)
        t.constraintFun xRCISMinus xRCISPlus uRCIS ∧
      IsMixedMonotoneMPCFeasible (N := 1)
        (fun x p u _ _ ↦ ((3 / 2 : ℝ) • x + u + p : Fin 1 → ℝ))
        (fun _ ↦ -2) (fun _ ↦ 2) (Set.Icc (fun _ ↦ -1) (fun _ ↦ 1))
        (fun _ ↦ -1 / 4) (fun _ ↦ 1 / 4) (fun _ ↦ -1) (fun _ ↦ 1)
        t.constraintFun (fun _ ↦ 0) xMinus xPlus u := by
  let t : BoxSplitTree 1 := .node 0 .leaf .leaf
  let boxes : Fin t.leafCount → (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
    t.evalBoxes (fun _ ↦ -1) (fun _ ↦ 1)
  let xRCISMinus : Fin t.leafCount → (Fin 1 → ℝ) := fun s ↦ (boxes s).1
  let xRCISPlus : Fin t.leafCount → (Fin 1 → ℝ) := fun s ↦ (boxes s).2
  let uRCIS : Fin t.leafCount → (Fin 1 → ℝ) := ![fun _ ↦ 3 / 4, fun _ ↦ -3 / 4]
  have hboxes_eq : (fun s ↦ (xRCISMinus s, xRCISPlus s)) = boxes := by ext s <;> rfl
  have hpart : t.constraintFun (fun s ↦ (xRCISMinus s, xRCISPlus s)) ≤ 0 := by
    rw [hboxes_eq]
    exact t.constraintFun_evalBoxes_nonpos (fun _ ↦ by norm_num)
  have h0_eq : xRCISMinus (sFirst t.leafCount) = fun _ ↦ -1 := t.evalBoxes_first_fst _ _
  have h1_eq : xRCISPlus (sLast t.leafCount) = fun _ ↦ 1 := t.evalBoxes_last_snd _ _
  let s0 : Fin t.leafCount := 0
  let s1 : Fin t.leafCount := 1
  have hs_cases : ∀ s : Fin t.leafCount, s = s0 ∨ s = s1 := by
    rintro ⟨_ | _ | _, hs⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp [t] at hs
  have hb0 : xRCISMinus s0 = (fun _ ↦ -1) ∧ xRCISPlus s0 = (fun _ ↦ 0) := by
    have h0 : s0 = Fin.castAdd BoxSplitTree.leaf.leafCount 0 := rfl
    have hev : boxes (Fin.castAdd BoxSplitTree.leaf.leafCount 0) =
        (fun _ ↦ -1, Function.update (fun _ ↦ 1) 0 0) := by
      dsimp only [boxes, t]
      rw [BoxSplitTree.evalBoxes_node, Fin.addCases_left]
      simp [BoxSplitTree.evalBoxes_leaf]
    rw [h0]
    change (boxes (Fin.castAdd BoxSplitTree.leaf.leafCount 0)).1 = _ ∧
      (boxes (Fin.castAdd BoxSplitTree.leaf.leafCount 0)).2 = _
    rw [hev]; refine ⟨rfl, ?_⟩; ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; simp
  have hb1 : xRCISMinus s1 = (fun _ ↦ 0) ∧ xRCISPlus s1 = (fun _ ↦ 1) := by
    have h1 : s1 = Fin.natAdd BoxSplitTree.leaf.leafCount 0 := rfl
    have hev : boxes (Fin.natAdd BoxSplitTree.leaf.leafCount 0) =
        (Function.update (fun _ ↦ -1) 0 0, fun _ ↦ 1) := by
      dsimp only [boxes, t]
      rw [BoxSplitTree.evalBoxes_node, Fin.addCases_right]
      simp [BoxSplitTree.evalBoxes_leaf]
    rw [h1]
    change (boxes (Fin.natAdd BoxSplitTree.leaf.leafCount 0)).1 = _ ∧
      (boxes (Fin.natAdd BoxSplitTree.leaf.leafCount 0)).2 = _
    rw [hev]; refine ⟨?_, rfl⟩; ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; simp
  have hu0 : uRCIS s0 = fun _ ↦ 3 / 4 := rfl
  have hu1 : uRCIS s1 = fun _ ↦ -3 / 4 := rfl
  refine ⟨t, xRCISMinus, xRCISPlus, uRCIS,
    ![fun _ _ ↦ 0, xRCISMinus], ![fun _ _ ↦ 0, xRCISPlus], ![fun _ ↦ 0],
    rfl, isBoxPartitionConstraint_boxSplitTree t, ?_, ?_⟩
  · rw [isMixedMonotoneTerminalSet_iff, isMixedMonotoneTerminalSetOn_iff]
    refine ⟨h0_eq.symm, h1_eq.symm,
      Set.Icc_subset_Icc (fun _ ↦ by norm_num) (fun _ ↦ by norm_num),
      hpart, fun s ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun s ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩,
      fun s ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
    · rcases hs_cases s with rfl | rfl <;> simp [hu0, hu1] <;> norm_num
    · rcases hs_cases s with rfl | rfl <;> simp [hu0, hu1] <;> norm_num
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rcases hs_cases s with rfl | rfl
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb0.1, hu0]; norm_num
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb1.1, hu1]; norm_num
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rcases hs_cases s with rfl | rfl
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb0.1, hu0]; norm_num
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb1.1, hu1]; norm_num
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rcases hs_cases s with rfl | rfl
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb0.2, hu0]; norm_num
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb1.2, hu1]; norm_num
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rcases hs_cases s with rfl | rfl
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb0.2, hu0]; norm_num
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb1.2, hu1]; norm_num
  · rw [isMixedMonotoneMPCFeasible_iff, isMixedMonotoneMPCFeasibleOn_iff]
    refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun k s ↦ ?_, fun k s ↦ ?_, fun k ↦ ?_,
      fun k s ↦ ?_, ?_, fun _ ↦ rfl, fun k ↦ ?_⟩
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
      change _ ≤ xRCISPlus (sLast t.leafCount) 0
      rw [h1_eq]; norm_num
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
      change xRCISMinus (sFirst t.leafCount) 0 ≤ _
      rw [h0_eq]; norm_num
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      exact Set.Icc_subset_Icc (fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; norm_num)
        (fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; norm_num)
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      exact ⟨fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; norm_num,
        fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; norm_num⟩
    · change Set.Icc (xRCISMinus (sFirst t.leafCount)) (xRCISPlus (sLast t.leafCount)) ⊆ _
      rw [h0_eq, h1_eq]
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      exact (isBoxPartitionConstraint_boxSplitTree t).const_feasible _

end RecursiveFeasibility

end Papers.arxiv_2408_17348
