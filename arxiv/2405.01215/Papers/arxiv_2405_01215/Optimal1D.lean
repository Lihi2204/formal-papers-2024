module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyan Ma, Lipeng Zhu, Rui Zhang, "Movable
   Antenna Enhanced Wireless Sensing Via Antenna Position Optimization", arXiv:2405.01215 (v1),
   https://arxiv.org/abs/2405.01215. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2405_01215.Defs

/-!
# Globally Optimal 1D Movable-Antenna Positioning and CRB Analysis

Global optimality, sequential $N$-step position adjustment, closed-form empirical variance,
asymptotic $\mathcal{O}(A^{-2})$ scaling, parameter monotonicity, and uniform linear array
benchmarks for 1D movable-antenna positioning, proved under standard Lean axioms.

## Main declarations

* `isFeasibleP1_optimalAPV1D`, `exists_isFeasibleP1_iff`: feasibility and `(N - 1) D ≤ A` criterion.
* `adjustIndex1D`, `adjustStep1D`, `adjustStep1D_self_eq_optimalAPV1D`, `isFeasibleP1_adjustStep1D`,
  `leaveOneOutMean`, `sampleVariance_update_sub`, `sampleVariance_adjustStep1D_mono`: $N$-step
  adjustment, inductive feasibility, variance update identity, and step monotonicity.
* `sampleVariance_le_optimalAPV1D`, `sampleVariance_optimalAPV1D_eq`, `optimalVar1D_pos`,
  `crb1D_optimalAPV1D_eq`, `crb1D_optimalAPV1D_le`: global variance and 1D CRB optimality.
* `tendsto_optimalVar1D_div_sq`, `tendsto_sq_mul_crb1D_optimalAPV1D`,
  `isBigO_crb1D_optimalAPV1D_zpow_neg_two`, `optimalVar1D_strictMono_A`, `optimalVar1D_anti_D`,
  `optimalVar1D_not_mono_N_counterexample`, `mul_optimalVar1D_mono_N`, `crb1D_optimalAPV1D_anti_N`:
  $\mathcal{O}(A^{-2})$ scaling, monotonicity in $A, D$, counterexample in $N$, and repair.
* `sampleVariance_ulahAPV`, `sampleVariance_ulafAPV`, `crb1D_optimalAPV1D_eq_ulahAPV_benchmark`,
  `crb1D_optimalAPV1D_lt_ulafAPV_benchmark`, `steeringCorr1D_ulafAPV_ambiguity`: ULAH/ULAF
  benchmarks, exact `17 / 38` CRB ratio, and ULAF grating-lobe ambiguity.

## Source correspondence

* Wenyan Ma, Lipeng Zhu, and Rui Zhang, "Movable Antenna Enhanced Wireless Sensing Via Antenna
  Position Optimization", `arXiv:2405.01215v1` (`manuscript.tex`): Section II-C (`154–184`),
  Section V-A (`437–461`), and Appendix A (`555–685`).

## Formalization notes

* Appendix A (`manuscript.tex:684`) remarks that $p(A, N, D)$ increases with $N$ for
  $2 \le N \le A / D + 1$ and deduces that $\mathrm{CRB}_u(\bm{x}^\star)$ decreases with $N$. For
  $D > 0$, $p(A, N, D)$ is not nondecreasing in $N$ (`optimalVar1D_not_mono_N_counterexample`,
  `optimalVar1D_even_succ_lt`), whereas $N \cdot p(A, N, D)$ is nondecreasing for all $N$
  (`mul_optimalVar1D_mono_N`), preserving nonincrease of $\mathrm{CRB}_u(\bm{x}^\star)$ in $N$
  (`crb1D_optimalAPV1D_anti_N`).
-/

public section

namespace Papers.arxiv_2405_01215

open ProbabilityTheory

/-! ### Finite-Sum Helpers and Feasibility of `optimalAPV1D` -/

private lemma sum_range_cast (m : ℕ) :
    ∑ i ∈ Finset.range m, (i : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_cast_sq (m : ℕ) :
    ∑ i ∈ Finset.range m, (i : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
  induction m with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Whenever `(N - 1) D ≤ A`, `optimalAPV1D N A D` satisfies `IsFeasibleP1 A D`. -/
theorem isFeasibleP1_optimalAPV1D {N : ℕ} {A D : ℝ} (hA : ((N - 1 : ℕ) : ℝ) * D ≤ A) :
    IsFeasibleP1 A D (optimalAPV1D N A D) := by
  rw [isFeasibleP1_iff]; refine ⟨fun hN ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
  · by_cases h0 : (0 : ℕ) < N / 2
    · rw [optimalAPV1D_of_lt A D h0]; simp
    · obtain rfl : N = 1 := by omega
      simpa using hA
  · rw [optimalAPV1D_of_ge A D (n := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) (by simp; omega)]; simp
  · by_cases hj : (j : ℕ) < N / 2
    · rw [optimalAPV1D_of_lt A D hj, optimalAPV1D_of_lt A D (by omega), ← hij]; push_cast; linarith
    · have hj_ge : N / 2 ≤ (j : ℕ) := Nat.le_of_not_lt hj
      by_cases hi : (i : ℕ) < N / 2
      · rw [optimalAPV1D_of_ge A D hj_ge, optimalAPV1D_of_lt A D hi]
        have hcast : ((N - 1 : ℕ) : ℝ) = ((N - 1 - (j : ℕ) : ℕ) : ℝ) + (i : ℝ) + 1 := by
          conv_lhs => rw [show N - 1 = (N - 1 - (j : ℕ)) + (i : ℕ) + 1 by have := j.isLt; omega]
          push_cast; ring
        rw [hcast] at hA; linarith
      · rw [optimalAPV1D_of_ge A D hj_ge, optimalAPV1D_of_ge A D (Nat.le_of_not_lt hi),
          show N - 1 - (i : ℕ) = (N - 1 - (j : ℕ)) + 1 by have := j.isLt; omega]
        push_cast; linarith

/-- For `0 < N`, a feasible 1D APV exists if and only if `(N - 1) D ≤ A`. -/
theorem exists_isFeasibleP1_iff {N : ℕ} {A D : ℝ} (hN : 0 < N) :
    (∃ x : Fin N → ℝ, IsFeasibleP1 A D x) ↔ ((N - 1 : ℕ) : ℝ) * D ≤ A :=
  ⟨fun ⟨_, hx⟩ ↦ hx.bound_length hN, fun hA ↦ ⟨optimalAPV1D N A D, isFeasibleP1_optimalAPV1D hA⟩⟩

/-! ### Sequential $N$-Step Position Adjustment Procedure -/

/-- Antenna index updated at step `k`: `k` if `k < N / 2`, else `N - 1 - (k - N / 2)`. -/
def adjustIndex1D (N k : ℕ) : ℕ := if k < N / 2 then k else N - 1 - (k - N / 2)
theorem adjustIndex1D_def (N k : ℕ) :
    adjustIndex1D N k = if k < N / 2 then k else N - 1 - (k - N / 2) := by rfl
@[simp] theorem adjustIndex1D_apply (N k : ℕ) :
    adjustIndex1D N k = if k < N / 2 then k else N - 1 - (k - N / 2) := by rfl

/-- Every active step `k < N` targets a valid index below `N`. -/
theorem adjustIndex1D_lt {N k : ℕ} (hk : k < N) : adjustIndex1D N k < N := by
  rw [adjustIndex1D_apply]; split_ifs <;> omega

/-- Sequential 1D adjustment updating `adjustIndex1D N s` to `optimalAPV1D` at step `s + 1`. -/
noncomputable def adjustStep1D {N : ℕ} (A D : ℝ) (x : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => x
  | s + 1 => if hs : s < N then
      let idx : Fin N := ⟨adjustIndex1D N s, adjustIndex1D_lt hs⟩
      Function.update (adjustStep1D A D x s) idx (optimalAPV1D N A D idx)
    else adjustStep1D A D x s

theorem adjustStep1D_def {N : ℕ} (A D : ℝ) (x : Fin N → ℝ) (k : ℕ) :
    adjustStep1D A D x k = match k with
      | 0 => x
      | s + 1 => if hs : s < N then
          let idx : Fin N := ⟨adjustIndex1D N s, adjustIndex1D_lt hs⟩
          Function.update (adjustStep1D A D x s) idx (optimalAPV1D N A D idx)
        else adjustStep1D A D x s := by cases k <;> rfl
@[simp] theorem adjustStep1D_zero {N : ℕ} (A D : ℝ) (x : Fin N → ℝ) :
    adjustStep1D A D x 0 = x := by rfl

/-- Active step transition of `adjustStep1D` for `s < N`. -/
theorem adjustStep1D_succ_of_lt {N : ℕ} (A D : ℝ) (x : Fin N → ℝ) {s : ℕ} (hs : s < N) :
    adjustStep1D A D x (s + 1) =
      Function.update (adjustStep1D A D x s) ⟨adjustIndex1D N s, adjustIndex1D_lt hs⟩
        (optimalAPV1D N A D ⟨adjustIndex1D N s, adjustIndex1D_lt hs⟩) := by simp [adjustStep1D, hs]

/-- Stationary transition of `adjustStep1D` for `N ≤ s`. -/
theorem adjustStep1D_succ_of_ge {N : ℕ} (A D : ℝ) (x : Fin N → ℝ) {s : ℕ} (hs : N ≤ s) :
    adjustStep1D A D x (s + 1) = adjustStep1D A D x s := by simp [adjustStep1D, not_lt.mpr hs]

private lemma adjustStep1D_apply_of_le_half {N : ℕ} (A D : ℝ) (x : Fin N → ℝ) {k : ℕ}
    (hk : k ≤ N / 2) (n : Fin N) :
    adjustStep1D A D x k n = if (n : ℕ) < k then optimalAPV1D N A D n else x n := by
  induction k with
  | zero => simp
  | succ s ih =>
    have hs_half : s < N / 2 := Nat.lt_of_succ_le hk; have hs : s < N := by omega
    rw [adjustStep1D_succ_of_lt A D x hs]
    set idx : Fin N := ⟨adjustIndex1D N s, adjustIndex1D_lt hs⟩
    have hidx : (idx : ℕ) = s := by simp [idx, hs_half]
    by_cases hns : n = idx
    · subst hns; rw [Function.update_self, hidx]; simp
    · have hval : (n : ℕ) ≠ s := fun h ↦ hns (Fin.ext (h.trans hidx.symm))
      rw [Function.update_of_ne hns, ih (Nat.le_of_lt hs_half)]
      simp [show ((n : ℕ) < s) ↔ ((n : ℕ) < s + 1) by omega]

private lemma adjustStep1D_apply_add_half {N : ℕ} (A D : ℝ) (x : Fin N → ℝ) {r : ℕ}
    (hr : r ≤ N - N / 2) (n : Fin N) :
    adjustStep1D A D x (N / 2 + r) n =
      if (n : ℕ) < N / 2 ∨ N - r ≤ (n : ℕ) then optimalAPV1D N A D n else x n := by
  induction r with
  | zero => simp [adjustStep1D_apply_of_le_half A D x le_rfl n, not_le.mpr n.isLt]
  | succ t ih =>
    have hs : N / 2 + t < N := by omega
    rw [show N / 2 + (t + 1) = (N / 2 + t) + 1 by omega, adjustStep1D_succ_of_lt A D x hs]
    set idx : Fin N := ⟨adjustIndex1D N (N / 2 + t), adjustIndex1D_lt hs⟩
    have hidx : (idx : ℕ) = N - (t + 1) := by
      change adjustIndex1D N (N / 2 + t) = N - (t + 1)
      rw [adjustIndex1D_apply]; simp [show ¬(N / 2 + t < N / 2) by omega]; omega
    by_cases hns : n = idx
    · subst hns; have hcond : (idx : ℕ) < N / 2 ∨ N - (t + 1) ≤ (idx : ℕ) := Or.inr (by omega)
      rw [Function.update_self, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    · have hval : (n : ℕ) ≠ N - (t + 1) := fun h ↦ hns (Fin.ext (h.trans hidx.symm))
      rw [Function.update_of_ne hns, ih (by omega)]
      simp [show (N - t ≤ (n : ℕ)) ↔ (N - (t + 1) ≤ (n : ℕ)) by omega]

/-- After `N` sequential adjustments, `adjustStep1D A D x N` equals `optimalAPV1D N A D`. -/
theorem adjustStep1D_self_eq_optimalAPV1D {N : ℕ} (A D : ℝ) (x : Fin N → ℝ) :
    adjustStep1D A D x N = optimalAPV1D N A D := by
  ext n; have h := adjustStep1D_apply_add_half A D x (r := N - N / 2) le_rfl n
  have hall : (n : ℕ) < N / 2 ∨ N - (N - N / 2) ≤ (n : ℕ) := by omega
  rwa [show N / 2 + (N - N / 2) = N by omega, ite_eq_left_iff.mpr fun hc ↦ absurd hall hc] at h

/-- Concrete four-antenna trace of `adjustStep1D` from `![1, 3, 6, 7.5]` with `A = 8, D = 1`. -/
theorem adjustStep1D_four_example :
    let x : Fin 4 → ℝ := ![1, 3, 6, (7.5 : ℝ)]
    adjustStep1D 8 1 x 0 = ![1, 3, 6, (7.5 : ℝ)] ∧ adjustStep1D 8 1 x 1 = ![0, 3, 6, (7.5 : ℝ)] ∧
      adjustStep1D 8 1 x 2 = ![0, 1, 6, (7.5 : ℝ)] ∧ adjustStep1D 8 1 x 3 = ![0, 1, 6, 8] ∧
      adjustStep1D 8 1 x 4 = ![0, 1, 7, 8] ∧ optimalAPV1D 4 8 1 = ![0, 1, 7, 8] := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> · ext i; fin_cases i <;>
    norm_num [adjustStep1D_succ_of_lt, adjustIndex1D_apply, optimalAPV1D_apply,
      Function.update_apply]

private lemma isFeasibleP1_reflect {N : ℕ} {A D : ℝ} {y : Fin N → ℝ} (hy : IsFeasibleP1 A D y) :
    IsFeasibleP1 A D (fun n ↦ A - y n.rev) := by
  rw [isFeasibleP1_iff] at hy ⊢; refine ⟨fun hN ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
  · rw [show (⟨0, hN⟩ : Fin N).rev = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ from
      Fin.ext (by simp [Fin.rev])]; linarith [(hy.1 hN).2]
  · rw [show (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).rev = ⟨0, hN⟩ from
      Fin.ext (by simp [Fin.rev]; omega)]; linarith [(hy.1 hN).1]
  · linarith [hy.2 j.rev i.rev (by simp only [Fin.val_rev]; have := j.isLt; omega)]

private lemma isFeasibleP1_update_left {N : ℕ} {A D : ℝ} {y : Fin N → ℝ} (hy : IsFeasibleP1 A D y)
    (l : Fin N) (hprev : ∀ p : Fin N, p.val + 1 = l.val → y p = (p : ℝ) * D) :
    IsFeasibleP1 A D (Function.update y l ((l : ℝ) * D)) := by
  rw [isFeasibleP1_iff] at hy ⊢; refine ⟨fun hN ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
  · by_cases h0 : (⟨0, hN⟩ : Fin N) = l
    · subst h0; simp
    · rw [Function.update_of_ne h0]; exact (hy.1 hN).1
  · by_cases hlast : (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N) = l
    · subst hlast; rw [Function.update_self]; by_cases hN1 : N = 1
      · subst hN1; have hlow := (hy.1 hN).1
        rw [show (⟨0, hN⟩ : Fin 1) = ⟨1 - 1, Nat.sub_lt hN zero_lt_one⟩ from rfl] at hlow
        simp only [Nat.sub_self, CharP.cast_eq_zero, zero_mul]; linarith [(hy.1 hN).2]
      · let p : Fin N := ⟨N - 2, by omega⟩
        have hcast : ((N - 1 : ℕ) : ℝ) * D = (p : ℝ) * D + D := by
          simp only [p]; rw [show N - 1 = (N - 2) + 1 by omega]; push_cast; ring
        simp only; linarith [hprev p (by simp [p]; omega),
          hy.2 p ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (by simp [p]; omega), (hy.1 hN).2]
    · rw [Function.update_of_ne hlast]; exact (hy.1 hN).2
  · by_cases hjl : j = l
    · subst hjl; have hil : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
      rw [Function.update_self, Function.update_of_ne hil, hprev i hij, ← hij]; push_cast; linarith
    · by_cases hil : i = l
      · subst hil; rw [Function.update_of_ne hjl, Function.update_self]; by_cases hi0 : (i : ℕ) = 0
        · have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
          have hy0 : 0 ≤ y i := by rw [show i = ⟨0, hN⟩ from Fin.ext hi0]; exact (hy.1 hN).1
          rw [hi0]; simp only [CharP.cast_eq_zero, zero_mul, sub_zero]; linarith [hy.2 i j hij]
        · let p : Fin N := ⟨(i : ℕ) - 1, by omega⟩; have hp_adj : p.val + 1 = i.val := by
            simp [p]; omega
          have hcast : (i : ℝ) * D = (p : ℝ) * D + D := by rw [← hp_adj]; push_cast; ring
          linarith [hprev p hp_adj, hy.2 p i hp_adj, hy.2 i j hij]
      · rw [Function.update_of_ne hjl, Function.update_of_ne hil]; exact hy.2 i j hij

/-- Inductive feasibility preservation across all adjustment steps `adjustStep1D A D x k`. -/
theorem isFeasibleP1_adjustStep1D {N : ℕ} {A D : ℝ} {x : Fin N → ℝ}
    (hx : IsFeasibleP1 A D x) (k : ℕ) : IsFeasibleP1 A D (adjustStep1D A D x k) := by
  induction k with
  | zero => exact hx
  | succ s ih =>
    by_cases hs : s < N
    · rw [adjustStep1D_succ_of_lt A D x hs]
      set y := adjustStep1D A D x s; set idx : Fin N := ⟨adjustIndex1D N s, adjustIndex1D_lt hs⟩
      by_cases hs_half : s < N / 2
      · have hidx : (idx : ℕ) = s := by simp [idx, hs_half]
        rw [optimalAPV1D_of_lt A D (show (idx : ℕ) < N / 2 by omega)]
        refine isFeasibleP1_update_left ih idx fun p hp ↦ ?_
        have happ := adjustStep1D_apply_of_le_half A D x (Nat.le_of_lt hs_half) p
        have hp_lt : (p : ℕ) < s := by omega
        rwa [ite_eq_left_iff.mpr fun hc ↦ absurd hp_lt hc,
          optimalAPV1D_of_lt A D (by omega)] at happ
      · set t := s - N / 2
        have hidx : (idx : ℕ) = N - 1 - t := by simp [idx, hs_half, t]
        have hrev : (idx.rev : ℕ) = t := by simp [Fin.val_rev, hidx]; omega
        have hv : optimalAPV1D N A D idx = A - (idx.rev : ℝ) * D := by
          rw [optimalAPV1D_of_ge A D (by omega), hidx, hrev, show N - 1 - (N - 1 - t) = t by omega]
        have hupd_eq : Function.update y idx (optimalAPV1D N A D idx) = fun n ↦ A -
            Function.update (fun m : Fin N ↦ A - y m.rev) idx.rev ((idx.rev : ℝ) * D) n.rev := by
          ext n; by_cases hn : n = idx
          · subst hn; rw [Function.update_self, Function.update_self, hv]
          · rw [Function.update_of_ne hn,
              Function.update_of_ne (fun h ↦ hn (Fin.rev_injective h)), Fin.rev_rev]; ring
        rw [hupd_eq]; refine isFeasibleP1_reflect
          (isFeasibleP1_update_left (isFeasibleP1_reflect ih) idx.rev fun p hp ↦ ?_)
        have happ := adjustStep1D_apply_add_half A D x (r := t) (by omega) p.rev
        have hp_rev : (p.rev : ℕ) = N - 1 - p.val := by simp [Fin.val_rev]; omega
        have hcond : (p.rev : ℕ) < N / 2 ∨ N - t ≤ (p.rev : ℕ) := Or.inr (by omega)
        rw [show N / 2 + t = s by omega, ite_eq_left_iff.mpr fun hc ↦ absurd hcond hc,
          optimalAPV1D_of_ge A D (by omega), show N - 1 - (p.rev : ℕ) = p.val by omega] at happ
        linarith
    · rw [adjustStep1D_succ_of_ge A D x (not_lt.mp hs)]; exact ih

/-! ### Leave-One-Out Variance Update and Global Optimality of `optimalAPV1D` -/

/-- Leave-one-out empirical mean `(N - 1)⁻¹ ∑_{n ≠ l} x_n` excluding coordinate `l`. -/
noncomputable def leaveOneOutMean {N : ℕ} (x : Fin N → ℝ) (l : Fin N) : ℝ :=
  (∑ n ∈ Finset.univ.erase l, x n) / ((N : ℝ) - 1)
theorem leaveOneOutMean_def {N : ℕ} (x : Fin N → ℝ) (l : Fin N) :
    leaveOneOutMean x l = (∑ n ∈ Finset.univ.erase l, x n) / ((N : ℝ) - 1) := by rfl
@[simp] theorem leaveOneOutMean_apply {N : ℕ} (x : Fin N → ℝ) (l : Fin N) :
    leaveOneOutMean x l = (∑ n ∈ Finset.univ.erase l, x n) / ((N : ℝ) - 1) := by rfl

private lemma sum_update_fin {N : ℕ} (x : Fin N → ℝ) (l : Fin N) (v : ℝ) (g : ℝ → ℝ) :
    ∑ n : Fin N, g (Function.update x l v n) = (∑ n : Fin N, g (x n)) - g (x l) + g v := by
  have h1 := Finset.add_sum_erase Finset.univ (fun n ↦ g (x n)) (Finset.mem_univ l)
  have h2 := Finset.add_sum_erase Finset.univ (fun n ↦ g (Function.update x l v n))
    (Finset.mem_univ l)
  rw [Function.update_self, Finset.sum_congr rfl fun n hn ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hn)]] at h2
  linarith

/-- Exact variance difference identity under a single-coordinate update `Function.update x l v`. -/
theorem sampleVariance_update_sub {N : ℕ} (hN : 2 ≤ N) (x : Fin N → ℝ) (l : Fin N) (v : ℝ) :
    sampleVariance (Function.update x l v) - sampleVariance x =
      (((N : ℝ) - 1) / (N : ℝ) ^ 2) * (v - x l) * (v + x l - 2 * leaveOneOutMean x l) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hN]
  have herase : ∑ n ∈ Finset.univ.erase l, x n = (∑ n : Fin N, x n) - x l := by
    linarith [Finset.add_sum_erase Finset.univ x (Finset.mem_univ l)]
  rw [sampleVariance_eq_mean_sq_sub_sq, sampleVariance_eq_mean_sq_sub_sq, sampleMean_apply,
    sampleMean_apply, Fintype.card_fin, leaveOneOutMean_apply, herase,
    sum_update_fin x l v (fun z ↦ z), sum_update_fin x l v (fun z ↦ z ^ 2)]
  field_simp [hN0, hN1]; ring

private lemma feasible_left_sign_bounds {N : ℕ} {A D : ℝ} (hN : 2 ≤ N) (hD : 0 ≤ D)
    {y : Fin N → ℝ} (hy : IsFeasibleP1 A D y) (l : Fin N) (hl : 2 * (l : ℕ) ≤ N - 1) :
    (l : ℝ) * D ≤ y l ∧ (l : ℝ) * D + y l - 2 * leaveOneOutMean y l ≤ 0 := by
  have h0_pos : 0 < N := by omega
  have hy0 : 0 ≤ y ⟨0, h0_pos⟩ := ((isFeasibleP1_iff A D y).mp hy).1 h0_pos |>.1
  have hfrom0 (n : Fin N) : (n : ℝ) * D ≤ y n := by
    have hsub := hy.sub_ge_mul (i := ⟨0, h0_pos⟩) (j := n)
      (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
    simp only [Nat.sub_zero] at hsub; linarith
  refine ⟨hfrom0 l, ?_⟩
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hN]
  have hsum_lb :
      (N : ℝ) * ((N : ℝ) - 1) / 2 * D + ((N : ℝ) - (l : ℝ)) * (y l - (l : ℝ) * D) ≤
        ∑ n : Fin N, y n := by
    have hpt (n : Fin N) :
        (n : ℝ) * D + (if n ∈ Finset.Ici l then y l - (l : ℝ) * D else 0) ≤ y n := by
      split_ifs with hn
      · have hsub := hy.sub_ge_mul (Finset.mem_Ici.mp hn)
        rw [Nat.cast_sub (Fin.le_iff_val_le_val.mp (Finset.mem_Ici.mp hn))] at hsub; linarith
      · linarith [hfrom0 n]
    refine le_trans ?_ (Finset.sum_le_sum fun n _ ↦ hpt n)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (i : ℝ)),
      sum_range_cast, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Fin.card_Ici,
      nsmul_eq_mul, Nat.cast_sub (Nat.le_of_lt l.isLt)]
  have hl_real : 2 * (l : ℝ) ≤ (N : ℝ) - 1 := by
    have : ((2 * (l : ℕ) : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hl
    rw [Nat.cast_sub (show 1 ≤ N by omega)] at this; push_cast at this; exact this
  have hterm1 : ((N : ℝ) - 1 - 2 * (l : ℝ)) * ((l : ℝ) * D - y l) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr (hfrom0 l))
  have hterm2 : -(N : ℝ) * ((N : ℝ) - 1 - 2 * (l : ℝ)) * D ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by linarith)) hD
  rw [leaveOneOutMean_apply, show ∑ n ∈ Finset.univ.erase l, y n = (∑ n : Fin N, y n) - y l by
    linarith [Finset.add_sum_erase Finset.univ y (Finset.mem_univ l)]]
  refine nonpos_of_mul_nonpos_left ?_ hN1_pos
  rw [show ((l : ℝ) * D + y l - 2 * (((∑ n : Fin N, y n) - y l) / ((N : ℝ) - 1))) *
      ((N : ℝ) - 1) = ((N : ℝ) - 1) * ((l : ℝ) * D + y l) - 2 * ((∑ n : Fin N, y n) - y l) by
    field_simp [hN1_pos.ne']]
  linarith [show ((N : ℝ) - 1) * ((l : ℝ) * D + y l) -
      2 * (((N : ℝ) * ((N : ℝ) - 1) / 2 * D + ((N : ℝ) - (l : ℝ)) * (y l - (l : ℝ) * D)) - y l) =
    ((N : ℝ) - 1 - 2 * (l : ℝ)) * ((l : ℝ) * D - y l) +
      (-(N : ℝ) * ((N : ℝ) - 1 - 2 * (l : ℝ)) * D) by ring]

private lemma leaveOneOutMean_reflect {N : ℕ} (hN : 2 ≤ N) (A : ℝ) (y : Fin N → ℝ) (l : Fin N) :
    leaveOneOutMean (fun n ↦ A - y n.rev) l.rev = A - leaveOneOutMean y l := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hN]
  rw [leaveOneOutMean_apply, leaveOneOutMean_apply]
  have hsum_y' : ∑ n ∈ Finset.univ.erase l.rev, (A - y n.rev) =
      (∑ n : Fin N, (A - y n.rev)) - (A - y l.rev.rev) := by
    linarith [Finset.add_sum_erase Finset.univ (fun n : Fin N ↦ A - y n.rev)
      (Finset.mem_univ l.rev)]
  have hsum_y : ∑ n ∈ Finset.univ.erase l, y n = (∑ n : Fin N, y n) - y l := by
    linarith [Finset.add_sum_erase Finset.univ y (Finset.mem_univ l)]
  have htot : ∑ n : Fin N, (A - y n.rev) = (N : ℝ) * A - ∑ n : Fin N, y n := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1; exact Equiv.sum_comp Fin.revPerm y
  rw [hsum_y', hsum_y, htot, Fin.rev_rev]; field_simp [hN1]; ring

/-- Left-cluster sign inequalities for `adjustStep1D` at steps `s < N / 2`. -/
theorem adjustStep1D_left_signs {N : ℕ} {A D : ℝ} (hN : 2 ≤ N) (hD : 0 ≤ D)
    {x : Fin N → ℝ} (hx : IsFeasibleP1 A D x) {s : ℕ} (hs : s < N / 2) :
    let idx : Fin N := ⟨adjustIndex1D N s, adjustIndex1D_lt (by omega)⟩
    optimalAPV1D N A D idx ≤ adjustStep1D A D x s idx ∧
      optimalAPV1D N A D idx + adjustStep1D A D x s idx -
        2 * leaveOneOutMean (adjustStep1D A D x s) idx ≤ 0 := by
  intro idx; have hidx : (idx : ℕ) = s := by simp [idx, hs]
  rw [optimalAPV1D_of_lt A D (show (idx : ℕ) < N / 2 by omega)]
  exact feasible_left_sign_bounds hN hD (isFeasibleP1_adjustStep1D hx s) idx (by omega)

/-- Right-cluster sign inequalities for `adjustStep1D` at steps `N / 2 ≤ s < N`. -/
theorem adjustStep1D_right_signs {N : ℕ} {A D : ℝ} (hN : 2 ≤ N) (hD : 0 ≤ D)
    {x : Fin N → ℝ} (hx : IsFeasibleP1 A D x) {s : ℕ} (hs_ge : N / 2 ≤ s) (hs_lt : s < N) :
    let idx : Fin N := ⟨adjustIndex1D N s, adjustIndex1D_lt hs_lt⟩
    adjustStep1D A D x s idx ≤ optimalAPV1D N A D idx ∧
      0 ≤ optimalAPV1D N A D idx + adjustStep1D A D x s idx -
        2 * leaveOneOutMean (adjustStep1D A D x s) idx := by
  intro idx; set y := adjustStep1D A D x s
  have hidx_ge : N / 2 ≤ (idx : ℕ) := by
    simp only [idx, adjustIndex1D_apply, not_lt.mpr hs_ge, ↓reduceIte]; omega
  have hv : optimalAPV1D N A D idx = A - (idx.rev : ℝ) * D := by
    rw [optimalAPV1D_of_ge A D hidx_ge,
      show N - 1 - (idx : ℕ) = (idx.rev : ℕ) by simp [Fin.val_rev]; omega]
  obtain ⟨h1, h2⟩ := feasible_left_sign_bounds hN hD
    (isFeasibleP1_reflect (isFeasibleP1_adjustStep1D hx s)) idx.rev (by simp [Fin.val_rev]; omega)
  rw [Fin.rev_rev] at h1 h2; rw [leaveOneOutMean_reflect hN A y idx] at h2
  rw [hv]; exact ⟨by linarith, by linarith⟩

/-- Monotonicity of empirical variance across the sequential adjustment iterates `adjustStep1D`. -/
theorem sampleVariance_adjustStep1D_mono {N : ℕ} {A D : ℝ} (hD : 0 ≤ D)
    {x : Fin N → ℝ} (hx : IsFeasibleP1 A D x) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    sampleVariance (adjustStep1D A D x k₁) ≤ sampleVariance (adjustStep1D A D x k₂) := by
  refine @monotone_nat_of_le_succ ℝ _ (fun s ↦ sampleVariance (adjustStep1D A D x s)) (fun s ↦ ?_)
    k₁ k₂ hk
  rcases lt_or_ge N 2 with hN_small | hN
  · interval_cases N
    · simp [sampleVariance_of_isEmpty]
    · have h0 (z : Fin 1 → ℝ) : sampleVariance z = 0 :=
        (sampleVariance_eq_zero_iff z).mpr fun i j ↦ congrArg z (Subsingleton.elim i j)
      rw [h0, h0]
  · by_cases hs : s < N
    · rw [adjustStep1D_succ_of_lt A D x hs]
      set idx : Fin N := ⟨adjustIndex1D N s, adjustIndex1D_lt hs⟩
      have hdiff := sampleVariance_update_sub hN (adjustStep1D A D x s) idx (optimalAPV1D N A D idx)
      have hpref : 0 ≤ ((N : ℝ) - 1) / (N : ℝ) ^ 2 :=
        div_nonneg (by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hN]) (by positivity)
      by_cases hs_half : s < N / 2
      · obtain ⟨h1, h2⟩ := adjustStep1D_left_signs hN hD hx hs_half
        have hnn := mul_nonneg hpref (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1) h2)
        rw [← mul_assoc] at hnn; linarith
      · obtain ⟨h1, h2⟩ := adjustStep1D_right_signs hN hD hx (Nat.le_of_not_lt hs_half) hs
        have hnn := mul_nonneg hpref (mul_nonneg (sub_nonneg.mpr h1) h2)
        rw [← mul_assoc] at hnn; linarith
    · rw [adjustStep1D_succ_of_ge A D x (not_lt.mp hs)]

/-- Global variance optimality: for `0 ≤ D`, `optimalAPV1D N A D` maximizes `sampleVariance` over
all feasible 1D antenna positioning vectors. -/
theorem sampleVariance_le_optimalAPV1D {N : ℕ} {A D : ℝ} (hD : 0 ≤ D)
    {x : Fin N → ℝ} (hx : IsFeasibleP1 A D x) :
    sampleVariance x ≤ sampleVariance (optimalAPV1D N A D) := by
  simpa [adjustStep1D_self_eq_optimalAPV1D] using
    sampleVariance_adjustStep1D_mono hD hx (Nat.zero_le N)

/-! ### Closed-Form Variance `optimalVar1D` and Minimum 1D CRB -/

private lemma sum_optimalAPV1D_comp {N : ℕ} (A D : ℝ) (g : ℝ → ℝ) :
    ∑ n : Fin N, g (optimalAPV1D N A D n) =
      (∑ i ∈ Finset.range (N / 2), g ((i : ℝ) * D)) +
        ∑ i ∈ Finset.range (N - N / 2), g (A - (i : ℝ) * D) := by
  let f (i : ℕ) : ℝ := g (if i < N / 2 then (i : ℝ) * D else A - ((N - 1 - i : ℕ) : ℝ) * D)
  rw [Finset.sum_congr rfl (fun n _ ↦ show g (optimalAPV1D N A D n) = f n by simp [f]),
    Fin.sum_univ_eq_sum_range f]
  conv_lhs => rw [show N = N / 2 + (N - N / 2) by omega]
  rw [Finset.sum_range_add]; congr 1
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [Finset.mem_range] at hi; simp [f, hi]
  · rw [← Finset.sum_range_reflect (fun k ↦ g (A - (k : ℝ) * D)) (N - N / 2)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simp [f, show ¬(N / 2 + i < N / 2) by omega,
      show N - 1 - (N / 2 + i) = (N - N / 2) - 1 - i by omega]

/-- Closed-form empirical variance of `optimalAPV1D N A D` for `1 ≤ N`. -/
theorem sampleVariance_optimalAPV1D_eq {N : ℕ} (hN : 1 ≤ N) (A D : ℝ) :
    sampleVariance (optimalAPV1D N A D) = optimalVar1D A N D := by
  have h1 : ∑ n : Fin N, optimalAPV1D N A D n =
      ((N / 2 : ℕ) : ℝ) * (((N / 2 : ℕ) : ℝ) - 1) / 2 * D + ((N - N / 2 : ℕ) : ℝ) * A -
        ((N - N / 2 : ℕ) : ℝ) * (((N - N / 2 : ℕ) : ℝ) - 1) / 2 * D := by
    rw [sum_optimalAPV1D_comp (N := N) A D (fun z ↦ z), ← Finset.sum_mul, sum_range_cast,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_mul, sum_range_cast]; ring
  have h2 : ∑ n : Fin N, (optimalAPV1D N A D n) ^ 2 =
      ((N / 2 : ℕ) : ℝ) * (((N / 2 : ℕ) : ℝ) - 1) * (2 * ((N / 2 : ℕ) : ℝ) - 1) / 6 * D ^ 2 +
        ((N - N / 2 : ℕ) : ℝ) * A ^ 2 -
        2 * A * D * (((N - N / 2 : ℕ) : ℝ) * (((N - N / 2 : ℕ) : ℝ) - 1) / 2) +
        ((N - N / 2 : ℕ) : ℝ) * (((N - N / 2 : ℕ) : ℝ) - 1) *
          (2 * ((N - N / 2 : ℕ) : ℝ) - 1) / 6 * D ^ 2 := by
    rw [sum_optimalAPV1D_comp (N := N) A D (fun z ↦ z ^ 2),
      Finset.sum_congr rfl (fun (i : ℕ) _ ↦ show ((i : ℝ) * D) ^ 2 = (i : ℝ) ^ 2 * D ^ 2 by ring),
      Finset.sum_congr rfl (fun (i : ℕ) _ ↦ show (A - (i : ℝ) * D) ^ 2 =
        A ^ 2 - 2 * A * D * (i : ℝ) + (i : ℝ) ^ 2 * D ^ 2 by ring),
      ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sum_range_cast,
      sum_range_cast_sq, sum_range_cast_sq]; ring
  rw [sampleVariance_eq_mean_sq_sub_sq, sampleMean_apply, Fintype.card_fin, h1, h2]
  rcases Nat.even_or_odd N with hEven | hOdd
  · rw [optimalVar1D_of_even A D hEven]; obtain ⟨m, hm⟩ := hEven
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    rw [show N / 2 = m by omega, show N - m = m by omega,
      show (N : ℝ) = 2 * (m : ℝ) by rw [hm]; push_cast; ring]; field_simp [hm0]; ring
  · rw [optimalVar1D_of_odd A D hOdd]; obtain ⟨m, hm⟩ := hOdd
    have h2m1 : (2 * (m : ℝ) + 1) ≠ 0 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
    rw [show N / 2 = m by omega, show N - m = m + 1 by omega,
      show (N : ℝ) = 2 * (m : ℝ) + 1 by rw [hm]; push_cast; ring]
    push_cast; field_simp [h2m1]; ring

/-- For `2 ≤ N` and `0 < A`, `optimalVar1D A N D` is strictly positive. -/
theorem optimalVar1D_pos {N : ℕ} {A : ℝ} (hN : 2 ≤ N) (hA : 0 < A) (D : ℝ) :
    0 < optimalVar1D A N D := by
  rw [← sampleVariance_optimalAPV1D_eq (by omega) A D, sampleVariance_pos_iff]
  refine ⟨⟨0, by omega⟩, ⟨N - 1, by omega⟩, ?_⟩
  rw [optimalAPV1D_of_lt A D (by simp; omega), optimalAPV1D_of_ge A D (by simp; omega)]
  simpa using hA.ne

/-- Closed-form minimum 1D Cramér–Rao bound attained by `optimalAPV1D N A D` for `1 ≤ N`. -/
theorem crb1D_optimalAPV1D_eq {N : ℕ} (hN : 1 ≤ N) (σ lam P : ℝ) (T : ℕ) (β : ℂ) (A D : ℝ) :
    crb1D σ lam P T β (optimalAPV1D N A D) = crbPrefactor σ lam P T N β / optimalVar1D A N D := by
  rw [crb1D_def, sampleVariance_optimalAPV1D_eq hN]

/-- Global 1D Cramér–Rao bound optimality of `optimalAPV1D N A D` over non-degenerate feasible
antenna positioning vectors. -/
theorem crb1D_optimalAPV1D_le {N : ℕ} {σ lam P : ℝ} {T : ℕ} {β : ℂ} {A D : ℝ}
    (hD : 0 ≤ D) {x : Fin N → ℝ} (hx : IsFeasibleP1 A D x) (hvar : 0 < sampleVariance x)
    (hc : 0 ≤ crbPrefactor σ lam P T N β) :
    crb1D σ lam P T β (optimalAPV1D N A D) ≤ crb1D σ lam P T β x := by
  rw [crb1D_def, crb1D_def]
  exact div_le_div_of_nonneg_left hc hvar (sampleVariance_le_optimalAPV1D hD hx)

/-! ### Asymptotic $\mathcal{O}(A^{-2})$ Scaling and Parameter Monotonicity -/

private lemma tendsto_quad_div_sq (a b c : ℝ) :
    Filter.Tendsto (fun A : ℝ ↦ (a * A ^ 2 + b * A + c) / A ^ 2) Filter.atTop (nhds a) := by
  have hinv1 : Filter.Tendsto (fun A : ℝ ↦ A⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have hinv2 : Filter.Tendsto (fun A : ℝ ↦ (A ^ 2)⁻¹) Filter.atTop (nhds 0) := by
    simpa [inv_pow] using hinv1.pow 2
  have hev : (fun A : ℝ ↦ (a * A ^ 2 + b * A + c) / A ^ 2) =ᶠ[Filter.atTop]
      fun A : ℝ ↦ a + b * A⁻¹ + c * (A ^ 2)⁻¹ := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with A hA; field_simp [hA.ne']
  exact Filter.Tendsto.congr' hev.symm
    (by simpa using ((tendsto_const_nhds.add (hinv1.const_mul b)).add (hinv2.const_mul c)))

/-- Exact quadratic large-aperture limit of `optimalVar1D A N D / A ^ 2` as `A → ∞`. -/
theorem tendsto_optimalVar1D_div_sq {N : ℕ} (D : ℝ) :
    Filter.Tendsto (fun A : ℝ ↦ optimalVar1D A N D / A ^ 2) Filter.atTop
      (nhds (if Even N then (1 / 4 : ℝ)
        else ((N : ℝ) - 1) * ((N : ℝ) + 1) / (4 * (N : ℝ) ^ 2))) := by
  rcases Nat.even_or_odd N with hEven | hOdd
  · simp only [hEven, ↓reduceIte, optimalVar1D_of_even _ D hEven]
    convert tendsto_quad_div_sq (1 / 4) (-(((N : ℝ) - 2) * D / 4))
      (((N : ℝ) - 2) * ((N : ℝ) - 1) * D ^ 2 / 12) using 2 with A; ring
  · simp only [Nat.not_even_iff_odd.mpr hOdd, ↓reduceIte, optimalVar1D_of_odd _ D hOdd]
    set k : ℝ := ((N : ℝ) - 1) * ((N : ℝ) + 1) / (12 * (N : ℝ) ^ 2)
    rw [show ((N : ℝ) - 1) * ((N : ℝ) + 1) / (4 * (N : ℝ) ^ 2) = 3 * k by dsimp [k]; ring]
    convert tendsto_quad_div_sq (3 * k) (-(3 * k * ((N : ℝ) - 2) * D))
      (k * ((N : ℝ) ^ 2 - 3 * (N : ℝ) + 3) * D ^ 2) using 2 with A; dsimp [k]; ring

/-- Exact large-aperture limit of `A ^ 2 * crb1D σ lam P T β (optimalAPV1D N A D)` as `A → ∞`. -/
theorem tendsto_sq_mul_crb1D_optimalAPV1D {N : ℕ} (hN : 2 ≤ N) (σ lam P : ℝ) (T : ℕ) (β : ℂ)
    (D : ℝ) :
    Filter.Tendsto (fun A : ℝ ↦ A ^ 2 * crb1D σ lam P T β (optimalAPV1D N A D)) Filter.atTop
      (nhds (if Even N then 4 * crbPrefactor σ lam P T N β
        else (4 * (N : ℝ) ^ 2 / (((N : ℝ) - 1) * ((N : ℝ) + 1))) *
          crbPrefactor σ lam P T N β)) := by
  set L : ℝ := if Even N then (1 / 4 : ℝ) else ((N : ℝ) - 1) * ((N : ℝ) + 1) / (4 * (N : ℝ) ^ 2)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL_ne : L ≠ 0 := by
    dsimp [L]; split_ifs
    · norm_num
    · exact ne_of_gt (div_pos (mul_pos (by linarith) (by linarith)) (by positivity))
  rw [show (if Even N then 4 * crbPrefactor σ lam P T N β
      else (4 * (N : ℝ) ^ 2 / (((N : ℝ) - 1) * ((N : ℝ) + 1))) * crbPrefactor σ lam P T N β) =
      crbPrefactor σ lam P T N β / L by
    dsimp [L]; split_ifs; · ring
    · field_simp [show (N : ℝ) ≠ 0 by linarith, show (N : ℝ) - 1 ≠ 0 by linarith,
        show (N : ℝ) + 1 ≠ 0 by linarith]]
  have hev : (fun A : ℝ ↦ A ^ 2 * crb1D σ lam P T β (optimalAPV1D N A D)) =ᶠ[Filter.atTop]
      fun A : ℝ ↦ crbPrefactor σ lam P T N β / (optimalVar1D A N D / A ^ 2) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with A hA
    rw [crb1D_optimalAPV1D_eq (by omega)]; field_simp [hA.ne']
  exact Filter.Tendsto.congr' hev.symm
    (tendsto_const_nhds.div (tendsto_optimalVar1D_div_sq D) hL_ne)

/-- Asymptotic $\mathcal{O}(A^{-2})$ decay of the minimum 1D Cramér–Rao bound as `A → ∞`. -/
theorem isBigO_crb1D_optimalAPV1D_zpow_neg_two {N : ℕ} (hN : 2 ≤ N) (σ lam P : ℝ) (T : ℕ)
    (β : ℂ) (D : ℝ) :
    Asymptotics.IsBigO Filter.atTop (fun A : ℝ ↦ crb1D σ lam P T β (optimalAPV1D N A D))
      (fun A : ℝ ↦ A ^ (-2 : ℤ)) := by
  have htend := tendsto_sq_mul_crb1D_optimalAPV1D hN σ lam P T β D
  set M := if Even N then 4 * crbPrefactor σ lam P T N β
    else (4 * (N : ℝ) ^ 2 / (((N : ℝ) - 1) * ((N : ℝ) + 1))) * crbPrefactor σ lam P T N β
  rw [Asymptotics.isBigO_iff]; refine ⟨|M| + 1, ?_⟩
  filter_upwards [htend (Ioo_mem_nhds (show M - 1 < M by linarith) (show M < M + 1 by linarith)),
    Filter.eventually_gt_atTop (0 : ℝ)] with A hA hA_pos
  have hA2_pos : 0 < A ^ 2 := sq_pos_of_pos hA_pos
  have hbdd : |A ^ 2 * crb1D σ lam P T β (optimalAPV1D N A D)| ≤ |M| + 1 :=
    abs_le.mpr ⟨by linarith [neg_abs_le M, hA.1], by linarith [le_abs_self M, hA.2]⟩
  rw [abs_mul, abs_of_pos hA2_pos] at hbdd
  rw [show A ^ (-2 : ℤ) = (A ^ 2)⁻¹ by simp [zpow_neg], Real.norm_eq_abs, Real.norm_eq_abs,
    abs_inv, abs_of_pos hA2_pos]
  exact (le_mul_inv_iff₀' hA2_pos).mpr hbdd

/-- Strict monotonicity of `optimalVar1D A N D` in `A` on `(N - 1) D ≤ A` for `2 ≤ N, 0 ≤ D`. -/
theorem optimalVar1D_strictMono_A {N : ℕ} {D A₁ A₂ : ℝ} (hN : 2 ≤ N) (hD : 0 ≤ D)
    (hA₁ : ((N - 1 : ℕ) : ℝ) * D ≤ A₁) (hA : A₁ < A₂) :
    optimalVar1D A₁ N D < optimalVar1D A₂ N D := by
  rw [show ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 by
    rw [Nat.cast_sub (show 1 ≤ N by omega)]; push_cast; rfl] at hA₁
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsum_pos : 0 < A₂ + A₁ - ((N : ℝ) - 2) * D := by nlinarith
  have hdA : 0 < A₂ - A₁ := sub_pos.mpr hA
  rcases Nat.even_or_odd N with hEven | hOdd
  · rw [optimalVar1D_of_even A₁ D hEven, optimalVar1D_of_even A₂ D hEven]
    nlinarith [mul_pos hdA hsum_pos]
  · have hdiff : optimalVar1D A₂ N D - optimalVar1D A₁ N D =
        (((N : ℝ) - 1) * ((N : ℝ) + 1) / (4 * (N : ℝ) ^ 2)) *
          (A₂ - A₁) * (A₂ + A₁ - ((N : ℝ) - 2) * D) := by
      rw [optimalVar1D_of_odd A₁ D hOdd, optimalVar1D_of_odd A₂ D hOdd]; ring
    have hpref : 0 < ((N : ℝ) - 1) * ((N : ℝ) + 1) / (4 * (N : ℝ) ^ 2) :=
      div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    linarith [mul_pos (mul_pos hpref hdA) hsum_pos]

/-- Strict decrease of the minimum 1D CRB with respect to `A` on the feasible domain. -/
theorem crb1D_optimalAPV1D_strictAnti_A {N : ℕ} {σ lam P : ℝ} {T : ℕ} {β : ℂ} {D A₁ A₂ : ℝ}
    (hN : 2 ≤ N) (hD : 0 ≤ D) (hA₁_pos : 0 < A₁) (hA₁ : ((N - 1 : ℕ) : ℝ) * D ≤ A₁)
    (hA : A₁ < A₂) (hc : 0 < crbPrefactor σ lam P T N β) :
    crb1D σ lam P T β (optimalAPV1D N A₂ D) < crb1D σ lam P T β (optimalAPV1D N A₁ D) := by
  rw [crb1D_optimalAPV1D_eq (by omega), crb1D_optimalAPV1D_eq (by omega)]
  exact div_lt_div_of_pos_left hc (optimalVar1D_pos hN hA₁_pos D)
    (optimalVar1D_strictMono_A hN hD hA₁ hA)

/-- Strict antitonicity of `optimalVar1D A N D` in `D` when `3 ≤ N` and `0 ≤ D₁ < D₂`. -/
theorem optimalVar1D_strictAnti_D {N : ℕ} {A D₁ D₂ : ℝ} (hN : 3 ≤ N) (hD₁ : 0 ≤ D₁)
    (hD : D₁ < D₂) (hA : ((N - 1 : ℕ) : ℝ) * D₂ ≤ A) :
    optimalVar1D A N D₂ < optimalVar1D A N D₁ := by
  rw [show ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 by
    rw [Nat.cast_sub (show 1 ≤ N by omega)]; push_cast; rfl] at hA
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hdD : 0 < D₂ - D₁ := sub_pos.mpr hD
  rcases Nat.even_or_odd N with hEven | hOdd
  · rw [optimalVar1D_of_even A D₁ hEven, optimalVar1D_of_even A D₂ hEven]
    nlinarith [mul_pos (mul_pos (show 0 < (N : ℝ) - 2 by linarith) hdD)
      (show 0 < 3 * A - ((N : ℝ) - 1) * (D₁ + D₂) by nlinarith)]
  · have hdiff : optimalVar1D A N D₁ - optimalVar1D A N D₂ =
        (((N : ℝ) - 1) * ((N : ℝ) + 1) / (12 * (N : ℝ) ^ 2)) * (D₂ - D₁) *
          (3 * ((N : ℝ) - 2) * A - ((N : ℝ) ^ 2 - 3 * (N : ℝ) + 3) * (D₁ + D₂)) := by
      rw [optimalVar1D_of_odd A D₁ hOdd, optimalVar1D_of_odd A D₂ hOdd]; ring
    have hpref : 0 < ((N : ℝ) - 1) * ((N : ℝ) + 1) / (12 * (N : ℝ) ^ 2) :=
      div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    have hfac : 0 < 3 * ((N : ℝ) - 2) * A - ((N : ℝ) ^ 2 - 3 * (N : ℝ) + 3) * (D₁ + D₂) := by
      nlinarith [mul_nonneg (show 0 ≤ (N : ℝ) * ((N : ℝ) - 3) by nlinarith)
        (show 0 ≤ D₂ by linarith), mul_le_mul_of_nonneg_left hA (show 0 ≤ 3 * ((N : ℝ) - 2) by
          linarith), show 0 < (N : ℝ) ^ 2 - 3 * (N : ℝ) + 3 by nlinarith]
    linarith [mul_pos (mul_pos hpref hdD) hfac]

/-- Antitonicity of `optimalVar1D A N D` in `D` on `0 ≤ D₁ ≤ D₂` with `(N - 1) D₂ ≤ A`, `2 ≤ N`. -/
theorem optimalVar1D_anti_D {N : ℕ} {A D₁ D₂ : ℝ} (hN : 2 ≤ N) (hD₁ : 0 ≤ D₁)
    (hD : D₁ ≤ D₂) (hA : ((N - 1 : ℕ) : ℝ) * D₂ ≤ A) :
    optimalVar1D A N D₂ ≤ optimalVar1D A N D₁ := by
  rcases eq_or_lt_of_le hD with rfl | hlt; · exact le_rfl
  rcases eq_or_lt_of_le hN with rfl | hN3
  · rw [optimalVar1D_of_even A D₂ (by decide), optimalVar1D_of_even A D₁ (by decide)]; norm_num
  · exact le_of_lt (optimalVar1D_strictAnti_D hN3 hD₁ hlt hA)

/-- Nondecrease of the minimum 1D CRB with respect to `D` on `0 ≤ D₁ ≤ D₂`. -/
theorem crb1D_optimalAPV1D_mono_D {N : ℕ} {σ lam P : ℝ} {T : ℕ} {β : ℂ} {A D₁ D₂ : ℝ}
    (hN : 2 ≤ N) (hD₁ : 0 ≤ D₁) (hD : D₁ ≤ D₂) (hA_pos : 0 < A)
    (hA : ((N - 1 : ℕ) : ℝ) * D₂ ≤ A) (hc : 0 ≤ crbPrefactor σ lam P T N β) :
    crb1D σ lam P T β (optimalAPV1D N A D₁) ≤ crb1D σ lam P T β (optimalAPV1D N A D₂) := by
  rw [crb1D_optimalAPV1D_eq (by omega), crb1D_optimalAPV1D_eq (by omega)]
  exact div_le_div_of_nonneg_left hc (optimalVar1D_pos hN hA_pos D₂)
    (optimalVar1D_anti_D hN hD₁ hD hA)

/-! ### Dependence on Antenna Count $N$: Counterexample and Total-Deviation Repair -/

/-- Counterexample to monotonicity of `optimalVar1D A N D` in `N` on `2 ≤ N ≤ A / D + 1`: at
`A = 10, D = 1`, both `N = 3` (`182 / 9`) and `N = 4` (`41 / 2`) lie strictly below `N = 2`
(`25`). -/
theorem optimalVar1D_not_mono_N_counterexample :
    IsFeasibleP1 10 1 (optimalAPV1D 2 10 1) ∧ IsFeasibleP1 10 1 (optimalAPV1D 3 10 1) ∧
      IsFeasibleP1 10 1 (optimalAPV1D 4 10 1) ∧ optimalVar1D 10 2 1 = 25 ∧
      optimalVar1D 10 3 1 = 182 / 9 ∧ optimalVar1D 10 4 1 = 41 / 2 ∧
      optimalVar1D 10 3 1 < optimalVar1D 10 2 1 ∧ optimalVar1D 10 4 1 < optimalVar1D 10 2 1 := by
  have hv2 : optimalVar1D 10 2 1 = 25 := by rw [optimalVar1D_of_even 10 1 (by decide)]; norm_num
  have hv3 : optimalVar1D 10 3 1 = 182 / 9 := by rw [optimalVar1D_of_odd 10 1 (by decide)]; norm_num
  have hv4 : optimalVar1D 10 4 1 = 41 / 2 := by rw [optimalVar1D_of_even 10 1 (by decide)]; norm_num
  refine ⟨isFeasibleP1_optimalAPV1D (by norm_num), isFeasibleP1_optimalAPV1D (by norm_num),
    isFeasibleP1_optimalAPV1D (by norm_num), hv2, hv3, hv4, ?_, ?_⟩ <;> linarith

/-- General even-antenna decrease of per-antenna optimal variance for `1 ≤ k`, `0 < D`, and
`(2k + 1) D ≤ A`. -/
theorem optimalVar1D_even_succ_lt {k : ℕ} {A D : ℝ} (hk : 1 ≤ k) (hD : 0 < D)
    (hA : ((2 * k + 1 : ℕ) : ℝ) * D ≤ A) :
    optimalVar1D A (2 * k + 2) D < optimalVar1D A (2 * k) D := by
  rw [optimalVar1D_of_even A D ⟨k + 1, by ring⟩, optimalVar1D_of_even A D ⟨k, by ring⟩]
  push_cast at hA ⊢; have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith [mul_pos hD (show 0 < 3 * A - (4 * (k : ℝ) - 1) * D by nlinarith)]

/-- Exact increment of total squared deviation `N * optimalVar1D A N D` from `2k` to `2k + 1`. -/
theorem mul_optimalVar1D_odd_sub_even (k : ℕ) (A D : ℝ) :
    ((2 * k + 1 : ℕ) : ℝ) * optimalVar1D A (2 * k + 1) D -
      ((2 * k : ℕ) : ℝ) * optimalVar1D A (2 * k) D =
      (k : ℝ) * (A - 2 * (k : ℝ) * D) ^ 2 / (2 * (2 * (k : ℝ) + 1)) := by
  rw [optimalVar1D_of_odd A D ⟨k, rfl⟩, optimalVar1D_of_even A D ⟨k, by ring⟩]; push_cast
  field_simp [show (2 * (k : ℝ) + 1) ≠ 0 by linarith [Nat.cast_nonneg (α := ℝ) k]]; ring

/-- Exact increment of total squared deviation `N * optimalVar1D A N D` in even step `2k + 2`. -/
theorem mul_optimalVar1D_even_sub_odd (k : ℕ) (A D : ℝ) :
    ((2 * k + 2 : ℕ) : ℝ) * optimalVar1D A (2 * k + 2) D -
      ((2 * k + 1 : ℕ) : ℝ) * optimalVar1D A (2 * k + 1) D =
      ((k : ℝ) + 1) * (A - 2 * (k : ℝ) * D) ^ 2 / (2 * (2 * (k : ℝ) + 1)) := by
  rw [optimalVar1D_of_even A D ⟨k + 1, by ring⟩, optimalVar1D_of_odd A D ⟨k, rfl⟩]; push_cast
  field_simp [show (2 * (k : ℝ) + 1) ≠ 0 by linarith [Nat.cast_nonneg (α := ℝ) k]]; ring

/-- Repaired monotonicity in `N`: `N * optimalVar1D A N D` is nondecreasing for all `N : ℕ`. -/
theorem mul_optimalVar1D_mono_N (N : ℕ) (A D : ℝ) :
    (N : ℝ) * optimalVar1D A N D ≤ ((N + 1 : ℕ) : ℝ) * optimalVar1D A (N + 1) D := by
  rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk; rw [show k + k = 2 * k by ring]
    linarith [mul_optimalVar1D_odd_sub_even k A D,
      show 0 ≤ (k : ℝ) * (A - 2 * (k : ℝ) * D) ^ 2 / (2 * (2 * (k : ℝ) + 1)) by positivity]
  · subst hk; linarith [mul_optimalVar1D_even_sub_odd k A D,
      show 0 ≤ ((k : ℝ) + 1) * (A - 2 * (k : ℝ) * D) ^ 2 / (2 * (2 * (k : ℝ) + 1)) by positivity]

/-- Monotonic nonincrease of the minimum 1D CRB with respect to `N` for `2 ≤ N, 0 < A, 0 ≤ P`. -/
theorem crb1D_optimalAPV1D_anti_N {N : ℕ} {σ lam P : ℝ} {T : ℕ} {β : ℂ} {A D : ℝ}
    (hN : 2 ≤ N) (hA : 0 < A) (hP : 0 ≤ P) :
    crb1D σ lam P T β (optimalAPV1D (N + 1) A D) ≤ crb1D σ lam P T β (optimalAPV1D N A D) := by
  rw [crb1D_optimalAPV1D_eq (by omega), crb1D_optimalAPV1D_eq (by omega), crbPrefactor_def,
    crbPrefactor_def]
  set c : ℝ := σ ^ 2 * lam ^ 2 / (8 * Real.pi ^ 2 * (T : ℝ) * P * ‖β‖ ^ 2)
  have hrew (M : ℕ) : σ ^ 2 * lam ^ 2 / (8 * Real.pi ^ 2 * (T : ℝ) * P * (M : ℝ) * ‖β‖ ^ 2) /
      optimalVar1D A M D = c / ((M : ℝ) * optimalVar1D A M D) := by dsimp [c]; ring
  rw [hrew (N + 1), hrew N]
  exact div_le_div_of_nonneg_left (by dsimp [c]; positivity)
    (mul_pos (Nat.cast_pos.mpr (by omega)) (optimalVar1D_pos hN hA D))
    (mul_optimalVar1D_mono_N N A D)

/-! ### Uniform Linear Array Benchmarks (ULAH and ULAF) -/

private lemma sampleVariance_mul_index {N : ℕ} (hN : 1 ≤ N) (d : ℝ) :
    sampleVariance (fun n : Fin N ↦ (n : ℝ) * d) = (((N : ℝ) ^ 2 - 1) / 12) * d ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [sampleVariance_eq_mean_sq_sub_sq, sampleMean_apply, Fintype.card_fin]
  have hsum1 : ∑ n : Fin N, (n : ℝ) * d = ((N : ℝ) * ((N : ℝ) - 1) / 2) * d := by
    rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (j : ℝ)), sum_range_cast]
  have hsum2 : ∑ n : Fin N, ((n : ℝ) * d) ^ 2 =
      ((N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6) * d ^ 2 := by
    rw [Finset.sum_congr rfl (fun (n : Fin N) _ ↦ show ((n : ℝ) * d) ^ 2 = (n : ℝ) ^ 2 * d ^ 2 by
        ring),
      ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (j : ℝ) ^ 2), sum_range_cast_sq]
  rw [hsum1, hsum2]; field_simp [hN0]; ring

/-- Closed-form empirical variance of `ulahAPV N lam` for `1 ≤ N`. -/
theorem sampleVariance_ulahAPV {N : ℕ} (hN : 1 ≤ N) (lam : ℝ) :
    sampleVariance (ulahAPV N lam) = (((N : ℝ) ^ 2 - 1) / 12) * (lam / 2) ^ 2 := by
  rw [ulahAPV_def]; exact sampleVariance_mul_index hN (lam / 2)

/-- Closed-form empirical variance of `ulafAPV N A` for `2 ≤ N`. -/
theorem sampleVariance_ulafAPV {N : ℕ} (hN : 2 ≤ N) (A : ℝ) :
    sampleVariance (ulafAPV N A) = (((N : ℝ) + 1) / (12 * ((N : ℝ) - 1))) * A ^ 2 := by
  rw [ulafAPV_def, sampleVariance_mul_index (by omega) (A / ((N : ℝ) - 1))]
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hN]
  field_simp [hN1]; ring

/-- Benchmark ratio for `N = 16, A = 10 * lam, D = lam / 2`: `optimalAPV1D` achieves `17 / 38` of
the `ulahAPV` CRB (`21 / 38 ≈ 55.3%` reduction). -/
theorem crb1D_optimalAPV1D_eq_ulahAPV_benchmark {σ lam P : ℝ} {T : ℕ} {β : ℂ} (hlam : lam ≠ 0) :
    crb1D σ lam P T β (optimalAPV1D 16 (10 * lam) (lam / 2)) =
      (17 / 38 : ℝ) * crb1D σ lam P T β (ulahAPV 16 lam) := by
  rw [crb1D_optimalAPV1D_eq (by decide), crb1D_def, sampleVariance_ulahAPV (by decide),
    optimalVar1D_of_even (10 * lam) (lam / 2) (by decide)]
  push_cast; field_simp [hlam]; ring

/-- Benchmark comparison for `N = 16, A = 10 * lam, D = lam / 2`: `optimalAPV1D` achieves a
strictly smaller CRB than `ulafAPV`. -/
theorem crb1D_optimalAPV1D_lt_ulafAPV_benchmark {σ lam P : ℝ} {T : ℕ} {β : ℂ}
    (hσ : 0 < σ) (hlam : 0 < lam) (hT : 0 < T) (hP : 0 < P) (hβ : β ≠ 0) :
    crb1D σ lam P T β (optimalAPV1D 16 (10 * lam) (lam / 2)) <
      crb1D σ lam P T β (ulafAPV 16 (10 * lam)) := by
  have hc : 0 < crbPrefactor σ lam P T 16 β := crbPrefactor_pos hσ hlam hT hP (by decide) hβ
  rw [crb1D_optimalAPV1D_eq (by decide), crb1D_def, sampleVariance_ulafAPV (by decide),
    optimalVar1D_of_even (10 * lam) (lam / 2) (by decide)]; push_cast
  have hvar_ulaf : 0 < ((16 : ℝ) + 1) / (12 * ((16 : ℝ) - 1)) * (10 * lam) ^ 2 := by positivity
  exact div_lt_div_of_pos_left hc hvar_ulaf (by nlinarith [sq_pos_of_pos hlam])

/-- Grating-lobe ambiguity of the 16-antenna ULAF configuration on `A = 10 * lam`: shifting `u` by
`-3 / 2` (in particular `u = 0.71` to `-0.79`) yields unit steering-vector correlation. -/
theorem steeringCorr1D_ulafAPV_ambiguity {lam : ℝ} (hlam : lam ≠ 0) (u : ℝ) :
    steeringCorr1D lam (ulafAPV 16 (10 * lam)) u (u - 3 / 2) = 1 ∧
      steeringCorr1D lam (ulafAPV 16 (10 * lam)) (71 / 100) (-79 / 100) = 1 := by
  have hmain (w : ℝ) : steeringCorr1D lam (ulafAPV 16 (10 * lam)) w (w - 3 / 2) = 1 := by
    rw [steeringCorr1D_def]
    have hterm (n : Fin 16) : star (steeringVec1D lam (ulafAPV 16 (10 * lam)) w n) *
        steeringVec1D lam (ulafAPV 16 (10 * lam)) (w - 3 / 2) n = 1 := by
      rw [star_steeringVec1D_mul_steeringVec1D, ulafAPV_apply]
      have hphase : 2 * Real.pi / lam * ((n : ℝ) * (10 * lam / ((16 : ℕ) - 1))) *
          (w - 3 / 2 - w) = ((-n.val : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [hlam]; ring
      rw [hphase, show Complex.I * ↑(((-n.val : ℤ) : ℝ) * (2 * Real.pi)) =
          ((-n.val : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-n.val : ℤ)
    simp_rw [hterm]; norm_num
  exact ⟨hmain u, by rw [show (-79 / 100 : ℝ) = 71 / 100 - 3 / 2 by norm_num]; exact hmain _⟩

end Papers.arxiv_2405_01215
