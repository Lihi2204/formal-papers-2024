module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Abernethy, Robert E. Schapire, Umar
   Syed, "Lexicographic Optimization: Algorithms and Stability", arXiv:2405.01387,
   https://arxiv.org/abs/2405.01387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01387.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence Rates and Lower Bounds for Exponential Loss Minimization

Formalization of Section 5.1 and Section 5.2 (and Appendix A.1–A.3) of Abernethy, Schapire, and
Syed, *Lexicographic Optimization: Algorithms and Stability* (`arXiv:2405.01387`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations and source correspondence

Corresponds to `paper.tex` (`arXiv:2405.01387`):
- `thm:helper` (L522, L1313–1349): `sortedCoord_sub_log_le_of_mem_lexPrefixConstraintSet`,
  `sortedCoord_le_sup_helper`.
- `thm:main` (L507, L529–550): `lexDistort_tendsto_zero_of_isLexStable`.
- `thm:upper` (L589–607): `lexDistort_singleton_zero_le`, `lexDistort_singleton_one_le`,
  `lexDistort_pair_zero_one_le`, and `exists_thm_upper_literal_counterexample` (counterexample at
  `n = 2`, `c = 1`, `γ = 0`, `X = {(0, 0), (-1/2, 10)}` to the literal RHS evaluated at `k = 2`).
- `thm:sharp_lower` (L556, L1352–1386): `twoSegment_sharp_lower_bound`.
- `thm:linesegmentlowerbound` (L612, L1388–1473): `lineSegment_slow_rate_lower_bound`.
-/

public section

namespace Papers.arxiv_2405_01387

section HelperLemma

private lemma card_filter_le_eq {n : ℕ} (k : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ ¬ (i.val < k.val)).card = n - k.val := by
  have heq : (Finset.univ.filter fun i : Fin n ↦ ¬ (i.val < k.val)) = Finset.Ici k := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici, Fin.le_def]
    exact not_lt
  rw [heq, Fin.card_Ici]

/-- Pointwise form of Lemma `thm:helper`: for any `(c, γ)`-near minimizer `x` of `expLoss c` on a
set `X` with `c > 0`, `0 ≤ γ < 1`, and any `z ∈ lexPrefixConstraintSet X k.val x`,
`sortedCoord z k - (1 / c) * Real.log (((n - k.val : ℕ) : ℝ) / (1 - γ)) ≤ sortedCoord x k`. -/
theorem sortedCoord_sub_log_le_of_mem_lexPrefixConstraintSet {n : ℕ} {X : Set (Fin n → ℝ)}
    {c γ : ℝ} (hc : 0 < c) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {x : Fin n → ℝ} (hx : IsNearExpLossMin X c γ x) (k : Fin n)
    {z : Fin n → ℝ} (hz : z ∈ Multiobjective.lexPrefixConstraintSet X k.val x) :
    Multiobjective.sortedCoord z k -
        (1 / c) * Real.log (((n - k.val : ℕ) : ℝ) / (1 - γ)) ≤
      Multiobjective.sortedCoord x k := by
  have hz_mem := Multiobjective.mem_lexPrefixConstraintSet_iff.mp hz
  have hle_loss := hx.le_add hz_mem.1
  rw [expLoss_eq_sum_sortedCoord, expLoss_eq_sum_sortedCoord] at hle_loss
  let S₁ := Finset.univ.filter fun i : Fin n ↦ i.val < k.val
  let S₂ := Finset.univ.filter fun i : Fin n ↦ ¬ (i.val < k.val)
  have hsplit : ∀ f : Fin n → ℝ, ∑ i : Fin n, f i = (∑ i ∈ S₁, f i) + ∑ i ∈ S₂, f i :=
    fun f ↦ (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < k.val) f
      ).symm
  have hS₁_le :
      ∑ i ∈ S₁, Real.exp (-c * Multiobjective.sortedCoord z i) ≤
        ∑ i ∈ S₁, Real.exp (-c * Multiobjective.sortedCoord x i) := by
    refine Finset.sum_le_sum fun i hi ↦ Real.exp_le_exp.mpr ?_
    have hsi := hz_mem.2 i (Finset.mem_filter.mp hi).2; nlinarith
  set sx := Multiobjective.sortedCoord x k
  set sz := Multiobjective.sortedCoord z k
  have hS₂_x : Real.exp (-c * sx) ≤ ∑ i ∈ S₂, Real.exp (-c * Multiobjective.sortedCoord x i) :=
    Finset.single_le_sum (f := fun i ↦ Real.exp (-c * Multiobjective.sortedCoord x i))
      (fun _ _ ↦ (Real.exp_pos _).le) (by simp [S₂])
  set M : ℝ := ((n - k.val : ℕ) : ℝ)
  have hS₂_z : ∑ i ∈ S₂, Real.exp (-c * Multiobjective.sortedCoord z i) ≤
      M * Real.exp (-c * sz) := calc
    _ ≤ ∑ _i ∈ S₂, Real.exp (-c * sz) := Finset.sum_le_sum fun i hi ↦ Real.exp_le_exp.mpr (by
      have hsz := Multiobjective.monotone_sortedCoord z
        (Fin.le_def.mpr (not_lt.mp (Finset.mem_filter.mp hi).2))
      nlinarith)
    _ = M * Real.exp (-c * sz) := by rw [Finset.sum_const, nsmul_eq_mul, card_filter_le_eq k]
  have hnorm_exp : γ * expNegSetLInfNorm c X ≤ γ * Real.exp (-c * sx) :=
    mul_le_mul_of_nonneg_left (expNegSetLInfNorm_le_exp_neg_mul_sortedCoord hc.le hx.mem k) hγ0
  rw [hsplit (fun i ↦ Real.exp (-c * Multiobjective.sortedCoord x i)),
    hsplit (fun i ↦ Real.exp (-c * Multiobjective.sortedCoord z i))] at hle_loss
  have hcomb : (1 - γ) * Real.exp (-c * sx) ≤ M * Real.exp (-c * sz) := by linarith
  have hM_pos : 0 < M := Nat.cast_pos.mpr (Nat.sub_pos_of_lt k.isLt)
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hcancel : 1 - γ ≤ M * Real.exp (c * (sx - sz)) := by
    refine le_of_mul_le_mul_right ?_ (Real.exp_pos (-c * sx))
    have hexp_mul : Real.exp (-c * sx) * Real.exp (c * (sx - sz)) = Real.exp (-c * sz) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hexp_mul] at hcomb
    linarith [show M * Real.exp (c * (sx - sz)) * Real.exp (-c * sx) =
      M * (Real.exp (-c * sx) * Real.exp (c * (sx - sz))) by ring]
  have hdiv : (1 - γ) / M ≤ Real.exp (c * (sx - sz)) := (div_le_iff₀ hM_pos).mpr (by linarith)
  have hlog : -Real.log (M / (1 - γ)) ≤ c * (sx - sz) := by
    rw [← Real.log_inv, inv_div, ← Real.log_exp (c * (sx - sz))]
    exact Real.log_le_log (div_pos h1γ_pos hM_pos) hdiv
  have hdiv_c : -(1 / c) * Real.log (M / (1 - γ)) ≤ sx - sz := by
    rw [show -(1 / c) * Real.log (M / (1 - γ)) = (-Real.log (M / (1 - γ))) / c by ring]
    exact (div_le_iff₀ hc).mpr (by linarith)
  linarith

/-- Supremum form of Lemma `thm:helper`: for any `(c, γ)`-near minimizer `x` on a set
`X` with `c > 0` and `0 ≤ γ < 1`, `sSup (sortedCoord · k '' lexPrefixConstraintSet X k.val x) -
(1 / c) * log (((n - k.val : ℕ) : ℝ) / (1 - γ)) ≤ sortedCoord x k`. -/
theorem sortedCoord_le_sup_helper {n : ℕ} {X : Set (Fin n → ℝ)}
    {c γ : ℝ} (hc : 0 < c) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {x : Fin n → ℝ} (hx : IsNearExpLossMin X c γ x) (k : Fin n) :
    sSup ((fun z ↦ Multiobjective.sortedCoord z k) ''
        Multiobjective.lexPrefixConstraintSet X k.val x) -
        (1 / c) * Real.log (((n - k.val : ℕ) : ℝ) / (1 - γ)) ≤
      Multiobjective.sortedCoord x k := by
  have hne : ((fun z ↦ Multiobjective.sortedCoord z k) ''
      Multiobjective.lexPrefixConstraintSet X k.val x).Nonempty :=
    ⟨Multiobjective.sortedCoord x k,
      ⟨x, Multiobjective.mem_lexPrefixConstraintSet_iff.mpr ⟨hx.mem, fun _ _ ↦ le_rfl⟩, rfl⟩⟩
  have hsup : sSup ((fun z ↦ Multiobjective.sortedCoord z k) ''
      Multiobjective.lexPrefixConstraintSet X k.val x) ≤
      Multiobjective.sortedCoord x k +
        (1 / c) * Real.log (((n - k.val : ℕ) : ℝ) / (1 - γ)) := by
    refine csSup_le hne ?_
    rintro _ ⟨z, hz, rfl⟩
    linarith [sortedCoord_sub_log_le_of_mem_lexPrefixConstraintSet hc hγ0 hγ1 hx k hz]
  linarith

end HelperLemma

section AsymptoticConvergence

/-- Theorem `thm:main`: if `X` is lexicographically stable and `γ ∈ [0, 1)`, then
every family of `(c, γ)`-near minimizers `xFun c` of `expLoss c` on `X` converges in
lexicographic distortion to every `xStar ∈ lexmaxSet X` as `c → ∞`. -/
theorem lexDistort_tendsto_zero_of_isLexStable {n : ℕ} {X : Set (Fin n → ℝ)}
    (hstable : Multiobjective.IsLexStable X)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ Multiobjective.lexmaxSet X) {xFun : ℝ → Fin n → ℝ}
    (hxFun : ∀ c : ℝ, 0 < c → IsNearExpLossMin X c γ (xFun c)) :
    Filter.Tendsto (fun c ↦ Multiobjective.lexDistort Set.univ xStar (xFun c))
      Filter.atTop (nhds 0) := by
  by_cases hn : n = 0
  · subst hn
    have hzero : ∀ c : ℝ, Multiobjective.lexDistort Set.univ xStar (xFun c) = 0 := fun c ↦
      Multiobjective.lexDistort_eq_zero_iff.mpr fun k _ ↦ k.elim0
    simp only [hzero]; exact tendsto_const_nhds
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
    let M : ℝ := Real.log (((n + 1 : ℕ) : ℝ) / (1 - γ))
    have hM_arg_gt : 1 < ((n + 1 : ℕ) : ℝ) / (1 - γ) := by
      rw [one_lt_div h1γ_pos]
      have h2le : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hn_pos
      linarith
    have hM_pos : 0 < M := Real.log_pos hM_arg_gt
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨ε, hε_pos, hε⟩ := (Multiobjective.isLexStable_iff X).mp hstable δ hδ
    refine ⟨M / ε, fun c hcC ↦ ?_⟩
    have hc_pos : 0 < c := lt_of_lt_of_le (div_pos hM_pos hε_pos) hcC
    have hMeps : (1 / c) * M ≤ ε := by
      have hmul : M ≤ c * ε := (div_le_iff₀ hε_pos).mp hcC
      rw [one_div, inv_mul_eq_div]; exact (div_le_iff₀ hc_pos).mpr (by linarith)
    have hx_iter : xFun c ∈ Multiobjective.iterativeLexMaxSet X ε := by
      rw [Multiobjective.mem_iterativeLexMaxSet_iff_forall_le (hxFun c hc_pos).mem]
      intro k z hz
      have hpt := sortedCoord_sub_log_le_of_mem_lexPrefixConstraintSet hc_pos hγ0 hγ1
        (hxFun c hc_pos) k hz
      have hnum_pos : 0 < ((n - k.val : ℕ) : ℝ) / (1 - γ) :=
        div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt k.isLt)) h1γ_pos
      have hnum_le : ((n - k.val : ℕ) : ℝ) / (1 - γ) ≤ ((n + 1 : ℕ) : ℝ) / (1 - γ) :=
        div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.le_trans (Nat.sub_le n k.val) (Nat.le_succ n)) h1γ_pos.le
      have hlog_le : Real.log (((n - k.val : ℕ) : ℝ) / (1 - γ)) ≤ M :=
        Real.log_le_log hnum_pos hnum_le
      have hbound : (1 / c) * Real.log (((n - k.val : ℕ) : ℝ) / (1 - γ)) ≤ ε :=
        le_trans (mul_le_mul_of_nonneg_left hlog_le (by positivity)) hMeps
      linarith
    have hdist_lt := hε (xFun c) hx_iter xStar hxStar
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Multiobjective.lexDistort_nonneg Set.univ xStar _)]
    exact hdist_lt

end AsymptoticConvergence

section UpperRateBounds

private lemma inv_mul_log_div_nonneg {c m γ : ℝ} (hc : 0 < c) (hm : 1 ≤ m)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : 0 ≤ (1 / c) * Real.log (m / (1 - γ)) :=
  mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div (sub_pos.mpr hγ1)).mpr (by linarith)))

private lemma sortedCoord_zero_le_of_lexSortedLe {n : ℕ} (hn : 1 ≤ n) {x y : Fin n → ℝ}
    (hle : Multiobjective.lexSortedLe x y) :
    Multiobjective.sortedCoord x ⟨0, hn⟩ ≤ Multiobjective.sortedCoord y ⟨0, hn⟩ := by
  rw [Multiobjective.lexSortedLe_iff_forall_eq_or_exists_lt] at hle
  rcases hle with heq | ⟨j, hpre, hjlt⟩
  · exact le_of_eq (heq ⟨0, hn⟩)
  · by_cases hj0 : j = ⟨0, hn⟩
    · subst hj0; exact le_of_lt hjlt
    · exact le_of_eq (hpre ⟨0, hn⟩ (Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h))))

/-- First-coordinate convergence rate from Theorem `thm:upper` (`k = 1`, 0-indexed `0`):
`lexDistort {⟨0, hn⟩} xStar x ≤ (1 / c) * Real.log ((n : ℝ) / (1 - γ))`. -/
theorem lexDistort_singleton_zero_le {n : ℕ} (hn : 1 ≤ n) {X : Set (Fin n → ℝ)}
    {xStar x : Fin n → ℝ}
    (hxStar : xStar ∈ Multiobjective.lexmaxSet X) {c γ : ℝ} (hc : 0 < c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hx : IsNearExpLossMin X c γ x) :
    Multiobjective.lexDistort {⟨0, hn⟩} xStar x ≤ (1 / c) * Real.log ((n : ℝ) / (1 - γ)) := by
  have hr := inv_mul_log_div_nonneg hc (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ)) hγ0 hγ1
  rw [Multiobjective.lexDistort_le_iff hr]; rintro k rfl
  have hxStar_in : xStar ∈ Multiobjective.lexPrefixConstraintSet X 0 x :=
    Multiobjective.mem_lexPrefixConstraintSet_iff.mpr ⟨hxStar.1, fun _ hi ↦ by omega⟩
  have hhelper :=
    sortedCoord_sub_log_le_of_mem_lexPrefixConstraintSet hc hγ0 hγ1 hx ⟨0, hn⟩ hxStar_in
  simp only [Nat.sub_zero] at hhelper; linarith

/-- Second-coordinate convergence rate from Theorem `thm:upper` (`k = 2`, 0-indexed `1`):
`lexDistort {⟨1, hn⟩} xStar x ≤ (1 / c) * Real.log (((n - 1 : ℕ) : ℝ) / (1 - γ))`. -/
theorem lexDistort_singleton_one_le {n : ℕ} (hn : 2 ≤ n) {X : Set (Fin n → ℝ)}
    {xStar x : Fin n → ℝ}
    (hxStar : xStar ∈ Multiobjective.lexmaxSet X) {c γ : ℝ} (hc : 0 < c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hx : IsNearExpLossMin X c γ x) :
    Multiobjective.lexDistort {⟨1, hn⟩} xStar x ≤
      (1 / c) * Real.log (((n - 1 : ℕ) : ℝ) / (1 - γ)) := by
  have hm : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast show 1 ≤ n - 1 by omega
  have hr := inv_mul_log_div_nonneg hc hm hγ0 hγ1
  rw [Multiobjective.lexDistort_le_iff hr]; rintro k rfl
  have hxStar_in : xStar ∈ Multiobjective.lexPrefixConstraintSet X 1 x := by
    refine Multiobjective.mem_lexPrefixConstraintSet_iff.mpr ⟨hxStar.1, fun i hi ↦ ?_⟩
    rw [show i = ⟨0, by omega⟩ from Fin.ext (Nat.lt_one_iff.mp hi)]
    exact sortedCoord_zero_le_of_lexSortedLe (by omega) (hxStar.2 x hx.mem)
  linarith [sortedCoord_sub_log_le_of_mem_lexPrefixConstraintSet hc hγ0 hγ1 hx ⟨1, hn⟩
    hxStar_in]

/-- Sharp combined rate for `{0, 1}` in Theorem `thm:upper` (`paper.tex:589-592`):
`lexDistort {⟨0, by omega⟩, ⟨1, hn⟩} xStar x ≤ (1 / c) * Real.log ((n : ℝ) / (1 - γ))`. -/
theorem lexDistort_pair_zero_one_le {n : ℕ} (hn : 2 ≤ n) {X : Set (Fin n → ℝ)}
    {xStar x : Fin n → ℝ}
    (hxStar : xStar ∈ Multiobjective.lexmaxSet X) {c γ : ℝ} (hc : 0 < c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hx : IsNearExpLossMin X c γ x) :
    Multiobjective.lexDistort {⟨0, by omega⟩, ⟨1, hn⟩} xStar x ≤
      (1 / c) * Real.log ((n : ℝ) / (1 - γ)) := by
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hr := inv_mul_log_div_nonneg hc (by exact_mod_cast show 1 ≤ n by omega : (1 : ℝ) ≤ n)
    hγ0 hγ1
  rw [Multiobjective.lexDistort_le_iff hr]; intro k hk; rcases hk with rfl | rfl
  · exact (Multiobjective.lexDistort_le_iff hr).mp
      (lexDistort_singleton_zero_le (by omega) hxStar hc hγ0 hγ1 hx) ⟨0, by omega⟩ rfl
  · have hm1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast show 1 ≤ n - 1 by omega
    have hr1 := inv_mul_log_div_nonneg hc hm1 hγ0 hγ1
    have hsub := (Multiobjective.lexDistort_le_iff hr1).mp
      (lexDistort_singleton_one_le hn hxStar hc hγ0 hγ1 hx) ⟨1, hn⟩ rfl
    have hlog_le : Real.log (((n - 1 : ℕ) : ℝ) / (1 - γ)) ≤ Real.log ((n : ℝ) / (1 - γ)) :=
      Real.log_le_log (div_pos (by exact_mod_cast show 0 < n - 1 by omega) h1γ_pos)
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) h1γ_pos.le)
    have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 1 / c)
    linarith

/-- Counterexample refuting the literal bound `(1 / c) * log ((n - 2 + 1) / (1 - γ))` (at `k = 2`
1-indexed) on `d_{\{1,2\}}` in Eq. (591) of `thm:upper`: `n = 2`, `c = 1`, `γ = 0`,
`X = {![0, 0], ![-(1 / 2), 10]}`. -/
theorem exists_thm_upper_literal_counterexample :
    ∃ (n : ℕ) (hn : 2 ≤ n) (X : Set (Fin n → ℝ)) (xStar x : Fin n → ℝ) (c γ : ℝ),
      Bornology.IsBounded X ∧
      xStar ∈ Multiobjective.lexmaxSet X ∧
      0 < c ∧ 0 ≤ γ ∧ γ < 1 ∧
      IsNearExpLossMin X c γ x ∧
      (1 / c) * Real.log (((n : ℝ) - 2 + 1) / (1 - γ)) <
        Multiobjective.lexDistort {⟨0, by omega⟩, ⟨1, hn⟩} xStar x := by
  let xStar : Fin 2 → ℝ := ![0, 0]
  let x : Fin 2 → ℝ := ![-(1 / 2 : ℝ), 10]
  let X : Set (Fin 2 → ℝ) := {xStar, x}
  have hmxStar : Monotone xStar := fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp [xStar]
  have hmx : Monotone x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [x]
  have hsStar : ∀ i : Fin 2, Multiobjective.sortedCoord xStar i = xStar i := fun i ↦
    Multiobjective.sortedCoord_eq_of_monotone (σ := Equiv.refl _) (fun _ _ h ↦ hmxStar h) i
  have hsx : ∀ i : Fin 2, Multiobjective.sortedCoord x i = x i := fun i ↦
    Multiobjective.sortedCoord_eq_of_monotone (σ := Equiv.refl _) (fun _ _ h ↦ hmx h) i
  refine ⟨2, le_rfl, X, xStar, x, 1, 0, ((Set.finite_singleton x).insert xStar).isBounded,
    ?_, one_pos, le_rfl, zero_lt_one, ?_, ?_⟩
  · refine Multiobjective.mem_lexmaxSet_iff.mpr ⟨Set.mem_insert xStar {x}, fun y hy ↦ ?_⟩
    rcases hy with rfl | rfl
    · exact Multiobjective.lexSortedLe_refl xStar
    · rw [Multiobjective.lexSortedLe_iff_forall_eq_or_exists_lt]
      refine Or.inr ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), ?_⟩
      rw [hsx 0, hsStar 0]; norm_num [x, xStar]
  · refine isNearExpLossMin_zero_iff_isMinOn.mpr ⟨Set.mem_insert_of_mem xStar rfl, fun y hy ↦ ?_⟩
    rcases hy with rfl | rfl
    · have hexp_half : Real.exp (1 / 2 : ℝ) < 1.7 := by
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (1.7 : ℝ) ^ 2 := by
          rw [sq, ← Real.exp_add]; norm_num; linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hexp_neg_ten : Real.exp (-10 : ℝ) < 1 / 4 := by
        have h2 : (2 : ℝ) < Real.exp 1 := by
          linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
        have h10 : (4 : ℝ) < Real.exp 10 := by
          have hpow : (2 : ℝ) ^ 10 < (Real.exp 1) ^ 10 := by gcongr
          rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
        rw [Real.exp_neg]; exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
      have hx_eq : expLoss 1 x = Real.exp (1 / 2 : ℝ) + Real.exp (-10 : ℝ) := by
        simp [expLoss_apply, Fin.sum_univ_two, x]
      have hxS_eq : expLoss 1 xStar = 2 := by
        simp [expLoss_apply, Fin.sum_univ_two, xStar]; norm_num
      rw [Set.mem_ofPred_eq, hx_eq, hxS_eq]; linarith
    · exact le_rfl
  · have hrhs : (1 / (1 : ℝ)) * Real.log (((↑(2 : ℕ) : ℝ) - 2 + 1) / (1 - 0)) = 0 := by norm_num
    rw [hrhs]; by_contra! hle
    have hzero : Multiobjective.lexDistort {⟨0, by omega⟩, ⟨1, Nat.one_lt_two⟩} xStar x = 0 :=
      le_antisymm hle (Multiobjective.lexDistort_nonneg _ _ _)
    have h0 := (Multiobjective.lexDistort_eq_zero_iff.mp hzero) ⟨0, by omega⟩ (by simp)
    rw [hsStar ⟨0, by omega⟩, hsx ⟨0, by omega⟩] at h0; norm_num [xStar, x] at h0

end UpperRateBounds

section TwoSegmentSharpLowerBound

private noncomputable def sharpXStar (n : ℕ) (i : Fin n) : ℝ :=
  if i.val + 1 = n then 1 else 0

private noncomputable def sharpXMid (n : ℕ) (i : Fin n) : ℝ :=
  if i.val + 1 = n then 1 / 2 else 0

private noncomputable def sharpXEnd (n : ℕ) (i : Fin n) : ℝ :=
  if i.val = 0 then -(1 / 2) else if i.val + 1 = n then 1 / 2 else 1 / 4

private lemma monotone_sharpXStar (n : ℕ) : Monotone (sharpXStar n) := fun i j hij ↦ by
  have hijv : i.val ≤ j.val := hij; have hj := j.isLt; simp only [sharpXStar]
  split_ifs <;> first | exact le_rfl | exact zero_le_one | omega

private lemma segment_isCompact {n : ℕ} (a b : Fin n → ℝ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image ℝ a b]
  exact isCompact_Icc.image
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))

private lemma abs_combo_le_one {t u v : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |(1 - t) * u + t * v| ≤ 1 := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  calc |(1 - t) * u + t * v| ≤ |(1 - t) * u| + |t * v| := abs_add_le _ _
    _ = (1 - t) * |u| + t * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht0]
    _ ≤ (1 - t) * 1 + t * 1 := by gcongr
    _ = 1 := by ring

private lemma monotone_seg1 {n : ℕ} {y : Fin n → ℝ}
    (hy : y ∈ segment ℝ (sharpXStar n) (sharpXMid n)) : Monotone y := by
  rw [segment_eq_image] at hy; rcases hy with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  intro i j hij; have hijv : i.val ≤ j.val := hij; have hj := j.isLt
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sharpXStar, sharpXMid]
  split_ifs <;> first | exact le_rfl | linarith | omega

private lemma seg1_le_sharpXStar {n : ℕ} {y : Fin n → ℝ}
    (hy : y ∈ segment ℝ (sharpXStar n) (sharpXMid n)) (i : Fin n) : y i ≤ sharpXStar n i := by
  rw [segment_eq_image] at hy; rcases hy with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sharpXStar, sharpXMid]
  split_ifs <;> linarith

private lemma seg1_lt_lex {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ}
    (hy : y ∈ segment ℝ (sharpXStar n) (sharpXMid n)) (hne : y ≠ sharpXStar n) :
    ∀ j : Fin n,
      (j.val + 1 < n →
        Multiobjective.sortedCoord y j = Multiobjective.sortedCoord (sharpXStar n) j) ∧
      Multiobjective.sortedCoord y ⟨n - 1, by omega⟩ <
        Multiobjective.sortedCoord (sharpXStar n) ⟨n - 1, by omega⟩ := by
  have hsy : ∀ i, Multiobjective.sortedCoord y i = y i := fun i ↦
    Multiobjective.sortedCoord_eq_of_monotone (σ := Equiv.refl _)
      (fun _ _ h ↦ monotone_seg1 hy h) i
  have hsS : ∀ i, Multiobjective.sortedCoord (sharpXStar n) i = sharpXStar n i := fun i ↦
    Multiobjective.sortedCoord_eq_of_monotone (σ := Equiv.refl _)
      (fun _ _ h ↦ monotone_sharpXStar n h) i
  rw [segment_eq_image] at hy; rcases hy with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have ht_pos : 0 < t := by
    by_contra! ht0'; apply hne; have htz : t = 0 := le_antisymm ht0' ht0; subst htz; simp
  intro j; refine ⟨fun hj ↦ ?_, ?_⟩
  · rw [hsy j, hsS j]; simp [sharpXStar, sharpXMid, show j.val + 1 ≠ n by omega]
  · rw [hsy ⟨n - 1, by omega⟩, hsS ⟨n - 1, by omega⟩]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sharpXStar, sharpXMid,
      show n - 1 + 1 = n by omega, ↓reduceIte]; linarith

/-- Theorem `thm:sharp_lower`: for all `n ≥ 8`, there exists a union of two adjoined line
segments `X ⊆ ℝ^n` with `setLInfNorm X = 1`, unique lexicographic maximum `xStar`, and exact
exponential-loss minimizers for every `c ≥ 2`, such that every exact minimizer `x` satisfies
`1 / 2 ≤ lexDistort {⟨n - 1, _⟩} xStar x ≤ lexDistort Set.univ xStar x`. -/
theorem twoSegment_sharp_lower_bound {n : ℕ} (hn : 8 ≤ n) :
    ∃ (X : Set (Fin n → ℝ)) (xStar xMid xEnd : Fin n → ℝ),
      X = segment ℝ xStar xMid ∪ segment ℝ xMid xEnd ∧
      IsCompact X ∧
      setLInfNorm X = 1 ∧
      Multiobjective.lexmaxSet X = {xStar} ∧
      (∀ c ≥ (2 : ℝ), ∃ x, IsNearExpLossMin X c 0 x) ∧
      ∀ xStar' ∈ Multiobjective.lexmaxSet X, ∀ c ≥ (2 : ℝ), ∀ x, IsNearExpLossMin X c 0 x →
        1 / 2 ≤ Multiobjective.lexDistort {⟨n - 1, by omega⟩} xStar' x ∧
          Multiobjective.lexDistort {⟨n - 1, by omega⟩} xStar' x ≤
            Multiobjective.lexDistort Set.univ xStar' x := by
  let xStar := sharpXStar n; let xMid := sharpXMid n; let xEnd := sharpXEnd n
  let X : Set (Fin n → ℝ) := segment ℝ xStar xMid ∪ segment ℝ xMid xEnd
  let iLast : Fin n := ⟨n - 1, by omega⟩; let iZero : Fin n := ⟨0, by omega⟩
  have hxStar_mem : xStar ∈ X := Or.inl (left_mem_segment ℝ xStar xMid)
  have hcomp : IsCompact X := (segment_isCompact xStar xMid).union (segment_isCompact xMid xEnd)
  have hbdd : Bornology.IsBounded X := hcomp.isBounded
  have hnorm_X : setLInfNorm X = 1 := by
    have haS : ∀ i : Fin n, |xStar i| ≤ 1 := fun i ↦ by
      simp only [xStar, sharpXStar]; split_ifs <;> norm_num
    have haM : ∀ i : Fin n, |xMid i| ≤ 1 := fun i ↦ by
      simp only [xMid, sharpXMid]; split_ifs <;> norm_num
    have haE : ∀ i : Fin n, |xEnd i| ≤ 1 := fun i ↦ by
      simp only [xEnd, sharpXEnd]; split_ifs <;> norm_num
    refine le_antisymm (setLInfNorm_le ⟨xStar, hxStar_mem⟩ fun y hy ↦ ?_) ?_
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; rw [Real.norm_eq_abs]
      rcases hy with hy1 | hy2
      · rw [segment_eq_image] at hy1; rcases hy1 with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact abs_combo_le_one ht0 ht1 (haS i) (haM i)
      · rw [segment_eq_image] at hy2; rcases hy2 with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact abs_combo_le_one ht0 ht1 (haM i) (haE i)
    · have h1 : (1 : ℝ) ≤ ‖xStar‖ := by
        have hxL : xStar iLast = 1 := by
          simp [xStar, sharpXStar, iLast, show n - 1 + 1 = n by omega]
        simpa [hxL, Real.norm_eq_abs] using norm_le_pi_norm xStar iLast
      exact le_trans h1 (norm_le_setLInfNorm hbdd hxStar_mem)
  have hsorted_xStar : ∀ i : Fin n, Multiobjective.sortedCoord xStar i = xStar i := fun i ↦
    Multiobjective.sortedCoord_eq_of_monotone (σ := Equiv.refl _)
      (fun _ _ h ↦ monotone_sharpXStar n h) i
  have hseg1_strict : ∀ z ∈ segment ℝ xStar xMid, z ≠ xStar →
      Multiobjective.lexSortedLe z xStar ∧ ¬ Multiobjective.lexSortedLe xStar z := by
    intro z hz hne; have hs := seg1_lt_lex (by omega) hz hne; refine ⟨?_, fun hle ↦ ?_⟩
    · rw [Multiobjective.lexSortedLe_iff_forall_eq_or_exists_lt]
      exact Or.inr ⟨iLast, fun j hj ↦ (hs j).1 (by simp [iLast] at hj; omega), (hs iLast).2⟩
    · have hsy : ∀ i, Multiobjective.sortedCoord z i = z i := fun i ↦
        Multiobjective.sortedCoord_eq_of_monotone (σ := Equiv.refl _)
          (fun _ _ h ↦ monotone_seg1 hz h) i
      rw [Multiobjective.lexSortedLe_iff_forall_eq_or_exists_lt] at hle
      rcases hle with heq | ⟨j, _, hjlt⟩
      · exact (hs iLast).2.ne (heq iLast).symm
      · have hjle := seg1_le_sharpXStar hz j; rw [hsorted_xStar j, hsy j] at hjlt; linarith
  have hseg2_strict : ∀ z ∈ segment ℝ xMid xEnd,
      Multiobjective.lexSortedLe z xStar ∧ ¬ Multiobjective.lexSortedLe xStar z := by
    intro z hz; rw [segment_eq_image] at hz; rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp only [sub_zero, one_smul, zero_smul, add_zero]
      refine hseg1_strict xMid (right_mem_segment ℝ xStar xMid) fun heq ↦ ?_
      have := congrFun heq iLast
      simp [xMid, sharpXMid, xStar, sharpXStar, iLast, show n - 1 + 1 = n by omega] at this
    · set z := (1 - t) • xMid + t • xEnd
      have hsz0 : Multiobjective.sortedCoord z iZero ≤ -(t / 2) := by
        refine Multiobjective.sortedCoord_le_of_card_gt (J := {iZero}) (by simp [iZero]) ?_
        intro j hj; rw [Finset.mem_singleton.mp hj]
        simp [z, xMid, sharpXMid, xEnd, sharpXEnd, iZero, show 0 + 1 ≠ n by omega]; linarith
      have hsStar0 : Multiobjective.sortedCoord xStar iZero = 0 := by
        rw [hsorted_xStar iZero]; simp [xStar, sharpXStar, iZero, show 0 + 1 ≠ n by omega]
      refine ⟨?_, fun hle ↦ ?_⟩
      · rw [Multiobjective.lexSortedLe_iff_forall_eq_or_exists_lt]
        exact Or.inr ⟨iZero, fun j hj ↦ absurd hj (by simp [iZero, Fin.lt_def]), by linarith⟩
      · have h0 := sortedCoord_zero_le_of_lexSortedLe (by omega) hle
        change Multiobjective.sortedCoord xStar iZero ≤ Multiobjective.sortedCoord z iZero at h0
        linarith
  have hlexmax : Multiobjective.lexmaxSet X = {xStar} := by
    ext y; simp only [Set.mem_singleton_iff]; refine ⟨fun hy ↦ ?_, fun h ↦ ?_⟩
    · by_contra hne; have hle := hy.2 xStar hxStar_mem
      rcases hy.1 with hy1 | hy2
      · exact (hseg1_strict y hy1 hne).2 hle
      · exact (hseg2_strict y hy2).2 hle
    · subst h; refine Multiobjective.mem_lexmaxSet_iff.mpr ⟨hxStar_mem, fun z hz ↦ ?_⟩
      rcases hz with hz1 | hz2
      · by_cases hzeq : z = xStar
        · rw [hzeq]
        · exact (hseg1_strict z hz1 hzeq).1
      · exact (hseg2_strict z hz2).1
  refine ⟨X, xStar, xMid, xEnd, rfl, hcomp, hnorm_X, hlexmax,
    fun c _ ↦ exists_isNearExpLossMin_zero_of_isCompact ⟨xStar, hxStar_mem⟩ hcomp c, ?_⟩
  intro xStar' hxStar' c hc x hx
  rw [hlexmax, Set.mem_singleton_iff] at hxStar'; subst hxStar'
  have hc_pos : 0 < c := by linarith
  have hseg1_loss : ∀ y ∈ segment ℝ xStar xMid, expLoss c xStar ≤ expLoss c y := fun y hy ↦ by
    rw [expLoss_apply, expLoss_apply]
    exact Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr (by
      have hi := seg1_le_sharpXStar hy i; nlinarith)
  let t₀ : ℝ := 2 / c; let yc : Fin n → ℝ := (1 - t₀) • xMid + t₀ • xEnd
  have hyc_mem : yc ∈ X := Or.inr (segment_eq_image ℝ xMid xEnd ▸
    ⟨t₀, ⟨by positivity, (div_le_one hc_pos).mpr hc⟩, rfl⟩)
  let sMid : Finset (Fin n) := (Finset.univ.erase iZero).erase iLast
  have hiLast_ne : iLast ≠ iZero := fun h ↦ by
    have := congrArg Fin.val h; simp only [iLast, iZero] at this; omega
  have hsMid_card : sMid.card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hiLast_ne, Finset.mem_univ iLast⟩),
      Finset.card_erase_of_mem (Finset.mem_univ iZero), Finset.card_univ, Fintype.card_fin]; omega
  have hsum_split : ∀ f : Fin n → ℝ, ∑ i : Fin n, f i = f iZero + f iLast + ∑ i ∈ sMid, f i :=
    fun f ↦ by
      have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ iZero)
      have h2 := Finset.add_sum_erase (Finset.univ.erase iZero) f
        (Finset.mem_erase.mpr ⟨hiLast_ne, Finset.mem_univ iLast⟩)
      rw [← h1, ← h2]; ring
  have hxStar_loss : expLoss c xStar = 1 + Real.exp (-c) + ((n - 2 : ℕ) : ℝ) := by
    rw [expLoss_apply, hsum_split]
    have h0 : xStar iZero = 0 := by simp [xStar, sharpXStar, iZero, show 0 + 1 ≠ n by omega]
    have hL : xStar iLast = 1 := by simp [xStar, sharpXStar, iLast, show n - 1 + 1 = n by omega]
    have hm : ∀ i ∈ sMid, Real.exp (-c * xStar i) = (1 : ℝ) := fun i hi ↦ by
      have hin : i.val + 1 ≠ n :=
        fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext (by simp [iLast]; omega))
      simp [xStar, sharpXStar, hin]
    rw [h0, hL, Finset.sum_congr rfl hm, Finset.sum_const, hsMid_card, nsmul_eq_mul]; simp
  have hyc_loss : expLoss c yc =
      Real.exp 1 + Real.exp (-c / 2) + ((n - 2 : ℕ) : ℝ) * Real.exp (-1 / 2) := by
    rw [expLoss_apply, hsum_split]
    have hy0 : yc iZero = -(1 / c) := by
      simp only [yc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, xMid, sharpXMid, xEnd, sharpXEnd,
        iZero, show (0 : ℕ) + 1 ≠ n by omega, ↓reduceIte, t₀]; field_simp; ring
    have hyL : yc iLast = 1 / 2 := by
      simp only [yc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, xMid, sharpXMid, xEnd, sharpXEnd,
        iLast, show n - 1 ≠ 0 by omega, show n - 1 + 1 = n by omega, ↓reduceIte]; ring
    have he0 : Real.exp (-c * yc iZero) = Real.exp 1 := by rw [hy0]; congr 1; field_simp
    have heL : Real.exp (-c * yc iLast) = Real.exp (-c / 2) := by rw [hyL]; congr 1; ring
    have hm : ∀ i ∈ sMid, Real.exp (-c * yc i) = Real.exp (-1 / 2) := fun i hi ↦ by
      have hiL : i ≠ iLast := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ iZero := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hin : i.val + 1 ≠ n := fun h ↦ hiL (Fin.ext (by simp [iLast]; omega))
      have hi0' : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext (by simp [iZero]; omega))
      have hyi : yc i = 1 / (2 * c) := by
        simp only [yc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, xMid, sharpXMid, xEnd, sharpXEnd,
          hi0', hin, ↓reduceIte, t₀]; field_simp; ring
      rw [hyi]; congr 1; field_simp
    rw [he0, heL, Finset.sum_congr rfl hm, Finset.sum_const, hsMid_card, nsmul_eq_mul]
  have hyc_lt : expLoss c yc < expLoss c xStar := by
    have hexp1_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp1_gt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp_half_gt : (1.64 : ℝ) < Real.exp (1 / 2 : ℝ) := by
      have hsq : (1.64 : ℝ) ^ 2 < (Real.exp (1 / 2 : ℝ)) ^ 2 := by
        rw [show (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 by rw [sq, ← Real.exp_add]; norm_num]
        linarith
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp_neg_half : Real.exp (-1 / 2 : ℝ) < 0.61 := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
      exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
    have hexp_neg_one : Real.exp (-1 : ℝ) < 0.37 := by
      rw [Real.exp_neg]; exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
    have hexp_half_c : Real.exp (-c / 2) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have hn6 : (6 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast show 6 ≤ n - 2 by omega
    have hmul_le : ((n - 2 : ℕ) : ℝ) * (Real.exp (-1 / 2 : ℝ) - 1) ≤
        6 * (Real.exp (-1 / 2 : ℝ) - 1) := mul_le_mul_of_nonpos_right hn6 (by linarith)
    rw [hyc_loss, hxStar_loss]; linarith [Real.exp_pos (-c)]
  have hx_le_yc : expLoss c x ≤ expLoss c yc :=
    (isNearExpLossMin_zero_iff_isMinOn.mp hx).2 hyc_mem
  have hx_seg2 : x ∈ segment ℝ xMid xEnd := by
    rcases (isNearExpLossMin_zero_iff_isMinOn.mp hx).1 with hx1 | hx2
    · exfalso; linarith [hseg1_loss x hx1]
    · exact hx2
  have hx_le_half : ∀ i : Fin n, x i ≤ 1 / 2 := fun i ↦ by
    rw [segment_eq_image] at hx_seg2; rcases hx_seg2 with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hm : xMid i ≤ 1 / 2 := by simp [xMid, sharpXMid]; split_ifs <;> norm_num
    have he : xEnd i ≤ 1 / 2 := by simp [xEnd, sharpXEnd]; split_ifs <;> norm_num
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith
  have hsx_le : Multiobjective.sortedCoord x iLast ≤ 1 / 2 := by
    obtain ⟨j, hj⟩ := Multiobjective.exists_apply_eq_sortedCoord x iLast; exact hj ▸ hx_le_half j
  have hsStar_eq : Multiobjective.sortedCoord xStar iLast = 1 := by
    rw [hsorted_xStar iLast]; simp [xStar, sharpXStar, iLast, show n - 1 + 1 = n by omega]
  have hdist_single : 1 / 2 ≤ Multiobjective.lexDistort {iLast} xStar x := by
    have hle := (Multiobjective.lexDistort_le_iff (Multiobjective.lexDistort_nonneg {iLast} xStar
      x)).mp le_rfl iLast (Set.mem_singleton iLast)
    linarith
  exact ⟨hdist_single, Multiobjective.lexDistort_mono (Set.subset_univ _) xStar x⟩

/-- Direct consequence of `twoSegment_sharp_lower_bound` and
`lexDistort_tendsto_zero_of_isLexStable` (`paper.tex:570`): for all `n ≥ 8`, the two-segment set
`X` is not lexicographically stable. -/
theorem twoSegment_not_isLexStable {n : ℕ} (hn : 8 ≤ n) :
    ∃ (X : Set (Fin n → ℝ)) (xStar xMid xEnd : Fin n → ℝ),
      X = segment ℝ xStar xMid ∪ segment ℝ xMid xEnd ∧
      IsCompact X ∧
      setLInfNorm X = 1 ∧
      Multiobjective.lexmaxSet X = {xStar} ∧
      ¬ Multiobjective.IsLexStable X := by
  classical
  obtain ⟨X, xStar, xMid, xEnd, hX, hcomp, hnorm, hlexmax, _, hbound⟩ :=
    twoSegment_sharp_lower_bound hn
  refine ⟨X, xStar, xMid, xEnd, hX, hcomp, hnorm, hlexmax, fun hstable ↦ ?_⟩
  have hxStar : xStar ∈ Multiobjective.lexmaxSet X := hlexmax ▸ Set.mem_singleton xStar
  have hex_all : ∀ c : ℝ, ∃ x, IsNearExpLossMin X c 0 x := fun c ↦
    exists_isNearExpLossMin_zero_of_isCompact ⟨xStar, Multiobjective.lexmaxSet_subset X hxStar⟩
      hcomp c
  have htend := lexDistort_tendsto_zero_of_isLexStable hstable le_rfl zero_lt_one hxStar
    fun c _ ↦ (hex_all c).choose_spec
  obtain ⟨C, hC⟩ := (Metric.tendsto_atTop.mp htend) (1 / 4) (by norm_num)
  let c : ℝ := max C 2
  have hge := (hbound xStar hxStar c (le_max_right C 2) (hex_all c).choose
    (hex_all c).choose_spec)
  have hlt := hC c (le_max_left C 2)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Multiobjective.lexDistort_nonneg Set.univ xStar _)]
    at hlt
  linarith [hge.1, hge.2]

end TwoSegmentSharpLowerBound

section LineSegmentLowerBound

private noncomputable def lineBeta : ℝ := 2 / 3

private noncomputable def lineEps (a : ℝ) : ℝ :=
  1 / (3 * (1 + Real.exp (2 * a / 3)))

private noncomputable def lineXStar {n : ℕ} (k : Fin n) (a : ℝ) (i : Fin n) : ℝ :=
  if i.val < k.val then lineEps a else 1

private noncomputable def lineXPrime {n : ℕ} (k : Fin n) (a : ℝ) (i : Fin n) : ℝ :=
  if i.val = 0 then 0
  else if i.val + 1 < k.val then lineEps a
  else if i.val ≤ k.val then lineBeta
  else 1

private noncomputable def lineXSeg {n : ℕ} (k : Fin n) (a t : ℝ) : Fin n → ℝ :=
  t • lineXStar k a + (1 - t) • lineXPrime k a

private noncomputable def lineLossDeriv (a c t : ℝ) : ℝ :=
  -c * lineEps a * Real.exp (-c * (t * lineEps a)) +
    c * (lineBeta - lineEps a) *
      Real.exp (-c * (t * lineEps a + (1 - t) * lineBeta)) -
    c * (1 - lineBeta) * Real.exp (-c * (t + (1 - t) * lineBeta))

private lemma lineEps_pos (a : ℝ) : 0 < lineEps a := by unfold lineEps; positivity

private lemma lineEps_le_one_eighth {a : ℝ} (ha : 1 ≤ a) : lineEps a ≤ 1 / 8 := by
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_23_ge : (5 / 3 : ℝ) ≤ Real.exp (2 / 3 : ℝ) := by
    have hpow : (5 / 3 : ℝ) ^ 3 ≤ (Real.exp (2 / 3 : ℝ)) ^ 3 := by
      rw [← Real.exp_nat_mul, show (3 : ℕ) * (2 / 3 : ℝ) = (2 : ℕ) * 1 by norm_num,
        Real.exp_nat_mul]; nlinarith
    exact (pow_le_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by norm_num)).mp hpow
  have hexp_a : (5 / 3 : ℝ) ≤ Real.exp (2 * a / 3) :=
    le_trans hexp_23_ge (Real.exp_le_exp.mpr (by linarith))
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

private lemma lineEps_eq_exp (a : ℝ) :
    (2 * lineBeta - 1 - lineEps a) * Real.exp (-a * lineBeta) = lineEps a := by
  have hden : 0 < 1 + Real.exp (2 * a / 3) := by positivity
  have h1 : 2 * lineBeta - 1 = (1 / 3 : ℝ) := by simp [lineBeta]; norm_num
  have hexp : Real.exp (-a * lineBeta) = (Real.exp (2 * a / 3))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; simp [lineBeta]; ring
  rw [h1, hexp]; unfold lineEps; field_simp; ring

private lemma monotone_lineXSeg {n : ℕ} {k : Fin n} (hk : 2 ≤ k.val) {a : ℝ} (ha : 1 ≤ a)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Monotone (lineXSeg k a t) := by
  have heps_pos := lineEps_pos a; have heps_le := lineEps_le_one_eighth ha
  have hβ : lineBeta = 2 / 3 := rfl
  have h0_le : t * lineEps a ≤ lineEps a := mul_le_of_le_one_left heps_pos.le ht1
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hε_le_m : lineEps a ≤ t * lineEps a + (1 - t) * lineBeta := by nlinarith
  have hm_le_r : t * lineEps a + (1 - t) * lineBeta ≤ t + (1 - t) * lineBeta := by nlinarith
  have hr_le_1 : t + (1 - t) * lineBeta ≤ 1 := by nlinarith
  have hval : ∀ i : Fin n, lineXSeg k a t i =
      if i.val = 0 then t * lineEps a
      else if i.val + 1 < k.val then lineEps a
      else if i.val < k.val then t * lineEps a + (1 - t) * lineBeta
      else if i.val = k.val then t + (1 - t) * lineBeta else 1 := fun i ↦ by
    simp only [lineXSeg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lineXStar, lineXPrime]
    split_ifs <;> first | (exfalso; omega) | ring
  intro i j hij; rw [hval i, hval j]; have hijv : i.val ≤ j.val := hij
  split_ifs <;> first | exact le_rfl | linarith | omega

private lemma hasDerivAt_exp_affine (b m t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (b + m * s)) (m * Real.exp (b + m * t)) t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ b + m * s) (0 + m * 1) t :=
    (hasDerivAt_const t b).add ((hasDerivAt_id t).const_mul m)
  simpa [mul_comm] using h0.exp

private lemma hasDerivAt_expLoss_lineXSeg {n : ℕ} {k : Fin n} (hk : 2 ≤ k.val) (a c t : ℝ) :
    HasDerivAt (fun s ↦ expLoss c (lineXSeg k a s)) (lineLossDeriv a c t) t := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨k.val - 1, by omega⟩; let i₂ : Fin n := k
  have h01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this; omega
  have h02 : i₀ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₂] at this; omega
  have h12 : i₁ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; simp [i₁, i₂] at this; omega
  let S : Finset (Fin n) := {i₀, i₁, i₂}
  have hsum_eq : ∀ s : ℝ, expLoss c (lineXSeg k a s) =
      Real.exp (0 + (-c * lineEps a) * s) +
      Real.exp (-c * lineBeta + c * (lineBeta - lineEps a) * s) +
      Real.exp (-c * lineBeta + (-c * (1 - lineBeta)) * s) +
      ∑ i ∈ Finset.univ \ S, Real.exp (-c * lineXStar k a i) := fun s ↦ by
    rw [expLoss_apply, ← Finset.sum_sdiff (Finset.subset_univ S)]
    have hSsum : ∀ f : Fin n → ℝ, ∑ i ∈ S, f i = f i₀ + f i₁ + f i₂ := fun f ↦ by
      simp only [S]
      rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]; ring
    rw [hSsum]
    have hconst : ∑ i ∈ Finset.univ \ S, Real.exp (-c * lineXSeg k a s i) =
        ∑ i ∈ Finset.univ \ S, Real.exp (-c * lineXStar k a i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiS := (Finset.mem_sdiff.mp hi).2
      have hni0 : i.val ≠ 0 := fun h ↦ hiS (by simp [S, Fin.ext_iff, i₀, h])
      have hni1 : i.val ≠ k.val - 1 := fun h ↦ hiS (by simp [S, Fin.ext_iff, i₁, h])
      have hni2 : i.val ≠ k.val := fun h ↦ hiS (by simp [S, Fin.ext_iff, i₂, h])
      have heq_coord : lineXPrime k a i = lineXStar k a i := by
        simp only [lineXPrime, lineXStar]; split_ifs <;> first | (exfalso; omega) | rfl
      simp only [lineXSeg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, heq_coord]; congr 1; ring
    have he0 : Real.exp (-c * lineXSeg k a s i₀) = Real.exp (0 + (-c * lineEps a) * s) := by
      have : lineXSeg k a s i₀ = s * lineEps a := by
        simp only [lineXSeg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lineXStar, lineXPrime, i₀]
        split_ifs <;> first | (exfalso; omega) | ring
      rw [this]; congr 1; ring
    have he1 : Real.exp (-c * lineXSeg k a s i₁) =
        Real.exp (-c * lineBeta + c * (lineBeta - lineEps a) * s) := by
      have : lineXSeg k a s i₁ = s * lineEps a + (1 - s) * lineBeta := by
        simp only [lineXSeg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lineXStar, lineXPrime, i₁]
        split_ifs <;> first | (exfalso; omega) | ring
      rw [this]; congr 1; ring
    have he2 : Real.exp (-c * lineXSeg k a s i₂) =
        Real.exp (-c * lineBeta + (-c * (1 - lineBeta)) * s) := by
      have : lineXSeg k a s i₂ = s + (1 - s) * lineBeta := by
        simp only [lineXSeg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lineXStar, lineXPrime, i₂]
        split_ifs <;> first | (exfalso; omega) | ring
      rw [this]; congr 1; ring
    rw [he0, he1, he2, hconst, add_comm (∑ _ ∈ _, _)]
  rw [funext hsum_eq]
  have hsum := (((hasDerivAt_exp_affine 0 (-c * lineEps a) t).add
    (hasDerivAt_exp_affine (-c * lineBeta) (c * (lineBeta - lineEps a)) t)).add
    (hasDerivAt_exp_affine (-c * lineBeta) (-c * (1 - lineBeta)) t)).add
    (hasDerivAt_const t (∑ i ∈ Finset.univ \ S, Real.exp (-c * lineXStar k a i)))
  convert hsum using 1; unfold lineLossDeriv
  rw [show 0 + -c * lineEps a * t = -c * (t * lineEps a) by ring,
    show -c * lineBeta + c * (lineBeta - lineEps a) * t =
      -c * (t * lineEps a + (1 - t) * lineBeta) by ring,
    show -c * lineBeta + -c * (1 - lineBeta) * t = -c * (t + (1 - t) * lineBeta) by ring]
  ring

private lemma strictMono_lineLossDeriv {a c : ℝ} (ha : 1 ≤ a) (hc : 0 < c) :
    StrictMono (lineLossDeriv a c) := by
  intro s t hst
  have heps_pos := lineEps_pos a; have heps_le := lineEps_le_one_eighth ha
  have hβ : lineBeta = 2 / 3 := rfl
  have hceps : 0 < c * lineEps a := mul_pos hc heps_pos
  have hcβ : 0 < c * (lineBeta - lineEps a) := mul_pos hc (by linarith)
  have hc1β : 0 < c * (1 - lineBeta) := mul_pos hc (by linarith)
  have he1 := Real.exp_lt_exp.mpr (by nlinarith : -c * (t * lineEps a) < -c * (s * lineEps a))
  have he2 := Real.exp_lt_exp.mpr (by nlinarith :
    -c * (s * lineEps a + (1 - s) * lineBeta) < -c * (t * lineEps a + (1 - t) * lineBeta))
  have he3 := Real.exp_lt_exp.mpr (by nlinarith :
    -c * (t + (1 - t) * lineBeta) < -c * (s + (1 - s) * lineBeta))
  unfold lineLossDeriv; nlinarith

private lemma continuous_lineLossDeriv (a c : ℝ) : Continuous (lineLossDeriv a c) := by
  unfold lineLossDeriv; fun_prop

/-- Theorem `thm:linesegmentlowerbound`: for all `k : Fin n` with `2 ≤ k.val` (i.e. `3 ≤ k ≤ n`
in 1-based indexing) and `a ≥ 1`, there exists a single line segment `X ⊆ ℝ^n` with
`setLInfNorm X = 1`, unique lexicographic maximum `xStar`, and exact exponential-loss minimizers
for all `c > 0`, such that every exact minimizer `x` satisfies
`(1 / 3) * min 1 (a / c) ≤ lexDistort {k} xStar x ≤ lexDistort Set.univ xStar x`. -/
theorem lineSegment_slow_rate_lower_bound {n : ℕ} {k : Fin n} (hk : 2 ≤ k.val)
    {a : ℝ} (ha : 1 ≤ a) :
    ∃ (X : Set (Fin n → ℝ)) (xStar xPrime : Fin n → ℝ),
      X = segment ℝ xStar xPrime ∧
      IsCompact X ∧
      setLInfNorm X = 1 ∧
      Multiobjective.lexmaxSet X = {xStar} ∧
      (∀ c : ℝ, 0 < c → ∃ x, IsNearExpLossMin X c 0 x) ∧
      ∀ xStar' ∈ Multiobjective.lexmaxSet X, ∀ c : ℝ, 0 < c → ∀ x, IsNearExpLossMin X c 0 x →
        (1 / 3 : ℝ) * min 1 (a / c) ≤ Multiobjective.lexDistort {k} xStar' x ∧
          Multiobjective.lexDistort {k} xStar' x ≤
            Multiobjective.lexDistort Set.univ xStar' x := by
  let xStar := lineXStar k a; let xPrime := lineXPrime k a; let X := segment ℝ xStar xPrime
  have heps_pos := lineEps_pos a; have heps_le := lineEps_le_one_eighth ha
  have hβ : lineBeta = 2 / 3 := rfl
  have hxStar_mem : xStar ∈ X := left_mem_segment ℝ xStar xPrime
  have hcomp : IsCompact X := segment_isCompact xStar xPrime
  have hbdd : Bornology.IsBounded X := hcomp.isBounded
  have hX_param : ∀ y : Fin n → ℝ, y ∈ X ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, y = lineXSeg k a t := by
    intro y; dsimp only [X]; rw [segment_eq_image]
    refine ⟨fun ⟨s, ⟨hs0, hs1⟩, h⟩ ↦ ⟨1 - s, ⟨sub_nonneg.mpr hs1, sub_le_self _ hs0⟩, ?_⟩,
      fun ⟨t, ⟨ht0, ht1⟩, h⟩ ↦ ⟨1 - t, ⟨sub_nonneg.mpr ht1, sub_le_self _ ht0⟩, ?_⟩⟩ <;>
      · subst h; simp [lineXSeg, xStar, xPrime]
  have hnorm_X : setLInfNorm X = 1 := by
    refine le_antisymm (setLInfNorm_le ⟨xStar, hxStar_mem⟩ fun y hy ↦ ?_) ?_
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; rw [Real.norm_eq_abs]
      rcases (hX_param y).mp hy with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hxSi : 0 ≤ xStar i ∧ xStar i ≤ 1 := by
        simp only [xStar, lineXStar]; split_ifs <;> constructor <;> linarith
      have hxPi : 0 ≤ xPrime i ∧ xPrime i ≤ 1 := by
        simp only [xPrime, lineXPrime]; split_ifs <;> constructor <;> linarith
      simp only [lineXSeg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · have hxk : xStar k = 1 := by simp [xStar, lineXStar]
      exact le_trans (by simpa [hxk, Real.norm_eq_abs] using norm_le_pi_norm xStar k)
        (norm_le_setLInfNorm hbdd hxStar_mem)
  have hxStar_seg : xStar = lineXSeg k a 1 := by simp [lineXSeg, xStar]
  have hsorted_seg : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      ∀ i : Fin n, Multiobjective.sortedCoord (lineXSeg k a t) i = lineXSeg k a t i :=
    fun ht0 ht1 i ↦ Multiobjective.sortedCoord_eq_of_monotone (σ := Equiv.refl _)
      (fun _ _ h ↦ monotone_lineXSeg hk ha ht0 ht1 h) i
  let iZero : Fin n := ⟨0, by omega⟩
  have hxSeg_zero : ∀ t : ℝ, lineXSeg k a t iZero = t * lineEps a := fun t ↦ by
    simp [lineXSeg, lineXStar, lineXPrime, iZero, show (0 : ℕ) < k.val by omega]
  have hxSeg_k : ∀ t : ℝ, lineXSeg k a t k = t + (1 - t) * lineBeta := fun t ↦ by
    simp [lineXSeg, lineXStar, lineXPrime, show k.val ≠ 0 by omega,
      show ¬ k.val + 1 < k.val by omega]
  have hlexmax : Multiobjective.lexmaxSet X = {xStar} := by
    ext y; simp only [Set.mem_singleton_iff]; refine ⟨fun hy ↦ ?_, fun h ↦ ?_⟩
    · rcases (hX_param y).mp hy.1 with ⟨t, ⟨ht0, ht1⟩, rfl⟩; by_contra hne
      have ht_lt : t < 1 := lt_of_le_of_ne ht1 fun h ↦ hne (by subst h; exact hxStar_seg.symm)
      have hle0 := sortedCoord_zero_le_of_lexSortedLe (by omega) (hy.2 xStar hxStar_mem)
      rw [hxStar_seg, hsorted_seg zero_le_one le_rfl iZero, hsorted_seg ht0 ht1 iZero,
        hxSeg_zero 1, hxSeg_zero t] at hle0; nlinarith
    · subst h; refine Multiobjective.mem_lexmaxSet_iff.mpr ⟨hxStar_mem, fun z hz ↦ ?_⟩
      rcases (hX_param z).mp hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      by_cases ht1_eq : t = 1
      · subst ht1_eq; rw [← hxStar_seg]
      · have ht_lt : t < 1 := lt_of_le_of_ne ht1 ht1_eq
        rw [Multiobjective.lexSortedLe_iff_forall_eq_or_exists_lt]
        refine Or.inr ⟨iZero, fun j hj ↦ absurd hj (by simp [iZero, Fin.lt_def]), ?_⟩
        rw [hsorted_seg ht0 ht1 iZero, hxStar_seg, hsorted_seg zero_le_one le_rfl iZero,
          hxSeg_zero t, hxSeg_zero 1]; nlinarith
  refine ⟨X, xStar, xPrime, rfl, hcomp, hnorm_X, hlexmax,
    fun c _ ↦ exists_isNearExpLossMin_zero_of_isCompact ⟨xStar, hxStar_mem⟩ hcomp c, ?_⟩
  intro xStar' hxStar' c hc x hx
  rw [hlexmax, Set.mem_singleton_iff] at hxStar'; subst hxStar'
  obtain ⟨hx_mem, hx_min⟩ := isNearExpLossMin_zero_iff_isMinOn.mp hx
  rcases (hX_param x).mp hx_mem with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  let ℓ : ℝ → ℝ := fun s ↦ expLoss c (lineXSeg k a s)
  have hℓ_deriv : ∀ s : ℝ, HasDerivAt ℓ (lineLossDeriv a c s) s :=
    fun s ↦ hasDerivAt_expLoss_lineXSeg hk a c s
  have hℓ_cont : Continuous ℓ :=
    continuous_iff_continuousAt.mpr fun s ↦ (hℓ_deriv s).continuousAt
  have hℓ_min : ∀ s ∈ Set.Icc (0 : ℝ) 1, ℓ t ≤ ℓ s :=
    fun s hs ↦ hx_min ((hX_param _).mpr ⟨s, hs, rfl⟩)
  have hdiff_eq : Multiobjective.sortedCoord xStar k -
      Multiobjective.sortedCoord (lineXSeg k a t) k = (1 / 3 : ℝ) * (1 - t) := by
    have hs1 : Multiobjective.sortedCoord xStar k = 1 := by
      rw [hxStar_seg, hsorted_seg zero_le_one le_rfl k, hxSeg_k 1]; ring
    have hs2 : Multiobjective.sortedCoord (lineXSeg k a t) k = t + (1 - t) * lineBeta := by
      rw [hsorted_seg ht0 ht1 k, hxSeg_k t]
    rw [hs1, hs2, hβ]; ring
  have h1t_bound : min 1 (a / c) ≤ 1 - t := by
    by_cases hca : c ≤ a
    · have hderiv0 : 0 ≤ lineLossDeriv a c 0 := by
        have hf0 : lineLossDeriv a c 0 = c *
            ((2 * lineBeta - 1 - lineEps a) * Real.exp (-c * lineBeta) - lineEps a) := by
          simp [lineLossDeriv]; ring
        rw [hf0]
        have hexp_ge := Real.exp_le_exp.mpr (by nlinarith : -a * lineBeta ≤ -c * lineBeta)
        have hmul := mul_le_mul_of_nonneg_left hexp_ge
          (by linarith : 0 ≤ 2 * lineBeta - 1 - lineEps a)
        rw [lineEps_eq_exp a] at hmul; exact mul_nonneg hc.le (sub_nonneg.mpr hmul)
      have ht_eq0 : t = 0 := by
        by_contra hne0; have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hne0)
        obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope ℓ (lineLossDeriv a c) ht_pos
          hℓ_cont.continuousOn fun u _ ↦ hℓ_deriv u
        have hderiv_pos := lt_of_le_of_lt hderiv0 (strictMono_lineLossDeriv ha hc hξ.1)
        rw [hξ_eq, sub_zero] at hderiv_pos
        linarith [(div_pos_iff_of_pos_right ht_pos).mp hderiv_pos, hℓ_min 0 ⟨le_rfl, zero_le_one⟩]
      rw [ht_eq0, sub_zero]; exact min_le_left 1 (a / c)
    · push Not at hca
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · rw [sub_zero]; exact min_le_left 1 (a / c)
      · have hderiv1_pos : 0 < lineLossDeriv a c 1 := by
          have heq1 : lineLossDeriv a c 1 = c * Real.exp (-c * lineEps a) *
              (lineBeta - 2 * lineEps a - (1 - lineBeta) * Real.exp (-c * (1 - lineEps a))) := by
            have hE : Real.exp (-c * (1 + (1 - 1) * lineBeta)) =
                Real.exp (-c * lineEps a) * Real.exp (-c * (1 - lineEps a)) := by
              rw [← Real.exp_add]; congr 1; ring
            unfold lineLossDeriv; rw [hE]; simp only [one_mul, sub_self, zero_mul, add_zero]; ring
          have hexp_lt1 := Real.exp_lt_one_iff.mpr (by nlinarith : -c * (1 - lineEps a) < 0)
          rw [heq1]; exact mul_pos (mul_pos hc (Real.exp_pos _)) (by nlinarith)
        have ht_lt1 : t < 1 := by
          by_contra hge1; have hteq1 : t = 1 := le_antisymm ht1 (not_lt.mp hge1); subst hteq1
          obtain ⟨δ, _, hδ⟩ := Metric.continuous_iff.mp (continuous_lineLossDeriv a c)
            1 (lineLossDeriv a c 1) hderiv1_pos
          let s₀ : ℝ := max 0 (1 - δ / 2)
          have hs₀_lt1 : s₀ < 1 := max_lt zero_lt_one (by linarith)
          obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope ℓ (lineLossDeriv a c) hs₀_lt1
            hℓ_cont.continuousOn fun u _ ↦ hℓ_deriv u
          have hξ_close : dist ξ 1 < δ := by
            rw [Real.dist_eq, abs_of_neg (by linarith [hξ.2])]
            linarith [hξ.1, le_max_right (0 : ℝ) (1 - δ / 2)]
          have hξ_pos : 0 < lineLossDeriv a c ξ := by
            have := hδ ξ hξ_close; rw [Real.dist_eq] at this; linarith [abs_sub_lt_iff.mp this]
          rw [hξ_eq] at hξ_pos
          linarith [(div_pos_iff_of_pos_right (sub_pos.mpr hs₀_lt1)).mp hξ_pos,
            hℓ_min s₀ ⟨le_max_left 0 _, hs₀_lt1.le⟩]
        have hloc : IsLocalMin ℓ t := Filter.eventually_of_mem
          (isOpen_Ioo.mem_nhds ⟨ht_pos, ht_lt1⟩) fun u hu ↦ hℓ_min u ⟨hu.1.le, hu.2.le⟩
        have hderiv_t := hloc.hasDerivAt_eq_zero (hℓ_deriv t)
        let z : ℝ := Real.exp (-c * t * (1 - lineEps a))
        have hct : 0 ≤ c * t := mul_nonneg hc.le ht0
        have hz_le1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hfact : lineLossDeriv a c t = c * Real.exp (-c * (t * lineEps a)) *
            ((lineBeta - lineEps a - (1 - lineBeta) * z) *
              Real.exp (-c * (1 - t) * lineBeta) - lineEps a) := by
          have hE1 : Real.exp (-c * (t * lineEps a + (1 - t) * lineBeta)) =
              Real.exp (-c * (t * lineEps a)) * Real.exp (-c * (1 - t) * lineBeta) := by
            rw [← Real.exp_add]; congr 1; ring
          have hE2 : Real.exp (-c * (t + (1 - t) * lineBeta)) =
              Real.exp (-c * (t * lineEps a)) * z * Real.exp (-c * (1 - t) * lineBeta) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          unfold lineLossDeriv; rw [hE1, hE2]; ring
        rw [hfact, mul_eq_zero] at hderiv_t
        rcases hderiv_t with hcz | hzero_eq
        · exact absurd hcz (ne_of_gt (mul_pos hc (Real.exp_pos _)))
        · have hle_exp : Real.exp (-c * (1 - t) * lineBeta) ≤ Real.exp (-a * lineBeta) := by
            refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 2 * lineBeta - 1 - lineEps a)
            calc (2 * lineBeta - 1 - lineEps a) * Real.exp (-c * (1 - t) * lineBeta)
                ≤ (lineBeta - lineEps a - (1 - lineBeta) * z) *
                    Real.exp (-c * (1 - t) * lineBeta) :=
                  mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
              _ = lineEps a := by linarith
              _ = (2 * lineBeta - 1 - lineEps a) * Real.exp (-a * lineBeta) :=
                  (lineEps_eq_exp a).symm
          have harg_cmp := Real.exp_le_exp.mp hle_exp
          exact le_trans (min_le_right 1 (a / c)) ((div_le_iff₀ hc).mpr (by nlinarith))
  have hdist_single :
      (1 / 3 : ℝ) * min 1 (a / c) ≤ Multiobjective.lexDistort {k} xStar (lineXSeg k a t) := by
    have hle := (Multiobjective.lexDistort_le_iff (Multiobjective.lexDistort_nonneg {k} xStar
      (lineXSeg k a t))).mp le_rfl k (Set.mem_singleton k)
    linarith
  exact ⟨hdist_single, Multiobjective.lexDistort_mono (Set.subset_univ _) xStar _⟩

end LineSegmentLowerBound

end Papers.arxiv_2405_01387
