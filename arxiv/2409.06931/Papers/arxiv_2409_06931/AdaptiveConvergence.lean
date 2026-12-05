module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Braun, Jannis Halbey, Sebastian
   Pokutta, Zev Woodstock, "Flexible block-iterative analysis for the Frank-Wolfe algorithm",
   arXiv:2409.06931 (v3), https://arxiv.org/abs/2409.06931. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Optimization.FirstOrder.HuberRecurrence
public import Papers.arxiv_2409_06931.AdaptiveProgress

/-!
# Adaptive Block-Coordinate Frank–Wolfe Convergence, Complexity, and Coincidence

Function/gradient evaluation complexity, cycle threshold bounds, sharp three-regime primal gap
convergence rates, a genuine-carrier counterexample at the transition cycle `n = n₀ + 1`, oracle
complexity without intra-cycle coordinate reactivation across both `0`-indexed and `1`-indexed
cycle conventions, and exact trajectory coincidence with short-step BCFW when `M₀ = L` and
`η = 1`. All results are proved under standard Lean axioms.

## Main declarations

* `adaptiveCycleThreshold`, `adaptiveEvalCount_le`, `adaptiveEvalCount_le_toNat`: cycle threshold
  `n₀` and `(f, ∇f)` evaluation complexity bounds.
* `adaptiveIter_primalGap_le_pow_succ_of_lt_cycleThreshold`,
  `adaptiveIter_primalGap_le_of_lt_cycleThreshold`,
  `adaptiveIter_primalGap_le_at_succ_cycleThreshold`,
  `adaptiveIter_primalGap_le_of_gt_succ_cycleThreshold`, `adaptiveIter_primalGap_rate`,
  `counterexample_adaptive_cv_rate_at_succ_n0`: three-regime primal gap convergence rate and
  transition-cycle counterexample.
* `exists_adaptiveIter_complexity_of_disjoint`, `exists_adaptiveIter_complexity_of_disjoint_Icc`,
  `exists_adaptiveIter_complexity_of_disjoint_shifted`, `adaptiveTrials_one_eq_zero`,
  `adaptiveSmooth_one_eq`, `adaptiveIter_eq_shortStepBCFWIter`, `adaptiveEvalCount_one_eq`:
  complexity without coordinate reactivation and short-step trajectory coincidence.

## Source correspondence

Section 2.1 (`\label{sec:flex3}`, `lines 1488–1632`) and the proof of Corollary 2.2
(`\label{c:sc}`, `lines 1713–1726`) of Gábor Braun, Jannis Halbey, Sebastian Pokutta, and Zev
Woodstock, *Flexible block-iterative analysis for the Frank-Wolfe algorithm*, `arXiv:2409.06931v3`
(`block-arxiv3.tex`): Theorem 2.2 (`\label{t:flex}`,
`\eqref{e:cv-rate}`), Corollary 2.1 (`lines 1607–1624`), and Corollary 2.2.
-/

public section
noncomputable section
open Filter Metric Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2409_06931

/-! ### Cycle threshold and evaluation complexity -/

section CycleThreshold
/-- Cycle threshold `n₀` separating geometric pre-threshold decay from `O(K / n)` convergence. -/
def adaptiveCycleThreshold (K : ℕ) (η τ L M₀ : ℝ) : ℕ :=
  if η = 1 then 0 else (⌈Real.log (τ * L / (η * M₀)) / ((K : ℝ) * Real.log η)⌉).toNat
/-- Defining formula for `adaptiveCycleThreshold`. -/
theorem adaptiveCycleThreshold_def (K : ℕ) (η τ L M₀ : ℝ) : adaptiveCycleThreshold K η τ L M₀ =
    if η = 1 then 0 else (⌈Real.log (τ * L / (η * M₀)) / ((K : ℝ) * Real.log η)⌉).toNat := by rfl
/-- When `η = 1`, `adaptiveCycleThreshold` vanishes. -/
@[simp, grind =] theorem adaptiveCycleThreshold_one (K : ℕ) (τ L M₀ : ℝ) :
    adaptiveCycleThreshold K 1 τ L M₀ = 0 := by simp [adaptiveCycleThreshold_def]
/-- Upper bound `η ^ (n₀ * K + 1) * M₀ ≤ τ * L` at `n₀ = adaptiveCycleThreshold K η τ L M₀`. -/
theorem pow_adaptiveCycleThreshold_mul_le {K : ℕ} {η τ L M₀ : ℝ} (hK : 0 < K) (hη : 0 < η)
    (hη1 : η ≤ 1) (hτL : 0 < τ * L) (hM₀ : 0 < M₀) (h1 : η = 1 → M₀ ≤ τ * L) :
    η ^ (adaptiveCycleThreshold K η τ L M₀ * K + 1) * M₀ ≤ τ * L := by
  rcases eq_or_lt_of_le hη1 with rfl | hlt
  · simpa using h1 rfl
  · set n₀ := adaptiveCycleThreshold K η τ L M₀
    have hn₀_eq : n₀ = (⌈Real.log (τ * L / (η * M₀)) / ((K : ℝ) * Real.log η)⌉).toNat := by
      simp [n₀, adaptiveCycleThreshold_def, hlt.ne]
    have hden_neg : (K : ℝ) * Real.log η < 0 :=
      mul_neg_of_pos_of_neg (Nat.cast_pos.2 hK) (Real.log_neg hη hlt)
    have hceil_le : Real.log (τ * L / (η * M₀)) / ((K : ℝ) * Real.log η) ≤ (n₀ : ℝ) := by
      refine (Int.le_ceil _).trans ?_
      have hz : ⌈Real.log (τ * L / (η * M₀)) / ((K : ℝ) * Real.log η)⌉ ≤ (n₀ : ℤ) := by
        rw [hn₀_eq, Int.toNat_eq_max]; exact le_max_left _ 0
      exact_mod_cast hz
    have hmul_le : (n₀ : ℝ) * ((K : ℝ) * Real.log η) ≤ Real.log (τ * L / (η * M₀)) := by
      have h2 := mul_le_mul_of_nonpos_right hceil_le hden_neg.le
      rwa [div_mul_cancel₀ _ hden_neg.ne] at h2
    have hpow_le : η ^ (n₀ * K) ≤ τ * L / (η * M₀) :=
      (Real.log_le_log_iff (pow_pos hη _) (div_pos hτL (mul_pos hη hM₀))).1
        (by simpa [Real.log_pow, mul_assoc] using hmul_le)
    have hprod := (le_div_iff₀ (mul_pos hη hM₀)).1 hpow_le
    rwa [show η ^ (n₀ * K) * (η * M₀) = η ^ (n₀ * K + 1) * M₀ by rw [pow_succ]; ring] at hprod
/-- Key strict lower bound `τ * L < η ^ (p * K + 1) * M₀` for every cycle `p < n₀`. -/
theorem lt_pow_mul_of_lt_adaptiveCycleThreshold {K p : ℕ} {η τ L M₀ : ℝ} (hK : 0 < K)
    (hη : 0 < η) (hη1 : η ≤ 1) (hτL : 0 < τ * L) (hM₀ : 0 < M₀)
    (hp : p < adaptiveCycleThreshold K η τ L M₀) : τ * L < η ^ (p * K + 1) * M₀ := by
  have hne : η ≠ 1 := fun h1 ↦ by simp [h1] at hp
  have hlt : η < 1 := lt_of_le_of_ne hη1 hne
  rw [adaptiveCycleThreshold_def, ite_eq_right_iff.mpr fun h ↦ (hne h).elim] at hp
  set z := ⌈Real.log (τ * L / (η * M₀)) / ((K : ℝ) * Real.log η)⌉
  have hz_pos : 0 < z := by by_contra! hle; rw [Int.toNat_of_nonpos hle] at hp; omega
  have hpZ : (p : ℤ) < z := by have := Int.toNat_of_nonneg hz_pos.le; omega
  have hpR : (p : ℝ) < Real.log (τ * L / (η * M₀)) / ((K : ℝ) * Real.log η) := Int.lt_ceil.1 hpZ
  have hden_neg : (K : ℝ) * Real.log η < 0 :=
    mul_neg_of_pos_of_neg (Nat.cast_pos.2 hK) (Real.log_neg hη hlt)
  have hmul_lt : Real.log (τ * L / (η * M₀)) < (p : ℝ) * ((K : ℝ) * Real.log η) := by
    have h1 := mul_lt_mul_of_neg_right hpR hden_neg
    rwa [div_mul_cancel₀ _ hden_neg.ne] at h1
  have hpow_gt : τ * L / (η * M₀) < η ^ (p * K) :=
    (Real.log_lt_log_iff (div_pos hτL (mul_pos hη hM₀)) (pow_pos hη _)).1
      (by simpa [Real.log_pow, mul_assoc] using hmul_lt)
  have hprod := (div_lt_iff₀ (mul_pos hη hM₀)).1 hpow_gt
  rwa [show η ^ (p * K) * (η * M₀) = η ^ (p * K + 1) * M₀ by rw [pow_succ]; ring] at hprod
end CycleThreshold

/-! ### Three-regime primal gap convergence rates -/

section ConvergenceRates
variable {I : Type*} [Fintype I] {H : I → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- **Function and gradient evaluation bound** in `ℤ` for the first `t` adaptive BCFW steps. -/
theorem adaptiveEvalCount_le {L η τ M₀ : ℝ} (hL : 0 < L) {f : PiLp 2 H → ℝ}
    {g : PiLp 2 H → PiLp 2 H} (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I)
    (hf : ConvexOn ℝ univ f) (hg : HasGrad f g) (hsm : IsSmoothOn L f g univ)
    (hη : 0 < η) (hη1 : η ≤ 1) (hτ : 1 < τ) (hM₀ : 0 < M₀) (x₀ : PiLp 2 H) (t : ℕ) :
    (adaptiveEvalCount f g lmo blocks η τ x₀ M₀ t : ℤ) ≤
      (t + 1 : ℤ) + max 0 ⌈Real.log (η ^ (-(t : ℤ)) * L / M₀) / Real.log τ⌉ := by
  set j := adaptiveTrials f g lmo blocks η τ x₀ M₀
  set J_t := ∑ s ∈ Finset.range t, j s
  suffices hJ : (J_t : ℤ) ≤ max 0 ⌈Real.log (η ^ (-(t : ℤ)) * L / M₀) / Real.log τ⌉ by
    rw [adaptiveEvalCount_def]; change ((t + 1 + J_t : ℕ) : ℤ) ≤ _; omega
  rcases Nat.eq_zero_or_pos J_t with hJ0 | hJ_pos
  · rw [hJ0]; exact le_max_left 0 _
  · let S := (Finset.range t).filter (fun s ↦ 1 ≤ j s)
    have hS_ne : S.Nonempty := by
      by_contra hS_emp; rw [Finset.not_nonempty_iff_eq_empty] at hS_emp
      exact hJ_pos.ne' (Finset.sum_eq_zero fun s hs ↦ by
        by_contra hne
        have hmem : s ∈ S := Finset.mem_filter.2 ⟨hs, Nat.one_le_iff_ne_zero.2 hne⟩
        rw [hS_emp] at hmem; exact Finset.notMem_empty s hmem)
    set sStar := S.max' hS_ne
    have hsStar_mem : sStar ∈ S := Finset.max'_mem S hS_ne
    have hsStar_lt : sStar < t := Finset.mem_range.1 (Finset.mem_filter.1 hsStar_mem).1
    have hM_sStar : adaptiveSmooth f g lmo blocks η τ x₀ M₀ (sStar + 1) < τ * L :=
      adaptiveSmooth_succ_lt_of_trials_pos hL lmo blocks hf hg hsm hη hτ hM₀ x₀
        (Finset.mem_filter.1 hsStar_mem).2
    have hzero_after : ∀ s, sStar < s → s < t → j s = 0 := fun s hgt hlt ↦ by
      by_contra hne
      exact absurd (Finset.le_max' S s
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, Nat.one_le_iff_ne_zero.2 hne⟩))
        (not_le.2 hgt)
    have hM_mono : ∀ d, sStar + 1 + d ≤ t →
        adaptiveSmooth f g lmo blocks η τ x₀ M₀ (sStar + 1 + d) ≤
          adaptiveSmooth f g lmo blocks η τ x₀ M₀ (sStar + 1) := fun d hd ↦ by
      induction d with
      | zero => simp
      | succ k ih =>
        have hzero : j (sStar + 1 + k) = 0 := hzero_after _ (by omega) (by omega)
        have hpos := adaptiveSmooth_pos f g lmo blocks hη (zero_lt_one.trans hτ) x₀ hM₀
          (sStar + 1 + k)
        rw [show sStar + 1 + (k + 1) = (sStar + 1 + k) + 1 by omega, adaptiveSmooth_succ,
          show adaptiveTrials f g lmo blocks η τ x₀ M₀ (sStar + 1 + k) = j (sStar + 1 + k)
            from rfl, hzero, adaptiveCandSmooth_zero]
        exact (mul_le_of_le_one_left hpos.le hη1).trans (ih (by omega))
    have hMt_lt : adaptiveSmooth f g lmo blocks η τ x₀ M₀ t < τ * L := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hsStar_lt)
      rw [hd]; exact (hM_mono d (by omega)).trans_lt hM_sStar
    rw [adaptiveSmooth_eq_mul_pow, show (∑ s ∈ Finset.range t,
      adaptiveTrials f g lmo blocks η τ x₀ M₀ s) = J_t from rfl,
      show τ ^ J_t = τ * τ ^ (J_t - 1) by
        conv_lhs => rw [show J_t = (J_t - 1) + 1 by omega, pow_succ']] at hMt_lt
    have hτ_pos : 0 < τ := zero_lt_one.trans hτ
    have hηt_pos : 0 < η ^ t := pow_pos hη t
    have hpow_lt : τ ^ (J_t - 1) < η ^ (-(t : ℤ)) * L / M₀ := by
      rw [show η ^ (-(t : ℤ)) * L / M₀ = L / (η ^ t * M₀) by
        rw [zpow_neg, zpow_natCast]; field_simp [hηt_pos.ne', hM₀.ne'],
        lt_div_iff₀ (mul_pos hηt_pos hM₀)]
      nlinarith
    have hdiv_lt : ((J_t - 1 : ℕ) : ℝ) < Real.log (η ^ (-(t : ℤ)) * L / M₀) / Real.log τ :=
      (lt_div_iff₀ (Real.log_pos hτ)).2
        (by simpa [Real.log_pow] using Real.log_lt_log (pow_pos hτ_pos _) hpow_lt)
    have hceil_lt : ((J_t - 1 : ℕ) : ℤ) < ⌈Real.log (η ^ (-(t : ℤ)) * L / M₀) / Real.log τ⌉ :=
      Int.lt_ceil.2 (by exact_mod_cast hdiv_lt)
    exact (by omega : (J_t : ℤ) ≤ ⌈Real.log (η ^ (-(t : ℤ)) * L / M₀) / Real.log τ⌉).trans
      (le_max_right 0 _)
/-- Natural-number formulation of the `(f, ∇f)` evaluation bound via `Int.toNat`. -/
theorem adaptiveEvalCount_le_toNat {L η τ M₀ : ℝ} (hL : 0 < L) {f : PiLp 2 H → ℝ}
    {g : PiLp 2 H → PiLp 2 H} (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I)
    (hf : ConvexOn ℝ univ f) (hg : HasGrad f g) (hsm : IsSmoothOn L f g univ)
    (hη : 0 < η) (hη1 : η ≤ 1) (hτ : 1 < τ) (hM₀ : 0 < M₀) (x₀ : PiLp 2 H) (t : ℕ) :
    adaptiveEvalCount f g lmo blocks η τ x₀ M₀ t ≤
      t + 1 + (⌈Real.log (η ^ (-(t : ℤ)) * L / M₀) / Real.log τ⌉).toNat := by
  have hZ := adaptiveEvalCount_le hL lmo blocks hf hg hsm hη hη1 hτ hM₀ x₀ t
  zify; rwa [Int.toNat_eq_max, max_comm]

omit [∀ i, InnerProductSpace ℝ (H i)] in
private lemma eq_of_fullDiam_eq_zero {C : ∀ i, Set (H i)} (hD0 : fullDiam C = 0)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) {u v : PiLp 2 H} (hu : u ∈ prodSet C)
    (hv : v ∈ prodSet C) : u = v :=
  sub_eq_zero.1 (norm_le_zero_iff.1 ((norm_sub_le_fullDiam hC_bdd hu hv).trans hD0.le))
private lemma extraGap_eq_zero_of_fullDiam_eq_zero {C : ∀ i, Set (H i)} (hD0 : fullDiam C = 0)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (g : PiLp 2 H → PiLp 2 H)
    (blocks : ℕ → Finset I) (K : ℕ) {x : ℕ → PiLp 2 H} (hx : ∀ s, x s ∈ prodSet C) (t : ℕ) :
    extraGap C g blocks K x t = 0 := by
  classical rw [extraGap_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hC_ne : ∀ i, (C i).Nonempty := fun i ↦ ⟨x 0 i, mem_prodSet_iff.1 (hx 0) i⟩
  refine le_antisymm ?_ (partialFWGap_nonneg (fun i _ ↦ hC_bdd i) g (hx (t + k)))
  refine (partialFWGap_le_iff (fun i _ ↦ hC_ne i) (fun i _ ↦ hC_bdd i) g _).2 fun v hv ↦ ?_
  have hdist := norm_sub_le_fullDiam_of_mem_partialProdSet hC_ne hC_bdd
    (blockProj_mem_partialProdSet _ (hx (t + k))) hv
  rw [hD0] at hdist; rw [norm_le_zero_iff.1 hdist, inner_zero_right]

/-- **Pre-threshold primal gap bound (`p < n ≤ n₀`, sharpened `η ^ (p * K + 1)` form)**. -/
theorem adaptiveIter_primalGap_le_pow_succ_of_lt_cycleThreshold {C : ∀ i, Set (H i)}
    {L η τ M₀ : ℝ} (hL : 0 < L) {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    {lmo : ∀ i, H i → H i} {blocks : ℕ → Finset I} {K : ℕ} (hbi : IsBlockIterative K blocks)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (hC_conv : ∀ i, Convex ℝ (C i))
    (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) (hf : ConvexOn ℝ univ f) (hg : HasGrad f g)
    (hsm : IsSmoothOn L f g univ) (hη : 0 < η) (hη1 : η ≤ 1) (hτ : 1 < τ) (hM₀ : 0 < M₀)
    (h1 : η = 1 → M₀ ≤ τ * L) {x₀ xStar : PiLp 2 H} (hx₀ : x₀ ∈ prodSet C)
    (hxStar : xStar ∈ prodSet C) (hmin : IsMinOn f (prodSet C) xStar) {p n : ℕ} (hpn : p < n)
    (hn : n ≤ adaptiveCycleThreshold K η τ L M₀) :
    f (adaptiveIter f g lmo blocks η τ x₀ M₀ (n * K)) - f xStar ≤
      (K : ℝ) * η ^ (p * K + 1) * M₀ * fullDiam C ^ 2 / 2 -
        extraGap C g blocks K (adaptiveIter f g lmo blocks η τ x₀ M₀) (p * K) := by
  set x := adaptiveIter f g lmo blocks η τ x₀ M₀; have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  have hx_mem : ∀ s, x s ∈ prodSet C :=
    adaptiveIter_mem_prodSet f g blocks hC_conv hlmo hη hτ_pos hM₀ hx₀
  have hex := (exists_pow_mul_le_iff hη1 (mul_pos hτ_pos hL) hM₀).2 h1
  rcases eq_or_lt_of_le (fullDiam_nonneg C) with hD0 | hD_pos
  · rw [eq_of_fullDiam_eq_zero hD0.symm hC_bdd (hx_mem _) hxStar, sub_self, ← hD0,
      extraGap_eq_zero_of_fullDiam_eq_zero hD0.symm hC_bdd g blocks K hx_mem]; norm_num
  · have hpow_gt := lt_pow_mul_of_lt_adaptiveCycleThreshold hbi.pos hη hη1 (mul_pos hτ_pos hL)
      hM₀ (hpn.trans_le hn)
    have hMk_le : ∀ k ∈ Finset.Icc 1 K,
        adaptiveSmooth f g lmo blocks η τ x₀ M₀ (p * K + k) ≤ η ^ (p * K + 1) * M₀ := by
      intro k hk; have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
      by_cases hlt_t0 : p * K + k < adaptiveThreshold η τ L M₀
      · rw [(adaptiveSmooth_eq_and_gt_of_lt_adaptiveThreshold hL lmo blocks hf hg hsm hτ x₀
          hlt_t0).1]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hη.le hη1 (by omega)) hM₀.le
      · exact (adaptiveSmooth_le_of_adaptiveThreshold_le hL lmo blocks hf hg hsm hη hη1 hτ hM₀ x₀
          hex (not_lt.1 hlt_t0)).trans hpow_gt.le
    set b₁ := ∑ k ∈ Finset.Icc 1 K,
      adaptiveSmooth f g lmo blocks η τ x₀ M₀ (p * K + k) * fullDiam C ^ 2
    set b₂ := (K : ℝ) * η ^ (p * K + 1) * M₀ * fullDiam C ^ 2
    have hb₁_pos : 0 < b₁ := Finset.sum_pos
      (fun k _ ↦ mul_pos (adaptiveSmooth_pos f g lmo blocks hη hτ_pos x₀ hM₀ _)
        (sq_pos_of_pos hD_pos)) (Finset.nonempty_Icc.2 hbi.pos)
    have hb₁_le_b₂ : b₁ ≤ b₂ := (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
      (hMk_le k hk) (sq_nonneg _)).trans_eq
      (by rw [Finset.sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega, nsmul_eq_mul]; ring)
    have hrec := huberPerspective_le_sub_adaptiveIter hL hbi hC_bdd hC_conv hlmo hf hg hsm hη hτ
      hM₀ hx₀ hxStar hmin (p * K)
    rw [show p * K + K = (p + 1) * K by ring] at hrec
    have hstep : f (x ((p + 1) * K)) - f xStar ≤ b₂ / 2 - extraGap C g blocks K x (p * K) := by
      linarith [Optimization.sub_div_two_le_huberPerspective (hb₁_pos.trans_le hb₁_le_b₂)
        (f (x (p * K)) - f xStar + extraGap C g blocks K x (p * K)),
        (Optimization.huberPerspective_anti_right hb₁_pos hb₁_le_b₂).trans hrec]
    linarith [antitone_f_adaptiveIter hL blocks hC_conv hlmo hf hg hsm hη hτ hM₀ hx₀
      (Nat.mul_le_mul_right K (Nat.succ_le_of_lt hpn))]
/-- **Pre-threshold primal gap bound (`1 ≤ n ≤ n₀`)** as a minimum over `p ∈ Finset.range n`. -/
theorem adaptiveIter_primalGap_le_of_lt_cycleThreshold {C : ∀ i, Set (H i)} {L η τ M₀ : ℝ}
    (hL : 0 < L) {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} {lmo : ∀ i, H i → H i}
    {blocks : ℕ → Finset I} {K : ℕ} (hbi : IsBlockIterative K blocks)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (hC_conv : ∀ i, Convex ℝ (C i))
    (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) (hf : ConvexOn ℝ univ f) (hg : HasGrad f g)
    (hsm : IsSmoothOn L f g univ) (hη : 0 < η) (hη1 : η ≤ 1) (hτ : 1 < τ) (hM₀ : 0 < M₀)
    (h1 : η = 1 → M₀ ≤ τ * L) {x₀ xStar : PiLp 2 H} (hx₀ : x₀ ∈ prodSet C)
    (hxStar : xStar ∈ prodSet C) (hmin : IsMinOn f (prodSet C) xStar) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n ≤ adaptiveCycleThreshold K η τ L M₀) :
    f (adaptiveIter f g lmo blocks η τ x₀ M₀ (n * K)) - f xStar ≤
      (Finset.range n).inf' (Finset.nonempty_range_iff.2 (by omega)) fun p ↦
        (K : ℝ) * η ^ (p * K) * M₀ * fullDiam C ^ 2 / 2 -
          extraGap C g blocks K (adaptiveIter f g lmo blocks η τ x₀ M₀) (p * K) := by
  refine Finset.le_inf' _ _ fun p hp ↦ ?_
  have hsharp := adaptiveIter_primalGap_le_pow_succ_of_lt_cycleThreshold hL hbi hC_bdd hC_conv
    hlmo hf hg hsm hη hη1 hτ hM₀ h1 hx₀ hxStar hmin (Finset.mem_range.1 hp) hn
  have hpow : η ^ (p * K + 1) ≤ η ^ (p * K) := pow_le_pow_of_le_one hη.le hη1 (Nat.le_succ _)
  have hmul : (K : ℝ) * η ^ (p * K + 1) * M₀ * fullDiam C ^ 2 ≤
      (K : ℝ) * η ^ (p * K) * M₀ * fullDiam C ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg K))
      (mul_nonneg hM₀.le (sq_nonneg (fullDiam C)))]
  linarith

private lemma huberPerspective_postThreshold_adaptive {C : ∀ i, Set (H i)} {L η τ M₀ : ℝ}
    (hL : 0 < L) {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} {lmo : ∀ i, H i → H i}
    {blocks : ℕ → Finset I} {K : ℕ} (hbi : IsBlockIterative K blocks)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (hC_conv : ∀ i, Convex ℝ (C i))
    (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) (hf : ConvexOn ℝ univ f) (hg : HasGrad f g)
    (hsm : IsSmoothOn L f g univ) (hη : 0 < η) (hη1 : η ≤ 1) (hτ : 1 < τ) (hM₀ : 0 < M₀)
    (h1 : η = 1 → M₀ ≤ τ * L) {x₀ xStar : PiLp 2 H} (hx₀ : x₀ ∈ prodSet C)
    (hxStar : xStar ∈ prodSet C) (hmin : IsMinOn f (prodSet C) xStar) (hD_pos : 0 < fullDiam C)
    (m : ℕ) :
    let n₀ := adaptiveCycleThreshold K η τ L M₀
    let x := adaptiveIter f g lmo blocks η τ x₀ M₀
    Optimization.huberPerspective
        (f (x ((n₀ + m) * K)) - f xStar + extraGap C g blocks K x ((n₀ + m) * K))
        ((K : ℝ) * τ * L * fullDiam C ^ 2) ≤
      (f (x ((n₀ + m) * K)) - f xStar) - (f (x ((n₀ + (m + 1)) * K)) - f xStar) := by
  intro n₀ x; have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  have hex := (exists_pow_mul_le_iff hη1 (mul_pos hτ_pos hL) hM₀).2 h1
  have ht₀_le : adaptiveThreshold η τ L M₀ ≤ n₀ * K + 1 := adaptiveThreshold_le_of_pow_mul_le
    (pow_adaptiveCycleThreshold_mul_le hbi.pos hη hη1 (mul_pos hτ_pos hL) hM₀ h1)
  have hMk_le : ∀ k ∈ Finset.Icc 1 K,
      adaptiveSmooth f g lmo blocks η τ x₀ M₀ ((n₀ + m) * K + k) ≤ τ * L := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    exact adaptiveSmooth_le_of_adaptiveThreshold_le hL lmo blocks hf hg hsm hη hη1 hτ hM₀ x₀ hex
      (ht₀_le.trans (by nlinarith))
  set b₁ := ∑ k ∈ Finset.Icc 1 K,
    adaptiveSmooth f g lmo blocks η τ x₀ M₀ ((n₀ + m) * K + k) * fullDiam C ^ 2
  have hb₁_pos : 0 < b₁ := Finset.sum_pos
    (fun k _ ↦ mul_pos (adaptiveSmooth_pos f g lmo blocks hη hτ_pos x₀ hM₀ _)
      (sq_pos_of_pos hD_pos)) (Finset.nonempty_Icc.2 hbi.pos)
  have hb₁_le : b₁ ≤ (K : ℝ) * τ * L * fullDiam C ^ 2 := (Finset.sum_le_sum fun k hk ↦
    mul_le_mul_of_nonneg_right (hMk_le k hk) (sq_nonneg _)).trans_eq
    (by rw [Finset.sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega, nsmul_eq_mul]; ring)
  have hrec := huberPerspective_le_sub_adaptiveIter hL hbi hC_bdd hC_conv hlmo hf hg hsm hη hτ
    hM₀ hx₀ hxStar hmin ((n₀ + m) * K)
  rw [show (n₀ + m) * K + K = (n₀ + (m + 1)) * K by ring] at hrec
  linarith [(Optimization.huberPerspective_anti_right hb₁_pos hb₁_le).trans hrec]
/-- **Transition-cycle primal gap bound (`n = n₀ + 1`)**. -/
theorem adaptiveIter_primalGap_le_at_succ_cycleThreshold {C : ∀ i, Set (H i)} {L η τ M₀ : ℝ}
    (hL : 0 < L) {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} {lmo : ∀ i, H i → H i}
    {blocks : ℕ → Finset I} {K : ℕ} (hbi : IsBlockIterative K blocks)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (hC_conv : ∀ i, Convex ℝ (C i))
    (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) (hf : ConvexOn ℝ univ f) (hg : HasGrad f g)
    (hsm : IsSmoothOn L f g univ) (hη : 0 < η) (hη1 : η ≤ 1) (hτ : 1 < τ) (hM₀ : 0 < M₀)
    (h1 : η = 1 → M₀ ≤ τ * L) {x₀ xStar : PiLp 2 H} (hx₀ : x₀ ∈ prodSet C)
    (hxStar : xStar ∈ prodSet C) (hmin : IsMinOn f (prodSet C) xStar) :
    let n₀ := adaptiveCycleThreshold K η τ L M₀
    f (adaptiveIter f g lmo blocks η τ x₀ M₀ ((n₀ + 1) * K)) - f xStar ≤
      (K : ℝ) * τ * L * fullDiam C ^ 2 / 2 -
        extraGap C g blocks K (adaptiveIter f g lmo blocks η τ x₀ M₀) (n₀ * K) := by
  intro n₀; set x := adaptiveIter f g lmo blocks η τ x₀ M₀
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ; have hx_mem : ∀ s, x s ∈ prodSet C :=
    adaptiveIter_mem_prodSet f g blocks hC_conv hlmo hη hτ_pos hM₀ hx₀
  rcases eq_or_lt_of_le (fullDiam_nonneg C) with hD0 | hD_pos
  · rw [eq_of_fullDiam_eq_zero hD0.symm hC_bdd (hx_mem _) hxStar, sub_self, ← hD0,
      extraGap_eq_zero_of_fullDiam_eq_zero hD0.symm hC_bdd g blocks K hx_mem]; norm_num
  · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hbi.pos
    exact Optimization.apply_one_le_of_huberPerspective_le_sub
      (h := fun m ↦ f (x ((n₀ + m) * K)) - f xStar)
      (a := fun m ↦ extraGap C g blocks K x ((n₀ + m) * K)) (by positivity)
      (huberPerspective_postThreshold_adaptive hL hbi hC_bdd hC_conv hlmo hf hg hsm hη hη1 hτ hM₀
        h1 hx₀ hxStar hmin hD_pos)
/-- **Post-threshold `O(K / n)` primal gap bound (`n > n₀ + 1`)** accumulating extra-gap gains. -/
theorem adaptiveIter_primalGap_le_of_gt_succ_cycleThreshold {C : ∀ i, Set (H i)} {L η τ M₀ : ℝ}
    (hL : 0 < L) {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} {lmo : ∀ i, H i → H i}
    {blocks : ℕ → Finset I} {K : ℕ} (hbi : IsBlockIterative K blocks)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (hC_conv : ∀ i, Convex ℝ (C i))
    (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) (hf : ConvexOn ℝ univ f) (hg : HasGrad f g)
    (hsm : IsSmoothOn L f g univ) (hη : 0 < η) (hη1 : η ≤ 1) (hτ : 1 < τ) (hM₀ : 0 < M₀)
    (h1 : η = 1 → M₀ ≤ τ * L) {x₀ xStar : PiLp 2 H} (hx₀ : x₀ ∈ prodSet C)
    (hxStar : xStar ∈ prodSet C) (hmin : IsMinOn f (prodSet C) xStar) {n : ℕ}
    (hn : adaptiveCycleThreshold K η τ L M₀ + 1 < n) :
    let n₀ := adaptiveCycleThreshold K η τ L M₀
    let x := adaptiveIter f g lmo blocks η τ x₀ M₀
    let H₀ := f (x n₀) - f xStar
    f (x (n * K)) - f xStar ≤
      2 * (K : ℝ) * τ * L * fullDiam C ^ 2 /
        (((n : ℝ) - (n₀ : ℝ)) + ∑ p ∈ Finset.Icc n₀ n,
          (2 * extraGap C g blocks K x (p * K) / H₀ +
            (extraGap C g blocks K x (p * K) / H₀) ^ 2)) := by
  intro n₀ x H₀; have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  have hx_mem : ∀ s, x s ∈ prodSet C :=
    adaptiveIter_mem_prodSet f g blocks hC_conv hlmo hη hτ_pos hM₀ hx₀
  rcases eq_or_lt_of_le (fullDiam_nonneg C) with hD0 | hD_pos
  · rw [eq_of_fullDiam_eq_zero hD0.symm hC_bdd (hx_mem _) hxStar, sub_self, ← hD0]; simp
  · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hbi.pos
    let h : ℕ → ℝ := fun m ↦ f (x ((n₀ + m) * K)) - f xStar
    let a : ℕ → ℝ := fun m ↦ extraGap C g blocks K x ((n₀ + m) * K)
    have hh_nn : ∀ m, 0 ≤ h m := fun m ↦ sub_nonneg.2 (isMinOn_iff.1 hmin _ (hx_mem _))
    have ha_nn : ∀ m, 0 ≤ a m := fun m ↦ extraGap_nonneg hC_bdd fun k _ ↦ hx_mem _
    have hh0_le : h 0 ≤ H₀ := sub_le_sub_right
      (antitone_f_adaptiveIter hL blocks hC_conv hlmo hf hg hsm hη hτ hM₀ hx₀
        (by simpa using Nat.le_mul_of_pos_right n₀ hbi.pos)) (f xStar)
    have hbound := Optimization.apply_le_of_huberPerspective_le_sub_Icc_zero hh_nn ha_nn
      (by positivity) (huberPerspective_postThreshold_adaptive hL hbi hC_bdd hC_conv hlmo hf hg
        hsm hη hη1 hτ hM₀ h1 hx₀ hxStar hmin hD_pos) hh0_le (t := n - n₀) (by omega)
    have hn_eq : (n₀ + (n - n₀)) * K = n * K := by congr 1; omega
    have hcast_sub : ((n - n₀ : ℕ) : ℝ) = (n : ℝ) - (n₀ : ℝ) := Nat.cast_sub (by omega)
    have hsum_eq : ∑ k ∈ Finset.Icc 0 (n - n₀), (2 * a k / H₀ + (a k / H₀) ^ 2) =
        ∑ p ∈ Finset.Icc n₀ n,
          (2 * extraGap C g blocks K x (p * K) / H₀ +
            (extraGap C g blocks K x (p * K) / H₀) ^ 2) :=
      Finset.sum_bij (fun k _ ↦ n₀ + k)
        (fun k hk ↦ Finset.mem_Icc.2 ⟨by omega, by have := (Finset.mem_Icc.1 hk).2; omega⟩)
        (by intros; omega)
        (fun p hp ↦ ⟨p - n₀, Finset.mem_Icc.2 ⟨by omega,
          by have := (Finset.mem_Icc.1 hp).2; omega⟩, by have := (Finset.mem_Icc.1 hp).1; omega⟩)
        fun _ _ ↦ rfl
    change h (n - n₀) ≤ _ at hbound
    simpa [h, hn_eq, hcast_sub, hsum_eq, mul_assoc] using hbound
/-- **Unified three-regime primal gap convergence rate** for adaptive BCFW across all `n ≥ 1`. -/
theorem adaptiveIter_primalGap_rate {C : ∀ i, Set (H i)} {L η τ M₀ : ℝ} (hL : 0 < L)
    {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} {lmo : ∀ i, H i → H i}
    {blocks : ℕ → Finset I} {K : ℕ} (hbi : IsBlockIterative K blocks)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (hC_conv : ∀ i, Convex ℝ (C i))
    (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) (hf : ConvexOn ℝ univ f) (hg : HasGrad f g)
    (hsm : IsSmoothOn L f g univ) (hη : 0 < η) (hη1 : η ≤ 1) (hτ : 1 < τ) (hM₀ : 0 < M₀)
    (h1 : η = 1 → M₀ ≤ τ * L) {x₀ xStar : PiLp 2 H} (hx₀ : x₀ ∈ prodSet C)
    (hxStar : xStar ∈ prodSet C) (hmin : IsMinOn f (prodSet C) xStar) {n : ℕ} (hn1 : 1 ≤ n) :
    let n₀ := adaptiveCycleThreshold K η τ L M₀
    let x := adaptiveIter f g lmo blocks η τ x₀ M₀
    let H₀ := f (x n₀) - f xStar
    f (x (n * K)) - f xStar ≤
      if hle : n ≤ n₀ then
        (Finset.range n).inf' (Finset.nonempty_range_iff.2 (by omega)) fun p ↦
          (K : ℝ) * η ^ (p * K) * M₀ * fullDiam C ^ 2 / 2 - extraGap C g blocks K x (p * K)
      else if n = n₀ + 1 then
        (K : ℝ) * τ * L * fullDiam C ^ 2 / 2 - extraGap C g blocks K x (n₀ * K)
      else
        2 * (K : ℝ) * τ * L * fullDiam C ^ 2 /
          (((n : ℝ) - (n₀ : ℝ)) + ∑ p ∈ Finset.Icc n₀ n,
            (2 * extraGap C g blocks K x (p * K) / H₀ +
              (extraGap C g blocks K x (p * K) / H₀) ^ 2)) := by
  intro n₀ x H₀; split_ifs with hle heq
  · exact adaptiveIter_primalGap_le_of_lt_cycleThreshold hL hbi hC_bdd hC_conv hlmo hf hg hsm hη
      hη1 hτ hM₀ h1 hx₀ hxStar hmin hn1 hle
  · subst heq
    exact adaptiveIter_primalGap_le_at_succ_cycleThreshold hL hbi hC_bdd hC_conv hlmo hf hg hsm hη
      hη1 hτ hM₀ h1 hx₀ hxStar hmin
  · exact adaptiveIter_primalGap_le_of_gt_succ_cycleThreshold hL hbi hC_bdd hC_conv hlmo hf hg hsm
      hη hη1 hτ hM₀ h1 hx₀ hxStar hmin (by omega)
end ConvergenceRates

/-! ### Counterexample, reactivation-free complexity, and short-step coincidence -/

section CounterexampleComplexityAndCoincidence

/-- **Genuine-carrier counterexample at `n = n₀ + 1`**: on `I = Fin 1`, `C = [-1, 1]` (`D = 2`),
`f x = 2 (x 0)^2` (`L = 4`, `xStar = 0`), `K = 1`, `M₀ = 1 / 10`, `η = 1 / 2`, `τ = 2`, `x₀ = 1`,
every hypothesis of the adaptive BCFW convergence theorem holds with `n₀ = 0`, yet
`f (x 1) - f xStar = 9 / 32` while `K * η ^ 0 * M₀ * D ^ 2 / 2 - A₀ = 1 / 5 < 9 / 32`. -/
theorem counterexample_adaptive_cv_rate_at_succ_n0 :
    let C : Fin 1 → Set ℝ := fun _ ↦ Icc (-1 : ℝ) 1
    let f : PiLp 2 (fun _ : Fin 1 ↦ ℝ) → ℝ := fun u ↦ 2 * (u 0) ^ 2
    let g : PiLp 2 (fun _ : Fin 1 ↦ ℝ) → PiLp 2 (fun _ : Fin 1 ↦ ℝ) :=
      fun u ↦ WithLp.toLp 2 fun _ ↦ 4 * u 0
    let lmo : ∀ _ : Fin 1, ℝ → ℝ := fun _ c ↦ if 0 ≤ c then -1 else 1
    let blocks := fullBlocks (I := Fin 1)
    let x₀ : PiLp 2 (fun _ : Fin 1 ↦ ℝ) := WithLp.toLp 2 fun _ ↦ 1
    let xStar : PiLp 2 (fun _ : Fin 1 ↦ ℝ) := 0
    let x := adaptiveIter f g lmo blocks (1 / 2) 2 x₀ (1 / 10)
    (∀ i, (C i).Nonempty ∧ IsCompact (C i) ∧ Convex ℝ (C i)) ∧
      (∀ i, IsCoordLMO (C i) (lmo i)) ∧ ConvexOn ℝ univ f ∧ HasGrad f g ∧ IsSmoothOn 4 f g univ ∧
      IsBlockIterative 1 blocks ∧ x₀ ∈ prodSet C ∧ xStar ∈ prodSet C ∧
      IsMinOn f (prodSet C) xStar ∧ adaptiveCycleThreshold 1 (1 / 2) 2 4 (1 / 10) = 0 ∧
      extraGap C g blocks 1 x 0 = 0 ∧ f (x 1) - f xStar = 9 / 32 ∧
      (1 : ℝ) * (1 / 2 : ℝ) ^ (0 * 1) * (1 / 10) * fullDiam C ^ 2 / 2 -
        extraGap C g blocks 1 x 0 = 1 / 5 ∧ (1 / 5 : ℝ) < f (x 1) - f xStar := by
  intro C f g lmo blocks x₀ xStar x
  have hinnR : ∀ a b : ℝ, ⟪a, b⟫ = a * b := fun a b ↦ by simp [mul_comm]
  have hC_props : ∀ i : Fin 1, (C i).Nonempty ∧ IsCompact (C i) ∧ Convex ℝ (C i) :=
    fun _ ↦ ⟨⟨0, by simp [C]⟩, isCompact_Icc, convex_Icc (-1) 1⟩
  have hlmo : ∀ i : Fin 1, IsCoordLMO (C i) (lmo i) := fun _ ↦ isCoordLMO_iff.2 fun c ↦ by
    refine ⟨by dsimp [C, lmo]; split_ifs <;> norm_num, fun v ⟨hv1, hv2⟩ ↦ ?_⟩
    dsimp [lmo]; split_ifs with hc <;> simp <;> nlinarith
  have hg : HasGrad f g := hasGrad_iff.2 fun u ↦ by
    let ev : PiLp 2 (fun _ : Fin 1 ↦ ℝ) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin 1 ↦ ℝ) 0
    have hmul : HasFDerivAt (fun w : PiLp 2 (fun _ : Fin 1 ↦ ℝ) ↦ w 0 * w 0)
        (u 0 • ev + u 0 • ev) u := ev.hasFDerivAt.mul ev.hasFDerivAt
    have hsq : HasFDerivAt f ((2 : ℝ) • (u 0 • ev + u 0 • ev)) u := by
      simpa [f, sq] using hmul.const_mul (2 : ℝ)
    refine hsq.congr_fderiv ?_; ext v; simp [ev, g, PiLp.inner_apply]; ring
  have hf_conv : ConvexOn ℝ univ f :=
    (convexOn_iff_inner_grad_le_sub convex_univ (hg.hasGradOn univ)).2 fun u _ v _ ↦ by
      simp only [f, g, PiLp.inner_apply, Fin.sum_univ_one, PiLp.sub_apply, hinnR]
      nlinarith [sq_nonneg (v 0 - u 0)]
  have hf_sm : IsSmoothOn 4 f g univ := isSmoothOn_iff.2 fun u _ v _ ↦ by
    simp only [f, g, PiLp.inner_apply, Fin.sum_univ_one, PiLp.sub_apply, hinnR,
      PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]; linarith
  have hx₀ : x₀ ∈ prodSet C := mem_prodSet_iff.2 fun _ ↦ by simp [x₀, C]
  have hxStar : xStar ∈ prodSet C := mem_prodSet_iff.2 fun _ ↦ by simp [xStar, C]
  have hmin : IsMinOn f (prodSet C) xStar := isMinOn_iff.2 fun v _ ↦ by
    change 2 * (0 : ℝ) ^ 2 ≤ 2 * (v 0) ^ 2; nlinarith [sq_nonneg (v 0)]
  have hn₀ : adaptiveCycleThreshold 1 (1 / 2) 2 4 (1 / 10) = 0 := by
    rw [adaptiveCycleThreshold_def, ite_eq_right_iff.mpr (by norm_num)]
    have hneg : Real.log (2 * 4 / ((1 / 2) * (1 / 10))) / ((1 : ℝ) * Real.log (1 / 2)) < 0 :=
      div_neg_of_pos_of_neg (Real.log_pos (by norm_num))
        (by rw [one_mul]; exact Real.log_neg (by norm_num) (by norm_num))
    exact Int.toNat_of_nonpos (Int.ceil_le.2 (by simpa using hneg.le))
  have hD_sq : fullDiam C ^ 2 = 4 := by
    rw [fullDiam_sq_eq_sum (fun i ↦ (hC_props i).1) (fun i ↦ (hC_props i).2.1.isBounded),
      Fin.sum_univ_one, show C 0 = Icc (-1 : ℝ) 1 from rfl, Real.diam_Icc (by norm_num)]; norm_num
  have hcand_eval : ∀ M : ℝ, 0 < M →
      (shortStepNext lmo g (blocks 0) M x₀) 0 = 1 - 2 * min 1 (2 / M) := fun M hM ↦ by
    have hgx₀ : g x₀ 0 = 4 := by simp [g, x₀]
    have hlmo₀ : lmo 0 (g x₀ 0) = -1 := by simp [lmo, hgx₀]
    have hne : x₀ 0 ≠ lmo 0 (g x₀ 0) := by rw [hlmo₀]; simp [x₀]; norm_num
    have hstep : coordShortStep lmo g M x₀ 0 = min 1 (2 / M) := by
      rw [coordShortStep_of_ne_inner lmo g M hne, hgx₀, show lmo 0 4 = -1 by simp [lmo]]
      simp only [x₀, hinnR, Real.norm_eq_abs]; congr 1; field_simp [hM.ne']; ring
    rw [shortStepNext_apply_of_mem lmo g (by simp [blocks] : (0 : Fin 1) ∈ blocks 0) M x₀,
      hstep, hlmo₀]; simp [x₀]; ring
  have hacc_iff : ∀ j : ℕ,
      AdaptiveAccepts f g x₀
        (shortStepNext lmo g (blocks 0) (adaptiveCandSmooth (1 / 2) 2 (1 / 10) j) x₀)
        (adaptiveCandSmooth (1 / 2) 2 (1 / 10) j) ↔ 7 ≤ j := fun j ↦ by
    set Mc := adaptiveCandSmooth (1 / 2) 2 (1 / 10) j
    have hMc_eq : Mc = (2 : ℝ) ^ j / 20 := by simp [Mc, adaptiveCandSmooth_def]; ring
    have hMc_pos : 0 < Mc := by rw [hMc_eq]; positivity
    set y := shortStepNext lmo g (blocks 0) Mc x₀
    have hy0 : y 0 = 1 - 2 * min 1 (2 / Mc) := hcand_eval Mc hMc_pos
    have hmin_pos : 0 < min 1 (2 / Mc) := lt_min zero_lt_one (div_pos two_pos hMc_pos)
    have hdiff_pos : 0 < (1 - y 0) ^ 2 := sq_pos_of_ne_zero (by linarith)
    have hlhs : ‖g x₀ - g y‖ ^ 2 / (2 * Mc) = (8 / Mc) * (1 - y 0) ^ 2 := by
      simp only [g, x₀, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, PiLp.sub_apply,
        Real.norm_eq_abs, sq_abs]; field_simp [hMc_pos.ne']; ring
    have hrhs : f x₀ - f y - ⟪g y, x₀ - y⟫ = 2 * (1 - y 0) ^ 2 := by
      simp only [f, g, x₀, PiLp.inner_apply, Fin.sum_univ_one, PiLp.sub_apply, hinnR]; ring
    rw [adaptiveAccepts_iff, hlhs, hrhs, mul_le_mul_iff_left₀ hdiff_pos, div_le_iff₀ hMc_pos,
      hMc_eq]
    refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
    · by_contra! hlt
      have hpow_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ 6 := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow_le; linarith
    · have hpow_ge : (2 : ℝ) ^ 7 ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hge
      norm_num at hpow_ge; linarith
  have htr0 : adaptiveTrials f g lmo blocks (1 / 2) 2 x₀ (1 / 10) 0 = 7 := by
    classical
    have hex : ∃ j : ℕ, AdaptiveAccepts f g x₀
        (shortStepNext lmo g (blocks 0) (adaptiveCandSmooth (1 / 2) 2 (1 / 10) j) x₀)
        (adaptiveCandSmooth (1 / 2) 2 (1 / 10) j) := ⟨7, (hacc_iff 7).2 le_rfl⟩
    rw [adaptiveTrials_def, adaptiveIter_zero, adaptiveSmooth_zero,
      adaptiveStepTrials_eq_find hex]
    exact (Nat.find_eq_iff hex).2 ⟨(hacc_iff 7).2 le_rfl, fun k hk ↦ not_le.2 hk ∘ (hacc_iff k).1⟩
  have hM1 : adaptiveSmooth f g lmo blocks (1 / 2) 2 x₀ (1 / 10) 1 = 32 / 5 := by
    rw [adaptiveSmooth_succ, adaptiveSmooth_zero, htr0, adaptiveCandSmooth_def]; norm_num
  have hx1_0 : (x 1) 0 = 3 / 8 := by
    change (adaptiveIter f g lmo blocks (1 / 2) 2 x₀ (1 / 10) (0 + 1)) 0 = 3 / 8
    rw [adaptiveIter_succ, adaptiveIter_zero, hM1, hcand_eval (32 / 5) (by norm_num),
      min_eq_right (by norm_num)]; norm_num
  have hfx1 : f (x 1) - f xStar = 9 / 32 := by simp [f, xStar, hx1_0]; norm_num
  have hA0 : extraGap C g blocks 1 x 0 = 0 := extraGap_one C g blocks x 0
  refine ⟨hC_props, hlmo, hf_conv, hg, hf_sm, isBlockIterative_one_fullBlocks, hx₀, hxStar,
    hmin, hn₀, hA0, hfx1, by rw [hD_sq, hA0]; norm_num, by rw [hfx1]; norm_num⟩

variable {I : Type*} [Fintype I] {H : I → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

private lemma adaptiveIter_primalGap_le_at_pred_floor {C : ∀ i, Set (H i)} {L η τ M₀ ε : ℝ}
    (hL : 0 < L) {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} {lmo : ∀ i, H i → H i}
    {blocks : ℕ → Finset I} {K : ℕ} (hbi : IsBlockIterative K blocks)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (hC_conv : ∀ i, Convex ℝ (C i))
    (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) (hf : ConvexOn ℝ univ f) (hg : HasGrad f g)
    (hsm : IsSmoothOn L f g univ) (hη : 0 < η) (hη1 : η ≤ 1) (hτ : 1 < τ) (hM₀ : 0 < M₀)
    (h1 : η = 1 → M₀ ≤ τ * L) {x₀ xStar : PiLp 2 H} (hx₀ : x₀ ∈ prodSet C)
    (hxStar : xStar ∈ prodSet C) (hmin : IsMinOn f (prodSet C) xStar) (hε_pos : 0 < ε)
    (hε_le : ε ≤ (K : ℝ) * τ * L * fullDiam C ^ 2 / 2) :
    let n₀ := adaptiveCycleThreshold K η τ L M₀
    let B := (K : ℝ) * τ * L * fullDiam C ^ 2
    let q := ⌊2 * B / ε⌋₊
    4 ≤ q ∧ (q : ℝ) ≤ 2 * B / ε ∧
      f (adaptiveIter f g lmo blocks η τ x₀ M₀ ((n₀ + q - 1) * K)) - f xStar ≤ ε := by
  intro n₀ B q
  have hB_pos : 0 < B := by change 0 < (K : ℝ) * τ * L * fullDiam C ^ 2; linarith
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  have hD_pos : 0 < fullDiam C := by
    by_contra! hD0; have hD_eq := le_antisymm hD0 (fullDiam_nonneg C)
    linarith [show B = 0 by simp [B, hD_eq]]
  have hq_ge : 4 ≤ q := Nat.le_floor ((le_div_iff₀ hε_pos).2 (by push_cast; linarith))
  have hq_le : (q : ℝ) ≤ 2 * B / ε := Nat.floor_le (by positivity)
  have hq_gt : 2 * B / ε < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨hq_ge, hq_le, ?_⟩
  set x := adaptiveIter f g lmo blocks η τ x₀ M₀
  let h : ℕ → ℝ := fun m ↦ f (x ((n₀ + m) * K)) - f xStar
  let a : ℕ → ℝ := fun m ↦ extraGap C g blocks K x ((n₀ + m) * K)
  have hx_mem := adaptiveIter_mem_prodSet f g blocks hC_conv hlmo hη hτ_pos hM₀ hx₀
  have hh_nn : ∀ m, 0 ≤ h m := fun m ↦ sub_nonneg.2 (isMinOn_iff.1 hmin _ (hx_mem _))
  have ha_nn : ∀ m, 0 ≤ a m := fun m ↦ extraGap_nonneg hC_bdd fun k _ ↦ hx_mem _
  have hrec := huberPerspective_postThreshold_adaptive hL hbi hC_bdd hC_conv hlmo hf hg hsm
    hη hη1 hτ hM₀ h1 hx₀ hxStar hmin hD_pos
  rw [show n₀ + q - 1 = n₀ + (q - 1) by omega]; change h (q - 1) ≤ ε
  rcases eq_or_lt_of_le (hh_nn 1) with hh1_zero | hh1_pos
  · exact ((Optimization.antitone_of_huberPerspective_le_sub hrec (by omega : 1 ≤ q - 1)).trans
      hh1_zero.symm.le).trans hε_pos.le
  · have hh1_half : h 1 ≤ B / 2 := (Optimization.apply_one_le_of_huberPerspective_le_sub hB_pos
      hrec).trans (by linarith [ha_nn 0])
    have h4_h1 : 4 ≤ 2 * B / h 1 := (le_div_iff₀ hh1_pos).2 (by linarith)
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 (q - 1 - 1), (2 * a k / h 1 + (a k / h 1) ^ 2) :=
      Finset.sum_nonneg fun k _ ↦ add_nonneg (div_nonneg (mul_nonneg zero_le_two (ha_nn k))
        hh1_pos.le) (sq_nonneg _)
    have hcast_q1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ q)
    have hden_gt : 2 * B / ε < ((q - 1 : ℕ) - 1 : ℝ) + 2 * B / h 1 +
        ∑ k ∈ Finset.Icc 1 (q - 1 - 1), (2 * a k / h 1 + (a k / h 1) ^ 2) := by linarith
    exact (Optimization.apply_le_of_huberPerspective_le_sub hh_nn ha_nn hB_pos hrec
      (t := q - 1) (by omega)).trans
      ((div_le_div_of_nonneg_left (by positivity) (by positivity) hden_gt.le).trans_eq
        (div_div_cancel₀ (by positivity)))

/-- **Oracle complexity without coordinate reactivation (`0`-indexed cycle steps)**. -/
theorem exists_adaptiveIter_complexity_of_disjoint {C : ∀ i, Set (H i)} {L η τ M₀ ε : ℝ}
    (hL : 0 < L) {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} {lmo : ∀ i, H i → H i}
    {blocks : ℕ → Finset I} {K : ℕ} (hbi : IsBlockIterative K blocks)
    (hdisj : ∀ p, ∀ i < K, ∀ j < K, i ≠ j → Disjoint (blocks (p * K + i)) (blocks (p * K + j)))
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (hC_conv : ∀ i, Convex ℝ (C i))
    (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) (hf : ConvexOn ℝ univ f) (hg : HasGrad f g)
    (hsm : IsSmoothOn L f g univ) (hη : 0 < η) (hη1 : η ≤ 1) (hτ : 1 < τ) (hM₀ : 0 < M₀)
    (h1 : η = 1 → M₀ ≤ τ * L) {x₀ xStar : PiLp 2 H} (hx₀ : x₀ ∈ prodSet C)
    (hxStar : xStar ∈ prodSet C) (hmin : IsMinOn f (prodSet C) xStar) (hε_pos : 0 < ε)
    (hε_le : ε ≤ (K : ℝ) * τ * L * fullDiam C ^ 2 / 2) :
    let n₀ := adaptiveCycleThreshold K η τ L M₀
    let x := adaptiveIter f g lmo blocks η τ x₀ M₀
    ∃ n : ℕ, f (x (n * K)) - f xStar ≤ ε ∧
      (adaptiveLMOCount blocks (n * K) : ℝ) ≤
        (Fintype.card I : ℝ) * ((n₀ : ℝ) + 2 * (K : ℝ) * τ * L * fullDiam C ^ 2 / ε) ∧
      (adaptiveEvalCount f g lmo blocks η τ x₀ M₀ (n * K) : ℤ) ≤
        ((n * K : ℕ) + 1 : ℤ) +
          max 0 ⌈Real.log (η ^ (-((n * K : ℕ) : ℤ)) * L / M₀) / Real.log τ⌉ := by
  intro n₀ x
  obtain ⟨hq_ge, hq_le, hgap⟩ := adaptiveIter_primalGap_le_at_pred_floor hL hbi hC_bdd hC_conv
    hlmo hf hg hsm hη hη1 hτ hM₀ h1 hx₀ hxStar hmin hε_pos hε_le
  set q := ⌊2 * ((K : ℝ) * τ * L * fullDiam C ^ 2) / ε⌋₊
  refine ⟨n₀ + q - 1, hgap, ?_, adaptiveEvalCount_le hL lmo blocks hf hg hsm hη hη1 hτ hM₀ x₀ _⟩
  have hn_le : ((n₀ + q - 1 : ℕ) : ℝ) ≤ (n₀ : ℝ) + (q : ℝ) := by
    exact_mod_cast (by omega : n₀ + q - 1 ≤ n₀ + q)
  rw [adaptiveLMOCount_eq_mul_card_of_disjoint hbi hdisj (n₀ + q - 1), Nat.cast_mul,
    mul_comm _ (Fintype.card I : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  linarith [show 2 * ((K : ℝ) * τ * L * fullDiam C ^ 2) / ε =
    2 * (K : ℝ) * τ * L * fullDiam C ^ 2 / ε by ring]
/-- **Oracle complexity without coordinate reactivation (`p * K + i - 1` indexing)**. -/
theorem exists_adaptiveIter_complexity_of_disjoint_Icc {C : ∀ i, Set (H i)} {L η τ M₀ ε : ℝ}
    (hL : 0 < L) {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} {lmo : ∀ i, H i → H i}
    {blocks : ℕ → Finset I} {K : ℕ} (hbi : IsBlockIterative K blocks)
    (hdisj : ∀ p, ∀ i j, 1 ≤ i → i < j → j ≤ K →
      Disjoint (blocks (p * K + i - 1)) (blocks (p * K + j - 1)))
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (hC_conv : ∀ i, Convex ℝ (C i))
    (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) (hf : ConvexOn ℝ univ f) (hg : HasGrad f g)
    (hsm : IsSmoothOn L f g univ) (hη : 0 < η) (hη1 : η ≤ 1) (hτ : 1 < τ) (hM₀ : 0 < M₀)
    (h1 : η = 1 → M₀ ≤ τ * L) {x₀ xStar : PiLp 2 H} (hx₀ : x₀ ∈ prodSet C)
    (hxStar : xStar ∈ prodSet C) (hmin : IsMinOn f (prodSet C) xStar) (hε_pos : 0 < ε)
    (hε_le : ε ≤ (K : ℝ) * τ * L * fullDiam C ^ 2 / 2) :
    let n₀ := adaptiveCycleThreshold K η τ L M₀
    let x := adaptiveIter f g lmo blocks η τ x₀ M₀
    ∃ n : ℕ, f (x (n * K)) - f xStar ≤ ε ∧
      (adaptiveLMOCount blocks (n * K) : ℝ) ≤
        (Fintype.card I : ℝ) * ((n₀ : ℝ) + 2 * (K : ℝ) * τ * L * fullDiam C ^ 2 / ε) ∧
      (adaptiveEvalCount f g lmo blocks η τ x₀ M₀ (n * K) : ℤ) ≤
        ((n * K : ℕ) + 1 : ℤ) +
          max 0 ⌈Real.log (η ^ (-((n * K : ℕ) : ℤ)) * L / M₀) / Real.log τ⌉ := by
  refine exists_adaptiveIter_complexity_of_disjoint hL hbi (fun p i hi j hj hij ↦ ?_) hC_bdd
    hC_conv hlmo hf hg hsm hη hη1 hτ hM₀ h1 hx₀ hxStar hmin hε_pos hε_le
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hd := hdisj p (i + 1) (j + 1) (by omega) (by omega) (by omega)
    simpa [show p * K + (i + 1) - 1 = p * K + i by omega,
      show p * K + (j + 1) - 1 = p * K + j by omega] using hd
  · exact (hij rfl).elim
  · have hd := (hdisj p (j + 1) (i + 1) (by omega) (by omega) (by omega)).symm
    simpa [show p * K + (j + 1) - 1 = p * K + j by omega,
      show p * K + (i + 1) - 1 = p * K + i by omega] using hd
/-- **Oracle complexity without coordinate reactivation (unshifted `p * K + i` indexing for
`1 ≤ i < j ≤ K`)**. -/
theorem exists_adaptiveIter_complexity_of_disjoint_shifted {C : ∀ i, Set (H i)} {L η τ M₀ ε : ℝ}
    (hL : 0 < L) {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} {lmo : ∀ i, H i → H i}
    {blocks : ℕ → Finset I} {K : ℕ} (hbi : IsBlockIterative K blocks)
    (hdisj : ∀ p, ∀ i j, 1 ≤ i → i < j → j ≤ K →
      Disjoint (blocks (p * K + i)) (blocks (p * K + j)))
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (hC_conv : ∀ i, Convex ℝ (C i))
    (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) (hf : ConvexOn ℝ univ f) (hg : HasGrad f g)
    (hsm : IsSmoothOn L f g univ) (hη : 0 < η) (hη1 : η ≤ 1) (hτ : 1 < τ) (hM₀ : 0 < M₀)
    (h1 : η = 1 → M₀ ≤ τ * L) {x₀ xStar : PiLp 2 H} (hx₀ : x₀ ∈ prodSet C)
    (hxStar : xStar ∈ prodSet C) (hmin : IsMinOn f (prodSet C) xStar) (hε_pos : 0 < ε)
    (hε_le : ε ≤ (K : ℝ) * τ * L * fullDiam C ^ 2 / 2) :
    ∃ n : ℕ, f (adaptiveIter f g lmo blocks η τ x₀ M₀ (n * K)) - f xStar ≤ ε ∧
      (adaptiveLMOCount blocks (n * K) : ℝ) ≤ (Fintype.card I : ℝ) *
        ((adaptiveCycleThreshold K η τ L M₀ : ℝ) +
          2 * (K : ℝ) * τ * L * fullDiam C ^ 2 / ε) ∧
      (adaptiveEvalCount f g lmo blocks η τ x₀ M₀ (n * K) : ℤ) ≤
        ((n * K : ℕ) + 1 : ℤ) +
          max 0 ⌈Real.log (η ^ (-((n * K : ℕ) : ℤ)) * L / M₀) / Real.log τ⌉ := by
  set n₀ := adaptiveCycleThreshold K η τ L M₀
  obtain ⟨hq_ge, hq_le, hgap⟩ := adaptiveIter_primalGap_le_at_pred_floor hL hbi hC_bdd hC_conv
    hlmo hf hg hsm hη hη1 hτ hM₀ h1 hx₀ hxStar hmin hε_pos hε_le
  set q := ⌊2 * ((K : ℝ) * τ * L * fullDiam C ^ 2) / ε⌋₊
  refine ⟨n₀ + q - 1, hgap, ?_, adaptiveEvalCount_le hL lmo blocks hf hg hsm hη hη1 hτ hM₀ x₀ _⟩
  have hcnt : (adaptiveLMOCount blocks ((n₀ + q - 1) * K) : ℝ) ≤
      (Fintype.card I : ℝ) * ((n₀ : ℝ) + (q : ℝ)) := by
    have hle := adaptiveLMOCount_le_succ_mul_card_of_disjoint_shifted hdisj (n₀ + q - 1)
    rw [show n₀ + q - 1 + 1 = n₀ + q by omega, mul_comm (n₀ + q)] at hle
    exact_mod_cast hle
  refine hcnt.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  linarith [show 2 * ((K : ℝ) * τ * L * fullDiam C ^ 2) / ε =
    2 * (K : ℝ) * τ * L * fullDiam C ^ 2 / ε by ring]

private lemma adaptiveState_one_eq_shortStepBCFWIter {L τ : ℝ} (hL : 0 < L) {f : PiLp 2 H → ℝ}
    {g : PiLp 2 H → PiLp 2 H} (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I)
    (hf : ConvexOn ℝ univ f) (hg : HasGrad f g) (hsm : IsSmoothOn L f g univ)
    (x₀ : PiLp 2 H) (t : ℕ) :
    adaptiveState f g lmo blocks 1 τ x₀ L t = (shortStepBCFWIter lmo g blocks L x₀ t, L) := by
  have hstep_tr : ∀ J : Finset I, ∀ x : PiLp 2 H, adaptiveStepTrials f g lmo J 1 τ L x = 0 :=
    fun J x ↦ adaptiveStepTrials_eq_zero_of_accepts
      (adaptiveAccepts_of_le hL (by simp) hf hg hsm x _)
  induction t with
  | zero => rw [adaptiveState_zero, shortStepBCFWIter_zero]
  | succ k ih =>
    rw [adaptiveState_succ, ih, adaptiveStep_def, hstep_tr, adaptiveCandSmooth_zero, one_mul,
      shortStepBCFWIter_succ]
/-- When initialized with `M₀ = L` and `η = 1`, `adaptiveSmooth` remains constant at `L`. -/
theorem adaptiveSmooth_one_eq {L τ : ℝ} (hL : 0 < L) {f : PiLp 2 H → ℝ}
    {g : PiLp 2 H → PiLp 2 H} (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I)
    (hf : ConvexOn ℝ univ f) (hg : HasGrad f g) (hsm : IsSmoothOn L f g univ)
    (x₀ : PiLp 2 H) (t : ℕ) : adaptiveSmooth f g lmo blocks 1 τ x₀ L t = L := by
  rw [adaptiveSmooth_def]
  exact congr_arg Prod.snd (adaptiveState_one_eq_shortStepBCFWIter hL lmo blocks hf hg hsm x₀ t)
/-- When `M₀ = L` and `η = 1`, adaptive BCFW performs zero backtracking trials. -/
theorem adaptiveTrials_one_eq_zero {L τ : ℝ} (hL : 0 < L) {f : PiLp 2 H → ℝ}
    {g : PiLp 2 H → PiLp 2 H} (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I)
    (hf : ConvexOn ℝ univ f) (hg : HasGrad f g) (hsm : IsSmoothOn L f g univ)
    (x₀ : PiLp 2 H) (t : ℕ) : adaptiveTrials f g lmo blocks 1 τ x₀ L t = 0 := by
  rw [adaptiveTrials_def, adaptiveSmooth_one_eq hL lmo blocks hf hg hsm x₀ t]
  exact adaptiveStepTrials_eq_zero_of_accepts (adaptiveAccepts_of_le hL (by simp) hf hg hsm _ _)
/-- **Exact trajectory coincidence with short-step BCFW** when `M₀ = L` and `η = 1`. -/
theorem adaptiveIter_eq_shortStepBCFWIter {L τ : ℝ} (hL : 0 < L) {f : PiLp 2 H → ℝ}
    {g : PiLp 2 H → PiLp 2 H} (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I)
    (hf : ConvexOn ℝ univ f) (hg : HasGrad f g) (hsm : IsSmoothOn L f g univ)
    (x₀ : PiLp 2 H) (t : ℕ) :
    adaptiveIter f g lmo blocks 1 τ x₀ L t = shortStepBCFWIter lmo g blocks L x₀ t := by
  rw [adaptiveIter_def]
  exact congr_arg Prod.fst (adaptiveState_one_eq_shortStepBCFWIter hL lmo blocks hf hg hsm x₀ t)
/-- When `M₀ = L` and `η = 1`, `adaptiveEvalCount` equals `t + 1` (`1` check per iteration). -/
theorem adaptiveEvalCount_one_eq {L τ : ℝ} (hL : 0 < L) {f : PiLp 2 H → ℝ}
    {g : PiLp 2 H → PiLp 2 H} (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I)
    (hf : ConvexOn ℝ univ f) (hg : HasGrad f g) (hsm : IsSmoothOn L f g univ)
    (x₀ : PiLp 2 H) (t : ℕ) : adaptiveEvalCount f g lmo blocks 1 τ x₀ L t = t + 1 := by
  rw [adaptiveEvalCount_def, Finset.sum_eq_zero fun s _ ↦
    adaptiveTrials_one_eq_zero hL lmo blocks hf hg hsm x₀ s, add_zero]
end CounterexampleComplexityAndCoincidence

end Papers.arxiv_2409_06931
end
end
