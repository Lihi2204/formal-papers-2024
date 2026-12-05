module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Yu. Osipenko, "Optimal recovery of
   linear operators from information of random functions", arXiv:2405.11363v1,
   https://arxiv.org/abs/2405.11363v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11363.StepErasure

/-!
# Lower Bound for Optimal Recovery of Multiplier Operators

Formalizes Part 1 ("1. The lower bound", Section 2, lines 158–334) of K. Yu. Osipenko's
*Optimal recovery of linear operators from information of random functions*
(`main.tex`): finite positive- and non-negative-step lower bounds
`\eqref{Elo}` and `\eqref{Elo1}` from discrete erasure observations (`\eqref{ver}`), and
continuous / $(0, +\infty)$-continuous even antitone lower bounds `\eqref{Em}` and `\eqref{El}`.

## Main declarations

* **Finite lower bounds**: `Papers.arxiv_2405_11363.lowerBound_finite_pos`,
  `Papers.arxiv_2405_11363.optimalRecoveryErrorSq_lowerBound_finite_pos`,
  `Papers.arxiv_2405_11363.lowerBound_finite_nonneg`,
  `Papers.arxiv_2405_11363.methodErrorSq_lowerBound_finite_nonneg`.
* **Continuous lower bounds**: `Papers.arxiv_2405_11363.lowerBound_continuous_lt_one`,
  `Papers.arxiv_2405_11363.lowerBound_continuous_le_one`,
  `Papers.arxiv_2405_11363.lowerBound_continuousOn_Ioi_le_one`.

## Source correspondence

Read against `main.tex` (Section 2, lines 158–334):

* Finite bounds `\eqref{ver}`, `\eqref{Elo}`, `\eqref{Elo1}` (lines 158–258):
  `lowerBound_finite_pos`, `optimalRecoveryErrorSq_lowerBound_finite_pos`,
  `lowerBound_finite_nonneg`, `methodErrorSq_lowerBound_finite_nonneg`.
* Continuous bounds `\eqref{Em}`, `\eqref{El}` (lines 260–334):
  `lowerBound_continuous_lt_one`, `lowerBound_continuous_le_one`,
  `lowerBound_continuousOn_Ioi_le_one`.

-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2405_11363

attribute [local instance] RandomL2Fun.instMeas RandomL2Fun.instProb

section Helpers

private theorem continuous_nonneg_of_ae_pos {ν : ℝ → ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (t : ℝ) : 0 ≤ ν t := by
  by_contra hlt; push Not at hlt
  exact ((isOpen_lt hν_cont continuous_const).measure_pos volume ⟨t, hlt⟩).ne'
    (measure_mono_null (fun s (hs : ν s < 0) ↦ not_lt.mpr hs.le) (ae_iff.mp hν_pos))

private theorem ae_even_eval {α : Type*} {f : ℝ → α} (hf : Function.Even f) (t : ℝ) :
    f |t| = f t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, hf t]

private theorem ae_ne_zero : ∀ᵐ (t : ℝ) ∂volume, t ≠ 0 :=
  compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure ℝ)) 0)

end Helpers

section FiniteLowerBounds

private def flipSuffix {n : ℕ} (ω : Fin (n + 1)) (s : Fin n → Bool) : Fin n → Bool :=
  fun k ↦ if k.1 < ω.1 then s k else !(s k)

private theorem flipSuffix_involutive {n : ℕ} (ω : Fin (n + 1)) :
    Function.Involutive (flipSuffix ω) := fun s ↦ by
  ext k; dsimp [flipSuffix]; split_ifs <;> simp

private theorem lowerBound_finite_pos_omega {μ : ℝ → ℂ} (hμ_cont : Continuous μ) {A δ : ℝ}
    {N : ℕ} {τ : Fin (2 * N) → ℝ} (hτ_anti : Antitone τ) (hτ_pos : ∀ k, 0 < τ k) (hδ : 0 < δ)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) (ω : Fin (2 * N + 1)) :
    (Fintype.card (Fin (2 * N) → Bool) : ℝ) *
        (∑ k : Fin (2 * N), if k.1 < ω.1 then 0 else symBlockMuSq μ A N k * τ k ^ 2) ≤
      ∑ s : Fin (2 * N) → Bool,
        ‖mulOp μ (symStepLp A N (fun k ↦ if s k then τ k else -τ k)) -
          φ ((erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).toLp ω)‖ ^ 2 := by
  simp only [erasureRandomL2Fun_toLp]
  let S := Fin (2 * N) → Bool
  let a : S → Fin (2 * N) → ℝ := fun s k ↦ if s k then τ k else -τ k
  let x : S → Lp ℂ 2 (volume : Measure ℝ) := fun s ↦ symStepLp A N (a s)
  let obs : S → Lp ℂ 2 (volume : Measure ℝ) := fun s ↦ symStepLp A N fun k ↦
    if k.1 < ω.1 then a s k / (1 - erasureCumProb τ δ (k.1 + 1)) else 0
  let pref : S → Fin (2 * N) → ℝ := fun s k ↦ if k.1 < ω.1 then a s k else 0
  let suff : S → Fin (2 * N) → ℝ := fun s k ↦ if k.1 < ω.1 then 0 else a s k
  have hinv : ∑ s : S, ‖mulOp μ (x (flipSuffix ω s)) - φ (obs (flipSuffix ω s))‖ ^ 2 =
      ∑ s : S, ‖mulOp μ (x s) - φ (obs s)‖ ^ 2 :=
    Fintype.sum_bijective (flipSuffix ω) (flipSuffix_involutive ω).bijective _ _ fun _ ↦ rfl
  have hpair : ∀ s : S,
      2 * (∑ k : Fin (2 * N), if k.1 < ω.1 then 0 else symBlockMuSq μ A N k * τ k ^ 2) ≤
        ‖mulOp μ (x s) - φ (obs s)‖ ^ 2 +
          ‖mulOp μ (x (flipSuffix ω s)) - φ (obs (flipSuffix ω s))‖ ^ 2 := fun s ↦ by
    have hobs_eq : obs (flipSuffix ω s) = obs s := by
      dsimp [obs]; congr 1; ext k; by_cases hk : k.1 < ω.1 <;> simp [flipSuffix, a, hk]
    have hx_add : x s = symStepLp A N (pref s) + symStepLp A N (suff s) := by
      dsimp [x]; rw [← symStepLp_add]; congr 1; ext k
      by_cases hk : k.1 < ω.1 <;> simp [pref, suff, hk]
    have hx_sub : x (flipSuffix ω s) = symStepLp A N (pref s) - symStepLp A N (suff s) := by
      dsimp [x]; rw [← symStepLp_sub]; congr 1; ext k; by_cases hk : k.1 < ω.1
      · simp [pref, suff, a, flipSuffix, hk]
      · simp [pref, suff, a, flipSuffix, hk]; cases s k <;> simp
    have hm_pref := memLp_mul_symStepLp hμ_cont A N (pref s)
    have hm_suff := memLp_mul_symStepLp hμ_cont A N (suff s)
    have hmul_add : mulOp μ (x s) - φ (obs s) =
        (mulOp μ (symStepLp A N (pref s)) - φ (obs s)) + mulOp μ (symStepLp A N (suff s)) := by
      rw [hx_add, mulOp_add hm_pref hm_suff]; abel
    have hmul_sub : mulOp μ (x (flipSuffix ω s)) - φ (obs (flipSuffix ω s)) =
        (mulOp μ (symStepLp A N (pref s)) - φ (obs s)) - mulOp μ (symStepLp A N (suff s)) := by
      rw [hobs_eq, hx_sub, mulOp_sub hm_pref hm_suff]; abel
    rw [hmul_add, hmul_sub]
    have hpar := parallelogram_law_with_norm ℝ
      (mulOp μ (symStepLp A N (pref s)) - φ (obs s)) (mulOp μ (symStepLp A N (suff s)))
    have hnorm_suff : ‖mulOp μ (symStepLp A N (suff s))‖ ^ 2 =
        ∑ k : Fin (2 * N), if k.1 < ω.1 then 0 else symBlockMuSq μ A N k * τ k ^ 2 := by
      rw [norm_sq_mulOp_symStepLp hμ_cont]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k.1 < ω.1
      · simp [suff, hk]
      · have ha_sq : a s k ^ 2 = τ k ^ 2 := by dsimp [a]; cases s k <;> simp
        simp [suff, hk, ha_sq]
    linarith [sq_nonneg ‖mulOp μ (symStepLp A N (pref s)) - φ (obs s)‖]
  have hsum_le : (Fintype.card S : ℝ) * (2 * ∑ k : Fin (2 * N),
        if k.1 < ω.1 then 0 else symBlockMuSq μ A N k * τ k ^ 2) ≤
      2 * ∑ s : S, ‖mulOp μ (x s) - φ (obs s)‖ ^ 2 := by
    calc
      (Fintype.card S : ℝ) * (2 * ∑ k : Fin (2 * N),
            if k.1 < ω.1 then 0 else symBlockMuSq μ A N k * τ k ^ 2)
        = ∑ _ : S, 2 * ∑ k : Fin (2 * N),
            if k.1 < ω.1 then 0 else symBlockMuSq μ A N k * τ k ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s : S, (‖mulOp μ (x s) - φ (obs s)‖ ^ 2 +
            ‖mulOp μ (x (flipSuffix ω s)) - φ (obs (flipSuffix ω s))‖ ^ 2) :=
          Finset.sum_le_sum fun s _ ↦ hpair s
      _ = (∑ s : S, ‖mulOp μ (x s) - φ (obs s)‖ ^ 2) +
            ∑ s : S, ‖mulOp μ (x (flipSuffix ω s)) - φ (obs (flipSuffix ω s))‖ ^ 2 :=
          Finset.sum_add_distrib
      _ = 2 * ∑ s : S, ‖mulOp μ (x s) - φ (obs s)‖ ^ 2 := by rw [congrArg (_ + ·) hinv, ← two_mul]
  linarith

/-- Finite positive-step lower bound `\eqref{Elo}` for an arbitrary recovery method `φ`. -/
theorem lowerBound_finite_pos {ν : ℝ → ℝ} {μ : ℝ → ℂ} {A δ : ℝ} {N : ℕ}
    (hμ_cont : Continuous μ) (hδ : 0 < δ)
    {τ : Fin (2 * N) → ℝ} (hτ_anti : Antitone τ) (hτ_pos : ∀ k, 0 < τ k)
    (hτ_mem : symStepLp A N τ ∈ weightedL2Ellipsoid ν)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) :
    ENNReal.ofReal (∑ k : Fin (2 * N),
        δ ^ 2 / (δ ^ 2 + τ k ^ 2) * symBlockMuSq μ A N k * τ k ^ 2) ≤
      methodErrorSq μ (weightedL2Ellipsoid ν) δ φ := by
  let S := Fin (2 * N) → Bool
  let a : S → Fin (2 * N) → ℝ := fun s k ↦ if s k then τ k else -τ k
  let err : S → Fin (2 * N + 1) → ℝ := fun s ω ↦
    ‖mulOp μ (symStepLp A N (a s)) -
      φ ((erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).toLp ω)‖ ^ 2
  have hnonneg_prob : ∀ ω : Fin (2 * N + 1),
      0 ≤ erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1 := fun ω ↦
    sub_nonneg.mpr (erasureCumProb_mono_step hτ_anti hτ_pos hδ (Nat.lt_succ_iff.mp ω.2))
  have hs_le : ∀ s : S, ENNReal.ofReal (∑ ω : Fin (2 * N + 1),
        (erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1) * err s ω) ≤
      methodErrorSq μ (weightedL2Ellipsoid ν) δ φ := fun s ↦ by
    have hle := le_methodErrorSq (μ := μ) (φ := φ) (symStepLp_sign_mem_ellipsoid hτ_mem s)
      (erasureRandomL2Fun_mem_admissible A N τ δ s hτ_anti hτ_pos hδ)
    have hlin : (∫⁻ ω : (erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).Ω,
          ‖mulOp μ (symStepLp A N (a s)) -
            φ ((erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).toLp ω)‖ₑ ^ 2
            ∂(erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).prob) =
        ENNReal.ofReal (∑ ω : Fin (2 * N + 1),
          (erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1) * err s ω) := by
      change ∫⁻ ω : Fin (2 * N + 1), ‖mulOp μ (symStepLp A N (a s)) -
          φ ((erasureRandomL2Fun A N τ δ s hτ_anti hτ_pos hδ).toLp ω)‖ₑ ^ 2
          ∂(erasurePMF τ δ hτ_anti hτ_pos hδ).toMeasure = _
      dsimp only [err]
      simp only [erasureRandomL2Fun_toLp]
      rw [lintegral_fintype, ENNReal.ofReal_sum_of_nonneg fun ω _ ↦
        mul_nonneg (hnonneg_prob ω) (sq_nonneg _)]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton _), erasurePMF_apply,
        ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
    exact hlin ▸ hle
  have hcard : (Fintype.card S : ℝ) = 2 ^ (2 * N) := by simp [S, Fintype.card_bool]
  have hcard_pos : (0 : ℝ) < Fintype.card S := by rw [hcard]; positivity
  have havg_le : ENNReal.ofReal ((Fintype.card S : ℝ)⁻¹ * ∑ s : S, ∑ ω : Fin (2 * N + 1),
        (erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1) * err s ω) ≤
      methodErrorSq μ (weightedL2Ellipsoid ν) δ φ := by
    have hsum_le : ENNReal.ofReal (∑ s : S, ∑ ω : Fin (2 * N + 1),
        (erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1) * err s ω) ≤
        (Fintype.card S : ℝ≥0∞) * methodErrorSq μ (weightedL2Ellipsoid ν) δ φ := by
      rw [ENNReal.ofReal_sum_of_nonneg fun s _ ↦ Finset.sum_nonneg fun ω _ ↦
        mul_nonneg (hnonneg_prob ω) (sq_nonneg _)]
      exact (Finset.sum_le_sum fun s _ ↦ hs_le s).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hcard_pos.le), ENNReal.ofReal_inv_of_pos hcard_pos,
      ENNReal.ofReal_natCast]
    calc
      (Fintype.card S : ℝ≥0∞)⁻¹ * ENNReal.ofReal (∑ s : S, ∑ ω : Fin (2 * N + 1),
          (erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1) * err s ω)
        ≤ (Fintype.card S : ℝ≥0∞)⁻¹ *
            ((Fintype.card S : ℝ≥0∞) * methodErrorSq μ (weightedL2Ellipsoid ν) δ φ) :=
          mul_le_mul_right hsum_le _
      _ = methodErrorSq μ (weightedL2Ellipsoid ν) δ φ := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hcard_pos.ne')
            (ENNReal.natCast_ne_top _), one_mul]
  have hreal_le :
      (∑ k : Fin (2 * N), δ ^ 2 / (δ ^ 2 + τ k ^ 2) * symBlockMuSq μ A N k * τ k ^ 2) ≤
        (Fintype.card S : ℝ)⁻¹ * ∑ s : S, ∑ ω : Fin (2 * N + 1),
          (erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1) * err s ω := by
    calc
      (∑ k : Fin (2 * N), δ ^ 2 / (δ ^ 2 + τ k ^ 2) * symBlockMuSq μ A N k * τ k ^ 2)
        = ∑ k : Fin (2 * N), (∑ ω : Fin (2 * N + 1), if k.1 < ω.1 then 0 else
            erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1) *
            (symBlockMuSq μ A N k * τ k ^ 2) := Finset.sum_congr rfl fun k _ ↦ by
          rw [sum_erasure_prob_le, erasureCumProb_succ, mul_assoc]
      _ = ∑ ω : Fin (2 * N + 1), (erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1) *
            (∑ k : Fin (2 * N), if k.1 < ω.1 then 0 else symBlockMuSq μ A N k * τ k ^ 2) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k.1 < ω.1 <;> simp [hk]
      _ ≤ ∑ ω : Fin (2 * N + 1), (erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1) *
            ((Fintype.card S : ℝ)⁻¹ * ∑ s : S, err s ω) := by
          refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_ (hnonneg_prob ω)
          rw [le_inv_mul_iff₀ hcard_pos]
          exact lowerBound_finite_pos_omega hμ_cont hτ_anti hτ_pos hδ φ ω
      _ = (Fintype.card S : ℝ)⁻¹ * ∑ s : S, ∑ ω : Fin (2 * N + 1),
            (erasureCumProb τ δ (ω.1 + 1) - erasureCumProb τ δ ω.1) * err s ω := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun ω _ ↦ by ring
  exact (ENNReal.ofReal_le_ofReal hreal_le).trans havg_le

/-- Finite positive-step lower bound `\eqref{Elo}` on `optimalRecoveryErrorSq`. -/
theorem optimalRecoveryErrorSq_lowerBound_finite_pos {ν : ℝ → ℝ} {μ : ℝ → ℂ} {A δ : ℝ} {N : ℕ}
    (hμ_cont : Continuous μ) (hδ : 0 < δ)
    {τ : Fin (2 * N) → ℝ} (hτ_anti : Antitone τ) (hτ_pos : ∀ k, 0 < τ k)
    (hτ_mem : symStepLp A N τ ∈ weightedL2Ellipsoid ν) :
    ENNReal.ofReal (∑ k : Fin (2 * N),
        δ ^ 2 / (δ ^ 2 + τ k ^ 2) * symBlockMuSq μ A N k * τ k ^ 2) ≤
      optimalRecoveryErrorSq μ (weightedL2Ellipsoid ν) δ :=
  le_optimalRecoveryErrorSq fun φ ↦ lowerBound_finite_pos hμ_cont hδ hτ_anti hτ_pos hτ_mem φ

private theorem pos_prefix_card_iff {M : ℕ} {τ : Fin M → ℝ} (hτ_anti : Antitone τ) :
    let m := (Finset.univ.filter fun k : Fin M ↦ 0 < τ k).card
    ∀ k : Fin M, k.1 < m ↔ 0 < τ k := by
  intro m k
  let S_pos := Finset.univ.filter fun k : Fin M ↦ 0 < τ k
  have hdown : ∀ k₁ k₂ : Fin M, k₁ ≤ k₂ → 0 < τ k₂ → 0 < τ k₁ :=
    fun _ _ hle hk₂ ↦ hk₂.trans_le (hτ_anti hle)
  constructor
  · intro hlt; by_contra hnot
    have hsub : S_pos ⊆ Finset.univ.filter fun j : Fin M ↦ j.1 < k.1 := fun j hj ↦ by
      simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge; exact hnot (hdown k j (Fin.le_def.mpr (not_lt.mp hge)) hj)
    have hcard_lt : (Finset.univ.filter fun j : Fin M ↦ j.1 < k.1).card = k.1 :=
      (Finset.card_bij (fun j _ ↦ j.1) (fun j hj ↦ by simpa [Finset.mem_range] using hj)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ⟨⟨i, (Finset.mem_range.mp hi).trans k.2⟩,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
             exact Finset.mem_range.mp hi, rfl⟩)).trans (Finset.card_range k.1)
    have : m ≤ k.1 := hcard_lt ▸ Finset.card_le_card hsub; omega
  · intro hpos
    have hsub : Finset.univ.filter (fun j : Fin M ↦ j.1 ≤ k.1) ⊆ S_pos := fun j hj ↦ by
      simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hdown j k (Fin.le_def.mpr hj) hpos
    have hcard_eq : (Finset.univ.filter fun j : Fin M ↦ j.1 ≤ k.1).card = k.1 + 1 :=
      (Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [Finset.mem_range]; omega)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ⟨⟨i, by have := Finset.mem_range.mp hi; omega⟩,
          by simp only [Fin.val_fin_le, Finset.mem_filter, Finset.mem_univ, true_and]
             exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), rfl⟩)).trans
        (Finset.card_range (k.1 + 1))
    have : k.1 + 1 ≤ m := hcard_eq ▸ Finset.card_le_card hsub; omega

private theorem lowerBound_finite_nonneg_split {ν : ℝ → ℝ} {μ : ℝ → ℂ} {A δ : ℝ} {N m : ℕ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hμ_cont : Continuous μ)
    (hA : 0 < A) (hN : 0 < N) (hδ : 0 < δ) (hm_pos : 0 < m) (hm_lt : m < 2 * N)
    {τ : Fin (2 * N) → ℝ} (hτ_anti : Antitone τ) (hτ_nonneg : ∀ k, 0 ≤ τ k)
    (hm_iff : ∀ k : Fin (2 * N), k.1 < m ↔ 0 < τ k)
    (hτ_le : ∑ k : Fin (2 * N), symBlockNu ν A N k * τ k ^ 2 ≤ 1) :
    ENNReal.ofReal (∑ k : Fin (2 * N),
        δ ^ 2 / (δ ^ 2 + τ k ^ 2) * symBlockMuSq μ A N k * τ k ^ 2) ≤
      optimalRecoveryErrorSq μ (weightedL2Ellipsoid ν) δ := by
  let S₁ : ℝ := ∑ k : Fin (2 * N), if k.1 < m then symBlockNu ν A N k else 0
  let S₂ : ℝ := ∑ k : Fin (2 * N), if k.1 < m then 0 else symBlockNu ν A N k
  have hν_pos_k : ∀ k : Fin (2 * N), 0 < symBlockNu ν A N k :=
    fun k ↦ symBlockNu_pos hν_cont hν_pos hA hN k
  have hS₁_pos : 0 < S₁ := by
    let k₀ : Fin (2 * N) := ⟨0, by omega⟩
    have hle : (if k₀.1 < m then symBlockNu ν A N k₀ else 0) ≤ S₁ :=
      Finset.single_le_sum (f := fun k : Fin (2 * N) ↦ if k.1 < m then symBlockNu ν A N k else 0)
        (fun k _ ↦ by split_ifs; exacts [(hν_pos_k k).le, le_rfl]) (Finset.mem_univ k₀)
    have hk₀ : (if k₀.1 < m then symBlockNu ν A N k₀ else 0) = symBlockNu ν A N k₀ := by
      simp [k₀, hm_pos]
    exact (hν_pos_k k₀).trans_le (hk₀ ▸ hle)
  have hS₂_pos : 0 < S₂ := by
    let km : Fin (2 * N) := ⟨m, hm_lt⟩
    have hle : (if km.1 < m then 0 else symBlockNu ν A N km) ≤ S₂ :=
      Finset.single_le_sum (f := fun k : Fin (2 * N) ↦ if k.1 < m then 0 else symBlockNu ν A N k)
        (fun k _ ↦ by split_ifs; exacts [le_rfl, (hν_pos_k k).le]) (Finset.mem_univ km)
    have hkm : (if km.1 < m then 0 else symBlockNu ν A N km) = symBlockNu ν A N km := by simp [km]
    exact (hν_pos_k km).trans_le (hkm ▸ hle)
  let C : ℝ := Real.sqrt (S₁ / S₂)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (div_pos hS₁_pos hS₂_pos)
  have hC_sq : C ^ 2 = S₁ / S₂ := Real.sq_sqrt (div_pos hS₁_pos hS₂_pos).le
  let k_last : Fin (2 * N) := ⟨m - 1, by omega⟩
  have hk_last_pos : 0 < τ k_last := (hm_iff k_last).mp (by simp [k_last]; omega)
  let ε₀ : ℝ := τ k_last ^ 2 / (1 + C ^ 2)
  have hε₀_pos : 0 < ε₀ := div_pos (sq_pos_of_pos hk_last_pos) (by positivity)
  let τ_eps : ℝ → Fin (2 * N) → ℝ := fun ε k ↦
    if k.1 < m then Real.sqrt (τ k ^ 2 - ε) else C * Real.sqrt ε
  have hτ_ge_last : ∀ {k : Fin (2 * N)}, k.1 < m → τ k_last ^ 2 ≤ τ k ^ 2 := fun hk ↦
    pow_le_pow_left₀ hk_last_pos.le (hτ_anti (Fin.le_def.mpr (by dsimp [k_last]; omega))) 2
  have hsub_pos : ∀ (ε : ℝ) {k : Fin (2 * N)}, 0 < ε → ε < ε₀ → k.1 < m → 0 < τ k ^ 2 - ε :=
    fun ε k hε_pos hε_lt hk ↦ by
      have hmul : (1 + C ^ 2) * ε < τ k_last ^ 2 := by
        rwa [lt_div_iff₀ (by positivity), mul_comm] at hε_lt
      have hle : ε ≤ (1 + C ^ 2) * ε := by nlinarith [sq_nonneg C, hε_pos.le]
      linarith [hτ_ge_last hk]
  have hbound_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ENNReal.ofReal (∑ k : Fin (2 * N),
        δ ^ 2 / (δ ^ 2 + τ_eps ε k ^ 2) * symBlockMuSq μ A N k * τ_eps ε k ^ 2) ≤
      optimalRecoveryErrorSq μ (weightedL2Ellipsoid ν) δ := by
    intro ε ⟨hε_pos, hε_lt⟩
    have hτ_eps_pos : ∀ k : Fin (2 * N), 0 < τ_eps ε k := fun k ↦ by
      dsimp [τ_eps]; split_ifs with hk
      · exact Real.sqrt_pos.mpr (hsub_pos ε hε_pos hε_lt hk)
      · exact mul_pos hC_pos (Real.sqrt_pos.mpr hε_pos)
    have hτ_eps_anti : Antitone (τ_eps ε) := fun k₁ k₂ hk₁₂ ↦ by
      dsimp [τ_eps]; by_cases h₂ : k₂.1 < m
      · have h₁ : k₁.1 < m := lt_of_le_of_lt hk₁₂ h₂; simp only [h₁, h₂, ↓reduceIte]
        exact Real.sqrt_le_sqrt (by linarith [pow_le_pow_left₀ (hτ_nonneg k₂) (hτ_anti hk₁₂) 2])
      · by_cases h₁ : k₁.1 < m
        · simp only [h₁, h₂, ↓reduceIte]
          have hmul : (1 + C ^ 2) * ε < τ k_last ^ 2 := by
            rwa [lt_div_iff₀ (by positivity), mul_comm] at hε_lt
          have hsq : (C * Real.sqrt ε) ^ 2 ≤ τ k₁ ^ 2 - ε := by
            rw [mul_pow, Real.sq_sqrt hε_pos.le]; linarith [hτ_ge_last h₁]
          rw [← Real.sqrt_sq (mul_pos hC_pos (Real.sqrt_pos.mpr hε_pos)).le]
          exact Real.sqrt_le_sqrt hsq
        · simp only [h₁, h₂, ↓reduceIte, le_rfl]
    have hτ_eps_mem : symStepLp A N (τ_eps ε) ∈ weightedL2Ellipsoid ν := by
      rw [mem_weightedL2Ellipsoid_symStepLp_iff hν_cont]
      have hsq_eq : ∀ k : Fin (2 * N), τ_eps ε k ^ 2 =
          if k.1 < m then τ k ^ 2 - ε else C ^ 2 * ε := fun k ↦ by
        dsimp [τ_eps]; split_ifs with hk
        · exact Real.sq_sqrt (hsub_pos ε hε_pos hε_lt hk).le
        · rw [mul_pow, Real.sq_sqrt hε_pos.le]
      have h1 : (∑ k : Fin (2 * N), symBlockNu ν A N k * τ_eps ε k ^ 2) =
          (∑ k : Fin (2 * N), if k.1 < m then symBlockNu ν A N k * τ k ^ 2 else 0) -
            ε * S₁ + (C ^ 2 * ε) * S₂ := by
        dsimp [S₁, S₂]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [hsq_eq k]; by_cases hk : k.1 < m <;> simp [hk] <;> ring
      have h2 : (∑ k : Fin (2 * N), if k.1 < m then symBlockNu ν A N k * τ k ^ 2 else 0) =
          ∑ k : Fin (2 * N), symBlockNu ν A N k * τ k ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by
          by_cases hk : k.1 < m
          · simp [hk]
          · have hτ0 : τ k = 0 :=
              le_antisymm (not_lt.mp fun hpos ↦ hk ((hm_iff k).mpr hpos)) (hτ_nonneg k)
            simp [hk, hτ0]
      have hcancel : -ε * S₁ + (C ^ 2 * ε) * S₂ = 0 := by
        rw [hC_sq]; field_simp [hS₂_pos.ne']; ring
      linarith
    exact optimalRecoveryErrorSq_lowerBound_finite_pos hμ_cont hδ hτ_eps_anti hτ_eps_pos hτ_eps_mem
  have hlim_sum : Tendsto (fun ε : ℝ ↦ ∑ k : Fin (2 * N),
      δ ^ 2 / (δ ^ 2 + τ_eps ε k ^ 2) * symBlockMuSq μ A N k * τ_eps ε k ^ 2) (𝓝[>] 0)
      (𝓝 (∑ k : Fin (2 * N), δ ^ 2 / (δ ^ 2 + τ k ^ 2) * symBlockMuSq μ A N k * τ k ^ 2)) := by
    refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
    have hsq_lim : Tendsto (fun ε : ℝ ↦ τ_eps ε k ^ 2) (𝓝[>] 0) (𝓝 (τ k ^ 2)) := by
      by_cases hk : k.1 < m
      · have h0 : Tendsto (fun ε : ℝ ↦ τ k ^ 2 - ε) (𝓝[>] 0) (𝓝 (τ k ^ 2)) := by
          simpa using ((tendsto_const_nhds (x := τ k ^ 2)).sub tendsto_id).mono_left
            (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
        refine h0.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε ⟨hε_pos, hε_lt⟩
        dsimp [τ_eps]; simp only [hk, ↓reduceIte]
        exact (Real.sq_sqrt (hsub_pos ε hε_pos hε_lt hk).le).symm
      · have hτ0 : τ k = 0 :=
          le_antisymm (not_lt.mp fun hpos ↦ hk ((hm_iff k).mpr hpos)) (hτ_nonneg k)
        have h0 : Tendsto (fun ε : ℝ ↦ C ^ 2 * ε) (𝓝[>] 0) (𝓝 (τ k ^ 2)) := by
          simpa [hτ0] using ((tendsto_const_nhds (x := C ^ 2)).mul tendsto_id).mono_left
            (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
        refine h0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        dsimp [τ_eps]; simp only [hk, ↓reduceIte, mul_pow, Real.sq_sqrt hε.out.le]
    exact ((tendsto_const_nhds.div (tendsto_const_nhds.add hsq_lim) (by positivity)).mul
      tendsto_const_nhds).mul hsq_lim
  exact le_of_tendsto ((ENNReal.continuous_ofReal.continuousAt.tendsto).comp hlim_sum)
    (eventually_of_mem (Ioo_mem_nhdsGT hε₀_pos) hbound_eps)

/-- Finite non-negative-step lower bound `\eqref{Elo1}` on `optimalRecoveryErrorSq`. -/
theorem lowerBound_finite_nonneg {ν : ℝ → ℝ} {μ : ℝ → ℂ} {A δ : ℝ} {N : ℕ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hμ_cont : Continuous μ)
    (hA : 0 < A) (hN : 0 < N) (hδ : 0 < δ)
    {τ : Fin (2 * N) → ℝ} (hτ_anti : Antitone τ) (hτ_nonneg : ∀ k, 0 ≤ τ k)
    (hτ_le : ∑ k : Fin (2 * N), symBlockNu ν A N k * τ k ^ 2 ≤ 1) :
    ENNReal.ofReal (∑ k : Fin (2 * N),
        δ ^ 2 / (δ ^ 2 + τ k ^ 2) * symBlockMuSq μ A N k * τ k ^ 2) ≤
      optimalRecoveryErrorSq μ (weightedL2Ellipsoid ν) δ := by
  let m : ℕ := (Finset.univ.filter fun k : Fin (2 * N) ↦ 0 < τ k).card
  have hm_iff := pos_prefix_card_iff hτ_anti
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hzero : ∀ k : Fin (2 * N), τ k = 0 := fun k ↦
      le_antisymm (not_lt.mp fun hpos ↦ by have := (hm_iff k).mpr hpos; omega) (hτ_nonneg k)
    simp [hzero]
  · by_cases hm_full : m = 2 * N
    · exact optimalRecoveryErrorSq_lowerBound_finite_pos hμ_cont hδ hτ_anti
        (fun k ↦ (hm_iff k).mp (lt_of_lt_of_eq k.2 hm_full.symm))
        ((mem_weightedL2Ellipsoid_symStepLp_iff hν_cont A N τ).mpr hτ_le)
    · exact lowerBound_finite_nonneg_split hν_cont hν_pos hμ_cont hA hN hδ hm_pos
        (lt_of_le_of_ne ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)) hm_full)
        hτ_anti hτ_nonneg hm_iff hτ_le

/-- Finite non-negative-step lower bound `\eqref{Elo1}` on `methodErrorSq` for any method `φ`. -/
theorem methodErrorSq_lowerBound_finite_nonneg {ν : ℝ → ℝ} {μ : ℝ → ℂ} {A δ : ℝ} {N : ℕ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hμ_cont : Continuous μ)
    (hA : 0 < A) (hN : 0 < N) (hδ : 0 < δ)
    {τ : Fin (2 * N) → ℝ} (hτ_anti : Antitone τ) (hτ_nonneg : ∀ k, 0 ≤ τ k)
    (hτ_le : ∑ k : Fin (2 * N), symBlockNu ν A N k * τ k ^ 2 ≤ 1)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) :
    ENNReal.ofReal (∑ k : Fin (2 * N),
        δ ^ 2 / (δ ^ 2 + τ k ^ 2) * symBlockMuSq μ A N k * τ k ^ 2) ≤
      methodErrorSq μ (weightedL2Ellipsoid ν) δ φ :=
  (lowerBound_finite_nonneg hν_cont hν_pos hμ_cont hA hN hδ hτ_anti hτ_nonneg hτ_le).trans
    (optimalRecoveryErrorSq_le _ _ _ φ)

end FiniteLowerBounds

section ContinuousLowerBounds

private theorem integrable_lowerBoundIntegrand {ν : ℝ → ℝ} {μ : ℝ → ℂ} {δ : ℝ} {x : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    (hδ : 0 < δ) (hx_cont : Continuous fun t ↦ ‖x t‖)
    (hx_mem : MemLp x 2 volume) (hx_nu : Integrable (fun t ↦ ν t * ‖x t‖ ^ 2) volume) :
    Integrable (fun t : ℝ ↦ δ ^ 2 / (δ ^ 2 + ‖x t‖ ^ 2) * ‖μ t‖ ^ 2 * ‖x t‖ ^ 2) volume := by
  have hμx := memLp_mul_of_memLp_of_weighted_integrable hν_cont hν_pos hν_even hμ_cont hμ_pos
    hμ_even hratio_anti hx_mem hx_nu
  have hμx_sq : Integrable (fun t : ℝ ↦ ‖μ t‖ ^ 2 * ‖x t‖ ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm hμx.aestronglyMeasurable).mp hμx).congr
      (.of_forall fun t ↦ by dsimp only; rw [norm_mul, mul_pow])
  have hcont : Continuous fun t : ℝ ↦ δ ^ 2 / (δ ^ 2 + ‖x t‖ ^ 2) * ‖μ t‖ ^ 2 * ‖x t‖ ^ 2 :=
    ((continuous_const.div (continuous_const.add (hx_cont.pow 2))
      fun t ↦ (add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (sq_nonneg _)).ne').mul
      ((continuous_norm.comp hμ_cont).pow 2)).mul (hx_cont.pow 2)
  refine hμx_sq.mono' hcont.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _)
    (by positivity)) (sq_nonneg _)) (sq_nonneg _))]
  have hfrac : δ ^ 2 / (δ ^ 2 + ‖x t‖ ^ 2) ≤ 1 := by
    rw [div_le_one (add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (sq_nonneg _))]
    linarith [sq_nonneg ‖x t‖]
  calc
    δ ^ 2 / (δ ^ 2 + ‖x t‖ ^ 2) * ‖μ t‖ ^ 2 * ‖x t‖ ^ 2
      = (δ ^ 2 / (δ ^ 2 + ‖x t‖ ^ 2)) * (‖μ t‖ ^ 2 * ‖x t‖ ^ 2) := by ring
    _ ≤ 1 * (‖μ t‖ ^ 2 * ‖x t‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hfrac (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = ‖μ t‖ ^ 2 * ‖x t‖ ^ 2 := one_mul _

private theorem symBlock_weighted_approx_abs_le {A δ₀ γ K : ℝ} {N : ℕ}
    (hA : 0 < A) (hN : 0 < N) (hstep : A / N < δ₀) (hK : 0 < K) (hγ : 0 < γ)
    {w f : ℝ → ℝ} (hw_cont : Continuous w) (hf_cont : Continuous f)
    (hw_nonneg : ∀ t, 0 ≤ w t) (hw_le : ∀ t ∈ Set.Icc (-A) A, w t ≤ K)
    (hf_uc : ∀ s ∈ Set.Icc (-A) A, ∀ t ∈ Set.Icc (-A) A,
      dist s t < δ₀ → dist (f s) (f t) < γ) :
    |(∫ t in Set.Icc (-A) A, w t * f t) -
        ∑ k : Fin (2 * N), (∫ t in symBlock A N k, w t) * f (symBlockMidpoint A N k)| ≤
      2 * A * K * γ := by
  have hint_wf : IntegrableOn (fun t : ℝ ↦ w t * f t) (Set.Icc (-A) A) volume :=
    (hw_cont.mul hf_cont).integrableOn_Icc
  rw [integral_Icc_eq_sum_symBlock hA hN hint_wf, ← Finset.sum_sub_distrib]
  have hblock : ∀ k : Fin (2 * N),
      |(∫ t in symBlock A N k, w t * f t) -
        (∫ t in symBlock A N k, w t) * f (symBlockMidpoint A N k)| ≤ (A / N) * (K * γ) := by
    intro k
    have hint1 : IntegrableOn (fun t ↦ w t * f t) (symBlock A N k) volume :=
      hint_wf.mono_set (symBlock_subset_Icc A N k)
    have hint2 : IntegrableOn (fun t ↦ w t * f (symBlockMidpoint A N k)) (symBlock A N k)
        volume :=
      (hw_cont.mul continuous_const).integrableOn_Icc.mono_set (symBlock_subset_Icc A N k)
    rw [← integral_mul_const, ← integral_sub hint1 hint2, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm
      (fun t ↦ w t * f t - w t * f (symBlockMidpoint A N k))).trans ?_
    have hle_on : ∫ t in symBlock A N k, ‖w t * f t - w t * f (symBlockMidpoint A N k)‖ ≤
        ∫ _ in symBlock A N k, K * γ := by
      refine setIntegral_mono_on (hint1.sub hint2).norm
        (integrableOn_const (C := K * γ) (hs := volume_symBlock_ne_top A N k))
        (measurableSet_symBlock A N k) fun t ht ↦ ?_
      have hdist : dist t (symBlockMidpoint A N k) < δ₀ := by
        rw [Real.dist_eq]; exact (abs_sub_symBlockMidpoint_lt hA hN ht).trans hstep
      have hfd : |f t - f (symBlockMidpoint A N k)| < γ := by
        simpa [Real.dist_eq] using hf_uc t (symBlock_subset_Icc A N k ht)
          (symBlockMidpoint A N k)
          (symBlock_subset_Icc A N k (symBlockMidpoint_mem_symBlock hA hN k)) hdist
      calc
        ‖w t * f t - w t * f (symBlockMidpoint A N k)‖
          = |w t * (f t - f (symBlockMidpoint A N k))| := by rw [Real.norm_eq_abs]; ring_nf
        _ = w t * |f t - f (symBlockMidpoint A N k)| := by
          rw [abs_mul, abs_of_nonneg (hw_nonneg t)]
        _ ≤ K * γ := mul_le_mul (hw_le t (symBlock_subset_Icc A N k ht)) hfd.le
            (abs_nonneg _) hK.le
    exact hle_on.trans_eq (by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_symBlock,
        ENNReal.toReal_ofReal (div_nonneg hA.le (Nat.cast_nonneg N))])
  calc
    |∑ k : Fin (2 * N), ((∫ t in symBlock A N k, w t * f t) -
          (∫ t in symBlock A N k, w t) * f (symBlockMidpoint A N k))|
      ≤ ∑ k : Fin (2 * N), |(∫ t in symBlock A N k, w t * f t) -
          (∫ t in symBlock A N k, w t) * f (symBlockMidpoint A N k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin (2 * N), (A / N) * (K * γ) := Finset.sum_le_sum fun k _ ↦ hblock k
    _ = 2 * A * K * γ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp [Nat.cast_ne_zero.mpr hN.ne']

private theorem continuous_lt_one_eps {ν : ℝ → ℝ} {μ : ℝ → ℂ} {δ : ℝ} {x : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t)
    (hμ_cont : Continuous μ) (hδ : 0 < δ)
    (hx_cont : Continuous fun t ↦ ‖x t‖) (hx_even : Function.Even fun t ↦ ‖x t‖)
    (hx_anti : AntitoneOn (fun t ↦ ‖x t‖) (Set.Ici 0))
    (hx_nu : Integrable (fun t ↦ ν t * ‖x t‖ ^ 2) volume)
    (hx_lt : ∫ t : ℝ, ν t * ‖x t‖ ^ 2 < 1)
    (hg_int : Integrable (fun t : ℝ ↦ δ ^ 2 / (δ ^ 2 + ‖x t‖ ^ 2) * ‖μ t‖ ^ 2 * ‖x t‖ ^ 2)
      volume) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal ((∫ t : ℝ, δ ^ 2 / (δ ^ 2 + ‖x t‖ ^ 2) * ‖μ t‖ ^ 2 * ‖x t‖ ^ 2) - ε) ≤
      optimalRecoveryErrorSq μ (weightedL2Ellipsoid ν) δ := by
  let g : ℝ → ℝ := fun t ↦ δ ^ 2 / (δ ^ 2 + ‖x t‖ ^ 2) * ‖μ t‖ ^ 2 * ‖x t‖ ^ 2
  let I : ℝ := ∫ t : ℝ, g t
  have htend_I : Tendsto (fun n : ℕ ↦ ∫ t in Set.Icc (-(n : ℝ)) n, g t) atTop (𝓝 I) := by
    have hunion : (⋃ n : ℕ, Set.Icc (-(n : ℝ)) n) = Set.univ := by
      ext t; simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge |t|
      exact ⟨n, by linarith [neg_abs_le t], (le_abs_self t).trans hn⟩
    have ht := tendsto_setIntegral_of_monotone (s := fun n : ℕ ↦ Set.Icc (-(n : ℝ)) n)
      (f := g) (fun _ ↦ measurableSet_Icc)
      (fun m n hmn ↦ Set.Icc_subset_Icc (by exact_mod_cast Int.neg_le_neg (Int.ofNat_le.mpr hmn))
        (by exact_mod_cast hmn)) (by rw [hunion]; exact hg_int.integrableOn)
    simpa [hunion] using ht
  obtain ⟨n, hn⟩ := ((htend_I.eventually (Ioi_mem_nhds (by linarith : I - ε / 2 < I))).and
    (Ici_mem_atTop 1)).exists
  let A : ℝ := (n : ℝ)
  have hA_pos : 0 < A := by dsimp [A]; exact_mod_cast Nat.succ_le_iff.mp hn.2
  have hI₁ : I - ε / 2 ≤ ∫ t in Set.Icc (-A) A, g t := hn.1.le
  let η : ℝ := 1 - ∫ t : ℝ, ν t * ‖x t‖ ^ 2
  have hη_pos : 0 < η := sub_pos.mpr hx_lt
  have hν_nonneg : ∀ t : ℝ, 0 ≤ ν t := continuous_nonneg_of_ae_pos hν_cont hν_pos
  have hI₂_le : ∫ t in Set.Icc (-A) A, ν t * ‖x t‖ ^ 2 ≤ 1 - η := by
    have hset := setIntegral_le_integral (s := Set.Icc (-A) A) hx_nu
      (.of_forall fun t ↦ mul_nonneg (hν_nonneg t) (sq_nonneg _))
    linarith
  obtain ⟨M_ν, hM_ν⟩ := (isCompact_Icc (a := -A) (b := A)).exists_bound_of_continuousOn
    (hν_cont.continuousOn : ContinuousOn ν (Set.Icc (-A) A))
  obtain ⟨M_μ, hM_μ⟩ := (isCompact_Icc (a := -A) (b := A)).exists_bound_of_continuousOn
    ((by fun_prop : Continuous fun t : ℝ ↦ ‖μ t‖ ^ 2).continuousOn :
      ContinuousOn (fun t ↦ ‖μ t‖ ^ 2) (Set.Icc (-A) A))
  let K_ν : ℝ := max M_ν 0 + 1; let K_μ : ℝ := max M_μ 0 + 1
  have hK_ν_pos : 0 < K_ν := by positivity
  have hK_μ_pos : 0 < K_μ := by positivity
  let ψ : ℝ → ℝ := fun t ↦ δ ^ 2 / (δ ^ 2 + ‖x t‖ ^ 2) * ‖x t‖ ^ 2
  have hx_sq_cont : Continuous fun t : ℝ ↦ ‖x t‖ ^ 2 := by fun_prop
  have hψ_cont : Continuous ψ := (continuous_const.div (continuous_const.add hx_sq_cont)
    fun t ↦ (add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (sq_nonneg _)).ne').mul hx_sq_cont
  let γ₁ : ℝ := η / (2 * A * K_ν); let γ₂ : ℝ := (ε / 2) / (2 * A * K_μ)
  have hγ₁_pos : 0 < γ₁ := div_pos hη_pos (by positivity)
  have hγ₂_pos : 0 < γ₂ := div_pos (half_pos hε) (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_spec⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := -A) (b := A)).uniformContinuousOn_of_continuous hx_sq_cont.continuousOn)
    γ₁ hγ₁_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂_spec⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := -A) (b := A)).uniformContinuousOn_of_continuous hψ_cont.continuousOn)
    γ₂ hγ₂_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (A / min δ₁ δ₂)
  have hN_pos : 0 < N := Nat.cast_pos.mp ((div_pos hA_pos (lt_min hδ₁_pos hδ₂_pos)).trans hN_gt)
  have hstep_lt : A / N < min δ₁ δ₂ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    linarith [(div_lt_iff₀ (lt_min hδ₁_pos hδ₂_pos)).mp hN_gt]
  let τ : Fin (2 * N) → ℝ := fun k ↦ ‖x (symBlockMidpoint A N k)‖
  have hτ_anti : Antitone τ := fun k₁ k₂ hk ↦ by
    dsimp [τ]; rw [← ae_even_eval hx_even (symBlockMidpoint A N k₁),
      ← ae_even_eval hx_even (symBlockMidpoint A N k₂)]
    exact hx_anti (abs_nonneg _) (abs_nonneg _) (abs_symBlockMidpoint_mono hA_pos.le N hk)
  have hν_le_K : ∀ t ∈ Set.Icc (-A) A, ν t ≤ K_ν := fun t ht ↦ by
    have hb := hM_ν t ht; rw [Real.norm_of_nonneg (hν_nonneg t)] at hb
    linarith [le_max_left M_ν 0]
  have hν_abs := symBlock_weighted_approx_abs_le hA_pos hN_pos
    (hstep_lt.trans_le (min_le_left _ _)) hK_ν_pos hγ₁_pos hν_cont hx_sq_cont hν_nonneg
    hν_le_K hδ₁_spec
  have hν_err : 2 * A * K_ν * γ₁ = η := by dsimp [γ₁]; field_simp [hA_pos.ne', hK_ν_pos.ne']
  have hν_bound : ∑ k : Fin (2 * N), symBlockNu ν A N k * τ k ^ 2 ≤ 1 := by
    have hle := (abs_le.mp (hν_err ▸ hν_abs)).1
    have hsum : ∑ k : Fin (2 * N), (∫ t in symBlock A N k, ν t) * ‖x (symBlockMidpoint A N k)‖ ^ 2 =
        ∑ k : Fin (2 * N), symBlockNu ν A N k * τ k ^ 2 := rfl
    linarith
  have hμ_le_K : ∀ t ∈ Set.Icc (-A) A, ‖μ t‖ ^ 2 ≤ K_μ := fun t ht ↦ by
    have hb := hM_μ t ht; rw [Real.norm_of_nonneg (sq_nonneg _)] at hb
    linarith [le_max_left M_μ 0]
  have hμ_abs := symBlock_weighted_approx_abs_le hA_pos hN_pos
    (hstep_lt.trans_le (min_le_right _ _)) hK_μ_pos hγ₂_pos
    (by fun_prop : Continuous fun t : ℝ ↦ ‖μ t‖ ^ 2) hψ_cont (fun _ ↦ sq_nonneg _)
    hμ_le_K hδ₂_spec
  have hμ_err : 2 * A * K_μ * γ₂ = ε / 2 := by dsimp [γ₂]; field_simp [hA_pos.ne', hK_μ_pos.ne']
  have hμ_int_eq : (∫ t in Set.Icc (-A) A, ‖μ t‖ ^ 2 * ψ t) = ∫ t in Set.Icc (-A) A, g t :=
    setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by dsimp [g, ψ]; ring
  have hμ_sum_eq : (∑ k : Fin (2 * N),
      (∫ t in symBlock A N k, ‖μ t‖ ^ 2) * ψ (symBlockMidpoint A N k)) =
      ∑ k : Fin (2 * N), δ ^ 2 / (δ ^ 2 + τ k ^ 2) * symBlockMuSq μ A N k * τ k ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [symBlockMuSq_def]; dsimp [ψ, τ]; ring
  have hμ_bound : I - ε ≤ ∑ k : Fin (2 * N),
      δ ^ 2 / (δ ^ 2 + τ k ^ 2) * symBlockMuSq μ A N k * τ k ^ 2 := by
    have hle := (abs_le.mp (hμ_err ▸ hμ_abs)).2; rw [hμ_int_eq, hμ_sum_eq] at hle; linarith
  exact (ENNReal.ofReal_le_ofReal hμ_bound).trans
    (lowerBound_finite_nonneg hν_cont hν_pos hμ_cont hA_pos hN_pos hδ hτ_anti
      (fun _ ↦ norm_nonneg _) hν_bound)

/-- Continuous even antitone lower bound `\eqref{Em}` for functions with weighted norm `< 1`. -/
theorem lowerBound_continuous_lt_one {ν : ℝ → ℝ} {μ : ℝ → ℂ} {δ : ℝ} {x : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    (hδ : 0 < δ)
    (hx_cont : Continuous fun t ↦ ‖x t‖) (hx_even : Function.Even fun t ↦ ‖x t‖)
    (hx_anti : AntitoneOn (fun t ↦ ‖x t‖) (Set.Ici 0))
    (hx_mem : MemLp x 2 volume) (hx_nu : Integrable (fun t ↦ ν t * ‖x t‖ ^ 2) volume)
    (hx_lt : ∫ t : ℝ, ν t * ‖x t‖ ^ 2 < 1) :
    ENNReal.ofReal (∫ t : ℝ, δ ^ 2 / (δ ^ 2 + ‖x t‖ ^ 2) * ‖μ t‖ ^ 2 * ‖x t‖ ^ 2) ≤
      optimalRecoveryErrorSq μ (weightedL2Ellipsoid ν) δ := by
  have hg_int := integrable_lowerBoundIntegrand hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
    hratio_anti hδ hx_cont hx_mem hx_nu
  let I : ℝ := ∫ t : ℝ, δ ^ 2 / (δ ^ 2 + ‖x t‖ ^ 2) * ‖μ t‖ ^ 2 * ‖x t‖ ^ 2
  have hsub : Tendsto (fun ε : ℝ ↦ I - ε) (𝓝[>] 0) (𝓝 I) := by
    simpa using ((tendsto_const_nhds (x := I)).sub tendsto_id).mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
  exact le_of_tendsto ((ENNReal.continuous_ofReal.continuousAt.tendsto).comp hsub)
    (eventually_nhdsWithin_of_forall fun _ hε ↦ continuous_lt_one_eps hν_cont hν_pos hμ_cont hδ
      hx_cont hx_even hx_anti hx_nu hx_lt hg_int hε)

/-- Continuous even antitone lower bound `\eqref{El}` for functions with weighted norm `≤ 1`. -/
theorem lowerBound_continuous_le_one {ν : ℝ → ℝ} {μ : ℝ → ℂ} {δ : ℝ} {x : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    (hδ : 0 < δ)
    (hx_cont : Continuous fun t ↦ ‖x t‖) (hx_even : Function.Even fun t ↦ ‖x t‖)
    (hx_anti : AntitoneOn (fun t ↦ ‖x t‖) (Set.Ici 0))
    (hx_mem : MemLp x 2 volume) (hx_nu : Integrable (fun t ↦ ν t * ‖x t‖ ^ 2) volume)
    (hx_le : ∫ t : ℝ, ν t * ‖x t‖ ^ 2 ≤ 1) :
    ENNReal.ofReal (∫ t : ℝ, δ ^ 2 / (δ ^ 2 + ‖x t‖ ^ 2) * ‖μ t‖ ^ 2 * ‖x t‖ ^ 2) ≤
      optimalRecoveryErrorSq μ (weightedL2Ellipsoid ν) δ := by
  let I : ℝ := ∫ t : ℝ, δ ^ 2 / (δ ^ 2 + ‖x t‖ ^ 2) * ‖μ t‖ ^ 2 * ‖x t‖ ^ 2
  have hg_int := integrable_lowerBoundIntegrand hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
    hratio_anti hδ hx_cont hx_mem hx_nu
  have hε_bound : ∀ ε > 0, ENNReal.ofReal ((1 + ε)⁻¹ * I) ≤
      optimalRecoveryErrorSq μ (weightedL2Ellipsoid ν) δ := fun ε hε ↦ by
    let c : ℝ := (Real.sqrt (1 + ε))⁻¹
    have h1e_pos : 0 < 1 + ε := by linarith
    have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr h1e_pos)
    have hc_sq : c ^ 2 = (1 + ε)⁻¹ := by dsimp [c]; rw [inv_pow, Real.sq_sqrt h1e_pos.le]
    let y : ℝ → ℂ := fun t ↦ (c : ℂ) * x t
    have hy_norm : ∀ t, ‖y t‖ = c * ‖x t‖ := fun t ↦ by
      dsimp [y]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    have hy_cont : Continuous fun t ↦ ‖y t‖ := by
      simp_rw [hy_norm]; exact continuous_const.mul hx_cont
    have hy_even : Function.Even fun t ↦ ‖y t‖ := fun t ↦ by
      have h := hx_even t; dsimp only at h ⊢; rw [hy_norm, hy_norm, h]
    have hy_anti : AntitoneOn (fun t ↦ ‖y t‖) (Set.Ici 0) := fun s hs t ht hst ↦ by
      dsimp only; rw [hy_norm, hy_norm]
      exact mul_le_mul_of_nonneg_left (hx_anti hs ht hst) hc_pos.le
    have hy_nu_eq : (fun t ↦ ν t * ‖y t‖ ^ 2) = fun t ↦ (1 + ε)⁻¹ * (ν t * ‖x t‖ ^ 2) := by
      ext t; rw [hy_norm, mul_pow, hc_sq]; ring
    have hy_nu : Integrable (fun t ↦ ν t * ‖y t‖ ^ 2) volume := hy_nu_eq ▸ hx_nu.const_mul _
    have hy_lt : ∫ t : ℝ, ν t * ‖y t‖ ^ 2 < 1 := by
      rw [hy_nu_eq, integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hx_le (inv_nonneg.mpr h1e_pos.le)).trans_lt
        (by rw [mul_one]; exact inv_lt_one_of_one_lt₀ (by linarith))
    have hy_g_int := integrable_lowerBoundIntegrand hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
      hratio_anti hδ hy_cont (hx_mem.const_smul (c : ℂ)) hy_nu
    have hy_int_mono : (1 + ε)⁻¹ * I ≤
        ∫ t : ℝ, δ ^ 2 / (δ ^ 2 + ‖y t‖ ^ 2) * ‖μ t‖ ^ 2 * ‖y t‖ ^ 2 := by
      dsimp [I]; rw [← integral_const_mul]
      refine integral_mono (hg_int.const_mul _) hy_g_int fun t ↦ ?_
      rw [hy_norm, mul_pow, hc_sq]
      have hden_pos : 0 < δ ^ 2 + (1 + ε)⁻¹ * ‖x t‖ ^ 2 := add_pos_of_pos_of_nonneg
        (sq_pos_of_pos hδ) (mul_nonneg (inv_nonneg.mpr h1e_pos.le) (sq_nonneg _))
      have hinv_le : (1 + ε)⁻¹ * ‖x t‖ ^ 2 ≤ ‖x t‖ ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ (by linarith))
      have hfrac_le : δ ^ 2 / (δ ^ 2 + ‖x t‖ ^ 2) ≤ δ ^ 2 / (δ ^ 2 + (1 + ε)⁻¹ * ‖x t‖ ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg δ) hden_pos (by linarith)
      calc
        (1 + ε)⁻¹ * (δ ^ 2 / (δ ^ 2 + ‖x t‖ ^ 2) * ‖μ t‖ ^ 2 * ‖x t‖ ^ 2)
          = (δ ^ 2 / (δ ^ 2 + ‖x t‖ ^ 2)) * (‖μ t‖ ^ 2 * ((1 + ε)⁻¹ * ‖x t‖ ^ 2)) := by ring
        _ ≤ (δ ^ 2 / (δ ^ 2 + (1 + ε)⁻¹ * ‖x t‖ ^ 2)) *
              (‖μ t‖ ^ 2 * ((1 + ε)⁻¹ * ‖x t‖ ^ 2)) := mul_le_mul_of_nonneg_right hfrac_le
            (mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr h1e_pos.le) (sq_nonneg _)))
        _ = δ ^ 2 / (δ ^ 2 + (1 + ε)⁻¹ * ‖x t‖ ^ 2) * ‖μ t‖ ^ 2 * ((1 + ε)⁻¹ * ‖x t‖ ^ 2) := by
          ring
    exact (ENNReal.ofReal_le_ofReal hy_int_mono).trans
      (lowerBound_continuous_lt_one hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
        hδ hy_cont hy_even hy_anti (hx_mem.const_smul (c : ℂ)) hy_nu hy_lt)
  have hmul : Tendsto (fun ε : ℝ ↦ (1 + ε)⁻¹ * I) (𝓝[>] 0) (𝓝 I) := by
    have h1 : Tendsto (fun ε : ℝ ↦ (1 + ε)⁻¹ * I) (𝓝 0) (𝓝 ((1 + 0)⁻¹ * I)) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_id).inv₀ (by norm_num)).mul
        tendsto_const_nhds
    simpa using h1.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
  exact le_of_tendsto ((ENNReal.continuous_ofReal.continuousAt.tendsto).comp hmul)
    (eventually_nhdsWithin_of_forall hε_bound)

/-- Lower bound `\eqref{El}` for bounded functions whose norm is continuous, even, and antitone
on `Set.Ioi 0`, obtained by continuous extension at `t = 0`. -/
theorem lowerBound_continuousOn_Ioi_le_one {ν : ℝ → ℝ} {μ : ℝ → ℂ} {δ : ℝ} {x : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    (hδ : 0 < δ)
    (hx_cont : ContinuousOn (fun t ↦ ‖x t‖) (Set.Ioi 0))
    (hx_even : Function.Even fun t ↦ ‖x t‖)
    (hx_anti : AntitoneOn (fun t ↦ ‖x t‖) (Set.Ioi 0))
    (hx_bdd : BddAbove (Set.range fun t ↦ ‖x t‖))
    (hx_mem : MemLp x 2 volume) (hx_nu : Integrable (fun t ↦ ν t * ‖x t‖ ^ 2) volume)
    (hx_le : ∫ t : ℝ, ν t * ‖x t‖ ^ 2 ≤ 1) :
    ENNReal.ofReal (∫ t : ℝ, δ ^ 2 / (δ ^ 2 + ‖x t‖ ^ 2) * ‖μ t‖ ^ 2 * ‖x t‖ ^ 2) ≤
      optimalRecoveryErrorSq μ (weightedL2Ellipsoid ν) δ := by
  let S : Set ℝ := (fun t : ℝ ↦ ‖x t‖) '' Set.Ioi 0
  have hS_ne : S.Nonempty := ⟨‖x 1‖, 1, zero_lt_one, rfl⟩
  have hS_bdd : BddAbove S := hx_bdd.mono (Set.image_subset_range _ _)
  let c : ℝ := sSup S
  have hc_ge : ∀ t > 0, ‖x t‖ ≤ c := fun t ht ↦ le_csSup hS_bdd ⟨t, ht, rfl⟩
  have hc_nonneg : 0 ≤ c := (norm_nonneg (x 1)).trans (hc_ge 1 zero_lt_one)
  let y : ℝ → ℂ := fun t ↦ if t = 0 then (c : ℂ) else x t
  have hy_zero : ‖y 0‖ = c := by simp [y, Real.norm_of_nonneg hc_nonneg]
  have hy_ne : ∀ {t : ℝ}, t ≠ 0 → ‖y t‖ = ‖x t‖ := fun ht ↦ by simp [y, ht]
  have hy_even : Function.Even fun t ↦ ‖y t‖ := fun t ↦ by
    dsimp only; by_cases ht : t = 0
    · subst ht; simp
    · have h := hx_even t; dsimp only at h; rw [hy_ne (neg_ne_zero.mpr ht), hy_ne ht, h]
  have hy_anti : AntitoneOn (fun t ↦ ‖y t‖) (Set.Ici 0) := fun s hs t ht hst ↦ by
    dsimp only; rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rcases eq_or_lt_of_le ht with rfl | ht_pos
      · exact le_rfl
      · rw [hy_zero, hy_ne ht_pos.ne']; exact hc_ge t ht_pos
    · have ht_pos : 0 < t := hs_pos.trans_le hst
      rw [hy_ne hs_pos.ne', hy_ne ht_pos.ne']; exact hx_anti hs_pos ht_pos hst
  have hy_cont : Continuous fun t ↦ ‖y t‖ := by
    rw [continuous_iff_continuousAt]; intro t₀; rcases lt_trichotomy t₀ 0 with ht₀ | rfl | ht₀
    · have h_at_neg : ContinuousAt (fun t ↦ ‖y t‖) (-t₀) :=
        (hx_cont.continuousAt (Ioi_mem_nhds (neg_pos.mpr ht₀))).congr
          ((eventually_of_mem (Ioi_mem_nhds (neg_pos.mpr ht₀)) fun _ ht ↦
            hy_ne (ne_of_gt ht)).mono fun _ h ↦ h.symm)
      exact (funext hy_even : (fun t ↦ ‖y (-t)‖) = (fun t ↦ ‖y t‖)) ▸
        h_at_neg.comp continuous_neg.continuousAt
    · rw [ContinuousAt, hy_zero, Metric.tendsto_nhds]; intro ε hε
      obtain ⟨_, ⟨t₁, ht₁_pos, rfl⟩, ht₁_gt⟩ :=
        exists_lt_of_lt_csSup hS_ne (by linarith : c - ε < c)
      rw [Metric.eventually_nhds_iff]; refine ⟨t₁, ht₁_pos, fun {t} hdist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at hdist; by_cases ht : t = 0
      · subst ht; rw [hy_zero, dist_self]; exact hε
      · rw [Real.dist_eq, hy_ne ht, ← ae_even_eval hx_even t]
        have hle_c := hc_ge |t| (abs_pos.mpr ht)
        have hge_t₁ := hx_anti (abs_pos.mpr ht) ht₁_pos hdist.le
        rw [abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩
    · exact (hx_cont.continuousAt (Ioi_mem_nhds ht₀)).congr
        ((eventually_of_mem (Ioi_mem_nhds ht₀) fun _ ht ↦ hy_ne (ne_of_gt ht)).mono
          fun _ h ↦ h.symm)
  have hae : y =ᵐ[volume] x := by filter_upwards [ae_ne_zero] with t ht; simp [y, ht]
  have hy_nu_ae : (fun t ↦ ν t * ‖y t‖ ^ 2) =ᵐ[volume] (fun t ↦ ν t * ‖x t‖ ^ 2) :=
    hae.mono fun t ht ↦ by dsimp only; rw [ht]
  have hy_g_ae : (fun t : ℝ ↦ δ ^ 2 / (δ ^ 2 + ‖y t‖ ^ 2) * ‖μ t‖ ^ 2 * ‖y t‖ ^ 2) =ᵐ[volume]
      (fun t : ℝ ↦ δ ^ 2 / (δ ^ 2 + ‖x t‖ ^ 2) * ‖μ t‖ ^ 2 * ‖x t‖ ^ 2) :=
    hae.mono fun t ht ↦ by dsimp only; rw [ht]
  rw [← integral_congr_ae hy_g_ae]
  exact lowerBound_continuous_le_one hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
    hδ hy_cont hy_even hy_anti (hx_mem.ae_eq hae.symm) (hx_nu.congr hy_nu_ae.symm)
    (by rw [integral_congr_ae hy_nu_ae]; exact hx_le)

end ContinuousLowerBounds

end Papers.arxiv_2405_11363
