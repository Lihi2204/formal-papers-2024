module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Susana N. Gomes,
   Marie-Therese Wolfram, "Steering opinion dynamics through control of social networks",
   arXiv:2404.09849 (v1), https://arxiv.org/abs/2404.09849. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09849.ControllabilityBasic

/-!
# Post-Gathering Switching Control for Non-Empty Networks (`arXiv:2404.09849v1`)

Formalizes `d₁`/`d₂` bounds, post-`T_R` switching control, exponential convergence via a spanning
parent forest to `{a, b}`, continuity of `G(T_{ab}, T_{ba})` (Lemma A.2), and intermediate-value
existence of consensus switching times `(T_{ab}, T_{ba})` (`arXiv:2404.09849v1`, Section 3.1 and
Appendix A), under standard Lean axioms.

## Source correspondence

- `main.tex` lines 311–318:
  `chainBoundD1`, `targetBoundD2`, and specification inequalities.
- `main.tex` lines 349–370:
  `nonEmptySwitchControl`, `nonEmptySwitchWeight`, `nonEmptyLimit`,
  `nonEmptyLimit_lt_of_large_T_ab`, `lt_nonEmptyLimit_of_large_T_ba`,
  `exists_nonEmptySwitch_reachesConsensusAt`.
- `main.tex` lines 678–758 (Lemma A.2 `\label{Lemma: G continuity}`):
  `continuousOn_nonEmptyLimit_left`, `continuousOn_nonEmptyLimit_right`.

## Formalization Notes

None in this module.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2404_09849

/-! ### 1. Explicit `d₁` and `d₂` Bounds -/

/-- Maximum ratio `(k_i(0) + k_{i+1}(0) - 2) / (r^* - |x_i(0) - x_{i+1}(0)|)` over consecutive
indices `i + 1 < N`, defaulting to `0` when `N ≤ 1`. -/
noncomputable def chainBoundD1 {N : ℕ} (φ : ℝ → ℝ) (x₀ : Fin N → ℝ)
    (w₀ : Fin N → Fin N → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin (N - 1))).Nonempty then Finset.univ.sup' h fun j ↦
    (inDegree w₀ ⟨j.1, Nat.lt_of_lt_pred j.2⟩ + inDegree w₀ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩
      - 2) / (rStar φ - |x₀ ⟨j.1, Nat.lt_of_lt_pred j.2⟩ -
      x₀ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩|) else 0
theorem chainBoundD1_def {N : ℕ} (φ : ℝ → ℝ) (x₀ : Fin N → ℝ) : chainBoundD1 φ x₀ = fun w₀ ↦
    if h : (Finset.univ : Finset (Fin (N - 1))).Nonempty then Finset.univ.sup' h fun j ↦
      (inDegree w₀ ⟨j.1, Nat.lt_of_lt_pred j.2⟩ + inDegree w₀ ⟨j.1 + 1,
        Nat.add_lt_of_lt_sub j.2⟩ - 2) / (rStar φ - |x₀ ⟨j.1, Nat.lt_of_lt_pred j.2⟩ -
        x₀ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩|) else 0 := by rfl
@[simp] theorem chainBoundD1_apply {N : ℕ} (φ : ℝ → ℝ) (x₀ : Fin N → ℝ) (w₀ : Fin N → Fin N → ℝ) :
    chainBoundD1 φ x₀ w₀ =
      if h : (Finset.univ : Finset (Fin (N - 1))).Nonempty then Finset.univ.sup' h fun j ↦
        (inDegree w₀ ⟨j.1, Nat.lt_of_lt_pred j.2⟩ + inDegree w₀ ⟨j.1 + 1,
          Nat.add_lt_of_lt_sub j.2⟩ - 2) / (rStar φ - |x₀ ⟨j.1, Nat.lt_of_lt_pred j.2⟩ -
          x₀ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩|) else 0 := by rfl
theorem le_chainBoundD1 {N : ℕ} (φ : ℝ → ℝ) (x₀ : Fin N → ℝ) (w₀ : Fin N → Fin N → ℝ) (i : ℕ)
    (hi : i + 1 < N) : (inDegree w₀ ⟨i, Nat.lt_of_succ_lt hi⟩ + inDegree w₀ ⟨i + 1, hi⟩ - 2) /
      (rStar φ - |x₀ ⟨i, Nat.lt_of_succ_lt hi⟩ - x₀ ⟨i + 1, hi⟩|) ≤ chainBoundD1 φ x₀ w₀ := by
  rw [chainBoundD1_apply, dite_eq_left ⟨⟨i, Nat.lt_sub_of_add_lt hi⟩, Finset.mem_univ _⟩]
  exact Finset.le_sup' (fun j : Fin (N - 1) ↦ (inDegree w₀ ⟨j.1, Nat.lt_of_lt_pred j.2⟩ +
    inDegree w₀ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ - 2) / (rStar φ -
      |x₀ ⟨j.1, Nat.lt_of_lt_pred j.2⟩ - x₀ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩|))
    (Finset.mem_univ ⟨i, Nat.lt_sub_of_add_lt hi⟩)
theorem chainBoundD1_nonneg {N : ℕ} {φ : ℝ → ℝ} {x₀ : Fin N → ℝ} {w₀ : Fin N → Fin N → ℝ}
    (hw₀ : IsNetworkWeight w₀) (hchain : IsRChain (rStar φ) x₀) : 0 ≤ chainBoundD1 φ x₀ w₀ := by
  by_cases hne : (Finset.univ : Finset (Fin (N - 1))).Nonempty
  · obtain ⟨j, _⟩ := hne; have h1 := Nat.add_lt_of_lt_sub j.isLt
    exact (div_nonneg (by linarith [hw₀.one_le_inDegree ⟨j.1, Nat.lt_of_succ_lt h1⟩,
        hw₀.one_le_inDegree ⟨j.1 + 1, h1⟩]) (abs_sub_comm (x₀ ⟨j.1, _⟩) (x₀ ⟨j.1 + 1, h1⟩) ▸
      sub_nonneg.mpr ((isRChain_iff.mp hchain).2 j.1 h1).le)).trans (le_chainBoundD1 _ _ _ _ h1)
  · simp [chainBoundD1_apply, hne]

/-- Maximum ratio `(k_i(0) - 1) / |x_i(0) - x^*|` over agents `i` with `x_i(0) ≠ x^*`,
defaulting to `0` when all initial opinions equal `x^*`. -/
noncomputable def targetBoundD2 {N : ℕ} (x₀ : Fin N → ℝ) (w₀ : Fin N → Fin N → ℝ)
    (x_star : ℝ) : ℝ :=
  sSup ((fun i : Fin N ↦ (inDegree w₀ i - 1) / |x₀ i - x_star|) '' {i : Fin N | x₀ i ≠ x_star})
theorem targetBoundD2_def {N : ℕ} (x₀ : Fin N → ℝ) (w₀ : Fin N → Fin N → ℝ) :
    targetBoundD2 x₀ w₀ = fun x_star ↦ sSup ((fun i : Fin N ↦
      (inDegree w₀ i - 1) / |x₀ i - x_star|) '' {i : Fin N | x₀ i ≠ x_star}) := by rfl
@[simp] theorem targetBoundD2_apply {N : ℕ} (x₀ : Fin N → ℝ) (w₀ : Fin N → Fin N → ℝ)
    (x_star : ℝ) : targetBoundD2 x₀ w₀ x_star = sSup ((fun i : Fin N ↦
      (inDegree w₀ i - 1) / |x₀ i - x_star|) '' {i : Fin N | x₀ i ≠ x_star}) := by rfl
theorem le_targetBoundD2 {N : ℕ} (x₀ : Fin N → ℝ) (w₀ : Fin N → Fin N → ℝ) (x_star : ℝ)
    {i : Fin N} (hi : x₀ i ≠ x_star) :
    (inDegree w₀ i - 1) / |x₀ i - x_star| ≤ targetBoundD2 x₀ w₀ x_star :=
  le_csSup (Set.toFinite _).bddAbove (Set.mem_image_of_mem _ hi)
theorem targetBoundD2_nonneg {N : ℕ} {x₀ : Fin N → ℝ} {w₀ : Fin N → Fin N → ℝ} {x_star : ℝ}
    (hw₀ : IsNetworkWeight w₀) : 0 ≤ targetBoundD2 x₀ w₀ x_star := Real.sSup_nonneg <| by
  rintro _ ⟨i, _, rfl⟩; exact div_nonneg (by linarith [hw₀.one_le_inDegree i]) (abs_nonneg _)

private lemma two_le_of_vecDiameter_pos {N : ℕ} {x₀ : Fin N → ℝ} (hD : 0 < vecDiameter x₀) :
    2 ≤ N := by
  by_contra hlt; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : N ≤ 1) with rfl | rfl
  · simp [vecDiameter_apply, vecMax_of_not_nonempty, vecMin_of_not_nonempty] at hD
  · obtain ⟨i, hi⟩ := exists_eq_vecMin x₀; obtain ⟨j, hj⟩ := exists_eq_vecMax x₀
    rw [vecDiameter_apply, ← hj, ← hi, Subsingleton.elim i j, sub_self] at hD; exact hD.false
private lemma pos_of_S_bound {N : ℕ} {φ : ℝ → ℝ} {x₀ : Fin N → ℝ} {w₀ : Fin N → Fin N → ℝ}
    {x_star R S : ℝ} (hN : 2 ≤ N) (hD : 0 < vecDiameter x₀) (hR : 0 < R)
    (hS : vecDiameter x₀ * max (chainBoundD1 φ x₀ w₀)
      (max (targetBoundD2 x₀ w₀ x_star) (4 * ((N : ℝ) - 1) / R)) < S) : 0 < S :=
  (mul_pos hD (lt_max_of_lt_right (lt_max_of_lt_right (div_pos (mul_pos zero_lt_four
    (sub_pos.mpr (by exact_mod_cast (by omega : 1 < N)))) hR)))).trans hS
private lemma mul_div_lt_of_le_S {d n den B S : ℝ} (hd : 0 ≤ d) (hden : 0 < den)
    (hS_pos : 0 < S) (hle : n / den ≤ B) (hS : d * B < S) : d * n / S < den := by
  have hlt := (mul_le_mul_of_nonneg_left hle hd).trans_lt hS
  rw [← mul_div_assoc, div_lt_iff₀ hden, mul_comm S] at hlt; exact (div_lt_iff₀ hS_pos).mpr hlt

theorem mul_inDegree_pair_div_lt_sub_of_chainBoundD1 {N : ℕ} {φ : ℝ → ℝ} {x₀ : Fin N → ℝ}
    {w₀ : Fin N → Fin N → ℝ} {x_star R S : ℝ} (hx₀ : IsAdmissibleInitial φ x₀ x_star)
    (hD : 0 < vecDiameter x₀) (hR : 0 < R) (hS : vecDiameter x₀ * max (chainBoundD1 φ x₀ w₀)
      (max (targetBoundD2 x₀ w₀ x_star) (4 * ((N : ℝ) - 1) / R)) < S) (i : ℕ) (hi : i + 1 < N) :
    vecDiameter x₀ * (inDegree w₀ ⟨i, Nat.lt_of_succ_lt hi⟩ + inDegree w₀ ⟨i + 1, hi⟩ - 2) / S <
      rStar φ - |x₀ ⟨i, Nat.lt_of_succ_lt hi⟩ - x₀ ⟨i + 1, hi⟩| :=
  mul_div_lt_of_le_S hD.le (abs_sub_comm (x₀ ⟨i, _⟩) (x₀ ⟨i + 1, hi⟩) ▸ sub_pos.mpr
    ((isRChain_iff.mp (isAdmissibleInitial_iff.mp hx₀).2.2.2).2 i hi))
    (pos_of_S_bound (two_le_of_vecDiameter_pos hD) hD hR hS)
    ((le_chainBoundD1 φ x₀ w₀ i hi).trans (le_max_left _ _)) hS
theorem mul_inDegree_sub_one_div_lt_abs_of_targetBoundD2 {N : ℕ} {φ : ℝ → ℝ} {x₀ : Fin N → ℝ}
    {w₀ : Fin N → Fin N → ℝ} {x_star R S : ℝ} (hD : 0 < vecDiameter x₀) (hR : 0 < R)
    (hS : vecDiameter x₀ * max (chainBoundD1 φ x₀ w₀)
      (max (targetBoundD2 x₀ w₀ x_star) (4 * ((N : ℝ) - 1) / R)) < S)
    {i : Fin N} (hi : x₀ i ≠ x_star) :
    vecDiameter x₀ * (inDegree w₀ i - 1) / S < |x₀ i - x_star| :=
  mul_div_lt_of_le_S hD.le (abs_pos.mpr (sub_ne_zero.mpr hi))
    (pos_of_S_bound (two_le_of_vecDiameter_pos hD) hD hR hS)
    ((le_targetBoundD2 x₀ w₀ x_star hi).trans ((le_max_left _ _).trans (le_max_right _ _))) hS
theorem mul_card_sub_one_div_lt_quarter_R {N : ℕ} {φ : ℝ → ℝ} {x₀ : Fin N → ℝ}
    {w₀ : Fin N → Fin N → ℝ} {x_star R S : ℝ} (hN : 2 ≤ N) (hD : 0 < vecDiameter x₀)
    (hR : 0 < R) (hS : vecDiameter x₀ * max (chainBoundD1 φ x₀ w₀)
      (max (targetBoundD2 x₀ w₀ x_star) (4 * ((N : ℝ) - 1) / R)) < S) :
    vecDiameter x₀ * ((N : ℝ) - 1) / S < R / 4 :=
  mul_div_lt_of_le_S hD.le (by positivity) (pos_of_S_bound hN hD hR hS) (by
    rw [div_div_eq_mul_div, mul_comm _ 4]; exact (le_max_right _ _).trans (le_max_right _ _)) hS

/-! ### 2. Post-`T_R` Switching Control and Explicit Weight Trajectory -/

/-- Closed-form single-edge memory weight switching from `u₁` on `[0, T]` to `u₂` on `(T, ∞)`. -/
noncomputable def switchMemoryWeight (s ℓ : ℝ → ℝ) (u₁ u₂ w₀ T t : ℝ) : ℝ :=
  if t ≤ T then constMemoryWeight s ℓ u₁ w₀ 0 t
  else constMemoryWeight s ℓ u₂ (constMemoryWeight s ℓ u₁ w₀ 0 T) T t
theorem switchMemoryWeight_def (s ℓ : ℝ → ℝ) (u₁ u₂ w₀ T : ℝ) :
    switchMemoryWeight s ℓ u₁ u₂ w₀ T = fun t ↦ if t ≤ T then constMemoryWeight s ℓ u₁ w₀ 0 t
      else constMemoryWeight s ℓ u₂ (constMemoryWeight s ℓ u₁ w₀ 0 T) T t := by rfl
@[simp] theorem switchMemoryWeight_apply (s ℓ : ℝ → ℝ) (u₁ u₂ w₀ T t : ℝ) :
    switchMemoryWeight s ℓ u₁ u₂ w₀ T t = if t ≤ T then constMemoryWeight s ℓ u₁ w₀ 0 t
      else constMemoryWeight s ℓ u₂ (constMemoryWeight s ℓ u₁ w₀ 0 T) T t := by rfl
private lemma switchMemoryWeight_of_le {s ℓ : ℝ → ℝ} {u₁ u₂ w₀ T t : ℝ} (ht : t ≤ T) :
    switchMemoryWeight s ℓ u₁ u₂ w₀ T t = constMemoryWeight s ℓ u₁ w₀ 0 t := by simp [ht]
private lemma switchMemoryWeight_of_gt {s ℓ : ℝ → ℝ} {u₁ u₂ w₀ T t : ℝ} (ht : T < t) :
    switchMemoryWeight s ℓ u₁ u₂ w₀ T t =
      constMemoryWeight s ℓ u₂ (constMemoryWeight s ℓ u₁ w₀ 0 T) T t := by simp [not_le.mpr ht]
private lemma switchMemoryWeight_mem_Icc {s ℓ : ℝ → ℝ} {u₁ u₂ w₀ T t : ℝ} (hs₁ : 0 ≤ s u₁)
    (hs₂ : 0 ≤ s u₂) (hℓ₁ : ℓ u₁ ∈ Icc (0 : ℝ) 1) (hℓ₂ : ℓ u₂ ∈ Icc (0 : ℝ) 1)
    (hw₀ : w₀ ∈ Icc (0 : ℝ) 1) (hT : 0 ≤ T) (ht : 0 ≤ t) :
    switchMemoryWeight s ℓ u₁ u₂ w₀ T t ∈ Icc (0 : ℝ) 1 := (le_or_gt t T).elim
  (fun h ↦ switchMemoryWeight_of_le h ▸ constMemoryWeight_mem_Icc hs₁ hℓ₁ hw₀ ht)
  fun h ↦ switchMemoryWeight_of_gt h ▸ constMemoryWeight_mem_Icc hs₂ hℓ₂
    (constMemoryWeight_mem_Icc hs₁ hℓ₁ hw₀ hT) h.le
private lemma continuous_constMemoryWeight (s ℓ : ℝ → ℝ) (u w₀ t₀ : ℝ) :
    Continuous (constMemoryWeight s ℓ u w₀ t₀) :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_constMemoryWeight _ _ _ _ _ r).continuousAt
private lemma continuous_switchMemoryWeight (s ℓ : ℝ → ℝ) (u₁ u₂ w₀ T : ℝ) :
    Continuous (switchMemoryWeight s ℓ u₁ u₂ w₀ T) := continuousOn_univ.mp <| by
  simpa only [Iic_union_Ici] using ((continuous_constMemoryWeight s ℓ u₁ w₀ 0).continuousOn.congr
    fun _ ↦ switchMemoryWeight_of_le).union_of_isClosed ((continuous_constMemoryWeight s ℓ u₂
    (constMemoryWeight s ℓ u₁ w₀ 0 T) T).continuousOn.congr fun _ ht ↦ (eq_or_lt_of_le ht).elim
    (fun h ↦ by subst h; simp) switchMemoryWeight_of_gt) isClosed_Iic isClosed_Ici
private lemma constMemoryWeight_int_eq (s ℓ : ℝ → ℝ) (u w₀ t₀ t : ℝ) :
    IntervalIntegrable (fun r ↦ memoryControl s ℓ u (constMemoryWeight s ℓ u w₀ t₀ r))
      volume t₀ t ∧ constMemoryWeight s ℓ u w₀ t₀ t = w₀ + ∫ r in t₀..t,
        memoryControl s ℓ u (constMemoryWeight s ℓ u w₀ t₀ r) :=
  have hc : Continuous fun r ↦ memoryControl s ℓ u (constMemoryWeight s ℓ u w₀ t₀ r) := by
    simp only [memoryControl_apply]
    exact continuous_const.mul (continuous_const.sub (continuous_constMemoryWeight _ _ _ _ _))
  have h := integral_eq_sub_of_hasDerivAt (fun r _ ↦ hasDerivAt_constMemoryWeight s ℓ u w₀ t₀ r)
    (hc.intervalIntegrable t₀ t)
  ⟨hc.intervalIntegrable t₀ t, by simp only [constMemoryWeight_self] at h; linarith⟩
private lemma switchMemoryWeight_int_eq {s ℓ : ℝ → ℝ} {u₁ u₂ w₀ T t : ℝ} (hT : 0 ≤ T)
    (ht : 0 ≤ t) : IntervalIntegrable (fun r ↦ memoryControl s ℓ (if r ≤ T then u₁ else u₂)
      (switchMemoryWeight s ℓ u₁ u₂ w₀ T r)) volume 0 t ∧ switchMemoryWeight s ℓ u₁ u₂ w₀ T t =
      w₀ + ∫ r in (0 : ℝ)..t, memoryControl s ℓ (if r ≤ T then u₁ else u₂)
        (switchMemoryWeight s ℓ u₁ u₂ w₀ T r) := by
  let F r := memoryControl s ℓ (if r ≤ T then u₁ else u₂) (switchMemoryWeight s ℓ u₁ u₂ w₀ T r)
  have hc1 {b} (hb : 0 ≤ b) (hbT : b ≤ T) : EqOn F (fun r ↦ memoryControl s ℓ u₁
      (constMemoryWeight s ℓ u₁ w₀ 0 r)) (uIoc 0 b) := fun r hr ↦ by
    rw [uIoc_of_le hb] at hr; simp [F, hr.2.trans hbT]
  rcases le_or_gt t T with htT | hTt
  · obtain ⟨hi, he⟩ := constMemoryWeight_int_eq s ℓ u₁ w₀ 0 t
    exact ⟨hi.congr (hc1 ht htT).symm, by rw [switchMemoryWeight_of_le htT, he,
      integral_congr_ae (ae_of_all _ (hc1 ht htT))]⟩
  · have hc2 : EqOn F (fun r ↦ memoryControl s ℓ u₂ (constMemoryWeight s ℓ u₂
        (constMemoryWeight s ℓ u₁ w₀ 0 T) T r)) (uIoc T t) := fun r hr ↦ by
      rw [uIoc_of_le hTt.le] at hr; simp [F, not_le.mpr hr.1]
    obtain ⟨hi1, he1⟩ := constMemoryWeight_int_eq s ℓ u₁ w₀ 0 T
    obtain ⟨hi2, he2⟩ := constMemoryWeight_int_eq s ℓ u₂ (constMemoryWeight s ℓ u₁ w₀ 0 T) T t
    have h1 := hi1.congr (hc1 hT le_rfl).symm; have h2 := hi2.congr hc2.symm
    exact ⟨h1.trans h2, by rw [switchMemoryWeight_of_gt hTt,
      ← integral_add_adjacent_intervals h1 h2, integral_congr_ae (ae_of_all _ (hc1 hT le_rfl)),
      integral_congr_ae (ae_of_all _ hc2)]; linarith⟩
private lemma abs_constMemoryWeight_sub_init_le {s ℓ : ℝ → ℝ} {u₀ w₁ T₁ T₂ r : ℝ}
    (hs : 0 ≤ s u₀) (hℓ : ℓ u₀ ∈ Icc (0 : ℝ) 1) (hw₁ : w₁ ∈ Icc (0 : ℝ) 1) (hr₁ : T₁ ≤ r)
    (hr₂ : r ≤ T₂) : |constMemoryWeight s ℓ u₀ w₁ T₁ r - w₁| ≤ s u₀ * (T₂ - T₁) := by
  have he0 : 0 ≤ 1 - Real.exp (-s u₀ * (r - T₁)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  rw [constMemoryWeight_apply, show ℓ u₀ + (w₁ - ℓ u₀) * Real.exp (-s u₀ * (r - T₁)) - w₁ =
    (ℓ u₀ - w₁) * (1 - Real.exp (-s u₀ * (r - T₁))) by ring, abs_mul, abs_of_nonneg he0]
  exact (mul_le_mul (abs_le.mpr ⟨by linarith [hℓ.1, hw₁.2], by linarith [hℓ.2, hw₁.1]⟩)
    (by nlinarith [Real.add_one_le_exp (-s u₀ * (r - T₁))]) he0 zero_le_one).trans_eq (one_mul _)
private lemma abs_switchMemoryWeight_sub_le {s ℓ : ℝ → ℝ} {u₁ u₂ w₀ T₁ T₂ t : ℝ}
    (hs₁ : 0 ≤ s u₁) (hs₂ : 0 ≤ s u₂) (hℓ₁ : ℓ u₁ ∈ Icc (0 : ℝ) 1)
    (hℓ₂ : ℓ u₂ ∈ Icc (0 : ℝ) 1) (hw₀ : w₀ ∈ Icc (0 : ℝ) 1) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) :
    |switchMemoryWeight s ℓ u₁ u₂ w₀ T₁ t - switchMemoryWeight s ℓ u₁ u₂ w₀ T₂ t| ≤
      (s u₁ + s u₂) * |T₁ - T₂| := by
  wlog h12 : T₁ ≤ T₂ generalizing T₁ T₂
  · rw [abs_sub_comm, abs_sub_comm T₁ T₂]; exact this hT₂ hT₁ (le_of_not_ge h12)
  rw [abs_sub_comm T₁ T₂, abs_of_nonneg (sub_nonneg.mpr h12)]
  set w₁ := constMemoryWeight s ℓ u₁ w₀ 0 T₁
  have hw₁ := constMemoryWeight_mem_Icc hs₁ hℓ₁ hw₀ hT₁
  have hmid r (hr : r ∈ Icc T₁ T₂) : |switchMemoryWeight s ℓ u₁ u₂ w₀ T₁ r -
      switchMemoryWeight s ℓ u₁ u₂ w₀ T₂ r| ≤ (s u₁ + s u₂) * (T₂ - T₁) := by
    rw [switchMemoryWeight_of_le hr.2]; refine (abs_sub_le _ w₁ _).trans ?_
    have h1 : |switchMemoryWeight s ℓ u₁ u₂ w₀ T₁ r - w₁| ≤ s u₂ * (T₂ - T₁) := by
      rcases eq_or_lt_of_le hr.1 with rfl | h
      · rw [switchMemoryWeight_of_le le_rfl, sub_self, abs_zero]; positivity
      exact switchMemoryWeight_of_gt h ▸ abs_constMemoryWeight_sub_init_le hs₂ hℓ₂ hw₁ hr.1 hr.2
    rw [abs_sub_comm w₁, ← constMemoryWeight_comp s ℓ u₁ w₀ 0 T₁ r]
    linarith [abs_constMemoryWeight_sub_init_le hs₁ hℓ₁ hw₁ hr.1 hr.2]
  rcases eq_or_lt_of_le h12 with rfl | hlt; · simp
  rcases le_or_gt t T₁ with ht1 | ht1
  · rw [switchMemoryWeight_of_le ht1, switchMemoryWeight_of_le (ht1.trans h12), sub_self,
      abs_zero]; positivity
  rcases le_or_gt t T₂ with ht2 | ht2; · exact hmid t ⟨ht1.le, ht2⟩
  rw [show switchMemoryWeight s ℓ u₁ u₂ w₀ T₁ t - switchMemoryWeight s ℓ u₁ u₂ w₀ T₂ t =
    (switchMemoryWeight s ℓ u₁ u₂ w₀ T₁ T₂ - switchMemoryWeight s ℓ u₁ u₂ w₀ T₂ T₂) *
      Real.exp (-s u₂ * (t - T₂)) by
    rw [switchMemoryWeight_of_gt (h12.trans_lt ht2), switchMemoryWeight_of_gt ht2,
      switchMemoryWeight_of_gt hlt, switchMemoryWeight_of_le le_rfl, ← constMemoryWeight_comp s ℓ
        u₂ (constMemoryWeight s ℓ u₁ w₀ 0 T₁) T₁ T₂ t]
    simp only [constMemoryWeight_apply]; ring, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith))).trans (hmid T₂ ⟨h12, le_rfl⟩)
private lemma le_switchMemoryWeight_of_add_one_le {s ℓ : ℝ → ℝ} {u₁ u₂ w₀ T t : ℝ}
    (hs₁ : 0 ≤ s u₁) (hs₂ : 0 < s u₂) (hℓ₁ : ℓ u₁ ∈ Icc (0 : ℝ) 1) (hℓ₂ : 0 ≤ ℓ u₂)
    (hw₀ : w₀ ∈ Icc (0 : ℝ) 1) (hT : 0 ≤ T) (ht : T + 1 ≤ t) :
    (1 - Real.exp (-s u₂)) * ℓ u₂ ≤ switchMemoryWeight s ℓ u₁ u₂ w₀ T t := by
  rw [switchMemoryWeight_of_gt (by linarith), constMemoryWeight_apply]
  nlinarith [(constMemoryWeight_mem_Icc hs₁ hℓ₁ hw₀ hT).1, Real.exp_pos (-s u₂ * (t - T)),
    Real.exp_le_exp.mpr (by nlinarith : -s u₂ * (t - T) ≤ -s u₂)]

private noncomputable def edgeCtrl {N : ℕ} (sw : Bool) (up um : ℝ) (a b : Fin N)
    (par : Fin N → Fin N) (Tab Tba t : ℝ) (i j : Fin N) : ℝ :=
  if sw = true ∧ i = a ∧ j = b then if t ≤ Tab then um else up else
  if i = b ∧ j = a then if t ≤ Tba then um else up else
  if i ≠ a ∧ i ≠ b ∧ j = par i then 0 else um
private noncomputable def edgeWt {N : ℕ} (sw : Bool) (s ℓ : ℝ → ℝ) (up um : ℝ) (a b : Fin N)
    (par : Fin N → Fin N) (Tab Tba : ℝ) (w₀ : Fin N → Fin N → ℝ) (t : ℝ) (i j : Fin N) : ℝ :=
  if i = j then 1 else if sw = true ∧ i = a ∧ j = b then switchMemoryWeight s ℓ um up (w₀ a b)
    Tab t else if i = b ∧ j = a then switchMemoryWeight s ℓ um up (w₀ b a) Tba t else
  if i ≠ a ∧ i ≠ b ∧ j = par i then w₀ i (par i) else constMemoryWeight s ℓ um (w₀ i j) 0 t
private lemma edgeWt_zero {N : ℕ} (sw : Bool) (s ℓ : ℝ → ℝ) (up um : ℝ) (a b : Fin N)
    (par : Fin N → Fin N) {Tab Tba : ℝ} (hTab : 0 ≤ Tab) (hTba : 0 ≤ Tba)
    {w₀ : Fin N → Fin N → ℝ} (hw₀ : IsNetworkWeight w₀) :
    edgeWt sw s ℓ up um a b par Tab Tba w₀ 0 = w₀ := by
  ext i j; simp only [edgeWt]; split_ifs <;> simp_all [hw₀.diag]
private lemma isControlledODE_edge {N : ℕ} (sw : Bool) {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {s ℓ : ℝ → ℝ} {up um : ℝ} {x₀ : Fin N → ℝ}
    (hx₀ : IsBoundedOpinion x₀) {w₀ : Fin N → Fin N → ℝ} (hw₀ : IsNetworkWeight w₀)
    (a b : Fin N) (par : Fin N → Fin N) (hs0 : s 0 = 0) (hsp : 0 ≤ s up)
    (hℓp : ℓ up ∈ Icc (0 : ℝ) 1) (hsm : 0 ≤ s um) (hℓm : ℓ um ∈ Icc (0 : ℝ) 1)
    {Tab Tba : ℝ} (hTab : 0 ≤ Tab) (hTba : 0 ≤ Tba) :
    IsControlledODESolution φ (memoryControl s ℓ) (edgeCtrl sw up um a b par Tab Tba)
      (opinionTrajectory φ (edgeWt sw s ℓ up um a b par Tab Tba w₀) x₀)
      (edgeWt sw s ℓ up um a b par Tab Tba w₀) :=
  isControlledODESolution_opinionTrajectory hφ _ hx₀ (fun t ht ↦ isNetworkWeight_iff.mpr
    ⟨fun i j ↦ by
      have hw := (isNetworkWeight_iff.mp hw₀).1; simp only [edgeWt]; split_ifs
      exacts [⟨zero_le_one, le_rfl⟩, switchMemoryWeight_mem_Icc hsm hsp hℓm hℓp (hw a b) hTab ht,
        switchMemoryWeight_mem_Icc hsm hsp hℓm hℓp (hw b a) hTba ht, hw i (par i),
        constMemoryWeight_mem_Icc hsm hℓm (hw i j) ht], fun i ↦ by simp [edgeWt]⟩)
    (fun i j ↦ by simp only [edgeWt]; split_ifs; exacts [continuousOn_const,
      (continuous_switchMemoryWeight _ _ _ _ _ _).continuousOn,
      (continuous_switchMemoryWeight _ _ _ _ _ _).continuousOn, continuousOn_const,
      (continuous_constMemoryWeight _ _ _ _ _).continuousOn])
    (fun t ht i j hij ↦ by
      rw [congrFun (congrFun (edgeWt_zero sw s ℓ up um a b par hTab hTba hw₀) i) j]
      simp only [edgeCtrl, edgeWt, hij, ↓reduceIte]; split_ifs with h1 h2 h3 <;>
        [exact h1.2.1 ▸ h1.2.2 ▸ switchMemoryWeight_int_eq hTab ht;
         exact h2.1 ▸ h2.2 ▸ switchMemoryWeight_int_eq hTba ht;
         (rw [h3.2.2]; simp [memoryControl_apply, hs0]);
         exact constMemoryWeight_int_eq s ℓ um (w₀ i j) 0 t])

/-- Post-`T_R` switching control taking values in `{0, u_plus, u_minus}`: switches `(a, b)`
and `(b, a)` from `u_minus` to `u_plus` at times `T_ab` and `T_ba`, freezes `(i, parent i)` at
`0` for `i ≠ a, b`, and erases all other edges with `u_minus`. -/
noncomputable def nonEmptySwitchControl {N : ℕ} (u_plus u_minus : ℝ) (a b : Fin N)
    (parent : Fin N → Fin N) (T_ab T_ba t : ℝ) (i j : Fin N) : ℝ :=
  if i = a ∧ j = b then if t ≤ T_ab then u_minus else u_plus else
  if i = b ∧ j = a then if t ≤ T_ba then u_minus else u_plus else
  if i ≠ a ∧ i ≠ b ∧ j = parent i then 0 else u_minus
theorem nonEmptySwitchControl_def {N : ℕ} (u_plus u_minus : ℝ) (a b : Fin N)
    (parent : Fin N → Fin N) (T_ab T_ba : ℝ) : nonEmptySwitchControl u_plus u_minus a b parent
      T_ab T_ba = fun t i j ↦ if i = a ∧ j = b then if t ≤ T_ab then u_minus else u_plus else
      if i = b ∧ j = a then if t ≤ T_ba then u_minus else u_plus else
      if i ≠ a ∧ i ≠ b ∧ j = parent i then 0 else u_minus := by rfl
@[simp] theorem nonEmptySwitchControl_apply {N : ℕ} (u_plus u_minus : ℝ) (a b : Fin N)
    (parent : Fin N → Fin N) (T_ab T_ba t : ℝ) (i j : Fin N) : nonEmptySwitchControl u_plus
      u_minus a b parent T_ab T_ba t i j = if i = a ∧ j = b then if t ≤ T_ab then u_minus
      else u_plus else if i = b ∧ j = a then if t ≤ T_ba then u_minus else u_plus else
      if i ≠ a ∧ i ≠ b ∧ j = parent i then 0 else u_minus := by rfl
theorem nonEmptySwitchControl_mem {N : ℕ} (u_plus u_minus : ℝ) (a b : Fin N)
    (parent : Fin N → Fin N) (T_ab T_ba t : ℝ) (i j : Fin N) : nonEmptySwitchControl u_plus
      u_minus a b parent T_ab T_ba t i j ∈ ({0, u_plus, u_minus} : Set ℝ) := by
  rw [nonEmptySwitchControl_apply]; split_ifs <;> simp

/-- Explicit network weight trajectory induced by `nonEmptySwitchControl` under
`memoryControl s ℓ` starting from `w₀`. -/
noncomputable def nonEmptySwitchWeight {N : ℕ} (s ℓ : ℝ → ℝ) (u_plus u_minus : ℝ)
    (a b : Fin N) (parent : Fin N → Fin N) (T_ab T_ba : ℝ) (w₀ : Fin N → Fin N → ℝ)
    (t : ℝ) (i j : Fin N) : ℝ :=
  if i = j then 1 else if i = a ∧ j = b then switchMemoryWeight s ℓ u_minus u_plus (w₀ a b) T_ab t
  else if i = b ∧ j = a then switchMemoryWeight s ℓ u_minus u_plus (w₀ b a) T_ba t else
  if i ≠ a ∧ i ≠ b ∧ j = parent i then w₀ i (parent i) else
    constMemoryWeight s ℓ u_minus (w₀ i j) 0 t
theorem nonEmptySwitchWeight_def {N : ℕ} (s ℓ : ℝ → ℝ) (u_plus u_minus : ℝ) (a b : Fin N)
    (parent : Fin N → Fin N) (T_ab T_ba : ℝ) (w₀ : Fin N → Fin N → ℝ) :
    nonEmptySwitchWeight s ℓ u_plus u_minus a b parent T_ab T_ba w₀ = fun t i j ↦ if i = j then 1
      else if i = a ∧ j = b then switchMemoryWeight s ℓ u_minus u_plus (w₀ a b) T_ab t else
      if i = b ∧ j = a then switchMemoryWeight s ℓ u_minus u_plus (w₀ b a) T_ba t else
      if i ≠ a ∧ i ≠ b ∧ j = parent i then w₀ i (parent i) else
      constMemoryWeight s ℓ u_minus (w₀ i j) 0 t := by rfl
@[simp] theorem nonEmptySwitchWeight_apply {N : ℕ} (s ℓ : ℝ → ℝ) (u_plus u_minus : ℝ)
    (a b : Fin N) (parent : Fin N → Fin N) (T_ab T_ba : ℝ) (w₀ : Fin N → Fin N → ℝ) (t : ℝ)
    (i j : Fin N) : nonEmptySwitchWeight s ℓ u_plus u_minus a b parent T_ab T_ba w₀ t i j =
      if i = j then 1 else if i = a ∧ j = b then switchMemoryWeight s ℓ u_minus u_plus (w₀ a b)
        T_ab t else if i = b ∧ j = a then switchMemoryWeight s ℓ u_minus u_plus (w₀ b a) T_ba t
      else if i ≠ a ∧ i ≠ b ∧ j = parent i then w₀ i (parent i) else
      constMemoryWeight s ℓ u_minus (w₀ i j) 0 t := by rfl
private lemma nonEmptySwitchWeight_eq_edge {N : ℕ} (s ℓ : ℝ → ℝ) (u_plus u_minus : ℝ)
    (a b : Fin N) (parent : Fin N → Fin N) (T_ab T_ba : ℝ) (w₀ : Fin N → Fin N → ℝ) :
    nonEmptySwitchWeight s ℓ u_plus u_minus a b parent T_ab T_ba w₀ =
      edgeWt true s ℓ u_plus u_minus a b parent T_ab T_ba w₀ := by
  ext t i j; simp [nonEmptySwitchWeight_apply, edgeWt]
theorem nonEmptySwitchWeight_swap {N : ℕ} (s ℓ : ℝ → ℝ) (u_plus u_minus : ℝ) {a b : Fin N}
    (hab : a ≠ b) (parent : Fin N → Fin N) (T_ab T_ba : ℝ) (w₀ : Fin N → Fin N → ℝ) :
    nonEmptySwitchWeight s ℓ u_plus u_minus b a parent T_ba T_ab w₀ =
      nonEmptySwitchWeight s ℓ u_plus u_minus a b parent T_ab T_ba w₀ := by
  ext t i j; simp only [nonEmptySwitchWeight_apply]
  split_ifs <;> simp_all [and_left_comm]
theorem isControlledODESolution_nonEmptySwitch {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {s ℓ : ℝ → ℝ} {u_plus u_minus : ℝ} {x₀ : Fin N → ℝ}
    (hx₀ : IsBoundedOpinion x₀) {w₀ : Fin N → Fin N → ℝ} (hw₀ : IsNetworkWeight w₀)
    (a b : Fin N) (parent : Fin N → Fin N) (hs0 : s 0 = 0) (hs_plus : 0 ≤ s u_plus)
    (hℓ_plus : ℓ u_plus ∈ Icc (0 : ℝ) 1) (hs_minus : 0 ≤ s u_minus)
    (hℓ_minus : ℓ u_minus ∈ Icc (0 : ℝ) 1) {T_ab T_ba : ℝ} (hTab : 0 ≤ T_ab) (hTba : 0 ≤ T_ba) :
    let u := nonEmptySwitchControl u_plus u_minus a b parent T_ab T_ba
    let w := nonEmptySwitchWeight s ℓ u_plus u_minus a b parent T_ab T_ba w₀
    IsControlledODESolution φ (memoryControl s ℓ) u (opinionTrajectory φ w x₀) w :=
  (show nonEmptySwitchControl u_plus u_minus a b parent T_ab T_ba = edgeCtrl true u_plus u_minus
    a b parent T_ab T_ba from by ext t i j; simp [edgeCtrl]) ▸ nonEmptySwitchWeight_eq_edge .. ▸
    isControlledODE_edge true hφ hx₀ hw₀ a b parent hs0 hs_plus hℓ_plus hs_minus hℓ_minus
      hTab hTba

/-- Explicit network weight trajectory where `(a, b)` stays under `u_minus` forever (`T_ab = ∞`)
while `(b, a)` switches to `u_plus` at `T_ba`. -/
noncomputable def nonEmptyFreeABWeight {N : ℕ} (s ℓ : ℝ → ℝ) (u_plus u_minus : ℝ)
    (a b : Fin N) (parent : Fin N → Fin N) (T_ba : ℝ) (w₀ : Fin N → Fin N → ℝ)
    (t : ℝ) (i j : Fin N) : ℝ :=
  if i = j then 1 else if i = b ∧ j = a then switchMemoryWeight s ℓ u_minus u_plus (w₀ b a) T_ba t
  else if i ≠ a ∧ i ≠ b ∧ j = parent i then w₀ i (parent i) else
    constMemoryWeight s ℓ u_minus (w₀ i j) 0 t
theorem nonEmptyFreeABWeight_def {N : ℕ} (s ℓ : ℝ → ℝ) (u_plus u_minus : ℝ) (a b : Fin N)
    (parent : Fin N → Fin N) (T_ba : ℝ) (w₀ : Fin N → Fin N → ℝ) :
    nonEmptyFreeABWeight s ℓ u_plus u_minus a b parent T_ba w₀ = fun t i j ↦ if i = j then 1 else
      if i = b ∧ j = a then switchMemoryWeight s ℓ u_minus u_plus (w₀ b a) T_ba t else
      if i ≠ a ∧ i ≠ b ∧ j = parent i then w₀ i (parent i) else
      constMemoryWeight s ℓ u_minus (w₀ i j) 0 t := by rfl
@[simp] theorem nonEmptyFreeABWeight_apply {N : ℕ} (s ℓ : ℝ → ℝ) (u_plus u_minus : ℝ)
    (a b : Fin N) (parent : Fin N → Fin N) (T_ba : ℝ) (w₀ : Fin N → Fin N → ℝ) (t : ℝ)
    (i j : Fin N) : nonEmptyFreeABWeight s ℓ u_plus u_minus a b parent T_ba w₀ t i j =
      if i = j then 1 else if i = b ∧ j = a then switchMemoryWeight s ℓ u_minus u_plus (w₀ b a)
        T_ba t else if i ≠ a ∧ i ≠ b ∧ j = parent i then w₀ i (parent i) else
      constMemoryWeight s ℓ u_minus (w₀ i j) 0 t := by rfl
private lemma nonEmptyFreeABWeight_eq_edge {N : ℕ} (s ℓ : ℝ → ℝ) (u_plus u_minus : ℝ)
    (a b : Fin N) (parent : Fin N → Fin N) (T_ba : ℝ) (w₀ : Fin N → Fin N → ℝ) :
    nonEmptyFreeABWeight s ℓ u_plus u_minus a b parent T_ba w₀ =
      edgeWt false s ℓ u_plus u_minus a b parent 0 T_ba w₀ := by
  ext t i j; simp [nonEmptyFreeABWeight_apply, edgeWt]

/-! ### 3. Exponential Convergence and Limit `G(T_ab, T_ba)` -/

private lemma tendsto_const_mul_exp_neg (C : ℝ) {μ : ℝ} (hμ : 0 < μ) (t₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ C * Real.exp (-μ * (t - t₀))) atTop (𝓝 0) := by
  simpa only [Function.comp_def, id_eq, sub_eq_add_neg, neg_mul, mul_zero] using
    (tendsto_const_nhds (x := C)).mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_atTop_add_const_right atTop (-t₀) tendsto_id).const_mul_atTop hμ))
private lemma exp_mono_le {C μ₁ μ₂ t₀ t : ℝ} (hC : 0 ≤ C) (hμ : μ₁ ≤ μ₂) (ht : t₀ ≤ t) :
    C * Real.exp (-μ₂ * (t - t₀)) ≤ C * Real.exp (-μ₁ * (t - t₀)) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sub_nonneg.mpr ht])) hC
private noncomputable def hubTrackB (N : ℕ) (w_min S : ℝ) : ℕ → ℝ
  | 0 => let α := w_min / N; let c := 2 + 8 * N / α; c + (c + 2 * N) / min (α / 2) S
  | m + 1 => max (hubTrackB N w_min S m) (2 + 2 * (hubTrackB N w_min S m + 2 * N) / (w_min / N))
private lemma hubTrackB_pos {N : ℕ} {w_min S : ℝ} (hN : (0 : ℝ) < N) (hw : 0 < w_min)
    (hS : 0 < S) (m : ℕ) : 0 < hubTrackB N w_min S m := by
  induction m <;> [(dsimp [hubTrackB]; positivity); exact lt_of_lt_of_le ‹_› (le_max_left _ _)]
private lemma abs_sub_mem_Icc_two_loc {N : ℕ} {x : Fin N → ℝ} (hx : IsBoundedOpinion x)
    (i j : Fin N) : |x j - x i| ∈ Icc (0 : ℝ) 2 := have h := isBoundedOpinion_iff.mp hx
  ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(h j).1, (h i).2], by linarith [(h j).2, (h i).1]⟩⟩
private lemma opinionDrift_split_pair {N : ℕ} {φ : ℝ → ℝ} (w : Fin N → Fin N → ℝ)
    (x : Fin N → ℝ) {p q : Fin N} (hpq : p ≠ q) (hphi : ∀ j : Fin N, φ |x j - x p| = 1) :
    opinionDrift φ w x p = (w p q / inDegree w p) * (x q - x p) +
      (1 / inDegree w p) * ∑ j ∈ (Finset.univ.erase p).erase q, w p j * (x j - x p) := by
  rw [opinionDrift_eq_sum_erase, ← Finset.add_sum_erase _ _
    (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
    Finset.sum_congr rfl fun j _ ↦ by rw [hphi j, mul_one], hphi q]; ring
private lemma hub_rem_bound {N : ℕ} {w : Fin N → Fin N → ℝ} {x : Fin N → ℝ}
    (hwt : IsNetworkWeight w) (hxt : IsBoundedOpinion x) (p q : Fin N) {S dt : ℝ}
    (hp : ∀ j : Fin N, j ≠ p → j ≠ q → w p j ≤ Real.exp (-S * dt)) :
    |(1 / inDegree w p) * ∑ j ∈ (Finset.univ.erase p).erase q, w p j * (x j - x p)| ≤
      2 * N * Real.exp (-S * dt) := by
  rw [abs_mul, abs_of_pos (one_div_pos.mpr (hwt.inDegree_pos p))]
  refine (mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀ (hwt.one_le_inDegree p)
    (hwt.inDegree_pos p).le)).trans ((Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_card_nsmul _ _ (2 * Real.exp (-S * dt)) fun j hj ↦ by
        rw [abs_mul, abs_of_nonneg (hwt.nonneg p j)]
        exact (mul_le_mul (hp j (Finset.ne_of_mem_erase (Finset.mem_erase.mp hj).2)
          (Finset.ne_of_mem_erase hj)) (abs_sub_mem_Icc_two_loc hxt p j).2 (abs_nonneg _)
          (Real.exp_pos _).le).trans_eq (by ring)).trans <| by
        have hc : (((Finset.univ.erase p).erase q).card : ℝ) ≤ N :=
          Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
        rw [nsmul_eq_mul]; nlinarith [Real.exp_pos (-S * dt)])

private lemma exists_limit_of_abs_hasDerivWithinAt_le_exp {f f' : ℝ → ℝ} {T₀ M μ : ℝ}
    (hT₀ : 0 ≤ T₀) (hM : 0 ≤ M) (hμ : 0 < μ) (hf_c : ContinuousOn f (Ici 0))
    (hf_d : ∀ s ≥ 0, HasDerivWithinAt f (f' s) (Ici 0) s)
    (hf_b : ∀ s ≥ T₀, |f' s| ≤ M * Real.exp (-μ * (s - T₀)))
    (hf_i : ∀ t ≥ 0, f t ∈ Icc (-1 : ℝ) 1) : ∃ c ∈ Icc (-1 : ℝ) 1,
      ∀ t ≥ T₀, |f t - c| ≤ (M / μ) * Real.exp (-μ * (t - T₀)) := by
  let E s := (M / μ) * Real.exp (-μ * (s - T₀))
  have hdiff t₁ t₂ (ht₁ : T₀ ≤ t₁) (h12 : t₁ ≤ t₂) : |f t₂ - f t₁| ≤ E t₁ := by
    have hs σ (hσ : σ = 1 ∨ σ = -1) : σ * (f t₂ - f t₁) ≤ E t₁ := by
      have hm := sub_le_mul_of_hasDerivWithinAt_Ici (g := fun s ↦ σ * f s + E s)
        (g' := fun s ↦ σ * f' s + -M * Real.exp (-μ * (s - T₀))) (C := 0) (hT₀.trans ht₁) h12
        ((continuousOn_const.mul (hf_c.mono fun _ (hr : _ ∈ Icc t₁ t₂) ↦
          (hT₀.trans ht₁).trans hr.1)).add (Continuous.continuousOn (by fun_prop)))
        (fun s hs ↦ ((hf_d s ((hT₀.trans ht₁).trans hs.1.le)).const_mul σ).add
          (((((hasDerivAt_id s).sub_const T₀).const_mul (-μ)).exp.const_mul
            (M / μ)).congr_deriv (by dsimp; field_simp [hμ.ne'])).hasDerivWithinAt)
        (fun s hs ↦ by
          have := abs_le.mp (hf_b s (ht₁.trans hs.1.le)); rcases hσ with rfl | rfl <;> linarith)
      linarith [show 0 ≤ E t₂ by positivity]
    exact abs_le.mpr ⟨by linarith [hs (-1) (Or.inr rfl)], by linarith [hs 1 (Or.inl rfl)]⟩
  have hca : Cauchy (map f atTop) := Metric.cauchy_iff.mpr ⟨Filter.map_neBot, fun ε hε ↦ by
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (((tendsto_const_mul_exp_neg (M / μ) hμ T₀).eventually
      (Iio_mem_nhds (half_pos hε))).and (eventually_ge_atTop T₀))
    refine ⟨f '' Ici T₁, image_mem_map (Ici_mem_atTop T₁), ?_⟩
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    rw [Real.dist_eq]; have h1 := hT₁ T₁ le_rfl
    linarith [(hdiff T₁ s₁ h1.2 hs₁).trans_lt h1.1, (hdiff T₁ s₂ h1.2 hs₂).trans_lt h1.1,
      abs_sub_le (f s₁) (f T₁) (f s₂), abs_sub_comm (f T₁) (f s₂)]⟩
  obtain ⟨c, hc⟩ := CompleteSpace.complete hca
  exact ⟨c, isClosed_Icc.mem_of_tendsto hc ((eventually_ge_atTop (0 : ℝ)).mono hf_i),
    fun t ht ↦ abs_sub_comm (f t) c ▸ le_of_tendsto (Tendsto.sub hc tendsto_const_nhds).abs
      ((eventually_ge_atTop t).mono fun s hs ↦ hdiff t s ht hs)⟩

private lemma tendsto_minOpinion_ciSup {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {f : ℝ → ℝ → ℝ} {u w : ℝ → Fin N → Fin N → ℝ}
    {x : ℝ → Fin N → ℝ} (hsol : IsControlledODESolution φ f u x w) :
    Tendsto (minOpinion x) atTop (𝓝 (⨆ t : ℝ, minOpinion x (max 0 t))) ∧
      ∀ t ≥ 0, (⨆ r : ℝ, minOpinion x (max 0 r)) ∈ Icc (minOpinion x t) (maxOpinion x t) :=
  have hm t r (ht : 0 ≤ t) : minOpinion x (max 0 r) ≤ maxOpinion x t :=
    (monotoneOn_minOpinion hφ hsol (le_max_left 0 r) (ht.trans (le_max_left t _))
      (le_max_right t _)).trans <| (minOpinion_le_maxOpinion x _).trans
      (antitoneOn_maxOpinion hφ hsol ht (ht.trans (le_max_left t _)) (le_max_left t _))
  have hbdd : BddAbove (range fun r ↦ minOpinion x (max 0 r)) :=
    ⟨maxOpinion x 0, by rintro _ ⟨r, rfl⟩; exact hm 0 r le_rfl⟩
  ⟨(tendsto_atTop_ciSup (fun t₁ t₂ ht₁₂ ↦ monotoneOn_minOpinion hφ hsol (le_max_left 0 t₁)
    (le_max_left 0 t₂) (max_le_max_left 0 ht₁₂)) hbdd).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by simp [max_eq_right ht]), fun t ht ↦
    ⟨by simpa [max_eq_right ht] using le_ciSup hbdd t, ciSup_le fun r ↦ hm t r ht⟩⟩

/-- Limiting consensus opinion `G(T_{ab}, T_{ba})` under the post-`T_R` switching control. -/
noncomputable def nonEmptyLimit {N : ℕ} (φ : ℝ → ℝ) (s ℓ : ℝ → ℝ) (u_plus u_minus : ℝ)
    (a b : Fin N) (parent : Fin N → Fin N) (x₀ : Fin N → ℝ) (w₀ : Fin N → Fin N → ℝ)
    (T_ab T_ba : ℝ) : ℝ := ⨆ t : ℝ, minOpinion (opinionTrajectory φ
  (nonEmptySwitchWeight s ℓ u_plus u_minus a b parent T_ab T_ba w₀) x₀) (max 0 t)
theorem nonEmptyLimit_def {N : ℕ} (φ : ℝ → ℝ) (s ℓ : ℝ → ℝ) (u_plus u_minus : ℝ) (a b : Fin N)
    (parent : Fin N → Fin N) (x₀ : Fin N → ℝ) (w₀ : Fin N → Fin N → ℝ) (T_ab : ℝ) :
    nonEmptyLimit φ s ℓ u_plus u_minus a b parent x₀ w₀ T_ab = fun T_ba ↦ ⨆ t : ℝ, minOpinion
      (opinionTrajectory φ (nonEmptySwitchWeight s ℓ u_plus u_minus a b parent T_ab T_ba w₀) x₀)
      (max 0 t) := by rfl
@[simp] theorem nonEmptyLimit_apply {N : ℕ} (φ : ℝ → ℝ) (s ℓ : ℝ → ℝ) (u_plus u_minus : ℝ)
    (a b : Fin N) (parent : Fin N → Fin N) (x₀ : Fin N → ℝ) (w₀ : Fin N → Fin N → ℝ)
    (T_ab T_ba : ℝ) : nonEmptyLimit φ s ℓ u_plus u_minus a b parent x₀ w₀ T_ab T_ba =
      ⨆ t : ℝ, minOpinion (opinionTrajectory φ
        (nonEmptySwitchWeight s ℓ u_plus u_minus a b parent T_ab T_ba w₀) x₀) (max 0 t) := by rfl
theorem nonEmptyLimit_swap {N : ℕ} (φ : ℝ → ℝ) (s ℓ : ℝ → ℝ) (u_plus u_minus : ℝ)
    {a b : Fin N} (hab : a ≠ b) (parent : Fin N → Fin N) (x₀ : Fin N → ℝ)
    (w₀ : Fin N → Fin N → ℝ) (T_ab T_ba : ℝ) :
    nonEmptyLimit φ s ℓ u_plus u_minus b a parent x₀ w₀ T_ba T_ab =
      nonEmptyLimit φ s ℓ u_plus u_minus a b parent x₀ w₀ T_ab T_ba := by
  rw [nonEmptyLimit_apply, nonEmptyLimit_apply, nonEmptySwitchWeight_swap s ℓ u_plus u_minus hab]

private noncomputable def switchMinWeight {N : ℕ} (s ℓ : ℝ → ℝ) (u_plus : ℝ) (a b : Fin N)
    (parent : Fin N → Fin N) (w₀ : Fin N → Fin N → ℝ) : ℝ :=
  min ((1 - Real.exp (-s u_plus)) * ℓ u_plus) (Finset.univ.inf' ⟨a, Finset.mem_univ a⟩
    fun k : Fin N ↦ if k = a ∨ k = b then 1 else w₀ k (parent k))
private lemma switchMinWeight_pos {N : ℕ} {s ℓ : ℝ → ℝ} {u_plus : ℝ} {a b : Fin N}
    (parent : Fin N → Fin N) {w₀ : Fin N → Fin N → ℝ}
    (hparent : ∀ k : Fin N, k ≠ a → k ≠ b → 0 < w₀ k (parent k))
    (hs_plus : 0 < s u_plus) (hℓ_plus : 0 < ℓ u_plus) :
    0 < switchMinWeight s ℓ u_plus a b parent w₀ :=
  lt_min (mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) hℓ_plus)
    ((Finset.lt_inf'_iff _).mpr fun k _ ↦ by
      split_ifs with hk; · exact zero_lt_one
      exact hparent k (fun h ↦ hk (.inl h)) (fun h ↦ hk (.inr h)))
private lemma constMemoryWeight_erase_le {s ℓ : ℝ → ℝ} {u_minus S w₀_ij T_start r : ℝ}
    (hw₀ : w₀_ij ∈ Icc (0 : ℝ) 1) (hS_eq : s u_minus = S) (hℓ_eq : ℓ u_minus = 0)
    (hT : 0 ≤ T_start) (hS_pos : 0 < S) :
    constMemoryWeight s ℓ u_minus w₀_ij 0 r ≤ Real.exp (-S * (r - T_start)) := by
  rw [constMemoryWeight_apply, hℓ_eq, hS_eq, sub_zero, zero_add, sub_zero]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le hw₀.2).trans
    (Real.exp_le_exp.mpr (by nlinarith))
private lemma abs_vecMin_sub_le {M : ℕ} (y₁ y₂ : Fin M → ℝ) :
    |vecMin y₁ - vecMin y₂| ≤ ‖y₁ - y₂‖ := by
  by_cases hne : (Finset.univ : Finset (Fin M)).Nonempty
  · obtain ⟨i₀, _⟩ := hne; have : NeZero M := ⟨(Fin.pos i₀).ne'⟩
    have hpt i := abs_le.mp <| by
      simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (y₁ - y₂) i
    exact abs_le.mpr ⟨by linarith [(le_vecMin_iff.mpr fun i ↦ by linarith [vecMin_le y₂ i,
      (hpt i).1] : vecMin y₂ - ‖y₁ - y₂‖ ≤ vecMin y₁)], by linarith [(le_vecMin_iff.mpr fun i ↦ by
      linarith [vecMin_le y₁ i, (hpt i).2] : vecMin y₁ - ‖y₁ - y₂‖ ≤ vecMin y₂)]⟩
  · simp [vecMin_of_not_nonempty hne]

section SwitchingModel
variable {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0} {R : ℝ} (hφ : IsSmoothedBoundedConfidence φ L_φ R)
  {s ℓ : ℝ → ℝ} {u_plus u_minus S : ℝ} {x₀ : Fin N → ℝ} (hx₀ : IsBoundedOpinion x₀)
  {w₀ : Fin N → Fin N → ℝ} (hw₀ : IsNetworkWeight w₀) (hD_lt : vecDiameter x₀ < R)
  {a b : Fin N} (hab : a ≠ b) (parent : Fin N → Fin N)
  (hparent : ∀ k : Fin N, k ≠ a → k ≠ b → 0 < w₀ k (parent k))
  (hreach : ∀ k : Fin N, ∃ m < N, (parent^[m] k = a ∨ parent^[m] k = b))
  (hs0 : s 0 = 0) (hs_plus : 0 < s u_plus) (hℓ_plus : ℓ u_plus ∈ Ioc (0 : ℝ) 1)
  (hS_pos : 0 < S) (hS_eq : s u_minus = S) (hℓ_minus : ℓ u_minus = 0)
section
include hφ hx₀ hw₀ hD_lt hab parent hparent hreach hs0 hs_plus hℓ_plus hS_pos hS_eq hℓ_minus
private lemma edgeWt_exp_consensus (sw : Bool) {T_ab T_ba : ℝ} (hTab : 0 ≤ T_ab)
    (hTba : 0 ≤ T_ba) : let w_min := switchMinWeight s ℓ u_plus a b parent w₀
    let x := opinionTrajectory φ (edgeWt sw s ℓ u_plus u_minus a b parent T_ab T_ba w₀) x₀
    (∀ t ≥ max T_ab T_ba + 1, opinionDiameter x t ≤ 2 * hubTrackB N w_min S N *
        Real.exp (-min ((w_min / N) / 2) S * (t - (max T_ab T_ba + 1)))) ∧
      Tendsto (opinionDiameter x) atTop (𝓝 0) ∧
      ReachesConsensusAt x (⨆ t : ℝ, minOpinion x (max 0 t)) := by
  have : NeZero N := ⟨(Fin.pos a).ne'⟩; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos a)
  let w_min := switchMinWeight s ℓ u_plus a b parent w₀
  have hw_min : 0 < w_min := switchMinWeight_pos parent hparent hs_plus hℓ_plus.1
  let w := edgeWt sw s ℓ u_plus u_minus a b parent T_ab T_ba w₀; let x := opinionTrajectory φ w x₀
  have hℓm : ℓ u_minus ∈ Icc (0 : ℝ) 1 := hℓ_minus.symm ▸ ⟨le_rfl, zero_le_one⟩
  have hsol := isControlledODE_edge sw hφ.isInteractionFunction hx₀ hw₀ a b parent hs0
    hs_plus.le ⟨hℓ_plus.1.le, hℓ_plus.2⟩ (hS_eq ▸ hS_pos.le) hℓm hTab hTba
  let T_start := max T_ab T_ba + 1; have hT_start : 0 ≤ T_start := by positivity
  have hw_ij := (isNetworkWeight_iff.mp hw₀).1
  have hD0 : opinionDiameter x 0 < R := by simpa [x, ← vecDiameter_apply] using hD_lt
  have hphi_one t (ht : 0 ≤ t) (i j : Fin N) : φ |x t j - x t i| = 1 :=
    hφ.eq_one ⟨abs_nonneg _, (abs_sub_le_opinionDiameter x t j i).trans
      ((antitoneOn_opinionDiameter hφ.isInteractionFunction hsol le_rfl ht ht).trans_lt hD0).le⟩
  have h_er (i j : Fin N) (r : ℝ) :=
    constMemoryWeight_erase_le (hw_ij i j) hS_eq hℓ_minus hT_start hS_pos (r := r)
  let rem s p q := (1 / inDegree (w s) p) *
    ∑ j ∈ (Finset.univ.erase p).erase q, w s p j * (x s j - x s p)
  have h_rem {p q} (hp : p = a ∧ q = b ∨ p = b ∧ q = a) s (hs : 0 ≤ s) :
      |rem s p q| ≤ 2 * N * Real.exp (-S * (s - T_start)) :=
    hub_rem_bound (hsol.valid_w s hs) (hsol.valid_x s hs) p q fun j h1 h2 ↦ by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simpa [w, edgeWt, h1.symm, h2, hab, hab.symm] using h_er _ j s
  have hw_ab r (hr : T_start ≤ r) : w_min ≤ w r a b + w r b a := by
    have h1 : w_min ≤ (1 - Real.exp (-s u_plus)) * ℓ u_plus := min_le_left _ _
    have hwb : (1 - Real.exp (-s u_plus)) * ℓ u_plus ≤ w r b a := by
      simpa [w, edgeWt, hab.symm] using le_switchMemoryWeight_of_add_one_le (hS_eq ▸ hS_pos.le)
        hs_plus hℓm hℓ_plus.1.le (hw_ij b a) hTba (by linarith [le_max_right T_ab T_ba])
    linarith [(hsol.valid_w r (hT_start.trans hr)).nonneg a b]
  have hw_par k (hka : k ≠ a) (hkb : k ≠ b) r : w_min ≤ w r k (parent k) :=
    ((min_le_right _ _).trans <| by simpa [hka, hkb] using Finset.inf'_le (f := fun j : Fin N ↦
      if j = a ∨ j = b then 1 else w₀ j (parent j)) (Finset.mem_univ k)).trans <| by
      by_cases hkp : k = parent k <;> [exact (hw_ij k _).2.trans_eq (by simp [w, edgeWt, ← hkp]);
        exact le_of_eq (by simp [w, edgeWt, hkp, hka, hkb])]
  let B := hubTrackB N w_min S; let α₀ := w_min / N; let μ₀ := min (α₀ / 2) S
  let cab := 2 + 8 * N / α₀; let ma := cab + 2 * N
  have hμ₀_pos : 0 < μ₀ := lt_min (by positivity) hS_pos; have hμ₀_S : μ₀ ≤ S := min_le_right _ _
  have hμ₀_α : μ₀ ≤ α₀ := (min_le_left _ _).trans (half_le_self (by positivity))
  have hB_mono := monotone_nat_of_le_succ (f := B) fun _ ↦ le_max_left _ _
  have hzd t (ht : T_start ≤ t) : |x t b - x t a| ≤ cab * Real.exp (-μ₀ * (t - T_start)) := by
    have h0 := scalar_track_exp_bound (z := fun s ↦ x s b - x s a) (τ := T_start) (α₀ := α₀)
      (μ := S) (B := 4 * N) (η := 0) (by positivity) hS_pos.le (by positivity) le_rfl
      (((hsol.cont_x b).sub (hsol.cont_x a)).mono fun _ h ↦ hT_start.trans h)
      (fun s hs ↦ by
        have hs0 := hT_start.trans hs.le; have hwt := hsol.valid_w s hs0
        have hRd : |rem s b a - rem s a b| ≤ 4 * N * Real.exp (-S * (s - T_start)) :=
          (abs_sub _ _).trans (by
            linarith [h_rem (Or.inl ⟨rfl, rfl⟩) s hs0, h_rem (Or.inr ⟨rfl, rfl⟩) s hs0])
        have hc_ge : α₀ ≤ w s b a / inDegree (w s) b + w s a b / inDegree (w s) a := by
          have hd p q := div_le_div_of_nonneg_left (hwt.nonneg p q) (hwt.inDegree_pos p)
            (hwt.inDegree_le_card p)
          linarith [hd b a, hd a b, (div_le_div_of_nonneg_right (hw_ab s hs.le)
            hN_pos.le).trans_eq (add_div _ _ _)]
        refine ⟨-(w s b a / inDegree (w s) b + w s a b / inDegree (w s) a) * (x s b - x s a) +
          (rem s b a - rem s a b), (((hsol.deriv_x s hs0 b).sub (hsol.deriv_x s hs0 a)).mono
            fun _ (h : _ ∈ Ioi T_start) ↦ hT_start.trans h.le).congr_deriv (by
              rw [opinionDrift_split_pair (w s) (x s) hab.symm (hphi_one s hs0 b),
                opinionDrift_split_pair (w s) (x s) hab (hphi_one s hs0 a)]; dsimp [rem]; ring),
          fun _ ↦ by nlinarith [(abs_le.mp hRd).2], fun _ ↦ by nlinarith [(abs_le.mp hRd).1]⟩)
      t ht
    rw [zero_div, add_zero, show 2 * (4 * (N : ℝ)) / α₀ = 8 * N / α₀ by ring] at h0
    dsimp only [cab, μ₀]
    linarith [(mul_le_mul_of_nonneg_right (abs_sub_mem_Icc_two_loc (hsol.valid_x T_start hT_start)
      a b).2 (Real.exp_pos _).le).trans (exp_mono_le zero_le_two hμ₀_α ht)]
  have ha_drift s (hs : T_start ≤ s) :
      |opinionDrift φ (w s) (x s) a| ≤ ma * Real.exp (-μ₀ * (s - T_start)) := by
    have hs0 := hT_start.trans hs; have hwt := hsol.valid_w s hs0
    rw [opinionDrift_split_pair (w s) (x s) hab (hphi_one s hs0 a)]
    have h1 : |(w s a b / inDegree (w s) a) * (x s b - x s a)| ≤
        cab * Real.exp (-μ₀ * (s - T_start)) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (hwt.nonneg a b) (hwt.inDegree_pos a).le)]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (hwt.inDegree_pos a)).mpr
        (inDegree_apply (w s) a ▸ Finset.single_le_sum (fun j _ ↦ hwt.nonneg a j)
          (Finset.mem_univ b)))).trans (hzd s hs)
    exact (abs_add_le _ _).trans ((add_le_add h1 ((h_rem (Or.inl ⟨rfl, rfl⟩) s hs0).trans
      (exp_mono_le (by positivity) hμ₀_S hs))).trans_eq (by dsimp [ma]; ring))
  obtain ⟨c_a, hca_Icc, ha_rate⟩ := exists_limit_of_abs_hasDerivWithinAt_le_exp hT_start
    (by positivity) hμ₀_pos (hsol.cont_x a) (fun s hs ↦ hsol.deriv_x s hs a) ha_drift
    (fun t ht ↦ (isBoundedOpinion_iff.mp (hsol.valid_x t ht)) a)
  have hbase {p : Fin N} (hp : p = a ∨ p = b) m t (ht : T_start ≤ t) :
      |x t p - c_a| ≤ B m * Real.exp (-μ₀ * (t - T_start)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hB_mono (Nat.zero_le m)) (Real.exp_pos _).le)
    rcases hp with rfl | rfl
    · exact (ha_rate t ht).trans (mul_le_mul_of_nonneg_right (by
        dsimp [B, hubTrackB, cab, ma, μ₀, α₀]; exact le_add_of_nonneg_left (by positivity))
        (Real.exp_pos _).le)
    · exact (abs_sub_le _ (x t a) _).trans ((add_le_add (hzd t ht) (ha_rate t ht)).trans_eq
        (by dsimp [B, hubTrackB, cab, ma, μ₀, α₀]; ring))
  have hind m k (hk : parent^[m] k = a ∨ parent^[m] k = b) t (ht : T_start ≤ t) :
      |x t k - c_a| ≤ B m * Real.exp (-μ₀ * (t - T_start)) := by
    induction m generalizing k t with
    | zero => exact hbase hk 0 t ht
    | succ m ih =>
      by_cases hka : k = a; · exact hbase (Or.inl hka) (m + 1) t ht
      by_cases hkb : k = b; · exact hbase (Or.inr hkb) (m + 1) t ht
      rw [Function.iterate_succ_apply] at hk
      have hother : ∀ s ≥ T_start, ∀ j : Fin N, j ≠ k → j ≠ parent k →
          w s k j ≤ 1 * Real.exp (-μ₀ * (s - T_start)) + 0 := fun s hs j hjk hjp ↦ by
        simpa [w, edgeWt, hjk.symm, hka, hkb, hjp] using
          (h_er k j s).trans (Real.exp_le_exp.mpr (by nlinarith [hμ₀_S, sub_nonneg.mpr hs]))
      have htrack : |x t k - c_a| ≤ |x T_start k - c_a| * Real.exp (-α₀ * (t - T_start)) +
          2 * (B m + 2 * N) / α₀ * Real.exp (-μ₀ * (t - T_start)) := by
        simpa [w_min, α₀, μ₀, B, x, w, ← min_assoc, min_self] using agent_track_node_exp_bound
          hφ.isInteractionFunction hsol hT_start hw_min zero_lt_one hμ₀_pos.le zero_le_one
          (le_rfl : (0 : ℝ) ≤ 0) (hubTrackB_pos hN_pos hw_min hS_pos m).le (le_rfl : (0 : ℝ) ≤ 0)
          (i := k) (k := parent k) (c := c_a) (fun s _ ↦ hw_par k hka hkb s)
          (fun s hs ↦ (hphi_one s (hT_start.trans hs) k _).ge) hother
          (fun s hs ↦ (ih (parent k) hk s hs).trans (le_add_of_nonneg_right le_rfl)) t ht
      have hxk := (isBoundedOpinion_iff.mp (hsol.valid_x T_start hT_start)) k
      have h2 : (2 + 2 * (B m + 2 * N) / α₀) * Real.exp (-μ₀ * (t - T_start)) ≤
          B (m + 1) * Real.exp (-μ₀ * (t - T_start)) :=
        mul_le_mul_of_nonneg_right (le_max_right (B m) _) (Real.exp_pos _).le
      rw [add_mul] at h2
      linarith [(mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hxk.1, hca_Icc.2],
        by linarith [hxk.2, hca_Icc.1]⟩ : |x T_start k - c_a| ≤ 2) (Real.exp_pos _).le).trans
        (exp_mono_le zero_le_two hμ₀_α ht)]
  have hall k t (ht : T_start ≤ t) : |x t k - c_a| ≤ B N * Real.exp (-μ₀ * (t - T_start)) :=
    let ⟨m, hmN, hm⟩ := hreach k
    (hind m k hm t ht).trans (mul_le_mul_of_nonneg_right (hB_mono hmN.le) (Real.exp_pos _).le)
  have hdiam t (ht : T_start ≤ t) :
      opinionDiameter x t ≤ 2 * B N * Real.exp (-μ₀ * (t - T_start)) := by
    obtain ⟨im, hm⟩ := exists_eq_minOpinion x t; obtain ⟨iM, hM⟩ := exists_eq_maxOpinion x t
    rw [opinionDiameter_eq_sub, ← hM, ← hm]
    linarith [hall iM t ht, hall im t ht, le_abs_self (x t iM - c_a), neg_le_abs (x t im - c_a)]
  have hD_lim : Tendsto (opinionDiameter x) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_const_mul_exp_neg _
      hμ₀_pos T_start) (Eventually.of_forall (opinionDiameter_nonneg x))
      ((eventually_ge_atTop T_start).mono hdiam)
  have hm_lim := (tendsto_minOpinion_ciSup hφ.isInteractionFunction hsol).1
  exact ⟨hdiam, hD_lim, reachesConsensusAt_iff.mpr fun k ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le hm_lim
      (by simpa using (hm_lim.add hD_lim).congr fun t ↦ by rw [opinionDiameter_eq_sub]; ring)
      (fun t ↦ minOpinion_le x t k) (fun t ↦ le_maxOpinion x t k)⟩

/-- Uniform exponential decay of `opinionDiameter` for all `t ≥ max T_ab T_ba + 1`. -/
theorem nonEmptySwitch_exp_diameter_bound :
    ∃ C > 0, ∃ μ > 0, ∀ T_ab ≥ 0, ∀ T_ba ≥ 0, ∀ t ≥ max T_ab T_ba + 1,
      opinionDiameter (opinionTrajectory φ
        (nonEmptySwitchWeight s ℓ u_plus u_minus a b parent T_ab T_ba w₀) x₀) t ≤
        C * Real.exp (-μ * (t - (max T_ab T_ba + 1))) :=
  have hw_min := switchMinWeight_pos parent hparent hs_plus hℓ_plus.1
  ⟨_, mul_pos zero_lt_two (hubTrackB_pos (Nat.cast_pos.mpr (Fin.pos a)) hw_min hS_pos N), _,
    lt_min (half_pos (div_pos hw_min (Nat.cast_pos.mpr (Fin.pos a)))) hS_pos, fun _ hTab _ hTba
      t ht ↦ nonEmptySwitchWeight_eq_edge .. ▸ (edgeWt_exp_consensus hφ hx₀ hw₀ hD_lt hab parent
      hparent hreach hs0 hs_plus hℓ_plus hS_pos hS_eq hℓ_minus true hTab hTba).1 t ht⟩

/-- Under `nonEmptySwitchControl`, the trajectory converges to `nonEmptyLimit ... T_ab T_ba`. -/
theorem reachesConsensusAt_nonEmptySwitch {T_ab T_ba : ℝ} (hTab : 0 ≤ T_ab) (hTba : 0 ≤ T_ba) :
    ReachesConsensusAt (opinionTrajectory φ
      (nonEmptySwitchWeight s ℓ u_plus u_minus a b parent T_ab T_ba w₀) x₀)
      (nonEmptyLimit φ s ℓ u_plus u_minus a b parent x₀ w₀ T_ab T_ba) := by
  rw [nonEmptyLimit_apply, nonEmptySwitchWeight_eq_edge]
  exact (edgeWt_exp_consensus hφ hx₀ hw₀ hD_lt hab parent hparent hreach
    hs0 hs_plus hℓ_plus hS_pos hS_eq hℓ_minus true hTab hTba).2.2

/-! ### 4. Lemma A.2 (`G` Continuity) and Sign-Crossing IVT -/

/-- **Lemma A.2 (left argument)**: for fixed `T_ba > 0`, `T_ab ↦ G(T_ab, T_ba)` is continuous on
`(0, ∞)`. -/
theorem continuousOn_nonEmptyLimit_left {T_ba : ℝ} (hTba : 0 < T_ba) :
    ContinuousOn (fun T_ab ↦ nonEmptyLimit φ s ℓ u_plus u_minus a b parent x₀ w₀ T_ab T_ba)
      (Ioi 0) := by
  intro τ hτ; rw [Metric.continuousWithinAt_iff]; intro ε hε
  have : NeZero N := ⟨(Fin.pos a).ne'⟩; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos a)
  have hℓp : ℓ u_plus ∈ Icc (0 : ℝ) 1 := ⟨hℓ_plus.1.le, hℓ_plus.2⟩
  have hℓm : ℓ u_minus ∈ Icc (0 : ℝ) 1 := hℓ_minus.symm ▸ ⟨le_rfl, zero_le_one⟩
  obtain ⟨C, hC, μ, hμ, hdiam⟩ := nonEmptySwitch_exp_diameter_bound hφ hx₀ hw₀ hD_lt hab
    parent hparent hreach hs0 hs_plus hℓ_plus hS_pos hS_eq hℓ_minus
  obtain ⟨Δt, hΔt⟩ := eventually_atTop.mp (((tendsto_const_mul_exp_neg C hμ 0).eventually
    (Iio_mem_nhds (by positivity : 0 < ε / 3))).and (eventually_ge_atTop 0))
  have ⟨hΔt_lt, hΔt_nn⟩ : C * Real.exp (-μ * Δt) < ε / 3 ∧ 0 ≤ Δt := by simpa using hΔt Δt le_rfl
  let T₁ := max (τ + 1) T_ba + 1 + Δt; let K : ℝ := 2 * (2 * (L_φ : ℝ) + 1) * N
  have hT₁_nn : 0 ≤ T₁ := by have : 0 < τ := hτ; linarith [le_max_left (τ + 1) T_ba]
  let Cg : ℝ := (4 * N * (Real.exp (K * T₁) - 1) / K) * (S + s u_plus) + 1
  have hCg : 0 < Cg := by
    have := sub_nonneg.mpr (Real.one_le_exp (by positivity : 0 ≤ K * T₁)); positivity
  refine ⟨min (τ / 2) (min 1 ((ε / 3) / Cg)), lt_min (half_pos hτ) (lt_min zero_lt_one
    (div_pos (by positivity) hCg)), fun T_ab hTab_pos hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist
  have hTab_le : T_ab ≤ τ + 1 := by linarith [(abs_lt.mp hdist).2,
    (min_le_right (τ / 2) (min 1 ((ε / 3) / Cg))).trans (min_le_left 1 ((ε / 3) / Cg))]
  let w_of T' := nonEmptySwitchWeight s ℓ u_plus u_minus a b parent T' T_ba w₀
  have hweq T' := nonEmptySwitchWeight_eq_edge s ℓ u_plus u_minus a b parent T' T_ba w₀
  have hode T' (hT' : 0 ≤ T') := isControlledODE_edge true hφ.isInteractionFunction hx₀ hw₀ a b
    parent hs0 hs_plus.le hℓp (hS_eq ▸ hS_pos.le) hℓm hT' hTba.le
  have hlim T' (hT' : 0 ≤ T') (hle : T' ≤ τ + 1) : |nonEmptyLimit φ s ℓ u_plus u_minus a b
      parent x₀ w₀ T' T_ba - minOpinion (opinionTrajectory φ (w_of T') x₀) T₁| < ε / 3 := by
    have hD : opinionDiameter (opinionTrajectory φ (w_of T') x₀) T₁ ≤ C * Real.exp (-μ * Δt) :=
      (hdiam T' hT' T_ba hTba.le T₁ (by dsimp [T₁]; linarith [max_le_max_right T_ba hle,
        hΔt_nn])).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by dsimp [T₁]; nlinarith [hμ, max_le_max_right T_ba hle])) hC.le)
    have hmem := (tendsto_minOpinion_ciSup hφ.isInteractionFunction (hweq T' ▸ hode T' hT')).2
      T₁ hT₁_nn
    rw [nonEmptyLimit_apply, abs_of_nonneg (sub_nonneg.mpr hmem.1), opinionDiameter_eq_sub] at *
    linarith [hmem.2, hΔt_lt]
  have hmin : |minOpinion (opinionTrajectory φ (w_of T_ab) x₀) T₁ -
      minOpinion (opinionTrajectory φ (w_of τ) x₀) T₁| < ε / 3 := by
    have hgron := norm_opinionTrajectory_sub_le hφ.isInteractionFunction (hode T_ab
      hTab_pos.le).valid_w (hode T_ab hTab_pos.le).cont_w (hode τ hτ.le).valid_w
      (hode τ hτ.le).cont_w hT₁_nn (by positivity : 0 ≤ (S + s u_plus) * |T_ab - τ|)
      (fun r _ i j ↦ by
        rw [← hweq T_ab, ← hweq τ, nonEmptySwitchWeight_apply, nonEmptySwitchWeight_apply]
        split_ifs <;> first | (rw [sub_self, abs_zero]; positivity) |
          simpa [hS_eq] using abs_switchMemoryWeight_sub_le (hS_eq ▸ hS_pos.le) hs_plus.le
            hℓm hℓp ((isNetworkWeight_iff.mp hw₀).1 a b) hTab_pos.le hτ.le) x₀ x₀ ⟨hT₁_nn, le_rfl⟩
    rw [sub_self, norm_zero, ← hweq T_ab, ← hweq τ, gronwallBound, ite_eq_right_iff.mpr
      (fun h ↦ absurd h (by positivity : 0 < K).ne'), zero_mul, zero_add] at hgron
    rw [minOpinion_apply, minOpinion_apply]
    exact ((abs_vecMin_sub_le _ _).trans (hgron.trans <| (le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)))).trans_lt
      ((lt_div_iff₀' hCg).mp (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [abs_lt.mp (hlim T_ab hTab_pos.le hTab_le),
    abs_lt.mp (hlim τ hτ.le (by linarith)), abs_lt.mp hmin]

/-- **Lemma A.2 (right argument)**: for fixed `T_ab > 0`, `T_ba ↦ G(T_ab, T_ba)` is continuous on
`(0, ∞)`. -/
theorem continuousOn_nonEmptyLimit_right {T_ab : ℝ} (hTab : 0 < T_ab) :
    ContinuousOn (fun T_ba ↦ nonEmptyLimit φ s ℓ u_plus u_minus a b parent x₀ w₀ T_ab T_ba)
      (Ioi 0) :=
  (continuousOn_nonEmptyLimit_left hφ hx₀ hw₀ hD_lt hab.symm parent
    (fun k hk1 hk2 ↦ hparent k hk2 hk1) (fun k ↦ let ⟨m, hm, h⟩ := hreach k; ⟨m, hm, h.symm⟩)
    hs0 hs_plus hℓ_plus hS_pos hS_eq hℓ_minus hTab).congr
    fun T_ba _ ↦ (nonEmptyLimit_swap φ s ℓ u_plus u_minus hab parent x₀ w₀ T_ab T_ba).symm
end

section
include hφ hx₀ hw₀ hD_lt parent hs0 hs_plus hℓ_plus hS_pos hS_eq hℓ_minus
private lemma exists_large_T_freeAB_eq_switch {p q : Fin N} (hpq : p ≠ q)
    (hparent' : ∀ k : Fin N, k ≠ p → k ≠ q → 0 < w₀ k (parent k))
    (hreach' : ∀ k : Fin N, ∃ m < N, (parent^[m] k = p ∨ parent^[m] k = q))
    {η₀ : ℝ} (hη : 0 < η₀) : ∃ T > (1 : ℝ),
    let x_sw := opinionTrajectory φ (nonEmptySwitchWeight s ℓ u_plus u_minus p q parent T 1 w₀) x₀
    let x_fr := opinionTrajectory φ (nonEmptyFreeABWeight s ℓ u_plus u_minus p q parent 1 w₀) x₀
    x_sw T = x_fr T ∧ opinionDiameter x_sw T < η₀ / 2 ∧
      nonEmptyLimit φ s ℓ u_plus u_minus p q parent x₀ w₀ T 1 ∈
        Icc (minOpinion x_sw T) (maxOpinion x_sw T) := by
  have hfr := nonEmptyFreeABWeight_eq_edge s ℓ u_plus u_minus p q parent 1 w₀
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((hfr ▸ (edgeWt_exp_consensus hφ hx₀ hw₀ hD_lt hpq
    parent hparent' hreach' hs0 hs_plus hℓ_plus hS_pos hS_eq hℓ_minus false le_rfl
    zero_le_one).2.1).eventually (Iio_mem_nhds (half_pos hη)))
  set T := max 2 T₀; have hT : 0 ≤ T := by linarith [le_max_left 2 T₀]
  have hsw := nonEmptySwitchWeight_eq_edge s ℓ u_plus u_minus p q parent T 1 w₀
  have hode sw T1 (h1 : 0 ≤ T1) := isControlledODE_edge sw hφ.isInteractionFunction hx₀ hw₀ p q
    parent hs0 hs_plus.le ⟨hℓ_plus.1.le, hℓ_plus.2⟩ (hS_eq ▸ hS_pos.le)
    (hℓ_minus.symm ▸ ⟨le_rfl, zero_le_one⟩) h1 zero_le_one
  have hgron := norm_opinionTrajectory_sub_le hφ.isInteractionFunction (hode true T hT).valid_w
    (hode true T hT).cont_w (hode false 0 le_rfl).valid_w (hode false 0 le_rfl).cont_w hT le_rfl
    (fun r hr i j ↦ by
      rw [← hsw, ← hfr, nonEmptySwitchWeight_apply, nonEmptyFreeABWeight_apply]
      by_cases hij : i = j; · simp [hij]
      by_cases h1 : i = p ∧ j = q; · rcases h1 with ⟨rfl, rfl⟩; simp [hij, hr.2]
      simp [hij, h1]) x₀ x₀ ⟨hT, le_rfl⟩
  rw [sub_self, norm_zero, mul_zero, ← hsw, ← hfr] at hgron
  have heq := sub_eq_zero.mp (norm_le_zero_iff.mp (hgron.trans_eq (by simp [gronwallBound])))
  exact ⟨T, by linarith [le_max_left 2 T₀], heq,
    by simpa [opinionDiameter_apply, heq] using hT₀ T (le_max_right 2 T₀),
    by simpa [nonEmptyLimit_apply] using (tendsto_minOpinion_ciSup hφ.isInteractionFunction
      (hsw ▸ hode true T hT)).2 T hT⟩
end

section
include hφ hx₀ hw₀ hD_lt hab parent hparent hreach hs0 hs_plus hℓ_plus hS_pos hS_eq hℓ_minus
theorem nonEmptyLimit_lt_of_large_T_ab {x_star η₀ : ℝ} (hη : 0 < η₀)
    (hfree : ∀ t ≥ 0, opinionTrajectory φ
      (nonEmptyFreeABWeight s ℓ u_plus u_minus a b parent 1 w₀) x₀ t a ≤ x_star - η₀) :
    ∃ T_ab > (1 : ℝ), nonEmptyLimit φ s ℓ u_plus u_minus a b parent x₀ w₀ T_ab 1 < x_star := by
  obtain ⟨T, hT1, heq, hD, hmem⟩ := exists_large_T_freeAB_eq_switch hφ hx₀ hw₀ hD_lt parent
    hs0 hs_plus hℓ_plus hS_pos hS_eq hℓ_minus hab hparent hreach hη
  rw [opinionDiameter_eq_sub] at hD; refine ⟨T, hT1, ?_⟩; linarith [hmem.2, minOpinion_le
    (opinionTrajectory φ (nonEmptySwitchWeight s ℓ u_plus u_minus a b parent T 1 w₀) x₀) T a,
    congrFun heq a, hfree T (by linarith)]

theorem lt_nonEmptyLimit_of_large_T_ba {x_star η₀ : ℝ} (hη : 0 < η₀)
    (hfree : ∀ t ≥ 0, x_star + η₀ ≤ opinionTrajectory φ
      (nonEmptyFreeABWeight s ℓ u_plus u_minus b a parent 1 w₀) x₀ t b) :
    ∃ T_ba > (1 : ℝ), x_star < nonEmptyLimit φ s ℓ u_plus u_minus a b parent x₀ w₀ 1 T_ba := by
  obtain ⟨T, hT1, heq, hD, hmem⟩ := exists_large_T_freeAB_eq_switch hφ hx₀ hw₀ hD_lt parent
    hs0 hs_plus hℓ_plus hS_pos hS_eq hℓ_minus hab.symm (fun k hk1 hk2 ↦ hparent k hk2 hk1)
    (fun k ↦ let ⟨m, hm, h⟩ := hreach k; ⟨m, hm, h.symm⟩) hη
  rw [opinionDiameter_eq_sub] at hD; rw [nonEmptyLimit_swap φ s ℓ u_plus u_minus hab] at hmem
  refine ⟨T, hT1, ?_⟩; linarith [hmem.1, le_maxOpinion (opinionTrajectory φ
    (nonEmptySwitchWeight s ℓ u_plus u_minus b a parent T 1 w₀) x₀) T b,
    congrFun heq b, hfree T (by linarith)]

/-- Intermediate-value existence of switching times `T_ab, T_ba > 0` steering the post-gathering
trajectory to exact consensus at `x_star`. -/
theorem exists_nonEmptySwitch_reachesConsensusAt {x_star : ℝ}
    (h_lt_a : vecDiameter x₀ * (inDegree w₀ a - 1) / S < x_star - x₀ a)
    (h_lt_b : vecDiameter x₀ * (inDegree w₀ b - 1) / S < x₀ b - x_star) :
    ∃ T_ab > (0 : ℝ), ∃ T_ba > (0 : ℝ), ReachesConsensusAt (opinionTrajectory φ
      (nonEmptySwitchWeight s ℓ u_plus u_minus a b parent T_ab T_ba w₀) x₀) x_star := by
  have hcons {T₁ T₂ : ℝ} (h1 : 0 ≤ T₁) (h2 : 0 ≤ T₂) := reachesConsensusAt_nonEmptySwitch hφ hx₀
    hw₀ hD_lt hab parent hparent hreach hs0 hs_plus hℓ_plus hS_pos hS_eq hℓ_minus h1 h2
  have hfree p q (hpq : p ≠ q) t (ht : 0 ≤ t) : |opinionTrajectory φ
      (nonEmptyFreeABWeight s ℓ u_plus u_minus p q parent 1 w₀) x₀ t p - x₀ p| ≤
      vecDiameter x₀ * (inDegree w₀ p - 1) / S := by
    have hdisp := abs_sub_le_of_erase_control hφ.isInteractionFunction (isControlledODE_edge false
      hφ.isInteractionFunction hx₀ hw₀ p q parent hs0 hs_plus.le ⟨hℓ_plus.1.le, hℓ_plus.2⟩
      (hS_eq ▸ hS_pos.le) (hℓ_minus.symm ▸ ⟨le_rfl, zero_le_one⟩) le_rfl zero_le_one) le_rfl p
      hS_pos hS_eq hℓ_minus (fun r _ j _ ↦ by simp [edgeCtrl, hpq]) ht
    rw [opinionDiameter_apply, opinionTrajectory_zero, ← vecDiameter_apply, edgeWt_zero false s ℓ
      u_plus u_minus p q parent le_rfl zero_le_one hw₀, ← nonEmptyFreeABWeight_eq_edge] at hdisp
    exact hdisp
  have hsub {T_big : ℝ} : Icc (1 : ℝ) T_big ⊆ Ioi 0 := fun _ h ↦ zero_lt_one.trans_le h.1
  rcases lt_trichotomy (nonEmptyLimit φ s ℓ u_plus u_minus a b parent x₀ w₀ 1 1) x_star
    with hlt | heq | hgt
  · obtain ⟨T_big, hT_big, hgt_star⟩ := lt_nonEmptyLimit_of_large_T_ba (x_star := x_star) hφ hx₀
      hw₀ hD_lt hab parent hparent hreach hs0 hs_plus hℓ_plus hS_pos hS_eq hℓ_minus
      (sub_pos.mpr h_lt_b) (fun t ht ↦ by linarith [(abs_le.mp (hfree b a hab.symm t ht)).1])
    obtain ⟨T_ba, hT_ba, hG⟩ := intermediate_value_Icc hT_big.le
      ((continuousOn_nonEmptyLimit_right hφ hx₀ hw₀ hD_lt hab parent hparent hreach hs0 hs_plus
        hℓ_plus hS_pos hS_eq hℓ_minus zero_lt_one).mono hsub) ⟨hlt.le, hgt_star.le⟩
    exact ⟨1, zero_lt_one, T_ba, zero_lt_one.trans_le hT_ba.1,
      hG ▸ hcons zero_le_one (zero_le_one.trans hT_ba.1)⟩
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, heq ▸ hcons zero_le_one zero_le_one⟩
  · obtain ⟨T_big, hT_big, hlt_star⟩ := nonEmptyLimit_lt_of_large_T_ab (x_star := x_star) hφ hx₀
      hw₀ hD_lt hab parent hparent hreach hs0 hs_plus hℓ_plus hS_pos hS_eq hℓ_minus
      (sub_pos.mpr h_lt_a) (fun t ht ↦ by linarith [(abs_le.mp (hfree a b hab t ht)).2])
    obtain ⟨T_ab, hT_ab, hG⟩ := intermediate_value_Icc' hT_big.le
      ((continuousOn_nonEmptyLimit_left hφ hx₀ hw₀ hD_lt hab parent hparent hreach hs0 hs_plus
        hℓ_plus hS_pos hS_eq hℓ_minus zero_lt_one).mono hsub) ⟨hlt_star.le, hgt.le⟩
    exact ⟨T_ab, zero_lt_one.trans_le hT_ab.1, 1, zero_lt_one,
      hG ▸ hcons (zero_le_one.trans hT_ab.1) zero_le_one⟩

end
end SwitchingModel

end Papers.arxiv_2404_09849
