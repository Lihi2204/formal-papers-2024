module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maik Gröger, Sascha Troscheit, "On
   continuum real trees of circle maps and their graphs", arXiv:2401.08479,
   https://arxiv.org/abs/2401.08479. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08479.CircleExcursion
public import Papers.arxiv_2401_08479.TreeVariationEquiv
public import Papers.arxiv_2401_08479.VariationContent

/-!
# Errata Counterexample Witnesses for `arXiv:2401.08479`

This module provides explicit, machine-checked counterexamples witnessing mathematical errata in
Gröger and Troscheit (*On continuum real trees of circle maps and their graphs*, `arXiv:2401.08479`)
under standard Lean axioms:

- `Papers.arxiv_2401_08479.asymCircleMap`,
  `Papers.arxiv_2401_08479.erratum_excursionShift_counterexample`:
  asymmetric circle map with unique minimum at `1/4`, disproving both $f(x - a) + f(a)$ and
  $f(x - a) - f(a)$ as excursion shifts (`ContinuumTreeDuals.tex`, lines 347–355).
- `Papers.arxiv_2401_08479.nonMonotoneExcursion`,
  `Papers.arxiv_2401_08479.nonMonotoneCircle`,
  `Papers.arxiv_2401_08479.erratum_stepCount_not_monotone`:
  excursion with $M_1 = 10$ and $M_{4/5} \le 8$, disproving monotonicity of $M_r$ and $V_r^1$ in
  $r$ (`ContinuumTreeDuals.tex`, line 996).
- `Papers.arxiv_2401_08479.driftExcursionF`,
  `Papers.arxiv_2401_08479.driftExcursionG`,
  `Papers.arxiv_2401_08479.driftCircleF`,
  `Papers.arxiv_2401_08479.driftCircleG`,
  `Papers.arxiv_2401_08479.erratum_quasiSubadditivity_scale_half_false`:
  drifting excursion pairs showing that quasi-subadditivity of $(p, r)$-variation fails at scale
  $r / 2$ for every fixed $C \in \mathbb{R}$ and $p \ge 1$ (`ContinuumTreeDuals.tex`, lines
  1159–1166).

## Source correspondence

- `ContinuumTreeDuals.tex` (`arXiv:2401.08479`):
  - Section 2 (lines 347–355): `erratum_excursionShift_counterexample`.
  - Section 4, Lemma 4.5 proof (line 996): `erratum_stepCount_not_monotone`.
  - Section 4, quasi-subadditivity remark (lines 1159–1166):
    `erratum_quasiSubadditivity_scale_half_excursion_false`,
    `erratum_quasiSubadditivity_scale_half_false`.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_08479

/-! ### 0. Private Piecewise-Linear, Shift, and Step-Count Helpers -/

private lemma ite_true_eq {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split_ifs; rfl

private lemma ite_false_eq {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  split_ifs; rfl

private noncomputable def pwLinearUniform (M : ℕ) (v : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (M + 1), v k * max (0 : ℝ) (1 - |t * (M : ℝ) - (k : ℝ)|)

private lemma continuous_pwLinearUniform (M : ℕ) (v : ℕ → ℝ) :
    Continuous (pwLinearUniform M v) := by
  unfold pwLinearUniform
  induction M + 1 with
  | zero => simp [continuous_const]
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (continuous_const.mul (continuous_const.max
      (continuous_const.sub ((continuous_id.mul continuous_const).sub continuous_const).abs)))

private lemma pwLinearUniform_eq_on_Icc {M : ℕ} (v : ℕ → ℝ) {j : ℕ} (hj : j < M) {t : ℝ}
    (ht1 : (j : ℝ) / M ≤ t) (ht2 : t ≤ ((j + 1 : ℕ) : ℝ) / M) :
    pwLinearUniform M v t =
      (1 - (t * (M : ℝ) - (j : ℝ))) * v j + (t * (M : ℝ) - (j : ℝ)) * v (j + 1) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  have hju : (j : ℝ) ≤ t * (M : ℝ) := (div_le_iff₀ hM_pos).mp ht1
  have hju1 : t * (M : ℝ) ≤ (j : ℝ) + 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using (le_div_iff₀ hM_pos).mp ht2
  have hsub : ({j, j + 1} : Finset ℕ) ⊆ Finset.range (M + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hk ⊢
    rcases hk with rfl | rfl <;> omega
  have hsum : pwLinearUniform M v t =
      ∑ k ∈ ({j, j + 1} : Finset ℕ), v k * max (0 : ℝ) (1 - |t * (M : ℝ) - (k : ℝ)|) := by
    unfold pwLinearUniform
    refine (Finset.sum_subset hsub fun k _ hk_not ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
    have hge1 : 1 ≤ |t * (M : ℝ) - (k : ℝ)| := by
      rcases lt_or_gt_of_ne hk_not.1 with hlt | hgt
      · have hkj : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hk1 : j + 1 < k := Nat.lt_of_le_of_ne hgt (Ne.symm hk_not.2)
        have hk_ge : (j : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hk1
        rw [abs_of_nonpos (by linarith)]; linarith
    rw [max_eq_left (by linarith)]; ring
  rw [hsum, Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self j))]
  have h1 : |t * (M : ℝ) - (j : ℝ)| = t * (M : ℝ) - (j : ℝ) := abs_of_nonneg (by linarith)
  have h2 : |t * (M : ℝ) - ((j + 1 : ℕ) : ℝ)| = (j : ℝ) + 1 - t * (M : ℝ) := by
    rw [abs_of_nonpos (by push_cast; linarith)]; push_cast; ring
  rw [h1, h2, max_eq_right (by linarith), max_eq_right (by linarith)]; ring

private lemma pwLinearUniform_node {M : ℕ} (hM : 0 < M) (v : ℕ → ℝ) {k : ℕ} (hk : k ≤ M) :
    pwLinearUniform M v ((k : ℝ) / M) = v k := by
  have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · have hlt : k - 1 < k := Nat.sub_lt hM zero_lt_one
    have h1 : (((k - 1 : ℕ) : ℝ) / k) ≤ (k : ℝ) / k := by gcongr
    have h2 : (k : ℝ) / k ≤ (((k - 1 + 1 : ℕ) : ℝ) / k) := by
      rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hM)]
    rw [pwLinearUniform_eq_on_Icc (M := k) v hlt h1 h2,
      Nat.sub_add_cancel (Nat.succ_le_of_lt hM), div_mul_cancel₀ _ hM_ne]
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hM), Nat.cast_one]
    rw [hk1]; ring
  · have h2 : (k : ℝ) / M ≤ (((k + 1 : ℕ) : ℝ) / M) := by gcongr; omega
    rw [pwLinearUniform_eq_on_Icc (M := M) v hk_lt le_rfl h2, div_mul_cancel₀ _ hM_ne]; ring

private lemma pwLinearUniform_zero_eq {M : ℕ} (hM : 0 < M) (v : ℕ → ℝ) :
    pwLinearUniform M v 0 = v 0 := by
  simpa using pwLinearUniform_node hM v (Nat.zero_le M)

private lemma pwLinearUniform_one_eq {M : ℕ} (hM : 0 < M) (v : ℕ → ℝ) :
    pwLinearUniform M v 1 = v M := by
  have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  simpa [div_self hM_ne] using pwLinearUniform_node hM v le_rfl

private lemma pwLinearUniform_affine_mem {M : ℕ} (hM : 0 < M) (v : ℕ → ℝ) (c a b : ℝ)
    {j₀ j₁ : ℕ} (hj : j₀ < j₁) (hj1 : j₁ ≤ M)
    (hv : ∀ k, j₀ ≤ k → k ≤ j₁ → v k + c * (k : ℝ) ∈ Icc a b)
    {t : ℝ} (ht1 : (j₀ : ℝ) / M ≤ t) (ht2 : t ≤ (j₁ : ℝ) / M) :
    pwLinearUniform M v t + c * (M : ℝ) * t ∈ Icc a b := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have ht0 : 0 ≤ t := (div_nonneg (Nat.cast_nonneg _) hM_pos.le).trans ht1
  rcases eq_or_lt_of_le ht2 with rfl | ht_lt
  · rw [pwLinearUniform_node hM v hj1]
    have hmul : c * (M : ℝ) * ((j₁ : ℝ) / M) = c * (j₁ : ℝ) := by field_simp [hM_pos.ne']
    rw [hmul]; exact hv j₁ hj.le le_rfl
  · let j := Nat.floor (t * (M : ℝ))
    have hj_ge : j₀ ≤ j := Nat.le_floor (by simpa using (div_le_iff₀ hM_pos).mp ht1)
    have hj_lt : j < j₁ :=
      Nat.floor_lt (mul_nonneg ht0 hM_pos.le) |>.mpr ((lt_div_iff₀ hM_pos).mp ht_lt)
    have hj_le : (j : ℝ) ≤ t * (M : ℝ) := Nat.floor_le (mul_nonneg ht0 hM_pos.le)
    have hlt_j1 : t * (M : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one (t * (M : ℝ))
    have hIcc := pwLinearUniform_eq_on_Icc (M := M) v (hj_lt.trans_le hj1)
      ((div_le_iff₀ hM_pos).mpr hj_le) ((le_div_iff₀ hM_pos).mpr (by push_cast; linarith))
    let s := t * (M : ℝ) - (j : ℝ)
    have hs : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hMt : (M : ℝ) * t = (1 - s) * (j : ℝ) + s * ((j + 1 : ℕ) : ℝ) := by
      dsimp [s]; push_cast; ring
    have heq : pwLinearUniform M v t + c * (M : ℝ) * t =
        (1 - s) * (v j + c * (j : ℝ)) + s * (v (j + 1) + c * ((j + 1 : ℕ) : ℝ)) := by
      rw [hIcc, show c * (M : ℝ) * t = c * ((M : ℝ) * t) by ring, hMt]
      dsimp [s]; ring
    rw [heq]
    have h1 := hv j hj_ge hj_lt.le
    have h2 := hv (j + 1) (by omega) hj_lt
    refine ⟨?_, ?_⟩ <;> nlinarith [hs.1, hs.2, h1.1, h1.2, h2.1, h2.2]

private lemma pwLinearUniform_mem_of_range {M : ℕ} (hM : 0 < M) (v : ℕ → ℝ) (a b : ℝ)
    {j₀ j₁ : ℕ} (hj : j₀ < j₁) (hj1 : j₁ ≤ M) (hv : ∀ k, j₀ ≤ k → k ≤ j₁ → v k ∈ Icc a b)
    {t : ℝ} (ht1 : (j₀ : ℝ) / M ≤ t) (ht2 : t ≤ (j₁ : ℝ) / M) :
    pwLinearUniform M v t ∈ Icc a b := by
  simpa using pwLinearUniform_affine_mem hM v 0 a b hj hj1 (by simpa using hv) ht1 ht2

private lemma pwLinearUniform_mem_Icc {M : ℕ} (hM : 0 < M) (v : ℕ → ℝ) (a b : ℝ)
    (hv : ∀ k ≤ M, v k ∈ Icc a b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    pwLinearUniform M v t ∈ Icc a b := by
  have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  exact pwLinearUniform_mem_of_range hM v a b (j₀ := 0) (j₁ := M) hM le_rfl
    (fun k _ hk ↦ hv k hk) (by simpa using ht.1) (by simpa [div_self hM_ne] using ht.2)

private lemma hasDiscretisedStepPartition_congr {r : ℝ} {g₁ g₂ : ℝ → ℝ}
    (heq : EqOn g₁ g₂ (Icc 0 1)) {n : ℕ} :
    HasDiscretisedStepPartition r g₁ n ↔ HasDiscretisedStepPartition r g₂ n := by
  simp only [hasDiscretisedStepPartition_iff]
  constructor <;> rintro ⟨x, hx_mono, hx_step⟩ <;> refine ⟨x, hx_mono, fun i ↦ ?_⟩
  · rw [← heq (x i.succ).2, ← heq (x i.castSucc).2]; exact hx_step i
  · rw [heq (x i.succ).2, heq (x i.castSucc).2]; exact hx_step i

private lemma discretisedStepCount_congr {r : ℝ} {g₁ g₂ : ℝ → ℝ} (heq : EqOn g₁ g₂ (Icc 0 1)) :
    discretisedStepCount r g₁ = discretisedStepCount r g₂ := by
  simp only [discretisedStepCount_def]
  congr 1; ext n; exact hasDiscretisedStepPartition_congr heq

private lemma hasDiscretisedStepPartition_rev_imp {r : ℝ} {g : ℝ → ℝ} {n : ℕ}
    (h : HasDiscretisedStepPartition r g n) :
    HasDiscretisedStepPartition r (fun t ↦ g (1 - t)) n := by
  rw [hasDiscretisedStepPartition_iff] at h ⊢
  obtain ⟨x, hx_mono, hx_step⟩ := h
  let y : Fin (n + 1) → Icc (0 : ℝ) 1 := fun j ↦
    ⟨1 - (x ⟨n - j.1, by omega⟩).1, sub_nonneg.mpr (x _).2.2, sub_le_self 1 (x _).2.1⟩
  refine ⟨y, fun a b hab ↦ ?_, fun i ↦ ?_⟩
  · rw [← Subtype.coe_lt_coe]
    let a' : Fin (n + 1) := ⟨n - b.1, by omega⟩
    let b' : Fin (n + 1) := ⟨n - a.1, by omega⟩
    have hlt : (x a').1 < (x b').1 :=
      Subtype.coe_lt_coe.mpr (hx_mono (show a' < b' from Fin.mk_lt_mk.mpr (by omega)))
    dsimp only [y, a', b'] at hlt ⊢; linarith
  · let k : Fin n := ⟨n - 1 - i.1, by omega⟩
    have h1 : 1 - (y i.succ).1 = (x k.castSucc).1 := by
      have : (⟨n - i.succ.1, by omega⟩ : Fin (n + 1)) = k.castSucc :=
        Fin.ext (by simp [k]; omega)
      dsimp only [y]; rw [this]; ring
    have h2 : 1 - (y i.castSucc).1 = (x k.succ).1 := by
      have : (⟨n - i.castSucc.1, by omega⟩ : Fin (n + 1)) = k.succ :=
        Fin.ext (by simp [k]; omega)
      dsimp only [y]; rw [this]; ring
    rw [h1, h2, abs_sub_comm]; exact hx_step k

private lemma discretisedStepCount_rev (r : ℝ) (g : ℝ → ℝ) :
    discretisedStepCount r (fun t ↦ g (1 - t)) = discretisedStepCount r g := by
  simp only [discretisedStepCount_def]
  congr 1; ext n
  refine ⟨fun h ↦ ?_, hasDiscretisedStepPartition_rev_imp⟩
  simpa [sub_sub_cancel] using hasDiscretisedStepPartition_rev_imp h

private lemma discretisedStepCount_le_of_forall {r : ℝ} {g : ℝ → ℝ} {m : ℕ}
    (h : ∀ n, HasDiscretisedStepPartition r g n → n ≤ m) :
    discretisedStepCount r g ≤ m := by
  rw [discretisedStepCount_def]
  exact csSup_le ⟨0, hasDiscretisedStepPartition_zero r g⟩ h

private noncomputable def shiftUnit (g : ℝ → ℝ) (s₀ t : ℝ) : ℝ :=
  if t ≤ 1 - s₀ then g (s₀ + t) else g (s₀ + t - 1)

private lemma circleExcursion_eq_shiftUnit_of_eq_Ico {f : C(UnitAddCircle, ℝ)} {g : ℝ → ℝ}
    (hfg : ∀ t ∈ Ico (0 : ℝ) 1, f (t : UnitAddCircle) = g t) (hg0 : g 0 = 0) (hg1 : g 1 = 0)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ico (0 : ℝ) 1) (hgs₀ : g s₀ = 0)
    (hmin : circleMinPoint f = (s₀ : UnitAddCircle)) :
    EqOn (circleExcursion f) (shiftUnit g s₀) (Icc 0 1) := by
  intro t ht
  rw [circleExcursion_def, hmin, hfg s₀ hs₀, hgs₀, sub_zero, ← AddCircle.coe_add]
  unfold shiftUnit
  split_ifs with hle
  · rcases eq_or_lt_of_le hle with ht_eq | ht_lt
    · have hsum : s₀ + t = 1 := by linarith
      rw [hsum, AddCircle.coe_period, ← AddCircle.coe_zero,
        hfg 0 (left_mem_Ico.mpr zero_lt_one), hg0, hg1]
    · exact hfg (s₀ + t) ⟨by linarith [hs₀.1, ht.1], by linarith⟩
  · push Not at hle
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · have hper : ((s₀ + 1 : ℝ) : UnitAddCircle) = (s₀ : UnitAddCircle) := by
        rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
      rw [hper, hfg s₀ hs₀, show s₀ + 1 - 1 = s₀ by ring, hgs₀]
    · have hper : ((s₀ + t : ℝ) : UnitAddCircle) = ((s₀ + t - 1 : ℝ) : UnitAddCircle) := by
        rw [← sub_eq_zero, ← AddCircle.coe_sub, show s₀ + t - (s₀ + t - 1) = 1 by ring,
          AddCircle.coe_period]
      rw [hper]
      exact hfg (s₀ + t - 1) ⟨by linarith, by linarith [hs₀.2]⟩

private lemma circleMinPoint_liftIco_zero {f : C(UnitAddCircle, ℝ)} {g : ℝ → ℝ}
    (hfg : ∀ t ∈ Ico (0 : ℝ) 1, f (t : UnitAddCircle) = g t)
    (hg0 : g 0 = 0) (hgnn : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ g t) :
    ∃ s₀ ∈ Ico (0 : ℝ) 1, circleMinPoint f = (s₀ : UnitAddCircle) ∧ g s₀ = 0 := by
  obtain ⟨s₀, hs₀, hs₀_eq⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) (circleMinPoint f)
  have hnonneg : ∀ x : UnitAddCircle, 0 ≤ f x := fun x ↦ by
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) x
    rw [hfg t ht]; exact hgnn t ht
  have hzero : f 0 = 0 := by
    rw [← AddCircle.coe_zero, hfg 0 (left_mem_Ico.mpr zero_lt_one), hg0]
  have hmin0 : f (circleMinPoint f) = 0 :=
    le_antisymm ((circleMinPoint_le f 0).trans_eq hzero) (hnonneg _)
  exact ⟨s₀, hs₀, hs₀_eq.symm, by rw [← hfg s₀ hs₀, hs₀_eq, hmin0]⟩

private lemma alternating_half_steps_of_lt_one {h : ℝ → ℝ}
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ h t ∧ h t < 1) {a b c : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (_ : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (h1 : |h b - h a| = 1 / 2) (h2 : |h c - h b| = 1 / 2) :
    (h b = h a + 1 / 2 ∧ h c = h b - 1 / 2) ∨ (h b = h a - 1 / 2 ∧ h c = h b + 1 / 2) := by
  have ha_bd := hb a ha
  have hc_bd := hb c hc
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp h1 with h1p | h1m <;>
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp h2 with h2p | h2m
  · exfalso; linarith
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exfalso; linarith

/-! ### 1. Excursion-Shift Erratum Counterexample (`ContinuumTreeDuals.tex`, ll. 347–355) -/

private noncomputable def asymRaw (t : ℝ) : ℝ :=
  if t ≤ 1 / 4 then 2 - 4 * t else 1 + (4 / 3) * (t - 1 / 4)

private lemma asymRaw_eq_max (t : ℝ) :
    asymRaw t = max (2 - 4 * t) (1 + (4 / 3) * (t - 1 / 4)) := by
  dsimp [asymRaw]
  split_ifs <;> [exact (max_eq_left (by linarith)).symm; exact (max_eq_right (by linarith)).symm]

/-- Asymmetric continuous circle map lifting
`t ↦ if t ≤ 1 / 4 then 2 - 4 * t else 1 + (4 / 3) * (t - 1 / 4)` on `[0, 1]`. -/
noncomputable def asymCircleMap : C(UnitAddCircle, ℝ) where
  toFun := AddCircle.liftIco (1 : ℝ) 0 asymRaw
  continuous_toFun := by
    refine AddCircle.liftIco_zero_continuous (by norm_num [asymRaw]) ?_
    have hcont : Continuous (fun t : ℝ ↦ max (2 - 4 * t) (1 + (4 / 3) * (t - 1 / 4))) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).max
        (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
    exact (hcont.congr fun t ↦ (asymRaw_eq_max t).symm).continuousOn

/-- Pointwise evaluation of `asymCircleMap` on representatives `t ∈ [0, 1)`. -/
@[simp]
theorem asymCircleMap_coe_apply {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    asymCircleMap (t : UnitAddCircle) =
      if t ≤ 1 / 4 then 2 - 4 * t else 1 + (4 / 3) * (t - 1 / 4) := by
  change AddCircle.liftIco (1 : ℝ) 0 asymRaw (t : UnitAddCircle) = _
  rw [AddCircle.liftIco_zero_coe_apply (by simpa using ht)]
  rfl

private lemma asymCircleMap_ge_one (x : UnitAddCircle) : 1 ≤ asymCircleMap x := by
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) x
  rw [asymCircleMap_coe_apply ht]; split_ifs <;> linarith

private lemma asymCircleMap_eq_one_iff (x : UnitAddCircle) :
    asymCircleMap x = 1 ↔ x = ((1 / 4 : ℝ) : UnitAddCircle) := by
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) x
  rw [asymCircleMap_coe_apply ht]
  constructor
  · intro heq
    split_ifs at heq
    · rw [show t = 1 / 4 by linarith]
    · exfalso; linarith
  · intro hcoe
    have ht4 : t = 1 / 4 :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (by simpa using ht)
        (by norm_num : (1 / 4 : ℝ) ∈ Ico 0 (0 + 1))).mp hcoe
    subst ht4; norm_num

/-- `asymCircleMap` is non-constant on `UnitAddCircle`. -/
theorem asymCircleMap_nonconstant :
    ∃ x y : UnitAddCircle, asymCircleMap x ≠ asymCircleMap y := by
  refine ⟨((0 : ℝ) : UnitAddCircle), ((1 / 4 : ℝ) : UnitAddCircle), ?_⟩
  rw [asymCircleMap_coe_apply (left_mem_Ico.mpr zero_lt_one),
    asymCircleMap_coe_apply (by norm_num : (1 / 4 : ℝ) ∈ Ico 0 1)]
  norm_num

/-- `circleMinPoint asymCircleMap = ((1 / 4 : ℝ) : UnitAddCircle)` (unique global minimum `1`). -/
theorem circleMinPoint_asymCircleMap :
    circleMinPoint asymCircleMap = ((1 / 4 : ℝ) : UnitAddCircle) := by
  have hle := circleMinPoint_le asymCircleMap ((1 / 4 : ℝ) : UnitAddCircle)
  have h1 : asymCircleMap ((1 / 4 : ℝ) : UnitAddCircle) = 1 :=
    (asymCircleMap_eq_one_iff _).mpr rfl
  exact (asymCircleMap_eq_one_iff _).mp
    (le_antisymm (hle.trans_eq h1) (asymCircleMap_ge_one _))

/-- Erratum witness (`ContinuumTreeDuals.tex`, ll. 347–355): for the non-constant circle map
`asymCircleMap` with unique minimizer `a = 1/4` (`f(a) = 1`), neither
`t ↦ f(t - a) + f(a)` nor `t ↦ f(t - a) - f(a)` is an excursion function on `[0, 1]`
(at `t = 0` they evaluate to `8 / 3 ≠ 0` and `2 / 3 ≠ 0`). -/
theorem erratum_excursionShift_counterexample :
    (∃ x y : UnitAddCircle, asymCircleMap x ≠ asymCircleMap y) ∧
    circleMinPoint asymCircleMap = ((1 / 4 : ℝ) : UnitAddCircle) ∧
    ¬ IsExcursion (fun t : ℝ ↦
      asymCircleMap ((t : UnitAddCircle) - circleMinPoint asymCircleMap) +
        asymCircleMap (circleMinPoint asymCircleMap)) ∧
    ¬ IsExcursion (fun t : ℝ ↦
      asymCircleMap ((t : UnitAddCircle) - circleMinPoint asymCircleMap) -
        asymCircleMap (circleMinPoint asymCircleMap)) := by
  have hmin := circleMinPoint_asymCircleMap
  have hfmin : asymCircleMap (circleMinPoint asymCircleMap) = 1 :=
    (asymCircleMap_eq_one_iff _).mpr hmin
  have hneg : ((0 : ℝ) : UnitAddCircle) - circleMinPoint asymCircleMap =
      ((3 / 4 : ℝ) : UnitAddCircle) := by
    rw [hmin, AddCircle.coe_zero, zero_sub, eq_comm, ← sub_eq_zero, sub_neg_eq_add,
      ← AddCircle.coe_add]
    norm_num [AddCircle.coe_period]
  have hf34 : asymCircleMap ((3 / 4 : ℝ) : UnitAddCircle) = 5 / 3 := by
    rw [asymCircleMap_coe_apply (by norm_num : (3 / 4 : ℝ) ∈ Ico 0 1)]; norm_num
  refine ⟨asymCircleMap_nonconstant, hmin, ?_, ?_⟩ <;>
    · intro hex
      have h0 := hex.zero_eq
      rw [hneg, hf34, hfmin] at h0
      norm_num at h0

/-! ### 2. Non-Monotonicity of `discretisedStepCount` (`ContinuumTreeDuals.tex`, l. 996) -/

private def nonMonotoneNodes : ℕ → ℝ
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 2 | 5 => 3 | _ => 0

/-- Continuous piecewise-linear excursion on `[0, 1]` through vertices
`(0, 0), (1/6, 1), (2/6, 0), (3/6, 3), (4/6, 2), (5/6, 3), (1, 0)`. -/
noncomputable def nonMonotoneExcursion (t : ℝ) : ℝ :=
  pwLinearUniform 6 nonMonotoneNodes t

/-- Circle lift of `nonMonotoneExcursion`. -/
noncomputable def nonMonotoneCircle : C(UnitAddCircle, ℝ) where
  toFun := AddCircle.liftIco (1 : ℝ) 0 nonMonotoneExcursion
  continuous_toFun :=
    AddCircle.liftIco_zero_continuous
      (by
        dsimp only [nonMonotoneExcursion]
        rw [pwLinearUniform_zero_eq (by norm_num), pwLinearUniform_one_eq (by norm_num)]
        rfl)
      (continuous_pwLinearUniform 6 nonMonotoneNodes).continuousOn

/-- Pointwise evaluation of `nonMonotoneCircle` on representatives `t ∈ [0, 1)`. -/
@[simp]
theorem nonMonotoneCircle_coe_apply {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    nonMonotoneCircle (t : UnitAddCircle) = nonMonotoneExcursion t := by
  change AddCircle.liftIco (1 : ℝ) 0 nonMonotoneExcursion (t : UnitAddCircle) = _
  rw [AddCircle.liftIco_zero_coe_apply (by simpa using ht)]

private lemma nonMonotoneExcursion_seg0 {t : ℝ} (ht1 : 0 ≤ t) (ht2 : t ≤ 1 / 6) :
    nonMonotoneExcursion t = 6 * t := by
  have h := pwLinearUniform_eq_on_Icc (M := 6) nonMonotoneNodes (j := 0) (t := t) (by omega)
    (by norm_num; linarith) (by norm_num; linarith)
  dsimp [nonMonotoneExcursion]; rw [h]; norm_num [nonMonotoneNodes]; ring

private lemma nonMonotoneExcursion_seg1 {t : ℝ} (ht1 : 1 / 6 ≤ t) (ht2 : t ≤ 1 / 3) :
    nonMonotoneExcursion t = 2 - 6 * t := by
  have h := pwLinearUniform_eq_on_Icc (M := 6) nonMonotoneNodes (j := 1) (t := t) (by omega)
    (by norm_num; linarith) (by norm_num; linarith)
  dsimp [nonMonotoneExcursion]; rw [h]; norm_num [nonMonotoneNodes]; ring

private lemma nonMonotoneExcursion_seg2 {t : ℝ} (ht1 : 1 / 3 ≤ t) (ht2 : t ≤ 1 / 2) :
    nonMonotoneExcursion t = 18 * t - 6 := by
  have h := pwLinearUniform_eq_on_Icc (M := 6) nonMonotoneNodes (j := 2) (t := t) (by omega)
    (by norm_num; linarith) (by norm_num; linarith)
  dsimp [nonMonotoneExcursion]; rw [h]; norm_num [nonMonotoneNodes]; ring

private lemma nonMonotoneExcursion_seg3 {t : ℝ} (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 2 / 3) :
    nonMonotoneExcursion t = 6 - 6 * t := by
  have h := pwLinearUniform_eq_on_Icc (M := 6) nonMonotoneNodes (j := 3) (t := t) (by omega)
    (by norm_num; linarith) (by norm_num; linarith)
  dsimp [nonMonotoneExcursion]; rw [h]; norm_num [nonMonotoneNodes]; ring

private lemma nonMonotoneExcursion_seg4 {t : ℝ} (ht1 : 2 / 3 ≤ t) (ht2 : t ≤ 5 / 6) :
    nonMonotoneExcursion t = 6 * t - 2 := by
  have h := pwLinearUniform_eq_on_Icc (M := 6) nonMonotoneNodes (j := 4) (t := t) (by omega)
    (by norm_num; linarith) (by norm_num; linarith)
  dsimp [nonMonotoneExcursion]; rw [h]; norm_num [nonMonotoneNodes]; ring

private lemma nonMonotoneExcursion_seg5 {t : ℝ} (ht1 : 5 / 6 ≤ t) (ht2 : t ≤ 1) :
    nonMonotoneExcursion t = 18 - 18 * t := by
  have h := pwLinearUniform_eq_on_Icc (M := 6) nonMonotoneNodes (j := 5) (t := t) (by omega)
    (by norm_num; linarith) (by norm_num; linarith)
  dsimp [nonMonotoneExcursion]; rw [h]; norm_num [nonMonotoneNodes]; ring

/-- `nonMonotoneExcursion` is an excursion function on `[0, 1]`. -/
theorem isExcursion_nonMonotoneExcursion : IsExcursion nonMonotoneExcursion := by
  rw [isExcursion_iff]
  refine ⟨(continuous_pwLinearUniform 6 nonMonotoneNodes).continuousOn, ?_, ?_, ?_⟩
  · rw [nonMonotoneExcursion_seg0 le_rfl (by norm_num)]; ring
  · rw [nonMonotoneExcursion_seg5 (by norm_num) le_rfl]; ring
  · intro t ht
    refine (pwLinearUniform_mem_of_range (M := 6) (by norm_num) nonMonotoneNodes 0 3
      (j₀ := 0) (j₁ := 6) (by norm_num) le_rfl (fun k _ hk ↦ ?_)
      (by norm_num; exact ht.1) (by norm_num; exact ht.2)).1
    interval_cases k <;> norm_num [nonMonotoneNodes]

private noncomputable def nonMonotonePts : ℕ → ℝ
  | 0 => 0 | 1 => 1 / 6 | 2 => 1 / 3 | 3 => 7 / 18 | 4 => 4 / 9 | 5 => 1 / 2
  | 6 => 2 / 3 | 7 => 5 / 6 | 8 => 8 / 9 | 9 => 17 / 18 | _ => 1

/-- `10 ≤ discretisedStepCount 1 nonMonotoneExcursion`. -/
theorem ten_le_discretisedStepCount_one_nonMonotoneExcursion :
    10 ≤ discretisedStepCount 1 nonMonotoneExcursion := by
  have hmem : ∀ j : Fin 11, nonMonotonePts j.1 ∈ Icc (0 : ℝ) 1 := fun j ↦ by
    fin_cases j <;> norm_num [nonMonotonePts]
  let x : Fin 11 → Icc (0 : ℝ) 1 := fun j ↦ ⟨nonMonotonePts j.1, hmem j⟩
  have hx_mono : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> simp only [x, Subtype.mk_lt_mk, nonMonotonePts] <;> norm_num
  have hval : ∀ j : Fin 11, nonMonotoneExcursion (nonMonotonePts j.1) =
      match j with
      | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 3
      | 6 => 2 | 7 => 3 | 8 => 2 | 9 => 1 | 10 => 0 := by
    intro j; fin_cases j <;> dsimp [nonMonotonePts]
    · rw [nonMonotoneExcursion_seg0 (by norm_num) (by norm_num)]; norm_num
    · rw [nonMonotoneExcursion_seg0 (by norm_num) (by norm_num)]; norm_num
    · rw [nonMonotoneExcursion_seg1 (by norm_num) (by norm_num)]; norm_num
    · rw [nonMonotoneExcursion_seg2 (by norm_num) (by norm_num)]; norm_num
    · rw [nonMonotoneExcursion_seg2 (by norm_num) (by norm_num)]; norm_num
    · rw [nonMonotoneExcursion_seg2 (by norm_num) (by norm_num)]; norm_num
    · rw [nonMonotoneExcursion_seg3 (by norm_num) (by norm_num)]; norm_num
    · rw [nonMonotoneExcursion_seg4 (by norm_num) (by norm_num)]; norm_num
    · rw [nonMonotoneExcursion_seg5 (by norm_num) (by norm_num)]; norm_num
    · rw [nonMonotoneExcursion_seg5 (by norm_num) (by norm_num)]; norm_num
    · rw [nonMonotoneExcursion_seg5 (by norm_num) (by norm_num)]; norm_num
  have hx_step : ∀ i : Fin 10,
      |nonMonotoneExcursion (x i.succ).1 - nonMonotoneExcursion (x i.castSucc).1| = 1 := by
    intro i; dsimp only [x]; rw [hval i.succ, hval i.castSucc]; fin_cases i <;> norm_num
  exact HasDiscretisedStepPartition.le_discretisedStepCount zero_lt_one
    isExcursion_nonMonotoneExcursion.continuousOn
    (hasDiscretisedStepPartition_iff.mpr ⟨x, hx_mono, hx_step⟩)

private noncomputable def segPhi (s : Fin 6) (u : ℝ) : ℕ :=
  match s with
  | 0 => if u ≤ 3 then 8 else 7
  | 1 => if u ≤ 1 then 6 else if u ≤ 3 then 8 else 7
  | 2 =>
    if u < 2 then 6 else if u ≤ 3 then 8 else if u < 6 then 5 else if u ≤ 7 then 7
    else if u < 8 then 3 else if u < 10 then 4 else if u ≤ 11 then 6 else if u < 12 then 2
    else if u < 14 then 3 else 5
  | 3 => if 14 ≤ u then 5 else if 12 ≤ u then 3 else if 11 < u then 2 else 4
  | 4 => if 12 ≤ u then 3 else if 11 < u then 2 else 4
  | 5 => if 12 ≤ u then 3 else if 8 ≤ u then 2 else if 4 ≤ u then 1 else 0

private noncomputable def nonMonotoneSeg (t : ℝ) : Fin 6 :=
  if 5 / 6 ≤ t then 5
  else if 2 / 3 ≤ t then 4
  else if 1 / 2 ≤ t then 3
  else if 1 / 3 ≤ t then 2
  else if 1 / 6 ≤ t then 1
  else 0

private lemma nonMonotoneSeg_mono {x y : ℝ} (hxy : x ≤ y) :
    nonMonotoneSeg x ≤ nonMonotoneSeg y := by
  dsimp [nonMonotoneSeg]
  split_ifs <;> first | exact Fin.le_iff_val_le_val.mpr (by omega) | linarith

private lemma segPhi_le_eight (s : Fin 6) (u : ℝ) : segPhi s u ≤ 8 := by
  fin_cases s <;> dsimp [segPhi] <;> split_ifs <;> omega

private lemma segPhi_five_le_three (u : ℝ) : segPhi 5 u ≤ 3 := by
  dsimp [segPhi]; split_ifs <;> omega

private lemma segPhi_two_drop_of_ge4 {s : Fin 6} (hs : s = 0 ∨ s = 1) {ux uy : ℝ}
    (_ : 0 ≤ ux) (hy0 : 0 ≤ uy) (hstep : uy = ux + 4 ∨ uy = ux - 4)
    (hs0 : s = 0 → ux < 5) (hs1 : s = 1 → 0 < ux ∧ ux ≤ 5) :
    segPhi 2 uy + 1 ≤ segPhi s ux := by
  rcases hstep with rfl | rfl
  · rcases le_or_gt ux 1 with h1 | h1
    · have h2 : segPhi 2 (ux + 4) = 5 := by
        dsimp [segPhi]
        repeat (first | rw [ite_true_eq (by linarith)] | rw [ite_false_eq (by linarith)])
      have h6 : 6 ≤ segPhi s ux := by
        rcases hs with rfl | rfl <;> dsimp [segPhi] <;> split_ifs <;> omega
      omega
    · rcases le_or_gt ux 3 with h3 | h3
      · have h2 : segPhi 2 (ux + 4) ≤ 7 := by
          rcases lt_or_ge (ux + 4) 6 with h6 | h6
          · dsimp [segPhi]
            (repeat (first | rw [ite_true_eq (by linarith)] | rw [ite_false_eq (by linarith)]))
            omega
          · dsimp [segPhi]
            repeat (first | rw [ite_true_eq (by linarith)] | rw [ite_false_eq (by linarith)])
        have hsx : segPhi s ux = 8 := by
          rcases hs with rfl | rfl <;> dsimp [segPhi] <;> split_ifs <;> linarith
        omega
      · have hx5 : ux ≤ 5 := by
          rcases hs with rfl | rfl <;> [exact (hs0 rfl).le; exact (hs1 rfl).2]
        have h2 : segPhi 2 (ux + 4) ≤ 4 := by
          rcases lt_or_ge (ux + 4) 8 with h8 | h8
          · dsimp [segPhi]
            (repeat (first | rw [ite_true_eq (by linarith)] | rw [ite_false_eq (by linarith)]))
            omega
          · dsimp [segPhi]
            repeat (first | rw [ite_true_eq (by linarith)] | rw [ite_false_eq (by linarith)])
        have hsx : segPhi s ux = 7 := by
          rcases hs with rfl | rfl <;> dsimp [segPhi] <;> split_ifs <;> linarith
        omega
  · have h4 : 4 ≤ ux := by linarith
    have hx5 : ux ≤ 5 := by
      rcases hs with rfl | rfl <;> [exact (hs0 rfl).le; exact (hs1 rfl).2]
    have h2 : segPhi 2 (ux - 4) = 6 := by
      dsimp [segPhi]; rw [ite_true_eq (by linarith)]
    have hsx : segPhi s ux = 7 := by
      rcases hs with rfl | rfl <;> dsimp [segPhi] <;> split_ifs <;> linarith
    omega

private lemma segPhi_two_self_step {ux uy : ℝ} (hx0 : 0 ≤ ux) (hy15 : uy < 15)
    (huy : uy = ux + 4) : segPhi 2 uy + 1 ≤ segPhi 2 ux := by
  subst huy
  rcases lt_or_ge ux 2 with h2 | h2
  · dsimp [segPhi]
    repeat (first | rw [ite_true_eq (by linarith)] | rw [ite_false_eq (by linarith)])
  · rcases le_or_gt ux 3 with h3 | h3
    · dsimp [segPhi]
      repeat (first | rw [ite_true_eq (by linarith)] | rw [ite_false_eq (by linarith)])
    · rcases lt_or_ge ux 4 with h4 | h4
      · dsimp [segPhi]
        (repeat (first | rw [ite_true_eq (by linarith)] | rw [ite_false_eq (by linarith)]))
        omega
      · rcases lt_or_ge ux 6 with h6 | h6
        · dsimp [segPhi]
          repeat (first | rw [ite_true_eq (by linarith)] | rw [ite_false_eq (by linarith)])
        · rcases le_or_gt ux 7 with h7 | h7
          · dsimp [segPhi]
            repeat (first | rw [ite_true_eq (by linarith)] | rw [ite_false_eq (by linarith)])
          · rcases lt_or_ge ux 8 with h8 | h8
            · dsimp [segPhi]
              repeat (first | rw [ite_true_eq (by linarith)] | rw [ite_false_eq (by linarith)])
            · rcases lt_or_ge ux 10 with h10 | h10
              · dsimp [segPhi]
                repeat (first | rw [ite_true_eq (by linarith)] | rw [ite_false_eq (by linarith)])
              · dsimp [segPhi]
                repeat (first | rw [ite_true_eq (by linarith)] | rw [ite_false_eq (by linarith)])

private lemma segPhi_two_to_34 {s : Fin 6} (hs : s = 3 ∨ s = 4) {ux uy : ℝ}
    (_ : ux < 15) (hy10 : 10 ≤ uy) (hy15 : uy ≤ 15)
    (hs3 : s = 3 → 10 < uy) (hs4 : s = 4 → uy < 15)
    (hstep : uy = ux + 4 ∨ uy = ux - 4) : segPhi s uy + 1 ≤ segPhi 2 ux := by
  rcases hstep with rfl | rfl
  · rcases le_or_gt ux 7 with h7 | h7
    · have h1 : 5 ≤ segPhi 2 ux := by
        dsimp [segPhi]
        rcases lt_or_ge ux 2 with _ | _ <;> [skip; rcases le_or_gt ux 3 with _ | _ <;>
          [skip; rcases lt_or_ge ux 6 with _ | _]] <;>
          (repeat (first | rw [ite_true_eq (by linarith)] | rw [ite_false_eq (by linarith)])) <;>
          omega
      have h2 : segPhi s (ux + 4) ≤ 4 := by
        rcases hs with rfl | rfl <;> dsimp [segPhi] <;> split_ifs <;> linarith
      omega
    · rcases lt_or_ge ux 8 with h8 | h8
      · rcases hs with rfl | rfl <;> dsimp [segPhi] <;>
          (repeat (first | rw [ite_true_eq (by linarith)] | rw [ite_false_eq (by linarith)]))
      · rcases lt_or_ge ux 10 with h10 | h10
        · rcases hs with rfl | rfl <;> dsimp [segPhi] <;>
            (repeat (first | rw [ite_true_eq (by linarith)] | rw [ite_false_eq (by linarith)]))
        · have hx11 : ux ≤ 11 := by linarith
          rcases hs with rfl | rfl <;> dsimp [segPhi]
          · repeat (first | rw [ite_true_eq (by linarith)] | rw [ite_false_eq (by linarith)])
          · have : ux + 4 < 15 := hs4 rfl
            (repeat (first | rw [ite_true_eq (by linarith)] | rw [ite_false_eq (by linarith)]))
            omega
  · rcases hs with rfl | rfl
    · have : 14 < ux := by linarith [hs3 rfl]
      dsimp [segPhi]; repeat rw [ite_false_eq (by linarith)]
    · dsimp [segPhi]; repeat rw [ite_false_eq (by linarith)]

private lemma segPhi_two_to_five {ux uy : ℝ} (_hx15 : ux < 15) (hy15 : uy ≤ 15)
    (hstep : uy = ux + 4 ∨ uy = ux - 4) : segPhi 5 uy + 1 ≤ segPhi 2 ux := by
  by_cases h78 : 7 < ux ∧ ux < 8
  · rcases hstep with rfl | rfl <;> dsimp [segPhi] <;>
      (repeat (first | rw [ite_true_eq (by linarith)] | rw [ite_false_eq (by linarith)]));
      omega
  · by_cases h1114 : 11 < ux ∧ ux < 14
    · rcases hstep with rfl | rfl
      · exfalso; linarith
      · rcases lt_or_ge ux 12 with h12 | h12 <;> dsimp [segPhi] <;>
          (repeat (first | rw [ite_true_eq (by linarith)] | rw [ite_false_eq (by linarith)]))
    · have h4 : 4 ≤ segPhi 2 ux := by
        dsimp [segPhi]
        rcases lt_or_ge ux 2 with _ | _ <;> [skip; rcases le_or_gt ux 3 with _ | _ <;>
          [skip; rcases lt_or_ge ux 6 with _ | _ <;> [skip; rcases le_or_gt ux 7 with _ | _ <;>
          [skip; rcases lt_or_ge ux 8 with _ | _ <;> [skip; rcases lt_or_ge ux 10 with _ | _ <;>
          [skip; rcases le_or_gt ux 11 with _ | _ <;> [skip; rcases lt_or_ge ux 12 with _ | _ <;>
          [skip; rcases lt_or_ge ux 14 with _ | _]]]]]]]] <;>
          (try (exfalso; apply h78; constructor <;> linarith)) <;>
          (try (exfalso; apply h1114; constructor <;> linarith)) <;>
          (repeat (first | rw [ite_true_eq (by linarith)] | rw [ite_false_eq (by linarith)])) <;>
          omega
      exact (Nat.add_le_add_right (segPhi_five_le_three uy) 1).trans h4

private lemma nonMonotoneSeg_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    match nonMonotoneSeg t with
    | 0 => t ∈ Ico 0 (1 / 6) ∧ nonMonotoneExcursion t = 6 * t
    | 1 => t ∈ Ico (1 / 6) (1 / 3) ∧ nonMonotoneExcursion t = 2 - 6 * t
    | 2 => t ∈ Ico (1 / 3) (1 / 2) ∧ nonMonotoneExcursion t = 18 * t - 6
    | 3 => t ∈ Ico (1 / 2) (2 / 3) ∧ nonMonotoneExcursion t = 6 - 6 * t
    | 4 => t ∈ Ico (2 / 3) (5 / 6) ∧ nonMonotoneExcursion t = 6 * t - 2
    | 5 => t ∈ Icc (5 / 6) 1 ∧ nonMonotoneExcursion t = 18 - 18 * t := by
  dsimp only [nonMonotoneSeg]
  split_ifs with h5 h4 h3 h2 h1
  · exact ⟨⟨h5, ht.2⟩, nonMonotoneExcursion_seg5 h5 ht.2⟩
  · exact ⟨⟨h4, not_le.mp h5⟩, nonMonotoneExcursion_seg4 h4 (not_le.mp h5).le⟩
  · exact ⟨⟨h3, not_le.mp h4⟩, nonMonotoneExcursion_seg3 h3 (not_le.mp h4).le⟩
  · exact ⟨⟨h2, not_le.mp h3⟩, nonMonotoneExcursion_seg2 h2 (not_le.mp h3).le⟩
  · exact ⟨⟨h1, not_le.mp h2⟩, nonMonotoneExcursion_seg1 h1 (not_le.mp h2).le⟩
  · exact ⟨⟨ht.1, not_le.mp h1⟩, nonMonotoneExcursion_seg0 ht.1 (not_le.mp h1).le⟩

private lemma nonMonotone_u_in_seg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let u := 5 * nonMonotoneExcursion t
    match nonMonotoneSeg t with
    | 0 => 0 ≤ u ∧ u < 5 | 1 => 0 < u ∧ u ≤ 5 | 2 => 0 ≤ u ∧ u < 15
    | 3 => 10 < u ∧ u ≤ 15 | 4 => 10 ≤ u ∧ u < 15 | 5 => 0 ≤ u ∧ u ≤ 15 := by
  have h := nonMonotoneSeg_mem ht
  generalize nonMonotoneSeg t = seg at h ⊢; rcases seg with ⟨s, hs_lt⟩
  interval_cases s <;> dsimp at h ⊢ <;> constructor <;> linarith [h.1.1, h.1.2, h.2]

private lemma nonMonotone_u_dir_same_seg {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (_ : x < y) (hseg : nonMonotoneSeg x = nonMonotoneSeg y) :
    let ux := 5 * nonMonotoneExcursion x; let uy := 5 * nonMonotoneExcursion y
    match nonMonotoneSeg x with | 0 | 2 | 4 => ux < uy | 1 | 3 | 5 => uy < ux := by
  have hx' := nonMonotoneSeg_mem hx; have hy' := nonMonotoneSeg_mem hy
  rw [← hseg] at hy'
  generalize nonMonotoneSeg x = seg at hx' hy' ⊢; rcases seg with ⟨s, hs_lt⟩
  interval_cases s <;> dsimp at hx' hy' ⊢ <;> linarith [hx'.2, hy'.2]

private lemma nonMonotonePhi_step_drop {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hxy : x < y)
    (hstep : |nonMonotoneExcursion y - nonMonotoneExcursion x| = 4 / 5) :
    segPhi (nonMonotoneSeg y) (5 * nonMonotoneExcursion y) + 1 ≤
      segPhi (nonMonotoneSeg x) (5 * nonMonotoneExcursion x) := by
  set ux := 5 * nonMonotoneExcursion x
  set uy := 5 * nonMonotoneExcursion y
  have hstep_u : uy = ux + 4 ∨ uy = ux - 4 := by
    have h4 : |uy - ux| = 4 := by
      rw [show uy - ux = 5 * (nonMonotoneExcursion y - nonMonotoneExcursion x) by
          dsimp [ux, uy]; ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), hstep]; norm_num
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 4) |>.mp h4 with hp | hm <;>
      [exact Or.inl (by linarith); exact Or.inr (by linarith)]
  have hseg_le := nonMonotoneSeg_mono hxy.le
  have hux := nonMonotone_u_in_seg hx; have huy := nonMonotone_u_in_seg hy
  rcases hsx : nonMonotoneSeg x with ⟨sx, hsx_lt⟩
  rcases hsy : nonMonotoneSeg y with ⟨sy, hsy_lt⟩
  rw [hsx, hsy] at hseg_le; have hsxy : sx ≤ sy := hseg_le
  rw [hsx] at hux; rw [hsy] at huy
  have hsame : sx = sy → match (⟨sx, hsx_lt⟩ : Fin 6) with
      | 0 | 2 | 4 => ux < uy | 1 | 3 | 5 => uy < ux := by
    intro heq
    have hdir := nonMonotone_u_dir_same_seg hx hy hxy (by rw [hsx, hsy]; exact Fin.ext heq)
    rwa [hsx] at hdir
  interval_cases sx <;> interval_cases sy <;> dsimp only at hux huy ⊢
  · have hlt := hsame rfl; dsimp at hlt
    have h := hstep_u.resolve_right (by linarith); rw [h]
    dsimp [segPhi]; split_ifs <;> first | omega | linarith [hux.1, hux.2, huy.1, huy.2, h]
  · dsimp [segPhi]
    rcases hstep_u with h | h <;> rw [h] <;> split_ifs <;>
      first | omega | linarith [hux.1, hux.2, huy.1, huy.2, h]
  · exact segPhi_two_drop_of_ge4 (Or.inl rfl) hux.1 huy.1 hstep_u
      (fun _ ↦ hux.2) (fun h ↦ absurd h (by decide))
  · exfalso; rcases hstep_u with h | h <;> linarith [hux.2, huy.1]
  · exfalso; rcases hstep_u with h | h <;> linarith [hux.2, huy.1]
  · exact (Nat.add_le_add_right (segPhi_five_le_three uy) 1).trans
      (by dsimp [segPhi]; split_ifs <;> omega)
  · have hlt := hsame rfl; dsimp at hlt
    have h := hstep_u.resolve_left (by linarith); rw [h]
    dsimp [segPhi]; split_ifs <;> first | omega | linarith [hux.1, hux.2, huy.1, huy.2, h]
  · exact segPhi_two_drop_of_ge4 (Or.inr rfl) hux.1.le huy.1 hstep_u
      (fun h ↦ absurd h (by decide)) (fun _ ↦ hux)
  · exfalso; rcases hstep_u with h | h <;> linarith [hux.2, huy.1]
  · exfalso; rcases hstep_u with h | h <;> linarith [hux.2, huy.1]
  · exact (Nat.add_le_add_right (segPhi_five_le_three uy) 1).trans
      (by dsimp [segPhi]; split_ifs <;> omega)
  · have hlt := hsame rfl; dsimp at hlt
    exact segPhi_two_self_step hux.1 huy.2 (hstep_u.resolve_right (by linarith))
  · exact segPhi_two_to_34 (Or.inl rfl) hux.2 huy.1.le huy.2 (fun _ ↦ huy.1)
      (fun h ↦ absurd h (by decide)) hstep_u
  · exact segPhi_two_to_34 (Or.inr rfl) hux.2 huy.1 huy.2.le (fun h ↦ absurd h (by decide))
      (fun _ ↦ huy.2) hstep_u
  · exact segPhi_two_to_five hux.2 huy.2 hstep_u
  · have hlt := hsame rfl; dsimp at hlt
    have h := hstep_u.resolve_left (by linarith); rw [h]
    dsimp [segPhi]; split_ifs <;> first | omega | linarith [hux.1, hux.2, huy.1, huy.2, h]
  · dsimp [segPhi]
    rcases hstep_u with h | h <;> rw [h] <;> split_ifs <;>
      first | omega | linarith [hux.1, hux.2, huy.1, huy.2, h]
  · by_cases h4 : 4 ≤ segPhi 3 ux
    · exact (Nat.add_le_add_right (segPhi_five_le_three uy) 1).trans h4
    · rcases hstep_u with h | h <;> rw [h]
      · exfalso; dsimp [segPhi] at h4
        split_ifs at h4 <;> first | omega | linarith [hux.1, hux.2, huy.1, huy.2, h]
      · dsimp [segPhi] at h4 ⊢
        split_ifs at h4 ⊢ <;> first | omega | linarith [hux.1, hux.2, huy.1, huy.2, h]
  · have hlt := hsame rfl; dsimp at hlt
    have h := hstep_u.resolve_right (by linarith); rw [h]
    dsimp [segPhi]; split_ifs <;> first | omega | linarith [hux.1, hux.2, huy.1, huy.2, h]
  · by_cases h4 : 4 ≤ segPhi 4 ux
    · exact (Nat.add_le_add_right (segPhi_five_le_three uy) 1).trans h4
    · rcases hstep_u with h | h <;> rw [h]
      · exfalso; dsimp [segPhi] at h4
        split_ifs at h4 <;> first | omega | linarith [hux.1, hux.2, huy.1, huy.2, h]
      · dsimp [segPhi] at h4 ⊢
        split_ifs at h4 ⊢ <;> first | omega | linarith [hux.1, hux.2, huy.1, huy.2, h]
  · have hlt := hsame rfl; dsimp at hlt
    have h := hstep_u.resolve_left (by linarith); rw [h]
    dsimp [segPhi]; split_ifs <;> first | omega | linarith [hux.1, hux.2, huy.1, huy.2, h]

/-- `discretisedStepCount (4 / 5) nonMonotoneExcursion ≤ 8`. -/
theorem discretisedStepCount_four_fifths_nonMonotoneExcursion_le_eight :
    discretisedStepCount (4 / 5) nonMonotoneExcursion ≤ 8 := by
  refine discretisedStepCount_le_of_forall fun n hn ↦ ?_
  rw [hasDiscretisedStepPartition_iff] at hn
  obtain ⟨x, hx_mono, hx_step⟩ := hn
  have hpot : ∀ (k : ℕ) (hk : k ≤ n),
      k + segPhi (nonMonotoneSeg (x ⟨k, Nat.lt_succ_of_le hk⟩).1)
          (5 * nonMonotoneExcursion (x ⟨k, Nat.lt_succ_of_le hk⟩).1) ≤
        segPhi (nonMonotoneSeg (x 0).1) (5 * nonMonotoneExcursion (x 0).1) := by
    intro k; induction k with
    | zero => intro hk; simp only [zero_add]; rfl
    | succ k ih =>
      intro hk; have ihk := ih (Nat.le_of_succ_le hk); let i : Fin n := ⟨k, hk⟩
      have hdrop := nonMonotonePhi_step_drop (x i.castSucc).2 (x i.succ).2
        (Subtype.coe_lt_coe.mpr (hx_mono Fin.castSucc_lt_succ)) (hx_step i)
      have hcs : i.castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := rfl
      have hsu : i.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
      rw [hcs, hsu] at hdrop; omega
  have hfinal := hpot n le_rfl
  have h8 := segPhi_le_eight (nonMonotoneSeg (x 0).1) (5 * nonMonotoneExcursion (x 0).1)
  omega

private lemma cyclicShift_nonMonotoneExcursion_one_third {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    shiftUnit nonMonotoneExcursion (1 / 3) t = nonMonotoneExcursion (1 - t) := by
  dsimp [shiftUnit]; split_ifs with hle
  · rcases le_or_gt t (1 / 6) with h16 | h16
    · rw [nonMonotoneExcursion_seg2 (by linarith [ht.1]) (by linarith),
        nonMonotoneExcursion_seg5 (by linarith) (by linarith [ht.1])]; ring
    · rcases le_or_gt t (1 / 3) with h13 | h13
      · rw [nonMonotoneExcursion_seg3 (by linarith) (by linarith),
          nonMonotoneExcursion_seg4 (by linarith) (by linarith)]; ring
      · rcases le_or_gt t (1 / 2) with h12 | h12
        · rw [nonMonotoneExcursion_seg4 (by linarith) (by linarith),
            nonMonotoneExcursion_seg3 (by linarith) (by linarith)]; ring
        · rw [nonMonotoneExcursion_seg5 (by linarith) (by linarith),
            nonMonotoneExcursion_seg2 (by linarith) (by linarith)]; ring
  · push Not at hle
    rcases le_or_gt t (5 / 6) with h56 | h56
    · rw [nonMonotoneExcursion_seg0 (by linarith) (by linarith),
        nonMonotoneExcursion_seg1 (by linarith) (by linarith)]; ring
    · rw [nonMonotoneExcursion_seg1 (by linarith) (by linarith [ht.2]),
        nonMonotoneExcursion_seg0 (by linarith [ht.2]) (by linarith)]; ring

private lemma nonMonotoneCircle_stepCount_eq (r : ℝ) :
    discretisedStepCount r (circleExcursion nonMonotoneCircle) =
      discretisedStepCount r nonMonotoneExcursion := by
  obtain ⟨s₀, hs₀, hs₀_eq, hgs₀⟩ := circleMinPoint_liftIco_zero
    (fun t ht ↦ nonMonotoneCircle_coe_apply ht) isExcursion_nonMonotoneExcursion.zero_eq
    (fun t ht ↦ isExcursion_nonMonotoneExcursion.nonneg (Ico_subset_Icc_self ht))
  have hs₀_cases : s₀ = 0 ∨ s₀ = 1 / 3 := by
    rcases lt_or_ge s₀ (1 / 6) with h16 | h16
    · rw [nonMonotoneExcursion_seg0 hs₀.1 h16.le] at hgs₀; exact Or.inl (by linarith)
    · rcases lt_or_ge s₀ (1 / 3) with h13 | h13
      · rw [nonMonotoneExcursion_seg1 h16 h13.le] at hgs₀; exfalso; linarith
      · rcases lt_or_ge s₀ (1 / 2) with h12 | h12
        · rw [nonMonotoneExcursion_seg2 h13 h12.le] at hgs₀; exact Or.inr (by linarith)
        · rcases lt_or_ge s₀ (2 / 3) with h23 | h23
          · rw [nonMonotoneExcursion_seg3 h12 h23.le] at hgs₀; exfalso; linarith
          · rcases lt_or_ge s₀ (5 / 6) with h56 | h56
            · rw [nonMonotoneExcursion_seg4 h23 h56.le] at hgs₀; exfalso; linarith
            · rw [nonMonotoneExcursion_seg5 h56 hs₀.2.le] at hgs₀; exfalso; linarith [hs₀.2]
  have hshift := circleExcursion_eq_shiftUnit_of_eq_Ico
    (fun t ht ↦ nonMonotoneCircle_coe_apply ht) isExcursion_nonMonotoneExcursion.zero_eq
    isExcursion_nonMonotoneExcursion.one_eq hs₀ hgs₀ hs₀_eq
  rcases hs₀_cases with rfl | rfl
  · refine discretisedStepCount_congr (hshift.trans fun t ht ↦ ?_); simp [shiftUnit, ht.2]
  · refine (discretisedStepCount_congr
      (hshift.trans fun t ht ↦ cyclicShift_nonMonotoneExcursion_one_third ht)).trans ?_
    exact discretisedStepCount_rev r nonMonotoneExcursion

/-- Erratum witness (`ContinuumTreeDuals.tex`, l. 996): `discretisedStepCount` is not monotone
in the scale `r` (even for excursions and `discretisedPVariation 1` on circle maps), since
`M_{4/5} ≤ 8 < 10 ≤ M_1` and `V_{4/5}^1 < V_1^1`. -/
theorem erratum_stepCount_not_monotone :
    discretisedStepCount (4 / 5) nonMonotoneExcursion <
      discretisedStepCount 1 nonMonotoneExcursion ∧
    discretisedPVariation 1 (4 / 5) nonMonotoneCircle <
      discretisedPVariation 1 1 nonMonotoneCircle := by
  have h8 := discretisedStepCount_four_fifths_nonMonotoneExcursion_le_eight
  have h10 := ten_le_discretisedStepCount_one_nonMonotoneExcursion
  refine ⟨by omega, ?_⟩
  rw [discretisedPVariation_def, discretisedPVariationOn_def,
    discretisedPVariation_def, discretisedPVariationOn_def,
    nonMonotoneCircle_stepCount_eq (4 / 5), nonMonotoneCircle_stepCount_eq 1,
    Real.rpow_one, Real.rpow_one]
  have h8r : (discretisedStepCount (4 / 5) nonMonotoneExcursion : ℝ) ≤ 8 := by exact_mod_cast h8
  have h10r : (10 : ℝ) ≤ (discretisedStepCount 1 nonMonotoneExcursion : ℝ) := by exact_mod_cast h10
  nlinarith

/-! ### 3. Quasi-Subadditivity Scale `r / 2` Counterexample (`ContinuumTreeDuals.tex`) -/

private noncomputable def driftEps (N : ℕ) : ℝ :=
  1 / (10 * (N : ℝ))

private noncomputable def driftNodesF (N k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = 2 * N + 2 then 0
  else if k % 2 = 1 then 2 * ((k / 2 : ℕ) : ℝ) * driftEps N
  else 1 / 2 + ((k - 1 : ℕ) : ℝ) * driftEps N

private noncomputable def driftNodesG (N k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = 2 * N + 2 then 0
  else if k % 2 = 1 then 3 / 10 - 2 * ((k / 2 : ℕ) : ℝ) * driftEps N
  else 4 / 5 - ((k - 1 : ℕ) : ℝ) * driftEps N

/-- First drifting excursion `f_N` for the scale-`r/2` quasi-subadditivity counterexample. -/
noncomputable def driftExcursionF (N : ℕ) (t : ℝ) : ℝ :=
  pwLinearUniform (2 * N + 2) (driftNodesF N) t

/-- Second drifting excursion `g_N` for the scale-`r/2` quasi-subadditivity counterexample. -/
noncomputable def driftExcursionG (N : ℕ) (t : ℝ) : ℝ :=
  pwLinearUniform (2 * N + 2) (driftNodesG N) t

/-- Circle lift of `driftExcursionF N`. -/
noncomputable def driftCircleF (N : ℕ) : C(UnitAddCircle, ℝ) where
  toFun := AddCircle.liftIco (1 : ℝ) 0 (driftExcursionF N)
  continuous_toFun := AddCircle.liftIco_zero_continuous
    (by dsimp only [driftExcursionF]
        rw [pwLinearUniform_zero_eq (by omega), pwLinearUniform_one_eq (by omega)]
        simp [driftNodesF])
    (continuous_pwLinearUniform (2 * N + 2) (driftNodesF N)).continuousOn

/-- Circle lift of `driftExcursionG N`. -/
noncomputable def driftCircleG (N : ℕ) : C(UnitAddCircle, ℝ) where
  toFun := AddCircle.liftIco (1 : ℝ) 0 (driftExcursionG N)
  continuous_toFun := AddCircle.liftIco_zero_continuous
    (by dsimp only [driftExcursionG]
        rw [pwLinearUniform_zero_eq (by omega), pwLinearUniform_one_eq (by omega)]
        simp [driftNodesG])
    (continuous_pwLinearUniform (2 * N + 2) (driftNodesG N)).continuousOn

/-- Pointwise evaluation of `driftCircleF N` on representatives `t ∈ [0, 1)`. -/
@[simp]
theorem driftCircleF_coe_apply (N : ℕ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    driftCircleF N (t : UnitAddCircle) = driftExcursionF N t := by
  change AddCircle.liftIco (1 : ℝ) 0 (driftExcursionF N) (t : UnitAddCircle) = _
  rw [AddCircle.liftIco_zero_coe_apply (by simpa using ht)]

/-- Pointwise evaluation of `driftCircleG N` on representatives `t ∈ [0, 1)`. -/
@[simp]
theorem driftCircleG_coe_apply (N : ℕ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    driftCircleG N (t : UnitAddCircle) = driftExcursionG N t := by
  change AddCircle.liftIco (1 : ℝ) 0 (driftExcursionG N) (t : UnitAddCircle) = _
  rw [AddCircle.liftIco_zero_coe_apply (by simpa using ht)]

private lemma driftEps_pos {N : ℕ} (hN : 1 ≤ N) : 0 < driftEps N := by
  unfold driftEps; positivity

private lemma driftEps_le_one_tenth {N : ℕ} (hN : 1 ≤ N) : driftEps N ≤ 1 / 10 := by
  unfold driftEps
  exact one_div_le_one_div_of_le (by norm_num) (by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith)

private lemma two_mul_N_mul_driftEps {N : ℕ} (hN : 1 ≤ N) :
    2 * (N : ℝ) * driftEps N = 1 / 5 := by
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  unfold driftEps; field_simp [hN_ne]; norm_num

private lemma driftNodesF_bounds {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ 2 * N + 2) :
    driftNodesF N k ∈ Icc 0 (7 / 10 - driftEps N) := by
  have hε_pos := driftEps_pos hN; have hε_le := driftEps_le_one_tenth hN
  have h2N := two_mul_N_mul_driftEps hN
  dsimp [driftNodesF]; split_ifs with h0 htop hmod
  · exact ⟨le_rfl, by linarith⟩
  · exact ⟨le_rfl, by linarith⟩
  · have hmul : 2 * ((k / 2 : ℕ) : ℝ) * driftEps N ≤ 2 * (N : ℝ) * driftEps N := by
      gcongr; exact_mod_cast (by omega : k / 2 ≤ N)
    exact ⟨by positivity, by linarith⟩
  · have hk1_r : ((k - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) - 1 := by
      have : ((k - 1 : ℕ) : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 ≤ 2 * N)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hk1_r hε_pos.le
    exact ⟨by positivity, by linarith⟩

private lemma driftNodesF_sub_lin {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ 2 * N + 1) :
    driftNodesF N k + (-driftEps N) * (k : ℝ) ∈ Icc (-driftEps N) (1 / 2 - driftEps N) := by
  have hε_pos := driftEps_pos hN; have hε_le := driftEps_le_one_tenth hN
  dsimp [driftNodesF]; split_ifs with h0 htop hmod
  · subst h0; norm_num; constructor <;> linarith
  · omega
  · have hkeq_r : 2 * ((k / 2 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      exact_mod_cast (by omega : 2 * (k / 2) + 1 = k)
    rw [show 2 * ((k / 2 : ℕ) : ℝ) * driftEps N + (-driftEps N) * (k : ℝ) = -driftEps N by
      rw [← hkeq_r]; ring]
    exact ⟨le_rfl, by linarith⟩
  · have hkeq_r : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      exact_mod_cast (by omega : (k - 1) + 1 = k)
    rw [show 1 / 2 + ((k - 1 : ℕ) : ℝ) * driftEps N + (-driftEps N) * (k : ℝ) =
        1 / 2 - driftEps N by rw [← hkeq_r]; ring]
    exact ⟨by linarith, le_rfl⟩

private lemma driftNodesF_pos {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ 2 * N + 1) :
    0 < driftNodesF N k := by
  have hε_pos := driftEps_pos hN
  dsimp [driftNodesF]; split_ifs with h0 htop hmod
  · omega
  · omega
  · have hk_div_r : (1 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k / 2)
    nlinarith
  · positivity

private lemma driftNodesG_bounds {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ 2 * N + 1) :
    driftNodesG N k ∈ Icc (1 / 10) (4 / 5 - driftEps N) := by
  have hε_pos := driftEps_pos hN; have hε_le := driftEps_le_one_tenth hN
  have h2N := two_mul_N_mul_driftEps hN
  dsimp [driftNodesG]; split_ifs with h0 htop hmod
  · omega
  · omega
  · have hmul : 2 * ((k / 2 : ℕ) : ℝ) * driftEps N ≤ 2 * (N : ℝ) * driftEps N := by
      gcongr; exact_mod_cast (by omega : k / 2 ≤ N)
    have hnn : (0 : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) * driftEps N := by positivity
    exact ⟨by linarith, by linarith⟩
  · have h1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
    have h2 : ((k - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ 2 * N)
    have hm1 : driftEps N ≤ ((k - 1 : ℕ) : ℝ) * driftEps N := by nlinarith
    have hm2 := mul_le_mul_of_nonneg_right h2 hε_pos.le
    exact ⟨by linarith, by linarith⟩

private lemma driftNodesG_add_lin {N : ℕ} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N + 1) :
    driftNodesG N k + driftEps N * (k : ℝ) ∈ Icc (3 / 10 + driftEps N) (4 / 5 + driftEps N) := by
  dsimp [driftNodesG]; split_ifs with h0 htop hmod
  · omega
  · omega
  · have hkeq_r : 2 * ((k / 2 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      exact_mod_cast (by omega : 2 * (k / 2) + 1 = k)
    rw [show 3 / 10 - 2 * ((k / 2 : ℕ) : ℝ) * driftEps N + driftEps N * (k : ℝ) =
        3 / 10 + driftEps N by rw [← hkeq_r]; ring]
    exact ⟨le_rfl, by norm_num⟩
  · have hkeq_r : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      exact_mod_cast (by omega : (k - 1) + 1 = k)
    rw [show 4 / 5 - ((k - 1 : ℕ) : ℝ) * driftEps N + driftEps N * (k : ℝ) =
        4 / 5 + driftEps N by rw [← hkeq_r]; ring]
    exact ⟨by norm_num, le_rfl⟩

/-- `driftExcursionF N` is an excursion function on `[0, 1]` for `1 ≤ N`. -/
theorem isExcursion_driftExcursionF {N : ℕ} (hN : 1 ≤ N) : IsExcursion (driftExcursionF N) := by
  rw [isExcursion_iff]
  refine ⟨(continuous_pwLinearUniform (2 * N + 2) (driftNodesF N)).continuousOn, ?_, ?_, ?_⟩
  · dsimp only [driftExcursionF]; rw [pwLinearUniform_zero_eq (by omega)]; simp [driftNodesF]
  · dsimp only [driftExcursionF]; rw [pwLinearUniform_one_eq (by omega)]; simp [driftNodesF]
  · intro t ht
    exact (pwLinearUniform_mem_Icc (M := 2 * N + 2) (by omega) (driftNodesF N) 0
      (7 / 10 - driftEps N) (fun k hk ↦ driftNodesF_bounds hN hk) ht).1

/-- `driftExcursionG N` is an excursion function on `[0, 1]` for `1 ≤ N`. -/
theorem isExcursion_driftExcursionG {N : ℕ} (hN : 1 ≤ N) : IsExcursion (driftExcursionG N) := by
  rw [isExcursion_iff]
  refine ⟨(continuous_pwLinearUniform (2 * N + 2) (driftNodesG N)).continuousOn, ?_, ?_, ?_⟩
  · dsimp only [driftExcursionG]; rw [pwLinearUniform_zero_eq (by omega)]; simp [driftNodesG]
  · dsimp only [driftExcursionG]; rw [pwLinearUniform_one_eq (by omega)]; simp [driftNodesG]
  · intro t ht
    refine (pwLinearUniform_mem_Icc (M := 2 * N + 2) (by omega) (driftNodesG N) 0
      (4 / 5 - driftEps N) (fun k hk ↦ ?_) ht).1
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk1
    · simp only [driftNodesG, ↓reduceIte]; exact ⟨le_rfl, by linarith [driftEps_le_one_tenth hN]⟩
    · rcases eq_or_lt_of_le hk with rfl | hk_lt
      · dsimp [driftNodesG]
        split_ifs <;> first | omega | exact ⟨le_rfl, by linarith [driftEps_le_one_tenth hN]⟩
      · have hb := driftNodesG_bounds hN hk1 (by omega)
        exact ⟨by linarith [hb.1], hb.2⟩

private lemma driftExcursionF_lt_one {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ driftExcursionF N t ∧ driftExcursionF N t < 1 := by
  have hb := pwLinearUniform_mem_Icc (M := 2 * N + 2) (by omega) (driftNodesF N) 0
    (7 / 10 - driftEps N) (fun k hk ↦ driftNodesF_bounds hN hk) ht
  change driftExcursionF N t ∈ Icc 0 (7 / 10 - driftEps N) at hb
  exact ⟨hb.1, by linarith [hb.2, driftEps_pos hN]⟩

private lemma driftExcursionF_no_down_step {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ ((2 * N + 1 : ℕ) : ℝ) / ((2 * N + 2 : ℕ) : ℝ)) :
    driftExcursionF N a - driftExcursionF N b < 1 / 2 := by
  have hM_pos : (0 : ℝ) < ((2 * N + 2 : ℕ) : ℝ) := by positivity
  have hbound : ∀ z ∈ Icc (0 : ℝ) (((2 * N + 1 : ℕ) : ℝ) / ((2 * N + 2 : ℕ) : ℝ)),
      driftExcursionF N z + (-driftEps N) * ((2 * N + 2 : ℕ) : ℝ) * z ∈
        Icc (-driftEps N) (1 / 2 - driftEps N) := fun z hz ↦
    pwLinearUniform_affine_mem (M := 2 * N + 2) (by omega) (driftNodesF N) (-driftEps N)
      (-driftEps N) (1 / 2 - driftEps N) (j₀ := 0) (j₁ := 2 * N + 1) (by omega) (by omega)
      (fun k _ hk ↦ driftNodesF_sub_lin hN hk) (by simpa using hz.1) hz.2
  have haa := hbound a ⟨ha, hab.le.trans hb⟩
  have hba := hbound b ⟨ha.trans hab.le, hb⟩
  have hslope : 0 < driftEps N * ((2 * N + 2 : ℕ) : ℝ) * (b - a) :=
    mul_pos (mul_pos (driftEps_pos hN) hM_pos) (sub_pos.mpr hab)
  linarith [haa.2, hba.1]

private lemma driftExcursionF_tail_le {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht1 : ((2 * N + 1 : ℕ) : ℝ) / ((2 * N + 2 : ℕ) : ℝ) ≤ t) (ht2 : t ≤ 1) :
    driftExcursionF N t ≤ 1 / 5 := by
  have htop : t ≤ (((2 * N + 1 + 1 : ℕ) : ℝ) / ((2 * N + 2 : ℕ) : ℝ)) := by
    rwa [show 2 * N + 1 + 1 = 2 * N + 2 by omega, div_self (by positivity)]
  have hIcc := pwLinearUniform_eq_on_Icc (M := 2 * N + 2) (driftNodesF N) (j := 2 * N + 1)
    (by omega) ht1 htop
  have hF_end : driftNodesF N (2 * N + 1) = 1 / 5 := by
    simp only [driftNodesF, show 2 * N + 1 ≠ 0 by omega, show 2 * N + 1 ≠ 2 * N + 2 by omega,
      show (2 * N + 1) % 2 = 1 by omega, ↓reduceIte]
    rw [show (2 * N + 1) / 2 = N by omega, two_mul_N_mul_driftEps hN]
  have hF_top : driftNodesF N (2 * N + 1 + 1) = 0 := by
    rw [show 2 * N + 1 + 1 = 2 * N + 2 by omega]
    dsimp [driftNodesF]; split_ifs <;> first | omega | rfl
  have hM_pos : (0 : ℝ) < ((2 * N + 2 : ℕ) : ℝ) := by positivity
  have hs0 : 0 ≤ t * ((2 * N + 2 : ℕ) : ℝ) - ((2 * N + 1 : ℕ) : ℝ) := by
    linarith [(div_le_iff₀ hM_pos).mp ht1]
  have hs1 : t * ((2 * N + 2 : ℕ) : ℝ) - ((2 * N + 1 : ℕ) : ℝ) ≤ 1 := by
    have hle := mul_le_mul_of_nonneg_right ht2 hM_pos.le; push_cast at hle ⊢; linarith
  dsimp only [driftExcursionF]; rw [hIcc, hF_end, hF_top]; nlinarith

private lemma driftExcursionF_head_zero {N : ℕ} {t : ℝ} (ht1 : 0 ≤ t)
    (ht2 : t ≤ 1 / ((2 * N + 2 : ℕ) : ℝ)) : driftExcursionF N t = 0 := by
  have hIcc := pwLinearUniform_eq_on_Icc (M := 2 * N + 2) (driftNodesF N) (j := 0) (by omega)
    (by simpa using ht1) (by simpa using ht2)
  have h0 : driftNodesF N 0 = 0 := by simp [driftNodesF]
  have h1 : driftNodesF N 1 = 0 := by simp [driftNodesF]
  dsimp only [driftExcursionF]; rw [hIcc, h0, h1]; ring

private lemma discretisedStepCount_shiftUnit_driftExcursionF_le {N : ℕ} (hN : 1 ≤ N) {s₀ : ℝ}
    (hs₀1 : 0 ≤ s₀) (hs₀2 : s₀ ≤ 1 / ((2 * N + 2 : ℕ) : ℝ)) :
    discretisedStepCount (1 / 2) (shiftUnit (driftExcursionF N) s₀) ≤ 2 := by
  let M : ℕ := 2 * N + 2
  let t_end : ℝ := ((2 * N + 1 : ℕ) : ℝ) / (M : ℝ)
  have ht_end_nn : 0 ≤ t_end := by positivity
  have ht_end_le : t_end ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (by omega : 2 * N + 1 ≤ M)) (by positivity)
  have hs₀_le_one : s₀ ≤ 1 :=
    hs₀2.trans (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ 2 * N + 2)) (by positivity))
  have hglob : ∀ t ∈ Icc (0 : ℝ) 1,
      0 ≤ shiftUnit (driftExcursionF N) s₀ t ∧ shiftUnit (driftExcursionF N) s₀ t < 1 := by
    intro t ht; dsimp [shiftUnit]; split_ifs with hle
    · exact driftExcursionF_lt_one hN ⟨by linarith [ht.1], by linarith⟩
    · push Not at hle; exact driftExcursionF_lt_one hN ⟨by linarith, by linarith [ht.2, hs₀_le_one]⟩
  have htail : ∀ t ∈ Icc (t_end - s₀) 1,
      0 ≤ shiftUnit (driftExcursionF N) s₀ t ∧ shiftUnit (driftExcursionF N) s₀ t ≤ 1 / 5 := by
    intro t ht; dsimp [shiftUnit]; split_ifs with hle
    · have ht_mem : s₀ + t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1, ht_end_nn], by linarith⟩
      exact ⟨(driftExcursionF_lt_one hN ht_mem).1,
        driftExcursionF_tail_le hN (by linarith [ht.1]) (by linarith)⟩
    · push Not at hle
      rw [driftExcursionF_head_zero (by linarith) (by linarith [ht.2, hs₀2])]; norm_num
  refine discretisedStepCount_le_of_forall fun n hn ↦ ?_
  rw [hasDiscretisedStepPartition_iff] at hn; obtain ⟨x, hx_mono, hx_step⟩ := hn
  by_contra! hn3
  let x₀ := (x ⟨0, by omega⟩).1; let x₁ := (x ⟨1, by omega⟩).1
  let x₂ := (x ⟨2, by omega⟩).1; let x₃ := (x ⟨3, by omega⟩).1
  have h01 : x₀ < x₁ := Subtype.coe_lt_coe.mpr (hx_mono (Fin.mk_lt_mk.mpr (by omega)))
  have h12 : x₁ < x₂ := Subtype.coe_lt_coe.mpr (hx_mono (Fin.mk_lt_mk.mpr (by omega)))
  have h23 : x₂ < x₃ := Subtype.coe_lt_coe.mpr (hx_mono (Fin.mk_lt_mk.mpr (by omega)))
  rcases le_or_gt x₂ (t_end - s₀) with hx2_le | hx2_gt
  · have halt := alternating_half_steps_of_lt_one hglob (x ⟨0, by omega⟩).2 (x ⟨1, by omega⟩).2
      (x ⟨2, by omega⟩).2 (hx_step ⟨0, by omega⟩) (hx_step ⟨1, by omega⟩)
    rcases halt with ⟨_, hd⟩ | ⟨hd, _⟩
    · have hlt := driftExcursionF_no_down_step hN (a := s₀ + x₁) (b := s₀ + x₂)
        (by linarith [(x ⟨1, by omega⟩).2.1]) (by linarith) (by linarith)
      have hx1_le : x₁ ≤ 1 - s₀ := by linarith [ht_end_le]
      have hx2_le' : x₂ ≤ 1 - s₀ := by linarith [ht_end_le]
      change shiftUnit (driftExcursionF N) s₀ x₂ =
        shiftUnit (driftExcursionF N) s₀ x₁ - 1 / 2 at hd
      simp only [shiftUnit, hx1_le, hx2_le', ↓reduceIte] at hd; linarith
    · have hlt := driftExcursionF_no_down_step hN (a := s₀ + x₀) (b := s₀ + x₁)
        (by linarith [(x ⟨0, by omega⟩).2.1]) (by linarith) (by linarith)
      have hx0_le : x₀ ≤ 1 - s₀ := by linarith [ht_end_le]
      have hx1_le : x₁ ≤ 1 - s₀ := by linarith [ht_end_le]
      change shiftUnit (driftExcursionF N) s₀ x₁ =
        shiftUnit (driftExcursionF N) s₀ x₀ - 1 / 2 at hd
      simp only [shiftUnit, hx0_le, hx1_le, ↓reduceIte] at hd; linarith
  · have hb2 := htail x₂ ⟨hx2_gt.le, (x ⟨2, by omega⟩).2.2⟩
    have hb3 := htail x₃ ⟨(hx2_gt.trans h23).le, (x ⟨3, by omega⟩).2.2⟩
    have hstep2 := hx_step ⟨2, by omega⟩
    change |shiftUnit (driftExcursionF N) s₀ x₃ -
      shiftUnit (driftExcursionF N) s₀ x₂| = 1 / 2 at hstep2
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp hstep2 with hp | hm <;> linarith

/-- `discretisedStepCount (1 / 2) (driftExcursionF N) ≤ 2` for `1 ≤ N`. -/
theorem discretisedStepCount_driftExcursionF_le {N : ℕ} (hN : 1 ≤ N) :
    discretisedStepCount (1 / 2) (driftExcursionF N) ≤ 2 := by
  have heq : EqOn (driftExcursionF N) (shiftUnit (driftExcursionF N) 0) (Icc 0 1) := fun t ht ↦ by
    simp [shiftUnit, ht.2]
  rw [discretisedStepCount_congr heq]
  exact discretisedStepCount_shiftUnit_driftExcursionF_le hN le_rfl (by positivity)

private lemma driftExcursionG_lt_one {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ driftExcursionG N t ∧ driftExcursionG N t < 1 := by
  have hb := pwLinearUniform_mem_Icc (M := 2 * N + 2) (by omega) (driftNodesG N) 0
    (4 / 5 - driftEps N) (fun k hk ↦ by
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk1
      · simp only [driftNodesG, ↓reduceIte]; exact ⟨le_rfl, by linarith [driftEps_le_one_tenth hN]⟩
      · rcases eq_or_lt_of_le hk with rfl | hk_lt
        · dsimp [driftNodesG]
          split_ifs <;> first | omega | exact ⟨le_rfl, by linarith [driftEps_le_one_tenth hN]⟩
        · have hb' := driftNodesG_bounds hN hk1 (by omega); exact ⟨by linarith [hb'.1], hb'.2⟩) ht
  change driftExcursionG N t ∈ Icc 0 (4 / 5 - driftEps N) at hb
  exact ⟨hb.1, by linarith [hb.2, driftEps_pos hN]⟩

private lemma driftExcursionG_tail {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht1 : ((2 * N + 1 : ℕ) : ℝ) / ((2 * N + 2 : ℕ) : ℝ) ≤ t) (ht2 : t ≤ 1) :
    driftExcursionG N t =
      (1 - (t * ((2 * N + 2 : ℕ) : ℝ) - ((2 * N + 1 : ℕ) : ℝ))) * (1 / 10) := by
  have htop : t ≤ (((2 * N + 1 + 1 : ℕ) : ℝ) / ((2 * N + 2 : ℕ) : ℝ)) := by
    rwa [show 2 * N + 1 + 1 = 2 * N + 2 by omega, div_self (by positivity)]
  have hIcc := pwLinearUniform_eq_on_Icc (M := 2 * N + 2) (driftNodesG N) (j := 2 * N + 1)
    (by omega) ht1 htop
  have hG_end : driftNodesG N (2 * N + 1) = 1 / 10 := by
    simp only [driftNodesG, show 2 * N + 1 ≠ 0 by omega, show 2 * N + 1 ≠ 2 * N + 2 by omega,
      show (2 * N + 1) % 2 = 1 by omega, ↓reduceIte]
    rw [show (2 * N + 1) / 2 = N by omega, two_mul_N_mul_driftEps hN]; norm_num
  have hG_top : driftNodesG N (2 * N + 1 + 1) = 0 := by
    rw [show 2 * N + 1 + 1 = 2 * N + 2 by omega]
    dsimp [driftNodesG]; split_ifs <;> first | omega | rfl
  dsimp only [driftExcursionG]; rw [hIcc, hG_end, hG_top]; ring

private lemma driftExcursionG_mid_ge {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht1 : 1 / ((2 * N + 2 : ℕ) : ℝ) ≤ t)
    (ht2 : t ≤ ((2 * N + 1 : ℕ) : ℝ) / ((2 * N + 2 : ℕ) : ℝ)) :
    1 / 10 ≤ driftExcursionG N t :=
  (pwLinearUniform_mem_of_range (M := 2 * N + 2) (by omega) (driftNodesG N) (1 / 10)
    (4 / 5 - driftEps N) (j₀ := 1) (j₁ := 2 * N + 1) (by omega) (by omega)
    (fun _ hk1 hk2 ↦ driftNodesG_bounds hN hk1 hk2) (by simpa using ht1) ht2).1

private lemma driftExcursionG_head {N : ℕ} {t : ℝ} (ht1 : 0 ≤ t)
    (ht2 : t ≤ 1 / ((2 * N + 2 : ℕ) : ℝ)) :
    driftExcursionG N t = t * ((2 * N + 2 : ℕ) : ℝ) * (3 / 10) := by
  have hIcc := pwLinearUniform_eq_on_Icc (M := 2 * N + 2) (driftNodesG N) (j := 0) (by omega)
    (by simpa using ht1) (by simpa using ht2)
  have h0 : driftNodesG N 0 = 0 := by simp [driftNodesG]
  have h1 : driftNodesG N 1 = 3 / 10 := by dsimp [driftNodesG]; norm_num
  dsimp only [driftExcursionG]; rw [hIcc, h0, h1]; ring

private lemma driftExcursionG_pos_Ioo {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (ht0 : t ≠ 0) : 0 < driftExcursionG N t := by
  have hM_pos : (0 : ℝ) < ((2 * N + 2 : ℕ) : ℝ) := by positivity
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 ht0.symm
  rcases le_or_gt t (1 / ((2 * N + 2 : ℕ) : ℝ)) with ht1 | ht1
  · rw [driftExcursionG_head ht.1 ht1]; positivity
  · rcases le_or_gt t (((2 * N + 1 : ℕ) : ℝ) / ((2 * N + 2 : ℕ) : ℝ)) with ht2 | ht2
    · linarith [driftExcursionG_mid_ge hN ht1.le ht2]
    · rw [driftExcursionG_tail hN ht2.le ht.2.le]
      have hlt : t * ((2 * N + 2 : ℕ) : ℝ) < ((2 * N + 2 : ℕ) : ℝ) := by
        simpa using (mul_lt_mul_of_pos_right ht.2 hM_pos)
      have hM1 : ((2 * N + 1 : ℕ) : ℝ) + 1 = ((2 * N + 2 : ℕ) : ℝ) := by push_cast; ring
      nlinarith

private lemma driftExcursionG_no_up_step {N : ℕ} (hN : 1 ≤ N) {a b : ℝ}
    (ha : 1 / ((2 * N + 2 : ℕ) : ℝ) ≤ a) (hab : a < b) (hb : b ≤ 1) :
    driftExcursionG N b - driftExcursionG N a < 1 / 2 := by
  let M : ℕ := 2 * N + 2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let t_end : ℝ := ((2 * N + 1 : ℕ) : ℝ) / (M : ℝ)
  rcases le_or_gt t_end b with htb | hbt
  · have hGb : driftExcursionG N b ≤ 1 / 10 := by
      rw [driftExcursionG_tail hN htb hb]
      have hs0 : 0 ≤ b * (M : ℝ) - ((2 * N + 1 : ℕ) : ℝ) := by
        linarith [(div_le_iff₀ hM_pos).mp htb]
      linarith
    rcases le_or_gt a t_end with hat | hta
    · linarith [driftExcursionG_mid_ge hN ha hat]
    · rw [driftExcursionG_tail hN hta.le (hab.le.trans hb), driftExcursionG_tail hN htb hb]
      nlinarith
  · have hbound : ∀ z ∈ Icc (1 / (M : ℝ)) t_end,
        driftExcursionG N z + driftEps N * (M : ℝ) * z ∈
          Icc (3 / 10 + driftEps N) (4 / 5 + driftEps N) := fun z hz ↦
      pwLinearUniform_affine_mem (M := M) (by omega) (driftNodesG N) (driftEps N)
        (3 / 10 + driftEps N) (4 / 5 + driftEps N) (j₀ := 1) (j₁ := 2 * N + 1) (by omega)
        (by omega) (fun k hk1 hk2 ↦ driftNodesG_add_lin hk1 hk2) (by simpa using hz.1) hz.2
    have hba := hbound b ⟨ha.trans hab.le, hbt.le⟩
    have haa := hbound a ⟨ha, hab.le.trans hbt.le⟩
    have hslope : 0 < driftEps N * (M : ℝ) * (b - a) :=
      mul_pos (mul_pos (driftEps_pos hN) hM_pos) (sub_pos.mpr hab)
    linarith [hba.2, haa.1]

/-- `discretisedStepCount (1 / 2) (driftExcursionG N) ≤ 2` for `1 ≤ N`. -/
theorem discretisedStepCount_driftExcursionG_le {N : ℕ} (hN : 1 ≤ N) :
    discretisedStepCount (1 / 2) (driftExcursionG N) ≤ 2 := by
  let t₁ : ℝ := 1 / ((2 * N + 2 : ℕ) : ℝ)
  have hM_pos : (0 : ℝ) < ((2 * N + 2 : ℕ) : ℝ) := by positivity
  refine discretisedStepCount_le_of_forall fun n hn ↦ ?_
  rw [hasDiscretisedStepPartition_iff] at hn; obtain ⟨x, hx_mono, hx_step⟩ := hn
  by_contra! hn3
  let x₀ := (x ⟨0, by omega⟩).1; let x₁ := (x ⟨1, by omega⟩).1
  let x₂ := (x ⟨2, by omega⟩).1; let x₃ := (x ⟨3, by omega⟩).1
  have h12 : x₁ < x₂ := Subtype.coe_lt_coe.mpr (hx_mono (Fin.mk_lt_mk.mpr (by omega)))
  have h23 : x₂ < x₃ := Subtype.coe_lt_coe.mpr (hx_mono (Fin.mk_lt_mk.mpr (by omega)))
  rcases le_or_gt x₁ t₁ with hx1_le | hx1_gt
  · have hx0_le : x₀ ≤ t₁ :=
      (Subtype.coe_lt_coe.mpr (hx_mono (Fin.mk_lt_mk.mpr (by omega)))).le.trans hx1_le
    have hnn0 : 0 ≤ driftExcursionG N x₀ := (driftExcursionG_lt_one hN (x ⟨0, by omega⟩).2).1
    have hnn1 : 0 ≤ driftExcursionG N x₁ := (driftExcursionG_lt_one hN (x ⟨1, by omega⟩).2).1
    have hub0 : driftExcursionG N x₀ ≤ 3 / 10 := by
      rw [driftExcursionG_head (x ⟨0, by omega⟩).2.1 hx0_le]
      have hmul : x₀ * ((2 * N + 2 : ℕ) : ℝ) ≤ 1 := by
        simpa [t₁] using (le_div_iff₀ hM_pos).mp hx0_le
      linarith
    have hub1 : driftExcursionG N x₁ ≤ 3 / 10 := by
      rw [driftExcursionG_head (x ⟨1, by omega⟩).2.1 hx1_le]
      have hmul : x₁ * ((2 * N + 2 : ℕ) : ℝ) ≤ 1 := by
        simpa [t₁] using (le_div_iff₀ hM_pos).mp hx1_le
      linarith
    have hstep0 : |driftExcursionG N x₁ - driftExcursionG N x₀| = 1 / 2 := hx_step ⟨0, by omega⟩
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp hstep0 with hp | hm <;> linarith
  · have halt := alternating_half_steps_of_lt_one (fun t ht ↦ driftExcursionG_lt_one hN ht)
      (x ⟨1, by omega⟩).2 (x ⟨2, by omega⟩).2 (x ⟨3, by omega⟩).2
      (hx_step ⟨1, by omega⟩) (hx_step ⟨2, by omega⟩)
    rcases halt with ⟨_, _⟩ | ⟨_, _⟩
    · linarith [driftExcursionG_no_up_step hN hx1_gt.le h12 (x ⟨2, by omega⟩).2.2]
    · linarith [driftExcursionG_no_up_step hN (hx1_gt.le.trans h12.le) h23 (x ⟨3, by omega⟩).2.2]

/-- `2 * N ≤ discretisedStepCount 1 (driftExcursionF N + driftExcursionG N)` for `1 ≤ N`. -/
theorem two_mul_le_discretisedStepCount_drift_add {N : ℕ} (hN : 1 ≤ N) :
    2 * N ≤ discretisedStepCount 1 (driftExcursionF N + driftExcursionG N) := by
  let M : ℕ := 2 * N + 2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let x : Fin (2 * N + 1) → Icc (0 : ℝ) 1 := fun j ↦
    ⟨((j.1 + 1 : ℕ) : ℝ) / (M : ℝ), by positivity,
      div_le_one_of_le₀ (by exact_mod_cast (by omega : j.1 + 1 ≤ M)) hM_pos.le⟩
  have hx_mono : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun i ↦
    Subtype.coe_lt_coe.mp (by dsimp only [x]; gcongr; simp)
  have hx_val : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * N + 1 →
      (driftExcursionF N + driftExcursionG N) ((k : ℝ) / (M : ℝ)) =
        if k % 2 = 1 then 3 / 10 else 13 / 10 := fun k hk1 hk2 ↦ by
    rw [Pi.add_apply]; dsimp [driftExcursionF, driftExcursionG]
    rw [pwLinearUniform_node (M := M) (by omega) _ (by omega),
      pwLinearUniform_node (M := M) (by omega) _ (by omega)]
    dsimp [driftNodesF, driftNodesG]; split_ifs <;> first | omega | norm_num
  have hx_step : ∀ i : Fin (2 * N),
      |(driftExcursionF N + driftExcursionG N) (x i.succ).1 -
        (driftExcursionF N + driftExcursionG N) (x i.castSucc).1| = 1 := fun i ↦ by
    dsimp only [x]
    rw [hx_val (i.succ.1 + 1) (by omega) (by omega),
      hx_val (i.castSucc.1 + 1) (by omega) (by omega)]
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> first | omega | norm_num
  exact HasDiscretisedStepPartition.le_discretisedStepCount zero_lt_one
    ((isExcursion_driftExcursionF hN).continuousOn.add
      (isExcursion_driftExcursionG hN).continuousOn)
    (hasDiscretisedStepPartition_iff.mpr ⟨x, hx_mono, hx_step⟩)

private lemma driftCircleG_stepCount_eq {N : ℕ} (hN : 1 ≤ N) (r : ℝ) :
    discretisedStepCount r (circleExcursion (driftCircleG N)) =
      discretisedStepCount r (driftExcursionG N) := by
  obtain ⟨s₀, hs₀, hs₀_eq, hgs₀⟩ := circleMinPoint_liftIco_zero
    (fun t ht ↦ driftCircleG_coe_apply N ht) (isExcursion_driftExcursionG hN).zero_eq
    (fun t ht ↦ (isExcursion_driftExcursionG hN).nonneg (Ico_subset_Icc_self ht))
  have hs₀_zero : s₀ = 0 := by by_contra hne; linarith [driftExcursionG_pos_Ioo hN hs₀ hne]
  have hshift := circleExcursion_eq_shiftUnit_of_eq_Ico
    (fun t ht ↦ driftCircleG_coe_apply N ht) (isExcursion_driftExcursionG hN).zero_eq
    (isExcursion_driftExcursionG hN).one_eq (left_mem_Ico.mpr zero_lt_one)
    (isExcursion_driftExcursionG hN).zero_eq (by rw [hs₀_eq, hs₀_zero])
  exact discretisedStepCount_congr (hshift.trans fun t ht ↦ by simp [shiftUnit, ht.2])

private lemma driftCircleF_stepCount_le {N : ℕ} (hN : 1 ≤ N) :
    discretisedStepCount (1 / 2) (circleExcursion (driftCircleF N)) ≤ 2 := by
  let M : ℕ := 2 * N + 2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  obtain ⟨s₀, hs₀, hs₀_eq, hgs₀⟩ := circleMinPoint_liftIco_zero
    (fun t ht ↦ driftCircleF_coe_apply N ht) (isExcursion_driftExcursionF hN).zero_eq
    (fun t ht ↦ (isExcursion_driftExcursionF hN).nonneg (Ico_subset_Icc_self ht))
  have hs₀_le : s₀ ≤ 1 / (M : ℝ) := by
    by_contra! hgt
    rcases le_or_gt s₀ (2 / (M : ℝ)) with ht2 | ht2
    · have hIcc := pwLinearUniform_eq_on_Icc (M := M) (driftNodesF N) (j := 1) (by omega)
        (by simpa using hgt.le) (by simpa using ht2)
      have h1 : driftNodesF N 1 = 0 := by simp [driftNodesF]
      have h2 := driftNodesF_pos hN le_rfl (by omega : 2 ≤ 2 * N + 1)
      have hs : 0 < s₀ * (M : ℝ) - 1 := by linarith [(div_lt_iff₀ hM_pos).mp hgt]
      dsimp only [driftExcursionF] at hgs₀
      rw [hIcc, h1, show (1 : ℕ) + 1 = 2 by rfl] at hgs₀
      simp only [mul_zero, zero_add, Nat.cast_one] at hgs₀
      exact (mul_pos hs h2).ne' hgs₀
    · rcases lt_or_ge s₀ (((2 * N + 1 : ℕ) : ℝ) / (M : ℝ)) with ht_lt | ht_ge
      · have hmid : ∀ k, 2 ≤ k → k ≤ 2 * N + 1 →
            driftNodesF N k ∈ Icc (2 * driftEps N) (7 / 10 - driftEps N) := fun k hk2 hk ↦ by
          refine ⟨?_, (driftNodesF_bounds hN (hk.trans (by omega))).2⟩
          dsimp [driftNodesF]; split_ifs with h0 htop hmod
          · omega
          · omega
          · have hk_div_r : (1 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 1 ≤ k / 2)
            nlinarith [driftEps_pos hN]
          · have hnn : 0 ≤ ((k - 1 : ℕ) : ℝ) * driftEps N :=
              mul_nonneg (Nat.cast_nonneg _) (driftEps_pos hN).le
            linarith [driftEps_le_one_tenth hN]
        have hmem := pwLinearUniform_mem_of_range (M := M) (by omega) (driftNodesF N)
          (2 * driftEps N) (7 / 10 - driftEps N) (j₀ := 2) (j₁ := 2 * N + 1)
          (by omega) (by omega) hmid (by simpa using ht2.le) ht_lt.le
        change driftExcursionF N s₀ ∈ _ at hmem
        linarith [hmem.1, driftEps_pos hN]
      · have htop : s₀ ≤ (((2 * N + 1 + 1 : ℕ) : ℝ) / (M : ℝ)) := by
          have hMeq : 2 * N + 1 + 1 = M := rfl
          rw [hMeq, div_self hM_pos.ne']
          exact hs₀.2.le
        have hIcc := pwLinearUniform_eq_on_Icc (M := M) (driftNodesF N) (j := 2 * N + 1)
          (by omega) ht_ge htop
        have h1 := driftNodesF_pos hN (by omega) (le_rfl : 2 * N + 1 ≤ 2 * N + 1)
        have h2 : driftNodesF N (2 * N + 1 + 1) = 0 := by
          rw [show 2 * N + 1 + 1 = 2 * N + 2 by omega]
          dsimp [driftNodesF]; split_ifs <;> first | omega | rfl
        have hlt : s₀ * (M : ℝ) < (M : ℝ) := by simpa using (mul_lt_mul_of_pos_right hs₀.2 hM_pos)
        have hM1 : ((2 * N + 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by dsimp [M]; push_cast; ring
        have hs : s₀ * (M : ℝ) - ((2 * N + 1 : ℕ) : ℝ) < 1 := by linarith
        dsimp only [driftExcursionF] at hgs₀; rw [hIcc, h2] at hgs₀; nlinarith
  have hshift := circleExcursion_eq_shiftUnit_of_eq_Ico
    (fun t ht ↦ driftCircleF_coe_apply N ht) (isExcursion_driftExcursionF hN).zero_eq
    (isExcursion_driftExcursionF hN).one_eq hs₀ hgs₀ hs₀_eq
  rw [discretisedStepCount_congr hshift]
  exact discretisedStepCount_shiftUnit_driftExcursionF_le hN hs₀.1 hs₀_le

private lemma driftCircleAdd_stepCount_ge {N : ℕ} (hN : 1 ≤ N) :
    2 * N ≤ discretisedStepCount 1 (circleExcursion (driftCircleF N + driftCircleG N)) := by
  have hcoe_add : ∀ t ∈ Ico (0 : ℝ) 1,
      (driftCircleF N + driftCircleG N) (t : UnitAddCircle) =
        (driftExcursionF N + driftExcursionG N) t := fun t ht ↦ by
    simp only [ContinuousMap.add_apply, driftCircleF_coe_apply N ht, driftCircleG_coe_apply N ht,
      Pi.add_apply]
  have hsum0 : (driftExcursionF N + driftExcursionG N) 0 = 0 := by
    simp [(isExcursion_driftExcursionF hN).zero_eq, (isExcursion_driftExcursionG hN).zero_eq]
  have hsum1 : (driftExcursionF N + driftExcursionG N) 1 = 0 := by
    simp [(isExcursion_driftExcursionF hN).one_eq, (isExcursion_driftExcursionG hN).one_eq]
  obtain ⟨s₀, hs₀, hs₀_eq, hgs₀⟩ := circleMinPoint_liftIco_zero hcoe_add hsum0 (fun t ht ↦
    add_nonneg ((isExcursion_driftExcursionF hN).nonneg (Ico_subset_Icc_self ht))
      ((isExcursion_driftExcursionG hN).nonneg (Ico_subset_Icc_self ht)))
  have hs₀_zero : s₀ = 0 := by
    by_contra hne
    have hGt := driftExcursionG_pos_Ioo hN hs₀ hne
    have hFt := (isExcursion_driftExcursionF hN).nonneg (Ico_subset_Icc_self hs₀)
    change driftExcursionF N s₀ + driftExcursionG N s₀ = 0 at hgs₀; linarith
  have hshift := circleExcursion_eq_shiftUnit_of_eq_Ico hcoe_add hsum0 hsum1
    (left_mem_Ico.mpr zero_lt_one) hsum0 (by rw [hs₀_eq, hs₀_zero])
  have hEq : EqOn (circleExcursion (driftCircleF N + driftCircleG N))
      (driftExcursionF N + driftExcursionG N) (Icc 0 1) :=
    hshift.trans fun t ht ↦ by simp [shiftUnit, ht.2]
  rw [discretisedStepCount_congr hEq]
  exact two_mul_le_discretisedStepCount_drift_add hN

private lemma quasiSubadditivity_arith {C p : ℝ} (hp : 1 ≤ p) {N : ℕ}
    (hN_gt : max 0 C < (N : ℝ)) {vf vg vfg : ℝ} (hvf_nn : 0 ≤ vf) (hvg_nn : 0 ≤ vg)
    (hvf : vf ≤ 2 * (1 / 2 : ℝ) ^ p) (hvg : vg ≤ 2 * (1 / 2 : ℝ) ^ p)
    (hvfg : 2 * (N : ℝ) ≤ vfg) : C * (vf + vg) < vfg := by
  have hpow : (1 / 2 : ℝ) ^ p ≤ 1 / 2 := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hp
  have hsum_le : vf + vg ≤ 2 := by linarith
  have hC_le : C * (vf + vg) ≤ 2 * max 0 C := calc
    C * (vf + vg) ≤ max 0 C * (vf + vg) :=
      mul_le_mul_of_nonneg_right (le_max_right 0 C) (add_nonneg hvf_nn hvg_nn)
    _ ≤ max 0 C * 2 := mul_le_mul_of_nonneg_left hsum_le (le_max_left 0 C)
    _ = 2 * max 0 C := by ring
  linarith

/-- Erratum witness (excursion form, `ContinuumTreeDuals.tex`, ll. 1159–1166): for every
constant `C : ℝ` and every `p ≥ 1`, there exist excursion functions `f, g` violating
$V_1^p(f + g) \le C (V_{1/2}^p(f) + V_{1/2}^p(g))$. -/
theorem erratum_quasiSubadditivity_scale_half_excursion_false (C p : ℝ) (hp : 1 ≤ p) :
    ∃ f g : ℝ → ℝ, IsExcursion f ∧ IsExcursion g ∧
      C * (discretisedPVariationOn p (1 / 2) f + discretisedPVariationOn p (1 / 2) g) <
        discretisedPVariationOn p 1 (f + g) := by
  let N : ℕ := Nat.floor (max 0 C) + 1
  have hN : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hN_gt : max 0 C < (N : ℝ) := by push_cast [N]; exact Nat.lt_floor_add_one (max 0 C)
  refine ⟨driftExcursionF N, driftExcursionG N,
    isExcursion_driftExcursionF hN, isExcursion_driftExcursionG hN, ?_⟩
  have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
  refine quasiSubadditivity_arith hp hN_gt
    (discretisedPVariationOn_nonneg (by norm_num) _)
    (discretisedPVariationOn_nonneg (by norm_num) _) ?_ ?_ ?_
  · rw [discretisedPVariationOn_def]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast discretisedStepCount_driftExcursionF_le hN) hpow_nn
  · rw [discretisedPVariationOn_def]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast discretisedStepCount_driftExcursionG_le hN) hpow_nn
  · rw [discretisedPVariationOn_def, Real.one_rpow, mul_one]
    exact_mod_cast two_mul_le_discretisedStepCount_drift_add hN

/-- Erratum witness (circle-map form, `ContinuumTreeDuals.tex`, ll. 1159–1166): for every
constant `C : ℝ` and every `p ≥ 1`, there exist `f, g : C(UnitAddCircle, ℝ)` violating
$V_1^p(f + g) \le C (V_{1/2}^p(f) + V_{1/2}^p(g))$. -/
theorem erratum_quasiSubadditivity_scale_half_false (C p : ℝ) (hp : 1 ≤ p) :
    ∃ f g : C(UnitAddCircle, ℝ),
      C * (discretisedPVariation p (1 / 2) f + discretisedPVariation p (1 / 2) g) <
        discretisedPVariation p 1 (f + g) := by
  let N : ℕ := Nat.floor (max 0 C) + 1
  have hN : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hN_gt : max 0 C < (N : ℝ) := by push_cast [N]; exact Nat.lt_floor_add_one (max 0 C)
  refine ⟨driftCircleF N, driftCircleG N, ?_⟩
  have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
  refine quasiSubadditivity_arith hp hN_gt
    (discretisedPVariation_nonneg (by norm_num) _)
    (discretisedPVariation_nonneg (by norm_num) _) ?_ ?_ ?_
  · rw [discretisedPVariation_def, discretisedPVariationOn_def]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast driftCircleF_stepCount_le hN) hpow_nn
  · rw [discretisedPVariation_def, discretisedPVariationOn_def, driftCircleG_stepCount_eq hN]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast discretisedStepCount_driftExcursionG_le hN) hpow_nn
  · rw [discretisedPVariation_def, discretisedPVariationOn_def, Real.one_rpow, mul_one]
    exact_mod_cast driftCircleAdd_stepCount_ge hN

/-- Specialization of `erratum_quasiSubadditivity_scale_half_false` to `C = 2 ^ p`. -/
theorem erratum_quasiSubadditivity_two_rpow_false {p : ℝ} (hp : 1 ≤ p) :
    ∃ f g : C(UnitAddCircle, ℝ),
      2 ^ p * (discretisedPVariation p (1 / 2) f + discretisedPVariation p (1 / 2) g) <
        discretisedPVariation p 1 (f + g) :=
  erratum_quasiSubadditivity_scale_half_false (2 ^ p) p hp

end Papers.arxiv_2401_08479
