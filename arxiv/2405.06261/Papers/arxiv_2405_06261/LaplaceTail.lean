module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon, "On
   Improving the Composition Privacy Loss in Differential Privacy for Fixed Estimation Error",
   arXiv:2405.06261 (v1), https://arxiv.org/abs/2405.06261. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06261.Defs

import Mathlib.Tactic

/-!
# Tail Bounds and Repairs for Proposition `prop:esterror` (`prelim.tex`)

This module formalizes Proposition `prop:esterror` (`prelim.tex:96-103`) and its Case-1
discrepancy in higher dimensions:

1. For `d = 1` (and for `laplaceScalarMechanism`), the exact tail probability is
   `Pr[‖M^Lap(D) - θ(D)‖₁ ≥ Δ * log(1 / δ) / ε] ≤ δ` for all `Δ > 0, ε > 0, δ ∈ (0, 1]`.
2. For `d = 2` (and hence `d ≥ 2`), the literal `d`-dimensional `ℓ₁` claim with unscaled threshold
   `Δ * log(1 / δ) / ε` is false for every `Δ > 0, ε > 0, δ ∈ (0, 1)`: we prove an explicit lower
   bound `δ + ((1 - δ) / 2) * (δ / 2) > δ` via a disjoint product-box witness.
3. Two sharp general-`d` (`d ≥ 1`) repairs:
   - `ℓ_∞` union bound (`prop:esterror`, `prelim.tex:96-103`): threshold `Δ * log(d / δ) / ε`;
   - `d`-scaled `ℓ₁` bound: threshold `d * Δ * log(d / δ) / ε`.
-/

namespace Papers.arxiv_2405_06261

open MeasureTheory InformationTheory

public section

private lemma measure_singleton_laplaceMeasure (μ b x : ℝ) :
    TauCeti.Probability.laplaceMeasure μ b {x} = 0 := by
  rw [TauCeti.Probability.laplaceMeasure_eq_withDensity,
    withDensity_apply _ (MeasurableSet.singleton x),
    Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]

private lemma measurableSet_abs_sub_ge (μ t : ℝ) :
    MeasurableSet { z : ℝ | t ≤ |z - μ| } :=
  ((continuous_id.sub continuous_const).abs).measurable measurableSet_Ici

private lemma measureReal_Ici_laplaceMeasure {μ b x : ℝ} (hb : 0 < b) (hx : μ ≤ x) :
    (TauCeti.Probability.laplaceMeasure μ b).real (Set.Ici x) =
      Real.exp (-(x - μ) / b) / 2 := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure μ b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μ
  have hunion : Set.Ici x = Set.Ioi x ∪ {x} := by
    ext y; simp [Set.mem_Ici, le_iff_lt_or_eq, or_comm]
  have hdisj : Disjoint (Set.Ioi x) {x} := Set.disjoint_singleton_right.mpr (by simp)
  rw [hunion, measureReal_union hdisj (MeasurableSet.singleton x),
    measureReal_def (s := {x}), measure_singleton_laplaceMeasure, ENNReal.toReal_zero, add_zero,
    TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb hx]

lemma measureReal_abs_sub_ge_laplaceMeasure {μ b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    (TauCeti.Probability.laplaceMeasure μ b).real { y : ℝ | t ≤ |y - μ| } =
      Real.exp (-t / b) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure μ b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μ
  have hset : { y : ℝ | t ≤ |y - μ| } = Set.Iic (μ - t) ∪ Set.Ici (μ + t) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs']
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  have hdisj : Disjoint (Set.Iic (μ - t)) (Set.Ici (μ + t)) :=
    Set.Iic_disjoint_Ici.mpr (by linarith)
  rw [hset, measureReal_union hdisj measurableSet_Ici,
    TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hb (by linarith),
    measureReal_Ici_laplaceMeasure hb (by linarith)]
  have h1 : (μ - t - μ) / b = -t / b := by ring
  have h2 : -(μ + t - μ) / b = -t / b := by ring
  rw [h1, h2]
  ring

lemma measureReal_abs_sub_ge_laplaceMeasure_log {μ b δ : ℝ} (hb : 0 < b)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (TauCeti.Probability.laplaceMeasure μ b).real
        { y : ℝ | b * Real.log (1 / δ) ≤ |y - μ| } ≤ δ := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure μ b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μ
  rcases eq_or_lt_of_le hδ1 with rfl | hδlt
  · exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
  · have ht : 0 < b * Real.log (1 / δ) :=
      mul_pos hb (Real.log_pos (one_lt_one_div hδ0 hδlt))
    rw [measureReal_abs_sub_ge_laplaceMeasure hb ht]
    have hdiv : -(b * Real.log (1 / δ)) / b = Real.log δ := by
      rw [neg_div, mul_div_cancel_left₀ _ hb.ne', one_div, Real.log_inv, neg_neg]
    rw [hdiv, Real.exp_log hδ0]

/-- **Scalar tail bound (`prop:esterror`, `prelim.tex:96-103`)**: For `Δ > 0`, `ε > 0`, and
`δ ∈ (0, 1]`, the scalar Laplace mechanism satisfies
`Pr[|M_Lap(D) - θ(D)| ≥ Δ * log(1 / δ) / ε] ≤ δ`. -/
theorem prop_esterror_scalar {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (θ : Dataset m U → ℝ) {Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (D : Dataset m U) :
    (laplaceScalarMechanism θ Δ ε D).real
      { y : ℝ | Δ * Real.log (1 / δ) / ε ≤ |y - θ D| } ≤ δ := by
  have hb : 0 < Δ / ε := div_pos hΔ hε
  rw [laplaceScalarMechanism_of_pos θ hΔ]
  have hmul : Δ * Real.log (1 / δ) / ε = (Δ / ε) * Real.log (1 / δ) := by ring
  rw [hmul]
  exact measureReal_abs_sub_ge_laplaceMeasure_log hb hδ0 hδ1

/-- **1D vector tail bound (`prop:esterror`, `prelim.tex:96-103`, `d = 1`)**: When `d = 1`, the
literal `ℓ₁` tail bound in `prop:esterror` holds for all `Δ > 0`, `ε > 0`, and `δ ∈ (0, 1]`. -/
theorem prop_esterror_dim_one {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (θ : Dataset m U → (Fin 1 → ℝ)) {Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (D : Dataset m U) :
    (laplaceMechanism θ Δ ε D).real
      { y : Fin 1 → ℝ | Δ * Real.log (1 / δ) / ε ≤ l1Norm (y - θ D) } ≤ δ := by
  have hb : 0 < Δ / ε := div_pos hΔ hε
  have _ : IsProbabilityMeasure (laplacePiMeasure (θ D) (Δ / ε)) :=
    isProbabilityMeasure_laplacePiMeasure hb (θ D)
  rw [laplaceMechanism_of_pos θ hΔ]
  let S : Set ℝ := { z : ℝ | (Δ / ε) * Real.log (1 / δ) ≤ |z - θ D 0| }
  have hPre : { y : Fin 1 → ℝ | Δ * Real.log (1 / δ) / ε ≤ l1Norm (y - θ D) } =
      (Function.eval 0) ⁻¹' S := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.eval, l1Norm_def, Fin.sum_univ_one,
      Pi.sub_apply, S]
    have hmul : Δ * Real.log (1 / δ) / ε = (Δ / ε) * Real.log (1 / δ) := by ring
    rw [hmul]
  have hS : MeasurableSet S := measurableSet_abs_sub_ge (θ D 0) _
  rw [hPre, measureReal_def, ← Measure.map_apply (measurable_pi_apply 0) hS,
    laplacePiMeasure_map_eval hb (θ D) 0, ← measureReal_def]
  exact measureReal_abs_sub_ge_laplaceMeasure_log hb hδ0 hδ1

/-- **Case-1 Disproof of `prop:esterror` for `d = 2` (`prelim.tex:96-103`)**: On
`m := ![ ![1] ]` and `U := 1`, for every `Δ > 0`, `ε > 0`, and `δ ∈ (0, 1)`, the continuous
non-constant 2D query `θ D' := ![Δ * D'.samples 0 0 ⟨0, by decide⟩, 0]` satisfies
`userSensitivity θ = Δ`, `laplaceMechanism θ (userSensitivity θ) ε` is `ε`-DP, and at
`D ≡ 0` the literal `d = 2` `ℓ₁` tail probability strictly exceeds `δ`. -/
theorem disproof_prop_esterror_dim_two :
    let m : Fin 1 → Fin 1 → ℕ := ![ ![1] ]
    let D : Dataset m 1 :=
      { samples := fun _ _ _ ↦ 0
        mem_Icc := fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩ }
    ∀ {Δ ε δ : ℝ}, 0 < Δ → 0 < ε → 0 < δ → δ < 1 →
      let θ : Dataset m 1 → (Fin 2 → ℝ) :=
        fun D' ↦ ![Δ * D'.samples 0 0 ⟨0, by decide⟩, 0]
      Continuous θ ∧
      userSensitivity θ = Δ ∧
      IsUserDP (laplaceMechanism θ (userSensitivity θ) ε) ε ∧
      δ < (laplaceMechanism θ (userSensitivity θ) ε D).real
        { y : Fin 2 → ℝ |
          userSensitivity θ * Real.log (1 / δ) / ε ≤ l1Norm (y - θ D) } := by
  intro m D Δ ε δ hΔ hε hδ0 hδ1 θ
  have hCont : Continuous θ := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · change Continuous fun D' : Dataset m 1 ↦ Δ * D'.samples 0 0 ⟨0, by decide⟩
      exact continuous_const.mul (continuous_datasetSample 0 0 ⟨0, by decide⟩)
    · change Continuous fun _ : Dataset m 1 ↦ (0 : ℝ)
      exact continuous_const
  let D₁ : Dataset m 1 :=
    { samples := fun _ _ _ ↦ 1
      mem_Icc := fun _ _ _ ↦ ⟨zero_le_one, le_rfl⟩ }
  have hN01 : UserNeighbors D D₁ := (userNeighbors_iff D D₁).mpr
    ⟨0, (userDiffersAt_iff D D₁ 0).mpr fun _ ℓ hℓ ↦ False.elim (hℓ (Subsingleton.elim ℓ 0))⟩
  have hl1_01 : l1Norm (θ D - θ D₁) = Δ := by
    simp only [θ, D, D₁, l1Norm_def, Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, mul_one, zero_sub, sub_zero, abs_neg, abs_zero, add_zero]
    exact abs_of_pos hΔ
  have hBdd : ∀ r ∈ { r : ℝ | ∃ A B : Dataset m 1, UserNeighbors A B ∧ r = l1Norm (θ A - θ B) },
      r ≤ Δ := by
    rintro r ⟨A, B, _, rfl⟩
    have hA := A.mem_Icc 0 0 ⟨0, by decide⟩
    have hB := B.mem_Icc 0 0 ⟨0, by decide⟩
    simp only [θ, l1Norm_def, Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero, abs_zero, add_zero, ← mul_sub, abs_mul, abs_of_pos hΔ]
    have hab : |A.samples 0 0 ⟨0, by decide⟩ - B.samples 0 0 ⟨0, by decide⟩| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]
    nlinarith
  have hSens : userSensitivity θ = Δ := by
    rw [userSensitivity_def]
    exact le_antisymm (csSup_le ⟨Δ, D, D₁, hN01, hl1_01.symm⟩ hBdd)
      (le_csSup ⟨Δ, hBdd⟩ ⟨D, D₁, hN01, hl1_01.symm⟩)
  have hDP : IsUserDP (laplaceMechanism θ (userSensitivity θ) ε) ε :=
    thm_dp_userSensitivity hCont hε
  refine ⟨hCont, hSens, hDP, ?_⟩
  rw [hSens]
  have hθ0 : θ D = 0 := by
    ext i
    fin_cases i <;> simp [θ, D]
  have hb : 0 < Δ / ε := div_pos hΔ hε
  set b := Δ / ε
  set t := b * Real.log (1 / δ)
  have ht : 0 < t := mul_pos hb (Real.log_pos (one_lt_one_div hδ0 hδ1))
  have _ : IsProbabilityMeasure (laplacePiMeasure (θ D) b) :=
    isProbabilityMeasure_laplacePiMeasure hb (θ D)
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  rw [laplaceMechanism_of_pos θ hΔ]
  let E : Set (Fin 2 → ℝ) :=
    { y : Fin 2 → ℝ | Δ * Real.log (1 / δ) / ε ≤ l1Norm (y - θ D) }
  let s₁ : Fin 2 → Set ℝ := ![ { z : ℝ | t ≤ |z| }, Set.univ ]
  let s₂ : Fin 2 → Set ℝ := ![ Set.Ioo 0 t, Set.Ioi t ]
  let R₁ : Set (Fin 2 → ℝ) := Set.univ.pi s₁
  let R₂ : Set (Fin 2 → ℝ) := Set.univ.pi s₂
  have hE_eq : E = { y : Fin 2 → ℝ | t ≤ |y 0| + |y 1| } := by
    ext y
    simp only [E, hθ0, l1Norm_def, Fin.sum_univ_two, sub_zero, Set.mem_ofPred_eq]
    have hmul : Δ * Real.log (1 / δ) / ε = t := by simp only [t, b]; ring
    rw [hmul]
  have hR₁_sub : R₁ ⊆ E := by
    rw [hE_eq]
    intro y hy
    have hy0 : t ≤ |y 0| := hy 0 (Set.mem_univ _)
    exact hy0.trans (le_add_of_nonneg_right (abs_nonneg (y 1)))
  have hR₂_sub : R₂ ⊆ E := by
    rw [hE_eq]
    intro y hy
    have hy1 : t < y 1 := hy 1 (Set.mem_univ _)
    exact hy1.le.trans ((le_abs_self (y 1)).trans (le_add_of_nonneg_left (abs_nonneg (y 0))))
  have hDisj : Disjoint R₁ R₂ := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    have hge : t ≤ |y 0| := hy1 0 (Set.mem_univ _)
    have hoo : y 0 ∈ Set.Ioo 0 t := hy2 0 (Set.mem_univ _)
    have hlt : |y 0| < t := by rw [abs_of_pos hoo.1]; exact hoo.2
    linarith
  have hmR₁ : MeasurableSet R₁ := by
    refine MeasurableSet.univ_pi fun i ↦ ?_
    fin_cases i
    · simpa [s₁] using measurableSet_abs_sub_ge 0 t
    · simp [s₁]
  have hmR₂ : MeasurableSet R₂ := by
    refine MeasurableSet.univ_pi fun i ↦ ?_
    fin_cases i <;> simp [s₂, measurableSet_Ioo, measurableSet_Ioi]
  have hmUnion : R₁ ∪ R₂ ⊆ E := Set.union_subset hR₁_sub hR₂_sub
  have hμ1 : (laplacePiMeasure (θ D) b).real R₁ = δ := by
    rw [hθ0, measureReal_def, laplacePiMeasure_pi, Fin.prod_univ_two]
    simp only [s₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply, measure_univ, mul_one, ← measureReal_def]
    have hge : (TauCeti.Probability.laplaceMeasure 0 b).real { z : ℝ | t ≤ |z| } = δ := by
      have h0 := measureReal_abs_sub_ge_laplaceMeasure (μ := 0) hb ht
      simp only [sub_zero] at h0
      rw [h0]
      have hdiv : -t / b = Real.log δ := by
        simp only [t]; rw [neg_div, mul_div_cancel_left₀ _ hb.ne', one_div, Real.log_inv, neg_neg]
      rw [hdiv, Real.exp_log hδ0]
    exact hge
  have hIoo : (TauCeti.Probability.laplaceMeasure 0 b).real (Set.Ioo 0 t) = (1 - δ) / 2 := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioo 0 t ∪ Set.Ici t := by
      ext x
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      constructor
      · intro hx
        rcases lt_or_ge x t with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr h
      · rintro (h | h)
        · exact h.1
        · exact lt_of_lt_of_le ht h
    have hdisj' : Disjoint (Set.Ioo 0 t) (Set.Ici t) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; exact not_le_of_gt hx1.2 hx2
    have hIoi0 : (TauCeti.Probability.laplaceMeasure 0 b).real (Set.Ioi 0) = 1 / 2 := by
      rw [TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb le_rfl]
      simp
    have hIcit : (TauCeti.Probability.laplaceMeasure 0 b).real (Set.Ici t) = δ / 2 := by
      rw [measureReal_Ici_laplaceMeasure hb ht.le]
      have hdiv : -(t - 0) / b = Real.log δ := by
        simp only [sub_zero, t]
        rw [neg_div, mul_div_cancel_left₀ _ hb.ne', one_div, Real.log_inv, neg_neg]
      rw [hdiv, Real.exp_log hδ0]
    have hadd := measureReal_union hdisj' measurableSet_Ici
      (μ := TauCeti.Probability.laplaceMeasure 0 b)
    rw [← hunion, hIoi0, hIcit] at hadd
    linarith
  have hIoi : (TauCeti.Probability.laplaceMeasure 0 b).real (Set.Ioi t) = δ / 2 := by
    rw [TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb ht.le]
    have hdiv : -(t - 0) / b = Real.log δ := by
      simp only [sub_zero, t]
      rw [neg_div, mul_div_cancel_left₀ _ hb.ne', one_div, Real.log_inv, neg_neg]
    rw [hdiv, Real.exp_log hδ0]
  have hμ2 : (laplacePiMeasure (θ D) b).real R₂ = ((1 - δ) / 2) * (δ / 2) := by
    rw [hθ0, measureReal_def, laplacePiMeasure_pi, Fin.prod_univ_two,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    simp only [s₂, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    rw [hIoo, hIoi]
  have hpos : 0 < ((1 - δ) / 2) * (δ / 2) := by nlinarith
  have hunion_eq : (laplacePiMeasure (θ D) b).real (R₁ ∪ R₂) =
      δ + ((1 - δ) / 2) * (δ / 2) := by
    rw [measureReal_union hDisj hmR₂, hμ1, hμ2]
  have hle := measureReal_mono (μ := laplacePiMeasure (θ D) b) hmUnion
  linarith

/-- **General-`d` `ℓ_∞` repair (`prop:esterror`, `prelim.tex:96-103`)**: For any dimension
`d ≥ 1`, `Δ > 0`, `ε > 0`, and `δ ∈ (0, 1]`,
`Pr[∃ i, |M^Lap(D)_i - θ(D)_i| ≥ Δ * log(d / δ) / ε] ≤ δ`. -/
theorem prop_esterror_linf_repair {G L d : ℕ} (hd : 0 < d) {m : Fin G → Fin L → ℕ} {U : ℝ}
    (θ : Dataset m U → (Fin d → ℝ)) {Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (D : Dataset m U) :
    (laplaceMechanism θ Δ ε D).real
      { y : Fin d → ℝ | ∃ i : Fin d, Δ * Real.log ((d : ℝ) / δ) / ε ≤ |y i - θ D i| } ≤ δ := by
  have hb : 0 < Δ / ε := div_pos hΔ hε
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1d : 1 ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hδd0 : 0 < δ / (d : ℝ) := div_pos hδ0 hd_pos
  have hδd1 : δ / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (hδ1.trans h1d)
  have _ : IsProbabilityMeasure (laplacePiMeasure (θ D) (Δ / ε)) :=
    isProbabilityMeasure_laplacePiMeasure hb (θ D)
  rw [laplaceMechanism_of_pos θ hΔ]
  let A : Fin d → Set (Fin d → ℝ) := fun i ↦
    (Function.eval i) ⁻¹' { z : ℝ | (Δ / ε) * Real.log (1 / (δ / (d : ℝ))) ≤ |z - θ D i| }
  have hEq : { y : Fin d → ℝ | ∃ i : Fin d,
      Δ * Real.log ((d : ℝ) / δ) / ε ≤ |y i - θ D i| } = ⋃ i : Fin d, A i := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Function.eval, A]
    have hlog : Δ * Real.log ((d : ℝ) / δ) / ε =
        (Δ / ε) * Real.log (1 / (δ / (d : ℝ))) := by
      rw [one_div_div]
      ring
    rw [hlog]
  have hmeas : ∀ i : Fin d,
      (laplacePiMeasure (θ D) (Δ / ε)).real (A i) ≤ δ / (d : ℝ) := by
    intro i
    let S : Set ℝ := { z : ℝ | (Δ / ε) * Real.log (1 / (δ / (d : ℝ))) ≤ |z - θ D i| }
    have hS : MeasurableSet S := measurableSet_abs_sub_ge (θ D i) _
    change (laplacePiMeasure (θ D) (Δ / ε)).real ((Function.eval i) ⁻¹' S) ≤ δ / (d : ℝ)
    rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply i) hS,
      laplacePiMeasure_map_eval hb (θ D) i, ← measureReal_def]
    exact measureReal_abs_sub_ge_laplaceMeasure_log hb hδd0 hδd1
  rw [hEq]
  have hUnion : (laplacePiMeasure (θ D) (Δ / ε)) (⋃ i : Fin d, A i) ≤
      ∑ i : Fin d, (laplacePiMeasure (θ D) (Δ / ε)) (A i) :=
    measure_iUnion_fintype_le _ _
  have hReal : (laplacePiMeasure (θ D) (Δ / ε)).real (⋃ i : Fin d, A i) ≤
      ∑ i : Fin d, (laplacePiMeasure (θ D) (Δ / ε)).real (A i) := by
    have hfin : ∑ i : Fin d, (laplacePiMeasure (θ D) (Δ / ε)) (A i) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top _ _
    have hto := ENNReal.toReal_mono hfin hUnion
    simpa [measureReal_def, ENNReal.toReal_sum fun i _ ↦ measure_ne_top _ (A i)] using hto
  calc
    (laplacePiMeasure (θ D) (Δ / ε)).real (⋃ i : Fin d, A i)
        ≤ ∑ i : Fin d, (laplacePiMeasure (θ D) (Δ / ε)).real (A i) := hReal
    _ ≤ ∑ _i : Fin d, (δ / (d : ℝ)) := Finset.sum_le_sum fun i _ ↦ hmeas i
    _ = (d : ℝ) * (δ / (d : ℝ)) := by simp
    _ = δ := mul_div_cancel₀ δ hd_pos.ne'

/-- **General-`d` `ℓ₁`-scaled repair (`prop:esterror`)**: For any dimension `d ≥ 1`, `Δ > 0`,
`ε > 0`, and `δ ∈ (0, 1]`,
`Pr[‖M^Lap(D) - θ(D)‖₁ ≥ d * Δ * log(d / δ) / ε] ≤ δ`. -/
theorem prop_esterror_l1_repair {G L d : ℕ} (hd : 0 < d) {m : Fin G → Fin L → ℕ} {U : ℝ}
    (θ : Dataset m U → (Fin d → ℝ)) {Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (D : Dataset m U) :
    (laplaceMechanism θ Δ ε D).real
      { y : Fin d → ℝ | (d : ℝ) * Δ * Real.log ((d : ℝ) / δ) / ε ≤ l1Norm (y - θ D) } ≤ δ := by
  have hb : 0 < Δ / ε := div_pos hΔ hε
  have _ : IsProbabilityMeasure (laplacePiMeasure (θ D) (Δ / ε)) :=
    isProbabilityMeasure_laplacePiMeasure hb (θ D)
  have hsub :
      { y : Fin d → ℝ | (d : ℝ) * Δ * Real.log ((d : ℝ) / δ) / ε ≤ l1Norm (y - θ D) } ⊆
      { y : Fin d → ℝ | ∃ i : Fin d, Δ * Real.log ((d : ℝ) / δ) / ε ≤ |y i - θ D i| } := by
    intro y hy
    by_contra hnone
    have hall : ∀ i : Fin d, |y i - θ D i| < Δ * Real.log ((d : ℝ) / δ) / ε := fun i ↦
      lt_of_not_ge fun hi ↦ hnone ⟨i, hi⟩
    have hlt : ∑ i : Fin d, |y i - θ D i| <
        ∑ _i : Fin d, (Δ * Real.log ((d : ℝ) / δ) / ε) :=
      Finset.sum_lt_sum (fun i _ ↦ (hall i).le) ⟨⟨0, hd⟩, Finset.mem_univ _, hall ⟨0, hd⟩⟩
    have hrhs : ∑ _i : Fin d, (Δ * Real.log ((d : ℝ) / δ) / ε) =
        (d : ℝ) * Δ * Real.log ((d : ℝ) / δ) / ε := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    simp only [Set.mem_ofPred_eq, l1Norm_def, Pi.sub_apply] at hy
    linarith
  have hmono :
      (laplaceMechanism θ Δ ε D).real
        { y : Fin d → ℝ | (d : ℝ) * Δ * Real.log ((d : ℝ) / δ) / ε ≤ l1Norm (y - θ D) } ≤
      (laplaceMechanism θ Δ ε D).real
        { y : Fin d → ℝ | ∃ i : Fin d, Δ * Real.log ((d : ℝ) / δ) / ε ≤ |y i - θ D i| } := by
    rw [laplaceMechanism_of_pos θ hΔ]
    exact measureReal_mono hsub
  exact hmono.trans (prop_esterror_linf_repair hd θ hΔ hε hδ0 hδ1 D)

end

end Papers.arxiv_2405_06261
