module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Blatt, Uta Freiberg, Vladimir
   Shikhman, "Mathematics of Family Planning in Talmud", arXiv:2408.09387 (v1),
   https://arxiv.org/abs/2408.09387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09387.Expectations
public import PaperLib.Probability.Martingale.OptionalStopping.BoundedIncrements
public import Mathlib.Probability.ConditionalExpectation

/-!
# Doob Optional-Stopping Proof of Theorem 1 (`arXiv:2408.09387v1`, Section 2.2)

This module formalizes Section 2.2 of the paper:
1. The i.i.d. mean-zero increment sequence `Y_0 = 0`, `Y_{i+1} = 1/p` (boy) or `-1/(1-p)` (girl),
   and the martingale `X_m = ∑_{i=0}^m Y_i = B_m / p - G_m / (1 - p)`.
2. Verification of Theorem 2(iii) (`Martingale.integral_stoppedValue_eq_of_bdd_increments`):
   `𝔼[T_{n,k}] < ∞` and `|X_m - X_{m-1}| = |Y_m| ≤ max {1/p, 1/(1-p)}`.
3. Conclusion `B(n, k, p) / p - G(n, k, p) / (1 - p) = 0` and `r(n, k, p) = p / (1 - p)`
   for every `(n, k) ≠ (0, 0)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2408_09387

section MartingaleSetup

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Martingale increment `Y_i` in Section 2.2: `Y_0 = 0`, `Y_{i+1} = 1/p` if `ξ i ω = true`,
and `-1/(1 - p)` if `ξ i ω = false`. -/
noncomputable def birthMartingaleStep (p : ℝ) (ξ : ℕ → Ω → Bool) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ 0
  | i + 1 => fun ω ↦ if ξ i ω = true then 1 / p else -(1 / (1 - p))

/-- Partial-sum martingale `X_m = ∑_{i=0}^m Y_i` in Section 2.2. -/
noncomputable def birthMartingale (p : ℝ) (ξ : ℕ → Ω → Bool) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), birthMartingaleStep p ξ i ω

@[simp]
lemma birthMartingale_zero (p : ℝ) (ξ : ℕ → Ω → Bool) (ω : Ω) :
    birthMartingale p ξ 0 ω = 0 := by
  simp [birthMartingale, birthMartingaleStep]

lemma birthMartingale_succ (p : ℝ) (ξ : ℕ → Ω → Bool) (m : ℕ) (ω : Ω) :
    birthMartingale p ξ (m + 1) ω =
      birthMartingale p ξ m ω + birthMartingaleStep p ξ (m + 1) ω := by
  simp [birthMartingale, Finset.sum_range_succ]

/-- Identity `X_m = B_m / p - G_m / (1 - p)` in Section 2.2. -/
theorem birthMartingale_eq (p : ℝ) (ξ : ℕ → Ω → Bool) (m : ℕ) (ω : Ω) :
    birthMartingale p ξ m ω =
      (boysCount ξ m ω : ℝ) / p - (girlsCount ξ m ω : ℝ) / (1 - p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [birthMartingale_succ, ih, boysCount_succ, girlsCount_succ]
    cases hξ : ξ m ω <;> simp [birthMartingaleStep, hξ] <;> ring

/-- Uniform bound `|Y_m| ≤ max {1/p, 1/(1 - p)}` on the martingale increments in Section 2.2. -/
theorem birthMartingaleStep_abs_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ξ : ℕ → Ω → Bool) (m : ℕ) (ω : Ω) :
    |birthMartingaleStep p ξ m ω| ≤ max (1 / p) (1 / (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  cases m with
  | zero =>
    simp only [birthMartingaleStep, abs_zero]
    exact le_max_of_le_left (by positivity)
  | succ i =>
    dsimp [birthMartingaleStep]
    split_ifs
    · rw [abs_of_pos (by positivity)]
      exact le_max_left _ _
    · rw [abs_neg, abs_of_pos (by positivity)]
      exact le_max_right _ _

/-- `birthMartingaleStep p ξ (m + 1)` is independent of `birthFiltration ξ h.measurable m`. -/
private lemma indep_birthMartingaleStep_birthFiltration
    {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) (m : ℕ) :
    Indep (MeasurableSpace.comap (birthMartingaleStep p ξ (m + 1)) inferInstance)
      (birthFiltration ξ h.measurable m) μ := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hfin := h.iIndepFun.indepFun_finset (Finset.range m) {m} (by simp) h.measurable
  let g : (({m} : Finset ℕ) → Bool) → ℝ :=
    fun f ↦ if f ⟨m, Finset.mem_singleton_self m⟩ = true then 1 / p else -(1 / (1 - p))
  have hcomp : IndepFun (fun ω (x : Finset.range m) ↦ ξ x ω)
      (g ∘ fun ω (x : ({m} : Finset ℕ)) ↦ ξ x ω) μ :=
    hfin.comp measurable_id (measurable_of_countable g)
  have heq_step : (g ∘ fun ω (x : ({m} : Finset ℕ)) ↦ ξ x ω) =
      birthMartingaleStep p ξ (m + 1) := by
    ext ω
    simp [g, birthMartingaleStep]
  rw [heq_step] at hcomp
  refine indep_of_indep_of_le_right hcomp.symm ?_
  refine birthFiltration_le ξ h.measurable m _ fun i him ↦ ?_
  have heval : ξ i = (fun f : Finset.range m → Bool ↦ f ⟨i, Finset.mem_range.mpr him⟩) ∘
      fun ω (x : Finset.range m) ↦ ξ x ω := rfl
  rw [heval, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (measurable_pi_apply (⟨i, Finset.mem_range.mpr him⟩ : Finset.range m)).comap_le

/-- `𝔼[Y_{m + 1}] = 0` under `IsBirthProcess p ξ μ`. -/
private lemma integral_birthMartingaleStep_succ
    {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) (m : ℕ) :
    ∫ ω, birthMartingaleStep p ξ (m + 1) ω ∂μ = 0 := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  let f : Bool → ℝ := fun b ↦ if b = true then 1 / p else -(1 / (1 - p))
  have hcomp : ∀ ω, birthMartingaleStep p ξ (m + 1) ω = f (ξ m ω) := fun ω ↦ by
    simp [f, birthMartingaleStep]
  simp_rw [hcomp]
  rw [← integral_map (h.measurable m).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable,
    h.map_eq m, integral_bernoulliMeasure]
  have hp0 : p ≠ 0 := h.pos.ne'
  have h1p0 : 1 - p ≠ 0 := (sub_pos.mpr h.lt_one).ne'
  simp [f, smul_eq_mul, mul_inv_cancel₀ hp0, mul_inv_cancel₀ h1p0]

/-- `X_m = B_m / p - G_m / (1 - p)` is a martingale with respect to `birthFiltration ξ`. -/
theorem IsBirthProcess.martingale_birthMartingale
    {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    Martingale (birthMartingale p ξ) (birthFiltration ξ h.measurable) μ := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hadapt : StronglyAdapted (birthFiltration ξ h.measurable) (birthMartingale p ξ) := by
    intro m
    have heq : birthMartingale p ξ m = fun ω ↦
        (boysCount ξ m ω : ℝ) / p - (girlsCount ξ m ω : ℝ) / (1 - p) := by
      ext ω; exact birthMartingale_eq p ξ m ω
    rw [heq]
    have hboys := (measurable_from_top (f := (Nat.cast : ℕ → ℝ)).comp
      (measurable_birthFiltration_boysCount ξ h.measurable m)).div_const p
    have hgirls := (measurable_from_top (f := (Nat.cast : ℕ → ℝ)).comp
      (measurable_birthFiltration_girlsCount ξ h.measurable m)).div_const (1 - p)
    exact (hboys.sub hgirls).stronglyMeasurable
  have hint : ∀ m : ℕ, Integrable (birthMartingale p ξ m) μ := by
    intro m
    refine Integrable.of_bound
      ((hadapt m).mono ((birthFiltration ξ h.measurable).le m)).aestronglyMeasurable
      ((m : ℝ) * max (1 / p) (1 / (1 - p))) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [birthMartingale_succ]
      calc |birthMartingale p ξ m ω + birthMartingaleStep p ξ (m + 1) ω|
          ≤ |birthMartingale p ξ m ω| + |birthMartingaleStep p ξ (m + 1) ω| := abs_add_le _ _
        _ ≤ (m : ℝ) * max (1 / p) (1 / (1 - p)) + max (1 / p) (1 / (1 - p)) :=
            add_le_add ih (birthMartingaleStep_abs_le h.pos h.lt_one ξ (m + 1) ω)
        _ = ((m + 1 : ℕ) : ℝ) * max (1 / p) (1 / (1 - p)) := by push_cast; ring
  have hstep_ce : ∀ m : ℕ,
      μ[birthMartingale p ξ (m + 1) | birthFiltration ξ h.measurable m] =ᵐ[μ]
        birthMartingale p ξ m := by
    intro m
    have hsplit : birthMartingale p ξ (m + 1) =
        birthMartingale p ξ m + birthMartingaleStep p ξ (m + 1) := by
      ext ω; exact birthMartingale_succ p ξ m ω
    have hmeas_step : StronglyMeasurable[MeasurableSpace.comap
        (birthMartingaleStep p ξ (m + 1)) inferInstance] (birthMartingaleStep p ξ (m + 1)) :=
      (comap_measurable (birthMartingaleStep p ξ (m + 1))).stronglyMeasurable
    have hle_step : MeasurableSpace.comap (birthMartingaleStep p ξ (m + 1)) inferInstance ≤ m0 := by
      have hmeas_m0 : Measurable (birthMartingaleStep p ξ (m + 1)) := by
        dsimp [birthMartingaleStep]
        exact Measurable.ite ((h.measurable m) (measurableSet_singleton true))
          measurable_const measurable_const
      exact hmeas_m0.comap_le
    have hint_step : Integrable (birthMartingaleStep p ξ (m + 1)) μ := by
      have heq : birthMartingaleStep p ξ (m + 1) =
          birthMartingale p ξ (m + 1) - birthMartingale p ξ m := by
        ext ω; simp [birthMartingale_succ]
      rw [heq]; exact (hint (m + 1)).sub (hint m)
    have hce1 : μ[birthMartingale p ξ m | birthFiltration ξ h.measurable m] =ᵐ[μ]
        birthMartingale p ξ m :=
      Filter.Eventually.of_forall fun ω ↦ by
        rw [condExp_of_stronglyMeasurable ((birthFiltration ξ h.measurable).le m)
          (hadapt m) (hint m)]
    have hce2 := MeasureTheory.condExp_indep_eq hle_step ((birthFiltration ξ h.measurable).le m)
      hmeas_step (indep_birthMartingaleStep_birthFiltration h m)
    rw [hsplit]
    filter_upwards [condExp_add (hint m) hint_step (birthFiltration ξ h.measurable m),
      hce1, hce2] with ω hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2, integral_birthMartingaleStep_succ h m, add_zero]
  refine ⟨hadapt, fun i j hij ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero =>
    simp only [add_zero]
    exact Filter.Eventually.of_forall fun _ ↦ by
      rw [condExp_of_stronglyMeasurable ((birthFiltration ξ h.measurable).le i)
        (hadapt i) (hint i)]
  | succ d ih =>
    have hle1 : birthFiltration ξ h.measurable i ≤ birthFiltration ξ h.measurable (i + d) :=
      (birthFiltration ξ h.measurable).mono (Nat.le_add_right i d)
    have hle2 : birthFiltration ξ h.measurable (i + d) ≤ m0 :=
      (birthFiltration ξ h.measurable).le (i + d)
    have htow := condExp_condExp_of_le (μ := μ) (f := birthMartingale p ξ (i + d + 1)) hle1 hle2
    have hcongr := condExp_congr_ae (m := birthFiltration ξ h.measurable i)
      (hstep_ce (i + d))
    exact htow.symm.trans (hcongr.trans (ih (Nat.le_add_right i d)))

end MartingaleSetup

section DoobProofOfMainTheorem

/-- Application of Doob's optional-stopping theorem (Case (iii)) to `X_m` at `T_{n,k}`:
`B(n, k, p) / p - G(n, k, p) / (1 - p) = 0`. -/
theorem IsBirthProcess.expectedBoys_div_sub_expectedGirls_div_eq_zero_of_doob
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) (n k : ℕ) :
    expectedBoys μ ξ n k / p - expectedGirls μ ξ n k / (1 - p) = 0 := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hX := h.martingale_birthMartingale
  have hτ := isStoppingTime_familyStoppingTime ξ h.measurable n k
  have hinc : ∀ m ω, |birthMartingale p ξ (m + 1) ω - birthMartingale p ξ m ω| ≤
      max (1 / p) (1 / (1 - p)) := by
    intro m ω
    rw [birthMartingale_succ, add_sub_cancel_left]
    exact birthMartingaleStep_abs_le h.pos h.lt_one ξ (m + 1) ω
  have hstop := hX.integral_stoppedValue_eq_of_bdd_increments hτ hinc
    (h.ae_familyStoppingTime_ne_top n k) (h.integrable_familyStoppingTime_toReal n k)
  have h0 : (∫ ω, birthMartingale p ξ 0 ω ∂μ) = 0 := by simp
  rw [h0] at hstop
  have hfun : stoppedValue (birthMartingale p ξ) (familyStoppingTime ξ n k) =ᵐ[μ] fun ω ↦
      (boysCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ) / p -
      (girlsCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ) / (1 - p) := by
    filter_upwards [h.ae_familyStoppingTime_ne_top n k] with ω hω
    lift familyStoppingTime ξ n k ω to ℕ using hω with m hm
    dsimp [stoppedValue]
    rw [← hm]
    simp [birthMartingale_eq]
  rw [integral_congr_ae hfun,
    integral_sub ((h.integrable_boysCount_stopped n k).div_const p)
      ((h.integrable_girlsCount_stopped n k).div_const (1 - p)),
    integral_div, integral_div, ← expectedBoys_def, ← expectedGirls_def] at hstop
  exact hstop

/-- **Theorem 1 via Doob's optional-stopping theorem (Section 2.2)**:
for any family planning `(n, k, p)`-rule with `p ∈ (0, 1)` and `(n, k) ≠ (0, 0)`,
`r(n, k, p) = p / (1 - p)`. -/
theorem IsBirthProcess.genderRatio_eq_of_doob
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) {n k : ℕ} (hnk : n ≠ 0 ∨ k ≠ 0) :
    genderRatio μ ξ n k = p / (1 - p) := by
  have heq := h.expectedBoys_div_sub_expectedGirls_div_eq_zero_of_doob n k
  have hp0 : p ≠ 0 := h.pos.ne'
  have h1p0 : 1 - p ≠ 0 := (sub_pos.mpr h.lt_one).ne'
  have hG0 : expectedGirls μ ξ n k ≠ 0 := (h.expectedGirls_pos hnk).ne'
  rw [genderRatio_def, div_eq_div_iff hG0 h1p0]
  have hclear : (expectedBoys μ ξ n k / p - expectedGirls μ ξ n k / (1 - p)) *
      (p * (1 - p)) = 0 := by rw [heq, zero_mul]
  have hident : (expectedBoys μ ξ n k / p - expectedGirls μ ξ n k / (1 - p)) *
      (p * (1 - p)) =
      expectedBoys μ ξ n k * (1 - p) - p * expectedGirls μ ξ n k := by
    field_simp [hp0, h1p0]
  linarith

end DoobProofOfMainTheorem

end Papers.arxiv_2408_09387
