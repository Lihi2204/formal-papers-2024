module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuyuki Wada, "Exponential decay property
   for eigenfunctions of quantum walks", arXiv:2403.04214 (v1),
   https://arxiv.org/abs/2403.04214. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04214.Setup
public import PaperLib.Analysis.UnboundedOperator.SpectralCalculus

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral

/-!
# Spectral Cutoff Weights and Commutator Bounds

Formalizes `\Lambda`, `\Lambda_N`, `e^{\Lambda(A)}`, `e^{\pm\Lambda_N(A)}`, propagation
orthogonality, and the commutator estimates of Kazuyuki Wada, "Exponential decay property for
eigenfunctions of quantum walks" (`arXiv:2403.04214v1`, Section 2, lines 202–337:
`\label{Def:lambda}`, `\label{Lem:cutoff1}`, `\label{Lem:cutoff2}`) under standard Lean axioms.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Topology Set ContinuousLinearMap TauCeti Function
open scoped InnerProductSpace

namespace Papers.arxiv_2403_04214

section StepBins

/-- Half-open step-size bin `B_n = [(n - 1) * b, n * b)` (`n = 1` gives `[0, b)`). -/
def stepBin (b : ℝ) (n : ℕ) : Set ℝ := Set.Ico (((n : ℝ) - 1) * b) ((n : ℝ) * b)

/-- Definitional unfolding of `stepBin`. -/
theorem stepBin_def (b : ℝ) (n : ℕ) :
    stepBin b n = Set.Ico (((n : ℝ) - 1) * b) ((n : ℝ) * b) := (rfl)

/-- Membership characterization for `stepBin`. -/
@[simp, grind =] theorem mem_stepBin_iff {b r : ℝ} {n : ℕ} :
    r ∈ stepBin b n ↔ ((n : ℝ) - 1) * b ≤ r ∧ r < (n : ℝ) * b := Iff.rfl

/-- `stepBin b n` is Borel measurable. -/
theorem measurableSet_stepBin (b : ℝ) (n : ℕ) : MeasurableSet (stepBin b n) := measurableSet_Ico

/-- For `0 < b`, the bins `stepBin b n` are pairwise disjoint. -/
theorem disjoint_stepBin {b : ℝ} (hb : 0 < b) : Pairwise (Disjoint on stepBin b) := by
  intro i j hij; refine Set.disjoint_left.mpr fun r hri hrj ↦ ?_
  rw [mem_stepBin_iff] at hri hrj; rcases lt_or_gt_of_ne hij with h | h <;>
    [nlinarith [show (i : ℝ) + 1 ≤ j by exact_mod_cast h];
     nlinarith [show (j : ℝ) + 1 ≤ i by exact_mod_cast h]]

private lemma mem_stepBin_floor_add_one {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    r ∈ stepBin b (Nat.floor (r / b) + 1) := by
  rw [mem_stepBin_iff, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← le_div_iff₀ hb,
    ← div_lt_iff₀ hb]; exact ⟨Nat.floor_le (div_nonneg hr hb.le), Nat.lt_floor_add_one (r / b)⟩

/-- For `0 < b`, the positive-indexed bins `stepBin b n` (`n : ℕ+`) cover `[0, ∞)`. -/
theorem iUnion_stepBin_eq_Ici {b : ℝ} (hb : 0 < b) : (⋃ n : ℕ+, stepBin b n.1) = Set.Ici 0 := by
  ext r; simp only [Set.mem_iUnion, Set.mem_Ici]
  exact ⟨fun ⟨n, h⟩ ↦ (mul_nonneg (by linarith [show (1 : ℝ) ≤ n.1 by exact_mod_cast n.2])
    hb.le).trans (mem_stepBin_iff.mp h).1,
    fun hr ↦ ⟨⟨Nat.floor (r / b) + 1, Nat.succ_pos _⟩, mem_stepBin_floor_add_one hb hr⟩⟩

/-- For `0 < b` and `N : ℕ`, `[0, N * b)` equals `⋃ n ∈ Finset.Icc 1 N, stepBin b n`. -/
theorem Ico_zero_mul_eq_biUnion_stepBin {b : ℝ} (hb : 0 < b) (N : ℕ) :
    Set.Ico 0 ((N : ℝ) * b) = ⋃ n ∈ Finset.Icc 1 N, stepBin b n := by
  ext r; simp only [Set.mem_Ico, Set.mem_iUnion, Finset.mem_Icc]
  refine ⟨fun ⟨h0, hN⟩ ↦ ⟨Nat.floor (r / b) + 1, ⟨Nat.succ_pos _, (Nat.floor_lt
      (div_nonneg h0 hb.le)).mpr ((div_lt_iff₀ hb).mpr hN)⟩, mem_stepBin_floor_add_one hb h0⟩,
    fun ⟨n, ⟨hn1, hnN⟩, hr⟩ ↦ ⟨(mul_nonneg (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1])
      hb.le).trans (mem_stepBin_iff.mp hr).1, (mem_stepBin_iff.mp hr).2.trans_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hnN) hb.le)⟩⟩

/-- Step-grid ceiling `\lceil x \rceil_b := b * Nat.ceil (x / b)`. -/
def ceilStep (b x : ℝ) : ℝ := b * (Nat.ceil (x / b) : ℝ)

/-- Definitional unfolding of `ceilStep`. -/
theorem ceilStep_def (b x : ℝ) : ceilStep b x = b * (Nat.ceil (x / b) : ℝ) := (rfl)

/-- For `0 < b`, `x ≤ ceilStep b x`. -/
theorem le_ceilStep {b : ℝ} (hb : 0 < b) (x : ℝ) : x ≤ ceilStep b x := by
  rw [ceilStep_def, mul_comm, ← div_le_iff₀ hb]; exact Nat.le_ceil _

/-- For `0 < b`, `ceilStep b` is monotone. -/
theorem ceilStep_mono {b : ℝ} (hb : 0 < b) {x y : ℝ} (hxy : x ≤ y) :
    ceilStep b x ≤ ceilStep b y := mul_le_mul_of_nonneg_left
  (Nat.cast_le.mpr (Nat.ceil_mono (div_le_div_of_nonneg_right hxy hb.le))) hb.le

/-- Characterization of `ceilStep b x` as `b * min {n : ℕ | x ≤ n * b}`. -/
theorem ceilStep_eq_b_mul_sInf {b x : ℝ} (hb : 0 < b) :
    ceilStep b x = b * ((sInf {n : ℕ | x ≤ (n : ℝ) * b} : ℕ) : ℝ) := by
  rw [ceilStep_def]; congr 2; obtain ⟨n, hn⟩ := exists_nat_ge (x / b)
  exact le_antisymm (le_csInf ⟨n, (div_le_iff₀ hb).mp hn⟩ fun k hk ↦ Nat.ceil_le.mpr
    ((div_le_iff₀ hb).mpr hk)) (Nat.sInf_le ((div_le_iff₀ hb).mp (Nat.le_ceil _)))

/-- Step-like weight `\Lambda(r)`, equal to `\delta * n * b` on `stepBin b n` (`n ≥ 1`). -/
def stepWeight (b δ r : ℝ) : ℝ :=
  if 0 ≤ r then δ * ((Nat.floor (r / b) + 1 : ℕ) : ℝ) * b else 0

/-- Definitional unfolding of `stepWeight`. -/
theorem stepWeight_def (b δ r : ℝ) : stepWeight b δ r =
    if 0 ≤ r then δ * ((Nat.floor (r / b) + 1 : ℕ) : ℝ) * b else 0 := (rfl)

/-- `stepWeight b δ` is Borel measurable. -/
theorem measurable_stepWeight (b δ : ℝ) : Measurable (stepWeight b δ) := by
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  simp_rw [Nat.cast_add, Nat.cast_one]
  exact (measurable_const.mul (((Monotone.measurable fun _ _ h ↦ Nat.cast_le.mpr
    (Nat.floor_mono h)).comp (measurable_id.div_const b)).add measurable_const)).mul
    measurable_const

/-- For `0 ≤ b` and `0 ≤ δ`, `stepWeight b δ r` is nonnegative everywhere. -/
theorem stepWeight_nonneg {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) (r : ℝ) :
    0 ≤ stepWeight b δ r := by rw [stepWeight_def]; split_ifs <;> positivity

/-- For `0 < b`, `0 ≤ δ`, and `0 ≤ r`, `\Lambda(r)` bounds `δ * r` from above. -/
theorem mul_le_stepWeight {b δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) {r : ℝ} (hr : 0 ≤ r) :
    δ * r ≤ stepWeight b δ r := by
  rw [stepWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd hr h), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((div_lt_iff₀ hb).mp
    (by push_cast; exact Nat.lt_floor_add_one (r / b))).le hδ

/-- On `stepBin b n` (`n ≥ 1`, `0 < b`), `stepWeight b δ` takes value `δ * n * b`. -/
theorem stepWeight_eq_on_stepBin {b δ : ℝ} (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr : r ∈ stepBin b n) : stepWeight b δ r = δ * (n : ℝ) * b := by
  rw [mem_stepBin_iff] at hr
  have hr0 : 0 ≤ r := (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) hb.le).trans hr.1
  have hfl : Nat.floor (r / b) = n - 1 := (Nat.floor_eq_iff (div_nonneg hr0 hb.le)).mpr
    ⟨by rw [Nat.cast_sub hn, Nat.cast_one]; exact (le_div_iff₀ hb).mpr hr.1,
     by rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]; exact (div_lt_iff₀ hb).mpr hr.2⟩
  rw [stepWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd hr0 h), hfl, Nat.sub_add_cancel hn]

/-- For `0 < b`, `0 ≤ δ`, and `0 ≤ r < x`, `stepWeight b δ r ≤ δ * ceilStep b x`. -/
theorem stepWeight_le_ceilStep {b δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ)
    {r x : ℝ} (hr : 0 ≤ r) (hrx : r < x) : stepWeight b δ r ≤ δ * ceilStep b x := by
  rw [stepWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd hr h), ceilStep_def, mul_assoc,
    mul_comm b]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.cast_lt.mp
    ((Nat.floor_le (div_nonneg hr hb.le)).trans_lt
      ((div_lt_div_of_pos_right hrx hb).trans_le (Nat.le_ceil _))))) hb.le) hδ

/-- Cutoff weight `\Lambda_N(r)`, equal to `\Lambda(r)` on `[0, N * b)`,
`δ * N * b` on `[N * b, ∞)`, and `0` on `(-∞, 0)`. -/
def stepWeightCutoff (b δ : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  if r < 0 then 0 else if r < (N : ℝ) * b then stepWeight b δ r else δ * (N : ℝ) * b

/-- Definitional unfolding of `stepWeightCutoff`. -/
theorem stepWeightCutoff_def (b δ : ℝ) (N : ℕ) (r : ℝ) : stepWeightCutoff b δ N r =
    if r < 0 then 0 else if r < (N : ℝ) * b then stepWeight b δ r else δ * (N : ℝ) * b := (rfl)

/-- `stepWeightCutoff b δ N` is Borel measurable. -/
theorem measurable_stepWeightCutoff (b δ : ℝ) (N : ℕ) : Measurable (stepWeightCutoff b δ N) :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iio (measurable_stepWeight b δ) measurable_const)

/-- For `0 ≤ b` and `0 ≤ δ`, `stepWeightCutoff b δ N r` is nonnegative everywhere. -/
theorem stepWeightCutoff_nonneg {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) (N : ℕ) (r : ℝ) :
    0 ≤ stepWeightCutoff b δ N r := by
  rw [stepWeightCutoff_def]
  split_ifs <;> [exact le_rfl; exact stepWeight_nonneg hb hδ r; positivity]

private lemma mul_le_floor_succ {b r : ℝ} (hb : 0 < b) {K : ℕ} (hKr : (K : ℝ) * b ≤ r) :
    (K : ℝ) * b ≤ ((Nat.floor (r / b) + 1 : ℕ) : ℝ) * b := mul_le_mul_of_nonneg_right
  (Nat.cast_le.mpr ((Nat.le_floor ((le_div_iff₀ hb).mpr hKr)).trans (Nat.le_succ _))) hb.le

/-- For `0 < b` and `0 ≤ δ`, `stepWeightCutoff b δ N r ≤ stepWeight b δ r` everywhere. -/
theorem stepWeightCutoff_le_stepWeight {b δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) (N : ℕ) (r : ℝ) :
    stepWeightCutoff b δ N r ≤ stepWeight b δ r := by
  rw [stepWeightCutoff_def]; split_ifs with hr0 hrN <;>
    [(rw [stepWeight_def]; split_ifs <;> linarith); exact le_rfl;
     (rw [stepWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd (not_lt.mp hr0) h), mul_assoc,
        mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_floor_succ hb (not_lt.mp hrN)) hδ)]

/-- General absolute bound `|stepWeightCutoff b δ N r| ≤ |δ| * N * |b|`. -/
theorem abs_stepWeightCutoff_le_abs (b δ : ℝ) (N : ℕ) (r : ℝ) :
    |stepWeightCutoff b δ N r| ≤ |δ| * (N : ℝ) * |b| := by
  rw [stepWeightCutoff_def]; split_ifs with hr0 hrN
  · rw [abs_zero]; positivity
  · have hbpos : 0 < b := by
      by_contra h; linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) (not_lt.mp h)]
    have hsucc : ((Nat.floor (r / b) + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast
      (Nat.floor_lt (div_nonneg (not_lt.mp hr0) hbpos.le)).mpr ((div_lt_iff₀ hbpos).mpr hrN)
    rw [stepWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd (not_lt.mp hr0) h)]
    simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_pos hbpos]; gcongr
  · simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), le_rfl]

/-- For `0 ≤ b` and `0 ≤ δ`, `|stepWeightCutoff b δ N r| ≤ δ * N * b`. -/
theorem abs_stepWeightCutoff_le {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) (N : ℕ) (r : ℝ) :
    |stepWeightCutoff b δ N r| ≤ δ * (N : ℝ) * b := by
  simpa [abs_of_nonneg hb, abs_of_nonneg hδ] using abs_stepWeightCutoff_le_abs b δ N r

/-- For `0 < b` and `0 ≤ δ`, `stepWeightCutoff b δ N r` is monotone in `N`. -/
theorem stepWeightCutoff_mono_nat {b δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) {M N : ℕ}
    (hMN : M ≤ N) (r : ℝ) : stepWeightCutoff b δ M r ≤ stepWeightCutoff b δ N r := by
  rw [stepWeightCutoff_def, stepWeightCutoff_def]
  have hMNb : (M : ℝ) * b ≤ (N : ℝ) * b := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hMN) hb.le
  split_ifs with hr0 hrM hrN hrN' <;> [exact le_rfl; exact le_rfl; linarith;
    (rw [stepWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd (not_lt.mp hr0) h), mul_assoc,
       mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_floor_succ hb (not_lt.mp hrM)) hδ);
    (rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hMNb hδ)]

/-- For `0 < b`, `stepWeightCutoff b δ N r` converges pointwise to `stepWeight b δ r`. -/
theorem tendsto_stepWeightCutoff {b δ : ℝ} (hb : 0 < b) (r : ℝ) :
    Tendsto (fun N : ℕ ↦ stepWeightCutoff b δ N r) atTop (𝓝 (stepWeight b δ r)) := by
  by_cases hr : r < 0
  · exact tendsto_atTop_of_eventually_const (i₀ := 0) fun _ _ ↦ by
      rw [stepWeightCutoff_def, stepWeight_def]; split_ifs <;> linarith
  · obtain ⟨N₀, hN₀⟩ := exists_nat_gt (r / b)
    exact tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ by
      have : r < (N : ℝ) * b := (div_lt_iff₀ hb).mp (hN₀.trans_le (Nat.cast_le.mpr hN))
      rw [stepWeightCutoff_def]; split_ifs; rfl

/-- On `stepBin b n` with `1 ≤ n ≤ N` (`0 < b`), `stepWeightCutoff b δ N` is `δ * n * b`. -/
theorem stepWeightCutoff_eq_on_stepBin {b δ : ℝ} (hb : 0 < b) {N n : ℕ} (hn1 : 1 ≤ n)
    (hnN : n ≤ N) {r : ℝ} (hr : r ∈ stepBin b n) :
    stepWeightCutoff b δ N r = δ * (n : ℝ) * b := by
  have hr' := mem_stepBin_iff.mp hr
  have hr0 : 0 ≤ r := (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn1)) hb.le).trans hr'.1
  have hrN : r < (N : ℝ) * b :=
    hr'.2.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hnN) hb.le)
  rw [stepWeightCutoff_def]
  split_ifs <;> first | linarith | exact stepWeight_eq_on_stepBin hb hn1 hr

/-- On `[N * b, ∞)` (`0 < b`), `stepWeightCutoff b δ N` equals `δ * N * b`. -/
theorem stepWeightCutoff_eq_on_Ici {b δ : ℝ} (hb : 0 < b) (N : ℕ) {r : ℝ}
    (hr : (N : ℝ) * b ≤ r) : stepWeightCutoff b δ N r = δ * (N : ℝ) * b := by
  have hr0 : 0 ≤ r := (mul_nonneg (Nat.cast_nonneg N) hb.le).trans hr
  rw [stepWeightCutoff_def]; split_ifs <;> linarith

end StepBins

section HilbertSpaceOps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Unbounded exponential weight operator `e^{\Lambda(A)}`. -/
def expStepWeightOp (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (b δ : ℝ) : H →ₗ.[ℂ] H :=
  LinearPMap.borelFunc A hA (fun r ↦ Real.exp (stepWeight b δ r))
    (Real.continuous_exp.measurable.comp (measurable_stepWeight b δ))

/-- Definitional unfolding of `expStepWeightOp`. -/
theorem expStepWeightOp_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (b δ : ℝ) :
    expStepWeightOp A hA b δ = LinearPMap.borelFunc A hA (fun r ↦ Real.exp (stepWeight b δ r))
      (Real.continuous_exp.measurable.comp (measurable_stepWeight b δ)) := (rfl)

/-- Domain membership characterization for `expStepWeightOp`. -/
@[simp] theorem mem_expStepWeightOp_domain_iff {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {b δ : ℝ} (ψ : H) : ψ ∈ (expStepWeightOp A hA b δ).domain ↔
      Integrable (fun r : ℝ ↦ Real.exp (stepWeight b δ r) ^ 2) ((A.spectralPVM hA).diag ψ) :=
  by rw [expStepWeightOp_def, LinearPMap.mem_borelFunc_domain_iff]

/-- Vector norm identity for `expStepWeightOp`. -/
theorem norm_sq_expStepWeightOp_apply {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} {b δ : ℝ}
    (ψ : (expStepWeightOp A hA b δ).domain) : ‖expStepWeightOp A hA b δ ψ‖ ^ 2 =
      ∫ r : ℝ, Real.exp (stepWeight b δ r) ^ 2 ∂((A.spectralPVM hA).diag (ψ : H)) :=
  LinearPMap.norm_sq_borelFunc_apply hA _ ψ

/-- `expStepWeightOp A hA b δ` is self-adjoint. -/
theorem isSelfAdjoint_expStepWeightOp (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (b δ : ℝ) :
    IsSelfAdjoint (expStepWeightOp A hA b δ) := LinearPMap.isSelfAdjoint_borelFunc hA _

/-- Bounded Borel symbol `r ↦ exp(\Lambda_N(r))`. -/
def expCutoffSymbol (b δ : ℝ) (N : ℕ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun r ↦ (Real.exp (stepWeightCutoff b δ N r) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp (measurable_stepWeightCutoff b δ N)))
    ⟨Real.exp (|δ| * (N : ℝ) * |b|), (Real.exp_pos _).le, fun r ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_stepWeightCutoff_le_abs b δ N r))⟩

/-- Evaluation of `expCutoffSymbol`. -/
@[simp] theorem expCutoffSymbol_apply (b δ : ℝ) (N : ℕ) (r : ℝ) :
    expCutoffSymbol b δ N r = (Real.exp (stepWeightCutoff b δ N r) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply _ _ _ _

/-- Bounded Borel symbol `r ↦ exp(-\Lambda_N(r))`. -/
def expNegCutoffSymbol (b δ : ℝ) (N : ℕ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun r ↦ (Real.exp (-stepWeightCutoff b δ N r) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp (measurable_stepWeightCutoff b δ N).neg))
    ⟨Real.exp (|δ| * (N : ℝ) * |b|), (Real.exp_pos _).le, fun r ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (abs_stepWeightCutoff_le_abs b δ N r))⟩

/-- Evaluation of `expNegCutoffSymbol`. -/
@[simp] theorem expNegCutoffSymbol_apply (b δ : ℝ) (N : ℕ) (r : ℝ) :
    expNegCutoffSymbol b δ N r = (Real.exp (-stepWeightCutoff b δ N r) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply _ _ _ _

/-- Product of `expCutoffSymbol` and `expNegCutoffSymbol` is `1`. -/
@[simp] theorem expCutoffSymbol_mul_expNegCutoffSymbol (b δ : ℝ) (N : ℕ) :
    expCutoffSymbol b δ N * expNegCutoffSymbol b δ N = 1 := by ext r; simp [← Complex.exp_add]

/-- Product of `expNegCutoffSymbol` and `expCutoffSymbol` is `1`. -/
@[simp] theorem expNegCutoffSymbol_mul_expCutoffSymbol (b δ : ℝ) (N : ℕ) :
    expNegCutoffSymbol b δ N * expCutoffSymbol b δ N = 1 :=
  by rw [mul_comm, expCutoffSymbol_mul_expNegCutoffSymbol]

/-- Bounded cutoff operator `e^{\Lambda_N(A)}`. -/
def expCutoffOp (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (b δ : ℝ) (N : ℕ) : H →L[ℂ] H :=
  (A.spectralPVM hA).integral (expCutoffSymbol b δ N)

/-- Definitional unfolding of `expCutoffOp`. -/
theorem expCutoffOp_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (b δ : ℝ) (N : ℕ) :
    expCutoffOp A hA b δ N = (A.spectralPVM hA).integral (expCutoffSymbol b δ N) := (rfl)

/-- Inverse bounded cutoff operator `e^{-\Lambda_N(A)}`. -/
def expNegCutoffOp (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (b δ : ℝ) (N : ℕ) : H →L[ℂ] H :=
  (A.spectralPVM hA).integral (expNegCutoffSymbol b δ N)

/-- Definitional unfolding of `expNegCutoffOp`. -/
theorem expNegCutoffOp_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (b δ : ℝ) (N : ℕ) :
    expNegCutoffOp A hA b δ N = (A.spectralPVM hA).integral (expNegCutoffSymbol b δ N) := (rfl)

/-- `e^{\Lambda_N(A)} e^{-\Lambda_N(A)} = 1`. -/
@[simp] theorem expCutoffOp_mul_expNegCutoffOp (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (b δ : ℝ) (N : ℕ) : expCutoffOp A hA b δ N * expNegCutoffOp A hA b δ N = 1 :=
  by simp [expCutoffOp_def, expNegCutoffOp_def, ← map_mul]

/-- `e^{-\Lambda_N(A)} e^{\Lambda_N(A)} = 1`. -/
@[simp] theorem expNegCutoffOp_mul_expCutoffOp (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (b δ : ℝ) (N : ℕ) : expNegCutoffOp A hA b δ N * expCutoffOp A hA b δ N = 1 :=
  by simp [expNegCutoffOp_def, expCutoffOp_def, ← map_mul]

private lemma integral_mul_proj_of_const (P : ProjValMeasure ℝ H) (f : BoundedBorelFunction ℝ)
    {B : Set ℝ} (hB : MeasurableSet B) {c : ℂ} (hc : ∀ r ∈ B, f r = c) :
    P.integral f * P.proj B hB = c • P.proj B hB := by
  rw [← P.integral_indicator hB, ← map_mul, ← map_smul]; congr 1; ext r
  by_cases hr : r ∈ B <;> simp [hr, hc]

private lemma commute_integral_proj (P : ProjValMeasure ℝ H) (f : BoundedBorelFunction ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) : Commute (P.integral f) (P.proj B hB) := by
  rw [Commute, SemiconjBy, ← P.integral_indicator hB, ← map_mul, ← map_mul, mul_comm]

/-- If `stepWeightCutoff b δ N = c` on `B`, then `e^{\Lambda_N(A)} E_A(B) = e^c E_A(B)`. -/
theorem expCutoffOp_mul_proj_of_const (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (b δ : ℝ) (N : ℕ)
    {B : Set ℝ} (hB : MeasurableSet B) {c : ℝ} (hc : ∀ r ∈ B, stepWeightCutoff b δ N r = c) :
    expCutoffOp A hA b δ N * (A.spectralPVM hA).proj B hB =
      Real.exp c • (A.spectralPVM hA).proj B hB := by
  rw [expCutoffOp_def, integral_mul_proj_of_const _ _ hB (c := (Real.exp c : ℂ))
    fun r hr ↦ by simp [hc r hr], Complex.coe_smul]

/-- Left-multiplication variant of `expCutoffOp_mul_proj_of_const`. -/
theorem proj_mul_expCutoffOp_of_const (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (b δ : ℝ) (N : ℕ)
    {B : Set ℝ} (hB : MeasurableSet B) {c : ℝ} (hc : ∀ r ∈ B, stepWeightCutoff b δ N r = c) :
    (A.spectralPVM hA).proj B hB * expCutoffOp A hA b δ N =
      Real.exp c • (A.spectralPVM hA).proj B hB :=
  (commute_integral_proj _ _ B hB).symm.eq.trans (expCutoffOp_mul_proj_of_const A hA b δ N hB hc)

/-- If `stepWeightCutoff b δ N = c` on `B`, then `e^{-\Lambda_N(A)} E_A(B) = e^{-c} E_A(B)`. -/
theorem expNegCutoffOp_mul_proj_of_const (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (b δ : ℝ)
    (N : ℕ) {B : Set ℝ} (hB : MeasurableSet B) {c : ℝ}
    (hc : ∀ r ∈ B, stepWeightCutoff b δ N r = c) :
    expNegCutoffOp A hA b δ N * (A.spectralPVM hA).proj B hB =
      Real.exp (-c) • (A.spectralPVM hA).proj B hB := by
  rw [expNegCutoffOp_def, integral_mul_proj_of_const _ _ hB (c := (Real.exp (-c) : ℂ))
    fun r hr ↦ by simp [hc r hr], Complex.coe_smul]

/-- `expCutoffOp A hA b δ N` commutes with every spectral projection of `A`. -/
theorem commute_expCutoffOp_proj (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (b δ : ℝ) (N : ℕ)
    (B : Set ℝ) (hB : MeasurableSet B) : Commute (expCutoffOp A hA b δ N)
      ((A.spectralPVM hA).proj B hB) := commute_integral_proj _ _ B hB

/-- Vector norm identity for `expCutoffOp`. -/
theorem norm_sq_expCutoffOp_apply (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (b δ : ℝ) (N : ℕ)
    (ξ : H) : ‖expCutoffOp A hA b δ N ξ‖ ^ 2 =
      ∫ r : ℝ, Real.exp (stepWeightCutoff b δ N r) ^ 2 ∂((A.spectralPVM hA).diag ξ) := by
  rw [expCutoffOp_def, (A.spectralPVM hA).norm_sq_integral_apply]
  exact integral_congr_ae (Eventually.of_forall fun r ↦ by simp)

/-- On `dom(expStepWeightOp A hA b δ)`, `‖e^{\Lambda_N(A)} x‖ ≤ ‖e^{\Lambda(A)} x‖`. -/
theorem norm_expCutoffOp_apply_le_norm_expStepWeightOp {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) (N : ℕ) (x : (expStepWeightOp A hA b δ).domain) :
    ‖expCutoffOp A hA b δ N (x : H)‖ ≤ ‖expStepWeightOp A hA b δ x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_expCutoffOp_apply, norm_sq_expStepWeightOp_apply]
  refine integral_mono (Integrable.of_bound ((Real.continuous_exp.measurable.comp
    (measurable_stepWeightCutoff b δ N)).pow_const 2).aestronglyMeasurable
    (Real.exp (|δ| * (N : ℝ) * |b|) ^ 2) (Eventually.of_forall fun r ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_stepWeightCutoff_le_abs b δ N r))) 2))
    ((mem_expStepWeightOp_domain_iff (x : H)).mp x.2) fun r ↦ pow_le_pow_left₀
      (Real.exp_pos _).le (Real.exp_le_exp.mpr (stepWeightCutoff_le_stepWeight hb hδ N r)) 2

/-- If `U` finitely propagates at step `b` with respect to `A` and `T` is disjoint from
`[R₁ - b, R₂ + b)`, then `E_A(T) * U * E_A([R₁, R₂)) = 0`. -/
theorem proj_mul_op_proj_Ico_eq_zero_of_disjoint {U : H →L[ℂ] H} {A : H →ₗ.[ℂ] H}
    {hA : IsSelfAdjoint A} {b : ℝ} (hprop : FinitelyPropagatesAt U A hA b)
    {T : Set ℝ} (hT : MeasurableSet T) {R₁ R₂ : ℝ} (hR : R₁ < R₂)
    (hdisj : Disjoint T (Set.Ico (R₁ - b) (R₂ + b))) : (A.spectralPVM hA).proj T hT * U *
      (A.spectralPVM hA).proj (Set.Ico R₁ R₂) measurableSet_Ico = 0 := by
  ext x; obtain ⟨y, hy⟩ := (finitelyPropagatesAt_iff.mp hprop).2 hR _ ⟨x, rfl⟩
  have hy' : U ((A.spectralPVM hA).proj (Set.Ico R₁ R₂) measurableSet_Ico x) =
      (A.spectralPVM hA).proj (Set.Ico (R₁ - b) (R₂ + b)) measurableSet_Ico y := hy.symm
  change (A.spectralPVM hA).proj T hT (U ((A.spectralPVM hA).proj _ _ x)) = 0
  rw [hy', ← mul_apply_eq_comp,
    (A.spectralPVM hA).proj_mul_eq_zero_of_disjoint hT measurableSet_Ico hdisj, zero_apply]

/-- If `U` finitely propagates at step `b` with respect to `A` and `T` is disjoint from
`[R - b, ∞)`, then `E_A(T) * U * E_A([R, ∞)) = 0`. -/
theorem proj_mul_op_proj_Ici_eq_zero_of_disjoint {U : H →L[ℂ] H} {A : H →ₗ.[ℂ] H}
    {hA : IsSelfAdjoint A} {b : ℝ} (hprop : FinitelyPropagatesAt U A hA b)
    {T : Set ℝ} (hT : MeasurableSet T) {R : ℝ} (hdisj : Disjoint T (Set.Ici (R - b))) :
    (A.spectralPVM hA).proj T hT * U *
      (A.spectralPVM hA).proj (Set.Ici R) measurableSet_Ici = 0 := by
  set P := A.spectralPVM hA; let f : ℕ → Set ℝ := fun n ↦ Set.Ico (R + n) (R + n + 1)
  have hdisj_f : Pairwise (Disjoint on f) := fun i j hij ↦ Set.disjoint_left.mpr fun r hi hj ↦ by
    rw [Set.mem_Ico] at hi hj; rcases lt_or_gt_of_ne hij with h | h <;>
      [linarith [show (i : ℝ) + 1 ≤ j by exact_mod_cast h];
       linarith [show (j : ℝ) + 1 ≤ i by exact_mod_cast h]]
  have hUnion : (⋃ n : ℕ, f n) = Set.Ici R := by
    ext r; simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_Ici, f]
    exact ⟨fun ⟨n, hn, _⟩ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n], fun hr ↦
      ⟨Nat.floor (r - R), by linarith [Nat.floor_le (sub_nonneg.mpr hr)],
        by linarith [Nat.lt_floor_add_one (r - R)]⟩⟩
  ext x; change P.proj T hT (U (P.proj (Set.Ici R) measurableSet_Ici x)) = 0
  have hlim := ((P.proj T hT).continuous.comp U.continuous).tendsto _ |>.comp
    (P.tendsto_sum_proj_of_pairwise_disjoint (fun _ ↦ measurableSet_Ico) hdisj_f x)
  rw [P.proj_congr hUnion (.iUnion fun _ ↦ measurableSet_Ico) measurableSet_Ici] at hlim
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ Eq.symm ?_)
  dsimp only [Function.comp_apply, f]; rw [FunLike.coe_sum, Finset.sum_apply, map_sum, map_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [← mul_apply_eq_comp U, ← mul_apply_eq_comp (P.proj T hT), ← mul_assoc]
    exact congrArg (· x) (proj_mul_op_proj_Ico_eq_zero_of_disjoint hprop hT (R₁ := R + k)
      (R₂ := R + k + 1) (by linarith) (hdisj.mono_right fun r hr ↦ by
        simp only [Set.mem_Ico, Set.mem_Ici] at hr ⊢; linarith [Nat.cast_nonneg (α := ℝ) k]))

/-- If `R₁ < R₂` and `R₂ + b ≤ R₃`, then `E_A([R₃, ∞)) * U * E_A([R₁, R₂)) = 0`. -/
theorem proj_Ici_mul_op_proj_Ico_eq_zero_of_le {U : H →L[ℂ] H} {A : H →ₗ.[ℂ] H}
    {hA : IsSelfAdjoint A} {b : ℝ} (hprop : FinitelyPropagatesAt U A hA b)
    {R₁ R₂ R₃ : ℝ} (hR : R₁ < R₂) (hR3 : R₂ + b ≤ R₃) :
    (A.spectralPVM hA).proj (Set.Ici R₃) measurableSet_Ici * U *
      (A.spectralPVM hA).proj (Set.Ico R₁ R₂) measurableSet_Ico = 0 :=
  proj_mul_op_proj_Ico_eq_zero_of_disjoint hprop measurableSet_Ici hR (Set.disjoint_left.mpr
    fun _ h1 h2 ↦ by rw [Set.mem_Ici] at h1; rw [Set.mem_Ico] at h2; linarith)

private lemma proj_Ici_eq_one_sub_proj_Ico_zero {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    (hA_nn : A.IsNonnegative) {R : ℝ} (hR : 0 ≤ R) :
    (A.spectralPVM hA).proj (Set.Ici R) measurableSet_Ici =
      1 - (A.spectralPVM hA).proj (Set.Ico 0 R) measurableSet_Ico := by
  set P := A.spectralPVM hA
  have hsplit : (Set.Iio (0 : ℝ) ∪ Set.Ico 0 R) = Set.Iio R := by
    ext r; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ico]
    exact ⟨(·.elim (·.trans_le hR) (·.2)),
      fun hr ↦ if h0 : r < 0 then Or.inl h0 else Or.inr ⟨not_lt.mp h0, hr⟩⟩
  rw [← show P.proj (Set.Iio R) measurableSet_Iio = P.proj (Set.Ico 0 R) measurableSet_Ico by
      rw [← P.proj_congr hsplit (measurableSet_Iio.union measurableSet_Ico) measurableSet_Iio,
        P.proj_union measurableSet_Iio measurableSet_Ico (Set.disjoint_left.mpr fun _ h1 h2 ↦
          not_lt.mpr h2.1 h1), hA_nn.spectralPVM_proj_Iio_zero hA, zero_add],
    ContinuousLinearMap.one_def, ← P.proj_compl (Set.Iio R) measurableSet_Iio]
  exact P.proj_congr (Set.compl_Iio (a := R)).symm measurableSet_Ici _

private lemma norm_apply_le_of_mem_unitary {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (x : H) : ‖U x‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, ← mul_apply_eq_comp, (Unitary.mem_iff.mp hU).1,
    one_apply_eq_self, inner_self_eq_norm_sq_to_K, RCLike.re_to_complex]; norm_cast

private lemma pvm_diag_proj_eq_restrict (P : ProjValMeasure ℝ H) {B : Set ℝ}
    (hB : MeasurableSet B) (v : H) : P.diag (P.proj B hB v) = (P.diag v).restrict B := by
  refine Measure.ext fun C hC ↦ ?_; rw [← P.enorm_sq_proj_apply C hC, ← mul_apply_eq_comp,
    P.proj_inter C B hC hB, P.enorm_sq_proj_apply, Measure.restrict_apply hC]

/-- Boundedness of `exp(\Lambda)` on `S` places `E_A(S) v` in `dom(e^{\Lambda(A)})`. -/
theorem proj_mem_expStepWeightOp_domain_of_bdd {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {b δ C : ℝ} (hC : 0 ≤ C) {S : Set ℝ} (hS : MeasurableSet S)
    (hbd : ∀ r ∈ S, Real.exp (stepWeight b δ r) ≤ C) (v : H) :
    ∃ hmem : (A.spectralPVM hA).proj S hS v ∈ (expStepWeightOp A hA b δ).domain,
      ‖expStepWeightOp A hA b δ ⟨(A.spectralPVM hA).proj S hS v, hmem⟩‖ ≤ C * ‖v‖ := by
  set P := A.spectralPVM hA
  have hbd_ae : ∀ᵐ r ∂((P.diag v).restrict S), Real.exp (stepWeight b δ r) ^ 2 ≤ C ^ 2 :=
    (ae_restrict_mem hS).mono fun r hr ↦ pow_le_pow_left₀ (Real.exp_pos _).le (hbd r hr) 2
  have hmem : P.proj S hS v ∈ (expStepWeightOp A hA b δ).domain := by
    rw [mem_expStepWeightOp_domain_iff, pvm_diag_proj_eq_restrict P hS v]
    exact Integrable.of_bound ((Real.continuous_exp.measurable.comp
      (measurable_stepWeight b δ)).pow_const 2).aestronglyMeasurable (C ^ 2)
      (hbd_ae.mono fun _ h ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨hmem, (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg v))).mp ?_⟩
  rw [norm_sq_expStepWeightOp_apply, pvm_diag_proj_eq_restrict P hS v]
  have hle1 := integral_mono_ae (by rwa [← pvm_diag_proj_eq_restrict P hS v,
    ← mem_expStepWeightOp_domain_iff]) (integrable_const (C ^ 2)) hbd_ae
  rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ,
    ← P.norm_sq_proj_apply] at hle1
  exact hle1.trans (by rw [mul_pow, mul_comm (C ^ 2)]; gcongr; exact P.norm_proj_apply_le S hS v)

/-- Exact commutator decomposition for `[U, E_A([R, ∞))]` under finite propagation and
nonnegativity of `A`. -/
theorem comm_proj_Ici_eq {U : H →L[ℂ] H} {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    (hA_nn : A.IsNonnegative) {b : ℝ} (hprop : FinitelyPropagatesAt U A hA b)
    {R : ℝ} (hR : 0 < R) :
    U * (A.spectralPVM hA).proj (Set.Ici R) measurableSet_Ici -
        (A.spectralPVM hA).proj (Set.Ici R) measurableSet_Ici * U =
      (A.spectralPVM hA).proj (Set.Ico (max 0 (R - b)) R) measurableSet_Ico * U *
          (A.spectralPVM hA).proj (Set.Ico R (R + b)) measurableSet_Ico -
        (A.spectralPVM hA).proj (Set.Ico R (R + b)) measurableSet_Ico * U *
          (A.spectralPVM hA).proj (Set.Ico (max 0 (R - b)) R) measurableSet_Ico := by
  set P := A.spectralPVM hA; have hb : 0 < b := (finitelyPropagatesAt_iff.mp hprop).1
  let A₀ := P.proj (Set.Ico 0 (max 0 (R - b))) measurableSet_Ico
  let A₁ := P.proj (Set.Ico (max 0 (R - b)) R) measurableSet_Ico
  let B₀ := P.proj (Set.Ico R (R + b)) measurableSet_Ico
  let B₁ := P.proj (Set.Ici (R + b)) measurableSet_Ici
  have hsplitL : P.proj (Set.Ico 0 R) measurableSet_Ico = A₀ + A₁ := by
    rw [← P.proj_congr (Set.Ico_union_Ico_eq_Ico (le_max_left 0 (R - b))
        (max_lt hR (by linarith)).le) (measurableSet_Ico.union measurableSet_Ico) _]
    exact P.proj_union _ _ (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2)
  have hsplitR : P.proj (Set.Ici R) measurableSet_Ici = B₀ + B₁ := by
    rw [← P.proj_congr (Set.Ico_union_Ici_eq_Ici (a := R) (b := R + b) (by linarith))
        (measurableSet_Ico.union measurableSet_Ici) _]
    exact P.proj_union _ _ (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2 h1.2)
  have h1 : A₀ * U * P.proj (Set.Ici R) measurableSet_Ici = 0 :=
    proj_mul_op_proj_Ici_eq_zero_of_disjoint hprop measurableSet_Ico (Set.disjoint_left.mpr
      fun _ h1 h2 ↦ by
        rcases lt_max_iff.mp h1.2 with h | h <;> linarith [h1.1, Set.mem_Ici.mp h2])
  have h2 : A₁ * U * B₁ = 0 := proj_mul_op_proj_Ici_eq_zero_of_disjoint hprop measurableSet_Ico
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, Set.mem_Ici.mp h2])
  have h4 : B₀ * U * A₀ = 0 := by
    by_cases hRb : R - b ≤ 0; · simp [A₀, max_eq_left hRb]
    · exact proj_mul_op_proj_Ico_eq_zero_of_disjoint hprop measurableSet_Ico
        (lt_max_of_lt_right (not_le.mp hRb)) (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
          rw [Set.mem_Ico] at h1 h2; rw [max_eq_right (not_le.mp hRb).le] at h2; linarith)
  rw [show U * P.proj (Set.Ici R) measurableSet_Ici - P.proj (Set.Ici R) measurableSet_Ici * U =
      P.proj (Set.Ico 0 R) measurableSet_Ico * U * P.proj (Set.Ici R) measurableSet_Ici -
        P.proj (Set.Ici R) measurableSet_Ici * U * P.proj (Set.Ico 0 R) measurableSet_Ico by
    rw [proj_Ici_eq_one_sub_proj_Ico_zero hA_nn hR.le]; noncomm_ring]
  congr 1 <;> [rw [hsplitL, add_mul, add_mul, h1, zero_add, hsplitR, mul_add, h2, add_zero];
    rw [hsplitR, add_mul, add_mul, proj_Ici_mul_op_proj_Ico_eq_zero_of_le hprop hR le_rfl,
      add_zero, hsplitL, mul_add, h4, zero_add]]

/-- For every `ψ : H`, `[U, E_A([R, ∞))] ψ` belongs to `dom(e^{\Lambda(A)})`. -/
theorem comm_proj_Ici_mem_expStepWeightOp_domain {U : H →L[ℂ] H} {A : H →ₗ.[ℂ] H}
    {hA : IsSelfAdjoint A} (hA_nn : A.IsNonnegative) {b : ℝ}
    (hprop : FinitelyPropagatesAt U A hA b) (δ : ℝ) {R : ℝ} (hR : 0 < R) (ψ : H) :
    (U * (A.spectralPVM hA).proj (Set.Ici R) measurableSet_Ici -
      (A.spectralPVM hA).proj (Set.Ici R) measurableSet_Ici * U) ψ ∈
      (expStepWeightOp A hA b δ).domain := by
  have hb : 0 < b := (finitelyPropagatesAt_iff.mp hprop).1
  have hmem (S : Set ℝ) (hS : MeasurableSet S) (hbd : ∀ r ∈ S, 0 ≤ r ∧ r < R + b) (v : H) :
      (A.spectralPVM hA).proj S hS v ∈ (expStepWeightOp A hA b δ).domain :=
    (proj_mem_expStepWeightOp_domain_of_bdd (Real.exp_pos _).le hS (fun r hr ↦
      Real.exp_le_exp.mpr ((by
        simp only [stepWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd (hbd r hr).1 h), mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self δ) (by positivity) :
          stepWeight b δ r ≤ stepWeight b |δ| r).trans
        (stepWeight_le_ceilStep hb (abs_nonneg δ) (hbd r hr).1 (hbd r hr).2))) v).1
  rw [congrArg (· ψ) (comm_proj_Ici_eq hA_nn hprop hR)]
  exact Submodule.sub_mem _ (hmem _ measurableSet_Ico (fun _ hr ↦
    ⟨(le_max_left _ _).trans hr.1, hr.2.trans (by linarith)⟩) _)
    (hmem _ measurableSet_Ico (fun _ hr ↦ ⟨hR.le.trans hr.1, hr.2⟩) _)

/-- Quantitative bound `‖e^{\Lambda(A)} [U, E_A([R, ∞))] ψ‖ ≤
(e^{\delta \lceil R + b \rceil_b} + e^{\delta \lceil R \rceil_b}) ‖ψ‖`. -/
theorem expStepWeightOp_comm_proj_Ici_norm_le {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    (hA_nn : A.IsNonnegative) {b : ℝ} (hprop : FinitelyPropagatesAt U A hA b)
    {δ : ℝ} (hδ : 0 ≤ δ) {R : ℝ} (hR : 0 < R) (ψ : H) :
    ‖expStepWeightOp A hA b δ
        ⟨(U * (A.spectralPVM hA).proj (Set.Ici R) measurableSet_Ici -
          (A.spectralPVM hA).proj (Set.Ici R) measurableSet_Ici * U) ψ,
          comm_proj_Ici_mem_expStepWeightOp_domain hA_nn hprop δ hR ψ⟩‖ ≤
      (Real.exp (δ * ceilStep b (R + b)) + Real.exp (δ * ceilStep b R)) * ‖ψ‖ := by
  set P := A.spectralPVM hA; have hb : 0 < b := (finitelyPropagatesAt_iff.mp hprop).1
  let v₁ := U (P.proj (Set.Ico R (R + b)) measurableSet_Ico ψ)
  let v₂ := U (P.proj (Set.Ico (max 0 (R - b)) R) measurableSet_Ico ψ)
  obtain ⟨h1, hb1⟩ := proj_mem_expStepWeightOp_domain_of_bdd (A := A) (hA := hA) (b := b) (δ := δ)
    (S := Set.Ico (max 0 (R - b)) R) (Real.exp_pos _).le measurableSet_Ico (fun _ hr ↦
      Real.exp_le_exp.mpr (stepWeight_le_ceilStep hb hδ ((le_max_left _ _).trans hr.1) hr.2)) v₁
  obtain ⟨h2, hb2⟩ := proj_mem_expStepWeightOp_domain_of_bdd (A := A) (hA := hA) (b := b) (δ := δ)
    (S := Set.Ico R (R + b)) (Real.exp_pos _).le measurableSet_Ico
    (fun _ hr ↦ Real.exp_le_exp.mpr (stepWeight_le_ceilStep hb hδ (hR.le.trans hr.1) hr.2)) v₂
  rw [show (⟨_, comm_proj_Ici_mem_expStepWeightOp_domain hA_nn hprop δ hR ψ⟩ :
      (expStepWeightOp A hA b δ).domain) = ⟨P.proj _ measurableSet_Ico v₁, h1⟩ -
        ⟨P.proj _ measurableSet_Ico v₂, h2⟩ from Subtype.ext
      (congrArg (· ψ) (comm_proj_Ici_eq hA_nn hprop hR)), LinearPMap.map_sub]
  refine ((norm_sub_le _ _).trans (add_le_add hb1 hb2)).trans ?_
  rw [add_mul, add_comm (Real.exp (δ * ceilStep b (R + b)) * ‖ψ‖)]
  gcongr <;> exact (norm_apply_le_of_mem_unitary hU _).trans (P.norm_proj_apply_le _ _ ψ)

/-- Bounded linear operator `e^{\Lambda(A)} [U, E_A([R, ∞))] : H →L[ℂ] H`. -/
def expStepWeightOpCommCLM {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} (hA_nn : A.IsNonnegative) {b : ℝ}
    (hprop : FinitelyPropagatesAt U A hA b) {δ : ℝ} (hδ : 0 ≤ δ) {R : ℝ} (hR : 0 < R) :
    H →L[ℂ] H :=
  let T := U * (A.spectralPVM hA).proj (Set.Ici R) measurableSet_Ici -
    (A.spectralPVM hA).proj (Set.Ici R) measurableSet_Ici * U
  LinearMap.mkContinuous {
    toFun := fun ψ ↦ expStepWeightOp A hA b δ
      ⟨T ψ, comm_proj_Ici_mem_expStepWeightOp_domain hA_nn hprop δ hR ψ⟩
    map_add' := fun _ _ ↦ (congrArg (expStepWeightOp A hA b δ)
      (Subtype.ext (map_add T _ _))).trans (LinearPMap.map_add _ _ _)
    map_smul' := fun _ _ ↦ (congrArg (expStepWeightOp A hA b δ)
      (Subtype.ext (map_smul T _ _))).trans (LinearPMap.map_smul _ _ _) }
    (Real.exp (δ * ceilStep b (R + b)) + Real.exp (δ * ceilStep b R))
    (expStepWeightOp_comm_proj_Ici_norm_le hU hA_nn hprop hδ hR)

/-- Evaluation of `expStepWeightOpCommCLM`. -/
@[simp] theorem expStepWeightOpCommCLM_apply {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} (hA_nn : A.IsNonnegative) {b : ℝ}
    (hprop : FinitelyPropagatesAt U A hA b) {δ : ℝ} (hδ : 0 ≤ δ) {R : ℝ} (hR : 0 < R)
    (ψ : H) : expStepWeightOpCommCLM hU hA_nn hprop hδ hR ψ = expStepWeightOp A hA b δ
      ⟨(U * (A.spectralPVM hA).proj (Set.Ici R) measurableSet_Ici -
        (A.spectralPVM hA).proj (Set.Ici R) measurableSet_Ici * U) ψ,
        comm_proj_Ici_mem_expStepWeightOp_domain hA_nn hprop δ hR ψ⟩ := (rfl)

/-- Operator norm bound for `expStepWeightOpCommCLM`. -/
theorem norm_expStepWeightOpCommCLM_le {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} (hA_nn : A.IsNonnegative) {b : ℝ}
    (hprop : FinitelyPropagatesAt U A hA b) {δ : ℝ} (hδ : 0 ≤ δ) {R : ℝ} (hR : 0 < R) :
    ‖expStepWeightOpCommCLM hU hA_nn hprop hδ hR‖ ≤
      Real.exp (δ * ceilStep b (R + b)) + Real.exp (δ * ceilStep b R) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (expStepWeightOp_comm_proj_Ici_norm_le hU hA_nn hprop hδ hR)

/-- Uniform-in-`N` norm bound for `e^{\Lambda_N(A)} [U, E_A([R, ∞))] ψ`. -/
theorem norm_expCutoffOp_comm_proj_Ici_le {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A} (hA_nn : A.IsNonnegative) {b : ℝ}
    (hprop : FinitelyPropagatesAt U A hA b) {δ : ℝ} (hδ : 0 ≤ δ) {R : ℝ} (hR : 0 < R)
    (N : ℕ) (ψ : H) :
    ‖expCutoffOp A hA b δ N ((U * (A.spectralPVM hA).proj (Set.Ici R) measurableSet_Ici -
        (A.spectralPVM hA).proj (Set.Ici R) measurableSet_Ici * U) ψ)‖ ≤
      (Real.exp (δ * ceilStep b (R + b)) + Real.exp (δ * ceilStep b R)) * ‖ψ‖ :=
  (norm_expCutoffOp_apply_le_norm_expStepWeightOp (finitelyPropagatesAt_iff.mp hprop).1 hδ N
    ⟨_, comm_proj_Ici_mem_expStepWeightOp_domain hA_nn hprop δ hR ψ⟩).trans
    (expStepWeightOp_comm_proj_Ici_norm_le hU hA_nn hprop hδ hR ψ)

private lemma proj_biUnion_finset_eq_sum {P : ProjValMeasure ℝ H} {f : ℕ → Set ℝ}
    (hf : ∀ n, MeasurableSet (f n)) (hdisj : Pairwise (Disjoint on f)) (F : Finset ℕ) :
    P.proj (⋃ n ∈ F, f n) (Finset.measurableSet_biUnion F fun n _ ↦ hf n) =
      ∑ n ∈ F, P.proj (f n) (hf n) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hms := Finset.measurableSet_biUnion s fun n _ ↦ hf n
    rw [P.proj_congr (Finset.set_biUnion_insert a s f) _ ((hf a).union hms), P.proj_union (hf a)
      hms (Set.disjoint_iUnion₂_right.mpr fun _ hn ↦ hdisj (fun h ↦ has (h ▸ hn))), ih,
      Finset.sum_insert has]

private lemma proj_stepBin_mul_op_proj_stepBin_eq_zero {U : H →L[ℂ] H} {A : H →ₗ.[ℂ] H}
    {hA : IsSelfAdjoint A} {b : ℝ} (hprop : FinitelyPropagatesAt U A hA b)
    {k m : ℕ} (hfar : k + 1 < m ∨ m + 1 < k) :
    (A.spectralPVM hA).proj (stepBin b k) (measurableSet_stepBin b k) * U *
      (A.spectralPVM hA).proj (stepBin b m) (measurableSet_stepBin b m) = 0 := by
  have hb : 0 < b := (finitelyPropagatesAt_iff.mp hprop).1
  refine proj_mul_op_proj_Ico_eq_zero_of_disjoint hprop (measurableSet_stepBin b k)
    (by linarith) (Set.disjoint_left.mpr fun r hrk hrm ↦ ?_)
  rw [mem_stepBin_iff] at hrk; rw [Set.mem_Ico] at hrm; rcases hfar with hkm | hmk <;>
    [nlinarith [show (k : ℝ) + 2 ≤ m by exact_mod_cast hkm];
     nlinarith [show (m : ℝ) + 2 ≤ k by exact_mod_cast hmk]]

private lemma norm_sum_proj_op_proj_le_one {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {b : ℝ} (hb : 0 < b)
    (F : Finset ℕ) (g : ℕ → ℕ) (hg : Set.InjOn g F) :
    ‖∑ m ∈ F, (A.spectralPVM hA).proj (stepBin b (g m)) (measurableSet_stepBin b (g m)) * U *
        (A.spectralPVM hA).proj (stepBin b m) (measurableSet_stepBin b m)‖ ≤ 1 := by
  set P := A.spectralPVM hA
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_; rw [one_mul]
  let P_m := fun n ↦ P.proj (stepBin b n) (measurableSet_stepBin b n)
  let v : ℕ → H := fun m ↦ P_m (g m) (U (P_m m ψ))
  have hv_orth {m n} (hm : m ∈ F) (hn : n ∈ F) (hne : m ≠ n) : ⟪v m, v n⟫_ℂ = 0 := by
    rw [show ⟪v m, v n⟫_ℂ = ⟪U (P_m m ψ), P_m (g m) (v n)⟫_ℂ from
      (P.isSelfAdjoint_proj _ _).isSymmetric _ _]; dsimp only [v, P_m]
    rw [← mul_apply_eq_comp (P.proj _ _) (P.proj _ _), P.proj_mul_eq_zero_of_disjoint _ _
      (disjoint_stepBin hb fun h ↦ hne (hg hm hn h)), zero_apply, inner_zero_right]
  have hsum_sq : ‖∑ m ∈ F, v m‖ ^ 2 = ∑ m ∈ F, ‖v m‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]; simp_rw [inner_sum]
    rw [Finset.sum_congr rfl fun m hm ↦ Finset.sum_eq_single m (fun n hn hne ↦
      hv_orth hm hn hne.symm) (absurd hm), RCLike.re_to_complex, Complex.re_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hproj_sum : ∑ m ∈ F, ‖P_m m ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    have hdiag_univ : (P.diag ψ Set.univ).toReal = ‖ψ‖ ^ 2 := by
      rw [← P.norm_sq_proj_apply Set.univ MeasurableSet.univ ψ,
        P.proj_congr Set.compl_empty.symm MeasurableSet.univ MeasurableSet.empty.compl,
        P.proj_compl ∅ MeasurableSet.empty]
      simp
    simp_rw [P_m, P.norm_sq_proj_apply]
    rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top (P.diag ψ) _, ← measure_biUnion_finset
      (fun _ _ _ _ hmn ↦ disjoint_stepBin hb hmn) fun m _ ↦ measurableSet_stepBin b m,
      ← hdiag_univ]
    exact ENNReal.toReal_mono (measure_ne_top (P.diag ψ) _) (measure_mono (Set.subset_univ _))
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [show (∑ m ∈ F, P_m (g m) * U * P_m m) ψ = ∑ m ∈ F, v m from by
    rw [FunLike.coe_sum, Finset.sum_apply]; rfl, hsum_sq]
  exact (Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ (norm_nonneg _)
    ((P.norm_proj_apply_le _ _ _).trans (norm_apply_le_of_mem_unitary hU _)) 2).trans hproj_sum

/-- Exact algebraic formula for `[U, e^{\Lambda_N(A)}] e^{-\Lambda_N(A)}`. -/
theorem comm_expCutoffOp_mul_expNegCutoffOp_eq {U : H →L[ℂ] H} {A : H →ₗ.[ℂ] H}
    {hA : IsSelfAdjoint A} (hA_nn : A.IsNonnegative) {b : ℝ}
    (hprop : FinitelyPropagatesAt U A hA b) (δ : ℝ) (N : ℕ) :
    (U * expCutoffOp A hA b δ N - expCutoffOp A hA b δ N * U) * expNegCutoffOp A hA b δ N =
      (1 - Real.exp (-(δ * b))) • (∑ m ∈ Finset.Icc 2 N,
          (A.spectralPVM hA).proj (stepBin b (m - 1)) (measurableSet_stepBin b (m - 1)) * U *
            (A.spectralPVM hA).proj (stepBin b m) (measurableSet_stepBin b m)) -
        (Real.exp (δ * b) - 1) • (∑ m ∈ Finset.Icc 1 (N - 1),
          (A.spectralPVM hA).proj (stepBin b (m + 1)) (measurableSet_stepBin b (m + 1)) * U *
            (A.spectralPVM hA).proj (stepBin b m) (measurableSet_stepBin b m)) := by
  set P := A.spectralPVM hA; have hb : 0 < b := (finitelyPropagatesAt_iff.mp hprop).1
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hz (r : ℝ) : stepWeightCutoff b δ 0 r = 0 := by
      rw [stepWeightCutoff_def]; split_ifs with _ hN <;> [rfl; (simp at hN; linarith); simp]
    simp [expCutoffOp_def, expNegCutoffOp_def, show expCutoffSymbol b δ 0 = 1 by ext; simp [hz],
      show expNegCutoffSymbol b δ 0 = 1 by ext; simp [hz]]
  let P_m := fun m ↦ P.proj (stepBin b m) (measurableSet_stepBin b m)
  let Q_N := P.proj (Set.Ici ((N : ℝ) * b)) measurableSet_Ici
  have hdecomp : (∑ m ∈ Finset.Icc 1 N, P_m m) + Q_N = 1 := by
    rw [show Q_N = 1 - P.proj (Set.Ico 0 ((N : ℝ) * b)) measurableSet_Ico from
        proj_Ici_eq_one_sub_proj_Ico_zero hA_nn (mul_nonneg (Nat.cast_nonneg N) hb.le),
      P.proj_congr (Ico_zero_mul_eq_biUnion_stepBin hb N) measurableSet_Ico
        (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_stepBin b _),
      proj_biUnion_finset_eq_sum (measurableSet_stepBin b) (disjoint_stepBin hb) _]
    dsimp only [P_m]; abel
  let T := (U * expCutoffOp A hA b δ N - expCutoffOp A hA b δ N * U) * expNegCutoffOp A hA b δ N
  have hsw {B₁ B₂ : Set ℝ} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) {a c : ℝ}
      (ha : ∀ r ∈ B₁, stepWeightCutoff b δ N r = a)
      (hc : ∀ r ∈ B₂, stepWeightCutoff b δ N r = c) : P.proj B₁ hB₁ * T * P.proj B₂ hB₂ =
        (1 - Real.exp (a + -c)) • (P.proj B₁ hB₁ * U * P.proj B₂ hB₂) := by
    rw [show T = U - expCutoffOp A hA b δ N * U * expNegCutoffOp A hA b δ N by
        dsimp only [T]; rw [sub_mul, mul_assoc U _, expCutoffOp_mul_expNegCutoffOp, mul_one],
      mul_sub, sub_mul, show P.proj B₁ hB₁ * (expCutoffOp A hA b δ N * U *
        expNegCutoffOp A hA b δ N) * P.proj B₂ hB₂ = (P.proj B₁ hB₁ * expCutoffOp A hA b δ N) *
        U * (expNegCutoffOp A hA b δ N * P.proj B₂ hB₂) by simp [mul_assoc],
      proj_mul_expCutoffOp_of_const A hA b δ N hB₁ ha,
      expNegCutoffOp_mul_proj_of_const A hA b δ N hB₂ hc]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (Real.exp (-c))]
    rw [← Real.exp_add, sub_smul, one_smul]
  have hQP : ∀ m ∈ Finset.Icc 1 N, Q_N * T * P_m m = 0 := fun m hm ↦ by
    have hm' := Finset.mem_Icc.mp hm
    rw [hsw measurableSet_Ici (measurableSet_stepBin b m)
      (fun _ ↦ stepWeightCutoff_eq_on_Ici hb N)
      (fun _ ↦ stepWeightCutoff_eq_on_stepBin hb hm'.1 hm'.2)]
    by_cases hmN : m = N; · subst hmN; simp
    · rw [show P.proj (Set.Ici ((N : ℝ) * b)) measurableSet_Ici * U * P.proj (stepBin b m)
          (measurableSet_stepBin b m) = 0 from proj_Ici_mul_op_proj_Ico_eq_zero_of_le hprop
        (R₁ := ((m : ℝ) - 1) * b) (R₂ := (m : ℝ) * b) (R₃ := (N : ℝ) * b) (by linarith)
        (by nlinarith [show (m : ℝ) + 1 ≤ N by exact_mod_cast lt_of_le_of_ne hm'.2 hmN]),
        smul_zero]
  have hPQ : ∀ k ∈ Finset.Icc 1 N, P_m k * T * Q_N = 0 := fun k hk ↦ by
    have hk' := Finset.mem_Icc.mp hk
    rw [hsw (measurableSet_stepBin b k) measurableSet_Ici
      (fun _ ↦ stepWeightCutoff_eq_on_stepBin hb hk'.1 hk'.2)
      (fun _ ↦ stepWeightCutoff_eq_on_Ici hb N)]
    by_cases hkN : k = N; · subst hkN; simp
    · rw [proj_mul_op_proj_Ici_eq_zero_of_disjoint hprop (measurableSet_stepBin b k)
        (R := (N : ℝ) * b) (Set.disjoint_left.mpr fun r hrk hrQ ↦ by
          rw [mem_stepBin_iff] at hrk; rw [Set.mem_Ici] at hrQ
          nlinarith [show (k : ℝ) + 1 ≤ N by exact_mod_cast lt_of_le_of_ne hk'.2 hkN]),
        smul_zero]
  have hPP {k m : ℕ} (hk : k ∈ Finset.Icc 1 N) (hm : m ∈ Finset.Icc 1 N) : P_m k * T * P_m m =
      (1 - Real.exp (δ * k * b + -(δ * m * b))) • (P_m k * U * P_m m) :=
    let hk' := Finset.mem_Icc.mp hk; let hm' := Finset.mem_Icc.mp hm
    hsw (measurableSet_stepBin b k) (measurableSet_stepBin b m)
      (fun _ ↦ stepWeightCutoff_eq_on_stepBin hb hk'.1 hk'.2)
      (fun _ ↦ stepWeightCutoff_eq_on_stepBin hb hm'.1 hm'.2)
  have hT_expand : T = ∑ k ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, P_m k * T * P_m m := by
    have h := congrArg (fun M ↦ M * T * M) hdecomp.symm; rw [one_mul, mul_one] at h
    conv_lhs => rw [h, add_mul, Finset.sum_mul, mul_add, add_mul, add_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_eq_zero hPQ, Finset.sum_eq_zero hQP,
      hsw measurableSet_Ici measurableSet_Ici (fun _ ↦ stepWeightCutoff_eq_on_Ici hb N)
        (fun _ ↦ stepWeightCutoff_eq_on_Ici hb N)]; simp
  have hcol (m : ℕ) (hm : m ∈ Finset.Icc 1 N) : (∑ k ∈ Finset.Icc 1 N, P_m k * T * P_m m) =
      (if 2 ≤ m then (1 - Real.exp (-(δ * b))) • (P_m (m - 1) * U * P_m m) else 0) +
        (if m ≤ N - 1 then (-(Real.exp (δ * b) - 1)) • (P_m (m + 1) * U * P_m m) else 0) := by
    have hm' := Finset.mem_Icc.mp hm
    have hi1 : m - 1 ∈ Finset.Icc 1 N ↔ 2 ≤ m := by simp only [Finset.mem_Icc]; omega
    have hi2 : m + 1 ∈ Finset.Icc 1 N ↔ m ≤ N - 1 := by simp only [Finset.mem_Icc]; omega
    rw [Finset.sum_congr rfl (fun k hk ↦ show P_m k * T * P_m m =
        (if k = m - 1 then P_m (m - 1) * T * P_m m else 0) +
          (if k = m + 1 then P_m (m + 1) * T * P_m m else 0) from by
        by_cases hk1 : k = m - 1; · subst hk1; simp [show m - 1 ≠ m + 1 by omega]
        · by_cases hk2 : k = m + 1; · subst hk2; simp [show m + 1 ≠ m - 1 by omega]
          · simp only [hk1, hk2, ↓reduceIte, add_zero]; rw [hPP hk hm]
            by_cases hkm : k = m; · subst hkm; simp
            · rw [proj_stepBin_mul_op_proj_stepBin_eq_zero hprop (by omega), smul_zero]),
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      if_congr hi1 rfl rfl, if_congr hi2 rfl rfl]
    congr 1 <;> split_ifs with h <;> try rfl
    · rw [hPP (hi1.mpr h) hm, Nat.cast_sub (by omega), Nat.cast_one]; congr 1; ring_nf
    · rw [hPP (hi2.mpr h) hm, show δ * ((m + 1 : ℕ) : ℝ) * b + -(δ * m * b) = δ * b by
        push_cast; ring, show 1 - Real.exp (δ * b) = -(Real.exp (δ * b) - 1) by ring]
  have hp (F : Finset ℕ) (P0 : ℕ → Prop) [DecidablePred P0] (c : ℝ) (f : ℕ → H →L[ℂ] H)
      (hF : ∀ m, (m ∈ Finset.Icc 1 N ∧ P0 m) ↔ m ∈ F) :
      (∑ m ∈ Finset.Icc 1 N, if P0 m then c • f m else 0) = c • ∑ m ∈ F, f m := by
    rw [Finset.smul_sum, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext m; simp only [Finset.mem_filter]; exact hF m) fun _ _ ↦ rfl
  change T = _; rw [hT_expand, Finset.sum_comm, Finset.sum_congr rfl hcol, Finset.sum_add_distrib,
    hp (Finset.Icc 2 N) (2 ≤ ·) _ _ (fun m ↦ by simp only [Finset.mem_Icc]; omega),
    hp (Finset.Icc 1 (N - 1)) (· ≤ N - 1) _ _ (fun m ↦ by simp only [Finset.mem_Icc]; omega),
    neg_smul, ← sub_eq_add_neg]

/-- Uniform-in-`N` bound `‖[U, e^{\Lambda_N(A)}] e^{-\Lambda_N(A)}‖ ≤ 2 \sinh(\delta b)`
for `0 ≤ δ` and unitary `U`. -/
theorem norm_comm_expCutoffOp_mul_expNegCutoffOp_le {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    (hA_nn : A.IsNonnegative) {b : ℝ} (hprop : FinitelyPropagatesAt U A hA b)
    {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) :
    ‖(U * expCutoffOp A hA b δ N - expCutoffOp A hA b δ N * U) *
        expNegCutoffOp A hA b δ N‖ ≤ 2 * Real.sinh (δ * b) := by
  have hb : 0 < b := (finitelyPropagatesAt_iff.mp hprop).1
  rw [comm_expCutoffOp_mul_expNegCutoffOp_eq hA_nn hprop δ N]; let P := A.spectralPVM hA
  have hS1 : ‖∑ m ∈ Finset.Icc 2 N, P.proj (stepBin b (m - 1)) (measurableSet_stepBin b _) * U *
      P.proj (stepBin b m) (measurableSet_stepBin b _)‖ ≤ 1 :=
    norm_sum_proj_op_proj_le_one hU hA hb _ (· - 1) fun _ hm₁ _ hm₂ h ↦ by
      simp only [Finset.coe_Icc, Set.mem_Icc] at hm₁ hm₂; dsimp at h; omega
  have hS2 : ‖∑ m ∈ Finset.Icc 1 (N - 1), P.proj (stepBin b (m + 1)) (measurableSet_stepBin b _) *
      U * P.proj (stepBin b m) (measurableSet_stepBin b _)‖ ≤ 1 :=
    norm_sum_proj_op_proj_le_one hU hA hb _ (· + 1) fun _ _ _ _ h ↦ by dsimp at h; omega
  have ha : 0 ≤ 1 - Real.exp (-(δ * b)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hδ hb.le)))
  have hc : 0 ≤ Real.exp (δ * b) - 1 := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hδ hb.le))
  calc ‖(1 - Real.exp (-(δ * b))) • _ - (Real.exp (δ * b) - 1) • _‖
      ≤ (1 - Real.exp (-(δ * b))) * 1 + (Real.exp (δ * b) - 1) * 1 := (norm_sub_le _ _).trans
        (by simpa [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc] using
          add_le_add (mul_le_mul_of_nonneg_left hS1 ha) (mul_le_mul_of_nonneg_left hS2 hc))
    _ = 2 * Real.sinh (δ * b) := by rw [mul_one, mul_one, Real.sinh_eq]; ring

end HilbertSpaceOps

end Papers.arxiv_2403_04214

end
