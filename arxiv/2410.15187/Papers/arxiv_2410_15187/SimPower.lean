module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v2), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2410_15187.SimInnovations

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Section 5.3 Squared Hermite and Section 5.5 Quadratic MA(1) Models (`arXiv:2410.15187v2`)

Formalizes the nonlinear simulation processes from Sections 5.3 and 5.5 of `arXiv:2410.15187v2`
under standard Lean axioms:
- **Section 5.3 (`Squared Hermite`)**: `ma1Filter`, `sqHermiteProcess`, exact mean `4 / 5 ≠ 0`,
  and exact lag-0 variance `6708 / 25` vs. the Gaussian-Hermite formula (`bj-template.tex:1913`).
- **Section 5.5 (`Quadratic MA(1)` `\eqref{eq:quad-proc}`)**: `quadMA1Process`, moment
  stationarity, zero-mean property, null bispectrum at `θ = 0`, Assumption `A[3]`, and
  nonvanishing `γ_2(0, 1) = 2 θ` for `θ ≠ 0`.
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology
open TauCeti.Probability

/-! ### 1. Section 5.3: Squared Hermite Process -/
section SquaredHermite

/-- First-order moving-average filter `ψ_0 = 1`, `ψ_1 = a`, and `ψ_j = 0` for `j ∉ {0, 1}`. -/
def ma1Filter (a : ℝ) (j : ℤ) : ℝ := if j = 0 then 1 else if j = 1 then a else 0
theorem ma1Filter_def (a : ℝ) :
    ma1Filter a = fun j : ℤ ↦ if j = 0 then 1 else if j = 1 then a else 0 := rfl
theorem ma1Filter_apply (a : ℝ) (j : ℤ) :
    ma1Filter a j = if j = 0 then 1 else if j = 1 then a else 0 := rfl

theorem summable_int_pow_mul_abs_ma1Filter (a : ℝ) (r : ℕ) :
    Summable fun j : ℤ ↦ |(j : ℝ)| ^ r * |ma1Filter a j| :=
  summable_of_ne_finset_zero (s := {0, 1}) fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [ma1Filter_apply, hj.1, hj.2]

theorem summable_abs_ma1Filter (a : ℝ) : Summable fun j : ℤ ↦ |ma1Filter a j| := by
  simpa using summable_int_pow_mul_abs_ma1Filter a 0

theorem twoSidedLinearProcess_ma1Filter {Ω : Type*} (a : ℝ) (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    twoSidedLinearProcess (ma1Filter a) ε t ω = ε t ω + a * ε (t - 1) ω := by
  rw [twoSidedLinearProcess_apply, tsum_eq_sum (s := {0, 1})]
  · rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]; simp [ma1Filter_apply]
  · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [ma1Filter_apply, hj.1, hj.2]

theorem filterTransferFun_ma1Filter (a ξ : ℝ) :
    filterTransferFun (ma1Filter a) ξ = 1 + (a : ℂ) * cexp (-I * (ξ : ℂ)) := by
  rw [filterTransferFun_def, tsum_eq_sum (s := {0, 1})]
  · rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]; simp [ma1Filter_apply]
  · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [ma1Filter_apply, hj.1, hj.2]

theorem filterTransferFun_ma1Filter_ne_zero {a : ℝ} (ha : |a| < 1) (ξ : ℝ) :
    filterTransferFun (ma1Filter a) ξ ≠ 0 := by
  intro h; rw [filterTransferFun_ma1Filter, add_eq_zero_iff_eq_neg] at h
  have hn := congrArg norm h
  rw [norm_one, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show -I * (ξ : ℂ) = ((-ξ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one] at hn
  linarith

/-- Squared Hermite process `X_t = J₁ Z_t + J₂ (Z_t^2 - 1)` of Section 5.3. -/
noncomputable def sqHermiteProcess {Ω : Type*} (J₁ J₂ : ℝ) (Z : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  J₁ * Z t ω + J₂ * (Z t ω) ^ 2 - J₂
theorem sqHermiteProcess_def {Ω : Type*} (J₁ J₂ : ℝ) (Z : ℤ → Ω → ℝ) :
    sqHermiteProcess J₁ J₂ Z = fun t ω ↦ J₁ * Z t ω + J₂ * (Z t ω) ^ 2 - J₂ := rfl
theorem sqHermiteProcess_apply {Ω : Type*} (J₁ J₂ : ℝ) (Z : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    sqHermiteProcess J₁ J₂ Z t ω = J₁ * Z t ω + J₂ * (Z t ω) ^ 2 - J₂ := rfl

private lemma integrable_pow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} {k : ℕ} (hf : MemLp f (k : ℝ≥0∞) P) :
    Integrable (fun ω ↦ f ω ^ k) P :=
  hf.integrable_norm_pow'.mono' (hf.aestronglyMeasurable.pow k)
    (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs])

private lemma integral_add_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ f₃ : Ω → ℝ} (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P) :
    ∫ ω, (f₁ ω + f₂ ω - f₃ ω) ∂P = (∫ ω, f₁ ω ∂P) + (∫ ω, f₂ ω ∂P) - (∫ ω, f₃ ω ∂P) := by
  have h12 : Integrable (fun ω ↦ f₁ ω + f₂ ω) P := h₁.add h₂
  exact (integral_sub h12 h₃).trans (by rw [integral_add h₁ h₂])

private lemma integral_add3_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ f₃ f₄ : Ω → ℝ} (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P)
    (h₃ : Integrable f₃ P) (h₄ : Integrable f₄ P) :
    ∫ ω, (f₁ ω + f₂ ω + f₃ ω - f₄ ω) ∂P =
      (∫ ω, f₁ ω ∂P) + (∫ ω, f₂ ω ∂P) + (∫ ω, f₃ ω ∂P) - (∫ ω, f₄ ω ∂P) := by
  have h12 : Integrable (fun ω ↦ f₁ ω + f₂ ω) P := h₁.add h₂
  have h123 : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω) P := h12.add h₃
  exact (integral_sub h123 h₄).trans (by rw [integral_add h12 h₃, integral_add h₁ h₂])

private lemma integral_add4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ f₃ f₄ : Ω → ℝ} (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P)
    (h₃ : Integrable f₃ P) (h₄ : Integrable f₄ P) :
    ∫ ω, (f₁ ω + f₂ ω + f₃ ω + f₄ ω) ∂P =
      (∫ ω, f₁ ω ∂P) + (∫ ω, f₂ ω ∂P) + (∫ ω, f₃ ω ∂P) + (∫ ω, f₄ ω ∂P) := by
  have h12 : Integrable (fun ω ↦ f₁ ω + f₂ ω) P := h₁.add h₂
  have h123 : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω) P := h12.add h₃
  rw [integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

private lemma memLp_sq_of_memLp_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {r : ℕ} (hf : MemLp f ((2 * r : ℕ) : ℝ≥0∞) P) :
    MemLp (fun ω ↦ f ω ^ 2) (r : ℝ≥0∞) P := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [Nat.cast_zero]
    exact memLp_zero_iff_aestronglyMeasurable.mpr (hf.aestronglyMeasurable.pow 2)
  · have hf' : MemLp f (2 * (r : ℝ≥0∞)) P := by simpa [Nat.cast_mul] using hf
    simpa only [sq] using hf'.fun_mul hf' (hpqr := ⟨by
      rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← two_mul,
        ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩)

private lemma isMomentStationaryUpTo_lag1_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    {F : ℝ × ℝ → ℝ} (hF : Measurable F) {r : ℕ}
    (hLp : ∀ t : ℤ, MemLp (fun ω ↦ F (ε t ω, ε (t - 1) ω)) (r : ℝ≥0∞) P) :
    IsMomentStationaryUpTo r (fun t ω ↦ F (ε t ω, ε (t - 1) ω)) P := by
  rw [isMomentStationaryUpTo_iff]
  refine ⟨hLp, fun m _ _ h t ↦ ?_⟩
  let S : Finset ℤ := Finset.univ.biUnion fun j : Fin m ↦ {h j, h j - 1}
  let u₁ : Fin m → S := fun j ↦ ⟨h j, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp⟩⟩
  let u₂ : Fin m → S := fun j ↦
    ⟨h j - 1, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp⟩⟩
  have hmeas : ∀ s : ℤ, AEMeasurable (ε s) P := fun s ↦ (hε.identDistrib s).aemeasurable_fst
  have hind0 : iIndepFun (fun u : S ↦ ε u.1) P := hε.iIndepFun.precomp Subtype.val_injective
  have hindt : iIndepFun (fun u : S ↦ ε (t + u.1)) P :=
    hε.iIndepFun.precomp ((add_right_injective t).comp Subtype.val_injective)
  have hmap_eq :
      P.map (fun ω (u : S) ↦ ε (t + u.1) ω) = P.map (fun ω (u : S) ↦ ε u.1 ω) := by
    rw [iIndepFun.map_fun_eq_pi_map (fun u : S ↦ hmeas (t + u.1)) hindt,
      iIndepFun.map_fun_eq_pi_map (fun u : S ↦ hmeas u.1) hind0]
    congr 1; funext u
    exact (hε.identDistrib (t + u.1)).map_eq.trans (hε.identDistrib u.1).map_eq.symm
  let Φ : (S → ℝ) → ℝ := fun x ↦ ∏ j : Fin m, F (x (u₁ j), x (u₂ j))
  have hΦ : Measurable Φ := Finset.measurable_prod _ fun j _ ↦
    hF.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have heqt : (fun ω ↦ ∏ j : Fin m, F (ε (t + h j) ω, ε (t + h j - 1) ω)) =
      fun ω ↦ Φ (fun u : S ↦ ε (t + u.1) ω) := by
    ext ω; dsimp only [Φ, u₁, u₂]; exact Finset.prod_congr rfl fun j _ ↦ by rw [add_sub_assoc]
  rw [heqt, ← integral_map (.of_eval fun u ↦ hmeas (t + u.1)) hΦ.aestronglyMeasurable,
    ← integral_map (.of_eval fun u ↦ hmeas u.1) hΦ.aestronglyMeasurable, hmap_eq]

/-- Moment stationarity up to any order `r` for `sqHermiteProcess J₁ J₂ Z` driven by
`Z = twoSidedLinearProcess (ma1Filter a) ε`. -/
theorem isMomentStationaryUpTo_sqHermiteProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (J₁ J₂ a : ℝ) {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (r : ℕ) (hεLp : MemLp (ε 0) ((2 * r : ℕ) : ℝ≥0∞) P) :
    IsMomentStationaryUpTo r
      (sqHermiteProcess J₁ J₂ (twoSidedLinearProcess (ma1Filter a) ε)) P := by
  let F : ℝ × ℝ → ℝ := fun p ↦ J₁ * (p.1 + a * p.2) + J₂ * (p.1 + a * p.2) ^ 2 - J₂
  have hF : Measurable F := by dsimp only [F]; fun_prop
  have heq : sqHermiteProcess J₁ J₂ (twoSidedLinearProcess (ma1Filter a) ε) =
      fun t ω ↦ F (ε t ω, ε (t - 1) ω) := by
    ext t ω; dsimp only [F]; rw [sqHermiteProcess_apply, twoSidedLinearProcess_ma1Filter]
  rw [heq]
  refine isMomentStationaryUpTo_lag1_comp hε hF fun t ↦ ?_
  have h1 : MemLp (ε t) ((2 * r : ℕ) : ℝ≥0∞) P := (hε.identDistrib t).symm.memLp_snd hεLp
  have h2 : MemLp (ε (t - 1)) ((2 * r : ℕ) : ℝ≥0∞) P :=
    (hε.identDistrib (t - 1)).symm.memLp_snd hεLp
  have hZ2 : MemLp (fun ω ↦ ε t ω + a * ε (t - 1) ω) ((2 * r : ℕ) : ℝ≥0∞) P :=
    h1.add (h2.const_mul a)
  have hZr : MemLp (fun ω ↦ ε t ω + a * ε (t - 1) ω) (r : ℝ≥0∞) P :=
    hZ2.mono_exponent (by exact_mod_cast (by omega : r ≤ 2 * r))
  dsimp only [F]
  exact ((hZr.const_mul J₁).add ((memLp_sq_of_memLp_two_mul hZ2).const_mul J₂)).sub
    (memLp_const J₂)

private lemma integral_pow_iid_of_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) {μ : Measure ℝ}
    (hlaw : IdentDistrib (ε 0) id P μ) (s : ℤ) (k : ℕ) :
    ∫ ω, (ε s ω) ^ k ∂P = ∫ x, x ^ k ∂μ := by
  have hmap : P.map (ε s) = μ := by
    simpa [Measure.map_id] using (hε.identDistrib s).map_eq.trans hlaw.map_eq
  have hint := integral_map (hε.identDistrib s).aemeasurable_fst
    (measurable_id.pow_const k).aestronglyMeasurable
  rw [hmap] at hint; exact hint.symm

/-- Exact lag-0 autocovariance `c(0) = 29 / 25 = 1.16 ≠ 1` of the MA(1) driver `Z_t`
in Section 5.3. -/
theorem autocovariance_ma1_expCentered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hlaw : IdentDistrib (ε 0) id P expCenteredMeasure) :
    autocovariance (twoSidedLinearProcess (ma1Filter (2 / 5)) ε) P 0 = 29 / 25 ∧
      autocovariance (twoSidedLinearProcess (ma1Filter (2 / 5)) ε) P 0 ≠ 1 := by
  have hlp : MemLp (ε 0) ((1 + 1 : ℕ) : ℝ≥0∞) P :=
    hlaw.symm.memLp_snd (memLp_id_expCenteredMeasure 2)
  let h1 : Fin 1 → ℤ := 0
  have heq : autocovariance (twoSidedLinearProcess (ma1Filter (2 / 5)) ε) P 0 =
      autocumulant (twoSidedLinearProcess (ma1Filter (2 / 5)) ε) P h1 :=
    (autocumulant_one_eq_autocovariance
      (X := twoSidedLinearProcess (ma1Filter (2 / 5)) ε)
      (fun t ↦ memLp_twoSidedLinearProcess (by norm_num) hε hlp (summable_abs_ma1Filter _) t)
      h1).symm
  rw [heq, autocumulant_twoSidedLinearProcess hε hlp (summable_abs_ma1Filter _) h1,
    diagCumulant_eq_of_identDistrib hlaw 2, diagCumulant_two_id_expCenteredMeasure, one_mul,
    tsum_eq_sum (s := {0, 1})]
  · rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]; simp [ma1Filter_apply, h1]; norm_num
  · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    simp [ma1Filter_apply, hu.1, hu.2]

private lemma integral_pow_ma1_expCentered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hlaw : IdentDistrib (ε 0) id P expCenteredMeasure) :
    let Z := twoSidedLinearProcess (ma1Filter (2 / 5)) ε
    (∫ ω, Z 0 ω ∂P = 0) ∧ (∫ ω, (Z 0 ω) ^ 2 ∂P = 29 / 25) ∧
      (∫ ω, (Z 0 ω) ^ 3 ∂P = 266 / 125) ∧ (∫ ω, (Z 0 ω) ^ 4 ∂P = 6369 / 625) := by
  have hind : IndepFun (ε 0) (ε (-1)) P := hε.iIndepFun.indepFun (by decide : (0 : ℤ) ≠ -1)
  have hm0 : AEMeasurable (ε 0) P := (hε.identDistrib 0).aemeasurable_fst
  have hm1 : AEMeasurable (ε (-1)) P := (hε.identDistrib (-1)).aemeasurable_fst
  have hint_k (s : ℤ) (k : ℕ) : Integrable (fun ω ↦ (ε s ω) ^ k) P :=
    integrable_pow_of_memLp (((hε.identDistrib s).trans hlaw).symm.memLp_snd
      (memLp_id_expCenteredMeasure k))
  have hgen (n : ℕ) : ∫ ω, (twoSidedLinearProcess (ma1Filter (2 / 5)) ε 0 ω) ^ n ∂P =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (2 / 5 : ℝ) ^ (n - k) *
        (∫ x, x ^ k ∂expCenteredMeasure) * (∫ x, x ^ (n - k) ∂expCenteredMeasure) := by
    have hint_prod (k : ℕ) :
        Integrable (fun ω ↦ ((n.choose k : ℝ) * (2 / 5 : ℝ) ^ (n - k)) *
          ((ε 0 ω) ^ k * (ε (-1) ω) ^ (n - k))) P :=
      Integrable.const_mul ((hind.comp (measurable_id.pow_const k)
        (measurable_id.pow_const (n - k))).integrable_mul (hint_k 0 k) (hint_k (-1) (n - k))) _
    have hfun : (fun ω ↦ (twoSidedLinearProcess (ma1Filter (2 / 5)) ε 0 ω) ^ n) =
        fun ω ↦ ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (2 / 5 : ℝ) ^ (n - k)) * ((ε 0 ω) ^ k * (ε (-1) ω) ^ (n - k)) := by
      ext ω; rw [twoSidedLinearProcess_ma1Filter, add_pow]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [zero_sub, mul_pow]; ring
    rw [hfun, integral_finsetSum _ fun k _ ↦ hint_prod k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, hind.integral_fun_comp_mul_comp (f := fun x : ℝ ↦ x ^ k)
        (g := fun x : ℝ ↦ x ^ (n - k)) hm0 hm1
        (by fun_prop : Measurable fun x : ℝ ↦ x ^ k).aestronglyMeasurable
        (by fun_prop : Measurable fun x : ℝ ↦ x ^ (n - k)).aestronglyMeasurable,
      integral_pow_iid_of_identDistrib hε hlaw 0 k,
      integral_pow_iid_of_identDistrib hε hlaw (-1) (n - k)]
    ring
  have h0 : ∫ x, x ^ 0 ∂expCenteredMeasure = 1 := by
    have : IsProbabilityMeasure expCenteredMeasure := isProbabilityMeasure_expCenteredMeasure; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show ∫ ω, twoSidedLinearProcess (ma1Filter (2 / 5)) ε 0 ω ∂P =
        ∫ ω, (twoSidedLinearProcess (ma1Filter (2 / 5)) ε 0 ω) ^ 1 ∂P by simp only [pow_one],
      hgen 1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self, h0,
      integral_pow_expCenteredMeasure_one]; norm_num
  · rw [hgen 2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self,
      Nat.reduceSub, h0, integral_pow_expCenteredMeasure_one, integral_pow_expCenteredMeasure_two]
    norm_num [Nat.choose]
  · rw [hgen 3]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self,
      Nat.reduceSub, h0, integral_pow_expCenteredMeasure_one, integral_pow_expCenteredMeasure_two,
      integral_pow_expCenteredMeasure_three]; norm_num [Nat.choose]
  · rw [hgen 4]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self,
      Nat.reduceSub, h0, integral_pow_expCenteredMeasure_one, integral_pow_expCenteredMeasure_two,
      integral_pow_expCenteredMeasure_three, integral_pow_expCenteredMeasure_four]
    norm_num [Nat.choose]

/-- Exact mean `E[X_0] = 4 / 5 = 0.8 ≠ 0` of the Section 5.3 Squared Hermite process
`X_t = 2 Z_t + 5 Z_t^2 - 5` with `Z_t = ε_t + 0.4 ε_{t-1}` and `ε_t ~ Exp(1) - 1`. -/
theorem integral_sqHermiteProcess_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hlaw : IdentDistrib (ε 0) id P expCenteredMeasure) :
    let Z := twoSidedLinearProcess (ma1Filter (2 / 5)) ε
    (∫ ω, sqHermiteProcess 2 5 Z 0 ω ∂P = 4 / 5) ∧
      (∫ ω, sqHermiteProcess 2 5 Z 0 ω ∂P ≠ 0) := by
  intro Z
  have hZ : MemLp (Z 0) 2 P := memLp_twoSidedLinearProcess (by norm_num) hε
    (hlaw.symm.memLp_snd (memLp_id_expCenteredMeasure 2)) (summable_abs_ma1Filter _) 0
  obtain ⟨hZ1, hZ2, _, _⟩ := integral_pow_ma1_expCentered hε hlaw
  have heq : ∫ ω, sqHermiteProcess 2 5 Z 0 ω ∂P = 4 / 5 := by
    have hfun : (fun ω ↦ sqHermiteProcess 2 5 Z 0 ω) =
        fun ω ↦ (2 : ℝ) * Z 0 ω + (5 : ℝ) * (Z 0 ω) ^ 2 - 5 := by
      ext ω; simp [sqHermiteProcess_apply]
    rw [hfun, integral_add_sub
        (Integrable.const_mul ((hZ.mono_exponent one_le_two).integrable le_rfl) _)
        (Integrable.const_mul (integrable_pow_of_memLp hZ) _) (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, hZ1, hZ2]
    norm_num
  exact ⟨heq, fun h0 ↦ by rw [heq] at h0; norm_num at h0⟩

/-- Exact lag-0 autocumulant (variance) `γ(0) = 6708 / 25 = 268.32` of the Section 5.3 Squared
Hermite process, differing from the Gaussian-Hermite formula `J₁^2 c(0) + J₂^2 c(0)^2 = 957 / 25`
(`bj-template.tex:1913`). -/
theorem autocumulant_sqHermiteProcess_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hlaw : IdentDistrib (ε 0) id P expCenteredMeasure) :
    let Z := twoSidedLinearProcess (ma1Filter (2 / 5)) ε
    let X := sqHermiteProcess 2 5 Z
    autocumulant X P (0 : Fin 1 → ℤ) = 6708 / 25 ∧
      autocumulant X P (0 : Fin 1 → ℤ) ≠
        2 ^ 2 * autocovariance Z P 0 + 5 ^ 2 * (autocovariance Z P 0) ^ 2 := by
  intro Z X
  have hZ : MemLp (Z 0) 4 P := memLp_twoSidedLinearProcess (by norm_num) hε
    (hlaw.symm.memLp_snd (memLp_id_expCenteredMeasure 4)) (summable_abs_ma1Filter _) 0
  have hint_pow (k : ℕ) (hk : k ≤ 4) : Integrable (fun ω ↦ (Z 0 ω) ^ k) P :=
    integrable_pow_of_memLp (hZ.mono_exponent (by exact_mod_cast hk))
  obtain ⟨hZ1, hZ2, hZ3, hZ4⟩ := integral_pow_ma1_expCentered hε hlaw
  have hZ1' : ∫ ω, (Z 0 ω) ^ 1 ∂P = 0 := by simp only [pow_one]; exact hZ1
  have hXmean := (integral_sqHermiteProcess_zero hε hlaw).1
  have hX2 : ∫ ω, (X 0 ω) ^ 2 ∂P = 6724 / 25 := by
    have hfun : (fun ω ↦ (X 0 ω) ^ 2) =
        fun ω ↦ (25 : ℝ) * (Z 0 ω) ^ 4 + (20 : ℝ) * (Z 0 ω) ^ 3 +
          (-46 : ℝ) * (Z 0 ω) ^ 2 + (-20 : ℝ) * (Z 0 ω) ^ 1 + 25 := by
      ext ω; simp [X, sqHermiteProcess_apply]; ring
    have hi4 := Integrable.const_mul (hint_pow 4 le_rfl) (25 : ℝ)
    have hi3 := Integrable.const_mul (hint_pow 3 (by omega)) (20 : ℝ)
    have hi2 := Integrable.const_mul (hint_pow 2 (by omega)) (-46 : ℝ)
    have hi1 := Integrable.const_mul (hint_pow 1 (by omega)) (-20 : ℝ)
    have h1234 : Integrable (fun ω ↦ (25 : ℝ) * (Z 0 ω) ^ 4 + (20 : ℝ) * (Z 0 ω) ^ 3 +
        (-46 : ℝ) * (Z 0 ω) ^ 2 + (-20 : ℝ) * (Z 0 ω) ^ 1) P := ((hi4.add hi3).add hi2).add hi1
    rw [hfun, integral_add h1234 (integrable_const _), integral_add4 hi4 hi3 hi2 hi1,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, hZ4, hZ3, hZ2, hZ1']
    norm_num
  have hcum : autocumulant X P (0 : Fin 1 → ℤ) = 6708 / 25 := by
    rw [autocumulant_def,
      show (fun j : Fin 2 ↦ X ((Fin.cons 0 (0 : Fin 1 → ℤ) : Fin 2 → ℤ) j)) = fun _ ↦ X 0 by
        ext j ω; fin_cases j <;> rfl,
      jointCumulant_const_eq_diagCumulant, Finset.card_univ, Fintype.card_fin,
      diagCumulant_two, hX2, hXmean]
    norm_num
  refine ⟨hcum, ?_⟩
  rw [hcum, (autocovariance_ma1_expCentered hε hlaw).1]; norm_num

end SquaredHermite

/-! ### 2. Section 5.5: Quadratic MA(1) Power-Curve Process (`\eqref{eq:quad-proc}`) -/
section QuadraticMA1

/-- Quadratic MA(1) process `X_t = ε_t + 0.4 ε_{t-1} + θ ε_{t-1}^2 - θ` (`\eqref{eq:quad-proc}`). -/
noncomputable def quadMA1Process {Ω : Type*} (θ : ℝ) (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  ε t ω + (2 / 5 : ℝ) * ε (t - 1) ω + θ * (ε (t - 1) ω) ^ 2 - θ
theorem quadMA1Process_def {Ω : Type*} (θ : ℝ) (ε : ℤ → Ω → ℝ) :
    quadMA1Process θ ε =
      fun t ω ↦ ε t ω + (2 / 5 : ℝ) * ε (t - 1) ω + θ * (ε (t - 1) ω) ^ 2 - θ := rfl
theorem quadMA1Process_apply {Ω : Type*} (θ : ℝ) (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    quadMA1Process θ ε t ω =
      ε t ω + (2 / 5 : ℝ) * ε (t - 1) ω + θ * (ε (t - 1) ω) ^ 2 - θ := rfl

private lemma memLp_quadMA1Process {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (θ : ℝ) {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hlaw : IdentDistrib (ε 0) id P (gaussianReal 0 1)) (r : ℕ) (t : ℤ) :
    MemLp (quadMA1Process θ ε t) (r : ℝ≥0∞) P := by
  have h1 : MemLp (ε t) (r : ℝ≥0∞) P :=
    (hε.identDistrib t).symm.memLp_snd (hlaw.symm.memLp_snd (memLp_id_gaussianReal r))
  have h2_2r : MemLp (ε (t - 1)) ((2 * r : ℕ) : ℝ≥0∞) P :=
    (hε.identDistrib (t - 1)).symm.memLp_snd
      (hlaw.symm.memLp_snd (memLp_id_gaussianReal (2 * r : ℕ)))
  have h2 : MemLp (ε (t - 1)) (r : ℝ≥0∞) P :=
    h2_2r.mono_exponent (by exact_mod_cast (by omega : r ≤ 2 * r))
  rw [quadMA1Process_def]
  exact (((h1.add (h2.const_mul (2 / 5 : ℝ))).add
    ((memLp_sq_of_memLp_two_mul h2_2r).const_mul θ))).sub (memLp_const θ)

/-- Moment stationarity up to every order `r` for `quadMA1Process θ ε` with i.i.d. `N(0, 1)`
innovations. -/
theorem isMomentStationaryUpTo_quadMA1Process {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (θ : ℝ) {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hlaw : IdentDistrib (ε 0) id P (gaussianReal 0 1)) (r : ℕ) :
    IsMomentStationaryUpTo r (quadMA1Process θ ε) P := by
  let F : ℝ × ℝ → ℝ := fun p ↦ p.1 + (2 / 5 : ℝ) * p.2 + θ * p.2 ^ 2 - θ
  have hF : Measurable F := by dsimp only [F]; fun_prop
  have heq : quadMA1Process θ ε = fun t ω ↦ F (ε t ω, ε (t - 1) ω) := rfl
  rw [heq]; exact isMomentStationaryUpTo_lag1_comp hε hF (memLp_quadMA1Process θ hε hlaw r)

/-- Zero-mean property `E[X_t] = 0` for `quadMA1Process θ ε` with i.i.d. `N(0, 1)` innovations. -/
theorem isZeroMean_quadMA1Process {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (θ : ℝ) {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hlaw : IdentDistrib (ε 0) id P (gaussianReal 0 1)) :
    IsZeroMean (quadMA1Process θ ε) P := by
  refine IsZeroMean.of_isMomentStationaryUpTo le_rfl
    (isMomentStationaryUpTo_quadMA1Process θ hε hlaw 1) ?_
  have h1 : Integrable (ε 0) P := (hlaw.symm.memLp_snd (memLp_id_gaussianReal 1)).integrable le_rfl
  have h2 : MemLp (ε (-1)) 2 P :=
    (hε.identDistrib (-1)).symm.memLp_snd (hlaw.symm.memLp_snd (memLp_id_gaussianReal 2))
  have hm1 : ∫ ω, ε 0 ω ∂P = 0 := by
    simpa [integral_id_gaussianReal] using integral_pow_iid_of_identDistrib hε hlaw 0 1
  have hm2 : ∫ ω, ε (-1) ω ∂P = 0 := by
    simpa [integral_id_gaussianReal] using integral_pow_iid_of_identDistrib hε hlaw (-1) 1
  have hm2sq : ∫ ω, (ε (-1) ω) ^ 2 ∂P = 1 := by
    have hg := integral_sq_gaussianReal 0 1
    simpa [hg] using integral_pow_iid_of_identDistrib hε hlaw (-1) 2
  have hfun : (fun ω ↦ quadMA1Process θ ε 0 ω) =
      fun ω ↦ ε 0 ω + (2 / 5 : ℝ) * ε (-1) ω + θ * (ε (-1) ω) ^ 2 - θ := rfl
  rw [hfun, integral_add3_sub h1
      (Integrable.const_mul ((h2.mono_exponent one_le_two).integrable le_rfl) _)
      (Integrable.const_mul (integrable_pow_of_memLp h2) _) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, hm1, hm2, hm2sq]
  ring

/-- At `θ = 0`, `quadMA1Process 0 ε` coincides with the linear MA(1) process with filter
`ma1Filter (2 / 5)` and has vanishing BLT polyspectral mean for all `(j, k) ≠ (0, 0)`. -/
theorem quadMA1Process_zero_eq_twoSidedLinearProcess {Ω : Type*} (ε : ℤ → Ω → ℝ) :
    quadMA1Process 0 ε = twoSidedLinearProcess (ma1Filter (2 / 5)) ε := by
  ext t ω; rw [quadMA1Process_apply, twoSidedLinearProcess_ma1Filter]; ring

theorem quadMA1Process_zero_null_bispectrum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hlaw : IdentDistrib (ε 0) id P (gaussianReal 0 1)) {j k : ℤ} (hjk : (j, k) ≠ (0, 0)) :
    polyspectralMean (quadMA1Process 0 ε) P (bltWeight (ma1Filter (2 / 5)) j k) = 0 := by
  rw [quadMA1Process_zero_eq_twoSidedLinearProcess]
  exact polyspectralMean_bltWeight_eq_zero hε (hlaw.symm.memLp_snd (memLp_id_gaussianReal 3))
    (summable_abs_ma1Filter (2 / 5))
    (filterTransferFun_ma1Filter_ne_zero (by norm_num : |(2 / 5 : ℝ)| < 1)) hjk

private lemma indep_prod_integrable_and_integral_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U V : Ω → ℝ} (hind : IndepFun U V P)
    (hU : Integrable U P) (hV : Integrable V P)
    (hzero : (∫ ω, U ω ∂P = 0) ∨ (∫ ω, V ω ∂P = 0)) :
    Integrable (fun ω ↦ U ω * V ω) P ∧ ∫ ω, U ω * V ω ∂P = 0 := by
  refine ⟨hind.integrable_mul hU hV, ?_⟩
  rw [hind.integral_fun_mul_eq_mul_integral hU.aestronglyMeasurable hV.aestronglyMeasurable]
  rcases hzero with h0 | h0 <;> simp [h0]

private lemma quadMA1_zero_sq_mul_one_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (θ : ℝ) {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hlaw : IdentDistrib (ε 0) id P (gaussianReal 0 1)) :
    ∫ ω, (quadMA1Process θ ε 0 ω) ^ 2 * quadMA1Process θ ε 1 ω ∂P = 2 * θ := by
  let g : ℝ → ℝ := fun x ↦ (2 / 5 : ℝ) * x + θ * x ^ 2 - θ
  have hg_meas : Measurable g := by dsimp only [g]; fun_prop
  have hgm (k : ℕ) (s : ℤ) : ∫ ω, (ε s ω) ^ k ∂P = ∫ x, x ^ k ∂gaussianReal 0 1 :=
    integral_pow_iid_of_identDistrib hε hlaw s k
  have hg1 : ∫ x, x ^ 1 ∂gaussianReal 0 1 = 0 := by simp [integral_id_gaussianReal]
  have hg2 : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by simpa using integral_sq_gaussianReal 0 1
  have hg3 : ∫ x, x ^ 3 ∂gaussianReal 0 1 = 0 := by
    simpa [centralMoment, integral_id_gaussianReal] using
      centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
  have hg4 : ∫ x, x ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using integral_sub_pow_four_gaussianReal 0 1
  have he_pow (s : ℤ) (k : ℕ) : Integrable (fun ω ↦ (ε s ω) ^ k) P :=
    integrable_pow_of_memLp (((hε.identDistrib s).trans hlaw).symm.memLp_snd
      (memLp_id_gaussianReal k))
  have he_lin (s : ℤ) : Integrable (ε s) P := by simpa only [pow_one] using he_pow s 1
  have hg_int (s : ℤ) : Integrable (fun ω ↦ g (ε s ω)) P :=
    Integrable.sub (Integrable.add (Integrable.const_mul (he_lin s) _)
      (Integrable.const_mul (he_pow s 2) _)) (integrable_const _)
  have hg_mean (s : ℤ) : ∫ ω, g (ε s ω) ∂P = 0 := by
    have hm1s : ∫ ω, ε s ω ∂P = ∫ x, x ^ 1 ∂gaussianReal 0 1 := by simpa using hgm 1 s
    rw [show (fun ω ↦ g (ε s ω)) = fun ω ↦ (2 / 5 : ℝ) * ε s ω + θ * (ε s ω) ^ 2 - θ from rfl,
      integral_add_sub (Integrable.const_mul (he_lin s) _)
        (Integrable.const_mul (he_pow s 2) _) (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ,
      hm1s, hgm 2 s, hg1, hg2]; ring
  have hind_neg1_0 : IndepFun (ε (-1)) (ε 0) P := hε.iIndepFun.indepFun (by decide : (-1 : ℤ) ≠ 0)
  let sqF : ℝ × ℝ → ℝ := fun p ↦ (p.1 + (2 / 5 : ℝ) * p.2 + θ * p.2 ^ 2 - θ) ^ 2
  have hY0_sq : (fun ω ↦ (quadMA1Process θ ε 0 ω) ^ 2) = fun ω ↦ sqF (ε 0 ω, ε (-1) ω) := by
    ext ω; simp [sqF, quadMA1Process_apply]
  have hind1 : IndepFun (ε 1) (fun ω ↦ sqF (ε 0 ω, ε (-1) ω)) P :=
    ((hε.iIndepFun.indepFun_prodMk₀ (fun s ↦ (hε.identDistrib s).aemeasurable_fst) 0 (-1) 1
      (by decide) (by decide)).symm).comp measurable_id (by fun_prop : Measurable sqF)
  obtain ⟨hint1, hterm1⟩ := indep_prod_integrable_and_integral_zero hind1 (he_lin 1)
    (hY0_sq ▸ integrable_pow_of_memLp (memLp_quadMA1Process θ hε hlaw 2 0))
    (Or.inl (by simpa [hg1] using hgm 1 1))
  have heV : Integrable (fun ω ↦ ε 0 ω * g (ε 0 ω)) P := by
    rw [show (fun ω ↦ ε 0 ω * g (ε 0 ω)) =
        fun ω ↦ (2 / 5 : ℝ) * (ε 0 ω) ^ 2 + θ * (ε 0 ω) ^ 3 - θ * ε 0 ω by ext ω; simp [g]; ring]
    exact Integrable.sub (Integrable.add (Integrable.const_mul (he_pow 0 2) _)
      (Integrable.const_mul (he_pow 0 3) _)) (Integrable.const_mul (he_lin 0) _)
  have hind2 : IndepFun (fun ω ↦ g (ε (-1) ω)) (fun ω ↦ ε 0 ω * g (ε 0 ω)) P :=
    hind_neg1_0.comp hg_meas (measurable_id.mul hg_meas)
  obtain ⟨hint2, hterm2⟩ := indep_prod_integrable_and_integral_zero hind2
    (hg_int (-1)) heV (Or.inl (hg_mean (-1)))
  have hU2 : Integrable (fun ω ↦ (g (ε (-1) ω)) ^ 2) P := by
    have h1 := ((hε.identDistrib (-1)).trans hlaw).symm.memLp_snd (memLp_id_gaussianReal 2)
    have h2 := ((hε.identDistrib (-1)).trans hlaw).symm.memLp_snd (memLp_id_gaussianReal 4)
    have hfun : (fun ω ↦ g (ε (-1) ω)) =
        (2 / 5 : ℝ) • ε (-1) + θ • (fun ω ↦ (ε (-1) ω) ^ 2) - fun _ ↦ θ := by ext ω; simp [g]
    exact integrable_pow_of_memLp (hfun ▸ (((h1.const_smul _).add
      ((memLp_sq_of_memLp_two_mul h2).const_smul _)).sub (memLp_const θ)))
  have hind3 : IndepFun (fun ω ↦ g (ε (-1) ω) ^ 2) (fun ω ↦ g (ε 0 ω)) P :=
    hind_neg1_0.comp (hg_meas.pow_const 2) hg_meas
  obtain ⟨hint3, hterm3⟩ := indep_prod_integrable_and_integral_zero hind3
    hU2 (hg_int 0) (Or.inr (hg_mean 0))
  have hfun4 : (fun ω ↦ (ε 0 ω) ^ 2 * g (ε 0 ω)) =
      fun ω ↦ (2 / 5 : ℝ) * (ε 0 ω) ^ 3 + θ * (ε 0 ω) ^ 4 - θ * (ε 0 ω) ^ 2 := by
    ext ω; simp [g]; ring
  have hint4 : Integrable (fun ω ↦ (ε 0 ω) ^ 2 * g (ε 0 ω)) P := by
    rw [hfun4]; exact Integrable.sub (Integrable.add (Integrable.const_mul (he_pow 0 3) _)
      (Integrable.const_mul (he_pow 0 4) _)) (Integrable.const_mul (he_pow 0 2) _)
  have hterm4 : ∫ ω, (ε 0 ω) ^ 2 * g (ε 0 ω) ∂P = 2 * θ := by
    rw [hfun4, integral_add_sub (Integrable.const_mul (he_pow 0 3) _)
        (Integrable.const_mul (he_pow 0 4) _) (Integrable.const_mul (he_pow 0 2) _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hgm 3 0, hgm 4 0, hgm 2 0, hg3, hg4, hg2]; ring
  have hsplit : (fun ω ↦ (quadMA1Process θ ε 0 ω) ^ 2 * quadMA1Process θ ε 1 ω) =
      fun ω ↦ (ε 1 ω * sqF (ε 0 ω, ε (-1) ω)) +
        (2 : ℝ) * (g (ε (-1) ω) * (ε 0 ω * g (ε 0 ω))) +
        ((g (ε (-1) ω)) ^ 2 * g (ε 0 ω)) + ((ε 0 ω) ^ 2 * g (ε 0 ω)) := by
    ext ω
    have hy0 : quadMA1Process θ ε 0 ω = ε 0 ω + g (ε (-1) ω) := by
      simp [g, quadMA1Process_apply]; ring
    have hy1 : quadMA1Process θ ε 1 ω = ε 1 ω + g (ε 0 ω) := by
      simp [g, quadMA1Process_apply]; ring
    rw [(congrFun hY0_sq ω).symm, hy0, hy1]; ring
  change Integrable (fun ω ↦ ε 1 ω * sqF (ε 0 ω, ε (-1) ω)) P at hint1
  change ∫ ω, ε 1 ω * sqF (ε 0 ω, ε (-1) ω) ∂P = 0 at hterm1
  change Integrable (fun ω ↦ g (ε (-1) ω) * (ε 0 ω * g (ε 0 ω))) P at hint2
  change ∫ ω, g (ε (-1) ω) * (ε 0 ω * g (ε 0 ω)) ∂P = 0 at hterm2
  change Integrable (fun ω ↦ g (ε (-1) ω) ^ 2 * g (ε 0 ω)) P at hint3
  change ∫ ω, g (ε (-1) ω) ^ 2 * g (ε 0 ω) ∂P = 0 at hterm3
  rw [hsplit, integral_add4 hint1 (Integrable.const_mul hint2 2) hint3 hint4,
    integral_const_mul, hterm1, hterm2, hterm3, hterm4]; ring

/-- Exact third-order autocumulant `γ_2(0, 1) = 2 θ` of `quadMA1Process θ ε`
(`\eqref{eq:quad-proc}`). -/
theorem autocumulant_quadMA1Process_zero_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (θ : ℝ) {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hlaw : IdentDistrib (ε 0) id P (gaussianReal 0 1)) :
    autocumulant (quadMA1Process θ ε) P ![0, 1] = 2 * θ := by
  let Y := quadMA1Process θ ε
  have hzm := isZeroMean_quadMA1Process θ hε hlaw
  let f : Fin 3 → Ω → ℝ := fun j ↦ Y ((Fin.cons 0 (![0, 1] : Fin 2 → ℤ) : Fin 3 → ℤ) j)
  rw [autocumulant_def, jointCumulant_def, ← ringSetCumulant_real_eq_setCumulant,
    show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide,
    ringSetCumulant_triple (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 2)]
  simp only [jointMomentSetFun_singleton]
  have hf3 : jointMomentSetFun f P {0, 1, 2} = ∫ ω, (Y 0 ω) ^ 2 * Y 1 ω ∂P := by
    rw [jointMomentSetFun_def]
    simp_rw [Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
    change ∫ ω, Y 0 ω * (Y 0 ω * Y 1 ω) ∂P = ∫ ω, (Y 0 ω) ^ 2 * Y 1 ω ∂P
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
  rw [hf3, hzm _, hzm _, hzm _, quadMA1_zero_sq_mul_one_integral θ hε hlaw]; ring

private lemma jointCumulant_eq_zero_of_indep_split {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    {ι : Type*} [DecidableEq ι] {S S₁ S₂ : Finset ι}
    (hdisj : Disjoint S₁ S₂) (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (hS : S₁ ∪ S₂ = S)
    {I₁ I₂ : Finset ℤ} (hIdisj : Disjoint I₁ I₂) {f : ι → Ω → ℝ}
    (hf₁ : ∀ i ∈ S₁, ∃ g : (I₁ → ℝ) → ℝ, Measurable g ∧ f i = fun ω ↦ g (fun u : I₁ ↦ ε u.1 ω))
    (hf₂ : ∀ i ∈ S₂, ∃ g : (I₂ → ℝ) → ℝ, Measurable g ∧ f i = fun ω ↦ g (fun u : I₂ ↦ ε u.1 ω)) :
    jointCumulant S f P = 0 := by
  rw [jointCumulant_def, ← ringSetCumulant_real_eq_setCumulant]
  refine ringSetCumulant_eq_zero_of_mul_split hdisj hS₁ hS₂ hS fun B hBS hB₁ hB₂ ↦ ?_
  rw [jointMomentSetFun_def, jointMomentSetFun_def, jointMomentSetFun_def]
  have hBun : B = (B ∩ S₁) ∪ (B ∩ S₂) := by
    rw [← Finset.inter_union_distrib_left, hS, Finset.inter_eq_left.mpr hBS]
  have hprod : (fun ω ↦ ∏ i ∈ B, f i ω) =
      fun ω ↦ (∏ i ∈ B ∩ S₁, f i ω) * (∏ i ∈ B ∩ S₂, f i ω) := by
    ext ω; conv_lhs => rw [hBun]
    exact Finset.prod_union (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)
  choose g₁ hg₁m hg₁eq using hf₁
  choose g₂ hg₂m hg₂eq using hf₂
  let ψ₁ : (I₁ → ℝ) → ℝ := fun x ↦ ∏ i ∈ (B ∩ S₁).attach, g₁ i.1 (Finset.mem_inter.mp i.2).2 x
  let ψ₂ : (I₂ → ℝ) → ℝ := fun x ↦ ∏ i ∈ (B ∩ S₂).attach, g₂ i.1 (Finset.mem_inter.mp i.2).2 x
  have hψ₁ : Measurable ψ₁ := Finset.measurable_prod _ fun i _ ↦ hg₁m i.1 _
  have hψ₂ : Measurable ψ₂ := Finset.measurable_prod _ fun i _ ↦ hg₂m i.1 _
  have heq₁ : (fun ω ↦ ∏ i ∈ B ∩ S₁, f i ω) = fun ω ↦ ψ₁ (fun u : I₁ ↦ ε u.1 ω) := by
    ext ω; dsimp only [ψ₁]; rw [← Finset.prod_attach (B ∩ S₁)]
    exact Finset.prod_congr rfl fun i _ ↦ congrFun (hg₁eq i.1 (Finset.mem_inter.mp i.2).2) ω
  have heq₂ : (fun ω ↦ ∏ i ∈ B ∩ S₂, f i ω) = fun ω ↦ ψ₂ (fun u : I₂ ↦ ε u.1 ω) := by
    ext ω; dsimp only [ψ₂]; rw [← Finset.prod_attach (B ∩ S₂)]
    exact Finset.prod_congr rfl fun i _ ↦ congrFun (hg₂eq i.1 (Finset.mem_inter.mp i.2).2) ω
  have hind : IndepFun (fun ω ↦ ψ₁ (fun u : I₁ ↦ ε u.1 ω))
      (fun ω ↦ ψ₂ (fun u : I₂ ↦ ε u.1 ω)) P :=
    (hε.iIndepFun.indepFun_finset₀ I₁ I₂ hIdisj
      (fun s ↦ (hε.identDistrib s).aemeasurable_fst)).comp hψ₁ hψ₂
  have hprod' : (fun ω ↦ ∏ i ∈ B, f i ω) =
      fun ω ↦ ψ₁ (fun u : I₁ ↦ ε u.1 ω) * ψ₂ (fun u : I₂ ↦ ε u.1 ω) := by
    ext ω; exact (congrFun hprod ω).trans (congrArg₂ (· * ·) (congrFun heq₁ ω) (congrFun heq₂ ω))
  rw [hprod', heq₁, heq₂]
  exact hind.integral_fun_mul_eq_mul_integral
    (hψ₁.aestronglyMeasurable.comp_aemeasurable
      (.of_eval fun u ↦ (hε.identDistrib u.1).aemeasurable_fst))
    (hψ₂.aestronglyMeasurable.comp_aemeasurable
      (.of_eval fun u ↦ (hε.identDistrib u.1).aemeasurable_fst))

private lemma quadMA1_fin3_split_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ : ℝ) {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (u : Fin 3 → ℤ) (k a b : Fin 3) (hka : k ≠ a) (hkb : k ≠ b) (hab : a ≠ b)
    (hb : 2 ≤ (u k - u a).natAbs) (hc : 2 ≤ (u k - u b).natAbs) :
    jointCumulant Finset.univ (fun i : Fin 3 ↦ quadMA1Process θ ε (u i)) P = 0 := by
  let I₁ : Finset ℤ := {u k, u k - 1}
  let I₂ : Finset ℤ := {u a, u a - 1, u b, u b - 1}
  have hId : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [I₁, I₂, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    rcases hz1 with hz1 | hz1 <;> rcases hz2 with hz2 | hz2 | hz2 | hz2 <;> omega
  have hfactor (I : Finset ℤ) (i : Fin 3) (h0 : u i ∈ I) (h1 : u i - 1 ∈ I) :
      ∃ g : (I → ℝ) → ℝ, Measurable g ∧
        quadMA1Process θ ε (u i) = fun ω ↦ g (fun x : I ↦ ε x.1 ω) :=
    ⟨fun x ↦ x ⟨u i, h0⟩ + (2 / 5 : ℝ) * x ⟨u i - 1, h1⟩ +
      θ * (x ⟨u i - 1, h1⟩) ^ 2 - θ, by fun_prop, rfl⟩
  have hdisj : Disjoint ({k} : Finset (Fin 3)) {a, b} := by simp [hka, hkb]
  have huniv : ({k} : Finset (Fin 3)) ∪ {a, b} = Finset.univ := by
    fin_cases k <;> fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hka | exact absurd rfl hkb | exact absurd rfl hab | decide
  refine jointCumulant_eq_zero_of_indep_split hε hdisj (Finset.singleton_nonempty k)
    (Finset.insert_nonempty a {b}) huniv hId
    (fun i hi ↦ by
      have hi_eq := Finset.mem_singleton.mp hi; rw [hi_eq]
      exact hfactor I₁ k (by simp [I₁]) (by simp [I₁]))
    (fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with hi_eq | hi'
      · rw [hi_eq]; exact hfactor I₂ a (by simp [I₂]) (by simp [I₂])
      · have hi_eq := Finset.mem_singleton.mp hi'; rw [hi_eq]
        exact hfactor I₂ b (by simp [I₂]) (by simp [I₂]))

/-- Finite-range 2-dependence and Assumption A[3] for `quadMA1Process θ ε`. -/
theorem hasAssumptionA_three_quadMA1Process {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ : ℝ) {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) :
    HasAssumptionA 3 (quadMA1Process θ ε) P := by
  rw [hasAssumptionA_succ_iff, hasCumulantFirstMoment_iff]
  let box : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-2 : ℤ) 2
  have hvanish : ∀ h : Fin 2 → ℤ, h ∉ box → autocumulant (quadMA1Process θ ε) P h = 0 := by
    intro h hh
    have hfar : 3 ≤ (h 0).natAbs ∨ 3 ≤ (h 1).natAbs := by
      by_contra hall; push Not at hall
      refine hh (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_)
      fin_cases i
      · change -2 ≤ h 0 ∧ h 0 ≤ 2; have := hall.1; omega
      · change -2 ≤ h 1 ∧ h 1 ≤ 2; have := hall.2; omega
    have hu : (Fin.cons 0 h : Fin 3 → ℤ) = ![0, h 0, h 1] := by ext i; fin_cases i <;> rfl
    rw [autocumulant_def, hu]
    rcases hfar with h0_far | h1_far
    · by_cases h1_ge : 2 ≤ (h 1).natAbs
      · exact quadMA1_fin3_split_zero θ hε ![0, h 0, h 1] 0 1 2 (by decide) (by decide)
          (by decide) (by change 2 ≤ (0 - h 0).natAbs; omega)
          (by change 2 ≤ (0 - h 1).natAbs; omega)
      · exact quadMA1_fin3_split_zero θ hε ![0, h 0, h 1] 1 0 2 (by decide) (by decide)
          (by decide) (by change 2 ≤ (h 0 - 0).natAbs; omega)
          (by change 2 ≤ (h 0 - h 1).natAbs; omega)
    · by_cases h0_ge : 2 ≤ (h 0).natAbs
      · exact quadMA1_fin3_split_zero θ hε ![0, h 0, h 1] 0 1 2 (by decide) (by decide)
          (by decide) (by change 2 ≤ (0 - h 0).natAbs; omega)
          (by change 2 ≤ (0 - h 1).natAbs; omega)
      · exact quadMA1_fin3_split_zero θ hε ![0, h 0, h 1] 2 0 1 (by decide) (by decide)
          (by decide) (by change 2 ≤ (h 1 - 0).natAbs; omega)
          (by change 2 ≤ (h 1 - h 0).natAbs; omega)
  intro j
  exact summable_of_ne_finset_zero (s := box) fun h hh ↦ by rw [hvanish h hh, mul_zero, abs_zero]

/-- For every `θ ≠ 0`, `quadMA1Process θ ε` is genuinely nonlinear: its third-order
autocumulant at `![0, 1]` is `2 * θ ≠ 0` and its bispectral density is nonvanishing on
`[-π, π]^2`. -/
theorem quadMA1Process_nonlinear_of_ne_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θ : ℝ} (hθ : θ ≠ 0) {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hlaw : IdentDistrib (ε 0) id P (gaussianReal 0 1)) :
    autocumulant (quadMA1Process θ ε) P ![0, 1] ≠ 0 ∧
      ∃ ω ∈ torusBox 2, polyspectralDensity (quadMA1Process θ ε) P ω ≠ 0 := by
  have hcum := autocumulant_quadMA1Process_zero_one θ hε hlaw
  refine ⟨fun h0 ↦ hθ (by linarith), ?_⟩
  by_contra hall; push Not at hall
  have hA := hasAssumptionA_three_quadMA1Process θ hε
  rw [hasAssumptionA_succ_iff] at hA
  have hsum := summable_abs_autocumulant_of_hasCumulantFirstMoment hA
  have hinv := setIntegral_polyspectralDensity_mul_cexp hsum ![0, 1]
  rw [← torusBox_def, ← torusMeasure_def] at hinv
  have hzero : ∫ ω in torusBox 2,
      polyspectralDensity (quadMA1Process θ ε) P ω *
        cexp (I * ∑ j : Fin 2, ((![0, 1] : Fin 2 → ℤ) j : ℂ) * (ω j : ℂ))
      ∂(torusMeasure 2) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ by rw [hall ω hω, zero_mul]
  rw [hzero, hcum] at hinv
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h2t : ((2 * θ : ℝ) : ℂ) = 0 :=
    (mul_eq_zero.mp hinv.symm).resolve_left (pow_ne_zero 2 hpi)
  exact hθ (by have := Complex.ofReal_injective h2t; linarith)

end QuadraticMA1

end Papers.arxiv_2410_15187
