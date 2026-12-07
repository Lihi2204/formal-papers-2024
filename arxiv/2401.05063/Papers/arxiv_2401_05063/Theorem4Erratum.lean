module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Necoara, "Higher-order tensor methods
   for minimizing difference of convex functions", arXiv:2401.05063,
   https://arxiv.org/abs/2401.05063. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05063.ModelSubproblem
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL

import Papers.arxiv_2401_05063.Errata
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Theorem 5.2 Boundedness Discrepancy and Sharp Repair (`arXiv:2401.05063v1`)

Discrepancy 2 in Ion Necoara, *"Higher-order tensor methods for minimizing difference of convex
functions"* (`arXiv:2401.05063v1`, `higherorderDC_0.tex`, Section 5,
Definition 2 Eq. (8) at line 205 and Theorem 5.2 at line 503):

- `Erratum2SatisfiesKLOn`: Kurdyka–Łojasiewicz exponent inequality Eq. (8) on `Ω` at
  level `F_star`.
- `erratum2_theorem4_counterexample`: Semialgebraic DC function `F(x) = x^2 / (1 + x^2)^2` on `ℝ`
  whose HO-DC iterates starting at `x_0 = 2` diverge to `+∞` when boundedness is omitted.
- `erratum2_theorem4_repair`: Sharp convergence and sublinear/linear rate theorem under boundedness
  of `(x_k)_{k ≥ 0}` and constant level value on `Ω(x₀)`.

Discrepancies 1 and 3 are formalized in `Papers.arxiv_2401_05063.Errata`.
-/

public section

noncomputable section

open Filter Set MvPolynomial
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2401_05063

/-! ### Discrepancy 2: Missing Boundedness Hypothesis in Theorem 5.2 (line 503) -/

section Erratum2

private def e2Fun (t : ℝ) : ℝ := t ^ 2 / (1 + t ^ 2) ^ 2
private def e2Deriv (t : ℝ) : ℝ := 2 * t * (1 - t ^ 2) / (1 + t ^ 2) ^ 3
private def e2SecondDeriv (t : ℝ) : ℝ := 2 * (1 - 8 * t ^ 2 + 3 * t ^ 4) / (1 + t ^ 2) ^ 4
private lemma e2_denom_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

private lemma hasDerivAt_e2Fun (t : ℝ) : HasDerivAt e2Fun (e2Deriv t) t := by
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hbase : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t := by simpa using hnum.const_add 1
  have hden : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) ^ 2) (2 * (1 + t ^ 2) * (2 * t)) t := by
    simpa [Function.comp_def, mul_assoc] using (hasDerivAt_pow 2 (1 + t ^ 2)).comp t hbase
  convert hnum.div hden (pow_ne_zero 2 (e2_denom_pos t).ne') using 1
  · ext x; rfl
  · dsimp only [e2Deriv]; have h1 : 1 + t ^ 2 ≠ 0 := (e2_denom_pos t).ne'; field_simp [h1]; ring

private lemma hasDerivAt_e2Deriv (t : ℝ) : HasDerivAt e2Deriv (e2SecondDeriv t) t := by
  have hnum : HasDerivAt (fun x : ℝ ↦ 2 * x * (1 - x ^ 2)) (2 - 6 * t ^ 2) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_sub (1 : ℝ)
    convert h1.mul h2 using 1; ring
  have hbase : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
  have hden : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) ^ 3) (3 * (1 + t ^ 2) ^ 2 * (2 * t)) t := by
    simpa [Function.comp_def, mul_assoc] using (hasDerivAt_pow 3 (1 + t ^ 2)).comp t hbase
  convert hnum.div hden (pow_ne_zero 3 (e2_denom_pos t).ne') using 1
  · ext x; rfl
  · dsimp only [e2SecondDeriv]
    have h1 : 1 + t ^ 2 ≠ 0 := (e2_denom_pos t).ne'; field_simp [h1]; ring

private lemma e2SecondDeriv_bounds (t : ℝ) : -2 ≤ e2SecondDeriv t ∧ e2SecondDeriv t ≤ 6 := by
  dsimp only [e2SecondDeriv]
  have hd : 0 < (1 + t ^ 2) ^ 4 := pow_pos (e2_denom_pos t) 4
  rw [le_div_iff₀ hd, div_le_iff₀ hd]
  have hsq : 0 ≤ (1 - t ^ 2) ^ 2 := sq_nonneg _; have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht4 : 0 ≤ t ^ 4 := by positivity
  constructor <;> nlinarith

/-- **Counterexample to Theorem 5.2 (line 503) without boundedness of `(x_k)`**:
On `E = ℝ` with `p = q = 1`, `f(x) = x^2 / (1 + x^2)^2 + 2 x^2`, `g(x) = 2 x^2`, `ψ(x) = 0`,
`L_p = 10`, `L_q = 4`, `M_p = 11`, `M_q = 5`, `Assumption1` holds with global minimizer `0`,
`dcObj f ψ g` is semialgebraic (`VariationalAnalysis.IsSemialgebraicEReal`), and the HO-DC
sequence starting at `x 0 = 2` satisfies `2 ≤ x k < x (k + 1)` and diverges to `+∞`, hence has no
limit in `ℝ`. -/
theorem erratum2_theorem4_counterexample :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 / (1 + t ^ 2) ^ 2 + 2 * t ^ 2
    let g : ℝ → ℝ := fun t ↦ 2 * t ^ 2
    let ψ : ℝ → EReal := fun _ ↦ (0 : EReal)
    let x : ℕ → ℝ :=
      Nat.rec 2 (fun _ prev ↦ prev - (1 / (11 + 5 : ℝ)) * deriv (fun t ↦ f t - g t) prev)
    Assumption1 f ψ g 1 1 10 4 ∧
      VariationalAnalysis.IsSemialgebraicEReal (fun z : Fin 1 → ℝ ↦ dcObj f ψ g (z 0)) ∧
      IsHODCSequence f ψ g 1 1 11 5 x ∧
      (∀ k, 2 ≤ x k ∧ x k < x (k + 1)) ∧
      Tendsto x atTop atTop ∧
      ¬ ∃ x_star : ℝ, Tendsto x atTop (𝓝 x_star) := by
  intro f g ψ x
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (4 * t) t := fun t ↦ by
    convert (hasDerivAt_pow 2 t).const_mul (2 : ℝ) using 1; ring
  have hg_second : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ 4 * y) 4 t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (e2Deriv t + 4 * t) t := fun t ↦
    (hasDerivAt_e2Fun t).add (hg_deriv t)
  have hf_second : ∀ t : ℝ, HasDerivAt (fun y ↦ e2Deriv y + 4 * y) (e2SecondDeriv t + 4) t :=
    fun t ↦ (hasDerivAt_e2Deriv t).add (hg_second t)
  have hf_conv : ConvexOn ℝ Set.univ f :=
    convexOn_of_hasDerivWithinAt2_nonneg (f' := fun y ↦ e2Deriv y + 4 * y)
      (f'' := fun y ↦ e2SecondDeriv y + 4) convex_univ
      (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf_deriv t).hasDerivWithinAt)
      (fun t _ ↦ (hf_second t).hasDerivWithinAt)
      (fun t _ ↦ by linarith [(e2SecondDeriv_bounds t).1])
  have hg_conv : ConvexOn ℝ Set.univ g :=
    convexOn_of_hasDerivWithinAt2_nonneg (f' := fun y : ℝ ↦ 4 * y)
      (f'' := fun _ : ℝ ↦ (4 : ℝ)) convex_univ
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt)
      (fun t _ ↦ (hg_second t).hasDerivWithinAt)
      (fun _ _ ↦ by norm_num)
  have hf_cd : ContDiff ℝ 1 f := by
    have hden : ∀ t : ℝ, (1 + t ^ 2) ^ 2 ≠ 0 := fun t ↦ pow_ne_zero 2 (e2_denom_pos t).ne'
    exact ((contDiff_id.pow 2).div ((contDiff_const.add (contDiff_id.pow 2)).pow 2) hden).add
      (contDiff_const.mul (contDiff_id.pow 2))
  have hg_cd : ContDiff ℝ 1 g := contDiff_const.mul (contDiff_id.pow 2)
  have hf_lip : Optimization.HasLipschitzIteratedDeriv f 1 10 := by
    refine hasLipschitzIteratedDeriv1_real_of_deriv_bound (by norm_num) hf_deriv fun y z ↦ ?_
    have hbound : ∀ t ∈ Set.univ, ‖e2SecondDeriv t + 4‖ ≤ (10 : ℝ) := fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(e2SecondDeriv_bounds t).1, (e2SecondDeriv_bounds t).2]
    simpa [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t _ ↦ (hf_second t).hasDerivWithinAt) hbound (Set.mem_univ z) (Set.mem_univ y)
  have hg_lip : Optimization.HasLipschitzIteratedDeriv g 1 4 :=
    hasLipschitzIteratedDeriv1_real_of_deriv_bound (by norm_num) hg_deriv fun y z ↦ by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h_as1 : Assumption1 f ψ g 1 1 10 4 :=
    { hp := le_rfl, hq := le_rfl, hf_contDiff := hf_cd, hf_convex := hf_conv, hf_lip := hf_lip,
      hg_contDiff := hg_cd, hg_convex := hg_conv, hg_lip := hg_lip,
      hψ_ne_bot := fun _ ↦ EReal.coe_ne_bot _, hψ_lsc := lowerSemicontinuous_const,
      hψ_convex := by
        have heq : {z : ℝ × ℝ | ψ z.1 ≤ (z.2 : EReal)} = {z : ℝ × ℝ | 0 ≤ z.2} := by
          ext z; simp [ψ]
        rw [heq]; intro z₁ hz₁ z₂ hz₂ a b ha hb _
        simp only [mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hz₁ hz₂ ⊢
        nlinarith,
      hψ_dom_closed := by
        have heq : {t : ℝ | ψ t ≠ ⊤} = Set.univ := by ext t; simp [ψ]
        rw [heq]; exact isClosed_univ,
      h_sol := ⟨0, by simp [ψ], fun y ↦ by
        simp only [dcObj_def, f, g, ψ, add_zero, EReal.coe_le_coe_iff]
        have h1 : (0 : ℝ) ^ 2 / (1 + (0 : ℝ) ^ 2) ^ 2 + 2 * (0 : ℝ) ^ 2 - 2 * (0 : ℝ) ^ 2 = 0 := by
          norm_num
        have h2 : y ^ 2 / (1 + y ^ 2) ^ 2 + 2 * y ^ 2 - 2 * y ^ 2 = y ^ 2 / (1 + y ^ 2) ^ 2 := by
          ring
        rw [h1, h2]; positivity⟩ }
  have h_sa : VariationalAnalysis.IsSemialgebraicEReal (fun z : Fin 1 → ℝ ↦ dcObj f ψ g (z 0)) := by
    refine ⟨fun _ ↦ dcObj_ne_bot (EReal.coe_ne_bot _), ?_⟩
    let P : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 - X 1 * (1 + X 0 ^ 2) ^ 2
    convert TauCeti.isSemialgebraic_eval_eq_zero P using 1; ext z
    simp only [mem_ofPred_eq, dcObj_def, f, g, ψ, add_zero, EReal.coe_eq_coe_iff,
      P, map_sub, map_mul, map_pow, map_add, map_one, eval_X]
    have hsub : (Fin.init z 0) ^ 2 / (1 + (Fin.init z 0) ^ 2) ^ 2 +
        2 * (Fin.init z 0) ^ 2 - 2 * (Fin.init z 0) ^ 2 = (z 0) ^ 2 / (1 + (z 0) ^ 2) ^ 2 := by
      change (z 0) ^ 2 / (1 + (z 0) ^ 2) ^ 2 + 2 * (z 0) ^ 2 - 2 * (z 0) ^ 2 = _; ring
    rw [hsub, div_eq_iff (pow_ne_zero 2 (e2_denom_pos (z 0)).ne')]; exact sub_eq_zero.symm
  have hfg_eq : (fun t ↦ f t - g t) = e2Fun := funext fun t ↦ by dsimp only [f, g, e2Fun]; ring
  have hfg_deriv : ∀ t : ℝ, deriv (fun y ↦ f y - g y) t = e2Deriv t := fun t ↦ by
    rw [hfg_eq]; exact (hasDerivAt_e2Fun t).deriv
  have hm_eq : ∀ (y z : ℝ),
      hoDcModel f ψ g 1 1 11 5 y z =
        ((e2Fun y + e2Deriv y * (z - y) + 8 * (z - y) ^ 2 : ℝ) : EReal) := fun y z ↦ by
    simp only [hoDcModel_def, hoDcSmoothModel_def, Optimization.highOrderTaylorPoly_def,
      Finset.Icc_self, Finset.sum_singleton, Optimization.iteratedDirectionalDeriv_one,
      mul_comm, ψ, add_zero, Nat.factorial_one, Nat.cast_one, Real.norm_eq_abs]
    rw [EReal.coe_eq_coe_iff, (hf_deriv y).hasFDerivAt.fderiv, (hg_deriv y).hasFDerivAt.fderiv,
      sq_abs]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    dsimp only [f, g, e2Fun, e2Deriv]; norm_num [Nat.factorial]; ring
  have hsucc_eq : ∀ k : ℕ, x (k + 1) = x k - (1 / 16 : ℝ) * e2Deriv (x k) := fun k ↦ by
    change x k - (1 / (11 + 5 : ℝ)) * deriv (fun t ↦ f t - g t) (x k) = _
    rw [hfg_deriv]; norm_num
  have h_hodc : IsHODCSequence f ψ g 1 1 11 5 x := by
    refine ⟨by simp [ψ], fun k ↦ ?_, fun k ↦ ?_⟩
    · have hfun : hoDcModel f ψ g 1 1 11 5 (x k) =
          fun z : ℝ ↦
            ((e2Fun (x k) + e2Deriv (x k) * (z - x k) + 8 * (z - x k) ^ 2 : ℝ) : EReal) :=
        funext (hm_eq (x k))
      rw [isStationaryPoint_iff, hfun,
        VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
          (by fun_prop : ContDiff ℝ 1
            (fun z : ℝ ↦
              e2Fun (x k) + e2Deriv (x k) * (z - x k) + 8 * (z - x k) ^ 2)).contDiffAt,
        Set.mem_singleton_iff]
      have hd_step : HasDerivAt
          (fun z : ℝ ↦ e2Fun (x k) + e2Deriv (x k) * (z - x k) + 8 * (z - x k) ^ 2)
          (e2Deriv (x k) + 16 * (x (k + 1) - x k)) (x (k + 1)) := by
        have hsub_d : HasDerivAt (fun z : ℝ ↦ z - x k) 1 (x (k + 1)) :=
          (hasDerivAt_id (x (k + 1))).sub_const (x k)
        have h1 : HasDerivAt (fun z : ℝ ↦ e2Fun (x k) + e2Deriv (x k) * (z - x k))
            (e2Deriv (x k)) (x (k + 1)) := by
          simpa using (hsub_d.const_mul (e2Deriv (x k))).const_add (e2Fun (x k))
        have h2 : HasDerivAt (fun z : ℝ ↦ 8 * (z - x k) ^ 2)
            (16 * (x (k + 1) - x k)) (x (k + 1)) := by
          have hpow : HasDerivAt (fun z : ℝ ↦ (z - x k) ^ 2)
              (2 * (x (k + 1) - x k)) (x (k + 1)) := by
            simpa [Function.comp_def] using
              (hasDerivAt_pow 2 (x (k + 1) - x k)).comp (x (k + 1)) hsub_d
          convert hpow.const_mul (8 : ℝ) using 1; ring
        exact h1.add h2
      rw [hd_step.hasFDerivAt.fderiv]; ext
      simp only [zero_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
      rw [hsucc_eq]; ring
    · rw [hm_eq, dcObj_def]; dsimp only [ψ]; rw [add_zero, EReal.coe_le_coe_iff]
      have hfg_xk : f (x k) - g (x k) = e2Fun (x k) := by dsimp only [f, g, e2Fun]; ring
      rw [hsucc_eq, hfg_xk]; nlinarith [sq_nonneg (e2Deriv (x k))]
  have h_mono : ∀ k : ℕ, 2 ≤ x k ∧ x k < x (k + 1) := by
    have hstep_gt : ∀ y : ℝ, 2 ≤ y → y < y - (1 / 16 : ℝ) * e2Deriv y := fun y hy ↦ by
      dsimp only [e2Deriv]
      have hden : 0 < (1 + y ^ 2) ^ 3 := pow_pos (e2_denom_pos y) 3
      have hnum : 2 * y * (1 - y ^ 2) < 0 := by nlinarith
      have hdiv : 2 * y * (1 - y ^ 2) / (1 + y ^ 2) ^ 3 < 0 := div_neg_of_neg_of_pos hnum hden
      linarith
    intro k; induction k with
    | zero => exact ⟨le_rfl, (hsucc_eq 0).symm ▸ hstep_gt 2 le_rfl⟩
    | succ k ih =>
      have hk1 : 2 ≤ x (k + 1) := ih.1.trans ih.2.le
      exact ⟨hk1, (hsucc_eq (k + 1)).symm ▸ hstep_gt (x (k + 1)) hk1⟩
  have h_strictMono : StrictMono x := strictMono_nat_of_lt_succ fun k ↦ (h_mono k).2
  have h_tendsto : Tendsto x atTop atTop := by
    by_cases hbdd : BddAbove (Set.range x)
    · exfalso; set L : ℝ := ⨆ k, x k
      have hL_lim : Tendsto x atTop (𝓝 L) := tendsto_atTop_ciSup h_strictMono.monotone hbdd
      have hL_ge : 2 ≤ L := (h_mono 0).1.trans (le_ciSup hbdd 0)
      have hcont : Continuous (fun y : ℝ ↦ y - (1 / 16 : ℝ) * e2Deriv y) := by
        dsimp only [e2Deriv]
        refine continuous_id.sub (continuous_const.mul ?_)
        exact ((continuous_const.mul continuous_id).mul
          (continuous_const.sub (continuous_id.pow 2))).div
          ((continuous_const.add (continuous_id.pow 2)).pow 3)
          (fun y ↦ pow_ne_zero 3 (e2_denom_pos y).ne')
      have hlim_succ : Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 (L - (1 / 16 : ℝ) * e2Deriv L)) := by
        have heq : (fun k ↦ x (k + 1)) = (fun y : ℝ ↦ y - (1 / 16 : ℝ) * e2Deriv y) ∘ x :=
          funext hsucc_eq
        rw [heq]; exact (hcont.tendsto L).comp hL_lim
      have hfp : L = L - (1 / 16 : ℝ) * e2Deriv L :=
        tendsto_nhds_unique (hL_lim.comp (tendsto_add_atTop_nat 1)) hlim_succ
      dsimp only [e2Deriv] at hfp
      have hden : 0 < (1 + L ^ 2) ^ 3 := pow_pos (e2_denom_pos L) 3
      have hnum : 2 * L * (1 - L ^ 2) < 0 := by nlinarith
      have hdiv : 2 * L * (1 - L ^ 2) / (1 + L ^ 2) ^ 3 < 0 := div_neg_of_neg_of_pos hnum hden
      linarith
    · rw [tendsto_atTop_atTop]; intro b; rw [not_bddAbove_iff] at hbdd
      obtain ⟨y, ⟨K, rfl⟩, hy⟩ := hbdd b
      exact ⟨K, fun k hk ↦ hy.le.trans (h_strictMono.monotone hk)⟩
  refine ⟨h_as1, h_sa, h_hodc, h_mono, h_tendsto, ?_⟩
  rintro ⟨x_star, hx_star⟩; exact not_tendsto_nhds_of_tendsto_atTop h_tendsto x_star hx_star

/-- Kurdyka–Łojasiewicz exponent inequality Eq. (8) (Definition 2, line 205) on a set
`Ω` at level `F_star` with exponent `r > 1` and constant `σ_r > 0`. -/
@[expose, nolint defsWithUnderscore]
def Erratum2SatisfiesKLOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → EReal) (Ω : Set E) (F_star r σ_r δ ε : ℝ) : Prop :=
  1 < r ∧ 0 < σ_r ∧ 0 < δ ∧ 0 < ε ∧
    ∀ y : E, Metric.infDist y Ω ≤ δ →
      (VariationalAnalysis.limitingSubdiff φ y).Nonempty → φ y ≠ ⊥ → φ y ≠ ⊤ →
      F_star < (φ y).toReal → (φ y).toReal < F_star + ε →
      (φ y).toReal - F_star ≤
        σ_r * (Metric.infDist (0 : E →L[ℝ] ℝ) (VariationalAnalysis.limitingSubdiff φ y)) ^ r

/-- Definitional unfolding of `Erratum2SatisfiesKLOn`. -/
theorem erratum2SatisfiesKLOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → EReal) (Ω : Set E) (F_star r σ_r δ ε : ℝ) :
    Erratum2SatisfiesKLOn φ Ω F_star r σ_r δ ε =
      (1 < r ∧ 0 < σ_r ∧ 0 < δ ∧ 0 < ε ∧
        ∀ y : E, Metric.infDist y Ω ≤ δ →
          (VariationalAnalysis.limitingSubdiff φ y).Nonempty → φ y ≠ ⊥ → φ y ≠ ⊤ →
          F_star < (φ y).toReal → (φ y).toReal < F_star + ε →
          (φ y).toReal - F_star ≤
            σ_r * (Metric.infDist (0 : E →L[ℝ] ℝ) (VariationalAnalysis.limitingSubdiff φ y)) ^ r) :=
  rfl

/-- Simplification equivalence for `Erratum2SatisfiesKLOn`. -/
@[simp, grind =]
theorem erratum2SatisfiesKLOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {Ω : Set E} {F_star r σ_r δ ε : ℝ} :
    Erratum2SatisfiesKLOn φ Ω F_star r σ_r δ ε ↔
      1 < r ∧ 0 < σ_r ∧ 0 < δ ∧ 0 < ε ∧
        ∀ y : E, Metric.infDist y Ω ≤ δ →
          (VariationalAnalysis.limitingSubdiff φ y).Nonempty → φ y ≠ ⊥ → φ y ≠ ⊤ →
          F_star < (φ y).toReal → (φ y).toReal < F_star + ε →
          (φ y).toReal - F_star ≤
            σ_r * (Metric.infDist (0 : E →L[ℝ] ℝ) (VariationalAnalysis.limitingSubdiff φ y)) ^ r :=
  Iff.rfl

private lemma mapClusterPt_of_subseq_tendsto {E : Type*} [TopologicalSpace E]
    {x : ℕ → E} {y : E} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hlim : Tendsto (x ∘ φ) atTop (𝓝 y)) :
    MapClusterPt y atTop x := by
  rw [mapClusterPt_iff_frequently]
  intro s hs
  refine Filter.frequently_atTop.mpr fun N ↦ ?_
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually hs)
  exact ⟨φ (max M N), (le_max_right M N).trans (hφ.id_le _), hM _ (le_max_left M N)⟩

private lemma exists_subseq_tendsto_of_mapClusterPt {E : Type*} [PseudoMetricSpace E]
    {x : ℕ → E} {y : E} (hy : MapClusterPt y atTop x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 y) := by
  have hex : ∀ (n N : ℕ), ∃ k ≥ N, dist (x k) y < (1 : ℝ) / (n + 1) := by
    intro n N
    have hfreq := mapClusterPt_iff_frequently.mp hy (Metric.ball y ((1 : ℝ) / (n + 1)))
      (Metric.ball_mem_nhds y (by positivity))
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨k, hkN, hkball⟩ := hfreq N
    exact ⟨k, hkN, Metric.mem_ball.mp hkball⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0 0))
    (fun n prev ↦ Classical.choose (hex (n + 1) (prev + 1)))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hex (n + 1) (φ n + 1))).1
  have hφ_dist : ∀ n : ℕ, dist (x (φ n)) y < (1 : ℝ) / (n + 1) := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec (hex 0 0)).2
    | succ n => exact (Classical.choose_spec (hex (n + 1) (φ n + 1))).2
  refine ⟨φ, hφ_mono, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun n hn ↦ (hφ_dist n).trans_le (le_trans ?_ hK.le)⟩
  gcongr

private lemma rpow_concave_sub_ge {r t₁ t₂ : ℝ} (hr : 1 < r) (ht₂ : 0 < t₂) (hle : t₂ ≤ t₁) :
    ((r - 1) / r) * t₁ ^ (-1 / r) * (t₁ - t₂) ≤ t₁ ^ ((r - 1) / r) - t₂ ^ ((r - 1) / r) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope (fun u : ℝ ↦ u ^ ((r - 1) / r)) hlt
      (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (ht₂.trans_le ht.1).ne')
      fun t ht ↦ ((Real.hasDerivAt_rpow_const (Or.inl (ht₂.trans ht.1).ne')
        (p := (r - 1) / r)).differentiableAt.differentiableWithinAt)
    have hc_pos : 0 < c := ht₂.trans hc.1
    have hderiv_c : deriv (fun u : ℝ ↦ u ^ ((r - 1) / r)) c = ((r - 1) / r) * c ^ (-1 / r) := by
      rw [(Real.hasDerivAt_rpow_const (Or.inl hc_pos.ne') (p := (r - 1) / r)).deriv]
      congr 2; rw [sub_div, div_self (by linarith : r ≠ 0), neg_div]; linarith
    rw [hderiv_c, eq_div_iff (sub_pos.mpr hlt).ne'] at hceq
    have hanti : t₁ ^ (-1 / r) ≤ c ^ (-1 / r) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith))
    have hα_pos : 0 < (r - 1) / r := div_pos (by linarith) (by linarith)
    have h1 : ((r - 1) / r) * t₁ ^ (-1 / r) ≤ ((r - 1) / r) * c ^ (-1 / r) :=
      mul_le_mul_of_nonneg_left hanti hα_pos.le
    have h2 := mul_le_mul_of_nonneg_right h1 (sub_pos.mpr hlt).le
    linarith

private lemma linear_rate_of_tail_recurrence {ζ : ℕ → ℝ} {C₂ : ℝ} {K₀ : ℕ}
    (hζ_nonneg : ∀ k, 0 ≤ ζ k) (hC₂ : 0 < C₂)
    (hrec : ∀ m ≥ K₀ + 1, ζ m ≤ C₂ * (ζ (m - 1) - ζ m)) :
    ∃ c₀ > (0 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ k ≥ K₀, ζ k ≤ c₀ * ρ ^ k := by
  let ρ : ℝ := C₂ / (1 + C₂)
  have hρ_pos : 0 < ρ := div_pos hC₂ (by linarith)
  have hρ_lt1 : ρ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hstep : ∀ m ≥ K₀ + 1, ζ m ≤ ρ * ζ (m - 1) := fun m hm ↦ by
    have h1 := hrec m hm
    dsimp only [ρ]; rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
  have hpow : ∀ n : ℕ, ζ (K₀ + n) ≤ ρ ^ n * ζ K₀ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hstep (K₀ + n + 1) (by omega)
      rw [Nat.add_sub_cancel] at h1
      calc ζ (K₀ + (n + 1)) = ζ (K₀ + n + 1) := by ring_nf
        _ ≤ ρ * ζ (K₀ + n) := h1
        _ ≤ ρ * (ρ ^ n * ζ K₀) := mul_le_mul_of_nonneg_left ih hρ_pos.le
        _ = ρ ^ (n + 1) * ζ K₀ := by rw [pow_succ']; ring
  let c₀ : ℝ := (ζ K₀ + 1) / ρ ^ K₀
  refine ⟨c₀, div_pos (by linarith [hζ_nonneg K₀]) (pow_pos hρ_pos K₀), ρ, ⟨hρ_pos, hρ_lt1⟩,
    fun k hk ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc ζ (K₀ + n) ≤ ρ ^ n * ζ K₀ := hpow n
    _ ≤ ρ ^ n * (ζ K₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hρ_pos.le n)
    _ = c₀ * ρ ^ (K₀ + n) := by
        dsimp only [c₀]; rw [pow_add]; field_simp [(pow_pos hρ_pos K₀).ne']

private lemma sublinear_rate_of_tail_recurrence {ζ : ℕ → ℝ} {C₁ α : ℝ} {K₀ : ℕ}
    (hζ_nonneg : ∀ k, 0 ≤ ζ k) (hζ_anti : Antitone ζ)
    (hC₁ : 0 < C₁) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hrec : ∀ m ≥ K₀ + 1, ζ m ≤ C₁ * (ζ (m - 1) - ζ m) ^ α) :
    ∃ c₁ > (0 : ℝ), ∀ k ≥ K₀ + 1, ζ k ≤ c₁ / (k : ℝ) ^ (α / (1 - α)) := by
  let β : ℝ := (1 - α) / α
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr hα.2) hα.1
  let μ₁ : ℝ := ((1 / 2 : ℝ) ^ (-β) - 1) * (ζ (K₀ + 1) + 1) ^ (-β)
  let μ₂ : ℝ := β * (2 : ℝ) ^ (-1 / α) * C₁ ^ (-1 / α)
  have hμ₁_pos : 0 < μ₁ := by
    have hhalf : (1 : ℝ) < (1 / 2 : ℝ) ^ (-β) := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      exact Real.one_lt_rpow (by norm_num) hβ_pos
    exact mul_pos (sub_pos.mpr hhalf)
      (Real.rpow_pos_of_pos (by linarith [hζ_nonneg (K₀ + 1)]) _)
  have hμ₂_pos : 0 < μ₂ :=
    mul_pos (mul_pos hβ_pos (Real.rpow_pos_of_pos two_pos _)) (Real.rpow_pos_of_pos hC₁ _)
  let μ : ℝ := min μ₁ μ₂
  have hμ_pos : 0 < μ := lt_min hμ₁_pos hμ₂_pos
  have hstep : ∀ m ≥ K₀ + 2, 0 < ζ m → μ ≤ ζ m ^ (-β) - ζ (m - 1) ^ (-β) := by
    intro m hm hm_pos
    have hm_le : ζ m ≤ ζ (m - 1) := hζ_anti (Nat.sub_le m 1)
    have hm1_pos : 0 < ζ (m - 1) := hm_pos.trans_le hm_le
    by_cases hhalf : ζ m ≤ (1 / 2) * ζ (m - 1)
    · have h1 : ((1 / 2) * ζ (m - 1)) ^ (-β) ≤ ζ m ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos hm_pos hhalf (neg_nonpos.mpr hβ_pos.le)
      rw [Real.mul_rpow (by norm_num) hm1_pos.le] at h1
      have h2 : (ζ (K₀ + 1) + 1) ^ (-β) ≤ (ζ (m - 1)) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos hm1_pos (by linarith [hζ_anti (by omega : K₀ + 1 ≤ m - 1)])
          (neg_nonpos.mpr hβ_pos.le)
      have hhalf_gt : (0 : ℝ) < (1 / 2 : ℝ) ^ (-β) - 1 := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
        linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hβ_pos]
      refine (min_le_left μ₁ μ₂).trans ?_; dsimp only [μ₁]; nlinarith
    · push Not at hhalf
      have hlt : ζ m < ζ (m - 1) := by
        have hr := hrec m (by omega); by_contra! hge
        rw [show ζ (m - 1) - ζ m = 0 by linarith, Real.zero_rpow hα.1.ne', mul_zero] at hr
        linarith
      obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope (fun u : ℝ ↦ u ^ (-β)) hlt
        (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hm_pos.trans_le ht.1).ne')
        fun t ht ↦ ((Real.hasDerivAt_rpow_const (Or.inl (hm_pos.trans ht.1).ne')
          (p := -β)).differentiableAt.differentiableWithinAt)
      have hc_pos : 0 < c := hm_pos.trans hc.1
      have hderiv_c : deriv (fun u : ℝ ↦ u ^ (-β)) c = -β * c ^ (-1 / α) := by
        rw [(Real.hasDerivAt_rpow_const (Or.inl hc_pos.ne') (p := -β)).deriv]
        congr 2; dsimp only [β]; rw [sub_div, div_self hα.1.ne', neg_div]; linarith
      rw [hderiv_c, eq_div_iff (sub_pos.mpr hlt).ne'] at hceq
      have hslope : ζ m ^ (-β) - ζ (m - 1) ^ (-β) = β * c ^ (-1 / α) * (ζ (m - 1) - ζ m) := by
        linarith
      have hhalf_rpow : (2 : ℝ) ^ (-1 / α) * ζ m ^ (-1 / α) ≤ c ^ (-1 / α) := by
        rw [← Real.mul_rpow (by norm_num) hm_pos.le]
        exact (Real.rpow_le_rpow_of_nonpos hm1_pos (by linarith)
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.1.le)).trans
          (Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le
            (div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.1.le))
      have hrec' : ζ m ^ (1 / α) ≤ C₁ ^ (1 / α) * (ζ (m - 1) - ζ m) := by
        have hr := Real.rpow_le_rpow hm_pos.le (hrec m (by omega)) (one_div_nonneg.mpr hα.1.le)
        rwa [Real.mul_rpow hC₁.le (Real.rpow_nonneg (sub_nonneg.mpr hm_le) α),
          ← Real.rpow_mul (sub_nonneg.mpr hm_le), mul_one_div_cancel hα.1.ne',
          Real.rpow_one] at hr
      have hmul_rec : C₁ ^ (-1 / α) * ζ m ^ (1 / α) ≤ ζ (m - 1) - ζ m := by
        have h1 := mul_le_mul_of_nonneg_left hrec' (Real.rpow_nonneg hC₁.le (-1 / α))
        have hcancel : C₁ ^ (-1 / α) * C₁ ^ (1 / α) = 1 := by
          rw [← Real.rpow_add hC₁, neg_div, neg_add_cancel, Real.rpow_zero]
        nlinarith [show C₁ ^ (-1 / α) * (C₁ ^ (1 / α) * (ζ (m - 1) - ζ m)) =
          (C₁ ^ (-1 / α) * C₁ ^ (1 / α)) * (ζ (m - 1) - ζ m) by ring]
      have hcancel_z : ζ m ^ (-1 / α) * ζ m ^ (1 / α) = 1 := by
        rw [← Real.rpow_add hm_pos, neg_div, neg_add_cancel, Real.rpow_zero]
      refine (min_le_right μ₁ μ₂).trans ?_; rw [hslope]; dsimp only [μ₂]
      have hstep1 : β * (2 : ℝ) ^ (-1 / α) * C₁ ^ (-1 / α) =
          β * ((2 : ℝ) ^ (-1 / α) * ζ m ^ (-1 / α)) * (C₁ ^ (-1 / α) * ζ m ^ (1 / α)) := by
        calc β * (2 : ℝ) ^ (-1 / α) * C₁ ^ (-1 / α)
            = β * (2 : ℝ) ^ (-1 / α) * C₁ ^ (-1 / α) * (ζ m ^ (-1 / α) * ζ m ^ (1 / α)) := by
              rw [hcancel_z, mul_one]
          _ = β * ((2 : ℝ) ^ (-1 / α) * ζ m ^ (-1 / α)) * (C₁ ^ (-1 / α) * ζ m ^ (1 / α)) := by
              ring
      rw [hstep1]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hhalf_rpow hβ_pos.le)
        hmul_rec (by positivity) (by positivity)
  let c₀ : ℝ := (ζ (K₀ + 1) + 1) * ((K₀ + 1 : ℝ) ^ (α / (1 - α)))
  let c₁ : ℝ := max c₀ (((K₀ + 2 : ℝ) / μ) ^ (1 / β))
  have hc₀_pos : 0 < c₀ :=
    mul_pos (by linarith [hζ_nonneg (K₀ + 1)]) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨c₁, lt_of_lt_of_le hc₀_pos (le_max_left _ _), fun k hk ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  by_cases hn0 : n = 0
  · subst hn0
    have hpos : (0 : ℝ) < ((K₀ + 1 : ℕ) : ℝ) ^ (α / (1 - α)) := by
      push_cast; exact Real.rpow_pos_of_pos (by positivity) _
    calc ζ (K₀ + 1 + 0) ≤ ζ (K₀ + 1) + 1 := by simp
      _ = c₀ / ((K₀ + 1 : ℕ) : ℝ) ^ (α / (1 - α)) := by
          dsimp only [c₀]; push_cast; field_simp [hpos.ne']
      _ ≤ c₁ / ((K₀ + 1 + 0 : ℕ) : ℝ) ^ (α / (1 - α)) := by
          simp only [add_zero]; exact div_le_div_of_nonneg_right (le_max_left _ _) hpos.le
  · by_cases hζ0 : ζ (K₀ + 1 + n) = 0
    · rw [hζ0]; exact div_nonneg (le_trans hc₀_pos.le (le_max_left _ _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · have hζm_pos : 0 < ζ (K₀ + 1 + n) := lt_of_le_of_ne (hζ_nonneg _) (Ne.symm hζ0)
      have hsum_pos : ∀ j ≤ n, (j : ℝ) * μ ≤ ζ (K₀ + 1 + j) ^ (-β) := by
        intro j hjn; induction j with
        | zero =>
          simp only [CharP.cast_eq_zero, zero_mul, add_zero]
          exact Real.rpow_nonneg (hζ_nonneg _) _
        | succ j ih =>
          have hj_pos : 0 < ζ (K₀ + 1 + (j + 1)) := hζm_pos.trans_le (hζ_anti (by omega))
          have hs := hstep (K₀ + 1 + (j + 1)) (by omega) hj_pos
          rw [show K₀ + 1 + (j + 1) - 1 = K₀ + 1 + j by omega] at hs
          push_cast; linarith [ih (by omega)]
      have hk_pos : (0 : ℝ) < ((K₀ + 1 + n : ℕ) : ℝ) := by positivity
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
      have hlin : ((K₀ + 1 + n : ℕ) : ℝ) * (μ / (K₀ + 2 : ℝ)) ≤ ζ (K₀ + 1 + n) ^ (-β) := by
        have hratio : ((K₀ + 1 + n : ℕ) : ℝ) / (K₀ + 2 : ℝ) ≤ (n : ℝ) := by
          rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) K₀]
        calc ((K₀ + 1 + n : ℕ) : ℝ) * (μ / (K₀ + 2 : ℝ))
            = (((K₀ + 1 + n : ℕ) : ℝ) / (K₀ + 2 : ℝ)) * μ := by ring
          _ ≤ (n : ℝ) * μ := mul_le_mul_of_nonneg_right hratio hμ_pos.le
          _ ≤ ζ (K₀ + 1 + n) ^ (-β) := hsum_pos n le_rfl
      have hpow_inv := Real.rpow_le_rpow
        (mul_nonneg hk_pos.le (div_nonneg hμ_pos.le (by positivity))) hlin
        (one_div_nonneg.mpr hβ_pos.le)
      have hcancel_b : -β * (1 / β) = -1 := by rw [neg_mul, one_div, mul_inv_cancel₀ hβ_pos.ne']
      rw [← Real.rpow_mul hζm_pos.le, hcancel_b, Real.rpow_neg_one,
        Real.mul_rpow hk_pos.le (div_nonneg hμ_pos.le (by positivity)),
        Real.div_rpow hμ_pos.le (by positivity)] at hpow_inv
      have h1β : 1 / β = α / (1 - α) := by dsimp only [β]; rw [one_div_div]
      rw [h1β] at hpow_inv
      have hden_pos : (0 : ℝ) < ((K₀ + 1 + n : ℕ) : ℝ) ^ (α / (1 - α)) :=
        Real.rpow_pos_of_pos hk_pos _
      have hnum_pos : (0 : ℝ) < μ ^ (α / (1 - α)) := Real.rpow_pos_of_pos hμ_pos _
      have hK2_pos : (0 : ℝ) < (K₀ + 2 : ℝ) ^ (α / (1 - α)) :=
        Real.rpow_pos_of_pos (by positivity) _
      rw [inv_eq_one_div,
        le_one_div (mul_pos hden_pos (div_pos hnum_pos hK2_pos)) hζm_pos] at hpow_inv
      calc ζ (K₀ + 1 + n)
          ≤ 1 / (((K₀ + 1 + n : ℕ) : ℝ) ^ (α / (1 - α)) *
              (μ ^ (α / (1 - α)) / (K₀ + 2 : ℝ) ^ (α / (1 - α)))) := hpow_inv
        _ = ((K₀ + 2 : ℝ) ^ (α / (1 - α)) / μ ^ (α / (1 - α))) /
              ((K₀ + 1 + n : ℕ) : ℝ) ^ (α / (1 - α)) := by
            field_simp [hden_pos.ne', hnum_pos.ne', hK2_pos.ne']
        _ ≤ c₁ / ((K₀ + 1 + n : ℕ) : ℝ) ^ (α / (1 - α)) := by
            refine div_le_div_of_nonneg_right ?_ hden_pos.le
            have hrew : ((K₀ + 2 : ℝ) ^ (α / (1 - α)) / μ ^ (α / (1 - α))) =
                (((K₀ + 2 : ℝ) / μ) ^ (1 / β)) := by
              rw [h1β, Real.div_rpow (by positivity) hμ_pos.le]
            rw [hrew]; exact le_max_right _ _

private lemma tendsto_subseq_pred {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {y : E} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hy_lim : Tendsto (x ∘ φ) atTop (𝓝 y))
    (hstep_lim : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0)) :
    Tendsto (x ∘ fun n ↦ φ (n + 1) - 1) atTop (𝓝 y) := by
  let φ' : ℕ → ℕ := fun n ↦ φ (n + 1)
  let m : ℕ → ℕ := fun n ↦ φ' n - 1
  have hφ'_mono : StrictMono φ' :=
    hφ.comp (strictMono_nat_of_lt_succ fun n ↦ Nat.lt_succ_self (n + 1))
  have hy'_lim : Tendsto (x ∘ φ') atTop (𝓝 y) :=
    hy_lim.comp ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id)
  have hsucc : ∀ n, φ' n = m n + 1 := fun n ↦ by
    have : 1 ≤ φ' n := Nat.one_le_of_lt (hφ (Nat.succ_pos n))
    dsimp only [m]; omega
  have hsub_lim : Tendsto (fun n ↦ x (φ' n) - x (m n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have heq : (fun n ↦ ‖x (φ' n) - x (m n)‖) =
        (fun k ↦ ‖x (k + 1) - x k‖) ∘ m := funext fun n ↦ by rw [hsucc n]; rfl
    rw [heq]; refine hstep_lim.comp (StrictMono.tendsto_atTop fun i j hij ↦ ?_)
    have hlt := hφ'_mono hij; rw [hsucc i, hsucc j] at hlt
    exact Nat.lt_of_add_lt_add_right hlt
  have hsub : Tendsto (x ∘ m) atTop (𝓝 (y - 0)) := by
    convert hy'_lim.sub hsub_lim using 1; ext n; simp [m]
  rwa [sub_zero] at hsub

private lemma limit_eq_of_const_on_clusterSet {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ} {L_p L_q M_p M_q F_lim F_star : ℝ}
    {x : ℕ → E} {y₀ : E} {φ₀ : ℕ → ℕ}
    (h_as1 : Assumption1 f ψ g p q L_p L_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x)
    (hF_tendsto : Tendsto (fun k ↦ (dcObj f ψ g (x k)).toReal) atTop (𝓝 F_lim))
    (hstep_lim : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0))
    (hφ₀_mono : StrictMono φ₀) (hy₀_lim : Tendsto (x ∘ φ₀) atTop (𝓝 y₀))
    (hF_star_y₀ : (dcObj f ψ g y₀).toReal = F_star) : F_lim = F_star := by
  let Fseq : ℕ → ℝ := fun k ↦ (dcObj f ψ g (x k)).toReal
  have hψy₀ : ψ y₀ ≠ ⊤ := h_as1.hψ_dom_closed.mem_of_tendsto hy₀_lim
    (Eventually.of_forall fun n ↦ hx.psi_ne_top (φ₀ n))
  refine le_antisymm ?_ ?_
  · let φ₀' : ℕ → ℕ := fun n ↦ φ₀ (n + 1)
    have hφ₀'_mono : StrictMono φ₀' :=
      hφ₀_mono.comp (strictMono_nat_of_lt_succ fun n ↦ Nat.lt_succ_self (n + 1))
    let m₀ : ℕ → ℕ := fun n ↦ φ₀' n - 1
    have hφ₀'_succ : ∀ n, φ₀' n = m₀ n + 1 := fun n ↦ by
      have : 1 ≤ φ₀' n := Nat.one_le_of_lt (hφ₀_mono (Nat.succ_pos n))
      dsimp only [m₀]; omega
    have hy₀'_lim : Tendsto (x ∘ φ₀') atTop (𝓝 y₀) :=
      hy₀_lim.comp ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id)
    have hm₀_lim : Tendsto (x ∘ m₀) atTop (𝓝 y₀) :=
      tendsto_subseq_pred hφ₀_mono hy₀_lim hstep_lim
    let ξ : ℕ → E →L[ℝ] ℝ :=
      fun n ↦ -fderiv ℝ (hoDcSmoothModel f g p q M_p M_q (x (m₀ n))) (x (φ₀' n))
    have hξ_mem : ∀ n, ξ n ∈ VariationalAnalysis.limitingSubdiff ψ (x (φ₀' n)) := fun n ↦ by
      have hm_fun : hoDcModel f ψ g p q M_p M_q (x (m₀ n)) =
          fun z ↦ ψ z + ((hoDcSmoothModel f g p q M_p M_q (x (m₀ n)) z : ℝ) : EReal) :=
        funext fun z ↦ by rw [hoDcModel_def, add_comm]
      have hm_cd : ContDiffAt ℝ 1 (hoDcSmoothModel f g p q M_p M_q (x (m₀ n))) (x (φ₀' n)) :=
        (contDiff_hoDcSmoothModel f g h_as1.hp h_as1.hq M_p M_q (x (m₀ n))).contDiffAt
      have hst := hx.2.1 (m₀ n)
      rw [← hφ₀'_succ n, isStationaryPoint_iff, hm_fun,
        VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hm_cd, zero_sub] at hst
      exact hst
    have hineq : ∀ n : ℕ,
        Fseq (φ₀' n) + ξ n (y₀ - x (φ₀' n)) ≤
          f (x (φ₀' n)) - g (x (φ₀' n)) + (ψ y₀).toReal := fun n ↦ by
      have hmem_sub : ξ n ∈
          TauCeti.subdifferential (VariationalAnalysis.evalPairing E) ψ (x (φ₀' n)) := by
        rw [← VariationalAnalysis.limitingSubdiff_eq_subdifferential_of_convex_epigraph
          h_as1.hψ_convex]
        exact hξ_mem n
      have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
        (VariationalAnalysis.evalPairing E) hmem_sub hψy₀
      simp only [VariationalAnalysis.evalPairing_apply] at hsub
      dsimp only [Fseq]
      rw [toReal_dcObj (h_as1.hψ_ne_bot _) (hx.psi_ne_top (φ₀' n))]
      linarith
    have hξ_lim :
        Tendsto ξ atTop (𝓝 (-fderiv ℝ (hoDcSmoothModel f g p q M_p M_q y₀) y₀)) := by
      have hcont := continuous_fderiv_hoDcSmoothModel_uncurry h_as1.hp h_as1.hq M_p M_q
        h_as1.hf_contDiff h_as1.hg_contDiff
      have hpair : Tendsto (fun n ↦ (x (φ₀' n), x (m₀ n))) atTop (𝓝 (y₀, y₀)) :=
        hy₀'_lim.prodMk_nhds hm₀_lim
      exact ((hcont.tendsto (y₀, y₀)).comp hpair).neg
    have hpair_lim : Tendsto (fun n ↦ ξ n (y₀ - x (φ₀' n))) atTop (𝓝 0) := by
      have hnorm : Tendsto (fun n ↦ ‖ξ n‖ * ‖y₀ - x (φ₀' n)‖) atTop (𝓝 0) := by
        simpa using hξ_lim.norm.mul ((tendsto_const_nhds (x := y₀)).sub hy₀'_lim).norm
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (ξ n).le_opNorm _) hnorm)
    have hlhs_lim :
        Tendsto (fun n ↦ Fseq (φ₀' n) + ξ n (y₀ - x (φ₀' n))) atTop (𝓝 F_lim) := by
      simpa using (hF_tendsto.comp hφ₀'_mono.tendsto_atTop).add hpair_lim
    have hrhs_lim :
        Tendsto (fun n ↦ f (x (φ₀' n)) - g (x (φ₀' n)) + (ψ y₀).toReal) atTop
          (𝓝 (dcObj f ψ g y₀).toReal) := by
      have hfg : Tendsto (fun n ↦ f (x (φ₀' n)) - g (x (φ₀' n))) atTop (𝓝 (f y₀ - g y₀)) :=
        ((h_as1.hf_contDiff.continuous.sub h_as1.hg_contDiff.continuous).tendsto y₀).comp
          hy₀'_lim
      rw [toReal_dcObj (h_as1.hψ_ne_bot y₀) hψy₀]
      exact hfg.add tendsto_const_nhds
    rw [← hF_star_y₀]
    exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hineq)
  · by_contra! hlt
    rw [← hF_star_y₀, toReal_dcObj (h_as1.hψ_ne_bot y₀) hψy₀] at hlt
    set c : ℝ := (F_lim - (f y₀ - g y₀) + (ψ y₀).toReal) / 2
    have hc_gt : F_lim - (f y₀ - g y₀) < c := by dsimp only [c]; linarith
    have hc_lt : (c : EReal) < ψ y₀ := by
      rw [← EReal.coe_toReal hψy₀ (h_as1.hψ_ne_bot y₀), EReal.coe_lt_coe_iff]
      dsimp only [c]; linarith
    let η : ℝ := (c - (F_lim - (f y₀ - g y₀))) / 2
    have hη : 0 < η := half_pos (sub_pos.mpr hc_gt)
    have hev1 : ∀ᶠ n in atTop, (c : EReal) < ψ (x (φ₀ n)) :=
      hy₀_lim.eventually ((h_as1.hψ_lsc.isOpen_preimage (c : EReal)).mem_nhds hc_lt)
    have hcont_fg : Continuous (fun z : E ↦ f z - g z) :=
      h_as1.hf_contDiff.continuous.sub h_as1.hg_contDiff.continuous
    have hev2 : ∀ᶠ n in atTop, (f y₀ - g y₀) - η < f (x (φ₀ n)) - g (x (φ₀ n)) :=
      ((hcont_fg.tendsto y₀).comp hy₀_lim).eventually (Ioi_mem_nhds (by linarith))
    have hev3 : ∀ᶠ n in atTop, Fseq (φ₀ n) < F_lim + η :=
      (hF_tendsto.comp hφ₀_mono.tendsto_atTop).eventually (Iio_mem_nhds (by linarith))
    obtain ⟨n, h1, h2, h3⟩ := (hev1.and (hev2.and hev3)).exists
    rw [← EReal.coe_toReal (hx.psi_ne_top (φ₀ n)) (h_as1.hψ_ne_bot _),
      EReal.coe_lt_coe_iff] at h1
    have hFn : Fseq (φ₀ n) = f (x (φ₀ n)) - g (x (φ₀ n)) + (ψ (x (φ₀ n))).toReal :=
      toReal_dcObj (h_as1.hψ_ne_bot _) (hx.psi_ne_top (φ₀ n))
    dsimp only [η] at h2 h3; linarith

private lemma isStationaryPoint_of_mapClusterPt_hodc {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ} {L_p L_q M_p M_q F_lim : ℝ}
    {x : ℕ → E} {y : E}
    (h_as1 : Assumption1 f ψ g p q L_p L_q) (hx : IsHODCSequence f ψ g p q M_p M_q x)
    (hF_tendsto : Tendsto (fun k ↦ (dcObj f ψ g (x k)).toReal) atTop (𝓝 F_lim))
    (hstep_lim : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0))
    (hy : MapClusterPt y atTop x) (hFy : (dcObj f ψ g y).toReal = F_lim) :
    IsStationaryPoint (dcObj f ψ g) y := by
  obtain ⟨φ, hφ_mono, hy_lim⟩ := exists_subseq_tendsto_of_mapClusterPt hy
  have hψy : ψ y ≠ ⊤ := h_as1.hψ_dom_closed.mem_of_tendsto hy_lim
    (Eventually.of_forall fun n ↦ hx.psi_ne_top (φ n))
  let φ' : ℕ → ℕ := fun n ↦ φ (n + 1)
  have hφ'_mono : StrictMono φ' :=
    hφ_mono.comp (strictMono_nat_of_lt_succ fun n ↦ Nat.lt_succ_self (n + 1))
  have hy'_lim : Tendsto (x ∘ φ') atTop (𝓝 y) :=
    hy_lim.comp ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id)
  let m_seq : ℕ → ℕ := fun n ↦ φ' n - 1
  have hφ'_succ : ∀ n, φ' n = m_seq n + 1 := fun n ↦ by
    have : 1 ≤ φ' n := Nat.one_le_of_lt (hφ_mono (Nat.succ_pos n))
    dsimp only [m_seq]; omega
  have hm_lim : Tendsto (x ∘ m_seq) atTop (𝓝 y) :=
    tendsto_subseq_pred hφ_mono hy_lim hstep_lim
  have hf_cd1 : ContDiff ℝ 1 f := h_as1.hf_contDiff.of_le (by exact_mod_cast h_as1.hp)
  have hg_cd1 : ContDiff ℝ 1 g := h_as1.hg_contDiff.of_le (by exact_mod_cast h_as1.hq)
  let η_seq : ℕ → E →L[ℝ] ℝ := fun n ↦
    fderiv ℝ f (x (φ' n)) - fderiv ℝ g (x (φ' n)) -
      fderiv ℝ (hoDcSmoothModel f g p q M_p M_q (x (m_seq n))) (x (φ' n))
  have hη_mem : ∀ n, η_seq n ∈ VariationalAnalysis.limitingSubdiff (dcObj f ψ g) (x (φ' n)) :=
    fun n ↦ by
      have hstep_n := hx.2.1 (m_seq n)
      rw [← hφ'_succ n] at hstep_n
      exact fderiv_sub_fderiv_hoDcSmoothModel_mem_limitingSubdiff_dcObj h_as1.hp h_as1.hq
        hf_cd1.contDiffAt hg_cd1.contDiffAt hstep_n
  have hη_lim : Tendsto η_seq atTop (𝓝 (0 : E →L[ℝ] ℝ)) := by
    have h1 : Tendsto (fun n ↦ fderiv ℝ f (x (φ' n))) atTop (𝓝 (fderiv ℝ f y)) :=
      ((hf_cd1.continuous_fderiv one_ne_zero).tendsto y).comp hy'_lim
    have h2 : Tendsto (fun n ↦ fderiv ℝ g (x (φ' n))) atTop (𝓝 (fderiv ℝ g y)) :=
      ((hg_cd1.continuous_fderiv one_ne_zero).tendsto y).comp hy'_lim
    have h3 : Tendsto (fun n ↦
        fderiv ℝ (hoDcSmoothModel f g p q M_p M_q (x (m_seq n))) (x (φ' n))) atTop
        (𝓝 (fderiv ℝ f y - fderiv ℝ g y)) := by
      have hjoint := ((continuous_fderiv_hoDcSmoothModel_uncurry h_as1.hp h_as1.hq M_p M_q
        h_as1.hf_contDiff h_as1.hg_contDiff).tendsto (y, y)).comp (hy'_lim.prodMk_nhds hm_lim)
      rwa [fderiv_hoDcSmoothModel_self h_as1.hp h_as1.hq M_p M_q
        h_as1.hf_contDiff.contDiffAt h_as1.hg_contDiff.contDiffAt] at hjoint
    simpa [η_seq] using (h1.sub h2).sub h3
  have hval_lim : Tendsto (fun n ↦ (dcObj f ψ g (x (φ' n))).toReal) atTop
      (𝓝 (dcObj f ψ g y).toReal) := by
    rw [hFy]; exact hF_tendsto.comp hφ'_mono.tendsto_atTop
  exact VariationalAnalysis.mem_limitingSubdiff_of_tendsto
    (dcObj_ne_bot (h_as1.hψ_ne_bot y)) ((dcObj_ne_top_iff f ψ g y).mpr hψy)
    hη_mem hy'_lim hval_lim hη_lim

/-- **Sharp repair of Theorem 5.2 (line 503)**:
Under `Assumption1`, Algorithm HO-DC with `M_p > L_p` and `M_q > L_q`, boundedness of the
sequence `(x_k)_{k ≥ 0}` (`Bornology.IsBounded (Set.range x)`), constant finite value `F_star` on
the limit-point set `Ω = {y | MapClusterPt y atTop x}`, and the KL exponent inequality
Eq. (8) with `r > 1`, the whole sequence `(x_k)_{k ≥ 0}` converges to a stationary point
`x_star` of `F` with sublinear rate when `(r - 1) * min p q < 1` and linear rate when
`1 ≤ (r - 1) * min p q`. -/
theorem erratum2_theorem4_repair {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ} {L_p L_q M_p M_q F_star r σ_r δ ε : ℝ}
    {x : ℕ → E}
    (h_as1 : Assumption1 f ψ g p q L_p L_q) (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x) (hbdd : Bornology.IsBounded (Set.range x))
    (hF_star : ∀ y ∈ {z : E | MapClusterPt z atTop x}, (dcObj f ψ g y).toReal = F_star)
    (hkl : Erratum2SatisfiesKLOn (dcObj f ψ g) {z : E | MapClusterPt z atTop x}
      F_star r σ_r δ ε) :
    ∃ x_star : E,
      Tendsto x atTop (𝓝 x_star) ∧
      IsStationaryPoint (dcObj f ψ g) x_star ∧
      (((r - 1) * (min p q : ℝ) < 1 →
        ∃ c₁ > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀,
          ‖x k - x_star‖ ≤
            c₁ / (k : ℝ) ^ (((r - 1) * (min p q : ℝ)) /
              (1 - (r - 1) * (min p q : ℝ)))) ∧
      (1 ≤ (r - 1) * (min p q : ℝ) →
        ∃ c₀ > (0 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ K₀ : ℕ, ∀ k ≥ K₀,
          ‖x k - x_star‖ ≤ c₀ * ρ ^ k)) := by
  let Ω : Set E := {z : E | MapClusterPt z atTop x}
  let Fseq : ℕ → ℝ := fun k ↦ (dcObj f ψ g (x k)).toReal
  let a : ℝ := (M_p - L_p) / ((p + 1).factorial : ℝ)
  let b : ℝ := (M_q - L_q) / ((q + 1).factorial : ℝ)
  have ha : 0 < a := div_pos (sub_pos.mpr hMp) (Nat.cast_pos.mpr (Nat.factorial_pos (p + 1)))
  have hb : 0 < b := div_pos (sub_pos.mpr hMq) (Nat.cast_pos.mpr (Nat.factorial_pos (q + 1)))
  have hdesc_all : ∀ k : ℕ,
      a * ‖x (k + 1) - x k‖ ^ (p + 1) + b * ‖x (k + 1) - x k‖ ^ (q + 1) ≤
        Fseq k - Fseq (k + 1) := fun k ↦
    two_term_descent_toReal h_as1 (hx.psi_ne_top k) (hx.2.2 k)
  have hF_anti : Antitone Fseq := antitone_nat_of_succ_le fun k ↦ by
    have h1 := hdesc_all k
    have h2 : 0 ≤ a * ‖x (k + 1) - x k‖ ^ (p + 1) + b * ‖x (k + 1) - x k‖ ^ (q + 1) := by
      positivity
    linarith
  obtain ⟨F_lb, hF_lb⟩ := h_as1.exists_lowerBound
  have hF_bdd : BddBelow (Set.range Fseq) := ⟨F_lb, by
    rintro _ ⟨k, rfl⟩; exact hF_lb (x k) (hx.psi_ne_top k)⟩
  set F_lim : ℝ := ⨅ k, Fseq k
  have hF_tendsto : Tendsto Fseq atTop (𝓝 F_lim) := tendsto_atTop_ciInf hF_anti hF_bdd
  have hF_ge_lim : ∀ k, F_lim ≤ Fseq k := fun k ↦ ciInf_le hF_bdd k
  let K : Set E := closure (Set.range x)
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hΩ_sub_K : Ω ⊆ K := fun y hy ↦ by
    rw [mem_closure_iff_clusterPt]
    exact ClusterPt.mono hy (Filter.le_principal_iff.mpr
      (Filter.mem_map.mpr (Filter.Eventually.of_forall Set.mem_range_self)))
  have hΩ_comp : IsCompact Ω := hK_comp.of_isClosed_subset isClosed_setOfPred_clusterPt hΩ_sub_K
  obtain ⟨y₀, _, φ₀, hφ₀_mono, hy₀_lim⟩ :=
    hK_comp.tendsto_subseq (fun k ↦ subset_closure (Set.mem_range_self k))
  have hy₀_mem : y₀ ∈ Ω := mapClusterPt_of_subseq_tendsto hφ₀_mono hy₀_lim
  have hdist_Ω : Tendsto (fun k ↦ Metric.infDist (x k) Ω) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro η hη; by_contra! hfail
    choose ψ_idx hψ_ge hψ_dist using fun n : ℕ ↦ hfail n
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hψ_dist
    let φ : ℕ → ℕ := Nat.rec (ψ_idx 0) (fun _ prev ↦ ψ_idx (prev + 1))
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_succ_le (hψ_ge (φ n + 1))
    have hφ_dist : ∀ n, η ≤ Metric.infDist (x (φ n)) Ω := fun n ↦ by
      cases n with | zero => exact hψ_dist 0 | succ n => exact hψ_dist (φ n + 1)
    obtain ⟨y, _, θ, hθ_mono, hy_lim⟩ :=
      hK_comp.tendsto_subseq (fun n ↦ subset_closure (Set.mem_range_self (φ n)))
    have hy_mem : y ∈ Ω := mapClusterPt_of_subseq_tendsto (hφ_mono.comp hθ_mono) hy_lim
    have hdist_lim : Tendsto (fun n ↦ Metric.infDist (x (φ (θ n))) Ω) atTop
        (𝓝 (Metric.infDist y Ω)) := ((Metric.continuous_infDist_pt Ω).tendsto y).comp hy_lim
    rw [Metric.infDist_zero_of_mem hy_mem] at hdist_lim
    have hle0 : η ≤ 0 := ge_of_tendsto hdist_lim (Eventually.of_forall fun n ↦ hφ_dist (θ n))
    linarith
  have hstep_lim : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    have hdiff_lim : Tendsto (fun k ↦ Fseq k - Fseq (k + 1)) atTop (𝓝 0) := by
      simpa using hF_tendsto.sub (hF_tendsto.comp (tendsto_add_atTop_nat 1))
    have hpow_lim : Tendsto (fun k ↦ ‖x (k + 1) - x k‖ ^ (p + 1)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hdiff_lim.const_mul a⁻¹)
        (fun k ↦ pow_nonneg (norm_nonneg _) _) (fun k ↦ ?_)
      have h1 := hdesc_all k; have h2 : 0 ≤ b * ‖x (k + 1) - x k‖ ^ (q + 1) := by positivity
      rw [inv_mul_eq_div, le_div_iff₀' ha]; linarith
    rw [Metric.tendsto_atTop] at hpow_lim ⊢; intro η hη
    obtain ⟨K₁, hK₁⟩ := hpow_lim (η ^ (p + 1)) (pow_pos hη _)
    refine ⟨K₁, fun k hk ↦ ?_⟩
    have h1 := hK₁ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]; by_contra! hge
    exact not_lt_of_ge (pow_le_pow_left₀ hη.le hge (p + 1)) h1
  have hF_eq_lim : F_lim = F_star :=
    limit_eq_of_const_on_clusterSet h_as1 hx hF_tendsto hstep_lim hφ₀_mono hy₀_lim
      (hF_star y₀ hy₀_mem)
  have hstat_Ω : ∀ y ∈ Ω, IsStationaryPoint (dcObj f ψ g) y := fun y hy ↦
    isStationaryPoint_of_mapClusterPt_hodc h_as1 hx hF_tendsto hstep_lim hy
      ((hF_star y hy).trans hF_eq_lim.symm)
  by_cases hex_eq : ∃ k₀ : ℕ, Fseq k₀ = F_star
  · obtain ⟨k₀, hk₀⟩ := hex_eq
    have hconst_tail : ∀ k ≥ k₀, x k = x k₀ := by
      have hstep0 : ∀ m ≥ k₀, x (m + 1) = x m := fun m hm ↦ by
        have hFm_le : Fseq m ≤ Fseq k₀ := hF_anti hm
        have hFm1_ge : F_star ≤ Fseq (m + 1) := hF_eq_lim ▸ hF_ge_lim (m + 1)
        have h1 := hdesc_all m; have h2 : 0 ≤ b * ‖x (m + 1) - x m‖ ^ (q + 1) := by positivity
        have hpow0 : ‖x (m + 1) - x m‖ ^ (p + 1) ≤ 0 := by nlinarith
        exact sub_eq_zero.mp (norm_eq_zero.mp
          (eq_zero_of_pow_eq_zero (le_antisymm hpow0 (pow_nonneg (norm_nonneg _) _))))
      intro k hk; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [← Nat.add_assoc, hstep0 (k₀ + n) (Nat.le_add_right k₀ n), ih (Nat.le_add_right k₀ n)]
    have hx_lim : Tendsto x atTop (𝓝 (x k₀)) := tendsto_atTop_of_eventually_const hconst_tail
    refine ⟨x k₀, hx_lim, hstat_Ω (x k₀) hx_lim.mapClusterPt, ?_, ?_⟩
    · intro _; refine ⟨1, zero_lt_one, k₀ + 1, fun k hk ↦ ?_⟩
      rw [hconst_tail k (by omega), sub_self, norm_zero]
      exact div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    · intro _; refine ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, k₀, fun k hk ↦ ?_⟩
      rw [hconst_tail k hk, sub_self, norm_zero]; positivity
  · push Not at hex_eq
    have hF_gt : ∀ k : ℕ, F_star < Fseq k := fun k ↦
      lt_of_le_of_ne (hF_eq_lim ▸ hF_ge_lim k) (Ne.symm (hex_eq k))
    rcases hkl with ⟨hr, hσr, hδ, hε, hkl_ineq⟩
    have hF_to_Fstar : Tendsto Fseq atTop (𝓝 F_star) := hF_eq_lim ▸ hF_tendsto
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
      ((hdist_Ω.eventually (Iic_mem_nhds hδ)).and
        (hF_to_Fstar.eventually (Iio_mem_nhds (by linarith : F_star < F_star + ε))))
    obtain ⟨R, hR⟩ := hbdd.exists_norm_le
    let C_x : ℝ := 2 * max R 0
    have hstep_bound : ∀ k, ‖x (k + 1) - x k‖ ≤ C_x := fun k ↦ by
      have h1 : ‖x (k + 1)‖ ≤ max R 0 := (hR _ (Set.mem_range_self (k + 1))).trans (le_max_left _ _)
      have h2 : ‖x k‖ ≤ max R 0 := (hR _ (Set.mem_range_self k)).trans (le_max_left _ _)
      linarith [norm_sub_le (x (k + 1)) (x k)]
    let s : ℕ := min p q
    have hs1 : 1 ≤ s := le_min h_as1.hp h_as1.hq
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
    let c_s : ℝ := if p ≤ q then a else b
    have hcs_pos : 0 < c_s := by dsimp only [c_s]; split_ifs <;> assumption
    have hcs_desc : ∀ k : ℕ, c_s * ‖x (k + 1) - x k‖ ^ (s + 1) ≤ Fseq k - Fseq (k + 1) := fun k ↦ by
      have h1 := hdesc_all k; dsimp only [s, c_s]
      by_cases hpq : p ≤ q
      · rw [min_eq_left hpq]; simp only [hpq, ↓reduceIte]
        have h2 : 0 ≤ b * ‖x (k + 1) - x k‖ ^ (q + 1) := by positivity
        linarith
      · have hqp : q ≤ p := by omega
        rw [min_eq_right hqp]; simp only [hpq, ↓reduceIte]
        have h2 : 0 ≤ a * ‖x (k + 1) - x k‖ ^ (p + 1) := by positivity
        linarith
    let C_grad : ℝ := erratum1GradConst p q L_p L_q M_p M_q C_x
    have hC_grad_nonneg : 0 ≤ C_grad := by
      have hLp : 0 ≤ L_p := h_as1.hf_lip.nonneg
      have hLq : 0 ≤ L_q := h_as1.hg_lip.nonneg
      have hMp0 : 0 ≤ M_p := by linarith
      have hMq0 : 0 ≤ M_q := by linarith
      have hCx0 : 0 ≤ C_x := by dsimp only [C_x]; positivity
      have hpf : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
      have hqf : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
      have hterm : 0 ≤ ((L_p + M_p) / (p.factorial : ℝ)) * C_x ^ ((p : ℤ) - (q : ℤ)) +
          (L_q + M_q) / (q.factorial : ℝ) := by
        have : 0 ≤ C_x ^ ((p : ℤ) - (q : ℤ)) := zpow_nonneg hCx0 _; positivity
      exact hterm.trans (le_max_left _ _)
    let C' : ℝ := C_grad / c_s
    have hC'_nonneg : 0 ≤ C' := div_nonneg hC_grad_nonneg hcs_pos.le
    let κ : ℝ → ℝ := fun t ↦ σ_r ^ (1 / r) * (r / (r - 1)) * t ^ ((r - 1) / r)
    have hκ_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ κ t := fun t ht ↦ by
      dsimp only [κ]
      have : 0 ≤ σ_r ^ (1 / r) := Real.rpow_nonneg hσr.le _
      have : 0 ≤ t ^ ((r - 1) / r) := Real.rpow_nonneg ht _; positivity
    let d : ℕ → ℝ := fun k ↦ ‖x (k + 1) - x k‖
    have hd_nonneg : ∀ k, 0 ≤ d k := fun k ↦ norm_nonneg _
    have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
    have hstep_lin : ∀ k ≥ K₀ + 1,
        ((s + 1 : ℕ) : ℝ) * d k ≤
          C' * (κ (Fseq k - F_star) - κ (Fseq (k + 1) - F_star)) + (s : ℝ) * d (k - 1) := by
      intro k hk; obtain ⟨hk_dist, hk_val⟩ := hK₀ k (by omega)
      have hFk_pos : 0 < Fseq k - F_star := sub_pos.mpr (hF_gt k)
      have hFk1_pos : 0 < Fseq (k + 1) - F_star := sub_pos.mpr (hF_gt (k + 1))
      have heq_k : (k - 1) + 1 = k := by omega
      have hne_k : (VariationalAnalysis.limitingSubdiff (dcObj f ψ g) (x k)).Nonempty := by
        rw [← heq_k]
        exact hx.nonempty_limitingSubdiff_dcObj_succ h_as1.hp h_as1.hq h_as1.hf_contDiff
          h_as1.hg_contDiff (k - 1)
      have hkl1 := hkl_ineq (x k) hk_dist hne_k (dcObj_ne_bot (h_as1.hψ_ne_bot _))
        ((dcObj_ne_top_iff f ψ g _).mpr (hx.psi_ne_top k)) (hF_gt k) hk_val
      have hr_pos : 0 < r := by linarith
      have hrpow := Real.rpow_le_rpow hFk_pos.le hkl1 (one_div_nonneg.mpr hr_pos.le)
      rw [Real.mul_rpow hσr.le (Real.rpow_nonneg Metric.infDist_nonneg r),
        ← Real.rpow_mul Metric.infDist_nonneg, mul_one_div_cancel hr_pos.ne',
        Real.rpow_one] at hrpow
      have hmul := mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hFk_pos.le (-1 / r))
      have hcancel : (Fseq k - F_star) ^ (-1 / r) * (Fseq k - F_star) ^ (1 / r) = 1 := by
        rw [← Real.rpow_add hFk_pos, neg_div, neg_add_cancel, Real.rpow_zero]
      have hs_bound : Metric.infDist (0 : E →L[ℝ] ℝ)
          (VariationalAnalysis.limitingSubdiff (dcObj f ψ g) (x k)) ≤ C_grad * d (k - 1) ^ s := by
        have h1 : Metric.infDist (0 : E →L[ℝ] ℝ)
            (VariationalAnalysis.limitingSubdiff (dcObj f ψ g) (x (k - 1 + 1))) ≤
            C_grad * d (k - 1) ^ s :=
          subgradient_bound_succ h_as1 hMp hMq hx hstep_bound (k - 1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h1; exact h1
      have hkl_k : 1 ≤ σ_r ^ (1 / r) * (Fseq k - F_star) ^ (-1 / r) *
          (C_grad * d (k - 1) ^ s) :=
        (by linarith : 1 ≤ σ_r ^ (1 / r) * (Fseq k - F_star) ^ (-1 / r) *
            Metric.infDist (0 : E →L[ℝ] ℝ)
              (VariationalAnalysis.limitingSubdiff (dcObj f ψ g) (x k))).trans
          (mul_le_mul_of_nonneg_left hs_bound (by positivity))
      have hconc := rpow_concave_sub_ge (t₁ := Fseq k - F_star) hr hFk1_pos
        (by linarith [hF_anti (Nat.le_succ k)])
      have hκ_diff : σ_r ^ (1 / r) * (Fseq k - F_star) ^ (-1 / r) * (Fseq k - Fseq (k + 1)) ≤
          κ (Fseq k - F_star) - κ (Fseq (k + 1) - F_star) := by
        dsimp only [κ]
        have hmul2 := mul_le_mul_of_nonneg_left hconc
          (mul_nonneg (Real.rpow_nonneg hσr.le (1 / r))
            (div_nonneg hr_pos.le (sub_nonneg.mpr hr.le)))
        have hcoeff_eq : σ_r ^ (1 / r) * (r / (r - 1)) *
            (((r - 1) / r) * (Fseq k - F_star) ^ (-1 / r) *
              ((Fseq k - F_star) - (Fseq (k + 1) - F_star))) =
            σ_r ^ (1 / r) * (Fseq k - F_star) ^ (-1 / r) * (Fseq k - Fseq (k + 1)) := by
          have hr1 : r - 1 ≠ 0 := by linarith
          field_simp [hr_pos.ne', hr1]; ring
        linarith
      have hprod_le : c_s * d k ^ (s + 1) ≤
          (κ (Fseq k - F_star) - κ (Fseq (k + 1) - F_star)) * (C_grad * d (k - 1) ^ s) := by
        calc c_s * d k ^ (s + 1) ≤ 1 * (Fseq k - Fseq (k + 1)) := by linarith [hcs_desc k]
          _ ≤ (σ_r ^ (1 / r) * (Fseq k - F_star) ^ (-1 / r) * (C_grad * d (k - 1) ^ s)) *
                (Fseq k - Fseq (k + 1)) :=
              mul_le_mul_of_nonneg_right hkl_k (by linarith [hF_anti (Nat.le_succ k)])
          _ = (σ_r ^ (1 / r) * (Fseq k - F_star) ^ (-1 / r) * (Fseq k - Fseq (k + 1))) *
                (C_grad * d (k - 1) ^ s) := by ring
          _ ≤ (κ (Fseq k - F_star) - κ (Fseq (k + 1) - F_star)) * (C_grad * d (k - 1) ^ s) :=
              mul_le_mul_of_nonneg_right hκ_diff (by positivity)
      have hpow_s1 : d k ^ (s + 1) ≤
          (C' * (κ (Fseq k - F_star) - κ (Fseq (k + 1) - F_star))) * d (k - 1) ^ s := by
        rw [← le_div_iff₀' hcs_pos] at hprod_le; refine hprod_le.trans_eq ?_; dsimp only [C']; ring
      let u : ℝ := C' * (κ (Fseq k - F_star) - κ (Fseq (k + 1) - F_star))
      have hu : 0 ≤ u := mul_nonneg hC'_nonneg (by
        have : 0 ≤ Fseq k - Fseq (k + 1) := by linarith [hF_anti (Nat.le_succ k)]
        linarith [show 0 ≤ σ_r ^ (1 / r) * (Fseq k - F_star) ^ (-1 / r) * (Fseq k - Fseq (k + 1)) by
          positivity])
      let w₁ : ℝ := 1 / ((s + 1 : ℕ) : ℝ)
      let w₂ : ℝ := (s : ℝ) / ((s + 1 : ℕ) : ℝ)
      have hw12 : w₁ + w₂ = 1 := by
        dsimp only [w₁, w₂]; push_cast; field_simp [(by positivity : (s : ℝ) + 1 ≠ 0)]; ring
      have hy := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ w₁)
        (by positivity : 0 ≤ w₂) hu (hd_nonneg (k - 1)) hw12
      have hroot : d k ≤ u ^ w₁ * d (k - 1) ^ w₂ := by
        have h1 := Real.rpow_le_rpow
          (pow_nonneg (hd_nonneg k) (s + 1)) hpow_s1 (by positivity : 0 ≤ w₁)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hd_nonneg k),
          Real.mul_rpow hu (pow_nonneg (hd_nonneg _) s), ← Real.rpow_natCast (d (k - 1)),
          ← Real.rpow_mul (hd_nonneg _),
          show ((s + 1 : ℕ) : ℝ) * w₁ = 1 by dsimp only [w₁]; field_simp [hs1_pos.ne'],
          Real.rpow_one, show (s : ℝ) * w₁ = w₂ by dsimp only [w₁, w₂]; ring] at h1
        exact h1
      have hmul_s1 := mul_le_mul_of_nonneg_left (hroot.trans hy) hs1_pos.le
      have hc1 : ((s + 1 : ℕ) : ℝ) * w₁ = 1 := by dsimp only [w₁]; field_simp [hs1_pos.ne']
      have hc2 : ((s + 1 : ℕ) : ℝ) * w₂ = (s : ℝ) := by dsimp only [w₂]; field_simp [hs1_pos.ne']
      calc ((s + 1 : ℕ) : ℝ) * d k ≤ ((s + 1 : ℕ) : ℝ) * (w₁ * u + w₂ * d (k - 1)) := hmul_s1
        _ = (((s + 1 : ℕ) : ℝ) * w₁) * u + (((s + 1 : ℕ) : ℝ) * w₂) * d (k - 1) := by ring
        _ = C' * (κ (Fseq k - F_star) - κ (Fseq (k + 1) - F_star)) + (s : ℝ) * d (k - 1) := by
            rw [hc1, hc2, one_mul]
    have hrange_bound : ∀ (m N : ℕ), K₀ + 1 ≤ m →
        ∑ j ∈ Finset.range N, d (m + j) ≤ C' * κ (Fseq m - F_star) + (s : ℝ) * d (m - 1) := by
      intro m N hm
      cases N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        have : 0 ≤ C' * κ (Fseq m - F_star) :=
          mul_nonneg hC'_nonneg (hκ_nonneg _ (sub_nonneg.mpr (hF_gt m).le))
        have : 0 ≤ (s : ℝ) * d (m - 1) := mul_nonneg hs_pos.le (hd_nonneg _); linarith
      | succ N =>
        have hsum_step := Finset.sum_le_sum (s := Finset.range (N + 1)) fun j _ ↦
          hstep_lin (m + j) (by omega)
        have hκ_tel : ∑ j ∈ Finset.range (N + 1),
            (κ (Fseq (m + j) - F_star) - κ (Fseq (m + j + 1) - F_star)) =
            κ (Fseq m - F_star) - κ (Fseq (m + (N + 1)) - F_star) := by
          have hsub := Finset.sum_range_sub' (fun j ↦ κ (Fseq (m + j) - F_star)) (N + 1)
          simpa only [add_zero, Nat.add_assoc] using hsub
        have hd_tel : ∑ j ∈ Finset.range (N + 1), d (m + j - 1) =
            d (m - 1) + ∑ j ∈ Finset.range N, d (m + j) := by
          rw [Finset.sum_range_succ']; simp only [add_zero]; rw [add_comm]
          refine congrArg (d (m - 1) + ·) (Finset.sum_congr rfl fun j _ ↦ ?_); congr 1
        have hd_sub_le :
            ∑ j ∈ Finset.range N, d (m + j) ≤ ∑ j ∈ Finset.range (N + 1), d (m + j) := by
          rw [Finset.sum_range_succ]; linarith [hd_nonneg (m + N)]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          hκ_tel, hd_tel] at hsum_step
        have hκ_end : 0 ≤ κ (Fseq (m + (N + 1)) - F_star) :=
          hκ_nonneg _ (sub_nonneg.mpr (hF_gt _).le)
        have hs1_eq : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
        rw [hs1_eq] at hsum_step; nlinarith
    have hd_summable : Summable d := by
      rw [← summable_nat_add_iff (K₀ + 1)]
      exact summable_of_sum_range_le (fun j ↦ hd_nonneg _)
        (fun N ↦ by have hb := hrange_bound (K₀ + 1) N le_rfl; simpa only [Nat.add_comm] using hb)
    have hdist_summable : Summable (fun n ↦ dist (x n) (x (n + 1))) :=
      hd_summable.congr fun n ↦ by dsimp only [d]; rw [dist_eq_norm_sub']
    have hcauchy : CauchySeq x := cauchySeq_of_summable_dist hdist_summable
    obtain ⟨x_star, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    let ζ : ℕ → ℝ := fun m ↦ ∑' j, d (m + j)
    have hζ_summable : ∀ m : ℕ, Summable (fun j ↦ d (m + j)) := fun m ↦
      ((summable_nat_add_iff m).mpr hd_summable).congr fun j ↦ by rw [Nat.add_comm]
    have hζ_nonneg : ∀ m : ℕ, 0 ≤ ζ m := fun m ↦ tsum_nonneg fun j ↦ hd_nonneg _
    have hζ_succ : ∀ m : ℕ, ζ m = d m + ζ (m + 1) := fun m ↦ by
      dsimp only [ζ]; rw [(hζ_summable m).tsum_eq_zero_add, add_zero]
      simp [Nat.add_left_comm, Nat.add_comm]
    have hζ_anti : Antitone ζ :=
      antitone_nat_of_succ_le fun m ↦ by linarith [hζ_succ m, hd_nonneg m]
    have hζ_tendsto : Tendsto ζ atTop (𝓝 0) := by
      have htail : ∀ m : ℕ, ζ m = (∑' k, d k) - ∑ k ∈ Finset.range m, d k := fun m ↦ by
        have hsplit := hd_summable.sum_add_tsum_nat_add m
        have htsum_eq : (∑' j, d (j + m)) = ζ m := tsum_congr fun j ↦ by rw [Nat.add_comm]
        linarith
      have hconv : Tendsto (fun m ↦ (∑' k, d k) - ∑ k ∈ Finset.range m, d k) atTop (𝓝 0) := by
        rw [← sub_self (∑' k, d k)]; exact tendsto_const_nhds.sub hd_summable.tendsto_sum_tsum_nat
      exact hconv.congr fun m ↦ (htail m).symm
    have hdist_le_ζ : ∀ m : ℕ, ‖x m - x_star‖ ≤ ζ m := fun m ↦ by
      rw [← dist_eq_norm]
      have hshift : Tendsto (fun N ↦ m + N) atTop atTop := by
        simpa only [id_eq, Nat.add_comm] using (tendsto_add_atTop_iff_nat m).mpr tendsto_id
      have hlim_dist : Tendsto (fun N ↦ dist (x m) (x (m + N))) atTop (𝓝 (dist (x m) x_star)) :=
        tendsto_const_nhds.dist (hx_lim.comp hshift)
      refine le_of_tendsto_of_tendsto hlim_dist tendsto_const_nhds (Eventually.of_forall fun N ↦ ?_)
      have h1 : dist (x m) (x (m + N)) ≤ ∑ j ∈ Finset.range N, d (m + j) := by
        simpa only [d, dist_eq_norm_sub', add_zero, Nat.add_assoc] using
          dist_le_range_sum_dist (fun j ↦ x (m + j)) N
      exact h1.trans ((hζ_summable m).sum_le_tsum (Finset.range N) (fun j _ ↦ hd_nonneg _))
    have hζ_kl : ∀ m ≥ K₀ + 1, ζ m ≤ C' * κ (Fseq m - F_star) + (s : ℝ) * (ζ (m - 1) - ζ m) := by
      intro m hm
      have h1 : ζ m ≤ C' * κ (Fseq m - F_star) + (s : ℝ) * d (m - 1) :=
        le_of_tendsto_of_tendsto (hζ_summable m).tendsto_sum_tsum_nat tendsto_const_nhds
          (Eventually.of_forall fun N ↦ hrange_bound m N hm)
      have h2 := hζ_succ (m - 1); rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h2; nlinarith
    let α : ℝ := (r - 1) * (s : ℝ)
    have hα_def : α = (r - 1) * (min p q : ℝ) := by dsimp only [α, s]; rw [Nat.cast_min]
    have hα_pos : 0 < α := mul_pos (by linarith) hs_pos
    let C_bar : ℝ :=
      C' * σ_r ^ (1 / r) * (r / (r - 1)) * (σ_r ^ ((r - 1) / r) * C_grad ^ (r - 1))
    have hζ_rec : ∀ m ≥ K₀ + 1,
        ζ m ≤ C_bar * (ζ (m - 1) - ζ m) ^ α + (s : ℝ) * (ζ (m - 1) - ζ m) := by
      intro m hm; obtain ⟨hm_dist, hm_val⟩ := hK₀ m (by omega)
      have hFm_pos : 0 < Fseq m - F_star := sub_pos.mpr (hF_gt m)
      have heq_m : (m - 1) + 1 = m := by omega
      have hne_m : (VariationalAnalysis.limitingSubdiff (dcObj f ψ g) (x m)).Nonempty := by
        rw [← heq_m]
        exact hx.nonempty_limitingSubdiff_dcObj_succ h_as1.hp h_as1.hq h_as1.hf_contDiff
          h_as1.hg_contDiff (m - 1)
      have hkl_m := hkl_ineq (x m) hm_dist hne_m (dcObj_ne_bot (h_as1.hψ_ne_bot _))
        ((dcObj_ne_top_iff f ψ g _).mpr (hx.psi_ne_top m)) (hF_gt m) hm_val
      have hs_bound : Metric.infDist (0 : E →L[ℝ] ℝ)
          (VariationalAnalysis.limitingSubdiff (dcObj f ψ g) (x m)) ≤ C_grad * d (m - 1) ^ s := by
        have h1 : Metric.infDist (0 : E →L[ℝ] ℝ)
            (VariationalAnalysis.limitingSubdiff (dcObj f ψ g) (x (m - 1 + 1))) ≤
            C_grad * d (m - 1) ^ s := subgradient_bound_succ h_as1 hMp hMq hx hstep_bound (m - 1)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h1
      have hFm_le : Fseq m - F_star ≤ σ_r * (C_grad * d (m - 1) ^ s) ^ r :=
        hkl_m.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow Metric.infDist_nonneg hs_bound (by linarith)) hσr.le)
      have hr_pos : 0 < r := by linarith
      have hrpow :=
        Real.rpow_le_rpow hFm_pos.le hFm_le (div_nonneg (sub_nonneg.mpr hr.le) hr_pos.le)
      rw [Real.mul_rpow hσr.le (Real.rpow_nonneg (by positivity) r),
        ← Real.rpow_mul (by positivity), show r * ((r - 1) / r) = r - 1 by field_simp [hr_pos.ne'],
        Real.mul_rpow hC_grad_nonneg (pow_nonneg (hd_nonneg _) s),
        ← Real.rpow_natCast (d (m - 1)), ← Real.rpow_mul (hd_nonneg _)] at hrpow
      have hdm_eq : d (m - 1) = ζ (m - 1) - ζ m := by
        have h2 := hζ_succ (m - 1); rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h2; linarith
      have hκ_le : C' * κ (Fseq m - F_star) ≤ C_bar * (ζ (m - 1) - ζ m) ^ α := by
        dsimp only [κ, C_bar]
        have hmul := mul_le_mul_of_nonneg_left hrpow
          (mul_nonneg hC'_nonneg (mul_nonneg (Real.rpow_nonneg hσr.le (1 / r))
            (div_nonneg hr_pos.le (sub_nonneg.mpr hr.le))))
        have hrew : C' * σ_r ^ (1 / r) * (r / (r - 1)) * (σ_r ^ ((r - 1) / r) * C_grad ^ (r - 1)) *
            (ζ (m - 1) - ζ m) ^ α = (C' * (σ_r ^ (1 / r) * (r / (r - 1)))) *
              (σ_r ^ ((r - 1) / r) * (C_grad ^ (r - 1) * d (m - 1) ^ ((s : ℝ) * (r - 1)))) := by
          rw [← hdm_eq, show (s : ℝ) * (r - 1) = α by dsimp only [α]; ring]; ring
        linarith [show C' * (σ_r ^ (1 / r) * (r / (r - 1)) * (Fseq m - F_star) ^ ((r - 1) / r)) =
          (C' * (σ_r ^ (1 / r) * (r / (r - 1)))) * (Fseq m - F_star) ^ ((r - 1) / r) by ring]
      linarith [hζ_kl m hm]
    have hdiff_tendsto : Tendsto (fun m ↦ ζ (m - 1) - ζ m) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m ↦ ζ (m - 1)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop] at hζ_tendsto ⊢; intro η hη
        obtain ⟨N, hN⟩ := hζ_tendsto η hη; exact ⟨N + 1, fun m hm ↦ hN (m - 1) (by omega)⟩
      simpa using h1.sub hζ_tendsto
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hdiff_tendsto.eventually (Iic_mem_nhds zero_lt_one))
    let K₂ : ℕ := max (K₀ + 1) K₁
    have hC_bar_nonneg : 0 ≤ C_bar := by
      have : 0 ≤ σ_r ^ (1 / r) := Real.rpow_nonneg hσr.le _
      have : 0 ≤ σ_r ^ ((r - 1) / r) := Real.rpow_nonneg hσr.le _
      have : 0 ≤ C_grad ^ (r - 1) := Real.rpow_nonneg hC_grad_nonneg _
      dsimp only [C_bar]; positivity
    let C_tot : ℝ := C_bar + (s : ℝ) + 1
    have hC_tot : 0 < C_tot := by dsimp only [C_tot]; linarith
    refine ⟨x_star, hx_lim, hstat_Ω x_star hx_lim.mapClusterPt, ?_, ?_⟩
    · intro hα_lt1
      rw [← hα_def] at hα_lt1 ⊢
      have hrec_sub : ∀ m ≥ K₂ + 1, ζ m ≤ C_tot * (ζ (m - 1) - ζ m) ^ α := fun m hm ↦ by
        have h1 := hζ_rec m (by omega)
        have hdiff_nonneg : 0 ≤ ζ (m - 1) - ζ m := sub_nonneg.mpr (hζ_anti (Nat.sub_le m 1))
        have hpow_ge : ζ (m - 1) - ζ m ≤ (ζ (m - 1) - ζ m) ^ α :=
          Real.self_le_rpow_of_le_one hdiff_nonneg (hK₁ m (by omega)) hα_lt1.le
        have hrpow_nonneg : 0 ≤ (ζ (m - 1) - ζ m) ^ α := Real.rpow_nonneg hdiff_nonneg α
        dsimp only [C_tot]; nlinarith
      obtain ⟨c₁, hc₁_pos, hrate⟩ :=
        sublinear_rate_of_tail_recurrence hζ_nonneg hζ_anti hC_tot ⟨hα_pos, hα_lt1⟩ hrec_sub
      exact ⟨c₁, hc₁_pos, K₂ + 1, fun k hk ↦ (hdist_le_ζ k).trans (hrate k hk)⟩
    · intro hα_ge1
      rw [← hα_def] at hα_ge1
      have hrec_lin : ∀ m ≥ K₂ + 1, ζ m ≤ C_tot * (ζ (m - 1) - ζ m) := fun m hm ↦ by
        have h1 := hζ_rec m (by omega)
        have hdiff_nonneg : 0 ≤ ζ (m - 1) - ζ m := sub_nonneg.mpr (hζ_anti (Nat.sub_le m 1))
        have hpow_le : (ζ (m - 1) - ζ m) ^ α ≤ ζ (m - 1) - ζ m :=
          Real.rpow_le_self_of_le_one hdiff_nonneg (hK₁ m (by omega)) hα_ge1
        dsimp only [C_tot]; nlinarith
      obtain ⟨c₀, hc₀_pos, ρ, hρ_mem, hrate⟩ :=
        linear_rate_of_tail_recurrence hζ_nonneg hC_tot hrec_lin
      exact ⟨c₀, hc₀_pos, ρ, hρ_mem, K₂, fun k hk ↦ (hdist_le_ζ k).trans (hrate k hk)⟩

end Erratum2

end Papers.arxiv_2401_05063
