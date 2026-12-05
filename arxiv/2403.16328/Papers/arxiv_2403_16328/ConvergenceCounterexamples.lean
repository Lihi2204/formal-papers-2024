module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Chowdhury, Subhajit Dutta, Marc G.
   Genton, "Uniform-over-dimension convergence with application to location tests for
   high-dimensional data", arXiv:2403.16328, https://arxiv.org/abs/2403.16328. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Counterexamples for Uniform-over-Dimension Convergence Without Tightness

This module provides self-contained Lean 4 counterexamples on `Measure ℝ` and `Measure Unit`
showing that tightness (or relative compactness) of the limiting law family is indispensable for
two core convergence theorems in Chowdhury--Dutta--Genton (`arXiv:2403.16328`):

1. **Uniform-over-$p$ Lévy continuity without tightness**: without a tightness or relative
   compactness hypothesis on `{ν_p}`, uniform-over-$p$ convergence of characteristic functions
   (and even of integrals of every bounded uniformly continuous function) does not imply
   uniform-over-$p$ weak convergence.
2. **Uniform-over-$p$ Slutsky's theorem without tightness**: without tightness on `{X_p}`,
   none of the joint convergence lemma or parts (a), (b), (c) of uniform-over-$p$ Slutsky's
   theorem hold.

## Main declarations

* `Papers.arxiv_2403_16328.exists_counterexample_levy_without_tightness`
* `Papers.arxiv_2403_16328.exists_counterexample_slutsky_without_tightness`

## Source correspondence

Counterexamples to the unamended statements of `manuscript_arxiv.tex` (`arXiv:2403.16328`):
* `\label{levy}` — `exists_counterexample_levy_without_tightness`
* `\label{lemmaSlutsky}`, `\label{Slutsky}` — `exists_counterexample_slutsky_without_tightness`

## Formalization Notes

Each declaration in this file is a verified counterexample witnessing the omission of the standing
tightness / relative compactness hypothesis in `\label{levy}`, and
`\label{Slutsky}`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2403_16328

/-! ### Shared helper lemmas -/

/-- Bounded continuous function `x ↦ cos ((π / 4) * x ^ 2)` used to witness failure of
uniform-over-dimension weak convergence for escaping point masses. -/
private def cosQuadBCF : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ Real.cos ((Real.pi / 4) * x ^ 2))
    (by fun_prop) 1 (fun x ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)

private lemma cosQuadBCF_apply (x : ℝ) : cosQuadBCF x = Real.cos ((Real.pi / 4) * x ^ 2) := rfl

/-- Bounded continuous function `x ↦ cos (π * x)`. -/
private def cosPiBCF : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ Real.cos (Real.pi * x))
    (by fun_prop) 1 (fun x ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)

private lemma cosPiBCF_apply (x : ℝ) : cosPiBCF x = Real.cos (Real.pi * x) := rfl

private lemma not_tendsto_zero_of_eventually_ge {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ n, c ≤ a n) : ¬ Tendsto a atTop (𝓝 0) := by
  intro ht
  have hle : c ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall h)
  linarith

private lemma bddAbove_abs_integral_sub_dirac (f : ℝ →ᵇ ℝ) (x y : ℕ → ℝ) :
    BddAbove (range fun p : ℕ ↦
      |∫ z, f z ∂Measure.dirac (x p) - ∫ z, f z ∂Measure.dirac (y p)|) := by
  refine ⟨2 * ‖f‖, ?_⟩
  rintro _ ⟨p, rfl⟩
  dsimp only
  rw [integral_dirac, integral_dirac]
  calc |f (x p) - f (y p)| ≤ |f (x p)| + |f (y p)| := abs_sub _ _
    _ ≤ ‖f‖ + ‖f‖ := add_le_add (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (x p))
        (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (y p))
    _ = 2 * ‖f‖ := by ring

private lemma cosQuad_lower_bound (n : ℕ) :
    (1 : ℝ) ≤ ⨆ p : ℕ, |∫ x, cosQuadBCF x ∂Measure.dirac ((p : ℝ) + ((n : ℝ) + 1)⁻¹) -
      ∫ x, cosQuadBCF x ∂Measure.dirac (p : ℝ)| := by
  let m : ℕ := 2 * (n + 1)
  have hbdd := bddAbove_abs_integral_sub_dirac cosQuadBCF
    (fun p ↦ (p : ℝ) + ((n : ℝ) + 1)⁻¹) (fun p ↦ (p : ℝ))
  refine le_trans ?_ (le_ciSup hbdd m)
  rw [integral_dirac, integral_dirac, cosQuadBCF_apply, cosQuadBCF_apply]
  have hm : (m : ℝ) = 2 * ((n : ℝ) + 1) := by push_cast [m]; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set k : ℕ := (n + 1) ^ 2
  have hbase : (Real.pi / 4) * (m : ℝ) ^ 2 = (k : ℝ) * Real.pi := by
    rw [hm]; push_cast [k]; ring
  have hcos_base : Real.cos ((Real.pi / 4) * (m : ℝ) ^ 2) = (-1 : ℝ) ^ k := by
    rw [hbase, Real.cos_nat_mul_pi]
  set δ : ℝ := Real.pi / (4 * ((n : ℝ) + 1) ^ 2)
  have hshift : (Real.pi / 4) * ((m : ℝ) + ((n : ℝ) + 1)⁻¹) ^ 2 =
      (δ + Real.pi) + (k : ℝ) * Real.pi := by
    rw [hm]; push_cast [k, δ]; field_simp; ring
  have hcos_shift : Real.cos ((Real.pi / 4) * ((m : ℝ) + ((n : ℝ) + 1)⁻¹) ^ 2) =
      -((-1 : ℝ) ^ k * Real.cos δ) := by
    rw [hshift, Real.cos_add_nat_mul_pi, Real.cos_add_pi]
    ring
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hδ_le : δ ≤ Real.pi / 4 := by
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have h4 : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) ^ 2 := by linarith
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h4
  have hcos_δ_nonneg : 0 ≤ Real.cos δ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [hcos_base, hcos_shift]
  have hfac : -((-1 : ℝ) ^ k * Real.cos δ) - (-1 : ℝ) ^ k =
      -((-1 : ℝ) ^ k * (1 + Real.cos δ)) := by ring
  rw [hfac, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by linarith)]
  linarith

private lemma tendsto_iSup_charFun_dirac_shift (t : ℝ) :
    Tendsto (fun n : ℕ ↦
      ⨆ p : ℕ, ‖charFun (Measure.dirac ((p : ℝ) + ((n : ℝ) + 1)⁻¹)) t -
        charFun (Measure.dirac (p : ℝ)) t‖) atTop (𝓝 0) := by
  have hpoint : ∀ n p : ℕ,
      ‖charFun (Measure.dirac ((p : ℝ) + ((n : ℝ) + 1)⁻¹)) t -
        charFun (Measure.dirac (p : ℝ)) t‖ =
      ‖Complex.exp ((((n : ℝ) + 1)⁻¹ * t : ℝ) * Complex.I) - 1‖ := by
    intro n p
    rw [charFun_apply_real, charFun_apply_real, integral_dirac, integral_dirac]
    have hadd : (t : ℂ) * (((p : ℝ) + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I =
        ((t * (p : ℝ) : ℝ) : ℂ) * Complex.I +
          ((((n : ℝ) + 1)⁻¹ * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hbase : (t : ℂ) * ((p : ℝ) : ℂ) * Complex.I =
        ((t * (p : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hadd, hbase, Complex.exp_add]
    have hmul : Complex.exp (((t * (p : ℝ) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((n : ℝ) + 1)⁻¹ * t : ℝ) * Complex.I) -
        Complex.exp (((t * (p : ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((t * (p : ℝ) : ℝ) : ℂ) * Complex.I) *
        (Complex.exp ((((n : ℝ) + 1)⁻¹ * t : ℝ) * Complex.I) - 1) := by ring
    rw [hmul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have heq : (fun n : ℕ ↦
      ⨆ p : ℕ, ‖charFun (Measure.dirac ((p : ℝ) + ((n : ℝ) + 1)⁻¹)) t -
        charFun (Measure.dirac (p : ℝ)) t‖) =
      fun n : ℕ ↦ ‖Complex.exp ((((n : ℝ) + 1)⁻¹ * t : ℝ) * Complex.I) - 1‖ := by
    ext n
    simp_rw [hpoint n]
    exact ciSup_const
  rw [heq]
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * t) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const t
  have hcont : Continuous (fun r : ℝ ↦ ‖Complex.exp ((r : ℂ) * Complex.I) - 1‖) := by fun_prop
  have hlim : Tendsto (fun n : ℕ ↦ ‖Complex.exp ((((n : ℝ) + 1)⁻¹ * t : ℝ) * Complex.I) - 1‖)
      atTop (𝓝 ‖Complex.exp ((0 : ℂ) * Complex.I) - 1‖) :=
    (hcont.tendsto 0).comp h0
  simpa using hlim

private lemma tendsto_iSup_uniformContinuous_dirac_shift (f : ℝ →ᵇ ℝ)
    (hf : UniformContinuous f) :
    Tendsto (fun n : ℕ ↦
      ⨆ p : ℕ, |∫ x, f x ∂Measure.dirac ((p : ℝ) + ((n : ℝ) + 1)⁻¹) -
        ∫ x, f x ∂Measure.dirac (p : ℝ)|) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp hf (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnonneg : 0 ≤ ⨆ p : ℕ, |∫ x, f x ∂Measure.dirac ((p : ℝ) + ((n : ℝ) + 1)⁻¹) -
      ∫ x, f x ∂Measure.dirac (p : ℝ)| :=
    Real.iSup_nonneg fun _ ↦ abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hle : ⨆ p : ℕ, |∫ x, f x ∂Measure.dirac ((p : ℝ) + ((n : ℝ) + 1)⁻¹) -
      ∫ x, f x ∂Measure.dirac (p : ℝ)| ≤ ε / 2 := by
    refine ciSup_le fun p ↦ ?_
    rw [integral_dirac, integral_dirac]
    have hdist : dist ((p : ℝ) + ((n : ℝ) + 1)⁻¹) (p : ℝ) < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      have hgt : δ⁻¹ < (n : ℝ) + 1 := by
        have hNle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      exact (inv_lt_comm₀ hδ (by positivity)).mp hgt
    exact le_of_lt (by simpa [Real.dist_eq] using huc hdist)
  linarith

/-! ### 1. Counterexample to Lévy continuity without tightness -/

/-- Without a tightness hypothesis on `{ν_p}`, uniform-over-`p` convergence of characteristic
functions—and even uniform-over-`p` convergence of integrals against every bounded uniformly
continuous function—does not imply uniform-over-`p` weak convergence on `ℝ`. -/
theorem exists_counterexample_levy_without_tightness :
    ∃ (μ : ℕ → ℕ → Measure ℝ) (ν : ℕ → Measure ℝ),
      (∀ n p, IsProbabilityMeasure (μ n p)) ∧
      (∀ p, IsProbabilityMeasure (ν p)) ∧
      (∀ t : ℝ, Tendsto (fun n ↦ ⨆ p : ℕ, ‖charFun (μ n p) t - charFun (ν p) t‖)
        atTop (𝓝 0)) ∧
      (∀ f : ℝ →ᵇ ℝ, UniformContinuous f →
        Tendsto (fun n ↦ ⨆ p : ℕ, |∫ x, f x ∂(μ n p) - ∫ x, f x ∂(ν p)|) atTop (𝓝 0)) ∧
      ∃ f : ℝ →ᵇ ℝ,
        (∀ n, (1 : ℝ) ≤ ⨆ p : ℕ, |∫ x, f x ∂(μ n p) - ∫ x, f x ∂(ν p)|) ∧
        ¬ Tendsto (fun n ↦ ⨆ p : ℕ, |∫ x, f x ∂(μ n p) - ∫ x, f x ∂(ν p)|) atTop (𝓝 0) := by
  refine ⟨fun n p ↦ Measure.dirac ((p : ℝ) + ((n : ℝ) + 1)⁻¹),
    fun p ↦ Measure.dirac (p : ℝ),
    fun _ _ ↦ inferInstance, fun _ ↦ inferInstance,
    tendsto_iSup_charFun_dirac_shift,
    tendsto_iSup_uniformContinuous_dirac_shift,
    cosQuadBCF, cosQuad_lower_bound,
    not_tendsto_zero_of_eventually_ge one_pos cosQuad_lower_bound⟩

/-! ### 2. Counterexample to Slutsky's theorem without tightness -/

/-- Without a tightness hypothesis on `{X_p}`, uniform-over-`p` Slutsky's theorem fails in all
three parts (addition, multiplication, and division), as well as the joint convergence lemma:
deterministic `X_{n,p} = X_p = p` on `(Unit, dirac ())` satisfies `X_{n,p} ⟹ X_p` uniformly
over `p`, while `Y_{n,p} → c_p` uniformly in probability with `{c_p}` bounded (and bounded away
from `0` for division), yet none of `(X_{n,p}, Y_{n,p})`, `X_{n,p} + Y_{n,p}`,
`X_{n,p} * Y_{n,p}`, or `X_{n,p} / Y_{n,p}` converge uniformly over `p`. -/
theorem exists_counterexample_slutsky_without_tightness :
    let P : Measure Unit := Measure.dirac ()
    let X : ℕ → ℕ → Unit → ℝ := fun _ p _ ↦ (p : ℝ)
    let Xlim : ℕ → Unit → ℝ := fun p _ ↦ (p : ℝ)
    IsProbabilityMeasure P ∧
    -- `X_{n,p} ⟹ X_p` uniformly-over-`p` (trivially, since `X_{n,p} = X_p`).
    (∀ f : ℝ →ᵇ ℝ, Tendsto (fun n ↦ ⨆ p : ℕ,
      |∫ ω, f (X n p ω) ∂P - ∫ ω, f (Xlim p ω) ∂P|) atTop (𝓝 0)) ∧
    -- Part (a) & joint convergence lemma: `c_p = 0`, `Y_{n,p} = (n + 1)⁻¹`.
    (∃ (Y : ℕ → ℕ → Unit → ℝ) (c : ℕ → ℝ),
      (∃ M, ∀ p, |c p| ≤ M) ∧
      (∀ ε > 0, Tendsto (fun n ↦ ⨆ p : ℕ, P.real {ω | ε < |Y n p ω - c p|}) atTop (𝓝 0)) ∧
      (∃ f : ℝ →ᵇ ℝ, ¬ Tendsto (fun n ↦ ⨆ p : ℕ,
        |∫ ω, f (X n p ω + Y n p ω) ∂P - ∫ ω, f (Xlim p ω + c p) ∂P|) atTop (𝓝 0)) ∧
      (∃ F : (ℝ × ℝ) →ᵇ ℝ, ¬ Tendsto (fun n ↦ ⨆ p : ℕ,
        |∫ ω, F (X n p ω, Y n p ω) ∂P - ∫ ω, F (Xlim p ω, c p) ∂P|) atTop (𝓝 0))) ∧
    -- Part (b): `c_p = 1`, `Y_{n,p} = 1 + (n + 1)⁻¹`.
    (∃ (Y : ℕ → ℕ → Unit → ℝ) (c : ℕ → ℝ),
      (∃ M, ∀ p, |c p| ≤ M) ∧
      (∀ ε > 0, Tendsto (fun n ↦ ⨆ p : ℕ, P.real {ω | ε < |Y n p ω - c p|}) atTop (𝓝 0)) ∧
      (∃ f : ℝ →ᵇ ℝ, ¬ Tendsto (fun n ↦ ⨆ p : ℕ,
        |∫ ω, f (X n p ω * Y n p ω) ∂P - ∫ ω, f (c p * Xlim p ω) ∂P|) atTop (𝓝 0))) ∧
    -- Part (c): `c_p = 1` (`inf_p |c_p| = 1 > 0`), `Y_{n,p} = (1 + (n + 1)⁻¹)⁻¹`.
    (∃ (Y : ℕ → ℕ → Unit → ℝ) (c : ℕ → ℝ),
      (∃ M, ∀ p, |c p| ≤ M) ∧
      (∃ l > 0, ∀ p, l ≤ |c p|) ∧
      (∀ ε > 0, Tendsto (fun n ↦ ⨆ p : ℕ, P.real {ω | ε < |Y n p ω - c p|}) atTop (𝓝 0)) ∧
      (∃ f : ℝ →ᵇ ℝ, ¬ Tendsto (fun n ↦ ⨆ p : ℕ,
        |∫ ω, f (X n p ω / Y n p ω) ∂P - ∫ ω, f (Xlim p ω / c p) ∂P|) atTop (𝓝 0))) := by
  intro P X Xlim
  have hprob : ∀ (a : ℕ → ℝ) (c₀ : ℝ), Tendsto a atTop (𝓝 c₀) →
      ∀ ε > 0, Tendsto (fun n : ℕ ↦ ⨆ _p : ℕ, P.real {ω : Unit | ε < |a n - c₀|})
        atTop (𝓝 0) := by
    intro a c₀ ha ε hε
    have hev : ∀ᶠ n in atTop, |a n - c₀| < ε := by
      simpa [Real.dist_eq] using Metric.tendsto_atTop.mp ha ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    have hempty : {ω : Unit | ε < |a n - c₀|} = ∅ := by
      ext ω; simp [not_lt.mpr hn.le]
    symm
    simp [hempty]
  have hinv_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hmul_fail : ¬ Tendsto (fun n : ℕ ↦ ⨆ p : ℕ,
      |∫ ω, cosPiBCF ((p : ℝ) * (1 + ((n : ℝ) + 1)⁻¹)) ∂P -
        ∫ ω, cosPiBCF (1 * (p : ℝ)) ∂P|) atTop (𝓝 0) := by
    refine not_tendsto_zero_of_eventually_ge (c := 2) (by norm_num) fun n ↦ ?_
    have hbdd : BddAbove (range fun p : ℕ ↦
        |∫ ω, cosPiBCF ((p : ℝ) * (1 + ((n : ℝ) + 1)⁻¹)) ∂P -
          ∫ ω, cosPiBCF (1 * (p : ℝ)) ∂P|) := by
      refine ⟨2 * ‖cosPiBCF‖, ?_⟩
      rintro _ ⟨p, rfl⟩
      dsimp only
      rw [integral_dirac, integral_dirac]
      calc |cosPiBCF ((p : ℝ) * (1 + ((n : ℝ) + 1)⁻¹)) - cosPiBCF (1 * (p : ℝ))|
          ≤ |cosPiBCF _| + |cosPiBCF _| := abs_sub _ _
        _ ≤ ‖cosPiBCF‖ + ‖cosPiBCF‖ :=
            add_le_add (by simpa [Real.norm_eq_abs] using cosPiBCF.norm_coe_le_norm _)
              (by simpa [Real.norm_eq_abs] using cosPiBCF.norm_coe_le_norm _)
        _ = 2 * ‖cosPiBCF‖ := by ring
    refine le_trans ?_ (le_ciSup hbdd (n + 1))
    rw [integral_dirac, integral_dirac, cosPiBCF_apply, cosPiBCF_apply, one_mul]
    have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hprod : ((n + 1 : ℕ) : ℝ) * (1 + ((n : ℝ) + 1)⁻¹) = ((n + 2 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    rw [hprod, mul_comm Real.pi _, mul_comm Real.pi _, Real.cos_nat_mul_pi, Real.cos_nat_mul_pi]
    have hdiff : (-1 : ℝ) ^ (n + 2) - (-1 : ℝ) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) * (-2) := by
      rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]; ring
    rw [hdiff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    norm_num
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · intro f
    have hzero : (fun n : ℕ ↦ ⨆ p : ℕ, |∫ ω, f (X n p ω) ∂P - ∫ ω, f (Xlim p ω) ∂P|) = 0 := by
      ext n
      simp [X, Xlim]
    rw [hzero]
    exact tendsto_const_nhds
  · refine ⟨fun n _ _ ↦ ((n : ℝ) + 1)⁻¹, fun _ ↦ 0, ⟨0, fun _ ↦ by simp⟩,
      hprob _ 0 hinv_zero, ?_, ?_⟩
    · refine ⟨cosQuadBCF, ?_⟩
      refine not_tendsto_zero_of_eventually_ge one_pos fun n ↦ ?_
      have heq : (⨆ p : ℕ, |∫ ω, cosQuadBCF (X n p ω + ((n : ℝ) + 1)⁻¹) ∂P -
          ∫ ω, cosQuadBCF (Xlim p ω + 0) ∂P|) =
          ⨆ p : ℕ, |∫ x, cosQuadBCF x ∂Measure.dirac ((p : ℝ) + ((n : ℝ) + 1)⁻¹) -
            ∫ x, cosQuadBCF x ∂Measure.dirac (p : ℝ)| := by
        congr 1; ext p
        simp [P, X, Xlim]
      rw [heq]
      exact cosQuad_lower_bound n
    · let F : (ℝ × ℝ) →ᵇ ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun xy : ℝ × ℝ ↦ cosQuadBCF (xy.1 + xy.2))
          (cosQuadBCF.continuous.comp (continuous_fst.add continuous_snd))
          ‖cosQuadBCF‖ (fun xy ↦ cosQuadBCF.norm_coe_le_norm _)
      refine ⟨F, ?_⟩
      refine not_tendsto_zero_of_eventually_ge one_pos fun n ↦ ?_
      have heq : (⨆ p : ℕ, |∫ ω, F (X n p ω, ((n : ℝ) + 1)⁻¹) ∂P -
          ∫ ω, F (Xlim p ω, 0) ∂P|) =
          ⨆ p : ℕ, |∫ x, cosQuadBCF x ∂Measure.dirac ((p : ℝ) + ((n : ℝ) + 1)⁻¹) -
            ∫ x, cosQuadBCF x ∂Measure.dirac (p : ℝ)| := by
        congr 1; ext p
        simp [P, X, Xlim, F]
      rw [heq]
      exact cosQuad_lower_bound n
  · refine ⟨fun n _ _ ↦ 1 + ((n : ℝ) + 1)⁻¹, fun _ ↦ 1, ⟨1, fun _ ↦ by simp⟩,
      hprob _ 1 (by simpa using tendsto_const_nhds.add hinv_zero),
      cosPiBCF, hmul_fail⟩
  · refine ⟨fun n _ _ ↦ (1 + ((n : ℝ) + 1)⁻¹)⁻¹, fun _ ↦ 1, ⟨1, fun _ ↦ by simp⟩,
      ⟨1, one_pos, fun _ ↦ by simp⟩,
      hprob _ 1 (by
        have h1 : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add hinv_zero
        simpa using h1.inv₀ one_ne_zero),
      cosPiBCF, ?_⟩
    simpa [X, Xlim, div_inv_eq_mul, div_one, one_mul] using hmul_fail

end Papers.arxiv_2403_16328
