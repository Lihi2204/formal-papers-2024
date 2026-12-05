module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Saha, Amit Kumar Pal, Soumon Roy,
   "Further Investigations on Weighted Value Sharing and Uniqueness of Meromorphic Functions",
   arXiv:2403.17033, https://arxiv.org/abs/2403.17033. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17033.Defs

import PaperLib.Analysis.Complex.CasoratiWeierstrass
import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Papers.arxiv_2403_17033.Lemmas
import Papers.arxiv_2403_17033.LogDerivSmall
import Papers.arxiv_2403_17033.MoebiusSharing

/-!
# Transcendental Meromorphic Sharing Hierarchy and Uniqueness Witnesses

This module constructs under standard Lean axioms concrete transcendental meromorphic functions
on `ℂ` verifying the strict hierarchy of Lahiri's weighted value sharing `(1, k)` and establishing
intended-domain non-vacuity for the auxiliary lemmas and main uniqueness classification:

1. **Codiscrete uniqueness on continuous functions and exponential building blocks**:
   two continuous maps `ℂ → ℂ` agreeing on `Filter.codiscrete ℂ` coincide everywhere
   (`eq_of_continuous_of_eventuallyEq_codiscrete`), yielding codiscrete non-constancy for any
   non-constant continuous map (`not_exists_const_of_continuous_of_ne`), and in particular for
   `Complex.exp` (`meromorphic_exp`, `not_exists_const_exp`,
   `tendsto_log_div_characteristic_exp`).
2. **Strict hierarchy of weighted sharing at `1` and nonvanishing `auxH` witnesses**:
   the transcendental entire family `1 + z ^ m * Complex.exp z` (`witnessF₁`, `witnessF₂`,
   `witnessF₃`, `witnessG₄` for `m = 1, 2, 3, 4`) attains `1` exclusively at `z = 0` with exact
   multiplicity `m`. Consequently:
   - `(witnessF₁, witnessF₂)` shares `(1, 0)` (IM) and does not share `(1, 1)`;
   - `(witnessF₂, witnessF₃)` shares `(1, 1)` and does not share `(1, 2)`;
   - `(witnessF₃, witnessG₄)` shares `(1, 2)` and does not share `(1, 3)` or `1` CM;
   - every pair sharing `1` IM without sharing `1` CM has `auxH` not codiscretely zero
     (`not_auxH_eventuallyEq_zero_of_sharesIM_of_not_sharesCM`), and explicitly
     `auxH witnessF₃ witnessG₄ 1 = 21 / 20`, so `(witnessF₃, witnessG₄)` with `a = 2, b = 3`
     jointly inhabits all hypotheses of the nonvanishing-`H` counting lemmas and realizes the
     characteristic bound branch.
3. **Transcendental meromorphic witnesses realizing algebraic branches (`auxH =ᶠ 0`)**:
   conversely, every non-degenerate Möbius relation fixing `1` satisfies
   `auxH f g =ᶠ[Filter.codiscrete ℂ] 0` (`auxH_eventuallyEq_zero_of_moebius_fixing_one`), and
   explicit non-constant transcendental meromorphic pairs sharing `(1, 2)` realize:
   - the reciprocal relation `f * g = 1` via `Complex.exp` and `reciprocalWitnessG`;
   - the harmonic-mean relation `1 / f + 1 / g = 2` (with infinitely many genuine poles in `ℂ`)
     via `Complex.exp` and `harmonicWitnessG` at `a = 1 / 2, b = 2`;
   - the linear-combination relation `f / a + g / b = 1` via `linearWitnessF` and `Complex.exp`
     at `a = 3, b = 3 / 2`.

## Main declarations

* `Papers.«arxiv-2403.17033».eq_of_continuous_of_eventuallyEq_codiscrete`,
  `Papers.«arxiv-2403.17033».not_exists_const_of_continuous_of_ne`,
  `Papers.«arxiv-2403.17033».not_eventuallyEq_codiscrete_of_continuous_of_ne`
* `Papers.«arxiv-2403.17033».meromorphic_exp`,
  `Papers.«arxiv-2403.17033».not_exists_const_exp`,
  `Papers.«arxiv-2403.17033».tendsto_log_div_characteristic_exp`
* `Papers.«arxiv-2403.17033».not_auxH_eventuallyEq_zero_of_sharesIM_of_not_sharesCM`,
  `Papers.«arxiv-2403.17033».auxH_eventuallyEq_zero_of_moebius_fixing_one`
* `Papers.«arxiv-2403.17033».witnessF₁` (`witnessF₁_def`),
  `Papers.«arxiv-2403.17033».witnessF₂` (`witnessF₂_def`),
  `Papers.«arxiv-2403.17033».witnessF₃` (`witnessF₃_def`),
  `Papers.«arxiv-2403.17033».witnessG₄` (`witnessG₄_def`)
* `Papers.«arxiv-2403.17033».sharesWithWeight_witnessF₁_witnessF₂_zero`,
  `Papers.«arxiv-2403.17033».not_sharesWithWeight_witnessF₁_witnessF₂_one`,
  `Papers.«arxiv-2403.17033».sharesWithWeight_witnessF₂_witnessF₃_one`,
  `Papers.«arxiv-2403.17033».not_sharesWithWeight_witnessF₂_witnessF₃_two`,
  `Papers.«arxiv-2403.17033».sharesWithWeight_witnessF₃_witnessG₄_two`,
  `Papers.«arxiv-2403.17033».not_sharesWithWeight_witnessF₃_witnessG₄_three`,
  `Papers.«arxiv-2403.17033».not_sharesCM_witnessF₃_witnessG₄_one`,
  `Papers.«arxiv-2403.17033».auxH_witnessF₃_witnessG₄_not_zero`,
  `Papers.«arxiv-2403.17033».auxH_witnessF₃_witnessG₄_one`,
  `Papers.«arxiv-2403.17033».witness_nonvanishing_auxH_weight_two`
* `Papers.«arxiv-2403.17033».reciprocalWitnessG`,
  `Papers.«arxiv-2403.17033».witness_reciprocal_branch`
* `Papers.«arxiv-2403.17033».harmonicWitnessG`,
  `Papers.«arxiv-2403.17033».infinite_poles_harmonicWitnessG`,
  `Papers.«arxiv-2403.17033».witness_harmonic_mean_branch`
* `Papers.«arxiv-2403.17033».linearWitnessF`,
  `Papers.«arxiv-2403.17033».witness_linear_combination_branch`

## Source correspondence

* `main.tex` (`arXiv:2403.17033v1`):
  - Section 1, Definition 1.6 (`main.tex:88–91`): strictness of weighted sharing levels
    `(1, 0) < (1, 1) < (1, 2) < (1, ⊤)` on transcendental entire functions.
  - Section 2, Theorem 2.1 (`main.tex:126–152`) and Section 3, Lemmas 3.1–3.2
    (`main.tex:156–196`): joint hypothesis satisfiability on `(witnessF₃, witnessG₄)` (`H ≢ 0`,
    branch `(i)`) and transcendental meromorphic witnesses realizing branches `(iv)`, `(xvii)`,
    and `(xix)` (`H ≡ 0`, `main.tex:295, 423, 448`).
-/

public section

open Asymptotics Filter Function MeromorphicOn Metric Polynomial Real Set Topology

namespace Papers.arxiv_2403_17033

/-! ### Section 1: Continuous Codiscrete Uniqueness and Exponential Building Blocks -/

/-- Two continuous maps `f, g : ℂ → ℂ` that agree on `Filter.codiscrete ℂ` are equal everywhere
on `ℂ`. -/
theorem eq_of_continuous_of_eventuallyEq_codiscrete {f g : ℂ → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] g) : f = g := by
  ext z
  have hne : f =ᶠ[𝓝[≠] z] g := mem_codiscrete_iff_forall_mem_nhdsNE.mp hfg z
  have htf : Tendsto f (𝓝[≠] z) (𝓝 (f z)) := hf.continuousAt.continuousWithinAt.tendsto
  have htg : Tendsto g (𝓝[≠] z) (𝓝 (g z)) := hg.continuousAt.continuousWithinAt.tendsto
  exact tendsto_nhds_unique (htf.congr' hne) htg

/-- If a continuous map `f : ℂ → ℂ` takes distinct values at two points `z₁, z₂ : ℂ`, then `f`
does not agree codiscretely with any constant. -/
theorem not_exists_const_of_continuous_of_ne {f : ℂ → ℂ} (hf : Continuous f)
    {z₁ z₂ : ℂ} (hne : f z₁ ≠ f z₂) :
    ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c := by
  rintro ⟨c, hc⟩
  have hfc : f = fun _ ↦ c := eq_of_continuous_of_eventuallyEq_codiscrete hf continuous_const hc
  exact hne ((congrFun hfc z₁).trans (congrFun hfc z₂).symm)

/-- Two continuous maps `f, g : ℂ → ℂ` that disagree at a single point `z : ℂ` cannot agree on
`Filter.codiscrete ℂ`. -/
theorem not_eventuallyEq_codiscrete_of_continuous_of_ne {f g : ℂ → ℂ}
    (hf : Continuous f) (hg : Continuous g) {z : ℂ} (hne : f z ≠ g z) :
    ¬ (f =ᶠ[Filter.codiscrete ℂ] g) := fun hfg ↦
  hne (congrFun (eq_of_continuous_of_eventuallyEq_codiscrete hf hg hfg) z)

private lemma exp_one_ne_one : Complex.exp 1 ≠ 1 := by
  intro h
  have hre : Real.exp 1 = 1 := by
    have hc : ((Real.exp 1 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by simpa [Complex.ofReal_exp] using h
    exact Complex.ofReal_inj.mp hc
  exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne' hre

private lemma two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma analyticAt_exp (z : ℂ) : AnalyticAt ℂ Complex.exp z :=
  Complex.differentiable_exp.analyticAt z

/-- The complex exponential `Complex.exp` is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_exp : Meromorphic Complex.exp :=
  fun z ↦ (analyticAt_exp z).meromorphicAt

/-- The complex exponential `Complex.exp` is not codiscretely constant on `ℂ`. -/
theorem not_exists_const_exp :
    ¬ ∃ c : ℂ, Complex.exp =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c :=
  not_exists_const_of_continuous_of_ne Complex.continuous_exp (z₁ := 0) (z₂ := 1) <| by
    rw [Complex.exp_zero]
    exact exp_one_ne_one.symm

/-- Nevanlinna transcendence of `Complex.exp`: `Real.log r / T(r, exp) → 0` as `r → +∞`. -/
theorem tendsto_log_div_characteristic_exp :
    Tendsto (fun r : ℝ ↦ Real.log r / ValueDistribution.characteristic Complex.exp ⊤ r)
      Filter.atTop (𝓝 0) :=
  Complex.isTranscendentalEntire_exp.isTranscendental.2.2

/-! ### Section 2: General `auxH` Vanishing and Nonvanishing Principles -/

/-- If `f` and `g` are non-constant meromorphic functions on `ℂ` that share `1` ignoring
multiplicities (`SharesIM f g 1`) but do not share `1` counting multiplicities
(`¬ SharesCM f g 1`), then `auxH f g` is not codiscretely zero. -/
theorem not_auxH_eventuallyEq_zero_of_sharesIM_of_not_sharesCM {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (him : SharesIM f g 1) (hncm : ¬ SharesCM f g 1) :
    ¬ (auxH f g =ᶠ[Filter.codiscrete ℂ] 0) := by
  intro hH
  rw [sharesCM_def] at hncm
  rcases eq_zero_or_exists_pos_valueDivisor f 1 with hf0 | ⟨z₀, hz₀⟩
  · have hg0 : valueDivisor g 1 = 0 := (valueDivisor_eq_zero_iff_of_sharesIM him).mp hf0
    exact hncm (hf0.trans hg0.symm)
  · obtain ⟨A, B, C, D, hΔ, _, hfg⟩ := exists_moebius_of_auxH_eq_zero hf hf_nc hg hg_nc hH
    obtain ⟨hAB, _⟩ := add_eq_of_pos_valueDivisor_one_of_moebius him hg hg_nc hΔ hfg hz₀
    have hAC : A - C * 1 ≠ 0 := by
      intro hAC0
      apply hΔ
      linear_combination (C + D) * hAC0 - C * hAB
    have hdiv := valueDivisor_coe_of_moebius_sub_ne_zero (w := 1) hg hg_nc hΔ hAC hfg
    have hval : -(B - D * 1) / (A - C * 1) = 1 := by
      rw [div_eq_one_iff_eq hAC]
      linear_combination -hAB
    rw [hval] at hdiv
    exact hncm hdiv

/-- Every non-degenerate Möbius transformation `f =ᶠ[codiscrete ℂ] (A * g + B) / (C * g + D)`
fixing `1` (`A + B = C + D`, `A * D - B * C ≠ 0`) satisfies
`auxH f g =ᶠ[Filter.codiscrete ℂ] 0`. -/
theorem auxH_eventuallyEq_zero_of_moebius_fixing_one {f g : ℂ → ℂ} {A B C D : ℂ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0) (hAB : A + B = C + D)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    auxH f g =ᶠ[Filter.codiscrete ℂ] 0 := by
  let f₁ : ℂ → ℂ := fun z ↦ (A * g z + B) / (C * g z + D)
  refine (auxH_congr_codiscrete hfg EventuallyEq.rfl).trans ?_
  have hCD : C ≠ 0 ∨ D ≠ 0 := by
    by_contra hnot; push Not at hnot; exact hΔ (by simp [hnot.1, hnot.2])
  have hAC : A - C ≠ 0 := fun h0 ↦ hΔ (by linear_combination (C + D) * h0 - C * hAB)
  have hB : B = C + D - A := by linear_combination hAB
  have hg_an : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, AnalyticAt ℂ g z :=
    (hg.meromorphicOn (s := Set.univ)).analyticAt_mem_codiscreteWithin
  filter_upwards [hg_an, eventually_deriv_ne_zero_codiscrete hg hg_nc,
    eventually_ne_const_codiscrete hg hg_nc 1,
    eventually_moebius_denom_ne_zero hg hg_nc hCD] with z hga hdg hg1 hden
  have hg1' : g z - 1 ≠ 0 := sub_ne_zero.mpr hg1
  have hdf₁_ev : deriv f₁ =ᶠ[𝓝 z] fun w ↦ (A * D - B * C) * deriv g w / (C * g w + D) ^ 2 := by
    have hden_nhds : ∀ᶠ w in 𝓝 z, C * g w + D ≠ 0 :=
      ((continuousAt_const.mul hga.continuousAt).add continuousAt_const).eventually_ne hden
    filter_upwards [hga.eventually_analyticAt, hden_nhds] with w hgw hdenw
    have hdN : HasDerivAt (fun u ↦ A * g u + B) (A * deriv g w) w :=
      (hgw.differentiableAt.hasDerivAt.const_mul A).add_const B
    have hdD : HasDerivAt (fun u ↦ C * g u + D) (C * deriv g w) w :=
      (hgw.differentiableAt.hasDerivAt.const_mul C).add_const D
    have hdf₁ : HasDerivAt f₁
        ((A * deriv g w * (C * g w + D) - (A * g w + B) * (C * deriv g w)) /
          (C * g w + D) ^ 2) w := hdN.fun_div hdD hdenw
    rw [hdf₁.deriv]
    ring
  have hddf₁ : deriv (deriv f₁) z =
      (((A * D - B * C) * deriv (deriv g) z) * (C * g z + D) ^ 2 -
        ((A * D - B * C) * deriv g z) * (2 * (C * g z + D) * (C * deriv g z))) /
          ((C * g z + D) ^ 2) ^ 2 := by
    rw [hdf₁_ev.deriv.eq_of_nhds]
    have hdN : HasDerivAt (fun w ↦ (A * D - B * C) * deriv g w)
        ((A * D - B * C) * deriv (deriv g) z) z :=
      hga.deriv.differentiableAt.hasDerivAt.const_mul (A * D - B * C)
    have hd_aff : HasDerivAt (fun w ↦ C * g w + D) (C * deriv g z) z :=
      (hga.differentiableAt.hasDerivAt.const_mul C).add_const D
    have hdD : HasDerivAt (fun w ↦ (C * g w + D) ^ 2)
        (2 * (C * g z + D) * (C * deriv g z)) z := by
      convert hd_aff.fun_mul hd_aff using 1
      · ext w; exact sq (C * g w + D)
      · ring
    exact (hdN.fun_div hdD (pow_ne_zero 2 hden)).deriv
  have hf₁_sub : f₁ z - 1 = (A - C) * (g z - 1) / (C * g z + D) := by
    dsimp only [f₁]
    rw [eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden, one_mul, hB]
    ring
  have hΔ_eq : A * D - B * C = (A - C) * (C + D) := by rw [hB]; ring
  rw [auxH_apply, Pi.zero_apply, hdf₁_ev.eq_of_nhds, hddf₁, hf₁_sub]
  have hdf₁_ne : (A * D - B * C) * deriv g z ≠ 0 := mul_ne_zero hΔ hdg
  have hf₁1_ne : (A - C) * (g z - 1) ≠ 0 := mul_ne_zero hAC hg1'
  field_simp [hdg, hg1', hden, hdf₁_ne, hf₁1_ne, hΔ, hAC]
  rw [hΔ_eq]
  ring

/-! ### Section 3: Transcendental Entire Family `1 + z ^ n * Complex.exp z` -/

private noncomputable def expPowWitness (n : ℕ) (z : ℂ) : ℂ :=
  1 + z ^ n * Complex.exp z

private lemma differentiable_expPowWitness (n : ℕ) : Differentiable ℂ (expPowWitness n) :=
  (differentiable_const (1 : ℂ)).add ((differentiable_id.pow n).mul Complex.differentiable_exp)

private lemma meromorphic_expPowWitness (n : ℕ) : Meromorphic (expPowWitness n) :=
  fun z ↦ ((differentiable_expPowWitness n).analyticAt z).meromorphicAt

private lemma isTranscendentalEntire_expPowWitness (n : ℕ) :
    Complex.IsTranscendentalEntire (expPowWitness n) := by
  refine ⟨differentiable_expPowWitness n, fun p hp ↦ ?_⟩
  let q : ℂ[X] := p - (1 + Polynomial.X ^ n)
  have hq0 : q = 0 := by
    by_contra hq_ne
    have hfin : {z : ℂ | q.eval z = 0}.Finite := Polynomial.finite_setOfPred_isRoot hq_ne
    have hinf : {z : ℂ | q.eval z = 0}.Infinite := by
      refine (Set.infinite_range_of_injective
        (f := fun k : ℤ ↦ (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) ?_).mono ?_
      · intro k₁ k₂ hk
        exact_mod_cast mul_right_cancel₀ two_pi_I_ne_zero hk
      · rintro _ ⟨k, rfl⟩
        have hz := congrFun hp ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))
        have hexp : Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
          simpa [mul_assoc] using Complex.exp_int_mul_two_pi_mul_I k
        simp only [Set.mem_ofPred_eq, q, Polynomial.eval_sub, Polynomial.eval_add,
          Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, ← hz, expPowWitness,
          hexp, mul_one, sub_self]
    exact hinf hfin
  have hp1 := congrFun hp 1
  have hq1 : q.eval 1 = 0 := by simp [hq0]
  have hp1_val : p.eval 1 = 2 := by
    dsimp only [q] at hq1
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow] at hq1
    linear_combination hq1
  have hexp1 : Complex.exp 1 = 1 := by
    dsimp only [expPowWitness] at hp1
    rw [one_pow, one_mul, hp1_val] at hp1
    linear_combination hp1
  exact exp_one_ne_one hexp1

private lemma not_exists_const_expPowWitness {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ c : ℂ, expPowWitness n =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c := by
  refine not_exists_const_of_continuous_of_ne (differentiable_expPowWitness n).continuous
    (z₁ := 0) (z₂ := 1) fun h ↦ ?_
  have hn0 : n ≠ 0 := by omega
  simp only [expPowWitness, zero_pow hn0, zero_mul, add_zero, one_pow, one_mul] at h
  exact Complex.exp_ne_zero 1 (by linear_combination -h)

private lemma valueDivisor_expPowWitness_one (n : ℕ) (z : ℂ) :
    valueDivisor (expPowWitness n) 1 z = if z = 0 then (n : ℤ) else 0 := by
  have h1_coe : (1 : WithTop ℂ) = ((1 : ℂ) : WithTop ℂ) := rfl
  rw [h1_coe, valueDivisor_coe]
  let ψ : ℂ → ℂ := fun w ↦ expPowWitness n w - 1
  have hψ_eq : ψ = fun w ↦ w ^ n * Complex.exp w := by
    ext w; dsimp only [ψ, expPowWitness]; ring
  have hψ_mero : MeromorphicOn ψ Set.univ :=
    ((meromorphic_expPowWitness n).fun_sub (Meromorphic.const 1)).meromorphicOn
  change max (MeromorphicOn.divisor ψ Set.univ z) 0 = if z = 0 then (n : ℤ) else 0
  rw [hψ_mero.divisor_apply (mem_univ z)]
  by_cases hz : z = 0
  · subst hz
    have hord : meromorphicOrderAt ψ 0 = ((n : ℤ) : WithTop ℤ) := by
      rw [meromorphicOrderAt_eq_int_iff (hψ_mero 0 (mem_univ 0))]
      refine ⟨Complex.exp, analyticAt_exp 0, Complex.exp_ne_zero 0,
        Eventually.of_forall fun w ↦ ?_⟩
      simp [hψ_eq, zpow_natCast, smul_eq_mul]
    rw [hord, WithTop.untop₀_coe, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    omega
  · have hord : meromorphicOrderAt ψ z = ((0 : ℤ) : WithTop ℤ) := by
      rw [meromorphicOrderAt_eq_int_iff (hψ_mero z (mem_univ z))]
      refine ⟨fun w ↦ w ^ n * Complex.exp w,
        (analyticAt_id.pow n).mul (analyticAt_exp z),
        mul_ne_zero (pow_ne_zero n hz) (Complex.exp_ne_zero z),
        Eventually.of_forall fun w ↦ ?_⟩
      simp [hψ_eq]
    rw [hord, WithTop.untop₀_coe, ite_eq_right_iff.mpr fun h ↦ absurd h hz]
    rfl

/-! ### Section 4: Strict Hierarchy of Weighted Value Sharing at `1` -/

/-- Transcendental entire witness `1 + z * Complex.exp z` attaining `1` only at `0` with
multiplicity `1`. -/
noncomputable def witnessF₁ (z : ℂ) : ℂ :=
  1 + z * Complex.exp z

theorem witnessF₁_def : witnessF₁ = fun z : ℂ ↦ 1 + z * Complex.exp z := by rfl

@[simp, grind =]
theorem witnessF₁_apply (z : ℂ) : witnessF₁ z = 1 + z * Complex.exp z := by rfl

private lemma witnessF₁_eq_expPowWitness : witnessF₁ = expPowWitness 1 := by
  ext z; simp [expPowWitness]

/-- Transcendental entire witness `1 + z ^ 2 * Complex.exp z` attaining `1` only at `0` with
multiplicity `2`. -/
noncomputable def witnessF₂ (z : ℂ) : ℂ :=
  1 + z ^ 2 * Complex.exp z

theorem witnessF₂_def : witnessF₂ = fun z : ℂ ↦ 1 + z ^ 2 * Complex.exp z := by rfl

@[simp, grind =]
theorem witnessF₂_apply (z : ℂ) : witnessF₂ z = 1 + z ^ 2 * Complex.exp z := by rfl

/-- Transcendental entire witness `1 + z ^ 3 * Complex.exp z` attaining `1` only at `0` with
multiplicity `3`. -/
noncomputable def witnessF₃ (z : ℂ) : ℂ :=
  1 + z ^ 3 * Complex.exp z

theorem witnessF₃_def : witnessF₃ = fun z : ℂ ↦ 1 + z ^ 3 * Complex.exp z := by rfl

@[simp, grind =]
theorem witnessF₃_apply (z : ℂ) : witnessF₃ z = 1 + z ^ 3 * Complex.exp z := by rfl

/-- Transcendental entire witness `1 + z ^ 4 * Complex.exp z` attaining `1` only at `0` with
multiplicity `4`. -/
noncomputable def witnessG₄ (z : ℂ) : ℂ :=
  1 + z ^ 4 * Complex.exp z

theorem witnessG₄_def : witnessG₄ = fun z : ℂ ↦ 1 + z ^ 4 * Complex.exp z := by rfl

@[simp, grind =]
theorem witnessG₄_apply (z : ℂ) : witnessG₄ z = 1 + z ^ 4 * Complex.exp z := by rfl

/-- `witnessF₁` is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_witnessF₁ : Meromorphic witnessF₁ :=
  witnessF₁_eq_expPowWitness ▸ meromorphic_expPowWitness 1

/-- `witnessF₂` is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_witnessF₂ : Meromorphic witnessF₂ :=
  meromorphic_expPowWitness 2

/-- `witnessF₃` is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_witnessF₃ : Meromorphic witnessF₃ :=
  meromorphic_expPowWitness 3

/-- `witnessG₄` is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_witnessG₄ : Meromorphic witnessG₄ :=
  meromorphic_expPowWitness 4

/-- `witnessF₁` is not codiscretely constant on `ℂ`. -/
theorem not_exists_const_witnessF₁ :
    ¬ ∃ c : ℂ, witnessF₁ =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c :=
  witnessF₁_eq_expPowWitness ▸ not_exists_const_expPowWitness (by decide)

/-- `witnessF₂` is not codiscretely constant on `ℂ`. -/
theorem not_exists_const_witnessF₂ :
    ¬ ∃ c : ℂ, witnessF₂ =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c :=
  not_exists_const_expPowWitness (by decide)

/-- `witnessF₃` is not codiscretely constant on `ℂ`. -/
theorem not_exists_const_witnessF₃ :
    ¬ ∃ c : ℂ, witnessF₃ =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c :=
  not_exists_const_expPowWitness (by decide)

/-- `witnessG₄` is not codiscretely constant on `ℂ`. -/
theorem not_exists_const_witnessG₄ :
    ¬ ∃ c : ℂ, witnessG₄ =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c :=
  not_exists_const_expPowWitness (by decide)

/-- Nevanlinna transcendence of `witnessF₁`: `Real.log r / T(r, witnessF₁) → 0` as `r → +∞`. -/
theorem tendsto_log_div_characteristic_witnessF₁ :
    Tendsto (fun r : ℝ ↦ Real.log r / ValueDistribution.characteristic witnessF₁ ⊤ r)
      Filter.atTop (𝓝 0) :=
  (witnessF₁_eq_expPowWitness ▸ isTranscendentalEntire_expPowWitness 1).isTranscendental.2.2

/-- Nevanlinna transcendence of `witnessF₂`: `Real.log r / T(r, witnessF₂) → 0` as `r → +∞`. -/
theorem tendsto_log_div_characteristic_witnessF₂ :
    Tendsto (fun r : ℝ ↦ Real.log r / ValueDistribution.characteristic witnessF₂ ⊤ r)
      Filter.atTop (𝓝 0) :=
  (isTranscendentalEntire_expPowWitness 2).isTranscendental.2.2

/-- Nevanlinna transcendence of `witnessF₃`: `Real.log r / T(r, witnessF₃) → 0` as `r → +∞`. -/
theorem tendsto_log_div_characteristic_witnessF₃ :
    Tendsto (fun r : ℝ ↦ Real.log r / ValueDistribution.characteristic witnessF₃ ⊤ r)
      Filter.atTop (𝓝 0) :=
  (isTranscendentalEntire_expPowWitness 3).isTranscendental.2.2

/-- Nevanlinna transcendence of `witnessG₄`: `Real.log r / T(r, witnessG₄) → 0` as `r → +∞`. -/
theorem tendsto_log_div_characteristic_witnessG₄ :
    Tendsto (fun r : ℝ ↦ Real.log r / ValueDistribution.characteristic witnessG₄ ⊤ r)
      Filter.atTop (𝓝 0) :=
  (isTranscendentalEntire_expPowWitness 4).isTranscendental.2.2

/-- Exact `1`-point multiplicity divisor of `witnessF₁`: `1` at `0` and `0` elsewhere. -/
theorem valueDivisor_witnessF₁_one (z : ℂ) :
    valueDivisor witnessF₁ 1 z = if z = 0 then 1 else 0 := by
  simpa [witnessF₁_eq_expPowWitness] using valueDivisor_expPowWitness_one 1 z

/-- Exact `1`-point multiplicity divisor of `witnessF₂`: `2` at `0` and `0` elsewhere. -/
theorem valueDivisor_witnessF₂_one (z : ℂ) :
    valueDivisor witnessF₂ 1 z = if z = 0 then 2 else 0 :=
  valueDivisor_expPowWitness_one 2 z

/-- Exact `1`-point multiplicity divisor of `witnessF₃`: `3` at `0` and `0` elsewhere. -/
theorem valueDivisor_witnessF₃_one (z : ℂ) :
    valueDivisor witnessF₃ 1 z = if z = 0 then 3 else 0 :=
  valueDivisor_expPowWitness_one 3 z

/-- Exact `1`-point multiplicity divisor of `witnessG₄`: `4` at `0` and `0` elsewhere. -/
theorem valueDivisor_witnessG₄_one (z : ℂ) :
    valueDivisor witnessG₄ 1 z = if z = 0 then 4 else 0 :=
  valueDivisor_expPowWitness_one 4 z

/-- `witnessF₁` and `witnessF₂` share `1` with weight `0` (ignoring multiplicities). -/
theorem sharesWithWeight_witnessF₁_witnessF₂_zero :
    SharesWithWeight witnessF₁ witnessF₂ 1 0 := by
  rw [sharesWithWeight_iff]
  intro z
  change weightedPointSet witnessF₁ 1 (0 : ℕ) z = weightedPointSet witnessF₂ 1 (0 : ℕ) z
  rw [weightedPointSet_apply, weightedPointSet_apply,
    valueDivisor_witnessF₁_one, valueDivisor_witnessF₂_one]
  split_ifs <;> rfl

/-- `witnessF₁` and `witnessF₂` share `1` ignoring multiplicities (`SharesIM`). -/
theorem sharesIM_witnessF₁_witnessF₂ : SharesIM witnessF₁ witnessF₂ 1 :=
  sharesWithWeight_witnessF₁_witnessF₂_zero.sharesIM

/-- `witnessF₁` and `witnessF₂` do not share `1` with weight `1`. -/
theorem not_sharesWithWeight_witnessF₁_witnessF₂_one :
    ¬ SharesWithWeight witnessF₁ witnessF₂ 1 1 := by
  intro h
  have h0 : weightedPointSet witnessF₁ 1 (1 : ℕ) 0 = weightedPointSet witnessF₂ 1 (1 : ℕ) 0 :=
    sharesWithWeight_iff.mp h 0
  rw [weightedPointSet_apply, weightedPointSet_apply,
    valueDivisor_witnessF₁_one, valueDivisor_witnessF₂_one] at h0
  norm_num at h0

/-- `auxH witnessF₁ witnessF₂` does not vanish on `Filter.codiscrete ℂ`. -/
theorem auxH_witnessF₁_witnessF₂_not_zero :
    ¬ (auxH witnessF₁ witnessF₂ =ᶠ[Filter.codiscrete ℂ] 0) :=
  not_auxH_eventuallyEq_zero_of_sharesIM_of_not_sharesCM
    meromorphic_witnessF₁ not_exists_const_witnessF₁
    meromorphic_witnessF₂ not_exists_const_witnessF₂
    sharesIM_witnessF₁_witnessF₂
    (fun hcm ↦ not_sharesWithWeight_witnessF₁_witnessF₂_one (hcm.sharesWithWeight 1))

/-- `witnessF₂` and `witnessF₃` share `1` with weight `1`. -/
theorem sharesWithWeight_witnessF₂_witnessF₃_one :
    SharesWithWeight witnessF₂ witnessF₃ 1 1 := by
  rw [sharesWithWeight_iff]
  intro z
  change weightedPointSet witnessF₂ 1 (1 : ℕ) z = weightedPointSet witnessF₃ 1 (1 : ℕ) z
  rw [weightedPointSet_apply, weightedPointSet_apply,
    valueDivisor_witnessF₂_one, valueDivisor_witnessF₃_one]
  split_ifs <;> rfl

/-- `witnessF₂` and `witnessF₃` do not share `1` with weight `2`. -/
theorem not_sharesWithWeight_witnessF₂_witnessF₃_two :
    ¬ SharesWithWeight witnessF₂ witnessF₃ 1 2 := by
  intro h
  have h0 : weightedPointSet witnessF₂ 1 (2 : ℕ) 0 = weightedPointSet witnessF₃ 1 (2 : ℕ) 0 :=
    sharesWithWeight_iff.mp h 0
  rw [weightedPointSet_apply, weightedPointSet_apply,
    valueDivisor_witnessF₂_one, valueDivisor_witnessF₃_one] at h0
  norm_num at h0

/-- `auxH witnessF₂ witnessF₃` does not vanish on `Filter.codiscrete ℂ`. -/
theorem auxH_witnessF₂_witnessF₃_not_zero :
    ¬ (auxH witnessF₂ witnessF₃ =ᶠ[Filter.codiscrete ℂ] 0) :=
  not_auxH_eventuallyEq_zero_of_sharesIM_of_not_sharesCM
    meromorphic_witnessF₂ not_exists_const_witnessF₂
    meromorphic_witnessF₃ not_exists_const_witnessF₃
    sharesWithWeight_witnessF₂_witnessF₃_one.sharesIM
    (fun hcm ↦ not_sharesWithWeight_witnessF₂_witnessF₃_two (hcm.sharesWithWeight 2))

/-- `witnessF₃` and `witnessG₄` share `1` with weight `2`. -/
theorem sharesWithWeight_witnessF₃_witnessG₄_two :
    SharesWithWeight witnessF₃ witnessG₄ 1 2 := by
  rw [sharesWithWeight_iff]
  intro z
  change weightedPointSet witnessF₃ 1 (2 : ℕ) z = weightedPointSet witnessG₄ 1 (2 : ℕ) z
  rw [weightedPointSet_apply, weightedPointSet_apply,
    valueDivisor_witnessF₃_one, valueDivisor_witnessG₄_one]
  split_ifs <;> rfl

/-- `witnessF₃` and `witnessG₄` do not share `1` with weight `3`. -/
theorem not_sharesWithWeight_witnessF₃_witnessG₄_three :
    ¬ SharesWithWeight witnessF₃ witnessG₄ 1 3 := by
  intro h
  have h0 : weightedPointSet witnessF₃ 1 (3 : ℕ) 0 = weightedPointSet witnessG₄ 1 (3 : ℕ) 0 :=
    sharesWithWeight_iff.mp h 0
  rw [weightedPointSet_apply, weightedPointSet_apply,
    valueDivisor_witnessF₃_one, valueDivisor_witnessG₄_one] at h0
  norm_num at h0

/-- `witnessF₃` and `witnessG₄` do not share `1` counting multiplicities (`SharesCM`). -/
theorem not_sharesCM_witnessF₃_witnessG₄_one :
    ¬ SharesCM witnessF₃ witnessG₄ 1 := fun hcm ↦
  not_sharesWithWeight_witnessF₃_witnessG₄_three (hcm.sharesWithWeight 3)

/-- `auxH witnessF₃ witnessG₄` does not vanish on `Filter.codiscrete ℂ`. -/
theorem auxH_witnessF₃_witnessG₄_not_zero :
    ¬ (auxH witnessF₃ witnessG₄ =ᶠ[Filter.codiscrete ℂ] 0) :=
  not_auxH_eventuallyEq_zero_of_sharesIM_of_not_sharesCM
    meromorphic_witnessF₃ not_exists_const_witnessF₃
    meromorphic_witnessG₄ not_exists_const_witnessG₄
    sharesWithWeight_witnessF₃_witnessG₄_two.sharesIM
    not_sharesCM_witnessF₃_witnessG₄_one

private lemma deriv_witnessF₃ :
    deriv witnessF₃ = fun z ↦ (3 * z ^ 2 + z ^ 3) * Complex.exp z := by
  ext z
  have hd : HasDerivAt witnessF₃
      (0 + ((3 : ℕ) * z ^ (3 - 1) * Complex.exp z + z ^ 3 * Complex.exp z)) z := by
    unfold witnessF₃
    exact (hasDerivAt_const z (1 : ℂ)).add
      (((hasDerivAt_pow 3 z).fun_mul (Complex.hasDerivAt_exp z)).congr_deriv (by ring))
  rw [hd.deriv]
  ring

private lemma deriv2_witnessF₃ :
    deriv (deriv witnessF₃) = fun z ↦ (6 * z + 6 * z ^ 2 + z ^ 3) * Complex.exp z := by
  rw [deriv_witnessF₃]
  ext z
  have hp : HasDerivAt (fun w : ℂ ↦ 3 * w ^ 2 + w ^ 3)
      (3 * ((2 : ℕ) * z ^ (2 - 1)) + (3 : ℕ) * z ^ (3 - 1)) z :=
    ((hasDerivAt_pow 2 z).const_mul 3).add (hasDerivAt_pow 3 z)
  rw [(hp.fun_mul (Complex.hasDerivAt_exp z)).deriv]
  ring

private lemma deriv_witnessG₄ :
    deriv witnessG₄ = fun z ↦ (4 * z ^ 3 + z ^ 4) * Complex.exp z := by
  ext z
  have hd : HasDerivAt witnessG₄
      (0 + ((4 : ℕ) * z ^ (4 - 1) * Complex.exp z + z ^ 4 * Complex.exp z)) z := by
    unfold witnessG₄
    exact (hasDerivAt_const z (1 : ℂ)).add
      (((hasDerivAt_pow 4 z).fun_mul (Complex.hasDerivAt_exp z)).congr_deriv (by ring))
  rw [hd.deriv]
  ring

private lemma deriv2_witnessG₄ :
    deriv (deriv witnessG₄) = fun z ↦ (12 * z ^ 2 + 8 * z ^ 3 + z ^ 4) * Complex.exp z := by
  rw [deriv_witnessG₄]
  ext z
  have hp : HasDerivAt (fun w : ℂ ↦ 4 * w ^ 3 + w ^ 4)
      (4 * ((3 : ℕ) * z ^ (3 - 1)) + (4 : ℕ) * z ^ (4 - 1)) z :=
    ((hasDerivAt_pow 3 z).const_mul 4).add (hasDerivAt_pow 4 z)
  rw [(hp.fun_mul (Complex.hasDerivAt_exp z)).deriv]
  ring

/-- Explicit point evaluation `auxH witnessF₃ witnessG₄ 1 = 21 / 20`, independently certifying
that `auxH witnessF₃ witnessG₄` is nonzero. -/
theorem auxH_witnessF₃_witnessG₄_one :
    auxH witnessF₃ witnessG₄ 1 = 21 / 20 := by
  have he : Complex.exp 1 ≠ 0 := Complex.exp_ne_zero 1
  rw [auxH_apply, deriv2_witnessF₃, deriv_witnessF₃, deriv2_witnessG₄, deriv_witnessG₄,
    witnessF₃_apply, witnessG₄_apply]
  field_simp [he]
  ring

/-- Complete non-vacuity benchmark for the `H ≢ 0` regime at weight two: `witnessF₃` and
`witnessG₄` are transcendental entire non-constant meromorphic functions sharing `(1, 2)` (and
 hence `(1, 1)` and `(1, 0)`) without sharing `1` CM, satisfying `auxH ≠ᶠ 0`, and realizing both
the simple `1`-point bound and the joint weight-two characteristic bound at `a = 2, b = 3`. -/
theorem witness_nonvanishing_auxH_weight_two :
    Meromorphic witnessF₃ ∧
      (¬ ∃ c : ℂ, witnessF₃ =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c) ∧
      Meromorphic witnessG₄ ∧
      (¬ ∃ c : ℂ, witnessG₄ =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c) ∧
      SharesWithWeight witnessF₃ witnessG₄ 1 2 ∧
      SharesWithWeight witnessF₃ witnessG₄ 1 1 ∧
      SharesWithWeight witnessF₃ witnessG₄ 1 0 ∧
      ¬ SharesCM witnessF₃ witnessG₄ 1 ∧
      ¬ (auxH witnessF₃ witnessG₄ =ᶠ[Filter.codiscrete ℂ] 0) ∧
      (∃ Sf Sg : ℝ → ℝ, IsSmallQuantity witnessF₃ Sf ∧ IsSmallQuantity witnessG₄ Sg ∧
        ∀ r : ℝ, reducedSimpleLogCounting witnessF₃ 1 r ≤
          ValueDistribution.logCounting (auxH witnessF₃ witnessG₄) ⊤ r + Sf r + Sg r) ∧
      (∃ Sf Sg : ℝ → ℝ, IsSmallQuantity witnessF₃ Sf ∧ IsSmallQuantity witnessG₄ Sg ∧
        ∀ r : ℝ, 3 * maxCharacteristic witnessF₃ witnessG₄ r ≤
          logCountingWeightTwo witnessF₃ ⊤ r + logCountingWeightTwo witnessG₄ ⊤ r +
            logCountingWeightTwo witnessF₃ 0 r + logCountingWeightTwo witnessG₄ 0 r +
            maxLogCountingWeightTwo witnessF₃ witnessG₄ (2 : ℂ) r +
            maxLogCountingWeightTwo witnessF₃ witnessG₄ (3 : ℂ) r + Sf r + Sg r) := by
  have h1 : SharesWithWeight witnessF₃ witnessG₄ 1 1 :=
    sharesWithWeight_witnessF₃_witnessG₄_two.mono (by decide)
  have h0 : SharesWithWeight witnessF₃ witnessG₄ 1 0 :=
    sharesWithWeight_witnessF₃_witnessG₄_two.mono (by decide)
  refine ⟨meromorphic_witnessF₃, not_exists_const_witnessF₃,
    meromorphic_witnessG₄, not_exists_const_witnessG₄,
    sharesWithWeight_witnessF₃_witnessG₄_two, h1, h0,
    not_sharesCM_witnessF₃_witnessG₄_one, auxH_witnessF₃_witnessG₄_not_zero,
    lemma_3_1_left meromorphic_witnessF₃ not_exists_const_witnessF₃
      meromorphic_witnessG₄ not_exists_const_witnessG₄ h1 auxH_witnessF₃_witnessG₄_not_zero,
    bound_of_auxH_not_zero meromorphic_witnessF₃ not_exists_const_witnessF₃
      meromorphic_witnessG₄ not_exists_const_witnessG₄
      sharesWithWeight_witnessF₃_witnessG₄_two auxH_witnessF₃_witnessG₄_not_zero
      (a := 2) (b := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### Section 5: Transcendental Meromorphic Witnesses for Algebraic Branches (`auxH =ᶠ 0`) -/

/-- Transcendental entire partner `z ↦ Complex.exp (-z)` realizing the reciprocal branch
`f * g = 1` with `f = Complex.exp`. -/
noncomputable def reciprocalWitnessG (z : ℂ) : ℂ :=
  Complex.exp (-z)

theorem reciprocalWitnessG_def : reciprocalWitnessG = fun z : ℂ ↦ Complex.exp (-z) := by rfl

@[simp, grind =]
theorem reciprocalWitnessG_apply (z : ℂ) : reciprocalWitnessG z = Complex.exp (-z) := by rfl

/-- `reciprocalWitnessG` is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_reciprocalWitnessG : Meromorphic reciprocalWitnessG :=
  fun z ↦ ((Complex.differentiable_exp.comp differentiable_neg).analyticAt z).meromorphicAt

/-- `reciprocalWitnessG` is not codiscretely constant on `ℂ`. -/
theorem not_exists_const_reciprocalWitnessG :
    ¬ ∃ c : ℂ, reciprocalWitnessG =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c := by
  refine not_exists_const_of_continuous_of_ne
    (Complex.continuous_exp.comp continuous_neg) (z₁ := 0) (z₂ := 1) ?_
  rw [reciprocalWitnessG_apply, reciprocalWitnessG_apply, neg_zero, Complex.exp_zero,
    Complex.exp_neg]
  intro h
  exact exp_one_ne_one (inv_eq_one.mp h.symm)

/-- Nevanlinna transcendence of `reciprocalWitnessG`. -/
theorem tendsto_log_div_characteristic_reciprocalWitnessG :
    Tendsto (fun r : ℝ ↦ Real.log r / ValueDistribution.characteristic reciprocalWitnessG ⊤ r)
      Filter.atTop (𝓝 0) := by
  have hte : Complex.IsTranscendentalEntire reciprocalWitnessG := by
    convert Complex.isTranscendentalEntire_const_mul_exp_add
      (a := (1 : ℂ)) (b := (-1 : ℂ)) (c := (0 : ℂ)) one_ne_zero (by norm_num) using 1
    ext z; simp [reciprocalWitnessG]
  exact hte.isTranscendental.2.2

/-- `Complex.exp` and `reciprocalWitnessG` satisfy `f z * g z = 1` everywhere on `ℂ`. -/
theorem mul_exp_reciprocalWitnessG (z : ℂ) :
    Complex.exp z * reciprocalWitnessG z = 1 := by
  rw [reciprocalWitnessG_apply, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

/-- `Complex.exp` and `reciprocalWitnessG` share `1` counting multiplicities (`SharesCM`). -/
theorem sharesCM_exp_reciprocalWitnessG :
    SharesCM Complex.exp reciprocalWitnessG 1 := by
  rw [sharesCM_def]
  have hmoeb : Complex.exp =ᶠ[Filter.codiscrete ℂ]
      fun z ↦ (0 * reciprocalWitnessG z + 1) / (1 * reciprocalWitnessG z + 0) :=
    Eventually.of_forall fun z ↦ by simp [reciprocalWitnessG_apply, Complex.exp_neg]
  have hdiv := valueDivisor_coe_of_moebius_sub_ne_zero (w := 1)
    meromorphic_reciprocalWitnessG not_exists_const_reciprocalWitnessG
    (A := 0) (B := 1) (C := 1) (D := 0) (by norm_num) (by norm_num) hmoeb
  simpa using hdiv

/-- `Complex.exp` and `reciprocalWitnessG` share `(1, 2)`. -/
theorem sharesWithWeight_exp_reciprocalWitnessG_two :
    SharesWithWeight Complex.exp reciprocalWitnessG 1 2 :=
  sharesCM_exp_reciprocalWitnessG.sharesWithWeight 2

/-- `Complex.exp` and `reciprocalWitnessG` do not agree on `Filter.codiscrete ℂ`. -/
theorem not_eventuallyEq_exp_reciprocalWitnessG :
    ¬ (Complex.exp =ᶠ[Filter.codiscrete ℂ] reciprocalWitnessG) := by
  refine not_eventuallyEq_codiscrete_of_continuous_of_ne Complex.continuous_exp
    (Complex.continuous_exp.comp continuous_neg) (z := 1) fun h ↦ ?_
  rw [reciprocalWitnessG_apply] at h
  have h2 : Complex.exp 2 = 1 := by
    calc Complex.exp 2 = Complex.exp (1 + 1) := by norm_num
      _ = Complex.exp 1 * Complex.exp 1 := Complex.exp_add 1 1
      _ = Complex.exp 1 * Complex.exp (-1) := by rw [← h]
      _ = Complex.exp (1 + (-1)) := (Complex.exp_add 1 (-1)).symm
      _ = 1 := by simp
  have hre : Real.exp 2 = 1 := by
    have hc : ((Real.exp 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by simpa [Complex.ofReal_exp] using h2
    exact Complex.ofReal_inj.mp hc
  exact (Real.one_lt_exp_iff.mpr two_pos).ne' hre

/-- `auxH Complex.exp reciprocalWitnessG` vanishes on `Filter.codiscrete ℂ`. -/
theorem auxH_exp_reciprocalWitnessG_eventuallyEq_zero :
    auxH Complex.exp reciprocalWitnessG =ᶠ[Filter.codiscrete ℂ] 0 :=
  auxH_eventuallyEq_zero_of_moebius_fixing_one
    meromorphic_reciprocalWitnessG not_exists_const_reciprocalWitnessG
    (A := 0) (B := 1) (C := 1) (D := 0) (by norm_num) (by norm_num)
    (Eventually.of_forall fun z ↦ by simp [reciprocalWitnessG_apply, Complex.exp_neg])

/-- Transcendental entire witness pair `(Complex.exp, reciprocalWitnessG)` realizing the
reciprocal uniqueness branch `f * g = 1` under `(1, 2)` sharing with `f ≠ᶠ g` and `auxH =ᶠ 0`. -/
theorem witness_reciprocal_branch :
    Meromorphic Complex.exp ∧
      (¬ ∃ c : ℂ, Complex.exp =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c) ∧
      Meromorphic reciprocalWitnessG ∧
      (¬ ∃ c : ℂ, reciprocalWitnessG =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c) ∧
      SharesWithWeight Complex.exp reciprocalWitnessG 1 2 ∧
      ¬ (Complex.exp =ᶠ[Filter.codiscrete ℂ] reciprocalWitnessG) ∧
      auxH Complex.exp reciprocalWitnessG =ᶠ[Filter.codiscrete ℂ] 0 ∧
      ∀ z : ℂ, Complex.exp z * reciprocalWitnessG z = 1 :=
  ⟨meromorphic_exp, not_exists_const_exp,
    meromorphic_reciprocalWitnessG, not_exists_const_reciprocalWitnessG,
    sharesWithWeight_exp_reciprocalWitnessG_two, not_eventuallyEq_exp_reciprocalWitnessG,
    auxH_exp_reciprocalWitnessG_eventuallyEq_zero, mul_exp_reciprocalWitnessG⟩

/-- Transcendental meromorphic partner `z ↦ Complex.exp z / (2 * Complex.exp z - 1)` with
infinitely many poles in `ℂ`, realizing `1 / f + 1 / g = 2` with `f = Complex.exp` at
`a = 1 / 2, b = 2`. -/
noncomputable def harmonicWitnessG (z : ℂ) : ℂ :=
  Complex.exp z / (2 * Complex.exp z - 1)

theorem harmonicWitnessG_def :
    harmonicWitnessG = fun z : ℂ ↦ Complex.exp z / (2 * Complex.exp z - 1) := by rfl

@[simp, grind =]
theorem harmonicWitnessG_apply (z : ℂ) :
    harmonicWitnessG z = Complex.exp z / (2 * Complex.exp z - 1) := by rfl

private lemma harmonicWitnessG_moebius :
    harmonicWitnessG =ᶠ[Filter.codiscrete ℂ]
      fun z ↦ (1 * Complex.exp z + 0) / (2 * Complex.exp z + (-1)) :=
  Eventually.of_forall fun z ↦ by simp [harmonicWitnessG_apply, sub_eq_add_neg]

/-- `harmonicWitnessG` is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_harmonicWitnessG : Meromorphic harmonicWitnessG :=
  meromorphic_of_moebius meromorphic_exp harmonicWitnessG_moebius

/-- `harmonicWitnessG` is not codiscretely constant on `ℂ`. -/
theorem not_exists_const_harmonicWitnessG :
    ¬ ∃ c : ℂ, harmonicWitnessG =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c :=
  not_exists_const_of_moebius meromorphic_exp not_exists_const_exp (by norm_num)
    harmonicWitnessG_moebius

/-- Nevanlinna transcendence of `harmonicWitnessG`:
`Real.log r / T(r, harmonicWitnessG) → 0` as `r → +∞`. -/
theorem tendsto_log_div_characteristic_harmonicWitnessG :
    Tendsto (fun r : ℝ ↦ Real.log r / ValueDistribution.characteristic harmonicWitnessG ⊤ r)
      Filter.atTop (𝓝 0) := by
  have hO := isBigO_characteristic_sub_of_moebius meromorphic_exp (by norm_num)
    harmonicWitnessG_moebius
  obtain ⟨M, hM⟩ := Asymptotics.isBigO_iff.mp hO
  have hlim_exp := tendsto_log_div_characteristic_exp
  have hT_top :=
    Complex.isTranscendentalEntire_exp.isTranscendental.tendsto_characteristic_top_atTop
  refine squeeze_zero_norm' ?_ (hlim_exp.const_mul 2 |> fun h ↦ by simpa using h)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hM,
    hT_top.eventually_ge_atTop (2 * max M 1)] with r hr1 hrM hrT
  have hdiff : |ValueDistribution.characteristic harmonicWitnessG ⊤ r -
      ValueDistribution.characteristic Complex.exp ⊤ r| ≤ M := by simpa using hrM
  have hM1 : 1 ≤ max M 1 := le_max_right M 1
  have hMM : M ≤ max M 1 := le_max_left M 1
  have hTg_ge : (1 / 2) * ValueDistribution.characteristic Complex.exp ⊤ r ≤
      ValueDistribution.characteristic harmonicWitnessG ⊤ r := by
    linarith [neg_abs_le (ValueDistribution.characteristic harmonicWitnessG ⊤ r -
      ValueDistribution.characteristic Complex.exp ⊤ r)]
  have hTe_pos : 0 < ValueDistribution.characteristic Complex.exp ⊤ r := by linarith
  have hTg_pos : 0 < ValueDistribution.characteristic harmonicWitnessG ⊤ r := by linarith
  have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr1
  rw [Real.norm_of_nonneg (div_nonneg hlog_nn hTg_pos.le)]
  calc Real.log r / ValueDistribution.characteristic harmonicWitnessG ⊤ r
      ≤ Real.log r / ((1 / 2) * ValueDistribution.characteristic Complex.exp ⊤ r) :=
        div_le_div_of_nonneg_left hlog_nn (by positivity) hTg_ge
    _ = 2 * (Real.log r / ValueDistribution.characteristic Complex.exp ⊤ r) := by ring

private lemma pole_harmonicWitnessG_seq (k : ℤ) :
    0 < valueDivisor harmonicWitnessG ⊤
      (-(Real.log 2 : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
  let z : ℂ := -(Real.log 2 : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
  have htrans := valueDivisor_top_of_moebius_ne_zero meromorphic_exp not_exists_const_exp
    (A := 1) (B := 0) (C := 2) (D := -1) (by norm_num) (by norm_num) harmonicWitnessG_moebius
  have hval : (-(-1 : ℂ) / 2 : ℂ) = 1 / 2 := by norm_num
  rw [htrans, hval, valueDivisor_coe]
  let h : ℂ → ℂ := fun w ↦ Complex.exp w - 1 / 2
  have hh_mero : MeromorphicOn h Set.univ :=
    (meromorphic_exp.fun_sub (Meromorphic.const (1 / 2))).meromorphicOn
  have hexp_z : Complex.exp z = 1 / 2 := by
    dsimp only [z]
    rw [Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log two_pos]
    have hper : Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
      simpa [mul_assoc] using Complex.exp_int_mul_two_pi_mul_I k
    rw [hper]
    norm_num
  have hcont : ContinuousAt h z := Complex.continuous_exp.continuousAt.sub continuousAt_const
  have htend : Tendsto h (𝓝[≠] z) (𝓝 0) := by
    simpa [h, hexp_z] using hcont.continuousWithinAt.tendsto
  have hpos_ord : 0 < meromorphicOrderAt h z :=
    (tendsto_zero_iff_meromorphicOrderAt_pos (hh_mero z (mem_univ z))).mp htend
  have hntop : meromorphicOrderAt h z ≠ ⊤ :=
    meromorphicOrderAt_sub_const_ne_top meromorphic_exp not_exists_const_exp (1 / 2) z
  lift meromorphicOrderAt h z to ℤ using hntop with m hm
  have hm_pos : 0 < m := WithTop.coe_pos.mp (hm ▸ hpos_ord)
  change 0 < max (MeromorphicOn.divisor h Set.univ z) 0
  rw [hh_mero.divisor_apply (mem_univ z), ← hm, WithTop.untop₀_coe]
  omega

/-- `harmonicWitnessG` has infinitely many genuine poles in `ℂ` (specifically along
`-Real.log 2 + 2 π i k` for `k : ℤ`). -/
theorem infinite_poles_harmonicWitnessG :
    {z : ℂ | 0 < valueDivisor harmonicWitnessG ⊤ z}.Infinite := by
  refine (Set.infinite_range_of_injective
    (f := fun k : ℤ ↦ -(Real.log 2 : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) ?_).mono ?_
  · intro k₁ k₂ hk
    exact_mod_cast mul_right_cancel₀ two_pi_I_ne_zero (add_left_cancel hk)
  · rintro _ ⟨k, rfl⟩
    exact pole_harmonicWitnessG_seq k

/-- `Complex.exp` and `harmonicWitnessG` share `1` counting multiplicities (`SharesCM`). -/
theorem sharesCM_exp_harmonicWitnessG :
    SharesCM Complex.exp harmonicWitnessG 1 := by
  rw [sharesCM_def]
  have hdiv := valueDivisor_coe_of_moebius_sub_ne_zero (w := 1)
    meromorphic_exp not_exists_const_exp
    (A := 1) (B := 0) (C := 2) (D := -1) (by norm_num) (by norm_num) harmonicWitnessG_moebius
  have hval : (-(0 - (-1 : ℂ) * 1) / (1 - 2 * 1) : ℂ) = 1 := by norm_num
  rw [hval] at hdiv
  exact hdiv.symm

/-- `Complex.exp` and `harmonicWitnessG` share `(1, 2)`. -/
theorem sharesWithWeight_exp_harmonicWitnessG_two :
    SharesWithWeight Complex.exp harmonicWitnessG 1 2 :=
  sharesCM_exp_harmonicWitnessG.sharesWithWeight 2

/-- `Complex.exp` and `harmonicWitnessG` do not agree on `Filter.codiscrete ℂ`. -/
theorem not_eventuallyEq_exp_harmonicWitnessG :
    ¬ (Complex.exp =ᶠ[Filter.codiscrete ℂ] harmonicWitnessG) := by
  intro hfg
  let z₀ : ℂ := -(Real.log 2 : ℂ) + (0 : ℤ) * (2 * (Real.pi : ℂ) * Complex.I)
  have hpole : 0 < valueDivisor harmonicWitnessG ⊤ z₀ := pole_harmonicWitnessG_seq 0
  have hent : valueDivisor Complex.exp ⊤ z₀ = 0 := by
    rw [valueDivisor_top]
    change max (-(MeromorphicOn.divisor Complex.exp Set.univ z₀)) 0 = 0
    rw [meromorphic_exp.meromorphicOn.divisor_apply (mem_univ z₀)]
    have hnn : 0 ≤ meromorphicOrderAt Complex.exp z₀ :=
      (analyticAt_exp z₀).meromorphicOrderAt_nonneg
    cases ho : meromorphicOrderAt Complex.exp z₀ with
    | top => simp
    | coe n =>
      rw [ho] at hnn
      have hn : 0 ≤ n := WithTop.coe_nonneg.mp hnn
      simp only [WithTop.untop₀_coe]
      omega
  rw [← valueDivisor_congr_codiscrete hfg ⊤, hent] at hpole
  exact lt_irrefl 0 hpole

/-- `auxH Complex.exp harmonicWitnessG` vanishes on `Filter.codiscrete ℂ`. -/
theorem auxH_exp_harmonicWitnessG_eventuallyEq_zero :
    auxH Complex.exp harmonicWitnessG =ᶠ[Filter.codiscrete ℂ] 0 := by
  have hsymm := auxH_eventuallyEq_zero_of_moebius_fixing_one
    meromorphic_exp not_exists_const_exp
    (A := 1) (B := 0) (C := 2) (D := -1) (by norm_num) (by norm_num) harmonicWitnessG_moebius
  exact hsymm.mono fun z hz ↦ by
    change auxH harmonicWitnessG Complex.exp z = 0 at hz
    rw [auxH_symm] at hz
    exact neg_eq_zero.mp hz

/-- On a codiscrete subset of `ℂ` where `2 * Complex.exp z - 1 ≠ 0` and `harmonicWitnessG z ≠ 0`,
`1 / Complex.exp z + 1 / harmonicWitnessG z = 2`. -/
theorem inv_add_inv_exp_harmonicWitnessG_codiscrete :
    ∀ᶠ z : ℂ in Filter.codiscrete ℂ,
      2 * Complex.exp z - 1 ≠ 0 ∧ harmonicWitnessG z ≠ 0 ∧
        1 / Complex.exp z + 1 / harmonicWitnessG z = 2 := by
  filter_upwards [eventually_ne_const_codiscrete meromorphic_exp not_exists_const_exp (1 / 2)]
    with z hz
  have hden : 2 * Complex.exp z - 1 ≠ 0 := by
    intro h0; exact hz (by linear_combination (1 / 2 : ℂ) * h0)
  have he : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
  have hg_ne : harmonicWitnessG z ≠ 0 := div_ne_zero he hden
  refine ⟨hden, hg_ne, ?_⟩
  rw [harmonicWitnessG_apply]
  field_simp [he, hden]
  ring

/-- Transcendental meromorphic witness pair `(Complex.exp, harmonicWitnessG)` with infinitely many
poles realizing the harmonic-mean branch `1 / f + 1 / g = 2` at `a = 1 / 2, b = 2`. -/
theorem witness_harmonic_mean_branch :
    let a : ℂ := 1 / 2
    let b : ℂ := 2
    a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧ b ≠ a ∧
      Meromorphic Complex.exp ∧
      (¬ ∃ c : ℂ, Complex.exp =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c) ∧
      Meromorphic harmonicWitnessG ∧
      (¬ ∃ c : ℂ, harmonicWitnessG =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c) ∧
      {z : ℂ | 0 < valueDivisor harmonicWitnessG ⊤ z}.Infinite ∧
      SharesWithWeight Complex.exp harmonicWitnessG 1 2 ∧
      ¬ (Complex.exp =ᶠ[Filter.codiscrete ℂ] harmonicWitnessG) ∧
      auxH Complex.exp harmonicWitnessG =ᶠ[Filter.codiscrete ℂ] 0 ∧
      ((fun z ↦ 1 / Complex.exp z + 1 / harmonicWitnessG z) =ᶠ[Filter.codiscrete ℂ] fun _ ↦ 2) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    meromorphic_exp, not_exists_const_exp,
    meromorphic_harmonicWitnessG, not_exists_const_harmonicWitnessG,
    infinite_poles_harmonicWitnessG, sharesWithWeight_exp_harmonicWitnessG_two,
    not_eventuallyEq_exp_harmonicWitnessG, auxH_exp_harmonicWitnessG_eventuallyEq_zero,
    inv_add_inv_exp_harmonicWitnessG_codiscrete.mono fun _ hz ↦ hz.2.2⟩

/-- Transcendental entire partner `z ↦ -2 * Complex.exp z + 3` realizing the linear-combination
branch `f / a + g / b = 1` with `g = Complex.exp` at `a = 3, b = 3 / 2`. -/
noncomputable def linearWitnessF (z : ℂ) : ℂ :=
  -2 * Complex.exp z + 3

theorem linearWitnessF_def : linearWitnessF = fun z : ℂ ↦ -2 * Complex.exp z + 3 := by rfl

@[simp, grind =]
theorem linearWitnessF_apply (z : ℂ) : linearWitnessF z = -2 * Complex.exp z + 3 := by rfl

private lemma linearWitnessF_moebius :
    linearWitnessF =ᶠ[Filter.codiscrete ℂ]
      fun z ↦ (-2 * Complex.exp z + 3) / (0 * Complex.exp z + 1) :=
  Eventually.of_forall fun z ↦ by simp [linearWitnessF_apply]

/-- `linearWitnessF` is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_linearWitnessF : Meromorphic linearWitnessF :=
  meromorphic_of_moebius meromorphic_exp linearWitnessF_moebius

/-- `linearWitnessF` is not codiscretely constant on `ℂ`. -/
theorem not_exists_const_linearWitnessF :
    ¬ ∃ c : ℂ, linearWitnessF =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c :=
  not_exists_const_of_moebius meromorphic_exp not_exists_const_exp (by norm_num)
    linearWitnessF_moebius

/-- Nevanlinna transcendence of `linearWitnessF`. -/
theorem tendsto_log_div_characteristic_linearWitnessF :
    Tendsto (fun r : ℝ ↦ Real.log r / ValueDistribution.characteristic linearWitnessF ⊤ r)
      Filter.atTop (𝓝 0) := by
  have hte : Complex.IsTranscendentalEntire linearWitnessF := by
    convert Complex.isTranscendentalEntire_const_mul_exp_add
      (a := (-2 : ℂ)) (b := (1 : ℂ)) (c := (3 : ℂ)) (by norm_num) one_ne_zero using 1
    ext z; simp [linearWitnessF]
  exact hte.isTranscendental.2.2

/-- `linearWitnessF` and `Complex.exp` share `1` counting multiplicities (`SharesCM`). -/
theorem sharesCM_linearWitnessF_exp :
    SharesCM linearWitnessF Complex.exp 1 := by
  rw [sharesCM_def]
  have hdiv := valueDivisor_coe_of_moebius_sub_ne_zero (w := 1)
    meromorphic_exp not_exists_const_exp
    (A := -2) (B := 3) (C := 0) (D := 1) (by norm_num) (by norm_num) linearWitnessF_moebius
  have hval : (-(3 - (1 : ℂ) * 1) / (-2 - 0 * 1) : ℂ) = 1 := by norm_num
  rw [hval] at hdiv
  exact hdiv

/-- `linearWitnessF` and `Complex.exp` share `(1, 2)`. -/
theorem sharesWithWeight_linearWitnessF_exp_two :
    SharesWithWeight linearWitnessF Complex.exp 1 2 :=
  sharesCM_linearWitnessF_exp.sharesWithWeight 2

/-- `linearWitnessF` and `Complex.exp` do not agree on `Filter.codiscrete ℂ`. -/
theorem not_eventuallyEq_linearWitnessF_exp :
    ¬ (linearWitnessF =ᶠ[Filter.codiscrete ℂ] Complex.exp) := by
  refine not_eventuallyEq_codiscrete_of_continuous_of_ne
    ((Complex.continuous_exp.const_mul (-2)).add continuous_const)
    Complex.continuous_exp (z := 1) fun h ↦ ?_
  rw [linearWitnessF_apply] at h
  exact exp_one_ne_one (by linear_combination -(1 / 3 : ℂ) * h)

/-- `auxH linearWitnessF Complex.exp` vanishes on `Filter.codiscrete ℂ`. -/
theorem auxH_linearWitnessF_exp_eventuallyEq_zero :
    auxH linearWitnessF Complex.exp =ᶠ[Filter.codiscrete ℂ] 0 :=
  auxH_eventuallyEq_zero_of_moebius_fixing_one meromorphic_exp not_exists_const_exp
    (A := -2) (B := 3) (C := 0) (D := 1) (by norm_num) (by norm_num) linearWitnessF_moebius

/-- `linearWitnessF z / 3 + Complex.exp z / (3 / 2) = 1` everywhere on `ℂ`. -/
theorem div_add_div_linearWitnessF_exp (z : ℂ) :
    linearWitnessF z / 3 + Complex.exp z / (3 / 2) = 1 := by
  rw [linearWitnessF_apply]
  ring

/-- Transcendental entire witness pair `(linearWitnessF, Complex.exp)` realizing the
linear-combination uniqueness branch `f / a + g / b = 1` at `a = 3, b = 3 / 2`. -/
theorem witness_linear_combination_branch :
    let a : ℂ := 3
    let b : ℂ := 3 / 2
    a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧ b ≠ a ∧
      Meromorphic linearWitnessF ∧
      (¬ ∃ c : ℂ, linearWitnessF =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c) ∧
      Meromorphic Complex.exp ∧
      (¬ ∃ c : ℂ, Complex.exp =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c) ∧
      SharesWithWeight linearWitnessF Complex.exp 1 2 ∧
      ¬ (linearWitnessF =ᶠ[Filter.codiscrete ℂ] Complex.exp) ∧
      auxH linearWitnessF Complex.exp =ᶠ[Filter.codiscrete ℂ] 0 ∧
      ∀ z : ℂ, linearWitnessF z / a + Complex.exp z / b = 1 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    meromorphic_linearWitnessF, not_exists_const_linearWitnessF,
    meromorphic_exp, not_exists_const_exp,
    sharesWithWeight_linearWitnessF_exp_two, not_eventuallyEq_linearWitnessF_exp,
    auxH_linearWitnessF_exp_eventuallyEq_zero, div_add_div_linearWitnessF_exp⟩

end Papers.arxiv_2403_17033
