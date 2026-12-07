module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michail Fasoulakis, Konstantinos Varsos,
   Apostolos Traganitis, "Revisit the Arimoto-Blahut algorithm: New Analysis with
   Approximation", arXiv:2407.06013 (v6), https://arxiv.org/abs/2407.06013v6. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06013.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Compiled-Source Discrepancy Counterexamples

Genuine counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
refuting three false mathematical claims in `main.tex` under all
standing assumptions of the paper:

1. **`erratum1_interior_intersection_without_ball`** (`main.tex:360`): the paper claims that any
   convex set `S` (in particular `optimalInputSet W`) intersecting `interiorSimplex X` contains an
   $\ell_1$-ball `simplexBall x₀ ρ` of strictly positive radius `ρ > 0`. On
   `binarySymmetricChannel (1 / 4)`, `optimalInputSet W` is convex and intersects
   `interiorSimplex Bool` at `PMF.uniformFintype Bool`, yet equals `{PMF.uniformFintype Bool}` and
   contains no `simplexBall x₀ ρ` for any `ρ > 0`.
2. **`erratum2_xi_always_zero` and `erratum2_corollary1_zero_kl_not_optimal`**
   (`main.tex:369-441`): whenever `simplexBall p_star ρ ⊆ optimalInputSet W` for `0 ≤ ρ`, output
   uniqueness forces `channelOutputPMF p W = channelOutputPMF p_star W` on the entire ball, so
   `ξ = max_{p ∈ B(p*, ρ)} D_KL(p* W ‖ p W) = 0`, contradicting `ξ > 0` (`main.tex:396`) and
   vacating `D_KL(q* ‖ q) < ξ` in `corollary 1`. Moreover, on the `Option Bool → PMF Bool` channel
   sending `none ↦ uniform` and `some b ↦ pure b`, `D_KL(p* W ‖ p W) = 0` holds both at
   `p = PMF.pure none` (with `abError W p = Real.log 2 > 0` and `arimotoBlahutStep W p = p`) and
   at a full-support distribution `p_mix ∈ interiorSimplex (Option Bool)` (with
   `abError W p_mix = Real.log (4 / 3) > 0`), while `p, p_mix ∉ optimalInputSet W`.
3. **`erratum3_cor3_cor4_fail_without_uniqueness`** (`main.tex:449-458`): `Corollary:3` and
   `Corollary:4` omit the hypothesis that `p_star ∈ optimalInputSet W` is the unique optimal
   solution (or the limit of `p^t`). On the constant binary channel `fun _ ↦ PMF.pure false` with
   `p_star = PMF.pure false` and `p₀ = PMF.uniformFintype Bool`, every iterate satisfies
   `arimotoBlahutSeq W p₀ t = p₀`, leaving `D_KL(p* ‖ p^t) = Real.log 2 > 1 / 2`,
   `pmfL1Dist (p^t) p* = 1 > 1 / 2`, and `pmfRNormDist r (p^t) p* ≥ 1 / 2` (`r ≥ 1`) for all `t`.

## Source correspondence

In `main.tex`:
- Section 4 (`main.tex:360`): `erratum1_interior_intersection_without_ball`.
- Lemma `lemma:boundary`, Corollary `corollary 1`, and proof of Theorem
  `thm: converge to exact solution in the interior` (`main.tex:369-441`):
  `erratum2_xi_always_zero`, `erratum2_corollary1_zero_kl_not_optimal`,
  `erratum2_full_support_zero_kl_not_optimal`.
- Corollaries `Corollary:3` and `Corollary:4` (`main.tex:449-458`):
  `erratum3_cor3_cor4_fail_without_uniqueness`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory ProbabilityTheory Set

namespace Papers.arxiv_2407_06013

section Helpers

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : -(1 / 2 : ℝ) + 1 < Real.exp (-(1 / 2 : ℝ)) := Real.add_one_lt_exp (by norm_num)
  rw [Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have hmul : Real.exp (1 / 2) * (1 / 2 : ℝ) < Real.exp (1 / 2) * (Real.exp (1 / 2))⁻¹ :=
    mul_lt_mul_of_pos_left (by linarith) hexp_pos
  rw [mul_inv_cancel₀ hexp_pos.ne'] at hmul
  exact (Real.lt_log_iff_exp_lt (by norm_num)).2 (by linarith)

private lemma mix_toReal_apply {α : Type*} {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF α)
    (x : α) : (p.mix hab q x).toReal = (a : ℝ) * (p x).toReal + (b : ℝ) * (q x).toReal := by
  rw [PMF.mix_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p.apply_ne_top x))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (q.apply_ne_top x)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

private lemma uniformFintype_bool_toReal (b : Bool) :
    (PMF.uniformFintype Bool b).toReal = 1 / 2 := by
  rw [PMF.uniformFintype_apply, Fintype.card_bool, ENNReal.toReal_inv]
  norm_num

private lemma pmfShannonEntropyReal_uniform_bool :
    pmfShannonEntropyReal (PMF.uniformFintype Bool) = Real.log 2 := by
  simpa [Fintype.card_bool] using
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl

private lemma optionBool_opt_apply_none :
    ((PMF.uniformFintype Bool).map some) none = 0 := by
  rw [PMF.map_apply]
  exact tsum_eq_zero_iff.mpr fun b ↦ by simp

private lemma optionBool_opt_apply_some (b : Bool) :
    ((PMF.uniformFintype Bool).map some) (some b) = (2 : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply, tsum_eq_single b]
  · simp [Fintype.card_bool]
  · intro b' hb'
    simp [hb'.symm]

private lemma optionBool_output_opt (W : DiscreteChannel (Option Bool) Bool)
    (hW_some : ∀ b : Bool, W (some b) = PMF.pure b) :
    channelOutputPMF ((PMF.uniformFintype Bool).map some) W = PMF.uniformFintype Bool := by
  ext y
  rw [channelOutputPMF_apply_fintype, Fintype.sum_option, optionBool_opt_apply_none,
    zero_mul, zero_add]
  simp_rw [optionBool_opt_apply_some, hW_some]
  cases y <;> simp [Fintype.card_bool]

private lemma optionBool_opt_mem_optimalInputSet (W : DiscreteChannel (Option Bool) Bool)
    (hW_some : ∀ b : Bool, W (some b) = PMF.pure b) :
    ((PMF.uniformFintype Bool).map some) ∈ optimalInputSet W ∧
      infoCapacityNat W = Real.log 2 := by
  set p_star : PMF (Option Bool) := (PMF.uniformFintype Bool).map some
  have hout : channelOutputPMF p_star W = PMF.uniformFintype Bool :=
    optionBool_output_opt W hW_some
  have hmi : channelMutualInfoNat p_star W = Real.log 2 := by
    rw [channelMutualInfoNat_eq_sub, hout, pmfShannonEntropyReal_uniform_bool,
      Fintype.sum_option, optionBool_opt_apply_none]
    simp only [ENNReal.toReal_zero, zero_mul, zero_add]
    have hcond : ∑ b : Bool, (p_star (some b)).toReal * pmfShannonEntropyReal (W (some b)) =
        0 := Finset.sum_eq_zero fun b _ ↦ by simp [hW_some b]
    rw [hcond, sub_zero]
  have hcap_le : infoCapacityNat W ≤ Real.log 2 := by
    simpa [Fintype.card_bool] using infoCapacityNat_le_log_card_right W
  have hcap_ge : Real.log 2 ≤ infoCapacityNat W :=
    hmi ▸ channelMutualInfoNat_le_infoCapacityNat p_star W
  have hcap : infoCapacityNat W = Real.log 2 := le_antisymm hcap_le hcap_ge
  exact ⟨mem_optimalInputSet_iff_nat.2 (hmi.trans hcap.symm), hcap⟩

end Helpers

/-! ### Erratum 1: Convex set meeting simplex interior need not contain a simplex ball -/

/-- Counterexample to the interior-ball claim in the capacity-achieving optimality section: on
`binarySymmetricChannel (1 / 4)`, `optimalInputSet W` is convex and meets `interiorSimplex Bool`
at `PMF.uniformFintype Bool`, yet equals `{PMF.uniformFintype Bool}` and contains no
`simplexBall x₀ ρ` with `0 < ρ`. -/
theorem erratum1_interior_intersection_without_ball :
    let W : DiscreteChannel Bool Bool :=
      binarySymmetricChannel (1 / 4 : ℝ) (by norm_num) (by norm_num)
    (∀ p₁ ∈ optimalInputSet W, ∀ p₂ ∈ optimalInputSet W,
      ∀ {a b : ℝ≥0} (hab : a + b = 1), p₁.mix hab p₂ ∈ optimalInputSet W) ∧
      (optimalInputSet W ∩ interiorSimplex Bool).Nonempty ∧
      optimalInputSet W = {PMF.uniformFintype Bool} ∧
      ∀ x₀ ∈ optimalInputSet W, ∀ ρ : ℝ, 0 < ρ → ¬ (simplexBall x₀ ρ ⊆ optimalInputSet W) := by
  intro W
  let u : PMF Bool := PMF.uniformFintype Bool
  have hu_opt : u ∈ optimalInputSet W :=
    uniformFintype_mem_optimalInputSet_binarySymmetricChannel
      (1 / 4 : ℝ) (by norm_num) (by norm_num)
  have hu_int : u ∈ interiorSimplex Bool := uniformFintype_mem_interiorSimplex
  have huniq : optimalInputSet W = {u} := by
    ext p
    rw [Set.mem_singleton_iff]
    refine ⟨fun hp ↦ ?_, fun hp ↦ hp ▸ hu_opt⟩
    have hmi : channelMutualInfo p W = 1 - Real.qaryEntropyBase 2 (1 / 4 : ℝ) := by
      rw [mem_optimalInputSet_iff.1 hp, infoCapacity_binarySymmetricChannel]
    have hcond : ∑ x : Bool, (p x).toReal * pmfShannonEntropyReal (W x) =
        Real.log 2 * Real.qaryEntropyBase 2 (1 / 4 : ℝ) := by
      simp_rw [W, pmfShannonEntropyReal_binarySymmetricChannel_apply, ← Finset.sum_mul,
        p.sum_toReal_eq_one, one_mul]
    have hent : pmfShannonEntropyReal (channelOutputPMF p W) = Real.log 2 := by
      have hdef := channelMutualInfo_def p W
      rw [hmi, hcond] at hdef
      have hmul := congrArg (fun t ↦ t * Real.log 2) hdef
      rw [div_mul_cancel₀ _ log_two_pos.ne'] at hmul
      linarith
    have hout : channelOutputPMF p W = u :=
      (pmfShannonEntropyReal_eq_log_card_iff (channelOutputPMF p W)).1
        (by simpa [Fintype.card_bool] using hent)
    have hfalse : (p true).toReal * (1 / 4 : ℝ) + (p false).toReal * (3 / 4 : ℝ) = 1 / 2 := by
      have h1 := congrArg (fun q : PMF Bool ↦ (q false).toReal) hout
      rw [toReal_channelOutputPMF_apply, Fintype.sum_bool, uniformFintype_bool_toReal] at h1
      simp only [W, toReal_binarySymmetricChannel_apply] at h1
      norm_num at h1
      exact h1
    have hsum : (p true).toReal + (p false).toReal = 1 := by
      simpa [Fintype.sum_bool] using p.sum_toReal_eq_one
    have hp_false : (p false).toReal = 1 / 2 := by linarith
    have hp_true : (p true).toReal = 1 / 2 := by linarith
    ext b
    rw [← ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top b) (u.apply_ne_top b),
      uniformFintype_bool_toReal]
    cases b <;> assumption
  refine ⟨fun _ hp₁ _ hp₂ _ _ hab ↦ mix_mem_optimalInputSet hab hp₁ hp₂,
    ⟨u, hu_opt, hu_int⟩, huniq, ?_⟩
  intro x₀ hx₀ ρ hρ hsub
  have hx₀_eq : x₀ = u := by simpa [huniq] using hx₀
  subst hx₀_eq
  let b_real : ℝ := min (1 / 2 : ℝ) (ρ / 2)
  have hb_pos : 0 < b_real := lt_min (by norm_num) (half_pos hρ)
  have hb_le_half : b_real ≤ 1 / 2 := min_le_left _ _
  have hb_le_rho : b_real ≤ ρ / 2 := min_le_right _ _
  let b : ℝ≥0 := ⟨b_real, hb_pos.le⟩
  let a : ℝ≥0 := ⟨1 - b_real, by linarith⟩
  have hab : a + b = 1 := by
    apply Subtype.ext
    change (1 - b_real) + b_real = 1
    ring
  let q : PMF Bool := u.mix hab (PMF.pure false)
  have hq_false : (q false).toReal = 1 / 2 + b_real / 2 := by
    rw [mix_toReal_apply, uniformFintype_bool_toReal, PMF.pure_apply]
    simp only [↓reduceIte, ENNReal.toReal_one, mul_one]
    change (1 - b_real) * (1 / 2) + b_real = 1 / 2 + b_real / 2
    ring
  have hq_true : (q true).toReal = 1 / 2 - b_real / 2 := by
    rw [mix_toReal_apply, uniformFintype_bool_toReal, PMF.pure_apply]
    simp only [Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, mul_zero, add_zero]
    change (1 - b_real) * (1 / 2) = 1 / 2 - b_real / 2
    ring
  have hq_ball : q ∈ simplexBall u ρ := by
    rw [mem_simplexBall_iff, pmfL1Dist_def, Fintype.sum_bool,
      uniformFintype_bool_toReal true, uniformFintype_bool_toReal false, hq_true, hq_false]
    have h1 : |1 / 2 - (1 / 2 - b_real / 2)| = b_real / 2 := by
      rw [show (1 / 2 : ℝ) - (1 / 2 - b_real / 2) = b_real / 2 by ring,
        abs_of_pos (half_pos hb_pos)]
    have h2 : |1 / 2 - (1 / 2 + b_real / 2)| = b_real / 2 := by
      rw [show (1 / 2 : ℝ) - (1 / 2 + b_real / 2) = -(b_real / 2) by ring, abs_neg,
        abs_of_pos (half_pos hb_pos)]
    rw [h1, h2]
    linarith
  have hq_mem : q ∈ optimalInputSet W := hsub hq_ball
  have hq_eq : q = u := by simpa [huniq] using hq_mem
  have hcontr := congrArg (fun r : PMF Bool ↦ (r false).toReal) hq_eq
  rw [hq_false, uniformFintype_bool_toReal] at hcontr
  linarith

/-! ### Erratum 2: Output uniqueness forces `ξ = 0`, and `D_KL(q* ‖ p W) = 0` fails optimality -/

/-- Whenever `simplexBall p_star ρ ⊆ optimalInputSet W` with `0 ≤ ρ` and
`p_star ∈ optimalInputSet W`, every `p ∈ simplexBall p_star ρ` induces the same output
distribution `channelOutputPMF p_star W`, so the maximum output KL divergence `ξ` on the ball
is identically `0` (refuting the strict positivity `ξ > 0` assumed in the convergence proof). -/
theorem erratum2_xi_always_zero {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hball : simplexBall p_star ρ ⊆ optimalInputSet W) :
    (∀ p ∈ simplexBall p_star ρ,
      channelOutputPMF p W = channelOutputPMF p_star W ∧
        discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
          (fun y ↦ (channelOutputPMF p W y).toReal) = 0) ∧
      IsGreatest
        ((fun p ↦ discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
          (fun y ↦ (channelOutputPMF p W y).toReal)) '' simplexBall p_star ρ) 0 := by
  have hpoint : ∀ p ∈ simplexBall p_star ρ,
      channelOutputPMF p W = channelOutputPMF p_star W ∧
        discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
          (fun y ↦ (channelOutputPMF p W y).toReal) = 0 := fun p hp ↦ by
    have hout : channelOutputPMF p W = channelOutputPMF p_star W :=
      channelOutputPMF_eq_of_mem_optimalInputSet (hball hp) hp_opt
    refine ⟨hout, ?_⟩
    rw [hout, discreteKLDiv_self]
  refine ⟨hpoint, ?_⟩
  refine ⟨⟨p_star, self_mem_simplexBall p_star hρ,
    (hpoint p_star (self_mem_simplexBall p_star hρ)).2⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (hpoint p hp).2.le

/-- Counterexample refuting the output-KL optimality corollary: on `Option Bool → PMF Bool`
sending `none` to `PMF.uniformFintype Bool` and `some b` to `PMF.pure b`, the optimal distribution
`p_star` supported on `some` achieves capacity `Real.log 2`, while `p = PMF.pure none` satisfies
`channelOutputPMF p W = channelOutputPMF p_star W` and `D_KL(p* W ‖ p W) = 0`, yet
`channelMutualInfoNat p W = 0 < Real.log 2 = infoCapacityNat W`, `arimotoBlahutStep W p = p`,
`abError W p = Real.log 2 > 0`, and `p ∉ optimalInputSet W`. -/
theorem erratum2_corollary1_zero_kl_not_optimal :
    let W : DiscreteChannel (Option Bool) Bool := fun x ↦ match x with
      | none => PMF.uniformFintype Bool
      | some b => PMF.pure b
    let p_star : PMF (Option Bool) := (PMF.uniformFintype Bool).map some
    let p : PMF (Option Bool) := PMF.pure none
    p_star ∈ optimalInputSet W ∧
      channelOutputPMF p_star W = PMF.uniformFintype Bool ∧
      infoCapacityNat W = Real.log 2 ∧
      channelOutputPMF p W = channelOutputPMF p_star W ∧
      discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
        (fun y ↦ (channelOutputPMF p W y).toReal) = 0 ∧
      channelMutualInfoNat p W = 0 ∧
      arimotoBlahutStep W p = p ∧
      abError W p = Real.log 2 ∧
      0 < abError W p ∧
      p ∉ optimalInputSet W := by
  intro W p_star p
  have hW_none : W none = PMF.uniformFintype Bool := rfl
  have hW_some : ∀ b : Bool, W (some b) = PMF.pure b := fun _ ↦ rfl
  obtain ⟨hopt_star, hcap⟩ := optionBool_opt_mem_optimalInputSet W hW_some
  have hout_star : channelOutputPMF p_star W = PMF.uniformFintype Bool :=
    optionBool_output_opt W hW_some
  have hout_p : channelOutputPMF p W = PMF.uniformFintype Bool := by
    rw [channelOutputPMF_pure, hW_none]
  have hout_eq : channelOutputPMF p W = channelOutputPMF p_star W :=
    hout_p.trans hout_star.symm
  have hkl : discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
      (fun y ↦ (channelOutputPMF p W y).toReal) = 0 := by
    rw [hout_eq, discreteKLDiv_self]
  have hmi_p : channelMutualInfoNat p W = 0 := by
    rw [channelMutualInfoNat_def, channelMutualInfo_pure, mul_zero]
  have hw_none : arimotoBlahutWeight W p none = 1 := by
    rw [arimotoBlahutWeight_def, hout_p, hW_none, discreteKLDiv_self, Real.exp_zero, mul_one]
    simp [p, PMF.pure_apply]
  have hw_some : ∀ b : Bool, arimotoBlahutWeight W p (some b) = 0 := fun b ↦
    arimotoBlahutWeight_eq_zero_of_apply_eq_zero (by simp [p, PMF.pure_apply])
  have hZ : ∑ x : Option Bool, arimotoBlahutWeight W p x = 1 := by
    rw [Fintype.sum_option, hw_none, Fintype.sum_bool, hw_some true, hw_some false]
    ring
  have hstep : arimotoBlahutStep W p = p := by
    ext x
    rw [arimotoBlahutStep_apply, hZ, div_one]
    cases x with
    | none => rw [hw_none]; simp [p, PMF.pure_apply]
    | some b => rw [hw_some b]; simp [p, PMF.pure_apply]
  have herr : abError W p = Real.log 2 := by
    rw [abError_def, arimotoBlahutGap_def, ← infoCapacityNat_def, hcap,
      arimotoBlahutAuxCap_def, hZ, Real.log_one, sub_zero]
  have hnot_opt : p ∉ optimalInputSet W := by
    intro hopt
    rw [mem_optimalInputSet_iff_nat, hmi_p, hcap] at hopt
    exact log_two_pos.ne hopt
  refine ⟨hopt_star, hout_star, hcap, hout_eq, hkl, hmi_p, hstep, herr,
    herr.symm ▸ log_two_pos, hnot_opt⟩

/-- Full-support variant of the output-KL counterexample on the same `Option Bool → PMF Bool`
channel: the midpoint mixture `p_mix` of `PMF.pure none` and `p_star` lies in
`interiorSimplex (Option Bool)` and achieves `D_KL(p* W ‖ p_mix W) = 0`, yet satisfies
`channelMutualInfoNat p_mix W = Real.log 2 / 2 < Real.log 2`,
`abError W p_mix = Real.log (4 / 3) > 0`, and `p_mix ∉ optimalInputSet W`. -/
theorem erratum2_full_support_zero_kl_not_optimal :
    let W : DiscreteChannel (Option Bool) Bool := fun x ↦ match x with
      | none => PMF.uniformFintype Bool
      | some b => PMF.pure b
    let p_star : PMF (Option Bool) := (PMF.uniformFintype Bool).map some
    ∃ p_mix ∈ interiorSimplex (Option Bool),
      channelOutputPMF p_mix W = channelOutputPMF p_star W ∧
      discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
        (fun y ↦ (channelOutputPMF p_mix W y).toReal) = 0 ∧
      channelMutualInfoNat p_mix W = Real.log 2 / 2 ∧
      abError W p_mix = Real.log (4 / 3) ∧
      0 < abError W p_mix ∧
      p_mix ∉ optimalInputSet W := by
  intro W p_star
  have hW_none : W none = PMF.uniformFintype Bool := rfl
  have hW_some : ∀ b : Bool, W (some b) = PMF.pure b := fun _ ↦ rfl
  obtain ⟨_, hcap⟩ := optionBool_opt_mem_optimalInputSet W hW_some
  have hout_star : channelOutputPMF p_star W = PMF.uniformFintype Bool :=
    optionBool_output_opt W hW_some
  let half : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have half_hab : half + half = 1 := by
    apply Subtype.ext
    change (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1
    norm_num
  let p_mix : PMF (Option Bool) := (PMF.pure none).mix half_hab p_star
  have hp_none : (p_mix none).toReal = 1 / 2 := by
    rw [mix_toReal_apply, PMF.pure_apply, optionBool_opt_apply_none]
    simp only [↓reduceIte, ENNReal.toReal_one, ENNReal.toReal_zero]
    change (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 0 = 1 / 2
    norm_num
  have hp_some : ∀ b : Bool, (p_mix (some b)).toReal = 1 / 4 := fun b ↦ by
    rw [mix_toReal_apply, PMF.pure_apply, optionBool_opt_apply_some]
    simp only [reduceCtorEq, ↓reduceIte, ENNReal.toReal_zero, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    change (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * (2 : ℝ)⁻¹ = 1 / 4
    norm_num
  have hp_int : p_mix ∈ interiorSimplex (Option Bool) := by
    rw [mem_interiorSimplex_iff_pos]
    rintro (none | b)
    · rw [hp_none]; norm_num
    · rw [hp_some b]; norm_num
  have hout_mix_u : channelOutputPMF p_mix W = PMF.uniformFintype Bool := by
    rw [channelOutputPMF_mix_left, channelOutputPMF_pure, hW_none, hout_star]
    ext y
    rw [PMF.mix_apply, ← add_mul]
    have hsum1 : (half : ℝ≥0∞) + (half : ℝ≥0∞) = 1 := by exact_mod_cast half_hab
    rw [hsum1, one_mul]
  have hout_mix : channelOutputPMF p_mix W = channelOutputPMF p_star W :=
    hout_mix_u.trans hout_star.symm
  have hkl : discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
      (fun y ↦ (channelOutputPMF p_mix W y).toReal) = 0 := by
    rw [hout_mix, discreteKLDiv_self]
  have hmi : channelMutualInfoNat p_mix W = Real.log 2 / 2 := by
    rw [channelMutualInfoNat_eq_sub, hout_mix_u, pmfShannonEntropyReal_uniform_bool,
      Fintype.sum_option, hp_none, hW_none, pmfShannonEntropyReal_uniform_bool]
    have hcond_some : ∑ b : Bool, (p_mix (some b)).toReal *
        pmfShannonEntropyReal (W (some b)) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by simp [hW_some b]
    rw [hcond_some, add_zero]
    ring
  have hw_none : arimotoBlahutWeight W p_mix none = 1 / 2 := by
    rw [arimotoBlahutWeight_def, hp_none, hout_mix_u, hW_none, discreteKLDiv_self, Real.exp_zero,
      mul_one]
  have hw_some : ∀ b : Bool, arimotoBlahutWeight W p_mix (some b) = 1 / 2 := fun b ↦ by
    rw [arimotoBlahutWeight_def, hp_some b, hout_mix_u, hW_some b,
      discreteKLDiv_uniformFintype_right, pmfShannonEntropyReal_pure, Fintype.card_bool,
      sub_zero]
    norm_num [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hZ : ∑ x : Option Bool, arimotoBlahutWeight W p_mix x = 3 / 2 := by
    rw [Fintype.sum_option, hw_none, Fintype.sum_bool, hw_some true, hw_some false]
    norm_num
  have herr : abError W p_mix = Real.log (4 / 3) := by
    rw [abError_def, arimotoBlahutGap_def, ← infoCapacityNat_def, hcap,
      arimotoBlahutAuxCap_def, hZ, ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have herr_pos : 0 < abError W p_mix := by
    rw [herr]
    exact Real.log_pos (by norm_num)
  have hnot_opt : p_mix ∉ optimalInputSet W := by
    intro hopt
    rw [mem_optimalInputSet_iff_nat, hmi, hcap] at hopt
    linarith [log_two_pos]
  exact ⟨p_mix, hp_int, hout_mix, hkl, hmi, herr, herr_pos, hnot_opt⟩

/-! ### Erratum 3: Constant channel refutes Corollaries 3 and 4 without uniqueness -/

/-- Counterexample refuting the unqualified KL and norm convergence corollaries when
`optimalInputSet W` is not a singleton: on the constant binary channel
`W := fun _ : Bool ↦ PMF.pure false`, both `p_star = PMF.pure false` and
`p₀ = PMF.uniformFintype Bool` are optimal, `arimotoBlahutSeq W p₀ t = p₀` for all `t`, and the
iterates stay bounded away from `p_star` (`D_KL(p* ‖ p^t) = Real.log 2 > 1 / 2`,
`pmfL1Dist (p^t) p* = 1 > 1 / 2`, and `pmfRNormDist r (p^t) p* ≥ 1 / 2` for all `r ≥ 1`). -/
theorem erratum3_cor3_cor4_fail_without_uniqueness :
    let W : DiscreteChannel Bool Bool := fun _ ↦ PMF.pure false
    let p_star : PMF Bool := PMF.pure false
    let p₀ : PMF Bool := PMF.uniformFintype Bool
    p_star ∈ optimalInputSet W ∧
      p₀ ∈ optimalInputSet W ∧
      p₀ ≠ p_star ∧
      p₀ ∈ interiorSimplex Bool ∧
      (∀ t : ℕ, arimotoBlahutSeq W p₀ t = p₀) ∧
      (1 / 2 : ℝ) < Real.log 2 ∧
      (∀ t : ℕ, discreteKLDiv (fun x ↦ (p_star x).toReal)
        (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) = Real.log 2) ∧
      (∀ t : ℕ, pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star = 1) ∧
      (∀ t r : ℕ, 1 ≤ r → 1 / 2 ≤ pmfRNormDist r (arimotoBlahutSeq W p₀ t) p_star) := by
  intro W p_star p₀
  have hout : ∀ q : PMF Bool, channelOutputPMF q W = PMF.pure false := fun q ↦ by
    rw [channelOutputPMF_def]
    exact q.bind_const (PMF.pure false)
  have hmi : ∀ q : PMF Bool, channelMutualInfo q W = 0 := fun q ↦ by
    rw [channelMutualInfo_def, hout q, pmfShannonEntropyReal_pure]
    have hcond : ∑ x : Bool, (q x).toReal * pmfShannonEntropyReal (W x) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [W]
    rw [hcond, sub_zero, zero_div]
  have hcap : infoCapacity W = 0 := by
    rw [infoCapacity_def]
    refine le_antisymm ?_ (infoCapacity_def W ▸ infoCapacity_nonneg W)
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    exact (hmi q).le
  have hopt_all : ∀ q : PMF Bool, q ∈ optimalInputSet W := fun q ↦ by
    rw [mem_optimalInputSet_iff, hmi q, hcap]
  have hopt_star : p_star ∈ optimalInputSet W := hopt_all p_star
  have hopt_zero : p₀ ∈ optimalInputSet W := hopt_all p₀
  have hne : p₀ ≠ p_star := by
    intro heq
    have h1 := congrArg (fun q : PMF Bool ↦ (q true).toReal) heq
    rw [uniformFintype_bool_toReal] at h1
    simp [p_star, PMF.pure_apply] at h1
  have hseq : ∀ t : ℕ, arimotoBlahutSeq W p₀ t = p₀ := by
    have hstep : arimotoBlahutStep W p₀ = p₀ :=
      arimotoBlahutStep_eq_self_of_mem_optimalInputSet hopt_zero
    intro t
    induction t with
    | zero => exact arimotoBlahutSeq_zero W p₀
    | succ t ih => rw [arimotoBlahutSeq_succ, ih, hstep]
  have hkl : discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p₀ x).toReal) = Real.log 2 := by
    rw [discreteKLDiv_uniformFintype_right p_star, pmfShannonEntropyReal_pure, Fintype.card_bool,
      sub_zero]
    norm_num
  have hl1 : pmfL1Dist p₀ p_star = 1 := by
    rw [pmfL1Dist_def, Fintype.sum_bool, uniformFintype_bool_toReal, uniformFintype_bool_toReal]
    simp [p_star, PMF.pure_apply]
    norm_num
  have hrnorm : ∀ r : ℕ, 1 ≤ r → 1 / 2 ≤ pmfRNormDist r p₀ p_star := fun r hr ↦ by
    have hcard := pmfL1Dist_le_card_mul_pmfRNormDist hr p₀ p_star
    rw [hl1, Fintype.card_bool] at hcard
    norm_num at hcard
    linarith
  refine ⟨hopt_star, hopt_zero, hne, uniformFintype_mem_interiorSimplex, hseq, half_lt_log_two,
    fun t ↦ by rw [hseq t, hkl], fun t ↦ by rw [hseq t, hl1], fun t r hr ↦ by
      rw [hseq t]; exact hrnorm r hr⟩

end Papers.arxiv_2407_06013

end
