module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorios Pavliotis, Renato Spacek, Gabriel
   Stoltz, Urbain Vaes, "Neural network approaches for variance reduction in fluctuation
   formulas", arXiv:2410.00278, https://arxiv.org/abs/2410.00278. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00278.HalfEinsteinBias
public import Papers.arxiv_2410_00278.HalfEinsteinDecomp
public import Papers.arxiv_2410_00278.HalfEinsteinMartingaleVar

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Semigroups.Orbit.Algebra

/-!
# Four-Point Markov Decay and Continuity Estimate for General Lag Weights (Lemma A.1)

This module formalizes the four-point $L^4$-semigroup correlation decay estimate
(`\eqref{eq:estimate_decay}`, `\eqref{eq:decay_estimate_2}`), bilinear triangular Fubini and
$L^2(\mathbf{P})$ membership of `heSingle` for general measurable lag weights with
$(1 - u)|w(u)| \in L^1(0, 1)$, and the sharp repaired continuity estimate of Lemma A.1
(`\label{lemma:regularity_asym_var}`) for `arXiv:2410.00278v1` under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2410.00278v1`), Appendix A (`\label{lemma:regularity_asym_var}`,
  `\eqref{eq:statement}`, `\eqref{eq:rewrite_var_estimator}`, `\eqref{eq:estimate_decay}`,
  `\eqref{eq:decay_estimate_2}`, lines 1950–2086).

## Formalization notes

* In `arXiv:2410.00278v1`, `\eqref{eq:statement}` states $K^{-1}$ scaling for the uncentered
  second moment $\mathbf{E}[|\widehat{\rho}^{\mathrm{HE}}_{K, T}|^2]$ rather than
  $\mathrm{Var}(\widehat{\rho}^{\mathrm{HE}}_{K, T})$ and writes the weight-factor prefactor as
  $2 / \lambda_4$ instead of $4 / \lambda_4^2$. Here `limsup_integral_sq_heSingle_le` proves the
  sharp $K = 1$ second-moment bound with prefactor $4 / \lambda_4^2$, and
  `limsup_variance_heEstimator_le` proves the $K$-replica variance bound. See `README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_00278

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Semigroups
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### 1. Four-point Markov decay estimates -/

section FourPointDecay

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma eLpNorm_four_toReal_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {u : α → ℝ} (hu : MemLp u 4 ν) :
    (eLpNorm u 4 ν).toReal ^ 2 = Real.sqrt (∫ x, (u x) ^ 4 ∂ν) := by
  have hint4 : Integrable (fun x ↦ (u x) ^ 4) ν :=
    (integrable_pow_four_iff_memLp_four hu.aestronglyMeasurable).mpr hu
  have h4 : (eLpNorm u 4 ν).toReal ^ 4 = ∫ x, (u x) ^ 4 ∂ν := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)
      hu.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow]
    have hpow : ((∫⁻ x, ‖u x‖ₑ ^ (4 : ℝ) ∂ν).toReal ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) =
        (∫⁻ x, ‖u x‖ₑ ^ (4 : ℝ) ∂ν).toReal := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]; norm_num
    have hl : ∫⁻ x, ‖u x‖ₑ ^ (4 : ℝ) ∂ν = ∫⁻ x, ENNReal.ofReal ((u x) ^ 4) ∂ν := by
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
        show |u x| ^ (4 : ℝ) = (u x) ^ 4 by
          rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
            show |u x| ^ 4 = (|u x| ^ 2) ^ 2 by ring, sq_abs]; ring]
    rw [hpow, hl, ← integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ by positivity)
      hint4.aestronglyMeasurable]
  rw [← h4, show (eLpNorm u 4 ν).toReal ^ 4 = ((eLpNorm u 4 ν).toReal ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg _)]

omit [IsProbabilityMeasure μ] in
private lemma norm_toLp_mul_le_eLpNorm_four {u v : 𝒳 → ℝ} (hu : MemLp u 4 μ) (hv : MemLp v 4 μ) :
    ‖(memLp_two_mul_of_memLp_four hu hv).toLp (fun x ↦ u x * v x)‖ ≤
      (eLpNorm u 4 μ).toReal * (eLpNorm v 4 μ).toReal := by
  have hmem := memLp_two_mul_of_memLp_four hu hv
  have hnorm : ‖hmem.toLp (fun x ↦ u x * v x)‖ = Real.sqrt (∫ x, (u x * v x) ^ 2 ∂μ) := by
    have hsq : ‖hmem.toLp (fun x ↦ u x * v x)‖ ^ 2 = ∫ x, (u x * v x) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ ?_)
      dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm]
  have hcs := (le_abs_self _).trans
    (abs_integral_mul_le_sqrt_mul_sqrt (memLp_sq_of_memLp_four hu) (memLp_sq_of_memLp_four hv))
  have hmul : ∫ x, (u x * v x) ^ 2 ∂μ ≤
      (eLpNorm u 4 μ).toReal ^ 2 * (eLpNorm v 4 μ).toReal ^ 2 := by
    rw [integral_congr_ae (.of_forall fun _ ↦ mul_pow _ _ 2)]
    refine hcs.trans_eq ?_
    have h4u : ∫ x, ((u x) ^ 2) ^ 2 ∂μ = ∫ x, (u x) ^ 4 ∂μ :=
      integral_congr_ae (.of_forall fun _ ↦ by ring)
    have h4v : ∫ x, ((v x) ^ 2) ^ 2 ∂μ = ∫ x, (v x) ^ 4 ∂μ :=
      integral_congr_ae (.of_forall fun _ ↦ by ring)
    rw [h4u, h4v, eLpNorm_four_toReal_sq hu, eLpNorm_four_toReal_sq hv]
  exact (Real.sqrt_le_sqrt hmul).trans_eq <| by
    rw [← mul_pow, Real.sqrt_sq (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]

omit [IsProbabilityMeasure μ] in
private lemma eLpNorm_toReal_le_of_le_mul {u v : 𝒳 → ℝ} {c : ℝ} (hc : 0 ≤ c) (hv : MemLp v 4 μ)
    (hle : eLpNorm u 4 μ ≤ ENNReal.ofReal c * eLpNorm v 4 μ) :
    (eLpNorm u 4 μ).toReal ≤ c * (eLpNorm v 4 μ).toReal := by
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.eLpNorm_lt_top.ne) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h1

/-- Four-point Markov decay estimate: for $0 \le a \le b \le c \le d$ and
$h_1, h_2, h_3, h_4 \in L^4_0(\mu)$,
$|\mathbf{E}[h_1(X_a) h_2(X_b) h_3(X_c) h_4(X_d)]| \le
L_4^2 \prod_{i=1}^4 \|h_i\|_{L^4(\mu)} e^{-\lambda_4(b-a) - \lambda_4(d-c)}$. -/
theorem abs_integral_four_point_le
    (D : StationaryItoDiffusion μ ℱ W P) {L4 lam4 : ℝ}
    (hdec4 : SemigroupDecayL4 D L4 lam4)
    {a b c d : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {h₁ h₂ h₃ h₄ : 𝒳 → ℝ}
    (hh₁ : MemLpZero h₁ 4 μ) (hh₂ : MemLpZero h₂ 4 μ)
    (hh₃ : MemLpZero h₃ 4 μ) (hh₄ : MemLpZero h₄ 4 μ) :
    |∫ ω, h₁ (D.traj a ω) * h₂ (D.traj b ω) * h₃ (D.traj c ω) * h₄ (D.traj d ω) ∂P| ≤
      L4 ^ 2 * (eLpNorm h₁ 4 μ).toReal * (eLpNorm h₂ 4 μ).toReal *
        (eLpNorm h₃ 4 μ).toReal * (eLpNorm h₄ 4 μ).toReal *
        Real.exp (-lam4 * ((b : ℝ) - (a : ℝ)) - lam4 * ((d : ℝ) - (c : ℝ))) := by
  have := D.isProbabilityMeasure
  let h₁' : 𝒳 → ℝ := (hh₁.to_two.memLp.toLp h₁ : 𝒳 → ℝ)
  let h₂' : 𝒳 → ℝ := (hh₂.to_two.memLp.toLp h₂ : 𝒳 → ℝ)
  let h₃' : 𝒳 → ℝ := (hh₃.to_two.memLp.toLp h₃ : 𝒳 → ℝ)
  let h₄' : 𝒳 → ℝ := (hh₄.to_two.memLp.toLp h₄ : 𝒳 → ℝ)
  have hm₁ : Measurable h₁' := (Lp.stronglyMeasurable _).measurable
  have hm₂ : Measurable h₂' := (Lp.stronglyMeasurable _).measurable
  have hm₃ : Measurable h₃' := (Lp.stronglyMeasurable _).measurable
  have hL4₁ : MemLp h₁' 4 μ := hh₁.memLp.ae_eq hh₁.to_two.memLp.coeFn_toLp.symm
  have hL4₂ : MemLp h₂' 4 μ := hh₂.memLp.ae_eq hh₂.to_two.memLp.coeFn_toLp.symm
  have hL4₃ : MemLp h₃' 4 μ := hh₃.memLp.ae_eq hh₃.to_two.memLp.coeFn_toLp.symm
  have hL4₄ : MemLp h₄' 4 μ := hh₄.memLp.ae_eq hh₄.to_two.memLp.coeFn_toLp.symm
  have hP₁ : MemLp (fun ω ↦ h₁' (D.traj a ω)) 4 P := (D.hasLaw_traj a).memLp_comp hL4₁
  have hP₂ : MemLp (fun ω ↦ h₂' (D.traj b ω)) 4 P := (D.hasLaw_traj b).memLp_comp hL4₂
  have hP₃ : MemLp (fun ω ↦ h₃' (D.traj c ω)) 4 P := (D.hasLaw_traj c).memLp_comp hL4₃
  have hP₄ : MemLp (fun ω ↦ h₄' (D.traj d ω)) 4 P := (D.hasLaw_traj d).memLp_comp hL4₄
  have hstep0 : (∫ ω, h₁ (D.traj a ω) * h₂ (D.traj b ω) * h₃ (D.traj c ω) * h₄ (D.traj d ω) ∂P) =
      ∫ ω, h₁' (D.traj a ω) * h₂' (D.traj b ω) * h₃' (D.traj c ω) * h₄' (D.traj d ω) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [D.ae_eq_traj_of_ae_eq a hh₁.to_two.memLp.coeFn_toLp.symm,
      D.ae_eq_traj_of_ae_eq b hh₂.to_two.memLp.coeFn_toLp.symm,
      D.ae_eq_traj_of_ae_eq c hh₃.to_two.memLp.coeFn_toLp.symm,
      D.ae_eq_traj_of_ae_eq d hh₄.to_two.memLp.coeFn_toLp.symm] with ω h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  let φ₄ : Lp ℝ 2 μ := D.semigroup (d - c) (hh₄.to_two.memLp.toLp h₄)
  obtain ⟨hφ₄_L4, hφ₄_bd⟩ := hdec4.semigroup_bound (d - c) h₄ hh₄
  let ψ₃ : 𝒳 → ℝ := fun x ↦ h₃' x * φ₄ x
  have hψ₃_L2 : MemLp ψ₃ 2 μ := memLp_two_mul_of_memLp_four hL4₃ hφ₄_L4
  have hstep1 : (∫ ω, h₁' (D.traj a ω) * h₂' (D.traj b ω) * h₃' (D.traj c ω) *
        h₄' (D.traj d ω) ∂P) =
      ∫ ω, h₁' (D.traj a ω) * h₂' (D.traj b ω) * ψ₃ (D.traj c ω) ∂P := by
    have hsm_c : StronglyMeasurable[ℱ c]
        (fun ω ↦ h₁' (D.traj a ω) * h₂' (D.traj b ω) * h₃' (D.traj c ω)) :=
      ((((hm₁.comp (D.adapted_traj a)).mono (ℱ.mono (hab.trans hbc)) le_rfl).mul
        ((hm₂.comp (D.adapted_traj b)).mono (ℱ.mono hbc) le_rfl)).mul
        (hm₃.comp (D.adapted_traj c))).stronglyMeasurable
    have hint : Integrable (fun ω ↦ (h₁' (D.traj a ω) * h₂' (D.traj b ω) * h₃' (D.traj c ω)) *
        h₄' (D.traj d ω)) P :=
      ((memLp_two_mul_of_memLp_four hP₁ hP₂).integrable_mul
        (memLp_two_mul_of_memLp_four hP₃ hP₄)).congr (.of_forall fun _ ↦ (mul_assoc _ _ _).symm)
    rw [← integral_condExp (ℱ.le c)]
    have hpull := condExp_mul_of_stronglyMeasurable_left hsm_c hint (hP₄.integrable (by norm_num))
    have hcond4 : P[fun ω ↦ h₄' (D.traj d ω) | ℱ c] =ᵐ[P] fun ω ↦ φ₄ (D.traj c ω) :=
      (condExp_congr_ae (D.ae_eq_traj_of_ae_eq d hh₄.to_two.memLp.coeFn_toLp)).trans
        (D.condExp_traj hcd h₄ hh₄.to_two.memLp)
    refine integral_congr_ae (hpull.trans (hcond4.mono fun ω hω ↦ ?_))
    simp only [Pi.mul_apply, ψ₃]; rw [hω]; ring
  let φ₃ : Lp ℝ 2 μ := D.semigroup (c - b) (hψ₃_L2.toLp ψ₃)
  have hstep2 : (∫ ω, h₁' (D.traj a ω) * h₂' (D.traj b ω) * ψ₃ (D.traj c ω) ∂P) =
      ∫ ω, h₁' (D.traj a ω) * h₂' (D.traj b ω) * φ₃ (D.traj b ω) ∂P := by
    have hsm_b : StronglyMeasurable[ℱ b] (fun ω ↦ h₁' (D.traj a ω) * h₂' (D.traj b ω)) :=
      (((hm₁.comp (D.adapted_traj a)).mono (ℱ.mono hab) le_rfl).mul
        (hm₂.comp (D.adapted_traj b))).stronglyMeasurable
    have hPψ₃ : MemLp (fun ω ↦ ψ₃ (D.traj c ω)) 2 P := (D.hasLaw_traj c).memLp_comp hψ₃_L2
    rw [← integral_condExp (ℱ.le b)]
    have hpull := condExp_mul_of_stronglyMeasurable_left hsm_b
      ((memLp_two_mul_of_memLp_four hP₁ hP₂).integrable_mul hPψ₃) (hPψ₃.integrable one_le_two)
    refine integral_congr_ae (hpull.trans ((D.condExp_traj hbc ψ₃ hψ₃_L2).mono fun ω hω ↦ ?_))
    simp only [Pi.mul_apply, φ₃]; rw [hω]
  let φ₁ : Lp ℝ 2 μ := D.semigroup.hilbertAdjoint (b - a) (hh₁.to_two.memLp.toLp h₁)
  obtain ⟨hφ₁_L4, hφ₁_bd⟩ := hdec4.hilbertAdjoint_bound (b - a) h₁ hh₁
  have hstep3 : (∫ ω, h₁' (D.traj a ω) * h₂' (D.traj b ω) * φ₃ (D.traj b ω) ∂P) =
      ∫ x, φ₁ x * h₂' x * φ₃ x ∂μ := by
    let u : ℕ → 𝒳 → ℝ := fun n x ↦ max (-(n : ℝ)) (min (n : ℝ) (h₂' x))
    have hu_m (n : ℕ) : Measurable (u n) := measurable_const.max (measurable_const.min hm₂)
    have hu_le (n : ℕ) (x : 𝒳) : |u n x| ≤ |h₂' x| := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      simp only [u, abs_le]
      exact ⟨le_max_of_le_right (le_min (by linarith [hn, abs_nonneg (h₂' x)]) (neg_abs_le _)),
        max_le (by linarith [hn, abs_nonneg (h₂' x)]) (min_le_of_right_le (le_abs_self _))⟩
    have hu_bdd (n : ℕ) (x : 𝒳) : |u n x| ≤ (n : ℝ) :=
      abs_le.mpr ⟨le_max_left _ _,
        max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩
    have hu_tend (x : 𝒳) : Tendsto (fun n : ℕ ↦ u n x) atTop (𝓝 (h₂' x)) := by
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |h₂' x|) fun n hn ↦ ?_
      rcases abs_le.mp ((Nat.le_ceil |h₂' x|).trans (Nat.cast_le.mpr hn)) with ⟨h1, h2⟩
      dsimp only [u]; rw [min_eq_right h2, max_eq_right h1]
    have htrunc (n : ℕ) :
        (∫ ω, h₁' (D.traj a ω) * u n (D.traj b ω) * φ₃ (D.traj b ω) ∂P) =
          ∫ x, φ₁ x * u n x * φ₃ x ∂μ := by
      have huφ_L2 : MemLp (fun x ↦ u n x * φ₃ x) 2 μ :=
        ((Lp.memLp φ₃).norm.const_mul (n : ℝ)).mono'
          ((hu_m n).mul (Lp.stronglyMeasurable φ₃).measurable).aestronglyMeasurable
          (.of_forall fun x ↦ by
            simp only [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hu_bdd n x) (abs_nonneg _))
      have hlhs : (∫ ω, h₁' (D.traj a ω) * u n (D.traj b ω) * φ₃ (D.traj b ω) ∂P) =
          ⟪hh₁.to_two.memLp.toLp h₁,
            D.semigroup (b - a) (huφ_L2.toLp (fun x ↦ u n x * φ₃ x))⟫_ℝ := by
        rw [integral_congr_ae (.of_forall fun ω ↦ mul_assoc _ _ _),
          D.integral_traj_mul_eq_inner_semigroup hab (Lp.memLp _) huφ_L2]
        congr 1; exact Lp.ext_iff.mpr ((Lp.memLp (hh₁.to_two.memLp.toLp h₁)).coeFn_toLp)
      rw [hlhs, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContractionSemigroup.hilbertAdjoint_apply, L2.inner_def]
      refine integral_congr_ae (huφ_L2.coeFn_toLp.mono fun x hx ↦ ?_)
      dsimp only; rw [hx, RCLike.inner_apply, conj_trivial]; ring
    have hPφ₃ : MemLp (fun ω ↦ φ₃ (D.traj b ω)) 2 P := (D.hasLaw_traj b).memLp_comp (Lp.memLp φ₃)
    have hta : Measurable (D.traj a) := (D.adapted_traj a).mono (ℱ.le a) le_rfl
    have htb : Measurable (D.traj b) := (D.adapted_traj b).mono (ℱ.le b) le_rfl
    have htend_P : Tendsto
        (fun n : ℕ ↦ ∫ ω, h₁' (D.traj a ω) * u n (D.traj b ω) * φ₃ (D.traj b ω) ∂P)
        atTop (𝓝 (∫ ω, h₁' (D.traj a ω) * h₂' (D.traj b ω) * φ₃ (D.traj b ω) ∂P)) :=
      tendsto_integral_of_dominated_convergence _
        (fun n ↦ (((hm₁.comp hta).mul ((hu_m n).comp htb)).mul
          ((Lp.stronglyMeasurable φ₃).measurable.comp htb)).aestronglyMeasurable)
        ((memLp_two_mul_of_memLp_four hP₁ hP₂).integrable_mul hPφ₃).abs
        (fun n ↦ .of_forall fun ω ↦ by
          dsimp only [Pi.mul_apply]; simp only [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hu_le n _) (abs_nonneg _)) (abs_nonneg _))
        (.of_forall fun ω ↦ (tendsto_const_nhds.mul (hu_tend (D.traj b ω))).mul tendsto_const_nhds)
    have htend_μ : Tendsto (fun n : ℕ ↦ ∫ x, φ₁ x * u n x * φ₃ x ∂μ)
        atTop (𝓝 (∫ x, φ₁ x * h₂' x * φ₃ x ∂μ)) :=
      tendsto_integral_of_dominated_convergence _
        (fun n ↦ ((((Lp.stronglyMeasurable φ₁).measurable.mul (hu_m n)).mul
          (Lp.stronglyMeasurable φ₃).measurable)).aestronglyMeasurable)
        ((memLp_two_mul_of_memLp_four hφ₁_L4 hL4₂).integrable_mul (Lp.memLp φ₃)).abs
        (fun n ↦ .of_forall fun x ↦ by
          dsimp only [Pi.mul_apply]; simp only [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hu_le n _) (abs_nonneg _)) (abs_nonneg _))
        (.of_forall fun x ↦ (tendsto_const_nhds.mul (hu_tend x)).mul tendsto_const_nhds)
    exact tendsto_nhds_unique htend_P (htend_μ.congr fun n ↦ (htrunc n).symm)
  let U_mem := memLp_two_mul_of_memLp_four hφ₁_L4 hL4₂
  have hinner : ∫ x, φ₁ x * h₂' x * φ₃ x ∂μ =
      ⟪U_mem.toLp (fun x ↦ φ₁ x * h₂' x), D.semigroup (c - b) (hψ₃_L2.toLp ψ₃)⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae (U_mem.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, RCLike.inner_apply, conj_trivial]; ring
  rw [hstep0, hstep1, hstep2, hstep3, hinner]
  have hcs : |⟪U_mem.toLp (fun x ↦ φ₁ x * h₂' x), D.semigroup (c - b) (hψ₃_L2.toLp ψ₃)⟫_ℝ| ≤
      ‖U_mem.toLp (fun x ↦ φ₁ x * h₂' x)‖ * ‖hψ₃_L2.toLp ψ₃‖ :=
    (abs_real_inner_le_norm _ _).trans <|
      mul_le_mul_of_nonneg_left (D.semigroup.norm_apply_le (c - b) _) (norm_nonneg _)
  have hU_bd : ‖U_mem.toLp (fun x ↦ φ₁ x * h₂' x)‖ ≤
      (L4 * Real.exp (-lam4 * ((b : ℝ) - (a : ℝ))) * (eLpNorm h₁ 4 μ).toReal) *
        (eLpNorm h₂ 4 μ).toReal := by
    have h1 := eLpNorm_toReal_le_of_le_mul (by positivity [hdec4.L4_pos.le]) hh₁.memLp hφ₁_bd
    rw [NNReal.coe_sub hab] at h1
    have h2 : (eLpNorm h₂' 4 μ).toReal = (eLpNorm h₂ 4 μ).toReal :=
      congrArg ENNReal.toReal (eLpNorm_congr_ae hh₂.to_two.memLp.coeFn_toLp)
    exact (norm_toLp_mul_le_eLpNorm_four hφ₁_L4 hL4₂).trans
      (by rw [h2]; exact mul_le_mul_of_nonneg_right h1 ENNReal.toReal_nonneg)
  have hV_bd : ‖hψ₃_L2.toLp ψ₃‖ ≤
      (eLpNorm h₃ 4 μ).toReal *
        (L4 * Real.exp (-lam4 * ((d : ℝ) - (c : ℝ))) * (eLpNorm h₄ 4 μ).toReal) := by
    have h4 := eLpNorm_toReal_le_of_le_mul (by positivity [hdec4.L4_pos.le]) hh₄.memLp hφ₄_bd
    rw [NNReal.coe_sub hcd] at h4
    have h3 : (eLpNorm h₃' 4 μ).toReal = (eLpNorm h₃ 4 μ).toReal :=
      congrArg ENNReal.toReal (eLpNorm_congr_ae hh₃.to_two.memLp.coeFn_toLp)
    exact (norm_toLp_mul_le_eLpNorm_four hL4₃ hφ₄_L4).trans
      (by rw [h3]; exact mul_le_mul_of_nonneg_left h4 ENNReal.toReal_nonneg)
  refine hcs.trans ((mul_le_mul hU_bd hV_bd (norm_nonneg _)
    (by positivity [hdec4.L4_pos.le])).trans_eq ?_)
  rw [show -lam4 * ((b : ℝ) - (a : ℝ)) - lam4 * ((d : ℝ) - (c : ℝ)) =
      (-lam4 * ((b : ℝ) - (a : ℝ))) + (-lam4 * ((d : ℝ) - (c : ℝ))) by ring, Real.exp_add]; ring

/-- Six-ordering four-point Markov decay bound:
for $0 \le s \le t$, $0 \le \varsigma \le \tau$, and $f, g \in L^4_0(\mu)$,
$|\mathbf{E}[f(X_s) f(X_\varsigma) g(X_t) g(X_\tau)]| \le
L_4^2 \|f\|_{L^4(\mu)}^2 \|g\|_{L^4(\mu)}^2
\max\{e^{-\lambda_4|s-\varsigma| - \lambda_4|t-\tau|},
e^{-\lambda_4|t-s| - \lambda_4|\tau-\varsigma|}\}$. -/
theorem abs_integral_four_point_six_orderings_le
    (D : StationaryItoDiffusion μ ℱ W P) {L4 lam4 : ℝ}
    (hdec4 : SemigroupDecayL4 D L4 lam4)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    {s t ς τ : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hς : 0 ≤ ς) (hςτ : ς ≤ τ) :
    |∫ ω, f (D.traj s.toNNReal ω) * f (D.traj ς.toNNReal ω) *
        g (D.traj t.toNNReal ω) * g (D.traj τ.toNNReal ω) ∂P| ≤
      L4 ^ 2 * (eLpNorm f 4 μ).toReal ^ 2 * (eLpNorm g 4 μ).toReal ^ 2 *
        max (Real.exp (-lam4 * |s - ς| - lam4 * |t - τ|))
          (Real.exp (-lam4 * |t - s| - lam4 * |τ - ς|)) := by
  have hC0 : 0 ≤ L4 ^ 2 * (eLpNorm f 4 μ).toReal ^ 2 * (eLpNorm g 4 μ).toReal ^ 2 := by positivity
  have hcase {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
      {h₁ h₂ h₃ h₄ : 𝒳 → ℝ} (h1 : MemLpZero h₁ 4 μ) (h2 : MemLpZero h₂ 4 μ)
      (h3 : MemLpZero h₃ 4 μ) (h4 : MemLpZero h₄ 4 μ)
      (heq : ∀ ω, f (D.traj s.toNNReal ω) * f (D.traj ς.toNNReal ω) *
          g (D.traj t.toNNReal ω) * g (D.traj τ.toNNReal ω) =
        h₁ (D.traj a.toNNReal ω) * h₂ (D.traj b.toNNReal ω) *
          h₃ (D.traj c.toNNReal ω) * h₄ (D.traj d.toNNReal ω))
      (hprod : (eLpNorm h₁ 4 μ).toReal * (eLpNorm h₂ 4 μ).toReal *
          (eLpNorm h₃ 4 μ).toReal * (eLpNorm h₄ 4 μ).toReal =
        (eLpNorm f 4 μ).toReal ^ 2 * (eLpNorm g 4 μ).toReal ^ 2)
      (hexp : Real.exp (-lam4 * (b - a) - lam4 * (d - c)) ≤
        max (Real.exp (-lam4 * |s - ς| - lam4 * |t - τ|))
          (Real.exp (-lam4 * |t - s| - lam4 * |τ - ς|))) :
      |∫ ω, f (D.traj s.toNNReal ω) * f (D.traj ς.toNNReal ω) *
          g (D.traj t.toNNReal ω) * g (D.traj τ.toNNReal ω) ∂P| ≤
        L4 ^ 2 * (eLpNorm f 4 μ).toReal ^ 2 * (eLpNorm g 4 μ).toReal ^ 2 *
          max (Real.exp (-lam4 * |s - ς| - lam4 * |t - τ|))
            (Real.exp (-lam4 * |t - s| - lam4 * |τ - ς|)) := by
    have hbd := abs_integral_four_point_le D hdec4 (Real.toNNReal_le_toNNReal hab)
      (Real.toNNReal_le_toNNReal hbc) (Real.toNNReal_le_toNNReal hcd) h1 h2 h3 h4
    rw [Real.coe_toNNReal a ha, Real.coe_toNNReal b (ha.trans hab),
      Real.coe_toNNReal c ((ha.trans hab).trans hbc),
      Real.coe_toNNReal d (((ha.trans hab).trans hbc).trans hcd)] at hbd
    rw [integral_congr_ae (.of_forall heq)]
    refine hbd.trans ?_
    rw [show L4 ^ 2 * (eLpNorm h₁ 4 μ).toReal * (eLpNorm h₂ 4 μ).toReal *
        (eLpNorm h₃ 4 μ).toReal * (eLpNorm h₄ 4 μ).toReal =
      L4 ^ 2 * ((eLpNorm h₁ 4 μ).toReal * (eLpNorm h₂ 4 μ).toReal *
        (eLpNorm h₃ 4 μ).toReal * (eLpNorm h₄ 4 μ).toReal) by ring, hprod, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hexp hC0
  have hts : t - s = |t - s| := (abs_of_nonneg (sub_nonneg.mpr hst)).symm
  have hτς : τ - ς = |τ - ς| := (abs_of_nonneg (sub_nonneg.mpr hςτ)).symm
  by_cases htς : t ≤ ς
  · exact hcase hs hst htς hςτ hf hg hf hg (fun _ ↦ by ring) (by ring) <| by
      rw [← hts, ← hτς]; exact le_max_right _ _
  · by_cases hτs : τ ≤ s
    · exact hcase hς hςτ hτs hst hf hg hf hg (fun _ ↦ by ring) (by ring) <| by
        rw [show -lam4 * (τ - ς) - lam4 * (t - s) = -lam4 * |t - s| - lam4 * |τ - ς| by
          rw [← hts, ← hτς]; ring]; exact le_max_right _ _
    · push Not at htς hτs
      rcases le_total s ς with hsς | hςs <;> rcases le_total t τ with htτ | hτt
      · exact hcase hs hsς htς.le htτ hf hf hg hg (fun _ ↦ by ring) (by ring) <| by
          rw [show ς - s = |s - ς| by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsς)],
            show τ - t = |t - τ| by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htτ)]]
          exact le_max_left _ _
      · exact hcase hs hsς hςτ hτt hf hf hg hg (fun _ ↦ by ring) (by ring) <| by
          rw [show ς - s = |s - ς| by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsς)],
            abs_of_nonneg (sub_nonneg.mpr hτt)]; exact le_max_left _ _
      · exact hcase hς hςs hst htτ hf hf hg hg (fun _ ↦ by ring) (by ring) <| by
          rw [abs_of_nonneg (sub_nonneg.mpr hςs),
            show τ - t = |t - τ| by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htτ)]]
          exact le_max_left _ _
      · exact hcase hς hςs hτs.le hτt hf hf hg hg (fun _ ↦ by ring) (by ring) <| by
          rw [abs_of_nonneg (sub_nonneg.mpr hςs), abs_of_nonneg (sub_nonneg.mpr hτt)]
          exact le_max_left _ _

/-- Rescaled six-ordering four-point Markov decay bound at times
$sT, \varsigma T, tT, \tau T$ for $T \ge 0$, $0 \le s \le t$, and $0 \le \varsigma \le \tau$. -/
theorem abs_integral_four_point_scaled_le
    (D : StationaryItoDiffusion μ ℱ W P) {L4 lam4 : ℝ}
    (hdec4 : SemigroupDecayL4 D L4 lam4)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    {T s t ς τ : ℝ} (hT : 0 ≤ T) (hs : 0 ≤ s) (hst : s ≤ t) (hς : 0 ≤ ς) (hςτ : ς ≤ τ) :
    |∫ ω, f (D.traj (s * T).toNNReal ω) * f (D.traj (ς * T).toNNReal ω) *
        g (D.traj (t * T).toNNReal ω) * g (D.traj (τ * T).toNNReal ω) ∂P| ≤
      L4 ^ 2 * (eLpNorm f 4 μ).toReal ^ 2 * (eLpNorm g 4 μ).toReal ^ 2 *
        max (Real.exp (-lam4 * T * |s - ς| - lam4 * T * |t - τ|))
          (Real.exp (-lam4 * T * |t - s| - lam4 * T * |τ - ς|)) := by
  have h := abs_integral_four_point_six_orderings_le D hdec4 hf hg
    (mul_nonneg hs hT) (mul_le_mul_of_nonneg_right hst hT)
    (mul_nonneg hς hT) (mul_le_mul_of_nonneg_right hςτ hT)
  have habs (a b : ℝ) : |a * T - b * T| = T * |a - b| := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hT, mul_comm]
  simpa only [habs, show ∀ x y : ℝ, -lam4 * (T * x) - lam4 * (T * y) =
      -lam4 * T * x - lam4 * T * y from fun _ _ ↦ by ring] using h

end FourPointDecay

/-! ### 2. Triangular Fubini and $L^2(\mathbf{P})$ membership for general weights -/

section TriangleFubini

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Open unit simplex $\Delta_1 = \{(t, s) \in \mathbb{R}^2 \mid 0 < s < t < 1\}$. -/
def unitTriangle : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1}

lemma unitTriangle_def :
    unitTriangle = {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1} := by rfl

lemma measurableSet_unitTriangle : MeasurableSet unitTriangle :=
  (measurableSet_lt measurable_const measurable_snd).inter
    ((measurableSet_lt measurable_snd measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const))

private def triInvEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (p.1, p.1 - p.2)
  invFun p := (p.1, p.1 - p.2)
  left_inv p := Prod.ext rfl (sub_sub_cancel p.1 p.2)
  right_inv p := Prod.ext rfl (sub_sub_cancel p.1 p.2)
  measurable_toFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd)

private lemma measurePreserving_triInv :
    MeasurePreserving triInvEquiv volume volume := by
  refine ⟨triInvEquiv.measurable, (Measure.prod_eq fun A B hA hB ↦ ?_).symm⟩
  rw [Measure.map_apply triInvEquiv.measurable (hA.prod hB), Measure.volume_eq_prod,
    Measure.prod_apply (triInvEquiv.measurable (hA.prod hB))]
  have hsec (t : ℝ) : volume (Prod.mk t ⁻¹' (triInvEquiv ⁻¹' (A ×ˢ B))) =
      A.indicator (fun _ ↦ volume B) t := by
    by_cases ht : t ∈ A
    · have hpre : Prod.mk t ⁻¹' (triInvEquiv ⁻¹' (A ×ˢ B)) = (fun u ↦ t - u) ⁻¹' B := by
        ext u; simp [triInvEquiv, ht]
      rw [indicator_of_mem ht, hpre,
        (Measure.measurePreserving_sub_left volume t).measure_preimage hB.nullMeasurableSet]
    · have hpre : Prod.mk t ⁻¹' (triInvEquiv ⁻¹' (A ×ˢ B)) = ∅ := by
        ext u; simp [triInvEquiv, ht]
      rw [indicator_of_notMem ht, hpre, measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ, mul_comm]

private lemma triInv_mem_unitTriangle_iff (p : ℝ × ℝ) :
    triInvEquiv p ∈ unitTriangle ↔ p ∈ unitTriangle := by
  simp only [unitTriangle, Set.mem_ofPred_eq, triInvEquiv, MeasurableEquiv.coe_mk,
    Equiv.coe_fn_mk]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, h3⟩⟩

private lemma triInv_indicator_eq {α : Type*} [Zero α] (φ : ℝ → α) :
    (fun p : ℝ × ℝ ↦ unitTriangle.indicator (fun q ↦ φ (q.1 - q.2)) (triInvEquiv p)) =
      unitTriangle.indicator (fun q ↦ φ q.2) := by
  ext ⟨t, u⟩; by_cases h : (t, u) ∈ unitTriangle
  · have h' : (t, t - u) ∈ unitTriangle := (triInv_mem_unitTriangle_iff _).mpr h
    change unitTriangle.indicator (fun q ↦ φ (q.1 - q.2)) (t, t - u) =
      unitTriangle.indicator (fun q ↦ φ q.2) (t, u)
    rw [indicator_of_mem h', indicator_of_mem h, sub_sub_cancel]
  · have h' : (t, t - u) ∉ unitTriangle := fun hm ↦ h ((triInv_mem_unitTriangle_iff _).mp hm)
    change unitTriangle.indicator (fun q ↦ φ (q.1 - q.2)) (t, t - u) =
      unitTriangle.indicator (fun q ↦ φ q.2) (t, u)
    rw [indicator_of_notMem h', indicator_of_notMem h]

private lemma unitTriangle_indicator_section {α : Type*} [Zero α] (φ : ℝ → α)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (fun t : ℝ ↦ unitTriangle.indicator (fun q : ℝ × ℝ ↦ φ q.2) (t, u)) =
      (Ioo u 1).indicator (fun _ ↦ φ u) := by
  ext t; by_cases ht : t ∈ Ioo u 1
  · simp [ht, show (t, u) ∈ unitTriangle from ⟨hu.1, ht.1, ht.2⟩]
  · simp [ht, show (t, u) ∉ unitTriangle from fun ⟨_, h2, h3⟩ ↦ ht ⟨h2, h3⟩]

/-- Tonelli identity on `unitTriangle`: $\int_{\Delta_1} \psi(t - s) = \int_0^1 (1 - u)\psi(u)$. -/
theorem lintegral_unitTriangle_sub {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ p in unitTriangle, ψ (p.1 - p.2) =
      ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 - u) * ψ u := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ unitTriangle.indicator (fun q ↦ ψ q.2) p) :=
    (hψ.comp measurable_snd).indicator measurableSet_unitTriangle
  have h1 : ∫⁻ p in unitTriangle, ψ (p.1 - p.2) = ∫⁻ p in unitTriangle, ψ p.2 := by
    rw [← lintegral_indicator measurableSet_unitTriangle,
      ← lintegral_indicator measurableSet_unitTriangle,
      ← measurePreserving_triInv.lintegral_comp_emb triInvEquiv.measurableEmbedding]
    exact lintegral_congr (fun p ↦ congrFun (triInv_indicator_eq ψ) p)
  rw [h1, ← lintegral_indicator measurableSet_unitTriangle, Measure.volume_eq_prod,
    lintegral_prod_symm _ hm.aemeasurable, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hu, unitTriangle_indicator_section ψ hu,
      lintegral_indicator measurableSet_Ioo, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Ioo, mul_comm]
  · rw [indicator_of_notMem hu]
    have h0 : ∀ t : ℝ, (t, u) ∉ unitTriangle := fun t ⟨h1, h2, h3⟩ ↦ hu ⟨h1, h2.trans h3⟩
    simp [h0]

/-- Bochner integral on `unitTriangle`: if $(1 - u) |\varphi(u)| \in L^1(0, 1)$, then
$\int_{\Delta_1} \varphi(t - s) = \int_0^1 (1 - u)\varphi(u)\,\mathrm{d}u$. -/
theorem integral_unitTriangle_sub {φ : ℝ → ℝ}
    (hφ_m : Measurable φ) (hφ_int : IntegrableOn (fun u ↦ (1 - u) * |φ u|) (Ico 0 1) volume) :
    IntegrableOn (fun p : ℝ × ℝ ↦ φ (p.1 - p.2)) unitTriangle volume ∧
      ∫ p in unitTriangle, φ (p.1 - p.2) = ∫ u in (0 : ℝ)..1, (1 - u) * φ u := by
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ φ (p.1 - p.2)) unitTriangle volume := by
    refine ⟨(hφ_m.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_unitTriangle_sub hφ_m.eNorm]
    refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_)
      (hφ_int.mono_set Ioo_subset_Ico_self).hasFiniteIntegral
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hu.2.le), abs_abs, ENNReal.ofReal_mul (sub_nonneg.mpr hu.2.le)]
  refine ⟨hint, ?_⟩
  rw [← integral_indicator measurableSet_unitTriangle,
    ← measurePreserving_triInv.integral_comp triInvEquiv.measurableEmbedding]
  have hcongr := triInv_indicator_eq φ
  have hint2 : Integrable (unitTriangle.indicator fun q : ℝ × ℝ ↦ φ q.2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← hcongr]
    exact measurePreserving_triInv.integrable_comp_of_integrable
      ((integrable_indicator_iff measurableSet_unitTriangle).mpr hint)
  rw [hcongr, Measure.volume_eq_prod, integral_prod_symm _ hint2,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hu]; dsimp only
    rw [show (fun t : ℝ ↦ unitTriangle.indicator (fun q : ℝ × ℝ ↦ φ q.2) (t, u)) =
        (Ioo u 1).indicator (fun _ ↦ φ u) from unitTriangle_indicator_section φ hu,
      integral_indicator measurableSet_Ioo, setIntegral_const,
      Real.volume_real_Ioo_of_le hu.2.le, smul_eq_mul]
  · rw [indicator_of_notMem hu]
    have h0 : ∀ t : ℝ, (t, u) ∉ unitTriangle := fun t ⟨h1, h2, h3⟩ ↦ hu ⟨h1, h2.trans h3⟩
    simp [h0]

/-- Almost-everywhere equality on `Ico 0 1` lifts to `unitTriangle` along `(t, s) ↦ t - s`. -/
theorem ae_unitTriangle_sub_of_ae_Ico {w₁ w₂ : ℝ → ℝ}
    (h : w₁ =ᵐ[volume.restrict (Ico (0 : ℝ) 1)] w₂) :
    ∀ᵐ p : ℝ × ℝ ∂volume.restrict unitTriangle, w₁ (p.1 - p.2) = w₂ (p.1 - p.2) := by
  let N : Set ℝ := toMeasurable volume {u : ℝ | u ∈ Ico (0 : ℝ) 1 ∧ w₁ u ≠ w₂ u}
  have hN_z : volume N = 0 := by
    rw [measure_toMeasurable, ← compl_mem_ae_iff]
    filter_upwards [(ae_restrict_iff' measurableSet_Ico).mp h] with u hu ⟨hm, hne⟩
    exact hne (hu hm)
  have hpre_z : volume (triInvEquiv ⁻¹' (univ ×ˢ N)) = 0 := by
    rw [measurePreserving_triInv.measure_preimage
        (MeasurableSet.univ.prod (measurableSet_toMeasurable volume _)).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, hN_z, mul_zero]
  filter_upwards [ae_restrict_mem measurableSet_unitTriangle,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hpre_z)] with p hp hnp
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
    triInvEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk] at hnp
  by_contra hne
  exact hnp (subset_toMeasurable volume {u : ℝ | u ∈ Ico (0 : ℝ) 1 ∧ w₁ u ≠ w₂ u}
    ⟨⟨sub_nonneg.mpr hp.2.1.le, by linarith [hp.1, hp.2.2]⟩, hne⟩)

/-- Finite weight factor $\zeta_w < \infty$ implies $(1 - u) w(u)^2 \in L^1([0, 1))$. -/
theorem integrableOn_one_sub_mul_sq_of_heWeightFactorENNReal_lt_top {w : ℝ → ℝ}
    (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw_fin : heWeightFactorENNReal w < ⊤) :
    IntegrableOn (fun u ↦ (1 - u) * (w u) ^ 2) (Ico 0 1) volume := by
  rw [heWeightFactorENNReal_def] at hw_fin
  refine ⟨((continuousOn_const.sub continuousOn_id).aestronglyMeasurable
    measurableSet_Ico).mul (hw_m.pow 2), ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ico fun u hu ↦ ?_) hw_fin
  rw [Real.eNorm_eq_ofReal (mul_nonneg (sub_nonneg.mpr hu.2.le) (sq_nonneg _))]

/-- Finite weight factor $\zeta_w < \infty$ implies $(1 - u)|w(u)| \in L^1([0, 1))$ via
$|w(u)| \le (1 + w(u)^2)/2$. -/
theorem integrableOn_one_sub_mul_abs_of_heWeightFactorENNReal_lt_top {w : ℝ → ℝ}
    (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw_fin : heWeightFactorENNReal w < ⊤) :
    IntegrableOn (fun u ↦ (1 - u) * |w u|) (Ico 0 1) volume := by
  have hsq := integrableOn_one_sub_mul_sq_of_heWeightFactorENNReal_lt_top hw_m hw_fin
  have hdom : IntegrableOn (fun u : ℝ ↦ (1 - u) / 2 + (1 - u) * (w u) ^ 2 / 2) (Ico 0 1) volume :=
    (((continuousOn_const.sub continuousOn_id).div_const 2).integrableOn_Icc.mono_set
      Ico_subset_Icc_self).add (hsq.div_const 2)
  refine hdom.mono' (((continuousOn_const.sub continuousOn_id).aestronglyMeasurable
    measurableSet_Ico).mul (continuous_abs.comp_aestronglyMeasurable hw_m)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
  rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hu.2.le) (abs_nonneg _))]
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
  have hab : |w u| ≤ (1 + (w u) ^ 2) / 2 := by nlinarith [sq_nonneg (|w u| - 1), sq_abs (w u)]
  nlinarith

private lemma measurable_triangle_integrand (D : StationaryItoDiffusion μ ℱ W P)
    {w : ℝ → ℝ} (hw_m : Measurable w) {f g : 𝒳 → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    (T : ℝ) : Measurable (fun x : (ℝ × ℝ) × Ω ↦
      w (x.1.1 - x.1.2) * f (D.traj (x.1.2 * T).toNNReal x.2) *
        g (D.traj (x.1.1 * T).toNNReal x.2)) :=
  ((hw_m.comp ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst))).mul
    (hf_m.comp (D.measurable_uncurry_traj.comp
      ((measurable_real_toNNReal.comp
        ((measurable_snd.comp measurable_fst).mul_const T)).prodMk measurable_snd)))).mul
    (hg_m.comp (D.measurable_uncurry_traj.comp
      ((measurable_real_toNNReal.comp
        ((measurable_fst.comp measurable_fst).mul_const T)).prodMk measurable_snd)))

private lemma integrable_one_sub_mul_abs_mk {w : ℝ → ℝ}
    (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw_int : IntegrableOn (fun u ↦ (1 - u) * |w u|) (Ico 0 1) volume) :
    IntegrableOn (fun u ↦ (1 - u) * |hw_m.mk w u|) (Ico 0 1) volume :=
  Integrable.congr hw_int (hw_m.ae_eq_mk.mono fun _ hu ↦ by dsimp only; rw [hu])

private lemma heSingle_ae_eq_unitTriangle_integral (D : StationaryItoDiffusion μ ℱ W P)
    {w : ℝ → ℝ} (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw_int : IntegrableOn (fun u ↦ (1 - u) * |w u|) (Ico 0 1) volume)
    {f g : 𝒳 → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {T : ℝ} (hT : 0 < T) :
    let w₀ : ℝ → ℝ := hw_m.mk w
    let f' : 𝒳 → ℝ := (hf.toLp f : 𝒳 → ℝ)
    let g' : 𝒳 → ℝ := (hg.toLp g : 𝒳 → ℝ)
    let H : (ℝ × ℝ) × Ω → ℝ := fun x ↦
      w₀ (x.1.1 - x.1.2) * f' (D.traj (x.1.2 * T).toNNReal x.2) *
        g' (D.traj (x.1.1 * T).toNNReal x.2)
    Integrable H ((volume.restrict unitTriangle).prod P) ∧
      heSingle D w f g T =ᵐ[P] fun ω ↦ T * ∫ p in unitTriangle, H (p, ω) := by
  have := D.isProbabilityMeasure
  let w₀ : ℝ → ℝ := hw_m.mk w; let f' : 𝒳 → ℝ := (hf.toLp f : 𝒳 → ℝ)
  let g' : 𝒳 → ℝ := (hg.toLp g : 𝒳 → ℝ); let ν : Measure (ℝ × ℝ) := volume.restrict unitTriangle
  have hf'_m : Measurable f' := (Lp.stronglyMeasurable _).measurable
  have hg'_m : Measurable g' := (Lp.stronglyMeasurable _).measurable
  let H : (ℝ × ℝ) × Ω → ℝ := fun x ↦
    w₀ (x.1.1 - x.1.2) * f' (D.traj (x.1.2 * T).toNNReal x.2) *
      g' (D.traj (x.1.1 * T).toNNReal x.2)
  have hH_m : Measurable H := measurable_triangle_integrand D hw_m.measurable_mk hf'_m hg'_m T
  have hw₀_tri : IntegrableOn (fun p : ℝ × ℝ ↦ |w₀ (p.1 - p.2)|) unitTriangle volume :=
    (integral_unitTriangle_sub (continuous_abs.measurable.comp hw_m.measurable_mk)
      (by simpa only [Function.comp_apply, abs_abs] using
        integrable_one_sub_mul_abs_mk hw_m hw_int)).1
  have hH_int : Integrable H (ν.prod P) := by
    refine ⟨hH_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hH_m.eNorm.aemeasurable]
    let C : ℝ := (∫ x, (f' x) ^ 2 ∂μ + ∫ x, (g' x) ^ 2 ∂μ) / 2
    have hslice (p : ℝ × ℝ) : ∫⁻ ω, ‖H (p, ω)‖ₑ ∂P ≤ ‖w₀ (p.1 - p.2)‖ₑ * ENNReal.ofReal C := by
      have hfP : MemLp (fun ω ↦ f' (D.traj (p.2 * T).toNNReal ω)) 2 P :=
        (D.hasLaw_traj _).memLp_comp (Lp.memLp _)
      have hgP : MemLp (fun ω ↦ g' (D.traj (p.1 * T).toNNReal ω)) 2 P :=
        (D.hasLaw_traj _).memLp_comp (Lp.memLp _)
      have hdom : Integrable (fun ω ↦ ((f' (D.traj (p.2 * T).toNNReal ω)) ^ 2 +
          (g' (D.traj (p.1 * T).toNNReal ω)) ^ 2) / 2) P :=
        (hfP.integrable_sq.add hgP.integrable_sq).div_const 2
      have hfg_m : Measurable fun ω ↦
          f' (D.traj (p.2 * T).toNNReal ω) * g' (D.traj (p.1 * T).toNNReal ω) :=
        (hf'_m.comp ((D.adapted_traj _).mono (ℱ.le _) le_rfl)).mul
          (hg'_m.comp ((D.adapted_traj _).mono (ℱ.le _) le_rfl))
      calc ∫⁻ ω, ‖H (p, ω)‖ₑ ∂P
          = ‖w₀ (p.1 - p.2)‖ₑ *
              ∫⁻ ω, ‖f' (D.traj (p.2 * T).toNNReal ω) * g' (D.traj (p.1 * T).toNNReal ω)‖ₑ ∂P := by
            rw [← lintegral_const_mul _ hfg_m.eNorm]
            exact lintegral_congr fun ω ↦ by dsimp only [H]; rw [mul_assoc, eNorm_mul]
        _ ≤ ‖w₀ (p.1 - p.2)‖ₑ *
              ∫⁻ ω, ENNReal.ofReal (((f' (D.traj (p.2 * T).toNNReal ω)) ^ 2 +
                (g' (D.traj (p.1 * T).toNNReal ω)) ^ 2) / 2) ∂P := by
            gcongr with ω; rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (by
              nlinarith [sq_nonneg (|f' (D.traj (p.2 * T).toNNReal ω)| -
                |g' (D.traj (p.1 * T).toNNReal ω)|),
                sq_abs (f' (D.traj (p.2 * T).toNNReal ω)),
                sq_abs (g' (D.traj (p.1 * T).toNNReal ω)),
                abs_mul (f' (D.traj (p.2 * T).toNNReal ω)) (g' (D.traj (p.1 * T).toNNReal ω))])
        _ = ‖w₀ (p.1 - p.2)‖ₑ * ENNReal.ofReal C := by
            congr 1
            rw [← ofReal_integral_eq_lintegral_ofReal hdom (.of_forall fun _ ↦ by positivity)]
            congr 1
            have h1 := (D.hasLaw_traj (p.2 * T).toNNReal).integral_comp
              (hf'_m.pow_const 2).aestronglyMeasurable
            have h2 := (D.hasLaw_traj (p.1 * T).toNNReal).integral_comp
              (hg'_m.pow_const 2).aestronglyMeasurable
            simp only [Function.comp_apply] at h1 h2
            rw [integral_div, integral_add hfP.integrable_sq hgP.integrable_sq, h1, h2]
    calc ∫⁻ p, ∫⁻ ω, ‖H (p, ω)‖ₑ ∂P ∂ν
        ≤ (∫⁻ p, ‖w₀ (p.1 - p.2)‖ₑ ∂ν) * ENNReal.ofReal C :=
          (lintegral_mono hslice).trans_eq
            (lintegral_mul_const _
              (hw_m.measurable_mk.comp (measurable_fst.sub measurable_snd)).eNorm)
      _ < ⊤ := ENNReal.mul_lt_top (by
          simpa [ν, HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using hw₀_tri.hasFiniteIntegral)
          ENNReal.ofReal_lt_top
  refine ⟨hH_int, ?_⟩
  let Nw : Set ℝ := {u : ℝ | u ∈ Ico (0 : ℝ) 1 ∧ w u ≠ w₀ u}
  have hNw_zero : volume Nw = 0 := by
    rw [← compl_mem_ae_iff]
    filter_upwards [(ae_restrict_iff' measurableSet_Ico).mp hw_m.ae_eq_mk] with u hu ⟨hm, hne⟩
    exact hne (hu hm)
  have hNw_sub (t : ℝ) : ∀ᵐ s : ℝ ∂volume, s ∈ Ioo (0 : ℝ) t → t < 1 → w (t - s) = w₀ (t - s) := by
    have hpre : volume ((fun s : ℝ ↦ t - s) ⁻¹' Nw) = 0 := by
      rw [(Measure.measurePreserving_sub_left volume t).measure_preimage
        (NullMeasurableSet.of_null hNw_zero), hNw_zero]
    filter_upwards [compl_mem_ae_iff.mpr hpre] with s hs hs_mem ht1
    by_contra hne; exact hs ⟨⟨by linarith [hs_mem.2], by linarith [hs_mem.1]⟩, hne⟩
  have hsc {φ φ' : 𝒳 → ℝ} (h : φ =ᵐ[μ] φ') : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂volume,
      φ (D.traj (s * T).toNNReal ω) = φ' (D.traj (s * T).toNNReal ω) := by
    filter_upwards [D.ae_ae_traj_eq_of_ae_eq h] with ω hω
    let N : Set ℝ := {x : ℝ | φ (D.traj x.toNNReal ω) ≠ φ' (D.traj x.toNNReal ω)}
    have hN0 : volume N = 0 := by
      rw [← compl_mem_ae_iff]
      exact hω.mono fun _ hh hne ↦ hne hh
    have hpre : volume ((· * T) ⁻¹' N) = 0 := by
      rw [Real.volume_preimage_mul_right hT.ne', hN0, mul_zero]
    filter_upwards [compl_mem_ae_iff.mpr hpre] with s hs; by_contra hne; exact hs hne
  filter_upwards [hH_int.prod_left_ae, hsc hf.coeFn_toLp.symm, hsc hg.coeFn_toLp.symm] with
    ω hω_int hωf hωg
  rw [heSingle_apply]
  have hiter : ∫ p in unitTriangle, H (p, ω) =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t, H ((t, s), ω) := by
    have hI : Integrable (unitTriangle.indicator fun p : ℝ × ℝ ↦ H (p, ω))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (integrable_indicator_iff measurableSet_unitTriangle).mpr hω_int
    rw [← integral_indicator measurableSet_unitTriangle, Measure.volume_eq_prod,
      integral_prod _ hI, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem ht, intervalIntegral.integral_of_le ht.1.le,
        integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Ioo (0 : ℝ) t
      · simp [hs, show (t, s) ∈ unitTriangle from ⟨hs.1, hs.2, ht.2⟩]
      · simp [hs, show (t, s) ∉ unitTriangle from fun ⟨h1, h2, _⟩ ↦ hs ⟨h1, h2⟩]
    · rw [indicator_of_notMem ht]
      have h0 : ∀ s : ℝ, (t, s) ∉ unitTriangle := fun s ⟨h1, h2, h3⟩ ↦ ht ⟨h1.trans h2, h3⟩
      simp [h0]
  have hscale : (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
        w ((t - s) / T) * f (D.traj s.toNNReal ω) * g (D.traj t.toNNReal ω)) =
      T ^ 2 * ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t,
        w (t - s) * f (D.traj (s * T).toNNReal ω) * g (D.traj (t * T).toNNReal ω) := by
    have hinner (u : ℝ) : (∫ s in (0 : ℝ)..(u * T),
        w ((u * T - s) / T) * f (D.traj s.toNNReal ω) * g (D.traj (u * T).toNNReal ω)) =
        T * ∫ s in (0 : ℝ)..u,
          w (u - s) * f (D.traj (s * T).toNNReal ω) * g (D.traj (u * T).toNNReal ω) := by
      have h1 := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := u) (c := T)
        (fun s ↦ w ((u * T - s) / T) * f (D.traj s.toNNReal ω) * g (D.traj (u * T).toNNReal ω))
        hT.ne'
      simp only [zero_mul, smul_eq_mul] at h1
      have h2 : (∫ s in (0 : ℝ)..u, w ((u * T - s * T) / T) * f (D.traj (s * T).toNNReal ω) *
            g (D.traj (u * T).toNNReal ω)) =
          ∫ s in (0 : ℝ)..u,
            w (u - s) * f (D.traj (s * T).toNNReal ω) * g (D.traj (u * T).toNNReal ω) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [show (u * T - s * T) / T = u - s by field_simp [hT.ne']]
      rw [← h2, h1, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
    have houter := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := 1) (c := T)
      (fun t ↦ ∫ s in (0 : ℝ)..t,
        w ((t - s) / T) * f (D.traj s.toNNReal ω) * g (D.traj t.toNNReal ω)) hT.ne'
    simp only [zero_mul, one_mul, smul_eq_mul, hinner,
      intervalIntegral.integral_const_mul] at houter
    have h3 : T * (T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
        w ((t - s) / T) * f (D.traj s.toNNReal ω) * g (D.traj t.toNNReal ω)) =
      T * (T * ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t,
        w (t - s) * f (D.traj (s * T).toNNReal ω) * g (D.traj (t * T).toNNReal ω)) :=
      congrArg (T * ·) houter.symm
    rw [← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul, ← mul_assoc, ← sq] at h3
    exact h3
  have hcongr : (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t,
        w (t - s) * f (D.traj (s * T).toNNReal ω) * g (D.traj (t * T).toNNReal ω)) =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t, H ((t, s), ω) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hωg] with t htg ht
    rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hωf, hNw_sub t] with s hsf hsw hs
    dsimp only [H]; rw [hsw hs ht.2, hsf, htg]
  rw [hscale, hcongr, ← hiter, ← mul_assoc, sq, ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]

private lemma integrable_bilinear_triangle_kernel (D : StationaryItoDiffusion μ ℱ W P)
    {w₁ w₂ : ℝ → ℝ} (hw₁_m : Measurable w₁) (hw₂_m : Measurable w₂)
    (hw₁_int : IntegrableOn (fun u ↦ (1 - u) * |w₁ u|) (Ico 0 1) volume)
    (hw₂_int : IntegrableOn (fun u ↦ (1 - u) * |w₂ u|) (Ico 0 1) volume)
    {f' g' : 𝒳 → ℝ} (hf'_m : Measurable f') (hg'_m : Measurable g')
    (hf'_L4 : MemLp f' 4 μ) (hg'_L4 : MemLp g' 4 μ) {T : ℝ} :
    let ν : Measure (ℝ × ℝ) := volume.restrict unitTriangle
    Integrable (fun x : ((ℝ × ℝ) × (ℝ × ℝ)) × Ω ↦
      (w₁ (x.1.1.1 - x.1.1.2) * f' (D.traj (x.1.1.2 * T).toNNReal x.2) *
        g' (D.traj (x.1.1.1 * T).toNNReal x.2)) *
      (w₂ (x.1.2.1 - x.1.2.2) * f' (D.traj (x.1.2.2 * T).toNNReal x.2) *
        g' (D.traj (x.1.2.1 * T).toNNReal x.2))) ((ν.prod ν).prod P) := by
  have := D.isProbabilityMeasure
  let ν : Measure (ℝ × ℝ) := volume.restrict unitTriangle
  let K : ((ℝ × ℝ) × (ℝ × ℝ)) × Ω → ℝ := fun x ↦
    (w₁ (x.1.1.1 - x.1.1.2) * f' (D.traj (x.1.1.2 * T).toNNReal x.2) *
      g' (D.traj (x.1.1.1 * T).toNNReal x.2)) *
    (w₂ (x.1.2.1 - x.1.2.2) * f' (D.traj (x.1.2.2 * T).toNNReal x.2) *
      g' (D.traj (x.1.2.1 * T).toNNReal x.2))
  have hK_m : Measurable K :=
    ((measurable_triangle_integrand D hw₁_m hf'_m hg'_m T).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      ((measurable_triangle_integrand D hw₂_m hf'_m hg'_m T).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  refine ⟨hK_m.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hK_m.eNorm.aemeasurable]
  let C4 : ℝ := (∫ x, (f' x) ^ 4 ∂μ + ∫ x, (g' x) ^ 4 ∂μ) / 2
  have hslice (q : (ℝ × ℝ) × (ℝ × ℝ)) :
      ∫⁻ ω, ‖K (q, ω)‖ₑ ∂P ≤ ‖w₁ (q.1.1 - q.1.2)‖ₑ * ‖w₂ (q.2.1 - q.2.2)‖ₑ * ENNReal.ofReal C4 := by
    have hp4 {φ : 𝒳 → ℝ} (hφ : MemLp φ 4 μ) (t : ℝ≥0) :
        Integrable (fun ω ↦ (φ (D.traj t ω)) ^ 4) P :=
      (integrable_pow_four_iff_memLp_four
        ((D.hasLaw_traj t).memLp_comp hφ).aestronglyMeasurable).mpr
        ((D.hasLaw_traj t).memLp_comp hφ)
    have h1 := hp4 hf'_L4 (q.1.2 * T).toNNReal; have h2 := hp4 hf'_L4 (q.2.2 * T).toNNReal
    have h3 := hp4 hg'_L4 (q.1.1 * T).toNNReal; have h4 := hp4 hg'_L4 (q.2.1 * T).toNNReal
    have hdom : Integrable (fun ω ↦ ((f' (D.traj (q.1.2 * T).toNNReal ω)) ^ 4 +
        (f' (D.traj (q.2.2 * T).toNNReal ω)) ^ 4 + (g' (D.traj (q.1.1 * T).toNNReal ω)) ^ 4 +
        (g' (D.traj (q.2.1 * T).toNNReal ω)) ^ 4) / 4) P :=
      (((h1.add h2).add h3).add h4).div_const 4
    have hfg_m : Measurable fun ω ↦ f' (D.traj (q.1.2 * T).toNNReal ω) *
        f' (D.traj (q.2.2 * T).toNNReal ω) * g' (D.traj (q.1.1 * T).toNNReal ω) *
        g' (D.traj (q.2.1 * T).toNNReal ω) :=
      (((hf'_m.comp ((D.adapted_traj _).mono (ℱ.le _) le_rfl)).mul
        (hf'_m.comp ((D.adapted_traj _).mono (ℱ.le _) le_rfl))).mul
        (hg'_m.comp ((D.adapted_traj _).mono (ℱ.le _) le_rfl))).mul
        (hg'_m.comp ((D.adapted_traj _).mono (ℱ.le _) le_rfl))
    calc ∫⁻ ω, ‖K (q, ω)‖ₑ ∂P
        = ‖w₁ (q.1.1 - q.1.2)‖ₑ * ‖w₂ (q.2.1 - q.2.2)‖ₑ *
            ∫⁻ ω, ‖f' (D.traj (q.1.2 * T).toNNReal ω) * f' (D.traj (q.2.2 * T).toNNReal ω) *
              g' (D.traj (q.1.1 * T).toNNReal ω) * g' (D.traj (q.2.1 * T).toNNReal ω)‖ₑ ∂P := by
          rw [← lintegral_const_mul _ hfg_m.eNorm]
          refine lintegral_congr fun ω ↦ ?_
          dsimp only [K]
          simp only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _),
            ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)), abs_mul]
          congr 1; ring
      _ ≤ ‖w₁ (q.1.1 - q.1.2)‖ₑ * ‖w₂ (q.2.1 - q.2.2)‖ₑ *
            ∫⁻ ω, ENNReal.ofReal (((f' (D.traj (q.1.2 * T).toNNReal ω)) ^ 4 +
              (f' (D.traj (q.2.2 * T).toNNReal ω)) ^ 4 + (g' (D.traj (q.1.1 * T).toNNReal ω)) ^ 4 +
              (g' (D.traj (q.2.1 * T).toNNReal ω)) ^ 4) / 4) ∂P := by
          gcongr with ω; rw [Real.eNorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          set a := |f' (D.traj (q.1.2 * T).toNNReal ω)|
          set b := |f' (D.traj (q.2.2 * T).toNNReal ω)|
          set c := |g' (D.traj (q.1.1 * T).toNNReal ω)|
          set d := |g' (D.traj (q.2.1 * T).toNNReal ω)|
          have h4e (x : ℝ) : |x| ^ 4 = x ^ 4 := by
            rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]; ring
          have h12 : 2 * (a * b) ^ 2 ≤ a ^ 4 + b ^ 4 := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
          have h34 : 2 * (c * d) ^ 2 ≤ c ^ 4 + d ^ 4 := by nlinarith [sq_nonneg (c ^ 2 - d ^ 2)]
          have hmid : 2 * (a * b * (c * d)) ≤ (a * b) ^ 2 + (c * d) ^ 2 := by
            nlinarith [sq_nonneg (a * b - c * d)]
          calc |f' (D.traj (q.1.2 * T).toNNReal ω) * f' (D.traj (q.2.2 * T).toNNReal ω) *
                g' (D.traj (q.1.1 * T).toNNReal ω) * g' (D.traj (q.2.1 * T).toNNReal ω)|
              = (a * b) * (c * d) := by simp only [a, b, c, d, abs_mul]; ring
            _ ≤ ((a * b) ^ 2 + (c * d) ^ 2) / 2 := by linarith [hmid]
            _ ≤ ((a ^ 4 + b ^ 4) / 2 + (c ^ 4 + d ^ 4) / 2) / 2 := by linarith [h12, h34]
            _ = _ := by simp only [a, b, c, d, h4e]; ring
      _ = ‖w₁ (q.1.1 - q.1.2)‖ₑ * ‖w₂ (q.2.1 - q.2.2)‖ₑ * ENNReal.ofReal C4 := by
          congr 1
          rw [← ofReal_integral_eq_lintegral_ofReal hdom (.of_forall fun _ ↦ by positivity)]
          congr 1
          have hi1 := (D.hasLaw_traj (q.1.2 * T).toNNReal).integral_comp
            (hf'_m.pow_const 4).aestronglyMeasurable
          have hi2 := (D.hasLaw_traj (q.2.2 * T).toNNReal).integral_comp
            (hf'_m.pow_const 4).aestronglyMeasurable
          have hi3 := (D.hasLaw_traj (q.1.1 * T).toNNReal).integral_comp
            (hg'_m.pow_const 4).aestronglyMeasurable
          have hi4 := (D.hasLaw_traj (q.2.1 * T).toNNReal).integral_comp
            (hg'_m.pow_const 4).aestronglyMeasurable
          simp only [Function.comp_apply] at hi1 hi2 hi3 hi4
          have hs1 := integral_add ((h1.add h2).add h3) h4
          have hs2 := integral_add (h1.add h2) h3
          have hs3 := integral_add h1 h2
          dsimp only [Pi.add_apply] at hs1 hs2 hs3
          rw [integral_div, hs1, hs2, hs3, hi1, hi2, hi3, hi4]; dsimp only [C4]; ring
  have hw_lt {w : ℝ → ℝ} (hm : Measurable w)
      (hi : IntegrableOn (fun u ↦ (1 - u) * |w u|) (Ico 0 1) volume) :
      (∫⁻ p, ‖w (p.1 - p.2)‖ₑ ∂ν) < ⊤ := by
    have ht : IntegrableOn (fun p : ℝ × ℝ ↦ |w (p.1 - p.2)|) unitTriangle volume :=
      (integral_unitTriangle_sub (continuous_abs.measurable.comp hm)
        (by simpa only [Function.comp_apply, abs_abs] using hi)).1
    simpa [ν, HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using ht.hasFiniteIntegral
  have hm1 : Measurable fun p : ℝ × ℝ ↦ ‖w₁ (p.1 - p.2)‖ₑ :=
    (hw₁_m.comp (measurable_fst.sub measurable_snd)).eNorm
  have hm2 : Measurable fun p : ℝ × ℝ ↦ ‖w₂ (p.1 - p.2)‖ₑ :=
    (hw₂_m.comp (measurable_fst.sub measurable_snd)).eNorm
  calc ∫⁻ q, ∫⁻ ω, ‖K (q, ω)‖ₑ ∂P ∂(ν.prod ν)
      ≤ (∫⁻ q, ‖w₁ (q.1.1 - q.1.2)‖ₑ * ‖w₂ (q.2.1 - q.2.2)‖ₑ ∂(ν.prod ν)) * ENNReal.ofReal C4 :=
        (lintegral_mono hslice).trans_eq
          (lintegral_mul_const _ ((hm1.comp measurable_fst).mul (hm2.comp measurable_snd)))
    _ = ((∫⁻ p, ‖w₁ (p.1 - p.2)‖ₑ ∂ν) * (∫⁻ p, ‖w₂ (p.1 - p.2)‖ₑ ∂ν)) * ENNReal.ofReal C4 := by
        have hfm : AEMeasurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
            ‖w₁ (q.1.1 - q.1.2)‖ₑ * ‖w₂ (q.2.1 - q.2.2)‖ₑ) (ν.prod ν) :=
          ((hm1.comp measurable_fst).mul (hm2.comp measurable_snd)).aemeasurable
        congr 1; rw [lintegral_prod _ hfm]
        have hinner (p : ℝ × ℝ) :
            (∫⁻ q : ℝ × ℝ, ‖w₁ (p.1 - p.2)‖ₑ * ‖w₂ (q.1 - q.2)‖ₑ ∂ν) =
              ‖w₁ (p.1 - p.2)‖ₑ * ∫⁻ q : ℝ × ℝ, ‖w₂ (q.1 - q.2)‖ₑ ∂ν :=
          lintegral_const_mul _ hm2
        simp_rw [hinner]; exact lintegral_mul_const _ hm1
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (hw_lt hw₁_m hw₁_int) (hw_lt hw₂_m hw₂_int))
        ENNReal.ofReal_lt_top

/-- $L^2(\mathbf{P})$ membership of `heSingle` for any measurable lag weight $w$ with
$(1 - u)|w(u)| \in L^1([0, 1))$ and $f, g \in L^4(\mu)$. -/
theorem memLp_two_heSingle_of_integrableOn_one_sub_mul_abs
    (D : StationaryItoDiffusion μ ℱ W P)
    {w : ℝ → ℝ} (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw_int : IntegrableOn (fun u ↦ (1 - u) * |w u|) (Ico 0 1) volume)
    {f g : 𝒳 → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) {T : ℝ} (hT : 0 < T) :
    MemLp (heSingle D w f g T) 2 P := by
  have := D.isProbabilityMeasure
  have hf2 : MemLp f 2 μ := hf.mono_exponent (by norm_num)
  have hg2 : MemLp g 2 μ := hg.mono_exponent (by norm_num)
  obtain ⟨hH_int, hae⟩ := heSingle_ae_eq_unitTriangle_integral D hw_m hw_int hf2 hg2 hT
  let w₀ : ℝ → ℝ := hw_m.mk w; let f' : 𝒳 → ℝ := (hf2.toLp f : 𝒳 → ℝ)
  let g' : 𝒳 → ℝ := (hg2.toLp g : 𝒳 → ℝ)
  let H : (ℝ × ℝ) × Ω → ℝ := fun x ↦
    w₀ (x.1.1 - x.1.2) * f' (D.traj (x.1.2 * T).toNNReal x.2) *
      g' (D.traj (x.1.1 * T).toNNReal x.2)
  have hsm : AEStronglyMeasurable (fun ω ↦ T * ∫ p in unitTriangle, H (p, ω)) P :=
    hH_int.integral_prod_right.aestronglyMeasurable.const_mul T
  have hw₀_int := integrable_one_sub_mul_abs_mk hw_m hw_int
  have hK := (integrable_bilinear_triangle_kernel D hw_m.measurable_mk hw_m.measurable_mk
    hw₀_int hw₀_int (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
    (hf.ae_eq hf2.coeFn_toLp.symm) (hg.ae_eq hg2.coeFn_toLp.symm) (T := T)).abs
  refine ((memLp_two_iff_integrable_sq hsm).mpr ?_).ae_eq hae.symm
  refine (hK.integral_prod_right.const_mul (T ^ 2)).mono' (hsm.pow 2) ?_
  filter_upwards [hH_int.prod_left_ae] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg T)
  have hsq : (∫ p in unitTriangle, |H (p, ω)|) ^ 2 =
      ∫ q, |H (q.1, ω) * H (q.2, ω)| ∂((volume.restrict unitTriangle).prod
        (volume.restrict unitTriangle)) := by
    simp_rw [abs_mul]
    rw [integral_prod _ (hω.abs.mul_prod hω.abs)]
    dsimp only [H, w₀, f', g']
    simp_rw [integral_const_mul, integral_mul_const, sq]
  rw [← hsq, ← sq_abs (∫ p in unitTriangle, H (p, ω))]
  exact pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs 2

/-- Almost-sure additivity of `heSingle` in the lag weight $w$. -/
theorem heSingle_add_ae_eq (D : StationaryItoDiffusion μ ℱ W P)
    {w₁ w₂ : ℝ → ℝ}
    (hw₁_m : AEStronglyMeasurable w₁ (volume.restrict (Ico 0 1)))
    (hw₂_m : AEStronglyMeasurable w₂ (volume.restrict (Ico 0 1)))
    (hw₁_int : IntegrableOn (fun u ↦ (1 - u) * |w₁ u|) (Ico 0 1) volume)
    (hw₂_int : IntegrableOn (fun u ↦ (1 - u) * |w₂ u|) (Ico 0 1) volume)
    {f g : 𝒳 → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {T : ℝ} (hT : 0 < T) :
    heSingle D (fun u ↦ w₁ u + w₂ u) f g T =ᵐ[P]
      fun ω ↦ heSingle D w₁ f g T ω + heSingle D w₂ f g T ω := by
  have := D.isProbabilityMeasure
  have hsum_int : IntegrableOn (fun u ↦ (1 - u) * |w₁ u + w₂ u|) (Ico 0 1) volume := by
    refine (hw₁_int.add hw₂_int).mono'
      (((continuousOn_const.sub continuousOn_id).aestronglyMeasurable measurableSet_Ico).mul
        (continuous_abs.comp_aestronglyMeasurable (hw₁_m.add hw₂_m))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hu.2.le) (abs_nonneg _))]
    simpa [Pi.add_apply, mul_add] using
      mul_le_mul_of_nonneg_left (abs_add_le (w₁ u) (w₂ u)) (sub_nonneg.mpr hu.2.le)
  obtain ⟨hH₁, hae₁⟩ := heSingle_ae_eq_unitTriangle_integral D hw₁_m hw₁_int hf hg hT
  obtain ⟨hH₂, hae₂⟩ := heSingle_ae_eq_unitTriangle_integral D hw₂_m hw₂_int hf hg hT
  obtain ⟨hHs, haes⟩ := heSingle_ae_eq_unitTriangle_integral D (hw₁_m.add hw₂_m) hsum_int hf hg hT
  have hmk_ae : (hw₁_m.add hw₂_m).mk (w₁ + w₂) =ᵐ[volume.restrict (Ico 0 1)]
      fun u ↦ hw₁_m.mk w₁ u + hw₂_m.mk w₂ u :=
    (hw₁_m.add hw₂_m).ae_eq_mk.symm.trans (hw₁_m.ae_eq_mk.add hw₂_m.ae_eq_mk)
  filter_upwards [hae₁, hae₂, haes, hH₁.prod_left_ae, hH₂.prod_left_ae] with ω h1 h2 hs hi1 hi2
  have hadd_i := integral_add hi1 hi2
  change heSingle D (w₁ + w₂) f g T ω = _
  rw [h1, h2, hs, ← mul_add, ← hadd_i]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [ae_unitTriangle_sub_of_ae_Ico hmk_ae] with p hp
  rw [hp]; ring

/-- Exact expectation identity for `heSingle` under $(1 - u)|w(u)| \in L^1([0, 1))$. -/
theorem integral_heSingle_eq_of_integrableOn_one_sub_mul_abs
    (D : StationaryItoDiffusion μ ℱ W P)
    {w : ℝ → ℝ} (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw_int : IntegrableOn (fun u ↦ (1 - u) * |w u|) (Ico 0 1) volume)
    {f g : 𝒳 → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {T : ℝ} (hT : 0 < T) :
    ∫ ω, heSingle D w f g T ω ∂P =
      T * ∫ u in (0 : ℝ)..1,
        (1 - u) * w u * ⟪hf.toLp f, D.semigroup (u * T).toNNReal (hg.toLp g)⟫_ℝ := by
  have := D.isProbabilityMeasure
  obtain ⟨hH_int, hae⟩ := heSingle_ae_eq_unitTriangle_integral D hw_m hw_int hf hg hT
  let w₀ : ℝ → ℝ := hw_m.mk w; let f' : 𝒳 → ℝ := (hf.toLp f : 𝒳 → ℝ)
  let g' : 𝒳 → ℝ := (hg.toLp g : 𝒳 → ℝ)
  let H : (ℝ × ℝ) × Ω → ℝ := fun x ↦
    w₀ (x.1.1 - x.1.2) * f' (D.traj (x.1.2 * T).toNNReal x.2) *
      g' (D.traj (x.1.1 * T).toNNReal x.2)
  rw [integral_congr_ae hae, integral_const_mul, ← integral_prod_symm H hH_int,
    integral_prod H hH_int]
  congr 1
  let c : ℝ → ℝ := fun u ↦ ⟪hf.toLp f, D.semigroup (u * T).toNNReal (hg.toLp g)⟫_ℝ
  have hc_cont : Continuous c :=
    Continuous.inner continuous_const
      ((Continuous.congr
        (D.semigroup.toStronglyContinuousSemigroup.continuous_realOperator_apply (hg.toLp g))
        fun t ↦ by
          rw [StronglyContinuousSemigroup.realOperator_def,
            ContractionSemigroup.toStronglyContinuousSemigroup_apply]
          : Continuous fun t : ℝ ↦ D.semigroup t.toNNReal (hg.toLp g)).comp
        (continuous_id.mul_const T : Continuous fun u : ℝ ↦ u * T))
  have hslice : ∀ p ∈ unitTriangle, ∫ ω, H (p, ω) ∂P = w₀ (p.1 - p.2) * c (p.1 - p.2) := by
    intro p hp
    rw [show (fun ω ↦ H (p, ω)) = fun ω ↦ w₀ (p.1 - p.2) * (f' (D.traj (p.2 * T).toNNReal ω) *
        g' (D.traj (p.1 * T).toNNReal ω)) from funext fun _ ↦ mul_assoc _ _ _,
      integral_const_mul]
    congr 1
    have hle : (p.2 * T).toNNReal ≤ (p.1 * T).toNNReal :=
      Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right hp.2.1.le hT.le)
    rw [D.integral_traj_mul_eq_inner_semigroup hle (Lp.memLp _) (Lp.memLp _)]
    have hsub : (p.1 * T).toNNReal - (p.2 * T).toNNReal = ((p.1 - p.2) * T).toNNReal := by
      have hadd := Real.toNNReal_add (mul_nonneg hp.1.le hT.le)
        (mul_nonneg (sub_nonneg.mpr hp.2.1.le) hT.le)
      rw [show p.2 * T + (p.1 - p.2) * T = p.1 * T by ring] at hadd
      rw [hadd, add_tsub_cancel_left]
    rw [hsub]; congr 1
    · exact Lp.ext_iff.mpr (Lp.memLp (hf.toLp f)).coeFn_toLp
    · congr 1; exact Lp.ext_iff.mpr (Lp.memLp (hg.toLp g)).coeFn_toLp
  rw [setIntegral_congr_fun measurableSet_unitTriangle hslice]
  have hwc_m : Measurable fun u ↦ w₀ u * c u := hw_m.measurable_mk.mul hc_cont.measurable
  have hφ_int : IntegrableOn (fun u ↦ (1 - u) * |w₀ u * c u|) (Ico 0 1) volume := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont.continuousOn
    refine ((integrable_one_sub_mul_abs_mk hw_m hw_int).const_mul (max M 0)).mono'
      (((continuousOn_const.sub continuousOn_id).aestronglyMeasurable measurableSet_Ico).mul
        (continuous_abs.measurable.comp hwc_m).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hu.2.le) (abs_nonneg _)), abs_mul]
    have hcM : |c u| ≤ max M 0 :=
      (Real.norm_eq_abs _ ▸ hM u (Ico_subset_Icc_self hu)).trans (le_max_left _ _)
    calc (1 - u) * (|w₀ u| * |c u|) ≤ (1 - u) * (|w₀ u| * max M 0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcM (abs_nonneg _))
            (sub_nonneg.mpr hu.2.le)
      _ = max M 0 * ((1 - u) * |w₀ u|) := by ring
  rw [(integral_unitTriangle_sub hwc_m hφ_int).2,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
    (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ico_self hw_m.ae_eq_mk)] with u hu hmem
  dsimp only [w₀]; rw [← hu hmem]; ring

/-- Bilinear four-fold Fubini bound for
$|\mathbf{E}[\widehat{\rho}^{\mathrm{HE}}_{1, T}(w_1)\widehat{\rho}^{\mathrm{HE}}_{1, T}(w_2)]|$
using four-point Markov decay. -/
theorem abs_integral_heSingle_mul_heSingle_le
    (D : StationaryItoDiffusion μ ℱ W P) {L4 lam4 : ℝ}
    (hdec4 : SemigroupDecayL4 D L4 lam4)
    {w₁ w₂ : ℝ → ℝ}
    (hw₁_m : AEStronglyMeasurable w₁ (volume.restrict (Ico 0 1)))
    (hw₂_m : AEStronglyMeasurable w₂ (volume.restrict (Ico 0 1)))
    (hw₁_int : IntegrableOn (fun u ↦ (1 - u) * |w₁ u|) (Ico 0 1) volume)
    (hw₂_int : IntegrableOn (fun u ↦ (1 - u) * |w₂ u|) (Ico 0 1) volume)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ) {T : ℝ} (hT : 0 < T) :
    |∫ ω, heSingle D w₁ f g T ω * heSingle D w₂ f g T ω ∂P| ≤
      L4 ^ 2 * (eLpNorm f 4 μ).toReal ^ 2 * (eLpNorm g 4 μ).toReal ^ 2 *
        (T ^ 2 * ∫ x, |hw₁_m.mk w₁ (x.1.1 - x.1.2)| * |hw₂_m.mk w₂ (x.2.1 - x.2.2)| *
            max (Real.exp (-lam4 * T * |x.1.2 - x.2.2| - lam4 * T * |x.1.1 - x.2.1|))
              (Real.exp (-lam4 * T * |x.1.1 - x.1.2| - lam4 * T * |x.2.1 - x.2.2|))
          ∂((volume.restrict unitTriangle).prod (volume.restrict unitTriangle))) := by
  have := D.isProbabilityMeasure
  have hf2 : MemLp f 2 μ := hf.to_two.memLp; have hg2 : MemLp g 2 μ := hg.to_two.memLp
  obtain ⟨hH₁_int, hae₁⟩ := heSingle_ae_eq_unitTriangle_integral D hw₁_m hw₁_int hf2 hg2 hT
  obtain ⟨hH₂_int, hae₂⟩ := heSingle_ae_eq_unitTriangle_integral D hw₂_m hw₂_int hf2 hg2 hT
  let w₁' : ℝ → ℝ := hw₁_m.mk w₁; let w₂' : ℝ → ℝ := hw₂_m.mk w₂
  let f' : 𝒳 → ℝ := (hf2.toLp f : 𝒳 → ℝ); let g' : 𝒳 → ℝ := (hg2.toLp g : 𝒳 → ℝ)
  let ν : Measure (ℝ × ℝ) := volume.restrict unitTriangle
  let K : ((ℝ × ℝ) × (ℝ × ℝ)) × Ω → ℝ := fun x ↦
    (w₁' (x.1.1.1 - x.1.1.2) * f' (D.traj (x.1.1.2 * T).toNNReal x.2) *
      g' (D.traj (x.1.1.1 * T).toNNReal x.2)) *
    (w₂' (x.1.2.1 - x.1.2.2) * f' (D.traj (x.1.2.2 * T).toNNReal x.2) *
      g' (D.traj (x.1.2.1 * T).toNNReal x.2))
  have hK_int : Integrable K ((ν.prod ν).prod P) :=
    integrable_bilinear_triangle_kernel D hw₁_m.measurable_mk hw₂_m.measurable_mk
      (integrable_one_sub_mul_abs_mk hw₁_m hw₁_int) (integrable_one_sub_mul_abs_mk hw₂_m hw₂_int)
      (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
      (hf.memLp.ae_eq hf2.coeFn_toLp.symm) (hg.memLp.ae_eq hg2.coeFn_toLp.symm)
  have hprod_ae : (fun ω ↦ heSingle D w₁ f g T ω * heSingle D w₂ f g T ω) =ᵐ[P]
      fun ω ↦ T ^ 2 * ∫ x, K (x, ω) ∂(ν.prod ν) := by
    filter_upwards [hae₁, hae₂, hH₁_int.prod_left_ae, hH₂_int.prod_left_ae] with ω h1 h2 hi1 hi2
    rw [h1, h2, integral_prod _ (hi1.mul_prod hi2)]
    have hpull : (∫ x : ℝ × ℝ, ∫ y : ℝ × ℝ,
        (w₁' (x.1 - x.2) * f' (D.traj (x.2 * T).toNNReal ω) * g' (D.traj (x.1 * T).toNNReal ω)) *
        (w₂' (y.1 - y.2) * f' (D.traj (y.2 * T).toNNReal ω) * g' (D.traj (y.1 * T).toNNReal ω))
          ∂ν ∂ν) =
      (∫ x : ℝ × ℝ, w₁' (x.1 - x.2) * f' (D.traj (x.2 * T).toNNReal ω) *
          g' (D.traj (x.1 * T).toNNReal ω) ∂ν) *
        (∫ y : ℝ × ℝ, w₂' (y.1 - y.2) * f' (D.traj (y.2 * T).toNNReal ω) *
          g' (D.traj (y.1 * T).toNNReal ω) ∂ν) := by
      simp_rw [integral_const_mul, integral_mul_const]
    dsimp only [K]; rw [hpull]; ring
  rw [integral_congr_ae hprod_ae, integral_const_mul, abs_mul, abs_of_nonneg (sq_nonneg T),
    ← integral_prod_symm K hK_int, integral_prod K hK_int]
  let C : ℝ := L4 ^ 2 * (eLpNorm f 4 μ).toReal ^ 2 * (eLpNorm g 4 μ).toReal ^ 2
  let M : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x ↦
    max (Real.exp (-lam4 * T * |x.1.2 - x.2.2| - lam4 * T * |x.1.1 - x.2.1|))
      (Real.exp (-lam4 * T * |x.1.1 - x.1.2| - lam4 * T * |x.2.1 - x.2.2|))
  have hw₁_tri : Integrable (fun p : ℝ × ℝ ↦ |w₁' (p.1 - p.2)|) ν :=
    (integral_unitTriangle_sub (continuous_abs.measurable.comp hw₁_m.measurable_mk)
      (by simpa only [Function.comp_apply, abs_abs] using
        integrable_one_sub_mul_abs_mk hw₁_m hw₁_int)).1
  have hw₂_tri : Integrable (fun p : ℝ × ℝ ↦ |w₂' (p.1 - p.2)|) ν :=
    (integral_unitTriangle_sub (continuous_abs.measurable.comp hw₂_m.measurable_mk)
      (by simpa only [Function.comp_apply, abs_abs] using
        integrable_one_sub_mul_abs_mk hw₂_m hw₂_int)).1
  have hM_cont : Continuous M :=
    (Real.continuous_exp.comp ((continuous_const.mul ((continuous_snd.comp continuous_fst).sub
        (continuous_snd.comp continuous_snd)).abs).sub (continuous_const.mul
        ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).abs))).max
      (Real.continuous_exp.comp ((continuous_const.mul ((continuous_fst.comp continuous_fst).sub
        (continuous_snd.comp continuous_fst)).abs).sub (continuous_const.mul
        ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)).abs)))
  have hM_int : Integrable (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦
      |w₁' (x.1.1 - x.1.2)| * |w₂' (x.2.1 - x.2.2)| * M x) (ν.prod ν) :=
    (hw₁_tri.mul_prod hw₂_tri).mono'
      ((hw₁_tri.mul_prod hw₂_tri).aestronglyMeasurable.mul hM_cont.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        have hM1 : M x ≤ 1 := by
          refine max_le (Real.exp_le_one_iff.mpr ?_) (Real.exp_le_one_iff.mpr ?_)
          · have h1 := mul_nonneg (mul_nonneg hdec4.lam4_pos.le hT.le) (abs_nonneg (x.1.2 - x.2.2))
            have h2 := mul_nonneg (mul_nonneg hdec4.lam4_pos.le hT.le) (abs_nonneg (x.1.1 - x.2.1))
            linarith
          · have h1 := mul_nonneg (mul_nonneg hdec4.lam4_pos.le hT.le) (abs_nonneg (x.1.1 - x.1.2))
            have h2 := mul_nonneg (mul_nonneg hdec4.lam4_pos.le hT.le) (abs_nonneg (x.2.1 - x.2.2))
            linarith
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
          (le_max_of_le_left (Real.exp_nonneg _)))]
        exact mul_le_of_le_one_right (by positivity) hM1)
  have hmono : |∫ x, ∫ ω, K (x, ω) ∂P ∂(ν.prod ν)| ≤
      C * ∫ x, |w₁' (x.1.1 - x.1.2)| * |w₂' (x.2.1 - x.2.2)| * M x ∂(ν.prod ν) := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    refine integral_mono_ae hK_int.integral_prod_left.abs (hM_int.const_mul C) ?_
    have hmem : ∀ᵐ x ∂(ν.prod ν), x.1 ∈ unitTriangle ∧ x.2 ∈ unitTriangle := by
      have hpr : ν.prod ν = (volume.prod volume).restrict (unitTriangle ×ˢ unitTriangle) := by
        rw [Measure.prod_restrict]
      rw [hpr]
      exact ae_restrict_mem (measurableSet_unitTriangle.prod measurableSet_unitTriangle)
    filter_upwards [hmem] with ⟨p, q⟩ ⟨hp, hq⟩
    have hK_eq : (fun ω ↦ K ((p, q), ω)) =ᵐ[P] fun ω ↦ (w₁' (p.1 - p.2) * w₂' (q.1 - q.2)) *
        (f (D.traj (p.2 * T).toNNReal ω) * f (D.traj (q.2 * T).toNNReal ω) *
          g (D.traj (p.1 * T).toNNReal ω) * g (D.traj (q.1 * T).toNNReal ω)) := by
      filter_upwards [D.ae_eq_traj_of_ae_eq (p.2 * T).toNNReal hf2.coeFn_toLp,
        D.ae_eq_traj_of_ae_eq (q.2 * T).toNNReal hf2.coeFn_toLp,
        D.ae_eq_traj_of_ae_eq (p.1 * T).toNNReal hg2.coeFn_toLp,
        D.ae_eq_traj_of_ae_eq (q.1 * T).toNNReal hg2.coeFn_toLp] with ω h1 h2 h3 h4
      dsimp only [K, f', g']; rw [h1, h2, h3, h4]; ring
    rw [integral_congr_ae hK_eq, integral_const_mul, abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left
      (abs_integral_four_point_scaled_le D hdec4 hf hg hT.le hp.1.le hp.2.1.le hq.1.le hq.2.1.le)
      (by positivity)).trans_eq (by dsimp only [C, M]; ring)
  exact (mul_le_mul_of_nonneg_left hmono (sq_nonneg T)).trans_eq (by ring)

end TriangleFubini

/-! ### 3. Sharp repaired Lemma A.1 (`\label{lemma:regularity_asym_var}`) -/

section LemmaA1

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma integral_exp_neg_abs_le {a t : ℝ} (ha : 0 < a) (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..1, Real.exp (-a * |t - s|)) ≤ 2 / a := by
  have hc : Continuous fun s : ℝ ↦ Real.exp (-a * |t - s|) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id).abs)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := t)
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t 1)]
  have hprim (b : ℝ) (hb : 0 ≤ b) : (∫ u in (0 : ℝ)..b, Real.exp (-a * u)) ≤ 1 / a := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) b, HasDerivAt (fun x ↦ -a⁻¹ * Real.exp (-a * x))
        (Real.exp (-a * u)) u := fun u _ ↦
      (((Real.hasDerivAt_exp (-a * u)).comp u
        ((hasDerivAt_id u).const_mul (-a))).const_mul (-a⁻¹)).congr_deriv (by field_simp [ha.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 b)]
    simp only [mul_zero, Real.exp_zero, mul_one]
    have hexp : 0 ≤ a⁻¹ * Real.exp (-a * b) := by positivity
    linarith [show 1 / a = a⁻¹ by rw [one_div]]
  have h1 : (∫ s in (0 : ℝ)..t, Real.exp (-a * |t - s|)) ≤ 1 / a := by
    rw [intervalIntegral.integral_congr (g := fun s ↦ Real.exp (-a * (t - s))) fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs; rw [abs_of_nonneg (sub_nonneg.mpr hs.2)],
      intervalIntegral.integral_comp_sub_left (fun u ↦ Real.exp (-a * u)) t, sub_self, sub_zero]
    exact hprim t ht.1
  have h2 : (∫ s in t..1, Real.exp (-a * |t - s|)) ≤ 1 / a := by
    rw [intervalIntegral.integral_congr (g := fun s ↦ Real.exp (-a * (s - t))) fun s hs ↦ by
        rw [uIcc_of_le ht.2] at hs; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1)],
      intervalIntegral.integral_comp_sub_right (fun u ↦ Real.exp (-a * u)) t, sub_self]
    exact hprim (1 - t) (sub_nonneg.mpr ht.2)
  linarith [show 1 / a + 1 / a = 2 / a by ring]

private lemma integral_unitTriangle_exp_abs_le {a : ℝ} (ha : 0 < a)
    {p : ℝ × ℝ} (hp : p ∈ unitTriangle) :
    (∫ q in unitTriangle, Real.exp (-a * |p.2 - q.2| - a * |p.1 - q.1|)) ≤ 4 / a ^ 2 := by
  have hsub : unitTriangle ⊆ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := fun q hq ↦
    ⟨⟨hq.1.trans hq.2.1, hq.2.2.le⟩, ⟨hq.1, (hq.2.1.trans hq.2.2).le⟩⟩
  have hbox_int : IntegrableOn (fun q : ℝ × ℝ ↦ Real.exp (-a * |p.2 - q.2| - a * |p.1 - q.1|))
      (Ioc 0 1 ×ˢ Ioc 0 1) volume :=
    ((Real.continuous_exp.comp (((continuous_const.mul
      (continuous_const.sub continuous_snd).abs).sub (continuous_const.mul
      (continuous_const.sub continuous_fst).abs)))).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hmono : (∫ q in unitTriangle, Real.exp (-a * |p.2 - q.2| - a * |p.1 - q.1|)) ≤
      ∫ q in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, Real.exp (-a * |p.2 - q.2| - a * |p.1 - q.1|) :=
    setIntegral_mono_set hbox_int (.of_forall fun _ ↦ Real.exp_nonneg _)
      (Eventually.of_forall fun _ hx ↦ hsub hx)
  have hbox_prod : Integrable (fun q : ℝ × ℝ ↦ Real.exp (-a * |p.2 - q.2| - a * |p.1 - q.1|))
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hprod : (∫ q in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
        Real.exp (-a * |p.2 - q.2| - a * |p.1 - q.1|)) =
      (∫ τ in (0 : ℝ)..1, Real.exp (-a * |p.1 - τ|)) *
        (∫ ς in (0 : ℝ)..1, Real.exp (-a * |p.2 - ς|)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hbox_prod,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    have hfac (τ ς : ℝ) : Real.exp (-a * |p.2 - ς| - a * |p.1 - τ|) =
        Real.exp (-a * |p.1 - τ|) * Real.exp (-a * |p.2 - ς|) := by
      rw [← Real.exp_add]; congr 1; ring
    simp_rw [hfac, integral_const_mul, integral_mul_const]
  rw [hprod] at hmono
  refine hmono.trans ((mul_le_mul
    (integral_exp_neg_abs_le ha ⟨(hp.1.trans hp.2.1).le, hp.2.2.le⟩)
    (integral_exp_neg_abs_le ha ⟨hp.1.le, (hp.2.1.trans hp.2.2).le⟩)
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.exp_nonneg _)
    (by positivity)).trans_eq (by ring))

/-- Explicit nonasymptotic $L^2(\mathbf{P})$ bound for `heSingle` for any measurable lag weight $w$
with $\zeta_w < \infty$, $f, g \in L^4_0(\mu)$, and $T > 0$:
$\mathbf{E}[(\widehat{\rho}^{\mathrm{HE}}_{1, T})^2] \le
L_4^2 \|f\|_{L^4}^2 \|g\|_{L^4}^2 \bigl((T \int_0^1 |w(u)|(1-u)e^{-\lambda_4 T u}\,\mathrm{d}u)^2
+ \frac{4}{\lambda_4^2}\zeta_w\bigr)$. -/
theorem integral_sq_heSingle_le
    (D : StationaryItoDiffusion μ ℱ W P) {L4 lam4 : ℝ}
    (hdec4 : SemigroupDecayL4 D L4 lam4)
    {w : ℝ → ℝ} (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw_fin : heWeightFactorENNReal w < ⊤)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ) {T : ℝ} (hT : 0 < T) :
    ∫ ω, (heSingle D w f g T ω) ^ 2 ∂P ≤
      L4 ^ 2 * (eLpNorm f 4 μ).toReal ^ 2 * (eLpNorm g 4 μ).toReal ^ 2 *
        ((T * ∫ u in (0 : ℝ)..1, |w u| * (1 - u) * Real.exp (-lam4 * T * u)) ^ 2 +
          (4 / lam4 ^ 2) * heWeightFactor w) := by
  have hw_sq := integrableOn_one_sub_mul_sq_of_heWeightFactorENNReal_lt_top hw_m hw_fin
  have hw_abs := integrableOn_one_sub_mul_abs_of_heWeightFactorENNReal_lt_top hw_m hw_fin
  let w₀ : ℝ → ℝ := hw_m.mk w
  have hw₀_m : Measurable w₀ := hw_m.measurable_mk
  have hw₀_abs := integrable_one_sub_mul_abs_mk hw_m hw_abs
  have hw₀_sq : IntegrableOn (fun u ↦ (1 - u) * (w₀ u) ^ 2) (Ico 0 1) volume :=
    Integrable.congr hw_sq (hw_m.ae_eq_mk.mono fun _ h ↦ by dsimp only; rw [h])
  let ν : Measure (ℝ × ℝ) := volume.restrict unitTriangle
  have hw₀_tri_abs : Integrable (fun p : ℝ × ℝ ↦ |w₀ (p.1 - p.2)|) ν :=
    (integral_unitTriangle_sub (continuous_abs.measurable.comp hw₀_m)
      (by simpa only [Function.comp_apply, abs_abs] using hw₀_abs)).1
  have hw₀_tri_sq_pair := integral_unitTriangle_sub (hw₀_m.pow_const 2)
    (by simpa only [abs_sq] using hw₀_sq)
  let C : ℝ := L4 ^ 2 * (eLpNorm f 4 μ).toReal ^ 2 * (eLpNorm g 4 μ).toReal ^ 2
  have hC0 : 0 ≤ C := by positivity
  let K₁ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x ↦
    Real.exp (-lam4 * T * |x.1.2 - x.2.2| - lam4 * T * |x.1.1 - x.2.1|)
  let K₂ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x ↦
    Real.exp (-lam4 * T * |x.1.1 - x.1.2| - lam4 * T * |x.2.1 - x.2.2|)
  have hK₁_cont : Continuous K₁ := Real.continuous_exp.comp
    ((continuous_const.mul ((continuous_snd.comp continuous_fst).sub
      (continuous_snd.comp continuous_snd)).abs).sub
      (continuous_const.mul ((continuous_fst.comp continuous_fst).sub
        (continuous_fst.comp continuous_snd)).abs))
  have hK₂_cont : Continuous K₂ := Real.continuous_exp.comp
    ((continuous_const.mul ((continuous_fst.comp continuous_fst).sub
      (continuous_snd.comp continuous_fst)).abs).sub
      (continuous_const.mul ((continuous_fst.comp continuous_snd).sub
        (continuous_snd.comp continuous_snd)).abs))
  have hK_le (a b : ℝ) : Real.exp (-lam4 * T * |a| - lam4 * T * |b|) ≤ 1 := Real.exp_le_one_iff.mpr
    (by have := mul_nonneg (mul_nonneg hdec4.lam4_pos.le hT.le) (abs_nonneg a)
        have := mul_nonneg (mul_nonneg hdec4.lam4_pos.le hT.le) (abs_nonneg b); linarith)
  have hK₁_le_one (x : (ℝ × ℝ) × (ℝ × ℝ)) : K₁ x ≤ 1 := hK_le _ _
  have hK₂_le_one (x : (ℝ × ℝ) × (ℝ × ℝ)) : K₂ x ≤ 1 := hK_le _ _
  have hI_int {K : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hc : Continuous K) (hnn : ∀ x, 0 ≤ K x)
      (hle : ∀ x, K x ≤ 1) : Integrable (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦
        |w₀ (x.1.1 - x.1.2)| * |w₀ (x.2.1 - x.2.2)| * K x) (ν.prod ν) :=
    (hw₀_tri_abs.mul_prod hw₀_tri_abs).mono'
      ((hw₀_tri_abs.mul_prod hw₀_tri_abs).aestronglyMeasurable.mul hc.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hnn x))]
        exact mul_le_of_le_one_right (by positivity) (hle x))
  have hI1_int := hI_int hK₁_cont (fun _ ↦ Real.exp_nonneg _) hK₁_le_one
  have hI2_int := hI_int hK₂_cont (fun _ ↦ Real.exp_nonneg _) hK₂_le_one
  have hmax_int : Integrable (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦
      |w₀ (x.1.1 - x.1.2)| * |w₀ (x.2.1 - x.2.2)| * max (K₁ x) (K₂ x)) (ν.prod ν) :=
    (hI1_int.add hI2_int).mono'
      ((hw₀_tri_abs.mul_prod hw₀_tri_abs).aestronglyMeasurable.mul
        (hK₁_cont.max hK₂_cont).aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
          (le_max_of_le_left (Real.exp_nonneg _)))]
        have hm : max (K₁ x) (K₂ x) ≤ K₁ x + K₂ x := max_le
          (le_add_of_nonneg_right (Real.exp_nonneg _)) (le_add_of_nonneg_left (Real.exp_nonneg _))
        exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (mul_add _ _ _))
  have hsplit : (∫ x, |w₀ (x.1.1 - x.1.2)| * |w₀ (x.2.1 - x.2.2)| * max (K₁ x) (K₂ x) ∂(ν.prod ν)) ≤
      (∫ x, |w₀ (x.1.1 - x.1.2)| * |w₀ (x.2.1 - x.2.2)| * K₁ x ∂(ν.prod ν)) +
      (∫ x, |w₀ (x.1.1 - x.1.2)| * |w₀ (x.2.1 - x.2.2)| * K₂ x ∂(ν.prod ν)) := by
    rw [← integral_add hI1_int hI2_int]
    refine integral_mono hmax_int (hI1_int.add hI2_int) fun x ↦ ?_
    have hm : max (K₁ x) (K₂ x) ≤ K₁ x + K₂ x := max_le
      (le_add_of_nonneg_right (Real.exp_nonneg _)) (le_add_of_nonneg_left (Real.exp_nonneg _))
    exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (mul_add _ _ _)
  have hA1 : T ^ 2 * ∫ x, |w₀ (x.1.1 - x.1.2)| * |w₀ (x.2.1 - x.2.2)| * K₁ x ∂(ν.prod ν) ≤
      (4 / lam4 ^ 2) * heWeightFactor w := by
    have hfin_ν : IsFiniteMeasure ν := by
      have hsub : unitTriangle ⊆ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := fun q hq ↦
        ⟨⟨hq.1.trans hq.2.1, hq.2.2.le⟩, ⟨hq.1, (hq.2.1.trans hq.2.2).le⟩⟩
      refine ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono (μ := volume) hsub).trans_lt
          (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]; norm_num)⟩
    have hsq_K1 : Integrable (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ (w₀ (x.1.1 - x.1.2)) ^ 2 * K₁ x)
        (ν.prod ν) :=
      (hw₀_tri_sq_pair.1.comp_fst ν).mono' (((hw₀_m.comp ((measurable_fst.comp
        measurable_fst).sub (measurable_snd.comp measurable_fst))).pow_const 2).mul
        hK₁_cont.measurable).aestronglyMeasurable (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
          exact mul_le_of_le_one_right (sq_nonneg _) (hK₁_le_one x))
    have hswap : ∫ x, (w₀ (x.2.1 - x.2.2)) ^ 2 * K₁ x ∂(ν.prod ν) =
        ∫ x, (w₀ (x.1.1 - x.1.2)) ^ 2 * K₁ x ∂(ν.prod ν) := by
      rw [← (Measure.measurePreserving_swap (μ := ν) (ν := ν)).integral_comp'
        (f := MeasurableEquiv.prodComm)
        (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ (w₀ (x.1.1 - x.1.2)) ^ 2 * K₁ x)]
      refine integral_congr_ae (.of_forall fun ⟨p, q⟩ ↦ ?_)
      change (w₀ (q.1 - q.2)) ^ 2 * K₁ (p, q) = (w₀ (q.1 - q.2)) ^ 2 * K₁ (q, p)
      congr 1; dsimp only [K₁]; rw [abs_sub_comm p.2 q.2, abs_sub_comm p.1 q.1]
    have hsq_K1_2 : Integrable (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ (w₀ (x.2.1 - x.2.2)) ^ 2 * K₁ x)
        (ν.prod ν) := ((Measure.measurePreserving_swap (μ := ν)
      (ν := ν)).integrable_comp_of_integrable hsq_K1).congr (.of_forall fun ⟨p, q⟩ ↦ by
        dsimp only [Function.comp_apply, Prod.swap, K₁]
        rw [abs_sub_comm q.2 p.2, abs_sub_comm q.1 p.1])
    have hamgm : ∫ x, |w₀ (x.1.1 - x.1.2)| * |w₀ (x.2.1 - x.2.2)| * K₁ x ∂(ν.prod ν) ≤
        ∫ x, (w₀ (x.1.1 - x.1.2)) ^ 2 * K₁ x ∂(ν.prod ν) := by
      have h1 := integral_mono hI1_int ((hsq_K1.add hsq_K1_2).div_const 2) fun x ↦ by
        have h2 : |w₀ (x.1.1 - x.1.2)| * |w₀ (x.2.1 - x.2.2)| ≤
            ((w₀ (x.1.1 - x.1.2)) ^ 2 + (w₀ (x.2.1 - x.2.2)) ^ 2) / 2 := by
          nlinarith [sq_nonneg (|w₀ (x.1.1 - x.1.2)| - |w₀ (x.2.1 - x.2.2)|),
            sq_abs (w₀ (x.1.1 - x.1.2)), sq_abs (w₀ (x.2.1 - x.2.2))]
        exact (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)).trans_eq
          (by simp only [Pi.add_apply]; ring)
      have hadd := integral_add hsq_K1 hsq_K1_2
      simp only [Pi.add_apply] at h1; rw [integral_div, hadd, hswap] at h1; linarith
    have hK1_bd : ∫ x, (w₀ (x.1.1 - x.1.2)) ^ 2 * K₁ x ∂(ν.prod ν) ≤
        (4 / (lam4 * T) ^ 2) * heWeightFactor w := by
      rw [integral_prod _ hsq_K1]; simp_rw [integral_const_mul]
      have hK1_eq (p : ℝ × ℝ) : (∫ q, K₁ (p, q) ∂ν) =
          ∫ q in unitTriangle, Real.exp (-(lam4 * T) * |p.2 - q.2| - lam4 * T * |p.1 - q.1|) :=
        integral_congr_ae (.of_forall fun q ↦ by dsimp only [K₁]; congr 1; ring)
      have hle : (∫ p, (w₀ (p.1 - p.2)) ^ 2 * ∫ q, K₁ (p, q) ∂ν ∂ν) ≤
          ∫ p, (w₀ (p.1 - p.2)) ^ 2 * (4 / (lam4 * T) ^ 2) ∂ν := by
        refine integral_mono_ae
          (hsq_K1.integral_prod_left.congr
            (.of_forall fun p ↦ by dsimp only; rw [integral_const_mul]))
          (hw₀_tri_sq_pair.1.mul_const _) ?_
        filter_upwards [ae_restrict_mem measurableSet_unitTriangle] with p hp
        rw [hK1_eq p]
        exact mul_le_mul_of_nonneg_left
          (integral_unitTriangle_exp_abs_le (mul_pos hdec4.lam4_pos hT) hp) (sq_nonneg _)
      refine hle.trans_eq ?_
      rw [integral_mul_const, mul_comm, hw₀_tri_sq_pair.2, heWeightFactor_def]
      congr 1
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
        (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ico_self hw_m.ae_eq_mk)] with u hu hmem
      dsimp only [w₀]; rw [← hu hmem]
    refine (mul_le_mul_of_nonneg_left (hamgm.trans hK1_bd) (sq_nonneg T)).trans_eq ?_
    have hTne := hT.ne'; have hlamne := hdec4.lam4_pos.ne'; field_simp [hTne, hlamne]
  have hA2 : T ^ 2 * ∫ x, |w₀ (x.1.1 - x.1.2)| * |w₀ (x.2.1 - x.2.2)| * K₂ x ∂(ν.prod ν) =
      (T * ∫ u in (0 : ℝ)..1, |w u| * (1 - u) * Real.exp (-lam4 * T * u)) ^ 2 := by
    have hfac (p q : ℝ × ℝ) : |w₀ (p.1 - p.2)| * |w₀ (q.1 - q.2)| * K₂ (p, q) =
        (|w₀ (p.1 - p.2)| * Real.exp (-lam4 * T * |p.1 - p.2|)) *
          (|w₀ (q.1 - q.2)| * Real.exp (-lam4 * T * |q.1 - q.2|)) := by
      dsimp only [K₂]
      rw [show -lam4 * T * |p.1 - p.2| - lam4 * T * |q.1 - q.2| =
        (-lam4 * T * |p.1 - p.2|) + (-lam4 * T * |q.1 - q.2|) by ring, Real.exp_add]; ring
    rw [integral_prod _ hI2_int]
    simp_rw [hfac, integral_const_mul, integral_mul_const, ← sq, ← mul_pow]
    congr 2
    let φ : ℝ → ℝ := fun u ↦ |w₀ u| * Real.exp (-lam4 * T * |u|)
    have hφ_m : Measurable φ := (continuous_abs.measurable.comp hw₀_m).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).measurable
    have hφ_int : IntegrableOn (fun u ↦ (1 - u) * |φ u|) (Ico 0 1) volume := by
      refine hw₀_abs.mono'
        (((continuousOn_const.sub continuousOn_id).aestronglyMeasurable measurableSet_Ico).mul
          (continuous_abs.measurable.comp hφ_m).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hu.2.le) (abs_nonneg _)),
        abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (by
          have := mul_nonneg (mul_nonneg hdec4.lam4_pos.le hT.le) (abs_nonneg u); linarith)))
        (sub_nonneg.mpr hu.2.le)
    change ∫ p in unitTriangle, φ (p.1 - p.2) = _
    rw [(integral_unitTriangle_sub hφ_m hφ_int).2,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ico_self hw_m.ae_eq_mk)] with u hu hmem
    dsimp only [φ, w₀]; rw [← hu hmem, abs_of_nonneg hmem.1.le]; ring
  have hbil := abs_integral_heSingle_mul_heSingle_le D hdec4 hw_m hw_m hw_abs hw_abs hf hg hT
  have hsq_le : ∫ ω, (heSingle D w f g T ω) ^ 2 ∂P ≤
      C * (T ^ 2 * ∫ x, |w₀ (x.1.1 - x.1.2)| * |w₀ (x.2.1 - x.2.2)| * max (K₁ x) (K₂ x)
        ∂(ν.prod ν)) := by
    rw [integral_congr_ae (.of_forall fun _ ↦ sq _)]
    exact (le_abs_self _).trans hbil
  refine hsq_le.trans ?_
  calc C * (T ^ 2 * ∫ x, |w₀ (x.1.1 - x.1.2)| * |w₀ (x.2.1 - x.2.2)| * max (K₁ x) (K₂ x)
          ∂(ν.prod ν))
      ≤ C * (T ^ 2 * ∫ x, |w₀ (x.1.1 - x.1.2)| * |w₀ (x.2.1 - x.2.2)| * K₂ x ∂(ν.prod ν) +
          T ^ 2 * ∫ x, |w₀ (x.1.1 - x.1.2)| * |w₀ (x.2.1 - x.2.2)| * K₁ x ∂(ν.prod ν)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC0
        linarith [mul_le_mul_of_nonneg_left hsplit (sq_nonneg T)]
    _ ≤ C * ((T * ∫ u in (0 : ℝ)..1, |w u| * (1 - u) * Real.exp (-lam4 * T * u)) ^ 2 +
          (4 / lam4 ^ 2) * heWeightFactor w) := by
        rw [hA2]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hA1) hC0

private lemma limsup_le_of_eventually_le_tendsto {f g : ℝ → ℝ} {L : ℝ}
    (hnn : ∀ᶠ T in atTop, 0 ≤ f T) (hle : ∀ᶠ T in atTop, f T ≤ g T)
    (hg : Tendsto g atTop (𝓝 L)) : limsup f atTop ≤ L := by
  have hcob : IsCoboundedUnder (· ≤ ·) atTop f :=
    ⟨0, fun a ha ↦ by obtain ⟨x, hx1, hx2⟩ := (hnn.and ha).exists; exact hx1.trans hx2⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le hcob ?_
  filter_upwards [hle, hg.eventually (gt_mem_nhds (lt_add_of_pos_right L hε))] with T h1 h2
  exact h1.trans h2.le

private lemma tendsto_A2_term {w : ℝ → ℝ} {lam4 : ℝ} (hlam4 : 0 < lam4)
    (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw0 : ContinuousWithinAt w (Ico 0 1) 0) (hw_fin : heWeightFactorENNReal w < ⊤) :
    Tendsto (fun T : ℝ ↦ (T * ∫ u in (0 : ℝ)..1, |w u| * (1 - u) * Real.exp (-lam4 * T * u)) ^ 2)
      atTop (𝓝 (|w 0| ^ 2 / lam4 ^ 2)) := by
  have hw_abs := integrableOn_one_sub_mul_abs_of_heWeightFactorENNReal_lt_top hw_m hw_fin
  have hIcc_int : IntegrableOn (fun u ↦ |w u| * (1 - u)) (Icc 0 1) volume :=
    ((integrableOn_Icc_iff_integrableOn_Ico).mpr hw_abs).congr (.of_forall fun _ ↦ mul_comm _ _)
  have hcont_Ici : ContinuousWithinAt w (Ici 0) 0 := hw0.mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, zero_lt_one, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩)
  simpa only [sub_zero, mul_one, mul_pow, inv_pow, div_eq_inv_mul] using
    (tendsto_mul_integral_exp_atTop hlam4 hIcc_int
      (hcont_Ici.abs.mul (continuousWithinAt_const.sub continuousWithinAt_id))).pow 2

/-- Single-path ($K = 1$) asymptotic second-moment upper bound with the sharp prefactor
$4 / \lambda_4^2$: for $f, g \in L^4_0(\mu)$ and measurable $w$ continuous at $0$ with
$\zeta_w < \infty$, $\limsup_{T \to \infty} \mathbf{E}[(\widehat{\rho}^{\mathrm{HE}}_{1, T})^2]
\le L_4^2 \|f\|_{L^4}^2 \|g\|_{L^4}^2 (|w(0)|^2 / \lambda_4^2 + (4 / \lambda_4^2)\zeta_w)$. -/
theorem limsup_integral_sq_heSingle_le
    (D : StationaryItoDiffusion μ ℱ W P) {L4 lam4 : ℝ}
    (hdec4 : SemigroupDecayL4 D L4 lam4)
    {w : ℝ → ℝ} (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw0 : ContinuousWithinAt w (Ico 0 1) 0) (hw_fin : heWeightFactorENNReal w < ⊤)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ) :
    limsup (fun T : ℝ ↦ ∫ ω, (heSingle D w f g T ω) ^ 2 ∂P) atTop ≤
      L4 ^ 2 * (eLpNorm f 4 μ).toReal ^ 2 * (eLpNorm g 4 μ).toReal ^ 2 *
        (|w 0| ^ 2 / lam4 ^ 2 + (4 / lam4 ^ 2) * heWeightFactor w) :=
  limsup_le_of_eventually_le_tendsto (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ integral_sq_heSingle_le D hdec4 hw_m hw_fin hf hg
      hT) (((tendsto_A2_term hdec4.lam4_pos hw_m hw0 hw_fin).add
      (tendsto_const_nhds (x := (4 / lam4 ^ 2) * heWeightFactor w))).const_mul _)

/-- Single-path ($K = 1$) asymptotic variance upper bound for measurable lag weights with
$\zeta_w < \infty$ continuous at $0$. -/
theorem limsup_variance_heSingle_le
    (D : StationaryItoDiffusion μ ℱ W P) {L4 lam4 : ℝ}
    (hdec4 : SemigroupDecayL4 D L4 lam4)
    {w : ℝ → ℝ} (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw0 : ContinuousWithinAt w (Ico 0 1) 0) (hw_fin : heWeightFactorENNReal w < ⊤)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ) :
    limsup (fun T : ℝ ↦ variance (heSingle D w f g T) P) atTop ≤
      L4 ^ 2 * (eLpNorm f 4 μ).toReal ^ 2 * (eLpNorm g 4 μ).toReal ^ 2 *
        (|w 0| ^ 2 / lam4 ^ 2 + (4 / lam4 ^ 2) * heWeightFactor w) := by
  have := D.isProbabilityMeasure
  have hw_abs := integrableOn_one_sub_mul_abs_of_heWeightFactorENNReal_lt_top hw_m hw_fin
  refine limsup_le_of_eventually_le_tendsto (.of_forall fun _ ↦ variance_nonneg _ _)
    ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
    (((tendsto_A2_term hdec4.lam4_pos hw_m hw0 hw_fin).add
      (tendsto_const_nhds (x := (4 / lam4 ^ 2) * heWeightFactor w))).const_mul _)
  have hmem := memLp_two_heSingle_of_integrableOn_one_sub_mul_abs D hw_m hw_abs hf.memLp hg.memLp hT
  have hle : variance (heSingle D w f g T) P ≤ ∫ ω, (heSingle D w f g T ω) ^ 2 ∂P :=
    (variance_eq_sub hmem).trans_le (sub_le_self _ (sq_nonneg _))
  exact hle.trans (integral_sq_heSingle_le D hdec4 hw_m hw_fin hf hg hT)

/-- $K$-replica asymptotic variance upper bound for measurable lag weights with $\zeta_w < \infty$
continuous at $0$:
$\limsup_{T \to \infty} \mathrm{Var}(\widehat{\rho}^{\mathrm{HE}}_{K, T}) \le
\frac{L_4^2 \|f\|_{L^4}^2 \|g\|_{L^4}^2}{K}
(|w(0)|^2 / \lambda_4^2 + (4 / \lambda_4^2)\zeta_w)$. -/
theorem limsup_variance_heEstimator_le
    {D : StationaryItoDiffusion μ ℱ W P} {L4 lam4 : ℝ}
    (hdec4 : SemigroupDecayL4 D L4 lam4) {K : ℕ} [NeZero K] {Ω_rep : Type*}
    [MeasurableSpace Ω_rep] {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep}
    (hrep : IsIIDReplicas D X P_rep)
    {w : ℝ → ℝ} (hw_m : AEStronglyMeasurable w (volume.restrict (Ico 0 1)))
    (hw0 : ContinuousWithinAt w (Ico 0 1) 0) (hw_fin : heWeightFactorENNReal w < ⊤)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ) :
    limsup (fun T : ℝ ↦ variance (heEstimator X w f g T) P_rep) atTop ≤
      (L4 ^ 2 * (eLpNorm f 4 μ).toReal ^ 2 * (eLpNorm g 4 μ).toReal ^ 2 / (K : ℝ)) *
        (|w 0| ^ 2 / lam4 ^ 2 + (4 / lam4 ^ 2) * heWeightFactor w) := by
  have := D.isProbabilityMeasure
  have hw_abs := integrableOn_one_sub_mul_abs_of_heWeightFactorENNReal_lt_top hw_m hw_fin
  refine limsup_le_of_eventually_le_tendsto (.of_forall fun _ ↦ variance_nonneg _ _)
    ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
    (((tendsto_A2_term hdec4.lam4_pos hw_m hw0 hw_fin).add
      (tendsto_const_nhds (x := (4 / lam4 ^ 2) * heWeightFactor w))).const_mul _)
  have hmem := memLp_two_heSingle_of_integrableOn_one_sub_mul_abs D hw_m hw_abs hf.memLp hg.memLp hT
  rw [variance_heEstimator_eq_heSingle hrep hmem]
  have hle : variance (heSingle D w f g T) P ≤ ∫ ω, (heSingle D w f g T ω) ^ 2 ∂P :=
    (variance_eq_sub hmem).trans_le (sub_le_self _ (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left
    (hle.trans (integral_sq_heSingle_le D hdec4 hw_m hw_fin hf hg hT)) (by positivity)).trans_eq
    (by ring)

end LemmaA1
end Papers.arxiv_2410_00278
end
end
