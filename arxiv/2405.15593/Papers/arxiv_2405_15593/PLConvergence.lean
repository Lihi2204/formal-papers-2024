module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut-Vlad Modoranu, Mher Safaryan, Grigory
   Malinovsky, Eldar Kurtic, Thomas Robert, Peter Richtarik, Dan Alistarh, "MicroAdam: Accurate
   Adaptive Optimization with Low Space Overhead and Provable Convergence", arXiv:2405.15593
   (v2), https://arxiv.org/abs/2405.15593v2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15593.VirtualIterates
public import Papers.arxiv_2405_15593.RandomizedQuantization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Convergence Analysis Under the Polyak–Łojasiewicz Condition

Convergence analysis of Analytical MicroAdam under the Polyak–Łojasiewicz (PL) condition
(`arXiv:2405.15593v2`, Section 4.3 & Appendix E.3), formalized under standard Lean axioms.

## Main declarations
- `le_smooth_of_pl_of_grad_ne_zero`, `eq_fStar_of_pl_of_grad_eq_zero`,
  `IsUnbiasedBoundedGradOn.mono`, `sqrt_microAdamVHat_add_le_constC0_le_one`.
- `integral_neg_inner_xVirt_grad_precond_le`, `integral_f_xVirt_succ_sub_fStar_le`,
  `abs_f_xVirt_sub_f_theta_le`, `integral_f_xVirt_sub_fStar_le`.
- `microAdam_pl_convergence_on`, `microAdam_pl_convergence`, `microAdam_pl_convergence_tuned_max`,
  `microAdam_pl_convergence_tuned`, `exists_microAdam_pl_global_instance`,
  `exists_microAdam_pl_stochastic_on_instance`.

## Source correspondence
- `\label{TheoremPL}` (Appendix E.3, lines 1224–1388): `microAdam_pl_convergence`,
  `microAdam_pl_convergence_on`, `integral_neg_inner_xVirt_grad_precond_le` (lines 1248–1286),
  `integral_f_xVirt_succ_sub_fStar_le` (lines 1296–1322), `integral_f_xVirt_sub_fStar_le`
  (lines 1354–1368), `abs_f_xVirt_sub_f_theta_le` (lines 1371–1374).
- `\label{TheoremPLShort}` (Section 4.3, lines 546–556; Appendix E.3, lines 1391–1406):
  `microAdam_pl_convergence_tuned_max` (retaining $C_0^2$ in $1 - \frac{\epsilon \mu}{4 L C_0^2}$,
  omitted in line 1394) and `microAdam_pl_convergence_tuned`.

## Formalization Notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2405_15593
open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Gradient

private lemma rpow_three_halves_eq_mul_sqrt {ε : ℝ} (hε : 0 < ε) :
    ε ^ ((3 : ℝ) / 2) = ε * Real.sqrt ε := by
  rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by ring, Real.rpow_add hε, Real.rpow_one, Real.sqrt_eq_rpow]
private lemma two_mul_log_lt_self {x : ℝ} (hx : 0 < x) : 2 * Real.log x < x := by
  have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp zero_lt_two).mpr
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hhalf := Real.log_le_sub_one_of_pos (half_pos hx)
  rw [Real.log_div hx.ne' two_ne_zero] at hhalf; linarith
private lemma one_sub_two_log_div_pow_le {T : ℕ} (hT : 1 ≤ T) :
    (1 - 2 * Real.log (T : ℝ) / (T : ℝ)) ^ T ≤ 1 / (T : ℝ) ^ 2 := by
  set tR : ℝ := (T : ℝ); have ht : 0 < tR := zero_lt_one.trans_le (Nat.one_le_cast.mpr hT)
  have hlt : 2 * Real.log tR / tR < 1 := (div_lt_one ht).mpr (two_mul_log_lt_self ht)
  have hexp : 1 - 2 * Real.log tR / tR ≤ Real.exp (-(2 * Real.log tR / tR)) := by
    linarith [Real.add_one_le_exp (-(2 * Real.log tR / tR))]
  refine ((pow_le_pow_left₀ (by linarith) hexp T).trans_eq ((Real.exp_nat_mul _ T).symm.trans
    (congrArg Real.exp (by change tR * _ = -(2 * Real.log tR); field_simp [ht.ne'])))).trans_eq ?_
  rw [Real.exp_neg, show 2 * Real.log tR = ((2 : ℕ) : ℝ) * Real.log tR by norm_num,
    Real.exp_nat_mul, Real.exp_log ht, one_div]
private lemma one_sub_pow_le_two_div_sq {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {T : ℕ} (hT : 1 ≤ T) :
    (1 - x) ^ T ≤ 2 / ((T : ℝ) ^ 2 * x ^ 2) := by
  set tR : ℝ := (T : ℝ); set y : ℝ := tR * x
  have hy_pos : 0 < y := mul_pos (zero_lt_one.trans_le (Nat.one_le_cast.mpr hT)) hx0
  have hexp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpow : (1 - x) ^ T ≤ (Real.exp y)⁻¹ := ((pow_le_pow_left₀ (by linarith) hexp T).trans_eq
    ((Real.exp_nat_mul (-x) T).symm.trans (congrArg Real.exp (by dsimp [y, tR]; ring)))).trans_eq
    (Real.exp_neg y)
  have hsum := Real.sum_le_exp_of_nonneg hy_pos.le 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum
  have hy2 : y ^ 2 / 2 ≤ Real.exp y := by norm_num at hsum; linarith
  exact hpow.trans ((inv_anti₀ (by positivity) hy2).trans_eq (by dsimp [y]; field_simp))
private lemma unroll_linear_rec {a b : ℕ → ℝ} {α c₀ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ {T : ℕ}, (∀ t ∈ Finset.Icc 1 T, 0 ≤ b t) →
      (∀ t ∈ Finset.Icc 1 T, a (t + 1) ≤ α * a t + c₀ + b t) →
      a (T + 1) ≤ α ^ T * a 1 + c₀ * (∑ k ∈ Finset.range T, α ^ k) + ∑ t ∈ Finset.Icc 1 T, b t
  | 0, _, _ => by simp
  | k + 1, hb, hrec => by
    have hs : ∀ {t}, t ∈ Finset.Icc 1 k → t ∈ Finset.Icc 1 (k + 1) := fun ht ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2.trans (Nat.le_succ k)⟩
    have ih := unroll_linear_rec hα0 hα1 (fun t ht ↦ hb t (hs ht)) (fun t ht ↦ hrec t (hs ht))
    have hgeom : 1 + α * ∑ j ∈ Finset.range k, α ^ j = ∑ j ∈ Finset.range (k + 1), α ^ j := by
      rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
      exact congrArg (· + 1) (Finset.sum_congr rfl fun j _ ↦ (pow_succ' α j).symm)
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ← hgeom, pow_succ']
    nlinarith [hrec (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, le_rfl⟩),
      mul_le_mul_of_nonneg_left ih hα0, Finset.sum_nonneg fun t ht ↦ hb t (hs ht)]
private lemma mul_geom_sum_le_div {μ C₀ η : ℝ} (hμ : 0 < μ) (hC₀ : 0 < C₀)
    (hα1 : η * μ / C₀ ≤ 1) (T : ℕ) : η * ∑ k ∈ Finset.range T, (1 - η * μ / C₀) ^ k ≤ C₀ / μ := by
  set α := 1 - η * μ / C₀; have hα0 : 0 ≤ α := by dsimp [α]; linarith
  have htel : (1 - α) * ∑ k ∈ Finset.range T, α ^ k = 1 - α ^ T := by
    induction T with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have h1 : η * μ / C₀ * ∑ k ∈ Finset.range T, α ^ k ≤ 1 := by
    linarith [htel, pow_nonneg hα0 T, show 1 - α = η * μ / C₀ by dsimp [α]; ring]
  have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hC₀.le hμ.le)
  rwa [← mul_assoc, show C₀ / μ * (η * μ / C₀) = η by field_simp [hμ.ne', hC₀.ne'], mul_one] at h2

/-- Under $L$-smoothness with lower bound $f^*$ and the $\mu$-PL condition, any non-stationary
point $\nabla f(\theta_0) \ne 0$ forces $\mu \le L$. -/
theorem le_smooth_of_pl_of_grad_ne_zero {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L μ : ℝ}
    (hf : IsSmoothLowerBounded f fStar L) (hPL : IsPLCondition f fStar μ)
    (hne : ∃ θ₀, gradient f θ₀ ≠ 0) : μ ≤ L := by
  obtain ⟨θ₀, hθ₀⟩ := hne; have hL : 0 < L := hf.1
  set g₀ := gradient f θ₀; let y := θ₀ - (1 / L) • g₀
  have hdesc := hf.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq θ₀ y
  rw [show gradient f θ₀ = g₀ from rfl, show y - θ₀ = -((1 / L) • g₀) by simp [y], inner_neg_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
    Real.norm_of_nonneg (by positivity)] at hdesc
  have hid : 1 / L * ‖g₀‖ ^ 2 - L / 2 * (1 / L * ‖g₀‖) ^ 2 = ‖g₀‖ ^ 2 / (2 * L) := by
    field_simp [hL.ne']; ring
  nlinarith [(div_le_iff₀ (by positivity)).mp (by linarith [hf.2.2.1 y] :
    ‖g₀‖ ^ 2 / (2 * L) ≤ f θ₀ - fStar), sq_pos_of_pos (norm_pos_iff.mpr hθ₀), hPL.2 θ₀]

/-- Under $L$-smoothness with lower bound $f^*$ and the $\mu$-PL condition, if $\nabla f \equiv 0$
everywhere then $f$ is identically equal to $f^*$. -/
theorem eq_fStar_of_pl_of_grad_eq_zero {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L μ : ℝ}
    (hf : IsSmoothLowerBounded f fStar L) (hPL : IsPLCondition f fStar μ)
    (hz : ∀ θ, gradient f θ = 0) (θ : EuclideanSpace ℝ (Fin d)) : f θ = fStar := by
  have hpl := hPL.2 θ; rw [hz θ, norm_zero, sq, mul_zero] at hpl; nlinarith [hPL.1, hf.2.2.1 θ]

section PLPrelim
variable {d : ℕ} {Ξ_g Ξ_q : Type*} {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {β₁ β₂ ε η : ℝ} {θ₁ : EuclideanSpace ℝ (Fin d)}
private lemma microAdamV_and_vHat_eq_zero_of_beta2_eq_one (hβ₂ : β₂ = 1)
    (ω : MicroAdamSample Ξ_g Ξ_q) : ∀ t : ℕ, microAdamV C Q gradOracle β₁ β₂ ε η θ₁ t ω = 0 ∧
      microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁ t ω = 0
  | 0 => ⟨microAdamV_zero ω, microAdamVHat_zero ω⟩
  | s + 1 => by
    obtain ⟨hv0, hvHat0⟩ := microAdamV_and_vHat_eq_zero_of_beta2_eq_one hβ₂ ω s
    have hv : microAdamV C Q gradOracle β₁ β₂ ε η θ₁ (s + 1) ω = 0 := by
      rw [microAdamV_of_pos (Nat.succ_pos s), Nat.succ_sub_one, hv0, hβ₂, sub_self, smul_zero,
        zero_smul, add_zero]
    refine ⟨hv, ?_⟩; rw [microAdamVHat_of_pos (Nat.succ_pos s), Nat.succ_sub_one, hv, hvHat0]
    ext i; simp
private lemma norm_sq_div_le_inner_adamPrecond {u vHat : EuclideanSpace ℝ (Fin d)} {C₀ : ℝ}
    (hv0 : ∀ i, 0 ≤ vHat i) (hvC : ∀ i, Real.sqrt (vHat i + ε) ≤ C₀) (hε : 0 < ε) :
    ‖u‖ ^ 2 / C₀ ≤ ⟪u, adamPrecond u vHat ε⟫_ℝ := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_div, PiLp.inner_apply]; refine Finset.sum_le_sum fun i _ ↦
    ?_
  simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, adamPrecond_apply]
  rw [show u i / Real.sqrt (vHat i + ε) * u i = (u i) ^ 2 * (1 / Real.sqrt (vHat i + ε)) by ring,
    div_eq_mul_one_div ((u i) ^ 2) C₀]
  exact mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith [hv0 i])) (hvC i)) (sq_nonneg _)
/-- Monotonicity of `IsUnbiasedBoundedGradOn` under horizon restriction $M \le N$. -/
theorem IsUnbiasedBoundedGradOn.mono [MeasurableSpace Ξ_g] {μ_g : Measure Ξ_g}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {G : ℝ} {M N : ℕ} (hMN : M ≤ N)
    (h : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G) :
    IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ M G :=
  ⟨h.1, h.2.1, fun t ht1 htM ↦ h.2.2.1 t ht1 (htM.trans hMN), fun t ht ↦ h.2.2.2 t
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2.trans hMN⟩)⟩
end PLPrelim

section PLAnalysis
variable {d : ℕ} {Ξ_g Ξ_q : Type*} [MeasurableSpace Ξ_g] [MeasurableSpace Ξ_q]
  {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q}
  {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {β₁ β₂ ε η q ω_q G L μ σ fStar : ℝ} {θ₁ : EuclideanSpace ℝ (Fin d)}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {N T : ℕ}
local notation "maTheta" => microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁
local notation "maVHat" => microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁
local notation "maGrad" => microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁
local notation "maDiag" => microAdamDiagDiff C Q gradOracle β₁ β₂ ε η θ₁
local notation "maXVirt" => microAdamXVirt C Q gradOracle β₁ β₂ ε η θ₁
local notation "c0PL" => constC0 q ω_q G ε
local notation "c1PL" => constC1 β₁ q ω_q
local notation "c2PL" => constC2 q ω_q

/-- Preconditioner denominator bound $\sqrt{\hat{v}_{t,i} + \epsilon} \le C_0$ for
$\beta_2 \in [0, 1]$. -/
theorem sqrt_microAdamVHat_add_le_constC0_le_one
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hqω : qOmega q ω_q < 1) {t : ℕ} (htN : t ≤ N)
    (ω : MicroAdamSample Ξ_g Ξ_q) (i : Fin d) : Real.sqrt (maVHat t ω i + ε) ≤ c0PL := by
  rcases hβ₂1.lt_or_eq with hlt | h1
  · exact sqrt_microAdamVHat_add_le_constC0 hC hQ hGrad hβ₂0 hlt hqω htN ω i
  · rw [(microAdamV_and_vHat_eq_zero_of_beta2_eq_one h1 ω t).2, PiLp.zero_apply, zero_add]
    exact sqrt_eps_le_constC0

/-- Pointwise $L$-smoothness drift bound
$|f(x_t) - f(\theta_t)| \le \frac{\eta C_1 G^2}{\sqrt{\epsilon}} + \frac{\eta^2 L C_1^2 G^2}{2
\epsilon}$ between virtual and actual iterates. -/
theorem abs_f_xVirt_sub_f_theta_le [IsProbabilityMeasure μ_g]
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) (hη : 0 ≤ η)
    (hqω : qOmega q ω_q < 1) {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) (ω : MicroAdamSample Ξ_g Ξ_q) :
    |f (maXVirt t ω) - f (maTheta t ω)| ≤
      η * c1PL * G ^ 2 / Real.sqrt ε + η ^ 2 * L * c1PL ^ 2 * G ^ 2 / (2 * ε) := by
  have := constC1_nonneg_of_nonneg hβ₁0 hβ₁1 hC.2.1 hQ.1 hqω; have hG_nn := hGrad.1; have := hf.1.le
  have hdr := norm_microAdamXVirt_sub_theta_le hC hQ hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη hqω
    (htN.trans (Nat.le_succ N)) ω
  have hin := ((abs_real_inner_le_norm _ _).trans (mul_le_mul
    (norm_gradient_theta_le hGrad ht1 htN ω) hdr (norm_nonneg _) hG_nn)).trans_eq
    (by ring : G * (η * c1PL * G / Real.sqrt ε) = η * c1PL * G ^ 2 / Real.sqrt ε)
  have hsq : L / 2 * ‖maXVirt t ω - maTheta t ω‖ ^ 2 ≤ η ^ 2 * L * c1PL ^ 2 * G ^ 2 / (2 * ε) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdr 2) (by positivity)).trans_eq
      (by rw [div_pow, Real.sq_sqrt hε.le]; ring)
  linarith [hf.hasLipschitzGrad.abs_sub_sub_inner_le (maTheta t ω) (maXVirt t ω),
    (congrArg abs (by ring : f (maXVirt t ω) - f (maTheta t ω) =
      ⟪gradient f (maTheta t ω), maXVirt t ω - maTheta t ω⟫_ℝ + (f (maXVirt t ω) - f (maTheta t ω) -
        ⟪gradient f (maTheta t ω), maXVirt t ω - maTheta t ω⟫_ℝ))).trans_le (abs_add_le _ _)]

section ExpectedPL
variable [IsProbabilityMeasure μ_g] [IsProbabilityMeasure μ_q]
local notation "maP" => microAdamMeasure μ_g μ_q

private lemma integrable_inner_xVirt_precond_step
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) (hη : 0 ≤ η)
    (hqω : qOmega q ω_q < 1) {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) (s : ℕ)
    {V : MicroAdamSample Ξ_g Ξ_q → EuclideanSpace ℝ (Fin d)} {BV : ℝ}
    (hV_m : Measurable V) (hV : ∀ ω, ‖V ω‖ ≤ BV) :
    Integrable (fun ω ↦ ⟪gradient f (maXVirt t ω), adamPrecond (V ω) (maVHat s ω) ε⟫_ℝ) maP := by
  have := constC1_nonneg_of_nonneg hβ₁0 hβ₁1 hC.2.1 hQ.1 hqω; have := hGrad.1; have := hf.1.le
  have h1 : StronglyMeasurable (fun ω ↦ gradient f (maXVirt t ω)) :=
    (hf.hasLipschitzGrad.continuous_grad.measurable.comp
      (measurable_microAdamXVirt hC.1 hQ.2.1.measurable hGrad.2.1 t)).stronglyMeasurable
  have h2 : StronglyMeasurable (fun ω ↦ adamPrecond (V ω) (maVHat s ω) ε) :=
    ((measurable_adamPrecond (ε := ε)).comp (hV_m.prodMk
      (measurable_microAdamVHat hC.1 hQ.2.1.measurable hGrad.2.1 s))).stronglyMeasurable
  refine Integrable.of_bound (h1.inner h2).aestronglyMeasurable
    ((G + L * (η * c1PL * G / Real.sqrt ε)) * (BV / Real.sqrt ε)) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
    (norm_gradient_microAdamXVirt_le hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη hqω ht1 htN ω)
    ((norm_adamPrecond_le (microAdamVHat_nonneg hβ₂0 hβ₂1 s ω) hε).trans
      (div_le_div_of_nonneg_right (hV ω) (Real.sqrt_nonneg ε))) (norm_nonneg _) (by positivity))

/-- Upper bound on the expected preconditioned inner-product descent term
$-\eta \mathbb{E}[\langle \nabla f(x_t), g_t / \sqrt{\hat{v}_t + \epsilon} \rangle]$. -/
theorem integral_neg_inner_xVirt_grad_precond_le
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hε : 0 < ε) (hη : 0 ≤ η) (hqω : qOmega q ω_q < 1) {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) :
    -η * ∫ ω, ⟪gradient f (maXVirt t ω), adamPrecond (maGrad t ω) (maVHat t ω) ε⟫_ℝ ∂maP ≤
      -(η / (2 * c0PL)) * ∫ ω, ‖gradient f (maXVirt t ω)‖ ^ 2 ∂maP -
        (η / (4 * c0PL)) * ∫ ω, ‖gradient f (maTheta t ω)‖ ^ 2 ∂maP +
        3 * η ^ 3 * L ^ 2 * c1PL ^ 2 * G ^ 2 / (2 * ε ^ ((3 : ℝ) / 2)) +
        η ^ 2 * L * c1PL * G ^ 2 / ε +
        (η ^ 2 * L * c1PL * G ^ 2 / Real.sqrt ε + η * G ^ 2) * ∫ ω, l1Norm (maDiag t ω) ∂maP := by
  set C₀ := c0PL; set C₁ := c1PL; set rtε := Real.sqrt ε
  have hC₀_pos : 0 < C₀ := constC0_pos hε; have hrt_pos : 0 < rtε := Real.sqrt_pos.mpr hε
  have hrt_sq : rtε ^ 2 = ε := Real.sq_sqrt hε.le; have hL_nn : 0 ≤ L := hf.1.le
  have hC₁_nn := constC1_nonneg_of_nonneg hβ₁0 hβ₁1 hC.2.1 hQ.1 hqω; have hG_nn : 0 ≤ G := hGrad.1
  let U : (Finset.range (t - 1) → Ξ_g × Ξ_q) → EuclideanSpace ℝ (Fin d) := fun h ↦
    adamPrecond (gradient f (microAdamXVirtPre C Q gradOracle μ_g μ_q β₁ β₂ ε η θ₁ t h))
      (microAdamVHatPre C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) h) ε
  have hU_meas : StronglyMeasurable U := ((measurable_adamPrecond (ε := ε)).comp
    ((hf.hasLipschitzGrad.continuous_grad.measurable.comp
      (stronglyMeasurable_microAdamXVirtPre hC.1 hQ.2.1.measurable hGrad.2.1 t).measurable).prodMk
      (stronglyMeasurable_microAdamVHatPre
        hC.1 hQ.2.1.measurable hGrad.2.1 (t - 1)).measurable)).stronglyMeasurable
  have hU_bdd : ∀ h, ‖U h‖ ≤ (G + max L 0 * (η * C₁ * G / rtε)) / rtε := fun h ↦
    (norm_adamPrecond_le (microAdamVHatPre_nonneg hβ₂0 hβ₂1 (t - 1) h) hε).trans
      (div_le_div_of_nonneg_right (norm_gradient_microAdamXVirtPre_le hC hQ hf.2.2.2 hGrad
        hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη hqω ht1 htN h) hrt_pos.le)
  have hswap := integral_inner_prefix_grad_eq (μ_g := μ_g) (μ_q := μ_q)
    hC.1 hQ.2.1.measurable hf.2.2.2 hGrad ht1 htN U hU_meas hU_bdd
  have hU_eq : ∀ ω (w : EuclideanSpace ℝ (Fin d)), ⟪U ((Finset.range (t - 1)).restrict ω), w⟫_ℝ =
      ⟪gradient f (maXVirt t ω), adamPrecond w (maVHat (t - 1) ω) ε⟫_ℝ := fun _ _ ↦ by
    rw [← inner_adamPrecond_symm, ← microAdamXVirt_eq_prefix, ← microAdamVHat_eq_prefix]
  simp_rw [hU_eq] at hswap
  have hint_cur := integrable_inner_xVirt_grad_precond hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1
    hε hη hqω ht1 htN
  have hint_prev_g := integrable_inner_xVirt_precond_step hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1
    hε hη hqω ht1 htN (t - 1) (measurable_microAdamGrad hC.1 hQ.2.1.measurable hGrad.2.1 t)
    (hGrad.2.2.2 t (Finset.mem_Icc.mpr ⟨ht1, htN⟩))
  have hint_prev_gθ := integrable_inner_xVirt_precond_step hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1
    hε hη hqω ht1 htN (t - 1) (hf.hasLipschitzGrad.continuous_grad.measurable.comp
      (measurable_microAdamTheta hC.1 hQ.2.1.measurable hGrad.2.1 t))
    (norm_gradient_theta_le hGrad ht1 htN)
  let fD : MicroAdamSample Ξ_g Ξ_q → ℝ := fun ω ↦
    ⟪gradient f (maXVirt t ω), vecMul (maDiag t ω) (maGrad t ω)⟫_ℝ
  have hfD_eq : ∀ ω, fD ω = ⟪gradient f (maXVirt t ω), adamPrecond (maGrad t ω) (maVHat (t - 1) ω)
      ε⟫_ℝ - ⟪gradient f (maXVirt t ω), adamPrecond (maGrad t ω) (maVHat t ω) ε⟫_ℝ := fun ω ↦ by
    dsimp [fD]; rw [← adamPrecond_sub_adamPrecond_eq_vecMul_diagDiff ht1, inner_sub_right]
  have h1a : Integrable (fun ω ↦ -η * ⟪gradient f (maXVirt t ω),
      adamPrecond (gradient f (maTheta t ω)) (maVHat (t - 1) ω) ε⟫_ℝ) maP :=
    hint_prev_gθ.const_mul (-η)
  have h1b : Integrable (fun ω ↦ η * fD ω) maP :=
    ((hint_prev_g.sub hint_cur).congr (ae_of_all _ fun ω ↦ (hfD_eq ω).symm)).const_mul η
  have hlhs_eq : -η * ∫ ω, ⟪gradient f (maXVirt t ω), adamPrecond (maGrad t ω) (maVHat t ω) ε⟫_ℝ
        ∂maP = ∫ ω, (-η * ⟪gradient f (maXVirt t ω), adamPrecond (gradient f (maTheta t ω))
          (maVHat (t - 1) ω) ε⟫_ℝ + η * fD ω) ∂maP := by
    have hsub := integral_sub hint_prev_g hint_cur; simp_rw [← hfD_eq] at hsub
    rw [integral_add h1a h1b, integral_const_mul, integral_const_mul, ← hswap, hsub]; ring
  rw [hlhs_eq, rpow_three_halves_eq_mul_sqrt hε]
  let cConst := 3 * η ^ 3 * L ^ 2 * C₁ ^ 2 * G ^ 2 / (2 * (ε * rtε)) + η ^ 2 * L * C₁ * G ^ 2 / ε
  let cDiag := η ^ 2 * L * C₁ * G ^ 2 / rtε + η * G ^ 2
  have hpt : ∀ ω, -η * ⟪gradient f (maXVirt t ω), adamPrecond (gradient f (maTheta t ω))
        (maVHat (t - 1) ω) ε⟫_ℝ + η * fD ω ≤ (-(η / (2 * C₀)) * ‖gradient f (maXVirt t ω)‖ ^ 2 -
        (η / (4 * C₀)) * ‖gradient f (maTheta t ω)‖ ^ 2) + (cConst + cDiag * l1Norm (maDiag t ω)) :=
      fun ω ↦ by
    set gx := gradient f (maXVirt t ω); set gθ := gradient f (maTheta t ω); set δg := gx - gθ
    have hgx_le := norm_gradient_microAdamXVirt_le hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη hqω
      ht1 htN ω
    have hδg_le := norm_gradient_xVirt_sub_theta_le hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη hqω
      (htN.trans (Nat.le_succ N)) ω
    have hv_nn := microAdamVHat_nonneg (C := C) (Q := Q) (gradOracle := gradOracle) (β₁ := β₁)
      (ε := ε) (η := η) (θ₁ := θ₁) hβ₂0 hβ₂1 (t - 1) ω
    have hsplit : -η * ⟪gx, adamPrecond gθ (maVHat (t - 1) ω) ε⟫_ℝ = -η * ⟪gx, adamPrecond gx
        (maVHat (t - 1) ω) ε⟫_ℝ + η * ⟪gx, adamPrecond δg (maVHat (t - 1) ω) ε⟫_ℝ := by
      rw [show gθ = gx - δg by dsimp [δg]; abel, adamPrecond_sub, inner_sub_right]; ring
    have hself : -η * ⟪gx, adamPrecond gx (maVHat (t - 1) ω) ε⟫_ℝ ≤ -(η / C₀) * ‖gx‖ ^ 2 := by
      have hge := norm_sq_div_le_inner_adamPrecond hv_nn
        (sqrt_microAdamVHat_add_le_constC0_le_one hC hQ hGrad hβ₂0 hβ₂1 hqω (by omega) ω) hε
        (u := gx)
      linarith [mul_le_mul_of_nonneg_left hge hη,
        show η * (‖gx‖ ^ 2 / C₀) = η / C₀ * ‖gx‖ ^ 2 by ring]
    have hgθ_sq : ‖gθ‖ ^ 2 ≤ 2 * ‖gx‖ ^ 2 + 2 * ‖δg‖ ^ 2 := by
      have htri : ‖gθ‖ ≤ ‖gx‖ + ‖δg‖ := by
        rw [show gθ = gx - δg by dsimp [δg]; abel]; exact norm_sub_le gx δg
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖gx‖ - ‖δg‖)]
    have hδg_sq : ‖δg‖ ^ 2 ≤ η ^ 2 * L ^ 2 * C₁ ^ 2 * G ^ 2 / ε :=
      (pow_le_pow_left₀ (norm_nonneg _) hδg_le 2).trans_eq (by rw [mul_pow, div_pow, hrt_sq]; ring)
    have hquad1 : -(η / C₀) * ‖gx‖ ^ 2 ≤ -(η / (2 * C₀)) * ‖gx‖ ^ 2 -
        (η / (4 * C₀)) * ‖gθ‖ ^ 2 + η ^ 3 * L ^ 2 * C₁ ^ 2 * G ^ 2 / (2 * (ε * rtε)) := by
      have hc : η / (2 * C₀) ≤ η / (2 * rtε) := div_le_div_of_nonneg_left hη (by positivity)
        (by linarith [sqrt_eps_le_constC0 (q := q) (ω := ω_q) (G := G) (ε := ε)])
      linarith [mul_le_mul_of_nonneg_left hgθ_sq (by positivity : 0 ≤ η / (4 * C₀)),
        (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hδg_sq (by positivity)),
        show -(η / C₀) * ‖gx‖ ^ 2 = -(η / (2 * C₀)) * ‖gx‖ ^ 2 - (η / (2 * C₀)) * ‖gx‖ ^ 2 by ring,
        show η / (4 * C₀) * (2 * ‖gx‖ ^ 2 + 2 * ‖δg‖ ^ 2) =
          η / (2 * C₀) * ‖gx‖ ^ 2 + η / (2 * C₀) * ‖δg‖ ^ 2 by ring,
        show η / (2 * rtε) * (η ^ 2 * L ^ 2 * C₁ ^ 2 * G ^ 2 / ε) =
          η ^ 3 * L ^ 2 * C₁ ^ 2 * G ^ 2 / (2 * (ε * rtε)) by ring]
    have hcs_δg : η * ⟪gx, adamPrecond δg (maVHat (t - 1) ω) ε⟫_ℝ ≤
        η ^ 2 * L * C₁ * G ^ 2 / ε + η ^ 3 * L ^ 2 * C₁ ^ 2 * G ^ 2 / (ε * rtε) := by
      have hpre := (norm_adamPrecond_le hv_nn hε (u := δg)).trans
        (div_le_div_of_nonneg_right hδg_le hrt_pos.le)
      refine (mul_le_mul_of_nonneg_left ((real_inner_le_norm gx _).trans
        (mul_le_mul hgx_le hpre (norm_nonneg _) (by positivity))) hη).trans_eq ?_
      dsimp only [rtε, C₁]; field_simp [(Real.sqrt_pos.mpr hε).ne', hε.ne']; rw [Real.sq_sqrt hε.le]
    have hcs_D : η * fD ω ≤ cDiag * l1Norm (maDiag t ω) := by
      have hvm := (norm_vecMul_le_norm_mul_l1Norm (maDiag t ω) (maGrad t ω)).trans
        (mul_le_mul_of_nonneg_right (hGrad.2.2.2 t (Finset.mem_Icc.mpr ⟨ht1, htN⟩) ω)
          (l1Norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left ((real_inner_le_norm gx _).trans
        (mul_le_mul hgx_le hvm (norm_nonneg _) (by positivity))) hη).trans_eq
        (by dsimp [cDiag]; ring)
    dsimp [cConst]; linarith [show η ^ 3 * L ^ 2 * C₁ ^ 2 * G ^ 2 / (2 * (ε * rtε)) +
        (η ^ 2 * L * C₁ * G ^ 2 / ε + η ^ 3 * L ^ 2 * C₁ ^ 2 * G ^ 2 / (ε * rtε)) =
      3 * η ^ 3 * L ^ 2 * C₁ ^ 2 * G ^ 2 / (2 * (ε * rtε)) + η ^ 2 * L * C₁ * G ^ 2 / ε by ring]
  have hint_lhs : Integrable (fun ω ↦ -η * ⟪gradient f (maXVirt t ω),
      adamPrecond (gradient f (maTheta t ω)) (maVHat (t - 1) ω) ε⟫_ℝ + η * fD ω) maP := h1a.add h1b
  have hgx2 : Integrable (fun ω ↦ -(η / (2 * C₀)) * ‖gradient f (maXVirt t ω)‖ ^ 2) maP :=
    (integrable_norm_gradient_xVirt_sq hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1
      hε hη hqω ht1 htN).const_mul _
  have hgθ2 : Integrable (fun ω ↦ (η / (4 * C₀)) * ‖gradient f (maTheta t ω)‖ ^ 2) maP :=
    (integrable_norm_gradient_theta_sq (μ_q := μ_q)
      hC.1 hQ.2.1.measurable hf.2.2.2 hGrad ht1 htN).const_mul _
  have h12 : Integrable (fun ω ↦ -(η / (2 * C₀)) * ‖gradient f (maXVirt t ω)‖ ^ 2 -
      (η / (4 * C₀)) * ‖gradient f (maTheta t ω)‖ ^ 2) maP := hgx2.sub hgθ2
  have hD1 : Integrable (fun ω ↦ cDiag * l1Norm (maDiag t ω)) maP :=
    (integrable_l1Norm_microAdamDiagDiff (β₁ := β₁) (η := η) (θ₁ := θ₁)
      hC.1 hQ.2.1.measurable hGrad.2.1 hβ₂0 hβ₂1 hε t).const_mul cDiag
  have hrem : Integrable (fun ω ↦ cConst + cDiag * l1Norm (maDiag t ω)) maP :=
    (integrable_const cConst).add hD1
  have hint_rhs : Integrable (fun ω ↦ (-(η / (2 * C₀)) * ‖gradient f (maXVirt t ω)‖ ^ 2 -
      (η / (4 * C₀)) * ‖gradient f (maTheta t ω)‖ ^ 2) + (cConst + cDiag * l1Norm (maDiag t ω)))
      maP := h12.add hrem
  refine (integral_mono hint_lhs hint_rhs hpt).trans_eq ?_
  rw [integral_add h12 hrem, integral_sub hgx2 hgθ2, integral_add (integrable_const cConst) hD1,
    integral_const_mul, integral_const_mul, integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul, cConst, cDiag]; ring

/-- One-step expected PL contraction on virtual iterates $x_t$ under
$0 \le \eta \le \frac{\epsilon}{4 L C_0}$. -/
theorem integral_f_xVirt_succ_sub_fStar_le
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L) (hPL : IsPLCondition f fStar μ)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hVar : HasBoundedGradVarianceOn C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ N σ)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε)
    (hqω : qOmega q ω_q < 1) (hη0 : 0 ≤ η) (hη_le : η ≤ ε / (4 * L * c0PL))
    {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) :
    (∫ ω, f (maXVirt (t + 1) ω) ∂maP - fStar) ≤
      (1 - η * μ / c0PL) * (∫ ω, f (maXVirt t ω) ∂maP - fStar) +
        η ^ 2 * L * σ ^ 2 / ε + η ^ 2 * L * (c1PL + c2PL ^ 2) * G ^ 2 / ε +
        3 * η ^ 3 * L ^ 2 * c1PL ^ 2 * G ^ 2 / (2 * ε ^ ((3 : ℝ) / 2)) +
        (η * (1 + c1PL) * G ^ 2 + η ^ 2 * (1 + c1PL) * c1PL * L * G ^ 2 / Real.sqrt ε) *
          ∫ ω, l1Norm (maDiag t ω) ∂maP +
        η ^ 2 * c1PL ^ 2 * L * G ^ 2 * ∫ ω, ‖maDiag t ω‖ ^ 2 ∂maP := by
  set C₀ := c0PL; have hC₀_pos : 0 < C₀ := constC0_pos hε; have hL_pos : 0 < L := hf.1
  have hdesc := integral_f_xVirt_succ_sub_le hC hQ hf hGrad hVar hβ₁0 hβ₁1 hβ₂0 hβ₂1
    hε hη0 hqω ht1 htN
  have hI' := integral_neg_inner_xVirt_grad_precond_le hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1
    hε hη0 hqω ht1 htN
  have hcoef_le : η ^ 2 * L / ε ≤ η / (4 * C₀) := by
    rw [div_le_div_iff₀ hε (by positivity)]; nlinarith [(le_div_iff₀ (by positivity)).mp hη_le]
  have hcancel : (η ^ 2 * L / ε - η / (4 * C₀)) * ∫ ω, ‖gradient f (maTheta t ω)‖ ^ 2 ∂maP ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hint_fx := integrable_f_microAdamXVirt hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1
    hε hη0 hqω (htN.trans (Nat.le_succ N))
  have hint_sub : Integrable (fun ω ↦ f (maXVirt t ω) - fStar) maP :=
    hint_fx.sub (integrable_const fStar)
  have hmono := integral_mono (hint_sub.const_mul (2 * μ))
    (integrable_norm_gradient_xVirt_sq hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη0 hqω ht1 htN)
    fun ω ↦ hPL.2 (maXVirt t ω)
  rw [integral_const_mul, integral_sub hint_fx (integrable_const fStar),
    integral_const, probReal_univ, one_smul] at hmono
  linarith [mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ η / (2 * C₀)),
    show η / (2 * C₀) * (2 * μ * (∫ ω, f (maXVirt t ω) ∂maP - fStar)) =
      (η * μ / C₀) * (∫ ω, f (maXVirt t ω) ∂maP - fStar) by ring,
    show (η * c1PL * G ^ 2 + η ^ 2 * c1PL ^ 2 * L * G ^ 2 / Real.sqrt ε) *
        ∫ ω, l1Norm (maDiag t ω) ∂maP +
      (η ^ 2 * L * c1PL * G ^ 2 / Real.sqrt ε + η * G ^ 2) * ∫ ω, l1Norm (maDiag t ω) ∂maP =
      (η * (1 + c1PL) * G ^ 2 + η ^ 2 * (1 + c1PL) * c1PL * L * G ^ 2 / Real.sqrt ε) *
        ∫ ω, l1Norm (maDiag t ω) ∂maP by ring,
    show η ^ 2 * L * c1PL * G ^ 2 / ε + η ^ 2 * L * (σ ^ 2 + c2PL ^ 2 * G ^ 2) / ε =
      η ^ 2 * L * σ ^ 2 / ε + η ^ 2 * L * (c1PL + c2PL ^ 2) * G ^ 2 / ε by ring]

/-- Unrolled expected suboptimality bound on the virtual iterate $x_{T+1}$ for any $T : \mathbb{N}$
and $0 \le \eta \le \frac{\epsilon}{4 L C_0}$. -/
theorem integral_f_xVirt_sub_fStar_le
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L) (hPL : IsPLCondition f fStar μ)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ T G)
    (hVar : HasBoundedGradVarianceOn C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ T σ)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hε : 0 < ε) (hqω : qOmega q ω_q < 1) (hη0 : 0 ≤ η) (hη_le : η ≤ ε / (4 * L * c0PL)) :
    ∫ ω, f (maXVirt (T + 1) ω) ∂maP - fStar ≤ (1 - η * μ / c0PL) ^ T * (f θ₁ - fStar) +
      η * ((L * c0PL * σ ^ 2 + L * c0PL * (c1PL + c2PL ^ 2) * G ^ 2) / (μ * ε) +
        (1 + c1PL) * G ^ 2 * (d : ℝ) / Real.sqrt ε) +
      η ^ 2 * (3 * L ^ 2 * c0PL * c1PL ^ 2 * G ^ 2 / (2 * μ * ε ^ ((3 : ℝ) / 2)) +
        (1 + 2 * c1PL) * c1PL * L * G ^ 2 * (d : ℝ) / ε) := by
  set C₀ := c0PL; set C₁ := c1PL; set C₂ := c2PL
  have hC₀_pos : 0 < C₀ := constC0_pos hε; have hμ_pos : 0 < μ := hPL.1; have hL_pos : 0 < L := hf.1
  have := constC1_nonneg_of_nonneg hβ₁0 hβ₁1 hC.2.1 hQ.1 hqω; have := constC2_nonneg hC.2.1 hQ.1 hqω
  have := hGrad.1; have : 0 < ε ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hε _
  by_cases hgrad_ne : ∃ θ₀, gradient f θ₀ ≠ 0
  · have hμL : μ ≤ L := le_smooth_of_pl_of_grad_ne_zero hf hPL hgrad_ne
    have hα_le1 : η * μ / C₀ ≤ 1 := by
      have hε_le_C₀ : ε ≤ C₀ ^ 2 := by
        simpa only [Real.sq_sqrt hε.le] using
          pow_le_pow_left₀ (Real.sqrt_nonneg ε) (sqrt_eps_le_constC0 (q := q) (ω := ω_q) (G := G)) 2
      rw [div_le_one hC₀_pos]; nlinarith [(le_div_iff₀ (by positivity)).mp hη_le,
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμL hη0) hC₀_pos.le]
    set α := 1 - η * μ / C₀
    let c0 := η * ((L * σ ^ 2 + L * (C₁ + C₂ ^ 2) * G ^ 2) / ε) +
      η ^ 2 * (3 * L ^ 2 * C₁ ^ 2 * G ^ 2 / (2 * ε ^ ((3 : ℝ) / 2)))
    let cD1 := η * (1 + C₁) * G ^ 2 + η ^ 2 * (1 + C₁) * C₁ * L * G ^ 2 / Real.sqrt ε
    let cD2 := η ^ 2 * C₁ ^ 2 * L * G ^ 2
    let a : ℕ → ℝ := fun t ↦ ∫ ω, f (maXVirt t ω) ∂maP - fStar
    let b : ℕ → ℝ := fun t ↦ cD1 * ∫ ω, l1Norm (maDiag t ω) ∂maP + cD2 * ∫ ω, ‖maDiag t ω‖ ^ 2 ∂maP
    have hc0_nn : 0 ≤ c0 := by dsimp [c0]; positivity
    have hcD1_nn : 0 ≤ cD1 := by dsimp [cD1]; positivity
    have hcD2_nn : 0 ≤ cD2 := by dsimp [cD2]; positivity
    have hb_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ b t := fun _ _ ↦ add_nonneg
      (mul_nonneg hcD1_nn (integral_nonneg fun _ ↦ l1Norm_nonneg _))
      (mul_nonneg hcD2_nn (integral_nonneg fun _ ↦ sq_nonneg _))
    have hrec : ∀ t ∈ Finset.Icc 1 T, a (t + 1) ≤ α * a t + η * c0 + b t := fun t ht ↦
      (integral_f_xVirt_succ_sub_fStar_le hC hQ hf hPL hGrad hVar hβ₁0 hβ₁1 hβ₂0 hβ₂1
        hε hqω hη0 hη_le (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2).trans_eq
        (by dsimp [a, b, α, c0, cD1, cD2]; ring)
    have hunroll := unroll_linear_rec (by dsimp [α]; linarith)
      (by dsimp [α]; linarith [show 0 ≤ η * μ / C₀ by positivity]) hb_nn hrec
    have ha1 : a 1 = f θ₁ - fStar := by
      dsimp [a]; simp_rw [microAdamXVirt_one]; simp [integral_const]
    have hgeom : (η * c0) * ∑ k ∈ Finset.range T, α ^ k ≤ c0 * (C₀ / μ) := by
      rw [mul_comm η c0, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_geom_sum_le_div hμ_pos hC₀_pos hα_le1 T) hc0_nn
    have hsum_D1 : ∑ t ∈ Finset.Icc 1 T, ∫ ω, l1Norm (maDiag t ω) ∂maP ≤ (d : ℝ) / Real.sqrt ε := by
      rw [← integral_finsetSum _ fun t _ ↦ integrable_l1Norm_microAdamDiagDiff
        hC.1 hQ.2.1.measurable hGrad.2.1 hβ₂0 hβ₂1 hε t]
      exact integral_l1Norm_microAdamDiagDiff_sum_le hC.1 hQ.2.1.measurable hGrad.2.1 hβ₂0 hβ₂1 hε
    have hsum_D2 : ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖maDiag t ω‖ ^ 2 ∂maP ≤ (d : ℝ) / ε := by
      rw [← integral_finsetSum _ fun t _ ↦ integrable_norm_microAdamDiagDiff_sq
        hC.1 hQ.2.1.measurable hGrad.2.1 hβ₂0 hβ₂1 hε t]
      exact integral_norm_microAdamDiagDiff_sq_sum_le hC.1 hQ.2.1.measurable hGrad.2.1 hβ₂0 hβ₂1 hε
    have hb_sum : ∑ t ∈ Finset.Icc 1 T, b t ≤
        cD1 * ((d : ℝ) / Real.sqrt ε) + cD2 * ((d : ℝ) / ε) := by
      dsimp [b]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hsum_D1 hcD1_nn)
        (mul_le_mul_of_nonneg_left hsum_D2 hcD2_nn)
    rw [ha1] at hunroll
    refine (hunroll.trans (add_le_add (add_le_add le_rfl hgeom) hb_sum)).trans_eq ?_
    dsimp [c0, cD1, cD2]
    rw [show (η * (1 + C₁) * G ^ 2 + η ^ 2 * (1 + C₁) * C₁ * L * G ^ 2 / Real.sqrt ε) *
        ((d : ℝ) / Real.sqrt ε) = η * ((1 + C₁) * G ^ 2 * (d : ℝ) / Real.sqrt ε) +
        η ^ 2 * ((1 + C₁) * C₁ * L * G ^ 2 * (d : ℝ) / ε) by
      rw [add_mul, div_mul_div_comm, ← sq (Real.sqrt ε), Real.sq_sqrt hε.le]; ring]; ring
  · push Not at hgrad_ne; simp_rw [eq_fStar_of_pl_of_grad_eq_zero hf hPL hgrad_ne]
    simp only [integral_const, probReal_univ, one_smul, sub_self, mul_zero, zero_add]; positivity

/-- Finite-horizon fixed-step-size convergence rate of Analytical MicroAdam under the PL condition
for $0 \le \eta \le \frac{\epsilon}{4 L C_0}$. -/
theorem microAdam_pl_convergence_on
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L) (hPL : IsPLCondition f fStar μ)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ (T + 1) G)
    (hVar : HasBoundedGradVarianceOn C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ T σ)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hε : 0 < ε) (hqω : qOmega q ω_q < 1) (hη0 : 0 ≤ η) (hη_le : η ≤ ε / (4 * L * c0PL)) :
    ∫ ω, f (maTheta (T + 1) ω) ∂maP - fStar ≤ (1 - η * μ / c0PL) ^ T * (f θ₁ - fStar) +
      η * ((L * c0PL * σ ^ 2 + L * c0PL * (c1PL + c2PL ^ 2) * G ^ 2) / (μ * ε) +
        ((1 + c1PL) * G ^ 2 * (d : ℝ) + c1PL * G ^ 2) / Real.sqrt ε) +
      η ^ 2 * (3 * L ^ 2 * c0PL * c1PL ^ 2 * G ^ 2 / (2 * μ * ε ^ ((3 : ℝ) / 2)) +
        (1 + 2 * c1PL) * c1PL * L * G ^ 2 * (d : ℝ) / ε + L * c1PL ^ 2 * G ^ 2 / (2 * ε)) := by
  have hx := integral_f_xVirt_sub_fStar_le hC hQ hf hPL (hGrad.mono (Nat.le_succ T)) hVar
    hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hqω hη0 hη_le
  let err := η * c1PL * G ^ 2 / Real.sqrt ε + η ^ 2 * L * c1PL ^ 2 * G ^ 2 / (2 * ε)
  have hint_θ := integrable_f_microAdamTheta hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hqω
    (Nat.le_succ (T + 1))
  have hint_x : Integrable (fun ω ↦ f (maXVirt (T + 1) ω)) maP := integrable_f_microAdamXVirt
    hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη0 hqω (Nat.le_succ (T + 1))
  have hint_xe : Integrable (fun ω ↦ f (maXVirt (T + 1) ω) + err) maP :=
    hint_x.add (integrable_const err)
  have hconv : ∫ ω, f (maTheta (T + 1) ω) ∂maP ≤ ∫ ω, f (maXVirt (T + 1) ω) ∂maP + err := by
    refine (integral_mono hint_θ hint_xe fun ω ↦ ?_).trans_eq
      (by rw [integral_add hint_x (integrable_const err)]; simp [integral_const])
    linarith [(abs_le.mp (abs_f_xVirt_sub_f_theta_le hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη0 hqω
      (Nat.succ_pos T) le_rfl (t := T + 1) ω)).1]
  have hsum : ∫ ω, f (maTheta (T + 1) ω) ∂maP - fStar ≤
      (∫ ω, f (maXVirt (T + 1) ω) ∂maP - fStar) + err := by linarith
  exact (hsum.trans (add_le_add hx le_rfl)).trans_eq (by dsimp [err]; ring)

/-- Global-oracle fixed-step-size convergence rate of Analytical MicroAdam under the PL condition
for $0 \le \eta \le \frac{\epsilon}{4 L C_0}$. -/
theorem microAdam_pl_convergence
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L) (hPL : IsPLCondition f fStar μ)
    (hGrad : IsUnbiasedBoundedGrad C Q gradOracle μ_g f β₁ β₂ ε η θ₁ G)
    (hVar : HasBoundedGradVariance C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ σ)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hε : 0 < ε) (hqω : qOmega q ω_q < 1) (hη0 : 0 ≤ η) (hη_le : η ≤ ε / (4 * L * c0PL)) :
    ∫ ω, f (maTheta (T + 1) ω) ∂maP - fStar ≤ (1 - η * μ / c0PL) ^ T * (f θ₁ - fStar) +
      η * ((L * c0PL * σ ^ 2 + L * c0PL * (c1PL + c2PL ^ 2) * G ^ 2) / (μ * ε) +
        ((1 + c1PL) * G ^ 2 * (d : ℝ) + c1PL * G ^ 2) / Real.sqrt ε) +
      η ^ 2 * (3 * L ^ 2 * c0PL * c1PL ^ 2 * G ^ 2 / (2 * μ * ε ^ ((3 : ℝ) / 2)) +
        (1 + 2 * c1PL) * c1PL * L * G ^ 2 * (d : ℝ) / ε + L * c1PL ^ 2 * G ^ 2 / (2 * ε)) :=
  microAdam_pl_convergence_on hC hQ hf hPL (hGrad.on_horizon (T + 1)) (hVar.on_horizon T)
    hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hqω hη0 hη_le

/-- Tuned-step-size PL bound in `max`-contraction form for $T \ge 1$ and
$\eta = \min\{\frac{\epsilon}{4 L C_0}, \frac{2 C_0 \log T}{\mu T}\}$. -/
theorem microAdam_pl_convergence_tuned_max
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L) (hPL : IsPLCondition f fStar μ)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ (T + 1) G)
    (hVar : HasBoundedGradVarianceOn C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ T σ)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε)
    (hqω : qOmega q ω_q < 1) (hT : 1 ≤ T)
    (hη : η = min (ε / (4 * L * c0PL)) (2 * c0PL * Real.log (T : ℝ) / (μ * (T : ℝ)))) :
    ∫ ω, f (maTheta (T + 1) ω) ∂maP - fStar ≤
      max (1 / (T : ℝ) ^ 2) ((1 - ε * μ / (4 * L * c0PL ^ 2)) ^ T) * (f θ₁ - fStar) +
        Real.log (T : ℝ) / (T : ℝ) * (2 * c0PL / μ) *
          ((L * c0PL * σ ^ 2 + L * c0PL * (c1PL + c2PL ^ 2) * G ^ 2) / (μ * ε) +
            ((1 + c1PL) * G ^ 2 * (d : ℝ) + c1PL * G ^ 2) / Real.sqrt ε) +
        Real.log (T : ℝ) ^ 2 / (T : ℝ) ^ 2 * (4 * c0PL ^ 2 / μ ^ 2) *
          (3 * L ^ 2 * c0PL * c1PL ^ 2 * G ^ 2 / (2 * μ * ε ^ ((3 : ℝ) / 2)) +
            (1 + 2 * c1PL) * c1PL * L * G ^ 2 * (d : ℝ) / ε + L * c1PL ^ 2 * G ^ 2 / (2 * ε)) := by
  set C₀ := c0PL; set C₁ := c1PL; set C₂ := c2PL
  set η₁ := ε / (4 * L * C₀); set η₂ := 2 * C₀ * Real.log (T : ℝ) / (μ * (T : ℝ))
  have hC₀_pos : 0 < C₀ := constC0_pos hε; have hL_pos : 0 < L := hf.1; have hμ_pos : 0 < μ := hPL.1
  have ht1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT; have ht_pos : 0 < (T : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg ht1
  have hη0 : 0 ≤ η := hη ▸ le_min (by dsimp [η₁]; positivity) (by dsimp [η₂]; positivity)
  have hη_le1 : η ≤ η₁ := hη ▸ min_le_left _ _; have hη_le2 : η ≤ η₂ := hη ▸ min_le_right _ _
  have := constC1_nonneg_of_nonneg hβ₁0 hβ₁1 hC.2.1 hQ.1 hqω; have := constC2_nonneg hC.2.1 hQ.1 hqω
  have := hGrad.1; have : 0 < ε ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hε _
  have hbase := microAdam_pl_convergence_on hC hQ hf hPL hGrad hVar hβ₁0 hβ₁1 hβ₂0 hβ₂1
    hε hqω hη0 hη_le1
  have hpow_term : (1 - η * μ / C₀) ^ T * (f θ₁ - fStar) ≤
      max (1 / (T : ℝ) ^ 2) ((1 - ε * μ / (4 * L * C₀ ^ 2)) ^ T) * (f θ₁ - fStar) := by
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (hf.2.2.1 θ₁))
    rcases min_cases η₁ η₂ with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hη, hmin, show η₁ * μ / C₀ = ε * μ / (4 * L * C₀ ^ 2) by
        dsimp [η₁]; field_simp [hL_pos.ne', hC₀_pos.ne']]; exact le_max_right _ _
    · rw [hη, hmin, show η₂ * μ / C₀ = 2 * Real.log (T : ℝ) / (T : ℝ) by
        dsimp [η₂]; field_simp [hμ_pos.ne', hC₀_pos.ne', ht_pos.ne']]
      exact (one_sub_two_log_div_pow_le hT).trans (le_max_left _ _)
  let P₁ := (L * C₀ * σ ^ 2 + L * C₀ * (C₁ + C₂ ^ 2) * G ^ 2) / (μ * ε) +
    ((1 + C₁) * G ^ 2 * (d : ℝ) + C₁ * G ^ 2) / Real.sqrt ε
  let P₂ := 3 * L ^ 2 * C₀ * C₁ ^ 2 * G ^ 2 / (2 * μ * ε ^ ((3 : ℝ) / 2)) +
    (1 + 2 * C₁) * C₁ * L * G ^ 2 * (d : ℝ) / ε + L * C₁ ^ 2 * G ^ 2 / (2 * ε)
  have hP₁ : η * P₁ ≤ Real.log (T : ℝ) / (T : ℝ) * (2 * C₀ / μ) * P₁ :=
    (mul_le_mul_of_nonneg_right hη_le2 (by dsimp [P₁]; positivity)).trans_eq (by dsimp [η₂]; ring)
  have hP₂ : η ^ 2 * P₂ ≤ Real.log (T : ℝ) ^ 2 / (T : ℝ) ^ 2 * (4 * C₀ ^ 2 / μ ^ 2) * P₂ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη0 hη_le2 2)
      (by dsimp [P₂]; positivity)).trans_eq (by dsimp [η₂]; ring)
  exact hbase.trans (add_le_add (add_le_add hpow_term hP₁) hP₂)

/-- Tuned-step-size PL convergence rate of Analytical MicroAdam for $T \ge 1$ and
$\eta = \min\{\frac{\epsilon}{4 L C_0}, \frac{2 C_0 \log T}{\mu T}\}$, achieving an
$\widetilde{\mathcal{O}}(1 / T)$ rate with $\widetilde{\mathcal{O}}(1 / T^2)$ higher-order terms. -/
theorem microAdam_pl_convergence_tuned
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L) (hPL : IsPLCondition f fStar μ)
    (hGrad : IsUnbiasedBoundedGrad C Q gradOracle μ_g f β₁ β₂ ε η θ₁ G)
    (hVar : HasBoundedGradVariance C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ σ)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε)
    (hqω : qOmega q ω_q < 1) (hT : 1 ≤ T)
    (hη : η = min (ε / (4 * L * c0PL)) (2 * c0PL * Real.log (T : ℝ) / (μ * (T : ℝ)))) :
    ∫ ω, f (maTheta (T + 1) ω) ∂maP - fStar ≤
      2 * Real.log (T : ℝ) / (T : ℝ) *
        (L * c0PL ^ 2 / μ * ((σ ^ 2 + (c1PL + c2PL ^ 2) * G ^ 2) / (μ * ε)) +
          c0PL * (1 + c1PL) * (1 + (d : ℝ)) * G ^ 2 / (μ * Real.sqrt ε)) +
      1 / (T : ℝ) ^ 2 * (32 * L ^ 2 * c0PL ^ 4 * (f θ₁ - fStar) / (ε ^ 2 * μ ^ 2) +
        4 * c0PL ^ 2 * Real.log (T : ℝ) ^ 2 / μ ^ 2 *
          (3 * L ^ 2 * c0PL * c1PL ^ 2 * G ^ 2 / (2 * μ * ε ^ ((3 : ℝ) / 2)) +
            (1 + 2 * c1PL) * c1PL * L * G ^ 2 * (d : ℝ) / ε + L * c1PL ^ 2 * G ^ 2 / (2 * ε))) := by
  set C₀ := c0PL; set C₁ := c1PL; set C₂ := c2PL
  have hC₀_pos : 0 < C₀ := constC0_pos hε; have hL_pos : 0 < L := hf.1; have hμ_pos : 0 < μ := hPL.1
  have ht1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT; have ht_pos : 0 < (T : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg ht1
  have := constC1_nonneg_of_nonneg hβ₁0 hβ₁1 hC.2.1 hQ.1 hqω; have := constC2_nonneg hC.2.1 hQ.1 hqω
  have := hGrad.1; have : 0 < ε ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hε _
  have hmax_thm := microAdam_pl_convergence_tuned_max hC hQ hf hPL (hGrad.on_horizon (T + 1))
    (hVar.on_horizon T) hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hqω hT hη
  have hinit_le : max (1 / (T : ℝ) ^ 2) ((1 - ε * μ / (4 * L * C₀ ^ 2)) ^ T) * (f θ₁ - fStar) ≤
      1 / (T : ℝ) ^ 2 * (32 * L ^ 2 * C₀ ^ 4 * (f θ₁ - fStar) / (ε ^ 2 * μ ^ 2)) := by
    by_cases hgrad_ne : ∃ θ₀, gradient f θ₀ ≠ 0
    · have hμL : μ ≤ L := le_smooth_of_pl_of_grad_ne_zero hf hPL hgrad_ne
      have hε_le_C₀ : ε ≤ C₀ ^ 2 := by
        simpa only [Real.sq_sqrt hε.le] using
          pow_le_pow_left₀ (Real.sqrt_nonneg ε) (sqrt_eps_le_constC0 (q := q) (ω := ω_q) (G := G)) 2
      have hprod : ε ^ 2 * μ ^ 2 ≤ L ^ 2 * C₀ ^ 4 :=
        (mul_le_mul (by simpa only [← pow_mul] using pow_le_pow_left₀ hε.le hε_le_C₀ 2)
          (pow_le_pow_left₀ hμ_pos.le hμL 2) (sq_nonneg μ) (by positivity)).trans_eq (mul_comm _ _)
      have hbr1 : 1 / (T : ℝ) ^ 2 ≤ 1 / (T : ℝ) ^ 2 * (32 * L ^ 2 * C₀ ^ 4 / (ε ^ 2 * μ ^ 2)) :=
        le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).mpr
          (by linarith [show (0 : ℝ) ≤ L ^ 2 * C₀ ^ 4 by positivity]))
      have hbr2 : (1 - ε * μ / (4 * L * C₀ ^ 2)) ^ T ≤
          1 / (T : ℝ) ^ 2 * (32 * L ^ 2 * C₀ ^ 4 / (ε ^ 2 * μ ^ 2)) :=
        (one_sub_pow_le_two_div_sq (by positivity) ((div_le_one (by positivity)).mpr (by nlinarith))
          hT).trans_eq (by
            field_simp [hε.ne', hμ_pos.ne', hL_pos.ne', hC₀_pos.ne', ht_pos.ne']; ring)
      exact (mul_le_mul_of_nonneg_right (max_le hbr1 hbr2)
        (sub_nonneg.mpr (hf.2.2.1 θ₁))).trans_eq (by ring)
    · push Not at hgrad_ne; rw [eq_fStar_of_pl_of_grad_eq_zero hf hPL hgrad_ne θ₁, sub_self,
        mul_zero, mul_zero, zero_div, mul_zero]
  have hd_le : ((1 + C₁) * G ^ 2 * (d : ℝ) + C₁ * G ^ 2) / Real.sqrt ε ≤
      (1 + C₁) * (1 + (d : ℝ)) * G ^ 2 / Real.sqrt ε :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg G]) (Real.sqrt_nonneg ε)
  have hlin_le : Real.log (T : ℝ) / (T : ℝ) * (2 * C₀ / μ) *
      ((L * C₀ * σ ^ 2 + L * C₀ * (C₁ + C₂ ^ 2) * G ^ 2) / (μ * ε) +
        ((1 + C₁) * G ^ 2 * (d : ℝ) + C₁ * G ^ 2) / Real.sqrt ε) ≤
      2 * Real.log (T : ℝ) / (T : ℝ) *
        (L * C₀ ^ 2 / μ * ((σ ^ 2 + (C₁ + C₂ ^ 2) * G ^ 2) / (μ * ε)) +
          C₀ * (1 + C₁) * (1 + (d : ℝ)) * G ^ 2 / (μ * Real.sqrt ε)) :=
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd_le) (by positivity)).trans_eq (by ring)
  exact (hmax_thm.trans (add_le_add (add_le_add hinit_le hlin_le) le_rfl)).trans_eq (by ring)

end ExpectedPL
end PLAnalysis

section PLWitnesses
private noncomputable def plQuadObj (θ : EuclideanSpace ℝ (Fin 4)) : ℝ := ‖θ‖ ^ 2 / 2
private lemma gradient_plQuadObj (θ : EuclideanSpace ℝ (Fin 4)) : gradient plQuadObj θ = θ :=
  (hasGradientAt_iff_hasFDerivAt.mpr (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt θ)).gradient
private lemma isSmoothLowerBounded_plQuadObj : IsSmoothLowerBounded plQuadObj 0 1 :=
  ⟨zero_lt_one, fun θ ↦ (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt θ).differentiableAt,
    fun θ ↦ by dsimp [plQuadObj]; positivity, fun θ θ' ↦ by simp [gradient_plQuadObj]⟩
private lemma isPLCondition_plQuadObj : IsPLCondition plQuadObj 0 1 :=
  ⟨zero_lt_one, fun θ ↦ by rw [gradient_plQuadObj]; dsimp [plQuadObj]; linarith⟩
private lemma qOmega_top2_randQuant4_lt_one : qOmega (Real.sqrt (1 - (2 : ℝ) / (4 : ℝ)))
    (Real.sqrt (2 * ((4 : ℝ) - 2)) / ((2 : ℝ) ^ 4 - 1)) < 1 := by
  have hq : Real.sqrt (1 - (2 : ℝ) / (4 : ℝ)) ≤ 4 / 5 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hω : Real.sqrt (2 * ((4 : ℝ) - 2)) / ((2 : ℝ) ^ 4 - 1) = 2 / 15 := by
    rw [show (2 : ℝ) * ((4 : ℝ) - 2) = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [qOmega_def, hω]; linarith
private def e0Vec : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 0
private lemma e0Vec_apply (i : Fin 4) : e0Vec i = if i = 0 then 1 else 0 := rfl
private lemma norm_e0Vec : ‖e0Vec‖ = 1 := by
  have hsq : ‖e0Vec‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]; simp [e0Vec_apply]
  nlinarith [norm_nonneg e0Vec]
private lemma topKApply_smul_e0Vec (c : ℝ) :
    Optimization.topKApply (Fin 4) 2 (c • e0Vec) = c • e0Vec := by
  ext i; rw [Optimization.topKApply_apply]; by_cases hi : i = 0
  · subst hi; by_cases hc : c = 0
    · simp [hc]
    · have hmem : (0 : Fin 4) ∈ Optimization.topKSupport (Fin 4) 2 (c • e0Vec) := by
        by_contra hnot; have hpos : 0 < (Optimization.topKSupport (Fin 4) 2 (c • e0Vec)).card := by
          rw [Optimization.card_topKSupport_of_le (by decide)]; decide
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos; have hj0 : j ≠ 0 := fun h ↦ hnot (h ▸ hj)
        have habs := Optimization.abs_le_abs_of_mem_topKSupport hj hnot
        simp only [PiLp.smul_apply, smul_eq_mul, e0Vec_apply, ↓reduceIte, hj0,
          mul_one, mul_zero, abs_zero] at habs; exact hc (abs_nonpos_iff.mp habs)
      simp only [hmem, ↓reduceIte]
  · simp [e0Vec_apply, hi]

/-- Concrete multidimensional intended-domain witness on `EuclideanSpace ℝ (Fin 4)` jointly
satisfying all global hypotheses of `microAdam_pl_convergence` and `microAdam_pl_convergence_tuned`
with Top-$2$ gradient compression, $4$-bit `randQuant` error compression, quadratic PL objective
$f(\theta) = \frac{1}{2}\|\theta\|^2$ ($\mu = L = 1$, $f^* = 0$), $\theta_1 = e_0$, and $T = 4$. -/
theorem exists_microAdam_pl_global_instance :
    ∃ (C : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (Q : Uniform01 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (gradOracle : ℕ → Uniform01 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (f : EuclideanSpace ℝ (Fin 4) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin 4))
      (β₁ β₂ ε η q ω_q G L μ σ fStar : ℝ) (T : ℕ),
      IsContractiveGradCompressor C q ∧ IsUnbiasedErrorCompressor Q uniform01Measure ω_q ∧
      IsSmoothLowerBounded f fStar L ∧ IsPLCondition f fStar μ ∧
      IsUnbiasedBoundedGrad C Q gradOracle uniform01Measure f β₁ β₂ ε η θ₁ G ∧
      HasBoundedGradVariance C Q gradOracle uniform01Measure uniform01Measure f β₁ β₂ ε η θ₁ σ ∧
      0 ≤ β₁ ∧ β₁ < 1 ∧ 0 ≤ β₂ ∧ β₂ ≤ 1 ∧ 0 < ε ∧ qOmega q ω_q < 1 ∧ 1 ≤ T ∧ 0 < η ∧
      fStar < f θ₁ ∧ η = min (ε / (4 * L * constC0 q ω_q G ε))
        (2 * constC0 q ω_q G ε * Real.log (T : ℝ) / (μ * (T : ℝ))) := by
  set C := Optimization.topKApply (Fin 4) 2; set q := Real.sqrt (1 - (2 : ℝ) / (4 : ℝ))
  set Q := randQuant (d := 4) 4; set ω_q := Real.sqrt (2 * ((4 : ℝ) - 2)) / ((2 : ℝ) ^ 4 - 1)
  set C₀ := constC0 q ω_q 1 1; have hlog4 : 0 < Real.log ((4 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  set η := min (1 / (4 * 1 * C₀)) (2 * C₀ * Real.log ((4 : ℕ) : ℝ) / (1 * ((4 : ℕ) : ℝ)))
  have hC₀_ge1 : 1 ≤ C₀ := by
    simpa [C₀] using sqrt_eps_le_constC0 (q := q) (ω := ω_q) (G := 1) (ε := 1)
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀_ge1
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_le1 : η ≤ 1 := (min_le_left _ _).trans ((div_le_one (by positivity)).mpr (by linarith))
  let gOrac : ℕ → Uniform01 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun _ _ θ ↦ θ
  have hinv : ∀ (n : ℕ) (ω : MicroAdamSample Uniform01 Uniform01), ∃ c ∈ Set.Icc (0 : ℝ) 1,
      (microAdamCore C Q gOrac 0 (9 / 10) 1 η e0Vec n ω).1 = c • e0Vec ∧
      (microAdamCore C Q gOrac 0 (9 / 10) 1 η e0Vec n ω).2.1 = 0 := by
    intro n ω; induction n with
    | zero => exact ⟨1, ⟨zero_le_one, le_rfl⟩, (one_smul ℝ e0Vec).symm, rfl⟩
    | succ m ih =>
      obtain ⟨c, ⟨hc0, hc1⟩, hθ, he⟩ := ih
      have hv_nn := microAdamVHat_nonneg (C := C) (Q := Q) (gradOracle := gOrac) (β₁ := 0)
        (β₂ := 9 / 10) (ε := 1) (η := η) (θ₁ := e0Vec) (by norm_num) (by norm_num) (m + 1) ω
      let den := Real.sqrt (microAdamVHat C Q gOrac 0 (9 / 10) 1 η e0Vec (m + 1) ω 0 + 1)
      have hden : 1 ≤ den := Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [hv_nn 0]))
      have hs1 : η / den ≤ 1 := (div_le_one (zero_lt_one.trans_le hden)).mpr (hη_le1.trans hden)
      have hs0 : 0 ≤ η / den := div_nonneg hη_pos.le (zero_le_one.trans hden)
      refine ⟨c * (1 - η / den), ⟨mul_nonneg hc0 (by linarith),
        (mul_le_of_le_one_right hc0 (by linarith)).trans hc1⟩, ?_, ?_⟩
      · change microAdamTheta C Q gOrac 0 (9 / 10) 1 η e0Vec ((m + 1) + 1) ω = _
        rw [microAdamTheta_succ (Nat.succ_pos m), microAdamM_of_pos (Nat.succ_pos m),
          microAdamCompGrad_of_pos (Nat.succ_pos m), microAdamGrad_of_pos (Nat.succ_pos m)]
        dsimp only [gOrac, C]; rw [microAdamTheta_def, microAdamError_def, Nat.succ_sub_one,
          hθ, he, add_zero, zero_smul, sub_zero, one_smul, zero_add, topKApply_smul_e0Vec]
        ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, adamPrecond_apply,
          e0Vec_apply]; by_cases hi : i = 0
        · subst hi; simp only [↓reduceIte, den]; ring
        · simp [hi]
      · change microAdamError C Q gOrac 0 (9 / 10) 1 η e0Vec ((m + 1) + 1) ω = 0
        rw [microAdamError_succ (Nat.succ_pos m), microAdamCompGrad_of_pos (Nat.succ_pos m),
          microAdamGrad_of_pos (Nat.succ_pos m)]; dsimp only [gOrac, C, Q]
        rw [microAdamTheta_def, microAdamError_def, Nat.succ_sub_one, hθ, he, zero_add, add_zero,
          topKApply_smul_e0Vec, sub_self, randQuant_zero]
  have hGrad : IsUnbiasedBoundedGrad C Q gOrac uniform01Measure plQuadObj 0 (9 / 10) 1 η e0Vec 1 :=
    ⟨zero_le_one, fun _ ↦ measurable_snd, fun _ _ θ ↦ ⟨integrable_const θ,
      by simp [gOrac, gradient_plQuadObj, integral_const]⟩, fun t ht ω ↦ by
        rw [microAdamGrad_of_pos ht]; obtain ⟨c, ⟨hc0, hc1⟩, hθ, _⟩ := hinv (t - 1) ω
        dsimp only [gOrac]; rw [microAdamTheta_def, hθ, norm_smul, Real.norm_of_nonneg hc0,
          norm_e0Vec, mul_one]; exact hc1⟩
  have hVar : HasBoundedGradVariance C Q gOrac uniform01Measure uniform01Measure plQuadObj
      0 (9 / 10) 1 η e0Vec 0 := ⟨le_rfl, fun t ht ↦ by
    have hz : ∀ ω, microAdamGrad C Q gOrac 0 (9 / 10) 1 η e0Vec t ω -
        gradient plQuadObj (microAdamTheta C Q gOrac 0 (9 / 10) 1 η e0Vec t ω) = 0 := fun _ ↦ by
      rw [microAdamGrad_of_pos ht, gradient_plQuadObj]; exact sub_self _
    simp [hz]⟩
  exact ⟨C, Q, gOrac, plQuadObj, e0Vec, 0, 9 / 10, 1, η, q, ω_q, 1, 1, 1, 0, 0, 4,
    isContractiveGradCompressor_topK (by decide) (by decide),
    isUnbiasedErrorCompressor_randQuant (by decide) (by decide),
    isSmoothLowerBounded_plQuadObj, isPLCondition_plQuadObj, hGrad, hVar,
    le_rfl, zero_lt_one, by norm_num, by norm_num, zero_lt_one, qOmega_top2_randQuant4_lt_one,
    by decide, hη_pos, by dsimp [plQuadObj]; rw [norm_e0Vec]; norm_num, rfl⟩

/-- Concrete stochastic multidimensional witness on `EuclideanSpace ℝ (Fin 4)` jointly satisfying
all hypotheses of `microAdam_pl_convergence_on` with active $4$D Top-$2$ truncation, $4$-bit
`randQuant` error feedback, $\beta_1 = 9 / 10$, $\beta_2 = 99 / 100$, genuinely stochastic noise
($\sigma = 3 > 0$, nonzero at every sample), $\theta_1 = \frac{1}{10}(1, 2, 3, 4)$, and $T = 5$. -/
theorem exists_microAdam_pl_stochastic_on_instance :
    ∃ (C : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (Q : Uniform01 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (gradOracle : ℕ → Uniform01 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (f : EuclideanSpace ℝ (Fin 4) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin 4))
      (β₁ β₂ ε η q ω_q G L μ σ fStar : ℝ) (T : ℕ),
      IsContractiveGradCompressor C q ∧ IsUnbiasedErrorCompressor Q uniform01Measure ω_q ∧
      IsSmoothLowerBounded f fStar L ∧ IsPLCondition f fStar μ ∧
      IsUnbiasedBoundedGradOn C Q gradOracle uniform01Measure f β₁ β₂ ε η θ₁ (T + 1) G ∧
      HasBoundedGradVarianceOn C Q gradOracle uniform01Measure uniform01Measure f
        β₁ β₂ ε η θ₁ T σ ∧
      0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < ε ∧ qOmega q ω_q < 1 ∧ 0 < σ ∧ 0 < η ∧
      η ≤ ε / (4 * L * constC0 q ω_q G ε) ∧ fStar < f θ₁ ∧ 1 ≤ T ∧
      ∀ ξ, gradOracle 1 ξ θ₁ ≠ gradient f θ₁ := by
  set C := Optimization.topKApply (Fin 4) 2; set q := Real.sqrt (1 - (2 : ℝ) / (4 : ℝ))
  set Q := randQuant (d := 4) 4; set ω_q := Real.sqrt (2 * ((4 : ℝ) - 2)) / ((2 : ℝ) ^ 4 - 1)
  have hC : IsContractiveGradCompressor C q :=
    isContractiveGradCompressor_topK (by decide) (by decide)
  have hQ : IsUnbiasedErrorCompressor Q uniform01Measure ω_q :=
    isUnbiasedErrorCompressor_randQuant (by decide) (by decide)
  have hqω : qOmega q ω_q < 1 := qOmega_top2_randQuant4_lt_one
  have hQ1 := isUnbiasedErrorCompressor_randQuant (d := 4) (b := 1) (by decide) (by decide)
  let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, (1 : ℝ) / 2, 0]
  let gOrac : ℕ → Uniform01 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun _ ξ θ ↦ θ + (randQuant (d := 4) 1 ξ x₀ - x₀)
  let θ₁ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(1 : ℝ) / 10, 2 / 10, 3 / 10, 4 / 10]
  set C₀ := constC0 q ω_q 10 1; have hC₀_pos : 0 < C₀ := constC0_pos zero_lt_one
  set Bm := (1 + constC2 q ω_q + 4 * qOmega q ω_q / (1 - qOmega q ω_q ^ 2)) * 10
  have hBm_nn : 0 ≤ Bm := mul_nonneg (add_nonneg (add_nonneg zero_le_one
    (constC2_nonneg hC.2.1 hQ.1 hqω)) (div_nonneg (mul_nonneg (by norm_num)
      (qOmega_nonneg hC.2.1 hQ.1)) (sub_nonneg.mpr
        (by nlinarith [qOmega_nonneg hC.2.1 hQ.1, hqω])))) (by norm_num)
  set η := min ((1 : ℝ) / (4 * 1 * C₀)) (1 / (6 * (Bm + 1)))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hstep_bdd : η * Bm / Real.sqrt 1 ≤ 1 / 6 := by
    rw [Real.sqrt_one, div_one]; exact (mul_le_mul (min_le_right _ _) (by linarith : Bm ≤ Bm + 1)
      hBm_nn (by positivity)).trans_eq (by field_simp [show Bm + 1 ≠ 0 by positivity])
  have hx₀_norm : ‖x₀‖ ≤ 3 / 2 := by
    have : ‖x₀‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]; simp [x₀]; norm_num
    nlinarith [norm_nonneg x₀]
  have hnoise_le : ∀ ξ : Uniform01, ‖randQuant (d := 4) 1 ξ x₀ - x₀‖ ≤ 3 := fun ξ ↦ by
    have hb := hQ1.2.2.2 ξ x₀; rw [show (2 : ℝ) * (((4 : ℕ) : ℝ) - 2) = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at hb; norm_num at hb; linarith
  have hg_meas : ∀ t, Measurable (Function.uncurry (gOrac t)) := fun _ ↦ measurable_snd.add
    ((hQ1.2.1.measurable.comp (measurable_fst.prodMk measurable_const)).sub measurable_const)
  have hg_unb : ∀ θ, Integrable (fun ξ ↦ gOrac 1 ξ θ) uniform01Measure ∧
      ∫ ξ, gOrac 1 ξ θ ∂uniform01Measure = gradient plQuadObj θ := fun θ ↦ by
    have hint_q := (hQ1.isUnbiasedCompressor.1 x₀).integrable one_le_two
    have hint_n : Integrable (fun ξ ↦ randQuant (d := 4) 1 ξ x₀ - x₀) uniform01Measure :=
      hint_q.sub (integrable_const x₀)
    refine ⟨(integrable_const θ).add hint_n, ?_⟩; dsimp only [gOrac]
    rw [integral_add (integrable_const θ) hint_n, integral_sub hint_q (integrable_const x₀),
      hQ1.2.2.1 x₀, gradient_plQuadObj]; simp [integral_const]
  have hθ₁_sq : ‖θ₁‖ ^ 2 = 3 / 10 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]; simp [θ₁]; norm_num
  have hθ₁_norm : ‖θ₁‖ ≤ 1 := by nlinarith [norm_nonneg θ₁]
  have hGrad_ind : ∀ n ≤ 6, IsUnbiasedBoundedGradOn C Q gOrac uniform01Measure plQuadObj
      (9 / 10) (99 / 100) 1 η θ₁ n 10 := by
    intro n; induction n with
    | zero => refine fun _ ↦ ⟨by norm_num, hg_meas, fun _ ht1 ht0 ↦ absurd (ht1.trans ht0)
        (by omega), fun _ ht ↦ by rcases Finset.mem_Icc.mp ht with ⟨_, _⟩; omega⟩
    | succ m ih =>
      intro hm; have ihm := ih (Nat.le_of_succ_le hm)
      refine ⟨by norm_num, hg_meas, fun _ _ _ θ ↦ hg_unb θ, fun t ht ω ↦ ?_⟩
      rcases (Finset.mem_Icc.mp ht).2.lt_or_eq with hlt | rfl
      · exact ihm.2.2.2 t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, Nat.lt_succ_iff.mp hlt⟩) ω
      · have hθ_le := norm_microAdamTheta_le hC hQ ihm (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) zero_lt_one hqω (m + 1) le_rfl ω
        rw [abs_of_pos hη_pos] at hθ_le
        change ‖microAdamTheta C Q gOrac (9 / 10) (99 / 100) 1 η θ₁ (m + 1) ω‖ ≤
          ‖θ₁‖ + ((m + 1 : ℕ) : ℝ) * (η * Bm / Real.sqrt 1) at hθ_le
        have hm6 : ((m + 1 : ℕ) : ℝ) ≤ 6 := by exact_mod_cast hm
        have hθ2 : ‖microAdamTheta C Q gOrac (9 / 10) (99 / 100) 1 η θ₁ (m + 1) ω‖ ≤ 2 := by
          linarith [hθ₁_norm, hm6, mul_le_mul_of_nonneg_left hstep_bdd (Nat.cast_nonneg (m + 1))]
        rw [microAdamGrad_of_pos (Nat.succ_pos m), Nat.succ_sub_one]; dsimp only [gOrac]
        exact (norm_add_le _ _).trans (by linarith [hnoise_le (ω m).1])
  have hVar : HasBoundedGradVarianceOn C Q gOrac uniform01Measure uniform01Measure plQuadObj
      (9 / 10) (99 / 100) 1 η θ₁ 5 3 := ⟨by norm_num, fun t ht ↦ by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      (integrable_const ((3 : ℝ) ^ 2)) (ae_of_all _ fun ω ↦ ?_)).trans_eq (by simp [integral_const])
    rw [microAdamGrad_of_pos (Finset.mem_Icc.mp ht).1, gradient_plQuadObj]; dsimp only [gOrac]
    rw [add_sub_cancel_left]; exact pow_le_pow_left₀ (norm_nonneg _) (hnoise_le _) 2⟩
  have hne_grad : ∀ ξ, gOrac 1 ξ θ₁ ≠ gradient plQuadObj θ₁ := fun ξ h ↦ by
    have h0 : randQuant (d := 4) 1 ξ x₀ = x₀ := by
      simpa [gOrac, gradient_plQuadObj, sub_eq_zero] using h
    have hc2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 2) h0
    have hmin0 : vecMin x₀ = 0 := le_antisymm (by simpa [x₀] using vecMin_le x₀ 0)
      (by obtain ⟨i, hi⟩ := exists_eq_vecMin x₀; rw [← hi]; fin_cases i <;> simp [x₀])
    have hmax1 : vecMax x₀ = 1 := le_antisymm
      (by obtain ⟨i, hi⟩ := exists_eq_vecMax x₀; rw [← hi]; fin_cases i <;> simp [x₀]; norm_num)
      (by simpa [x₀] using le_vecMax x₀ 1)
    rw [randQuant_apply_of_lt 1 ξ (by linarith), hmin0, hmax1] at hc2
    simp only [x₀, Matrix.cons_val] at hc2; norm_num at hc2
    have hfl0 : (0 : ℤ) ≤ ⌊(1 / 2 : ℝ) + ξ.1⌋ := Int.floor_nonneg.mpr (by linarith [ξ.2.1])
    have hfl2 : ⌊(1 / 2 : ℝ) + ξ.1⌋ < (2 : ℤ) := Int.floor_lt.mpr (by norm_num; linarith [ξ.2.2])
    have hcases : ⌊(1 / 2 : ℝ) + ξ.1⌋ = 0 ∨ ⌊(1 / 2 : ℝ) + ξ.1⌋ = 1 := by omega
    rcases hcases with h' | h' <;> { rw [h'] at hc2; norm_num at hc2 }
  exact ⟨C, Q, gOrac, plQuadObj, θ₁, 9 / 10, 99 / 100, 1, η, q, ω_q, 10, 1, 1, 3, 0, 5,
    hC, hQ, isSmoothLowerBounded_plQuadObj, isPLCondition_plQuadObj, hGrad_ind 6 le_rfl, hVar,
    by norm_num, by norm_num, by norm_num, by norm_num, zero_lt_one, hqω,
    by norm_num, hη_pos, min_le_left _ _, by dsimp [plQuadObj]; linarith [hθ₁_sq], by decide,
    hne_grad⟩

end PLWitnesses
end Papers.arxiv_2405_15593
