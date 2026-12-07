module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Gugat, "New Lyapunov functions for
   systems with source terms", arXiv:2410.00671v1, https://arxiv.org/abs/2410.00671. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00671.BastinCoronStability
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.Semigroups.Complexification
public import TauCeti.Analysis.Semigroups.Similarity

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Semigroups.Generator.Similarity

/-!
# Complexified Bastin--Coron Semigroup, Fundamental Matrix, and Characteristic Determinant

This module sets up the complex Hilbert space complexification of the closed-loop Bastin--Coron
$C_0$-semigroup from `Papers.arxiv_2410_00671.BastinCoronSystem`, together with the entire
$2 \times 2$ spatial ODE fundamental matrix $\Phi(z, x)$ and the characteristic determinant
$$
\Delta(z) = (k - 1)\,\mathrm{cs}(z, L) - (k + 1)(z + M)\,\mathrm{sn}(z, L)
$$
governing the resolvent equation $(z I - A_{\mathbb{C}}) u = f$.

## Main results

- `HyperbolicBalance.BastinCoronStateℂ`, `HyperbolicBalance.bastinCoronSemigroupℂ`,
  `HyperbolicBalance.isComplexLinear_bastinCoronSemigroupℂ`,
  `HyperbolicBalance.isExponentiallyStableBastinCoron_of_complex_hasGrowthBound`: complex Hilbert
  state space, complex-linear $C_0$-semigroup, generator characterization, and growth-bound
  transfer back to `IsExponentiallyStableBastinCoron`.
- `HyperbolicBalance.bcCs`, `HyperbolicBalance.bcSn`, `HyperbolicBalance.bcPhi11`,
  `HyperbolicBalance.bcPhi12`, `HyperbolicBalance.bcPhi21`, `HyperbolicBalance.bcPhi22`:
  square-root-free entire definitions of $\cosh(\mu x)$, $\sinh(\mu x)/\mu$, and the fundamental
  matrix $\Phi(z, x)$ with exact derivatives, inverse identity $\Phi(x)\Phi(-x) = I$, and joint
  continuity.
- `HyperbolicBalance.bcCharDet`, `HyperbolicBalance.bcCharDet_ne_zero_of_re_nonneg`,
  `HyperbolicBalance.exists_strip_bounds`: nonvanishing of $\Delta(z)$ on the closed right
  half-plane $\mathrm{Re}\, z \ge 0$ for all $0 \le M$, $M L < \pi/2$, $|k| < 1$, and uniform
  lower/upper bounds for $|\Delta(z)|$ and $\Phi(z, x)$ on a vertical strip
  $-\delta \le \mathrm{Re}\, z \le \omega_1$.

All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped InnerProductSpace ENNReal Topology

namespace Papers.arxiv_2410_00671.HyperbolicBalance

/-! ### 1. Complexified Hilbert space and semigroup -/

/-- Complex Hilbert space `L²(0, L; ℂ)²` realized as
`WithLp 2 (Complexification (BastinCoronState L))`. -/
abbrev BastinCoronStateℂ (L : ℝ) :=
  WithLp 2 (TauCeti.Complexification (BastinCoronState L))

/-- Continuous `ℝ`-linear equivalence between `Complexification (BastinCoronState L)` and
`BastinCoronStateℂ L`. -/
def bastinCoronComplexEquiv (L : ℝ) :
    TauCeti.Complexification (BastinCoronState L) ≃L[ℝ] BastinCoronStateℂ L :=
  let fwd : TauCeti.Complexification (BastinCoronState L) →L[ℝ] BastinCoronStateℂ L :=
    LinearMap.mkContinuous
      { toFun := WithLp.toLp 2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun c z ↦ by
          change WithLp.toLp 2 (c • z) = c • WithLp.toLp 2 z
          rfl }
      2 fun z ↦ by
        have hsq : ‖WithLp.toLp 2 z‖ ^ 2 = ‖z.re‖ ^ 2 + ‖z.im‖ ^ 2 :=
          WithLp.complexification_norm_sq_eq (WithLp.toLp 2 z)
        have hre : ‖z.re‖ ≤ ‖z‖ := TauCeti.Complexification.norm_re_le z
        have him : ‖z.im‖ ≤ ‖z‖ := TauCeti.Complexification.norm_im_le z
        have h2 : ‖WithLp.toLp 2 z‖ ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
          nlinarith [norm_nonneg z.re, norm_nonneg z.im, norm_nonneg z]
        exact le_of_sq_le_sq h2 (by positivity)
  let bwd : BastinCoronStateℂ L →L[ℝ] TauCeti.Complexification (BastinCoronState L) :=
    LinearMap.mkContinuous
      { toFun := WithLp.ofLp
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun c z ↦ by
          change (c • z).ofLp = c • z.ofLp
          rfl }
      2 fun z ↦ by
        have hle : ‖z.ofLp‖ ≤ ‖z.ofLp.re‖ + ‖z.ofLp.im‖ :=
          TauCeti.Complexification.norm_le_norm_re_add_norm_im z.ofLp
        have hsq : ‖z‖ ^ 2 = ‖z.ofLp.re‖ ^ 2 + ‖z.ofLp.im‖ ^ 2 :=
          WithLp.complexification_norm_sq_eq z
        have hre : ‖z.ofLp.re‖ ≤ ‖z‖ :=
          le_of_sq_le_sq (by nlinarith [sq_nonneg ‖z.ofLp.im‖]) (norm_nonneg z)
        have him : ‖z.ofLp.im‖ ≤ ‖z‖ :=
          le_of_sq_le_sq (by nlinarith [sq_nonneg ‖z.ofLp.re‖]) (norm_nonneg z)
        change ‖z.ofLp‖ ≤ 2 * ‖z‖
        linarith
  ContinuousLinearEquiv.equivOfInverse fwd bwd (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp]
theorem bastinCoronComplexEquiv_apply {L : ℝ}
    (z : TauCeti.Complexification (BastinCoronState L)) :
    bastinCoronComplexEquiv L z = WithLp.toLp 2 z := by
  rw [bastinCoronComplexEquiv]; rfl

@[simp]
theorem bastinCoronComplexEquiv_symm_apply {L : ℝ} (z : BastinCoronStateℂ L) :
    (bastinCoronComplexEquiv L).symm z = z.ofLp := by
  rw [bastinCoronComplexEquiv]; rfl

/-- Complexified closed-loop Bastin--Coron $C_0$-semigroup acting on the complex Hilbert space
`BastinCoronStateℂ L`. -/
def bastinCoronSemigroupℂ {L : ℝ} (hL : 0 < L) (M k : ℝ) :
    TauCeti.Semigroups.StronglyContinuousSemigroup (BastinCoronStateℂ L) :=
  (bastinCoronSemigroup hL M k).complexify.similar (bastinCoronComplexEquiv L)

/-- The complexified Bastin--Coron semigroup is complex-linear. -/
theorem isComplexLinear_bastinCoronSemigroupℂ {L : ℝ} (hL : 0 < L) (M k : ℝ) :
    (bastinCoronSemigroupℂ hL M k).IsComplexLinear := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t c x
  dsimp only [bastinCoronSemigroupℂ]
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.similar_apply_apply,
    TauCeti.Semigroups.StronglyContinuousSemigroup.similar_apply_apply]
  simp only [bastinCoronComplexEquiv_apply, bastinCoronComplexEquiv_symm_apply]
  have hsmul : (c • x).ofLp = c • x.ofLp := rfl
  rw [hsmul, (bastinCoronSemigroup hL M k).isComplexLinear_complexify.map_smul t c x.ofLp]
  rfl

/-- Domain characterization for the complex generator of `bastinCoronSemigroupℂ`. -/
theorem mem_bastinCoronSemigroupℂ_domain_iff {L : ℝ} (hL : 0 < L) (M k : ℝ)
    (u : BastinCoronStateℂ L) :
    u ∈ ((bastinCoronSemigroupℂ hL M k).complexGenerator
      (isComplexLinear_bastinCoronSemigroupℂ hL M k)).domain ↔
      u.ofLp.re ∈ bastinCoronDomain hL k ∧ u.ofLp.im ∈ bastinCoronDomain hL k := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.complexGenerator_domain,
    TauCeti.Semigroups.StronglyContinuousSemigroup.mem_complexDomain_iff]
  dsimp only [bastinCoronSemigroupℂ]
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.mem_similar_domain_iff,
    bastinCoronComplexEquiv_symm_apply,
    TauCeti.Semigroups.StronglyContinuousSemigroup.mem_complexify_domain_iff,
    bastinCoronSemigroup_domain]

/-- Action of the complex generator of `bastinCoronSemigroupℂ` on real and imaginary parts. -/
theorem bastinCoronSemigroupℂ_complexGenerator_apply {L : ℝ} (hL : 0 < L) (M k : ℝ)
    (u : ((bastinCoronSemigroupℂ hL M k).complexGenerator
      (isComplexLinear_bastinCoronSemigroupℂ hL M k)).domain) :
    let hre : (u : BastinCoronStateℂ L).ofLp.re ∈ (bastinCoronOp hL M k).domain := by
      rw [bastinCoronOp_domain]
      exact ((mem_bastinCoronSemigroupℂ_domain_iff hL M k u).mp u.2).1
    let him : (u : BastinCoronStateℂ L).ofLp.im ∈ (bastinCoronOp hL M k).domain := by
      rw [bastinCoronOp_domain]
      exact ((mem_bastinCoronSemigroupℂ_domain_iff hL M k u).mp u.2).2
    (bastinCoronSemigroupℂ hL M k).complexGenerator
      (isComplexLinear_bastinCoronSemigroupℂ hL M k) u =
      WithLp.toLp 2 ⟨bastinCoronOp hL M k ⟨(u : BastinCoronStateℂ L).ofLp.re, hre⟩,
        bastinCoronOp hL M k ⟨(u : BastinCoronStateℂ L).ofLp.im, him⟩⟩ := by
  intro hre him
  have hu_dom : (u : BastinCoronStateℂ L) ∈ (bastinCoronSemigroupℂ hL M k).domain := by
    have h1 : (u : BastinCoronStateℂ L) ∈
        (bastinCoronSemigroupℂ hL M k).complexDomain
          (isComplexLinear_bastinCoronSemigroupℂ hL M k) :=
      TauCeti.Semigroups.StronglyContinuousSemigroup.complexGenerator_domain
        (bastinCoronSemigroupℂ hL M k) (isComplexLinear_bastinCoronSemigroupℂ hL M k) ▸ u.2
    exact (TauCeti.Semigroups.StronglyContinuousSemigroup.mem_complexDomain_iff
      (bastinCoronSemigroupℂ hL M k) (isComplexLinear_bastinCoronSemigroupℂ hL M k) _).mp h1
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.complexGenerator_apply]
  have h1 : (bastinCoronSemigroupℂ hL M k).generator
      ⟨(u : BastinCoronStateℂ L), by
        rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]; exact hu_dom⟩ =
      bastinCoronComplexEquiv L
        ((bastinCoronSemigroup hL M k).complexify.generator
          ⟨(bastinCoronComplexEquiv L).symm (u : BastinCoronStateℂ L), by
            rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
            exact (TauCeti.Semigroups.StronglyContinuousSemigroup.mem_similar_domain_iff
              _ _ _).mp hu_dom⟩) :=
    TauCeti.Semigroups.StronglyContinuousSemigroup.similar_generator_apply
      (bastinCoronSemigroup hL M k).complexify (bastinCoronComplexEquiv L) hu_dom
  rw [h1, bastinCoronComplexEquiv_apply]
  have hu_c : (u : BastinCoronStateℂ L).ofLp ∈ (bastinCoronSemigroup hL M k).complexify.domain := by
    simpa only [bastinCoronComplexEquiv_symm_apply] using
      (TauCeti.Semigroups.StronglyContinuousSemigroup.mem_similar_domain_iff _ _ _).mp hu_dom
  have h2 := TauCeti.Semigroups.StronglyContinuousSemigroup.complexify_generator_apply
    (bastinCoronSemigroup hL M k) hu_c
  have hsub : (⟨(bastinCoronComplexEquiv L).symm (u : BastinCoronStateℂ L), by
        rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
        exact (TauCeti.Semigroups.StronglyContinuousSemigroup.mem_similar_domain_iff
          _ _ _).mp hu_dom⟩ :
      (bastinCoronSemigroup hL M k).complexify.generator.domain) =
      ⟨(u : BastinCoronStateℂ L).ofLp, by
        rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]; exact hu_c⟩ :=
    Subtype.ext (bastinCoronComplexEquiv_symm_apply _)
  rw [hsub, h2]
  have hgen : ∀ (v : BastinCoronState L)
      (hv1 : v ∈ (bastinCoronSemigroup hL M k).generator.domain)
      (hv2 : v ∈ (bastinCoronOp hL M k).domain),
      (bastinCoronSemigroup hL M k).generator ⟨v, hv1⟩ = bastinCoronOp hL M k ⟨v, hv2⟩ := by
    have hEq := bastinCoronSemigroup_generator hL M k
    generalize (bastinCoronSemigroup hL M k).generator = G at hEq
    subst hEq
    intro v hv1 hv2; rfl
  congr 1
  exact TauCeti.Complexification.ext (hgen _ _ hre) (hgen _ _ him)

/-- A negative growth bound for `bastinCoronSemigroupℂ hL M k` implies
`IsExponentiallyStableBastinCoron hL M k`. -/
theorem isExponentiallyStableBastinCoron_of_complex_hasGrowthBound {L M k γ C : ℝ}
    (hL : 0 < L) (hγ : 0 < γ)
    (hb : (bastinCoronSemigroupℂ hL M k).HasGrowthBound (-γ) C) :
    IsExponentiallyStableBastinCoron hL M k := by
  refine ⟨C, γ, by linarith [hb.one_le], hγ, fun x₀ t ht ↦ ?_⟩
  have hnorm_in : ‖WithLp.toLp 2 (TauCeti.Complexification.ofReal x₀)‖ = ‖x₀‖ :=
    WithLp.complexification_norm_toLp_ofReal x₀
  have hnorm_out :
      ‖(bastinCoronSemigroupℂ hL M k).realOperator t
          (WithLp.toLp 2 (TauCeti.Complexification.ofReal x₀))‖ =
        ‖(bastinCoronSemigroup hL M k).realOperator t x₀‖ := by
    dsimp only [bastinCoronSemigroupℂ]
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.similar_realOperator_apply,
      bastinCoronComplexEquiv_apply, bastinCoronComplexEquiv_symm_apply, WithLp.ofLp_toLp,
      TauCeti.Semigroups.StronglyContinuousSemigroup.complexify_realOperator]
    change ‖WithLp.toLp 2 (((bastinCoronSemigroup hL M k).realOperator t).complexify
      (TauCeti.Complexification.ofReal x₀))‖ = _
    rw [ContinuousLinearMap.complexify_ofReal, WithLp.complexification_norm_toLp_ofReal]
  calc ‖(bastinCoronSemigroup hL M k).realOperator t x₀‖
      = ‖(bastinCoronSemigroupℂ hL M k).realOperator t
          (WithLp.toLp 2 (TauCeti.Complexification.ofReal x₀))‖ := hnorm_out.symm
    _ ≤ ‖(bastinCoronSemigroupℂ hL M k).realOperator t‖ *
          ‖WithLp.toLp 2 (TauCeti.Complexification.ofReal x₀)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖(bastinCoronSemigroupℂ hL M k).realOperator t‖ * ‖x₀‖ := by rw [hnorm_in]
    _ ≤ C * Real.exp (-γ * t) * ‖x₀‖ :=
        mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg x₀)

/-! ### 2. Entire even hyperbolic functions and fundamental matrix -/

/-- Entire function `evenCosh w = ∑' n, w^n / (2n)!`, satisfying `evenCosh (μ^2) = cosh μ`. -/
def evenCosh (w : ℂ) : ℂ :=
  ∑' n : ℕ, w ^ n / ((2 * n).factorial : ℂ)

/-- Entire function `evenSinh w = ∑' n, w^n / (2n + 1)!`,
satisfying `μ * evenSinh (μ^2) = sinh μ`. -/
def evenSinh (w : ℂ) : ℂ :=
  ∑' n : ℕ, w ^ n / ((2 * n + 1).factorial : ℂ)

/-- `evenCosh` is continuous on `ℂ`. -/
theorem continuous_evenCosh : Continuous evenCosh := by
  rw [continuous_iff_continuousAt]
  intro w₀
  have hball : ContinuousOn evenCosh (Metric.closedBall (0 : ℂ) (‖w₀‖ + 1)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_tsum
      (f := fun (n : ℕ) (w : Metric.closedBall (0 : ℂ) (‖w₀‖ + 1)) ↦
        (w : ℂ) ^ n / ((2 * n).factorial : ℂ))
      (u := fun n : ℕ ↦ (‖w₀‖ + 1) ^ n / (n.factorial : ℝ))
      (fun n ↦ (continuous_subtype_val.pow n).div_const _)
      (Real.summable_pow_div_factorial (‖w₀‖ + 1)) fun n w ↦ ?_
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hw : ‖(w : ℂ)‖ ≤ ‖w₀‖ + 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using w.2
    have hfac : (n.factorial : ℝ) ≤ ((2 * n).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : n ≤ 2 * n)
    calc ‖(w : ℂ)‖ ^ n / ((2 * n).factorial : ℝ)
        ≤ (‖w₀‖ + 1) ^ n / ((2 * n).factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw n) (by positivity)
      _ ≤ (‖w₀‖ + 1) ^ n / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.factorial_pos n) hfac
  exact hball.continuousAt (Metric.closedBall_mem_nhds_of_mem (by simp))

/-- `evenSinh` is continuous on `ℂ`. -/
theorem continuous_evenSinh : Continuous evenSinh := by
  rw [continuous_iff_continuousAt]
  intro w₀
  have hball : ContinuousOn evenSinh (Metric.closedBall (0 : ℂ) (‖w₀‖ + 1)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_tsum
      (f := fun (n : ℕ) (w : Metric.closedBall (0 : ℂ) (‖w₀‖ + 1)) ↦
        (w : ℂ) ^ n / ((2 * n + 1).factorial : ℂ))
      (u := fun n : ℕ ↦ (‖w₀‖ + 1) ^ n / (n.factorial : ℝ))
      (fun n ↦ (continuous_subtype_val.pow n).div_const _)
      (Real.summable_pow_div_factorial (‖w₀‖ + 1)) fun n w ↦ ?_
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hw : ‖(w : ℂ)‖ ≤ ‖w₀‖ + 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using w.2
    have hfac : (n.factorial : ℝ) ≤ ((2 * n + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : n ≤ 2 * n + 1)
    calc ‖(w : ℂ)‖ ^ n / ((2 * n + 1).factorial : ℝ)
        ≤ (‖w₀‖ + 1) ^ n / ((2 * n + 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw n) (by positivity)
      _ ≤ (‖w₀‖ + 1) ^ n / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.factorial_pos n) hfac
  exact hball.continuousAt (Metric.closedBall_mem_nhds_of_mem (by simp))

private lemma summable_complex_exp_div (z : ℂ) :
    Summable fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ‖z‖ ^ n / (n.factorial : ℝ))
    (Real.summable_pow_div_factorial ‖z‖) fun n ↦ ?_
  rw [norm_div, norm_pow, Complex.norm_natCast]

private lemma complex_exp_eq_tsum_div (z : ℂ) :
    Complex.exp z = ∑' n : ℕ, z ^ n / (n.factorial : ℂ) := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]

private lemma exists_sq_eq (w : ℂ) : ∃ μ : ℂ, μ ^ 2 = w := by
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw]⟩
  · refine ⟨Complex.exp (Complex.log w / 2), ?_⟩
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hw]

/-- `evenCosh (μ ^ 2) = Complex.cosh μ` for every `μ : ℂ`. -/
theorem evenCosh_sq (μ : ℂ) : evenCosh (μ ^ 2) = Complex.cosh μ := by
  rw [Complex.cosh, complex_exp_eq_tsum_div μ, complex_exp_eq_tsum_div (-μ),
    ← Summable.tsum_add (summable_complex_exp_div μ) (summable_complex_exp_div (-μ)),
    ← tsum_div_const]
  let f : ℕ → ℂ := fun n ↦ (μ ^ n / (n.factorial : ℂ) + (-μ) ^ n / (n.factorial : ℂ)) / 2
  have hmul2 : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b h ↦ by dsimp only at h; omega
  have hsupp : Function.support f ⊆ Set.range (fun k : ℕ ↦ 2 * k) := by
    intro n hn
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | hodd
    · exact ⟨k, by dsimp only; omega⟩
    · refine False.elim (hn ?_)
      simp only [f, hodd.neg_pow]
      ring
  have htsum : ∑' n : ℕ, f (2 * n) = ∑' n : ℕ, f n :=
    Function.Injective.tsum_eq hmul2 hsupp
  rw [← htsum]
  unfold evenCosh
  congr 1
  ext n
  have heven : Even (2 * n) := ⟨n, by omega⟩
  simp only [f, heven.neg_pow, pow_mul]
  ring

/-- `μ * evenSinh (μ ^ 2) = Complex.sinh μ` for every `μ : ℂ`. -/
theorem mul_evenSinh_sq (μ : ℂ) : μ * evenSinh (μ ^ 2) = Complex.sinh μ := by
  rw [Complex.sinh, complex_exp_eq_tsum_div μ, complex_exp_eq_tsum_div (-μ),
    ← Summable.tsum_sub (summable_complex_exp_div μ) (summable_complex_exp_div (-μ)),
    ← tsum_div_const]
  let f : ℕ → ℂ := fun n ↦ (μ ^ n / (n.factorial : ℂ) - (-μ) ^ n / (n.factorial : ℂ)) / 2
  have hodd_inj : Function.Injective (fun n : ℕ ↦ 2 * n + 1) :=
    fun a b h ↦ by dsimp only at h; omega
  have hsupp : Function.support f ⊆ Set.range (fun k : ℕ ↦ 2 * k + 1) := by
    intro n hn
    rcases Nat.even_or_odd n with hev | ⟨k, hk⟩
    · refine False.elim (hn ?_)
      simp only [f, hev.neg_pow]
      ring
    · exact ⟨k, by dsimp only; omega⟩
  have htsum : ∑' n : ℕ, f (2 * n + 1) = ∑' n : ℕ, f n :=
    Function.Injective.tsum_eq hodd_inj hsupp
  rw [← htsum]
  unfold evenSinh
  rw [← tsum_mul_left]
  congr 1
  ext n
  have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
  simp only [f, hodd.neg_pow, pow_succ, pow_mul]
  ring

@[simp]
theorem evenCosh_zero : evenCosh 0 = 1 := by
  simpa using evenCosh_sq 0

@[simp]
theorem evenSinh_zero : evenSinh 0 = 1 := by
  unfold evenSinh
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

/-- Square-root-free cosine-hyperbolic entry `bcCs M z x = cosh (μ * x)` where `μ² = z² - M²`. -/
def bcCs (M : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  evenCosh ((z ^ 2 - (M : ℂ) ^ 2) * (x : ℂ) ^ 2)

/-- Square-root-free sinc-hyperbolic entry `bcSn M z x = sinh (μ * x) / μ` where `μ² = z² - M²`. -/
def bcSn (M : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) * evenSinh ((z ^ 2 - (M : ℂ) ^ 2) * (x : ℂ) ^ 2)

theorem bcCs_eq_cosh {M : ℝ} {z μ : ℂ} (hμ : μ ^ 2 = z ^ 2 - (M : ℂ) ^ 2) (x : ℝ) :
    bcCs M z x = Complex.cosh (μ * (x : ℂ)) := by
  unfold bcCs
  rw [← hμ, ← mul_pow, evenCosh_sq]

theorem mul_bcSn_eq_sinh {M : ℝ} {z μ : ℂ} (hμ : μ ^ 2 = z ^ 2 - (M : ℂ) ^ 2) (x : ℝ) :
    μ * bcSn M z x = Complex.sinh (μ * (x : ℂ)) := by
  unfold bcSn
  rw [← hμ, ← mul_pow, ← mul_assoc, mul_evenSinh_sq]

theorem bcSn_eq_div {M : ℝ} {z μ : ℂ} (hμ : μ ^ 2 = z ^ 2 - (M : ℂ) ^ 2) (hμ0 : μ ≠ 0) (x : ℝ) :
    bcSn M z x = Complex.sinh (μ * (x : ℂ)) / μ := by
  rw [← mul_bcSn_eq_sinh hμ x, mul_div_cancel_left₀ _ hμ0]

theorem bcCs_of_sq_eq_zero {M : ℝ} {z : ℂ} (hz : z ^ 2 - (M : ℂ) ^ 2 = 0) (x : ℝ) :
    bcCs M z x = 1 := by
  simp [bcCs, hz]

theorem bcSn_of_sq_eq_zero {M : ℝ} {z : ℂ} (hz : z ^ 2 - (M : ℂ) ^ 2 = 0) (x : ℝ) :
    bcSn M z x = (x : ℂ) := by
  simp [bcSn, hz]

@[simp]
theorem bcCs_zero (M : ℝ) (z : ℂ) : bcCs M z 0 = 1 := by
  simp [bcCs]

@[simp]
theorem bcSn_zero (M : ℝ) (z : ℂ) : bcSn M z 0 = 0 := by
  simp [bcSn]

theorem bcCs_neg (M : ℝ) (z : ℂ) (x : ℝ) : bcCs M z (-x) = bcCs M z x := by
  simp [bcCs]

theorem bcSn_neg (M : ℝ) (z : ℂ) (x : ℝ) : bcSn M z (-x) = -bcSn M z x := by
  simp [bcSn]

/-- Joint continuity of `bcCs M` in `(z, x)`. -/
theorem continuous_bcCs (M : ℝ) : Continuous (fun p : ℂ × ℝ ↦ bcCs M p.1 p.2) := by
  unfold bcCs
  exact continuous_evenCosh.comp
    (((continuous_fst.pow 2).sub continuous_const).mul
      ((Complex.continuous_ofReal.comp continuous_snd).pow 2))

/-- Joint continuity of `bcSn M` in `(z, x)`. -/
theorem continuous_bcSn (M : ℝ) : Continuous (fun p : ℂ × ℝ ↦ bcSn M p.1 p.2) := by
  unfold bcSn
  exact (Complex.continuous_ofReal.comp continuous_snd).mul
    (continuous_evenSinh.comp
      (((continuous_fst.pow 2).sub continuous_const).mul
        ((Complex.continuous_ofReal.comp continuous_snd).pow 2)))

/-- Fundamental hyperbolic identity `bcCs(x)² - (z² - M²) bcSn(x)² = 1`. -/
theorem bcCs_sq_sub_bcSn_sq (M : ℝ) (z : ℂ) (x : ℝ) :
    bcCs M z x ^ 2 - (z ^ 2 - (M : ℂ) ^ 2) * bcSn M z x ^ 2 = 1 := by
  obtain ⟨μ, hμ⟩ := exists_sq_eq (z ^ 2 - (M : ℂ) ^ 2)
  rw [bcCs_eq_cosh hμ x, ← hμ]
  have hmul : μ ^ 2 * bcSn M z x ^ 2 = (μ * bcSn M z x) ^ 2 := by ring
  rw [hmul, mul_bcSn_eq_sinh hμ x]
  exact Complex.cosh_sq_sub_sinh_sq (μ * (x : ℂ))

private lemma hasDerivAt_complex_cosh (w : ℂ) :
    HasDerivAt Complex.cosh (Complex.sinh w) w := by
  have hfun : Complex.cosh = fun u : ℂ ↦ (Complex.exp u + Complex.exp (-u)) / 2 := by
    ext u; rw [Complex.cosh]
  rw [hfun, Complex.sinh]
  have hd := ((Complex.hasDerivAt_exp w).add
    ((Complex.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w))).div_const 2
  refine hd.congr_deriv ?_
  ring

private lemma hasDerivAt_complex_sinh (w : ℂ) :
    HasDerivAt Complex.sinh (Complex.cosh w) w := by
  have hfun : Complex.sinh = fun u : ℂ ↦ (Complex.exp u - Complex.exp (-u)) / 2 := by
    ext u; rw [Complex.sinh]
  rw [hfun, Complex.cosh]
  have hd := ((Complex.hasDerivAt_exp w).sub
    ((Complex.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w))).div_const 2
  refine hd.congr_deriv ?_
  ring

/-- Spatial derivative `d/dx bcCs M z x = (z² - M²) bcSn M z x`. -/
theorem hasDerivAt_bcCs (M : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (bcCs M z) ((z ^ 2 - (M : ℂ) ^ 2) * bcSn M z x) x := by
  obtain ⟨μ, hμ⟩ := exists_sq_eq (z ^ 2 - (M : ℂ) ^ 2)
  have hfun : bcCs M z = Complex.cosh ∘ fun t : ℝ ↦ μ * (t : ℂ) :=
    funext (bcCs_eq_cosh hμ)
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ ↦ μ * (t : ℂ)) μ x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).const_mul μ
  have hd := (hasDerivAt_complex_cosh (μ * (x : ℂ))).scomp x hlin
  refine hd.congr_deriv ?_
  rw [smul_eq_mul, ← mul_bcSn_eq_sinh hμ x, ← hμ]
  ring

/-- Spatial derivative `d/dx bcSn M z x = bcCs M z x`. -/
theorem hasDerivAt_bcSn (M : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (bcSn M z) (bcCs M z x) x := by
  obtain ⟨μ, hμ⟩ := exists_sq_eq (z ^ 2 - (M : ℂ) ^ 2)
  by_cases hμ0 : μ = 0
  · have hz : z ^ 2 - (M : ℂ) ^ 2 = 0 := by rw [← hμ, hμ0]; simp
    have hfun : bcSn M z = fun t : ℝ ↦ (t : ℂ) := funext (bcSn_of_sq_eq_zero hz)
    rw [hfun, bcCs_of_sq_eq_zero hz]
    simpa using (hasDerivAt_id x).ofReal_comp
  · have hfun : bcSn M z = fun t : ℝ ↦ (Complex.sinh ∘ fun s : ℝ ↦ μ * (s : ℂ)) t / μ :=
      funext (bcSn_eq_div hμ hμ0)
    rw [hfun, bcCs_eq_cosh hμ x]
    have hlin : HasDerivAt (fun t : ℝ ↦ μ * (t : ℂ)) μ x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).const_mul μ
    have hd := ((hasDerivAt_complex_sinh (μ * (x : ℂ))).scomp x hlin).div_const μ
    refine hd.congr_deriv ?_
    rw [smul_eq_mul]
    field_simp [hμ0]

/-- Entry `(1, 1)` of the fundamental matrix `Φ(z, x) = cs(x) I + sn(x) B(z)`. -/
def bcPhi11 (M : ℝ) (z : ℂ) (x : ℝ) : ℂ := bcCs M z x - z * bcSn M z x
/-- Entry `(1, 2)` of the fundamental matrix `Φ(z, x)`. -/
def bcPhi12 (M : ℝ) (z : ℂ) (x : ℝ) : ℂ := -(M : ℂ) * bcSn M z x
/-- Entry `(2, 1)` of the fundamental matrix `Φ(z, x)`. -/
def bcPhi21 (M : ℝ) (z : ℂ) (x : ℝ) : ℂ := (M : ℂ) * bcSn M z x
/-- Entry `(2, 2)` of the fundamental matrix `Φ(z, x)`. -/
def bcPhi22 (M : ℝ) (z : ℂ) (x : ℝ) : ℂ := bcCs M z x + z * bcSn M z x

theorem bcPhi11_def (M : ℝ) (z : ℂ) (x : ℝ) :
    bcPhi11 M z x = bcCs M z x - z * bcSn M z x := by rw [bcPhi11]
theorem bcPhi12_def (M : ℝ) (z : ℂ) (x : ℝ) :
    bcPhi12 M z x = -(M : ℂ) * bcSn M z x := by rw [bcPhi12]
theorem bcPhi21_def (M : ℝ) (z : ℂ) (x : ℝ) :
    bcPhi21 M z x = (M : ℂ) * bcSn M z x := by rw [bcPhi21]
theorem bcPhi22_def (M : ℝ) (z : ℂ) (x : ℝ) :
    bcPhi22 M z x = bcCs M z x + z * bcSn M z x := by rw [bcPhi22]

@[simp] theorem bcPhi11_zero (M : ℝ) (z : ℂ) : bcPhi11 M z 0 = 1 := by simp [bcPhi11]
@[simp] theorem bcPhi12_zero (M : ℝ) (z : ℂ) : bcPhi12 M z 0 = 0 := by simp [bcPhi12]
@[simp] theorem bcPhi21_zero (M : ℝ) (z : ℂ) : bcPhi21 M z 0 = 0 := by simp [bcPhi21]
@[simp] theorem bcPhi22_zero (M : ℝ) (z : ℂ) : bcPhi22 M z 0 = 1 := by simp [bcPhi22]

theorem hasDerivAt_bcPhi11 (M : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (bcPhi11 M z) (-z * bcPhi11 M z x - (M : ℂ) * bcPhi21 M z x) x := by
  unfold bcPhi11 bcPhi21
  exact ((hasDerivAt_bcCs M z x).sub ((hasDerivAt_bcSn M z x).const_mul z)).congr_deriv (by ring)

theorem hasDerivAt_bcPhi12 (M : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (bcPhi12 M z) (-z * bcPhi12 M z x - (M : ℂ) * bcPhi22 M z x) x := by
  unfold bcPhi12 bcPhi22
  exact ((hasDerivAt_bcSn M z x).const_mul (-(M : ℂ))).congr_deriv (by ring)

theorem hasDerivAt_bcPhi21 (M : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (bcPhi21 M z) ((M : ℂ) * bcPhi11 M z x + z * bcPhi21 M z x) x := by
  unfold bcPhi11 bcPhi21
  exact ((hasDerivAt_bcSn M z x).const_mul (M : ℂ)).congr_deriv (by ring)

theorem hasDerivAt_bcPhi22 (M : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (bcPhi22 M z) ((M : ℂ) * bcPhi12 M z x + z * bcPhi22 M z x) x := by
  unfold bcPhi12 bcPhi22
  exact ((hasDerivAt_bcCs M z x).add ((hasDerivAt_bcSn M z x).const_mul z)).congr_deriv (by ring)

theorem bcPhi_mul_neg_11 (M : ℝ) (z : ℂ) (x : ℝ) :
    bcPhi11 M z x * bcPhi11 M z (-x) + bcPhi12 M z x * bcPhi21 M z (-x) = 1 := by
  simp only [bcPhi11, bcPhi12, bcPhi21, bcCs_neg, bcSn_neg]
  linear_combination bcCs_sq_sub_bcSn_sq M z x

theorem bcPhi_mul_neg_12 (M : ℝ) (z : ℂ) (x : ℝ) :
    bcPhi11 M z x * bcPhi12 M z (-x) + bcPhi12 M z x * bcPhi22 M z (-x) = 0 := by
  simp only [bcPhi11, bcPhi12, bcPhi22, bcCs_neg, bcSn_neg]; ring

theorem bcPhi_mul_neg_21 (M : ℝ) (z : ℂ) (x : ℝ) :
    bcPhi21 M z x * bcPhi11 M z (-x) + bcPhi22 M z x * bcPhi21 M z (-x) = 0 := by
  simp only [bcPhi11, bcPhi21, bcPhi22, bcCs_neg, bcSn_neg]; ring

theorem bcPhi_mul_neg_22 (M : ℝ) (z : ℂ) (x : ℝ) :
    bcPhi21 M z x * bcPhi12 M z (-x) + bcPhi22 M z x * bcPhi22 M z (-x) = 1 := by
  simp only [bcPhi12, bcPhi21, bcPhi22, bcCs_neg, bcSn_neg]
  linear_combination bcCs_sq_sub_bcSn_sq M z x

/-! ### 3. Characteristic determinant, half-plane nonvanishing, and strip bounds -/

/-- Characteristic determinant
`Δ(z) = (k - 1) * bcCs M z L - (k + 1) * (z + M) * bcSn M z L`
of the closed-loop Bastin--Coron boundary value problem. -/
def bcCharDet (L M k : ℝ) (z : ℂ) : ℂ :=
  ((k - 1 : ℝ) : ℂ) * bcCs M z L - ((k + 1 : ℝ) : ℂ) * (z + (M : ℂ)) * bcSn M z L

theorem bcCharDet_def (L M k : ℝ) (z : ℂ) :
    bcCharDet L M k z =
      ((k - 1 : ℝ) : ℂ) * bcCs M z L - ((k + 1 : ℝ) : ℂ) * (z + (M : ℂ)) * bcSn M z L := by
  rw [bcCharDet]

/-- Boundary evaluation identity linking `Φ(z, L) (k, 1)ᵀ` to `bcCharDet L M k z`. -/
theorem bcPhi_boundary_diff (L M k : ℝ) (z : ℂ) :
    (bcPhi11 M z L * (k : ℂ) + bcPhi12 M z L) - (bcPhi21 M z L * (k : ℂ) + bcPhi22 M z L) =
      bcCharDet L M k z := by
  simp only [bcPhi11, bcPhi12, bcPhi21, bcPhi22, bcCharDet, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_one]
  ring

/-- `bcCharDet L M k` is continuous on `ℂ`. -/
theorem continuous_bcCharDet (L M k : ℝ) : Continuous (bcCharDet L M k) := by
  unfold bcCharDet
  have hcs : Continuous (fun z : ℂ ↦ bcCs M z L) :=
    (continuous_bcCs M).comp (continuous_id.prodMk continuous_const)
  have hsn : Continuous (fun z : ℂ ↦ bcSn M z L) :=
    (continuous_bcSn M).comp (continuous_id.prodMk continuous_const)
  exact (continuous_const.mul hcs).sub
    ((continuous_const.mul (continuous_id.add continuous_const)).mul hsn)

/-- **Lemma A (strip bound on `Re μ`)**: if `μ² = z² - M²` for `M : ℝ`, then `|μ.re| ≤ |z.re|`. -/
theorem abs_re_le_of_sq_eq {M : ℝ} {z μ : ℂ} (hμ : μ ^ 2 = z ^ 2 - (M : ℂ) ^ 2) :
    |μ.re| ≤ |z.re| := by
  have hre : μ.re ^ 2 - μ.im ^ 2 = z.re ^ 2 - z.im ^ 2 - M ^ 2 := by
    have h := congrArg Complex.re hμ
    simp only [sq, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at h
    linarith
  have him : μ.re * μ.im = z.re * z.im := by
    have h := congrArg Complex.im hμ
    simp only [sq, Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, add_zero, sub_zero] at h
    linarith
  have hsq_eq : μ.re ^ 2 * μ.im ^ 2 = z.re ^ 2 * z.im ^ 2 := by
    linear_combination (μ.re * μ.im + z.re * z.im) * him
  have hid : (μ.re ^ 2 - z.re ^ 2) * (μ.re ^ 2 + z.im ^ 2) + μ.re ^ 2 * M ^ 2 = 0 := by
    linear_combination μ.re ^ 2 * hre + hsq_eq
  have hsq : μ.re ^ 2 ≤ z.re ^ 2 := by
    by_contra hlt
    push Not at hlt
    have hpos1 : 0 < μ.re ^ 2 - z.re ^ 2 := sub_pos.mpr hlt
    have hpos2 : 0 < μ.re ^ 2 + z.im ^ 2 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    nlinarith [mul_pos hpos1 hpos2, sq_nonneg (μ.re * M)]
  exact sq_le_sq.mp hsq

private lemma exists_sq_eq_and_norm_add_ge (M : ℝ) (z : ℂ) :
    ∃ μ : ℂ, μ ^ 2 = z ^ 2 - (M : ℂ) ^ 2 ∧ ‖z‖ ≤ ‖μ + z‖ := by
  obtain ⟨μ, hμ⟩ := exists_sq_eq (z ^ 2 - (M : ℂ) ^ 2)
  have htri : 2 * ‖z‖ ≤ ‖μ + z‖ + ‖-μ + z‖ := by
    have h2 : (2 : ℂ) * z = (μ + z) + (-μ + z) := by ring
    calc 2 * ‖z‖ = ‖(2 : ℂ) * z‖ := by simp
      _ = ‖(μ + z) + (-μ + z)‖ := by rw [h2]
      _ ≤ ‖μ + z‖ + ‖-μ + z‖ := norm_add_le _ _
  by_cases h : ‖z‖ ≤ ‖μ + z‖
  · exact ⟨μ, hμ, h⟩
  · exact ⟨-μ, by simpa using hμ, by linarith⟩

private lemma bcCharDet_eq_of_M_zero (L k : ℝ) (z : ℂ) :
    bcCharDet L 0 k z = (k : ℂ) * Complex.exp (-z * (L : ℂ)) - Complex.exp (z * (L : ℂ)) := by
  have hμ : z ^ 2 = z ^ 2 - ((0 : ℝ) : ℂ) ^ 2 := by simp
  rw [bcCharDet_def, bcCs_eq_cosh hμ L]
  have hsn : (z + ((0 : ℝ) : ℂ)) * bcSn 0 z L = Complex.sinh (z * (L : ℂ)) := by
    simpa using mul_bcSn_eq_sinh hμ L
  rw [mul_assoc, hsn, Complex.cosh, Complex.sinh]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one, neg_mul]
  ring

private lemma mul_bcCharDet_factor {L M k : ℝ} {z μ : ℂ}
    (hμ : μ ^ 2 = z ^ 2 - (M : ℂ) ^ 2) :
    let w : ℂ := z + μ
    2 * w * μ * bcCharDet L M k z =
      -(w + (M : ℂ)) *
        ((w + (k : ℂ) * (M : ℂ)) * Complex.exp (μ * (L : ℂ)) -
          ((M : ℂ) + (k : ℂ) * w) * Complex.exp (-(μ * (L : ℂ)))) := by
  intro w
  rw [bcCharDet_def, bcCs_eq_cosh hμ L]
  have hsn : μ * bcSn M z L = Complex.sinh (μ * (L : ℂ)) := mul_bcSn_eq_sinh hμ L
  have hmul_sn :
      2 * w * μ * (((k - 1 : ℝ) : ℂ) * Complex.cosh (μ * (L : ℂ)) -
          ((k + 1 : ℝ) : ℂ) * (z + (M : ℂ)) * bcSn M z L) =
      2 * w * μ * ((k - 1 : ℝ) : ℂ) * Complex.cosh (μ * (L : ℂ)) -
        2 * w * ((k + 1 : ℝ) : ℂ) * (z + (M : ℂ)) * (μ * bcSn M z L) := by ring
  rw [hmul_sn, hsn, Complex.cosh, Complex.sinh]
  have hw_sq : w ^ 2 - (M : ℂ) ^ 2 = 2 * w * μ := by
    dsimp only [w]; linear_combination -hμ
  have hw_z : w ^ 2 + (M : ℂ) ^ 2 = 2 * w * z := by
    dsimp only [w]; linear_combination hμ
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]
  linear_combination
    (((k : ℂ) - 1) * (Complex.exp (μ * (L : ℂ)) + Complex.exp (-(μ * (L : ℂ)))) / 2) * hw_sq.symm -
    (((k : ℂ) + 1) * (Complex.exp (μ * (L : ℂ)) - Complex.exp (-(μ * (L : ℂ)))) / 2) * hw_z.symm

/-- **Lemma B (nonvanishing on the closed right half-plane)**: for `0 < L`, `0 ≤ M`,
`M * L < π / 2`, and `|k| < 1`, `bcCharDet L M k z ≠ 0` whenever `0 ≤ z.re`. -/
theorem bcCharDet_ne_zero_of_re_nonneg {L M k : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hML : M * L < Real.pi / 2) (hk : |k| < 1) {z : ℂ} (hz : 0 ≤ z.re) :
    bcCharDet L M k z ≠ 0 := by
  rcases hM.eq_or_lt with rfl | hMpos
  · rw [bcCharDet_eq_of_M_zero]
    intro h0
    have heq : (k : ℂ) * Complex.exp (-z * (L : ℂ)) = Complex.exp (z * (L : ℂ)) :=
      sub_eq_zero.mp h0
    have hnorm := congrArg norm heq
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, neg_mul] at hnorm
    have hge1 : 1 ≤ Real.exp (z.re * L) := Real.one_le_exp (mul_nonneg hz hL.le)
    have hle1 : Real.exp (-(z.re * L)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hlt : |k| * Real.exp (-(z.re * L)) < 1 := by
      calc |k| * Real.exp (-(z.re * L)) ≤ |k| * 1 :=
            mul_le_mul_of_nonneg_left hle1 (abs_nonneg k)
        _ < 1 := by linarith
    linarith
  · obtain ⟨μ₀, hμ₀⟩ := exists_sq_eq (z ^ 2 - (M : ℂ) ^ 2)
    have hprod : (z + μ₀) * (z - μ₀) = (M : ℂ) ^ 2 := by linear_combination -hμ₀
    have hnorm_prod : ‖z + μ₀‖ * ‖z - μ₀‖ = M ^ 2 := by
      have h := congrArg norm hprod
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hMpos] at h
      exact h
    obtain ⟨μ, hμ, hw_ge⟩ : ∃ μ : ℂ, μ ^ 2 = z ^ 2 - (M : ℂ) ^ 2 ∧ M ≤ ‖z + μ‖ := by
      by_cases h : M ≤ ‖z + μ₀‖
      · exact ⟨μ₀, hμ₀, h⟩
      · push Not at h
        refine ⟨-μ₀, by simpa using hμ₀, ?_⟩
        by_contra hlt
        push Not at hlt
        have hlt' : ‖z - μ₀‖ < M := by simpa [sub_eq_add_neg] using hlt
        nlinarith [norm_nonneg (z + μ₀), norm_nonneg (z - μ₀)]
    set w : ℂ := z + μ
    have hw_pos : 0 < ‖w‖ := hMpos.trans_le hw_ge
    have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
    have hzm : z - μ = (M : ℂ) ^ 2 / w := by
      rw [eq_div_iff hw_ne]
      dsimp only [w]
      linear_combination -hμ
    have hz_eq : (2 : ℂ) * z = w + (M : ℂ) ^ 2 / w := by
      rw [← hzm]; dsimp only [w]; ring
    have hμ_eq : (2 : ℂ) * μ = w - (M : ℂ) ^ 2 / w := by
      rw [← hzm]; dsimp only [w]; ring
    have hdiv_re : ((M : ℂ) ^ 2 / w).re = M ^ 2 * w.re / ‖w‖ ^ 2 := by
      rw [div_eq_mul_inv, Complex.mul_re]
      simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, sub_zero, add_zero, Complex.inv_re, Complex.normSq_eq_norm_sq]
      ring
    have hw_re_nonneg : 0 ≤ w.re := by
      have hre := congrArg Complex.re hz_eq
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
        Complex.add_re, hdiv_re] at hre
      have hfac : 0 < 1 + M ^ 2 / ‖w‖ ^ 2 := by positivity
      have heq : 2 * z.re = w.re * (1 + M ^ 2 / ‖w‖ ^ 2) := by
        rw [hre]; ring
      nlinarith
    have hμ_re_nonneg : 0 ≤ μ.re := by
      have hre := congrArg Complex.re hμ_eq
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
        Complex.sub_re, hdiv_re] at hre
      have hfac : 0 ≤ 1 - M ^ 2 / ‖w‖ ^ 2 := by
        rw [sub_nonneg, div_le_one (sq_pos_of_pos hw_pos)]
        nlinarith
      have heq : 2 * μ.re = w.re * (1 - M ^ 2 / ‖w‖ ^ 2) := by
        rw [hre]; ring
      nlinarith
    rcases hw_ge.eq_or_lt with hw_eq | hw_gt
    · -- Case ‖w‖ = M: z ∈ [0, M] is real and μ is purely imaginary with |μ| ≤ M
      have hdiv_conj : (M : ℂ) ^ 2 / w = starRingEnd ℂ w := by
        rw [div_eq_iff hw_ne, hw_eq]
        exact (Complex.conj_mul' w).symm
      have hz_real : z = (w.re : ℂ) := by
        have h := hz_eq
        rw [hdiv_conj, Complex.add_conj] at h
        have hre := congrArg Complex.re h
        have him := congrArg Complex.im h
        simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre him
        apply Complex.ext
        · simp only [Complex.ofReal_re]; linarith
        · simp only [Complex.ofReal_im]; linarith
      have hμ_imag : μ = (w.im : ℂ) * Complex.I := by
        have h := hμ_eq
        rw [hdiv_conj, Complex.sub_conj] at h
        have h2 : (2 : ℂ) * μ = (2 : ℂ) * ((w.im : ℂ) * Complex.I) := by
          rw [h]; push_cast; ring
        exact mul_left_cancel₀ two_ne_zero h2
      have habs_im : |w.im| ≤ M := by
        calc |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
          _ = M := hw_eq.symm
      have hcos_pos : 0 < Real.cos (w.im * L) := by
        refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
        · have : -(M * L) ≤ w.im * L := by
            have := neg_abs_le w.im; nlinarith
          linarith
        · have : w.im * L ≤ M * L := by
            have := le_abs_self w.im; nlinarith
          linarith
      have hcs_eq : bcCs M z L = (Real.cos (w.im * L) : ℂ) := by
        rw [bcCs_eq_cosh hμ L, hμ_imag, show (w.im : ℂ) * Complex.I * (L : ℂ) =
          ((w.im * L : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.cosh_mul_I,
          Complex.ofReal_cos]
      have hsn_real : ∃ s : ℝ, 0 < s ∧ bcSn M z L = (s : ℂ) := by
        by_cases him0 : w.im = 0
        · refine ⟨L, hL, ?_⟩
          have hμ0' : μ = 0 := by rw [hμ_imag, him0]; simp
          have hz0 : z ^ 2 - (M : ℂ) ^ 2 = 0 := by rw [← hμ, hμ0']; simp
          exact bcSn_of_sq_eq_zero hz0 L
        · refine ⟨Real.sin (w.im * L) / w.im, ?_, ?_⟩
          · rcases lt_or_gt_of_ne him0 with hneg | hpos
            · have hpos' : 0 < (-w.im) * L := by nlinarith
              have hlt' : (-w.im) * L < Real.pi := by
                have := neg_abs_le w.im; nlinarith [Real.pi_pos]
              have hsin : 0 < Real.sin ((-w.im) * L) := Real.sin_pos_of_pos_of_lt_pi hpos' hlt'
              have heq : Real.sin (w.im * L) / w.im = Real.sin ((-w.im) * L) / (-w.im) := by
                rw [neg_mul, Real.sin_neg, neg_div_neg_eq]
              rw [heq]
              exact div_pos hsin (by linarith)
            · have hpos' : 0 < w.im * L := by nlinarith
              have hlt' : w.im * L < Real.pi := by
                have := le_abs_self w.im; nlinarith [Real.pi_pos]
              exact div_pos (Real.sin_pos_of_pos_of_lt_pi hpos' hlt') hpos
          · have hμne : μ ≠ 0 := by
              rw [hμ_imag]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr him0) Complex.I_ne_zero
            rw [bcSn_eq_div hμ hμne L, hμ_imag,
              show (w.im : ℂ) * Complex.I * (L : ℂ) = ((w.im * L : ℝ) : ℂ) * Complex.I by
                push_cast; ring,
              Complex.sinh_mul_I, ← Complex.ofReal_sin, Complex.ofReal_div]
            field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr him0]
      obtain ⟨s, hs_pos, hsn_eq⟩ := hsn_real
      intro hdet0
      have hre0 := congrArg Complex.re hdet0
      rw [bcCharDet_def, hcs_eq, hsn_eq, hz_real] at hre0
      simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero] at hre0
      have hk1 : k - 1 < 0 := by linarith [(abs_lt.mp hk).2]
      have hk2 : 0 < k + 1 := by linarith [(abs_lt.mp hk).1]
      have hterm1 : (k - 1) * Real.cos (w.im * L) < 0 := mul_neg_of_neg_of_pos hk1 hcos_pos
      have hterm2 : 0 < (k + 1) * (w.re + M) * s := mul_pos (mul_pos hk2 (by linarith)) hs_pos
      linarith
    · -- Case ‖w‖ > M: use exact factorization
      have hμ_ne : μ ≠ 0 := by
        intro h0
        have hwz : w = z := by simp [w, h0]
        have hμ0_sq : μ ^ 2 = 0 := by simp [h0]
        have hsq : w ^ 2 = (M : ℂ) ^ 2 := by
          rw [hwz]; linear_combination -hμ + hμ0_sq
        have hn := congrArg norm hsq
        simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos] at hn
        nlinarith
      have hfac := mul_bcCharDet_factor (L := L) (k := k) hμ
      dsimp only at hfac
      intro hdet0
      rw [hdet0, mul_zero] at hfac
      have hwM_ne : w + (M : ℂ) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
        linarith
      have hdiff0 : (w + (k : ℂ) * (M : ℂ)) * Complex.exp (μ * (L : ℂ)) -
          ((M : ℂ) + (k : ℂ) * w) * Complex.exp (-(μ * (L : ℂ))) = 0 := by
        rcases mul_eq_zero.mp hfac.symm with h1 | h2
        · exact False.elim (hwM_ne (neg_eq_zero.mp h1))
        · exact h2
      have heq_norm := congrArg norm (sub_eq_zero.mp hdiff0)
      simp only [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at heq_norm
      have hsq_diff : ‖w + (k : ℂ) * (M : ℂ)‖ ^ 2 - ‖(M : ℂ) + (k : ℂ) * w‖ ^ 2 =
          (1 - k ^ 2) * (‖w‖ ^ 2 - M ^ 2) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
          add_zero]
        ring
      have hk_sq : k ^ 2 < 1 := by nlinarith [abs_lt.mp hk]
      have hnorm_lt : ‖(M : ℂ) + (k : ℂ) * w‖ < ‖w + (k : ℂ) * (M : ℂ)‖ := by
        have hprod_pos : 0 < (1 - k ^ 2) * (‖w‖ ^ 2 - M ^ 2) :=
          mul_pos (by linarith) (by nlinarith)
        have hlt_sq : ‖(M : ℂ) + (k : ℂ) * w‖ ^ 2 < ‖w + (k : ℂ) * (M : ℂ)‖ ^ 2 := by
          linarith
        nlinarith [norm_nonneg (w + (k : ℂ) * (M : ℂ)), norm_nonneg ((M : ℂ) + (k : ℂ) * w)]
      have hexp_le : Real.exp (-(μ.re * L)) ≤ Real.exp (μ.re * L) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hexp_pos : 0 < Real.exp (μ.re * L) := Real.exp_pos _
      have hstrict :
          ‖(M : ℂ) + (k : ℂ) * w‖ * Real.exp (-(μ.re * L)) <
            ‖w + (k : ℂ) * (M : ℂ)‖ * Real.exp (μ.re * L) := by
        calc ‖(M : ℂ) + (k : ℂ) * w‖ * Real.exp (-(μ.re * L))
            ≤ ‖(M : ℂ) + (k : ℂ) * w‖ * Real.exp (μ.re * L) :=
              mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
          _ < ‖w + (k : ℂ) * (M : ℂ)‖ * Real.exp (μ.re * L) :=
              mul_lt_mul_of_pos_right hnorm_lt hexp_pos
      linarith

private lemma bcCharDet_large_norm_eq {L M k : ℝ} {z μ : ℂ}
    (hμ : μ ^ 2 = z ^ 2 - (M : ℂ) ^ 2) (hμ0 : μ ≠ 0) :
    bcCharDet L M k z =
      ((k : ℂ) * Complex.exp (-(μ * (L : ℂ))) - Complex.exp (μ * (L : ℂ))) -
        (((k + 1 : ℝ) : ℂ) / 2) * ((z - μ + (M : ℂ)) / μ) *
          (Complex.exp (μ * (L : ℂ)) - Complex.exp (-(μ * (L : ℂ)))) := by
  rw [bcCharDet_def, bcCs_eq_cosh hμ L, bcSn_eq_div hμ hμ0 L, Complex.cosh, Complex.sinh]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]
  field_simp [hμ0]
  ring

/-- **Lemma C (uniform strip bounds)**: given `0 < L`, `0 ≤ M`, `M * L < π / 2`, `|k| < 1`, and
`0 ≤ ω₁`, there exist `δ > 0`, `cΔ > 0`, and `CΦ > 0` such that on the entire vertical strip
`-δ ≤ z.re ≤ ω₁`:
1. `cΔ ≤ ‖bcCharDet L M k z‖`;
2. `‖bcCs M z x‖ ≤ CΦ`, `‖bcSn M z x‖ ≤ CΦ`, and `‖z * bcSn M z x‖ ≤ CΦ` for all `x ∈ [-L, L]`. -/
theorem exists_strip_bounds {L M k ω₁ : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hML : M * L < Real.pi / 2) (hk : |k| < 1) (hω₁ : 0 ≤ ω₁) :
    ∃ (δ cΔ CΦ : ℝ), 0 < δ ∧ 0 < cΔ ∧ 0 < CΦ ∧
      (∀ z : ℂ, -δ ≤ z.re → z.re ≤ ω₁ → cΔ ≤ ‖bcCharDet L M k z‖) ∧
      (∀ z : ℂ, -δ ≤ z.re → z.re ≤ ω₁ → ∀ x ∈ Set.Icc (-L) L,
        ‖bcCs M z x‖ ≤ CΦ ∧ ‖bcSn M z x‖ ≤ CΦ ∧ ‖z * bcSn M z x‖ ≤ CΦ) := by
  -- Step 1: choose δ₀ > 0 small enough that exp(-2 δ₀ L) - |k| exp(2 δ₀ L) > 0
  set θ : ℝ := (|k| + 1) / 2
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith [abs_nonneg k]
  have hθ_lt : θ < 1 := by dsimp [θ]; linarith
  have hk_lt_θ : |k| < θ := by dsimp [θ]; linarith
  set δ₀ : ℝ := Real.log (1 / θ) / (4 * L)
  have hδ₀_pos : 0 < δ₀ := by
    dsimp [δ₀]
    refine div_pos (Real.log_pos ?_) (by linarith)
    rw [one_lt_div hθ_pos]; exact hθ_lt
  have hgap_pos : 0 < Real.exp (-(2 * δ₀ * L)) - |k| * Real.exp (2 * δ₀ * L) := by
    have hexp4 : Real.exp (4 * δ₀ * L) = 1 / θ := by
      rw [show 4 * δ₀ * L = Real.log (1 / θ) by dsimp [δ₀]; field_simp [hL.ne'],
        Real.exp_log (one_div_pos.mpr hθ_pos)]
    have hprod : Real.exp (-(2 * δ₀ * L)) * Real.exp (2 * δ₀ * L) = 1 := by
      rw [← Real.exp_add]; simp
    have hsq : Real.exp (2 * δ₀ * L) * Real.exp (2 * δ₀ * L) = 1 / θ := by
      rw [← Real.exp_add, show 2 * δ₀ * L + 2 * δ₀ * L = 4 * δ₀ * L by ring, hexp4]
    have hmul_lt : |k| * (1 / θ) < 1 := by
      rw [mul_one_div, div_lt_one hθ_pos]; exact hk_lt_θ
    have hpos_e : 0 < Real.exp (2 * δ₀ * L) := Real.exp_pos _
    have h1 : |k| * Real.exp (2 * δ₀ * L) * Real.exp (2 * δ₀ * L) <
        Real.exp (-(2 * δ₀ * L)) * Real.exp (2 * δ₀ * L) := by
      rw [mul_assoc, hsq, hprod]; exact hmul_lt
    nlinarith
  set gap : ℝ := Real.exp (-(2 * δ₀ * L)) - |k| * Real.exp (2 * δ₀ * L)
  set A_strip : ℝ := Real.exp ((ω₁ + δ₀) * L) + Real.exp (2 * δ₀ * L)
  have hA_pos : 0 < A_strip := by positivity
  -- Step 2: choose R₀ large enough for asymptotic control when |z.im| ≥ R₀
  set R₀ : ℝ := max (2 * M + 1)
    (max (M ^ 2 / δ₀ + 1) (2 * (|k| + 1) * (M ^ 2 + M + 1) * A_strip / gap + 1))
  have hR₀_pos : 0 < R₀ := by
    have : 0 < 2 * M + 1 := by linarith
    exact this.trans_le (le_max_left _ _)
  have hR₀_1 : 2 * M + 1 ≤ R₀ := le_max_left _ _
  have hR₀_2 : M ^ 2 / δ₀ + 1 ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hR₀_3 : 2 * (|k| + 1) * (M ^ 2 + M + 1) * A_strip / gap + 1 ≤ R₀ :=
    (le_max_right _ _).trans (le_max_right _ _)
  -- Step 3: prove large-|z.im| lower bound on |bcCharDet| and upper bound on cs, sn, z*sn
  have hlarge : ∀ z : ℂ, -δ₀ ≤ z.re → z.re ≤ ω₁ → R₀ ≤ |z.im| →
      gap / 2 ≤ ‖bcCharDet L M k z‖ ∧
      ∀ x ∈ Set.Icc (-L) L,
        ‖bcCs M z x‖ ≤ Real.exp (max δ₀ ω₁ * L) ∧
        ‖bcSn M z x‖ ≤ 2 * Real.exp (max δ₀ ω₁ * L) ∧
        ‖z * bcSn M z x‖ ≤ 2 * Real.exp (max δ₀ ω₁ * L) := by
    intro z hzlo hzhi hzim
    have hznorm : R₀ ≤ ‖z‖ := hzim.trans (Complex.abs_im_le_norm z)
    have hznorm_pos : 0 < ‖z‖ := hR₀_pos.trans_le hznorm
    obtain ⟨μ, hμ, hμz⟩ := exists_sq_eq_and_norm_add_ge M z
    have hprod : (μ - z) * (μ + z) = -(M : ℂ) ^ 2 := by linear_combination hμ
    have hdiff_le : ‖μ - z‖ ≤ M ^ 2 / ‖z‖ := by
      have hnp : ‖μ - z‖ * ‖μ + z‖ = M ^ 2 := by
        have h := congrArg norm hprod
        simp only [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          sq_abs] at h
        exact h
      have hpos : 0 < ‖μ + z‖ := hznorm_pos.trans_le hμz
      calc ‖μ - z‖ = M ^ 2 / ‖μ + z‖ := (eq_div_iff hpos.ne').mpr hnp
        _ ≤ M ^ 2 / ‖z‖ := div_le_div_of_nonneg_left (sq_nonneg M) hznorm_pos hμz
    have hdiff_le_half : ‖μ - z‖ ≤ ‖z‖ / 2 := by
      have h1 : 2 * M ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
      calc ‖μ - z‖ ≤ M ^ 2 / ‖z‖ := hdiff_le
        _ ≤ ‖z‖ / 2 := by rw [div_le_div_iff₀ hznorm_pos two_pos]; linarith
    have hμ_ge : ‖z‖ / 2 ≤ ‖μ‖ := by
      have htri : ‖z‖ - ‖μ‖ ≤ ‖μ - z‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le z μ
      linarith
    have hμ_pos : 0 < ‖μ‖ := by linarith
    have hμ_ne : μ ≠ 0 := norm_pos_iff.mp hμ_pos
    have hdiff_le_δ₀ : ‖μ - z‖ ≤ δ₀ := by
      have h1 : M ^ 2 / δ₀ ≤ ‖z‖ := by linarith
      calc ‖μ - z‖ ≤ M ^ 2 / ‖z‖ := hdiff_le
        _ ≤ δ₀ := by
          rw [div_le_iff₀ hznorm_pos]
          have := (div_le_iff₀ hδ₀_pos).mp h1
          linarith
    have hre_diff : |μ.re - z.re| ≤ δ₀ :=
      (Complex.abs_re_le_norm (μ - z)).trans hdiff_le_δ₀
    have hμre_lo : -(2 * δ₀) ≤ μ.re := by linarith [(abs_le.mp hre_diff).1]
    have hμre_hi : μ.re ≤ ω₁ + δ₀ := by linarith [(abs_le.mp hre_diff).2]
    have hμre_abs : |μ.re| ≤ max δ₀ ω₁ := by
      have habs := abs_re_le_of_sq_eq hμ
      have hz_abs : |z.re| ≤ max δ₀ ω₁ :=
        abs_le.mpr ⟨by linarith [le_max_left δ₀ ω₁], hzhi.trans (le_max_right δ₀ ω₁)⟩
      exact habs.trans hz_abs
    constructor
    · -- Lower bound on ‖bcCharDet L M k z‖
      rw [bcCharDet_large_norm_eq hμ hμ_ne]
      have hmain : gap ≤ ‖(k : ℂ) * Complex.exp (-(μ * (L : ℂ))) - Complex.exp (μ * (L : ℂ))‖ := by
        have htri := norm_sub_norm_le (Complex.exp (μ * (L : ℂ)))
          ((k : ℂ) * Complex.exp (-(μ * (L : ℂ))))
        rw [norm_sub_rev] at htri
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
          Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero] at htri
        have he1 : Real.exp (-(2 * δ₀ * L)) ≤ Real.exp (μ.re * L) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have he2 : Real.exp (-(μ.re * L)) ≤ Real.exp (2 * δ₀ * L) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hk2 : |k| * Real.exp (-(μ.re * L)) ≤ |k| * Real.exp (2 * δ₀ * L) :=
          mul_le_mul_of_nonneg_left he2 (abs_nonneg k)
        dsimp only [gap]
        linarith
      have herr :
          ‖(((k + 1 : ℝ) : ℂ) / 2) * ((z - μ + (M : ℂ)) / μ) *
              (Complex.exp (μ * (L : ℂ)) - Complex.exp (-(μ * (L : ℂ))))‖ ≤ gap / 2 := by
        have hk1 : ‖(((k + 1 : ℝ) : ℂ) / 2)‖ ≤ (|k| + 1) / 2 := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
          exact div_le_div_of_nonneg_right ((abs_add_le k 1).trans (by simp)) (by positivity)
        have hnum : ‖z - μ + (M : ℂ)‖ ≤ M ^ 2 + M + 1 := by
          have h1 : ‖z - μ‖ ≤ M ^ 2 := by
            rw [norm_sub_rev]
            calc ‖μ - z‖ ≤ M ^ 2 / ‖z‖ := hdiff_le
              _ ≤ M ^ 2 / 1 := div_le_div_of_nonneg_left (sq_nonneg M) one_pos (by linarith)
              _ = M ^ 2 := div_one _
          calc ‖z - μ + (M : ℂ)‖ ≤ ‖z - μ‖ + ‖(M : ℂ)‖ := norm_add_le _ _
            _ = ‖z - μ‖ + M := by simp [abs_of_nonneg hM]
            _ ≤ M ^ 2 + M + 1 := by linarith
        have hquot : ‖(z - μ + (M : ℂ)) / μ‖ ≤ 2 * (M ^ 2 + M + 1) / R₀ := by
          rw [norm_div]
          calc ‖z - μ + (M : ℂ)‖ / ‖μ‖
              ≤ (M ^ 2 + M + 1) / (R₀ / 2) :=
                div_le_div₀ (by positivity) hnum (by positivity) (by linarith)
            _ = 2 * (M ^ 2 + M + 1) / R₀ := by ring
        have hexp_diff : ‖Complex.exp (μ * (L : ℂ)) - Complex.exp (-(μ * (L : ℂ)))‖ ≤ A_strip := by
          calc ‖Complex.exp (μ * (L : ℂ)) - Complex.exp (-(μ * (L : ℂ)))‖
              ≤ ‖Complex.exp (μ * (L : ℂ))‖ + ‖Complex.exp (-(μ * (L : ℂ)))‖ := norm_sub_le _ _
            _ = Real.exp (μ.re * L) + Real.exp (-(μ.re * L)) := by
                simp [Complex.norm_exp, Complex.mul_re]
            _ ≤ Real.exp ((ω₁ + δ₀) * L) + Real.exp (2 * δ₀ * L) :=
                add_le_add (Real.exp_le_exp.mpr (by nlinarith))
                  (Real.exp_le_exp.mpr (by nlinarith))
        calc ‖(((k + 1 : ℝ) : ℂ) / 2) * ((z - μ + (M : ℂ)) / μ) *
                (Complex.exp (μ * (L : ℂ)) - Complex.exp (-(μ * (L : ℂ))))‖
            = ‖(((k + 1 : ℝ) : ℂ) / 2)‖ * ‖(z - μ + (M : ℂ)) / μ‖ *
                ‖Complex.exp (μ * (L : ℂ)) - Complex.exp (-(μ * (L : ℂ)))‖ := by
              rw [norm_mul, norm_mul]
          _ ≤ ((|k| + 1) / 2) * (2 * (M ^ 2 + M + 1) / R₀) * A_strip :=
              mul_le_mul (mul_le_mul hk1 hquot (norm_nonneg _) (by positivity))
                hexp_diff (norm_nonneg _) (by positivity)
          _ = (|k| + 1) * (M ^ 2 + M + 1) * A_strip / R₀ := by ring
          _ ≤ gap / 2 := by
              rw [div_le_div_iff₀ hR₀_pos two_pos]
              have h3 : 2 * (|k| + 1) * (M ^ 2 + M + 1) * A_strip / gap ≤ R₀ := by linarith
              have := (div_le_iff₀ hgap_pos).mp h3
              linarith
      have hsub := norm_sub_norm_le
        ((k : ℂ) * Complex.exp (-(μ * (L : ℂ))) - Complex.exp (μ * (L : ℂ)))
        ((((k + 1 : ℝ) : ℂ) / 2) * ((z - μ + (M : ℂ)) / μ) *
          (Complex.exp (μ * (L : ℂ)) - Complex.exp (-(μ * (L : ℂ)))))
      linarith
    · -- Upper bounds on ‖bcCs‖, ‖bcSn‖, ‖z * bcSn‖ for x ∈ [-L, L]
      intro x hx
      have hx_abs : |x| ≤ L := abs_le.mpr hx
      have hμx_abs : |μ.re * x| ≤ max δ₀ ω₁ * L := by
        rw [abs_mul]
        exact mul_le_mul hμre_abs hx_abs (abs_nonneg x) (le_trans hδ₀_pos.le (le_max_left _ _))
      have hcosh : ‖Complex.cosh (μ * (x : ℂ))‖ ≤ Real.exp (max δ₀ ω₁ * L) := by
        rw [Complex.cosh, norm_div, Complex.norm_ofNat]
        calc ‖Complex.exp (μ * (x : ℂ)) + Complex.exp (-(μ * (x : ℂ)))‖ / 2
            ≤ (‖Complex.exp (μ * (x : ℂ))‖ + ‖Complex.exp (-(μ * (x : ℂ)))‖) / 2 :=
              div_le_div_of_nonneg_right (norm_add_le _ _) two_pos.le
          _ = (Real.exp (μ.re * x) + Real.exp (-(μ.re * x))) / 2 := by
              simp [Complex.norm_exp, Complex.mul_re]
          _ ≤ (Real.exp (max δ₀ ω₁ * L) + Real.exp (max δ₀ ω₁ * L)) / 2 := by
              have h1 : μ.re * x ≤ max δ₀ ω₁ * L := (le_abs_self _).trans hμx_abs
              have h2 : -(μ.re * x) ≤ max δ₀ ω₁ * L := (neg_le_abs _).trans hμx_abs
              linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
          _ = Real.exp (max δ₀ ω₁ * L) := by ring
      have hsinh : ‖Complex.sinh (μ * (x : ℂ))‖ ≤ Real.exp (max δ₀ ω₁ * L) := by
        rw [Complex.sinh, norm_div, Complex.norm_ofNat]
        calc ‖Complex.exp (μ * (x : ℂ)) - Complex.exp (-(μ * (x : ℂ)))‖ / 2
            ≤ (‖Complex.exp (μ * (x : ℂ))‖ + ‖Complex.exp (-(μ * (x : ℂ)))‖) / 2 :=
              div_le_div_of_nonneg_right (norm_sub_le _ _) two_pos.le
          _ = (Real.exp (μ.re * x) + Real.exp (-(μ.re * x))) / 2 := by
              simp [Complex.norm_exp, Complex.mul_re]
          _ ≤ (Real.exp (max δ₀ ω₁ * L) + Real.exp (max δ₀ ω₁ * L)) / 2 := by
              have h1 : μ.re * x ≤ max δ₀ ω₁ * L := (le_abs_self _).trans hμx_abs
              have h2 : -(μ.re * x) ≤ max δ₀ ω₁ * L := (neg_le_abs _).trans hμx_abs
              linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
          _ = Real.exp (max δ₀ ω₁ * L) := by ring
      have hinvμ : (‖μ‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hμ_pos two_pos]
        linarith
      have hzdivμ : ‖z‖ / ‖μ‖ ≤ 2 := by
        rw [div_le_iff₀ hμ_pos]; linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [bcCs_eq_cosh hμ x]; exact hcosh
      · rw [bcSn_eq_div hμ hμ_ne x, norm_div, div_eq_mul_inv, mul_comm]
        exact mul_le_mul hinvμ hsinh (norm_nonneg _) two_pos.le
      · rw [bcSn_eq_div hμ hμ_ne x, norm_mul, norm_div, ← mul_div_assoc, mul_div_right_comm]
        exact mul_le_mul hzdivμ hsinh (norm_nonneg _) two_pos.le
  -- Step 4: compact rectangle control on [0, ω₁] × [-R₀, R₀] and continuity extension to [-δ, ω₁]
  let rect0 : Set ℂ :=
    Complex.equivRealProdCLM.symm '' (Set.Icc 0 ω₁ ×ˢ Set.Icc (-R₀) R₀)
  have hrect0_compact : IsCompact rect0 :=
    (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hrect0_nonempty : rect0.Nonempty :=
    ⟨0, (0, 0), ⟨⟨le_rfl, hω₁⟩, ⟨by linarith, hR₀_pos.le⟩⟩, by simp⟩
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
    hrect0_compact.exists_isMinOn hrect0_nonempty (continuous_bcCharDet L M k).norm.continuousOn
  have hz₀_re : 0 ≤ z₀.re := by
    rcases hz₀_mem with ⟨⟨a, b⟩, ⟨⟨ha, _⟩, _⟩, rfl⟩; simpa using ha
  have hc0_pos : 0 < ‖bcCharDet L M k z₀‖ :=
    norm_pos_iff.mpr (bcCharDet_ne_zero_of_re_nonneg hL hM hML hk hz₀_re)
  set c0 : ℝ := ‖bcCharDet L M k z₀‖
  let rectThick : Set ℂ :=
    Complex.equivRealProdCLM.symm '' (Set.Icc (-δ₀) ω₁ ×ˢ Set.Icc (-R₀) R₀)
  have hrectThick_compact : IsCompact rectThick :=
    (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hunif : UniformContinuousOn (bcCharDet L M k) rectThick :=
    hrectThick_compact.uniformContinuousOn_of_continuous (continuous_bcCharDet L M k).continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨η, hη_pos, hη⟩ := hunif (c0 / 2) (half_pos hc0_pos)
  set δ : ℝ := min δ₀ (η / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos hη_pos)
  have hδ_le : δ ≤ δ₀ := min_le_left _ _
  -- Step 5: upper bound on cs, sn, z*sn on compact rectThick × [-L, L]
  have hprod_compact : IsCompact (rectThick ×ˢ Set.Icc (-L) L) :=
    hrectThick_compact.prod isCompact_Icc
  obtain ⟨C1, hC1⟩ := hprod_compact.exists_bound_of_continuousOn (continuous_bcCs M).continuousOn
  obtain ⟨C2, hC2⟩ := hprod_compact.exists_bound_of_continuousOn (continuous_bcSn M).continuousOn
  obtain ⟨C3, hC3⟩ := hprod_compact.exists_bound_of_continuousOn
    (continuous_fst.mul (continuous_bcSn M)).continuousOn
  set CΦ : ℝ := max (2 * Real.exp (max δ₀ ω₁ * L)) (max (max C1 C2) (max C3 1))
  have hCΦ_pos : 0 < CΦ := by
    have : (0 : ℝ) < 1 := one_pos
    exact this.trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨δ, min (gap / 2) (c0 / 2), CΦ, hδ_pos, lt_min (half_pos hgap_pos) (half_pos hc0_pos),
    hCΦ_pos, ?_, ?_⟩
  · intro z hzlo hzhi
    by_cases hzim : R₀ ≤ |z.im|
    · exact (min_le_left _ _).trans (hlarge z (by linarith) hzhi hzim).1
    · push Not at hzim
      have hz_thick : z ∈ rectThick := by
        refine ⟨(z.re, z.im), ⟨⟨by linarith, hzhi⟩, abs_le.mp hzim.le⟩, ?_⟩
        apply Complex.ext <;> simp
      let z' : ℂ := ⟨max z.re 0, z.im⟩
      have hz'_rect0 : z' ∈ rect0 := by
        refine ⟨(max z.re 0, z.im), ⟨⟨le_max_right _ _, max_le hzhi hω₁⟩, abs_le.mp hzim.le⟩, ?_⟩
        apply Complex.ext <;> simp [z']
      have hz'_thick : z' ∈ rectThick := by
        refine ⟨(max z.re 0, z.im),
          ⟨⟨by linarith [le_max_right z.re 0], max_le hzhi hω₁⟩, abs_le.mp hzim.le⟩, ?_⟩
        apply Complex.ext <;> simp [z']
      have hdist : dist z z' < η := by
        rw [Complex.dist_eq]
        have hsub : z - z' = ((z.re - max z.re 0 : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [z']
        rw [hsub, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |z.re - max z.re 0| ≤ δ := by
          rw [abs_le]
          constructor
          · by_cases h : 0 ≤ z.re
            · rw [max_eq_left h]; linarith
            · rw [max_eq_right (le_of_not_ge h)]; linarith
          · linarith [le_max_left z.re 0]
        have h2 : δ ≤ η / 2 := min_le_right _ _
        linarith
      have hcdiff : dist (bcCharDet L M k z) (bcCharDet L M k z') < c0 / 2 :=
        hη z hz_thick z' hz'_thick hdist
      rw [dist_eq_norm] at hcdiff
      have hz'_ge : c0 ≤ ‖bcCharDet L M k z'‖ := hz₀_min hz'_rect0
      have htri := norm_sub_norm_le (bcCharDet L M k z') (bcCharDet L M k z)
      rw [norm_sub_rev] at htri
      exact (min_le_right _ _).trans (by linarith)
  · intro z hzlo hzhi x hx
    by_cases hzim : R₀ ≤ |z.im|
    · obtain ⟨h1, h2, h3⟩ := (hlarge z (by linarith) hzhi hzim).2 x hx
      have hE : Real.exp (max δ₀ ω₁ * L) ≤ CΦ := by
        have hpos : 0 ≤ Real.exp (max δ₀ ω₁ * L) := (Real.exp_pos _).le
        exact (by linarith : Real.exp (max δ₀ ω₁ * L) ≤ 2 * Real.exp (max δ₀ ω₁ * L)).trans
          (le_max_left _ _)
      have h2E : 2 * Real.exp (max δ₀ ω₁ * L) ≤ CΦ := le_max_left _ _
      exact ⟨h1.trans hE, h2.trans h2E, h3.trans h2E⟩
    · push Not at hzim
      have hz_thick : z ∈ rectThick := by
        refine ⟨(z.re, z.im), ⟨⟨by linarith, hzhi⟩, abs_le.mp hzim.le⟩, ?_⟩
        apply Complex.ext <;> simp
      have hmem : (z, x) ∈ rectThick ×ˢ Set.Icc (-L) L := ⟨hz_thick, hx⟩
      refine ⟨(hC1 (z, x) hmem).trans ?_, (hC2 (z, x) hmem).trans ?_,
        (hC3 (z, x) hmem).trans ?_⟩
      · exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

end HyperbolicBalance
end arxiv_2410_00671
end Papers
