module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto S. Costas-Santos, "On Polar Jacobi
   Polynomials", arXiv:2409.04502 (v1), https://arxiv.org/abs/2409.04502, DOI:
   https://doi.org/10.3390/math12172767. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2409.04502/README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptoticsExt
public import Papers.arxiv_2409_04502.AlgebraicProperties
public import Papers.arxiv_2409_04502.Defs
public import Papers.arxiv_2409_04502.ZeroLocation

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Exterior Asymptotics and Zero-Accumulation Ellipse for Polar Jacobi Polynomials

Formalizes Proposition 1(7) (with its scaling erratum between classical and monic Jacobi
polynomials), Theorem 7 (accumulation points of zeros of `(polarJacobiPoly ℂ α β ξ n)` lie on
`polarJacobiAsymptoticEllipse ξ ∪ [-1, 1]`, together with the `cosh` and Joukowsky-radius
presentations of `polarJacobiAsymptoticEllipse`), and a joint intended-domain non-vacuity witness
combining algebraic, Sobolev-orthogonal, zero-location, and asymptotic theorems on a concrete
domain object.

## Main declarations

* `Papers.«arxiv-2409.04502».prop_1_part7_monic`,
  `Papers.«arxiv-2409.04502».prop_1_part7_standard`,
  `Papers.«arxiv-2409.04502».prop_1_part7_erratum_counterexample`: exterior Darboux--Szegő
  asymptotics (Proposition 1(7), `\label{eq:JAF}`) and scaling erratum witness.
* `Papers.«arxiv-2409.04502».polarJacobiAsymptoticEllipse_eq_norm`,
  `Papers.«arxiv-2409.04502».polarJacobiAsymptoticEllipse_eq_cosh`,
  `Papers.«arxiv-2409.04502».mem_polarJacobiAsymptoticEllipse_self`: presentations of the
  asymptotic ellipse `\mathscr{Z}(ξ)`.
* `Papers.«arxiv-2409.04502».IsZeroAccumulationPoint`,
  `Papers.«arxiv-2409.04502».isZeroAccumulationPoint_iff_exists_strictMono`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_zero_accumulation_subset`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_exists_zero_accumulation_point`,
  `Papers.«arxiv-2409.04502».polarJacobiPoly_zero_accumulation_mem_ellipse_witness`:
  Theorem 7 (`\label{thm:7}`) and existence/nontriviality witnesses.
* `Papers.«arxiv-2409.04502».polar_jacobi_joint_domain_witness`: joint non-vacuity of Section 2,
  Section 3, and asymptotic hypotheses on `(α, β, ξ, n) = (0, 0, 3, 2)`.

## Source correspondence

* `mathematics-3160533.tex` (`arXiv:2409.04502v1`):
  - Proposition 1(7), `\label{eq:JAF}` (L349--361): `prop_1_part7_monic`,
    `prop_1_part7_standard`, `prop_1_part7_erratum_counterexample`.
  - Theorem 7, `\label{thm:7}` (L1922--1937): `polarJacobiAsymptoticEllipse_eq_norm`,
    `polarJacobiAsymptoticEllipse_eq_cosh`, `polarJacobiPoly_zero_accumulation_subset`.
-/

public section

noncomputable section

open Filter Finset Metric Polynomial Topology
open scoped Nat

namespace Papers.arxiv_2409_04502

section PropositionOnePartSeven

private lemma nat_sq_le_two_pow : ∀ n : ℕ, 4 ≤ n → (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, h => absurd h (by omega)
  | 3, h => absurd h (by omega)
  | 4, _ => by norm_num
  | n + 5, _ => by
    have ih := nat_sq_le_two_pow (n + 4) (by omega)
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hstep : (((n + 5 : ℕ) : ℝ)) ^ 2 ≤ 2 * (((n + 4 : ℕ) : ℝ)) ^ 2 := by
      push_cast
      nlinarith
    calc
      (((n + 5 : ℕ) : ℝ)) ^ 2 ≤ 2 * (((n + 4 : ℕ) : ℝ)) ^ 2 := hstep
      _ ≤ 2 * (2 : ℝ) ^ (n + 4) := by linarith
      _ = (2 : ℝ) ^ (n + 5) := (pow_succ' 2 (n + 4)).symm

private lemma tendsto_sqrt_div_two_pow_zero :
    Tendsto (fun n : ℕ ↦ (Real.sqrt n : ℂ) / (2 : ℂ) ^ n) atTop (𝓝 0) := by
  have hreal : Tendsto (fun n : ℕ ↦ Real.sqrt n / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 4] with n hn
    have h2 : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := nat_sq_le_two_pow n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsqrt_le : Real.sqrt n ≤ n := by
      nlinarith [Real.sqrt_nonneg (n : ℝ), Real.mul_self_sqrt hn_pos.le,
        (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)]
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      Real.sqrt n / (2 : ℝ) ^ n ≤ (n : ℝ) / (n : ℝ) ^ 2 :=
        div_le_div₀ hn_pos.le hsqrt_le (sq_pos_of_pos hn_pos) h2
      _ = (n : ℝ)⁻¹ := by
        rw [sq, div_mul_cancel_left₀ hn_pos.ne']
  simpa [Function.comp_def, Complex.ofReal_div, Complex.ofReal_pow] using
    (Complex.continuous_ofReal.tendsto 0).comp hreal

/-- **Proposition 1(7) (monic version)**: for all `α β : ℂ` and every compact subset
`K ⊆ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ`,
`(monicJacobiPoly ℂ α β n).eval z / (Complex.joukowskyOuterInv z / 2) ^ n` converges uniformly on
`K` to the nonvanishing outer factor `(jacobiOuterFactor α β z)⁻¹` with explicit `O(n⁻¹)`
uniform error bound. -/
theorem prop_1_part7_monic (α β : ℂ) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ) :
    (∀ z ∈ K, (jacobiOuterFactor α β z)⁻¹ ≠ 0) ∧
      (∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ z ∈ K,
        ‖(monicJacobiPoly ℂ α β n).eval z / (Complex.joukowskyOuterInv z / 2) ^ n -
          (jacobiOuterFactor α β z)⁻¹‖ ≤ C / (n : ℝ)) ∧
      TendstoUniformlyOn
        (fun n z ↦ (monicJacobiPoly ℂ α β n).eval z / (Complex.joukowskyOuterInv z / 2) ^ n)
        (fun z ↦ (jacobiOuterFactor α β z)⁻¹) atTop K :=
  ⟨fun _ hz ↦ inv_ne_zero (jacobiOuterFactor_ne_zero α β (hKU hz)),
    monicJacobiPoly_outer_asymptotic α β hK hKU,
    tendstoUniformlyOn_monicJacobiPoly_div_outer α β hK hKU⟩

/-- **Proposition 1(7) (classical non-monic scaling)**: for all `α β : ℂ` and every compact
subset `K ⊆ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ`,
`(jacobiPoly ℂ α β n).eval z / ((Complex.joukowskyOuterInv z) ^ n / (Real.sqrt n : ℂ))`
converges uniformly on `K` to the nonzero limit
`c(α, β, z) = (2 : ℂ) ^ (α + β) / (Real.sqrt Real.pi : ℂ) * (jacobiOuterFactor α β z)⁻¹`
with an explicit `O(n⁻¹)` uniform error bound. -/
theorem prop_1_part7_standard (α β : ℂ) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ) :
    (∀ z ∈ K, (2 : ℂ) ^ (α + β) / (Real.sqrt Real.pi : ℂ) * (jacobiOuterFactor α β z)⁻¹ ≠ 0) ∧
      (∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ z ∈ K,
        ‖(jacobiPoly ℂ α β n).eval z /
            ((Complex.joukowskyOuterInv z) ^ n / (Real.sqrt n : ℂ)) -
          (2 : ℂ) ^ (α + β) / (Real.sqrt Real.pi : ℂ) *
            (jacobiOuterFactor α β z)⁻¹‖ ≤ C / (n : ℝ)) ∧
      TendstoUniformlyOn
        (fun n z ↦ (jacobiPoly ℂ α β n).eval z /
          ((Complex.joukowskyOuterInv z) ^ n / (Real.sqrt n : ℂ)))
        (fun z ↦ (2 : ℂ) ^ (α + β) / (Real.sqrt Real.pi : ℂ) * (jacobiOuterFactor α β z)⁻¹)
        atTop K := by
  refine ⟨fun z hz ↦ ?_, jacobiPoly_outer_asymptotic_rate α β hK hKU,
    jacobiPoly_outer_asymptotic α β hK hKU⟩
  have h2 : (2 : ℂ) ^ (α + β) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  exact mul_ne_zero (div_ne_zero h2 hpi) (inv_ne_zero (jacobiOuterFactor_ne_zero α β (hKU hz)))

/-- **Erratum for Proposition 1(7) (`\label{eq:JAF}`)**: because `Proposition 1` introduces
`P_n^{(α, β)}` as monic throughout Sections 1--2, the classical scaling `φ(z)^n / √n` produces a
zero limit rather than a nonzero function `c(α, β, z)`: at `α = β = -1 / 2` and `z = 2`,
`monicJacobiPoly ℂ (-1 / 2) (-1 / 2) n` divided by `(φ(2)^n / √n)` tends to `0`. -/
theorem prop_1_part7_erratum_counterexample :
    Tendsto
      (fun n : ℕ ↦ (monicJacobiPoly ℂ (-1 / 2) (-1 / 2) n).eval 2 /
        ((Complex.joukowskyOuterInv 2) ^ n / (Real.sqrt n : ℂ)))
      atTop (𝓝 0) ∧
    ¬ ∃ c : ℂ, c ≠ 0 ∧ Tendsto
      (fun n : ℕ ↦ (monicJacobiPoly ℂ (-1 / 2) (-1 / 2) n).eval 2 /
        ((Complex.joukowskyOuterInv 2) ^ n / (Real.sqrt n : ℂ)))
      atTop (𝓝 c) := by
  have hmon : Tendsto
      (fun n : ℕ ↦ (monicJacobiPoly ℂ (-1 / 2) (-1 / 2) n).eval 2 /
        (Complex.joukowskyOuterInv 2 / 2) ^ n) atTop (𝓝 1) := by
    simpa [Complex.joukowskyOuterInv_two] using monicJacobiPoly_chebyshev_outer_witness
  have hzero : Tendsto
      (fun n : ℕ ↦ (monicJacobiPoly ℂ (-1 / 2) (-1 / 2) n).eval 2 /
        ((Complex.joukowskyOuterInv 2) ^ n / (Real.sqrt n : ℂ)))
      atTop (𝓝 0) := by
    have hmul := hmon.mul tendsto_sqrt_div_two_pow_zero
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hphi : Complex.joukowskyOuterInv 2 ≠ 0 := Complex.joukowskyOuterInv_ne_zero 2
    have hsq : (Real.sqrt n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))).ne'
    rw [div_pow]
    field_simp [pow_ne_zero n hphi, pow_ne_zero n (two_ne_zero (α := ℂ)), hsq]
  refine ⟨hzero, ?_⟩
  rintro ⟨c, hc0, hc⟩
  exact hc0 (tendsto_nhds_unique hc hzero)

end PropositionOnePartSeven

section AsymptoticEllipse

/-- Norm presentation of `polarJacobiAsymptoticEllipse ξ`:
`\mathscr{Z}(ξ) = {z ∈ ℂ : ‖φ(z)‖ = ‖φ(ξ)‖}`. -/
theorem polarJacobiAsymptoticEllipse_eq_norm (ξ : ℂ) :
    polarJacobiAsymptoticEllipse ξ =
      {z : ℂ | ‖Complex.joukowskyOuterInv z‖ = ‖Complex.joukowskyOuterInv ξ‖} := by
  ext z
  rw [polarJacobiAsymptoticEllipse_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    Complex.norm_joukowskyOuterInv_eq_joukowskyOuterRadius,
    Complex.norm_joukowskyOuterInv_eq_joukowskyOuterRadius]

/-- The pole `ξ` always belongs to `polarJacobiAsymptoticEllipse ξ`. -/
@[simp]
theorem mem_polarJacobiAsymptoticEllipse_self (ξ : ℂ) :
    ξ ∈ polarJacobiAsymptoticEllipse ξ := by
  simp [polarJacobiAsymptoticEllipse_def]

/-- Parametric `cosh` presentation of `polarJacobiAsymptoticEllipse ξ`:
`\mathscr{Z}(ξ) = {cosh(log ‖φ(ξ)‖ + i θ) : θ ∈ [0, 2π)}`. -/
theorem polarJacobiAsymptoticEllipse_eq_cosh (ξ : ℂ) :
    polarJacobiAsymptoticEllipse ξ =
      {z : ℂ | ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        z = Complex.cosh (Real.log ‖Complex.joukowskyOuterInv ξ‖ + θ * Complex.I)} := by
  ext z
  rw [polarJacobiAsymptoticEllipse_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  set r : ℝ := ‖Complex.joukowskyOuterInv ξ‖
  have hr1 : 1 ≤ r := Complex.one_le_norm_joukowskyOuterInv ξ
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hr_eq : Complex.joukowskyOuterRadius ξ = r :=
    (Complex.norm_joukowskyOuterInv_eq_joukowskyOuterRadius ξ).symm
  constructor
  · intro hrad
    rw [hr_eq] at hrad
    obtain ⟨w, hw1, hwJ⟩ := Complex.exists_one_le_norm_joukowsky_eq z
    have hwn : ‖w‖ = r := by
      rw [← Complex.joukowskyOuterRadius_eq_norm_of_one_le hw1 hwJ, hrad]
    set θ₀ : ℝ := w.arg
    set θ : ℝ := if 0 ≤ θ₀ then θ₀ else θ₀ + 2 * Real.pi
    have hθ_mem : θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      have harg := Complex.neg_pi_lt_arg w
      have harg2 := Complex.arg_le_pi w
      dsimp only [θ, θ₀]
      split_ifs with h0
      · exact ⟨h0, by linarith [Real.pi_pos]⟩
      · exact ⟨by linarith, by linarith⟩
    have hexp_ang : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((θ₀ : ℂ) * Complex.I) := by
      dsimp only [θ, θ₀]
      split_ifs with h0
      · rfl
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
          Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]
    have hw_exp : w = Complex.exp (Real.log r + θ * Complex.I) := by
      rw [Complex.exp_add, Complex.ofReal_log hr_pos.le,
        Complex.exp_log (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
        hexp_ang, ← hwn, Complex.norm_mul_exp_arg_mul_I]
    refine ⟨θ, hθ_mem, ?_⟩
    rw [← hwJ, Complex.joukowsky_def, hw_exp, Complex.cosh, inv_eq_one_div, one_div,
      ← Complex.exp_neg]
  · rintro ⟨θ, _, rfl⟩
    set w : ℂ := Complex.exp (Real.log r + θ * Complex.I)
    have hwn : ‖w‖ = r := by
      dsimp only [w]
      rw [Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, add_zero, Real.exp_log hr_pos]
    have hJw : Complex.joukowsky w =
        Complex.cosh (Real.log r + θ * Complex.I) := by
      rw [Complex.joukowsky_def, Complex.cosh, inv_eq_one_div, one_div, ← Complex.exp_neg]
    rw [Complex.joukowskyOuterRadius_eq_norm_of_one_le (by linarith : 1 ≤ ‖w‖) hJw, hwn, hr_eq]

end AsymptoticEllipse

section ZeroAccumulation

/-- `z₀ : ℂ` is an accumulation point of zeros of the polynomial sequence `P : ℕ → ℂ[X]` if
every open ball around `z₀` contains a root of `P n` for arbitrarily large indices `n`. -/
def IsZeroAccumulationPoint (P : ℕ → ℂ[X]) (z₀ : ℂ) : Prop :=
  ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, ∃ z ∈ Metric.ball z₀ ε, (P n).IsRoot z

/-- Definitional unfolding of `IsZeroAccumulationPoint`. -/
theorem isZeroAccumulationPoint_def (P : ℕ → ℂ[X]) (z₀ : ℂ) :
    IsZeroAccumulationPoint P z₀ ↔
      ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, ∃ z ∈ Metric.ball z₀ ε, (P n).IsRoot z := by
  unfold IsZeroAccumulationPoint; rfl

/-- Equivalent sequential formulation of `IsZeroAccumulationPoint`: there exist a strictly
increasing sequence of degrees `ns` and roots `zs k` of `P (ns k)` converging to `z₀`. -/
theorem isZeroAccumulationPoint_iff_exists_strictMono (P : ℕ → ℂ[X]) (z₀ : ℂ) :
    IsZeroAccumulationPoint P z₀ ↔
      ∃ (ns : ℕ → ℕ) (zs : ℕ → ℂ), StrictMono ns ∧ (∀ k, (P (ns k)).IsRoot (zs k)) ∧
        Tendsto zs atTop (𝓝 z₀) := by
  constructor
  · intro h
    have hstep : ∀ (k N : ℕ), ∃ n ≥ N, ∃ z ∈ Metric.ball z₀ (1 / ((k : ℝ) + 1)), (P n).IsRoot z :=
      fun k N ↦ h (1 / ((k : ℝ) + 1)) (by positivity) N
    choose nstep hge zstep hball hroot using fun k N ↦ hstep k N
    let pair : ℕ → ℕ × ℂ := Nat.rec (nstep 0 0, zstep 0 0) fun k acc ↦
      (nstep (k + 1) (acc.1 + 1), zstep (k + 1) (acc.1 + 1))
    refine ⟨fun k ↦ (pair k).1, fun k ↦ (pair k).2, strictMono_nat_of_lt_succ fun k ↦ ?_,
      fun k ↦ ?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    · exact Nat.lt_of_succ_le (hge (k + 1) ((pair k).1 + 1))
    · cases k with
      | zero => exact hroot 0 0
      | succ m => exact hroot (m + 1) ((pair m).1 + 1)
    · obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      refine ⟨K, fun k hk ↦ ?_⟩
      have hk_ball : (pair k).2 ∈ Metric.ball z₀ (1 / ((k : ℝ) + 1)) := by
        cases k with
        | zero => exact hball 0 0
        | succ m => exact hball (m + 1) ((pair m).1 + 1)
      have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
      exact lt_of_lt_of_le (Metric.mem_ball.mp hk_ball) (hle.trans hK.le)
  · rintro ⟨ns, zs, hmono, hroot, hlim⟩ ε hε N
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim ε hε
    set m : ℕ := max K N
    have hm_ge : N ≤ ns m := (le_max_right K N).trans (hmono.id_le m)
    exact ⟨ns m, hm_ge, zs m, Metric.mem_ball.mpr (hK m (le_max_left K N)), hroot m⟩

private lemma exists_closedBall_subset_compl_Icc {z₀ : ℂ}
    (hz₀ : z₀ ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    ∃ r > 0, Metric.closedBall z₀ r ⊆ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ := by
  have hopen : IsOpen (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ :=
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl
  obtain ⟨δ, hδ0, hδsub⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀
  refine ⟨δ / 2, half_pos hδ0, (Metric.closedBall_subset_ball (half_lt_self hδ0)).trans hδsub⟩

private lemma norm_sub_sq_eq_ratio_pow_mul_lt {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hba : b < a)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ N : ℕ, ∀ n ≥ N, c₂ * (b / 2) ^ (n + 1) < c₁ * (a / 2) ^ (n + 1) := by
  have hr : 0 ≤ b / a := div_nonneg hb ha.le
  have hr1 : b / a < 1 := (div_lt_one ha).mpr hba
  have hlim : Tendsto (fun n : ℕ ↦ (c₂ / c₁) * (b / a) ^ (n + 1)) atTop (𝓝 0) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using (tendsto_const_nhds (x := c₂ / c₁)).mul hp
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 one_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt : (c₂ / c₁) * (b / a) ^ (n + 1) < 1 := by
    have h0 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (div_pos hc₂ hc₁).le (pow_nonneg hr _))]
      at h0
    exact h0
  have ha0 : (a / 2) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (half_pos ha).ne'
  have hlt_inv : (c₁ * (a / 2) ^ (n + 1))⁻¹ * (c₂ * (b / 2) ^ (n + 1)) < 1 := by
    calc
      (c₁ * (a / 2) ^ (n + 1))⁻¹ * (c₂ * (b / 2) ^ (n + 1))
        = (c₂ / c₁) * (b / a) ^ (n + 1) := by
          rw [div_pow, div_pow, div_pow]; field_simp [hc₁.ne', ha.ne']
      _ < 1 := hlt
  exact (div_lt_one (by positivity : 0 < c₁ * (a / 2) ^ (n + 1))).mp
    (by simpa [div_eq_mul_inv, mul_comm] using hlt_inv)

/-- **Theorem 7 (`\label{thm:7}`)**: for all complex parameters `α β ξ : ℂ`, every accumulation
point of zeros of the polar Jacobi sequence `(polarJacobiPoly ℂ α β ξ n)` lies in
`polarJacobiAsymptoticEllipse ξ ∪ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)`. -/
theorem polarJacobiPoly_zero_accumulation_subset (α β ξ : ℂ) {z₀ : ℂ}
    (hz₀ : IsZeroAccumulationPoint (polarJacobiPoly ℂ α β ξ) z₀) :
    z₀ ∈ polarJacobiAsymptoticEllipse ξ ∪ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1) := by
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  rcases hnot with ⟨hz_ell, hz_icc⟩
  have hrad_ne : Complex.joukowskyOuterRadius z₀ ≠ Complex.joukowskyOuterRadius ξ := by
    simpa [polarJacobiAsymptoticEllipse_def] using hz_ell
  have hzx : z₀ ≠ ξ := by
    rintro rfl
    exact hrad_ne rfl
  obtain ⟨r₁, hr₁0, hr₁_sub⟩ := exists_closedBall_subset_compl_Icc hz_icc
  set δ₀ : ℝ := min r₁ (dist z₀ ξ / 2)
  have hδ₀ : 0 < δ₀ := lt_min hr₁0 (half_pos (dist_pos.mpr hzx))
  have hreg_nat : ∃ N_reg : ℕ, ∀ n ≥ N_reg, ∀ k < n + 1, (k : ℂ) + n + α + β ≠ 0 := by
    refine ⟨Nat.ceil (-(α.re + β.re)) + 1, fun n hn k _ h0 ↦ ?_⟩
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    have h1 : -(α.re + β.re) ≤ Nat.ceil (-(α.re + β.re)) := Nat.le_ceil _
    have h2 : (Nat.ceil (-(α.re + β.re)) + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨N_reg, hreg⟩ := hreg_nat
  have hno_roots : ∃ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ Metric.ball z₀ ε,
      ¬ (polarJacobiPoly ℂ α β ξ n).IsRoot z := by
    rcases lt_or_gt_of_ne hrad_ne with hlt | hgt
    · set R₀ : ℝ := (Complex.joukowskyOuterRadius z₀ + Complex.joukowskyOuterRadius ξ) / 2
      have hz₀_lt_R₀ : Complex.joukowskyOuterRadius z₀ < R₀ := by dsimp [R₀]; linarith
      have hR₀_lt_ξ : R₀ < Complex.joukowskyOuterRadius ξ := by dsimp [R₀]; linarith
      have hξ_gt1 : 1 < Complex.joukowskyOuterRadius ξ :=
        lt_of_le_of_lt (Complex.one_le_joukowskyOuterRadius z₀) hlt
      have hξU : ξ ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
        rw [← Complex.one_lt_norm_joukowskyOuterInv_iff,
          Complex.norm_joukowskyOuterInv_eq_joukowskyOuterRadius]
        exact hξ_gt1
      obtain ⟨δ₁, hδ₁0, hδ₁⟩ := Metric.continuousAt_iff.mp
        Complex.continuous_joukowskyOuterRadius.continuousAt (R₀ - Complex.joukowskyOuterRadius z₀)
        (sub_pos.mpr hz₀_lt_R₀)
      set ε : ℝ := min δ₀ (δ₁ / 2)
      have hε : 0 < ε := lt_min hδ₀ (half_pos hδ₁0)
      let K : Set ℂ := Metric.closedBall z₀ ε
      have hK_comp : IsCompact K := isCompact_closedBall z₀ ε
      have hK_U : K ⊆ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ :=
        (Metric.closedBall_subset_closedBall (le_trans (min_le_left _ _) (min_le_left _ _))).trans
          hr₁_sub
      have hK_ξ : ξ ∉ K := fun hξK ↦ by
        have h1 : dist ξ z₀ ≤ δ₀ := (Metric.mem_closedBall.mp hξK).trans (min_le_left _ _)
        have h2 : δ₀ ≤ dist z₀ ξ / 2 := min_le_right _ _
        rw [dist_comm] at h1
        linarith [dist_pos.mpr hzx]
      obtain ⟨_, c₂, hc₂0, hc₁₂, N₁, hbK⟩ :=
        norm_monicJacobiPoly_outer_bounds (α - 1) (β - 1) hK_comp hK_U
      obtain ⟨c₁, _, hc₁pos, _, N₂, hbξ⟩ := norm_monicJacobiPoly_outer_bounds (α - 1) (β - 1)
        isCompact_singleton (Set.singleton_subset_iff.mpr hξU)
      have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₂0 hc₁₂
      have hR₀_pos : 0 < R₀ := lt_of_le_of_lt (Complex.joukowskyOuterRadius_pos z₀).le hz₀_lt_R₀
      have hξ_pos : 0 < Complex.joukowskyOuterRadius ξ := Complex.joukowskyOuterRadius_pos ξ
      obtain ⟨N₃, hN₃⟩ := norm_sub_sq_eq_ratio_pow_mul_lt hξ_pos hR₀_pos.le hR₀_lt_ξ
        hc₁pos hc₂_pos
      refine ⟨ε, hε, max (max N_reg N₁) (max N₂ N₃), fun n hn z hz hroot ↦ ?_⟩
      have hzK : z ∈ K := Metric.ball_subset_closedBall hz
      have hzx_ne : z ≠ ξ := fun h ↦ hK_ξ (h ▸ hzK)
      have hev := congrArg (eval z)
        (polarJacobiPoly_mul_X_sub_C_eq_sub ξ n (hreg n ((le_max_left _ _).trans
          ((le_max_left _ _).trans hn))))
      simp only [eval_mul, eval_sub, eval_X, eval_C, hroot.eq_zero, mul_zero] at hev
      have hev_eq : (monicJacobiPoly ℂ (α - 1) (β - 1) (n + 1)).eval z =
          (monicJacobiPoly ℂ (α - 1) (β - 1) (n + 1)).eval ξ := (sub_eq_zero.mp hev.symm)
      have hK_rad : ‖Complex.joukowskyOuterInv z‖ ≤ R₀ := by
        rw [Complex.norm_joukowskyOuterInv_eq_joukowskyOuterRadius]
        have hdist : dist z z₀ < δ₁ :=
          lt_of_le_of_lt (Metric.mem_closedBall.mp hzK)
            (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁0))
        have hd := hδ₁ hdist
        rw [Real.dist_eq] at hd
        linarith [(abs_lt.mp hd).2]
      have hup :
          ‖(monicJacobiPoly ℂ (α - 1) (β - 1) (n + 1)).eval z‖ ≤ c₂ * (R₀ / 2) ^ (n + 1) := by
        have h1 := (hbK (n + 1) (Nat.le_succ_of_le
          ((le_max_right _ _).trans ((le_max_left _ _).trans hn))) z hzK).2
        refine h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right hK_rad (by norm_num)) _) hc₂_pos.le)
      have hlow : c₁ * (Complex.joukowskyOuterRadius ξ / 2) ^ (n + 1) ≤
          ‖(monicJacobiPoly ℂ (α - 1) (β - 1) (n + 1)).eval ξ‖ := by
        have h1 := (hbξ (n + 1) (Nat.le_succ_of_le
          ((le_max_left _ _).trans ((le_max_right _ _).trans hn))) ξ (Set.mem_singleton ξ)).1
        rwa [Complex.norm_joukowskyOuterInv_eq_joukowskyOuterRadius] at h1
      have hstrict := hN₃ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
      rw [hev_eq] at hup
      linarith
    · set r₀ : ℝ := (Complex.joukowskyOuterRadius z₀ + Complex.joukowskyOuterRadius ξ) / 2
      have hξ_lt_r₀ : Complex.joukowskyOuterRadius ξ < r₀ := by dsimp [r₀]; linarith
      have hr₀_lt_z₀ : r₀ < Complex.joukowskyOuterRadius z₀ := by dsimp [r₀]; linarith
      have hr₀_gt1 : 1 < r₀ := lt_of_le_of_lt (Complex.one_le_joukowskyOuterRadius ξ) hξ_lt_r₀
      obtain ⟨δ₁, hδ₁0, hδ₁⟩ := Metric.continuousAt_iff.mp
        Complex.continuous_joukowskyOuterRadius.continuousAt (Complex.joukowskyOuterRadius z₀ - r₀)
        (sub_pos.mpr hr₀_lt_z₀)
      set ε : ℝ := min δ₀ (δ₁ / 2)
      have hε : 0 < ε := lt_min hδ₀ (half_pos hδ₁0)
      let K : Set ℂ := Metric.closedBall z₀ ε
      have hK_comp : IsCompact K := isCompact_closedBall z₀ ε
      have hK_U : K ⊆ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ :=
        (Metric.closedBall_subset_closedBall (le_trans (min_le_left _ _) (min_le_left _ _))).trans
          hr₁_sub
      have hK_ξ : ξ ∉ K := fun hξK ↦ by
        have h1 : dist ξ z₀ ≤ δ₀ := (Metric.mem_closedBall.mp hξK).trans (min_le_left _ _)
        have h2 : δ₀ ≤ dist z₀ ξ / 2 := min_le_right _ _
        rw [dist_comm] at h1
        linarith [dist_pos.mpr hzx]
      obtain ⟨c₁, _, hc₁pos, _, N₁, hbK⟩ :=
        norm_monicJacobiPoly_outer_bounds (α - 1) (β - 1) hK_comp hK_U
      have hξ_up : ∃ M > 0, ∃ r_base : ℝ, 0 < r_base ∧ r_base < r₀ ∧ ∃ N₂ : ℕ,
          ∀ n ≥ N₂, ‖(monicJacobiPoly ℂ (α - 1) (β - 1) (n + 1)).eval ξ‖ ≤
            M * (r_base / 2) ^ (n + 1) := by
        by_cases hξU : ξ ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1
        · obtain ⟨_, c₂, hc₂0, hc₁₂, N₂, hbξ⟩ := norm_monicJacobiPoly_outer_bounds (α - 1) (β - 1)
            isCompact_singleton (Set.singleton_subset_iff.mpr hξU)
          refine ⟨c₂, lt_of_lt_of_le hc₂0 hc₁₂, Complex.joukowskyOuterRadius ξ,
            Complex.joukowskyOuterRadius_pos ξ, hξ_lt_r₀, N₂, fun n hn ↦ ?_⟩
          have h1 := (hbξ (n + 1) (Nat.le_succ_of_le hn) ξ (Set.mem_singleton ξ)).2
          rwa [Complex.norm_joukowskyOuterInv_eq_joukowskyOuterRadius] at h1
        · rw [not_not] at hξU
          obtain ⟨x, hx, rfl⟩ := hξU
          obtain ⟨ρ, hρ1, hρ2⟩ : ∃ ρ : ℝ, 1 < ρ ∧ ρ ^ 2 < r₀ := by
            have hcont : ContinuousAt (fun t : ℝ ↦ t ^ 2) 1 := (continuous_pow 2).continuousAt
            obtain ⟨η, hη0, hη⟩ := Metric.continuousAt_iff.mp hcont (r₀ - 1) (sub_pos.mpr hr₀_gt1)
            set ρ : ℝ := 1 + min (η / 2) 1
            refine ⟨ρ, by linarith [lt_min (half_pos hη0) one_pos], ?_⟩
            have hdist : dist ρ 1 < η := by
              rw [Real.dist_eq]
              have hle : min (η / 2) 1 ≤ η / 2 := min_le_left _ _
              have hnn : 0 ≤ min (η / 2) 1 := le_min (half_pos hη0).le zero_le_one
              rw [show ρ - 1 = min (η / 2) 1 by ring, abs_of_nonneg hnn]
              linarith
            have hd := hη hdist
            rw [Real.dist_eq, one_pow] at hd
            linarith [(abs_lt.mp hd).2]
          obtain ⟨M, hM0, N₂, hbIcc⟩ := norm_monicJacobiPoly_Icc_le (α - 1) (β - 1) hρ1
          refine ⟨M, hM0, ρ ^ 2, sq_pos_of_pos (zero_lt_one.trans hρ1), hρ2, N₂, fun n hn ↦ ?_⟩
          exact hbIcc (n + 1) (Nat.le_succ_of_le hn) x hx
      obtain ⟨M, hM0, r_base, hr_pos, hr_lt, N₂, hbξ⟩ := hξ_up
      obtain ⟨N₃, hN₃⟩ := norm_sub_sq_eq_ratio_pow_mul_lt (zero_lt_one.trans hr₀_gt1) hr_pos.le
        hr_lt hc₁pos hM0
      refine ⟨ε, hε, max (max N_reg N₁) (max N₂ N₃), fun n hn z hz hroot ↦ ?_⟩
      have hzK : z ∈ K := Metric.ball_subset_closedBall hz
      have hzx_ne : z ≠ ξ := fun h ↦ hK_ξ (h ▸ hzK)
      have hev := congrArg (eval z)
        (polarJacobiPoly_mul_X_sub_C_eq_sub ξ n (hreg n ((le_max_left _ _).trans
          ((le_max_left _ _).trans hn))))
      simp only [eval_mul, eval_sub, eval_X, eval_C, hroot.eq_zero, mul_zero] at hev
      have hev_eq : (monicJacobiPoly ℂ (α - 1) (β - 1) (n + 1)).eval z =
          (monicJacobiPoly ℂ (α - 1) (β - 1) (n + 1)).eval ξ := (sub_eq_zero.mp hev.symm)
      have hK_rad : r₀ ≤ ‖Complex.joukowskyOuterInv z‖ := by
        rw [Complex.norm_joukowskyOuterInv_eq_joukowskyOuterRadius]
        have hdist : dist z z₀ < δ₁ :=
          lt_of_le_of_lt (Metric.mem_closedBall.mp hzK)
            (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁0))
        have hd := hδ₁ hdist
        rw [Real.dist_eq] at hd
        linarith [(abs_lt.mp hd).1]
      have hlow : c₁ * (r₀ / 2) ^ (n + 1) ≤
          ‖(monicJacobiPoly ℂ (α - 1) (β - 1) (n + 1)).eval z‖ := by
        have h1 := (hbK (n + 1) (Nat.le_succ_of_le
          ((le_max_right _ _).trans ((le_max_left _ _).trans hn))) z hzK).1
        refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith)
          (div_le_div_of_nonneg_right hK_rad (by norm_num)) _) hc₁pos.le) h1
      have hup := hbξ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
      have hstrict := hN₃ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
      rw [hev_eq] at hlow
      linarith
  obtain ⟨ε, hε, N, hno⟩ := hno_roots
  obtain ⟨n, hnN, z, hz, hroot⟩ := hz₀ ε hε N
  exact hno n hnN z hz hroot

private lemma reg_of_real_gt_neg_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ∀ k < n, (k : ℂ) + n + (α : ℂ) + (β : ℂ) + 1 ≠ 0 := fun k hk h0 ↦ by
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.natCast_re, Complex.ofReal_re, Complex.one_re,
    Complex.zero_re] at hre
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma exists_isRoot_polarJacobiPoly_real {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (ξ : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ z : ℂ, (polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ n).IsRoot z := by
  have hdeg : 0 < (polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ n).degree := by
    rw [degree_eq_natDegree (polarJacobiPoly_ne_zero (α : ℂ) (β : ℂ) ξ n
        (reg_of_real_gt_neg_one hα hβ n)),
      natDegree_polarJacobiPoly (α : ℂ) (β : ℂ) ξ n (reg_of_real_gt_neg_one hα hβ n)]
    exact_mod_cast hn
  exact IsAlgClosed.exists_root _ hdeg.ne'

/-- Existence of zero accumulation points: for real `α β > -1` and any pole `ξ : ℂ`, the
uniformly bounded root sets of `(polarJacobiPoly ℂ α β ξ n)` possess at least one accumulation
point `z₀ ∈ Metric.closedBall 0 (2 + ‖ξ‖)`, which necessarily lies in
`polarJacobiAsymptoticEllipse ξ ∪ [-1, 1]`. -/
theorem polarJacobiPoly_exists_zero_accumulation_point {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (ξ : ℂ) :
    ∃ z₀ ∈ Metric.closedBall (0 : ℂ) (2 + ‖ξ‖),
      IsZeroAccumulationPoint (polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ) z₀ ∧
      z₀ ∈ polarJacobiAsymptoticEllipse ξ ∪ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1) := by
  choose zs hroot using fun k : ℕ ↦
    exists_isRoot_polarJacobiPoly_real hα hβ ξ (by omega : 1 ≤ k + 1)
  have hmem : ∀ k : ℕ, zs k ∈ Metric.closedBall (0 : ℂ) (2 + ‖ξ‖) := fun k ↦
    polarJacobiPoly_isRoot_norm_le_two_add_norm hα hβ ξ (k + 1) (hroot k)
  obtain ⟨z₀, hz₀_mem, sub, hsub_mono, hsub_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) (2 + ‖ξ‖)).tendsto_subseq hmem
  have hacc : IsZeroAccumulationPoint (polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ) z₀ := by
    rw [isZeroAccumulationPoint_iff_exists_strictMono]
    refine ⟨fun k ↦ sub k + 1, fun k ↦ zs (sub k),
      StrictMono.comp (fun a b hab ↦ Nat.add_lt_add_right hab 1) hsub_mono,
      fun k ↦ hroot (sub k), hsub_lim⟩
  exact ⟨z₀, hz₀_mem, hacc, polarJacobiPoly_zero_accumulation_subset (α : ℂ) (β : ℂ) ξ hacc⟩

/-- Nontriviality witness for Theorem 7: when `(α, β, ξ) = (0, 0, 3)`, every root for `n ≥ 1` lies
strictly outside the ellipse `{z : ‖z + 1‖ + ‖z - 1‖ ≤ 8 / 3}`, so the guaranteed zero
accumulation point cannot lie in `[-1, 1]` and therefore belongs strictly to
`polarJacobiAsymptoticEllipse 3`. -/
theorem polarJacobiPoly_zero_accumulation_mem_ellipse_witness :
    ∃ z₀ ∈ polarJacobiAsymptoticEllipse 3,
      IsZeroAccumulationPoint (polarJacobiPoly ℂ 0 0 3) z₀ ∧
      z₀ ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨z₀, _, hacc, hmem⟩ :=
    polarJacobiPoly_exists_zero_accumulation_point (α := 0) (β := 0)
      (by norm_num) (by norm_num) 3
  have hmin : poleMinDistIcc 3 = 2 := by
    refine le_antisymm ?_ ?_
    · have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
      calc
        poleMinDistIcc 3 ≤ ‖(3 : ℂ) - ((1 : ℝ) : ℂ)‖ := poleMinDistIcc_le_norm_sub 3 h1
        _ = 2 := by
          rw [show (3 : ℂ) - ((1 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
          norm_num
    · rw [poleMinDistIcc_def]
      refine le_csInf ⟨‖(3 : ℂ) - ((1 : ℝ) : ℂ)‖, ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [show (3 : ℂ) - (x : ℂ) = ((3 - x : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.2])]
      linarith [hx.2]
  have hnot_Icc : z₀ ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
    rintro ⟨x, hx, rfl⟩
    obtain ⟨n, _, ω, hω_ball, hω_root⟩ :=
      hacc (1 / 6) (by norm_num) 0
    have hell := (polarJacobiPoly_isRoot_exterior_ellipse_symm (α := 0) le_rfl
      (a := 4 / 3) (by norm_num) (by linarith [hmin]) n hω_root).2
    have hdx : ‖ω - (x : ℂ)‖ < 1 / 6 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hω_ball
    have h1 : ‖ω + 1‖ ≤ ‖(x : ℂ) + 1‖ + ‖ω - (x : ℂ)‖ := by
      rw [show ω + 1 = ((x : ℂ) + 1) + (ω - (x : ℂ)) by ring]
      exact norm_add_le _ _
    have h2 : ‖ω - 1‖ ≤ ‖(x : ℂ) - 1‖ + ‖ω - (x : ℂ)‖ := by
      rw [show ω - 1 = ((x : ℂ) - 1) + (ω - (x : ℂ)) by ring]
      exact norm_add_le _ _
    have hx_sum : ‖(x : ℂ) + 1‖ + ‖(x : ℂ) - 1‖ = 2 := by
      rw [show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; rfl,
        show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hx.1]), abs_of_nonpos (by linarith [hx.2])]
      ring
    linarith
  exact ⟨z₀, hmem.resolve_right hnot_Icc, hacc, hnot_Icc⟩

end ZeroAccumulation

section JointDomainWitness

/-- **Joint Intended-Domain Non-Vacuity Witness**: verifies simultaneously on the genuine domain
object `(α, β, ξ, n, a) = (0, 0, 3, 2, 4 / 3)` that all standing hypotheses of Section 2
(regularity, Sobolev orthogonality, three-term recurrence) and Section 3 (disk bound `2 + ‖ξ‖`,
level-set characterization, exterior ellipse `2 * a < ‖ω + 1‖ + ‖ω - 1‖`, root simplicity, and
Theorem 7 asymptotic ellipse) hold together without vacuity. -/
theorem polar_jacobi_joint_domain_witness :
    let α : ℝ := 0
    let β : ℝ := 0
    let ξ : ℂ := 3
    let a : ℝ := 4 / 3
    ((-1 : ℝ) < α ∧ (-1 : ℝ) < β ∧ 0 ≤ α ∧ 0 ≤ β) ∧
      (1 < a ∧ a < poleMinDistIcc ξ) ∧
      polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ 2 = X ^ 2 + C 3 * X + C 8 ∧
      (polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ 2).Monic ∧
      (polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ 2).natDegree = 2 ∧
      sobolevJacobiInner (α : ℂ) (β : ℂ) 1 ξ
        (sobolevJacobiOrthogPoly ℂ (α : ℂ) (β : ℂ) ξ 3)
        (sobolevJacobiOrthogPoly ℂ (α : ℂ) (β : ℂ) ξ 1) = 0 ∧
      polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ 2 =
        (X + C (polarJacobiRecA (α : ℂ) (β : ℂ) 1)) * polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ 1 +
          C (polarJacobiRecB (α : ℂ) (β : ℂ) 1) * polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ 0 +
          C ((monicJacobiPoly ℂ ((α : ℂ) - 1) ((β : ℂ) - 1) 2).eval ξ) ∧
      (∀ ω : ℂ, (polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ 2).IsRoot ω →
        ω ∈ Metric.closedBall (0 : ℂ) (2 + ‖ξ‖) ∧
        (polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ 2).rootMultiplicity ω ≤ 1 ∧
        2 * a < ‖ω + 1‖ + ‖ω - 1‖ ∧
        ω ∈ polarJacobiLevelSet (α : ℂ) (β : ℂ) ξ 2) ∧
      (∃ z₀ ∈ polarJacobiAsymptoticEllipse ξ,
        IsZeroAccumulationPoint (polarJacobiPoly ℂ (α : ℂ) (β : ℂ) ξ) z₀) := by
  intro α β ξ a
  have hmin : poleMinDistIcc ξ = 2 := by
    refine le_antisymm ?_ ?_
    · calc
        poleMinDistIcc ξ ≤ ‖(3 : ℂ) - ((1 : ℝ) : ℂ)‖ :=
          poleMinDistIcc_le_norm_sub 3 ⟨by norm_num, le_rfl⟩
        _ = 2 := by
          rw [show (3 : ℂ) - ((1 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
          norm_num
    · rw [poleMinDistIcc_def]
      refine le_csInf ⟨‖(3 : ℂ) - ((1 : ℝ) : ℂ)‖, ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [show ξ - (x : ℂ) = ((3 - x : ℝ) : ℂ) by dsimp [ξ]; push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.2])]
      linarith [hx.2]
  have ha_lt : a < poleMinDistIcc ξ := by dsimp [a]; linarith
  have hreg2 : ∀ k : ℕ, k < 2 → (k : ℂ) + 2 + (0 : ℂ) + 0 + 1 ≠ 0 := by
    intro k _ h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hreg3 : ∀ k : ℕ, k < 3 → (k : ℂ) + 2 + (0 : ℂ) + 0 ≠ 0 := by
    intro k _ h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hm2 : monicJacobiPoly ℂ 0 0 2 = X ^ 2 - C (1 / 3 : ℂ) := by
    rw [monicJacobiPoly_two 0 0 (by norm_num) (by norm_num) (by norm_num),
      monicJacobiPoly_one 0 0 (by norm_num), monicJacobiRecBeta_def]
    norm_num
    ring
  have hpol2 : polarJacobiPoly ℂ 0 0 3 2 = X ^ 2 + C 3 * X + C 8 := by
    symm
    refine eq_polarJacobiPoly_of_polarDiffOp ?_
    rw [polarDiffOp_apply, hm2, Nat.cast_ofNat, derivative_add, derivative_add, derivative_pow,
      derivative_X, derivative_C, derivative_mul, derivative_C, derivative_X, mul_one, zero_mul,
      zero_add, add_zero, mul_one]
    rw [show (C ((2 : ℕ) : ℂ) : ℂ[X]) = C 2 by simp, show (2 : ℕ) - 1 = 1 by rfl, pow_one,
      show (2 : ℂ) + 1 = 3 by norm_num, mul_sub, ← map_mul,
      show (3 : ℂ) * (1 / 3) = 1 by norm_num, map_one]
    simp only [map_ofNat]
    ring
  have hsob := sobolevJacobiOrthogPoly_orthogonal (α := (0 : ℂ)) (β := (0 : ℂ))
    (by norm_num) (by norm_num) 3 (by decide : (3 : ℕ) ≠ 1)
  have hrec := polarJacobiPoly_three_term_succ (K := ℂ) (α := 0) (β := 0) 3 0 (fun j hj1 _ h0 ↦ by
    have hre := congrArg Complex.re h0
    simp at hre
    have hj : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    linarith)
  have hω_all : ∀ ω : ℂ, (polarJacobiPoly ℂ 0 0 3 2).IsRoot ω →
      ω ∈ Metric.closedBall (0 : ℂ) (2 + ‖(3 : ℂ)‖) ∧
      (polarJacobiPoly ℂ 0 0 3 2).rootMultiplicity ω ≤ 1 ∧
      2 * a < ‖ω + 1‖ + ‖ω - 1‖ ∧
      ω ∈ polarJacobiLevelSet 0 0 3 2 := by
    intro ω hω
    have hball := polarJacobiPoly_isRoot_norm_le_two_add_norm (α := 0) (β := 0)
      (by norm_num) (by norm_num) 3 2 hω
    obtain ⟨hmult, hell⟩ := polarJacobiPoly_isRoot_exterior_ellipse_symm (α := 0) le_rfl
      (by dsimp [a]; norm_num) ha_lt 2 hω
    have hne : ω ≠ 3 := by
      rintro rfl
      rw [hpol2, IsRoot.def] at hω
      simp only [eval_add, eval_pow, eval_mul, eval_C, eval_X] at hω
      norm_num at hω
    have hlev := (polarJacobiPoly_isRoot_iff_mem_levelSet hreg3 hne).mp hω
    exact ⟨hball, hmult, hell, hlev⟩
  obtain ⟨z₀, hz₀_ell, hz₀_acc, _⟩ := polarJacobiPoly_zero_accumulation_mem_ellipse_witness
  refine ⟨⟨by dsimp [α]; norm_num, by dsimp [β]; norm_num, by dsimp [α]; rfl, by dsimp [β]; rfl⟩,
    ⟨by dsimp [a]; norm_num, ha_lt⟩, by simpa [α, β, ξ] using hpol2,
    by simpa [α, β, ξ] using polarJacobiPoly_monic (0 : ℂ) 0 3 2 hreg2,
    by simpa [α, β, ξ] using natDegree_polarJacobiPoly (0 : ℂ) 0 3 2 hreg2,
    by simpa [α, β, ξ] using hsob,
    by simpa [α, β, ξ] using hrec,
    by simpa [α, β, ξ] using hω_all,
    ⟨z₀, by simpa [ξ] using hz₀_ell, by simpa [α, β, ξ] using hz₀_acc⟩⟩

end JointDomainWitness

end Papers.arxiv_2409_04502

end
