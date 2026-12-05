module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Shahbaz, Madhu N. Belur, Chayan
   Bhawal, Debasattam Pal, "Optimal k-centers of a graph: a control-theoretic approach",
   arXiv:2406.05512, https://arxiv.org/abs/2406.05512. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2406_05512.PerturbedCharpoly

import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Implicit Polynomial Root Series and Path-Graph Eigenvalue Shift Maximization

First- and second-order Taylor expansions for the smooth root curve near `0` of perturbed
polynomials `a(s) + ε b(s) + ε^2 c(s)` (`a(0) = 0`, `a'(0) ≠ 0`), connected to
`(isHermitian_perturbedLaplacian G ε S).minEigenvalue` to establish `O(ε^3)`
smallest-eigenvalue shifts, unique global maximizers, and port-selection independence on
`SimpleGraph.pathGraph n` (`arXiv:2406.05512v1`), under standard Lean axioms.

## Source correspondence

- `\label{lem:perturb:epsi:num:den:series}` -> `implicitBeta1`, `implicitSingleBeta2`,
  `exists_implicitRoot_single`, `exists_implicitRoot_single_monic`.
- `\label{lem:perturb:doubleepsi:num:den:series}` -> `implicitPoly`, `implicitBeta2`,
  `exists_implicitRoot_double`, `exists_implicitRoot_double_monic`.
- `\label{lem:perturb:shiftmax:one}` -> `pathSingleBeta1`, `pathSingleBeta2`,
  `pathSingleOptCenter`, `isBigO_minEigenvalue_perturbedLaplacian_pathGraph_singleton`,
  `pathSingleShift_quadratic_strictMax_odd`,
  `eventually_minEigenvalue_pathGraph_singleton_max`.
- `\label{lem:perturb:shiftmax:two}` -> `pathDoubleBeta1`, `pathDoubleBeta2`,
  `isBigO_minEigenvalue_perturbedLaplacian_pathGraph_pair`,
  `pathDoubleShift_quadratic_strictMax_even`,
  `eventually_minEigenvalue_pathGraph_pair_max`.
- `\label{rem:RC:initial:voltage:reconciliation}` -> `pathDoubleBeta2Left`,
  `pathDoubleBeta2Right`, `pathDoubleBeta2_eq_add`, `pathDoubleBeta2_left_independent_max`,
  `pathDoubleBeta2_right_independent_max`.
-/

public section

open scoped BigOperators ContDiff Matrix Polynomial Topology

namespace Papers.arxiv_2406_05512

open Asymptotics Filter Matrix Polynomial Set SimpleGraph

/-! ### 1. Implicit Root Series for Perturbed Polynomials -/

/-- Quadratic-in-`ε` perturbed polynomial `p_ε(s) := a(s) + ε b(s) + ε^2 c(s)`. -/
noncomputable def implicitPoly (a b c : ℝ[X]) (ε : ℝ) : ℝ[X] :=
  a + Polynomial.C ε * b + Polynomial.C (ε ^ 2) * c

/-- Definitional unfolding of `implicitPoly`. -/
theorem implicitPoly_def (a b c : ℝ[X]) (ε : ℝ) :
    implicitPoly a b c ε = a + Polynomial.C ε * b + Polynomial.C (ε ^ 2) * c := by rfl

/-- First-order root series coefficient `β_1 = -b_0 / a_1`. -/
noncomputable def implicitBeta1 (a b : ℝ[X]) : ℝ := -b.coeff 0 / a.coeff 1

/-- Definitional unfolding of `implicitBeta1`. -/
theorem implicitBeta1_def (a b : ℝ[X]) : implicitBeta1 a b = -b.coeff 0 / a.coeff 1 := by rfl

/-- Second-order root series coefficient `β_2 = (a_1 b_1 b_0 - a_2 b_0^2 - a_1^2 c_0) / a_1^3`
for `a(s) + ε b(s) + ε^2 c(s)`. -/
noncomputable def implicitBeta2 (a b c : ℝ[X]) : ℝ :=
  (a.coeff 1 * b.coeff 1 * b.coeff 0 - a.coeff 2 * b.coeff 0 ^ 2 -
    a.coeff 1 ^ 2 * c.coeff 0) / a.coeff 1 ^ 3

/-- Definitional unfolding of `implicitBeta2`. -/
theorem implicitBeta2_def (a b c : ℝ[X]) :
    implicitBeta2 a b c = (a.coeff 1 * b.coeff 1 * b.coeff 0 - a.coeff 2 * b.coeff 0 ^ 2 -
      a.coeff 1 ^ 2 * c.coeff 0) / a.coeff 1 ^ 3 := by rfl

/-- Second-order root series coefficient `β_2 = (a_1 b_1 b_0 - a_2 b_0^2) / a_1^3` for
`a(s) + ε b(s)`. -/
noncomputable def implicitSingleBeta2 (a b : ℝ[X]) : ℝ :=
  (a.coeff 1 * b.coeff 1 * b.coeff 0 - a.coeff 2 * b.coeff 0 ^ 2) / a.coeff 1 ^ 3

/-- Definitional unfolding of `implicitSingleBeta2`. -/
theorem implicitSingleBeta2_def (a b : ℝ[X]) :
    implicitSingleBeta2 a b =
      (a.coeff 1 * b.coeff 1 * b.coeff 0 - a.coeff 2 * b.coeff 0 ^ 2) / a.coeff 1 ^ 3 := by
  rfl

/-- At `c = 0`, `implicitBeta2 a b 0` reduces to `implicitSingleBeta2 a b`. -/
@[simp] theorem implicitBeta2_zero_right (a b : ℝ[X]) :
    implicitBeta2 a b 0 = implicitSingleBeta2 a b := by
  simp [implicitBeta2_def, implicitSingleBeta2_def]

private lemma contDiff_poly_eval (p : ℝ[X]) (m : ℕ∞ω) :
    ContDiff ℝ m (fun x : ℝ ↦ p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simpa [show (fun x : ℝ ↦ (p + q).eval x) = fun x ↦ p.eval x + q.eval x by ext; simp]
      using ihp.add ihq
  | monomial k r =>
    rw [show (fun x : ℝ ↦ (Polynomial.monomial k r).eval x) = fun x ↦ r * x ^ k by
      ext x; simp [Polynomial.eval_monomial]]
    exact contDiff_const.mul (contDiff_id.pow k)

private lemma poly_eval_divX (p : ℝ[X]) (s : ℝ) :
    p.eval s = p.coeff 0 + s * p.divX.eval s := by
  have h := congrArg (Polynomial.eval s) (Polynomial.X_mul_divX_add p)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C] at h
  linarith

private lemma poly_eval_zero (p : ℝ[X]) : p.eval 0 = p.coeff 0 := by rw [poly_eval_divX]; simp

private lemma poly_eval_two (b : ℝ[X]) (s : ℝ) :
    b.eval s = b.coeff 0 + b.coeff 1 * s + s ^ 2 * b.divX.divX.eval s := by
  rw [poly_eval_divX b s, poly_eval_divX b.divX s, Polynomial.coeff_divX]; ring

private lemma poly_eval_three {a : ℝ[X]} (ha0 : a.coeff 0 = 0) (s : ℝ) :
    a.eval s = a.coeff 1 * s + a.coeff 2 * s ^ 2 + s ^ 3 * a.divX.divX.divX.eval s := by
  rw [poly_eval_divX a s, ha0, zero_add, poly_eval_divX a.divX s,
    poly_eval_divX a.divX.divX s, Polynomial.coeff_divX, Polynomial.coeff_divX,
    Polynomial.coeff_divX]; ring

private lemma tendsto_poly_comp {l : Filter ℝ} {g : ℝ → ℝ} (p : ℝ[X])
    (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun ε ↦ p.eval (g ε)) l (𝓝 (p.coeff 0)) := by
  rw [← poly_eval_zero]; exact ((contDiff_poly_eval p 0).continuous.tendsto 0).comp hg

private lemma isBigO_taylor_two {lam : ℝ → ℝ} (h0 : lam 0 = 0)
    (hcd : ContDiffAt ℝ ((3 : ℕ) : ℕ∞ω) lam 0) :
    (fun ε ↦ lam ε - (deriv lam 0 * ε + (1 / 2 * deriv (deriv lam) 0) * ε ^ 2)) =O[𝓝 0]
      (fun ε ↦ ε ^ 3) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hcd.eventually (by simp))
  have h0_mem : (0 : ℝ) ∈ Icc (-(r / 2)) (r / 2) := ⟨by linarith, by linarith⟩
  have hIcc : ∀ z ∈ Icc (-(r / 2)) (r / 2), ContDiffAt ℝ 3 lam z := fun z hz ↦ by
    refine hball ?_; rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact (abs_le.mpr hz).trans_lt (half_lt_self hr)
  have hcont : ContinuousOn (fun z ↦ |iteratedDeriv 3 lam z|) (Icc (-(r / 2)) (r / 2)) :=
    continuous_abs.comp_continuousOn fun z hz ↦ by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
        ((((hIcc z hz).derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
          (by norm_num)).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨z₀, _, hz₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0_mem⟩ hcont
  set M : ℝ := |iteratedDeriv 3 lam z₀|
  refine Asymptotics.IsBigO.of_bound (M / 6) ?_
  filter_upwards [Icc_mem_nhds (by linarith : -(r / 2) < 0) (half_pos hr)] with ε hε
  have hsub : uIcc 0 ε ⊆ Icc (-(r / 2)) (r / 2) := uIcc_subset_Icc h0_mem hε
  have htay := TauCeti.abs_sub_taylorWithinEval_le (f := lam) (n := 2) (M := M)
    (x₀ := 0) (x := ε) (fun t ht ↦ hIcc t (hsub ht))
    (fun t ht ↦ hz₀ (hsub (uIoo_subset_uIcc_self ht)))
  rw [TauCeti.taylorWithinEval_univ_two, h0, zero_add, sub_zero] at htay
  simp only [Real.norm_eq_abs, abs_pow] at htay ⊢
  have hfac : (Nat.factorial (2 + 1) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac] at htay
  linarith [show M * |ε| ^ 3 / 6 = M / 6 * |ε| ^ 3 by ring]

private lemma hasFDerivAt_zero_mul_poly {φ ψ : ℝ × ℝ → ℝ} (p : ℝ[X])
    (hφ0 : φ (0, 0) = 0) (hψ0 : ψ (0, 0) = 0)
    (hφ : DifferentiableAt ℝ φ (0, 0)) (hψ : DifferentiableAt ℝ ψ (0, 0)) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ φ q * (ψ q * p.eval q.2)) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ ψ q * p.eval q.2) (0, 0) :=
    hψ.mul (((contDiff_poly_eval p 1).comp contDiff_snd).differentiable one_ne_zero (0, 0))
  exact (hφ.hasFDerivAt.mul hd.hasFDerivAt).congr_fderiv (by simp [hφ0, hψ0])

/-- General quadratic-in-`ε` implicit root theorem: for `a.coeff 0 = 0` and `a.coeff 1 ≠ 0`,
there is a `C^3` local root curve `lam` with `lam 0 = 0`, unique among curves tending to `0`,
satisfying `lam'(0) = implicitBeta1 a b` and `O(ε^3)` Taylor remainder. -/
theorem exists_implicitRoot_double {a b c : ℝ[X]} (ha0 : a.coeff 0 = 0)
    (ha1 : a.coeff 1 ≠ 0) :
    ∃ lam : ℝ → ℝ, lam 0 = 0 ∧ ContDiffAt ℝ ((3 : ℕ) : ℕ∞ω) lam 0 ∧
      (∀ᶠ ε in 𝓝 0, (implicitPoly a b c ε).eval (lam ε) = 0) ∧
      (∀ μ : ℝ → ℝ, Tendsto μ (𝓝 0) (𝓝 0) →
        (∀ᶠ ε in 𝓝 0, (implicitPoly a b c ε).eval (μ ε) = 0) → μ =ᶠ[𝓝 0] lam) ∧
      HasDerivAt lam (implicitBeta1 a b) 0 ∧
      (fun ε ↦ lam ε - (implicitBeta1 a b * ε + implicitBeta2 a b c * ε ^ 2)) =O[𝓝 0]
        (fun ε ↦ ε ^ 3) := by
  set f : ℝ × ℝ → ℝ := fun p ↦ (implicitPoly a b c p.1).eval p.2
  have hf_eq : f = fun p : ℝ × ℝ ↦ a.eval p.2 + p.1 * b.eval p.2 + p.1 ^ 2 * c.eval p.2 := by
    ext ⟨ε, s⟩; simp [f, implicitPoly_def]
  have hcdf : ContDiffAt ℝ ((3 : ℕ) : ℕ∞ω) f (0, 0) := by
    rw [hf_eq]
    exact (((contDiff_poly_eval a 3).comp contDiff_snd).add
      (contDiff_fst.mul ((contDiff_poly_eval b 3).comp contDiff_snd)) |>.add
      ((contDiff_fst.pow 2).mul ((contDiff_poly_eval c 3).comp contDiff_snd))).contDiffAt
  have hf00 : f (0, 0) = 0 := by simp [hf_eq, poly_eval_zero, ha0]
  set L : ℝ × ℝ →L[ℝ] ℝ :=
    b.coeff 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + a.coeff 1 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfderiv : HasFDerivAt f L (0, 0) := by
    have hL (ε s : ℝ) : L (ε, s) = b.coeff 0 * ε + a.coeff 1 * s := by simp [L]
    have hform : f = fun p : ℝ × ℝ ↦ L p + p.2 * (p.2 * a.divX.divX.eval p.2) +
        p.1 * (p.2 * b.divX.eval p.2) + p.1 * (p.1 * c.eval p.2) := by
      ext ⟨ε, s⟩; rw [hf_eq]; dsimp only
      rw [hL, poly_eval_divX a s, ha0, zero_add, poly_eval_divX a.divX s,
        Polynomial.coeff_divX, poly_eval_divX b s]; ring
    rw [hform]
    have h1 := hasFDerivAt_zero_mul_poly a.divX.divX rfl rfl differentiableAt_snd
      differentiableAt_snd
    have h2 := hasFDerivAt_zero_mul_poly b.divX rfl rfl differentiableAt_fst
      differentiableAt_snd
    have h3 := hasFDerivAt_zero_mul_poly c rfl rfl differentiableAt_fst differentiableAt_fst
    exact (((L.hasFDerivAt.add h1).add h2).add h3).congr_fderiv (by simp)
  have hinr : fderiv ℝ f (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      a.coeff 1 • ContinuousLinearMap.id ℝ ℝ := by rw [hfderiv.fderiv]; ext; simp [L]
  have hinv : (fderiv ℝ f (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [hinr]
    exact ContinuousLinearMap.IsInvertible.of_inverse (g := (a.coeff 1)⁻¹ • .id ℝ ℝ)
      (by ext; simp [inv_mul_cancel₀ ha1]) (by ext; simp [mul_inv_cancel₀ ha1])
  have hpn : ((3 : ℕ) : ℕ∞ω) ≠ 0 := by simp
  set lam : ℝ → ℝ := hcdf.implicitFunction hpn hinv
  have hlam0 : lam 0 = 0 := hcdf.implicitFunction_apply_self hpn hinv
  have hlam_cd : ContDiffAt ℝ ((3 : ℕ) : ℕ∞ω) lam 0 :=
    hcdf.contDiffAt_implicitFunction hpn hinv
  have hlam_ev : ∀ᶠ ε in 𝓝 0, (implicitPoly a b c ε).eval (lam ε) = 0 := by
    simpa [f, hf00] using hcdf.eventually_apply_implicitFunction hpn hinv
  have hlam_uniq : ∀ μ : ℝ → ℝ, Tendsto μ (𝓝 0) (𝓝 0) →
      (∀ᶠ ε in 𝓝 0, (implicitPoly a b c ε).eval (μ ε) = 0) → μ =ᶠ[𝓝 0] lam := by
    intro μ hμ_tend hμ_ev
    filter_upwards [hμ_ev, (tendsto_id.prodMk_nhds hμ_tend).eventually
      (hcdf.eventually_apply_eq_iff_implicitFunction hpn hinv)] with ε h1 h2
    exact (h2.mp (by simpa [f, hf00] using h1)).symm
  set c₁ : ℝ := deriv lam 0
  set c₂ : ℝ := 1 / 2 * deriv (deriv lam) 0
  have hbigO : (fun ε ↦ lam ε - (c₁ * ε + c₂ * ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3) :=
    isBigO_taylor_two hlam0 hlam_cd
  obtain ⟨C, hC_ev⟩ := hbigO.bound
  set rem : ℝ → ℝ := fun ε ↦ lam ε - (c₁ * ε + c₂ * ε ^ 2)
  have hlam_split : ∀ ε, lam ε = c₁ * ε + c₂ * ε ^ 2 + rem ε := fun ε ↦ by dsimp [rem]; ring
  have hrem_div1 : Tendsto (fun ε ↦ rem ε / ε) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ C * ε ^ 2) := by fun_prop
    refine squeeze_zero_norm' ?_
      (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hc.tendsto 0))
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hC_ev, self_mem_nhdsWithin]
      with ε hε hne
    change ‖(lam ε - (c₁ * ε + c₂ * ε ^ 2)) / ε‖ ≤ C * ε ^ 2
    simp only [Real.norm_eq_abs, abs_div, abs_pow] at hε ⊢
    rw [div_le_iff₀ (abs_pos.mpr hne)]
    linarith [show C * ε ^ 2 * |ε| = C * |ε| ^ 3 by rw [← sq_abs]; ring]
  have hrem_div2 : Tendsto (fun ε ↦ rem ε / ε ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ C * |ε|) := by fun_prop
    refine squeeze_zero_norm' ?_
      (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hc.tendsto 0))
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hC_ev, self_mem_nhdsWithin]
      with ε hε hne
    change ‖(lam ε - (c₁ * ε + c₂ * ε ^ 2)) / ε ^ 2‖ ≤ C * |ε|
    simp only [Real.norm_eq_abs, abs_div, abs_pow] at hε ⊢
    rw [div_le_iff₀ (pow_pos (abs_pos.mpr hne) 2)]
    linarith [show C * |ε| * |ε| ^ 2 = C * |ε| ^ 3 by ring]
  have hlam_cont : Tendsto lam (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa [hlam0] using hlam_cd.continuousAt.tendsto)
  have hlam_div1 : Tendsto (fun ε ↦ lam ε / ε) (𝓝[≠] 0) (𝓝 c₁) := by
    have hc : Continuous (fun ε : ℝ ↦ c₁ + c₂ * ε) := by fun_prop
    rw [← add_zero c₁]
    refine (Tendsto.add (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hc.tendsto 0))
      hrem_div1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hne : ε ≠ 0)
    rw [hlam_split ε]; field_simp
  have hc₁_eq : c₁ = implicitBeta1 a b := by
    let g₁ : ℝ → ℝ := fun ε ↦ a.coeff 1 * (lam ε / ε) +
      lam ε * (lam ε / ε) * a.divX.divX.eval (lam ε) + b.eval (lam ε) + ε * c.eval (lam ε)
    have hlim : Tendsto g₁ (𝓝[≠] 0) (𝓝 (a.coeff 1 * c₁ + b.coeff 0)) := by
      have hp_c : Tendsto (fun ε ↦ ε * c.eval (lam ε)) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id).mul
          (tendsto_poly_comp c hlam_cont)
      simpa [g₁] using (((tendsto_const_nhds.mul hlam_div1).add
        ((hlam_cont.mul hlam_div1).mul (tendsto_poly_comp a.divX.divX hlam_cont))).add
        (tendsto_poly_comp b hlam_cont)).add hp_c
    have hzero : g₁ =ᶠ[𝓝[≠] 0] 0 := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hlam_ev, self_mem_nhdsWithin]
        with ε hε (hne : ε ≠ 0)
      have hexp : (implicitPoly a b c ε).eval (lam ε) = ε * g₁ ε := by
        simp only [implicitPoly_def, g₁, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C]
        rw [poly_eval_divX a (lam ε), ha0, zero_add, poly_eval_divX a.divX (lam ε),
          Polynomial.coeff_divX]
        field_simp
      rw [hε] at hexp; exact (mul_eq_zero.mp hexp.symm).resolve_left hne
    have hrel : a.coeff 1 * c₁ + b.coeff 0 = 0 :=
      tendsto_nhds_unique (hlim.congr' hzero) tendsto_const_nhds
    rw [implicitBeta1_def, eq_div_iff ha1]; linarith
  have hc₂_eq : c₂ = implicitBeta2 a b c := by
    have ha1_c1 : a.coeff 1 * c₁ + b.coeff 0 = 0 := by
      rw [hc₁_eq, implicitBeta1_def]; field_simp; ring
    let g₂ : ℝ → ℝ := fun ε ↦ (a.coeff 1 * c₂ + a.coeff 1 * (rem ε / ε ^ 2)) +
      a.coeff 2 * (lam ε / ε) ^ 2 + lam ε * (lam ε / ε) ^ 2 * a.divX.divX.divX.eval (lam ε) +
      b.coeff 1 * (lam ε / ε) + lam ε * (lam ε / ε) * b.divX.divX.eval (lam ε) +
      c.coeff 0 + lam ε * c.divX.eval (lam ε)
    have hlim : Tendsto g₂ (𝓝[≠] 0)
        (𝓝 (a.coeff 1 * c₂ + a.coeff 2 * c₁ ^ 2 + b.coeff 1 * c₁ + c.coeff 0)) := by
      have ht1 : Tendsto (fun ε ↦ a.coeff 1 * c₂ + a.coeff 1 * (rem ε / ε ^ 2)) (𝓝[≠] 0)
          (𝓝 (a.coeff 1 * c₂)) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hrem_div2)
      simpa [g₂] using (((((ht1.add (tendsto_const_nhds.mul (hlam_div1.pow 2))).add
        ((hlam_cont.mul (hlam_div1.pow 2)).mul
          (tendsto_poly_comp a.divX.divX.divX hlam_cont))).add
        (tendsto_const_nhds.mul hlam_div1)).add
        ((hlam_cont.mul hlam_div1).mul (tendsto_poly_comp b.divX.divX hlam_cont))).add
        tendsto_const_nhds).add (hlam_cont.mul (tendsto_poly_comp c.divX hlam_cont))
    have hzero : g₂ =ᶠ[𝓝[≠] 0] 0 := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hlam_ev, self_mem_nhdsWithin]
        with ε hε (hne : ε ≠ 0)
      have hlin_cancel : a.coeff 1 * lam ε + ε * b.coeff 0 =
          ε ^ 2 * (a.coeff 1 * c₂) + a.coeff 1 * rem ε := by
        rw [hlam_split ε]; linear_combination ε * ha1_c1
      have hexp : (implicitPoly a b c ε).eval (lam ε) = ε ^ 2 * g₂ ε := by
        simp only [implicitPoly_def, g₂, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C]
        rw [poly_eval_three ha0 (lam ε), poly_eval_two b (lam ε), poly_eval_divX c (lam ε)]
        have : ε ^ 2 ≠ 0 := pow_ne_zero 2 hne
        field_simp; linear_combination hlin_cancel
      rw [hε] at hexp; exact (mul_eq_zero.mp hexp.symm).resolve_left (pow_ne_zero 2 hne)
    have hrel : a.coeff 1 * c₂ + a.coeff 2 * c₁ ^ 2 + b.coeff 1 * c₁ + c.coeff 0 = 0 :=
      tendsto_nhds_unique (hlim.congr' hzero) tendsto_const_nhds
    rw [hc₁_eq, implicitBeta1_def] at hrel
    rw [implicitBeta2_def, eq_div_iff (pow_ne_zero 3 ha1)]
    have hexpand : a.coeff 1 ^ 2 *
        (a.coeff 1 * c₂ + a.coeff 2 * (-b.coeff 0 / a.coeff 1) ^ 2 +
          b.coeff 1 * (-b.coeff 0 / a.coeff 1) + c.coeff 0) =
        c₂ * a.coeff 1 ^ 3 - (a.coeff 1 * b.coeff 1 * b.coeff 0 -
          a.coeff 2 * b.coeff 0 ^ 2 - a.coeff 1 ^ 2 * c.coeff 0) := by field_simp; ring
    rw [hrel, mul_zero] at hexpand; linarith
  refine ⟨lam, hlam0, hlam_cd, hlam_ev, hlam_uniq, ?_, by rwa [← hc₁_eq, ← hc₂_eq]⟩
  rw [← hc₁_eq]; exact (hlam_cd.differentiableAt (by norm_num)).hasDerivAt

/-- Linear-in-`ε` implicit root theorem (`c = 0`). -/
theorem exists_implicitRoot_single {a b : ℝ[X]} (ha0 : a.coeff 0 = 0) (ha1 : a.coeff 1 ≠ 0) :
    ∃ lam : ℝ → ℝ, lam 0 = 0 ∧ ContDiffAt ℝ ((3 : ℕ) : ℕ∞ω) lam 0 ∧
      (∀ᶠ ε in 𝓝 0, (a + Polynomial.C ε * b).eval (lam ε) = 0) ∧
      (∀ μ : ℝ → ℝ, Tendsto μ (𝓝 0) (𝓝 0) →
        (∀ᶠ ε in 𝓝 0, (a + Polynomial.C ε * b).eval (μ ε) = 0) → μ =ᶠ[𝓝 0] lam) ∧
      HasDerivAt lam (implicitBeta1 a b) 0 ∧
      (fun ε ↦ lam ε - (implicitBeta1 a b * ε + implicitSingleBeta2 a b * ε ^ 2)) =O[𝓝 0]
        (fun ε ↦ ε ^ 3) := by
  obtain ⟨lam, h0, hcd, hev, huniq, hd, hO⟩ :=
    exists_implicitRoot_double (b := b) (c := 0) ha0 ha1
  have hp : ∀ ε, implicitPoly a b 0 ε = a + Polynomial.C ε * b := fun ε ↦ by
    simp [implicitPoly_def]
  simp only [hp] at hev huniq; simp only [implicitBeta2_zero_right] at hO
  exact ⟨lam, h0, hcd, hev, huniq, hd, hO⟩

private lemma degree_C_mul_lt {n : ℕ} {a p : ℝ[X]} (ha_monic : a.Monic)
    (ha_deg : a.natDegree = n) (hp : p.natDegree < n) (r : ℝ) :
    (Polynomial.C r * p).degree < a.degree := by
  calc (Polynomial.C r * p).degree ≤ 0 + (p.natDegree : WithBot ℕ) :=
        (Polynomial.degree_mul_le _ _).trans
          (add_le_add Polynomial.degree_C_le Polynomial.degree_le_natDegree)
    _ = (p.natDegree : WithBot ℕ) := zero_add _
    _ < (n : WithBot ℕ) := Nat.cast_lt.mpr hp
    _ = a.degree := by rw [← ha_deg, Polynomial.degree_eq_natDegree ha_monic.ne_zero]

/-- Monic/degree/`b_0 ≠ 0` linear-in-`ε` implicit root theorem. -/
theorem exists_implicitRoot_single_monic {n : ℕ} {a b : ℝ[X]}
    (ha_monic : a.Monic) (ha_deg : a.natDegree = n) (hb_deg : b.natDegree < n)
    (ha0 : a.coeff 0 = 0) (ha1 : a.coeff 1 ≠ 0) (hb0 : b.coeff 0 ≠ 0) :
    (∀ ε : ℝ, (a + Polynomial.C ε * b).Monic ∧ (a + Polynomial.C ε * b).natDegree = n) ∧
      implicitBeta1 a b ≠ 0 ∧
      ∃ lam : ℝ → ℝ, lam 0 = 0 ∧ (∀ᶠ ε in 𝓝 0, (a + Polynomial.C ε * b).eval (lam ε) = 0) ∧
        (∀ μ : ℝ → ℝ, Tendsto μ (𝓝 0) (𝓝 0) →
          (∀ᶠ ε in 𝓝 0, (a + Polynomial.C ε * b).eval (μ ε) = 0) → μ =ᶠ[𝓝 0] lam) ∧
        HasDerivAt lam (implicitBeta1 a b) 0 ∧
        (fun ε ↦ lam ε - (implicitBeta1 a b * ε + implicitSingleBeta2 a b * ε ^ 2)) =O[𝓝 0]
          (fun ε ↦ ε ^ 3) := by
  refine ⟨fun ε ↦ ?_, div_ne_zero (neg_ne_zero.mpr hb0) ha1, ?_⟩
  · have hlt := degree_C_mul_lt ha_monic ha_deg hb_deg ε
    exact ⟨ha_monic.add_of_left hlt,
      by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, ha_deg]⟩
  · obtain ⟨lam, h0, _, hev, huniq, hd, hO⟩ := exists_implicitRoot_single ha0 ha1
    exact ⟨lam, h0, hev, huniq, hd, hO⟩

/-- Monic/degree/`b_0 ≠ 0`/`c_0 ≠ 0` quadratic-in-`ε` implicit root theorem. -/
theorem exists_implicitRoot_double_monic {n : ℕ} {a b c : ℝ[X]}
    (ha_monic : a.Monic) (ha_deg : a.natDegree = n)
    (hb_deg : b.natDegree < n) (hc_deg : c.natDegree + 2 ≤ n)
    (ha0 : a.coeff 0 = 0) (ha1 : a.coeff 1 ≠ 0) (hb0 : b.coeff 0 ≠ 0) (hc0 : c.coeff 0 ≠ 0) :
    (∀ ε : ℝ, (implicitPoly a b c ε).Monic ∧ (implicitPoly a b c ε).natDegree = n) ∧
      implicitBeta1 a b ≠ 0 ∧ implicitBeta2 a b c ≠ implicitSingleBeta2 a b ∧
      ∃ lam : ℝ → ℝ, lam 0 = 0 ∧ (∀ᶠ ε in 𝓝 0, (implicitPoly a b c ε).eval (lam ε) = 0) ∧
        (∀ μ : ℝ → ℝ, Tendsto μ (𝓝 0) (𝓝 0) →
          (∀ᶠ ε in 𝓝 0, (implicitPoly a b c ε).eval (μ ε) = 0) → μ =ᶠ[𝓝 0] lam) ∧
        HasDerivAt lam (implicitBeta1 a b) 0 ∧
        (fun ε ↦ lam ε - (implicitBeta1 a b * ε + implicitBeta2 a b c * ε ^ 2)) =O[𝓝 0]
          (fun ε ↦ ε ^ 3) := by
  have hne2 : implicitBeta2 a b c ≠ implicitSingleBeta2 a b := fun heq ↦ by
    have hsub : implicitBeta2 a b c - implicitSingleBeta2 a b = -c.coeff 0 / a.coeff 1 := by
      rw [implicitBeta2_def, implicitSingleBeta2_def]; field_simp; ring
    rw [heq, sub_self] at hsub; exact div_ne_zero (neg_ne_zero.mpr hc0) ha1 hsub.symm
  refine ⟨fun ε ↦ ?_, div_ne_zero (neg_ne_zero.mpr hb0) ha1, hne2, ?_⟩
  · have hlt : (Polynomial.C ε * b + Polynomial.C (ε ^ 2) * c).degree < a.degree :=
      (Polynomial.degree_add_le _ _).trans_lt <| max_lt
        (degree_C_mul_lt ha_monic ha_deg hb_deg ε)
        (degree_C_mul_lt ha_monic ha_deg (by omega) (ε ^ 2))
    rw [implicitPoly_def, add_assoc]
    exact ⟨ha_monic.add_of_left hlt,
      by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, ha_deg]⟩
  · obtain ⟨lam, h0, _, hev, huniq, hd, hO⟩ := exists_implicitRoot_double ha0 ha1
    exact ⟨lam, h0, hev, huniq, hd, hO⟩

/-! ### 2. Perturbed Eigenvalue Shift Expansions and Optimal Ports on `pathGraph n` -/

/-- `(isHermitian_perturbedLaplacian G ε S).minEigenvalue` is a root of
`(perturbedLaplacian G ε S).charpoly` for any nonempty finite graph `G`. -/
theorem eval_charpoly_minEigenvalue_perturbedLaplacian
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (S : Finset V) :
    (perturbedLaplacian G ε S).charpoly.eval
      (isHermitian_perturbedLaplacian G ε S).minEigenvalue = 0 := by
  obtain ⟨v, hv1, hMv⟩ := exists_unit_eigenvector_minEigenvalue
    (isHermitian_perturbedLaplacian G ε S)
  have hv_ne : v ≠ 0 := by rintro rfl; simp at hv1
  have hker :
      (Matrix.scalar V (isHermitian_perturbedLaplacian G ε S).minEigenvalue -
        perturbedLaplacian G ε S) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, hMv]; ext i; simp [Matrix.scalar_apply]
  rw [Matrix.eval_charpoly]; exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hker⟩

/-- `(isHermitian_perturbedLaplacian G ε S).minEigenvalue → 0` as `ε → 0`. -/
theorem tendsto_minEigenvalue_perturbedLaplacian
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Tendsto (fun ε ↦ (isHermitian_perturbedLaplacian G ε S).minEigenvalue) (𝓝 0) (𝓝 0) := by
  have hc_neg : Continuous (fun ε : ℝ ↦ -|ε|) := by fun_prop
  have hc_pos : Continuous (fun ε : ℝ ↦ |ε|) := by fun_prop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using hc_neg.tendsto 0) (by simpa using hc_pos.tendsto 0) (fun ε ↦ ?_) (fun ε ↦ ?_)
  · refine le_minEigenvalue_of_forall_dotProduct (isHermitian_perturbedLaplacian G ε S)
      fun y ↦ ?_
    have hpsd : 0 ≤ y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) := by
      simpa using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg y
    have hport_le : ∑ i ∈ S, y i ^ 2 ≤ y ⬝ᵥ y := by
      simp only [dotProduct, sq]; exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ mul_self_nonneg _
    have hport_nn : 0 ≤ ∑ i ∈ S, y i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [perturbedLaplacian_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, dotProduct_portProj_mulVec]
    have h1 := mul_le_mul_of_nonpos_left hport_le (neg_nonpos.mpr (abs_nonneg ε))
    have h2 := mul_le_mul_of_nonneg_right (neg_abs_le ε) hport_nn
    linarith
  · have hray := (isHermitian_perturbedLaplacian G ε S).minEigenvalue_mul_dotProduct_le 1
    have hM1 : (1 : V → ℝ) ⬝ᵥ (perturbedLaplacian G ε S *ᵥ 1) = ε * (S.card : ℝ) := by
      rw [perturbedLaplacian_def, Matrix.add_mulVec, G.lapMatrix_mulVec_one_eq_zero (R := ℝ),
        zero_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_portProj_mulVec]
      simp
    rw [show (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) by simp [dotProduct], hM1] at hray
    have hle : ε * (S.card : ℝ) ≤ |ε| * (Fintype.card V : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_abs_self ε) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_univ S)) (abs_nonneg ε))
    exact le_of_mul_le_mul_right (hray.trans hle) (Nat.cast_pos.mpr Fintype.card_pos)

private lemma neg_one_pow_cases (m : ℕ) : (-1 : ℝ) ^ m = 1 ∨ (-1 : ℝ) ^ m = -1 := by
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih => rw [pow_succ]; rcases ih with h | h <;> simp [h]

private lemma neg_one_pow_pred_and_self {n : ℕ} (hn : 2 ≤ n) :
    (-1 : ℝ) ^ (n - 1) = -(-1 : ℝ) ^ (n - 2) ∧ (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - 2) :=
  ⟨by conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
      ring,
   by conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
      norm_num⟩

private lemma isBigO_minEigenvalue_pathGraph_of_charpoly {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n)
    (S : Finset (Fin n)) (b c : ℝ[X])
    (hcp : ∀ ε, (perturbedLaplacian (pathGraph n) ε S).charpoly =
      implicitPoly ((pathGraph n).lapMatrix ℝ).charpoly b c ε) :
    (fun ε ↦ (isHermitian_perturbedLaplacian (pathGraph n) ε S).minEigenvalue -
      (implicitBeta1 ((pathGraph n).lapMatrix ℝ).charpoly b * ε +
        implicitBeta2 ((pathGraph n).lapMatrix ℝ).charpoly b c * ε ^ 2)) =O[𝓝 0]
      (fun ε ↦ ε ^ 3) := by
  set a := ((pathGraph n).lapMatrix ℝ).charpoly
  have ha1 : a.coeff 1 ≠ 0 := by
    rw [charpoly_lapMatrix_pathGraph_coeff_one hn]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (by omega))
  obtain ⟨lam, _, _, _, huniq, _, hO⟩ :=
    exists_implicitRoot_double (b := b) (c := c) (charpoly_lapMatrix_pathGraph_coeff_zero hn) ha1
  have hμ_eq := huniq _ (tendsto_minEigenvalue_perturbedLaplacian (pathGraph n) S) <|
    Eventually.of_forall fun ε ↦ by
      rw [← hcp ε]; exact eval_charpoly_minEigenvalue_perturbedLaplacian (pathGraph n) ε S
  exact hO.congr' (hμ_eq.mono fun ε hε ↦ by dsimp only at hε ⊢; rw [hε]) EventuallyEq.rfl

private lemma eventually_lt_of_quadratic_lt {f g : ℝ → ℝ} {β₁ βf βg : ℝ}
    (hf : (fun ε ↦ f ε - (β₁ * ε + βf * ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3))
    (hg : (fun ε ↦ g ε - (β₁ * ε + βg * ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3))
    (hlt : βf < βg) : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), f ε < g ε := by
  obtain ⟨Cf, hCf⟩ := hf.bound; obtain ⟨Cg, hCg⟩ := hg.bound
  set δ : ℝ := βg - βf
  have hδ : 0 < δ := sub_pos.mpr hlt
  set r : ℝ := δ / (2 * (max Cf 0 + max Cg 0 + 1))
  have hr : 0 < r := by positivity
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hCf,
    eventually_nhdsWithin_of_eventually_nhds hCg,
    eventually_nhdsWithin_of_eventually_nhds (Ioo_mem_nhds (by linarith : -r < 0) hr),
    self_mem_nhdsWithin] with ε h1 h2 hIoo hne
  simp only [Real.norm_eq_abs, abs_pow] at h1 h2
  have h1' := h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ 0) (by positivity))
  have h2' := h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ 0) (by positivity))
  have hprod : (max Cf 0 + max Cg 0) * |ε| < δ / 2 :=
    (mul_le_mul_of_nonneg_left (abs_lt.mpr hIoo).le (by positivity)).trans_lt
      (by calc (max Cf 0 + max Cg 0) * r < (max Cf 0 + max Cg 0 + 1) * r := by nlinarith
            _ = δ / 2 := by dsimp [r]; field_simp)
  have herr : (max Cf 0 + max Cg 0) * |ε| ^ 3 < (δ / 2) * ε ^ 2 := by
    rw [show |ε| ^ 3 = |ε| * ε ^ 2 by rw [pow_succ', sq_abs], ← mul_assoc]
    exact mul_lt_mul_of_pos_right hprod (sq_pos_of_ne_zero hne)
  linarith [abs_le.mp h1', abs_le.mp h2',
    show βg * ε ^ 2 - βf * ε ^ 2 = δ * ε ^ 2 by dsimp [δ]; ring]

/-- First-order shift coefficient `β_1 = 1 / n` for a single port on `pathGraph n`. -/
noncomputable def pathSingleBeta1 (n : ℕ) : ℝ := 1 / (n : ℝ)

/-- Definitional unfolding of `pathSingleBeta1`. -/
theorem pathSingleBeta1_def (n : ℕ) : pathSingleBeta1 n = 1 / (n : ℝ) := by rfl

/-- Second-order shift coefficient `β_2(j)` for a single port `j` on `pathGraph n`. -/
noncomputable def pathSingleBeta2 (n : ℕ) (j : Fin n) : ℝ :=
  -(((n : ℝ) ^ 2 - 1 + 12 * (((j.1 : ℝ) + 1) - ((n : ℝ) + 1) / 2) ^ 2) / (12 * (n : ℝ) ^ 2))

/-- Definitional unfolding of `pathSingleBeta2`. -/
theorem pathSingleBeta2_def (n : ℕ) (j : Fin n) :
    pathSingleBeta2 n j = -(((n : ℝ) ^ 2 - 1 +
      12 * (((j.1 : ℝ) + 1) - ((n : ℝ) + 1) / 2) ^ 2) / (12 * (n : ℝ) ^ 2)) := by rfl

/-- Center vertex `(n - 1) / 2` (`1`-indexed `(n + 1) / 2` when `n` is odd) of `pathGraph n`. -/
def pathSingleOptCenter (n : ℕ) (hn : 1 ≤ n) : Fin n := ⟨(n - 1) / 2, by omega⟩

/-- Underlying index of `pathSingleOptCenter`. -/
@[simp] theorem pathSingleOptCenter_val (n : ℕ) (hn : 1 ≤ n) :
    (pathSingleOptCenter n hn).1 = (n - 1) / 2 := by rfl

/-- Exact `O(ε^3)` expansion of
`(isHermitian_perturbedLaplacian (pathGraph n) ε {j}).minEigenvalue` for every `2 ≤ n` and
`j : Fin n`. -/
theorem isBigO_minEigenvalue_perturbedLaplacian_pathGraph_singleton
    {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    let _ : Nonempty (Fin n) := ⟨j⟩
    (fun ε ↦ (isHermitian_perturbedLaplacian (pathGraph n) ε {j}).minEigenvalue -
        ((1 / (n : ℝ)) * ε -
          (((n : ℝ) ^ 2 - 1 + 12 * (((j.1 : ℝ) + 1) - ((n : ℝ) + 1) / 2) ^ 2) /
            (12 * (n : ℝ) ^ 2)) * ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3) := by
  intro _
  set a := ((pathGraph n).lapMatrix ℝ).charpoly
  set b := pathSinglePerturbB n j
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hO := isBigO_minEigenvalue_pathGraph_of_charpoly hn {j} b 0 fun ε ↦ by
    simp [implicitPoly_def, charpoly_perturbedLaplacian_pathGraph_singleton hn j ε, b]
  obtain ⟨hp1, hp0⟩ := neg_one_pow_pred_and_self hn
  have hb1 : implicitBeta1 a b = 1 / (n : ℝ) := by
    rw [implicitBeta1_def, charpoly_lapMatrix_pathGraph_coeff_one hn,
      pathSinglePerturbB_coeff_zero hn j, hp1, hp0]
    rcases neg_one_pow_cases (n - 2) with hs | hs <;> · rw [hs]; field_simp
  have hb2 : implicitSingleBeta2 a b = pathSingleBeta2 n j := by
    rw [implicitSingleBeta2_def, pathSingleBeta2_def, charpoly_lapMatrix_pathGraph_coeff_one hn,
      charpoly_lapMatrix_pathGraph_coeff_two hn, pathSinglePerturbB_coeff_zero hn j,
      pathSinglePerturbB_coeff_one hn j, hp1, hp0]
    rcases neg_one_pow_cases (n - 2) with hs | hs <;>
      · rw [hs, ← neg_div, div_eq_div_iff
          (pow_ne_zero 3 (mul_ne_zero (by norm_num) hn_ne)) (by positivity)]
        ring
  refine hO.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [implicitBeta2_zero_right, hb1, hb2, pathSingleBeta2_def]; ring

/-- Strict global maximization of the single-port second-order shift at `pathSingleOptCenter` for
odd `n ≥ 3` and `ε ≠ 0`. -/
theorem pathSingleShift_quadratic_strictMax_odd {n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n)
    {ε : ℝ} (hε : ε ≠ 0) :
    let jstar : Fin n := pathSingleOptCenter n (by omega)
    ((jstar.1 : ℝ) + 1 = ((n : ℝ) + 1) / 2) ∧
      pathSingleBeta1 n * ε + pathSingleBeta2 n jstar * ε ^ 2 =
        (1 / (n : ℝ)) * ε - (((n : ℝ) ^ 2 - 1) / (12 * (n : ℝ) ^ 2)) * ε ^ 2 ∧
      ∀ j : Fin n, j ≠ jstar →
        pathSingleBeta1 n * ε + pathSingleBeta2 n j * ε ^ 2 <
          pathSingleBeta1 n * ε + pathSingleBeta2 n jstar * ε ^ 2 := by
  intro jstar
  have hjstar_real : (jstar.1 : ℝ) + 1 = ((n : ℝ) + 1) / 2 := by
    rcases hn_odd with ⟨k, hk⟩
    rw [show jstar.1 = k by simp only [jstar, pathSingleOptCenter_val, hk]; omega, hk]
    push_cast; ring
  have hjstar_b2 : pathSingleBeta2 n jstar = -(((n : ℝ) ^ 2 - 1) / (12 * (n : ℝ) ^ 2)) := by
    rw [pathSingleBeta2_def, hjstar_real]; ring
  refine ⟨hjstar_real, by rw [pathSingleBeta1_def, hjstar_b2]; ring, fun j hj ↦ ?_⟩
  have hdiff : ((j.1 : ℝ) + 1) - ((n : ℝ) + 1) / 2 ≠ 0 := fun h ↦
    hj (Fin.ext (Nat.cast_injective (R := ℝ) (by linarith [hjstar_real])))
  have hsq : 0 < (((j.1 : ℝ) + 1) - ((n : ℝ) + 1) / 2) ^ 2 := sq_pos_of_ne_zero hdiff
  have hdiv : ((n : ℝ) ^ 2 - 1) / (12 * (n : ℝ) ^ 2) <
      ((n : ℝ) ^ 2 - 1 + 12 * (((j.1 : ℝ) + 1) - ((n : ℝ) + 1) / 2) ^ 2) /
        (12 * (n : ℝ) ^ 2) := div_lt_div_of_pos_right (by linarith) (by positivity)
  have hb2_lt : pathSingleBeta2 n j < pathSingleBeta2 n jstar := by
    rw [pathSingleBeta2_def, hjstar_b2]; linarith
  nlinarith [sq_pos_of_ne_zero hε]

/-- Exact single-port perturbed Laplacian smallest-eigenvalue global maximization on `pathGraph n`
for odd `n ≥ 3` and nonzero `ε` sufficiently close to `0`. -/
theorem eventually_minEigenvalue_pathGraph_singleton_max {n : ℕ}
    (hn_odd : Odd n) (hn : 3 ≤ n) :
    let jstar : Fin n := pathSingleOptCenter n (by omega)
    let _ : Nonempty (Fin n) := ⟨jstar⟩
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      (∀ j : Fin n, j ≠ jstar →
        (isHermitian_perturbedLaplacian (pathGraph n) ε {j}).minEigenvalue <
          (isHermitian_perturbedLaplacian (pathGraph n) ε {jstar}).minEigenvalue) ∧
      IsMPLSEOptimal (pathGraph n) ε 1 {jstar} := by
  intro jstar _
  have hO_fn : ∀ i : Fin n,
      (fun ε ↦ (isHermitian_perturbedLaplacian (pathGraph n) ε {i}).minEigenvalue -
        (pathSingleBeta1 n * ε + pathSingleBeta2 n i * ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3) := fun i ↦
    (isBigO_minEigenvalue_perturbedLaplacian_pathGraph_singleton (by omega) i).congr'
      (Eventually.of_forall fun ε ↦ by
        dsimp only; rw [pathSingleBeta1_def, pathSingleBeta2_def]; ring) EventuallyEq.rfl
  have hpw : ∀ j : Fin n, ∀ᶠ ε in 𝓝[≠] (0 : ℝ), j ≠ jstar →
      (isHermitian_perturbedLaplacian (pathGraph n) ε {j}).minEigenvalue <
        (isHermitian_perturbedLaplacian (pathGraph n) ε {jstar}).minEigenvalue := fun j ↦ by
    by_cases hj : j = jstar
    · exact Eventually.of_forall fun _ hne ↦ absurd hj hne
    · obtain ⟨_, _, hmax⟩ := pathSingleShift_quadratic_strictMax_odd hn_odd hn one_ne_zero
      have hlt := hmax j hj; simp only [mul_one, one_pow] at hlt
      exact (eventually_lt_of_quadratic_lt (hO_fn j) (hO_fn jstar) (by linarith)).mono
        fun _ h _ ↦ h
  filter_upwards [eventually_all.mpr hpw] with ε hε
  rw [isMPLSEOptimal_def]
  refine ⟨hε, Finset.card_singleton jstar, fun S' hS' ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hS'
  by_cases hj : j = jstar
  · subst hj; exact le_rfl
  · exact (hε j hj).le

/-- First-order shift coefficient `β_1 = 2 / n` for two ports on `pathGraph n`. -/
noncomputable def pathDoubleBeta1 (n : ℕ) : ℝ := 2 / (n : ℝ)

/-- Definitional unfolding of `pathDoubleBeta1`. -/
theorem pathDoubleBeta1_def (n : ℕ) : pathDoubleBeta1 n = 2 / (n : ℝ) := by rfl

/-- Second-order shift coefficient `β_2(j₁, j₂)` for two ports on `pathGraph n`. -/
noncomputable def pathDoubleBeta2 (n : ℕ) (j₁ j₂ : Fin n) : ℝ :=
  -(((n : ℝ) ^ 2 - 4 + 24 * ((((j₁.1 : ℝ) + 1) - ((n : ℝ) + 2) / 4) ^ 2 +
      (((j₂.1 : ℝ) + 1) - (3 * (n : ℝ) + 2) / 4) ^ 2)) / (12 * (n : ℝ) ^ 2))

/-- Definitional unfolding of `pathDoubleBeta2`. -/
theorem pathDoubleBeta2_def (n : ℕ) (j₁ j₂ : Fin n) :
    pathDoubleBeta2 n j₁ j₂ = -(((n : ℝ) ^ 2 - 4 +
      24 * ((((j₁.1 : ℝ) + 1) - ((n : ℝ) + 2) / 4) ^ 2 +
        (((j₂.1 : ℝ) + 1) - (3 * (n : ℝ) + 2) / 4) ^ 2)) / (12 * (n : ℝ) ^ 2)) := by rfl

/-- Exact `O(ε^3)` expansion of
`(isHermitian_perturbedLaplacian (pathGraph n) ε {j₁, j₂}).minEigenvalue` for every `2 ≤ n` and
`j₁.1 < j₂.1`. -/
theorem isBigO_minEigenvalue_perturbedLaplacian_pathGraph_pair
    {n : ℕ} (hn : 2 ≤ n) {j₁ j₂ : Fin n} (hj : j₁.1 < j₂.1) :
    let _ : Nonempty (Fin n) := ⟨j₁⟩
    (fun ε ↦ (isHermitian_perturbedLaplacian (pathGraph n) ε {j₁, j₂}).minEigenvalue -
        ((2 / (n : ℝ)) * ε -
          (((n : ℝ) ^ 2 - 4 +
            24 * ((((j₁.1 : ℝ) + 1) - ((n : ℝ) + 2) / 4) ^ 2 +
              (((j₂.1 : ℝ) + 1) - (3 * (n : ℝ) + 2) / 4) ^ 2)) /
            (12 * (n : ℝ) ^ 2)) * ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3) := by
  intro _
  set a := ((pathGraph n).lapMatrix ℝ).charpoly
  set b := pathDoublePerturbB n j₁ j₂
  set c := pathDoublePerturbC n j₁ j₂
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hO := isBigO_minEigenvalue_pathGraph_of_charpoly hn {j₁, j₂} b c fun ε ↦ by
    rw [implicitPoly_def, charpoly_perturbedLaplacian_pathGraph_pair hn j₁ j₂ hj ε]
  obtain ⟨hp1, hp0⟩ := neg_one_pow_pred_and_self hn
  have hb1 : implicitBeta1 a b = 2 / (n : ℝ) := by
    rw [implicitBeta1_def, charpoly_lapMatrix_pathGraph_coeff_one hn,
      pathDoublePerturbB_coeff_zero hn j₁ j₂, hp1, hp0]
    rcases neg_one_pow_cases (n - 2) with hs | hs <;> · rw [hs]; field_simp
  have hb2 : implicitBeta2 a b c = pathDoubleBeta2 n j₁ j₂ := by
    rw [implicitBeta2_def, pathDoubleBeta2_def, charpoly_lapMatrix_pathGraph_coeff_one hn,
      charpoly_lapMatrix_pathGraph_coeff_two hn, pathDoublePerturbB_coeff_zero hn j₁ j₂,
      pathDoublePerturbB_coeff_one hn j₁ j₂, pathDoublePerturbC_coeff_zero hn hj, hp1, hp0]
    rcases neg_one_pow_cases (n - 2) with hs | hs <;>
      · rw [hs, ← neg_div, div_eq_div_iff
          (pow_ne_zero 3 (mul_ne_zero (by norm_num) hn_ne)) (by positivity)]
        ring
  refine hO.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [hb1, hb2, pathDoubleBeta2_def]; ring

private lemma pathDoubleOptCenters_coords {n : ℕ} (hn_even : Even n) (hn_half : Odd (n / 2))
    (hn : 6 ≤ n) :
    let hn2 : 2 ≤ n := by omega
    (pathDoubleOptCenterLeft n hn2).1 + 1 < n / 2 ∧
      n / 2 < (pathDoubleOptCenterRight n hn2).1 + 1 ∧
      ((pathDoubleOptCenterLeft n hn2).1 : ℝ) + 1 = ((n : ℝ) + 2) / 4 ∧
      ((pathDoubleOptCenterRight n hn2).1 : ℝ) + 1 = (3 * (n : ℝ) + 2) / 4 := by
  intro hn2
  have hn_mod : ∃ k : ℕ, n = 4 * k + 2 := by
    rcases hn_even with ⟨m, hm⟩; rw [show n / 2 = m by omega] at hn_half
    rcases hn_half with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  rcases hn_mod with ⟨k, hk⟩
  have hp₁ : (pathDoubleOptCenterLeft n hn2).1 = k := by
    simp only [pathDoubleOptCenterLeft_val, hk]; omega
  have hp₂ : (pathDoubleOptCenterRight n hn2).1 = 3 * k + 1 := by
    simp only [pathDoubleOptCenterRight_val, hk]; omega
  refine ⟨by omega, by omega, by rw [hp₁, hk]; push_cast; ring, by rw [hp₂, hk]; push_cast; ring⟩

/-- Strict global maximization of the two-port second-order shift at `pathDoubleOptCenterLeft` and
`pathDoubleOptCenterRight` for even `n ≥ 6` with `n / 2` odd and `ε ≠ 0`. -/
theorem pathDoubleShift_quadratic_strictMax_even {n : ℕ}
    (hn_even : Even n) (hn_half : Odd (n / 2)) (hn : 6 ≤ n) {ε : ℝ} (hε : ε ≠ 0) :
    let hn2 : 2 ≤ n := by omega
    let p₁star : Fin n := pathDoubleOptCenterLeft n hn2
    let p₂star : Fin n := pathDoubleOptCenterRight n hn2
    (p₁star.1 + 1 < n / 2 ∧ n / 2 < p₂star.1 + 1) ∧
      pathDoubleBeta1 n * ε + pathDoubleBeta2 n p₁star p₂star * ε ^ 2 =
        (2 / (n : ℝ)) * ε - (((n : ℝ) ^ 2 - 4) / (12 * (n : ℝ) ^ 2)) * ε ^ 2 ∧
      ∀ j₁ j₂ : Fin n, j₁.1 < j₂.1 → (j₁, j₂) ≠ (p₁star, p₂star) →
        pathDoubleBeta1 n * ε + pathDoubleBeta2 n j₁ j₂ * ε ^ 2 <
          pathDoubleBeta1 n * ε + pathDoubleBeta2 n p₁star p₂star * ε ^ 2 := by
  intro hn2 p₁star p₂star
  obtain ⟨hlt1, hlt2, hp₁_real, hp₂_real⟩ := pathDoubleOptCenters_coords hn_even hn_half hn
  have hb2_opt : pathDoubleBeta2 n p₁star p₂star = -(((n : ℝ) ^ 2 - 4) / (12 * (n : ℝ) ^ 2)) := by
    rw [pathDoubleBeta2_def, hp₁_real, hp₂_real]; ring
  refine ⟨⟨hlt1, hlt2⟩, by rw [pathDoubleBeta1_def, hb2_opt]; ring, fun j₁ j₂ _ hne ↦ ?_⟩
  have hsum_pos : 0 < (((j₁.1 : ℝ) + 1) - ((n : ℝ) + 2) / 4) ^ 2 +
      (((j₂.1 : ℝ) + 1) - (3 * (n : ℝ) + 2) / 4) ^ 2 := by
    by_cases h1 : j₁ = p₁star
    · have h2 : j₂ ≠ p₂star := fun h2 ↦ hne (Prod.ext h1 h2)
      have hne2 : ((j₂.1 : ℝ) + 1) - (3 * (n : ℝ) + 2) / 4 ≠ 0 := fun h0 ↦
        h2 (Fin.ext (Nat.cast_injective (R := ℝ) (by linarith [hp₂_real])))
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hne2)
    · have hne1 : ((j₁.1 : ℝ) + 1) - ((n : ℝ) + 2) / 4 ≠ 0 := fun h0 ↦
        h1 (Fin.ext (Nat.cast_injective (R := ℝ) (by linarith [hp₁_real])))
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hne1) (sq_nonneg _)
  have hdiv : ((n : ℝ) ^ 2 - 4) / (12 * (n : ℝ) ^ 2) <
      ((n : ℝ) ^ 2 - 4 + 24 * ((((j₁.1 : ℝ) + 1) - ((n : ℝ) + 2) / 4) ^ 2 +
        (((j₂.1 : ℝ) + 1) - (3 * (n : ℝ) + 2) / 4) ^ 2)) / (12 * (n : ℝ) ^ 2) :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  have hb2_lt : pathDoubleBeta2 n j₁ j₂ < pathDoubleBeta2 n p₁star p₂star := by
    rw [pathDoubleBeta2_def, hb2_opt]; linarith
  nlinarith [sq_pos_of_ne_zero hε]

/-- Exact two-port perturbed Laplacian smallest-eigenvalue global maximization over all
`2`-element subsets `S : Finset (Fin n)` for even `n ≥ 6` with `n / 2` odd and nonzero `ε`
sufficiently close to `0`. -/
theorem eventually_minEigenvalue_pathGraph_pair_max {n : ℕ}
    (hn_even : Even n) (hn_half : Odd (n / 2)) (hn : 6 ≤ n) :
    let hn2 : 2 ≤ n := by omega
    let p₁star : Fin n := pathDoubleOptCenterLeft n hn2
    let p₂star : Fin n := pathDoubleOptCenterRight n hn2
    let _ : Nonempty (Fin n) := ⟨p₁star⟩
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      (∀ S : Finset (Fin n), S.card = 2 → S ≠ {p₁star, p₂star} →
        (isHermitian_perturbedLaplacian (pathGraph n) ε S).minEigenvalue <
          (isHermitian_perturbedLaplacian (pathGraph n) ε {p₁star, p₂star}).minEigenvalue) ∧
      IsMPLSEOptimal (pathGraph n) ε 2 {p₁star, p₂star} := by
  intro hn2 p₁star p₂star _
  obtain ⟨⟨hp₁_lt, hp₂_gt⟩, _, hmax⟩ :=
    pathDoubleShift_quadratic_strictMax_even hn_even hn_half hn one_ne_zero
  have hp_lt : p₁star.1 < p₂star.1 := by omega
  have hO_pair : ∀ {i₁ i₂ : Fin n} (hi : i₁.1 < i₂.1),
      (fun ε ↦ (isHermitian_perturbedLaplacian (pathGraph n) ε {i₁, i₂}).minEigenvalue -
        (pathDoubleBeta1 n * ε + pathDoubleBeta2 n i₁ i₂ * ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3) :=
    fun hi ↦ (isBigO_minEigenvalue_perturbedLaplacian_pathGraph_pair hn2 hi).congr'
      (Eventually.of_forall fun ε ↦ by
        dsimp only; rw [pathDoubleBeta1_def, pathDoubleBeta2_def]; ring) EventuallyEq.rfl
  have hpw : ∀ p : Fin n × Fin n, ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      p.1.1 < p.2.1 → p ≠ (p₁star, p₂star) →
        (isHermitian_perturbedLaplacian (pathGraph n) ε {p.1, p.2}).minEigenvalue <
          (isHermitian_perturbedLaplacian (pathGraph n) ε {p₁star, p₂star}).minEigenvalue := by
    rintro ⟨j₁, j₂⟩
    by_cases hj : j₁.1 < j₂.1
    · by_cases hne : (j₁, j₂) = (p₁star, p₂star)
      · exact Eventually.of_forall fun _ _ h ↦ absurd hne h
      · have hlt := hmax j₁ j₂ hj hne; simp only [mul_one, one_pow] at hlt
        exact (eventually_lt_of_quadratic_lt (hO_pair hj) (hO_pair hp_lt) (by linarith)).mono
          fun _ h _ _ ↦ h
    · exact Eventually.of_forall fun _ h _ ↦ absurd h hj
  filter_upwards [eventually_all.mpr hpw] with ε hε
  have hstrict : ∀ S : Finset (Fin n), S.card = 2 → S ≠ {p₁star, p₂star} →
      (isHermitian_perturbedLaplacian (pathGraph n) ε S).minEigenvalue <
        (isHermitian_perturbedLaplacian (pathGraph n) ε {p₁star, p₂star}).minEigenvalue := by
    intro S hS hSne; obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hS
    rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
    · exact hε (u, v) hlt fun hp ↦ hSne (by cases hp; rfl)
    · exact absurd (Fin.ext heq) huv
    · rw [Finset.pair_comm]
      exact hε (v, u) hgt fun hp ↦ hSne (by cases hp; exact Finset.pair_comm _ _)
  rw [isMPLSEOptimal_def]
  refine ⟨hstrict, Finset.card_pair (fun h ↦ Nat.ne_of_lt hp_lt (congrArg Fin.val h)),
    fun S' hS' ↦ ?_⟩
  by_cases heq : S' = {p₁star, p₂star}
  · subst heq; exact le_rfl
  · exact (hstrict S' hS' heq).le

/-- Left-port contribution to `pathDoubleBeta2`. -/
noncomputable def pathDoubleBeta2Left (n : ℕ) (j₁ : Fin n) : ℝ :=
  -(((n : ℝ) ^ 2 - 4) / (24 * (n : ℝ) ^ 2) +
    2 * (((j₁.1 : ℝ) + 1) - ((n : ℝ) + 2) / 4) ^ 2 / (n : ℝ) ^ 2)

/-- Definitional unfolding of `pathDoubleBeta2Left`. -/
theorem pathDoubleBeta2Left_def (n : ℕ) (j₁ : Fin n) :
    pathDoubleBeta2Left n j₁ = -(((n : ℝ) ^ 2 - 4) / (24 * (n : ℝ) ^ 2) +
      2 * (((j₁.1 : ℝ) + 1) - ((n : ℝ) + 2) / 4) ^ 2 / (n : ℝ) ^ 2) := by rfl

/-- Right-port contribution to `pathDoubleBeta2`. -/
noncomputable def pathDoubleBeta2Right (n : ℕ) (j₂ : Fin n) : ℝ :=
  -(((n : ℝ) ^ 2 - 4) / (24 * (n : ℝ) ^ 2) +
    2 * (((j₂.1 : ℝ) + 1) - (3 * (n : ℝ) + 2) / 4) ^ 2 / (n : ℝ) ^ 2)

/-- Definitional unfolding of `pathDoubleBeta2Right`. -/
theorem pathDoubleBeta2Right_def (n : ℕ) (j₂ : Fin n) :
    pathDoubleBeta2Right n j₂ = -(((n : ℝ) ^ 2 - 4) / (24 * (n : ℝ) ^ 2) +
      2 * (((j₂.1 : ℝ) + 1) - (3 * (n : ℝ) + 2) / 4) ^ 2 / (n : ℝ) ^ 2) := by rfl

/-- Additive separability of `pathDoubleBeta2` into left-port and right-port terms. -/
theorem pathDoubleBeta2_eq_add (n : ℕ) (j₁ j₂ : Fin n) :
    pathDoubleBeta2 n j₁ j₂ = pathDoubleBeta2Left n j₁ + pathDoubleBeta2Right n j₂ := by
  rw [pathDoubleBeta2_def, pathDoubleBeta2Left_def, pathDoubleBeta2Right_def]; ring

/-- Independent left-port maximization of `pathDoubleBeta2 n j₁ j₂` at `pathDoubleOptCenterLeft`
for any fixed right port `j₂`. -/
theorem pathDoubleBeta2_left_independent_max {n : ℕ}
    (hn_even : Even n) (hn_half : Odd (n / 2)) (hn : 6 ≤ n)
    (j₂ : Fin n) {j₁ : Fin n} (hj₁ : j₁ ≠ pathDoubleOptCenterLeft n (by omega)) :
    pathDoubleBeta2 n j₁ j₂ < pathDoubleBeta2 n (pathDoubleOptCenterLeft n (by omega)) j₂ := by
  obtain ⟨_, _, hp₁_real, _⟩ := pathDoubleOptCenters_coords hn_even hn_half hn
  have hne : ((j₁.1 : ℝ) + 1) - ((n : ℝ) + 2) / 4 ≠ 0 := fun h ↦
    hj₁ (Fin.ext (Nat.cast_injective (R := ℝ) (by linarith [hp₁_real])))
  have hpos : 0 < 2 * (((j₁.1 : ℝ) + 1) - ((n : ℝ) + 2) / 4) ^ 2 / (n : ℝ) ^ 2 :=
    div_pos (mul_pos zero_lt_two (sq_pos_of_ne_zero hne)) (by positivity)
  have h0 : 2 * (((n : ℝ) + 2) / 4 - ((n : ℝ) + 2) / 4) ^ 2 / (n : ℝ) ^ 2 = 0 := by ring
  rw [pathDoubleBeta2_eq_add, pathDoubleBeta2_eq_add, add_lt_add_iff_right,
    pathDoubleBeta2Left_def, pathDoubleBeta2Left_def, hp₁_real, h0]; linarith

/-- Independent right-port maximization of `pathDoubleBeta2 n j₁ j₂` at `pathDoubleOptCenterRight`
for any fixed left port `j₁`. -/
theorem pathDoubleBeta2_right_independent_max {n : ℕ}
    (hn_even : Even n) (hn_half : Odd (n / 2)) (hn : 6 ≤ n)
    (j₁ : Fin n) {j₂ : Fin n} (hj₂ : j₂ ≠ pathDoubleOptCenterRight n (by omega)) :
    pathDoubleBeta2 n j₁ j₂ < pathDoubleBeta2 n j₁ (pathDoubleOptCenterRight n (by omega)) := by
  obtain ⟨_, _, _, hp₂_real⟩ := pathDoubleOptCenters_coords hn_even hn_half hn
  have hne : ((j₂.1 : ℝ) + 1) - (3 * (n : ℝ) + 2) / 4 ≠ 0 := fun h ↦
    hj₂ (Fin.ext (Nat.cast_injective (R := ℝ) (by linarith [hp₂_real])))
  have hpos : 0 < 2 * (((j₂.1 : ℝ) + 1) - (3 * (n : ℝ) + 2) / 4) ^ 2 / (n : ℝ) ^ 2 :=
    div_pos (mul_pos zero_lt_two (sq_pos_of_ne_zero hne)) (by positivity)
  have h0 : 2 * ((3 * (n : ℝ) + 2) / 4 - (3 * (n : ℝ) + 2) / 4) ^ 2 / (n : ℝ) ^ 2 = 0 := by ring
  rw [pathDoubleBeta2_eq_add, pathDoubleBeta2_eq_add, add_lt_add_iff_left,
    pathDoubleBeta2Right_def, pathDoubleBeta2Right_def, hp₂_real, h0]; linarith

end Papers.arxiv_2406_05512
