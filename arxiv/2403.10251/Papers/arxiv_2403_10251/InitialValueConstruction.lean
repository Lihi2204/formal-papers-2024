module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akinori Nishino, Naomichi Hatano, "Exact
   time-evolving scattering states in open quantum-dot systems with an interaction: Discovery of
   time-evolving resonant states", arXiv:2403.10251 (v1), https://arxiv.org/abs/2403.10251, DOI:
   https://doi.org/10.1088/1751-8121/ad4d31. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10251.DoubleQuantumDot
public import Papers.arxiv_2403_10251.Wavefunctions
public import Papers.arxiv_2403_10251.SchrodingerEq
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# General Initial-Value ODE Reductions and Flow-Chart Constructions

ODE/PDE reductions, variation-of-parameters general solutions, and causal flow-chart constructions
for time-evolving one- and two-electron states in an open double quantum-dot (DQD) system.

## Source correspondence

- `t-dep-DQD_20240223_arXiv.tex` (`arXiv:2403.10251v1`):
  - One-electron second-order ODE and inhomogeneous source: lines 565–587
    (`oneElectronInhomogeneousG`,
    `oneElectron_rotatingFrame_secondOrder_ode`).
  - Variation-of-parameters general solutions: lines 611–635
    (`rotatingFrameGeneralSol`, `rotatingFrameGeneralSol_ode`, `rotatingFrameGeneralSolEP`,
    `rotatingFrameGeneralSolEP_ode`).
  - Flow-Chart 1 construction: lines 636–667
    (`oneElectronFlowChartWavefunction`, `oneElectronFlowChartWavefunction_initial`,
    `oneElectronFlowChartWavefunction_isSol`).
  - Two-electron characteristic ODEs and general solution: lines 1008–1085
    (`twoElectron_characteristic_leadDot_ode`, `twoElectron_characteristic_secondOrder_leadDot_ode`,
    `characteristicLeadDotGeneralSol`, `characteristicLeadDotGeneralSol_ode`).
  - Two-electron double-occupancy integral solution and
    Flow-Chart 2: lines 1106–1181
    (`twoElectron_doubleOcc_integral_eq`).

## Formalization Notes

None. Finite reference lower limits $t_0, z_0 \in \mathbb{R}$ are used in variation-of-parameters
integrals (absorbing any shift into homogeneous constants), with $\eta \neq 0$ vs. $\eta = 0$
stated explicitly.
-/

public section

namespace Papers.arxiv_2403_10251

private lemma one_div_I_eq_neg_I : (1 / Complex.I : ℂ) = -Complex.I := by
  rw [one_div, Complex.inv_I]

private lemma deltaEps_eq (dqd : DoubleQuantumDot) (α : Fin 2) :
    dqd.deltaEps α = dqd.epsD α - dqd.epsD (otherDot α) := rfl

private lemma lambdaZero_eq (dqd : DoubleQuantumDot) (α : Fin 2) :
    dqd.lambdaZero α = (1 / 2 : ℂ) * (Complex.I * dqd.deltaEps α + dqd.deltaGamma α) := rfl

private lemma hasDerivAt_cexp_mul_ofReal (c : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (c * τ)) (c * Complex.exp (c * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id (t : ℂ)).const_mul c |>.congr_deriv (mul_one c)).cexp
    |>.comp_ofReal

private lemma hasDerivAt_ofReal_complex (t : ℝ) : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 t := by
  simpa using (hasDerivAt_id (t : ℂ)).comp_ofReal

private lemma rotCoeff_eq (dqd : DoubleQuantumDot) (α : Fin 2) :
    Complex.I * ((dqd.deltaEps α : ℂ) - Complex.I * dqd.deltaGamma α) =
      Complex.I * dqd.deltaEps α + dqd.deltaGamma α := by ring_nf; simp [Complex.I_sq]

private lemma sum_star_v_mul_sum_v (dqd : DoubleQuantumDot) (e : Fin 2 → ℂ) (α : Fin 2) :
    (∑ m : Fin 2, star (dqd.v m α) * (∑ β : Fin 2, dqd.v m β * e β)) =
      2 * dqd.gamma α α * e α + 2 * dqd.gamma α (otherDot α) * e (otherDot α) := by
  have hg : ∀ β γ, dqd.gamma β γ = (1 / 2 : ℂ) * ∑ m, star (dqd.v m β) * dqd.v m γ := fun _ _ ↦ rfl
  simp only [hg, sum_fin2]; fin_cases α <;> simp <;> ring

private lemma hasDerivAt_chiral_pair {F : ℝ → ℂ} {d : ℂ} {x t : ℝ} (hF : HasDerivAt F d (x - t)) :
    ∃ gx gt : ℂ, HasDerivAt (fun y : ℝ ↦ F (y - t)) gx x ∧
      HasDerivAt (fun τ : ℝ ↦ F (x - τ)) gt t ∧ Complex.I * gt = (1 / Complex.I) * gx := by
  refine ⟨d, -d, ?_, ?_, by rw [one_div_I_eq_neg_I]; ring⟩
  · convert hF.scomp x ((hasDerivAt_id x).sub_const t) using 1 <;> [rfl; exact (one_smul ℝ d).symm]
  · convert hF.scomp t ((hasDerivAt_id t).const_sub x) using 1 <;>
      [rfl; exact (neg_one_smul ℝ d).symm]

private lemma heavisideHalf_add_eq_of_mul_pos {x a : ℝ} (hx0 : x ≠ 0) (hxa : 0 < x * (x + a)) :
    heavisideHalf (x + a) = heavisideHalf x := by
  have hxa0 : x + a ≠ 0 := fun h ↦ by simp [h] at hxa
  rcases lt_or_gt_of_ne hx0 with hx | hx
  · have hn : x + a < 0 := by
      by_contra h; linarith [mul_neg_of_neg_of_pos hx (lt_of_le_of_ne (not_lt.mp h) hxa0.symm)]
    rw [heavisideHalf_neg hn, heavisideHalf_neg hx]
  · have hp : 0 < x + a := by
      by_contra h; linarith [mul_neg_of_pos_of_neg hx (lt_of_le_of_ne (not_lt.mp h) hxa0)]
    rw [heavisideHalf_pos hp, heavisideHalf_pos hx]

/-- Inhomogeneous boundary source term driving the decoupled second-order rotating-frame
differential equation on dot $\alpha$. -/
noncomputable def DoubleQuantumDot.oneElectronInhomogeneousG
    (dqd : DoubleQuantumDot) (gMinus dgMinus : Fin 2 → ℂ) (α : Fin 2) (t : ℝ) : ℂ :=
  -∑ m : Fin 2, Complex.exp (Complex.I * ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * t) *
    (star (dqd.v m α) * (Complex.I * dgMinus m - (dqd.epsD (otherDot α) : ℂ) * gMinus m +
        Complex.I * dqd.gamma (otherDot α) (otherDot α) * gMinus m) +
      star (dqd.v m (otherDot α)) * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
        gMinus m)

/-- Defining formula for `DoubleQuantumDot.oneElectronInhomogeneousG`. -/
theorem DoubleQuantumDot.oneElectronInhomogeneousG_def
    (dqd : DoubleQuantumDot) (gMinus dgMinus : Fin 2 → ℂ) (α : Fin 2) (t : ℝ) :
    dqd.oneElectronInhomogeneousG gMinus dgMinus α t =
      -∑ m : Fin 2, Complex.exp (Complex.I * ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * t) *
        (star (dqd.v m α) * (Complex.I * dgMinus m - (dqd.epsD (otherDot α) : ℂ) * gMinus m +
            Complex.I * dqd.gamma (otherDot α) (otherDot α) * gMinus m) +
          star (dqd.v m (otherDot α)) * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            gMinus m) := by unfold DoubleQuantumDot.oneElectronInhomogeneousG; rfl

/-- The inhomogeneous rotating-frame source vanishes at zero boundary data. -/
@[simp] theorem DoubleQuantumDot.oneElectronInhomogeneousG_zero
    (dqd : DoubleQuantumDot) (α : Fin 2) (t : ℝ) :
    dqd.oneElectronInhomogeneousG 0 0 α t = 0 := by
  simp [DoubleQuantumDot.oneElectronInhomogeneousG_def]

private lemma coupled_rotatingFrame_secondOrder_ode
    {dqd : DoubleQuantumDot} {u h : Fin 2 → ℝ → ℂ} {dh : Fin 2 → ℂ} {s : ℝ}
    (hu : ∀ β : Fin 2, ∀ᶠ σ in nhds s, ∃ du : ℂ, HasDerivAt (u β) du σ ∧
      Complex.I * du = ((dqd.epsD β : ℂ) - Complex.I * dqd.gamma β β) * u β σ +
        (dqd.vPrimeDot β - Complex.I * dqd.gamma β (otherDot β)) * u (otherDot β) σ +
        ∑ m : Fin 2, star (dqd.v m β) * h m σ)
    (hdh : ∀ m : Fin 2, HasDerivAt (h m) (dh m) s) (α : Fin 2) :
    let uTilde : ℝ → ℂ := fun σ ↦
      Complex.exp (Complex.I * ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * σ) * u α σ
    ∃ duTilde d2uTilde : ℂ, (∀ᶠ σ in nhds s, DifferentiableAt ℝ uTilde σ) ∧
      HasDerivAt uTilde duTilde s ∧ HasDerivAt (deriv uTilde) d2uTilde s ∧
      d2uTilde - Complex.I * ((dqd.deltaEps α : ℂ) - Complex.I * dqd.deltaGamma α) * duTilde +
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          (dqd.vPrimeDot (otherDot α) - Complex.I * dqd.gamma (otherDot α) α) * uTilde s =
        dqd.oneElectronInhomogeneousG (fun m ↦ h m s) dh α s := by
  intro uTilde
  let ω : Fin 2 → ℂ := fun β ↦ (dqd.epsD β : ℂ) - Complex.I * dqd.gamma β β
  let V : Fin 2 → ℂ := fun β ↦ dqd.vPrimeDot β - Complex.I * dqd.gamma β (otherDot β)
  let μ : Fin 2 → ℂ := fun β ↦ Complex.I * ((dqd.deltaEps β : ℂ) - Complex.I * dqd.deltaGamma β)
  let w : Fin 2 → ℝ → ℂ := fun β σ ↦ Complex.exp (Complex.I * ω β * σ) * u β σ
  let rhs : Fin 2 → ℝ → ℂ := fun β σ ↦ -Complex.I *
    (V β * (Complex.exp (μ β * σ) * w (otherDot β) σ) +
      (star (dqd.v 0 β) * (Complex.exp (Complex.I * ω β * σ) * h 0 σ) +
        star (dqd.v 1 β) * (Complex.exp (Complex.I * ω β * σ) * h 1 σ)))
  have hω_sub : ∀ β : Fin 2, Complex.I * ω β - Complex.I * ω (otherDot β) = μ β := fun β ↦ by
    dsimp only [ω, μ]; rw [deltaEps_eq, Complex.ofReal_sub, dqd.coe_deltaGamma β]; ring
  have hw_deriv : ∀ β : Fin 2, ∀ᶠ σ in nhds s, HasDerivAt (w β) (rhs β σ) σ := fun β ↦
    (hu β).mono fun σ ⟨du, hdu, hode⟩ ↦ by
      have hexp_split : Complex.exp (μ β * σ) *
            (Complex.exp (Complex.I * ω (otherDot β) * σ) * u (otherDot β) σ) =
          Complex.exp (Complex.I * ω β * σ) * u (otherDot β) σ := by
        rw [← mul_assoc, ← Complex.exp_add, ← hω_sub β]; congr 2; ring
      convert (hasDerivAt_cexp_mul_ofReal (Complex.I * ω β) σ).mul hdu using 1
      dsimp only [rhs, w]
      rw [show du = -Complex.I * (Complex.I * du) by ring_nf; simp [Complex.I_sq], hode, hexp_split]
      dsimp only [ω, V]; simp only [sum_fin2]; ring
  have hrhs_deriv :=
    ((((hasDerivAt_cexp_mul_ofReal (μ α) s).mul (hw_deriv (otherDot α)).self_of_nhds).const_mul
        (V α)).add
      ((((hasDerivAt_cexp_mul_ofReal (Complex.I * ω α) s).mul (hdh 0)).const_mul
          (star (dqd.v 0 α))).add
        (((hasDerivAt_cexp_mul_ofReal (Complex.I * ω α) s).mul (hdh 1)).const_mul
          (star (dqd.v 1 α))))).const_mul (-Complex.I)
  refine ⟨rhs α s, _, (hw_deriv α).mono fun _ hσ ↦ hσ.differentiableAt, (hw_deriv α).self_of_nhds,
    hrhs_deriv.congr_of_eventuallyEq ((hw_deriv α).mono fun _ hσ ↦ hσ.deriv), ?_⟩
  have hμ_other : μ (otherDot α) = -μ α := by
    dsimp only [μ]; rw [DoubleQuantumDot.deltaEps_otherDot, DoubleQuantumDot.deltaGamma_otherDot]
    push_cast; ring
  have hexp_cancel :
      Complex.exp (μ α * s) * (Complex.exp (μ (otherDot α) * s) * w α s) = w α s := by
    rw [← mul_assoc, ← Complex.exp_add, hμ_other,
      show μ α * (s : ℂ) + -μ α * (s : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
  have hexp_ω : ∀ m : Fin 2,
      Complex.exp (μ α * s) * (Complex.exp (Complex.I * ω (otherDot α) * s) * h m s) =
        Complex.exp (Complex.I * ω α * s) * h m s := fun m ↦ by
    rw [← mul_assoc, ← Complex.exp_add, ← hω_sub α]; congr 2; ring
  have hrhs_mul : Complex.exp (μ α * s) * rhs (otherDot α) s = -Complex.I *
      (V (otherDot α) * w α s + star (dqd.v 0 (otherDot α)) * (Complex.exp (Complex.I * ω α * s) *
        h 0 s) + star (dqd.v 1 (otherDot α)) * (Complex.exp (Complex.I * ω α * s) * h 1 s)) := by
    dsimp only [rhs]; rw [otherDot_otherDot]
    linear_combination -Complex.I * V (otherDot α) * hexp_cancel -
      Complex.I * star (dqd.v 0 (otherDot α)) * hexp_ω 0 -
      Complex.I * star (dqd.v 1 (otherDot α)) * hexp_ω 1
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by rw [show 4 = 2 + 2 from rfl, pow_add, Complex.I_sq]; ring
  change -Complex.I * (V α * (μ α * Complex.exp (μ α * s) * w (otherDot α) s +
      Complex.exp (μ α * s) * rhs (otherDot α) s) + _) - μ α * rhs α s + _ = _
  rw [hrhs_mul, DoubleQuantumDot.oneElectronInhomogeneousG_def, sum_fin2]
  dsimp only [rhs]; rw [← hω_sub α]
  dsimp only [uTilde, w, ω, V]; ring_nf; simp only [otherDot_otherDot, Complex.I_sq, hI3, hI4]; ring

/-- Decoupled second-order differential equation at $t > 0$ for the rotating-frame quantum-dot
amplitude $\tilde{e}_\alpha(\tau)$ of a one-electron Schrödinger solution whose incoming boundary
trace $g_m(0-, \tau)$ near $t$ is differentiable at $t$. -/
theorem oneElectron_rotatingFrame_secondOrder_ode
    {dqd : DoubleQuantumDot} {ψ : OneElectronWavefunction} {t : ℝ}
    {gMinus : Fin 2 → ℝ → ℂ} {dgMinus : Fin 2 → ℂ}
    (hsol : IsOneElectronSchrodingerSol dqd ψ) (ht : 0 < t)
    (hgMinus : ∀ m : Fin 2, ∀ᶠ τ in nhds t,
      Filter.Tendsto (fun x : ℝ ↦ ψ.lead m x τ) (nhdsWithin 0 (Set.Iio 0)) (nhds (gMinus m τ)))
    (hdgMinus : ∀ m : Fin 2, HasDerivAt (gMinus m) (dgMinus m) t) (α : Fin 2) :
    let eTilde : ℝ → ℂ := fun τ ↦
      Complex.exp (Complex.I * ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * τ) * ψ.dot α τ
    ∃ deTilde d2eTilde : ℂ, (∀ᶠ τ in nhds t, DifferentiableAt ℝ eTilde τ) ∧
      HasDerivAt eTilde deTilde t ∧ HasDerivAt (deriv eTilde) d2eTilde t ∧
      d2eTilde - Complex.I * ((dqd.deltaEps α : ℂ) - Complex.I * dqd.deltaGamma α) * deTilde +
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          (dqd.vPrimeDot (otherDot α) - Complex.I * dqd.gamma (otherDot α) α) * eTilde t =
        dqd.oneElectronInhomogeneousG (fun m ↦ gMinus m t) dgMinus α t := by
  have hall := Filter.Eventually.and (isOpen_Ioi.mem_nhds ht) (Filter.eventually_all.mpr hgMinus)
  exact coupled_rotatingFrame_secondOrder_ode
    (fun β ↦ hall.mono fun τ ⟨hτ, hgτ⟩ ↦ oneElectron_reduced_dot_ode hsol hτ hgτ β) hdgMinus α

/-- Variation-of-parameters general solution of the second-order rotating-frame differential
equation in the non-degenerate regime $\eta \neq 0$. -/
noncomputable def DoubleQuantumDot.rotatingFrameGeneralSol
    (dqd : DoubleQuantumDot) (C : BranchSign → ℂ) (G : ℝ → ℂ) (α : Fin 2) (t₀ t : ℝ) : ℂ :=
  (∑ s : BranchSign, C s * Complex.exp (dqd.lambda α s * t)) +
    ∑ s : BranchSign, (1 / (dqd.lambda α s - dqd.lambda α s.flip)) *
      ∫ τ in t₀..t, Complex.exp (dqd.lambda α s * ((t : ℂ) - τ)) * G τ

/-- Defining formula for `DoubleQuantumDot.rotatingFrameGeneralSol`. -/
theorem DoubleQuantumDot.rotatingFrameGeneralSol_def
    (dqd : DoubleQuantumDot) (C : BranchSign → ℂ) (G : ℝ → ℂ) (α : Fin 2) (t₀ t : ℝ) :
    dqd.rotatingFrameGeneralSol C G α t₀ t =
      (∑ s : BranchSign, C s * Complex.exp (dqd.lambda α s * t)) +
        ∑ s : BranchSign, (1 / (dqd.lambda α s - dqd.lambda α s.flip)) *
          ∫ τ in t₀..t, Complex.exp (dqd.lambda α s * ((t : ℂ) - τ)) * G τ := by
  unfold DoubleQuantumDot.rotatingFrameGeneralSol; rfl

/-- Value of `DoubleQuantumDot.rotatingFrameGeneralSol` at the reference point $t = t_0$. -/
@[simp] theorem DoubleQuantumDot.rotatingFrameGeneralSol_self
    (dqd : DoubleQuantumDot) (C : BranchSign → ℂ) (G : ℝ → ℂ) (α : Fin 2) (t₀ : ℝ) :
    dqd.rotatingFrameGeneralSol C G α t₀ t₀ =
      ∑ s : BranchSign, C s * Complex.exp (dqd.lambda α s * t₀) := by
  simp [DoubleQuantumDot.rotatingFrameGeneralSol_def]

/-- For $\eta \neq 0$ and continuous source $G$, `dqd.rotatingFrameGeneralSol C G α t₀` is
everywhere twice differentiable and solves the inhomogeneous second-order rotating-frame ODE. -/
theorem DoubleQuantumDot.rotatingFrameGeneralSol_ode
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (C : BranchSign → ℂ)
    {G : ℝ → ℂ} (hG : Continuous G) (α : Fin 2) (t₀ t : ℝ) :
    let f : ℝ → ℂ := dqd.rotatingFrameGeneralSol C G α t₀
    ∃ f' f'' : ℂ, Differentiable ℝ f ∧ HasDerivAt f f' t ∧ HasDerivAt (deriv f) f'' t ∧
      f'' - Complex.I * ((dqd.deltaEps α : ℂ) - Complex.I * dqd.deltaGamma α) * f' +
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          (dqd.vPrimeDot (otherDot α) - Complex.I * dqd.gamma (otherDot α) α) * f t = G t := by
  intro f
  let u_br : BranchSign → ℝ → ℂ := fun s τ ↦
    Complex.exp (dqd.lambda α s * τ) * ∫ u in t₀..τ, Complex.exp (-dqd.lambda α s * u) * G u
  let w : BranchSign → ℂ := fun s ↦ 1 / (dqd.lambda α s - dqd.lambda α s.flip)
  let term : BranchSign → ℝ → ℂ := fun s τ ↦
    C s * Complex.exp (dqd.lambda α s * τ) + w s * u_br s τ
  have hf_eq : f = fun τ : ℝ ↦ term .pos τ + term .neg τ := by
    ext τ
    simp only [f, DoubleQuantumDot.rotatingFrameGeneralSol_def, sum_branchSign, term, w, u_br]
    have hint : ∀ s : BranchSign,
        (∫ u in t₀..τ, Complex.exp (dqd.lambda α s * ((τ : ℂ) - u)) * G u) =
          Complex.exp (dqd.lambda α s * τ) *
            ∫ u in t₀..τ, Complex.exp (-dqd.lambda α s * u) * G u := fun s ↦ by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
    rw [hint .pos, hint .neg]; ring
  have hterm_deriv : ∀ (s : BranchSign) (τ : ℝ),
      HasDerivAt (term s) (dqd.lambda α s * term s τ + w s * G τ) τ := fun s τ ↦ by
    have hcont : Continuous (fun u : ℝ ↦ Complex.exp (-dqd.lambda α s * u) * G u) := by fun_prop
    have hu : HasDerivAt (u_br s) (dqd.lambda α s * u_br s τ + G τ) τ := by
      convert (hasDerivAt_cexp_mul_ofReal (dqd.lambda α s) τ).mul
        (hcont.integral_hasStrictDerivAt t₀ τ).hasDerivAt using 1
      have hc : Complex.exp (dqd.lambda α s * τ) * (Complex.exp (-dqd.lambda α s * τ) * G τ) =
          G τ := by
        rw [← mul_assoc, ← Complex.exp_add,
          show dqd.lambda α s * (τ : ℂ) + -dqd.lambda α s * (τ : ℂ) = 0 by ring,
          Complex.exp_zero, one_mul]
      dsimp only [u_br]; rw [hc]; ring
    convert ((hasDerivAt_cexp_mul_ofReal (dqd.lambda α s) τ).const_mul (C s)).add
      (hu.const_mul (w s)) using 1
    dsimp only [term]; ring
  have hw_sum : w .pos + w .neg = 0 := by
    simp only [w, dqd.lambda_sub_flip, DoubleQuantumDot.etaSigned_pos,
      DoubleQuantumDot.etaSigned_neg]; ring
  have hw_lam : w .pos * dqd.lambda α .pos + w .neg * dqd.lambda α .neg = 1 := by
    simp only [w, dqd.lambda_sub_flip, DoubleQuantumDot.etaSigned_pos,
      DoubleQuantumDot.etaSigned_neg]
    linear_combination (1 / dqd.eta) * (by simpa using dqd.lambda_sub_flip α .pos :
      dqd.lambda α .pos - dqd.lambda α .neg = dqd.eta) + one_div_mul_cancel hη
  let g' : ℝ → ℂ := fun τ ↦ dqd.lambda α .pos * term .pos τ + dqd.lambda α .neg * term .neg τ
  have hf_deriv : ∀ τ : ℝ, HasDerivAt f (g' τ) τ := fun τ ↦ by
    rw [hf_eq]; convert (hterm_deriv .pos τ).add (hterm_deriv .neg τ) using 1
    dsimp only [g']; linear_combination -G τ * hw_sum
  have hg'_deriv := ((hterm_deriv .pos t).const_mul (dqd.lambda α .pos)).add
    ((hterm_deriv .neg t).const_mul (dqd.lambda α .neg))
  refine ⟨g' t, _, fun τ ↦ (hf_deriv τ).differentiableAt, hf_deriv t,
    by rw [show deriv f = g' from funext fun τ ↦ (hf_deriv τ).deriv]; exact hg'_deriv, ?_⟩
  rw [congr_fun hf_eq t, rotCoeff_eq]; dsimp only [g']
  linear_combination term .pos t * dqd.lambda_char_eq α .pos +
    term .neg t * dqd.lambda_char_eq α .neg + G t * hw_lam

/-- Exceptional-point ($\eta = 0$) variation-of-parameters general solution of the second-order
rotating-frame differential equation with merged double root $\lambda_\alpha^0$. -/
noncomputable def DoubleQuantumDot.rotatingFrameGeneralSolEP
    (dqd : DoubleQuantumDot) (D₀ D₁ : ℂ) (G : ℝ → ℂ) (α : Fin 2) (t₀ t : ℝ) : ℂ :=
  (D₀ + t * D₁) * Complex.exp (dqd.lambdaZero α * t) +
    ∫ τ in t₀..t, ((t : ℂ) - τ) * Complex.exp (dqd.lambdaZero α * ((t : ℂ) - τ)) * G τ

/-- Defining formula for `DoubleQuantumDot.rotatingFrameGeneralSolEP`. -/
theorem DoubleQuantumDot.rotatingFrameGeneralSolEP_def
    (dqd : DoubleQuantumDot) (D₀ D₁ : ℂ) (G : ℝ → ℂ) (α : Fin 2) (t₀ t : ℝ) :
    dqd.rotatingFrameGeneralSolEP D₀ D₁ G α t₀ t =
      (D₀ + t * D₁) * Complex.exp (dqd.lambdaZero α * t) +
        ∫ τ in t₀..t, ((t : ℂ) - τ) * Complex.exp (dqd.lambdaZero α * ((t : ℂ) - τ)) * G τ := by
  unfold DoubleQuantumDot.rotatingFrameGeneralSolEP; rfl

/-- Value of `DoubleQuantumDot.rotatingFrameGeneralSolEP` at the reference point $t = t_0$. -/
@[simp] theorem DoubleQuantumDot.rotatingFrameGeneralSolEP_self
    (dqd : DoubleQuantumDot) (D₀ D₁ : ℂ) (G : ℝ → ℂ) (α : Fin 2) (t₀ : ℝ) :
    dqd.rotatingFrameGeneralSolEP D₀ D₁ G α t₀ t₀ =
      (D₀ + t₀ * D₁) * Complex.exp (dqd.lambdaZero α * t₀) := by
  simp [DoubleQuantumDot.rotatingFrameGeneralSolEP_def]

/-- At an exceptional point $\eta = 0$, for any continuous source $G$,
`dqd.rotatingFrameGeneralSolEP D₀ D₁ G α t₀` is everywhere twice differentiable and solves the
inhomogeneous second-order rotating-frame ODE. -/
theorem DoubleQuantumDot.rotatingFrameGeneralSolEP_ode
    (dqd : DoubleQuantumDot) (hη : dqd.eta = 0) (D₀ D₁ : ℂ)
    {G : ℝ → ℂ} (hG : Continuous G) (α : Fin 2) (t₀ t : ℝ) :
    let f : ℝ → ℂ := dqd.rotatingFrameGeneralSolEP D₀ D₁ G α t₀
    ∃ f' f'' : ℂ, Differentiable ℝ f ∧ HasDerivAt f f' t ∧ HasDerivAt (deriv f) f'' t ∧
      f'' - Complex.I * ((dqd.deltaEps α : ℂ) - Complex.I * dqd.deltaGamma α) * f' +
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          (dqd.vPrimeDot (otherDot α) - Complex.I * dqd.gamma (otherDot α) α) * f t = G t := by
  intro f
  let lam₀ : ℂ := dqd.lambdaZero α
  let h₀ : ℝ → ℂ := fun u ↦ Complex.exp (-lam₀ * u) * G u
  let h₁ : ℝ → ℂ := fun u ↦ (u : ℂ) * Complex.exp (-lam₀ * u) * G u
  have hh₀ : Continuous h₀ := by fun_prop
  have hh₁ : Continuous h₁ := by fun_prop
  let J₀ : ℝ → ℂ := fun τ ↦ ∫ u in t₀..τ, h₀ u
  let J₁ : ℝ → ℂ := fun τ ↦ ∫ u in t₀..τ, h₁ u
  let A : ℝ → ℂ := fun τ ↦ (D₀ - J₁ τ) + (τ : ℂ) * (D₁ + J₀ τ)
  have hf_eq : ∀ τ : ℝ, f τ = A τ * Complex.exp (lam₀ * τ) := fun τ ↦ by
    simp only [f, DoubleQuantumDot.rotatingFrameGeneralSolEP_def, A, J₀, J₁]
    have hsplit : (fun u : ℝ ↦ ((τ : ℂ) - u) * Complex.exp (lam₀ * ((τ : ℂ) - u)) * G u) =
        fun u : ℝ ↦ (τ : ℂ) * Complex.exp (lam₀ * τ) * h₀ u - Complex.exp (lam₀ * τ) * h₁ u := by
      ext u; dsimp only [h₀, h₁]
      rw [show Complex.exp (lam₀ * ((τ : ℂ) - u)) =
        Complex.exp (lam₀ * τ) * Complex.exp (-lam₀ * u) by rw [← Complex.exp_add]; congr 1; ring]
      ring
    rw [hsplit, intervalIntegral.integral_sub
        ((hh₀.const_mul _).intervalIntegrable t₀ τ) ((hh₁.const_mul _).intervalIntegrable t₀ τ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
  have hJ₀_deriv : ∀ τ : ℝ, HasDerivAt J₀ (h₀ τ) τ :=
    fun τ ↦ (hh₀.integral_hasStrictDerivAt t₀ τ).hasDerivAt
  have hA_deriv : ∀ τ : ℝ, HasDerivAt A (D₁ + J₀ τ) τ := fun τ ↦ by
    convert (((hh₁.integral_hasStrictDerivAt t₀ τ).hasDerivAt).const_sub D₀).add
      ((hasDerivAt_ofReal_complex τ).mul ((hJ₀_deriv τ).const_add D₁)) using 1
    dsimp only [h₀, h₁]; ring
  let g' : ℝ → ℂ := fun τ ↦ ((D₁ + J₀ τ) + lam₀ * A τ) * Complex.exp (lam₀ * τ)
  have hf_deriv : ∀ τ : ℝ, HasDerivAt f (g' τ) τ := fun τ ↦ by
    rw [funext hf_eq]; convert (hA_deriv τ).mul (hasDerivAt_cexp_mul_ofReal lam₀ τ) using 1
    dsimp only [g']; ring
  have hg'_deriv := (((hJ₀_deriv t).const_add D₁).add ((hA_deriv t).const_mul lam₀)).mul
    (hasDerivAt_cexp_mul_ofReal lam₀ t)
  refine ⟨g' t, _, fun τ ↦ (hf_deriv τ).differentiableAt, hf_deriv t,
    by rw [show deriv f = g' from funext fun τ ↦ (hf_deriv τ).deriv]; exact hg'_deriv, ?_⟩
  have hexp_cancel : h₀ t * Complex.exp (lam₀ * t) = G t := by
    dsimp only [h₀]; rw [mul_right_comm, ← Complex.exp_add,
      show -lam₀ * (t : ℂ) + lam₀ * (t : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
  have hμ_eq : Complex.I * ((dqd.deltaEps α : ℂ) - Complex.I * dqd.deltaGamma α) = 2 * lam₀ := by
    rw [rotCoeff_eq]; dsimp only [lam₀]; rw [lambdaZero_eq]; ring
  rw [hf_eq t, hμ_eq, ← dqd.lambdaZero_sq_of_eta_eq_zero α hη]
  dsimp only [g', lam₀, Pi.add_apply] at hexp_cancel ⊢; linear_combination hexp_cancel

/-- Causal construction of a time-evolving one-electron wavefunction from initial lead profiles
$g_{\mathrm{init}, m}(x)$ and quantum-dot amplitudes $e_\alpha(t)$ via characteristic translation
and jump matching across $x = 0$. -/
noncomputable def DoubleQuantumDot.oneElectronFlowChartWavefunction
    (dqd : DoubleQuantumDot) (gInit : Fin 2 → ℝ → ℂ) (e : Fin 2 → ℝ → ℂ) :
    OneElectronWavefunction where
  lead m x t := gInit m (x - t) -
    Complex.I * (∑ α : Fin 2, dqd.v m α * e α (t - x)) * heavisideZero (t - x) * heavisideHalf x
  dot := e

/-- Lead component of `DoubleQuantumDot.oneElectronFlowChartWavefunction`. -/
@[simp] theorem DoubleQuantumDot.oneElectronFlowChartWavefunction_lead
    (dqd : DoubleQuantumDot) (gInit : Fin 2 → ℝ → ℂ) (e : Fin 2 → ℝ → ℂ) (m : Fin 2) (x t : ℝ) :
    (dqd.oneElectronFlowChartWavefunction gInit e).lead m x t = gInit m (x - t) -
      Complex.I * (∑ α : Fin 2, dqd.v m α * e α (t - x)) * heavisideZero (t - x) *
        heavisideHalf x := by unfold DoubleQuantumDot.oneElectronFlowChartWavefunction; rfl

/-- Quantum-dot component of `DoubleQuantumDot.oneElectronFlowChartWavefunction`. -/
@[simp] theorem DoubleQuantumDot.oneElectronFlowChartWavefunction_dot
    (dqd : DoubleQuantumDot) (gInit : Fin 2 → ℝ → ℂ) (e : Fin 2 → ℝ → ℂ) (α : Fin 2) (t : ℝ) :
    (dqd.oneElectronFlowChartWavefunction gInit e).dot α t = e α t := by
  unfold DoubleQuantumDot.oneElectronFlowChartWavefunction; rfl

/-- At $t = 0$, `dqd.oneElectronFlowChartWavefunction gInit e` reproduces the prescribed initial
lead wavefunctions and quantum-dot amplitudes. -/
theorem DoubleQuantumDot.oneElectronFlowChartWavefunction_initial
    (dqd : DoubleQuantumDot) (gInit : Fin 2 → ℝ → ℂ) (e : Fin 2 → ℝ → ℂ) :
    (∀ m : Fin 2, ∀ x : ℝ,
      (dqd.oneElectronFlowChartWavefunction gInit e).lead m x 0 = gInit m x) ∧
      (∀ α : Fin 2, (dqd.oneElectronFlowChartWavefunction gInit e).dot α 0 = e α 0) := by
  refine ⟨fun m x ↦ ?_, fun _ ↦ by simp⟩
  simp only [DoubleQuantumDot.oneElectronFlowChartWavefunction_lead, sub_zero, zero_sub]
  rcases le_or_gt 0 x with hx | hx
  · rw [heavisideZero_nonpos (neg_nonpos.mpr hx)]; simp
  · rw [heavisideHalf_neg hx]; simp

/-- Whenever $g_{\mathrm{init}, m}$ and $e_\alpha$ are differentiable on $\mathbb{R}$ and $e_\alpha$
solves the reduced coupled quantum-dot ODE with source $g_{\mathrm{init}, m}(-t)$ for $t > 0$,
`dqd.oneElectronFlowChartWavefunction gInit e` solves the one-electron Schrödinger system. -/
theorem DoubleQuantumDot.oneElectronFlowChartWavefunction_isSol
    (dqd : DoubleQuantumDot) {gInit : Fin 2 → ℝ → ℂ} {e : Fin 2 → ℝ → ℂ}
    (hgInit : ∀ m : Fin 2, Differentiable ℝ (gInit m))
    (he : ∀ α : Fin 2, Differentiable ℝ (e α))
    (hode : ∀ t : ℝ, 0 < t → ∀ α : Fin 2, ∃ et : ℂ, HasDerivAt (e α) et t ∧
      Complex.I * et = ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * e α t +
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * e (otherDot α) t +
        ∑ m : Fin 2, star (dqd.v m α) * gInit m (-t)) :
    IsOneElectronSchrodingerSol dqd (dqd.oneElectronFlowChartWavefunction gInit e) := by
  let ψ := dqd.oneElectronFlowChartWavefunction gInit e
  let F₁ : Fin 2 → ℝ → ℂ := fun m u ↦ -Complex.I * ∑ α : Fin 2, dqd.v m α * e α (-u)
  have hF₁ : ∀ m : Fin 2, Differentiable ℝ (F₁ m) := fun m ↦ Differentiable.const_mul
    (Differentiable.fun_sum fun α _ ↦ ((he α).comp differentiable_neg).const_mul (dqd.v m α)) _
  have hlead_eq : ∀ (m : Fin 2) (x t : ℝ),
      ψ.lead m x t = gInit m (x - t) + F₁ m (x - t) * heavisideZero (t - x) * heavisideHalf x := by
    intro m x t; simp only [ψ, F₁, DoubleQuantumDot.oneElectronFlowChartWavefunction_lead, neg_sub]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht m x hx0 hxt
    have hpde_of : ∀ (H : ℝ → ℂ), Differentiable ℝ H →
        ((fun y : ℝ ↦ ψ.lead m y t) =ᶠ[nhds x] fun y : ℝ ↦ H (y - t)) →
        ((fun τ : ℝ ↦ ψ.lead m x τ) =ᶠ[nhds t] fun τ : ℝ ↦ H (x - τ)) →
        ∃ gx gt : ℂ, HasDerivAt (fun y : ℝ ↦ ψ.lead m y t) gx x ∧
          HasDerivAt (fun τ : ℝ ↦ ψ.lead m x τ) gt t ∧ Complex.I * gt = (1 / Complex.I) * gx := by
      intro H hH hx_ev ht_ev
      obtain ⟨gx, gt, hgx, hgt, hp⟩ := hasDerivAt_chiral_pair (hH (x - t)).hasDerivAt
      exact ⟨gx, gt, hgx.congr_of_eventuallyEq hx_ev, hgt.congr_of_eventuallyEq ht_ev, hp⟩
    rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
    · refine hpde_of (gInit m) (hgInit m)
        (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hxneg) fun y hy ↦ by
          rw [hlead_eq, heavisideHalf_neg hy]; simp)
        (Filter.Eventually.of_forall fun τ ↦ ?_)
      change ψ.lead m x τ = gInit m (x - τ); rw [hlead_eq, heavisideHalf_neg hxneg]; simp
    · exact absurd rfl hx0
    · rcases lt_trichotomy x t with hxt_lt | rfl | hxt_gt
      · exact hpde_of (gInit m + F₁ m) ((hgInit m).add (hF₁ m))
          (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨hxpos, hxt_lt⟩) fun y hy ↦ by
            rw [hlead_eq, heavisideHalf_pos hy.1, heavisideZero_pos (sub_pos.mpr hy.2)]; simp)
          (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hxt_lt) fun τ hτ ↦ by
            rw [hlead_eq, heavisideHalf_pos hxpos, heavisideZero_pos (sub_pos.mpr hτ)]; simp)
      · exact absurd rfl hxt
      · exact hpde_of (gInit m) (hgInit m)
          (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hxt_gt) fun y hy ↦ by
            rw [hlead_eq, heavisideZero_nonpos (sub_nonpos.mpr (le_of_lt hy))]; simp)
          (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hxt_gt) fun τ hτ ↦ by
            rw [hlead_eq, heavisideZero_nonpos (sub_nonpos.mpr (le_of_lt hτ))]; simp)
  · intro m x hx0 t _ a hxa _
    rw [hlead_eq, hlead_eq, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub,
      heavisideHalf_add_eq_of_mul_pos hx0 hxa]
  · intro t ht m
    have hc0 : ContinuousAt (fun x : ℝ ↦ gInit m (x - t)) 0 :=
      (hgInit m).continuous.continuousAt.comp (continuous_id.sub continuous_const).continuousAt
    have hc1 : ContinuousAt (fun x : ℝ ↦ gInit m (x - t) + F₁ m (x - t)) 0 :=
      hc0.add ((hF₁ m).continuous.continuousAt.comp
        (continuous_id.sub continuous_const).continuousAt)
    refine ⟨gInit m (-t) + F₁ m (-t), gInit m (-t), ?_, ?_, by simp [F₁], ?_⟩
    · refine (show Filter.Tendsto (fun x : ℝ ↦ gInit m (x - t) + F₁ m (x - t))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (gInit m (-t) + F₁ m (-t))) by
          simpa using hc1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).congr'
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT ht) fun x hx ↦ ?_)
      rw [hlead_eq, heavisideHalf_pos hx.1, heavisideZero_pos (sub_pos.mpr hx.2)]; simp
    · refine (show Filter.Tendsto (fun x : ℝ ↦ gInit m (x - t))
          (nhdsWithin 0 (Set.Iio 0)) (nhds (gInit m (-t))) by
          simpa using hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))).congr'
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ ?_)
      have hxneg : x < 0 := hx; rw [hlead_eq, heavisideHalf_neg hxneg]; simp
    · rw [hlead_eq, zero_sub, sub_zero, heavisideZero_pos ht, heavisideHalf_zero]; push_cast; ring
  · intro t ht α
    obtain ⟨et, het, hode_eq⟩ := hode t ht α
    have hdot_eq : ψ.dot α = e α :=
      funext (DoubleQuantumDot.oneElectronFlowChartWavefunction_dot dqd gInit e α)
    refine ⟨et, hdot_eq.symm ▸ het, ?_⟩
    have hterm : ∀ m : Fin 2, star (dqd.v m α) * ψ.lead m 0 t = star (dqd.v m α) * gInit m (-t) -
        (1 / 2 : ℂ) * Complex.I * (star (dqd.v m α) * ∑ β : Fin 2, dqd.v m β * e β t) := fun m ↦ by
      simp only [ψ, DoubleQuantumDot.oneElectronFlowChartWavefunction_lead, zero_sub, sub_zero,
        heavisideZero_pos ht, heavisideHalf_zero]; push_cast; ring
    have hsum : (∑ m : Fin 2, star (dqd.v m α) * ψ.lead m 0 t) =
        (∑ m : Fin 2, star (dqd.v m α) * gInit m (-t)) - Complex.I * dqd.gamma α α * e α t -
          Complex.I * dqd.gamma α (otherDot α) * e (otherDot α) t := by
      rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_star_v_mul_sum_v dqd (fun β ↦ e β t) α]; ring
    simp only [DoubleQuantumDot.oneElectronFlowChartWavefunction_dot]; rw [hode_eq, hsum]; ring

/-- Along a characteristic line $(x(\zeta), t(\zeta)) = (\zeta + z_1 / 2, \zeta - z_1 / 2)$ with
$z - z_1 / 2 > 0$, $z + z_1 / 2 \neq 0$, and $z_1 \neq 0$, a two-electron Schrödinger solution
whose mixed lead-dot amplitude $e_{m,\alpha}$ is differentiable at $(z + z_1 / 2, z - z_1 / 2)$
satisfies both the reduced characteristic ODE and its rotating-frame form along $z$. -/
theorem twoElectron_characteristic_leadDot_ode
    {dqd : DoubleQuantumDot} {ψ : TwoElectronWavefunction} {m α : Fin 2} {z z₁ : ℝ}
    {g2Minus : Fin 2 → ℂ} (hsol : IsTwoElectronSchrodingerSol dqd ψ)
    (ht : 0 < z - z₁ / 2) (hx0 : z + z₁ / 2 ≠ 0) (hz₁ : z₁ ≠ 0)
    (hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ ψ.leadDot m α p.1 p.2) (z + z₁ / 2, z - z₁ / 2))
    (hg2Minus : ∀ n : Fin 2, Filter.Tendsto (fun y : ℝ ↦ ψ.lead m n (z + z₁ / 2) y (z - z₁ / 2))
      (nhdsWithin 0 (Set.Iio 0)) (nhds (g2Minus n))) :
    let eChar : Fin 2 → ℝ → ℂ := fun β ζ ↦ ψ.leadDot m β (ζ + z₁ / 2) (ζ - z₁ / 2)
    let eTilde : Fin 2 → ℝ → ℂ := fun β ζ ↦
      Complex.exp (Complex.I * ((dqd.epsD β : ℂ) - Complex.I * dqd.gamma β β) * ζ) * eChar β ζ
    (∃ ez : ℂ, HasDerivAt (eChar α) ez z ∧
      Complex.I * ez - ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * eChar α z -
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * eChar (otherDot α) z =
        ∑ n : Fin 2, star (dqd.v n α) * g2Minus n) ∧
    (∃ ezTilde : ℂ, HasDerivAt (eTilde α) ezTilde z ∧
      Complex.I * ezTilde = (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
        Complex.exp (Complex.I * ((dqd.deltaEps α : ℂ) - Complex.I * dqd.deltaGamma α) * z) *
          eTilde (otherDot α) z +
        ∑ n : Fin 2, star (dqd.v n α) *
          Complex.exp (Complex.I * ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * z) *
            g2Minus n) := by
  intro eChar eTilde
  let x := z + z₁ / 2; let t := z - z₁ / 2
  let F : ℝ × ℝ → ℂ := fun p ↦ ψ.leadDot m α p.1 p.2
  let L := fderiv ℝ F (x, t)
  have hf : HasFDerivAt F L (x, t) := hdiff.hasFDerivAt
  have hex : HasDerivAt (fun y : ℝ ↦ ψ.leadDot m α y t) (L (1, 0)) x :=
    hf.comp_hasDerivAt (f := fun y : ℝ ↦ (y, t)) x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
  have het : HasDerivAt (fun τ : ℝ ↦ ψ.leadDot m α x τ) (L (0, 1)) t :=
    hf.comp_hasDerivAt (f := fun τ : ℝ ↦ (x, τ)) t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hez : HasDerivAt (eChar α) (L (1, 0) + L (0, 1)) z := by
    have hcomp : HasDerivAt (F ∘ fun ζ : ℝ ↦ (ζ + z₁ / 2, ζ - z₁ / 2)) (L (1, 1)) z :=
      hf.comp_hasDerivAt z
        (((hasDerivAt_id z).add_const (z₁ / 2)).prodMk ((hasDerivAt_id z).sub_const (z₁ / 2)))
    rwa [show ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) by ext <;> simp, map_add] at hcomp
  have hpde := twoElectron_reduced_leadDot_pde_of_hasDerivAt hsol ht hx0
    (fun h ↦ hz₁ (by linarith)) hex het hg2Minus
  have hchar_ode : Complex.I * (L (1, 0) + L (0, 1)) -
      ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * eChar α z -
      (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * eChar (otherDot α) z =
        ∑ n : Fin 2, star (dqd.v n α) * g2Minus n := by
    rw [add_comm (L (1, 0)) (L (0, 1))]; exact hpde
  refine ⟨⟨L (1, 0) + L (0, 1), hez, hchar_ode⟩, ?_⟩
  let ω : Fin 2 → ℂ := fun β ↦ (dqd.epsD β : ℂ) - Complex.I * dqd.gamma β β
  refine ⟨_, (hasDerivAt_cexp_mul_ofReal (Complex.I * ω α) z).mul hez, ?_⟩
  have hexp_split :
      Complex.exp (Complex.I * ((dqd.deltaEps α : ℂ) - Complex.I * dqd.deltaGamma α) * z) *
          eTilde (otherDot α) z = Complex.exp (Complex.I * ω α * z) * eChar (otherDot α) z := by
    dsimp only [eTilde, ω]; rw [← mul_assoc, ← Complex.exp_add]; congr 2
    rw [deltaEps_eq, Complex.ofReal_sub, dqd.coe_deltaGamma α]; ring
  have hez_eq : Complex.I * (L (1, 0) + L (0, 1)) = ω α * eChar α z +
      (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * eChar (otherDot α) z +
      ∑ n : Fin 2, star (dqd.v n α) * g2Minus n := by dsimp only [ω]; linear_combination hchar_ode
  rw [mul_assoc (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)), hexp_split]
  simp only [sum_fin2] at hez_eq ⊢
  linear_combination Complex.exp (Complex.I * ω α * z) * hez_eq +
    ω α * Complex.exp (Complex.I * ω α * z) * eChar α z * Complex.I_sq

/-- Decoupled second-order characteristic-coordinate differential equation along
$(x(\zeta), t(\zeta)) = (\zeta + z_1 / 2, \zeta - z_1 / 2)$ for the rotating-frame mixed lead-dot
amplitude $\tilde{e}_{m,\alpha}(\zeta)$ of a two-electron Schrödinger solution. -/
theorem twoElectron_characteristic_secondOrder_leadDot_ode
    {dqd : DoubleQuantumDot} {ψ : TwoElectronWavefunction} {m α : Fin 2} {z z₁ : ℝ}
    {g2Minus : Fin 2 → ℝ → ℂ} {dg2Minus : Fin 2 → ℂ} (hsol : IsTwoElectronSchrodingerSol dqd ψ)
    (ht : 0 < z - z₁ / 2) (hx0 : z + z₁ / 2 ≠ 0) (hz₁ : z₁ ≠ 0)
    (hdiff : ∀ β : Fin 2, ∀ᶠ ζ in nhds z,
      DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ ψ.leadDot m β p.1 p.2) (ζ + z₁ / 2, ζ - z₁ / 2))
    (hg2Minus : ∀ n : Fin 2, ∀ᶠ ζ in nhds z,
      Filter.Tendsto (fun y : ℝ ↦ ψ.lead m n (ζ + z₁ / 2) y (ζ - z₁ / 2))
        (nhdsWithin 0 (Set.Iio 0)) (nhds (g2Minus n ζ)))
    (hdg2Minus : ∀ n : Fin 2, HasDerivAt (g2Minus n) (dg2Minus n) z) :
    let eTilde : ℝ → ℂ := fun ζ ↦
      Complex.exp (Complex.I * ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * ζ) *
        ψ.leadDot m α (ζ + z₁ / 2) (ζ - z₁ / 2)
    ∃ deTilde d2eTilde : ℂ, (∀ᶠ ζ in nhds z, DifferentiableAt ℝ eTilde ζ) ∧
      HasDerivAt eTilde deTilde z ∧ HasDerivAt (deriv eTilde) d2eTilde z ∧
      d2eTilde - Complex.I * ((dqd.deltaEps α : ℂ) - Complex.I * dqd.deltaGamma α) * deTilde +
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          (dqd.vPrimeDot (otherDot α) - Complex.I * dqd.gamma (otherDot α) α) * eTilde z =
        dqd.oneElectronInhomogeneousG (fun n ↦ g2Minus n z) dg2Minus α z := by
  intro eTilde
  have ht_ev : ∀ᶠ ζ in nhds z, 0 < ζ - z₁ / 2 :=
    (Continuous.continuousAt (f := fun ζ : ℝ ↦ ζ - z₁ / 2) (by fun_prop)).eventually
      (isOpen_Ioi.mem_nhds ht)
  have hx_ev : ∀ᶠ ζ in nhds z, ζ + z₁ / 2 ≠ 0 :=
    (Continuous.continuousAt (f := fun ζ : ℝ ↦ ζ + z₁ / 2) (by fun_prop)).eventually
      (isOpen_ne.mem_nhds hx0)
  have hg_ev := Filter.eventually_all.mpr hg2Minus
  exact coupled_rotatingFrame_secondOrder_ode
    (u := fun β ζ ↦ ψ.leadDot m β (ζ + z₁ / 2) (ζ - z₁ / 2))
    (fun β ↦ (ht_ev.and (hx_ev.and ((hdiff β).and hg_ev))).mono fun ζ ⟨hζt, hζx, hζd, hζg⟩ ↦ by
      obtain ⟨⟨ez, hez, hode⟩, _⟩ :=
        twoElectron_characteristic_leadDot_ode hsol hζt hζx hz₁ hζd hζg
      exact ⟨ez, hez, by linear_combination hode⟩)
    hdg2Minus α

/-- Characteristic-coordinate variation-of-parameters general solution for the mixed lead-dot
amplitude $e_{m,\alpha}(x, t)$ in the non-degenerate regime $\eta \neq 0$. -/
noncomputable def DoubleQuantumDot.characteristicLeadDotGeneralSol
    (dqd : DoubleQuantumDot) (C : BranchSign → ℝ → ℂ) (G : ℝ → ℝ → ℂ)
    (α : Fin 2) (z₀ x t : ℝ) : ℂ :=
  let z : ℂ := ((x + t) / 2 : ℝ)
  let ω : ℂ := (dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α
  (∑ s : BranchSign, C s (x - t) *
      Complex.exp (-Complex.I * (ω + Complex.I * dqd.lambda α s) * z)) +
    ∑ s : BranchSign, (1 / (dqd.lambda α s - dqd.lambda α s.flip)) *
      ∫ z' in z₀..((x + t) / 2),
        Complex.exp (-Complex.I * ω * z + dqd.lambda α s * (z - z')) * G (x - t) z'

/-- Defining formula for `DoubleQuantumDot.characteristicLeadDotGeneralSol`. -/
theorem DoubleQuantumDot.characteristicLeadDotGeneralSol_def
    (dqd : DoubleQuantumDot) (C : BranchSign → ℝ → ℂ) (G : ℝ → ℝ → ℂ)
    (α : Fin 2) (z₀ x t : ℝ) :
    dqd.characteristicLeadDotGeneralSol C G α z₀ x t =
      (∑ s : BranchSign, C s (x - t) * Complex.exp (-Complex.I *
          (((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) + Complex.I * dqd.lambda α s) *
          ((x + t) / 2 : ℝ))) +
        ∑ s : BranchSign, (1 / (dqd.lambda α s - dqd.lambda α s.flip)) *
          ∫ z' in z₀..((x + t) / 2), Complex.exp (-Complex.I *
              ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * ((x + t) / 2 : ℝ) +
            dqd.lambda α s * (((x + t) / 2 : ℝ) - z')) * G (x - t) z' := by
  unfold DoubleQuantumDot.characteristicLeadDotGeneralSol; rfl

/-- Along $(x(\zeta), t(\zeta)) = (\zeta + z_1 / 2, \zeta - z_1 / 2)$, the rotating-frame transform
of `dqd.characteristicLeadDotGeneralSol C G α z₀` equals
`dqd.rotatingFrameGeneralSol (fun s ↦ C s z₁) (G z₁) α z₀`. -/
theorem DoubleQuantumDot.characteristicLeadDotGeneralSol_rotatingFrame_eq
    (dqd : DoubleQuantumDot) (C : BranchSign → ℝ → ℂ) (G : ℝ → ℝ → ℂ)
    (α : Fin 2) (z₀ z₁ ζ : ℝ) :
    Complex.exp (Complex.I * ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * ζ) *
        dqd.characteristicLeadDotGeneralSol C G α z₀ (ζ + z₁ / 2) (ζ - z₁ / 2) =
      dqd.rotatingFrameGeneralSol (fun s ↦ C s z₁) (G z₁) α z₀ ζ := by
  rw [DoubleQuantumDot.characteristicLeadDotGeneralSol_def,
    DoubleQuantumDot.rotatingFrameGeneralSol_def,
    show (ζ + z₁ / 2 + (ζ - z₁ / 2)) / 2 = ζ by ring,
    show ζ + z₁ / 2 - (ζ - z₁ / 2) = z₁ by ring, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun s _ ↦ ?_
  · rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]; congr 2; ring_nf; simp [Complex.I_sq]
  · rw [mul_left_comm (Complex.exp _), ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun z' _ ↦ ?_
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring

/-- For $\eta \neq 0$ and continuous characteristic source $G(z_1, \cdot)$, the rotating-frame
amplitude along $(x(\zeta), t(\zeta)) = (\zeta + z_1 / 2, \zeta - z_1 / 2)$ defined by
`dqd.characteristicLeadDotGeneralSol C G α z₀` solves the second-order characteristic ODE. -/
theorem DoubleQuantumDot.characteristicLeadDotGeneralSol_ode
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (C : BranchSign → ℝ → ℂ)
    {G : ℝ → ℝ → ℂ} {z₁ : ℝ} (hG : Continuous (G z₁)) (α : Fin 2) (z₀ z : ℝ) :
    let eTilde : ℝ → ℂ := fun ζ ↦
      Complex.exp (Complex.I * ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * ζ) *
        dqd.characteristicLeadDotGeneralSol C G α z₀ (ζ + z₁ / 2) (ζ - z₁ / 2)
    ∃ f' f'' : ℂ, Differentiable ℝ eTilde ∧ HasDerivAt eTilde f' z ∧
      HasDerivAt (deriv eTilde) f'' z ∧
      f'' - Complex.I * ((dqd.deltaEps α : ℂ) - Complex.I * dqd.deltaGamma α) * f' +
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          (dqd.vPrimeDot (otherDot α) - Complex.I * dqd.gamma (otherDot α) α) * eTilde z =
        G z₁ z := by
  intro eTilde
  rw [show eTilde = dqd.rotatingFrameGeneralSol (fun s ↦ C s z₁) (G z₁) α z₀ from
    funext (dqd.characteristicLeadDotGeneralSol_rotatingFrame_eq C G α z₀ z₁)]
  exact dqd.rotatingFrameGeneralSol_ode hη (fun s ↦ C s z₁) hG α z₀ z

/-- Integral solution for the two-electron double-occupancy amplitude $f_{\alpha\overline{\alpha}}$
for $t \ge 0$ in terms of $f_{\alpha\overline{\alpha}}(0)$, $E_R^{(2)}$, and the incoming mixed
lead-dot boundary traces $e_{m,\overline{\beta}}(0-, \tau)$. -/
theorem twoElectron_doubleOcc_integral_eq
    {dqd : DoubleQuantumDot} {ψ : TwoElectronWavefunction} {t : ℝ}
    {eMinus : Fin 2 → Fin 2 → ℝ → ℂ} (hsol : IsTwoElectronSchrodingerSol dqd ψ) (ht : 0 ≤ t)
    (α : Fin 2) (hf_cont : ContinuousOn (ψ.doubleOcc α (otherDot α)) (Set.Icc 0 t))
    (heMinus_cont : ∀ m β : Fin 2, ContinuousOn (eMinus m β) (Set.Icc 0 t))
    (heMinus : ∀ τ ∈ Set.Ioo 0 t, ∀ m β : Fin 2,
      Filter.Tendsto (fun x : ℝ ↦ ψ.leadDot m β x τ) (nhdsWithin 0 (Set.Iio 0))
        (nhds (eMinus m β τ))) :
    ψ.doubleOcc α (otherDot α) t =
      ψ.doubleOcc α (otherDot α) 0 * Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t) -
        Complex.I * ∫ τ in 0..t, Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((τ : ℂ) - t)) *
          ∑ m : Fin 2, ∑ β : Fin 2,
            dotSign α * dotSign β * star (dqd.v m β) * eMinus m (otherDot β) τ := by
  let E₂ := dqd.twoBodyResEnergy
  let fTilde : ℝ → ℂ := fun τ ↦ Complex.exp (Complex.I * E₂ * τ) * ψ.doubleOcc α (otherDot α) τ
  let S : ℝ → ℂ := fun τ ↦ -Complex.I * Complex.exp (Complex.I * E₂ * τ) *
    ∑ m : Fin 2, ∑ β : Fin 2, dotSign α * dotSign β * star (dqd.v m β) * eMinus m (otherDot β) τ
  have hfTilde_cont : ContinuousOn fTilde (Set.Icc 0 t) := by dsimp only [fTilde]; fun_prop
  have hS_cont : ContinuousOn S (Set.Icc 0 t) := by simp only [S, sum_fin2]; fun_prop
  have hftc : (∫ τ in 0..t, S τ) = fTilde t - fTilde 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hfTilde_cont (fun τ hτ ↦ ?_)
      (hS_cont.intervalIntegrable_of_Icc ht)
    obtain ⟨ft, hft, _⟩ := hsol.doubleOcc_ode τ hτ.1 α
    obtain ⟨ftTilde, hftTilde, hftTilde_eq⟩ :=
      twoElectron_rotatingFrame_doubleOcc_ode hsol hτ.1 α hft (heMinus τ hτ)
    rwa [hftTilde_eq] at hftTilde
  have hscale : Complex.exp (-Complex.I * E₂ * t) * (∫ τ in 0..t, S τ) =
      -Complex.I * ∫ τ in 0..t, Complex.exp (Complex.I * E₂ * ((τ : ℂ) - t)) *
        ∑ m : Fin 2, ∑ β : Fin 2,
          dotSign α * dotSign β * star (dqd.v m β) * eMinus m (otherDot β) τ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_; dsimp only [S]
    have hexp : Complex.exp (-Complex.I * E₂ * t) * Complex.exp (Complex.I * E₂ * τ) =
        Complex.exp (Complex.I * E₂ * ((τ : ℂ) - t)) := by rw [← Complex.exp_add]; congr 1; ring
    linear_combination (-Complex.I * ∑ m : Fin 2, ∑ β : Fin 2,
      dotSign α * dotSign β * star (dqd.v m β) * eMinus m (otherDot β) τ) * hexp
  have hexp_inv : Complex.exp (-Complex.I * E₂ * t) * Complex.exp (Complex.I * E₂ * t) = 1 := by
    rw [← Complex.exp_add, show -Complex.I * E₂ * (t : ℂ) + Complex.I * E₂ * (t : ℂ) = 0 by ring,
      Complex.exp_zero]
  have hmul := congr_arg (Complex.exp (-Complex.I * E₂ * t) * ·) hftc
  rw [hscale, show fTilde 0 = ψ.doubleOcc α (otherDot α) 0 by simp [fTilde]] at hmul
  have hrhs : Complex.exp (-Complex.I * E₂ * t) * (fTilde t - ψ.doubleOcc α (otherDot α) 0) =
      ψ.doubleOcc α (otherDot α) t -
        ψ.doubleOcc α (otherDot α) 0 * Complex.exp (-Complex.I * E₂ * t) := by
    dsimp only [fTilde]; linear_combination ψ.doubleOcc α (otherDot α) t * hexp_inv
  rw [hrhs] at hmul; linear_combination -hmul

end Papers.arxiv_2403_10251
