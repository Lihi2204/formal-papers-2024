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
public import Papers.arxiv_2403_10251.StationaryResonantStates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Time-Evolving One-Electron Scattering States

Exact stationary and time-evolving one-electron scattering states of the open double quantum-dot
(DQD) system studied by Nishino and Hatano (`arXiv:2403.10251v1`), covering generic non-degenerate
regimes ($\eta \neq 0$), exceptional-point regimes ($\eta = 0$), long-time asymptotics
$t \to +\infty$, and resonance-pole residue extraction.

## Main declarations

- `DoubleQuantumDot.oneElectronStationaryDot`, `DoubleQuantumDot.oneElectronStationaryLead`,
  `DoubleQuantumDot.oneElectronStationaryLeadComplex`: stationary one-electron scattering
  eigenstates $(e_{\alpha, k}^{(\ell)}, g_{m, k}^{(\ell)}(x))$ and complex-wavenumber continuation,
  together with the stationary dot equations (`DoubleQuantumDot.oneElectronStationaryDot_eq`,
  `DoubleQuantumDot.oneElectronStationaryDot_timeIndep_eq`), spatial ODE
  (`DoubleQuantumDot.oneElectronStationaryLead_ode`), and junction matching conditions
  (`DoubleQuantumDot.oneElectronStationaryLead_matching`).
- `DoubleQuantumDot.oneElectronScatteringLead`, `DoubleQuantumDot.oneElectronScatteringDot`,
  `DoubleQuantumDot.oneElectronScatteringWavefunction`: time-evolving one-electron scattering
  wavefunction for $\eta \neq 0$, its initial condition
  (`DoubleQuantumDot.oneElectronScatteringWavefunction_initial`), delayed-dot representation
  (`DoubleQuantumDot.oneElectronScatteringLead_eq_dot_delay`), and exact Schrödinger solution
  theorems (`DoubleQuantumDot.oneElectronScatteringWavefunction_isSol`,
  `DoubleQuantumDot.oneElectronScatteringWavefunction_isSol_of_lt_gammaBar`).
- `DoubleQuantumDot.oneElectronScatteringLeadEP`, `DoubleQuantumDot.oneElectronScatteringDotEP`,
  `DoubleQuantumDot.oneElectronScatteringWavefunctionEP`: exceptional-point ($\eta = 0$)
  time-evolving one-electron scattering wavefunction with polynomial-exponential $t \e^{-\mathrm{i}
  E_R^{(1)0} t}$ time dependence, initial condition
  (`DoubleQuantumDot.oneElectronScatteringWavefunctionEP_initial`), and exact Schrödinger solution
  theorems (`DoubleQuantumDot.oneElectronScatteringWavefunctionEP_isSol`,
  `DoubleQuantumDot.oneElectronScatteringWavefunctionEP_isSol_of_pos_gammaBar`).
- `DoubleQuantumDot.tendsto_oneElectronScatteringLead_atTop`,
  `DoubleQuantumDot.tendsto_oneElectronScatteringDot_atTop`,
  `DoubleQuantumDot.tendsto_oneElectronScatteringLeadEP_atTop`,
  `DoubleQuantumDot.tendsto_oneElectronScatteringDotEP_atTop`: long-time convergence
  $\e^{\mathrm{i} k t} g_{m, k}^{(\ell)}(x, t) \to g_{m, k}^{(\ell)}(x)$ and
  $\e^{\mathrm{i} k t} e_{\alpha, k}^{(\ell)}(t) \to e_{\alpha, k}^{(\ell)}$ as $t \to +\infty$
  in both $\eta \neq 0$ and $\eta = 0$ regimes.
- `DoubleQuantumDot.tendsto_sub_mul_oneElectronStationaryDot_at_pole`,
  `DoubleQuantumDot.tendsto_sub_mul_oneElectronStationaryLead_at_pole`: residue extraction at the
  resonance poles $k = E_R^{(1)s}$, recovering the one-body stationary resonant state
  $(e_{\alpha, R}^s, g_{m, R}^s(x))$.

## Source correspondence

In `t-dep-DQD_20240223_arXiv.tex` (`arXiv:2403.10251v1`):
- Section 3.1 (`\label{sec:1-time-evolving-scattering-states}`, lines 669–937): initial plane-wave
  scattering conditions, Proposition 3.1(i) ($\eta \neq 0$), Proposition 3.1(ii) ($\eta = 0$), and
  the long-time limit $t \to \infty$ converging to stationary scattering eigenstates.
- Appendix A.1 (`\label{sec:1-ResonantStates}`, lines 2798–2806): residue of the stationary
  scattering eigenstates at $k = E_R^{(1)s}$ yielding the one-body stationary resonant states.

## Formalization Notes

None. Non-resonance denominator conditions, $\eta \neq 0$ vs. $\eta = 0$ branch conditions, and
strict decay-rate conditions ($|\mathrm{Re}(\eta)| / 2 < \overline{\Gamma}$ and
$0 < \overline{\Gamma}$) are stated explicitly.
-/

@[expose] public section

namespace Papers.arxiv_2403_10251

open scoped Matrix

/-! ### Private algebraic, chiral-calculus, and boundary helpers -/

private theorem gamma_eq (dqd : DoubleQuantumDot) (α β : Fin 2) :
    dqd.gamma α β = (1 / 2 : ℂ) * ∑ m : Fin 2, star (dqd.v m α) * dqd.v m β :=
  rfl

private theorem oneBodyResEnergy_eq (dqd : DoubleQuantumDot) (s : BranchSign) :
    dqd.oneBodyResEnergy s =
      dqd.epsBar - Complex.I * dqd.gammaBar + Complex.I * dqd.etaSigned s / 2 :=
  rfl

private theorem oneBodyResEnergyZero_eq (dqd : DoubleQuantumDot) :
    dqd.oneBodyResEnergyZero = dqd.epsBar - Complex.I * dqd.gammaBar :=
  rfl

private theorem couplingY_eq (dqd : DoubleQuantumDot) (m α : Fin 2) (s : BranchSign) :
    dqd.couplingY m α s =
      (1 / dqd.etaSigned s) *
        (Complex.I * dqd.lambda α s.flip * dqd.v m (otherDot α) +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * dqd.v m α) :=
  rfl

private theorem oneBodyStationaryResDot_eq
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (s : BranchSign) (α : Fin 2) :
    dqd.oneBodyStationaryResDot ψ s α =
      (1 / dqd.etaSigned s.flip) *
        (ψ α * dqd.lambda α s.flip +
          ψ (otherDot α) * Complex.I *
            (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α))) :=
  rfl

private theorem oneBodyStationaryResLead_eq
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (s : BranchSign) (m : Fin 2) (x : ℝ) :
    dqd.oneBodyStationaryResLead ψ s m x =
      (∑ α : Fin 2, ψ (otherDot α) * dqd.couplingY m α s.flip) *
        Complex.exp (Complex.I * dqd.oneBodyResEnergy s * x) * heavisideHalf x :=
  rfl

private lemma inv_sqrt_two_pi_mul :
    (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ = 1 :=
  mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne')

private lemma one_div_I_eq_neg_I : (1 / Complex.I : ℂ) = -Complex.I := by
  rw [one_div, Complex.inv_I]

private lemma hasDerivAt_cexp_mul_ofReal (c : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (c * (τ : ℂ)))
      (c * Complex.exp (c * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun w : ℂ ↦ c * w) c t := by
    simpa using (hasDerivAt_id (t : ℂ)).const_mul c
  simpa [mul_comm] using hlin.cexp.comp_ofReal

private lemma differentiable_cexp_mul_ofReal (c : ℂ) :
    Differentiable ℝ (fun u : ℝ ↦ Complex.exp (c * (u : ℂ))) :=
  fun u ↦ (hasDerivAt_cexp_mul_ofReal c u).differentiableAt

private lemma hasDerivAt_affine_mul_cexp (A B c : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (A * (τ : ℂ) - B) * Complex.exp (c * (τ : ℂ)))
      ((A + c * (A * (t : ℂ) - B)) * Complex.exp (c * (t : ℂ))) t := by
  have haff : HasDerivAt (fun τ : ℝ ↦ A * (τ : ℂ) - B) A t := by
    have h1 : HasDerivAt (fun w : ℂ ↦ A * w - B) A t := by
      simpa using ((hasDerivAt_id (t : ℂ)).const_mul A).sub_const B
    exact h1.comp_ofReal
  convert haff.mul (hasDerivAt_cexp_mul_ofReal c t) using 1
  ring

private lemma hasDerivAt_chiral_pair {F : ℝ → ℂ} {d : ℂ} {x t : ℝ}
    (hF : HasDerivAt F d (x - t)) :
    ∃ gx gt : ℂ,
      HasDerivAt (fun y : ℝ ↦ F (y - t)) gx x ∧
      HasDerivAt (fun τ : ℝ ↦ F (x - τ)) gt t ∧
      Complex.I * gt = (1 / Complex.I) * gx := by
  have hx : HasDerivAt (fun y : ℝ ↦ y - t) 1 x := (hasDerivAt_id x).sub_const t
  have ht : HasDerivAt (fun τ : ℝ ↦ x - τ) (-1) t := (hasDerivAt_id t).const_sub x
  refine ⟨d, -d, ?_, ?_, ?_⟩
  · convert hF.scomp x hx using 1
    · rfl
    · exact (one_smul ℝ d).symm
  · convert hF.scomp t ht using 1
    · rfl
    · exact (neg_one_smul ℝ d).symm
  · rw [one_div_I_eq_neg_I]
    ring

private lemma heavisideHalf_add_eq_of_mul_pos {x a : ℝ}
    (hx0 : x ≠ 0) (hxa : 0 < x * (x + a)) :
    heavisideHalf (x + a) = heavisideHalf x := by
  have hxa0 : x + a ≠ 0 := fun h ↦ by simp [h] at hxa
  rcases lt_or_gt_of_ne hx0 with hx | hx
  · have hxa_neg : x + a < 0 := by
      by_contra hle
      have hpos : 0 < x + a := lt_of_le_of_ne (not_lt.mp hle) hxa0.symm
      linarith [mul_neg_of_neg_of_pos hx hpos]
    rw [heavisideHalf_neg hxa_neg, heavisideHalf_neg hx]
  · have hxa_pos : 0 < x + a := by
      by_contra hle
      have hneg : x + a < 0 := lt_of_le_of_ne (not_lt.mp hle) hxa0
      linarith [mul_neg_of_pos_of_neg hx hneg]
    rw [heavisideHalf_pos hxa_pos, heavisideHalf_pos hx]

private lemma chiralStep_characteristic (F₀ F₁ : ℝ → ℂ) {x t a : ℝ}
    (hx0 : x ≠ 0) (hxa : 0 < x * (x + a)) :
    F₀ ((x + a) - (t + a)) +
        F₁ ((x + a) - (t + a)) * heavisideZero ((t + a) - (x + a)) * heavisideHalf (x + a) =
      F₀ (x - t) + F₁ (x - t) * heavisideZero (t - x) * heavisideHalf x := by
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub,
    heavisideHalf_add_eq_of_mul_pos hx0 hxa]

private lemma chiralStep_lead_pde (F₀ F₁ : ℝ → ℂ)
    (hF₀ : Differentiable ℝ F₀) (hF₁ : Differentiable ℝ F₁)
    {t x : ℝ} (ht : 0 < t) (hx0 : x ≠ 0) (hxt : x ≠ t) :
    ∃ gx gt : ℂ,
      HasDerivAt (fun y : ℝ ↦ F₀ (y - t) + F₁ (y - t) * heavisideZero (t - y) * heavisideHalf y)
        gx x ∧
      HasDerivAt (fun τ : ℝ ↦ F₀ (x - τ) + F₁ (x - τ) * heavisideZero (τ - x) * heavisideHalf x)
        gt t ∧
      Complex.I * gt = (1 / Complex.I) * gx := by
  set g : ℝ → ℝ → ℂ := fun u v ↦ F₀ (u - v) + F₁ (u - v) * heavisideZero (v - u) * heavisideHalf u
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · have hx_ev : (fun y : ℝ ↦ g y t) =ᶠ[nhds x] fun y : ℝ ↦ F₀ (y - t) := by
      refine Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hxneg) fun y hy ↦ ?_
      simp [g, heavisideHalf_neg hy]
    have ht_ev : (fun τ : ℝ ↦ g x τ) =ᶠ[nhds t] fun τ : ℝ ↦ F₀ (x - τ) := by
      refine Filter.Eventually.of_forall fun τ ↦ ?_
      simp [g, heavisideHalf_neg hxneg]
    obtain ⟨gx, gt, hgx, hgt, hpde⟩ := hasDerivAt_chiral_pair (hF₀ (x - t)).hasDerivAt
    exact ⟨gx, gt, hgx.congr_of_eventuallyEq hx_ev, hgt.congr_of_eventuallyEq ht_ev, hpde⟩
  · exact absurd rfl hx0
  · rcases lt_trichotomy x t with hxt_lt | rfl | hxt_gt
    · have hx_ev : (fun y : ℝ ↦ g y t) =ᶠ[nhds x] fun y : ℝ ↦ (F₀ + F₁) (y - t) := by
        refine Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨hxpos, hxt_lt⟩) fun y hy ↦ ?_
        have hty : 0 < t - y := sub_pos.mpr hy.2
        simp [g, heavisideHalf_pos hy.1, heavisideZero_pos hty]
      have ht_ev : (fun τ : ℝ ↦ g x τ) =ᶠ[nhds t] fun τ : ℝ ↦ (F₀ + F₁) (x - τ) := by
        refine Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hxt_lt) fun τ hτ ↦ ?_
        have hτx : 0 < τ - x := sub_pos.mpr hτ
        simp [g, heavisideHalf_pos hxpos, heavisideZero_pos hτx]
      obtain ⟨gx, gt, hgx, hgt, hpde⟩ :=
        hasDerivAt_chiral_pair ((hF₀.add hF₁) (x - t)).hasDerivAt
      exact ⟨gx, gt, hgx.congr_of_eventuallyEq hx_ev, hgt.congr_of_eventuallyEq ht_ev, hpde⟩
    · exact absurd rfl hxt
    · have hx_ev : (fun y : ℝ ↦ g y t) =ᶠ[nhds x] fun y : ℝ ↦ F₀ (y - t) := by
        refine Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hxt_gt) fun y hy ↦ ?_
        have hty : t - y ≤ 0 := sub_nonpos.mpr (le_of_lt hy)
        simp [g, heavisideZero_nonpos hty]
      have ht_ev : (fun τ : ℝ ↦ g x τ) =ᶠ[nhds t] fun τ : ℝ ↦ F₀ (x - τ) := by
        refine Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hxt_gt) fun τ hτ ↦ ?_
        have hτx : τ - x ≤ 0 := sub_nonpos.mpr (le_of_lt hτ)
        simp [g, heavisideZero_nonpos hτx]
      obtain ⟨gx, gt, hgx, hgt, hpde⟩ := hasDerivAt_chiral_pair (hF₀ (x - t)).hasDerivAt
      exact ⟨gx, gt, hgx.congr_of_eventuallyEq hx_ev, hgt.congr_of_eventuallyEq ht_ev, hpde⟩

private lemma chiralStep_lead_matching (F₀ F₁ : ℝ → ℂ)
    (hF₀ : Continuous F₀) (hF₁ : Continuous F₁) {t : ℝ} (ht : 0 < t) :
    let g : ℝ → ℝ → ℂ := fun x τ ↦ F₀ (x - τ) + F₁ (x - τ) * heavisideZero (τ - x) * heavisideHalf x
    Filter.Tendsto (fun x : ℝ ↦ g x t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (F₀ (-t) + F₁ (-t))) ∧
      Filter.Tendsto (fun x : ℝ ↦ g x t) (nhdsWithin 0 (Set.Iio 0)) (nhds (F₀ (-t))) ∧
      g 0 t = (1 / 2 : ℂ) * ((F₀ (-t) + F₁ (-t)) + F₀ (-t)) := by
  intro g
  have hc0 : ContinuousAt (fun x : ℝ ↦ F₀ (x - t)) 0 :=
    hF₀.continuousAt.comp (continuous_id.sub continuous_const).continuousAt
  have hc1 : ContinuousAt (fun x : ℝ ↦ F₀ (x - t) + F₁ (x - t)) 0 :=
    hc0.add (hF₁.continuousAt.comp (continuous_id.sub continuous_const).continuousAt)
  refine ⟨?_, ?_, ?_⟩
  · have hlim : Filter.Tendsto (fun x : ℝ ↦ F₀ (x - t) + F₁ (x - t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (F₀ (-t) + F₁ (-t))) := by
      simpa using hc1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    refine hlim.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT ht) fun x hx ↦ ?_)
    have htx : 0 < t - x := sub_pos.mpr hx.2
    simp [g, heavisideHalf_pos hx.1, heavisideZero_pos htx]
  · have hlim : Filter.Tendsto (fun x : ℝ ↦ F₀ (x - t))
        (nhdsWithin 0 (Set.Iio 0)) (nhds (F₀ (-t))) := by
      simpa using hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))
    refine hlim.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ ?_)
    have hxneg : x < 0 := hx
    simp [g, heavisideHalf_neg hxneg]
  · simp only [g, zero_sub, sub_zero, heavisideZero_pos ht, heavisideHalf_zero]
    push_cast
    ring

private lemma chiralStep_isSol
    (dqd : DoubleQuantumDot) (ψ : OneElectronWavefunction)
    (F₀ F₁ : Fin 2 → ℝ → ℂ)
    (hlead : ∀ m x t, ψ.lead m x t =
      F₀ m (x - t) + F₁ m (x - t) * heavisideZero (t - x) * heavisideHalf x)
    (hF₀ : ∀ m, Differentiable ℝ (F₀ m))
    (hF₁ : ∀ m, Differentiable ℝ (F₁ m))
    (hmatch : ∀ t, 0 < t → ∀ m,
      F₁ m (-t) = -Complex.I * ∑ α : Fin 2, dqd.v m α * ψ.dot α t)
    (hdot : ∀ t, 0 < t → ∀ α,
      ∃ et : ℂ,
        HasDerivAt (ψ.dot α) et t ∧
        Complex.I * et =
          (dqd.epsD α : ℂ) * ψ.dot α t +
            (∑ m : Fin 2, star (dqd.v m α) * ψ.lead m 0 t) +
            dqd.vPrimeDot α * ψ.dot (otherDot α) t) :
    IsOneElectronSchrodingerSol dqd ψ where
  lead_pde t ht m x hx0 hxt := by
    simpa [hlead m] using chiralStep_lead_pde (F₀ m) (F₁ m) (hF₀ m) (hF₁ m) ht hx0 hxt
  lead_characteristic m x hx0 t _ a hxa _ := by
    simpa [hlead m] using chiralStep_characteristic (F₀ m) (F₁ m) hx0 hxa
  lead_matching t ht m := by
    obtain ⟨hgp, hgm, hmid⟩ :=
      chiralStep_lead_matching (F₀ m) (F₁ m) (hF₀ m).continuous (hF₁ m).continuous ht
    refine ⟨F₀ m (-t) + F₁ m (-t), F₀ m (-t), ?_, ?_, ?_, ?_⟩
    · simpa [hlead m] using hgp
    · simpa [hlead m] using hgm
    · rw [add_sub_cancel_left, hmatch t ht m]
    · simpa [hlead m] using hmid
  dot_ode := hdot

private lemma sum_star_v_mul_incident (dqd : DoubleQuantumDot) (l α : Fin 2) (c : ℂ) :
    (∑ m : Fin 2,
      star (dqd.v m α) * ((1 / Real.sqrt (2 * Real.pi)) * (if m = l then (1 : ℂ) else 0) * c)) =
      (1 / Real.sqrt (2 * Real.pi)) * star (dqd.v l α) * c := by
  fin_cases l <;> simp <;> ring

private lemma sum_star_v_mul_sum_v (dqd : DoubleQuantumDot) (e : Fin 2 → ℂ) (α : Fin 2) :
    (∑ m : Fin 2, star (dqd.v m α) * (∑ β : Fin 2, dqd.v m β * e β)) =
      2 * dqd.gamma α α * e α + 2 * dqd.gamma α (otherDot α) * e (otherDot α) := by
  simp only [gamma_eq, sum_fin2]
  fin_cases α <;> simp <;> ring

namespace DoubleQuantumDot

/-! ### Stationary one-electron scattering eigenstates -/

/-- Stationary quantum-dot amplitude $e_{\alpha, k}^{(\ell)}$ of the one-electron scattering
eigenstate for incoming channel $\ell \in \mathrm{Fin}\,2$, dot $\alpha \in \mathrm{Fin}\,2$, and
complex wavenumber $k \in \mathbb{C}$. -/
noncomputable def oneElectronStationaryDot
    (dqd : DoubleQuantumDot) (l α : Fin 2) (k : ℂ) : ℂ :=
  (1 / Real.sqrt (2 * Real.pi)) *
    (((k - (dqd.epsD (otherDot α) : ℂ) +
        Complex.I * dqd.gamma (otherDot α) (otherDot α)) * star (dqd.v l α) +
      (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
        star (dqd.v l (otherDot α))) /
      ((k - dqd.oneBodyResEnergy .pos) * (k - dqd.oneBodyResEnergy .neg)))

/-- Stationary lead wavefunction $g_{m, k}^{(\ell)}(x)$ of the one-electron scattering eigenstate
for incoming lead $\ell$, outgoing lead $m$, real wavenumber $k \in \mathbb{R}$, and position
$x \in \mathbb{R}$. -/
noncomputable def oneElectronStationaryLead
    (dqd : DoubleQuantumDot) (l m : Fin 2) (k x : ℝ) : ℂ :=
  (1 / Real.sqrt (2 * Real.pi)) *
    ((if m = l then (1 : ℂ) else 0) -
      Complex.I * Real.sqrt (2 * Real.pi) * heavisideHalf x *
        ∑ α : Fin 2, dqd.v m α * dqd.oneElectronStationaryDot l α k) *
    Complex.exp (Complex.I * k * x)

/-- Analytic continuation of the stationary one-electron scattering lead wavefunction
$g_{m, k}^{(\ell)}(x)$ to complex wavenumbers $k \in \mathbb{C}$. -/
noncomputable def oneElectronStationaryLeadComplex
    (dqd : DoubleQuantumDot) (l m : Fin 2) (k : ℂ) (x : ℝ) : ℂ :=
  (1 / Real.sqrt (2 * Real.pi)) *
    ((if m = l then (1 : ℂ) else 0) -
      Complex.I * Real.sqrt (2 * Real.pi) * heavisideHalf x *
        ∑ α : Fin 2, dqd.v m α * dqd.oneElectronStationaryDot l α k) *
    Complex.exp (Complex.I * k * x)

@[simp]
theorem oneElectronStationaryLeadComplex_ofReal
    (dqd : DoubleQuantumDot) (l m : Fin 2) (k x : ℝ) :
    dqd.oneElectronStationaryLeadComplex l m k x = dqd.oneElectronStationaryLead l m k x :=
  rfl

private theorem res_denom_eq (dqd : DoubleQuantumDot) (α : Fin 2) (k : ℂ) :
    (k - (dqd.epsD α : ℂ) + Complex.I * dqd.gamma α α) *
        (k - (dqd.epsD (otherDot α) : ℂ) + Complex.I * dqd.gamma (otherDot α) (otherDot α)) -
      (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
        (dqd.vPrimeDot (otherDot α) - Complex.I * dqd.gamma (otherDot α) α) =
      (k - dqd.oneBodyResEnergy .pos) * (k - dqd.oneBodyResEnergy .neg) := by
  have hdet := dqd.effectiveHamiltonian_charDet k
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    ↓reduceIte, mul_one, zero_ne_one, mul_zero, zero_sub, one_ne_zero] at hdet
  have h00 : dqd.effectiveHamiltonian 0 0 = (dqd.epsD 0 : ℂ) - Complex.I * dqd.gamma 0 0 :=
    dqd.effectiveHamiltonian_diag 0
  have h11 : dqd.effectiveHamiltonian 1 1 = (dqd.epsD 1 : ℂ) - Complex.I * dqd.gamma 1 1 :=
    dqd.effectiveHamiltonian_diag 1
  have h01 : dqd.effectiveHamiltonian 0 1 = dqd.vPrimeDot 0 - Complex.I * dqd.gamma 0 1 := by
    simp
  have h10 : dqd.effectiveHamiltonian 1 0 = dqd.vPrimeDot 1 - Complex.I * dqd.gamma 1 0 := by
    simp
  rw [h00, h11, h01, h10] at hdet
  rw [← hdet]
  fin_cases α <;> simp <;> ring

/-- Stationary quantum-dot scattering equation
$(k - \epsilon_{\mathrm{d}\alpha} + \mathrm{i}\Gamma_{\alpha\alpha}) e_{\alpha, k}^{(\ell)} -
(v'_\alpha - \mathrm{i}\Gamma_{\alpha\overline{\alpha}}) e_{\overline{\alpha}, k}^{(\ell)} =
\frac{1}{\sqrt{2\pi}} v_{\ell\alpha}^*$ whenever
$(k - E_R^{(1)+})(k - E_R^{(1)-}) \neq 0$. -/
theorem oneElectronStationaryDot_eq
    (dqd : DoubleQuantumDot) (l α : Fin 2) (k : ℂ)
    (hk : (k - dqd.oneBodyResEnergy .pos) * (k - dqd.oneBodyResEnergy .neg) ≠ 0) :
    (k - (dqd.epsD α : ℂ) + Complex.I * dqd.gamma α α) * dqd.oneElectronStationaryDot l α k -
      (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
        dqd.oneElectronStationaryDot l (otherDot α) k =
      (1 / Real.sqrt (2 * Real.pi)) * star (dqd.v l α) := by
  set D : ℂ := (k - dqd.oneBodyResEnergy .pos) * (k - dqd.oneBodyResEnergy .neg)
  simp only [oneElectronStationaryDot, otherDot_otherDot]
  have hden := res_denom_eq dqd α k
  have hnum :
      (k - (dqd.epsD α : ℂ) + Complex.I * dqd.gamma α α) *
          ((k - (dqd.epsD (otherDot α) : ℂ) +
              Complex.I * dqd.gamma (otherDot α) (otherDot α)) * star (dqd.v l α) +
            (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
              star (dqd.v l (otherDot α))) -
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          ((k - (dqd.epsD α : ℂ) + Complex.I * dqd.gamma α α) * star (dqd.v l (otherDot α)) +
            (dqd.vPrimeDot (otherDot α) - Complex.I * dqd.gamma (otherDot α) α) *
              star (dqd.v l α)) =
        D * star (dqd.v l α) := by
    linear_combination star (dqd.v l α) * hden
  calc
    _ = (1 / Real.sqrt (2 * Real.pi)) *
          (((k - (dqd.epsD α : ℂ) + Complex.I * dqd.gamma α α) *
              ((k - (dqd.epsD (otherDot α) : ℂ) +
                  Complex.I * dqd.gamma (otherDot α) (otherDot α)) * star (dqd.v l α) +
                (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
                  star (dqd.v l (otherDot α))) -
            (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
              ((k - (dqd.epsD α : ℂ) + Complex.I * dqd.gamma α α) *
                  star (dqd.v l (otherDot α)) +
                (dqd.vPrimeDot (otherDot α) - Complex.I * dqd.gamma (otherDot α) α) *
                  star (dqd.v l α))) / D) := by
        ring
    _ = (1 / Real.sqrt (2 * Real.pi)) * ((D * star (dqd.v l α)) / D) := by
        rw [hnum]
    _ = (1 / Real.sqrt (2 * Real.pi)) * star (dqd.v l α) := by
        rw [mul_div_cancel_left₀ _ hk]

/-- For real wavenumbers $k \in \mathbb{R}$, the stationary dot equation holds unconditionally
whenever $|\mathrm{Re}(\eta)| / 2 < \overline{\Gamma}$. -/
theorem oneElectronStationaryDot_eq_of_lt_gammaBar
    (dqd : DoubleQuantumDot) (hdecay : |dqd.eta.re| / 2 < dqd.gammaBar)
    (l α : Fin 2) (k : ℝ) :
    ((k : ℂ) - (dqd.epsD α : ℂ) + Complex.I * dqd.gamma α α) *
        dqd.oneElectronStationaryDot l α k -
      (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
        dqd.oneElectronStationaryDot l (otherDot α) k =
      (1 / Real.sqrt (2 * Real.pi)) * star (dqd.v l α) :=
  dqd.oneElectronStationaryDot_eq l α k
    (mul_ne_zero (dqd.sub_oneBodyResEnergy_ne_zero_of_lt_gammaBar .pos k hdecay)
      (dqd.sub_oneBodyResEnergy_ne_zero_of_lt_gammaBar .neg k hdecay))

/-- Junction jump and midpoint conditions at $x = 0$ for the stationary one-electron scattering lead
wavefunction $g_{m, k}^{(\ell)}(x)$. -/
theorem oneElectronStationaryLead_matching
    (dqd : DoubleQuantumDot) (l m : Fin 2) (k : ℝ) :
    ∃ gPlus gMinus : ℂ,
      Filter.Tendsto (fun x : ℝ ↦ dqd.oneElectronStationaryLead l m k x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds gPlus) ∧
      Filter.Tendsto (fun x : ℝ ↦ dqd.oneElectronStationaryLead l m k x)
        (nhdsWithin 0 (Set.Iio 0)) (nhds gMinus) ∧
      gPlus - gMinus =
        -Complex.I * ∑ α : Fin 2, dqd.v m α * dqd.oneElectronStationaryDot l α k ∧
      dqd.oneElectronStationaryLead l m k 0 = (1 / 2 : ℂ) * (gPlus + gMinus) := by
  set inc : ℂ := ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (if m = l then (1 : ℂ) else 0)
  set scat : ℂ := -Complex.I * ∑ α : Fin 2, dqd.v m α * dqd.oneElectronStationaryDot l α k
  refine ⟨inc + scat, inc, ?_, ?_, ?_, ?_⟩
  · have hc : ContinuousAt (fun x : ℝ ↦ (inc + scat) * Complex.exp (Complex.I * k * (x : ℂ))) 0 :=
      continuousAt_const.mul (hasDerivAt_cexp_mul_ofReal (Complex.I * k) 0).continuousAt
    have hlim : Filter.Tendsto
        (fun x : ℝ ↦ (inc + scat) * Complex.exp (Complex.I * k * (x : ℂ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (inc + scat)) := by
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    refine hlim.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ ?_)
    have hxpos : 0 < x := hx
    simp only [oneElectronStationaryLead, heavisideHalf_pos hxpos, Complex.ofReal_one, mul_one]
    congr 1
    dsimp only [inc, scat]
    push_cast
    linear_combination
      Complex.I * (∑ α : Fin 2, dqd.v m α * dqd.oneElectronStationaryDot l α k) *
        inv_sqrt_two_pi_mul
  · have hc : ContinuousAt (fun x : ℝ ↦ inc * Complex.exp (Complex.I * k * (x : ℂ))) 0 :=
      continuousAt_const.mul (hasDerivAt_cexp_mul_ofReal (Complex.I * k) 0).continuousAt
    have hlim : Filter.Tendsto
        (fun x : ℝ ↦ inc * Complex.exp (Complex.I * k * (x : ℂ)))
        (nhdsWithin 0 (Set.Iio 0)) (nhds inc) := by
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))
    refine hlim.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ ?_)
    have hxneg : x < 0 := hx
    simp [oneElectronStationaryLead, heavisideHalf_neg hxneg, inc]
  · ring
  · simp only [oneElectronStationaryLead, heavisideHalf_zero, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one]
    dsimp only [inc, scat]
    push_cast
    linear_combination
      -(2⁻¹ : ℂ) * Complex.I *
        (∑ α : Fin 2, dqd.v m α * dqd.oneElectronStationaryDot l α k) *
        inv_sqrt_two_pi_mul

/-- Spatial Schrödinger equation $\frac{1}{\mathrm{i}} \partial_x g_{m, k}^{(\ell)}(x) =
k g_{m, k}^{(\ell)}(x)$ away from $x = 0$. -/
theorem oneElectronStationaryLead_ode
    (dqd : DoubleQuantumDot) (l m : Fin 2) (k : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ dqd.oneElectronStationaryLead l m k y)
      (Complex.I * k * dqd.oneElectronStationaryLead l m k x) x := by
  set c : ℂ :=
    (1 / Real.sqrt (2 * Real.pi)) *
      ((if m = l then (1 : ℂ) else 0) -
        Complex.I * Real.sqrt (2 * Real.pi) * heavisideHalf x *
          ∑ α : Fin 2, dqd.v m α * dqd.oneElectronStationaryDot l α k)
  have hderiv : HasDerivAt (fun y : ℝ ↦ c * Complex.exp (Complex.I * k * (y : ℂ)))
      (Complex.I * k * (c * Complex.exp (Complex.I * k * (x : ℂ)))) x := by
    convert (hasDerivAt_cexp_mul_ofReal (Complex.I * k) x).const_mul c using 1
    ring
  have hev : (fun y : ℝ ↦ dqd.oneElectronStationaryLead l m k y) =ᶠ[nhds x]
      fun y : ℝ ↦ c * Complex.exp (Complex.I * k * (y : ℂ)) := by
    rcases lt_or_gt_of_ne hx with hxneg | hxpos
    · filter_upwards [eventuallyEq_heavisideHalf_of_neg hxneg] with y hy
      simp [oneElectronStationaryLead, c, hy, heavisideHalf_neg hxneg]
    · filter_upwards [eventuallyEq_heavisideHalf_of_pos hxpos] with y hy
      simp [oneElectronStationaryLead, c, hy, heavisideHalf_pos hxpos]
  exact hderiv.congr_of_eventuallyEq hev

/-- Time-independent dot Schrödinger equation
$(k - \epsilon_{\mathrm{d}\alpha}) e_{\alpha, k}^{(\ell)} - v'_\alpha
e_{\overline{\alpha}, k}^{(\ell)} = \sum_m v_{m\alpha}^* g_{m, k}^{(\ell)}(0)$. -/
theorem oneElectronStationaryDot_timeIndep_eq
    (dqd : DoubleQuantumDot) (l α : Fin 2) (k : ℝ)
    (hk : ((k : ℂ) - dqd.oneBodyResEnergy .pos) * ((k : ℂ) - dqd.oneBodyResEnergy .neg) ≠ 0) :
    ((k : ℂ) - (dqd.epsD α : ℂ)) * dqd.oneElectronStationaryDot l α k -
      dqd.vPrimeDot α * dqd.oneElectronStationaryDot l (otherDot α) k =
      ∑ m : Fin 2, star (dqd.v m α) * dqd.oneElectronStationaryLead l m k 0 := by
  have heq := dqd.oneElectronStationaryDot_eq l α k hk
  have hlead : ∀ m : Fin 2, dqd.oneElectronStationaryLead l m k 0 =
      ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (if m = l then (1 : ℂ) else 0) -
        (1 / 2 : ℂ) * Complex.I * ∑ β : Fin 2, dqd.v m β * dqd.oneElectronStationaryDot l β k := by
    intro m
    simp only [oneElectronStationaryLead, heavisideHalf_zero, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one]
    push_cast
    linear_combination
      -(2⁻¹ : ℂ) * Complex.I *
        (∑ β : Fin 2, dqd.v m β * dqd.oneElectronStationaryDot l β k) *
        inv_sqrt_two_pi_mul
  have hterm : ∀ m : Fin 2,
      star (dqd.v m α) * dqd.oneElectronStationaryLead l m k 0 =
        star (dqd.v m α) *
            ((1 / Real.sqrt (2 * Real.pi)) * (if m = l then (1 : ℂ) else 0) * 1) -
          (1 / 2 : ℂ) * Complex.I *
            (star (dqd.v m α) * ∑ β : Fin 2, dqd.v m β * dqd.oneElectronStationaryDot l β k) := by
    intro m
    rw [hlead m]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_star_v_mul_incident, sum_star_v_mul_sum_v]
  linear_combination heq

/-! ### Time-evolving one-electron scattering states ($\eta \neq 0$) -/

/-- Time-evolving one-electron scattering lead wavefunction $g_{m, k}^{(\ell)}(x, t)$ for
$\eta \neq 0$. -/
noncomputable def oneElectronScatteringLead
    (dqd : DoubleQuantumDot) (l : Fin 2) (k : ℝ) (m : Fin 2) (x t : ℝ) : ℂ :=
  (1 / Real.sqrt (2 * Real.pi)) * (if m = l then (1 : ℂ) else 0) *
      Complex.exp (Complex.I * k * (x - t)) +
    (∑ α : Fin 2, ∑ s : BranchSign,
      dqd.oneElectronStationaryDot l α k * dqd.couplingY m (otherDot α) s.flip *
        (Complex.exp (Complex.I * k * (x - t)) -
          Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (x - t)))) *
      heavisideZero (t - x) * heavisideHalf x

/-- Time-evolving one-electron scattering quantum-dot amplitude $e_{\alpha, k}^{(\ell)}(t)$ for
$\eta \neq 0$. -/
noncomputable def oneElectronScatteringDot
    (dqd : DoubleQuantumDot) (l : Fin 2) (k : ℝ) (α : Fin 2) (t : ℝ) : ℂ :=
  dqd.oneElectronStationaryDot l α k * Complex.exp (-Complex.I * k * t) +
    ∑ s : BranchSign, (1 / dqd.etaSigned s) *
      (dqd.lambda α s.flip * dqd.oneElectronStationaryDot l α k +
        Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          dqd.oneElectronStationaryDot l (otherDot α) k) *
      Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * t)

/-- Time-evolving one-electron scattering wavefunction $(g_{m, k}^{(\ell)}, e_{\alpha, k}^{(\ell)})$
for $\eta \neq 0$. -/
noncomputable def oneElectronScatteringWavefunction
    (dqd : DoubleQuantumDot) (l : Fin 2) (k : ℝ) : OneElectronWavefunction where
  lead := dqd.oneElectronScatteringLead l k
  dot := dqd.oneElectronScatteringDot l k

private theorem sum_stationaryDot_mul_couplingY_eq
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (l m : Fin 2) (k x t : ℝ) :
    (∑ α : Fin 2, ∑ s : BranchSign,
      dqd.oneElectronStationaryDot l α k * dqd.couplingY m (otherDot α) s.flip *
        (Complex.exp (Complex.I * k * (x - t)) -
          Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (x - t)))) =
      -Complex.I * ∑ α : Fin 2, dqd.v m α * dqd.oneElectronScatteringDot l k α (t - x) := by
  have hinc :
      (∑ α : Fin 2, ∑ s : BranchSign,
        dqd.oneElectronStationaryDot l α k * dqd.couplingY m (otherDot α) s.flip *
          Complex.exp (Complex.I * k * (x - t))) =
        -Complex.I * ∑ α : Fin 2, dqd.v m α *
          (dqd.oneElectronStationaryDot l α k *
            Complex.exp (-Complex.I * k * (t - x))) := by
    have hbranch : ∀ α : Fin 2,
        (∑ s : BranchSign, dqd.couplingY m (otherDot α) s.flip) = -Complex.I * dqd.v m α := by
      intro α
      have hflip : (∑ s : BranchSign, dqd.couplingY m (otherDot α) s.flip) =
          ∑ s : BranchSign, dqd.couplingY m (otherDot α) s := by
        rw [sum_branchSign, sum_branchSign, add_comm]
        rfl
      rw [hflip]
      simpa [otherDot_otherDot] using dqd.sum_couplingY m (otherDot α) hη
    have hexp : Complex.exp (Complex.I * k * ((x : ℂ) - t)) =
        Complex.exp (-Complex.I * k * ((t : ℂ) - x)) := by
      congr 1
      ring
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_fin2, hbranch 0, hbranch 1, hexp]
    ring
  have hres :
      (∑ α : Fin 2, ∑ s : BranchSign,
        dqd.oneElectronStationaryDot l α k * dqd.couplingY m (otherDot α) s.flip *
          Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (x - t))) =
        Complex.I * ∑ α : Fin 2, dqd.v m α *
          (∑ s : BranchSign, (1 / dqd.etaSigned s) *
            (dqd.lambda α s.flip * dqd.oneElectronStationaryDot l α k +
              Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
                dqd.oneElectronStationaryDot l (otherDot α) k) *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * (t - x))) := by
    have hlam0 : dqd.lambda 1 .pos = -dqd.lambda 0 .neg := by
      simpa [otherDot_zero] using dqd.lambda_otherDot 0 .pos
    have hlam2 : dqd.lambda 1 .neg = -dqd.lambda 0 .pos := by
      simpa [otherDot_zero] using dqd.lambda_otherDot 0 .neg
    have hexp : ∀ s : BranchSign,
        Complex.exp (Complex.I * dqd.oneBodyResEnergy s * ((x : ℂ) - t)) =
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * ((t : ℂ) - x)) := by
      intro s
      congr 1
      ring
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      rw [pow_succ, Complex.I_sq]
      ring
    rw [sum_fin2, sum_branchSign, sum_branchSign]
    simp only [otherDot_zero, otherDot_one, BranchSign.flip_pos, BranchSign.flip_neg,
      couplingY_eq, etaSigned_pos, etaSigned_neg, hlam0, hlam2, hexp .pos, hexp .neg,
      sum_fin2, sum_branchSign]
    ring_nf
    simp only [Complex.I_sq, hI3]
    ring
  have hsplit :
      (∑ α : Fin 2, ∑ s : BranchSign,
        dqd.oneElectronStationaryDot l α k * dqd.couplingY m (otherDot α) s.flip *
          (Complex.exp (Complex.I * k * (x - t)) -
            Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (x - t)))) =
        (∑ α : Fin 2, ∑ s : BranchSign,
          dqd.oneElectronStationaryDot l α k * dqd.couplingY m (otherDot α) s.flip *
            Complex.exp (Complex.I * k * (x - t))) -
        (∑ α : Fin 2, ∑ s : BranchSign,
          dqd.oneElectronStationaryDot l α k * dqd.couplingY m (otherDot α) s.flip *
            Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (x - t))) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit, hinc, hres]
  simp only [oneElectronScatteringDot, Complex.ofReal_sub, mul_add, Finset.sum_add_distrib]
  ring

/-- Delayed-dot representation of the time-evolving one-electron scattering lead wavefunction:
$g_{m, k}^{(\ell)}(x, t) = \frac{1}{\sqrt{2\pi}} \delta_{m, \ell} \e^{\mathrm{i} k (x - t)} -
\mathrm{i} \tilde{\theta}(t - x)\theta(x) \sum_\alpha v_{m\alpha} e_{\alpha, k}^{(\ell)}(t - x)$
when $\eta \neq 0$. -/
theorem oneElectronScatteringLead_eq_dot_delay
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (l : Fin 2) (k : ℝ) (m : Fin 2) (x t : ℝ) :
    dqd.oneElectronScatteringLead l k m x t =
      (1 / Real.sqrt (2 * Real.pi)) * (if m = l then (1 : ℂ) else 0) *
          Complex.exp (Complex.I * k * (x - t)) -
        Complex.I * (∑ α : Fin 2, dqd.v m α * dqd.oneElectronScatteringDot l k α (t - x)) *
          heavisideZero (t - x) * heavisideHalf x := by
  rw [oneElectronScatteringLead, sum_stationaryDot_mul_couplingY_eq dqd hη l m k x t]
  ring

/-- Initial conditions at $t = 0$ for `oneElectronScatteringWavefunction`:
$g_{m, k}^{(\ell)}(x, 0) = \frac{1}{\sqrt{2\pi}} \delta_{m, \ell} \e^{\mathrm{i} k x}$ for all
$x \in \mathbb{R}$ and $e_{\alpha, k}^{(\ell)}(0) = 0$ when $\eta \neq 0$. -/
theorem oneElectronScatteringWavefunction_initial
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (l : Fin 2) (k : ℝ) :
    (∀ m : Fin 2, ∀ x : ℝ,
      (dqd.oneElectronScatteringWavefunction l k).lead m x 0 =
        (1 / Real.sqrt (2 * Real.pi)) * (if m = l then (1 : ℂ) else 0) *
          Complex.exp (Complex.I * k * x)) ∧
      (∀ α : Fin 2, (dqd.oneElectronScatteringWavefunction l k).dot α 0 = 0) := by
  refine ⟨fun m x ↦ ?_, fun α ↦ ?_⟩
  · simp only [oneElectronScatteringWavefunction, oneElectronScatteringLead, sub_zero,
      Complex.ofReal_zero]
    rcases le_or_gt 0 x with hx | hx
    · have hnx : -x ≤ 0 := neg_nonpos.mpr hx
      rw [zero_sub, heavisideZero_nonpos hnx]
      simp
    · simp [heavisideHalf_neg hx]
  · simp only [oneElectronScatteringWavefunction, oneElectronScatteringDot, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one, sum_branchSign, etaSigned_pos, etaSigned_neg,
      BranchSign.flip_pos, BranchSign.flip_neg, one_div]
    have hsub : dqd.lambda α .neg - dqd.lambda α .pos = -dqd.eta := by
      have h := dqd.lambda_sub_flip α .pos
      simp only [BranchSign.flip_pos, etaSigned_pos] at h
      linear_combination -h
    have hinv : dqd.eta⁻¹ * dqd.eta = 1 := inv_mul_cancel₀ hη
    linear_combination (dqd.oneElectronStationaryDot l α k * dqd.eta⁻¹) * hsub -
      dqd.oneElectronStationaryDot l α k * hinv

private theorem oneElectronScatteringDot_branch_coeff_eq_res
    (dqd : DoubleQuantumDot) (l : Fin 2) (k : ℝ) (s : BranchSign) (α : Fin 2) :
    (1 / dqd.etaSigned s) *
        (dqd.lambda α s.flip * dqd.oneElectronStationaryDot l α k +
          Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            dqd.oneElectronStationaryDot l (otherDot α) k) =
      -dqd.oneBodyStationaryResDot (fun γ ↦ dqd.oneElectronStationaryDot l γ k) s α := by
  rw [oneBodyStationaryResDot_eq, etaSigned_flip]
  ring

private theorem sum_star_v_mul_lead_zero
    (dqd : DoubleQuantumDot) (l α : Fin 2) (k t : ℝ)
    (lead : Fin 2 → ℝ → ℝ → ℂ) (dot : Fin 2 → ℝ → ℂ)
    (hg0 : ∀ m : Fin 2,
      lead m 0 t =
        (1 / Real.sqrt (2 * Real.pi)) * (if m = l then (1 : ℂ) else 0) *
            Complex.exp ((-Complex.I * k) * (t : ℂ)) -
          (1 / 2 : ℂ) * Complex.I * ∑ β : Fin 2, dqd.v m β * dot β t) :
    (∑ m : Fin 2, star (dqd.v m α) * lead m 0 t) =
      (1 / Real.sqrt (2 * Real.pi)) * star (dqd.v l α) *
          Complex.exp ((-Complex.I * k) * (t : ℂ)) -
        Complex.I * dqd.gamma α α * dot α t -
        Complex.I * dqd.gamma α (otherDot α) * dot (otherDot α) t := by
  have hterm : ∀ m : Fin 2,
      star (dqd.v m α) * lead m 0 t =
        star (dqd.v m α) * ((1 / Real.sqrt (2 * Real.pi)) *
            (if m = l then (1 : ℂ) else 0) * Complex.exp ((-Complex.I * k) * (t : ℂ))) -
          (1 / 2 : ℂ) * Complex.I *
            (star (dqd.v m α) * ∑ β : Fin 2, dqd.v m β * dot β t) := by
    intro m
    rw [hg0 m]
    ring
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_star_v_mul_incident, sum_star_v_mul_sum_v]
  ring

/-- For $\eta \neq 0$ and $(k : \mathbb{C}) \neq E_R^{(1)\pm}$,
`dqd.oneElectronScatteringWavefunction l k` solves the one-electron time-dependent Schrödinger
equation. -/
theorem oneElectronScatteringWavefunction_isSol
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (l : Fin 2) (k : ℝ)
    (hkPos : (k : ℂ) ≠ dqd.oneBodyResEnergy .pos)
    (hkNeg : (k : ℂ) ≠ dqd.oneBodyResEnergy .neg) :
    IsOneElectronSchrodingerSol dqd (dqd.oneElectronScatteringWavefunction l k) := by
  set F₀ : Fin 2 → ℝ → ℂ := fun m u ↦
    (1 / Real.sqrt (2 * Real.pi)) * (if m = l then (1 : ℂ) else 0) *
      Complex.exp (Complex.I * k * u)
  set F₁ : Fin 2 → ℝ → ℂ := fun m u ↦
    ∑ α : Fin 2, ∑ s : BranchSign,
      dqd.oneElectronStationaryDot l α k * dqd.couplingY m (otherDot α) s.flip *
        (Complex.exp (Complex.I * k * u) - Complex.exp (Complex.I * dqd.oneBodyResEnergy s * u))
  refine chiralStep_isSol dqd (dqd.oneElectronScatteringWavefunction l k) F₀ F₁
    (fun m x t ↦ by simp [oneElectronScatteringWavefunction, oneElectronScatteringLead, F₀, F₁,
      Complex.ofReal_sub])
    (fun m ↦ (differentiable_cexp_mul_ofReal (Complex.I * k)).const_mul _)
    (fun m ↦ Differentiable.fun_sum fun α _ ↦ Differentiable.fun_sum fun s _ ↦
      ((differentiable_cexp_mul_ofReal (Complex.I * k)).sub
        (differentiable_cexp_mul_ofReal (Complex.I * dqd.oneBodyResEnergy s))).const_mul _)
    (fun t _ m ↦ by
      simpa [F₁, Complex.ofReal_neg, Complex.ofReal_sub, oneElectronScatteringWavefunction] using
        sum_stationaryDot_mul_couplingY_eq dqd hη l m k 0 t)
    ?_
  intro t ht α
  set C : Fin 2 → BranchSign → ℂ := fun β s ↦
    (1 / dqd.etaSigned s) *
      (dqd.lambda β s.flip * dqd.oneElectronStationaryDot l β k +
        Complex.I * (dqd.vPrimeDot β - Complex.I * dqd.gamma β (otherDot β)) *
          dqd.oneElectronStationaryDot l (otherDot β) k)
  have hdot_eq : ∀ β, (fun τ : ℝ ↦ dqd.oneElectronScatteringDot l k β τ) =
      fun τ : ℝ ↦
        dqd.oneElectronStationaryDot l β k * Complex.exp ((-Complex.I * k) * (τ : ℂ)) +
          (C β .pos * Complex.exp ((-Complex.I * dqd.oneBodyResEnergy .pos) * (τ : ℂ)) +
            C β .neg * Complex.exp ((-Complex.I * dqd.oneBodyResEnergy .neg) * (τ : ℂ))) := by
    intro β
    ext τ
    simp only [oneElectronScatteringDot, sum_branchSign, C, mul_assoc]
  have hderiv : HasDerivAt (fun τ : ℝ ↦ (dqd.oneElectronScatteringWavefunction l k).dot α τ)
      (dqd.oneElectronStationaryDot l α k *
          ((-Complex.I * k) * Complex.exp ((-Complex.I * k) * (t : ℂ))) +
        (C α .pos * ((-Complex.I * dqd.oneBodyResEnergy .pos) *
            Complex.exp ((-Complex.I * dqd.oneBodyResEnergy .pos) * (t : ℂ))) +
          C α .neg * ((-Complex.I * dqd.oneBodyResEnergy .neg) *
            Complex.exp ((-Complex.I * dqd.oneBodyResEnergy .neg) * (t : ℂ))))) t := by
    have h0 := (hasDerivAt_cexp_mul_ofReal (-Complex.I * k) t).const_mul
      (dqd.oneElectronStationaryDot l α k)
    have hp := (hasDerivAt_cexp_mul_ofReal (-Complex.I * dqd.oneBodyResEnergy .pos) t).const_mul
      (C α .pos)
    have hn := (hasDerivAt_cexp_mul_ofReal (-Complex.I * dqd.oneBodyResEnergy .neg) t).const_mul
      (C α .neg)
    change HasDerivAt (fun τ : ℝ ↦ dqd.oneElectronScatteringDot l k α τ) _ t
    rw [hdot_eq α]
    exact h0.add (hp.add hn)
  refine ⟨_, hderiv, ?_⟩
  have hlead_sum := sum_star_v_mul_lead_zero dqd l α k t
    (dqd.oneElectronScatteringWavefunction l k).lead
    (dqd.oneElectronScatteringDot l k) fun m ↦ by
      change dqd.oneElectronScatteringLead l k m 0 t = _
      rw [oneElectronScatteringLead_eq_dot_delay dqd hη l k m 0 t]
      simp only [sub_zero, heavisideZero_pos ht, heavisideHalf_zero, Complex.ofReal_one]
      push_cast
      have hexp : Complex.exp (Complex.I * (k : ℂ) * ((0 : ℂ) - (t : ℂ))) =
          Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) := by congr 1; ring
      rw [hexp]; ring
  have hk_prod :
      ((k : ℂ) - dqd.oneBodyResEnergy .pos) *
        ((k : ℂ) - dqd.oneBodyResEnergy .neg) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hkPos) (sub_ne_zero.mpr hkNeg)
  have hstat := dqd.oneElectronStationaryDot_eq l α k hk_prod
  have hbranch : ∀ s : BranchSign,
      dqd.oneBodyResEnergy s * C α s =
        ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * C α s +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * C (otherDot α) s := by
    intro s
    have hC0 := oneElectronScatteringDot_branch_coeff_eq_res dqd l k s α
    have hC1 := oneElectronScatteringDot_branch_coeff_eq_res dqd l k s (otherDot α)
    have hE := dqd.oneBodyResEnergy_eq_lambda α s
    have hrat :=
      dqd.oneBodyStationaryResDot_ratio (fun γ ↦ dqd.oneElectronStationaryDot l γ k) s α
    change C α s = _ at hC0
    change C (otherDot α) s = _ at hC1
    rw [hC0, hC1]
    linear_combination -hrat -
      dqd.oneBodyStationaryResDot (fun γ ↦ dqd.oneElectronStationaryDot l γ k) s α * hE
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hdot_α := congr_fun (hdot_eq α) t
  have hdot_other := congr_fun (hdot_eq (otherDot α)) t
  change Complex.I * _ =
    (dqd.epsD α : ℂ) * dqd.oneElectronScatteringDot l k α t +
      (∑ m : Fin 2, star (dqd.v m α) * (dqd.oneElectronScatteringWavefunction l k).lead m 0 t) +
      dqd.vPrimeDot α * dqd.oneElectronScatteringDot l k (otherDot α) t
  rw [hlead_sum, hdot_α, hdot_other]
  linear_combination Complex.exp ((-Complex.I * k) * (t : ℂ)) * hstat +
    Complex.exp ((-Complex.I * dqd.oneBodyResEnergy .pos) * (t : ℂ)) * hbranch .pos +
    Complex.exp ((-Complex.I * dqd.oneBodyResEnergy .neg) * (t : ℂ)) * hbranch .neg -
    (k * dqd.oneElectronStationaryDot l α k * Complex.exp ((-Complex.I * k) * (t : ℂ)) +
      dqd.oneBodyResEnergy .pos * C α .pos *
        Complex.exp ((-Complex.I * dqd.oneBodyResEnergy .pos) * (t : ℂ)) +
      dqd.oneBodyResEnergy .neg * C α .neg *
        Complex.exp ((-Complex.I * dqd.oneBodyResEnergy .neg) * (t : ℂ))) * hI2

/-- Physical corollary: when $\eta \neq 0$ and $|\mathrm{Re}(\eta)| / 2 < \overline{\Gamma}$,
`dqd.oneElectronScatteringWavefunction l k` solves the one-electron time-dependent Schrödinger
equation for every real wavenumber $k \in \mathbb{R}$. -/
theorem oneElectronScatteringWavefunction_isSol_of_lt_gammaBar
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0)
    (hdecay : |dqd.eta.re| / 2 < dqd.gammaBar) (l : Fin 2) (k : ℝ) :
    IsOneElectronSchrodingerSol dqd (dqd.oneElectronScatteringWavefunction l k) :=
  dqd.oneElectronScatteringWavefunction_isSol hη l k
    (dqd.oneBodyResEnergy_ne_of_lt_gammaBar .pos k hdecay).symm
    (dqd.oneBodyResEnergy_ne_of_lt_gammaBar .neg k hdecay).symm

/-! ### Time-evolving one-electron scattering states at exceptional points ($\eta = 0$) -/

/-- Exceptional-point ($\eta = 0$) time-evolving one-electron scattering lead wavefunction
$g_{m, k}^{(\ell)}(x, t)$. -/
noncomputable def oneElectronScatteringLeadEP
    (dqd : DoubleQuantumDot) (l : Fin 2) (k : ℝ) (m : Fin 2) (x t : ℝ) : ℂ :=
  (1 / Real.sqrt (2 * Real.pi)) * (if m = l then (1 : ℂ) else 0) *
      Complex.exp (Complex.I * k * (x - t)) -
    Complex.I *
      (∑ α : Fin 2, dqd.v m α *
        (dqd.oneElectronStationaryDot l α k * Complex.exp (Complex.I * k * (x - t)) +
          ((dqd.lambdaZero α * dqd.oneElectronStationaryDot l α k +
              Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
                dqd.oneElectronStationaryDot l (otherDot α) k) * (t - x) -
            dqd.oneElectronStationaryDot l α k) *
            Complex.exp (Complex.I * dqd.oneBodyResEnergyZero * (x - t)))) *
      heavisideZero (t - x) * heavisideHalf x

/-- Exceptional-point ($\eta = 0$) time-evolving one-electron scattering quantum-dot amplitude
$e_{\alpha, k}^{(\ell)}(t)$. -/
noncomputable def oneElectronScatteringDotEP
    (dqd : DoubleQuantumDot) (l : Fin 2) (k : ℝ) (α : Fin 2) (t : ℝ) : ℂ :=
  dqd.oneElectronStationaryDot l α k * Complex.exp (-Complex.I * k * t) +
    ((dqd.lambdaZero α * dqd.oneElectronStationaryDot l α k +
        Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          dqd.oneElectronStationaryDot l (otherDot α) k) * t -
      dqd.oneElectronStationaryDot l α k) *
      Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * t)

/-- Exceptional-point ($\eta = 0$) time-evolving one-electron scattering wavefunction. -/
noncomputable def oneElectronScatteringWavefunctionEP
    (dqd : DoubleQuantumDot) (l : Fin 2) (k : ℝ) : OneElectronWavefunction where
  lead := dqd.oneElectronScatteringLeadEP l k
  dot := dqd.oneElectronScatteringDotEP l k

/-- Delayed-dot representation of `oneElectronScatteringLeadEP`. -/
theorem oneElectronScatteringLeadEP_eq_dot_delay
    (dqd : DoubleQuantumDot) (l : Fin 2) (k : ℝ) (m : Fin 2) (x t : ℝ) :
    dqd.oneElectronScatteringLeadEP l k m x t =
      (1 / Real.sqrt (2 * Real.pi)) * (if m = l then (1 : ℂ) else 0) *
          Complex.exp (Complex.I * k * (x - t)) -
        Complex.I * (∑ α : Fin 2, dqd.v m α * dqd.oneElectronScatteringDotEP l k α (t - x)) *
          heavisideZero (t - x) * heavisideHalf x := by
  simp only [oneElectronScatteringLeadEP, oneElectronScatteringDotEP, Complex.ofReal_sub]
  congr 1
  congr 1
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hk_exp : Complex.exp (Complex.I * (k : ℂ) * ((x : ℂ) - t)) =
      Complex.exp (-Complex.I * (k : ℂ) * ((t : ℂ) - x)) := by
    congr 1
    ring
  have hE_exp : Complex.exp (Complex.I * dqd.oneBodyResEnergyZero * ((x : ℂ) - t)) =
      Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * ((t : ℂ) - x)) := by
    congr 1
    ring
  rw [hk_exp, hE_exp]

/-- Initial conditions at $t = 0$ for `oneElectronScatteringWavefunctionEP`. -/
theorem oneElectronScatteringWavefunctionEP_initial
    (dqd : DoubleQuantumDot) (l : Fin 2) (k : ℝ) :
    (∀ m : Fin 2, ∀ x : ℝ,
      (dqd.oneElectronScatteringWavefunctionEP l k).lead m x 0 =
        (1 / Real.sqrt (2 * Real.pi)) * (if m = l then (1 : ℂ) else 0) *
          Complex.exp (Complex.I * k * x)) ∧
      (∀ α : Fin 2, (dqd.oneElectronScatteringWavefunctionEP l k).dot α 0 = 0) := by
  refine ⟨fun m x ↦ ?_, fun α ↦ ?_⟩
  · simp only [oneElectronScatteringWavefunctionEP, oneElectronScatteringLeadEP, sub_zero,
      Complex.ofReal_zero]
    rcases le_or_gt 0 x with hx | hx
    · have hnx : -x ≤ 0 := neg_nonpos.mpr hx
      simp only [zero_sub, heavisideZero_nonpos hnx, Complex.ofReal_zero, mul_zero, zero_mul,
        sub_zero]
    · simp [heavisideHalf_neg hx]
  · simp [oneElectronScatteringWavefunctionEP, oneElectronScatteringDotEP]

/-- At an exceptional point ($\eta = 0$), for $(k : \mathbb{C}) \neq E_R^{(1)0}$,
`dqd.oneElectronScatteringWavefunctionEP l k` solves the one-electron time-dependent Schrödinger
equation. -/
theorem oneElectronScatteringWavefunctionEP_isSol
    (dqd : DoubleQuantumDot) (hη : dqd.eta = 0) (l : Fin 2) (k : ℝ)
    (hk : (k : ℂ) ≠ dqd.oneBodyResEnergyZero) :
    IsOneElectronSchrodingerSol dqd (dqd.oneElectronScatteringWavefunctionEP l k) := by
  set A : Fin 2 → ℂ := fun β ↦
    dqd.lambdaZero β * dqd.oneElectronStationaryDot l β k +
      Complex.I * (dqd.vPrimeDot β - Complex.I * dqd.gamma β (otherDot β)) *
        dqd.oneElectronStationaryDot l (otherDot β) k
  set G₀ : Fin 2 → ℝ → ℂ := fun m u ↦
    (1 / Real.sqrt (2 * Real.pi)) * (if m = l then (1 : ℂ) else 0) *
      Complex.exp (Complex.I * k * u)
  set G₁ : Fin 2 → ℝ → ℂ := fun m u ↦
    -Complex.I * ∑ α : Fin 2, dqd.v m α *
      (dqd.oneElectronStationaryDot l α k * Complex.exp (Complex.I * k * u) +
        (-A α * u - dqd.oneElectronStationaryDot l α k) *
          Complex.exp (Complex.I * dqd.oneBodyResEnergyZero * u))
  have hG₁_diff : ∀ m, Differentiable ℝ (G₁ m) := by
    intro m
    refine Differentiable.const_mul (Differentiable.fun_sum fun α _ ↦
      Differentiable.const_mul ?_ _) _
    exact ((differentiable_cexp_mul_ofReal (Complex.I * k)).const_mul _).add
      fun u ↦ (hasDerivAt_affine_mul_cexp (-A α) (dqd.oneElectronStationaryDot l α k)
        (Complex.I * dqd.oneBodyResEnergyZero) u).differentiableAt
  refine chiralStep_isSol dqd (dqd.oneElectronScatteringWavefunctionEP l k) G₀ G₁
    (fun m u v ↦ by
      simp only [oneElectronScatteringWavefunctionEP, oneElectronScatteringLeadEP, G₀, G₁, A,
        Complex.ofReal_sub, sum_fin2]
      ring)
    (fun m ↦ (differentiable_cexp_mul_ofReal (Complex.I * k)).const_mul _)
    hG₁_diff
    (fun t _ m ↦ by
      simp only [G₁, oneElectronScatteringWavefunctionEP, oneElectronScatteringDotEP, A,
        Complex.ofReal_neg]
      congr 1
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hk_exp : Complex.exp (Complex.I * (k : ℂ) * -(t : ℂ)) =
          Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) := by
        congr 1
        ring
      have hE_exp : Complex.exp (Complex.I * dqd.oneBodyResEnergyZero * -(t : ℂ)) =
          Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * (t : ℂ)) := by
        congr 1
        ring
      rw [hk_exp, hE_exp]
      ring)
    ?_
  intro t ht α
  have hdot_eq : ∀ β, (fun τ : ℝ ↦ dqd.oneElectronScatteringDotEP l k β τ) =
      fun τ : ℝ ↦
        dqd.oneElectronStationaryDot l β k * Complex.exp ((-Complex.I * k) * (τ : ℂ)) +
          (A β * (τ : ℂ) - dqd.oneElectronStationaryDot l β k) *
            Complex.exp ((-Complex.I * dqd.oneBodyResEnergyZero) * (τ : ℂ)) := by
    intro β
    ext τ
    simp only [oneElectronScatteringDotEP, A, mul_assoc]
  have hderiv : HasDerivAt (fun τ : ℝ ↦ (dqd.oneElectronScatteringWavefunctionEP l k).dot α τ)
      (dqd.oneElectronStationaryDot l α k *
          ((-Complex.I * k) * Complex.exp ((-Complex.I * k) * (t : ℂ))) +
        (A α + (-Complex.I * dqd.oneBodyResEnergyZero) *
            (A α * (t : ℂ) - dqd.oneElectronStationaryDot l α k)) *
          Complex.exp ((-Complex.I * dqd.oneBodyResEnergyZero) * (t : ℂ))) t := by
    have h0 := (hasDerivAt_cexp_mul_ofReal (-Complex.I * k) t).const_mul
      (dqd.oneElectronStationaryDot l α k)
    have h1 := hasDerivAt_affine_mul_cexp (A α) (dqd.oneElectronStationaryDot l α k)
      (-Complex.I * dqd.oneBodyResEnergyZero) t
    change HasDerivAt (fun τ : ℝ ↦ dqd.oneElectronScatteringDotEP l k α τ) _ t
    rw [hdot_eq α]
    exact h0.add h1
  refine ⟨_, hderiv, ?_⟩
  have hlead_sum := sum_star_v_mul_lead_zero dqd l α k t
    (dqd.oneElectronScatteringWavefunctionEP l k).lead
    (dqd.oneElectronScatteringDotEP l k) fun m ↦ by
      change dqd.oneElectronScatteringLeadEP l k m 0 t = _
      rw [oneElectronScatteringLeadEP_eq_dot_delay dqd l k m 0 t]
      simp only [sub_zero, heavisideZero_pos ht, heavisideHalf_zero, Complex.ofReal_one]
      push_cast
      have hexp : Complex.exp (Complex.I * (k : ℂ) * ((0 : ℂ) - (t : ℂ))) =
          Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) := by congr 1; ring
      rw [hexp]; ring
  have hEpos : dqd.oneBodyResEnergy .pos = dqd.oneBodyResEnergyZero := by
    simp [oneBodyResEnergy_eq, oneBodyResEnergyZero_eq, etaSigned_pos, hη]
  have hEneg : dqd.oneBodyResEnergy .neg = dqd.oneBodyResEnergyZero := by
    simp [oneBodyResEnergy_eq, oneBodyResEnergyZero_eq, etaSigned_neg, hη]
  have hk_prod :
      ((k : ℂ) - dqd.oneBodyResEnergy .pos) * ((k : ℂ) - dqd.oneBodyResEnergy .neg) ≠ 0 := by
    rw [hEpos, hEneg]
    exact mul_ne_zero (sub_ne_zero.mpr hk) (sub_ne_zero.mpr hk)
  have hstat := dqd.oneElectronStationaryDot_eq l α k hk_prod
  have hE0 := dqd.oneBodyResEnergyZero_eq_lambdaZero α
  have hlam_other := dqd.lambdaZero_otherDot α
  have hlam_sq := dqd.lambdaZero_sq_of_eta_eq_zero α hη
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]
    ring
  have ht_coeff :
      dqd.oneBodyResEnergyZero * A α -
        ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * A α -
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * A (otherDot α) = 0 := by
    simp only [A, otherDot_otherDot]
    rw [hE0, hlam_other]
    ring_nf
    rw [hlam_sq]
    ring_nf
    simp only [Complex.I_sq, hI3]
    ring
  have hc_coeff :
      Complex.I * A α - dqd.oneBodyResEnergyZero * dqd.oneElectronStationaryDot l α k +
        ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * dqd.oneElectronStationaryDot l α k +
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          dqd.oneElectronStationaryDot l (otherDot α) k = 0 := by
    simp only [A]
    rw [hE0]
    linear_combination
      (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
        dqd.oneElectronStationaryDot l (otherDot α) k * hI2
  have hdot_α := congr_fun (hdot_eq α) t
  have hdot_other := congr_fun (hdot_eq (otherDot α)) t
  change Complex.I * _ =
    (dqd.epsD α : ℂ) * dqd.oneElectronScatteringDotEP l k α t +
      (∑ m : Fin 2, star (dqd.v m α) * (dqd.oneElectronScatteringWavefunctionEP l k).lead m 0 t) +
      dqd.vPrimeDot α * dqd.oneElectronScatteringDotEP l k (otherDot α) t
  rw [hlead_sum, hdot_α, hdot_other]
  linear_combination Complex.exp ((-Complex.I * k) * (t : ℂ)) * hstat +
    (t : ℂ) * Complex.exp ((-Complex.I * dqd.oneBodyResEnergyZero) * (t : ℂ)) * ht_coeff +
    Complex.exp ((-Complex.I * dqd.oneBodyResEnergyZero) * (t : ℂ)) * hc_coeff -
    (k * dqd.oneElectronStationaryDot l α k * Complex.exp ((-Complex.I * k) * (t : ℂ)) +
      dqd.oneBodyResEnergyZero * (A α * (t : ℂ) - dqd.oneElectronStationaryDot l α k) *
        Complex.exp ((-Complex.I * dqd.oneBodyResEnergyZero) * (t : ℂ))) * hI2

/-- Physical corollary: at an exceptional point ($\eta = 0$) with $\overline{\Gamma} > 0$,
`dqd.oneElectronScatteringWavefunctionEP l k` solves the one-electron time-dependent Schrödinger
equation for every real wavenumber $k \in \mathbb{R}$. -/
theorem oneElectronScatteringWavefunctionEP_isSol_of_pos_gammaBar
    (dqd : DoubleQuantumDot) (hη : dqd.eta = 0) (hgamma : 0 < dqd.gammaBar)
    (l : Fin 2) (k : ℝ) :
    IsOneElectronSchrodingerSol dqd (dqd.oneElectronScatteringWavefunctionEP l k) := by
  refine dqd.oneElectronScatteringWavefunctionEP_isSol hη l k fun heq ↦ ?_
  have him := congr_arg Complex.im heq
  have hE0 : dqd.oneBodyResEnergyZero.im = -dqd.gammaBar := by
    simp [oneBodyResEnergyZero_eq]
  simp only [Complex.ofReal_im] at him
  linarith

/-! ### Long-time asymptotics $t \to +\infty$ -/

private theorem tendsto_cexp_mul_delayed_lead_atTop
    (dqd : DoubleQuantumDot) (l m : Fin 2) (k x : ℝ) (e : Fin 2 → ℝ → ℂ)
    (he : ∀ α : Fin 2,
      Filter.Tendsto (fun τ : ℝ ↦ Complex.exp (Complex.I * k * τ) * e α τ)
        Filter.atTop (nhds (dqd.oneElectronStationaryDot l α k))) :
    Filter.Tendsto
      (fun t : ℝ ↦
        Complex.exp (Complex.I * k * t) *
          ((1 / Real.sqrt (2 * Real.pi)) * (if m = l then (1 : ℂ) else 0) *
              Complex.exp (Complex.I * k * (x - t)) -
            Complex.I * (∑ α : Fin 2, dqd.v m α * e α (t - x)) *
              heavisideZero (t - x) * heavisideHalf x))
      Filter.atTop (nhds (dqd.oneElectronStationaryLead l m k x)) := by
  have hshift : Filter.Tendsto (fun t : ℝ ↦ t - x) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + x, fun t ht ↦ by linarith⟩
  have hdot : ∀ α : Fin 2,
      Filter.Tendsto
        (fun t : ℝ ↦
          dqd.v m α * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
            (Complex.exp (Complex.I * (k : ℂ) * ((t - x : ℝ) : ℂ)) * e α (t - x)))
        Filter.atTop
        (nhds (dqd.v m α * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
          dqd.oneElectronStationaryDot l α k)) :=
    fun α ↦ ((he α).comp hshift).const_mul _
  have hlim :
      Filter.Tendsto
        (fun t : ℝ ↦
          ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (if m = l then (1 : ℂ) else 0) *
              Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) -
            Complex.I *
              ((dqd.v m 0 * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
                  (Complex.exp (Complex.I * (k : ℂ) * ((t - x : ℝ) : ℂ)) * e 0 (t - x))) +
                (dqd.v m 1 * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
                  (Complex.exp (Complex.I * (k : ℂ) * ((t - x : ℝ) : ℂ)) * e 1 (t - x)))) *
              (heavisideHalf x : ℂ))
        Filter.atTop (nhds (dqd.oneElectronStationaryLead l m k x)) := by
    have h0 := (tendsto_const_nhds (x :=
        ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (if m = l then (1 : ℂ) else 0) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))).sub
      ((((hdot 0).add (hdot 1)).const_mul Complex.I).mul_const (heavisideHalf x : ℂ))
    have htarget :
        ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (if m = l then (1 : ℂ) else 0) *
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) -
          Complex.I *
            (dqd.v m 0 * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
                dqd.oneElectronStationaryDot l 0 k +
              dqd.v m 1 * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
                dqd.oneElectronStationaryDot l 1 k) *
            (heavisideHalf x : ℂ) =
          dqd.oneElectronStationaryLead l m k x := by
      simp only [oneElectronStationaryLead, sum_fin2]
      push_cast
      linear_combination
        Complex.I * (heavisideHalf x : ℂ) *
          (dqd.v m 0 * dqd.oneElectronStationaryDot l 0 k +
            dqd.v m 1 * dqd.oneElectronStationaryDot l 1 k) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
          inv_sqrt_two_pi_mul
    rwa [htarget] at h0
  refine hlim.congr' (Filter.eventually_atTop.mpr ⟨x + 1, fun t ht ↦ ?_⟩)
  have htx : 0 < t - x := by linarith
  dsimp only
  rw [heavisideZero_pos htx]
  simp only [sum_fin2, Complex.ofReal_sub, Complex.ofReal_one]
  have hexp1 :
      Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * ((x : ℂ) - t)) =
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hexp2 :
      Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * ((t : ℂ) - x)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (if m = l then (1 : ℂ) else 0) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) -
      Complex.I *
          (dqd.v m 0 * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
              (Complex.exp (Complex.I * (k : ℂ) * ((t : ℂ) - x)) * e 0 (t - x)) +
            dqd.v m 1 * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
              (Complex.exp (Complex.I * (k : ℂ) * ((t : ℂ) - x)) * e 1 (t - x))) *
        (heavisideHalf x : ℂ)
      = ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (if m = l then (1 : ℂ) else 0) *
          (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
            Complex.exp (Complex.I * (k : ℂ) * ((x : ℂ) - t))) -
        Complex.I *
            (dqd.v m 0 * (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) * e 0 (t - x)) +
              dqd.v m 1 * (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) * e 1 (t - x))) *
          (heavisideHalf x : ℂ) := by
          rw [hexp1, hexp2]
          ring
    _ = _ := by
          push_cast
          ring

/-- Long-time convergence of the time-evolving dot amplitude $\e^{\mathrm{i} k t}
e_{\alpha, k}^{(\ell)}(t) \to e_{\alpha, k}^{(\ell)}$ as $t \to +\infty$ when
$|\mathrm{Re}(\eta)| / 2 < \overline{\Gamma}$. -/
theorem tendsto_oneElectronScatteringDot_atTop
    (dqd : DoubleQuantumDot) (l : Fin 2) (k : ℝ) (α : Fin 2)
    (hdecay : |dqd.eta.re| / 2 < dqd.gammaBar) :
    Filter.Tendsto
      (fun t : ℝ ↦
        Complex.exp (Complex.I * k * t) * dqd.oneElectronScatteringDot l k α t)
      Filter.atTop (nhds (dqd.oneElectronStationaryDot l α k)) := by
  set C : BranchSign → ℂ := fun s ↦
    (1 / dqd.etaSigned s) *
      (dqd.lambda α s.flip * dqd.oneElectronStationaryDot l α k +
        Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          dqd.oneElectronStationaryDot l (otherDot α) k)
  have hbranch : ∀ s : BranchSign,
      Filter.Tendsto
        (fun t : ℝ ↦
          C s * (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * (t : ℂ))))
        Filter.atTop (nhds 0) := by
    intro s
    set z : ℂ := Complex.I * (dqd.oneBodyResEnergy s - k)
    have hz : 0 < z.re := by
      have him := dqd.oneBodyResEnergy_im_neg_of_lt_gammaBar hdecay s
      have hre : z.re = -(dqd.oneBodyResEnergy s).im := by simp [z]
      linarith
    have hlim := (tendsto_cexp_neg_re_mul_atTop hz).const_mul (C s)
    rw [mul_zero] at hlim
    refine hlim.congr fun t ↦ ?_
    rw [← Complex.exp_add]
    congr 2
    simp only [z]
    ring
  have hsum := (tendsto_const_nhds (x := dqd.oneElectronStationaryDot l α k)).add
    ((hbranch .pos).add (hbranch .neg))
  rw [add_zero, add_zero] at hsum
  refine hsum.congr fun t ↦ ?_
  simp only [oneElectronScatteringDot, sum_branchSign, C]
  have h1 : Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
      Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) = 1 := by
    have h0 : Complex.I * (k : ℂ) * (t : ℂ) + -Complex.I * (k : ℂ) * (t : ℂ) = 0 := by ring
    rw [← Complex.exp_add, h0, Complex.exp_zero]
  linear_combination -dqd.oneElectronStationaryDot l α k * h1

/-- Long-time convergence of the time-evolving lead wavefunction $\e^{\mathrm{i} k t}
g_{m, k}^{(\ell)}(x, t) \to g_{m, k}^{(\ell)}(x)$ as $t \to +\infty$ for $\eta \neq 0$ and
$|\mathrm{Re}(\eta)| / 2 < \overline{\Gamma}$. -/
theorem tendsto_oneElectronScatteringLead_atTop
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (l m : Fin 2) (k x : ℝ)
    (hdecay : |dqd.eta.re| / 2 < dqd.gammaBar) :
    Filter.Tendsto
      (fun t : ℝ ↦
        Complex.exp (Complex.I * k * t) * dqd.oneElectronScatteringLead l k m x t)
      Filter.atTop (nhds (dqd.oneElectronStationaryLead l m k x)) := by
  have hlim := tendsto_cexp_mul_delayed_lead_atTop dqd l m k x
    (dqd.oneElectronScatteringDot l k)
    (fun α ↦ dqd.tendsto_oneElectronScatteringDot_atTop l k α hdecay)
  refine hlim.congr fun t ↦ ?_
  rw [oneElectronScatteringLead_eq_dot_delay dqd hη l k m x t]

/-- Long-time convergence of the exceptional-point dot amplitude $\e^{\mathrm{i} k t}
e_{\alpha, k}^{(\ell)}(t) \to e_{\alpha, k}^{(\ell)}$ as $t \to +\infty$ when
$\overline{\Gamma} > 0$. -/
theorem tendsto_oneElectronScatteringDotEP_atTop
    (dqd : DoubleQuantumDot) (l : Fin 2) (k : ℝ) (α : Fin 2)
    (hgamma : 0 < dqd.gammaBar) :
    Filter.Tendsto
      (fun t : ℝ ↦
        Complex.exp (Complex.I * k * t) * dqd.oneElectronScatteringDotEP l k α t)
      Filter.atTop (nhds (dqd.oneElectronStationaryDot l α k)) := by
  set A : ℂ :=
    dqd.lambdaZero α * dqd.oneElectronStationaryDot l α k +
      Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
        dqd.oneElectronStationaryDot l (otherDot α) k
  set z : ℂ := Complex.I * (dqd.oneBodyResEnergyZero - k)
  have hz : 0 < z.re := by
    have hre : z.re = dqd.gammaBar := by simp [z, oneBodyResEnergyZero_eq]
    linarith
  have h1 : Filter.Tendsto (fun t : ℝ ↦ A * ((t : ℂ) * Complex.exp (-z * (t : ℂ))))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_mul_cexp_neg_re_mul_atTop hz).const_mul A
  have h2 : Filter.Tendsto (fun t : ℝ ↦ dqd.oneElectronStationaryDot l α k *
      Complex.exp (-z * (t : ℂ))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_cexp_neg_re_mul_atTop hz).const_mul (dqd.oneElectronStationaryDot l α k)
  have hlim := (tendsto_const_nhds (x := dqd.oneElectronStationaryDot l α k)).add (h1.sub h2)
  rw [sub_zero, add_zero] at hlim
  refine hlim.congr fun t ↦ ?_
  simp only [oneElectronScatteringDotEP, A]
  have hhk : Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
      Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) = 1 := by
    have h0 : Complex.I * (k : ℂ) * (t : ℂ) + -Complex.I * (k : ℂ) * (t : ℂ) = 0 := by ring
    rw [← Complex.exp_add, h0, Complex.exp_zero]
  have hhz : Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
      Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * (t : ℂ)) =
      Complex.exp (-z * (t : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [z]
    ring
  rw [← hhz]
  linear_combination -dqd.oneElectronStationaryDot l α k * hhk

/-- Long-time convergence of the exceptional-point lead wavefunction $\e^{\mathrm{i} k t}
g_{m, k}^{(\ell)}(x, t) \to g_{m, k}^{(\ell)}(x)$ as $t \to +\infty$ when
$\overline{\Gamma} > 0$. -/
theorem tendsto_oneElectronScatteringLeadEP_atTop
    (dqd : DoubleQuantumDot) (l m : Fin 2) (k x : ℝ)
    (hgamma : 0 < dqd.gammaBar) :
    Filter.Tendsto
      (fun t : ℝ ↦
        Complex.exp (Complex.I * k * t) * dqd.oneElectronScatteringLeadEP l k m x t)
      Filter.atTop (nhds (dqd.oneElectronStationaryLead l m k x)) := by
  have hlim := tendsto_cexp_mul_delayed_lead_atTop dqd l m k x
    (dqd.oneElectronScatteringDotEP l k)
    (fun α ↦ dqd.tendsto_oneElectronScatteringDotEP_atTop l k α hgamma)
  refine hlim.congr fun t ↦ ?_
  rw [oneElectronScatteringLeadEP_eq_dot_delay dqd l k m x t]

/-! ### Resonance-pole residues recovering the one-body stationary resonant state -/

/-- Residue of the stationary dot scattering amplitude $e_{\alpha, k}^{(\ell)}$ at the resonance
pole $k = E_R^{(1)s}$ for $\eta \neq 0$, recovering $e_{\alpha, R}^s$ with source amplitude
$\psi_\gamma = \frac{1}{\sqrt{2\pi}} v_{\ell\gamma}^*$. -/
theorem tendsto_sub_mul_oneElectronStationaryDot_at_pole
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (l α : Fin 2) (s : BranchSign) :
    Filter.Tendsto
      (fun k : ℂ ↦ (k - dqd.oneBodyResEnergy s) * dqd.oneElectronStationaryDot l α k)
      (nhdsWithin (dqd.oneBodyResEnergy s) {dqd.oneBodyResEnergy s}ᶜ)
      (nhds (dqd.oneBodyStationaryResDot
        (fun γ ↦ (1 / Real.sqrt (2 * Real.pi)) * star (dqd.v l γ)) s α)) := by
  set F : ℂ → ℂ := fun k ↦
    (1 / Real.sqrt (2 * Real.pi)) *
      (((k - (dqd.epsD (otherDot α) : ℂ) +
          Complex.I * dqd.gamma (otherDot α) (otherDot α)) * star (dqd.v l α) +
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          star (dqd.v l (otherDot α))) /
        (k - dqd.oneBodyResEnergy s.flip))
  have hdiff : dqd.oneBodyResEnergy s - dqd.oneBodyResEnergy s.flip =
      -Complex.I * dqd.etaSigned s.flip := by
    simp only [oneBodyResEnergy_eq, etaSigned_flip]
    ring
  have hs_flip : dqd.etaSigned s.flip ≠ 0 := dqd.etaSigned_ne_zero hη s.flip
  have hdenom : dqd.oneBodyResEnergy s - dqd.oneBodyResEnergy s.flip ≠ 0 := by
    rw [hdiff]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hs_flip
  have hcont : ContinuousAt F (dqd.oneBodyResEnergy s) := by
    refine continuousAt_const.mul (ContinuousAt.div ?_ ?_ hdenom)
    · exact (((continuousAt_id.sub continuousAt_const).add continuousAt_const).mul
        continuousAt_const).add continuousAt_const
    · exact continuousAt_id.sub continuousAt_const
  have hlim : Filter.Tendsto F (nhdsWithin (dqd.oneBodyResEnergy s) {dqd.oneBodyResEnergy s}ᶜ)
      (nhds (F (dqd.oneBodyResEnergy s))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hval : F (dqd.oneBodyResEnergy s) =
      dqd.oneBodyStationaryResDot
        (fun γ ↦ (1 / Real.sqrt (2 * Real.pi)) * star (dqd.v l γ)) s α := by
    have hE := dqd.oneBodyResEnergy_eq_lambda (otherDot α) s
    have hlam := dqd.lambda_otherDot α s
    have hdiv :
        ((-Complex.I * dqd.lambda α s.flip) * star (dqd.v l α) +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            star (dqd.v l (otherDot α))) /
          (-Complex.I * dqd.etaSigned s.flip) =
        (1 / dqd.etaSigned s.flip) *
          (star (dqd.v l α) * dqd.lambda α s.flip +
            star (dqd.v l (otherDot α)) * Complex.I *
              (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α))) := by
      rw [div_eq_mul_inv, mul_inv, inv_neg, ← one_div, ← one_div, one_div_I_eq_neg_I]
      ring_nf
      simp only [Complex.I_sq]
      ring
    have hnum :
        (dqd.oneBodyResEnergy s - (dqd.epsD (otherDot α) : ℂ) +
            Complex.I * dqd.gamma (otherDot α) (otherDot α)) * star (dqd.v l α) +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            star (dqd.v l (otherDot α)) =
        (-Complex.I * dqd.lambda α s.flip) * star (dqd.v l α) +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            star (dqd.v l (otherDot α)) := by
      rw [hE, hlam]
      ring
    dsimp only [F]
    rw [hdiff, hnum, hdiv]
    simp only [oneBodyStationaryResDot_eq]
    ring
  rw [hval] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun k hk ↦ ?_)
  have hk_ne : k - dqd.oneBodyResEnergy s ≠ 0 := sub_ne_zero.mpr hk
  have hprod : (k - dqd.oneBodyResEnergy .pos) * (k - dqd.oneBodyResEnergy .neg) =
      (k - dqd.oneBodyResEnergy s) * (k - dqd.oneBodyResEnergy s.flip) := by
    cases s
    · simp
    · simp [mul_comm]
  have hpi : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  dsimp only [F]
  rw [oneElectronStationaryDot, hprod]
  field_simp [hk_ne, hpi]

/-- Residue of the stationary lead scattering wavefunction $g_{m, k}^{(\ell)}(x)$ (analytically
continued to complex $k$) at the resonance pole $k = E_R^{(1)s}$ for $\eta \neq 0$,
recovering $g_{m, R}^s(x)$ with source amplitude
$\psi_\gamma = \frac{1}{\sqrt{2\pi}} v_{\ell\gamma}^*$. -/
theorem tendsto_sub_mul_oneElectronStationaryLead_at_pole
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (l m : Fin 2) (s : BranchSign) (x : ℝ) :
    Filter.Tendsto
      (fun k : ℂ ↦
        (k - dqd.oneBodyResEnergy s) * dqd.oneElectronStationaryLeadComplex l m k x)
      (nhdsWithin (dqd.oneBodyResEnergy s) {dqd.oneBodyResEnergy s}ᶜ)
      (nhds (dqd.oneBodyStationaryResLead
        (fun γ ↦ (1 / Real.sqrt (2 * Real.pi)) * star (dqd.v l γ)) s m x)) := by
  set ψ : Fin 2 → ℂ := fun γ ↦ (1 / Real.sqrt (2 * Real.pi)) * star (dqd.v l γ)
  have hexp : Filter.Tendsto (fun k : ℂ ↦ Complex.exp (Complex.I * k * (x : ℂ)))
      (nhdsWithin (dqd.oneBodyResEnergy s) {dqd.oneBodyResEnergy s}ᶜ)
      (nhds (Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (x : ℂ)))) :=
    (Complex.continuous_exp.continuousAt.comp
      ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hinc : Filter.Tendsto
      (fun k : ℂ ↦
        (k - dqd.oneBodyResEnergy s) *
          ((1 / (Real.sqrt (2 * Real.pi) : ℂ)) * (if m = l then (1 : ℂ) else 0) *
            Complex.exp (Complex.I * k * (x : ℂ))))
      (nhdsWithin (dqd.oneBodyResEnergy s) {dqd.oneBodyResEnergy s}ᶜ) (nhds 0) := by
    have hsub : Filter.Tendsto (fun k : ℂ ↦ k - dqd.oneBodyResEnergy s)
        (nhdsWithin (dqd.oneBodyResEnergy s) {dqd.oneBodyResEnergy s}ᶜ) (nhds 0) := by
      have hc : ContinuousAt (fun k : ℂ ↦ k - dqd.oneBodyResEnergy s) (dqd.oneBodyResEnergy s) :=
        continuousAt_id.sub continuousAt_const
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h0 := hsub.mul ((tendsto_const_nhds (x := (1 / (Real.sqrt (2 * Real.pi) : ℂ)) *
      (if m = l then (1 : ℂ) else 0))).mul hexp)
    rw [zero_mul] at h0
    exact h0.congr fun k ↦ by ring
  have hdot : ∀ α : Fin 2, Filter.Tendsto
      (fun k : ℂ ↦ dqd.v m α * ((k - dqd.oneBodyResEnergy s) * dqd.oneElectronStationaryDot l α k))
      (nhdsWithin (dqd.oneBodyResEnergy s) {dqd.oneBodyResEnergy s}ᶜ)
      (nhds (dqd.v m α * dqd.oneBodyStationaryResDot ψ s α)) :=
    fun α ↦ (dqd.tendsto_sub_mul_oneElectronStationaryDot_at_pole hη l α s).const_mul _
  have hscat : Filter.Tendsto
      (fun k : ℂ ↦ Complex.I * (heavisideHalf x : ℂ) *
        (dqd.v m 0 * ((k - dqd.oneBodyResEnergy s) * dqd.oneElectronStationaryDot l 0 k) +
          dqd.v m 1 * ((k - dqd.oneBodyResEnergy s) * dqd.oneElectronStationaryDot l 1 k)) *
        Complex.exp (Complex.I * k * (x : ℂ)))
      (nhdsWithin (dqd.oneBodyResEnergy s) {dqd.oneBodyResEnergy s}ᶜ)
      (nhds (Complex.I * (heavisideHalf x : ℂ) *
        (dqd.v m 0 * dqd.oneBodyStationaryResDot ψ s 0 +
          dqd.v m 1 * dqd.oneBodyStationaryResDot ψ s 1) *
        Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (x : ℂ)))) :=
    ((((hdot 0).add (hdot 1)).const_mul (Complex.I * (heavisideHalf x : ℂ)))).mul hexp
  have hres_eq : 0 - Complex.I * (heavisideHalf x : ℂ) *
      (dqd.v m 0 * dqd.oneBodyStationaryResDot ψ s 0 +
        dqd.v m 1 * dqd.oneBodyStationaryResDot ψ s 1) *
      Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (x : ℂ)) =
      dqd.oneBodyStationaryResLead ψ s m x := by
    rw [oneBodyStationaryResLead_eq]
    have h0 : dqd.lambda 0 s = -dqd.lambda 1 s.flip := by
      simpa [otherDot_one] using dqd.lambda_otherDot 1 s
    have h1 : dqd.lambda 1 s = -dqd.lambda 0 s.flip := by
      simpa [otherDot_zero] using dqd.lambda_otherDot 0 s
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    simp only [sum_fin2, oneBodyStationaryResDot_eq, couplingY_eq, otherDot_zero, otherDot_one,
      BranchSign.flip_flip, h0, h1]
    ring_nf
    simp only [Complex.I_sq, hI3]
    ring
  have hcomb := hinc.sub hscat
  rw [hres_eq] at hcomb
  refine hcomb.congr fun k ↦ ?_
  simp only [oneElectronStationaryLeadComplex, sum_fin2]
  linear_combination
    (k - dqd.oneBodyResEnergy s) * Complex.I * (heavisideHalf x : ℂ) *
      (dqd.v m 0 * dqd.oneElectronStationaryDot l 0 k +
        dqd.v m 1 * dqd.oneElectronStationaryDot l 1 k) *
      Complex.exp (Complex.I * k * (x : ℂ)) *
      inv_sqrt_two_pi_mul

end DoubleQuantumDot

/-! ### Non-vacuity witnesses on parallel-coupled DQD configurations -/

/-- Non-vacuity witness: a parallel-coupled DQD with $\eta \neq 0$ and $|\mathrm{Re}(\eta)| / 2 <
\overline{\Gamma}$ admits exact time-evolving one-electron scattering solutions for every channel
and wavenumber. -/
theorem exists_parallelDQD_oneElectronScatteringSol :
    ∃ dqd : DoubleQuantumDot, dqd.IsParallel ∧ dqd.eta ≠ 0 ∧
      ∀ (l : Fin 2) (k : ℝ),
        IsOneElectronSchrodingerSol dqd (dqd.oneElectronScatteringWavefunction l k) := by
  obtain ⟨dqd, hpar, hη, _, hdecay⟩ := exists_nondegenerate_parallelDQD
  exact ⟨dqd, hpar, hη, fun l k ↦ dqd.oneElectronScatteringWavefunction_isSol_of_lt_gammaBar
    hη hdecay l k⟩

/-- Non-vacuity witness: a parallel-coupled DQD at its exceptional point ($\eta = 0$,
$\overline{\Gamma} > 0$) admits exact exceptional-point time-evolving one-electron scattering
solutions for every channel and wavenumber. -/
theorem exists_parallelDQD_oneElectronScatteringSolEP :
    ∃ dqd : DoubleQuantumDot, dqd.IsParallel ∧ dqd.eta = 0 ∧
      ∀ (l : Fin 2) (k : ℝ),
        IsOneElectronSchrodingerSol dqd (dqd.oneElectronScatteringWavefunctionEP l k) := by
  obtain ⟨dqd, hpar, hη, hgamma⟩ := exists_exceptional_parallelDQD
  exact ⟨dqd, hpar, hη, fun l k ↦
    dqd.oneElectronScatteringWavefunctionEP_isSol_of_pos_gammaBar hη hgamma l k⟩

end Papers.arxiv_2403_10251
