module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akinori Nishino, Naomichi Hatano, "Exact
   time-evolving scattering states in open quantum-dot systems with an interaction: Discovery of
   time-evolving resonant states", arXiv:2403.10251 (v3), https://arxiv.org/abs/2403.10251, DOI:
   https://doi.org/10.1088/1751-8121/ad4d31. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10251.DoubleQuantumDot
public import Papers.arxiv_2403_10251.Wavefunctions
public import Papers.arxiv_2403_10251.OneElectronScattering
public import Papers.arxiv_2403_10251.OneBodyResonantStates
public import Papers.arxiv_2403_10251.ExistenceSurvivalProbabilities
public import Papers.arxiv_2403_10251.ParallelDQDProbabilities
public import Papers.arxiv_2403_10251.TwoBodyResonantEP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Exceptional-Point Limits ($\eta \to 0$) and Decay-Rate Comparisons

This module proves that the exceptional-point ($\eta = 0$) wavefunctions and probability
distributions for one-electron scattering states, time-evolving one-body resonant states, and
parallel-coupled existence/survival probabilities are the exact $\eta \to 0$ limits of their
non-degenerate ($\eta \neq 0$) counterparts, and establishes the decay-rate comparisons between
one- and two-body resonant states.

## Main declarations

- `DoubleQuantumDot.tendsto_oneElectronScatteringDot_ep`,
  `DoubleQuantumDot.tendsto_oneElectronScatteringLead_ep`,
  `DoubleQuantumDot.tendsto_oneElectronScatteringDot_ep_of_pos_gammaBar`,
  `DoubleQuantumDot.tendsto_oneElectronScatteringLead_ep_of_pos_gammaBar`: $\eta \to 0$
  convergence of the non-degenerate one-electron scattering states to their exceptional-point
  forms.
- `DoubleQuantumDot.tendsto_oneBodyResonantDot_ep`,
  `DoubleQuantumDot.tendsto_oneBodyResonantLead_ep`: $\eta \to 0$ convergence of the time-evolving
  one-body resonant states to `oneBodyResonantDotEP` and `oneBodyResonantLeadEP`.
- `DoubleQuantumDot.tendsto_oneBodyResonant_leadExistenceProb_ep`,
  `DoubleQuantumDot.tendsto_oneBodyResonant_survivalProb_ep`,
  `parallelDQD_oneBody_existenceProb_tendsto_eq`,
  `parallelDQD_oneBody_survivalProb_tendsto_eq`,
  `parallelDQD_twoBody_existenceProb_tendsto_eq`: $\eta \to 0$ and $\Gamma \to |\epsilon|$ limits
  of $P_m^{(1)}(x, t)$, $Q^{(1)}(t)$, and $P_{m\mathrm{d}}^{(2)}(x, t)$.
- `DoubleQuantumDot.oneBody_decayRate_nonneg`,
  `DoubleQuantumDot.twoBody_decayRate_gt_oneBody_decayRate`,
  `DoubleQuantumDot.twoBody_survivalProb_lt_oneBody_decayExp`: relaxation-rate bounds comparing
  two-body decay rate $4\overline{\Gamma}$ against one-body decay rate
  $2\overline{\Gamma} - |\mathrm{Re}(\eta)|$.

## Source correspondence

- `t-dep-DQD_20240223_arXiv.tex` (`arXiv:2403.10251v3`):
  - One-electron scattering $\eta \to 0$ limit: Section 3.1, lines 906–910.
  - One-body resonant $\eta \to 0$ limit: Section 4.1, lines 1907–1910.
  - Existence and survival probability decay-rate comparisons and $\eta \to 0$ / $\Gamma \to
    |\epsilon|$ limits: Section 4.3, lines 2405–2419, 2473–2474, 2488–2491, 2533–2545, and
    2586–2588.

## Formalization Notes

None. At line 1910 of `arXiv:2403.10251v3`, the second reference prints
`\eqref{eq:1-resonant-state_GDQD_g_1}` instead of `\eqref{eq:1-resonant-state_GDQD_e_1}` when
referring to the pair $(g_m, e_\alpha)$ in Proposition 4.1(i); both components are proved here.
-/

public section

namespace Papers.arxiv_2403_10251

private lemma gamma_eq (dqd : DoubleQuantumDot) (α β : Fin 2) :
    dqd.gamma α β = (1 / 2 : ℂ) * ∑ m : Fin 2, star (dqd.v m α) * dqd.v m β := rfl

private lemma oneBodyResEnergy_eq (dqd : DoubleQuantumDot) (s : BranchSign) :
    dqd.oneBodyResEnergy s =
      dqd.epsBar - Complex.I * dqd.gammaBar + Complex.I * dqd.etaSigned s / 2 := rfl

private lemma oneBodyResEnergyZero_eq (dqd : DoubleQuantumDot) :
    dqd.oneBodyResEnergyZero = dqd.epsBar - Complex.I * dqd.gammaBar := rfl

private lemma lambda_eq (dqd : DoubleQuantumDot) (α : Fin 2) (s : BranchSign) :
    dqd.lambda α s =
      (1 / 2 : ℂ) * (Complex.I * dqd.deltaEps α + dqd.deltaGamma α + dqd.etaSigned s) := rfl

private lemma lambdaZero_eq (dqd : DoubleQuantumDot) (α : Fin 2) :
    dqd.lambdaZero α = (1 / 2 : ℂ) * (Complex.I * dqd.deltaEps α + dqd.deltaGamma α) := rfl

private lemma oneElectronStationaryDot_eq (dqd : DoubleQuantumDot) (l α : Fin 2) (k : ℂ) :
    dqd.oneElectronStationaryDot l α k =
      (1 / Real.sqrt (2 * Real.pi)) *
        (((k - (dqd.epsD (otherDot α) : ℂ) +
            Complex.I * dqd.gamma (otherDot α) (otherDot α)) * star (dqd.v l α) +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            star (dqd.v l (otherDot α))) /
          ((k - dqd.oneBodyResEnergy .pos) * (k - dqd.oneBodyResEnergy .neg))) := rfl

private lemma oneElectronScatteringDot_eq
    (dqd : DoubleQuantumDot) (l : Fin 2) (k : ℝ) (α : Fin 2) (t : ℝ) :
    dqd.oneElectronScatteringDot l k α t =
      dqd.oneElectronStationaryDot l α k * Complex.exp (-Complex.I * k * t) +
        ∑ s : BranchSign, (1 / dqd.etaSigned s) *
          (dqd.lambda α s.flip * dqd.oneElectronStationaryDot l α k +
            Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
              dqd.oneElectronStationaryDot l (otherDot α) k) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * t) := rfl

private lemma oneElectronScatteringDotEP_eq
    (dqd : DoubleQuantumDot) (l : Fin 2) (k : ℝ) (α : Fin 2) (t : ℝ) :
    dqd.oneElectronScatteringDotEP l k α t =
      dqd.oneElectronStationaryDot l α k * Complex.exp (-Complex.I * k * t) +
        ((dqd.lambdaZero α * dqd.oneElectronStationaryDot l α k +
            Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
              dqd.oneElectronStationaryDot l (otherDot α) k) * t -
          dqd.oneElectronStationaryDot l α k) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * t) := rfl

private lemma oneBodyResonantDot_eq
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (α : Fin 2) (t : ℝ) :
    dqd.oneBodyResonantDot ψ α t =
      ∑ s : BranchSign, (1 / dqd.etaSigned s.flip) *
        (dqd.lambda α s.flip * ψ α +
          Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            ψ (otherDot α)) *
        Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * t) := rfl

private lemma oneBodyResonantDotEP_eq
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (α : Fin 2) (t : ℝ) :
    dqd.oneBodyResonantDotEP ψ α t =
      -((dqd.lambdaZero α * ψ α +
          Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            ψ (otherDot α)) * (t : ℂ) - ψ α) *
        Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * t) := rfl

private lemma tendsto_sinh_div_zero (u : ℝ) :
    Filter.Tendsto
      (fun z : ℂ ↦ (Complex.exp (((u : ℂ) / 2) * z) - Complex.exp (-((u : ℂ) / 2) * z)) / z)
      (nhdsWithin 0 {0}ᶜ) (nhds (u : ℂ)) := by
  set c : ℂ := (u : ℂ) / 2
  have hd (a : ℂ) : HasDerivAt (fun z : ℂ ↦ Complex.exp (a * z))
      (Complex.exp (a * 0) * (a * 1)) 0 := ((hasDerivAt_id (0 : ℂ)).const_mul a).cexp
  have hdg : HasDerivAt (fun z : ℂ ↦ Complex.exp (c * z) - Complex.exp (-c * z)) (u : ℂ) 0 := by
    convert (hd c).sub (hd (-c)) using 1
    simp only [c, mul_zero, Complex.exp_zero, one_mul, mul_one]; ring
  exact hdg.tendsto_slope_zero.congr' (Filter.Eventually.of_forall fun _ ↦ by
    simp [smul_eq_mul, div_eq_inv_mul])

private lemma tendsto_cosh_zero (u : ℝ) :
    Filter.Tendsto
      (fun z : ℂ ↦ (Complex.exp (((u : ℂ) / 2) * z) + Complex.exp (-((u : ℂ) / 2) * z)) / 2)
      (nhds 0) (nhds 1) := by
  have hp : Filter.Tendsto (fun z : ℂ ↦ Complex.exp (((u : ℂ) / 2) * z)) (nhds 0) (nhds 1) := by
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto 0).comp
      (by simpa using (Filter.tendsto_id (x := nhds (0 : ℂ))).const_mul ((u : ℂ) / 2))
  have hn : Filter.Tendsto (fun z : ℂ ↦ Complex.exp (-((u : ℂ) / 2) * z)) (nhds 0) (nhds 1) := by
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto 0).comp
      (by simpa using (Filter.tendsto_id (x := nhds (0 : ℂ))).const_mul (-((u : ℂ) / 2)))
  simpa using (hp.add hn).div_const 2

private lemma tendsto_gamma_ep {ι : Type*} {l : Filter ι} {F : ι → DoubleQuantumDot}
    (dqd : DoubleQuantumDot)
    (hv : ∀ m α : Fin 2, Filter.Tendsto (fun i ↦ (F i).v m α) l (nhds (dqd.v m α)))
    (β γ : Fin 2) :
    Filter.Tendsto (fun i ↦ (F i).gamma β γ) l (nhds (dqd.gamma β γ)) := by
  simp_rw [gamma_eq, sum_fin2]
  exact (((hv 0 β).star.mul (hv 0 γ)).add ((hv 1 β).star.mul (hv 1 γ))).const_mul (1 / 2 : ℂ)

private lemma tendsto_vPrimeDot_ep {ι : Type*} {l : Filter ι} {F : ι → DoubleQuantumDot}
    (dqd : DoubleQuantumDot) (hvp : Filter.Tendsto (fun i ↦ (F i).vPrime) l (nhds dqd.vPrime))
    (α : Fin 2) :
    Filter.Tendsto (fun i ↦ (F i).vPrimeDot α) l (nhds (dqd.vPrimeDot α)) := by
  fin_cases α; exacts [hvp, hvp.star]

private lemma tendsto_gammaBar_ep {ι : Type*} {l : Filter ι} {F : ι → DoubleQuantumDot}
    (dqd : DoubleQuantumDot)
    (hv : ∀ m α : Fin 2, Filter.Tendsto (fun i ↦ (F i).v m α) l (nhds (dqd.v m α))) :
    Filter.Tendsto (fun i ↦ ((F i).gammaBar : ℂ)) l (nhds (dqd.gammaBar : ℂ)) := by
  simp_rw [DoubleQuantumDot.gammaBar_eq]
  exact ((tendsto_gamma_ep dqd hv 0 0).add (tendsto_gamma_ep dqd hv 1 1)).div_const 2

private lemma tendsto_lambdaZero_ep {ι : Type*} {l : Filter ι} {F : ι → DoubleQuantumDot}
    (dqd : DoubleQuantumDot)
    (hv : ∀ m α : Fin 2, Filter.Tendsto (fun i ↦ (F i).v m α) l (nhds (dqd.v m α)))
    (heps : ∀ α : Fin 2, Filter.Tendsto (fun i ↦ (F i).epsD α) l (nhds (dqd.epsD α)))
    (α : Fin 2) :
    Filter.Tendsto (fun i ↦ (F i).lambdaZero α) l (nhds (dqd.lambdaZero α)) := by
  simp_rw [lambdaZero_eq, DoubleQuantumDot.coe_deltaGamma]
  have hdEps := (Complex.continuous_ofReal.tendsto _).comp ((heps α).sub (heps (otherDot α)))
  exact Filter.Tendsto.const_mul (1 / 2 : ℂ) ((hdEps.const_mul Complex.I).add
    ((tendsto_gamma_ep dqd hv α α).sub (tendsto_gamma_ep dqd hv (otherDot α) (otherDot α))))

private lemma tendsto_oneBodyResEnergyZero_ep {ι : Type*} {l : Filter ι}
    {F : ι → DoubleQuantumDot} (dqd : DoubleQuantumDot)
    (hv : ∀ m α : Fin 2, Filter.Tendsto (fun i ↦ (F i).v m α) l (nhds (dqd.v m α)))
    (heps : ∀ α : Fin 2, Filter.Tendsto (fun i ↦ (F i).epsD α) l (nhds (dqd.epsD α))) :
    Filter.Tendsto (fun i ↦ (F i).oneBodyResEnergyZero) l (nhds dqd.oneBodyResEnergyZero) :=
  ((Complex.continuous_ofReal.tendsto _).comp (((heps 0).add (heps 1)).div_const 2)).sub
    ((tendsto_gammaBar_ep dqd hv).const_mul Complex.I)

private lemma tendsto_eta_ep {ι : Type*} {l : Filter ι} {F : ι → DoubleQuantumDot}
    (dqd : DoubleQuantumDot)
    (hv : ∀ m α : Fin 2, Filter.Tendsto (fun i ↦ (F i).v m α) l (nhds (dqd.v m α)))
    (hvp : Filter.Tendsto (fun i ↦ (F i).vPrime) l (nhds dqd.vPrime))
    (heps : ∀ α : Fin 2, Filter.Tendsto (fun i ↦ (F i).epsD α) l (nhds (dqd.epsD α)))
    (hη0 : dqd.eta = 0) :
    Filter.Tendsto (fun i ↦ (F i).eta) l (nhds 0) := by
  have hdEps := (Complex.continuous_ofReal.tendsto _).comp ((heps 0).sub (heps 1))
  have hdGam : Filter.Tendsto (fun i ↦ ((F i).deltaGamma 0 : ℂ)) l
      (nhds (dqd.deltaGamma 0 : ℂ)) := by
    simp_rw [DoubleQuantumDot.coe_deltaGamma, otherDot_zero]
    exact (tendsto_gamma_ep dqd hv 0 0).sub (tendsto_gamma_ep dqd hv 1 1)
  have hetaSq : Filter.Tendsto (fun i ↦ (F i).etaSq) l (nhds 0) := by
    rw [show (0 : ℂ) = dqd.etaSq by rw [← dqd.eta_sq, hη0, sq, mul_zero]]
    exact (((hdEps.const_mul Complex.I).add hdGam).pow 2).sub
      (((hvp.sub ((tendsto_gamma_ep dqd hv 0 1).const_mul Complex.I)).const_mul 4).mul
        (hvp.star.sub ((tendsto_gamma_ep dqd hv 1 0).const_mul Complex.I)))
  rw [tendsto_zero_iff_norm_tendsto_zero, show (fun i ↦ ‖(F i).eta‖) =
      fun i ↦ Real.sqrt ‖(F i).etaSq‖ from funext fun i ↦ by
    rw [← (F i).eta_sq, norm_pow, Real.sqrt_sq (norm_nonneg _)]]
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto ‖(0 : ℂ)‖).comp hetaSq.norm

private lemma tendsto_oneBodyResEnergy_ep {ι : Type*} {l : Filter ι} {F : ι → DoubleQuantumDot}
    (dqd : DoubleQuantumDot)
    (hv : ∀ m α : Fin 2, Filter.Tendsto (fun i ↦ (F i).v m α) l (nhds (dqd.v m α)))
    (hvp : Filter.Tendsto (fun i ↦ (F i).vPrime) l (nhds dqd.vPrime))
    (heps : ∀ α : Fin 2, Filter.Tendsto (fun i ↦ (F i).epsD α) l (nhds (dqd.epsD α)))
    (hη0 : dqd.eta = 0) (s : BranchSign) :
    Filter.Tendsto (fun i ↦ (F i).oneBodyResEnergy s) l (nhds dqd.oneBodyResEnergyZero) := by
  simp_rw [oneBodyResEnergy_eq, ← oneBodyResEnergyZero_eq]
  have heta := tendsto_eta_ep dqd hv hvp heps hη0
  have hηs : Filter.Tendsto (fun i ↦ (F i).etaSigned s) l (nhds 0) := by
    cases s
    · simpa [DoubleQuantumDot.etaSigned_pos] using heta
    · simpa [DoubleQuantumDot.etaSigned_neg] using heta.neg
  simpa using (tendsto_oneBodyResEnergyZero_ep dqd hv heps).add
    ((hηs.const_mul Complex.I).div_const 2)

private lemma oneBodyResEnergy_eq_zero_of_eta {dqd : DoubleQuantumDot}
    (hη0 : dqd.eta = 0) (s : BranchSign) :
    dqd.oneBodyResEnergy s = dqd.oneBodyResEnergyZero := by
  rw [oneBodyResEnergy_eq, oneBodyResEnergyZero_eq]
  cases s <;> simp [DoubleQuantumDot.etaSigned_pos, DoubleQuantumDot.etaSigned_neg, hη0]

private lemma tendsto_oneElectronStationaryDot_ep
    {ι : Type*} {l : Filter ι} {F : ι → DoubleQuantumDot} (dqd : DoubleQuantumDot)
    (hv : ∀ m α : Fin 2, Filter.Tendsto (fun i ↦ (F i).v m α) l (nhds (dqd.v m α)))
    (hvp : Filter.Tendsto (fun i ↦ (F i).vPrime) l (nhds dqd.vPrime))
    (heps : ∀ α : Fin 2, Filter.Tendsto (fun i ↦ (F i).epsD α) l (nhds (dqd.epsD α)))
    (hη0 : dqd.eta = 0) (l₀ : Fin 2) (k : ℂ) (hk : k ≠ dqd.oneBodyResEnergyZero) (α : Fin 2) :
    Filter.Tendsto (fun i ↦ (F i).oneElectronStationaryDot l₀ α k) l
      (nhds (dqd.oneElectronStationaryDot l₀ α k)) := by
  simp_rw [oneElectronStationaryDot_eq]
  have hnum : Filter.Tendsto (fun i ↦
      (k - ((F i).epsD (otherDot α) : ℂ) + Complex.I * (F i).gamma (otherDot α) (otherDot α)) *
          star ((F i).v l₀ α) +
        ((F i).vPrimeDot α - Complex.I * (F i).gamma α (otherDot α)) *
          star ((F i).v l₀ (otherDot α))) l
      (nhds ((k - (dqd.epsD (otherDot α) : ℂ) +
          Complex.I * dqd.gamma (otherDot α) (otherDot α)) * star (dqd.v l₀ α) +
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          star (dqd.v l₀ (otherDot α)))) := by
    have he := (Complex.continuous_ofReal.tendsto _).comp (heps (otherDot α))
    have h1 := (((tendsto_const_nhds (x := k)).sub he).add
      ((tendsto_gamma_ep dqd hv (otherDot α) (otherDot α)).const_mul Complex.I)).mul
      (hv l₀ α).star
    have h2 := ((tendsto_vPrimeDot_ep dqd hvp α).sub
      ((tendsto_gamma_ep dqd hv α (otherDot α)).const_mul Complex.I)).mul
      (hv l₀ (otherDot α)).star
    exact h1.add h2
  have hden : Filter.Tendsto (fun i ↦
      (k - (F i).oneBodyResEnergy .pos) * (k - (F i).oneBodyResEnergy .neg)) l
      (nhds ((k - dqd.oneBodyResEnergy .pos) * (k - dqd.oneBodyResEnergy .neg))) := by
    rw [oneBodyResEnergy_eq_zero_of_eta hη0 .pos, oneBodyResEnergy_eq_zero_of_eta hη0 .neg]
    exact Filter.Tendsto.mul
      ((tendsto_const_nhds (x := k)).sub (tendsto_oneBodyResEnergy_ep dqd hv hvp heps hη0 .pos))
      ((tendsto_const_nhds (x := k)).sub (tendsto_oneBodyResEnergy_ep dqd hv hvp heps hη0 .neg))
  have hne : (k - dqd.oneBodyResEnergy .pos) * (k - dqd.oneBodyResEnergy .neg) ≠ 0 := by
    rw [oneBodyResEnergy_eq_zero_of_eta hη0 .pos, oneBodyResEnergy_eq_zero_of_eta hη0 .neg]
    exact mul_ne_zero (sub_ne_zero.mpr hk) (sub_ne_zero.mpr hk)
  exact (hnum.div hden hne).const_mul _

namespace DoubleQuantumDot

/-! ### Exceptional-point limits for one-electron scattering states -/

/-- Convergence of the one-electron scattering quantum-dot amplitude $e_{\alpha, k}^{(\ell)}(t)$
to its exceptional-point form as $\eta \to 0$ along any family of open double quantum-dot
parameters converging to `dqd` at $\eta = 0$ from $\eta \neq 0$, away from the resonance pole
$k = E_R^{(1)0}$. -/
theorem tendsto_oneElectronScatteringDot_ep
    {ι : Type*} {l : Filter ι} {F : ι → DoubleQuantumDot} (dqd : DoubleQuantumDot)
    (hv : ∀ m α : Fin 2, Filter.Tendsto (fun i ↦ (F i).v m α) l (nhds (dqd.v m α)))
    (hvp : Filter.Tendsto (fun i ↦ (F i).vPrime) l (nhds dqd.vPrime))
    (heps : ∀ α : Fin 2, Filter.Tendsto (fun i ↦ (F i).epsD α) l (nhds (dqd.epsD α)))
    (hη0 : dqd.eta = 0) (hη_ne : ∀ᶠ i in l, (F i).eta ≠ 0)
    (l₀ : Fin 2) (k : ℝ) (hk : (k : ℂ) ≠ dqd.oneBodyResEnergyZero) (α : Fin 2) (t : ℝ) :
    Filter.Tendsto (fun i ↦ (F i).oneElectronScatteringDot l₀ k α t) l
      (nhds (dqd.oneElectronScatteringDotEP l₀ k α t)) := by
  have he (β : Fin 2) :=
    tendsto_oneElectronStationaryDot_ep dqd hv hvp heps hη0 l₀ (k : ℂ) hk β
  have hA : Filter.Tendsto (fun i ↦ (F i).lambdaZero α * (F i).oneElectronStationaryDot l₀ α k +
      Complex.I * ((F i).vPrimeDot α - Complex.I * (F i).gamma α (otherDot α)) *
        (F i).oneElectronStationaryDot l₀ (otherDot α) k) l
      (nhds (dqd.lambdaZero α * dqd.oneElectronStationaryDot l₀ α k +
        Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          dqd.oneElectronStationaryDot l₀ (otherDot α) k)) :=
    ((tendsto_lambdaZero_ep dqd hv heps α).mul (he α)).add
      ((((tendsto_vPrimeDot_ep dqd hvp α).sub
        ((tendsto_gamma_ep dqd hv α (otherDot α)).const_mul Complex.I)).const_mul
        Complex.I).mul (he (otherDot α)))
  have heta := tendsto_eta_ep dqd hv hvp heps hη0
  have hsinh := (tendsto_sinh_div_zero t).comp (tendsto_nhdsWithin_iff.mpr ⟨heta, hη_ne⟩)
  have hcosh := (tendsto_cosh_zero t).comp heta
  have hexp0 : Filter.Tendsto
      (fun i ↦ Complex.exp (-Complex.I * (F i).oneBodyResEnergyZero * (t : ℂ))) l
      (nhds (Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * (t : ℂ)))) :=
    (Complex.continuous_exp.tendsto _).comp
      ((((tendsto_oneBodyResEnergyZero_ep dqd hv heps).const_mul (-Complex.I)).mul_const (t : ℂ)))
  have hterm1 := (he α).mul_const (Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)))
  have hterm2 := ((hA.mul hsinh).sub ((he α).mul hcosh)).mul hexp0
  rw [mul_one] at hterm2
  have hlim := hterm1.add hterm2
  rw [← oneElectronScatteringDotEP_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [hη_ne] with i hi
  dsimp only [Function.comp_def]
  rw [oneElectronScatteringDot_eq, sum_branchSign]
  have hlam (s : BranchSign) : (F i).lambda α s.flip =
      (F i).lambdaZero α - (F i).etaSigned s / 2 := by
    rw [lambda_eq, lambdaZero_eq, etaSigned_flip]; ring
  have hexp_s (s : BranchSign) :
      Complex.exp (-Complex.I * (F i).oneBodyResEnergy s * (t : ℂ)) =
        Complex.exp (-Complex.I * (F i).oneBodyResEnergyZero * (t : ℂ)) *
          Complex.exp (((t : ℂ) / 2) * (F i).etaSigned s) := by
    rw [← Complex.exp_add, oneBodyResEnergy_eq, oneBodyResEnergyZero_eq]
    congr 1; ring_nf; simp [Complex.I_sq]; ring
  rw [hlam .pos, hlam .neg, hexp_s .pos, hexp_s .neg, etaSigned_pos, etaSigned_neg,
    show (t : ℂ) / 2 * -(F i).eta = -((t : ℂ) / 2) * (F i).eta by ring]
  field_simp [hi]; ring

/-- Convergence of the one-electron scattering lead wavefunction $g_{m, k}^{(\ell)}(x, t)$ to its
exceptional-point form as $\eta \to 0$ along any family converging to `dqd` at $\eta = 0$ from
$\eta \neq 0$, away from the resonance pole $k = E_R^{(1)0}$. -/
theorem tendsto_oneElectronScatteringLead_ep
    {ι : Type*} {l : Filter ι} {F : ι → DoubleQuantumDot} (dqd : DoubleQuantumDot)
    (hv : ∀ m α : Fin 2, Filter.Tendsto (fun i ↦ (F i).v m α) l (nhds (dqd.v m α)))
    (hvp : Filter.Tendsto (fun i ↦ (F i).vPrime) l (nhds dqd.vPrime))
    (heps : ∀ α : Fin 2, Filter.Tendsto (fun i ↦ (F i).epsD α) l (nhds (dqd.epsD α)))
    (hη0 : dqd.eta = 0) (hη_ne : ∀ᶠ i in l, (F i).eta ≠ 0)
    (l₀ : Fin 2) (k : ℝ) (hk : (k : ℂ) ≠ dqd.oneBodyResEnergyZero)
    (m : Fin 2) (x t : ℝ) :
    Filter.Tendsto (fun i ↦ (F i).oneElectronScatteringLead l₀ k m x t) l
      (nhds (dqd.oneElectronScatteringLeadEP l₀ k m x t)) := by
  have hsum : Filter.Tendsto
      (fun i ↦ ∑ α : Fin 2, (F i).v m α * (F i).oneElectronScatteringDot l₀ k α (t - x)) l
      (nhds (∑ α : Fin 2, dqd.v m α * dqd.oneElectronScatteringDotEP l₀ k α (t - x))) := by
    simp_rw [sum_fin2]
    exact ((hv m 0).mul
      (dqd.tendsto_oneElectronScatteringDot_ep hv hvp heps hη0 hη_ne l₀ k hk 0 (t - x))).add
      ((hv m 1).mul
        (dqd.tendsto_oneElectronScatteringDot_ep hv hvp heps hη0 hη_ne l₀ k hk 1 (t - x)))
  have hlim := (tendsto_const_nhds (x := (1 / (Real.sqrt (2 * Real.pi) : ℂ)) *
      (if m = l₀ then (1 : ℂ) else 0) * Complex.exp (Complex.I * (k : ℂ) * ((x : ℂ) - t)))).sub
    (((hsum.const_mul Complex.I).mul_const (heavisideZero (t - x) : ℂ)).mul_const
      (heavisideHalf x : ℂ))
  rw [← dqd.oneElectronScatteringLeadEP_eq_dot_delay l₀ k m x t] at hlim
  refine hlim.congr' ?_
  filter_upwards [hη_ne] with i hi
  exact (oneElectronScatteringLead_eq_dot_delay (F i) hi l₀ k m x t).symm

/-- Physical $\eta \to 0$ limit for $e_{\alpha, k}^{(\ell)}(t)$ when $\overline{\Gamma} > 0$,
automatically discharging the pole condition $(k : \mathbb{C}) \neq E_R^{(1)0}$ for all real
wavenumbers $k \in \mathbb{R}$. -/
theorem tendsto_oneElectronScatteringDot_ep_of_pos_gammaBar
    {ι : Type*} {l : Filter ι} {F : ι → DoubleQuantumDot} (dqd : DoubleQuantumDot)
    (hv : ∀ m α : Fin 2, Filter.Tendsto (fun i ↦ (F i).v m α) l (nhds (dqd.v m α)))
    (hvp : Filter.Tendsto (fun i ↦ (F i).vPrime) l (nhds dqd.vPrime))
    (heps : ∀ α : Fin 2, Filter.Tendsto (fun i ↦ (F i).epsD α) l (nhds (dqd.epsD α)))
    (hη0 : dqd.eta = 0) (hgamma : 0 < dqd.gammaBar) (hη_ne : ∀ᶠ i in l, (F i).eta ≠ 0)
    (l₀ : Fin 2) (k : ℝ) (α : Fin 2) (t : ℝ) :
    Filter.Tendsto (fun i ↦ (F i).oneElectronScatteringDot l₀ k α t) l
      (nhds (dqd.oneElectronScatteringDotEP l₀ k α t)) := by
  refine dqd.tendsto_oneElectronScatteringDot_ep hv hvp heps hη0 hη_ne l₀ k ?_ α t
  intro heq
  have him := congr_arg Complex.im heq
  have hE : dqd.oneBodyResEnergyZero.im = -dqd.gammaBar := by simp [oneBodyResEnergyZero_eq]
  simp only [Complex.ofReal_im, hE] at him
  linarith

/-- Physical $\eta \to 0$ limit for $g_{m, k}^{(\ell)}(x, t)$ when $\overline{\Gamma} > 0$,
valid for all real wavenumbers $k \in \mathbb{R}$. -/
theorem tendsto_oneElectronScatteringLead_ep_of_pos_gammaBar
    {ι : Type*} {l : Filter ι} {F : ι → DoubleQuantumDot} (dqd : DoubleQuantumDot)
    (hv : ∀ m α : Fin 2, Filter.Tendsto (fun i ↦ (F i).v m α) l (nhds (dqd.v m α)))
    (hvp : Filter.Tendsto (fun i ↦ (F i).vPrime) l (nhds dqd.vPrime))
    (heps : ∀ α : Fin 2, Filter.Tendsto (fun i ↦ (F i).epsD α) l (nhds (dqd.epsD α)))
    (hη0 : dqd.eta = 0) (hgamma : 0 < dqd.gammaBar) (hη_ne : ∀ᶠ i in l, (F i).eta ≠ 0)
    (l₀ : Fin 2) (k : ℝ) (m : Fin 2) (x t : ℝ) :
    Filter.Tendsto (fun i ↦ (F i).oneElectronScatteringLead l₀ k m x t) l
      (nhds (dqd.oneElectronScatteringLeadEP l₀ k m x t)) := by
  refine dqd.tendsto_oneElectronScatteringLead_ep hv hvp heps hη0 hη_ne l₀ k ?_ m x t
  intro heq
  have him := congr_arg Complex.im heq
  have hE : dqd.oneBodyResEnergyZero.im = -dqd.gammaBar := by simp [oneBodyResEnergyZero_eq]
  simp only [Complex.ofReal_im, hE] at him
  linarith

/-! ### Exceptional-point limits for time-evolving one-body resonant states and probabilities -/

/-- Convergence of the time-evolving one-body resonant dot amplitude $e_\alpha(t)$ to its
exceptional-point form `oneBodyResonantDotEP` as $\eta \to 0$ along any family converging to `dqd`
at $\eta = 0$ from $\eta \neq 0$. -/
theorem tendsto_oneBodyResonantDot_ep
    {ι : Type*} {l : Filter ι} {F : ι → DoubleQuantumDot} (dqd : DoubleQuantumDot)
    (hv : ∀ m α : Fin 2, Filter.Tendsto (fun i ↦ (F i).v m α) l (nhds (dqd.v m α)))
    (hvp : Filter.Tendsto (fun i ↦ (F i).vPrime) l (nhds dqd.vPrime))
    (heps : ∀ α : Fin 2, Filter.Tendsto (fun i ↦ (F i).epsD α) l (nhds (dqd.epsD α)))
    (hη0 : dqd.eta = 0) (hη_ne : ∀ᶠ i in l, (F i).eta ≠ 0)
    (ψ : Fin 2 → ℂ) (α : Fin 2) (t : ℝ) :
    Filter.Tendsto (fun i ↦ (F i).oneBodyResonantDot ψ α t) l
      (nhds (dqd.oneBodyResonantDotEP ψ α t)) := by
  have hA : Filter.Tendsto (fun i ↦ (F i).lambdaZero α * ψ α +
      Complex.I * ((F i).vPrimeDot α - Complex.I * (F i).gamma α (otherDot α)) *
        ψ (otherDot α)) l
      (nhds (dqd.lambdaZero α * ψ α +
        Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          ψ (otherDot α))) :=
    ((tendsto_lambdaZero_ep dqd hv heps α).mul_const _).add
      ((((tendsto_vPrimeDot_ep dqd hvp α).sub
        ((tendsto_gamma_ep dqd hv α (otherDot α)).const_mul Complex.I)).const_mul
        Complex.I).mul_const _)
  have heta := tendsto_eta_ep dqd hv hvp heps hη0
  have hsinh := (tendsto_sinh_div_zero t).comp (tendsto_nhdsWithin_iff.mpr ⟨heta, hη_ne⟩)
  have hcosh := (tendsto_cosh_zero t).comp heta
  have hexp0 : Filter.Tendsto
      (fun i ↦ Complex.exp (-Complex.I * (F i).oneBodyResEnergyZero * (t : ℂ))) l
      (nhds (Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * (t : ℂ)))) :=
    (Complex.continuous_exp.tendsto _).comp
      (((tendsto_oneBodyResEnergyZero_ep dqd hv heps).const_mul (-Complex.I)).mul_const (t : ℂ))
  have hlim := ((hA.neg.mul hsinh).add (hcosh.const_mul (ψ α))).mul hexp0
  rw [mul_one, show (-(dqd.lambdaZero α * ψ α +
      Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * ψ (otherDot α)) *
      (t : ℂ) + ψ α) * Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * (t : ℂ)) =
      dqd.oneBodyResonantDotEP ψ α t by rw [oneBodyResonantDotEP_eq]; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [hη_ne] with i hi
  dsimp only [Function.comp_def]
  rw [oneBodyResonantDot_eq, sum_branchSign]
  have hlam (s : BranchSign) : (F i).lambda α s.flip =
      (F i).lambdaZero α - (F i).etaSigned s / 2 := by
    rw [lambda_eq, lambdaZero_eq, etaSigned_flip]; ring
  have hexp_s (s : BranchSign) :
      Complex.exp (-Complex.I * (F i).oneBodyResEnergy s * (t : ℂ)) =
        Complex.exp (-Complex.I * (F i).oneBodyResEnergyZero * (t : ℂ)) *
          Complex.exp (((t : ℂ) / 2) * (F i).etaSigned s) := by
    rw [← Complex.exp_add, oneBodyResEnergy_eq, oneBodyResEnergyZero_eq]
    congr 1; ring_nf; simp [Complex.I_sq]; ring
  have hlamP : (F i).lambda α .neg = (F i).lambdaZero α - (F i).etaSigned .pos / 2 := hlam .pos
  have hlamN : (F i).lambda α .pos = (F i).lambdaZero α - (F i).etaSigned .neg / 2 := hlam .neg
  rw [BranchSign.flip_pos, BranchSign.flip_neg, hlamP, hlamN, hexp_s .pos, hexp_s .neg,
    etaSigned_pos, etaSigned_neg,
    show (t : ℂ) / 2 * -(F i).eta = -((t : ℂ) / 2) * (F i).eta by ring]
  field_simp [hi]; ring

/-- Convergence of the time-evolving one-body resonant lead wavefunction $g_m(x, t)$ to its
exceptional-point form `oneBodyResonantLeadEP` as $\eta \to 0$ along any family converging to `dqd`
at $\eta = 0$ from $\eta \neq 0$. -/
theorem tendsto_oneBodyResonantLead_ep
    {ι : Type*} {l : Filter ι} {F : ι → DoubleQuantumDot} (dqd : DoubleQuantumDot)
    (hv : ∀ m α : Fin 2, Filter.Tendsto (fun i ↦ (F i).v m α) l (nhds (dqd.v m α)))
    (hvp : Filter.Tendsto (fun i ↦ (F i).vPrime) l (nhds dqd.vPrime))
    (heps : ∀ α : Fin 2, Filter.Tendsto (fun i ↦ (F i).epsD α) l (nhds (dqd.epsD α)))
    (hη0 : dqd.eta = 0) (hη_ne : ∀ᶠ i in l, (F i).eta ≠ 0)
    (ψ : Fin 2 → ℂ) (m : Fin 2) (x t : ℝ) :
    Filter.Tendsto (fun i ↦ (F i).oneBodyResonantLead ψ m x t) l
      (nhds (dqd.oneBodyResonantLeadEP ψ m x t)) := by
  have hsum : Filter.Tendsto
      (fun i ↦ ∑ α : Fin 2, (F i).v m α * (F i).oneBodyResonantDot ψ α (t - x)) l
      (nhds (∑ α : Fin 2, dqd.v m α * dqd.oneBodyResonantDotEP ψ α (t - x))) := by
    simp_rw [sum_fin2]
    exact ((hv m 0).mul
      (dqd.tendsto_oneBodyResonantDot_ep hv hvp heps hη0 hη_ne ψ 0 (t - x))).add
      ((hv m 1).mul
        (dqd.tendsto_oneBodyResonantDot_ep hv hvp heps hη0 hη_ne ψ 1 (t - x)))
  have hlim := (((hsum.const_mul (-Complex.I)).mul_const (heavisideZero (t - x) : ℂ)).mul_const
    (heavisideHalf x : ℂ))
  rw [← dqd.oneBodyResonantLeadEP_eq_dot_retarded hη0 ψ m x t] at hlim
  refine hlim.congr' ?_
  filter_upwards [hη_ne] with i hi
  exact (oneBodyResonantLead_eq_dot_retarded (F i) hi ψ m x t).symm

/-- Convergence of the general one-electron lead existence probability distribution
$P_m^{(1)}(x, t)$ to its exceptional-point value as $\eta \to 0$. -/
theorem tendsto_oneBodyResonant_leadExistenceProb_ep
    {ι : Type*} {l : Filter ι} {F : ι → DoubleQuantumDot} (dqd : DoubleQuantumDot)
    (hv : ∀ m α : Fin 2, Filter.Tendsto (fun i ↦ (F i).v m α) l (nhds (dqd.v m α)))
    (hvp : Filter.Tendsto (fun i ↦ (F i).vPrime) l (nhds dqd.vPrime))
    (heps : ∀ α : Fin 2, Filter.Tendsto (fun i ↦ (F i).epsD α) l (nhds (dqd.epsD α)))
    (hη0 : dqd.eta = 0) (hη_ne : ∀ᶠ i in l, (F i).eta ≠ 0)
    (ψ : Fin 2 → ℂ) (m : Fin 2) (x t : ℝ) :
    Filter.Tendsto (fun i ↦ leadExistenceProb ((F i).oneBodyResonantWavefunction ψ) m x t) l
      (nhds (leadExistenceProb (dqd.oneBodyResonantWavefunctionEP ψ) m x t)) := by
  simpa only [leadExistenceProb_def, oneBodyResonantWavefunction_lead,
      oneBodyResonantWavefunctionEP_lead, Function.comp_def] using
    (Complex.continuous_normSq.tendsto _).comp
      (dqd.tendsto_oneBodyResonantLead_ep hv hvp heps hη0 hη_ne ψ m x t)

/-- Convergence of the general one-electron quantum-dot survival probability $Q^{(1)}(t)$ to its
exceptional-point value as $\eta \to 0$. -/
theorem tendsto_oneBodyResonant_survivalProb_ep
    {ι : Type*} {l : Filter ι} {F : ι → DoubleQuantumDot} (dqd : DoubleQuantumDot)
    (hv : ∀ m α : Fin 2, Filter.Tendsto (fun i ↦ (F i).v m α) l (nhds (dqd.v m α)))
    (hvp : Filter.Tendsto (fun i ↦ (F i).vPrime) l (nhds dqd.vPrime))
    (heps : ∀ α : Fin 2, Filter.Tendsto (fun i ↦ (F i).epsD α) l (nhds (dqd.epsD α)))
    (hη0 : dqd.eta = 0) (hη_ne : ∀ᶠ i in l, (F i).eta ≠ 0)
    (ψ : Fin 2 → ℂ) (t : ℝ) :
    Filter.Tendsto (fun i ↦ oneElectronSurvivalProb ((F i).oneBodyResonantWavefunction ψ) t) l
      (nhds (oneElectronSurvivalProb (dqd.oneBodyResonantWavefunctionEP ψ) t)) := by
  have h (α : Fin 2) := (Complex.continuous_normSq.tendsto _).comp
    (dqd.tendsto_oneBodyResonantDot_ep hv hvp heps hη0 hη_ne ψ α t)
  simpa [oneElectronSurvivalProb_def, sum_fin2, oneBodyResonantWavefunction_dot,
    oneBodyResonantWavefunctionEP_dot] using (h 0).add (h 1)

/-! ### Decay-rate and relaxation-time comparisons between one- and two-body resonant states -/

/-- Nonnegativity of the one-body inverse relaxation rate $2\overline{\Gamma} - |\mathrm{Re}(\eta)|
\ge 0$. -/
theorem oneBody_decayRate_nonneg (dqd : DoubleQuantumDot) :
    0 ≤ 2 * dqd.gammaBar - |dqd.eta.re| := by
  linarith [dqd.abs_re_eta_half_le_gammaBar]

/-- When $\overline{\Gamma} > 0$, the two-body decay rate $4\overline{\Gamma}$ strictly exceeds
the one-body inverse relaxation rate $2\overline{\Gamma} - |\mathrm{Re}(\eta)|$. -/
theorem twoBody_decayRate_gt_oneBody_decayRate
    (dqd : DoubleQuantumDot) (hgamma : 0 < dqd.gammaBar) :
    2 * dqd.gammaBar - |dqd.eta.re| < 4 * dqd.gammaBar := by
  linarith [abs_nonneg dqd.eta.re]

/-- For $\overline{\Gamma} > 0$ and $t > 0$, the two-electron survival probability
$Q^{(2)}(t) = \e^{-4\overline{\Gamma} t}$ is strictly smaller than the one-body decay envelope
$\e^{-(2\overline{\Gamma} - |\mathrm{Re}(\eta)|) t}$. -/
theorem twoBody_survivalProb_lt_oneBody_decayExp
    (dqd : DoubleQuantumDot) (hgamma : 0 < dqd.gammaBar) {t : ℝ} (ht : 0 < t) :
    twoElectronSurvivalProb dqd.twoBodyResonantWavefunction t <
      Real.exp (-(2 * dqd.gammaBar - |dqd.eta.re|) * t) := by
  rw [dqd.twoBodyResonant_survivalProb t, Real.exp_lt_exp]
  have hrate := dqd.twoBody_decayRate_gt_oneBody_decayRate hgamma
  nlinarith

end DoubleQuantumDot

/-! ### Parallel-coupled DQD $\Gamma \to |\epsilon|$ limit specializations -/

private lemma parallelDQD_limit_setup {ι : Type*} {l : Filter ι} {V : ι → ℝ}
    {v₀ eps uPrime : ℝ} (heq : v₀ ^ 2 = |eps|) (hV : Filter.Tendsto V l (nhds v₀))
    (hV_ne : ∀ᶠ i in l, (V i) ^ 2 ≠ |eps|) :
    let F : ι → DoubleQuantumDot := fun i ↦ parallelDQD (V i) eps uPrime
    let dqd : DoubleQuantumDot := parallelDQD v₀ eps uPrime
    (∀ m α : Fin 2, Filter.Tendsto (fun i ↦ (F i).v m α) l (nhds (dqd.v m α))) ∧
      Filter.Tendsto (fun i ↦ (F i).vPrime) l (nhds dqd.vPrime) ∧
      (∀ α : Fin 2, Filter.Tendsto (fun i ↦ (F i).epsD α) l (nhds (dqd.epsD α))) ∧
      dqd.eta = 0 ∧ (∀ᶠ i in l, (F i).eta ≠ 0) := by
  have hη0 : (parallelDQD v₀ eps uPrime).eta = 0 :=
    (parallelDQD_eta_eq_zero_iff v₀ eps uPrime).mpr (by rw [show v₀ ^ 4 = (v₀ ^ 2) ^ 2 by ring,
      heq, sq_abs])
  have hη_ne : ∀ᶠ i in l, (parallelDQD (V i) eps uPrime).eta ≠ 0 := by
    filter_upwards [hV_ne] with i hi
    intro h0
    have h4 := (parallelDQD_eta_eq_zero_iff (V i) eps uPrime).mp h0
    have hsq : ((V i) ^ 2) ^ 2 = |eps| ^ 2 := by rw [sq_abs eps]; linear_combination h4
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exact hi hpos
    · have : 0 ≤ (V i) ^ 2 := sq_nonneg _
      have : 0 ≤ |eps| := abs_nonneg _
      have h0' : (V i) ^ 2 = 0 := by linarith
      have habs : |eps| = 0 := by linarith
      exact hi (h0'.trans habs.symm)
  exact ⟨fun _ _ ↦ (Complex.continuous_ofReal.tendsto _).comp hV, tendsto_const_nhds,
    fun _ ↦ tendsto_const_nhds, hη0, hη_ne⟩

/-- Parallel-coupled DQD $\Gamma \to |\epsilon|$ limit for the one-electron existence probability
$P_m^{(1)}(x, t)$ on $0 < x < t$. -/
theorem parallelDQD_oneBody_existenceProb_tendsto_eq
    {ι : Type*} {l : Filter ι} {V : ι → ℝ} {v₀ eps uPrime : ℝ}
    (heq : v₀ ^ 2 = |eps|) (hV : Filter.Tendsto V l (nhds v₀))
    (hV_ne : ∀ᶠ i in l, (V i) ^ 2 ≠ |eps|) (m : Fin 2) {x t : ℝ} (hx : 0 < x) (hxt : x < t) :
    Filter.Tendsto (fun i ↦ leadExistenceProb
      ((parallelDQD (V i) eps uPrime).oneBodyResonantWavefunction parallelSymmetricDotState)
      m x t) l
      (nhds (2 * Complex.normSq (((|eps| * (t - x) - 1 : ℝ) : ℂ)) *
        |eps| * Real.exp (-2 * |eps| * (t - x)))) := by
  obtain ⟨hv, hvp, heps, hη0, hη_ne⟩ := parallelDQD_limit_setup (uPrime := uPrime) heq hV hV_ne
  have hlim := (parallelDQD v₀ eps uPrime).tendsto_oneBodyResonant_leadExistenceProb_ep
    hv hvp heps hη0 hη_ne parallelSymmetricDotState m x t
  have hval := (parallelDQD_oneBody_existenceProb_eq v₀ eps uPrime heq m hx hxt).2.2
  rw [heq] at hval
  rwa [hval] at hlim

/-- Parallel-coupled DQD $\Gamma \to |\epsilon|$ limit for the one-electron survival probability
$Q^{(1)}(t)$. -/
theorem parallelDQD_oneBody_survivalProb_tendsto_eq
    {ι : Type*} {l : Filter ι} {V : ι → ℝ} {v₀ eps uPrime : ℝ}
    (heq : v₀ ^ 2 = |eps|) (hV : Filter.Tendsto V l (nhds v₀))
    (hV_ne : ∀ᶠ i in l, (V i) ^ 2 ≠ |eps|) (t : ℝ) :
    Filter.Tendsto (fun i ↦ oneElectronSurvivalProb
      ((parallelDQD (V i) eps uPrime).oneBodyResonantWavefunction parallelSymmetricDotState) t) l
      (nhds ((1 / 2 : ℝ) * (∑ α : Fin 2,
        Complex.normSq ((Complex.I * ((parallelDQD v₀ eps uPrime).epsD α : ℂ) +
          ((|eps| : ℝ) : ℂ)) * (t : ℂ) - 1)) * Real.exp (-2 * |eps| * t))) := by
  obtain ⟨hv, hvp, heps, hη0, hη_ne⟩ := parallelDQD_limit_setup (uPrime := uPrime) heq hV hV_ne
  have hlim := (parallelDQD v₀ eps uPrime).tendsto_oneBodyResonant_survivalProb_ep
    hv hvp heps hη0 hη_ne parallelSymmetricDotState t
  have hval := (parallelDQD_oneBody_survivalProb_eq v₀ eps uPrime heq t).2.2
  rw [heq] at hval
  rwa [hval] at hlim

/-- Parallel-coupled DQD $\Gamma \to |\epsilon|$ limit for the two-electron mixed lead-dot
existence probability $P_{m\mathrm{d}}^{(2)}(x, t)$ on $0 < x < t$. -/
theorem parallelDQD_twoBody_existenceProb_tendsto_eq
    {ι : Type*} {l : Filter ι} {V : ι → ℝ} {v₀ eps uPrime : ℝ}
    (heq : v₀ ^ 2 = |eps|) (hV : Filter.Tendsto V l (nhds v₀))
    (hV_ne : ∀ᶠ i in l, (V i) ^ 2 ≠ |eps|) (m : Fin 2) {x t : ℝ} (hx : 0 < x) (hxt : x < t) :
    Filter.Tendsto (fun i ↦ leadDotExistenceProb
      ((parallelDQD (V i) eps uPrime).twoBodyResonantWavefunction) m x t) l
      (nhds ((∑ α : Fin 2, Complex.normSq ((Complex.I *
        ((parallelDQD v₀ eps uPrime).epsD α : ℂ) - ((|eps| : ℝ) : ℂ)) * (x : ℂ) - 1)) *
        |eps| * Real.exp (-2 * |eps| * (2 * t - x)))) := by
  obtain ⟨hv, hvp, heps, hη0, hη_ne⟩ := parallelDQD_limit_setup (uPrime := uPrime) heq hV hV_ne
  have hlim := (parallelDQD v₀ eps uPrime).tendsto_twoBodyResonant_leadDotExistenceProb_ep
    hv hvp heps hη0 hη_ne m x t
  have hval := (parallelDQD_twoBody_existenceProb_eq v₀ eps uPrime heq m hx hxt).2
  rw [heq] at hval
  rwa [hval] at hlim

end Papers.arxiv_2403_10251
