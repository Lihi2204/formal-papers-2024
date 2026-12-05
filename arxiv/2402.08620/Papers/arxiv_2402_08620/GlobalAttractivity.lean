module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Juan C. Muñoz-Sánchez, J. Tomás Lázaro, Julia Hillung, María J. Olmo-Uceda, Josep Sardanyés, and
Santiago F. Elena, "Quasineutral multistability in an epidemiological-like model for
defective-helper betacoronavirus infection in cell cultures", arXiv:2402.08620 (v2),
https://arxiv.org/abs/2402.08620. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2402_08620.ConservationEstimates
public import Papers.arxiv_2402_08620.LyapunovBoundedness
public import Papers.arxiv_2402_08620.Model

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Convergence and Global Attractivity of $\Pi_{V D}$ for High Burst Size

This module proves that every nonnegative forward trajectory of the betacoronavirus ODE system
converges as $t \to +\infty$ to a single equilibrium point in
$\{\mathcal{O}\} \cup \Pi_{C C_D} \cup \Pi_{C_D D} \cup \Pi_{V D}$, and establishes the global
attractivity of $\Pi_{V D}$ in the high-burst regime $B \ge 1 + \beta + \delta$ (Section 4.1,
line 561; Section 4.2, line 575) for arbitrary initial MOI $m > 0$ (with $V_0 > 0$) via the
monotone helper-virus potential $U(x) = V + (\eta / \kappa)(C_V + C_{DV})$.

## Main declarations

* `Papers.arxiv_2402_08620.helperVirusPotential`: the helper-virus Lyapunov potential
  $U(x) = V + (\eta / \kappa)(C_V + C_{DV})$.
* `Papers.arxiv_2402_08620.hasDerivAt_helperVirusPotential`: exact derivative identity
  $\dot{U} = \alpha \eta (1 - 1 / \kappa) C_V + \iota (\eta / \kappa - 1) V (C + C_D)$.
* `Papers.arxiv_2402_08620.monotoneOn_helperVirusPotential`: monotonicity of $U(x(t))$ on
  $[0, T]$ along any nonnegative solution whenever $B \ge 1 + \beta + \delta$.
* `Papers.arxiv_2402_08620.tendsto_equilibrium_of_globalForwardSolution`: for every parameter
  vector `p` and every $x_0 \in [0, \infty)^6$, `globalForwardSolution p x₀ hx₀` converges as
  $t \to +\infty$ to an equilibrium point in
  $\{\mathcal{O}\} \cup \Pi_{C C_D} \cup \Pi_{C_D D} \cup \Pi_{V D}$.
* `Papers.arxiv_2402_08620.tendsto_planeVD_of_high_burst`: whenever $B \ge 1 + \beta + \delta$
  and $V(x_0) + C_V(x_0) + C_{DV}(x_0) > 0$, `globalForwardSolution p x₀ hx₀` converges to a point
  $(0, 0, 0, 0, V_f, D_f) \in \Pi_{V D}$ with $V_f \ge U(x_0) > 0$ and $C_T(t) \to 0$.
* `Papers.arxiv_2402_08620.section42_estimates_of_high_burst`: unconditional Section 4.2
  conservation laws, parameter-identification formulas, and next-passage MOI bounds for all
  $B \ge 1 + \beta + \delta$ and all initial conditions $(C_0, 0, 0, 0, V_0, D_0)$ with $C_0 > 0$,
  $V_0 > 0$, $D_0 \ge 0$ (arbitrary MOI $m > 0$).
* `Papers.arxiv_2402_08620.low_moi_high_burst_witness`: concrete low-MOI ($m = 0.01 < 1$,
  $V_0 = 0.0075 < C_0 = 1$) intended-domain witness confirming convergence to $\Pi_{V D}$.

## Source correspondence

All references are to `MunozLazHillOlmSardElena24_v2.tex`
(`arXiv:2402.08620v2`):
* Section 4.1 (line 561) and Section 4.2 (line 575): global attractivity of $\Pi_{V D}$ for
  $B > 1 + \beta + \delta$ from any initial infection condition with $V_0 > 0$
  (`tendsto_equilibrium_of_globalForwardSolution`, `tendsto_planeVD_of_high_burst`,
  `section42_estimates_of_high_burst`).

## Formalization Notes

None in this module. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2402_08620

open Set Filter MeasureTheory
open scoped Topology

/-! ### Helper-virus monotone potential $U(x) = V + (\eta / \kappa)(C_V + C_{DV})$ -/

/-- Helper-virus Lyapunov potential $U(x) = V + (\eta / \kappa)(C_V + C_{DV})$, which is
monotonically nondecreasing along nonnegative trajectories whenever $B \ge 1 + \beta + \delta$. -/
noncomputable def helperVirusPotential (p : Params) (x : State) : ℝ :=
  stateV x + (p.eta / p.kappa) * (stateCV x + stateCDV x)

/-- Definitional equation for `helperVirusPotential`. -/
lemma helperVirusPotential_def (p : Params) (x : State) :
    helperVirusPotential p x = stateV x + (p.eta / p.kappa) * (stateCV x + stateCDV x) := rfl

/-- Exact derivative of $U(x(t))$ along any ODE solution:
$\dot{U} = \alpha \eta (1 - 1 / \kappa) C_V + \iota (\eta / \kappa - 1) V (C + C_D)$. -/
theorem hasDerivAt_helperVirusPotential {p : Params} {x : ℝ → State} {I : Set ℝ}
    (hx : IsSolutionOn p x I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => helperVirusPotential p (x s))
      (p.α * p.eta * (1 - 1 / p.kappa) * stateCV (x t) +
        p.ι * (p.eta / p.kappa - 1) * stateV (x t) * (stateC (x t) + stateCD (x t))) t := by
  have hV := hx.hasDerivAt_V ht
  have hCV := hx.hasDerivAt_CV ht
  have hCDV := hx.hasDerivAt_CDV ht
  have hsum := hV.add ((hCV.add hCDV).const_mul (p.eta / p.kappa))
  refine hsum.congr_deriv ?_
  ring

private lemma continuousOn_coord_ga {x : ℝ → State} {s : Set ℝ} (hcont : ContinuousOn x s)
    (i : Fin 6) : ContinuousOn (fun t => x t i) s :=
  (continuous_apply i).comp_continuousOn
    ((EuclideanSpace.equiv (Fin 6) ℝ).continuous.comp_continuousOn hcont)

/-- Monotonicity of $U(x(t)) = V(t) + (\eta / \kappa)(C_V(t) + C_{DV}(t))$ along any nonnegative
continuous solution on $[0, T]$ whenever $B \ge 1 + \beta + \delta$. -/
theorem monotoneOn_helperVirusPotential {p : Params} (hB : 1 + p.β + p.δ ≤ p.B)
    {x : ℝ → State} {T : ℝ} (hsol : IsSolutionOn p x (Icc 0 T))
    (hcont : ContinuousOn x (Icc 0 T)) (hnn : ∀ t ∈ Icc 0 T, x t ∈ nonnegOrthant) :
    MonotoneOn (fun t => helperVirusPotential p (x t)) (Icc 0 T) := by
  have h1κ : 0 ≤ 1 - 1 / p.kappa := by
    have hlt : 1 / p.kappa < 1 := by
      rw [div_lt_one p.kappa_pos]
      exact p.one_lt_kappa
    linarith
  have hηκ : 0 ≤ p.eta / p.kappa - 1 := by
    rw [sub_nonneg, p.eta_div_kappa, one_le_div p.one_add_β_add_δ_pos]
    exact hB
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
    (f' := fun t => p.α * p.eta * (1 - 1 / p.kappa) * stateCV (x t) +
      p.ι * (p.eta / p.kappa - 1) * stateV (x t) * (stateC (x t) + stateCD (x t))) ?_ ?_ ?_
  · have hCV := continuousOn_coord_ga hcont 1
    have hCDV := continuousOn_coord_ga hcont 3
    have hV := continuousOn_coord_ga hcont 4
    exact hV.add (continuousOn_const.mul (hCV.add hCDV))
  · intro t ht
    exact (hasDerivAt_helperVirusPotential hsol (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    have hm := (mem_nonnegOrthant_iff (x t)).mp (hnn t (interior_subset ht))
    have hα := p.α_pos.le
    have hη := p.eta_pos.le
    have hι := p.ι_pos.le
    have hc := hm.1
    have hcv := hm.2.1
    have hcd := hm.2.2.1
    have hv := hm.2.2.2.2.1
    positivity

/-! ### Universal convergence to an equilibrium for every nonnegative trajectory -/

private lemma integrableOn_of_const_mul_ga {f : ℝ → ℝ} {s : Set ℝ} {c : ℝ} (hc : c ≠ 0)
    (hf : IntegrableOn (fun t => c * f t) s) : IntegrableOn f s := by
  have h : Integrable (fun t => c⁻¹ * (c * f t)) (volume.restrict s) := hf.const_mul c⁻¹
  simpa [IntegrableOn, inv_mul_cancel_left₀ hc] using h

private lemma tendsto_zero_of_hasDerivAt_tendsto {f f' : ℝ → ℝ} {L c : ℝ}
    (hderiv : ∀ t ≥ 0, HasDerivAt f (f' t) t)
    (hf_lim : Tendsto f atTop (𝓝 L)) (hf'_lim : Tendsto f' atTop (𝓝 c)) :
    c = 0 := by
  have hdiff : Tendsto (fun n : ℕ => f ((n : ℝ) + 1) - f (n : ℝ)) atTop (𝓝 (L - L)) :=
    (hf_lim.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub
      (hf_lim.comp tendsto_natCast_atTop_atTop)
  rw [sub_self] at hdiff
  have hex : ∀ n : ℕ, ∃ ξ ∈ Ioo (n : ℝ) ((n : ℝ) + 1),
      f' ξ = f ((n : ℝ) + 1) - f (n : ℝ) := fun n => by
    have hlt : (n : ℝ) < (n : ℝ) + 1 := by linarith
    have hcont : ContinuousOn f (Icc (n : ℝ) ((n : ℝ) + 1)) := fun t ht =>
      (hderiv t (le_trans (Nat.cast_nonneg n) ht.1)).continuousAt.continuousWithinAt
    have hd : ∀ t ∈ Ioo (n : ℝ) ((n : ℝ) + 1), HasDerivAt f (f' t) t := fun t ht =>
      hderiv t (le_trans (Nat.cast_nonneg n) ht.1.le)
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hd
    refine ⟨ξ, hξ_mem, ?_⟩
    have h1 : ((n : ℝ) + 1) - (n : ℝ) = 1 := by ring
    rw [h1, div_one] at hξ_eq
    exact hξ_eq
  choose ξ hξ_mem hξ_eq using hex
  have hξ_top : Tendsto ξ atTop atTop :=
    tendsto_atTop_mono (fun n => (hξ_mem n).1.le) tendsto_natCast_atTop_atTop
  have hlim_c : Tendsto (fun n : ℕ => f' (ξ n)) atTop (𝓝 c) := hf'_lim.comp hξ_top
  have hlim_0 : Tendsto (fun n : ℕ => f' (ξ n)) atTop (𝓝 0) := by
    simpa only [hξ_eq] using hdiff
  exact tendsto_nhds_unique hlim_c hlim_0

/-- Every global forward solution starting in `nonnegOrthant` converges as $t \to +\infty$ to a
nonnegative equilibrium point $x_\infty$ satisfying `vectorField p x∞ = 0` (hence lying in
$\{\mathcal{O}\} \cup \Pi_{C C_D} \cup \Pi_{C_D D} \cup \Pi_{V D}$). -/
theorem tendsto_equilibrium_of_globalForwardSolution (p : Params) (x₀ : State)
    (hx₀ : x₀ ∈ nonnegOrthant) :
    let x := globalForwardSolution p x₀ hx₀
    ∃ xInf : State,
      xInf ∈ nonnegOrthant ∧
      vectorField p xInf = 0 ∧
      (xInf = origin ∨ xInf ∈ planeCCD ∨ xInf ∈ planeCDD ∨ xInf ∈ planeVD) ∧
      Tendsto x atTop (𝓝 xInf) := by
  intro x
  have hsol : IsSolutionOn p x (Ici 0) := isSolutionOn_globalForwardSolution p x₀ hx₀
  have hcont : Continuous x := continuous_globalForwardSolution p x₀ hx₀
  have hnn : ∀ t ≥ 0, x t ∈ nonnegOrthant :=
    fun t ht => mem_nonnegOrthant_globalForwardSolution p x₀ hx₀ ht
  -- Step 1: C_T(t) and L(x(t)) are antitone and bounded below by 0, so both converge.
  have hCT_anti : Antitone (fun t => totalCells (x (max t 0))) := by
    intro a b hab
    have hmax : max a 0 ≤ max b 0 := max_le_max hab le_rfl
    exact antitoneOn_totalCells (fun s hs => hsol s hs.1) hcont.continuousOn
      (fun s hs => hnn s hs.1) ⟨le_max_right _ _, hmax⟩ (right_mem_Icc.mpr (le_max_right _ _)) hmax
  have hCT_lim : Tendsto (fun t => totalCells (x t)) atTop
      (𝓝 (⨅ t : ℝ, totalCells (x (max t 0)))) := by
    have hbdd : BddBelow (Set.range fun t : ℝ => totalCells (x (max t 0))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨t, rfl⟩
      have hm := (mem_nonnegOrthant_iff (x (max t 0))).mp (hnn _ (le_max_right _ _))
      dsimp only; rw [totalCells_def]
      linarith [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1]
    refine (tendsto_atTop_ciInf hCT_anti hbdd).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [max_eq_left ht]
  have hL_anti : Antitone (fun t => totalParticleEnergy p (x (max t 0))) := by
    intro a b hab
    have hmax : max a 0 ≤ max b 0 := max_le_max hab le_rfl
    exact antitoneOn_totalParticleEnergy (fun s hs => hsol s hs.1) hcont.continuousOn
      (fun s hs => hnn s hs.1) ⟨le_max_right _ _, hmax⟩ (right_mem_Icc.mpr (le_max_right _ _)) hmax
  have hL_lim : Tendsto (fun t => totalParticleEnergy p (x t)) atTop
      (𝓝 (⨅ t : ℝ, totalParticleEnergy p (x (max t 0)))) := by
    have hbdd : BddBelow (Set.range fun t : ℝ => totalParticleEnergy p (x (max t 0))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨t, rfl⟩
      have hm := (mem_nonnegOrthant_iff (x (max t 0))).mp (hnn _ (le_max_right _ _))
      dsimp only; rw [totalParticleEnergy_def, totalCells_def]
      have hB := p.B_pos.le
      have hCT_nn : 0 ≤ stateC (x (max t 0)) + stateCV (x (max t 0)) +
          stateCD (x (max t 0)) + stateCDV (x (max t 0)) := by
        linarith [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1]
      nlinarith [hm.2.2.2.2.1, hm.2.2.2.2.2]
    refine (tendsto_atTop_ciInf hL_anti hbdd).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [max_eq_left ht]
  -- Step 2: Integrability of C_V, C_{DV}, and the infection flux ι V (C + C_D) on (0, ∞).
  have hαSum_int : IntegrableOn (fun t => p.α * (stateCV (x t) + stateCDV (x t))) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun t ht => (hsol.hasDerivAt_totalCells ht).neg.congr_deriv (by ring))
      (fun t ht => by
        have hm := (mem_nonnegOrthant_iff (x t)).mp (hnn t ht.le)
        exact mul_nonneg p.α_pos.le (add_nonneg hm.2.1 hm.2.2.2.1))
      hCT_lim.neg
  have hSum_int : IntegrableOn (fun t => stateCV (x t) + stateCDV (x t)) (Ioi 0) :=
    integrableOn_of_const_mul_ga (ne_of_gt p.α_pos) hαSum_int
  have hCV_int : IntegrableOn (fun t => stateCV (x t)) (Ioi 0) := by
    have haes : AEStronglyMeasurable (fun t => stateCV (x t)) (volume.restrict (Ioi 0)) :=
      (continuousOn_coord_ga hcont.continuousOn 1).aestronglyMeasurable measurableSet_Ioi
    refine hSum_int.mono' haes ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    have hm := (mem_nonnegOrthant_iff (x t)).mp (hnn t ht.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hm.2.1]
    linarith [hm.2.2.2.1]
  have hCDV_int : IntegrableOn (fun t => stateCDV (x t)) (Ioi 0) := by
    have haes : AEStronglyMeasurable (fun t => stateCDV (x t)) (volume.restrict (Ioi 0)) :=
      (continuousOn_coord_ga hcont.continuousOn 3).aestronglyMeasurable measurableSet_Ioi
    refine hSum_int.mono' haes ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    have hm := (mem_nonnegOrthant_iff (x t)).mp (hnn t ht.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hm.2.2.2.1]
    linarith [hm.2.1]
  have hLderiv_int : IntegrableOn
      (fun t => p.ι * (stateV (x t) * (stateC (x t) + stateCD (x t)) +
        stateD (x t) * (stateC (x t) + stateCV (x t)))) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun t ht => (hasDerivAt_totalParticleEnergy hsol ht).neg.congr_deriv (by ring))
      (fun t ht => by
        have hm := (mem_nonnegOrthant_iff (x t)).mp (hnn t ht.le)
        have hι := p.ι_pos.le
        have hc := hm.1; have hcv := hm.2.1; have hcd := hm.2.2.1
        have hv := hm.2.2.2.2.1; have hd := hm.2.2.2.2.2
        positivity)
      hL_lim.neg
  have hVflux_int : IntegrableOn (fun t => p.ι * stateV (x t) * (stateC (x t) + stateCD (x t)))
      (Ioi 0) := by
    have haes : AEStronglyMeasurable
        (fun t => p.ι * stateV (x t) * (stateC (x t) + stateCD (x t)))
        (volume.restrict (Ioi 0)) := by
      have hc4 := continuousOn_coord_ga (hcont.continuousOn (s := Ioi 0)) 4
      have hc0 := continuousOn_coord_ga (hcont.continuousOn (s := Ioi 0)) 0
      have hc2 := continuousOn_coord_ga (hcont.continuousOn (s := Ioi 0)) 2
      exact ((continuousOn_const.mul hc4).mul (hc0.add hc2)).aestronglyMeasurable
        measurableSet_Ioi
    refine hLderiv_int.mono' haes ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    have hm := (mem_nonnegOrthant_iff (x t)).mp (hnn t ht.le)
    have hι := p.ι_pos.le
    have hc := hm.1; have hcv := hm.2.1; have hcd := hm.2.2.1
    have hv := hm.2.2.2.2.1; have hd := hm.2.2.2.2.2
    have hnn1 : 0 ≤ p.ι * stateV (x t) * (stateC (x t) + stateCD (x t)) := by positivity
    have hnn2 : 0 ≤ p.ι * (stateD (x t) * (stateC (x t) + stateCV (x t))) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn1]
    linarith
  -- Step 3: C_V + C_{DV} → 0, hence C_V → 0 and C_{DV} → 0.
  have hSum_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s => stateCV (x s) + stateCDV (x s))
        (p.ι * stateV (x t) * (stateC (x t) + stateCD (x t)) -
          p.α * (stateCV (x t) + stateCDV (x t))) t := fun t ht =>
    ((hsol.hasDerivAt_CV ht.le).add (hsol.hasDerivAt_CDV ht.le)).congr_deriv (by ring)
  have hSum_lim : Tendsto (fun t => stateCV (x t) + stateCDV (x t)) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hSum_deriv (hVflux_int.sub hαSum_int) hSum_int
  have hCV_lim : Tendsto (fun t => stateCV (x t)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum_lim
      (eventually_ge_atTop 0 |>.mono fun t ht => ((mem_nonnegOrthant_iff (x t)).mp (hnn t ht)).2.1)
      (eventually_ge_atTop 0 |>.mono fun t ht => by
        linarith [((mem_nonnegOrthant_iff (x t)).mp (hnn t ht)).2.2.2.1])
  have hCDV_lim : Tendsto (fun t => stateCDV (x t)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum_lim
      (eventually_ge_atTop 0 |>.mono fun t ht =>
        ((mem_nonnegOrthant_iff (x t)).mp (hnn t ht)).2.2.2.1)
      (eventually_ge_atTop 0 |>.mono fun t ht => by
        linarith [((mem_nonnegOrthant_iff (x t)).mp (hnn t ht)).2.1])
  -- Step 4: C(t) is antitone ≥ 0, so C(t) → cInf, and C_D(t) = C_T - C - (C_V + C_{DV}) → cdInf.
  have hC_anti : Antitone (fun t => stateC (x (max t 0))) := by
    intro a b hab
    have hmax : max a 0 ≤ max b 0 := max_le_max hab le_rfl
    have hmono : MonotoneOn (fun s => -(stateC (x s))) (Icc 0 (max b 0)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (max b 0))
        (f' := fun s => p.ι * stateC (x s) * (stateV (x s) + stateD (x s)))
        (continuousOn_coord_ga hcont.continuousOn 0).neg
        (fun s hs => ((hsol.hasDerivAt_C (interior_subset hs).1).neg.congr_deriv
          (by ring)).hasDerivWithinAt) ?_
      intro s hs
      have hm := (mem_nonnegOrthant_iff (x s)).mp (hnn s (interior_subset hs).1)
      have hι := p.ι_pos.le; have hc := hm.1
      have hv := hm.2.2.2.2.1; have hd := hm.2.2.2.2.2
      positivity
    have hle := hmono ⟨le_max_right _ _, hmax⟩ (right_mem_Icc.mpr (le_max_right _ _)) hmax
    linarith
  let cInf : ℝ := ⨅ t : ℝ, stateC (x (max t 0))
  have hC_lim : Tendsto (fun t => stateC (x t)) atTop (𝓝 cInf) := by
    have hbdd : BddBelow (Set.range fun t : ℝ => stateC (x (max t 0))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact ((mem_nonnegOrthant_iff (x (max t 0))).mp (hnn _ (le_max_right _ _))).1
    refine (tendsto_atTop_ciInf hC_anti hbdd).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [max_eq_left ht]
  let cdInf : ℝ := (⨅ t : ℝ, totalCells (x (max t 0))) - cInf
  have hCD_lim : Tendsto (fun t => stateCD (x t)) atTop (𝓝 cdInf) := by
    have heq : (fun t => stateCD (x t)) =
        fun t => totalCells (x t) - stateC (x t) - (stateCV (x t) + stateCDV (x t)) := by
      ext t; rw [totalCells_def]; ring
    rw [heq]
    simpa only [cdInf, sub_zero] using (hCT_lim.sub hC_lim).sub hSum_lim
  -- Step 5: V(t) and D(t) converge via the integrable derivatives of C + C_D - V and C_V + C - D.
  have hgV_int : IntegrableOn
      (fun t => -(p.α * p.eta * stateCV (x t) + (p.α * p.eta / p.kappa) * stateCDV (x t)))
      (Ioi 0) :=
    ((hCV_int.const_mul (p.α * p.eta)).add (hCDV_int.const_mul (p.α * p.eta / p.kappa))).neg
  have hgV_lim := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun t ht => hasDerivAt_C_add_CD_sub_V hsol ht.le) hgV_int
  let vInf : ℝ :=
    (cInf + cdInf) - limUnder atTop (fun t => stateC (x t) + stateCD (x t) - stateV (x t))
  have hV_lim : Tendsto (fun t => stateV (x t)) atTop (𝓝 vInf) := by
    have heq : (fun t => stateV (x t)) =
        fun t => (stateC (x t) + stateCD (x t)) -
          (stateC (x t) + stateCD (x t) - stateV (x t)) := by
      ext t; ring
    rw [heq]
    exact (hC_lim.add hCD_lim).sub hgV_lim
  have hgD_int : IntegrableOn
      (fun t => -(p.α * (p.β * p.eta + 1) * stateCV (x t) +
        (p.α * p.eta / p.kappa) * (p.β + p.δ) * stateCDV (x t))) (Ioi 0) :=
    ((hCV_int.const_mul (p.α * (p.β * p.eta + 1))).add
      (hCDV_int.const_mul ((p.α * p.eta / p.kappa) * (p.β + p.δ)))).neg
  have hgD_lim := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun t ht => hasDerivAt_CV_add_C_sub_D hsol ht.le) hgD_int
  let dInf : ℝ := cInf - limUnder atTop (fun t => stateCV (x t) + stateC (x t) - stateD (x t))
  have hD_lim : Tendsto (fun t => stateD (x t)) atTop (𝓝 dInf) := by
    have heq : (fun t => stateD (x t)) =
        fun t => (stateCV (x t) + stateC (x t)) -
          (stateCV (x t) + stateC (x t) - stateD (x t)) := by
      ext t; ring
    rw [heq]
    simpa only [dInf, zero_add] using (hCV_lim.add hC_lim).sub hgD_lim
  -- Step 6: Assemble xInf ∈ nonnegOrthant, x(t) → xInf, and conclude F(xInf) = 0 via MVT.
  let xInf : State := mkState cInf 0 cdInf 0 vInf dInf
  have hx_lim : Tendsto x atTop (𝓝 xInf) := by
    have hpi : Tendsto (fun t => (EuclideanSpace.equiv (Fin 6) ℝ) (x t)) atTop
        (𝓝 ((EuclideanSpace.equiv (Fin 6) ℝ) xInf)) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · exact hC_lim
      · exact hCV_lim
      · exact hCD_lim
      · exact hCDV_lim
      · exact hV_lim
      · exact hD_lim
    simpa [Function.comp_def] using
      ((EuclideanSpace.equiv (Fin 6) ℝ).symm.continuous.tendsto _).comp hpi
  have hproj : ∀ i : Fin 6, Continuous (fun z : State => z i) := fun i =>
    (continuous_apply i).comp (EuclideanSpace.equiv (Fin 6) ℝ).continuous
  have hxInf_nn : xInf ∈ nonnegOrthant := by
    intro i
    have hi : Tendsto (fun t => x t i) atTop (𝓝 (xInf i)) :=
      ((hproj i).tendsto xInf).comp hx_lim
    exact ge_of_tendsto hi (eventually_ge_atTop 0 |>.mono fun t ht => hnn t ht i)
  have hF_zero : vectorField p xInf = 0 := by
    ext i
    have hcoord_lim : Tendsto (fun t => x t i) atTop (𝓝 (xInf i)) :=
      ((hproj i).tendsto xInf).comp hx_lim
    have hF_cont : Continuous (fun z : State => vectorField p z i) :=
      (hproj i).comp (differentiable_vectorField p).continuous
    have hF_lim : Tendsto (fun t => vectorField p (x t) i) atTop (𝓝 (vectorField p xInf i)) :=
      (hF_cont.tendsto xInf).comp hx_lim
    exact tendsto_zero_of_hasDerivAt_tendsto
      (fun t ht => hsol.hasDerivAt_coord ht i) hcoord_lim hF_lim
  exact ⟨xInf, hxInf_nn, hF_zero, (isEquilibrium_nonneg_iff p hxInf_nn).mp hF_zero, hx_lim⟩

/-! ### Global attractivity of $\Pi_{V D}$ when $B \ge 1 + \beta + \delta$ (Section 4.1 & 4.2) -/

/-- Section 4.1 (line 561) and Section 4.2 (line 575): whenever $B \ge 1 + \beta + \delta$
(in particular $B > 1 + \beta + \delta$), every nonnegative initial state $x_0$ with
$V(x_0) + C_V(x_0) + C_{DV}(x_0) > 0$ (no high-MOI condition $V_0 > C_0$ required) converges as
$t \to +\infty$ to a unique equilibrium $(0, 0, 0, 0, V_f, D_f) \in \Pi_{V D}$ with
$V_f \ge U(x_0) > 0$ and total cell extinction $C_T(t) \to 0$. -/
theorem tendsto_planeVD_of_high_burst {p : Params} (hB : 1 + p.β + p.δ ≤ p.B)
    (x₀ : State) (hx₀ : x₀ ∈ nonnegOrthant)
    (hpos : 0 < stateV x₀ + stateCV x₀ + stateCDV x₀) :
    let x := globalForwardSolution p x₀ hx₀
    ∃ Vf Df : ℝ,
      helperVirusPotential p x₀ ≤ Vf ∧
      0 < Vf ∧
      0 ≤ Df ∧
      mkState 0 0 0 0 Vf Df ∈ planeVD ∧
      Tendsto (fun t => totalCells (x t)) atTop (𝓝 0) ∧
      Tendsto (fun t => stateV (x t)) atTop (𝓝 Vf) ∧
      Tendsto (fun t => stateD (x t)) atTop (𝓝 Df) ∧
      Tendsto x atTop (𝓝 (mkState 0 0 0 0 Vf Df)) := by
  intro x
  have hsol : IsSolutionOn p x (Ici 0) := isSolutionOn_globalForwardSolution p x₀ hx₀
  have hcont : Continuous x := continuous_globalForwardSolution p x₀ hx₀
  have hnn : ∀ t ≥ 0, x t ∈ nonnegOrthant :=
    fun t ht => mem_nonnegOrthant_globalForwardSolution p x₀ hx₀ ht
  have hx0_eq : x 0 = x₀ := globalForwardSolution_zero p x₀ hx₀
  obtain ⟨xInf, _, _, hxInf_class, hx_lim⟩ :=
    tendsto_equilibrium_of_globalForwardSolution p x₀ hx₀
  have hU_ge : ∀ t ≥ 0, helperVirusPotential p x₀ ≤ helperVirusPotential p (x t) := fun t ht => by
    have hmono := monotoneOn_helperVirusPotential (T := t) hB (fun s hs => hsol s hs.1)
      hcont.continuousOn (fun s hs => hnn s hs.1)
    have hle := hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    simpa only [hx0_eq] using hle
  have hproj : ∀ i : Fin 6, Continuous (fun z : State => z i) := fun i =>
    (continuous_apply i).comp (EuclideanSpace.equiv (Fin 6) ℝ).continuous
  have hU_cont : Continuous (helperVirusPotential p) :=
    (hproj 4).add (continuous_const.mul ((hproj 1).add (hproj 3)))
  have hU_lim : Tendsto (fun t => helperVirusPotential p (x t)) atTop
      (𝓝 (helperVirusPotential p xInf)) := (hU_cont.tendsto xInf).comp hx_lim
  have hU_le_lim : helperVirusPotential p x₀ ≤ helperVirusPotential p xInf :=
    ge_of_tendsto hU_lim (eventually_ge_atTop 0 |>.mono hU_ge)
  have hU0_pos : 0 < helperVirusPotential p x₀ := by
    have hm := (mem_nonnegOrthant_iff x₀).mp hx₀
    have hηκ : 1 ≤ p.eta / p.kappa := by
      rw [p.eta_div_kappa, one_le_div p.one_add_β_add_δ_pos]
      exact hB
    rw [helperVirusPotential_def]
    nlinarith [hm.2.1, hm.2.2.2.1, hm.2.2.2.2.1]
  have hUInf_pos : 0 < helperVirusPotential p xInf := lt_of_lt_of_le hU0_pos hU_le_lim
  have hmem_VD : xInf ∈ planeVD := by
    rcases hxInf_class with rfl | hCCD | hCDD | hVD
    · exfalso
      have : helperVirusPotential p origin = 0 := by
        simp [helperVirusPotential_def, origin_eq_zero, stateV_eq, stateCV_eq, stateCDV_eq]
      linarith
    · exfalso
      rcases hCCD with ⟨c, cd, -, -, -, rfl⟩
      have : helperVirusPotential p (mkState c 0 cd 0 0 0) = 0 := by
        simp [helperVirusPotential_def]
      linarith
    · exfalso
      rcases hCDD with ⟨cd, d, -, -, -, rfl⟩
      have : helperVirusPotential p (mkState 0 0 cd 0 0 d) = 0 := by
        simp [helperVirusPotential_def]
      linarith
    · exact hVD
  rcases hmem_VD with ⟨Vf, Df, hVf_nn, hDf_nn, hne, rfl⟩
  have hUInf_eq : helperVirusPotential p (mkState 0 0 0 0 Vf Df) = Vf := by
    simp [helperVirusPotential_def]
  rw [hUInf_eq] at hU_le_lim hUInf_pos
  have hcoord_lim : ∀ i : Fin 6, Tendsto (fun t => x t i) atTop (𝓝 (mkState 0 0 0 0 Vf Df i)) :=
    fun i => ((hproj i).tendsto _).comp hx_lim
  have hCT_lim : Tendsto (fun t => totalCells (x t)) atTop (𝓝 0) := by
    have h0 := hcoord_lim 0
    have h1 := hcoord_lim 1
    have h2 := hcoord_lim 2
    have h3 := hcoord_lim 3
    simp only [mkState_apply_zero, mkState_apply_one, mkState_apply_two, mkState_apply_three]
      at h0 h1 h2 h3
    simpa [totalCells_def, stateC_eq, stateCV_eq, stateCD_eq, stateCDV_eq] using
      ((h0.add h1).add h2).add h3
  have hV_lim : Tendsto (fun t => stateV (x t)) atTop (𝓝 Vf) := by
    simpa [stateV_eq, mkState_apply_four] using hcoord_lim 4
  have hD_lim : Tendsto (fun t => stateD (x t)) atTop (𝓝 Df) := by
    simpa [stateD_eq, mkState_apply_five] using hcoord_lim 5
  exact ⟨Vf, Df, hU_le_lim, hUInf_pos, hDf_nn, ⟨Vf, Df, hVf_nn, hDf_nn, hne, rfl⟩,
    hCT_lim, hV_lim, hD_lim, hx_lim⟩

/-- Unconditional Section 4.2 asymptotic identities and next-passage MOI bounds in the global-
attractor regime $B \ge 1 + \beta + \delta$ for arbitrary positive MOI $m = (V_0 + D_0)/C_0$
($C_0 > 0, V_0 > 0, D_0 \ge 0$), without requiring $V_0 > C_0$ or assuming asymptotic limits
separately. -/
theorem section42_estimates_of_high_burst {p : Params} (hB : 1 + p.β + p.δ ≤ p.B)
    {C₀ V₀ D₀ m : ℝ} (hC0 : 0 < C₀) (hV0 : 0 < V₀) (hD0 : 0 ≤ D₀) (hm : V₀ + D₀ = m * C₀) :
    let x₀ := mkState C₀ 0 0 0 V₀ D₀
    have hx₀ : x₀ ∈ nonnegOrthant := by
      rw [mem_nonnegOrthant_iff]
      simp [x₀, hC0.le, hV0.le, hD0]
    let x := globalForwardSolution p x₀ hx₀
    ∃ Vf Df : ℝ,
      V₀ ≤ Vf ∧ 0 ≤ Df ∧
      mkState 0 0 0 0 Vf Df ∈ planeVD ∧
      Tendsto x atTop (𝓝 (mkState 0 0 0 0 Vf Df)) ∧
      accumCVInf p x + accumCDVInf p x = C₀ ∧
      Vf = V₀ - C₀ + p.eta * accumCVInf p x + (p.eta / p.kappa) * accumCDVInf p x ∧
      Df = D₀ - C₀ + (p.β * p.eta + 1) * accumCVInf p x +
        (p.eta / p.kappa) * (p.β + p.δ) * accumCDVInf p x ∧
      p.α = C₀ / (∫ s in Ioi (0 : ℝ), (stateCV (x s) + stateCDV (x s))) ∧
      p.ι = C₀ / (∫ s in Ioi (0 : ℝ), stateC (x s) * (stateV (x s) + stateD (x s))) ∧
      p.ι / p.α = (∫ s in Ioi (0 : ℝ), (stateCV (x s) + stateCDV (x s))) /
        (∫ s in Ioi (0 : ℝ), stateC (x s) * (stateV (x s) + stateD (x s))) ∧
      Vf + Df = (m - 2 + p.B) * C₀ + accumCVInf p x ∧
      Vf + Df = (m - 1 + p.B) * C₀ - accumCDVInf p x ∧
      (p.B + m - 2 ≤ (Vf + Df) / C₀ ∧ (Vf + Df) / C₀ ≤ p.B + m - 1) := by
  intro x₀ hx₀ x
  have hpos : 0 < stateV x₀ + stateCV x₀ + stateCDV x₀ := by
    simp only [x₀, stateV_mkState, stateCV_mkState, stateCDV_mkState, add_zero]
    exact hV0
  obtain ⟨Vf, Df, hU_le, _, hDf_nn, hmem_VD, hCT_lim, hV_lim, hD_lim, hx_lim⟩ :=
    tendsto_planeVD_of_high_burst hB x₀ hx₀ hpos
  have hV0_le : V₀ ≤ Vf := by
    simpa [x₀, helperVirusPotential_def] using hU_le
  have hsol : IsSolutionOn p x (Ici 0) := isSolutionOn_globalForwardSolution p x₀ hx₀
  have hnn : ∀ t ≥ 0, x t ∈ nonnegOrthant :=
    fun t ht => mem_nonnegOrthant_globalForwardSolution p x₀ hx₀ ht
  have hx0_eq : x 0 = x₀ := globalForwardSolution_zero p x₀ hx₀
  have hC0_eq : stateC (x 0) = C₀ := by simp [hx0_eq, x₀]
  have hCV0 : stateCV (x 0) = 0 := by simp [hx0_eq, x₀]
  have hCD0 : stateCD (x 0) = 0 := by simp [hx0_eq, x₀]
  have hCDV0 : stateCDV (x 0) = 0 := by simp [hx0_eq, x₀]
  have hV0_eq : stateV (x 0) = V₀ := by simp [hx0_eq, x₀]
  have hD0_eq : stateD (x 0) = D₀ := by simp [hx0_eq, x₀]
  have hm' : stateV (x 0) + stateD (x 0) = m * stateC (x 0) := by
    rw [hV0_eq, hD0_eq, hC0_eq]; exact hm
  have hI := accumCVInf_add_accumCDVInf_eq hsol hnn hCV0 hCD0 hCDV0 hCT_lim
  have hVf := finalV_eq_at_infinity hsol hnn hCD0 hCT_lim hV_lim
  have hDf := finalD_eq_at_infinity hsol hnn hCV0 hCT_lim hD_lim
  have hα := alpha_eq_div_integral_Ioi hsol hnn (by rw [hC0_eq]; exact hC0) hCV0 hCD0 hCDV0 hCT_lim
  have hι := iota_eq_div_integral_Ioi hsol hnn (by rw [hC0_eq]; exact hC0) hCT_lim
  have hratio := iota_div_alpha_eq_ratio_Ioi hsol hnn (by rw [hC0_eq]; exact hC0)
    hCV0 hCD0 hCDV0 hCT_lim
  have hsum1 := final_sum_eq_add_accumCVInf hsol hnn hm' hCV0 hCD0 hCDV0 hCT_lim hV_lim hD_lim
  have hsum2 := final_sum_eq_sub_accumCDVInf hsol hnn hm' hCV0 hCD0 hCDV0 hCT_lim hV_lim hD_lim
  have hbds := next_passage_moi_bounds_Ioi hsol hnn (by rw [hC0_eq]; exact hC0) hm'
    hCV0 hCD0 hCDV0 hCT_lim hV_lim hD_lim
  rw [hC0_eq] at hI hVf hDf hα hι hsum1 hsum2 hbds
  rw [hV0_eq] at hVf
  rw [hD0_eq] at hDf
  exact ⟨Vf, Df, hV0_le, hDf_nn, hmem_VD, hx_lim, hI, hVf, hDf, hα, hι, hratio, hsum1, hsum2,
    hbds.2⟩

/-- Intended-domain low-MOI ($m = 1/100 < 1$, $V_0 = 3/400 < C_0 = 1$, $D_0 = 1/400$) witness on
`Params.exampleGlobalAttractor`: verifies global convergence to $\Pi_{V D}$ and all Section 4.2
bounds outside the high-MOI region $V_0 > C_0$. -/
theorem low_moi_high_burst_witness :
    let p := Params.exampleGlobalAttractor
    let x₀ := mkState 1 0 0 0 (3 / 400) (1 / 400)
    have hx₀ : x₀ ∈ nonnegOrthant := by
      rw [mem_nonnegOrthant_iff]
      simp only [x₀, stateC_mkState, stateCV_mkState, stateCD_mkState, stateCDV_mkState,
        stateV_mkState, stateD_mkState]
      norm_num
    let x := globalForwardSolution p x₀ hx₀
    ∃ Vf Df : ℝ,
      3 / 400 ≤ Vf ∧
      mkState 0 0 0 0 Vf Df ∈ planeVD ∧
      Tendsto x atTop (𝓝 (mkState 0 0 0 0 Vf Df)) ∧
      accumCVInf p x + accumCDVInf p x = 1 ∧
      (p.B + (1 / 100 : ℝ) - 2 ≤ Vf + Df ∧ Vf + Df ≤ p.B + (1 / 100 : ℝ) - 1) := by
  intro p x₀ hx₀ x
  have hB : 1 + p.β + p.δ ≤ p.B := by
    simp only [p, Params.exampleGlobalAttractor_B, Params.exampleGlobalAttractor_β,
      Params.exampleGlobalAttractor_δ]
    norm_num
  obtain ⟨Vf, Df, hVf_ge, _, hmem_VD, hx_lim, hI, _, _, _, _, _, _, _, hbds⟩ :=
    section42_estimates_of_high_burst hB (C₀ := 1) (V₀ := 3 / 400) (D₀ := 1 / 400) (m := 1 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [div_one] at hbds
  exact ⟨Vf, Df, hVf_ge, hmem_VD, hx_lim, hI, hbds⟩

end Papers.arxiv_2402_08620
