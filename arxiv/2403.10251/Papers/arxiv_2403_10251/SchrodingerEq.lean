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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Time-Dependent Schrödinger Equations and Reduced Dynamical Equations

Time-dependent Schrödinger equations for the one- and two-electron Fock sectors of the open
double quantum-dot (DQD) system with interdot Coulomb interaction, together with their linearity
properties, boundary-matching reductions, rotating-frame equations, and non-vacuity benchmarks.

## Main declarations

- `IsOneElectronSchrodingerSol`, `isOneElectronSchrodingerSol_iff`: time-dependent Schrödinger
  system for one-electron wavefunctions $(g_m(x, t), e_\alpha(t))$, comprising the chiral lead
  transport PDE away from $x = 0$ and $x = t$, characteristic translation invariance along $x - t$,
  lead-dot matching and midpoint rules at $x = 0$, and the coupled quantum-dot ODE.
- `zero_isOneElectronSchrodingerSol`, `add_isOneElectronSchrodingerSol`,
  `neg_isOneElectronSchrodingerSol`, `sub_isOneElectronSchrodingerSol`,
  `smul_isOneElectronSchrodingerSol`: $\mathbb{C}$-vector-space closure of one-electron
  Schrödinger solutions.
- `oneElectron_reduced_dot_ode`, `oneElectron_reduced_dot_ode_of_hasDerivAt`,
  `oneElectron_rotatingFrame_dot_ode`: elimination of $g_m(0+, t)$ and $g_m(0, t)$ in favor of
  $g_m(0-, t)$ and the level-width matrix $\Gamma_{\alpha\beta}$, and its rotating-frame form.
- `IsTwoElectronSchrodingerSol`, `isTwoElectronSchrodingerSol_iff`,
  `lead_matching_first_of_second`: time-dependent Schrödinger system for antisymmetric two-electron
  wavefunctions $(g_{m_1 m_2}(x_1, x_2, t), e_{m,\alpha}(x, t), f_{\alpha\beta}(t))$, including
  fermionic antisymmetry, chiral transport PDEs, characteristic translation invariance, matching
  and midpoint rules across $x_1 = 0$, $x_2 = 0$, and $x = 0$, and the double-occupancy ODE.
- `zero_isTwoElectronSchrodingerSol`, `add_isTwoElectronSchrodingerSol`,
  `neg_isTwoElectronSchrodingerSol`, `sub_isTwoElectronSchrodingerSol`,
  `smul_isTwoElectronSchrodingerSol`: $\mathbb{C}$-vector-space closure of two-electron
  Schrödinger solutions.
- `twoElectron_reduced_leadDot_pde`, `twoElectron_reduced_leadDot_pde_of_hasDerivAt`,
  `twoElectron_reduced_doubleOcc_ode`, `twoElectron_reduced_doubleOcc_ode_of_hasDerivAt`,
  `twoElectron_rotatingFrame_doubleOcc_ode`: reduced lead-dot PDE and double-occupancy ODE
  in terms of left-hand boundary limits $g_{mn}(x, 0-, t)$ and $e_{m,\alpha}(0-, t)$ and the
  two-body resonance energy $E_R^{(2)}$.
- `benchmarkOneElectronWavefunction`, `benchmarkOneElectronWavefunction_isSol`,
  `benchmarkTwoElectronWavefunction`, `benchmarkTwoElectronWavefunction_isSol`: explicit nonzero
  solutions witnessing joint consistency of the one- and two-electron Schrödinger systems.

## Source correspondence

- `t-dep-DQD_20240223_arXiv.tex` (`arXiv:2403.10251v1`):
  - One-electron time-dependent Schrödinger equation:
    lines 394–412.
  - Two-electron fermionic antisymmetry and Schrödinger
    equations: lines 430–467.
  - One-electron characteristic invariance, matching and
    midpoint rules,
    and reduced dot ODE: lines 500–559.
  - Two-electron characteristic invariance, matching and
    midpoint rules, reduced
    lead-dot PDE, and reduced double-occupancy ODE: lines 944–1104.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_10251

/-! ### Private algebraic and limit helpers -/

private lemma tendsto_Iio_unique {f : ℝ → ℂ} {a b : ℂ}
    (ha : Filter.Tendsto f (nhdsWithin 0 (Set.Iio 0)) (nhds a))
    (hb : Filter.Tendsto f (nhdsWithin 0 (Set.Iio 0)) (nhds b)) : a = b := by
  have hne : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Iio 0)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact le_rfl)
  exact tendsto_nhds_unique ha hb

private lemma one_div_I_eq_neg_I : (1 / Complex.I : ℂ) = -Complex.I := by
  rw [one_div, Complex.inv_I]

private lemma gamma_eq (dqd : DoubleQuantumDot) (α β : Fin 2) :
    dqd.gamma α β = (1 / 2 : ℂ) * ∑ m : Fin 2, star (dqd.v m α) * dqd.v m β := rfl

private lemma deltaEps_eq (dqd : DoubleQuantumDot) (α : Fin 2) :
    dqd.deltaEps α = dqd.epsD α - dqd.epsD (otherDot α) := rfl

private lemma twoBodyResEnergy_eq (dqd : DoubleQuantumDot) :
    dqd.twoBodyResEnergy = 2 * dqd.epsBar + dqd.uPrime - 2 * Complex.I * dqd.gammaBar := rfl

private lemma sum_star_v_mul_sum_v (dqd : DoubleQuantumDot) (e : Fin 2 → ℂ) (α : Fin 2) :
    (∑ m : Fin 2, star (dqd.v m α) * (∑ β : Fin 2, dqd.v m β * e β)) =
      2 * dqd.gamma α α * e α + 2 * dqd.gamma α (otherDot α) * e (otherDot α) := by
  simp only [gamma_eq, sum_fin2]
  fin_cases α <;> simp <;> ring

private lemma sum_dotSign_doubleOcc (dqd : DoubleQuantumDot) (e : Fin 2 → Fin 2 → ℂ)
    (α : Fin 2) :
    (∑ m : Fin 2, ∑ β : Fin 2,
      dotSign α * dotSign β * star (dqd.v m β) * e m (otherDot β)) =
      ∑ m : Fin 2, (star (dqd.v m α) * e m (otherDot α) -
        star (dqd.v m (otherDot α)) * e m α) := by
  fin_cases α <;> simp <;> ring

private lemma sum_doubleOcc_gammaBar (dqd : DoubleQuantumDot) (α : Fin 2) :
    (∑ m : Fin 2, (star (dqd.v m α) * dqd.v m α +
      star (dqd.v m (otherDot α)) * dqd.v m (otherDot α))) =
      4 * (dqd.gammaBar : ℂ) := by
  rw [dqd.gammaBar_eq_alpha α]
  simp only [gamma_eq, sum_fin2]
  fin_cases α <;> simp <;> ring

/-! ### One-electron time-dependent Schrödinger equation -/

/-- Predicate asserting that a one-electron wavefunction $\psi = (g_m, e_\alpha)$ satisfies the
time-dependent Schrödinger equations of the open double quantum-dot system `dqd`: chiral lead
transport away from $x = 0$ and $x = t$, characteristic translation invariance along $x - t$,
jump matching and midpoint conditions at $x = 0$, and the coupled quantum-dot ODE. -/
structure IsOneElectronSchrodingerSol
    (dqd : DoubleQuantumDot) (ψ : OneElectronWavefunction) : Prop where
  /-- Chiral lead transport PDE $\mathrm{i}\partial_t g_m(x, t) = \frac{1}{\mathrm{i}}
  \partial_x g_m(x, t)$ for $t > 0$, $x \neq 0$, and $x \neq t$. -/
  lead_pde :
    ∀ t : ℝ, 0 < t → ∀ m : Fin 2, ∀ x : ℝ, x ≠ 0 → x ≠ t →
      ∃ gx gt : ℂ,
        HasDerivAt (fun y : ℝ ↦ ψ.lead m y t) gx x ∧
        HasDerivAt (fun τ : ℝ ↦ ψ.lead m x τ) gt t ∧
        Complex.I * gt = (1 / Complex.I) * gx
  /-- Characteristic translation invariance $g_m(x + a, t + a) = g_m(x, t)$ whenever
  $x(x + a) > 0$, $t \ge 0$, and $t + a \ge 0$. -/
  lead_characteristic :
    ∀ m : Fin 2, ∀ x : ℝ, x ≠ 0 → ∀ t : ℝ, 0 ≤ t → ∀ a : ℝ,
      0 < x * (x + a) → 0 ≤ t + a → ψ.lead m (x + a) (t + a) = ψ.lead m x t
  /-- Jump matching condition $g_m(0+, t) - g_m(0-, t) = -\mathrm{i}\sum_\alpha v_{m\alpha}
  e_\alpha(t)$ and midpoint rule $g_m(0, t) = \frac{1}{2}(g_m(0+, t) + g_m(0-, t))$ at $x = 0$
  for $t > 0$. -/
  lead_matching :
    ∀ t : ℝ, 0 < t → ∀ m : Fin 2,
      ∃ gPlus gMinus : ℂ,
        Filter.Tendsto (fun x : ℝ ↦ ψ.lead m x t) (nhdsWithin 0 (Set.Ioi 0)) (nhds gPlus) ∧
        Filter.Tendsto (fun x : ℝ ↦ ψ.lead m x t) (nhdsWithin 0 (Set.Iio 0)) (nhds gMinus) ∧
        gPlus - gMinus = -Complex.I * ∑ α : Fin 2, dqd.v m α * ψ.dot α t ∧
        ψ.lead m 0 t = (1 / 2 : ℂ) * (gPlus + gMinus)
  /-- Coupled quantum-dot ODE $\mathrm{i}\partial_t e_\alpha(t) = \epsilon_{\mathrm{d}\alpha}
  e_\alpha(t) + \sum_m v_{m\alpha}^* g_m(0, t) + v'_\alpha e_{\overline{\alpha}}(t)$ for
  $t > 0$. -/
  dot_ode :
    ∀ t : ℝ, 0 < t → ∀ α : Fin 2,
      ∃ et : ℂ,
        HasDerivAt (ψ.dot α) et t ∧
        Complex.I * et =
          (dqd.epsD α : ℂ) * ψ.dot α t +
            (∑ m : Fin 2, star (dqd.v m α) * ψ.lead m 0 t) +
            dqd.vPrimeDot α * ψ.dot (otherDot α) t

/-- Equivalence unfolding `IsOneElectronSchrodingerSol` into its four component conditions. -/
theorem isOneElectronSchrodingerSol_iff
    (dqd : DoubleQuantumDot) (ψ : OneElectronWavefunction) :
    IsOneElectronSchrodingerSol dqd ψ ↔
      (∀ t : ℝ, 0 < t → ∀ m : Fin 2, ∀ x : ℝ, x ≠ 0 → x ≠ t →
        ∃ gx gt : ℂ,
          HasDerivAt (fun y : ℝ ↦ ψ.lead m y t) gx x ∧
          HasDerivAt (fun τ : ℝ ↦ ψ.lead m x τ) gt t ∧
          Complex.I * gt = (1 / Complex.I) * gx) ∧
      (∀ m : Fin 2, ∀ x : ℝ, x ≠ 0 → ∀ t : ℝ, 0 ≤ t → ∀ a : ℝ,
        0 < x * (x + a) → 0 ≤ t + a → ψ.lead m (x + a) (t + a) = ψ.lead m x t) ∧
      (∀ t : ℝ, 0 < t → ∀ m : Fin 2,
        ∃ gPlus gMinus : ℂ,
          Filter.Tendsto (fun x : ℝ ↦ ψ.lead m x t) (nhdsWithin 0 (Set.Ioi 0)) (nhds gPlus) ∧
          Filter.Tendsto (fun x : ℝ ↦ ψ.lead m x t) (nhdsWithin 0 (Set.Iio 0)) (nhds gMinus) ∧
          gPlus - gMinus = -Complex.I * ∑ α : Fin 2, dqd.v m α * ψ.dot α t ∧
          ψ.lead m 0 t = (1 / 2 : ℂ) * (gPlus + gMinus)) ∧
      (∀ t : ℝ, 0 < t → ∀ α : Fin 2,
        ∃ et : ℂ,
          HasDerivAt (ψ.dot α) et t ∧
          Complex.I * et =
            (dqd.epsD α : ℂ) * ψ.dot α t +
              (∑ m : Fin 2, star (dqd.v m α) * ψ.lead m 0 t) +
              dqd.vPrimeDot α * ψ.dot (otherDot α) t) :=
  ⟨fun h ↦ ⟨h.lead_pde, h.lead_characteristic, h.lead_matching, h.dot_ode⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- The zero one-electron wavefunction solves the time-dependent Schrödinger equation. -/
theorem zero_isOneElectronSchrodingerSol (dqd : DoubleQuantumDot) :
    IsOneElectronSchrodingerSol dqd 0 where
  lead_pde _ _ _ x _ _ := ⟨0, 0, hasDerivAt_const x 0, hasDerivAt_const _ 0, by simp⟩
  lead_characteristic _ _ _ _ _ _ _ _ := rfl
  lead_matching _ _ _ := ⟨0, 0, tendsto_const_nhds, tendsto_const_nhds, by simp, by simp⟩
  dot_ode t _ _ := ⟨0, hasDerivAt_const t 0, by simp⟩

/-- The sum of two one-electron Schrödinger solutions is again a Schrödinger solution. -/
theorem add_isOneElectronSchrodingerSol
    {dqd : DoubleQuantumDot} {ψ φ : OneElectronWavefunction}
    (hψ : IsOneElectronSchrodingerSol dqd ψ) (hφ : IsOneElectronSchrodingerSol dqd φ) :
    IsOneElectronSchrodingerSol dqd (ψ + φ) where
  lead_pde t ht m x hx0 hxt := by
    obtain ⟨gx1, gt1, hgx1, hgt1, hpde1⟩ := hψ.lead_pde t ht m x hx0 hxt
    obtain ⟨gx2, gt2, hgx2, hgt2, hpde2⟩ := hφ.lead_pde t ht m x hx0 hxt
    refine ⟨gx1 + gx2, gt1 + gt2, hgx1.add hgx2, hgt1.add hgt2, ?_⟩
    linear_combination hpde1 + hpde2
  lead_characteristic m x hx0 t ht a hxa hta := by
    simp only [OneElectronWavefunction.add_lead]
    rw [hψ.lead_characteristic m x hx0 t ht a hxa hta,
      hφ.lead_characteristic m x hx0 t ht a hxa hta]
  lead_matching t ht m := by
    obtain ⟨gp1, gm1, hgp1, hgm1, hj1, hmid1⟩ := hψ.lead_matching t ht m
    obtain ⟨gp2, gm2, hgp2, hgm2, hj2, hmid2⟩ := hφ.lead_matching t ht m
    refine ⟨gp1 + gp2, gm1 + gm2, hgp1.add hgp2, hgm1.add hgm2, ?_, ?_⟩
    · simp only [OneElectronWavefunction.add_dot, mul_add, Finset.sum_add_distrib]
      linear_combination hj1 + hj2
    · simp only [OneElectronWavefunction.add_lead]
      linear_combination hmid1 + hmid2
  dot_ode t ht α := by
    obtain ⟨et1, het1, hode1⟩ := hψ.dot_ode t ht α
    obtain ⟨et2, het2, hode2⟩ := hφ.dot_ode t ht α
    refine ⟨et1 + et2, het1.add het2, ?_⟩
    simp only [OneElectronWavefunction.add_dot, OneElectronWavefunction.add_lead, mul_add,
      Finset.sum_add_distrib]
    linear_combination hode1 + hode2

/-- A complex scalar multiple of a one-electron Schrödinger solution is again a solution. -/
theorem smul_isOneElectronSchrodingerSol
    (dqd : DoubleQuantumDot) (c : ℂ) {ψ : OneElectronWavefunction}
    (hψ : IsOneElectronSchrodingerSol dqd ψ) :
    IsOneElectronSchrodingerSol dqd (c • ψ) where
  lead_pde t ht m x hx0 hxt := by
    obtain ⟨gx, gt, hgx, hgt, hpde⟩ := hψ.lead_pde t ht m x hx0 hxt
    refine ⟨c * gx, c * gt, hgx.const_mul c, hgt.const_mul c, ?_⟩
    linear_combination c * hpde
  lead_characteristic m x hx0 t ht a hxa hta := by
    simp only [OneElectronWavefunction.smul_lead]
    rw [hψ.lead_characteristic m x hx0 t ht a hxa hta]
  lead_matching t ht m := by
    obtain ⟨gp, gm, hgp, hgm, hj, hmid⟩ := hψ.lead_matching t ht m
    refine ⟨c * gp, c * gm, hgp.const_mul c, hgm.const_mul c, ?_, ?_⟩
    · simp only [OneElectronWavefunction.smul_dot]
      have hsum : (∑ α : Fin 2, dqd.v m α * (c * ψ.dot α t)) =
          c * ∑ α : Fin 2, dqd.v m α * ψ.dot α t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        ring
      rw [hsum]
      linear_combination c * hj
    · simp only [OneElectronWavefunction.smul_lead]
      linear_combination c * hmid
  dot_ode t ht α := by
    obtain ⟨et, het, hode⟩ := hψ.dot_ode t ht α
    refine ⟨c * et, het.const_mul c, ?_⟩
    simp only [OneElectronWavefunction.smul_dot, OneElectronWavefunction.smul_lead]
    have hsum : (∑ m : Fin 2, star (dqd.v m α) * (c * ψ.lead m 0 t)) =
        c * ∑ m : Fin 2, star (dqd.v m α) * ψ.lead m 0 t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hsum]
    linear_combination c * hode

/-- Negation of a one-electron Schrödinger solution is again a solution. -/
theorem neg_isOneElectronSchrodingerSol
    {dqd : DoubleQuantumDot} {ψ : OneElectronWavefunction}
    (hψ : IsOneElectronSchrodingerSol dqd ψ) :
    IsOneElectronSchrodingerSol dqd (-ψ) := by
  have hneg : (-ψ : OneElectronWavefunction) = (-1 : ℂ) • ψ := by
    ext <;> simp
  rw [hneg]
  exact smul_isOneElectronSchrodingerSol dqd (-1) hψ

/-- Difference of two one-electron Schrödinger solutions is again a solution. -/
theorem sub_isOneElectronSchrodingerSol
    {dqd : DoubleQuantumDot} {ψ φ : OneElectronWavefunction}
    (hψ : IsOneElectronSchrodingerSol dqd ψ) (hφ : IsOneElectronSchrodingerSol dqd φ) :
    IsOneElectronSchrodingerSol dqd (ψ - φ) := by
  rw [sub_eq_add_neg]
  exact add_isOneElectronSchrodingerSol hψ (neg_isOneElectronSchrodingerSol hφ)

/-- Expresses $g_m(0+, t)$ and $g_m(0, t)$ in terms of the left-hand boundary limit $g_m(0-, t)$
and the quantum-dot amplitudes $e_\alpha(t)$ for a one-electron Schrödinger solution. -/
theorem oneElectron_lead_boundary_values
    {dqd : DoubleQuantumDot} {ψ : OneElectronWavefunction} {t : ℝ} {gMinus : Fin 2 → ℂ}
    (hsol : IsOneElectronSchrodingerSol dqd ψ) (ht : 0 < t)
    (hgMinus : ∀ m : Fin 2,
      Filter.Tendsto (fun x : ℝ ↦ ψ.lead m x t) (nhdsWithin 0 (Set.Iio 0)) (nhds (gMinus m)))
    (m : Fin 2) :
    Filter.Tendsto (fun x : ℝ ↦ ψ.lead m x t) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (gMinus m - Complex.I * ∑ α : Fin 2, dqd.v m α * ψ.dot α t)) ∧
      ψ.lead m 0 t =
        gMinus m - (1 / 2 : ℂ) * Complex.I * ∑ α : Fin 2, dqd.v m α * ψ.dot α t := by
  obtain ⟨gp, gm, hgp, hgm, hj, hmid⟩ := hsol.lead_matching t ht m
  have hgm_eq : gm = gMinus m := tendsto_Iio_unique hgm (hgMinus m)
  rw [hgm_eq] at hj hmid
  have hgp_eq : gp = gMinus m - Complex.I * ∑ α : Fin 2, dqd.v m α * ψ.dot α t := by
    linear_combination hj
  refine ⟨hgp_eq ▸ hgp, ?_⟩
  rw [hmid, hgp_eq]
  ring

/-- Reduced coupled quantum-dot ODE obtained by eliminating $g_m(0, t)$ via the boundary matching
and midpoint rules at $x = 0$, introducing the lead-induced level widths $\Gamma_{\alpha\beta}$
and leaving only the incoming boundary limits $g_m(0-, t)$ as source terms. -/
theorem oneElectron_reduced_dot_ode
    {dqd : DoubleQuantumDot} {ψ : OneElectronWavefunction} {t : ℝ} {gMinus : Fin 2 → ℂ}
    (hsol : IsOneElectronSchrodingerSol dqd ψ) (ht : 0 < t)
    (hgMinus : ∀ m : Fin 2,
      Filter.Tendsto (fun x : ℝ ↦ ψ.lead m x t) (nhdsWithin 0 (Set.Iio 0)) (nhds (gMinus m)))
    (α : Fin 2) :
    ∃ et : ℂ,
      HasDerivAt (ψ.dot α) et t ∧
      Complex.I * et =
        ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * ψ.dot α t +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * ψ.dot (otherDot α) t +
          ∑ m : Fin 2, star (dqd.v m α) * gMinus m := by
  obtain ⟨et, het, hode⟩ := hsol.dot_ode t ht α
  refine ⟨et, het, ?_⟩
  have hbdy : ∀ m : Fin 2,
      ψ.lead m 0 t =
        gMinus m - (1 / 2 : ℂ) * Complex.I * ∑ β : Fin 2, dqd.v m β * ψ.dot β t :=
    fun m ↦ (oneElectron_lead_boundary_values hsol ht hgMinus m).2
  have hterm : ∀ m : Fin 2,
      star (dqd.v m α) *
          (gMinus m - (1 / 2 : ℂ) * Complex.I * ∑ β : Fin 2, dqd.v m β * ψ.dot β t) =
        star (dqd.v m α) * gMinus m -
          (1 / 2 : ℂ) * Complex.I *
            (star (dqd.v m α) * ∑ β : Fin 2, dqd.v m β * ψ.dot β t) :=
    fun m ↦ by ring
  have hsum :
      (∑ m : Fin 2, star (dqd.v m α) * ψ.lead m 0 t) =
        (∑ m : Fin 2, star (dqd.v m α) * gMinus m) -
          Complex.I * dqd.gamma α α * ψ.dot α t -
          Complex.I * dqd.gamma α (otherDot α) * ψ.dot (otherDot α) t := by
    calc
      (∑ m : Fin 2, star (dqd.v m α) * ψ.lead m 0 t)
        = ∑ m : Fin 2, star (dqd.v m α) *
            (gMinus m - (1 / 2 : ℂ) * Complex.I * ∑ β : Fin 2, dqd.v m β * ψ.dot β t) := by
          refine Finset.sum_congr rfl fun m _ ↦ by rw [hbdy m]
      _ = (∑ m : Fin 2, star (dqd.v m α) * gMinus m) -
            (1 / 2 : ℂ) * Complex.I *
              ∑ m : Fin 2, star (dqd.v m α) * (∑ β : Fin 2, dqd.v m β * ψ.dot β t) := by
          simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ m : Fin 2, star (dqd.v m α) * gMinus m) -
            (1 / 2 : ℂ) * Complex.I *
              (2 * dqd.gamma α α * ψ.dot α t +
                2 * dqd.gamma α (otherDot α) * ψ.dot (otherDot α) t) := by
          rw [sum_star_v_mul_sum_v dqd (fun β ↦ ψ.dot β t) α]
      _ = (∑ m : Fin 2, star (dqd.v m α) * gMinus m) -
            Complex.I * dqd.gamma α α * ψ.dot α t -
            Complex.I * dqd.gamma α (otherDot α) * ψ.dot (otherDot α) t := by
          ring
  rw [hode, hsum]
  ring

/-- Variant of `oneElectron_reduced_dot_ode` for a given derivative witness `het`. -/
theorem oneElectron_reduced_dot_ode_of_hasDerivAt
    {dqd : DoubleQuantumDot} {ψ : OneElectronWavefunction} {t : ℝ} {et : ℂ}
    {gMinus : Fin 2 → ℂ} (hsol : IsOneElectronSchrodingerSol dqd ψ) (ht : 0 < t)
    (α : Fin 2) (het : HasDerivAt (ψ.dot α) et t)
    (hgMinus : ∀ m : Fin 2,
      Filter.Tendsto (fun x : ℝ ↦ ψ.lead m x t) (nhdsWithin 0 (Set.Iio 0)) (nhds (gMinus m))) :
    Complex.I * et =
      ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * ψ.dot α t +
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * ψ.dot (otherDot α) t +
        ∑ m : Fin 2, star (dqd.v m α) * gMinus m := by
  obtain ⟨et', het', hode⟩ := oneElectron_reduced_dot_ode hsol ht hgMinus α
  rw [het.unique het']
  exact hode

/-- Rotating-frame differential equation for the transformed one-electron dot amplitude
$\tilde{e}_\alpha(t) = \exp(\mathrm{i}(\epsilon_{\mathrm{d}\alpha} -
\mathrm{i}\Gamma_{\alpha\alpha}) t) e_\alpha(t)$. -/
theorem oneElectron_rotatingFrame_dot_ode
    {dqd : DoubleQuantumDot} {ψ : OneElectronWavefunction} {t : ℝ} {et : ℂ}
    {gMinus : Fin 2 → ℂ} (hsol : IsOneElectronSchrodingerSol dqd ψ) (ht : 0 < t)
    (α : Fin 2) (het : HasDerivAt (ψ.dot α) et t)
    (hgMinus : ∀ m : Fin 2,
      Filter.Tendsto (fun x : ℝ ↦ ψ.lead m x t) (nhdsWithin 0 (Set.Iio 0)) (nhds (gMinus m))) :
    let ω : Fin 2 → ℂ := fun β ↦ (dqd.epsD β : ℂ) - Complex.I * dqd.gamma β β
    let eTilde : Fin 2 → ℝ → ℂ := fun β τ ↦ Complex.exp (Complex.I * ω β * τ) * ψ.dot β τ
    ∃ etTilde : ℂ,
      HasDerivAt (eTilde α) etTilde t ∧
      Complex.I * etTilde =
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          Complex.exp ((Complex.I * dqd.deltaEps α + dqd.deltaGamma α) * t) *
          eTilde (otherDot α) t +
        ∑ m : Fin 2, star (dqd.v m α) * Complex.exp (Complex.I * ω α * t) * gMinus m := by
  intro ω eTilde
  have hexp :
      HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * ω α * τ))
        (Complex.I * ω α * Complex.exp (Complex.I * ω α * t)) t := by
    have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * ω α * w) (Complex.I * ω α) t := by
      simpa using (hasDerivAt_id (t : ℂ)).const_mul (Complex.I * ω α)
    simpa [mul_comm] using hlin.cexp.comp_ofReal
  have hprod :
      HasDerivAt (eTilde α)
        (Complex.I * ω α * Complex.exp (Complex.I * ω α * t) * ψ.dot α t +
          Complex.exp (Complex.I * ω α * t) * et) t :=
    hexp.mul het
  refine ⟨_, hprod, ?_⟩
  have hode := oneElectron_reduced_dot_ode_of_hasDerivAt hsol ht α het hgMinus
  have hdiff :
      Complex.I * (ω α - ω (otherDot α)) =
        Complex.I * dqd.deltaEps α + dqd.deltaGamma α := by
    simp only [ω, deltaEps_eq, Complex.ofReal_sub, dqd.coe_deltaGamma α]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hexp_split :
      Complex.exp ((Complex.I * dqd.deltaEps α + dqd.deltaGamma α) * t) *
          Complex.exp (Complex.I * ω (otherDot α) * t) =
        Complex.exp (Complex.I * ω α * t) := by
    rw [← Complex.exp_add, ← hdiff]
    congr 1
    ring
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    Complex.I *
        (Complex.I * ω α * Complex.exp (Complex.I * ω α * t) * ψ.dot α t +
          Complex.exp (Complex.I * ω α * t) * et)
      = (Complex.I * Complex.I) * ω α * Complex.exp (Complex.I * ω α * t) * ψ.dot α t +
          Complex.exp (Complex.I * ω α * t) * (Complex.I * et) := by
        ring
    _ = Complex.exp (Complex.I * ω α * t) *
          ((dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * ψ.dot (otherDot α) t +
            ∑ m : Fin 2, star (dqd.v m α) * gMinus m) := by
        rw [hI2, hode]
        dsimp only [ω]
        ring
    _ = (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          Complex.exp ((Complex.I * dqd.deltaEps α + dqd.deltaGamma α) * t) *
          eTilde (otherDot α) t +
        ∑ m : Fin 2, star (dqd.v m α) * Complex.exp (Complex.I * ω α * t) * gMinus m := by
        dsimp only [eTilde]
        rw [← hexp_split]
        simp only [sum_fin2]
        ring

/-! ### Two-electron time-dependent Schrödinger equation -/

/-- Predicate asserting that a two-electron wavefunction $\psi = (g_{m_1 m_2}, e_{m,\alpha},
f_{\alpha\beta})$ satisfies fermionic antisymmetry together with the coupled time-dependent
Schrödinger PDEs, characteristic translation invariance, jump matching conditions, and midpoint
rules across all Fock sectors. -/
structure IsTwoElectronSchrodingerSol
    (dqd : DoubleQuantumDot) (ψ : TwoElectronWavefunction) : Prop where
  /-- Fermionic antisymmetry $g_{m_1 m_2}(x_1, x_2, t) = -g_{m_2 m_1}(x_2, x_1, t)$ and
  $f_{\alpha\beta}(t) = -f_{\beta\alpha}(t)$. -/
  antisymm : ψ.IsAntisymmetric
  /-- Two-lead chiral transport PDE $\mathrm{i}\partial_t g_{m_1 m_2}(x_1, x_2, t) =
  \frac{1}{\mathrm{i}}(\partial_{x_1} + \partial_{x_2}) g_{m_1 m_2}(x_1, x_2, t)$ away from
  $x_1 = 0$, $x_2 = 0$, $x_1 = x_2$, $x_1 = t$, and $x_2 = t$. -/
  lead_pde :
    ∀ t : ℝ, 0 < t → ∀ m₁ m₂ : Fin 2, ∀ x₁ x₂ : ℝ,
      x₁ ≠ 0 → x₂ ≠ 0 → x₁ ≠ x₂ → x₁ ≠ t → x₂ ≠ t →
        ∃ gx₁ gx₂ gt : ℂ,
          HasDerivAt (fun y₁ ↦ ψ.lead m₁ m₂ y₁ x₂ t) gx₁ x₁ ∧
          HasDerivAt (fun y₂ ↦ ψ.lead m₁ m₂ x₁ y₂ t) gx₂ x₂ ∧
          HasDerivAt (fun τ ↦ ψ.lead m₁ m₂ x₁ x₂ τ) gt t ∧
          Complex.I * gt = (1 / Complex.I) * (gx₁ + gx₂)
  /-- Characteristic translation invariance $g_{m_1 m_2}(x_1 + a, x_2 + a, t + a) =
  g_{m_1 m_2}(x_1, x_2, t)$ whenever $x_1(x_1 + a) > 0$, $x_2(x_2 + a) > 0$, $t \ge 0$, and
  $t + a \ge 0$. -/
  lead_characteristic :
    ∀ m₁ m₂ : Fin 2, ∀ x₁ x₂ : ℝ, x₁ ≠ 0 → x₂ ≠ 0 → ∀ t : ℝ, 0 ≤ t → ∀ a : ℝ,
      0 < x₁ * (x₁ + a) → 0 < x₂ * (x₂ + a) → 0 ≤ t + a →
        ψ.lead m₁ m₂ (x₁ + a) (x₂ + a) (t + a) = ψ.lead m₁ m₂ x₁ x₂ t
  /-- Jump matching and midpoint rules for $g_{m_1 m_2}$ across $x_2 = 0$ and $x_1 = 0$. -/
  lead_matching :
    ∀ t : ℝ, 0 < t → ∀ x : ℝ, x ≠ 0 → x ≠ t → ∀ m₁ m₂ : Fin 2,
      (∃ g2Plus g2Minus : ℂ,
        Filter.Tendsto (fun y ↦ ψ.lead m₁ m₂ x y t) (nhdsWithin 0 (Set.Ioi 0)) (nhds g2Plus) ∧
        Filter.Tendsto (fun y ↦ ψ.lead m₁ m₂ x y t) (nhdsWithin 0 (Set.Iio 0)) (nhds g2Minus) ∧
        g2Plus - g2Minus + Complex.I * ∑ α : Fin 2, dqd.v m₂ α * ψ.leadDot m₁ α x t = 0 ∧
        ψ.lead m₁ m₂ x 0 t = (1 / 2 : ℂ) * (g2Plus + g2Minus)) ∧
      (∃ g1Plus g1Minus : ℂ,
        Filter.Tendsto (fun y ↦ ψ.lead m₁ m₂ y x t) (nhdsWithin 0 (Set.Ioi 0)) (nhds g1Plus) ∧
        Filter.Tendsto (fun y ↦ ψ.lead m₁ m₂ y x t) (nhdsWithin 0 (Set.Iio 0)) (nhds g1Minus) ∧
        g1Plus - g1Minus - Complex.I * ∑ α : Fin 2, dqd.v m₁ α * ψ.leadDot m₂ α x t = 0 ∧
        ψ.lead m₁ m₂ 0 x t = (1 / 2 : ℂ) * (g1Plus + g1Minus))
  /-- Mixed lead-dot PDE for $e_{m,\alpha}(x, t)$ away from $x = 0$ and $x = t$. -/
  leadDot_pde :
    ∀ t : ℝ, 0 < t → ∀ x : ℝ, x ≠ 0 → x ≠ t → ∀ m α : Fin 2,
      ∃ ex et : ℂ,
        HasDerivAt (fun y ↦ ψ.leadDot m α y t) ex x ∧
        HasDerivAt (fun τ ↦ ψ.leadDot m α x τ) et t ∧
        Complex.I * et =
          (1 / Complex.I) * ex +
            (dqd.epsD α : ℂ) * ψ.leadDot m α x t +
            (∑ n : Fin 2, star (dqd.v n α) * ψ.lead m n x 0 t) +
            dqd.vPrimeDot α * ψ.leadDot m (otherDot α) x t
  /-- Jump matching and midpoint rule for $e_{m,\alpha}(x, t)$ across $x = 0$. -/
  leadDot_matching :
    ∀ t : ℝ, 0 < t → ∀ m α : Fin 2,
      ∃ ePlus eMinus : ℂ,
        Filter.Tendsto (fun x ↦ ψ.leadDot m α x t) (nhdsWithin 0 (Set.Ioi 0)) (nhds ePlus) ∧
        Filter.Tendsto (fun x ↦ ψ.leadDot m α x t) (nhdsWithin 0 (Set.Iio 0)) (nhds eMinus) ∧
        ePlus - eMinus -
          Complex.I * dqd.v m (otherDot α) * ψ.doubleOcc α (otherDot α) t = 0 ∧
        ψ.leadDot m α 0 t = (1 / 2 : ℂ) * (ePlus + eMinus)
  /-- Double-occupancy dot ODE for $f_{\alpha\overline{\alpha}}(t)$. -/
  doubleOcc_ode :
    ∀ t : ℝ, 0 < t → ∀ α : Fin 2,
      ∃ ft : ℂ,
        HasDerivAt (ψ.doubleOcc α (otherDot α)) ft t ∧
        Complex.I * ft =
          (2 * (dqd.epsBar : ℂ) + (dqd.uPrime : ℂ)) * ψ.doubleOcc α (otherDot α) t +
            ∑ m : Fin 2,
              (star (dqd.v m α) * ψ.leadDot m (otherDot α) 0 t -
                star (dqd.v m (otherDot α)) * ψ.leadDot m α 0 t)

/-- Equivalence unfolding `IsTwoElectronSchrodingerSol` into its seven component conditions. -/
theorem isTwoElectronSchrodingerSol_iff
    (dqd : DoubleQuantumDot) (ψ : TwoElectronWavefunction) :
    IsTwoElectronSchrodingerSol dqd ψ ↔
      ψ.IsAntisymmetric ∧
      (∀ t : ℝ, 0 < t → ∀ m₁ m₂ : Fin 2, ∀ x₁ x₂ : ℝ,
        x₁ ≠ 0 → x₂ ≠ 0 → x₁ ≠ x₂ → x₁ ≠ t → x₂ ≠ t →
          ∃ gx₁ gx₂ gt : ℂ,
            HasDerivAt (fun y₁ ↦ ψ.lead m₁ m₂ y₁ x₂ t) gx₁ x₁ ∧
            HasDerivAt (fun y₂ ↦ ψ.lead m₁ m₂ x₁ y₂ t) gx₂ x₂ ∧
            HasDerivAt (fun τ ↦ ψ.lead m₁ m₂ x₁ x₂ τ) gt t ∧
            Complex.I * gt = (1 / Complex.I) * (gx₁ + gx₂)) ∧
      (∀ m₁ m₂ : Fin 2, ∀ x₁ x₂ : ℝ, x₁ ≠ 0 → x₂ ≠ 0 → ∀ t : ℝ, 0 ≤ t → ∀ a : ℝ,
        0 < x₁ * (x₁ + a) → 0 < x₂ * (x₂ + a) → 0 ≤ t + a →
          ψ.lead m₁ m₂ (x₁ + a) (x₂ + a) (t + a) = ψ.lead m₁ m₂ x₁ x₂ t) ∧
      (∀ t : ℝ, 0 < t → ∀ x : ℝ, x ≠ 0 → x ≠ t → ∀ m₁ m₂ : Fin 2,
        (∃ g2Plus g2Minus : ℂ,
          Filter.Tendsto (fun y ↦ ψ.lead m₁ m₂ x y t) (nhdsWithin 0 (Set.Ioi 0)) (nhds g2Plus) ∧
          Filter.Tendsto (fun y ↦ ψ.lead m₁ m₂ x y t) (nhdsWithin 0 (Set.Iio 0)) (nhds g2Minus) ∧
          g2Plus - g2Minus + Complex.I * ∑ α : Fin 2, dqd.v m₂ α * ψ.leadDot m₁ α x t = 0 ∧
          ψ.lead m₁ m₂ x 0 t = (1 / 2 : ℂ) * (g2Plus + g2Minus)) ∧
        (∃ g1Plus g1Minus : ℂ,
          Filter.Tendsto (fun y ↦ ψ.lead m₁ m₂ y x t) (nhdsWithin 0 (Set.Ioi 0)) (nhds g1Plus) ∧
          Filter.Tendsto (fun y ↦ ψ.lead m₁ m₂ y x t) (nhdsWithin 0 (Set.Iio 0)) (nhds g1Minus) ∧
          g1Plus - g1Minus - Complex.I * ∑ α : Fin 2, dqd.v m₁ α * ψ.leadDot m₂ α x t = 0 ∧
          ψ.lead m₁ m₂ 0 x t = (1 / 2 : ℂ) * (g1Plus + g1Minus))) ∧
      (∀ t : ℝ, 0 < t → ∀ x : ℝ, x ≠ 0 → x ≠ t → ∀ m α : Fin 2,
        ∃ ex et : ℂ,
          HasDerivAt (fun y ↦ ψ.leadDot m α y t) ex x ∧
          HasDerivAt (fun τ ↦ ψ.leadDot m α x τ) et t ∧
          Complex.I * et =
            (1 / Complex.I) * ex +
              (dqd.epsD α : ℂ) * ψ.leadDot m α x t +
              (∑ n : Fin 2, star (dqd.v n α) * ψ.lead m n x 0 t) +
              dqd.vPrimeDot α * ψ.leadDot m (otherDot α) x t) ∧
      (∀ t : ℝ, 0 < t → ∀ m α : Fin 2,
        ∃ ePlus eMinus : ℂ,
          Filter.Tendsto (fun x ↦ ψ.leadDot m α x t) (nhdsWithin 0 (Set.Ioi 0)) (nhds ePlus) ∧
          Filter.Tendsto (fun x ↦ ψ.leadDot m α x t) (nhdsWithin 0 (Set.Iio 0)) (nhds eMinus) ∧
          ePlus - eMinus -
            Complex.I * dqd.v m (otherDot α) * ψ.doubleOcc α (otherDot α) t = 0 ∧
          ψ.leadDot m α 0 t = (1 / 2 : ℂ) * (ePlus + eMinus)) ∧
      (∀ t : ℝ, 0 < t → ∀ α : Fin 2,
        ∃ ft : ℂ,
          HasDerivAt (ψ.doubleOcc α (otherDot α)) ft t ∧
          Complex.I * ft =
            (2 * (dqd.epsBar : ℂ) + (dqd.uPrime : ℂ)) * ψ.doubleOcc α (otherDot α) t +
              ∑ m : Fin 2,
                (star (dqd.v m α) * ψ.leadDot m (otherDot α) 0 t -
                  star (dqd.v m (otherDot α)) * ψ.leadDot m α 0 t)) :=
  ⟨fun h ↦ ⟨h.antisymm, h.lead_pde, h.lead_characteristic, h.lead_matching,
      h.leadDot_pde, h.leadDot_matching, h.doubleOcc_ode⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Derives the first-coordinate matching and midpoint condition for $g_{m_1 m_2}(y, x, t)$ at
$y = 0$ from the second-coordinate matching condition for $g_{m_2 m_1}(x, y, t)$ together with
fermionic antisymmetry. -/
theorem lead_matching_first_of_second
    {dqd : DoubleQuantumDot} {ψ : TwoElectronWavefunction}
    (hantisymm : ψ.IsAntisymmetric) {t x : ℝ} {m₁ m₂ : Fin 2}
    (h2 : ∃ g2Plus g2Minus : ℂ,
      Filter.Tendsto (fun y ↦ ψ.lead m₂ m₁ x y t) (nhdsWithin 0 (Set.Ioi 0)) (nhds g2Plus) ∧
      Filter.Tendsto (fun y ↦ ψ.lead m₂ m₁ x y t) (nhdsWithin 0 (Set.Iio 0)) (nhds g2Minus) ∧
      g2Plus - g2Minus + Complex.I * ∑ α : Fin 2, dqd.v m₁ α * ψ.leadDot m₂ α x t = 0 ∧
      ψ.lead m₂ m₁ x 0 t = (1 / 2 : ℂ) * (g2Plus + g2Minus)) :
    ∃ g1Plus g1Minus : ℂ,
      Filter.Tendsto (fun y ↦ ψ.lead m₁ m₂ y x t) (nhdsWithin 0 (Set.Ioi 0)) (nhds g1Plus) ∧
      Filter.Tendsto (fun y ↦ ψ.lead m₁ m₂ y x t) (nhdsWithin 0 (Set.Iio 0)) (nhds g1Minus) ∧
      g1Plus - g1Minus - Complex.I * ∑ α : Fin 2, dqd.v m₁ α * ψ.leadDot m₂ α x t = 0 ∧
      ψ.lead m₁ m₂ 0 x t = (1 / 2 : ℂ) * (g1Plus + g1Minus) := by
  obtain ⟨gp, gm, hgp, hgm, hj, hmid⟩ := h2
  have hfun : (fun y ↦ ψ.lead m₁ m₂ y x t) = fun y ↦ -ψ.lead m₂ m₁ x y t := by
    ext y
    exact hantisymm.1 m₁ m₂ y x t
  refine ⟨-gp, -gm, ?_, ?_, ?_, ?_⟩
  · rw [hfun]
    exact hgp.neg
  · rw [hfun]
    exact hgm.neg
  · linear_combination -hj
  · rw [hantisymm.1 m₁ m₂ 0 x t, hmid]
    ring

/-- The zero two-electron wavefunction solves the time-dependent Schrödinger equation. -/
theorem zero_isTwoElectronSchrodingerSol (dqd : DoubleQuantumDot) :
    IsTwoElectronSchrodingerSol dqd 0 where
  antisymm := TwoElectronWavefunction.zero_isAntisymmetric
  lead_pde _ _ _ _ x₁ _ _ _ _ _ _ :=
    ⟨0, 0, 0, hasDerivAt_const x₁ 0, hasDerivAt_const _ 0, hasDerivAt_const _ 0, by simp⟩
  lead_characteristic := by intros; rfl
  lead_matching _ _ _ _ _ _ _ :=
    ⟨⟨0, 0, tendsto_const_nhds, tendsto_const_nhds, by simp, by simp⟩,
     ⟨0, 0, tendsto_const_nhds, tendsto_const_nhds, by simp, by simp⟩⟩
  leadDot_pde _ _ x _ _ _ _ :=
    ⟨0, 0, hasDerivAt_const x 0, hasDerivAt_const _ 0, by simp⟩
  leadDot_matching _ _ _ _ :=
    ⟨0, 0, tendsto_const_nhds, tendsto_const_nhds, by simp, by simp⟩
  doubleOcc_ode t _ _ := ⟨0, hasDerivAt_const t 0, by simp⟩

/-- The sum of two two-electron Schrödinger solutions is again a Schrödinger solution. -/
theorem add_isTwoElectronSchrodingerSol
    {dqd : DoubleQuantumDot} {ψ φ : TwoElectronWavefunction}
    (hψ : IsTwoElectronSchrodingerSol dqd ψ) (hφ : IsTwoElectronSchrodingerSol dqd φ) :
    IsTwoElectronSchrodingerSol dqd (ψ + φ) where
  antisymm := TwoElectronWavefunction.add_isAntisymmetric hψ.antisymm hφ.antisymm
  lead_pde t ht m₁ m₂ x₁ x₂ hx10 hx20 hx12 hx1t hx2t := by
    obtain ⟨gx1a, gx2a, gta, hgx1a, hgx2a, hgta, hpdea⟩ :=
      hψ.lead_pde t ht m₁ m₂ x₁ x₂ hx10 hx20 hx12 hx1t hx2t
    obtain ⟨gx1b, gx2b, gtb, hgx1b, hgx2b, hgtb, hpdeb⟩ :=
      hφ.lead_pde t ht m₁ m₂ x₁ x₂ hx10 hx20 hx12 hx1t hx2t
    refine ⟨gx1a + gx1b, gx2a + gx2b, gta + gtb, hgx1a.add hgx1b, hgx2a.add hgx2b,
      hgta.add hgtb, ?_⟩
    linear_combination hpdea + hpdeb
  lead_characteristic m₁ m₂ x₁ x₂ hx10 hx20 t ht a hx1a hx2a hta := by
    simp only [TwoElectronWavefunction.add_lead]
    rw [hψ.lead_characteristic m₁ m₂ x₁ x₂ hx10 hx20 t ht a hx1a hx2a hta,
      hφ.lead_characteristic m₁ m₂ x₁ x₂ hx10 hx20 t ht a hx1a hx2a hta]
  lead_matching t ht x hx0 hxt m₁ m₂ := by
    obtain ⟨⟨gp2a, gm2a, hgp2a, hgm2a, hj2a, hmid2a⟩,
      ⟨gp1a, gm1a, hgp1a, hgm1a, hj1a, hmid1a⟩⟩ := hψ.lead_matching t ht x hx0 hxt m₁ m₂
    obtain ⟨⟨gp2b, gm2b, hgp2b, hgm2b, hj2b, hmid2b⟩,
      ⟨gp1b, gm1b, hgp1b, hgm1b, hj1b, hmid1b⟩⟩ := hφ.lead_matching t ht x hx0 hxt m₁ m₂
    refine ⟨⟨gp2a + gp2b, gm2a + gm2b, hgp2a.add hgp2b, hgm2a.add hgm2b, ?_, ?_⟩,
      ⟨gp1a + gp1b, gm1a + gm1b, hgp1a.add hgp1b, hgm1a.add hgm1b, ?_, ?_⟩⟩
    · simp only [TwoElectronWavefunction.add_leadDot, mul_add, Finset.sum_add_distrib]
      linear_combination hj2a + hj2b
    · simp only [TwoElectronWavefunction.add_lead]
      linear_combination hmid2a + hmid2b
    · simp only [TwoElectronWavefunction.add_leadDot, mul_add, Finset.sum_add_distrib]
      linear_combination hj1a + hj1b
    · simp only [TwoElectronWavefunction.add_lead]
      linear_combination hmid1a + hmid1b
  leadDot_pde t ht x hx0 hxt m α := by
    obtain ⟨exa, eta, hexa, heta, hpdea⟩ := hψ.leadDot_pde t ht x hx0 hxt m α
    obtain ⟨exb, etb, hexb, hetb, hpdeb⟩ := hφ.leadDot_pde t ht x hx0 hxt m α
    refine ⟨exa + exb, eta + etb, hexa.add hexb, heta.add hetb, ?_⟩
    simp only [TwoElectronWavefunction.add_leadDot, TwoElectronWavefunction.add_lead, mul_add,
      Finset.sum_add_distrib]
    linear_combination hpdea + hpdeb
  leadDot_matching t ht m α := by
    obtain ⟨epa, ema, hepa, hema, hja, hmida⟩ := hψ.leadDot_matching t ht m α
    obtain ⟨epb, emb, hepb, hemb, hjb, hmidb⟩ := hφ.leadDot_matching t ht m α
    refine ⟨epa + epb, ema + emb, hepa.add hepb, hema.add hemb, ?_, ?_⟩
    · simp only [TwoElectronWavefunction.add_doubleOcc]
      linear_combination hja + hjb
    · simp only [TwoElectronWavefunction.add_leadDot]
      linear_combination hmida + hmidb
  doubleOcc_ode t ht α := by
    obtain ⟨fta, hfta, hodea⟩ := hψ.doubleOcc_ode t ht α
    obtain ⟨ftb, hftb, hodeb⟩ := hφ.doubleOcc_ode t ht α
    refine ⟨fta + ftb, hfta.add hftb, ?_⟩
    simp only [TwoElectronWavefunction.add_doubleOcc, TwoElectronWavefunction.add_leadDot,
      sum_fin2] at hodea hodeb ⊢
    linear_combination hodea + hodeb

/-- A complex scalar multiple of a two-electron Schrödinger solution is again a solution. -/
theorem smul_isTwoElectronSchrodingerSol
    (dqd : DoubleQuantumDot) (c : ℂ) {ψ : TwoElectronWavefunction}
    (hψ : IsTwoElectronSchrodingerSol dqd ψ) :
    IsTwoElectronSchrodingerSol dqd (c • ψ) where
  antisymm := TwoElectronWavefunction.smul_isAntisymmetric c hψ.antisymm
  lead_pde t ht m₁ m₂ x₁ x₂ hx10 hx20 hx12 hx1t hx2t := by
    obtain ⟨gx1, gx2, gt, hgx1, hgx2, hgt, hpde⟩ :=
      hψ.lead_pde t ht m₁ m₂ x₁ x₂ hx10 hx20 hx12 hx1t hx2t
    refine ⟨c * gx1, c * gx2, c * gt, hgx1.const_mul c, hgx2.const_mul c, hgt.const_mul c, ?_⟩
    linear_combination c * hpde
  lead_characteristic m₁ m₂ x₁ x₂ hx10 hx20 t ht a hx1a hx2a hta := by
    simp only [TwoElectronWavefunction.smul_lead]
    rw [hψ.lead_characteristic m₁ m₂ x₁ x₂ hx10 hx20 t ht a hx1a hx2a hta]
  lead_matching t ht x hx0 hxt m₁ m₂ := by
    obtain ⟨⟨gp2, gm2, hgp2, hgm2, hj2, hmid2⟩, ⟨gp1, gm1, hgp1, hgm1, hj1, hmid1⟩⟩ :=
      hψ.lead_matching t ht x hx0 hxt m₁ m₂
    refine ⟨⟨c * gp2, c * gm2, hgp2.const_mul c, hgm2.const_mul c, ?_, ?_⟩,
      ⟨c * gp1, c * gm1, hgp1.const_mul c, hgm1.const_mul c, ?_, ?_⟩⟩
    · simp only [TwoElectronWavefunction.smul_leadDot]
      have hsum : (∑ α : Fin 2, dqd.v m₂ α * (c * ψ.leadDot m₁ α x t)) =
          c * ∑ α : Fin 2, dqd.v m₂ α * ψ.leadDot m₁ α x t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ by ring
      rw [hsum]
      linear_combination c * hj2
    · simp only [TwoElectronWavefunction.smul_lead]
      linear_combination c * hmid2
    · simp only [TwoElectronWavefunction.smul_leadDot]
      have hsum : (∑ α : Fin 2, dqd.v m₁ α * (c * ψ.leadDot m₂ α x t)) =
          c * ∑ α : Fin 2, dqd.v m₁ α * ψ.leadDot m₂ α x t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ by ring
      rw [hsum]
      linear_combination c * hj1
    · simp only [TwoElectronWavefunction.smul_lead]
      linear_combination c * hmid1
  leadDot_pde t ht x hx0 hxt m α := by
    obtain ⟨ex, et, hex, het, hpde⟩ := hψ.leadDot_pde t ht x hx0 hxt m α
    refine ⟨c * ex, c * et, hex.const_mul c, het.const_mul c, ?_⟩
    simp only [TwoElectronWavefunction.smul_leadDot, TwoElectronWavefunction.smul_lead]
    have hsum : (∑ n : Fin 2, star (dqd.v n α) * (c * ψ.lead m n x 0 t)) =
        c * ∑ n : Fin 2, star (dqd.v n α) * ψ.lead m n x 0 t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hsum]
    linear_combination c * hpde
  leadDot_matching t ht m α := by
    obtain ⟨ep, em, hep, hem, hj, hmid⟩ := hψ.leadDot_matching t ht m α
    refine ⟨c * ep, c * em, hep.const_mul c, hem.const_mul c, ?_, ?_⟩
    · simp only [TwoElectronWavefunction.smul_doubleOcc]
      linear_combination c * hj
    · simp only [TwoElectronWavefunction.smul_leadDot]
      linear_combination c * hmid
  doubleOcc_ode t ht α := by
    obtain ⟨ft, hft, hode⟩ := hψ.doubleOcc_ode t ht α
    refine ⟨c * ft, hft.const_mul c, ?_⟩
    simp only [TwoElectronWavefunction.smul_doubleOcc, TwoElectronWavefunction.smul_leadDot]
    have hsum :
        (∑ m : Fin 2, (star (dqd.v m α) * (c * ψ.leadDot m (otherDot α) 0 t) -
          star (dqd.v m (otherDot α)) * (c * ψ.leadDot m α 0 t))) =
          c * ∑ m : Fin 2, (star (dqd.v m α) * ψ.leadDot m (otherDot α) 0 t -
            star (dqd.v m (otherDot α)) * ψ.leadDot m α 0 t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsum]
    linear_combination c * hode

/-- Negation of a two-electron Schrödinger solution is again a solution. -/
theorem neg_isTwoElectronSchrodingerSol
    {dqd : DoubleQuantumDot} {ψ : TwoElectronWavefunction}
    (hψ : IsTwoElectronSchrodingerSol dqd ψ) :
    IsTwoElectronSchrodingerSol dqd (-ψ) := by
  have hneg : (-ψ : TwoElectronWavefunction) = (-1 : ℂ) • ψ := by
    ext <;> simp
  rw [hneg]
  exact smul_isTwoElectronSchrodingerSol dqd (-1) hψ

/-- Difference of two two-electron Schrödinger solutions is again a solution. -/
theorem sub_isTwoElectronSchrodingerSol
    {dqd : DoubleQuantumDot} {ψ φ : TwoElectronWavefunction}
    (hψ : IsTwoElectronSchrodingerSol dqd ψ) (hφ : IsTwoElectronSchrodingerSol dqd φ) :
    IsTwoElectronSchrodingerSol dqd (ψ - φ) := by
  rw [sub_eq_add_neg]
  exact add_isTwoElectronSchrodingerSol hψ (neg_isTwoElectronSchrodingerSol hφ)

/-- Expresses $g_{mn}(x, 0+, t)$ and $g_{mn}(x, 0, t)$ in terms of the left-hand boundary limit
$g_{mn}(x, 0-, t)$ and $e_{m,\beta}(x, t)$ for a two-electron Schrödinger solution. -/
theorem twoElectron_lead_second_boundary_values
    {dqd : DoubleQuantumDot} {ψ : TwoElectronWavefunction} {m : Fin 2} {x t : ℝ}
    {g2Minus : Fin 2 → ℂ} (hsol : IsTwoElectronSchrodingerSol dqd ψ)
    (ht : 0 < t) (hx0 : x ≠ 0) (hxt : x ≠ t)
    (hg2Minus : ∀ n : Fin 2,
      Filter.Tendsto (fun y ↦ ψ.lead m n x y t) (nhdsWithin 0 (Set.Iio 0)) (nhds (g2Minus n)))
    (n : Fin 2) :
    Filter.Tendsto (fun y ↦ ψ.lead m n x y t) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (g2Minus n - Complex.I * ∑ β : Fin 2, dqd.v n β * ψ.leadDot m β x t)) ∧
      ψ.lead m n x 0 t =
        g2Minus n - (1 / 2 : ℂ) * Complex.I * ∑ β : Fin 2, dqd.v n β * ψ.leadDot m β x t := by
  obtain ⟨⟨gp, gm, hgp, hgm, hj, hmid⟩, _⟩ := hsol.lead_matching t ht x hx0 hxt m n
  have hgm_eq : gm = g2Minus n := tendsto_Iio_unique hgm (hg2Minus n)
  rw [hgm_eq] at hj hmid
  have hgp_eq : gp = g2Minus n - Complex.I * ∑ β : Fin 2, dqd.v n β * ψ.leadDot m β x t := by
    linear_combination hj
  refine ⟨hgp_eq ▸ hgp, ?_⟩
  rw [hmid, hgp_eq]
  ring

/-- Expresses $e_{m,\gamma}(0+, t)$ and $e_{m,\gamma}(0, t)$ in terms of the left-hand boundary
limit $e_{m,\gamma}(0-, t)$ and $f_{\gamma\overline{\gamma}}(t)$ for a two-electron Schrödinger
solution. -/
theorem twoElectron_leadDot_boundary_values
    {dqd : DoubleQuantumDot} {ψ : TwoElectronWavefunction} {t : ℝ} {eMinus : Fin 2 → Fin 2 → ℂ}
    (hsol : IsTwoElectronSchrodingerSol dqd ψ) (ht : 0 < t)
    (heMinus : ∀ m γ : Fin 2,
      Filter.Tendsto (fun x ↦ ψ.leadDot m γ x t) (nhdsWithin 0 (Set.Iio 0)) (nhds (eMinus m γ)))
    (m γ : Fin 2) :
    Filter.Tendsto (fun x ↦ ψ.leadDot m γ x t) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (eMinus m γ + Complex.I * dqd.v m (otherDot γ) * ψ.doubleOcc γ (otherDot γ) t)) ∧
      ψ.leadDot m γ 0 t =
        eMinus m γ + (1 / 2 : ℂ) * Complex.I * dqd.v m (otherDot γ) *
          ψ.doubleOcc γ (otherDot γ) t := by
  obtain ⟨ep, em, hep, hem, hj, hmid⟩ := hsol.leadDot_matching t ht m γ
  have hem_eq : em = eMinus m γ := tendsto_Iio_unique hem (heMinus m γ)
  rw [hem_eq] at hj hmid
  have hep_eq :
      ep = eMinus m γ + Complex.I * dqd.v m (otherDot γ) * ψ.doubleOcc γ (otherDot γ) t := by
    linear_combination hj
  refine ⟨hep_eq ▸ hep, ?_⟩
  rw [hmid, hep_eq]
  ring

/-- Reduced coupled PDE for the mixed lead-dot amplitude $e_{m,\alpha}(x, t)$ away from $x = 0$
and $x = t$, obtained by eliminating $g_{mn}(x, 0, t)$ in favor of the left-hand boundary limits
$g_{mn}(x, 0-, t)$ and the level-width matrix $\Gamma_{\alpha\beta}$. -/
theorem twoElectron_reduced_leadDot_pde
    {dqd : DoubleQuantumDot} {ψ : TwoElectronWavefunction} {m α : Fin 2} {x t : ℝ}
    {g2Minus : Fin 2 → ℂ} (hsol : IsTwoElectronSchrodingerSol dqd ψ)
    (ht : 0 < t) (hx0 : x ≠ 0) (hxt : x ≠ t)
    (hg2Minus : ∀ n : Fin 2,
      Filter.Tendsto (fun y ↦ ψ.lead m n x y t) (nhdsWithin 0 (Set.Iio 0)) (nhds (g2Minus n))) :
    ∃ ex et : ℂ,
      HasDerivAt (fun y ↦ ψ.leadDot m α y t) ex x ∧
      HasDerivAt (fun τ ↦ ψ.leadDot m α x τ) et t ∧
      Complex.I * (et + ex) -
        ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * ψ.leadDot m α x t -
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          ψ.leadDot m (otherDot α) x t =
        ∑ n : Fin 2, star (dqd.v n α) * g2Minus n := by
  obtain ⟨ex, et, hex, het, hpde⟩ := hsol.leadDot_pde t ht x hx0 hxt m α
  refine ⟨ex, et, hex, het, ?_⟩
  have hbdy : ∀ n : Fin 2,
      ψ.lead m n x 0 t =
        g2Minus n - (1 / 2 : ℂ) * Complex.I * ∑ β : Fin 2, dqd.v n β * ψ.leadDot m β x t :=
    fun n ↦ (twoElectron_lead_second_boundary_values hsol ht hx0 hxt hg2Minus n).2
  have hterm : ∀ n : Fin 2,
      star (dqd.v n α) *
          (g2Minus n -
            (1 / 2 : ℂ) * Complex.I * ∑ β : Fin 2, dqd.v n β * ψ.leadDot m β x t) =
        star (dqd.v n α) * g2Minus n -
          (1 / 2 : ℂ) * Complex.I *
            (star (dqd.v n α) * ∑ β : Fin 2, dqd.v n β * ψ.leadDot m β x t) :=
    fun n ↦ by ring
  have hsum :
      (∑ n : Fin 2, star (dqd.v n α) * ψ.lead m n x 0 t) =
        (∑ n : Fin 2, star (dqd.v n α) * g2Minus n) -
          Complex.I * dqd.gamma α α * ψ.leadDot m α x t -
          Complex.I * dqd.gamma α (otherDot α) * ψ.leadDot m (otherDot α) x t := by
    calc
      (∑ n : Fin 2, star (dqd.v n α) * ψ.lead m n x 0 t)
        = ∑ n : Fin 2, star (dqd.v n α) *
            (g2Minus n -
              (1 / 2 : ℂ) * Complex.I * ∑ β : Fin 2, dqd.v n β * ψ.leadDot m β x t) := by
          refine Finset.sum_congr rfl fun n _ ↦ by rw [hbdy n]
      _ = (∑ n : Fin 2, star (dqd.v n α) * g2Minus n) -
            (1 / 2 : ℂ) * Complex.I *
              ∑ n : Fin 2, star (dqd.v n α) * (∑ β : Fin 2, dqd.v n β * ψ.leadDot m β x t) := by
          simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ n : Fin 2, star (dqd.v n α) * g2Minus n) -
            (1 / 2 : ℂ) * Complex.I *
              (2 * dqd.gamma α α * ψ.leadDot m α x t +
                2 * dqd.gamma α (otherDot α) * ψ.leadDot m (otherDot α) x t) := by
          rw [sum_star_v_mul_sum_v dqd (fun β ↦ ψ.leadDot m β x t) α]
      _ = (∑ n : Fin 2, star (dqd.v n α) * g2Minus n) -
            Complex.I * dqd.gamma α α * ψ.leadDot m α x t -
            Complex.I * dqd.gamma α (otherDot α) * ψ.leadDot m (otherDot α) x t := by
          ring
  rw [one_div_I_eq_neg_I] at hpde
  linear_combination hpde + hsum

/-- Variant of `twoElectron_reduced_leadDot_pde` for given spatial and temporal derivative
witnesses `hex` and `het`. -/
theorem twoElectron_reduced_leadDot_pde_of_hasDerivAt
    {dqd : DoubleQuantumDot} {ψ : TwoElectronWavefunction} {m α : Fin 2} {x t : ℝ}
    {ex et : ℂ} {g2Minus : Fin 2 → ℂ}
    (hsol : IsTwoElectronSchrodingerSol dqd ψ) (ht : 0 < t) (hx0 : x ≠ 0) (hxt : x ≠ t)
    (hex : HasDerivAt (fun y ↦ ψ.leadDot m α y t) ex x)
    (het : HasDerivAt (fun τ ↦ ψ.leadDot m α x τ) et t)
    (hg2Minus : ∀ n : Fin 2,
      Filter.Tendsto (fun y ↦ ψ.lead m n x y t) (nhdsWithin 0 (Set.Iio 0)) (nhds (g2Minus n))) :
    Complex.I * (et + ex) -
      ((dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α) * ψ.leadDot m α x t -
      (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
        ψ.leadDot m (otherDot α) x t =
      ∑ n : Fin 2, star (dqd.v n α) * g2Minus n := by
  obtain ⟨ex', et', hex', het', hpde⟩ :=
    twoElectron_reduced_leadDot_pde hsol ht hx0 hxt hg2Minus
  rw [hex.unique hex', het.unique het']
  exact hpde

/-- Reduced double-occupancy ODE obtained by eliminating $e_{m,\alpha}(0, t)$ and
$e_{m,\overline{\alpha}}(0, t)$ via the jump matching and midpoint rules at $x = 0$, introducing
the two-body resonance energy $E_R^{(2)} = 2\overline{\epsilon}_{\mathrm{d}} + U' -
2\mathrm{i}\overline{\Gamma}$. -/
theorem twoElectron_reduced_doubleOcc_ode
    {dqd : DoubleQuantumDot} {ψ : TwoElectronWavefunction} {t : ℝ}
    {eMinus : Fin 2 → Fin 2 → ℂ} (hsol : IsTwoElectronSchrodingerSol dqd ψ) (ht : 0 < t)
    (heMinus : ∀ m β : Fin 2,
      Filter.Tendsto (fun x ↦ ψ.leadDot m β x t) (nhdsWithin 0 (Set.Iio 0)) (nhds (eMinus m β)))
    (α : Fin 2) :
    ∃ ft : ℂ,
      HasDerivAt (ψ.doubleOcc α (otherDot α)) ft t ∧
      Complex.I * ft - dqd.twoBodyResEnergy * ψ.doubleOcc α (otherDot α) t =
        ∑ m : Fin 2, ∑ β : Fin 2,
          dotSign α * dotSign β * star (dqd.v m β) * eMinus m (otherDot β) := by
  obtain ⟨ft, hft, hode⟩ := hsol.doubleOcc_ode t ht α
  refine ⟨ft, hft, ?_⟩
  have hbdy : ∀ m γ : Fin 2,
      ψ.leadDot m γ 0 t =
        eMinus m γ + (1 / 2 : ℂ) * Complex.I * dqd.v m (otherDot γ) *
          ψ.doubleOcc γ (otherDot γ) t :=
    fun m γ ↦ (twoElectron_leadDot_boundary_values hsol ht heMinus m γ).2
  have hanti : ψ.doubleOcc (otherDot α) α t = -ψ.doubleOcc α (otherDot α) t :=
    hsol.antisymm.2 (otherDot α) α t
  have hsum_m : ∀ m : Fin 2,
      star (dqd.v m α) * ψ.leadDot m (otherDot α) 0 t -
        star (dqd.v m (otherDot α)) * ψ.leadDot m α 0 t =
      (star (dqd.v m α) * eMinus m (otherDot α) -
        star (dqd.v m (otherDot α)) * eMinus m α) -
        (1 / 2 : ℂ) * Complex.I *
          (star (dqd.v m α) * dqd.v m α +
            star (dqd.v m (otherDot α)) * dqd.v m (otherDot α)) *
          ψ.doubleOcc α (otherDot α) t := by
    intro m
    rw [hbdy m (otherDot α), hbdy m α, otherDot_otherDot, hanti]
    ring
  have hsum :
      (∑ m : Fin 2,
        (star (dqd.v m α) * ψ.leadDot m (otherDot α) 0 t -
          star (dqd.v m (otherDot α)) * ψ.leadDot m α 0 t)) =
      (∑ m : Fin 2, ∑ β : Fin 2,
        dotSign α * dotSign β * star (dqd.v m β) * eMinus m (otherDot β)) -
        2 * Complex.I * (dqd.gammaBar : ℂ) * ψ.doubleOcc α (otherDot α) t := by
    calc
      (∑ m : Fin 2,
        (star (dqd.v m α) * ψ.leadDot m (otherDot α) 0 t -
          star (dqd.v m (otherDot α)) * ψ.leadDot m α 0 t))
        = ∑ m : Fin 2,
            ((star (dqd.v m α) * eMinus m (otherDot α) -
              star (dqd.v m (otherDot α)) * eMinus m α) -
              (1 / 2 : ℂ) * Complex.I *
                (star (dqd.v m α) * dqd.v m α +
                  star (dqd.v m (otherDot α)) * dqd.v m (otherDot α)) *
                ψ.doubleOcc α (otherDot α) t) := by
          refine Finset.sum_congr rfl fun m _ ↦ hsum_m m
      _ = (∑ m : Fin 2,
            (star (dqd.v m α) * eMinus m (otherDot α) -
              star (dqd.v m (otherDot α)) * eMinus m α)) -
            (1 / 2 : ℂ) * Complex.I *
              (∑ m : Fin 2, (star (dqd.v m α) * dqd.v m α +
                star (dqd.v m (otherDot α)) * dqd.v m (otherDot α))) *
              ψ.doubleOcc α (otherDot α) t := by
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ m : Fin 2, ∑ β : Fin 2,
            dotSign α * dotSign β * star (dqd.v m β) * eMinus m (otherDot β)) -
            2 * Complex.I * (dqd.gammaBar : ℂ) * ψ.doubleOcc α (otherDot α) t := by
          rw [sum_dotSign_doubleOcc dqd eMinus α, sum_doubleOcc_gammaBar dqd α]
          ring
  rw [hode, hsum, twoBodyResEnergy_eq]
  ring

/-- Variant of `twoElectron_reduced_doubleOcc_ode` for a given derivative witness `hft`. -/
theorem twoElectron_reduced_doubleOcc_ode_of_hasDerivAt
    {dqd : DoubleQuantumDot} {ψ : TwoElectronWavefunction} {t : ℝ} {ft : ℂ}
    {eMinus : Fin 2 → Fin 2 → ℂ} (hsol : IsTwoElectronSchrodingerSol dqd ψ) (ht : 0 < t)
    (α : Fin 2) (hft : HasDerivAt (ψ.doubleOcc α (otherDot α)) ft t)
    (heMinus : ∀ m β : Fin 2,
      Filter.Tendsto (fun x ↦ ψ.leadDot m β x t) (nhdsWithin 0 (Set.Iio 0)) (nhds (eMinus m β))) :
    Complex.I * ft - dqd.twoBodyResEnergy * ψ.doubleOcc α (otherDot α) t =
      ∑ m : Fin 2, ∑ β : Fin 2,
        dotSign α * dotSign β * star (dqd.v m β) * eMinus m (otherDot β) := by
  obtain ⟨ft', hft', hode⟩ := twoElectron_reduced_doubleOcc_ode hsol ht heMinus α
  rw [hft.unique hft']
  exact hode

/-- Rotating-frame differential equation for the transformed double-occupancy amplitude
$\tilde{f}_{\alpha\overline{\alpha}}(t) = \exp(\mathrm{i} E_R^{(2)} t)
f_{\alpha\overline{\alpha}}(t)$. -/
theorem twoElectron_rotatingFrame_doubleOcc_ode
    {dqd : DoubleQuantumDot} {ψ : TwoElectronWavefunction} {t : ℝ} {ft : ℂ}
    {eMinus : Fin 2 → Fin 2 → ℂ} (hsol : IsTwoElectronSchrodingerSol dqd ψ) (ht : 0 < t)
    (α : Fin 2) (hft : HasDerivAt (ψ.doubleOcc α (otherDot α)) ft t)
    (heMinus : ∀ m β : Fin 2,
      Filter.Tendsto (fun x ↦ ψ.leadDot m β x t) (nhdsWithin 0 (Set.Iio 0)) (nhds (eMinus m β))) :
    let fTilde : ℝ → ℂ :=
      fun τ ↦ Complex.exp (Complex.I * dqd.twoBodyResEnergy * τ) * ψ.doubleOcc α (otherDot α) τ
    ∃ ftTilde : ℂ,
      HasDerivAt fTilde ftTilde t ∧
      ftTilde =
        -Complex.I * Complex.exp (Complex.I * dqd.twoBodyResEnergy * t) *
          ∑ m : Fin 2, ∑ β : Fin 2,
            dotSign α * dotSign β * star (dqd.v m β) * eMinus m (otherDot β) := by
  intro fTilde
  have hexp :
      HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * dqd.twoBodyResEnergy * τ))
        (Complex.I * dqd.twoBodyResEnergy *
          Complex.exp (Complex.I * dqd.twoBodyResEnergy * t)) t := by
    have hlin :
        HasDerivAt (fun w : ℂ ↦ Complex.I * dqd.twoBodyResEnergy * w)
          (Complex.I * dqd.twoBodyResEnergy) t := by
      simpa using (hasDerivAt_id (t : ℂ)).const_mul (Complex.I * dqd.twoBodyResEnergy)
    simpa [mul_comm] using hlin.cexp.comp_ofReal
  have hprod :
      HasDerivAt fTilde
        (Complex.I * dqd.twoBodyResEnergy *
          Complex.exp (Complex.I * dqd.twoBodyResEnergy * t) *
          ψ.doubleOcc α (otherDot α) t +
          Complex.exp (Complex.I * dqd.twoBodyResEnergy * t) * ft) t :=
    hexp.mul hft
  refine ⟨_, hprod, ?_⟩
  have hode := twoElectron_reduced_doubleOcc_ode_of_hasDerivAt hsol ht α hft heMinus
  rw [← hode]
  ring_nf
  simp [Complex.I_sq]

/-! ### Non-vacuity benchmarks for one- and two-electron Schrödinger solutions -/

/-- Outgoing causal chiral wavepacket
$2c\,\mathbf{1}_{(0, t)}(x)\,\e^{2(x - t)} + c\,\mathbf{1}_{\{0\}}(x)\,\e^{-2t}$
with jump $2c\,\e^{-2t}$ across $x = 0$ and midpoint value $c\,\e^{-2t}$ at $x = 0$. -/
noncomputable def chiralPacket (c : ℂ) (x t : ℝ) : ℂ :=
  if x ∈ Set.Ioo 0 t then 2 * c * Complex.exp (2 * ((x : ℂ) - t))
  else if x = 0 then c * Complex.exp (-2 * (t : ℂ))
  else 0

private lemma chiralPacket_at_zero (c : ℂ) (t : ℝ) :
    chiralPacket c 0 t = c * Complex.exp (-2 * (t : ℂ)) := by
  dsimp [chiralPacket]
  split_ifs with h1 h2
  · exact absurd h1.1 (lt_irrefl 0)
  · rfl
  · exact absurd rfl h2

private lemma chiralPacket_eq_of_mem {c : ℂ} {x t : ℝ} (h1 : x ∈ Set.Ioo 0 t) :
    chiralPacket c x t = 2 * c * Complex.exp (2 * ((x : ℂ) - t)) := by
  dsimp [chiralPacket]
  split_ifs
  rfl

private lemma chiralPacket_eq_zero {c : ℂ} {x t : ℝ} (h1 : x ∉ Set.Ioo 0 t) (h2 : x ≠ 0) :
    chiralPacket c x t = 0 := by
  dsimp [chiralPacket]
  split_ifs
  rfl

private lemma chiralPacket_characteristic (c : ℂ) {x t a : ℝ}
    (hx0 : x ≠ 0) (hxa : 0 < x * (x + a)) :
    chiralPacket c (x + a) (t + a) = chiralPacket c x t := by
  have hxa0 : x + a ≠ 0 := fun h ↦ by simp [h] at hxa
  have hpos_iff : 0 < x + a ↔ 0 < x := by
    constructor
    · intro h
      by_contra hle
      have hneg : x < 0 := lt_of_le_of_ne (not_lt.mp hle) hx0
      linarith [mul_neg_of_neg_of_pos hneg h]
    · intro h
      by_contra hle
      have hneg : x + a < 0 := lt_of_le_of_ne (not_lt.mp hle) hxa0
      linarith [mul_neg_of_pos_of_neg h hneg]
  have hmem : x + a ∈ Set.Ioo 0 (t + a) ↔ x ∈ Set.Ioo 0 t := by
    simp only [Set.mem_Ioo, hpos_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  by_cases hxmem : x ∈ Set.Ioo 0 t
  · rw [chiralPacket_eq_of_mem (hmem.mpr hxmem), chiralPacket_eq_of_mem hxmem]
    congr 2
    push_cast
    ring
  · rw [chiralPacket_eq_zero (fun h ↦ hxmem (hmem.mp h)) hxa0,
      chiralPacket_eq_zero hxmem hx0]

private lemma chiralPacket_hasDerivAt (c : ℂ) {x t : ℝ} (ht : 0 < t) (hx0 : x ≠ 0) (hxt : x ≠ t) :
    ∃ gx gt : ℂ,
      HasDerivAt (fun y : ℝ ↦ chiralPacket c y t) gx x ∧
      HasDerivAt (fun τ : ℝ ↦ chiralPacket c x τ) gt t ∧
      Complex.I * gt = (1 / Complex.I) * gx := by
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · have hx_ev : (fun y : ℝ ↦ chiralPacket c y t) =ᶠ[nhds x] fun _ ↦ 0 := by
      refine Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hxneg) fun y hy ↦ ?_
      exact chiralPacket_eq_zero (fun h ↦ absurd (h.1.trans hy) (lt_irrefl 0)) (ne_of_lt hy)
    have ht_ev : (fun τ : ℝ ↦ chiralPacket c x τ) =ᶠ[nhds t] fun _ ↦ 0 := by
      refine Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun τ _ ↦ ?_
      exact chiralPacket_eq_zero (fun h ↦ absurd (h.1.trans hxneg) (lt_irrefl 0)) hx0
    exact ⟨0, 0, (hasDerivAt_const x 0).congr_of_eventuallyEq hx_ev,
      (hasDerivAt_const t 0).congr_of_eventuallyEq ht_ev, by simp⟩
  · exact absurd rfl hx0
  · rcases lt_trichotomy x t with hxt_lt | rfl | hxt_gt
    · have hx_ev :
          (fun y : ℝ ↦ chiralPacket c y t) =ᶠ[nhds x]
            fun y : ℝ ↦ 2 * c * Complex.exp (2 * ((y : ℂ) - t)) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨hxpos, hxt_lt⟩)
          fun _ hy ↦ chiralPacket_eq_of_mem hy
      have ht_ev :
          (fun τ : ℝ ↦ chiralPacket c x τ) =ᶠ[nhds t]
            fun τ : ℝ ↦ 2 * c * Complex.exp (2 * ((x : ℂ) - τ)) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hxt_lt)
          fun _ hτ ↦ chiralPacket_eq_of_mem ⟨hxpos, hτ⟩
      have hdx := (hasDerivAt_cexp_chiral_x 2 x t).const_mul (2 * c)
      have hdt := (hasDerivAt_cexp_chiral_t 2 x t).const_mul (2 * c)
      refine ⟨_, _, hdx.congr_of_eventuallyEq hx_ev, hdt.congr_of_eventuallyEq ht_ev, ?_⟩
      rw [one_div_I_eq_neg_I]
      ring
    · exact absurd rfl hxt
    · have hx_ev : (fun y : ℝ ↦ chiralPacket c y t) =ᶠ[nhds x] fun _ ↦ 0 := by
        refine Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hxt_gt) fun y hy ↦ ?_
        exact chiralPacket_eq_zero (fun h ↦ absurd (hy.trans h.2) (lt_irrefl t))
          (ne_of_gt (ht.trans hy))
      have ht_ev : (fun τ : ℝ ↦ chiralPacket c x τ) =ᶠ[nhds t] fun _ ↦ 0 := by
        refine Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hxt_gt) fun τ hτ ↦ ?_
        exact chiralPacket_eq_zero (fun h ↦ absurd (hτ.trans h.2) (lt_irrefl τ)) hx0
      exact ⟨0, 0, (hasDerivAt_const x 0).congr_of_eventuallyEq hx_ev,
        (hasDerivAt_const t 0).congr_of_eventuallyEq ht_ev, by simp⟩

private lemma chiralPacket_tendsto_Ioi (c : ℂ) {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun x : ℝ ↦ chiralPacket c x t) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * c * Complex.exp (-2 * (t : ℂ)))) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ 2 * c * Complex.exp (2 * ((x : ℂ) - t))) 0 := by
    fun_prop
  have hlim : Filter.Tendsto (fun x : ℝ ↦ 2 * c * Complex.exp (2 * ((x : ℂ) - t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * c * Complex.exp (-2 * (t : ℂ)))) := by
    have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h0
  exact hlim.congr'
    (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT ht) fun _ hx ↦ (chiralPacket_eq_of_mem hx).symm)

private lemma chiralPacket_tendsto_Iio (c : ℂ) (t : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ chiralPacket c x t) (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
  refine tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ ?_)
  have hxlt : x < 0 := hx
  exact (chiralPacket_eq_zero (fun h ↦ absurd (h.1.trans hxlt) (lt_irrefl 0)) (ne_of_lt hxlt)).symm

private lemma hasDerivAt_cexp_neg_two (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (-2 * (τ : ℂ))) (-2 * Complex.exp (-2 * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun w : ℂ ↦ (-2 : ℂ) * w) (-2) t := by
    simpa using (hasDerivAt_id (t : ℂ)).const_mul (-2 : ℂ)
  simpa [mul_comm] using hlin.cexp.comp_ofReal

/-- Explicit nontrivial one-electron wavefunction with outgoing chiral wavepacket
$g_m(x, t) = -2\mathrm{i}\,\mathbf{1}_{(0, t)}(x)\,\e^{2(x - t)} -
\mathrm{i}\,\mathbf{1}_{\{0\}}(x)\,\e^{-2t}$ and dot amplitude $e_\alpha(t) = \e^{-2t}$,
solving `parallelDQD 1 0 0`. -/
noncomputable def benchmarkOneElectronWavefunction : OneElectronWavefunction where
  lead _ x t := chiralPacket (-Complex.I) x t
  dot _ t := Complex.exp (-2 * (t : ℂ))

private lemma parallelDQD_v (v eps uPrime : ℝ) (m α : Fin 2) :
    (parallelDQD v eps uPrime).v m α = (v : ℂ) := rfl

private lemma parallelDQD_vPrime (v eps uPrime : ℝ) :
    (parallelDQD v eps uPrime).vPrime = 0 := rfl

private lemma parallelDQD_vPrimeDot (v eps uPrime : ℝ) (α : Fin 2) :
    (parallelDQD v eps uPrime).vPrimeDot α = 0 := by
  fin_cases α <;> simp [parallelDQD_vPrime]

private lemma parallelDQD_epsD (v eps uPrime : ℝ) (α : Fin 2) :
    (parallelDQD v eps uPrime).epsD α = if α = 0 then eps else -eps := rfl

/-- `benchmarkOneElectronWavefunction` is a nonzero exact solution of the one-electron
time-dependent Schrödinger equation for `parallelDQD 1 0 0`. -/
theorem benchmarkOneElectronWavefunction_isSol :
    IsOneElectronSchrodingerSol (parallelDQD 1 0 0) benchmarkOneElectronWavefunction ∧
      benchmarkOneElectronWavefunction ≠ 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht _ x hx0 hxt
    exact chiralPacket_hasDerivAt (-Complex.I) ht hx0 hxt
  · intro _ x hx0 _ _ _ hxa _
    exact chiralPacket_characteristic (-Complex.I) hx0 hxa
  · intro t ht m
    refine ⟨-2 * Complex.I * Complex.exp (-2 * (t : ℂ)), 0, ?_, ?_, ?_, ?_⟩
    · simpa [benchmarkOneElectronWavefunction, mul_assoc] using
        chiralPacket_tendsto_Ioi (-Complex.I) ht
    · exact chiralPacket_tendsto_Iio (-Complex.I) t
    · simp [benchmarkOneElectronWavefunction, parallelDQD_v]
      ring
    · dsimp [benchmarkOneElectronWavefunction]
      rw [chiralPacket_at_zero]
      ring
  · intro t _ α
    refine ⟨-2 * Complex.exp (-2 * (t : ℂ)), hasDerivAt_cexp_neg_two t, ?_⟩
    simp only [benchmarkOneElectronWavefunction, chiralPacket_at_zero, sum_fin2, parallelDQD_v,
      parallelDQD_vPrimeDot, parallelDQD_epsD]
    fin_cases α <;> simp <;> ring
  · intro h
    have h0 := congr_fun (congr_fun (congr_arg OneElectronWavefunction.dot h) 0) 0
    simp [benchmarkOneElectronWavefunction] at h0

/-- Antisymmetric coupling configuration $v_{m 0} = 1$, $v_{m 1} = -1$, $v' = 0$,
$\epsilon_{\mathrm{d}\alpha} = 0$, $U' = 0$ used to construct an explicit coupled two-electron
Schrödinger solution benchmark. -/
def benchmarkTwoElectronDQD : DoubleQuantumDot where
  v := fun _ α ↦ if α = 0 then 1 else -1
  vPrime := 0
  epsD := fun _ ↦ 0
  uPrime := 0

/-- Explicit nontrivial antisymmetric two-electron wavefunction with $g_{m_1 m_2} = 0$,
$e_{m,\alpha}(x, t) = -\mathrm{i}\,\mathbf{1}_{(0, t)}(x)\,\e^{2(x - t)} -
\frac{\mathrm{i}}{2}\,\mathbf{1}_{\{0\}}(x)\,\e^{-2t}$, and
$f_{01}(t) = -f_{10}(t) = \e^{-2t}$, solving `benchmarkTwoElectronDQD`. -/
noncomputable def benchmarkTwoElectronWavefunction : TwoElectronWavefunction where
  lead _ _ _ _ _ := 0
  leadDot _ _ x t := chiralPacket (-(1 / 2 : ℂ) * Complex.I) x t
  doubleOcc α β t :=
    if α = β then 0
    else if α = 0 then Complex.exp (-2 * (t : ℂ))
    else -Complex.exp (-2 * (t : ℂ))

/-- `benchmarkTwoElectronWavefunction` is a nonzero exact solution of the two-electron
time-dependent Schrödinger equation for `benchmarkTwoElectronDQD`. -/
theorem benchmarkTwoElectronWavefunction_isSol :
    IsTwoElectronSchrodingerSol benchmarkTwoElectronDQD benchmarkTwoElectronWavefunction ∧
      benchmarkTwoElectronWavefunction ≠ 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨fun _ _ _ _ _ ↦ by simp [benchmarkTwoElectronWavefunction], fun α β t ↦ ?_⟩
    fin_cases α <;> fin_cases β <;> simp [benchmarkTwoElectronWavefunction]
  · intro _ _ _ _ x₁ _ _ _ _ _ _
    exact ⟨0, 0, 0, hasDerivAt_const x₁ 0, hasDerivAt_const _ 0, hasDerivAt_const _ 0, by simp⟩
  · intros
    rfl
  · intro t _ x _ _ m₁ m₂
    have hsum :
        (∑ α : Fin 2, benchmarkTwoElectronDQD.v m₂ α *
          benchmarkTwoElectronWavefunction.leadDot m₁ α x t) = 0 := by
      simp [benchmarkTwoElectronDQD, benchmarkTwoElectronWavefunction]
    have hsum1 :
        (∑ α : Fin 2, benchmarkTwoElectronDQD.v m₁ α *
          benchmarkTwoElectronWavefunction.leadDot m₂ α x t) = 0 := by
      simp [benchmarkTwoElectronDQD, benchmarkTwoElectronWavefunction]
    refine ⟨⟨0, 0, tendsto_const_nhds, tendsto_const_nhds, ?_, ?_⟩,
      ⟨0, 0, tendsto_const_nhds, tendsto_const_nhds, ?_, ?_⟩⟩
    · rw [hsum]
      simp
    · simp [benchmarkTwoElectronWavefunction]
    · rw [hsum1]
      simp
    · simp [benchmarkTwoElectronWavefunction]
  · intro t ht x hx0 hxt m α
    obtain ⟨ex, et, hex, het, hpde⟩ :=
      chiralPacket_hasDerivAt (-(1 / 2 : ℂ) * Complex.I) ht hx0 hxt
    refine ⟨ex, et, hex, het, ?_⟩
    simp only [benchmarkTwoElectronWavefunction, benchmarkTwoElectronDQD, Complex.ofReal_zero,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
    fin_cases α <;> simp [hpde]
  · intro t ht m α
    refine ⟨-Complex.I * Complex.exp (-2 * (t : ℂ)), 0, ?_, ?_, ?_, ?_⟩
    · have hlim := chiralPacket_tendsto_Ioi (-(1 / 2 : ℂ) * Complex.I) ht
      have hconst : (2 : ℂ) * (-(1 / 2 : ℂ) * Complex.I) = -Complex.I := by ring
      rw [hconst] at hlim
      exact hlim
    · exact chiralPacket_tendsto_Iio (-(1 / 2 : ℂ) * Complex.I) t
    · fin_cases α <;>
        simp [benchmarkTwoElectronDQD, benchmarkTwoElectronWavefunction]
    · simp only [benchmarkTwoElectronWavefunction, chiralPacket_at_zero]
      ring
  · intro t _ α
    fin_cases α
    · refine ⟨-2 * Complex.exp (-2 * (t : ℂ)), ?_, ?_⟩
      · refine (hasDerivAt_cexp_neg_two t).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun τ ↦ ?_)
        simp [benchmarkTwoElectronWavefunction]
      · rw [benchmarkTwoElectronDQD.epsBar_eq_alpha 0]
        simp [benchmarkTwoElectronDQD, benchmarkTwoElectronWavefunction, chiralPacket_at_zero]
        ring
    · refine ⟨2 * Complex.exp (-2 * (t : ℂ)), ?_, ?_⟩
      · have hderiv :
            HasDerivAt (fun τ : ℝ ↦ -Complex.exp (-2 * (τ : ℂ)))
              (2 * Complex.exp (-2 * (t : ℂ))) t := by
          convert (hasDerivAt_cexp_neg_two t).neg using 1
          ring
        refine hderiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)
        simp [benchmarkTwoElectronWavefunction]
      · rw [benchmarkTwoElectronDQD.epsBar_eq_alpha 0]
        simp [benchmarkTwoElectronDQD, benchmarkTwoElectronWavefunction, chiralPacket_at_zero]
        ring
  · intro h
    have h0 :=
      congr_fun (congr_fun (congr_fun (congr_arg TwoElectronWavefunction.doubleOcc h) 0) 1) 0
    simp [benchmarkTwoElectronWavefunction] at h0

end Papers.arxiv_2403_10251
