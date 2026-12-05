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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One- and Two-Electron Wavefunctions, Probabilities, and Analytic Helpers

Fock-sector wavefunction spaces, fermionic antisymmetry, existence and survival probabilities,
$L^2$-normalizability predicates, and chiral/asymptotic/integral lemmas for the open double
quantum-dot system coupled to two semi-infinite chiral leads.

## Main declarations

- `OneElectronWavefunction`: time-dependent one-electron wavefunction with lead amplitudes
  $g_m(x, t)$ and quantum-dot amplitudes $e_\alpha(t)$, equipped with `AddCommGroup` and
  `Module ℂ` instances and coordinate `@[simp]` lemmas.
- `IsTwoElectronAntisymmetric`, `TwoElectronWavefunction`,
  `TwoElectronWavefunction.IsAntisymmetric`, `TwoElectronWavefunction.antisymmetrize`,
  `TwoElectronWavefunction.antisymmetrize_isAntisymmetric`: two-electron wavefunction space with
  two-lead amplitudes $g_{m_1 m_2}(x_1, x_2, t)$, lead-dot amplitudes $e_{m,\alpha}(x, t)$, and
  double-occupancy amplitudes $f_{\alpha\beta}(t)$, together with fermionic antisymmetry and its
  idempotent antisymmetrization projector.
- `leadExistenceProb`, `leadDotExistenceProb`, `oneElectronSurvivalProb`,
  `twoElectronSurvivalProb`, `OneElectronWavefunction.IsNormalizableAt`,
  `OneElectronWavefunction.totalProb`, `TwoElectronWavefunction.IsNormalizableAt`: existence
  probability densities $P^{(1)}_m(x, t)$ and $P^{(2)}_{m\mathrm{d}}(x, t)$, survival probabilities
  $Q^{(1)}(t)$ and $Q^{(2)}(t)$, total probability, and $L^2$-integrability conditions.
- `hasDerivAt_cexp_chiral_x`, `hasDerivAt_cexp_chiral_t`, `hasDerivAt_chiral_shift_const`:
  chiral wave differentiation and characteristic-translation invariance along $x - t$.
- `tendsto_cexp_neg_re_mul_atTop`, `tendsto_mul_cexp_neg_re_mul_atTop`: exponential and
  polynomial-exponential decay at $t \to +\infty$ for $\mathrm{Re}(z) > 0$.
- `integrable_of_eq_zero_outside_Ioo`, `integral_eq_intervalIntegral_of_eq_zero_outside_Ioo`,
  `integrable_indicator_Ioo_of_continuousOn`, `integral_indicator_Ioo_of_continuousOn`:
  Lebesgue integrability and interval-integral identities for compactly supported and causal
  step-truncated functions.

## Source correspondence

- `t-dep-DQD_20240223_arXiv.tex` (`arXiv:2403.10251v1`):
  - One-electron Fock-state decomposition: lines 382–388.
  - Two-electron Fock-state decomposition and fermionic antisymmetry: lines 418–436.
  - Normalizability of time-evolving one- and two-body resonant states: lines 2044–2050 and
    2319–2323; exceptional-point $t \e^{-z t}$ decay: lines 2052–2058 and 2354–2357.
  - Existence probabilities $P^{(1)}_m(x, t)$ and
    $P^{(2)}_{m\mathrm{d}}(x, t)$: lines 2368–2392.
  - Survival probabilities $Q^{(1)}(t)$ and $Q^{(2)}(t)$: lines 2520–2545.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_10251

/-! ### One-electron wavefunction carrier and vector-space structure -/

/-- One-electron time-dependent wavefunction consisting of lead amplitudes $g_m(x, t)$ for
$m \in \{1, 2\}$ (indexed by `Fin 2`) and quantum-dot amplitudes $e_\alpha(t)$ for
$\alpha \in \{1, 2\}$. -/
@[ext]
structure OneElectronWavefunction where
  /-- Lead wavefunction amplitude $g_m(x, t)$ on lead `m` at position `x` and time `t`. -/
  lead : Fin 2 → ℝ → ℝ → ℂ
  /-- Quantum-dot amplitude $e_\alpha(t)$ on dot `α` at time `t`. -/
  dot : Fin 2 → ℝ → ℂ

namespace OneElectronWavefunction

instance instZero : Zero OneElectronWavefunction :=
  ⟨⟨0, 0⟩⟩

instance instAdd : Add OneElectronWavefunction :=
  ⟨fun ψ φ ↦ ⟨fun m x t ↦ ψ.lead m x t + φ.lead m x t, fun α t ↦ ψ.dot α t + φ.dot α t⟩⟩

instance instNeg : Neg OneElectronWavefunction :=
  ⟨fun ψ ↦ ⟨fun m x t ↦ -ψ.lead m x t, fun α t ↦ -ψ.dot α t⟩⟩

instance instSub : Sub OneElectronWavefunction :=
  ⟨fun ψ φ ↦ ⟨fun m x t ↦ ψ.lead m x t - φ.lead m x t, fun α t ↦ ψ.dot α t - φ.dot α t⟩⟩

instance instSMulComplex : SMul ℂ OneElectronWavefunction :=
  ⟨fun c ψ ↦ ⟨fun m x t ↦ c * ψ.lead m x t, fun α t ↦ c * ψ.dot α t⟩⟩

@[simp, grind =] theorem zero_lead (m : Fin 2) (x t : ℝ) :
    (0 : OneElectronWavefunction).lead m x t = 0 := rfl
@[simp, grind =] theorem zero_dot (α : Fin 2) (t : ℝ) :
    (0 : OneElectronWavefunction).dot α t = 0 := rfl
@[simp, grind =] theorem add_lead (ψ φ : OneElectronWavefunction) (m : Fin 2) (x t : ℝ) :
    (ψ + φ).lead m x t = ψ.lead m x t + φ.lead m x t := rfl
@[simp, grind =] theorem add_dot (ψ φ : OneElectronWavefunction) (α : Fin 2) (t : ℝ) :
    (ψ + φ).dot α t = ψ.dot α t + φ.dot α t := rfl
@[simp, grind =] theorem neg_lead (ψ : OneElectronWavefunction) (m : Fin 2) (x t : ℝ) :
    (-ψ).lead m x t = -ψ.lead m x t := rfl
@[simp, grind =] theorem neg_dot (ψ : OneElectronWavefunction) (α : Fin 2) (t : ℝ) :
    (-ψ).dot α t = -ψ.dot α t := rfl
@[simp, grind =] theorem sub_lead (ψ φ : OneElectronWavefunction) (m : Fin 2) (x t : ℝ) :
    (ψ - φ).lead m x t = ψ.lead m x t - φ.lead m x t := rfl
@[simp, grind =] theorem sub_dot (ψ φ : OneElectronWavefunction) (α : Fin 2) (t : ℝ) :
    (ψ - φ).dot α t = ψ.dot α t - φ.dot α t := rfl
@[simp, grind =] theorem smul_lead (c : ℂ) (ψ : OneElectronWavefunction) (m : Fin 2) (x t : ℝ) :
    (c • ψ).lead m x t = c * ψ.lead m x t := rfl
@[simp, grind =] theorem smul_dot (c : ℂ) (ψ : OneElectronWavefunction) (α : Fin 2) (t : ℝ) :
    (c • ψ).dot α t = c * ψ.dot α t := rfl

instance instAddCommGroup : AddCommGroup OneElectronWavefunction where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  add_comm _ _ := by ext <;> simp [add_comm]

instance instModuleComplex : Module ℂ OneElectronWavefunction where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

end OneElectronWavefunction

/-! ### Two-electron wavefunction carrier, vector space, and antisymmetry -/

/-- Fermionic antisymmetry condition for a two-electron wavefunction's lead component
$g_{m_1 m_2}(x_1, x_2, t) = -g_{m_2 m_1}(x_2, x_1, t)$ and double-occupancy component
$f_{\alpha\beta}(t) = -f_{\beta\alpha}(t)$. -/
def IsTwoElectronAntisymmetric
    (g : Fin 2 → Fin 2 → ℝ → ℝ → ℝ → ℂ) (f : Fin 2 → Fin 2 → ℝ → ℂ) : Prop :=
  (∀ m₁ m₂ x₁ x₂ t, g m₁ m₂ x₁ x₂ t = -g m₂ m₁ x₂ x₁ t) ∧
    (∀ α β t, f α β t = -f β α t)

/-- Equivalence unfolding `IsTwoElectronAntisymmetric`. -/
theorem isTwoElectronAntisymmetric_iff
    (g : Fin 2 → Fin 2 → ℝ → ℝ → ℝ → ℂ) (f : Fin 2 → Fin 2 → ℝ → ℂ) :
    IsTwoElectronAntisymmetric g f ↔
      (∀ m₁ m₂ x₁ x₂ t, g m₁ m₂ x₁ x₂ t = -g m₂ m₁ x₂ x₁ t) ∧
        (∀ α β t, f α β t = -f β α t) :=
  Iff.rfl

/-- Antisymmetric lead amplitudes vanish on the diagonal $m_1 = m_2$, $x_1 = x_2$. -/
theorem IsTwoElectronAntisymmetric.lead_diag_eq_zero
    {g : Fin 2 → Fin 2 → ℝ → ℝ → ℝ → ℂ} {f : Fin 2 → Fin 2 → ℝ → ℂ}
    (h : IsTwoElectronAntisymmetric g f) (m : Fin 2) (x t : ℝ) :
    g m m x x t = 0 :=
  CharZero.eq_neg_self_iff.mp (h.1 m m x x t)

/-- Antisymmetric double-occupancy amplitudes vanish on the diagonal $\alpha = \beta$. -/
theorem IsTwoElectronAntisymmetric.doubleOcc_diag_eq_zero
    {g : Fin 2 → Fin 2 → ℝ → ℝ → ℝ → ℂ} {f : Fin 2 → Fin 2 → ℝ → ℂ}
    (h : IsTwoElectronAntisymmetric g f) (α : Fin 2) (t : ℝ) :
    f α α t = 0 :=
  CharZero.eq_neg_self_iff.mp (h.2 α α t)

/-- Two-electron time-dependent wavefunction consisting of two-lead amplitudes
$g_{m_1 m_2}(x_1, x_2, t)$, lead-dot amplitudes $e_{m,\alpha}(x, t)$, and double-occupancy
amplitudes $f_{\alpha\beta}(t)$. -/
@[ext]
structure TwoElectronWavefunction where
  /-- Two-lead amplitude $g_{m_1 m_2}(x_1, x_2, t)$ for leads `m₁, m₂` at positions
  `x₁, x₂` and time `t`. -/
  lead : Fin 2 → Fin 2 → ℝ → ℝ → ℝ → ℂ
  /-- Mixed lead-dot amplitude $e_{m,\alpha}(x, t)$ with one electron on lead `m` at `x`
  and one electron on dot `α` at time `t`. -/
  leadDot : Fin 2 → Fin 2 → ℝ → ℝ → ℂ
  /-- Double-occupancy dot amplitude $f_{\alpha\beta}(t)$ on dots `α, β` at time `t`. -/
  doubleOcc : Fin 2 → Fin 2 → ℝ → ℂ

namespace TwoElectronWavefunction

instance instZero : Zero TwoElectronWavefunction :=
  ⟨⟨0, 0, 0⟩⟩

instance instAdd : Add TwoElectronWavefunction :=
  ⟨fun ψ φ ↦
    ⟨fun m₁ m₂ x₁ x₂ t ↦ ψ.lead m₁ m₂ x₁ x₂ t + φ.lead m₁ m₂ x₁ x₂ t,
      fun m α x t ↦ ψ.leadDot m α x t + φ.leadDot m α x t,
      fun α β t ↦ ψ.doubleOcc α β t + φ.doubleOcc α β t⟩⟩

instance instNeg : Neg TwoElectronWavefunction :=
  ⟨fun ψ ↦
    ⟨fun m₁ m₂ x₁ x₂ t ↦ -ψ.lead m₁ m₂ x₁ x₂ t,
      fun m α x t ↦ -ψ.leadDot m α x t,
      fun α β t ↦ -ψ.doubleOcc α β t⟩⟩

instance instSub : Sub TwoElectronWavefunction :=
  ⟨fun ψ φ ↦
    ⟨fun m₁ m₂ x₁ x₂ t ↦ ψ.lead m₁ m₂ x₁ x₂ t - φ.lead m₁ m₂ x₁ x₂ t,
      fun m α x t ↦ ψ.leadDot m α x t - φ.leadDot m α x t,
      fun α β t ↦ ψ.doubleOcc α β t - φ.doubleOcc α β t⟩⟩

instance instSMulComplex : SMul ℂ TwoElectronWavefunction :=
  ⟨fun c ψ ↦
    ⟨fun m₁ m₂ x₁ x₂ t ↦ c * ψ.lead m₁ m₂ x₁ x₂ t,
      fun m α x t ↦ c * ψ.leadDot m α x t,
      fun α β t ↦ c * ψ.doubleOcc α β t⟩⟩

@[simp, grind =] theorem zero_lead (m₁ m₂ : Fin 2) (x₁ x₂ t : ℝ) :
    (0 : TwoElectronWavefunction).lead m₁ m₂ x₁ x₂ t = 0 := rfl
@[simp, grind =] theorem zero_leadDot (m α : Fin 2) (x t : ℝ) :
    (0 : TwoElectronWavefunction).leadDot m α x t = 0 := rfl
@[simp, grind =] theorem zero_doubleOcc (α β : Fin 2) (t : ℝ) :
    (0 : TwoElectronWavefunction).doubleOcc α β t = 0 := rfl
@[simp, grind =] theorem add_lead (ψ φ : TwoElectronWavefunction)
    (m₁ m₂ : Fin 2) (x₁ x₂ t : ℝ) :
    (ψ + φ).lead m₁ m₂ x₁ x₂ t = ψ.lead m₁ m₂ x₁ x₂ t + φ.lead m₁ m₂ x₁ x₂ t := rfl
@[simp, grind =] theorem add_leadDot (ψ φ : TwoElectronWavefunction) (m α : Fin 2) (x t : ℝ) :
    (ψ + φ).leadDot m α x t = ψ.leadDot m α x t + φ.leadDot m α x t := rfl
@[simp, grind =] theorem add_doubleOcc (ψ φ : TwoElectronWavefunction) (α β : Fin 2) (t : ℝ) :
    (ψ + φ).doubleOcc α β t = ψ.doubleOcc α β t + φ.doubleOcc α β t := rfl
@[simp, grind =] theorem neg_lead (ψ : TwoElectronWavefunction) (m₁ m₂ : Fin 2) (x₁ x₂ t : ℝ) :
    (-ψ).lead m₁ m₂ x₁ x₂ t = -ψ.lead m₁ m₂ x₁ x₂ t := rfl
@[simp, grind =] theorem neg_leadDot (ψ : TwoElectronWavefunction) (m α : Fin 2) (x t : ℝ) :
    (-ψ).leadDot m α x t = -ψ.leadDot m α x t := rfl
@[simp, grind =] theorem neg_doubleOcc (ψ : TwoElectronWavefunction) (α β : Fin 2) (t : ℝ) :
    (-ψ).doubleOcc α β t = -ψ.doubleOcc α β t := rfl
@[simp, grind =] theorem sub_lead (ψ φ : TwoElectronWavefunction)
    (m₁ m₂ : Fin 2) (x₁ x₂ t : ℝ) :
    (ψ - φ).lead m₁ m₂ x₁ x₂ t = ψ.lead m₁ m₂ x₁ x₂ t - φ.lead m₁ m₂ x₁ x₂ t := rfl
@[simp, grind =] theorem sub_leadDot (ψ φ : TwoElectronWavefunction) (m α : Fin 2) (x t : ℝ) :
    (ψ - φ).leadDot m α x t = ψ.leadDot m α x t - φ.leadDot m α x t := rfl
@[simp, grind =] theorem sub_doubleOcc (ψ φ : TwoElectronWavefunction) (α β : Fin 2) (t : ℝ) :
    (ψ - φ).doubleOcc α β t = ψ.doubleOcc α β t - φ.doubleOcc α β t := rfl
@[simp, grind =] theorem smul_lead (c : ℂ) (ψ : TwoElectronWavefunction)
    (m₁ m₂ : Fin 2) (x₁ x₂ t : ℝ) :
    (c • ψ).lead m₁ m₂ x₁ x₂ t = c * ψ.lead m₁ m₂ x₁ x₂ t := rfl
@[simp, grind =] theorem smul_leadDot (c : ℂ) (ψ : TwoElectronWavefunction)
    (m α : Fin 2) (x t : ℝ) :
    (c • ψ).leadDot m α x t = c * ψ.leadDot m α x t := rfl
@[simp, grind =] theorem smul_doubleOcc (c : ℂ) (ψ : TwoElectronWavefunction)
    (α β : Fin 2) (t : ℝ) :
    (c • ψ).doubleOcc α β t = c * ψ.doubleOcc α β t := rfl

instance instAddCommGroup : AddCommGroup TwoElectronWavefunction where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  add_comm _ _ := by ext <;> simp [add_comm]

instance instModuleComplex : Module ℂ TwoElectronWavefunction where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

/-- Fermionic antisymmetry predicate for a `TwoElectronWavefunction`. -/
def IsAntisymmetric (ψ : TwoElectronWavefunction) : Prop :=
  IsTwoElectronAntisymmetric ψ.lead ψ.doubleOcc

/-- Equivalence unfolding `TwoElectronWavefunction.IsAntisymmetric`. -/
theorem isAntisymmetric_iff (ψ : TwoElectronWavefunction) :
    ψ.IsAntisymmetric ↔
      (∀ m₁ m₂ x₁ x₂ t, ψ.lead m₁ m₂ x₁ x₂ t = -ψ.lead m₂ m₁ x₂ x₁ t) ∧
        (∀ α β t, ψ.doubleOcc α β t = -ψ.doubleOcc β α t) :=
  Iff.rfl

theorem zero_isAntisymmetric : (0 : TwoElectronWavefunction).IsAntisymmetric := by
  refine ⟨fun _ _ _ _ _ ↦ ?_, fun _ _ _ ↦ ?_⟩ <;> simp

theorem add_isAntisymmetric {ψ φ : TwoElectronWavefunction}
    (hψ : ψ.IsAntisymmetric) (hφ : φ.IsAntisymmetric) :
    (ψ + φ).IsAntisymmetric := by
  refine ⟨fun m₁ m₂ x₁ x₂ t ↦ ?_, fun α β t ↦ ?_⟩
  · simp [hψ.1 m₁ m₂ x₁ x₂ t, hφ.1 m₁ m₂ x₁ x₂ t, add_comm]
  · simp [hψ.2 α β t, hφ.2 α β t, add_comm]

theorem neg_isAntisymmetric {ψ : TwoElectronWavefunction} (hψ : ψ.IsAntisymmetric) :
    (-ψ).IsAntisymmetric := by
  refine ⟨fun m₁ m₂ x₁ x₂ t ↦ ?_, fun α β t ↦ ?_⟩
  · simp [hψ.1 m₁ m₂ x₁ x₂ t]
  · simp [hψ.2 α β t]

theorem smul_isAntisymmetric (c : ℂ) {ψ : TwoElectronWavefunction} (hψ : ψ.IsAntisymmetric) :
    (c • ψ).IsAntisymmetric := by
  refine ⟨fun m₁ m₂ x₁ x₂ t ↦ ?_, fun α β t ↦ ?_⟩
  · simp [hψ.1 m₁ m₂ x₁ x₂ t]
  · simp [hψ.2 α β t]

/-- Fermionic antisymmetrization projector on `TwoElectronWavefunction`, skew-symmetrizing
the two-lead component $g_{m_1 m_2}(x_1, x_2, t)$ and double-occupancy component
$f_{\alpha\beta}(t)$ while preserving the lead-dot component $e_{m,\alpha}(x, t)$. -/
noncomputable def antisymmetrize (ψ : TwoElectronWavefunction) : TwoElectronWavefunction where
  lead m₁ m₂ x₁ x₂ t := (ψ.lead m₁ m₂ x₁ x₂ t - ψ.lead m₂ m₁ x₂ x₁ t) / 2
  leadDot := ψ.leadDot
  doubleOcc α β t := (ψ.doubleOcc α β t - ψ.doubleOcc β α t) / 2

@[simp, grind =] theorem antisymmetrize_lead (ψ : TwoElectronWavefunction)
    (m₁ m₂ : Fin 2) (x₁ x₂ t : ℝ) :
    ψ.antisymmetrize.lead m₁ m₂ x₁ x₂ t =
      (ψ.lead m₁ m₂ x₁ x₂ t - ψ.lead m₂ m₁ x₂ x₁ t) / 2 := rfl

@[simp, grind =] theorem antisymmetrize_leadDot (ψ : TwoElectronWavefunction)
    (m α : Fin 2) (x t : ℝ) :
    ψ.antisymmetrize.leadDot m α x t = ψ.leadDot m α x t := rfl

@[simp, grind =] theorem antisymmetrize_doubleOcc (ψ : TwoElectronWavefunction)
    (α β : Fin 2) (t : ℝ) :
    ψ.antisymmetrize.doubleOcc α β t =
      (ψ.doubleOcc α β t - ψ.doubleOcc β α t) / 2 := rfl

/-- The antisymmetrization of any `TwoElectronWavefunction` satisfies fermionic antisymmetry. -/
theorem antisymmetrize_isAntisymmetric (ψ : TwoElectronWavefunction) :
    ψ.antisymmetrize.IsAntisymmetric := by
  refine ⟨fun m₁ m₂ x₁ x₂ t ↦ ?_, fun α β t ↦ ?_⟩ <;>
    · simp only [antisymmetrize_lead, antisymmetrize_doubleOcc]
      ring

/-- Antisymmetrizing an already antisymmetric `TwoElectronWavefunction` returns it unchanged. -/
theorem antisymmetrize_eq_self_of_isAntisymmetric {ψ : TwoElectronWavefunction}
    (hψ : ψ.IsAntisymmetric) :
    ψ.antisymmetrize = ψ := by
  ext m₁ m₂ x₁ x₂ t
  · simp only [antisymmetrize_lead, hψ.1 m₂ m₁ x₂ x₁ t]
    ring
  · rfl
  · simp only [antisymmetrize_doubleOcc, hψ.2 m₂ m₁ x₁]
    ring

@[simp] theorem antisymmetrize_idem (ψ : TwoElectronWavefunction) :
    ψ.antisymmetrize.antisymmetrize = ψ.antisymmetrize :=
  antisymmetrize_eq_self_of_isAntisymmetric ψ.antisymmetrize_isAntisymmetric

end TwoElectronWavefunction

/-! ### Existence probabilities, survival probabilities, and normalizability -/

/-- Existence probability density $P^{(1)}_m(x, t) = |g_m(x, t)|^2$ of finding the electron on
lead `m` at position `x` and time `t` for a one-electron wavefunction. -/
def leadExistenceProb (ψ : OneElectronWavefunction) (m : Fin 2) (x t : ℝ) : ℝ :=
  Complex.normSq (ψ.lead m x t)

/-- Defining formula for `leadExistenceProb`. -/
theorem leadExistenceProb_def (ψ : OneElectronWavefunction) (m : Fin 2) (x t : ℝ) :
    leadExistenceProb ψ m x t = Complex.normSq (ψ.lead m x t) := rfl

theorem leadExistenceProb_nonneg (ψ : OneElectronWavefunction) (m : Fin 2) (x t : ℝ) :
    0 ≤ leadExistenceProb ψ m x t :=
  Complex.normSq_nonneg _

@[simp] theorem leadExistenceProb_zero (m : Fin 2) (x t : ℝ) :
    leadExistenceProb 0 m x t = 0 := by simp [leadExistenceProb_def]

@[simp] theorem leadExistenceProb_neg (ψ : OneElectronWavefunction) (m : Fin 2) (x t : ℝ) :
    leadExistenceProb (-ψ) m x t = leadExistenceProb ψ m x t := by simp [leadExistenceProb_def]

@[simp] theorem leadExistenceProb_smul (c : ℂ) (ψ : OneElectronWavefunction) (m : Fin 2) (x t : ℝ) :
    leadExistenceProb (c • ψ) m x t = Complex.normSq c * leadExistenceProb ψ m x t := by
  simp [leadExistenceProb_def]

/-- Existence probability density $P^{(2)}_{m\mathrm{d}}(x, t) = \sum_\alpha |e_{m,\alpha}(x, t)|^2$
of finding one electron on lead `m` at position `x` and the other electron on either quantum dot
at time `t` for a two-electron wavefunction. -/
def leadDotExistenceProb (ψ : TwoElectronWavefunction) (m : Fin 2) (x t : ℝ) : ℝ :=
  ∑ α : Fin 2, Complex.normSq (ψ.leadDot m α x t)

/-- Defining formula for `leadDotExistenceProb`. -/
theorem leadDotExistenceProb_def (ψ : TwoElectronWavefunction) (m : Fin 2) (x t : ℝ) :
    leadDotExistenceProb ψ m x t = ∑ α : Fin 2, Complex.normSq (ψ.leadDot m α x t) := rfl

theorem leadDotExistenceProb_nonneg (ψ : TwoElectronWavefunction) (m : Fin 2) (x t : ℝ) :
    0 ≤ leadDotExistenceProb ψ m x t :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

@[simp] theorem leadDotExistenceProb_zero (m : Fin 2) (x t : ℝ) :
    leadDotExistenceProb 0 m x t = 0 := by simp [leadDotExistenceProb_def]

@[simp] theorem leadDotExistenceProb_neg (ψ : TwoElectronWavefunction) (m : Fin 2) (x t : ℝ) :
    leadDotExistenceProb (-ψ) m x t = leadDotExistenceProb ψ m x t := by
  simp [leadDotExistenceProb_def]

@[simp] theorem leadDotExistenceProb_smul (c : ℂ) (ψ : TwoElectronWavefunction)
    (m : Fin 2) (x t : ℝ) :
    leadDotExistenceProb (c • ψ) m x t = Complex.normSq c * leadDotExistenceProb ψ m x t := by
  simp [leadDotExistenceProb_def]; ring

@[simp] theorem leadDotExistenceProb_antisymmetrize (ψ : TwoElectronWavefunction)
    (m : Fin 2) (x t : ℝ) :
    leadDotExistenceProb ψ.antisymmetrize m x t = leadDotExistenceProb ψ m x t := rfl

/-- One-electron survival probability $Q^{(1)}(t) = \sum_\alpha |e_\alpha(t)|^2$ on the double
quantum dot at time `t`. -/
def oneElectronSurvivalProb (ψ : OneElectronWavefunction) (t : ℝ) : ℝ :=
  ∑ α : Fin 2, Complex.normSq (ψ.dot α t)

/-- Defining formula for `oneElectronSurvivalProb`. -/
theorem oneElectronSurvivalProb_def (ψ : OneElectronWavefunction) (t : ℝ) :
    oneElectronSurvivalProb ψ t = ∑ α : Fin 2, Complex.normSq (ψ.dot α t) := rfl

theorem oneElectronSurvivalProb_nonneg (ψ : OneElectronWavefunction) (t : ℝ) :
    0 ≤ oneElectronSurvivalProb ψ t :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

@[simp] theorem oneElectronSurvivalProb_zero (t : ℝ) :
    oneElectronSurvivalProb 0 t = 0 := by simp [oneElectronSurvivalProb_def]

@[simp] theorem oneElectronSurvivalProb_neg (ψ : OneElectronWavefunction) (t : ℝ) :
    oneElectronSurvivalProb (-ψ) t = oneElectronSurvivalProb ψ t := by
  simp [oneElectronSurvivalProb_def]

@[simp] theorem oneElectronSurvivalProb_smul (c : ℂ) (ψ : OneElectronWavefunction) (t : ℝ) :
    oneElectronSurvivalProb (c • ψ) t = Complex.normSq c * oneElectronSurvivalProb ψ t := by
  simp [oneElectronSurvivalProb_def]; ring

/-- Two-electron double-occupancy survival probability $Q^{(2)}(t) = |f_{12}(t)|^2$ on the double
quantum dot at time `t`. -/
def twoElectronSurvivalProb (ψ : TwoElectronWavefunction) (t : ℝ) : ℝ :=
  Complex.normSq (ψ.doubleOcc 0 1 t)

/-- Defining formula for `twoElectronSurvivalProb`. -/
theorem twoElectronSurvivalProb_def (ψ : TwoElectronWavefunction) (t : ℝ) :
    twoElectronSurvivalProb ψ t = Complex.normSq (ψ.doubleOcc 0 1 t) := rfl

theorem twoElectronSurvivalProb_nonneg (ψ : TwoElectronWavefunction) (t : ℝ) :
    0 ≤ twoElectronSurvivalProb ψ t :=
  Complex.normSq_nonneg _

@[simp] theorem twoElectronSurvivalProb_zero (t : ℝ) :
    twoElectronSurvivalProb 0 t = 0 := by simp [twoElectronSurvivalProb_def]

@[simp] theorem twoElectronSurvivalProb_neg (ψ : TwoElectronWavefunction) (t : ℝ) :
    twoElectronSurvivalProb (-ψ) t = twoElectronSurvivalProb ψ t := by
  simp [twoElectronSurvivalProb_def]

@[simp] theorem twoElectronSurvivalProb_smul (c : ℂ) (ψ : TwoElectronWavefunction) (t : ℝ) :
    twoElectronSurvivalProb (c • ψ) t = Complex.normSq c * twoElectronSurvivalProb ψ t := by
  simp [twoElectronSurvivalProb_def]

/-- For an antisymmetric two-electron wavefunction, the full double-occupancy sum
$\sum_{\alpha,\beta} |f_{\alpha\beta}(t)|^2$ equals $2 Q^{(2)}(t)$. -/
theorem sum_normSq_doubleOcc_eq_two_mul_twoElectronSurvivalProb
    {ψ : TwoElectronWavefunction} (hψ : ψ.IsAntisymmetric) (t : ℝ) :
    (∑ α : Fin 2, ∑ β : Fin 2, Complex.normSq (ψ.doubleOcc α β t)) =
      2 * twoElectronSurvivalProb ψ t := by
  have h00 : ψ.doubleOcc 0 0 t = 0 := hψ.doubleOcc_diag_eq_zero 0 t
  have h11 : ψ.doubleOcc 1 1 t = 0 := hψ.doubleOcc_diag_eq_zero 1 t
  have h10 : ψ.doubleOcc 1 0 t = -ψ.doubleOcc 0 1 t := hψ.2 1 0 t
  simp only [Fin.sum_univ_two, h00, h11, h10, Complex.normSq_zero, Complex.normSq_neg,
    twoElectronSurvivalProb_def]
  ring

/-- $L^2$-normalizability predicate at time `t` for a one-electron wavefunction, requiring that
$x \mapsto |g_m(x, t)|^2$ is Lebesgue integrable on $\mathbb{R}$ for each lead $m \in \{1, 2\}$. -/
def OneElectronWavefunction.IsNormalizableAt (ψ : OneElectronWavefunction) (t : ℝ) : Prop :=
  ∀ m : Fin 2, MeasureTheory.Integrable (fun x ↦ Complex.normSq (ψ.lead m x t))

/-- Equivalence unfolding `OneElectronWavefunction.IsNormalizableAt`. -/
theorem OneElectronWavefunction.isNormalizableAt_iff
    (ψ : OneElectronWavefunction) (t : ℝ) :
    ψ.IsNormalizableAt t ↔
      ∀ m : Fin 2, MeasureTheory.Integrable (fun x ↦ Complex.normSq (ψ.lead m x t)) :=
  Iff.rfl

theorem OneElectronWavefunction.zero_isNormalizableAt (t : ℝ) :
    (0 : OneElectronWavefunction).IsNormalizableAt t := by
  intro m; simp

theorem OneElectronWavefunction.neg_isNormalizableAt
    {ψ : OneElectronWavefunction} {t : ℝ} (hψ : ψ.IsNormalizableAt t) :
    (-ψ).IsNormalizableAt t := by
  intro m; simpa using hψ m

theorem OneElectronWavefunction.smul_isNormalizableAt
    (c : ℂ) {ψ : OneElectronWavefunction} {t : ℝ} (hψ : ψ.IsNormalizableAt t) :
    (c • ψ).IsNormalizableAt t := by
  intro m; simpa using (hψ m).const_mul (Complex.normSq c)

private lemma normSq_add_le_two_mul (a b : ℂ) :
    Complex.normSq (a + b) ≤ 2 * Complex.normSq a + 2 * Complex.normSq b := by
  have hpar : Complex.normSq (a + b) + Complex.normSq (a - b) =
      2 * Complex.normSq a + 2 * Complex.normSq b := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im]
    ring
  linarith [Complex.normSq_nonneg (a - b)]

/-- Sum of two normalizable one-electron wavefunctions with strongly measurable lead amplitudes
is normalizable. -/
theorem OneElectronWavefunction.add_isNormalizableAt
    {ψ φ : OneElectronWavefunction} {t : ℝ}
    (hψ : ψ.IsNormalizableAt t) (hφ : φ.IsNormalizableAt t)
    (hmψ : ∀ m : Fin 2, MeasureTheory.AEStronglyMeasurable (fun x ↦ ψ.lead m x t))
    (hmφ : ∀ m : Fin 2, MeasureTheory.AEStronglyMeasurable (fun x ↦ φ.lead m x t)) :
    (ψ + φ).IsNormalizableAt t := by
  intro m
  refine ((hψ m).const_mul 2 |>.add ((hφ m).const_mul 2)).mono' ?_ ?_
  · exact Complex.continuous_normSq.comp_aestronglyMeasurable ((hmψ m).add (hmφ m))
  · filter_upwards with x
    rw [Real.norm_of_nonneg (Complex.normSq_nonneg _)]
    exact normSq_add_le_two_mul (ψ.lead m x t) (φ.lead m x t)

/-- Total probability $\sum_{m=1}^2 \int_{\mathbb{R}} |g_m(x, t)|^2\,dx + Q^{(1)}(t)$ of a
one-electron wavefunction at time `t`. -/
noncomputable def OneElectronWavefunction.totalProb
    (ψ : OneElectronWavefunction) (t : ℝ) : ℝ :=
  (∑ m : Fin 2, ∫ x : ℝ, Complex.normSq (ψ.lead m x t)) + oneElectronSurvivalProb ψ t

/-- Defining formula for `OneElectronWavefunction.totalProb`. -/
theorem OneElectronWavefunction.totalProb_def
    (ψ : OneElectronWavefunction) (t : ℝ) :
    ψ.totalProb t =
      (∑ m : Fin 2, ∫ x : ℝ, Complex.normSq (ψ.lead m x t)) + oneElectronSurvivalProb ψ t :=
  rfl

/-- Total probability expressed via `leadExistenceProb` and `oneElectronSurvivalProb`. -/
theorem OneElectronWavefunction.totalProb_eq_leadExistenceProb
    (ψ : OneElectronWavefunction) (t : ℝ) :
    ψ.totalProb t =
      (∑ m : Fin 2, ∫ x : ℝ, leadExistenceProb ψ m x t) + oneElectronSurvivalProb ψ t :=
  rfl

theorem OneElectronWavefunction.totalProb_nonneg
    (ψ : OneElectronWavefunction) (t : ℝ) :
    0 ≤ ψ.totalProb t := by
  rw [OneElectronWavefunction.totalProb_def]
  refine add_nonneg (Finset.sum_nonneg fun m _ ↦ ?_) (oneElectronSurvivalProb_nonneg ψ t)
  exact MeasureTheory.integral_nonneg fun x ↦ Complex.normSq_nonneg _

@[simp] theorem OneElectronWavefunction.totalProb_zero (t : ℝ) :
    (0 : OneElectronWavefunction).totalProb t = 0 := by
  simp [OneElectronWavefunction.totalProb_def]

@[simp] theorem OneElectronWavefunction.totalProb_neg
    (ψ : OneElectronWavefunction) (t : ℝ) :
    (-ψ).totalProb t = ψ.totalProb t := by
  simp [OneElectronWavefunction.totalProb_def]

@[simp] theorem OneElectronWavefunction.totalProb_smul
    (c : ℂ) (ψ : OneElectronWavefunction) (t : ℝ) :
    (c • ψ).totalProb t = Complex.normSq c * ψ.totalProb t := by
  simp only [OneElectronWavefunction.totalProb_def, OneElectronWavefunction.smul_lead,
    Complex.normSq_mul, MeasureTheory.integral_const_mul, ← Finset.mul_sum,
    oneElectronSurvivalProb_smul]
  ring

/-- $L^2$-normalizability predicate at time `t` for a two-electron wavefunction, requiring that
$(x_1, x_2) \mapsto |g_{m_1 m_2}(x_1, x_2, t)|^2$ is Lebesgue integrable on $\mathbb{R}^2$ for all
$m_1, m_2 \in \{1, 2\}$ and $x \mapsto |e_{m,\alpha}(x, t)|^2$ is Lebesgue integrable on
$\mathbb{R}$ for all $m, \alpha \in \{1, 2\}$. -/
def TwoElectronWavefunction.IsNormalizableAt (ψ : TwoElectronWavefunction) (t : ℝ) : Prop :=
  (∀ m₁ m₂ : Fin 2,
      MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ Complex.normSq (ψ.lead m₁ m₂ p.1 p.2 t))) ∧
    (∀ m α : Fin 2,
      MeasureTheory.Integrable (fun x ↦ Complex.normSq (ψ.leadDot m α x t)))

/-- Equivalence unfolding `TwoElectronWavefunction.IsNormalizableAt`. -/
theorem TwoElectronWavefunction.isNormalizableAt_iff
    (ψ : TwoElectronWavefunction) (t : ℝ) :
    ψ.IsNormalizableAt t ↔
      (∀ m₁ m₂ : Fin 2,
          MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ Complex.normSq (ψ.lead m₁ m₂ p.1 p.2 t))) ∧
        (∀ m α : Fin 2,
          MeasureTheory.Integrable (fun x ↦ Complex.normSq (ψ.leadDot m α x t))) :=
  Iff.rfl

theorem TwoElectronWavefunction.zero_isNormalizableAt (t : ℝ) :
    (0 : TwoElectronWavefunction).IsNormalizableAt t := by
  refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;> simp

theorem TwoElectronWavefunction.neg_isNormalizableAt
    {ψ : TwoElectronWavefunction} {t : ℝ} (hψ : ψ.IsNormalizableAt t) :
    (-ψ).IsNormalizableAt t := by
  refine ⟨fun m₁ m₂ ↦ ?_, fun m α ↦ ?_⟩
  · simpa using hψ.1 m₁ m₂
  · simpa using hψ.2 m α

theorem TwoElectronWavefunction.smul_isNormalizableAt
    (c : ℂ) {ψ : TwoElectronWavefunction} {t : ℝ} (hψ : ψ.IsNormalizableAt t) :
    (c • ψ).IsNormalizableAt t := by
  refine ⟨fun m₁ m₂ ↦ ?_, fun m α ↦ ?_⟩
  · simpa using (hψ.1 m₁ m₂).const_mul (Complex.normSq c)
  · simpa using (hψ.2 m α).const_mul (Complex.normSq c)

private lemma normSq_sub_div_two_le (a b : ℂ) :
    Complex.normSq ((a - b) / 2) ≤
      (1 / 2 : ℝ) * Complex.normSq a + (1 / 2 : ℝ) * Complex.normSq b := by
  have h1 : Complex.normSq ((a - b) / 2) = Complex.normSq (a - b) / 4 := by
    rw [div_eq_mul_inv, Complex.normSq_mul, Complex.normSq_inv]
    have h4 : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
    rw [h4, div_eq_mul_inv]
  have h2 : Complex.normSq (a - b) ≤ 2 * Complex.normSq a + 2 * Complex.normSq b := by
    simpa [sub_eq_add_neg] using normSq_add_le_two_mul a (-b)
  linarith

/-- Antisymmetrizing a normalizable two-electron wavefunction with strongly measurable two-lead
amplitudes preserves $L^2$-normalizability. -/
theorem TwoElectronWavefunction.antisymmetrize_isNormalizableAt
    {ψ : TwoElectronWavefunction} {t : ℝ} (hψ : ψ.IsNormalizableAt t)
    (hm : ∀ m₁ m₂ : Fin 2,
      MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ψ.lead m₁ m₂ p.1 p.2 t)) :
    ψ.antisymmetrize.IsNormalizableAt t := by
  refine ⟨fun m₁ m₂ ↦ ?_, fun m α ↦ hψ.2 m α⟩
  have hswap_int : MeasureTheory.Integrable
      (fun p : ℝ × ℝ ↦ Complex.normSq (ψ.lead m₂ m₁ p.2 p.1 t)) :=
    (hψ.1 m₂ m₁).swap
  have hswap_meas : MeasureTheory.AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ ψ.lead m₂ m₁ p.2 p.1 t) :=
    (hm m₂ m₁).comp_measurePreserving
      (MeasureTheory.Measure.measurePreserving_swap
        (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
        (ν := (MeasureTheory.volume : MeasureTheory.Measure ℝ)))
  refine (((hψ.1 m₁ m₂).const_mul (1 / 2 : ℝ)).add
    (hswap_int.const_mul (1 / 2 : ℝ))).mono' ?_ ?_
  · refine Complex.continuous_normSq.comp_aestronglyMeasurable ?_
    simpa [TwoElectronWavefunction.antisymmetrize_lead, div_eq_mul_inv] using
      ((hm m₁ m₂).sub hswap_meas).mul_const ((2 : ℂ)⁻¹)
  · filter_upwards with p
    rw [Real.norm_of_nonneg (Complex.normSq_nonneg _)]
    exact normSq_sub_div_two_le (ψ.lead m₁ m₂ p.1 p.2 t) (ψ.lead m₂ m₁ p.2 p.1 t)

/-! ### Chiral wave calculus, exponential decay, and compact-support integrals -/

/-- Spatial derivative of a chiral wave $y \mapsto \exp(c(y - t))$ at $x$. -/
theorem hasDerivAt_cexp_chiral_x (c : ℂ) (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (c * ((y : ℂ) - t)))
      (c * Complex.exp (c * ((x : ℂ) - t))) x := by
  have hlin : HasDerivAt (fun w : ℂ ↦ c * (w - t)) c x := by
    simpa using ((hasDerivAt_id (x : ℂ)).sub_const (t : ℂ)).const_mul c
  simpa [mul_comm] using hlin.cexp.comp_ofReal

/-- Temporal derivative of a chiral wave $\tau \mapsto \exp(c(x - \tau))$ at $t$. -/
theorem hasDerivAt_cexp_chiral_t (c : ℂ) (x t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (c * ((x : ℂ) - τ)))
      (-c * Complex.exp (c * ((x : ℂ) - t))) t := by
  have hlin : HasDerivAt (fun w : ℂ ↦ c * ((x : ℂ) - w)) (-c) t := by
    simpa using ((hasDerivAt_id (t : ℂ)).const_sub (x : ℂ)).const_mul c
  simpa [mul_comm] using hlin.cexp.comp_ofReal

/-- Characteristic invariance along $x - t$: shifting both position and time by $s$ leaves
$F((x + s) - (t + s))$ independent of $s$, yielding derivative $0$ at $s = 0$. -/
theorem hasDerivAt_chiral_shift_const (F : ℝ → ℂ) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ F ((x + s) - (t + s))) 0 0 := by
  have hconst : (fun s : ℝ ↦ F ((x + s) - (t + s))) = fun _ : ℝ ↦ F (x - t) := by
    ext s
    rw [add_sub_add_right_eq_sub]
  rw [hconst]
  exact hasDerivAt_const 0 (F (x - t))

/-- Exponential decay $\exp(-z t) \to 0$ as $t \to +\infty$ whenever $\mathrm{Re}(z) > 0$. -/
theorem tendsto_cexp_neg_re_mul_atTop {z : ℂ} (hz : 0 < z.re) :
    Filter.Tendsto (fun t : ℝ ↦ Complex.exp (-z * t)) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hmul : Filter.Tendsto (fun t : ℝ ↦ z.re * t) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hz Filter.tendsto_id
  have hneg : Filter.Tendsto (fun t : ℝ ↦ -(z.re * t)) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hmul
  refine (Real.tendsto_exp_atBot.comp hneg).congr fun t ↦ ?_
  simp [Complex.norm_exp]

/-- Polynomial-exponential decay $t \exp(-z t) \to 0$ as $t \to +\infty$ whenever
$\mathrm{Re}(z) > 0$. -/
theorem tendsto_mul_cexp_neg_re_mul_atTop {z : ℂ} (hz : 0 < z.re) :
    Filter.Tendsto (fun t : ℝ ↦ (t : ℂ) * Complex.exp (-z * t)) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hscaled : Filter.Tendsto (fun t : ℝ ↦ (z.re)⁻¹ * ((z.re * t) * Real.exp (-(z.re * t))))
      Filter.atTop (nhds ((z.re)⁻¹ * 0)) := by
    refine Filter.Tendsto.const_mul _ ?_
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simp only [pow_one] at h1
    exact h1.comp (Filter.Tendsto.const_mul_atTop hz Filter.tendsto_id)
  rw [mul_zero] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  have hre : (-z * (t : ℂ)).re = -(z.re * t) := by simp
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, Complex.norm_exp, hre]
  field_simp [hz.ne']

/-- A real-valued function continuous on $[a, b]$ and vanishing outside $(a, b)$ is Lebesgue
integrable on $\mathbb{R}$. -/
theorem integrable_of_eq_zero_outside_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Set.Icc a b)) (hzero : ∀ x, x ∉ Set.Ioo a b → f x = 0) :
    MeasureTheory.Integrable f := by
  have hind : (Set.Icc a b).indicator f = f := by
    ext x
    by_cases hx : x ∈ Set.Icc a b
    · simp [hx]
    · have hx' : x ∉ Set.Ioo a b := fun h ↦ hx (Set.Ioo_subset_Icc_self h)
      simp [hx, hzero x hx']
  rw [← hind]
  exact (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr hc.integrableOn_Icc

/-- For $a \le b$, the Lebesgue integral over $\mathbb{R}$ of a function continuous on $[a, b]$
and vanishing outside $(a, b)$ equals its interval integral $\int_a^b f(x)\,dx$. -/
theorem integral_eq_intervalIntegral_of_eq_zero_outside_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn f (Set.Icc a b))
    (hzero : ∀ x, x ∉ Set.Ioo a b → f x = 0) :
    (∫ x : ℝ, f x) = ∫ x in a..b, f x := by
  have h_on : MeasureTheory.IntegrableOn f (Set.Icc a b) := hc.integrableOn_Icc
  have hind : (Set.Ioc a b).indicator f = f := by
    ext x
    by_cases hx : x ∈ Set.Ioc a b
    · simp [hx]
    · have hx' : x ∉ Set.Ioo a b := fun h ↦ hx (Set.Ioo_subset_Ioc_self h)
      simp [hx, hzero x hx']
  rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_indicator measurableSet_Ioc,
    hind]

/-- A real-valued function continuous on $[a, b]$ truncated by the indicator of $(a, b)$ is
Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_indicator_Ioo_of_continuousOn {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Set.Icc a b)) :
    MeasureTheory.Integrable ((Set.Ioo a b).indicator f) :=
  (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).mpr
    (hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)

/-- For $a \le b$, the Lebesgue integral over $\mathbb{R}$ of a function truncated by the
indicator of $(a, b)$ equals $\int_a^b f(x)\,dx$. -/
theorem integral_indicator_Ioo_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (∫ x : ℝ, (Set.Ioo a b).indicator f x) = ∫ x in a..b, f x := by
  rw [MeasureTheory.integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]

/-! ### Causal exponential wavefunction benchmark -/

/-- Causal one-electron exponential wavepacket supported on $(0, t)$ at positive times $t$,
modeling an outgoing resonant-mode component
$g_m(x, t) = \mathbf{1}_{(0, t)}(x)\, \e^{\lambda(x - t)}$ with dot amplitude
$e_\alpha(t) = \e^{-\lambda t}$. -/
noncomputable def causalExponentialOneElectron (lam : ℂ) : OneElectronWavefunction where
  lead _ x t := if x ∈ Set.Ioo 0 t then Complex.exp (lam * ((x : ℂ) - t)) else 0
  dot _ t := Complex.exp (-lam * t)

/-- At every time $t \in \mathbb{R}$, the causal exponential wavepacket
`causalExponentialOneElectron lam` is $L^2$-normalizable. -/
theorem causalExponentialOneElectron_isNormalizableAt (lam : ℂ) (t : ℝ) :
    (causalExponentialOneElectron lam).IsNormalizableAt t := by
  intro m
  have hcont : ContinuousOn (fun x : ℝ ↦ Complex.normSq (Complex.exp (lam * ((x : ℂ) - t))))
      (Set.Icc 0 t) := by
    refine Continuous.continuousOn ?_
    exact Complex.continuous_normSq.comp
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.sub continuous_const)))
  have heq : (fun x : ℝ ↦ Complex.normSq ((causalExponentialOneElectron lam).lead m x t)) =
      (Set.Ioo 0 t).indicator
        (fun x : ℝ ↦ Complex.normSq (Complex.exp (lam * ((x : ℂ) - t)))) := by
    ext x
    dsimp [causalExponentialOneElectron]
    split_ifs with hx
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Complex.normSq_zero]
  rw [heq]
  exact integrable_indicator_Ioo_of_continuousOn hcont

end Papers.arxiv_2403_10251
