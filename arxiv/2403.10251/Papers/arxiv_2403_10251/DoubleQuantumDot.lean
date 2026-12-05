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

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Topology.Algebra.Order.Field

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Open Double Quantum-Dot System and Step Functions

This module formalizes the foundational mathematical objects and algebraic/analytic parameter
identities for the open double quantum-dot (DQD) system with interdot Coulomb interaction studied by
Nishino and Hatano (`arXiv:2403.10251v1`).

## Main declarations

- `heavisideHalf`, `heavisideZero`: the symmetric step function $\theta(t)$ (with $\theta(0) = 1/2$)
  and right-continuous step function $\tilde{\theta}(t)$ (with $\tilde{\theta}(0) = 0$), with
  algebraic identities, local constancy on open intervals, and one-sided limits at the origin.
- `BranchSign`, `otherDot`, `dotSign`, `sum_fin2`, `sum_perm_fin2`: two-state branch signs
  $s \in \{+, -\}$, complementary dot index $\overline{\alpha} = 1 - \alpha$ on `Fin 2`, sign factor
  $(-1)^\alpha$, and signed sums over `Equiv.Perm (Fin 2)`.
- `DoubleQuantumDot`: open double quantum-dot system parameters $(v_{m\alpha}, v',
  \epsilon_{\mathrm{d}\alpha}, U')$, configuration predicates (`IsParallel`, `IsSerial`,
  `IsTShaped`), lead self-energy widths $\Gamma_{\alpha\beta}$, averaged and difference parameters
  ($\overline{\epsilon}_{\mathrm{d}}$, $\overline{\Gamma}$, $\Delta\epsilon_{\mathrm{d}\alpha}$,
  $\Delta\Gamma_\alpha$), branch-cut parameter $\eta = \sqrt{\eta^2}$, characteristic roots
  $\lambda_{\alpha,s}$ and $\lambda_\alpha^0$, one- and two-body resonance energies $E_R^{(1)s}$,
  $E_R^{(1)0}$, $E_R^{(2)}$, and resonant coupling coefficients $y_{m\alpha,s}$ and
  $\tilde{y}_{l\alpha,s}$.
- Algebraic and analytic identities: Hermitian symmetry and positivity of $\Gamma_{\alpha\beta}$,
  index symmetry of $\eta^2$, Vieta and reflection identities for $\lambda_{\alpha,s}$, resonance
  energy decompositions, coupling recursion and sum rules, the fundamental decay-rate bound
  $|\mathrm{Re}(\eta)| / 2 \le \overline{\Gamma}$, and pole nonvanishing for real wavenumbers.
- Concrete configurations: `parallelDQD`, `serialDQD`, `tShapedDQD`, and non-vacuity and
  exceptional-point witnesses.

## Source correspondence

In `t-dep-DQD_20240223_arXiv.tex` (`arXiv:2403.10251v1`):
- Section 2: open DQD parameters, parallel/serial/T-shaped regimes, and
  $\overline{\epsilon}_{\mathrm{d}}$.
- Section 3.1: level widths
  $\Gamma_{\alpha\beta}$, $\Delta\epsilon_{\mathrm{d}\alpha}$, $\Delta\Gamma_\alpha$,
  $\lambda_{\alpha,\pm}$, $\eta$, coupling coefficients $y_{m\alpha,s}$, and step functions
  $\theta(t)$, $\tilde{\theta}(t)$.
- Section 3.2: conjugate couplings
  $\tilde{y}_{l\alpha,s}$ and two-electron permutation sums.
- Section 4 & Appendix A: one- and two-body
  resonance energies $E_R^{(1)\pm}$, $E_R^{(1)0}$, $E_R^{(2)}$, coupling identities, and inverse
  relaxation time $2\overline{\Gamma} - |\mathrm{Re}(\eta)|$.
- Section 5: parallel-coupled DQD specialization and exceptional
  point $\Gamma = |\epsilon|$.

## Formalization Notes

None. Routine formalization conventions (zero-based `Fin 2` indexing for dot and lead indices
$\{1, 2\}$, and explicit $\eta \neq 0$ hypotheses for coupling denominators) are made explicit.
-/

@[expose] public section

namespace Papers.arxiv_2403_10251

/-! ### Step functions -/

/-- Symmetric Heaviside step function $\theta(t)$, taking value $1$ for $t > 0$, $1/2$ at $t = 0$,
and $0$ for $t < 0$. -/
noncomputable def heavisideHalf (t : ℝ) : ℝ :=
  if 0 < t then 1 else if t = 0 then 1 / 2 else 0

/-- Right-continuous Heaviside step function $\tilde{\theta}(t)$, taking value $1$ for $t > 0$ and
$0$ for $t \le 0$. -/
noncomputable def heavisideZero (t : ℝ) : ℝ :=
  if 0 < t then 1 else 0

@[simp]
theorem heavisideHalf_pos {t : ℝ} (ht : 0 < t) : heavisideHalf t = 1 := by
  unfold heavisideHalf
  split_ifs
  rfl

@[simp]
theorem heavisideHalf_zero : heavisideHalf 0 = 1 / 2 := by
  simp [heavisideHalf]

@[simp]
theorem heavisideHalf_neg {t : ℝ} (ht : t < 0) : heavisideHalf t = 0 := by
  unfold heavisideHalf
  split_ifs <;> linarith

theorem heavisideHalf_nonneg (t : ℝ) : 0 ≤ heavisideHalf t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [ht]
  · simp
  · simp [ht]

theorem heavisideHalf_le_one (t : ℝ) : heavisideHalf t ≤ 1 := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [ht]
  · norm_num
  · simp [ht]

@[simp]
theorem heavisideHalf_add_neg (t : ℝ) : heavisideHalf t + heavisideHalf (-t) = 1 := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hnt : 0 < -t := neg_pos.mpr ht
    simp [ht, hnt]
  · simp
    norm_num
  · have hnt : -t < 0 := neg_lt_zero.mpr ht
    simp [ht, hnt]

@[simp]
theorem heavisideZero_pos {t : ℝ} (ht : 0 < t) : heavisideZero t = 1 := by
  unfold heavisideZero
  split_ifs
  rfl

@[simp]
theorem heavisideZero_nonpos {t : ℝ} (ht : t ≤ 0) : heavisideZero t = 0 := by
  unfold heavisideZero
  split_ifs
  · linarith
  · rfl

theorem heavisideZero_zero : heavisideZero 0 = 0 :=
  heavisideZero_nonpos le_rfl

theorem heavisideZero_neg {t : ℝ} (ht : t < 0) : heavisideZero t = 0 :=
  heavisideZero_nonpos (le_of_lt ht)

theorem heavisideZero_nonneg (t : ℝ) : 0 ≤ heavisideZero t := by
  rcases le_or_gt t 0 with ht | ht
  · simp [ht]
  · simp [ht]

theorem heavisideZero_le_one (t : ℝ) : heavisideZero t ≤ 1 := by
  rcases le_or_gt t 0 with ht | ht
  · simp [ht]
  · simp [ht]

@[simp]
theorem heavisideZero_mul_self (t : ℝ) :
    heavisideZero t * heavisideZero t = heavisideZero t := by
  rcases le_or_gt t 0 with ht | ht
  · simp [ht]
  · simp [ht]

@[simp]
theorem heavisideZero_mul_heavisideHalf_self (t : ℝ) :
    heavisideZero t * heavisideHalf t = heavisideZero t := by
  rcases le_or_gt t 0 with ht | ht
  · simp [ht]
  · simp [ht]

@[simp]
theorem heavisideHalf_mul_heavisideZero_self (t : ℝ) :
    heavisideHalf t * heavisideZero t = heavisideZero t := by
  rw [mul_comm, heavisideZero_mul_heavisideHalf_self]

theorem heavisideZero_add_neg_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    heavisideZero t + heavisideZero (-t) = 1 := by
  rcases lt_or_gt_of_ne ht with h | h
  · have hnt : 0 < -t := neg_pos.mpr h
    simp [h.le, hnt]
  · have hnt : -t < 0 := neg_lt_zero.mpr h
    simp [h, hnt.le]

theorem heavisideHalf_eq_heavisideZero_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    heavisideHalf t = heavisideZero t := by
  rcases lt_or_gt_of_ne ht with h | h
  · rw [heavisideHalf_neg h, heavisideZero_neg h]
  · rw [heavisideHalf_pos h, heavisideZero_pos h]

theorem eventuallyEq_heavisideHalf_of_pos {t : ℝ} (ht : 0 < t) :
    heavisideHalf =ᶠ[nhds t] fun _ => 1 :=
  Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun _ hx => heavisideHalf_pos hx

theorem eventuallyEq_heavisideHalf_of_neg {t : ℝ} (ht : t < 0) :
    heavisideHalf =ᶠ[nhds t] fun _ => 0 :=
  Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds ht) fun _ hx => heavisideHalf_neg hx

theorem eventuallyEq_heavisideZero_of_pos {t : ℝ} (ht : 0 < t) :
    heavisideZero =ᶠ[nhds t] fun _ => 1 :=
  Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun _ hx => heavisideZero_pos hx

theorem eventuallyEq_heavisideZero_of_neg {t : ℝ} (ht : t < 0) :
    heavisideZero =ᶠ[nhds t] fun _ => 0 :=
  Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds ht) fun _ hx => heavisideZero_neg hx

theorem continuousAt_heavisideHalf_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    ContinuousAt heavisideHalf t := by
  rcases lt_or_gt_of_ne ht with h | h
  · exact continuousAt_const.congr (eventuallyEq_heavisideHalf_of_neg h).symm
  · exact continuousAt_const.congr (eventuallyEq_heavisideHalf_of_pos h).symm

theorem continuousAt_heavisideZero_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    ContinuousAt heavisideZero t := by
  rcases lt_or_gt_of_ne ht with h | h
  · exact continuousAt_const.congr (eventuallyEq_heavisideZero_of_neg h).symm
  · exact continuousAt_const.congr (eventuallyEq_heavisideZero_of_pos h).symm

theorem tendsto_heavisideHalf_nhdsWithin_Ioi :
    Filter.Tendsto heavisideHalf (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
  tendsto_const_nhds.congr'
    (eventually_nhdsWithin_of_forall fun _ hx => (heavisideHalf_pos hx).symm)

theorem tendsto_heavisideHalf_nhdsWithin_Iio :
    Filter.Tendsto heavisideHalf (nhdsWithin 0 (Set.Iio 0)) (nhds 0) :=
  tendsto_const_nhds.congr'
    (eventually_nhdsWithin_of_forall fun _ hx => (heavisideHalf_neg hx).symm)

theorem tendsto_heavisideZero_nhdsWithin_Ioi :
    Filter.Tendsto heavisideZero (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
  tendsto_const_nhds.congr'
    (eventually_nhdsWithin_of_forall fun _ hx => (heavisideZero_pos hx).symm)

theorem tendsto_heavisideZero_nhdsWithin_Iio :
    Filter.Tendsto heavisideZero (nhdsWithin 0 (Set.Iio 0)) (nhds 0) :=
  tendsto_const_nhds.congr'
    (eventually_nhdsWithin_of_forall fun _ hx => (heavisideZero_neg hx).symm)

/-! ### Two-state index and permutation helpers -/

/-- Branch sign $s \in \{+, -\}$ indexing the two resonance branches $\eta_\pm = \pm\eta$. -/
inductive BranchSign
  | pos
  | neg
  deriving DecidableEq, Repr

instance : Fintype BranchSign where
  elems := {.pos, .neg}
  complete s := by cases s <;> simp

namespace BranchSign

/-- Opposite branch sign $\overline{s}$. -/
def flip : BranchSign → BranchSign
  | .pos => .neg
  | .neg => .pos

/-- Complex sign factor $+1$ for `pos` and $-1$ for `neg`. -/
def signVal : BranchSign → ℂ
  | .pos => 1
  | .neg => -1

@[simp]
theorem flip_pos : flip .pos = .neg := rfl

@[simp]
theorem flip_neg : flip .neg = .pos := rfl

@[simp]
theorem flip_flip (s : BranchSign) : s.flip.flip = s := by
  cases s <;> rfl

@[simp]
theorem signVal_pos : signVal .pos = 1 := rfl

@[simp]
theorem signVal_neg : signVal .neg = -1 := rfl

@[simp]
theorem signVal_flip (s : BranchSign) : s.flip.signVal = -s.signVal := by
  cases s <;> simp

@[simp]
theorem signVal_mul_self (s : BranchSign) : s.signVal * s.signVal = 1 := by
  cases s <;> simp

@[simp]
theorem signVal_sq (s : BranchSign) : s.signVal ^ 2 = 1 := by
  cases s <;> simp

@[simp]
theorem signVal_ne_zero (s : BranchSign) : s.signVal ≠ 0 := by
  cases s <;> simp

end BranchSign

theorem sum_branchSign (f : BranchSign → ℂ) :
    (∑ s : BranchSign, f s) = f .pos + f .neg := by
  rw [show (Finset.univ : Finset BranchSign) = {.pos, .neg} from rfl]
  exact Finset.sum_pair (by decide)

/-- Complementary dot or lead index $\overline{\alpha} = 1 - \alpha$ on `Fin 2`. -/
def otherDot (α : Fin 2) : Fin 2 := 1 - α

@[simp]
theorem otherDot_zero : otherDot 0 = 1 := rfl

@[simp]
theorem otherDot_one : otherDot 1 = 0 := rfl

@[simp]
theorem otherDot_otherDot (α : Fin 2) : otherDot (otherDot α) = α := by
  fin_cases α <;> rfl

theorem otherDot_ne (α : Fin 2) : otherDot α ≠ α := by
  fin_cases α <;> decide

/-- Alternating sign factor $(-1)^\alpha$ for $\alpha \in \mathrm{Fin}\,2$ (with $0 \mapsto -1$ and
$1 \mapsto 1$, matching $(-1)^1 = -1$ and $(-1)^2 = 1$). -/
def dotSign (α : Fin 2) : ℂ :=
  if α = 0 then -1 else 1

@[simp]
theorem dotSign_zero : dotSign 0 = -1 := rfl

@[simp]
theorem dotSign_one : dotSign 1 = 1 := rfl

@[simp]
theorem dotSign_otherDot (α : Fin 2) : dotSign (otherDot α) = -dotSign α := by
  fin_cases α <;> simp

@[simp]
theorem dotSign_mul_self (α : Fin 2) : dotSign α * dotSign α = 1 := by
  fin_cases α <;> simp

@[simp]
theorem dotSign_sq (α : Fin 2) : dotSign α ^ 2 = 1 := by
  fin_cases α <;> simp

theorem dotSign_add_otherDot (α : Fin 2) : dotSign α + dotSign (otherDot α) = 0 := by
  fin_cases α <;> simp

theorem sum_fin2 {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) :
    (∑ α : Fin 2, f α) = f 0 + f 1 :=
  Fin.sum_univ_two f

theorem sum_perm_fin2_apply (g : Equiv.Perm (Fin 2) → ℂ) :
    (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) * g P) =
      g 1 - g (Equiv.swap 0 1) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext P
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hne01 : P 1 ≠ P 0 := P.injective.ne (by decide)
    rcases Fin.exists_fin_two.mp ⟨P 0, rfl⟩ with h0 | h0 <;>
      rcases Fin.exists_fin_two.mp ⟨P 1, rfl⟩ with h1 | h1
    · exact absurd (h1.trans h0.symm) hne01
    · left
      exact Equiv.ext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)
    · right
      exact Equiv.ext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)
    · exact absurd (h1.trans h0.symm) hne01
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have := DFunLike.congr_fun h 0
    simp at this
  rw [huniv, Finset.sum_pair hne]
  simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), sub_eq_add_neg]

theorem sum_perm_fin2 (F : Fin 2 → Fin 2 → ℂ) :
    (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) * F (P 0) (P 1)) = F 0 1 - F 1 0 :=
  sum_perm_fin2_apply fun P => F (P 0) (P 1)

/-! ### Open double quantum-dot system and derived quantities -/

/-- Parameters of an open double quantum-dot system coupled to two one-dimensional leads:
lead-dot transfer integrals $v_{m\alpha}$, interdot transfer integral $v'$, on-site dot energies
$\epsilon_{\mathrm{d}\alpha}$, and interdot Coulomb interaction $U'$. -/
@[ext]
structure DoubleQuantumDot where
  /-- Transfer integral $v_{m\alpha}$ between electrical lead $m$ and quantum dot $\alpha$. -/
  v : Fin 2 → Fin 2 → ℂ
  /-- Interdot hopping transfer integral $v'$ between quantum dots $1$ and $2$. -/
  vPrime : ℂ
  /-- On-site single-electron energy level $\epsilon_{\mathrm{d}\alpha}$ on quantum dot $\alpha$. -/
  epsD : Fin 2 → ℝ
  /-- Interdot Coulomb interaction strength $U'$ between electrons occupying both quantum dots. -/
  uPrime : ℝ

namespace DoubleQuantumDot

/-- Parallel-coupled double quantum-dot configuration ($v' = 0$). -/
def IsParallel (dqd : DoubleQuantumDot) : Prop :=
  dqd.vPrime = 0

/-- Serial-coupled double quantum-dot configuration ($v_{01} = v_{10} = 0$). -/
def IsSerial (dqd : DoubleQuantumDot) : Prop :=
  dqd.v 0 1 = 0 ∧ dqd.v 1 0 = 0

/-- T-shaped double quantum-dot configuration ($v_{01} = v_{11} = 0$). -/
def IsTShaped (dqd : DoubleQuantumDot) : Prop :=
  dqd.v 0 1 = 0 ∧ dqd.v 1 1 = 0

/-- Index-dependent interdot hopping $v'_\alpha$, equal to $v'$ for $\alpha = 0$ and $(v')^*$ for
$\alpha = 1$. -/
def vPrimeDot (dqd : DoubleQuantumDot) (α : Fin 2) : ℂ :=
  if α = 0 then dqd.vPrime else star dqd.vPrime

@[simp]
theorem vPrimeDot_zero (dqd : DoubleQuantumDot) : dqd.vPrimeDot 0 = dqd.vPrime := rfl

@[simp]
theorem vPrimeDot_one (dqd : DoubleQuantumDot) : dqd.vPrimeDot 1 = star dqd.vPrime := rfl

@[simp]
theorem vPrimeDot_otherDot (dqd : DoubleQuantumDot) (α : Fin 2) :
    dqd.vPrimeDot (otherDot α) = star (dqd.vPrimeDot α) := by
  fin_cases α <;> simp

/-- Lead-induced level-width matrix element $\Gamma_{\alpha\beta} = \frac{1}{2} \sum_m
v_{m\alpha}^* v_{m\beta}$. -/
noncomputable def gamma (dqd : DoubleQuantumDot) (α β : Fin 2) : ℂ :=
  (1 / 2 : ℂ) * ∑ m : Fin 2, star (dqd.v m α) * dqd.v m β

/-- Average dot energy level $\overline{\epsilon}_{\mathrm{d}} = (\epsilon_{\mathrm{d}0} +
\epsilon_{\mathrm{d}1}) / 2$. -/
noncomputable def epsBar (dqd : DoubleQuantumDot) : ℝ :=
  (dqd.epsD 0 + dqd.epsD 1) / 2

/-- Average level width $\overline{\Gamma} = (\Gamma_{00} + \Gamma_{11}) / 2$. -/
noncomputable def gammaBar (dqd : DoubleQuantumDot) : ℝ :=
  ((dqd.gamma 0 0 + dqd.gamma 1 1).re) / 2

/-- Dot energy detuning $\Delta\epsilon_{\mathrm{d}\alpha} = \epsilon_{\mathrm{d}\alpha} -
\epsilon_{\mathrm{d}\overline{\alpha}}$. -/
def deltaEps (dqd : DoubleQuantumDot) (α : Fin 2) : ℝ :=
  dqd.epsD α - dqd.epsD (otherDot α)

/-- Level-width difference $\Delta\Gamma_\alpha = \Gamma_{\alpha\alpha} -
\Gamma_{\overline{\alpha}\overline{\alpha}}$. -/
noncomputable def deltaGamma (dqd : DoubleQuantumDot) (α : Fin 2) : ℝ :=
  (dqd.gamma α α - dqd.gamma (otherDot α) (otherDot α)).re

/-- Discriminant $\eta^2 = (\mathrm{i}\Delta\epsilon_{\mathrm{d}0} + \Delta\Gamma_0)^2 -
4(v' - \mathrm{i}\Gamma_{01})((v')^* - \mathrm{i}\Gamma_{10})$ of the effective one-body
Hamiltonian. -/
noncomputable def etaSq (dqd : DoubleQuantumDot) : ℂ :=
  (Complex.I * dqd.deltaEps 0 + dqd.deltaGamma 0) ^ 2 -
    4 * (dqd.vPrime - Complex.I * dqd.gamma 0 1) *
      (star dqd.vPrime - Complex.I * dqd.gamma 1 0)

/-- Principal square root $\eta = \sqrt{\eta^2}$. -/
noncomputable def eta (dqd : DoubleQuantumDot) : ℂ :=
  Complex.sqrt dqd.etaSq

/-- Signed branch parameter $\eta_s = \pm \eta$. -/
noncomputable def etaSigned (dqd : DoubleQuantumDot) (s : BranchSign) : ℂ :=
  s.signVal * dqd.eta

/-- Characteristic root $\lambda_{\alpha, s} = \frac{1}{2}(\mathrm{i}
\Delta\epsilon_{\mathrm{d}\alpha} + \Delta\Gamma_\alpha + \eta_s)$. -/
noncomputable def lambda (dqd : DoubleQuantumDot) (α : Fin 2) (s : BranchSign) : ℂ :=
  (1 / 2 : ℂ) * (Complex.I * dqd.deltaEps α + dqd.deltaGamma α + dqd.etaSigned s)

/-- Degenerate characteristic root $\lambda_\alpha^0 = \frac{1}{2}(\mathrm{i}
\Delta\epsilon_{\mathrm{d}\alpha} + \Delta\Gamma_\alpha)$ at an exceptional point $\eta = 0$. -/
noncomputable def lambdaZero (dqd : DoubleQuantumDot) (α : Fin 2) : ℂ :=
  (1 / 2 : ℂ) * (Complex.I * dqd.deltaEps α + dqd.deltaGamma α)

/-- One-body resonance energy $E_R^{(1)s} = \overline{\epsilon}_{\mathrm{d}} - \mathrm{i}
\overline{\Gamma} + \frac{\mathrm{i}}{2} \eta_s$. -/
noncomputable def oneBodyResEnergy (dqd : DoubleQuantumDot) (s : BranchSign) : ℂ :=
  dqd.epsBar - Complex.I * dqd.gammaBar + Complex.I * dqd.etaSigned s / 2

/-- Degenerate one-body resonance energy $E_R^{(1)0} = \overline{\epsilon}_{\mathrm{d}} -
\mathrm{i}\overline{\Gamma}$ at $\eta = 0$. -/
noncomputable def oneBodyResEnergyZero (dqd : DoubleQuantumDot) : ℂ :=
  dqd.epsBar - Complex.I * dqd.gammaBar

/-- Two-body resonance energy $E_R^{(2)} = 2\overline{\epsilon}_{\mathrm{d}} + U' -
2\mathrm{i}\overline{\Gamma}$. -/
noncomputable def twoBodyResEnergy (dqd : DoubleQuantumDot) : ℂ :=
  2 * dqd.epsBar + dqd.uPrime - 2 * Complex.I * dqd.gammaBar

/-- Resonant coupling amplitude $y_{m\alpha,s} = \frac{1}{\eta_s} \bigl(\mathrm{i}
\lambda_{\alpha,\overline{s}} v_{m\overline{\alpha}} + (v'_\alpha - \mathrm{i}
\Gamma_{\alpha\overline{\alpha}}) v_{m\alpha}\bigr)$. -/
noncomputable def couplingY (dqd : DoubleQuantumDot) (m α : Fin 2) (s : BranchSign) : ℂ :=
  (1 / dqd.etaSigned s) *
    (Complex.I * dqd.lambda α s.flip * dqd.v m (otherDot α) +
      (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * dqd.v m α)

/-- Conjugate resonant coupling amplitude $\tilde{y}_{l\alpha,s} = \frac{1}{\eta_s} \bigl(\mathrm{i}
\lambda_{\alpha,\overline{s}} v_{l\alpha}^* - (v'_\alpha - \mathrm{i}
\Gamma_{\alpha\overline{\alpha}}) v_{l\overline{\alpha}}^*\bigr)$. -/
noncomputable def conjCouplingY (dqd : DoubleQuantumDot) (l α : Fin 2) (s : BranchSign) : ℂ :=
  (1 / dqd.etaSigned s) *
    (Complex.I * dqd.lambda α s.flip * star (dqd.v l α) -
      (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * star (dqd.v l (otherDot α)))

/-! ### Algebraic and analytic identities -/

@[simp]
theorem gamma_conj_symm (dqd : DoubleQuantumDot) (α β : Fin 2) :
    star (dqd.gamma α β) = dqd.gamma β α := by
  simp only [gamma, star_mul', star_div₀, star_one, star_ofNat, star_sum, star_star]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_comm]

@[simp]
theorem gamma_diag_im (dqd : DoubleQuantumDot) (α : Fin 2) :
    (dqd.gamma α α).im = 0 := by
  have h := congr_arg Complex.im (dqd.gamma_conj_symm α α)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

theorem gamma_diag_nonneg (dqd : DoubleQuantumDot) (α : Fin 2) :
    0 ≤ (dqd.gamma α α).re := by
  simp only [gamma, sum_fin2, one_div]
  have hmul : ((2 : ℂ)⁻¹ * (star (dqd.v 0 α) * dqd.v 0 α + star (dqd.v 1 α) * dqd.v 1 α)).re =
      2⁻¹ * (‖dqd.v 0 α‖ ^ 2 + ‖dqd.v 1 α‖ ^ 2) := by
    simp [Complex.conj_mul', ← Complex.ofReal_pow]
  rw [hmul]
  positivity

theorem gammaBar_nonneg (dqd : DoubleQuantumDot) : 0 ≤ dqd.gammaBar := by
  simp only [gammaBar, Complex.add_re]
  have h0 := dqd.gamma_diag_nonneg 0
  have h1 := dqd.gamma_diag_nonneg 1
  linarith

theorem gammaBar_eq (dqd : DoubleQuantumDot) :
    (dqd.gammaBar : ℂ) = (dqd.gamma 0 0 + dqd.gamma 1 1) / 2 := by
  apply Complex.ext
  · simp [gammaBar]
  · simp

theorem gammaBar_eq_alpha (dqd : DoubleQuantumDot) (α : Fin 2) :
    (dqd.gammaBar : ℂ) = (dqd.gamma α α + dqd.gamma (otherDot α) (otherDot α)) / 2 := by
  rw [dqd.gammaBar_eq]
  fin_cases α
  · rfl
  · simp [add_comm]

theorem epsBar_eq_alpha (dqd : DoubleQuantumDot) (α : Fin 2) :
    dqd.epsBar = (dqd.epsD α + dqd.epsD (otherDot α)) / 2 := by
  fin_cases α
  · rfl
  · simp [epsBar, add_comm]

@[simp]
theorem deltaEps_otherDot (dqd : DoubleQuantumDot) (α : Fin 2) :
    dqd.deltaEps (otherDot α) = -dqd.deltaEps α := by
  simp [deltaEps, neg_sub]

@[simp]
theorem deltaGamma_otherDot (dqd : DoubleQuantumDot) (α : Fin 2) :
    dqd.deltaGamma (otherDot α) = -dqd.deltaGamma α := by
  simp [deltaGamma, neg_sub]

theorem coe_deltaGamma (dqd : DoubleQuantumDot) (α : Fin 2) :
    (dqd.deltaGamma α : ℂ) = dqd.gamma α α - dqd.gamma (otherDot α) (otherDot α) := by
  apply Complex.ext
  · simp [deltaGamma]
  · simp

theorem etaSq_eq_alpha (dqd : DoubleQuantumDot) (α : Fin 2) :
    dqd.etaSq =
      (Complex.I * dqd.deltaEps α + dqd.deltaGamma α) ^ 2 -
        4 * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          (dqd.vPrimeDot (otherDot α) - Complex.I * dqd.gamma (otherDot α) α) := by
  fin_cases α
  · rfl
  · simp [etaSq, deltaEps, deltaGamma, vPrimeDot]
    ring

@[simp]
theorem eta_sq (dqd : DoubleQuantumDot) : dqd.eta ^ 2 = dqd.etaSq := by
  simp [eta, Complex.sqrt]

@[simp]
theorem etaSigned_pos (dqd : DoubleQuantumDot) : dqd.etaSigned .pos = dqd.eta := by
  simp [etaSigned]

@[simp]
theorem etaSigned_neg (dqd : DoubleQuantumDot) : dqd.etaSigned .neg = -dqd.eta := by
  simp [etaSigned]

@[simp]
theorem etaSigned_flip (dqd : DoubleQuantumDot) (s : BranchSign) :
    dqd.etaSigned s.flip = -dqd.etaSigned s := by
  simp [etaSigned]

@[simp]
theorem etaSigned_sq (dqd : DoubleQuantumDot) (s : BranchSign) :
    dqd.etaSigned s ^ 2 = dqd.etaSq := by
  rw [etaSigned, mul_pow, s.signVal_sq, one_mul, dqd.eta_sq]

theorem etaSigned_ne_zero {dqd : DoubleQuantumDot} (hη : dqd.eta ≠ 0) (s : BranchSign) :
    dqd.etaSigned s ≠ 0 :=
  mul_ne_zero s.signVal_ne_zero hη

theorem lambda_add_flip (dqd : DoubleQuantumDot) (α : Fin 2) (s : BranchSign) :
    dqd.lambda α s + dqd.lambda α s.flip = Complex.I * dqd.deltaEps α + dqd.deltaGamma α := by
  simp only [lambda, etaSigned_flip]
  ring

theorem lambda_sub_flip (dqd : DoubleQuantumDot) (α : Fin 2) (s : BranchSign) :
    dqd.lambda α s - dqd.lambda α s.flip = dqd.etaSigned s := by
  simp only [lambda, etaSigned_flip]
  ring

theorem lambda_mul_flip (dqd : DoubleQuantumDot) (α : Fin 2) (s : BranchSign) :
    dqd.lambda α s * dqd.lambda α s.flip =
      (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
        (dqd.vPrimeDot (otherDot α) - Complex.I * dqd.gamma (otherDot α) α) := by
  have hmul : dqd.lambda α s * dqd.lambda α s.flip =
      (1 / 4 : ℂ) * ((Complex.I * dqd.deltaEps α + dqd.deltaGamma α) ^ 2 - dqd.etaSq) := by
    simp only [lambda, etaSigned_flip]
    calc
      (1 / 2 : ℂ) * (Complex.I * dqd.deltaEps α + dqd.deltaGamma α + dqd.etaSigned s) *
          ((1 / 2 : ℂ) * (Complex.I * dqd.deltaEps α + dqd.deltaGamma α + -dqd.etaSigned s))
        = (1 / 4 : ℂ) *
            ((Complex.I * dqd.deltaEps α + dqd.deltaGamma α) ^ 2 - dqd.etaSigned s ^ 2) := by
          ring
      _ = (1 / 4 : ℂ) * ((Complex.I * dqd.deltaEps α + dqd.deltaGamma α) ^ 2 - dqd.etaSq) := by
          rw [dqd.etaSigned_sq]
  rw [hmul, dqd.etaSq_eq_alpha α]
  ring

theorem lambda_otherDot (dqd : DoubleQuantumDot) (α : Fin 2) (s : BranchSign) :
    dqd.lambda (otherDot α) s = -dqd.lambda α s.flip := by
  simp only [lambda, deltaEps_otherDot, Complex.ofReal_neg, deltaGamma_otherDot, etaSigned_flip]
  ring

theorem lambda_mul_otherDot (dqd : DoubleQuantumDot) (α : Fin 2) (s : BranchSign) :
    dqd.lambda α s * dqd.lambda (otherDot α) s =
      -(dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
        (dqd.vPrimeDot (otherDot α) - Complex.I * dqd.gamma (otherDot α) α) := by
  rw [dqd.lambda_otherDot, mul_neg, dqd.lambda_mul_flip]
  ring

theorem lambda_char_eq (dqd : DoubleQuantumDot) (α : Fin 2) (s : BranchSign) :
    dqd.lambda α s ^ 2 - (Complex.I * dqd.deltaEps α + dqd.deltaGamma α) * dqd.lambda α s +
      (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
        (dqd.vPrimeDot (otherDot α) - Complex.I * dqd.gamma (otherDot α) α) = 0 := by
  rw [← dqd.lambda_add_flip α s, ← dqd.lambda_mul_flip α s]
  ring

theorem lambdaZero_otherDot (dqd : DoubleQuantumDot) (α : Fin 2) :
    dqd.lambdaZero (otherDot α) = -dqd.lambdaZero α := by
  simp only [lambdaZero, deltaEps_otherDot, Complex.ofReal_neg, deltaGamma_otherDot]
  ring

theorem lambdaZero_sq_of_eta_eq_zero (dqd : DoubleQuantumDot) (α : Fin 2)
    (hη : dqd.eta = 0) :
    dqd.lambdaZero α ^ 2 =
      (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
        (dqd.vPrimeDot (otherDot α) - Complex.I * dqd.gamma (otherDot α) α) := by
  have hsq : dqd.etaSq = 0 := by
    rw [← dqd.eta_sq, hη, sq, mul_zero]
  have h := dqd.etaSq_eq_alpha α
  rw [hsq] at h
  have hw : (Complex.I * dqd.deltaEps α + dqd.deltaGamma α) ^ 2 =
      4 * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
        (dqd.vPrimeDot (otherDot α) - Complex.I * dqd.gamma (otherDot α) α) :=
    sub_eq_zero.mp h.symm
  calc
    dqd.lambdaZero α ^ 2
      = (1 / 4 : ℂ) * (Complex.I * dqd.deltaEps α + dqd.deltaGamma α) ^ 2 := by
        simp only [lambdaZero]
        ring
    _ = (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          (dqd.vPrimeDot (otherDot α) - Complex.I * dqd.gamma (otherDot α) α) := by
        rw [hw]
        ring

theorem lambda_eq_lambdaZero_of_eta_eq_zero (dqd : DoubleQuantumDot) (α : Fin 2)
    (s : BranchSign) (hη : dqd.eta = 0) :
    dqd.lambda α s = dqd.lambdaZero α := by
  simp [lambda, lambdaZero, etaSigned, hη]

theorem oneBodyResEnergy_eq_lambda (dqd : DoubleQuantumDot) (α : Fin 2) (s : BranchSign) :
    dqd.oneBodyResEnergy s =
      dqd.epsD α - Complex.I * dqd.gamma α α + Complex.I * dqd.lambda α s := by
  simp only [oneBodyResEnergy, lambda]
  rw [dqd.epsBar_eq_alpha α, dqd.gammaBar_eq_alpha α]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
  rw [show (dqd.deltaEps α : ℂ) = dqd.epsD α - dqd.epsD (otherDot α) by
    simp [deltaEps]]
  rw [dqd.coe_deltaGamma α]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem oneBodyResEnergyZero_eq_lambdaZero (dqd : DoubleQuantumDot) (α : Fin 2) :
    dqd.oneBodyResEnergyZero =
      dqd.epsD α - Complex.I * dqd.gamma α α + Complex.I * dqd.lambdaZero α := by
  simp only [oneBodyResEnergyZero, lambdaZero]
  rw [dqd.epsBar_eq_alpha α, dqd.gammaBar_eq_alpha α]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
  rw [show (dqd.deltaEps α : ℂ) = dqd.epsD α - dqd.epsD (otherDot α) by
    simp [deltaEps]]
  rw [dqd.coe_deltaGamma α]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem twoBodyResEnergy_eq_add (dqd : DoubleQuantumDot) :
    dqd.twoBodyResEnergy =
      dqd.oneBodyResEnergy .pos + dqd.oneBodyResEnergy .neg + dqd.uPrime := by
  simp only [twoBodyResEnergy, oneBodyResEnergy, etaSigned_pos, etaSigned_neg]
  ring

theorem twoBodyResEnergy_eq_add_branch (dqd : DoubleQuantumDot) (s : BranchSign) :
    dqd.twoBodyResEnergy =
      dqd.oneBodyResEnergy s + dqd.oneBodyResEnergy s.flip + dqd.uPrime := by
  simp only [twoBodyResEnergy, oneBodyResEnergy, etaSigned_flip]
  ring

theorem couplingY_relation (dqd : DoubleQuantumDot) (m α : Fin 2) (s : BranchSign)
    (hη : dqd.eta ≠ 0) :
    Complex.I * dqd.lambda α s * dqd.couplingY m α s =
      -(dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
        dqd.couplingY m (otherDot α) s := by
  have hs : dqd.etaSigned s ≠ 0 := dqd.etaSigned_ne_zero hη s
  apply (mul_left_inj' hs).mp
  simp only [couplingY, otherDot_otherDot]
  rw [mul_comm (1 / dqd.etaSigned s) _, ← mul_assoc _ _ (1 / dqd.etaSigned s),
    mul_assoc _ (1 / dqd.etaSigned s) (dqd.etaSigned s), one_div_mul_cancel hs, mul_one,
    mul_comm (1 / dqd.etaSigned s) _, ← mul_assoc _ _ (1 / dqd.etaSigned s),
    mul_assoc _ (1 / dqd.etaSigned s) (dqd.etaSigned s), one_div_mul_cancel hs, mul_one]
  have h1 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h2 := dqd.lambda_mul_flip α s
  have h3 : dqd.lambda (otherDot α) s.flip = -dqd.lambda α s := by
    rw [dqd.lambda_otherDot, BranchSign.flip_flip]
  rw [h3]
  linear_combination (dqd.v m (otherDot α)) * ((dqd.lambda α s * dqd.lambda α s.flip) * h1 - h2)

theorem sum_couplingY (dqd : DoubleQuantumDot) (m α : Fin 2) (hη : dqd.eta ≠ 0) :
    (∑ s : BranchSign, dqd.couplingY m α s) = -Complex.I * dqd.v m (otherDot α) := by
  rw [sum_branchSign]
  simp only [couplingY, etaSigned_pos, etaSigned_neg, BranchSign.flip_pos, BranchSign.flip_neg]
  have hsub : dqd.lambda α .neg - dqd.lambda α .pos = -dqd.eta := by
    have h := dqd.lambda_sub_flip α .pos
    simp only [BranchSign.flip_pos, etaSigned_pos] at h
    linear_combination -h
  have hinv : (1 / dqd.eta) * dqd.eta = 1 := one_div_mul_cancel hη
  linear_combination (Complex.I * dqd.v m (otherDot α) / dqd.eta) * hsub -
    (Complex.I * dqd.v m (otherDot α)) * hinv

theorem conjCouplingY_relation (dqd : DoubleQuantumDot) (l α : Fin 2) (s : BranchSign)
    (hη : dqd.eta ≠ 0) :
    Complex.I * dqd.lambda α s * dqd.conjCouplingY l α s =
      (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
        dqd.conjCouplingY l (otherDot α) s := by
  have hs : dqd.etaSigned s ≠ 0 := dqd.etaSigned_ne_zero hη s
  apply (mul_left_inj' hs).mp
  simp only [conjCouplingY, otherDot_otherDot]
  rw [mul_comm (1 / dqd.etaSigned s) _, ← mul_assoc _ _ (1 / dqd.etaSigned s),
    mul_assoc _ (1 / dqd.etaSigned s) (dqd.etaSigned s), one_div_mul_cancel hs, mul_one,
    mul_comm (1 / dqd.etaSigned s) _, ← mul_assoc _ _ (1 / dqd.etaSigned s),
    mul_assoc _ (1 / dqd.etaSigned s) (dqd.etaSigned s), one_div_mul_cancel hs, mul_one]
  have h1 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h2 := dqd.lambda_mul_flip α s
  have h3 : dqd.lambda (otherDot α) s.flip = -dqd.lambda α s := by
    rw [dqd.lambda_otherDot, BranchSign.flip_flip]
  rw [h3]
  linear_combination (star (dqd.v l α)) * ((dqd.lambda α s * dqd.lambda α s.flip) * h1 - h2)

theorem sum_conjCouplingY (dqd : DoubleQuantumDot) (l α : Fin 2) (hη : dqd.eta ≠ 0) :
    (∑ s : BranchSign, dqd.conjCouplingY l α s) = -Complex.I * star (dqd.v l α) := by
  rw [sum_branchSign]
  simp only [conjCouplingY, etaSigned_pos, etaSigned_neg, BranchSign.flip_pos,
    BranchSign.flip_neg]
  have hsub : dqd.lambda α .neg - dqd.lambda α .pos = -dqd.eta := by
    have h := dqd.lambda_sub_flip α .pos
    simp only [BranchSign.flip_pos, etaSigned_pos] at h
    linear_combination -h
  have hinv : (1 / dqd.eta) * dqd.eta = 1 := one_div_mul_cancel hη
  linear_combination (Complex.I * star (dqd.v l α) / dqd.eta) * hsub -
    (Complex.I * star (dqd.v l α)) * hinv

/-! ### Decay-rate inequality and resonance pole bounds -/

private theorem four_gamma_det_identity (dqd : DoubleQuantumDot) :
    4 * (dqd.gamma 0 0).re * (dqd.gamma 1 1).re - 4 * Complex.normSq (dqd.gamma 0 1) =
      Complex.normSq (dqd.v 0 0 * dqd.v 1 1 - dqd.v 1 0 * dqd.v 0 1) := by
  have hg00 : ((dqd.gamma 0 0).re : ℂ) = dqd.gamma 0 0 := by
    apply Complex.ext <;> simp
  have hg11 : ((dqd.gamma 1 1).re : ℂ) = dqd.gamma 1 1 := by
    apply Complex.ext <;> simp
  have hg10 : star (dqd.gamma 0 1) = dqd.gamma 1 0 := dqd.gamma_conj_symm 0 1
  have hcomplex :
      4 * dqd.gamma 0 0 * dqd.gamma 1 1 - 4 * (dqd.gamma 0 1 * star (dqd.gamma 0 1)) =
        (dqd.v 0 0 * dqd.v 1 1 - dqd.v 1 0 * dqd.v 0 1) *
          star (dqd.v 0 0 * dqd.v 1 1 - dqd.v 1 0 * dqd.v 0 1) := by
    rw [hg10]
    simp only [gamma, sum_fin2, star_sub, star_mul']
    ring
  have hre := congr_arg Complex.re hcomplex
  rw [← hg00, ← hg11] at hre
  simp only [Complex.star_def, Complex.mul_conj] at hre
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.ofReal_re, Complex.ofReal_re] at hre
  exact hre

theorem abs_re_eta_half_le_gammaBar (dqd : DoubleQuantumDot) :
    |dqd.eta.re| / 2 ≤ dqd.gammaBar := by
  set A : ℝ := dqd.deltaGamma 0
  set B : ℝ := dqd.deltaEps 0
  set G : ℝ := 2 * dqd.gammaBar
  have hG_nonneg : 0 ≤ G := by
    have := dqd.gammaBar_nonneg
    linarith
  have hG_eq : G = (dqd.gamma 0 0).re + (dqd.gamma 1 1).re := by
    simp [G, gammaBar]
    ring
  have hA_eq : A = (dqd.gamma 0 0).re - (dqd.gamma 1 1).re := by
    simp [A, deltaGamma]
  set D : ℝ := Complex.normSq (dqd.v 0 0 * dqd.v 1 1 - dqd.v 1 0 * dqd.v 0 1)
  have hD_nonneg : 0 ≤ D := Complex.normSq_nonneg _
  have hG2_sub_A2 : G ^ 2 - A ^ 2 = 4 * Complex.normSq (dqd.gamma 0 1) + D := by
    have hdet := dqd.four_gamma_det_identity
    rw [hG_eq, hA_eq]
    linarith
  have hg10 : dqd.gamma 1 0 = star (dqd.gamma 0 1) := (dqd.gamma_conj_symm 0 1).symm
  set z : ℂ := dqd.vPrime * star (dqd.gamma 0 1)
  have hetaSq_re :
      dqd.etaSq.re = A ^ 2 - B ^ 2 - 4 * Complex.normSq dqd.vPrime +
        4 * Complex.normSq (dqd.gamma 0 1) := by
    rw [etaSq, hg10]
    simp only [A, B, ← Complex.ofReal_ofNat, Complex.sub_re, sq, Complex.mul_re, Complex.add_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    ring
  have hetaSq_im : dqd.etaSq.im = 2 * A * B + 8 * z.re := by
    rw [etaSq, hg10]
    simp only [A, B, z, ← Complex.ofReal_ofNat, Complex.sub_im, sq, Complex.mul_re,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have h_upper : 0 ≤ 2 * G ^ 2 - dqd.etaSq.re := by
    rw [hetaSq_re]
    have hnv : 0 ≤ Complex.normSq dqd.vPrime := Complex.normSq_nonneg _
    nlinarith [sq_nonneg G, sq_nonneg B]
  have hz_normSq : z.re ^ 2 + z.im ^ 2 =
      Complex.normSq dqd.vPrime * Complex.normSq (dqd.gamma 0 1) := by
    have h1 : Complex.normSq z = Complex.normSq dqd.vPrime * Complex.normSq (dqd.gamma 0 1) := by
      dsimp only [z]
      rw [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
    simpa [Complex.normSq_apply, sq] using h1
  have h_cross :
      32 * A * B * z.re =
        16 * Complex.normSq (dqd.gamma 0 1) * B ^ 2 + 16 * Complex.normSq dqd.vPrime * A ^ 2 -
          16 * (B * (dqd.gamma 0 1).re - A * dqd.vPrime.re) ^ 2 -
          16 * (B * (dqd.gamma 0 1).im - A * dqd.vPrime.im) ^ 2 := by
    simp only [z, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  have h_disc : 0 ≤ 4 * G ^ 4 - 4 * G ^ 2 * dqd.etaSq.re - dqd.etaSq.im ^ 2 := by
    have h4g : 4 * Complex.normSq (dqd.gamma 0 1) = G ^ 2 - A ^ 2 - D := by linarith
    have h4g' : Complex.normSq (dqd.gamma 0 1) = (G ^ 2 - A ^ 2 - D) / 4 := by linarith
    have h64z : 64 * z.re ^ 2 =
        16 * Complex.normSq dqd.vPrime * (G ^ 2 - A ^ 2 - D) - 64 * z.im ^ 2 := by
      calc
        64 * z.re ^ 2 = 64 * (z.re ^ 2 + z.im ^ 2) - 64 * z.im ^ 2 := by ring
        _ = 16 * Complex.normSq dqd.vPrime * (4 * Complex.normSq (dqd.gamma 0 1)) -
              64 * z.im ^ 2 := by
            rw [hz_normSq]
            ring
        _ = 16 * Complex.normSq dqd.vPrime * (G ^ 2 - A ^ 2 - D) - 64 * z.im ^ 2 := by
            rw [h4g]
    have hid :
        4 * G ^ 4 - 4 * G ^ 2 * dqd.etaSq.re - dqd.etaSq.im ^ 2 =
          4 * G ^ 2 * D + 4 * B ^ 2 * D + 16 * Complex.normSq dqd.vPrime * D + 64 * z.im ^ 2 +
            16 * (B * (dqd.gamma 0 1).re - A * dqd.vPrime.re) ^ 2 +
            16 * (B * (dqd.gamma 0 1).im - A * dqd.vPrime.im) ^ 2 := by
      rw [hetaSq_re, hetaSq_im]
      calc
        4 * G ^ 4 - 4 * G ^ 2 *
            (A ^ 2 - B ^ 2 - 4 * Complex.normSq dqd.vPrime +
              4 * Complex.normSq (dqd.gamma 0 1)) -
            (2 * A * B + 8 * z.re) ^ 2
          = 4 * G ^ 4 - 4 * G ^ 2 * A ^ 2 + 4 * G ^ 2 * B ^ 2 +
              16 * G ^ 2 * Complex.normSq dqd.vPrime -
              4 * G ^ 2 * (4 * Complex.normSq (dqd.gamma 0 1)) -
              4 * A ^ 2 * B ^ 2 - 32 * A * B * z.re - 64 * z.re ^ 2 := by
            ring
        _ = 4 * G ^ 2 * D + 4 * B ^ 2 * D + 16 * Complex.normSq dqd.vPrime * D + 64 * z.im ^ 2 +
              16 * (B * (dqd.gamma 0 1).re - A * dqd.vPrime.re) ^ 2 +
              16 * (B * (dqd.gamma 0 1).im - A * dqd.vPrime.im) ^ 2 := by
            rw [h_cross, h64z, h4g']
            ring
    rw [hid]
    have hnv : 0 ≤ Complex.normSq dqd.vPrime := Complex.normSq_nonneg _
    positivity
  set x : ℝ := dqd.eta.re
  set y : ℝ := dqd.eta.im
  have hx2_sub_y2 : dqd.etaSq.re = x ^ 2 - y ^ 2 := by
    have h := congr_arg Complex.re dqd.eta_sq
    simpa [x, y, sq] using h.symm
  have h2xy : dqd.etaSq.im = 2 * x * y := by
    have h := congr_arg Complex.im dqd.eta_sq
    rw [sq, Complex.mul_im] at h
    change dqd.etaSq.im = 2 * x * y
    linarith
  have hprod : 0 ≤ 4 * (G ^ 2 - x ^ 2) * (G ^ 2 + y ^ 2) := by
    have hfac : 4 * (G ^ 2 - x ^ 2) * (G ^ 2 + y ^ 2) =
        4 * G ^ 4 - 4 * G ^ 2 * dqd.etaSq.re - dqd.etaSq.im ^ 2 := by
      rw [hx2_sub_y2, h2xy]
      ring
    linarith
  have hx2_le_G2 : x ^ 2 ≤ G ^ 2 := by
    by_cases hgy : G ^ 2 + y ^ 2 = 0
    · have hG0 : G ^ 2 = 0 := by nlinarith [sq_nonneg G, sq_nonneg y]
      have hy0 : y ^ 2 = 0 := by nlinarith [sq_nonneg G, sq_nonneg y]
      rw [hx2_sub_y2] at h_upper
      linarith
    · have hgy_pos : 0 < G ^ 2 + y ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hgy)
      nlinarith
  have habs : |x| ≤ G := abs_le.mpr (abs_le_of_sq_le_sq' hx2_le_G2 hG_nonneg)
  change |x| / 2 ≤ dqd.gammaBar
  linarith

theorem oneBodyResEnergy_im_nonpos (dqd : DoubleQuantumDot) (s : BranchSign) :
    (dqd.oneBodyResEnergy s).im ≤ 0 := by
  have hbound := dqd.abs_re_eta_half_le_gammaBar
  cases s
  · simp only [oneBodyResEnergy, etaSigned_pos]
    have him : (dqd.epsBar - Complex.I * dqd.gammaBar + Complex.I * dqd.eta / 2).im =
        -dqd.gammaBar + dqd.eta.re / 2 := by
      simp [div_eq_mul_inv]
    rw [him]
    linarith [le_abs_self dqd.eta.re]
  · simp only [oneBodyResEnergy, etaSigned_neg]
    have him : (dqd.epsBar - Complex.I * dqd.gammaBar + Complex.I * -dqd.eta / 2).im =
        -dqd.gammaBar - dqd.eta.re / 2 := by
      simp [div_eq_mul_inv]
      ring
    rw [him]
    linarith [neg_le_abs dqd.eta.re]

theorem oneBodyResEnergy_ne_of_lt_gammaBar (dqd : DoubleQuantumDot) (s : BranchSign)
    (k : ℝ) (h : |dqd.eta.re| / 2 < dqd.gammaBar) :
    dqd.oneBodyResEnergy s ≠ (k : ℂ) := by
  intro heq
  have him := congr_arg Complex.im heq
  simp only [Complex.ofReal_im] at him
  cases s
  · have h1 : (dqd.oneBodyResEnergy .pos).im = -dqd.gammaBar + dqd.eta.re / 2 := by
      simp [oneBodyResEnergy, div_eq_mul_inv]
    linarith [le_abs_self dqd.eta.re]
  · have h1 : (dqd.oneBodyResEnergy .neg).im = -dqd.gammaBar - dqd.eta.re / 2 := by
      simp [oneBodyResEnergy, div_eq_mul_inv]
      ring
    linarith [neg_le_abs dqd.eta.re]

theorem oneBodyResEnergy_add_uPrime_ne_of_lt_gammaBar (dqd : DoubleQuantumDot) (s : BranchSign)
    (k : ℝ) (h : |dqd.eta.re| / 2 < dqd.gammaBar) :
    dqd.oneBodyResEnergy s + dqd.uPrime ≠ (k : ℂ) := by
  intro heq
  have h1 : dqd.oneBodyResEnergy s = ((k - dqd.uPrime : ℝ) : ℂ) := by
    push_cast
    linear_combination heq
  exact dqd.oneBodyResEnergy_ne_of_lt_gammaBar s (k - dqd.uPrime) h h1

theorem twoBodyResEnergy_ne_of_pos_gammaBar (dqd : DoubleQuantumDot) (k : ℝ)
    (h : 0 < dqd.gammaBar) :
    dqd.twoBodyResEnergy ≠ (k : ℂ) := by
  intro heq
  have him := congr_arg Complex.im heq
  have h2 : dqd.twoBodyResEnergy.im = -2 * dqd.gammaBar := by
    simp [twoBodyResEnergy]
  simp only [Complex.ofReal_im] at him
  linarith

theorem sub_oneBodyResEnergy_ne_zero_of_lt_gammaBar (dqd : DoubleQuantumDot) (s : BranchSign)
    (k : ℝ) (h : |dqd.eta.re| / 2 < dqd.gammaBar) :
    (k : ℂ) - dqd.oneBodyResEnergy s ≠ 0 :=
  sub_ne_zero.mpr (dqd.oneBodyResEnergy_ne_of_lt_gammaBar s k h).symm

theorem sub_oneBodyResEnergy_add_uPrime_ne_zero_of_lt_gammaBar (dqd : DoubleQuantumDot)
    (s : BranchSign) (k : ℝ) (h : |dqd.eta.re| / 2 < dqd.gammaBar) :
    (k : ℂ) - (dqd.oneBodyResEnergy s + dqd.uPrime) ≠ 0 :=
  sub_ne_zero.mpr (dqd.oneBodyResEnergy_add_uPrime_ne_of_lt_gammaBar s k h).symm

theorem add_sub_twoBodyResEnergy_ne_zero_of_pos_gammaBar (dqd : DoubleQuantumDot)
    (k1 k2 : ℝ) (h : 0 < dqd.gammaBar) :
    (k1 : ℂ) + (k2 : ℂ) - dqd.twoBodyResEnergy ≠ 0 := by
  have h12 : (k1 : ℂ) + (k2 : ℂ) = ((k1 + k2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h12]
  exact sub_ne_zero.mpr (dqd.twoBodyResEnergy_ne_of_pos_gammaBar (k1 + k2) h).symm

end DoubleQuantumDot

/-! ### Concrete intended-domain configurations and non-vacuity witnesses -/

/-- Parallel-coupled double quantum-dot system with symmetric real lead-dot couplings
$v_{m\alpha} = v \in \mathbb{R}$, vanishing interdot hopping $v' = 0$, antisymmetric dot levels
$\epsilon_{\mathrm{d}0} = -\epsilon_{\mathrm{d}1} = \epsilon$, and interaction $U'$. -/
def parallelDQD (v eps uPrime : ℝ) : DoubleQuantumDot where
  v := fun _ _ => (v : ℂ)
  vPrime := 0
  epsD := fun α => if α = 0 then eps else -eps
  uPrime := uPrime

/-- Serial-coupled double quantum-dot system where lead $0$ couples only to dot $0$ ($v_{01} = 0$)
and lead $1$ couples only to dot $1$ ($v_{10} = 0$). -/
def serialDQD (v0 v1 vPrime : ℂ) (eps0 eps1 uPrime : ℝ) : DoubleQuantumDot where
  v := fun m α => if m = α then (if m = 0 then v0 else v1) else 0
  vPrime := vPrime
  epsD := fun α => if α = 0 then eps0 else eps1
  uPrime := uPrime

/-- T-shaped double quantum-dot system where dot $0$ couples to both leads ($v_{00} = v_0$,
$v_{10} = v_1$) while dot $1$ is decoupled from the leads ($v_{01} = v_{11} = 0$). -/
def tShapedDQD (v0 v1 vPrime : ℂ) (eps0 eps1 uPrime : ℝ) : DoubleQuantumDot where
  v := fun m α => if α = 0 then (if m = 0 then v0 else v1) else 0
  vPrime := vPrime
  epsD := fun α => if α = 0 then eps0 else eps1
  uPrime := uPrime

theorem parallelDQD_isParallel (v eps uPrime : ℝ) :
    (parallelDQD v eps uPrime).IsParallel :=
  rfl

theorem parallelDQD_gamma (v eps uPrime : ℝ) (α β : Fin 2) :
    (parallelDQD v eps uPrime).gamma α β = (v ^ 2 : ℂ) := by
  simp only [DoubleQuantumDot.gamma, parallelDQD, sum_fin2, Complex.star_def,
    Complex.conj_ofReal]
  ring

theorem parallelDQD_gammaBar (v eps uPrime : ℝ) :
    (parallelDQD v eps uPrime).gammaBar = v ^ 2 := by
  simp only [DoubleQuantumDot.gammaBar, parallelDQD_gamma]
  norm_cast
  ring

theorem parallelDQD_etaSq (v eps uPrime : ℝ) :
    (parallelDQD v eps uPrime).etaSq = 4 * ((v ^ 4 - eps ^ 2 : ℝ) : ℂ) := by
  simp only [DoubleQuantumDot.etaSq, parallelDQD_gamma]
  have hdEps : (parallelDQD v eps uPrime).deltaEps 0 = 2 * eps := by
    simp [DoubleQuantumDot.deltaEps, parallelDQD]
    ring
  have hdGamma : (parallelDQD v eps uPrime).deltaGamma 0 = 0 := by
    simp [DoubleQuantumDot.deltaGamma, parallelDQD_gamma]
  have hvPrime : (parallelDQD v eps uPrime).vPrime = 0 := rfl
  rw [hdEps, hdGamma, hvPrime]
  push_cast
  ring_nf
  simp [Complex.I_sq]

private theorem complex_sqrt_ofReal_im_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    (Complex.sqrt (r : ℂ)).im = 0 := by
  have hnorm : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr]
  rw [Complex.sqrt_eq_real_add_ite, hnorm]
  simp

theorem parallelDQD_eta_of_le (v eps uPrime : ℝ) (h : |eps| ≤ v ^ 2) :
    (parallelDQD v eps uPrime).eta = (2 * Real.sqrt (v ^ 4 - eps ^ 2) : ℂ) := by
  have hnonneg : 0 ≤ v ^ 4 - eps ^ 2 := by
    have hsq : eps ^ 2 ≤ (v ^ 2) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg eps]) h
    linarith
  rw [DoubleQuantumDot.eta, parallelDQD_etaSq]
  have h4 : (4 * ((v ^ 4 - eps ^ 2 : ℝ) : ℂ)) = ((4 * (v ^ 4 - eps ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h4]
  apply Complex.ext
  · rw [Complex.re_sqrt_ofReal]
    simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [show (4 : ℝ) * (v ^ 4 - eps ^ 2) = 2 ^ 2 * (v ^ 4 - eps ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  · rw [complex_sqrt_ofReal_im_of_nonneg (by positivity)]
    simp [← Complex.ofReal_ofNat]

theorem parallelDQD_eta_eq_zero_iff (v eps uPrime : ℝ) :
    (parallelDQD v eps uPrime).eta = 0 ↔ v ^ 4 = eps ^ 2 := by
  constructor
  · intro h
    have hsq : (parallelDQD v eps uPrime).etaSq = 0 := by
      rw [← DoubleQuantumDot.eta_sq, h, sq, mul_zero]
    rw [parallelDQD_etaSq] at hsq
    have hre := congr_arg Complex.re hsq
    have h4 : (4 * ((v ^ 4 - eps ^ 2 : ℝ) : ℂ)).re = 4 * (v ^ 4 - eps ^ 2) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h4, Complex.zero_re] at hre
    linarith
  · intro h
    rw [DoubleQuantumDot.eta, parallelDQD_etaSq, h, sub_self, Complex.ofReal_zero, mul_zero,
      Complex.sqrt_zero]

theorem parallelDQD_strict_decay (v eps uPrime : ℝ) (hv : v ≠ 0) (heps : eps ≠ 0) :
    |(parallelDQD v eps uPrime).eta.re| / 2 < (parallelDQD v eps uPrime).gammaBar := by
  rw [parallelDQD_gammaBar]
  set x : ℝ := (parallelDQD v eps uPrime).eta.re
  set y : ℝ := (parallelDQD v eps uPrime).eta.im
  have hsq := (parallelDQD v eps uPrime).eta_sq
  rw [parallelDQD_etaSq] at hsq
  have hre4 : (4 * ((v ^ 4 - eps ^ 2 : ℝ) : ℂ)).re = 4 * (v ^ 4 - eps ^ 2) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
  have him4 : (4 * ((v ^ 4 - eps ^ 2 : ℝ) : ℂ)).im = 0 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_im]
  have hx2_sub_y2 : x ^ 2 - y ^ 2 = 4 * (v ^ 4 - eps ^ 2) := by
    have h := congr_arg Complex.re hsq
    rw [hre4] at h
    simpa [x, y, sq] using h
  have h2xy : 2 * x * y = 0 := by
    have h := congr_arg Complex.im hsq
    rw [sq, Complex.mul_im, him4] at h
    change 2 * x * y = 0
    linarith
  have hv2_pos : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have heps2_pos : 0 < eps ^ 2 := sq_pos_of_ne_zero heps
  rcases mul_eq_zero.mp (by linarith : x * y = 0) with hx0 | hy0
  · simp [hx0, hv2_pos]
  · have hx2_lt : x ^ 2 < (2 * v ^ 2) ^ 2 := by
      nlinarith [sq_nonneg y]
    have habs : |x| < 2 * v ^ 2 := abs_lt.mpr (abs_lt_of_sq_lt_sq' hx2_lt (by positivity))
    linarith

theorem serialDQD_isSerial (v0 v1 vPrime : ℂ) (eps0 eps1 uPrime : ℝ) :
    (serialDQD v0 v1 vPrime eps0 eps1 uPrime).IsSerial := by
  simp [DoubleQuantumDot.IsSerial, serialDQD]

theorem serialDQD_gamma_offdiag (v0 v1 vPrime : ℂ) (eps0 eps1 uPrime : ℝ) :
    (serialDQD v0 v1 vPrime eps0 eps1 uPrime).gamma 0 1 = 0 := by
  simp [DoubleQuantumDot.gamma, serialDQD]

theorem tShapedDQD_isTShaped (v0 v1 vPrime : ℂ) (eps0 eps1 uPrime : ℝ) :
    (tShapedDQD v0 v1 vPrime eps0 eps1 uPrime).IsTShaped := by
  simp [DoubleQuantumDot.IsTShaped, tShapedDQD]

theorem tShapedDQD_gamma_one_one (v0 v1 vPrime : ℂ) (eps0 eps1 uPrime : ℝ) :
    (tShapedDQD v0 v1 vPrime eps0 eps1 uPrime).gamma 1 1 = 0 := by
  simp [DoubleQuantumDot.gamma, tShapedDQD]

theorem exists_nondegenerate_parallelDQD :
    ∃ dqd : DoubleQuantumDot, dqd.IsParallel ∧ dqd.eta ≠ 0 ∧ 0 < dqd.gammaBar ∧
      |dqd.eta.re| / 2 < dqd.gammaBar := by
  refine ⟨parallelDQD 1 (1 / 2) 1, parallelDQD_isParallel 1 (1 / 2) 1, ?_, ?_, ?_⟩
  · intro h
    have heq := (parallelDQD_eta_eq_zero_iff 1 (1 / 2) 1).mp h
    norm_num at heq
  · rw [parallelDQD_gammaBar]
    norm_num
  · exact parallelDQD_strict_decay 1 (1 / 2) 1 one_ne_zero (by norm_num)

theorem exists_exceptional_parallelDQD :
    ∃ dqd : DoubleQuantumDot, dqd.IsParallel ∧ dqd.eta = 0 ∧ 0 < dqd.gammaBar := by
  refine ⟨parallelDQD 1 1 0, parallelDQD_isParallel 1 1 0, ?_, ?_⟩
  · exact (parallelDQD_eta_eq_zero_iff 1 1 0).mpr (by norm_num)
  · rw [parallelDQD_gammaBar]
    norm_num

end Papers.arxiv_2403_10251
