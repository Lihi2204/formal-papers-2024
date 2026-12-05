module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Matias Villagra,
   "Accurate and Warm-Startable Linear Cutting-Plane Relaxations for ACOPF", arXiv:2403.08800,
   https://arxiv.org/abs/2403.08800. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ACOPF Polar Formulation, Branch Admittance Physics, and Jabr / i2 Relaxations

This module formalizes the mathematical formulation of the Alternating-Current Optimal Power Flow
(ACOPF) problem, the physical $\pi$-model branch admittance matrix and squared-current expansion,
and the Jabr and $i^{(2)}$ second-order cone relaxations from Section II and Appendix B of
Bienstock and Villagra (`arXiv:2403.08800`).

## Main declarations

- `Papers.arxiv_2403_08800.PiBranch`: physical transmission branch parameters
  $(g, b, g^{\mathrm{sh}}, b^{\mathrm{sh}}, \tau, \sigma)$, complex admittance matrix
  `PiBranch.admittanceMatrix`, Ohm's law current `PiBranch.branchCurrent`, complex power
  `PiBranch.complexPowerFrom` / `PiBranch.complexPowerTo`, linearized power flows
  `PiBranch.flowPFrom`, `PiBranch.flowPTo`, `PiBranch.flowQFrom`, `PiBranch.flowQTo`, and the
  Appendix B linear squared-current expression `PiBranch.i2Expr`.
- `Papers.arxiv_2403_08800.PiBranch.normSq_branchCurrent_eq_i2Expr`: proves that
  $|I_{km}|^2 = \alpha_{km} v_k^{(2)} + \beta_{km} v_m^{(2)} + \gamma_{km} c_{km}
  + \zeta_{km} s_{km}$ for arbitrary polar bus voltages.
- `Papers.arxiv_2403_08800.PiBranch.flow_normSq_sub_mul_i2Expr`: exact algebraic identity
  $P_{km}^2 + Q_{km}^2 - v_k^{(2)} i_{km}^{(2)} = \beta_{km}(c_{km}^2 + s_{km}^2
  - v_k^{(2)} v_m^{(2)})$ linking the Jabr and $i^{(2)}$ rotated-cone expressions.
- `Papers.arxiv_2403_08800.PiBranch.simpleLine_i2Expr`,
  `Papers.arxiv_2403_08800.PiBranch.simpleLine_i2_implies_nonneg_loss`, and
  `Papers.arxiv_2403_08800.PiBranch.simpleLine_i2_upper_bound_surface`: specialization to
  transmission lines without transformers or shunt elements.
- `Papers.arxiv_2403_08800.PowerNetwork`, `Papers.arxiv_2403_08800.PolarPoint`,
  `Papers.arxiv_2403_08800.LiftedPoint`: network formulation, polar ACOPF feasibility
  `PowerNetwork.IsAcopfFeasible`, linearly constrained base relaxation
  `PowerNetwork.IsBaseFeasible`, Jabr SOCP relaxation `PowerNetwork.IsJabrFeasible`, and
  $i^{(2)}$ SOCP relaxation `PowerNetwork.IsI2Feasible`, together with lifting theorems from
  ACOPF to both SOC relaxations and to the base linear model.
- `Papers.arxiv_2403_08800.paper_reactive_flow_violates_fundamental_eq`: counterexample showing
  that the off-diagonal reactive-flow signs printed in equations `(1f)`–`(1g)` and `(4c)`–`(4d)`
  violate the complex power identity $P_{km}^2 + Q_{km}^2 = v_k^{(2)} i_{km}^{(2)}$ and the
  Jabr/$i^{(2)}$ equivalence.

## Source correspondence

Corresponds to `paper_cdc.tex` (`arXiv:2403.08800`):
- Section II.A (`AC:firstformulation`, lines 123–164): polar ACOPF formulation.
- Section II.C.1 (`JABR:flows`, `jabrineq`, lines 200–221): Jabr SOCP relaxation.
- Section II.C.2 (`fundamentalpowereq`, `i2ineq`, lines 222–239): $i^{(2)}$ SOCP relaxation.
- Section III.A.1 (line 295) & Section III.A.3 (`i2simpleline`, `surfacejabrcone`, lines 345–354):
  simple-line $i^{(2)}$ representation and active-power loss implication.
- Appendix B (`appendix:i2def`, `appendix:i2def_eq`, lines 1030–1054): branch $\pi$-model
  admittance matrix and exact coefficients $\alpha_{km}, \beta_{km}, \gamma_{km}, \zeta_{km}$.

## Formalization Notes

Equations `(1f)`–`(1g)` and `(4c)`–`(4d)` in `arXiv:2403.08800` print flipped signs on the
off-diagonal terms of $Q_{km}$ and $Q_{mk}$ relative to $S_{km} = V_k I_{km}^*$; this module uses
the corrected signs derived from $S_{km} = V_k I_{km}^*$ and records a compiling counterexample
(`paper_reactive_flow_violates_fundamental_eq`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_08800

/-! ### Physical $\pi$-Model Branch Admittance and Power Flows -/

/-- Physical electrical parameters of a transmission branch $\{k, m\}$ in the $\pi$-model with
series admittance $y = g + j b$, shunt admittance $y^{\mathrm{sh}} = g^{\mathrm{sh}} + j
b^{\mathrm{sh}}$, transformer tap magnitude $\tau$, and phase-shift angle $\sigma$. -/
@[ext]
structure PiBranch where
  /-- Series conductance $g$. -/
  g : ℝ
  /-- Series susceptance $b$. -/
  b : ℝ
  /-- Shunt conductance $g^{\mathrm{sh}}$. -/
  gSh : ℝ
  /-- Shunt susceptance $b^{\mathrm{sh}}$. -/
  bSh : ℝ
  /-- Transformer tap ratio magnitude $\tau$ (positive on physical lines). -/
  tap : ℝ
  /-- Transformer phase-shift angle $\sigma$. -/
  shift : ℝ

namespace PiBranch

/-- Complex series admittance $y = g + j b$ of a branch. -/
def seriesAdmittance (br : PiBranch) : ℂ := ⟨br.g, br.b⟩

/-- Definitional formula for `PiBranch.seriesAdmittance`. -/
lemma seriesAdmittance_def (br : PiBranch) : br.seriesAdmittance = ⟨br.g, br.b⟩ := by rfl

@[simp] lemma seriesAdmittance_re (br : PiBranch) : br.seriesAdmittance.re = br.g := by rfl
@[simp] lemma seriesAdmittance_im (br : PiBranch) : br.seriesAdmittance.im = br.b := by rfl

/-- Complex shunt admittance $y^{\mathrm{sh}} = g^{\mathrm{sh}} + j b^{\mathrm{sh}}$ of a
branch. -/
def shuntAdmittance (br : PiBranch) : ℂ := ⟨br.gSh, br.bSh⟩

/-- Definitional formula for `PiBranch.shuntAdmittance`. -/
lemma shuntAdmittance_def (br : PiBranch) : br.shuntAdmittance = ⟨br.gSh, br.bSh⟩ := by rfl

@[simp] lemma shuntAdmittance_re (br : PiBranch) : br.shuntAdmittance.re = br.gSh := by rfl
@[simp] lemma shuntAdmittance_im (br : PiBranch) : br.shuntAdmittance.im = br.bSh := by rfl

/-- The $2 \times 2$ complex branch admittance matrix $Y = G + j B$ of a $\pi$-model branch:
$$Y = \begin{pmatrix} (y + y^{\mathrm{sh}}/2)/\tau^2 & -y / (\tau e^{-j\sigma}) \\
-y / (\tau e^{j\sigma}) & y + y^{\mathrm{sh}}/2 \end{pmatrix}.$$ -/
noncomputable def admittanceMatrix (br : PiBranch) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (br.seriesAdmittance + br.shuntAdmittance / 2) / ((br.tap : ℂ) ^ 2)
    | 0, 1 => -br.seriesAdmittance / ((br.tap : ℂ) * Complex.exp (-(br.shift : ℂ) * Complex.I))
    | 1, 0 => -br.seriesAdmittance / ((br.tap : ℂ) * Complex.exp ((br.shift : ℂ) * Complex.I))
    | 1, 1 => br.seriesAdmittance + br.shuntAdmittance / 2

/-- Definitional entrywise formula for `PiBranch.admittanceMatrix`. -/
lemma admittanceMatrix_def (br : PiBranch) :
    br.admittanceMatrix = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => (br.seriesAdmittance + br.shuntAdmittance / 2) / ((br.tap : ℂ) ^ 2)
      | 0, 1 => -br.seriesAdmittance / ((br.tap : ℂ) * Complex.exp (-(br.shift : ℂ) * Complex.I))
      | 1, 0 => -br.seriesAdmittance / ((br.tap : ℂ) * Complex.exp ((br.shift : ℂ) * Complex.I))
      | 1, 1 => br.seriesAdmittance + br.shuntAdmittance / 2 := by rfl

@[simp] lemma admittanceMatrix_zero_zero (br : PiBranch) :
    br.admittanceMatrix 0 0 =
      (br.seriesAdmittance + br.shuntAdmittance / 2) / ((br.tap : ℂ) ^ 2) := by rfl

@[simp] lemma admittanceMatrix_zero_one (br : PiBranch) :
    br.admittanceMatrix 0 1 =
      -br.seriesAdmittance / ((br.tap : ℂ) * Complex.exp (-(br.shift : ℂ) * Complex.I)) := by rfl

@[simp] lemma admittanceMatrix_one_zero (br : PiBranch) :
    br.admittanceMatrix 1 0 =
      -br.seriesAdmittance / ((br.tap : ℂ) * Complex.exp ((br.shift : ℂ) * Complex.I)) := by rfl

@[simp] lemma admittanceMatrix_one_one (br : PiBranch) :
    br.admittanceMatrix 1 1 = br.seriesAdmittance + br.shuntAdmittance / 2 := by rfl

/-- Real conductance entry $G_{kk} = \mathrm{Re}(Y_{00})$. -/
noncomputable def gFrom (br : PiBranch) : ℝ := (br.admittanceMatrix 0 0).re

/-- Imaginary susceptance entry $B_{kk} = \mathrm{Im}(Y_{00})$. -/
noncomputable def bFrom (br : PiBranch) : ℝ := (br.admittanceMatrix 0 0).im

/-- Real conductance entry $G_{km} = \mathrm{Re}(Y_{01})$. -/
noncomputable def gFromTo (br : PiBranch) : ℝ := (br.admittanceMatrix 0 1).re

/-- Imaginary susceptance entry $B_{km} = \mathrm{Im}(Y_{01})$. -/
noncomputable def bFromTo (br : PiBranch) : ℝ := (br.admittanceMatrix 0 1).im

/-- Real conductance entry $G_{mk} = \mathrm{Re}(Y_{10})$. -/
noncomputable def gToFrom (br : PiBranch) : ℝ := (br.admittanceMatrix 1 0).re

/-- Imaginary susceptance entry $B_{mk} = \mathrm{Im}(Y_{10})$. -/
noncomputable def bToFrom (br : PiBranch) : ℝ := (br.admittanceMatrix 1 0).im

/-- Real conductance entry $G_{mm} = \mathrm{Re}(Y_{11})$. -/
noncomputable def gTo (br : PiBranch) : ℝ := (br.admittanceMatrix 1 1).re

/-- Imaginary susceptance entry $B_{mm} = \mathrm{Im}(Y_{11})$. -/
noncomputable def bTo (br : PiBranch) : ℝ := (br.admittanceMatrix 1 1).im

lemma gFrom_def (br : PiBranch) : br.gFrom = (br.admittanceMatrix 0 0).re := by rfl
lemma bFrom_def (br : PiBranch) : br.bFrom = (br.admittanceMatrix 0 0).im := by rfl
lemma gFromTo_def (br : PiBranch) : br.gFromTo = (br.admittanceMatrix 0 1).re := by rfl
lemma bFromTo_def (br : PiBranch) : br.bFromTo = (br.admittanceMatrix 0 1).im := by rfl
lemma gToFrom_def (br : PiBranch) : br.gToFrom = (br.admittanceMatrix 1 0).re := by rfl
lemma bToFrom_def (br : PiBranch) : br.bToFrom = (br.admittanceMatrix 1 0).im := by rfl
lemma gTo_def (br : PiBranch) : br.gTo = (br.admittanceMatrix 1 1).re := by rfl
lemma bTo_def (br : PiBranch) : br.bTo = (br.admittanceMatrix 1 1).im := by rfl

private lemma div_real_re (z : ℂ) (r : ℝ) : (z / (r : ℂ)).re = z.re / r := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]

private lemma div_real_im (z : ℂ) (r : ℝ) : (z / (r : ℂ)).im = z.im / r := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add, div_eq_mul_inv]

private lemma div_exp_neg_mul_I (z : ℂ) (σ : ℝ) :
    z / Complex.exp (-(σ : ℂ) * Complex.I) = z * Complex.exp ((σ : ℂ) * Complex.I) := by
  rw [div_eq_mul_inv, ← Complex.exp_neg]
  congr 2
  ring

private lemma div_exp_mul_I (z : ℂ) (σ : ℝ) :
    z / Complex.exp ((σ : ℂ) * Complex.I) = z * Complex.exp (-(σ : ℂ) * Complex.I) := by
  rw [div_eq_mul_inv, ← Complex.exp_neg]
  congr 2
  ring

/-- Closed-form real conductance $G_{kk} = (g + g^{\mathrm{sh}}/2)/\tau^2$. -/
@[simp] lemma gFrom_eq (br : PiBranch) : br.gFrom = (br.g + br.gSh / 2) / br.tap ^ 2 := by
  rw [gFrom_def, admittanceMatrix_zero_zero]
  have h : ((br.tap : ℂ) ^ 2) = ((br.tap ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h, div_real_re]
  simp [Complex.add_re, Complex.div_ofNat_re]

/-- Closed-form imaginary susceptance $B_{kk} = (b + b^{\mathrm{sh}}/2)/\tau^2$. -/
@[simp] lemma bFrom_eq (br : PiBranch) : br.bFrom = (br.b + br.bSh / 2) / br.tap ^ 2 := by
  rw [bFrom_def, admittanceMatrix_zero_zero]
  have h : ((br.tap : ℂ) ^ 2) = ((br.tap ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h, div_real_im]
  simp [Complex.add_im, Complex.div_ofNat_im]

/-- Closed-form off-diagonal conductance $G_{km} = -(g \cos\sigma - b \sin\sigma)/\tau$. -/
@[simp] lemma gFromTo_eq (br : PiBranch) :
    br.gFromTo = -(br.g * Real.cos br.shift - br.b * Real.sin br.shift) / br.tap := by
  rw [gFromTo_def, admittanceMatrix_zero_one, div_mul_eq_div_div_swap, div_exp_neg_mul_I,
    div_real_re, Complex.exp_mul_I]
  simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im]

/-- Closed-form off-diagonal susceptance $B_{km} = -(g \sin\sigma + b \cos\sigma)/\tau$. -/
@[simp] lemma bFromTo_eq (br : PiBranch) :
    br.bFromTo = -(br.g * Real.sin br.shift + br.b * Real.cos br.shift) / br.tap := by
  rw [bFromTo_def, admittanceMatrix_zero_one, div_mul_eq_div_div_swap, div_exp_neg_mul_I,
    div_real_im, Complex.exp_mul_I]
  simp [Complex.mul_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im]

/-- Closed-form off-diagonal conductance $G_{mk} = -(g \cos\sigma + b \sin\sigma)/\tau$. -/
@[simp] lemma gToFrom_eq (br : PiBranch) :
    br.gToFrom = -(br.g * Real.cos br.shift + br.b * Real.sin br.shift) / br.tap := by
  rw [gToFrom_def, admittanceMatrix_one_zero, div_mul_eq_div_div_swap, div_exp_mul_I,
    div_real_re]
  have hexp : Complex.exp (-(br.shift : ℂ) * Complex.I) =
      Complex.exp (((-br.shift : ℝ) : ℂ) * Complex.I) := by push_cast; ring_nf
  rw [hexp, Complex.exp_mul_I]
  simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im]

/-- Closed-form off-diagonal susceptance $B_{mk} = -(-g \sin\sigma + b \cos\sigma)/\tau$. -/
@[simp] lemma bToFrom_eq (br : PiBranch) :
    br.bToFrom = -(-br.g * Real.sin br.shift + br.b * Real.cos br.shift) / br.tap := by
  rw [bToFrom_def, admittanceMatrix_one_zero, div_mul_eq_div_div_swap, div_exp_mul_I,
    div_real_im]
  have hexp : Complex.exp (-(br.shift : ℂ) * Complex.I) =
      Complex.exp (((-br.shift : ℝ) : ℂ) * Complex.I) := by push_cast; ring_nf
  rw [hexp, Complex.exp_mul_I]
  simp [Complex.mul_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im]

/-- Closed-form conductance $G_{mm} = g + g^{\mathrm{sh}}/2$. -/
@[simp] lemma gTo_eq (br : PiBranch) : br.gTo = br.g + br.gSh / 2 := by
  rw [gTo_def, admittanceMatrix_one_one]
  simp [Complex.add_re, Complex.div_ofNat_re]

/-- Closed-form susceptance $B_{mm} = b + b^{\mathrm{sh}}/2$. -/
@[simp] lemma bTo_eq (br : PiBranch) : br.bTo = br.b + br.bSh / 2 := by
  rw [bTo_def, admittanceMatrix_one_one]
  simp [Complex.add_im, Complex.div_ofNat_im]

/-- Complex current $I_{km} = Y_{00} V_k + Y_{01} V_m$ flowing from bus $k$ to bus $m$. -/
noncomputable def branchCurrent (br : PiBranch) (Vk Vm : ℂ) : ℂ :=
  br.admittanceMatrix 0 0 * Vk + br.admittanceMatrix 0 1 * Vm

/-- Definitional formula for `PiBranch.branchCurrent`. -/
lemma branchCurrent_def (br : PiBranch) (Vk Vm : ℂ) :
    br.branchCurrent Vk Vm = br.admittanceMatrix 0 0 * Vk + br.admittanceMatrix 0 1 * Vm := by rfl

/-- Complex current $I_{mk} = Y_{10} V_k + Y_{11} V_m$ flowing from bus $m$ to bus $k$. -/
noncomputable def branchCurrentTo (br : PiBranch) (Vk Vm : ℂ) : ℂ :=
  br.admittanceMatrix 1 0 * Vk + br.admittanceMatrix 1 1 * Vm

/-- Definitional formula for `PiBranch.branchCurrentTo`. -/
lemma branchCurrentTo_def (br : PiBranch) (Vk Vm : ℂ) :
    br.branchCurrentTo Vk Vm = br.admittanceMatrix 1 0 * Vk + br.admittanceMatrix 1 1 * Vm := by
  rfl

/-- Ohm's law expansion of the branch current in terms of series/shunt admittances and tap ratio:
$I_{km} = \frac{y}{\tau}\left(\frac{1}{\tau} V_k - e^{j\sigma} V_m\right)
+ V_k \frac{y^{\mathrm{sh}}}{2 \tau^2}$. -/
theorem branchCurrent_eq_ohm (br : PiBranch) (htap : br.tap ≠ 0) (Vk Vm : ℂ) :
    br.branchCurrent Vk Vm =
      (br.seriesAdmittance / (br.tap : ℂ)) *
        (Vk / (br.tap : ℂ) - Complex.exp ((br.shift : ℂ) * Complex.I) * Vm) +
      Vk * (br.shuntAdmittance / (2 * (br.tap : ℂ) ^ 2)) := by
  rw [branchCurrent_def, admittanceMatrix_zero_zero, admittanceMatrix_zero_one,
    div_mul_eq_div_div_swap, div_exp_neg_mul_I]
  have htapC : (br.tap : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htap
  field_simp [htapC]
  ring

/-- Complex power $S_{km} = V_k I_{km}^*$ injected into branch $\{k, m\}$ at bus $k$. -/
noncomputable def complexPowerFrom (br : PiBranch) (Vk Vm : ℂ) : ℂ :=
  Vk * starRingEnd ℂ (br.branchCurrent Vk Vm)

/-- Definitional formula for `PiBranch.complexPowerFrom`. -/
lemma complexPowerFrom_def (br : PiBranch) (Vk Vm : ℂ) :
    br.complexPowerFrom Vk Vm = Vk * starRingEnd ℂ (br.branchCurrent Vk Vm) := by rfl

/-- Complex power $S_{mk} = V_m I_{mk}^*$ injected into branch $\{k, m\}$ at bus $m$. -/
noncomputable def complexPowerTo (br : PiBranch) (Vk Vm : ℂ) : ℂ :=
  Vm * starRingEnd ℂ (br.branchCurrentTo Vk Vm)

/-- Definitional formula for `PiBranch.complexPowerTo`. -/
lemma complexPowerTo_def (br : PiBranch) (Vk Vm : ℂ) :
    br.complexPowerTo Vk Vm = Vm * starRingEnd ℂ (br.branchCurrentTo Vk Vm) := by rfl

/-- Linearized active power flow $P_{km} = G_{kk} v_k^{(2)} + G_{km} c_{km} + B_{km} s_{km}$
injected at the from-bus $k$. -/
noncomputable def flowPFrom (br : PiBranch) (vk2 c s : ℝ) : ℝ :=
  br.gFrom * vk2 + br.gFromTo * c + br.bFromTo * s

/-- Linearized active power flow $P_{mk} = G_{mm} v_m^{(2)} + G_{mk} c_{km} - B_{mk} s_{km}$
injected at the to-bus $m$. -/
noncomputable def flowPTo (br : PiBranch) (vm2 c s : ℝ) : ℝ :=
  br.gTo * vm2 + br.gToFrom * c - br.bToFrom * s

/-- Linearized reactive power flow $Q_{km} = -B_{kk} v_k^{(2)} - B_{km} c_{km} + G_{km} s_{km}$
injected at the from-bus $k$, derived directly from $S_{km} = V_k I_{km}^*$. -/
noncomputable def flowQFrom (br : PiBranch) (vk2 c s : ℝ) : ℝ :=
  -br.bFrom * vk2 - br.bFromTo * c + br.gFromTo * s

/-- Linearized reactive power flow $Q_{mk} = -B_{mm} v_m^{(2)} - B_{mk} c_{km} - G_{mk} s_{km}$
injected at the to-bus $m$, derived directly from $S_{mk} = V_m I_{mk}^*$. -/
noncomputable def flowQTo (br : PiBranch) (vm2 c s : ℝ) : ℝ :=
  -br.bTo * vm2 - br.bToFrom * c - br.gToFrom * s

@[simp] lemma flowPFrom_apply (br : PiBranch) (vk2 c s : ℝ) :
    br.flowPFrom vk2 c s = br.gFrom * vk2 + br.gFromTo * c + br.bFromTo * s := by rfl

@[simp] lemma flowPTo_apply (br : PiBranch) (vm2 c s : ℝ) :
    br.flowPTo vm2 c s = br.gTo * vm2 + br.gToFrom * c - br.bToFrom * s := by rfl

@[simp] lemma flowQFrom_apply (br : PiBranch) (vk2 c s : ℝ) :
    br.flowQFrom vk2 c s = -br.bFrom * vk2 - br.bFromTo * c + br.gFromTo * s := by rfl

@[simp] lemma flowQTo_apply (br : PiBranch) (vm2 c s : ℝ) :
    br.flowQTo vm2 c s = -br.bTo * vm2 - br.bToFrom * c - br.gToFrom * s := by rfl

private lemma polar_mul_conj (rk rm thk thm : ℝ) :
    ((rk : ℂ) * Complex.exp ((thk : ℂ) * Complex.I)) *
      starRingEnd ℂ ((rm : ℂ) * Complex.exp ((thm : ℂ) * Complex.I)) =
      ⟨rk * rm * Real.cos (thk - thm), rk * rm * Real.sin (thk - thm)⟩ := by
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  have h1 : (rk : ℂ) * Complex.exp ((thk : ℂ) * Complex.I) *
      ((rm : ℂ) * Complex.exp ((thm : ℂ) * -Complex.I)) =
      ((rk * rm : ℝ) : ℂ) * Complex.exp (((thk - thm : ℝ) : ℂ) * Complex.I) := by
    rw [show ((thk - thm : ℝ) : ℂ) * Complex.I =
        (thk : ℂ) * Complex.I + (thm : ℂ) * -Complex.I by push_cast; ring, Complex.exp_add]
    push_cast; ring
  rw [h1]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]

private lemma polar_mul_conj_self (r th : ℝ) :
    ((r : ℂ) * Complex.exp ((th : ℂ) * Complex.I)) *
      starRingEnd ℂ ((r : ℂ) * Complex.exp ((th : ℂ) * Complex.I)) = ((r ^ 2 : ℝ) : ℂ) := by
  rw [polar_mul_conj]
  apply Complex.ext <;> simp [sq]

/-- Exact active and reactive power flows at the from-bus $k$ for polar voltages
$V_k = r_k e^{j\theta_k}$, $V_m = r_m e^{j\theta_m}$. -/
theorem complexPowerFrom_polar (br : PiBranch) (rk rm thk thm : ℝ) :
    let Vk : ℂ := (rk : ℂ) * Complex.exp ((thk : ℂ) * Complex.I)
    let Vm : ℂ := (rm : ℂ) * Complex.exp ((thm : ℂ) * Complex.I)
    (br.complexPowerFrom Vk Vm).re =
      br.flowPFrom (rk ^ 2) (rk * rm * Real.cos (thk - thm)) (rk * rm * Real.sin (thk - thm)) ∧
    (br.complexPowerFrom Vk Vm).im =
      br.flowQFrom (rk ^ 2) (rk * rm * Real.cos (thk - thm)) (rk * rm * Real.sin (thk - thm)) := by
  intro Vk Vm
  have hS : br.complexPowerFrom Vk Vm =
      starRingEnd ℂ (br.admittanceMatrix 0 0) * (Vk * starRingEnd ℂ Vk) +
      starRingEnd ℂ (br.admittanceMatrix 0 1) * (Vk * starRingEnd ℂ Vm) := by
    simp only [complexPowerFrom_def, branchCurrent_def, map_add, map_mul]
    ring
  rw [hS, polar_mul_conj_self, polar_mul_conj]
  constructor
  · simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, flowPFrom_apply, gFrom_def, gFromTo_def, bFromTo_def]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, flowQFrom_apply, bFrom_def, bFromTo_def, gFromTo_def]
    ring

/-- Exact active and reactive power flows at the to-bus $m$ for polar voltages
$V_k = r_k e^{j\theta_k}$, $V_m = r_m e^{j\theta_m}$. -/
theorem complexPowerTo_polar (br : PiBranch) (rk rm thk thm : ℝ) :
    let Vk : ℂ := (rk : ℂ) * Complex.exp ((thk : ℂ) * Complex.I)
    let Vm : ℂ := (rm : ℂ) * Complex.exp ((thm : ℂ) * Complex.I)
    (br.complexPowerTo Vk Vm).re =
      br.flowPTo (rm ^ 2) (rk * rm * Real.cos (thk - thm)) (rk * rm * Real.sin (thk - thm)) ∧
    (br.complexPowerTo Vk Vm).im =
      br.flowQTo (rm ^ 2) (rk * rm * Real.cos (thk - thm)) (rk * rm * Real.sin (thk - thm)) := by
  intro Vk Vm
  have hS : br.complexPowerTo Vk Vm =
      starRingEnd ℂ (br.admittanceMatrix 1 0) * (Vm * starRingEnd ℂ Vk) +
      starRingEnd ℂ (br.admittanceMatrix 1 1) * (Vm * starRingEnd ℂ Vm) := by
    simp only [complexPowerTo_def, branchCurrentTo_def, map_add, map_mul]
    ring
  rw [hS, polar_mul_conj_self, polar_mul_conj]
  have hcos : Real.cos (thm - thk) = Real.cos (thk - thm) := by
    rw [← Real.cos_neg]; congr 1; ring
  have hsin : Real.sin (thm - thk) = -Real.sin (thk - thm) := by
    rw [← Real.sin_neg]; congr 1; ring
  rw [hcos, hsin]
  constructor
  · simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, flowPTo_apply, gTo_def, gToFrom_def, bToFrom_def]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, flowQTo_apply, bTo_def, bToFrom_def, gToFrom_def]
    ring

/-! ### Linear Definition of $i_{km}^{(2)}$ and Master Algebraic Identity -/

/-- Coefficient $\alpha_{km}$ of $v_k^{(2)}$ in the linear squared-current expansion
$i_{km}^{(2)}$. -/
noncomputable def i2Alpha (br : PiBranch) : ℝ :=
  (1 / br.tap ^ 4) *
    ((br.g ^ 2 + br.b ^ 2) + (br.g * br.gSh + br.b * br.bSh) + (br.gSh ^ 2 + br.bSh ^ 2) / 4)

/-- Coefficient $\beta_{km}$ of $v_m^{(2)}$ in the linear squared-current expansion
$i_{km}^{(2)}$. -/
noncomputable def i2Beta (br : PiBranch) : ℝ := (br.g ^ 2 + br.b ^ 2) / br.tap ^ 2

/-- Coefficient $\gamma_{km}$ of $c_{km}$ in the linear squared-current expansion
$i_{km}^{(2)}$. -/
noncomputable def i2Gamma (br : PiBranch) : ℝ :=
  (1 / br.tap ^ 3) * Real.cos br.shift *
      (-2 * (br.g ^ 2 + br.b ^ 2) - (br.g * br.gSh + br.b * br.bSh)) +
    (1 / br.tap ^ 3) * Real.sin br.shift * (br.b * br.gSh - br.g * br.bSh)

/-- Coefficient $\zeta_{km}$ of $s_{km}$ in the linear squared-current expansion
$i_{km}^{(2)}$. -/
noncomputable def i2Zeta (br : PiBranch) : ℝ :=
  (1 / br.tap ^ 3) * Real.sin br.shift *
      (-2 * (br.g ^ 2 + br.b ^ 2) - (br.g * br.gSh + br.b * br.bSh)) -
    (1 / br.tap ^ 3) * Real.cos br.shift * (br.b * br.gSh - br.g * br.bSh)

/-- Linear expression for squared current magnitude:
$i_{km}^{(2)} = \alpha_{km} v_k^{(2)} + \beta_{km} v_m^{(2)} + \gamma_{km} c_{km}
+ \zeta_{km} s_{km}$. -/
noncomputable def i2Expr (br : PiBranch) (vk2 vm2 c s : ℝ) : ℝ :=
  br.i2Alpha * vk2 + br.i2Beta * vm2 + br.i2Gamma * c + br.i2Zeta * s

lemma i2Alpha_def (br : PiBranch) :
    br.i2Alpha = (1 / br.tap ^ 4) *
      ((br.g ^ 2 + br.b ^ 2) + (br.g * br.gSh + br.b * br.bSh) +
        (br.gSh ^ 2 + br.bSh ^ 2) / 4) := by rfl

lemma i2Beta_def (br : PiBranch) : br.i2Beta = (br.g ^ 2 + br.b ^ 2) / br.tap ^ 2 := by rfl

lemma i2Gamma_def (br : PiBranch) :
    br.i2Gamma =
      (1 / br.tap ^ 3) * Real.cos br.shift *
          (-2 * (br.g ^ 2 + br.b ^ 2) - (br.g * br.gSh + br.b * br.bSh)) +
        (1 / br.tap ^ 3) * Real.sin br.shift * (br.b * br.gSh - br.g * br.bSh) := by rfl

lemma i2Zeta_def (br : PiBranch) :
    br.i2Zeta =
      (1 / br.tap ^ 3) * Real.sin br.shift *
          (-2 * (br.g ^ 2 + br.b ^ 2) - (br.g * br.gSh + br.b * br.bSh)) -
        (1 / br.tap ^ 3) * Real.cos br.shift * (br.b * br.gSh - br.g * br.bSh) := by rfl

@[simp] lemma i2Expr_apply (br : PiBranch) (vk2 vm2 c s : ℝ) :
    br.i2Expr vk2 vm2 c s =
      br.i2Alpha * vk2 + br.i2Beta * vm2 + br.i2Gamma * c + br.i2Zeta * s := by rfl

/-- Exact identification $\alpha_{km} = G_{kk}^2 + B_{kk}^2 = |Y_{00}|^2$. -/
theorem i2Alpha_eq_sq_add_sq (br : PiBranch) :
    br.i2Alpha = br.gFrom ^ 2 + br.bFrom ^ 2 := by
  rw [i2Alpha_def, gFrom_eq, bFrom_eq]
  ring

/-- Exact identification $\beta_{km} = G_{km}^2 + B_{km}^2 = |Y_{01}|^2$. -/
theorem i2Beta_eq_sq_add_sq (br : PiBranch) :
    br.i2Beta = br.gFromTo ^ 2 + br.bFromTo ^ 2 := by
  rw [i2Beta_def, gFromTo_eq, bFromTo_eq]
  have hcs := Real.cos_sq_add_sin_sq br.shift
  calc
    (br.g ^ 2 + br.b ^ 2) / br.tap ^ 2
        = ((br.g ^ 2 + br.b ^ 2) * (Real.cos br.shift ^ 2 + Real.sin br.shift ^ 2)) /
            br.tap ^ 2 := by rw [hcs, mul_one]
    _ = (-(br.g * Real.cos br.shift - br.b * Real.sin br.shift) / br.tap) ^ 2 +
          (-(br.g * Real.sin br.shift + br.b * Real.cos br.shift) / br.tap) ^ 2 := by ring

/-- Exact identification $\gamma_{km} = 2 (G_{kk} G_{km} + B_{kk} B_{km})$. -/
theorem i2Gamma_eq_two_mul (br : PiBranch) :
    br.i2Gamma = 2 * (br.gFrom * br.gFromTo + br.bFrom * br.bFromTo) := by
  rw [i2Gamma_def, gFrom_eq, bFrom_eq, gFromTo_eq, bFromTo_eq]
  ring

/-- Exact identification $\zeta_{km} = 2 (G_{kk} B_{km} - B_{kk} G_{km})$. -/
theorem i2Zeta_eq_two_mul (br : PiBranch) :
    br.i2Zeta = 2 * (br.gFrom * br.bFromTo - br.bFrom * br.gFromTo) := by
  rw [i2Zeta_def, gFrom_eq, bFrom_eq, gFromTo_eq, bFromTo_eq]
  ring

/-- Positivity of $\beta_{km}$ whenever the branch has nonzero series admittance and nonzero tap
ratio. -/
theorem i2Beta_pos (br : PiBranch) (hy : br.g ^ 2 + br.b ^ 2 ≠ 0) (htap : br.tap ≠ 0) :
    0 < br.i2Beta := by
  rw [i2Beta_def]
  have hnum : 0 < br.g ^ 2 + br.b ^ 2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm hy)
  exact div_pos hnum (sq_pos_of_ne_zero htap)

/-- Master algebraic identity linking the $i^{(2)}$ and Jabr rotated-cone expressions for every
$\pi$-model branch and arbitrary real variables $(v_k^{(2)}, v_m^{(2)}, c_{km}, s_{km})$:
$$P_{km}^2 + Q_{km}^2 - v_k^{(2)} i_{km}^{(2)}
= \beta_{km}\left(c_{km}^2 + s_{km}^2 - v_k^{(2)} v_m^{(2)}\right).$$ -/
theorem flow_normSq_sub_mul_i2Expr (br : PiBranch) (vk2 vm2 c s : ℝ) :
    br.flowPFrom vk2 c s ^ 2 + br.flowQFrom vk2 c s ^ 2 - vk2 * br.i2Expr vk2 vm2 c s =
      br.i2Beta * (c ^ 2 + s ^ 2 - vk2 * vm2) := by
  simp only [flowPFrom_apply, flowQFrom_apply, i2Expr_apply,
    i2Alpha_eq_sq_add_sq, i2Beta_eq_sq_add_sq, i2Gamma_eq_two_mul, i2Zeta_eq_two_mul]
  ring

/-- Squared-current identity: for polar voltages $V_k = r_k e^{j\theta_k}$ and
$V_m = r_m e^{j\theta_m}$, the squared magnitude of Ohm's-law current $I_{km}$ equals
$\alpha_{km} r_k^2 + \beta_{km} r_m^2 + \gamma_{km} r_k r_m \cos(\theta_k - \theta_m)
+ \zeta_{km} r_k r_m \sin(\theta_k - \theta_m)$. -/
theorem normSq_branchCurrent_eq_i2Expr (br : PiBranch) (rk rm thk thm : ℝ) :
    let Vk : ℂ := (rk : ℂ) * Complex.exp ((thk : ℂ) * Complex.I)
    let Vm : ℂ := (rm : ℂ) * Complex.exp ((thm : ℂ) * Complex.I)
    Complex.normSq (br.branchCurrent Vk Vm) =
      br.i2Expr (rk ^ 2) (rm ^ 2)
        (rk * rm * Real.cos (thk - thm)) (rk * rm * Real.sin (thk - thm)) := by
  intro Vk Vm
  have h1 : Complex.normSq (br.branchCurrent Vk Vm) =
      (br.branchCurrent Vk Vm * starRingEnd ℂ (br.branchCurrent Vk Vm)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re]
  rw [h1]
  have hprod : br.branchCurrent Vk Vm * starRingEnd ℂ (br.branchCurrent Vk Vm) =
      (br.admittanceMatrix 0 0 * starRingEnd ℂ (br.admittanceMatrix 0 0)) *
        (Vk * starRingEnd ℂ Vk) +
      (br.admittanceMatrix 0 1 * starRingEnd ℂ (br.admittanceMatrix 0 1)) *
        (Vm * starRingEnd ℂ Vm) +
      (br.admittanceMatrix 0 0 * starRingEnd ℂ (br.admittanceMatrix 0 1)) *
        (Vk * starRingEnd ℂ Vm) +
      starRingEnd ℂ ((br.admittanceMatrix 0 0 * starRingEnd ℂ (br.admittanceMatrix 0 1)) *
        (Vk * starRingEnd ℂ Vm)) := by
    simp only [branchCurrent_def, map_add, map_mul, starRingEnd_self_apply]
    ring
  rw [hprod, polar_mul_conj_self, polar_mul_conj_self, polar_mul_conj]
  simp only [Complex.add_re, Complex.conj_re, Complex.mul_re, Complex.mul_im, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, i2Expr_apply,
    i2Alpha_eq_sq_add_sq, i2Beta_eq_sq_add_sq, i2Gamma_eq_two_mul, i2Zeta_eq_two_mul,
    gFrom_def, bFrom_def, gFromTo_def, bFromTo_def]
  ring

/-- Fundamental complex power identity: $P_{km}^2 + Q_{km}^2 = v_k^{(2)} i_{km}^{(2)}$
on polar bus voltages $V_k = r_k e^{j\theta_k}$, $V_m = r_m e^{j\theta_m}$. -/
theorem fundamental_power_eq (br : PiBranch) (rk rm thk thm : ℝ) :
    let Vk : ℂ := (rk : ℂ) * Complex.exp ((thk : ℂ) * Complex.I)
    let Vm : ℂ := (rm : ℂ) * Complex.exp ((thm : ℂ) * Complex.I)
    (br.complexPowerFrom Vk Vm).re ^ 2 + (br.complexPowerFrom Vk Vm).im ^ 2 =
      rk ^ 2 * Complex.normSq (br.branchCurrent Vk Vm) := by
  intro Vk Vm
  have hnorm : (br.complexPowerFrom Vk Vm).re ^ 2 + (br.complexPowerFrom Vk Vm).im ^ 2 =
      Complex.normSq (br.complexPowerFrom Vk Vm) := by
    rw [Complex.normSq_apply]; ring
  rw [hnorm, complexPowerFrom_def, map_mul, Complex.normSq_conj]
  have hVk : Complex.normSq Vk = rk ^ 2 := by
    have hmul : Complex.normSq Vk = (Vk * starRingEnd ℂ Vk).re := by
      rw [Complex.mul_conj, Complex.ofReal_re]
    rw [hmul, polar_mul_conj_self, Complex.ofReal_re]
  rw [hVk]

/-! ### Simple Transmission Lines -/

/-- A simple transmission line with no transformer ($\tau = 1, \sigma = 0$), no shunt elements
($g^{\mathrm{sh}} = b^{\mathrm{sh}} = 0$), resistance $r$, and reactance $x$, giving series
admittance $y = (r - j x)/(r^2 + x^2)$. -/
noncomputable def simpleLine (r x : ℝ) : PiBranch where
  g := r / (r ^ 2 + x ^ 2)
  b := -x / (r ^ 2 + x ^ 2)
  gSh := 0
  bSh := 0
  tap := 1
  shift := 0

/-- Definitional formula for `PiBranch.simpleLine`. -/
lemma simpleLine_def (r x : ℝ) :
    simpleLine r x = ⟨r / (r ^ 2 + x ^ 2), -x / (r ^ 2 + x ^ 2), 0, 0, 1, 0⟩ := by rfl

@[simp] lemma simpleLine_g (r x : ℝ) : (simpleLine r x).g = r / (r ^ 2 + x ^ 2) := by rfl
@[simp] lemma simpleLine_b (r x : ℝ) : (simpleLine r x).b = -x / (r ^ 2 + x ^ 2) := by rfl
@[simp] lemma simpleLine_gSh (r x : ℝ) : (simpleLine r x).gSh = 0 := by rfl
@[simp] lemma simpleLine_bSh (r x : ℝ) : (simpleLine r x).bSh = 0 := by rfl
@[simp] lemma simpleLine_tap (r x : ℝ) : (simpleLine r x).tap = 1 := by rfl
@[simp] lemma simpleLine_shift (r x : ℝ) : (simpleLine r x).shift = 0 := by rfl

/-- For a transmission line with no transformer nor shunt elements and impedance $r + j x \ne 0$,
$$i_{km}^{(2)} = \frac{1}{r^2 + x^2}\left(v_k^{(2)} + v_m^{(2)} - 2 c_{km}\right).$$ -/
theorem simpleLine_i2Expr {r x : ℝ} (hz : r ^ 2 + x ^ 2 ≠ 0) (vk2 vm2 c s : ℝ) :
    (simpleLine r x).i2Expr vk2 vm2 c s = (1 / (r ^ 2 + x ^ 2)) * (vk2 + vm2 - 2 * c) := by
  simp only [i2Expr_apply, i2Alpha_def, i2Beta_def, i2Gamma_def, i2Zeta_def,
    simpleLine_g, simpleLine_b, simpleLine_gSh, simpleLine_bSh, simpleLine_tap, simpleLine_shift,
    Real.cos_zero, Real.sin_zero]
  field_simp [hz]
  ring

/-- For a simple transmission line with nonnegative resistance $r \ge 0$ and $r^2 + x^2 > 0$,
nonnegativity of $i_{km}^{(2)}$ implies nonnegative active power loss $P_{km} + P_{mk} \ge 0$. -/
theorem simpleLine_i2_implies_nonneg_loss {r x : ℝ} (hr : 0 ≤ r) (hz : 0 < r ^ 2 + x ^ 2)
    {vk2 vm2 c s : ℝ} (hi2 : 0 ≤ (simpleLine r x).i2Expr vk2 vm2 c s) :
    0 ≤ (simpleLine r x).flowPFrom vk2 c s + (simpleLine r x).flowPTo vm2 c s := by
  rw [simpleLine_i2Expr (ne_of_gt hz)] at hi2
  have hloss : 0 ≤ vk2 + vm2 - 2 * c := by
    have hinv : 0 < 1 / (r ^ 2 + x ^ 2) := one_div_pos.mpr hz
    exact nonneg_of_mul_nonneg_right hi2 hinv
  have hsum : (simpleLine r x).flowPFrom vk2 c s + (simpleLine r x).flowPTo vm2 c s =
      (r / (r ^ 2 + x ^ 2)) * (vk2 + vm2 - 2 * c) := by
    simp only [flowPFrom_apply, flowPTo_apply, gFrom_eq, gFromTo_eq, bFromTo_eq,
      gTo_eq, gToFrom_eq, bToFrom_eq, simpleLine_g, simpleLine_b, simpleLine_gSh,
      simpleLine_tap, simpleLine_shift, Real.cos_zero, Real.sin_zero]
    ring
  rw [hsum]
  exact mul_nonneg (div_nonneg hr (le_of_lt hz)) hloss

/-- On a simple transmission line with upper bound $i_{km}^{(2)} \le H$ and Jabr inequality
$c^2 + s^2 \le v_k^{(2)} v_m^{(2)}$ ($v_k^{(2)}, v_m^{(2)} \ge 0$), the outer-envelope
expression $v_k^{(2)} + v_m^{(2)} - 2 c$ lies in $[0, (r^2 + x^2) H]$. -/
theorem simpleLine_i2_upper_bound_surface {r x H : ℝ} (hz : 0 < r ^ 2 + x ^ 2)
    {vk2 vm2 c s : ℝ} (hvk : 0 ≤ vk2) (hvm : 0 ≤ vm2) (hjabr : c ^ 2 + s ^ 2 ≤ vk2 * vm2)
    (hub : (simpleLine r x).i2Expr vk2 vm2 c s ≤ H) :
    0 ≤ vk2 + vm2 - 2 * c ∧ vk2 + vm2 - 2 * c ≤ (r ^ 2 + x ^ 2) * H := by
  constructor
  · have hc2 : (2 * c) ^ 2 ≤ (vk2 + vm2) ^ 2 := by
      nlinarith [sq_nonneg s, sq_nonneg (vk2 - vm2)]
    have hsum : 0 ≤ vk2 + vm2 := add_nonneg hvk hvm
    nlinarith [sq_nonneg (vk2 + vm2 - 2 * c)]
  · rw [simpleLine_i2Expr (ne_of_gt hz)] at hub
    have hmul := mul_le_mul_of_nonneg_left hub (le_of_lt hz)
    have hcancel : (r ^ 2 + x ^ 2) * (1 / (r ^ 2 + x ^ 2) * (vk2 + vm2 - 2 * c)) =
        vk2 + vm2 - 2 * c := by
      field_simp [ne_of_gt hz]
    linarith

end PiBranch

/-! ### ACOPF Network, Polar Formulation, Base LP, Jabr SOCP, and $i^{(2)}$ SOCP -/

/-- An AC Optimal Power Flow network $\mathcal{N} = (\mathcal{B}, \mathcal{E})$ with generator set
$\mathcal{G}$, bus demands and voltage bounds, generator limits and cost functions, branch
$\pi$-model parameters, thermal/angle limits, and optional squared-current upper bounds. -/
@[ext]
structure PowerNetwork (B E G : Type*) where
  /-- From-bus endpoint $k$ of each branch $e \in \mathcal{E}$. -/
  fromBus : E → B
  /-- To-bus endpoint $m$ of each branch $e \in \mathcal{E}$. -/
  toBus : E → B
  /-- Bus location of each generator $\ell \in \mathcal{G}$. -/
  genBus : G → B
  /-- Active power demand $P_k^d$ at bus $k$. -/
  pLoad : B → ℝ
  /-- Reactive power demand $Q_k^d$ at bus $k$. -/
  qLoad : B → ℝ
  /-- Lower voltage magnitude limit $V_k^{\min}$ at bus $k$. -/
  vMin : B → ℝ
  /-- Upper voltage magnitude limit $V_k^{\max}$ at bus $k$. -/
  vMax : B → ℝ
  /-- Lower active generation limit $P_\ell^{\min}$ for generator $\ell$. -/
  pMin : G → ℝ
  /-- Upper active generation limit $P_\ell^{\max}$ for generator $\ell$. -/
  pMax : G → ℝ
  /-- Lower reactive generation limit $Q_\ell^{\min}$ for generator $\ell$. -/
  qMin : G → ℝ
  /-- Upper reactive generation limit $Q_\ell^{\max}$ for generator $\ell$. -/
  qMax : G → ℝ
  /-- Generation cost function $F_\ell : \mathbb{R} \to \mathbb{R}$ for generator $\ell$. -/
  cost : G → ℝ → ℝ
  /-- Physical $\pi$-model admittance parameters of branch $e$. -/
  branch : E → PiBranch
  /-- Apparent-power thermal limit $U_e$ of branch $e$. -/
  thermalLimit : E → ℝ
  /-- Maximum phase-angle difference $\bar{\Delta}_e$ of branch $e$. -/
  angleLimit : E → ℝ
  /-- Optional squared-current upper bound $H_e$ on $i_e^{(2)}$ (`none` if unbounded). -/
  currentSqLimit : E → Option ℝ

/-- A polar-coordinate decision vector $(|V|, \theta, P^g, Q^g)$ for ACOPF. -/
@[ext]
structure PolarPoint (B G : Type*) where
  /-- Bus voltage magnitudes $|V_k|$. -/
  vMag : B → ℝ
  /-- Bus phase angles $\theta_k$. -/
  theta : B → ℝ
  /-- Generator active power outputs $P_\ell^g$. -/
  pGen : G → ℝ
  /-- Generator reactive power outputs $Q_\ell^g$. -/
  qGen : G → ℝ

/-- A lifted decision vector $(v^{(2)}, c, s, P_{\mathrm{from}}, P_{\mathrm{to}},
Q_{\mathrm{from}}, Q_{\mathrm{to}}, P^g, Q^g)$ for the Jabr SOCP, $i^{(2)}$ SOCP, and linear
cutting-plane relaxations. -/
@[ext]
structure LiftedPoint (B E G : Type*) where
  /-- Squared bus voltage magnitudes $v_k^{(2)}$. -/
  vSq : B → ℝ
  /-- Branch cosine lifted variables $c_{km}$. -/
  c : E → ℝ
  /-- Branch sine lifted variables $s_{km}$. -/
  s : E → ℝ
  /-- Active power flows $P_{km}$ injected at from-buses. -/
  pFrom : E → ℝ
  /-- Active power flows $P_{mk}$ injected at to-buses. -/
  pTo : E → ℝ
  /-- Reactive power flows $Q_{km}$ injected at from-buses. -/
  qFrom : E → ℝ
  /-- Reactive power flows $Q_{mk}$ injected at to-buses. -/
  qTo : E → ℝ
  /-- Generator active power outputs $P_\ell^g$. -/
  pGen : G → ℝ
  /-- Generator reactive power outputs $Q_\ell^g$. -/
  qGen : G → ℝ

namespace PowerNetwork

section Pointwise
variable {B E G : Type*}

/-- Complex voltage $V_k = |V_k| e^{j\theta_k}$ at bus $k$ for a polar point `p`. -/
noncomputable def polarVoltage (p : PolarPoint B G) (k : B) : ℂ :=
  (p.vMag k : ℂ) * Complex.exp ((p.theta k : ℂ) * Complex.I)

lemma polarVoltage_def (p : PolarPoint B G) (k : B) :
    polarVoltage p k = (p.vMag k : ℂ) * Complex.exp ((p.theta k : ℂ) * Complex.I) := by rfl

/-- Canonical lift of a polar ACOPF point `p` into the lifted variable space `LiftedPoint`:
$v_k^{(2)} := |V_k|^2$, $c_{km} := |V_k||V_m|\cos(\theta_k - \theta_m)$,
$s_{km} := |V_k||V_m|\sin(\theta_k - \theta_m)$, and exact polar branch power flows. -/
noncomputable def liftPolar (net : PowerNetwork B E G) (p : PolarPoint B G) :
    LiftedPoint B E G where
  vSq k := p.vMag k ^ 2
  c e := p.vMag (net.fromBus e) * p.vMag (net.toBus e) *
    Real.cos (p.theta (net.fromBus e) - p.theta (net.toBus e))
  s e := p.vMag (net.fromBus e) * p.vMag (net.toBus e) *
    Real.sin (p.theta (net.fromBus e) - p.theta (net.toBus e))
  pFrom e :=
    ((net.branch e).complexPowerFrom
      (polarVoltage p (net.fromBus e)) (polarVoltage p (net.toBus e))).re
  pTo e :=
    ((net.branch e).complexPowerTo
      (polarVoltage p (net.fromBus e)) (polarVoltage p (net.toBus e))).re
  qFrom e :=
    ((net.branch e).complexPowerFrom
      (polarVoltage p (net.fromBus e)) (polarVoltage p (net.toBus e))).im
  qTo e :=
    ((net.branch e).complexPowerTo
      (polarVoltage p (net.fromBus e)) (polarVoltage p (net.toBus e))).im
  pGen := p.pGen
  qGen := p.qGen

@[simp] lemma liftPolar_vSq (net : PowerNetwork B E G) (p : PolarPoint B G) (k : B) :
    (net.liftPolar p).vSq k = p.vMag k ^ 2 := by rfl

@[simp] lemma liftPolar_c (net : PowerNetwork B E G) (p : PolarPoint B G) (e : E) :
    (net.liftPolar p).c e = p.vMag (net.fromBus e) * p.vMag (net.toBus e) *
      Real.cos (p.theta (net.fromBus e) - p.theta (net.toBus e)) := by rfl

@[simp] lemma liftPolar_s (net : PowerNetwork B E G) (p : PolarPoint B G) (e : E) :
    (net.liftPolar p).s e = p.vMag (net.fromBus e) * p.vMag (net.toBus e) *
      Real.sin (p.theta (net.fromBus e) - p.theta (net.toBus e)) := by rfl

@[simp] lemma liftPolar_pFrom (net : PowerNetwork B E G) (p : PolarPoint B G) (e : E) :
    (net.liftPolar p).pFrom e =
      ((net.branch e).complexPowerFrom
        (polarVoltage p (net.fromBus e)) (polarVoltage p (net.toBus e))).re := by rfl

@[simp] lemma liftPolar_pTo (net : PowerNetwork B E G) (p : PolarPoint B G) (e : E) :
    (net.liftPolar p).pTo e =
      ((net.branch e).complexPowerTo
        (polarVoltage p (net.fromBus e)) (polarVoltage p (net.toBus e))).re := by rfl

@[simp] lemma liftPolar_qFrom (net : PowerNetwork B E G) (p : PolarPoint B G) (e : E) :
    (net.liftPolar p).qFrom e =
      ((net.branch e).complexPowerFrom
        (polarVoltage p (net.fromBus e)) (polarVoltage p (net.toBus e))).im := by rfl

@[simp] lemma liftPolar_qTo (net : PowerNetwork B E G) (p : PolarPoint B G) (e : E) :
    (net.liftPolar p).qTo e =
      ((net.branch e).complexPowerTo
        (polarVoltage p (net.fromBus e)) (polarVoltage p (net.toBus e))).im := by rfl

@[simp] lemma liftPolar_pGen (net : PowerNetwork B E G) (p : PolarPoint B G) :
    (net.liftPolar p).pGen = p.pGen := by rfl

@[simp] lemma liftPolar_qGen (net : PowerNetwork B E G) (p : PolarPoint B G) :
    (net.liftPolar p).qGen = p.qGen := by rfl

/-- Exact squared current magnitude $|I_{km}|^2$ on branch $e$ induced by a polar point `p`. -/
noncomputable def polarCurrentSq (net : PowerNetwork B E G) (p : PolarPoint B G) (e : E) : ℝ :=
  Complex.normSq ((net.branch e).branchCurrent
    (polarVoltage p (net.fromBus e)) (polarVoltage p (net.toBus e)))

lemma polarCurrentSq_def (net : PowerNetwork B E G) (p : PolarPoint B G) (e : E) :
    net.polarCurrentSq p e = Complex.normSq ((net.branch e).branchCurrent
      (polarVoltage p (net.fromBus e)) (polarVoltage p (net.toBus e))) := by rfl

/-- Linear $i^{(2)}$ value on branch $e$ evaluated at a lifted point `x`. -/
noncomputable def i2Val (net : PowerNetwork B E G) (x : LiftedPoint B E G) (e : E) : ℝ :=
  (net.branch e).i2Expr (x.vSq (net.fromBus e)) (x.vSq (net.toBus e)) (x.c e) (x.s e)

lemma i2Val_def (net : PowerNetwork B E G) (x : LiftedPoint B E G) (e : E) :
    net.i2Val x e =
      (net.branch e).i2Expr (x.vSq (net.fromBus e)) (x.vSq (net.toBus e)) (x.c e) (x.s e) := by
  rfl

/-- The lifted cosine and sine variables of any polar point satisfy the exact quadratic identity
$c_{km}^2 + s_{km}^2 = v_k^{(2)} v_m^{(2)}$. -/
theorem liftPolar_jabr_eq (net : PowerNetwork B E G) (p : PolarPoint B G) (e : E) :
    (net.liftPolar p).c e ^ 2 + (net.liftPolar p).s e ^ 2 =
      (net.liftPolar p).vSq (net.fromBus e) * (net.liftPolar p).vSq (net.toBus e) := by
  simp only [liftPolar_c, liftPolar_s, liftPolar_vSq]
  have hcs := Real.cos_sq_add_sin_sq (p.theta (net.fromBus e) - p.theta (net.toBus e))
  calc
    (p.vMag (net.fromBus e) * p.vMag (net.toBus e) *
        Real.cos (p.theta (net.fromBus e) - p.theta (net.toBus e))) ^ 2 +
      (p.vMag (net.fromBus e) * p.vMag (net.toBus e) *
        Real.sin (p.theta (net.fromBus e) - p.theta (net.toBus e))) ^ 2
        = p.vMag (net.fromBus e) ^ 2 * p.vMag (net.toBus e) ^ 2 *
            (Real.cos (p.theta (net.fromBus e) - p.theta (net.toBus e)) ^ 2 +
              Real.sin (p.theta (net.fromBus e) - p.theta (net.toBus e)) ^ 2) := by ring
    _ = p.vMag (net.fromBus e) ^ 2 * p.vMag (net.toBus e) ^ 2 := by rw [hcs, mul_one]

end Pointwise

section Objective
variable {B E G : Type*} [Fintype G]

/-- Total generation cost objective $\sum_{\ell \in \mathcal{G}} F_\ell(P_\ell^g)$. -/
def objective (net : PowerNetwork B E G) (pGen : G → ℝ) : ℝ :=
  ∑ g : G, net.cost g (pGen g)

/-- Definitional formula for `PowerNetwork.objective`. -/
lemma objective_def (net : PowerNetwork B E G) (pGen : G → ℝ) :
    net.objective pGen = ∑ g : G, net.cost g (pGen g) := by rfl

/-- Objective preservation under `PowerNetwork.liftPolar`. -/
theorem objective_liftPolar (net : PowerNetwork B E G) (p : PolarPoint B G) :
    net.objective (net.liftPolar p).pGen = net.objective p.pGen := by
  rw [liftPolar_pGen]

end Objective

section Formulations
variable {B E G : Type*} [Fintype E] [Fintype G] [DecidableEq B]

/-- Active power balance at bus $k$ for a lifted point `x`. -/
def ActiveBalance (net : PowerNetwork B E G) (x : LiftedPoint B E G) (k : B) : Prop :=
  (∑ e : E, ((if net.fromBus e = k then x.pFrom e else 0) +
      (if net.toBus e = k then x.pTo e else 0))) =
    (∑ g : G, if net.genBus g = k then x.pGen g else 0) - net.pLoad k

/-- Reactive power balance at bus $k$ for a lifted point `x`. -/
def ReactiveBalance (net : PowerNetwork B E G) (x : LiftedPoint B E G) (k : B) : Prop :=
  (∑ e : E, ((if net.fromBus e = k then x.qFrom e else 0) +
      (if net.toBus e = k then x.qTo e else 0))) =
    (∑ g : G, if net.genBus g = k then x.qGen g else 0) - net.qLoad k

lemma activeBalance_iff (net : PowerNetwork B E G) (x : LiftedPoint B E G) (k : B) :
    net.ActiveBalance x k ↔
      (∑ e : E, ((if net.fromBus e = k then x.pFrom e else 0) +
          (if net.toBus e = k then x.pTo e else 0))) =
        (∑ g : G, if net.genBus g = k then x.pGen g else 0) - net.pLoad k := by rfl

lemma reactiveBalance_iff (net : PowerNetwork B E G) (x : LiftedPoint B E G) (k : B) :
    net.ReactiveBalance x k ↔
      (∑ e : E, ((if net.fromBus e = k then x.qFrom e else 0) +
          (if net.toBus e = k then x.qTo e else 0))) =
        (∑ g : G, if net.genBus g = k then x.qGen g else 0) - net.qLoad k := by rfl

/-- Feasibility for the polar ACOPF formulation, imposing power balance, complex polar power
flows, generator active/reactive bounds, bus voltage magnitude limits, branch angle-difference
limits, and apparent-power thermal limits. -/
def IsAcopfFeasible (net : PowerNetwork B E G) (p : PolarPoint B G) : Prop :=
  let x := net.liftPolar p
  (∀ k : B, net.ActiveBalance x k) ∧
  (∀ k : B, net.ReactiveBalance x k) ∧
  (∀ g : G, net.pMin g ≤ p.pGen g ∧ p.pGen g ≤ net.pMax g ∧
    net.qMin g ≤ p.qGen g ∧ p.qGen g ≤ net.qMax g) ∧
  (∀ k : B, net.vMin k ≤ p.vMag k ∧ p.vMag k ≤ net.vMax k) ∧
  (∀ e : E, |p.theta (net.fromBus e) - p.theta (net.toBus e)| ≤ net.angleLimit e) ∧
  (∀ e : E, max (x.pFrom e ^ 2 + x.qFrom e ^ 2) (x.pTo e ^ 2 + x.qTo e ^ 2) ≤
    net.thermalLimit e ^ 2)

/-- Feasibility for the linearly constrained base model $M_0$, comprising active/reactive power
balance, linearized power flows, generator operational limits, and squared voltage bounds. -/
def IsBaseFeasible (net : PowerNetwork B E G) (x : LiftedPoint B E G) : Prop :=
  (∀ k : B, net.ActiveBalance x k) ∧
  (∀ k : B, net.ReactiveBalance x k) ∧
  (∀ e : E,
    x.pFrom e = (net.branch e).flowPFrom (x.vSq (net.fromBus e)) (x.c e) (x.s e) ∧
    x.pTo e = (net.branch e).flowPTo (x.vSq (net.toBus e)) (x.c e) (x.s e) ∧
    x.qFrom e = (net.branch e).flowQFrom (x.vSq (net.fromBus e)) (x.c e) (x.s e) ∧
    x.qTo e = (net.branch e).flowQTo (x.vSq (net.toBus e)) (x.c e) (x.s e)) ∧
  (∀ g : G, net.pMin g ≤ x.pGen g ∧ x.pGen g ≤ net.pMax g ∧
    net.qMin g ≤ x.qGen g ∧ x.qGen g ≤ net.qMax g) ∧
  (∀ k : B, net.vMin k ^ 2 ≤ x.vSq k ∧ x.vSq k ≤ net.vMax k ^ 2)

/-- Feasibility for the Jabr second-order cone relaxation: base linear constraints $M_0$,
branch thermal limits, and Jabr rotated-cone inequalities
$c_{km}^2 + s_{km}^2 \le v_k^{(2)} v_m^{(2)}$. -/
def IsJabrFeasible (net : PowerNetwork B E G) (x : LiftedPoint B E G) : Prop :=
  net.IsBaseFeasible x ∧
  (∀ e : E, max (x.pFrom e ^ 2 + x.qFrom e ^ 2) (x.pTo e ^ 2 + x.qTo e ^ 2) ≤
    net.thermalLimit e ^ 2) ∧
  (∀ e : E, x.c e ^ 2 + x.s e ^ 2 ≤ x.vSq (net.fromBus e) * x.vSq (net.toBus e))

/-- Feasibility for the $i^{(2)}$ second-order cone relaxation: base linear constraints $M_0$,
branch thermal limits, the linear squared-current definition, nonnegativity $i_{km}^{(2)} \ge 0$,
rotated-cone inequalities $P_{km}^2 + Q_{km}^2 \le v_k^{(2)} i_{km}^{(2)}$, and any specified
upper bounds `currentSqLimit`. -/
def IsI2Feasible (net : PowerNetwork B E G) (x : LiftedPoint B E G) (i2 : E → ℝ) : Prop :=
  net.IsBaseFeasible x ∧
  (∀ e : E, max (x.pFrom e ^ 2 + x.qFrom e ^ 2) (x.pTo e ^ 2 + x.qTo e ^ 2) ≤
    net.thermalLimit e ^ 2) ∧
  (∀ e : E, i2 e = net.i2Val x e) ∧
  (∀ e : E, 0 ≤ i2 e) ∧
  (∀ e : E, x.pFrom e ^ 2 + x.qFrom e ^ 2 ≤ x.vSq (net.fromBus e) * i2 e) ∧
  (∀ e : E, ∀ H : ℝ, net.currentSqLimit e = some H → i2 e ≤ H)

lemma isAcopfFeasible_iff (net : PowerNetwork B E G) (p : PolarPoint B G) :
    net.IsAcopfFeasible p ↔
      (∀ k : B, net.ActiveBalance (net.liftPolar p) k) ∧
      (∀ k : B, net.ReactiveBalance (net.liftPolar p) k) ∧
      (∀ g : G, net.pMin g ≤ p.pGen g ∧ p.pGen g ≤ net.pMax g ∧
        net.qMin g ≤ p.qGen g ∧ p.qGen g ≤ net.qMax g) ∧
      (∀ k : B, net.vMin k ≤ p.vMag k ∧ p.vMag k ≤ net.vMax k) ∧
      (∀ e : E, |p.theta (net.fromBus e) - p.theta (net.toBus e)| ≤ net.angleLimit e) ∧
      (∀ e : E, max ((net.liftPolar p).pFrom e ^ 2 + (net.liftPolar p).qFrom e ^ 2)
          ((net.liftPolar p).pTo e ^ 2 + (net.liftPolar p).qTo e ^ 2) ≤
        net.thermalLimit e ^ 2) := by rfl

lemma isBaseFeasible_iff (net : PowerNetwork B E G) (x : LiftedPoint B E G) :
    net.IsBaseFeasible x ↔
      (∀ k : B, net.ActiveBalance x k) ∧
      (∀ k : B, net.ReactiveBalance x k) ∧
      (∀ e : E,
        x.pFrom e = (net.branch e).flowPFrom (x.vSq (net.fromBus e)) (x.c e) (x.s e) ∧
        x.pTo e = (net.branch e).flowPTo (x.vSq (net.toBus e)) (x.c e) (x.s e) ∧
        x.qFrom e = (net.branch e).flowQFrom (x.vSq (net.fromBus e)) (x.c e) (x.s e) ∧
        x.qTo e = (net.branch e).flowQTo (x.vSq (net.toBus e)) (x.c e) (x.s e)) ∧
      (∀ g : G, net.pMin g ≤ x.pGen g ∧ x.pGen g ≤ net.pMax g ∧
        net.qMin g ≤ x.qGen g ∧ x.qGen g ≤ net.qMax g) ∧
      (∀ k : B, net.vMin k ^ 2 ≤ x.vSq k ∧ x.vSq k ≤ net.vMax k ^ 2) := by rfl

lemma isJabrFeasible_iff (net : PowerNetwork B E G) (x : LiftedPoint B E G) :
    net.IsJabrFeasible x ↔
      net.IsBaseFeasible x ∧
      (∀ e : E, max (x.pFrom e ^ 2 + x.qFrom e ^ 2) (x.pTo e ^ 2 + x.qTo e ^ 2) ≤
        net.thermalLimit e ^ 2) ∧
      (∀ e : E, x.c e ^ 2 + x.s e ^ 2 ≤ x.vSq (net.fromBus e) * x.vSq (net.toBus e)) := by rfl

lemma isI2Feasible_iff (net : PowerNetwork B E G) (x : LiftedPoint B E G) (i2 : E → ℝ) :
    net.IsI2Feasible x i2 ↔
      net.IsBaseFeasible x ∧
      (∀ e : E, max (x.pFrom e ^ 2 + x.qFrom e ^ 2) (x.pTo e ^ 2 + x.qTo e ^ 2) ≤
        net.thermalLimit e ^ 2) ∧
      (∀ e : E, i2 e = net.i2Val x e) ∧
      (∀ e : E, 0 ≤ i2 e) ∧
      (∀ e : E, x.pFrom e ^ 2 + x.qFrom e ^ 2 ≤ x.vSq (net.fromBus e) * i2 e) ∧
      (∀ e : E, ∀ H : ℝ, net.currentSqLimit e = some H → i2 e ≤ H) := by rfl

/-- The Jabr relaxation is a valid relaxation of polar ACOPF (preserving the objective value)
whenever lower voltage limits are nonnegative ($V_k^{\min} \ge 0$). -/
theorem isJabrFeasible_liftPolar {net : PowerNetwork B E G}
    (hvMin : ∀ k : B, 0 ≤ net.vMin k) {p : PolarPoint B G} (hp : net.IsAcopfFeasible p) :
    net.IsJabrFeasible (net.liftPolar p) := by
  rw [isAcopfFeasible_iff] at hp
  rcases hp with ⟨hact, hreact, hgen, hv, _, htherm⟩
  rw [isJabrFeasible_iff, isBaseFeasible_iff]
  refine ⟨⟨hact, hreact, ?_, hgen, ?_⟩, htherm, fun e ↦ le_of_eq (net.liftPolar_jabr_eq p e)⟩
  · intro e
    have hfrom := (net.branch e).complexPowerFrom_polar (p.vMag (net.fromBus e))
      (p.vMag (net.toBus e)) (p.theta (net.fromBus e)) (p.theta (net.toBus e))
    have hto := (net.branch e).complexPowerTo_polar (p.vMag (net.fromBus e))
      (p.vMag (net.toBus e)) (p.theta (net.fromBus e)) (p.theta (net.toBus e))
    exact ⟨hfrom.1, hto.1, hfrom.2, hto.2⟩
  · intro k
    have hk := hv k
    have h0 : 0 ≤ p.vMag k := le_trans (hvMin k) hk.1
    rw [liftPolar_vSq]
    exact ⟨by nlinarith [hvMin k, hk.1], by nlinarith [h0, hk.2]⟩

/-- Every polar ACOPF feasible point lifts to an $i^{(2)}$-feasible point (preserving the objective
value) whenever $V_k^{\min} \ge 0$ and any active `currentSqLimit` upper bound $H_e$ is valid for
polar ACOPF (in particular, $H_e \ge U_e^2 / (V_k^{\min})^2$ when $V_k^{\min} > 0$, or
`currentSqLimit e = none`). -/
theorem isI2Feasible_liftPolar {net : PowerNetwork B E G}
    (hvMin : ∀ k : B, 0 ≤ net.vMin k) {p : PolarPoint B G} (hp : net.IsAcopfFeasible p)
    (hcur : ∀ e : E, ∀ H : ℝ, net.currentSqLimit e = some H → net.polarCurrentSq p e ≤ H) :
    net.IsI2Feasible (net.liftPolar p) (net.polarCurrentSq p) := by
  have hjabr := net.isJabrFeasible_liftPolar hvMin hp
  rw [isJabrFeasible_iff] at hjabr
  rw [isI2Feasible_iff]
  refine ⟨hjabr.1, hjabr.2.1, ?_, ?_, ?_, hcur⟩
  · intro e
    rw [polarCurrentSq_def, i2Val_def]
    exact (net.branch e).normSq_branchCurrent_eq_i2Expr (p.vMag (net.fromBus e))
      (p.vMag (net.toBus e)) (p.theta (net.fromBus e)) (p.theta (net.toBus e))
  · intro e
    rw [polarCurrentSq_def]
    exact Complex.normSq_nonneg _
  · intro e
    have hfund := (net.branch e).fundamental_power_eq (p.vMag (net.fromBus e))
      (p.vMag (net.toBus e)) (p.theta (net.fromBus e)) (p.theta (net.toBus e))
    exact le_of_eq hfund

/-- Automatic ACOPF validity of the thermal-derived squared-current bound
$H_e = U_e^2 / (V_k^{\min})^2$ whenever $V_k^{\min} > 0$. -/
theorem polarCurrentSq_le_thermal_div_vMin_sq {net : PowerNetwork B E G}
    {p : PolarPoint B G} (hp : net.IsAcopfFeasible p) {e : E}
    (hvpos : 0 < net.vMin (net.fromBus e)) :
    net.polarCurrentSq p e ≤ net.thermalLimit e ^ 2 / net.vMin (net.fromBus e) ^ 2 := by
  rw [isAcopfFeasible_iff] at hp
  have hfund := (net.branch e).fundamental_power_eq (p.vMag (net.fromBus e))
    (p.vMag (net.toBus e)) (p.theta (net.fromBus e)) (p.theta (net.toBus e))
  have hth : ((net.liftPolar p).pFrom e ^ 2 + (net.liftPolar p).qFrom e ^ 2) ≤
      net.thermalLimit e ^ 2 := le_trans (le_max_left _ _) (hp.2.2.2.2.2 e)
  have hvk : net.vMin (net.fromBus e) ≤ p.vMag (net.fromBus e) := (hp.2.2.2.1 (net.fromBus e)).1
  have hvsq_pos : 0 < net.vMin (net.fromBus e) ^ 2 := sq_pos_of_pos hvpos
  have hvsq_le : net.vMin (net.fromBus e) ^ 2 ≤ p.vMag (net.fromBus e) ^ 2 := by nlinarith
  have hi2_nn : 0 ≤ net.polarCurrentSq p e := by
    rw [polarCurrentSq_def]; exact Complex.normSq_nonneg _
  rw [le_div_iff₀ hvsq_pos]
  calc
    net.polarCurrentSq p e * net.vMin (net.fromBus e) ^ 2
        ≤ net.polarCurrentSq p e * p.vMag (net.fromBus e) ^ 2 :=
          mul_le_mul_of_nonneg_left hvsq_le hi2_nn
    _ = (net.liftPolar p).pFrom e ^ 2 + (net.liftPolar p).qFrom e ^ 2 := by
          rw [mul_comm]; exact hfund.symm
    _ ≤ net.thermalLimit e ^ 2 := hth

end Formulations

end PowerNetwork

/-! ### Counterexample for Off-Diagonal Reactive Power Flow Signs -/

/-- Counterexample showing that flipping the off-diagonal reactive-flow signs to
$Q_{km}^{\mathrm{alt}} = -B_{kk} v_k^{(2)} + B_{km} c_{km} - G_{km} s_{km}$ breaks the
complex power identity $P_{km}^2 + Q_{km}^2 = v_k^{(2)} i_{km}^{(2)}$: on a lossless simple
line ($r = 0, x = 1$, so $g = 0, b = -1, \tau = 1, \sigma = 0, y^{\mathrm{sh}} = 0$) at flat
voltages $V_k = V_m = 1$ ($\theta_k = \theta_m = 0$), one has $Q_{km}^{\mathrm{alt}} = 2$ and
$P_{km}^2 + (Q_{km}^{\mathrm{alt}})^2 = 4 > 0 = v_k^{(2)} i_{km}^{(2)}$, whereas the exact
flow `PiBranch.flowQFrom` gives $0$ and satisfies $P_{km}^2 + Q_{km}^2 = v_k^{(2)} i_{km}^{(2)}$.
-/
theorem paper_reactive_flow_violates_fundamental_eq :
    let br := PiBranch.simpleLine 0 1
    let vk2 : ℝ := 1
    let vm2 : ℝ := 1
    let c : ℝ := 1
    let s : ℝ := 0
    let pFrom := br.flowPFrom vk2 c s
    let qFromPaper := -br.bFrom * vk2 + br.bFromTo * c - br.gFromTo * s
    let i2 := br.i2Expr vk2 vm2 c s
    c ^ 2 + s ^ 2 = vk2 * vm2 ∧
    0 ≤ i2 ∧
    vk2 * i2 < pFrom ^ 2 + qFromPaper ^ 2 ∧
    br.flowQFrom vk2 c s = 0 ∧
    pFrom ^ 2 + br.flowQFrom vk2 c s ^ 2 = vk2 * i2 := by
  dsimp only
  have hi2 : (PiBranch.simpleLine 0 1).i2Expr 1 1 1 0 = 0 := by
    rw [PiBranch.simpleLine_i2Expr (by norm_num)]
    norm_num
  rw [hi2]
  simp only [PiBranch.flowPFrom_apply, PiBranch.flowQFrom_apply, PiBranch.gFrom_eq,
    PiBranch.bFrom_eq, PiBranch.gFromTo_eq, PiBranch.bFromTo_eq,
    PiBranch.simpleLine_g, PiBranch.simpleLine_b, PiBranch.simpleLine_gSh,
    PiBranch.simpleLine_bSh, PiBranch.simpleLine_tap, PiBranch.simpleLine_shift,
    Real.cos_zero, Real.sin_zero]
  norm_num

end Papers.arxiv_2403_08800
