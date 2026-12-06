module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjiang Lei, Xiaqiu Wu, Ki-Hong Park,
   Gaofeng Pan, "3D Trajectory Design for Energy-constrained Aerial CRNs Under Probabilistic LoS
   Channel", arXiv:2406.01313 (v1), https://arxiv.org/abs/2406.01313v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2406_01313.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# System Model and Problem Formulation for Aerial Cognitive Radio Networks

This module formalizes Sections II and III of *3D Trajectory Design for Energy-constrained Aerial
CRNs Under Probabilistic LoS Channel* (`arXiv:2406.01313v1`) under standard Lean axioms, together
with a concrete feasible domain witness built from the simulation parameters of Table II.

## Main declarations

- Re-exports `SystemParams`, `SystemParams.deltaT`, `SystemParams.gamma`, `SystemParams.Physical`,
  `CRNState`, `elevationAngle`, `losProb`, `nlosProb`, `dist3D`, `losChannelGain`,
  `nlosChannelGain`, `losRate`, `nlosRate`, `expectedSlotRate`, `slotRateLB`, `sumSlotRateLB`,
  `avgRateLB`, `avgExpectedRate`, `horPropPower`, `verPropPower`, `interferenceAtPU`,
  `IsFeasibleP0`, `IsFeasibleP0Literal`, `TrajAvoidsUsers` from `Defs.lean`, together with
  definitional unfolding, positivity, monotonicity, and conservativeness lemmas.
- `IsFeasibleP0.avgRateLB_le_upperBound`: global rate upper bound under physical parameters.
- `table1Params`, `table1HoverState`, `exists_table1_feasible_p0`: non-vacuous Table-II-based
  witness satisfying physical validity, both feasibility formulations, user avoidance, and
  strictly positive average rate lower bound.

## Source correspondence

- `arXiv:2406.01313v1`, `double.tex`: Sections II–III,
  eqs. `(1a)`–`(10m)`, Figure 1, and
  Table II (*List of Simulation Parameters*).

## Formalization Notes

- Compiled equations `(10g)` and `(10k)` (`double.tex:471, 475`)
  place norms/absolute values on the LHS against velocity; `IsFeasibleP0` uses the repaired
  signed kinematic updates while `IsFeasibleP0Literal` preserves the literal norm/abs forms
  refuted in `ErrataCounterexamples.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_01313

/-! ### 1. System Parameters and Physical Validity Lemmas -/

/-- Positivity of `SystemParams.deltaT` when `1 ≤ sys.N` and `0 < sys.T`. -/
theorem SystemParams.deltaT_pos {R : ℕ} (sys : SystemParams R)
    (hN : 1 ≤ sys.N) (hT : 0 < sys.T) : 0 < sys.deltaT := by
  rw [SystemParams.deltaT_def]
  have hN_pos : (0 : ℝ) < sys.N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  exact div_pos hT hN_pos

/-- Nonnegativity of `SystemParams.gamma` when `0 ≤ sys.rho0` and `0 < sys.sigmaSq`. -/
theorem SystemParams.gamma_nonneg {R : ℕ} (sys : SystemParams R)
    (hr : 0 ≤ sys.rho0) (hs : 0 < sys.sigmaSq) : 0 ≤ sys.gamma := by
  rw [SystemParams.gamma_def]
  exact div_nonneg hr hs.le

/-- Equivalence expanding `SystemParams.Physical` into its field conjunction. -/
theorem SystemParams.Physical_iff {R : ℕ} (sys : SystemParams R) :
    sys.Physical ↔
      1 ≤ sys.N ∧ 0 < sys.T ∧ 0 < sys.a ∧ 0 < sys.b ∧ 0 ≤ sys.rho0 ∧ 0 < sys.sigmaSq ∧
      0 ≤ sys.mu ∧ 1 ≤ sys.alphaL ∧ sys.alphaL ≤ sys.alphaN ∧ 0 ≤ sys.pBMax ∧ 0 ≤ sys.pBAve ∧
      0 ≤ sys.gammaThresh ∧ 0 ≤ sys.p0 ∧ 0 ≤ sys.p1 ∧ 0 < sys.uTip ∧ 0 ≤ sys.d0 ∧
      0 ≤ sys.rhoAir ∧ 0 ≤ sys.sRotor ∧ 0 ≤ sys.aDisc ∧ 0 < sys.v0 ∧ 0 ≤ sys.weight ∧
      0 < sys.hMin ∧ sys.hMin ≤ sys.hMax ∧ 0 ≤ sys.vMax ∧ 0 ≤ sys.vZMax ∧ 0 ≤ sys.aMax ∧
      0 ≤ sys.pHorAve ∧ 0 ≤ sys.pVerAve := by
  constructor
  · intro h
    exact ⟨h.one_le_N, h.T_pos, h.a_pos, h.b_pos, h.rho0_nonneg, h.sigmaSq_pos, h.mu_nonneg,
      h.one_le_alphaL, h.alphaL_le_alphaN, h.pBMax_nonneg, h.pBAve_nonneg, h.gammaThresh_nonneg,
      h.p0_nonneg, h.p1_nonneg, h.uTip_pos, h.d0_nonneg, h.rhoAir_nonneg, h.sRotor_nonneg,
      h.aDisc_nonneg, h.v0_pos, h.weight_nonneg, h.hMin_pos, h.hMin_le_hMax, h.vMax_nonneg,
      h.vZMax_nonneg, h.aMax_nonneg, h.pHorAve_nonneg, h.pVerAve_nonneg⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩

/-- Positivity of `deltaT` under `SystemParams.Physical`. -/
theorem SystemParams.Physical.deltaT_pos {R : ℕ} {sys : SystemParams R} (h : sys.Physical) :
    0 < sys.deltaT :=
  sys.deltaT_pos h.one_le_N h.T_pos

/-- Nonnegativity of `gamma` under `SystemParams.Physical`. -/
theorem SystemParams.Physical.gamma_nonneg {R : ℕ} {sys : SystemParams R} (h : sys.Physical) :
    0 ≤ sys.gamma :=
  sys.gamma_nonneg h.rho0_nonneg h.sigmaSq_pos

/-- Positivity of `(sys.N : ℝ)` under `SystemParams.Physical`. -/
theorem SystemParams.Physical.N_pos_real {R : ℕ} {sys : SystemParams R} (h : sys.Physical) :
    (0 : ℝ) < sys.N := by
  exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one h.one_le_N

/-- Positivity of `alphaL` under `SystemParams.Physical`. -/
theorem SystemParams.Physical.alphaL_pos {R : ℕ} {sys : SystemParams R} (h : sys.Physical) :
    0 < sys.alphaL :=
  lt_of_lt_of_le zero_lt_one h.one_le_alphaL

/-- Positivity of `alphaN` under `SystemParams.Physical`. -/
theorem SystemParams.Physical.alphaN_pos {R : ℕ} {sys : SystemParams R} (h : sys.Physical) :
    0 < sys.alphaN :=
  lt_of_lt_of_le h.alphaL_pos h.alphaL_le_alphaN

/-! ### 2. Channel Gain Properties -/

/-- Nonnegativity of `losChannelGain`. -/
theorem losChannelGain_nonneg {R : ℕ} (sys : SystemParams R)
    (hr : 0 ≤ sys.rho0) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ losChannelGain sys d := by
  rw [losChannelGain_def]
  exact mul_nonneg hr (Real.rpow_nonneg hd _)

/-- Nonnegativity of `nlosChannelGain`. -/
theorem nlosChannelGain_nonneg {R : ℕ} (sys : SystemParams R)
    (hm : 0 ≤ sys.mu) (hr : 0 ≤ sys.rho0) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ nlosChannelGain sys d := by
  rw [nlosChannelGain_def]
  exact mul_nonneg (mul_nonneg hm hr) (Real.rpow_nonneg hd _)

/-! ### 3. Key Properties of Channel, Rate, and Propulsion Functions -/

/-- Strict positivity of `losProb` for `0 ≤ a`. -/
theorem losProb_pos {a b theta : ℝ} (ha : 0 ≤ a) : 0 < losProb a b theta := by
  rw [losProb_def]
  have hpos : 0 < 1 + a * Real.exp (-b * (theta - a)) := by positivity
  exact inv_pos.mpr hpos

/-- `losProb a b theta ≤ 1` for `0 ≤ a`. -/
theorem losProb_le_one {a b theta : ℝ} (ha : 0 ≤ a) : losProb a b theta ≤ 1 := by
  rw [losProb_def]
  have hge : 1 ≤ 1 + a * Real.exp (-b * (theta - a)) := by
    have : 0 ≤ a * Real.exp (-b * (theta - a)) := by positivity
    linarith
  exact inv_le_one_of_one_le₀ hge

/-- Strict upper bound `losProb a b theta < 1` for `0 < a`. -/
theorem losProb_lt_one {a b theta : ℝ} (ha : 0 < a) : losProb a b theta < 1 := by
  rw [losProb_def]
  have hgt : 1 < 1 + a * Real.exp (-b * (theta - a)) := by
    have : 0 < a * Real.exp (-b * (theta - a)) := by positivity
    linarith
  exact inv_lt_one_of_one_lt₀ hgt

/-- Sum identity `losProb + nlosProb = 1`. -/
@[simp]
theorem losProb_add_nlosProb (a b theta : ℝ) :
    losProb a b theta + nlosProb a b theta = 1 := by
  rw [nlosProb_def]
  ring

/-- Nonnegativity of `nlosProb` for `0 ≤ a`. -/
theorem nlosProb_nonneg {a b theta : ℝ} (ha : 0 ≤ a) : 0 ≤ nlosProb a b theta := by
  rw [nlosProb_def]
  linarith [losProb_le_one (b := b) (theta := theta) ha]

/-- Strict positivity of `nlosProb` for `0 < a`. -/
theorem nlosProb_pos {a b theta : ℝ} (ha : 0 < a) : 0 < nlosProb a b theta := by
  rw [nlosProb_def]
  linarith [losProb_lt_one (b := b) (theta := theta) ha]

/-- Strict upper bound `nlosProb a b theta < 1` for `0 ≤ a`. -/
theorem nlosProb_lt_one {a b theta : ℝ} (ha : 0 ≤ a) : nlosProb a b theta < 1 := by
  rw [nlosProb_def]
  linarith [losProb_pos (b := b) (theta := theta) ha]

/-- Exponential-reciprocal representation of `losProb` used in `(16b)`. -/
theorem losProb_eq_inv (a b theta : ℝ) :
    losProb a b theta = (1 + a * Real.exp (a * b) * Real.exp (-b * theta))⁻¹ := by
  rw [losProb_def]
  congr 1
  have hexp : Real.exp (-b * (theta - a)) = Real.exp (a * b) * Real.exp (-b * theta) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- Exponential-reciprocal representation of `nlosProb` used in `(16d)` for
`0 < a`. -/
theorem nlosProb_eq_inv {a b theta : ℝ} (ha : 0 < a) :
    nlosProb a b theta = (1 + a⁻¹ * Real.exp (-a * b) * Real.exp (b * theta))⁻¹ := by
  rw [nlosProb_def, losProb_def]
  set u := a * Real.exp (-b * (theta - a))
  have hu : 0 < u := mul_pos ha (Real.exp_pos _)
  have h1u : 0 < 1 + u := by linarith
  have hinv : a⁻¹ * Real.exp (-a * b) * Real.exp (b * theta) = u⁻¹ := by
    have hexp : Real.exp (b * theta - a * b) = Real.exp (-a * b) * Real.exp (b * theta) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [u, mul_inv_rev, ← Real.exp_neg]
    have hexp2 : -(-b * (theta - a)) = b * theta - a * b := by ring
    rw [hexp2, hexp]
    ring
  rw [hinv]
  field_simp [hu.ne', h1u.ne']
  ring

/-- Strict monotonicity of `losProb a b` in elevation angle `θ` for `0 < a` and `0 < b`. -/
theorem losProb_strictMono {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMono (losProb a b) := by
  intro t₁ t₂ ht
  rw [losProb_def, losProb_def]
  have h1 : 0 < 1 + a * Real.exp (-b * (t₂ - a)) := by positivity
  have hexp : Real.exp (-b * (t₂ - a)) < Real.exp (-b * (t₁ - a)) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hlt : 1 + a * Real.exp (-b * (t₂ - a)) < 1 + a * Real.exp (-b * (t₁ - a)) := by
    linarith [mul_lt_mul_of_pos_left hexp ha]
  exact inv_strictAnti₀ h1 hlt

/-- Strict antitonicity of `nlosProb a b` in elevation angle `θ` for `0 < a` and `0 < b`. -/
theorem nlosProb_strictAnti {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictAnti (nlosProb a b) := by
  intro t₁ t₂ ht
  rw [nlosProb_def, nlosProb_def]
  linarith [losProb_strictMono ha hb ht]

/-- Nonnegativity of `elevationAngle` when `0 ≤ z`. -/
theorem elevationAngle_nonneg {z : ℝ} (hz : 0 ≤ z) (q w : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ elevationAngle z q w := by
  rw [elevationAngle_def]
  have hdiv : 0 ≤ z / ‖q - w‖ := div_nonneg hz (norm_nonneg _)
  have harc : 0 ≤ Real.arctan (z / ‖q - w‖) := Real.arctan_nonneg.mpr hdiv
  have hpi : 0 ≤ 180 / Real.pi := div_nonneg (by norm_num) Real.pi_pos.le
  exact mul_nonneg hpi harc

/-- Strict upper bound `elevationAngle z q w < 90`. -/
theorem elevationAngle_lt_ninety (z : ℝ) (q w : EuclideanSpace ℝ (Fin 2)) :
    elevationAngle z q w < 90 := by
  rw [elevationAngle_def]
  have h1 : Real.arctan (z / ‖q - w‖) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hpi : 0 < 180 / Real.pi := div_pos (by norm_num) Real.pi_pos
  have h2 := mul_lt_mul_of_pos_left h1 hpi
  have h90 : (180 / Real.pi) * (Real.pi / 2) = 90 := by
    have hne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    norm_num
  linarith

/-- Nonnegativity of `dist3D`. -/
theorem dist3D_nonneg (z : ℝ) (q w : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ dist3D z q w := by
  rw [dist3D_def]
  exact Real.sqrt_nonneg _

/-- Strict positivity of `dist3D` when `0 < z`. -/
theorem dist3D_pos_of_z_pos {z : ℝ} (hz : 0 < z) (q w : EuclideanSpace ℝ (Fin 2)) :
    0 < dist3D z q w := by
  rw [dist3D_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Vertical coordinate lower bound `z ≤ dist3D z q w` for `0 ≤ z`. -/
theorem z_le_dist3D {z : ℝ} (hz : 0 ≤ z) (q w : EuclideanSpace ℝ (Fin 2)) :
    z ≤ dist3D z q w := by
  rw [dist3D_def]
  calc
    z = Real.sqrt (z ^ 2) := (Real.sqrt_sq hz).symm
    _ ≤ Real.sqrt (z ^ 2 + ‖q - w‖ ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- Zero transmit power gives zero `losRate`. -/
@[simp]
theorem losRate_zero {R : ℕ} (sys : SystemParams R) (d : ℝ) :
    losRate sys 0 d = 0 := by
  simp [losRate_def]

/-- Zero transmit power gives zero `nlosRate`. -/
@[simp]
theorem nlosRate_zero {R : ℕ} (sys : SystemParams R) (d : ℝ) :
    nlosRate sys 0 d = 0 := by
  simp [nlosRate_def]

/-- Nonnegativity of `losRate`. -/
theorem losRate_nonneg {R : ℕ} (sys : SystemParams R) {pB d : ℝ}
    (hp : 0 ≤ pB) (hg : 0 ≤ sys.gamma) (hd : 0 ≤ d) : 0 ≤ losRate sys pB d := by
  rw [losRate_def]
  apply Real.logb_nonneg (by norm_num)
  have hd_pow : 0 ≤ d ^ sys.alphaL := Real.rpow_nonneg hd _
  have : 0 ≤ pB * sys.gamma / d ^ sys.alphaL := div_nonneg (mul_nonneg hp hg) hd_pow
  linarith

/-- Nonnegativity of `nlosRate`. -/
theorem nlosRate_nonneg {R : ℕ} (sys : SystemParams R) {pB d : ℝ}
    (hp : 0 ≤ pB) (hg : 0 ≤ sys.gamma) (hm : 0 ≤ sys.mu) (hd : 0 ≤ d) :
    0 ≤ nlosRate sys pB d := by
  rw [nlosRate_def]
  apply Real.logb_nonneg (by norm_num)
  have hd_pow : 0 ≤ d ^ sys.alphaN := Real.rpow_nonneg hd _
  have : 0 ≤ pB * sys.gamma * sys.mu / d ^ sys.alphaN :=
    div_nonneg (mul_nonneg (mul_nonneg hp hg) hm) hd_pow
  linarith

/-- Zero transmit power gives zero `slotRateLB`. -/
@[simp]
theorem slotRateLB_zero {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    {r : Fin R} {n : Fin sys.N} (hp : s.pB n = 0) : slotRateLB sys s r n = 0 := by
  simp [slotRateLB_def, show s.pB n = 0 from hp]

/-- Nonnegativity of `slotRateLB`. -/
theorem slotRateLB_nonneg {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (ha : 0 ≤ sys.a) (hg : 0 ≤ sys.gamma) {r : Fin R} {n : Fin sys.N}
    (hp : 0 ≤ s.pB n) : 0 ≤ slotRateLB sys s r n := by
  rw [slotRateLB_def]
  exact mul_nonneg (losProb_pos ha).le
    (losRate_nonneg sys hp hg (dist3D_nonneg (s.zB n) (s.qB n) (sys.wU r)))

/-- `slotRateLB` is bounded above by `expectedSlotRate`. -/
theorem slotRateLB_le_expectedSlotRate {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (ha : 0 ≤ sys.a) (hg : 0 ≤ sys.gamma) (hm : 0 ≤ sys.mu) {r : Fin R} {n : Fin sys.N}
    (hp : 0 ≤ s.pB n) : slotRateLB sys s r n ≤ expectedSlotRate sys s r n := by
  rw [slotRateLB_def, expectedSlotRate_def]
  have hn : 0 ≤ nlosProb sys.a sys.b (s.thetaBU r n) *
      nlosRate sys (s.pB n) (dist3D (s.zB n) (s.qB n) (sys.wU r)) :=
    mul_nonneg (nlosProb_nonneg ha) (nlosRate_nonneg sys hp hg hm (dist3D_nonneg _ _ _))
  linarith

/-- `avgRateLB` is bounded above by `avgExpectedRate`. -/
theorem avgRateLB_le_avgExpectedRate {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (ha : 0 ≤ sys.a) (hg : 0 ≤ sys.gamma) (hm : 0 ≤ sys.mu)
    (halpha : ∀ r n, 0 ≤ s.alpha r n) (hp : ∀ n, 0 ≤ s.pB n) :
    avgRateLB sys s ≤ avgExpectedRate sys s := by
  rw [avgRateLB_def, avgExpectedRate_def]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro n _
  rw [sumSlotRateLB_def]
  apply Finset.sum_le_sum
  intro r _
  exact mul_le_mul_of_nonneg_left
    (slotRateLB_le_expectedSlotRate sys s ha hg hm (hp n)) (halpha r n)

/-- Inner radicand in `horPropPower` is strictly positive. -/
theorem horPropPower_inner_pos {R : ℕ} (sys : SystemParams R)
    (v : EuclideanSpace ℝ (Fin 2)) :
    0 < Real.sqrt (1 + ‖v‖ ^ 4 / (4 * sys.v0 ^ 4)) - ‖v‖ ^ 2 / (2 * sys.v0 ^ 2) := by
  set u := ‖v‖ ^ 2 / (2 * sys.v0 ^ 2)
  have hu : 0 ≤ u := by positivity
  have hu2 : u ^ 2 = ‖v‖ ^ 4 / (4 * sys.v0 ^ 4) := by
    simp only [u]
    ring
  rw [← hu2]
  have hlt : u ^ 2 < 1 + u ^ 2 := lt_one_add _
  have hsq : u < Real.sqrt (1 + u ^ 2) := by
    calc
      u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu).symm
      _ < Real.sqrt (1 + u ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg u) hlt
  linarith

/-- Inner radicand in `horPropPower` is nonnegative. -/
theorem horPropPower_inner_nonneg {R : ℕ} (sys : SystemParams R)
    (v : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ Real.sqrt (1 + ‖v‖ ^ 4 / (4 * sys.v0 ^ 4)) - ‖v‖ ^ 2 / (2 * sys.v0 ^ 2) :=
  (horPropPower_inner_pos sys v).le

/-- Hovering horizontal propulsion power `horPropPower sys 0 = p0 + p1`. -/
@[simp]
theorem horPropPower_zero {R : ℕ} (sys : SystemParams R) :
    horPropPower sys 0 = sys.p0 + sys.p1 := by
  simp [horPropPower_def]

/-- Nonnegativity of `horPropPower`. -/
theorem horPropPower_nonneg {R : ℕ} (sys : SystemParams R)
    (hp0 : 0 ≤ sys.p0) (hp1 : 0 ≤ sys.p1) (hd0 : 0 ≤ sys.d0)
    (hrho : 0 ≤ sys.rhoAir) (hs : 0 ≤ sys.sRotor) (ha : 0 ≤ sys.aDisc)
    (v : EuclideanSpace ℝ (Fin 2)) : 0 ≤ horPropPower sys v := by
  rw [horPropPower_def]
  have h1 : 0 ≤ sys.p0 * (1 + 3 * ‖v‖ ^ 2 / sys.uTip ^ 2) := by positivity
  have h2 : 0 ≤ (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖v‖ ^ 3 := by
    positivity
  have h3 : 0 ≤ sys.p1 * Real.sqrt
      (Real.sqrt (1 + ‖v‖ ^ 4 / (4 * sys.v0 ^ 4)) - ‖v‖ ^ 2 / (2 * sys.v0 ^ 2)) := by
    positivity
  linarith

/-- Evaluation of `verPropPower` during ascent (`0 < vz`). -/
@[simp]
theorem verPropPower_of_pos {R : ℕ} (sys : SystemParams R) {vz : ℝ} (hv : 0 < vz) :
    verPropPower sys vz = sys.weight * vz := by
  simp [verPropPower_def, hv]

/-- Evaluation of `verPropPower` during hover or descent (`vz ≤ 0`). -/
@[simp]
theorem verPropPower_of_nonpos {R : ℕ} (sys : SystemParams R) {vz : ℝ} (hv : vz ≤ 0) :
    verPropPower sys vz = 0 := by
  simp [verPropPower_def, not_lt.mpr hv]

/-- Zero vertical velocity requires zero vertical propulsion power. -/
theorem verPropPower_zero {R : ℕ} (sys : SystemParams R) :
    verPropPower sys 0 = 0 :=
  verPropPower_of_nonpos sys le_rfl

/-- Nonnegativity of `verPropPower` for nonnegative UAV weight. -/
theorem verPropPower_nonneg {R : ℕ} (sys : SystemParams R)
    (hw : 0 ≤ sys.weight) (vz : ℝ) : 0 ≤ verPropPower sys vz := by
  rw [verPropPower_def]
  split_ifs
  · exact mul_nonneg hw (le_of_lt ‹0 < vz›)
  · exact le_rfl

/-- Positive-part representation `verPropPower sys vz = sys.weight * max vz 0`. -/
theorem verPropPower_eq_mul_max {R : ℕ} (sys : SystemParams R) (vz : ℝ) :
    verPropPower sys vz = sys.weight * max vz 0 := by
  rw [verPropPower_def]
  by_cases hv : 0 < vz
  · simp [hv, max_eq_left hv.le]
  · simp [hv, max_eq_right (not_lt.mp hv)]

/-- Zero transmit power yields zero primary user interference. -/
@[simp]
theorem interferenceAtPU_zero {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    {n : Fin sys.N} (hp : s.pB n = 0) : interferenceAtPU sys s n = 0 := by
  simp [interferenceAtPU_def, show s.pB n = 0 from hp]

/-- Nonnegativity of `interferenceAtPU`. -/
theorem interferenceAtPU_nonneg {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (ha : 0 ≤ sys.a) (hg : 0 ≤ sys.gamma) (hm : 0 ≤ sys.mu)
    {n : Fin sys.N} (hp : 0 ≤ s.pB n) : 0 ≤ interferenceAtPU sys s n := by
  rw [interferenceAtPU_def]
  have hd : 0 ≤ dist3D (s.zB n) (s.qB n) sys.wD := dist3D_nonneg _ _ _
  have hL : 0 ≤ losProb sys.a sys.b (s.thetaBD n) *
      (s.pB n * sys.gamma / dist3D (s.zB n) (s.qB n) sys.wD ^ sys.alphaL) :=
    mul_nonneg (losProb_pos ha).le
      (div_nonneg (mul_nonneg hp hg) (Real.rpow_nonneg hd _))
  have hN : 0 ≤ nlosProb sys.a sys.b (s.thetaBD n) *
      (s.pB n * sys.gamma * sys.mu / dist3D (s.zB n) (s.qB n) sys.wD ^ sys.alphaN) :=
    mul_nonneg (nlosProb_nonneg ha)
      (div_nonneg (mul_nonneg (mul_nonneg hp hg) hm) (Real.rpow_nonneg hd _))
  exact add_nonneg hL hN

/-- Upper bound on `avgRateLB` under physical parameters and feasibility bounds. -/
theorem avgRateLB_le_upperBound {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (hphys : sys.Physical)
    (halpha_nonneg : ∀ r n, 0 ≤ s.alpha r n)
    (halpha_sum : ∀ n, ∑ r : Fin R, s.alpha r n ≤ 1)
    (hpB_nonneg : ∀ n, 0 ≤ s.pB n)
    (hpB_le : ∀ n, s.pB n ≤ sys.pBMax)
    (hzB_ge : ∀ n, sys.hMin ≤ s.zB n) :
    avgRateLB sys s ≤ Real.logb 2 (1 + sys.pBMax * sys.gamma / sys.hMin ^ sys.alphaL) := by
  set U := Real.logb 2 (1 + sys.pBMax * sys.gamma / sys.hMin ^ sys.alphaL)
  have hU_nonneg : 0 ≤ U := by
    apply Real.logb_nonneg (by norm_num)
    have hnum : 0 ≤ sys.pBMax * sys.gamma :=
      mul_nonneg hphys.pBMax_nonneg hphys.gamma_nonneg
    have hden : 0 < sys.hMin ^ sys.alphaL := Real.rpow_pos_of_pos hphys.hMin_pos _
    linarith [div_nonneg hnum hden.le]
  have hslot_le : ∀ r n, slotRateLB sys s r n ≤ U := by
    intro r n
    rw [slotRateLB_def]
    have hlos_le : losProb sys.a sys.b (s.thetaBU r n) ≤ 1 :=
      losProb_le_one hphys.a_pos.le
    have hrate_nonneg : 0 ≤ losRate sys (s.pB n) (dist3D (s.zB n) (s.qB n) (sys.wU r)) :=
      losRate_nonneg sys (hpB_nonneg n) hphys.gamma_nonneg (dist3D_nonneg _ _ _)
    have hrate_le : losRate sys (s.pB n) (dist3D (s.zB n) (s.qB n) (sys.wU r)) ≤ U := by
      rw [losRate_def]
      apply Real.logb_le_logb_of_le (by norm_num)
      · have hd_nonneg : 0 ≤ dist3D (s.zB n) (s.qB n) (sys.wU r) := dist3D_nonneg _ _ _
        have hterm : 0 ≤ s.pB n * sys.gamma /
            dist3D (s.zB n) (s.qB n) (sys.wU r) ^ sys.alphaL :=
          div_nonneg (mul_nonneg (hpB_nonneg n) hphys.gamma_nonneg)
            (Real.rpow_nonneg hd_nonneg _)
        linarith
      · have hz_nonneg : 0 ≤ s.zB n := le_trans hphys.hMin_pos.le (hzB_ge n)
        have hd_ge : sys.hMin ≤ dist3D (s.zB n) (s.qB n) (sys.wU r) :=
          le_trans (hzB_ge n) (z_le_dist3D hz_nonneg _ _)
        have hpow_pos : 0 < sys.hMin ^ sys.alphaL :=
          Real.rpow_pos_of_pos hphys.hMin_pos _
        have hpow_le : sys.hMin ^ sys.alphaL ≤
            dist3D (s.zB n) (s.qB n) (sys.wU r) ^ sys.alphaL :=
          Real.rpow_le_rpow hphys.hMin_pos.le hd_ge hphys.alphaL_pos.le
        have hnum_nonneg : 0 ≤ s.pB n * sys.gamma :=
          mul_nonneg (hpB_nonneg n) hphys.gamma_nonneg
        have hnum_le : s.pB n * sys.gamma ≤ sys.pBMax * sys.gamma :=
          mul_le_mul_of_nonneg_right (hpB_le n) hphys.gamma_nonneg
        have hfrac_le := div_le_div₀ (mul_nonneg hphys.pBMax_nonneg hphys.gamma_nonneg)
          hnum_le hpow_pos hpow_le
        linarith
    exact le_trans (mul_le_of_le_one_left hrate_nonneg hlos_le) hrate_le
  have hsum_le : ∀ n, sumSlotRateLB sys s n ≤ U := by
    intro n
    rw [sumSlotRateLB_def]
    calc ∑ r : Fin R, s.alpha r n * slotRateLB sys s r n
        ≤ ∑ r : Fin R, s.alpha r n * U := by
          apply Finset.sum_le_sum
          intro r _
          exact mul_le_mul_of_nonneg_left (hslot_le r n) (halpha_nonneg r n)
      _ = (∑ r : Fin R, s.alpha r n) * U := by rw [← Finset.sum_mul]
      _ ≤ 1 * U := mul_le_mul_of_nonneg_right (halpha_sum n) hU_nonneg
      _ = U := one_mul U
  rw [avgRateLB_def]
  have hN_pos : (0 : ℝ) < sys.N := hphys.N_pos_real
  calc (∑ n : Fin sys.N, sumSlotRateLB sys s n) / sys.N
      ≤ (∑ _n : Fin sys.N, U) / sys.N :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ ↦ hsum_le n) hN_pos.le
    _ = (sys.N * U) / sys.N := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = U := by field_simp [hN_pos.ne']

/-! ### 4. Problem P₀ Feasibility and User Avoidance -/

/-- Average transmit power nonnegativity derived from `IsFeasibleP0`. -/
theorem IsFeasibleP0.pB_avg_nonneg {R : ℕ} {sys : SystemParams R} {s : CRNState sys.N R}
    (h : IsFeasibleP0 sys s) : 0 ≤ (∑ n : Fin sys.N, s.pB n) / sys.N :=
  div_nonneg (Finset.sum_nonneg fun n _ ↦ h.pB_nonneg n) (Nat.cast_nonneg _)

/-- Nonnegativity of `s.alpha r n` derived from `IsFeasibleP0.alpha_binary`. -/
theorem IsFeasibleP0.alpha_nonneg {R : ℕ} {sys : SystemParams R} {s : CRNState sys.N R}
    (h : IsFeasibleP0 sys s) (r : Fin R) (n : Fin sys.N) : 0 ≤ s.alpha r n := by
  rcases h.alpha_binary r n with h0 | h1 <;> linarith

/-- Upper bound `s.alpha r n ≤ 1` derived from `IsFeasibleP0.alpha_binary`. -/
theorem IsFeasibleP0.alpha_le_one {R : ℕ} {sys : SystemParams R} {s : CRNState sys.N R}
    (h : IsFeasibleP0 sys s) (r : Fin R) (n : Fin sys.N) : s.alpha r n ≤ 1 := by
  rcases h.alpha_binary r n with h0 | h1 <;> linarith

/-- Global rate upper bound for any `IsFeasibleP0` solution under physical parameters. -/
theorem IsFeasibleP0.avgRateLB_le_upperBound {R : ℕ} {sys : SystemParams R}
    {s : CRNState sys.N R} (hphys : sys.Physical) (h : IsFeasibleP0 sys s) :
    avgRateLB sys s ≤ Real.logb 2 (1 + sys.pBMax * sys.gamma / sys.hMin ^ sys.alphaL) :=
  Papers.arxiv_2406_01313.avgRateLB_le_upperBound sys s hphys
    h.alpha_nonneg h.alpha_sum_le h.pB_nonneg h.pB_le_max h.zB_ge_hMin

/-- Literal `(10k)` forces `0 ≤ s.vZ n` at every non-final slot when
`0 < sys.deltaT`. -/
theorem IsFeasibleP0Literal.vZ_nonneg {R : ℕ} {sys : SystemParams R} {s : CRNState sys.N R}
    (hdt : 0 < sys.deltaT) (h : IsFeasibleP0Literal sys s)
    (n : Fin sys.N) (hn : n.1 + 1 < sys.N) : 0 ≤ s.vZ n := by
  have hstep : 0 ≤ sys.deltaT * s.vZ n := by
    rw [← h.zB_step n hn]
    exact abs_nonneg _
  exact nonneg_of_mul_nonneg_right hstep hdt

/-- Horizontal separation from cognitive users under `TrajAvoidsUsers`. -/
theorem TrajAvoidsUsers.ne_wU {R : ℕ} {sys : SystemParams R}
    {qB : Fin sys.N → EuclideanSpace ℝ (Fin 2)} (h : TrajAvoidsUsers sys qB)
    (n : Fin sys.N) (r : Fin R) : qB n ≠ sys.wU r := by
  exact ((TrajAvoidsUsers_iff sys qB).mp h).1 n r

/-- Horizontal separation from the primary user under `TrajAvoidsUsers`. -/
theorem TrajAvoidsUsers.ne_wD {R : ℕ} {sys : SystemParams R}
    {qB : Fin sys.N → EuclideanSpace ℝ (Fin 2)} (h : TrajAvoidsUsers sys qB)
    (n : Fin sys.N) : qB n ≠ sys.wD := by
  exact ((TrajAvoidsUsers_iff sys qB).mp h).2 n

/-! ### 5. Table-II Domain Witness -/

/-- Simulation parameters from Table II (`double.tex:908-964`, `R = 4`, `N = 70`, `T = 70`,
`-121 dB` threshold), completed with standard rotary-wing constants (`P₀ = 80`, `P₁ = 89`). -/
noncomputable def table1Params : SystemParams 4 where
  N := 70
  T := 70
  wU := ![!₂[162, 23], !₂[112, 301], !₂[332, 50], !₂[298, 381]]
  wD := !₂[200, 360]
  a := 1195 / 100
  b := 14 / 100
  rho0 := (10 : ℝ)⁻¹ ^ 6
  sigmaSq := (10 : ℝ)⁻¹ ^ 13
  mu := (10 : ℝ)⁻¹ ^ 2
  alphaL := 11 / 5
  alphaN := 7 / 2
  pBMax := 2 / 5
  pBAve := 1 / 10
  gammaThresh := (10 : ℝ) ^ (-(121 : ℝ) / 10)
  p0 := 80
  p1 := 89
  uTip := 120
  d0 := 3 / 5
  rhoAir := 49 / 40
  sRotor := 1 / 20
  aDisc := 1 / 2
  v0 := 4
  weight := 100
  hMin := 30
  hMax := 100
  vMax := 25
  vZMax := 10
  aMax := 6
  pHorAve := 880
  pVerAve := 265

/-- Definitional characterization of `table1Params`. -/
theorem table1Params_def :
    table1Params =
      { N := 70
        T := 70
        wU := ![!₂[162, 23], !₂[112, 301], !₂[332, 50], !₂[298, 381]]
        wD := !₂[200, 360]
        a := 1195 / 100
        b := 14 / 100
        rho0 := (10 : ℝ)⁻¹ ^ 6
        sigmaSq := (10 : ℝ)⁻¹ ^ 13
        mu := (10 : ℝ)⁻¹ ^ 2
        alphaL := 11 / 5
        alphaN := 7 / 2
        pBMax := 2 / 5
        pBAve := 1 / 10
        gammaThresh := (10 : ℝ) ^ (-(121 : ℝ) / 10)
        p0 := 80
        p1 := 89
        uTip := 120
        d0 := 3 / 5
        rhoAir := 49 / 40
        sRotor := 1 / 20
        aDisc := 1 / 2
        v0 := 4
        weight := 100
        hMin := 30
        hMax := 100
        vMax := 25
        vZMax := 10
        aMax := 6
        pHorAve := 880
        pVerAve := 265 } := by
  rfl

/-- Slot count `table1Params.N = 70`. -/
@[simp]
theorem table1Params_N : table1Params.N = 70 := by
  rfl

/-- Normalized reference SNR `table1Params.gamma = 10 ^ 7`. -/
@[simp]
theorem table1Params_gamma : table1Params.gamma = (10 : ℝ) ^ 7 := by
  rw [SystemParams.gamma_def]
  change ((10 : ℝ)⁻¹ ^ 6) / ((10 : ℝ)⁻¹ ^ 13) = (10 : ℝ) ^ 7
  norm_num

/-- Time slot duration `table1Params.deltaT = 1`. -/
@[simp]
theorem table1Params_deltaT : table1Params.deltaT = 1 := by
  rw [SystemParams.deltaT_def]
  change (70 : ℝ) / (70 : ℕ) = 1
  norm_num

/-- Verification that `table1Params` satisfies `SystemParams.Physical`. -/
theorem table1Params_physical : table1Params.Physical := by
  rw [SystemParams.Physical_iff]
  dsimp [table1Params]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by positivity, by positivity,
    by positivity, by norm_num, by norm_num, by norm_num, by norm_num, by positivity,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- Stationary hovering state above the Table II initial position `[336, 187, 30]ᵀ` with
positive transmit power `P_B = 10⁻¹⁸` W and user `0` scheduled in every slot. -/
noncomputable def table1HoverState : CRNState table1Params.N 4 where
  alpha r _ := if r = 0 then 1 else 0
  pB _ := (10 : ℝ)⁻¹ ^ 18
  thetaBU r _ := elevationAngle 30 !₂[336, 187] (table1Params.wU r)
  thetaBD _ := elevationAngle 30 !₂[336, 187] table1Params.wD
  qB _ := !₂[336, 187]
  vXY _ := 0
  zB _ := 30
  vZ _ := 0

/-- Definitional characterization of `table1HoverState`. -/
theorem table1HoverState_def :
    table1HoverState =
      { alpha := fun r _ ↦ if r = 0 then 1 else 0
        pB := fun _ ↦ (10 : ℝ)⁻¹ ^ 18
        thetaBU := fun r _ ↦ elevationAngle 30 !₂[336, 187] (table1Params.wU r)
        thetaBD := fun _ ↦ elevationAngle 30 !₂[336, 187] table1Params.wD
        qB := fun _ ↦ !₂[336, 187]
        vXY := fun _ ↦ 0
        zB := fun _ ↦ 30
        vZ := fun _ ↦ 0 } := by
  rfl

/-- `table1HoverState` satisfies repaired feasibility `IsFeasibleP0 table1Params`. -/
theorem table1HoverState_feasible : IsFeasibleP0 table1Params table1HoverState := by
  have hinterf : ∀ n : Fin table1Params.N,
      interferenceAtPU table1Params table1HoverState n ≤ table1Params.gammaThresh := by
    intro n
    rw [interferenceAtPU_def]
    set d := dist3D (table1HoverState.zB n) (table1HoverState.qB n) table1Params.wD
    have hd_ge : (30 : ℝ) ≤ d := by
      change (30 : ℝ) ≤ dist3D 30 !₂[336, 187] table1Params.wD
      exact z_le_dist3D (by norm_num) _ _
    have hd_ge1 : (1 : ℝ) ≤ d := by linarith
    have h900_L : (900 : ℝ) ≤ d ^ table1Params.alphaL := by
      have h2 : (900 : ℝ) = (30 : ℝ) ^ (2 : ℝ) := by norm_num
      have hsq : (30 : ℝ) ^ (2 : ℝ) ≤ d ^ (2 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hd_ge (by norm_num)
      have hexp : d ^ (2 : ℝ) ≤ d ^ table1Params.alphaL := by
        apply Real.rpow_le_rpow_of_exponent_le hd_ge1
        change (2 : ℝ) ≤ 11 / 5
        norm_num
      linarith
    have h900_N : (900 : ℝ) ≤ d ^ table1Params.alphaN := by
      have h2 : (900 : ℝ) = (30 : ℝ) ^ (2 : ℝ) := by norm_num
      have hsq : (30 : ℝ) ^ (2 : ℝ) ≤ d ^ (2 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hd_ge (by norm_num)
      have hexp : d ^ (2 : ℝ) ≤ d ^ table1Params.alphaN := by
        apply Real.rpow_le_rpow_of_exponent_le hd_ge1
        change (2 : ℝ) ≤ 7 / 2
        norm_num
      linarith
    have hpB_gamma : table1HoverState.pB n * table1Params.gamma = (10 : ℝ)⁻¹ ^ 11 := by
      rw [table1Params_gamma]
      change ((10 : ℝ)⁻¹ ^ 18) * (10 : ℝ) ^ 7 = (10 : ℝ)⁻¹ ^ 11
      norm_num
    have hL_le : table1HoverState.pB n * table1Params.gamma / d ^ table1Params.alphaL ≤
        (10 : ℝ)⁻¹ ^ 13 := by
      rw [hpB_gamma]
      calc (10 : ℝ)⁻¹ ^ 11 / d ^ table1Params.alphaL
          ≤ (10 : ℝ)⁻¹ ^ 11 / 900 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) h900_L
        _ ≤ (10 : ℝ)⁻¹ ^ 13 := by norm_num
    have hN_le : table1HoverState.pB n * table1Params.gamma * table1Params.mu /
        d ^ table1Params.alphaN ≤ (10 : ℝ)⁻¹ ^ 13 := by
      rw [hpB_gamma]
      have hmu : table1Params.mu = (10 : ℝ)⁻¹ ^ 2 := rfl
      rw [hmu]
      calc (10 : ℝ)⁻¹ ^ 11 * ((10 : ℝ)⁻¹ ^ 2) / d ^ table1Params.alphaN
          ≤ (10 : ℝ)⁻¹ ^ 11 * ((10 : ℝ)⁻¹ ^ 2) / 900 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) h900_N
        _ ≤ (10 : ℝ)⁻¹ ^ 13 := by norm_num
    have hprobL : 0 ≤ losProb table1Params.a table1Params.b (table1HoverState.thetaBD n) :=
      (losProb_pos table1Params_physical.a_pos.le).le
    have hprobN : 0 ≤ nlosProb table1Params.a table1Params.b (table1HoverState.thetaBD n) :=
      nlosProb_nonneg table1Params_physical.a_pos.le
    have hcomb : losProb table1Params.a table1Params.b (table1HoverState.thetaBD n) *
          (table1HoverState.pB n * table1Params.gamma / d ^ table1Params.alphaL) +
        nlosProb table1Params.a table1Params.b (table1HoverState.thetaBD n) *
          (table1HoverState.pB n * table1Params.gamma * table1Params.mu /
            d ^ table1Params.alphaN) ≤ (10 : ℝ)⁻¹ ^ 13 := by
      calc _ ≤ losProb table1Params.a table1Params.b (table1HoverState.thetaBD n) *
              (10 : ℝ)⁻¹ ^ 13 +
            nlosProb table1Params.a table1Params.b (table1HoverState.thetaBD n) *
              (10 : ℝ)⁻¹ ^ 13 :=
            add_le_add (mul_le_mul_of_nonneg_left hL_le hprobL)
              (mul_le_mul_of_nonneg_left hN_le hprobN)
        _ = (losProb table1Params.a table1Params.b (table1HoverState.thetaBD n) +
              nlosProb table1Params.a table1Params.b (table1HoverState.thetaBD n)) *
              (10 : ℝ)⁻¹ ^ 13 := by ring
        _ = (10 : ℝ)⁻¹ ^ 13 := by rw [losProb_add_nlosProb, one_mul]
    have hthresh : (10 : ℝ)⁻¹ ^ 13 ≤ table1Params.gammaThresh := by
      change (10 : ℝ)⁻¹ ^ 13 ≤ (10 : ℝ) ^ (-(121 : ℝ) / 10)
      have hpow : (10 : ℝ)⁻¹ ^ 13 = (10 : ℝ) ^ (-13 : ℝ) := by
        rw [Real.rpow_neg (by norm_num), inv_pow]
        norm_num
      rw [hpow]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact le_trans hcomb hthresh
  refine
    { pB_nonneg := fun _ ↦ by dsimp [table1HoverState]; positivity
      pB_le_max := fun _ ↦ by change (10 : ℝ)⁻¹ ^ 18 ≤ 2 / 5; norm_num
      pB_avg_le := by
        change (∑ _ : Fin 70, ((10 : ℝ)⁻¹ ^ 18)) / (70 : ℕ) ≤ 1 / 10
        simp [Finset.sum_const, nsmul_eq_mul]
        norm_num
      horPower_avg_le := by
        have h0 : horPropPower table1Params 0 = 169 := by
          rw [horPropPower_zero]
          change (80 : ℝ) + 89 = 169
          norm_num
        change (∑ _ : Fin 70, horPropPower table1Params 0) / (70 : ℕ) ≤ 880
        simp [h0, Finset.sum_const, nsmul_eq_mul]
        norm_num
      verPower_avg_le := by
        change (∑ _ : Fin 70, verPropPower table1Params 0) / (70 : ℕ) ≤ 265
        simp
      qB_periodic := fun _ ↦ rfl
      qB_step := fun _ _ ↦ by simp [table1HoverState]
      vXY_norm_le := fun _ ↦ by change ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ≤ 25; norm_num
      vXY_accel_le := fun _ _ ↦ by
        change ‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖ ≤ table1Params.deltaT * 6
        rw [table1Params_deltaT]
        norm_num
      zB_periodic := fun _ ↦ rfl
      zB_step := fun _ _ ↦ by simp [table1HoverState]
      vZ_abs_le := fun _ ↦ by change |(0 : ℝ)| ≤ 10; norm_num
      zB_ge_hMin := fun _ ↦ by change (30 : ℝ) ≤ 30; norm_num
      zB_le_hMax := fun _ ↦ by change (30 : ℝ) ≤ 100; norm_num
      thetaBU_eq := fun _ _ ↦ rfl
      thetaBD_eq := fun _ ↦ rfl
      alpha_sum_le := fun _ ↦ by
        change ∑ r : Fin 4, (if r = 0 then (1 : ℝ) else 0) ≤ 1
        simp
      alpha_binary := fun r _ ↦ by
        change (if r = 0 then (1 : ℝ) else 0) = 0 ∨ (if r = 0 then (1 : ℝ) else 0) = 1
        split_ifs <;> simp
      interference_le := hinterf }

/-- `table1HoverState` also satisfies literal feasibility `IsFeasibleP0Literal table1Params`. -/
theorem table1HoverState_feasible_literal :
    IsFeasibleP0Literal table1Params table1HoverState := by
  have h := table1HoverState_feasible
  exact
    { pB_nonneg := h.pB_nonneg
      pB_le_max := h.pB_le_max
      pB_avg_le := h.pB_avg_le
      horPower_avg_le := h.horPower_avg_le
      verPower_avg_le := h.verPower_avg_le
      qB_periodic := h.qB_periodic
      qB_step := fun _ _ ↦ by simp [table1HoverState]
      vXY_norm_le := h.vXY_norm_le
      vXY_accel_le := h.vXY_accel_le
      zB_periodic := h.zB_periodic
      zB_step := fun _ _ ↦ by simp [table1HoverState]
      vZ_abs_le := h.vZ_abs_le
      zB_ge_hMin := h.zB_ge_hMin
      zB_le_hMax := h.zB_le_hMax
      thetaBU_eq := h.thetaBU_eq
      thetaBD_eq := h.thetaBD_eq
      alpha_sum_le := h.alpha_sum_le
      alpha_binary := h.alpha_binary
      interference_le := h.interference_le }

/-- `table1HoverState.qB` avoids all cognitive users and the primary user. -/
theorem table1HoverState_avoids_users :
    TrajAvoidsUsers table1Params table1HoverState.qB := by
  rw [TrajAvoidsUsers_iff]
  refine ⟨fun n r heq ↦ ?_, fun n heq ↦ ?_⟩
  · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    fin_cases r <;> dsimp [table1HoverState, table1Params] at h0 <;> norm_num at h0
  · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    dsimp [table1HoverState, table1Params] at h0
    norm_num at h0

/-- `table1HoverState` achieves a strictly positive average rate lower bound. -/
theorem table1HoverState_avgRateLB_pos :
    0 < avgRateLB table1Params table1HoverState := by
  rw [avgRateLB_def]
  have hN_pos : (0 : ℝ) < table1Params.N := table1Params_physical.N_pos_real
  apply div_pos _ hN_pos
  have hslot_pos : ∀ n : Fin table1Params.N,
      0 < sumSlotRateLB table1Params table1HoverState n := by
    intro n
    rw [sumSlotRateLB_def]
    have hsum : ∑ r : Fin 4, table1HoverState.alpha r n *
          slotRateLB table1Params table1HoverState r n =
        slotRateLB table1Params table1HoverState 0 n := by
      simp [table1HoverState]
    rw [hsum, slotRateLB_def]
    apply mul_pos (losProb_pos table1Params_physical.a_pos.le)
    rw [losRate_def]
    apply Real.logb_pos (by norm_num)
    have hp_pos : 0 < table1HoverState.pB n := by
      change 0 < (10 : ℝ)⁻¹ ^ 18
      positivity
    have hgamma_pos : 0 < table1Params.gamma := by
      rw [table1Params_gamma]
      positivity
    have hd_pos : 0 < dist3D (table1HoverState.zB n) (table1HoverState.qB n)
        (table1Params.wU 0) :=
      dist3D_pos_of_z_pos (by change (0 : ℝ) < 30; norm_num) _ _
    have hpow_pos : 0 < dist3D (table1HoverState.zB n) (table1HoverState.qB n)
        (table1Params.wU 0) ^ table1Params.alphaL :=
      Real.rpow_pos_of_pos hd_pos _
    have hfrac_pos : 0 < table1HoverState.pB n * table1Params.gamma /
        dist3D (table1HoverState.zB n) (table1HoverState.qB n)
          (table1Params.wU 0) ^ table1Params.alphaL :=
      div_pos (mul_pos hp_pos hgamma_pos) hpow_pos
    linarith
  have hn0 : (⟨0, table1Params_physical.one_le_N⟩ : Fin table1Params.N) ∈ Finset.univ :=
    Finset.mem_univ _
  exact Finset.sum_pos (fun n _ ↦ hslot_pos n) ⟨⟨0, table1Params_physical.one_le_N⟩, hn0⟩

/-- Joint non-vacuity witness for Table II: there exists a state satisfying physical validity,
both feasibility predicates, ground-node avoidance, and strictly positive rate lower bound. -/
theorem exists_table1_feasible_p0 :
    table1Params.Physical ∧
      ∃ s : CRNState table1Params.N 4,
        IsFeasibleP0 table1Params s ∧
          IsFeasibleP0Literal table1Params s ∧
          TrajAvoidsUsers table1Params s.qB ∧
          0 < avgRateLB table1Params s :=
  ⟨table1Params_physical, table1HoverState, table1HoverState_feasible,
    table1HoverState_feasible_literal, table1HoverState_avoids_users,
    table1HoverState_avgRateLB_pos⟩

attribute [nolint defsWithUnderscore] table1Params table1HoverState

end Papers.arxiv_2406_01313
