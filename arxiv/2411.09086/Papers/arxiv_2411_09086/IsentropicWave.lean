module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09086.IsentropicLaw

import all Papers.arxiv_2411_09086.ConservationLaw
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Isentropic Gas Dynamics: Wave Curves, Wave Strengths, and Shock Excess

Unified forward and backward simple-wave and Lax shock curves, Riemann invariants, signed wave
strengths, Equivalence with the canonical Lax shock locus, and strict shock-excess and derivative
inequalities from Section 9.1 of Manas Bhatnagar and Robin Young, *Weak\* solutions III: A
convergent front tracking scheme* (`arXiv:2411.09086`), formalized on `EuclideanSpace ℝ (Fin 2)`
under standard Lean axioms.

## Main declarations

* `aheadPressure`, `behindPressure`, `reflectVel`.
* `IsentropicPressureLaw.riemannInv`, `IsentropicPressureLaw.shockVelJump`,
  `IsentropicPressureLaw.shockExcess`, `IsentropicPressureLaw.shockStrengthMag`.
* `IsentropicPressureLaw.IsSimpleWave`, `IsentropicPressureLaw.IsShockWave`,
  `IsentropicPressureLaw.IsIsentropicWave`, `IsentropicPressureLaw.IsElementaryWave`,
  `IsentropicPressureLaw.waveStrength`.
* `IsentropicPressureLaw.isShockWave_iff_mem_laxShockLocus`,
  `IsentropicPressureLaw.sq_riemannCoord_sub_lt_mul_specVol_sub`,
  `IsentropicPressureLaw.shockExcess_pos`, `IsentropicPressureLaw.deriv_shockVelJump_right_gt`,
  `IsentropicPressureLaw.deriv_shockVelJump_left_lt`,
  `IsentropicPressureLaw.strictMonoOn_shockExcess_right`,
  `IsentropicPressureLaw.strictMonoOn_shockStrengthMag_right`,
  `IsentropicPressureLaw.strictAntiOn_shockStrengthMag_left`.

## Source correspondence

* Unified forward/backward wave jump (`\eqref{wvp}`), simple wave and Riemann coordinate
  (`\eqref{gdwv}`, `\eqref{zdef}`), and signed wave strength (`\eqref{gdstr}`):
  `aheadPressure`, `behindPressure`, `IsentropicPressureLaw.IsSimpleWave`,
  `IsentropicPressureLaw.IsShockWave`, `IsentropicPressureLaw.isSimpleWave_iff_riemannInv_eq`,
  `IsentropicPressureLaw.isShockWave_iff_mem_laxShockLocus`,
  `IsentropicPressureLaw.waveStrength`, `IsentropicPressureLaw.waveStrength_eq_riemannInv_sub`,
  `IsentropicPressureLaw.shockExcess_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter MeasureTheory intervalIntegral
open scoped Topology InnerProductSpace ContDiff

/-- Pressure $p_a$ ahead of a wave of family `k` connecting `w_l` to `w_r`:
$p_l$ for backward waves (`k = 0`) and $p_r$ for forward waves (`k = 1`). -/
@[expose]
def aheadPressure (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if k = 0 then w_l 0 else w_r 0

/-- Pressure $p_b$ behind a wave of family `k` connecting `w_l` to `w_r`:
$p_r$ for backward waves (`k = 0`) and $p_l$ for forward waves (`k = 1`). -/
@[expose]
def behindPressure (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if k = 0 then w_r 0 else w_l 0

theorem aheadPressure_def (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) :
    aheadPressure k w_l w_r = if k = 0 then w_l 0 else w_r 0 := by rfl

theorem behindPressure_def (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) :
    behindPressure k w_l w_r = if k = 0 then w_r 0 else w_l 0 := by rfl

@[simp] theorem aheadPressure_zero (w_l w_r : EuclideanSpace ℝ (Fin 2)) :
    aheadPressure 0 w_l w_r = w_l 0 := by rfl
@[simp] theorem aheadPressure_one (w_l w_r : EuclideanSpace ℝ (Fin 2)) :
    aheadPressure 1 w_l w_r = w_r 0 := by rfl
@[simp] theorem behindPressure_zero (w_l w_r : EuclideanSpace ℝ (Fin 2)) :
    behindPressure 0 w_l w_r = w_r 0 := by rfl
@[simp] theorem behindPressure_one (w_l w_r : EuclideanSpace ℝ (Fin 2)) :
    behindPressure 1 w_l w_r = w_l 0 := by rfl

/-- Spatial reflection $(p, u)^\top \mapsto (p, -u)^\top$ exchanging forward and backward waves
under left-right reversal. -/
@[expose]
noncomputable def reflectVel (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pairVec (w 0) (-w 1)

@[simp] theorem reflectVel_zero (w : EuclideanSpace ℝ (Fin 2)) : reflectVel w 0 = w 0 := by rfl
@[simp] theorem reflectVel_one (w : EuclideanSpace ℝ (Fin 2)) : reflectVel w 1 = -w 1 := by rfl

@[simp] theorem reflectVel_reflectVel (w : EuclideanSpace ℝ (Fin 2)) :
    reflectVel (reflectVel w) = w := by
  ext i; fin_cases i <;> simp [reflectVel]

@[simp] theorem aheadPressure_reflectVel (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) :
    aheadPressure (1 - k) (reflectVel w_r) (reflectVel w_l) = aheadPressure k w_l w_r := by
  fin_cases k <;> rfl

@[simp] theorem behindPressure_reflectVel (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) :
    behindPressure (1 - k) (reflectVel w_r) (reflectVel w_l) = behindPressure k w_l w_r := by
  fin_cases k <;> rfl

namespace IsentropicPressureLaw

variable (P : IsentropicPressureLaw)

/-- Riemann invariant $u + z(p)$ (`k = 0`, constant across backward simple waves) and
$u - z(p)$ (`k = 1`, constant across forward simple waves). -/
@[expose]
noncomputable def riemannInv (k : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if k = 0 then w 1 + P.riemannCoord (w 0) else w 1 - P.riemannCoord (w 0)

theorem riemannInv_def (k : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    P.riemannInv k w =
      if k = 0 then w 1 + P.riemannCoord (w 0) else w 1 - P.riemannCoord (w 0) := by rfl

@[simp] theorem riemannInv_zero (w : EuclideanSpace ℝ (Fin 2)) :
    P.riemannInv 0 w = w 1 + P.riemannCoord (w 0) := by rfl
@[simp] theorem riemannInv_one (w : EuclideanSpace ℝ (Fin 2)) :
    P.riemannInv 1 w = w 1 - P.riemannCoord (w 0) := by rfl

/-- Rankine–Hugoniot velocity jump magnitude $\sqrt{(p_b - p_a)(v(p_a) - v(p_b))}$. -/
@[expose]
noncomputable def shockVelJump (p_a p_b : ℝ) : ℝ :=
  Real.sqrt ((p_b - p_a) * (P.specVol p_a - P.specVol p_b))

theorem shockVelJump_def (p_a p_b : ℝ) :
    P.shockVelJump p_a p_b = Real.sqrt ((p_b - p_a) * (P.specVol p_a - P.specVol p_b)) := by rfl

@[simp] theorem shockVelJump_self (p : ℝ) : P.shockVelJump p p = 0 := by simp [shockVelJump]

/-- Strict positivity of `shockVelJump` for $0 < p_a < p_b$. -/
theorem shockVelJump_pos {p_a p_b : ℝ} (hpa : 0 < p_a) (h : p_a < p_b) :
    0 < P.shockVelJump p_a p_b :=
  Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr h)
    (sub_pos.mpr (P.strictAntiOn_specVol hpa (hpa.trans h) h)))

/-- Strict shock excess $\sqrt{(p_b - p_a)(v(p_a) - v(p_b))} - (z(p_b) - z(p_a))$. -/
@[expose]
noncomputable def shockExcess (p_a p_b : ℝ) : ℝ :=
  P.shockVelJump p_a p_b - (P.riemannCoord p_b - P.riemannCoord p_a)

theorem shockExcess_def (p_a p_b : ℝ) :
    P.shockExcess p_a p_b =
      P.shockVelJump p_a p_b - (P.riemannCoord p_b - P.riemannCoord p_a) := by rfl

@[simp] theorem shockExcess_self (p : ℝ) : P.shockExcess p p = 0 := by simp [shockExcess]

/-- Unsigned Lax shock strength $\frac{1}{2}\big(\Phi(p_a, p_b) + z(p_b) - z(p_a)\big)$. -/
@[expose]
noncomputable def shockStrengthMag (p_a p_b : ℝ) : ℝ :=
  2⁻¹ * (P.shockVelJump p_a p_b + (P.riemannCoord p_b - P.riemannCoord p_a))

theorem shockStrengthMag_def (p_a p_b : ℝ) :
    P.shockStrengthMag p_a p_b =
      2⁻¹ * (P.shockVelJump p_a p_b + (P.riemannCoord p_b - P.riemannCoord p_a)) := by rfl

@[simp] theorem shockStrengthMag_self (p : ℝ) : P.shockStrengthMag p p = 0 := by
  simp [shockStrengthMag]

/-- Simple wave of family `k` joining `w_l` to `w_r`: $u_r - u_l = z(p_a) - z(p_b)$. -/
@[expose]
def IsSimpleWave (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < w_l 0 ∧ 0 < w_r 0 ∧
    w_r 1 - w_l 1 = P.riemannCoord (aheadPressure k w_l w_r) -
      P.riemannCoord (behindPressure k w_l w_r)

theorem isSimpleWave_def (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) :
    P.IsSimpleWave k w_l w_r ↔
      0 < w_l 0 ∧ 0 < w_r 0 ∧
        w_r 1 - w_l 1 = P.riemannCoord (aheadPressure k w_l w_r) -
          P.riemannCoord (behindPressure k w_l w_r) := Iff.rfl

/-- Admissible Lax shock of family `k` joining `w_l` to `w_r`: $p_a < p_b$ and
$u_r - u_l = -\sqrt{(p_b - p_a)(v(p_a) - v(p_b))}$. -/
@[expose]
def IsShockWave (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < w_l 0 ∧ 0 < w_r 0 ∧ aheadPressure k w_l w_r < behindPressure k w_l w_r ∧
    w_r 1 - w_l 1 = -P.shockVelJump (aheadPressure k w_l w_r) (behindPressure k w_l w_r)

theorem isShockWave_def (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) :
    P.IsShockWave k w_l w_r ↔
      0 < w_l 0 ∧ 0 < w_r 0 ∧ aheadPressure k w_l w_r < behindPressure k w_l w_r ∧
        w_r 1 - w_l 1 = -P.shockVelJump (aheadPressure k w_l w_r) (behindPressure k w_l w_r) :=
  Iff.rfl

/-- General wave (simple wave or admissible Lax shock) of family `k`. -/
@[expose]
def IsIsentropicWave (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) : Prop :=
  P.IsSimpleWave k w_l w_r ∨ P.IsShockWave k w_l w_r

theorem isIsentropicWave_def (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) :
    P.IsIsentropicWave k w_l w_r ↔ P.IsSimpleWave k w_l w_r ∨ P.IsShockWave k w_l w_r := Iff.rfl

/-- Signed wave strength $\zeta = \frac{1}{2}(z(p_a) - z(p_b) + u_r - u_l)$. -/
@[expose]
noncomputable def waveStrength (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2⁻¹ * (P.riemannCoord (aheadPressure k w_l w_r) - P.riemannCoord (behindPressure k w_l w_r) +
    (w_r 1 - w_l 1))

theorem waveStrength_def (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) :
    P.waveStrength k w_l w_r =
      2⁻¹ * (P.riemannCoord (aheadPressure k w_l w_r) -
        P.riemannCoord (behindPressure k w_l w_r) + (w_r 1 - w_l 1)) := by rfl

/-- Physical outgoing elementary wave (Lax shock or non-compressive rarefaction/zero simple wave)
of family `k`. -/
@[expose]
def IsElementaryWave (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) : Prop :=
  P.IsShockWave k w_l w_r ∨ (P.IsSimpleWave k w_l w_r ∧ 0 ≤ P.waveStrength k w_l w_r)

theorem isElementaryWave_def (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) :
    P.IsElementaryWave k w_l w_r ↔
      P.IsShockWave k w_l w_r ∨ (P.IsSimpleWave k w_l w_r ∧ 0 ≤ P.waveStrength k w_l w_r) :=
  Iff.rfl

@[simp] theorem isSimpleWave_reflectVel (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) :
    P.IsSimpleWave (1 - k) (reflectVel w_r) (reflectVel w_l) ↔ P.IsSimpleWave k w_l w_r := by
  simp only [IsSimpleWave, reflectVel_zero, reflectVel_one, aheadPressure_reflectVel,
    behindPressure_reflectVel, neg_sub_neg]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩⟩

@[simp] theorem isShockWave_reflectVel (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) :
    P.IsShockWave (1 - k) (reflectVel w_r) (reflectVel w_l) ↔ P.IsShockWave k w_l w_r := by
  simp only [IsShockWave, reflectVel_zero, reflectVel_one, aheadPressure_reflectVel,
    behindPressure_reflectVel, neg_sub_neg]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h2, h1, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h2, h1, h3, h4⟩⟩

@[simp] theorem isIsentropicWave_reflectVel (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) :
    P.IsIsentropicWave (1 - k) (reflectVel w_r) (reflectVel w_l) ↔
      P.IsIsentropicWave k w_l w_r := by
  simp [IsIsentropicWave]

@[simp] theorem waveStrength_reflectVel (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) :
    P.waveStrength (1 - k) (reflectVel w_r) (reflectVel w_l) = P.waveStrength k w_l w_r := by
  simp only [waveStrength, aheadPressure_reflectVel, behindPressure_reflectVel, reflectVel_one]
  ring

@[simp] theorem waveStrength_one_reflectVel (w_l w_r : EuclideanSpace ℝ (Fin 2)) :
    P.waveStrength 1 (reflectVel w_r) (reflectVel w_l) = P.waveStrength 0 w_l w_r :=
  P.waveStrength_reflectVel 0 w_l w_r

@[simp] theorem waveStrength_zero_reflectVel (w_l w_r : EuclideanSpace ℝ (Fin 2)) :
    P.waveStrength 0 (reflectVel w_r) (reflectVel w_l) = P.waveStrength 1 w_l w_r :=
  P.waveStrength_reflectVel 1 w_l w_r

@[simp] theorem isElementaryWave_reflectVel (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) :
    P.IsElementaryWave (1 - k) (reflectVel w_r) (reflectVel w_l) ↔
      P.IsElementaryWave k w_l w_r := by
  simp [IsElementaryWave]

/-- Characterization of simple waves by constancy of the corresponding Riemann invariant. -/
theorem isSimpleWave_iff_riemannInv_eq (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) :
    P.IsSimpleWave k w_l w_r ↔
      0 < w_l 0 ∧ 0 < w_r 0 ∧ P.riemannInv k w_r = P.riemannInv k w_l := by
  fin_cases k <;>
    simp only [IsSimpleWave, Fin.zero_eta, Fin.mk_one, Fin.isValue, aheadPressure_zero,
      behindPressure_zero, aheadPressure_one, behindPressure_one, riemannInv_zero,
      riemannInv_one] <;>
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by linarith⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by linarith⟩⟩

/-- Signed wave strength equals half the jump of the opposite Riemann invariant. -/
theorem waveStrength_eq_riemannInv_sub (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) :
    P.waveStrength k w_l w_r = 2⁻¹ * (P.riemannInv (1 - k) w_r - P.riemannInv (1 - k) w_l) := by
  fin_cases k <;> simp only [waveStrength, Fin.zero_eta, Fin.mk_one, Fin.isValue,
    aheadPressure_zero, behindPressure_zero, aheadPressure_one, behindPressure_one, sub_zero,
    sub_self, riemannInv_zero, riemannInv_one] <;> ring

/-- Along a simple wave, the signed wave strength equals $z(p_a) - z(p_b)$. -/
theorem waveStrength_of_isSimpleWave {k : Fin 2} {w_l w_r : EuclideanSpace ℝ (Fin 2)}
    (h : P.IsSimpleWave k w_l w_r) : P.waveStrength k w_l w_r =
      P.riemannCoord (aheadPressure k w_l w_r) - P.riemannCoord (behindPressure k w_l w_r) := by
  rw [waveStrength, h.2.2]; ring

/-- Along a Lax shock, the signed wave strength equals $-\mathrm{shockStrengthMag}(p_a, p_b)$. -/
theorem waveStrength_of_isShockWave {k : Fin 2} {w_l w_r : EuclideanSpace ℝ (Fin 2)}
    (h : P.IsShockWave k w_l w_r) : P.waveStrength k w_l w_r =
      -P.shockStrengthMag (aheadPressure k w_l w_r) (behindPressure k w_l w_r) := by
  rw [waveStrength, h.2.2.2, shockStrengthMag]; ring

/-- Jump of the same-family Riemann invariant across a Lax shock equals minus `shockExcess`. -/
theorem riemannInv_sub_of_isShockWave {k : Fin 2} {w_l w_r : EuclideanSpace ℝ (Fin 2)}
    (h : P.IsShockWave k w_l w_r) : P.riemannInv k w_r - P.riemannInv k w_l =
      -P.shockExcess (aheadPressure k w_l w_r) (behindPressure k w_l w_r) := by
  have hu := h.2.2.2
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, aheadPressure_zero, behindPressure_zero, riemannInv_zero,
      shockExcess] at hu ⊢; linarith
  · simp only [Fin.mk_one, Fin.isValue, aheadPressure_one, behindPressure_one, riemannInv_one,
      shockExcess] at hu ⊢; linarith

/-- Unified state-jump vector formula across a simple wave of family `k`. -/
theorem sub_eq_of_isSimpleWave {k : Fin 2} {w_l w_r : EuclideanSpace ℝ (Fin 2)}
    (h : P.IsSimpleWave k w_l w_r) :
    w_r - w_l = pairVec
      ((if k = 0 then -1 else 1) * (aheadPressure k w_l w_r - behindPressure k w_l w_r))
      (P.riemannCoord (aheadPressure k w_l w_r) - P.riemannCoord (behindPressure k w_l w_r)) := by
  ext i; fin_cases i
  · fin_cases k <;> simp [aheadPressure, behindPressure]
  · simp [h.2.2]

/-- Unified state-jump vector formula across a Lax shock of family `k`. -/
theorem sub_eq_of_isShockWave {k : Fin 2} {w_l w_r : EuclideanSpace ℝ (Fin 2)}
    (h : P.IsShockWave k w_l w_r) :
    w_r - w_l = pairVec
      ((if k = 0 then -1 else 1) * (aheadPressure k w_l w_r - behindPressure k w_l w_r))
      (-P.shockVelJump (aheadPressure k w_l w_r) (behindPressure k w_l w_r)) := by
  ext i; fin_cases i
  · fin_cases k <;> simp [aheadPressure, behindPressure]
  · simp [h.2.2.2]

/-- Mean-value bounds $\frac{p_b - p_a}{c(p_b)^2} < v(p_a) - v(p_b) < \frac{p_b - p_a}{c(p_a)^2}$
for $0 < p_a < p_b$. -/
theorem specVol_sub_bounds {p_a p_b : ℝ} (hpa : 0 < p_a) (h : p_a < p_b) :
    (p_b - p_a) / P.impedance p_b ^ 2 < P.specVol p_a - P.specVol p_b ∧
      P.specVol p_a - P.specVol p_b < (p_b - p_a) / P.impedance p_a ^ 2 := by
  have hpb : 0 < p_b := hpa.trans h; rw [P.specVol_sub_eq_integral hpa hpb]
  have hsub : Icc p_a p_b ⊆ Ioi 0 := fun _ hq ↦ hpa.trans_le hq.1
  have hc2 := P.continuousOn_one_div_sq_impedance hsub
  have hi2 : IntervalIntegrable (fun q ↦ 1 / P.impedance q ^ 2) volume p_a p_b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h.le).mpr hc2.integrableOn_Icc
  have hlt_ab : 1 / P.impedance p_b ^ 2 < 1 / P.impedance p_a ^ 2 :=
    one_div_lt_one_div_of_lt (sq_pos_of_pos (P.impedance_pos hpa))
      (pow_lt_pow_left₀ (P.strictMonoOn_impedance hpa hpb h) (P.impedance_pos hpa).le two_ne_zero)
  constructor
  · have hp : 0 < ∫ q in p_a..p_b, (1 / P.impedance q ^ 2 - 1 / P.impedance p_b ^ 2) :=
      intervalIntegral.integral_pos h (hc2.sub continuousOn_const) (fun _ hq ↦
        sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos (P.impedance_pos (hpa.trans hq.1)))
          (pow_le_pow_left₀ (P.impedance_pos (hpa.trans hq.1)).le
            (P.strictMonoOn_impedance.monotoneOn (hpa.trans hq.1) hpb hq.2) 2)))
        ⟨p_a, left_mem_Icc.mpr h.le, sub_pos.mpr hlt_ab⟩
    rw [integral_sub hi2 intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
      at hp
    linarith [show (p_b - p_a) * (1 / P.impedance p_b ^ 2) = (p_b - p_a) / P.impedance p_b ^ 2
      by ring]
  · have hp : 0 < ∫ q in p_a..p_b, (1 / P.impedance p_a ^ 2 - 1 / P.impedance q ^ 2) :=
      intervalIntegral.integral_pos h (continuousOn_const.sub hc2) (fun _ hq ↦
        sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos (P.impedance_pos hpa))
          (pow_le_pow_left₀ (P.impedance_pos hpa).le
            (P.strictMonoOn_impedance hpa (hpa.trans hq.1) hq.1).le 2)))
        ⟨p_b, right_mem_Icc.mpr h.le, sub_pos.mpr hlt_ab⟩
    rw [integral_sub intervalIntegrable_const hi2, intervalIntegral.integral_const, smul_eq_mul]
      at hp
    linarith [show (p_b - p_a) * (1 / P.impedance p_a ^ 2) = (p_b - p_a) / P.impedance p_a ^ 2
      by ring]

private lemma sqrt_div_mul_self {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) * b = Real.sqrt (a * b) := by
  have h1 := (Real.sqrt_mul (div_pos ha hb).le (b ^ 2)).symm
  rw [Real.sqrt_sq hb.le] at h1; rw [h1]; congr 1; field_simp

private lemma sqrt_div_mul_sqrt_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) * Real.sqrt (a * b) = a := by
  rw [← Real.sqrt_mul (div_pos ha hb).le, show a / b * (a * b) = a ^ 2 by field_simp,
    Real.sqrt_sq ha.le]

/-- Equivalence between `P.IsShockWave k w_l w_r` and membership in the canonical Lax shock locus
`(isentropicConservationLaw P).laxShockLocus k w_l`. -/
theorem isShockWave_iff_mem_laxShockLocus (k : Fin 2) (w_l w_r : EuclideanSpace ℝ (Fin 2)) :
    P.IsShockWave k w_l w_r ↔ w_r ∈ (isentropicConservationLaw P).laxShockLocus k w_l := by
  rw [ConservationLaw.mem_laxShockLocus_iff]
  have hspeed_bds {a b : ℝ} (ha : 0 < a) (hab : a < b) :
      P.impedance a < Real.sqrt ((b - a) / (P.specVol a - P.specVol b)) ∧
        Real.sqrt ((b - a) / (P.specVol a - P.specVol b)) < P.impedance b := by
    have hb := ha.trans hab; have hdv := sub_pos.mpr (P.strictAntiOn_specVol ha hb hab)
    have hbds := P.specVol_sub_bounds ha hab
    exact ⟨(Real.lt_sqrt (P.impedance_pos ha).le).mpr ((lt_div_iff₀ hdv).mpr
        (by linarith [(lt_div_iff₀ (sq_pos_of_pos (P.impedance_pos ha))).mp hbds.2])),
      (Real.sqrt_lt' (P.impedance_pos hb)).mpr ((div_lt_iff₀ hdv).mpr
        (by linarith [(div_lt_iff₀ (sq_pos_of_pos (P.impedance_pos hb))).mp hbds.1]))⟩
  constructor
  · rintro ⟨hl, hr, hab, hu⟩
    fin_cases k
    · change w_l 0 < w_r 0 at hab; change w_r 1 - w_l 1 = -P.shockVelJump (w_l 0) (w_r 0) at hu
      have hdv := sub_pos.mpr (P.strictAntiOn_specVol hl hr hab); have hdp := sub_pos.mpr hab
      let σ := -Real.sqrt ((w_r 0 - w_l 0) / (P.specVol (w_l 0) - P.specVol (w_r 0)))
      have ⟨hs1, hs2⟩ := hspeed_bds hl hab
      refine ⟨σ, ⟨by simpa using hl, by simpa using hr, ?_⟩,
        show (isentropicConservationLaw P).eigenval 0 w_r < σ by simp [σ]; linarith,
        show σ < (isentropicConservationLaw P).eigenval 0 w_l by simp [σ]; linarith,
        fun j hj ↦ (Fin.not_lt_zero j hj).elim, fun j hj ↦ by
          have : j = 1 := by fin_cases j <;> simp_all
          subst this; simp only [eigenval_isentropicConservationLaw_one]
          linarith [P.impedance_pos hr, P.impedance_pos hl]⟩
      rw [PiLp.ext_iff]; intro i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, flux_isentropicConservationLaw,
          conserved_isentropicConservationLaw, pairVec_zero, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul]
        rw [hu, shockVelJump]; dsimp [σ]; linarith [sqrt_div_mul_self hdp hdv]
      · simp only [Fin.mk_one, Fin.isValue, flux_isentropicConservationLaw,
          conserved_isentropicConservationLaw, pairVec_one, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul]
        rw [hu, shockVelJump]; dsimp [σ]; linarith [sqrt_div_mul_sqrt_mul hdp hdv]
    · change w_r 0 < w_l 0 at hab; change w_r 1 - w_l 1 = -P.shockVelJump (w_r 0) (w_l 0) at hu
      have hdv := sub_pos.mpr (P.strictAntiOn_specVol hr hl hab); have hdp := sub_pos.mpr hab
      let σ := Real.sqrt ((w_l 0 - w_r 0) / (P.specVol (w_r 0) - P.specVol (w_l 0)))
      have ⟨hs1, hs2⟩ := hspeed_bds hr hab
      refine ⟨σ, ⟨by simpa using hl, by simpa using hr, ?_⟩,
        by simpa using hs1, by simpa using hs2, fun j hj ↦ by
          have : j = 0 := by fin_cases j <;> simp_all
          subst this; simp only [eigenval_isentropicConservationLaw_zero]
          linarith [P.impedance_pos hl, P.impedance_pos hr],
        fun j hj ↦ by fin_cases j <;> simp_all⟩
      rw [PiLp.ext_iff]; intro i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, flux_isentropicConservationLaw,
          conserved_isentropicConservationLaw, pairVec_zero, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul]
        rw [hu, shockVelJump]; dsimp [σ]; linarith [sqrt_div_mul_self hdp hdv]
      · simp only [Fin.mk_one, Fin.isValue, flux_isentropicConservationLaw,
          conserved_isentropicConservationLaw, pairVec_one, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul]
        rw [hu, shockVelJump]; dsimp [σ]; linarith [sqrt_div_mul_sqrt_mul hdp hdv]
  · rintro ⟨σ, ⟨hl, hr, hrh⟩, h1, h2, _⟩
    rw [domain_isentropicConservationLaw] at hl hr
    change 0 < w_l 0 at hl; change 0 < w_r 0 at hr
    have hrh0 := congr_fun (congr_arg WithLp.ofLp hrh) 0
    have hrh1 := congr_fun (congr_arg WithLp.ofLp hrh) 1
    simp only [conserved_isentropicConservationLaw, flux_isentropicConservationLaw, pairVec_zero,
      pairVec_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sub_neg_eq_add] at hrh0 hrh1
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, eigenval_isentropicConservationLaw_zero] at h1 h2
      have hab : w_l 0 < w_r 0 := (P.strictMonoOn_impedance.lt_iff_lt hl hr).mp (by linarith)
      have hσ : σ < 0 := h2.trans (neg_lt_zero.mpr (P.impedance_pos hl))
      have hu : w_r 1 - w_l 1 < 0 :=
        hrh0 ▸ mul_neg_of_neg_of_pos hσ (by linarith [P.strictAntiOn_specVol hl hr hab])
      have hsq : (w_r 1 - w_l 1) ^ 2 =
          (w_r 0 - w_l 0) * (P.specVol (w_l 0) - P.specVol (w_r 0)) := by
        have hne : σ ≠ 0 := hσ.ne
        calc (w_r 1 - w_l 1) ^ 2 = (σ * (w_r 1 - w_l 1)) * ((w_r 1 - w_l 1) / σ) := by field_simp
          _ = _ := by rw [← hrh1, hrh0, mul_div_cancel_left₀ _ hne]; ring
      refine ⟨hl, hr, hab, ?_⟩
      change w_r 1 - w_l 1 = -Real.sqrt ((w_r 0 - w_l 0) * (P.specVol (w_l 0) - P.specVol (w_r 0)))
      rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_neg hu, neg_neg]
    · simp only [Fin.mk_one, Fin.isValue, eigenval_isentropicConservationLaw_one] at h1 h2
      have hab : w_r 0 < w_l 0 := (P.strictMonoOn_impedance.lt_iff_lt hr hl).mp (h1.trans h2)
      have hσ : 0 < σ := (P.impedance_pos hr).trans h1
      have hu : w_r 1 - w_l 1 < 0 :=
        hrh0 ▸ mul_neg_of_pos_of_neg hσ (by linarith [P.strictAntiOn_specVol hr hl hab])
      have hsq : (w_r 1 - w_l 1) ^ 2 =
          (w_l 0 - w_r 0) * (P.specVol (w_r 0) - P.specVol (w_l 0)) := by
        have hne : σ ≠ 0 := hσ.ne'
        calc (w_r 1 - w_l 1) ^ 2 = -(σ * (w_r 1 - w_l 1)) * (-((w_r 1 - w_l 1) / σ)) := by
              field_simp
          _ = _ := by rw [← hrh1, hrh0, mul_div_cancel_left₀ _ hne]; ring
      refine ⟨hl, hr, hab, ?_⟩
      change w_r 1 - w_l 1 = -Real.sqrt ((w_l 0 - w_r 0) * (P.specVol (w_r 0) - P.specVol (w_l 0)))
      rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_neg hu, neg_neg]

/-- Strict Cauchy–Schwarz inequality $(z(p_b) - z(p_a))^2 < (p_b - p_a)(v(p_a) - v(p_b))$ for
$0 < p_a < p_b$. -/
theorem sq_riemannCoord_sub_lt_mul_specVol_sub {p_a p_b : ℝ} (hpa : 0 < p_a) (h : p_a < p_b) :
    (P.riemannCoord p_b - P.riemannCoord p_a) ^ 2 <
      (p_b - p_a) * (P.specVol p_a - P.specVol p_b) := by
  have hpb := hpa.trans h; have hdp := sub_pos.mpr h
  let μ := (P.riemannCoord p_b - P.riemannCoord p_a) / (p_b - p_a)
  have hsub : Icc p_a p_b ⊆ Ioi 0 := fun _ hq ↦ hpa.trans_le hq.1
  have hc1 := P.continuousOn_one_div_impedance hsub
  have hc2 := P.continuousOn_one_div_sq_impedance hsub
  have hpos : 0 < ∫ q in p_a..p_b, (1 / P.impedance q - μ) ^ 2 := by
    refine intervalIntegral.integral_pos h ((hc1.sub continuousOn_const).pow 2)
      (fun _ _ ↦ sq_nonneg _) ?_
    by_cases hμ : 1 / P.impedance p_a = μ
    · refine ⟨p_b, right_mem_Icc.mpr h.le, sq_pos_of_ne_zero ?_⟩
      rw [← hμ]; exact sub_ne_zero.mpr (one_div_lt_one_div_of_lt (P.impedance_pos hpa)
        (P.strictMonoOn_impedance hpa hpb h)).ne
    · exact ⟨p_a, left_mem_Icc.mpr h.le, sq_pos_of_ne_zero (sub_ne_zero.mpr hμ)⟩
  have hex : (fun q ↦ (1 / P.impedance q - μ) ^ 2) =
      fun q ↦ 1 / P.impedance q ^ 2 - (2 * μ) * (1 / P.impedance q) + μ ^ 2 := by ext q; ring
  have hi1 : IntervalIntegrable (fun q ↦ 1 / P.impedance q) volume p_a p_b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h.le).mpr hc1.integrableOn_Icc
  have hi2 : IntervalIntegrable (fun q ↦ 1 / P.impedance q ^ 2) volume p_a p_b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h.le).mpr hc2.integrableOn_Icc
  rw [hex, integral_add (hi2.sub (hi1.const_mul (2 * μ))) intervalIntegrable_const,
    integral_sub hi2 (hi1.const_mul (2 * μ)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, ← P.specVol_sub_eq_integral hpa hpb,
    ← P.riemannCoord_sub_eq_integral hpa hpb] at hpos
  have hid : P.specVol p_a - P.specVol p_b - 2 * μ * (P.riemannCoord p_b - P.riemannCoord p_a) +
      (p_b - p_a) * μ ^ 2 = ((p_b - p_a) * (P.specVol p_a - P.specVol p_b) -
        (P.riemannCoord p_b - P.riemannCoord p_a) ^ 2) / (p_b - p_a) := by
    dsimp [μ]; have : p_b - p_a ≠ 0 := hdp.ne'; field_simp; ring
  rw [hid, div_pos_iff_of_pos_right hdp] at hpos; linarith

/-- Fundamental strict shock-excess inequality
$\sqrt{(p_b - p_a)(v(p_a) - v(p_b))} > z(p_b) - z(p_a)$ for $0 < p_a < p_b$. -/
theorem shockExcess_pos {p_a p_b : ℝ} (hpa : 0 < p_a) (h : p_a < p_b) :
    0 < P.shockExcess p_a p_b := by
  rw [shockExcess, sub_pos, shockVelJump]
  exact (Real.lt_sqrt (sub_pos.mpr (P.strictMonoOn_riemannCoord hpa (hpa.trans h) h)).le).mpr
    (P.sq_riemannCoord_sub_lt_mul_specVol_sub hpa h)

/-- Strict positivity of `shockStrengthMag` for $0 < p_a < p_b$. -/
theorem shockStrengthMag_pos {p_a p_b : ℝ} (hpa : 0 < p_a) (h : p_a < p_b) :
    0 < P.shockStrengthMag p_a p_b := by
  have he := P.shockExcess_pos hpa h
  have hz := P.strictMonoOn_riemannCoord hpa (hpa.trans h) h
  simp only [shockStrengthMag, shockExcess] at *; linarith

/-- Every admissible Lax shock is strictly compressive ($\zeta < 0$). -/
theorem waveStrength_neg_of_isShockWave {k : Fin 2} {w_l w_r : EuclideanSpace ℝ (Fin 2)}
    (h : P.IsShockWave k w_l w_r) : P.waveStrength k w_l w_r < 0 := by
  rw [P.waveStrength_of_isShockWave h]
  have hpa : 0 < aheadPressure k w_l w_r := by fin_cases k <;> simp [h.1, h.2.1]
  exact neg_lt_zero.mpr (P.shockStrengthMag_pos hpa h.2.2.1)

/-- Partial derivative of `shockVelJump` with respect to the behind pressure $p_b > p_a > 0$. -/
theorem hasDerivAt_shockVelJump_right {p_a p_b : ℝ} (hpa : 0 < p_a) (h : p_a < p_b) :
    HasDerivAt (P.shockVelJump p_a)
      (((P.specVol p_a - P.specVol p_b) + (p_b - p_a) / P.impedance p_b ^ 2) /
        (2 * P.shockVelJump p_a p_b)) p_b := by
  have hpb := hpa.trans h
  have h2 : HasDerivAt (fun p ↦ P.specVol p_a - P.specVol p) (1 / P.impedance p_b ^ 2) p_b := by
    convert (hasDerivAt_const p_b (P.specVol p_a)).sub (P.hasDerivAt_specVol hpb) using 1; ring
  have hp := mul_pos (sub_pos.mpr h) (sub_pos.mpr (P.strictAntiOn_specVol hpa hpb h))
  refine ((((hasDerivAt_id p_b).sub_const p_a).mul h2).sqrt hp.ne').congr_deriv ?_
  change (1 * (P.specVol p_a - P.specVol p_b) + (p_b - p_a) * (1 / P.impedance p_b ^ 2)) /
      (2 * Real.sqrt ((p_b - p_a) * (P.specVol p_a - P.specVol p_b))) = _
  simp only [shockVelJump]; ring

/-- Partial derivative of `shockVelJump` with respect to the ahead pressure $p_a \in (0, p_b)$. -/
theorem hasDerivAt_shockVelJump_left {p_a p_b : ℝ} (hpa : 0 < p_a) (h : p_a < p_b) :
    HasDerivAt (fun p ↦ P.shockVelJump p p_b)
      (-((P.specVol p_a - P.specVol p_b) + (p_b - p_a) / P.impedance p_a ^ 2) /
        (2 * P.shockVelJump p_a p_b)) p_a := by
  have hpb := hpa.trans h
  have h1 : HasDerivAt (fun p ↦ p_b - p) (-1) p_a :=
    ((hasDerivAt_const p_a p_b).sub (hasDerivAt_id p_a)).congr_deriv (by ring)
  have hp := mul_pos (sub_pos.mpr h) (sub_pos.mpr (P.strictAntiOn_specVol hpa hpb h))
  refine ((h1.mul ((P.hasDerivAt_specVol hpa).sub_const (P.specVol p_b))).sqrt hp.ne').congr_deriv
    ?_
  change (-1 * (P.specVol p_a - P.specVol p_b) + (p_b - p_a) * (-1 / P.impedance p_a ^ 2)) /
      (2 * Real.sqrt ((p_b - p_a) * (P.specVol p_a - P.specVol p_b))) = _
  simp only [shockVelJump]; ring

private lemma amgm_shockVelJump {c dp dv : ℝ} (hc : 0 < c) (hdp : 0 < dp) (hdv : 0 < dv)
    (hne : c * dv ≠ dp / c) : 2 * Real.sqrt (dp * dv) < (dv + dp / c ^ 2) * c := by
  let X := c * dv; let Y := dp / c
  have hX := mul_pos hc hdv; have hY := div_pos hdp hc
  have hXY : Real.sqrt X * Real.sqrt Y = Real.sqrt (dp * dv) := by
    rw [← Real.sqrt_mul hX.le]; congr 1; dsimp [X, Y]; field_simp
  have hsqne : Real.sqrt X ≠ Real.sqrt Y := fun h ↦ hne (by
    have := congr_arg (· ^ 2) h; rwa [Real.sq_sqrt hX.le, Real.sq_sqrt hY.le] at this)
  have hsum : (dv + dp / c ^ 2) * c = X + Y := by dsimp [X, Y]; field_simp
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hsqne), Real.sq_sqrt hX.le, Real.sq_sqrt hY.le, hXY]

/-- Strict inequality $\frac{\partial}{\partial p_b}\Phi(p_a, p_b) > \frac{1}{c(p_b)} = z'(p_b)$
for $0 < p_a < p_b$ (equivalently $\frac{\partial \Phi}{\partial z_b} > 1$). -/
theorem deriv_shockVelJump_right_gt {p_a p_b : ℝ} (hpa : 0 < p_a) (h : p_a < p_b) :
    1 / P.impedance p_b < deriv (P.shockVelJump p_a) p_b := by
  have hpb := hpa.trans h; have hc := P.impedance_pos hpb
  have hdp := sub_pos.mpr h; have hdv := sub_pos.mpr (P.strictAntiOn_specVol hpa hpb h)
  rw [(P.hasDerivAt_shockVelJump_right hpa h).deriv, shockVelJump,
    div_lt_div_iff₀ hc (mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos hdp hdv)))]
  have hlt := (div_lt_iff₀ (sq_pos_of_pos hc)).mp (P.specVol_sub_bounds hpa h).1
  simpa only [one_mul] using amgm_shockVelJump hc hdp hdv (((div_lt_iff₀ hc).mpr (by linarith)).ne')

/-- Strict inequality $\frac{\partial}{\partial p_a}\Phi(p_a, p_b) < -\frac{1}{c(p_a)} = -z'(p_a)$
for $0 < p_a < p_b$. -/
theorem deriv_shockVelJump_left_lt {p_a p_b : ℝ} (hpa : 0 < p_a) (h : p_a < p_b) :
    deriv (fun p ↦ P.shockVelJump p p_b) p_a < -1 / P.impedance p_a := by
  have hpb := hpa.trans h; have hc := P.impedance_pos hpa
  have hdp := sub_pos.mpr h; have hdv := sub_pos.mpr (P.strictAntiOn_specVol hpa hpb h)
  rw [(P.hasDerivAt_shockVelJump_left hpa h).deriv, shockVelJump,
    div_lt_div_iff₀ (mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos hdp hdv))) hc]
  have hlt := (lt_div_iff₀ (sq_pos_of_pos hc)).mp (P.specVol_sub_bounds hpa h).2
  linarith [amgm_shockVelJump hc hdp hdv (((lt_div_iff₀ hc).mpr (by linarith)).ne)]

/-- Strict monotonicity of `shockExcess` in the behind pressure $p_b \in [p_a, \infty)$. -/
theorem strictMonoOn_shockExcess_right {p_a : ℝ} (hpa : 0 < p_a) :
    StrictMonoOn (P.shockExcess p_a) (Ici p_a) := by
  have hsub : Ici p_a ⊆ Ioi 0 := fun _ hp ↦ hpa.trans_le hp
  have hc : ContinuousOn (P.shockVelJump p_a) (Ici p_a) :=
    ((continuousOn_id.sub continuousOn_const).mul
      (continuousOn_const.sub (P.contDiffOn_specVol.continuousOn.mono hsub))).sqrt
  refine strictMonoOn_of_deriv_pos (convex_Ici p_a)
    (hc.sub ((P.continuousOn_riemannCoord.mono hsub).sub continuousOn_const)) fun p hp ↦ ?_
  rw [interior_Ici] at hp
  have hd : HasDerivAt (P.shockExcess p_a) _ p :=
    (P.hasDerivAt_shockVelJump_right hpa hp).sub
      ((P.hasDerivAt_riemannCoord_impedance (hpa.trans hp)).sub_const (P.riemannCoord p_a))
  rw [hd.deriv]
  linarith [P.deriv_shockVelJump_right_gt hpa hp, (P.hasDerivAt_shockVelJump_right hpa hp).deriv]

/-- Strict monotonicity of `shockStrengthMag` in the behind pressure $p_b \in [p_a, \infty)$. -/
theorem strictMonoOn_shockStrengthMag_right {p_a : ℝ} (hpa : 0 < p_a) :
    StrictMonoOn (P.shockStrengthMag p_a) (Ici p_a) := by
  have hsub : Ici p_a ⊆ Ioi 0 := fun _ hp ↦ hpa.trans_le hp
  have hc : ContinuousOn (P.shockVelJump p_a) (Ici p_a) :=
    ((continuousOn_id.sub continuousOn_const).mul
      (continuousOn_const.sub (P.contDiffOn_specVol.continuousOn.mono hsub))).sqrt
  refine strictMonoOn_of_deriv_pos (convex_Ici p_a) (continuousOn_const.mul
    (hc.add ((P.continuousOn_riemannCoord.mono hsub).sub continuousOn_const))) fun p hp ↦ ?_
  rw [interior_Ici] at hp
  have hd : HasDerivAt (P.shockStrengthMag p_a) _ p :=
    ((P.hasDerivAt_shockVelJump_right hpa hp).add
      ((P.hasDerivAt_riemannCoord_impedance (hpa.trans hp)).sub_const
        (P.riemannCoord p_a))).const_mul (2⁻¹ : ℝ)
  rw [hd.deriv]
  have hcp := one_div_pos.mpr (P.impedance_pos (hpa.trans hp))
  linarith [P.deriv_shockVelJump_right_gt hpa hp, (P.hasDerivAt_shockVelJump_right hpa hp).deriv]

/-- Strict antitonicity of $p \mapsto \Phi(p, p_b) + z(p)$ on $(0, p_b]$. -/
theorem strictAntiOn_shockVelJump_add_riemannCoord_left {p_b : ℝ} :
    StrictAntiOn (fun p ↦ P.shockVelJump p p_b + P.riemannCoord p) (Ioc 0 p_b) := by
  have hsub : Ioc 0 p_b ⊆ Ioi 0 := fun _ hp ↦ hp.1
  have hc : ContinuousOn (fun p ↦ P.shockVelJump p p_b) (Ioc 0 p_b) :=
    ((continuousOn_const.sub continuousOn_id).mul
      ((P.contDiffOn_specVol.continuousOn.mono hsub).sub continuousOn_const)).sqrt
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 p_b)
    (hc.add (P.continuousOn_riemannCoord.mono hsub)) fun p hp ↦ ?_
  rw [interior_Ioc] at hp
  have hd : HasDerivAt (fun q ↦ P.shockVelJump q p_b + P.riemannCoord q) _ p :=
    (P.hasDerivAt_shockVelJump_left hp.1 hp.2).add (P.hasDerivAt_riemannCoord_impedance hp.1)
  have hlt := P.deriv_shockVelJump_left_lt hp.1 hp.2
  rw [(P.hasDerivAt_shockVelJump_left hp.1 hp.2).deriv] at hlt
  rw [hd.deriv]; linarith [show -1 / P.impedance p = -(1 / P.impedance p) by ring]

/-- Strict antitonicity of `shockStrengthMag` in the ahead pressure $p_a \in (0, p_b]$. -/
theorem strictAntiOn_shockStrengthMag_left {p_b : ℝ} :
    StrictAntiOn (fun p ↦ P.shockStrengthMag p p_b) (Ioc 0 p_b) := fun _ hp₁ _ hp₂ hlt ↦ by
  have h1 := P.strictAntiOn_shockVelJump_add_riemannCoord_left hp₁ hp₂ hlt
  have h2 := P.strictMonoOn_riemannCoord hp₁.1 hp₂.1 hlt
  simp only [shockStrengthMag]; linarith

/-- Strict superadditivity $\Phi(a, b) + \Phi(b, c) < \Phi(a, c)$ of `shockVelJump` for
$0 < a < b < c$. -/
theorem shockVelJump_add_lt {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    P.shockVelJump a b + P.shockVelJump b c < P.shockVelJump a c := by
  have hb := ha.trans hab; have hc := hb.trans hbc
  have h1 := sub_pos.mpr hab; have h2 := sub_pos.mpr hbc
  have h3 := sub_pos.mpr (P.strictAntiOn_specVol ha hb hab)
  have h4 := sub_pos.mpr (P.strictAntiOn_specVol hb hc hbc)
  have hne : Real.sqrt ((b - a) * (P.specVol b - P.specVol c)) ≠
      Real.sqrt ((c - b) * (P.specVol a - P.specVol b)) := fun heq ↦ by
    have hsq := congr_arg (· ^ 2) heq
    rw [Real.sq_sqrt (mul_pos h1 h4).le, Real.sq_sqrt (mul_pos h2 h3).le] at hsq
    have hlt1 := mul_lt_mul_of_pos_left (P.specVol_sub_bounds hb hbc).2 h1
    have hlt2 := mul_lt_mul_of_pos_left (P.specVol_sub_bounds ha hab).1 h2
    have : (b - a) * ((c - b) / P.impedance b ^ 2) = (c - b) * ((b - a) / P.impedance b ^ 2) := by
      ring
    linarith
  have hmul : Real.sqrt ((b - a) * (P.specVol a - P.specVol b)) *
      Real.sqrt ((c - b) * (P.specVol b - P.specVol c)) =
      Real.sqrt ((b - a) * (P.specVol b - P.specVol c)) *
      Real.sqrt ((c - b) * (P.specVol a - P.specVol b)) := by
    rw [← Real.sqrt_mul (mul_pos h1 h3).le, ← Real.sqrt_mul (mul_pos h1 h4).le]; congr 1; ring
  simp only [shockVelJump]
  refine (Real.lt_sqrt (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr ?_
  have hsq_pos := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hsq1 := Real.sq_sqrt (mul_pos h1 h3).le; have hsq2 := Real.sq_sqrt (mul_pos h2 h4).le
  have hsq3 := Real.sq_sqrt (mul_pos h1 h4).le; have hsq4 := Real.sq_sqrt (mul_pos h2 h3).le
  nlinarith

/-- Strict submodularity $\Phi(a_1, b_1) + \Phi(a_2, b_2) < \Phi(a_2, b_1) + \Phi(a_1, b_2)$ of
`shockVelJump` for $0 < a_1 < a_2 < b_1 < b_2$. -/
theorem shockVelJump_submodular {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha : a₁ < a₂) (hab : a₂ < b₁) (hb : b₁ < b₂) :
    P.shockVelJump a₁ b₁ + P.shockVelJump a₂ b₂ <
      P.shockVelJump a₂ b₁ + P.shockVelJump a₁ b₂ := by
  have hb₁ := (ha₁.trans ha).trans hab; have hb₂ := hb₁.trans hb
  have hsub : Icc a₁ a₂ ⊆ Ioi 0 := fun _ hq ↦ ha₁.trans_le hq.1
  have hc (b : ℝ) : ContinuousOn (fun a ↦ P.shockVelJump a b) (Icc a₁ a₂) :=
    ((continuousOn_const.sub continuousOn_id).mul
      ((P.contDiffOn_specVol.continuousOn.mono hsub).sub continuousOn_const)).sqrt
  have hF_smono : StrictMonoOn (fun a ↦ P.shockVelJump a b₁ - P.shockVelJump a b₂) (Icc a₁ a₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a₁ a₂) ((hc b₁).sub (hc b₂)) fun a ha_i ↦ ?_
    rw [interior_Icc] at ha_i; have hap := ha₁.trans ha_i.1
    have hab1 := ha_i.2.trans hab; have hab2 := hab1.trans hb
    have hdF : HasDerivAt (fun x ↦ P.shockVelJump x b₁ - P.shockVelJump x b₂) _ a :=
      (P.hasDerivAt_shockVelJump_left hap hab1).sub (P.hasDerivAt_shockVelJump_left hap hab2)
    rw [hdF.deriv]
    have hA1 := sub_pos.mpr hab1; have hA2 := sub_pos.mpr hab2
    have hB1 := sub_pos.mpr (P.strictAntiOn_specVol hap hb₁ hab1)
    have hB2 := sub_pos.mpr (P.strictAntiOn_specVol hap hb₂ hab2)
    let C := 1 / P.impedance a ^ 2
    let t₁ := Real.sqrt ((P.specVol a - P.specVol b₁) / (b₁ - a))
    let t₂ := Real.sqrt ((P.specVol a - P.specVol b₂) / (b₂ - a))
    have ht1p : 0 < t₁ := Real.sqrt_pos.mpr (div_pos hB1 hA1)
    have ht2p : 0 < t₂ := Real.sqrt_pos.mpr (div_pos hB2 hA2)
    have ht1_sq : t₁ ^ 2 = (P.specVol a - P.specVol b₁) / (b₁ - a) :=
      Real.sq_sqrt (div_pos hB1 hA1).le
    have ht1_lt_C : t₁ ^ 2 < C := by
      rw [ht1_sq]; dsimp [C]; rw [div_lt_iff₀ hA1]
      exact (P.specVol_sub_bounds hap hab1).2.trans_eq (by ring)
    have ht2_lt_t1 : t₂ < t₁ := by
      refine Real.sqrt_lt_sqrt (div_pos hB2 hA2).le ((div_lt_div_iff₀ hA2 hA1).mpr ?_)
      have h1' := mul_lt_mul_of_pos_right (P.specVol_sub_bounds hb₁ hb).2 hA1
      have h2' := mul_lt_mul_of_pos_right (P.specVol_sub_bounds hap hab1).1 (sub_pos.mpr hb)
      have heq : ((b₂ - b₁) / P.impedance b₁ ^ 2) * (b₁ - a) =
          ((b₁ - a) / P.impedance b₁ ^ 2) * (b₂ - b₁) := by ring
      nlinarith
    have hft : t₁ + C / t₁ < t₂ + C / t₂ := by
      have hprod : t₁ * t₂ < C := by nlinarith [ht2_lt_t1, ht1_lt_C, ht1p, ht2p]
      have hdiff : (t₂ + C / t₂) - (t₁ + C / t₁) = (t₁ - t₂) * (C - t₁ * t₂) / (t₁ * t₂) := by
        have h1 := ht1p.ne'; have h2 := ht2p.ne'; field_simp; ring
      linarith [div_pos (mul_pos (sub_pos.mpr ht2_lt_t1) (sub_pos.mpr hprod)) (mul_pos ht1p ht2p)]
    have heq_t {b : ℝ} (hA : 0 < b - a) (hB : 0 < P.specVol a - P.specVol b) :
        let t := Real.sqrt ((P.specVol a - P.specVol b) / (b - a))
        (P.specVol a - P.specVol b + (b - a) / P.impedance a ^ 2) / (2 * P.shockVelJump a b) =
          (t + C / t) / 2 := by
      intro t; have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hB hA)
      have htsq : t ^ 2 = (P.specVol a - P.specVol b) / (b - a) := Real.sq_sqrt (div_pos hB hA).le
      have hsq : t * (b - a) = P.shockVelJump a b := by
        dsimp [t, shockVelJump]; rw [sqrt_div_mul_self hB hA]; congr 1; ring
      have h2 := ht.ne'; have h3 := hA.ne'; dsimp [C]
      rw [← hsq, div_eq_div_iff (mul_ne_zero two_ne_zero (mul_ne_zero h2 h3)) two_ne_zero]
      have hmul : (t + 1 / P.impedance a ^ 2 / t) * (2 * (t * (b - a))) =
          2 * (t ^ 2 * (b - a) + (b - a) / P.impedance a ^ 2) := by field_simp
      rw [hmul, htsq, div_mul_cancel₀ _ h3]; ring
    have he1 := heq_t hA1 hB1; have he2 := heq_t hA2 hB2
    have hneg1 : -((P.specVol a - P.specVol b₁) + (b₁ - a) / P.impedance a ^ 2) /
        (2 * P.shockVelJump a b₁) = -(t₁ + C / t₁) / 2 := by rw [neg_div, he1]; ring
    have hneg2 : -((P.specVol a - P.specVol b₂) + (b₂ - a) / P.impedance a ^ 2) /
        (2 * P.shockVelJump a b₂) = -(t₂ + C / t₂) / 2 := by rw [neg_div, he2]; ring
    linarith
  have hlt := hF_smono (left_mem_Icc.mpr ha.le) (right_mem_Icc.mpr ha.le) ha; linarith

end IsentropicPressureLaw

end Papers.arxiv_2411_09086
