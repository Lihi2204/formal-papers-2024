module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: el Houcein el Abdalaoui, Michael Lin, "Mean
   ergodic theorems in $L^r(\mu)$ and $H^r(\mathbb T)$, $0<r<1$", arXiv:2401.00567,
   https://arxiv.org/abs/2401.00567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00567.LrErgodic
public import Mathlib.Dynamics.Ergodic.AddCircleAdd
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Alternating Rokhlin Tower Construction for `Proposition \ref{major}` (`arXiv:2401.00567`, §2)

Constructs the alternating Liouville rotations $\alpha, \beta$ (in bases $2$ and $3$) and the
piecewise-constant Rokhlin tower functions $f_m$ on `UnitAddCircle` with coboundary identities
$f_{m+1} - f_m = h_{m+1} \circ R_m - h_{m+1}$, discontinuity grids, and measure bounds used to
prove `Proposition \ref{major}` in `Papers.arxiv_2401_00567.LrMajorExample`.

## Main declarations
- `liouvilleAlpha`, `liouvilleBeta`, `irrational_liouvilleAlpha`, `irrational_liouvilleBeta`,
  `ergodic_liouvilleAlpha`, `ergodic_liouvilleBeta`: alternating Liouville rotations.
- `epsSeq`, `SSeq`, `L1`, `L2`, `thetaVal`, `thetaMap`, `rotMap`: tower scale sequences and maps.
- `towerE`, `towerF`, `towerG`, `hCob`: tower supports, functions, coboundary transfer,
  together with `L^1`, `L^\infty`, and measure estimates.

## Source correspondence
Section 2 (`Proposition \ref{major}`) of `main.tex` (lines 210–349),
explicitly realizing the Buczolich alternating Rokhlin tower construction on the circle.

## Formalization Notes
None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2401_00567

section TowerParameters

/-- State pair $(\varepsilon_n, \prod_{k \le n} \varepsilon_k)$ for the Rokhlin tower step sizes. -/
@[expose] noncomputable def epsState : ℕ → ℝ × ℝ
  | 0 => (3 / 4, 3 / 4)
  | n + 1 =>
    let p := (epsState n).2
    let q : ℕ := Nat.floor (1 / Real.sqrt p) + 1
    ((q : ℝ)⁻¹, p * (q : ℝ)⁻¹)

/-- Sequence $\varepsilon_n$ with $\varepsilon_0 = 3/4$ and
$\varepsilon_{n+1}^{-1} = \lfloor (\prod_{k=0}^n \varepsilon_k)^{-1/2} \rfloor + 1$. -/
@[expose] noncomputable def epsSeq (n : ℕ) : ℝ := (epsState n).1

/-- Cumulative product $\prod_{k=0}^n \varepsilon_k$. -/
@[expose] noncomputable def epsProd (n : ℕ) : ℝ := (epsState n).2

/-- Integer step divisor $P_n = \varepsilon_{n+1}^{-1}$ at stage $n$. -/
@[expose] noncomputable def epsStepP (n : ℕ) : ℕ := Nat.floor (1 / Real.sqrt (epsProd n)) + 1

lemma epsSeq_def (n : ℕ) : epsSeq n = (epsState n).1 := rfl

lemma epsSeq_pos (n : ℕ) : 0 < epsSeq n := by
  induction n with
  | zero => simp [epsSeq, epsState]
  | succ n _ => dsimp only [epsSeq, epsState]; positivity

private lemma epsProd_pos (n : ℕ) : 0 < epsProd n := by
  induction n with
  | zero => simp [epsProd, epsState]
  | succ n ih => dsimp only [epsProd, epsState]; exact mul_pos ih (by positivity)

lemma epsSeq_succ (n : ℕ) : epsSeq (n + 1) = (epsStepP n : ℝ)⁻¹ := rfl
private lemma epsProd_succ (n : ℕ) : epsProd (n + 1) = epsProd n * epsSeq (n + 1) := rfl

private lemma epsProd_lt_one (n : ℕ) : epsProd n < 1 := by
  induction n with
  | zero => simp [epsProd, epsState]; norm_num
  | succ n ih =>
    rw [epsProd_succ, epsSeq_succ]
    have hp : (1 : ℝ) ≤ (epsStepP n : ℝ) := by
      have : 1 ≤ epsStepP n := by dsimp only [epsStepP]; omega
      exact_mod_cast this
    have hinv : (epsStepP n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
    calc epsProd n * (epsStepP n : ℝ)⁻¹
        ≤ epsProd n * 1 := mul_le_mul_of_nonneg_left hinv (epsProd_pos n).le
      _ < 1 := by simpa using ih

lemma two_le_epsStepP (n : ℕ) : 2 ≤ epsStepP n := by
  have hp1 : 1 < 1 / Real.sqrt (epsProd n) := by
    rw [one_div, one_lt_inv₀ (Real.sqrt_pos.mpr (epsProd_pos n))]
    exact Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using epsProd_lt_one n)
  have hfl : 1 ≤ Nat.floor (1 / Real.sqrt (epsProd n)) := Nat.le_floor (by simpa using hp1.le)
  dsimp only [epsStepP]; omega

lemma epsSeq_le_three_fourths (n : ℕ) : epsSeq n ≤ 3 / 4 := by
  induction n with
  | zero => simp [epsSeq, epsState]
  | succ n _ =>
    rw [epsSeq_succ]
    have h2 : (2 : ℝ) ≤ (epsStepP n : ℝ) := by exact_mod_cast two_le_epsStepP n
    have hinv : (epsStepP n : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ zero_lt_two h2
    linarith

lemma epsSeq_le_one (n : ℕ) : epsSeq n ≤ 1 :=
  (epsSeq_le_three_fourths n).trans (by norm_num)

private lemma epsProd_le_pow (n : ℕ) : epsProd n ≤ (3 / 4 : ℝ) ^ (n + 1) := by
  induction n with
  | zero => simp [epsProd, epsState]
  | succ n ih =>
    rw [epsProd_succ, pow_succ]
    exact mul_le_mul ih (epsSeq_le_three_fourths _) (epsSeq_pos _).le (by positivity)

private lemma epsSeq_sq_lt_epsProd (n : ℕ) : epsSeq (n + 1) ^ 2 < epsProd n := by
  have hp_pos : 0 < epsProd n := epsProd_pos n
  have hsq_pos : 0 < Real.sqrt (epsProd n) := Real.sqrt_pos.mpr hp_pos
  have hlt : 1 / Real.sqrt (epsProd n) < (epsStepP n : ℝ) := by
    dsimp only [epsStepP]; push_cast; exact Nat.lt_floor_add_one _
  have hinv : epsSeq (n + 1) < Real.sqrt (epsProd n) := by
    rw [epsSeq_succ]
    exact inv_lt_of_inv_lt₀ hsq_pos (by simpa [one_div] using hlt)
  have hsq : epsSeq (n + 1) ^ 2 < Real.sqrt (epsProd n) ^ 2 :=
    pow_lt_pow_left₀ hinv (epsSeq_pos _).le two_ne_zero
  rwa [Real.sq_sqrt hp_pos.le] at hsq

private lemma epsSeq_cube_lt_epsProd (n : ℕ) : epsSeq n ^ 3 < epsProd n := by
  cases n with
  | zero => simp [epsSeq, epsProd, epsState]; norm_num
  | succ n =>
    rw [pow_succ, epsProd_succ]
    exact mul_lt_mul_of_pos_right (epsSeq_sq_lt_epsProd n) (epsSeq_pos _)

lemma summable_epsSeq_rpow_of_pos {p : ℝ} (hp : 0 < p) :
    Summable (fun n : ℕ ↦ epsSeq n ^ p) := by
  have hexp : 0 < p / 2 := by linarith
  let q : ℝ := (3 / 4 : ℝ) ^ (p / 2)
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := Real.rpow_lt_one (by positivity) (by norm_num) hexp
  have hgeom : Summable (fun n : ℕ ↦ q ^ n) := summable_geometric_of_lt_one hq_nn hq_lt
  rw [← summable_nat_add_iff 1]
  refine hgeom.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (epsSeq_pos _).le _) fun n ↦ ?_
  have h1 : epsSeq (n + 1) ^ 2 ≤ (3 / 4 : ℝ) ^ (n + 1) :=
    (epsSeq_sq_lt_epsProd n).le.trans (epsProd_le_pow n)
  have h2 : (epsSeq (n + 1) ^ 2) ^ (p / 2) ≤ ((3 / 4 : ℝ) ^ (n + 1)) ^ (p / 2) :=
    Real.rpow_le_rpow (sq_nonneg _) h1 hexp.le
  have hl : (epsSeq (n + 1) ^ 2) ^ (p / 2) = epsSeq (n + 1) ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (epsSeq_pos _).le]
    congr 1; push_cast; ring
  have hrhs : ((3 / 4 : ℝ) ^ (n + 1)) ^ (p / 2) = q ^ (n + 1) := by
    dsimp only [q]
    rw [← Real.rpow_natCast (3 / 4 : ℝ), ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast ((3 / 4 : ℝ) ^ (p / 2)), ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  calc epsSeq (n + 1) ^ p ≤ q ^ (n + 1) := by rw [← hl, ← hrhs]; exact h2
    _ ≤ q ^ n := pow_le_pow_of_le_one hq_nn hq_lt.le (Nat.le_succ n)

lemma summable_epsSeq_rpow {r : ℝ} (hr1 : r < 1 / 3) :
    Summable (fun n : ℕ ↦ epsSeq n ^ (1 - 3 * r)) :=
  summable_epsSeq_rpow_of_pos (by linarith)

lemma summable_epsSeq : Summable epsSeq := by
  simpa using summable_epsSeq_rpow_of_pos (p := 1) zero_lt_one

/-- Cumulative tower height product $S_m = \prod_{k < m} P_k$. -/
@[expose] noncomputable def SSeq : ℕ → ℕ
  | 0 => 1
  | m + 1 => epsStepP m * SSeq m

lemma SSeq_zero : SSeq 0 = 1 := rfl
lemma SSeq_succ (m : ℕ) : SSeq (m + 1) = epsStepP m * SSeq m := rfl

lemma SSeq_pos (m : ℕ) : 0 < SSeq m := by
  induction m with
  | zero => simp [SSeq]
  | succ m ih => rw [SSeq_succ]; exact Nat.mul_pos (by have := two_le_epsStepP m; omega) ih

lemma SSeq_le_succ (m : ℕ) : SSeq m ≤ SSeq (m + 1) := by
  rw [SSeq_succ]
  have hp : 1 ≤ epsStepP m := by have := two_le_epsStepP m; omega
  exact Nat.le_mul_of_pos_left _ hp

private lemma epsProd_mul_SSeq (m : ℕ) : epsProd m * (SSeq m : ℝ) = 3 / 4 := by
  induction m with
  | zero => simp [epsProd, epsState, SSeq]
  | succ m ih =>
    rw [epsProd_succ, epsSeq_succ, SSeq_succ, Nat.cast_mul]
    have hp : (epsStepP m : ℝ) ≠ 0 := by
      exact_mod_cast (by have := two_le_epsStepP m; omega : epsStepP m ≠ 0)
    calc epsProd m * (epsStepP m : ℝ)⁻¹ * ((epsStepP m : ℝ) * (SSeq m : ℝ))
        = (epsProd m * (SSeq m : ℝ)) * ((epsStepP m : ℝ)⁻¹ * (epsStepP m : ℝ)) := by ring
      _ = 3 / 4 := by rw [ih, inv_mul_cancel₀ hp, mul_one]

lemma SSeq_mul_epsSeq_cube_lt_one (m : ℕ) : (SSeq m : ℝ) * epsSeq m ^ 3 < 1 := by
  have h1 := mul_lt_mul_of_pos_left (epsSeq_cube_lt_epsProd m)
    (by exact_mod_cast SSeq_pos m : (0 : ℝ) < SSeq m)
  rw [mul_comm (SSeq m : ℝ) (epsProd m), epsProd_mul_SSeq m] at h1
  linarith

/-- Integer upper bound on $\varepsilon_m^{-1}$. -/
@[expose] noncomputable def invEps : ℕ → ℕ
  | 0 => 2
  | m + 1 => epsStepP m

lemma invEps_pos (m : ℕ) : 0 < invEps m := by
  cases m with
  | zero => simp [invEps]
  | succ m => have := two_le_epsStepP m; dsimp [invEps]; omega

lemma inv_invEps_le_epsSeq (m : ℕ) : (invEps m : ℝ)⁻¹ ≤ epsSeq m := by
  cases m with
  | zero => simp [invEps, epsSeq, epsState]; norm_num
  | succ m => simp [invEps, epsSeq_succ]

lemma epsSeq_inv_le_invEps (m : ℕ) : (epsSeq m)⁻¹ ≤ (invEps m : ℝ) := by
  have hpos : (0 : ℝ) < (invEps m : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast invEps_pos m)
  simpa [inv_inv] using inv_anti₀ hpos (inv_invEps_le_epsSeq m)

/-- Block averaging horizon $L_1(m)$ at stage $m$. -/
@[expose] noncomputable def L1 (m : ℕ) : ℕ :=
  2 * epsStepP m * SSeq m * invEps m

/-- Exact drift-comparison horizon $L_2(m)$ at stage $m$. -/
@[expose] noncomputable def L2 (m : ℕ) : ℕ :=
  4 * L1 m * SSeq (m + 1) * invEps m

lemma L1_def (m : ℕ) : L1 m = 2 * epsStepP m * SSeq m * invEps m := rfl

lemma L2_def (m : ℕ) : L2 m = 4 * L1 m * SSeq (m + 1) * invEps m := rfl

lemma L1_pos (m : ℕ) : 0 < L1 m := by
  dsimp [L1]
  have := two_le_epsStepP m
  have := SSeq_pos m
  have := invEps_pos m
  positivity

lemma L2_pos (m : ℕ) : 0 < L2 m := by
  dsimp [L2]
  have := L1_pos m
  have := SSeq_pos (m + 1)
  have := invEps_pos m
  positivity

lemma four_mul_L1_mul_SSeq_div_le_epsSeq {m N : ℕ} (hN : L2 m < N) :
    4 * (L1 m : ℝ) * (SSeq (m + 1) : ℝ) / (N : ℝ) ≤ epsSeq m := by
  have hinv_pos : (0 : ℝ) < invEps m := by exact_mod_cast invEps_pos m
  have hL2_le : (4 * L1 m * SSeq (m + 1) * invEps m : ℝ) ≤ N := by
    exact_mod_cast (by simpa [L2] using hN.le)
  have hden_pos : (0 : ℝ) < 4 * (L1 m : ℝ) * (SSeq (m + 1) : ℝ) * (invEps m : ℝ) := by
    have := L1_pos m
    have := SSeq_pos (m + 1)
    positivity
  calc 4 * (L1 m : ℝ) * (SSeq (m + 1) : ℝ) / (N : ℝ)
      ≤ 4 * (L1 m : ℝ) * (SSeq (m + 1) : ℝ) /
          (4 * (L1 m : ℝ) * (SSeq (m + 1) : ℝ) * (invEps m : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hL2_le
    _ = (invEps m : ℝ)⁻¹ := by
        have h1 : (L1 m : ℝ) ≠ 0 := by exact_mod_cast (L1_pos m).ne'
        have h2 : (SSeq (m + 1) : ℝ) ≠ 0 := by exact_mod_cast (SSeq_pos (m + 1)).ne'
        field_simp [h1, h2, hinv_pos.ne']
    _ ≤ epsSeq m := inv_invEps_le_epsSeq m

/-- Alternating Liouville base ($3$ at even stages, $2$ at odd stages). -/
@[expose] def baseAt (m : ℕ) : ℕ := if m % 2 = 0 then 3 else 2

private lemma two_le_baseAt (m : ℕ) : 2 ≤ baseAt m := by
  dsimp [baseAt]; split_ifs <;> norm_num

/-- State pair `(expSeq m, DSeq m)` for alternating exponents and cumulative denominators. -/
@[expose] noncomputable def expState : ℕ → ℕ × ℕ
  | 0 =>
    let e0 := max (L2 0 + 10) (16 * epsStepP 0 ^ 2 * SSeq 1 * invEps 0 ^ 3 + 10)
    (e0, 3 ^ e0)
  | 1 =>
    let p0 := expState 0
    let e1 := max (p0.1 + 2)
      (max (L2 1 + 10) (16 * epsStepP 1 ^ 2 * SSeq 2 * invEps 1 ^ 3 + 10))
    (e1, p0.2 * 2 ^ e1)
  | m + 2 =>
    let p1 := expState (m + 1)
    let e2 := max (p1.1 + m + 4)
      (max (100 * p1.2 * L2 m * SSeq (m + 1) * invEps m ^ 4 + 10)
        (16 * epsStepP (m + 2) ^ 2 * SSeq (m + 3) * invEps (m + 2) ^ 3 + 10))
    (e2, p1.2 * baseAt (m + 2) ^ e2)

/-- Alternating lacunary exponent sequence at stage $m$. -/
@[expose] noncomputable def expSeq (m : ℕ) : ℕ := (expState m).1

/-- Cumulative denominator $D_m = \prod_{k \le m} Q_k$. -/
@[expose] noncomputable def DSeq (m : ℕ) : ℕ := (expState m).2

/-- Rational approximation denominator $Q_m = \mathrm{baseAt}(m)^{\mathrm{expSeq}(m)}$. -/
@[expose] noncomputable def QSeq (m : ℕ) : ℕ := baseAt m ^ expSeq m

private lemma DSeq_zero : DSeq 0 = QSeq 0 := by
  simp [DSeq, QSeq, expSeq, expState, baseAt]

private lemma DSeq_succ (m : ℕ) : DSeq (m + 1) = DSeq m * QSeq (m + 1) := by
  cases m with
  | zero => simp [DSeq, QSeq, expSeq, expState, baseAt]
  | succ m => rfl

lemma QSeq_pos (m : ℕ) : 0 < QSeq m := by
  dsimp [QSeq]
  exact pow_pos (by have := two_le_baseAt m; omega) _

lemma DSeq_pos (m : ℕ) : 0 < DSeq m := by
  induction m with
  | zero => rw [DSeq_zero]; exact QSeq_pos 0
  | succ m ih => rw [DSeq_succ]; exact Nat.mul_pos ih (QSeq_pos _)

lemma QSeq_dvd_DSeq {k m : ℕ} (hk : k ≤ m) : QSeq k ∣ DSeq m := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := by omega
    rw [DSeq_zero]
  | succ m ih =>
    rw [DSeq_succ]
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (ih (Nat.lt_succ_iff.mp hlt)) _

lemma DSeq_dvd_DSeq {k m : ℕ} (hk : k ≤ m) : DSeq k ∣ DSeq m := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact dvd_refl _
  | succ m ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact dvd_refl _
    · rw [DSeq_succ]; exact dvd_mul_of_dvd_left (ih (Nat.lt_succ_iff.mp hlt)) _

lemma QSeq_mul_succ_dvd_DSeq {k m : ℕ} (hk : k ≤ m) :
    QSeq k * QSeq (k + 1) ∣ DSeq (m + 1) := by
  have hk_dvd : QSeq k ∣ DSeq k := QSeq_dvd_DSeq le_rfl
  have hmul : QSeq k * QSeq (k + 1) ∣ DSeq k * QSeq (k + 1) :=
    mul_dvd_mul_right hk_dvd (QSeq (k + 1))
  rw [← DSeq_succ] at hmul
  exact hmul.trans (DSeq_dvd_DSeq (Nat.succ_le_succ hk))

private lemma expSeq_succ_ge (m : ℕ) : expSeq m + 2 ≤ expSeq (m + 1) := by
  cases m with
  | zero => simp only [expSeq, expState]; exact le_max_left _ _
  | succ m => simp only [expSeq, expState]; exact le_trans (by omega) (le_max_left _ _)

private lemma expSeq_succ_succ_ge (m : ℕ) : expSeq (m + 1) + m + 4 ≤ expSeq (m + 2) := by
  simp only [expSeq, expState]; exact le_max_left _ _

private lemma expSeq_strictMono : StrictMono expSeq :=
  strictMono_nat_of_lt_succ fun m ↦ lt_of_lt_of_le (by omega) (expSeq_succ_ge m)

private lemma expSeq_lt_QSeq (m : ℕ) : expSeq m < QSeq m := by
  dsimp [QSeq]
  exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (two_le_baseAt m) (expSeq m))

private lemma tower_QSeq_ge (m : ℕ) :
    16 * epsStepP m ^ 2 * SSeq (m + 1) * invEps m ^ 3 + 10 ≤ QSeq m := by
  refine le_trans ?_ (expSeq_lt_QSeq m).le
  cases m with
  | zero => exact le_max_right _ _
  | succ m =>
    cases m with
    | zero => exact (le_max_right _ _).trans (le_max_right _ _)
    | succ m => exact (le_max_right _ _).trans (le_max_right _ _)

lemma drift_QSeq_ge (m : ℕ) :
    100 * DSeq (m + 1) * L2 m * SSeq (m + 1) * invEps m ^ 4 + 10 ≤ QSeq (m + 2) :=
  le_trans ((le_max_left _ _).trans (le_max_right _ _)) (expSeq_lt_QSeq (m + 2)).le

private lemma sixteen_mul_epsStepP_sq_le_QSeq (m : ℕ) : 16 * epsStepP m ^ 2 ≤ QSeq m := by
  have hS : 1 ≤ SSeq (m + 1) := SSeq_pos (m + 1)
  have hi : 1 ≤ invEps m ^ 3 := Nat.one_le_pow 3 _ (invEps_pos m)
  have h1 : 16 * epsStepP m ^ 2 ≤ 16 * epsStepP m ^ 2 * SSeq (m + 1) * invEps m ^ 3 := by
    calc 16 * epsStepP m ^ 2
        = 16 * epsStepP m ^ 2 * 1 * 1 := by ring
      _ ≤ 16 * epsStepP m ^ 2 * SSeq (m + 1) * invEps m ^ 3 := by gcongr
  exact h1.trans (by have := tower_QSeq_ge m; omega)

section Lacunary

/-- Lacunary series $\sum_{k=0}^\infty q^{-e(k)}$ in base $q$. -/
@[expose] noncomputable def lacunaryReal (q : ℕ) (e : ℕ → ℕ) : ℝ :=
  ∑' k : ℕ, (1 / (q : ℝ)) ^ e k

/-- Truncated numerator $\sum_{k=0}^m q^{e(m) - e(k)}$ of the lacunary series. -/
@[expose] noncomputable def lacunaryNum (q : ℕ) (e : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (m + 1), q ^ (e m - e k)

private lemma summable_lacunary {q : ℕ} (hq : 2 ≤ q) {e : ℕ → ℕ} (he : StrictMono e) :
    Summable (fun k : ℕ ↦ (1 / (q : ℝ)) ^ e k) := by
  have hq0 : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
  have hq1 : (1 / (q : ℝ)) < 1 := by
    rw [one_div, inv_lt_one_iff₀]; right; exact_mod_cast (by omega : 1 < q)
  exact (summable_geometric_of_lt_one hq0 hq1).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦
    pow_le_pow_of_le_one hq0 hq1.le (he.id_le k)

private lemma lacunary_add_le {e : ℕ → ℕ} (he : StrictMono e) (m n : ℕ) :
    e (m + 1) + n ≤ e (n + (m + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := he (Nat.lt_succ_self (n + (m + 1)))
    rw [Nat.succ_add]; omega

private lemma lacunaryReal_split {q : ℕ} (hq : 2 ≤ q) {e : ℕ → ℕ} (he : StrictMono e) (m : ℕ) :
    lacunaryReal q e = (∑ k ∈ Finset.range (m + 1), (1 / (q : ℝ)) ^ e k) +
      ∑' n : ℕ, (1 / (q : ℝ)) ^ e (n + (m + 1)) := by
  simpa [lacunaryReal] using ((summable_lacunary hq he).sum_add_tsum_nat_add (m + 1)).symm

private lemma lacunaryTail_pos {q : ℕ} (hq : 2 ≤ q) {e : ℕ → ℕ} (he : StrictMono e) (m : ℕ) :
    0 < ∑' n : ℕ, (1 / (q : ℝ)) ^ e (n + (m + 1)) := by
  have hs : Summable (fun n : ℕ ↦ (1 / (q : ℝ)) ^ e (n + (m + 1))) :=
    (summable_nat_add_iff (f := fun k : ℕ ↦ (1 / (q : ℝ)) ^ e k) (m + 1)).mpr
      (summable_lacunary hq he)
  exact hs.tsum_pos (fun _ ↦ by positivity) 0 (by positivity)

private lemma lacunaryTail_le {q : ℕ} (hq : 2 ≤ q) {e : ℕ → ℕ} (he : StrictMono e) (m : ℕ) :
    (∑' n : ℕ, (1 / (q : ℝ)) ^ e (n + (m + 1))) ≤
      ((q : ℝ) / ((q : ℝ) - 1)) * (1 / (q : ℝ)) ^ e (m + 1) := by
  have hq0 : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
  have hq1 : (1 / (q : ℝ)) < 1 := by
    rw [one_div, inv_lt_one_iff₀]; right; exact_mod_cast (by omega : 1 < q)
  have hs : Summable (fun n : ℕ ↦ (1 / (q : ℝ)) ^ e (n + (m + 1))) :=
    (summable_nat_add_iff (f := fun k : ℕ ↦ (1 / (q : ℝ)) ^ e k) (m + 1)).mpr
      (summable_lacunary hq he)
  have hg : Summable (fun n : ℕ ↦ (1 / (q : ℝ)) ^ e (m + 1) * (1 / (q : ℝ)) ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hle : ∑' n : ℕ, (1 / (q : ℝ)) ^ e (n + (m + 1)) ≤
      ∑' n : ℕ, (1 / (q : ℝ)) ^ e (m + 1) * (1 / (q : ℝ)) ^ n := by
    refine hs.tsum_le_tsum (fun n ↦ ?_) hg
    rw [← pow_add]
    exact pow_le_pow_of_le_one hq0 hq1.le (lacunary_add_le he m n)
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1] at hle
  have hqr : (1 - 1 / (q : ℝ))⁻¹ = (q : ℝ) / ((q : ℝ) - 1) := by
    have hq_ne : (q : ℝ) ≠ 0 := by positivity
    have hq1_ne : (q : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    field_simp
  rw [hqr, mul_comm] at hle
  exact hle

private lemma lacunaryNum_eq_mul {q : ℕ} (hq : 2 ≤ q) {e : ℕ → ℕ} (he : StrictMono e) (m : ℕ) :
    (lacunaryNum q e m : ℝ) = (q : ℝ) ^ e m *
      ∑ k ∈ Finset.range (m + 1), (1 / (q : ℝ)) ^ e k := by
  rw [Finset.mul_sum]
  dsimp only [lacunaryNum]
  push_cast
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : e k ≤ e m := he.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [one_div, inv_pow]
  have hp : (q : ℝ) ^ (e m - e k) * (q : ℝ) ^ e k = (q : ℝ) ^ e m := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [← hp, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq_ne), mul_one]

private lemma irrational_lacunary {q : ℕ} (hq : 2 ≤ q) {e : ℕ → ℕ}
    (he_gap : ∀ m : ℕ, e m + m + 2 ≤ e (m + 1)) :
    Irrational (lacunaryReal q e) := by
  have he : StrictMono e :=
    strictMono_nat_of_lt_succ fun m ↦ lt_of_lt_of_le (by omega) (he_gap m)
  rw [irrational_iff_ne_rational]
  intro a b hb0 hrat
  let d : ℕ := b.natAbs
  have hd_pos : 1 ≤ d := Int.natAbs_pos.mpr hb0
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (d : ℝ) * lacunaryReal q e = (z : ℝ) := by
    rcases Int.natAbs_eq b with hb | hb
    · exact ⟨a, by rw [hrat, show (b : ℝ) = d by dsimp [d]; rw [hb]; simp]; field_simp⟩
    · refine ⟨-a, ?_⟩
      rw [hrat, show (b : ℝ) = -d by dsimp [d]; rw [hb]; simp, Int.cast_neg]; field_simp
  let tail : ℝ := ∑' n : ℕ, (1 / (q : ℝ)) ^ e (n + (d + 1))
  have hmul : (d : ℝ) * (q : ℝ) ^ e d * tail =
      (z : ℝ) * (q : ℝ) ^ e d - (d : ℝ) * (lacunaryNum q e d : ℝ) := by
    have h1 := congrArg (fun t : ℝ ↦ (d : ℝ) * (q : ℝ) ^ e d * t) (lacunaryReal_split hq he d)
    change _ = (d : ℝ) * (q : ℝ) ^ e d *
      ((∑ k ∈ Finset.range (d + 1), (1 / (q : ℝ)) ^ e k) + tail) at h1
    rw [mul_add, mul_assoc (d : ℝ) ((q : ℝ) ^ e d)
      (∑ k ∈ Finset.range (d + 1), (1 / (q : ℝ)) ^ e k), ← lacunaryNum_eq_mul hq he d,
      mul_right_comm (d : ℝ) ((q : ℝ) ^ e d) (lacunaryReal q e), hz] at h1
    linarith
  have hpos : 0 < (d : ℝ) * (q : ℝ) ^ e d * tail :=
    mul_pos (mul_pos (by exact_mod_cast hd_pos) (by positivity)) (lacunaryTail_pos hq he d)
  have hlt1 : (d : ℝ) * (q : ℝ) ^ e d * tail < 1 := by
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hratio_le : (q : ℝ) / ((q : ℝ) - 1) ≤ (q : ℝ) :=
      div_le_self (by positivity) (by linarith)
    have hpow_gtR : (q : ℝ) * (d : ℝ) < (q : ℝ) ^ (d + 2) := by
      have h2 : d < q ^ (d + 1) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
        ((Nat.pow_le_pow_left hq d).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ d)))
      exact_mod_cast (by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left h2 (by omega))
    have hle_e : e d ≤ e (d + 1) := (he (Nat.lt_succ_self d)).le
    have hq_ne : (q : ℝ) ≠ 0 := by positivity
    have hq0 : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
    have hq1 : (1 / (q : ℝ)) ≤ 1 := by rw [one_div]; exact inv_le_one_of_one_le₀ (by linarith)
    have hpow : (1 / (q : ℝ)) ^ e (d + 1) =
        (1 / (q : ℝ)) ^ e d * (1 / (q : ℝ)) ^ (e (d + 1) - e d) := by
      rw [← pow_add, Nat.add_sub_cancel' hle_e]
    have hqpow : (q : ℝ) ^ e d * (1 / (q : ℝ)) ^ e d = 1 := by
      rw [← mul_pow, mul_one_div_cancel hq_ne, one_pow]
    calc (d : ℝ) * (q : ℝ) ^ e d * tail
        ≤ (d : ℝ) * (q : ℝ) ^ e d *
            (((q : ℝ) / ((q : ℝ) - 1)) * (1 / (q : ℝ)) ^ e (d + 1)) := by
          gcongr; exact lacunaryTail_le hq he d
      _ ≤ (d : ℝ) * (q : ℝ) ^ e d * ((q : ℝ) * (1 / (q : ℝ)) ^ e (d + 1)) := by gcongr
      _ = ((q : ℝ) * (d : ℝ)) * ((q : ℝ) ^ e d * (1 / (q : ℝ)) ^ e d) *
            (1 / (q : ℝ)) ^ (e (d + 1) - e d) := by rw [hpow]; ring
      _ = ((q : ℝ) * (d : ℝ)) * (1 / (q : ℝ)) ^ (e (d + 1) - e d) := by rw [hqpow, mul_one]
      _ ≤ ((q : ℝ) * (d : ℝ)) * (1 / (q : ℝ)) ^ (d + 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 (by have := he_gap d; omega))
            (by positivity)
      _ < (q : ℝ) ^ (d + 2) * (1 / (q : ℝ)) ^ (d + 2) :=
          mul_lt_mul_of_pos_right hpow_gtR (by positivity)
      _ = 1 := by rw [← mul_pow, mul_one_div_cancel hq_ne, one_pow]
  have hint_eq : (d : ℝ) * (q : ℝ) ^ e d * tail =
      ((z * (q : ℤ) ^ e d - (d : ℤ) * (lacunaryNum q e d : ℤ) : ℤ) : ℝ) := by
    rw [hmul]; push_cast; ring
  rw [hint_eq] at hpos hlt1
  have h1 : (0 : ℤ) < z * (q : ℤ) ^ e d - (d : ℤ) * (lacunaryNum q e d : ℤ) := by
    exact_mod_cast hpos
  have h2 : z * (q : ℤ) ^ e d - (d : ℤ) * (lacunaryNum q e d : ℤ) < (1 : ℤ) := by
    exact_mod_cast hlt1
  omega

end Lacunary

/-- Lacunary exponent sequence for base-$2$ rotation $\alpha$. -/
@[expose] noncomputable def liouvilleA (j : ℕ) : ℕ := expSeq (2 * j + 1)

/-- Lacunary exponent sequence for base-$3$ rotation $\beta$. -/
@[expose] noncomputable def liouvilleB (j : ℕ) : ℕ := expSeq (2 * j)

private lemma liouvilleA_gap (j : ℕ) : liouvilleA j + j + 2 ≤ liouvilleA (j + 1) := by
  dsimp [liouvilleA]
  have h1 := expSeq_succ_ge (2 * j + 1)
  have h2 := expSeq_succ_succ_ge (2 * j + 1)
  rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega]
  omega

private lemma liouvilleB_gap (j : ℕ) : liouvilleB j + j + 2 ≤ liouvilleB (j + 1) := by
  dsimp [liouvilleB]
  have h1 := expSeq_succ_ge (2 * j)
  have h2 := expSeq_succ_succ_ge (2 * j)
  rw [show 2 * (j + 1) = 2 * j + 2 by omega]
  omega

private lemma liouvilleA_strictMono : StrictMono liouvilleA :=
  strictMono_nat_of_lt_succ fun j ↦ lt_of_lt_of_le (by omega) (liouvilleA_gap j)

private lemma liouvilleB_strictMono : StrictMono liouvilleB :=
  strictMono_nat_of_lt_succ fun j ↦ lt_of_lt_of_le (by omega) (liouvilleB_gap j)

/-- Lacunary base-2 irrational rotation parameter $\alpha$. -/
@[expose] noncomputable def liouvilleAlpha : ℝ := lacunaryReal 2 liouvilleA

/-- Lacunary base-3 irrational rotation parameter $\beta$. -/
@[expose] noncomputable def liouvilleBeta : ℝ := lacunaryReal 3 liouvilleB

lemma irrational_liouvilleAlpha : Irrational liouvilleAlpha :=
  irrational_lacunary (by norm_num) liouvilleA_gap

lemma irrational_liouvilleBeta : Irrational liouvilleBeta :=
  irrational_lacunary (by norm_num) liouvilleB_gap

private lemma ergodic_add_right_of_irrational {α : ℝ} (hα : Irrational α) :
    Ergodic (· + (α : UnitAddCircle)) (volume : Measure UnitAddCircle) := by
  have hord : addOrderOf (α : UnitAddCircle) = 0 := by
    rw [addOrderOf_eq_zero_iff]
    intro hfin
    rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hfin
    obtain ⟨n, hn0, heq⟩ := hfin
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at heq
    obtain ⟨m, hm⟩ := heq
    rw [nsmul_eq_mul, zsmul_eq_mul, mul_one] at hm
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
    exact hα ⟨(m : ℚ) / (n : ℚ), by push_cast; exact (div_eq_iff hn_ne).mpr (by linarith)⟩
  exact AddCircle.ergodic_add_right.mpr hord

lemma ergodic_liouvilleAlpha :
    Ergodic (· + (liouvilleAlpha : UnitAddCircle)) (volume : Measure UnitAddCircle) :=
  ergodic_add_right_of_irrational irrational_liouvilleAlpha

lemma ergodic_liouvilleBeta :
    Ergodic (· + (liouvilleBeta : UnitAddCircle)) (volume : Measure UnitAddCircle) :=
  ergodic_add_right_of_irrational irrational_liouvilleBeta

/-- Truncated rational numerator for $\alpha$ at step $j$. -/
@[expose] noncomputable def alphaNum (j : ℕ) : ℕ := lacunaryNum 2 liouvilleA j

/-- Truncated rational numerator for $\beta$ at step $j$. -/
@[expose] noncomputable def betaNum (j : ℕ) : ℕ := lacunaryNum 3 liouvilleB j

private lemma odd_alphaNum (j : ℕ) : Odd (alphaNum j) := by
  dsimp only [alphaNum, lacunaryNum]
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
  have heven : Even (∑ k ∈ Finset.range j, 2 ^ (liouvilleA j - liouvilleA k)) := by
    refine Finset.even_sum _ fun k hk ↦ ?_
    have hlt : liouvilleA k < liouvilleA j := liouvilleA_strictMono (Finset.mem_range.mp hk)
    exact even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  exact heven.add_one

private lemma not_dvd_three_betaNum (j : ℕ) : ¬ 3 ∣ betaNum j := by
  dsimp only [betaNum, lacunaryNum]
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
  have hdvd : 3 ∣ ∑ k ∈ Finset.range j, 3 ^ (liouvilleB j - liouvilleB k) := by
    refine Finset.dvd_sum fun k hk ↦ ?_
    have hlt : liouvilleB k < liouvilleB j := liouvilleB_strictMono (Finset.mem_range.mp hk)
    exact dvd_pow_self 3 (by omega)
  intro h3
  have h1 : 3 ∣ 1 := (Nat.dvd_add_right hdvd).mp h3
  omega

/-- Rational numerator at alternating stage $m$. -/
@[expose] noncomputable def numVal (m : ℕ) : ℕ :=
  if m % 2 = 0 then betaNum (m / 2) else alphaNum (m / 2)

/-- Rational approximation angle $r_m = \mathrm{numVal}(m) / Q_m$ at stage $m$. -/
@[expose] noncomputable def rVal (m : ℕ) : ℝ := (numVal m : ℝ) / (QSeq m : ℝ)

/-- Target irrational rotation angle at stage $m$: $\beta$ for even $m$ and $\alpha$ for odd $m$. -/
@[expose] noncomputable def thetaVal (m : ℕ) : ℝ :=
  if m % 2 = 0 then liouvilleBeta else liouvilleAlpha

lemma thetaVal_even (j : ℕ) : thetaVal (2 * j) = liouvilleBeta := by simp [thetaVal]

lemma thetaVal_odd (j : ℕ) : thetaVal (2 * j + 1) = liouvilleAlpha := by simp [thetaVal]

/-- Target irrational rotation map at stage $m$ on `UnitAddCircle`. -/
@[expose] noncomputable def thetaMap (m : ℕ) (x : UnitAddCircle) : UnitAddCircle :=
  x + (thetaVal m : UnitAddCircle)

/-- Rational approximation rotation map at stage $m$ on `UnitAddCircle`. -/
@[expose] noncomputable def rotMap (m : ℕ) (x : UnitAddCircle) : UnitAddCircle :=
  x + (rVal m : UnitAddCircle)

lemma rVal_def (m : ℕ) : rVal m = (numVal m : ℝ) / (QSeq m : ℝ) := rfl

lemma thetaMap_def (m : ℕ) (x : UnitAddCircle) :
    thetaMap m x = x + (thetaVal m : UnitAddCircle) := rfl

lemma rotMap_def (m : ℕ) (x : UnitAddCircle) :
    rotMap m x = x + (rVal m : UnitAddCircle) := rfl

lemma thetaMap_even (j : ℕ) :
    thetaMap (2 * j) = (· + (liouvilleBeta : UnitAddCircle)) := by
  ext x; simp [thetaMap, thetaVal_even]

lemma thetaMap_odd (j : ℕ) :
    thetaMap (2 * j + 1) = (· + (liouvilleAlpha : UnitAddCircle)) := by
  ext x; simp [thetaMap, thetaVal_odd]

lemma measurePreserving_thetaMap (m : ℕ) :
    MeasurePreserving (thetaMap m) (volume : Measure UnitAddCircle) volume :=
  measurePreserving_add_right volume _

lemma measurePreserving_rotMap (m : ℕ) :
    MeasurePreserving (rotMap m) (volume : Measure UnitAddCircle) volume :=
  measurePreserving_add_right volume _

lemma ergodic_thetaMap (m : ℕ) :
    Ergodic (thetaMap m) (volume : Measure UnitAddCircle) := by
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · rw [thetaMap_even]; exact ergodic_liouvilleBeta
  · rw [thetaMap_odd]; exact ergodic_liouvilleAlpha

lemma coprime_QSeq_succ_mul_numVal (m : ℕ) :
    Nat.Coprime (QSeq (m + 1) * numVal m) (QSeq m) := by
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · have hm : (2 * j) % 2 = 0 := by omega
    have hdiv : (2 * j) / 2 = j := by omega
    have hQ0 : QSeq (2 * j) = 3 ^ liouvilleB j := by simp [QSeq, baseAt, hm, liouvilleB]
    have hQ1 : QSeq (2 * j + 1) = 2 ^ liouvilleA j := by simp [QSeq, baseAt, liouvilleA]
    have hnum : numVal (2 * j) = betaNum j := by simp [numVal, hm, hdiv]
    rw [hQ0, hQ1, hnum]
    refine Nat.Coprime.mul_left (Nat.Coprime.pow _ _ (by decide)) ?_
    exact Nat.Coprime.pow_right _
      (((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
        (not_dvd_three_betaNum j)).symm)
  · have hm1 : (2 * j + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * j + 1) / 2 = j := by omega
    have hQ0 : QSeq (2 * j + 1) = 2 ^ liouvilleA j := by simp [QSeq, baseAt, liouvilleA]
    have hQ1 : QSeq (2 * j + 1 + 1) = 3 ^ liouvilleB (j + 1) := by
      simp [QSeq, baseAt, hm1, liouvilleB, show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
    have hnum : numVal (2 * j + 1) = alphaNum j := by simp [numVal, hdiv]
    rw [hQ0, hQ1, hnum]
    refine Nat.Coprime.mul_left (Nat.Coprime.pow _ _ (by decide)) ?_
    have hnd2 : ¬ 2 ∣ alphaNum j := by
      intro h2; exact (Nat.not_even_iff_odd.mpr (odd_alphaNum j)) (even_iff_two_dvd.mpr h2)
    exact Nat.Coprime.pow_right _
      (((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr hnd2).symm)

private lemma lacunary_approx_err {q : ℕ} (hq : 2 ≤ q) {e : ℕ → ℕ} (he : StrictMono e) (j : ℕ) :
    |lacunaryReal q e - (lacunaryNum q e j : ℝ) / (q : ℝ) ^ e j| ≤
      2 / (q : ℝ) ^ e (j + 1) := by
  have hq_ne : (q : ℝ) ^ e j ≠ 0 := pow_ne_zero _ (by positivity)
  have hr : (lacunaryNum q e j : ℝ) / (q : ℝ) ^ e j =
      ∑ k ∈ Finset.range (j + 1), (1 / (q : ℝ)) ^ e k := by
    rw [lacunaryNum_eq_mul hq he j, mul_div_cancel_left₀ _ hq_ne]
  have hdiff : lacunaryReal q e - (lacunaryNum q e j : ℝ) / (q : ℝ) ^ e j =
      ∑' n : ℕ, (1 / (q : ℝ)) ^ e (n + (j + 1)) := by
    rw [lacunaryReal_split hq he j, hr]; ring
  rw [hdiff, abs_of_pos (lacunaryTail_pos hq he j)]
  have hratio : (q : ℝ) / ((q : ℝ) - 1) ≤ 2 := by
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    rw [div_le_iff₀ (by linarith)]; linarith
  have hle := lacunaryTail_le hq he j
  calc ∑' n : ℕ, (1 / (q : ℝ)) ^ e (n + (j + 1))
      ≤ ((q : ℝ) / ((q : ℝ) - 1)) * (1 / (q : ℝ)) ^ e (j + 1) := hle
    _ ≤ 2 * (1 / (q : ℝ)) ^ e (j + 1) := mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = 2 / (q : ℝ) ^ e (j + 1) := by rw [one_div, inv_pow, div_eq_mul_inv]

lemma abs_thetaVal_sub_rVal_le (m : ℕ) :
    |thetaVal m - rVal m| ≤ 2 / (QSeq (m + 2) : ℝ) := by
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · have hm : (2 * j) % 2 = 0 := by omega
    have hm2 : (2 * j + 2) % 2 = 0 := by omega
    have hdiv : (2 * j) / 2 = j := by omega
    have hQ : (QSeq (2 * j) : ℝ) = (3 : ℝ) ^ liouvilleB j := by
      simp [QSeq, baseAt, hm, liouvilleB]
    have hQ2 : (QSeq (2 * j + 2) : ℝ) = (3 : ℝ) ^ liouvilleB (j + 1) := by
      simp [QSeq, baseAt, hm2, liouvilleB, show 2 * (j + 1) = 2 * j + 2 by omega]
    have hr : rVal (2 * j) = (lacunaryNum 3 liouvilleB j : ℝ) / (3 : ℝ) ^ liouvilleB j := by
      simp [rVal, numVal, hm, hdiv, betaNum, hQ]
    rw [thetaVal_even, liouvilleBeta, hr, hQ2]
    exact lacunary_approx_err (by norm_num) liouvilleB_strictMono j
  · have hm2 : (2 * j + 1 + 2) % 2 ≠ 0 := by omega
    have hdiv : (2 * j + 1) / 2 = j := by omega
    have hQ : (QSeq (2 * j + 1) : ℝ) = (2 : ℝ) ^ liouvilleA j := by
      simp [QSeq, baseAt, liouvilleA]
    have hQ2 : (QSeq (2 * j + 1 + 2) : ℝ) = (2 : ℝ) ^ liouvilleA (j + 1) := by
      simp [QSeq, baseAt, liouvilleA, show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega]
    have hr : rVal (2 * j + 1) = (lacunaryNum 2 liouvilleA j : ℝ) / (2 : ℝ) ^ liouvilleA j := by
      simp [rVal, numVal, hdiv, alphaNum, hQ]
    rw [thetaVal_odd, liouvilleAlpha, hr, hQ2]
    exact lacunary_approx_err (by norm_num) liouvilleA_strictMono j

end TowerParameters

section RokhlinTower

/-- Canonical representative of a point in `UnitAddCircle` inside $[0, 1)$. -/
@[expose] noncomputable def uCoord0 (x : UnitAddCircle) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)

lemma uCoord0_mem (x : UnitAddCircle) : uCoord0 x ∈ Set.Ico (0 : ℝ) 1 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  dsimp [uCoord0]
  simpa using (AddCircle.equivIco (1 : ℝ) 0 x).2

lemma coe_uCoord0 (x : UnitAddCircle) : (uCoord0 x : UnitAddCircle) = x :=
  AddCircle.coe_equivIco

private lemma coe_int_unitAddCircle (z : ℤ) : ((z : ℝ) : UnitAddCircle) = 0 := by
  rw [← zsmul_one z, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]

private lemma coe_nat_unitAddCircle (n : ℕ) : ((n : ℝ) : UnitAddCircle) = 0 := by
  simpa using coe_int_unitAddCircle (n : ℤ)

lemma uCoord0_coe_eq_fract (y : ℝ) :
    uCoord0 (y : UnitAddCircle) = Int.fract y := by
  have hf : Int.fract y ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨Int.fract_nonneg y, by simpa using Int.fract_lt_one y⟩
  have hcoe : (y : UnitAddCircle) = ((Int.fract y : ℝ) : UnitAddCircle) := by
    have hsum : Int.fract y + (Int.floor y : ℝ) = y := Int.fract_add_floor y
    conv_lhs => rw [← hsum, AddCircle.coe_add, coe_int_unitAddCircle, add_zero]
  rw [hcoe]
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq hf)

private lemma measurable_uCoord0 : Measurable uCoord0 :=
  continuous_subtype_val.measurable.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

lemma measurePreserving_nsmul_unitAddCircle {n : ℕ} (hn : n ≠ 0) :
    MeasurePreserving (fun x : UnitAddCircle ↦ n • x)
      (volume : Measure UnitAddCircle) volume := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hsurj : Function.Surjective (nsmulAddMonoidHom (α := UnitAddCircle) n) := by
    intro y
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨((r / (n : ℝ) : ℝ) : UnitAddCircle), ?_⟩
    change n • ((r / (n : ℝ) : ℝ) : UnitAddCircle) = (r : UnitAddCircle)
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)]
  exact (nsmulAddMonoidHom (α := UnitAddCircle) n).measurePreserving
    (continuous_nsmul n) hsurj rfl

/-- Bin index in $\{0, \dots, Q_m - 1\}$ of $Q_{m+1} x$ at stage $m$. -/
@[expose] noncomputable def binIdx (m : ℕ) (x : UnitAddCircle) : ℕ :=
  Nat.floor (uCoord0 (QSeq (m + 1) • x) * (QSeq m : ℝ))

lemma binIdx_def (m : ℕ) (x : UnitAddCircle) :
    binIdx m x = Nat.floor (uCoord0 (QSeq (m + 1) • x) * (QSeq m : ℝ)) := rfl

/-- Residue class in `ZMod (QSeq m)` of `binIdx m x`. -/
@[expose] noncomputable def binZMod (m : ℕ) (x : UnitAddCircle) : ZMod (QSeq m) :=
  (binIdx m x : ZMod (QSeq m))

lemma binZMod_def (m : ℕ) (x : UnitAddCircle) :
    binZMod m x = (binIdx m x : ZMod (QSeq m)) := rfl

private lemma binIdx_lt (m : ℕ) (x : UnitAddCircle) : binIdx m x < QSeq m := by
  dsimp [binIdx]
  have hmem := uCoord0_mem (QSeq (m + 1) • x)
  have hQ_pos : (0 : ℝ) < QSeq m := by exact_mod_cast QSeq_pos m
  exact (Nat.floor_lt (mul_nonneg hmem.1 hQ_pos.le)).mpr (by nlinarith [hmem.2])

private lemma measurable_binIdx (m : ℕ) : Measurable (binIdx m) :=
  (Nat.floor_mono (R := ℝ)).measurable.comp
    ((measurable_uCoord0.comp (continuous_nsmul _).measurable).mul measurable_const)

private lemma binZMod_rotMap (m : ℕ) (x : UnitAddCircle) :
    binZMod m (rotMap m x) =
      binZMod m x + ((QSeq (m + 1) * numVal m : ℕ) : ZMod (QSeq m)) := by
  let Q := QSeq m; let Q' := QSeq (m + 1); let k := numVal m
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast QSeq_pos m
  have harg : Q' • rotMap m x =
      ((uCoord0 (Q' • x) + ((Q' * k : ℕ) : ℝ) / (Q : ℝ) : ℝ) : UnitAddCircle) := by
    dsimp [rotMap, rVal]; rw [smul_add, ← AddCircle.coe_nsmul, nsmul_eq_mul]
    conv_lhs => rw [← coe_uCoord0 (Q' • x)]
    rw [← AddCircle.coe_add]; congr 1; push_cast; ring
  have hu : uCoord0 (Q' • rotMap m x) =
      Int.fract (uCoord0 (Q' • x) + ((Q' * k : ℕ) : ℝ) / (Q : ℝ)) := by
    rw [harg, uCoord0_coe_eq_fract]
  let y := uCoord0 (Q' • x); let i := binIdx m x; let δ := y - (i : ℝ) / (Q : ℝ)
  have hy_nn : 0 ≤ y * (Q : ℝ) := mul_nonneg (uCoord0_mem _).1 hQ_pos.le
  have hδ0 : 0 ≤ δ := by
    dsimp [δ]; rw [sub_nonneg, div_le_iff₀ hQ_pos]; exact Nat.floor_le hy_nn
  have hδ1 : δ < 1 / (Q : ℝ) := by
    dsimp [δ]; rw [sub_lt_iff_lt_add, add_comm, ← add_div, lt_div_iff₀ hQ_pos]
    exact Nat.lt_floor_add_one _
  let q₀ := (i + Q' * k) / Q; let b := (i + Q' * k) % Q
  have hb_lt : b < Q := Nat.mod_lt _ (QSeq_pos m)
  have hdiv : i + Q' * k = Q * q₀ + b := (Nat.div_add_mod _ _).symm
  have hy_split : y + ((Q' * k : ℕ) : ℝ) / (Q : ℝ) =
      ((b : ℝ) / (Q : ℝ) + δ) + ((q₀ : ℤ) : ℝ) := by
    have hdivR : (i : ℝ) + ((Q' * k : ℕ) : ℝ) = (Q : ℝ) * (q₀ : ℝ) + (b : ℝ) := by
      exact_mod_cast hdiv
    dsimp [δ]; have hQn : (Q : ℝ) ≠ 0 := hQ_pos.ne'
    calc y + ((Q' * k : ℕ) : ℝ) / (Q : ℝ)
        = ((i : ℝ) + ((Q' * k : ℕ) : ℝ)) / (Q : ℝ) + (y - (i : ℝ) / (Q : ℝ)) := by ring
      _ = ((b : ℝ) / (Q : ℝ) + (y - (i : ℝ) / (Q : ℝ))) + ((q₀ : ℤ) : ℝ) := by
          rw [hdivR]; field_simp [hQn]; simp; ring
  have hfrac_mem : 0 ≤ (b : ℝ) / (Q : ℝ) + δ ∧ (b : ℝ) / (Q : ℝ) + δ < 1 := by
    have hb1 : (b : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast hb_lt
    have h1 : (b : ℝ) / (Q : ℝ) + 1 / (Q : ℝ) ≤ 1 := by
      rw [← add_div, div_le_one hQ_pos]; exact hb1
    exact ⟨add_nonneg (div_nonneg (Nat.cast_nonneg _) hQ_pos.le) hδ0, by linarith⟩
  have hprod : uCoord0 (Q' • rotMap m x) * (Q : ℝ) = (b : ℝ) + δ * (Q : ℝ) := by
    rw [hu, hy_split, Int.fract_add_intCast, Int.fract_eq_self.mpr hfrac_mem,
      add_mul, div_mul_cancel₀ _ hQ_pos.ne']
  have hδQ1 : δ * (Q : ℝ) < 1 := (mul_lt_mul_of_pos_right hδ1 hQ_pos).trans_eq
    (one_div_mul_cancel hQ_pos.ne')
  have hbin_eq : binIdx m (rotMap m x) = b := by
    dsimp [binIdx]
    rw [show QSeq (m + 1) • rotMap m x = Q' • rotMap m x from rfl,
      show (QSeq m : ℝ) = (Q : ℝ) from rfl, hprod]
    exact (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg hδ0 hQ_pos.le))).mpr ⟨by linarith [mul_nonneg hδ0 hQ_pos.le], by linarith⟩
  dsimp [binZMod]; rw [hbin_eq]
  change (((i + Q' * k) % Q : ℕ) : ZMod Q) = (i : ZMod Q) + ((Q' * k : ℕ) : ZMod Q)
  rw [ZMod.natCast_mod, Nat.cast_add]

/-- Multiplicative inverse of the cycle step $(Q_{m+1} \cdot \mathrm{num}_m)$ in `ZMod (QSeq m)`. -/
@[expose] noncomputable def invStep (m : ℕ) : ZMod (QSeq m) :=
  ((ZMod.unitOfCoprime (QSeq (m + 1) * numVal m) (coprime_QSeq_succ_mul_numVal m))⁻¹ :
    (ZMod (QSeq m))ˣ)

private lemma invStep_mul_stepUnit (m : ℕ) :
    invStep m * ((QSeq (m + 1) * numVal m : ℕ) : ZMod (QSeq m)) = 1 := by
  let u := ZMod.unitOfCoprime (QSeq (m + 1) * numVal m) (coprime_QSeq_succ_mul_numVal m)
  change (u⁻¹ : (ZMod (QSeq m))ˣ) * (u : ZMod (QSeq m)) = 1
  exact Units.inv_mul u

/-- Cyclic orbit position along `rotMap m` at stage $m$, in $\{0, \dots, Q_m - 1\}$. -/
@[expose] noncomputable def cyclePos (m : ℕ) (x : UnitAddCircle) : ℕ :=
  (invStep m * binZMod m x).val

lemma cyclePos_def (m : ℕ) (x : UnitAddCircle) :
    cyclePos m x = (invStep m * binZMod m x).val := rfl

private lemma cyclePos_lt (m : ℕ) (x : UnitAddCircle) : cyclePos m x < QSeq m := by
  let _ : NeZero (QSeq m) := ⟨(QSeq_pos m).ne'⟩
  exact ZMod.val_lt _

private lemma measurable_cyclePos (m : ℕ) : Measurable (cyclePos m) :=
  (measurable_of_countable (fun k : ℕ ↦ (invStep m * (k : ZMod (QSeq m))).val)).comp
    (measurable_binIdx m)

private lemma one_lt_QSeq (m : ℕ) : 1 < QSeq m := by
  have := sixteen_mul_epsStepP_sq_le_QSeq m
  have := two_le_epsStepP m
  nlinarith

private lemma cyclePos_rotMap (m : ℕ) (x : UnitAddCircle) :
    cyclePos m (rotMap m x) = (cyclePos m x + 1) % QSeq m := by
  let _ : NeZero (QSeq m) := ⟨(QSeq_pos m).ne'⟩
  let _ : Fact (1 < QSeq m) := ⟨one_lt_QSeq m⟩
  dsimp [cyclePos]
  rw [binZMod_rotMap, mul_add, invStep_mul_stepUnit, ZMod.val_add, ZMod.val_one]

private lemma cyclePos_rotMap_succ (m : ℕ) (x : UnitAddCircle) :
    cyclePos m (rotMap (m + 1) x) = cyclePos m x := by
  dsimp [cyclePos, binZMod, binIdx]
  have hQ : QSeq (m + 1) • rotMap (m + 1) x = QSeq (m + 1) • x := by
    dsimp [rotMap, rVal]
    rw [smul_add, ← AddCircle.coe_nsmul, nsmul_eq_mul,
      mul_div_cancel₀ _ (by exact_mod_cast (QSeq_pos (m + 1)).ne'),
      coe_nat_unitAddCircle, add_zero]
  rw [hQ]

/-- Rokhlin tower base set at stage $m$ of height $P_m = \varepsilon_{m+1}^{-1}$. -/
@[expose] noncomputable def stepBase (m : ℕ) : Set UnitAddCircle :=
  {x : UnitAddCircle |
    cyclePos m x < epsStepP m * (QSeq m / epsStepP m) ∧ cyclePos m x % epsStepP m = 0}

/-- Remainder set outside the $P_m$-column Rokhlin tower at stage $m$. -/
@[expose] noncomputable def remSet (m : ℕ) : Set UnitAddCircle :=
  {x : UnitAddCircle | epsStepP m * (QSeq m / epsStepP m) ≤ cyclePos m x}

/-- Support set $E_m \subseteq \mathbb{T}$ of the $m$-th tower function ($E_0 = \mathbb{T}$). -/
@[expose] noncomputable def towerE : ℕ → Set UnitAddCircle
  | 0 => Set.univ
  | m + 1 => stepBase m ∪ remSet m

private lemma measurableSet_stepBase (m : ℕ) : MeasurableSet (stepBase m) :=
  (measurableSet_lt (measurable_cyclePos m) measurable_const).inter
    ((measurable_of_countable (fun k : ℕ ↦ k % epsStepP m)).comp (measurable_cyclePos m)
      (measurableSet_singleton 0))

private lemma measurableSet_remSet (m : ℕ) : MeasurableSet (remSet m) :=
  measurableSet_le measurable_const (measurable_cyclePos m)

lemma measurableSet_towerE (m : ℕ) : MeasurableSet (towerE m) := by
  cases m with
  | zero => exact MeasurableSet.univ
  | succ m => exact (measurableSet_stepBase m).union (measurableSet_remSet m)

private lemma mem_towerE_rotMap_iff (m : ℕ) (x : UnitAddCircle) :
    rotMap m x ∈ towerE m ↔ x ∈ towerE m := by
  cases m with
  | zero => simp [towerE]
  | succ m => simp only [towerE, stepBase, remSet, mem_union, mem_ofPred_eq, cyclePos_rotMap_succ]

private lemma volume_cyclePos_eq (m k : ℕ) (hk : k < QSeq m) :
    (volume : Measure UnitAddCircle) {x : UnitAddCircle | cyclePos m x = k} =
      ENNReal.ofReal ((QSeq m : ℝ)⁻¹) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let _ : NeZero (QSeq m) := ⟨(QSeq_pos m).ne'⟩
  let stepU : ZMod (QSeq m) := ((QSeq (m + 1) * numVal m : ℕ) : ZMod (QSeq m))
  let bZ : ZMod (QSeq m) := stepU * (k : ZMod (QSeq m))
  let b : ℕ := bZ.val
  have hb_lt : b < QSeq m := ZMod.val_lt bZ
  have hQ_pos : (0 : ℝ) < QSeq m := by exact_mod_cast QSeq_pos m
  have hset_eq : {x : UnitAddCircle | cyclePos m x = k} =
      (fun x : UnitAddCircle ↦ QSeq (m + 1) • x) ⁻¹'
        (uCoord0 ⁻¹' Set.Ico ((b : ℝ) / QSeq m) (((b : ℝ) + 1) / QSeq m)) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_Ico]
    have hcy : cyclePos m x = k ↔ binZMod m x = bZ := by
      dsimp [cyclePos]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hZ : invStep m * binZMod m x = (k : ZMod (QSeq m)) := by
          simpa [h] using (ZMod.natCast_zmod_val (invStep m * binZMod m x)).symm
        calc binZMod m x = (stepU * invStep m) * binZMod m x := by
              rw [mul_comm stepU (invStep m), invStep_mul_stepUnit, one_mul]
          _ = stepU * (invStep m * binZMod m x) := by ring
          _ = bZ := by rw [hZ]
      · have h1 : invStep m * binZMod m x = (k : ZMod (QSeq m)) := by
          rw [h]; dsimp [bZ]; rw [← mul_assoc, invStep_mul_stepUnit, one_mul]
        rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt hk]
    have hbin : binZMod m x = bZ ↔ binIdx m x = b := by
      dsimp [binZMod, b]
      exact ⟨fun h ↦ by rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt (binIdx_lt m x)],
        fun h ↦ by rw [h, ZMod.natCast_zmod_val]⟩
    rw [hcy, hbin]
    dsimp [binIdx]
    have hnn : 0 ≤ uCoord0 (QSeq (m + 1) • x) * (QSeq m : ℝ) :=
      mul_nonneg (uCoord0_mem _).1 hQ_pos.le
    rw [Nat.floor_eq_iff hnn]
    exact and_congr (div_le_iff₀ hQ_pos).symm (lt_div_iff₀ hQ_pos).symm
  rw [hset_eq, (measurePreserving_nsmul_unitAddCircle (QSeq_pos (m + 1)).ne').measure_preimage
    (measurableSet_Ico.preimage measurable_uCoord0).nullMeasurableSet]
  have hmap' : (volume : Measure UnitAddCircle).map uCoord0 =
      volume.restrict (Set.Ico (0 : ℝ) (0 + 1)) := by
    rw [show uCoord0 = fun θ ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) from rfl]
    exact AddCircle.map_coe_equivIco_volume (T := (1 : ℝ)) 0
  rw [← Measure.map_apply measurable_uCoord0 measurableSet_Ico, hmap',
    Measure.restrict_apply measurableSet_Ico]
  have hsub : Set.Ico ((b : ℝ) / QSeq m) (((b : ℝ) + 1) / QSeq m) ⊆ Set.Ico (0 : ℝ) (0 + 1) := by
    intro t ht
    refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hQ_pos.le) ht.1, ?_⟩
    have hb1 : (b : ℝ) + 1 ≤ QSeq m := by exact_mod_cast hb_lt
    exact ht.2.trans_le (by rw [zero_add, div_le_one hQ_pos]; exact hb1)
  rw [inter_eq_left.mpr hsub, Real.volume_Ico]
  congr 1; field_simp [hQ_pos.ne']; ring

lemma volume_towerE_le (m : ℕ) :
    (volume : Measure UnitAddCircle).real (towerE m) ≤ 2 * epsSeq m := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  cases m with
  | zero => rw [towerE]; simp [measureReal_def, epsSeq, epsState]; norm_num
  | succ m =>
    let P := epsStepP m
    let Q := QSeq m
    let q := Q / P
    let rem := Q % P
    have hP_pos : 0 < P := by have := two_le_epsStepP m; omega
    have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast QSeq_pos m
    have hQ_ge : 16 * P ^ 2 ≤ Q := sixteen_mul_epsStepP_sq_le_QSeq m
    have hPQ_add : P * q + rem = Q := Nat.div_add_mod Q P
    have hPQ_le : q * P ≤ Q := Nat.div_mul_le_self Q P
    have hcard_bound : ∀ (n : ℕ) (g : ℕ → ℕ), (∀ i < n, g i < Q) →
        (volume : Measure UnitAddCircle).real (⋃ i ∈ Finset.range n,
          {x : UnitAddCircle | cyclePos m x = g i}) ≤ (n : ℝ) * (Q : ℝ)⁻¹ := by
      intro n g hg
      rw [measureReal_def]
      have hsum : ∑ i ∈ Finset.range n, volume {x : UnitAddCircle | cyclePos m x = g i} =
          n * ENNReal.ofReal ((Q : ℝ)⁻¹) := by
        rw [Finset.sum_congr rfl fun i hi ↦ volume_cyclePos_eq m (g i)
          (hg i (Finset.mem_range.mp hi)), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hle := (measure_biUnion_finset_le (Finset.range n)
        fun i ↦ {x : UnitAddCircle | cyclePos m x = g i}).trans_eq hsum
      simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hQ_pos.le)]
        using ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n)
          ENNReal.ofReal_ne_top) hle
    have hstep : stepBase m = ⋃ a ∈ Finset.range q, {x : UnitAddCircle | cyclePos m x = a * P} := by
      ext x; simp only [stepBase, mem_ofPred_eq, mem_iUnion, Finset.mem_range, exists_prop]
      constructor
      · rintro ⟨hlt, hmod⟩
        have hdm := Nat.div_add_mod (cyclePos m x) P
        refine ⟨cyclePos m x / P, (Nat.div_lt_iff_lt_mul hP_pos).mpr (by rwa [mul_comm]), ?_⟩
        rw [hmod, add_zero, mul_comm] at hdm; exact hdm.symm
      · rintro ⟨a, ha, heq⟩; rw [heq]
        exact ⟨by rw [mul_comm P q]; exact Nat.mul_lt_mul_of_pos_right ha hP_pos,
          Nat.mul_mod_left a P⟩
    have hrem : remSet m =
        ⋃ t ∈ Finset.range rem, {x : UnitAddCircle | cyclePos m x = P * q + t} := by
      ext x; simp only [remSet, mem_ofPred_eq, mem_iUnion, Finset.mem_range, exists_prop]
      have hltQ : cyclePos m x < Q := cyclePos_lt m x
      constructor
      · intro hle
        exact ⟨cyclePos m x - P * q, Nat.sub_lt_left_of_lt_add hle (by simpa [hPQ_add] using hltQ),
          (Nat.add_sub_cancel' hle).symm⟩
      · rintro ⟨t, _, heq⟩; rw [heq]; exact Nat.le_add_right _ _
    have hP_posR : (0 : ℝ) < P := by exact_mod_cast hP_pos
    have hv_step : (volume : Measure UnitAddCircle).real (stepBase m) ≤ epsSeq (m + 1) := by
      rw [hstep, epsSeq_succ]
      refine (hcard_bound q (· * P) fun a ha ↦
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha hP_pos) hPQ_le).trans ?_
      rw [mul_inv_le_iff₀ hQ_pos, mul_comm, le_mul_inv_iff₀ hP_posR]
      exact_mod_cast hPQ_le
    have hv_rem : (volume : Measure UnitAddCircle).real (remSet m) ≤ epsSeq (m + 1) := by
      rw [hrem, epsSeq_succ]
      refine (hcard_bound rem (P * q + ·) fun t ht ↦ by omega).trans ?_
      have hrem_le : (rem : ℝ) ≤ (P : ℝ) := by exact_mod_cast (Nat.mod_lt Q hP_pos).le
      have hPQ_sq : 16 * (P : ℝ) ^ 2 ≤ (Q : ℝ) := by exact_mod_cast hQ_ge
      calc (rem : ℝ) * (Q : ℝ)⁻¹ ≤ (P : ℝ) * (16 * (P : ℝ) ^ 2)⁻¹ := by gcongr
        _ = (16 : ℝ)⁻¹ * (P : ℝ)⁻¹ := by field_simp [hP_posR.ne']
        _ ≤ (P : ℝ)⁻¹ := mul_le_of_le_one_left (inv_nonneg.mpr hP_posR.le) (by norm_num)
    change (volume : Measure UnitAddCircle).real (stepBase m ∪ remSet m) ≤ 2 * epsSeq (m + 1)
    exact (measureReal_union_le _ _).trans (by linarith)

/-- Rokhlin tower function $f_m$ on `UnitAddCircle` ($f_0 \equiv 1$). -/
@[expose] noncomputable def towerF : ℕ → UnitAddCircle → ℝ
  | 0, _ => 1
  | m + 1, x =>
    if cyclePos m x < epsStepP m * (QSeq m / epsStepP m) ∧ cyclePos m x % epsStepP m = 0 then
      ∑ i ∈ Finset.range (epsStepP m), towerF m ((rotMap m)^[i] x)
    else if epsStepP m * (QSeq m / epsStepP m) ≤ cyclePos m x then towerF m x else 0

/-- Tower difference $g_m = f_{m+1} - f_m$. -/
@[expose] noncomputable def towerG (m : ℕ) (x : UnitAddCircle) : ℝ :=
  towerF (m + 1) x - towerF m x

lemma towerF_zero (x : UnitAddCircle) : towerF 0 x = 1 := rfl

lemma towerF_succ (m : ℕ) (x : UnitAddCircle) :
    towerF (m + 1) x =
      if cyclePos m x < epsStepP m * (QSeq m / epsStepP m) ∧ cyclePos m x % epsStepP m = 0 then
        ∑ i ∈ Finset.range (epsStepP m), towerF m ((rotMap m)^[i] x)
      else if epsStepP m * (QSeq m / epsStepP m) ≤ cyclePos m x then towerF m x else 0 := rfl

lemma towerG_def (m : ℕ) (x : UnitAddCircle) : towerG m x = towerF (m + 1) x - towerF m x := rfl

/-- Coboundary transfer function $h_{m+1}$ satisfying $g_m = h_{m+1} \circ R_m - h_{m+1}$. -/
noncomputable def hCob (m : ℕ) (x : UnitAddCircle) : ℝ :=
  if epsStepP m * (QSeq m / epsStepP m) ≤ cyclePos m x ∨ cyclePos m x % epsStepP m = 0 then 0
  else ∑ j ∈ Finset.range (epsStepP m - cyclePos m x % epsStepP m), towerF m ((rotMap m)^[j] x)

private lemma measurable_rotMap (m : ℕ) : Measurable (rotMap m) :=
  (continuous_id.add continuous_const).measurable

lemma measurable_towerF (m : ℕ) : Measurable (towerF m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have hsum : Measurable (fun x : UnitAddCircle ↦
        ∑ i ∈ Finset.range (epsStepP m), towerF m ((rotMap m)^[i] x)) :=
      Finset.measurable_sum _ fun i _ ↦ ih.comp ((measurable_rotMap m).iterate i)
    change Measurable fun x : UnitAddCircle ↦
      if cyclePos m x < epsStepP m * (QSeq m / epsStepP m) ∧ cyclePos m x % epsStepP m = 0 then
        ∑ i ∈ Finset.range (epsStepP m), towerF m ((rotMap m)^[i] x)
      else if epsStepP m * (QSeq m / epsStepP m) ≤ cyclePos m x then towerF m x else 0
    exact Measurable.ite (measurableSet_stepBase m) hsum
      (Measurable.ite (measurableSet_remSet m) ih measurable_const)

lemma measurable_towerG (m : ℕ) : Measurable (towerG m) :=
  (measurable_towerF (m + 1)).sub (measurable_towerF m)

private lemma measurable_hCob (m : ℕ) : Measurable (hCob m) := by
  have hrem_meas : Measurable (fun x : UnitAddCircle ↦ epsStepP m - cyclePos m x % epsStepP m) :=
    measurable_const.sub
      ((measurable_of_countable (fun k : ℕ ↦ k % epsStepP m)).comp (measurable_cyclePos m))
  have hsum_eq : (fun x : UnitAddCircle ↦
      ∑ j ∈ Finset.range (epsStepP m - cyclePos m x % epsStepP m), towerF m ((rotMap m)^[j] x)) =
      fun x : UnitAddCircle ↦ ∑ j ∈ Finset.range (epsStepP m),
        if j < epsStepP m - cyclePos m x % epsStepP m then
          towerF m ((rotMap m)^[j] x) else 0 := by
    ext x; rw [← Finset.sum_filter]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have hsum_m : Measurable (fun x : UnitAddCircle ↦ ∑ j ∈ Finset.range
      (epsStepP m - cyclePos m x % epsStepP m), towerF m ((rotMap m)^[j] x)) := by
    rw [hsum_eq]
    exact Finset.measurable_sum _ fun j _ ↦
      Measurable.ite (measurableSet_lt measurable_const hrem_meas)
        ((measurable_towerF m).comp ((measurable_rotMap m).iterate j)) measurable_const
  have hcond : MeasurableSet {x : UnitAddCircle |
      epsStepP m * (QSeq m / epsStepP m) ≤ cyclePos m x ∨ cyclePos m x % epsStepP m = 0} :=
    (measurableSet_remSet m).union ((measurable_of_countable (fun k : ℕ ↦ k % epsStepP m)).comp
      (measurable_cyclePos m) (measurableSet_singleton 0))
  change Measurable fun x : UnitAddCircle ↦
    if epsStepP m * (QSeq m / epsStepP m) ≤ cyclePos m x ∨ cyclePos m x % epsStepP m = 0 then 0
    else ∑ j ∈ Finset.range (epsStepP m - cyclePos m x % epsStepP m), towerF m ((rotMap m)^[j] x)
  exact Measurable.ite hcond measurable_const hsum_m

lemma towerF_nonneg (m : ℕ) (x : UnitAddCircle) : 0 ≤ towerF m x := by
  induction m generalizing x with
  | zero => simp [towerF]
  | succ m ih =>
    dsimp [towerF]; split_ifs
    · exact Finset.sum_nonneg fun _ _ ↦ ih _
    · exact ih x
    · exact le_rfl

lemma towerF_le_SSeq (m : ℕ) (x : UnitAddCircle) : towerF m x ≤ (SSeq m : ℝ) := by
  induction m generalizing x with
  | zero => simp [towerF, SSeq]
  | succ m ih =>
    dsimp [towerF]; split_ifs
    · calc ∑ i ∈ Finset.range (epsStepP m), towerF m ((rotMap m)^[i] x)
          ≤ ∑ _ ∈ Finset.range (epsStepP m), (SSeq m : ℝ) := Finset.sum_le_sum fun _ _ ↦ ih _
        _ = (SSeq (m + 1) : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, SSeq_succ, Nat.cast_mul]
    · exact (ih x).trans (by exact_mod_cast SSeq_le_succ m)
    · exact Nat.cast_nonneg _

lemma towerF_eq_zero_of_notMem_towerE {m : ℕ} {x : UnitAddCircle} (hx : x ∉ towerE m) :
    towerF m x = 0 := by
  cases m with
  | zero => exact absurd (Set.mem_univ x) hx
  | succ m =>
    have hnot : ¬ (cyclePos m x < epsStepP m * (QSeq m / epsStepP m) ∧
        cyclePos m x % epsStepP m = 0) ∧
        ¬ (epsStepP m * (QSeq m / epsStepP m) ≤ cyclePos m x) := by
      simpa [towerE, stepBase, remSet] using hx
    simp [towerF, hnot.1, hnot.2]

private lemma mem_towerE_rotMap_iterate_iff (m k : ℕ) (x : UnitAddCircle) :
    (rotMap m)^[k] x ∈ towerE m ↔ x ∈ towerE m := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', mem_towerE_rotMap_iff, ih]

lemma towerF_succ_eq_zero_of_notMem_towerE {m : ℕ} {x : UnitAddCircle} (hx : x ∉ towerE m) :
    towerF (m + 1) x = 0 := by
  dsimp [towerF]; split_ifs
  · refine Finset.sum_eq_zero fun i _ ↦ towerF_eq_zero_of_notMem_towerE ?_
    rwa [mem_towerE_rotMap_iterate_iff]
  · exact towerF_eq_zero_of_notMem_towerE hx
  · rfl

lemma towerG_eq_zero_of_notMem_towerE {m : ℕ} {x : UnitAddCircle} (hx : x ∉ towerE m) :
    towerG m x = 0 := by
  rw [towerG_def, towerF_succ_eq_zero_of_notMem_towerE hx, towerF_eq_zero_of_notMem_towerE hx,
    sub_zero]

private lemma hCob_nonneg (m : ℕ) (x : UnitAddCircle) : 0 ≤ hCob m x := by
  dsimp [hCob]; split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ ↦ towerF_nonneg m _

private lemma hCob_le_SSeq_succ (m : ℕ) (x : UnitAddCircle) : hCob m x ≤ (SSeq (m + 1) : ℝ) := by
  dsimp [hCob]; split_ifs
  · exact Nat.cast_nonneg _
  · calc ∑ j ∈ Finset.range (epsStepP m - cyclePos m x % epsStepP m),
          towerF m ((rotMap m)^[j] x)
        ≤ ∑ _ ∈ Finset.range (epsStepP m - cyclePos m x % epsStepP m), (SSeq m : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ towerF_le_SSeq m _
      _ ≤ (epsStepP m : ℝ) * (SSeq m : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (Nat.cast_nonneg _)
      _ = (SSeq (m + 1) : ℝ) := by rw [SSeq_succ, Nat.cast_mul]

private lemma towerG_eq_hCob_sub (m : ℕ) (x : UnitAddCircle) :
    towerG m x = hCob m (rotMap m x) - hCob m x := by
  let P := epsStepP m
  let Q := QSeq m
  let q := Q / P
  let M := P * q
  let c := cyclePos m x
  have hP2 : 2 ≤ P := two_le_epsStepP m
  have hQ_ge : 16 * P ^ 2 ≤ Q := sixteen_mul_epsStepP_sq_le_QSeq m
  have hc_lt : c < Q := cyclePos_lt m x
  have hM_le : M ≤ Q := Nat.mul_div_le Q P
  have hcyR : cyclePos m (rotMap m x) = (c + 1) % Q := cyclePos_rotMap m x
  have hc_dm : P * (c / P) + c % P = c := Nat.div_add_mod c P
  by_cases hbase : c < M ∧ c % P = 0
  · have hdiv_lt : c / P < q := by
      have hc_lt_Pq : c < P * q := hbase.1
      rw [← hc_dm, hbase.2, add_zero] at hc_lt_Pq
      exact Nat.lt_of_mul_lt_mul_left hc_lt_Pq
    have hmul_le : P * (c / P) + P ≤ M := by
      calc P * (c / P) + P = P * (c / P + 1) := by ring
        _ ≤ P * q := Nat.mul_le_mul_left P hdiv_lt
    have hc1_lt_M : c + 1 < M := by omega
    have hcyR_eq : cyclePos m (rotMap m x) = c + 1 :=
      hcyR.trans (Nat.mod_eq_of_lt (lt_of_lt_of_le hc1_lt_M hM_le))
    have hmodR : cyclePos m (rotMap m x) % P = 1 := by
      rw [hcyR_eq, Nat.add_mod, hbase.2, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    have hnotR : ¬ (M ≤ cyclePos m (rotMap m x) ∨ cyclePos m (rotMap m x) % P = 0) := by
      rw [hmodR, hcyR_eq]; omega
    have hcob_x : hCob m x = 0 := by dsimp [hCob]; exact ite_eq_left (Or.inr hbase.2)
    have hcob_Rx : hCob m (rotMap m x) =
        ∑ j ∈ Finset.range (P - 1), towerF m ((rotMap m)^[j] (rotMap m x)) := by
      dsimp [hCob]; rw [ite_eq_right hnotR, hmodR]
    have hg_eq : towerG m x =
        ∑ j ∈ Finset.range (P - 1), towerF m ((rotMap m)^[j] (rotMap m x)) := by
      rw [towerG_def, towerF_succ, ite_eq_left hbase, show epsStepP m = (P - 1) + 1 by omega,
        Finset.sum_range_succ']
      simp only [Function.iterate_zero_apply, Function.iterate_succ_apply]; ring
    rw [hg_eq, hcob_Rx, hcob_x, sub_zero]
  · by_cases hrem : M ≤ c
    · have hg_eq : towerG m x = 0 := by
        rw [towerG_def, towerF_succ, ite_eq_right hbase, ite_eq_left hrem, sub_self]
      have hcob_x : hCob m x = 0 := by dsimp [hCob]; exact ite_eq_left (Or.inl hrem)
      have hRx_mem : M ≤ cyclePos m (rotMap m x) ∨ cyclePos m (rotMap m x) % P = 0 := by
        by_cases hc1 : c + 1 = Q
        · right; rw [hcyR, hc1, Nat.mod_self, Nat.zero_mod]
        · left; rw [hcyR, Nat.mod_eq_of_lt (by omega)]; omega
      have hcob_Rx : hCob m (rotMap m x) = 0 := by dsimp [hCob]; exact ite_eq_left hRx_mem
      rw [hg_eq, hcob_Rx, hcob_x, sub_zero]
    · have hc_lt_M : c < M := not_le.mp hrem
      have hc_mod_ne : c % P ≠ 0 := fun h0 ↦ hbase ⟨hc_lt_M, h0⟩
      have hg_eq : towerG m x = -towerF m x := by
        rw [towerG_def, towerF_succ, ite_eq_right hbase, ite_eq_right hrem, zero_sub]
      have hnot_x : ¬ (M ≤ c ∨ c % P = 0) := by omega
      have hrem_lt : c % P < P := Nat.mod_lt c (by omega)
      have hcob_x : hCob m x = towerF m x +
          ∑ j ∈ Finset.range (P - c % P - 1), towerF m ((rotMap m)^[j] (rotMap m x)) := by
        dsimp [hCob]; rw [ite_eq_right hnot_x]
        have hsub : P - c % P = (P - c % P - 1) + 1 := by omega
        conv_lhs => rw [hsub, Finset.sum_range_succ']
        simp only [Function.iterate_zero_apply, Function.iterate_succ_apply]; ring
      have hdiv_lt : c / P < q := by
        have : P * (c / P) < P * q := by omega
        exact Nat.lt_of_mul_lt_mul_left this
      have hmul_le : P * (c / P) + P ≤ M := by
        calc P * (c / P) + P = P * (c / P + 1) := by ring
          _ ≤ P * q := Nat.mul_le_mul_left P hdiv_lt
      by_cases hlast : c % P = P - 1
      · rw [show P - c % P - 1 = 0 by omega, Finset.sum_range_zero, add_zero] at hcob_x
        have hc1_dvd : (c + 1) % P = 0 := by
          rw [show c + 1 = P * (c / P + 1) by rw [Nat.mul_add, mul_one]; omega, Nat.mul_mod_right]
        have hRx_mem : M ≤ cyclePos m (rotMap m x) ∨ cyclePos m (rotMap m x) % P = 0 := by
          right
          by_cases hc1 : c + 1 = Q
          · rw [hcyR, hc1, Nat.mod_self, Nat.zero_mod]
          · have hc1_eq : cyclePos m (rotMap m x) = c + 1 :=
              hcyR.trans (Nat.mod_eq_of_lt (by omega))
            rw [hc1_eq, hc1_dvd]
        have hcob_Rx : hCob m (rotMap m x) = 0 := by dsimp [hCob]; exact ite_eq_left hRx_mem
        rw [hg_eq, hcob_Rx, hcob_x, zero_sub]
      · have hc1_lt_M : c + 1 < M := by omega
        have hc1 : cyclePos m (rotMap m x) = c + 1 :=
          hcyR.trans (Nat.mod_eq_of_lt (lt_of_lt_of_le hc1_lt_M hM_le))
        have hmodR : cyclePos m (rotMap m x) % P = c % P + 1 := by
          rw [hc1, show c + 1 = P * (c / P) + (c % P + 1) by omega, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (by omega)]
        have hnotR : ¬ (M ≤ cyclePos m (rotMap m x) ∨ cyclePos m (rotMap m x) % P = 0) := by
          rw [hmodR, hc1]; omega
        have hcob_Rx : hCob m (rotMap m x) =
            ∑ j ∈ Finset.range (P - c % P - 1), towerF m ((rotMap m)^[j] (rotMap m x)) := by
          dsimp [hCob]
          rw [ite_eq_right hnotR, hmodR, show P - (c % P + 1) = P - c % P - 1 by omega]
        rw [hg_eq, hcob_Rx, hcob_x]; ring

private lemma integral_comp_of_mp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ) :
    ∫ x, f (T x) ∂μ = ∫ x, f x ∂μ := by
  have hm := (integral_map hT.aemeasurable (hT.map_eq.symm ▸ hf.1)).symm
  rwa [hT.map_eq] at hm

private lemma integral_comp_sub_self {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ) :
    ∫ x, (f (T x) - f x) ∂μ = 0 := by
  have hfT : Integrable (fun x ↦ f (T x)) μ := hT.integrable_comp_of_integrable hf
  rw [integral_sub hfT hf, integral_comp_of_mp hT hf, sub_self]

private lemma integrable_sum_iterate_comp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ) (N : ℕ) :
    Integrable (fun x ↦ ∑ k ∈ Finset.range N, f (T^[k] x)) μ := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h1 := ih.add ((hT.iterate n).integrable_comp_of_integrable hf)
    exact h1.congr (ae_of_all _ fun x ↦ (Finset.sum_range_succ (fun k ↦ f (T^[k] x)) n).symm)

private lemma integral_sum_iterate_comp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ) (N : ℕ) :
    ∫ x, (∑ k ∈ Finset.range N, f (T^[k] x)) ∂μ = (N : ℝ) * ∫ x, f x ∂μ := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hadd : ∀ x, (∑ k ∈ Finset.range (n + 1), f (T^[k] x)) =
        (∑ k ∈ Finset.range n, f (T^[k] x)) + f (T^[n] x) := fun x ↦
      Finset.sum_range_succ (fun k ↦ f (T^[k] x)) n
    simp_rw [hadd]
    have h2 : Integrable (fun x ↦ f (T^[n] x)) μ := (hT.iterate n).integrable_comp_of_integrable hf
    rw [integral_add (integrable_sum_iterate_comp hT hf n) h2, ih,
      integral_comp_of_mp (hT.iterate n) hf, Nat.cast_succ]
    ring

private lemma integrable_towerF (m : ℕ) :
    Integrable (towerF m) (volume : Measure UnitAddCircle) := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  exact Integrable.of_bound (measurable_towerF m).aestronglyMeasurable (SSeq m : ℝ)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (towerF_nonneg m x)]; exact towerF_le_SSeq m x)

lemma integral_towerF (m : ℕ) : ∫ x : UnitAddCircle, towerF m x ∂volume = 1 := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  induction m with
  | zero => simp [towerF]
  | succ m ih =>
    have hh_int : Integrable (hCob m) (volume : Measure UnitAddCircle) :=
      Integrable.of_bound (measurable_hCob m).aestronglyMeasurable (SSeq (m + 1) : ℝ)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (hCob_nonneg m x)]; exact hCob_le_SSeq_succ m x)
    have hhdiff_int : Integrable (fun x ↦ hCob m (rotMap m x) - hCob m x)
        (volume : Measure UnitAddCircle) := by
      have h1 := ((measurePreserving_rotMap m).integrable_comp_of_integrable hh_int).sub hh_int
      exact h1.congr (ae_of_all _ fun _ ↦ rfl)
    calc ∫ x, towerF (m + 1) x ∂volume
        = ∫ x, (towerF m x + (hCob m (rotMap m x) - hCob m x)) ∂volume :=
          integral_congr_ae (ae_of_all _ fun x ↦ by
            linarith [towerG_eq_hCob_sub m x, towerG_def m x])
      _ = (∫ x, towerF m x ∂volume) + ∫ x, (hCob m (rotMap m x) - hCob m x) ∂volume :=
          integral_add (integrable_towerF m) hhdiff_int
      _ = 1 := by
          rw [ih, integral_comp_sub_self (measurePreserving_rotMap m) hh_int, add_zero]

lemma integral_towerG (m : ℕ) : ∫ x : UnitAddCircle, towerG m x ∂volume = 0 := by
  calc ∫ x, towerG m x ∂volume
      = ∫ x, (towerF (m + 1) x - towerF m x) ∂volume := rfl
    _ = (∫ x, towerF (m + 1) x ∂volume) - ∫ x, towerF m x ∂volume :=
        integral_sub (integrable_towerF (m + 1)) (integrable_towerF m)
    _ = 0 := by rw [integral_towerF (m + 1), integral_towerF m, sub_self]

lemma cesaroAvg_rotMap_towerG_eq_zero_of_notMem_towerE (m N : ℕ) {x : UnitAddCircle}
    (hx : x ∉ towerE m) : cesaroAvg (rotMap m) N (towerG m) x = 0 := by
  simp only [cesaroAvg_apply, koopman_iterate_apply, smul_eq_mul]
  have hsum : ∑ k ∈ Finset.range N, towerG m ((rotMap m)^[k] x) = 0 :=
    Finset.sum_eq_zero fun k _ ↦
      towerG_eq_zero_of_notMem_towerE ((mem_towerE_rotMap_iterate_iff m k x).not.mpr hx)
  rw [hsum, mul_zero]

lemma abs_towerG_le_SSeq (m : ℕ) (x : UnitAddCircle) : |towerG m x| ≤ (SSeq (m + 1) : ℝ) := by
  have h0s : towerF m x ≤ (SSeq (m + 1) : ℝ) :=
    (towerF_le_SSeq m x).trans (by exact_mod_cast SSeq_le_succ m)
  rw [towerG_def, abs_le]
  constructor <;> linarith [towerF_nonneg m x, towerF_nonneg (m + 1) x, towerF_le_SSeq (m + 1) x]

lemma abs_cesaroAvg_rotMap_towerG_le (m N : ℕ) (hN : 1 ≤ N) (x : UnitAddCircle) :
    |cesaroAvg (rotMap m) N (towerG m) x| ≤ (SSeq (m + 1) : ℝ) / (N : ℝ) := by
  have htel : ∑ k ∈ Finset.range N, towerG m ((rotMap m)^[k] x) =
      hCob m ((rotMap m)^[N] x) - hCob m x := by
    have hs : ∀ k, towerG m ((rotMap m)^[k] x) =
        hCob m ((rotMap m)^[k + 1] x) - hCob m ((rotMap m)^[k] x) := fun k ↦ by
      rw [Function.iterate_succ_apply']; exact towerG_eq_hCob_sub m _
    simp_rw [hs]
    simpa [Function.iterate_zero_apply] using
      Finset.sum_range_sub (fun k ↦ hCob m ((rotMap m)^[k] x)) N
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiff : |hCob m ((rotMap m)^[N] x) - hCob m x| ≤ (SSeq (m + 1) : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [hCob_nonneg m ((rotMap m)^[N] x), hCob_nonneg m x,
      hCob_le_SSeq_succ m ((rotMap m)^[N] x), hCob_le_SSeq_succ m x]
  rw [cesaroAvg_apply, smul_eq_mul]
  simp_rw [koopman_iterate_apply]
  rw [htel, abs_mul, abs_inv, abs_of_pos hN_pos, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hdiff hN_pos.le

lemma integral_abs_cesaroAvg_rotMap_towerG_le (m N : ℕ) :
    ∫ x : UnitAddCircle, |cesaroAvg (rotMap m) N (towerG m) x| ∂volume ≤ 2 := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [cesaroAvg_apply]
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mpr hN0)
    have hg_int : Integrable (fun x ↦ |towerG m x|) (volume : Measure UnitAddCircle) :=
      Integrable.of_bound
        (continuous_abs.measurable.comp (measurable_towerG m)).aestronglyMeasurable
        (SSeq (m + 1) : ℝ)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_towerG_le_SSeq m x)
    have hc_eq : (fun x ↦ |cesaroAvg (rotMap m) N (towerG m) x|) =
        fun x ↦ |(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, towerG m ((rotMap m)^[k] x)| := by
      ext x; simp [cesaroAvg_apply, koopman_iterate_apply]
    have hc_meas : Measurable (fun x ↦ |cesaroAvg (rotMap m) N (towerG m) x|) := by
      rw [hc_eq]
      exact continuous_abs.measurable.comp ((Finset.measurable_sum _ fun k _ ↦
        (measurable_towerG m).comp ((measurable_rotMap m).iterate k)).const_mul _)
    have hc_int : Integrable (fun x ↦ |cesaroAvg (rotMap m) N (towerG m) x|)
        (volume : Measure UnitAddCircle) :=
      Integrable.of_bound hc_meas.aestronglyMeasurable ((SSeq (m + 1) : ℝ) / (N : ℝ))
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact abs_cesaroAvg_rotMap_towerG_le m N (Nat.one_le_iff_ne_zero.mpr hN0) x)
    have hsum_int : Integrable (fun x ↦ ∑ k ∈ Finset.range N,
        |towerG m ((rotMap m)^[k] x)|) (volume : Measure UnitAddCircle) :=
      integrable_sum_iterate_comp (measurePreserving_rotMap m) hg_int N
    have havg_int : Integrable (fun x ↦ (N : ℝ)⁻¹ *
        ∑ k ∈ Finset.range N, |towerG m ((rotMap m)^[k] x)|) (volume : Measure UnitAddCircle) :=
      hsum_int.const_mul _
    have hmono : ∫ x, |cesaroAvg (rotMap m) N (towerG m) x| ∂volume ≤
        ∫ x, (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, |towerG m ((rotMap m)^[k] x)| ∂volume := by
      refine integral_mono hc_int havg_int fun x ↦ ?_
      rw [cesaroAvg_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hN_pos]
      simp_rw [koopman_iterate_apply]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le)
    have heval : ∫ x, (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, |towerG m ((rotMap m)^[k] x)| ∂volume =
        ∫ x, |towerG m x| ∂volume := by
      rw [integral_const_mul, integral_sum_iterate_comp (measurePreserving_rotMap m) hg_int N,
        ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
    have hg_le_sum : ∫ x, |towerG m x| ∂volume ≤ 2 := by
      have hf_sum_int : Integrable (fun x ↦ towerF (m + 1) x + towerF m x)
          (volume : Measure UnitAddCircle) :=
        (integrable_towerF (m + 1)).add (integrable_towerF m)
      calc ∫ x, |towerG m x| ∂volume
          ≤ ∫ x, (towerF (m + 1) x + towerF m x) ∂volume := by
            refine integral_mono hg_int hf_sum_int fun x ↦ ?_
            rw [towerG_def, abs_le]
            constructor <;> linarith [towerF_nonneg (m + 1) x, towerF_nonneg m x]
        _ = (∫ x, towerF (m + 1) x ∂volume) + ∫ x, towerF m x ∂volume :=
            integral_add (integrable_towerF (m + 1)) (integrable_towerF m)
        _ = 2 := by rw [integral_towerF (m + 1), integral_towerF m]; norm_num
    exact hmono.trans (heval ▸ hg_le_sum)

end RokhlinTower

end Papers.arxiv_2401_00567
