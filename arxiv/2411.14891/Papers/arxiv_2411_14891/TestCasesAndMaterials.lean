module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitay Derei, Shmuel Balberg, Shay I.
   Heizler, Elad Steinberg, Ryan G. McClarren, Menahem Krief, "The non-equilibrium Marshak wave
   problem in non-homogeneous media", arXiv:2411.14891 (v1), https://arxiv.org/abs/2411.14891v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14891.RangeOfValidity
public import Papers.arxiv_2411_14891.MarshakAndTransport
import Mathlib.Tactic

/-!
# Benchmark Material Models, Radiation-Constant Cancellation, and Bounds

Formalizes all six non-equilibrium, inhomogeneous Marshak wave benchmark problems of Section 4.2
of `manuscript.tex` (`arXiv:2411.14891v1`) under standard Lean
axioms.

## Main declarations

- Radiation-constant cancellation & rational-power enclosures: `dimA_eq_eliminated_a`,
  `dimA_eq_eliminated_a_unit`, `dimB_eq_eliminated_a`, `dimB_eq_eliminated_a_unit`,
  `simScale_eq_eliminated_a`, `simScale_eq_eliminated_a_unit`, `bathCoeffB_eq_mul_simScale`,
  `lt_rpow_zdiv_nat_of_pow_lt`, `rpow_zdiv_nat_lt_of_lt_pow`, `rpow_zdiv_nat_bounds`.
- Physical constants and benchmark models: `cPhys`, `aPhys`, `test1Model` through `test6Model`
  (with `*_def` definitional lemmas).
- Per-benchmark verification (`test{i}Model_{isPhysical,exponents,isValid,scattering,bounds}`):
  physical admissibility, exact rational exponents, similarity validity, mass integrability,
  scattering opacity admissibility thresholds, and tight numerical enclosures for `dimA`, `dimB`,
  `heatFrontPos`, `bathCoeffB`, and `bathTemp`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2411.14891v1`):
- Section 4.2 (`\label{subsec:Test-cases}`, `manuscript.tex:959-1020`, `1226-1780`), Tests 1–6.

## Formalization Notes

None for Section 4.2 (`manuscript.tex:959-1020`, `1226-1780`).
-/

namespace Papers.arxiv_2411_14891

public section

/-! ### 1. Radiation-Constant Cancellation and Rational-Power Enclosures -/

/-- Eliminates the radiation constant `m.a` completely from `m.dimA` whenever `m.IsPhysical` and
`m.alpha * m.tau + 1 ≠ 0`. -/
theorem dimA_eq_eliminated_a {m : MaterialModel} (hm : m.IsPhysical)
    (hs : m.alpha * m.tau + 1 ≠ 0) :
    m.dimA =
      (m.c * m.G / 3 * m.rho0 ^ (-(1 + m.lam))) ^
          ((m.alpha' * m.tau - 1) / (m.alpha * m.tau + 1)) *
        m.T0 ^ (-(m.alpha + m.alpha') / (m.alpha * m.tau + 1)) *
        (m.c / m.G' * m.rho0 ^ (1 + m.lam')) := by
  let S : ℝ := m.alpha * m.tau + 1
  let e1 : ℝ := -(m.alpha + m.alpha') / (4 * S)
  let e2 : ℝ := (m.alpha' * m.tau - 1) / S
  let qK : ℝ := m.c * m.G / 3 * m.rho0 ^ (-(1 + m.lam))
  let rM : ℝ := m.c / m.G' * m.rho0 ^ (1 + m.lam')
  have hqK : 0 < qK := mul_pos (div_pos (mul_pos hm.c_pos hm.G_pos) (by norm_num))
    (Real.rpow_pos_of_pos hm.rho0_pos _)
  have hT04 : 0 < m.T0 ^ (4 : ℕ) := pow_pos hm.T0_pos 4
  have hT0_exp : ((4 : ℕ) : ℝ) * e1 = -(m.alpha + m.alpha') / S := by
    dsimp [e1, S]; field_simp [hs]
  have hE : m.E0 ^ e1 = m.a ^ e1 * m.T0 ^ (-(m.alpha + m.alpha') / S) := by
    rw [MaterialModel.E0_def, Real.mul_rpow hm.a_pos.le hT04.le, ← Real.rpow_natCast m.T0 4,
      ← Real.rpow_mul hm.T0_pos.le, hT0_exp]
  have hK : m.diffCoeffK ^ e2 = qK ^ e2 * m.a ^ (-(m.alpha / 4) * e2) := by
    rw [MaterialModel.diffCoeffK_def]
    dsimp [qK]
    rw [Real.mul_rpow hqK.le (Real.rpow_pos_of_pos hm.a_pos _).le, ← Real.rpow_mul hm.a_pos.le]
  have ha_exp : e1 + -(m.alpha / 4) * e2 + m.alpha' / 4 = 0 := by
    dsimp [e1, e2, S]; field_simp [hs]; ring
  have ha_cancel : m.a ^ e1 * m.a ^ (-(m.alpha / 4) * e2) * m.a ^ (m.alpha' / 4) = 1 := by
    rw [← Real.rpow_add hm.a_pos, ← Real.rpow_add hm.a_pos, ha_exp, Real.rpow_zero]
  rw [MaterialModel.dimA_def, show -(m.alpha + m.alpha') / (4 * (m.alpha * m.tau + 1)) = e1
      from rfl, show (m.alpha' * m.tau - 1) / (m.alpha * m.tau + 1) = e2 from rfl,
    hE, hK, MaterialModel.absCoeffM_def]
  calc
    m.a ^ e1 * m.T0 ^ (-(m.alpha + m.alpha') / S) * (qK ^ e2 * m.a ^ (-(m.alpha / 4) * e2)) *
        (rM * m.a ^ (m.alpha' / 4))
      = qK ^ e2 * m.T0 ^ (-(m.alpha + m.alpha') / S) * rM *
          (m.a ^ e1 * m.a ^ (-(m.alpha / 4) * e2) * m.a ^ (m.alpha' / 4)) := by ring
    _ = qK ^ e2 * m.T0 ^ (-(m.alpha + m.alpha') / S) * rM := by rw [ha_cancel, mul_one]

/-- Unit-reference specialization (`m.rho0 = 1`, `m.T0 = 1`) of `dimA_eq_eliminated_a`. -/
theorem dimA_eq_eliminated_a_unit {m : MaterialModel} (hm : m.IsPhysical)
    (hs : m.alpha * m.tau + 1 ≠ 0) (hrho : m.rho0 = 1) (hT0 : m.T0 = 1) :
    m.dimA =
      (m.c * m.G / 3) ^ ((m.alpha' * m.tau - 1) / (m.alpha * m.tau + 1)) * (m.c / m.G') := by
  rw [dimA_eq_eliminated_a hm hs, hrho, hT0, Real.one_rpow, Real.one_rpow, Real.one_rpow,
    mul_one, mul_one, mul_one]

/-- Simplifies `m.dimB` so that the radiation constant `m.a` enters linearly whenever
`m.IsPhysical` and `m.alpha * m.tau + 1 ≠ 0`. -/
theorem dimB_eq_eliminated_a {m : MaterialModel} (hm : m.IsPhysical)
    (hs : m.alpha * m.tau + 1 ≠ 0) :
    m.dimB =
      (m.c * m.G / 3 * m.rho0 ^ (-(1 + m.lam))) ^
          (((m.alpha' + m.beta - 4) * m.tau - 1) / (m.alpha * m.tau + 1)) *
        m.T0 ^ ((4 - m.beta - m.alpha - m.alpha') / (m.alpha * m.tau + 1)) *
        (4 * m.c * m.a * m.rho0 ^ (m.lam' + m.mu) / (m.beta * m.G' * m.Fmat)) := by
  let S : ℝ := m.alpha * m.tau + 1
  let e1 : ℝ := (4 - m.beta - m.alpha - m.alpha') / (4 * S)
  let e2 : ℝ := ((m.alpha' + m.beta - 4) * m.tau - 1) / S
  let qK : ℝ := m.c * m.G / 3 * m.rho0 ^ (-(1 + m.lam))
  let rP : ℝ := 4 * m.c * m.rho0 ^ (m.lam' + m.mu) / (m.beta * m.G' * m.Fmat)
  have hqK : 0 < qK := mul_pos (div_pos (mul_pos hm.c_pos hm.G_pos) (by norm_num))
    (Real.rpow_pos_of_pos hm.rho0_pos _)
  have hT04 : 0 < m.T0 ^ (4 : ℕ) := pow_pos hm.T0_pos 4
  have hT0_exp : ((4 : ℕ) : ℝ) * e1 = (4 - m.beta - m.alpha - m.alpha') / S := by
    dsimp [e1, S]; field_simp [hs]
  have hE : m.E0 ^ e1 = m.a ^ e1 * m.T0 ^ ((4 - m.beta - m.alpha - m.alpha') / S) := by
    rw [MaterialModel.E0_def, Real.mul_rpow hm.a_pos.le hT04.le, ← Real.rpow_natCast m.T0 4,
      ← Real.rpow_mul hm.T0_pos.le, hT0_exp]
  have hK : m.diffCoeffK ^ e2 = qK ^ e2 * m.a ^ (-(m.alpha / 4) * e2) := by
    rw [MaterialModel.diffCoeffK_def]
    dsimp [qK]
    rw [Real.mul_rpow hqK.le (Real.rpow_pos_of_pos hm.a_pos _).le, ← Real.rpow_mul hm.a_pos.le]
  have ha_exp : e1 + -(m.alpha / 4) * e2 + (m.alpha' + m.beta) / 4 = 1 := by
    dsimp [e1, e2, S]; field_simp [hs]; ring
  have ha_lin : m.a ^ e1 * m.a ^ (-(m.alpha / 4) * e2) * m.a ^ ((m.alpha' + m.beta) / 4) =
      m.a := by
    rw [← Real.rpow_add hm.a_pos, ← Real.rpow_add hm.a_pos, ha_exp, Real.rpow_one]
  have hP : m.matCoeffP = rP * m.a ^ ((m.alpha' + m.beta) / 4) := by
    rw [MaterialModel.matCoeffP_def]; dsimp [rP]; ring
  rw [MaterialModel.dimB_def,
    show (4 - m.beta - m.alpha - m.alpha') / (4 * (m.alpha * m.tau + 1)) = e1 from rfl,
    show ((m.alpha' + m.beta - 4) * m.tau - 1) / (m.alpha * m.tau + 1) = e2 from rfl,
    hE, hK, hP]
  calc
    m.a ^ e1 * m.T0 ^ ((4 - m.beta - m.alpha - m.alpha') / S) *
        (qK ^ e2 * m.a ^ (-(m.alpha / 4) * e2)) * (rP * m.a ^ ((m.alpha' + m.beta) / 4))
      = qK ^ e2 * m.T0 ^ ((4 - m.beta - m.alpha - m.alpha') / S) *
          ((m.a ^ e1 * m.a ^ (-(m.alpha / 4) * e2) * m.a ^ ((m.alpha' + m.beta) / 4)) * rP) := by
        ring
    _ = qK ^ e2 * m.T0 ^ ((4 - m.beta - m.alpha - m.alpha') / S) * (m.a * rP) := by rw [ha_lin]
    _ = qK ^ e2 * m.T0 ^ ((4 - m.beta - m.alpha - m.alpha') / S) *
          (4 * m.c * m.a * m.rho0 ^ (m.lam' + m.mu) / (m.beta * m.G' * m.Fmat)) := by
        dsimp [rP]; ring

/-- Unit-reference specialization (`m.rho0 = 1`, `m.T0 = 1`) of `dimB_eq_eliminated_a`. -/
theorem dimB_eq_eliminated_a_unit {m : MaterialModel} (hm : m.IsPhysical)
    (hs : m.alpha * m.tau + 1 ≠ 0) (hrho : m.rho0 = 1) (hT0 : m.T0 = 1) :
    m.dimB =
      (m.c * m.G / 3) ^ (((m.alpha' + m.beta - 4) * m.tau - 1) / (m.alpha * m.tau + 1)) *
        (4 * m.c * m.a / (m.beta * m.G' * m.Fmat)) := by
  rw [dimB_eq_eliminated_a hm hs, hrho, hT0, Real.one_rpow, Real.one_rpow, Real.one_rpow,
    mul_one, mul_one, mul_one]

/-- Eliminates the radiation constant `m.a` completely from `m.simScale omega` for any physical
`MaterialModel`. -/
theorem simScale_eq_eliminated_a {m : MaterialModel} (hm : m.IsPhysical) (omega : ℝ) :
    m.simScale omega =
      (m.c * m.G / 3 * m.rho0 ^ (-(1 + m.lam)) * m.T0 ^ m.alpha) ^
        (1 / (2 - omega * (1 + m.lam))) := by
  rw [MaterialModel.simScale_def, MaterialModel.diffCoeffK_def, MaterialModel.E0_def,
    Real.mul_rpow hm.a_pos.le (pow_pos hm.T0_pos 4).le, ← Real.rpow_natCast m.T0 4,
    ← Real.rpow_mul hm.T0_pos.le,
    show ((4 : ℕ) : ℝ) * (m.alpha / 4) = m.alpha by push_cast; ring,
    show m.c * m.G / 3 * m.rho0 ^ (-(1 + m.lam)) * m.a ^ (-(m.alpha / 4)) *
        (m.a ^ (m.alpha / 4) * m.T0 ^ m.alpha) =
      m.c * m.G / 3 * m.rho0 ^ (-(1 + m.lam)) * m.T0 ^ m.alpha *
        (m.a ^ (-(m.alpha / 4)) * m.a ^ (m.alpha / 4)) by ring,
    ← Real.rpow_add hm.a_pos, neg_add_cancel, Real.rpow_zero, mul_one]

/-- Unit-reference specialization (`m.rho0 = 1`, `m.T0 = 1`) of `simScale_eq_eliminated_a`. -/
theorem simScale_eq_eliminated_a_unit {m : MaterialModel} (hm : m.IsPhysical) (omega : ℝ)
    (hrho : m.rho0 = 1) (hT0 : m.T0 = 1) :
    m.simScale omega = (m.c * m.G / 3) ^ (1 / (2 - omega * (1 + m.lam))) := by
  rw [simScale_eq_eliminated_a hm omega, hrho, hT0, Real.one_rpow, Real.one_rpow, mul_one, mul_one]

/-- Relates the Marshak bath coefficient `m.bathCoeffB` directly to `m.simScale`. -/
theorem bathCoeffB_eq_mul_simScale {m : MaterialModel} (hm : m.IsPhysical) (omega S0 : ℝ) :
    m.bathCoeffB omega S0 = (2 / m.c) * m.simScale omega * S0 := by
  rw [MaterialModel.bathCoeffB_def, simScale_eq_eliminated_a hm omega]

/-- Lower rational-power enclosure: `L ^ q < x ^ p → L < x ^ ((p : ℝ) / q)` for `0 < x`, `0 < L`,
and `0 < q`. -/
theorem lt_rpow_zdiv_nat_of_pow_lt {x L : ℝ} (hx : 0 < x) (hL : 0 < L)
    (p : ℤ) {q : ℕ} (hq : 0 < q) (h : L ^ q < x ^ p) :
    L < x ^ ((p : ℝ) / q) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [← Real.rpow_natCast L q, ← Real.rpow_intCast x p] at h
  have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hL.le _) h (one_div_pos.mpr hq0)
  rw [← Real.rpow_mul hL.le, ← Real.rpow_mul hx.le, mul_one_div_cancel hq0.ne', Real.rpow_one,
    mul_one_div] at h1
  exact h1

/-- Upper rational-power enclosure: `x ^ p < U ^ q → x ^ ((p : ℝ) / q) < U` for `0 < x`, `0 < U`,
and `0 < q`. -/
theorem rpow_zdiv_nat_lt_of_lt_pow {x U : ℝ} (hx : 0 < x) (hU : 0 < U)
    (p : ℤ) {q : ℕ} (hq : 0 < q) (h : x ^ p < U ^ q) :
    x ^ ((p : ℝ) / q) < U := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [← Real.rpow_natCast U q, ← Real.rpow_intCast x p] at h
  have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hx.le _) h (one_div_pos.mpr hq0)
  rw [← Real.rpow_mul hx.le, ← Real.rpow_mul hU.le, mul_one_div_cancel hq0.ne', Real.rpow_one,
    mul_one_div] at h1
  exact h1

/-- Two-sided rational-power enclosure from integer/natural power comparisons. -/
theorem rpow_zdiv_nat_bounds {x L U : ℝ} (hx : 0 < x) (hL : 0 < L) (hU : 0 < U)
    (p : ℤ) {q : ℕ} (hq : 0 < q) (hlo : L ^ q < x ^ p) (hhi : x ^ p < U ^ q) :
    L < x ^ ((p : ℝ) / q) ∧ x ^ ((p : ℝ) / q) < U :=
  ⟨lt_rpow_zdiv_nat_of_pow_lt hx hL p hq hlo, rpow_zdiv_nat_lt_of_lt_pow hx hU p hq hhi⟩

private lemma mul_right_interval_of_rpow {x L U K lo hi : ℝ} (hx : 0 < x) (hL : 0 < L)
    (hU : 0 < U) (hK : 0 < K) (p : ℤ) {q : ℕ} (hq : 0 < q) (hlo : L ^ q < x ^ p)
    (hhi : x ^ p < U ^ q) (hlo' : lo < L * K) (hhi' : U * K < hi) :
    lo < x ^ ((p : ℝ) / q) * K ∧ x ^ ((p : ℝ) / q) * K < hi := by
  obtain ⟨h1, h2⟩ := rpow_zdiv_nat_bounds hx hL hU p hq hlo hhi
  exact ⟨hlo'.trans (mul_lt_mul_of_pos_right h1 hK), (mul_lt_mul_of_pos_right h2 hK).trans hhi'⟩

private lemma mul_left_interval {y L U K lo hi : ℝ} (hy : L < y ∧ y < U) (hK : 0 < K)
    (hlo : lo < K * L) (hhi : K * U < hi) : lo < K * y ∧ K * y < hi :=
  ⟨hlo.trans (mul_lt_mul_of_pos_left hy.1 hK), (mul_lt_mul_of_pos_left hy.2 hK).trans hhi⟩

private lemma fourth_root_one_add_bounds {B L U lo hi : ℝ} (hB : L < B ∧ B < U) (hL : 0 ≤ L)
    (hlo : 0 < lo) (hhi : 0 < hi) (hlo' : lo ^ (4 : ℕ) < (1 + L) ^ (1 : ℤ))
    (hhi' : (1 + U) ^ (1 : ℤ) < hi ^ (4 : ℕ)) :
    lo < (1 + B) ^ ((1 : ℝ) / 4) ∧ (1 + B) ^ ((1 : ℝ) / 4) < hi := by
  have hB1 : 0 < 1 + B := by linarith
  have h1 : lo ^ (4 : ℕ) < (1 + B) ^ (1 : ℤ) := by rw [zpow_one] at hlo' ⊢; linarith
  have h2 : (1 + B) ^ (1 : ℤ) < hi ^ (4 : ℕ) := by rw [zpow_one] at hhi' ⊢; linarith
  simpa using rpow_zdiv_nat_bounds hB1 hlo hhi 1 (by norm_num) h1 h2

private lemma isValid_equal_aux {m : MaterialModel} (hm : m.IsPhysical)
    (hα : m.alpha = m.alpha') (hlam : m.lam = m.lam') (hmu : m.mu < 1)
    (hnondeg : 0 < m.alpha + m.alpha' ∨ 0 < m.lam + m.lam') (hβ : m.betaC < m.beta) :
    m.IsValidSimilarity ∧ m.omega < 1 ∧
      ∀ R : ℝ, IntervalIntegrable (m.densityProfile m.omega) MeasureTheory.volume 0 R := by
  have hval := valid_of_betaC_lt_equal_opacities hm hα hlam hmu hnondeg hβ
  have hω : m.omega < 1 := (MaterialModel.isValidSimilarity_iff m).mp hval.1 |>.2.2.2.1
  exact ⟨hval.1, hω, fun R ↦ (densityProfile_intervalIntegrable_of_lt_one hω).1⟩

private lemma isValid_max_aux {m : MaterialModel} (hm : m.IsPhysical)
    (hmu : m.mu < 1) (hnondeg : 0 < m.alpha + m.alpha' ∨ 0 < m.lam + m.lam')
    (hmax : max m.betaC m.betaCPrime < m.beta) :
    m.IsValidSimilarity ∧ m.omega < 1 ∧
      ∀ R : ℝ, IntervalIntegrable (m.densityProfile m.omega) MeasureTheory.volume 0 R := by
  have hval := isValidSimilarity_of_max_crit_lt hm hmu hnondeg hmax
  exact ⟨hval.1, hval.2.2.2, fun R ↦ (densityProfile_intervalIntegrable_of_lt_one hval.2.2.2).1⟩

private lemma unit_bounds_four {m : MaterialModel} (hm : m.IsPhysical)
    (hrho : m.rho0 = 1) (hT0 : m.T0 = 1) (hbeta : 0 < m.beta) (hs : m.alpha * m.tau + 1 ≠ 0)
    {xi0 S0 loA hiA loB hiB loX hiX loBath hiBath : ℝ}
    (LA UA LB UB LS US : ℝ) (pA : ℤ) (qA : ℕ) (pB : ℤ) (qB : ℕ) (pS : ℤ) (qS : ℕ)
    (hqA : 0 < qA) (hqB : 0 < qB) (hqS : 0 < qS)
    (hLA : 0 < LA) (hUA : 0 < UA) (hLB : 0 < LB) (hUB : 0 < UB)
    (hLS : 0 < LS) (hUS : 0 < US) (hxi0 : 0 < xi0) (hS0 : 0 < S0)
    (heA : (m.alpha' * m.tau - 1) / (m.alpha * m.tau + 1) = (pA : ℝ) / qA)
    (heB : ((m.alpha' + m.beta - 4) * m.tau - 1) / (m.alpha * m.tau + 1) = (pB : ℝ) / qB)
    (heS : 1 / (2 - m.omega * (1 + m.lam)) = (pS : ℝ) / qS)
    (hpA_lo : LA ^ qA < (m.c * m.G / 3) ^ pA) (hpA_hi : (m.c * m.G / 3) ^ pA < UA ^ qA)
    (hpB_lo : LB ^ qB < (m.c * m.G / 3) ^ pB) (hpB_hi : (m.c * m.G / 3) ^ pB < UB ^ qB)
    (hpS_lo : LS ^ qS < (m.c * m.G / 3) ^ pS) (hpS_hi : (m.c * m.G / 3) ^ pS < US ^ qS)
    (hA_lo : loA < LA * (m.c / m.G')) (hA_hi : UA * (m.c / m.G') < hiA)
    (hB_lo : loB < LB * (4 * m.c * m.a / (m.beta * m.G' * m.Fmat)))
    (hB_hi : UB * (4 * m.c * m.a / (m.beta * m.G' * m.Fmat)) < hiB)
    (hX_lo : loX < xi0 * LS) (hX_hi : xi0 * US < hiX)
    (hBath_lo : loBath < (2 / m.c * S0) * LS) (hBath_hi : (2 / m.c * S0) * US < hiBath) :
    (loA < m.dimA ∧ m.dimA < hiA) ∧
      (loB < m.dimB ∧ m.dimB < hiB) ∧
      (loX < m.heatFrontPos m.omega m.delta xi0 1 ∧
        m.heatFrontPos m.omega m.delta xi0 1 < hiX) ∧
      (loBath < m.bathCoeffB m.omega S0 ∧ m.bathCoeffB m.omega S0 < hiBath) := by
  have hx : 0 < m.c * m.G / 3 := div_pos (mul_pos hm.c_pos hm.G_pos) (by norm_num)
  have hK1 : 0 < m.c / m.G' := div_pos hm.c_pos hm.G'_pos
  have hK2 : 0 < 4 * m.c * m.a / (m.beta * m.G' * m.Fmat) :=
    div_pos (mul_pos (mul_pos (by norm_num) hm.c_pos) hm.a_pos)
      (mul_pos (mul_pos hbeta hm.G'_pos) hm.Fmat_pos)
  have hS_b : LS < m.simScale m.omega ∧ m.simScale m.omega < US := by
    rw [simScale_eq_eliminated_a_unit hm m.omega hrho hT0, heS]
    exact rpow_zdiv_nat_bounds hx hLS hUS pS hqS hpS_lo hpS_hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dimA_eq_eliminated_a_unit hm hs hrho hT0, heA]
    exact mul_right_interval_of_rpow hx hLA hUA hK1 pA hqA hpA_lo hpA_hi hA_lo hA_hi
  · rw [dimB_eq_eliminated_a_unit hm hs hrho hT0, heB]
    exact mul_right_interval_of_rpow hx hLB hUB hK2 pB hqB hpB_lo hpB_hi hB_lo hB_hi
  · rw [MaterialModel.heatFrontPos_def, Real.one_rpow, mul_one]
    exact mul_left_interval hS_b hxi0 hX_lo hX_hi
  · rw [bathCoeffB_eq_mul_simScale hm, show 2 / m.c * m.simScale m.omega * S0 =
      (2 / m.c * S0) * m.simScale m.omega by ring]
    exact mul_left_interval hS_b (mul_pos (div_pos (by norm_num) hm.c_pos) hS0) hBath_lo hBath_hi

private lemma unit_bounds_five {m : MaterialModel} (hm : m.IsPhysical)
    (hrho : m.rho0 = 1) (hT0 : m.T0 = 1) (hbeta : 0 < m.beta) (hs : m.alpha * m.tau + 1 ≠ 0)
    {xi0 S0 loA hiA loB hiB loX hiX loBath hiBath loT hiT : ℝ}
    (LA UA LB UB LS US : ℝ) (pA : ℤ) (qA : ℕ) (pB : ℤ) (qB : ℕ) (pS : ℤ) (qS : ℕ)
    (hqA : 0 < qA) (hqB : 0 < qB) (hqS : 0 < qS)
    (hLA : 0 < LA) (hUA : 0 < UA) (hLB : 0 < LB) (hUB : 0 < UB)
    (hLS : 0 < LS) (hUS : 0 < US) (hxi0 : 0 < xi0) (hS0 : 0 < S0)
    (hloBath : 0 ≤ loBath) (hloT : 0 < loT) (hhiT : 0 < hiT)
    (heA : (m.alpha' * m.tau - 1) / (m.alpha * m.tau + 1) = (pA : ℝ) / qA)
    (heB : ((m.alpha' + m.beta - 4) * m.tau - 1) / (m.alpha * m.tau + 1) = (pB : ℝ) / qB)
    (heS : 1 / (2 - m.omega * (1 + m.lam)) = (pS : ℝ) / qS)
    (hpA_lo : LA ^ qA < (m.c * m.G / 3) ^ pA) (hpA_hi : (m.c * m.G / 3) ^ pA < UA ^ qA)
    (hpB_lo : LB ^ qB < (m.c * m.G / 3) ^ pB) (hpB_hi : (m.c * m.G / 3) ^ pB < UB ^ qB)
    (hpS_lo : LS ^ qS < (m.c * m.G / 3) ^ pS) (hpS_hi : (m.c * m.G / 3) ^ pS < US ^ qS)
    (hA_lo : loA < LA * (m.c / m.G')) (hA_hi : UA * (m.c / m.G') < hiA)
    (hB_lo : loB < LB * (4 * m.c * m.a / (m.beta * m.G' * m.Fmat)))
    (hB_hi : UB * (4 * m.c * m.a / (m.beta * m.G' * m.Fmat)) < hiB)
    (hX_lo : loX < xi0 * LS) (hX_hi : xi0 * US < hiX)
    (hBath_lo : loBath < (2 / m.c * S0) * LS) (hBath_hi : (2 / m.c * S0) * US < hiBath)
    (hT_lo : loT ^ (4 : ℕ) < (1 + loBath) ^ (1 : ℤ))
    (hT_hi : (1 + hiBath) ^ (1 : ℤ) < hiT ^ (4 : ℕ)) :
    (loA < m.dimA ∧ m.dimA < hiA) ∧
      (loB < m.dimB ∧ m.dimB < hiB) ∧
      (loX < m.heatFrontPos m.omega m.delta xi0 1 ∧
        m.heatFrontPos m.omega m.delta xi0 1 < hiX) ∧
      (loBath < m.bathCoeffB m.omega S0 ∧ m.bathCoeffB m.omega S0 < hiBath) ∧
      (loT < m.bathTemp m.tau m.delta (m.bathCoeffB m.omega S0) 1 ∧
        m.bathTemp m.tau m.delta (m.bathCoeffB m.omega S0) 1 < hiT) := by
  have h4 := unit_bounds_four hm hrho hT0 hbeta hs LA UA LB UB LS US pA qA pB qB pS qS
    hqA hqB hqS hLA hUA hLB hUB hLS hUS hxi0 hS0 heA heB heS hpA_lo hpA_hi hpB_lo hpB_hi
    hpS_lo hpS_hi hA_lo hA_hi hB_lo hB_hi hX_lo hX_hi hBath_lo hBath_hi
  refine ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, ?_⟩
  simp only [MaterialModel.bathTemp_def, Real.one_rpow, hT0, mul_one]
  exact fourth_root_one_add_bounds h4.2.2.2 hloBath hloT hhiT hT_lo hT_hi

/-! ### 2. Physical Constants and Benchmark Models -/

/-- Speed of light in benchmark units (`29.9792458 cm/ns`). -/
noncomputable def cPhys : ℝ := 299792458 / 10 ^ 7

/-- Definitional formula for `cPhys`. -/
theorem cPhys_def : cPhys = 299792458 / 10 ^ 7 := by rfl

/-- Radiation constant in benchmark units (`1.37201693e14 erg/(cm^3 keV^4)`). -/
noncomputable def aPhys : ℝ := 137201693 * (10 : ℝ) ^ 6

/-- Definitional formula for `aPhys`. -/
theorem aPhys_def : aPhys = 137201693 * (10 : ℝ) ^ 6 := by rfl

/-- Test 1 benchmark material model. -/
noncomputable def test1Model : MaterialModel := {
  c := cPhys, a := aPhys, G := 1 / 40, G' := 10, Fmat := 10 ^ 14, rho0 := 1, T0 := 1,
  alpha := 3 / 2, alpha' := 3 / 2, lam := 1 / 5, lam' := 1 / 5, beta := 17 / 5, mu := 14 / 100 }

/-- Definitional formula for `test1Model`. -/
theorem test1Model_def : test1Model = {
  c := cPhys, a := aPhys, G := 1 / 40, G' := 10, Fmat := 10 ^ 14, rho0 := 1, T0 := 1,
  alpha := 3 / 2, alpha' := 3 / 2, lam := 1 / 5, lam' := 1 / 5, beta := 17 / 5,
  mu := 14 / 100 } := by rfl

/-- Test 2 benchmark material model. -/
noncomputable def test2Model : MaterialModel := {
  c := cPhys, a := aPhys, G := 1 / 1000, G' := 10, Fmat := 10 ^ 14, rho0 := 1, T0 := 1,
  alpha := 3, alpha' := 2, lam := 1 / 5, lam' := 1 / 10, beta := 3, mu := 2 / 5 }

/-- Definitional formula for `test2Model`. -/
theorem test2Model_def : test2Model = {
  c := cPhys, a := aPhys, G := 1 / 1000, G' := 10, Fmat := 10 ^ 14, rho0 := 1, T0 := 1,
  alpha := 3, alpha' := 2, lam := 1 / 5, lam' := 1 / 10, beta := 3, mu := 2 / 5 } := by rfl

/-- Test 3 benchmark material model. -/
noncomputable def test3Model : MaterialModel := {
  c := cPhys, a := aPhys, G := 1 / 2, G' := 1000, Fmat := 10 ^ 14, rho0 := 1, T0 := 1,
  alpha := 9 / 2, alpha' := 9 / 2, lam := 9 / 10, lam' := 9 / 10, beta := 6, mu := 3 / 10 }

/-- Definitional formula for `test3Model`. -/
theorem test3Model_def : test3Model = {
  c := cPhys, a := aPhys, G := 1 / 2, G' := 1000, Fmat := 10 ^ 14, rho0 := 1, T0 := 1,
  alpha := 9 / 2, alpha' := 9 / 2, lam := 9 / 10, lam' := 9 / 10, beta := 6, mu := 3 / 10 } := by
  rfl

/-- Test 4 benchmark material model. -/
noncomputable def test4Model : MaterialModel := {
  c := cPhys, a := aPhys, G := 1 / 2, G' := 100, Fmat := 10 ^ 14, rho0 := 1, T0 := 1,
  alpha := 3, alpha' := 2, lam := 1 / 5, lam' := 1 / 10, beta := 13 / 2, mu := 2 / 5 }

/-- Definitional formula for `test4Model`. -/
theorem test4Model_def : test4Model = {
  c := cPhys, a := aPhys, G := 1 / 2, G' := 100, Fmat := 10 ^ 14, rho0 := 1, T0 := 1,
  alpha := 3, alpha' := 2, lam := 1 / 5, lam' := 1 / 10, beta := 13 / 2, mu := 2 / 5 } := by rfl

/-- Test 5 benchmark material model. -/
noncomputable def test5Model : MaterialModel := {
  c := cPhys, a := aPhys, G := 1 / 5, G' := 1 / 5, Fmat := 2 * 10 ^ 14, rho0 := 1, T0 := 1,
  alpha := 3, alpha' := 2, lam := 7 / 20, lam' := 7 / 20, beta := 11 / 2, mu := 1 / 5 }

/-- Definitional formula for `test5Model`. -/
theorem test5Model_def : test5Model = {
  c := cPhys, a := aPhys, G := 1 / 5, G' := 1 / 5, Fmat := 2 * 10 ^ 14, rho0 := 1, T0 := 1,
  alpha := 3, alpha' := 2, lam := 7 / 20, lam' := 7 / 20, beta := 11 / 2, mu := 1 / 5 } := by rfl

/-- Test 6 benchmark material model. -/
noncomputable def test6Model : MaterialModel := {
  c := cPhys, a := aPhys, G := 1 / 2000, G' := 1 / 100, Fmat := 10 ^ 14, rho0 := 1, T0 := 1,
  alpha := 7 / 2, alpha' := 7 / 2, lam := 1, lam' := 1, beta := 5 / 2, mu := 0 }

/-- Definitional formula for `test6Model`. -/
theorem test6Model_def : test6Model = {
  c := cPhys, a := aPhys, G := 1 / 2000, G' := 1 / 100, Fmat := 10 ^ 14, rho0 := 1, T0 := 1,
  alpha := 7 / 2, alpha' := 7 / 2, lam := 1, lam' := 1, beta := 5 / 2, mu := 0 } := by rfl

/-! ### 3. Verification of Benchmark Tests 1–6 -/

/-- Test 1 physical admissibility. -/
theorem test1Model_isPhysical : test1Model.IsPhysical := by
  rw [test1Model_def, cPhys_def, aPhys_def]; constructor <;> norm_num

/-- Test 1 exact exponents (`\tau`, `\omega`, `\delta`, `\beta_c`, `\beta_c'`). -/
theorem test1Model_exponents :
    test1Model.tau = 86 / 57 ∧ test1Model.omega = -(20 / 19) ∧ test1Model.delta = 1 ∧
      test1Model.betaC = 117 / 40 ∧ test1Model.betaCPrime = 117 / 40 := by
  rw [MaterialModel.delta_def, MaterialModel.tau_def, MaterialModel.tauDenom_def,
    MaterialModel.omega_def, MaterialModel.omegaDenom_def, MaterialModel.betaC_def,
    MaterialModel.betaCPrime_def, MaterialModel.alphaBar_def, MaterialModel.lamBar_def,
    test1Model_def]
  norm_num

/-- Test 1 self-similar validity and finite-mass density integrability. -/
theorem test1Model_isValid :
    test1Model.IsValidSimilarity ∧ test1Model.omega < 1 ∧
      ∀ R : ℝ, IntervalIntegrable (test1Model.densityProfile test1Model.omega)
        MeasureTheory.volume 0 R :=
  isValid_equal_aux test1Model_isPhysical (by rw [test1Model_def]) (by rw [test1Model_def])
    (by rw [test1Model_def]; norm_num) (Or.inl (by rw [test1Model_def]; norm_num))
    (by rw [test1Model_exponents.2.2.2.1, test1Model_def]; norm_num)

/-- Test 1 scattering opacity is universally non-negative for all `0 < T`, `0 < \rho`. -/
theorem test1Model_scattering {T rho : ℝ} (hT : 0 < T) (hrho : 0 < rho) :
    0 ≤ test1Model.scatteringOpacity T rho :=
  scatteringOpacity_nonneg_of_equal_exponents test1Model_isPhysical (by rw [test1Model_def])
    (by rw [test1Model_def]) (by rw [test1Model_def]; norm_num) hT hrho

/-- Test 1 numerical enclosures (`\mathcal{A}`, `\mathcal{B}`, `x_F(1)`, `B`,
`T_{\mathrm{bath}}(1)`). -/
theorem test1Model_bounds :
    let xi0 : ℝ := 1.2746051
    let S0 : ℝ := 4.62922
    (1.7524 < test1Model.dimA ∧ test1Model.dimA < 1.7525) ∧
      (4.1561 < test1Model.dimB ∧ test1Model.dimB < 4.1563) ∧
      (0.8332 < test1Model.heatFrontPos test1Model.omega test1Model.delta xi0 1 ∧
        test1Model.heatFrontPos test1Model.omega test1Model.delta xi0 1 < 0.8333) ∧
      (0.2018 < test1Model.bathCoeffB test1Model.omega S0 ∧
        test1Model.bathCoeffB test1Model.omega S0 < 0.2020) ∧
      (1.0470 < test1Model.bathTemp test1Model.tau test1Model.delta
          (test1Model.bathCoeffB test1Model.omega S0) 1 ∧
        test1Model.bathTemp test1Model.tau test1Model.delta
          (test1Model.bathCoeffB test1Model.omega S0) 1 < 1.0471) := by
  intro xi0 S0
  have htau := test1Model_exponents.1; have hω := test1Model_exponents.2.1
  refine unit_bounds_five test1Model_isPhysical (by rw [test1Model_def])
    (by rw [test1Model_def]) (by rw [test1Model_def]; norm_num)
    (by rw [htau, test1Model_def]; norm_num)
    (280 / 479) (197 / 337) (213 / 248) (140 / 163) (202 / 309) (287 / 439)
    12 31 17 155 19 62 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp [xi0]; norm_num) (by dsimp [S0]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [htau, test1Model_def]; norm_num) (by rw [htau, test1Model_def]; norm_num)
    (by rw [hω, test1Model_def]; norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) <;>
    · simp only [test1Model_def, cPhys_def, aPhys_def, xi0, S0]; norm_num

/-- Test 2 physical admissibility. -/
theorem test2Model_isPhysical : test2Model.IsPhysical := by
  rw [test2Model_def, cPhys_def, aPhys_def]; constructor <;> norm_num

/-- Test 2 exact exponents (`\tau`, `\omega`, `\delta`, `\beta_c`, `\beta_c'`). -/
theorem test2Model_exponents :
    test2Model.tau = 6 ∧ test2Model.omega = -(20 / 7) ∧ test2Model.delta = 7 / 2 ∧
      test2Model.betaC = 32 / 11 ∧ test2Model.betaCPrime = 62 / 23 := by
  rw [MaterialModel.delta_def, MaterialModel.tau_def, MaterialModel.tauDenom_def,
    MaterialModel.omega_def, MaterialModel.omegaDenom_def, MaterialModel.betaC_def,
    MaterialModel.betaCPrime_def, MaterialModel.alphaBar_def, MaterialModel.lamBar_def,
    test2Model_def]
  norm_num

/-- Test 2 self-similar validity and finite-mass density integrability. -/
theorem test2Model_isValid :
    test2Model.IsValidSimilarity ∧ test2Model.omega < 1 ∧
      ∀ R : ℝ, IntervalIntegrable (test2Model.densityProfile test2Model.omega)
        MeasureTheory.volume 0 R :=
  isValid_max_aux test2Model_isPhysical (by rw [test2Model_def]; norm_num)
    (Or.inl (by rw [test2Model_def]; norm_num))
    (by rw [test2Model_exponents.2.2.2.1, test2Model_exponents.2.2.2.2, test2Model_def]; norm_num)

/-- Test 2 scattering opacity admissibility threshold (`k_s \ge 0 \iff T \rho^{-1/10} \le 10^4`). -/
theorem test2Model_scattering {T rho : ℝ} (hT : 0 < T) (hrho : 0 < rho) :
    (0 ≤ test2Model.scatteringOpacity T rho ↔ T * rho ^ (-(1 / 10 : ℝ)) ≤ 10 ^ 4) ∧
      (T ≤ 1 → (10 : ℝ) ^ (-40 : ℤ) ≤ rho → 0 ≤ test2Model.scatteringOpacity T rho) := by
  have hiff : 0 ≤ test2Model.scatteringOpacity T rho ↔ T * rho ^ (-(1 / 10 : ℝ)) ≤ 10 ^ 4 := by
    rw [scatteringOpacity_nonneg_iff test2Model_isPhysical hT hrho,
      show test2Model.alpha - test2Model.alpha' = 1 by rw [test2Model_def]; norm_num,
      show test2Model.lam' - test2Model.lam = -(1 / 10 : ℝ) by rw [test2Model_def]; norm_num,
      show test2Model.G' / test2Model.G = 10 ^ 4 by rw [test2Model_def]; norm_num,
      Real.rpow_one]
  refine ⟨hiff, fun hT1 hrho_lo ↦ hiff.mpr ?_⟩
  have hpow : rho ^ (-(1 / 10 : ℝ)) ≤ ((10 : ℝ) ^ (-40 : ℤ)) ^ (-(1 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hrho_lo (by norm_num)
  have h10 : ((10 : ℝ) ^ (-40 : ℤ)) ^ (-(1 / 10 : ℝ)) = 10 ^ 4 := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h10] at hpow
  nlinarith

/-- Test 2 numerical enclosures (`\mathcal{A}`, `\mathcal{B}`, `x_F(1)`, `B`). -/
theorem test2Model_bounds :
    let xi0 : ℝ := 0.615503394
    let S0 : ℝ := 12.5696
    (0.2083 < test2Model.dimA ∧ test2Model.dimA < 0.2084) ∧
      (1.6319 < test2Model.dimB ∧ test2Model.dimB < 1.6321) ∧
      (0.2634 < test2Model.heatFrontPos test2Model.omega test2Model.delta xi0 1 ∧
        test2Model.heatFrontPos test2Model.omega test2Model.delta xi0 1 < 0.2635) ∧
      (0.3589 < test2Model.bathCoeffB test2Model.omega S0 ∧
        test2Model.bathCoeffB test2Model.omega S0 < 0.3590) := by
  intro xi0 S0
  have htau := test2Model_exponents.1; have hω := test2Model_exponents.2.1
  refine unit_bounds_four test2Model_isPhysical (by rw [test2Model_def])
    (by rw [test2Model_def]) (by rw [test2Model_def]; norm_num)
    (by rw [htau, test2Model_def]; norm_num)
    (23 / 331) (31 / 446) (147 / 494) (111 / 373) (116 / 271) (128 / 299)
    11 19 5 19 7 38 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp [xi0]; norm_num) (by dsimp [S0]; norm_num)
    (by rw [htau, test2Model_def]; norm_num) (by rw [htau, test2Model_def]; norm_num)
    (by rw [hω, test2Model_def]; norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [test2Model_def, cPhys_def, aPhys_def, xi0, S0]; norm_num

/-- Test 3 physical admissibility. -/
theorem test3Model_isPhysical : test3Model.IsPhysical := by
  rw [test3Model_def, cPhys_def, aPhys_def]; constructor <;> norm_num

/-- Test 3 exact exponents (`\tau`, `\omega`, `\delta`, `\beta_c`, `\beta_c'`). -/
theorem test3Model_exponents :
    test3Model.tau = 14 / 139 ∧ test3Model.omega = 40 / 139 ∧ test3Model.delta = 1 ∧
      test3Model.betaC = 89 / 38 ∧ test3Model.betaCPrime = 89 / 38 := by
  rw [MaterialModel.delta_def, MaterialModel.tau_def, MaterialModel.tauDenom_def,
    MaterialModel.omega_def, MaterialModel.omegaDenom_def, MaterialModel.betaC_def,
    MaterialModel.betaCPrime_def, MaterialModel.alphaBar_def, MaterialModel.lamBar_def,
    test3Model_def]
  norm_num

/-- Test 3 self-similar validity and finite-mass density integrability. -/
theorem test3Model_isValid :
    test3Model.IsValidSimilarity ∧ test3Model.omega < 1 ∧
      ∀ R : ℝ, IntervalIntegrable (test3Model.densityProfile test3Model.omega)
        MeasureTheory.volume 0 R :=
  isValid_equal_aux test3Model_isPhysical (by rw [test3Model_def]) (by rw [test3Model_def])
    (by rw [test3Model_def]; norm_num) (Or.inl (by rw [test3Model_def]; norm_num))
    (by rw [test3Model_exponents.2.2.2.1, test3Model_def]; norm_num)

/-- Test 3 scattering opacity is universally non-negative for all `0 < T`, `0 < \rho`. -/
theorem test3Model_scattering {T rho : ℝ} (hT : 0 < T) (hrho : 0 < rho) :
    0 ≤ test3Model.scatteringOpacity T rho :=
  scatteringOpacity_nonneg_of_equal_exponents test3Model_isPhysical (by rw [test3Model_def])
    (by rw [test3Model_def]) (by rw [test3Model_def]; norm_num) hT hrho

/-- Test 3 numerical enclosures (`\mathcal{A}`, `\mathcal{B}`, `x_F(1)`, `B`,
`T_{\mathrm{bath}}(1)`). -/
theorem test3Model_bounds :
    let xi0 : ℝ := 0.31411518
    let S0 : ℝ := 0.20284
    (0.01636 < test3Model.dimA ∧ test3Model.dimA < 0.01637) ∧
      (0.01870 < test3Model.dimB ∧ test3Model.dimB < 0.01872) ∧
      (0.9502 < test3Model.heatFrontPos test3Model.omega test3Model.delta xi0 1 ∧
        test3Model.heatFrontPos test3Model.omega test3Model.delta xi0 1 < 0.9504) ∧
      (0.04093 < test3Model.bathCoeffB test3Model.omega S0 ∧
        test3Model.bathCoeffB test3Model.omega S0 < 0.04095) ∧
      (1.0100 < test3Model.bathTemp test3Model.tau test3Model.delta
          (test3Model.bathCoeffB test3Model.omega S0) 1 ∧
        test3Model.bathTemp test3Model.tau test3Model.delta
          (test3Model.bathCoeffB test3Model.omega S0) 1 < 1.0102) := by
  intro xi0 S0
  have htau := test3Model_exponents.1; have hω := test3Model_exponents.2.1
  refine unit_bounds_five test3Model_isPhysical (by rw [test3Model_def])
    (by rw [test3Model_def]) (by rw [test3Model_def]; norm_num)
    (by rw [htau, test3Model_def]; norm_num)
    (107 / 196) (95 / 174) (103 / 151) (43 / 63) (481 / 159) (118 / 39)
    (-38) 101 (-24) 101 139 202 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp [xi0]; norm_num) (by dsimp [S0]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [htau, test3Model_def]; norm_num) (by rw [htau, test3Model_def]; norm_num)
    (by rw [hω, test3Model_def]; norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) <;>
    · simp only [test3Model_def, cPhys_def, aPhys_def, xi0, S0]; norm_num

/-- Test 4 physical admissibility. -/
theorem test4Model_isPhysical : test4Model.IsPhysical := by
  rw [test4Model_def, cPhys_def, aPhys_def]; constructor <;> norm_num

/-- Test 4 exact exponents (`\tau`, `\omega`, `\delta`, `\beta_c`, `\beta_c'`). -/
theorem test4Model_exponents :
    test4Model.tau = 12 / 79 ∧ test4Model.omega = 4 / 7 ∧ test4Model.delta = 175 / 158 ∧
      test4Model.betaC = 32 / 11 ∧ test4Model.betaCPrime = 62 / 23 := by
  rw [MaterialModel.delta_def, MaterialModel.tau_def, MaterialModel.tauDenom_def,
    MaterialModel.omega_def, MaterialModel.omegaDenom_def, MaterialModel.betaC_def,
    MaterialModel.betaCPrime_def, MaterialModel.alphaBar_def, MaterialModel.lamBar_def,
    test4Model_def]
  norm_num

/-- Test 4 self-similar validity and finite-mass density integrability. -/
theorem test4Model_isValid :
    test4Model.IsValidSimilarity ∧ test4Model.omega < 1 ∧
      ∀ R : ℝ, IntervalIntegrable (test4Model.densityProfile test4Model.omega)
        MeasureTheory.volume 0 R :=
  isValid_max_aux test4Model_isPhysical (by rw [test4Model_def]; norm_num)
    (Or.inl (by rw [test4Model_def]; norm_num))
    (by rw [test4Model_exponents.2.2.2.1, test4Model_exponents.2.2.2.2, test4Model_def]; norm_num)

/-- Test 4 scattering opacity admissibility threshold (`k_s \ge 0 \iff T \rho^{-1/10} \le 200`). -/
theorem test4Model_scattering {T rho : ℝ} (hT : 0 < T) (hrho : 0 < rho) :
    (0 ≤ test4Model.scatteringOpacity T rho ↔ T * rho ^ (-(1 / 10 : ℝ)) ≤ 200) ∧
      (T ≤ 1 → (1 / 200 : ℝ) ^ (10 : ℕ) ≤ rho → 0 ≤ test4Model.scatteringOpacity T rho) := by
  have hiff : 0 ≤ test4Model.scatteringOpacity T rho ↔ T * rho ^ (-(1 / 10 : ℝ)) ≤ 200 := by
    rw [scatteringOpacity_nonneg_iff test4Model_isPhysical hT hrho,
      show test4Model.alpha - test4Model.alpha' = 1 by rw [test4Model_def]; norm_num,
      show test4Model.lam' - test4Model.lam = -(1 / 10 : ℝ) by rw [test4Model_def]; norm_num,
      show test4Model.G' / test4Model.G = 200 by rw [test4Model_def]; norm_num,
      Real.rpow_one]
  refine ⟨hiff, fun hT1 hrho_lo ↦ hiff.mpr ?_⟩
  have hpow : rho ^ (-(1 / 10 : ℝ)) ≤ ((1 / 200 : ℝ) ^ (10 : ℕ)) ^ (-(1 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hrho_lo (by norm_num)
  have h200 : ((1 / 200 : ℝ) ^ (10 : ℕ)) ^ (-(1 / 10 : ℝ)) = 200 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h200] at hpow
  nlinarith

/-- Test 4 numerical enclosures (`\mathcal{A}`, `\mathcal{B}`, `x_F(1)`, `B`). -/
theorem test4Model_bounds :
    let xi0 : ℝ := 0.48463864
    let S0 : ℝ := 0.260125
    (0.13888 < test4Model.dimA ∧ test4Model.dimA < 0.13890) ∧
      (0.17841 < test4Model.dimB ∧ test4Model.dimB < 0.17843) ∧
      (1.6482 < test4Model.heatFrontPos test4Model.omega test4Model.delta xi0 1 ∧
        test4Model.heatFrontPos test4Model.omega test4Model.delta xi0 1 < 1.6483) ∧
      (0.05901 < test4Model.bathCoeffB test4Model.omega S0 ∧
        test4Model.bathCoeffB test4Model.omega S0 < 0.05903) := by
  intro xi0 S0
  have htau := test4Model_exponents.1; have hω := test4Model_exponents.2.1
  refine unit_bounds_four test4Model_isPhysical (by rw [test4Model_def])
    (by rw [test4Model_def]) (by rw [test4Model_def]; norm_num)
    (by rw [htau, test4Model_def]; norm_num)
    (82 / 177) (101 / 218) (203 / 288) (43 / 61) (755 / 222) (670 / 197)
    (-11) 23 (-5) 23 35 46 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp [xi0]; norm_num) (by dsimp [S0]; norm_num)
    (by rw [htau, test4Model_def]; norm_num) (by rw [htau, test4Model_def]; norm_num)
    (by rw [hω, test4Model_def]; norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [test4Model_def, cPhys_def, aPhys_def, xi0, S0]; norm_num

/-- Test 5 physical admissibility. -/
theorem test5Model_isPhysical : test5Model.IsPhysical := by
  rw [test5Model_def, cPhys_def, aPhys_def]; constructor <;> norm_num

/-- Test 5 exact exponents (`\tau`, `\omega`, `\delta`, `\beta_c`, `\beta_c'`). -/
theorem test5Model_exponents :
    test5Model.tau = 32 / 145 ∧ test5Model.omega = 60 / 161 ∧ test5Model.delta = 161 / 145 ∧
      test5Model.betaC = 76 / 27 ∧ test5Model.betaCPrime = 68 / 27 := by
  rw [MaterialModel.delta_def, MaterialModel.tau_def, MaterialModel.tauDenom_def,
    MaterialModel.omega_def, MaterialModel.omegaDenom_def, MaterialModel.betaC_def,
    MaterialModel.betaCPrime_def, MaterialModel.alphaBar_def, MaterialModel.lamBar_def,
    test5Model_def]
  norm_num

/-- Test 5 self-similar validity and finite-mass density integrability. -/
theorem test5Model_isValid :
    test5Model.IsValidSimilarity ∧ test5Model.omega < 1 ∧
      ∀ R : ℝ, IntervalIntegrable (test5Model.densityProfile test5Model.omega)
        MeasureTheory.volume 0 R :=
  isValid_max_aux test5Model_isPhysical (by rw [test5Model_def]; norm_num)
    (Or.inl (by rw [test5Model_def]; norm_num))
    (by rw [test5Model_exponents.2.2.2.1, test5Model_exponents.2.2.2.2, test5Model_def]; norm_num)

/-- Test 5 scattering opacity admissibility threshold (`0 \le k_s \iff T \le 1` and
`k_s < 0 \iff 1 < T`). -/
theorem test5Model_scattering {T rho : ℝ} (hT : 0 < T) (hrho : 0 < rho) :
    (0 ≤ test5Model.scatteringOpacity T rho ↔ T ≤ 1) ∧
      (test5Model.scatteringOpacity T rho < 0 ↔ 1 < T) := by
  have hm := test5Model_isPhysical
  have h1 : 0 ≤ test5Model.scatteringOpacity T rho ↔ T ≤ 1 := by
    rw [scatteringOpacity_nonneg_iff hm hT hrho,
      show test5Model.alpha - test5Model.alpha' = 1 by rw [test5Model_def]; norm_num,
      show test5Model.lam' - test5Model.lam = 0 by rw [test5Model_def]; norm_num,
      show test5Model.G' / test5Model.G = 1 by rw [test5Model_def]; norm_num,
      Real.rpow_one, Real.rpow_zero, mul_one]
  have h2 : test5Model.scatteringOpacity T rho < 0 ↔ 1 < T := by
    rw [scatteringOpacity_neg_iff_of_alpha'_lt hm (by rw [test5Model_def]; norm_num) hT hrho,
      show test5Model.G' / test5Model.G = 1 by rw [test5Model_def]; norm_num,
      show test5Model.lam - test5Model.lam' = 0 by rw [test5Model_def]; norm_num,
      Real.rpow_zero, mul_one, Real.one_rpow]
  exact ⟨h1, h2⟩

/-- Test 5 numerical enclosures (`\mathcal{A}`, `\mathcal{B}`, `x_F(1)`, `B`). -/
theorem test5Model_bounds :
    let xi0 : ℝ := 0.53073002
    let S0 : ℝ := 0.840029
    (118.77 < test5Model.dimA ∧ test5Model.dimA < 118.78) ∧
      (68.02 < test5Model.dimB ∧ test5Model.dimB < 68.03) ∧
      (0.8428 < test5Model.heatFrontPos test5Model.omega test5Model.delta xi0 1 ∧
        test5Model.heatFrontPos test5Model.omega test5Model.delta xi0 1 < 0.8430) ∧
      (0.08900 < test5Model.bathCoeffB test5Model.omega S0 ∧
        test5Model.bathCoeffB test5Model.omega S0 < 0.08901) := by
  intro xi0 S0
  have htau := test5Model_exponents.1; have hω := test5Model_exponents.2.1
  refine unit_bounds_four test5Model_isPhysical (by rw [test5Model_def])
    (by rw [test5Model_def]) (by rw [test5Model_def]; norm_num)
    (by rw [htau, test5Model_def]; norm_num)
    (145 / 183) (229 / 289) (372 / 409) (161 / 177) (1234 / 777) (27 / 17)
    (-81) 241 (-33) 241 161 241 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp [xi0]; norm_num) (by dsimp [S0]; norm_num)
    (by rw [htau, test5Model_def]; norm_num) (by rw [htau, test5Model_def]; norm_num)
    (by rw [hω, test5Model_def]; norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [test5Model_def, cPhys_def, aPhys_def, xi0, S0]; norm_num

/-- Test 6 physical admissibility. -/
theorem test6Model_isPhysical : test6Model.IsPhysical := by
  rw [test6Model_def, cPhys_def, aPhys_def]; constructor <;> norm_num

/-- Test 6 exact exponents (`\tau`, `\omega`, `\delta`, `\beta_c`, `\beta_c'`). -/
theorem test6Model_exponents :
    test6Model.tau = 2 ∧ test6Model.omega = -3 ∧ test6Model.delta = 1 ∧
      test6Model.betaC = 9 / 4 ∧ test6Model.betaCPrime = 9 / 4 := by
  rw [MaterialModel.delta_def, MaterialModel.tau_def, MaterialModel.tauDenom_def,
    MaterialModel.omega_def, MaterialModel.omegaDenom_def, MaterialModel.betaC_def,
    MaterialModel.betaCPrime_def, MaterialModel.alphaBar_def, MaterialModel.lamBar_def,
    test6Model_def]
  norm_num

/-- Test 6 self-similar validity and finite-mass density integrability. -/
theorem test6Model_isValid :
    test6Model.IsValidSimilarity ∧ test6Model.omega < 1 ∧
      ∀ R : ℝ, IntervalIntegrable (test6Model.densityProfile test6Model.omega)
        MeasureTheory.volume 0 R :=
  isValid_equal_aux test6Model_isPhysical (by rw [test6Model_def]) (by rw [test6Model_def])
    (by rw [test6Model_def]; norm_num) (Or.inl (by rw [test6Model_def]; norm_num))
    (by rw [test6Model_exponents.2.2.2.1, test6Model_def]; norm_num)

/-- Test 6 scattering opacity is universally non-negative for all `0 < T`, `0 < \rho`. -/
theorem test6Model_scattering {T rho : ℝ} (hT : 0 < T) (hrho : 0 < rho) :
    0 ≤ test6Model.scatteringOpacity T rho :=
  scatteringOpacity_nonneg_of_equal_exponents test6Model_isPhysical (by rw [test6Model_def])
    (by rw [test6Model_def]) (by rw [test6Model_def]; norm_num) hT hrho

/-- Test 6 numerical enclosures (`\mathcal{A}`, `\mathcal{B}`, `x_F(1)`, `B`,
`T_{\mathrm{bath}}(1)`). -/
theorem test6Model_bounds :
    let xi0 : ℝ := 1.19867771
    let S0 : ℝ := 9.31253
    (56.340 < test6Model.dimA ∧ test6Model.dimA < 56.342) ∧
      (902.19 < test6Model.dimB ∧ test6Model.dimB < 902.21) ∧
      (0.6180 < test6Model.heatFrontPos test6Model.omega test6Model.delta xi0 1 ∧
        test6Model.heatFrontPos test6Model.omega test6Model.delta xi0 1 < 0.6181) ∧
      (0.3203 < test6Model.bathCoeffB test6Model.omega S0 ∧
        test6Model.bathCoeffB test6Model.omega S0 < 0.3204) ∧
      (1.0719 < test6Model.bathTemp test6Model.tau test6Model.delta
          (test6Model.bathCoeffB test6Model.omega S0) 1 ∧
        test6Model.bathTemp test6Model.tau test6Model.delta
          (test6Model.bathCoeffB test6Model.omega S0) 1 < 1.0720) := by
  intro xi0 S0
  have htau := test6Model_exponents.1; have hω := test6Model_exponents.2.1
  refine unit_bounds_five test6Model_isPhysical (by rw [test6Model_def])
    (by rw [test6Model_def]) (by rw [test6Model_def]; norm_num)
    (by rw [htau, test6Model_def]; norm_num)
    (90 / 4789) (19 / 1011) (129 / 941) (146 / 1065) (248 / 481) (33 / 64)
    3 4 3 8 1 8 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp [xi0]; norm_num) (by dsimp [S0]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [htau, test6Model_def]; norm_num) (by rw [htau, test6Model_def]; norm_num)
    (by rw [hω, test6Model_def]; norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) <;>
    · simp only [test6Model_def, cPhys_def, aPhys_def, xi0, S0]; norm_num

end

end Papers.arxiv_2411_14891
