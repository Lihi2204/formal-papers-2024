module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. A. Galyaev, Yu. L. Sachkov,
   "Lorentzian problems on the Heisenberg group" ("Лоренцева задача на группе Гейзенберга"),
   arXiv:2407.07379 (2025-07-08), https://arxiv.org/abs/2407.07379. Original paper copyright
   (c) 2024-2025 I. A. Galyaev, Yu. L. Sachkov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2407_07379.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Second Lorentzian Problem on the Heisenberg Group: Pontryagin Maximum Principle and Extremals

Pontryagin Maximum Principle analysis and explicit parametrization of abnormal and normal extremal
trajectories for the second left-invariant Lorentzian problem on the three-dimensional Heisenberg
group `ℝ × ℝ × ℝ`:

* Pontryagin functions `pontryagin2`, `pontryagin2Abn` (`ν = 0`), and `pontryagin2Norm` (`ν = -1`),
  canonical-to-left-invariant covector map `leftInvHam2`, and equivalence between the canonical
  adjoint ODE (`a' = -c u₂ / 2`, `b' = c u₁ / 2`, `c' = 0`) and the left-invariant adjoint ODE
  (`h₁' = -h₃ u₂`, `h₂' = h₃ u₁`, `h₃' = 0`).
* Four-region maximization classification of `pontryagin2Abn h` on `controlSet2` and explicit
  lightlike abnormal extremals (`abnCovec2`, `abnControl2`, `abnTraj2`) with ODE, admissibility,
  zero Lorentzian length, nontriviality, and Pontryagin maximality proofs.
* Four-region maximization classification of `pontryagin2Norm h` on `controlSet2`, normal
  Hamiltonian `hamiltonian2`, canonical-to-left-invariant Hamiltonian ODE equivalence, and explicit
  unit-speed timelike normal geodesics (`normCovec2`, `normControl2`, `normTraj2`).

## Main declarations

In `namespace Papers.arxiv_2407_07379`:

* `pontryagin2`, `pontryagin2Abn`, `pontryagin2Norm`, `leftInvHam2`,
  `hasDerivAt_leftInvHam2_iff_canonAdjoint2`.
* `abs_mul_add_abs_mul_le_second`, `pontryagin2Abn_case1`, `pontryagin2Abn_neg_of_case2`,
  `isGreatest_pontryagin2Abn_case2`, `tendsto_pontryagin2Abn_case3`,
  `not_bddAbove_pontryagin2Abn_case3`, `isGreatest_pontryagin2Abn_case4`,
  `pontryagin2Abn_eq_zero_iff_case4`, `lightlike_control2_case4`.
* `abnCovec2`, `abnControl2`, `abnTraj2`, `hasDerivAt_abnTraj2`, `hasDerivAt_abnCovec2`,
  `isAdmissible2_abnTraj2`, `lorentzianLength2_abnTraj2`, `abnCovec2_ne_zero`,
  `isGreatest_pontryagin2Abn_abnCovec2`.
* `not_bddAbove_pontryagin2Norm_of_fst_nonneg`, `not_bddAbove_pontryagin2Norm_case2`,
  `not_bddAbove_pontryagin2Norm_case3`, `not_bddAbove_pontryagin2Norm_case4_lt_one`,
  `isGreatest_pontryagin2Norm_case4_gt_one`, `isGreatest_pontryagin2Norm_case4_eq_one`,
  `pontryagin2Norm_eq_zero_iff_case4_eq_one`, `pontryagin2Norm_eq_zero_unit_iff_case4_eq_one`,
  `bddAbove_pontryagin2Norm_iff`.
* `hamiltonian2`, `hamiltonian2_canonical_ode_iff`, `hasDerivAt_hamiltonian2_zero`,
  `hamiltonian2_sign_discrepancy_witness`, `normCovec2`, `normControl2`, `normTraj2`,
  `hasDerivAt_normCovec2`, `hasDerivAt_normTraj2`, `isGreatest_pontryagin2Norm_normCovec2`,
  `isAdmissible2_normTraj2`, `lorentzianLength2_normTraj2`.

## Source correspondence

* `main.tex` (`arXiv:2407.07379`, 2025-07-08, Section 3,
  lines 392–587):
  - Subsection 3.1 (`\label{pr21}`–`\label{pr24}`, lines 393–434): `pontryagin2`, `leftInvHam2`,
    and canonical vs left-invariant adjoint ODEs.
  - Subsection 3.2 (lines 406–499): `pontryagin2Abn`, four-region maximization, `abnCovec2`,
    `abnControl2`, `abnTraj2`.
  - Subsection 3.3 (`\label{dh21}`–`\label{d2q}`, lines 501–587): `pontryagin2Norm`, four-region
    maximization, `hamiltonian2`, `normCovec2`, `normControl2`, `normTraj2`.

## Formalization Notes

* Subsection 3.3, lines 543–554 (`arXiv:2407.07379`, 2025-07-08): in Region 4
  (`h₂² + h₃² - h₁² < 0`, `h₁ < 0`), `R = √(h₁² - h₂² - h₃²)`. At `R = 1` (`h₁² - h₂² - h₃² = 1`),
  the maximum of `h_u⁻¹` on `U` is `0`, attained on `(-ρ h₁, ρ h₂, ρ h₃)` (`ρ ≥ 0`) and uniquely at
  `(-h₁, h₂, h₃)` under `u₁² - u₂² - u₃² = 1` (lines 543–544 write `h₂² + h₃² - h₁²` under the
  radical). Likewise, line 546 writes `H = (h₁² + h₂² - h₃²) / 2` and line 554 writes
  `h₂² + h₃² - h₁² = 1`, `H = 1 / 2`, whereas the Hamiltonian generating
  `\eqref{dh21}`–`\eqref{d2q}` (matching Section 4.3, line 743) is
  `hamiltonian2 h = (-h₁² + h₂² + h₃²) / 2` with level `-1 / 2` on `h₁² - h₂² - h₃² = 1`
  (`hamiltonian2_sign_discrepancy_witness`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_07379

open Filter MeasureTheory Set Topology Heisenberg

/-! ### 1. Pontryagin Functions, Left-Invariant Covectors, and Adjoint System -/

section PontryaginAndAdjoint

/-- General Pontryagin function `h_u^ν = u₁ h₁ + u₂ h₂ + u₃ h₃ - ν √(u₁² - u₂² - u₃²)` for the
second Lorentzian problem on the Heisenberg group. -/
def pontryagin2 (ν : ℝ) (h u : ℝ × ℝ × ℝ) : ℝ :=
  u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 - ν * √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2)
lemma pontryagin2_def (ν : ℝ) (h u : ℝ × ℝ × ℝ) :
    pontryagin2 ν h u =
      u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 - ν * √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2) := rfl
/-- Abnormal Pontryagin function `h_u^0 = u₁ h₁ + u₂ h₂ + u₃ h₃` (`ν = 0`) for the second
problem. -/
def pontryagin2Abn (h u : ℝ × ℝ × ℝ) : ℝ := u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2
lemma pontryagin2Abn_def (h u : ℝ × ℝ × ℝ) :
    pontryagin2Abn h u = u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 := rfl
/-- Normal Pontryagin function `h_u^{-1} = pontryagin2 (-1) h u` (`ν = -1`) for the second
problem. -/
def pontryagin2Norm (h u : ℝ × ℝ × ℝ) : ℝ := pontryagin2 (-1) h u
lemma pontryagin2Norm_def (h u : ℝ × ℝ × ℝ) : pontryagin2Norm h u = pontryagin2 (-1) h u := rfl
/-- Explicit expansion `pontryagin2Norm h u = u₁ h₁ + u₂ h₂ + u₃ h₃ + √(u₁² - u₂² - u₃²)`. -/
theorem pontryagin2Norm_eq (h u : ℝ × ℝ × ℝ) :
    pontryagin2Norm h u =
      u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 + √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2) := by
  rw [pontryagin2Norm_def, pontryagin2_def]; ring
@[simp, grind =] lemma pontryagin2_zero (h u : ℝ × ℝ × ℝ) :
    pontryagin2 0 h u = pontryagin2Abn h u := by rw [pontryagin2_def, pontryagin2Abn_def]; ring
@[simp, grind =] lemma pontryagin2_neg_one (h u : ℝ × ℝ × ℝ) :
    pontryagin2 (-1) h u = pontryagin2Norm h u := rfl
@[simp, grind =] lemma pontryagin2Abn_zero_right (h : ℝ × ℝ × ℝ) : pontryagin2Abn h 0 = 0 := by
  simp [pontryagin2Abn_def]
@[simp, grind =] lemma pontryagin2Abn_zero_left (u : ℝ × ℝ × ℝ) : pontryagin2Abn 0 u = 0 := by
  simp [pontryagin2Abn_def]
@[simp, grind =] lemma pontryagin2Norm_zero_right (h : ℝ × ℝ × ℝ) : pontryagin2Norm h 0 = 0 := by
  simp [pontryagin2Norm_eq]

/-- Canonical-to-left-invariant covector map `h_i = ⟨p, X_i(q)⟩` sending canonical coordinates
`q = (x, y, z)` and `p = (a, b, c)` to `(a - c y / 2, b + c x / 2, c)`. -/
def leftInvHam2 (q p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 - p.2.2 * q.2.1 / 2, p.2.1 + p.2.2 * q.1 / 2, p.2.2)
lemma leftInvHam2_def (q p : ℝ × ℝ × ℝ) :
    leftInvHam2 q p = (p.1 - p.2.2 * q.2.1 / 2, p.2.1 + p.2.2 * q.1 / 2, p.2.2) := rfl
@[simp, grind =] lemma leftInvHam2_fst (q p : ℝ × ℝ × ℝ) :
    (leftInvHam2 q p).1 = p.1 - p.2.2 * q.2.1 / 2 := rfl
@[simp, grind =] lemma leftInvHam2_snd_fst (q p : ℝ × ℝ × ℝ) :
    (leftInvHam2 q p).2.1 = p.2.1 + p.2.2 * q.1 / 2 := rfl
@[simp, grind =] lemma leftInvHam2_snd_snd (q p : ℝ × ℝ × ℝ) : (leftInvHam2 q p).2.2 = p.2.2 := rfl
@[simp, grind =] lemma leftInvHam2_zero_right (q : ℝ × ℝ × ℝ) : leftInvHam2 q 0 = 0 := by
  ext <;> simp

private def canonCovec2 (q h : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (h.1 + h.2.2 * q.2.1 / 2, h.2.1 - h.2.2 * q.1 / 2, h.2.2)
private lemma canonCovec2_leftInvHam2 (q p : ℝ × ℝ × ℝ) :
    canonCovec2 q (leftInvHam2 q p) = p := by ext <;> simp [canonCovec2, leftInvHam2_def]
private lemma leftInvHam2_canonCovec2 (q h : ℝ × ℝ × ℝ) :
    leftInvHam2 q (canonCovec2 q h) = h := by ext <;> simp [canonCovec2, leftInvHam2_def]

/-- `leftInvHam2 q p = 0` holds if and only if the canonical covector `p` vanishes. -/
theorem leftInvHam2_eq_zero_iff {q p : ℝ × ℝ × ℝ} : leftInvHam2 q p = 0 ↔ p = 0 :=
  ⟨fun h ↦ by
      have hc := congrArg (canonCovec2 q) h
      rw [canonCovec2_leftInvHam2] at hc
      exact hc.trans (by ext <;> simp [canonCovec2]),
    fun h ↦ h ▸ leftInvHam2_zero_right q⟩
/-- Canonical coordinate expression of `pontryagin2 ν (leftInvHam2 q p) u`. -/
theorem pontryagin2_leftInvHam2 (ν : ℝ) (q p u : ℝ × ℝ × ℝ) :
    pontryagin2 ν (leftInvHam2 q p) u =
      p.1 * (frameEquiv12 q u).1 + p.2.1 * (frameEquiv12 q u).2.1 +
        p.2.2 * (frameEquiv12 q u).2.2 - ν * √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2) := by
  rw [pontryagin2_def, frameEquiv12_def, leftInvHam2_def]; ring

private lemma hasDerivAt_prod3 {f₁ f₂ f₃ : ℝ → ℝ} {d₁ d₂ d₃ t : ℝ}
    (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) (h₃ : HasDerivAt f₃ d₃ t) :
    HasDerivAt (fun s ↦ (f₁ s, f₂ s, f₃ s)) (d₁, d₂, d₃) t :=
  h₁.prodMk (h₂.prodMk h₃)
private lemma hasDerivAt_coord3 {f : ℝ → ℝ × ℝ × ℝ} {d : ℝ × ℝ × ℝ} {t : ℝ}
    (hf : HasDerivAt f d t) :
    HasDerivAt (fun s ↦ (f s).1) d.1 t ∧
      HasDerivAt (fun s ↦ (f s).2.1) d.2.1 t ∧
      HasDerivAt (fun s ↦ (f s).2.2) d.2.2 t :=
  ⟨hf.fst, hf.snd.fst, hf.snd.snd⟩
private lemma hasDerivAt_congr3 {f g : ℝ → ℝ × ℝ × ℝ} {d₁ d₂ : ℝ × ℝ × ℝ} {t : ℝ}
    (hf : HasDerivAt f d₁ t) (hfg : ∀ s, g s = f s) (hd : d₁ = d₂) :
    HasDerivAt g d₂ t :=
  (hf.congr_of_eventuallyEq (Eventually.of_forall hfg)).congr_deriv hd

/-- Partial derivatives of `q ↦ pontryagin2 ν (leftInvHam2 q p) u` with respect to `x, y, z`,
yielding `-∂h_u^ν / ∂q = (-c u₂ / 2, c u₁ / 2, 0)`. -/
theorem partial_pontryagin2_leftInvHam2 (ν : ℝ) (q p u : ℝ × ℝ × ℝ) :
    HasDerivAt (fun x ↦ pontryagin2 ν (leftInvHam2 (x, q.2.1, q.2.2) p) u)
      (p.2.2 * u.2.1 / 2) q.1 ∧
    HasDerivAt (fun y ↦ pontryagin2 ν (leftInvHam2 (q.1, y, q.2.2) p) u)
      (-p.2.2 * u.1 / 2) q.2.1 ∧
    HasDerivAt (fun z ↦ pontryagin2 ν (leftInvHam2 (q.1, q.2.1, z) p) u) 0 q.2.2 := by
  refine ⟨?_, ?_, ?_⟩
  · refine (((hasDerivAt_id q.1).const_mul (p.2.2 * u.2.1 / 2)).add_const
      (u.1 * (p.1 - p.2.2 * q.2.1 / 2) + u.2.1 * p.2.1 + u.2.2 * p.2.2 -
        ν * √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2)) |>.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    exact Eventually.of_forall fun x ↦ by dsimp; rw [pontryagin2_def, leftInvHam2_def]; ring
  · refine (((hasDerivAt_id q.2.1).const_mul (-p.2.2 * u.1 / 2)).add_const
      (u.1 * p.1 + u.2.1 * (p.2.1 + p.2.2 * q.1 / 2) + u.2.2 * p.2.2 -
        ν * √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2)) |>.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    exact Eventually.of_forall fun y ↦ by dsimp; rw [pontryagin2_def, leftInvHam2_def]; ring
  · exact (hasDerivAt_const q.2.2 (pontryagin2 ν (leftInvHam2 q p) u)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [pontryagin2_def, leftInvHam2_def])

/-- Along `q' = frameEquiv12 q u` and canonical adjoint ODE `a' = -c u₂ / 2`, `b' = c u₁ / 2`,
`c' = 0`, the left-invariant covector `h = leftInvHam2 q p` satisfies `h₁' = -h₃ u₂`,
`h₂' = h₃ u₁`, `h₃' = 0`. -/
theorem hasDerivAt_leftInvHam2_of_adjoint {q p u : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (hq : HasDerivAt q (frameEquiv12 (q t) (u t)) t)
    (hp : HasDerivAt p (-(p t).2.2 * (u t).2.1 / 2, (p t).2.2 * (u t).1 / 2, 0) t) :
    HasDerivAt (fun s ↦ leftInvHam2 (q s) (p s))
      (-(leftInvHam2 (q t) (p t)).2.2 * (u t).2.1,
        (leftInvHam2 (q t) (p t)).2.2 * (u t).1, 0) t := by
  obtain ⟨hqx, hqy, _⟩ := hasDerivAt_coord3 hq
  obtain ⟨hpa, hpb, hpc⟩ := hasDerivAt_coord3 hp
  rw [frameEquiv12_fst] at hqx; rw [frameEquiv12_snd_fst] at hqy
  exact hasDerivAt_congr3
    (hasDerivAt_prod3 (hpa.sub ((hpc.mul hqy).div_const 2))
      (hpb.add ((hpc.mul hqx).div_const 2)) hpc)
    (fun _ ↦ rfl) (by ext <;> dsimp <;> ring)

private lemma hasDerivAt_canonCovec2_of_adjoint {q h u : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (hq : HasDerivAt q (frameEquiv12 (q t) (u t)) t)
    (hh : HasDerivAt h (-(h t).2.2 * (u t).2.1, (h t).2.2 * (u t).1, 0) t) :
    HasDerivAt (fun s ↦ canonCovec2 (q s) (h s))
      (-(canonCovec2 (q t) (h t)).2.2 * (u t).2.1 / 2,
        (canonCovec2 (q t) (h t)).2.2 * (u t).1 / 2, 0) t := by
  obtain ⟨hqx, hqy, _⟩ := hasDerivAt_coord3 hq
  obtain ⟨hh1, hh2, hh3⟩ := hasDerivAt_coord3 hh
  rw [frameEquiv12_fst] at hqx; rw [frameEquiv12_snd_fst] at hqy
  exact hasDerivAt_congr3
    (hasDerivAt_prod3 (hh1.add ((hh3.mul hqy).div_const 2))
      (hh2.sub ((hh3.mul hqx).div_const 2)) hh3)
    (fun _ ↦ rfl) (by ext <;> dsimp [canonCovec2] <;> ring)

/-- Equivalence between the canonical adjoint ODE for `p` and the left-invariant adjoint ODE for
`h(s) = leftInvHam2 (q s) (p s)` along any trajectory satisfying `q' = frameEquiv12 q u`. -/
theorem hasDerivAt_leftInvHam2_iff_canonAdjoint2 {q p u : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (hq : HasDerivAt q (frameEquiv12 (q t) (u t)) t) :
    HasDerivAt (fun s ↦ leftInvHam2 (q s) (p s))
        (-(leftInvHam2 (q t) (p t)).2.2 * (u t).2.1,
          (leftInvHam2 (q t) (p t)).2.2 * (u t).1, 0) t ↔
      HasDerivAt p (-(p t).2.2 * (u t).2.1 / 2, (p t).2.2 * (u t).1 / 2, 0) t :=
  ⟨fun hh ↦ by simpa only [canonCovec2_leftInvHam2] using hasDerivAt_canonCovec2_of_adjoint hq hh,
    hasDerivAt_leftInvHam2_of_adjoint hq⟩

end PontryaginAndAdjoint

/-! ### 2. Abnormal Case of Pontryagin's Maximum Principle (`ν = 0`) -/

section AbnormalPMP

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
  by_contra hlt; push Not at hlt
  have hgt : b ^ 2 < a ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hb, abs_of_pos (hb.trans_lt hlt)])
  linarith

private lemma lt_of_sq_lt_sq_nonneg {a b : ℝ} (h : a ^ 2 < b ^ 2) (hb : 0 ≤ b) : a < b := by
  by_contra hle; push Not at hle
  have hge : b ^ 2 ≤ a ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg hb, abs_of_nonneg (hb.trans hle)])
  linarith

/-- Fundamental inequality `|u₂ h₂| + |u₃ h₃| ≤ |u₁ h₁|` for `u ∈ controlSet2` and covectors `h`
satisfying `h₂² + h₃² - h₁² ≤ 0`. -/
theorem abs_mul_add_abs_mul_le_second {h u : ℝ × ℝ × ℝ}
    (hu : u ∈ controlSet2) (hh : h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 ≤ 0) :
    |u.2.1 * h.2.1| + |u.2.2 * h.2.2| ≤ |u.1 * h.1| := by
  rcases mem_controlSet2_iff.mp hu with ⟨hu_quad, _⟩
  have hprod : (u.2.1 ^ 2 + u.2.2 ^ 2) * (h.2.1 ^ 2 + h.2.2 ^ 2) ≤ u.1 ^ 2 * h.1 ^ 2 :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hdiff : (u.2.1 ^ 2 + u.2.2 ^ 2) * (h.2.1 ^ 2 + h.2.2 ^ 2) -
      (|u.2.1 * h.2.1| + |u.2.2 * h.2.2|) ^ 2 = (|u.2.1| * |h.2.2| - |u.2.2| * |h.2.1|) ^ 2 := by
    rw [abs_mul, abs_mul, ← sq_abs u.2.1, ← sq_abs u.2.2, ← sq_abs h.2.1, ← sq_abs h.2.2]; ring
  refine le_of_sq_le_sq_nonneg ?_ (abs_nonneg _)
  rw [sq_abs, mul_pow]; linarith [sq_nonneg (|u.2.1| * |h.2.2| - |u.2.2| * |h.2.1|)]

/-- Exhaustive four-region partition of covector space `ℝ × ℝ × ℝ` matching Subsection 3.2. -/
theorem covector_quad_trichotomy2 (h : ℝ × ℝ × ℝ) :
    (h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 ≤ 0 ∧ 0 ≤ h.1) ∨
    (h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 < 0 ∧ h.1 < 0) ∨
    0 < h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 ∨
    (h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 = 0 ∧ h.1 < 0) := by
  rcases lt_trichotomy (h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2) 0 with hlt | heq | hgt
  · exact (le_or_gt 0 h.1).imp (fun hh1 ↦ ⟨hlt.le, hh1⟩) (fun hh1 ↦ Or.inl ⟨hlt, hh1⟩)
  · exact (le_or_gt 0 h.1).imp (fun hh1 ↦ ⟨heq.le, hh1⟩)
      (fun hh1 ↦ Or.inr (Or.inr ⟨heq, hh1⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Any control `u ∈ controlSet2` with `u₁ = 0` vanishes identically. -/
theorem eq_zero_of_mem_controlSet2_of_fst_eq_zero {u : ℝ × ℝ × ℝ}
    (hu : u ∈ controlSet2) (hu1 : u.1 = 0) : u = 0 := by
  rcases mem_controlSet2_iff.mp hu with ⟨hq, _⟩; rw [hu1] at hq
  have h2 : u.2.1 = 0 := by nlinarith [sq_nonneg u.2.1, sq_nonneg u.2.2]
  have h3 : u.2.2 = 0 := by nlinarith [sq_nonneg u.2.1, sq_nonneg u.2.2]
  exact Prod.ext hu1 (Prod.ext h2 h3)

private lemma not_bddAbove_image_of_ray {f : (ℝ × ℝ × ℝ) → ℝ} {u : ℝ → ℝ × ℝ × ℝ} {c k₀ : ℝ}
    (hu : ∀ k, k₀ ≤ k → u k ∈ controlSet2) (hc : 0 < c)
    (hval : ∀ k, k₀ ≤ k → c * k ≤ f (u k)) : ¬ BddAbove (f '' controlSet2) := by
  rintro ⟨M, hM⟩
  let k := max k₀ ((max M 0 + 1) / c)
  have hk₀ : k₀ ≤ k := le_max_left _ _
  have h1 : max M 0 + 1 ≤ c * k := by
    have := mul_le_mul_of_nonneg_left (le_max_right k₀ ((max M 0 + 1) / c)) hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  linarith [hM ⟨u k, hu k hk₀, rfl⟩, hval k hk₀, le_max_left M 0]

/-- Abnormal Case 1 (`h₂² + h₃² - h₁² ≤ 0` and `0 ≤ h₁`): either `0 < h₁` and `pontryagin2Abn h`
is unbounded above on `controlSet2`, or `h = (0, 0, 0)`. -/
theorem pontryagin2Abn_case1 {h : ℝ × ℝ × ℝ}
    (hh : h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 ≤ 0) (hh1 : 0 ≤ h.1) :
    (0 < h.1 ∧ ¬ BddAbove ((pontryagin2Abn h) '' controlSet2)) ∨ h = (0, 0, 0) := by
  rcases eq_or_lt_of_le hh1 with heq | hpos
  · have h0 : h.1 = 0 := heq.symm
    rw [h0] at hh
    have h2 : h.2.1 = 0 := by nlinarith [sq_nonneg h.2.1, sq_nonneg h.2.2]
    have h3 : h.2.2 = 0 := by nlinarith [sq_nonneg h.2.1, sq_nonneg h.2.2]
    exact Or.inr (Prod.ext h0 (Prod.ext h2 h3))
  · refine Or.inl ⟨hpos, not_bddAbove_image_of_ray (u := fun k ↦ (k, 0, 0)) (c := h.1) (k₀ := 0)
      (fun k hk ↦ by rw [mem_controlSet2_iff]; exact ⟨by nlinarith, hk⟩) hpos
      (fun k _ ↦ by rw [pontryagin2Abn_def]; linarith)⟩

/-- Abnormal Case 2 (`h₂² + h₃² - h₁² < 0` and `h₁ < 0`): `pontryagin2Abn h u < 0` for every
nonzero `u ∈ controlSet2`. -/
theorem pontryagin2Abn_neg_of_case2 {h u : ℝ × ℝ × ℝ}
    (hh : h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 < 0) (hh1 : h.1 < 0)
    (hu : u ∈ controlSet2) (hne : u ≠ 0) : pontryagin2Abn h u < 0 := by
  rcases mem_controlSet2_iff.mp hu with ⟨huq, hu1⟩
  have hu1_pos : 0 < u.1 := lt_of_le_of_ne hu1 fun h0 ↦
    hne (eq_zero_of_mem_controlSet2_of_fst_eq_zero hu h0.symm)
  have hcs : (u.2.1 * h.2.1 + u.2.2 * h.2.2) ^ 2 ≤
      (u.2.1 ^ 2 + u.2.2 ^ 2) * (h.2.1 ^ 2 + h.2.2 ^ 2) := by
    linarith [sq_nonneg (u.2.1 * h.2.2 - u.2.2 * h.2.1)]
  have hlt_sq : (u.2.1 * h.2.1 + u.2.2 * h.2.2) ^ 2 < (-u.1 * h.1) ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_right (show u.2.1 ^ 2 + u.2.2 ^ 2 ≤ u.1 ^ 2 by linarith)
      (by positivity : 0 ≤ h.2.1 ^ 2 + h.2.2 ^ 2)
    have h3 := mul_lt_mul_of_pos_left (show h.2.1 ^ 2 + h.2.2 ^ 2 < h.1 ^ 2 by linarith)
      (sq_pos_of_pos hu1_pos)
    linarith [show u.1 ^ 2 * h.1 ^ 2 = (-u.1 * h.1) ^ 2 by ring]
  have hlt := lt_of_sq_lt_sq_nonneg hlt_sq (by nlinarith)
  rw [pontryagin2Abn_def]; linarith

/-- Abnormal Case 2 (`h₂² + h₃² - h₁² < 0` and `h₁ < 0`): the maximum of `pontryagin2Abn h` on
`controlSet2` is `0`, attained uniquely at `u = 0`, and no maximum exists on `controlSet2 \ {0}`. -/
theorem isGreatest_pontryagin2Abn_case2 {h : ℝ × ℝ × ℝ}
    (hh : h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 < 0) (hh1 : h.1 < 0) :
    IsGreatest ((pontryagin2Abn h) '' controlSet2) 0 ∧
      (∀ u ∈ controlSet2, pontryagin2Abn h u = 0 ↔ u = 0) ∧
      ¬ ∃ m, IsGreatest ((pontryagin2Abn h) '' (controlSet2 \ {0})) m := by
  refine ⟨⟨⟨0, zero_mem_controlSet2, pontryagin2Abn_zero_right h⟩, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    by_cases h0 : u = 0
    · subst h0; simp
    · exact (pontryagin2Abn_neg_of_case2 hh hh1 hu h0).le
  · intro u hu; refine ⟨fun heq ↦ ?_, fun h0 ↦ by subst h0; simp⟩
    by_contra hne; exact (pontryagin2Abn_neg_of_case2 hh hh1 hu hne).ne heq
  · rintro ⟨m, ⟨u₀, ⟨hu₀, hne₀⟩, rfl⟩, hm⟩
    have hneg : pontryagin2Abn h u₀ < 0 := pontryagin2Abn_neg_of_case2 hh hh1 hu₀ hne₀
    let ε := pontryagin2Abn h u₀ / (2 * h.1)
    have hε_pos : 0 < ε := div_pos_of_neg_of_neg hneg (by linarith)
    have hmem : (ε, 0, 0) ∈ controlSet2 \ {0} :=
      ⟨by rw [mem_controlSet2_iff]; exact ⟨by nlinarith, hε_pos.le⟩,
        fun heq ↦ hε_pos.ne' (congrArg Prod.fst heq)⟩
    have hval : pontryagin2Abn h (ε, 0, 0) = pontryagin2Abn h u₀ / 2 := by
      rw [pontryagin2Abn_def]; dsimp [ε]
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hh1.ne]; ring
    linarith [hm ⟨(ε, 0, 0), hmem, rfl⟩]

/-- Abnormal Case 3 (`0 < h₂² + h₃² - h₁²`): along the null ray
`u(k) = (k √(h₂² + h₃²), k h₂, k h₃) ∈ controlSet2`, `pontryagin2Abn h (u k) → +∞` as `k → +∞`. -/
theorem tendsto_pontryagin2Abn_case3 {h : ℝ × ℝ × ℝ}
    (hh : 0 < h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2) :
    (∀ k : ℝ, 0 ≤ k →
        (k * √(h.2.1 ^ 2 + h.2.2 ^ 2), k * h.2.1, k * h.2.2) ∈ controlSet2) ∧
      Tendsto (fun k : ℝ ↦
        pontryagin2Abn h (k * √(h.2.1 ^ 2 + h.2.2 ^ 2), k * h.2.1, k * h.2.2)) atTop atTop := by
  let S := √(h.2.1 ^ 2 + h.2.2 ^ 2)
  have hS_sq : S ^ 2 = h.2.1 ^ 2 + h.2.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg h.1])
  have hsum_pos : 0 < S + h.1 := by
    have habs : |h.1| < S := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith [neg_le_abs h.1]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [mem_controlSet2_iff]
    exact ⟨by linear_combination k ^ 2 * hS_sq.symm, mul_nonneg hk hS_pos.le⟩
  · have hfun : (fun k : ℝ ↦ pontryagin2Abn h (k * S, k * h.2.1, k * h.2.2)) =
        fun k ↦ (S * (S + h.1)) * k := by
      funext k; rw [pontryagin2Abn_def]; linear_combination -k * hS_sq
    rw [hfun]; exact Tendsto.const_mul_atTop (mul_pos hS_pos hsum_pos) tendsto_id

private lemma not_bddAbove_of_tendsto_ray {f : (ℝ × ℝ × ℝ) → ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hmem : ∀ k : ℝ, 0 ≤ k → u k ∈ controlSet2)
    (htend : Tendsto (fun k : ℝ ↦ f (u k)) atTop atTop) : ¬ BddAbove (f '' controlSet2) := by
  rintro ⟨M, hM⟩
  rcases ((tendsto_atTop.mp htend (M + 1)).and (eventually_ge_atTop (0 : ℝ))).exists with
    ⟨k, hkM, hk0⟩
  linarith [hM ⟨u k, hmem k hk0, rfl⟩]

/-- Abnormal Case 3 (`0 < h₂² + h₃² - h₁²`): `pontryagin2Abn h` is unbounded above on
`controlSet2`. -/
theorem not_bddAbove_pontryagin2Abn_case3 {h : ℝ × ℝ × ℝ}
    (hh : 0 < h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2) :
    ¬ BddAbove ((pontryagin2Abn h) '' controlSet2) :=
  let ⟨hmem, htend⟩ := tendsto_pontryagin2Abn_case3 hh
  not_bddAbove_of_tendsto_ray hmem htend

/-- Abnormal Case 4 (`h₂² + h₃² - h₁² = 0` and `h₁ < 0`): the maximum of `pontryagin2Abn h` on
`controlSet2` is `0`. -/
theorem isGreatest_pontryagin2Abn_case4 {h : ℝ × ℝ × ℝ}
    (hh : h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 = 0) (hh1 : h.1 < 0) :
    IsGreatest ((pontryagin2Abn h) '' controlSet2) 0 := by
  refine ⟨⟨0, zero_mem_controlSet2, pontryagin2Abn_zero_right h⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have habs := abs_mul_add_abs_mul_le_second hu hh.le
  have habs1 : |u.1 * h.1| = -u.1 * h.1 := by
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (mem_controlSet2_iff.mp hu).2 hh1.le)]; ring
  rw [pontryagin2Abn_def]
  linarith [le_abs_self (u.2.1 * h.2.1), le_abs_self (u.2.2 * h.2.2)]

/-- Abnormal Case 4 (`h₂² + h₃² - h₁² = 0` and `h₁ < 0`): on `controlSet2`, `pontryagin2Abn h u = 0`
holds if and only if `u = (-k h₁, k h₂, k h₃)` for some `k ≥ 0`. -/
theorem pontryagin2Abn_eq_zero_iff_case4 {h u : ℝ × ℝ × ℝ}
    (hh : h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 = 0) (hh1 : h.1 < 0) (hu : u ∈ controlSet2) :
    pontryagin2Abn h u = 0 ↔ ∃ k ≥ 0, u = (-k * h.1, k * h.2.1, k * h.2.2) := by
  constructor
  · intro hp
    rcases mem_controlSet2_iff.mp hu with ⟨huq, hu1⟩
    let k := -u.1 / h.1
    have hk : 0 ≤ k := div_nonneg_of_nonpos (neg_nonpos.mpr hu1) hh1.le
    have hu1_eq : u.1 = -k * h.1 := by dsimp [k]; rw [neg_div, neg_neg, div_mul_cancel₀ _ hh1.ne]
    rw [pontryagin2Abn_def, hu1_eq] at hp
    rw [hu1_eq] at huq
    have hsq : (u.2.1 - k * h.2.1) ^ 2 + (u.2.2 - k * h.2.2) ^ 2 ≤ 0 := by
      have hid : (u.2.1 - k * h.2.1) ^ 2 + (u.2.2 - k * h.2.2) ^ 2 =
          (-(-k * h.1) ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) -
            2 * k * (-k * h.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2) +
            k ^ 2 * (h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2) := by ring
      rw [hid, hp, hh]; linarith
    have hu2 : u.2.1 = k * h.2.1 := by
      nlinarith [sq_nonneg (u.2.1 - k * h.2.1), sq_nonneg (u.2.2 - k * h.2.2)]
    have hu3 : u.2.2 = k * h.2.2 := by
      nlinarith [sq_nonneg (u.2.1 - k * h.2.1), sq_nonneg (u.2.2 - k * h.2.2)]
    exact ⟨k, hk, Prod.ext hu1_eq (Prod.ext hu2 hu3)⟩
  · rintro ⟨k, _, rfl⟩; rw [pontryagin2Abn_def]; linear_combination k * hh

/-- Abnormal Case 4 (`h₂² + h₃² - h₁² = 0` and `h₁ < 0`): `(√(h₂² + h₃²), h₂, h₃)` equals
`(-h₁, h₂, h₃)`, belongs to `controlSet2`, maximizes `pontryagin2Abn h` with value `0`, and is
lightlike (`lorentzQuad23 u = 0`). -/
theorem lightlike_control2_case4 {h : ℝ × ℝ × ℝ}
    (hh : h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 = 0) (hh1 : h.1 < 0) :
    (√(h.2.1 ^ 2 + h.2.2 ^ 2), h.2.1, h.2.2) = (-h.1, h.2.1, h.2.2) ∧
      (√(h.2.1 ^ 2 + h.2.2 ^ 2), h.2.1, h.2.2) ∈ controlSet2 ∧
      pontryagin2Abn h (√(h.2.1 ^ 2 + h.2.2 ^ 2), h.2.1, h.2.2) = 0 ∧
      lorentzQuad23 (√(h.2.1 ^ 2 + h.2.2 ^ 2), h.2.1, h.2.2) = 0 := by
  have hsqrt : √(h.2.1 ^ 2 + h.2.2 ^ 2) = -h.1 := by
    rw [show h.2.1 ^ 2 + h.2.2 ^ 2 = (-h.1) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
  exact ⟨by rw [hsqrt], by rw [mem_controlSet2_iff_sqrt],
    by rw [hsqrt, pontryagin2Abn_def]; linarith, by rw [lorentzQuad23_def, hsqrt]; linarith⟩

/-! #### Explicit Abnormal Extremal Family -/

/-- Left-invariant covector curve `abnCovec2 h₂₀ h₃ t` for the abnormal extremal family with initial
covector `(-√(h₂₀² + h₃²), h₂₀, h₃)`. -/
def abnCovec2 (h₂₀ h₃ t : ℝ) : ℝ × ℝ × ℝ :=
  let h₁₀ := -√(h₂₀ ^ 2 + h₃ ^ 2)
  if h₃ = 0 then (h₁₀, h₂₀, 0)
  else
    let C := Real.arsinh (h₂₀ / h₃)
    let τ := C + |h₃| * t
    (|h₃| * (Real.cosh C - Real.cosh τ) + h₁₀, h₃ * Real.sinh τ, h₃)
lemma abnCovec2_def (h₂₀ h₃ t : ℝ) :
    abnCovec2 h₂₀ h₃ t =
      let h₁₀ := -√(h₂₀ ^ 2 + h₃ ^ 2)
      if h₃ = 0 then (h₁₀, h₂₀, 0)
      else
        let C := Real.arsinh (h₂₀ / h₃)
        let τ := C + |h₃| * t
        (|h₃| * (Real.cosh C - Real.cosh τ) + h₁₀, h₃ * Real.sinh τ, h₃) := rfl
@[simp, grind =] lemma abnCovec2_of_eq_zero (h₂₀ t : ℝ) :
    abnCovec2 h₂₀ 0 t = (-√(h₂₀ ^ 2 + 0 ^ 2), h₂₀, 0) := by simp [abnCovec2_def]
lemma abnCovec2_of_ne_zero (h₂₀ : ℝ) {h₃ : ℝ} (hh₃ : h₃ ≠ 0) (t : ℝ) :
    abnCovec2 h₂₀ h₃ t =
      let h₁₀ := -√(h₂₀ ^ 2 + h₃ ^ 2)
      let C := Real.arsinh (h₂₀ / h₃)
      let τ := C + |h₃| * t
      (|h₃| * (Real.cosh C - Real.cosh τ) + h₁₀, h₃ * Real.sinh τ, h₃) := by
  simp [abnCovec2_def, hh₃]

/-- Abnormal control `abnControl2 h₂₀ h₃ t = (√(h₂² + h₃²), h₂, h₃)` along `abnCovec2`. -/
def abnControl2 (h₂₀ h₃ t : ℝ) : ℝ × ℝ × ℝ :=
  (√((abnCovec2 h₂₀ h₃ t).2.1 ^ 2 + (abnCovec2 h₂₀ h₃ t).2.2 ^ 2),
    (abnCovec2 h₂₀ h₃ t).2.1, (abnCovec2 h₂₀ h₃ t).2.2)
lemma abnControl2_def (h₂₀ h₃ t : ℝ) :
    abnControl2 h₂₀ h₃ t =
      (√((abnCovec2 h₂₀ h₃ t).2.1 ^ 2 + (abnCovec2 h₂₀ h₃ t).2.2 ^ 2),
        (abnCovec2 h₂₀ h₃ t).2.1, (abnCovec2 h₂₀ h₃ t).2.2) := rfl

/-- Explicit abnormal trajectory `abnTraj2 h₂₀ h₃ t` starting from `(0, 0, 0)` for both `h₃ = 0`
and `h₃ ≠ 0`. -/
def abnTraj2 (h₂₀ h₃ t : ℝ) : ℝ × ℝ × ℝ :=
  let h₁₀ := -√(h₂₀ ^ 2 + h₃ ^ 2)
  if h₃ = 0 then (-h₁₀ * t, h₂₀ * t, 0)
  else
    let C := Real.arsinh (h₂₀ / h₃)
    let τ := C + |h₃| * t
    (Real.sinh τ - Real.sinh C, Real.sign h₃ * (Real.cosh τ - Real.cosh C),
      (h₃ * t + Real.sinh (h₃ * t)) / 2)
lemma abnTraj2_def (h₂₀ h₃ t : ℝ) :
    abnTraj2 h₂₀ h₃ t =
      let h₁₀ := -√(h₂₀ ^ 2 + h₃ ^ 2)
      if h₃ = 0 then (-h₁₀ * t, h₂₀ * t, 0)
      else
        let C := Real.arsinh (h₂₀ / h₃)
        let τ := C + |h₃| * t
        (Real.sinh τ - Real.sinh C, Real.sign h₃ * (Real.cosh τ - Real.cosh C),
          (h₃ * t + Real.sinh (h₃ * t)) / 2) := rfl
@[simp, grind =] lemma abnTraj2_of_eq_zero (h₂₀ t : ℝ) :
    abnTraj2 h₂₀ 0 t = (-(-√(h₂₀ ^ 2 + 0 ^ 2)) * t, h₂₀ * t, 0) := by simp [abnTraj2_def]
lemma abnTraj2_of_ne_zero (h₂₀ : ℝ) {h₃ : ℝ} (hh₃ : h₃ ≠ 0) (t : ℝ) :
    abnTraj2 h₂₀ h₃ t =
      let C := Real.arsinh (h₂₀ / h₃)
      let τ := C + |h₃| * t
      (Real.sinh τ - Real.sinh C, Real.sign h₃ * (Real.cosh τ - Real.cosh C),
        (h₃ * t + Real.sinh (h₃ * t)) / 2) := by simp [abnTraj2_def, hh₃]

private lemma abs_mul_cosh_arsinh_div (h₂₀ : ℝ) {h₃ : ℝ} (hh₃ : h₃ ≠ 0) :
    |h₃| * Real.cosh (Real.arsinh (h₂₀ / h₃)) = √(h₂₀ ^ 2 + h₃ ^ 2) := by
  rw [Real.cosh_arsinh, ← Real.sqrt_sq (abs_nonneg h₃), ← Real.sqrt_mul (sq_nonneg |h₃|)]
  congr 1; rw [sq_abs, div_pow, mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hh₃), add_comm]

private lemma sign_mul_abs (x : ℝ) : Real.sign x * |x| = x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
  · simp
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring

private lemma abnCovec2_eq_cosh_of_ne_zero (h₂₀ : ℝ) {h₃ : ℝ} (hh₃ : h₃ ≠ 0) (t : ℝ) :
    let C := Real.arsinh (h₂₀ / h₃)
    let τ := C + |h₃| * t
    abnCovec2 h₂₀ h₃ t = (-|h₃| * Real.cosh τ, h₃ * Real.sinh τ, h₃) := by
  dsimp only; rw [abnCovec2_of_ne_zero h₂₀ hh₃ t]
  exact Prod.ext (by dsimp only; linarith [abs_mul_cosh_arsinh_div h₂₀ hh₃]) rfl

/-- Initial condition `abnTraj2 h₂₀ h₃ 0 = (0, 0, 0)` for all `h₂₀, h₃ : ℝ`. -/
@[simp, grind =] theorem abnTraj2_zero (h₂₀ h₃ : ℝ) : abnTraj2 h₂₀ h₃ 0 = (0, 0, 0) := by
  by_cases hh₃ : h₃ = 0
  · subst hh₃; simp
  · rw [abnTraj2_of_ne_zero h₂₀ hh₃ 0]; simp

/-- Initial condition `abnCovec2 h₂₀ h₃ 0 = (-√(h₂₀² + h₃²), h₂₀, h₃)` for all `h₂₀, h₃ : ℝ`. -/
@[simp, grind =] theorem abnCovec2_zero (h₂₀ h₃ : ℝ) :
    abnCovec2 h₂₀ h₃ 0 = (-√(h₂₀ ^ 2 + h₃ ^ 2), h₂₀, h₃) := by
  by_cases hh₃ : h₃ = 0
  · subst hh₃; simp
  · rw [abnCovec2_of_ne_zero h₂₀ hh₃ 0]; ext <;> simp [Real.sinh_arsinh, mul_div_cancel₀ _ hh₃]

/-- Along `abnCovec2`, `h₁(t) = -√(h₂(t)² + h₃(t)²)` holds for all `h₂₀, h₃, t : ℝ`. -/
theorem abnCovec2_fst_eq (h₂₀ h₃ t : ℝ) :
    (abnCovec2 h₂₀ h₃ t).1 = -√((abnCovec2 h₂₀ h₃ t).2.1 ^ 2 + (abnCovec2 h₂₀ h₃ t).2.2 ^ 2) := by
  by_cases hh₃ : h₃ = 0
  · subst hh₃; simp
  · rw [abnCovec2_eq_cosh_of_ne_zero h₂₀ hh₃ t]; dsimp only
    let τ := Real.arsinh (h₂₀ / h₃) + |h₃| * t
    have hsq : (h₃ * Real.sinh τ) ^ 2 + h₃ ^ 2 = (|h₃| * Real.cosh τ) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, Real.cosh_sq']; ring
    rw [hsq, Real.sqrt_sq (mul_nonneg (abs_nonneg h₃) (Real.cosh_pos τ).le)]; ring

/-- Along `abnCovec2`, `h₂(t)² + h₃(t)² - h₁(t)² = 0` holds for all `h₂₀, h₃, t : ℝ`. -/
theorem abnCovec2_quad_eq_zero (h₂₀ h₃ t : ℝ) :
    (abnCovec2 h₂₀ h₃ t).2.1 ^ 2 + (abnCovec2 h₂₀ h₃ t).2.2 ^ 2 -
      (abnCovec2 h₂₀ h₃ t).1 ^ 2 = 0 := by
  rw [abnCovec2_fst_eq, neg_sq, Real.sq_sqrt (by positivity), sub_self]

/-- Equivalence `abnControl2 h₂₀ h₃ t = (-h₁(t), h₂(t), h₃(t))` along `abnCovec2`. -/
theorem abnControl2_eq_neg_fst (h₂₀ h₃ t : ℝ) :
    abnControl2 h₂₀ h₃ t =
      (-(abnCovec2 h₂₀ h₃ t).1, (abnCovec2 h₂₀ h₃ t).2.1, (abnCovec2 h₂₀ h₃ t).2.2) := by
  rw [abnControl2_def, abnCovec2_fst_eq, neg_neg]

/-- `abnControl2 h₂₀ h₃ t` lies in `controlSet2` for all `h₂₀, h₃, t : ℝ`. -/
theorem abnControl2_mem_controlSet2 (h₂₀ h₃ t : ℝ) : abnControl2 h₂₀ h₃ t ∈ controlSet2 := by
  rw [abnControl2_def, mem_controlSet2_iff_sqrt]

/-- `abnControl2 h₂₀ h₃ t` is lightlike (`lorentzQuad23 (abnControl2 h₂₀ h₃ t) = 0`). -/
theorem lorentzQuad23_abnControl2 (h₂₀ h₃ t : ℝ) : lorentzQuad23 (abnControl2 h₂₀ h₃ t) = 0 := by
  rw [abnControl2_def, lorentzQuad23_def, Real.sq_sqrt (by positivity)]; ring

/-- `abnTraj2 h₂₀ h₃` satisfies the state ODE `q' = frameEquiv12 q (√(h₂² + h₃²), h₂, h₃)` for all
`h₂₀, h₃, t : ℝ`. -/
theorem hasDerivAt_abnTraj2 (h₂₀ h₃ t : ℝ) :
    HasDerivAt (abnTraj2 h₂₀ h₃)
      (frameEquiv12 (abnTraj2 h₂₀ h₃ t) (abnControl2 h₂₀ h₃ t)) t := by
  by_cases hh₃ : h₃ = 0
  · subst hh₃
    refine hasDerivAt_congr3 (hasDerivAt_prod3
      (((hasDerivAt_id t).const_mul √(h₂₀ ^ 2 + 0 ^ 2)).congr_deriv (mul_one _))
      (((hasDerivAt_id t).const_mul h₂₀).congr_deriv (mul_one _)) (hasDerivAt_const t (0 : ℝ)))
      (fun s ↦ by simp [abnTraj2_def]) ?_
    rw [frameEquiv12_def, abnTraj2_of_eq_zero, abnControl2_def, abnCovec2_of_eq_zero]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    dsimp; ring
  · let C := Real.arsinh (h₂₀ / h₃)
    let τ : ℝ → ℝ := fun s ↦ C + |h₃| * s
    have hτ : HasDerivAt τ |h₃| t :=
      (((hasDerivAt_id t).const_mul |h₃|).const_add C).congr_deriv (mul_one _)
    have hlin : HasDerivAt (fun s ↦ h₃ * s) h₃ t :=
      ((hasDerivAt_id t).const_mul h₃).congr_deriv (mul_one _)
    refine hasDerivAt_congr3 (hasDerivAt_prod3 ((hτ.sinh).sub_const (Real.sinh C))
      (((hτ.cosh).sub_const (Real.cosh C)).const_mul (Real.sign h₃))
      ((hlin.add hlin.sinh).div_const 2))
      (fun s ↦ by rw [abnTraj2_of_ne_zero h₂₀ hh₃ s]; rfl) ?_
    rw [abnTraj2_of_ne_zero h₂₀ hh₃ t, abnControl2_eq_neg_fst,
      abnCovec2_eq_cosh_of_ne_zero h₂₀ hh₃ t, frameEquiv12_def]
    have hsgn : Real.sign h₃ * |h₃| = h₃ := sign_mul_abs h₃
    have hsub : Real.cosh (τ t) * Real.cosh C - Real.sinh (τ t) * Real.sinh C =
        Real.cosh (h₃ * t) := by
      rw [← Real.cosh_sub, show τ t - C = |h₃| * t by dsimp [τ]; ring]
      rcases le_total 0 t with ht | ht
      · rw [show |h₃| * t = |h₃ * t| by rw [abs_mul, abs_of_nonneg ht], Real.cosh_abs]
      · rw [show |h₃| * t = -|h₃ * t| by rw [abs_mul, abs_of_nonpos ht]; ring,
          Real.cosh_neg, Real.cosh_abs]
    have hsq_id : Real.cosh (τ t) ^ 2 - Real.sinh (τ t) ^ 2 = 1 := by rw [Real.cosh_sq']; ring
    ext
    · dsimp [τ, C]; ring
    · dsimp [τ, C]; linear_combination Real.sinh (C + |h₃| * t) * hsgn
    · dsimp [τ, C] at hsub hsq_id ⊢
      linear_combination (-(h₃ / 2)) * hsub + (h₃ / 2) * hsq_id +
        (1 / 2) * (Real.cosh (C + |h₃| * t) - Real.cosh C) * Real.cosh (C + |h₃| * t) * hsgn

/-- `abnCovec2 h₂₀ h₃` satisfies the left-invariant adjoint ODE
`h₁' = -h₃ h₂`, `h₂' = -h₃ h₁`, `h₃' = 0` for all `h₂₀, h₃, t : ℝ`. -/
theorem hasDerivAt_abnCovec2 (h₂₀ h₃ t : ℝ) :
    HasDerivAt (abnCovec2 h₂₀ h₃)
      (-(abnCovec2 h₂₀ h₃ t).2.2 * (abnCovec2 h₂₀ h₃ t).2.1,
        -(abnCovec2 h₂₀ h₃ t).2.2 * (abnCovec2 h₂₀ h₃ t).1, 0) t := by
  by_cases hh₃ : h₃ = 0
  · subst hh₃
    exact hasDerivAt_congr3 (hasDerivAt_const t (-√(h₂₀ ^ 2 + 0 ^ 2), h₂₀, (0 : ℝ)))
      (fun s ↦ by simp [abnCovec2_def]) (by rw [abnCovec2_of_eq_zero]; ext <;> simp)
  · let C := Real.arsinh (h₂₀ / h₃)
    let τ : ℝ → ℝ := fun s ↦ C + |h₃| * s
    have hτ : HasDerivAt τ |h₃| t :=
      (((hasDerivAt_id t).const_mul |h₃|).const_add C).congr_deriv (mul_one _)
    refine hasDerivAt_congr3 (hasDerivAt_prod3 ((hτ.cosh).const_mul (-|h₃|))
      ((hτ.sinh).const_mul h₃) (hasDerivAt_const t h₃))
      (fun s ↦ abnCovec2_eq_cosh_of_ne_zero h₂₀ hh₃ s) ?_
    rw [abnCovec2_eq_cosh_of_ne_zero h₂₀ hh₃ t]
    have hsq : |h₃| * |h₃| = h₃ * h₃ := by rw [← sq, sq_abs, sq]
    ext
    · dsimp [τ, C]; linear_combination -Real.sinh (C + |h₃| * t) * hsq
    · dsimp [τ, C]; ring
    · rfl

/-- Canonical adjoint ODE lift for `abnTraj2` and `abnCovec2`. -/
theorem exists_canonAdjoint2_abnTraj2 (h₂₀ h₃ : ℝ) :
    ∃ p : ℝ → ℝ × ℝ × ℝ, (∀ t, leftInvHam2 (abnTraj2 h₂₀ h₃ t) (p t) = abnCovec2 h₂₀ h₃ t) ∧
      ∀ t, HasDerivAt p (-(p t).2.2 * (abnControl2 h₂₀ h₃ t).2.1 / 2,
        (p t).2.2 * (abnControl2 h₂₀ h₃ t).1 / 2, 0) t := by
  refine ⟨fun t ↦ canonCovec2 (abnTraj2 h₂₀ h₃ t) (abnCovec2 h₂₀ h₃ t),
    fun t ↦ leftInvHam2_canonCovec2 _ _, fun t ↦ ?_⟩
  refine hasDerivAt_canonCovec2_of_adjoint (hasDerivAt_abnTraj2 h₂₀ h₃ t) ?_
  rw [abnControl2_eq_neg_fst]
  exact (hasDerivAt_abnCovec2 h₂₀ h₃ t).congr_deriv (by ext <;> dsimp; ring)

/-- Canonical covector curve along `abnTraj2 h₂₀ h₃`. -/
@[no_expose] def abnCanonCovec2 (h₂₀ h₃ t : ℝ) : ℝ × ℝ × ℝ :=
  canonCovec2 (abnTraj2 h₂₀ h₃ t) (abnCovec2 h₂₀ h₃ t)
/-- Recover `abnCovec2 h₂₀ h₃ t` from `abnCanonCovec2 h₂₀ h₃ t` via `leftInvHam2`. -/
@[simp, grind =] theorem leftInvHam2_abnCanonCovec2 (h₂₀ h₃ t : ℝ) :
    leftInvHam2 (abnTraj2 h₂₀ h₃ t) (abnCanonCovec2 h₂₀ h₃ t) = abnCovec2 h₂₀ h₃ t :=
  leftInvHam2_canonCovec2 _ _
/-- `abnCanonCovec2 h₂₀ h₃` satisfies the canonical adjoint ODE along `abnTraj2 h₂₀ h₃`. -/
theorem hasDerivAt_abnCanonCovec2 (h₂₀ h₃ t : ℝ) :
    HasDerivAt (abnCanonCovec2 h₂₀ h₃)
      (-(abnCanonCovec2 h₂₀ h₃ t).2.2 * (abnControl2 h₂₀ h₃ t).2.1 / 2,
        (abnCanonCovec2 h₂₀ h₃ t).2.2 * (abnControl2 h₂₀ h₃ t).1 / 2, 0) t := by
  refine hasDerivAt_canonCovec2_of_adjoint (hasDerivAt_abnTraj2 h₂₀ h₃ t) ?_
  rw [abnControl2_eq_neg_fst]
  exact (hasDerivAt_abnCovec2 h₂₀ h₃ t).congr_deriv (by ext <;> dsimp; ring)

private lemma continuous_abnControl2 (h₂₀ h₃ : ℝ) : Continuous (abnControl2 h₂₀ h₃) := by
  have hc : Continuous (abnCovec2 h₂₀ h₃) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_abnCovec2 h₂₀ h₃ t).continuousAt
  rw [show abnControl2 h₂₀ h₃ = fun t ↦
    (-(abnCovec2 h₂₀ h₃ t).1, (abnCovec2 h₂₀ h₃ t).2.1, (abnCovec2 h₂₀ h₃ t).2.2) from
      funext (abnControl2_eq_neg_fst h₂₀ h₃)]
  exact hc.fst.neg.prodMk (hc.snd.fst.prodMk hc.snd.snd)

/-- For all `h₂₀, h₃ : ℝ` and `0 ≤ t₁`, `abnTraj2 h₂₀ h₃` is an admissible trajectory from
`(0, 0, 0)` to `abnTraj2 h₂₀ h₃ t₁` on `[0, t₁]`. -/
theorem isAdmissible2_abnTraj2 (h₂₀ h₃ : ℝ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    IsAdmissible2 (abnTraj2 h₂₀ h₃) (0, 0, 0) (abnTraj2 h₂₀ h₃ t₁) t₁ :=
  (isAdmissibleTraj_of_hasDerivAt continuous_frameEquiv12 ht₁ (abnTraj2_zero h₂₀ h₃) rfl
    (continuous_abnControl2 h₂₀ h₃).continuousOn (fun t _ ↦ abnControl2_mem_controlSet2 h₂₀ h₃ t)
    (fun t _ ↦ hasDerivAt_abnTraj2 h₂₀ h₃ t)).1

private lemma lorentzMetric2_of_hasDerivAt {γ : ℝ → ℝ × ℝ × ℝ} {u : ℝ × ℝ × ℝ} {t : ℝ}
    (hd : HasDerivAt γ (frameEquiv12 (γ t) u) t) :
    lorentzMetric2 (γ t) (deriv γ t) (deriv γ t) = lorentzQuad23 u := by
  have hcongr : ∀ v₁ v₂ : ℝ × ℝ × ℝ, v₁ = v₂ →
      lorentzMetric2 (γ t) v₁ v₁ = lorentzMetric2 (γ t) v₂ v₂ := by rintro _ _ rfl; rfl
  have hm := lorentzMetric2_apply (γ t) (frameEquiv12 (γ t) u) (frameEquiv12 (γ t) u)
  refine (hcongr _ _ hd.deriv).trans (hm.trans ?_)
  rw [LinearEquiv.symm_apply_apply, lorentzBilin23_self]

/-- `abnTraj2 h₂₀ h₃` has lightlike velocity everywhere (`lorentzMetric2(q', q') = 0`). -/
theorem lorentzMetric2_deriv_abnTraj2 (h₂₀ h₃ t : ℝ) :
    lorentzMetric2 (abnTraj2 h₂₀ h₃ t) (deriv (abnTraj2 h₂₀ h₃) t)
      (deriv (abnTraj2 h₂₀ h₃) t) = 0 :=
  (lorentzMetric2_of_hasDerivAt (hasDerivAt_abnTraj2 h₂₀ h₃ t)).trans
    (lorentzQuad23_abnControl2 h₂₀ h₃ t)

/-- Every abnormal extremal `abnTraj2 h₂₀ h₃` has zero Lorentzian length on `[0, t₁]` (`0 ≤ t₁`). -/
theorem lorentzianLength2_abnTraj2 (h₂₀ h₃ : ℝ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    lorentzianLength2 (abnTraj2 h₂₀ h₃) t₁ = 0 :=
  lorentzianLength_eq_zero_of_lightlike lorentzMetric2 ht₁
    (Eventually.of_forall fun t ↦ lorentzMetric2_deriv_abnTraj2 h₂₀ h₃ t)

/-- Whenever `(h₂₀, h₃) ≠ (0, 0)`, `(abnCovec2 h₂₀ h₃ t).1 < 0` holds for all `t : ℝ`. -/
theorem abnCovec2_fst_neg {h₂₀ h₃ : ℝ} (hne : (h₂₀, h₃) ≠ (0, 0)) (t : ℝ) :
    (abnCovec2 h₂₀ h₃ t).1 < 0 := by
  by_cases hh₃ : h₃ = 0
  · subst hh₃
    have hh₂ : h₂₀ ≠ 0 := fun h0 ↦ hne (Prod.ext h0 rfl)
    simp only [abnCovec2_of_eq_zero, neg_lt_zero]
    exact Real.sqrt_pos.mpr (by positivity)
  · rw [abnCovec2_eq_cosh_of_ne_zero h₂₀ hh₃ t]; dsimp only
    linarith [mul_pos (abs_pos.mpr hh₃) (Real.cosh_pos (Real.arsinh (h₂₀ / h₃) + |h₃| * t))]

/-- Nontriviality of `abnCovec2`: `abnCovec2 h₂₀ h₃ t ≠ 0` whenever `(h₂₀, h₃) ≠ (0, 0)`. -/
theorem abnCovec2_ne_zero {h₂₀ h₃ : ℝ} (hne : (h₂₀, h₃) ≠ (0, 0)) (t : ℝ) :
    abnCovec2 h₂₀ h₃ t ≠ 0 := fun h0 ↦ by
  have hlt := abnCovec2_fst_neg hne t; rw [h0] at hlt; exact lt_irrefl (0 : ℝ) hlt

/-- Along `abnCovec2`, `pontryagin2Abn` evaluates to `0` at `abnControl2` and achieves its global
maximum over `controlSet2`. -/
theorem isGreatest_pontryagin2Abn_abnCovec2 (h₂₀ h₃ t : ℝ) :
    IsGreatest ((pontryagin2Abn (abnCovec2 h₂₀ h₃ t)) '' controlSet2)
      (pontryagin2Abn (abnCovec2 h₂₀ h₃ t) (abnControl2 h₂₀ h₃ t)) := by
  have hval : pontryagin2Abn (abnCovec2 h₂₀ h₃ t) (abnControl2 h₂₀ h₃ t) = 0 := by
    rw [abnControl2_eq_neg_fst, pontryagin2Abn_def]
    linear_combination abnCovec2_quad_eq_zero h₂₀ h₃ t
  rw [hval]
  by_cases hne : (h₂₀, h₃) = (0, 0)
  · rcases Prod.mk.inj hne with ⟨rfl, rfl⟩
    rw [show abnCovec2 0 0 t = 0 by ext <;> simp]
    exact ⟨⟨0, zero_mem_controlSet2, by simp⟩, by rintro _ ⟨u, _, rfl⟩; simp⟩
  · exact isGreatest_pontryagin2Abn_case4 (abnCovec2_quad_eq_zero h₂₀ h₃ t)
      (abnCovec2_fst_neg hne t)

/-- Full abnormal PMP condition for `(h₂₀, h₃) ≠ (0, 0)`: `abnCovec2 h₂₀ h₃ t ≠ 0` and
`abnControl2 h₂₀ h₃ t` maximizes `pontryagin2Abn (abnCovec2 h₂₀ h₃ t)` on `controlSet2`. -/
theorem abnTraj2_pmp_extremal {h₂₀ h₃ : ℝ} (hne : (h₂₀, h₃) ≠ (0, 0)) (t : ℝ) :
    abnCovec2 h₂₀ h₃ t ≠ 0 ∧
      IsGreatest ((pontryagin2Abn (abnCovec2 h₂₀ h₃ t)) '' controlSet2)
        (pontryagin2Abn (abnCovec2 h₂₀ h₃ t) (abnControl2 h₂₀ h₃ t)) :=
  ⟨abnCovec2_ne_zero hne t, isGreatest_pontryagin2Abn_abnCovec2 h₂₀ h₃ t⟩

end AbnormalPMP

/-! ### 3. Normal Case of Pontryagin's Maximum Principle (`ν = -1`) -/

section NormalPMP

/-- Normal Case 1 ray (`h₂² + h₃² - h₁² ≤ 0` and `0 < h₁`): `u(k) = k h` lies in `controlSet2` for
`0 ≤ k` and drives `pontryagin2Norm h` to `+∞` as `k → +∞`. -/
theorem tendsto_pontryagin2Norm_ray_case1 {h : ℝ × ℝ × ℝ}
    (hh : h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 ≤ 0) (hh1 : 0 < h.1) :
    (∀ k : ℝ, 0 ≤ k → (k * h.1, k * h.2.1, k * h.2.2) ∈ controlSet2) ∧
      Tendsto (fun k : ℝ ↦ pontryagin2Norm h (k * h.1, k * h.2.1, k * h.2.2)) atTop atTop := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [mem_controlSet2_iff]
    exact ⟨by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) hh], mul_nonneg hk hh1.le⟩
  · refine tendsto_atTop_mono' atTop (f₁ := fun k : ℝ ↦ h.1 ^ 2 * k) ?_
      (Tendsto.const_mul_atTop (sq_pos_of_pos hh1) tendsto_id)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with k hk
    rw [pontryagin2Norm_eq]
    nlinarith [Real.sqrt_nonneg ((k * h.1) ^ 2 - (k * h.2.1) ^ 2 - (k * h.2.2) ^ 2),
      mul_nonneg hk (sq_nonneg h.2.1), mul_nonneg hk (sq_nonneg h.2.2)]

/-- Normal Region 1 (`0 ≤ h₁`, in particular when `h₂² + h₃² - h₁² ≤ 0` and `0 ≤ h₁`):
`pontryagin2Norm h` is unbounded above on `controlSet2`. -/
theorem not_bddAbove_pontryagin2Norm_of_fst_nonneg {h : ℝ × ℝ × ℝ} (hh1 : 0 ≤ h.1) :
    ¬ BddAbove ((pontryagin2Norm h) '' controlSet2) := by
  refine not_bddAbove_image_of_ray (u := fun k ↦ (k, 0, 0)) (c := h.1 + 1) (k₀ := 0)
    (fun k hk ↦ by rw [mem_controlSet2_iff]; exact ⟨by nlinarith, hk⟩) (by linarith) fun k hk ↦ ?_
  rw [pontryagin2Norm_eq, show k ^ 2 - (0 : ℝ) ^ 2 - 0 ^ 2 = k ^ 2 by ring, Real.sqrt_sq hk]
  linarith

/-- Normal Region 2 (`0 < h₂² + h₃² - h₁²`): `pontryagin2Norm h` is unbounded above on
`controlSet2`. -/
theorem not_bddAbove_pontryagin2Norm_case2 {h : ℝ × ℝ × ℝ}
    (hh : 0 < h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2) :
    ¬ BddAbove ((pontryagin2Norm h) '' controlSet2) := by
  obtain ⟨hmem, htend⟩ := tendsto_pontryagin2Abn_case3 hh
  refine not_bddAbove_of_tendsto_ray hmem (htend.congr fun k ↦ ?_)
  rw [pontryagin2Norm_eq, pontryagin2Abn_def, show (k * √(h.2.1 ^ 2 + h.2.2 ^ 2)) ^ 2 -
    (k * h.2.1) ^ 2 - (k * h.2.2) ^ 2 = 0 by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring,
    Real.sqrt_zero, add_zero]

/-- Normal Region 3 (`h₂² + h₃² - h₁² = 0` and `h₁ < 0`): `pontryagin2Norm h` is unbounded above on
`controlSet2`. -/
theorem not_bddAbove_pontryagin2Norm_case3 {h : ℝ × ℝ × ℝ}
    (hh : h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 = 0) (hh1 : h.1 < 0) :
    ¬ BddAbove ((pontryagin2Norm h) '' controlSet2) := by
  let R := -h.1
  have hR : 0 < R := neg_pos.mpr hh1
  let u : ℝ → ℝ × ℝ × ℝ := fun k ↦ (k * √(k ^ 2 * R ^ 2 + 1), k ^ 2 * h.2.1, k ^ 2 * h.2.2)
  have hu_quad : ∀ k : ℝ, (u k).1 ^ 2 - (u k).2.1 ^ 2 - (u k).2.2 ^ 2 = k ^ 2 := fun k ↦ by
    dsimp [u, R]; rw [mul_pow, Real.sq_sqrt (by positivity)]; linear_combination -(k ^ 4) * hh
  rintro ⟨M, hM⟩
  let k := max M 0 + 2
  have hk_pos : 0 < k := by positivity
  have hne : k * R ≠ 0 := mul_ne_zero hk_pos.ne' hR.ne'
  have hu_mem : u k ∈ controlSet2 := by
    rw [mem_controlSet2_iff]
    exact ⟨by linarith [hu_quad k, sq_nonneg k], mul_nonneg hk_pos.le (Real.sqrt_nonneg _)⟩
  have hinv : (k * R) * (1 / (2 * (k * R))) = 1 / 2 := by
    rw [mul_one_div, mul_comm 2 (k * R), div_mul_eq_div_div, div_self hne]
  have hsqrt_le : √(k ^ 2 * R ^ 2 + 1) ≤ k * R + 1 / (2 * (k * R)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hexp : (k * R + 1 / (2 * (k * R))) ^ 2 =
        k ^ 2 * R ^ 2 + 1 + (1 / (2 * (k * R))) ^ 2 := by linear_combination 2 * hinv
    linarith [sq_nonneg (1 / (2 * (k * R)))]
  have hmul_le : k * R * √(k ^ 2 * R ^ 2 + 1) ≤ k ^ 2 * R ^ 2 + 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsqrt_le (mul_pos hk_pos hR).le
    have h2 : k * R * (k * R + 1 / (2 * (k * R))) = k ^ 2 * R ^ 2 + 1 / 2 := by
      linear_combination hinv
    linarith
  have hval : k - 1 / 2 ≤ pontryagin2Norm h (u k) := by
    rw [pontryagin2Norm_eq, hu_quad k, Real.sqrt_sq hk_pos.le]; dsimp [u]
    have hR2 : k ^ 2 * h.2.1 * h.2.1 + k ^ 2 * h.2.2 * h.2.2 = k ^ 2 * R ^ 2 := by
      dsimp [R]; linear_combination k ^ 2 * hh
    have h1 : k * √(k ^ 2 * R ^ 2 + 1) * h.1 = -(k * R * √(k ^ 2 * R ^ 2 + 1)) := by dsimp [R]; ring
    linarith
  linarith [hM ⟨u k, hu_mem, rfl⟩, show M + 2 ≤ k by dsimp [k]; linarith [le_max_left M 0]]

private lemma normal_region4_upper_bound {h u : ℝ × ℝ × ℝ}
    (hh : h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 < 0) (hh1 : h.1 < 0) (hu : u ∈ controlSet2) :
    u.2.1 * h.2.1 + u.2.2 * h.2.2 ≤ √(u.2.1 ^ 2 + u.2.2 ^ 2) * √(h.2.1 ^ 2 + h.2.2 ^ 2) ∧
      √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2) * √(h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2) +
          √(u.2.1 ^ 2 + u.2.2 ^ 2) * √(h.2.1 ^ 2 + h.2.2 ^ 2) ≤ -u.1 * h.1 ∧
      pontryagin2Norm h u ≤
        √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2) * (1 - √(h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2)) := by
  rcases mem_controlSet2_iff.mp hu with ⟨huq, hu1⟩
  let ρ := √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2)
  let R := √(h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2)
  let a := √(u.2.1 ^ 2 + u.2.2 ^ 2)
  let b := √(h.2.1 ^ 2 + h.2.2 ^ 2)
  have hρ_sq : ρ ^ 2 = u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2 := Real.sq_sqrt (by linarith)
  have hR_sq : R ^ 2 = h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2 := Real.sq_sqrt (by linarith)
  have ha_sq : a ^ 2 = u.2.1 ^ 2 + u.2.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = h.2.1 ^ 2 + h.2.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hcs1 : u.2.1 * h.2.1 + u.2.2 * h.2.2 ≤ a * b := by
    refine le_of_sq_le_sq_nonneg ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hid : (a * b) ^ 2 - (u.2.1 * h.2.1 + u.2.2 * h.2.2) ^ 2 =
        (u.2.1 * h.2.2 - u.2.2 * h.2.1) ^ 2 := by rw [mul_pow, ha_sq, hb_sq]; ring
    linarith [sq_nonneg (u.2.1 * h.2.2 - u.2.2 * h.2.1)]
  have hcs2 : ρ * R + a * b ≤ -u.1 * h.1 := by
    refine le_of_sq_le_sq_nonneg ?_ (by nlinarith)
    have hu1_sq : u.1 ^ 2 = ρ ^ 2 + a ^ 2 := by linarith
    have hh1_sq : h.1 ^ 2 = R ^ 2 + b ^ 2 := by linarith
    have hid : (-u.1 * h.1) ^ 2 - (ρ * R + a * b) ^ 2 = (ρ * b - a * R) ^ 2 := by
      calc (-u.1 * h.1) ^ 2 - (ρ * R + a * b) ^ 2
          = u.1 ^ 2 * h.1 ^ 2 - (ρ * R + a * b) ^ 2 := by ring
        _ = (ρ ^ 2 + a ^ 2) * (R ^ 2 + b ^ 2) - (ρ * R + a * b) ^ 2 := by rw [hu1_sq, hh1_sq]
        _ = (ρ * b - a * R) ^ 2 := by ring
    linarith [sq_nonneg (ρ * b - a * R)]
  refine ⟨hcs1, hcs2, ?_⟩
  rw [pontryagin2Norm_eq]
  change u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 + ρ ≤ ρ * (1 - R)
  linarith

/-- Normal Region 4a (`h₂² + h₃² - h₁² < 0`, `h₁ < 0`, `√(h₁² - h₂² - h₃²) < 1`):
`pontryagin2Norm h` is unbounded above on `controlSet2`. -/
theorem not_bddAbove_pontryagin2Norm_case4_lt_one {h : ℝ × ℝ × ℝ}
    (hh : h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 < 0) (hh1 : h.1 < 0)
    (hR : √(h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2) < 1) :
    ¬ BddAbove ((pontryagin2Norm h) '' controlSet2) := by
  let R := √(h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hR_sq : R ^ 2 = h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2 := Real.sq_sqrt (by linarith)
  refine not_bddAbove_image_of_ray (u := fun k ↦ (-k * h.1, k * h.2.1, k * h.2.2))
    (c := R * (1 - R)) (k₀ := 0) (fun k hk ↦ ?_) (mul_pos hR_pos (by linarith)) fun k hk ↦ ?_
  · rw [mem_controlSet2_iff]
    exact ⟨by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) hh.le], by nlinarith⟩
  · rw [pontryagin2Norm_eq, show (-k * h.1) ^ 2 - (k * h.2.1) ^ 2 - (k * h.2.2) ^ 2 =
      (k * R) ^ 2 by linear_combination -(k ^ 2) * hR_sq, Real.sqrt_sq (mul_nonneg hk hR_pos.le)]
    have hkR : k * R ^ 2 = k * h.1 ^ 2 - k * h.2.1 ^ 2 - k * h.2.2 ^ 2 := by rw [hR_sq]; ring
    linarith

/-- Normal Region 4b (`h₁ < 0` and `1 < √(h₁² - h₂² - h₃²)`): `pontryagin2Norm h` has maximum `0`
on `controlSet2`, attained uniquely at `u = 0`. -/
theorem isGreatest_pontryagin2Norm_case4_gt_one {h : ℝ × ℝ × ℝ}
    (hh1 : h.1 < 0) (hR : 1 < √(h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2)) :
    IsGreatest ((pontryagin2Norm h) '' controlSet2) 0 ∧
      ∀ u ∈ controlSet2, pontryagin2Norm h u = 0 ↔ u = 0 := by
  have hh : h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 < 0 := by
    linarith [Real.sqrt_pos.mp (lt_trans zero_lt_one hR)]
  refine ⟨⟨⟨0, zero_mem_controlSet2, pontryagin2Norm_zero_right h⟩, ?_⟩, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨_, _, hub⟩ := normal_region4_upper_bound hh hh1 hu
    nlinarith [Real.sqrt_nonneg (u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2)]
  · intro u hu; refine ⟨fun heq ↦ ?_, fun h0 ↦ by subst h0; simp⟩
    obtain ⟨_, _, hub⟩ := normal_region4_upper_bound hh hh1 hu
    have hρ_zero : √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2) = 0 := by
      nlinarith [Real.sqrt_nonneg (u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2)]
    rw [pontryagin2Norm_eq, hρ_zero, add_zero, ← pontryagin2Abn_def] at heq
    by_contra hne; exact (pontryagin2Abn_neg_of_case2 hh hh1 hu hne).ne heq

/-- Equivalence between `√(h₁² - h₂² - h₃²) = 1`, `h₁² - h₂² - h₃² = 1`, and
`lorentzQuad23 h = -1`. -/
theorem sqrt_quad_eq_one_iff2 (h : ℝ × ℝ × ℝ) :
    (√(h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2) = 1 ↔ h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2 = 1) ∧
      (h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2 = 1 ↔ lorentzQuad23 h = -1) := by
  refine ⟨⟨fun hs ↦ ?_, fun hq ↦ by rw [hq, Real.sqrt_one]⟩,
    by rw [lorentzQuad23_def]; constructor <;> intro hq <;> linarith⟩
  have hnn : 0 ≤ h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2 := by
    by_contra hneg; push Not at hneg
    rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at hs; norm_num at hs
  have hsq := congrArg (· ^ 2) hs; rwa [Real.sq_sqrt hnn, one_pow] at hsq

/-- Normal Region 4c (`h₁ < 0` and `h₁² - h₂² - h₃² = 1`): `pontryagin2Norm h` has maximum `0` on
`controlSet2`. -/
theorem isGreatest_pontryagin2Norm_case4_eq_one {h : ℝ × ℝ × ℝ}
    (hh1 : h.1 < 0) (hR : h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2 = 1) :
    IsGreatest ((pontryagin2Norm h) '' controlSet2) 0 := by
  refine ⟨⟨0, zero_mem_controlSet2, pontryagin2Norm_zero_right h⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨_, _, hub⟩ := normal_region4_upper_bound (by linarith) hh1 hu
  rwa [hR, Real.sqrt_one, sub_self, mul_zero] at hub

/-- Normal Region 4c (`h₁ < 0` and `h₁² - h₂² - h₃² = 1`): on `controlSet2`,
`pontryagin2Norm h u = 0` holds if and only if `u = (-ρ h₁, ρ h₂, ρ h₃)` for some `ρ ≥ 0`. -/
theorem pontryagin2Norm_eq_zero_iff_case4_eq_one {h u : ℝ × ℝ × ℝ}
    (hh1 : h.1 < 0) (hR : h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2 = 1) (hu : u ∈ controlSet2) :
    pontryagin2Norm h u = 0 ↔ ∃ ρ ≥ 0, u = (-ρ * h.1, ρ * h.2.1, ρ * h.2.2) := by
  constructor
  · intro hp
    rcases mem_controlSet2_iff.mp hu with ⟨huq, hu1⟩
    obtain ⟨hcs1, hcs2, _⟩ := normal_region4_upper_bound (by linarith) hh1 hu
    rw [hR, Real.sqrt_one, mul_one] at hcs2
    let ρ := √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2)
    let a := √(u.2.1 ^ 2 + u.2.2 ^ 2)
    let b := √(h.2.1 ^ 2 + h.2.2 ^ 2)
    have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
    have hρ_sq : ρ ^ 2 = u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2 := Real.sq_sqrt (by linarith)
    have ha_sq : a ^ 2 = u.2.1 ^ 2 + u.2.2 ^ 2 := Real.sq_sqrt (by positivity)
    have hb_sq : b ^ 2 = h.2.1 ^ 2 + h.2.2 ^ 2 := Real.sq_sqrt (by positivity)
    rw [pontryagin2Norm_eq] at hp
    change u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 + ρ = 0 at hp
    have heq_cs2 : ρ + a * b = -u.1 * h.1 := by linarith
    have hu1_sq : u.1 ^ 2 = ρ ^ 2 + a ^ 2 := by linarith
    have hh1_sq : h.1 ^ 2 = 1 + b ^ 2 := by linarith
    have hab_eq : (ρ * b - a) ^ 2 = 0 := by
      have hid : (-u.1 * h.1) ^ 2 - (ρ + a * b) ^ 2 = (ρ * b - a) ^ 2 := by
        calc (-u.1 * h.1) ^ 2 - (ρ + a * b) ^ 2
            = u.1 ^ 2 * h.1 ^ 2 - (ρ + a * b) ^ 2 := by ring
          _ = (ρ ^ 2 + a ^ 2) * (1 + b ^ 2) - (ρ + a * b) ^ 2 := by rw [hu1_sq, hh1_sq]
          _ = (ρ * b - a) ^ 2 := by ring
      rw [← hid, heq_cs2, sub_self]
    have ha_eq : a = ρ * b := by linarith [sq_eq_zero_iff.mp hab_eq]
    have hu1_sq_eq : u.1 ^ 2 = (-ρ * h.1) ^ 2 := by
      rw [hu1_sq, ha_eq]
      calc ρ ^ 2 + (ρ * b) ^ 2 = ρ ^ 2 * (1 + b ^ 2) := by ring
        _ = ρ ^ 2 * h.1 ^ 2 := by rw [← hh1_sq]
        _ = (-ρ * h.1) ^ 2 := by ring
    have hu1_eq : u.1 = -ρ * h.1 := le_antisymm
      (le_of_sq_le_sq_nonneg hu1_sq_eq.le (by nlinarith))
      (le_of_sq_le_sq_nonneg hu1_sq_eq.symm.le hu1)
    have hz : u.1 + ρ * h.1 = 0 := by linarith
    have hrem : (u.2.1 - ρ * h.2.1) ^ 2 + (u.2.2 - ρ * h.2.2) ^ 2 = 0 := by
      have hid : (u.2.1 - ρ * h.2.1) ^ 2 + (u.2.2 - ρ * h.2.2) ^ 2 =
          (u.1 + ρ * h.1) ^ 2 + (ρ ^ 2 - (u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2)) -
            2 * ρ * (u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 + ρ) -
            ρ ^ 2 * (h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2 - 1) := by ring
      rw [hid, hz, hp, hρ_sq, hR]; ring
    have hu2 : u.2.1 = ρ * h.2.1 := by
      nlinarith [sq_nonneg (u.2.1 - ρ * h.2.1), sq_nonneg (u.2.2 - ρ * h.2.2)]
    have hu3 : u.2.2 = ρ * h.2.2 := by
      nlinarith [sq_nonneg (u.2.1 - ρ * h.2.1), sq_nonneg (u.2.2 - ρ * h.2.2)]
    exact ⟨ρ, hρ_nn, Prod.ext hu1_eq (Prod.ext hu2 hu3)⟩
  · rintro ⟨ρ, hρ, rfl⟩
    rw [pontryagin2Norm_eq, show (-ρ * h.1) ^ 2 - (ρ * h.2.1) ^ 2 - (ρ * h.2.2) ^ 2 = ρ ^ 2 by
      linear_combination ρ ^ 2 * hR, Real.sqrt_sq hρ]
    linear_combination -ρ * hR

/-- Normal Region 4c with unit-speed normalization `u₁² - u₂² - u₃² = 1`: `pontryagin2Norm h u = 0`
holds on `controlSet2` if and only if `u = (-h₁, h₂, h₃)`. -/
theorem pontryagin2Norm_eq_zero_unit_iff_case4_eq_one {h u : ℝ × ℝ × ℝ}
    (hh1 : h.1 < 0) (hR : h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2 = 1)
    (hu : u ∈ controlSet2) (hunit : u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2 = 1) :
    pontryagin2Norm h u = 0 ↔ u = (-h.1, h.2.1, h.2.2) := by
  rw [pontryagin2Norm_eq_zero_iff_case4_eq_one hh1 hR hu]
  refine ⟨?_, fun h0 ↦ ⟨1, zero_le_one, by rw [h0]; ext <;> simp⟩⟩
  rintro ⟨ρ, hρ, rfl⟩
  have hρ2 : ρ ^ 2 = 1 ^ 2 := by linear_combination hunit - ρ ^ 2 * hR
  have hρ1 : ρ = 1 := le_antisymm (le_of_sq_le_sq_nonneg hρ2.le zero_le_one)
    (le_of_sq_le_sq_nonneg hρ2.symm.le hρ)
  rw [hρ1]; ext <;> simp

/-- Global boundedness characterization across all covectors `h : ℝ × ℝ × ℝ`:
`pontryagin2Norm h` is bounded above on `controlSet2` if and only if `h₁ < 0` and
`1 ≤ √(h₁² - h₂² - h₃²)`. -/
theorem bddAbove_pontryagin2Norm_iff (h : ℝ × ℝ × ℝ) :
    BddAbove ((pontryagin2Norm h) '' controlSet2) ↔
      h.1 < 0 ∧ 1 ≤ √(h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2) := by
  constructor
  · intro hbdd
    rcases covector_quad_trichotomy2 h with ⟨_, hh1⟩ | ⟨hh, hh1⟩ | hh | ⟨hh, hh1⟩
    · exact absurd hbdd (not_bddAbove_pontryagin2Norm_of_fst_nonneg hh1)
    · refine ⟨hh1, ?_⟩
      by_contra hlt; push Not at hlt
      exact not_bddAbove_pontryagin2Norm_case4_lt_one hh hh1 hlt hbdd
    · exact absurd hbdd (not_bddAbove_pontryagin2Norm_case2 hh)
    · exact absurd hbdd (not_bddAbove_pontryagin2Norm_case3 hh hh1)
  · rintro ⟨hh1, hR⟩
    rcases eq_or_lt_of_le hR with heq | hgt
    · exact (isGreatest_pontryagin2Norm_case4_eq_one hh1
        ((sqrt_quad_eq_one_iff2 h).1.mp heq.symm)).bddAbove
    · exact (isGreatest_pontryagin2Norm_case4_gt_one hh1 hgt).1.bddAbove

/-! #### Normal Hamiltonian System and Explicit Geodesic Family -/

/-- Left-invariant normal Hamiltonian `hamiltonian2 h = (-h₁² + h₂² + h₃²) / 2` for the second
Lorentzian problem. -/
def hamiltonian2 (h : ℝ × ℝ × ℝ) : ℝ := (-h.1 ^ 2 + h.2.1 ^ 2 + h.2.2 ^ 2) / 2
lemma hamiltonian2_def (h : ℝ × ℝ × ℝ) :
    hamiltonian2 h = (-h.1 ^ 2 + h.2.1 ^ 2 + h.2.2 ^ 2) / 2 := rfl
/-- `hamiltonian2 h = lorentzQuad23 h / 2`. -/
theorem hamiltonian2_eq_lorentzQuad23 (h : ℝ × ℝ × ℝ) : hamiltonian2 h = lorentzQuad23 h / 2 := by
  rw [hamiltonian2_def, lorentzQuad23_def]
/-- On the unit covector hyperboloid `h₁² - h₂² - h₃² = 1`, `hamiltonian2 h = -1 / 2`. -/
theorem hamiltonian2_eq_neg_half_of_unit {h : ℝ × ℝ × ℝ}
    (hR : h.1 ^ 2 - h.2.1 ^ 2 - h.2.2 ^ 2 = 1) : hamiltonian2 h = -1 / 2 := by
  rw [hamiltonian2_def]; linarith

private lemma hasDerivAt_quad_half (α β γ δ x : ℝ) :
    HasDerivAt (fun s ↦ (α * (β + γ * s) ^ 2 + δ) / 2) (α * γ * (β + γ * x)) x :=
  ((((((hasDerivAt_id x).const_mul γ).const_add β).pow 2).const_mul α).add_const δ
    |>.div_const 2).congr_deriv (by dsimp; ring)

/-- Partial derivatives of the canonical normal Hamiltonian
`H(q, p) = hamiltonian2 (leftInvHam2 q p)` with respect to `q = (x, y, z)` and `p = (a, b, c)`. -/
theorem partial_hamiltonian2_leftInvHam2 (q p : ℝ × ℝ × ℝ) :
    let h := leftInvHam2 q p
    HasDerivAt (fun a ↦ hamiltonian2 (leftInvHam2 q (a, p.2.1, p.2.2))) (-h.1) p.1 ∧
    HasDerivAt (fun b ↦ hamiltonian2 (leftInvHam2 q (p.1, b, p.2.2))) h.2.1 p.2.1 ∧
    HasDerivAt (fun c ↦ hamiltonian2 (leftInvHam2 q (p.1, p.2.1, c)))
      (q.2.1 * h.1 / 2 + q.1 * h.2.1 / 2 + h.2.2) p.2.2 ∧
    HasDerivAt (fun x ↦ hamiltonian2 (leftInvHam2 (x, q.2.1, q.2.2) p))
      (p.2.2 * h.2.1 / 2) q.1 ∧
    HasDerivAt (fun y ↦ hamiltonian2 (leftInvHam2 (q.1, y, q.2.2) p))
      (p.2.2 * h.1 / 2) q.2.1 ∧
    HasDerivAt (fun z ↦ hamiltonian2 (leftInvHam2 (q.1, q.2.1, z) p)) 0 q.2.2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hasDerivAt_quad_half (-1) (-p.2.2 * q.2.1 / 2) 1
      ((leftInvHam2 q p).2.1 ^ 2 + (leftInvHam2 q p).2.2 ^ 2) p.1).congr_of_eventuallyEq
      (Eventually.of_forall fun a ↦ by
        simp only [hamiltonian2_def, leftInvHam2_fst, leftInvHam2_snd_fst, leftInvHam2_snd_snd]
        ring)).congr_deriv (by rw [leftInvHam2_fst]; ring)
  · exact ((hasDerivAt_quad_half 1 (p.2.2 * q.1 / 2) 1
      (-(leftInvHam2 q p).1 ^ 2 + (leftInvHam2 q p).2.2 ^ 2) p.2.1).congr_of_eventuallyEq
      (Eventually.of_forall fun b ↦ by
        simp only [hamiltonian2_def, leftInvHam2_fst, leftInvHam2_snd_fst, leftInvHam2_snd_snd]
        ring)).congr_deriv (by rw [leftInvHam2_snd_fst]; ring)
  · have hc := ((hasDerivAt_quad_half (-1) p.1 (-q.2.1 / 2) 0 p.2.2).add
      (hasDerivAt_quad_half 1 p.2.1 (q.1 / 2) 0 p.2.2)).add
      (hasDerivAt_quad_half 1 0 1 0 p.2.2)
    exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun c ↦ by
      dsimp; rw [hamiltonian2_def, leftInvHam2_def]; ring)).congr_deriv
      (by rw [leftInvHam2_def]; ring)
  · exact ((hasDerivAt_quad_half 1 p.2.1 (p.2.2 / 2)
      (-(leftInvHam2 q p).1 ^ 2 + (leftInvHam2 q p).2.2 ^ 2) q.1).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by
        simp only [hamiltonian2_def, leftInvHam2_fst, leftInvHam2_snd_fst, leftInvHam2_snd_snd]
        ring)).congr_deriv (by rw [leftInvHam2_snd_fst]; ring)
  · exact ((hasDerivAt_quad_half (-1) p.1 (-p.2.2 / 2)
      ((leftInvHam2 q p).2.1 ^ 2 + (leftInvHam2 q p).2.2 ^ 2) q.2.1).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        simp only [hamiltonian2_def, leftInvHam2_fst, leftInvHam2_snd_fst, leftInvHam2_snd_snd]
        ring)).congr_deriv (by rw [leftInvHam2_fst]; ring)
  · exact (hasDerivAt_const q.2.2 (hamiltonian2 (leftInvHam2 q p))).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [hamiltonian2_def, leftInvHam2_def])

/-- Equivalence between canonical Hamilton's equations for
`H(q, p) = hamiltonian2 (leftInvHam2 q p)` and the left-invariant normal ODE
`q' = frameEquiv12 q (-h₁, h₂, h₃)`, `h₁' = -h₂ h₃`, `h₂' = -h₁ h₃`, `h₃' = 0` for
`h(s) = leftInvHam2 (q s) (p s)`. -/
theorem hamiltonian2_canonical_ode_iff {q p : ℝ → ℝ × ℝ × ℝ} {t : ℝ} :
    (let h := leftInvHam2 (q t) (p t);
      HasDerivAt q (-h.1, h.2.1, (q t).2.1 * h.1 / 2 + (q t).1 * h.2.1 / 2 + h.2.2) t ∧
        HasDerivAt p (-(p t).2.2 * h.2.1 / 2, -(p t).2.2 * h.1 / 2, 0) t) ↔
      (let h := fun s ↦ leftInvHam2 (q s) (p s);
        HasDerivAt q (frameEquiv12 (q t) (-(h t).1, (h t).2.1, (h t).2.2)) t ∧
          HasDerivAt h (-(h t).2.1 * (h t).2.2, -(h t).1 * (h t).2.2, 0) t) := by
  dsimp only
  let u : ℝ → ℝ × ℝ × ℝ := fun s ↦
    (-(leftInvHam2 (q s) (p s)).1, (leftInvHam2 (q s) (p s)).2.1, (leftInvHam2 (q s) (p s)).2.2)
  have hframe : (-((leftInvHam2 (q t) (p t)).1), (leftInvHam2 (q t) (p t)).2.1,
      (q t).2.1 * (leftInvHam2 (q t) (p t)).1 / 2 +
        (q t).1 * (leftInvHam2 (q t) (p t)).2.1 / 2 + (leftInvHam2 (q t) (p t)).2.2) =
      frameEquiv12 (q t) (u t) := by rw [frameEquiv12_def]; dsimp [u]; ext <;> ring
  rw [hframe]; refine and_congr_right fun hq ↦ ?_
  have hp_eq : (-(p t).2.2 * (leftInvHam2 (q t) (p t)).2.1 / 2,
      -(p t).2.2 * (leftInvHam2 (q t) (p t)).1 / 2, (0 : ℝ)) =
      (-(p t).2.2 * (u t).2.1 / 2, (p t).2.2 * (u t).1 / 2, 0) := by dsimp [u]; ext <;> ring
  have hh_eq : (-((leftInvHam2 (q t) (p t)).2.1) * (leftInvHam2 (q t) (p t)).2.2,
      -((leftInvHam2 (q t) (p t)).1) * (leftInvHam2 (q t) (p t)).2.2, (0 : ℝ)) =
      (-(leftInvHam2 (q t) (p t)).2.2 * (u t).2.1,
        (leftInvHam2 (q t) (p t)).2.2 * (u t).1, 0) := by dsimp [u]; ext <;> ring
  rw [hp_eq, hh_eq, (hasDerivAt_leftInvHam2_iff_canonAdjoint2 hq).symm]

/-- Conservation of `hamiltonian2` along any solution of the normal covector ODE
`h₁' = -h₂ h₃`, `h₂' = -h₁ h₃`, `h₃' = 0`. -/
theorem hasDerivAt_hamiltonian2_zero {h : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (hh : HasDerivAt h (-(h t).2.1 * (h t).2.2, -(h t).1 * (h t).2.2, 0) t) :
    HasDerivAt (fun s ↦ hamiltonian2 (h s)) 0 t := by
  obtain ⟨hh1, hh2, hh3⟩ := hasDerivAt_coord3 hh
  have hd := ((((hh1.pow 2).neg).add (hh2.pow 2)).add (hh3.pow 2)).div_const 2
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ rfl)).congr_deriv
    (by dsimp; ring)

/-- Discrepancy witness for the sign convention in Subsection 3.3 (line 546): for
`H_pos(q, p) = ((leftInvHam2 q p).1² + (leftInvHam2 q p).2.1² - (leftInvHam2 q p).2.2²) / 2` at
`q = (0, 0, 0)` and `p = (-1, 0, 0)` (where `h = (-1, 0, 0)` lies in Region 4 with `R = 1`),
`∂H_pos / ∂a = -1 ≠ -h₁`, whereas `hamiltonian2` yields `∂H / ∂a = -h₁ = 1` and level `-1 / 2`. -/
theorem hamiltonian2_sign_discrepancy_witness :
    let H_pos : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun q p ↦
      ((leftInvHam2 q p).1 ^ 2 + (leftInvHam2 q p).2.1 ^ 2 - (leftInvHam2 q p).2.2 ^ 2) / 2
    deriv (fun a : ℝ ↦ H_pos (0, 0, 0) (a, 0, 0)) (-1) = -1 ∧
      deriv (fun a : ℝ ↦ H_pos (0, 0, 0) (a, 0, 0)) (-1) ≠
        -(leftInvHam2 (0, 0, 0) (-1, 0, 0)).1 ∧
      deriv (fun a : ℝ ↦ hamiltonian2 (leftInvHam2 (0, 0, 0) (a, 0, 0))) (-1) =
        -(leftInvHam2 (0, 0, 0) (-1, 0, 0)).1 ∧
      hamiltonian2 (leftInvHam2 (0, 0, 0) (-1, 0, 0)) = -1 / 2 := by
  dsimp only
  have hpos_fun : (fun a : ℝ ↦
      ((leftInvHam2 (0, 0, 0) (a, 0, 0)).1 ^ 2 + (leftInvHam2 (0, 0, 0) (a, 0, 0)).2.1 ^ 2 -
        (leftInvHam2 (0, 0, 0) (a, 0, 0)).2.2 ^ 2) / 2) = fun a ↦ (1 * (0 + 1 * a) ^ 2 + 0) / 2 :=
    funext fun a ↦ by simp [leftInvHam2_def]
  have hd_pos : deriv (fun a : ℝ ↦ (1 * (0 + 1 * a) ^ 2 + 0) / 2) (-1) = -1 := by
    rw [(hasDerivAt_quad_half 1 0 1 0 (-1)).deriv]; norm_num
  refine ⟨by rw [hpos_fun, hd_pos], ?_,
    (partial_hamiltonian2_leftInvHam2 (0, 0, 0) (-1, 0, 0)).1.deriv, ?_⟩
  · rw [hpos_fun, hd_pos, leftInvHam2_fst]; norm_num
  · simp [hamiltonian2_def, leftInvHam2_def]

/-- Explicit left-invariant covector solution `normCovec2 h₁₀ h₂₀ h₃ t` of the normal ODE with
initial covector `(h₁₀, h₂₀, h₃)`. -/
def normCovec2 (h₁₀ h₂₀ h₃ t : ℝ) : ℝ × ℝ × ℝ :=
  let s := h₃ * t
  (h₁₀ * Real.cosh s - h₂₀ * Real.sinh s, h₂₀ * Real.cosh s - h₁₀ * Real.sinh s, h₃)
lemma normCovec2_def (h₁₀ h₂₀ h₃ t : ℝ) :
    normCovec2 h₁₀ h₂₀ h₃ t =
      let s := h₃ * t
      (h₁₀ * Real.cosh s - h₂₀ * Real.sinh s, h₂₀ * Real.cosh s - h₁₀ * Real.sinh s, h₃) := rfl
@[simp, grind =] lemma normCovec2_zero_h₃ (h₁₀ h₂₀ t : ℝ) :
    normCovec2 h₁₀ h₂₀ 0 t = (h₁₀, h₂₀, 0) := by simp [normCovec2_def]
@[simp, grind =] lemma normCovec2_zero (h₁₀ h₂₀ h₃ : ℝ) :
    normCovec2 h₁₀ h₂₀ h₃ 0 = (h₁₀, h₂₀, h₃) := by simp [normCovec2_def]

/-- Normal control `normControl2 h₁₀ h₂₀ h₃ t = (-h₁(t), h₂(t), h₃(t))` along `normCovec2`. -/
def normControl2 (h₁₀ h₂₀ h₃ t : ℝ) : ℝ × ℝ × ℝ :=
  (-(normCovec2 h₁₀ h₂₀ h₃ t).1, (normCovec2 h₁₀ h₂₀ h₃ t).2.1, (normCovec2 h₁₀ h₂₀ h₃ t).2.2)
lemma normControl2_def (h₁₀ h₂₀ h₃ t : ℝ) :
    normControl2 h₁₀ h₂₀ h₃ t =
      (-(normCovec2 h₁₀ h₂₀ h₃ t).1, (normCovec2 h₁₀ h₂₀ h₃ t).2.1,
        (normCovec2 h₁₀ h₂₀ h₃ t).2.2) := rfl

/-- Explicit normal geodesic trajectory `normTraj2 h₁₀ h₂₀ h₃ t` starting from `(0, 0, 0)` for both
`h₃ = 0` and `h₃ ≠ 0`. -/
def normTraj2 (h₁₀ h₂₀ h₃ t : ℝ) : ℝ × ℝ × ℝ :=
  if h₃ = 0 then (-h₁₀ * t, h₂₀ * t, 0)
  else
    let s := h₃ * t
    ((h₂₀ * (Real.cosh s - 1) - h₁₀ * Real.sinh s) / h₃,
      (h₂₀ * Real.sinh s - h₁₀ * (Real.cosh s - 1)) / h₃,
      ((2 * h₃ ^ 2 - h₁₀ ^ 2 + h₂₀ ^ 2) * s + (h₁₀ ^ 2 - h₂₀ ^ 2) * Real.sinh s) / (2 * h₃ ^ 2))
lemma normTraj2_def (h₁₀ h₂₀ h₃ t : ℝ) :
    normTraj2 h₁₀ h₂₀ h₃ t =
      if h₃ = 0 then (-h₁₀ * t, h₂₀ * t, 0)
      else
        let s := h₃ * t
        ((h₂₀ * (Real.cosh s - 1) - h₁₀ * Real.sinh s) / h₃,
          (h₂₀ * Real.sinh s - h₁₀ * (Real.cosh s - 1)) / h₃,
          ((2 * h₃ ^ 2 - h₁₀ ^ 2 + h₂₀ ^ 2) * s +
            (h₁₀ ^ 2 - h₂₀ ^ 2) * Real.sinh s) / (2 * h₃ ^ 2)) := rfl
@[simp, grind =] lemma normTraj2_of_eq_zero (h₁₀ h₂₀ t : ℝ) :
    normTraj2 h₁₀ h₂₀ 0 t = (-h₁₀ * t, h₂₀ * t, 0) := by simp [normTraj2_def]
lemma normTraj2_of_ne_zero (h₁₀ h₂₀ : ℝ) {h₃ : ℝ} (hh₃ : h₃ ≠ 0) (t : ℝ) :
    normTraj2 h₁₀ h₂₀ h₃ t =
      let s := h₃ * t
      ((h₂₀ * (Real.cosh s - 1) - h₁₀ * Real.sinh s) / h₃,
        (h₂₀ * Real.sinh s - h₁₀ * (Real.cosh s - 1)) / h₃,
        ((2 * h₃ ^ 2 - h₁₀ ^ 2 + h₂₀ ^ 2) * s +
          (h₁₀ ^ 2 - h₂₀ ^ 2) * Real.sinh s) / (2 * h₃ ^ 2)) := by simp [normTraj2_def, hh₃]
/-- Initial condition `normTraj2 h₁₀ h₂₀ h₃ 0 = (0, 0, 0)` for all `h₁₀, h₂₀, h₃ : ℝ`. -/
@[simp, grind =] theorem normTraj2_zero (h₁₀ h₂₀ h₃ : ℝ) :
    normTraj2 h₁₀ h₂₀ h₃ 0 = (0, 0, 0) := by
  by_cases hh₃ : h₃ = 0
  · subst hh₃; simp
  · rw [normTraj2_of_ne_zero h₁₀ h₂₀ hh₃ 0]; simp

/-- `normCovec2 h₁₀ h₂₀ h₃` satisfies the normal covector ODE
`h₁' = -h₂ h₃`, `h₂' = -h₁ h₃`, `h₃' = 0` for all `h₁₀, h₂₀, h₃, t : ℝ`. -/
theorem hasDerivAt_normCovec2 (h₁₀ h₂₀ h₃ t : ℝ) :
    HasDerivAt (normCovec2 h₁₀ h₂₀ h₃)
      (-(normCovec2 h₁₀ h₂₀ h₃ t).2.1 * (normCovec2 h₁₀ h₂₀ h₃ t).2.2,
        -(normCovec2 h₁₀ h₂₀ h₃ t).1 * (normCovec2 h₁₀ h₂₀ h₃ t).2.2, 0) t := by
  have hs : HasDerivAt (fun τ ↦ h₃ * τ) h₃ t :=
    ((hasDerivAt_id t).const_mul h₃).congr_deriv (mul_one _)
  exact hasDerivAt_congr3
    (hasDerivAt_prod3 (((hs.cosh).const_mul h₁₀).sub ((hs.sinh).const_mul h₂₀))
      (((hs.cosh).const_mul h₂₀).sub ((hs.sinh).const_mul h₁₀)) (hasDerivAt_const t h₃))
    (fun _ ↦ rfl) (by rw [normCovec2_def]; ext <;> dsimp <;> ring)

/-- `normTraj2 h₁₀ h₂₀ h₃` satisfies the state ODE `q' = frameEquiv12 q (-h₁, h₂, h₃)` along
`normCovec2 h₁₀ h₂₀ h₃` for all `h₁₀, h₂₀, h₃, t : ℝ`. -/
theorem hasDerivAt_normTraj2 (h₁₀ h₂₀ h₃ t : ℝ) :
    HasDerivAt (normTraj2 h₁₀ h₂₀ h₃)
      (frameEquiv12 (normTraj2 h₁₀ h₂₀ h₃ t) (normControl2 h₁₀ h₂₀ h₃ t)) t := by
  by_cases hh₃ : h₃ = 0
  · subst hh₃
    refine hasDerivAt_congr3 (hasDerivAt_prod3
      (((hasDerivAt_id t).const_mul (-h₁₀)).congr_deriv (mul_one _))
      (((hasDerivAt_id t).const_mul h₂₀).congr_deriv (mul_one _)) (hasDerivAt_const t (0 : ℝ)))
      (fun τ ↦ by simp [normTraj2_def]) ?_
    rw [frameEquiv12_def, normTraj2_of_eq_zero, normControl2_def, normCovec2_zero_h₃]
    refine Prod.ext rfl (Prod.ext rfl (by dsimp; ring))
  · have hs : HasDerivAt (fun τ ↦ h₃ * τ) h₃ t :=
      ((hasDerivAt_id t).const_mul h₃).congr_deriv (mul_one _)
    have hd1 := ((((hs.cosh).sub_const 1).const_mul h₂₀).sub ((hs.sinh).const_mul h₁₀)).div_const h₃
    have hd2 := (((hs.sinh).const_mul h₂₀).sub (((hs.cosh).sub_const 1).const_mul h₁₀)).div_const h₃
    have hd3 := ((hs.const_mul (2 * h₃ ^ 2 - h₁₀ ^ 2 + h₂₀ ^ 2)).add
      ((hs.sinh).const_mul (h₁₀ ^ 2 - h₂₀ ^ 2))).div_const (2 * h₃ ^ 2)
    refine hasDerivAt_congr3 (hasDerivAt_prod3 hd1 hd2 hd3)
      (fun τ ↦ by rw [normTraj2_of_ne_zero h₁₀ h₂₀ hh₃ τ]; rfl) ?_
    rw [normTraj2_of_ne_zero h₁₀ h₂₀ hh₃ t, normControl2_def, normCovec2_def, frameEquiv12_def]
    have hcsq : Real.cosh (h₃ * t) ^ 2 = 1 + Real.sinh (h₃ * t) ^ 2 := Real.cosh_sq' (h₃ * t)
    ext
    · dsimp; rw [show (h₂₀ * (Real.sinh (h₃ * t) * h₃) - h₁₀ * (Real.cosh (h₃ * t) * h₃)) / h₃ =
        ((h₂₀ * Real.sinh (h₃ * t) - h₁₀ * Real.cosh (h₃ * t)) * h₃) / h₃ by ring,
        mul_div_cancel_right₀ _ hh₃]; ring
    · dsimp; rw [show (h₂₀ * (Real.cosh (h₃ * t) * h₃) - h₁₀ * (Real.sinh (h₃ * t) * h₃)) / h₃ =
        ((h₂₀ * Real.cosh (h₃ * t) - h₁₀ * Real.sinh (h₃ * t)) * h₃) / h₃ by ring,
        mul_div_cancel_right₀ _ hh₃]
    · dsimp
      rw [div_eq_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 hh₃))]
      have h1 : -((h₂₀ * Real.sinh (h₃ * t) - h₁₀ * (Real.cosh (h₃ * t) - 1)) / h₃) *
            -(h₁₀ * Real.cosh (h₃ * t) - h₂₀ * Real.sinh (h₃ * t)) / 2 * (2 * h₃ ^ 2) =
          (h₂₀ * Real.sinh (h₃ * t) - h₁₀ * (Real.cosh (h₃ * t) - 1)) *
            (h₁₀ * Real.cosh (h₃ * t) - h₂₀ * Real.sinh (h₃ * t)) * h₃ := by
        set A := h₂₀ * Real.sinh (h₃ * t) - h₁₀ * (Real.cosh (h₃ * t) - 1)
        set B := h₁₀ * Real.cosh (h₃ * t) - h₂₀ * Real.sinh (h₃ * t)
        rw [show -(A / h₃) * -B / 2 * (2 * h₃ ^ 2) = B * h₃ * ((A / h₃) * h₃) by ring,
          div_mul_cancel₀ _ hh₃]; ring
      have h2 : (h₂₀ * (Real.cosh (h₃ * t) - 1) - h₁₀ * Real.sinh (h₃ * t)) / h₃ *
            (h₂₀ * Real.cosh (h₃ * t) - h₁₀ * Real.sinh (h₃ * t)) / 2 * (2 * h₃ ^ 2) =
          (h₂₀ * (Real.cosh (h₃ * t) - 1) - h₁₀ * Real.sinh (h₃ * t)) *
            (h₂₀ * Real.cosh (h₃ * t) - h₁₀ * Real.sinh (h₃ * t)) * h₃ := by
        set A := h₂₀ * (Real.cosh (h₃ * t) - 1) - h₁₀ * Real.sinh (h₃ * t)
        set B := h₂₀ * Real.cosh (h₃ * t) - h₁₀ * Real.sinh (h₃ * t)
        rw [show A / h₃ * B / 2 * (2 * h₃ ^ 2) = B * h₃ * ((A / h₃) * h₃) by ring,
          div_mul_cancel₀ _ hh₃]; ring
      simp only [add_mul, h1, h2]
      linear_combination h₃ * (h₁₀ ^ 2 - h₂₀ ^ 2) * hcsq

/-- Hyperbolic invariance `h₁(t)² - h₂(t)² - h₃(t)² = h₁₀² - h₂₀² - h₃²` along `normCovec2`. -/
theorem normCovec2_quad_invariant (h₁₀ h₂₀ h₃ t : ℝ) :
    (normCovec2 h₁₀ h₂₀ h₃ t).1 ^ 2 - (normCovec2 h₁₀ h₂₀ h₃ t).2.1 ^ 2 -
      (normCovec2 h₁₀ h₂₀ h₃ t).2.2 ^ 2 = h₁₀ ^ 2 - h₂₀ ^ 2 - h₃ ^ 2 := by
  rw [normCovec2_def]; dsimp only; linear_combination (h₁₀ ^ 2 - h₂₀ ^ 2) * Real.cosh_sq' (h₃ * t)

/-- `hamiltonian2` is constant along `normCovec2 h₁₀ h₂₀ h₃`. -/
theorem hamiltonian2_normCovec2 (h₁₀ h₂₀ h₃ t : ℝ) :
    hamiltonian2 (normCovec2 h₁₀ h₂₀ h₃ t) = hamiltonian2 (h₁₀, h₂₀, h₃) := by
  rw [hamiltonian2_def, hamiltonian2_def]; linarith [normCovec2_quad_invariant h₁₀ h₂₀ h₃ t]

/-- On `h₁₀² - h₂₀² - h₃² = 1`, `hamiltonian2 (normCovec2 h₁₀ h₂₀ h₃ t) = -1 / 2` for all `t`. -/
theorem hamiltonian2_normCovec2_eq_neg_half {h₁₀ h₂₀ h₃ : ℝ}
    (hunit : h₁₀ ^ 2 - h₂₀ ^ 2 - h₃ ^ 2 = 1) (t : ℝ) :
    hamiltonian2 (normCovec2 h₁₀ h₂₀ h₃ t) = -1 / 2 :=
  hamiltonian2_eq_neg_half_of_unit ((normCovec2_quad_invariant h₁₀ h₂₀ h₃ t).trans hunit)

/-- When `h₁₀² - h₂₀² - h₃² = 1` and `h₁₀ < 0`, `(normCovec2 h₁₀ h₂₀ h₃ t).1 < 0` for all `t`. -/
theorem normCovec2_fst_neg {h₁₀ h₂₀ h₃ : ℝ}
    (hunit : h₁₀ ^ 2 - h₂₀ ^ 2 - h₃ ^ 2 = 1) (hh₁₀ : h₁₀ < 0) (t : ℝ) :
    (normCovec2 h₁₀ h₂₀ h₃ t).1 < 0 := by
  rw [normCovec2_def]; dsimp only
  let s := h₃ * t
  have habs_h2 : |h₂₀| < -h₁₀ := lt_of_sq_lt_sq_nonneg
    (by rw [sq_abs]; nlinarith [sq_nonneg h₃]) (by linarith)
  have habs_sinh : |Real.sinh s| ≤ Real.cosh s := le_of_sq_le_sq_nonneg
    (by rw [sq_abs, Real.cosh_sq']; linarith) (Real.cosh_pos s).le
  have hprod : |h₂₀ * Real.sinh s| < (-h₁₀) * Real.cosh s := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left habs_sinh (abs_nonneg h₂₀)).trans_lt
      (mul_lt_mul_of_pos_right habs_h2 (Real.cosh_pos s))
  linarith [neg_abs_le (h₂₀ * Real.sinh s)]

/-- When `h₁₀² - h₂₀² - h₃² = 1` and `h₁₀ < 0`, `normControl2 h₁₀ h₂₀ h₃ t ∈ controlSet2`. -/
theorem normControl2_mem_controlSet2 {h₁₀ h₂₀ h₃ : ℝ}
    (hunit : h₁₀ ^ 2 - h₂₀ ^ 2 - h₃ ^ 2 = 1) (hh₁₀ : h₁₀ < 0) (t : ℝ) :
    normControl2 h₁₀ h₂₀ h₃ t ∈ controlSet2 := by
  rw [normControl2_def, mem_controlSet2_iff]
  have hq := (normCovec2_quad_invariant h₁₀ h₂₀ h₃ t).trans hunit
  exact ⟨by linarith, by linarith [normCovec2_fst_neg hunit hh₁₀ t]⟩

/-- Pointwise PMP maximization for normal geodesics: when `h₁₀² - h₂₀² - h₃² = 1` and `h₁₀ < 0`,
`normControl2 h₁₀ h₂₀ h₃ t` maximizes `pontryagin2Norm (normCovec2 h₁₀ h₂₀ h₃ t)` on `controlSet2`
with maximum value `0`. -/
theorem isGreatest_pontryagin2Norm_normCovec2 {h₁₀ h₂₀ h₃ : ℝ}
    (hunit : h₁₀ ^ 2 - h₂₀ ^ 2 - h₃ ^ 2 = 1) (hh₁₀ : h₁₀ < 0) (t : ℝ) :
    IsGreatest ((pontryagin2Norm (normCovec2 h₁₀ h₂₀ h₃ t)) '' controlSet2)
      (pontryagin2Norm (normCovec2 h₁₀ h₂₀ h₃ t) (normControl2 h₁₀ h₂₀ h₃ t)) := by
  have hq := (normCovec2_quad_invariant h₁₀ h₂₀ h₃ t).trans hunit
  have hn := normCovec2_fst_neg hunit hh₁₀ t
  have hval : pontryagin2Norm (normCovec2 h₁₀ h₂₀ h₃ t) (normControl2 h₁₀ h₂₀ h₃ t) = 0 :=
    (pontryagin2Norm_eq_zero_iff_case4_eq_one hn hq (normControl2_mem_controlSet2 hunit hh₁₀ t)).mpr
      ⟨1, zero_le_one, by rw [normControl2_def]; ext <;> simp⟩
  rw [hval]; exact isGreatest_pontryagin2Norm_case4_eq_one hn hq

/-- Unit-speed timelike condition `lorentzMetric2(q', q') = -1` along `normTraj2` whenever
`h₁₀² - h₂₀² - h₃² = 1`. -/
theorem lorentzMetric2_deriv_normTraj2 {h₁₀ h₂₀ h₃ : ℝ}
    (hunit : h₁₀ ^ 2 - h₂₀ ^ 2 - h₃ ^ 2 = 1) (t : ℝ) :
    lorentzMetric2 (normTraj2 h₁₀ h₂₀ h₃ t) (deriv (normTraj2 h₁₀ h₂₀ h₃) t)
      (deriv (normTraj2 h₁₀ h₂₀ h₃) t) = -1 := by
  rw [lorentzMetric2_of_hasDerivAt (hasDerivAt_normTraj2 h₁₀ h₂₀ h₃ t),
    lorentzQuad23_def, normControl2_def]
  have hq := (normCovec2_quad_invariant h₁₀ h₂₀ h₃ t).trans hunit
  dsimp only; linarith

private lemma continuous_normControl2 (h₁₀ h₂₀ h₃ : ℝ) : Continuous (normControl2 h₁₀ h₂₀ h₃) := by
  have hc : Continuous (normCovec2 h₁₀ h₂₀ h₃) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_normCovec2 h₁₀ h₂₀ h₃ t).continuousAt
  exact hc.fst.neg.prodMk (hc.snd.fst.prodMk hc.snd.snd)

/-- For `h₁₀² - h₂₀² - h₃² = 1`, `h₁₀ < 0`, and `0 ≤ t₁`, `normTraj2 h₁₀ h₂₀ h₃` is an admissible
trajectory from `(0, 0, 0)` to `normTraj2 h₁₀ h₂₀ h₃ t₁` on `[0, t₁]`. -/
theorem isAdmissible2_normTraj2 {h₁₀ h₂₀ h₃ : ℝ}
    (hunit : h₁₀ ^ 2 - h₂₀ ^ 2 - h₃ ^ 2 = 1) (hh₁₀ : h₁₀ < 0) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    IsAdmissible2 (normTraj2 h₁₀ h₂₀ h₃) (0, 0, 0) (normTraj2 h₁₀ h₂₀ h₃ t₁) t₁ :=
  (isAdmissibleTraj_of_hasDerivAt continuous_frameEquiv12 ht₁ (normTraj2_zero h₁₀ h₂₀ h₃) rfl
    (continuous_normControl2 h₁₀ h₂₀ h₃).continuousOn
    (fun t _ ↦ normControl2_mem_controlSet2 hunit hh₁₀ t)
    (fun t _ ↦ hasDerivAt_normTraj2 h₁₀ h₂₀ h₃ t)).1

/-- For `h₁₀² - h₂₀² - h₃² = 1` and `0 ≤ t₁`, `normTraj2 h₁₀ h₂₀ h₃` has Lorentzian length `t₁` on
`[0, t₁]`. -/
theorem lorentzianLength2_normTraj2 {h₁₀ h₂₀ h₃ : ℝ}
    (hunit : h₁₀ ^ 2 - h₂₀ ^ 2 - h₃ ^ 2 = 1) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    lorentzianLength2 (normTraj2 h₁₀ h₂₀ h₃) t₁ = t₁ :=
  lorentzianLength_eq_of_arcLength lorentzMetric2 ht₁
    (Eventually.of_forall fun t ↦ lorentzMetric2_deriv_normTraj2 hunit t)

/-- Combined admissibility and arc-length evaluation for future unit-speed normal geodesics
`normTraj2 h₁₀ h₂₀ h₃` (`h₁₀² - h₂₀² - h₃² = 1`, `h₁₀ < 0`, `0 ≤ t₁`). -/
theorem normTraj2_admissible_and_length {h₁₀ h₂₀ h₃ : ℝ}
    (hunit : h₁₀ ^ 2 - h₂₀ ^ 2 - h₃ ^ 2 = 1) (hh₁₀ : h₁₀ < 0) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    IsAdmissible2 (normTraj2 h₁₀ h₂₀ h₃) (0, 0, 0) (normTraj2 h₁₀ h₂₀ h₃ t₁) t₁ ∧
      lorentzianLength2 (normTraj2 h₁₀ h₂₀ h₃) t₁ = t₁ :=
  ⟨isAdmissible2_normTraj2 hunit hh₁₀ ht₁, lorentzianLength2_normTraj2 hunit ht₁⟩

/-- Canonical covector curve along `normTraj2 h₁₀ h₂₀ h₃`. -/
@[no_expose] def normCanonCovec2 (h₁₀ h₂₀ h₃ t : ℝ) : ℝ × ℝ × ℝ :=
  canonCovec2 (normTraj2 h₁₀ h₂₀ h₃ t) (normCovec2 h₁₀ h₂₀ h₃ t)
/-- Recover `normCovec2 h₁₀ h₂₀ h₃ t` from `normCanonCovec2 h₁₀ h₂₀ h₃ t` via `leftInvHam2`. -/
@[simp, grind =] theorem leftInvHam2_normCanonCovec2 (h₁₀ h₂₀ h₃ t : ℝ) :
    leftInvHam2 (normTraj2 h₁₀ h₂₀ h₃ t) (normCanonCovec2 h₁₀ h₂₀ h₃ t) =
      normCovec2 h₁₀ h₂₀ h₃ t :=
  leftInvHam2_canonCovec2 _ _
/-- `(normTraj2, normCanonCovec2)` solves `hamiltonian2_canonical_ode_iff`. -/
theorem hasDerivAt_normCanonCovec2_full (h₁₀ h₂₀ h₃ t : ℝ) :
    let q := normTraj2 h₁₀ h₂₀ h₃
    let p := normCanonCovec2 h₁₀ h₂₀ h₃
    let h := normCovec2 h₁₀ h₂₀ h₃ t
    HasDerivAt q (-h.1, h.2.1, (q t).2.1 * h.1 / 2 + (q t).1 * h.2.1 / 2 + h.2.2) t ∧
      HasDerivAt p (-(p t).2.2 * h.2.1 / 2, -(p t).2.2 * h.1 / 2, 0) t := by
  have hiff := hamiltonian2_canonical_ode_iff (q := normTraj2 h₁₀ h₂₀ h₃)
    (p := normCanonCovec2 h₁₀ h₂₀ h₃) (t := t)
  simp only [leftInvHam2_normCanonCovec2] at hiff
  exact hiff.mpr ⟨hasDerivAt_normTraj2 h₁₀ h₂₀ h₃ t, hasDerivAt_normCovec2 h₁₀ h₂₀ h₃ t⟩
/-- `normCanonCovec2 h₁₀ h₂₀ h₃` satisfies the canonical normal covector ODE. -/
theorem hasDerivAt_normCanonCovec2 (h₁₀ h₂₀ h₃ t : ℝ) :
    HasDerivAt (normCanonCovec2 h₁₀ h₂₀ h₃)
      (-(normCanonCovec2 h₁₀ h₂₀ h₃ t).2.2 * (normCovec2 h₁₀ h₂₀ h₃ t).2.1 / 2,
        -(normCanonCovec2 h₁₀ h₂₀ h₃ t).2.2 * (normCovec2 h₁₀ h₂₀ h₃ t).1 / 2, 0) t :=
  (hasDerivAt_normCanonCovec2_full h₁₀ h₂₀ h₃ t).2
/-- Full normal PMP condition along `(normTraj2 h₁₀ h₂₀ h₃, normCanonCovec2 h₁₀ h₂₀ h₃)`. -/
theorem normTraj2_pmp_extremal {h₁₀ h₂₀ h₃ : ℝ}
    (hunit : h₁₀ ^ 2 - h₂₀ ^ 2 - h₃ ^ 2 = 1) (hh₁₀ : h₁₀ < 0) (t : ℝ) :
    normCovec2 h₁₀ h₂₀ h₃ t ≠ 0 ∧ normCanonCovec2 h₁₀ h₂₀ h₃ t ≠ 0 ∧
      IsGreatest ((pontryagin2Norm (normCovec2 h₁₀ h₂₀ h₃ t)) '' controlSet2)
        (pontryagin2Norm (normCovec2 h₁₀ h₂₀ h₃ t) (normControl2 h₁₀ h₂₀ h₃ t)) := by
  have hcov : normCovec2 h₁₀ h₂₀ h₃ t ≠ 0 := fun h0 ↦
    (normCovec2_fst_neg hunit hh₁₀ t).ne (congrArg Prod.fst h0)
  refine ⟨hcov, fun hp ↦ hcov ?_, isGreatest_pontryagin2Norm_normCovec2 hunit hh₁₀ t⟩
  rw [← leftInvHam2_normCanonCovec2 h₁₀ h₂₀ h₃ t, hp, leftInvHam2_zero_right]
private lemma eq_of_deriv_sub {f g : ℝ → ℝ} (hd : ∀ t, HasDerivAt (fun s ↦ f s - g s) 0 t)
    (h0 : f 0 = g 0) (t : ℝ) : f t = g t := sub_eq_zero.mp <|
  (is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0).trans (sub_eq_zero.mpr h0)
private lemma exp_integrating_factor {g : ℝ → ℝ} {α : ℝ}
    (hg : ∀ s, HasDerivAt g (-α * g s) s) (t : ℝ) : g t * Real.exp (α * t) = g 0 := by
  have hd : ∀ s, HasDerivAt (fun τ ↦ g τ * Real.exp (α * τ)) 0 s := fun s ↦
    ((hg s).mul ((Real.hasDerivAt_exp (α * s)).comp s
      (((hasDerivAt_id s).const_mul α).congr_deriv (mul_one _)))).congr_deriv (by dsimp; ring)
  simpa using is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
/-- Uniqueness for the normal covector ODE `h₁' = -h₂ h₃`, `h₂' = -h₁ h₃`, `h₃' = 0`. -/
theorem eq_normCovec2_of_ode {h : ℝ → ℝ × ℝ × ℝ} {h₁₀ h₂₀ h₃ : ℝ}
    (hh : ∀ t : ℝ, HasDerivAt h (-(h t).2.1 * (h t).2.2, -(h t).1 * (h t).2.2, 0) t)
    (h0 : h 0 = (h₁₀, h₂₀, h₃)) (t : ℝ) : h t = normCovec2 h₁₀ h₂₀ h₃ t := by
  have hh3 : ∀ s, (h s).2.2 = h₃ := eq_of_deriv_sub
    (fun τ ↦ ((hasDerivAt_coord3 (hh τ)).2.2.sub_const h₃).congr_deriv rfl) (by simp [h0])
  have hsum : (h t).1 + (h t).2.1 = (h₁₀ + h₂₀) * Real.exp (-(h₃ * t)) := by
    have hp : ((h t).1 + (h t).2.1) * Real.exp (h₃ * t) = h₁₀ + h₂₀ := by
      simpa [h0] using exp_integrating_factor (g := fun s ↦ (h s).1 + (h s).2.1) (α := h₃)
        (fun s ↦ ((hasDerivAt_coord3 (hh s)).1.add (hasDerivAt_coord3 (hh s)).2.1).congr_deriv
          (by rw [hh3 s]; ring)) t
    rw [← hp, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hdiff : (h t).1 - (h t).2.1 = (h₁₀ - h₂₀) * Real.exp (h₃ * t) := by
    have hm : ((h t).1 - (h t).2.1) * Real.exp (-h₃ * t) = h₁₀ - h₂₀ := by
      simpa [h0] using exp_integrating_factor (g := fun s ↦ (h s).1 - (h s).2.1) (α := -h₃)
        (fun s ↦ ((hasDerivAt_coord3 (hh s)).1.sub (hasDerivAt_coord3 (hh s)).2.1).congr_deriv
          (by rw [hh3 s]; ring)) t
    rw [← hm, mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  rw [normCovec2_def]; dsimp only; rw [Real.cosh_eq, Real.sinh_eq]
  exact Prod.ext (by linear_combination (1 / 2) * hsum + (1 / 2) * hdiff)
    (Prod.ext (by linear_combination (1 / 2) * hsum - (1 / 2) * hdiff) (hh3 t))
private lemma abnCovec2_eq_normCovec2 (h₂₀ h₃ t : ℝ) :
    abnCovec2 h₂₀ h₃ t = normCovec2 (-√(h₂₀ ^ 2 + h₃ ^ 2)) h₂₀ h₃ t := by
  by_cases hh₃ : h₃ = 0
  · subst hh₃; simp
  · rw [abnCovec2_eq_cosh_of_ne_zero h₂₀ hh₃ t, normCovec2_def]; dsimp only
    set C := Real.arsinh (h₂₀ / h₃)
    have h1 : |h₃| * Real.cosh C = √(h₂₀ ^ 2 + h₃ ^ 2) := abs_mul_cosh_arsinh_div h₂₀ hh₃
    rw [Real.cosh_add, Real.sinh_add, Real.sinh_arsinh]
    rcases lt_or_gt_of_ne hh₃ with h | h <;>
      simp only [abs_of_neg, abs_of_pos, h, show -h₃ * t = -(h₃ * t) by ring,
        Real.cosh_neg, Real.sinh_neg] at h1 ⊢ <;>
      ext <;> dsimp <;> field_simp [hh₃]
    · linear_combination -Real.cosh (h₃ * t) * h1
    · linear_combination Real.sinh (h₃ * t) * h1
    · linear_combination -Real.cosh (h₃ * t) * h1
    · linear_combination Real.sinh (h₃ * t) * h1
/-- Uniqueness for the abnormal covector ODE `h₁' = -h₃ h₂`, `h₂' = -h₃ h₁`, `h₃' = 0`. -/
theorem eq_abnCovec2_of_ode {h : ℝ → ℝ × ℝ × ℝ} {h₂₀ h₃ : ℝ}
    (hh : ∀ t : ℝ, HasDerivAt h (-(h t).2.2 * (h t).2.1, -(h t).2.2 * (h t).1, 0) t)
    (h0 : h 0 = (-√(h₂₀ ^ 2 + h₃ ^ 2), h₂₀, h₃)) (t : ℝ) : h t = abnCovec2 h₂₀ h₃ t := by
  rw [eq_normCovec2_of_ode (fun s ↦ (hh s).congr_deriv (by ext <;> ring)) h0 t,
    abnCovec2_eq_normCovec2]
/-- Uniqueness of solutions to `q' = frameEquiv12 q u` from matching initial states. -/
theorem eq_of_hasDerivAt_frameEquiv12_second {q₁ q₂ u : ℝ → ℝ × ℝ × ℝ}
    (hq₁ : ∀ t : ℝ, HasDerivAt q₁ (frameEquiv12 (q₁ t) (u t)) t)
    (hq₂ : ∀ t : ℝ, HasDerivAt q₂ (frameEquiv12 (q₂ t) (u t)) t)
    (h0 : q₁ 0 = q₂ 0) (t : ℝ) : q₁ t = q₂ t := by
  have h1 := eq_of_deriv_sub (fun τ ↦ ((hasDerivAt_coord3 (hq₁ τ)).1.sub
    (hasDerivAt_coord3 (hq₂ τ)).1).congr_deriv (by simp)) (by simp [h0])
  have h2 := eq_of_deriv_sub (fun τ ↦ ((hasDerivAt_coord3 (hq₁ τ)).2.1.sub
    (hasDerivAt_coord3 (hq₂ τ)).2.1).congr_deriv (by simp)) (by simp [h0])
  exact Prod.ext (h1 t) (Prod.ext (h2 t) (eq_of_deriv_sub (fun τ ↦
    ((hasDerivAt_coord3 (hq₁ τ)).2.2.sub (hasDerivAt_coord3 (hq₂ τ)).2.2).congr_deriv
      (by simp [h1 τ, h2 τ])) (by simp [h0]) t))
/-- Uniqueness for the normal state ODE `q' = frameEquiv12 q (normControl2 h₁₀ h₂₀ h₃ t)`. -/
theorem eq_normTraj2_of_ode {q : ℝ → ℝ × ℝ × ℝ} {h₁₀ h₂₀ h₃ : ℝ}
    (hq : ∀ t : ℝ, HasDerivAt q (frameEquiv12 (q t) (normControl2 h₁₀ h₂₀ h₃ t)) t)
    (h0 : q 0 = (0, 0, 0)) (t : ℝ) : q t = normTraj2 h₁₀ h₂₀ h₃ t :=
  eq_of_hasDerivAt_frameEquiv12_second hq (hasDerivAt_normTraj2 h₁₀ h₂₀ h₃)
    (h0.trans (normTraj2_zero h₁₀ h₂₀ h₃).symm) t
/-- Uniqueness for the abnormal state ODE `q' = frameEquiv12 q (abnControl2 h₂₀ h₃ t)`. -/
theorem eq_abnTraj2_of_ode {q : ℝ → ℝ × ℝ × ℝ} {h₂₀ h₃ : ℝ}
    (hq : ∀ t : ℝ, HasDerivAt q (frameEquiv12 (q t) (abnControl2 h₂₀ h₃ t)) t)
    (h0 : q 0 = (0, 0, 0)) (t : ℝ) : q t = abnTraj2 h₂₀ h₃ t :=
  eq_of_hasDerivAt_frameEquiv12_second hq (hasDerivAt_abnTraj2 h₂₀ h₃)
    (h0.trans (abnTraj2_zero h₂₀ h₃).symm) t

end NormalPMP

end Papers.arxiv_2407_07379
end
