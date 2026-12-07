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

public import Papers.arxiv_2407_07379.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# First Lorentzian Problem on the Heisenberg Group

Formalization of Section 2 ("Первая задача") of I. A. Galyaev and Yu. L. Sachkov, *Lorentzian
problems on the Heisenberg group*, `arXiv:2407.07379`: coordinate control system, left-invariant
Hamiltonians, abnormal (`ν = 0`) and normal (`ν = -1`) Pontryagin Maximum Principle classifications
and explicit extremals, global controllability, closed admissible curves of positive Lorentzian
length, infinite Lorentzian distance, and non-existence of maximizers.

## Main declarations

In `namespace Papers.arxiv_2407_07379`:

* `hasDerivAt_controlSys1_iff`, `leftInvHam1`, `leftInvHam1Equiv`, `pontryagin1`,
  `pontryagin1Abn`, `pontryagin1Norm`.
* `hasDerivAt_leftInvHam1_of_adjoint`, `isGreatest_pontryagin1Abn_case2`,
  `pontryagin1Abn_eq_zero_iff_case2`, `not_bddAbove_pontryagin1Abn_case4`, `abnControl1`,
  `abnCovec1`, `abnTraj1`, `isAdmissible1_abnTraj1`, `lorentzianLength1_abnTraj1`.
* `not_bddAbove_pontryagin1Norm_region1`, `not_bddAbove_pontryagin1Norm_region2`,
  `not_bddAbove_pontryagin1Norm_region3`, `pontryagin1Norm_eq_zero_iff_region4_eq_one`,
  `hamiltonian1`, `normControl1`, `normCovec1`, `normTraj1`, `isAdmissible1_normTraj1`,
  `lorentzianLength1_normTraj1`.
* `global_controllability_first`, `reachableSet1_eq_univ`, `exists_closed_admissible1_pos_length`,
  `lorentzianDist1_eq_top`, `not_exists_isLorentzianMaximizer1`.

## Source correspondence

* `main.tex` (`arXiv:2407.07379`):
  - Subsection 2.1 (lines 113–160): `hasDerivAt_controlSys1_iff`, `leftInvHam1`,
    `leftInvHam1Equiv`, `pair_frameEquiv12_eq_leftInvHam1`, `pontryagin1`, `pontryagin1Abn`,
    `pontryagin1Norm`.
  - Subsection 2.2 (lines 162–265): `hasDerivAt_leftInvHam1_of_adjoint`,
    `abs_mul_add_abs_mul_le_first`, `pontryagin1Abn_case1`, `isGreatest_pontryagin1Abn_case2`,
    `pontryagin1Abn_eq_zero_iff_case2`, `eq_unit_horiz_of_pontryagin1Abn_max_case2`,
    `pontryagin1Abn_neg_case3`, `not_exists_isGreatest_pontryagin1Abn_sdiff_zero_case3`,
    `tendsto_pontryagin1Abn_case4`, `not_bddAbove_pontryagin1Abn_case4`, `abnControl1`, `abnCovec1`,
    `abnTraj1`, `isAdmissible1_abnTraj1`, `lorentzianLength1_abnTraj1`.
  - Subsection 2.3 (lines 267–374): `not_bddAbove_pontryagin1Norm_region1`,
    `not_bddAbove_pontryagin1Norm_region2`, `not_bddAbove_pontryagin1Norm_region3`,
    `pontryagin1Norm_eq_zero_iff_region4_eq_one`, `eq_of_pontryagin1Norm_max_unit_speed1`,
    `hamiltonian1`, `hamiltonian1_const_of_ode`, `normControl1`, `normCovec1`, `normTraj1`,
    `isAdmissible1_normTraj1`, `lorentzianLength1_normTraj1`.
  - Subsection 2.4 (lines 376–391): Theorem 1 (`global_controllability_first`,
    `reachableSet1_eq_univ`), Corollary 1 (`exists_closed_admissible1_pos_length`), Corollary 2
    (`lorentzianDist1_eq_top`, `not_exists_isLorentzianMaximizer1`).

## Formalization Notes

* Subsection 2.1, line 145: writes `+ ν √(u₃² - u₁² - u₂²)` with `ν ≤ 0`,
  whereas line 157 and line 270 (`ν = -1`) use `- ν √(u₃² - u₁² - u₂²)` so that normal
  maximizers yield `+ √(u₃² - u₁² - u₂²)` (`pontryagin1_pos_nu_sign_witness`).
* Subsection 2.2, line 240: the displayed vertical ODE omits `1 / 2` on the horizontal drift terms,
  whereas Eq. (6) (line 139) and `z(t) = (t + \sin t) / 2` (line 257) include `1 / 2`
  (`hasDerivAt_abnTraj1`).
* Subsection 2.2, line 250: the polar-angle substitution writes `h₃ = 1` in `θ = h₃ t + θ₀`, whereas
  maximization in Region 2 requires `h₃ < 0` (`h₃ = -1`, `θ(t) = θ₀ - t`), matching the integrated
  trajectory on lines 255–257 (`not_bddAbove_pontryagin1Abn_h3_pos_one`).
* Subsection 2.3, lines 312–313 and 324: in Region 4 at `R = √(h₃² - h₁² - h₂²) = 1`, lines 312–313
  write `√(h₁² + h₂² - h₃²)` and `max h_u = √(h₁² + h₂² - h₃²) + 1`, and line 324 writes
  `h₁² + h₂² - h₃² = 1` and `H = 1 / 2`; the parameterization on line 342 satisfies
  `h₃² - h₁² - h₂² = 1` (`h₁² + h₂² - h₃² = -1`), `H = -1 / 2`, and `max_{u ∈ U} h_u⁻¹ = 0`
  (`normMax1_discrepancy_witness`, `hamiltonian1_normCovec1`).
-/

public section
noncomputable section
namespace Papers.arxiv_2407_07379
open Filter MeasureTheory Set Topology Heisenberg
open scoped ENNReal NNReal

private lemma hasDerivAt_prod3_iff {f : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ} :
    HasDerivAt f v t ↔
      HasDerivAt (fun s ↦ (f s).1) v.1 t ∧ HasDerivAt (fun s ↦ (f s).2.1) v.2.1 t ∧
        HasDerivAt (fun s ↦ (f s).2.2) v.2.2 t := by
  let p1 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let p2 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let p3 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  exact ⟨fun hf ↦ ⟨p1.hasFDerivAt.comp_hasDerivAt t hf, p2.hasFDerivAt.comp_hasDerivAt t hf,
    p3.hasFDerivAt.comp_hasDerivAt t hf⟩, fun ⟨h1, h2, h3⟩ ↦ h1.prodMk (h2.prodMk h3)⟩

private lemma not_bddAbove_controlSet1_of_ray {f : ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ × ℝ} {c : ℝ}
    (hc : 0 < c) (hmem : ∀ k ≥ (0 : ℝ), u k ∈ controlSet1)
    (hle : ∀ k ≥ (0 : ℝ), k * c ≤ f (u k)) : ¬ BddAbove (f '' controlSet1) := by
  rintro ⟨M, hM⟩
  let k : ℝ := max 0 ((M + 1) / c)
  have hk0 : 0 ≤ k := le_max_left _ _
  have h2 : M + 1 ≤ k * c := ((div_mul_cancel₀ (M + 1) hc.ne').symm).trans_le
    (mul_le_mul_of_nonneg_right (le_max_right 0 _) hc.le)
  linarith [hM ⟨u k, hmem k hk0, rfl⟩, hle k hk0]

private lemma lorentzMetric1_deriv_eq_quad {γ u : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (hd : HasDerivAt γ (frameEquiv12 (γ t) (u t)) t) :
    lorentzMetric1 (γ t) (deriv γ t) (deriv γ t) = lorentzQuad1 (u t) := by
  have hm := lorentzMetric1_apply (γ t) (frameEquiv12 (γ t) (u t)) (frameEquiv12 (γ t) (u t))
  rw [LinearEquiv.symm_apply_apply, lorentzBilin1_self] at hm
  exact (congrArg (fun v : ℝ × ℝ × ℝ ↦ lorentzMetric1 (γ t) v v) hd.deriv).trans hm

/-! ### 1. Coordinate Control System, Left-Invariant Hamiltonians, and Pontryagin Functions -/

section ProblemSetup1
/-- Coordinate ODE characterization of `\dot{q} = u₁ X₁(q) + u₂ X₂(q) + u₃ X₃(q)`. -/
theorem hasDerivAt_controlSys1_iff {q : ℝ → ℝ × ℝ × ℝ} {u : ℝ × ℝ × ℝ} {t : ℝ} :
    HasDerivAt q (frameEquiv12 (q t) u) t ↔
      HasDerivAt (fun s ↦ (q s).1) u.1 t ∧ HasDerivAt (fun s ↦ (q s).2.1) u.2.1 t ∧
        HasDerivAt (fun s ↦ (q s).2.2) (-(q t).2.1 * u.1 / 2 + (q t).1 * u.2.1 / 2 + u.2.2) t := by
  rw [hasDerivAt_prod3_iff, frameEquiv12_fst, frameEquiv12_snd_fst, frameEquiv12_snd_snd]
/-- Map sending state `q = (x, y, z)` and canonical covector `p = (a, b, c)` to the left-invariant
Hamiltonians `(h₁, h₂, h₃) = (a - c y / 2, b + c x / 2, c)`. -/
def leftInvHam1 (q p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 - p.2.2 * q.2.1 / 2, p.2.1 + p.2.2 * q.1 / 2, p.2.2)
lemma leftInvHam1_def (q p : ℝ × ℝ × ℝ) :
    leftInvHam1 q p = (p.1 - p.2.2 * q.2.1 / 2, p.2.1 + p.2.2 * q.1 / 2, p.2.2) := by rfl
@[simp, grind =] lemma leftInvHam1_fst (q p : ℝ × ℝ × ℝ) :
    (leftInvHam1 q p).1 = p.1 - p.2.2 * q.2.1 / 2 := by rfl
@[simp, grind =] lemma leftInvHam1_snd_fst (q p : ℝ × ℝ × ℝ) :
    (leftInvHam1 q p).2.1 = p.2.1 + p.2.2 * q.1 / 2 := by rfl
@[simp, grind =] lemma leftInvHam1_snd_snd (q p : ℝ × ℝ × ℝ) : (leftInvHam1 q p).2.2 = p.2.2 := by
  rfl
/-- Linear isomorphism at fixed state `q` between canonical covectors `p` and left-invariant
Hamiltonians `h`. -/
def leftInvHam1Equiv (q : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun := leftInvHam1 q
  invFun h := (h.1 + h.2.2 * q.2.1 / 2, h.2.1 - h.2.2 * q.1 / 2, h.2.2)
  map_add' _ _ := by ext <;> simp [leftInvHam1_def] <;> ring
  map_smul' _ _ := by ext <;> simp [leftInvHam1_def] <;> ring
  left_inv _ := by ext <;> simp [leftInvHam1_def]
  right_inv _ := by ext <;> simp [leftInvHam1_def]
lemma leftInvHam1Equiv_def (q p : ℝ × ℝ × ℝ) : leftInvHam1Equiv q p = leftInvHam1 q p := by rfl
lemma leftInvHam1Equiv_symm_def (q h : ℝ × ℝ × ℝ) :
    (leftInvHam1Equiv q).symm h = (h.1 + h.2.2 * q.2.1 / 2, h.2.1 - h.2.2 * q.1 / 2, h.2.2) := by
  rfl
@[simp, grind =] lemma leftInvHam1Equiv_apply (q p : ℝ × ℝ × ℝ) :
    leftInvHam1Equiv q p = leftInvHam1 q p := by rfl
@[simp, grind =] lemma leftInvHam1Equiv_symm_fst (q h : ℝ × ℝ × ℝ) :
    ((leftInvHam1Equiv q).symm h).1 = h.1 + h.2.2 * q.2.1 / 2 := by rfl
@[simp, grind =] lemma leftInvHam1Equiv_symm_snd_fst (q h : ℝ × ℝ × ℝ) :
    ((leftInvHam1Equiv q).symm h).2.1 = h.2.1 - h.2.2 * q.1 / 2 := by rfl
@[simp, grind =] lemma leftInvHam1Equiv_symm_snd_snd (q h : ℝ × ℝ × ℝ) :
    ((leftInvHam1Equiv q).symm h).2.2 = h.2.2 := by rfl
/-- Pairing identity `h₁ = ⟨p, X₁(q)⟩`. -/
theorem leftInvHam1_fst_eq_pair_vecX (q p : ℝ × ℝ × ℝ) :
    (leftInvHam1 q p).1 = p.1 * (vecX q).1 + p.2.1 * (vecX q).2.1 + p.2.2 * (vecX q).2.2 := by
  rw [leftInvHam1_fst, vecX_def]; ring
/-- Pairing identity `h₂ = ⟨p, X₂(q)⟩`. -/
theorem leftInvHam1_snd_fst_eq_pair_vecY (q p : ℝ × ℝ × ℝ) :
    (leftInvHam1 q p).2.1 = p.1 * (vecY q).1 + p.2.1 * (vecY q).2.1 + p.2.2 * (vecY q).2.2 := by
  rw [leftInvHam1_snd_fst, vecY_def]; ring
/-- Pairing identity `h₃ = ⟨p, X₃(q)⟩`. -/
theorem leftInvHam1_snd_snd_eq_pair_vecT (q p : ℝ × ℝ × ℝ) :
    (leftInvHam1 q p).2.2 = p.1 * (vecT q).1 + p.2.1 * (vecT q).2.1 + p.2.2 * (vecT q).2.2 := by
  rw [leftInvHam1_snd_snd, vecT_def]; ring
/-- Canonical pairing `⟨p, u₁ X₁(q) + u₂ X₂(q) + u₃ X₃(q)⟩ = u₁ h₁ + u₂ h₂ + u₃ h₃`. -/
theorem pair_frameEquiv12_eq_leftInvHam1 (q p u : ℝ × ℝ × ℝ) :
    p.1 * (frameEquiv12 q u).1 + p.2.1 * (frameEquiv12 q u).2.1 + p.2.2 * (frameEquiv12 q u).2.2 =
      u.1 * (leftInvHam1 q p).1 + u.2.1 * (leftInvHam1 q p).2.1 +
        u.2.2 * (leftInvHam1 q p).2.2 := by
  simp only [frameEquiv12_fst, frameEquiv12_snd_fst, frameEquiv12_snd_snd,
    leftInvHam1_fst, leftInvHam1_snd_fst, leftInvHam1_snd_snd]; ring
/-- Pontryagin function `h_u^ν = u₁ h₁ + u₂ h₂ + u₃ h₃ - ν √(u₃² - u₁² - u₂²)`. -/
def pontryagin1 (ν : ℝ) (h u : ℝ × ℝ × ℝ) : ℝ :=
  u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 - ν * √(u.2.2 ^ 2 - u.1 ^ 2 - u.2.1 ^ 2)
lemma pontryagin1_def (ν : ℝ) (h u : ℝ × ℝ × ℝ) :
    pontryagin1 ν h u =
      u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 - ν * √(u.2.2 ^ 2 - u.1 ^ 2 - u.2.1 ^ 2) := by rfl
/-- Abnormal Pontryagin function `h_u⁰ = u₁ h₁ + u₂ h₂ + u₃ h₃` (`ν = 0`). -/
def pontryagin1Abn (h u : ℝ × ℝ × ℝ) : ℝ := u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2
lemma pontryagin1Abn_def (h u : ℝ × ℝ × ℝ) :
    pontryagin1Abn h u = u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 := by rfl
@[simp, grind =] theorem pontryagin1_zero (h u : ℝ × ℝ × ℝ) :
    pontryagin1 0 h u = pontryagin1Abn h u := by simp [pontryagin1_def, pontryagin1Abn_def]
@[simp, grind =] lemma pontryagin1Abn_zero_right (h : ℝ × ℝ × ℝ) : pontryagin1Abn h 0 = 0 := by
  simp [pontryagin1Abn_def]
/-- Normal Pontryagin function `h_u⁻¹ = u₁ h₁ + u₂ h₂ + u₃ h₃ + √(u₃² - u₁² - u₂²)` (`ν = -1`). -/
def pontryagin1Norm (h u : ℝ × ℝ × ℝ) : ℝ := pontryagin1 (-1) h u
lemma pontryagin1Norm_def (h u : ℝ × ℝ × ℝ) : pontryagin1Norm h u = pontryagin1 (-1) h u := by rfl
lemma pontryagin1Norm_eq (h u : ℝ × ℝ × ℝ) :
    pontryagin1Norm h u =
      u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 + √(u.2.2 ^ 2 - u.1 ^ 2 - u.2.1 ^ 2) := by
  rw [pontryagin1Norm_def, pontryagin1_def]; ring
@[simp, grind =] lemma pontryagin1Norm_zero_right (h : ℝ × ℝ × ℝ) : pontryagin1Norm h 0 = 0 := by
  simp [pontryagin1Norm_eq]
/-- Pointwise comparison `pontryagin1Abn h u ≤ pontryagin1Norm h u`. -/
theorem pontryagin1Abn_le_pontryagin1Norm (h u : ℝ × ℝ × ℝ) :
    pontryagin1Abn h u ≤ pontryagin1Norm h u := by
  rw [pontryagin1Abn_def, pontryagin1Norm_eq]
  linarith [Real.sqrt_nonneg (u.2.2 ^ 2 - u.1 ^ 2 - u.2.1 ^ 2)]
end ProblemSetup1

/-! ### 2. Abnormal Case of Pontryagin's Maximum Principle (`ν = 0`) -/

section AbnormalPMP1
/-- Negative state gradient `-∂h_u^ν / ∂q` equals `(-c u₂ / 2, c u₁ / 2, 0)` for every `ν`. -/
theorem neg_grad_pontryagin1_eq_adjoint1 (ν : ℝ) (q p u : ℝ × ℝ × ℝ) :
    (-fderiv ℝ (fun q' ↦ pontryagin1 ν (leftInvHam1 q' p) u) q (1, 0, 0),
     -fderiv ℝ (fun q' ↦ pontryagin1 ν (leftInvHam1 q' p) u) q (0, 1, 0),
     -fderiv ℝ (fun q' ↦ pontryagin1 ν (leftInvHam1 q' p) u) q (0, 0, 1)) =
      (-p.2.2 * u.2.1 / 2, p.2.2 * u.1 / 2, 0) := by
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (u.2.1 * p.2.2 / 2) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) - (u.1 * p.2.2 / 2) •
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hfun : (fun q' ↦ pontryagin1 ν (leftInvHam1 q' p) u) = fun q' ↦
      L q' + (u.1 * p.1 + u.2.1 * p.2.1 + u.2.2 * p.2.2 -
        ν * √(u.2.2 ^ 2 - u.1 ^ 2 - u.2.1 ^ 2)) := by
    funext q'; simp [L, pontryagin1_def, leftInvHam1_def]; ring
  rw [hfun, (L.hasFDerivAt.add_const _).fderiv]; ext <;> simp [L] <;> ring
/-- Along any state curve solving Eq. (6) and canonical covector curve solving
`a' = -c u₂ / 2`, `b' = c u₁ / 2`, `c' = 0`, `h(t) = leftInvHam1 (q t) (p t)` satisfies
`h₁' = -h₃ u₂`, `h₂' = h₃ u₁`, `h₃' = 0`. -/
theorem hasDerivAt_leftInvHam1_of_adjoint {q p : ℝ → ℝ × ℝ × ℝ} {u : ℝ × ℝ × ℝ} {t : ℝ}
    (hq : HasDerivAt q (frameEquiv12 (q t) u) t)
    (hp : HasDerivAt p (-(p t).2.2 * u.2.1 / 2, (p t).2.2 * u.1 / 2, 0) t) :
    HasDerivAt (fun s ↦ leftInvHam1 (q s) (p s))
      (-(leftInvHam1 (q t) (p t)).2.2 * u.2.1, (leftInvHam1 (q t) (p t)).2.2 * u.1, 0) t := by
  obtain ⟨hq1, hq2, _⟩ := hasDerivAt_controlSys1_iff.mp hq
  obtain ⟨hp1, hp2, hp3⟩ := hasDerivAt_prod3_iff.mp hp
  rw [hasDerivAt_prod3_iff]; refine ⟨?_, ?_, hp3⟩
  · exact (hp1.fun_sub ((hp3.fun_mul hq2).div_const 2)).congr_deriv
      (by dsimp; rw [leftInvHam1_snd_snd]; ring)
  · exact (hp2.fun_add ((hp3.fun_mul hq1).div_const 2)).congr_deriv
      (by dsimp; rw [leftInvHam1_snd_snd]; ring)
/-- Cauchy--Schwarz bound `|u₁ h₁| + |u₂ h₂| ≤ |u₃ h₃|` for `u ∈ controlSet1` and nonspacelike
`h` (`h₁² + h₂² - h₃² ≤ 0`). -/
theorem abs_mul_add_abs_mul_le_first {h u : ℝ × ℝ × ℝ} (hu : u ∈ controlSet1)
    (hh : h.1 ^ 2 + h.2.1 ^ 2 - h.2.2 ^ 2 ≤ 0) :
    |u.1 * h.1| + |u.2.1 * h.2.1| ≤ |u.2.2 * h.2.2| := by
  have hu_sq : u.1 ^ 2 + u.2.1 ^ 2 ≤ u.2.2 ^ 2 := by linarith [(mem_controlSet1_iff.mp hu).1]
  have hprod : |u.1 * h.1| * |u.2.1 * h.2.1| = |u.1 * h.2.1| * |u.2.1 * h.1| := by
    simp only [abs_mul]; ring
  have sm (x y : ℝ) : |x * y| ^ 2 = x ^ 2 * y ^ 2 := by rw [sq_abs]; ring
  have hsq : (|u.1 * h.1| + |u.2.1 * h.2.1|) ^ 2 ≤ |u.2.2 * h.2.2| ^ 2 := by
    nlinarith [sm u.1 h.1, sm u.2.1 h.2.1, sm u.1 h.2.1, sm u.2.1 h.1, sm u.2.2 h.2.2,
      sq_nonneg (|u.1 * h.2.1| - |u.2.1 * h.1|), sq_nonneg u.1, sq_nonneg u.2.1,
      sq_nonneg h.1, sq_nonneg h.2.1]
  nlinarith [abs_nonneg (u.1 * h.1), abs_nonneg (u.2.1 * h.2.1), abs_nonneg (u.2.2 * h.2.2)]
/-- When `0 < h₃`, `pontryagin1Abn h` is unbounded above on `controlSet1` along `(0, 0, k)`. -/
theorem not_bddAbove_pontryagin1Abn_of_pos_snd_snd {h : ℝ × ℝ × ℝ} (hh3 : 0 < h.2.2) :
    ¬ BddAbove ((pontryagin1Abn h) '' controlSet1) :=
  not_bddAbove_controlSet1_of_ray (u := fun k ↦ (0, 0, k)) hh3
    (fun k hk ↦ mem_controlSet1_iff.mpr ⟨by nlinarith, hk⟩) (fun _ _ ↦ by simp [pontryagin1Abn_def])
/-- Abnormal Case 1 (`h₁² + h₂² - h₃² ≤ 0` and `0 ≤ h₃`): either `0 < h₃` and `pontryagin1Abn h`
is unbounded above on `controlSet1`, or `h = (0, 0, 0)`. -/
theorem pontryagin1Abn_case1 {h : ℝ × ℝ × ℝ}
    (hh_quad : h.1 ^ 2 + h.2.1 ^ 2 - h.2.2 ^ 2 ≤ 0) (hh3 : 0 ≤ h.2.2) :
    (0 < h.2.2 ∧ ¬ BddAbove ((pontryagin1Abn h) '' controlSet1)) ∨ h = (0, 0, 0) := by
  rcases eq_or_lt_of_le hh3 with h0 | hpos
  · exact Or.inr (Prod.ext (by nlinarith [sq_nonneg h.2.1])
      (Prod.ext (by nlinarith [sq_nonneg h.1]) h0.symm))
  · exact Or.inl ⟨hpos, not_bddAbove_pontryagin1Abn_of_pos_snd_snd hpos⟩
private lemma pontryagin1Abn_quad_identity {h u : ℝ × ℝ × ℝ} (k : ℝ) (hk : u.2.2 = -k * h.2.2) :
    2 * k * pontryagin1Abn h u =
      (u.1 ^ 2 + u.2.1 ^ 2 - u.2.2 ^ 2) + k ^ 2 * (h.1 ^ 2 + h.2.1 ^ 2 - h.2.2 ^ 2) -
        (u.1 - k * h.1) ^ 2 - (u.2.1 - k * h.2.1) ^ 2 := by rw [pontryagin1Abn_def, hk]; ring
/-- Abnormal Case 2 (`h₁² + h₂² - h₃² = 0` and `h₃ < 0`): `0` is the greatest value of
`pontryagin1Abn h` on `controlSet1`. -/
theorem isGreatest_pontryagin1Abn_case2 {h : ℝ × ℝ × ℝ}
    (hh_quad : h.1 ^ 2 + h.2.1 ^ 2 - h.2.2 ^ 2 = 0) (hh3 : h.2.2 < 0) :
    IsGreatest ((pontryagin1Abn h) '' controlSet1) 0 := by
  refine ⟨⟨0, zero_mem_controlSet1, pontryagin1Abn_zero_right h⟩, fun _ ⟨u, hu, hfu⟩ ↦ ?_⟩
  have habs := abs_mul_add_abs_mul_le_first hu hh_quad.le
  have h3_abs : |u.2.2 * h.2.2| = -(u.2.2 * h.2.2) :=
    abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (mem_controlSet1_iff.mp hu).2 hh3.le)
  rw [← hfu, pontryagin1Abn_def]; linarith [le_abs_self (u.1 * h.1), le_abs_self (u.2.1 * h.2.1)]
/-- Abnormal Case 2 maximizer characterization: for `u ∈ controlSet1`, `pontryagin1Abn h u = 0`
iff `u = (k h₁, k h₂, -k h₃)` for some `k ≥ 0`. -/
theorem pontryagin1Abn_eq_zero_iff_case2 {h u : ℝ × ℝ × ℝ}
    (hh_quad : h.1 ^ 2 + h.2.1 ^ 2 - h.2.2 ^ 2 = 0) (hh3 : h.2.2 < 0) (hu : u ∈ controlSet1) :
    pontryagin1Abn h u = 0 ↔ ∃ k ≥ 0, u = (k * h.1, k * h.2.1, -k * h.2.2) := by
  refine ⟨fun hmax ↦ ?_, fun ⟨k, _, hk⟩ ↦ by
    rw [hk, pontryagin1Abn_def]; linear_combination k * hh_quad⟩
  obtain ⟨hu_quad, hu3⟩ := mem_controlSet1_iff.mp hu
  let k : ℝ := u.2.2 / (-h.2.2)
  have hk_eq : u.2.2 = -k * h.2.2 := by dsimp [k]; rw [div_neg, neg_neg, div_mul_cancel₀ _ hh3.ne]
  have hid := pontryagin1Abn_quad_identity (h := h) (u := u) k hk_eq
  rw [hmax, hh_quad, mul_zero, mul_zero, add_zero] at hid
  exact ⟨k, div_nonneg hu3 (by linarith),
    Prod.ext (by nlinarith [sq_nonneg (u.2.1 - k * h.2.1)])
      (Prod.ext (by nlinarith [sq_nonneg (u.1 - k * h.1)]) hk_eq)⟩
/-- Under unit horizontal normalization `u₁² + u₂² = 1`, the unique Abnormal Case 2 maximizer is
`u = (h₁ / √(h₁² + h₂²), h₂ / √(h₁² + h₂²), 1)`. -/
theorem eq_unit_horiz_of_pontryagin1Abn_max_case2 {h u : ℝ × ℝ × ℝ}
    (hh_quad : h.1 ^ 2 + h.2.1 ^ 2 - h.2.2 ^ 2 = 0) (hh3 : h.2.2 < 0)
    (hu : u ∈ controlSet1) (hmax : pontryagin1Abn h u = 0) (hunit : u.1 ^ 2 + u.2.1 ^ 2 = 1) :
    u = (h.1 / √(h.1 ^ 2 + h.2.1 ^ 2), h.2.1 / √(h.1 ^ 2 + h.2.1 ^ 2), 1) := by
  obtain ⟨k, hk, rfl⟩ := (pontryagin1Abn_eq_zero_iff_case2 hh_quad hh3 hu).mp hmax
  have hsq : h.1 ^ 2 + h.2.1 ^ 2 = (-h.2.2) ^ 2 := by linarith
  have hsqrt : √(h.1 ^ 2 + h.2.1 ^ 2) = -h.2.2 := by rw [hsq, Real.sqrt_sq (by linarith)]
  have hk_sq : (k * (-h.2.2)) ^ 2 = 1 := by linear_combination hunit - k ^ 2 * hsq
  have hk_prod : k * (-h.2.2) = 1 := by nlinarith [mul_nonneg hk (show 0 ≤ -h.2.2 by linarith)]
  rw [hsqrt, eq_div_of_mul_eq (by linarith) hk_prod]; ext <;> simp <;> field_simp [hh3.ne]
/-- Abnormal Case 3 (`h₁² + h₂² - h₃² < 0` and `h₃ < 0`): `pontryagin1Abn h u < 0` for every
nonzero `u ∈ controlSet1`. -/
theorem pontryagin1Abn_neg_case3 {h u : ℝ × ℝ × ℝ}
    (hh_quad : h.1 ^ 2 + h.2.1 ^ 2 - h.2.2 ^ 2 < 0) (hh3 : h.2.2 < 0)
    (hu : u ∈ controlSet1) (hu0 : u ≠ 0) : pontryagin1Abn h u < 0 := by
  obtain ⟨hu_quad, hu3⟩ := mem_controlSet1_iff.mp hu
  have hu3_pos : 0 < u.2.2 := (eq_or_lt_of_le hu3).resolve_left fun h0 ↦ hu0 <|
    Prod.ext (show u.1 = 0 by nlinarith [sq_nonneg u.2.1])
      (Prod.ext (show u.2.1 = 0 by nlinarith [sq_nonneg u.1]) h0.symm)
  let k : ℝ := u.2.2 / (-h.2.2)
  have hk_pos : 0 < k := div_pos hu3_pos (by linarith)
  have hk_eq : u.2.2 = -k * h.2.2 := by dsimp [k]; rw [div_neg, neg_neg, div_mul_cancel₀ _ hh3.ne]
  have hid := pontryagin1Abn_quad_identity (h := h) (u := u) k hk_eq
  nlinarith [sq_pos_of_pos hk_pos, sq_nonneg (u.1 - k * h.1), sq_nonneg (u.2.1 - k * h.2.1)]
/-- Abnormal Case 3: on `controlSet1`, `0` is the greatest value of `pontryagin1Abn h` and is
attained uniquely at `u = 0`. -/
theorem isGreatest_pontryagin1Abn_case3 {h : ℝ × ℝ × ℝ}
    (hh_quad : h.1 ^ 2 + h.2.1 ^ 2 - h.2.2 ^ 2 < 0) (hh3 : h.2.2 < 0) :
    IsGreatest ((pontryagin1Abn h) '' controlSet1) 0 ∧
      ∀ u ∈ controlSet1, pontryagin1Abn h u = 0 ↔ u = 0 :=
  ⟨⟨⟨0, zero_mem_controlSet1, pontryagin1Abn_zero_right h⟩, fun _ ⟨u, hu, hfu⟩ ↦
    hfu ▸ if hu0 : u = 0 then by rw [hu0, pontryagin1Abn_zero_right]
      else (pontryagin1Abn_neg_case3 hh_quad hh3 hu hu0).le⟩,
   fun u hu ↦ ⟨fun h0 ↦ by_contra fun hu0 ↦ (pontryagin1Abn_neg_case3 hh_quad hh3 hu hu0).ne h0,
    fun hu0 ↦ by rw [hu0, pontryagin1Abn_zero_right]⟩⟩
/-- Abnormal Case 3: restricted to `controlSet1 \ {0}`, `pontryagin1Abn h` attains no maximum. -/
theorem not_exists_isGreatest_pontryagin1Abn_sdiff_zero_case3 {h : ℝ × ℝ × ℝ}
    (hh_quad : h.1 ^ 2 + h.2.1 ^ 2 - h.2.2 ^ 2 < 0) (hh3 : h.2.2 < 0) :
    ¬ ∃ u ∈ controlSet1 \ {0},
      IsGreatest ((pontryagin1Abn h) '' (controlSet1 \ {0})) (pontryagin1Abn h u) := by
  rintro ⟨u, ⟨hu, hu0⟩, _, hub⟩
  have hneg := pontryagin1Abn_neg_case3 hh_quad hh3 hu (mem_singleton_iff.not.mp hu0)
  obtain ⟨hu_q, hu_3⟩ := mem_controlSet1_iff.mp hu
  have hv_mem : (2⁻¹ : ℝ) • u ∈ controlSet1 \ {0} :=
    ⟨mem_controlSet1_iff.mpr ⟨by simp; nlinarith, by simp; linarith⟩,
      by simp [mem_singleton_iff.not.mp hu0]⟩
  have hv_eq : pontryagin1Abn h ((2⁻¹ : ℝ) • u) = pontryagin1Abn h u / 2 := by
    simp [pontryagin1Abn_def]; ring
  linarith [hub ⟨_, hv_mem, rfl⟩]
/-- Abnormal Case 4 (`0 < h₁² + h₂² - h₃²`): along `u(k) = (k h₁, k h₂, k √(h₁² + h₂²))`,
`pontryagin1Abn h (u k) → +∞` as `k → +∞`. -/
theorem tendsto_pontryagin1Abn_case4 {h : ℝ × ℝ × ℝ}
    (hh_quad : 0 < h.1 ^ 2 + h.2.1 ^ 2 - h.2.2 ^ 2) :
    (∀ k ≥ (0 : ℝ), (k * h.1, k * h.2.1, k * √(h.1 ^ 2 + h.2.1 ^ 2)) ∈ controlSet1) ∧
      Tendsto (fun k : ℝ ↦
        pontryagin1Abn h (k * h.1, k * h.2.1, k * √(h.1 ^ 2 + h.2.1 ^ 2))) atTop atTop := by
  let S : ℝ := √(h.1 ^ 2 + h.2.1 ^ 2)
  have hsum_pos : 0 < h.1 ^ 2 + h.2.1 ^ 2 := by nlinarith [sq_nonneg h.2.2]
  have hsq_sqrt : S ^ 2 = h.1 ^ 2 + h.2.1 ^ 2 := Real.sq_sqrt hsum_pos.le
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hsum_pos
  refine ⟨fun k hk ↦ mem_controlSet1_iff.mpr
    ⟨by linear_combination -k ^ 2 * hsq_sqrt, mul_nonneg hk hS_pos.le⟩, ?_⟩
  have hS_gt : -h.2.2 < S := if hneg : -h.2.2 ≤ 0 then hneg.trans_lt hS_pos
    else Real.lt_sqrt_of_sq_lt (by linarith)
  have hfun : (fun k : ℝ ↦ pontryagin1Abn h (k * h.1, k * h.2.1, k * S)) =
      fun k : ℝ ↦ k * (S * (S + h.2.2)) := by
    funext k; rw [pontryagin1Abn_def]; linear_combination -k * hsq_sqrt
  rw [hfun]; exact tendsto_id.atTop_mul_const (mul_pos hS_pos (by linarith))
/-- Abnormal Case 4 (`0 < h₁² + h₂² - h₃²`): `pontryagin1Abn h` is unbounded above on
`controlSet1`. -/
theorem not_bddAbove_pontryagin1Abn_case4 {h : ℝ × ℝ × ℝ}
    (hh_quad : 0 < h.1 ^ 2 + h.2.1 ^ 2 - h.2.2 ^ 2) :
    ¬ BddAbove ((pontryagin1Abn h) '' controlSet1) := by
  obtain ⟨hmem, htend⟩ := tendsto_pontryagin1Abn_case4 hh_quad
  rintro ⟨M, hM⟩
  obtain ⟨k, hkM, hk0⟩ := ((tendsto_atTop.mp htend (M + 1)).and (eventually_ge_atTop 0)).exists
  linarith [hM ⟨_, hmem k hk0, rfl⟩]
/-- Control `(cos(θ₀ - t), sin(θ₀ - t), 1)` along the abnormal extremal family. -/
def abnControl1 (θ₀ t : ℝ) : ℝ × ℝ × ℝ := (Real.cos (θ₀ - t), Real.sin (θ₀ - t), 1)
lemma abnControl1_def (θ₀ t : ℝ) :
    abnControl1 θ₀ t = (Real.cos (θ₀ - t), Real.sin (θ₀ - t), 1) := by rfl
@[simp, grind =] lemma abnControl1_fst (θ₀ t : ℝ) : (abnControl1 θ₀ t).1 = Real.cos (θ₀ - t) := by
  rfl
@[simp, grind =] lemma abnControl1_snd_fst (θ₀ t : ℝ) :
    (abnControl1 θ₀ t).2.1 = Real.sin (θ₀ - t) := by rfl
@[simp, grind =] lemma abnControl1_snd_snd (θ₀ t : ℝ) : (abnControl1 θ₀ t).2.2 = 1 := by rfl
/-- Left-invariant Hamiltonian covector `(cos(θ₀ - t), sin(θ₀ - t), -1)` along the abnormal
extremal family (`h₃ = -1`, `θ(t) = θ₀ - t`). -/
def abnCovec1 (θ₀ t : ℝ) : ℝ × ℝ × ℝ := (Real.cos (θ₀ - t), Real.sin (θ₀ - t), -1)
lemma abnCovec1_def (θ₀ t : ℝ) : abnCovec1 θ₀ t = (Real.cos (θ₀ - t), Real.sin (θ₀ - t), -1) := by
  rfl
@[simp, grind =] lemma abnCovec1_fst (θ₀ t : ℝ) : (abnCovec1 θ₀ t).1 = Real.cos (θ₀ - t) := by rfl
@[simp, grind =] lemma abnCovec1_snd_fst (θ₀ t : ℝ) :
    (abnCovec1 θ₀ t).2.1 = Real.sin (θ₀ - t) := by rfl
@[simp, grind =] lemma abnCovec1_snd_snd (θ₀ t : ℝ) : (abnCovec1 θ₀ t).2.2 = -1 := by rfl
/-- Abnormal extremal trajectory `(sin(t - θ₀) + sin θ₀, cos(t - θ₀) - cos θ₀, (t + sin t) / 2)`. -/
def abnTraj1 (θ₀ t : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sin (t - θ₀) + Real.sin θ₀, Real.cos (t - θ₀) - Real.cos θ₀, (t + Real.sin t) / 2)
lemma abnTraj1_def (θ₀ t : ℝ) :
    abnTraj1 θ₀ t =
      (Real.sin (t - θ₀) + Real.sin θ₀, Real.cos (t - θ₀) - Real.cos θ₀,
        (t + Real.sin t) / 2) := by rfl
@[simp, grind =] lemma abnTraj1_fst (θ₀ t : ℝ) :
    (abnTraj1 θ₀ t).1 = Real.sin (t - θ₀) + Real.sin θ₀ := by rfl
@[simp, grind =] lemma abnTraj1_snd_fst (θ₀ t : ℝ) :
    (abnTraj1 θ₀ t).2.1 = Real.cos (t - θ₀) - Real.cos θ₀ := by rfl
@[simp, grind =] lemma abnTraj1_snd_snd (θ₀ t : ℝ) :
    (abnTraj1 θ₀ t).2.2 = (t + Real.sin t) / 2 := by rfl
/-- `abnTraj1 θ₀` starts at `(0, 0, 0)` at `t = 0`. -/
@[simp, grind =] theorem abnTraj1_zero (θ₀ : ℝ) : abnTraj1 θ₀ 0 = (0, 0, 0) := by
  ext <;> simp [abnTraj1_def]
/-- `abnControl1 θ₀ t` is a lightlike future control in `controlSet1`. -/
theorem abnControl1_mem_controlSet1 (θ₀ t : ℝ) : abnControl1 θ₀ t ∈ controlSet1 := by
  rw [mem_controlSet1_iff, abnControl1_fst, abnControl1_snd_fst, abnControl1_snd_snd]
  exact ⟨by linear_combination Real.cos_sq_add_sin_sq (θ₀ - t), zero_le_one⟩
/-- Nontriviality of the abnormal covector `abnCovec1 θ₀ t ≠ 0`. -/
theorem abnCovec1_ne_zero (θ₀ t : ℝ) : abnCovec1 θ₀ t ≠ 0 := by
  intro h; have := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) h; norm_num [abnCovec1_def] at this
/-- `abnCovec1 θ₀ t` lies on the past light cone `lorentzQuad1 (abnCovec1 θ₀ t) = 0`. -/
@[simp, grind =] theorem lorentzQuad1_abnCovec1 (θ₀ t : ℝ) : lorentzQuad1 (abnCovec1 θ₀ t) = 0 := by
  rw [lorentzQuad1_def, abnCovec1_fst, abnCovec1_snd_fst, abnCovec1_snd_snd]
  linear_combination Real.cos_sq_add_sin_sq (θ₀ - t)
/-- `abnTraj1 θ₀` satisfies the control ODE `\dot{q} = frameEquiv12 q (abnControl1 θ₀ t)`. -/
theorem hasDerivAt_abnTraj1 (θ₀ t : ℝ) :
    HasDerivAt (abnTraj1 θ₀) (frameEquiv12 (abnTraj1 θ₀ t) (abnControl1 θ₀ t)) t := by
  rw [hasDerivAt_controlSys1_iff]
  have hsub : HasDerivAt (fun s ↦ s - θ₀) 1 t := (hasDerivAt_id t).sub_const θ₀
  refine ⟨?_, ?_, ?_⟩
  · refine (((Real.hasDerivAt_sin (t - θ₀)).comp t hsub).add_const (Real.sin θ₀)).congr_deriv ?_
    rw [abnControl1_fst, mul_one, ← Real.cos_neg]; congr 1; ring
  · refine (((Real.hasDerivAt_cos (t - θ₀)).comp t hsub).sub_const (Real.cos θ₀)).congr_deriv ?_
    rw [abnControl1_snd_fst, mul_one, ← Real.sin_neg]; congr 1; ring
  · refine (((hasDerivAt_id t).fun_add (Real.hasDerivAt_sin t)).div_const 2).congr_deriv ?_
    simp only [abnTraj1_fst, abnTraj1_snd_fst, abnControl1_fst, abnControl1_snd_fst,
      abnControl1_snd_snd]
    have hc : Real.cos (θ₀ - t) = Real.cos (t - θ₀) := by rw [← Real.cos_neg]; congr 1; ring
    have hs : Real.sin (θ₀ - t) = -Real.sin (t - θ₀) := by rw [← Real.sin_neg]; congr 1; ring
    have hadd : Real.cos t = Real.cos (t - θ₀) * Real.cos θ₀ - Real.sin (t - θ₀) * Real.sin θ₀ := by
      conv_lhs => rw [show t = (t - θ₀) + θ₀ by ring, Real.cos_add]
    rw [hc, hs, hadd]; linear_combination Real.cos_sq_add_sin_sq (t - θ₀) / 2
/-- `abnCovec1 θ₀` satisfies the left-invariant adjoint ODE `h₁' = -h₃ u₂`, `h₂' = h₃ u₁`,
`h₃' = 0`. -/
theorem hasDerivAt_abnCovec1 (θ₀ t : ℝ) :
    HasDerivAt (abnCovec1 θ₀)
      (-(abnCovec1 θ₀ t).2.2 * (abnControl1 θ₀ t).2.1,
       (abnCovec1 θ₀ t).2.2 * (abnControl1 θ₀ t).1, 0) t := by
  rw [hasDerivAt_prod3_iff]
  have hsub : HasDerivAt (fun s ↦ θ₀ - s) (-1) t :=
    ((hasDerivAt_const t θ₀).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
  refine ⟨?_, ?_, hasDerivAt_const t (-1)⟩
  · exact ((Real.hasDerivAt_cos (θ₀ - t)).comp t hsub).congr_deriv (by simp)
  · exact ((Real.hasDerivAt_sin (θ₀ - t)).comp t hsub).congr_deriv (by simp)
/-- Pontryagin maximization along the abnormal extremal at every `t : ℝ`. -/
theorem isGreatest_pontryagin1Abn_abnCovec1 (θ₀ t : ℝ) :
    IsGreatest ((pontryagin1Abn (abnCovec1 θ₀ t)) '' controlSet1)
      (pontryagin1Abn (abnCovec1 θ₀ t) (abnControl1 θ₀ t)) := by
  have hval : pontryagin1Abn (abnCovec1 θ₀ t) (abnControl1 θ₀ t) = 0 := by
    rw [pontryagin1Abn_def, abnControl1_fst, abnControl1_snd_fst, abnControl1_snd_snd,
      abnCovec1_fst, abnCovec1_snd_fst, abnCovec1_snd_snd]
    linear_combination Real.cos_sq_add_sin_sq (θ₀ - t)
  rw [hval]
  have hq : (abnCovec1 θ₀ t).1 ^ 2 + (abnCovec1 θ₀ t).2.1 ^ 2 - (abnCovec1 θ₀ t).2.2 ^ 2 = 0 := by
    rw [← lorentzQuad1_def]; exact lorentzQuad1_abnCovec1 θ₀ t
  exact isGreatest_pontryagin1Abn_case2 hq (by simp [abnCovec1_snd_snd])
/-- `abnTraj1 θ₀` is an admissible trajectory of the first problem on `[0, t₁]` (`0 ≤ t₁`). -/
theorem isAdmissible1_abnTraj1 (θ₀ : ℝ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    IsAdmissible1 (abnTraj1 θ₀) (0, 0, 0) (abnTraj1 θ₀ t₁) t₁ := by
  have hcont : ContinuousOn (abnControl1 θ₀) (Icc 0 t₁) := by
    change ContinuousOn (fun t ↦ (Real.cos (θ₀ - t), Real.sin (θ₀ - t), (1 : ℝ))) (Icc 0 t₁)
    fun_prop
  exact (isAdmissibleTraj_of_hasDerivAt continuous_frameEquiv12 ht₁ (abnTraj1_zero θ₀) rfl hcont
    (fun t _ ↦ abnControl1_mem_controlSet1 θ₀ t) (fun t _ ↦ hasDerivAt_abnTraj1 θ₀ t)).1
/-- Every abnormal extremal trajectory `abnTraj1 θ₀` has zero Lorentzian length on `[0, t₁]`. -/
@[simp] theorem lorentzianLength1_abnTraj1 (θ₀ : ℝ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    lorentzianLength1 (abnTraj1 θ₀) t₁ = 0 := by
  refine lorentzianLength_eq_zero_of_lightlike lorentzMetric1 ht₁ ?_
  rw [ae_restrict_iff' measurableSet_Icc]; refine Eventually.of_forall fun t _ ↦ ?_
  rw [lorentzMetric1_deriv_eq_quad (hasDerivAt_abnTraj1 θ₀ t), lorentzQuad1_def, abnControl1_fst,
    abnControl1_snd_fst, abnControl1_snd_snd]
  linear_combination Real.cos_sq_add_sin_sq (θ₀ - t)
/-- Sign-discrepancy witness for line 250 (`h₃ = 1` vs `h₃ = -1`). -/
theorem not_bddAbove_pontryagin1Abn_h3_pos_one :
    (∀ θ : ℝ, ¬ BddAbove ((pontryagin1Abn (Real.cos θ, Real.sin θ, 1)) '' controlSet1)) ∧
      deriv (fun s ↦ (abnTraj1 0 s).2.1) (Real.pi / 2) ≠ Real.sin (1 * (Real.pi / 2) + 0) := by
  refine ⟨fun _ ↦ not_bddAbove_pontryagin1Abn_of_pos_snd_snd zero_lt_one, ?_⟩
  rw [(hasDerivAt_controlSys1_iff.mp (hasDerivAt_abnTraj1 0 (Real.pi / 2))).2.1.deriv,
    abnControl1_snd_fst, zero_sub, Real.sin_neg, one_mul, add_zero, Real.sin_pi_div_two]
  norm_num
end AbnormalPMP1

/-! ### 3. Normal Case of Pontryagin's Maximum Principle (`ν = -1`) -/

section NormalPMP1
/-- Normal Region 1 (`lorentzQuad1 h ≤ 0` and `0 ≤ h₃`): `pontryagin1Norm h` is unbounded above. -/
theorem not_bddAbove_pontryagin1Norm_region1 {h : ℝ × ℝ × ℝ}
    (hh_quad : lorentzQuad1 h ≤ 0) (hh3 : 0 ≤ h.2.2) :
    ¬ BddAbove ((pontryagin1Norm h) '' controlSet1) := by
  rw [lorentzQuad1_def] at hh_quad
  rcases eq_or_lt_of_le hh3 with h0 | hpos
  · have hh0 : h = (0, 0, 0) := Prod.ext (by nlinarith [sq_nonneg h.2.1])
      (Prod.ext (by nlinarith [sq_nonneg h.1]) h0.symm)
    subst hh0
    exact not_bddAbove_controlSet1_of_ray (u := fun k ↦ (0, 0, k)) zero_lt_one
      (fun k hk ↦ mem_controlSet1_iff.mpr ⟨by nlinarith, hk⟩)
      (fun k hk ↦ by simp [pontryagin1Norm_eq, Real.sqrt_sq hk])
  · exact not_bddAbove_controlSet1_of_ray (u := fun k ↦ (k * h.1, k * h.2.1, k * h.2.2))
      (c := h.1 ^ 2 + h.2.1 ^ 2 + h.2.2 ^ 2) (by nlinarith [sq_nonneg h.1, sq_nonneg h.2.1])
      (fun k hk ↦ mem_controlSet1_iff.mpr ⟨by nlinarith [sq_nonneg k], mul_nonneg hk hpos.le⟩)
      fun k _ ↦ (by rw [pontryagin1Abn_def]; ring :
        k * (h.1 ^ 2 + h.2.1 ^ 2 + h.2.2 ^ 2) = pontryagin1Abn h _).trans_le
        (pontryagin1Abn_le_pontryagin1Norm h _)
/-- Normal Region 2 (`0 < lorentzQuad1 h`): `pontryagin1Norm h` is unbounded above. -/
theorem not_bddAbove_pontryagin1Norm_region2 {h : ℝ × ℝ × ℝ} (hh_quad : 0 < lorentzQuad1 h) :
    ¬ BddAbove ((pontryagin1Norm h) '' controlSet1) := by
  rw [lorentzQuad1_def] at hh_quad; rintro ⟨M, hM⟩
  refine not_bddAbove_pontryagin1Abn_case4 hh_quad ⟨M, ?_⟩
  rintro _ ⟨u, hu, rfl⟩; exact (pontryagin1Abn_le_pontryagin1Norm h u).trans (hM ⟨u, hu, rfl⟩)
/-- Normal Region 3 (`lorentzQuad1 h = 0` and `h₃ < 0`): `pontryagin1Norm h` is unbounded above. -/
theorem not_bddAbove_pontryagin1Norm_region3 {h : ℝ × ℝ × ℝ}
    (hh_quad : lorentzQuad1 h = 0) (hh3 : h.2.2 < 0) :
    ¬ BddAbove ((pontryagin1Norm h) '' controlSet1) := by
  rw [lorentzQuad1_def] at hh_quad
  let R : ℝ := -h.2.2
  have hR_pos : 0 < R := by dsimp [R]; linarith
  let s : ℝ := 2 * R + 1
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hR2 : h.1 ^ 2 + h.2.1 ^ 2 = R ^ 2 := by dsimp [R]; linarith
  let u : ℝ → ℝ × ℝ × ℝ := fun ρ ↦
    (ρ * (s ^ 2 - 1) / (2 * s * R) * h.1, ρ * (s ^ 2 - 1) / (2 * s * R) * h.2.1,
      ρ * (s ^ 2 + 1) / (2 * s))
  have hsq_u (ρ : ℝ) : (u ρ).2.2 ^ 2 - (u ρ).1 ^ 2 - (u ρ).2.1 ^ 2 = ρ ^ 2 := by
    dsimp [u, R]; field_simp [hs_pos.ne', hh3.ne]
    linear_combination -ρ ^ 2 * (s ^ 2 - 1) ^ 2 * hh_quad
  refine not_bddAbove_controlSet1_of_ray (u := u) (c := (R + 1) / s) (by positivity)
    (fun ρ hρ ↦ mem_controlSet1_iff.mpr ⟨by linarith [hsq_u ρ, sq_nonneg ρ],
      by dsimp [u]; positivity⟩) fun ρ hρ ↦ le_of_eq ?_
  rw [pontryagin1Norm_eq, hsq_u ρ, Real.sqrt_sq hρ]; dsimp [u]
  have hh3_eq : h.2.2 = -R := by dsimp [R]; ring
  calc ρ * ((R + 1) / s) = ρ * (s - R) / s := by dsimp [s]; ring
    _ = ρ * (s ^ 2 - 1) / (2 * s * R) * R ^ 2 + ρ * (s ^ 2 + 1) / (2 * s) * (-R) + ρ := by
        field_simp [hs_pos.ne', hR_pos.ne']; ring
    _ = _ := by rw [← hR2, ← hh3_eq]; ring
private lemma region4_lagrange_identity {h u : ℝ × ℝ × ℝ}
    (hu : u ∈ controlSet1) (hh_quad : h.1 ^ 2 + h.2.1 ^ 2 - h.2.2 ^ 2 ≤ 0) :
    let r := √(u.2.2 ^ 2 - u.1 ^ 2 - u.2.1 ^ 2)
    let R := √(h.2.2 ^ 2 - h.1 ^ 2 - h.2.1 ^ 2)
    (-u.2.2 * h.2.2) ^ 2 - (r * R + u.1 * h.1 + u.2.1 * h.2.1) ^ 2 =
      (r * h.1 - R * u.1) ^ 2 + (r * h.2.1 - R * u.2.1) ^ 2 + (u.1 * h.2.1 - u.2.1 * h.1) ^ 2 := by
  intro r R
  have hr2 : r ^ 2 = u.2.2 ^ 2 - u.1 ^ 2 - u.2.1 ^ 2 :=
    Real.sq_sqrt (by linarith [(mem_controlSet1_iff.mp hu).1])
  have hR2 : R ^ 2 = h.2.2 ^ 2 - h.1 ^ 2 - h.2.1 ^ 2 := Real.sq_sqrt (by linarith)
  linear_combination -h.2.2 ^ 2 * hr2 - (r ^ 2 + u.1 ^ 2 + u.2.1 ^ 2) * hR2
/-- Reverse Cauchy--Schwarz upper bound on `pontryagin1Norm h u` in Region 4. -/
theorem pontryagin1Norm_le_region4 {h u : ℝ × ℝ × ℝ} (hu : u ∈ controlSet1)
    (hh_quad : lorentzQuad1 h ≤ 0) (hh3 : h.2.2 < 0) :
    pontryagin1Norm h u ≤
      √(u.2.2 ^ 2 - u.1 ^ 2 - u.2.1 ^ 2) * (1 - √(h.2.2 ^ 2 - h.1 ^ 2 - h.2.1 ^ 2)) := by
  rw [lorentzQuad1_def] at hh_quad
  let r := √(u.2.2 ^ 2 - u.1 ^ 2 - u.2.1 ^ 2)
  let R := √(h.2.2 ^ 2 - h.1 ^ 2 - h.2.1 ^ 2)
  have hid := region4_lagrange_identity hu hh_quad
  have hnonneg : 0 ≤ -u.2.2 * h.2.2 := by nlinarith [(mem_controlSet1_iff.mp hu).2]
  have hsq : (r * R + u.1 * h.1 + u.2.1 * h.2.1) ^ 2 ≤ (-u.2.2 * h.2.2) ^ 2 := by
    nlinarith [sq_nonneg (r * h.1 - R * u.1), sq_nonneg (r * h.2.1 - R * u.2.1),
      sq_nonneg (u.1 * h.2.1 - u.2.1 * h.1)]
  have hlin : r * R + u.1 * h.1 + u.2.1 * h.2.1 ≤ -u.2.2 * h.2.2 :=
    if hp : r * R + u.1 * h.1 + u.2.1 * h.2.1 ≤ 0 then hp.trans hnonneg else by nlinarith
  rw [pontryagin1Norm_eq]; change u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 + r ≤ r * (1 - R)
  linarith
/-- Normal Region 4 with `R = √(h₃² - h₁² - h₂²) < 1`: `pontryagin1Norm h` is unbounded above. -/
theorem not_bddAbove_pontryagin1Norm_region4_lt_one {h : ℝ × ℝ × ℝ}
    (hh_quad : lorentzQuad1 h < 0) (hh3 : h.2.2 < 0)
    (hR : √(h.2.2 ^ 2 - h.1 ^ 2 - h.2.1 ^ 2) < 1) :
    ¬ BddAbove ((pontryagin1Norm h) '' controlSet1) := by
  rw [lorentzQuad1_def] at hh_quad
  let R := √(h.2.2 ^ 2 - h.1 ^ 2 - h.2.1 ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hR2 : R ^ 2 = h.2.2 ^ 2 - h.1 ^ 2 - h.2.1 ^ 2 := Real.sq_sqrt (by linarith)
  refine not_bddAbove_controlSet1_of_ray (u := fun ρ ↦ (ρ * h.1, ρ * h.2.1, -ρ * h.2.2))
    (c := R * (1 - R)) (mul_pos hR_pos (by linarith))
    (fun ρ hρ ↦ mem_controlSet1_iff.mpr ⟨by nlinarith [sq_nonneg ρ], by nlinarith⟩)
    fun ρ hρ ↦ le_of_eq ?_
  rw [pontryagin1Norm_eq, show (-ρ * h.2.2) ^ 2 - (ρ * h.1) ^ 2 - (ρ * h.2.1) ^ 2 = (ρ * R) ^ 2 by
    linear_combination -ρ ^ 2 * hR2, Real.sqrt_sq (mul_nonneg hρ hR_pos.le)]
  linear_combination -ρ * hR2
/-- Normal Region 4 with `1 < R = √(h₃² - h₁² - h₂²)`: `0` is the greatest value of
`pontryagin1Norm h` on `controlSet1` and is attained uniquely at `u = 0`. -/
theorem isGreatest_pontryagin1Norm_region4_gt_one {h : ℝ × ℝ × ℝ}
    (hh3 : h.2.2 < 0) (hR : 1 < √(h.2.2 ^ 2 - h.1 ^ 2 - h.2.1 ^ 2)) :
    IsGreatest ((pontryagin1Norm h) '' controlSet1) 0 ∧
      ∀ u ∈ controlSet1, pontryagin1Norm h u = 0 ↔ u = 0 := by
  have hh_pos : 0 < h.2.2 ^ 2 - h.1 ^ 2 - h.2.1 ^ 2 := by
    by_contra hnp; push Not at hnp; linarith [Real.sqrt_eq_zero_of_nonpos hnp]
  have hh_quad : lorentzQuad1 h < 0 := by rw [lorentzQuad1_def]; linarith
  refine ⟨⟨⟨0, zero_mem_controlSet1, pontryagin1Norm_zero_right h⟩, fun _ ⟨u, hu, hfu⟩ ↦
    by rw [← hfu]; nlinarith [pontryagin1Norm_le_region4 hu hh_quad.le hh3,
      Real.sqrt_nonneg (u.2.2 ^ 2 - u.1 ^ 2 - u.2.1 ^ 2)]⟩, fun u hu ↦
    ⟨fun h0 ↦ ?_, fun hu0 ↦ by rw [hu0, pontryagin1Norm_zero_right]⟩⟩
  have hr_eq : √(u.2.2 ^ 2 - u.1 ^ 2 - u.2.1 ^ 2) = 0 := by
    nlinarith [pontryagin1Norm_le_region4 hu hh_quad.le hh3,
      Real.sqrt_nonneg (u.2.2 ^ 2 - u.1 ^ 2 - u.2.1 ^ 2)]
  have habn0 : pontryagin1Abn h u = 0 := by
    rw [pontryagin1Norm_eq, hr_eq, add_zero] at h0; rwa [pontryagin1Abn_def]
  exact by_contra fun hu0 ↦ (pontryagin1Abn_neg_case3 (by linarith) hh3 hu hu0).ne habn0
/-- Normal Region 4 with `R = √(h₃² - h₁² - h₂²) = 1`: `0` is the greatest value of
`pontryagin1Norm h` on `controlSet1`. -/
theorem isGreatest_pontryagin1Norm_region4_eq_one {h : ℝ × ℝ × ℝ}
    (hh3 : h.2.2 < 0) (hR : √(h.2.2 ^ 2 - h.1 ^ 2 - h.2.1 ^ 2) = 1) :
    IsGreatest ((pontryagin1Norm h) '' controlSet1) 0 := by
  have hh_unit : h.2.2 ^ 2 - h.1 ^ 2 - h.2.1 ^ 2 = 1 := Real.sqrt_eq_one.mp hR
  refine ⟨⟨0, zero_mem_controlSet1, pontryagin1Norm_zero_right h⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hle := pontryagin1Norm_le_region4 hu (by rw [lorentzQuad1_def]; linarith) hh3
  rwa [hR, sub_self, mul_zero] at hle
/-- Normal Region 4 with `R = √(h₃² - h₁² - h₂²) = 1`: `u ∈ controlSet1 ∧ pontryagin1Norm h u = 0`
holds iff `u = (ρ h₁, ρ h₂, -ρ h₃)` for some `ρ ≥ 0`. -/
theorem pontryagin1Norm_eq_zero_iff_region4_eq_one {h u : ℝ × ℝ × ℝ}
    (hh3 : h.2.2 < 0) (hR : √(h.2.2 ^ 2 - h.1 ^ 2 - h.2.1 ^ 2) = 1) :
    u ∈ controlSet1 ∧ pontryagin1Norm h u = 0 ↔
      ∃ ρ ≥ 0, u = (ρ * h.1, ρ * h.2.1, -ρ * h.2.2) := by
  have hh_unit : h.2.2 ^ 2 - h.1 ^ 2 - h.2.1 ^ 2 = 1 := Real.sqrt_eq_one.mp hR
  constructor
  · rintro ⟨hu, h0⟩
    let r : ℝ := √(u.2.2 ^ 2 - u.1 ^ 2 - u.2.1 ^ 2)
    have hr2 : r ^ 2 = u.2.2 ^ 2 - u.1 ^ 2 - u.2.1 ^ 2 :=
      Real.sq_sqrt (by linarith [(mem_controlSet1_iff.mp hu).1])
    have hid := region4_lagrange_identity hu (show h.1 ^ 2 + h.2.1 ^ 2 - h.2.2 ^ 2 ≤ 0 by linarith)
    dsimp only at hid; rw [hR, mul_one, one_mul, one_mul] at hid
    have hlin : r + u.1 * h.1 + u.2.1 * h.2.1 = -u.2.2 * h.2.2 := by
      rw [pontryagin1Norm_eq] at h0
      change u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 + r = 0 at h0; linarith
    rw [hlin, sub_self] at hid
    have hu1 : u.1 = r * h.1 := by
      nlinarith [sq_nonneg (r * h.2.1 - u.2.1), sq_nonneg (u.1 * h.2.1 - u.2.1 * h.1)]
    have hu2 : u.2.1 = r * h.2.1 := by
      nlinarith [sq_nonneg (r * h.1 - u.1), sq_nonneg (u.1 * h.2.1 - u.2.1 * h.1)]
    have hu3_sq : u.2.2 ^ 2 = (-r * h.2.2) ^ 2 := by
      rw [show u.2.2 ^ 2 = r ^ 2 + u.1 ^ 2 + u.2.1 ^ 2 by linarith, hu1, hu2]
      linear_combination -r ^ 2 * hh_unit
    exact ⟨r, Real.sqrt_nonneg _, Prod.ext hu1 (Prod.ext hu2 (by
      nlinarith [(mem_controlSet1_iff.mp hu).2,
        Real.sqrt_nonneg (u.2.2 ^ 2 - u.1 ^ 2 - u.2.1 ^ 2)]))⟩
  · rintro ⟨ρ, hρ, rfl⟩
    refine ⟨mem_controlSet1_iff.mpr ⟨by nlinarith [sq_nonneg ρ], by nlinarith⟩, ?_⟩
    rw [pontryagin1Norm_eq, show (-ρ * h.2.2) ^ 2 - (ρ * h.1) ^ 2 - (ρ * h.2.1) ^ 2 = ρ ^ 2 by
      linear_combination ρ ^ 2 * hh_unit, Real.sqrt_sq hρ]
    linear_combination -ρ * hh_unit
/-- Under unit-speed normalization `u₃² - u₁² - u₂² = 1` in Normal Region 4 with `R = 1`, the
unique maximizer of `pontryagin1Norm h` on `controlSet1` is `u = (h₁, h₂, -h₃)`. -/
theorem eq_of_pontryagin1Norm_max_unit_speed1 {h u : ℝ × ℝ × ℝ}
    (hh3 : h.2.2 < 0) (hR : √(h.2.2 ^ 2 - h.1 ^ 2 - h.2.1 ^ 2) = 1)
    (hu : u ∈ controlSet1) (hmax : pontryagin1Norm h u = 0)
    (hunit : u.2.2 ^ 2 - u.1 ^ 2 - u.2.1 ^ 2 = 1) : u = (h.1, h.2.1, -h.2.2) := by
  have hh_unit : h.2.2 ^ 2 - h.1 ^ 2 - h.2.1 ^ 2 = 1 := Real.sqrt_eq_one.mp hR
  obtain ⟨ρ, hρ, rfl⟩ := (pontryagin1Norm_eq_zero_iff_region4_eq_one hh3 hR).mp ⟨hu, hmax⟩
  have hρ2 : ρ ^ 2 = 1 := by linear_combination hunit - ρ ^ 2 * hh_unit
  rw [show ρ = 1 by nlinarith]; ext <;> simp
/-- Discrepancy witness for lines 312–313 and 324 at `h = (0, 0, -1)` (`R = 1`). -/
theorem normMax1_discrepancy_witness :
    lorentzQuad1 (0, 0, -1) = -1 ∧ lorentzQuad1 (0, 0, -1) < 0 ∧
      ((0, 0, -1) : ℝ × ℝ × ℝ).2.2 < 0 ∧ √(((-1 : ℝ) ^ 2) - 0 ^ 2 - 0 ^ 2) = 1 ∧
      IsGreatest ((pontryagin1Norm (0, 0, -1)) '' controlSet1) 0 := by
  have hR : √(((-1 : ℝ) ^ 2) - 0 ^ 2 - 0 ^ 2) = 1 := by norm_num
  exact ⟨by norm_num [lorentzQuad1_def], by norm_num [lorentzQuad1_def], by norm_num, hR,
    isGreatest_pontryagin1Norm_region4_eq_one (by norm_num) hR⟩
/-- Normal Hamiltonian `H(h) = (h₁² + h₂² - h₃²) / 2` governing normal geodesics. -/
def hamiltonian1 (h : ℝ × ℝ × ℝ) : ℝ := (h.1 ^ 2 + h.2.1 ^ 2 - h.2.2 ^ 2) / 2
lemma hamiltonian1_def (h : ℝ × ℝ × ℝ) :
    hamiltonian1 h = (h.1 ^ 2 + h.2.1 ^ 2 - h.2.2 ^ 2) / 2 := by rfl
/-- `hamiltonian1` has zero derivative along any solution of `h₁' = -h₂ h₃`, `h₂' = h₁ h₃`,
`h₃' = 0`. -/
theorem hasDerivAt_hamiltonian1_zero_of_ode {h : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (hh : HasDerivAt h (-(h t).2.1 * (h t).2.2, (h t).1 * (h t).2.2, 0) t) :
    HasDerivAt (fun s ↦ hamiltonian1 (h s)) 0 t := by
  obtain ⟨h1, h2, h3⟩ := hasDerivAt_prod3_iff.mp hh
  have hd := (((h1.fun_mul h1).fun_add (h2.fun_mul h2)).fun_sub (h3.fun_mul h3)).div_const 2
  have hfun : (fun s ↦ hamiltonian1 (h s)) =
      fun s ↦ ((h s).1 * (h s).1 + (h s).2.1 * (h s).2.1 - (h s).2.2 * (h s).2.2) / 2 := by
    funext s; rw [hamiltonian1_def]; ring
  rw [hfun]; exact hd.congr_deriv (by dsimp; ring)
/-- Conservation of `hamiltonian1` along any global solution of Eqs. (7)–(9). -/
theorem hamiltonian1_const_of_ode {h : ℝ → ℝ × ℝ × ℝ}
    (hh : ∀ t : ℝ, HasDerivAt h (-(h t).2.1 * (h t).2.2, (h t).1 * (h t).2.2, 0) t) (t : ℝ) :
    hamiltonian1 (h t) = hamiltonian1 (h 0) :=
  is_const_of_deriv_eq_zero (fun s ↦ (hasDerivAt_hamiltonian1_zero_of_ode (hh s)).differentiableAt)
    (fun s ↦ (hasDerivAt_hamiltonian1_zero_of_ode (hh s)).deriv) t 0
/-- On the unit-speed mass shell `h₃² - h₁² - h₂² = 1`, `hamiltonian1 h = -1 / 2`. -/
theorem hamiltonian1_eq_neg_half_of_unit {h : ℝ × ℝ × ℝ}
    (hunit : h.2.2 ^ 2 - h.1 ^ 2 - h.2.1 ^ 2 = 1) : hamiltonian1 h = -1 / 2 := by
  rw [hamiltonian1_def]; linarith
/-- Unit-speed normal control `(sinh a cos(θ₀ - t cosh a), sinh a sin(θ₀ - t cosh a), cosh a)`. -/
def normControl1 (a θ₀ t : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sinh a * Real.cos (θ₀ - t * Real.cosh a),
   Real.sinh a * Real.sin (θ₀ - t * Real.cosh a), Real.cosh a)
lemma normControl1_def (a θ₀ t : ℝ) :
    normControl1 a θ₀ t =
      (Real.sinh a * Real.cos (θ₀ - t * Real.cosh a),
       Real.sinh a * Real.sin (θ₀ - t * Real.cosh a), Real.cosh a) := by rfl
@[simp, grind =] lemma normControl1_fst (a θ₀ t : ℝ) :
    (normControl1 a θ₀ t).1 = Real.sinh a * Real.cos (θ₀ - t * Real.cosh a) := by rfl
@[simp, grind =] lemma normControl1_snd_fst (a θ₀ t : ℝ) :
    (normControl1 a θ₀ t).2.1 = Real.sinh a * Real.sin (θ₀ - t * Real.cosh a) := by rfl
@[simp, grind =] lemma normControl1_snd_snd (a θ₀ t : ℝ) :
    (normControl1 a θ₀ t).2.2 = Real.cosh a := by rfl
/-- Left-invariant Hamiltonian covector
`(sinh a cos(θ₀ - t cosh a), sinh a sin(θ₀ - t cosh a), -cosh a)` along the normal geodesics. -/
def normCovec1 (a θ₀ t : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sinh a * Real.cos (θ₀ - t * Real.cosh a),
   Real.sinh a * Real.sin (θ₀ - t * Real.cosh a), -Real.cosh a)
lemma normCovec1_def (a θ₀ t : ℝ) :
    normCovec1 a θ₀ t =
      (Real.sinh a * Real.cos (θ₀ - t * Real.cosh a),
       Real.sinh a * Real.sin (θ₀ - t * Real.cosh a), -Real.cosh a) := by rfl
@[simp, grind =] lemma normCovec1_fst (a θ₀ t : ℝ) :
    (normCovec1 a θ₀ t).1 = Real.sinh a * Real.cos (θ₀ - t * Real.cosh a) := by rfl
@[simp, grind =] lemma normCovec1_snd_fst (a θ₀ t : ℝ) :
    (normCovec1 a θ₀ t).2.1 = Real.sinh a * Real.sin (θ₀ - t * Real.cosh a) := by rfl
@[simp, grind =] lemma normCovec1_snd_snd (a θ₀ t : ℝ) :
    (normCovec1 a θ₀ t).2.2 = -Real.cosh a := by rfl
/-- Explicit arc-length parametrized normal geodesic trajectory starting at `(0, 0, 0)`. -/
def normTraj1 (a θ₀ t : ℝ) : ℝ × ℝ × ℝ :=
  (Real.tanh a * (Real.sin θ₀ - Real.sin (θ₀ - t * Real.cosh a)),
   Real.tanh a * (Real.cos (θ₀ - t * Real.cosh a) - Real.cos θ₀),
   t * (1 + Real.cosh a ^ 2) / (2 * Real.cosh a) +
     Real.tanh a ^ 2 * Real.sin (t * Real.cosh a) / 2)
lemma normTraj1_def (a θ₀ t : ℝ) :
    normTraj1 a θ₀ t =
      (Real.tanh a * (Real.sin θ₀ - Real.sin (θ₀ - t * Real.cosh a)),
       Real.tanh a * (Real.cos (θ₀ - t * Real.cosh a) - Real.cos θ₀),
       t * (1 + Real.cosh a ^ 2) / (2 * Real.cosh a) +
         Real.tanh a ^ 2 * Real.sin (t * Real.cosh a) / 2) := by rfl
@[simp, grind =] lemma normTraj1_fst (a θ₀ t : ℝ) :
    (normTraj1 a θ₀ t).1 = Real.tanh a * (Real.sin θ₀ - Real.sin (θ₀ - t * Real.cosh a)) := by rfl
@[simp, grind =] lemma normTraj1_snd_fst (a θ₀ t : ℝ) :
    (normTraj1 a θ₀ t).2.1 = Real.tanh a * (Real.cos (θ₀ - t * Real.cosh a) - Real.cos θ₀) := by rfl
@[simp, grind =] lemma normTraj1_snd_snd (a θ₀ t : ℝ) :
    (normTraj1 a θ₀ t).2.2 =
      t * (1 + Real.cosh a ^ 2) / (2 * Real.cosh a) +
        Real.tanh a ^ 2 * Real.sin (t * Real.cosh a) / 2 := by rfl
/-- `normTraj1 a θ₀` starts at `(0, 0, 0)` at `t = 0`. -/
@[simp, grind =] theorem normTraj1_zero (a θ₀ : ℝ) : normTraj1 a θ₀ 0 = (0, 0, 0) := by
  ext <;> simp [normTraj1_def]
/-- `normControl1 a θ₀ t` lies in `controlSet1` with unit Lorentzian speed. -/
theorem normControl1_mem_controlSet1 (a θ₀ t : ℝ) : normControl1 a θ₀ t ∈ controlSet1 := by
  rw [mem_controlSet1_iff]; refine ⟨?_, (Real.cosh_pos a).le⟩
  simp only [normControl1_fst, normControl1_snd_fst, normControl1_snd_snd]
  nlinarith [Real.cos_sq_add_sin_sq (θ₀ - t * Real.cosh a), Real.cosh_sq_sub_sinh_sq a]
/-- Along `normCovec1 a θ₀`, the Hamiltonian has constant value `-1 / 2`. -/
@[simp, grind =] theorem hamiltonian1_normCovec1 (a θ₀ t : ℝ) :
    hamiltonian1 (normCovec1 a θ₀ t) = -1 / 2 := by
  refine hamiltonian1_eq_neg_half_of_unit ?_
  simp only [normCovec1_fst, normCovec1_snd_fst, normCovec1_snd_snd]
  linear_combination Real.cosh_sq_sub_sinh_sq a -
    Real.sinh a ^ 2 * Real.cos_sq_add_sin_sq (θ₀ - t * Real.cosh a)
private lemma hasDerivAt_angle1 (a θ₀ t : ℝ) :
    HasDerivAt (fun s ↦ θ₀ - s * Real.cosh a) (-Real.cosh a) t :=
  ((hasDerivAt_const t θ₀).fun_sub ((hasDerivAt_id t).mul_const (Real.cosh a))).congr_deriv
    (by ring)
/-- `normCovec1 a θ₀` solves the vertical Hamiltonian subsystem Eqs. (7)–(9). -/
theorem hasDerivAt_normCovec1 (a θ₀ t : ℝ) :
    HasDerivAt (normCovec1 a θ₀)
      (-(normCovec1 a θ₀ t).2.1 * (normCovec1 a θ₀ t).2.2,
       (normCovec1 a θ₀ t).1 * (normCovec1 a θ₀ t).2.2, 0) t := by
  rw [hasDerivAt_prod3_iff]; refine ⟨?_, ?_, hasDerivAt_const t (-Real.cosh a)⟩
  · refine (((Real.hasDerivAt_cos _).comp t (hasDerivAt_angle1 a θ₀ t)).const_mul
      (Real.sinh a)).congr_deriv ?_
    simp only [normCovec1_snd_fst, normCovec1_snd_snd]; ring
  · refine (((Real.hasDerivAt_sin _).comp t (hasDerivAt_angle1 a θ₀ t)).const_mul
      (Real.sinh a)).congr_deriv ?_
    simp only [normCovec1_fst, normCovec1_snd_snd]; ring
/-- `normTraj1 a θ₀` solves `\dot{q} = frameEquiv12 q (normControl1 a θ₀ t)`. -/
theorem hasDerivAt_normTraj1 (a θ₀ t : ℝ) :
    HasDerivAt (normTraj1 a θ₀) (frameEquiv12 (normTraj1 a θ₀ t) (normControl1 a θ₀ t)) t := by
  rw [hasDerivAt_controlSys1_iff]
  have hcosh_ne : Real.cosh a ≠ 0 := (Real.cosh_pos a).ne'
  have hθ := hasDerivAt_angle1 a θ₀ t
  have htc := ((hasDerivAt_id t).mul_const (Real.cosh a)).congr_deriv (one_mul _)
  refine ⟨?_, ?_, ?_⟩
  · refine (((hasDerivAt_const t (Real.sin θ₀)).fun_sub
      ((Real.hasDerivAt_sin _).comp t hθ)).const_mul (Real.tanh a)).congr_deriv ?_
    rw [normControl1_fst, Real.tanh_eq_sinh_div_cosh]; field_simp [hcosh_ne]; ring
  · refine ((((Real.hasDerivAt_cos _).comp t hθ).fun_sub
      (hasDerivAt_const t (Real.cos θ₀))).const_mul (Real.tanh a)).congr_deriv ?_
    rw [normControl1_snd_fst, Real.tanh_eq_sinh_div_cosh]; field_simp [hcosh_ne]; ring
  · have hz1 := (((hasDerivAt_id t).mul_const (1 + Real.cosh a ^ 2)).div_const
      (2 * Real.cosh a)).congr_deriv (by ring :
        1 * (1 + Real.cosh a ^ 2) / (2 * Real.cosh a) = (1 + Real.cosh a ^ 2) / (2 * Real.cosh a))
    have hz2 := (((Real.hasDerivAt_sin (t * Real.cosh a)).comp t htc).const_mul
      (Real.tanh a ^ 2)).div_const 2
    refine (hz1.fun_add hz2).congr_deriv ?_
    simp only [normTraj1_fst, normTraj1_snd_fst, normControl1_fst, normControl1_snd_fst,
      normControl1_snd_snd, Real.tanh_eq_sinh_div_cosh]
    have htrig : Real.cos (t * Real.cosh a) = Real.cos θ₀ * Real.cos (θ₀ - t * Real.cosh a) +
        Real.sin θ₀ * Real.sin (θ₀ - t * Real.cosh a) := by
      conv_lhs => rw [show t * Real.cosh a = θ₀ - (θ₀ - t * Real.cosh a) by ring, Real.cos_sub]
    rw [htrig]
    have hsc := Real.cos_sq_add_sin_sq (θ₀ - t * Real.cosh a)
    have hch := Real.cosh_sq_sub_sinh_sq a
    generalize θ₀ - t * Real.cosh a = φ at hsc ⊢
    field_simp [hcosh_ne]; nlinarith [sq_nonneg (Real.sinh a)]
/-- Pontryagin maximization along the normal geodesic at every `t : ℝ`. -/
theorem isGreatest_pontryagin1Norm_normCovec1 (a θ₀ t : ℝ) :
    IsGreatest ((pontryagin1Norm (normCovec1 a θ₀ t)) '' controlSet1)
      (pontryagin1Norm (normCovec1 a θ₀ t) (normControl1 a θ₀ t)) := by
  have hham := hamiltonian1_normCovec1 a θ₀ t; rw [hamiltonian1_def] at hham
  have hR : √((normCovec1 a θ₀ t).2.2 ^ 2 - (normCovec1 a θ₀ t).1 ^ 2 -
      (normCovec1 a θ₀ t).2.1 ^ 2) = 1 := Real.sqrt_eq_one.mpr (by linarith)
  have hh3 : (normCovec1 a θ₀ t).2.2 < 0 := by simp [normCovec1_snd_snd, Real.cosh_pos]
  rw [((pontryagin1Norm_eq_zero_iff_region4_eq_one hh3 hR).mpr
    ⟨1, zero_le_one, by ext <;> simp [normControl1_def, normCovec1_def]⟩).2]
  exact isGreatest_pontryagin1Norm_region4_eq_one hh3 hR
/-- `normTraj1 a θ₀` is parametrized by Lorentzian arc length: `g(γ'(t), γ'(t)) = -1`. -/
theorem lorentzMetric1_deriv_normTraj1 (a θ₀ t : ℝ) :
    lorentzMetric1 (normTraj1 a θ₀ t) (deriv (normTraj1 a θ₀) t) (deriv (normTraj1 a θ₀) t) =
      -1 := by
  rw [lorentzMetric1_deriv_eq_quad (hasDerivAt_normTraj1 a θ₀ t), lorentzQuad1_def,
    normControl1_fst, normControl1_snd_fst, normControl1_snd_snd]
  linear_combination Real.sinh a ^ 2 * Real.cos_sq_add_sin_sq (θ₀ - t * Real.cosh a) -
    Real.cosh_sq_sub_sinh_sq a
/-- `normTraj1 a θ₀` is an admissible trajectory of the first problem on `[0, t₁]` (`0 ≤ t₁`). -/
theorem isAdmissible1_normTraj1 (a θ₀ : ℝ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    IsAdmissible1 (normTraj1 a θ₀) (0, 0, 0) (normTraj1 a θ₀ t₁) t₁ := by
  have hcont : ContinuousOn (normControl1 a θ₀) (Icc 0 t₁) := by
    change ContinuousOn (fun t ↦
      (Real.sinh a * Real.cos (θ₀ - t * Real.cosh a),
       Real.sinh a * Real.sin (θ₀ - t * Real.cosh a), Real.cosh a)) (Icc 0 t₁)
    fun_prop
  exact (isAdmissibleTraj_of_hasDerivAt continuous_frameEquiv12 ht₁ (normTraj1_zero a θ₀) rfl hcont
    (fun t _ ↦ normControl1_mem_controlSet1 a θ₀ t) (fun t _ ↦ hasDerivAt_normTraj1 a θ₀ t)).1
/-- For every `0 ≤ t₁`, the Lorentzian length of `normTraj1 a θ₀` on `[0, t₁]` equals `t₁`. -/
@[simp] theorem lorentzianLength1_normTraj1 (a θ₀ : ℝ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    lorentzianLength1 (normTraj1 a θ₀) t₁ = t₁ := by
  refine lorentzianLength_eq_of_arcLength lorentzMetric1 ht₁ ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Eventually.of_forall fun t _ ↦ lorentzMetric1_deriv_normTraj1 a θ₀ t
end NormalPMP1

/-! ### 4. Reachable Set, Closed Admissible Curves, and Non-Existence of Maximizers -/

section ReachabilityAndMaximizers1
private def spiralLoop1 (R t : ℝ) : ℝ × ℝ × ℝ :=
  (R * Real.sin t, R * (Real.cos t - 1), (R - R ^ 2 / 2) * t + R ^ 2 * Real.sin t / 2)
private lemma isAdmissible1_spiralLoop1 {R : ℝ} (hR : 0 ≤ R) :
    IsAdmissible1 (spiralLoop1 R) (0, 0, 0) (0, 0, Real.pi * R * (2 - R)) (2 * Real.pi) := by
  let u : ℝ → ℝ × ℝ × ℝ := fun t ↦ (R * Real.cos t, -R * Real.sin t, R)
  have h0 : spiralLoop1 R 0 = (0, 0, 0) := by ext <;> simp [spiralLoop1]
  have h1 : spiralLoop1 R (2 * Real.pi) = (0, 0, Real.pi * R * (2 - R)) := by
    ext <;> simp [spiralLoop1]; ring
  have hcont : ContinuousOn u (Icc 0 (2 * Real.pi)) := by dsimp [u]; fun_prop
  have hmem : ∀ t ∈ Icc 0 (2 * Real.pi), u t ∈ controlSet1 := fun t _ ↦ by
    rw [mem_controlSet1_iff]; dsimp [u]
    exact ⟨by linear_combination R ^ 2 * Real.cos_sq_add_sin_sq t, hR⟩
  have hder : ∀ t ∈ Icc 0 (2 * Real.pi),
      HasDerivAt (spiralLoop1 R) (frameEquiv12 (spiralLoop1 R t) (u t)) t := fun t _ ↦ by
    rw [hasDerivAt_controlSys1_iff]; dsimp [spiralLoop1, u]
    refine ⟨(Real.hasDerivAt_sin t).const_mul R,
      (((Real.hasDerivAt_cos t).sub_const 1).const_mul R).congr_deriv (by ring), ?_⟩
    have hz1 := ((hasDerivAt_id t).const_mul (R - R ^ 2 / 2)).congr_deriv (mul_one _)
    have hz2 := ((Real.hasDerivAt_sin t).const_mul (R ^ 2)).div_const 2
    exact (hz1.fun_add hz2).congr_deriv (by linear_combination R ^ 2 * Real.cos_sq_add_sin_sq t / 2)
  exact (isAdmissibleTraj_of_hasDerivAt continuous_frameEquiv12 (by positivity) h0 h1 hcont hmem
    hder).1
private lemma exists_spiral_radius_lt1 (w : ℝ) : ∃ R ≥ 0, Real.pi * R * (2 - R) < w := by
  let R : ℝ := max (|w| / Real.pi) 0 + 3
  have hR_ge3 : 3 ≤ R := by dsimp [R]; linarith [le_max_right (|w| / Real.pi) 0]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hw_le : |w| ≤ Real.pi * (R - 3) := by
    have hdiv : |w| / Real.pi ≤ R - 3 := by dsimp [R]; linarith [le_max_left (|w| / Real.pi) 0]
    linarith [(div_le_iff₀ hpi_pos).mp hdiv]
  have hquad : R - 3 < R * (R - 2) := by nlinarith
  exact ⟨R, by linarith, by linarith [mul_lt_mul_of_pos_left hquad hpi_pos, neg_abs_le w]⟩
private lemma spiral_vert_admissible1 {R T : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T) :
    ∃ t₁ > 0, ∃ γ : ℝ → ℝ × ℝ × ℝ,
      IsAdmissible1 γ (0, 0, 0) (0, 0, Real.pi * R * (2 - R) + T) t₁ ∧
        T ≤ lorentzianLength1 γ t₁ := by
  let z₀ : ℝ := Real.pi * R * (2 - R)
  let v : ℝ → ℝ × ℝ × ℝ := fun t ↦ (0, 0, z₀ + t)
  have hv_der (t : ℝ) : HasDerivAt v (frameEquiv12 (v t) (0, 0, 1)) t :=
    hasDerivAt_controlSys1_iff.mpr ⟨hasDerivAt_const t 0, hasDerivAt_const t 0,
      ((hasDerivAt_id t).const_add z₀).congr_deriv (by simp [v])⟩
  have h1 := isAdmissible1_spiralLoop1 hR
  have h2 : IsAdmissible1 v (0, 0, z₀) (0, 0, z₀ + T) T :=
    (isAdmissibleTraj_of_hasDerivAt (u := fun _ ↦ (0, 0, 1)) continuous_frameEquiv12 hT
      (by simp [v]) rfl continuousOn_const
      (fun _ _ ↦ mem_controlSet1_iff.mpr ⟨by norm_num, zero_le_one⟩) fun t _ ↦ hv_der t).1
  have hlen2 : lorentzianLength1 v T = T := by
    refine lorentzianLength_eq_of_arcLength lorentzMetric1 hT ?_
    rw [ae_restrict_iff' measurableSet_Icc]; refine Eventually.of_forall fun t _ ↦ ?_
    rw [lorentzMetric1_deriv_eq_quad (u := fun _ ↦ (0, 0, 1)) (hv_der t), lorentzQuad1_def]
    norm_num
  have hcat := h1.concat h2
  rcases (isAdmissibleTraj_def _ _ _ _ _ _).mp h1 with ⟨ht1, ⟨K1, hLip1⟩, _, h1_end, _⟩
  rcases (isAdmissibleTraj_def _ _ _ _ _ _).mp h2 with ⟨ht2, ⟨K2, hLip2⟩, h2_start, _, _⟩
  have hlen := lorentzianLength_concatTraj lorentzMetric1 ht1 ht2 (h1_end.trans h2_start.symm)
    hLip1 hLip2
  refine ⟨2 * Real.pi + T, by positivity, _, hcat, ?_⟩
  have hlen1_nn := lorentzianLength_nonneg lorentzMetric1 (spiralLoop1 R) ht1
  change T ≤ lorentzianLength lorentzMetric1 _ _; rw [hlen]
  change T ≤ lorentzianLength lorentzMetric1 _ _ + lorentzianLength1 v T; rw [hlen2]; linarith
private lemma exists_closed_length_gt1 (q : ℝ × ℝ × ℝ) (L : ℝ) :
    ∃ t₁ > 0, ∃ γ : ℝ → ℝ × ℝ × ℝ, IsAdmissible1 γ q q t₁ ∧ L < lorentzianLength1 γ t₁ := by
  obtain ⟨R, hR, hlt⟩ := exists_spiral_radius_lt1 (-|L|)
  have hT_gt : |L| < -(Real.pi * R * (2 - R)) := by linarith
  obtain ⟨t₁, ht₁, γ₀, hγ₀, hlen₀⟩ :=
    spiral_vert_admissible1 hR ((abs_nonneg L).trans hT_gt.le)
  rw [add_neg_cancel] at hγ₀
  have hγ := hγ₀.symmLeftMul frameEquiv12_symm_fderiv_symmLeftMul q
  have hq0 : symmLeftMul q (0, 0, 0) = q := by ext <;> simp [symmLeftMul_def, symmMul_def]
  rw [hq0] at hγ; rcases (isAdmissibleTraj_def _ _ _ _ _ _).mp hγ₀ with
    ⟨ht_nn, ⟨K, hLip⟩, _, _, _⟩
  refine ⟨t₁, ht₁, fun t ↦ symmLeftMul q (γ₀ t), hγ, ?_⟩
  rw [lorentzianLength1_symmLeftMul ht_nn hLip q]; linarith [le_abs_self L]
private lemma radial_mem_reachableSet1 (x₁ y₁ : ℝ) :
    (x₁, y₁, √(x₁ ^ 2 + y₁ ^ 2)) ∈ reachableSet1 (0, 0, 0) := by
  let S : ℝ := √(x₁ ^ 2 + y₁ ^ 2)
  let γ : ℝ → ℝ × ℝ × ℝ := fun t ↦ (t * x₁, t * y₁, t * S)
  let u : ℝ → ℝ × ℝ × ℝ := fun _ ↦ (x₁, y₁, S)
  have h0 : γ 0 = (0, 0, 0) := by ext <;> simp [γ]
  have h1 : γ 1 = (x₁, y₁, S) := by ext <;> simp [γ]
  have hmem : ∀ t ∈ Icc 0 1, u t ∈ controlSet1 := fun _ _ ↦ mem_controlSet1_iff_sqrt.mpr le_rfl
  have hder : ∀ t ∈ Icc 0 1, HasDerivAt γ (frameEquiv12 (γ t) (u t)) t := fun t _ ↦ by
    rw [hasDerivAt_controlSys1_iff]; dsimp [γ, u]
    exact ⟨((hasDerivAt_id t).mul_const x₁).congr_deriv (one_mul _),
      ((hasDerivAt_id t).mul_const y₁).congr_deriv (one_mul _),
      ((hasDerivAt_id t).mul_const S).congr_deriv (by ring)⟩
  exact mem_causalFuture_iff.mpr ⟨1, γ, (isAdmissibleTraj_of_hasDerivAt continuous_frameEquiv12
    zero_le_one h0 h1 continuousOn_const hmem hder).1⟩
/-- Global controllability of the first Lorentzian control system: `q₁ ∈ reachableSet1 q₀` for all
`q₀, q₁`. -/
theorem global_controllability_first (q₀ q₁ : ℝ × ℝ × ℝ) : q₁ ∈ reachableSet1 q₀ := by
  suffices huniv : ∀ p : ℝ × ℝ × ℝ, p ∈ reachableSet1 (0, 0, 0) by
    have h := huniv (symmLeftMul (symmInv q₀) q₁)
    have h0 : (0, 0, 0) = symmLeftMul (symmInv q₀) q₀ := by
      rw [symmLeftMul_def, symmInv_mul_self]; rfl
    rwa [h0, mem_causalFuture_symmLeftMul_iff frameEquiv12_symm_fderiv_symmLeftMul] at h
  intro ⟨x₁, y₁, z₁⟩
  let S : ℝ := √(x₁ ^ 2 + y₁ ^ 2)
  obtain ⟨R, hR, hz₀_lt⟩ := exists_spiral_radius_lt1 (z₁ - S)
  obtain ⟨t₁, _, γ₁, hγ₁, _⟩ := spiral_vert_admissible1 hR (sub_nonneg.mpr hz₀_lt.le)
  rw [add_sub_cancel] at hγ₁
  obtain ⟨t₂, γ₂, hγ₂⟩ := mem_causalFuture_iff.mp (radial_mem_reachableSet1 x₁ y₁)
  have hγ₂' := hγ₂.symmLeftMul frameEquiv12_symm_fderiv_symmLeftMul (0, 0, z₁ - S)
  have hp0 : symmLeftMul (0, 0, z₁ - S) (0, 0, 0) = (0, 0, z₁ - S) := by
    ext <;> simp [symmLeftMul_def, symmMul_def]
  have hp1 : symmLeftMul (0, 0, z₁ - S) (x₁, y₁, S) = (x₁, y₁, z₁) := by
    ext <;> simp [symmLeftMul_def, symmMul_def]
  rw [hp0, hp1] at hγ₂'; exact mem_causalFuture_iff.mpr ⟨t₁ + t₂, _, hγ₁.concat hγ₂'⟩
/-- The reachable set (causal future) of the first problem from any `q₀` is `Set.univ`. -/
@[simp] theorem reachableSet1_eq_univ (q₀ : ℝ × ℝ × ℝ) : reachableSet1 q₀ = Set.univ :=
  eq_univ_of_forall (global_controllability_first q₀)
/-- Through every point `q` of the Heisenberg group there exists a closed admissible trajectory of
the first problem with positive duration and positive Lorentzian length. -/
theorem exists_closed_admissible1_pos_length (q : ℝ × ℝ × ℝ) :
    ∃ t₁ > 0, ∃ γ : ℝ → ℝ × ℝ × ℝ, IsAdmissible1 γ q q t₁ ∧ 0 < lorentzianLength1 γ t₁ :=
  exists_closed_length_gt1 q 0
/-- For every pair of points `q₀, q₁`, the Lorentzian distance of the first problem is `⊤`. -/
@[simp] theorem lorentzianDist1_eq_top (q₀ q₁ : ℝ × ℝ × ℝ) : lorentzianDist1 q₀ q₁ = ⊤ := by
  have hself : lorentzianDist1 q₀ q₀ = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    obtain ⟨t₁, _, γ, hγ, hlen⟩ := exists_closed_length_gt1 q₀ r
    exact ENNReal.ofReal_coe_nnreal.symm.trans_le
      ((ENNReal.ofReal_le_ofReal hlen.le).trans (le_lorentzianDist_of_isAdmissibleTraj hγ))
  have htri := lorentzianDist_reverse_triangle (g := lorentzMetric1)
    (global_controllability_first q₀ q₀) (global_controllability_first q₀ q₁)
  change lorentzianDist1 q₀ q₀ + lorentzianDist1 q₀ q₁ ≤ lorentzianDist1 q₀ q₁ at htri
  rw [hself, top_add] at htri; exact top_unique htri
/-- No Lorentzian length maximizer of the first problem exists between any two points `q₀, q₁`. -/
theorem not_exists_isLorentzianMaximizer1 (q₀ q₁ : ℝ × ℝ × ℝ) :
    ¬ ∃ t₁ γ, IsLorentzianMaximizer1 γ q₀ q₁ t₁ :=
  not_exists_isLorentzianMaximizer_of_lorentzianDist_eq_top (lorentzianDist1_eq_top q₀ q₁)
end ReachabilityAndMaximizers1

/-! ### 5. Section 2 Completeness: Canonical PMP, Hamiltonian ODEs, and Uniqueness -/

section Section2CompletenessAndUniqueness

/-- `leftInvHam1 q p = 0` holds if and only if the canonical covector `p` vanishes. -/
theorem leftInvHam1_eq_zero_iff {q p : ℝ × ℝ × ℝ} : leftInvHam1 q p = 0 ↔ p = 0 :=
  (leftInvHam1Equiv q).map_eq_zero_iff

/-- Canonical coordinate expression of `pontryagin1 ν (leftInvHam1 q p) u` matching
`⟨p, ∑ u_i X_i(q)⟩ - ν √(u₃² - u₁² - u₂²)`. -/
theorem pontryagin1_leftInvHam1 (ν : ℝ) (q p u : ℝ × ℝ × ℝ) :
    pontryagin1 ν (leftInvHam1 q p) u =
      p.1 * (frameEquiv12 q u).1 + p.2.1 * (frameEquiv12 q u).2.1 +
        p.2.2 * (frameEquiv12 q u).2.2 - ν * √(u.2.2 ^ 2 - u.1 ^ 2 - u.2.1 ^ 2) := by
  rw [pontryagin1_def, ← pair_frameEquiv12_eq_leftInvHam1]

/-- Partial derivatives of `q ↦ pontryagin1 ν (leftInvHam1 q p) u` with respect to `x, y, z`,
yielding `-∂h_u^ν / ∂q = (-c u₂ / 2, c u₁ / 2, 0)`. -/
theorem partial_pontryagin1_leftInvHam1 (ν : ℝ) (q p u : ℝ × ℝ × ℝ) :
    HasDerivAt (fun x ↦ pontryagin1 ν (leftInvHam1 (x, q.2.1, q.2.2) p) u)
      (p.2.2 * u.2.1 / 2) q.1 ∧
    HasDerivAt (fun y ↦ pontryagin1 ν (leftInvHam1 (q.1, y, q.2.2) p) u)
      (-p.2.2 * u.1 / 2) q.2.1 ∧
    HasDerivAt (fun z ↦ pontryagin1 ν (leftInvHam1 (q.1, q.2.1, z) p) u) 0 q.2.2 := by
  refine ⟨?_, ?_, ?_⟩
  · refine (((hasDerivAt_id q.1).const_mul (p.2.2 * u.2.1 / 2)).add_const
      (pontryagin1 ν (leftInvHam1 (0, q.2.1, q.2.2) p) u) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by
        dsimp; simp only [pontryagin1_def, leftInvHam1_def]; ring)).congr_deriv (by ring)
  · refine (((hasDerivAt_id q.2.1).const_mul (-p.2.2 * u.1 / 2)).add_const
      (pontryagin1 ν (leftInvHam1 (q.1, 0, q.2.2) p) u) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        dsimp; simp only [pontryagin1_def, leftInvHam1_def]; ring)).congr_deriv (by ring)
  · exact (hasDerivAt_const q.2.2 (pontryagin1 ν (leftInvHam1 q p) u)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [pontryagin1_def, leftInvHam1_def])

/-- Equivalence between the left-invariant adjoint ODE `h₁' = -h₃ u₂`, `h₂' = h₃ u₁`, `h₃' = 0`
for `h(s) = leftInvHam1 (q s) (p s)` and the canonical adjoint ODE `a' = -c u₂ / 2`,
`b' = c u₁ / 2`, `c' = 0` along any state curve solving `q' = frameEquiv12 q u`. -/
theorem hasDerivAt_leftInvHam1_iff_canonAdjoint1 {q p u : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (hq : HasDerivAt q (frameEquiv12 (q t) (u t)) t) :
    HasDerivAt (fun s ↦ leftInvHam1 (q s) (p s))
        (-(leftInvHam1 (q t) (p t)).2.2 * (u t).2.1,
          (leftInvHam1 (q t) (p t)).2.2 * (u t).1, 0) t ↔
      HasDerivAt p (-(p t).2.2 * (u t).2.1 / 2, (p t).2.2 * (u t).1 / 2, 0) t := by
  refine ⟨fun hh ↦ ?_, hasDerivAt_leftInvHam1_of_adjoint (u := u t) hq⟩
  obtain ⟨hq1, hq2, _⟩ := hasDerivAt_controlSys1_iff.mp hq
  obtain ⟨hh1, hh2, hh3⟩ := hasDerivAt_prod3_iff.mp hh
  rw [hasDerivAt_prod3_iff]
  have hp1 : (fun s ↦ (p s).1) = fun s ↦
      (leftInvHam1 (q s) (p s)).1 + (leftInvHam1 (q s) (p s)).2.2 * (q s).2.1 / 2 := by
    funext s; simp only [leftInvHam1_fst, leftInvHam1_snd_snd]; ring
  have hp2 : (fun s ↦ (p s).2.1) = fun s ↦
      (leftInvHam1 (q s) (p s)).2.1 - (leftInvHam1 (q s) (p s)).2.2 * (q s).1 / 2 := by
    funext s; simp only [leftInvHam1_snd_fst, leftInvHam1_snd_snd]; ring
  refine ⟨?_, ?_, hh3⟩
  · rw [hp1]
    exact (hh1.fun_add ((hh3.fun_mul hq2).div_const 2)).congr_deriv
      (by simp only [leftInvHam1_snd_snd]; ring)
  · rw [hp2]
    exact (hh2.fun_sub ((hh3.fun_mul hq1).div_const 2)).congr_deriv
      (by simp only [leftInvHam1_snd_snd]; ring)

/-- Any control `u ∈ controlSet1` with `u₃ = 0` vanishes identically (line 209). -/
theorem eq_zero_of_mem_controlSet1_of_snd_snd_eq_zero {u : ℝ × ℝ × ℝ}
    (hu : u ∈ controlSet1) (hu3 : u.2.2 = 0) : u = 0 := by
  rcases mem_controlSet1_iff.mp hu with ⟨hq, _⟩; rw [hu3] at hq
  have hsum : u.1 ^ 2 + u.2.1 ^ 2 ≤ 0 := by linarith
  exact Prod.ext (by change u.1 = 0; nlinarith [sq_nonneg u.1, sq_nonneg u.2.1])
    (Prod.ext (by change u.2.1 = 0; nlinarith [sq_nonneg u.1, sq_nonneg u.2.1]) hu3)

/-- Exhaustive four-region partition of covector space `ℝ × ℝ × ℝ` matching lines 195, 212, 217,
and 227 of Subsection 2.2. -/
theorem covector_quad_trichotomy1 (h : ℝ × ℝ × ℝ) :
    (h.1 ^ 2 + h.2.1 ^ 2 - h.2.2 ^ 2 ≤ 0 ∧ 0 ≤ h.2.2) ∨
    (h.1 ^ 2 + h.2.1 ^ 2 - h.2.2 ^ 2 = 0 ∧ h.2.2 < 0) ∨
    (h.1 ^ 2 + h.2.1 ^ 2 - h.2.2 ^ 2 < 0 ∧ h.2.2 < 0) ∨
    0 < h.1 ^ 2 + h.2.1 ^ 2 - h.2.2 ^ 2 := by
  rcases lt_trichotomy (h.1 ^ 2 + h.2.1 ^ 2 - h.2.2 ^ 2) 0 with hlt | heq | hgt
  · exact (le_or_gt 0 h.2.2).imp (fun hh3 ↦ ⟨hlt.le, hh3⟩)
      (fun hh3 ↦ Or.inr (Or.inl ⟨hlt, hh3⟩))
  · exact (le_or_gt 0 h.2.2).imp (fun hh3 ↦ ⟨heq.le, hh3⟩) (fun hh3 ↦ Or.inl ⟨heq, hh3⟩)
  · exact Or.inr (Or.inr (Or.inr hgt))

/-- Canonical covector curve `p(t) = (leftInvHam1Equiv (abnTraj1 θ₀ t)).symm (abnCovec1 θ₀ t)`
along the abnormal extremal trajectory `abnTraj1 θ₀`. -/
def abnCanonCovec1 (θ₀ t : ℝ) : ℝ × ℝ × ℝ :=
  (leftInvHam1Equiv (abnTraj1 θ₀ t)).symm (abnCovec1 θ₀ t)
lemma abnCanonCovec1_def (θ₀ t : ℝ) :
    abnCanonCovec1 θ₀ t = (leftInvHam1Equiv (abnTraj1 θ₀ t)).symm (abnCovec1 θ₀ t) := by rfl

/-- Applying `leftInvHam1` to `(abnTraj1 θ₀ t, abnCanonCovec1 θ₀ t)` recovers `abnCovec1 θ₀ t`. -/
@[simp, grind =] theorem leftInvHam1_abnCanonCovec1 (θ₀ t : ℝ) :
    leftInvHam1 (abnTraj1 θ₀ t) (abnCanonCovec1 θ₀ t) = abnCovec1 θ₀ t :=
  (leftInvHam1Equiv (abnTraj1 θ₀ t)).apply_symm_apply (abnCovec1 θ₀ t)

/-- Nontriviality of the abnormal canonical covector `abnCanonCovec1 θ₀ t ≠ 0`. -/
theorem abnCanonCovec1_ne_zero (θ₀ t : ℝ) : abnCanonCovec1 θ₀ t ≠ 0 := by
  intro h0
  apply abnCovec1_ne_zero θ₀ t
  rw [← leftInvHam1_abnCanonCovec1 θ₀ t, h0, leftInvHam1_eq_zero_iff]

/-- `abnCanonCovec1 θ₀` satisfies the canonical adjoint ODE `a' = -c u₂ / 2`, `b' = c u₁ / 2`,
`c' = 0` along `abnTraj1 θ₀`. -/
theorem hasDerivAt_abnCanonCovec1 (θ₀ t : ℝ) :
    HasDerivAt (abnCanonCovec1 θ₀)
      (-(abnCanonCovec1 θ₀ t).2.2 * (abnControl1 θ₀ t).2.1 / 2,
       (abnCanonCovec1 θ₀ t).2.2 * (abnControl1 θ₀ t).1 / 2, 0) t := by
  have hiff := hasDerivAt_leftInvHam1_iff_canonAdjoint1
    (p := abnCanonCovec1 θ₀) (u := abnControl1 θ₀) (hasDerivAt_abnTraj1 θ₀ t)
  simp only [leftInvHam1_abnCanonCovec1] at hiff
  exact hiff.mp (hasDerivAt_abnCovec1 θ₀ t)

/-- Full abnormal Pontryagin Maximum Principle condition along `(abnTraj1 θ₀, abnCanonCovec1 θ₀)`:
nontriviality `abnCovec1 θ₀ t ≠ 0 ∧ abnCanonCovec1 θ₀ t ≠ 0` and Pontryagin maximization of
`pontryagin1Abn` on `controlSet1` at `abnControl1 θ₀ t`. -/
theorem abnTraj1_pmp_extremal (θ₀ t : ℝ) :
    abnCovec1 θ₀ t ≠ 0 ∧ abnCanonCovec1 θ₀ t ≠ 0 ∧
      IsGreatest ((pontryagin1Abn (abnCovec1 θ₀ t)) '' controlSet1)
        (pontryagin1Abn (abnCovec1 θ₀ t) (abnControl1 θ₀ t)) :=
  ⟨abnCovec1_ne_zero θ₀ t, abnCanonCovec1_ne_zero θ₀ t, isGreatest_pontryagin1Abn_abnCovec1 θ₀ t⟩

/-- Global boundedness characterization across all covectors `h : ℝ × ℝ × ℝ`:
`pontryagin1Norm h` is bounded above on `controlSet1` if and only if `h₃ < 0` and
`1 ≤ √(h₃² - h₁² - h₂²)`. -/
theorem bddAbove_pontryagin1Norm_iff (h : ℝ × ℝ × ℝ) :
    BddAbove ((pontryagin1Norm h) '' controlSet1) ↔
      h.2.2 < 0 ∧ 1 ≤ √(h.2.2 ^ 2 - h.1 ^ 2 - h.2.1 ^ 2) := by
  constructor
  · intro hbdd
    rcases covector_quad_trichotomy1 h with ⟨hq, hh3⟩ | ⟨hq, hh3⟩ | ⟨hq, hh3⟩ | hq
    · exact absurd hbdd (not_bddAbove_pontryagin1Norm_region1 (by rwa [lorentzQuad1_def]) hh3)
    · exact absurd hbdd (not_bddAbove_pontryagin1Norm_region3 (by rwa [lorentzQuad1_def]) hh3)
    · refine ⟨hh3, ?_⟩
      by_contra hlt; push Not at hlt
      exact not_bddAbove_pontryagin1Norm_region4_lt_one (by rwa [lorentzQuad1_def]) hh3 hlt hbdd
    · exact absurd hbdd (not_bddAbove_pontryagin1Norm_region2 (by rwa [lorentzQuad1_def]))
  · rintro ⟨hh3, hR⟩
    rcases eq_or_lt_of_le hR with heq | hgt
    · exact (isGreatest_pontryagin1Norm_region4_eq_one hh3 heq.symm).bddAbove
    · exact (isGreatest_pontryagin1Norm_region4_gt_one hh3 hgt).1.bddAbove

private lemma hasDerivAt_quad_half1 (α β γ δ x : ℝ) :
    HasDerivAt (fun s ↦ (α * (β + γ * s) ^ 2 + δ) / 2) (α * γ * (β + γ * x)) x := by
  have hg : HasDerivAt (fun s ↦ β + γ * s) γ x :=
    (((hasDerivAt_id x).const_mul γ).const_add β).congr_deriv (by ring)
  exact ((((hg.fun_mul hg).const_mul α).add_const δ).div_const 2 |>.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by dsimp; ring)).congr_deriv (by ring)

/-- Partial derivatives of the canonical normal Hamiltonian
`H(q, p) = hamiltonian1 (leftInvHam1 q p)` with respect to `p = (a, b, c)` and `q = (x, y, z)`,
matching Eqs. (7)–(10) (lines 317–322). -/
theorem partial_hamiltonian1_leftInvHam1 (q p : ℝ × ℝ × ℝ) :
    let h := leftInvHam1 q p
    HasDerivAt (fun a ↦ hamiltonian1 (leftInvHam1 q (a, p.2.1, p.2.2))) h.1 p.1 ∧
    HasDerivAt (fun b ↦ hamiltonian1 (leftInvHam1 q (p.1, b, p.2.2))) h.2.1 p.2.1 ∧
    HasDerivAt (fun c ↦ hamiltonian1 (leftInvHam1 q (p.1, p.2.1, c)))
      (-q.2.1 * h.1 / 2 + q.1 * h.2.1 / 2 - h.2.2) p.2.2 ∧
    HasDerivAt (fun x ↦ hamiltonian1 (leftInvHam1 (x, q.2.1, q.2.2) p))
      (p.2.2 * h.2.1 / 2) q.1 ∧
    HasDerivAt (fun y ↦ hamiltonian1 (leftInvHam1 (q.1, y, q.2.2) p))
      (-p.2.2 * h.1 / 2) q.2.1 ∧
    HasDerivAt (fun z ↦ hamiltonian1 (leftInvHam1 (q.1, q.2.1, z) p)) 0 q.2.2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hasDerivAt_quad_half1 1 (-p.2.2 * q.2.1 / 2) 1
      ((leftInvHam1 q p).2.1 ^ 2 - (leftInvHam1 q p).2.2 ^ 2) p.1).congr_of_eventuallyEq
      (Eventually.of_forall fun a ↦ by
        simp only [hamiltonian1_def, leftInvHam1_fst, leftInvHam1_snd_fst, leftInvHam1_snd_snd]
        ring)).congr_deriv (by rw [leftInvHam1_fst]; ring)
  · exact ((hasDerivAt_quad_half1 1 (p.2.2 * q.1 / 2) 1
      ((leftInvHam1 q p).1 ^ 2 - (leftInvHam1 q p).2.2 ^ 2) p.2.1).congr_of_eventuallyEq
      (Eventually.of_forall fun b ↦ by
        simp only [hamiltonian1_def, leftInvHam1_fst, leftInvHam1_snd_fst, leftInvHam1_snd_snd]
        ring)).congr_deriv (by rw [leftInvHam1_snd_fst]; ring)
  · have hc := ((hasDerivAt_quad_half1 1 p.1 (-q.2.1 / 2) 0 p.2.2).fun_add
      (hasDerivAt_quad_half1 1 p.2.1 (q.1 / 2) 0 p.2.2)).fun_add
      (hasDerivAt_quad_half1 (-1) 0 1 0 p.2.2)
    exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun c ↦ by
      dsimp; rw [hamiltonian1_def, leftInvHam1_def]; ring)).congr_deriv
      (by rw [leftInvHam1_def]; ring)
  · exact ((hasDerivAt_quad_half1 1 p.2.1 (p.2.2 / 2)
      ((leftInvHam1 q p).1 ^ 2 - (leftInvHam1 q p).2.2 ^ 2) q.1).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by
        simp only [hamiltonian1_def, leftInvHam1_fst, leftInvHam1_snd_fst, leftInvHam1_snd_snd]
        ring)).congr_deriv (by rw [leftInvHam1_snd_fst]; ring)
  · exact ((hasDerivAt_quad_half1 1 p.1 (-p.2.2 / 2)
      ((leftInvHam1 q p).2.1 ^ 2 - (leftInvHam1 q p).2.2 ^ 2) q.2.1).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        simp only [hamiltonian1_def, leftInvHam1_fst, leftInvHam1_snd_fst, leftInvHam1_snd_snd]
        ring)).congr_deriv (by rw [leftInvHam1_fst]; ring)
  · exact (hasDerivAt_const q.2.2 (hamiltonian1 (leftInvHam1 q p))).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [hamiltonian1_def, leftInvHam1_def])

/-- Equivalence between canonical Hamilton's equations for
`H(q, p) = hamiltonian1 (leftInvHam1 q p)` and the left-invariant normal ODE system
Eqs. (7)–(10) (`q' = frameEquiv12 q (h₁, h₂, -h₃)`, `h₁' = -h₂ h₃`, `h₂' = h₁ h₃`,
`h₃' = 0`) for `h(s) = leftInvHam1 (q s) (p s)`. -/
theorem hamiltonian1_canonical_ode_iff {q p : ℝ → ℝ × ℝ × ℝ} {t : ℝ} :
    (let h := leftInvHam1 (q t) (p t);
      HasDerivAt q (h.1, h.2.1, -(q t).2.1 * h.1 / 2 + (q t).1 * h.2.1 / 2 - h.2.2) t ∧
        HasDerivAt p (-(p t).2.2 * h.2.1 / 2, (p t).2.2 * h.1 / 2, 0) t) ↔
      (let h := fun s ↦ leftInvHam1 (q s) (p s);
        HasDerivAt q (frameEquiv12 (q t) ((h t).1, (h t).2.1, -(h t).2.2)) t ∧
          HasDerivAt h (-(h t).2.1 * (h t).2.2, (h t).1 * (h t).2.2, 0) t) := by
  dsimp only
  let u : ℝ → ℝ × ℝ × ℝ := fun s ↦
    ((leftInvHam1 (q s) (p s)).1, (leftInvHam1 (q s) (p s)).2.1, -(leftInvHam1 (q s) (p s)).2.2)
  have hframe : ((leftInvHam1 (q t) (p t)).1, (leftInvHam1 (q t) (p t)).2.1,
      -(q t).2.1 * (leftInvHam1 (q t) (p t)).1 / 2 +
        (q t).1 * (leftInvHam1 (q t) (p t)).2.1 / 2 - (leftInvHam1 (q t) (p t)).2.2) =
      frameEquiv12 (q t) (u t) := by
    rw [frameEquiv12_def]
    refine Prod.ext (by dsimp [u]) (Prod.ext (by dsimp [u]) (by dsimp [u]; ring))
  rw [hframe]; refine and_congr_right fun hq ↦ ?_
  have hp_eq : (-(p t).2.2 * (leftInvHam1 (q t) (p t)).2.1 / 2,
      (p t).2.2 * (leftInvHam1 (q t) (p t)).1 / 2, (0 : ℝ)) =
      (-(p t).2.2 * (u t).2.1 / 2, (p t).2.2 * (u t).1 / 2, 0) :=
    Prod.ext (by dsimp [u]) (Prod.ext (by dsimp [u]) rfl)
  have hh_eq : (-((leftInvHam1 (q t) (p t)).2.1) * (leftInvHam1 (q t) (p t)).2.2,
      (leftInvHam1 (q t) (p t)).1 * (leftInvHam1 (q t) (p t)).2.2, (0 : ℝ)) =
      (-(leftInvHam1 (q t) (p t)).2.2 * (u t).2.1,
        (leftInvHam1 (q t) (p t)).2.2 * (u t).1, 0) :=
    Prod.ext (by dsimp [u]; ring) (Prod.ext (by dsimp [u]; ring) rfl)
  rw [hp_eq, hh_eq, (hasDerivAt_leftInvHam1_iff_canonAdjoint1 hq).symm]

/-- Canonical covector curve
`p(t) = (leftInvHam1Equiv (normTraj1 a θ₀ t)).symm (normCovec1 a θ₀ t)` along the normal geodesic
`normTraj1 a θ₀`. -/
def normCanonCovec1 (a θ₀ t : ℝ) : ℝ × ℝ × ℝ :=
  (leftInvHam1Equiv (normTraj1 a θ₀ t)).symm (normCovec1 a θ₀ t)
lemma normCanonCovec1_def (a θ₀ t : ℝ) :
    normCanonCovec1 a θ₀ t = (leftInvHam1Equiv (normTraj1 a θ₀ t)).symm (normCovec1 a θ₀ t) := by
  rfl

/-- Applying `leftInvHam1` to `(normTraj1 a θ₀ t, normCanonCovec1 a θ₀ t)` recovers
`normCovec1 a θ₀ t`. -/
@[simp, grind =] theorem leftInvHam1_normCanonCovec1 (a θ₀ t : ℝ) :
    leftInvHam1 (normTraj1 a θ₀ t) (normCanonCovec1 a θ₀ t) = normCovec1 a θ₀ t :=
  (leftInvHam1Equiv (normTraj1 a θ₀ t)).apply_symm_apply (normCovec1 a θ₀ t)

/-- `(normTraj1 a θ₀, normCanonCovec1 a θ₀)` solves the full canonical normal Hamiltonian ODE
system Eqs. (7)–(10) (lines 317–322). -/
theorem hasDerivAt_normCanonCovec1 (a θ₀ t : ℝ) :
    let q := normTraj1 a θ₀
    let p := normCanonCovec1 a θ₀
    let h := normCovec1 a θ₀ t
    HasDerivAt q (h.1, h.2.1, -(q t).2.1 * h.1 / 2 + (q t).1 * h.2.1 / 2 - h.2.2) t ∧
      HasDerivAt p (-(p t).2.2 * h.2.1 / 2, (p t).2.2 * h.1 / 2, 0) t := by
  have hiff := hamiltonian1_canonical_ode_iff (q := normTraj1 a θ₀)
    (p := normCanonCovec1 a θ₀) (t := t)
  dsimp only at hiff ⊢
  simp only [leftInvHam1_normCanonCovec1] at hiff
  refine hiff.mpr ⟨?_, hasDerivAt_normCovec1 a θ₀ t⟩
  convert hasDerivAt_normTraj1 a θ₀ t using 2
  rw [normControl1_def, normCovec1_def]; ext <;> simp

/-- Full normal Pontryagin Maximum Principle condition along
`(normTraj1 a θ₀, normCanonCovec1 a θ₀)`: nontriviality
`normCovec1 a θ₀ t ≠ 0 ∧ normCanonCovec1 a θ₀ t ≠ 0` and Pontryagin maximization of
`pontryagin1Norm` on `controlSet1` at `normControl1 a θ₀ t`. -/
theorem normTraj1_pmp_extremal (a θ₀ t : ℝ) :
    normCovec1 a θ₀ t ≠ 0 ∧ normCanonCovec1 a θ₀ t ≠ 0 ∧
      IsGreatest ((pontryagin1Norm (normCovec1 a θ₀ t)) '' controlSet1)
        (pontryagin1Norm (normCovec1 a θ₀ t) (normControl1 a θ₀ t)) := by
  have hcov : normCovec1 a θ₀ t ≠ 0 := by
    intro h0
    have h3 : (normCovec1 a θ₀ t).2.2 = 0 := congrArg (fun v : ℝ × ℝ × ℝ ↦ v.2.2) h0
    rw [normCovec1_snd_snd] at h3
    linarith [Real.cosh_pos a]
  refine ⟨hcov, fun hp ↦ hcov ?_, isGreatest_pontryagin1Norm_normCovec1 a θ₀ t⟩
  rw [← leftInvHam1_normCanonCovec1 a θ₀ t, hp, leftInvHam1_eq_zero_iff]

/-- Uniqueness for the vertical Hamiltonian ODE `h₁' = -h₂ h₃`, `h₂' = h₁ h₃`, `h₃' = 0`: any
global solution starting at `(h₁₀, h₂₀, h₃₀)` equals the trigonometric rotation
`(h₁₀ cos(h₃₀ t) - h₂₀ sin(h₃₀ t), h₁₀ sin(h₃₀ t) + h₂₀ cos(h₃₀ t), h₃₀)`. -/
theorem eq_trig_covec1_of_ode {h : ℝ → ℝ × ℝ × ℝ} {h₁₀ h₂₀ h₃₀ : ℝ}
    (hh : ∀ t : ℝ, HasDerivAt h (-(h t).2.1 * (h t).2.2, (h t).1 * (h t).2.2, 0) t)
    (h0 : h 0 = (h₁₀, h₂₀, h₃₀)) (t : ℝ) :
    h t = (h₁₀ * Real.cos (h₃₀ * t) - h₂₀ * Real.sin (h₃₀ * t),
      h₁₀ * Real.sin (h₃₀ * t) + h₂₀ * Real.cos (h₃₀ * t), h₃₀) := by
  have hh3 : ∀ s : ℝ, (h s).2.2 = h₃₀ := fun s ↦ by
    have hc := is_const_of_deriv_eq_zero
      (fun τ ↦ (hasDerivAt_prod3_iff.mp (hh τ)).2.2.differentiableAt)
      (fun τ ↦ (hasDerivAt_prod3_iff.mp (hh τ)).2.2.deriv) s 0
    rw [hc, h0]
  let A : ℝ → ℝ := fun s ↦ (h s).1 * Real.cos (h₃₀ * s) + (h s).2.1 * Real.sin (h₃₀ * s)
  let B : ℝ → ℝ := fun s ↦ -(h s).1 * Real.sin (h₃₀ * s) + (h s).2.1 * Real.cos (h₃₀ * s)
  have hA_der : ∀ s : ℝ, HasDerivAt A 0 s := fun s ↦ by
    obtain ⟨h1, h2, _⟩ := hasDerivAt_prod3_iff.mp (hh s)
    have harg : HasDerivAt (fun τ ↦ h₃₀ * τ) h₃₀ s :=
      ((hasDerivAt_id s).const_mul h₃₀).congr_deriv (mul_one _)
    have hd := (h1.fun_mul (Real.hasDerivAt_cos _ |>.comp s harg)).fun_add
      (h2.fun_mul (Real.hasDerivAt_sin _ |>.comp s harg))
    refine hd.congr_deriv ?_
    dsimp; rw [hh3 s]; ring
  have hB_der : ∀ s : ℝ, HasDerivAt B 0 s := fun s ↦ by
    obtain ⟨h1, h2, _⟩ := hasDerivAt_prod3_iff.mp (hh s)
    have harg : HasDerivAt (fun τ ↦ h₃₀ * τ) h₃₀ s :=
      ((hasDerivAt_id s).const_mul h₃₀).congr_deriv (mul_one _)
    have hd := (h1.neg.fun_mul (Real.hasDerivAt_sin _ |>.comp s harg)).fun_add
      (h2.fun_mul (Real.hasDerivAt_cos _ |>.comp s harg))
    refine hd.congr_deriv ?_
    dsimp; rw [hh3 s]; ring
  have hAt : A t = h₁₀ := by
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hA_der s).differentiableAt)
      (fun s ↦ (hA_der s).deriv) t 0
    rw [hc]; dsimp [A]; rw [h0]; simp
  have hBt : B t = h₂₀ := by
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hB_der s).differentiableAt)
      (fun s ↦ (hB_der s).deriv) t 0
    rw [hc]; dsimp [B]; rw [h0]; simp
  have hsc := Real.cos_sq_add_sin_sq (h₃₀ * t)
  refine Prod.ext ?_ (Prod.ext ?_ (hh3 t))
  · dsimp [A, B] at hAt hBt
    linear_combination Real.cos (h₃₀ * t) * hAt - Real.sin (h₃₀ * t) * hBt - (h t).1 * hsc
  · dsimp [A, B] at hAt hBt
    linear_combination Real.sin (h₃₀ * t) * hAt + Real.cos (h₃₀ * t) * hBt - (h t).2.1 * hsc

/-- Uniqueness for the abnormal left-invariant adjoint ODE along `abnControl1 θ₀`: any global
solution starting at `(cos θ₀, sin θ₀, -1)` equals `abnCovec1 θ₀`. -/
theorem eq_abnCovec1_of_ode {h : ℝ → ℝ × ℝ × ℝ} {θ₀ : ℝ}
    (hh : ∀ t : ℝ, HasDerivAt h
      (-(h t).2.2 * (abnControl1 θ₀ t).2.1, (h t).2.2 * (abnControl1 θ₀ t).1, 0) t)
    (h0 : h 0 = (Real.cos θ₀, Real.sin θ₀, -1)) (t : ℝ) :
    h t = abnCovec1 θ₀ t := by
  have hh3 : ∀ s : ℝ, (h s).2.2 = -1 := fun s ↦ by
    have hc := is_const_of_deriv_eq_zero
      (fun τ ↦ (hasDerivAt_prod3_iff.mp (hh τ)).2.2.differentiableAt)
      (fun τ ↦ (hasDerivAt_prod3_iff.mp (hh τ)).2.2.deriv) s 0
    rw [hc, h0]
  have hd1 : ∀ s : ℝ, HasDerivAt (fun τ ↦ (h τ).1 - (abnCovec1 θ₀ τ).1) 0 s := fun s ↦ by
    have h1 := (hasDerivAt_prod3_iff.mp (hh s)).1
    have h2 := (hasDerivAt_prod3_iff.mp (hasDerivAt_abnCovec1 θ₀ s)).1
    refine (h1.fun_sub h2).congr_deriv ?_
    dsimp; rw [hh3 s, abnCovec1_snd_snd]; ring
  have hd2 : ∀ s : ℝ, HasDerivAt (fun τ ↦ (h τ).2.1 - (abnCovec1 θ₀ τ).2.1) 0 s := fun s ↦ by
    have h1 := (hasDerivAt_prod3_iff.mp (hh s)).2.1
    have h2 := (hasDerivAt_prod3_iff.mp (hasDerivAt_abnCovec1 θ₀ s)).2.1
    refine (h1.fun_sub h2).congr_deriv ?_
    dsimp; rw [hh3 s, abnCovec1_snd_snd]; ring
  have hc1 := is_const_of_deriv_eq_zero (fun s ↦ (hd1 s).differentiableAt)
    (fun s ↦ (hd1 s).deriv) t 0
  have hc2 := is_const_of_deriv_eq_zero (fun s ↦ (hd2 s).differentiableAt)
    (fun s ↦ (hd2 s).deriv) t 0
  change (h t).1 - (abnCovec1 θ₀ t).1 = (h 0).1 - (abnCovec1 θ₀ 0).1 at hc1
  change (h t).2.1 - (abnCovec1 θ₀ t).2.1 = (h 0).2.1 - (abnCovec1 θ₀ 0).2.1 at hc2
  rw [h0] at hc1 hc2
  simp only [sub_zero, abnCovec1_fst, abnCovec1_snd_fst, sub_self] at hc1 hc2
  refine Prod.ext (sub_eq_zero.mp hc1) (Prod.ext (sub_eq_zero.mp hc2) ?_)
  rw [hh3 t, abnCovec1_snd_snd]

/-- Uniqueness for the normal vertical Hamiltonian ODE Eqs. (7)–(9): any global
solution starting at `(sinh a cos θ₀, sinh a sin θ₀, -cosh a)` equals `normCovec1 a θ₀`. -/
theorem eq_normCovec1_of_ode {h : ℝ → ℝ × ℝ × ℝ} {a θ₀ : ℝ}
    (hh : ∀ t : ℝ, HasDerivAt h (-(h t).2.1 * (h t).2.2, (h t).1 * (h t).2.2, 0) t)
    (h0 : h 0 = (Real.sinh a * Real.cos θ₀, Real.sinh a * Real.sin θ₀, -Real.cosh a)) (t : ℝ) :
    h t = normCovec1 a θ₀ t := by
  rw [eq_trig_covec1_of_ode hh h0 t, normCovec1_def]
  have hcos : Real.cos (-Real.cosh a * t) = Real.cos (t * Real.cosh a) := by
    rw [← Real.cos_neg]; congr 1; ring
  have hsin : Real.sin (-Real.cosh a * t) = -Real.sin (t * Real.cosh a) := by
    rw [← Real.sin_neg]; congr 1; ring
  rw [hcos, hsin, Real.cos_sub, Real.sin_sub]
  ext <;> dsimp <;> ring

/-- Uniqueness of solutions to the horizontal-frame control ODE `q' = frameEquiv12 q u` from
matching initial states `q₁ 0 = q₂ 0`. -/
theorem eq_of_hasDerivAt_frameEquiv12 {q₁ q₂ u : ℝ → ℝ × ℝ × ℝ}
    (hq₁ : ∀ t : ℝ, HasDerivAt q₁ (frameEquiv12 (q₁ t) (u t)) t)
    (hq₂ : ∀ t : ℝ, HasDerivAt q₂ (frameEquiv12 (q₂ t) (u t)) t)
    (h0 : q₁ 0 = q₂ 0) (t : ℝ) : q₁ t = q₂ t := by
  have hd1 : ∀ s : ℝ, HasDerivAt (fun τ ↦ (q₁ τ).1 - (q₂ τ).1) 0 s := fun s ↦
    ((hasDerivAt_controlSys1_iff.mp (hq₁ s)).1.fun_sub
      (hasDerivAt_controlSys1_iff.mp (hq₂ s)).1).congr_deriv (sub_self _)
  have hd2 : ∀ s : ℝ, HasDerivAt (fun τ ↦ (q₁ τ).2.1 - (q₂ τ).2.1) 0 s := fun s ↦
    ((hasDerivAt_controlSys1_iff.mp (hq₁ s)).2.1.fun_sub
      (hasDerivAt_controlSys1_iff.mp (hq₂ s)).2.1).congr_deriv (sub_self _)
  have h1 : ∀ s : ℝ, (q₁ s).1 = (q₂ s).1 := fun s ↦ by
    have hc := is_const_of_deriv_eq_zero (fun τ ↦ (hd1 τ).differentiableAt)
      (fun τ ↦ (hd1 τ).deriv) s 0
    rw [h0, sub_self] at hc; exact sub_eq_zero.mp hc
  have h2 : ∀ s : ℝ, (q₁ s).2.1 = (q₂ s).2.1 := fun s ↦ by
    have hc := is_const_of_deriv_eq_zero (fun τ ↦ (hd2 τ).differentiableAt)
      (fun τ ↦ (hd2 τ).deriv) s 0
    rw [h0, sub_self] at hc; exact sub_eq_zero.mp hc
  have hd3 : ∀ s : ℝ, HasDerivAt (fun τ ↦ (q₁ τ).2.2 - (q₂ τ).2.2) 0 s := fun s ↦ by
    refine ((hasDerivAt_controlSys1_iff.mp (hq₁ s)).2.2.fun_sub
      (hasDerivAt_controlSys1_iff.mp (hq₂ s)).2.2).congr_deriv ?_
    rw [h1 s, h2 s]; ring
  have hc3 := is_const_of_deriv_eq_zero (fun s ↦ (hd3 s).differentiableAt)
    (fun s ↦ (hd3 s).deriv) t 0
  rw [h0, sub_self] at hc3
  exact Prod.ext (h1 t) (Prod.ext (h2 t) (sub_eq_zero.mp hc3))

/-- Uniqueness for the abnormal state ODE `q' = frameEquiv12 q (abnControl1 θ₀ t)` starting at
`(0, 0, 0)`. -/
theorem eq_abnTraj1_of_ode {q : ℝ → ℝ × ℝ × ℝ} {θ₀ : ℝ}
    (hq : ∀ t : ℝ, HasDerivAt q (frameEquiv12 (q t) (abnControl1 θ₀ t)) t)
    (h0 : q 0 = (0, 0, 0)) (t : ℝ) : q t = abnTraj1 θ₀ t :=
  eq_of_hasDerivAt_frameEquiv12 hq (hasDerivAt_abnTraj1 θ₀) (h0.trans (abnTraj1_zero θ₀).symm) t

/-- Uniqueness for the normal state ODE `q' = frameEquiv12 q (normControl1 a θ₀ t)` starting at
`(0, 0, 0)`. -/
theorem eq_normTraj1_of_ode {q : ℝ → ℝ × ℝ × ℝ} {a θ₀ : ℝ}
    (hq : ∀ t : ℝ, HasDerivAt q (frameEquiv12 (q t) (normControl1 a θ₀ t)) t)
    (h0 : q 0 = (0, 0, 0)) (t : ℝ) : q t = normTraj1 a θ₀ t :=
  eq_of_hasDerivAt_frameEquiv12 hq (hasDerivAt_normTraj1 a θ₀)
    (h0.trans (normTraj1_zero a θ₀).symm) t

/-- Concrete sign-slip witness for `main.tex` line 145 (`+ ν` vs `- ν` at `ν = -1`): at
`h = (0, 0, -1)` and unit-speed control `u = (0, 0, 1) ∈ controlSet1`, the `+ ν` formula of line 145
evaluates to `-2`, whereas `pontryagin1 (-1) h u = pontryagin1Norm h u = 0` achieves the global
maximum of `pontryagin1Norm h` on `controlSet1`. -/
theorem pontryagin1_pos_nu_sign_witness :
    let h : ℝ × ℝ × ℝ := (0, 0, -1)
    let u : ℝ × ℝ × ℝ := (0, 0, 1)
    u ∈ controlSet1 ∧
      u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 +
        (-1 : ℝ) * √(u.2.2 ^ 2 - u.1 ^ 2 - u.2.1 ^ 2) = -2 ∧
      pontryagin1 (-1) h u = 0 ∧
      pontryagin1 (-1) h u ≠
        u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 +
          (-1 : ℝ) * √(u.2.2 ^ 2 - u.1 ^ 2 - u.2.1 ^ 2) := by
  dsimp only
  refine ⟨mem_controlSet1_iff.mpr ⟨by norm_num, zero_le_one⟩, ?_, ?_, ?_⟩
  · norm_num
  · rw [pontryagin1_def]; norm_num
  · rw [pontryagin1_def]; norm_num

end Section2CompletenessAndUniqueness

end Papers.arxiv_2407_07379
end
end
