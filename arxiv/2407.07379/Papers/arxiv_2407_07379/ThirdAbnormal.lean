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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Third Lorentzian Problem on the Heisenberg Group: Control System and Abnormal PMP

Pontryagin Maximum Principle setup, adjoint ODE equivalence, four-region abnormal maximization,
and explicit polynomial abnormal extremals for the third left-invariant Lorentzian problem on the
three-dimensional Heisenberg group `ℝ × ℝ × ℝ`:

* Coordinate control ODE `hasDerivAt_controlSys3_iff`, canonical-to-left-invariant covector map
  `leftInvHam3` (`leftInvHam3Equiv`), conservation `h₁ + h₃ = c`, and Pontryagin functions
  `pontryagin3`, `pontryagin3Abn`, `pontryagin3Norm`.
* Adjoint ODE equivalence `hasDerivAt_leftInvHam3_iff_canonAdjoint3`, four-region abnormal
  classification of `pontryagin3Abn`, explicit lightlike abnormal extremals (`abnConstC3`,
  `abnCovec3`, `abnControl3`, `abnTraj3`, `abnCanonCovec3`), and ODE uniqueness
  (`eq_abnCovec3_of_ode`, `eq_abnTraj3_of_ode`).

## Main declarations

In `namespace Papers.arxiv_2407_07379`:

* `hasDerivAt_controlSys3_iff`, `leftInvHam3`, `leftInvHam3Equiv`, `leftInvHam3_snd_snd_eq_sub`,
  `canonCovec3`, `pontryagin3`, `pontryagin3Abn`, `pontryagin3Norm`.
* `hasDerivAt_leftInvHam3_iff_canonAdjoint3`, `abs_mul_add_abs_mul_le_third`,
  `covector_quad_trichotomy3`, `pontryagin3Abn_case1`, `isGreatest_pontryagin3Abn_case2`,
  `tendsto_pontryagin3Abn_case3`, `not_bddAbove_pontryagin3Abn_case3`,
  `isGreatest_pontryagin3Abn_case4`, `pontryagin3Abn_eq_zero_iff_case4`.
* `abnConstC3`, `abnCovec3`, `abnControl3`, `abnTraj3`, `abnCanonCovec3`, `hasDerivAt_abnTraj3`,
  `hasDerivAt_abnCovec3`, `isAdmissible3_abnTraj3`, `lorentzianLength3_abnTraj3`,
  `abnCovec3_ne_zero`, `isGreatest_pontryagin3Abn_abnCovec3`, `abnTraj3_pmp_extremal`,
  `eq_poly_covec3_of_ode`, `eq_abnCovec3_of_ode`, `eq_abnTraj3_of_ode`,
  `abnTraj3_z_sub_zero_witness`.

## Source correspondence

* `main.tex` (`arXiv:2407.07379`, 2025-07-08, Subsections 4.1–4.2,
  lines 605–740).

## Formalization Notes

* Subsection 4.2, line 730 (`arXiv:2407.07379`, 2025-07-08): in `z = h₃ t - c h₂₀ t² - c³ t³ / 3`,
  the linear coefficient written `h₃` omits the subscript `0` and denotes `h₃₀` rather than
  `h₃(t) = h₃₀ - 2 c h₂₀ t - 2 c³ t²` (`abnTraj3_z_sub_zero_witness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_07379

open Filter MeasureTheory Set Topology Heisenberg

/-! ### 1. Control System, Left-Invariant Covectors, and Pontryagin Functions -/

section ControlAndPontryagin

private lemma hasDerivAt_prod_third {f₁ f₂ f₃ : ℝ → ℝ} {d₁ d₂ d₃ t : ℝ}
    (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) (h₃ : HasDerivAt f₃ d₃ t) :
    HasDerivAt (fun s ↦ (f₁ s, f₂ s, f₃ s)) (d₁, d₂, d₃) t :=
  h₁.prodMk (h₂.prodMk h₃)

lemma hasDerivAt_coord_third {f : ℝ → ℝ × ℝ × ℝ} {d : ℝ × ℝ × ℝ} {t : ℝ}
    (hf : HasDerivAt f d t) :
    HasDerivAt (fun s ↦ (f s).1) d.1 t ∧
      HasDerivAt (fun s ↦ (f s).2.1) d.2.1 t ∧
      HasDerivAt (fun s ↦ (f s).2.2) d.2.2 t :=
  ⟨hf.fst, hf.snd.fst, hf.snd.snd⟩

private lemma hasDerivAt_congr_third {f g : ℝ → ℝ × ℝ × ℝ} {d₁ d₂ : ℝ × ℝ × ℝ} {t : ℝ}
    (hf : HasDerivAt f d₁ t) (hfg : ∀ s, g s = f s) (hd : d₁ = d₂) :
    HasDerivAt g d₂ t :=
  (hf.congr_of_eventuallyEq (Eventually.of_forall hfg)).congr_deriv hd

/-- Coordinate ODE characterization of `q' = u₁ Y₁(q) + u₂ Y₂(q) + u₃ Y₃(q)` matching
Eq. (25). -/
theorem hasDerivAt_controlSys3_iff {q u : ℝ → ℝ × ℝ × ℝ} {t : ℝ} :
    HasDerivAt q (frameEquiv3 (q t) (u t)) t ↔
      HasDerivAt (fun s ↦ (q s).1) ((u t).1 + (u t).2.1 - (u t).2.2) t ∧
        HasDerivAt (fun s ↦ (q s).2.1) ((u t).1 - (u t).2.1 - (u t).2.2) t ∧
        HasDerivAt (fun s ↦ (q s).2.2)
          (((q t).1 - (q t).2.1) * (u t).1 / 2 - ((q t).1 + (q t).2.1) * (u t).2.1 / 2 +
            (2 - (q t).1 + (q t).2.1) * (u t).2.2 / 2) t := by
  constructor
  · intro hq
    obtain ⟨hx, hy, hz⟩ := hasDerivAt_coord_third hq
    rw [frameEquiv3_fst] at hx; rw [frameEquiv3_snd_fst] at hy; rw [frameEquiv3_snd_snd] at hz
    exact ⟨hx, hy, hz⟩
  · rintro ⟨hx, hy, hz⟩
    exact (hasDerivAt_prod_third hx hy hz).congr_deriv (frameEquiv3_def (q t) (u t)).symm

/-- Canonical-to-left-invariant covector map `h_i = ⟨p, Y_i(q)⟩` for the third problem, sending
`q = (x, y, z)` and `p = (a, b, c)` to
`(a + b + c (x - y) / 2, a - b - c (x + y) / 2, -a - b + c (2 - x + y) / 2)`. -/
def leftInvHam3 (q p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + p.2.1 + p.2.2 * (q.1 - q.2.1) / 2,
    p.1 - p.2.1 - p.2.2 * (q.1 + q.2.1) / 2,
    -p.1 - p.2.1 + p.2.2 * (2 - q.1 + q.2.1) / 2)

lemma leftInvHam3_def (q p : ℝ × ℝ × ℝ) :
    leftInvHam3 q p =
      (p.1 + p.2.1 + p.2.2 * (q.1 - q.2.1) / 2,
        p.1 - p.2.1 - p.2.2 * (q.1 + q.2.1) / 2,
        -p.1 - p.2.1 + p.2.2 * (2 - q.1 + q.2.1) / 2) := by rfl

@[simp, grind =] lemma leftInvHam3_fst (q p : ℝ × ℝ × ℝ) :
    (leftInvHam3 q p).1 = p.1 + p.2.1 + p.2.2 * (q.1 - q.2.1) / 2 := by rfl

@[simp, grind =] lemma leftInvHam3_snd_fst (q p : ℝ × ℝ × ℝ) :
    (leftInvHam3 q p).2.1 = p.1 - p.2.1 - p.2.2 * (q.1 + q.2.1) / 2 := by rfl

@[simp, grind =] lemma leftInvHam3_snd_snd (q p : ℝ × ℝ × ℝ) :
    (leftInvHam3 q p).2.2 = -p.1 - p.2.1 + p.2.2 * (2 - q.1 + q.2.1) / 2 := by rfl

@[simp, grind =] lemma leftInvHam3_zero_right (q : ℝ × ℝ × ℝ) : leftInvHam3 q 0 = 0 := by
  ext <;> simp

/-- Covector relation `h₃ = c - h₁` (equivalently `h₁ + h₃ = c`) for `h = leftInvHam3 q p`. -/
theorem leftInvHam3_snd_snd_eq_sub (q p : ℝ × ℝ × ℝ) :
    (leftInvHam3 q p).2.2 = p.2.2 - (leftInvHam3 q p).1 := by
  rw [leftInvHam3_fst, leftInvHam3_snd_snd]; ring

/-- Sum identity `h₁ + h₃ = c` for `h = leftInvHam3 q p`. -/
theorem leftInvHam3_add_fst_snd_snd (q p : ℝ × ℝ × ℝ) :
    (leftInvHam3 q p).1 + (leftInvHam3 q p).2.2 = p.2.2 := by
  rw [leftInvHam3_snd_snd_eq_sub]; ring

/-- Pairing identities `h_i = ⟨p, Y_i(q)⟩` for `i = 1, 2, 3`. -/
theorem leftInvHam3_pairing_vecY (q p : ℝ × ℝ × ℝ) :
    (leftInvHam3 q p).1 = p.1 * (vecY1 q).1 + p.2.1 * (vecY1 q).2.1 + p.2.2 * (vecY1 q).2.2 ∧
      (leftInvHam3 q p).2.1 =
        p.1 * (vecY2 q).1 + p.2.1 * (vecY2 q).2.1 + p.2.2 * (vecY2 q).2.2 ∧
      (leftInvHam3 q p).2.2 =
        p.1 * (vecY3 q).1 + p.2.1 * (vecY3 q).2.1 + p.2.2 * (vecY3 q).2.2 := by
  rw [vecY1_def, vecY2_def, vecY3_def, leftInvHam3_def]
  exact ⟨by dsimp; ring, by dsimp; ring, by dsimp; ring⟩

/-- Inverse map reconstructing canonical covector coordinates `p = (a, b, c)` from `q = (x, y, z)`
and left-invariant covector coordinates `h = (h₁, h₂, h₃)`. -/
def canonCovec3 (q h : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let c := h.1 + h.2.2
  ((h.1 + h.2.1 + c * q.2.1) / 2, (h.1 - h.2.1 - c * q.1) / 2, c)

lemma canonCovec3_def (q h : ℝ × ℝ × ℝ) :
    canonCovec3 q h =
      let c := h.1 + h.2.2
      ((h.1 + h.2.1 + c * q.2.1) / 2, (h.1 - h.2.1 - c * q.1) / 2, c) := by rfl

@[simp, grind =] theorem leftInvHam3_canonCovec3 (q h : ℝ × ℝ × ℝ) :
    leftInvHam3 q (canonCovec3 q h) = h := by
  rw [leftInvHam3_def, canonCovec3_def]; ext <;> dsimp <;> ring

@[simp, grind =] theorem canonCovec3_leftInvHam3 (q p : ℝ × ℝ × ℝ) :
    canonCovec3 q (leftInvHam3 q p) = p := by
  rw [canonCovec3_def, leftInvHam3_def]; ext <;> dsimp <;> ring

/-- Linear isomorphism `p ↦ leftInvHam3 q p` between canonical and left-invariant covectors at fixed
state `q : ℝ × ℝ × ℝ`. -/
def leftInvHam3Equiv (q : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun := leftInvHam3 q
  invFun := canonCovec3 q
  map_add' _ _ := by rw [leftInvHam3_def, leftInvHam3_def, leftInvHam3_def]; ext <;> dsimp <;> ring
  map_smul' _ _ := by rw [leftInvHam3_def, leftInvHam3_def]; ext <;> dsimp <;> ring
  left_inv := canonCovec3_leftInvHam3 q
  right_inv := leftInvHam3_canonCovec3 q

@[simp, grind =] lemma leftInvHam3Equiv_apply (q p : ℝ × ℝ × ℝ) :
    leftInvHam3Equiv q p = leftInvHam3 q p := by rfl

@[simp, grind =] lemma leftInvHam3Equiv_symm_apply (q h : ℝ × ℝ × ℝ) :
    (leftInvHam3Equiv q).symm h = canonCovec3 q h := by rfl

/-- `leftInvHam3 q p = 0` holds if and only if `p = 0`. -/
theorem leftInvHam3_eq_zero_iff {q p : ℝ × ℝ × ℝ} : leftInvHam3 q p = 0 ↔ p = 0 :=
  (leftInvHam3Equiv q).map_eq_zero_iff

/-- General Pontryagin function `h_u^ν = u₁ h₁ + u₂ h₂ + u₃ h₃ - ν √(u₁² - u₂² - u₃²)` for the
third Lorentzian problem on the Heisenberg group. -/
def pontryagin3 (ν : ℝ) (h u : ℝ × ℝ × ℝ) : ℝ :=
  u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 - ν * √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2)

lemma pontryagin3_def (ν : ℝ) (h u : ℝ × ℝ × ℝ) :
    pontryagin3 ν h u =
      u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 - ν * √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2) := by rfl

/-- Abnormal Pontryagin function `h_u^0 = u₁ h₁ + u₂ h₂ + u₃ h₃` (`ν = 0`) for the third
problem. -/
def pontryagin3Abn (h u : ℝ × ℝ × ℝ) : ℝ := u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2

lemma pontryagin3Abn_def (h u : ℝ × ℝ × ℝ) :
    pontryagin3Abn h u = u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 := by rfl

/-- Normal Pontryagin function `h_u^{-1} = pontryagin3 (-1) h u` (`ν = -1`) for the third
problem. -/
def pontryagin3Norm (h u : ℝ × ℝ × ℝ) : ℝ := pontryagin3 (-1) h u

lemma pontryagin3Norm_def (h u : ℝ × ℝ × ℝ) : pontryagin3Norm h u = pontryagin3 (-1) h u := by rfl

/-- Explicit expansion `pontryagin3Norm h u = u₁ h₁ + u₂ h₂ + u₃ h₃ + √(u₁² - u₂² - u₃²)`. -/
theorem pontryagin3Norm_eq (h u : ℝ × ℝ × ℝ) :
    pontryagin3Norm h u =
      u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 + √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2) := by
  rw [pontryagin3Norm_def, pontryagin3_def]; ring

@[simp, grind =] lemma pontryagin3_zero (h u : ℝ × ℝ × ℝ) :
    pontryagin3 0 h u = pontryagin3Abn h u := by rw [pontryagin3_def, pontryagin3Abn_def]; ring

@[simp, grind =] lemma pontryagin3_neg_one (h u : ℝ × ℝ × ℝ) :
    pontryagin3 (-1) h u = pontryagin3Norm h u := by rfl

@[simp, grind =] lemma pontryagin3Abn_zero_right (h : ℝ × ℝ × ℝ) : pontryagin3Abn h 0 = 0 := by
  simp [pontryagin3Abn_def]

@[simp, grind =] lemma pontryagin3Abn_zero_left (u : ℝ × ℝ × ℝ) : pontryagin3Abn 0 u = 0 := by
  simp [pontryagin3Abn_def]

@[simp, grind =] lemma pontryagin3Norm_zero_right (h : ℝ × ℝ × ℝ) : pontryagin3Norm h 0 = 0 := by
  simp [pontryagin3Norm_eq]

/-- Canonical coordinate expression of `pontryagin3 ν (leftInvHam3 q p) u` matching
`⟨p, ∑ u_i Y_i(q)⟩ - ν √(u₁² - u₂² - u₃²)`. -/
theorem pontryagin3_leftInvHam3 (ν : ℝ) (q p u : ℝ × ℝ × ℝ) :
    pontryagin3 ν (leftInvHam3 q p) u =
      p.1 * (frameEquiv3 q u).1 + p.2.1 * (frameEquiv3 q u).2.1 +
        p.2.2 * (frameEquiv3 q u).2.2 - ν * √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2) := by
  rw [pontryagin3_def, frameEquiv3_def, leftInvHam3_def]; ring

end ControlAndPontryagin

/-! ### 2. Abnormal Case of Pontryagin's Maximum Principle (`ν = 0`) -/

section AbnormalPMP

/-- Partial derivatives of `q ↦ pontryagin3 ν (leftInvHam3 q p) u` with respect to `x, y, z`,
yielding `-∂h_u^ν / ∂q = ((-u₁ + u₂ + u₃) c / 2, (u₁ + u₂ - u₃) c / 2, 0)`. -/
theorem partial_pontryagin3_leftInvHam3 (ν : ℝ) (q p u : ℝ × ℝ × ℝ) :
    HasDerivAt (fun x ↦ pontryagin3 ν (leftInvHam3 (x, q.2.1, q.2.2) p) u)
      ((u.1 - u.2.1 - u.2.2) * p.2.2 / 2) q.1 ∧
    HasDerivAt (fun y ↦ pontryagin3 ν (leftInvHam3 (q.1, y, q.2.2) p) u)
      ((-u.1 - u.2.1 + u.2.2) * p.2.2 / 2) q.2.1 ∧
    HasDerivAt (fun z ↦ pontryagin3 ν (leftInvHam3 (q.1, q.2.1, z) p) u) 0 q.2.2 := by
  refine ⟨?_, ?_, ?_⟩
  · refine (((hasDerivAt_id q.1).const_mul ((u.1 - u.2.1 - u.2.2) * p.2.2 / 2)).add_const
      (pontryagin3 ν (leftInvHam3 (0, q.2.1, q.2.2) p) u) |>.congr_of_eventuallyEq ?_).congr_deriv
      (by ring)
    exact Eventually.of_forall fun x ↦ by
      dsimp; simp only [pontryagin3_def, leftInvHam3_def]; ring
  · refine (((hasDerivAt_id q.2.1).const_mul ((-u.1 - u.2.1 + u.2.2) * p.2.2 / 2)).add_const
      (pontryagin3 ν (leftInvHam3 (q.1, 0, q.2.2) p) u) |>.congr_of_eventuallyEq ?_).congr_deriv
      (by ring)
    exact Eventually.of_forall fun y ↦ by
      dsimp; simp only [pontryagin3_def, leftInvHam3_def]; ring
  · exact (hasDerivAt_const q.2.2 (pontryagin3 ν (leftInvHam3 q p) u)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [pontryagin3_def, leftInvHam3_def])

/-- Along `q' = frameEquiv3 q u` and canonical adjoint ODE
`a' = (-u₁ + u₂ + u₃) c / 2`, `b' = (u₁ + u₂ - u₃) c / 2`, `c' = 0`, the left-invariant covector
`h = leftInvHam3 q p` satisfies `h₁' = 2 c u₂`, `h₂' = 2 c (-u₁ + u₃)`, `h₃' = -2 c u₂` with
`c = h₁ + h₃`. -/
theorem hasDerivAt_leftInvHam3_of_adjoint {q p u : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (hq : HasDerivAt q (frameEquiv3 (q t) (u t)) t)
    (hp : HasDerivAt p ((-(u t).1 + (u t).2.1 + (u t).2.2) * (p t).2.2 / 2,
      ((u t).1 + (u t).2.1 - (u t).2.2) * (p t).2.2 / 2, 0) t) :
    let h := fun s ↦ leftInvHam3 (q s) (p s)
    let c := (h t).1 + (h t).2.2
    HasDerivAt h (2 * c * (u t).2.1, 2 * c * (-(u t).1 + (u t).2.2), -2 * c * (u t).2.1) t := by
  obtain ⟨hqx, hqy, _⟩ := hasDerivAt_coord_third hq
  obtain ⟨hpa, hpb, hpc⟩ := hasDerivAt_coord_third hp
  rw [frameEquiv3_fst] at hqx; rw [frameEquiv3_snd_fst] at hqy
  have hd1 := (hpa.add hpb).add ((hpc.mul (hqx.sub hqy)).div_const 2)
  have hd2 := (hpa.sub hpb).sub ((hpc.mul (hqx.add hqy)).div_const 2)
  have hd3 := ((hpa.neg).sub hpb).add ((hpc.mul (((hqx.neg).add hqy).const_add 2)).div_const 2)
  refine hasDerivAt_congr_third (hasDerivAt_prod_third hd1 hd2 hd3)
    (fun s ↦ by rw [leftInvHam3_def]; ext <;> dsimp; ring) ?_
  ext <;> simp only [leftInvHam3_fst, leftInvHam3_snd_snd] <;> ring

/-- Conversely, along `q' = frameEquiv3 q u` and `h₁' = 2 c u₂`, `h₂' = 2 c (-u₁ + u₃)`,
`h₃' = -2 c u₂` (`c = h₁ + h₃`), `canonCovec3 q h` satisfies the canonical adjoint ODE. -/
theorem hasDerivAt_canonCovec3_of_adjoint {q h u : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (hq : HasDerivAt q (frameEquiv3 (q t) (u t)) t)
    (hh : let c := (h t).1 + (h t).2.2
      HasDerivAt h (2 * c * (u t).2.1, 2 * c * (-(u t).1 + (u t).2.2), -2 * c * (u t).2.1) t) :
    let p := fun s ↦ canonCovec3 (q s) (h s)
    HasDerivAt p ((-(u t).1 + (u t).2.1 + (u t).2.2) * (p t).2.2 / 2,
      ((u t).1 + (u t).2.1 - (u t).2.2) * (p t).2.2 / 2, 0) t := by
  obtain ⟨hqx, hqy, _⟩ := hasDerivAt_coord_third hq
  obtain ⟨hh1, hh2, hh3⟩ := hasDerivAt_coord_third hh
  rw [frameEquiv3_fst] at hqx; rw [frameEquiv3_snd_fst] at hqy
  have hhc : HasDerivAt (fun s ↦ (h s).1 + (h s).2.2) 0 t :=
    (hh1.add hh3).congr_deriv (by dsimp; ring)
  have hpa := (((hh1.add hh2).add (hhc.mul hqy)).div_const 2)
  have hpb := (((hh1.sub hh2).sub (hhc.mul hqx)).div_const 2)
  refine hasDerivAt_congr_third (hasDerivAt_prod_third hpa hpb hhc)
    (fun s ↦ by rw [canonCovec3_def]; rfl) ?_
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> (dsimp; rw [canonCovec3_def]; dsimp; ring)

/-- Equivalence between the canonical adjoint ODE for `p` and the left-invariant adjoint ODE for
`h(s) = leftInvHam3 (q s) (p s)` along any trajectory satisfying `q' = frameEquiv3 q u`. -/
theorem hasDerivAt_leftInvHam3_iff_canonAdjoint3 {q p u : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (hq : HasDerivAt q (frameEquiv3 (q t) (u t)) t) :
    (let h := fun s ↦ leftInvHam3 (q s) (p s);
      let c := (h t).1 + (h t).2.2;
      HasDerivAt h (2 * c * (u t).2.1, 2 * c * (-(u t).1 + (u t).2.2), -2 * c * (u t).2.1) t) ↔
      HasDerivAt p ((-(u t).1 + (u t).2.1 + (u t).2.2) * (p t).2.2 / 2,
        ((u t).1 + (u t).2.1 - (u t).2.2) * (p t).2.2 / 2, 0) t :=
  ⟨fun hh ↦ by simpa only [canonCovec3_leftInvHam3] using hasDerivAt_canonCovec3_of_adjoint hq hh,
    hasDerivAt_leftInvHam3_of_adjoint hq⟩

lemma le_of_sq_le_sq_nonneg_third {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
  by_contra hlt; push Not at hlt
  have hgt : b ^ 2 < a ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hb, abs_of_pos (hb.trans_lt hlt)])
  linarith

lemma lt_of_sq_lt_sq_nonneg_third {a b : ℝ} (h : a ^ 2 < b ^ 2) (hb : 0 ≤ b) : a < b := by
  by_contra hle; push Not at hle
  have hge : b ^ 2 ≤ a ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg hb, abs_of_nonneg (hb.trans hle)])
  linarith

/-- Fundamental inequality `|u₂ h₂| + |u₃ h₃| ≤ |u₁ h₁|` for `u ∈ controlSet3` and covectors `h`
satisfying `h₂² + h₃² - h₁² ≤ 0` (Subsection 4.2, line 686). -/
theorem abs_mul_add_abs_mul_le_third {h u : ℝ × ℝ × ℝ}
    (hu : u ∈ controlSet3) (hh : h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 ≤ 0) :
    |u.2.1 * h.2.1| + |u.2.2 * h.2.2| ≤ |u.1 * h.1| := by
  rcases mem_controlSet3_iff.mp hu with ⟨hu_quad, _⟩
  have hprod : (u.2.1 ^ 2 + u.2.2 ^ 2) * (h.2.1 ^ 2 + h.2.2 ^ 2) ≤ u.1 ^ 2 * h.1 ^ 2 :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hdiff : (u.2.1 ^ 2 + u.2.2 ^ 2) * (h.2.1 ^ 2 + h.2.2 ^ 2) -
      (|u.2.1 * h.2.1| + |u.2.2 * h.2.2|) ^ 2 = (|u.2.1| * |h.2.2| - |u.2.2| * |h.2.1|) ^ 2 := by
    rw [abs_mul, abs_mul, ← sq_abs u.2.1, ← sq_abs u.2.2, ← sq_abs h.2.1, ← sq_abs h.2.2]; ring
  refine le_of_sq_le_sq_nonneg_third ?_ (abs_nonneg _)
  rw [sq_abs, mul_pow]; linarith [sq_nonneg (|u.2.1| * |h.2.2| - |u.2.2| * |h.2.1|)]

/-- Exhaustive four-region partition of covector space `ℝ × ℝ × ℝ` matching Subsection 4.2. -/
theorem covector_quad_trichotomy3 (h : ℝ × ℝ × ℝ) :
    (h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 ≤ 0 ∧ 0 ≤ h.1) ∨
    (h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 < 0 ∧ h.1 < 0) ∨
    0 < h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 ∨
    (h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 = 0 ∧ h.1 < 0) := by
  rcases lt_trichotomy (h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2) 0 with hlt | heq | hgt
  · exact (le_or_gt 0 h.1).imp (fun hh1 ↦ ⟨hlt.le, hh1⟩) (fun hh1 ↦ Or.inl ⟨hlt, hh1⟩)
  · exact (le_or_gt 0 h.1).imp (fun hh1 ↦ ⟨heq.le, hh1⟩)
      (fun hh1 ↦ Or.inr (Or.inr ⟨heq, hh1⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Any control `u ∈ controlSet3` with `u₁ = 0` vanishes identically. -/
theorem eq_zero_of_mem_controlSet3_of_fst_eq_zero {u : ℝ × ℝ × ℝ}
    (hu : u ∈ controlSet3) (hu1 : u.1 = 0) : u = 0 := by
  rcases mem_controlSet3_iff.mp hu with ⟨hq, _⟩; rw [hu1] at hq
  have h2 : u.2.1 = 0 := by nlinarith [sq_nonneg u.2.1, sq_nonneg u.2.2]
  have h3 : u.2.2 = 0 := by nlinarith [sq_nonneg u.2.1, sq_nonneg u.2.2]
  exact Prod.ext hu1 (Prod.ext h2 h3)

lemma not_bddAbove_image_of_ray_third {f : (ℝ × ℝ × ℝ) → ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    {c k₀ : ℝ} (hu : ∀ k, k₀ ≤ k → u k ∈ controlSet3) (hc : 0 < c)
    (hval : ∀ k, k₀ ≤ k → c * k ≤ f (u k)) : ¬ BddAbove (f '' controlSet3) := by
  rintro ⟨M, hM⟩
  let k := max k₀ ((max M 0 + 1) / c)
  have hk₀ : k₀ ≤ k := le_max_left _ _
  have h1 : max M 0 + 1 ≤ c * k := by
    have := mul_le_mul_of_nonneg_left (le_max_right k₀ ((max M 0 + 1) / c)) hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  linarith [hM ⟨u k, hu k hk₀, rfl⟩, hval k hk₀, le_max_left M 0]

/-- Abnormal Case 1 (`h₂² + h₃² - h₁² ≤ 0` and `0 ≤ h₁`): either `0 < h₁` and `pontryagin3Abn h`
is unbounded above on `controlSet3`, or `h = (0, 0, 0)`. -/
theorem pontryagin3Abn_case1 {h : ℝ × ℝ × ℝ}
    (hh : h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 ≤ 0) (hh1 : 0 ≤ h.1) :
    (0 < h.1 ∧ ¬ BddAbove ((pontryagin3Abn h) '' controlSet3)) ∨ h = (0, 0, 0) := by
  rcases eq_or_lt_of_le hh1 with heq | hpos
  · have h0 : h.1 = 0 := heq.symm
    rw [h0] at hh
    have h2 : h.2.1 = 0 := by nlinarith [sq_nonneg h.2.1, sq_nonneg h.2.2]
    have h3 : h.2.2 = 0 := by nlinarith [sq_nonneg h.2.1, sq_nonneg h.2.2]
    exact Or.inr (Prod.ext h0 (Prod.ext h2 h3))
  · refine Or.inl ⟨hpos, not_bddAbove_image_of_ray_third (u := fun k ↦ (k, 0, 0)) (c := h.1)
      (k₀ := 0) (fun k hk ↦ by rw [mem_controlSet3_iff]; exact ⟨by nlinarith, hk⟩) hpos
      (fun k _ ↦ by rw [pontryagin3Abn_def]; linarith)⟩

/-- Abnormal Case 2 (`h₂² + h₃² - h₁² < 0` and `h₁ < 0`): `pontryagin3Abn h u < 0` for every
nonzero `u ∈ controlSet3`. -/
theorem pontryagin3Abn_neg_of_case2 {h u : ℝ × ℝ × ℝ}
    (hh : h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 < 0) (hh1 : h.1 < 0)
    (hu : u ∈ controlSet3) (hne : u ≠ 0) : pontryagin3Abn h u < 0 := by
  rcases mem_controlSet3_iff.mp hu with ⟨huq, hu1⟩
  have hu1_pos : 0 < u.1 := lt_of_le_of_ne hu1 fun h0 ↦
    hne (eq_zero_of_mem_controlSet3_of_fst_eq_zero hu h0.symm)
  have hcs : (u.2.1 * h.2.1 + u.2.2 * h.2.2) ^ 2 ≤
      (u.2.1 ^ 2 + u.2.2 ^ 2) * (h.2.1 ^ 2 + h.2.2 ^ 2) := by
    linarith [sq_nonneg (u.2.1 * h.2.2 - u.2.2 * h.2.1)]
  have hlt_sq : (u.2.1 * h.2.1 + u.2.2 * h.2.2) ^ 2 < (-u.1 * h.1) ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_right (show u.2.1 ^ 2 + u.2.2 ^ 2 ≤ u.1 ^ 2 by linarith)
      (by positivity : 0 ≤ h.2.1 ^ 2 + h.2.2 ^ 2)
    have h3 := mul_lt_mul_of_pos_left (show h.2.1 ^ 2 + h.2.2 ^ 2 < h.1 ^ 2 by linarith)
      (sq_pos_of_pos hu1_pos)
    linarith [show u.1 ^ 2 * h.1 ^ 2 = (-u.1 * h.1) ^ 2 by ring]
  have hlt := lt_of_sq_lt_sq_nonneg_third hlt_sq (by nlinarith)
  rw [pontryagin3Abn_def]; linarith

/-- Abnormal Case 2 (`h₂² + h₃² - h₁² < 0` and `h₁ < 0`): the maximum of `pontryagin3Abn h` on
`controlSet3` is `0`, attained uniquely at `u = 0`, and no maximum exists on `controlSet3 \ {0}`. -/
theorem isGreatest_pontryagin3Abn_case2 {h : ℝ × ℝ × ℝ}
    (hh : h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 < 0) (hh1 : h.1 < 0) :
    IsGreatest ((pontryagin3Abn h) '' controlSet3) 0 ∧
      (∀ u ∈ controlSet3, pontryagin3Abn h u = 0 ↔ u = 0) ∧
      ¬ ∃ m, IsGreatest ((pontryagin3Abn h) '' (controlSet3 \ {0})) m := by
  refine ⟨⟨⟨0, zero_mem_controlSet3, pontryagin3Abn_zero_right h⟩, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    by_cases h0 : u = 0
    · subst h0; simp
    · exact (pontryagin3Abn_neg_of_case2 hh hh1 hu h0).le
  · intro u hu; refine ⟨fun heq ↦ ?_, fun h0 ↦ by subst h0; simp⟩
    by_contra hne; exact (pontryagin3Abn_neg_of_case2 hh hh1 hu hne).ne heq
  · rintro ⟨m, ⟨u₀, ⟨hu₀, hne₀⟩, rfl⟩, hm⟩
    have hneg : pontryagin3Abn h u₀ < 0 := pontryagin3Abn_neg_of_case2 hh hh1 hu₀ hne₀
    let ε := pontryagin3Abn h u₀ / (2 * h.1)
    have hε_pos : 0 < ε := div_pos_of_neg_of_neg hneg (by linarith)
    have hmem : (ε, 0, 0) ∈ controlSet3 \ {0} :=
      ⟨by rw [mem_controlSet3_iff]; exact ⟨by nlinarith, hε_pos.le⟩,
        fun heq ↦ hε_pos.ne' (congrArg Prod.fst heq)⟩
    have hval : pontryagin3Abn h (ε, 0, 0) = pontryagin3Abn h u₀ / 2 := by
      rw [pontryagin3Abn_def]; dsimp [ε]
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hh1.ne]; ring
    linarith [hm ⟨(ε, 0, 0), hmem, rfl⟩]

/-- Abnormal Case 3 (`0 < h₂² + h₃² - h₁²`): along the null ray
`u(k) = (k √(h₂² + h₃²), k h₂, k h₃) ∈ controlSet3`, `pontryagin3Abn h (u k) → +∞` as `k → +∞`. -/
theorem tendsto_pontryagin3Abn_case3 {h : ℝ × ℝ × ℝ}
    (hh : 0 < h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2) :
    (∀ k : ℝ, 0 ≤ k →
        (k * √(h.2.1 ^ 2 + h.2.2 ^ 2), k * h.2.1, k * h.2.2) ∈ controlSet3) ∧
      Tendsto (fun k : ℝ ↦
        pontryagin3Abn h (k * √(h.2.1 ^ 2 + h.2.2 ^ 2), k * h.2.1, k * h.2.2)) atTop atTop := by
  let S := √(h.2.1 ^ 2 + h.2.2 ^ 2)
  have hS_sq : S ^ 2 = h.2.1 ^ 2 + h.2.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg h.1])
  have hsum_pos : 0 < S + h.1 := by
    have habs : |h.1| < S := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith [neg_le_abs h.1]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [mem_controlSet3_iff]
    exact ⟨by linear_combination -(k ^ 2) * hS_sq, mul_nonneg hk hS_pos.le⟩
  · have hfun : (fun k : ℝ ↦ pontryagin3Abn h (k * S, k * h.2.1, k * h.2.2)) =
        fun k ↦ (S * (S + h.1)) * k := by
      funext k; rw [pontryagin3Abn_def]; linear_combination -k * hS_sq
    rw [hfun]; exact Tendsto.const_mul_atTop (mul_pos hS_pos hsum_pos) tendsto_id

lemma not_bddAbove_of_tendsto_ray_third {f : (ℝ × ℝ × ℝ) → ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hmem : ∀ k : ℝ, 0 ≤ k → u k ∈ controlSet3)
    (htend : Tendsto (fun k : ℝ ↦ f (u k)) atTop atTop) : ¬ BddAbove (f '' controlSet3) := by
  rintro ⟨M, hM⟩
  rcases ((tendsto_atTop.mp htend (M + 1)).and (eventually_ge_atTop (0 : ℝ))).exists with
    ⟨k, hkM, hk0⟩
  linarith [hM ⟨u k, hmem k hk0, rfl⟩]

/-- Abnormal Case 3 (`0 < h₂² + h₃² - h₁²`): `pontryagin3Abn h` is unbounded above on
`controlSet3`. -/
theorem not_bddAbove_pontryagin3Abn_case3 {h : ℝ × ℝ × ℝ}
    (hh : 0 < h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2) :
    ¬ BddAbove ((pontryagin3Abn h) '' controlSet3) :=
  let ⟨hmem, htend⟩ := tendsto_pontryagin3Abn_case3 hh
  not_bddAbove_of_tendsto_ray_third hmem htend

/-- Abnormal Case 4 (`h₂² + h₃² - h₁² = 0` and `h₁ < 0`): the maximum of `pontryagin3Abn h` on
`controlSet3` is `0`. -/
theorem isGreatest_pontryagin3Abn_case4 {h : ℝ × ℝ × ℝ}
    (hh : h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 = 0) (hh1 : h.1 < 0) :
    IsGreatest ((pontryagin3Abn h) '' controlSet3) 0 := by
  refine ⟨⟨0, zero_mem_controlSet3, pontryagin3Abn_zero_right h⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have habs := abs_mul_add_abs_mul_le_third hu hh.le
  have habs1 : |u.1 * h.1| = -u.1 * h.1 := by
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (mem_controlSet3_iff.mp hu).2 hh1.le)]; ring
  rw [pontryagin3Abn_def]
  linarith [le_abs_self (u.2.1 * h.2.1), le_abs_self (u.2.2 * h.2.2)]

/-- Abnormal Case 4 (`h₂² + h₃² - h₁² = 0` and `h₁ < 0`): on `controlSet3`, `pontryagin3Abn h u = 0`
holds if and only if `u = (-k h₁, k h₂, k h₃)` for some `k ≥ 0`. -/
theorem pontryagin3Abn_eq_zero_iff_case4 {h u : ℝ × ℝ × ℝ}
    (hh : h.2.1 ^ 2 + h.2.2 ^ 2 - h.1 ^ 2 = 0) (hh1 : h.1 < 0) (hu : u ∈ controlSet3) :
    pontryagin3Abn h u = 0 ↔ ∃ k ≥ 0, u = (-k * h.1, k * h.2.1, k * h.2.2) := by
  constructor
  · intro hp
    rcases mem_controlSet3_iff.mp hu with ⟨huq, hu1⟩
    let k := -u.1 / h.1
    have hk : 0 ≤ k := div_nonneg_of_nonpos (neg_nonpos.mpr hu1) hh1.le
    have hu1_eq : u.1 = -k * h.1 := by dsimp [k]; rw [neg_div, neg_neg, div_mul_cancel₀ _ hh1.ne]
    rw [pontryagin3Abn_def, hu1_eq] at hp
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
  · rintro ⟨k, _, rfl⟩; rw [pontryagin3Abn_def]; linear_combination k * hh

/-! #### Explicit Polynomial Abnormal Extremal Family -/

/-- Conserved Casimir sum `c = -√(h₂₀² + h₃₀²) + h₃₀` for the abnormal extremal family of the
third problem (line 733). -/
def abnConstC3 (h₂₀ h₃₀ : ℝ) : ℝ := -√(h₂₀ ^ 2 + h₃₀ ^ 2) + h₃₀

lemma abnConstC3_def (h₂₀ h₃₀ : ℝ) : abnConstC3 h₂₀ h₃₀ = -√(h₂₀ ^ 2 + h₃₀ ^ 2) + h₃₀ := by rfl

/-- Left-invariant covector curve `abnCovec3 h₂₀ h₃₀ t` for the abnormal extremal family of the
third problem. -/
def abnCovec3 (h₂₀ h₃₀ t : ℝ) : ℝ × ℝ × ℝ :=
  let h₁₀ := -√(h₂₀ ^ 2 + h₃₀ ^ 2)
  let c := abnConstC3 h₂₀ h₃₀
  (h₁₀ + 2 * c * h₂₀ * t + 2 * c ^ 3 * t ^ 2, h₂₀ + 2 * c ^ 2 * t,
    h₃₀ - 2 * c * h₂₀ * t - 2 * c ^ 3 * t ^ 2)

lemma abnCovec3_def (h₂₀ h₃₀ t : ℝ) :
    abnCovec3 h₂₀ h₃₀ t =
      let h₁₀ := -√(h₂₀ ^ 2 + h₃₀ ^ 2)
      let c := abnConstC3 h₂₀ h₃₀
      (h₁₀ + 2 * c * h₂₀ * t + 2 * c ^ 3 * t ^ 2, h₂₀ + 2 * c ^ 2 * t,
        h₃₀ - 2 * c * h₂₀ * t - 2 * c ^ 3 * t ^ 2) := by rfl

/-- Abnormal control `abnControl3 h₂₀ h₃₀ t = (-h₁(t), h₂(t), h₃(t))` along `abnCovec3`. -/
def abnControl3 (h₂₀ h₃₀ t : ℝ) : ℝ × ℝ × ℝ :=
  (-(abnCovec3 h₂₀ h₃₀ t).1, (abnCovec3 h₂₀ h₃₀ t).2.1, (abnCovec3 h₂₀ h₃₀ t).2.2)

lemma abnControl3_def (h₂₀ h₃₀ t : ℝ) :
    abnControl3 h₂₀ h₃₀ t =
      (-(abnCovec3 h₂₀ h₃₀ t).1, (abnCovec3 h₂₀ h₃₀ t).2.1, (abnCovec3 h₂₀ h₃₀ t).2.2) := by rfl

/-- Explicit polynomial abnormal extremal trajectory `abnTraj3 h₂₀ h₃₀ t` starting at `(0, 0, 0)`
(lines 727–733). -/
def abnTraj3 (h₂₀ h₃₀ t : ℝ) : ℝ × ℝ × ℝ :=
  let c := abnConstC3 h₂₀ h₃₀
  ((h₂₀ - h₃₀ + √(h₂₀ ^ 2 + h₃₀ ^ 2)) * t + (√(h₂₀ ^ 2 + h₃₀ ^ 2) - h₃₀) ^ 2 * t ^ 2,
    (-h₂₀ - h₃₀ + √(h₂₀ ^ 2 + h₃₀ ^ 2)) * t - (√(h₂₀ ^ 2 + h₃₀ ^ 2) - h₃₀) ^ 2 * t ^ 2,
    h₃₀ * t - c * h₂₀ * t ^ 2 - c ^ 3 * t ^ 3 / 3)

lemma abnTraj3_def (h₂₀ h₃₀ t : ℝ) :
    abnTraj3 h₂₀ h₃₀ t =
      let c := abnConstC3 h₂₀ h₃₀
      ((h₂₀ - h₃₀ + √(h₂₀ ^ 2 + h₃₀ ^ 2)) * t + (√(h₂₀ ^ 2 + h₃₀ ^ 2) - h₃₀) ^ 2 * t ^ 2,
        (-h₂₀ - h₃₀ + √(h₂₀ ^ 2 + h₃₀ ^ 2)) * t - (√(h₂₀ ^ 2 + h₃₀ ^ 2) - h₃₀) ^ 2 * t ^ 2,
        h₃₀ * t - c * h₂₀ * t ^ 2 - c ^ 3 * t ^ 3 / 3) := by rfl

/-- Canonical covector curve `abnCanonCovec3 h₂₀ h₃₀ t = canonCovec3 (abnTraj3 h₂₀ h₃₀ t)
(abnCovec3 h₂₀ h₃₀ t)`. -/
def abnCanonCovec3 (h₂₀ h₃₀ t : ℝ) : ℝ × ℝ × ℝ :=
  canonCovec3 (abnTraj3 h₂₀ h₃₀ t) (abnCovec3 h₂₀ h₃₀ t)

lemma abnCanonCovec3_def (h₂₀ h₃₀ t : ℝ) :
    abnCanonCovec3 h₂₀ h₃₀ t = canonCovec3 (abnTraj3 h₂₀ h₃₀ t) (abnCovec3 h₂₀ h₃₀ t) := by rfl

@[simp, grind =] theorem leftInvHam3_abnCanonCovec3 (h₂₀ h₃₀ t : ℝ) :
    leftInvHam3 (abnTraj3 h₂₀ h₃₀ t) (abnCanonCovec3 h₂₀ h₃₀ t) = abnCovec3 h₂₀ h₃₀ t :=
  leftInvHam3_canonCovec3 _ _

/-- Initial condition `abnTraj3 h₂₀ h₃₀ 0 = (0, 0, 0)`. -/
@[simp, grind =] theorem abnTraj3_zero (h₂₀ h₃₀ : ℝ) : abnTraj3 h₂₀ h₃₀ 0 = (0, 0, 0) := by
  rw [abnTraj3_def]; ext <;> simp

/-- Initial condition `abnCovec3 h₂₀ h₃₀ 0 = (-√(h₂₀² + h₃₀²), h₂₀, h₃₀)`. -/
@[simp, grind =] theorem abnCovec3_zero (h₂₀ h₃₀ : ℝ) :
    abnCovec3 h₂₀ h₃₀ 0 = (-√(h₂₀ ^ 2 + h₃₀ ^ 2), h₂₀, h₃₀) := by
  rw [abnCovec3_def]; ext <;> simp

/-- Conservation `h₁(t) + h₃(t) = abnConstC3 h₂₀ h₃₀` along `abnCovec3`. -/
@[simp, grind =] theorem abnCovec3_sum_eq (h₂₀ h₃₀ t : ℝ) :
    (abnCovec3 h₂₀ h₃₀ t).1 + (abnCovec3 h₂₀ h₃₀ t).2.2 = abnConstC3 h₂₀ h₃₀ := by
  rw [abnCovec3_def, abnConstC3_def]; dsimp; ring

lemma poly_covec_quad_invariant_third (h₁₀ h₂₀ h₃₀ t : ℝ) :
    let c := h₁₀ + h₃₀;
    -(h₁₀ + 2 * c * h₂₀ * t + 2 * c ^ 3 * t ^ 2) ^ 2 + (h₂₀ + 2 * c ^ 2 * t) ^ 2 +
      (h₃₀ - 2 * c * h₂₀ * t - 2 * c ^ 3 * t ^ 2) ^ 2 = -h₁₀ ^ 2 + h₂₀ ^ 2 + h₃₀ ^ 2 := by
  dsimp only; ring

lemma poly_covec_fst_neg_third {h₁₀ h₂₀ h₃₀ : ℝ}
    (hq : -h₁₀ ^ 2 + h₂₀ ^ 2 + h₃₀ ^ 2 ≤ 0) (hh₁₀ : h₁₀ < 0) (t : ℝ) :
    let c := h₁₀ + h₃₀
    h₁₀ + 2 * c * h₂₀ * t + 2 * c ^ 3 * t ^ 2 < 0 := by
  dsimp only
  let c := h₁₀ + h₃₀
  change h₁₀ + 2 * c * h₂₀ * t + 2 * c ^ 3 * t ^ 2 < 0
  have hc_le : c ≤ 0 := by
    have hle : h₃₀ ≤ -h₁₀ := le_of_sq_le_sq_nonneg_third
      (by nlinarith [sq_nonneg h₂₀]) (by linarith)
    dsimp [c]; linarith
  rcases eq_or_lt_of_le hc_le with hc0 | hc_neg
  · rw [hc0]; simpa using hh₁₀
  · have hdisc : h₂₀ ^ 2 - 2 * h₁₀ * c ≤ 0 := by
      have hid : h₂₀ ^ 2 - 2 * h₁₀ * c =
          (-h₁₀ ^ 2 + h₂₀ ^ 2 + h₃₀ ^ 2) - (h₁₀ + h₃₀) ^ 2 := by dsimp [c]; ring
      nlinarith [sq_nonneg (h₁₀ + h₃₀)]
    have hcomp : 2 * c * (h₁₀ + 2 * c * h₂₀ * t + 2 * c ^ 3 * t ^ 2) =
        (h₂₀ + 2 * c ^ 2 * t) ^ 2 - (h₂₀ ^ 2 - 2 * h₁₀ * c) := by ring
    have hpos : 0 < 2 * c * (h₁₀ + 2 * c * h₂₀ * t + 2 * c ^ 3 * t ^ 2) := by
      by_cases hsq0 : h₂₀ + 2 * c ^ 2 * t = 0
      · have hd_eq : -(h₂₀ ^ 2 - 2 * h₁₀ * c) =
            (h₁₀ + h₃₀) ^ 2 - (-h₁₀ ^ 2 + h₂₀ ^ 2 + h₃₀ ^ 2) := by dsimp [c]; ring
        have hc_sq : 0 < (h₁₀ + h₃₀) ^ 2 := sq_pos_of_ne_zero hc_neg.ne
        rw [hcomp, hsq0]; nlinarith
      · have hsq_pos : 0 < (h₂₀ + 2 * c ^ 2 * t) ^ 2 := sq_pos_of_ne_zero hsq0
        nlinarith
    nlinarith

/-- Lightlike covector invariance `lorentzQuad23 (abnCovec3 h₂₀ h₃₀ t) = 0` for all `h₂₀, h₃₀, t`.
-/
theorem lorentzQuad23_abnCovec3 (h₂₀ h₃₀ t : ℝ) :
    lorentzQuad23 (abnCovec3 h₂₀ h₃₀ t) = 0 := by
  rw [lorentzQuad23_def, abnCovec3_def, abnConstC3_def]
  exact (poly_covec_quad_invariant_third (-√(h₂₀ ^ 2 + h₃₀ ^ 2)) h₂₀ h₃₀ t).trans
    (by rw [neg_sq, Real.sq_sqrt (by positivity)]; ring)

/-- Quadratic identity `h₂(t)² + h₃(t)² - h₁(t)² = 0` along `abnCovec3`. -/
theorem abnCovec3_quad_eq_zero (h₂₀ h₃₀ t : ℝ) :
    (abnCovec3 h₂₀ h₃₀ t).2.1 ^ 2 + (abnCovec3 h₂₀ h₃₀ t).2.2 ^ 2 -
      (abnCovec3 h₂₀ h₃₀ t).1 ^ 2 = 0 := by
  linarith [lorentzQuad23_def (abnCovec3 h₂₀ h₃₀ t) ▸ lorentzQuad23_abnCovec3 h₂₀ h₃₀ t]

/-- Whenever `(h₂₀, h₃₀) ≠ (0, 0)`, `(abnCovec3 h₂₀ h₃₀ t).1 < 0` for all `t : ℝ`. -/
theorem abnCovec3_fst_neg {h₂₀ h₃₀ : ℝ} (hne : (h₂₀, h₃₀) ≠ (0, 0)) (t : ℝ) :
    (abnCovec3 h₂₀ h₃₀ t).1 < 0 := by
  have hh₁₀ : -√(h₂₀ ^ 2 + h₃₀ ^ 2) < 0 := by
    rw [neg_lt_zero]; refine Real.sqrt_pos.mpr ?_
    by_cases hh₂ : h₂₀ = 0
    · have hh₃ : h₃₀ ≠ 0 := fun h0 ↦ hne (Prod.ext hh₂ h0)
      subst hh₂; positivity
    · positivity
  have hq : -(-√(h₂₀ ^ 2 + h₃₀ ^ 2)) ^ 2 + h₂₀ ^ 2 + h₃₀ ^ 2 ≤ 0 := by
    rw [neg_sq, Real.sq_sqrt (by positivity)]; linarith
  exact poly_covec_fst_neg_third hq hh₁₀ t

/-- For all `h₂₀, h₃₀, t : ℝ`, `(abnCovec3 h₂₀ h₃₀ t).1 ≤ 0`. -/
theorem abnCovec3_fst_nonpos (h₂₀ h₃₀ t : ℝ) : (abnCovec3 h₂₀ h₃₀ t).1 ≤ 0 := by
  by_cases hne : (h₂₀, h₃₀) = (0, 0)
  · rcases Prod.mk.inj hne with ⟨rfl, rfl⟩
    simp [abnCovec3_def, abnConstC3_def]
  · exact (abnCovec3_fst_neg hne t).le

/-- `abnControl3 h₂₀ h₃₀ t` belongs to `controlSet3` for all `h₂₀, h₃₀, t : ℝ`. -/
theorem abnControl3_mem_controlSet3 (h₂₀ h₃₀ t : ℝ) :
    abnControl3 h₂₀ h₃₀ t ∈ controlSet3 := by
  rw [abnControl3_def, mem_controlSet3_iff]
  exact ⟨by linarith [abnCovec3_quad_eq_zero h₂₀ h₃₀ t],
    neg_nonneg.mpr (abnCovec3_fst_nonpos h₂₀ h₃₀ t)⟩

/-- `abnControl3 h₂₀ h₃₀ t` is lightlike (`lorentzQuad23 (abnControl3 h₂₀ h₃₀ t) = 0`). -/
theorem lorentzQuad23_abnControl3 (h₂₀ h₃₀ t : ℝ) :
    lorentzQuad23 (abnControl3 h₂₀ h₃₀ t) = 0 := by
  rw [abnControl3_def, lorentzQuad23_def]; linarith [abnCovec3_quad_eq_zero h₂₀ h₃₀ t]

lemma hasDerivAt_poly_traj3 (S h₂₀ h₃₀ t : ℝ) :
    let c := -S + h₃₀
    let q : ℝ → ℝ × ℝ × ℝ := fun s ↦
      ((h₂₀ - h₃₀ + S) * s + (S - h₃₀) ^ 2 * s ^ 2,
        (-h₂₀ - h₃₀ + S) * s - (S - h₃₀) ^ 2 * s ^ 2,
        h₃₀ * s - c * h₂₀ * s ^ 2 - c ^ 3 * s ^ 3 / 3)
    let h := (-S + 2 * c * h₂₀ * t + 2 * c ^ 3 * t ^ 2, h₂₀ + 2 * c ^ 2 * t,
      h₃₀ - 2 * c * h₂₀ * t - 2 * c ^ 3 * t ^ 2)
    HasDerivAt q (frameEquiv3 (q t) (-h.1, h.2.1, h.2.2)) t ∧
      HasDerivAt (fun s ↦ (q s).1) (-c + 2 * c ^ 2 * t + h₂₀) t ∧
      HasDerivAt (fun s ↦ (q s).2.1) (-c - 2 * c ^ 2 * t - h₂₀) t := by
  dsimp only
  let c := -S + h₃₀
  have hid := hasDerivAt_id t
  have hx : HasDerivAt (fun s ↦ (h₂₀ - h₃₀ + S) * s + (S - h₃₀) ^ 2 * s ^ 2)
      (-c + 2 * c ^ 2 * t + h₂₀) t :=
    ((hid.const_mul (h₂₀ - h₃₀ + S)).add ((hid.pow 2).const_mul ((S - h₃₀) ^ 2))).congr_deriv
      (by dsimp [c]; ring)
  have hy : HasDerivAt (fun s ↦ (-h₂₀ - h₃₀ + S) * s - (S - h₃₀) ^ 2 * s ^ 2)
      (-c - 2 * c ^ 2 * t - h₂₀) t :=
    ((hid.const_mul (-h₂₀ - h₃₀ + S)).sub ((hid.pow 2).const_mul ((S - h₃₀) ^ 2))).congr_deriv
      (by dsimp [c]; ring)
  have hz : HasDerivAt (fun s ↦ h₃₀ * s - c * h₂₀ * s ^ 2 - c ^ 3 * s ^ 3 / 3)
      (h₃₀ - 2 * c * h₂₀ * t - c ^ 3 * t ^ 2) t :=
    (((hid.const_mul h₃₀).sub ((hid.pow 2).const_mul (c * h₂₀))).sub
      (((hid.pow 3).const_mul (c ^ 3)).div_const 3)).congr_deriv (by dsimp; ring)
  refine ⟨(hasDerivAt_prod_third hx hy hz).congr_deriv ?_, hx, hy⟩
  rw [frameEquiv3_def]; ext <;> dsimp [c] <;> ring

lemma hasDerivAt_poly_covec3 (h₁₀ h₂₀ h₃₀ t : ℝ) :
    let c := h₁₀ + h₃₀
    let h : ℝ → ℝ × ℝ × ℝ := fun s ↦
      (h₁₀ + 2 * c * h₂₀ * s + 2 * c ^ 3 * s ^ 2, h₂₀ + 2 * c ^ 2 * s,
        h₃₀ - 2 * c * h₂₀ * s - 2 * c ^ 3 * s ^ 2)
    let u := (-(h t).1, (h t).2.1, (h t).2.2)
    HasDerivAt h (2 * c * u.2.1, 2 * c * (-u.1 + u.2.2), -2 * c * u.2.1) t := by
  dsimp only
  let c := h₁₀ + h₃₀
  have hid := hasDerivAt_id t
  have hd1 := (((hid.const_mul (2 * c * h₂₀)).const_add h₁₀).add
    ((hid.pow 2).const_mul (2 * c ^ 3)))
  have hd2 := ((hid.const_mul (2 * c ^ 2)).const_add h₂₀)
  have hd3 := (((hasDerivAt_const t h₃₀).sub (hid.const_mul (2 * c * h₂₀))).sub
    ((hid.pow 2).const_mul (2 * c ^ 3)))
  exact hasDerivAt_congr_third (hasDerivAt_prod_third hd1 hd2 hd3) (fun _ ↦ rfl)
    (by ext <;> dsimp [c] <;> ring)

/-- `abnTraj3 h₂₀ h₃₀` satisfies Eq. (25) (`q' = frameEquiv3 q (abnControl3 h₂₀ h₃₀ t)`)
as well as the explicit horizontal ODEs `x' = -c + 2 c² t + h₂₀` and `y' = -c - 2 c² t - h₂₀`
(lines 712–716) for all `h₂₀, h₃₀, t : ℝ`. -/
theorem hasDerivAt_abnTraj3 (h₂₀ h₃₀ t : ℝ) :
    let c := abnConstC3 h₂₀ h₃₀
    HasDerivAt (abnTraj3 h₂₀ h₃₀)
        (frameEquiv3 (abnTraj3 h₂₀ h₃₀ t) (abnControl3 h₂₀ h₃₀ t)) t ∧
      HasDerivAt (fun s ↦ (abnTraj3 h₂₀ h₃₀ s).1) (-c + 2 * c ^ 2 * t + h₂₀) t ∧
      HasDerivAt (fun s ↦ (abnTraj3 h₂₀ h₃₀ s).2.1) (-c - 2 * c ^ 2 * t - h₂₀) t :=
  hasDerivAt_poly_traj3 √(h₂₀ ^ 2 + h₃₀ ^ 2) h₂₀ h₃₀ t

/-- `abnCovec3 h₂₀ h₃₀` satisfies the left-invariant adjoint ODE `h₁' = 2 c u₂`,
`h₂' = 2 c (-u₁ + u₃)`, `h₃' = -2 c u₂` (`c = abnConstC3 h₂₀ h₃₀`, lines 718–722). -/
theorem hasDerivAt_abnCovec3 (h₂₀ h₃₀ t : ℝ) :
    let c := abnConstC3 h₂₀ h₃₀
    let u := abnControl3 h₂₀ h₃₀ t
    HasDerivAt (abnCovec3 h₂₀ h₃₀)
      (2 * c * u.2.1, 2 * c * (-u.1 + u.2.2), -2 * c * u.2.1) t :=
  hasDerivAt_poly_covec3 (-√(h₂₀ ^ 2 + h₃₀ ^ 2)) h₂₀ h₃₀ t

/-- `abnCanonCovec3 h₂₀ h₃₀` satisfies the canonical adjoint ODE (lines 655–659) along `abnTraj3`.
-/
theorem hasDerivAt_abnCanonCovec3 (h₂₀ h₃₀ t : ℝ) :
    let p := abnCanonCovec3 h₂₀ h₃₀
    let u := abnControl3 h₂₀ h₃₀ t
    HasDerivAt p ((-u.1 + u.2.1 + u.2.2) * (p t).2.2 / 2,
      (u.1 + u.2.1 - u.2.2) * (p t).2.2 / 2, 0) t := by
  refine hasDerivAt_canonCovec3_of_adjoint (hasDerivAt_abnTraj3 h₂₀ h₃₀ t).1 ?_
  dsimp only
  rw [abnCovec3_sum_eq]
  exact hasDerivAt_abnCovec3 h₂₀ h₃₀ t

private lemma continuous_abnControl3 (h₂₀ h₃₀ : ℝ) : Continuous (abnControl3 h₂₀ h₃₀) := by
  have hc : Continuous (abnCovec3 h₂₀ h₃₀) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_abnCovec3 h₂₀ h₃₀ t).continuousAt
  exact hc.fst.neg.prodMk (hc.snd.fst.prodMk hc.snd.snd)

/-- For all `h₂₀, h₃₀ : ℝ` and `0 ≤ t₁`, `abnTraj3 h₂₀ h₃₀` is an admissible trajectory for the
third problem from `(0, 0, 0)` to `abnTraj3 h₂₀ h₃₀ t₁` on `[0, t₁]`. -/
theorem isAdmissible3_abnTraj3 (h₂₀ h₃₀ : ℝ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    IsAdmissible3 (abnTraj3 h₂₀ h₃₀) (0, 0, 0) (abnTraj3 h₂₀ h₃₀ t₁) t₁ :=
  (isAdmissibleTraj_of_hasDerivAt continuous_frameEquiv3 ht₁ (abnTraj3_zero h₂₀ h₃₀) rfl
    (continuous_abnControl3 h₂₀ h₃₀).continuousOn (fun t _ ↦ abnControl3_mem_controlSet3 h₂₀ h₃₀ t)
    (fun t _ ↦ (hasDerivAt_abnTraj3 h₂₀ h₃₀ t).1)).1

lemma lorentzMetric3_of_hasDerivAt {γ : ℝ → ℝ × ℝ × ℝ} {u : ℝ × ℝ × ℝ} {t : ℝ}
    (hd : HasDerivAt γ (frameEquiv3 (γ t) u) t) :
    lorentzMetric3 (γ t) (deriv γ t) (deriv γ t) = lorentzQuad23 u := by
  have hcongr : ∀ v₁ v₂ : ℝ × ℝ × ℝ, v₁ = v₂ →
      lorentzMetric3 (γ t) v₁ v₁ = lorentzMetric3 (γ t) v₂ v₂ := by rintro _ _ rfl; rfl
  have hm := lorentzMetric3_apply (γ t) (frameEquiv3 (γ t) u) (frameEquiv3 (γ t) u)
  refine (hcongr _ _ hd.deriv).trans (hm.trans ?_)
  rw [LinearEquiv.symm_apply_apply, lorentzBilin23_self]

/-- `abnTraj3 h₂₀ h₃₀` has lightlike velocity everywhere (`lorentzMetric3(q', q') = 0`). -/
theorem lorentzMetric3_deriv_abnTraj3 (h₂₀ h₃₀ t : ℝ) :
    lorentzMetric3 (abnTraj3 h₂₀ h₃₀ t) (deriv (abnTraj3 h₂₀ h₃₀) t)
      (deriv (abnTraj3 h₂₀ h₃₀) t) = 0 :=
  (lorentzMetric3_of_hasDerivAt (hasDerivAt_abnTraj3 h₂₀ h₃₀ t).1).trans
    (lorentzQuad23_abnControl3 h₂₀ h₃₀ t)

/-- Every abnormal extremal `abnTraj3 h₂₀ h₃₀` has zero Lorentzian length on `[0, t₁]` (`0 ≤ t₁`).
-/
theorem lorentzianLength3_abnTraj3 (h₂₀ h₃₀ : ℝ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    lorentzianLength3 (abnTraj3 h₂₀ h₃₀) t₁ = 0 :=
  lorentzianLength_eq_zero_of_lightlike lorentzMetric3 ht₁
    (Eventually.of_forall fun t ↦ lorentzMetric3_deriv_abnTraj3 h₂₀ h₃₀ t)

/-- Nontriviality of `abnCovec3` (and `abnCanonCovec3`) whenever `(h₂₀, h₃₀) ≠ (0, 0)`. -/
theorem abnCovec3_ne_zero {h₂₀ h₃₀ : ℝ} (hne : (h₂₀, h₃₀) ≠ (0, 0)) (t : ℝ) :
    abnCovec3 h₂₀ h₃₀ t ≠ 0 ∧ abnCanonCovec3 h₂₀ h₃₀ t ≠ 0 := by
  have h1 : abnCovec3 h₂₀ h₃₀ t ≠ 0 := fun h0 ↦ by
    have hlt := abnCovec3_fst_neg hne t; rw [h0] at hlt; exact lt_irrefl (0 : ℝ) hlt
  refine ⟨h1, fun hp ↦ h1 ?_⟩
  rw [← leftInvHam3_abnCanonCovec3 h₂₀ h₃₀ t, hp, leftInvHam3_zero_right]

/-- Along `abnCovec3`, `pontryagin3Abn` evaluates to `0` at `abnControl3` and achieves its global
maximum over `controlSet3`. -/
theorem isGreatest_pontryagin3Abn_abnCovec3 (h₂₀ h₃₀ t : ℝ) :
    IsGreatest ((pontryagin3Abn (abnCovec3 h₂₀ h₃₀ t)) '' controlSet3)
      (pontryagin3Abn (abnCovec3 h₂₀ h₃₀ t) (abnControl3 h₂₀ h₃₀ t)) := by
  have hval : pontryagin3Abn (abnCovec3 h₂₀ h₃₀ t) (abnControl3 h₂₀ h₃₀ t) = 0 := by
    rw [abnControl3_def, pontryagin3Abn_def]
    linear_combination abnCovec3_quad_eq_zero h₂₀ h₃₀ t
  rw [hval]
  by_cases hne : (h₂₀, h₃₀) = (0, 0)
  · rcases Prod.mk.inj hne with ⟨rfl, rfl⟩
    rw [show abnCovec3 0 0 t = 0 by ext <;> simp [abnCovec3_def, abnConstC3_def]]
    exact ⟨⟨0, zero_mem_controlSet3, by simp⟩, by rintro _ ⟨u, _, rfl⟩; simp⟩
  · exact isGreatest_pontryagin3Abn_case4 (abnCovec3_quad_eq_zero h₂₀ h₃₀ t)
      (abnCovec3_fst_neg hne t)

/-- Notation discrepancy witness for Subsection 4.2, line 730: at `h₂₀ = 0`, `h₃₀ = -1`, `t = 1`
(`c = -2`), `(abnCovec3 0 (-1) 1).2.2 = 15 ≠ -1`, and using the time-varying `h₃(1)` in place of
`h₃₀` in `z = h₃ t - c h₂₀ t² - c³ t³ / 3` disagrees with `abnTraj3`. -/
theorem abnTraj3_z_sub_zero_witness :
    let c := abnConstC3 0 (-1)
    c = -2 ∧ (abnCovec3 0 (-1) 1).2.2 ≠ -1 ∧
      (abnCovec3 0 (-1) 1).2.2 * 1 - c * 0 * 1 ^ 2 - c ^ 3 * 1 ^ 3 / 3 ≠
        (abnTraj3 0 (-1) 1).2.2 := by
  have hc : abnConstC3 0 (-1) = -2 := by
    rw [abnConstC3_def]
    have hs : √((0 : ℝ) ^ 2 + (-1) ^ 2) = 1 := by norm_num
    rw [hs]; norm_num
  refine ⟨hc, ?_, ?_⟩
  · rw [abnCovec3_def]; dsimp only; rw [hc]; norm_num
  · rw [abnCovec3_def, abnTraj3_def]; dsimp only; rw [hc]; norm_num

/-- Full abnormal PMP condition along `(abnTraj3 h₂₀ h₃₀, abnCanonCovec3 h₂₀ h₃₀)`. -/
theorem abnTraj3_pmp_extremal {h₂₀ h₃₀ : ℝ} (hne : (h₂₀, h₃₀) ≠ (0, 0)) (t : ℝ) :
    abnCovec3 h₂₀ h₃₀ t ≠ 0 ∧ abnCanonCovec3 h₂₀ h₃₀ t ≠ 0 ∧
      IsGreatest ((pontryagin3Abn (abnCovec3 h₂₀ h₃₀ t)) '' controlSet3)
        (pontryagin3Abn (abnCovec3 h₂₀ h₃₀ t) (abnControl3 h₂₀ h₃₀ t)) :=
  let n := abnCovec3_ne_zero hne t; ⟨n.1, n.2, isGreatest_pontryagin3Abn_abnCovec3 h₂₀ h₃₀ t⟩

private lemma eq_sub_dz {f g : ℝ → ℝ} (hd : ∀ t, HasDerivAt (fun s ↦ f s - g s) 0 t)
    (h0 : f 0 = g 0) (t : ℝ) : f t = g t := sub_eq_zero.mp <| by
  rw [is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0, h0,
    sub_self]

/-- Uniqueness for the left-invariant covector ODE starting from `(h₁₀, h₂₀, h₃₀)`. -/
theorem eq_poly_covec3_of_ode {h : ℝ → _} {h₁₀ h₂₀ h₃₀ : ℝ} (hh : ∀ t, let c := (h t).1 + (h t).2.2;
    HasDerivAt h (2 * c * (h t).2.1, 2 * c ^ 2, -2 * c * (h t).2.1) t) (h0 : h 0 = (h₁₀, h₂₀, h₃₀))
    (t : ℝ) : let c := h₁₀ + h₃₀; h t = (h₁₀ + 2 * c * h₂₀ * t + 2 * c ^ 3 * t ^ 2,
    h₂₀ + 2 * c ^ 2 * t, h₃₀ - 2 * c * h₂₀ * t - 2 * c ^ 3 * t ^ 2) := by
  let c := h₁₀ + h₃₀
  have hc : ∀ τ, (h τ).1 + (h τ).2.2 = c := eq_sub_dz (fun τ ↦
    (((hasDerivAt_coord_third (hh τ)).1.add (hasDerivAt_coord_third (hh τ)).2.2).sub_const
      c).congr_deriv (by dsimp; ring)) (by simp [h0, c])
  have h2 : ∀ τ, (h τ).2.1 = h₂₀ + 2 * c ^ 2 * τ := eq_sub_dz (fun τ ↦
    ((hasDerivAt_coord_third (hh τ)).2.1.sub
      (((hasDerivAt_id τ).const_mul (2 * c ^ 2)).const_add h₂₀)).congr_deriv
      (by dsimp [c]; rw [hc τ]; ring)) (by simp [h0])
  have h1 : (h t).1 = h₁₀ + 2 * c * h₂₀ * t + 2 * c ^ 3 * t ^ 2 := eq_sub_dz (fun τ ↦
    ((hasDerivAt_coord_third (hh τ)).1.sub
      ((((hasDerivAt_id τ).const_mul (2 * c * h₂₀)).const_add h₁₀).add
        (((hasDerivAt_id τ).pow 2).const_mul (2 * c ^ 3)))).congr_deriv
      (by dsimp [c]; rw [hc τ, h2 τ]; ring)) (by simp [h0]) t
  have hct : (h t).1 + (h t).2.2 = h₁₀ + h₃₀ := hc t
  refine Prod.ext h1 (Prod.ext (h2 t) ?_)
  dsimp only at h1 ⊢
  linarith

/-- Uniqueness for the abnormal covector ODE starting at `(-√(h₂₀² + h₃₀²), h₂₀, h₃₀)`. -/
theorem eq_abnCovec3_of_ode {h : ℝ → _} {h₂₀ h₃₀ : ℝ} (hh : ∀ t, let c := (h t).1 + (h t).2.2;
    HasDerivAt h (2 * c * (h t).2.1, 2 * c ^ 2, -2 * c * (h t).2.1) t) (h0 : h 0 = (-√(h₂₀ ^ 2 +
    h₃₀ ^ 2), h₂₀, h₃₀)) (t : ℝ) : h t = abnCovec3 h₂₀ h₃₀ t := eq_poly_covec3_of_ode hh h0 t

lemma eq_traj3_of_ode {q₁ q₂ u : ℝ → _} (hq₂ : ∀ t, HasDerivAt q₂ (frameEquiv3 (q₂ t) (u t))
    t) (hq₂0 : q₂ 0 = (0, 0, 0)) (hq₁ : ∀ t, HasDerivAt q₁ (frameEquiv3 (q₁ t) (u t)) t)
    (h0 : q₁ 0 = (0, 0, 0)) (t : ℝ) : q₁ t = q₂ t :=
  have h0' : q₁ 0 = q₂ 0 := h0.trans hq₂0.symm
  have h1 := eq_sub_dz (fun τ ↦
    ((hasDerivAt_coord_third (hq₁ τ)).1.sub (hasDerivAt_coord_third (hq₂ τ)).1).congr_deriv
      (by simp))
    (congrArg Prod.fst h0')
  have h2 := eq_sub_dz (fun τ ↦
    ((hasDerivAt_coord_third (hq₁ τ)).2.1.sub (hasDerivAt_coord_third (hq₂ τ)).2.1).congr_deriv
      (by simp))
    (congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) h0')
  Prod.ext (h1 t) (Prod.ext (h2 t) (eq_sub_dz (fun τ ↦
    ((hasDerivAt_coord_third (hq₁ τ)).2.2.sub (hasDerivAt_coord_third (hq₂ τ)).2.2).congr_deriv
      (by simp only [frameEquiv3_snd_snd, h1 τ, h2 τ, sub_self]))
    (congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) h0') t))

/-- Uniqueness for the abnormal state ODE `q' = frameEquiv3 q (abnControl3 h₂₀ h₃₀ t)`. -/
theorem eq_abnTraj3_of_ode {q : ℝ → _} {h₂₀ h₃₀ : ℝ} (hq : ∀ t, HasDerivAt q (frameEquiv3 (q t)
    (abnControl3 h₂₀ h₃₀ t)) t) (h0 : q 0 = (0, 0, 0)) (t : ℝ) : q t = abnTraj3 h₂₀ h₃₀ t :=
  eq_traj3_of_ode (fun s ↦ (hasDerivAt_abnTraj3 h₂₀ h₃₀ s).1) (abnTraj3_zero h₂₀ h₃₀) hq h0 t

end AbnormalPMP

end Papers.arxiv_2407_07379

end
